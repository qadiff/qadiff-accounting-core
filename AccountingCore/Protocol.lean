import AccountingCore
import AccountingCore.RateProtocol
import AccountingCore.StatementProtocol

namespace AccountingCore.Protocol
open Lean

def maxCalculateRequestBytes : Nat := 16 * 1024 * 1024
def maxCheckRequestBytes : Nat := 256 * 1024 * 1024
def requestLimitError : String := "LIMIT: request exceeds 256 MiB"

private def protocolVersion : Nat := 1
private def maxEntries : Nat := 1000

private def envelope (ok : Bool) (payload : List (String × Json)) : Json :=
  Json.mkObj ([("protocolVersion", toJson protocolVersion), ("ok", toJson ok)] ++ payload)

def parsePosting (j : Json) : Except String Posting := do
  fields j ["account", "unit", "amount"]
  pure { key := ← parseKey j, amount := ← readAmount j "amount" }

def parseUnit (j : Json) : Except String UnitDef := do
  fields j ["id", "scale"]
  let scale ← naturalUpTo (← j.getObjVal? "scale") 18
    "UNIT_SCALE: expected a whole JSON number from 0 to 18"
  pure { id := ← readField j "id" identifier, scale }

def parseEntry (j : Json) : Except String Entry := do
  fields j ["id", "postings"]
  let postings ← readList j "postings" maxLedgerPostings parsePosting
  ensure (!postings.isEmpty) "EMPTY_ENTRY: at least one posting is required"
  pure { id := ← readField j "id" identifier, postings }

def parseInput (j : Json) : Except String Input := do
  fields j ["units", "opening", "entries"]
  pure { units := ← readList j "units" 100 parseUnit,
         opening := ← readList j "opening" maxLedgerPostings parsePosting,
         entries := ← readList j "entries" maxEntries parseEntry }

/-- Ledger and statement operations use the same admission rules and trial balance. -/
private def checkedRows (i : Input) : Except String (List Row) := do
  validateLedger i
  let rows := specifiedRows i
  ensure (rows.all fun r => [r.opening, r.debit, r.credit, r.closing].all amountFits)
    "LIMIT_RESULT: aggregate amount exceeds 1024 characters"
  pure rows

def parseRow (j : Json) : Except String Row := do
  fields j ["account", "unit", "opening", "debit", "credit", "closing"]
  pure { key := ← parseKey j,
         opening := ← readAmount j "opening", debit := ← readAmount j "debit",
         credit := ← readAmount j "credit", closing := ← readAmount j "closing" }

def parseResult (j : Json) : Except String Result := do
  fields j ["rows", "carryForward"]
  pure { rows := ← readList j "rows" maxLedgerPostings parseRow,
         carryForward := ← readList j "carryForward" maxLedgerPostings parsePosting }

def postingJson (p : Posting) : Json := Json.mkObj
  [("account", toJson p.key.account), ("unit", toJson p.key.unit), ("amount", amountJson p.amount)]

def rowJson (r : Row) : Json := Json.mkObj
  [("account", toJson r.key.account), ("unit", toJson r.key.unit),
   ("opening", amountJson r.opening), ("debit", amountJson r.debit),
   ("credit", amountJson r.credit), ("closing", amountJson r.closing)]

def resultJson (r : Result) : Json := Json.mkObj
  [("rows", toJson (r.rows.map rowJson)), ("carryForward", toJson (r.carryForward.map postingJson))]

private def diagnostics (expected r : Result) : Array String := Id.run do
  let candidateRows := r.rows.foldl (fun (rows : Std.HashMap Key (List Row)) row =>
    rows.insert row.key (row :: rows.getD row.key [])) {}
  let mut expectedKeys : Std.HashSet Key := {}
  let mut errors := #[]
  for row in expected.rows do
    expectedKeys := expectedKeys.insert row.key
    match candidateRows.getD row.key [] with
    | [found] =>
      if found != row then
        errors := errors.push s!"ROW_VALUE:{row.key.account}:{row.key.unit}"
    | _ => errors := errors.push s!"ROW_CARDINALITY:{row.key.account}:{row.key.unit}"
  if r.rows.any (fun row => !expectedKeys.contains row.key) then
    errors := errors.push "EXTRA_ROW"
  if !(decide (r.carryForward.Perm expected.carryForward)) then
    errors := errors.push "CARRY_FORWARD_MISMATCH"
  return errors

private def checkResponse (valid : Bool) (mismatches : Unit → Array String) : Json :=
  envelope true [("valid", toJson valid), ("errors", toJson (if valid then #[] else mismatches ()))]

private def handleRate (j : Json) (shouldCheck : Bool) : Except String Json := do
  fields j (["protocolVersion", "operation", "input"] ++ if shouldCheck then ["result"] else [])
  let input ← readField j "input" parseRateInput
  let expected := calculateRate input
  ensureRateAmounts expected
  if shouldCheck then
    let actual ← readField j "result" parseRateResult
    return checkResponse (checkRateAgainst expected actual) (fun _ => #["RATE_MISMATCH"])
  else
    return envelope true [("result", rateResultJson expected)]

private def parseClosingRule (j : Json) : Except String ClosingRule := do
  fields j ["temporaryAccounts", "clearingAccount", "entryId"]
  let temporaryAccounts ← readList j "temporaryAccounts" maxLedgerPostings identifier
  let clearingAccount ← readField j "clearingAccount" identifier
  ensure (temporaryAccounts.eraseDups.length == temporaryAccounts.length) "DUPLICATE_CLOSING_ACCOUNT"
  ensure (!temporaryAccounts.contains clearingAccount) "CLOSING_ACCOUNT_OVERLAP"
  return ⟨temporaryAccounts, clearingAccount, ← readField j "entryId" identifier⟩

private def parseClosingResult (j : Json) : Except String ClosingResult := do
  fields j ["closingEntries", "ledger"]
  return ⟨← readList j "closingEntries" 1 parseEntry, ← readField j "ledger" parseResult⟩

private def entryJson (entry : Entry) : Json := Json.mkObj
  [("id", toJson entry.id), ("postings", toJson (entry.postings.map postingJson))]

private def handleClosing (j : Json) (shouldCheck : Bool) : Except String Json := do
  fields j (["protocolVersion", "operation", "input", "closing"] ++ if shouldCheck then ["result"] else [])
  let input ← readField j "input" parseInput
  let rule ← readField j "closing" parseClosingRule
  ensure (!input.entries.any (·.id == rule.entryId)) "DUPLICATE_ENTRY_ID"
  let rows ← checkedRows input
  let entries := closingEntries rows rule
  ensure (input.entries.length + entries.length ≤ maxEntries) "LIMIT: at most 1000 entries after closing"
  let closed ← if entries.isEmpty then pure rows else checkedRows { input with entries := input.entries ++ entries }
  let expected : ClosingResult := ⟨entries, resultFromRows closed⟩
  if shouldCheck then
    let actual ← readField j "result" parseClosingResult
    return checkResponse (checkClosingAgainst expected actual) (fun _ => #["CLOSING_MISMATCH"])
  return envelope true [("result", Json.mkObj [("closingEntries", toJson (entries.map entryJson)),
    ("ledger", resultJson expected.ledger)])]

private def handle (j : Json) (requestBytes : Nat) : Except String Json := do
  let versionError := "PROTOCOL_VERSION: expected 1"
  let version ← naturalUpTo (← j.getObjVal? "protocolVersion") protocolVersion versionError
  ensure (version == protocolVersion) versionError
  let operation ← (← j.getObjVal? "operation").getStr?
  if operation == "calculateRate" || operation == "checkRate" then
    unless operation == "checkRate" do
      ensure (requestBytes ≤ maxCalculateRequestBytes) "LIMIT: calculateRate request exceeds 16 MiB"
    return ← handleRate j (operation == "checkRate")
  if operation == "calculateClosing" || operation == "checkClosing" then
    unless operation == "checkClosing" do
      ensure (requestBytes ≤ maxCalculateRequestBytes) "LIMIT: calculateClosing request exceeds 16 MiB"
    return ← handleClosing j (operation == "checkClosing")
  let (shouldCheck, shouldReport) ← match operation with
    | "calculate" => pure (false, false)
    | "check" => pure (true, false)
    | "calculateStatements" => pure (false, true)
    | "checkStatements" => pure (true, true)
    | _ => throw "OPERATION: expected calculate, check, calculateStatements, checkStatements, calculateRate, checkRate, calculateClosing, or checkClosing"
  unless shouldCheck do
    ensure (requestBytes ≤ maxCalculateRequestBytes) s!"LIMIT: {operation} request exceeds 16 MiB"
  let reportingFields := if shouldReport then ["reporting"] else []
  let resultFields := if shouldCheck then ["result"] else []
  fields j (["protocolVersion", "operation", "input"] ++ reportingFields ++ resultFields)
  let input ← readField j "input" parseInput
  let rows ← checkedRows input
  if shouldReport then
    let reporting ← readField j "reporting" parseReporting
    let statements ← statementsFromRows input rows reporting
    ensureStatementAmounts statements
    if shouldCheck then
      let actual ← readField j "result" parseStatementResult
      return checkResponse (checkStatementsAgainst statements actual) (fun _ => statementDiagnostics statements actual)
    else
      return envelope true [("result", statementResultJson statements)]
  else
    let reference := resultFromRows rows
    if shouldCheck then
      let actual ← readField j "result" parseResult
      return checkResponse (checkAgainst reference actual) (fun _ => diagnostics reference actual)
    else
      return envelope true [("result", resultJson reference)]

def errorResponse (error : String) : Json :=
  envelope false [("error", toJson error)]

def response (text : String) : Json :=
  let requestBytes := text.utf8ByteSize
  let result := do
    ensure (requestBytes ≤ maxCheckRequestBytes) requestLimitError
    let request ← Json.parse text
    handle request requestBytes
  match result with
  | .ok value => value
  | .error error => errorResponse error

end AccountingCore.Protocol
