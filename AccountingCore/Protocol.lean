import AccountingCore
import AccountingCore.StatementProtocol

namespace AccountingCore.Protocol
open Lean

def maxCalculateRequestBytes : Nat := 16 * 1024 * 1024
def maxCheckRequestBytes : Nat := 256 * 1024 * 1024
def requestLimitError : String := "LIMIT: request exceeds 256 MiB"

private def protocolVersion : Nat := 1

private def envelope (ok : Bool) (payload : List (String × Json)) : Json :=
  Json.mkObj ([("protocolVersion", toJson protocolVersion), ("ok", toJson ok)] ++ payload)

def parsePosting (j : Json) : Except String Posting := do
  fields j ["account", "unit", "amount"]
  pure { key := ← parseKey j, amount := ← amount (← j.getObjVal? "amount") }

def parseUnit (j : Json) : Except String UnitDef := do
  fields j ["id", "scale"]
  let scale ← naturalUpTo (← j.getObjVal? "scale") 18
    "UNIT_SCALE: expected a whole JSON number from 0 to 18"
  pure { id := ← identifier (← j.getObjVal? "id"), scale }

def parseEntry (j : Json) : Except String Entry := do
  fields j ["id", "postings"]
  let postings ← list (← j.getObjVal? "postings") maxLedgerPostings parsePosting
  ensure (!postings.isEmpty) "EMPTY_ENTRY: at least one posting is required"
  pure { id := ← identifier (← j.getObjVal? "id"), postings }

def parseInput (j : Json) : Except String Input := do
  fields j ["units", "opening", "entries"]
  pure { units := ← list (← j.getObjVal? "units") 100 parseUnit,
         opening := ← list (← j.getObjVal? "opening") maxLedgerPostings parsePosting,
         entries := ← list (← j.getObjVal? "entries") 1000 parseEntry }

/-- Ledger and statement operations use the same admission rules and trial balance. -/
private def checkedReference (i : Input) : Except String Result := do
  validateLedger i
  let reference := calculate i
  ensure (reference.rows.all fun r =>
    [r.opening, r.debit, r.credit, r.closing].all amountFits)
    "LIMIT_RESULT: aggregate amount exceeds 1024 characters"
  pure reference

def parseRow (j : Json) : Except String Row := do
  fields j ["account", "unit", "opening", "debit", "credit", "closing"]
  pure { key := ← parseKey j,
         opening := ← amount (← j.getObjVal? "opening"),
         debit := ← amount (← j.getObjVal? "debit"),
         credit := ← amount (← j.getObjVal? "credit"),
         closing := ← amount (← j.getObjVal? "closing") }

def parseResult (j : Json) : Except String Result := do
  fields j ["rows", "carryForward"]
  pure { rows := ← list (← j.getObjVal? "rows") maxLedgerPostings parseRow,
         carryForward := ← list (← j.getObjVal? "carryForward") maxLedgerPostings parsePosting }

def postingJson (p : Posting) : Json := Json.mkObj
  [("account", toJson p.key.account), ("unit", toJson p.key.unit), ("amount", amountJson p.amount)]

def rowJson (r : Row) : Json := Json.mkObj
  [("account", toJson r.key.account), ("unit", toJson r.key.unit),
   ("opening", amountJson r.opening), ("debit", amountJson r.debit),
   ("credit", amountJson r.credit), ("closing", amountJson r.closing)]

def resultJson (r : Result) : Json := Json.mkObj
  [("rows", toJson (r.rows.map rowJson)), ("carryForward", toJson (r.carryForward.map postingJson))]

private def diagnostics (expected r : Result) : Array String := Id.run do
  let mut errors := #[]
  for row in expected.rows do
    match r.rows.filter (fun x => x.key == row.key) with
    | [found] =>
      if found != row then
        errors := errors.push s!"ROW_VALUE:{row.key.account}:{row.key.unit}"
    | _ => errors := errors.push s!"ROW_CARDINALITY:{row.key.account}:{row.key.unit}"
  if r.rows.any (fun row => !(expected.rows.any fun x => x.key == row.key)) then
    errors := errors.push "EXTRA_ROW"
  if !(decide (r.carryForward.Perm expected.carryForward)) then
    errors := errors.push "CARRY_FORWARD_MISMATCH"
  return errors

private def checkResponse (valid : Bool) (mismatches : Unit → Array String) : Json :=
  envelope true [("valid", toJson valid), ("errors", toJson (if valid then #[] else mismatches ()))]

private def handle (j : Json) (requestBytes : Nat) : Except String Json := do
  let versionError := "PROTOCOL_VERSION: expected 1"
  let version ← naturalUpTo (← j.getObjVal? "protocolVersion") protocolVersion versionError
  ensure (version == protocolVersion) versionError
  let operation ← (← j.getObjVal? "operation").getStr?
  let (shouldCheck, shouldReport) ← match operation with
    | "calculate" => pure (false, false)
    | "check" => pure (true, false)
    | "calculateStatements" => pure (false, true)
    | "checkStatements" => pure (true, true)
    | _ => throw "OPERATION: expected calculate, check, calculateStatements, or checkStatements"
  unless shouldCheck do
    ensure (requestBytes ≤ maxCalculateRequestBytes) s!"LIMIT: {operation} request exceeds 16 MiB"
  let reportingFields := if shouldReport then ["reporting"] else []
  let resultFields := if shouldCheck then ["result"] else []
  fields j (["protocolVersion", "operation", "input"] ++ reportingFields ++ resultFields)
  let input ← parseInput (← j.getObjVal? "input")
  let reference ← checkedReference input
  if shouldReport then
    let reporting ← readField j "reporting" parseReporting
    let statements ← statementsFromLedger input reference reporting
    ensureStatementAmounts statements
    if shouldCheck then
      let actual ← readField j "result" parseStatementResult
      return checkResponse (checkStatementsAgainst statements actual) (fun _ => statementDiagnostics statements actual)
    else
      return envelope true [("result", statementResultJson statements)]
  else if shouldCheck then
    let actual ← parseResult (← j.getObjVal? "result")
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
