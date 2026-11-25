import AccountingCore
import AccountingCore.ExpressionProtocol
import AccountingCore.LedgerProtocol
import AccountingCore.RateProtocol
import AccountingCore.RegisterProtocol
import AccountingCore.StatementProtocol
import AccountingCore.WorksheetProtocol

namespace AccountingCore.Protocol
open Lean

def maxCalculateRequestBytes : Nat := 16 * 1024 * 1024
def maxCheckRequestBytes : Nat := 256 * 1024 * 1024
def requestLimitError : String := "LIMIT: request exceeds 256 MiB"

private def protocolVersion : Nat := 1

private def envelope (ok : Bool) (payload : List (String × Json)) : Json :=
  Json.mkObj ([("protocolVersion", toJson protocolVersion), ("ok", toJson ok)] ++ payload)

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
  if !isPerm r.carryForward expected.carryForward then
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
  return ⟨← readList j "temporaryAccounts" maxLedgerPostings identifier, ← readField j "clearingAccount" identifier,
    ← readField j "entryId" identifier⟩

private def parseClosingResult (j : Json) : Except String ClosingResult := do
  fields j ["closingEntries", "ledger"]
  return ⟨← readList j "closingEntries" 1 parseEntry, ← readField j "ledger" parseResult⟩

/-- Check the rule against the validated input, then return the closing entry and the trial balance
of the expanded ledger. -/
def closeLedger (input : Input) (rule : ClosingRule) : Except String (List Entry × List Row) := do
  ensure (distinct rule.temporaryAccounts) "DUPLICATE_CLOSING_ACCOUNT"
  ensure (!rule.temporaryAccounts.contains rule.clearingAccount) "CLOSING_ACCOUNT_OVERLAP"
  ensure (!input.entries.any (·.id == rule.entryId)) "DUPLICATE_ENTRY_ID"
  let entries := closingEntries (← checkedRows input) rule
  ensure (input.entries.length + entries.length ≤ maxEntries) "LIMIT: at most 1000 entries after closing"
  let closed ← checkedRows { input with entries := input.entries ++ entries }
  -- A transfer negates a balance, so a positive balance of 1024 digits needs 1025 characters.
  ensure (entries.all fun e => e.postings.all fun p => amountFits p.amount)
    "LIMIT_RESULT: closing transfer exceeds 1024 characters"
  return (entries, closed)

private def handleClosing (j : Json) (shouldCheck : Bool) : Except String Json := do
  fields j (["protocolVersion", "operation", "input", "closing"] ++ if shouldCheck then ["result"] else [])
  let input ← readField j "input" parseInput
  let rule ← readField j "closing" parseClosingRule
  let (entries, closed) ← closeLedger input rule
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
  let byOperation : List (String × (Json → Except String Json)) :=
    [("calculateWorksheet", handleWorksheet), ("calculateEntryTotals", handleEntryTotals),
     ("calculateCostVolumeProfit", handleCostVolumeProfit)]
  if let some (_, handler) := byOperation.find? (·.1 == operation) then
    ensure (requestBytes ≤ maxCalculateRequestBytes) s!"LIMIT: {operation} request exceeds 16 MiB"
    return envelope true [("result", ← handler j)]
  if operation == "calculateExpressions" then
    ensure (requestBytes ≤ maxCalculateRequestBytes) "LIMIT: calculateExpressions request exceeds 16 MiB"
    return envelope true [("result", ← handleExpressions j)]
  if operation == "calculateRegister" then
    ensure (requestBytes ≤ maxCalculateRequestBytes) "LIMIT: calculateRegister request exceeds 16 MiB"
    return envelope true [("result", ← handleRegister j)]
  if operation == "calculateClosing" || operation == "checkClosing" then
    unless operation == "checkClosing" do
      ensure (requestBytes ≤ maxCalculateRequestBytes) "LIMIT: calculateClosing request exceeds 16 MiB"
    return ← handleClosing j (operation == "checkClosing")
  let (shouldCheck, shouldReport) ← match operation with
    | "calculate" => pure (false, false)
    | "check" => pure (true, false)
    | "calculateStatements" => pure (false, true)
    | "checkStatements" => pure (true, true)
    | _ => throw "OPERATION: expected calculate, check, calculateStatements, checkStatements, calculateRate, checkRate, calculateClosing, checkClosing, calculateRegister, calculateExpressions, calculateWorksheet, calculateEntryTotals, or calculateCostVolumeProfit"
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

/-! ## The executed paths satisfy the ledger theorems -/

/-- Every balance sheet returned by `calculateStatements` and checked by `checkStatements` balances. -/
theorem checked_statements_balanced {i : Input} {rows : List Row} {r : Reporting} {s : StatementResult}
    (checked : checkedRows i = .ok rows) (h : statementsFromRows i rows r = .ok s) :
    ∀ st ∈ s.statements,
      st.balanceSheet.assets.total = st.balanceSheet.liabilities.total + st.balanceSheet.totalEquity := by
  obtain ⟨valid, rfl⟩ := checkedRows_ok checked
  exact statementsFromRows_balanced valid h

/-- Every cash flow summary that `calculateStatements` returns and `checkStatements` uses as its reference reconciles. -/
theorem checked_statements_reconciled {i : Input} {rows : List Row} {r : Reporting} {s : StatementResult}
    (checked : checkedRows i = .ok rows) (h : statementsFromRows i rows r = .ok s) :
    ∀ st ∈ s.statements, st.cashFlow.openingCash + st.cashFlow.netChange = st.cashFlow.closingCash := by
  obtain ⟨-, rfl⟩ := checkedRows_ok checked
  exact statementsFromRows_reconciled h

/-- A successful closing operation separates the clearing account and returns the closing entry
and trial balance of `closedInput`. -/
theorem closeLedger_ok {input : Input} {rule : ClosingRule} {entries : List Entry} {closed : List Row}
    (h : closeLedger input rule = .ok (entries, closed)) :
    rule.clearingAccount ∉ rule.temporaryAccounts ∧ entries = closingEntries (specifiedRows input) rule ∧
      closed = specifiedRows (closedInput input rule) := by
  obtain ⟨-, h⟩ := ensure_bind_ok h
  obtain ⟨separate, h⟩ := ensure_bind_ok h
  obtain ⟨-, h⟩ := ensure_bind_ok h
  obtain ⟨_, checked, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := checkedRows_ok checked
  obtain ⟨-, h⟩ := ensure_bind_ok h
  obtain ⟨_, expanded, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := ensure_bind_ok h
  cases h
  exact ⟨by simpa [List.contains_iff_mem] using separate, rfl, (checkedRows_ok expanded).2⟩

/-- After a successful closing operation every selected account has a zero post-closing balance. -/
theorem closed_rows_clear {input : Input} {rule : ClosingRule} {entries : List Entry} {closed : List Row}
    (h : closeLedger input rule = .ok (entries, closed)) :
    ∀ row ∈ closed, row.key.account ∈ rule.temporaryAccounts → row.closing = 0 := by
  obtain ⟨separate, -, rows⟩ := closeLedger_ok h
  intro row hrow temporary
  rw [rows, specifiedRows_eq] at hrow
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hrow
  exact closing_clears_temporary input rule temporary separate

def errorResponse (error : String) : Json :=
  envelope false [("error", toJson error)]

def response (text : String) : Json :=
  let requestBytes := text.utf8ByteSize
  let result := do
    ensure (requestBytes ≤ maxCheckRequestBytes) requestLimitError
    let answer ← handle (← parseJson text) requestBytes
    -- One check for every operation, so no amount in a successful response exceeds the §1 limit.
    ensure (stringsFit answer) "LIMIT_RESULT: result amount exceeds 1024 characters"
    pure answer
  match result with
  | .ok value => value
  | .error error => errorResponse error

end AccountingCore.Protocol
