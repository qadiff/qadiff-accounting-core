import AccountingCore.LedgerProtocol
import AccountingCore.RateProtocol
import AccountingCore.StatementProtocol
import AccountingCore.Worksheet

/-! Worksheet views, entry totals and cost-volume-profit tables on the wire. -/
namespace AccountingCore.Protocol
open Lean

private def pairJson (debitName creditName : String) (pair : Int × Int) : List (String × Json) :=
  [(debitName, amountJson pair.1), (creditName, amountJson pair.2)]

private def columnsJson (trial adjustment income position : Int × Int) : List (String × Json) :=
  pairJson "trialDebit" "trialCredit" trial ++ pairJson "adjustmentDebit" "adjustmentCredit" adjustment ++
    pairJson "incomeDebit" "incomeCredit" income ++ pairJson "positionDebit" "positionCredit" position

private def total (pairs : List (Int × Int)) : Int × Int := ((pairs.map (·.1)).sum, (pairs.map (·.2)).sum)

/-- One unit's worksheet with its profit line, column totals and trial-balance totals, and every
amount it shows. -/
private def unitWorksheet (sheet : List WorksheetRow) (unitRows : List Row) (statement : UnitStatements) :
    Json × List Int :=
  let profit := worksheetProfit sheet
  let line := (sides profit, sides (-profit))
  let columns := [total (sheet.map (·.trial)), total (sheet.map (·.adjustment)),
    total (line.1 :: sheet.map (·.income)), total (line.2 :: sheet.map (·.position))]
  let trial := [(unitRows.map (·.opening)).sum, (unitRows.map (·.debit)).sum, (unitRows.map (·.credit)).sum,
    (unitRows.map (·.closing)).sum]
  let liabilitiesAndEquity := statement.balanceSheet.liabilities.total + statement.balanceSheet.totalEquity
  (Json.mkObj [("unit", toJson statement.unit),
    ("rows", toJson (sheet.map fun r =>
      Json.mkObj (("account", toJson r.key.account) :: columnsJson r.trial r.adjustment r.income r.position))),
    ("profit", amountJson profit),
    ("profitLine", Json.mkObj (pairJson "incomeDebit" "incomeCredit" line.1 ++
      pairJson "positionDebit" "positionCredit" line.2)),
    ("totals", Json.mkObj (columnsJson columns[0]! columns[1]! columns[2]! columns[3]!)),
    ("trialBalance", Json.mkObj (List.zip ["opening", "debit", "credit", "closing"] (trial.map amountJson))),
    ("liabilitiesAndEquity", amountJson liabilitiesAndEquity)],
   profit :: liabilitiesAndEquity :: trial ++ columns.flatMap fun (debit, credit) => [debit, credit])

private def entryTotalsJson (units : List UnitDef) (entries : List Entry) : List Json :=
  entries.flatMap fun entry => (units.filter fun u => entry.postings.any (·.key.unit == u.id)).map fun u =>
    let (debit, credit) := entryTotals entry u.id
    Json.mkObj [("entry", toJson entry.id), ("unit", toJson u.id), ("debit", amountJson debit),
      ("credit", amountJson credit), ("balanced", toJson (debit == credit))]

/-- Statements, trial balance, the eight-column worksheet, account ledgers and entry totals of a
validated ledger, with `adjustingEntries` in the adjustment columns. `checked_worksheet_views` proves that the
lists it builds the worksheets and account ledgers from are `worksheetRows` and `ledgerLines` of that ledger,
for any adjusting test and account kinds, including those it passes. The profit line, column totals, ledger closings and JSON
are assembled from those lists here, outside that theorem. -/
def handleWorksheet (j : Json) : Except String Json := do
  fields j ["protocolVersion", "operation", "input", "reporting", "adjustingEntries"]
  let input ← readField j "input" parseInput
  let reporting ← readField j "reporting" parseReporting
  let adjusting ← readList j "adjustingEntries" maxEntries identifier
  let adjustingIds := Std.HashSet.ofList adjusting
  ensure (adjustingIds.size == adjusting.length && adjusting.all fun id => input.entries.any (·.id == id))
    "ADJUSTING_ENTRIES: ids must be distinct entries of the input"
  let rows ← checkedRows input
  let statements ← statementsFromRows input rows reporting
  ensureStatementAmounts statements
  let kinds := Std.HashMap.ofList (reporting.accounts.map fun a => (a.account, a.kind))
  let (worksheets, accountLines) := worksheetViews input rows adjustingIds.contains (kinds.getD · .asset)
    (statements.statements.map (·.unit))
  let sheets := (statements.statements.zip worksheets).map fun (statement, sheet) =>
    unitWorksheet sheet (rows.filter (·.key.unit == statement.unit)) statement
  let ledgers := (rows.zip accountLines).map fun (row, lines) =>
    Json.mkObj [("account", toJson row.key.account), ("unit", toJson row.key.unit), ("opening", amountJson row.opening),
      ("lines", toJson (lines.map fun (l : LedgerLine) => Json.mkObj [("entry", toJson l.entry), ("debit", amountJson l.debit),
        ("credit", amountJson l.credit), ("balance", amountJson l.balance)])),
      ("closing", amountJson (ledgerEnd row.opening lines))]
  ensure ((sheets.flatMap (·.2)).all amountFits) "LIMIT_RESULT: worksheet amount exceeds 1024 characters"
  return Json.mkObj [("statements", (statementResultJson statements).getObjValD "statements"),
    ("ledger", resultJson (resultFromRows rows)), ("worksheets", toJson (sheets.map (·.1))),
    ("accountLedgers", toJson ledgers), ("entryTotals", toJson (entryTotalsJson input.units input.entries))]

/-- The lists `calculateWorksheet` builds its worksheets and account ledgers from are the reference views of
the validated ledger, for any adjusting test, account kinds and units: `worksheetRows` for each unit and
`ledgerLines` for each trial-balance row. -/
theorem checked_worksheet_views {i : Input} {rows : List Row} (checked : checkedRows i = .ok rows)
    (adjusting : String → Bool) (kindOf : String → AccountKind) (units : List String) :
    worksheetViews i rows adjusting kindOf units =
      (units.map (worksheetRows i adjusting kindOf), rows.map fun row => ledgerLines row.key row.opening i.entries) := by
  obtain ⟨-, rfl⟩ := checkedRows_ok checked
  exact worksheetViews_eq i adjusting kindOf units

/-- Every posting of the entries as nonnegative debit and credit columns, in entry and posting order. -/
private def postingColumnsJson (entries : List Entry) : List Json :=
  entries.flatMap fun entry => entry.postings.map fun p =>
    let (debit, credit) := sides p.amount
    Json.mkObj [("entry", toJson entry.id), ("account", toJson p.key.account), ("unit", toJson p.key.unit),
      ("debit", amountJson debit), ("credit", amountJson credit)]

/-- Debit and credit totals of draft entries in each unit they use, and each posting as debit and credit
columns. The entries need not balance. -/
def handleEntryTotals (j : Json) : Except String Json := do
  fields j ["protocolVersion", "operation", "units", "entries"]
  let units ← readList j "units" 100 parseUnit
  let entries ← readList j "entries" maxEntries parseEntry
  -- The ledger's shape rules apply; only the balance requirement is dropped.
  validateShape { units, opening := [], entries }
  let totals := entryTotalsJson units entries
  ensure (entries.all fun e => units.all fun u => let (d, c) := entryTotals e u.id; amountFits d && amountFits c)
    "LIMIT_RESULT: entry total exceeds 1024 characters"
  return Json.mkObj [("totals", toJson totals), ("lines", toJson (postingColumnsJson entries))]

private def fraction (value : Rat) (rule : RoundingRule) : Json :=
  Json.mkObj [("numerator", amountJson value.num), ("denominator", amountJson value.den),
    ("amount", amountJson (roundFraction value rule)), ("scale", toJson rule.scale)]

private def boundedAmount (j : Json) : Except String Int := do
  ensure ((← j.getStr?).length ≤ 64) "CVP_AMOUNT: expected at most 64 characters"
  amount j

/-- Sales, total cost and profit for each quantity from zero to `maxQuantity`, and the break-even point. -/
def handleCostVolumeProfit (j : Json) : Except String Json := do
  fields j ["protocolVersion", "operation", "price", "variableCost", "fixedCost", "maxQuantity", "rounding"]
  let model : CostVolumeProfit := ⟨← readField j "price" boundedAmount, ← readField j "variableCost" boundedAmount,
    ← readField j "fixedCost" boundedAmount⟩
  let maxQuantity ← naturalUpTo (← j.getObjVal? "maxQuantity") 100000 "CVP_QUANTITY: expected a whole number from 0 to 100000"
  let rule ← readField j "rounding" parseRounding
  let rows := (List.range (maxQuantity + 1)).map fun (q : Nat) =>
    let quantity : Int := q
    Json.mkObj [("quantity", toJson quantity), ("sales", amountJson (model.sales quantity)),
      ("totalCost", amountJson (model.totalCost quantity)), ("profit", amountJson (model.profit quantity))]
  let breakEven := model.breakEven.map fun q => Json.mkObj [("quantity", fraction q rule),
    ("sales", fraction ((model.price : Rat) * q) rule)]
  let maxAmount := max (model.sales maxQuantity) (model.totalCost maxQuantity)
  let ticks := (List.range 5).map fun (k : Nat) => roundRational (maxAmount * k) 4 rule.mode
  return Json.mkObj ([("rows", toJson rows), ("maxAmount", amountJson maxAmount),
    ("ticks", toJson (ticks.map amountJson))] ++
    match breakEven with
    | some point => [("breakEven", point)]
    | none => [])

end AccountingCore.Protocol
