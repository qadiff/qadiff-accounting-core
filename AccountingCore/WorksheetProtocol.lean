import AccountingCore.LedgerProtocol
import AccountingCore.RateProtocol
import AccountingCore.StatementProtocol
import AccountingCore.Worksheet

/-! Worksheet views, entry totals and cost-volume-profit tables on the wire. -/
namespace AccountingCore.Protocol
open Lean

private def pairJson (debitName creditName : String) (pair : Int × Int) : List (String × Json) :=
  [(debitName, amountJson pair.1), (creditName, amountJson pair.2)]

private def worksheetColumns (r : WorksheetRow) : List (String × Json) :=
  pairJson "trialDebit" "trialCredit" r.trial ++ pairJson "adjustmentDebit" "adjustmentCredit" r.adjustment ++
    pairJson "incomeDebit" "incomeCredit" r.income ++ pairJson "positionDebit" "positionCredit" r.position

private def sumPairs (pairs : List (Int × Int)) : Int × Int := ((pairs.map (·.1)).sum, (pairs.map (·.2)).sum)

private def addPair (a b : Int × Int) : Int × Int := (a.1 + b.1, a.2 + b.2)

/-- One unit's worksheet: rows, the profit line, column totals and trial-balance totals. -/
private def unitWorksheet (input : Input) (rows : List Row) (adjusting : String → Bool)
    (kindOf : String → AccountKind) (unit : String) : Json × List Int :=
  let sheet := worksheetRows input adjusting kindOf unit
  let profit := worksheetProfit sheet
  let line : WorksheetRow := ⟨⟨"", unit⟩, (0, 0), (0, 0), sides profit, sides (-profit)⟩
  let totals : WorksheetRow := ⟨⟨"", unit⟩, sumPairs (sheet.map (·.trial)), sumPairs (sheet.map (·.adjustment)),
    addPair (sumPairs (sheet.map (·.income))) line.income, addPair (sumPairs (sheet.map (·.position))) line.position⟩
  let unitRows := rows.filter (·.key.unit == unit)
  let trial := [(unitRows.map (·.opening)).sum, (unitRows.map (·.debit)).sum, (unitRows.map (·.credit)).sum,
    (unitRows.map (·.closing)).sum]
  let amounts := profit :: trial ++ [totals.trial.1, totals.trial.2, totals.adjustment.1, totals.adjustment.2,
    totals.income.1, totals.income.2, totals.position.1, totals.position.2]
  (Json.mkObj [("unit", toJson unit),
    ("rows", toJson (sheet.map fun r => Json.mkObj ([("account", toJson r.key.account)] ++ worksheetColumns r))),
    ("profit", amountJson profit),
    ("profitLine", Json.mkObj (pairJson "incomeDebit" "incomeCredit" line.income ++
      pairJson "positionDebit" "positionCredit" line.position)),
    ("totals", Json.mkObj (worksheetColumns totals)),
    ("trialBalance", Json.mkObj (List.zip ["opening", "debit", "credit", "closing"] (trial.map amountJson)))], amounts)

private def entryTotalsJson (units : List UnitDef) (entries : List Entry) : List Json :=
  entries.flatMap fun entry => (units.filter fun u => entry.postings.any (·.key.unit == u.id)).map fun u =>
    let (debit, credit) := entryTotals entry u.id
    Json.mkObj [("entry", toJson entry.id), ("unit", toJson u.id), ("debit", amountJson debit),
      ("credit", amountJson credit), ("balanced", toJson (debit == credit))]

/-- Statements, trial balance, the eight-column worksheet, account ledgers and entry totals of a
validated ledger, with `adjustingEntries` in the adjustment columns. -/
def handleWorksheet (j : Json) : Except String Json := do
  fields j ["protocolVersion", "operation", "input", "reporting", "adjustingEntries"]
  let input ← readField j "input" parseInput
  let reporting ← readField j "reporting" parseReporting
  let adjusting ← readList j "adjustingEntries" maxEntries identifier
  ensure (adjusting.eraseDups.length == adjusting.length && adjusting.all fun id => input.entries.any (·.id == id))
    "ADJUSTING_ENTRIES: ids must be distinct entries of the input"
  let rows ← checkedRows input
  let statements ← statementsFromRows input rows reporting
  ensureStatementAmounts statements
  let kindOf (account : String) : AccountKind :=
    ((reporting.accounts.find? (·.account == account)).map (·.kind)).getD .asset
  let sheets := input.units.map fun u => unitWorksheet input rows (adjusting.contains ·) kindOf u.id
  let ledgers := (keys input).map fun k =>
    let opening := net input.opening k
    let lines := ledgerLines k opening input.entries
    (Json.mkObj [("account", toJson k.account), ("unit", toJson k.unit), ("opening", amountJson opening),
      ("lines", toJson (lines.map fun l => Json.mkObj [("entry", toJson l.entry), ("debit", amountJson l.debit),
        ("credit", amountJson l.credit), ("balance", amountJson l.balance)])),
      ("closing", amountJson (ledgerEnd opening lines))], lines.flatMap fun l => [l.balance])
  ensure ((sheets.flatMap (·.2) ++ ledgers.flatMap (·.2)).all amountFits)
    "LIMIT_RESULT: worksheet amount exceeds 1024 characters"
  return Json.mkObj [("statements", (statementResultJson statements).getObjValD "statements"),
    ("ledger", resultJson (resultFromRows rows)), ("worksheets", toJson (sheets.map (·.1))),
    ("accountLedgers", toJson (ledgers.map (·.1))), ("entryTotals", toJson (entryTotalsJson input.units input.entries))]

/-- Debit and credit totals of draft entries in each unit they use. The entries need not balance. -/
def handleEntryTotals (j : Json) : Except String Json := do
  fields j ["protocolVersion", "operation", "units", "entries"]
  let units ← readList j "units" 100 parseUnit
  let entries ← readList j "entries" maxEntries parseEntry
  let unitIds := units.map (·.id)
  let entryIds := entries.map (·.id)
  ensure (!unitIds.isEmpty && unitIds.eraseDups.length == unitIds.length) "UNIT_DEFINITIONS: units must be nonempty and unique"
  ensure (entryIds.eraseDups.length == entryIds.length) "DUPLICATE_ENTRY_ID"
  ensure ((entries.map (·.postings.length)).sum ≤ maxLedgerPostings) "LIMIT: at most 20000 postings"
  ensure (entries.all fun e => e.postings.all fun p => unitIds.contains p.key.unit) "UNKNOWN_UNIT"
  let totals := entryTotalsJson units entries
  ensure (entries.all fun e => units.all fun u => let (d, c) := entryTotals e u.id; amountFits d && amountFits c)
    "LIMIT_RESULT: entry total exceeds 1024 characters"
  return Json.mkObj [("totals", toJson totals)]

private def fraction (value : Rat) (rule : RoundingRule) : Json :=
  Json.mkObj [("numerator", amountJson value.num), ("denominator", amountJson value.den),
    ("amount", amountJson (roundRational (value.num * 10 ^ rule.scale) value.den rule.mode)), ("scale", toJson rule.scale)]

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
  return Json.mkObj ([("rows", toJson rows),
    ("maxAmount", amountJson (max (model.sales maxQuantity) (model.totalCost maxQuantity)))] ++
    match breakEven with
    | some point => [("breakEven", point)]
    | none => [])

end AccountingCore.Protocol
