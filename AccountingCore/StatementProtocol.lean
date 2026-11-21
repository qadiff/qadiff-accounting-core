import AccountingCore.Statements
import AccountingCore.Wire

namespace AccountingCore.Protocol
open Lean

private def readAmount (j : Json) (name : String) : Except String Int :=
  readField j name amount

private def accountKind (j : Json) : Except String AccountKind := do
  match ← j.getStr? with
  | "cash" => pure .cash
  | "asset" => pure .asset
  | "liability" => pure .liability
  | "equity" => pure .equity
  | "revenue" => pure .revenue
  | "expense" => pure .expense
  | _ => throw "ACCOUNT_KIND: expected cash, asset, liability, equity, revenue, or expense"

private def cashActivity (j : Json) : Except String CashActivity := do
  match ← j.getStr? with
  | "operating" => pure .operating
  | "investing" => pure .investing
  | "financing" => pure .financing
  | "transfer" => pure .transfer
  | _ => throw "CASH_ACTIVITY: expected operating, investing, financing, or transfer"

private def parseAccount (j : Json) : Except String AccountClassification := do
  fields j ["account", "kind"]
  return ⟨← readField j "account" identifier, ← readField j "kind" accountKind⟩

private def parseCashPart (j : Json) : Except String CashPart := do
  fields j ["activity", "amount"]
  return ⟨← readField j "activity" cashActivity, ← readAmount j "amount"⟩

private def parseAllocation (j : Json) : Except String CashAllocation := do
  fields j ["entryId", "postingIndex", "parts"]
  let entryId ← readField j "entryId" identifier
  let postingIndex ← naturalUpTo (← j.getObjVal? "postingIndex") (maxLedgerPostings - 1)
    "POSTING_INDEX: expected a whole JSON number from 0 to 19999"
  let parts ← readField j "parts" (list · 4 parseCashPart)
  ensure (!parts.isEmpty) "CASH_ALLOCATION_PARTS: at least one part is required"
  return { entryId, postingIndex, parts }

def parseReporting (j : Json) : Except String Reporting := do
  fields j ["accounts", "cashAllocations"]
  return { accounts := ← readField j "accounts" (list · maxLedgerPostings parseAccount),
           cashAllocations := ← readField j "cashAllocations" (list · maxLedgerPostings parseAllocation) }

private def parseLine (j : Json) : Except String StatementLine := do
  fields j ["account", "amount"]
  return ⟨← readField j "account" identifier, ← readAmount j "amount"⟩

private def parseSection (j : Json) : Except String StatementSection := do
  fields j ["lines", "total"]
  return { lines := ← readField j "lines" (list · maxLedgerPostings parseLine),
           total := ← readAmount j "total" }

private def parseProfitAndLoss (j : Json) : Except String ProfitAndLoss := do
  fields j ["revenue", "expenses", "netIncome"]
  return { revenue := ← readField j "revenue" parseSection,
           expenses := ← readField j "expenses" parseSection,
           netIncome := ← readAmount j "netIncome" }

private def parseBalanceSheet (j : Json) : Except String BalanceSheet := do
  fields j ["assets", "liabilities", "equity", "openingUnclosedIncome",
            "periodNetIncome", "totalEquity", "cashAndEquivalents"]
  return { assets := ← readField j "assets" parseSection,
           liabilities := ← readField j "liabilities" parseSection,
           equity := ← readField j "equity" parseSection,
           openingUnclosedIncome := ← readAmount j "openingUnclosedIncome",
           periodNetIncome := ← readAmount j "periodNetIncome",
           totalEquity := ← readAmount j "totalEquity",
           cashAndEquivalents := ← readAmount j "cashAndEquivalents" }

private def parseCashFlow (j : Json) : Except String CashFlow := do
  fields j ["openingCash", "operating", "investing", "financing", "netChange", "closingCash"]
  return { openingCash := ← readAmount j "openingCash", operating := ← readAmount j "operating",
           investing := ← readAmount j "investing", financing := ← readAmount j "financing",
           netChange := ← readAmount j "netChange", closingCash := ← readAmount j "closingCash" }

private def parseUnitStatements (j : Json) : Except String UnitStatements := do
  fields j ["unit", "profitAndLoss", "balanceSheet", "cashFlow"]
  return { unit := ← readField j "unit" identifier,
           profitAndLoss := ← readField j "profitAndLoss" parseProfitAndLoss,
           balanceSheet := ← readField j "balanceSheet" parseBalanceSheet,
           cashFlow := ← readField j "cashFlow" parseCashFlow }

private def sections (r : UnitStatements) : List StatementSection :=
  let pl := r.profitAndLoss
  let bs := r.balanceSheet
  [pl.revenue, pl.expenses, bs.assets, bs.liabilities, bs.equity]

def parseStatementResult (j : Json) : Except String StatementResult := do
  fields j ["statements"]
  let statements ← readField j "statements" (list · 100 parseUnitStatements)
  let lineCount := (statements.flatMap sections |>.map fun s => s.lines.length).sum
  ensure (lineCount ≤ maxLedgerPostings) "LIMIT: at most 20000 statement lines"
  return { statements }

private def sectionJson (s : StatementSection) : Json :=
  let lines := s.lines.map fun l => Json.mkObj [("account", toJson l.account), ("amount", amountJson l.amount)]
  Json.mkObj [("lines", toJson lines), ("total", amountJson s.total)]

private def profitAndLossJson (pl : ProfitAndLoss) : Json :=
  Json.mkObj [("revenue", sectionJson pl.revenue), ("expenses", sectionJson pl.expenses),
              ("netIncome", amountJson pl.netIncome)]

private def balanceSheetAmounts (bs : BalanceSheet) : List (String × Int) :=
  [("openingUnclosedIncome", bs.openingUnclosedIncome), ("periodNetIncome", bs.periodNetIncome),
   ("totalEquity", bs.totalEquity), ("cashAndEquivalents", bs.cashAndEquivalents)]

private def cashFlowAmounts (cf : CashFlow) : List (String × Int) :=
  [("openingCash", cf.openingCash), ("operating", cf.operating), ("investing", cf.investing),
   ("financing", cf.financing), ("netChange", cf.netChange), ("closingCash", cf.closingCash)]

private def jsonAmounts (pairs : List (String × Int)) : List (String × Json) :=
  pairs.map fun (name, value) => (name, amountJson value)

private def unitStatementsJson (r : UnitStatements) : Json :=
  let bs := r.balanceSheet
  let bsJson := Json.mkObj ([
    ("assets", sectionJson bs.assets), ("liabilities", sectionJson bs.liabilities), ("equity", sectionJson bs.equity)
  ] ++ jsonAmounts (balanceSheetAmounts bs))
  Json.mkObj [("unit", toJson r.unit), ("profitAndLoss", profitAndLossJson r.profitAndLoss), ("balanceSheet", bsJson),
              ("cashFlow", Json.mkObj (jsonAmounts (cashFlowAmounts r.cashFlow)))]

def statementResultJson (r : StatementResult) : Json :=
  Json.mkObj [("statements", toJson (r.statements.map unitStatementsJson))]

def ensureStatementAmounts (r : StatementResult) : Except String Unit := do
  for s in r.statements do
    let amounts := balanceSheetAmounts s.balanceSheet ++ cashFlowAmounts s.cashFlow
    let totals := s.profitAndLoss.netIncome :: amounts.map Prod.snd
    let sectionsFit := (sections s).all fun item =>
      amountFits item.total && item.lines.all (fun line => amountFits line.amount)
    ensure (totals.all amountFits && sectionsFit) "LIMIT_RESULT: statement amount exceeds 1024 characters"

def statementDiagnostics (expected candidate : StatementResult) : Array String := Id.run do
  let mut errors := #[]
  for unit in expected.statements do
    match candidate.statements.filter (fun s => s.unit == unit.unit) with
    | [found] =>
      let unit := orderUnitStatements unit
      let found := orderUnitStatements found
      if found.profitAndLoss != unit.profitAndLoss then
        errors := errors.push s!"PROFIT_AND_LOSS_MISMATCH:{unit.unit}"
      if found.balanceSheet != unit.balanceSheet then
        errors := errors.push s!"BALANCE_SHEET_MISMATCH:{unit.unit}"
      if found.cashFlow != unit.cashFlow then
        errors := errors.push s!"CASH_FLOW_MISMATCH:{unit.unit}"
    | _ => errors := errors.push s!"STATEMENT_UNIT_CARDINALITY:{unit.unit}"
  if candidate.statements.any (fun s => !(expected.statements.any (fun other => s.unit == other.unit))) then
    errors := errors.push "EXTRA_STATEMENT_UNIT"
  return errors

end AccountingCore.Protocol
