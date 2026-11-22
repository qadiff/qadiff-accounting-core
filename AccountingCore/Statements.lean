import AccountingCore.Validation

namespace AccountingCore

inductive AccountKind
  | cash | asset | liability | equity | revenue | expense
  deriving Repr, BEq, DecidableEq

structure AccountClassification where
  account : String
  kind : AccountKind
  deriving Repr

inductive CashActivity
  | operating | investing | financing | transfer
  deriving Repr, BEq, DecidableEq

structure CashPart where
  activity : CashActivity
  amount : Int
  deriving Repr

structure CashAllocation where
  entryId : String
  postingIndex : Nat
  parts : List CashPart
  deriving Repr

structure Reporting where
  accounts : List AccountClassification
  cashAllocations : List CashAllocation
  deriving Repr

structure StatementLine where
  account : String
  amount : Int
  deriving Repr, BEq, DecidableEq

structure StatementSection where
  lines : List StatementLine
  total : Int
  deriving Repr, BEq, DecidableEq

structure ProfitAndLoss where
  revenue : StatementSection
  expenses : StatementSection
  netIncome : Int
  deriving Repr, BEq, DecidableEq

structure BalanceSheet where
  assets : StatementSection
  liabilities : StatementSection
  equity : StatementSection
  openingUnclosedIncome : Int
  periodNetIncome : Int
  totalEquity : Int
  cashAndEquivalents : Int
  deriving Repr, BEq, DecidableEq

structure CashFlow where
  openingCash : Int
  operating : Int
  investing : Int
  financing : Int
  netChange : Int
  closingCash : Int
  deriving Repr, BEq, DecidableEq

structure UnitStatements where
  unit : String
  profitAndLoss : ProfitAndLoss
  balanceSheet : BalanceSheet
  cashFlow : CashFlow
  deriving Repr, BEq, DecidableEq

structure StatementResult where
  statements : List UnitStatements
  deriving Repr, BEq, DecidableEq

structure ClassifiedRow where
  row : Row
  kind : AccountKind
  deriving Repr

structure CashTotals where
  operating : Int := 0
  investing : Int := 0
  financing : Int := 0
  transfer : Int := 0
  deriving Repr

def CashTotals.netChange (amounts : CashTotals) : Int :=
  amounts.operating + amounts.investing + amounts.financing

private def CashTotals.addPart (amounts : CashTotals) (part : CashPart) : CashTotals :=
  match part.activity with
  | .operating => { amounts with operating := amounts.operating + part.amount }
  | .investing => { amounts with investing := amounts.investing + part.amount }
  | .financing => { amounts with financing := amounts.financing + part.amount }
  | .transfer => { amounts with transfer := amounts.transfer + part.amount }

private def CashTotals.addExternal (a b : CashTotals) : CashTotals :=
  { operating := a.operating + b.operating, investing := a.investing + b.investing,
    financing := a.financing + b.financing }

private def isAsset (kind : AccountKind) : Bool := decide (kind = .cash ∨ kind = .asset)
private def isIncome (kind : AccountKind) : Bool := decide (kind = .revenue ∨ kind = .expense)
private def isKind (target kind : AccountKind) : Bool := decide (kind = target)

private def periodMovement (row : Row) : Int := row.closing - row.opening

private def makeSection (rows : List ClassifiedRow) (includeKind : AccountKind → Bool)
    (value : Row → Int) : StatementSection :=
  let lines := rows.filterMap fun r =>
    if includeKind r.kind then some (StatementLine.mk r.row.key.account (value r.row)) else none
  { lines, total := (lines.map (·.amount)).sum }

private def subtotal (rows : List ClassifiedRow) (includeKind : AccountKind → Bool)
    (value : Row → Int) : Int :=
  (rows.map fun r => if includeKind r.kind then value r.row else 0).sum

/-- Project one unit's classified trial-balance rows and classified cash movements. -/
def presentStatements (unit : String) (rows : List ClassifiedRow) (flows : CashTotals) :
    UnitStatements :=
  let revenue := makeSection rows (isKind .revenue) (fun r => -periodMovement r)
  let expenses := makeSection rows (isKind .expense) periodMovement
  let netIncome := revenue.total - expenses.total
  let assets := makeSection rows isAsset Row.closing
  let liabilities := makeSection rows (isKind .liability) (fun r => -r.closing)
  let equity := makeSection rows (isKind .equity) (fun r => -r.closing)
  let openingUnclosedIncome := subtotal rows isIncome (fun r => -r.opening)
  let cash := subtotal rows (isKind .cash) Row.closing
  { unit
    profitAndLoss := { revenue, expenses, netIncome }
    balanceSheet := { assets, liabilities, equity, openingUnclosedIncome, periodNetIncome := netIncome,
                      totalEquity := equity.total + openingUnclosedIncome + netIncome,
                      cashAndEquivalents := cash }
    cashFlow := { openingCash := subtotal rows (isKind .cash) Row.opening,
                  operating := flows.operating, investing := flows.investing,
                  financing := flows.financing, netChange := flows.netChange, closingCash := cash } }

private def classify (rows : List Row) (accounts : List AccountClassification) :
    Except String (Std.HashMap String AccountKind × Std.HashMap String (List ClassifiedRow)) := do
  let mut kinds : Std.HashMap String AccountKind := {}
  for account in accounts do
    if kinds.contains account.account then
      throw s!"DUPLICATE_ACCOUNT_CLASSIFICATION:{account.account}"
    kinds := kinds.insert account.account account.kind
  let mut grouped : Std.HashMap String (List ClassifiedRow) := {}
  for row in rows do
    let some kind := kinds[row.key.account]? | throw s!"MISSING_ACCOUNT_CLASSIFICATION:{row.key.account}"
    grouped := grouped.insert row.key.unit (⟨row, kind⟩ :: grouped.getD row.key.unit [])
  return (kinds, grouped)

private def validateCashParts (posting : Posting) (parts : List CashPart) (location : String) :
    Except String Unit := do
  let activities := parts.map (·.activity)
  if activities.eraseDups.length != activities.length then
    throw s!"DUPLICATE_CASH_ACTIVITY:{location}"
  let inflow := decide (posting.amount > 0)
  unless parts.all (fun part => part.amount != 0 && decide (part.amount > 0) == inflow) do
    throw s!"CASH_ALLOCATION_SIGN:{location}"
  if (parts.map (·.amount)).sum != posting.amount then
    throw s!"CASH_ALLOCATION_AMOUNT_MISMATCH:{location}"

private def collectCashTotals (entries : List Entry) (kinds : Std.HashMap String AccountKind)
    (allocations : List CashAllocation) : Except String (Std.HashMap String CashTotals) := do
  let mut pending : Std.HashMap (String × Nat) (List CashPart) := {}
  for allocation in allocations do
    let key := (allocation.entryId, allocation.postingIndex)
    if pending.contains key then
      throw s!"DUPLICATE_CASH_ALLOCATION:{key.1}:{key.2}"
    pending := pending.insert key allocation.parts

  let mut totals : Std.HashMap String CashTotals := {}
  for entry in entries do
    let mut entryTotals : Std.HashMap String CashTotals := {}
    for (posting, index) in entry.postings.zipIdx do
      let key := (entry.id, index)
      let isCash := kinds[posting.key.account]? == some .cash && posting.amount != 0
      match pending[key]? with
      | none =>
        if isCash then throw s!"MISSING_CASH_ALLOCATION:{entry.id}:{index}"
      | some parts =>
        unless isCash do throw s!"CASH_ALLOCATION_NOT_CASH:{entry.id}:{index}"
        validateCashParts posting parts s!"{entry.id}:{index}"
        pending := pending.erase key
        let unit := posting.key.unit
        let sum := parts.foldl CashTotals.addPart (entryTotals.getD unit {})
        entryTotals := entryTotals.insert unit sum
    for (unit, sum) in entryTotals.toList do
      if sum.transfer != 0 then throw s!"CASH_TRANSFER_UNBALANCED:{entry.id}:{unit}"
      totals := totals.insert unit ((totals.getD unit {}).addExternal sum)
  unless pending.isEmpty do
    throw "UNKNOWN_CASH_POSTING: allocation does not identify an existing entry and posting index"
  return totals

/-- Project statements from the trial-balance rows of the supplied ledger. -/
def statementsFromRows (input : Input) (rows : List Row) (reporting : Reporting) :
    Except String StatementResult := do
  let (kinds, rowsByUnit) ← classify rows reporting.accounts
  let flowsByUnit ← collectCashTotals input.entries kinds reporting.cashAllocations
  let statements ← input.units.mapM fun u => do
    let report := presentStatements u.id (rowsByUnit.getD u.id []).reverse (flowsByUnit.getD u.id {})
    let bs := report.balanceSheet
    let cf := report.cashFlow
    unless bs.assets.total == bs.liabilities.total + bs.totalEquity do
      throw s!"BALANCE_SHEET_UNBALANCED:{u.id}"
    unless cf.openingCash + cf.netChange == bs.cashAndEquivalents do
      throw s!"CASH_FLOW_UNRECONCILED:{u.id}"
    pure report
  pure { statements }

/-- Project statements when a caller already has the trial-balance result. -/
def statementsFromLedger (input : Input) (ledger : Result) (reporting : Reporting) :
    Except String StatementResult :=
  statementsFromRows input ledger.rows reporting

def calculateStatements (input : Input) (reporting : Reporting) : Except String StatementResult := do
  validateLedger input
  statementsFromRows input (specifiedRows input) reporting

private def orderSection (s : StatementSection) : StatementSection :=
  { s with lines := s.lines.mergeSort (fun a b => decide (a.account ≤ b.account)) }

def orderUnitStatements (r : UnitStatements) : UnitStatements :=
  let pl := r.profitAndLoss
  let bs := r.balanceSheet
  { r with
    profitAndLoss := { pl with revenue := orderSection pl.revenue, expenses := orderSection pl.expenses }
    balanceSheet := { bs with assets := orderSection bs.assets,
                              liabilities := orderSection bs.liabilities, equity := orderSection bs.equity } }

def orderStatements (r : StatementResult) : List UnitStatements :=
  (r.statements.map orderUnitStatements).mergeSort (fun a b => decide (a.unit ≤ b.unit))

def StatementsCorrect (reference candidate : StatementResult) : Prop :=
  orderStatements candidate = orderStatements reference

instance (reference candidate : StatementResult) : Decidable (StatementsCorrect reference candidate) :=
  inferInstanceAs (Decidable (_ = _))

def checkStatementsAgainst (reference candidate : StatementResult) : Bool :=
  decide (StatementsCorrect reference candidate)

theorem statements_checker_sound (reference candidate : StatementResult)
    (h : checkStatementsAgainst reference candidate = true) : StatementsCorrect reference candidate :=
  of_decide_eq_true h

theorem statements_checker_complete (reference candidate : StatementResult)
    (h : StatementsCorrect reference candidate) : checkStatementsAgainst reference candidate = true :=
  decide_eq_true h

private theorem section_total_cons (r : ClassifiedRow) (rows : List ClassifiedRow)
    (includeKind : AccountKind → Bool) (value : Row → Int) :
    (makeSection (r :: rows) includeKind value).total =
      (if includeKind r.kind then value r.row else 0) + (makeSection rows includeKind value).total := by
  by_cases selected : includeKind r.kind = true <;> simp [makeSection, selected]

/-- The balance-sheet residual is the signed total of the closing rows supplied to it. -/
theorem statement_balance_sheet_residual (unit : String) (rows : List ClassifiedRow)
    (flows : CashTotals) :
    let bs := (presentStatements unit rows flows).balanceSheet
    bs.assets.total - bs.liabilities.total - bs.totalEquity =
      (rows.map (fun row => row.row.closing)).sum := by
  induction rows with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨row, kind⟩
    cases kind <;>
      simp [presentStatements, section_total_cons, subtotal, isAsset, isIncome, isKind, periodMovement] at ih ⊢ <;>
      omega

theorem statement_profit_links_to_equity (unit : String) (rows : List ClassifiedRow)
    (flows : CashTotals) :
    let s := presentStatements unit rows flows
    s.balanceSheet.periodNetIncome = s.profitAndLoss.netIncome := rfl

theorem statement_cash_links_to_balance_sheet (unit : String) (rows : List ClassifiedRow)
    (flows : CashTotals) :
    let s := presentStatements unit rows flows
    s.cashFlow.closingCash = s.balanceSheet.cashAndEquivalents := rfl

/-- Net movement on the caller's cash accounts, prior to assigning activities. -/
def cashMovement (rows : List ClassifiedRow) : Int :=
  subtotal rows (isKind .cash) periodMovement

private theorem cash_movement_eq_closing_sub_opening (rows : List ClassifiedRow) :
    cashMovement rows =
      subtotal rows (isKind .cash) Row.closing - subtotal rows (isKind .cash) Row.opening := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    by_cases isCash : row.kind = .cash <;>
      simp [cashMovement, subtotal, isKind, periodMovement, isCash] at ih ⊢ <;> omega

/-- External activities reconcile to cash if they account for its entire movement. -/
theorem statement_cash_flow_reconciles (unit : String) (rows : List ClassifiedRow)
    (flows : CashTotals) (h : flows.netChange = cashMovement rows) :
    let cf := (presentStatements unit rows flows).cashFlow
    cf.openingCash + cf.operating + cf.investing + cf.financing = cf.closingCash := by
  rw [cash_movement_eq_closing_sub_opening] at h
  simp [presentStatements, CashTotals.netChange] at h ⊢
  omega

end AccountingCore
