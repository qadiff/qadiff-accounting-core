import AccountingCore.Proofs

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

private def accountKinds (accounts : List AccountClassification) :
    Except String (Std.HashMap String AccountKind) :=
  accounts.foldlM (init := {}) fun kinds account =>
    if kinds.contains account.account then throw s!"DUPLICATE_ACCOUNT_CLASSIFICATION:{account.account}"
    else pure (kinds.insert account.account account.kind)

/-- Attach each row's classification after checking that every row's account has one. -/
private def classifyRows (kinds : Std.HashMap String AccountKind) (rows : List Row) :
    Except String (List ClassifiedRow) :=
  match rows.find? (!kinds.contains ·.key.account) with
  | some row => throw s!"MISSING_ACCOUNT_CLASSIFICATION:{row.key.account}"
  -- Every account was found above, so the `getD` default is never used.
  | none => pure (rows.map fun row => ⟨row, kinds.getD row.key.account .asset⟩)

/-- The first problem with a cash posting's activity parts, if any. -/
private def cashPartsError (posting : Posting) (parts : List CashPart) : Option String :=
  let activities := parts.map (·.activity)
  let inflow := decide (posting.amount > 0)
  if activities.eraseDups.length != activities.length then some "DUPLICATE_CASH_ACTIVITY"
  else if !parts.all (fun part => part.amount != 0 && decide (part.amount > 0) == inflow) then
    some "CASH_ALLOCATION_SIGN"
  else if (parts.map (·.amount)).sum != posting.amount then some "CASH_ALLOCATION_AMOUNT_MISMATCH"
  else none

/-- Each allocation's parts by entry and posting index. A posting may be allocated once. -/
private def allocationParts (allocations : List CashAllocation) :
    Except String (Std.HashMap (String × Nat) (List CashPart)) :=
  allocations.foldlM (init := {}) fun parts a =>
    if parts.contains (a.entryId, a.postingIndex) then
      throw s!"DUPLICATE_CASH_ALLOCATION:{a.entryId}:{a.postingIndex}"
    else pure (parts.insert (a.entryId, a.postingIndex) a.parts)

/-- Whether a posting is to an account that the caller classifies as cash. -/
private def isCashPosting (kinds : Std.HashMap String AccountKind) (p : Posting) : Bool :=
  isKind .cash (kinds.getD p.key.account .asset)

/-- The checked activity parts of one indexed posting of `entry`, each with the posting's unit: its
allocation if it moves cash, and none otherwise. -/
private def postingMoves (kinds : Std.HashMap String AccountKind)
    (allocated : Std.HashMap (String × Nat) (List CashPart)) (entry : Entry) (indexed : Posting × Nat) :
    Except String (List (String × CashPart)) :=
  let posting := indexed.1
  let location := s!"{entry.id}:{indexed.2}"
  match allocated[(entry.id, indexed.2)]?, isCashPosting kinds posting && posting.amount != 0 with
  | none, false => pure []
  | none, true => throw s!"MISSING_CASH_ALLOCATION:{location}"
  | some _, false => throw s!"CASH_ALLOCATION_NOT_CASH:{location}"
  | some parts, true =>
    match cashPartsError posting parts with
    | some error => throw s!"{error}:{location}"
    | none => pure (parts.map (posting.key.unit, ·))

/-- Each unit's activity totals of the given cash parts. -/
private def unitTotals (moves : List (String × CashPart)) : Std.HashMap String CashTotals :=
  moves.foldl (fun totals m => totals.insert m.1 ((totals.getD m.1 {}).addPart m.2)) {}

/-- The unit of the first part whose unit's transfer parts do not cancel. -/
private def unbalancedTransfer (moves : List (String × CashPart)) : Option String :=
  let totals := unitTotals moves
  (moves.find? fun m => (totals.getD m.1 {}).transfer != 0).map (·.1)

/-- The cash parts of one entry with their units. Transfer parts must cancel within each unit. -/
private def entryMoves (kinds : Std.HashMap String AccountKind)
    (allocated : Std.HashMap (String × Nat) (List CashPart)) (entry : Entry) :
    Except String (List (String × CashPart)) := do
  let parts ← entry.postings.zipIdx.mapM (postingMoves kinds allocated entry)
  match unbalancedTransfer parts.flatten with
  | some unit => throw s!"CASH_TRANSFER_UNBALANCED:{entry.id}:{unit}"
  | none => pure parts.flatten

/-- The journal's cash parts with their units, after checking every allocation against its posting. -/
private def cashMoves (entries : List Entry) (kinds : Std.HashMap String AccountKind)
    (allocations : List CashAllocation) : Except String (List (String × CashPart)) := do
  let allocated ← allocationParts allocations
  let moves ← entries.mapM (entryMoves kinds allocated)
  let sizes := Std.HashMap.ofList (entries.map fun e => (e.id, e.postings.length))
  if allocations.all fun a => a.postingIndex < sizes.getD a.entryId 0 then pure moves.flatten
  else throw "UNKNOWN_CASH_POSTING: allocation does not identify an existing entry and posting index"

/-- One unit's statements from the classified rows of that unit. -/
def unitStatements (rows : List ClassifiedRow) (flows : Std.HashMap String CashTotals) (u : UnitDef) :
    UnitStatements :=
  presentStatements u.id (rows.filter (·.row.key.unit == u.id)) (flows.getD u.id {})

/-- A single entry's balance-sheet movements in one unit under the caller's classification.
Projecting it from zero opening makes `totalEquity` include the entry's net income. -/
def entryBalanceSheetChange (entry : Entry) (unit : UnitDef) (kindOf : String → AccountKind) : BalanceSheet :=
  let input : Input := ⟨[unit], [], [entry]⟩
  let rows := (indexedRows input).map fun row => ⟨row, kindOf row.key.account⟩
  (unitStatements rows {} unit).balanceSheet

/-- Project statements from the trial balance of a valid ledger. Every balance sheet balances
(`statementsFromRows_balanced`), and every cash flow summary reconciles (`statementsFromRows_reconciled`). -/
def statementsFromRows (input : Input) (trial : TrialBalance input) (reporting : Reporting) :
    Except String StatementResult := do
  let kinds ← accountKinds reporting.accounts
  let classified ← classifyRows kinds trial.rows
  let flows := unitTotals (← cashMoves input.entries kinds reporting.cashAllocations)
  pure { statements := input.units.map (unitStatements classified flows) }

def calculateStatements (input : Input) (reporting : Reporting) : Except String StatementResult := do
  statementsFromRows input (← trialBalance input) reporting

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

/-- For any entry, the difference between its asset movement and its liability and total equity movements
is its signed posting total in the selected unit. -/
theorem entry_balance_sheet_residual (entry : Entry) (unit : UnitDef) (kindOf : String → AccountKind) :
    let movement := entryBalanceSheetChange entry unit kindOf
    movement.assets.total - movement.liabilities.total - movement.totalEquity = unitTotal entry.postings unit.id := by
  simp only [entryBalanceSheetChange, unitStatements, indexedRows_eq]
  rw [statement_balance_sheet_residual]
  simp only [List.filter_map, List.map_map, Function.comp_def]
  simpa only [movements, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append] using
    trial_balance_closing ⟨[unit], [], [entry]⟩ unit.id

/-- A balanced entry moves assets by the same amount as liabilities plus total equity, in that unit. -/
theorem balanced_entry_preserves_accounting_equation (entry : Entry) (unit : UnitDef)
    (kindOf : String → AccountKind) (balanced : unitTotal entry.postings unit.id = 0) :
    let movement := entryBalanceSheetChange entry unit kindOf
    movement.assets.total = movement.liabilities.total + movement.totalEquity := by
  have residual := entry_balance_sheet_residual entry unit kindOf
  dsimp only at residual ⊢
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

private theorem classifyRows_ok {kinds : Std.HashMap String AccountKind} {rows : List Row}
    {classified : List ClassifiedRow} (h : classifyRows kinds rows = .ok classified) :
    classified = rows.map fun row => ⟨row, kinds.getD row.key.account .asset⟩ := by
  unfold classifyRows at h
  split at h <;> cases h
  rfl

/-- The steps of a successful projection. -/
private theorem statementsFromRows_ok {i : Input} {trial : TrialBalance i} {r : Reporting} {s : StatementResult}
    (h : statementsFromRows i trial r = .ok s) :
    ∃ kinds moves, cashMoves i.entries kinds r.cashAllocations = .ok moves ∧
      s = { statements := i.units.map (unitStatements
        ((specifiedRows i).map fun row => ⟨row, kinds.getD row.key.account .asset⟩) (unitTotals moves)) } := by
  obtain ⟨kinds, -, h⟩ := bind_ok h
  obtain ⟨classified, classified_ok, h⟩ := bind_ok h
  obtain ⟨moves, moves_ok, h⟩ := bind_ok h
  cases h
  exact ⟨kinds, moves, moves_ok, by rw [classifyRows_ok classified_ok, trial.rows_eq]⟩

/-- Every balance sheet projected from the trial balance of a valid ledger balances: assets equal liabilities
plus total equity in each declared unit, for any account classification and cash allocation. -/
theorem statementsFromRows_balanced {i : Input} {trial : TrialBalance i} {r : Reporting} {s : StatementResult}
    (h : statementsFromRows i trial r = .ok s) :
    ∀ st ∈ s.statements,
      st.balanceSheet.assets.total = st.balanceSheet.liabilities.total + st.balanceSheet.totalEquity := by
  obtain ⟨kinds, moves, -, rfl⟩ := statementsFromRows_ok h
  intro st hst
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hst
  have residual := statement_balance_sheet_residual u.id
    (((specifiedRows i).map fun row => ⟨row, kinds.getD row.key.account .asset⟩).filter (·.row.key.unit == u.id))
    ((unitTotals moves).getD u.id {})
  have zero : ((((specifiedRows i).map fun row => (⟨row, kinds.getD row.key.account .asset⟩ : ClassifiedRow)).filter
      (·.row.key.unit == u.id)).map (·.row.closing)).sum = 0 := by
    rw [List.filter_map, List.map_map]; exact (validated_trial_balance trial.valid hu).1
  simp only [unitStatements] at residual ⊢
  omega

/-! ## Cash flow reconciliation -/

/-- The part of a cash part's amount that is an internal transfer. -/
private def transferAmount (part : CashPart) : Int := if part.activity = .transfer then part.amount else 0

/-- The total of `f` over the parts of unit `u`. -/
private def unitSum (moves : List (String × CashPart)) (u : String) (f : CashPart → Int) : Int :=
  (moves.map fun m => if m.1 = u then f m.2 else 0).sum

/-- A posting's amount if it is to a cash account in unit `u`, and zero otherwise. -/
private def cashAmount (kinds : Std.HashMap String AccountKind) (u : String) (p : Posting) : Int :=
  if p.key.unit = u ∧ isCashPosting kinds p then p.amount else 0

private theorem sum_map_sub {α} (l : List α) (f g : α → Int) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_map_eq_zero {α} (l : List α) (f : α → Int) (h : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, h x (List.mem_cons_self ..),
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

private theorem sum_filter_map {α} (l : List α) (q : α → Bool) (f : α → Int) :
    ((l.filter q).map f).sum = (l.map fun x => if q x then f x else 0).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => by_cases hq : q x <;> simp [hq, ih]

private theorem unitSum_append (a b : List (String × CashPart)) (u : String) (f : CashPart → Int) :
    unitSum (a ++ b) u f = unitSum a u f + unitSum b u f := by
  simp [unitSum, List.sum_append]

private theorem unitSum_sub (moves : List (String × CashPart)) (u : String) (f g : CashPart → Int) :
    unitSum moves u (fun p => f p - g p) = unitSum moves u f - unitSum moves u g := by
  rw [unitSum, unitSum, unitSum, ← sum_map_sub]
  congr 1; apply List.map_congr_left; intro m _; split <;> simp

private theorem unitSum_tagged (parts : List CashPart) (v u : String) (f : CashPart → Int) :
    unitSum (parts.map (v, ·)) u f = if v = u then (parts.map f).sum else 0 := by
  induction parts with
  | nil => simp [unitSum]
  | cons part parts ih =>
    simp only [unitSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; split <;> simp

private theorem addPart_netChange (t : CashTotals) (p : CashPart) :
    (t.addPart p).netChange = t.netChange + p.amount - transferAmount p := by
  cases h : p.activity <;>
    simp [CashTotals.addPart, CashTotals.netChange, transferAmount, h] <;> omega

private theorem addPart_transfer (t : CashTotals) (p : CashPart) :
    (t.addPart p).transfer = t.transfer + transferAmount p := by
  cases h : p.activity <;> simp [CashTotals.addPart, transferAmount, h]

/-- A unit's totals are the sums of its parts. The net change excludes transfers. -/
private theorem unitTotals_getD (moves : List (String × CashPart)) (u : String) :
    ((unitTotals moves).getD u {}).netChange = unitSum moves u (fun p => p.amount - transferAmount p) ∧
      ((unitTotals moves).getD u {}).transfer = unitSum moves u transferAmount := by
  suffices ∀ init : Std.HashMap String CashTotals,
      let t := (moves.foldl (fun totals m => totals.insert m.1 ((totals.getD m.1 {}).addPart m.2)) init).getD u {}
      t.netChange = (init.getD u {}).netChange + unitSum moves u (fun p => p.amount - transferAmount p) ∧
        t.transfer = (init.getD u {}).transfer + unitSum moves u transferAmount by
    have := this {}
    simp only [Std.HashMap.getD_empty] at this
    simpa [unitTotals, CashTotals.netChange] using this
  induction moves with
  | nil => intro init; simp [unitSum]
  | cons m ms ih =>
    intro init
    obtain ⟨net, transfer⟩ := ih (init.insert m.1 ((init.getD m.1 {}).addPart m.2))
    simp only [List.foldl_cons]
    rw [net, transfer, Std.HashMap.getD_insert]
    by_cases hm : m.1 = u
    · subst hm
      simp only [beq_self_eq_true, ite_true, addPart_netChange, addPart_transfer, unitSum, List.map_cons,
        List.sum_cons]
      constructor <;> omega
    · simp [unitSum, hm]

/-- Transfer parts cancel in every unit when no unit is reported as unbalanced. -/
private theorem unbalancedTransfer_none {moves : List (String × CashPart)} (h : unbalancedTransfer moves = none)
    (u : String) : unitSum moves u transferAmount = 0 := by
  simp only [unbalancedTransfer, Option.map_eq_none_iff] at h
  by_cases present : ∃ m ∈ moves, m.1 = u
  · obtain ⟨m, hm, rfl⟩ := present
    have := List.find?_eq_none.mp h m hm
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at this
    rw [← (unitTotals_getD _ _).2, this]
  · exact sum_map_eq_zero _ _ fun m hm => ite_eq_right_iff.mpr fun same => absurd ⟨m, hm, same⟩ present

private theorem cashPartsError_none {posting : Posting} {parts : List CashPart}
    (h : cashPartsError posting parts = none) : (parts.map (·.amount)).sum = posting.amount := by
  simp only [cashPartsError] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i agree
  cases same : (parts.map (·.amount)).sum != posting.amount with
  | true => exact absurd same agree
  | false => exact bne_eq_false_iff_eq.mp same

/-- A posting contributes its full amount to its unit if it is to a cash account, and nothing otherwise. -/
private theorem postingMoves_sum {kinds : Std.HashMap String AccountKind}
    {allocated : Std.HashMap (String × Nat) (List CashPart)} {entry : Entry} {indexed : Posting × Nat}
    {moves : List (String × CashPart)} (h : postingMoves kinds allocated entry indexed = .ok moves) (u : String) :
    unitSum moves u (·.amount) = cashAmount kinds u indexed.1 := by
  unfold postingMoves at h
  dsimp only at h
  split at h
  · rename_i cash
    cases h
    simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq] at cash
    rcases cash with cash | zero
    · simp [unitSum, cashAmount, cash]
    · simp [unitSum, cashAmount, zero]
  · cases h
  · cases h
  · rename_i parts cash
    split at h
    · cases h
    · rename_i valid
      cases h
      simp only [Bool.and_eq_true] at cash
      rw [unitSum_tagged, cashPartsError_none valid]
      by_cases hu : indexed.1.key.unit = u <;> simp [cashAmount, hu, cash.1]

/-- The flattened results of a successful `mapM` sum to the total of the per-item sums. -/
private theorem unitSum_mapM {α} {f : α → Except String (List (String × CashPart))} {u : String}
    {g : CashPart → Int} {total : α → Int} (each : ∀ {x moves}, f x = .ok moves → unitSum moves u g = total x) :
    ∀ {xs : List α} {moves : List (List (String × CashPart))},
      xs.mapM f = .ok moves → unitSum moves.flatten u g = (xs.map total).sum
  | [], _, h => by cases h; rfl
  | x :: xs, _, h => by
    rw [List.mapM_cons] at h
    obtain ⟨first, first_ok, h⟩ := bind_ok h
    obtain ⟨rest, rest_ok, h⟩ := bind_ok h
    cases h
    rw [List.flatten_cons, unitSum_append, each first_ok, unitSum_mapM each rest_ok, List.map_cons, List.sum_cons]

private theorem sum_map_flatMap {α β} (l : List α) (g : α → List β) (f : β → Int) :
    ((l.flatMap g).map f).sum = (l.map fun x => ((g x).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- An entry's cash parts account for its cash postings in every unit, and its transfers cancel. -/
private theorem entryMoves_sum {kinds : Std.HashMap String AccountKind}
    {allocated : Std.HashMap (String × Nat) (List CashPart)} {entry : Entry} {moves : List (String × CashPart)}
    (h : entryMoves kinds allocated entry = .ok moves) (u : String) :
    unitSum moves u (fun p => p.amount - transferAmount p) = (entry.postings.map (cashAmount kinds u)).sum := by
  obtain ⟨parts, parts_ok, h⟩ := bind_ok h
  split at h
  · cases h
  · rename_i balanced
    cases h
    rw [unitSum_sub, unitSum_mapM (fun ok => postingMoves_sum ok u) parts_ok, unbalancedTransfer_none balanced,
      Int.sub_zero,
      show (fun x : Posting × Nat => cashAmount kinds u x.1) = cashAmount kinds u ∘ Prod.fst from rfl,
      ← List.map_map, List.zipIdx_map_fst]

/-- The journal's cash parts account for every cash posting in each unit. -/
private theorem cashMoves_sum {entries : List Entry} {kinds : Std.HashMap String AccountKind}
    {allocations : List CashAllocation} {moves : List (String × CashPart)}
    (h : cashMoves entries kinds allocations = .ok moves) (u : String) :
    unitSum moves u (fun p => p.amount - transferAmount p) =
      ((entries.flatMap (·.postings)).map (cashAmount kinds u)).sum := by
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨perEntry, entries_ok, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · cases h
    rw [unitSum_mapM (fun ok => entryMoves_sum ok u) entries_ok, sum_map_flatMap]
  · cases h

/-- The movement of a unit's cash rows is the total of its cash postings. -/
private theorem cash_rows_movement (i : Input) (kinds : Std.HashMap String AccountKind) (u : String) :
    cashMovement (((specifiedRows i).map fun row => (⟨row, kinds.getD row.key.account .asset⟩ : ClassifiedRow)).filter
      (·.row.key.unit == u)) = ((movements i).map (cashAmount kinds u)).sum := by
  let select (k : Key) : Bool := k.unit == u && isKind .cash (kinds.getD k.account .asset)
  have keys_sum := sum_net_keys (movements i) (keys_nodup i)
    (fun p hp => mem_keys.mpr ⟨p, List.mem_append_right _ hp, rfl⟩) select
  rw [sum_filter_map, sum_filter_map] at keys_sum
  simp only [cashMovement, subtotal]
  rw [sum_filter_map, List.map_map, specifiedRows_eq, List.map_map]
  calc _ = ((keys i).map fun k => if select k then net (movements i) k else 0).sum := by
        congr 1; apply List.map_congr_left; intro k _
        have movement : periodMovement (rowFor i k) = net (movements i) k := by
          have closing := row_closing_eq_opening_add_net i k
          simp only [periodMovement, closing]
          show net i.opening k + _ - net i.opening k = _
          omega
        by_cases hu : k.unit = u <;> by_cases hc : isKind .cash (kinds.getD k.account .asset) <;>
          simp [select, hu, hc, movement]
    _ = ((movements i).map fun p => if select p.key then p.amount else 0).sum := keys_sum
    _ = _ := by
        congr 1; apply List.map_congr_left; intro p _
        by_cases hu : p.key.unit = u <;> by_cases hc : isCashPosting kinds p <;>
          simp_all [select, cashAmount, isCashPosting]

/-- Every cash flow summary projected from the trial balance of a valid ledger reconciles: in each declared unit,
opening cash plus the net change from the three activities equals closing cash, for any classification and any
cash allocation that the checks accept. -/
theorem statementsFromRows_reconciled {i : Input} {trial : TrialBalance i} {r : Reporting} {s : StatementResult}
    (h : statementsFromRows i trial r = .ok s) :
    ∀ st ∈ s.statements, st.cashFlow.openingCash + st.cashFlow.netChange = st.cashFlow.closingCash := by
  obtain ⟨kinds, moves, moves_ok, rfl⟩ := statementsFromRows_ok h
  intro st hst
  obtain ⟨u, -, rfl⟩ := List.mem_map.mp hst
  have reconciled := statement_cash_flow_reconciles u.id _ ((unitTotals moves).getD u.id {}) (by
    rw [(unitTotals_getD moves u.id).1, cashMoves_sum moves_ok, cash_rows_movement]; rfl)
  simp only [unitStatements, presentStatements, CashTotals.netChange] at reconciled ⊢
  omega

/-- Every balance sheet returned by `calculateStatements` balances. -/
theorem calculateStatements_balanced {i : Input} {r : Reporting} {s : StatementResult}
    (h : calculateStatements i r = .ok s) :
    ∀ st ∈ s.statements,
      st.balanceSheet.assets.total = st.balanceSheet.liabilities.total + st.balanceSheet.totalEquity := by
  obtain ⟨_, -, h⟩ := bind_ok h
  exact statementsFromRows_balanced h

/-- Every cash flow summary returned by `calculateStatements` reconciles. -/
theorem calculateStatements_reconciled {i : Input} {r : Reporting} {s : StatementResult}
    (h : calculateStatements i r = .ok s) :
    ∀ st ∈ s.statements, st.cashFlow.openingCash + st.cashFlow.netChange = st.cashFlow.closingCash := by
  obtain ⟨_, -, h⟩ := bind_ok h
  exact statementsFromRows_reconciled h

end AccountingCore
