import AccountingCore.Statements
import AccountingCore.Proofs

/-! Bookkeeping views of a validated ledger: debit/credit columns, the eight-column worksheet,
account ledgers with running balances, entry totals and cost-volume-profit tables. -/
namespace AccountingCore

/-- A signed balance as nonnegative debit and credit columns. -/
def sides (amount : Int) : Int × Int := if 0 ≤ amount then (amount, 0) else (0, -amount)

/-- The two columns are nonnegative, differ by the amount, and at least one of them is zero. -/
theorem sides_spec (amount : Int) :
    (sides amount).1 - (sides amount).2 = amount ∧ 0 ≤ (sides amount).1 ∧ 0 ≤ (sides amount).2 ∧
      ((sides amount).1 = 0 ∨ (sides amount).2 = 0) := by
  unfold sides; split <;> omega

/-! ## Entry totals -/

/-- Gross debit and credit of one entry in one unit. The entry need not balance. -/
def entryTotals (entry : Entry) (unit : String) : Int × Int :=
  let amounts := (entry.postings.filter (·.key.unit == unit)).map (·.amount)
  ((amounts.map fun a => if 0 < a then a else 0).sum, (amounts.map fun a => if a < 0 then -a else 0).sum)

theorem entryTotals_balance (entry : Entry) (unit : String) :
    (entryTotals entry unit).1 - (entryTotals entry unit).2 = unitTotal entry.postings unit := by
  rw [unitTotal_eq_sum]
  simp only [entryTotals]
  induction (entry.postings.filter (·.key.unit == unit)).map (·.amount) with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, List.sum_cons]; split <;> split <;> omega

theorem entryTotals_balanced_iff (entry : Entry) (unit : String) :
    (entryTotals entry unit).1 = (entryTotals entry unit).2 ↔ unitTotal entry.postings unit = 0 := by
  rw [← entryTotals_balance]
  omega

theorem entryTotals_nil (id unit : String) : entryTotals ⟨id, []⟩ unit = (0, 0) := rfl

/-- Combining posting lists adds their debit and credit totals in the selected unit. -/
theorem entryTotals_append (left right : Entry) (unit : String) :
    entryTotals { left with postings := left.postings ++ right.postings } unit =
      ((entryTotals left unit).1 + (entryTotals right unit).1,
       (entryTotals left unit).2 + (entryTotals right unit).2) := by
  simp [entryTotals, List.sum_append]

private theorem intSum_perm {a b : List Int} (h : a.Perm b) : a.sum = b.sum := by
  rw [List.sum_eq_foldl, List.sum_eq_foldl]
  exact h.foldl_eq' (fun _ _ _ _ _ => by omega) 0

/-- Reordering an entry's postings preserves both totals and counts every posting. -/
theorem entryTotals_perm {left right : Entry} (unit : String) (h : left.postings.Perm right.postings) :
    entryTotals left unit = entryTotals right unit := by
  have amounts := (h.filter (·.key.unit == unit)).map (·.amount)
  exact Prod.ext (intSum_perm (amounts.map fun a => if 0 < a then a else 0))
    (intSum_perm (amounts.map fun a => if a < 0 then -a else 0))

/-- The totals of complementary subsets add up to the entry's totals. -/
theorem entryTotals_partition (entry : Entry) (unit : String) (select : Posting → Bool) :
    let left := entryTotals { entry with postings := entry.postings.filter select } unit
    let right := entryTotals { entry with postings := entry.postings.filter fun p => !select p } unit
    (left.1 + right.1, left.2 + right.2) = entryTotals entry unit := by
  dsimp only
  rw [← entryTotals_append]
  exact entryTotals_perm unit (List.filter_append_perm select entry.postings)

/-! ## Account ledgers -/

structure LedgerLine where
  entry : String
  debit : Int
  credit : Int
  balance : Int
  deriving Repr, BEq, DecidableEq

/-- The entries that post to `key`, each with its debit, credit and the running balance after it. -/
def ledgerLines (key : Key) : Int → List Entry → List LedgerLine
  | _, [] => []
  | balance, entry :: rest =>
    if entry.postings.any (·.key == key) then
      let (debit, credit) := turnover entry.postings key
      let after := balance + debit - credit
      ⟨entry.id, debit, credit, after⟩ :: ledgerLines key after rest
    else ledgerLines key balance rest

/-- Ledger lines with running balances, from each entry's debit and credit for one account. -/
def runningLines : Int → List (String × Int × Int) → List LedgerLine
  | _, [] => []
  | balance, (entry, debit, credit) :: rest =>
    let after := balance + debit - credit
    ⟨entry, debit, credit, after⟩ :: runningLines after rest

/-- Each key's entries in journal order with the entry's debit and credit for that key, in one pass over
the postings. `runningLines_entryTurnovers` proves that this gives `ledgerLines`. -/
def entryTurnovers (entries : List Entry) : Std.HashMap Key (Array (String × Int × Int)) :=
  groupByKey (·.1) (·.2) (entries.flatMap fun e =>
    let debits := sumByKey (·.key) (fun p => if 0 < p.amount then p.amount else 0) e.postings
    let credits := sumByKey (·.key) (fun p => if p.amount < 0 then -p.amount else 0) e.postings
    (dedup (e.postings.map (·.key))).map fun k => (k, e.id, debits.getD k 0, credits.getD k 0))

/-- The balance after the last line, or the opening balance when nothing posts to the key. -/
def ledgerEnd (opening : Int) (lines : List LedgerLine) : Int := lines.foldl (fun _ line => line.balance) opening

private theorem net_absent' {ps : List Posting} {k : Key} (absent : ps.any (·.key == k) = false) : net ps k = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at absent
    simp [net, absent.1, ih absent.2]

/-- An account ledger ends at the opening balance plus the account's net movement. -/
theorem ledgerLines_end (key : Key) (entries : List Entry) (opening : Int) :
    ledgerEnd opening (ledgerLines key opening entries) = opening + net (entries.flatMap (·.postings)) key := by
  induction entries generalizing opening with
  | nil => simp [ledgerLines, ledgerEnd, net]
  | cons entry rest ih =>
    simp only [ledgerLines, List.flatMap_cons, net_append]
    split
    · have movement := net_eq_debits_sub_credits entry.postings key
      simp only [debits, credits] at movement
      simp only [ledgerEnd, List.foldl_cons] at ih ⊢
      rw [ih]
      omega
    · rename_i absent
      rw [net_absent' (Bool.not_eq_true _ ▸ absent), Int.zero_add]
      exact ih opening

/-- Selecting one key from a list of distinct keys. -/
private theorem filter_distinct {β} {ks : List Key} (nodup : ks.Nodup) (g : Key → β) (key : Key) :
    ((ks.map fun k => (k, g k)).filter (·.1 == key)).map (·.2) = if key ∈ ks then [g key] else [] := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.nodup_cons] at nodup
    by_cases hk : k = key
    · subst hk
      have : ((ks.map fun k' => (k', g k')).filter (·.1 == k)) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx same => by
          obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hx
          exact nodup.1 (by simpa using (beq_iff_eq.mp same) ▸ hk')
      simp [this]
    · simp [hk, ih nodup.2, Ne.symm hk]

/-- The one-pass account ledger of a key is `ledgerLines`. -/
theorem runningLines_entryTurnovers (entries : List Entry) (key : Key) (opening : Int) :
    runningLines opening ((entryTurnovers entries).getD key #[]).toList = ledgerLines key opening entries := by
  rw [entryTurnovers, groupByKey_getD, List.filter_flatMap, List.map_flatMap]
  simp only [dedup_eq_eraseDups]
  induction entries generalizing opening with
  | nil => rfl
  | cons e rest ih =>
    rw [List.flatMap_cons, filter_distinct (nodup_eraseDups _), ledgerLines]
    by_cases posts : e.postings.any (·.key == key)
    · have mem : key ∈ (e.postings.map (·.key)).eraseDups := by
        simpa [List.mem_eraseDups, List.any_eq_true] using posts
      simp only [mem, ite_true, posts, List.singleton_append, runningLines]
      rw [ih]
      simp only [sumByKey_getD, turnover_eq_sums]
    · have mem : key ∉ (e.postings.map (·.key)).eraseDups := by
        simpa [List.mem_eraseDups, List.any_eq_true] using posts
      simp only [mem, ite_false, posts, List.nil_append, Bool.false_eq_true]
      exact ih opening

/-! ## The eight-column worksheet -/

structure WorksheetRow where
  key : Key
  trial : Int × Int
  adjustment : Int × Int
  income : Int × Int
  position : Int × Int
  deriving Repr

/-- The ledger without the adjusting entries. -/
def unadjustedInput (input : Input) (adjusting : String → Bool) : Input :=
  { input with entries := input.entries.filter (!adjusting ·.id) }

def adjustmentPostings (input : Input) (adjusting : String → Bool) : List Posting :=
  (input.entries.filter (adjusting ·.id)).flatMap (·.postings)

def isIncomeKind (kind : AccountKind) : Bool := kind == .revenue || kind == .expense

/-- One account's unadjusted balance and adjustment turnover as debit and credit, and its adjusted
balance in the income-statement or balance-sheet columns, from its adjusted trial-balance row. -/
def worksheetLine (kindOf : String → AccountKind) (unadjusted : Int) (adjustment : Int × Int) (row : Row) :
    WorksheetRow :=
  let income := isIncomeKind (kindOf row.key.account)
  { key := row.key, trial := sides unadjusted, adjustment,
    income := if income then sides row.closing else (0, 0), position := if income then (0, 0) else sides row.closing }

/-- One account's worksheet row, with its unadjusted balance and adjustments taken from the postings. -/
def worksheetRowOf (opening unadjusted adjustments : List Posting) (kindOf : String → AccountKind) (row : Row) :
    WorksheetRow :=
  worksheetLine kindOf (net opening row.key + net unadjusted row.key) (turnover adjustments row.key) row

/-- Each key's unadjusted balance and adjustment debits and credits. -/
structure WorksheetTotals where
  unadjusted : Std.HashMap Key Int
  debits : Std.HashMap Key Int
  credits : Std.HashMap Key Int

/-- The worksheet totals of every key, summed in one pass over the postings. -/
def worksheetTotals (input : Input) (adjusting : String → Bool) : WorksheetTotals :=
  let adjustments := adjustmentPostings input adjusting
  { unadjusted := sumByKey (·.key) (·.amount) (input.opening ++ movements (unadjustedInput input adjusting)),
    debits := sumByKey (·.key) (fun p => if 0 < p.amount then p.amount else 0) adjustments,
    credits := sumByKey (·.key) (fun p => if p.amount < 0 then -p.amount else 0) adjustments }

/-- The worksheet of one unit from the ledger's trial-balance `rows` and the ledger's `worksheetTotals`.
`worksheetOf_eq` shows that each row is `worksheetRowOf` of its trial-balance row. -/
def worksheetOf (totals : WorksheetTotals) (rows : List Row) (kindOf : String → AccountKind) (unit : String) :
    List WorksheetRow :=
  (rows.filter (·.key.unit == unit)).map fun row => worksheetLine kindOf (totals.unadjusted.getD row.key 0)
    (totals.debits.getD row.key 0, totals.credits.getD row.key 0) row

theorem worksheetOf_eq (input : Input) (adjusting : String → Bool) (rows : List Row) (kindOf : String → AccountKind)
    (unit : String) : worksheetOf (worksheetTotals input adjusting) rows kindOf unit =
      (rows.filter (·.key.unit == unit)).map (worksheetRowOf input.opening (movements (unadjustedInput input adjusting))
        (adjustmentPostings input adjusting) kindOf) := by
  apply List.map_congr_left
  intro row _
  simp only [worksheetRowOf, worksheetTotals, sumByKey_getD, turnover_eq_sums, ← net_eq_sum, net_append]

/-- The worksheet of one unit of `input`. -/
def worksheetRows (input : Input) (adjusting : String → Bool) (kindOf : String → AccountKind) (unit : String) :
    List WorksheetRow :=
  worksheetOf (worksheetTotals input adjusting) (specifiedRows input) kindOf unit

/-- The worksheet row of a key, as `worksheetOf` builds it from that key's trial-balance row. -/
def worksheetRow (input : Input) (adjusting : String → Bool) (kindOf : String → AccountKind) (k : Key) :
    WorksheetRow :=
  worksheetRowOf input.opening (movements (unadjustedInput input adjusting)) (adjustmentPostings input adjusting)
    kindOf (rowFor input k)

theorem worksheetRows_eq (input : Input) (adjusting : String → Bool) (kindOf : String → AccountKind) (unit : String) :
    worksheetRows input adjusting kindOf unit =
      ((keys input).filter (·.unit == unit)).map (worksheetRow input adjusting kindOf) := by
  simp only [worksheetRows, worksheetOf_eq, unit_rows, List.map_map]; rfl

/-- The profit that balances the income-statement columns; negative for a loss. -/
def worksheetProfit (rows : List WorksheetRow) : Int := (rows.map fun r => r.income.2 - r.income.1).sum

private def columnSum (rows : List WorksheetRow) (column : WorksheetRow → Int × Int) : Int :=
  (rows.map fun r => (column r).1 - (column r).2).sum

private theorem net_partition (entries : List Entry) (keep : Entry → Bool) (k : Key) :
    net (entries.flatMap (·.postings)) k =
      net ((entries.filter (!keep ·)).flatMap (·.postings)) k + net ((entries.filter keep).flatMap (·.postings)) k := by
  induction entries with
  | nil => rfl
  | cons e es ih => by_cases h : keep e <;> simp [h, net_append, ih] <;> omega

/-- In every row the trial balance plus the adjustments is the adjusted balance in its statement columns. -/
theorem worksheetRow_columns (input : Input) (adjusting : String → Bool) (kindOf : String → AccountKind) (k : Key) :
    let r := worksheetRow input adjusting kindOf k
    r.trial.1 - r.trial.2 + (r.adjustment.1 - r.adjustment.2) = (rowFor input k).closing ∧
      r.income.1 - r.income.2 + (r.position.1 - r.position.2) = (rowFor input k).closing := by
  have trial := (sides_spec (net input.opening k + net (movements (unadjustedInput input adjusting)) k)).1
  have movement := net_eq_debits_sub_credits (adjustmentPostings input adjusting) k
  have split := net_partition input.entries (adjusting ·.id) k
  simp only [debits, credits] at movement
  simp only [worksheetRow, worksheetRowOf, worksheetLine, rowFor_key]
  constructor
  · rw [trial, ← movement, row_closing_eq_opening_add_net]
    simp only [unadjustedInput, adjustmentPostings, movements] at split ⊢
    omega
  · have adjusted := (sides_spec (rowFor input k).closing).1
    by_cases h : isIncomeKind (kindOf k.account) <;> simp [h] <;> omega

/-- The column sums of the rows of any keys, in terms of their unadjusted, adjustment and adjusted balances. -/
private theorem worksheet_sums (input : Input) (adjusting : String → Bool) (kindOf : String → AccountKind)
    (ks : List Key) :
    let rows := ks.map (worksheetRow input adjusting kindOf)
    columnSum rows (·.trial) = (ks.map fun k => (rowFor (unadjustedInput input adjusting) k).closing).sum ∧
      columnSum rows (·.adjustment) = (ks.map (net (adjustmentPostings input adjusting))).sum ∧
      columnSum rows (·.income) + worksheetProfit rows = 0 ∧
      columnSum rows (·.position) - worksheetProfit rows = (ks.map fun k => (rowFor input k).closing).sum := by
  induction ks with
  | nil => simp [columnSum, worksheetProfit]
  | cons k ks ih =>
    have columns := (worksheetRow_columns input adjusting kindOf k).2
    have trial : (worksheetRow input adjusting kindOf k).trial.1 - (worksheetRow input adjusting kindOf k).trial.2 =
        (rowFor (unadjustedInput input adjusting) k).closing := by
      rw [row_closing_eq_opening_add_net]; exact (sides_spec _).1
    have adjustment : (worksheetRow input adjusting kindOf k).adjustment.1 -
        (worksheetRow input adjusting kindOf k).adjustment.2 = net (adjustmentPostings input adjusting) k :=
      (net_eq_debits_sub_credits _ k).symm
    simp only [columnSum, worksheetProfit, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- For a validated ledger the worksheet balances: the trial-balance and adjustment columns, and the
income-statement and balance-sheet columns once the profit line is added. -/
theorem worksheet_balanced {input : Input} (valid : validateLedger input = .ok ()) {u : UnitDef} (hu : u ∈ input.units)
    (adjusting : String → Bool) (kindOf : String → AccountKind) :
    let rows := worksheetRows input adjusting kindOf u.id
    columnSum rows (·.trial) = 0 ∧ columnSum rows (·.adjustment) = 0 ∧
      columnSum rows (·.income) + worksheetProfit rows = 0 ∧
      columnSum rows (·.position) - worksheetProfit rows = 0 := by
  have ⟨ho, he⟩ := validateLedger_balanced valid u hu
  obtain ⟨trial, adjustment, income, position⟩ :=
    worksheet_sums input adjusting kindOf ((keys input).filter (·.unit == u.id))
  have in_ledger {ps : List Posting} (sub : ∀ p ∈ ps, p ∈ input.opening ++ movements input) :
      ∀ p ∈ ps, p.key ∈ keys input := fun p hp => mem_keys.mpr ⟨p, sub p hp, rfl⟩
  -- The ledger without its adjusting entries still has balanced opening and entries.
  have unadjusted := sum_net_keys ((unadjustedInput input adjusting).opening ++ movements (unadjustedInput input adjusting))
    (keys_nodup input)
    (in_ledger fun p hp => by
      simp only [List.mem_append, movements, unadjustedInput, List.mem_flatMap, List.mem_filter] at hp ⊢
      rcases hp with h | ⟨e, ⟨he', _⟩, hp⟩
      · exact Or.inl h
      · exact Or.inr ⟨e, he', hp⟩) (·.unit == u.id)
  rw [← unitTotal_eq_sum, opening_plus_journal_balance (unadjustedInput input adjusting) u.id ho fun e he' => by
    simp only [unadjustedInput, List.mem_filter] at he'; exact he e he'.1] at unadjusted
  have adjusted := sum_net_keys (adjustmentPostings input adjusting) (keys_nodup input)
    (in_ledger fun p hp => by
      simp only [adjustmentPostings, List.mem_flatMap, List.mem_filter] at hp
      obtain ⟨e, ⟨he', _⟩, hp⟩ := hp
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he', hp⟩)) (·.unit == u.id)
  rw [← unitTotal_eq_sum, adjustmentPostings, journal_balance _ u.id fun e he' => by
    simp only [List.mem_filter] at he'; exact he e he'.1] at adjusted
  have closing := (validated_trial_balance valid hu).1
  rw [unit_rows, List.map_map] at closing
  rw [worksheetRows_eq]
  refine ⟨?_, ?_, income, ?_⟩
  · rw [trial]
    simpa [row_closing_eq_opening_add_net, ← net_append, unadjustedInput] using unadjusted
  · rw [adjustment]; simpa [adjustmentPostings] using adjusted
  · rw [position]; simpa [Function.comp_def] using closing

/-! ## The views of the worksheet operation -/

/-- The worksheets of `units` and the account ledger of every row, from the ledger's trial-balance `rows`
in one pass over the postings. -/
def worksheetViews (input : Input) (rows : List Row) (adjusting : String → Bool) (kindOf : String → AccountKind)
    (units : List String) : List (List WorksheetRow) × List (List LedgerLine) :=
  let totals := worksheetTotals input adjusting
  let turnovers := entryTurnovers input.entries
  (units.map (worksheetOf totals rows kindOf), rows.map fun row => runningLines row.opening (turnovers.getD row.key #[]).toList)

/-- From the reference trial balance the views are the reference worksheets and account ledgers, which
`worksheetRow_columns`, `worksheet_balanced` and `ledgerLines_end` describe. -/
theorem worksheetViews_eq (input : Input) (adjusting : String → Bool) (kindOf : String → AccountKind)
    (units : List String) :
    worksheetViews input (specifiedRows input) adjusting kindOf units =
      (units.map (worksheetRows input adjusting kindOf),
       (specifiedRows input).map fun row => ledgerLines row.key row.opening input.entries) := by
  simp only [worksheetViews, Prod.mk.injEq]
  exact ⟨rfl, List.map_congr_left fun row _ => runningLines_entryTurnovers ..⟩

/-! ## Cost, volume and profit -/

structure CostVolumeProfit where
  price : Int
  variableCost : Int
  fixedCost : Int
  deriving Repr

def CostVolumeProfit.sales (c : CostVolumeProfit) (quantity : Int) : Int := c.price * quantity
def CostVolumeProfit.totalCost (c : CostVolumeProfit) (quantity : Int) : Int := c.fixedCost + c.variableCost * quantity
def CostVolumeProfit.profit (c : CostVolumeProfit) (quantity : Int) : Int := c.sales quantity - c.totalCost quantity

/-- Fixed cost divided by the unit contribution margin, when the margin is positive. -/
def CostVolumeProfit.breakEven (c : CostVolumeProfit) : Option Rat :=
  if c.variableCost < c.price then some ((c.fixedCost : Rat) / ((c.price - c.variableCost : Int) : Rat)) else none

/-- Profit is the contribution margin per unit times the quantity, less fixed cost. -/
theorem CostVolumeProfit.profit_eq (c : CostVolumeProfit) (quantity : Int) :
    c.profit quantity = (c.price - c.variableCost) * quantity - c.fixedCost := by
  simp only [CostVolumeProfit.profit, CostVolumeProfit.sales, CostVolumeProfit.totalCost, Int.sub_mul]
  omega

/-- At the break-even quantity the exact profit is zero. -/
theorem CostVolumeProfit.breakEven_profit (c : CostVolumeProfit) (q : Rat) (h : c.breakEven = some q) :
    ((c.price - c.variableCost : Int) : Rat) * q - c.fixedCost = 0 := by
  unfold CostVolumeProfit.breakEven at h
  split at h
  · rename_i margin
    cases h
    have : ((c.price - c.variableCost : Int) : Rat) ≠ 0 := by
      exact_mod_cast Int.ne_of_gt (Int.sub_pos.mpr margin)
    rw [Rat.mul_comm, Rat.div_mul_cancel this, Rat.sub_self]
  · cases h

end AccountingCore
