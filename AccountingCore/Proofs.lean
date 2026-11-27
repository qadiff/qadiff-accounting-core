import AccountingCore.Validation

namespace AccountingCore

theorem net_append (a b : List Posting) (k : Key) :
    net (a ++ b) k = net a k + net b k := by
  induction a with
  | nil => simp [net]
  | cons p ps ih => simp only [List.cons_append, net, ih]; omega

theorem turnover_eq_posting_sums (ps : List Posting) (k : Key) :
    turnover ps k =
      ((ps.map (fun p => if p.key = k ∧ 0 < p.amount then p.amount else 0)).sum,
       (ps.map (fun p => if p.key = k ∧ p.amount < 0 then -p.amount else 0)).sum) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases hk : p.key = k
    · by_cases hp : 0 < p.amount <;> by_cases hn : p.amount < 0 <;>
        simp [turnover, hk, hp, hn, ih] <;> omega
    · simp [turnover, hk, ih]

theorem net_eq_debits_sub_credits (ps : List Posting) (k : Key) :
    net ps k = debits ps k - credits ps k := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases hk : p.key = k
    · by_cases hp : 0 < p.amount <;>
        simp [net, debits, credits, turnover, hk, hp] at ih ⊢ <;> omega
    · simpa [net, debits, credits, turnover, hk] using ih

theorem row_closing_equation (i : Input) (k : Key) :
    (rowFor i k).closing =
      (rowFor i k).opening + (rowFor i k).debit - (rowFor i k).credit :=
  rfl

theorem row_closing_eq_opening_add_net (i : Input) (k : Key) :
    (rowFor i k).closing = net i.opening k + net (movements i) k := by
  change net i.opening k + debits (movements i) k - credits (movements i) k =
    net i.opening k + net (movements i) k
  rw [net_eq_debits_sub_credits (movements i) k]
  omega

private theorem turnover_nonnegative (ps : List Posting) (k : Key) :
    0 ≤ (turnover ps k).1 ∧ 0 ≤ (turnover ps k).2 := by
  induction ps with
  | nil => simp [turnover]
  | cons p ps ih =>
    by_cases hk : p.key = k
    · by_cases hp : 0 < p.amount <;> simp [turnover, hk, hp] <;> omega
    · simpa [turnover, hk] using ih

theorem debits_nonnegative (ps : List Posting) (k : Key) : 0 ≤ debits ps k :=
  (turnover_nonnegative ps k).1

theorem credits_nonnegative (ps : List Posting) (k : Key) : 0 ≤ credits ps k :=
  (turnover_nonnegative ps k).2

theorem unitTotal_append (a b : List Posting) (u : String) :
    unitTotal (a ++ b) u = unitTotal a u + unitTotal b u := by
  induction a with
  | nil => simp [unitTotal]
  | cons p ps ih => simp only [List.cons_append, unitTotal, ih]; omega

/-- Balanced entries preserve balance for each unit independently. -/
theorem journal_balance (es : List Entry) (u : String)
    (h : ∀ e ∈ es, unitTotal e.postings u = 0) :
    unitTotal (es.flatMap (·.postings)) u = 0 := by
  induction es with
  | nil => simp [unitTotal]
  | cons e es ih =>
    rw [List.flatMap_cons, unitTotal_append, h e (by simp)]
    have ht : ∀ x ∈ es, unitTotal x.postings u = 0 := by
      intro x hx
      exact h x (by simp [hx])
    simp [ih ht]

theorem opening_plus_journal_balance (i : Input) (u : String)
    (ho : unitTotal i.opening u = 0)
    (he : ∀ e ∈ i.entries, unitTotal e.postings u = 0) :
    unitTotal (i.opening ++ movements i) u = 0 := by
  rw [unitTotal_append, ho, movements, journal_balance i.entries u he]
  rfl

theorem net_reverse (ps : List Posting) (k : Key) :
    net (reversePostings ps) k = -net ps k := by
  induction ps with
  | nil => simp [reversePostings, net]
  | cons p ps ih =>
    simp only [reversePostings, List.map_cons, net] at *
    by_cases hk : p.key = k <;> simp [hk, ih] <;> omega

theorem reversal_cancels_per_account (ps : List Posting) (k : Key) :
    net (ps ++ reversePostings ps) k = 0 := by
  rw [net_append, net_reverse]
  omega

theorem reversal_involution (ps : List Posting) :
    reversePostings (reversePostings ps) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change { p with amount := -(-p.amount) } :: reversePostings (reversePostings ps) = p :: ps
    rw [ih]
    simp

theorem calculate_correct (i : Input) : ResultCorrect i (calculate i) :=
  ⟨List.Perm.refl _, List.Perm.refl _⟩

theorem checker_sound (i : Input) (r : Result) (h : checkResult i r = true) :
    ResultCorrect i r := by
  simp only [checkResult, checkAgainst, Bool.and_eq_true, isPerm_iff] at h
  exact h

theorem checker_complete (i : Input) (r : Result) (h : ResultCorrect i r) :
    checkResult i r = true := by
  simp only [checkResult, checkAgainst, Bool.and_eq_true, isPerm_iff]
  exact h

/-! ## Row coverage and trial balance -/

theorem nodup_eraseDups {α} [BEq α] [LawfulBEq α] : ∀ l : List α, l.eraseDups.Nodup
  | [] => List.nodup_nil
  | a :: as => by
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, nodup_eraseDups _⟩
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ as)

/-- No account and unit appears twice in the trial balance. -/
theorem keys_nodup (i : Input) : (keys i).Nodup := nodup_eraseDups _

/-- A key has a trial-balance row exactly when the opening or journal posts to it. -/
theorem mem_keys {i : Input} {k : Key} : k ∈ keys i ↔ ∃ p ∈ i.opening ++ movements i, p.key = k := by
  simp only [keys, postingKeys, List.mem_eraseDups, List.mem_map]

/-- A key that no posting uses has a zero balance. -/
private theorem net_eq_zero {ps : List Posting} {k : Key} (unused : ∀ p ∈ ps, p.key ≠ k) : net ps k = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [net, unused p (List.mem_cons_self ..), ite_false, Int.zero_add]
    exact ih fun q hq => unused q (List.mem_cons_of_mem _ hq)

/-- The trial balance is `rowFor` at each key. -/
theorem specifiedRows_eq (i : Input) : specifiedRows i = (keys i).map (rowFor i) := rfl

@[simp] theorem rowFor_key (i : Input) (k : Key) : (rowFor i k).key = k := rfl

/-- Reading a closing balance from the trial balance gives the reference row's closing balance, which is
zero for a key without postings. -/
theorem closingBalance_specifiedRows (i : Input) (k : Key) :
    closingBalance (specifiedRows i) k = (rowFor i k).closing := by
  unfold closingBalance
  rw [specifiedRows_eq, List.find?_map]
  simp only [Function.comp_def, rowFor_key]
  cases found : (keys i).find? (· == k) with
  | some k' =>
    have : k' = k := by simpa using List.find?_some found
    subst this; rfl
  | none =>
    have absent : k ∉ keys i := fun hk => by simpa using List.find?_eq_none.mp found k hk
    have unused : ∀ p ∈ i.opening ++ movements i, p.key ≠ k := fun p hp same => absent (mem_keys.mpr ⟨p, hp, same⟩)
    rw [row_closing_eq_opening_add_net, net_eq_zero fun p hp => unused p (List.mem_append_left _ hp),
      net_eq_zero fun p hp => unused p (List.mem_append_right _ hp)]
    rfl

/-- No two trial-balance rows share an account and unit. -/
theorem rows_keys_nodup (i : Input) : ((specifiedRows i).map (·.key)).Nodup := by
  simpa [specifiedRows_eq, Function.comp_def] using keys_nodup i

private theorem sum_map_add {α} (l : List α) (f g : α → Int) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_single {ks : List Key} (nodup : ks.Nodup) (x : Key) (a : Int) :
    (ks.map fun k => if x = k then a else 0).sum = if x ∈ ks then a else 0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.nodup_cons] at nodup
    simp only [List.map_cons, List.sum_cons, ih nodup.2, List.mem_cons]
    by_cases hx : x = k
    · subst hx; simp [nodup.1]
    · simp [hx]

/-- Per-key balances over duplicate-free keys covering every posting add up to the posting total. -/
theorem sum_net_keys (ps : List Posting) {ks : List Key} (nodup : ks.Nodup)
    (covers : ∀ p ∈ ps, p.key ∈ ks) (select : Key → Bool) :
    ((ks.filter select).map (net ps)).sum = ((ps.filter (select ·.key)).map (·.amount)).sum := by
  induction ps with
  | nil => simp only [List.filter_nil, List.map_nil, List.sum_nil]; induction ks.filter select <;> simp_all [net]
  | cons p ps ih =>
    have rest := ih fun q hq => covers q (List.mem_cons_of_mem _ hq)
    have single := sum_single (List.Pairwise.filter select nodup) p.key p.amount
    simp only [net]
    rw [sum_map_add, single, rest]
    by_cases hs : select p.key <;> simp [hs, covers p (List.mem_cons_self ..)]

/-- A unit's posting total is the sum of the amounts posted in that unit. -/
theorem unitTotal_eq_sum (ps : List Posting) (u : String) :
    unitTotal ps u = ((ps.filter (·.key.unit == u)).map (·.amount)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => by_cases h : p.key.unit = u <;> simp [unitTotal, h, ih]

/-- The rows of one unit, as rows of that unit's keys. -/
theorem unit_rows (i : Input) (u : String) :
    (specifiedRows i).filter (·.key.unit == u) = ((keys i).filter (·.unit == u)).map (rowFor i) := by
  rw [specifiedRows_eq, List.filter_map]; rfl

private theorem sum_rows_unit (i : Input) (u : String) (field : Row → Int) (ps : List Posting)
    (row_field : ∀ k, field (rowFor i k) = net ps k) (covers : ∀ p ∈ ps, p.key ∈ keys i) :
    (((specifiedRows i).filter (·.key.unit == u)).map field).sum = unitTotal ps u := by
  rw [unit_rows, List.map_map, unitTotal_eq_sum]
  simp only [Function.comp_def, row_field]
  exact sum_net_keys ps (keys_nodup i) covers (·.unit == u)

/-- Each unit's opening column adds up to its opening total. -/
theorem trial_balance_opening (i : Input) (u : String) :
    (((specifiedRows i).filter (·.key.unit == u)).map (·.opening)).sum = unitTotal i.opening u :=
  sum_rows_unit i u _ _ (fun _ => rfl) fun p hp => mem_keys.mpr ⟨p, List.mem_append_left _ hp, rfl⟩

/-- Each unit's closing column adds up to its total of opening and journal postings. -/
theorem trial_balance_closing (i : Input) (u : String) :
    (((specifiedRows i).filter (·.key.unit == u)).map (·.closing)).sum =
      unitTotal (i.opening ++ movements i) u :=
  sum_rows_unit i u _ _ (fun k => by rw [row_closing_eq_opening_add_net, net_append])
    fun p hp => mem_keys.mpr ⟨p, hp, rfl⟩

private theorem sum_row_equation (i : Input) (ks : List Key) :
    ((ks.map (rowFor i)).map (·.closing)).sum = ((ks.map (rowFor i)).map (·.opening)).sum +
      ((ks.map (rowFor i)).map (·.debit)).sum - ((ks.map (rowFor i)).map (·.credit)).sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp only [List.map_cons, List.sum_cons, ih, row_closing_equation]; omega

/-- In a balanced ledger every unit's closing balances cancel and its debits equal its credits. -/
theorem trial_balance (i : Input) (u : String) (ho : unitTotal i.opening u = 0)
    (he : ∀ e ∈ i.entries, unitTotal e.postings u = 0) :
    let rows := (specifiedRows i).filter (·.key.unit == u)
    (rows.map (·.closing)).sum = 0 ∧ (rows.map (·.debit)).sum = (rows.map (·.credit)).sum := by
  have closing := trial_balance_closing i u
  have opening := trial_balance_opening i u
  rw [opening_plus_journal_balance i u ho he] at closing
  rw [ho] at opening
  have equation := sum_row_equation i ((keys i).filter (·.unit == u))
  rw [← unit_rows] at equation
  exact ⟨closing, by omega⟩

/-- `validateLedger` admits only ledgers whose declared units satisfy `trial_balance`. -/
theorem validated_trial_balance {i : Input} (h : validateLedger i = .ok ()) {u : UnitDef} (hu : u ∈ i.units) :
    let rows := (specifiedRows i).filter (·.key.unit == u.id)
    (rows.map (·.closing)).sum = 0 ∧ (rows.map (·.debit)).sum = (rows.map (·.credit)).sum :=
  let balanced := validateLedger_balanced h u hu
  trial_balance i u.id balanced.1 balanced.2


/-! ## The trial balance in one pass -/

/-- `specifiedRows` with each key's opening, debit and credit totals summed in one pass over the
postings. `indexedRows_eq` proves the two equal; the protocol computes this one. -/
def indexedRows (i : Input) : List Row :=
  let journal := movements i
  let opening := sumByKey (·.key) (·.amount) i.opening
  let debits := sumByKey (·.key) (fun p => if 0 < p.amount then p.amount else 0) journal
  let credits := sumByKey (·.key) (fun p => if p.amount < 0 then -p.amount else 0) journal
  (dedup ((i.opening ++ journal).map (·.key))).map fun k =>
    let o := opening.getD k 0
    let d := debits.getD k 0
    let c := credits.getD k 0
    { key := k, opening := o, debit := d, credit := c, closing := o + d - c }

theorem net_eq_sum (ps : List Posting) (k : Key) : net ps k = (ps.map fun p => if p.key == k then p.amount else 0).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => by_cases hk : p.key = k <;> simp [net, hk, ih]

theorem turnover_eq_sums (ps : List Posting) (k : Key) :
    turnover ps k = ((ps.map fun p => if p.key == k then (if 0 < p.amount then p.amount else 0) else 0).sum,
      (ps.map fun p => if p.key == k then (if p.amount < 0 then -p.amount else 0) else 0).sum) := by
  rw [turnover_eq_posting_sums]
  congr 2 <;> apply List.map_congr_left <;> intro p _ <;> by_cases hk : p.key = k <;> simp [hk]

/-- The one-pass trial balance is the reference trial balance. -/
theorem indexedRows_eq (i : Input) : indexedRows i = specifiedRows i := by
  simp only [indexedRows, specifiedRows, postingKeys, dedup_eq_eraseDups]
  apply List.map_congr_left
  intro k _
  simp only [rowFrom, sumByKey_getD, turnover_eq_sums, net_eq_sum]

/-- The trial balance of a ledger that passed `validateLedger`. Its fields carry the proofs, so its rows are
always `specifiedRows` of a valid ledger, however a caller obtained them. -/
structure TrialBalance (i : Input) where
  rows : List Row
  valid : validateLedger i = .ok ()
  rows_eq : rows = specifiedRows i

/-- The one-pass trial balance of `i`, if `i` is a valid ledger. -/
def trialBalance (i : Input) : Except String (TrialBalance i) :=
  match valid : validateLedger i with
  | .ok () => .ok ⟨indexedRows i, valid, indexedRows_eq i⟩
  | .error message => .error message

end AccountingCore
