import AccountingCore.Model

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
  exact of_decide_eq_true h

theorem checker_complete (i : Input) (r : Result) (h : ResultCorrect i r) :
    checkResult i r = true := by
  exact decide_eq_true h

end AccountingCore
