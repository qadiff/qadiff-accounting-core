import AccountingCore.Index

/-! Exact, unit-separated accounting arithmetic. No account classification or policy. -/
namespace AccountingCore

structure Key where
  account : String
  unit : String
  deriving Repr, BEq, ReflBEq, LawfulBEq, DecidableEq, Inhabited, Hashable

structure UnitDef where
  id : String
  scale : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

structure Posting where
  key : Key
  amount : Int
  deriving Repr, BEq, ReflBEq, LawfulBEq, DecidableEq, Inhabited, Hashable

structure Entry where
  id : String
  postings : List Posting
  deriving Repr, BEq, DecidableEq, Inhabited

structure Input where
  units : List UnitDef
  opening : List Posting
  entries : List Entry
  deriving Repr, Inhabited

structure Row where
  key : Key
  opening : Int
  debit : Int
  credit : Int
  closing : Int
  deriving Repr, BEq, ReflBEq, LawfulBEq, DecidableEq, Inhabited, Hashable

structure Result where
  rows : List Row
  carryForward : List Posting
  deriving Repr, BEq, DecidableEq, Inhabited

theorem bind_ok {ε α β} {x : Except ε β} {k : β → Except ε α} {a : α} (h : (x >>= k) = .ok a) :
    ∃ b, x = .ok b ∧ k b = .ok a := by
  cases x with
  | error => cases h
  | ok b => exact ⟨b, rfl, h⟩

/-- A property that every successful step preserves holds after a successful fold. -/
theorem foldlM_invariant {ε σ α} {step : σ → α → Except ε σ} (P : σ → Prop) :
    ∀ {xs : List α} {init result : σ}, (∀ s x s', x ∈ xs → P s → step s x = .ok s' → P s') →
      P init → xs.foldlM step init = .ok result → P result
  | [], _, _, _, start, h => by cases h; exact start
  | x :: xs, init, _, preserve, start, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨s, first, h⟩ := bind_ok h
    exact foldlM_invariant P (fun s y s' hy => preserve s y s' (List.mem_cons_of_mem _ hy))
      (preserve init x s (List.mem_cons_self ..) start first) h

def net : List Posting → Key → Int
  | [], _ => 0
  | p :: ps, k => (if p.key = k then p.amount else 0) + net ps k

/-- Gross debit and credit for one account and unit. -/
def turnover : List Posting → Key → Int × Int
  | [], _ => (0, 0)
  | p :: ps, k =>
    let totals := turnover ps k
    if p.key = k then
      if 0 < p.amount then (totals.1 + p.amount, totals.2)
      else (totals.1, totals.2 - p.amount)
    else totals

def debits (ps : List Posting) (k : Key) : Int := (turnover ps k).1

def credits (ps : List Posting) (k : Key) : Int := (turnover ps k).2

def unitTotal : List Posting → String → Int
  | [], _ => 0
  | p :: ps, u => (if p.key.unit = u then p.amount else 0) + unitTotal ps u

def reversePostings (ps : List Posting) : List Posting :=
  ps.map fun p => { p with amount := -p.amount }

def movements (i : Input) : List Posting := i.entries.flatMap (·.postings)

/-- Each account and unit in the opening or journal, once, in order of first appearance. -/
def postingKeys (postings : List Posting) : List Key :=
  (postings.map (·.key)).eraseDups

def keys (i : Input) : List Key := postingKeys (i.opening ++ movements i)

def rowFrom (opening journal : List Posting) (k : Key) : Row :=
  let openingBalance := net opening k
  let (debit, credit) := turnover journal k
  { key := k, opening := openingBalance, debit, credit, closing := openingBalance + debit - credit }

/-- The reference meaning of a row, before choosing any efficient storage representation. -/
def rowFor (i : Input) (k : Key) : Row :=
  rowFrom i.opening (movements i) k

/-- One row per key. The journal is flattened once and shared by every row. -/
def specifiedRows (i : Input) : List Row :=
  let journal := movements i
  (postingKeys (i.opening ++ journal)).map (rowFrom i.opening journal)

/-- The closing balance at `key` in `rows`, or zero if the key has no row. -/
def closingBalance (rows : List Row) (key : Key) : Int :=
  ((rows.find? (·.key == key)).map (·.closing)).getD 0

def carryFromRows (rows : List Row) : List Posting :=
  rows.filterMap fun r =>
    if r.closing = 0 then none else some { key := r.key, amount := r.closing }

def specifiedCarry (i : Input) : List Posting := carryFromRows (specifiedRows i)

def resultFromRows (rows : List Row) : Result :=
  ⟨rows, carryFromRows rows⟩

def calculate (i : Input) : Result :=
  resultFromRows (specifiedRows i)

/-- Exact reference agreement, ignoring presentation order but preserving multiplicity.
This is a reference-recomputation checker, not an independently authored algorithm. -/
def ResultCorrect (i : Input) (r : Result) : Prop :=
  r.rows.Perm (specifiedRows i) ∧ r.carryForward.Perm (specifiedCarry i)

instance (i : Input) (r : Result) : Decidable (ResultCorrect i r) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Compare against a reference result already computed from the same input, counting each list's
elements in one pass. `isPerm_iff` makes this the permutation test of `ResultCorrect`. -/
def checkAgainst (reference candidate : Result) : Bool :=
  isPerm candidate.rows reference.rows && isPerm candidate.carryForward reference.carryForward

def checkResult (i : Input) (r : Result) : Bool := checkAgainst (calculate i) r

end AccountingCore
