import Std

/-! Exact, unit-separated accounting arithmetic. No account classification or policy. -/
namespace AccountingCore

structure Key where
  account : String
  unit : String
  deriving Repr, BEq, DecidableEq, Inhabited

structure UnitDef where
  id : String
  scale : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

structure Posting where
  key : Key
  amount : Int
  deriving Repr, BEq, DecidableEq, Inhabited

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
  deriving Repr, BEq, DecidableEq, Inhabited

structure Result where
  rows : List Row
  carryForward : List Posting
  deriving Repr, BEq, DecidableEq, Inhabited

def net : List Posting → Key → Int
  | [], _ => 0
  | p :: ps, k => (if p.key = k then p.amount else 0) + net ps k

def debits : List Posting → Key → Int
  | [], _ => 0
  | p :: ps, k => (if p.key = k ∧ 0 < p.amount then p.amount else 0) + debits ps k

def credits : List Posting → Key → Int
  | [], _ => 0
  | p :: ps, k => (if p.key = k ∧ p.amount < 0 then -p.amount else 0) + credits ps k

def unitTotal : List Posting → String → Int
  | [], _ => 0
  | p :: ps, u => (if p.key.unit = u then p.amount else 0) + unitTotal ps u

def reversePostings (ps : List Posting) : List Posting :=
  ps.map fun p => { p with amount := -p.amount }

def movements (i : Input) : List Posting := i.entries.flatMap (·.postings)

def keys (i : Input) : List Key := ((i.opening ++ movements i).map (·.key)).eraseDups

/-- The reference meaning of a row, before choosing any efficient storage representation. -/
def rowFor (i : Input) (k : Key) : Row :=
  { key := k, opening := net i.opening k,
    debit := debits (movements i) k, credit := credits (movements i) k,
    closing := net i.opening k + net (movements i) k }

def specifiedRows (i : Input) : List Row := (keys i).map (rowFor i)

private def carryFromRows (rows : List Row) : List Posting :=
  rows.filterMap fun r =>
    if r.closing = 0 then none else some { key := r.key, amount := r.closing }

def specifiedCarry (i : Input) : List Posting := carryFromRows (specifiedRows i)

def calculate (i : Input) : Result :=
  let rows := specifiedRows i
  ⟨rows, carryFromRows rows⟩

/-- Exact reference agreement, ignoring presentation order but preserving multiplicity.
This is a reference-recomputation checker, not an independently authored algorithm. -/
def ResultCorrect (i : Input) (r : Result) : Prop :=
  r.rows.Perm (specifiedRows i) ∧ r.carryForward.Perm (specifiedCarry i)

instance (i : Input) (r : Result) : Decidable (ResultCorrect i r) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Compare against a reference result already computed from the same input. -/
def checkAgainst (reference candidate : Result) : Bool :=
  decide (candidate.rows.Perm reference.rows ∧ candidate.carryForward.Perm reference.carryForward)

def checkResult (i : Input) (r : Result) : Bool := checkAgainst (calculate i) r

end AccountingCore
