import AccountingCore.Proofs

namespace AccountingCore

structure ClosingRule where
  temporaryAccounts : List String
  clearingAccount : String
  entryId : String
  deriving Repr

structure ClosingResult where
  closingEntries : List Entry
  ledger : Result
  deriving Repr, BEq, DecidableEq

/-- Transfer each supplied balance within its own unit. Opposite transfers remain visible. -/
def closingPostings (balances : List Posting) (clearing : String) : List Posting :=
  balances.flatMap fun p =>
    [{ p with amount := -p.amount }, { p with key := { p.key with account := clearing } }]

def closingEntries (rows : List Row) (rule : ClosingRule) : List Entry :=
  let balances := rows.filterMap fun row =>
    if row.closing != 0 && rule.temporaryAccounts.contains row.key.account then
      some (Posting.mk row.key row.closing)
    else none
  match closingPostings balances rule.clearingAccount with
  | [] => []
  | postings => [⟨rule.entryId, postings⟩]

def checkClosingAgainst (expected candidate : ClosingResult) : Bool :=
  candidate.closingEntries == expected.closingEntries && checkAgainst expected.ledger candidate.ledger

theorem closing_postings_balance (balances : List Posting) (clearing unit : String) :
    unitTotal (closingPostings balances clearing) unit = 0 := by
  induction balances with
  | nil => rfl
  | cons p ps ih =>
    change unitTotal (_ :: _ :: closingPostings ps clearing) unit = 0
    simp only [unitTotal, ih]
    split <;> omega

theorem closing_postings_clear (balances : List Posting) (clearing : String) (key : Key)
    (separate : clearing ≠ key.account) :
    net balances key + net (closingPostings balances clearing) key = 0 := by
  induction balances with
  | nil => rfl
  | cons p ps ih =>
    have other : { p.key with account := clearing } ≠ key :=
      fun eq => separate (congrArg Key.account eq)
    change net (p :: ps) key +
      net ({ p with amount := -p.amount } :: { p with key := { p.key with account := clearing } } ::
        closingPostings ps clearing) key = 0
    simp only [net, other, ite_false, Int.zero_add]
    split <;> omega

theorem closing_postings_retain (balances : List Posting) (clearing unit : String)
    (separate : ∀ p ∈ balances, p.key.account ≠ clearing) :
    net (closingPostings balances clearing) ⟨clearing, unit⟩ = unitTotal balances unit := by
  induction balances with
  | nil => rfl
  | cons p ps ih =>
    have other : p.key ≠ (⟨clearing, unit⟩ : Key) :=
      fun eq => separate p (by simp) (congrArg Key.account eq)
    have sameUnit : { p.key with account := clearing } = (⟨clearing, unit⟩ : Key) ↔ p.key.unit = unit := by
      simp
    change net ({ p with amount := -p.amount } :: { p with key := { p.key with account := clearing } } ::
      closingPostings ps clearing) ⟨clearing, unit⟩ = unitTotal (p :: ps) unit
    rw [net, net, unitTotal, ih fun x hx => separate x (by simp [hx])]
    simp [other, sameUnit]

end AccountingCore
