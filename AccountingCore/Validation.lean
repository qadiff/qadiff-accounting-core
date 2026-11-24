import AccountingCore.Model

namespace AccountingCore

def maxLedgerPostings : Nat := 20000

/-- Unit, identifier, size and unit-reference rules shared by every ledger operation. -/
def validateShape (input : Input) : Except String Unit := do
  let unitIds := input.units.map (·.id)
  unless !unitIds.isEmpty && unitIds.eraseDups.length == unitIds.length do
    throw "UNIT_DEFINITIONS: units must be nonempty and unique"
  let entryIds := input.entries.map (·.id)
  unless entryIds.eraseDups.length == entryIds.length do
    throw "DUPLICATE_ENTRY_ID"
  let openingKeys := input.opening.map (·.key)
  unless openingKeys.eraseDups.length == openingKeys.length do
    throw "DUPLICATE_OPENING_KEY"
  let postingCount := input.entries.foldl (fun count entry => count + entry.postings.length) input.opening.length
  unless postingCount ≤ maxLedgerPostings do
    throw "LIMIT: at most 20000 postings including opening"
  let usesKnownUnits (postings : List Posting) := postings.all (fun p => unitIds.contains p.key.unit)
  unless usesKnownUnits input.opening && input.entries.all (fun entry => usesKnownUnits entry.postings) do
    throw "UNKNOWN_UNIT"
  unless input.entries.all (fun e => !e.postings.isEmpty) do
    throw "EMPTY_ENTRY: at least one posting is required"

/-- The first imbalance, checking each unit's opening before its entries. -/
def imbalance (input : Input) : Option String :=
  input.units.findSome? fun unit =>
    if unitTotal input.opening unit.id != 0 then some s!"UNBALANCED_OPENING:{unit.id}"
    else input.entries.findSome? fun entry =>
      if unitTotal entry.postings unit.id != 0 then some s!"UNBALANCED_ENTRY:{entry.id}:{unit.id}" else none

/-- Validate ledger semantics shared by trial-balance, financial-statement and closing requests. -/
def validateLedger (input : Input) : Except String Unit := do
  validateShape input
  match imbalance input with
  | some error => throw error
  | none => pure ()

/-- Every declared unit balances in the opening and in each individual entry. -/
def Balanced (input : Input) : Prop :=
  ∀ u ∈ input.units, unitTotal input.opening u.id = 0 ∧ ∀ e ∈ input.entries, unitTotal e.postings u.id = 0

theorem validateLedger_balanced {input : Input} (h : validateLedger input = .ok ()) : Balanced input := by
  have noImbalance : imbalance input = none := by
    cases shape : validateShape input with
    | error => simp [validateLedger, shape, bind, Except.bind] at h
    | ok =>
      simp only [validateLedger, shape, bind, Except.bind] at h
      split at h <;> simp_all
  intro u hu
  have hunit := List.findSome?_eq_none_iff.mp noImbalance u hu
  by_cases ho : unitTotal input.opening u.id = 0
  · simp only [ho, bne_self_eq_false, Bool.false_eq_true, ite_false] at hunit
    refine ⟨ho, fun e he => ?_⟩
    have := List.findSome?_eq_none_iff.mp hunit e he
    by_cases h' : unitTotal e.postings u.id = 0
    · exact h'
    · simp [h'] at this
  · simp [ho] at hunit

end AccountingCore
