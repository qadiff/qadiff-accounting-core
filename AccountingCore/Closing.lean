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

/-- The nonzero balances of the selected accounts, in row order. -/
def closingBalances (rows : List Row) (rule : ClosingRule) : List Posting :=
  let temporary := Std.HashSet.ofList rule.temporaryAccounts
  rows.filterMap fun row =>
    if row.closing != 0 && temporary.contains row.key.account then
      some ⟨row.key, row.closing⟩
    else none

def closingEntries (rows : List Row) (rule : ClosingRule) : List Entry :=
  match closingPostings (closingBalances rows rule) rule.clearingAccount with
  | [] => []
  | postings => [⟨rule.entryId, postings⟩]

/-- The ledger with the closing entry generated from its own trial balance appended. -/
def closedInput (i : Input) (rule : ClosingRule) : Input :=
  { i with entries := i.entries ++ closingEntries (specifiedRows i) rule }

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

/-! ## The closed ledger -/

private theorem movements_closed (i : Input) (rule : ClosingRule) :
    movements (closedInput i rule) =
      movements i ++ closingPostings (closingBalances (specifiedRows i) rule) rule.clearingAccount := by
  simp only [closedInput, movements, List.flatMap_append, closingEntries]
  split <;> simp_all

private theorem net_absent {ps : List Posting} {k : Key} (absent : ∀ p ∈ ps, p.key ≠ k) : net ps k = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp [net, absent p (List.mem_cons_self ..), ih fun q hq => absent q (List.mem_cons_of_mem _ hq)]

/-- On duplicate-free keys, selecting one posting per key leaves each selected key's own value. -/
private theorem net_select {ks : List Key} (nodup : ks.Nodup) (select : Key → Bool) (value : Key → Int)
    (k : Key) :
    net (ks.filterMap fun k' => if select k' then some ⟨k', value k'⟩ else none) k =
      if k ∈ ks ∧ select k then value k else 0 := by
  induction ks with
  | nil => rfl
  | cons k' ks ih =>
    rw [List.nodup_cons] at nodup
    by_cases hs : select k' <;> by_cases same : k' = k
    · subst same; simp [hs, net, ih nodup.2, nodup.1]
    · simp [hs, net, ih nodup.2, same, Ne.symm same]
    · subst same; simp [hs, ih nodup.2, nodup.1]
    · simp [hs, ih nodup.2, Ne.symm same]

/-- The transfer source for a selected key is that key's closing balance before the close. -/
private theorem net_closingBalances (i : Input) (rule : ClosingRule) {k : Key}
    (temporary : k.account ∈ rule.temporaryAccounts) :
    net (closingBalances (specifiedRows i) rule) k = net (i.opening ++ movements i) k := by
  have closing : (rowFor i k).closing = net (i.opening ++ movements i) k := by
    rw [row_closing_eq_opening_add_net, net_append]
  simp only [closingBalances, Std.HashSet.contains_ofList, specifiedRows_eq, List.filterMap_map]
  change net ((keys i).filterMap fun k' =>
    if ((rowFor i k').closing != 0 && rule.temporaryAccounts.contains k'.account) then
      some (⟨k', (rowFor i k').closing⟩ : Posting) else none) k = _
  rw [net_select (keys_nodup i)]
  by_cases present : k ∈ keys i
  · by_cases zero : (rowFor i k).closing = 0 <;> simp_all
  · have : net (i.opening ++ movements i) k = 0 :=
      net_absent fun p hp same => present (mem_keys.mpr ⟨p, hp, same⟩)
    simp [present, this]

/-- After the generated closing entry, every selected account has a zero balance in every unit. -/
theorem closing_clears_temporary (i : Input) (rule : ClosingRule) {k : Key}
    (temporary : k.account ∈ rule.temporaryAccounts) (separate : rule.clearingAccount ∉ rule.temporaryAccounts) :
    (rowFor (closedInput i rule) k).closing = 0 := by
  have clear := closing_postings_clear (closingBalances (specifiedRows i) rule) rule.clearingAccount k
    fun same => separate (same ▸ temporary)
  rw [net_closingBalances i rule temporary, net_append] at clear
  rw [row_closing_eq_opening_add_net, movements_closed, net_append]
  change net i.opening k + _ = 0
  omega

/-- The clearing account receives the selected balances of each unit. -/
theorem closing_moves_to_clearing (i : Input) (rule : ClosingRule) (u : String)
    (separate : rule.clearingAccount ∉ rule.temporaryAccounts) :
    (rowFor (closedInput i rule) ⟨rule.clearingAccount, u⟩).closing =
      (rowFor i ⟨rule.clearingAccount, u⟩).closing + unitTotal (closingBalances (specifiedRows i) rule) u := by
  have sources : ∀ p ∈ closingBalances (specifiedRows i) rule, p.key.account ≠ rule.clearingAccount := by
    intro p hp same
    simp only [closingBalances, Std.HashSet.contains_ofList, List.mem_filterMap] at hp
    obtain ⟨row, _, selected⟩ := hp
    split at selected
    · cases selected
      simp_all
    · cases selected
  rw [row_closing_eq_opening_add_net, row_closing_eq_opening_add_net, movements_closed, net_append,
    closing_postings_retain _ _ _ sources]
  change net i.opening _ + _ = _
  omega

/-- The post-closing carry-forward, used as the next opening, has no balance on a selected account. -/
theorem closing_carry_excludes_temporary (i : Input) (rule : ClosingRule)
    (separate : rule.clearingAccount ∉ rule.temporaryAccounts) :
    ∀ p ∈ specifiedCarry (closedInput i rule), p.key.account ∉ rule.temporaryAccounts := by
  intro p hp temporary
  simp only [specifiedCarry, carryFromRows, specifiedRows_eq, List.filterMap_map, List.mem_filterMap,
    Function.comp_def] at hp
  obtain ⟨k, _, carried⟩ := hp
  split at carried
  · cases carried
  · cases carried
    exact ‹¬_› (closing_clears_temporary i rule temporary separate)

end AccountingCore
