import Std

/-! One-pass list operations with hash tables. Each is proved equal to the list definition it
replaces, so theorems about those definitions describe the indexed code that runs. -/
namespace AccountingCore

/-- `List.eraseDups` in one pass, remembering the kept elements in a hash set. -/
def dedup {α} [BEq α] [Hashable α] (xs : List α) : List α :=
  go {} [] xs
where
  go (seen : Std.HashSet α) (kept : List α) : List α → List α
    | [] => kept.reverse
    | x :: xs => if seen.contains x then go seen kept xs else go (seen.insert x) (x :: kept) xs

theorem dedup_eq_eraseDups {α} [BEq α] [Hashable α] [LawfulBEq α] (xs : List α) : dedup xs = xs.eraseDups := by
  suffices ∀ (seen : Std.HashSet α) (kept : List α), (∀ y, seen.contains y = kept.any (y == ·)) →
      dedup.go seen kept xs = List.eraseDupsBy.loop (· == ·) xs kept from this {} [] (by simp)
  induction xs with
  | nil => intro _ _ _; rfl
  | cons x xs ih =>
    intro seen kept same
    simp only [dedup.go, List.eraseDupsBy.loop, ← same x]
    cases seen.contains x
    · apply ih
      intro y
      rw [Std.HashSet.contains_insert, same y, List.any_cons]
      by_cases hy : x = y
      · subst hy; simp
      · simp [beq_eq_false_iff_ne.mpr hy, beq_eq_false_iff_ne.mpr (Ne.symm hy)]
    · exact ih seen kept same

/-- Whether no element occurs twice, decided in one pass. -/
def distinct {α} [BEq α] [Hashable α] (xs : List α) : Bool := (dedup xs).length == xs.length

theorem distinct_eq {α} [BEq α] [Hashable α] [LawfulBEq α] (xs : List α) :
    distinct xs = (xs.eraseDups.length == xs.length) := by
  simp [distinct, dedup_eq_eraseDups]

/-- How often each element occurs, in one pass. -/
def countAll {α} [BEq α] [Hashable α] (xs : List α) : Std.HashMap α Nat :=
  xs.foldl (fun counts x => counts.insert x (counts.getD x 0 + 1)) {}

theorem countAll_getD {α} [BEq α] [Hashable α] [LawfulBEq α] (xs : List α) (a : α) :
    (countAll xs).getD a 0 = xs.count a := by
  suffices ∀ m : Std.HashMap α Nat,
      (xs.foldl (fun counts x => counts.insert x (counts.getD x 0 + 1)) m).getD a 0 = m.getD a 0 + xs.count a by
    simpa [countAll] using this {}
  induction xs with
  | nil => intro m; simp
  | cons x xs ih =>
    intro m
    rw [List.foldl_cons, ih, Std.HashMap.getD_insert, List.count_cons]
    by_cases hx : x = a
    · subst hx; simp; omega
    · simp [hx]

/-- Whether `ys` holds the elements of `xs` with the same multiplicities, in one pass over each list. -/
def isPerm {α} [BEq α] [Hashable α] (xs ys : List α) : Bool :=
  let given := countAll xs
  let other := countAll ys
  xs.length == ys.length && xs.all fun x => given.getD x 0 == other.getD x 0

private theorem perm_of_counts {α} [BEq α] [LawfulBEq α] :
    ∀ {xs ys : List α}, xs.length = ys.length → (∀ x ∈ xs, xs.count x = ys.count x) → xs.Perm ys
  | [], ys, length, _ => by
    cases ys with
    | nil => exact .nil
    | cons => simp at length
  | x :: rest, ys, length, counts => by
    have present : x ∈ ys := List.count_pos_iff.mp (by rw [← counts x (List.mem_cons_self ..)]; simp)
    refine (List.Perm.cons x (perm_of_counts (ys := ys.erase x) ?_ fun a ha => ?_)).trans
      (List.perm_cons_erase present).symm
    · rw [List.length_erase_of_mem present]; simp at length; omega
    · rw [List.count_erase, ← counts a (List.mem_cons_of_mem _ ha), List.count_cons]
      simp

theorem isPerm_iff {α} [BEq α] [Hashable α] [LawfulBEq α] (xs ys : List α) : isPerm xs ys = true ↔ xs.Perm ys := by
  simp only [isPerm, countAll_getD, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  exact ⟨fun ⟨length, counts⟩ => perm_of_counts length counts,
    fun perm => ⟨perm.length_eq, fun x _ => perm.count_eq x⟩⟩

/-- Each key's total of `value` over `xs`, in one pass. -/
def sumByKey {α κ} [BEq κ] [Hashable κ] (key : α → κ) (value : α → Int) (xs : List α) : Std.HashMap κ Int :=
  xs.foldl (fun totals x => totals.insert (key x) (totals.getD (key x) 0 + value x)) {}

theorem sumByKey_getD {α κ} [BEq κ] [Hashable κ] [LawfulBEq κ] (key : α → κ) (value : α → Int) (xs : List α)
    (k : κ) : (sumByKey key value xs).getD k 0 = (xs.map fun x => if key x == k then value x else 0).sum := by
  suffices ∀ m : Std.HashMap κ Int,
      (xs.foldl (fun totals x => totals.insert (key x) (totals.getD (key x) 0 + value x)) m).getD k 0 =
        m.getD k 0 + (xs.map fun x => if key x == k then value x else 0).sum by
    simpa [sumByKey] using this {}
  induction xs with
  | nil => intro m; simp
  | cons x xs ih =>
    intro m
    rw [List.foldl_cons, ih, Std.HashMap.getD_insert]
    by_cases hk : key x = k
    · subst hk; simp; omega
    · simp [hk]

/-- Each key's values in order, in one pass. -/
def groupByKey {α β κ} [BEq κ] [Hashable κ] (key : α → κ) (value : α → β) (xs : List α) :
    Std.HashMap κ (Array β) :=
  xs.foldl (fun groups x => groups.insert (key x) ((groups.getD (key x) #[]).push (value x))) {}

theorem groupByKey_getD {α β κ} [BEq κ] [Hashable κ] [LawfulBEq κ] (key : α → κ) (value : α → β) (xs : List α)
    (k : κ) : ((groupByKey key value xs).getD k #[]).toList = (xs.filter (key · == k)).map value := by
  suffices ∀ m : Std.HashMap κ (Array β),
      ((xs.foldl (fun groups x => groups.insert (key x) ((groups.getD (key x) #[]).push (value x))) m).getD k #[]).toList =
        (m.getD k #[]).toList ++ (xs.filter (key · == k)).map value by
    simpa [groupByKey] using this {}
  induction xs with
  | nil => intro m; simp
  | cons x xs ih =>
    intro m
    rw [List.foldl_cons, ih, Std.HashMap.getD_insert]
    by_cases hk : key x = k
    · subst hk; simp
    · simp [hk]

end AccountingCore
