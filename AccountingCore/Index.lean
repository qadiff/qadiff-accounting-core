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
