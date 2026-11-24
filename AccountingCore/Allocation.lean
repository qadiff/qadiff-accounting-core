import AccountingCore.Rate

/-! Proportional allocation by cumulative rounding. Each increment is the rounded share of the
running weight minus the rounded share before it, so the increments add up to the rounded share
of the total weight without drift, and a fully consumed amount is released exactly. -/
namespace AccountingCore

/-- `total × part / whole` rounded to an integer; `whole` is positive for meaningful shares. -/
def share (mode : RoundingMode) (total part whole : Int) : Int :=
  roundRational (total * part) whole mode

/-- Split `total` across `weights` by cumulative rounding, starting after the weight `before`. -/
def allocateFrom (mode : RoundingMode) (total whole : Int) : Int → List Int → List Int
  | _, [] => []
  | before, w :: ws =>
    (share mode total (before + w) whole - share mode total before whole) :: allocateFrom mode total whole (before + w) ws

/-- Split `total` in proportion to `weights`. With a positive weight sum the parts add up to `total`. -/
def allocate (mode : RoundingMode) (total : Int) (weights : List Int) : List Int :=
  allocateFrom mode total weights.sum 0 weights

/-- An amount released progressively by weight, such as a cost layer by quantity or a depreciable
basis by periods. `released` is the rounded share of `consumed`. -/
structure Pool where
  weight : Int
  amount : Int
  consumed : Int := 0
  released : Int := 0
  deriving Repr, BEq, DecidableEq

namespace Pool

def remainingWeight (p : Pool) : Int := p.weight - p.consumed
def remainingAmount (p : Pool) : Int := p.amount - p.released

/-- Consume `w` more weight, returning the amount it releases and the updated pool. -/
def consume (mode : RoundingMode) (p : Pool) (w : Int) : Int × Pool :=
  let consumed := p.consumed + w
  let released := share mode p.amount consumed p.weight
  (released - p.released, { p with consumed, released })

/-- The pool's release so far is the rounded share of its consumed weight. -/
def Tracks (mode : RoundingMode) (p : Pool) : Prop := p.released = share mode p.amount p.consumed p.weight

end Pool

theorem share_zero (mode : RoundingMode) (total whole : Int) : share mode total 0 whole = 0 := by
  have := round_rational_exact (d := whole) mode (n := total * 0) (by simp)
  simp only [share, Int.mul_zero] at this ⊢
  by_cases h : whole = 0
  · simp [h, roundRational]
  · exact (Int.mul_eq_zero.mp this).resolve_right h

theorem share_whole (mode : RoundingMode) (total whole : Int) (positive : 0 < whole) :
    share mode total whole whole = total := by
  have := round_rational_exact mode (n := total * whole) (d := whole) (Int.mul_emod_left total whole)
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt positive) this

/-- The parts sum to the rounded share of the weight they cover. -/
theorem allocateFrom_sum (mode : RoundingMode) (total whole before : Int) (ws : List Int) :
    (allocateFrom mode total whole before ws).sum = share mode total (before + ws.sum) whole - share mode total before whole := by
  induction ws generalizing before with
  | nil => simp [allocateFrom]
  | cons w ws ih =>
    simp only [allocateFrom, List.sum_cons, ih, Int.add_assoc]
    omega

/-- Allocation preserves the total whenever the weights have a positive sum. -/
theorem allocate_sum (mode : RoundingMode) (total : Int) (weights : List Int) (positive : 0 < weights.sum) :
    (allocate mode total weights).sum = total := by
  rw [allocate, allocateFrom_sum, Int.zero_add, share_whole mode total _ positive, share_zero]
  omega

/-- The first `n` parts add up to the rounded share of the first `n` weights. -/
theorem allocate_prefix (mode : RoundingMode) (total : Int) (weights : List Int) (n : Nat) :
    ((allocate mode total weights).take n).sum = share mode total (weights.take n).sum weights.sum := by
  suffices ∀ before ws, ((allocateFrom mode total weights.sum before ws).take n).sum =
      share mode total (before + (ws.take n).sum) weights.sum - share mode total before weights.sum by
    simpa [allocate, share_zero] using this 0 weights
  intro before ws
  induction ws generalizing before n with
  | nil => simp [allocateFrom]
  | cons w ws ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [allocateFrom, List.take_succ_cons, List.sum_cons, ih, Int.add_assoc]
      omega

/-- Releasing never creates or loses value: the released amount plus what remains is what remained. -/
theorem Pool.consume_conserves (mode : RoundingMode) (p : Pool) (w : Int) :
    (p.consume mode w).1 + (p.consume mode w).2.remainingAmount = p.remainingAmount := by
  simp only [Pool.consume, Pool.remainingAmount]
  omega

theorem Pool.consume_tracks (mode : RoundingMode) (p : Pool) (w : Int) : (p.consume mode w).2.Tracks mode := rfl

/-- A pool whose release tracks its consumption is empty once all of its weight is consumed. -/
theorem Pool.consume_exhausts (mode : RoundingMode) (p : Pool) (w : Int) (positive : 0 < p.weight)
    (all : p.consumed + w = p.weight) : (p.consume mode w).2.remainingAmount = 0 := by
  simp only [Pool.consume, Pool.remainingAmount, all, share_whole mode _ _ positive]
  omega

theorem Pool.fresh_tracks (mode : RoundingMode) (weight amount : Int) :
    ({ weight, amount } : Pool).Tracks mode := by
  simp [Pool.Tracks, share_zero]

/-- The amounts released by consuming `weights` in turn. -/
def Pool.releases (mode : RoundingMode) (p : Pool) : List Int → List Int
  | [] => []
  | w :: ws => (p.consume mode w).1 :: (p.consume mode w).2.releases mode ws

/-- Successive releases of a tracking pool are the cumulative-rounding allocation of its amount, so
`allocate_sum` and `allocate_prefix` describe every lot and depreciation basis. -/
theorem Pool.releases_eq (mode : RoundingMode) (p : Pool) (ws : List Int) (tracks : p.Tracks mode) :
    p.releases mode ws = allocateFrom mode p.amount p.weight p.consumed ws := by
  induction ws generalizing p with
  | nil => rfl
  | cons w ws ih =>
    simp only [Pool.releases, allocateFrom, ih _ (Pool.consume_tracks mode p w)]
    simp only [Pool.consume, Pool.Tracks] at tracks ⊢
    rw [tracks]

/-- A rounded share never exceeds an integer bound of its exact value. -/
theorem share_le_of_le {mode : RoundingMode} {total part whole bound : Int} (positive : 0 < whole)
    (h : total * part ≤ bound * whole) : share mode total part whole ≤ bound := by
  have error := (round_rational_error (total * part) whole mode positive).2
  have : share mode total part whole * whole < (bound + 1) * whole := by
    simp only [share, Int.add_mul, Int.one_mul]; omega
  exact Int.lt_add_one_iff.mp (Int.lt_of_mul_lt_mul_right this (Int.le_of_lt positive))

/-- A rounded share is never below an integer bound of its exact value. -/
theorem le_share_of_le {mode : RoundingMode} {total part whole bound : Int} (positive : 0 < whole)
    (h : bound * whole ≤ total * part) : bound ≤ share mode total part whole := by
  have error := (round_rational_error (total * part) whole mode positive).1
  have : (bound - 1) * whole < share mode total part whole * whole := by
    simp only [share, Int.sub_mul, Int.one_mul]; omega
  have := Int.lt_of_mul_lt_mul_right this (Int.le_of_lt positive)
  omega

/-- A pool of nonnegative amount never releases more than its amount or less than nothing. -/
theorem Pool.consume_bounded (mode : RoundingMode) (p : Pool) (w : Int) (nonnegative : 0 ≤ p.amount)
    (positive : 0 < p.weight) (started : 0 ≤ p.consumed + w) (fits : p.consumed + w ≤ p.weight) :
    0 ≤ (p.consume mode w).2.released ∧ (p.consume mode w).2.released ≤ p.amount :=
  ⟨le_share_of_le positive (by simpa using Int.mul_nonneg nonnegative started),
   share_le_of_le positive (Int.mul_le_mul_of_nonneg_left fits nonnegative)⟩

end AccountingCore
