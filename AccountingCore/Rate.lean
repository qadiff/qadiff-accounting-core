import Std

namespace AccountingCore

inductive RoundingMode where
  | floor
  | ceiling
  | towardZero
  | awayFromZero
  | halfAwayFromZero
  deriving DecidableEq, Repr

def RoundingMode.reflected : RoundingMode → RoundingMode
  | .floor => .ceiling
  | .ceiling => .floor
  | .towardZero => .towardZero
  | .awayFromZero => .awayFromZero
  | .halfAwayFromZero => .halfAwayFromZero

structure RoundingRule where
  mode : RoundingMode
  scale : Nat
  deriving DecidableEq, Repr

/-- The amount is in minor units. The dimensionless rate is numerator / denominator. -/
structure RateInput where
  amount : Int
  sourceScale : Nat
  numerator : Int
  denominator : Int
  rounding : RoundingRule
  deriving DecidableEq, Repr

/-- The exact fraction is in major units, and the rounded amount is in units of 10^(-scale). -/
structure RateResult where
  amount : Int
  scale : Nat
  exactNumerator : Int
  exactDenominator : Int
  deriving DecidableEq, Repr

private def chooseCeiling (n d remainder : Int) (mode : RoundingMode) : Bool :=
  match mode with
  | .floor => false
  | .ceiling => true
  | .towardZero => decide (n < 0)
  | .awayFromZero => decide (0 ≤ n)
  | .halfAwayFromZero => decide (d < 2 * remainder ∨ (d = 2 * remainder ∧ 0 ≤ n))

/-- Round n/d, for d > 0, to an integer. The Euclidean quotient is toward negative infinity. -/
def roundRational (n d : Int) (mode : RoundingMode) : Int :=
  let remainder := n % d
  n / d + if remainder != 0 && chooseCeiling n d remainder mode then 1 else 0

/-- Multiply by the exact rate before a single rounding at the selected number of decimal places. -/
def calculateRate (input : RateInput) : RateResult :=
  let numerator := input.amount * input.numerator
  let denominator := input.denominator * 10 ^ input.sourceScale
  let scale := input.rounding.scale
  { amount := roundRational (numerator * 10 ^ scale) denominator input.rounding.mode,
    scale, exactNumerator := numerator, exactDenominator := denominator }

/-- An exact fraction rounded once at the rule's scale. -/
def roundFraction (value : Rat) (rule : RoundingRule) : Int :=
  roundRational (value.num * 10 ^ rule.scale) value.den rule.mode

/-- Amount and scale match exactly. The exact fraction may use any positive denominator. -/
def checkRateAgainst (expected candidate : RateResult) : Bool :=
  candidate.amount == expected.amount && candidate.scale == expected.scale && 0 < candidate.exactDenominator &&
    candidate.exactNumerator * expected.exactDenominator == expected.exactNumerator * candidate.exactDenominator

def checkRate (input : RateInput) (candidate : RateResult) : Bool :=
  checkRateAgainst (calculateRate input) candidate

theorem round_rational_exact {n d : Int} (mode : RoundingMode) (h : n % d = 0) :
    roundRational n d mode * d = n := by
  simpa [roundRational, h] using Int.ediv_mul_cancel_of_emod_eq_zero h

theorem round_rational_floor (n d : Int) (hd : 0 < d) :
    roundRational n d .floor * d ≤ n ∧ n < (roundRational n d .floor + 1) * d := by
  have hr := Int.emod_nonneg n (Int.ne_of_gt hd)
  have hlt := Int.emod_lt_of_pos n hd
  have hsum := Int.ediv_mul_add_emod n d
  simp [roundRational, chooseCeiling, Int.add_mul]
  omega

theorem round_rational_ceiling (n d : Int) (hd : 0 < d) :
    (roundRational n d .ceiling - 1) * d < n ∧ n ≤ roundRational n d .ceiling * d := by
  have hr := Int.emod_nonneg n (Int.ne_of_gt hd)
  have hlt := Int.emod_lt_of_pos n hd
  have hsum := Int.ediv_mul_add_emod n d
  by_cases hexact : n % d = 0 <;>
    simp [roundRational, chooseCeiling, hexact, Int.add_mul, Int.sub_mul] <;> omega

theorem round_rational_toward_zero (n d : Int) :
    roundRational n d .towardZero =
      if n < 0 then roundRational n d .ceiling else roundRational n d .floor := by
  by_cases hn : n < 0 <;> simp [roundRational, chooseCeiling, hn]

theorem round_rational_away_from_zero (n d : Int) :
    roundRational n d .awayFromZero =
      if n < 0 then roundRational n d .floor else roundRational n d .ceiling := by
  by_cases hn : n < 0
  · simp [roundRational, chooseCeiling, hn, show ¬ 0 ≤ n by omega]
  · simp [roundRational, chooseCeiling, hn, show 0 ≤ n by omega]

theorem round_rational_error (n d : Int) (mode : RoundingMode) (hd : 0 < d) :
    -d < roundRational n d mode * d - n ∧ roundRational n d mode * d - n < d := by
  have hr := Int.emod_nonneg n (Int.ne_of_gt hd)
  have hlt := Int.emod_lt_of_pos n hd
  have hsum := Int.ediv_mul_add_emod n d
  by_cases hexact : n % d = 0
  · rw [round_rational_exact mode hexact]
    omega
  · by_cases upper : chooseCeiling n d (n % d) mode <;>
      simp [roundRational, hexact, upper, Int.add_mul] <;> omega

theorem round_rational_nearest (n d : Int) (hd : 0 < d) :
    let error := roundRational n d .halfAwayFromZero * d - n
    (-d) ≤ 2 * error ∧ 2 * error ≤ d := by
  dsimp only
  have hr := Int.emod_nonneg n (Int.ne_of_gt hd)
  have hlt := Int.emod_lt_of_pos n hd
  have hsum := Int.ediv_mul_add_emod n d
  by_cases hexact : n % d = 0
  · rw [round_rational_exact .halfAwayFromZero hexact]
    omega
  · by_cases upper : d < 2 * (n % d) ∨ (d = 2 * (n % d) ∧ 0 ≤ n) <;>
      simp [roundRational, chooseCeiling, hexact, upper, Int.add_mul] <;> omega

theorem round_rational_half_tie (n d : Int) (tie : 2 * (n % d) = d) :
    roundRational n d .halfAwayFromZero = roundRational n d .awayFromZero := by
  simp [roundRational, chooseCeiling, tie]

private theorem choose_ceiling_reflects (n d r : Int) (mode : RoundingMode) (hn : n ≠ 0) :
    chooseCeiling (-n) d (d - r) mode = !chooseCeiling n d r mode.reflected := by
  cases mode with
  | floor | ceiling => rfl
  | towardZero =>
    have direction : -n < 0 ↔ ¬ n < 0 := by omega
    simp only [chooseCeiling, RoundingMode.reflected, direction, decide_not]
  | awayFromZero =>
    have direction : 0 ≤ -n ↔ ¬ 0 ≤ n := by omega
    simp only [chooseCeiling, RoundingMode.reflected, direction, decide_not]
  | halfAwayFromZero =>
    have direction :
        (d < 2 * (d - r) ∨ (d = 2 * (d - r) ∧ 0 ≤ -n)) ↔
        ¬ (d < 2 * r ∨ (d = 2 * r ∧ 0 ≤ n)) := by omega
    simp only [chooseCeiling, RoundingMode.reflected, direction, decide_not]

theorem round_rational_negation (n d : Int) (mode : RoundingMode) (hd : 0 < d) :
    roundRational (-n) d mode = -roundRational n d mode.reflected := by
  by_cases hexact : n % d = 0
  · have divisible := Int.dvd_of_emod_eq_zero hexact
    simp [roundRational, hexact, Int.neg_emod, divisible, Int.neg_ediv_of_dvd divisible]
  · have notDivisible : ¬ d ∣ n := fun h => hexact (Int.emod_eq_zero_of_dvd h)
    have hn : n ≠ 0 := by
      intro zero
      exact hexact (by simp [zero])
    have quotient : (-n) / d = -(n / d) - 1 := by
      rw [Int.neg_ediv]
      simp [notDivisible, Int.sign_eq_one_of_pos hd]
    have remainder : (-n) % d = d - n % d := by
      rw [Int.neg_emod]
      simp [notDivisible, Int.natAbs_of_nonneg (Int.le_of_lt hd)]
    have oppositeNonzero : d - n % d ≠ 0 := by
      have := Int.emod_lt_of_pos n hd
      omega
    simp [roundRational, quotient, remainder, oppositeNonzero, hexact,
      choose_ceiling_reflects n d (n % d) mode hn]
    cases chooseCeiling n d (n % d) mode.reflected <;> simp <;> omega

theorem calculated_rate_preserves_scale (input : RateInput) :
    (calculateRate input).scale = input.rounding.scale := rfl

theorem check_rate_correct (input : RateInput) (candidate : RateResult) :
    checkRate input candidate = true ↔
      candidate.amount = (calculateRate input).amount ∧ candidate.scale = (calculateRate input).scale ∧
      0 < candidate.exactDenominator ∧
      candidate.exactNumerator * (calculateRate input).exactDenominator =
        (calculateRate input).exactNumerator * candidate.exactDenominator := by
  simp [checkRate, checkRateAgainst, and_assoc]

theorem calculated_rate_denominator_pos (input : RateInput) (h : 0 < input.denominator) :
    0 < (calculateRate input).exactDenominator :=
  Int.mul_pos h (Int.pow_pos (by decide))

/-- Every accepted exact fraction denotes the same rational number. -/
theorem check_rate_fraction_unique {input : RateInput} (h : 0 < input.denominator) {first second : RateResult}
    (accepted₁ : checkRate input first = true) (accepted₂ : checkRate input second = true) :
    first.exactNumerator * second.exactDenominator = second.exactNumerator * first.exactDenominator := by
  obtain ⟨-, -, -, cross₁⟩ := (check_rate_correct input first).mp accepted₁
  obtain ⟨-, -, -, cross₂⟩ := (check_rate_correct input second).mp accepted₂
  have positive := calculated_rate_denominator_pos input h
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt positive)
  calc first.exactNumerator * second.exactDenominator * (calculateRate input).exactDenominator
      = (first.exactNumerator * (calculateRate input).exactDenominator) * second.exactDenominator := by
        rw [Int.mul_assoc, Int.mul_comm second.exactDenominator, ← Int.mul_assoc]
    _ = (calculateRate input).exactNumerator * first.exactDenominator * second.exactDenominator := by rw [cross₁]
    _ = (second.exactNumerator * (calculateRate input).exactDenominator) * first.exactDenominator := by
        rw [cross₂, Int.mul_assoc, Int.mul_comm first.exactDenominator, ← Int.mul_assoc]
    _ = second.exactNumerator * first.exactDenominator * (calculateRate input).exactDenominator := by
        rw [Int.mul_assoc, Int.mul_comm (calculateRate input).exactDenominator, ← Int.mul_assoc]

end AccountingCore
