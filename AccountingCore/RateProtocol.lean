import AccountingCore.Rate
import AccountingCore.Wire

namespace AccountingCore.Protocol
open Lean

private def roundingMode (j : Json) : Except String RoundingMode := do
  match ← j.getStr? with
  | "floor" => pure .floor
  | "ceiling" => pure .ceiling
  | "towardZero" => pure .towardZero
  | "awayFromZero" => pure .awayFromZero
  | "halfAwayFromZero" => pure .halfAwayFromZero
  | _ => throw "ROUNDING_MODE: expected floor, ceiling, towardZero, awayFromZero, or halfAwayFromZero"

private def scale (j : Json) : Except String Nat :=
  naturalUpTo j 18 "RATE_SCALE: expected a whole JSON number from 0 to 18"

private def positiveDenominator (j : Json) : Except String Int := do
  let d ← amount j
  ensure (0 < d) "RATE_DENOMINATOR: expected a positive integer string"
  return d

private def parseRounding (j : Json) : Except String RoundingRule := do
  fields j ["mode", "scale"]
  return ⟨← readField j "mode" roundingMode, ← readField j "scale" scale⟩

def parseRateInput (j : Json) : Except String RateInput := do
  fields j ["amount", "sourceScale", "numerator", "denominator", "rounding"]
  return { amount := ← readAmount j "amount",
           sourceScale := ← readField j "sourceScale" scale,
           numerator := ← readAmount j "numerator",
           denominator := ← readField j "denominator" positiveDenominator,
           rounding := ← readField j "rounding" parseRounding }

def parseRateResult (j : Json) : Except String RateResult := do
  fields j ["amount", "scale", "exactNumerator", "exactDenominator"]
  return { amount := ← readAmount j "amount",
           scale := ← readField j "scale" scale,
           exactNumerator := ← readAmount j "exactNumerator",
           exactDenominator := ← readField j "exactDenominator" positiveDenominator }

def rateResultJson (result : RateResult) : Json := Json.mkObj
  [("amount", amountJson result.amount), ("scale", toJson result.scale),
   ("exactNumerator", amountJson result.exactNumerator), ("exactDenominator", amountJson result.exactDenominator)]

def ensureRateAmounts (result : RateResult) : Except String Unit :=
  ensure ([result.amount, result.exactNumerator, result.exactDenominator].all amountFits)
    "LIMIT_RESULT: rate result amount exceeds 1024 characters"

end AccountingCore.Protocol
