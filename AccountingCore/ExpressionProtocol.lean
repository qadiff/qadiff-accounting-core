import AccountingCore.Expressions
import AccountingCore.LedgerProtocol
import AccountingCore.RateProtocol
import AccountingCore.StatementProtocol

/-! The `calculateExpressions` request: exact postfix expressions, optionally over the trial balance
and statements of one unit of a validated ledger. -/
namespace AccountingCore.Protocol
open Lean

def maxExpressions : Nat := 2000
def maxExpressionTokens : Nat := 256

private def token (j : Json) : Except String Token := do
  match ← j.getStr? with
  | "+" => pure (.operator .add)
  | "-" => pure (.operator .subtract)
  | "*" => pure (.operator .multiply)
  | "/" => pure (.operator .divide)
  | "max" => pure (.operator .maximum)
  | "min" => pure (.operator .minimum)
  | text =>
    -- A token that starts like a number must be a canonical integer; anything else names a value.
    if text.front.isDigit || ((text.front == '-' || text.front == '+') && 1 < text.length) then
      let number := "EXPRESSION_NUMBER: expected a canonical integer of at most 64 characters"
      let some n := text.toInt? | throw number
      ensure (text.length ≤ 64 && toString n == text) number
      pure (.number n)
    else
      ensure (!text.isEmpty && text.length ≤ 256) "EXPRESSION_VALUE: a value name has 1 to 256 characters"
      pure (.value text)

private structure ExpressionRequest where
  id : String
  tokens : List Token
  rounding : Option RoundingRule

private def parseExpression (j : Json) : Except String ExpressionRequest := do
  fieldsAmong j ["id", "tokens"] ["rounding"]
  return { id := ← readField j "id" identifier, tokens := ← readList j "tokens" maxExpressionTokens token,
           rounding := ← optionalField j "rounding" parseRounding }

/-- Values named by the trial balance and statements of one unit of a validated ledger. -/
private def ledgerLookup (j : Json) : Except String (String → Option Rat) := do
  fields j ["input", "reporting", "unit"]
  let input ← readField j "input" parseInput
  let unit ← readField j "unit" identifier
  let rows ← checkedRows input
  let result ← statementsFromRows input rows (← readField j "reporting" parseReporting)
  let some statement := result.statements.find? (·.unit == unit)
    | throw "EXPRESSION_UNIT: the unit is not declared in the ledger"
  return ledgerValue (rows.filter (·.key.unit == unit)) statement

/-- Prefix an evaluation error code with the expression id, keeping any detail after it. -/
private def located (id error : String) : String :=
  match error.splitOn ":" with
  | code :: detail => String.intercalate ":" (code :: id :: detail)
  | [] => id

def handleExpressions (j : Json) : Except String Json := do
  fieldsAmong j ["protocolVersion", "operation", "expressions"] ["ledger"]
  let lookup ← if hasField j "ledger" then ledgerLookup (← j.getObjVal? "ledger") else pure fun _ => none
  let expressions ← readList j "expressions" maxExpressions parseExpression
  let ids := expressions.map (·.id)
  ensure (ids.eraseDups.length == ids.length) "DUPLICATE_EXPRESSION_ID"
  let values ← expressions.mapM fun e => do
    let value ← (evaluate lookup e.tokens).mapError (located e.id)
    let rounded := e.rounding.map fun rule => (roundRational (value.num * 10 ^ rule.scale) value.den rule.mode, rule.scale)
    ensure ([value.num, (value.den : Int), (rounded.map (·.1)).getD 0].all amountFits)
      "LIMIT_RESULT: expression value exceeds 1024 characters"
    return Json.mkObj ([("id", toJson e.id), ("numerator", amountJson value.num),
      ("denominator", amountJson value.den)] ++
      match rounded with
      | some (amount, scale) => [("amount", amountJson amount), ("scale", toJson scale)]
      | none => [])
  return Json.mkObj [("values", toJson values)]

end AccountingCore.Protocol
