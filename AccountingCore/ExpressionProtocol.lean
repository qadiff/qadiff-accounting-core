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
    -- Literals are read as §1 amounts, so any amount Core returns can be passed back as a literal, and the
    -- length is checked before the conversion, whose cost grows with the square of the digits.
    if text.front.isDigit || ((text.front == '-' || text.front == '+') && 1 < text.length) then
      (Token.number <$> amount j).mapError fun _ =>
        "EXPRESSION_NUMBER: expected a canonical integer of at most 1024 characters"
    else
      ensure (!text.isEmpty && text.length ≤ 256) "EXPRESSION_VALUE: a value name has 1 to 256 characters"
      pure (.value text)

private structure ExpressionRequest where
  id : String
  tokens : List Token
  rounding : Option RoundingRule

private def parseExpression (j : Json) : Except String ExpressionRequest := do
  fieldsAmong j ["id", "tokens"] ["rounding"]
  let id ← readField j "id" identifier
  return { id, tokens := ← (readList j "tokens" maxExpressionTokens token).mapError (located id),
           rounding := ← (optionalField j "rounding" parseRounding).mapError (located id) }

/-- Values named by the trial balance and statements of one unit of a validated ledger. The statements pass the
amount limit, as in `calculateStatements`, although the response shows only the expression values. -/
private def ledgerLookup (j : Json) : Except String (String → Option Rat) := do
  fields j ["input", "reporting", "unit"]
  let input ← readField j "input" parseInput
  let unit ← readField j "unit" identifier
  let trial ← checkedTrialBalance input
  let result ← statementsFromRows input trial (← readField j "reporting" parseReporting)
  ensureStatementAmounts result
  let some statement := result.statements.find? (·.unit == unit)
    | throw "EXPRESSION_UNIT: the unit is not declared in the ledger"
  return (ledgerValues (trial.rows.filter (·.key.unit == unit)) statement).get?

def handleExpressions (j : Json) : Except String Json := do
  fieldsAmong j ["protocolVersion", "operation", "expressions"] ["ledger"]
  let lookup ← if hasField j "ledger" then ledgerLookup (← j.getObjVal? "ledger") else pure fun _ => none
  let expressions ← readList j "expressions" maxExpressions parseExpression
  let ids := expressions.map (·.id)
  ensure (distinct ids) "DUPLICATE_EXPRESSION_ID"
  let values ← expressions.mapM fun e => do
    let value ← (evaluate lookup e.tokens).mapError (located e.id)
    let rounded := e.rounding.map fun rule => (roundFraction value rule, rule.scale)
    ensure ([value.num, (value.den : Int), (rounded.map (·.1)).getD 0].all amountFits)
      s!"LIMIT_RESULT:{e.id}: expression value exceeds 1024 characters"
    return Json.mkObj ([("id", toJson e.id), ("numerator", amountJson value.num),
      ("denominator", amountJson value.den)] ++
      match rounded with
      | some (amount, scale) => [("amount", amountJson amount), ("scale", toJson scale)]
      | none => [])
  return Json.mkObj [("values", toJson values)]

end AccountingCore.Protocol
