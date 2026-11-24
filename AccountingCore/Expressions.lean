import AccountingCore.Statements
import AccountingCore.Rate

/-! Exact rational expressions in postfix notation over integer literals and named ledger values. -/
namespace AccountingCore

inductive Operator | add | subtract | multiply | divide | maximum | minimum
  deriving Repr, BEq, DecidableEq

inductive Token where
  | number (value : Int)
  | value (name : String)
  | operator (op : Operator)
  deriving Repr, BEq, DecidableEq

def Operator.apply : Operator → Rat → Rat → Except String Rat
  | .add, a, b => pure (a + b)
  | .subtract, a, b => pure (a - b)
  | .multiply, a, b => pure (a * b)
  | .divide, a, b => if b = 0 then throw "DIVISION_BY_ZERO" else pure (a / b)
  | .maximum, a, b => pure (max a b)
  | .minimum, a, b => pure (min a b)

/-- Apply one token to the evaluation stack. -/
def Token.step (lookup : String → Option Rat) (stack : List Rat) : Token → Except String (List Rat)
  | .number n => pure ((n : Rat) :: stack)
  | .value name => match lookup name with
    | some v => pure (v :: stack)
    | none => throw s!"UNKNOWN_VALUE:{name}"
  | .operator op => match stack with
    | b :: a :: rest => return (← op.apply a b) :: rest
    | _ => throw "EXPRESSION_STACK"

def run (lookup : String → Option Rat) (tokens : List Token) (stack : List Rat) : Except String (List Rat) :=
  tokens.foldlM (fun stack token => token.step lookup stack) stack

/-- The value of a postfix expression that leaves exactly one value on the stack. -/
def evaluate (lookup : String → Option Rat) (tokens : List Token) : Except String Rat := do
  match ← run lookup tokens [] with
  | [result] => pure result
  | _ => throw "EXPRESSION_STACK"

/-! The postfix form of a tree has the tree's standard meaning. -/

inductive Expr where
  | number (value : Int)
  | value (name : String)
  | binary (op : Operator) (left right : Expr)

def Expr.eval (lookup : String → Option Rat) : Expr → Except String Rat
  | .number n => pure n
  | .value name => match lookup name with
    | some v => pure v
    | none => throw s!"UNKNOWN_VALUE:{name}"
  | .binary op left right => do op.apply (← left.eval lookup) (← right.eval lookup)

def Expr.postfix : Expr → List Token
  | .number n => [.number n]
  | .value name => [.value name]
  | .binary op left right => left.postfix ++ right.postfix ++ [.operator op]

private theorem run_postfix (lookup : String → Option Rat) (e : Expr) (rest : List Token) (stack : List Rat) :
    run lookup (e.postfix ++ rest) stack = (do run lookup rest ((← e.eval lookup) :: stack)) := by
  induction e generalizing rest stack with
  | number n => simp [run, Expr.postfix, Expr.eval, Token.step]
  | value name =>
    simp only [run, Expr.postfix, Expr.eval, List.singleton_append, List.foldlM_cons, Token.step]
    split <;> rfl
  | binary op left right ihl ihr =>
    simp only [Expr.postfix, List.append_assoc]
    rw [ihl]
    cases hl : left.eval lookup with
    | error => simp [Expr.eval, hl, bind, Except.bind]
    | ok l =>
      simp only [bind, Except.bind]
      rw [ihr]
      cases hr : right.eval lookup with
      | error => simp [Expr.eval, hl, hr, bind, Except.bind]
      | ok r =>
        simp only [Expr.eval, hl, hr, bind, Except.bind, run, List.singleton_append, List.foldlM_cons, Token.step]
        cases op.apply l r <;> rfl

/-- Postfix evaluation computes the tree's exact rational value. -/
theorem evaluate_postfix (lookup : String → Option Rat) (e : Expr) :
    evaluate lookup e.postfix = e.eval lookup := by
  have := run_postfix lookup e [] []
  simp only [List.append_nil] at this
  simp only [evaluate, this]
  cases e.eval lookup <;> rfl

end AccountingCore

namespace AccountingCore

/-- Named values of one unit: trial-balance fields of an account (`opening:`, `debit:`, `credit:`,
`closing:` followed by its id) and statement totals by name. Built once, so each lookup is constant time. -/
def ledgerValues (rows : List Row) (statement : UnitStatements) : Std.HashMap String Rat :=
  let pl := statement.profitAndLoss
  let bs := statement.balanceSheet
  let cf := statement.cashFlow
  let totals : List (String × Int) := [
    ("revenue", pl.revenue.total), ("expenses", pl.expenses.total), ("netIncome", pl.netIncome),
    ("assets", bs.assets.total), ("liabilities", bs.liabilities.total), ("equity", bs.equity.total),
    ("openingUnclosedIncome", bs.openingUnclosedIncome), ("totalEquity", bs.totalEquity),
    ("cash", bs.cashAndEquivalents), ("openingCash", cf.openingCash), ("operating", cf.operating),
    ("investing", cf.investing), ("financing", cf.financing), ("netChange", cf.netChange)]
  let fields := rows.flatMap fun row => [(s!"opening:{row.key.account}", row.opening),
    (s!"debit:{row.key.account}", row.debit), (s!"credit:{row.key.account}", row.credit),
    (s!"closing:{row.key.account}", row.closing)]
  Std.HashMap.ofList ((fields ++ totals).map fun (name, value) => (name, (value : Rat)))

/-- The value named in `ledgerValues`, looked up in the lists themselves. -/
def ledgerValue (rows : List Row) (statement : UnitStatements) (name : String) : Option Rat :=
  let pl := statement.profitAndLoss
  let bs := statement.balanceSheet
  let cf := statement.cashFlow
  let totals : List (String × Int) := [
    ("revenue", pl.revenue.total), ("expenses", pl.expenses.total), ("netIncome", pl.netIncome),
    ("assets", bs.assets.total), ("liabilities", bs.liabilities.total), ("equity", bs.equity.total),
    ("openingUnclosedIncome", bs.openingUnclosedIncome), ("totalEquity", bs.totalEquity),
    ("cash", bs.cashAndEquivalents), ("openingCash", cf.openingCash), ("operating", cf.operating),
    ("investing", cf.investing), ("financing", cf.financing), ("netChange", cf.netChange)]
  let fields : List (String × (Row → Int)) :=
    [("opening:", (·.opening)), ("debit:", (·.debit)), ("credit:", (·.credit)), ("closing:", (·.closing))]
  match fields.find? (name.startsWith ·.1) with
  | some (pre, get) =>
    let account := (name.drop pre.length).toString
    (rows.find? (·.key.account == account)).map fun row => ((get row : Int) : Rat)
  | none => (totals.lookup name).map fun value => (value : Rat)

end AccountingCore
