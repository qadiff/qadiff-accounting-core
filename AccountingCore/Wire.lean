import AccountingCore.Model
import Lean.Data.Json

namespace AccountingCore.Protocol
open Lean

def maxAmountLength : Nat := 1024

section StrictJson
open Std.Internal.Parsec Std.Internal.Parsec.String

def duplicatePropertyError : String := "DUPLICATE_PROPERTY"

/-- Lean reads a JSON number digit by digit and then multiplies it by `10 ^ exponent`, so the time grows with the
square of its digits and the memory with its exponent. A number may therefore have at most 1024 characters and an
exponent of at most two significant digits, so that it takes little more memory than its text. Looks at the
number at `it` without consuming or copying it; its characters are ASCII, so its byte size is its length. -/
private def numberFits : Parser Unit := fun it =>
  let number := (it.1.sliceFrom it.2).takeWhile fun (c : Char) => c.isDigit || "+-.eE".contains c
  -- The exponent's significant digits follow `e` or `E`, a sign and leading zeros.
  let exponent := (number.dropWhile fun (c : Char) => c != 'e' && c != 'E').drop 1
  let significant := exponent.dropWhile fun (c : Char) => "+-0".contains c
  if number.utf8ByteSize ≤ maxAmountLength && significant.utf8ByteSize ≤ 2 then .success it ()
  else fail s!"LIMIT: the JSON number at offset {repr it.2.offset.byteIdx} has more than 1024 characters or an \
    exponent of more than two digits" it

/- Lean's JSON grammar, except that an object may not repeat a property name and each number must pass
`numberFits`. Property names are compared after Lean decodes their escapes, so `"a"` and `"\u0061"` are the
same name. -/
mutual
  private partial def strictArray (items : Array Json) : Parser (Array Json) := do
    let items := items.push (← strictValue)
    match ← any with
    | ']' => ws; pure items
    | ',' => ws; strictArray items
    | _ => fail "unexpected character in array"

  private partial def strictObject (members : Std.TreeMap.Raw String Json) :
      Parser (Std.TreeMap.Raw String Json) := do
    Json.Parser.lookahead (fun c => c == '"') "\""; skip
    let name ← Json.Parser.str; ws
    if members.contains name then fail s!"{duplicatePropertyError}:{name}"
    Json.Parser.lookahead (fun c => c == ':') ":"; skip; ws
    let members := members.insert name (← strictValue)
    match ← any with
    | '}' => ws; pure members
    | ',' => ws; strictObject members
    | _ => fail "unexpected character in object"

  private partial def strictValue : Parser Json := do
    match ← peek! with
    | '[' =>
      skip; ws
      if (← peek!) == ']' then skip; ws; pure (.arr #[]) else .arr <$> strictArray #[]
    | '{' =>
      skip; ws
      if (← peek!) == '}' then skip; ws; pure (.obj ∅) else .obj <$> strictObject ∅
    | c =>
      if c == '-' || c.isDigit then numberFits
      Json.Parser.anyCore
end

/-- Parse one JSON document like `Json.parse`, rejecting repeated property names in any object. -/
def parseJson (text : String) : Except String Json :=
  match (ws *> strictValue <* eof) ⟨text, text.startPos⟩ with
  | .success _ json => .ok json
  | .error position error =>
    let message := toString error
    .error (if message.startsWith duplicatePropertyError || message.startsWith "LIMIT" then message
      else s!"offset {repr position.2.offset.byteIdx}: {message}")

end StrictJson

def ensure (condition : Bool) (message : String) : Except String Unit :=
  if condition then pure () else throw message

theorem ensure_bind_ok {α} {condition : Bool} {message : String} {k : Unit → Except String α} {a : α}
    (h : (ensure condition message >>= k) = .ok a) : condition = true ∧ k () = .ok a := by
  cases condition with
  | false => cases h
  | true => exact ⟨rfl, h⟩

def fields (j : Json) (names : List String) : Except String Unit := do
  let obj ← j.getObj?
  let keys := obj.toList.map Prod.fst
  ensure (keys.length == names.length && keys.all names.contains)
    "FIELDS: missing or unknown object property"

private def asciiWhitespace (c : Char) : Bool :=
  c == ' ' || ('\t' ≤ c && c ≤ '\r')

def identifier (j : Json) : Except String String := do
  let s ← j.getStr?
  ensure (!s.isEmpty && s.length ≤ 128 && !asciiWhitespace s.front && !asciiWhitespace s.back)
    "IDENTIFIER: expected 1..128 characters without surrounding ASCII whitespace"
  pure s

def naturalUpTo (j : Json) (maximum : Nat) (message : String) : Except String Nat := do
  let number ← j.getNum?.mapError (fun _ => message)
  if number.exponent == 0 then
    ensure (0 ≤ number.mantissa && number.mantissa ≤ (maximum : Int)) message
    return number.mantissa.toNat
  let (sign, significand, magnitude) := number.normalize
  if sign == 0 then return 0
  -- Bound the exponent before raising 10 to any power.
  ensure (sign == 1 && significand ≤ maximum && magnitude ≤ ((toString maximum).length : Int)) message
  let digits := (toString significand).length
  ensure ((digits : Int) ≤ magnitude) message
  let value := significand * 10 ^ (magnitude.toNat - digits)
  ensure (value ≤ maximum) message
  return value

def amount (j : Json) : Except String Int := do
  let s ← j.getStr?
  ensure (s.length ≤ maxAmountLength) "AMOUNT: exceeds 1024 characters"
  let some n := s.toInt? | throw "AMOUNT: expected integer string"
  ensure (toString n == s) "AMOUNT: expected canonical integer string"
  pure n

def list (j : Json) (limit : Nat) (parse : Json → Except String α) : Except String (List α) := do
  let xs ← j.getArr?
  ensure (xs.size ≤ limit) "LIMIT: array exceeds protocol limit"
  xs.toList.mapM parse

def readField (j : Json) (name : String) (parse : Json → Except String α) : Except String α :=
  j.getObjVal? name >>= parse

def readList (j : Json) (name : String) (limit : Nat) (parse : Json → Except String α) :
    Except String (List α) :=
  readField j name (list · limit parse)

def readAmount (j : Json) (name : String) : Except String Int :=
  readField j name amount

/-- The object's properties are the `required` names plus any of the `optional` ones. -/
def fieldsAmong (j : Json) (required optional : List String) : Except String Unit := do
  let keys := (← j.getObj?).toList.map Prod.fst
  ensure (required.all keys.contains && keys.all fun key => required.contains key || optional.contains key)
    "FIELDS: missing or unknown object property"

/-- Insert `id` after an error's code, keeping any detail: `CODE: detail` becomes `CODE:id: detail`. -/
def located (id error : String) : String :=
  match error.splitOn ":" with
  | code :: detail => String.intercalate ":" (code :: id :: detail)
  | [] => id

def hasField (j : Json) (name : String) : Bool := (j.getObjVal? name).toOption.isSome

def optionalField (j : Json) (name : String) (parse : Json → Except String α) : Except String (Option α) :=
  match j.getObjVal? name with
  | .ok value => some <$> parse value
  | .error _ => pure none

def parseKey (j : Json) : Except String Key := do
  return ⟨← readField j "account" identifier, ← readField j "unit" identifier⟩

def amountJson (n : Int) : Json := toJson (toString n)

def amountFits (n : Int) : Bool := (toString n).length ≤ maxAmountLength

/-- Whether every string in `j` has at most `maxAmountLength` characters. Every amount is a JSON string, so this
bounds each amount of a response; identifiers and the other strings of a successful response are far shorter. -/
partial def stringsFit : Json → Bool
  | .str s => s.length ≤ maxAmountLength
  | .arr items => items.all stringsFit
  | .obj members => members.all fun _ value => stringsFit value
  | _ => true

end AccountingCore.Protocol
