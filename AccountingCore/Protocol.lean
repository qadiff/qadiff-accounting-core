import AccountingCore
import Lean.Data.Json

namespace AccountingCore.Protocol
open Lean

def maxCalculateRequestBytes : Nat := 16 * 1024 * 1024
def maxCheckRequestBytes : Nat := 256 * 1024 * 1024
def requestLimitError : String := "LIMIT: request exceeds 256 MiB"

private def protocolVersion : Nat := 1

private def envelope (ok : Bool) (payload : List (String × Json)) : Json :=
  Json.mkObj ([("protocolVersion", toJson protocolVersion), ("ok", toJson ok)] ++ payload)

def ensure (condition : Bool) (message : String) : Except String Unit :=
  if condition then pure () else throw message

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

private def naturalFrom (j : Json) (allowed : List Nat) (message : String) : Except String Nat := do
  let value ← j.getNum?.mapError (fun _ => message)
  let normalized := value.normalize
  let some n := allowed.find? (fun n => (JsonNumber.fromNat n).normalize == normalized) | throw message
  pure n

def amount (j : Json) : Except String Int := do
  let s ← j.getStr?
  ensure (s.length ≤ 1024) "AMOUNT: exceeds 1024 characters"
  let some n := s.toInt? | throw "AMOUNT: expected integer string"
  ensure (toString n == s) "AMOUNT: expected canonical integer string"
  pure n

def list (j : Json) (limit : Nat) (parse : Json → Except String α) : Except String (List α) := do
  let xs ← j.getArr?
  ensure (xs.size ≤ limit) "LIMIT: array exceeds protocol limit"
  xs.toList.mapM parse

private def parseKey (j : Json) : Except String Key := do
  return ⟨← identifier (← j.getObjVal? "account"), ← identifier (← j.getObjVal? "unit")⟩

def parsePosting (j : Json) : Except String Posting := do
  fields j ["account", "unit", "amount"]
  pure { key := ← parseKey j, amount := ← amount (← j.getObjVal? "amount") }

def parseUnit (j : Json) : Except String UnitDef := do
  fields j ["id", "scale"]
  let scale ← naturalFrom (← j.getObjVal? "scale") (List.range 19)
    "UNIT_SCALE: expected a whole JSON number from 0 to 18"
  pure { id := ← identifier (← j.getObjVal? "id"), scale }

def parseEntry (j : Json) : Except String Entry := do
  fields j ["id", "postings"]
  let postings ← list (← j.getObjVal? "postings") 20000 parsePosting
  ensure (!postings.isEmpty) "EMPTY_ENTRY: at least one posting is required"
  pure { id := ← identifier (← j.getObjVal? "id"), postings }

def parseInput (j : Json) : Except String Input := do
  fields j ["units", "opening", "entries"]
  pure { units := ← list (← j.getObjVal? "units") 100 parseUnit,
         opening := ← list (← j.getObjVal? "opening") 20000 parsePosting,
         entries := ← list (← j.getObjVal? "entries") 1000 parseEntry }

/-- Both wire operations use the same validated snapshot and reference result. -/
private def checkedReference (i : Input) : Except String Result := do
  let unitIds := i.units.map (·.id)
  ensure (!unitIds.isEmpty && unitIds.eraseDups.length == unitIds.length)
    "UNIT_DEFINITIONS: units must be nonempty and unique"
  let ids := i.entries.map (·.id)
  ensure (ids.eraseDups.length == ids.length) "DUPLICATE_ENTRY_ID"
  let oks := i.opening.map (·.key)
  ensure (oks.eraseDups.length == oks.length) "DUPLICATE_OPENING_KEY"
  let ps := i.opening ++ movements i
  ensure (ps.length ≤ 20000) "LIMIT: at most 20000 postings including opening"
  ensure (ps.all fun p => unitIds.contains p.key.unit) "UNKNOWN_UNIT"
  for u in i.units do
    ensure (unitTotal i.opening u.id == 0) s!"UNBALANCED_OPENING:{u.id}"
    for e in i.entries do
      ensure (unitTotal e.postings u.id == 0) s!"UNBALANCED_ENTRY:{e.id}:{u.id}"
  let reference := calculate i
  ensure (reference.rows.all fun r =>
    [r.opening, r.debit, r.credit, r.closing].all fun n => (toString n).length ≤ 1024)
    "LIMIT_RESULT: aggregate amount exceeds 1024 characters"
  pure reference

def parseRow (j : Json) : Except String Row := do
  fields j ["account", "unit", "opening", "debit", "credit", "closing"]
  pure { key := ← parseKey j,
         opening := ← amount (← j.getObjVal? "opening"),
         debit := ← amount (← j.getObjVal? "debit"),
         credit := ← amount (← j.getObjVal? "credit"),
         closing := ← amount (← j.getObjVal? "closing") }

def parseResult (j : Json) : Except String Result := do
  fields j ["rows", "carryForward"]
  pure { rows := ← list (← j.getObjVal? "rows") 20000 parseRow,
         carryForward := ← list (← j.getObjVal? "carryForward") 20000 parsePosting }

def postingJson (p : Posting) : Json := Json.mkObj
  [("account", toJson p.key.account), ("unit", toJson p.key.unit), ("amount", toJson (toString p.amount))]

def rowJson (r : Row) : Json := Json.mkObj
  [("account", toJson r.key.account), ("unit", toJson r.key.unit),
   ("opening", toJson (toString r.opening)), ("debit", toJson (toString r.debit)),
   ("credit", toJson (toString r.credit)), ("closing", toJson (toString r.closing))]

def resultJson (r : Result) : Json := Json.mkObj
  [("rows", toJson (r.rows.map rowJson)), ("carryForward", toJson (r.carryForward.map postingJson))]

private def diagnostics (expected r : Result) : Array String := Id.run do
  let mut errors := #[]
  for row in expected.rows do
    match r.rows.filter (fun x => x.key == row.key) with
    | [found] =>
      if found != row then
        errors := errors.push s!"ROW_VALUE:{row.key.account}:{row.key.unit}"
    | _ => errors := errors.push s!"ROW_CARDINALITY:{row.key.account}:{row.key.unit}"
  if r.rows.any (fun row => !(expected.rows.any fun x => x.key == row.key)) then
    errors := errors.push "EXTRA_ROW"
  if !(decide (r.carryForward.Perm expected.carryForward)) then
    errors := errors.push "CARRY_FORWARD_MISMATCH"
  return errors

private def handle (j : Json) (requestBytes : Nat) : Except String Json := do
  let _ ← naturalFrom (← j.getObjVal? "protocolVersion") [protocolVersion] "PROTOCOL_VERSION: expected 1"
  let operation ← (← j.getObjVal? "operation").getStr?
  let commonFields := ["protocolVersion", "operation", "input"]
  let shouldCheck ← match operation with
    | "calculate" => do
      ensure (requestBytes ≤ maxCalculateRequestBytes) "LIMIT: calculate request exceeds 16 MiB"
      fields j commonFields
      pure false
    | "check" => do
      fields j (commonFields ++ ["result"])
      pure true
    | _ => throw "OPERATION: expected calculate or check"
  let input ← parseInput (← j.getObjVal? "input")
  let reference ← checkedReference input
  if shouldCheck then
    let actual ← parseResult (← j.getObjVal? "result")
    let valid := checkAgainst reference actual
    return envelope true [("valid", toJson valid),
                          ("errors", toJson (if valid then #[] else diagnostics reference actual))]
  else
    return envelope true [("result", resultJson reference)]

def errorResponse (error : String) : Json :=
  envelope false [("error", toJson error)]

def response (text : String) : Json :=
  let requestBytes := text.utf8ByteSize
  let result := do
    ensure (requestBytes ≤ maxCheckRequestBytes) requestLimitError
    let request ← Json.parse text
    handle request requestBytes
  match result with
  | .ok value => value
  | .error error => errorResponse error

end AccountingCore.Protocol
