import AccountingCore.Model
import AccountingCore.Validation
import AccountingCore.Wire

/-! Ledger snapshots and results on the wire, and the shared admission of a ledger. -/
namespace AccountingCore.Protocol
open Lean

def maxEntries : Nat := 1000

def parsePosting (j : Json) : Except String Posting := do
  fields j ["account", "unit", "amount"]
  pure { key := ← parseKey j, amount := ← readAmount j "amount" }

def parseUnit (j : Json) : Except String UnitDef := do
  fields j ["id", "scale"]
  let scale ← naturalUpTo (← j.getObjVal? "scale") 18
    "UNIT_SCALE: expected a whole JSON number from 0 to 18"
  pure { id := ← readField j "id" identifier, scale }

def parseEntry (j : Json) : Except String Entry := do
  fields j ["id", "postings"]
  let postings ← readList j "postings" maxLedgerPostings parsePosting
  ensure (!postings.isEmpty) "EMPTY_ENTRY: at least one posting is required"
  pure { id := ← readField j "id" identifier, postings }

def parseInput (j : Json) : Except String Input := do
  fields j ["units", "opening", "entries"]
  pure { units := ← readList j "units" 100 parseUnit,
         opening := ← readList j "opening" maxLedgerPostings parsePosting,
         entries := ← readList j "entries" maxEntries parseEntry }

/-- Ledger and statement operations use the same admission rules and trial balance. -/
def checkedRows (i : Input) : Except String (List Row) := do
  validateLedger i
  let rows := specifiedRows i
  ensure (rows.all fun r => [r.opening, r.debit, r.credit, r.closing].all amountFits)
    "LIMIT_RESULT: aggregate amount exceeds 1024 characters"
  pure rows

def parseRow (j : Json) : Except String Row := do
  fields j ["account", "unit", "opening", "debit", "credit", "closing"]
  pure { key := ← parseKey j,
         opening := ← readAmount j "opening", debit := ← readAmount j "debit",
         credit := ← readAmount j "credit", closing := ← readAmount j "closing" }

def parseResult (j : Json) : Except String Result := do
  fields j ["rows", "carryForward"]
  pure { rows := ← readList j "rows" maxLedgerPostings parseRow,
         carryForward := ← readList j "carryForward" maxLedgerPostings parsePosting }

def postingJson (p : Posting) : Json := Json.mkObj
  [("account", toJson p.key.account), ("unit", toJson p.key.unit), ("amount", amountJson p.amount)]

def rowJson (r : Row) : Json := Json.mkObj
  [("account", toJson r.key.account), ("unit", toJson r.key.unit),
   ("opening", amountJson r.opening), ("debit", amountJson r.debit),
   ("credit", amountJson r.credit), ("closing", amountJson r.closing)]

def resultJson (r : Result) : Json := Json.mkObj
  [("rows", toJson (r.rows.map rowJson)), ("carryForward", toJson (r.carryForward.map postingJson))]

def entryJson (entry : Entry) : Json := Json.mkObj
  [("id", toJson entry.id), ("postings", toJson (entry.postings.map postingJson))]

theorem checkedRows_ok {i : Input} {rows : List Row} (h : checkedRows i = .ok rows) :
    validateLedger i = .ok () ∧ rows = specifiedRows i := by
  obtain ⟨_, valid, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := ensure_bind_ok h
  cases h
  exact ⟨valid, rfl⟩

end AccountingCore.Protocol
