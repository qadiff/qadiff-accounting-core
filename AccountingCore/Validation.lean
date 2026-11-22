import AccountingCore.Model

namespace AccountingCore

def maxLedgerPostings : Nat := 20000

/-- Validate ledger semantics shared by trial-balance and financial-statement requests. -/
def validateLedger (input : Input) : Except String Unit := do
  let unitIds := input.units.map (·.id)
  unless !unitIds.isEmpty && unitIds.eraseDups.length == unitIds.length do
    throw "UNIT_DEFINITIONS: units must be nonempty and unique"
  let entryIds := input.entries.map (·.id)
  unless entryIds.eraseDups.length == entryIds.length do
    throw "DUPLICATE_ENTRY_ID"
  let openingKeys := input.opening.map (·.key)
  unless openingKeys.eraseDups.length == openingKeys.length do
    throw "DUPLICATE_OPENING_KEY"
  let postingCount := input.entries.foldl (fun count entry => count + entry.postings.length) input.opening.length
  unless postingCount ≤ maxLedgerPostings do
    throw "LIMIT: at most 20000 postings including opening"
  let usesKnownUnits (postings : List Posting) := postings.all (fun p => unitIds.contains p.key.unit)
  unless usesKnownUnits input.opening && input.entries.all (fun entry => usesKnownUnits entry.postings) do
    throw "UNKNOWN_UNIT"
  unless input.entries.all (fun e => !e.postings.isEmpty) do
    throw "EMPTY_ENTRY: at least one posting is required"
  for unit in input.units do
    unless unitTotal input.opening unit.id == 0 do
      throw s!"UNBALANCED_OPENING:{unit.id}"
    for entry in input.entries do
      unless unitTotal entry.postings unit.id == 0 do
        throw s!"UNBALANCED_ENTRY:{entry.id}:{unit.id}"

end AccountingCore
