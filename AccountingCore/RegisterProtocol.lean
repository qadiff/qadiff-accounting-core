import AccountingCore.LedgerProtocol
import AccountingCore.Registers

namespace AccountingCore.Protocol
open Lean

/-! The `calculateRegister` request: one register type, its unit, accounts and ordered events. -/

def maxRegisterEvents : Nat := 1000
/-- Register amounts are short enough that every sum and share fits the output representation. -/
def maxRegisterAmountLength : Nat := 64
def maxDayNumber : Nat := 3652058

/-- The object's properties are the `required` names plus any of the `optional` ones. -/
def fieldsAmong (j : Json) (required optional : List String) : Except String Unit := do
  let keys := (← j.getObj?).toList.map Prod.fst
  ensure (required.all keys.contains && keys.all fun key => required.contains key || optional.contains key)
    "FIELDS: missing or unknown object property"

private def has (j : Json) (name : String) : Bool := (j.getObjVal? name).toOption.isSome

private def registerAmount (j : Json) : Except String Int := do
  let s ← j.getStr?
  ensure (s.length ≤ maxRegisterAmountLength) "REGISTER_AMOUNT: exceeds 64 characters"
  amount j

private def optionalField (j : Json) (name : String) (parse : Json → Except String α) : Except String (Option α) :=
  if has j name then some <$> readField j name parse else pure none

private def dayNumber (j : Json) : Except String Int :=
  return (← naturalUpTo j maxDayNumber "DAY: expected a whole JSON number from 0 to 3652058")

/-- A signed whole number, so that negative lives and periods reach the register's range rules. -/
private def count (j : Json) : Except String Int := do
  let message := "PERIODS: expected a whole JSON number from -1000000 to 1000000"
  let number ← j.getNum?.mapError fun _ => message
  if number.mantissa < 0 then
    return -((← naturalUpTo (Json.num ⟨-number.mantissa, number.exponent⟩) 1000000 message) : Int)
  return (← naturalUpTo j 1000000 message)

private def roundingMode (j : Json) : Except String RoundingMode := do
  match ← j.getStr? with
  | "floor" => pure .floor
  | "ceiling" => pure .ceiling
  | "towardZero" => pure .towardZero
  | "awayFromZero" => pure .awayFromZero
  | "halfAwayFromZero" => pure .halfAwayFromZero
  | _ => throw "ROUNDING_MODE: expected floor, ceiling, towardZero, awayFromZero, or halfAwayFromZero"

/-- An event's kind-specific fields: those it must have and those it may have. -/
private def eventFields (j : Json) (id : String) (required optional : List String) : Except String Unit := do
  let allowed := ["id", "kind"] ++ required ++ optional
  ensure (required.all (has j ·) && ((← j.getObj?).toList.all fun (key, _) => allowed.contains key))
    s!"EVENT_FIELDS:{id}"

/-- The event id and its kind, chosen by name. -/
private def eventHead (j : Json) (all : List κ) (name : κ → String) : Except String (String × κ) := do
  let id ← readField j "id" identifier
  let text ← readField j "kind" (·.getStr?)
  let some kind := all.find? (name · == text) | throw s!"EVENT_KIND:{id}"
  return (id, kind)

private def documentEvent (j : Json) : Except String DocumentEvent := do
  let (id, kind) ← eventHead j DocumentKind.all DocumentKind.name
  match kind with
  | .opening => eventFields j id ["party", "document", "amount"] ["dueDay"]
  | .invoice => eventFields j id ["party", "document", "amount", "offset"] ["dueDay"]
  | .payment | .credit => eventFields j id ["party", "document", "amount", "offset"] []
  return { id, kind, party := ← readField j "party" identifier, document := ← readField j "document" identifier,
           amount := ← readField j "amount" registerAmount, dueDay := ← optionalField j "dueDay" dayNumber,
           offset := (← optionalField j "offset" identifier).getD "" }

private def stockEvent (j : Json) : Except String StockEvent := do
  let (id, kind) ← eventHead j StockKind.all StockKind.name
  match kind with
  | .opening => eventFields j id ["item", "quantity", "amount"] []
  | .receipt => eventFields j id ["item", "quantity", "amount", "offset"] []
  | .issue => eventFields j id ["item", "quantity", "offset"] []
  return { id, kind, item := ← readField j "item" identifier, quantity := ← readField j "quantity" registerAmount,
           amount := (← optionalField j "amount" registerAmount).getD 0,
           offset := (← optionalField j "offset" identifier).getD "" }

private def assetEvent (j : Json) : Except String AssetEvent := do
  let (id, kind) ← eventHead j AssetKind.all AssetKind.name
  match kind with
  | .opening => eventFields j id ["item", "amount", "residual", "life", "accumulated", "periods"] []
  | .acquire => eventFields j id ["item", "amount", "residual", "life", "offset"] []
  | .depreciate => eventFields j id ["item", "periods", "offset"] []
  | .dispose => eventFields j id ["item", "proceeds", "offset"] ["amount"]
  let field (name : String) (parse : Json → Except String Int) : Except String Int :=
    return (← optionalField j name parse).getD 0
  return { id, kind, item := ← readField j "item" identifier, amount := ← optionalField j "amount" registerAmount,
           residual := ← field "residual" registerAmount, life := ← field "life" count,
           accumulated := ← field "accumulated" registerAmount, periods := ← field "periods" count,
           proceeds := ← field "proceeds" registerAmount, offset := (← optionalField j "offset" identifier).getD "" }

private inductive RegisterKind where
  | documents (accounts : DocumentAccounts) (asOfDay : Option Int) (events : List DocumentEvent)
  | stock (mode : RoundingMode) (method : CostMethod) (control openingOffset : String) (events : List StockEvent)
  | assets (mode : RoundingMode) (accounts : AssetAccounts) (events : List AssetEvent)

private structure RegisterRequest where
  unit : UnitDef
  kind : RegisterKind
  external : List (String × Int)

/-- Control accounts, every account the request names, and each event's offset. -/
private def RegisterKind.accounts : RegisterKind → List String × List String × List (String × String)
  | .documents a _ es => ([a.control], [a.control, a.openingOffset], es.filterMap fun e =>
      if e.kind == .opening then none else some (e.id, e.offset))
  | .stock _ _ control opening es => ([control], [control, opening], es.filterMap fun e =>
      if e.kind == .opening then none else some (e.id, e.offset))
  | .assets _ a es => ([a.cost, a.accumulated], [a.cost, a.accumulated, a.gain, a.loss, a.openingOffset],
      es.filterMap fun e => if e.kind == .opening then none else some (e.id, e.offset))

private def parseRegister (j : Json) : Except String RegisterRequest := do
  let type ← readField j "type" (·.getStr?)
  let common := ["type", "unit", "accounts", "events"]
  let unit ← readField j "unit" parseUnit
  let accounts ← j.getObjVal? "accounts"
  let account (name : String) := readField accounts name identifier
  let kind : RegisterKind ← match type with
    | "receivables" | "payables" => do
      fieldsAmong j common ["asOfDay", "external"]
      fields accounts ["control", "openingOffset"]
      pure (.documents ⟨← account "control", ← account "openingOffset", if type == "receivables" then 1 else -1⟩
        (← optionalField j "asOfDay" dayNumber) (← readList j "events" maxRegisterEvents documentEvent))
    | "inventory" => do
      fieldsAmong j (common ++ ["method", "rounding"]) ["external"]
      fields accounts ["control", "openingOffset"]
      let method ← match ← readField j "method" (·.getStr?) with
        | "fifo" => pure CostMethod.fifo
        | "movingAverage" => pure .movingAverage
        | _ => throw "COST_METHOD: expected fifo or movingAverage"
      pure (.stock (← readField j "rounding" roundingMode) method (← account "control") (← account "openingOffset")
        (← readList j "events" maxRegisterEvents stockEvent))
    | "assets" => do
      fieldsAmong j (common ++ ["rounding"]) ["external"]
      fields accounts ["cost", "accumulated", "gain", "loss", "openingOffset"]
      pure (.assets (← readField j "rounding" roundingMode)
        ⟨← account "cost", ← account "accumulated", ← account "gain", ← account "loss", ← account "openingOffset"⟩
        (← readList j "events" maxRegisterEvents assetEvent))
    | _ => throw "REGISTER_TYPE: expected receivables, payables, inventory, or assets"
  let external ← if has j "external" then readList j "external" 10 fun item => do
      fields item ["account", "amount"]
      return (← readField item "account" identifier, ← readField item "amount" registerAmount)
    else pure []
  let (controls, named, offsets) := kind.accounts
  ensure (named.eraseDups.length == named.length) "REGISTER_ACCOUNTS: accounts must be distinct"
  if let some (id, _) := offsets.find? fun (_, offset) => named.contains offset then throw s!"OFFSET_ACCOUNT:{id}"
  let externalAccounts := external.map (·.1)
  ensure (externalAccounts.eraseDups.length == externalAccounts.length && externalAccounts.all controls.contains)
    "EXTERNAL_ACCOUNT: external balances name distinct control accounts"
  return { unit, kind, external }

/-! ## Results -/

private def optional (name : String) (value : Option Json) : List (String × Json) :=
  match value with
  | some json => [(name, json)]
  | none => []

private def documentJson (asOfDay : Option Int) (d : Document) : Json := Json.mkObj (
  [("document", toJson d.document)] ++ optional "dueDay" (d.dueDay.map toJson) ++
  [("original", amountJson d.original), ("balance", amountJson d.balance)] ++
  optional "overdueDays" ((d.overdueDays asOfDay).map toJson))

private def layerJson (receipt : Option String) (quantity amount : Int) : Json := Json.mkObj (
  optional "receipt" (receipt.map toJson) ++ [("quantity", amountJson quantity), ("amount", amountJson amount)])

private def assetMovementJson (m : AssetMovement) : Json := Json.mkObj (
  [("id", toJson m.id), ("kind", toJson m.kind.name), ("item", toJson m.item), ("gross", amountJson m.gross),
   ("accumulated", amountJson m.accumulated), ("bookValue", amountJson m.bookValue), ("elapsed", toJson m.elapsed)] ++
  [("depreciation", m.depreciation), ("disposedCost", m.disposedCost), ("disposedAccumulated", m.disposedAccumulated),
   ("proceeds", m.proceeds), ("gainOrLoss", m.gainOrLoss)].flatMap fun (name, value) =>
    optional name (value.map amountJson))

/-- Movements, balances, the proposed ledger and each control account's detail balance. -/
private def runRegister (unit : String) : RegisterKind → Except String (Json × Json × ProposedLedger × List (String × Int))
  | .documents accounts asOfDay events => do
    let (movements, documents, ledger) ← runDocuments accounts unit events
    let movementsJson := movements.map fun m => Json.mkObj [("id", toJson m.id), ("kind", toJson m.kind.name),
      ("party", toJson m.party), ("document", toJson m.document), ("amount", amountJson m.amount),
      ("balance", amountJson m.balance)]
    let balancesJson := (partyBalances documents).map fun (party, balance, own) => Json.mkObj [("party", toJson party),
      ("balance", amountJson balance), ("documents", toJson (own.map (documentJson asOfDay)))]
    pure (toJson movementsJson, toJson balancesJson, ledger,
      [(accounts.control, accounts.sign * (documents.map (·.balance)).sum)])
  | .stock mode method control openingOffset events => do
    let (movements, items, ledger) ← runStock mode method control openingOffset unit events
    let movementsJson := movements.map fun m => Json.mkObj ([("id", toJson m.id), ("kind", toJson m.kind.name),
      ("item", toJson m.item), ("quantity", amountJson m.quantity), ("amount", amountJson m.amount),
      ("balanceQuantity", amountJson m.balanceQuantity), ("balanceAmount", amountJson m.balanceAmount)] ++
      optional "allocations" (m.allocations.map fun lots => toJson (lots.map fun lot => layerJson lot.receipt lot.quantity lot.amount)))
    let balancesJson := items.map fun (item, layers) => Json.mkObj [("item", toJson item),
      ("quantity", amountJson (layersQuantity layers)), ("amount", amountJson (layersAmount layers)),
      ("layers", toJson (layers.map fun (l : CostLayer) => layerJson l.receipt l.pool.remainingWeight l.pool.remainingAmount))]
    pure (toJson movementsJson, toJson balancesJson, ledger, [(control, (items.map (layersAmount ·.2)).sum)])
  | .assets mode accounts events => do
    let (movements, assets, ledger) ← runAssets mode accounts unit events
    let balancesJson := assets.map fun a => Json.mkObj [("item", toJson a.item), ("gross", amountJson a.gross),
      ("accumulated", amountJson a.accumulated), ("bookValue", amountJson a.bookValue),
      ("residual", amountJson a.residual), ("life", toJson a.life), ("elapsed", toJson a.elapsed),
      ("disposed", toJson (a.gross == 0))]
    pure (toJson (movements.map assetMovementJson), toJson balancesJson, ledger,
      [(accounts.cost, (assets.map (·.gross)).sum), (accounts.accumulated, -(assets.map (·.accumulated)).sum)])

def handleRegister (j : Json) : Except String Json := do
  fields j ["protocolVersion", "operation", "register"]
  let request ← readField j "register" parseRegister
  let (movements, balances, proposed, controls) ← runRegister request.unit.id request.kind
  let input := proposed.input request.unit
  let rows ← checkedRows input
  let ledgerBalance (account : String) : Int :=
    match rows.find? (·.key == ⟨account, request.unit.id⟩) with
    | some row => row.closing
    | none => 0
  let reconciliation := controls.map fun (account, detail) =>
    let ledger := ledgerBalance account
    let external := request.external.lookup account
    Json.mkObj ([("account", toJson account), ("detail", amountJson detail), ("ledger", amountJson ledger),
      ("ledgerDifference", amountJson (ledger - detail)), ("ledgerMatches", toJson (ledger == detail))] ++
      optional "external" (external.map amountJson) ++
      optional "externalDifference" (external.map fun value => amountJson (value - detail)) ++
      optional "externalMatches" (external.map fun value => toJson (value == detail)))
  return Json.mkObj [("movements", movements), ("balances", balances),
    ("opening", toJson (input.opening.map postingJson)), ("entries", toJson (input.entries.map entryJson)),
    ("ledger", resultJson (resultFromRows rows)), ("reconciliation", toJson reconciliation)]

end AccountingCore.Protocol
