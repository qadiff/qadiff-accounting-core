import AccountingCore.LedgerProtocol
import AccountingCore.RateProtocol
import AccountingCore.Registers

namespace AccountingCore.Protocol
open Lean

/-! The `calculateRegister` request: one register type, its unit, accounts and ordered events. -/

def maxRegisterEvents : Nat := 1000
/-- Register amounts are short enough that every sum and share fits the output representation. -/
def maxRegisterAmountLength : Nat := 64
def maxDayNumber : Nat := 3652058

private def registerAmount (j : Json) : Except String Int := do
  let s ← j.getStr?
  ensure (s.length ≤ maxRegisterAmountLength) "REGISTER_AMOUNT: exceeds 64 characters"
  amount j

private def dayNumber (j : Json) : Except String Int :=
  return (← naturalUpTo j maxDayNumber "DAY: expected a whole JSON number from 0 to 3652058")

/-- A signed whole number, so that negative lives and periods reach the register's range rules. -/
private def count (j : Json) : Except String Int := do
  let message := "PERIODS: expected a whole JSON number from -1000000 to 1000000"
  let number ← j.getNum?.mapError fun _ => message
  if number.mantissa < 0 then
    return -((← naturalUpTo (Json.num ⟨-number.mantissa, number.exponent⟩) 1000000 message) : Int)
  return (← naturalUpTo j 1000000 message)

/-- An event's kind-specific fields: those it must have and those it may have. -/
private def eventFields (j : Json) (id : String) (required optional : List String) : Except String Unit := do
  let allowed := ["id", "kind"] ++ required ++ optional
  ensure (required.all (hasField j ·) && ((← j.getObj?).toList.all fun (key, _) => allowed.contains key))
    s!"EVENT_FIELDS:{id}"

/-- The event id and its kind, chosen by name. -/
private def eventHead (j : Json) (all : List κ) (name : κ → String) : Except String (String × κ) := do
  let id ← readField j "id" identifier
  let text ← (readField j "kind" (·.getStr?)).mapError (located id)
  let some kind := all.find? (name · == text) | throw s!"EVENT_KIND:{id}"
  return (id, kind)

/-- Parse an event's properties, naming the event in any error. -/
private def event (parse : Json → Except String α) (j : Json) : Except String α := do
  let id ← readField j "id" identifier
  (parse j).mapError fun error => if error.startsWith "EVENT_" || (error.splitOn ":").getD 1 "" == id then error
    else located id error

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

inductive RegisterKind where
  | documents (accounts : DocumentAccounts) (asOfDay : Option Int) (events : List DocumentEvent)
  | stock (mode : RoundingMode) (method : CostMethod) (control openingOffset : String) (events : List StockEvent)
  | assets (mode : RoundingMode) (accounts : AssetAccounts) (events : List AssetEvent)

structure RegisterRequest where
  unit : UnitDef
  kind : RegisterKind
  external : List (String × Int)

/-- Each event's id and whether it is an opening, in request order. -/
def RegisterKind.events : RegisterKind → List (String × Bool)
  | .documents _ _ es => es.map fun e => (e.id, e.kind == .opening)
  | .stock _ _ _ _ es => es.map fun e => (e.id, e.kind == .opening)
  | .assets _ _ es => es.map fun e => (e.id, e.kind == .opening)

/-- Control accounts, every account the request names, and each event's offset. -/
def RegisterKind.accounts : RegisterKind → List String × List String × List (String × String)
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
        (← optionalField j "asOfDay" dayNumber) (← readList j "events" maxRegisterEvents (event documentEvent)))
    | "inventory" => do
      fieldsAmong j (common ++ ["method", "rounding"]) ["external"]
      fields accounts ["control", "openingOffset"]
      let method ← match ← readField j "method" (·.getStr?) with
        | "fifo" => pure CostMethod.fifo
        | "movingAverage" => pure .movingAverage
        | _ => throw "COST_METHOD: expected fifo or movingAverage"
      pure (.stock (← readField j "rounding" roundingMode) method (← account "control") (← account "openingOffset")
        (← readList j "events" maxRegisterEvents (event stockEvent)))
    | "assets" => do
      fieldsAmong j (common ++ ["rounding"]) ["external"]
      fields accounts ["cost", "accumulated", "gain", "loss", "openingOffset"]
      pure (.assets (← readField j "rounding" roundingMode)
        ⟨← account "cost", ← account "accumulated", ← account "gain", ← account "loss", ← account "openingOffset"⟩
        (← readList j "events" maxRegisterEvents (event assetEvent)))
    | _ => throw "REGISTER_TYPE: expected receivables, payables, inventory, or assets"
  let external ← if hasField j "external" then readList j "external" 10 fun item => do
      fields item ["account", "amount"]
      return (← readField item "account" identifier, ← readField item "amount" registerAmount)
    else pure []
  return { unit, kind, external }

/-- The register's accounts are distinct, and no event offsets against one of them. -/
private def separateAccounts (kind : RegisterKind) : Except String Unit := do
  ensure (decide kind.accounts.2.1.Nodup) "REGISTER_ACCOUNTS: accounts must be distinct"
  match kind.accounts.2.2.find? (kind.accounts.2.1.contains ·.2) with
  | some (id, _) => throw s!"OFFSET_ACCOUNT:{id}"
  | none => pure ()

private def uniqueIds (ids : List String) : Except String Unit :=
  match ids.find? fun id => (ids.filter (· == id)).length > 1 with
  | some id => throw s!"DUPLICATE_EVENT_ID:{id}"
  | none => pure ()

/-- Openings are the balances at the start of the period, so they come before every event of another kind. -/
private def openingsFirst (events : List (String × Bool)) : Except String Unit :=
  match (events.dropWhile (·.2)).find? (·.2) with
  | some (id, _) => throw s!"OPENING_ORDER:{id}"
  | none => pure ()

/-- Rules across events and accounts: unique event ids, separate accounts, external balances only
for distinct control accounts, and openings first. -/
private def validateRegister (request : RegisterRequest) : Except String Unit := do
  uniqueIds (request.kind.events.map (·.1))
  separateAccounts request.kind
  let external := request.external.map (·.1)
  ensure (distinct external && external.all request.kind.accounts.1.contains)
    "EXTERNAL_ACCOUNT: external balances name distinct control accounts"
  openingsFirst request.kind.events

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
    let run ← runDocuments accounts unit events
    let movementsJson := run.movements.toList.map fun m => Json.mkObj [("id", toJson m.id),
      ("kind", toJson m.kind.name), ("party", toJson m.party), ("document", toJson m.document),
      ("amount", amountJson m.amount), ("balance", amountJson m.balance)]
    let balancesJson := (partyBalances run.detail).map fun (party, balance, own) => Json.mkObj [("party", toJson party),
      ("balance", amountJson balance), ("documents", toJson (own.map (documentJson asOfDay)))]
    pure (toJson movementsJson, toJson balancesJson, run.ledger,
      [(accounts.control, accounts.sign * (run.detail.map (·.balance)).sum)])
  | .stock mode method control openingOffset events => do
    let run ← runStock mode method control openingOffset unit events
    let movementsJson := run.movements.toList.map fun m => Json.mkObj ([("id", toJson m.id),
      ("kind", toJson m.kind.name), ("item", toJson m.item), ("quantity", amountJson m.quantity),
      ("amount", amountJson m.amount), ("balanceQuantity", amountJson m.balanceQuantity),
      ("balanceAmount", amountJson m.balanceAmount)] ++
      optional "allocations" (m.allocations.map fun lots => toJson (lots.map fun lot => layerJson lot.receipt lot.quantity lot.amount)))
    let balancesJson := run.detail.map fun (item, layers) => Json.mkObj [("item", toJson item),
      ("quantity", amountJson (layersQuantity layers)), ("amount", amountJson (layersAmount layers)),
      ("layers", toJson (layers.map fun (l : CostLayer) => layerJson l.receipt l.pool.remainingWeight l.pool.remainingAmount))]
    pure (toJson movementsJson, toJson balancesJson, run.ledger, [(control, (run.detail.map (layersAmount ·.2)).sum)])
  | .assets mode accounts events => do
    let run ← runAssets mode accounts unit events
    let balancesJson := run.detail.map fun a => Json.mkObj [("item", toJson a.item), ("gross", amountJson a.gross),
      ("accumulated", amountJson a.accumulated), ("bookValue", amountJson a.bookValue),
      ("residual", amountJson a.residual), ("life", toJson a.life), ("elapsed", toJson a.elapsed),
      ("disposed", toJson (a.gross == 0))]
    pure (toJson (run.movements.toList.map assetMovementJson), toJson balancesJson, run.ledger,
      [(accounts.cost, (run.detail.map (·.gross)).sum), (accounts.accumulated, -(run.detail.map (·.accumulated)).sum)])

/-- A register's result before JSON encoding: its movements and balances, the proposed ledger with its
trial balance, and each control account with its detail total and its balance in that trial balance. -/
structure RegisterOutcome where
  movements : Json
  balances : Json
  input : Input
  rows : List Row
  controls : List (String × Int × Int)

/-- Validate and run a register, then read each control account's balance from the proposed ledger. -/
def calculateRegister (request : RegisterRequest) : Except String RegisterOutcome := do
  validateRegister request
  let (movements, balances, proposed, controls) ← runRegister request.unit.id request.kind
  let input := proposed.input request.unit
  let rows ← checkedRows input
  return { movements, balances, input, rows,
           controls := controls.map fun (account, detail) => (account, detail, closingBalance rows ⟨account, request.unit.id⟩) }

def handleRegister (j : Json) : Except String Json := do
  fields j ["protocolVersion", "operation", "register"]
  let request ← readField j "register" parseRegister
  let outcome ← calculateRegister request
  let reconciliation := outcome.controls.map fun (account, detail, ledger) =>
    let external := request.external.lookup account
    Json.mkObj ([("account", toJson account), ("detail", amountJson detail), ("ledger", amountJson ledger),
      ("ledgerDifference", amountJson (ledger - detail)), ("ledgerMatches", toJson (ledger == detail))] ++
      optional "external" (external.map amountJson) ++
      optional "externalDifference" (external.map fun value => amountJson (value - detail)) ++
      optional "externalMatches" (external.map fun value => toJson (value == detail)))
  return Json.mkObj [("movements", outcome.movements), ("balances", outcome.balances),
    ("opening", toJson (outcome.input.opening.map postingJson)), ("entries", toJson (outcome.input.entries.map entryJson)),
    ("ledger", resultJson (resultFromRows outcome.rows)), ("reconciliation", toJson reconciliation)]

/-! ## A register reconciles with its proposed ledger -/

private theorem separateAccounts_ok {kind : RegisterKind} (h : separateAccounts kind = .ok ()) :
    kind.accounts.2.1.Nodup ∧ ∀ o ∈ kind.accounts.2.2, o.2 ∉ kind.accounts.2.1 := by
  obtain ⟨nodup, h⟩ := ensure_bind_ok h
  split at h
  · cases h
  · rename_i none_found
    exact ⟨of_decide_eq_true nodup, fun o ho inside => by
      simpa [inside] using List.find?_eq_none.mp none_found o ho⟩

private theorem validateRegister_separate {request : RegisterRequest} (h : validateRegister request = .ok ()) :
    separateAccounts request.kind = .ok () := by
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨⟨⟩, separate, -⟩ := bind_ok h
  exact separate

/-- An event other than an opening offsets against an account outside the register's own accounts. -/
private theorem offset_outside {α κ} [BEq κ] [LawfulBEq κ] {events : List α} {kind : α → κ} {opening : κ}
    {id offset : α → String} {named : List String}
    (outside : ∀ o ∈ events.filterMap (fun e => if kind e == opening then none else some (id e, offset e)), o.2 ∉ named) :
    ∀ e ∈ events, kind e ≠ opening → offset e ∉ named := fun e he other =>
  outside (id e, offset e) (List.mem_filterMap.mpr ⟨e, he, by simp [other]⟩)

/-- Each control account's closing balance in the trial balance of the proposed ledger equals the
register's detail total. -/
private theorem runRegister_reconciles {request : RegisterRequest}
    {result : Json × Json × ProposedLedger × List (String × Int)} {rows : List Row}
    (valid : validateRegister request = .ok ()) (run : runRegister request.unit.id request.kind = .ok result)
    (checked : checkedRows (result.2.2.1.input request.unit) = .ok rows) :
    ∀ c ∈ result.2.2.2, closingBalance rows ⟨c.1, request.unit.id⟩ = c.2 := by
  obtain ⟨-, rfl⟩ := checkedRows_ok checked
  have ⟨nodup, outside⟩ := separateAccounts_ok (validateRegister_separate valid)
  intro c hc
  rw [closingBalance_specifiedRows]
  change result.2.2.1.balance request.unit c.1 = c.2
  obtain ⟨unit, kind, external⟩ := request
  cases kind with
  | documents accounts asOfDay events =>
    simp only [RegisterKind.accounts, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true] at nodup outside
    obtain ⟨r, r_ok, h⟩ := bind_ok run
    cases h
    simp only [List.mem_singleton] at hc
    subst hc
    exact runDocuments_reconciles r_ok (Ne.symm nodup) fun e he other =>
      fun same => offset_outside outside e he other (by simp [same])
  | stock mode method control openingOffset events =>
    simp only [RegisterKind.accounts, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true] at nodup outside
    obtain ⟨r, r_ok, h⟩ := bind_ok run
    cases h
    simp only [List.mem_singleton] at hc
    subst hc
    exact (runStock_reconciles r_ok (Ne.symm nodup) fun e he other =>
      fun same => offset_outside outside e he other (by simp [same])).1
  | assets mode accounts events =>
    simp only [RegisterKind.accounts] at nodup outside
    have separate : accounts.Separate := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, List.nodup_nil, not_false_eq_true,
        and_true] at nodup
      simp only [AssetAccounts.Separate, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
        ne_eq]
      obtain ⟨⟨ca, cg, cl, co⟩, ⟨ag, al, ao⟩, -⟩ := nodup
      exact ⟨ca, ⟨fun h => cg h.symm, fun h => ag h.symm⟩, ⟨fun h => cl h.symm, fun h => al h.symm⟩,
        ⟨fun h => co h.symm, fun h => ao h.symm⟩⟩
    obtain ⟨r, r_ok, h⟩ := bind_ok run
    cases h
    have reconciled := runAssets_reconciles r_ok separate fun e he other => by
      have := offset_outside outside e he other
      simp only [List.mem_cons, not_or] at this
      exact ⟨this.1, this.2.1⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact reconciled.1
    · exact reconciled.2

/-- Every control account that `calculateRegister` reports has a ledger balance equal to its detail total,
so the `ledgerMatches` that `calculateRegister` returns is true and `ledgerDifference` is zero. -/
theorem calculateRegister_reconciles {request : RegisterRequest} {outcome : RegisterOutcome}
    (h : calculateRegister request = .ok outcome) : ∀ c ∈ outcome.controls, c.2.2 = c.2.1 := by
  obtain ⟨⟨⟩, valid, h⟩ := bind_ok h
  obtain ⟨result, run, h⟩ := bind_ok h
  obtain ⟨rows, checked, h⟩ := bind_ok h
  cases h
  intro c hc
  obtain ⟨control, member, rfl⟩ := List.mem_map.mp hc
  exact runRegister_reconciles valid run checked control member

end AccountingCore.Protocol
