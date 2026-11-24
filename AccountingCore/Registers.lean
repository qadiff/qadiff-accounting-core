import AccountingCore.Allocation
import AccountingCore.Model

/-! # Subsidiary registers
Core values open documents, inventory cost layers and fixed assets from ordered source events and
proposes their ledger entries in caller-supplied accounts. The caller orders the events and chooses
the accounts and the rounding mode. Errors name the rule and the event id. -/
namespace AccountingCore

/-- Opening balances accumulated per account, in order of first appearance, and one entry per event. -/
structure ProposedLedger where
  opening : List (String × Int) := []
  entries : List Entry := []
  deriving Repr

private def accumulate (balances : List (String × Int)) (account : String) (amount : Int) : List (String × Int) :=
  if balances.any (·.1 == account) then
    balances.map fun entry => if entry.1 == account then (entry.1, entry.2 + amount) else entry
  else balances ++ [(account, amount)]

namespace ProposedLedger

/-- Open `account` with `amount`, offset by the opening offset account. -/
def addOpening (ledger : ProposedLedger) (offset account : String) (amount : Int) : ProposedLedger :=
  { ledger with opening := accumulate (accumulate ledger.opening account amount) offset (-amount) }

/-- Post an event's nonzero amounts; an event without any posts nothing. -/
def post (ledger : ProposedLedger) (unit id : String) (amounts : List (String × Int)) : ProposedLedger :=
  match amounts.filterMap fun (account, amount) => if amount = 0 then none else some ⟨⟨account, unit⟩, amount⟩ with
  | [] => ledger
  | postings => { ledger with entries := ledger.entries ++ [⟨id, postings⟩] }

def input (ledger : ProposedLedger) (unit : UnitDef) : Input :=
  { units := [unit], opening := ledger.opening.map fun (account, amount) => ⟨⟨account, unit.id⟩, amount⟩,
    entries := ledger.entries }

end ProposedLedger

private def require (condition : Bool) (code id : String) : Except String Unit :=
  if condition then pure () else throw s!"{code}:{id}"

/-! ## Open documents -/

inductive DocumentKind | opening | invoice | payment | credit
  deriving Repr, BEq, DecidableEq

def DocumentKind.all : List DocumentKind := [.opening, .invoice, .payment, .credit]
def DocumentKind.name : DocumentKind → String
  | .opening => "opening" | .invoice => "invoice" | .payment => "payment" | .credit => "credit"

structure DocumentEvent where
  id : String
  kind : DocumentKind
  party : String
  document : String
  amount : Int
  dueDay : Option Int := none
  offset : String := ""
  deriving Repr

structure Document where
  party : String
  document : String
  original : Int
  balance : Int
  dueDay : Option Int
  deriving Repr

structure DocumentMovement where
  id : String
  kind : DocumentKind
  party : String
  document : String
  amount : Int
  balance : Int
  deriving Repr

/-- `sign` is `1` for receivables, whose control account has a debit balance, and `-1` for payables. -/
structure DocumentAccounts where
  control : String
  openingOffset : String
  sign : Int

/-- Days past due on the reporting day for an unpaid document with a due day. -/
def Document.overdueDays (document : Document) (asOfDay : Option Int) : Option Int :=
  match asOfDay, document.dueDay with
  | some day, some due => if 0 < document.balance then some (max 0 (day - due)) else none
  | _, _ => none

/-- Documents grouped by party in order of first appearance, with each party's open total. -/
def partyBalances (documents : List Document) : List (String × Int × List Document) :=
  ((documents.map (·.party)).eraseDups).map fun party =>
    let own := documents.filter (·.party == party)
    (party, (own.map (·.balance)).sum, own)

def runDocuments (accounts : DocumentAccounts) (unit : String) (events : List DocumentEvent) :
    Except String (List DocumentMovement × List Document × ProposedLedger) := do
  let mut documents : List Document := []
  let mut movements : Array DocumentMovement := #[]
  let mut ledger : ProposedLedger := {}
  for event in events do
    require (0 < event.amount) "AMOUNT_NOT_POSITIVE" event.id
    let same (document : Document) := document.party == event.party && document.document == event.document
    let signed := accounts.sign * event.amount
    match event.kind with
    | .opening | .invoice =>
      require (!documents.any same) "DUPLICATE_DOCUMENT" event.id
      documents := documents ++ [⟨event.party, event.document, event.amount, event.amount, event.dueDay⟩]
      ledger := if event.kind == .opening then ledger.addOpening accounts.openingOffset accounts.control signed
        else ledger.post unit event.id [(accounts.control, signed), (event.offset, -signed)]
    | .payment | .credit =>
      let some document := documents.find? same | throw s!"UNKNOWN_DOCUMENT:{event.id}"
      require (event.amount ≤ document.balance) "SETTLEMENT_EXCEEDS_BALANCE" event.id
      documents := documents.map fun d => if same d then { d with balance := d.balance - event.amount } else d
      ledger := ledger.post unit event.id [(accounts.control, -signed), (event.offset, signed)]
    let balance := ((documents.find? same).map (·.balance)).getD 0
    movements := movements.push ⟨event.id, event.kind, event.party, event.document, event.amount, balance⟩
  return (movements.toList, documents, ledger)

/-! ## Inventory cost layers -/

inductive StockKind | opening | receipt | issue
  deriving Repr, BEq, DecidableEq

def StockKind.all : List StockKind := [.opening, .receipt, .issue]
def StockKind.name : StockKind → String
  | .opening => "opening" | .receipt => "receipt" | .issue => "issue"

inductive CostMethod | fifo | movingAverage
  deriving Repr, BEq, DecidableEq

structure StockEvent where
  id : String
  kind : StockKind
  item : String
  quantity : Int
  amount : Int := 0
  offset : String := ""
  deriving Repr

/-- A FIFO lot identified by its receipt event, or the single moving-average pool. -/
structure CostLayer where
  receipt : Option String
  pool : Pool
  deriving Repr

structure LotAllocation where
  receipt : Option String
  quantity : Int
  amount : Int
  deriving Repr

structure StockMovement where
  id : String
  kind : StockKind
  item : String
  quantity : Int
  amount : Int
  balanceQuantity : Int
  balanceAmount : Int
  allocations : Option (List LotAllocation)
  deriving Repr

def layersQuantity (layers : List CostLayer) : Int := (layers.map (·.pool.remainingWeight)).sum
def layersAmount (layers : List CostLayer) : Int := (layers.map (·.pool.remainingAmount)).sum

/-- FIFO appends a lot. Moving average merges the remaining pool with the receipt. -/
def receiveStock (method : CostMethod) (layers : List CostLayer) (id : String) (quantity amount : Int) :
    List CostLayer :=
  match method with
  | .movingAverage => [⟨none, { weight := layersQuantity layers + quantity, amount := layersAmount layers + amount }⟩]
  | .fifo => layers ++ [⟨some id, { weight := quantity, amount }⟩]

/-- Issue `quantity` from the oldest layers. Each lot releases its cumulative rounded share, and an
exhausted lot leaves the list. -/
def issueStock (mode : RoundingMode) : List CostLayer → Int → List LotAllocation × List CostLayer
  | [], _ => ([], [])
  | layer :: rest, quantity =>
    if quantity ≤ 0 then ([], layer :: rest) else
    let used := min quantity layer.pool.remainingWeight
    let step := layer.pool.consume mode used
    let later := issueStock mode rest (quantity - used)
    (⟨layer.receipt, used, step.1⟩ :: later.1,
      if step.2.remainingWeight = 0 then later.2 else { layer with pool := step.2 } :: later.2)

private def setLayers (items : List (String × List CostLayer)) (item : String) (layers : List CostLayer) :
    List (String × List CostLayer) :=
  if items.any (·.1 == item) then items.map fun entry => if entry.1 == item then (item, layers) else entry
  else items ++ [(item, layers)]

def runStock (mode : RoundingMode) (method : CostMethod) (control openingOffset unit : String)
    (events : List StockEvent) :
    Except String (List StockMovement × List (String × List CostLayer) × ProposedLedger) := do
  let mut items : List (String × List CostLayer) := []
  let mut movements : Array StockMovement := #[]
  let mut ledger : ProposedLedger := {}
  for event in events do
    require (0 < event.quantity) "QUANTITY_NOT_POSITIVE" event.id
    let layers := ((items.find? (·.1 == event.item)).map (·.2)).getD []
    let (amount, layers, allocations) ← match event.kind with
      | .issue => do
        require (event.quantity ≤ layersQuantity layers) "ISSUE_EXCEEDS_STOCK" event.id
        let (allocations, layers) := issueStock mode layers event.quantity
        pure ((allocations.map (·.amount)).sum, layers, some allocations)
      | _ => do
        require (0 ≤ event.amount) "AMOUNT_NEGATIVE" event.id
        pure (event.amount, receiveStock method layers event.id event.quantity event.amount, none)
    items := setLayers items event.item layers
    ledger := match event.kind with
      | .opening => ledger.addOpening openingOffset control amount
      | .receipt => ledger.post unit event.id [(control, amount), (event.offset, -amount)]
      | .issue => ledger.post unit event.id [(event.offset, amount), (control, -amount)]
    movements := movements.push
      ⟨event.id, event.kind, event.item, event.quantity, amount, layersQuantity layers, layersAmount layers, allocations⟩
  return (movements.toList, items, ledger)

/-! ## Fixed assets -/

inductive AssetKind | opening | acquire | depreciate | dispose
  deriving Repr, BEq, DecidableEq

def AssetKind.all : List AssetKind := [.opening, .acquire, .depreciate, .dispose]
def AssetKind.name : AssetKind → String
  | .opening => "opening" | .acquire => "acquire" | .depreciate => "depreciate" | .dispose => "dispose"

/-- `amount` is the gross cost for openings and acquisitions and the disposed cost for disposals,
where none disposes of the whole remaining cost. `periods` is the elapsed life of an opening asset or
the periods to depreciate. -/
structure AssetEvent where
  id : String
  kind : AssetKind
  item : String
  amount : Option Int := none
  residual : Int := 0
  life : Int := 0
  accumulated : Int := 0
  periods : Int := 0
  proceeds : Int := 0
  offset : String := ""
  deriving Repr

/-- `basis` releases the remaining depreciable amount over the remaining life since the last reset. -/
structure FixedAsset where
  item : String
  gross : Int
  residual : Int
  accumulated : Int
  life : Int
  elapsed : Int
  basis : Pool
  deriving Repr

def FixedAsset.bookValue (asset : FixedAsset) : Int := asset.gross - asset.accumulated

structure AssetMovement where
  id : String
  kind : AssetKind
  item : String
  gross : Int
  accumulated : Int
  bookValue : Int
  elapsed : Int
  depreciation : Option Int := none
  disposedCost : Option Int := none
  disposedAccumulated : Option Int := none
  proceeds : Option Int := none
  gainOrLoss : Option Int := none
  deriving Repr

structure AssetAccounts where
  cost : String
  accumulated : String
  gain : String
  loss : String
  openingOffset : String

/-- The residual that stays with the remaining cost and the accumulated depreciation removed with
the disposed cost. The removed amount is clamped so both parts keep book value above residual. -/
def disposalSplit (mode : RoundingMode) (gross residual accumulated cost : Int) : Int × Int :=
  let kept := share mode residual (gross - cost) gross
  let lowest := max 0 (accumulated - (gross - cost - kept))
  let highest := min accumulated (cost - (residual - kept))
  (kept, max lowest (min highest (share mode accumulated cost gross)))

private def periodRange (low : Int) (value : Int) : Bool := low ≤ value && value ≤ 1200

private def movementOf (event : AssetEvent) (asset : FixedAsset) : AssetMovement :=
  { id := event.id, kind := event.kind, item := event.item, gross := asset.gross,
    accumulated := asset.accumulated, bookValue := asset.bookValue, elapsed := asset.elapsed }

def runAssets (mode : RoundingMode) (accounts : AssetAccounts) (unit : String) (events : List AssetEvent) :
    Except String (List AssetMovement × List FixedAsset × ProposedLedger) := do
  let mut assets : List FixedAsset := []
  let mut movements : Array AssetMovement := #[]
  let mut ledger : ProposedLedger := {}
  for event in events do
    let active := assets.find? fun asset => asset.item == event.item && asset.gross != 0
    let movement ← match event.kind with
      | .opening | .acquire => do
        let opening := event.kind == .opening
        let gross := event.amount.getD 0
        let accumulated := if opening then event.accumulated else 0
        let elapsed := if opening then event.periods else 0
        require (0 < gross) "AMOUNT_NOT_POSITIVE" event.id
        require (0 ≤ event.residual) "RESIDUAL_NEGATIVE" event.id
        require (periodRange 1 event.life) "LIFE_RANGE" event.id
        require (event.residual ≤ gross) "RESIDUAL_EXCEEDS_GROSS" event.id
        require (0 ≤ accumulated) "ACCUMULATED_NEGATIVE" event.id
        require (periodRange 0 elapsed) "ELAPSED_RANGE" event.id
        require (elapsed ≤ event.life && accumulated ≤ gross - event.residual &&
          (elapsed != event.life || accumulated == gross - event.residual) && (elapsed != 0 || accumulated == 0))
          "OPENING_DEPRECIATION" event.id
        require (assets.all (·.item != event.item)) "DUPLICATE_ASSET" event.id
        let asset : FixedAsset := ⟨event.item, gross, event.residual, accumulated, event.life, elapsed,
          { weight := event.life - elapsed, amount := gross - event.residual - accumulated }⟩
        assets := assets ++ [asset]
        ledger := if opening then (ledger.addOpening accounts.openingOffset accounts.cost gross).addOpening
            accounts.openingOffset accounts.accumulated (-accumulated)
          else ledger.post unit event.id [(accounts.cost, gross), (event.offset, -gross)]
        pure (movementOf event asset)
      | .depreciate => do
        let some asset := active | throw s!"UNKNOWN_ASSET:{event.id}"
        require (periodRange 1 event.periods) "PERIODS_RANGE" event.id
        require (event.periods ≤ asset.life - asset.elapsed) "DEPRECIATION_EXCEEDS_LIFE" event.id
        let (depreciation, basis) := asset.basis.consume mode event.periods
        let updated := { asset with accumulated := asset.accumulated + depreciation,
                                    elapsed := asset.elapsed + event.periods, basis }
        assets := assets.map fun a => if a.item == event.item then updated else a
        ledger := ledger.post unit event.id [(event.offset, depreciation), (accounts.accumulated, -depreciation)]
        pure { movementOf event updated with depreciation }
      | .dispose => do
        let some asset := active | throw s!"UNKNOWN_ASSET:{event.id}"
        let cost := event.amount.getD asset.gross
        require (0 < cost) "AMOUNT_NOT_POSITIVE" event.id
        require (0 ≤ event.proceeds) "PROCEEDS_NEGATIVE" event.id
        require (cost ≤ asset.gross) "DISPOSAL_EXCEEDS_COST" event.id
        let (residual, removed) := disposalSplit mode asset.gross asset.residual asset.accumulated cost
        let gainOrLoss := event.proceeds - (cost - removed)
        let gross := asset.gross - cost
        let accumulated := asset.accumulated - removed
        let basis : Pool := { weight := asset.life - asset.elapsed, amount := gross - accumulated - residual }
        let updated := { asset with gross, residual, accumulated, basis }
        assets := assets.map fun a => if a.item == event.item then updated else a
        ledger := ledger.post unit event.id [(event.offset, event.proceeds), (accounts.accumulated, removed),
          (accounts.cost, -cost), (if 0 < gainOrLoss then accounts.gain else accounts.loss, -gainOrLoss)]
        pure { movementOf event updated with disposedCost := cost, disposedAccumulated := removed,
                                             proceeds := event.proceeds, gainOrLoss }
    movements := movements.push movement
  return (movements.toList, assets, ledger)

/-! ## Register properties -/

/-- A receipt adds exactly its amount to the item's stock value. -/
theorem receiveStock_amount (method : CostMethod) (layers : List CostLayer) (id : String) (quantity amount : Int) :
    layersAmount (receiveStock method layers id quantity amount) = layersAmount layers + amount := by
  cases method <;> simp [receiveStock, layersAmount, Pool.remainingAmount]

/-- Layers whose release tracks their consumption and whose weight is positive. -/
def LayersTrack (mode : RoundingMode) (layers : List CostLayer) : Prop :=
  ∀ layer ∈ layers, layer.pool.Tracks mode ∧ 0 < layer.pool.weight

/-- An issue neither creates nor loses value: its cost plus the stock value left equals the value before. -/
theorem issueStock_conserves (mode : RoundingMode) (layers : List CostLayer) (quantity : Int)
    (tracking : LayersTrack mode layers) :
    ((issueStock mode layers quantity).1.map (·.amount)).sum + layersAmount (issueStock mode layers quantity).2 =
      layersAmount layers := by
  induction layers generalizing quantity with
  | nil => rfl
  | cons layer rest ih =>
    have ⟨_, positive⟩ := tracking layer (List.mem_cons_self ..)
    by_cases stop : quantity ≤ 0
    · simp [issueStock, stop]
    · simp only [issueStock, stop, ite_false]
      generalize min quantity layer.pool.remainingWeight = used
      have rest_ok := ih (quantity - used) fun l hl => tracking l (List.mem_cons_of_mem _ hl)
      have conserved := Pool.consume_conserves mode layer.pool used
      split
      · rename_i empty
        have all : layer.pool.consumed + used = layer.pool.weight := by
          simp only [Pool.consume, Pool.remainingWeight] at empty; omega
        have exhausted := Pool.consume_exhausts mode layer.pool used positive all
        simp only [List.map_cons, List.sum_cons, layersAmount] at rest_ok ⊢
        omega
      · simp only [List.map_cons, List.sum_cons, layersAmount] at rest_ok ⊢
        omega

/-- Disposing `cost` of an asset whose depreciation stays within its depreciable amount leaves both
parts with book value of at least their residual value. -/
theorem disposalSplit_bounds (mode : RoundingMode) {gross residual accumulated cost : Int}
    (positive : 0 < cost) (within : cost ≤ gross) (floor : 0 ≤ residual) (cap : residual ≤ gross)
    (depreciated : 0 ≤ accumulated) (above : accumulated ≤ gross - residual) :
    let split := disposalSplit mode gross residual accumulated cost
    0 ≤ split.1 ∧ split.1 ≤ gross - cost ∧ 0 ≤ split.2 ∧ split.2 ≤ accumulated ∧
      split.1 ≤ (gross - cost) - (accumulated - split.2) ∧ residual - split.1 ≤ cost - split.2 := by
  have whole : 0 < gross := Int.lt_of_lt_of_le positive within
  have kept_nonneg : 0 ≤ share mode residual (gross - cost) gross :=
    le_share_of_le whole (by simpa using Int.mul_nonneg floor (Int.sub_nonneg.mpr within))
  have kept_le : share mode residual (gross - cost) gross ≤ gross - cost :=
    share_le_of_le whole (by
      rw [Int.mul_comm residual]
      exact Int.mul_le_mul_of_nonneg_left cap (Int.sub_nonneg.mpr within))
  have kept_ge : residual - cost ≤ share mode residual (gross - cost) gross :=
    le_share_of_le whole (by
      have := Int.mul_le_mul_of_nonneg_left cap (Int.le_of_lt positive)
      simp only [Int.sub_mul, Int.mul_sub]
      rw [Int.mul_comm cost residual] at this
      omega)
  simp only [disposalSplit]
  omega

end AccountingCore
