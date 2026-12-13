import AccountingCore.Allocation
import AccountingCore.Proofs

/-! # Subsidiary registers
Core values open documents, inventory cost layers and fixed assets from ordered source events and
proposes their ledger entries in caller-supplied accounts. The caller orders the events and chooses
the accounts and the rounding mode. Errors name the rule and the event id. -/
namespace AccountingCore

/-- Replace the first element that `p` selects by `f` of it. -/
def replaceFirst {α} (p : α → Bool) (f : α → α) : List α → List α
  | [] => []
  | a :: as => if p a then f a :: as else a :: replaceFirst p f as

/-- Opening balances accumulated per account, in order of first appearance, and one entry per
nonopening event with nonzero postings. -/
structure ProposedLedger where
  opening : List (String × Int) := []
  entries : List Entry := []
  deriving Repr

private def accumulate (balances : List (String × Int)) (account : String) (amount : Int) : List (String × Int) :=
  if balances.any (·.1 == account) then replaceFirst (·.1 == account) (fun entry => (entry.1, entry.2 + amount)) balances
  else balances ++ [(account, amount)]

namespace ProposedLedger

/-- Open `account` with `amount`, offset by the opening offset account. -/
def addOpening (ledger : ProposedLedger) (offset account : String) (amount : Int) : ProposedLedger :=
  { ledger with opening := accumulate (accumulate ledger.opening account amount) offset (-amount) }

/-- An event's nonzero amounts as postings in `unit`. -/
def postingsOf (unit : String) (amounts : List (String × Int)) : List Posting :=
  amounts.filterMap fun (account, amount) => if amount = 0 then none else some ⟨⟨account, unit⟩, amount⟩

/-- Post an event's nonzero amounts; an event without any posts nothing. -/
def post (ledger : ProposedLedger) (unit id : String) (amounts : List (String × Int)) : ProposedLedger :=
  let postings := postingsOf unit amounts
  if postings.isEmpty then ledger else { ledger with entries := ledger.entries ++ [⟨id, postings⟩] }

def input (ledger : ProposedLedger) (unit : UnitDef) : Input :=
  { units := [unit], opening := ledger.opening.map fun (account, amount) => ⟨⟨account, unit.id⟩, amount⟩,
    entries := ledger.entries }

/-- The closing balance of `account` in the ledger's trial balance for `unit`. -/
def balance (ledger : ProposedLedger) (unit : UnitDef) (account : String) : Int :=
  (rowFor (ledger.input unit) ⟨account, unit.id⟩).closing

end ProposedLedger

/-- A register after some events: its detail records, each event's movement and the proposed ledger. -/
structure RegisterRun (α β : Type) where
  detail : List α := []
  movements : Array β := #[]
  ledger : ProposedLedger := {}

private def require (condition : Bool) (code id : String) : Except String Unit :=
  if condition then pure () else throw s!"{code}:{id}"

/-! ## Open documents -/

inductive DocumentKind | opening | invoice | payment | credit
  deriving Repr, BEq, ReflBEq, LawfulBEq, DecidableEq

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

/-- Apply one document event. Documents are identified by party and document number. -/
private def documentStep (accounts : DocumentAccounts) (unit : String) (run : RegisterRun Document DocumentMovement)
    (event : DocumentEvent) : Except String (RegisterRun Document DocumentMovement) := do
  require (0 < event.amount) "AMOUNT_NOT_POSITIVE" event.id
  let same (document : Document) := document.party == event.party && document.document == event.document
  let signed := accounts.sign * event.amount
  let next (documents : List Document) (ledger : ProposedLedger) : RegisterRun Document DocumentMovement :=
    let balance := ((documents.find? same).map (·.balance)).getD 0
    { detail := documents, ledger,
      movements := run.movements.push ⟨event.id, event.kind, event.party, event.document, event.amount, balance⟩ }
  match event.kind with
  | .opening | .invoice =>
    require (!run.detail.any same) "DUPLICATE_DOCUMENT" event.id
    pure (next (run.detail ++ [⟨event.party, event.document, event.amount, event.amount, event.dueDay⟩])
      (if event.kind == .opening then run.ledger.addOpening accounts.openingOffset accounts.control signed
        else run.ledger.post unit event.id [(accounts.control, signed), (event.offset, -signed)]))
  | .payment | .credit =>
    let some document := run.detail.find? same | throw s!"UNKNOWN_DOCUMENT:{event.id}"
    require (event.amount ≤ document.balance) "SETTLEMENT_EXCEEDS_BALANCE" event.id
    pure (next (replaceFirst same (fun d => { d with balance := d.balance - event.amount }) run.detail)
      (run.ledger.post unit event.id [(accounts.control, -signed), (event.offset, signed)]))

def runDocuments (accounts : DocumentAccounts) (unit : String) (events : List DocumentEvent) :
    Except String (RegisterRun Document DocumentMovement) :=
  events.foldlM (documentStep accounts unit) {}

/-! ## Inventory cost layers -/

inductive StockKind | opening | receipt | issue
  deriving Repr, BEq, ReflBEq, LawfulBEq, DecidableEq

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

/-- Set an item's layers, adding the item after the others if it is new. -/
private def setLayers (items : List (String × List CostLayer)) (item : String) (layers : List CostLayer) :
    List (String × List CostLayer) :=
  if items.any (·.1 == item) then replaceFirst (·.1 == item) (fun _ => (item, layers)) items
  else items ++ [(item, layers)]

/-- An event's amount, its item's new layers and, for an issue, the lots it draws from. -/
private def stockChange (mode : RoundingMode) (method : CostMethod) (layers : List CostLayer) (event : StockEvent) :
    Except String (Int × List CostLayer × Option (List LotAllocation)) :=
  match event.kind with
  | .issue => do
    require (event.quantity ≤ layersQuantity layers) "ISSUE_EXCEEDS_STOCK" event.id
    let (allocations, layers) := issueStock mode layers event.quantity
    pure ((allocations.map (·.amount)).sum, layers, some allocations)
  | _ => do
    require (0 ≤ event.amount) "AMOUNT_NEGATIVE" event.id
    pure (event.amount, receiveStock method layers event.id event.quantity event.amount, none)

/-- Post a stock event's amount against the control account. -/
private def stockLedger (ledger : ProposedLedger) (control openingOffset unit : String) (event : StockEvent)
    (amount : Int) : ProposedLedger :=
  match event.kind with
  | .opening => ledger.addOpening openingOffset control amount
  | .receipt => ledger.post unit event.id [(control, amount), (event.offset, -amount)]
  | .issue => ledger.post unit event.id [(event.offset, amount), (control, -amount)]

/-- Apply one stock event to its item's layers. -/
private def stockStep (mode : RoundingMode) (method : CostMethod) (control openingOffset unit : String)
    (run : RegisterRun (String × List CostLayer) StockMovement) (event : StockEvent) :
    Except String (RegisterRun (String × List CostLayer) StockMovement) := do
  require (0 < event.quantity) "QUANTITY_NOT_POSITIVE" event.id
  let (amount, layers, allocations) ←
    stockChange mode method (((run.detail.find? (·.1 == event.item)).map (·.2)).getD []) event
  pure { detail := setLayers run.detail event.item layers,
         ledger := stockLedger run.ledger control openingOffset unit event amount,
         movements := run.movements.push ⟨event.id, event.kind, event.item, event.quantity, amount,
           layersQuantity layers, layersAmount layers, allocations⟩ }

def runStock (mode : RoundingMode) (method : CostMethod) (control openingOffset unit : String)
    (events : List StockEvent) : Except String (RegisterRun (String × List CostLayer) StockMovement) :=
  events.foldlM (stockStep mode method control openingOffset unit) {}

/-! ## Fixed assets -/

inductive AssetKind | opening | acquire | depreciate | dispose
  deriving Repr, BEq, ReflBEq, LawfulBEq, DecidableEq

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

/-- Apply one asset event. Assets are identified by item; a disposed asset keeps its item. -/
private def assetStep (mode : RoundingMode) (accounts : AssetAccounts) (unit : String)
    (run : RegisterRun FixedAsset AssetMovement) (event : AssetEvent) :
    Except String (RegisterRun FixedAsset AssetMovement) := do
  let active (asset : FixedAsset) := asset.item == event.item && asset.gross != 0
  let next (assets : List FixedAsset) (ledger : ProposedLedger) (movement : AssetMovement) :
      RegisterRun FixedAsset AssetMovement :=
    { detail := assets, ledger, movements := run.movements.push movement }
  match event.kind with
  | .opening | .acquire =>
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
    require (run.detail.all (·.item != event.item)) "DUPLICATE_ASSET" event.id
    let asset : FixedAsset := ⟨event.item, gross, event.residual, accumulated, event.life, elapsed,
      { weight := event.life - elapsed, amount := gross - event.residual - accumulated }⟩
    pure (next (run.detail ++ [asset])
      (if opening then (run.ledger.addOpening accounts.openingOffset accounts.cost gross).addOpening
          accounts.openingOffset accounts.accumulated (-accumulated)
        else run.ledger.post unit event.id [(accounts.cost, gross), (event.offset, -gross)])
      (movementOf event asset))
  | .depreciate =>
    let some asset := run.detail.find? active | throw s!"UNKNOWN_ASSET:{event.id}"
    require (periodRange 1 event.periods) "PERIODS_RANGE" event.id
    require (event.periods ≤ asset.life - asset.elapsed) "DEPRECIATION_EXCEEDS_LIFE" event.id
    let (depreciation, basis) := asset.basis.consume mode event.periods
    let updated := { asset with accumulated := asset.accumulated + depreciation,
                                elapsed := asset.elapsed + event.periods, basis }
    pure (next (replaceFirst active (fun _ => updated) run.detail)
      (run.ledger.post unit event.id [(event.offset, depreciation), (accounts.accumulated, -depreciation)])
      { movementOf event updated with depreciation })
  | .dispose =>
    let some asset := run.detail.find? active | throw s!"UNKNOWN_ASSET:{event.id}"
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
    pure (next (replaceFirst active (fun _ => updated) run.detail)
      (run.ledger.post unit event.id [(event.offset, event.proceeds), (accounts.accumulated, removed),
        (accounts.cost, -cost), (if 0 < gainOrLoss then accounts.gain else accounts.loss, -gainOrLoss)])
      { movementOf event updated with disposedCost := cost, disposedAccumulated := removed,
                                         proceeds := event.proceeds, gainOrLoss })

def runAssets (mode : RoundingMode) (accounts : AssetAccounts) (unit : String) (events : List AssetEvent) :
    Except String (RegisterRun FixedAsset AssetMovement) :=
  events.foldlM (assetStep mode accounts unit) {}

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


/-! ## Registers reconcile with their proposed ledgers -/

/-- The signed total of the amounts for `account`. -/
private def amountFor (amounts : List (String × Int)) (account : String) : Int :=
  (amounts.map fun entry => if entry.1 = account then entry.2 else 0).sum

/-- Replacing the first selected element changes a sum by that element's change. -/
private theorem replaceFirst_sum {α} {p : α → Bool} {f : α → α} (g : α → Int) {a : α} :
    ∀ {l : List α}, l.find? p = some a → ((replaceFirst p f l).map g).sum = (l.map g).sum - g a + g (f a)
  | [], h => by cases h
  | b :: bs, h => by
    by_cases hb : p b
    · simp only [List.find?_cons, hb, Option.some.injEq] at h
      subst h
      simp only [replaceFirst, hb, ite_true, List.map_cons, List.sum_cons]
      omega
    · simp only [List.find?_cons, hb] at h
      simp only [replaceFirst, hb, Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons, replaceFirst_sum g h]
      omega

private theorem mem_replaceFirst {α} {p : α → Bool} {f : α → α} {x : α} :
    ∀ {l : List α}, x ∈ replaceFirst p f l → x ∈ l ∨ ∃ a ∈ l, x = f a
  | [], h => by cases h
  | b :: bs, h => by
    by_cases hb : p b
    · simp only [replaceFirst, hb, ite_true, List.mem_cons] at h
      rcases h with rfl | h
      · exact .inr ⟨b, List.mem_cons_self .., rfl⟩
      · exact .inl (List.mem_cons_of_mem _ h)
    · simp only [replaceFirst, hb, Bool.false_eq_true, ite_false, List.mem_cons] at h
      rcases h with rfl | h
      · exact .inl (List.mem_cons_self ..)
      · rcases mem_replaceFirst h with h | ⟨a, ha, rfl⟩
        · exact .inl (List.mem_cons_of_mem _ h)
        · exact .inr ⟨a, List.mem_cons_of_mem _ ha, rfl⟩

private theorem find?_of_any {α} {p : α → Bool} {l : List α} (h : l.any p = true) : ∃ a, l.find? p = some a :=
  Option.isSome_iff_exists.mp (List.find?_isSome.mpr (List.any_eq_true.mp h))

private theorem amountFor_accumulate (l : List (String × Int)) (a b : String) (x : Int) :
    amountFor (accumulate l a x) b = amountFor l b + if a = b then x else 0 := by
  unfold accumulate
  split
  · rename_i present
    obtain ⟨e, he⟩ := find?_of_any present
    have key : e.1 = a := by simpa using List.find?_some he
    unfold amountFor
    rw [replaceFirst_sum _ he, ← key]
    by_cases hb : e.1 = b <;> simp [hb] <;> omega
  · simp [amountFor]

private theorem net_postingsOf (u b : String) (amounts : List (String × Int)) :
    net (ProposedLedger.postingsOf u amounts) ⟨b, u⟩ = amountFor amounts b := by
  induction amounts with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a, x⟩ := e
    by_cases zero : x = 0
    · simp only [ProposedLedger.postingsOf, List.filterMap_cons, zero, ite_true] at ih ⊢
      simp [ih, amountFor]
    · simp only [ProposedLedger.postingsOf, List.filterMap_cons, zero, ite_false, net] at ih ⊢
      rw [ih]
      by_cases hab : a = b <;> simp [amountFor, hab]

/-- A proposed ledger's balance is its opening amount plus its journal movement. -/
private theorem balance_eq (ledger : ProposedLedger) (unit : UnitDef) (b : String) :
    ledger.balance unit b = amountFor ledger.opening b + net (ledger.entries.flatMap (·.postings)) ⟨b, unit.id⟩ := by
  rw [ProposedLedger.balance, row_closing_eq_opening_add_net]
  congr 1
  simp only [ProposedLedger.input, amountFor]
  generalize ledger.opening = l
  induction l with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a, x⟩ := e
    simp only [List.map_cons, net, List.sum_cons, ih]
    by_cases hab : a = b <;> simp [hab]

private theorem balance_empty (unit : UnitDef) (b : String) : ({} : ProposedLedger).balance unit b = 0 := by
  rw [balance_eq]; rfl

private theorem balance_addOpening (ledger : ProposedLedger) (unit : UnitDef) (offset account b : String) (x : Int) :
    (ledger.addOpening offset account x).balance unit b =
      ledger.balance unit b + (if account = b then x else 0) + (if offset = b then -x else 0) := by
  simp only [balance_eq, ProposedLedger.addOpening, amountFor_accumulate]
  omega

private theorem balance_post (ledger : ProposedLedger) (unit : UnitDef) (id : String) (amounts : List (String × Int))
    (b : String) : (ledger.post unit.id id amounts).balance unit b = ledger.balance unit b + amountFor amounts b := by
  have postings := net_postingsOf unit.id b amounts
  unfold ProposedLedger.post
  dsimp only
  split
  · rename_i empty
    rw [List.isEmpty_iff.mp empty] at postings
    rw [← postings]; simp [net]
  · simp only [balance_eq, List.flatMap_append, net_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      postings]
    omega

/-- Open documents: the control account carries the signed total of the open balances. -/
private theorem documentStep_reconciles {accounts : DocumentAccounts} {unit : UnitDef}
    {run run' : RegisterRun Document DocumentMovement} {event : DocumentEvent}
    (separate : accounts.openingOffset ≠ accounts.control)
    (offset : event.kind ≠ .opening → event.offset ≠ accounts.control)
    (inv : run.ledger.balance unit accounts.control = accounts.sign * (run.detail.map (·.balance)).sum)
    (h : documentStep accounts unit.id run event = .ok run') :
    run'.ledger.balance unit accounts.control = accounts.sign * (run'.detail.map (·.balance)).sum := by
  unfold documentStep at h
  obtain ⟨-, -, h⟩ := bind_ok h
  cases kind : event.kind <;> simp only [kind] at h offset
  · obtain ⟨-, -, h⟩ := bind_ok h
    cases h
    simp [balance_addOpening, separate, inv, List.sum_append, Int.mul_add]
  · obtain ⟨-, -, h⟩ := bind_ok h
    cases h
    simp [balance_post, amountFor, offset (by simp), inv, List.sum_append, Int.mul_add]
  all_goals
    split at h
    · rename_i document found
      obtain ⟨-, -, h⟩ := bind_ok h
      cases h
      simp only [balance_post, amountFor, replaceFirst_sum _ found]
      simp [offset (by simp), inv, Int.mul_add, Int.mul_sub]
      omega
    · cases h

/-- The proposed ledger's control account equals the signed total of the open documents. -/
theorem runDocuments_reconciles {accounts : DocumentAccounts} {unit : UnitDef} {events : List DocumentEvent}
    {run : RegisterRun Document DocumentMovement} (h : runDocuments accounts unit.id events = .ok run)
    (separate : accounts.openingOffset ≠ accounts.control)
    (offsets : ∀ e ∈ events, e.kind ≠ .opening → e.offset ≠ accounts.control) :
    run.ledger.balance unit accounts.control = accounts.sign * (run.detail.map (·.balance)).sum :=
  foldlM_invariant (fun run : RegisterRun Document DocumentMovement =>
      run.ledger.balance unit accounts.control = accounts.sign * (run.detail.map (·.balance)).sum)
    (fun _ e _ he inv step => documentStep_reconciles separate (offsets e he) inv step)
    (by simp [balance_empty]) h


private theorem require_ok {c : Bool} {code id : String} {u : Unit} (h : require c code id = .ok u) : c = true := by
  cases c <;> simp_all [require]

/-- A cost layer that still holds stock and whose release tracks its consumption. -/
def CostLayer.Live (mode : RoundingMode) (layer : CostLayer) : Prop :=
  layer.pool.Tracks mode ∧ 0 ≤ layer.pool.consumed ∧ 0 < layer.pool.remainingWeight

private theorem live_layersTrack {mode : RoundingMode} {layers : List CostLayer}
    (live : ∀ l ∈ layers, l.Live mode) : LayersTrack mode layers := fun l hl =>
  have ⟨tracks, consumed, remaining⟩ := live l hl
  ⟨tracks, by simp only [Pool.remainingWeight] at remaining; omega⟩

private theorem layersQuantity_nonneg {mode : RoundingMode} {layers : List CostLayer}
    (live : ∀ l ∈ layers, l.Live mode) : 0 ≤ layersQuantity layers := by
  induction layers with
  | nil => simp [layersQuantity]
  | cons l ls ih =>
    have := (live l (List.mem_cons_self ..)).2.2
    have rest := ih fun x hx => live x (List.mem_cons_of_mem _ hx)
    simp only [layersQuantity, List.map_cons, List.sum_cons] at rest ⊢
    omega

/-- A receipt keeps every layer live: it adds a fresh lot or replaces the pool by a fresh merged one. -/
theorem receiveStock_live {mode : RoundingMode} (method : CostMethod) {layers : List CostLayer} (id : String)
    {quantity : Int} (amount : Int) (live : ∀ l ∈ layers, l.Live mode) (positive : 0 < quantity) :
    ∀ l ∈ receiveStock method layers id quantity amount, l.Live mode := by
  have total := layersQuantity_nonneg live
  intro l hl
  cases method with
  | movingAverage =>
    simp only [receiveStock, List.mem_singleton] at hl
    subst hl
    exact ⟨Pool.fresh_tracks .., Int.le_refl 0, by simp only [Pool.remainingWeight]; omega⟩
  | fifo =>
    simp only [receiveStock, List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · exact live l hl
    · exact ⟨Pool.fresh_tracks .., Int.le_refl 0, by simp only [Pool.remainingWeight]; omega⟩

/-- An issue keeps every remaining layer live and drops the lots it exhausts. -/
theorem issueStock_live (mode : RoundingMode) {layers : List CostLayer} (quantity : Int)
    (live : ∀ l ∈ layers, l.Live mode) : ∀ l ∈ (issueStock mode layers quantity).2, l.Live mode := by
  induction layers generalizing quantity with
  | nil => simp [issueStock]
  | cons layer rest ih =>
    have ⟨_, consumed, remaining⟩ := live layer (List.mem_cons_self ..)
    have rest_live := fun q => ih q fun l hl => live l (List.mem_cons_of_mem _ hl)
    by_cases stop : quantity ≤ 0
    · simpa [issueStock, stop] using live
    · simp only [issueStock, stop, ite_false]
      split
      · exact rest_live _
      · rename_i kept
        intro l hl
        simp only [List.mem_cons] at hl
        rcases hl with rfl | hl
        · simp only [Pool.consume, Pool.remainingWeight] at kept remaining
          refine ⟨Pool.consume_tracks .., ?_, ?_⟩ <;> simp only [Pool.consume, Pool.remainingWeight] <;> omega
        · exact rest_live _ l hl

private theorem setLayers_sum (items : List (String × List CostLayer)) (item : String) (layers : List CostLayer) :
    ((setLayers items item layers).map (layersAmount ·.2)).sum = (items.map (layersAmount ·.2)).sum -
      layersAmount (((items.find? (·.1 == item)).map (·.2)).getD []) + layersAmount layers := by
  unfold setLayers
  split
  · rename_i present
    obtain ⟨e, he⟩ := find?_of_any present
    rw [replaceFirst_sum _ he, he]; rfl
  · rename_i absent
    rw [List.find?_eq_none.mpr fun x hx found => absent (List.any_eq_true.mpr ⟨x, hx, found⟩)]
    simp [List.sum_append, layersAmount]

private theorem mem_setLayers {items : List (String × List CostLayer)} {item : String} {layers : List CostLayer}
    {x : String × List CostLayer} (h : x ∈ setLayers items item layers) : x ∈ items ∨ x = (item, layers) := by
  unfold setLayers at h
  split at h
  · rcases mem_replaceFirst h with h | ⟨_, _, rfl⟩
    · exact .inl h
    · exact .inr rfl
  · simpa using h

/-- Inventory: the control account carries the value of the remaining layers, which all stay live. -/
private def StockReconciles (mode : RoundingMode) (control : String) (unit : UnitDef)
    (run : RegisterRun (String × List CostLayer) StockMovement) : Prop :=
  run.ledger.balance unit control = (run.detail.map (layersAmount ·.2)).sum ∧
    ∀ item ∈ run.detail, ∀ l ∈ item.2, l.Live mode

/-- A stock change keeps the item's layers live and moves their value by the event's signed amount. -/
private theorem stockChange_ok {mode : RoundingMode} {method : CostMethod} {layers : List CostLayer}
    {event : StockEvent} {amount : Int} {layers' : List CostLayer} {allocations : Option (List LotAllocation)}
    (live : ∀ l ∈ layers, l.Live mode) (positive : 0 < event.quantity)
    (h : stockChange mode method layers event = .ok (amount, layers', allocations)) :
    (∀ l ∈ layers', l.Live mode) ∧
      layersAmount layers' = layersAmount layers + if event.kind = .issue then -amount else amount := by
  unfold stockChange at h
  split at h
  · rename_i issue
    obtain ⟨_, -, h⟩ := bind_ok h
    cases h
    have conserved := issueStock_conserves mode layers event.quantity (live_layersTrack live)
    exact ⟨issueStock_live mode event.quantity live, by simp [issue]; omega⟩
  · rename_i receipt
    obtain ⟨_, -, h⟩ := bind_ok h
    cases h
    refine ⟨receiveStock_live method event.id event.amount live positive, ?_⟩
    rw [receiveStock_amount]; split <;> simp_all

private theorem stockLedger_balance (ledger : ProposedLedger) {control openingOffset : String} (unit : UnitDef)
    {event : StockEvent} (amount : Int) (separate : openingOffset ≠ control)
    (offset : event.kind ≠ .opening → event.offset ≠ control) :
    (stockLedger ledger control openingOffset unit.id event amount).balance unit control =
      ledger.balance unit control + if event.kind = .issue then -amount else amount := by
  unfold stockLedger
  split <;> rename_i kind
  · simp [kind, balance_addOpening, separate]
  all_goals simp [kind, balance_post, amountFor, offset (by simp [kind])]

private theorem stockStep_reconciles {mode : RoundingMode} {method : CostMethod} {control openingOffset : String}
    {unit : UnitDef} {run run' : RegisterRun (String × List CostLayer) StockMovement} {event : StockEvent}
    (separate : openingOffset ≠ control) (offset : event.kind ≠ .opening → event.offset ≠ control)
    (inv : StockReconciles mode control unit run)
    (h : stockStep mode method control openingOffset unit.id run event = .ok run') :
    StockReconciles mode control unit run' := by
  obtain ⟨balance, live⟩ := inv
  obtain ⟨_, positive, h⟩ := bind_ok h
  have positive := of_decide_eq_true (require_ok positive)
  obtain ⟨⟨amount, layers, allocations⟩, change, h⟩ := bind_ok h
  cases h
  have old_live : ∀ l ∈ ((run.detail.find? (·.1 == event.item)).map (·.2)).getD [], l.Live mode := by
    cases found : run.detail.find? (·.1 == event.item) with
    | none => simp
    | some e => simpa using live e (List.mem_of_find?_eq_some found)
  obtain ⟨new_live, value⟩ := stockChange_ok old_live positive change
  refine ⟨?_, fun item hitem l hl => ?_⟩
  · simp only
    rw [stockLedger_balance _ _ _ separate offset, setLayers_sum, balance, value]
    omega
  · rcases mem_setLayers hitem with hitem | rfl
    · exact live item hitem l hl
    · exact new_live l hl

/-- The proposed ledger's inventory control account equals the value of the remaining layers, and every
remaining layer tracks its consumption and holds stock. -/
theorem runStock_reconciles {mode : RoundingMode} {method : CostMethod} {control openingOffset : String}
    {unit : UnitDef} {events : List StockEvent} {run : RegisterRun (String × List CostLayer) StockMovement}
    (h : runStock mode method control openingOffset unit.id events = .ok run)
    (separate : openingOffset ≠ control) (offsets : ∀ e ∈ events, e.kind ≠ .opening → e.offset ≠ control) :
    run.ledger.balance unit control = (run.detail.map (layersAmount ·.2)).sum ∧
      ∀ item ∈ run.detail, ∀ l ∈ item.2, l.Live mode :=
  foldlM_invariant (StockReconciles mode control unit)
    (fun _ e _ he inv step => stockStep_reconciles separate (offsets e he) inv step)
    (by simp [StockReconciles, balance_empty]) h


/-- The control accounts differ from each other and from every other account the register posts to. -/
def AssetAccounts.Separate (a : AssetAccounts) : Prop :=
  a.cost ≠ a.accumulated ∧ ∀ other ∈ [a.gain, a.loss, a.openingOffset], other ≠ a.cost ∧ other ≠ a.accumulated

/-- Fixed assets: the cost account carries the assets' gross cost and the accumulated depreciation
account their accumulated depreciation, as a credit. -/
private def AssetsReconcile (accounts : AssetAccounts) (unit : UnitDef) (run : RegisterRun FixedAsset AssetMovement) :
    Prop :=
  run.ledger.balance unit accounts.cost = (run.detail.map (·.gross)).sum ∧
    run.ledger.balance unit accounts.accumulated = -(run.detail.map (·.accumulated)).sum

private theorem assetStep_reconciles {mode : RoundingMode} {accounts : AssetAccounts} {unit : UnitDef}
    {run run' : RegisterRun FixedAsset AssetMovement} {event : AssetEvent} (separate : accounts.Separate)
    (offset : event.kind ≠ .opening → event.offset ≠ accounts.cost ∧ event.offset ≠ accounts.accumulated)
    (inv : AssetsReconcile accounts unit run) (h : assetStep mode accounts unit.id run event = .ok run') :
    AssetsReconcile accounts unit run' := by
  obtain ⟨cost_balance, accumulated_balance⟩ := inv
  obtain ⟨distinct, others⟩ := separate
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at others
  obtain ⟨⟨gain_cost, gain_accumulated⟩, ⟨loss_cost, loss_accumulated⟩, ⟨opening_cost, opening_accumulated⟩⟩ := others
  have distinct' := Ne.symm distinct
  unfold assetStep at h
  cases kind : event.kind <;> simp only [kind] at h offset
  · iterate 8 obtain ⟨_, -, h⟩ := bind_ok h
    cases h
    simp [AssetsReconcile, balance_addOpening, cost_balance, accumulated_balance, List.sum_append, opening_cost,
      opening_accumulated, distinct, distinct']
    omega
  · iterate 8 obtain ⟨_, -, h⟩ := bind_ok h
    cases h
    obtain ⟨offset_cost, offset_accumulated⟩ := offset (by simp)
    simp [AssetsReconcile, balance_post, amountFor, cost_balance, accumulated_balance, List.sum_append, offset_cost,
      offset_accumulated, distinct]
  · obtain ⟨offset_cost, offset_accumulated⟩ := offset (by simp)
    split at h
    · rename_i asset found
      iterate 2 obtain ⟨_, -, h⟩ := bind_ok h
      generalize asset.basis.consume mode event.periods = step at h
      obtain ⟨depreciation, basis⟩ := step
      cases h
      simp only [AssetsReconcile, balance_post, amountFor, replaceFirst_sum _ found]
      simp [cost_balance, accumulated_balance, offset_cost, offset_accumulated, distinct']
      omega
    · cases h
  · obtain ⟨offset_cost, offset_accumulated⟩ := offset (by simp)
    split at h
    · rename_i asset found
      iterate 3 obtain ⟨_, -, h⟩ := bind_ok h
      generalize disposalSplit mode asset.gross asset.residual asset.accumulated _ = split at h
      obtain ⟨residual, removed⟩ := split
      cases h
      simp only [AssetsReconcile, balance_post, amountFor, replaceFirst_sum _ found]
      split <;> simp [cost_balance, accumulated_balance, offset_cost, offset_accumulated, distinct, distinct',
        gain_cost, gain_accumulated, loss_cost, loss_accumulated] <;> omega
    · cases h

/-- The proposed ledger's cost account equals the assets' gross cost, and its accumulated depreciation
account their accumulated depreciation as a credit balance. -/
theorem runAssets_reconciles {mode : RoundingMode} {accounts : AssetAccounts} {unit : UnitDef}
    {events : List AssetEvent} {run : RegisterRun FixedAsset AssetMovement}
    (h : runAssets mode accounts unit.id events = .ok run) (separate : accounts.Separate)
    (offsets : ∀ e ∈ events, e.kind ≠ .opening → e.offset ≠ accounts.cost ∧ e.offset ≠ accounts.accumulated) :
    run.ledger.balance unit accounts.cost = (run.detail.map (·.gross)).sum ∧
      run.ledger.balance unit accounts.accumulated = -(run.detail.map (·.accumulated)).sum :=
  foldlM_invariant (AssetsReconcile accounts unit)
    (fun _ e _ he inv step => assetStep_reconciles separate (offsets e he) inv step)
    (by simp [AssetsReconcile, balance_empty]) h


/-- An asset whose basis has released exactly its depreciation since the last reset, within the basis
amount, and whose remaining life is the basis's unconsumed weight. -/
def FixedAsset.Valid (mode : RoundingMode) (a : FixedAsset) : Prop :=
  0 ≤ a.residual ∧ 0 ≤ a.basis.consumed ∧ a.basis.consumed + (a.life - a.elapsed) = a.basis.weight ∧
    a.basis.Tracks mode ∧ 0 ≤ a.basis.released ∧ a.basis.released ≤ a.basis.amount ∧
    0 ≤ a.gross - a.residual - a.basis.amount ∧ a.accumulated = a.gross - a.residual - a.basis.amount + a.basis.released

/-- A newly valued asset with a fresh basis for its remaining life and depreciable amount is valid. -/
private theorem fresh_valid {mode : RoundingMode} {item : String} {gross residual accumulated life elapsed : Int}
    (floor : 0 ≤ residual) (depreciated : 0 ≤ accumulated) (above : accumulated ≤ gross - residual) :
    (FixedAsset.mk item gross residual accumulated life elapsed
      { weight := life - elapsed, amount := gross - residual - accumulated }).Valid mode :=
  ⟨floor, Int.le_refl 0, by simp, Pool.fresh_tracks .., Int.le_refl 0, by simp; omega, by simp; omega, by simp; omega⟩

private theorem assetStep_valid {mode : RoundingMode} {accounts : AssetAccounts} {unit : String}
    {run run' : RegisterRun FixedAsset AssetMovement} {event : AssetEvent}
    (valid : ∀ a ∈ run.detail, a.Valid mode) (h : assetStep mode accounts unit run event = .ok run') :
    ∀ a ∈ run'.detail, a.Valid mode := by
  unfold assetStep at h
  have updated {asset updated : FixedAsset} (found : asset ∈ run.detail) (now : updated.Valid mode) :
      ∀ a ∈ replaceFirst (fun a => a.item == event.item && a.gross != 0) (fun _ => updated) run.detail,
        a.Valid mode := fun a ha => by
    rcases mem_replaceFirst ha with ha | ⟨_, _, rfl⟩
    · exact valid a ha
    · exact now
  cases kind : event.kind <;> simp only [kind] at h
  case opening | acquire =>
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, floor, h⟩ := bind_ok h
    iterate 2 obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, depreciated, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, opening, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    cases h
    have floor := of_decide_eq_true (require_ok floor)
    have depreciated := of_decide_eq_true (require_ok depreciated)
    have above := require_ok opening
    simp only [Bool.and_eq_true, decide_eq_true_eq] at above
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact valid a ha
    · simp only [List.mem_singleton] at ha
      subst ha
      exact fresh_valid floor depreciated above.1.1.2
  case depreciate =>
    split at h
    · rename_i asset found
      obtain ⟨_, periods, h⟩ := bind_ok h
      obtain ⟨_, life, h⟩ := bind_ok h
      obtain ⟨residual, consumed, weight, -, released, cap, base, accumulated⟩ :=
        valid asset (List.mem_of_find?_eq_some found)
      have periods := require_ok periods
      have life := of_decide_eq_true (require_ok life)
      simp only [periodRange, Bool.and_eq_true, decide_eq_true_eq] at periods
      have bounded := Pool.consume_bounded mode asset.basis event.periods (by omega) (by omega) (by omega) (by omega)
      have tracks := Pool.consume_tracks mode asset.basis event.periods
      have shape : (asset.basis.consume mode event.periods).2.amount = asset.basis.amount ∧
          (asset.basis.consume mode event.periods).2.weight = asset.basis.weight ∧
          (asset.basis.consume mode event.periods).2.consumed = asset.basis.consumed + event.periods ∧
          (asset.basis.consume mode event.periods).1 =
            (asset.basis.consume mode event.periods).2.released - asset.basis.released := by
        simp [Pool.consume]
      generalize asset.basis.consume mode event.periods = result at h bounded tracks shape
      obtain ⟨depreciation, basis⟩ := result
      cases h
      refine updated (List.mem_of_find?_eq_some found) ⟨residual, ?_, ?_, tracks, bounded.1, ?_, ?_, ?_⟩ <;>
        simp only at shape bounded ⊢ <;> omega
    · cases h
  case dispose =>
    split at h
    · rename_i asset found
      obtain ⟨_, positive, h⟩ := bind_ok h
      obtain ⟨_, -, h⟩ := bind_ok h
      obtain ⟨_, within, h⟩ := bind_ok h
      obtain ⟨residual, -, -, -, released, cap, base, accumulated⟩ := valid asset (List.mem_of_find?_eq_some found)
      have positive := of_decide_eq_true (require_ok positive)
      have within := of_decide_eq_true (require_ok within)
      have bounds := disposalSplit_bounds mode (accumulated := asset.accumulated) positive within residual
        (by omega) (by omega) (by omega)
      generalize disposalSplit mode asset.gross asset.residual asset.accumulated (event.amount.getD asset.gross) =
        split at h bounds
      obtain ⟨kept, removed⟩ := split
      simp only at bounds
      cases h
      refine updated (List.mem_of_find?_eq_some found)
        ⟨bounds.1, Int.le_refl 0, by simp, Pool.fresh_tracks .., Int.le_refl 0, ?_, ?_, ?_⟩ <;> simp only <;> omega
    · cases h

/-- Over any event sequence, every asset's accumulated depreciation stays between zero and its cost less
its residual value. -/
theorem runAssets_within {mode : RoundingMode} {accounts : AssetAccounts} {unit : String} {events : List AssetEvent}
    {run : RegisterRun FixedAsset AssetMovement} (h : runAssets mode accounts unit events = .ok run) :
    ∀ a ∈ run.detail, 0 ≤ a.accumulated ∧ a.accumulated ≤ a.gross - a.residual := by
  have valid := foldlM_invariant (fun run : RegisterRun FixedAsset AssetMovement => ∀ a ∈ run.detail, a.Valid mode)
    (fun _ _ _ _ valid step => assetStep_valid valid step) (by simp) h
  intro a ha
  obtain ⟨-, -, -, -, released, cap, base, accumulated⟩ := valid a ha
  omega

end AccountingCore
