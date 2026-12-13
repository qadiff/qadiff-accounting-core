# Accounting Core specification v1

Status: initial implemented protocol, prototype 0.1.0. This is a mathematical accounting substrate, not a GAAP/tax implementation. The guarantee-to-evidence mapping is [guarantees.md](guarantees.md).

## 1. Units and amounts

A request explicitly defines `units = [{id, scale}]`. An amount `n` means `n × 10^(-scale)` units. Unit ids are opaque, case-sensitive strings, not an ISO-4217 validator. `USD` with scale 2 interprets `125` as USD 1.25. Other currencies and non-currency units use the same arithmetic.

Each unit id has exactly one definition in the snapshot. Every posting refers to a defined unit. Core performs no conversion or scale inference. Two different units never balance each other, even if their integer amounts cancel.

Ledger amounts are signed Lean `Int` values, serialized as canonical base-10 **strings**. Positive is debit, negative is credit, and zero is allowed. Strings preserve precision across callers, and the ledger sums amounts in their declared units. Rate operations in §9 produce amounts at an explicitly requested scale.

The transport accepts at most 1024 characters per amount and scales with exact integer values from 0 to 18. All operations reject a snapshot with `LIMIT_RESULT` if a reference amount would exceed 1024 characters, including amounts that no trial-balance row bounds, such as an account ledger's running balance or a closing transfer. Before answering, Core checks every string of a successful response against this limit, so successful outputs fit the amount representation used by the checker and the opening parser. `Int` arithmetic is exact within this supported input domain. Identifiers have 1..128 characters. Space, tab, line feed, vertical tab, form feed and carriage return are forbidden at either edge. Core preserves the exact spelling and case.

## 2. Input snapshot

The input consists of `units`, `opening`, and `entries`.

- `opening` contains at most one signed amount for each `(account, unit)` pair. Empty opening is allowed.
- Each entry has an opaque unique `id` and a nonempty list of postings. Multiple postings to the same account are allowed and retain their gross debit/credit contributions.
- Opening totals and **each individual entry** total zero separately in every declared unit.
- Entry ids are unique within this request. Core keeps no cross-request deduplication database.
- Every amount and identifier in the ledger must parse before any operation is evaluated.

A snapshot has at most 100 units, 1000 entries and 20000 total postings including opening. An empty book with declared units is valid. Unknown properties and missing properties are rejected. A JSON object anywhere in the request must not repeat a property name. Names are compared after escape decoding, so `"amount"` and `"\u0061mount"` are the same name, and a repeat returns `ok:false` with `DUPLICATE_PROPERTY:<name>`. Names are case-sensitive.

The caller selects the accounting interval and supplies **all** entries that belong to it. Dates, calendars, cutoff judgments, time zones, and the completeness of external source data are not inferred or verified here.

## 3. Reference meaning

For each distinct key `k = (account, unit)` appearing in opening or journal:

```text
O(k) = sum of opening amounts at k
N(k) = sum of journal amounts at k
D(k) = sum of positive journal amounts at k
C(k) = sum of negated negative journal amounts at k
E(k) = O(k) + N(k) = O(k) + D(k) - C(k)
```

The result has exactly one row `{account, unit, opening, debit, credit, closing}` for every such key, including zero-closing rows. Debit and credit are nonnegative magnitudes. Opening is not counted again as period turnover. Lean proves that no key repeats and that a key has a row exactly when the opening or journal posts to it. For a validated ledger it proves that each unit's closing balances sum to zero and that its debit turnover equals its credit turnover. The executable computes the rows in one pass over the postings with hash tables; `indexedRows_eq` proves that this equals the definition above, so these theorems hold for the rows that every operation returns.

`carryForward` contains exactly one `{account, unit, amount}` for every **nonzero** closing balance, with `amount = E(k)`. The caller may use it as the next snapshot's opening **with the same unit definitions and account identities**. Core has no cross-request registry and cannot detect a caller reinterpreting the same unit id with a different scale in a later snapshot. Zero rows may therefore disappear from a subsequent empty period's report while monetary balances are preserved.

Output order is deterministic for the same input order, but is not a semantic guarantee across reordered inputs or versions. Consumers should compare by key. `check` ignores result-array order while retaining exact multiplicity.

## 4. Reversal

`reversePostings` preserves each key and negates each amount. Original plus full reversal has zero net change for every key, and reversal twice returns the original posting list. This says nothing about whether a correction was authorized, when it should be recognized, or which transaction id it should use. The function is exported to Lean consumers. JSON callers submit reversal postings as journal entries.

## 5. Trial balance and result check

Request envelopes:

```json
{"protocolVersion":1,"operation":"calculate","input":{"units":[{"id":"JPY","scale":0}],"opening":[],"entries":[]}}
```

```json
{"protocolVersion":1,"operation":"check","input":{"units":[{"id":"JPY","scale":0}],"opening":[],"entries":[]},"result":{"rows":[],"carryForward":[]}}
```

`calculate` returns `{protocolVersion:1, ok:true, result}`. `check` returns `{protocolVersion:1, ok:true, valid, errors}`. Both validate the complete source input first. Invalid JSON, invalid domains and unsupported protocol versions return `{protocolVersion:1, ok:false, error}`.

The `protocolVersion` and `scale` fields use exact JSON numeric values. For example, `1.0` represents protocol version 1 and `20e-1` represents scale 2. Amounts still require the canonical integer strings defined in §1. Every JSON number in a request has at most 1024 characters and an exponent of at most two significant digits, so from -99 to 99. Core checks this before reading the number, because reading costs time quadratic in its digits and memory exponential in its exponent; any other number returns `LIMIT`.

Requests use UTF-8. Calculation operations are limited to 16 MiB and check operations to 256 MiB. The second limit allows the original input JSON and the full compact calculation result in one request. Each trial-balance result array has at most 20000 items, with bounded identifiers and amounts. The executable caps the buffered input before decoding, and the parsed request uses memory in addition to those bytes. The byte ceilings also apply when using pretty printing or extra escapes.

`ResultCorrect(input, result)` means row and carry-forward lists are permutations of their complete reference lists. Thus missing, extra, duplicate or incorrect rows fail even when global totals still balance. Changing gross debit and credit by the same amount also fails. The soundness and completeness theorems apply to the pure `checkResult` predicate. The wire checker runs the same comparison on the reference result computed during input validation, after the request and candidate have passed the wire bounds.

The wire process exits successfully after emitting a handled rejection: `ok:false`, `valid:false` and process failure have different meanings. Callers must inspect the JSON envelope, not just exit code. An OS error/crash/timeout never counts as a pass. Error strings are diagnostics, not a stable structured error enumeration in v1.

## 6. Trust boundaries

The pure functions and declared theorems are Lean-checked. Parser/schema correspondence, actual request validation, native compilation, serialization, subprocess transport and the host runtime are additional trusted/experimentally tested parts. The Lean compiler and runtime have not been independently verified by this project.

A C# result that passes the checker matches the reference computation for the provided snapshot and, for statements, the supplied reporting classifications. A check applies to this particular input and candidate. Validation of real transactions and reporting classifications remains the caller's responsibility.

## 7. Extension boundary

Jurisdictional recognition/measurement policies propose or replace **draft** entries outside Core. Their complete resulting snapshot must be validated again. A posted record is corrected by the consuming application's authorized reversal/new-entry process. Core has no authoritative posted ledger and cannot enforce historical immutability or permissions by itself. See [hooks.md](hooks.md).

Changing account ids without changing amounts can remain perfectly balanced. Choosing the right account, estimating a provision, tax treatment and GAAP compliance require policy-specific evidence and validation outside the arithmetic.

## 8. Linked financial statements

`calculateStatements` returns a profit and loss statement (P&L), balance sheet and cash flow summary for each declared unit. `checkStatements` checks an external result against the same ledger and reporting inputs. Both reuse the trial balance from §§1–5. The existing `calculate` operation remains the way to obtain the underlying rows and `carryForward`.

### Reporting inputs

The request includes a sibling `reporting` property with `accounts` and `cashAllocations` arrays. The [executable example](../examples/calculate-statements.json) includes accruals, a split cash posting, a cash transfer and multiple units.

| Input | Contract |
|---|---|
| `accounts` | One `{account, kind}` for each account in opening or journal, even if it has a zero balance. Extra unused accounts are allowed. Kinds are `cash`, `asset`, `liability`, `equity`, `revenue` and `expense`. A classification applies to the account in every unit. `cash` identifies an asset included by the caller as cash or a cash equivalent. |
| `cashAllocations` | One `{entryId, postingIndex, parts}` for each nonzero journal posting to a `cash` account. Only those postings may be allocated. `postingIndex` is the zero-based position in that entry's `postings` array, an exact JSON integer from 0 to 19999. Reordering postings requires updating the indices. |
| `parts` | Each part has `{activity, amount}`. Activities are `operating`, `investing`, `financing` and `transfer`. Use each activity at most once per posting. Part amounts are nonzero, have the posting's sign, and sum to its full amount. Transfer parts must sum to zero within the same entry and unit. Otherwise `CASH_TRANSFER_UNBALANCED` names the entry and the first such unit in posting order. |

The caller supplies the reporting period's journal, including any adjusting entries, before transfers that close that same period's income accounts. Subsequent opening balances may already include posted transfers or retain unclosed income balances. When the gross inflow and outflow of a compound transaction need separate classification, represent them as separate cash postings before allocating them.

### Result and links

The result is `{statements: [...]}` with one `{unit, profitAndLoss, balanceSheet, cashFlow}` for every declared unit. Each account found in the unit's ledger appears in one P&L or balance sheet section as `{account, amount}`, including zero balances. A section has `{lines, total}`. A unit with no opening or journal postings has empty sections and zero totals. Amounts are signed minor-unit strings throughout.

| Statement | Amounts and links |
|---|---|
| P&L | `revenue` and `expenses` contain period movements only. Revenue is credit-positive and expense is debit-positive. `netIncome = revenue.total - expenses.total`. |
| Balance sheet | `assets`, `liabilities` and `equity` contain closing balances. Assets are debit-positive. Liabilities and booked equity are credit-positive. `openingUnclosedIncome` is the net income balance from opening revenue and expense accounts. `periodNetIncome` equals P&L net income. `totalEquity = equity.total + openingUnclosedIncome + periodNetIncome`. `assets.total = liabilities.total + totalEquity`. Lean proves this for every balance sheet the operations return, for any classification. |
| Cash flow | `openingCash` and `closingCash` sum the balances of the cash-classified accounts. The three activity fields are net amounts from signed cash allocations. Transfers within cash and noncash postings contribute zero. `netChange = operating + investing + financing` and `openingCash + netChange = closingCash = balanceSheet.cashAndEquivalents`. Lean proves the reconciliation for every summary the operations return, for any classification and accepted allocation. |

The balance sheet's income lines are part of the reported equity calculation. No closing journal is generated or written. If `calculate`'s raw `carryForward` is passed into the next period, any unclosed income then appears in `openingUnclosedIncome` and does not enter that period's P&L. Keep the same account and unit definitions across that handoff.

The CS is a direct-cash summary at the net activity level. Formal direct-method presentations can require gross receipt and payment detail. The caller defines classification, reporting presentation and any currency translation or consolidation. [IAS 7 overview](https://www.ifrs.org/issued-standards/list-of-standards/ias-7-statement-of-cash-flows/)

In Lean, `entryBalanceSheetChange` projects a single entry in a selected unit from zero opening, using the same trial-balance and statement calculations. Its movements include the effect of revenue and expenses in `totalEquity`. The difference `Δassets - Δliabilities - ΔtotalEquity` equals that unit's signed posting total. When the entry balances in that unit, `Δassets = Δliabilities + ΔtotalEquity` for any supplied account classification. See G35 in [the guarantees](guarantees.md).

### Wire usage and verification

Send `{protocolVersion:1, operation:"calculateStatements", input, reporting}`. A successful response has `{protocolVersion:1, ok:true, result}`. To check a candidate, send `{protocolVersion:1, operation:"checkStatements", input, reporting, result}`. The result can be from Core or an independent implementation. The check returns the same verdict envelope as `check` and compares every account line, subtotal and linked total. Ordering of units and lines is ignored while multiplicity is preserved.

The two reporting arrays have at most 20000 records each. An allocation has one to four parts. The statement result has at most 100 unit reports and 20000 account lines in total. The byte and amount limits from §§1 and 5 also apply. The [v1 request schema](../contracts/v1.schema.json) covers wire shapes. Cross-record coverage, allocation and calculation checks are enforced by Core.

## 9. Exact rate application and rounding

`calculateRate` takes an amount and a dimensionless rate. `checkRate` compares a candidate against the same inputs and rounding rule. These are additive protocol v1 operations.

The input object is `{amount, sourceScale, numerator, denominator, rounding: {mode, scale}}`. The source amount means `amount / 10^sourceScale`. The rate is the signed fraction `numerator / denominator` with a strictly positive denominator. Amount, numerator, and denominator are canonical integer strings. Both scales are whole numbers from 0 to 18. A target scale of 4 retains four fractional digits and rounds using the full remainder from the fifth digit onwards. A scale of 0 rounds to whole units.

Compute the exact fraction `N / D` in the original unit with `N = amount * numerator` and `D = denominator * 10^sourceScale`. Multiply this exact result by `10^scale`, then round once to an integer. The result is `{amount, scale, exactNumerator, exactDenominator}` with `amount` at the target scale and the unreduced `N` and `D` as the exact fraction. For example, applying 2.12345% to 12,320 with the target scale 4 yields `amount: "2616090"` (261.6090) and the exact fraction 2616090400/10000000. [Executable example](../examples/calculate-rate.json)

| Mode | Rule | Example 1.25 at scale 1 | Example −1.25 at scale 1 |
|---|---|---:|---:|
| `floor` | Toward negative infinity | 1.2 | −1.3 |
| `ceiling` | Toward positive infinity | 1.3 | −1.2 |
| `towardZero` | Toward zero | 1.2 | −1.2 |
| `awayFromZero` | Away from zero | 1.3 | −1.3 |
| `halfAwayFromZero` | Nearest, with halfway cases away from zero | 1.3 | −1.3 |

`checkRate` accepts the standard `{protocolVersion:1, operation:"checkRate", input, result}` request. `amount` and `scale` must match exactly. The exact fraction may use any positive denominator that denotes the same value, so `3270113/12500` and `2616090400/10000000` are both accepted in the example above. A well-formed mismatch returns `valid:false` with `RATE_MISMATCH`. The request limits in §5 and the 1024-character limits on each integer string in §1 apply to input and output.

Lean proves exactness when divisible, the directed intervals, the sign reflection and tie rule, and the error bounds for a positive denominator. The error is strictly less than one target unit for all modes and at most half a target unit for the nearest mode. Callers select the rate, target scale, and which amounts or totals to submit. A posting uses the amount at the scale declared for its unit.

## 10. Closing transfers and next opening

`calculateClosing` and `checkClosing` take the complete ledger `input` from §2 and a sibling `closing` object with `temporaryAccounts`, `clearingAccount` and `entryId`. The caller chooses the accounts and supplies the adjusted journal. The temporary account names must be unique, the clearing account must be distinct, and the entry id must be unused in the input. A listed account with no balance requires no posting.

For every nonzero closing balance of a selected account and unit, the reference posts its negation to that account and the original signed amount to the clearing account in the same unit. The one generated journal entry keeps the individual transfers in reference row order. When there are no transfers, `closingEntries` is empty. A caller implementing a two-stage close can first transfer revenue and expense balances to an income summary account, then submit the expanded journal and transfer the income summary balance to the designated equity account.

The operation validates the original ledger and the full expanded ledger. The result is `{closingEntries, ledger}`, where `ledger` uses the result format from §5. For a successful close its `carryForward` is the subsequent opening under the same unit definitions and account ids. The same size bounds apply to each transfer, in both operations, and after adding the transfer entry. To preserve period PL and CS, calculate the statements for the adjusted period before appending the closing transfers. The application chooses the interval and closing policy. It owns approval, posting, locking and reopening of periods, including protecting the approved snapshot and retaining the history. [Executable example](../examples/calculate-closing.json)

`checkClosing` checks the same input/rule and adds a candidate `result`. Closing entries and their posting order match the emitted reference, and the ledger rows and carry-forward match as permutations. A well-formed mismatch returns `valid:false` with `CLOSING_MISMATCH`. Lean proves that the generated pairs balance in each unit, cancel the supplied balances at each non-clearing key, and transfer their signed total to the clearing key in that unit when the clearing account is separate from every source account. For the ledger itself it proves that after the closing entry every selected account has a zero balance in every unit, the clearing account gains each unit's transferred total, and the post-closing carry-forward contains no selected account. These ledger theorems assume that the clearing account is not selected, which the operation rejects with `CLOSING_ACCOUNT_OVERLAP`. The operation returns exactly the trial balance of the expanded ledger that the theorems describe.

## 11. Subsidiary registers

`calculateRegister` values one subsidiary register from ordered source events and proposes its ledger. Core performs every amount calculation: open document balances, inventory cost layers, depreciation, disposal splits, gains and losses, control totals and their reconciliation. The caller orders the events (for example by date), chooses the accounts and rounding, and checks the request shape of its own user interface. Request: `{protocolVersion:1, operation:"calculateRegister", register}`.

`register` has `type`, `unit` (a §1 unit definition), `accounts`, `events` (at most 1000) and optionally `external`: at most ten `{account, amount}` balances of the control accounts kept elsewhere, such as a general ledger. Account ids within `accounts` are distinct, and no event's `offset` may be one of them. Register amounts are canonical integer strings of at most 64 characters in the unit's minor units. Inventory quantities use the same representation at a scale the caller chooses. Day numbers are whole numbers from 0 to 3652058.

| `type` | Further properties | `accounts` |
|---|---|---|
| `receivables`, `payables` | optional `asOfDay` | `control`, `openingOffset` |
| `inventory` | `method` (`fifo` or `movingAverage`), `rounding` (a §9 mode) | `control`, `openingOffset` |
| `assets` | `rounding` | `cost`, `accumulated`, `gain`, `loss`, `openingOffset` |

Each event has a unique `id` (`DUPLICATE_EVENT_ID:<id>`) and `kind` (`EVENT_KIND:<id>`) plus the properties of its kind. Openings are the balances at the start of the period, so they come before every event of another kind. This is checked before any event runs, and `OPENING_ORDER:<id>` names the first opening after such an event. Unlisted properties are rejected with `EVENT_FIELDS:<id>`, and a malformed property names the event, for example `REGISTER_AMOUNT:<id>`, `PERIODS:<id>` or `DAY:<id>`. Register-level problems are `REGISTER_TYPE`, `COST_METHOD`, `ROUNDING_MODE`, `REGISTER_ACCOUNTS` (account ids not distinct), `OFFSET_ACCOUNT:<id>` (an offset names one of `accounts`) and `EXTERNAL_ACCOUNT` (an external balance not of a distinct control account).

| Type | `kind` | Properties |
|---|---|---|
| documents | `opening` | `party`, `document`, `amount`, optional `dueDay` |
| documents | `invoice` | `party`, `document`, `amount`, `offset`, optional `dueDay` |
| documents | `payment`, `credit` | `party`, `document`, `amount`, `offset` |
| inventory | `opening` | `item`, `quantity`, `amount` |
| inventory | `receipt` | `item`, `quantity`, `amount`, `offset` |
| inventory | `issue` | `item`, `quantity`, `offset` |
| assets | `opening` | `item`, `amount` (gross cost), `residual`, `life`, `accumulated`, `periods` (elapsed life) |
| assets | `acquire` | `item`, `amount`, `residual`, `life`, `offset` |
| assets | `depreciate` | `item`, `periods`, `offset` |
| assets | `dispose` | `item`, `proceeds`, `offset`, optional `amount` (disposed cost; the whole remaining cost when absent) |

Rules, rejected with `<CODE>:<event id>`:

- Documents are identified by party and document. Amounts are positive (`AMOUNT_NOT_POSITIVE`). An opening or invoice creates a new document (`DUPLICATE_DOCUMENT`). A payment or credit settles an existing one (`UNKNOWN_DOCUMENT`) by at most its balance (`SETTLEMENT_EXCEEDS_BALANCE`). For receivables the control balance is the sum of open balances; for payables it is its negation. An unpaid document with a due day is `max(0, asOfDay - dueDay)` days overdue.
- Inventory quantities are positive (`QUANTITY_NOT_POSITIVE`). Opening and receipt amounts are nonnegative (`AMOUNT_NEGATIVE`). FIFO keeps one lot per receipt. Moving average merges the remaining stock with each receipt. An issue takes quantity from the oldest lots and may not exceed the stock on hand (`ISSUE_EXCEEDS_STOCK`). A lot releases the rounded share `amount × consumed / quantity` cumulatively, so its issues add up to its amount when it is exhausted.
- An asset is identified by `item` (`DUPLICATE_ASSET`, `UNKNOWN_ASSET` for an unknown or fully disposed asset). Gross cost is positive, residual and accumulated depreciation nonnegative (`RESIDUAL_NEGATIVE`, `ACCUMULATED_NEGATIVE`), and the residual at most the cost (`RESIDUAL_EXCEEDS_GROSS`). Life is 1 to 1200 periods (`LIFE_RANGE`), elapsed life 0 to 1200 (`ELAPSED_RANGE`) and depreciation 1 to 1200 periods (`PERIODS_RANGE`). These are whole JSON numbers, and a negative value gets the range code. Within the elapsed range, an opening asset whose elapsed periods exceed its life is rejected with `OPENING_DEPRECIATION`. The same code applies if accumulated depreciation exceeds cost minus residual, is nonzero before any life has elapsed or differs from the whole depreciable amount at the end of life.
- Straight-line depreciation releases the depreciable amount over the remaining life by cumulative rounding. It may not exceed the remaining life (`DEPRECIATION_EXCEEDS_LIFE`).
- Disposing a cost (positive: `AMOUNT_NOT_POSITIVE`; proceeds nonnegative: `PROCEEDS_NEGATIVE`; at most the remaining cost: `DISPOSAL_EXCEEDS_COST`, checked in this order) keeps the rounded proportional residual with the remaining cost. It removes the rounded proportional accumulated depreciation, clamped so that both parts keep book value at least their residual, and restarts depreciation of the remaining book value above residual over the remaining life. The gain or loss is proceeds minus the disposed book value.

Proposed postings use the caller's accounts. Openings accumulate per account against `openingOffset`. Each nonopening event with nonzero postings produces one proposed entry with the event id. Core omits zero postings. If all of an event's postings are zero, the event still appears in `movements` and contributes no entry to the proposed ledger. Each entry therefore has the nonempty posting list required by §2.

| Event | Debit-positive postings |
|---|---|
| invoice | control `±amount`, offset `∓amount` (the upper sign for receivables) |
| payment, credit | control `∓amount`, offset `±amount` |
| inventory receipt / issue | control `+amount`, offset `-amount` / offset `+cost`, control `-cost` |
| asset acquisition | cost `+gross`, offset `-gross` |
| depreciation | offset `+depreciation`, accumulated `-depreciation` |
| disposal | offset `+proceeds`, accumulated `+removed`, cost `-disposed cost`, gain or loss account `-(gain or loss)` |

The proposed ledger passes the §2 gate. The result is `{movements, balances, opening, entries, ledger, reconciliation}`. `movements` has one record per event: the balance after the event for documents; quantity, amount, stock balances and lot `allocations` for inventory; gross, accumulated, book value, elapsed life and any `depreciation`, `disposedCost`, `disposedAccumulated`, `proceeds` and `gainOrLoss` for assets. `balances` lists each party's documents, including settled ones, with their original amount and balance; item stock with its remaining layers; or each asset with its residual, life and `disposed` flag. `ledger` is the §5 result of the proposed ledger. `reconciliation` gives each control account's `detail` total, its `ledger` balance, `ledgerDifference = ledger - detail` and `ledgerMatches`. With an external balance it also gives `external`, `externalDifference = external - detail` and `externalMatches`. Optional properties are omitted when they do not apply. Lean proves the allocation, value-conservation and disposal properties listed as G24 to G26 in [guarantees.md](guarantees.md) for each lot, pool and disposal. Over whole event sequences it proves that every lot keeps tracking its consumption and that every asset's accumulated depreciation stays between zero and its cost less residual. It also proves G27: each control account's `ledger` balance equals its `detail` total, so `ledgerDifference` is zero and `ledgerMatches` is true in every result. The external fields compare the register with the caller's own ledger.

## 12. Exact expressions over ledger values

`calculateExpressions` evaluates postfix expressions with exact rational arithmetic. With a ledger, the expressions can name the trial balance and statements of one unit, so a value derived from the books is computed from Core's own results. Request: `{protocolVersion:1, operation:"calculateExpressions", expressions, ledger?}`. `ledger` is `{input, reporting, unit}`. It passes the §2 and §8 gates, and `unit` must be declared.

Each of at most 2000 expressions is `{id, tokens, rounding?}` with a unique id and at most 256 tokens. A token is `+`, `-`, `*`, `/`, `max` or `min`, a canonical integer string of at most 1024 characters (the §1 amount limit, so any amount Core returns can be passed back as a literal), or a value name of at most 256 characters. A literal is read like an amount, so its length is checked before its value. A token that starts with a digit, or with a sign followed by more characters, must be a canonical integer (`EXPRESSION_NUMBER`). Value names:

| Name | Value |
|---|---|
| `opening:`, `debit:`, `credit:`, `closing:` followed by an account id | That field of the account's trial-balance row in the unit |
| `revenue`, `expenses`, `netIncome` | The P&L totals |
| `assets`, `liabilities`, `equity`, `openingUnclosedIncome`, `totalEquity`, `cash` | The balance sheet totals; `cash` is `cashAndEquivalents` |
| `openingCash`, `operating`, `investing`, `financing`, `netChange` | The cash flow amounts |

Operators take the two values below them; `a b -` is `a - b` and `a b max` is the larger of the two. Division is exact. An expression must leave exactly one value (`EXPRESSION_STACK:<id>`), must not divide by zero (`DIVISION_BY_ZERO:<id>`) and may name only values of the supplied ledger (`UNKNOWN_VALUE:<id>:<name>`). Malformed tokens give `EXPRESSION_NUMBER:<id>` or `EXPRESSION_VALUE:<id>`, more than 256 tokens `LIMIT:<id>`, and a value whose numerator, denominator or rounded amount exceeds 1024 characters `LIMIT_RESULT:<id>`. Expression ids are unique (`DUPLICATE_EXPRESSION_ID`), and the ledger's unit must be declared (`EXPRESSION_UNIT`).

The result is `{values}` with one `{id, numerator, denominator}` per expression, in request order. The fraction is in lowest terms with a positive denominator, so an integer value has denominator `1`. With `rounding` (a §9 rule), the value is also rounded once at the rule's scale and returned as `amount` and `scale`. Lean proves that the postfix form of an expression tree evaluates to the tree's exact value (`evaluate_postfix`).

## 13. Worksheet views, entry totals and cost-volume-profit

These operations return bookkeeping views that applications would otherwise compute themselves. Every amount is calculated in Lean. Their request properties sit beside `protocolVersion` and `operation`, and amounts are signed minor-unit strings as in §1. Debit and credit columns are nonnegative: a signed balance `b` is shown as debit `b` when `b ≥ 0` and as credit `-b` otherwise.

**`calculateWorksheet`** takes `{input, reporting, adjustingEntries}`. `adjustingEntries` lists distinct ids of entries in `input` (`ADJUSTING_ENTRIES`). The ledger and reporting pass the §2 and §8 gates. The result is:

- `statements` and `ledger`: the §8 statements and the §5 trial balance of the whole ledger.
- `worksheets`, one per unit: `rows` with each account's unadjusted balance (the ledger without the adjusting entries) as `trialDebit`/`trialCredit`, the adjusting entries' gross turnover as `adjustmentDebit`/`adjustmentCredit` (debits and credits are not netted), and the adjusted balance in `incomeDebit`/`incomeCredit` for revenue and expense accounts or `positionDebit`/`positionCredit` otherwise. `profit` is income-statement credits minus debits of the adjusted balances. Because it uses balances, it equals the P&L `netIncome` plus `openingUnclosedIncome`, so the two agree when the opening has no unclosed income. `profitLine` shows it as an income-statement debit and a balance-sheet credit (reversed for a loss). `totals` sums each column, including the profit line in the last four. `trialBalance` sums the unit's opening, debit, credit and closing columns. `liabilitiesAndEquity` is the balance sheet's liabilities total plus total equity.
- `accountLedgers`: for each account and unit, `opening`, one line per entry that posts to it (a zero amount counts) with `debit`, `credit` and the running `balance`, and `closing`.
- `entryTotals`: each entry's `debit` and `credit` in each unit it uses, and whether they are `balanced`.

Lean proves that each row's trial balance plus adjustments equals its adjusted balance, that the totals of each column pair agree for a validated ledger, and that an account ledger ends at its opening plus its net movement. The worksheet columns and account ledgers are computed in one pass over the postings; `worksheetOf_eq` and `runningLines_entryTurnovers` prove that they equal the per-account definitions these theorems describe.

The per-unit `entryTotals` function has zero totals on an empty list, adds the totals of concatenated lists and complementary partitions, and preserves the totals under reordering. Lean proves that its debit and credit totals agree exactly when the signed posting total is zero in that unit. See G34 in [the guarantees](guarantees.md).

**`calculateEntryTotals`** takes `{units, entries}` with the §2 unit and entry shapes and returns `{totals, lines}`: `totals` in the `entryTotals` form, and `lines` with every posting, in entry and posting order, as `{entry, account, unit, debit, credit}` columns. Each line's columns are computed by `sides` from the posting's amount; Lean proves that they are nonnegative, differ by that amount and include a zero (`sides_spec`). The lines themselves, their string form and their pairing with the postings are checked by the Python suite, not proved. The entries need not balance, so an editor can show the totals of a draft; a host can pass other signed lists, such as a carry-forward, as an entry to show them as columns. Units must be declared and unique, and entry ids unique.

**`calculateCostVolumeProfit`** takes `{price, variableCost, fixedCost, maxQuantity, rounding}`. The amounts are canonical integer strings of at most 64 characters (`CVP_AMOUNT`), `maxQuantity` is a whole number from 0 to 100000 (`CVP_QUANTITY`) and `rounding` is a §9 rule. The result has `rows` for each quantity from 0 to `maxQuantity` with `quantity` (a JSON number), `sales = price × quantity`, `totalCost = fixedCost + variableCost × quantity` and `profit = sales - totalCost`. It also has `maxAmount`, the larger of sales and total cost at `maxQuantity`, and `ticks`, the five axis values `maxAmount × k / 4` for k from 0 to 4, rounded to whole units by the rule's mode. When price exceeds variable cost, `breakEven` gives `quantity`, which is `fixedCost / (price - variableCost)`, and its `sales`. Each is `{numerator, denominator, amount, scale}`: an exact fraction in lowest terms with a positive denominator, also rounded by `rounding`. A negative fixed cost gives a negative break-even quantity, outside the table. Lean proves that profit is contribution margin times quantity less fixed cost and that the exact profit at the break-even quantity is zero.
