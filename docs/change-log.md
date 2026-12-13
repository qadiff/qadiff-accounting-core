# Change log

## Register movements with zero ledger amounts — 2026-12-13

- Document that register events with only zero postings appear in `movements` and produce no proposed entry. Cover a zero-cost FIFO issue and a zero-depreciation event in the executable tests.

## Register opening validation in the Python reference — 2026-12-13

- Clarify the specification and match Core's existing validation for negative opening inventory amounts and elapsed periods beyond an opening asset's life. Add rejection cases that exercise both the executable and the independent Python reference.

## Optional JSON parsing and schema test assertions — 2026-12-09

- Reuse the optional-field reader for an expression ledger and a register's external balances.
- Share schema and executable assertions across the boundary cases. Cover explicit JSON null for both optional fields alongside the cases where the fields are absent.
- Lean build, axiom audit, fresh kernel checks and executable suites passed, including 149 schema boundary cases. Compared 32 examples and optional-field variants against the saved executable and obtained identical responses.

## Protocol dispatch and rounding references — 2026-12-09

- Centralize v1 operation dispatch and the calculation request limit. Exercise the limit and validation precedence for every calculation and checker operation.
- Share the exact Fraction rounding oracle across four executable suites and compare expression amounts directly with that oracle.
- The executable suites, JSON Schema checks, axiom audit and fresh kernel checks passed. Before-and-after binaries returned byte-identical responses for 80 requests covering the examples, validation errors and the 16 MiB boundary.

## Lean toolchain update — 2026-11-29

- Update Lean and its bundled Init and Std libraries from 4.35.0 to 4.36.0.

## README calculation and checking demo — 2026-11-29

- Add a 30-second demo of trial-balance and financial-statement calculation and checking with the Core JSON protocol and C# SDK.
- Add a Japanese version in the Japanese guide and link to it from the English README.
- Replay six captured SDK requests through Core and confirm matching responses, including both successful checks and the two one-yen mismatches.

## Entry aggregation and the differential accounting equation — 2026-11-27

- Prove the per-unit empty-list, concatenation, permutation and complementary-partition laws for `entryTotals`, and prove that equal debit and credit totals are equivalent to a zero signed posting total.
- Add `entryBalanceSheetChange` and prove its residual equals the signed posting total in the selected unit. An entry that balances in that unit moves assets by the same amount as liabilities plus total equity, including the entry's net income.

## Literal tokens in the expression schema — 2026-11-27

- The schema's `expressionToken` refuses a token that starts with a digit, or with a sign followed by more characters, unless it is an amount, as Core does with `EXPRESSION_NUMBER`. Before, `01`, `+1`, `-0`, `3.5` and `+` followed by a line break passed the schema and failed in Core.

## Statements only from a proved trial balance — 2026-11-27

- `statementsFromRows` takes a `TrialBalance` instead of a list of rows. Its fields prove that the rows are `specifiedRows` of a ledger that passed `validateLedger`, and `trialBalance` computes one in one pass.
  - Before, a Lean caller could pass rows that the ledger did not contain. An empty ledger with a cash row of 1 gave assets 1, liabilities 0 and equity 0, and a cash flow from 0 to 1 with no change. That call no longer compiles.
  - `statementsFromRows_balanced` and `statementsFromRows_reconciled` now hold for every call without assumptions. `Protocol.checked_statements_balanced`, `Protocol.checked_statements_reconciled` and `Protocol.checkedRows_ok` are removed, so 98 theorems are audited.
  - The protocol's admission `checkedRows` becomes `checkedTrialBalance` and returns the same rows with their proof. `calculateStatements` uses the one-pass trial balance, which `indexedRows_eq` proves equal to `specifiedRows`.
  - JSON requests and responses are unchanged.

## Bounded JSON numbers and expression literals — 2026-11-26

- Reject a JSON number with more than 1024 characters, or with an exponent of more than two digits, with `LIMIT` before reading it. Lean's JSON parser reads a number in time quadratic in its digits and builds `10 ^ exponent`.
  - A 300,000-digit number took 2.4 s. By extrapolation, a request up to 256 MiB could keep Core busy for weeks before any check.
  - The 11-character `1e100000000` used 319 MiB, ten times more per added exponent digit. Even `1e9999` costs 4 KB, so 100,000 copies of it took 547 MiB.
  - Usual spellings such as `1.0` and `20e-1` are read as before. Checking each number adds about 50 ns.
- Read expression literals as amounts, so the 1024-character limit is checked before the conversion. A literal of a million characters took 28 s before its rejection. Results and error codes are unchanged.
- `scripts/check_proofs.py` runs the lake named by `LAKE` when it is set, and `lake` on PATH otherwise. The axiom audit thus uses the toolchain that built Core, also when `LAKE` names a wrapper with another file name.

## Amount limit on every response and register openings first — 2026-11-26

- Check every string of a successful response against the 1024-character amount limit before answering, and return `LIMIT_RESULT` instead. An account ledger's running balance and a closing transfer could need 1025 characters while every row fitted, so `calculateWorksheet` and `calculateClosing` returned amounts that Core refuses as input, and `checkClosing` could not check `calculateClosing`'s own result. The worksheet's and entry totals' own output checks are removed; only their `LIMIT_RESULT` messages change.
- Closing checks its transfers after the expanded ledger, so `checkClosing` rejects such a snapshot with `LIMIT_RESULT` before reading the candidate, as `calculateClosing` does. Other error orders are unchanged.
- `calculateExpressions` checks the statements of its ledger against the limit, as `calculateStatements` does and §12 states. It had evaluated expressions over statement totals of 1025 characters.
- `calculateRegister` rejects an opening that follows an event of another kind with `OPENING_ORDER:<id>`, for every register type, before any event runs. FIFO and moving average had costed a later opening as newer stock, and the reconciliation still matched.

## Posting columns — 2026-11-25

- `calculateEntryTotals` also returns each posting as debit and credit columns (`lines`), so applications show signed amounts, such as closing entries and the next opening, in columns without splitting the sign themselves.

## One-pass ledger computations — 2026-11-25

- Compute the trial balance, the worksheet columns and the account ledgers in one pass with hash tables (formerly proposal P03), and prove each equal to its reference definition. Every existing theorem therefore describes the computed results. Duplicate checks use a one-pass `distinct`, proved equal to the earlier `eraseDups` test (`distinct_eq`). The result checker counts each list's elements in one pass (`isPerm_iff`), and closing looks up the selected accounts in a hash set; the existing closing theorems are proved about that lookup.
- At the documented limits `calculate` and `calculateStatements` fall from about 4 s to 0.08 s, `calculateWorksheet` from 8.4 s to 0.19 s (8.9 s to 0.22 s over 100 units), expressions over such a ledger from 4.1 s to 0.15 s, and `check` of a reordered candidate from 8.5 s to 0.13 s. Results are unchanged.

## Proved register reconciliation — 2026-11-25

- Prove that each register reconciles with the ledger Core proposes for it. The control account's balance equals the open documents' signed total, the remaining layers' value, or the assets' gross cost and accumulated depreciation, so `ledgerMatches` is always true.
- Prove over whole event sequences that every inventory lot keeps tracking its consumption and that every asset's accumulated depreciation stays between zero and its cost less residual.
- Run each register as a fold over one step per event, and check the rules across events and accounts after parsing. The duplicate checks make every updated record unique, so results, error codes and their order are unchanged; a byte-identical replay of the register and protocol suites (451 requests) confirmed this.

## Proved cash flow reconciliation — 2026-11-25

- Prove that every cash flow summary that `calculateStatements`, `calculateWorksheet` and expression ledgers return, and that `checkStatements` uses as its reference, reconciles: opening cash plus the activity net change equals closing cash. Remove the `CASH_FLOW_UNRECONCILED` runtime check, which the proof shows cannot fail.
- Collect cash allocations in a form the proof describes. Error codes and their order are unchanged. When the transfer parts of several units in one entry fail to cancel, the error names the first of those units in posting order instead of an order that depended on hashing.

## Expression literals at the amount limit — 2026-11-25

- Accept expression number literals of up to 1024 characters, the §1 amount limit, instead of 64. A host can pass any amount Core returned, such as a rounded rate result, back into an expression.

## View totals for presentation — 2026-11-25

- Add each unit's `liabilitiesAndEquity` to `calculateWorksheet` and five axis `ticks` to `calculateCostVolumeProfit`, so applications display these values instead of computing them.

## Review fixes — 2026-11-25

- Build worksheet views from the validated trial-balance rows with hash lookups, so a worksheet at the documented limits takes about 10 s instead of over a minute. Look up expression values in a map.
- Reject duplicate register event ids and name the event or expression in parse and result-limit errors.
- State the scope of the register theorems per pool, step or split. Document that the worksheet profit includes unclosed opening income, and list every error code.

## Expression maximum and minimum — 2026-11-25

- Add the `max` and `min` operators to `calculateExpressions`, so increases and releases can be split from a signed difference in Core.

## Worksheet views, entry totals and cost-volume-profit — 2026-11-25

- Add `calculateWorksheet`, which returns statements, trial balance and totals, the eight-column worksheet with its profit line and column totals, account ledgers with running balances and entry totals in one request.
- Add `calculateEntryTotals` for unbalanced drafts and `calculateCostVolumeProfit` for CVP tables and exact break-even points.
- Prove the worksheet row and column identities, account-ledger end balances, entry totals and the CVP identities.

## Exact expressions over ledger values — 2026-11-25

- Add `calculateExpressions`: exact rational postfix expressions that may name one unit's trial balance and statement values, with optional rounding. Prove that postfix evaluation computes the exact value of the expression tree.

## Subsidiary registers in Core — 2026-11-25

- Add `calculateRegister` for receivables, payables, inventory (FIFO and moving average) and fixed assets. Core values the events, proposes the ledger in the caller's accounts and reconciles each control account with that ledger and with supplied external balances.
- Add cumulative-rounding allocation (formerly proposal P02). Prove that it preserves the total, that lot and depreciation releases follow it, that stock value is conserved, and that disposals keep residual floors.

## Duplicate property rejection — 2026-11-25

- Reject a repeated property name in any JSON object with `DUPLICATE_PROPERTY`. Lean's parser kept the last value, so a request could carry two operations or two amounts and run with one of them.

## Equivalent exact fractions in the rate checker — 2026-11-25

- Accept any positive-denominator form of the exact fraction in `checkRate`, such as a reduced fraction, while the rounded amount and scale must still match exactly.
- Prove that the reference denominator is positive and that every accepted fraction denotes the same value.

## Trial balance and closing proofs — 2026-11-25

- Prove that each key has exactly one trial-balance row and that a validated ledger's units have zero closing totals and equal debit and credit turnover.
- Prove that every balance sheet from a validated ledger balances, and remove the unreachable executable balance check. Remove `statementsFromLedger`, which accepted unchecked rows.
- Prove that a close leaves zero balances on the selected accounts, moves their totals to the clearing account and carries none of them forward, when the clearing account is not selected. The closing operation enforces that condition and returns the proved ledger.
- State the protocol paths as theorems: the checked rows are the validated reference rows, and the closing operation's rows are those of the expanded ledger.

## Closing transfers — 2026-11-23

- Add `calculateClosing` and `checkClosing` with caller-defined source and clearing accounts.
- Prove balance, cancellation and retention per unit for the generated posting pairs. Test native posting replay and re-opening from the carried balances.
- Document the consuming application's responsibility for approval, posting and period state.

## Exact rates and rounding — 2026-11-23

- Add `calculateRate` and `checkRate` with canonical exact fractions, scales from 0 to 18 and five explicit rounding modes.
- Prove rounding bounds, exactness, sign reflection, halfway behavior, scale preservation and the rate checker's exact comparison.
- Add the rate JSON example and native, schema and independent Fraction tests.

## Turnover and ledger checker refactoring — 2026-11-22

- Compute gross debit and credit together for each key and derive closing from those totals. Prove agreement with the posting sums and with opening plus signed movement.
- Group candidate rows by account and unit for mismatch diagnostics, while preserving the reference report's diagnostic order.
- Check the full calculated result against independent signed sums. Exercise mixed-sign openings, compound journals and incorrect carry-forward amounts.

## Refactoring — 2026-11-22

- Share validated trial-balance rows between ledger and statement operations. Build carry-forward records only when producing or checking a ledger result.
- Reuse wire field readers and validate ledger counts and units directly on the opening and entry lists.
- Check the specific causes of rejected requests and the diagnostics for statement mismatches. Exercise the combined posting limit and the public Lean statement entry point.

## Linked financial statements — 2026-11-21

- Generate account-level P&L and balance sheet sections and a cash activity summary from the same validated snapshot. Link period income to equity and closing cash to the balance sheet.
- Add complete statement comparison, cash allocation and transfer validation, and Lean proofs of the statement relationships.
- Add a versioned request schema, executable multi-unit example and regression cases for allocation, accruals, adjustments, rollover and mismatched results.

## Refactoring — 2026-11-20

- Reuse the flattened journal across report rows and compute each opening balance once per row.
- Share the v1 response envelope and the subprocess harness used for protocol and schema tests.

## 0.1.0 working tree — 2026-11-20

- Separate request byte limits for `calculate` and `check` and bound the native input reader.
- Align exact JSON numeric values and end-of-string checks with the v1 schema.
- Reuse one reference result per request and cover a calculation/check round trip over the former request limit.

## 0.1.0 working tree — 2026-11-14

- Initialized a standalone local Git repository; no commits, remote or releases yet.
- Added exact unit-separated reference calculation and a result checker that compares full rows/carry, including multiplicity.
- Added arithmetic, reversal and checker theorems, proof-axiom audit, executable protocol and meaningful differential/mutation tests.
- Added an explicit guarantee table, trust boundary, policy hook boundary and versioned input schema.
- Added English canonical docs and a Japanese entry guide, with architecture, sequence and extension diagrams.
