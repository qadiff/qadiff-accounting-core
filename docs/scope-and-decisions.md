# Scope and decisions

## 2026-12-13 Register movements with zero ledger amounts

- Keep every valued event in the register movements. Omit zero postings and emit a proposed entry with the event id whenever postings remain, so the proposed ledger meets the requirement for nonempty posting lists.

## 2026-12-13 Register opening balances

- Apply the nonnegative inventory amount rule to openings and receipts under both costing methods. Check an opening asset's elapsed periods against its own life after checking the overall range for elapsed periods.
- Check the error code and event id independently in the executable and the Python reference.

## 2026-12-09 Optional JSON fields and schema tests

- Parse an optional field after a single object lookup. An absent field uses the caller's default. A supplied value, including JSON null, must pass its field parser.
- Run boundary requests through both the schema and the executable. The shared assertion preserves raw JSON number spellings and allows different outcomes for rules that Core checks across records.

## 2026-12-09 Protocol dispatch and test references

- Select the v1 operation before applying the calculation request limit. The dispatch table distinguishes calculation from checking, and a known calculation reaches its handler only after the 16 MiB limit.
- Share the test-side exact Fraction rounding across rates, expressions, registers and cost-volume-profit. The oracle is based on the specification and uses Python's standard library. Fixed expected values still cover representative calculations.

## 2026-11-29 Lean toolchain update

- Pin Lean 4.36.0 so local builds and CI use the same compiler, Init and Std.

## 2026-11-29 README calculation and checking demo

- Show JSON v1 request excerpts alongside the corresponding C# SDK calls, using JPY figures and verdicts captured from running the companion example with Core. Use the same results in the English and Japanese versions. Keep the animated previews and MP4s in this repository and link them with relative paths.

## 2026-11-27 Entry aggregation and the differential accounting equation

- Prove the aggregation laws on the existing signed-minor-unit `entryTotals` function that the worksheet uses. Ledger validation establishes per-unit balance for every admitted entry. Draft totals also support unbalanced entries. [Pacioli aggregation laws](https://github.com/agpalindrome/pacioli/blob/main/Pacioli/Aggregation.lean)
- Use the statement projection with a zero opening and one entry to express that entry's classified movements. The proof composes the trial-balance closing-total theorem and the statement residual theorem. It uses the caller's classification and includes revenue and expenses in the change in total equity. [Pacioli differential accounting equation](https://github.com/agpalindrome/pacioli/blob/main/Pacioli/Classification.lean)

## 2026-11-27 Literal tokens in the expression schema

- State Core's literal rule in the schema as a pattern on the value-name branch, so the schema refuses the literal tokens that Core refuses and still accepts every value name that Core accepts. Operators need no case of their own: `+` and `-` alone are not literals.

## 2026-11-27 Statements from a proved trial balance

- Make the rows that statements are projected from carry their proof, instead of restoring the balance and reconciliation checks removed on 2026-11-25. With a check, a wrong call would still compile and fail only when it runs; with the type it cannot be written. The JSON operations already passed the trial balance, so their responses stay the same, and the protocol needs no theorems of its own for them.
- Parameterize the type by the ledger, `TrialBalance input`, and pass the ledger beside it. The call sites keep their shape, and the trial balance of one ledger cannot be passed with another.
- Leave the building blocks that take rows as they are, such as `presentStatements`, `worksheetViews`, `closingEntries`, `closingBalance` and `ledgerValues`. Their theorems describe what they return for the rows they are given, or for the trial balance, and the operations pass them only trial-balance rows.

## 2026-11-26 Bounded JSON numbers

- Bound each JSON number in Core's strict parser, where a number starts, and leave Lean's own parser to read it. The check looks ahead without consuming input, so Lean's grammar and error messages stay unchanged for every other request. A pre-scan of the raw text would have had to find strings and escapes itself.
- Allow 1024 characters, the amount limit, and two significant exponent digits. Every number in the protocol is a whole number of at most seven digits, so the bound rejects only spellings that no client writes. A number it allows takes little more memory than its text; four exponent digits had still allowed 547 MiB from 100,000 copies of `1e9999`. The exact spellings that §5 permits, such as `1.0` and `20e-1`, still work.
- Look at only the number's own characters, without copying them. A first version looked 1025 characters ahead of every number and made a request of a million short numbers fifteen times slower.
- Name the offset in the `LIMIT` message and keep the code first, as for the other `LIMIT` errors, rather than the `offset N:` prefix of a JSON syntax error.
- The C# adapters and the Web host build Core's requests themselves with small numbers, so nothing they send reaches the bound.

## 2026-11-26 Amount limit on every response and register openings first

- Check the amount limit once, on the response, instead of listing each operation's amounts by hand. The hand lists missed the running balances and the closing transfers. Every amount is a JSON string, so checking every string checks every amount, and identifiers and the other strings of a successful response are far shorter than the limit. A reference amount that the response does not show keeps its own check: the references of the check operations, which `checkClosing` gains for its transfers, and the statements behind an expression ledger.
- Reject an opening that follows an event of another kind in Core rather than only documenting the order. Openings are the balances at the start of the period, so a later one contradicts the request, and Core cannot detect the wrong cost afterwards: the reconciliation compares the ledger with the same events. The rule applies to every register type, as the Web's own check does. It runs before the events, so it is reported before an error in an earlier event.

## 2026-11-25 One-pass ledger computations

- Keep the list definitions (`specifiedRows`, `worksheetRowOf`, `ledgerLines`) as the reference meaning that the theorems and the checker use, and run one-pass versions proved equal to them. The proof replaces the earlier plan to compare an optimized implementation only by tests.
- Use the hash maps and hash sets of Lean's standard library and their proved lemmas, not a separate data structure. Their string hash is unseeded, so deliberately colliding account names can slow a request but cannot change its result; a local tool accepts this.
- State the worksheet operation's views as one function, `worksheetViews`, and prove it equal to the reference views for the checked rows, so the guarantee covers what the operation returns.

## 2026-11-25 Proved register reconciliation

- Prove the agreement between a register and its proposed ledger instead of only testing it. The proof relies on the existing account checks: the control accounts differ from each other and from every offset, opening offset, gain and loss account.
- Update a document, an item's layers or an asset at its first match. The duplicate checks make that match unique, so results are unchanged (argued from the checks and confirmed by replay, not proved), and the proofs need no uniqueness invariant.
- State the reconciliation theorem for `calculateRegister`, which validates the request, runs the events and reads the ledger balances, so the guarantee covers the values that the response encodes.
- Keep `ledgerDifference` and `ledgerMatches` in the result. They are now guaranteed. The external fields remain the comparison with the caller's own ledger.

## 2026-11-25 Proved cash flow reconciliation

- Prove the reconciliation from the allocation checks instead of checking it at run time. The checks already require each cash posting's parts to sum to its amount and transfer parts to cancel within each entry and unit; the proof shows that these imply the reconciliation for every unit, independently of the account classification and of whether the ledger balances.
- Report an unbalanced transfer for the first unit in posting order, so the error depends only on the request.

## 2026-11-25 Expression literal limit

- Let literal tokens use the 1024-character amount limit. Every amount Core accepts or returns can then be used in an expression, which hosts need in order to leave arithmetic to Core. Value names could already supply operands of this size, and the slowest literal request measured (12.2 s) stays below the 14.8 s measured earlier for value names.

## 2026-11-25 Review fixes

- Keep the worksheet theorems about `worksheetRows`, and build the executed views from the same validated rows, so the proofs describe what runs while the request stays well under the SDK's 30-second timeout.
- Treat a repeated register event id as an input error. Movements, drafts and error messages are keyed by event id.

## 2026-11-25 Bookkeeping views in Core

- Compute the views an application displays in Core: the eight-column worksheet, account ledgers with running balances, trial-balance totals, entry totals and CVP tables. Browser or host code then only formats and places values.
- Return a worksheet page's views from one request, so that they come from the same validated snapshot.
- Allow entry totals for unbalanced drafts, which a journal editor shows while the user types. Ledger operations still require balanced entries.

## 2026-11-25 Exact expressions

- Evaluate caller-written formulas in Lean with exact rationals instead of in each application. Let formulas name the ledger's own trial balance and statement values, so an answer derived from the books follows the books when they change.
- Keep the formula language minimal: integer literals, the four operations and named values. The formula's accounting meaning stays with its author.

## 2026-11-25 Subsidiary registers in Core

- Revise the 2026-11-23 decision that kept stock and depreciation calculations in callers. The register amounts are jurisdiction-neutral arithmetic once the caller has chosen the method, life, residual, rounding and accounts, so Core now computes them. The application still chooses those inputs, orders and dates the events, and checks its user interface's request shape.
- Run a whole register in one request. Dependent rounding steps such as moving-average pools and disposals would otherwise need one Core process per step.
- Keep every release as a cumulative rounded share. Successive issues or depreciation then add up exactly, and a lot or basis is fully released when its weight is used.

## 2026-11-25 Duplicate JSON properties

- Parse requests with Lean's JSON grammar and string decoding, but reject a repeated property name in any object. Another JSON reader could keep the first value where Lean kept the last, so an accounting request must not depend on the reader.

## 2026-11-25 Rate checker fractions

- Compare the candidate's exact fraction with the reference by cross-multiplication. An independent implementation need not reproduce Core's unreduced representation. Keep exact comparison of the rounded amount and scale.

## 2026-11-25 Proved trial balance and closing

- State the trial-balance invariants as theorems about `specifiedRows`: one row per posted key, zero closing totals and equal debit and credit turnover in each unit of a validated ledger.
- Derive the balance-sheet identity from those theorems for `statementsFromRows` and `calculateStatements`. Remove the executable balance-sheet check, which the theorem shows cannot fail. Remove `statementsFromLedger`: it projected caller-supplied rows that the theorem does not cover. Callers recompute with `calculateStatements`.
- Keep the cash-flow reconciliation as an executable check until the cash allocation rules are proved.
- Prove the effect of closing on the expanded ledger itself, not only on the generated transfer pairs. The theorems need the clearing account to be outside the selected accounts.
- Move the closing-rule checks from JSON parsing into `closeLedger`, which also recomputes the expanded ledger when there are no transfers. The checks keep their order, and the operation's result is then the object of the closing theorems.

## 2026-11-23 Closing transfers

- Add an explicit closing rule and calculation and check operations in protocol v1. Use one balanced entry with a transfer pair for each selected nonzero balance, within its declared unit.
- Validate the complete source and resulting ledgers. Expose the generated entry and post-closing rows and carry only. An application calculates final statements before the close and chooses when to start the next interval.
- Keep subsidiary transaction data, stock and depreciation policies, allowance targets, dates, and persistence in callers.
- Assign approval, permanent posting, closing and reopening permissions, period locking and history to the application that owns the ledger. Core supplies deterministic transfer calculations and candidate checking for the snapshot passed to it.

## 2026-11-23 Exact rates and rounding

- Add version 1 operations for applying and checking one exact rate. Keep source and target scales explicit. The operation produces the exact fraction and rounds once at the target scale.
- Model floor, ceiling, toward zero, away from zero and nearest with halfway cases away from zero. Prove exactness, directed intervals, tie behavior, negation and error bounds, and check the native binary against an independent Fraction model.
- The caller chooses the rate, groups of amounts and accounting policy. Keep the ledger interface on stated minor units.

## 2026-11-22 Gross turnover and ledger diagnostics

- Compute both sides of journal turnover in one traversal per account and unit. Keep the separate `debits` and `credits` functions and expose the closing identity with signed movement as `row_closing_eq_opening_add_net`.
- Index rows only for ledger mismatch diagnostics. The verdict still uses the proved permutation comparison. Diagnostic order follows the reference rows.
- Derive expected closing balances directly from signed postings in the Python oracle. Compare rows and carry-forward amounts for both the initial and empty following periods.

## 2026-11-22 Shared trial balance and focused rejection tests

- Use the trial-balance rows for statement projection and construct the ledger result separately. Keep the existing Lean entry point for callers that already have a ledger result.
- Count opening and journal postings together before checking their units, using their existing lists. Use the same bounded readers for ledger and statement fields.
- Design each rejection fixture to isolate its intended validation rule. Check diagnostic results and use independent expected totals for statement comparisons.

## 2026-11-21 Linked financial statements

- Introduce `calculateStatements` and `checkStatements` as additive v1 operations that reuse validated ledger rows. Require caller-defined account classes and cash allocations so Core can generate each declared unit's three statements from one snapshot.
- Carry opening unclosed earnings and current period profit into reported equity. Applications supply a snapshot before that period's income transfers and retain responsibility for posting those transfers.
- Reconcile period cash from the ledger to the three signed activity totals. Allow split cash postings and omit internal transfers only after they cancel within an entry and unit. Keep currency translation and presentation policy with the application.

## 2026-11-20 Reference calculation and test organization

- Share journal preparation between key discovery and row construction. Keep exact per-key arithmetic, result ordering and the existing proof statements.
- Use one subprocess harness for protocol and schema checks. Keep the independent Python oracle in the protocol tests.

## 2026-11-20 Protocol bounds and checking

- Keep the 16 MiB limit for `calculate` requests and allow 256 MiB for `check` requests so the source and full candidate fit in a compact envelope. Both operations keep the same snapshot, identifier and amount bounds.
- Use exact whole JSON numbers for protocol version and unit scale. Require canonical integer strings for amounts and explicitly define the ASCII whitespace excluded at identifier edges.
- Reuse the computed reference for wire amount validation, result serialization or checking. The proof scope remains the pure result comparison; executable tests cover the schema and transport boundaries.

## 2026-11-14: independent Core and Tools

- Create three local repositories under one parent workspace. Core has no dependency on Sales or Tools. No remote repository/publication is performed yet.
- Core owns jurisdiction-neutral arithmetic, reference computation, result checking, proofs and the wire contract. Tools owns CLI/.NET adapters, policy integration and future accounting applications.
- Choose explicit unit definitions and arbitrary-precision signed integer minor units. Support opaque world currency/unit/account identifiers without a built-in national chart.
- Use a local JSON process boundary first. This exercises actual distribution without committing to Lean's evolving C ABI. Native/in-process bindings remain optional future transports.
- Use reference recomputation for result checking and document the shared reference meaning. Do not market it as an independently implemented second algorithm.
- Keep policy hooks outside Core; validate complete proposals. Preserve before/proposed images in the Tools API. Application posting/audit/authorization remain application responsibilities.
- Pin Lean 4.35.0 and start without Mathlib or third-party Lean packages. Initial Tools target is .NET 10 with no external NuGet dependencies.
- Apache-2.0 is the intended reusable-source license. Public release still requires the source revision, release artifacts and provenance to be concretely prepared.
- Do not add Japanese tax/recognition logic or a full accounting app to the first arithmetic release. Future common closing/rounding features have separate proposed guarantees.
