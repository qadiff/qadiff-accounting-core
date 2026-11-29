# Executed validation

Environment: macOS arm64. Local prototype 0.1.0. Entries through 2026-11-27 used Lean 4.35.0.

## 2026-11-29 · Lean 4.36.0

- `lake build`, `lake exe core-tests` and the standard-axiom audit for 105 theorems passed. Both `AccountingCore` and `AccountingCore.Protocol` passed a fresh kernel replay with `lake env leanchecker --fresh`.
- All Core Python suites passed, including schema conformance for 14 executable examples and 147 boundary cases with jsonschema 4.26.0. The C# protocol regression and the statements demo passed against the rebuilt Core with .NET SDK 10.0.404.

## 2026-11-27 · Entry aggregation and the differential accounting equation

- `lake build`, `lake exe core-tests`, and the standard-axiom audit of all 105 theorems passed. `lake env leanchecker --fresh` passed for both `AccountingCore` and `AccountingCore.Protocol`.
- The new Lean example groups two cash postings in JPY and projects sales and accumulated depreciation into the same entry's balance-sheet movements. The JPY totals include 35 cash, 28 assets, and 28 total equity from net income. The same entry's USD loan moves assets and liabilities by 100 each.
- All Core Python suites passed, including schema conformance with 14 examples and 147 boundary cases. The existing C# demo with `--statements` passed against the rebuilt Core.

## 2026-11-27 · Statements from a proved trial balance, and literal tokens in the schema

- With Core 87fe3a8, these all passed in 313 s as part of the companion project's `npm run verify:all` (Tools ba28e21, companion project b8aad26):
  - `lake build` and `lake exe core-tests`;
  - the standard-axiom audit for the 98 theorems in `Audit.lean`;
  - `lake env leanchecker --fresh` for `AccountingCore` and `AccountingCore.Protocol`;
  - all Python suites and the schema check (14 examples, 147 boundary cases);
  - the Tools builds with no warnings, the C# protocol regression and the demo, the typecheck, 28 unit tests and 475 Playwright tests.
- The call from the review no longer compiles. Given an empty ledger and a cash row of 1 as a `List Row`, `statementsFromRows` fails with a type mismatch, because it needs a `TrialBalance`. Before, the call gave assets 1, liabilities 0 and equity 0, and closing cash 1 after opening cash 0 and no change. Through `trialBalance`, the same ledger gives a balance sheet and a cash flow of zeros.
- Replaying every suite request (1333) against the binary of 26e3115 gave byte-for-byte the same responses. Unlike earlier replays, the three largest requests were sent to the reference binary too, since it already bounds JSON numbers.
- The schema and Core agree on the new token cases. Both refuse `01`, `+1`, `-0`, `3.5`, `1e3`, `-x` and `+` followed by a line break, and both accept `-12 3 -`. Without the pattern the check fails at `01`; with `.` in place of `[\s\S]` it fails at `+` followed by a line break. A further 37 tokens sent to both showed no difference: operators alone, signs before spaces and line breaks, non-ASCII digits, astral characters, names of 256 and 257 characters, and literals of 1024 and 1025 digits.
- In the companion project, the numeric grading test failed when the fixed amount in its fixture was changed to 141001.

## 2026-11-26 · Bounded JSON numbers and expression literals

- With Core b742d06, these all passed in 309 s as part of the companion project's `npm run verify:all` (Tools 71c80cf, companion project e2c1854). `LAKE` named a wrapper called `lake-4.35`, and no `lake` was on PATH. The wrapper's log shows that the build, `core-tests`, the axiom audit and both kernel replays used it:
  - `lake build` and `lake exe core-tests`;
  - the standard-axiom audit for the 101 theorems in `Audit.lean`;
  - `lake env leanchecker --fresh` for `AccountingCore` and `AccountingCore.Protocol`;
  - all Python suites and the schema check (14 examples, 139 boundary cases).
- New cases:
  - a number of 1024 characters and exponents of two digits are read as before;
  - 1025 characters, 4,000,000 digits, `1e100`, `1e-100`, `1e100000000` and a long number nested in arrays and objects return `LIMIT`;
  - an expression literal of 4,000,000 characters returns `EXPRESSION_NUMBER`.
- With each check removed in turn, a new case failed:
  - converting the literal before its length check (the suite timed out);
  - no number check;
  - no exponent bound;
  - a two-digit exponent refused;
  - a 1024-character number refused;
  - the audit looking up `lake` by name.
- Replaying every suite request (1326) against the binary before these changes (e76e23a) differed only in four new cases. Three more new cases were not sent to the old binary, which would need minutes or 319 MiB for them.
- Timings, before and after:
  - an expression literal of a million characters: 28 s, then 0.03 s;
  - `1e100000000`: 0.55 s and 319 MiB, then 0.02 s and `LIMIT`;
  - 4,000,000 copies of `1` in one array: 0.24 s, then 0.44 s;
  - 100,000 copies of `1e99`: 0.05 s, then 0.06 s, with 49 MiB both times.

## 2026-11-26 · Amount limit on every response and register openings first

- With Core 44b6f95, these all passed in 302 s as part of the companion project's `npm run verify:all` (Tools 11d3164, companion project 7234082):
  - `lake build` and `lake exe core-tests`;
  - the standard-axiom audit for the 101 theorems in `Audit.lean`, where `closeLedger_ok` gained one proof step for the transfer check;
  - `lake env leanchecker --fresh` for `AccountingCore` and `AccountingCore.Protocol`;
  - all Python suites and the schema check (14 examples, 139 boundary cases).
- New cases:
  - a worksheet whose loan runs to -10^1023 (1025 characters) while every row fits;
  - a closing transfer of 1025 characters in `calculateClosing` and `checkClosing`;
  - an expression ledger whose assets total 1025 characters;
  - `OPENING_ORDER` for every register type, including an opening after an issue that would exceed the stock, and the FIFO (10) and moving-average (55) costs with the opening first.
- With each of the four checks removed in turn, its new case failed.
- Replaying every suite request (1160) against the binary before these changes (9eb9449) differed only in the 13 requests of the new cases and in the `LIMIT_RESULT` messages of two existing worksheet and entry-totals cases.
- Warm timings at the documented limits (1000 entries, 20000 postings), before and after, gave identical responses:
  - `calculate`: 0.08 s and 0.08 s;
  - `calculateWorksheet`, with every entry adjusting and a 9.9 MB response: 0.18 s and 0.19 s;
  - `calculateEntryTotals`: 0.06 s and 0.06 s.

## 2026-11-25 · Posting columns

- `calculateEntryTotals` returns each posting as debit and credit columns, and `sides_spec` now also states that one of the two columns is zero.
- With Core a2ff076, these all passed as part of the companion project's `npm run verify:all`:
  - `lake build` and `lake exe core-tests`;
  - the standard-axiom audit for the 101 theorems in `Audit.lean`;
  - `lake env leanchecker --fresh` for `AccountingCore` and `AccountingCore.Protocol`;
  - all Python suites and the schema check.
- `tests/test_worksheets.py` compares every line with `sides` of its posting's amount, in entry and posting order, and checks the empty request.

## 2026-11-25 · One-pass ledger computations

- `lake build`, `lake exe core-tests`, the standard-axiom audit for the 101 theorems listed in `Audit.lean` and `lake env leanchecker --fresh` for `AccountingCore` and `AccountingCore.Protocol` passed. The new theorems prove the one-pass trial balance, worksheet columns, account ledgers and result check equal to their definitions, the worksheet operation's views equal to the reference views, and the hash-table building blocks equal to the list functions they replace.
- All Python suites and the schema check passed. Replaying every suite (1141 requests) against the binary before these changes differed only in the transfer-error unit recorded below. Large requests with openings over five units (1.5 MB trial balance, 5.8 MB worksheet, a closing) gave byte-identical responses.
- Warm timings at the documented limits (1000 entries, 20000 postings, 20000 accounts) on this machine, before and after: `calculate` 3.98 s and 0.08 s, `calculateStatements` 3.99 s and 0.08 s, `calculateWorksheet` with every entry adjusting 8.36 s and 0.19 s, the same over 100 units 8.92 s and 0.22 s, and 2000 expressions of 128 tokens over that ledger 4.05 s and 0.15 s. `check` with the candidate's rows and carry-forward reversed took 8.48 s and 0.13 s, and with one altered row 6.43 s and 0.14 s, with identical responses.

## 2026-11-25 · Proved register reconciliation

- `lake build`, `lake exe core-tests`, the standard-axiom audit for 87 public theorems and `lake env leanchecker --fresh` for `AccountingCore` and `AccountingCore.Protocol` passed. The eight new theorems cover each register's ledger reconciliation, the reconciliation values of `calculateRegister`, live inventory lots and the depreciation bound over event sequences, and reading a closing balance from the trial balance.
- All Python suites and the schema check passed. Replaying the register and protocol suites (451 requests) against the previous binary gave byte-identical responses.
- Registers of 1000 events (FIFO and moving-average inventory, receivables and fixed assets) took 0.02 to 0.04 s each and returned the same responses as before.

## 2026-11-25 · Proved cash flow reconciliation

- `lake build`, `lake exe core-tests`, the standard-axiom audit for 79 public theorems and `lake env leanchecker --fresh` for `AccountingCore` and `AccountingCore.Protocol` passed. The three new theorems state the reconciliation for `statementsFromRows`, `calculateStatements` and the rows that the protocol supplies.
- All Python suites and the schema check passed. The statement suite now pins the unit named when transfers fail to cancel (115 calls).
- Replaying the statement, worksheet, expression, protocol and closing suites (643 requests) against the previous binary gave byte-identical responses except one: a request whose transfer parts fail to cancel in two units now names JPY, the first in posting order, where the previous binary named USD.
- A `calculateStatements` request with 20000 postings, 10000 of them four-part cash allocations, took 0.10 s for one unit and 0.43 s over 100 units, the same as before. The responses were identical.

## 2026-11-25 · Expression literals up to 1024 characters

- `tests/test_expressions.py` passed 30 Core calls, including 1024-character positive and negative literals, a 100-digit sum and rejection of 1025-character literals. The schema agreed with the executable on 14 examples and 139 boundary cases, including a 300-digit literal with a trailing newline, which both reject.
- A 15.8 MB request of 120 expressions, each multiplying 64 random 1024-digit literals and dividing them back out, took 12.2 s on this machine. The same shape with 64-digit literals took 6.1 s at 15.5 MB. Both are below the 14.8 s adversarial value-name request measured earlier.

## 2026-11-25 · Review fixes for registers, expressions and worksheets

- An independent review timed `calculateWorksheet` at the documented limits: 1000 entries, 20000 postings and 20000 accounts took 71.5 s with all entries adjusting, and 194.6 s over 100 units. Building every view from the validated rows, with hash lookups for account kinds and adjusting ids, reduced these to 10.5 s and 10.0 s on this machine. Expressions naming 2000 × 128 values of a 20000-account ledger fell from 17.5 s to 4.6 s. The slowest adversarial expression request, with 1000-digit intermediate products, took 14.8 s.
- Event ids are unique within a register, and malformed register properties and expression tokens name their event or expression. Replaying the 1126 suite requests against the previous build changed only those error messages.
- 291 register, 27 expression and 309 worksheet calls passed, including duplicate events, limit results and a profit line with unclosed opening income. The other suites, the schema check and the standard-axiom audit for 76 theorems passed.

## 2026-11-25 · Worksheet views, entry totals and CVP

- The standard-axiom audit passed for 76 public theorems, including the worksheet, ledger, entry-total and CVP theorems. `lake env leanchecker --fresh` passed for both roots.
- `python3 tests/test_worksheets.py` passed 306 Core calls against an independent model. The calls covered the eight-column lesson figures from the browser tests, multi-unit ledgers with adjusting-only accounts, profit, loss and zero profit, 40 seeded random ledgers, draft entry totals, every CVP rounding mode and limit, and each rejection. The schema agreed with the executable on 14 examples and 135 boundary cases. The other suites passed unchanged.

## 2026-11-25 · Exact expressions

- The standard-axiom audit passed for 69 public theorems, including `evaluate_postfix`. `lake env leanchecker --fresh` passed for both roots.
- `python3 tests/test_expressions.py` passed 22 Core calls (23 after adding `max` and `min`). They covered every trial-balance and statement name of the published JPY example, 300 random postfix expressions against an independent Fraction evaluator, rounding in five modes against the rate model, and each rejection code. The schema agreed with the executable on 11 examples and 94 boundary cases. The other suites passed unchanged.

## 2026-11-25 · Subsidiary registers

- The standard-axiom audit passed for 68 public theorems, including allocation, pool, stock-value and disposal theorems. `lake env leanchecker --fresh` passed for `AccountingCore` and `AccountingCore.Protocol`.
- `python3 tests/test_registers.py` passed 287 Core calls against an independent Fraction oracle. The calls covered fixed receivable, inventory and asset cases from the browser tests, 40 seeded random registers of each type, every rejection code with its event id, and limits. The schema agreed with the executable on 10 examples and 87 boundary cases.
- The ledger, statement, rate and closing suites passed. Replaying their 510 requests against tag `202611250528` changed only the ten responses already recorded below.

## 2026-11-25 · Duplicate property rejection

- 160 ledger protocol calls passed, including repeated `operation`, `protocolVersion`, `units`, posting `amount` (plain and escaped) and candidate `carryForward` names. Before this change all of them were accepted with the last value.
- Replaying 510 suite requests against tag `202611250528` changed only those six rejections and the four equivalent rate fractions. Malformed-JSON messages were unchanged.

## 2026-11-25 · Equivalent fractions in the rate checker

- The standard-axiom audit passed for 54 public theorems. 207 rate calls passed, including reduced and expanded forms of the exact fraction, a different fraction and a negative denominator. The schema agreed with the executable on nine examples and 22 boundary cases. The ledger, statement and closing suites passed unchanged.

## 2026-11-25 · Trial balance, balance sheet and closing proofs

- Installed Lean 4.35.0 with elan. `lake build`, `lake exe core-tests`, the standard-axiom audit for 52 public theorems and `lake env leanchecker --fresh` for `AccountingCore` and `AccountingCore.Protocol` passed.
- The 18 new theorems cover trial-balance row coverage, per-unit zero closing totals, equal debit and credit turnover, balance-sheet balance, the zero balances after a close, and the rows that the protocol actually returns.
- The 152 ledger, 114 statement, 199 rate and 29 closing calls passed. All 494 responses were identical byte for byte to the executable at tag `202611250528` (`ab536de`). The six examples also matched.

## 2026-11-23 · Closing transfers

- `lake build`, `lake exe core-tests`, the standard-axiom audit for 34 public theorems and `lake env leanchecker --fresh AccountingCore` passed. The three closing theorems cover balance, cancellation and retention by unit.
- `python3 tests/test_closing.py` passed 29 native calls. It compared closing values with a separate balance computation, replayed the generated entry, re-opened the subsequent period and rejected altered candidates and invalid rules. It includes units with net profit, loss and net zero.
- 199 rate, 152 ledger and 114 statement calls passed. The schema agreed with the native executable on nine example requests and 22 boundary cases.

## 2026-11-23 · Exact rate application

| Check | Observed result |
|---|---|
| `lake build` and `lake exe core-tests` | Passed, including exact multiplication and negative ties. |
| Proof audit and fresh kernel replay | The standard-axiom audit passed for 31 public theorems, including 11 about rate rounding and checking. `lake env leanchecker --fresh AccountingCore` passed. |
| `python3 tests/test_rates.py` | 199 native calls passed against an independent Python `Fraction` model. Cases cover all five rounding modes, both signs, ties, target scales 0, 4 and 18, large amounts, direct rounding and changes to each candidate result field. |
| Ledger, statement and schema checks | 152 ledger calls, 114 statement calls, seven executable schema examples and 18 schema boundary cases passed. |

## 2026-11-22 · Gross turnover and ledger diagnostics

| Check | Observed result |
|---|---|
| `lake build`, `lake exe core-tests` | Passed, including a same-account test with debit, credit, zero and a posting in a different unit. |
| Proof audit and fresh kernel replay | All 20 public theorem assumptions passed the audit. `lake env leanchecker --fresh AccountingCore` passed. |
| Executable comparison with `ed62ad2` | 282 responses matched byte for byte. Both builds passed the updated 152 ledger calls, 114 statement calls and 16 schema examples and boundaries. The ledger calls cover independent signed balances and carry-forward for 40 generated books. |
| Test mutation checks | Isolated builds confirmed that the tests detect omitted carry-forward and diagnostics that merge the same account across units. |
| C# integration | The existing Tools demo passed its ledger and linked-statement checks against the refactored binary. |
| Local timing | For one synthetic 5,000-posting, 3,001-row book, the median elapsed time across six alternating runs per build was 0.397 s to 0.175 s for calculation and 0.454 s to 0.181 s for a check with one wrong closing amount. Timing includes local process and JSON overhead. |

## 2026-11-22 · Shared trial balance and test refactoring

| Check | Observed result |
|---|---|
| `lake build` and `lake exe core-tests` | Passed. Lean guards exercise direct statement calculation, projection from an existing ledger result and rejection of an unbalanced input. |
| Proof audit and fresh kernel replay | All 18 public theorem assumptions passed the audit. `lake env leanchecker --fresh AccountingCore` passed. |
| Executable comparison with `e3a4568` | Rebuilt both revisions. The 151 ledger requests, 114 financial-statement requests and 16 schema examples and boundaries produced 281 identical response payloads byte for byte. Both revisions passed the updated assertions. |
| Test mutation checks | Two isolated builds confirmed that the tests detect acceptance of an unknown cash posting and omission of opening balances from the combined 20,000-posting limit. |
| C# integration | The existing Tools demo passed its ledger and linked-statement checks against the refactored binary. |

## 2026-11-21 · Linked statements

| Check | Observed result |
|---|---|
| `lake build` and `lake exe core-tests` | Passed with the existing ledger and new statement modules. |
| Proof audit and fresh kernel replay | `python3 scripts/check_proofs.py` passed for 18 public theorems. `lake env leanchecker --fresh AccountingCore` passed. |
| `python3 tests/test_statements.py` | 114 native calls passed. Independently calculated totals for multiple units, splits and transfers, an empty unit, accruals, depreciation and the next period. Rejected invalid inputs and detected changes to lines, totals and statement links. |
| `python3 tests/test_protocol.py` | All 148 existing ledger protocol calls passed. |
| `python3 tests/test_schema.py` | Five executable example requests and 11 boundary cases passed, including calculating and checking a statement result against the v1 schema. |
| Tools integration | The Python CLI and typed C# SDK both calculated and checked statements against the native Core. The SDK's protocol regression and its original ledger demo also passed. |

## 2026-11-20 · Ledger and protocol refactoring

| Check | Observed result |
|---|---|
| `lake build` | Passed: library, public proofs/axiom output, native JSON executable and example-test executable |
| `lake exe core-tests` | Passed: exact totals, reference acceptance, missing/duplicate rows, carry omissions, permutation, reversal and unit separation |
| `python3 scripts/check_proofs.py` | Passed: 12 public theorem assumptions inspected; only standard Lean axioms |
| `lake env leanchecker --fresh AccountingCore` | Passed: replayed the imported/declared Core proof environment into a fresh kernel environment; this is **not** a separate external prover implementation |
| `python3 tests/test_protocol.py` | Passed: 148 native Core calls, 40 generated multi-unit books compared with an independent Python integer implementation, output mutations, carry-forward and rejection cases. A 4,100-account result could be checked in a request larger than 16 MiB; `calculate` still rejected a request above its limit. |
| `python3 tests/test_schema.py` | Draft 2020-12 schema validated with jsonschema 4.26.0. Three executable examples and 11 boundary cases agreed between the schema and the native executable. |
| Refactoring comparison | Compared the executable against commit `15279b5`. All 47 responses matched byte for byte across example requests, generated books, candidate mutations and malformed input. |
| .NET consumer | C# independently computed results accepted; altered/duplicated/missing results and an invalid policy proposal rejected; see Tools' validation record |
| Native linkage inspection | macOS binary linked only to system `libc++`/`libSystem`; no Lean dylib path required by this built artifact |

The test seed is fixed in the protocol test. All examples use synthetic data. Native outputs are produced by the same executable invoked by C# and the CLI.

## Not established by these checks

- No Linux/Windows executable has been built or run locally. The proposed hosted CI matrix has not run.
- No hosted CI, signed release, source attestation, registry package, external audit or external adopter is claimed.
- No universal theorem about the C# implementation or JSON/parser-schema correspondence is claimed.
- No database/API/E2E, posting concurrency, production recovery, jurisdictional compliance, source completeness or production throughput verification is performed by this project.
- Rounding allocation across multiple lines remains a proposal in the guarantee table.
