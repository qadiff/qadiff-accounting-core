# Executed validation

Environment: macOS arm64, Lean 4.35.0. Local prototype 0.1.0.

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
- No database/API/E2E, posting concurrency, production recovery, jurisdictional compliance, source completeness or throughput verification is performed by this project.
- Generic closing-transfer and rounding-allocation extensions remain proposals in the guarantee table.
