# Qadiff Accounting Core

Jurisdiction-neutral accounting arithmetic in Lean 4, with an executable reference implementation, a result checker, and machine-checked properties. **Prototype 0.1.0; not a released or audited accounting product.**

[日本語ガイド](docs/README.ja.md) · [Specification](docs/SPEC.md) · [Guarantees and evidence](docs/guarantees.md) · [Architecture](docs/architecture.md) · [Policy hooks](docs/hooks.md) · [Release plan](docs/releasing.md)

## Calculation and checking demo

![Trial balance and financial statement calculation and checks in JSON v1 and C#](docs/media/calculate-and-check.gif)

[Watch the 30-second MP4](docs/media/calculate-and-check.mp4) · [日本語版](docs/README.ja.md#計算と検算のデモ)

The demo replays requests from the C# SDK through the Core executable. A one-yen edit to closing cash is flagged in both the trial balance and the cash flow summary. Try the [trial balance](examples/calculate.json), [mismatched trial balance](examples/check-wrong.json), and [financial statements](examples/calculate-statements.json) requests, or run the demo from the companion `qadiff-accounting-tools` repository.

```sh
dotnet run --project examples/CSharpDemo -- /absolute/path/to/accounting-core --statements
```

## Protocol and operations

Two consumption modes share one versioned contract:

1. Send an opening book and journal to `calculate`, and use the Lean result.
2. Calculate elsewhere (C#, Python, etc.), then send the **same input snapshot** and the candidate result to `check`.

For linked financial statements, use `calculateStatements` and `checkStatements` with explicit account and cash activity classifications. The three statements share the period's ledger and reconcile net income and closing cash. [Statement specification](docs/SPEC.md#8-linked-financial-statements)

Use `calculateRate` and `checkRate` for exact rate application with an explicit rounding mode and target scale. The result includes the rounded amount and its exact fraction before rounding. [Rate specification](docs/SPEC.md#9-exact-rate-application-and-rounding)

Use `calculateRegister` to value receivables, payables, FIFO or moving-average inventory, or fixed assets from ordered events. Core proposes their ledger in your accounts and reconciles each control account. [Register specification](docs/SPEC.md#11-subsidiary-registers)

Use `calculateExpressions` to evaluate exact formulas, optionally over a ledger's trial balance and statement values. [Expression specification](docs/SPEC.md#12-exact-expressions-over-ledger-values)

Use `calculateWorksheet` for the eight-column worksheet, account ledgers and trial-balance totals of a ledger. Use `calculateEntryTotals` for draft entry totals and `calculateCostVolumeProfit` for CVP tables. [View specification](docs/SPEC.md#13-worksheet-views-entry-totals-and-cost-volume-profit)

Use `calculateClosing` and `checkClosing` to transfer selected balances to a caller-supplied clearing account by unit, then open the next period from the nonzero post-closing balances. [Closing specification](docs/SPEC.md#10-closing-transfers-and-next-opening)

```mermaid
flowchart LR
  A[External app] -->|input| I[Lean calculate]
  I --> R[Account rows + carry-forward]
  B[External implementation] -->|candidate result + same input| V[Lean check]
  V --> O[valid / mismatch details]
  S[Explicit reference meaning] --> I
  S --> V
  S --> P[Lean proofs]
```

## Initial scope

Exact signed integer minor units, explicit unit scales, per-unit double-entry validation, per-account opening/debit/credit/closing rows, carry-forward, reversal algebra, and complete reference-result comparison. Identifiers are opaque strings: no prescribed chart of accounts or currency list.

This library does not decide recognition, valuation, impairment, provisions, tax, FX rates, account classification, or period selection. Balance does not establish compliance. It does not own a database or concurrency controls.

## Build and use

Install the toolchain from `lean-toolchain` using your normal Lean setup, then:

```sh
lake build
.lake/build/bin/accounting-core < examples/calculate.json
.lake/build/bin/accounting-core < examples/calculate-statements.json
.lake/build/bin/accounting-core < examples/calculate-rate.json
.lake/build/bin/accounting-core < examples/calculate-closing.json
lake exe core-tests
python3 scripts/check_proofs.py
python3 tests/test_protocol.py
python3 tests/test_statements.py
python3 tests/test_rates.py
python3 tests/test_closing.py
```

`check_proofs.py` runs the lake named by `LAKE` when it is set, and `lake` on PATH otherwise.

The optional schema-conformance check uses `jsonschema` from `requirements-dev.txt`:
`python3 tests/test_schema.py` in an environment with those development requirements installed.

One invocation reads one JSON request from stdin and writes one JSON response to stdout. The native executable needs its platform's normal runtime libraries; consumers do not invoke the theorem prover on every calculation. C ABI bindings are a possible later transport, not part of 0.1.0.

See [protocol schema](contracts/v1.schema.json) and [protocol details](docs/SPEC.md). C# adapters and application examples are maintained separately in `qadiff-accounting-tools`; this repository builds without that sibling.

[check.json](examples/check.json) is a matching result. [check-wrong.json](examples/check-wrong.json) changes debit/credit and closing/carry coherently so the candidate still balances and its row formulas still hold; `check` rejects it because it disagrees with the source journal.

## Verification claims

Lean checks the arithmetic, the trial balance of every validated ledger, the balance sheet identity, the effect of closing on the ledger, statement relationships, and rounding properties. The proof audit prints the transitive axioms of the public guarantee theorems. CI rejects proof warnings and restricts theorem dependencies to Lean's standard `propext`, `Classical.choice`, and `Quot.sound` axioms. [Ledger proofs](AccountingCore/Proofs.lean) · [Statements](AccountingCore/Statements.lean) · [Rounding](AccountingCore/Rate.lean) · [Audit](Audit.lean)

The checker recomputes the reference meaning. It is **not a second independently authored accounting algorithm**. Passing it establishes agreement for the supplied snapshot; it is not a universal proof of an arbitrary C# program. The [guarantee table](docs/guarantees.md) distinguishes proofs, executable checks and unimplemented proposals.

## Independence and licensing

Core contains no sales-tool source, secrets, telemetry or remote service dependency. It is intended for independent reuse under Apache-2.0. Source publication, signed releases, external reviews and registry publication have not yet happened; see the [release plan](docs/releasing.md).
