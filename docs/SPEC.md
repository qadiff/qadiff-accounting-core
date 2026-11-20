# Accounting Core specification v1

Status: initial implemented protocol, prototype 0.1.0. This is a mathematical accounting substrate, not a GAAP/tax implementation. The guarantee-to-evidence mapping is [guarantees.md](guarantees.md).

## 1. Units and amounts

A request explicitly defines `units = [{id, scale}]`. An amount `n` means `n × 10^(-scale)` units. Unit ids are opaque, case-sensitive strings, not an ISO-4217 validator. `USD` with scale 2 interprets `125` as USD 1.25. Other currencies and non-currency units use the same arithmetic.

Each unit id has exactly one definition in the snapshot. Every posting refers to a defined unit. Core performs no conversion or scale inference. Two different units never balance each other, even if their integer amounts cancel.

All amounts are signed Lean `Int` values, serialized as canonical base-10 **strings**. Positive is debit; negative is credit; zero is allowed. Strings avoid JavaScript/JSON-number precision loss and locale-dependent decimal parsing. No floats or rounding occur in the model.

The transport accepts at most 1024 characters per amount and scales with exact integer values from 0 to 18. Both operations reject a snapshot with `LIMIT_RESULT` if a reference amount would exceed 1024 characters. Successful outputs fit the same amount representation used by the checker and the next-period opening parser. `Int` arithmetic is exact within this supported input domain. Identifiers have 1..128 characters. Space, tab, line feed, vertical tab, form feed and carriage return are forbidden at either edge. Core preserves the exact spelling and case.

## 2. Input snapshot

The input consists of `units`, `opening`, and `entries`.

- `opening` contains at most one signed amount for each `(account, unit)` pair. Empty opening is allowed.
- Each entry has an opaque unique `id` and a nonempty list of postings. Multiple postings to the same account are allowed and retain their gross debit/credit contributions.
- Opening totals and **each individual entry** total zero separately in every declared unit.
- Entry ids are unique within this request. Core keeps no cross-request deduplication database.
- Every amount and identifier must parse before either operation is evaluated.

A snapshot has at most 100 units, 1000 entries and 20000 total postings including opening. An empty book with declared units is valid. Unknown properties and missing properties are rejected. JSON object properties should have unique names; duplicate JSON object-name rejection is not currently a guarantee of the parser.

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

The result has exactly one row `{account, unit, opening, debit, credit, closing}` for every such key, including zero-closing rows. Debit and credit are nonnegative magnitudes. Opening is not counted again as period turnover.

`carryForward` contains exactly one `{account, unit, amount}` for every **nonzero** closing balance, with `amount = E(k)`. The caller may use it as the next snapshot's opening **with the same unit definitions and account identities**. Core has no cross-request registry and cannot detect a caller reinterpreting the same unit id with a different scale in a later snapshot. Zero rows may therefore disappear from a subsequent empty period's report while monetary balances are preserved.

Output order is deterministic for the same input order, but is not a semantic guarantee across reordered inputs or versions. Consumers should compare by key. `check` ignores result-array order while retaining exact multiplicity.

## 4. Reversal

`reversePostings` preserves each key and negates each amount. Original plus full reversal has zero net change for every key, and reversal twice returns the original posting list. This says nothing about whether a correction was authorized, when it should be recognized, or which transaction id it should use. The function is exported to Lean consumers; 0.1.0's JSON operations remain `calculate` and `check`.

## 5. The two operations

Request envelopes:

```json
{"protocolVersion":1,"operation":"calculate","input":{"units":[{"id":"JPY","scale":0}],"opening":[],"entries":[]}}
```

```json
{"protocolVersion":1,"operation":"check","input":{"units":[{"id":"JPY","scale":0}],"opening":[],"entries":[]},"result":{"rows":[],"carryForward":[]}}
```

`calculate` returns `{protocolVersion:1, ok:true, result}`. `check` returns `{protocolVersion:1, ok:true, valid, errors}`. Both validate the complete source input first. Invalid JSON, invalid domains and unsupported protocol versions return `{protocolVersion:1, ok:false, error}`.

The `protocolVersion` and `scale` fields use exact JSON numeric values. For example, `1.0` represents protocol version 1 and `20e-1` represents scale 2. Amounts still require the canonical integer strings defined in §1.

Requests use UTF-8. A `calculate` request is limited to 16 MiB and a `check` request to 256 MiB. The second limit allows the original input JSON and the full compact result from `calculate` in one request. Each result array has at most 20000 items, with bounded identifiers and amounts. The executable caps the buffered input before decoding, and the parsed request uses memory in addition to those bytes. The byte ceilings also apply when using pretty printing or extra escapes.

`ResultCorrect(input, result)` means row and carry-forward lists are permutations of their complete reference lists. Thus missing, extra, duplicate or incorrect rows fail even when global totals still balance. Changing gross debit and credit by the same amount also fails. The soundness and completeness theorems apply to the pure `checkResult` predicate. The wire checker runs the same comparison on the reference result computed during input validation, after the request and candidate have passed the wire bounds.

The wire process exits successfully after emitting a handled rejection: `ok:false`, `valid:false` and process failure have different meanings. Callers must inspect the JSON envelope, not just exit code. An OS error/crash/timeout never counts as a pass. Error strings are diagnostics, not a stable structured error enumeration in v1.

## 6. Trust boundaries

The pure functions and declared theorems are Lean-checked. Parser/schema correspondence, actual request validation, native compilation, serialization, subprocess transport and the host runtime are additional trusted/experimentally tested parts. The Lean compiler and runtime have not been independently verified by this project.

A C# result that passes this checker is correct **for the provided input snapshot**, under this specification. The C# source program has not thereby been proved correct for all inputs, nor has Core established that the input reflects real transactions.

## 7. Extension boundary

Jurisdictional recognition/measurement policies propose or replace **draft** entries outside Core. Their complete resulting snapshot must be validated again. A posted record is corrected by the consuming application's authorized reversal/new-entry process. Core has no authoritative posted ledger and cannot enforce historical immutability or permissions by itself. See [hooks.md](hooks.md).

Changing account ids without changing amounts can remain perfectly balanced. Choosing the right account, estimating a provision, tax treatment and GAAP compliance require policy-specific evidence and validation outside the arithmetic.
