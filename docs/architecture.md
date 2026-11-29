# Architecture and two consumption modes

## Repository dependencies

```mermaid
flowchart BT
  S[Sales app: existing CRM] -. future versioned dependency .-> C
  A[Accounting Tools: CLI / SDK / future apps] --> C[Accounting Core: Lean package + JSON binary]
  J[Japan policy adapter] --> A
  O[Other jurisdiction / company policy] --> A
  C --> L[Lean 4.36.0 Init / Std]
```

Core imports no application source or policy modules. Tools refers to a Core binary path during local development, not a project/source reference. Released consumers must pin a Core revision and artifact digest; the development sibling path is not a release dependency contract.

## Mode A: use the implementation

```mermaid
sequenceDiagram
  participant App as C# application
  participant SDK as Tools SDK
  participant Core as Core calculate
  App->>SDK: explicit input snapshot
  SDK->>Core: JSON stdin
  Core->>Core: parse and validate all units/entries
  Core->>Core: exact reference calculation
  Core-->>SDK: result or rejection
  SDK-->>App: typed result or exception
```

## Mode B: check another implementation

```mermaid
sequenceDiagram
  participant App as C# implementation
  participant Check as Core check
  App->>App: compute candidate result
  App->>Check: same input snapshot + candidate
  Check->>Check: validate source input
  Check->>Check: recompute explicit reference meaning
  Check->>Check: compare complete rows and carry as permutations
  Check-->>App: valid / mismatch details
```

The checker is a verified reference-result predicate, not an algorithmically independent second engine. It is especially useful as an oracle in property-based and differential testing. Repeating agreement on test cases is not a source-code equivalence proof.

## Linked statements

`calculateStatements` projects the same trial balance as `calculate`, along with the caller's account and cash activity classifications. `checkStatements` recomputes this projection before comparing all lines and totals.

```mermaid
flowchart LR
  I[Opening balances and period journal] --> T[Validated trial balance]
  A[Caller account classes] --> T
  T --> PL[P&L]
  T --> BS[Balance sheet]
  PL -->|Period net income| BS
  I --> CF[Cash flow summary]
  C[Caller cash posting allocations] --> CF
  BS <-->|Closing cash reconciles| CF
```

## Proof and execution boundary

```mermaid
flowchart LR
  X[Untrusted JSON] --> V[Parser + executable input validation]
  V --> M[Pure Model.lean definitions]
  M --> R[Result]
  P[Proofs.lean + audited axioms] -. establishes stated properties .-> M
  M --> N[Native compiler + runtime]
  N --> W[Wire response]
```

Theorems do not automatically verify parsing, native code generation, transport, a database, concurrent posting, or human account selection. Those have explicit implementation tests or belong to consuming applications. No server, background fleet or extra database is required by this topology.
