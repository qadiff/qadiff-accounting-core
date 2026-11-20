# Accounting Core

Canonical behavior: `docs/SPEC.md`. Guarantees and evidence: `docs/guarantees.md`. Protocol: `contracts/v1.schema.json`. Update them together with meaningful tests when behavior changes.

The pure model uses exact integer minor units and explicit unit definitions. Never mix units, infer account classifications, introduce regional tax/recognition policy, or perform database/network operations. Untrusted JSON is validated before computation or checking. The checker must reject missing, extra, duplicated, or numerically incorrect results.

No `sorry`, custom axioms, `native_decide`, unchecked proof bypasses, or external implementations of verified pure functions. List proof assumptions explicitly. Proofs describe Lean definitions; JSON, compilation, OS/runtime, database concurrency and human policy judgments have separate trust boundaries.

Hooks are external draft transformations followed by full validation. State the scope of every guarantee. Keep dependencies small, pin the Lean toolchain, and keep the project independently buildable. No ADRs, secrets, or real customer data.
