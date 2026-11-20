# Release and independent verification plan

The project is currently an unreleased prototype. No hosted CI run, outside review, published package, attestation or signature is claimed.

## Evidence to publish with a release

1. A source revision, toolchain and dependency manifest, together with the exact specification and guarantee table for that revision.
2. A successful clean build, public theorem-axiom audit and protocol tests. Use an additional Lean proof checker when available for the pinned toolchain; do not label it executed until it is.
3. Native binaries only for platforms actually tested. Publish file hashes and a machine-readable release manifest linking each artifact to the source revision and protocol version.
4. Where hosting supports it, build provenance linking the artifact to its build workflow/source. Provenance establishes origin, not mathematical correctness.
5. A C# integration demonstration and independent-oracle/mutation tests that a user can repeat. External reviews and known limitations are recorded with their actual scope and date.

Consumers pin an immutable source revision or a released package/artifact plus digest, never a moving branch. The local sibling binary path is a development convenience; there is no released version to pin yet. Keep source available so users can build, inspect and maintain it without relying on an operating company or hosted calculation service.

## Documentation requirements

Keep numerical meanings, theorem statements, tested adapter behavior and unverified policy assumptions separately identified. A build badge is not an audit certificate. A complete reference-result comparison is not a proof of a third-party application's source or real-world bookkeeping completeness.

## Primary references

- [Lean: validating proofs, transitive assumptions and independent checkers](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)
- [Lean: C ABI boundary and initialization](https://lean-lang.org/doc/reference/latest/Run-Time-Code/Foreign-Function-Interface/)
- [GitHub: artifact attestations and their limits](https://docs.github.com/en/actions/concepts/security/artifact-attestations)
- [GitHub: immutable releases](https://docs.github.com/en/code-security/concepts/supply-chain-security/immutable-releases)
