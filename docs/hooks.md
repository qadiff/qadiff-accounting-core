# Policy hooks: extension without weakening arithmetic

Hooks live in Tools or the consuming application. Core accepts plain data and never loads policy code. A hook can add a balancing adjustment or replace an unposted draft's account/amount choices; **the whole resulting snapshot goes through Core again**.

```mermaid
flowchart LR
  B[Original draft snapshot] --> H[Policy hook\nid + version + external evidence]
  H --> P[Proposed draft entries]
  P --> V[Core input validation]
  V -->|valid| C[Calculate / check]
  V -->|invalid| R[Reject proposal]
  B -. retained before-image .-> A[Caller review and audit]
  P -. proposed after-image .-> A
```

## Responsibilities

| Owner | Responsibility |
|---|---|
| Core | Unit separation, admission checks, exact account totals, complete result comparison |
| Policy adapter | Effective accounting standard/version, account mapping, recognition/measurement decisions, estimates, evidence references, proposed entries |
| Consuming application | Draft/posted lifecycle, authorization, approval, audit persistence, idempotency, period locks, concurrent writes |

The initial .NET seam is `IDraftJournalPolicy` in `qadiff-accounting-tools`. It receives a copy of draft entries and returns proposed entries. `CalculateDraftAsync` retains a separate before-image, captures the policy id/version, keeps the original unit definitions/opening, and invokes Core on the complete proposal. It returns before/proposed/result for the caller to review and save. It does not silently post or persist anything.

The interface is for trusted application code, not a sandbox for arbitrary uploaded scripts. Its id/version are metadata, not independent attestations of the policy author's identity or legal accuracy.

## Changes to posted history

Once the application has posted an entry, a policy does not get authority to rewrite it. The app records an authorized reversal and a new entry with a reference to the correction. Core is stateless and does not independently know whether submitted data was previously posted; enforcement belongs to the app's persistence boundary.

## Example: Japanese adapter

A Japan-specific adapter may decide an amortization period, estimate a provision, or choose tax-related accounts, using the relevant standard, effective date and evidence. It then supplies ordinary postings. Core verifies arithmetic and checks the resulting report.

Two different account mappings can both balance. A mathematically valid proposal may therefore still violate Japanese GAAP, IFRS or tax law. Adding a hook makes regional rules pluggable; it does not make regional compliance automatic. Financial accounting and tax rules should be separately identifiable policy versions.

Do not add a universal arbitrary workflow or form builder to support these hooks. Initial hooks are ordinary typed functions with a small, reviewable input/output contract.
