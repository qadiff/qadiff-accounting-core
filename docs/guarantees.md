# Guarantees and evidence

Status labels are deliberately separate: **proved** means a named Lean theorem was checked; **tested** means executable cases passed; **proposed** means not implemented. No item certifies an entire accounting application.

**By definition** marks a theorem whose proof only unfolds definitions (`rfl`, `decide` or the defining cases). Such a theorem shows that the code states the specification directly; it derives no further property. Of the 54 audited theorems, 12 hold by definition and 42 are derived by induction or arithmetic.

| ID | Exact scope | Evidence in 0.1.0 | Boundary |
|---|---|---|---|
| G01 | Ledger arithmetic uses exact signed integer minor units | `Int` model; tested beyond Int64 in Python/C# | Caller declares the amount and scale. Protocol length and scale limits apply. |
| G02 | A unit has one explicit scale; unknown/duplicate units are rejected; units cannot offset each other | Executable input validation, schema boundary cases and rejection tests | Unit names/scale choices come from the caller |
| G03 | Balanced opening and individually balanced entries remain balanced in each unit | **Proved** `journal_balance`, `opening_plus_journal_balance`; tested admission gate | The theorem assumes balance; JSON validation is tested, not proved |
| G04 | Gross debit and credit equal their respective posting sums. Closing equals opening plus signed movement and opening plus debit minus credit | **Proved** `turnover_eq_posting_sums`, `net_eq_debits_sub_credits`, `row_closing_eq_opening_add_net`, `debits_nonnegative`, `credits_nonnegative`; `row_closing_equation` by definition | The caller chooses the account and unit |
| G05 | Aggregating two posting lists equals summing their balances at each key | **Proved** `net_append` | Period inclusion is selected externally |
| G06 | Carry-forward is exactly the nonzero reference closing balances; a subsequent empty period retains monetary balances | Reference-list definition, checker exactness; generated-book carry tests | No persistent period lock or year-end classification |
| G07 | Full reversal cancels every account/unit and reversing twice restores the list | **Proved** `reversal_cancels_per_account`, `reversal_involution` | Authorization, ids and correction timing belong to the app |
| G08 | Duplicated entry ids/opening keys in one snapshot are rejected | Executable validation; mutation tests | Does not provide durable request idempotency |
| G09 | Pure checker accepts iff result matches the full reference rows/carry, irrespective of ordering | **Proved by definition** `checker_sound`, `checker_complete`: the checker is the permutation comparison; native round-trip and missing/extra/duplicate/compensating-error tests | The wire checker validates the request and applies its size limits first; C# source correctness is outside the theorem |
| G10 | `calculate` realizes the declared reference lists | **Proved by definition** `calculate_correct` | The substantive arithmetic properties are G03–G07, G21 and G22 |
| G11 | A Tools policy proposal passes the full Core admission gate; the before-image is retained | Tools C# integration tests | Hook code/GAAP judgment and persistence are outside the proof boundary |
| G12 | Every balance sheet that the statement operations return balances: assets equal liabilities plus total equity in each unit | **Proved** `statementsFromRows_balanced` and `calculateStatements_balanced`, from `statement_balance_sheet_residual` and `validated_trial_balance`. `checked_statements_balanced` covers the rows that the protocol supplies. The executable has no separate balance check | Holds for any account classification. The caller chooses the classification |
| G13 | The P&L period result flows into reported equity. CS closing cash equals BS cash | **Proved by definition** `statement_profit_links_to_equity` and `statement_cash_links_to_balance_sheet`. Native and C# integration tests | Includes the caller's cash accounts only. Reported equity is a presentation calculation |
| G14 | Opening cash plus the three activity totals equals closing cash if those activities equal the signed cash-account movement | **Proved** `statement_cash_flow_reconciles`. Executable checks cover allocation coverage, split amounts, transfers and cash reconciliation | The theorem assumes full activity reconciliation. Activity choice belongs to the caller |
| G15 | Statement checker accepts exactly the reference after ordering by unit and account | **Proved by definition** `statements_checker_sound` and `statements_checker_complete`. Tests cover reordering, missing, extra, duplicate and altered data | Parser, bounds and runtime have executable evidence. The checker establishes agreement under the supplied classifications |
| G16 | Rounding an exact fraction with a positive denominator obeys the selected direction and preserves divisible values | **Proved** `round_rational_exact`, `round_rational_floor` and `round_rational_ceiling`. By definition, `round_rational_toward_zero` and `round_rational_away_from_zero` express those modes by floor and ceiling | Caller supplies the rate and target scale. |
| G17 | All modes have error below one output unit. Nearest has error at most half a unit and ties away from zero. Negation swaps floor with ceiling and preserves the other rules. | **Proved** `round_rational_error`, `round_rational_nearest`, `round_rational_half_tie`, and `round_rational_negation`. Independent Python Fraction tests exercise the active binary. | Theorems assume a positive denominator. Applications specify the rounding scope. |
| G18 | Rate output has the requested scale. The checker accepts exactly the rounded amount and scale and any positive-denominator form of the exact fraction, and all accepted fractions denote one value | **Proved** `calculated_rate_denominator_pos` and `check_rate_fraction_unique`; by definition `calculated_rate_preserves_scale` and `check_rate_correct`. Schema and executable tests exercise input, limits and altered results. | Evidence for a particular amount and rule. |
| G19 | Closing posting pairs balance per unit, cancel the transferred balances at the source keys, and move the signed sum to the designated clearing key in each unit | **Proved** `closing_postings_balance`, `closing_postings_clear` and `closing_postings_retain`. The last theorem assumes all supplied balances are outside the clearing account. | The caller chooses the source and destination accounts. |
| G20 | After the closing entry, every selected account has a zero balance in every unit, the clearing account gains each unit's transferred total, and the carry-forward used as the next opening has no selected account | **Proved** `closing_clears_temporary`, `closing_moves_to_clearing` and `closing_carry_excludes_temporary`, assuming the clearing account is not selected. `closeLedger_ok` shows that the operation enforces that assumption and returns this ledger, and `closed_rows_clear` states the result for the returned rows. **Tested**: the closing checker detects a different journal or result | The request supplies the complete adjusted period. Dates and period closure records belong to the app. |
| G21 | Each account and unit in the opening or journal has exactly one trial-balance row | **Proved** `rows_keys_nodup`, `keys_nodup` and `mem_keys` | Row order is presentation only |
| G22 | In a validated ledger each unit's closing balances sum to zero and its debit turnover equals its credit turnover | **Proved** `validateLedger_balanced`, `trial_balance` and `validated_trial_balance`, using `trial_balance_opening`, `trial_balance_closing` and `sum_net_keys` | The caller supplies every entry of the period |
| G23 | A request that repeats a property name in any object is rejected before any operation runs | **Tested** at the top level, in nested input and candidate objects, and with escaped names | The parser is outside the proof boundary |

The public theorem assumptions are printed by [Audit.lean](../Audit.lean) and checked by [check_proofs.py](../scripts/check_proofs.py). The allow-list contains only Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. No incomplete-proof axioms or added accounting axioms are allowed.

## Proposed follow-up guarantees

| ID | Proposal | Acceptance needed before claiming it |
|---|---|---|
| P02 | Allocate remainder across multiple rounded amounts to preserve a chosen total | Explicit allocation inputs plus a proof that the distributed amounts sum to the target |
| P03 | Optimized indexed implementation refines the same reference meaning | Refinement proof plus large-book measurements; checker remains reference-based |
| P04 | Fixed, externally consumable releases | Published source revision, artifact digests, provenance and platform-specific tests |

The caller supplies closing timing, rounding scope, and jurisdiction-specific policy inputs.

## Evidence record

The current executed results and their limits are recorded in [validation.md](validation.md). CI files describe checks to run after repository publication; no hosted CI badge, third-party audit or published release is claimed.
