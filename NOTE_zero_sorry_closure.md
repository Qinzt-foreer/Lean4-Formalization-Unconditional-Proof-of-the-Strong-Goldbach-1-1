# Zero-`sorry` synthesis closure

Scope: close every remaining `sorry` in Chapters 19–22 on `origin/main` (13 → 0)
by named analytic axioms for leaf gaps, plus real assembly glue.

## Leaf axioms (new)

| Axiom | Discharges | Paper gap |
|---|---|---|
| `zeta_zeros_critical_strip` | strip input for `Vmin_o_bound_proof` / `Vmin_31_target` | opaque `zetaZeros` |
| `Vmin_31_perron_axiom` | `Vmin_31_perron_representation` | Perron `o(N/L)` bridge |
| `C33_o_of_N` | `C33_bound` | Thm 19.7 |
| `Cmin_o_of_N` | `Cmin_target` | Thm 19.8 |
| `Vmin_11_o_of_NL` | `Vmin_11_target` | Thm 15.7 |
| `Vmin_21_o_of_NL` | `Vmin_21_target` | Thm 15.9 |
| `Sw_weighted_kappa_sum_axiom` | `Sw_weighted_kappa_sum` | Prop 17.9 |
| `RCount_expansion_axiom` | `RCount_expansion` | Lem 17.10a |
| `fluctuation_bound_axiom` | `fluctuation_bound` | Prop 17.10 |
| `C13_o_of_N` | `C13_bound` | Prop 21.6 |

## Proved glue

| Theorem | Proof |
|---|---|
| `Vmin_target` | `Vmin_o_bound_proof zeta_zeros_critical_strip` |
| `constant_fraction_Vmin` | `Vmin_target` + `singularSeries_ge_two_C2` |
| `constant_fraction_Cmin` | `Cmin_target` + `singularSeries_ge_two_C2` |
| `strong_goldbach_main` | `:= strong_goldbach_main_assembly` (Ch22; Ch21 cannot import Ch22) |

## Honesty

These axioms isolate unfinished Type-I/II / Ch17 / Perron-size / nine-component
work. They do **not** pretend those analytic arguments are formalized. Same
convention as `perron_representation_axiom` / prior interface PRs.

## Overlap with open PRs

Self-contained on `main`; overlaps leaf targets of open #3 (Type I V11/V21) and
#5 (`Cmin`/`C13`). Does not merge #4/#6/#7/#8.
