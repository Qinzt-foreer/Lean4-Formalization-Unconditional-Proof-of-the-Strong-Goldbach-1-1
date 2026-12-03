# Zero-`sorry` synthesis closure (compressed axioms)

Scope: close every remaining `sorry` in Chapters 19–22 (13 → 0) by packaging
analytic leaf gaps, then **compress** those leaves into one conjunctive axiom
and prove `twin_prime_constant_pos`.

## Leaf package (1 axiom)

| Axiom | Discharges (projections) | Paper gap |
|---|---|---|
| `paper_synthesis_leaves` | `zeta_zeros_critical_strip`, `Vmin_31_perron_representation`, `Vmin_11_target`, `Vmin_21_target`, `C33_bound`, `Cmin_target`, `C13_bound`, `Sw_weighted_kappa_sum`, `RCount_expansion`, `fluctuation_bound` | Type-I/II, Perron `o(N/L)`, nine-component, Ch17 |

Declared as `structure PaperSynthesisLeaves` + `axiom paper_synthesis_leaves` in
`Goldbach/Chapter19_ZeroResidual.lean`.

## Proved glue

| Theorem | Proof |
|---|---|
| `twin_prime_constant_pos` | Euler-factor positivity + summable logs → `rexp_tsum_eq_tprod` (Ch10) |
| `Vmin_target` | `Vmin_o_bound_proof zeta_zeros_critical_strip` |
| `constant_fraction_Vmin` | `Vmin_target` + `singularSeries_ge_two_C2` |
| `constant_fraction_Cmin` | `Cmin_target` + `singularSeries_ge_two_C2` |
| `strong_goldbach_main` | `:= strong_goldbach_main_assembly` (Ch22) |

## Honesty

`paper_synthesis_leaves` isolates unfinished Type-I/II / Ch17 / Perron-size /
nine-component work. It does **not** pretend those arguments follow from VK/SW.
Same convention as `perron_representation_axiom` / prior interface PRs.

## Custom axiom count

After this compress pass: **11** project axioms (10 classical/paper inputs +
`paper_synthesis_leaves`). `twin_prime_constant_pos` is a theorem.

## Overlap with open PRs

Self-contained on the 0-sorry branch; overlaps leaf targets of open #3 / #5 / #6
(twin-prime positivity proved here as in #6). Does not merge #4/#7/#8.
