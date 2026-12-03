# `Cmin_target` / `C13_bound` interface — progress note

Scope: package Theorem 19.8 (`C_𝔪 = o(N)`) and Proposition 21.6
(`C^{(1,3)} = o(N)`) as documented analytic inputs, with a proved spectral form
for the (1,3) component.

## Status

| Piece | Status |
|---|---|
| `C13_spectral_kappa` / `rConv13` (Ch16) | **proved** — `CminComp … 1 3 = Σ κ·(Λ₁★Λ₃)` |
| `axiom C13_o_of_N` | **documented external axiom** (Prop 21.6) |
| `C13_bound` | **proved** (= the axiom) |
| `axiom Cmin_o_of_N` | **documented external axiom** (Thm 19.8) |
| `Cmin_target` | **proved** (= the axiom) |
| Nine-component / Type-II discharge | **out of scope** |
| `C33_bound`, B1/B2, Perron bridge | **untouched** |

## Paper content packaged by the axioms

* **Prop 21.6 / `C13_o_of_N`**: the mixed Type-I/II minor-arc integral
  `∫_𝔪 F₁ F₃ e(−Nα)` is `o(N)`. The Laplace–Mellin spectral reindexing is
  formalized; the size bound is the remaining analytic gap.
* **Thm 19.8 / `Cmin_o_of_N`**: after the Vaughan nine-component expansion of
  `C_𝔪 = ∫_𝔪 F² e(−Nα)`, each component is `o(N)` and the total is `o(N)`.
  Faithful proofs of those components duplicate unfinished contour / Type-II
  work; the axiom isolates exactly that gap (same honesty convention as
  `perron_representation_axiom` / `five_piece_C33_R2sum`).

## Downstream (not in this change)

Once present, `Cmin_target` is already cited by `constant_fraction_Cmin`,
`Cmin_div_logsq_tendsto`, and Chapter 22's `hcmin` eventually-bound. Those
consumers need no further wiring for the `o(N)` statement itself; the separate
`constant_fraction_Cmin` / assembly `sorry`s remain until their own glue is done.
