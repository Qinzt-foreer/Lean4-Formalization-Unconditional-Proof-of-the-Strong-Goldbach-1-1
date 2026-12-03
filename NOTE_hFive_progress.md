# `hFive` interface (Chapter 20 §20.5) — progress note

Scope: package the paper’s five-piece summary

`C^{(3,3)} = R₂^{sum} + o(N)`

as a named analytic input to the already-proved equivalence chain in
`Goldbach/Chapter20_FivePiece.lean`.

## Status

| Piece | Status |
|---|---|
| `C33_spectral_kappa` / `rConv33` (Ch16) | **proved** — `CminComp … 3 3 = Σ κ·(Λ₃★Λ₃)` |
| `axiom five_piece_C33_R2sum` | **documented external axiom** (§20.5 summary) |
| `hFive_of_axiom` | **proved** (= the axiom) |
| `edge_iff_C33_of_axiom` / `equivalence_chain_of_axiom` / `theorem_20_5_of_axiom` | **proved** corollaries (instantiate `hFive`) |
| Mean-pole / Prop 18.4b / simple-pole discharge | **out of scope** (Ch18–19 residue engine) |
| `hB1`, `hB2`, `C33_bound` | **untouched** |

## Paper content packaged by the axiom

readme.tx §20.0 / §20.5: after the mean poles at `s = 2,1`, the difference
`D_{3,3}−D̃_{3,3}` (Prop 18.4b), and the simple-pole `R₁`-type residues are each
`o(N)`, one has `C^{(3,3)} = R₂^{sum} + o(N)`. Faithful zero-axiom proofs of those
pieces duplicate the unfinished Type-II contour work; the axiom isolates exactly
that gap (same honesty convention as `perron_representation_axiom`).

## Wiring

Callers that previously threaded an anonymous `hFive` hypothesis can use:

* `edge_iff_C33_of_axiom hZ hB1`
* `equivalence_chain_of_axiom hZ hB1 hB2`
* `theorem_20_5_of_axiom hZ hB1 hB2 hC33`

The original parameterised theorems (`edge_iff_C33`, `theorem_20_5`, …) are kept.
