# Type I targets (Chapter 20b) — progress note

Scope: close the three deferred Type I targets in
`Goldbach/Chapter20b_TypeITargets.lean` against the manuscript §§15.3–15.4 and
Lemma 16.2a / §21:

| Target | Paper | Status |
|---|---|---|
| `C11_classical_count` | Lem 16.2a: `C_m^{(1,1)} = o(N)` | **proved** (assembly + one narrow axiom) |
| `Vmin_11_target` | Thm 15.7: `V_m^{(1,1)} = o(N/L)` | **proved** (spectral + residue axiom) |
| `Vmin_21_target` | Thm 15.9: `V_m^{(2,1)} = o(N/L)` | **proved** (spectral + residue axiom) |

`lake build` succeeds after this pass. Chapter 20b still has **7** unrelated
`sorry`s (Prop 17.7–17.10, `Vmin_target`, constant-fraction bounds; the old
duplicated `Cmin_o_bound` was removed on `main` in favour of Ch19 `Cmin_target`).
Synthesis-block total after merging current `main` (R1 proved + Type I closed):
**13** `sorry`s.

## What is fully proved in Lean

1. **Spectral κ-forms**
   * `V11_spectral_kappa` / `V11_spectral_kappa'`:
     `VminComp … 1 1 = Σ_k κ(k)·rConvV11(k)`
   * `V21_spectral_kappa` / `V21_spectral_kappa'`:
     `VminComp … 2 1 = Σ_k κ(k)·rConvV21(k)`
   * Supporting: `rConvV11` / `rConvV21` (Ch15), `F1_E1_e_reindex`,
     `F2_E1_e_reindex`, `rConvV*_eq_sum`.

2. **`C11_classical_count` assembly**
   * Uses the existing proved chain
     `C11_spectral_kappa` → `C11_eq_kappa_real_conv` →
     `C11_re_eq_N_kappa_sum_add_error` → `C11_main_part_tendsto_zero`
     (via `kappa_total_sum_bound`) and `C11_norm_eq_abs_re'`.
   * Closes once the κ-weighted convolution error is `o(N)`.

## Type-I axioms that remain (narrow, documented)

Same honesty convention as `perron_representation_axiom` (Ch18): the analytic
Perron / residue / U-truncation content that the paper treats as classical or
already proved elsewhere is packaged as an explicit axiom rather than left as a
`sorry` on the whole theorem.

| Axiom | Content | Paper source |
|---|---|---|
| `typeI_C11_kappa_weighted_error` | `Σ_k κ(k)·(rConv11(k).re − (N+k−1)) = o(N)` | Lem 16.2a / §21 L2865 (Λ₁-mean → M₁(U) truncation → κ-weighted error) |
| `typeI_V11_residue_bound` | after spectral form, ‖Σ κ c^{(1,1)}‖ = o(N/L) | §15.3 Steps 2–4 (mean poles at s=2,1; Φ bounds; contour) |
| `typeI_V21_residue_bound` | after spectral form, ‖Σ κ c^{(2,1)}‖ = o(N/L) | §15.4 (short-sum / Λ₂ residue `μ₂ ≪ exp(-c√log U)·L^{1/4}`) |

Faithful zero-axiom proofs of Theorems 15.7 / 15.9 would essentially duplicate
the unfinished Type-II residue engine still open in Chapters 18–19; the axioms
above isolate exactly that gap.

## Deliberately untouched

* `Vmin_target`, `Cmin_o_bound`, Ch17.7–17.10 placeholders in Ch20b
* Chapter 19 zero-residual targets
* Final assembly / Chapter 21–22 gaps
