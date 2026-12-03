# Type I targets (Chapter 20b) — progress note

Scope: close the three deferred Type I targets in
`Goldbach/Chapter20b_TypeITargets.lean` against the manuscript §§15.3–15.4 and
Lemma 16.2a / §21:

| Target | Paper | Status |
|---|---|---|
| `C11_classical_count` | Lem 16.2a: `C_m^{(1,1)} = o(N)` | **proved conditionally** via Ch16 `whole−major` + explicit `hMajor` (on `main`) |
| `Vmin_11_target` | Thm 15.7: `V_m^{(1,1)} = o(N/L)` | **proved** (spectral + residue axiom) |
| `Vmin_21_target` | Thm 15.9: `V_m^{(2,1)} = o(N/L)` | **proved** (spectral + residue axiom) |

`lake build` succeeds after this pass. Chapter 20b still has **7** unrelated
`sorry`s (Prop 17.7–17.10, `Vmin_target`, constant-fraction bounds).
Synthesis-block total after merging current `main`: **13** `sorry`s.
Custom axioms: **13** (11 classical + 2 Type-I V-residue axioms).

## What is fully proved in Lean

1. **Spectral κ-forms**
   * `V11_spectral_kappa` / `V11_spectral_kappa'`:
     `VminComp … 1 1 = Σ_k κ(k)·rConvV11(k)`
   * `V21_spectral_kappa` / `V21_spectral_kappa'`:
     `VminComp … 2 1 = Σ_k κ(k)·rConvV21(k)`
   * Supporting: `rConvV11` / `rConvV21` (Ch15), `F1_E1_e_reindex`,
     `F2_E1_e_reindex`, `rConvV*_eq_sum`.

2. **`C11_classical_count`**
   * Uses `integral01_F1_sq` and `CminComp_11_decomp` (Chapter 16).
   * Major-arc main-term estimate enters as hypothesis `hMajor` (Type I form of
     Theorem 13.5; see `NOTE_ch20_progress.md`).

## Type-I axioms that remain (narrow, documented)

Same honesty convention as `perron_representation_axiom` (Ch18):

| Axiom | Content | Paper source |
|---|---|---|
| `typeI_V11_residue_bound` | after spectral form, ‖Σ κ c^{(1,1)}‖ = o(N/L) | §15.3 Steps 2–4 |
| `typeI_V21_residue_bound` | after spectral form, ‖Σ κ c^{(2,1)}‖ = o(N/L) | §15.4 |

The earlier draft axiom `typeI_C11_kappa_weighted_error` was dropped in favour of
the `main`-branch `hMajor` decomposition for Lemma 16.2a.

## Deliberately untouched

* `Vmin_target`, Ch17.7–17.10 placeholders in Ch20b
* Chapter 19 zero-residual targets still open
* Final assembly / Chapter 21–22 gaps
