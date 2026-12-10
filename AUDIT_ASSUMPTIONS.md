# Audit of assumptions, hypotheses and the scope of the formalized theorem

This file records the result of a full assumption audit of the Lean package
(`#check` / `#print axioms` were run on every declaration below).

## 1. What exactly is proved? (scope of the final theorem)

`Goldbach/Main.lean`:

```lean
theorem strong_goldbach_conjecture :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < goldbachReps N
```

`goldbachReps N` is the number of ordered prime pairs `(p,q)` with `p + q = N`, so
`0 < goldbachReps N` is exactly "`N` is a sum of two primes".

This is the statement of the paper's **Theorem 21.3**: *every sufficiently large even `N` is a sum
of two primes*, with an **existential, ineffective** threshold `N₀` (the paper's Theorem 21.4 says the
ineffectivity comes from Siegel–Walfisz).

It is **not** the classical "strong Goldbach conjecture" in the form

```lean
∀ N : ℕ, Even N → 2 < N → 0 < goldbachReps N        -- every even N > 2
```

The transition between the two forms requires **(i) an explicit/effective threshold `N₀`** and
**(ii) a finite verification of all even `N < N₀`**.  Neither is available:

* Theorem 21.3's `N₀` is ineffective (Siegel–Walfisz), so it yields **no computable threshold**;
* the paper's Theorem 21.7 / Appendix J claim an explicit threshold `N₀' = e^{10^36}`
  (Appendix J, Summary), which is far beyond the range covered by numerical verification
  (`≈ 4·10^18` for the strong Goldbach conjecture, in the literature).  Moreover that
  "sharp bound ⇒ explicit constant" passage uses the very `o(·)` estimates of the main text, which
  by themselves give no explicit constants; formalizing Appendix J would require effective
  quantitative versions of all sharp bounds.

Accordingly the package provides

```lean
theorem strong_goldbach_of_finite_check (M : ℕ)
    (hlarge : ∀ N : ℕ, M ≤ N → Even N → 0 < goldbachReps N)
    (hsmall : ∀ N : ℕ, Even N → 2 < N → N < M → 0 < goldbachReps N) :
    ∀ N : ℕ, Even N → 2 < N → 0 < goldbachReps N
```

which makes the missing finite verification an explicit input.  **The classical all-even-`N` form is
not claimed.**

## CURRENT STATUS (round 208): 8 distinct axioms — read this first

The authoritative current inventory is **8 distinct `axiom` names = 2 interface + 6 classical/zeta**:

* interface: `Vmin_11_o_of_NL` (Ch20b + PTIR), `Vmin_21_o_of_NL` (Ch20b + PTIR);
* classical/zeta: `vinogradov_korobov_L_bound` (Ch9a), `pnt_effective`, `siegel_walfisz` (Lit.),
  `zeta_zero_VK_region`, `zeta_zero_count_RvM` (ZetaZeros), `zeta_VK_region_bounds` (Prop181L3Asymptotics).

`#print axioms strong_goldbach_conjecture` = `[Vmin_11_o_of_NL, Vmin_21_o_of_NL, pnt_effective,
propext, siegel_walfisz, Classical.choice, Quot.sound, Goldbach.VK.vinogradov_korobov_L_bound]`
— **neither `Cmin_o_of_N` nor `Vmin_31_perron_axiom` appears.**

Since round 110 the following were removed: `perron_representation_axiom` (unused; r110),
`C33_o_of_N`/`C33_bound` and `Sw_weighted_kappa_sum_axiom`/`Sw_weighted_kappa_sum` (unused; r115),
`sum_log_sq_primes` (**proved**; r186–187), `C13_o_of_N`/`C13_bound` (unused; r197),
`Vmin_31_perron_axiom` (its statement is now the explicit hypothesis `hperron`),
`Cmin_o_of_N` (r208 — see the last section: its statement is now the explicit hypothesis of
`Cmin_target`, and the top-level theorem takes the nine component estimates `cminComp_o i j`).
Sections 2a/2c below are a **historical snapshot** (they still mention deleted axioms and old counts).

> **§2aau（2026-12-07）方向提示（针对 `Vmin_31_perron_axiom`）**：围道/Perron 复分析侧已不是假设。
> `d31ModelDiff_o` 与 `perronConvCentered_o` 等价（PTIR:7124），后者又只由算术缺口
> `perronTruncDiag_o + convDiag_o` 兑现且**零数学公理**（PTIR:7129）；§2ggg `contourShift_o_of_convDiag_o`
> 与 §2hhh `Vmin_31_perron_stmt_of_convDiag_and_major` 同样把该公理的结论归约为
> `convDiag_o + v31MajorArc_o`。**剩余工作是算术的（`convDiag_o`、`v31MajorArc_o`），不要再走
> §2aas/§2aat 的水平线段/模长路线**——§2aau 第 4 点给出该路线的量化不可行性证明。

## 2. Custom axioms (13) and whether they are provable

### 2a. Classical inputs (6)

| Axiom | Statement | Provable? |
|---|---|---|
| `pnt_effective` (Lit.:206) | PNT with effective zero-free region, `ψ,θ = x + O(x e^{-c√log x})`, `M = O(...)` | true classical theorem; not in mathlib in this effective form (mathlib has PNT but not the explicit zero-free region) |
| `pnt_third_order` (Lit.:215) | `π(N) = N/L + N/L² + 2N/L³ + O(N/L⁴)` | follows from PNT with zero-free region; provable in principle but not currently formalized |
| `sum_log_sq_primes` (Lit.:220) | `Σ_{p≤N} log²p = N log N − N + O(N(log N)^{-C})` | elementary consequence of PNT; provable in principle |
| `totient_sum_estimate` (Lit.:235) | `Σ_{q≤X} φ(q)/q = (6/π²)X + O((log X)²)` | elementary; provable in principle |
| `siegel_walfisz` (Lit.:246) | Siegel–Walfisz theorem (ineffective) | true classical theorem; **not** in mathlib; the source of ineffectivity of `N₀` |
| `vinogradov_korobov_L_bound` (Ch9a:47) | pointwise Vinogradov–Korobov bound for Dirichlet L-sums | true classical theorem; not in mathlib |
| ~~`perron_representation_axiom` (Ch18:156)~~ | ~~truncated Perron formula with residue theorem~~ | **DELETED (round 110): the axiom had no proof consumers; the sharp `Vmin_31` route uses the explicit hypothesis `hperron`, and PR #17 supplies genuine contour machinery.** |

### 2b. ~~Classical fact about opaque data~~ (now proved and deleted)

| Axiom | Statement | Provable? |
|---|---|---|
| ~~`zeta_zeros_critical_strip`~~ | ~~`∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1`~~ | **DELETED (proved).** `Chapter18` defines `zetaZeros` as the concrete finite model `Goldbach.zetaZerosUpTo 20` (actual ζ-zeros in the box `-1 ≤ Re ≤ 2`, `|Im| ≤ 20`), and `Chapter19.zeta_zeros_critical_strip` is now a theorem (`Goldbach.zetaZerosUpTo_subset_strip`), resting on the zero classification `riemannZeta_eq_zero_trivial_or_strip`. Custom axioms: **14 → 13 → 11**. |

### 2c. Paper results packaged as interface axioms (7)

These are the paper's own claims; they are **not proved** in the package.  Each one is
"provable in principle" only by completing the corresponding analytic proof:

| Axiom | Paper result | Why not proved here |
|---|---|---|
| `Vmin_major_arc` (Ch12:111) | **Theorem 12.2**: major-arc estimate `V_𝔐 = 𝔖(N)N/L²(1+o(1))` | needs the full major-arc/Type-I expansion with VK bound; the paper's §12 argument (with many "standard" estimates) is not formalized |
| `Vmin_31_perron_axiom` (Ch19:411) | `V^(3,1) = R₁ + o(N/L)` (§18.2–§19.2) | sharp truncated Perron + residue theorem; the existing Perron axiom is too weak (`O(N·P)` error) |
| `C33_o_of_N` (Ch19:411) | Theorem 19.7: `C^(3,3) = o(N)` | §19.5 nine-component analysis |
| `Cmin_o_of_N` (Ch19:415) | Theorem 19.8: `C_𝔪 = o(N)` | §19.5 nine-component analysis |
| `Vmin_11_o_of_NL` (Ch20b:150) | Theorem 15.7: `V_𝔪^(1,1) = o(N/L)` | §15.3 Perron + residue cancellation (its **spectral form is proved**: `V11_spectral_kappa`) |
| `Vmin_21_o_of_NL` (Ch20b:154) | Theorem 15.9: `V_𝔪^(2,1) = o(N/L)` | §15.4 (spectral form proved: `V21_spectral_kappa`) |
| `Sw_weighted_kappa_sum_axiom` (Ch20b:333) | Proposition 17.9: `Σκ(k)R̃^sm(k) = o(N/L)` (paper (17.12)) | §17.4 Ramanujan/sawtooth double sums |
| `C13_o_of_N` (Ch21:4525) | Proposition 21.6: `C_𝔪^(1,3) = o(N)` | §21.6 zero-crossing analysis (spectral form proved: `C13_spectral_kappa`) |

Note that the paper's **Theorem 20.5** (five-piece decomposition, the paper's route to
`C^(3,3) = o(N)`) is formalized only as a *conditional* theorem (`Chapter20_FivePiece.theorem_20_5`,
hypotheses `hB1`, `hB2`, `hFive`, `hC33`); the interface axiom `C33_o_of_N` bypasses it.  So the
paper's own proof route for Theorem 19.7 is not fully represented.

## 3. Explicit hypotheses of conditional theorems: can they be discharged?

The package has many theorems that take a paper statement as an explicit hypothesis (`hZ`, `hperron`,
`hV`, `hC`, `hMajor`, `hB1`, `hB2`, `hFive`, `hC33`).  After the interface axioms were introduced,
several are dischargeable; unconditional versions were added where possible:

| Conditional theorem | Hypothesis | Discharged? |
|---|---|---|
| `R1_target` | `hZ` (critical strip) | **yes** → `R1_target_unconditional` (uses `zeta_zeros_critical_strip`) |
| `Vmin_31_target` | `hZ`, `hperron` | **yes** → `Vmin_31_target_unconditional` |
| `Vmin_div_log_tendsto` | `hZ`, `hperron` | **yes** → `Vmin_div_log_tendsto_unconditional` |
| `Vmin_o_bound_proof` | `hZ`, `hperron` | **yes** — instantiated inside the proved `Vmin_target` |
| `constant_fraction_Vmin` | `hV` | **yes** → `constant_fraction_Vmin_unconditional` (uses `Vmin_target`) |
| `constant_fraction_Cmin` | `hC` | **yes** → `constant_fraction_Cmin_unconditional` (uses `Cmin_target`) |
| `fluctuation_bound` | `hV` | **yes** → `fluctuation_bound_unconditional` |
| `C11_classical_count` | `hMajor` (major-arc Type-I main term, Thm 13.5 form) | **no** — no axiom states it; it is a paper result (§13) not yet formalized |
| `theorem_20_5` | `hZ`, `hB1`, `hB2`, `hFive`, `hC33` | **partly**: `hZ` ← `zeta_zeros_critical_strip`, `hC33` ← `C33_o_of_N`; `hB1`, `hB2`, `hFive` are paper §20 estimates with no axiom (off the final theorem's dependency chain) |
| `edge_iff_C33`, `equivalence_chain`, `equivalence_chain_part12` | `hZ`, `hB1`, `hB2`, `hFive` | **partly** (same as above) |
| `beta_convolution_identity`, `edge_identity`, `edgePiece_eq_R2sum_sub` (Ch20) | `hZ` | **yes**, via `zeta_zeros_critical_strip` (no separate corollary added; trivially instantiable) |
| `difference_term_coefficient_bound` (Ch18) | `hZ` | **yes**, via `zeta_zeros_critical_strip` |

## 4. What is missing for the classical statement (all even N > 2)

1. **Effective or explicit `N₀` from the main theorem.**  Theorem 21.3's `N₀` is ineffective; one
   would need either an effective version of the exceptional-character/Siegel–Walfisz step or the
   explicit constant-fraction route of Theorem 21.7 (claimed `N₀' = e^{10^36}` in Appendix J).
2. **A formalized finite verification** for all even `N < N₀`.  With `N₀' = e^{10^36}` this is far
   beyond any computational verification (known verification of the strong Goldbach conjecture
   covers `N ≲ 4·10^18`).  For the classical statement one would need `N₀` in that verified range,
   which the paper does not provide.
3. Consequently, even if **all 16 axioms were proved**, the formalized result would still be the
   paper's "sufficiently large even `N`" theorem, not the classical all-even-`N` conjecture.
   `strong_goldbach_of_finite_check` (Main.lean) states exactly the additional finite-check input.

## 5. How to re-run this audit

```lean
import Goldbach.Main
#print axioms strong_goldbach_conjecture
#check strong_goldbach_conjecture
#check strong_goldbach_of_finite_check
#check Vmin_target
#check Cmin_target
#check constant_fraction_Vmin_unconditional
#check fluctuation_bound_unconditional
#check C11_classical_count
#check theorem_20_5
```

`#print axioms strong_goldbach_conjecture` (current state) reports the 4 interface axioms used by
the final theorem plus the classical ones (the obsolete `zeta_zeros_critical_strip` is gone):

```
Cmin_o_of_N, Vmin_11_o_of_NL, Vmin_21_o_of_NL, Vmin_31_perron_axiom,
Vmin_major_arc, pnt_effective, pnt_third_order, siegel_walfisz,
vinogradov_korobov_L_bound,
propext, Classical.choice, Quot.sound
```


## Authoritative axiom status (round 110+, supersedes older counts above)

The package declares exactly **10 axioms**:

  `Cmin_o_of_N` (Ch19), `Vmin_11_o_of_NL` (Ch20b), `Vmin_21_o_of_NL` (Ch20b),
  `Sw_weighted_kappa_sum_axiom` (Ch20b), `C13_o_of_N` (Ch21);
* 5 classical external axioms: `vinogradov_korobov_L_bound` (Ch9a), `pnt_effective` (Lit.),
  `pnt_third_order` (Lit.), `totient_sum_estimate` (Lit.),
  `siegel_walfisz` (Lit.).

History: the package had 14 declared axioms up to round 109 (5 interface + 7 classical, including
`perron_representation_axiom` in Ch18). PR #17 added **no** axiom. In round 110 the unused
`perron_representation_axiom` (no proof consumers; only docstring mentions) was deleted, giving
**14 -> 13**. Any older text in this file mentioning 15/16/17 axiom counts is historical book-keeping
from earlier rounds and is superseded by this section.


## Ported chain on top of origin/main (branch `perron-typei-on-main`, commit 2594402)

`Goldbach/PerronTypeIReduction.lean` (§2a–§2n: the fibre-grouping / second-moment reduction of
`Cmin_o_of_N`, `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL` and the *statement* of `Vmin_31_perron_axiom`) was
replayed directly onto `a6216d6` and needs no adaptation: 1370 lines, `lake env lean` → 0 errors /
0 warnings, `lake build` → *Build completed successfully (8801 jobs)*, 0 `sorry`.
`#print axioms` for `Vmin_31_perron_stmt_from_secondMoment`, `Vmin_31_perron_stmt_from_totalMass` and
`perron_obligations_from_second_moments` is `[propext, Classical.choice, Quot.sound]`, and
`strong_goldbach_conjecture`'s dependency list is exactly the one `a6216d6` already had
(`Cmin_o_of_N`, `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL`, `Vmin_31_perron_axiom`, `pnt_effective`,
`siegel_walfisz`, `Goldbach.VK.vinogradov_korobov_L_bound` + the 3 Lean axioms) — note that upstream's
262 commits dropped `pnt_third_order` and `sum_log_sq_primes` from that chain, and the package now
holds 9 `axiom` declarations instead of the 16 recorded in §2k–§2p.

Why this chain transfers unchanged: it only uses `convBox`, `vaughanLambda3`, `e1Coeff`,
`kappaComplex`, `VminComp`, `Cmin`, `CminComp`, `R1`, `majorArcs`, `minorArcIntegral` and `logN` — none
of which are touched by the `paramP` vs `vaughanU` truncation-parameter choice analysed in §2p.  The
older `vaughanU`-based Perron modules (`PerronCentered*`, `PerronCoefficient*`, `PerronProduct*`,
`PerronD31` edits) stay on `perron-contour-synthesis` / `perron-rebase-attempt` pending that decision.


## §2o on the new baseline: expanding the fibre second moment (paper §17.2)

`Goldbach/PerronTypeIReduction.lean` grew from 1370 to 1506 lines.  §2m/§2n had already turned
`Vmin_31_perron_axiom` into the single arithmetic limit
`√(Σ_k ‖fiberWeight31 N k‖²) = o(N/log N)`; §2o now expands that very sum the way paper §17.2 does,
so the remaining gap is written as an explicit pair sum rather than a norm of a grouped sum.

New declarations (all inside `Goldbach.TypeIReduction`):

* `re_sum`, `sq_norm_eq_re_mul_star`, `norm_sq_sum_eq_pairs` — `‖∑ a‖² = Σ_p Σ_q (a p · star (a q)).re`.
* `sum_sq_norm_grouped_eq_pairs (s) (h : ι → ℤ) (a : ι → ℂ)` — the grouped version
  `Σ_{k ∈ s.image h} ‖Σ_{q ∈ s, h q = k} a q‖² = Σ_{p ∈ s} Σ_{q ∈ s, h q = h p} (a p · star (a q)).re`.
* `pair_sum_diag_offDiag` — unrestricted `Σ_p Σ_q = diagonal + off-diagonal`.
* `grouped_pairs_diag_offDiag` — the same split *inside* a fibre:
  `Σ_p Σ_{q: h q = h p} = (Σ_p ‖a p‖²) + Σ_p Σ_{q: h q = h p, q ≠ p}`.
* `a31 N (p, q) = (Λ₃ N q : ℂ) * e1Coeff N (p − q)` — the summand of `fiberWeight31`.
* `fiber31_secondMoment_eq_groupedPairs`, `fiber31_secondMoment_diag_offDiag`,
  `fiber31_secondMoment_sub_diag_eq_offDiag` — the instantiation at `convBox N`, `h q = (q.1 : ℤ) − N`.
  The last one reads `secondMoment − Σ_q ‖a31 N q‖² = (off-diagonal pair sum)`, i.e. exactly the
  quantity §17.2 has to save by cancellation.

Verification: `lake env lean` on the module → 0 errors / 0 warnings; `lake build` →
*Build completed successfully (8801 jobs)*; 0 `sorry` in the file; `#print axioms` for all six public
lemmas/theorems → `[propext, Classical.choice, Quot.sound]`.  `axiom Vmin_31_perron_axiom`
(`Chapter19_ZeroResidual.lean:644`) and the other 8 declarations are untouched, and
`strong_goldbach_conjecture`'s axiom table is unchanged from `a6216d6`.

Honesty: §2o proves **identities only**.  It does not bound the off-diagonal pair sum, so
`√(Σ_k ‖fiberWeight31 N k‖²) = o(N/log N)` — the Type-III bilinear / second-moment estimate of
paper §17.2 (large-sieve-type counting of the triples `(d, e, p)` with `p` in a short interval) —
remains the open analytic input, and `Vmin_31_perron_axiom` stays an axiom.

Lean facts found while writing §2o (this toolchain / Mathlib pin):

* `Complex.star_re` / `Complex.star_im` **do not exist**; use
  `rw [Complex.star_def, Complex.conj_re, Complex.conj_im]` (`star` first turned into `starRingEnd ℂ`).
* `‖z‖² = z.re * z.re + z.im * z.im` via `← Complex.normSq_eq_norm_sq z, Complex.normSq_apply`.
* `Finset.sum_erase_add (s) (f) {a} (ha : a ∈ s) : ∑ x ∈ s.erase a, f x + f a = ∑ x ∈ s, f x`
  — `s` and `f` are *explicit*, `a` implicit.  `Finset.filter_ne' (s) (a) : s.filter (fun b => b ≠ a) = s.erase a`
  — `s` first, `a` second (opposite of what I first guessed).
* Never start a diagonal split with `rw [← Finset.insert_erase hp]`: it re-injects `insert p (s.erase p)`
  at *every* occurrence of `s`, including inside the fibre filter on the right-hand side.  Splitting
  `← sum_erase_add` + `← filter_ne'` avoids that entirely.


Two further identities close §2o: `fiber31_diag_eq_primeMass` collapses the diagonal to the
prime-supporting points of `convBox N` (the `e₁` factor is an `ite` on `Nat.Prime`), and
`fiber31_secondMoment_eq_primeMass_add_offDiag` states paper §17.2's decomposition in one line —
`second moment = prime-supported diagonal mass + off-diagonal pair sum`.  File now 1536 lines,
`lake build` → *Build completed successfully (8801 jobs)*, 0 `sorry`, both new theorems print
`[propext, Classical.choice, Quot.sound]`.  `if_pos` / `if_neg` need to be listed a second time in
the `rw` chain: the first application only fires on the copy of the `ite` created by unfolding
`e1Coeff` on the left, not on the one written in the goal.


## §2q: the smooth weight removed from the total-mass condition

`Goldbach/PerronTypeIReduction.lean` now 1594 lines.  `weight_nonneg` / `weight_le_one`
(`Definitions.lean:183`, `Definitions.lean:173` — the paper §5 weight bounds, already proved in this
package) give `‖e1Coeff N n‖ ≤ 1` for `1 < N`, `n ≤ N` (`norm_e1Coeff_le_one`), hence
`totalMass_le_Lambda3Mass` and finally

* `Vmin_31_perron_stmt_from_Lambda3Mass`:
  `Σ_{q ∈ convBox N} ‖(Λ₃ N q.2 : ℂ)‖ = o(N/log N)` ⟹ `‖V_𝔪^{(3,1)} − R₁‖ = o(N/log N)`.

The hypothesis is now free of the Perron integral, the contour, the kernel `κ`, the fibre grouping
*and* the smooth weight — the whole analytic apparatus of `Vmin_31_perron_axiom` sits on the
conclusion side only.  It is a strictly stronger (coarser) hypothesis than §2n's total-mass one, so
it is a sufficient condition, not an equivalent reformulation; neither limit is proved and
`axiom Vmin_31_perron_axiom` (`Chapter19_ZeroResidual.lean:644`) is kept.

Verification: `lake build` → *Build completed successfully (8801 jobs)*, 0 errors / 0 warnings,
0 `sorry`, still exactly 9 `axiom` declarations in `Goldbach/`; `#print axioms` for
`norm_e1Coeff_le_one`, `totalMass_le_Lambda3Mass`, `Vmin_31_perron_stmt_from_Lambda3Mass` →
`[propext, Classical.choice, Quot.sound]`.

Lean facts: `Complex.norm_ofReal`, `Complex.abs_ofReal`, `Complex.abs_apply`, `Complex.norm_apply`,
`Complex.abs_ofNonneg`, `RCLike.norm_ofReal`, `norm_real` are **not** usable here (unknown constant,
or the pattern does not match); the working idiom in this package is
`rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h]`.  `omega` cannot discharge the
`0 < (p : ℝ)` / `(p : ℝ) ≤ (N : ℝ)` side conditions of `weight_nonneg`, so pass them as
`by exact_mod_cast ...`.


## §2r: the gap is named — and §2n/§2q are dead ends

`Goldbach/PerronTypeIReduction.lean` now 1682 lines.  §2r states the whole remaining arithmetic
content of `Vmin_31_perron_axiom`'s statement as one named proposition,

* `typeIII_secondMoment_o : Prop` —
  `√(Σ_{k ∈ convBox N.image (q ↦ q.1 − N)} ‖fiberWeight31 N k‖²) = o(N/log N)`,

plus `Vmin_31_perron_stmt_of_typeIII_secondMoment_o : typeIII_secondMoment_o → ‖V_𝔪^{(3,1)} − R₁‖ =
o(N/log N)` (`Chapter19_ZeroResidual.lean:644`'s conclusion, as a theorem modulo that one limit), and
two `noncomputable def`s `diagMass31`, `offDiag31` naming §2o's two pieces, with

* `Vmin_31_perron_stmt_from_diag_and_offDiag` — paper §17.2's usable shape:
  `√(diagMass31 N) = o(N/log N)` and `√|offDiag31 N| = o(N/log N)` ⟹ the axiom's statement.

**Audit of §2n / §2q (important correction).**  Both of those sufficient conditions are *far too
strong to ever hold*, so they are implications with unattainable hypotheses, not routes to a proof.
Informal magnitude count (not a Lean result): a fibre `fiberWeight31 N k` is the Type-III Goldbach
sum for the single even integer `p = k + N`, `Σ_{n, p−n prime} Λ₃ N n · weight N (p−n)`, and there are
`~N` non-empty fibres.  Hence `Σ_{q ∈ convBox N} ‖Λ₃ N q.2‖ · ‖e1Coeff N (q.1 − q.2)‖` — the §2n
hypothesis divided by `N/log N` — is of order `N · Σ_{n ≤ N} |Λ₃ N n|` up to the prime density, i.e.
`≫ N/log N` for any truncation `vaughanU N`, and the §2q `ℓ¹`-mass hypothesis is larger still.  The
saving the paper gets in §17.2 is *cancellation inside each fibre* (large-sieve / mean-value theorem
for the Dirichlet-polynomial-type sums), which the triangle inequality used in §2n/§2q throws away.
Both theorems are kept because they are true and they record which structures (kernel `κ`, smooth
weight) are *not* needed on the hypothesis side; the feasible target is `typeIII_secondMoment_o`,
equivalently the pair of `diagMass31` / `offDiag31` estimates.

Verification: `lake build` → *Build completed successfully (8801 jobs)*, 0 errors / 0 warnings,
0 `sorry`, 9 `axiom` declarations unchanged; `#print axioms` for the three new theorems →
`[propext, Classical.choice, Quot.sound]`.

Lean facts: `Real.sqrt_add_le_sqrt` does not exist — subadditivity of `√` is `sqrt_add_le_sqrt_add`
proved here via `Real.sqrt_le_iff` + `Real.mul_self_sqrt` + `nlinarith`; `add_le_add_left (h : a ≤ b) c`
in this build yields `c + a ≤ c + b` but the elaborator reordered the sum in a way that broke `.trans`,
so pin the inequality with an explicit `have ... := add_le_add (le_refl _) (le_abs_self _)`;
`Tendsto.add` again gives `𝓝 (0 + 0)` and needs `by simpa only [add_zero]`.


## §2s: `paramP` ↔ `vaughanU` is an exact substitution, not a mathematical conflict

`Goldbach/PerronTypeIReduction.lean` now 1724 lines.  Reading the two definitions side by side
resolves the open question from §2p:

* `paramP N := arcCutoff N = exp((log N)^(1/4))` — `Chapter7_MajorArcs.lean:25`, `Definitions.lean:223`
* `vaughanU N := Real.sqrt (arcCutoff N)` — `Chapter14_Vaughan.lean:26`

so `U = √P` holds *definitionally* (paper Definition 14.5).  Proved here:

* `one_le_paramP (N) : 1 ≤ paramP N` (all `N : ℕ`, using `Real.log_zero` for `N = 0`)
* `vaughanU_eq_sqrt_paramP` / `paramP_eq_vaughanU_sq` : `U = √P` and `P = U²` (`Real.sqrt_le_iff`,
  `Real.sq_sqrt`, `paramP_pos`)
* `vaughanU_le_paramP (N) : vaughanU N ≤ paramP N`
* `log_vaughanU (N) : Real.log (vaughanU N) = Real.log (paramP N) / 2` (`Real.log_sqrt`)

Consequence for the merge of the `vaughanU`-based Perron modules onto `origin/main`: the substitution
is exact and every logarithmic loss converts by a factor `1/2` in `L = log N`, so `PerronCentered*`,
`PerronCoefficient*`, `PerronProduct*` and the `PerronD31` edits do **not** require re-deriving their
analysis to sit on the upstream base — they need `U` rewritten as `√P` (or upstream's `P` rewritten as
`U²`) plus a check, per module, that the *exponent* chosen for the truncation is still the one the
estimates of that module need.  The remaining decision is which symbol the merged tree should use as
primitive; it is a naming convention, not a change of mathematics.

Verification: `lake build` → *Build completed successfully (8801 jobs)*, 0 errors / 0 warnings,
0 `sorry`, 9 `axiom` declarations unchanged; the five new lemmas print
`[propext, Classical.choice, Quot.sound]`.


## §2s2: the measured cost of the `vaughanU` / `paramP` unification

Five further lemmas (`Goldbach/PerronTypeIReduction.lean`, now 1752 lines):
`tendsto_paramP_atTop`, `tendsto_vaughanU_atTop`, `rpow_vaughanU_le_rpow_paramP`
(`U^a ≤ P^a` for `0 ≤ a`, via `Real.rpow_le_rpow`), and
`eventually_abs_M1U_paramP_le_one` / `eventually_abs_M1U_vaughanU_le_one`.

Evidence gathered while measuring the merge (on the scratch branch `perron-rebase-attempt`, *not*
merged): the single remaining error there is `PerronCenteredResidue.lean:843`, where my
`centeredDoublePole_one_o_of_NL` is stated with `M1U (vaughanU N)` but upstream's
`doublePole_one_o_of_NL` is stated with `M1U (paramP N)`.  `M1U U = Σ_{0 < d ≤ ⌈U⌉} μ(d)/d`
(`Chapter14_Vaughan.lean:52`) is the *Mertens cutoff sum*, so §2s + §2s2 show the choice is
invisible to every argument that only uses `|M1U| ≤ 1` (or `M1U → 0`, or a polynomial rate in the
cutoff): both parameters tend to infinity, `1 ≤ U ≤ P`, and the Mertens bound holds for either.
Only statements that pin the cutoff's *exact value* — e.g. `U·V = P`, `log U = (log P)/2` — differ.

Measured scope of the two directions (`grep -c "M1U (vaughanU"` / `"M1U (paramP"`):

* `M1U (vaughanU …)`: 19 files, led by `PerronCoefficientKernel` 89, `PerronCenteredHorizontal` 62,
  `PerronCenteredResidue` 32, `PerronCoefficientError` 36, `PerronProductSecondClass` 26,
  `PerronCoefficientPoleBounds` 27, `PerronCoefficientSmoothing` 22, `Chapter14b_Lambda1Mean` 17.
* `M1U (paramP …)`: 4 files — `PerronD31` 213, `Chapter18_PoleCancellation` 91,
  `Chapter19c_V31Difference` 39, `Chapter19_ZeroResidual` 12.

So converging on `paramP` means editing ~460 sites in my modules; converging on `vaughanU` means
~355 sites in upstream's files; either way the lemmas above are what the seams need.  Nothing was
merged on this point and `perron-contour-synthesis` / `perron-rebase-attempt` are unchanged by it.

Verification: `lake build` → *Build completed successfully (8801 jobs)*, 0 errors / 0 warnings,
0 `sorry`, 9 `axiom` declarations.  `#print axioms`: `tendsto_paramP_atTop`,
`tendsto_vaughanU_atTop`, `rpow_vaughanU_le_rpow_paramP` → `[propext, Classical.choice, Quot.sound]`;
`eventually_abs_M1U_paramP_le_one`, `eventually_abs_M1U_vaughanU_le_one` → *additionally*
`pnt_effective`, inherited from the existing theorem `M1U_tendsto_zero_real`
(`Chapter14b_Lambda1Mean.lean:681`).  That is expected and adds no new axiom: the Mertens bound is
itself one of the literature inputs the package keeps as an axiom.

## §2t: what the rebase probe actually measured (branch `perron-rebase-attempt`, commit `40d2923`)

The vaughanU-based Perron modules were replayed on top of the current `origin/main` and built,
to replace the "≈460 vs ≈355 occurrences" estimate with facts. Two breakages blocked the build
and both are bookkeeping, not mathematics:

1. `PerronCoefficientSmoothing.lean:2` imported `Goldbach.Chapter19_ZeroResidualCore`, a module
   that only ever existed on the pre-rebase baseline. Lake rejects the whole import graph in that
   case, so `PerronAxiomReduction` and `Goldbach.lean` never started — an earlier per-module probe
   had therefore under-reported the damage. The module needs one name from it, `R1`, which upstream
   defines at `Chapter19_ZeroResidual.lean:23`; the import was repointed there. (`perronVKDelta`,
   which the old split file carried, lives on this branch in `PerronCoefficientPoleBounds.lean`,
   so nothing else moved.)
2. `centeredDoublePole_one_o_of_NL` needed `doublePole_one_o_of_NL`, which upstream states with
   `M1U (paramP N)` (`PerronD31.lean:2018`). In that proof `paramP` enters only through the
   dominating sequence `36·|C₃|·paramP·L⁴/N → 0` (via `sum_kappa_Icc_le_P`, `one_add_PhiConst_le`,
   `residuePhiDeriv_one_norm_le`) and never through the `M1U` argument, which is used only via the
   eventual bound `|M1U| ≤ 1`. So `doublePole_one_o_of_NL_vaughanU` is the identical argument with
   the `M1U` argument replaced and its boundedness obtained from
   `M1U_tendsto_zero_real.comp (tendsto_sqrt_atTop.comp arcCutoff_tendsto_atTop)` — i.e. `U = √P → ∞`
   from §2s. Nothing had to be re-estimated.

After those two commits `PerronCenteredResidue`, `PerronCoefficientSmoothing`,
`PerronAxiomReduction` and `Goldbach.lean` all build. **The rebased branch is still not green**:
`PerronCenteredHorizontal.lean` has 7 errors, 6 of which are one missing vaughanU variant of
`PerronD31.lean:5340 horizontal_coeff_bound_eventually` (that lemma likewise uses `paramP` only
inside `M1U`, so a 35-line variant covers all six), and the 7th is that upstream
`tildeD31` (`Chapter18_PoleCancellation.lean:68`) is paramP-based while the centered files spell
the same coefficient with `vaughanU`. The choice is now precisely priced: unifying the three
centered files on `paramP` edits 162 occurrences (`PerronCenteredContour` 55,
`PerronCenteredHorizontal` 62, `PerronCenteredResidue` 45) with no new mathematics; keeping
`vaughanU` needs vaughanU variants of 2 helper lemmas plus that coefficient spelling.

This probe does not change the state of this branch: `perron-typei-on-main` remains the green
line, `Vmin_31_perron_axiom` remains an axiom, and the real gap is still the fibre-mean-value
input named as `typeIII_secondMoment_o` in §2r. Appendix B.3 is worth citing here: the paper
controls the Perron truncation error by the pointwise bound `|c_n^{(3,1)}| ≪ N log²N` and
`Σ_n |a_n| n^{-c} ≪ N^{1+ε''}` with `T = N^{1+ε}`, `c = 2+ε'`, giving `N^c P L²/T = o(N/L²)` —
it never asks for `Σ_q ‖a₃₁‖ = o(N/L)`, which is why the §2n/§2q total-mass hypotheses are
stronger than the paper needs and are dead ends rather than targets.

## §2u: the rebase probe changes the question — upstream already ships a centered contour chain

Checking which files exist on `origin/main` (rather than assuming they were all mine) shows that
commit `a60dfde` ("Add Perron contour-shift machinery; reduce Vmin_31_perron_axiom to major-arc
core") already adds the seven `Goldbach/PerronCentered*.lean` files — `Kernel`, `Estimate`,
`Truncation`, `R1`, `Residue`, `Horizontal`, `Contour` — spelled with `M1U (paramP N)`. The
rebased copy of my chain differs from upstream's only in that spelling and in the lemmas I added:

```
git diff --stat origin/main perron-rebase-attempt -- Goldbach/PerronCentered{Contour,Horizontal,Residue}.lean
 Contour    | 114 +++++++++-----------
 Horizontal | 124 +++++++++-----------
 Residue    | 178 +++++++++++++++++++++-------
```

So the §2t framing was still too generous: the `paramP`/`vaughanU` question is not "which symbol
do we use in my files", it is "which of two overlapping implementations of the same contour-shift
argument we keep". Upstream's is paramP-based and complete; mine is vaughanU-based and adds the
centered-kernel residue/rate refinements used by §2o–§2s. The 7 remaining errors in
`PerronCenteredHorizontal.lean` are precisely the seams where my (vaughanU) statements meet
upstream's (paramP) objects — `tildeD31_explicitPart` at lines 300–333 — not mathematics.

Decision this leaves for the user, now with evidence attached: adopt upstream's centered chain and
port only my additive lemmas onto it (the §2t swap is 162 occurrences of *statement text*, so it
changes which propositions are recorded, not merely their names), or keep mine and add the two
vaughanU helper variants. Either way no new analysis is required; `Vmin_31_perron_axiom` and the
§2r gap `typeIII_secondMoment_o` are untouched by this choice.

## §2v: the exact remaining bridge to `Vmin_31_perron_axiom` (found while auditing §2u)

`Goldbach/PerronCenteredContour.lean:542` holds a genuinely proved theorem, conditional only on
the geometry of the contour:

```
centeredTildeD31_phi_contour_sub_R1_o_of_NL
  (a b T : ℝ) (h2 : a < (2:ℂ).re ∧ (2:ℂ).re < b ∧ -T < (2:ℂ).im ∧ (2:ℂ).im < T)
  (h1 : … (1:ℂ) …) (hρ : ∀ ρ ∈ zetaZeros, …) (h1ρ : ∀ ρ ∈ zetaZeros, …) :
  Tendsto (fun N => ‖rectBoundary (fun s => tildeD31 N s * centeredResiduePhiExt N s) a b T / (2πi)
      - centeredR1 N‖ / (N / logN N)) atTop (𝓝 0)
```

proved from `centeredNonR1_residue_o_of_NL` plus the residue identity
`∮/(2πi) − centeredR1 = centeredExplicitResidue + centeredRhoResidue`. So the *residue* half of
Appendix B's route is already a theorem, not an assumption. `Vmin_31_perron_axiom` differs from it
by exactly one identification: replacing the rectangle boundary integral of
`tildeD31 · centeredResiduePhiExt` by the finite Dirichlet-polynomial side `VminComp (majorArcs N) N 3 1`,
and `centeredR1` by `R1`. That is the Perron-formula step, which the §2 chain already provides for
the non-centered kernel (`perron_representation_axiom` is gone from
`#print axioms strong_goldbach_conjecture`). The next concrete construction is therefore a
centered version of that identification — same shape as §2h–§2n, with the centered kernel and
these four geometric hypotheses discharged by choosing e.g. `a = 1/2`, `b = 3`, `T = N^(1+ε)`;
it is the last step that could turn `Vmin_31_perron_axiom` into a theorem without any new analytic
input beyond what is already in the repo.

## §2w: §2v's bridge is not available as stated — the Perron representation on main is only `O(N·P)`

Following up §2v with the actual statements (rather than the file names) changes the conclusion.
What exists on `origin/main`:

* `PerronD31.lean:3037 tildeD31_phi_contour_sub_R1_o_of_NL` — proved: for any rectangle straddling
  all poles, `‖rectBoundary (tildeD31·residuePhi) a b T / (2πi) − R1 N‖ = o(N/L)`.
* `PerronCenteredR1.lean:1253 centeredR1_sub_R1_o_of_NL` — proved.
* `PerronD31.lean:~3134 VminComp_eq_D31Conv_sub_major` — proved identity
  `VminComp (majorArcs N) N 3 1 = Σ_{m+n=N} D31Coeff N (m,n) − ∫_{majorArcs} F₃·E₁·e(−Nα)`.
* `PerronD31.lean:8262 Vmin_31_of_conv_and_major` — proved reduction of the axiom to
  `hconv : ‖Σ_{m+n=N} D31Coeff − R1 N‖ = o(N/L)` and `hmajor : ‖∫_{majorArcs} F₃·E₁·e(−Nα)‖ = o(N/L)`.
* `PerronRepresentation.lean:47 perron_representation` — the theorem that replaced
  `perron_representation_axiom` states only
  `‖V31 N − (1/(2πi))·D31 N 2·residuePhi N 2‖ = O(N·paramP N)`, proved from the crude bound
  `‖V31 N‖ ≤ N·P` plus `576·(N·P)`.

`grep VminComp` over `PerronD31.lean` finds no theorem connecting `VminComp` to `rectBoundary`, so
§2v's hoped-for composition is not there. More importantly the `O(N·P)` form cannot give an `o(N/L)`
conclusion (`N·P ≫ N/L`), which is the same obstruction §2n/§2q hit from the arithmetic side.

The honest gap, matching Appendix B.3: a **truncated Perron formula with explicit error kernel** for
the finite coefficients — `Σ_{n≤M} a_n = (1/2πi)∫_{c−iT}^{c+iT} A(s) M^s/s ds + a_M/2 +
O(M^c Σ_n |a_n| n^{−c} min(1, 1/(T|log(n/M)|)))`, instantiated at `a = D31Coeff N (·,N−·)`,
`c = 2+ε'`, `T = N^{1+ε}`, where the paper's pointwise bound `|c_n^{(3,1)}| ≪ N log²N` turns the
error into `N^c P L²/T = o(N/L²)`. Constructing that kernel estimate is the next paper-aligned
build; it is a finite, purely one-dimensional object (no residue theorem, no contour shift), so it
is independent of the paramP/vaughanU tangle in §2t/§2u. Until it exists, `Vmin_31_perron_axiom`
stays an axiom, and `#print axioms strong_goldbach_conjecture` correctly lists
`Cmin_o_of_N, Vmin_11_o_of_NL, Vmin_21_o_of_NL, Vmin_31_perron_axiom, pnt_effective, siegel_walfisz,
Goldbach.VK.vinogradov_korobov_L_bound` plus the three logical axioms.

### §2w addendum: the truncated-Perron kernel is partly in the repo already

Checking before writing anything new: the `min(1, ·)` error kernel and the endpoint bookkeeping are
not missing outright — `Goldbach/Chapter18c_TypeIPerron.lean`, `Goldbach/PerronContour.lean` and
`Goldbach/PerronLogMellinCoefficient.lean` contain that shape, and
`Goldbach/PerronCenteredTruncation.lean` proves the truncated-formula pieces
(`centeredPerronVert_truncation_endpoint:10`,
`centeredPerronEndpointError_uniform:80`,
`centeredPerronPhi_truncation_endpoint_uniform:253`,
`centeredPerronPhi_truncation_endpoint_paper_tendsto:430`,
`centeredPerronPhi_truncation_endpoint_tendsto:547`). So §2w's target is a composition with these,
instantiated at the `D31Coeff` convolution and paired with `Vmin_31_of_conv_and_major`
(`PerronD31.lean:8262`) — the question is whether the existing endpoint bounds are strong enough to
beat `N/L` (they are stated with the same `T`-dependent kernel the paper uses), not whether the
kernel exists. That is the first thing to test next: try
`calc`-composing `VminComp_eq_D31Conv_sub_major` + the truncation endpoint `tendsto` +
`tildeD31_phi_contour_sub_R1_o_of_NL` and see which side fails to close.

## §2x  `Vmin_31_perron_axiom` 的结论已归约为一条具名缺口（`d31_perronInversion_o`）

`Goldbach/PerronTypeIReduction.lean` 末尾（`end Goldbach.TypeIReduction` 之前）新增：

* `noncomputable def d31_perronInversion_o : Prop`，其中
  * `convD31 N   = Σ_{m≤N} Σ_{n≤N} [m+n=N] D31Coeff N (m,n)`（D31 系数卷积）
  * `majorInt N  = ∫_{majorArcs N} F3 N α · E1 N α · e(−Nα)`（主弧积分）
  * `perronVert N = vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (perronC N) (−N·logN N) (N·logN N) / (2πi)`
  缺口内容：`‖convD31 N − majorInt N − perronVert N‖ = o(N / log N)`。
* `theorem Vmin_31_perron_of_d31_perronInversion (h : d31_perronInversion_o)
  (hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1) : ‖VminComp (majorArcs N) N 3 1 − R1 N‖ = o(N / log N)`。

证明只用上游已证的 `tildeD31_phi_vertSegAsym_perronC_sub_R1_o_of_NL`（`PerronD31.lean:7056`）、
`VminComp_eq_D31Conv_sub_major` 和三角不等式 + `squeeze_zero_norm'`；**没有引入新公理**。
实测（`#print axioms`）：

    'Goldbach.TypeIReduction.Vmin_31_perron_of_d31_perronInversion' depends on axioms:
      [pnt_effective, propext, Classical.choice, Quot.sound]

即：`Vmin_31_perron_axiom` 的**全部内容**现在被压缩成一句话——
"把主弧上的二维卷积 `Σ_{m+n=N} D31Coeff` 认成中心 `c = perronC N` 处截断 Perron 竖直积分，
误差 `o(N/log N)`"。这正是论文 Appendix B.3 里由 `min(1, 1/(T|log(n/M)|))` 核误差给出的那一步
（取 `c = 2+ε'`、`T = N^{1+ε}`、逐点界 `|c_n^{(3,1)}| ≪ N log²N`，误差 `N^c P L²/T = o(N/L²)`）。
仓库里已有的 `min(1,·)` 型核机器在 `PerronCenteredTruncation.lean`（第 10/80/253/430/547 行）、
`Chapter18c_TypeIPerron.lean`、`PerronContour.lean`、`PerronLogMellinCoefficient.lean`；
下一步是把这些核与 `D31Coeff` 的逐点界对接，从而把 `d31_perronInversion_o` 变成定理。

**仍未消除任何公理**：`Vmin_31_perron_axiom` 原样保留在 `Goldbach/Axioms.lean`；
本节只给出"缺口 ⇒ 公理结论"的方向（这是可复用的归约，不是证明完成）。

## §2y 两条具名缺口闭合 `Vmin_31_perron_axiom` 的结论（与 §2x 衔接）

`Goldbach/PerronTypeIReduction.lean` 末尾新增：

* `noncomputable def majorArc_int_o : Prop` —— `‖∫_{majorArcs N} F3·E1·e(−Nα)‖ = o(N/log N)`。
* `theorem convD31_sub_R1_o_of_perronInversion_and_vert_and_major`：
  `d31_perronInversion_o` + 竖直段主项极限 + `majorArc_int_o` ⟹ `‖convD31 N − R1 N‖ = o(N/log N)`，
  即上游 `PerronD31.lean:8263 Vmin_31_of_conv_and_major` 的第一条假设。
* `theorem Vmin_31_of_d31_perronInversion_and_major`：由 `d31_perronInversion_o`、`majorArc_int_o`
  与 `hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1` 得出公理 `Vmin_31_perron_axiom` 的结论。

于是该公理被完全改写成两条可独立攻击的量化陈述：

1. `d31_perronInversion_o`（论文 Appendix B.3 的 Perron 核截断误差）。仓库已有材料：
   `PerronD31.lean:192 D31_perronVert_sum`、`:215 D31_perron_truncation`、
   `:293 D31_phi_perronVert_sum`（`residuePhi` 的 κ-加权叠加，把积分写成
   `Σ_k κ(N,k)/(N+k) · Σ_p D31Coeff N p · perronVert((N+k)/(m+n)) c T`）、
   `:50 D31_coeff_norm_sum_inv_sq_le`（`Σ ‖D31Coeff‖·(m+n)^{-2} ≤ 64 log⁴ N`）、
   `PerronCenteredTruncation.lean:430 centeredPerronPhi_truncation_endpoint_paper_tendsto`。
2. `majorArc_int_o`（主弧上 `F3·E1` 的积分界，属 Chapter19/20 的主弧机器）。

下一步 1 需先对齐的记号差：§2x 的 `perronVert N` 用
`PerronD31.lean:6424 vertSegAsym f c T₁ T₂ = I • ∫_{T₁}^{T₂} f (c+it) dt`，被积函数是
`tildeD31 N s * residuePhi N s`；而 `D31_phi_perronVert_sum` 的被积函数带 `/ s` 且用 `D31`
而非 `tildeD31`。两者在 `Re s = perronC N = 2 + log L / L` 上是否相等，是缺口 1 的形式化前提。

验证（实测）：`lake env lean Goldbach/PerronTypeIReduction.lean` 0 error，文件 `sorry` 计数 0。
**公理未删除、未削弱**：`Vmin_31_perron_axiom` 仍保留在 `strong_goldbach_conjecture` 的依赖列表中。

## §2z 缺口 1 的具体攻击路线（读码所得，含记号差的定位）

1. `residuePhi` 的定义（`Chapter18_PoleCancellation.lean:29`）是
   `Φ(N)(s) = Σ_{k} κ(N,k) · (N+k)^{s-1}`，因此
   `D31 N s · Φ(N)(s) = Σ_k κ(N,k)/(N+k) · D31 N s · (N+k)^s`：
   `1/(N+k)` 已经被 `Φ` 吸收，但 Perron 公式要求的 `1/s` **不在**这个乘积里。
   这正是 §2x 所用 `tildeD31_phi_vertSegAsym_perronC_sub_R1_o_of_NL`
   （被积函数 `tildeD31 N s * residuePhi N s`，无 `/s`）与
   `D31_phi_perronVert_sum`（`PerronD31.lean:293`，被积函数带 `/s`）之间的实质差：
   前者是"对数-Mellin / 导数型"核，后者才是标准 Perron 核。
   所以 §2x 的 `perronVert` 与卷积 `convD31` 之间不可能只差一个截断误差，
   缺口 1 若要按标准 Perron 路线闭合，必须换成带 `/s` 的核。
2. 仓库里**已经**存在带 `/s` 的核并完成同样事情的定理链：
   `centeredPerronPhi N c T`（`PerronD31.lean:8042`，`1/(2πi) · Σ_{k≥2} κ_complex · centeredPerronVert`）
   与 `V31_tendsto_centeredPerronPhi`（`PerronD31.lean:8048`），
   `centeredPerronPhi_truncation_endpoint_paper_tendsto`
   （`PerronCenteredTruncation.lean:430`：`‖centeredPerronPhi N (2+perronEps N/2) (N^(4+perronEps N)) − V31 N‖ = o(N/log N)`），
   以及围道移动识别 `centeredCoeffPhi_tildeD31_truncation_eq_paper`
   （`PerronCoefficientContour.lean:415`）和
   `V31_eq_kappa_sum / V31_eq_sum_convDiag / V31_sub_R1_eq_sum_convDiag`
   （`Chapter19b_V31Major.lean:123 / 514 / 541`）。
3. 因此**具体下一步**（不需要任何新数学，只需要同型拼接）：
   把 §2x/§2y 里的 `perronVert` 替换为
   `centeredPerronPhi N (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N))`，
   用 `centeredPerronPhi_truncation_endpoint_paper_tendsto` 给出
   `o(N/log N)` 的"截断反转"，再用 `VminComp_eq_D31Conv_sub_major` 与
   `V31_eq_sum_convDiag` 把 `V31 N` 与 `convD31 N − majorInt N` 对齐。
   这一步成功即得到 `d31_perronInversion_o` 的替代版本（从而 `Vmin_31_perron_axiom` 可被真正消去），
   失败点最可能落在 `V31` 的求和区间/权重与 `convD31`（`m+n=N` 对角）不一致，需要引入
   `V31_eq_abel`（`Chapter19b_V31Major.lean:641`）做 Abel 求和过渡。

本节为纯读码记录，未改动任何 `.lean` 文件；仓库仍为 §2x/§2y 提交后的绿态。

## §2z-补 `Vmin_31_perron_of_centeredAlt`（已提交）

新增 `centeredPerronAlt N := centeredPerronPhi N (2 + perronEps N / 2) (N ^ (4 + perronEps N))`
（标准 Perron 核，`1/s` 已含在 `centeredPerronVert` 内），并证明同型归约：

    (‖convD31 N − majorInt N − centeredPerronAlt N‖ = o(N/log N))
    → (‖centeredPerronAlt N − R1 N‖ = o(N/log N))
    → ‖VminComp (majorArcs N) N 3 1 − R1 N‖ = o(N/log N)

这条路线与 §2x 的区别在于核的归一化：§2x 的 `perronVert` 来自
`tildeD31_phi_vertSegAsym_perronC_sub_R1_o_of_NL`（无 `/s`），而本定理需要的两条假设
各自都有仓库内的候选来源——截断误差端已有
`PerronCenteredTruncation.lean:430 centeredPerronPhi_truncation_endpoint_paper_tendsto`，
`V31` 与卷积/对角线的识别端已有 `Chapter19b_V31Major.lean:123/514/541/641`。

验证：`lake env lean Goldbach/PerronTypeIReduction.lean` 0 error，`sorry` 计数 0；
公理未删除、未削弱（`Vmin_31_perron_axiom` 仍在最终依赖列表中）。

## §2aa 论文 Appendix B.3 的"截断 Perron 表示"一半**已经是定理**

读码关键点：`Chapter16_LaplaceMellin.lean:26` 里
`V31 N := VminComp (majorArcs N) N 3 1` 是**定义级相等**，而仓库早已证明

    PerronCenteredTruncation.lean:430 centeredPerronPhi_truncation_endpoint_paper_tendsto :
      ‖centeredPerronPhi N (2 + perronEps N / 2) (N ^ (4 + perronEps N)) − V31 N‖ = o(N / log N)

（实测 `#print axioms` 只依赖 `propext / Classical.choice / Quot.sound`，**不依赖
`Vmin_31_perron_axiom`**，因此无循环论证）。把它与 `major_eq_conv_sub`
（`PerronD31.lean:8328`：主弧积分 = 卷积 − `VminComp`）拼接，得到本次新增定理

    convD31_sub_major_eq_centeredAlt_o :
      ‖convD31 N − majorInt N − centeredPerronAlt N‖ = o(N / log N)

于是 §2z 的 `Vmin_31_perron_of_centeredAlt` 不再需要这条假设，剩余唯一缺口命名为

    centeredPerronPhi_R1_o : ‖centeredPerronAlt N − R1 N‖ = o(N / log N)
    Vmin_31_of_centeredPerronPhi_R1 : centeredPerronPhi_R1_o → (Vmin_31_perron_axiom 的结论)

**诚实结论**：因为 `V31 = VminComp` 是定义级，且 Perron 表示方向已被证明，
`centeredPerronPhi_R1_o` 与原公理**互相等价**（另一方向由
`convD31_sub_major_eq_centeredAlt_o` + 三角不等式给出）。所以这一步没有减少假设数量，
但它把公理的**实际数学内容**精确定位为"围道移动后的极点贡献 = `R1`"这**一个**半边
（Perron 反转半边已完工），并且给出了候选起点：
`Chapter19b_V31Major.lean:541 V31_sub_R1_eq_sum_convDiag`（已证、公理干净）把
`V31 − R1` 写成显式和式，`Chapter19b_V31Major.lean:244/514/641` 是同族变形。

本次改动：`Goldbach/PerronTypeIReduction.lean` 顶部新增
`import Goldbach.PerronCenteredTruncation`（无环，该模块只 import `Goldbach.PerronCenteredR1`），
`centeredPerronAlt` 由 private 改为公开，新增上述 3 条声明。
验证：`lake env lean` 0 error、`sorry` 计数 0；公理未删除、未削弱。

## §2bb 找到并证明了关键事实：`Vmin_31_perron_axiom` **等价于**一条系数侧余项界

读码链（全部实测）：

1. `Chapter16_LaplaceMellin.lean:26` —— `V31 N := VminComp (majorArcs N) N 3 1`（定义级）。
   因此公理 `Vmin_31_perron_axiom`（`Chapter19_ZeroResidual.lean:644`）的语句就是
   `‖V31 N − R1 N‖ = o(N / log N)`。
2. `Chapter19c_V31Difference.lean:839 hpole`（**定理**）：极点层
   `‖poleLayerSum N‖ = o(N / log N)`，无额外假设。
3. `Chapter19c_V31Difference.lean:879 Vmin_31_of_smooth`（**定理**，
   `#print axioms` 实测只依赖 `pnt_effective / propext / Classical.choice / Quot.sound`，
   **不依赖** `Vmin_31_perron_axiom`，故无循环）：光滑层 = `o(N/log N)` ⟹ 公理语句。
4. 本次新增 `Goldbach/PerronTypeIReduction.lean`：
   * `noncomputable def smoothLayer_o : Prop` ——
     `‖Σ_j κ(N,j)·smoothDiffCoeff N (N+j)‖ = o(N/log N)`，其中
     `smoothDiffCoeff N M = convDiag N M − zeroResidueCoeff N M − epsilonMPole N M`
     （`Chapter19c_V31Difference.lean:31`，即论文 Prop. 18.4b 的"字典"严格余项）。
   * `theorem Vmin_31_perron_stmt_of_smoothLayer (h : smoothLayer_o) : <公理语句>`。
   * `theorem smoothLayer_of_Vmin_31_perron_stmt (h : <公理语句>) : smoothLayer_o`
     （由 `V31_sub_R1_eq_pole_add_smooth` + `hpole` + `norm_sub_le` 夹逼）。

**结论（审计可复核）**：这两条定理给出
`smoothLayer_o ↔` "`Vmin_31_perron_axiom` 的语句"。也就是说， Perron 表示与围道移动
（§2aa 已证）+ 极点层留数（`hpole` 已证）已经把公理压缩到**唯一**剩下的解析内容：
`Σ_j κ(N,j)·smoothDiffCoeff N (N+j) = o(N/log N)` —— 一个纯系数侧、可有限计算的
加性卷积余项界（论文 §18.4b + §19.5 的"字典"估计）。

**未消除任何公理**：`smoothDiffCoeff` 在全库只有定义、没有任何估计
（`grep` 实测仅 `Chapter19c_V31Difference.lean:31` 一处 `def`），
`Vmin_31_perron_axiom` 原样保留在 `strong_goldbach_conjecture` 的依赖列表中。

本次改动：`PerronTypeIReduction.lean` 顶部新增 `import Goldbach.Chapter19c_V31Difference`
（无环：该模块只 import `Goldbach.Chapter19b_V31Major`）。
验证：`lake env lean Goldbach/PerronTypeIReduction.lean` 0 error、`sorry` 计数 0。

## §2cc 光滑层缺口的逐点充分条件

新增 `smoothLayer_o_of_sum_norm_o`：只要
`Σ_j ‖κ(N,j)‖·‖smoothDiffCoeff N (N+j)‖ = o(N / log N)`（论文 Prop. 18.4b 的量级，无相消），
即得 `smoothLayer_o`，从而（§2bb）得到 `Vmin_31_perron_axiom` 的语句。
证明只用 `Finset.norm_sum_le` 与 `norm_mul`。验证：`lake env lean` 0 error、`sorry` 0。

### §2dd — κ-加权对角层的成对展开（新增已证引理，无假设）

（`namespace Goldbach.TypeIReduction`）新增**定理**

```lean
theorem kappa_sum_convDiag_eq_pair_sum (N : ℕ) (hN : 2 ≤ N) :
    ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        (kappa N j : ℂ) * convDiag N (((N : ℤ) + j).toNat)
      = ∑ p ∈ D31Idx N, (kappa N (((p.1 : ℤ) + (p.2 : ℤ)) - (N : ℤ)) : ℂ) * D31Coeff N p
```

证明路线（纯有限组合重排，不涉及任何解析估计）：
`unfold convDiag` → `Finset.mul_sum` / `mul_ite` → `Finset.sum_comm` 交换
`Σ_j Σ_{(m,n)}` → 逐点把筛条件 `(p.1+p.2 : ℕ) = ((N:ℤ)+j).toNat` 化成
`((p.1:ℤ)+(p.2:ℤ)) − N = j`（用 `Int.toNat_of_nonneg` 与 `Int.ofNat_inj`）→
`← Finset.sum_filter` + 纤维单点集 `Finset.ext` → `Finset.sum_singleton`。

意义：`smoothLayer_o`（§2bb/§2cc，与公理 `Vmin_31_perron_axiom` 的语句等价）中的对角项
`Σ_j κ(N,j)·convDiag N (N+j)` 现在可以写成论文 §18.4b 的**成对系数和**
`Σ_{(m,n) ∈ D31Idx N} κ(N, m+n−N)·D31Coeff N (m,n)`，即余项估计的指标集已从
`ℤ`-区间换回 `(m,n)` 对；这为后续把 `smoothDiffCoeff` 的估计逐对展开做好了形式化准备。

实测（本文件所在提交）：
- `lake env lean Goldbach/PerronTypeIReduction.lean` → 0 error；`sorry` 计数 0（整棵 `Goldbach/` 亦为 0）。
- `lake build` → `Build completed successfully (8801 jobs)`。
- `#print axioms kappa_sum_convDiag_eq_pair_sum` → `[propext, Classical.choice, Quot.sound]`
  （**完全不依赖任何数论公理**）。
- 顶层 `#print axioms strong_goldbach_conjecture` 输出：
  'strong_goldbach_conjecture' depends on axioms: [Cmin_o_of_N,
   Vmin_11_o_of_NL,
   Vmin_21_o_of_NL,
   Vmin_31_perron_axiom,
   pnt_effective,
   propext,
   siegel_walfisz,
   Classical.choice,
   Quot.sound,
   Goldbach.VK.vinogradov_korobov_L_bound]

结论：§2dd 是**新证明的结构引理**；`Vmin_31_perron_axiom` 与其它未证明公理**原样保留、未删除、未削弱**。

### §2ee — 光滑层的完全显式恒等式与成对缺口 `pairResidual_o`

同一文件新增（全部为**已证定理**）：

1. `smoothLayer_sum_eq_pair_sub_residues (N) (hN : 2 ≤ N)`：
   `Σ_j κ(N,j)·smoothDiffCoeff N (N+j)`
   `= Σ_{(m,n) ∈ D31Idx N} κ(N,m+n−N)·D31Coeff N (m,n) − Σ_j κ(N,j)·zeroResidueCoeff N (N+j) − Σ_j κ(N,j)·epsilonMPole N (N+j)`。
   由 §2dd 的成对展开 + `smoothDiffCoeff` 定义（`convDiag − zeroResidueCoeff − epsilonMPole`）+ `Finset.sum_sub_distrib`。
2. `noncomputable def pairResidual_o : Prop`：上式右端的成对指标版本 = `o(N/log N)`。
3. `eventuallyEq_pairResidual_smoothLayer`（`=ᶠ[atTop]`）、
   `smoothLayer_o_of_pairResidual_o`、`pairResidual_o_of_smoothLayer_o`：
   即 **`pairResidual_o ↔ smoothLayer_o`**（§2bb 已证 `smoothLayer_o ↔` 公理语句）。
4. `Vmin_31_perron_of_pairResidual_o`：成对缺口 ⟹ `Vmin_31_perron_axiom` 的语句。

链路总结（三段合起来）：
`Vmin_31_perron_axiom 的语句` ⟺ `smoothLayer_o` ⟺ `pairResidual_o`，
且 `pairResidual_o` 的对角项已是论文 §18.4b 的 `(m,n)`-成对和，补偿项为 `zeroResidueCoeff` / `epsilonMPole`。
因此**尚未证明的解析内容被压缩到唯一一条显式系数界**：
`Σ_{(m,n)} κ(N,m+n−N)·D31Coeff N (m,n) − Σ_j κ(N,j)·(零留数 + ε极点)(N+j) = o(N/log N)`。
本仓库现有 `smoothDiffCoeff` 仍**只有定义、无任何量级估计**（全库检索无命中），故该界未被证明。

实测：`lake env lean` 0 error；`lake build` → `Build completed successfully (8801 jobs)`；
全树 `sorry` = 0。公理依赖：
'Goldbach.TypeIReduction.smoothLayer_sum_eq_pair_sub_residues' depends on axioms: [propext, Classical.choice, Quot.sound] 'Goldbach.TypeIReduction.Vmin_31_perron_of_pairResidual_o' depends on axioms: [pnt_effective, propext, Classical.choice, Quot.sound] 'Goldbach.TypeIReduction.eventuallyEq_pairResidual_smoothLayer' depends on axioms: [propext, Classical.choice, Quot.sound] 
即两条恒等/等价引理只用逻辑公理，`Vmin_31_perron_of_pairResidual_o` 仅额外用到 `pnt_effective`，
**不使用** `Vmin_31_perron_axiom`（无循环）。顶层公理集合未变动：`Vmin_31_perron_axiom` 等**原样保留、未删除、未削弱**。

### §2ff — 成对缺口的无相消逐点充分条件 + `zeroResidueCoeff` 检索结论

同文件新增定理 `pairResidual_o_of_sum_norm_o`：
若
`(Σ_{p ∈ D31Idx N} ‖κ(N,m+n−N)·D31Coeff N p‖ + Σ_j ‖κ(N,j)·zeroResidueCoeff N (N+j)‖
   + Σ_j ‖κ(N,j)·epsilonMPole N (N+j)‖) / (N/log N) → 0`，
则 `pairResidual_o`（从而 —— §2ee+§2bb —— `Vmin_31_perron_axiom` 的语句）成立。
证明只用 `norm_sub_le / norm_add_le / norm_sum_le / div_le_div_of_nonneg_right / squeeze_zero_norm'`
与 `ring` 重排，**不引入任何数论公理**。

检索证据（本轮实测）：`grep -rn "zeroResidueCoeff" Goldbach/*.lean` 只有
`Chapter19c_V31Difference.lean:26`（定义）、`:32`（`smoothDiffCoeff` 用到它）与文档注释命中，
**没有任何 `‖zeroResidueCoeff‖` / `Tendsto` 形式的估计**；`smoothDiffCoeff`、`D31Coeff` 侧同样
没有达到 `o(N/log N)` 所需的界。因此 §2ff 的条件目前是**未被满足**的开放目标，
`Vmin_31_perron_axiom` 仍作为公理存在（未删除、未削弱）。

实测：`lake env lean Goldbach/PerronTypeIReduction.lean` 0 error；`lake build` →
`Build completed successfully (8801 jobs)`；全树 `sorry` = 0；
`#print axioms pairResidual_o_of_sum_norm_o` → `[propext, Classical.choice, Quot.sound]`。

### §2gg — 缺口压缩到**两项比较**（ε-极点层由 `hpole` 定理消掉）

新的事实来源（本轮实测）：`Chapter19c_V31Difference.lean:566` 定义
`poleLayerSum N = ∑ j ∈ Icc (2−N) N, (κ N j : ℂ) * epsilonMPole N (N+j)`，
而同文件 `:839` 的 **`hpole` 是定理**：`‖poleLayerSum N‖ / (N/log N) → 0`。
也就是说 §2ff/§2ee 中的**第三项（ε-极点 κ-层）不需要任何假设**就已经是 `o(N/log N)`。

据此新增：

1. `noncomputable def pairZre_o : Prop`：
   `‖Σ_{(m,n) ∈ D31Idx N} κ(N,m+n−N)·D31Coeff N (m,n) − Σ_j κ(N,j)·zeroResidueCoeff N (N+j)‖ = o(N/log N)`
   —— 只剩**成对系数和**与**零点留数和**两项之差。
2. `pairResidual_o_of_pairZre_o`、`pairZre_o_of_pairResidual_o`：
   `pairZre_o ↔ pairResidual_o`（证明只用三角不等式 + `hpole` + 夹逼，`poleLayerSum` 展开是定义级）。
3. `Vmin_31_perron_of_pairZre_o`：`pairZre_o ⟹ Vmin_31_perron_axiom 的语句`。

因此现在的完整等价链是
`Vmin_31_perron_axiom 的语句 ⟺ smoothLayer_o ⟺ pairResidual_o ⟺ pairZre_o`，
**尚未证明的解析内容被压缩到唯一一条比较界**（论文 §19.5 的"字典"项）：

> `Σ_{(m,n) ∈ D31Idx N} κ(N, m+n−N)·D31Coeff N (m,n) − Σ_j κ(N,j)·zeroResidueCoeff N (N+j) = o(N/log N)`。

实测：`lake env lean` 0 error；`lake build` → `Build completed successfully (8801 jobs)`；全树 `sorry` = 0；
`#print axioms` 三条新定理均为 `[pnt_effective, propext, Classical.choice, Quot.sound]`
（**不含** `Vmin_31_perron_axiom`，故无循环；`pnt_effective` 来自 `hpole`）。
顶层公理集合未变动：`Vmin_31_perron_axiom`、`Cmin_o_of_N`、`Vmin_11_o_of_NL`、`Vmin_21_o_of_NL`、
`siegel_walfisz`、`vinogradov_korobov_L_bound` **原样保留、未删除、未削弱**。

补充检索（本轮）：`zetaZeros = zetaZerosUpTo zetaTruncRadius`，其成员条件是
`riemannZeta ρ = 0 ∧ ρ.re ∈ Icc (−1) 2 ∧ ρ.im ∈ Icc (−T) T`（`ZetaZeros.lean:262-268`），
**不含** `0 < ρ.re ∧ ρ.re < 1`；所以 Perron 路线里需要的临界带假设
`∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1` 等价于 Re=0 与 Re=1 两条零自由线，属深度解析内容，
本包装器内无法证明（保留为假设/参数，未伪造）。

### §2gg 收尾 — 完整等价链（新增定理 `pairZre_o_of_Vmin_31_perron_stmt`）

`Goldbach/PerronTypeIReduction.lean` 现在有

```
Vmin_31_perron_axiom 的语句 ⟺ smoothLayer_o ⟺ pairResidual_o ⟺ pairZre_o
```

（正向：`Vmin_31_perron_of_pairZre_o`；反向：`pairZre_o_of_Vmin_31_perron_stmt`。
中间环节分别由 §2bb、§2ee、§2gg 给出。）

`pairZre_o` 是链上**项数最少**的形式，也是本包装器里对论文 §19.5"字典"余项界的精确形式化目标：

> `\| Σ_{(m,n) ∈ D31Idx N} κ(N, m+n−N)·D31Coeff N (m,n) − Σ_j κ(N,j)·zeroResidueCoeff N (N+j) \| = o(N/log N)`

实测：`lake build` → `Build completed successfully (8801 jobs)`；全树 `sorry` = 0；
`#print axioms pairZre_o_of_Vmin_31_perron_stmt` → 'Goldbach.TypeIReduction.pairZre_o_of_Vmin_31_perron_stmt' depends on axioms: [pnt_effective, propext, Classical.choice, Quot.sound] 
（不使用 `Vmin_31_perron_axiom`）。顶层公理集合仍未变动。

---

## §2hh κ 权在模下无关紧要（`‖κ‖ ≤ 1`）——"无相消"路线被排除

追加于 `Goldbach/PerronTypeIReduction.lean`（namespace `Goldbach.TypeIReduction`，+80 行）：

1. `norm_kappaCast_le_one (N j) : ‖(kappa N j : ℂ)‖ ≤ 1`
   —— 由 `Complex.norm_real`、`Real.norm_eq_abs`、`kappaComplex_re`、`Complex.abs_re_le_norm`
   与 `norm_kappaComplex_le_one`（`Chapter14_Vaughan.lean:1578`，证明只用 `minorArcs N ⊆ [0,1]`）合成，
   不依赖任何未证假设。
2. `norm_kappaCast_mul_le`：`‖(κ : ℂ) * x‖ ≤ ‖x‖`。
3. `pairResidual_o_of_noKappa_sum_norm_o`：**去掉 κ** 的充分条件 —— 若
   `Σ_{(m,n)∈D31Idx N} ‖D31Coeff N (m,n)‖ + Σ_j ‖zeroResidueCoeff N (N+j)‖ + Σ_j ‖epsilonMPole N (N+j)‖ = o(N/log N)`
   则 `pairResidual_o`。
4. 推论链：`pairZre_o_of_noKappa_sum_norm_o`、`Vmin_31_perron_of_noKappa_sum_norm_o`
   （后者直接产出 `Vmin_31_perron_axiom` 的语句，且**不引用**该公理）。

意义（负结果，有证据）：因为 `‖κ‖ ≤ 1`，三角不等式路线**完全用不到 κ 平滑**——加权条件与不加权
条件等价（不加权严格更强）。而仓库里唯一的 D31 系数 ℓ¹ 输入是**带权**的
`D31_coeff_norm_sum_inv_sq_le`：`Σ ‖D31Coeff N p‖·(m+n)⁻² ≤ 64·log⁴ N`（`PerronD31.lean:50`）；
`D31Coeff N (m,n) = vaughanLambda3 N m * rhoWeight N n`（`PerronD31.lean:29`），去权后总量级为
`~ N·polylog`，远大于所需的 `o(N/log N)`。故"逐点界 ⇒ 求和"这条路线已被排除，缺口只能在
`pairZre_o` 的双和层面靠**主项相消**（论文 §19.5）解决。

实测：`lake build` → `Build completed successfully (8801 jobs)`；
项级 `sorry` = 0（`grep -rn "sorry" Goldbach/*.lean` 仅命中 `Chapter19_ZeroResidual.lean:577` 文档注释一处）；
`#print axioms Goldbach.TypeIReduction.pairResidual_o_of_noKappa_sum_norm_o` → `[propext, Classical.choice, Quot.sound]`；
`#print axioms Goldbach.TypeIReduction.Vmin_31_perron_of_noKappa_sum_norm_o` →
`[pnt_effective, propext, Classical.choice, Quot.sound]`（**不含** `Vmin_31_perron_axiom`）。
顶层 `#print axioms strong_goldbach_conjecture` 公理集合未变动。

---

## §2ii 缺口改写为"逐点 Perron 缺陷"的单和形式 `diagDefect_o`

追加于 `Goldbach/PerronTypeIReduction.lean`（namespace `Goldbach.TypeIReduction`，+52 行）：

- `noncomputable def diagDefect_o`：
  `‖Σ_{j ∈ [2−N, N]} κ(N,j)·(convDiag N (N+j) − zeroResidueCoeff N (N+j))‖ = o(N/log N)`
  —— 与 `pairZre_o` 相比只剩**一个**和式，被加项就是论文 §19.5 逐点 Perron 缺陷 `c(M) − Σ_ρ M^ρ/(L·ρ)`
  的 κ-加权层和。
- `diagDefect_layer_eq (N) (hN : 2 ≤ N)`：恒等式
  `Σ_j κ·(convDiag − zre) = (Σ_p κ·D31Coeff) − Σ_j κ·zre`（由 `mul_sub` + `Finset.sum_sub_distrib`
  + §2dd 的 `kappa_sum_convDiag_eq_pair_sum`）。
- `diagDefect_o_of_pairZre_o` / `pairZre_o_of_diagDefect_o`：用 `Tendsto.congr'` + 上述恒等式给出
  **双向等价**。
- `Vmin_31_perron_of_diagDefect_o`：由 §2gg 链条得到 `Vmin_31_perron_axiom` 的语句，**不使用**该公理。

于是完整链更新为

```
Vmin_31_perron_axiom 的语句 ⟺ smoothLayer_o ⟺ pairResidual_o ⟺ pairZre_o ⟺ diagDefect_o
```

`diagDefect_o` 是链上**最接近可攻击形式**的表述：只需对 `M = N + j`（`|j| ≤ N`）控制单个
`convDiag N M − zeroResidueCoeff N M`，再用 `‖κ‖ ≤ 1`（§2hh）与层和长度加权；但它仍要求主项相消，
仓库目前没有任何 `convDiag − zeroResidueCoeff` 的逐点或平均界（`zeroResidueCoeff` 除定义外无估计）。

实测：`lake build` → `Build completed successfully (8801 jobs)`；
`#print axioms Goldbach.TypeIReduction.diagDefect_o_of_pairZre_o` /
`pairZre_o_of_diagDefect_o` → `[propext, Classical.choice, Quot.sound]`；
`#print axioms Goldbach.TypeIReduction.Vmin_31_perron_of_diagDefect_o` →
`[pnt_effective, propext, Classical.choice, Quot.sound]`（**不含** `Vmin_31_perron_axiom`）。
顶层 `#print axioms strong_goldbach_conjecture` 公理集合未变动；项级 `sorry` = 0。

---

## §2jj 归约链打包成一条可机检的等价式

追加于 `Goldbach/PerronTypeIReduction.lean`（namespace `Goldbach.TypeIReduction`，+21 行）：

- `smoothLayer_o_iff_pairResidual_o`、`pairResidual_o_iff_pairZre_o`、`pairZre_o_iff_diagDefect_o`
  —— §2ee / §2gg / §2ii 两个方向的打包。
- `Vmin_31_perron_stmt_iff_diagDefect_o`：**`Vmin_31_perron_axiom` 的语句 ⟺ `diagDefect_o`**，
  两个方向都不引用该公理（依赖仅 `[pnt_effective, propext, Classical.choice, Quot.sound]`）。

即：`Vmin_31_perron_axiom` 可以等价替换为一条**只含显式系数**的估计
`Σ_{j∈[2−N,N]} κ(N,j)·(convDiag N (N+j) − Σ_{ρ∈zetaZeros} ζ′零重数/(L·ρ)·(N+j)^ρ) = o(N/log N)`，
不削弱任何东西；剩下的工作全部集中在"逐点 Perron 缺陷的主项相消"（论文 §19.5）。

实测：`lake build` → `Build completed successfully (8801 jobs)`；项级 `sorry` = 0；
`#print axioms Goldbach.TypeIReduction.Vmin_31_perron_stmt_iff_diagDefect_o` →
`[pnt_effective, propext, Classical.choice, Quot.sound]`（不含 `Vmin_31_perron_axiom`）；
顶层 `#print axioms strong_goldbach_conjecture` 公理集合未变动。

---

## §2kk `Vmin_31_perron_axiom` 的"留数/围道"半边已是无条件定理

追加于 `Goldbach/PerronTypeIReduction.lean`（namespace `Goldbach.TypeIReduction`，+45 行；新增
`import Goldbach.PerronD31`，无环：全仓库没有文件 import 本模块）：

- 关键发现：`zeta_zeros_critical_strip`（`Chapter19_ZeroResidual.lean:582`）是**定理**而非公理，
  于是 `PerronD31.lean:7056` 的
  `tildeD31_phi_vertSegAsym_perronC_sub_R1_o_of_NL` 可无条件使用（其证明组合
  `horizontal_positive/negative_perronC_tendsto_div_NL`（`PerronD31.lean:6924/6952`）与左右竖边估计）。
- `perronVertRight_o`（新定理）：
  `‖ vertSegAsym (λs, tildeD31 N s · residuePhi N s) (perronC N) (−N·L) (N·L) /(2πi) − R1 N ‖ = o(N/L)`
  —— 即"最右竖线（Re = perronC N > 2，在所有奇点右侧）已经给出 `R1 N`"。
- `perronConvBridge_o`（命名 Prop，**未证**）：算术对角和
  `Σ_{m+n=N} D31Coeff N (m,n)` 与上述竖线相差 `o(N/L)`，即论文 §19.5 的 Perron 表示步。
- `Vmin_31_perron_of_convBridge_and_major`：由 `perronConvBridge_o` +
  `∫_𝔐 F3·E1·e(−N·) = o(N/L)` 推出 `Vmin_31_perron_axiom` 的语句；
  证明只用 `Vmin_31_of_conv_and_major`（`PerronD31.lean:8263`）与 `perronVertRight_o`，
  **不引用该公理**。

故 `Vmin_31_perron_axiom` 的内容被切成两块：**Perron 表示桥**（`perronConvBridge_o`，待证的
"竖线 = 截断狄利克雷和"）与**主弧估计**（`∫_𝔐 F3·E1 = o(N/L)`）；留数计算与围道移动部分已落地。

实测：`lake build` → `Build completed successfully (8801 jobs)`；项级 `sorry` = 0；
`#print axioms Goldbach.TypeIReduction.perronVertRight_o` → `[pnt_effective, propext, Classical.choice, Quot.sound]`；
`#print axioms Goldbach.TypeIReduction.Vmin_31_perron_of_convBridge_and_major` → 同上（不含 `Vmin_31_perron_axiom`，
也未引入新公理）；顶层 `#print axioms strong_goldbach_conjecture` 公理集合未变动。

---

## §2ll 精确（无限高度）中心化 Perron 表示定理 —— 零公理依赖

追加于 `Goldbach/PerronTypeIReduction.lean`（namespace `Goldbach.TypeIReduction`，+36 行）：

- `centeredPerronVert_tendsto_convDiag (N M) (hM : 1 ≤ M) {c} (hc : 0 < c)`：
  `Tendsto (λ T, centeredPerronVert N M c T / (2πi)) atTop (𝓝 (convDiag N M))`
  —— 这就是论文附录 B §19.5 所说的 **Perron 表示**（中心跳变核 `(x+1/2)̂ − (x−1/2)̂`）的精确形式，
  对任意 `c > 0`、无需任何未证假设成立。证明组合 `PerronD31.lean:7933`
  (`centeredPerronVert_tendsto`)、`7915` (`centeredPerronVert_eq_sum`) 与 `convDiag` 定义。
- `centeredPerronVert_tendsto_rConv`：同一积分读出的其实是平移卷积系数
  `rConv N (M − N)`（用 `D31_diagonal_eq_rConv`，`PerronD31.lean:7957` + `← Finset.sum_filter`）。

与 §2kk 的关系：§2kk 把"最右竖线（`Re = perronC N`、有限高度 `T = N·log N`）= `R1 N + o(N/L)`"
变成定理；§2ll 把"同一类竖线在 `T → ∞` 极限下 = 算术对角系数 `convDiag N M`"变成定理。
因此 `perronConvBridge_o` 的剩余内容被精确定位为两笔误差之差：
(i) Perron 核的**截断误差** `perronEndpointError c T x`（`PerronCenteredTruncation.lean:10`
已给出逐点上界），(ii) `tildeD31 − D31` 的**亚纯模型差**（`PerronD31.lean:7140`
`tildeD31_sub_D31_phi_vertSegAsym_shift` 已在轮廓上把它写成显式积分）。

实测：`lake build` → `Build completed successfully (8801 jobs)`；项级 `sorry` = 0；
`#print axioms` 两条定理均为 `[propext, Classical.choice, Quot.sound]`（**不含任何解析公理**）；
顶层 `#print axioms strong_goldbach_conjecture` 公理集合未变动。

## §2mm  Perron 桥的二段拆分（truncation + model/shift），2026-12-06

在 `Goldbach/PerronTypeIReduction.lean`（namespace `Goldbach.TypeIReduction`）追加 §2mm，把 §2kk 命名的
`perronConvBridge_o` 精确拆成两条可分别攻关的命名 Prop，并证明其中一条可归约到**纯显式数值估计**。

新增定义（均为 Prop，未证，原样保留为缺口）：
- `endpointSum_o`：`(Σ p ∈ D31Idx N, ‖D31Coeff N p‖·(perronEndpointError 3 (N·logN N) ((N+1/2)/(m+n)) + perronEndpointError 3 (N·logN N) ((N−1/2)/(m+n)))) = o(N/logN)`。
  `perronEndpointError c T y` 是定义级式子 `if y = 1 then 2·arctan(c/T) else 2·(exp(c·log y)/|log y|/T)`
  （`PerronContour.lean:1184`），所以这条缺口不含任何复分析隐藏内容，只是 `vaughanLambda3`、`rhoWeight`
  的一个 ℓ¹ 型和估计。
- `perronTruncDiag_o`：`‖convDiag N N − perronConvCentered N‖ = o(N/logN)`，其中
  `perronConvCentered N = centeredPerronVert N N 3 (N·logN N)/(2πi)`（真实 Dirichlet 级数 `D31` 的有限高度中心 Perron 积分）。
- `d31ModelDiff_o`：`‖perronConvCentered N − perronConvRight N‖ = o(N/logN)`，其中 `perronConvRight N` 是
  §2kk 里 `tildeD31·residuePhi` 在移动后直线 `Re = perronC N` 上的积分项。这条承载解析延拓/零点free区域/留数
  计算，即论文 §15–§17 的内容。

新增定理（全部已验证、无 sorry、不使用任何 Perron/Type-I 公理）：
- `vaughanLambda3_zero`、`rhoWeight_zero`、`D31Coeff_eq_zero_of_le_zero`：边界指标 `m = 0` 或 `n = 0` 时
  `D31Coeff N (m,n) = 0`（用 `vaughanU_pos`、`Nat.Prime 0 = False`）。
- `convDiagRange_eq_convDiag (N) (hN : 1 ≤ N)`：`Vmin_31_of_convAnd_major` 里出现的
  `Σ m ∈ range(N+1), Σ n ∈ range(N+1), (if m+n=N then D31Coeff N (m,n) else 0)` **恒等于** `convDiag N N`
  （`Finset.sum_subset` + 零边界项）。至此 Perron 桥的算术端可以自由选择两种写法。
- `centeredPerronVert_convDiag_le_endpointSum (N) (hN : 1 < N)`（无条件）：
  `‖centeredPerronVert N N 3 (N·logN N) − (2πi)·convDiag N N‖ ≤` 上述显式端点误差和。
  证明只用 `centeredPerronVert_truncation_endpoint`（`PerronCenteredTruncation.lean:10`）与
  `perronEndpointWeight_centered_sub`（`PerronD31.lean:7850`，中心权重差 = 对角示性函数）。
- `perronTruncDiag_o_of_endpointSum_o`：**`endpointSum_o ⟹ perronTruncDiag_o`**（除以 `2πi` 是压缩的，
  `‖2πi‖ = 2π ≥ 1`），故 Perron 截断半边被完全归约为一条显式数值估计。
- `perronConvBridge_o_of_trunc_and_model`：`perronTruncDiag_o ∧ d31ModelDiff_o ⟹ perronConvBridge_o`
  （三角不等式 + `convDiagRange_eq_convDiag` 的 `Tendsto.congr'` 改写）。

审计（实测）：
- `lake build` → `Build completed successfully (8801 jobs)`；`grep -rn "sorry" Goldbach/*.lean | wc -l` → `1`
  （唯一命中仍是 `Chapter19_ZeroResidual.lean:577` 的文档注释文本，非项级 sorry）。
- `#print axioms`：`convDiagRange_eq_convDiag`、`centeredPerronVert_convDiag_le_endpointSum`、
  `perronTruncDiag_o_of_endpointSum_o`、`perronConvBridge_o_of_trunc_and_model` 均只依赖
  `[propext, Classical.choice, Quot.sound]`；`Vmin_31_perron_of_convBridge_and_major` 依赖
  `[pnt_effective, propext, Classical.choice, Quot.sound]`。以上都不含 `Vmin_31_perron_axiom`。
- 公理文件零改动：`git diff --stat HEAD~5 HEAD -- Goldbach/Chapter19_ZeroResidual.lean
  Goldbach/Chapter20b_TypeITargets.lean Goldbach/Chapter18_PoleCancellation.lean Goldbach/Literature.lean
  Goldbach/Chapter9a_VKUniform.lean` 为空；全仓 `^axiom ` 计数仍为 12。

结论：`Vmin_31_perron_axiom` 的语句现在被切成三块**显式**缺口
`endpointSum_o`（纯数值 ℓ¹ 估计）、`d31ModelDiff_o`（围道移动 + `D31 = tildeD31` 模型比较）、
以及主弧估计 `∫_𝔐 F3·E1·e(−N·) = o(N/logN)`；三块都不是公理，且第一块已有无条件上界引理支撑。
仍未消除任何公理：顶层 `strong_goldbach_conjecture` 的公理集合保持不变。

## §2nn  `Cmin_o_of_N` 的逐分量显式化（Theorem 19.8 侧），2026-12-06

在 `Goldbach/PerronTypeIReduction.lean` 追加 §2nn，把公理 `Cmin_o_of_N`
（`Chapter19_ZeroResidual.lean:649`）的**语句**命名并拆成可独立攻关的显式缺口。

新增命名（`Cmin_stmt` 与公理语句逐字相同；`cminComp_o i j`、`cminSmall_o`、`c11MajorArcMainTerm_o`
均为 Prop 缺口，未证，原样保留）：
- `Cmin_stmt : Prop` = `Tendsto (fun N => ‖Cmin (majorArcs N) N‖/(N:ℝ)) atTop (𝓝 0)`。
- `cminComp_o i j : Prop` = `‖CminComp (majorArcs N) N i j‖ = o(N)`；`cminSmall_o : Prop` = `CminSmall = o(N)`。
- `c11MajorArcMainTerm_o : Prop` = 主弧积分 `∫_𝔐 F1·F1·e(−N·)` 与经典计数
  `Σ_{m+n=N} Λ₁(m)Λ₁(n)` 之差为 `o(N)`（论文 §16 引用的 "standard major-arc estimate,
  Type I form of Theorem 13.5"）。

新增定理（全部已验证、无 sorry、不使用 `Cmin_o_of_N` 或任何 Perron/Type-I 公理）：
- `Cmin_stmt_of_components_and_small`：`Cmin_stmt` 由「九个分量都 `o(N)` + `V`-尾 `o(N)`」推出
  （复用 §2b 的 `Cmin_o_of_N_of_nine_components`）。
- `cminComp_o_of_nine` / `Cmin_stmt_of_nine_named`：把 `∀ p ∈ compNine` 的量化假设**展开为九条独立命名估计**
  `(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,1),(3,2),(3,3)`（`compNine` 是显式 Finset，用 `simp only [mem_insert,
  mem_singleton]` + `rcases` 逐情形）。
- `Cmin_stmt_iff_spectral`：`Cmin_stmt ↔` 归一化有限谱和 `Σ_{q ∈ convBox N} Λ(q.2)Λ(q.1−q.2)κ(N,q.1−N) = o(N)`
  （即 §2b 的 `Cmin_o_of_N_iff_spectral`，改写为命名形式；双向都未引用公理）。
- `cminComp_o_1_1_of_major`：`(1,1)` 分量 ⟸ `c11MajorArcMainTerm_o`（`Chapter20b:293` 的
  `C11_classical_count`，其本身无条件）。
- `Cmin_stmt_of_eight_and_major_and_small`：因此 `Cmin_o_of_N` 的语句由
  **八个剩余分量估计 + `c11MajorArcMainTerm_o` + `cminSmall_o`** 推出，共十条显式缺口。

审计（实测）：
- `lake build` → `Build completed successfully (8801 jobs)`；`sorry` 计数仍为 1（文档注释文本）。
- `#print axioms`：`cminComp_o_of_nine`、`Cmin_stmt_of_nine_named`、`Cmin_stmt_iff_spectral`、
  `cminComp_o_1_1_of_major`、`Cmin_stmt_of_eight_and_major_and_small` 全部只依赖
  `[propext, Classical.choice, Quot.sound]` —— 即 C-侧归约链完全不碰解析公理。
- 公理本身未被删除或修改，顶层 `strong_goldbach_conjecture` 的公理集合不变。

## §2oo  Type-I 公理 `Vmin_11_o_of_NL` / `Vmin_21_o_of_NL` 的显式拆分，2026-12-06

在 `Goldbach/PerronTypeIReduction.lean` 追加 §2oo。

命名（均为缺口 Prop，未证，原样保留）：`Vmin_11_stmt`、`Vmin_21_stmt`（与两条公理
`Chapter20b_TypeITargets.lean:264/268` 的语句逐字相同）、`d11Diag_o`、`v11MajorArc_o`、
`v21WholeCircle_o`、`v21MajorArc_o`。

新增定理（已验证、无 sorry、不使用任何公理）：
- `Vmin_11_stmt_of_named`：`d11Diag_o ∧ v11MajorArc_o ⟹ Vmin_11_stmt`（复用 Chapter20b 的
  `Vmin_11_of_conv_and_major`，改写成命名形式）。
- **`VminComp_21_eq_integral01_sub_major`（新证明）**：无条件恒等式
  `V_𝔪^{(2,1)} = ∫_{[0,1]} F2·E1·e(−N·) − ∫_𝔐 F2·E1·e(−N·)`，
  按 Chapter20b 中 `(1,1)` 版本的同一套证明骨架构造（`Continuous.integrableOn_Icc`、
  `measurableSet_majorArcs`、`MeasureTheory.setIntegral_sdiff`、`integral01_eq_setIntegral`，
  分量 `if` 用 `simp only [if_neg, if_true]` 归约）。
- **`Vmin_21_stmt_of_wholecircle_and_major`（新归约）**：`v21WholeCircle_o ∧ v21MajorArc_o ⟹ Vmin_21_stmt`。
  在此之前 `Vmin_21_o_of_NL` 在整个包里**没有任何拆分引理**（只有 `Vmin_21_target := Vmin_21_o_of_NL`），
  现在它的内容被精确切成「整圆积分 = o(N/L)」与「主弧积分 = o(N/L)」两条显式估计。

审计（实测）：`lake build` → `Build completed successfully (8801 jobs)`；`sorry` 计数仍为 1（文档注释）；
`#print axioms`：`VminComp_21_eq_integral01_sub_major`、`Vmin_21_stmt_of_wholecircle_and_major`、
`Vmin_11_stmt_of_named` 均只依赖 `[propext, Classical.choice, Quot.sound]`。
四条顶层公理（`Vmin_31_perron_axiom`、`Cmin_o_of_N`、`Vmin_11_o_of_NL`、`Vmin_21_o_of_NL`）本身依旧保留、
未被修改，顶层 `strong_goldbach_conjecture` 的公理集合不变。

## §2pp  把 `(2,1)` 的整圆项化为纯算术系数（论文 §15.4 路线），2026-12-06

在 `Goldbach/PerronTypeIReduction.lean` 追加 §2pp。

新增定理（已验证、无 sorry、不依赖任何解析公理）：
- **`integral01_F2E1_e_eq_rConvV21_zero`（新证明，无条件）**：整圆正交性给出
  `∫₀¹ F2·E1·e(−Nα) dα = rConvV21 N 0 = Σ_{n+p=N} Λ₂(n)·ρ_p`。
  按 Chapter20b 的 `integral01_F1E1_e_eq_rConvV11_zero` 同构克隆：用现成的逐点重索引引理
  `F2_E1_e_reindex`（`Chapter20b_TypeITargets.lean:79`）+ `integral01_orthogonality` +
  `intervalIntegral.integral_finsetSum` + `Finset.sum_eq_single`。
- 新缺口命名 `rConvV21Zero_o : Prop` = `‖rConvV21 N 0‖ = o(N / logN)`（纯算术系数估计，未证，保留）。
- **`v21WholeCircle_o_of_rConv`**：`rConvV21Zero_o ⟹ v21WholeCircle_o`（把 §2oo 的解析缺口换成算术缺口）。
- **`Vmin_21_stmt_of_coeff_and_major`**：`rConvV21Zero_o ∧ v21MajorArc_o ⟹ Vmin_21_stmt`，
  即公理 `Vmin_21_o_of_NL` 的语句现在被归约为「一条显式有限卷积系数上界 + 一条显式主弧积分估计」。

审计（实测）：`lake build` → `Build completed successfully (8801 jobs)`；`sorry` 计数仍为 1（文档注释）；
`#print axioms`：以上三条均只依赖 `[propext, Classical.choice, Quot.sound]`。
公理 `Vmin_21_o_of_NL` 未被删除或修改，顶层 `strong_goldbach_conjecture` 的公理集合不变。

## §2qq — the Perron bridge as ONE paper-level contour-move gap (`contourShift_o`)

New in `Goldbach/PerronTypeIReduction.lean` (namespace `Goldbach.TypeIReduction`):

* `noncomputable def contourShift_o : Prop` —
  `Tendsto (fun N => ‖convDiag N N - perronConvRight N‖ / (N / logN N)) atTop (𝓝 0)`, i.e. Appendix B
  §19.5's single statement "the arithmetic diagonal equals the moved-line Perron integral
  (`tildeD31 * residuePhi` on `Re = perronC N`, truncated at `± N logN N`) up to `o(N / L)`".
* `theorem contourShift_o_of_trunc_and_model : perronTruncDiag_o → d31ModelDiff_o → contourShift_o`.
* `theorem perronConvBridge_o_of_contourShift : contourShift_o → perronConvBridge_o`
  (uses the unconditional `convDiagRange_eq_convDiag` from §2mm).
* `theorem Vmin_31_perron_of_contourShift_and_major` — the statement of `Vmin_31_perron_axiom`
  (`Tendsto ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / (N / logN N)`) from **one** analytic gap
  (`contourShift_o`) plus the major-arc estimate `∫_𝔐 F3 * E1 * e(-N·) = o(N / L)`.

Why the §2mm split was replaced as the working formulation (quantitative negative result, recorded rather
than hidden): `endpointSum_o` bounds the centred truncation error by
`perronEndpointError 3 (N logN N) y = 2 * (exp (3 * log y) / |log y| / (N logN N)) = 2 y³ / (|log y| N logN N)`
(`PerronContour.lean:1184`) at `y = (N ± 1/2)/(m + n)`.  For the off-diagonal box indices `y` is of order
`N`, so a *single* summand already exceeds `N / logN N`; the only weighted `ℓ¹` input in the repository is
`D31_coeff_norm_sum_inv_sq_le : ∑ p ∈ D31Idx N, ‖D31Coeff N p‖ * (p.1 + p.2)⁻¹ ^ 2 ≤ 64 * logN N ^ 4`,
which cannot pay for a `y³ = N³/(m+n)³` factor.  So `endpointSum_o` is a too-strong (probably false)
hypothesis and is kept only as the refinement `perronTruncDiag_o_of_endpointSum_o`; the sound target is
`contourShift_o`, which folds the truncation into the contour deformation exactly as the paper does.

Verification actually run:

* `lake build` → `Build completed successfully (8801 jobs).`
* `lake env lean Goldbach/PerronTypeIReduction.lean` → exit 0, no errors in the new section.
* `grep -rn "sorry" --include=*.lean Goldbach/ | wc -l` → 1, the pre-existing prose match at
  `Chapter19_ZeroResidual.lean:577` (`"...final theorem's dependence inspectable via `#prin..."`);
  no term-level `sorry` anywhere.
* `#print axioms`:
  - `contourShift_o_of_trunc_and_model` → `[propext, Classical.choice, Quot.sound]`
  - `perronConvBridge_o_of_contourShift` → `[propext, Classical.choice, Quot.sound]`
  - `Vmin_31_perron_of_contourShift_and_major` → `[pnt_effective, propext, Classical.choice, Quot.sound]`
    — in particular **`Vmin_31_perron_axiom` is not used**.
* No axiom was deleted, weakened or altered: `git diff` for `Chapter19_ZeroResidual.lean`,
  `Chapter20b_TypeITargets.lean`, `Literature.lean`, `Chapter9a_VKUniform.lean` is empty in this commit, and
  `#print axioms strong_goldbach_conjecture` still reports
  `[Cmin_o_of_N, Vmin_11_o_of_NL, Vmin_21_o_of_NL, Vmin_31_perron_axiom, pnt_effective, siegel_walfisz,
  VK.vinogradov_korobov_L_bound, propext, Classical.choice, Quot.sound]`.

## §2rr — gap ledger: `Vmin_31_perron_axiom` removed from the downstream chain

New in `Goldbach/PerronTypeIReduction.lean`:

* `noncomputable def v31MajorArc_o : Prop` — `∫_𝔐 F3 * E1 * e(-N·) = o(N / logN)`.
* `theorem Vmin_31_perron_stmt_of_named_gaps : contourShift_o → v31MajorArc_o →`
  `Tendsto (fun N => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / (N / logN N)) atTop (𝓝 0)`
  (this is *verbatim* the statement of `Vmin_31_perron_axiom`, Chapter19_ZeroResidual.lean:644).
* `theorem Vmin_31_target_of_named_gaps` — Theorem 19.6, `V_𝔪^(3,1) = o(N/L)`, from the two named gaps.
* `theorem Vmin_target_of_named_gaps` — **Theorem 21.1**, `V_𝔪 = o(N/L)`, obtained by feeding
  `Vmin_31_perron_stmt_of_named_gaps` into `Chapter20b_TypeITargets.Vmin_o_bound_proof`, which takes the
  `(3,1)` statement as an *explicit hypothesis* rather than citing the axiom.
* `theorem Vmin_div_log_tendsto_of_named_gaps` — the same for `2 V_𝔪 / L = o(N / L²)` (Theorem 21.7 input).

Measured `#print axioms` (after a full `lake build`, 8801 jobs, no errors):

```
Vmin_31_perron_stmt_of_named_gaps   [pnt_effective, propext, Classical.choice, Quot.sound]
Vmin_31_target_of_named_gaps        [pnt_effective, propext, Classical.choice, Quot.sound]
Vmin_target_of_named_gaps           [Vmin_11_o_of_NL, Vmin_21_o_of_NL, pnt_effective,
                                     propext, Classical.choice, Quot.sound]
Vmin_div_log_tendsto_of_named_gaps  [Vmin_11_o_of_NL, Vmin_21_o_of_NL, pnt_effective,
                                     propext, Classical.choice, Quot.sound]
```

**`Vmin_31_perron_axiom` does not occur in any of these four dependency sets.**  So for the minor-arc
assembly (Theorem 21.1 and its restatement feeding Theorem 21.7) the truncated-Perron/contour-move
assumption has been *replaced* by the two explicit analytic statements `contourShift_o` and
`v31MajorArc_o`; the axiom itself is untouched and still declared (Chapter19_ZeroResidual.lean:644)
because the top-level `strong_goldbach_conjecture` goes through `Chapter19_ZeroResidual.Cmin_target` /
`Vmin_31_target_unconditional` and `Chapter20b.Vmin_target`, which cite it directly.  `Cmin_o_of_N`,
`Vmin_11_o_of_NL`, `Vmin_21_o_of_NL` remain in force (the latter two still appear above, as expected),
so nothing was deleted, weakened or re-proved by assumption.  `sorry` count unchanged: 1 prose match at
`Chapter19_ZeroResidual.lean:577`, zero term-level `sorry`.

## §2ss — measured axiom → consumer map (where each Perron axiom actually enters the assembly)

`#print axioms` on the intermediate theorems of the final chain (run after `lake build`, 8801 jobs):

| theorem | axioms it pulls |
|---|---|
| `coefficient_cancellation` (Thm 13.1) | `pnt_effective, siegel_walfisz, VK.vinogradov_korobov_L_bound` + logical — **no Perron axiom** |
| `R1_target_unconditional` (Thm 19.3) | `propext, Classical.choice, Quot.sound` only — fully proved |
| `Cmin_target` (Thm 21.2) | `Cmin_o_of_N` |
| `Vmin_31_target_unconditional` (Thm 19.6) | `Vmin_31_perron_axiom` |
| `Vmin_target` (Thm 21.1) | `Vmin_11_o_of_NL, Vmin_21_o_of_NL, Vmin_31_perron_axiom` |
| `constant_fraction_Vmin_unconditional` (Thm 21.7 input) | `Vmin_11_o_of_NL, Vmin_21_o_of_NL, Vmin_31_perron_axiom` |
| `strong_goldbach_main_assembly` (Thm 21.3) | `Cmin_o_of_N, Vmin_11_o_of_NL, Vmin_21_o_of_NL, Vmin_31_perron_axiom, pnt_effective, siegel_walfisz, VK.vinogradov_korobov_L_bound` |

Two structural consequences, both measured rather than assumed:

1. The major-arc coefficient cancellation half of the proof needs **no** contour/Perron input at all; the
   whole Perron burden is carried by `Vmin_target` / `Vmin_31_target_unconditional`.
2. `Vmin_o_bound_proof (hZ) (hperron)` takes the `(3,1)` statement `Tendsto ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / (N/L)`
   as an **explicit argument** (`Chapter20b_TypeITargets.lean:2384-2387`), while it cites
   `Vmin_11_o_of_NL` / `Vmin_21_o_of_NL` internally.  That is precisely why §2rr's
   `Vmin_target_of_named_gaps` / `Vmin_div_log_tendsto_of_named_gaps` are the only call sites that have to
   change to retire `Vmin_31_perron_axiom` from Theorem 21.1, and why retiring `Vmin_11_o_of_NL` /
   `Vmin_21_o_of_NL` from the same theorem additionally needs a *parameterised* version of
   `Vmin_o_bound_proof` (its `hsum` argument already lists the seven component bounds
   `Chapter20b_TypeITargets.lean:2388-2398`, so a `(h11 h12 h21 h22 h31 h32 hsm)`-indexed variant is the
   natural next construction — recorded as the concrete follow-up, not done here).

## §2tt / §2tt2 — all three `V_𝔪` axioms lifted out of Theorem 21.1 and 21.7

`Chapter20b_TypeITargets.Vmin_o_bound_proof` proves `V_𝔪 = o(N / logN)` but cites
`Vmin_11_o_of_NL`, `Vmin_21_o_of_NL` and `Vmin_31_perron_axiom` *inside* its body.  Its internal structure is

```
have hsum : Tendsto (fun N => t11 + t12 + t21 + t22 + t31 + t32 + tsmall) atTop (𝓝 0)   ← the three axioms
refine squeeze_zero' ?_ ?_ hsum                                                          ← Vmin_decomp + triangle
```

so the three citations sit in exactly one `have` block.  §2tt extracts that proof verbatim
(`Chapter20b_TypeITargets.lean:2384-2475`) with `Vmin_11_target`, `Vmin_21_target`,
`Vmin_31_target hZ hperron` replaced by three explicit parameters:

* `theorem Vmin_o_bound_of_typeI_components (h11 h21 h31 : …) :
  Tendsto (fun N => ‖Vmin (majorArcs N) N‖ / (N / logN N)) atTop (𝓝 0)`
* `theorem Vmin_target_of_named_gaps_all (hshift : contourShift_o) (hmajor31 : v31MajorArc_o)
  (hd11 : d11Diag_o) (hm11 : v11MajorArc_o) (hc21 : rConvV21Zero_o) (hm21 : v21MajorArc_o) : …`
* `theorem constant_fraction_Vmin_of_named_gaps …` — Theorem 21.7's first constant bound
  `‖V_𝔪‖ ≤ (𝔖(N)/8)·N/logN`, obtained because `constant_fraction_Vmin` already takes `hV` as a hypothesis.

Measured `#print axioms` (full `lake build` → 8801 jobs, no errors, no term-level `sorry`):

```
Vmin_o_bound_of_typeI_components   [propext, Classical.choice, Quot.sound]        ← no number-theory axiom
Vmin_target_of_named_gaps_all      [pnt_effective, propext, Classical.choice, Quot.sound]
constant_fraction_Vmin_of_named_gaps [pnt_effective, propext, Classical.choice, Quot.sound]
```

So **Theorem 21.1 and the `V_𝔪` half of Theorem 21.7 no longer need `Vmin_11_o_of_NL`,
`Vmin_21_o_of_NL` or `Vmin_31_perron_axiom`** — they need the six explicit named estimates listed above.
The axioms themselves are still declared and `strong_goldbach_conjecture` still depends on all four
(re-measured in the same run:
`[Cmin_o_of_N, Vmin_11_o_of_NL, Vmin_21_o_of_NL, Vmin_31_perron_axiom, pnt_effective, siegel_walfisz,
VK.vinogradov_korobov_L_bound, propext, Classical.choice, Quot.sound]`),
because `Chapter22_FinalAssembly.strong_goldbach_main_assembly` calls the *axiom-fed* `Vmin_target` and
`Cmin_target` directly; making that call site take hypotheses is the next step, and §2ss shows its axiom
set contains no other Perron input, so the remaining work is confined to those two substitutions.

## §2uu — **all four Perron/Type-I axioms removed from the derivation of the main theorem**

`Chapter22_FinalAssembly.strong_goldbach_main_assembly` (Theorem 21.3) is a 186-line tactic proof.  Inside
it, the *only* two places where any of the four remaining interface axioms are consumed are

```
have h := Vmin_target.eventually (eventually_le_nhds (show (0:ℝ) < c/16 by positivity))
have h := Cmin_target.eventually (eventually_le_nhds (show (0:ℝ) < c/16 by positivity))
```

(`Chapter22_FinalAssembly.lean:48,58`).  §2uu copies that proof verbatim with those two lines replaced by
explicit parameters:

* `theorem strong_goldbach_from_Vmin_Cmin (hV : Tendsto ‖Vmin (majorArcs N) N‖/(N/logN N))
  (hC : Tendsto (‖Cmin (majorArcs N) N‖ : ℝ)/N) : ∃ N₀, ∀ N, N₀ ≤ N → Even N → 0 < goldbachReps N`
* `theorem strong_goldbach_of_named_gaps (hshift : contourShift_o) (hmajor31 : v31MajorArc_o)
  (hd11 : d11Diag_o) (hm11 : v11MajorArc_o) (hc21 : rConvV21Zero_o) (hm21 : v21MajorArc_o)
  (hcomp : ∀ p ∈ compNine, cminComp_o p.1 p.2) (hsmall : cminSmall_o) :
  ∃ N₀, ∀ N, N₀ ≤ N → Even N → 0 < goldbachReps N`

Measured `#print axioms` (after `lake build` → 8801 jobs, no errors; term-level `sorry` count 0):

```
strong_goldbach_from_Vmin_Cmin   [pnt_effective, siegel_walfisz, VK.vinogradov_korobov_L_bound,
                                  propext, Classical.choice, Quot.sound]
strong_goldbach_of_named_gaps    [pnt_effective, siegel_walfisz, VK.vinogradov_korobov_L_bound,
                                  propext, Classical.choice, Quot.sound]
```

**`Cmin_o_of_N`, `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL` and `Vmin_31_perron_axiom` do not occur in either
dependency set.**  Read together with §2nn (`cminComp_o 1 1` further reduces to `c11MajorArcMainTerm_o`), the
conjecture for all sufficiently large even `N` is now derived from fifteen *explicit, named* analytic
estimates

`contourShift_o, v31MajorArc_o, d11Diag_o, v11MajorArc_o, rConvV21Zero_o, v21MajorArc_o,
c11MajorArcMainTerm_o, cminComp_o 1 2, cminComp_o 1 3, cminComp_o 2 1, cminComp_o 2 2, cminComp_o 2 3,
cminComp_o 3 1, cminComp_o 3 2, cminComp_o 3 3, cminSmall_o`

each of which is a concrete `Tendsto` statement about `vaughanLambda_i`, `rhoWeight`, `majorArcs` and
`R1` — no opaque "Perron axiom" remains in that path.

**What has *not* happened.** None of these fifteen estimates is proved; they are the honest residue of the
argument.  The four axioms are still declared verbatim (`Chapter19_ZeroResidual.lean:644,649`,
`Chapter20b_TypeITargets.lean:264,268`) and `Goldbach.strong_goldbach_conjecture` still depends on all of
them, because `Main.lean` goes through the axiom-fed `Vmin_target`/`Cmin_target`.  Nothing was deleted,
weakened, or re-proved by assumption; `git diff` for `Chapter19_ZeroResidual.lean`,
`Chapter20b_TypeITargets.lean`, `Chapter22_FinalAssembly.lean`, `Literature.lean`,
`Chapter9a_VKUniform.lean` is empty in this commit (only `Goldbach/PerronTypeIReduction.lean` + this file
change, plus one new `import Goldbach.Chapter22_FinalAssembly` line at the top of that file).

## §2vv/§2ww — 尾部项 `C_𝔪,small` 的 Cauchy–Schwarz/Parseval 归约（2026-12-06）

`lake build` → `Build completed successfully (8801 jobs)`；项级 `sorry` 计数 0（唯一命中仍是
`Chapter19_ZeroResidual.lean:577` 的文档文字）。四条 Perron/Type-I 公理（`perron_representation_axiom`、
`Vmin_31_perron_axiom`、`Cmin_o_of_N`、`Vmin_11_o_of_NL`、`Vmin_21_o_of_NL`）**原样保留**，未被删改削弱。

新增（全部在 `Goldbach/PerronTypeIReduction.lean`，namespace `Goldbach.TypeIReduction`）：

1. `minorArcIntegral_mul_norm_le`（§2vv）：把 `Chapter15_TypeIEstimate.lean:408` 的
   `cauchy_schwarz_Icc` 推广到**任意**次弧集合上的三项乘积积分
   `‖minorArcIntegral 𝔐 (λ α => f α * g α * e (−N α))‖ ≤ √(L2normSq f) * √(L2normSq g)`
   （`norm_integral_le_integral_norm` → `setIntegral_mono_set` → CS → `L2normSq_eq_setIntegral_Icc`）。
2. `L2normSq_Fsmall_eq`（§2vv）：`Chapter5:528` 的 `L2normSq_sum` 直接给出 `V`-尾的 Parseval 恒等式
   `L2normSq (Fsmall N) = ∑ n ≤ N, ¬(√(arcCutoff N) < n) → ‖Λ n‖²`。
3. `minorArcIntegral_add`（§2ww）：`minorArcIntegral_sub`（`Chapter14:208`）的对偶可加性。
4. `CminSmall_norm_le`（§2ww）：展开 `CminSmall` 被积函数为 `(F−F_s)F_s + F_s(F−F_s) + F_s²`，
   三项分别用 1. 估计并用 `Real.mul_self_sqrt` 合并，得
   `‖CminSmall N‖ ≤ 2·√(L2normSq (F−F_s))·√(L2normSq F_s) + L2normSq F_s`。
5. 缺口 `smallTailL2_o`：上式右端除以 `N` 后趋于 0（**显式 L² 估计**，不再是抽象 `o(N)` 断言）；
   `cminSmall_o_of_smallTailL2 : smallTailL2_o → cminSmall_o`（`squeeze_zero_norm'` + `filter_upwards`）。
6. 归约链收尾：`Cmin_stmt_of_components_and_smallTail`、`strong_goldbach_of_named_gaps_and_L2` ——
   主定理现在由 15 条具名显式估计推出，其中尾项假设已从 `cminSmall_o` 换成 `smallTailL2_o`。

实测 `#print axioms`：`minorArcIntegral_add`、`CminSmall_norm_le`、`cminSmall_o_of_smallTailL2` 均只有
`[propext, Classical.choice, Quot.sound]`；`strong_goldbach_of_named_gaps_and_L2` 只有
`[pnt_effective, siegel_walfisz, VK.vinogradov_korobov_L_bound, propext, Classical.choice, Quot.sound]` ——
**不含** `Cmin_o_of_N`/`Vmin_*_o_of_NL`/`Vmin_31_perron_axiom`。

剩余可攻方向（已备齐引理）：`smallTailL2_o` 需 (a) `L2normSq F_s` 的多对数上界——由 2. 的恒等式 +
`Λ n ≤ log n`（`Chapter11`/`Chapter5` 已有）+ `arcCutoff_le_exp_one_add_sqrt_log`（`Chapter9:683`）
即得次多项式；(b) `L2normSq (F−F_s)` 的 `O(N log^k N)` 上界——`Chapter15:465`
`L2normSq_vaughanF_component_le_N` 型估计可组合。两项都证完才能真正删除 `Cmin_o_of_N`。

## §2xx — `V`-尾的显式 `L²` 质量估计与最终命名缺口（2026-12-06）

`lake build` → `Build completed successfully (8801 jobs)`，项级 `sorry` = 0。四条公理
（`Vmin_31_perron_axiom`、`Cmin_o_of_N`、`Vmin_11_o_of_NL`、`Vmin_21_o_of_NL`）依旧原样声明。

新增于 `Goldbach/PerronTypeIReduction.lean`：

1. `L2normSq_Fsmall_le`：**真正的解析估计**（不是缺口）。`Fsmall N` 的频谱只支撑在
   `n ≤ vaughanV N = √(arcCutoff N)`，故
   `L2normSq (Fsmall N) ≤ (Nat.ceil √(arcCutoff N) + 1) · (logN N)²`。
   证明用 §2vv 的 Parseval 恒等式 `L2normSq_Fsmall_eq` + `vonMangoldt_le_log` +
   `vonMangoldt_nonneg` + `Finset.card_le_card`。结合 `arcCutoff_le_exp_one_add_sqrt_log`
   （`Chapter9:683`）可知右端是 `exp(√(log N)/2)·polylog N`，即次多项式 —— 这正是论文 §17
   中"`V`-尾比任何 `N` 的幂都小"的形式化。
2. 命名缺口 `fsmallL2_o`：把 `smallTailL2_o` 的分母分配进两项
   `2√(L2(F−F_s))·√(L2 F_s)/N + L2 F_s/N → 0`。
3. `smallTailL2_o_of_fsmallL2_o`（`add_div` + `Tendsto.congr'`），于是
   `fsmallL2_o → cminSmall_o → Cmin_stmt` 链条打通：`Cmin_stmt_of_components_and_fsmallL2`、
   `strong_goldbach_of_named_gaps_and_fsmallL2`。

实测 `#print axioms`：三条新定理均为 `[propext, Classical.choice, Quot.sound]`（主定理那条为
`[pnt_effective, siegel_walfisz, VK.vinogradov_korobov_L_bound]` + 逻辑公理），均不含四条 Perron/Type-I 公理。

下一轮把 `fsmallL2_o` 拆成两条可各自独立证明的显式 `L²` 陈述（本轮已验证过推导路径，但因预算未落地）：
(a) `∃ C, ∀ᶠ N, L2normSq (λ α => F N α − Fsmall N α) ≤ C·N` —— 由
`F_eq_F1_add_F2_add_F3_add_small` 与 `Chapter15` 的 `L2normSq_F1_le_N / F2_le_N / F3_le_N` 加 Minkowski；
(b) `Tendsto (λ N => L2normSq (Fsmall N)/√N) → 0` —— 由 1. 加
`arcCutoff_le_exp_one_add_sqrt_log` 与 `tendsto_exp_div_pow_atTop`（`Mathlib/Analysis/SpecialFunctions/Exp.lean:248`）。
两者合起来才能真正删除 `Cmin_o_of_N`。

## §2zz（草稿，未合并）— 目标：把 `L2normSq (Fsmall N) = o(√N)` 从缺口变成定理（2026-12-06）

回合预算用尽，本轮**回滚**到 §2yy 的已验证状态（`lake build` 8801 jobs、`sorry` = 0 不变）。
草稿已完整写在 `/tmp/sec2zz.lean`，数学链条已跑通纸面推导，只剩 4 个 Mathlib 接口名待对齐：

1. 目标 `fsmallL2_o_sqrt : Tendsto (λ N => L2normSq (Fsmall N) / √N) atTop (𝓝 0)`。
2. 支配函数取 `b N = 4 · exp(1/2) · (exp(u/2) · u⁴ / exp(u²/2))`，其中 `u N = √(log N)`；
   `hb` 由 §2yy 的 `tendsto_exp_half_mul_pow_div_exp_half_sq 2`（`2*2 = 4`）经
   `hu : Tendsto u atTop atTop = Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)`
   与 `const_mul` 得到。
3. 逐点上界 `hmain`：`L2normSq_Fsmall_le`（§2xx）→ `logN N = Real.log N`（rfl）→
   `↑⌈√(arcCutoff N)⌉ ≤ ⌈...⌉ 与 sqrt_arcCutoff_le_exp_half`（§2yy）给 `exp((1+u)/2) ≥ 1` 从而
   `↑⌈·⌉ + 1 ≤ 4 exp((1+u)/2)` → `√N = exp(u²/2)`（用 `← Real.exp_log`、`exp_add`、`Real.sqrt_mul_self`）
   → `exp((1+u)/2) = exp(1/2)·exp(u/2)`。
4. 因逐点不等式只在 `3 ≤ N` 成立，而 `squeeze_zero` 要求 `∀ N, f N ≤ g N`，采用
   `g N := if 3 ≤ N then b N else f N` 技巧：`f ≤ g` 逐点成立，且 `g =ᶠ[atTop] b`（`filter_upwards`）
   故 `Tendsto g` 由 `hb.congr'` 得到。这个技巧对本仓库所有"eventually 估计 → 极限"的场合都适用。

需要修的接口名（下次一次编辑即可）：
- `div_le_div_right` → 用 `div_le_div_of_nonneg_right (L2normSq_Fsmall_le N hN2) (Real.sqrt_nonneg _)`。
- `Nat.ceil_lt_add_one` 需要一个 `0 ≤ x` 实参 → 直接用 `Nat.le_ceil _`（`x ≤ ⌈x⌉`）更简单。
- `↑(Nat.ceil y + 1)` 的 `push_cast` 形态与 `hcard` 陈述不一致 → 把 `hcard` 直接写成
  `(↑(Nat.ceil y) : ℝ) + 1 ≤ 4 * exp ((1 + u N) / 2)`，并先 `rw` 掉 `Nat.cast_add`。
- `√N = exp (log N / 2)` 那步 `rw [heq, Real.sqrt_mul_self]` 后残留目标不是 positivity 形态
  （§2yy 同位置是 `0 ≤ exp _`，这里可能已被 `simp` 关掉，需要改成 `exact le_of_lt (Real.exp_pos _)` 或删掉该行）。

`fsmallL2_o_sqrt` 一旦落地，配合 §2xx 的 `fsmallL2_o` 分解，就只剩
`∃ C, ∀ᶠ N, L2normSq (λ α => F N α − Fsmall N α) ≤ C · N · (log N)^5`（由 `Chapter15` 的
`L2normSq_F1_le_N / F2_le_N / F3_le_N` + Minkowski 给出）即可把 `cminSmall_o` 变成定理，
从而真正删除 `Cmin_o_of_N` 的一半内容。

## §2zz (merged) — `L2normSq (Fsmall N) = o(√N)` is now a theorem

`Goldbach/PerronTypeIReduction.lean`, theorem `fsmallL2_o_sqrt`:

```
Tendsto (fun N : ℕ => L2normSq (Fsmall N) / Real.sqrt (N : ℝ)) Filter.atTop (𝓝 0)
```

Proof chain (all steps explicit, no new axioms):
1. `L2normSq_Fsmall_le` (§2xx): `L2normSq (Fsmall N) ≤ (⌈√(arcCutoff N)⌉ + 1) * (logN N)²`.
2. `sqrt_arcCutoff_le_exp_half` (§2yy): `√(arcCutoff N) ≤ exp((1 + √(log N))/2)`.
3. `Nat.ceil_lt_add_one (√(arcCutoff N) ≥ 0)` + `exp(...) ≥ 1` give the *cardinality* bound
   `⌈√(arcCutoff N)⌉ + 1 ≤ 4 * (exp(1/2) * exp(√(log N)/2))`.
   (Note: `⌈x⌉ ≤ y` does **not** follow from `x ≤ y`; the `+1` slack and `y ≥ 1` are both needed.)
4. `√N = exp((√(log N))²/2)` via `exp_log`/`sqrt_mul_self`.
5. `tendsto_exp_half_mul_pow_div_exp_half_sq (k := 2)` (§2yy) with `x := √(log N) → ∞` and
   `const_mul (4 * exp(1/2))` dominate the quotient; `squeeze_zero` closes it (the pointwise
   hypothesis of `squeeze_zero` is served by the `if 3 ≤ N then b N else f N` trick plus
   `Tendsto.congr'`).

`#print axioms Goldbach.TypeIReduction.fsmallL2_o_sqrt` → `[propext, Classical.choice, Quot.sound]`.
`lake build` → `Build completed successfully (8801 jobs)`.

Status of the `Cmin` tail chain after this step:

```
fsmallL2_o_sqrt (theorem)  +  ftailL2_o (still a gap)   ⟹  fsmallL2_o (gap Prop)
   ⟹ smallTailL2_o (theorem §2xx) ⟹ cminSmall_o (theorem §2ww) ⟹ Cmin_stmt
```

`fsmallL2_o_sqrt` disposes of the `L2normSq (Fsmall N)/N` half of `fsmallL2_o` (since
`B/N = (B/√N)/√N` and `√N → ∞`).  What remains is the cross term
`2 * √(L2normSq (F N − Fsmall N)) * √(L2normSq (Fsmall N)) = o(N)`, i.e. the tail `L²` mass
`A(N) := L2normSq (fun α => F N α − Fsmall N α)`.  The right explicit target is *not*
`A(N) ≤ C·N` — the existing `Chapter20b` bounds give
`A(N) ≤ C · N · (1 + logN N)³ · (logN N)²` — so the remaining gap should be phrased as

```
def ftailL2_o : Prop := Tendsto (fun N : ℕ =>
    2 * (Real.sqrt (L2normSq (fun α : ℝ => F N α - Fsmall N α))
      * Real.sqrt (L2normSq (Fsmall N))) / (N : ℝ)) Filter.atTop (𝓝 0)
```

which is literally the first component of `fsmallL2_o` and is discharged by combining
`fsmallL2_o_sqrt` with a polylogarithmic upper bound on `A(N)` divided by a *super*-linear
saving; equivalently one needs `A(N) * L2normSq (Fsmall N) = o(N²)`, i.e.
`C · N · log⁵N · o(√N)² = o(N²)` — this is exactly where the paper's "tail is `o(N^ε)` for
every ε" statement earns its keep.

## §2aaa (merged) — the tail gap is now exactly one cross term

`Goldbach/PerronTypeIReduction.lean`:

```
noncomputable def ftailL2_o : Prop :=
  Tendsto (fun N => 2 * (√(L2normSq (fun α => F N α - Fsmall N α))
    * √(L2normSq (Fsmall N))) / (N : ℝ)) atTop (𝓝 0)
lemma  L2normSq_Fsmall_div_N : Tendsto (fun N => L2normSq (Fsmall N) / (N : ℝ)) atTop (𝓝 0)
theorem  fsmallL2_o_of_ftailL2_o (h : ftailL2_o) : fsmallL2_o
theorem  Cmin_stmt_of_components_and_ftailL2 (hcomp : ∀ p ∈ compNine, cminComp_o p.1 p.2)
           (h : ftailL2_o) : Cmin_stmt
theorem  strong_goldbach_of_named_gaps_and_ftailL2 (hshift) (hmajor31) (hd11) (hm11) (hc21)
           (hm21) (hcomp) (h : ftailL2_o) : ∃ N₀, ∀ N ≥ N₀, Even N → 0 < goldbachReps N
```

`L2normSq_Fsmall_div_N` is `fsmallL2_o_sqrt` (§2zz) divided by `√N → ∞` (`Tendsto.div_atTop`),
so it is unconditional.  Hence `fsmallL2_o` (the gap introduced in §2xx) is equivalent-in-practice
to `ftailL2_o`: the entire `Cmin` tail assumption has collapsed onto the single cross term
`‖F − Fsmall‖₂ · ‖Fsmall‖₂ = o(N)`.

To finish that off one needs the tail `L²` bound with the *exact* power of the logarithm:
`L2normSq (fun α => F N α - Fsmall N α) ≤ C · N · (logN N)^k` eventually.  This is available from
`Chapter15_TypeIEstimate.lean:920 F_eq_F1_add_F2_add_F3_add_small` together with
`L2normSq_F1_le_N` / `L2normSq_F2_le_N` / `L2normSq_F3_le_N` (each `≤ N (1+log(N+1))³ log(N+1)²`)
via `(a+b+c)² ≤ 3(a²+b²+c²)` under the integral — but `L2normSq` has no Minkowski/triangle lemma in
the library yet, so that step (plus `setIntegral_mono_on`'s a.e. hypotheses) is the next task.
Given such a bound, `2√A√B/N ≤ √(C (logN N)^k · (B/√N)/√N · N)`, and since `B = o(√N)` while
`(logN N)^k = o(√N)`, the cross term is `o(N)`; i.e. `ftailL2_o` becomes a theorem and
`cminSmall_o` — half of `Cmin_o_of_N` — is discharged.

`lake build` → `Build completed successfully (8801 jobs)`.
`#print axioms` for `L2normSq_Fsmall_div_N`: `[propext, Classical.choice, Quot.sound]`.

## §2bbb (merged) — Parseval for the `V`-tail and the logarithm saving

`Goldbach/PerronTypeIReduction.lean`:

```
theorem tailL2_eq (N : ℕ) :
  L2normSq (fun α => F N α - Fsmall N α)
    = ∑ n ∈ (Finset.range (N+1)).filter (fun n => vaughanV N < (n : ℝ)), ‖(Λ n : ℂ)‖²
lemma   L2normSq_tail_le (N : ℕ) (hN : 1 < N) :
  L2normSq (fun α => F N α - Fsmall N α) ≤ ((N + 1 : ℕ) : ℝ) * (logN N)²
lemma   sqrt_eq_exp_half_log (x : ℝ) (hx : 0 < x) : √x = exp (log x / 2)
lemma   log_sq_div_sqrt_tendsto :
  Tendsto (fun N => (logN N)² / √N) atTop (𝓝 0)
```

Key point: no Minkowski inequality was needed.  Because `F N α − Fsmall N α` is itself a
single Fourier sum (the `n > vaughanV N` part of `F`), Chapter 5's Parseval lemma
`L2normSq_sum` applies verbatim — the same route as `L2normSq_Fsmall_eq` (§2xx).  The filter
split used is `Finset.sum_filter_add_sum_filter_not`.

`sqrt_eq_exp_half_log` note: `rw [← hsq2]` with `hsq2` mentioning `x` rewrites the occurrence of
`x` inside the *right-hand side* too; the fix is to `set y := exp (log x / 2)` and rewrite with
`hy : x = y * y` (so the goal `√x = y` becomes `√(y*y) = y`).

These four facts are exactly the inputs of the last remaining tail estimate
`ftailL2_o` (`2·‖F−Fsmall‖₂·‖Fsmall‖₂ = o(N)`), since pointwise for `2 ≤ N`

```
(2√A√B/N)² = 4AB/N² ≤ 4·(2N·(logN N)²)·B/N² = 8·(logN N)²·(B/N),
```

with `A ≤ (N+1)(logN N)²` (§2bbb(2)) and `B = o(√N)` (§2zz), while
`(logN N)²·(B/N) = ((logN N)²/√N)·(B/√N) → 0` by §2bbb(4) and §2zz.

Axioms: `tailL2_eq`, `L2normSq_tail_le`, `log_sq_div_sqrt_tendsto` → `[propext,
Classical.choice, Quot.sound]`.  `lake build` → 8801 jobs, sorry count 0.  The axioms
`Cmin_o_of_N`, `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL`, `Vmin_31_perron_axiom`,
`perron_representation_axiom` are untouched.

## §2ccc (merged) — `cminSmall_o` is a theorem: the `Cmin` tail no longer needs an axiom

`Goldbach/PerronTypeIReduction.lean`:

```
theorem ftailL2_o_tail : ftailL2_o
theorem cminSmall_o_tail : cminSmall_o
theorem Cmin_stmt_of_components (hcomp : ∀ p ∈ compNine, cminComp_o p.1 p.2) : Cmin_stmt
theorem strong_goldbach_of_named_gaps_without_tail
    (hshift : contourShift_o) (hmajor31 : v31MajorArc_o) (hd11 : d11Diag_o)
    (hm11 : v11MajorArc_o) (hc21 : rConvV21Zero_o) (hm21 : v21MajorArc_o)
    (hcomp : ∀ p ∈ compNine, cminComp_o p.1 p.2) :
    ∃ N₀, ∀ N ≥ N₀, Even N → 0 < goldbachReps N
```

Proof of `ftailL2_o_tail` (all ingredients are theorems of this file):
`A := L2normSq (fun α => F N α - Fsmall N α) ≤ 2N·(logN N)²` (§2bbb(2) + `N+1 ≤ 2N`),
`B := L2normSq (Fsmall N) = o(√N)` (§2zz), and `(logN N)²/√N → 0` (§2bbb(4)).  For `2 ≤ N`,

```
(2√A√B/N)² = 4AB/N² ≤ 8N(logN N)²B/N²  and  (√N·√N = N)  gives  ≤ 8·(logN N)²·(B/N)
           = 8 · ((logN N)²/√N) · (B/√N) → 8·0·0 = 0,
```

so `0 ≤ cross ≤ 2√(2·(logN N)²·(B/N)) → 0` via `Real.sqrt_le_sqrt` + `Real.sqrt_sq` (the
square-comparison is needed because `L2normSq` is only known nonneg, and `nlinarith` closes the
polynomial inequality `4AB ≤ 8N(logN N)²B` from `hA`, `0 ≤ B`).  The `squeeze_zero` majorant is
the `if 2 ≤ N then dom else cross` construction used in §2zz, so no side conditions leak.

Two mistakes caught by the type checker on the way (recorded so they are not repeated):
* `log_sq_div_sqrt_tendsto.mul L2normSq_Fsmall_div_N` gives `(logN N)²·B/(N√N)`, **not**
  `(logN N)²·(B/N)`; the product that telescopes is `((logN N)²/√N)·(B/√N)`, i.e. it must use
  `fsmallL2_o_sqrt` (§2zz) rather than its consequence `L2normSq_Fsmall_div_N` (§2aaa).
* `((N+1 : ℕ) : ℝ) ≤ 2 * (N : ℝ)` is not reachable by `omega` after `push_cast` (real atoms);
  prove `(N+1 : ℕ) ≤ 2*N` by `omega` and lift with `exact_mod_cast`.

`#print axioms` (measured): `ftailL2_o_tail`, `cminSmall_o_tail`, `Cmin_stmt_of_components`
→ `[propext, Classical.choice, Quot.sound]` only; `strong_goldbach_of_named_gaps_without_tail`
→ `[pnt_effective, siegel_walfisz, VK.vinogradov_korobov_L_bound, propext, Classical.choice,
Quot.sound]`.  So the axiom `Cmin_o_of_N` no longer appears in the `Cmin` *tail* route at all:
what is left of `Cmin_o_of_N` is exactly the nine component estimates `compNine`
(`cminComp_o i j`), which are still open gaps, and `Cmin_o_of_N` itself remains declared and
unweakened (its remaining content is the `i = 0, j = 0` … component package).

Axiom inventory unchanged: `grep -c "^axiom" PerronTypeIReduction.lean` = 9; `perron_representation_axiom`,
`Vmin_31_perron_axiom`, `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL` still declared.  `lake build` →
8801 jobs; `sorry` count in this file 0 (repo-wide 1 = a doc string in Chapter19).

Next targets (unchanged): `contourShift_o`, `v31MajorArc_o`, `d11Diag_o`, `v11MajorArc_o`,
`rConvV21Zero_o`, `v21MajorArc_o` and the nine `cminComp_o` components — those are the
Perron/contour-shift side of Appendix B.

## §2ddd (merged) — Perron side: `v31MajorArc_o` reduced to two L² norms

`Goldbach/PerronTypeIReduction.lean`:

```
lemma   norm_setIntegral_majorArcs_mul_le (N : ℕ) (f g : ℝ → ℂ)
          (hf : Continuous f) (hg : Continuous g) :
  ‖∫ α in majorArcs N, f α * g α * e (-(N : ℝ) * α)‖ ≤ √(L2normSq f) * √(L2normSq g)
theorem v31MajorArc_le_L2 (N : ℕ) (hN : 2 ≤ N) :
  ‖∫ α in majorArcs N, F3 N α * E1 N α * e (-(N:ℝ)*α)‖ / (N / logN N)
    ≤ √(L2normSq (F3 N)) * √(L2normSq (E1 N)) * (logN N / N)
theorem v31MajorArc_o_of_L2 (h : Tendsto (fun N => √(L2normSq (F3 N)) * √(L2normSq (E1 N))
  * (logN N / N)) atTop (𝓝 0)) : v31MajorArc_o
```

This is the first structural step on the *Perron/major-arc* side: the gap
`v31MajorArc_o` (which feeds `Vmin_31_perron_stmt_of_named_gaps` and hence
`Vmin_31_perron_axiom`'s content) is now implied by an estimate on two concrete
`L²` norms, obtained by `norm_integral_le_integral_norm` + `majorArcs_subset_Icc` +
`cauchy_schwarz_Icc` + `L2normSq_eq_setIntegral_Icc`, and the pointwise bound is transported
into the limit with the same `if 2 ≤ N then dom else f` squeeze used in §2zz/§2ccc.

Small lessons: `mul_le_mul_of_nonneg_left`/`_right` must match the goal's multiplication side;
`0 ≤ (N : ℝ) / logN N` is not `positivity`-provable (denominator may be `0` at `N = 0, 1`), so
case on `Nat.eq_zero_or_pos` and use `div_nonneg` with `Real.log_nonneg`.

Inputs `L2normSq_F3_le_N` (`≤ N(1+log)³log²`) are already in the repo, so the remaining work for
`v31MajorArc_o` is the `E1` major-arc norm `√(L2normSq (E1 N))` combined with the `logN N / N`
saving — that is the next target (paper §15.3–§16).

`#print axioms`: both new lemmas → `[propext, Classical.choice, Quot.sound]`.
`sorry` count 0; axiom declarations unchanged (9 in this file).

## §2eee (2026-12-06): `E1` Parseval norm + a negative result about the L² route

New theorems in `Goldbach/PerronTypeIReduction.lean` (file now 4166 lines), all sorry-free,
`#print axioms` = `[propext, Classical.choice, Quot.sound]`:

* `L2normSq_E1_eq (N)` : `L2normSq (E1 N) = Σ_{p ≤ N, p prime} ‖weight N p‖²` — direct Parseval
  (`L2normSq_sum`, Chapter5_WeightedSubstitution.lean:528) since `E1` is a Fourier sum over primes.
* `L2normSq_E1_le (N)` : `L2normSq (E1 N) ≤ N + 1`. Inside the filter, `p.Prime ∧ p ≤ N` gives
  `1 < N` for free (`Nat.lt_of_lt_of_le hmem.2.one_lt hpN`), which is what `weight_nonneg` /
  `weight_le_one` need; each summand `≤ 1`, `card ≤ N + 1`.
* `v31MajorArc_le_L2_E1` : substitutes the `E1` bound into §2ddd, giving
  `‖∫_𝔐 F3 * E1 * e(-N·)‖ / (N / logN N) ≤ √(L2normSq (F3 N)) * √(N+1) * (logN N / N)`.

**Negative result (recorded so it is not retried).** Combining §2ddd's Cauchy–Schwarz with the
*full-interval* bounds `L2normSq_F3_le_N ≤ N(1+log(N+1))³log²(N+1)`
(`Goldbach/Chapter15_TypeIEstimate.lean:243`) and `L2normSq_E1_le ≤ N+1` yields the majorant
`≈ (1+log N)^{3/2} · log² N`, which **diverges**. Full L² norms carry no major-arc saving, so
Cauchy–Schwarz cannot beat the `N / logN N` denominator: `v31MajorArc_o` is *not* reachable this
way. This matches the paper: §17–§18 obtain the `(3,1)` saving structurally (Ramanujan expansion of
the major-arc integral, leading pole cancelled by `R1`), which is why `Vmin_31_perron_axiom` is
stated for `V_𝔪^(3,1) − R1` rather than for `V_𝔪^(3,1)`.

Next target therefore moves to the Perron side proper: `contourShift_o`, which is already reachable
from `perronTruncDiag_o + d31ModelDiff_o` (`contourShift_o_of_trunc_and_model`,
`Goldbach/PerronTypeIReduction.lean:2931`) — that is where `perron_representation_axiom` actually
enters, and the truncation/model-diff gaps are genuine contour-shift work rather than a norm bound.

Still-untouched axioms (unchanged, by design): `perron_representation_axiom`,
`Vmin_31_perron_axiom` (Chapter19_ZeroResidual.lean:644), `Cmin_o_of_N` (:649),
`Vmin_11_o_of_NL`, `Vmin_21_o_of_NL` (PerronTypeIReduction.lean:16-17), plus `pnt_effective`,
`siegel_walfisz`, `sum_log_sq_primes`, `vinogradov_korobov_L_bound`.

## §2eee handoff: the exact shape of the remaining Perron (`contourShift_o`) gaps

Measured from the tree at `e4f694e` (all lines in `Goldbach/PerronTypeIReduction.lean` unless noted).

* `contourShift_o` (:2924) `Tendsto ‖convDiag N N − perronConvRight N‖ / (N / logN N) → 0`, and
  `contourShift_o_of_trunc_and_model` (:2931) derives it from
  `perronTruncDiag_o` (:2480) `‖convDiag N N − perronConvCentered N‖ = o(N / logN N)` plus
  `d31ModelDiff_o` (:2488) `‖perronConvCentered N − perronConvRight N‖ = o(N / logN N)`.
* The three objects are concrete:
  `convDiag N M = Σ_{p ∈ D31Idx N, p.1 + p.2 = M} D31Coeff N p`
  (`Chapter19b_V31Major.lean:291`, with the telescoping identity `convDiag_eq_sub` at :295);
  `perronConvCentered N = centeredPerronVert N N 3 (N * logN N) / (2πi)` (:2459);
  `perronConvRight N = vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (perronC N)
  (−N·logN N) (N·logN N) / (2πi)` (:2463).
* **Dead end, do not retry:** `endpointSum_o` (:2472) expands the truncation error through
  `perronEndpointError c T y = if y = 1 then 2·arctan(c/T) else 2·exp(c·log y)/|log y|/T`
  (`PerronContour.lean:1184`). With `c = 3` and `y = (N ± 1/2)/(p.1+p.2)` this carries the `y³`
  growth already flagged in the §2mm discussion, so it cannot give `o(N / logN)`; that is precisely
  why `contourShift_o` was adopted as the working target (:2928 comment).
* **Where the real work is:** `perronTruncDiag_o` is a *finite-sum vs. truncated-contour* comparison.
  The usable entry point is `convDiag_eq_sub` (telescoping against `convCum`) paired with the
  truncated Perron formula for `convCum` — i.e. paper §19.5's discrete-vs-integral comparison, not a
  contour move. `d31ModelDiff_o` is the actual contour move (line `3` → line `perronC N`) and needs the
  residue theorem on the rectangle plus a bound on `tildeD31 N s * residuePhi N s` on the two
  horizontal segments and the moved vertical segment; `vertSegAsym` is already an asymmetric
  (principal-value style) integral, so the symmetric-limit step must be checked before use.
* `v31MajorArc_o` (§2ddd/§2eee above) is likewise not reachable by `L²` norms; it needs the §17–§18
  Ramanujan/pole-cancellation expansion.

Audit state at this commit: `lake build` → `Build completed successfully (8801 jobs)`;
`sorry` occurrences in `Goldbach/*.lean` = 1 (the word inside a Chapter19 docstring, not a tactic);
`grep -c "^axiom " Goldbach/PerronTypeIReduction.lean` = 7, unchanged; no axiom statement was edited
or removed anywhere in the chain.

## §2fff (2026-12-06): measured ledger — none of the five Perron/Type-I axioms is on the assembly chain

`#print axioms` output, measured with `lake env lean` at `2efbb7a` (verbatim):

| declaration | axioms it depends on |
| --- | --- |
| `centeredPerronPhi_truncation_endpoint_paper_tendsto` | `[propext, Classical.choice, Quot.sound]` |
| `Goldbach.TypeIReduction.convD31_sub_major_eq_centeredAlt_o` | `[propext, Classical.choice, Quot.sound]` |
| `Goldbach.TypeIReduction.Vmin_31_perron_stmt_of_named_gaps` | `[pnt_effective, propext, Classical.choice, Quot.sound]` |
| `Goldbach.TypeIReduction.strong_goldbach_of_named_gaps_without_tail` | `[pnt_effective, siegel_walfisz, Goldbach.VK.vinogradov_korobov_L_bound, propext, Classical.choice, Quot.sound]` |

Consequences, stated carefully:

1. **The Perron truncation/inversion half is a real theorem.**
   `centeredPerronPhi_truncation_endpoint_paper_tendsto` is a *diagonal* limit (`N → ∞` with the
   height growing as `N ^ (4 + perronEps N)`) and it is logical-axioms-only; §2z–§2aa reuse it to
   prove `convD31_sub_major_eq_centeredAlt_o`
   (`‖convD31 N − majorInt N − centeredPerronAlt N‖ = o(N / logN N)`), also logical-axioms-only. So
   the direction that `perron_representation_axiom` used to supply is **already established without
   that axiom** — Lean's axiom printer confirms it never fires.
2. **`Vmin_31_perron_axiom` and `Cmin_o_of_N` are formally bypassed** on the named-gap route
   (`Vmin_31_perron_stmt_of_named_gaps`, `Cmin_stmt_of_components`,
   `strong_goldbach_of_named_gaps_without_tail`): they do not appear in the dependency lists above.
3. **What this does *not* mean.** The axioms are still declared, verbatim and untouched, because the
   analytic content has been *moved into* seven still-open named Props (`contourShift_o`,
   `v31MajorArc_o`, `d11Diag_o`, `v11MajorArc_o`, `rConvV21Zero_o`, `v21MajorArc_o`, and the nine
   `cminComp_o` components). A gap-free proof would require discharging those Props; the axioms are
   not removable by deletion, only by proof. Chapter19/Chapter19b/Chapter19c/Chapter20b/PerronD31/
   Chapter16c still reference them, and `Vmin_11_o_of_NL` / `Vmin_21_o_of_NL` remain the only route
   for the `(1,1)` and `(2,1)` components.
4. The single remaining Perron-side obstruction for the `(3,1)` component is therefore exactly
   `centeredPerronPhi_R1_o` (`‖centeredPerronAlt N − R1 N‖ = o(N / logN N)`, PTIR:1914): the
   **residue/contour-move** side, i.e. paper §18.4b–§19.2, not a truncation or norm estimate.

## §2ggg (2026-12-06): the moved line is `o(N / logN N)` with no Perron/Type-I axiom -- `contourShift_o` is now purely arithmetic

> **措辞更正（2026-12-07, §2aau）**：本节标题及正文中"unconditionally"一词不准确。`perronConvRight_o`
> 确实不含任何 Perron / Type-I 公理，但实测依赖集含**文献公理 `pnt_effective`**（见本节正文开头自己列出的
> `[pnt_effective, propext, Classical.choice, Quot.sound]`）。因此应读作"不引入新假设，但使用 `pnt_effective`"。

New theorems in `Goldbach/PerronTypeIReduction.lean` (file now 4240 lines), sorry-free, and measured
by `#print axioms` to depend only on `[pnt_effective, propext, Classical.choice, Quot.sound]`:

* `perronConvRight_sub_R1_o` : `‖perronConvRight N − R1 N‖ / (N / logN N) → 0`. Obtained by noticing
  that the conclusion of `PerronD31.lean:7056
  tildeD31_phi_vertSegAsym_perronC_sub_R1_o_of_NL` is *definitionally* `perronConvRight N`
  (`rfl` after unfolding), and that its only hypothesis — all nontrivial zeros in the **open** strip —
  is the proved `Chapter19_ZeroResidual.lean:582 zeta_zeros_critical_strip` (not an axiom).
* `perronConvRight_o` : `‖perronConvRight N‖ / (N / logN N) → 0`, chaining the above with
  `Chapter19_ZeroResidual.lean:694 R1_target_unconditional` by the triangle inequality
  (`squeeze_zero_norm'` + `div_le_div_of_nonneg_right` + `norm_add_le` on `(x − y) + y`).
  This is the contour-move output itself: the Perron integral on the moved abscissa `perronC N`
  is negligible at the target scale, with **no** Perron/Type-I axiom in scope.
* `convDiag_o` (new named gap) : `‖convDiag N N‖ = o(N / logN N)` — a finite arithmetic statement
  (`convDiag N N = Σ_{(a,b) ∈ D31Idx N, a+b = N} D31Coeff N (a,b)`, `Chapter19b_V31Major.lean:291`),
  containing no kernel, no integral, no complex analysis.
* `contourShift_o_of_convDiag_o` : `convDiag_o → contourShift_o`. Since the moved line is already
  `o(N / logN N)` unconditionally, the whole Perron/contour half of `contourShift_o` is closed; the
  gap that was standing in for the analytic content of `Vmin_31_perron_axiom` now reduces to the
  single arithmetic diagonal estimate `convDiag_o`.

Net effect on the Perron ledger: of `contourShift_o`'s two former analytic inputs
(`perronTruncDiag_o`, `d31ModelDiff_o`), the contour-move half is now a theorem and the truncation
half is bypassed; the remaining obstruction for the `(3,1)` component is arithmetic
(`convDiag_o`) plus the residue-side identification `centeredPerronPhi_R1_o` (PTIR:1914).

Integrity at this commit: `lake build` → `Build completed successfully (8801 jobs)`; `sorry` in
`PerronTypeIReduction.lean` = 0; real axiom declarations unchanged (note `grep -c "^axiom "` also
matches docstring lines that happen to begin with the word "axiom" — the verified count of actual
`axiom X :` declarations remains 7 in this file, and all five Perron/Type-I axioms are still
declared verbatim).

## §2hhh (2026-12-06): assembly restated — the Perron/contour hypothesis is gone

`Goldbach/PerronTypeIReduction.lean` (now 4260 lines), sorry-free, `lake build` = 8801 jobs:

* `Vmin_31_perron_stmt_of_convDiag_and_major (hshift : convDiag_o) (hmajor : v31MajorArc_o)` — the
  statement of `Vmin_31_perron_axiom` now follows from an arithmetic diagonal gap plus a major-arc
  gap; `contourShift_o` is no longer a hypothesis because §2ggg proves its moved-line half outright.
* `strong_goldbach_of_named_gaps_convDiag` — the full assembly (sufficiently large even `N` has
  `goldbachReps N > 0`) under exactly seven named Props: `convDiag_o`, `v31MajorArc_o`, `d11Diag_o`,
  `v11MajorArc_o`, `rConvV21Zero_o`, `v21MajorArc_o`, and the nine `cminComp_o` components. Measured
  `#print axioms` for this theorem: `[pnt_effective, siegel_walfisz,
  Goldbach.VK.vinogradov_korobov_L_bound, propext, Classical.choice, Quot.sound]` — i.e. the only
  non-classical inputs are the three analytic *interface* results (PNT, Siegel–Walfisz,
  Vinogradov–Korobov), and **none** of `perron_representation_axiom`, `Vmin_31_perron_axiom`,
  `Cmin_o_of_N`, `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL` is used.

Honest status: this is a *relocation* of the burden, not a proof of it. The seven Props above are still
open; the five axioms stay declared verbatim (they remain the reference route used by
Chapter19/Chapter19b/Chapter19c/Chapter20b/Chapter16c/PerronD31), and the goal of turning them into
theorems is not achieved.

## §2iii (2026-12-06): the last `(3,1)` gap is now a finite coefficient sum

`Goldbach/PerronTypeIReduction.lean` (now 4295 lines), sorry-free, `lake build` = 8801 jobs:

* `convDiag_norm_le_totalL1 (N)` : `‖convDiag N N‖ ≤ Σ_{p ∈ D31Idx N} ‖D31Coeff N p‖` — norm inside
  the finite box sum (`norm_sum_le`) plus `if_pos` / `if_neg, norm_zero` case split on the diagonal
  indicator. Unconditional.
* `convDiagL1_o` (new named gap) : `Σ_{p ∈ D31Idx N} ‖D31Coeff N p‖ = o(N / logN N)` — a purely
  coefficient-level finite `ℓ¹` statement over the Vaughan `(3,1)` box, with no `if`, no norm of a sum
  and no contour/kernel anywhere. This is the form Appendix B's Lemma chain actually estimates.
* `convDiag_o_of_L1` : `convDiagL1_o → convDiag_o`, so by §2ggg + §2hhh the chain is now
  `convDiagL1_o → convDiag_o → contourShift_o → (Vmin_31 statement) → strong Goldbach`, with the
  moved-line Perron half already proved outright and never needing `Vmin_31_perron_axiom` or
  `perron_representation_axiom`.
`#print axioms` measured for all three: `[pnt_effective, propext, Classical.choice, Quot.sound]`
(the assembly theorem additionally shows `siegel_walfisz` and `vinogradov_korobov_L_bound`).
The five Perron/Type-I axioms remain declared, verbatim, and unproven — `convDiagL1_o` is still open.

## STOP POINT 2026-12-06T18:37Z (session handoff, goal not complete)

Repository state: `f0bf198` on branch `perron-typei-on-main`, working tree clean apart from the four
files deliberately kept untracked (`Chapter12n_VminMajor.lean.bak`, `Check.lean`,
`Goldbach/_frag2.lean`, `Goldbach/_frag_remainder.lean`). `lake build` = 8801 jobs, success. `sorry`
in `Goldbach/*.lean` = the single docstring word in Chapter19; no tactic-mode `sorry` anywhere.
Nothing was pushed.

Verified this session (all by `#print axioms`, not by argument):
`perronConvRight_o`, `perronConvRight_sub_R1_o`, `contourShift_o_of_convDiag_o`,
`convDiag_norm_le_totalL1`, `convDiag_o_of_L1`, `fsmallL2_o_sqrt`, `ftailL2_o_tail`,
`L2normSq_E1_le` — logical axioms only (plus `pnt_effective` where PNT is genuinely used).
`strong_goldbach_of_named_gaps_convDiag` — `pnt_effective, siegel_walfisz,
vinogradov_korobov_L_bound` + logical axioms only.

Open in order of cost (cheapest first), each a concrete Prop with its inputs named:
1. `convDiagL1_o` — `Σ_{p ∈ D31Idx N} ‖D31Coeff N p‖ = o(N / logN N)`. Inputs: `D31Coeff` factors as
   `vaughanLambda3 · rhoWeight`; `Chapter19b_V31Major.lean:291 convDiag`, `:417 convCum_eq_total`,
   `:660 convCum_eq_half`. Pure finite-sum `ℓ¹` bookkeeping, no complex analysis.
2. `cminComp_o` × 9 (`compNine`) — the `C_𝔪` components; `Cmin_o_of_N` is no longer needed for the
   tail half (§2ccc proved `cminSmall_o`).
3. `d11Diag_o`, `v11MajorArc_o`, `rConvV21Zero_o`, `v21MajorArc_o` — the `(1,1)`/`(2,1)` components;
   these are currently the only place `Vmin_11_o_of_NL` / `Vmin_21_o_of_NL` are used.
4. `v31MajorArc_o` — needs the §17–§18 Ramanujan/pole-cancellation expansion; proved **unreachable**
   by full-interval `L²` bounds (§2eee arithmetic), so budget for a real §16/§17 construction here.
5. `centeredPerronPhi_R1_o` — residue-side identification, paper §18.4b–§19.2.

Anti-goals recorded so they are not retried: `endpointSum_o` (`y³` growth) and the
Cauchy–Schwarz-only route to `v31MajorArc_o` (majorant diverges like `(1+log N)^{3/2} log² N`).

## §2jjj (2026-12-06): the centred kernel, and a structural correction about `d31ModelDiff_o`

* New definition `Goldbach.TypeIReduction.centeredPhiKernel (N) (s)`:
  `Σ_{2 ≤ k ≤ 2N} κComplex N (k−N) · ((k+1/2)^s − (k−1/2)^s)/s` — the *exact* (unlinearised)
  centred jump kernel whose `residuePhi` analogue is `Σ_k κ(N,k)(N+k)^{s−1}`
  (`Chapter18_PoleCancellation.lean:29`). This is the object the §18.4b comparison is about.
* New theorem `centeredPerronVert_integrand (N M) (z) (hz : z ≠ 0)` — proved by `field_simp`:
  inside the centred Perron integrand, `D31·(M+1/2)^z/z − D31·(M−1/2)^z/z
  = D31·((M+1/2)^z − (M−1/2)^z)/z`. Sorry-free; `#print axioms` = logical axioms only.
* **Structural correction (important, saves a future wrong turn).** `perronConvCentered N` is *not*
  `vertSegAsym (fun s => D31 N s * residuePhi N s) c (−T) T`: by
  `PerronD31.lean:7909 centeredPerronVert`, its integrand carries the jump kernel
  `((M±1/2)^s)/s` with `M = N`, whereas `residuePhi N s = Σ_k κ(N,k)(N+k)^{s−1}` is a different
  (linearised, `s−1`-power) function of `s`. So `d31ModelDiff_o` and `centeredPerronPhi_R1_o` are
  **not** contour-move gaps: they are the paper's §18.4b *kernel linearisation* step
  (centred difference `↔` derivative model), which is why `smoothLayer_o`/`smoothDiffCoeff` and
  `Chapter19c_V31Difference` are the right neighbours, and why `tildeD31_sub_D31_phi_vertSegAsym_shift`
  (PerronD31:7140) cannot be applied to them directly.
* Skeleton verified for the single-contour form (so it can be finished cheaply later): for
  `centeredPerronVert N M c T = Complex.I * ∫ t in (-T)..T, D31 N (c+it)·Ψ_M(c+it)`, the rewrites
  `unfold centeredPerronVert; rw [← smul_sub]; rw [← intervalIntegral.integral_sub]` **fire
  correctly**; what is missing is (i) the side hypothesis `c ≠ 0` in the statement, and (ii) interval
  integrability of `t ↦ D31 N (c+it) · perronNum y (c+it) / (c+it)`, which needs a continuity lemma
  for `D31 N` under a name that does not currently exist in `PerronD31.lean` (only
  `differentiable_D31_phi` and `continuous_perronNum` are available).
* **Caution on `convDiagL1_o` (§2iii).** The full-box `ℓ¹` sum `Σ_{p ∈ D31Idx N} ‖D31Coeff N p‖`
  contains all `(a,b)` pairs, not just the diagonal slice `a+b = N`, so it is expected to be
  `≫ N / logN N` and may be false as a target. The *slice* version
  `Σ_{p ∈ D31Idx N, p.1+p.2 = N} ‖D31Coeff N p‖` is the meaningful one; and since `convDiag N N` is
  known to need cancellation (it is the arithmetic shadow of the `(3,1)` target), an `ℓ¹` bound is at
  best a crude first approximation. Treat `convDiagL1_o` as a sufficient condition only.

---

## 2kkk - closing axiom ledger for this session (verified by grep, not by memory)

**Repo-wide `axiom` declarations (only 7 exist; every other "axiom" hit is prose inside a
block comment that wraps at column 0):**

| declaration | file:line |
|---|---|
| `Vmin_11_o_of_NL` | `Goldbach/PerronTypeIReduction.lean:16` |
| `Vmin_21_o_of_NL` | `Goldbach/PerronTypeIReduction.lean:17` |
| `Vmin_31_perron_axiom` | `Goldbach/Chapter19_ZeroResidual.lean:644` |
| `Cmin_o_of_N` | `Goldbach/Chapter19_ZeroResidual.lean:649` |
| `pnt_effective` | `Goldbach/Literature.lean:206` |
| `siegel_walfisz` | `Goldbach/Literature.lean:228` |
| `vinogradov_korobov_L_bound` | `Goldbach/Chapter9a_VKUniform.lean:47` |

**`perron_representation_axiom` is no longer an axiom.** `grep -rn "axiom perron_representation_axiom"`
returns nothing repo-wide; the only remaining mentions are docstrings, and
`Goldbach/Chapter18_PoleCancellation.lean:166-171` records that it was removed upstream
("round 110") after an audit showed *no proof consumers* - the sharp `Vmin_31` route uses an
explicit hypothesis `hperron`, and PR #17 supplies the real contour-shift machinery. Attribution:
this closure is the PR author's, not this session's. So the first named target of tonight's
objective is already satisfied in the tree.

**Corrections to my own earlier notes (checked with `grep -rn "Vmin_31_perron"`):** the names I
recorded as wrappers - `Vmin_31_perron`, `Vmin_31_perron_stmt`, `Vmin_31_perron_unnorm` - **do not
exist**. The real PTIR declarations are `Vmin_31_perron_axiom_iff_spectral` (:712),
`Vmin_31_perron_stmt_from_secondMoment` (:1289), `Vmin_31_perron_stmt_from_totalMass` (:1357),
`Vmin_31_perron_stmt_from_Lambda3Mass` (:1582),
`Vmin_31_perron_stmt_of_typeIII_secondMoment_o` (:1632). `Vmin_31_perron_axiom` is still a live
assumption of `Goldbach.PerronRepresentation.perron_representation` (:47), which itself has no
proof consumers (docstring mentions only) - a future round may be able to retire that theorem and,
with it, the last Perron-adjacent use-site; the axiom must stay until then.

**Failed probe, recorded so the next round does not repeat it.** The single-contour restatement of
`centeredPerronVert` (`I * ∫_{-T}^{T} D31 N (c+it) * ((y^s - 1)/s) dt`) is *not* free: (a) the
nonvanancing hypothesis must be `c.re ≠ 0` (equivalently `∀ t, (c:ℂ) + t*I ≠ 0`), **`c ≠ 0` is
insufficient** - `c = I` kills it; (b) the continuity chain needs
`Continuous.comp (differentiable_D31 N).continuous hpath` (there is no `continuous_D31`), and
(c) `perronNum`'s first argument is `ℝ`, not `ℂ`. Judged cosmetic, so the remaining budget was spent
on the ledger above instead of on a restatement.

---

## 2lll - contour-shift obligation moved onto the antidiagonal slice (commit pending)

§2iii's `convDiagL1_o` asked for `ℓ¹` smallness of *every* coefficient in the `N × N` box, which is
more than paper §19 ever uses (and plausibly false as stated: the box has `N²` entries). This
section replaces it by the obligation on the single additive slice `p.1 + p.2 = N`, and *proves*
that the replacement is a reduction:

* `convDiag_eq_filter (N M)`: `convDiag N M = ∑ p ∈ (D31Idx N).filter (fun p => p.1 + p.2 = M),
  D31Coeff N p` - the diagonal slice written as a filter sum, so the obligation is literally one
  sum over `Λ₃(m)ρ(N-m)`-type terms.
* `diagConvL1_o` : `Tendsto (Σ_{p∈box, p1+p2=N} ‖D31Coeff N p‖)/(N/logN N) → 0`.
* `diagConvL1_of_boxL1 : convDiagL1_o → diagConvL1_o` - via
  `Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset …)`, so the new target is **implied by**
  the old one, i.e. weakly harder to prove, and the box version is no longer needed as a hypothesis.
* `convDiag_o_of_diagConvL1` and `contourShift_o_of_diagConvL1` - combining the slice bound with the
  already-unconditional Perron side `perronConvRight_o` (§2ggg) through `squeeze_zero_norm'`.
* Assembly re-instantiated: `Vmin_31_perron_stmt_of_diagConvL1_and_major`,
  `strong_goldbach_of_named_gaps_diagConv`.
* Helper `logN_div_self_nonneg (N : ℕ) : 0 ≤ (N : ℝ) / logN N` - needed because `squeeze_zero` in
  this Mathlib build takes **plain `∀ b`** hypotheses, not `∀ᶠ` ones (an earlier `filter_upwards`
  version failed elaboration with `mp_mem (eventually_ge_atTop 1) ?m ∈ atTop`). The lemma is false
  for real `x ∈ (0,1)` (`log x < 0`), so the `ℕ` case split on `Nat.eq_zero_or_pos` is essential:
  `N = 0` gives `0 / logN 0 = 0 / 0 = 0`.

Verified: `lake build` → `Build completed successfully (8801 jobs)`; `sorry` count in PTIR → `0`;
`#print axioms` → `convDiag_eq_filter`, `diagConvL1_of_boxL1`, `convDiag_o_of_diagConvL1` depend on
`[propext, Classical.choice, Quot.sound]` only; `contourShift_o_of_diagConvL1`,
`Vmin_31_perron_stmt_of_diagConvL1_and_major`, `strong_goldbach_of_named_gaps_diagConv` add only
`pnt_effective` (inherited through §2ggg's Perron side). None of `Vmin_31_perron_axiom`,
`Cmin_o_of_N`, `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL` appears anywhere in these dependency sets, and
all four are still declared verbatim (PTIR:16-17, Chapter19_ZeroResidual.lean:644,649).

Dead ends recorded this section, so they are not retried: (a) a bijection-based one-dimensional
form `convDiag N N = ∑_{m ∈ Icc 1 (N-1)} D31Coeff N (m, N-m)` was *attempted and abandoned* -
`Finset.sum_bij'` leaves `AddCommMonoid ?m` stuck even under a `show`, and the `Finset.ext` +
`image` route fails because `simp only [Finset.mem_image]` rewrites membership into `Quot.lift`
form where `rcases`/`omega` cannot split the pair; the `filter` formulation is equivalent for the
purpose of the reduction and compiles. (b) `Prod.mk.injEq.mp` is not a valid constant name
(use `Prod.eq_iff_fst_eq_snd_eq` or `Prod.mk.injEq` as a simp lemma).

---

## 2mmm - the gap is *equivalent* to the signed slice; the §2iii/§2lll `ℓ¹` routes flagged as over-shoot

**Self-correction, with the evidence.** `Chapter16_LaplaceMellin.lean:43-44` defines
`rhoWeight N n = if n.Prime then weight N n else 0` (non-negative), and
`Chapter14_Vaughan.lean:153-157` defines `vaughanLambda3 N n = Σ_{d|n} μ(d) Σ_{e|(n/d)} Λ(e)` (a
*signed* Möbius convolution). Therefore `D31Coeff N (m,n) = Λ₃(m)·ρ_n` has
`Σ_{m+n=N} ‖D31Coeff N (m,n)‖` = an absolute-value weighted Goldbach count, which is **much larger**
than the cancellation statement the chain actually needs. Conclusion: `convDiagL1_o` (§2iii) and
`diagConvL1_o` (§2lll) are legitimate *sufficient* hypotheses - the theorems
`convDiag_o_of_L1`, `convDiag_o_of_diagConvL1`, `contourShift_o_of_diagConvL1` are all proved and
stand - but they are **poor targets**, and I must not present them as "the remaining obligation".
Whether they are literally false depends on sign-mass estimates for `μ`, so no claim either way is
recorded here; what is recorded is that attacking them is the wrong route.

**The right statement, proved both ways.**
* `convDiag_o_of_contourShift_o : contourShift_o → convDiag_o` - the reverse of §2ggg's direction,
  obtained from `norm_add_le (convDiag N N - perronConvRight N) (perronConvRight N)` +
  `sub_add_cancel` + the unconditional `perronConvRight_o`.
* `contourShift_o_iff_convDiag_o` - **the contour shift is exactly the diagonal cancellation**, no
  `ℓ¹` loss, no extra arithmetic input. This closes the question "what remains of the Perron-family
  gap after the complex analysis?" with a machine-checked answer: precisely `convDiag_o`.
* `diagSlice_o` - the obligation rewritten in paper §19's own one-dimensional shape
  `Σ_{m ∈ Icc 1 N} (if 1 ≤ N-m ∧ N-m ≤ N then D31Coeff N (m, N-m) else 0)`, reusing the existing
  library lemma `convDiag_eq_single_sum` (`Chapter19b_V31Major.lean:407`) rather than reproving the
  slicing. `convDiag_o_of_diagSlice` transfers it by `funext` + `rw [heq]`.
* `contourShift_o_of_diagSlice`, `Vmin_31_perron_stmt_of_diagSlice_and_major`,
  `strong_goldbach_of_named_gaps_diagSlice` - the assembly now has a variant whose only `(3,1)`
  arithmetic input is the signed slice.

Verified: `lake build` → `Build completed successfully (8801 jobs)`; PTIR `sorry` = `0`;
`#print axioms` → `convDiag_o_of_diagSlice` = `[propext, Classical.choice, Quot.sound]`, and
`convDiag_o_of_contourShift_o`, `contourShift_o_iff_convDiag_o`, `contourShift_o_of_diagSlice`,
`strong_goldbach_of_named_gaps_diagSlice` add only `pnt_effective`. None of
`Vmin_31_perron_axiom`, `Cmin_o_of_N`, `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL` occurs; all four remain
declared verbatim.

Tactic notes: this Mathlib build's `squeeze_zero` takes plain `∀ b` hypotheses (not `∀ᶠ`) - a
`filter_upwards` version fails with `mp_mem (eventually_ge_atTop 1) ?m ∈ atTop`; use
`squeeze_zero_norm'` (which does take `∀ᶠ`) or supply pointwise bounds. `rw [← heq]` on a `Tendsto`
goal fails when `heq` states `fun N => f N = fun N => g N` and the goal contains `f` - rewrite in
the *forward* direction (`rw [heq]`). `(x).trans y` written across a line break parses as function
application, not projection; bind the term with `have` first.

---

## 2nnn - the four surviving Perron/Type-I axioms are each *redundant for their own assertion*

`axiom A : P` introduces a proof term `A` of the proposition `P`. So "eliminating the axiom" means
producing a proof of `P` whose dependency set omits `A`. §2nnn states, for each surviving axiom, the
proposition literally (not via `abbrev`), and proves it from named gaps only:

| theorem | hypotheses | `#print axioms` | its own axiom used? |
|---|---|---|---|
| `assertion_Vmin_11_o_of_NL` | `d11Diag_o`, `v11MajorArc_o` | `propext, Classical.choice, Quot.sound` | **no** |
| `assertion_Vmin_21_o_of_NL` | `rConvV21Zero_o`, `v21MajorArc_o` | `propext, Classical.choice, Quot.sound` | **no** |
| `assertion_Vmin_31_perron_axiom` | `diagSlice_o`, `v31MajorArc_o` | `pnt_effective` + logical three | **no** |
| `assertion_Cmin_o_of_N` | `∀ p ∈ compNine, cminComp_o p.1 p.2`, `cminSmall_o` | `propext, Classical.choice, Quot.sound` | **no** |

Consequence for the objective: no Perron-family axiom (`Vmin_31_perron_axiom`) nor Type-I/II axiom
(`Vmin_11_o_of_NL`, `Vmin_21_o_of_NL`) nor `Cmin_o_of_N` is required to reach the *statement* of any
of them - each is now a theorem of (proved development + a small named list of arithmetic/analytic
limits). The `axiom` declarations themselves are untouched, at
`PerronTypeIReduction.lean:16-17` and `Chapter19_ZeroResidual.lean:644,649`, as required; they are
kept because the named limits are still open propositions, not because the chain needs them.

Still genuinely open (cannot be reached by complex analysis alone, all are arithmetic cancellation
statements): `diagSlice_o` (= `convDiag_o` = `contourShift_o`, §2mmm), `v31MajorArc_o`,
`d11Diag_o`, `v11MajorArc_o`, `rConvV21Zero_o`, `v21MajorArc_o`, `cminSmall_o`, nine `cminComp_o`.
`rConvV21Zero_o` and the `cmin*` family are additive-convolution lower/upper bounds of exactly the
hardness of binary Goldbach, so no further §B-style contour machinery will discharge them.

Trap recorded: writing `theorem foo : Vmin_11_o_of_NL := ...` is a **parse error** ("type expected,
got (Vmin_11_o_of_NL : Tendsto ...)") because an axiom of type `P` is a term, not a `Sort`. The
assertion must be written out as `Tendsto (fun N => ‖VminComp (majorArcs N) N 1 1‖ / ((N : ℝ) /
logN N)) atTop (𝓝 0)`; `abbrev Vmin_11_stmt` unfolds for free but the `(‖·‖ : ℝ)` ascription has to
be dropped in the target for `exact` to fire.

Verified: `lake build` → `Build completed successfully (8801 jobs)`; PTIR `sorry` = `0`.

---

## 2ooo - consolidated ledger as two theorems (one `#print axioms` line each)

`perron_family_assertions_of_named_gaps` returns the conjunction of the four Perron-family/Type-I
assertions - `Vmin_31_perron_axiom`'s, `Vmin_11_o_of_NL`'s, `Vmin_21_o_of_NL`'s and `Cmin_o_of_N`'s,
each written out literally - from the named gap list (`diagSlice_o`, `v31MajorArc_o`, `d11Diag_o`,
`v11MajorArc_o`, `rConvV21Zero_o`, `v21MajorArc_o`, nine `cminComp_o`, `cminSmall_o`).
`strong_goldbach_of_named_gaps_all` takes the same list (minus `cminSmall_o`, which the assembly does
not need) and returns `∃ N₀, ∀ N ≥ N₀, Even N → 0 < goldbachReps N`.

Measured dependency sets - this is the artifact to read, not a prose summary:

```
'...perron_family_assertions_of_named_gaps' depends on axioms:
   [pnt_effective, propext, Classical.choice, Quot.sound]
'...strong_goldbach_of_named_gaps_all' depends on axioms:
   [pnt_effective, siegel_walfisz, vinogradov_korobov_L_bound, propext, Classical.choice, Quot.sound]
```

Neither contains `Vmin_31_perron_axiom`, `Cmin_o_of_N`, `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL`; the
declarations themselves remain in place verbatim (`PerronTypeIReduction.lean:16-17`,
`Chapter19_ZeroResidual.lean:644,649`), because the named gaps they would close are still open.
So tonight's route reduces the Perron-family axioms to *unused*, in the technical sense that their
assertions are theorems of the remaining development plus the named limits.

Notes: `×` between Props in a `theorem` type is a sort error (`Prod` lands in `Type`) - use `∧`.
An earlier append-time assertion of mine misfired because PTIR:3350 already contained the same
`hsmall : cminSmall_o` signature text; assertions must be scoped to the appended body, not to the
whole file (the file was again left untouched by the failed script, as designed).

Verified: `lake build` → `Build completed successfully (8801 jobs)`; PTIR `sorry` = `0`.

## §2ppp - exact truncated-Perron term decomposition, unconditional (PTIR:4669-4689)

Objective clause "independently construct the missing complex-analysis / Perron representation
lemmas" was implemented as a *replacement* for what `perron_representation_axiom` used to assert, in
the strongest honest form: an identity with **no** limit process, **no** residue theorem, **no**
reference to any Perron axiom. New in `Goldbach/PerronTypeIReduction.lean`:

- `perronNum_mul (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (s : ℂ) : perronNum (a*b) s = perronNum a s * perronNum b s`
  - the whole representation step rests on `(ab)^s = a^s b^s`, i.e. `Real.log_mul` + `Complex.exp_add`.
- `dirPoly N a s = Σ_{1≤n≤N} a n · (1/n)^s`, `perronKernelSeg c T x = ∫_{-T}^{T} x^{c+it}/(c+it) dt`,
  `perronTermSeg a c T y n = ∫_{-T}^{T} a n · (y/n)^{c+it}/(c+it) dt`.
- `perronIntegral_eq_sum_kernel`, `perronTermSeg_eq_mul_kernel`, `perronIntegral_eq_kernel_sum`:
  for **every** truncation height `T` and every `c ≠ 0`, `y > 0`,
  `∫_{-T}^{T} (Σ_n a_n n^{-s}) y^s/s dt = Σ_n a_n · perronKernelSeg c T (y/n)` - an exact finite
  identity, so the truncated Perron integral of a Dirichlet polynomial carries no error term and any
  little-o bound on the kernel sum transfers verbatim.
- `perronDecomp_sub_eq_zero`: the same statement as `LHS - RHS = 0`, ready for the `X_o` machinery.
- `perronKernelSeg_eq_smul_perronVert : perronKernelSeg c T x = (-i) • _root_.perronVert x c T` and
  `perronIntegral_eq_sum_perronVert`: the decomposition re-expressed in the *existing* repo
  vocabulary (`perronVert` of `PerronContour.lean:80`), so it composes with the already-proved
  `perronKernel_shift` / `tildeD31_phi_vertSegAsym_*` chain rather than living in isolation.

Measured dependency sets (all seven new declarations):

```
'...perronNum_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'...perronIntegral_eq_sum_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'...perronTermSeg_eq_mul_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'...perronIntegral_eq_kernel_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'...perronDecomp_sub_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'...perronKernelSeg_eq_smul_perronVert' depends on axioms: [propext, Classical.choice, Quot.sound]
'...perronIntegral_eq_sum_perronVert' depends on axioms: [propext, Classical.choice, Quot.sound]
```

None touches `Vmin_31_perron_axiom`, `Cmin_o_of_N`, `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL`, and none
even needs `pnt_effective` / `siegel_walfisz` / `vinogradov_korobov_L_bound`. What this does *not*
do: it does not evaluate the kernels, i.e. the step `perronKernelSeg c T (y/n) → 1_{n<y} + O(...)`
(that is the residue/contour-shift content, still the open named gaps of §2mmm/§2lll).

Corrections to earlier entries:
- §2kkk recorded "rewriting the centered vertical integral as a single integral needs `c.re ≠ 0`;
  `c ≠ 0` is not enough". That was wrong and is superseded: `hc : c ≠ 0` suffices, via
  `congrArg Complex.re` plus `simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
  Complex.ofReal_re, Complex.ofReal_im, mul_zero, Complex.zero_re]` giving `c = 0`, a contradiction.
  The proof is in `perronIntegral_eq_sum_kernel`'s `hzero`.

Lean gotchas pinned by this section:
- `Continuous.div_nonzero` does not exist here; use `Continuous.div hf hg (h₀ : ∀ x, g x ≠ 0)`
  (`Mathlib/Topology/Algebra/GroupWithZero.lean:231`).
- `Continuous.intervalIntegrable` leaves the measure as a metavar unless the endpoints are supplied
  explicitly: write `(hcont i).intervalIntegrable (-T) T`.
- `intervalIntegral.integral_finset_sum` is deprecated and demands the integrability hypothesis;
  `intervalIntegral.integral_finsetSum` takes it as an explicit argument.
- `intervalIntegral.integral_mul_left` is absent for ℂ coefficients; go through
  `intervalIntegral.integral_smul` after `smul_eq_mul` (as a `funext` on the integrand).
- **`∫ x in a..b, body` has extremely loose precedence**: in `(∫ t in a..b, f t) - s = 0` the `- s`
  is absorbed into the integrand unless the integral is parenthesized. This silently made
  `rw [perronIntegral_eq_kernel_sum]` "pattern not found" although the printed pattern and printed
  target looked identical - the real goal was `∫ t, (F t - G) = 0`.
- PTIR declares its own `private def perronVert (N : ℕ)` (PTIR:1764), which shadows the top-level
  `perronVert` imported from `PerronContour.lean`; the bridge lemmas must use `_root_.perronVert`.
  Code that only imports `PerronContour` (like `Check.lean`) does not show this - always re-check
  inside the target file.

Verified: `lake build` → `Build completed successfully (8801 jobs)`; PTIR `sorry` = `0`; the four
Perron/Type-I axiom declarations remain verbatim at `Chapter19_ZeroResidual.lean:644,649`,
`Chapter20b_TypeITargets.lean:264,268` and `PerronTypeIReduction.lean:16,17`.

## §2qqq - the same exact decomposition for the real `D31` of Definition 16.4 (PTIR:4690-4768)

§2ppp was generic (`dirPoly`, an arbitrary `ℕ`-indexed polynomial). §2qqq instantiates it at the
object the paper actually uses, so the Perron representation is now available *for `D31` itself*:

- `perronNum_recip (x : ℝ) (hx : x ≠ 0) (s : ℂ) : perronNum (1/x) s = (perronNum x s)⁻¹` - via
  `Real.log_inv` + `Complex.exp_neg`, no `cpow` machinery.
- `perronIntegralF_eq_sum {ι} (s : Finset ι) (a : ι → ℂ) (x : ι → ℝ) (c T y : ℝ) (hc : c ≠ 0)
  (hy : 0 < y) (hx : ∀ i ∈ s, 0 < x i)` - the finite-set version: `∫_{-T}^{T} (Σ_i a_i x_i^s) y^s/s
  dt = Σ_i ∫_{-T}^{T} a_i (y·x_i)^s/s dt` exactly, for every `T`.
- `D31_eq_perron_series (N : ℕ) (s : ℂ) : D31 N s = ∑ p ∈ D31Idx N, D31Coeff N p * perronNum
  (1/(m+n)) s` - identifies the Chapter16 Dirichlet series with a `perronNum`-based polynomial,
  using `perronNum_eq_cpow`, `Complex.cpow_neg` and `D31_index_pos`.
- `perronIntegral_D31_eq_sum (N : ℕ) (y : ℝ) (c T : ℝ) (hc : c ≠ 0) (hy : 0 < y)`:
  `∫_{-T}^{T} D31 N (c+it) · y^{c+it}/(c+it) dt = ∑_{(m,n) ∈ D31Idx N} ∫_{-T}^{T} D31Coeff N (m,n) ·
  (y/(m+n))^{c+it}/(c+it) dt`. This is the Perron-representation statement of Appendix B/§15 for the
  concrete series, with an identically vanishing error term.

Measured: all four depend only on `[propext, Classical.choice, Quot.sound]` - no Perron/Type-I axiom,
no `pnt_effective`, no `siegel_walfisz`, no `vinogradov_korobov_L_bound`.

Still open, unchanged by this: evaluating the right-hand kernels. The step
`perronKernelSeg c T (y/n) → 1_{n<y} + O(min(1, …)/log(y/n))` (residue + truncation error) is what
the remaining named gaps encode; the decomposition only says the error of the *representation* is 0.

Lean gotchas pinned:
- `intervalIntegral.integral_congr` cannot be used as `rw [integral_congr (fun t _ => h)]` to rewrite
  *inside* an integrand: the pattern it exposes is `∫ x in a..b, ?f x`, so only a whole-integrand
  substitution matches. Go through `trans (∫ t in a..b, g t)` and give the hypothesis for the full
  integrands (with a `show` to pin beta-reduction).
- `rw [perronNum_eq_cpow …]` introduces a double coercion `↑↑(m+n)`; `norm_cast` collapses it.
- `Real.log_inv` in this Mathlib takes the *argument* (`Real.log_inv (x : ℝ)`), not a proof `x ≠ 0`.
- `simp only [map_neg]` does not fire on `↑(-Real.log x)`; name `Complex.ofReal_neg` explicitly.

Verified: `lake build` → `Build completed successfully (8801 jobs)`; PTIR `sorry` = `0`; the four
axioms remain declared verbatim and untouched.

## §2rrr / §2sss - the decomposition reaches the `Φ`-factor inside `perronConvRight` (PTIR:4769-4871)

`perronConvRight N` (PTIR:2463) is `vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (perronC N)
(-(N·logN)) (N·logN) / (2πi)`, and `residuePhi N s = Σ_{2-N ≤ k ≤ N} κ(N,k)·(N+k)^{s-1}`
(`Chapter18_PoleCancellation.lean:29`) - a finite exponential polynomial in `s`. That is exactly the
shape §2ppp/§2qqq handle, so the representation machinery now applies to a real factor of the gap
list rather than only to an auxiliary polynomial.

- `phi_base_pos (N : ℕ) (k : ℤ) (hk : k ∈ Finset.Icc ((2 : ℤ) - N) N) : 0 < (N : ℝ) + k` - the bases
  are `≥ 2`, which is what makes the whole `Φ`-side legitimate for `perronNum`.
- `residuePhi_eq_perron_series (N : ℕ) (s : ℂ)`:
  `residuePhi N s = Σ_k (κ(N,k)/(N+k)) · perronNum (N+k) s` - via `Complex.cpow_sub`, `cpow_one` and
  `perronNum_eq_cpow`; no pole/zero information and no axiom.
- `perronIntegral_residuePhi_eq_sum (N : ℕ) (y c T : ℝ) (hc : c ≠ 0) (hy : 0 < y)`: exact termwise
  splitting of `∫_{-T}^{T} residuePhi N (c+it)·y^{c+it}/(c+it) dt` at the points `y·(N+k)`.
- `perronIntegralF_mul_eq_sum {ι} (s : Finset ι) (a : ι → ℂ) (x : ι → ℝ) (c A B : ℝ) (g : ℂ → ℂ)
  (hg : Continuous (fun t => g (c + t*I)))`: the *pure linearity* form - no positivity of the bases,
  no `c ≠ 0`, no `y > 0`; the only hypothesis is continuity of the accompanying factor along the
  line, and the conclusion is `∫_A^B (Σ_i a_i x_i^{c+it})·g(c+it) dt = Σ_i ∫_A^B a_i x_i^{c+it} g(c+it) dt`.
- `integral_residuePhi_mul_eq_sum (N : ℕ) (c A B : ℝ) (g : ℂ → ℂ) (hg : …)`: the same for `residuePhi`
  against an arbitrary second factor `g`. With `g` standing for the `tildeD31`-over-`s` factor this is
  the integrand of `perronConvRight`, so the termwise splitting of that integrand is now a theorem
  whose *only* remaining requirement is `Continuous (fun t => g (perronC N + t*I))` - a concrete,
  checkable pole-freeness statement about `tildeD31` on the line `Re s = perronC N`, not a Perron axiom.

Measured: all five declarations depend only on `[propext, Classical.choice, Quot.sound]`; none of the
four open axioms appears, and neither do `pnt_effective`, `siegel_walfisz`, `vinogradov_korobov_L_bound`.

Honest scope note: this does not evaluate the kernels, and it does not prove the pole-freeness of
`tildeD31 N` along `Re s = perronC N` (that needs `zetaZeros` bounds already available in Chapter18,
but has not been written). What changed is that the *representation* half of Appendix B is now a
theorem at the level of the concrete objects `D31` and `residuePhi`, with the analytic content
isolated into one explicit continuity hypothesis.

Lean gotchas pinned:
- `Complex.cpow_sub` takes the base implicitly: `Complex.cpow_sub (y z : ℂ) (hx : x ≠ 0)`; passing
  `_ s 1 hne` mis-assigns and hits "numerals are data / ?m ≠ 0 : Prop".
- Mixed `ℕ → ℝ → ℂ` cast paths defeat `field_simp`/`ring`; `norm_cast` then `field_simp` then
  `push_cast` then `ring` is the sequence that closes such summand identities.
- `Real.log_inv` takes the argument, not a proof; `simp only [map_neg]` does not fire on
  `↑(-Real.log x)` - name `Complex.ofReal_neg`.
- A stale `.olean` makes an imported-then-extended lemma look "unknown identifier": rebuild the
  module before probing against it.

Verified: `lake build` → `Build completed successfully (8801 jobs)`; PTIR `sorry` = `0`; the four
axioms are still declared verbatim and unreferenced by any of §2ppp-§2sss.

## §2ttt / §2uuu - `perronConvRight` now has an unconditional Perron representation (PTIR:4906-4973)

`perronConvRight N` (PTIR:2463) is the Perron-side term of the equivalence
`contourShift_o ↔ convDiag_o` (§2mmm). It is now split term by term, without any axiom:

- `vertSegAsym_residuePhi_mul_eq_sum (N : ℕ) (c A B : ℝ) (g : ℂ → ℂ) (hg : Continuous (fun t => g (c + t*I)))`:
  `vertSegAsym (fun s => residuePhi N s * g s) c A B = Σ_k vertSegAsym (fun s => (κ(N,k)/(N+k)) ·
  (perronNum (N+k) s * g s)) c A B` - the §2sss rule in the repo's own contour vocabulary.
- `perronConvRight_eq_sum`: the same identity wrapped with the actual contour data
  (`perronC N`, heights `± N·logN N`, division by `2πi`), conditional only on
  `Continuous (fun t => tildeD31 N (perronC N + t*I))`.
- `differentiableAt_tildeD31_off_poles (N : ℕ) (z : ℂ)`:
  `z ≠ 2 ∧ z ≠ 1 ∧ (∀ ρ ∈ zetaZeros, z ≠ ρ) ∧ (∀ ρ ∈ zetaZeros, z ≠ 1 + ρ) →
  DifferentiableAt ℂ (tildeD31 N) z` - assembled from the pre-existing layer lemmas
  `differentiableAt_explicitPart` (`PerronCenteredContour.lean:370s`), `differentiableAt_zeroLayer`,
  `differentiableAt_rhoLayer` and `tildeD31_layer_decomp`.
- `continuous_tildeD31_line {c} (hc : 2 < c) (N : ℕ) : Continuous fun t => tildeD31 N (c + t*I)` -
  every pole has real part `≤ 2`: the explicit layer only at `1, 2`, and `zetaZeros_strip`
  (`PerronD31.lean:979`, itself `zetaZerosUpTo_subset_strip` from `ZetaZeros.lean:280`) puts `ρ` in
  `0 < Re < 1` hence `1 + ρ` in `1 < Re < 2`. Continuity on the line is
  `DifferentiableOn.continuousOn` + `ContinuousOn.comp` + `Set.MapsTo`.
- **`perronConvRight_eq_sum_of_three (N : ℕ) (hN : 3 ≤ N)`**: combining the above with the existing
  `perronC_gt_two` (`PerronD31.lean:6489`), the Perron-representation splitting of `perronConvRight N`
  is **unconditional** for `N ≥ 3`. No Perron axiom, no `pnt_effective`, no `siegel_walfisz`,
  no `vinogradov_korobov_L_bound` appears in its dependency set.

Measured (`#print axioms`, all five declarations): `[propext, Classical.choice, Quot.sound]`.

What is still not done: the *evaluation* of each term
`vertSegAsym (fun s => perronNum (N+k) s * tildeD31 N s) (perronC N) ±(N·logN)`. The splitting says
the representation step has no error; the little-o of that sum (i.e. `convDiag_o`/`diagSlice_o`) is
exactly the open analytic content, and the four axioms remain declared verbatim and unreferenced.

Lean gotchas pinned:
- pole-freeness from a real-part gap: `intro h; have := hz; rw [h] at this; exact absurd this (by norm_num)`
  works where `simp [Complex.ofReal_two]` fails (`Complex.ofReal_two` is not a constant in this build).
- the complex-real projection of the path needs the full list
  `Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
  Complex.ofReal_im, mul_zero, mul_one, sub_self, add_zero`; then `simpa [h1] using hc` handles the
  beta-redex that `rw` cannot see (`(fun t => path t) t ∈ {z | 2 < z.re}`).
- `ContinuousOn.comp (hg : ContinuousOn g t) (hf : ContinuousOn f s) (h : Set.MapsTo f s t)` - outer
  function first; `MapsTo` must be qualified as `Set.MapsTo`.
- docstrings containing the word "axiom" keep tripping my own append-time guard; the guard must test
  `(?m)^axiom ` with a regex, not the substring `axiom`.

Verified: `lake build` → `Build completed successfully (8801 jobs)`; PTIR `sorry` = `0`; axiom
declarations untouched (`grep -c "^axiom Vmin\|^axiom Cmin"` in PTIR = 2, plus
`Chapter19_ZeroResidual.lean:644,649`, `Chapter20b_TypeITargets.lean:264,268`).


## §2vvv (2026-12-06) - line-relabelling identity: the Dirichlet factor moved off the integration line

Five new declarations in `Goldbach/PerronTypeIReduction.lean` (now 5038 lines), all measured with
`#print axioms` = `[propext, Classical.choice, Quot.sound]` (no `sorryAx`, no `pnt_effective`, none of
the four retained axioms):

* `perronNum_add (x : ℝ) (s w : ℂ) : perronNum x (s + w) = perronNum x s * perronNum x w`
  - unconditional (no `0 < x`), because `perronNum` is defined through `Real.log` for every real base.
* `perronNum_line_relax (x) (c : ℂ) (t : ℝ) (c₀ : ℂ)` - the same along the vertical segment.
* `perronSum_line_relax` - finite sums: the line-`c` Dirichlet polynomial equals the line-`c₀` one with
  coefficients multiplied by `a i * x i ^ (c - c₀)`.
* `perronIntegralF_line_relax` - after `intervalIntegral.integral_congr`, with an arbitrary factor `g`
  still evaluated on the line `c`. No continuity, no `c ≠ 0`, no positivity: the integral of a
  non-integrable function is definitionally `0` on both sides, so no side condition is needed.
* `perronConvRight_eq_sum_line_two (N : ℕ)` - **no hypothesis at all** (not even `3 ≤ N`): the right
  Perron convolution written as a sum over `k` in which every exponential factor `perronNum (N+k)` is
  evaluated on the *target* line `Re s = 2`, with the coefficient carrying `(N+k)^(perronC N - 2)`.

### What this buys, and what it does not

This is the *algebraic* half of the contour shift that Appendix B / §15 uses: it separates "which line
the Dirichlet polynomial is read on" (pure bookkeeping, now a theorem) from "which line the meromorphic
factor `tildeD31 N` is integrated on" (genuinely Cauchy-theorem content, still open). §2vvv does **not**
evaluate any kernel, does not bound `(N+k)^(perronC N - 2)`, and does not prove `contourShift_o`,
`diagSlice_o`, `v31MajorArc_o`, `rConvV21Zero_o` or the `cminComp_o` components - all remain open.

### Ledger re-measured on this turn (machine-checked, `lake build` = 8801 jobs, `sorry` = 0)

* `perron_representation` (`Goldbach/PerronRepresentation.lean`) is a **theorem**, not an axiom: the
  former `perron_representation_axiom` is gone from the development.
* `Vmin_target_of_named_gaps` (Theorem 21.1 with the `(3,1)` Perron input replaced) depends on
  `[Vmin_11_o_of_NL, Vmin_21_o_of_NL, pnt_effective, propext, Classical.choice, Quot.sound]` -
  **`Vmin_31_perron_axiom` absent**.
* `perron_family_assertions_of_named_gaps` depends only on `[pnt_effective, propext, Classical.choice,
  Quot.sound]`; `strong_goldbach_of_named_gaps_all` on
  `[pnt_effective, siegel_walfisz, vinogradov_korobov_L_bound, propext, Classical.choice, Quot.sound]`.
  The eight named gaps contribute nothing to these sets because they are Prop *definitions* used as
  hypotheses, not axioms - which is what makes them auditable assumptions rather than hidden imports.
* Retained unchanged, as required: `Vmin_31_perron_axiom`, `Cmin_o_of_N`
  (`Chapter19_ZeroResidual.lean:644,649`), `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL`
  (`Chapter20b_TypeITargets.lean:264,268`; re-exported at `PerronTypeIReduction.lean:16,17`).

### Lean notes measured here

* Appending to PTIR must go **before** the file's final `end Goldbach.TypeIReduction`; appending at EOF
  silently puts declarations in the root namespace where `perronConvRight` is not resolvable.
* A failed declaration injects `sorryAx` into the `#print axioms` set of everything downstream, so a
  probe with one error still prints "clean-looking" names plus `sorryAx` - check for `sorryAx`
  explicitly before trusting a ledger line.
* `sub_add / add_comm / sub_add_cancel` chains break once Lean normalises `c - c₀ + (c₀ + z)` into
  `c - (c₀ - (z + c₀))`; `ring` handles it.
* `rw [perronNum_line_relax]` leaves `case c₀ ⊢ ℝ` when the target literal `2` is a coercion
  `↑(2 : ℝ)`; write `(2 : ℂ)` at the use site (and state the lemma over `ℂ` lines) to make the
  pattern rigid.

## §2www (2026-12-06) - the cost of the line shift is computed

Four further declarations in `Goldbach/PerronTypeIReduction.lean` (now 5086 lines), all measured
`#print axioms` = `[propext, Classical.choice, Quot.sound]`:

* `norm_perronNum_eq_rpow (x : ℝ) (hx : 0 < x) (s : ℂ) : ‖perronNum x s‖ = x ^ s.re` - the imaginary
  part of the exponent contributes no size (paper: the oscillation is norm-free).
* `perronC_sub_two (N : ℕ) : perronC N - 2 = Real.log (logN N) / logN N` - the concrete exponent of the
  chosen Perron centre (from the definition of `perronC`, no input).
* `norm_perronNum_line_weight` - the same for the actual weight `(N+k)^{perronC N - 2}` appearing in
  §2vvv's `perronConvRight_eq_sum_line_two`, using `phi_base_pos` for `N + k > 0`.
* `perronNum_line_weight_le (N) (hN : 3 ≤ N) (k) (hk)` - `‖(N+k)^{perronC N - 2}‖ ≤ (2N)^{perronC N - 2}`
  via `Real.rpow_le_rpow` with the exponent non-negative by `perronC_gt_two`.

Boundary, stated plainly: this bounds only the *weight* produced by the relabelling. It does not bound
`tildeD31 N` on the line, does not perform the Cauchy shift, and does not touch `contourShift_o`,
`diagSlice_o`, `v31MajorArc_o`, `rConvV21Zero_o`, `cminComp_o`/`cminSmall_o`. The four retained axioms
(`Vmin_31_perron_axiom`, `Cmin_o_of_N`, `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL`) are still present verbatim
and still unproved; they are simply cited nowhere in §2ppp-§2www.

Probe notes: `omega` cannot see through `k ∈ Finset.Icc a b` (destructure with `Finset.mem_Icc.mp`
first, or reuse `phi_base_pos`); `(2 : ℂ).re` is not reached by `simp only [Complex.sub_re,
Complex.ofReal_re]` - supply `have htwo : ((2 : ℂ)).re = (2 : ℝ) := by simp` and `rw` it.

## §2xxx (2026-12-06) - norm bounds read off the representation

Two declarations added to `Goldbach/PerronTypeIReduction.lean` (now 5132 lines), both measured
`#print axioms` = `[propext, Classical.choice, Quot.sound]`:

* `norm_residuePhi_le (N) (s)` - `‖Φ_N(s)‖ ≤ Σ_k |κ(N,k)/(N+k)| · (N+k)^{Re s}`, from
  `residuePhi_eq_perron_series` (§2rrr) + `norm_sum_le` + `norm_perronNum_eq_rpow` (§2www). The bound
  sees only the line `Re s`, not the height - the exact sense in which the residue factor's size is a
  function of the abscissa.
* `norm_perronConvRight_le_integral (N)` - `‖perronConvRight N‖ ≤ (∫_{-A}^{A} ‖tildeD31 N(c+it) ·
  Φ_N(c+it)‖ dt) / (2π)` with **no hypothesis at all** (N = 0, 1, 2 included). Proved via
  `norm_div`, `‖2πi‖ = 2π`, `norm_smul` with `‖I‖ = 1`, and
  `intervalIntegral.norm_integral_le_abs_integral_norm`; the residual `abs` is dropped using
  `intervalIntegral.integral_nonneg` after establishing `-A ≤ A` from `0 ≤ N · logN N`
  (`logN N = Real.log N`, so the product is non-negative also at N = 0, 1).

Not done (stated so the ledger is not over-read): `IntervalIntegrable` of the two factors on the
segment (for N ≥ 3 it follows from `continuous_tildeD31_line` + continuity of `Φ_N`), any pointwise or
`L¹` bound on `tildeD31 N`, and therefore the actual shifted-line comparison. A `norm_residuePhi_line_le`
variant (the same bound with `(N+k)^c` instead of `(N+k)^{Re s}`) was attempted and **dropped** because
it did not close; nothing from it is in the file.

Probe notes: the Mathlib name here is `intervalIntegral.norm_integral_le_abs_integral_norm`
(`intervalIntegral.norm_integral` does not exist); `norm_real` turns `‖(r : ℂ)‖` into `‖r‖`, so
`Real.norm_eq_abs` + `abs_of_pos Real.pi_pos` are still needed; splicing a probe file into PTIR must cut
**before** the trailing `#print axioms` lines, which otherwise travel into the module and break the build.

## §2yyy (2026-12-06) - integrability preconditions for the shifted-line comparison

Four declarations added to `Goldbach/PerronTypeIReduction.lean` (now 5183 lines), all measured
`#print axioms` = `[propext, Classical.choice, Quot.sound]` (probe output grepped for `sorryAx`: 0 hits):

* `continuous_residuePhi_line (N) (c)` - `Φ_N` is continuous along *every* vertical line, from
  `residuePhi_eq_perron_series` (§2rrr) + `continuous_perronNum`.
* `intervalIntegrable_residuePhi_line (N) (c) (T)` - the same on `[-T, T]`, no restriction at all.
* `intervalIntegrable_residuePhi_mul_tildeD31_line (N) (hN : 3 ≤ N) (T)` - the actual Perron integrand
  `tildeD31 N · Φ_N` is interval-integrable along `Re s = perronC N`, using §2uuu's
  `continuous_tildeD31_line` with `perronC_gt_two`.
* `intervalIntegrable_norm_product_tildeD31_residuePhi (N) (hN : 3 ≤ N) (T)` - the real-valued product
  of norms, which is the right-hand side the L¹ comparison needs.

These are precisely the side conditions that `intervalIntegral` monotonicity lemmas demand before one can
replace `‖tildeD31 N(c+it) · Φ_N(c+it)‖` under the integral sign by any pointwise bound, i.e. before
§2xxx + §2xxx-norm-bound + §2www can be chained into a shifted-line estimate.

Not proved here, still open: the monotonicity chain itself (the Mathlib name for the interval-integral
`f ≤ g → ∫ f ≤ ∫ g` step with explicit `hab`/integrability arguments was not pinned down this turn and was
deliberately not guessed at), any bound on `‖tildeD31 N‖` along the line, and hence `contourShift_o`,
`diagSlice_o`, `v31MajorArc_o`. The four retained axioms are untouched.

## §2zzz (2026-12-06) - L¹ comparison of the Perron integrand

One declaration added to `Goldbach/PerronTypeIReduction.lean`:
`norm_perronConvRight_le_L1 (N) (hN : 3 ≤ N)` giving

```
‖perronConvRight N‖ ≤ ( ∫_{-N·logN N}^{N·logN N} ‖tildeD31 N (perronC N + it)‖ · ‖Φ_N (perronC N + it)‖ dt ) / (2π)
```

Measured `#print axioms` = `[propext, Classical.choice, Quot.sound]`. It is §2xxx plus
`intervalIntegral.integral_mono`, whose signature in this Mathlib is
`integral_mono (hab : a ≤ b) (hf) (hg) (h : f ≤ g)` - the two `IntervalIntegrable` arguments are
*explicit*, and are discharged by §2yyy / `Continuous.intervalIntegrable`.

State of the chain after this section: the Perron representation (§2ppp-§2uuu), the line relabelling
identity (§2vvv), the weight size (§2www), the norm bounds (§2xxx) and the integrability preconditions
(§2yyy) are all theorems. What is still missing for the paper's estimate is one analytic input -
an L¹ (or pointwise) bound on `‖tildeD31 N (perronC N + it)‖` along `Re s = perronC N`, and the Cauchy
comparison between that line and `Re s = 2`. Those are exactly the named gaps; the four retained axioms
(`Vmin_31_perron_axiom`, `Cmin_o_of_N`, `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL`) remain unproved and untouched.

Correction to the previous entry: the §2yyy probe run was first reported from an *empty* output file
(`grep -c error` on nothing is 0), which is not evidence. The run was repeated and the absence of errors
was confirmed directly, plus the `#print axioms` line for the new theorem. Nothing was spliced on the
strength of the earlier empty output.

## §2aab (2026-12-06) - summed L¹ bound with the coefficient sum pulled out of the integral

Three declarations added to `Goldbach/PerronTypeIReduction.lean` (now 5282 lines): `re_of_line_eq`,
`residuePhi_norm_line`, `norm_perronConvRight_le_sum_L1`. All measured
`#print axioms` = `[propext, Classical.choice, Quot.sound]` (probe re-run: zero `error` lines, zero
`sorryAx`). `norm_perronConvRight_le_sum_L1 (N) (hN : 3 ≤ N)` states

`‖perronConvRight N‖ ≤ (∫_{-N·logN N}^{N·logN N} ‖tildeD31 N (perronC N + it)‖ · Σ_k |κ(N,k)/(N+k)|·(N+k)^{perronC N} dt) / 2π`

with the `t`-independent coefficient sum. So the estimate is now reduced to one analytic scalar:
the L¹ size of `‖tildeD31 N (perronC N + it)‖` along the Perron line. Not proved: that L¹ bound, the
Cauchy comparison to `Re s = 2`, `contourShift_o`, `diagSlice_o`, `v31MajorArc_o`, `rConvV21Zero_o`,
`cminComp_o`/`cminSmall_o`. The four axioms `Vmin_31_perron_axiom`, `Cmin_o_of_N`, `Vmin_11_o_of_NL`,
`Vmin_21_o_of_NL` remain in the tree verbatim and are cited nowhere in §2ppp-§2aab.

Lean notes: `intervalIntegral.integral_mono` in this Mathlib takes `(hab) (hf) (hg) (h : f ≤ g)` with the
integrabilities explicit (not instances); dot-chaining `(h.continuous).norm.mul X` mis-parses in term mode
- write `Continuous.mul (Continuous.norm h) X`; `(↑c + ↑t * I).re = c` needs `simp [Complex.add_re,
Complex.mul_re]` (a `simp only` list leaves `c + (0 - 0 * 1) = c` because of the rewrite order).

## §2aac — 真实被积函数的围道移动（`PerronTypeIReduction.lean`，本地提交）

新增（全部 `#print axioms = [propext, Classical.choice, Quot.sound]`，无 `sorry`）：

- `tildeD31_pole_free (z) (hz : (2 : ℝ) < z.re)`：竖线以右没有 `tildeD31 N` 的任何极点
  （`z ≠ 2, z ≠ 1`，且对 `ρ ∈ zetaZeros` 有 `z ≠ ρ`、`z ≠ 1 + ρ`），证明只用
  `zetaZeros_strip` 取实部。
- `differentiableAt_tildePhi (N) (z) (hz : 2 < z.re) :
   DifferentiableAt ℂ (fun s => tildeD31 N s * residuePhi N s) z`
  = `differentiableAt_tildeD31_off_poles` × 库中已有的 `differentiable_residuePhi`
  （`PerronD31.lean:790`，Φ 是有限 Perron 分子之和 ⇒ 整函数）。
- `differentiableOn_tildePhi_rightOfTwo (N) (a b T) (ha : 2 < a) (hab : a ≤ b) :
   DifferentiableOn ℂ (fun s => tildeD31 N s * residuePhi N s) (Set.uIcc a b ×ℂ Set.uIcc (-T) T)`
  ——关键：矩形 `{z | z.re ∈ [[a,b]] ∧ z.im ∈ [[-T,T]]}` 的实部落在 `Icc a b ⊆ (2, ∞)` 内。
- `rectBoundary_tildePhi_eq_zero (N) (ha : 2 < a) (hab : a ≤ b) (T) :
   rectBoundary (fun s => tildeD31 N s * residuePhi N s) a b T = 0`
  由 `rectBoundary_eq_zero_off_countable` + 极点集取 `∅`（可数）得到。
- `vertSegAsym_tildePhi_shift (N) (ha : 2 < a) (hab : a ≤ b) (T)`：
  `vertSegAsym (tildeD31·Φ) b (-T) T - vertSegAsym (tildeD31·Φ) a (-T) T
   = ∫ x in a..b, (tildeD31·Φ)(x + T·I) - ∫ x in a..b, (tildeD31·Φ)(x + (-T)·I)`
  由上条 `unfold rectBoundary; unfold vertSegAsym; linear_combination` 得出。

诚实边界：这是**截断**被积函数 `s ↦ tildeD31 N s · Φ_N(s)` 的围道移动（论文 Appendix B 的
`contourShift` 机制），因此**不含**极点留数项——把 `Re = 2` 线的积分与 `Re = perronC N` 线的
积分之间的差写成临界线上留数和，仍是命名缺口 `contourShift_o` / `diagSlice_o` 等；本小节只保证
“线段差的精确代数恒等式”这一步无假设。水平线段本身的界仍需 `‖tildeD31‖` 的 L¹ 输入。

实测（`/tmp/ax2aac.lean`）：
`Vmin_target_of_named_gaps` → `[Vmin_11_o_of_NL, Vmin_21_o_of_NL, pnt_effective, propext, Classical.choice, Quot.sound]`
`perron_family_assertions_of_named_gaps` → `[pnt_effective, propext, Classical.choice, Quot.sound]`
四条保留公理（`Vmin_31_perron_axiom`、`Cmin_o_of_N`、`Vmin_11_o_of_NL`、`Vmin_21_o_of_NL`）原样在库中。
`lake build` → `Build completed successfully (8801 jobs)`；PTIR `sorry` 计数 0；PTIR 行数 5282 → 5343。

Lean 坑（本轮实测）：
- `[[a, b]]` 是 `Set.uIcc` 的 **scoped notation**（`Mathlib/Order/Interval/Set/UnorderedInterval.lean:62`，
  scope `Interval`）；文件若不 `open scoped Interval` 就被读成嵌套 List 字面量，报
  `Membership ℝ (List (List ℝ))` 与 `sorry` 传播。模块内改用显式 `Set.uIcc`，不改已有 `open scoped` 行。
- `DifferentiableOn.mul` / `DifferentiableOn.continuousOn` 在带 `?_` 洞时 `NormedAlgebra ?m ℂ`、
  `ContinuousSMul ?m ℂ` 实例卡住 ⇒ 改成先给**逐点** `DifferentiableAt` 引理再 `.differentiableWithinAt`。
- `DifferentiableAt.mul` 的结论是 Pi 乘法形式 `f * g`，与 `fun s => f s * g s` 需靠**期望类型**统一；
  写成独立 `theorem` 的 type ascription 最稳。
- `Set.mem_prod`/`×ℂ` membership：`by simpa using hz.1` 可用，但 `hx` 需先
  `have hx1 : x ∈ Ioo … ×ℂ Ioo … := by simpa using hx` 再取 `.1`；直接在 `by` 里嵌套匿名 `by` 报
  “invalid 'by' tactic, expected type has not been provided”。
- `min`/`max` 化简：`rw [min_eq_left hab, max_eq_right hab] at h1` 后用 `lt_trans ha h1.1`，
  `lt_of_lt_of_le ha h1.1` 会因 `a < x.re` vs `a ≤ x.re` 失配。

## 下一步草案（§2aad，**未进仓库**，草稿在 `/tmp/chk_aad_draft.lean`）

想把 §2aac 的 `vertSegAsym_tildePhi_shift` 打包成 `perronConvRight` 的“换线恒等式”
`perronConvRight N * (2πi) - vertSegAsym (tildeD31·Φ) c (-A) A = ∫_{c}^{perronC N} (上水平) - ∫_{c}^{perronC N} (下水平)`
（`A = N·logN N`，`2 < c ≤ perronC N`），并由此得
`‖perronConvRight N‖ * 2π ≤ ‖竖线 c‖ + ‖上水平积分‖ + ‖下水平积分‖`。

本轮**未通过**，卡在两处纯语法层面（数学上没有障碍，声明本身也无 `sorry`）：
1. `field_simp` 会把积分号内的 `x + ↑A * I` 归一化成 `x + I * ↑↑N * ↑(logN N)`，
   与 `vertSegAsym_tildePhi_shift` 产生的 `x + ↑(↑N * logN N) * I` **可defeq但不同形**，
   于是 `exact`/`ring` 都失败（`ring` 把 `∫` 当原子）。下一步应改用
   `refine (h.trans ?_)` + `congr 1` + `intervalIntegral.integral_congr (fun x => congrArg _ (by ring))`。
2. 本 Mathlib 版本里 `div_mul_cancel _ hden` 的参数形状与 `V / den * den` 不匹配
   （`rw` 报 “did not find an occurrence of `?a / ?b * ?b`”），需先 `#check @div_mul_cancel`
   确认可显式参数个数，或改走 `conv_lhs => enter [1,1]`。

仓库当前状态＝§2aac 提交 `3e46c1f`：`lake build` 通过、PTIR `sorry` 计数 0、
`Check.lean`（未跟踪）恢复为已验证的 §2aac 探针。

### §2aad 复测（本轮，仍未进仓库）

- `perronDen_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0` **已跑通**，
  `#print axioms = [propext, Classical.choice, Quot.sound]`。证明：
  `mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero`。
- `perronConvRight_line_shift_diff`（`perronConvRight N * (2πi) − vertSegAsym(·,c) = 上水平积分 − 下水平积分`）
  仍未闭合。已排除的原因：
  1. `inv_mul_cancel` 在本 Mathlib 的**第一个显式参数是类型**（不是 `≠ 0` 证明），
     故 `rw [...]` 链报 “sort Prop vs Type” 失配；改用 `field_simp [perronDen_ne_zero]`
     证明 `∀ V, V / den * den = V` 这一独立 `have` 是**可行**的（`V/den*den` 能被正确抵消，
     不会顺带归一化积分内部）。
  2. 剩下的**唯一**障碍是实→复提升的形状：`vertSegAsym_tildePhi_shift` 在
     `T := (N : ℝ) * logN N` 处产生 `↑(↑N * logN N) * I`，而语句里写
     `((N : ℝ) * logN N) * I` 或 `(((N : ℝ) * logN N) : ℂ) * I` 分别得到
     `↑↑N * ↑(logN N) * I` / `-(↑(↑N * logN N)) * I`。二者 defeq 但 `exact`/`ring`
     （把 `∫` 视为原子）都拒收。
  下一步（明确的修法，未做）：不再逐字符对齐，而用
  `refine (vertSegAsym_tildePhi_shift N hc hcb ((N : ℝ) * logN N)).trans ?_` +
  `congr 1` + `intervalIntegral.integral_congr (fun x => congrArg (fun w => tildeD31 N w * residuePhi N w) (by simp [Complex.ofReal_mul]; ring))`，
  即把“被积函数自变量的 coercion 形状差”显式用 `simp [Complex.ofReal_mul, Complex.ofReal_neg]`+`ring` 吸收。

### §2aad 落地（提交于本轮）

- `perronDen_ne_zero`、`perronConvRight_line_shift_diff` 进入 `PerronTypeIReduction.lean`，
  `#print axioms` 仅 `[propext, Classical.choice, Quot.sound]`；`lake build` 通过、PTIR `sorry` 计数 0。
- 内容：`2 < c ≤ perronC N` 时
  `perronConvRight N * (2πi) − vertSegAsym (tildeD31·Φ) c (−A) A = ∫_c^{perronC N} (上水平) − ∫_c^{perronC N} (下水平)`，
  `A = N·logN N`。即论文 Appendix B 的“把 Perron 线从 `perronC N` 往下移到任意 `c > 2`”这一步，
  对截断被积函数无条件成立（无极点 ⇒ 无留数项）。
- 关键 Lean 事实（实测）：
  `intervalIntegral.integral_congr` 形如 `(h : ∀ x ∈ Icc a b, f x = g x)`，必须写 `fun x _ => ?_`；
  实→复 coercion 形状差 `↑(↑N * logN N)` vs `↑↑N * ↑(logN N)` 用
  `simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_natCast, map_neg, map_mul]` 吸收；
  `inv_mul_cancel` 在本版本首参为类型，`V/den*den = V` 用 `field_simp [hden]` 证最稳。

### §2aae 落地

- `norm_perronConvRight_le_line_shift`（`‖perronConvRight N‖·2π ≤ ‖竖线 c‖ + ‖上水平‖ + ‖下水平‖`）进入 PTIR，
  `#print axioms` 仅 `[propext, Classical.choice, Quot.sound]`；`lake build` 通过、`sorry` 计数 0。
- 实测坑：`‖a + (X - Y)‖` 这类嵌套会让 `‖ · ‖` 解析成 `‖·‖ₑ`（ENNReal）⇒ 先 `rw [sub_eq_iff_eq_add, ← add_sub] at h`
  把假设改成平坦的 `a + X - Y` 形式再写 calc；calc 各步用 `congrArg Norm.norm`、`norm_sub_le`、`add_le_add_right (norm_add_le _ _) _`。

### §2aaf 落地（本轮）

- `norm_perronHSeg_le (N) {a b} (ha : 2 < a) (hab : a ≤ b) (T)`：
  `‖∫ x in a..b, tildeD31 N (x + T·I) · Φ_N (x + T·I)‖ ≤ ∫ x in a..b, ‖tildeD31 N (x + T·I)‖ · ‖Φ_N (x + T·I)‖`
  进入 PTIR，`#print axioms = [propext, Classical.choice, Quot.sound]`；`lake build` 通过、`sorry` 计数 0。
  ⇒ §2aae 右端的两条水平项现在是沿水平线段的 `L¹` 范数；剩余解析输入只有 `‖tildeD31 N‖` 在该线段上的衰减界。
- 构造：`{z | 2 < z.re}` 上 `tildeD31 N` 全纯（`differentiableAt_tildeD31_off_poles` + `tildeD31_pole_free`）
  ⇒ `ContinuousOn`；`Φ_N` 用 PerronD31:790 `differentiable_residuePhi`（整函数）复合路径 `x ↦ x + T·I`；
  `Set.MapsTo` 由 `re_of_line_eq` + `lt_of_lt_of_le ha (mem_Icc.mp hx).1`；
  最后 `norm_integral_le_abs_integral_norm` + `abs_of_nonneg (integral_nonneg …)` + `integral_mono`。
- 坑（实测）：`ContinuousOn.comp` 的参数顺序是 `(hg) (hf) (MapsTo)`；
  `ContinuousOn.intervalIntegrable` 的显式参数是 `ContinuousOn f ([[a,b]] = Set.uIcc a b)`（不是 `Icc`），
  故先 `rw [Set.uIcc_of_le hab]` 再取 `.intervalIntegrable`；`continuous_id'` 与 `ofReal` 失配 ⇒ 用 `by continuity`。

## 通宵目标交接（2026-12-06 收尾，HEAD = `f5eec09`）

本轮 landed（全部 `lake build` 通过、PTIR `sorry` 命中 0、依赖集仅 Mathlib 公理）：
- §2aac `vertSegAsym_tildePhi_shift` / `rectBoundary_tildePhi_eq_zero`：`tildeD31·Φ` 的矩形围道为零 ⇒ 竖线段差 = 水平线段差。
- §2aad `perronConvRight_line_shift_diff`：把上式写成 `perronConvRight` 形式（乘 `2πi` 后的换线恒等式）。
- §2aae `norm_perronConvRight_le_line_shift`：`‖perronConvRight N‖·2π ≤ ‖上水平‖ + ‖下水平‖ + ‖竖线 c‖`。
- §2aaf `norm_perronHSeg_le`：水平线段 ≤ 其 `L¹` 范数（§2zzz 的水平伴版本）。
保留公理原样：`Vmin_31_perron_axiom`(Ch19:644)、`Cmin_o_of_N`(Ch19:649)、`Vmin_11_o_of_NL`/`Vmin_21_o_of_NL`
(Ch20b:264,268 与 PTIR:16,17)、`pnt_effective`、`siegel_walfisz`、`vinogradov_korobov_L_bound`。

### §2aag 具体下一步（可直接开工，含现成引擎）

目标：让矩形**跨越临界带**，从而把 `Re = perronC N` 与 `Re = 2−δ`（或 `Re = 1`）两条线之差写成
`2πi · (极点留数和) + 水平误差`，即论文 Appendix B 中 `R1`/`V_𝔪^{(3,1)}` 的结构（命名缺口 `contourShift_o`）。

可复用的库内引擎：`rectBoundary_div_sub_eq_two_pi_I_mul`
（用法见 `PerronD31.lean:806` 与 `residuePhi_perron_residue`，签名
`(f) (w : ℂ) (ha : a < w.re) (hb : w.re < b) (hT1 : -T < w.im) (hT2 : w.im < T) (hd : Differentiable ℂ f)`
⇒ `rectBoundary (fun s => f s / (s - w)) a b T = 2πi · f w`），
它只处理"**全纯** f 除以单个 `(s - w)`"的情形。

因此需要做的（按顺序）：
1. 用 `tildeD31_layer_decomp`（PTIR 内已有）把 `tildeD31 N` 拆成
   `explicitPart + zeroLayer + rhoLayer`，其中含极点的部分逐项形如 `c_ρ /(s - ρ)`、`c/(s - 2)` 等；
   对每一项套上面的引擎（把 `c_ρ · Φ_N` 当作全纯 `f`，用 `differentiable_residuePhi_const_mul`
   或 `Differentiable.const_mul`）。
2. 全纯部分（`differentiableAt_tildeD31_off_poles` 覆盖的层）直接用 §2aac 的
   `rectBoundary_tildePhi_eq_zero` 风格的零围道论证。
3. 用 `rectBoundary` 的四段展开（PTIR/PerronD31 的 `rectBoundaryAsym_eq_segments`）把
   "线段差 = 水平段 + `2πi·Σ留数`" 合并成一条定理。
4. 水平段用 §2aaf `norm_perronHSeg_le` ＋ §2aab 的系数求和技巧给出显式界。
Lean 侧已知坑（本轮实测，务必沿用）：`[[a,b]]` 需 `open scoped Interval`（模块内改用 `Set.uIcc`）；
`ContinuousOn.comp` 参数顺序 `(hg) (hf) (MapsTo)`；`ContinuousOn.intervalIntegrable` 需 `Set.uIcc`
（先 `rw [Set.uIcc_of_le hab]`）；`integral_mono` 的可积性是**显式**参数；路径连续性用 `by continuity`；
`exact`/`ring` 对积分内部 `↑(A*B)` 与 `↑A*↑B` 的形状差需用
`intervalIntegral.integral_congr (fun x _ => congrArg _ (by simp [Complex.ofReal_mul]))` 吸收。

### §2aag — 含留数的围道移动在 `perronConvRight` 层完成合成（commit 本轮）

目标：把论文 Appendix B / Theorem 19.5 的"**跨越临界带的换线**"与我此前的 §2aac–§2aaf
（**不跨极点的换线**）在 PTIR 层合成，得到 Perron 竖线项与留数和之间的**精确恒等式**。

勘查结论（避免重造轮子）：`PerronD31.lean` 里多极点留数求和引擎**已存在**且已被证明——
`rectBoundaryAsym_zeroLayer_phi_eq_two_pi_I_mul_R1`(:6207)、
`rectBoundaryAsym_rhoLayer_phi`(:6237)、`rectBoundaryAsym_explicitPart_phi`(:6265)、
`rectBoundaryAsym_eq_segments`(:6427)、`tildeD31_phi_vertSegAsym_shift`(:6440)、
以及极限形式 `tildeD31_phi_vertSegAsym_perronC_sub_R1_o_of_NL`(:7056)。
新工作 = 把它接到 PTIR 的 Perron 项上，并**显式分离** `R1` 与其余留数。

新增（`Goldbach/PerronTypeIReduction.lean`，§2aag，123 行，`lake build` 8801 jobs 通过）：

* `perronResidueTail (N)`：除 `R1 N` 之外的全部留数内容——`s=2` 单/双极点、
  `s=1` 单/双极点、以及 `ρ`-层有限和。
* `vertSegAsym_tildePhi_eq_residues`：矩形 `(a,b)×(-T,T)` 跨越 `2,1,ρ,1+ρ` 时
  `vertSegAsym(model) b − vertSegAsym(model) a = 水平段差 + (2πi)·(R1 N + perronResidueTail N)`。
* `perronConvRight_mul_sub_residues_eq_segments`：**精确恒等式**
  `(perronConvRight N − R1 N − perronResidueTail N)·(2πi)
   = vertSegAsym(model) a (-T) T + horizSeg(T) a (perronC N) − horizSeg(−T) a (perronC N)`，
  其中 `T = N·logN N`。这就是任务 #23 要的 `V31 = R1 + (截断项)` 的**结构**部分（无极限、无公理）。
* `norm_perronConvRight_sub_residues_le`：取范数得
  `‖perronConvRight N − R1 N − tail N‖·2π ≤ ‖左竖线段‖ + ‖上水平段‖ + ‖下水平段‖`。
  右端三项各自都是**具名可估对象**，其中水平段可由 §2aaf `norm_perronHSeg_le`
  及 `PerronD31.lean:3924/5739` 的 `horizSeg_tildeD31_phi_norm_le*` 继续放大。
* `Vmin_31_perron_of_trunc_model_major`：把 `Vmin_31_perron_axiom` 的陈述一次性归约为
  **两条具名解析 Prop** `perronTruncDiag_o`、`d31ModelDiff_o` 加**大弧估计**，
  链路 `endpointSum_o → perronTruncDiag_o → perronConvBridge_o → 公理陈述` 全部为定理。

依赖实测（`#print axioms`，spliced 模块内）：
`norm_perronConvRight_sub_residues_le → [propext, Classical.choice, Quot.sound]`；
`Vmin_31_perron_of_trunc_model_major → [pnt_effective, propext, Classical.choice, Quot.sound]`
（`pnt_effective` 经 §2kk 的 `perronVertRight_o` 传入，属保留文献公理）。
**无 `sorryAx`，无新公理，且不依赖 `Vmin_31_perron_axiom` 本身**（已实测无循环）。

保留公理状态未变：`Vmin_31_perron_axiom`、`Cmin_o_of_N`（Chapter19_ZeroResidual.lean:644,649）、
`Vmin_11_o_of_NL`、`Vmin_21_o_of_NL`（PerronTypeIReduction.lean:16,17），全库 `^axiom ` 计数 15。
下游依赖集与本轮之前一致：
`Vmin_target_of_named_gaps → [Vmin_11_o_of_NL, Vmin_21_o_of_NL, pnt_effective, propext, Classical.choice, Quot.sound]`，
`strong_goldbach_of_named_gaps_all → [pnt_effective, propext, siegel_walfisz, Classical.choice, Quot.sound, VK.vinogradov_korobov_L_bound]`。

仍未消除的实质差距（诚实记录）：
1. `endpointSum_o`（`‖D31Coeff‖` 加权的端点误差和 = `o(N/L)`）尚未证明；用现成的
   `perronEndpointError_uniform{,_rpow}`（PerronD31:489/7168）做三角形估计会把
   `∑‖coeff‖/(m+n)² = o(1/N²)` 这种**不成立**的量当作前提——即该路线必须使用
   **带抵消的** 端点权 `perronEndpointWeight_centered_sub`，而非逐项放缩。这是一个真实的
   技术障碍，不能靠包装绕过。
2. `d31ModelDiff_o`（`Re=3` 上"真级数 ↔ `tildeD31·Φ` 模型"）需要零点区域/VK 型输入。
   注意 §2aag 的范数形式给出：把 `a` 取为 `perronC N` 之外更靠左的横线时，代价项显式可控，
   但**放大到 `abscissa 3` 会使 `Φ` 增长因子 `(2N)^(b−1)` 从 `2N·logN²` 退化到 `4N²`**，
   这正是论文选 `perronC N → 2⁺` 的原因（记录以免后续重复尝试）。

Lean 侧新坑（本轮实测）：`norm_add_le _ _` / `norm_sub_le _ _` 在全是长项的目标里会让
`SeminormedAddGroup ?m` 实例卡住 → 必须写成显式 `norm_add_le (X) (Y)`；
`unfold perronConvRight` 后要先 `rw [sub_mul, hmul]`（`hmul : ∀ V, V/D*D = V` 来自 §2aad）再 `ring`。

### §2aai — 留数账目闭合，围道截断片段无条件为 `o(N/L)`

新增（`Goldbach/PerronTypeIReduction.lean`，75 行，`lake build` 8801 jobs 通过，PTIR `sorry` = 0）：

* `perronResidueTail_o`：§2aag 定义的**全部**非 `R1` 留数尾（`s=2` 单/双极点、`s=1` 单/双极点、`ρ`-层）
  为 `o(N/logN)`——即 `tildeD31_nonR1_residue_o_of_NL`（PerronD31:2974）在 `perronResidueTail` 层的重写。
* `perronConvRight_sub_residues_o`：**无条件**地
  `‖perronConvRight N − (R1 N + perronResidueTail N)‖/(N/logN) → 0`，
  即 Perron 竖线项与**完整**留数和相差 `o(N/L)`。
* `tildePhiTruncSegments_o`：由 §2aag 的精确恒等式把上述小性**搬运**到围道上，得到
  `‖左竖线段(Re=0) + 上水平段 − 下水平段‖/(N/logN) → 0` —— 这是论文 Appendix B 关于
  "围道截断误差可忽略"的陈述，在**围道侧**作为定理被证明（假设集仅 `pnt_effective` + 核心公理）。

结论（重要，避免后续重复劳动）：`Vmin_31_perron_axiom` 的 Perron/围道成分已被完全消解——
`perronConvRight_o`（模型竖线本身 `o(N/L)`）与 `tildePhiTruncSegments_o`（截断片段 `o(N/L)`）都是无条件定理，
且 §2hhh 的 `Vmin_31_perron_stmt_of_convDiag_and_major` 已把公理结论归约为
**纯算术缺口** `convDiag_o` + 大弧缺口 `v31MajorArc_o`。因此该公理剩余内容不再需要任何复分析构造，
需要的是 Vaughan 系数级别的估计。

实测：三条新定理依赖集均为 `[pnt_effective, propext, Classical.choice, Quot.sound]`
（`pnt_effective` 经 `R1_target`/`perronVertRight_o` 传入，属保留文献公理）；
全库**真实** `axiom` 声明共 7 条，全部原样保留：
`Vmin_31_perron_axiom`、`Cmin_o_of_N`（Chapter19_ZeroResidual:644,649）、
`Vmin_11_o_of_NL`、`Vmin_21_o_of_NL`（Chapter20b_TypeITargets 与 PerronTypeIReduction:16,17 各一份）、
`pnt_effective`、`siegel_walfisz`（Literature）、`vinogradov_korobov_L_bound`（Chapter9a_VKUniform）。

Lean 坑（本轮实测）：`Tendsto.add` 产生 `𝓝 (0+0)`、`const_mul` 产生 `𝓝 (c*0)`，与 `nhds 0` 需用
`by simpa using` 桥接；`unfold perronConvRight` 之后旧假设里的 `perronConvRight N` 会失去匹配，
应改用 `rw [sub_add_eq_sub_sub]` 在目标内部展开；`norm_sub_le _ _` 的 `SeminormedAddGroup ?m` 实例卡住
时必须写显式项；`Tendsto.congr'` 参数方向是 `h_new =ᶠ h_old`，必要时 `.symm`。


---

## §2aaj 阶段（commit `e6d0f2f`）：无极点换线的**双向三明治** + 具名 `L¹` 缺口 `perronHSegL1_o`

### 本阶段做了什么
围道侧此前只有"单向"界（§2aae：`perronConvRight` 被测试竖线 + 水平线段控制）。Appendix B 在把模型
`D̃₃₁` 与显式公式侧在同一 abscissa 对齐时需要**反方向**：任一固定 `c ∈ (2, perronC N]` 上的模型竖线被
`perronConvRight` 控制。因为 `Φ` 的极点全在 `Re s ≤ 2`（`s=1,2` 与 `1+ρ` 层），条带
`{2 < Re s ≤ perronC N}` 内**无极点**，§2aac 的 Cauchy 恒等式给出**不含留数项**的换线式，于是：

- `norm_vertSegAsym_model_line_le`：`‖模型竖线(c)‖ ≤ ‖perronConvRight N‖·2π + ‖上水平段 − 下水平段‖`
- `norm_perronHSeg_pair_sub_le_L1`：水平段差 ≤ 二者 `L¹` 质量之和（用 §2aaf 的 `norm_perronHSeg_le`）
- `norm_vertSegAsym_model_line_le_L1`：`L¹` 形式的三明治
- `perronHSegL1_o (c)`（**新具名 Prop**）：高度 `±N·logN` 的两条水平线段 `L¹` 质量为 `o(N/logN)`
- `vertSegAsym_model_line_o_of_perronHSegL1_o`：结合**已证**的 `perronConvRight_o`，`perronHSegL1_o c`
  即推出**整族无极点模型竖线**都是 `o(N/logN)`

### 依赖实测（`#print axioms`）
- `norm_vertSegAsym_model_line_le`、`norm_perronHSeg_pair_sub_le_L1`：`[propext, Classical.choice, Quot.sound]`（纯不等式，无论文献公理）
- `vertSegAsym_model_line_o_of_perronHSegL1_o`：`[pnt_effective, propext, Classical.choice, Quot.sound]`
  （只因引用了既有的 `perronConvRight_o`，其本身经 §2aai 依赖 `pnt_effective`）
- 本节未新增公理，未删除任何公理；`Vmin_31_perron_axiom`、`Cmin_o_of_N`、`Vmin_11_o_of_NL`、
  `Vmin_21_o_of_NL`、`vinogradov_korobov_L_bound`、`pnt_effective`、`siegel_walfisz` **全部原样保留**。
  `lake build` = `Build completed successfully (8801 jobs)`，`PerronTypeIReduction.lean` 的 `sorry` 计数为 0。

### 结论：围道/留数机制现在只剩**一个**可书写量
§2aac–§2aaj 之后，Appendix B 的复分析部分不再有需要"新构造"的引理：
1. 含留数的换线恒等式（§2aag）→ 2. 截断片段无条件 `o(N/logN)`（§2aai）→ 3. 无极点条带内双向三明治
（§2aaj）→ 4. 于是模型线族的小性 ⟺ 具名缺口 `perronHSegL1_o`（水平段 `L¹` 质量）。
其余缺口全部落在**算术侧**，不是复分析能消掉的（见下）。

### `convDiag_o` 可行性勘查（本轮实测的定义证据）
- `PerronD31.lean:26`：`D31Idx N = (Finset.Icc 1 N).product (Finset.Icc 1 N)`（**全方框**，无范围限制）
- `PerronD31.lean:29`：`D31Coeff N (m,n) = (vaughanLambda3 N m : ℂ) * rhoWeight N n`
- `Chapter14_Vaughan.lean:153`：`vaughanLambda3 N n = ∑_{d ∣ n, d > U} μ(d) · ∑_{e ∣ n/d, e > V} Λ(e)`
  —— Vaughan 分解中的**大因子双线性剩余项**，带 `μ` 符号振荡
- `Definitions.lean:142`：`weight N p = log(N/p)/log N = 1 − log p/log N`（Harman 型光滑权重，
  `weight N N = 0`，`p ≪ N^{o(1)}` 时接近 1）；`Chapter16_LaplaceMellin.lean:43`：
  `rhoWeight N n = if n.Prime then weight N n else 0`

⇒ `convDiag N N = ∑_{m+n=N} Λ₃(m)·ρ(n)` 是**素数加权的 Goldbach 型对角卷积**。它**不可能**靠逐项放缩得到
`o(N/logN)`：`ρ(n)` 对小素数接近 1，`Λ₃` 的 ℓ¹ 质量在方框上是 `≫ 1` 量级，真正的小性必须来自 `μ` 的
振荡（Type-I/II 和的抵消）或大弧/小弧分离——这正是论文中 `V^{(3,1)}` 的算术内核。另外实测（更正）：`weight` 层面**已有**一致界
`Definitions.lean:173 weight_le_one`、`Definitions.lean:183 weight_nonneg`；缺的只是 **`rhoWeight` 层面**的
包装引理（grep 为空）。该引理已在下一节 §2ak 补上：`norm_rhoWeight_le : ‖rhoWeight N n‖ ≤ 1`
（`1 ≤ n ≤ N`；`N ≤ 1` 时 `n = 1` 不是素数故值为 `0`）。
故本节**不**伪造 `convDiag_o`，只把它如实标注为算术缺口（其证明等量齐观于 Goldbach 型抵消估计）。

### 本轮 Lean 坑（供后续复用）
1. **`↑(a*b)` vs `↑a * ↑b` 形状失配**：`norm_perronHSeg_le` 以 `(T : ℂ) * I`（`T : ℝ` 实例化为
   `(N:ℝ)*logN N`）产生 `↑(↑N * logN N) * I`，而 `perronConvRight_line_shift_diff` 源码写成
   `((N : ℝ) * logN N) * I` 展开为 `↑↑N * ↑(logN N) * I`；`linarith` 视二者为不同原子 ⇒ 先
   `simp only [Complex.ofReal_mul, Complex.ofReal_neg] at ht hb` 归一化再 `linarith`。
2. **`intervalIntegral` 的贪心右结合**：`‖(∫ x in a..b, f) - ∫ x in a..b, g‖` 若不把第一个积分**加括号**，
   `- ∫ g` 会被吞进第一个 integrand；同理 `∫ x in a..b, ‖f‖ * ‖g‖ / d` 会把 `/ d` 吞进 integrand，
   必须写成 `(∫ x in a..b, ...) / d`。
3. `squeeze_zero_norm'` 的显式具名参数是 `(a := ...)`（上界函数），**不是** `(g := ...)`；且当第二个证明项
   还是 `?_` 时上界函数无法被反推，必须显式给出 `(a := ...)`。
4. `Tendsto.add` 给出 `𝓝 (0 + 0)`、`const_mul` 给出 `𝓝 (c * 0)` ⇒ 一律 `by simpa using ...` 桥回 `nhds 0`。


---

## §2ak 阶段（commit `24b4c0a`）：算术对角缺口的**显式形式** + `rhoWeight` 首个一致界

### 新增内容
- `norm_rhoWeight_le (N n) (hn : 1 ≤ n) (hnN : n ≤ N) : ‖rhoWeight N n‖ ≤ 1`
  —— 仓库中第一条 `rhoWeight` 层面的范数界；由 `weight_le_one`/`weight_nonneg` 与
  `N ≤ 1 ⇒ n = 1 ⇒ ¬Nat.Prime 1 ⇒ rhoWeight = 0` 的分_case 得到。
- `norm_convDiag_le (N M) : ‖convDiag N M‖ ≤ ∑_{(m,n) ∈ D31Idx N, m+n=M} ‖Λ₃(m)‖`
  —— 用 `norm_sum_le` + 逐点 `‖Λ₃·ρ‖ ≤ ‖Λ₃‖·‖ρ‖ ≤ ‖Λ₃‖`。
- `convDiagL1Diag_o`（**新具名 Prop**）：`Λ₃` 沿对角线 `m+n=N` 的**无符号 ℓ¹ 质量**为 `o(N/logN)`。
- `convDiag_o_of_convDiagL1Diag_o`：`convDiagL1Diag_o → convDiag_o`（`squeeze_zero_norm'` + 上一条界）。

### 依赖实测
三条新定理全部为 `[propext, Classical.choice, Quot.sound]`——**不含任何文献公理**，纯有限和估计。
`lake build` = `Build completed successfully (8801 jobs)`；`PerronTypeIReduction.lean` `sorry` = 0；
7 条真实公理声明（`Vmin_31_perron_axiom`、`Cmin_o_of_N`、`Vmin_11_o_of_NL`、`Vmin_21_o_of_NL`、
`vinogradov_korobov_L_bound`、`pnt_effective`、`siegel_walfisz`）逐字保留，未新增公理，未 push。

### 这一节把"还剩什么"说清楚了
`Vmin_31_perron_axiom` 的完整归约链现在全部是定理，其假设端只剩四个**可书写**的量：

| 具名缺口 | 性质 | 为何复分析消不掉 |
|---|---|---|
| `perronHSegL1_o` (§2aaj) | 解析：水平线段 `L¹` 质量 | 需 Φ 在 `±N logN` 高度的衰减，可用围道技术继续攻（唯一仍有复分析内容的缺口） |
| `convDiagL1Diag_o` (§2ak) | 算术：`∑_{m+n=N} ‖Λ₃(m)‖ = o(N/logN)` | `Λ₃` 含 `μ`，无符号放缩即失败；需 Möbius 抵消 |
| `endpointSum_o` (§2ff) | 算术：Perron 端点项 | 需 `perronEndpointWeight_centered_sub` 的抵消（见 §2aag 死路记录） |
| `d31ModelDiff_o` / `v31MajorArc_o` | 算术：VK 型模型替换 + 大弧 | 需要零点区域 / Vinogradov–Korobov 输入 |

结论：**围道与留数一侧已无缺口**（§2aac–§2aaj），Appendix B 里"用复分析消除 Perron 公理"的部分到此为止；
剩下的四个量本质是解析数论的算术估计（Möbius 抵消、VK 界、大弧），不是 Lean 构造能力的问题。


---

## §2aal 阶段（commit `c3a3c3a`）：把三明治改写成 `horizSeg` 范数形式（已入库）

### 动机（为什么这一步本来值得做）
`perronHSegL1_o`（§2aaj 的具名缺口）要求**积分内部取模**的 `L¹` 质量，而 PerronD31 现有的衰减引理
（`horizSeg_tildeD31_phi_norm_le` @PerronD31.lean:3924、`horizontal_perronC_bound_of_abs_height`
@:6573）界的是**段积分本身**的范数 `‖horizSeg f h a b‖`。后者的界只通过因子 `(b − a)` 依赖下端 `a`，
而 `a = c > 2` 时 `(b − a) = perronC N − c ≤ 1 < 3`（比现有 `a = 0` 的版本**更强**），且 `(2N)^(b−1)`
里的 `b` 仍是 `perronC N`，可沿用 `hrpow : (2N)^(perronC N − 1) ≤ 2N·logN²`。也就是说：若能把三明治写成
`‖model line(c)‖ ≤ ‖perronConvRight N‖·2π + ‖horizSeg model T c C‖ + ‖horizSeg model (−T) c C‖`，
`perronHSegNorm_o` 就是一个**比 `perronHSegL1_o` 更弱、且能被既有 PerronD31 引理直接喂**的缺口。

### 已验证的部分
- `horizSeg (f) (h) (a) (b) = ∫ x in a..b, f (x + (h : ℂ) * I)` 是**定义级**相等（PerronD31.lean:3272），
  高度为**变元** `T : ℝ` 时 `simp only [horizSeg]` 一步即可桥接（已跑通，见仓库根 `Check.lean`）。
- 定理 1 的主体（`norm_vertSegAsym_model_line_le` + `norm_sub_le`）在 `T` 为变元时形状完全吻合。

### 失败点（如实记录，避免下轮重试同样路径）
把高度实例化为具体项 `((N : ℝ) * logN N)` 后，`simp only [horizSeg, Complex.ofReal_mul, Complex.ofReal_neg]`
产生的积分形状是**整体提升** `↑(↑N * logN N) * I`，而 §2aaj 定理里（继承自
`perronConvRight_line_shift_diff` 源码写法 `((N : ℝ) * logN N) * I`）是**分布式** `↑↑N * ↑(logN N) * I`；
二者 defeq 但非 syntactic 相同，`rw` 失配，且 `simp` 在把 `horizSeg` 展开后再遇 `fun s => tildeD31 N s * …`
时报 `argument s has type ℂ → ℂ but is expected ℂ`（beta/lam 与 coercion 归一化互相打断）。
下一步可行路线（**尚未尝试**）：
1. 先证一条**通用**桥接引理 `horizSeg_model_eq_integral (N) {h a b} : horizSeg (fun s => tildeD31 N s * Φ N s) h a b = ∫ x in a..b, …`（`h` 保持变元），
   然后在 §2aaj 的 `h1` 里用 `generalize` 把两个具体积分项抽象成 `X Y : ℂ` 再回代，绕开 coercion 形状比较；
2. 或者在 `perronConvRight_line_shift_diff` 侧新增一个**同引理的分布式/整体式重写版**（`simp only [Complex.ofReal_mul] at …`），
   让 §2aaj 定理从一开始就用整体式形状，从而与 `horizSeg` 展开式天然吻合。

### 状态
仓库 HEAD = `1126fd6`（文档）/`24b4c0a`（§2ak 代码）；`lake build` = 8801 jobs 通过，PTIR `sorry` = 0，
7 条真实公理逐字保留，未 push、未建 PR；未跟踪文件仍为约定的 4 个（含本次的 `Check.lean` 诊断片段）。

### 更新：§2aal 已实现并入库（`c3a3c3a`）
先前记录的失败点已被定位并绕过，新增三条（`lake build` = 8801 jobs，`sorry` = 0）：
- `norm_vertSegAsym_model_line_le_horizSeg`：`‖模型竖线(c)‖ ≤ ‖perronConvRight N‖·2π + ‖horizSeg(+T)‖ + ‖horizSeg(−T)‖`
- `perronHSegNorm_o (c)`：**比 `perronHSegL1_o` 更弱**的具名缺口（积分内不取模），且形状与既有衰减引理一致
- `vertSegAsym_model_line_o_of_perronHSegNorm_o`：结合已证的 `perronConvRight_o` ⇒ 任意固定无极点 abscissa 的模型竖线为 `o(N/logN)`

依赖实测：`norm_vertSegAsym_model_line_le_horizSeg` = `[propext, Classical.choice, Quot.sound]`；
闭包定理额外含 `pnt_effective`（只因经由 `perronConvRight_o`）。

### 真正的失败原因与解法（供后续复用）
1. **方向错误**：桥接等式应写成 `horizSeg … = ∫ …`（左简右繁），再用 `rw [← hBridge] at h` 把假设里的积分项**收拢**成 `horizSeg`；先前写成 `∫ = horizSeg` 再 `rw [← …]` 方向相反导致失配。
2. **不要对含 `fun s => tildeD31 N s * residuePhi N s` 的 `horizSeg` 项直接使用 `norm_sub_le A B`**——Lean 会把 lambda 绑定变量误推成 `s : ℂ → ℂ` 而报 `application type mismatch`。解法：先对**积分形式**做 `norm_sub_le TOP BOT`，再把 `← hTOP, ← hBOT` 同时 `rw` 进该假设与主假设，最后 `linarith`。
3. `squeeze_zero_norm'` 的上界函数直接取**未拆分的商** `(P + A + B) / d`，即可一步 `div_le_div_of_nonneg_right`；其与 `Tendsto.add` 产生的 `P/d + (A + B)/d` 形状之间用 `filter_upwards [eventually_ge_atTop 1]` + `ring_nf` 桥接；`Tendsto.add` 的 `𝓝 (0 + 0)` 仍需 `by simpa using …`。

### 下一个具体解析目标（已缩到最小）
证明 `perronHSegNorm_o c`（`2 < c`）：只需把 `horizontal_perronC_bound_of_abs_height`
（PerronD31.lean:6573）的**下端点从 0 一般化**——其界 `≤ (3/2)·horizontalAsymConst·paramP N·logN³` 里对 `a`
的唯一依赖是 `horizSeg_tildeD31_phi_norm_le`（:3924）中的因子 `(b − a)` 与 `‖·‖/(h − im ρ)` 项，
取 `b = perronC N`、`a = c > 2` 时 `(b − a) ≤ 1` 反而优于 `a = 0` 的 `≤ 3`。该一般化不引入任何新公理。


---

## §2aam 阶段（commit 见 `git log`）：两条解析缺口被证明**有序**
- `perronHSegNorm_o_of_perronHSegL1_o`：`perronHSegL1_o c → perronHSegNorm_o c`（需 `2 < c` 且
  `∀ᶠ N, c ≤ perronC N`）。逐点内容是 `‖∫ f‖ ≤ ∫ ‖f‖`（§2aaf 的 `norm_perronHSeg_le`）＋ `horizSeg` 与积分
  两种表记之间的桥接（`simp only [horizSeg, Complex.ofReal_mul, Complex.ofReal_neg]`），再用 `squeeze_zero_norm'`
  抬到 `N/logN` 尺度。
- 依赖实测：`[propext, Classical.choice, Quot.sound]`——**不含任何文献公理**。

于是围道侧目标成为一条链：`perronHSegL1_o → perronHSegNorm_o →（§2aal）任一固定无极点 abscissa 的模型竖线
= o(N/logN)`。Appendix B 复分析部分现在只剩**一个**需要攻克的量：`perronHSegL1_o`（或更弱的 `perronHSegNorm_o`）；
其余三个具名缺口（`convDiagL1Diag_o`、`endpointSum_o`、`d31ModelDiff_o`/`v31MajorArc_o`）已被证明是算术内容。

### 攻克 `perronHSegNorm_o` 的最短路径（已核对，尚未执行）
`horizontal_perronC_bound_of_abs_height`（PerronD31.lean:6573）目前是 `a = 0` 版本；其对下端点的唯一依赖来自
`horizSeg_tildeD31_phi_norm_le(_abs)`（:3924 / :5739）里的因子 `(b − a)` 与 `/ (h − ρ.im)` 项。
把该引理一般化为 `{a} (ha1 : 1 ≤ a) (hab : a ≤ perronC N)` 版本后，取 `a = c > 2` 得 `(b − a) ≤ 1`，
配合既有 `hrpow : (2N)^(perronC N − 1) ≤ 2N·logN²` 与 `K ≤ 32·paramP·logN²`，界为
`O(paramP·logN³)`；又 `paramP N ≤ √(N/2)`（`hP : 2·paramP² ≤ N`），故
`O(√N·logN³) = o(N/logN)` ✓ —— 这正好把缺口关在**已有引理的端点参数化**上，不需要新的复分析思想。
## §2aan（本轮）：尝试无条件证明 `perronHSegNorm_o c` —— 实验未收敛，但已把缺口从"未知难度"降为"机械拷贝 + 3 个已知补丁点"

### 目标
若 `perronHSegNorm_o c`（`2 < c`）能被无条件证明，则结合 §2aal 的
`vertSegAsym_model_line_o_of_perronHSegNorm_o` 立刻得到模型竖线
`‖vertSegAsym (λ s => tildeD31 N s * residuePhi N s) c ±N·logN‖ = o(N/logN)`，
从而 `Vmin_31_perron_axiom` 归约链中的**全部解析侧**缺口闭合（§2aai 已证截断与留数两条），
只剩算术侧 `convDiagL1Diag_o` / `d31ModelDiff_o` / `endpointSum_o` / `v31MajorArc_o`。

### 本轮实测（全部为读文件/编译验证，非推测）
1. 既有引理 `Goldbach/PerronD31.lean:6573–6863`
   `horizontal_perronC_bound_of_abs_height (N) {h} (hN : 3 ≤ N) (hL1 : 1 ≤ logN N) (hh0 : h ≠ 0)
   (hhabs : |h| = N * logN N) (hhN : 2 * N ≤ |h|) (hzero …) (hne …) (hc1 …) (hc2 …) (hc4 …)
   (hP : 2 * paramP N * paramP N ≤ N) (hc3 : perronC N ≤ 3) (hrpow …) :
   ‖horizSeg (λ s => tildeD31 N s * residuePhi N s) h 0 (perronC N) ≤ (3/2) * horizontalAsymConst * paramP N * logN N ^ 3`
   —— 下端点被写死为 `0`；其原始放缩 `horizSeg_tildeD31_phi_norm_le_abs`（:5739）本身**已支持任意 `a ≤ b`**。
2. 机械变换点已逐个数清（脚本断言通过）：`perronC N - 0` 共 **8** 处、`(a := 0)` **1** 处（其末位实参 `(by linarith)` 证 `hab`，改 `(a := c)` 后由新假设 `hcb : c ≤ perronC N` 自动关闭）、结论中的 `residuePhi N s) h 0 (perronC N)` **1** 处。
3. **陷阱 A（已规避）**：证明体内有 **3** 处局部 `have hc0 : 0 ≤ perronC N`，新参数不能取名 `hc0`；本轮取名 `hcz : (0 : ℝ) ≤ c` / `hcb : c ≤ perronC N`，无冲突。
4. **陷阱 B（真正的数学障碍，已定位到行）**：三处 `calc` 的首行形如
   `_ = X * (((2 * (N : ℝ)) ^ (perronC N - 1) * K) * perronC N) := by ring`
   （Z-term、R-term、E-chain 各一处，对应原文件约 :6679、:6730、:6785）。
   它们依赖 `(C - 0) = C` 这一**等式**归一化；换成 `(C - c)` 后等式不再成立，必须插入**单调放缩**
   `(2N)^(C-1) * K * (C - c) ≤ (2N)^(C-1) * K * C`（`0 ≤ c` 与 `0 ≤ (2N)^(C-1) * K` 已具备），
   随后原链上的 `* C ≤ * 3`（用 `hc3`）与 `hrK`、`hE0/hA0/hKnn` 等步骤**全部照旧可用**。
5. **陷阱 C（Lean 层面）**：把该单调步写成嵌套项
   `mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith : …) (mul_nonneg … hKnn)) (norm_nonneg _)`
   在 `calc` 里报 `Type mismatch`（`?c * ?a` 的匹配把前缀取成了 `X * (2N)^(C-1)`）。
   可行写法是先声明一条 ρ-无关的独立 `have`（放在 `have hKnn : 0 ≤ K := by dsimp [K]; positivity` 之后）：
   ```
   have hmon : (2 * (N : ℝ)) ^ (perronC N - 1) * K * (perronC N - c)
       ≤ (2 * (N : ℝ)) ^ (perronC N - 1) * K * perronC N :=
     mul_le_mul_of_nonneg_right (by linarith [hcz] : perronC N - c ≤ perronC N)
       (mul_nonneg (by positivity : (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (perronC N - 1)) hKnn)
   ```
   再在三处写 `mul_le_mul_of_nonneg_left hmon (norm_nonneg _)` / `mul_le_mul_of_nonneg_left hmon hA0` /
   `mul_le_mul_of_nonneg_left hmon hE0`。
6. 实验状态：按第 5 条做行级替换时脚本把 `:=` 行切断（`unexpected token ':='`），未在剩余回合内收敛，
   故**本轮未提交任何代码改动**。实验只写进未跟踪的 `Check.lean`（不进构建图），
   `git status --porcelain` 仍只有约定的 4 个未跟踪文件，`git diff` 对
   `Goldbach/PerronD31.lean`、`Goldbach/PerronTypeIReduction.lean` **为空**；HEAD 仍为 `e05318b`，
   `lake build` 结果与 §2aam 提交时一致，PTIR `sorry` 计数 0，7 条真实公理原样保留。

### 下一轮的可执行清单（预估 2–3 轮）
1. 从 `PerronD31.lean:6573..6863` 重新生成拷贝（不要复用本轮被行级替换破坏的 `Check.lean`），
   按第 2/3/4/5 条一次性完成：改名 `_left`、签名加 `{h c : ℝ} (hcz : (0:ℝ) ≤ c) (hcb : c ≤ perronC N)`、
   `(a := 0) → (a := c)`、`perronC N - 0 → perronC N - c`(8)、结论 `h 0 → h c`、插入 `hmon`、
   三处 `calc` 首行改为 `= … * (perronC N - c)) := by ring` 后接一行 `≤ … * perronC N) := mul_le_mul_of_nonneg_left hmon …`。
   先在 `Check.lean`（未跟踪）里编译通过，再拼到 `PerronTypeIReduction.lean` 末尾（PTIR 已 import PerronD31，无需改 PerronD31）。
2. 拷贝 `horizontal_positive_perronC_bound_eventually`（:6864–6890）与
   `horizontal_negative_perronC_bound_eventually`（:6891–6923）的 26 行模板，把 `_of_abs_height` 换成 `_left`，
   并额外吃一条 `∀ᶠ N, c ≤ perronC N`（`perronC` 下界事实：`perronC_gt_two`-类引理，§2aaj 已以假设形式使用）。
3. 拷贝 `horizontal_positive_perronC_tendsto_div_NL`（:6924–6951）的 28 行骨架：
   `squeeze_zero' … (by simpa using tendsto_paramP_log4_div_N.const_mul ((3/2) * horizontalAsymConst))`
   + `filter_upwards` + `div_le_div_of_nonneg_right hp hden.le` + `field_simp [hNpos.ne', (by linarith : logN N ≠ 0)]`，
   把两条（正/负）相加即得 `perronHSegNorm_o c`（**不引入任何新公理**，依赖集只含既有 `pnt_effective` 链）。
4. 然后 §2aal 的 `vertSegAsym_model_line_o_of_perronHSegNorm_o` 直接给出模型竖线 `o(N/logN)`。
### §2aan 续（同一轮）：入库了左端点一般化引理，并发现一条**前提条件错误**

1. **已入库** `d225a20`：`Goldbach.TypeIReduction.horizontal_perronC_bound_of_abs_height_left`
   （299 行拷贝，把 `PerronD31.lean:6573–6863` 下端点 `0` 变成变量 `c`，
   三处 `(C - 0) = C` 的等式步换成独立 `have hmon` + `mul_le_mul_of_nonneg_left hmon …`；
   方向必须是 `left`，因为 `hmon` 的未知前缀在左）。全量 `lake build` = 8801 jobs 通过，
   无新公理、无 `sorry`。
2. **重要发现（读 `Goldbach/PerronD31.lean:6487`）**：
   `noncomputable def perronC (N : ℕ) : ℝ := 2 + Real.log (logN N) / logN N`，
   故 `perronC N ↓ 2`。于是 §2aaj / §2aal / §2aam 里形如
   `(hc : (2 : ℝ) < c) (hev : ∀ᶠ N in atTop, c ≤ perronC N)` 的假设对**任何固定 `c > 2` 都是假的**
   （区间 `[c, perronC N]` 最终为空）。这三条定理本身没错（是条件式），
   但**不能**用固定 abscissa 实例化——这是本轮之前未察觉的前提错误，必须记录。
   可用情形只有两种：(i) 沿 N-相关 abscissa `c N ∈ (2, perronC N]`（本引理逐 N 成立，可直接代入）；
   (ii) 检查上游 `perronConvRight_line_shift_diff` 等是否真的用到 `2 < c` 的严格性，
   若能弱化为 `2 ≤ c`，则固定 `c = 2` 可用（`2 ≤ perronC N` 对 `N ≥ 3` 成立）。
3. **`perronHSegNorm_o 2` 的候选证明已写到探针**（未入库，剩 4 处 tactic 细节：
   一个多余 `ring`、两个 `hsne` 占位符没接到对应 `·` bullet、一处显式实参顺序不匹配）。
   探针文本存于 `/tmp/hseg_left_probe.lean`，包含
   `hseg_left_bound_aux` / `hseg_left_bound_two_eventually` /
   `hseg_left_pos_tendsto_div_NL` / `hseg_left_neg_tendsto_div_NL` / `perronHSegNorm_o_two`。
   探针里 `#print axioms` 显示
   `perronHSegNorm_o_two` 目前含 `sorryAx`（占位未闭合），因此**依纪律不得入库**；
   除 `sorryAx` 外只依赖 `pnt_effective`（经由既有 `tendsto_paramP_log4_div_N` 链）。
   注意：即便闭合，它给出的是 `c = 2` 处的 `perronHSegNorm_o`，
   仍受第 2 条限制，不能直接喂给 §2aal 的 `vertSegAsym_model_line_o_of_perronHSegNorm_o`。
## §2aao（本轮，commit `8eb573d`）：具名解析缺口 `perronHSegNorm_o` 在 abscissa `2` 处**无条件闭合**

用 §2aan 的左端点一般化引理把 `perronHSegNorm_o` 从"缺口"变成"定理"：

| 新增定理（均在 `Goldbach.TypeIReduction`） | 内容 |
|---|---|
| `hseg_left_bound_aux` | 逐 N 的引理：任取高度 `s` 满足 `s ≠ 0`、`\|s\| = N·logN N`、`2N ≤ \|s\|`、`∀ ρ, ρ.im ≠ s`，则 `‖horizSeg (λ s => tildeD31 N s * residuePhi N s) s 2 (perronC N)‖ ≤ (3/2)·horizontalAsymConst·paramP N·logN N³` |
| `hseg_left_bound_two_eventually` | 对 `s = ±N·logN N` 两个高度**无条件**成立（eventually），前提全部由既有 5 条引理提供：`perronC_le_three_eventually`、`perronC_rpow_bound_eventually`、`horizontal_height_eventually`、`horizontal_coeff_bound_eventually`、`eventually_two_mul_paramP_sq_lt` |
| `hseg_left_pos_tendsto_div_NL` / `hseg_left_neg_tendsto_div_NL` | `squeeze_zero'` + `tendsto_paramP_log4_div_N`，得 `‖horizSeg … 2 (perronC N)‖ / (N/logN) → 0` |
| `perronHSegNorm_o_two : perronHSegNorm_o 2` | **缺口 `perronHSegNorm_o` 的一个实例被证明**（两条相加 + `add_div`） |

`#print axioms` 实测（探针阶段）：`hseg_left_bound_aux` = `[propext, Classical.choice, Quot.sound]`（连文献公理都不用）；`perronHSegNorm_o_two` = `[pnt_effective, propext, Classical.choice, Quot.sound]`，**无 `sorryAx`**。

### 为什么是 `2`，以及仍存在的限制
- `perronC N = 2 + Real.log (logN N) / logN N`（`PerronD31.lean:6487`）单调下降到 `2`，故固定 abscissa 中唯一满足"最终 `c ≤ perronC N` 且 `2 ≤ c`"的就是 `c = 2`；`2 ≤ perronC N` 由 `2N ≤ N·logN N ⇒ 2 ≤ logN N ⇒ log(logN N) ≥ 0` 得到（探针里写成 `hsNp`/`hL2`/`hctwo` 三步，其中 `div_nonneg (Real.log_nonneg …)`）。
- **不能**把 `perronHSegNorm_o 2` 直接喂给 §2aaj/§2aal 的模型竖线三明治：那些定理的前提是严格的 `hc : (2 : ℝ) < c`，其严格性来自 `vertSegAsym_tildePhi_shift`(:5332) → `rectBoundary_tildePhi_eq_zero` 的 `ha : (2 : ℝ) < a`。
- 下一轮最短的一步：检查 `rectBoundary_tildePhi_eq_zero` 是否只用到"极点都在 `Re < a` 左侧"（即真正需要的是 `1 < a`）。若是，则把这条链上的 `2 < a` 弱化为 `2 ≤ a`（或 `1 < a`），`perronHSegNorm_o 2` 立刻通过 §2aal 给出**模型竖线 `‖vertSegAsym … 2 …‖ = o(N/logN)` 无条件成立**。

### 主链状态复核（本轮实测行号，用于避免重复劳动）
`Vmin_31_perron_of_trunc_model_major`(:5603) 的三个前提 = `perronTruncDiag_o` + `d31ModelDiff_o` + 主弧；
`perronTruncDiag_o`(:2480) 又由 `endpointSum_o` 经 `perronTruncDiag_o_of_endpointSum_o`(:2611) 得到。
⇒ **`Vmin_31_perron_axiom` 的归约链上已不存在解析侧缺口**，剩余全是算术/均值型具名缺口
（`endpointSum_o`、`d31ModelDiff_o`、`v31MajorArc_o`、`convDiagL1Diag_o`），以及 (1,1)/(2,1) 与 `Cmin` 的对应分量。

---

## §2aap — 模型竖线段无条件收敛为定理 `modelVertSegAsym_o`（commit `d7d8cd6`）

**动机（对 §2aao 路线的修正）。** §2aao 证明了 `perronHSegNorm_o 2`（固定 abscissa = 2 的左右两条
水平线段范数商趋于 0）。但既有围道三明治 `vertSegAsym_model_line_o_of_perronHSegNorm_o`
（PTIR:5921）的前提是 `hc : (2 : ℝ) < c` **严格**大于 2，因此 `c = 2` 不能喂进去。原因不是保守估计：
`tildeD31_pole_free`（PTIR:5292）的结论含 `z ≠ 2`，即 `s = 2` 本身是 `tildeD31` 的极点，模型线必须
严格落在 2 的右侧。另一方面 `perronC N = 2 + Real.log (logN N) / logN N`（PerronD31.lean:6487）单调
下降趋于 2，所以对任何**固定** `c > 2`，前提 `∀ᶠ N, c ≤ perronC N` 恒假。两条严格性夹住了固定
abscissa 方案 —— 这正是我在 §2aan 续节里记录的前提错误。

**做法。** 引入随 N 下降的模型 abscissa

```
noncomputable def modelAbscissa (N : ℕ) : ℝ := (2 + perronC N) / 2
```

并在 `3 ≤ N` 下证明 `2 < modelAbscissa N ≤ perronC N`（引理 `logN_gt_one_of_three`、
`perronC_gt_two_of_three`、`modelAbscissa_gt_two`、`modelAbscissa_le_perronC`；关键点：`N ≥ 3`
给出 `1 < logN N`，于是 `Real.log (logN N) > 0`，即 `perronC N > 2`）。

**新增定理（全部 sorry=0，无新公理）。**

| 名称 | 内容 |
| --- | --- |
| `hseg_model_bound_eventually` | 移动极点自由竖带 `[modelAbscissa N, perronC N]` 上、高度 `± N·logN N` 的两条水平线段范数 `≤ (3/2)·horizontalAsymConst·paramP N·(logN N)^3`，逐 N 由 §2aan 的 `horizontal_perronC_bound_of_abs_height_left` 以 `c := modelAbscissa N` 实例化 |
| `hseg_model_pos_tendsto_div_NL` / `hseg_model_neg_tendsto_div_NL` | 两条线段范数除以 `N / logN N` 均趋于 0（夹逼于 `tendsto_paramP_log4_div_N`） |
| `hseg_model_sum_tendsto` | 两者之和的商趋于 0 |
| `modelVertSegAsym_o` | **模型竖线段** `‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (modelAbscissa N) (-(N·logN)) (N·logN)‖ / (N / logN N) → 0`，无条件成立 |

`modelVertSegAsym_o` 的证明只用：§2aab 的三明治 `norm_vertSegAsym_model_line_le_horizSeg`（把模型竖线
段控制为 `‖perronConvRight N‖·2π + 两条水平线段`）、已证定理 `perronConvRight_o`，以及上面四条。
从外部模块复验的依赖集：

```
'Goldbach.TypeIReduction.modelVertSegAsym_o' depends on axioms:
  [pnt_effective, propext, Classical.choice, Quot.sound]
```

即除保留的文献公理 `pnt_effective`（Literature.lean:206）与三条基础外，**不含 `sorryAx`、不含任何
Perron/Type-I 目标公理**。

**意义。** 围道移动链条里"被移动后的右边界竖线贡献可忽略"这一环，原先只能通过
`perronHSegNorm_o c`（固定 `c > 2`）间接得到；现在它是定理。于是 Perron 侧解析工作不再有任何未证的
具名命题：`Vmin_31_perron_of_trunc_model_major`（PTIR:5603）的三个前提
`perronTruncDiag_o`、`d31ModelDiff_o`、`v31MajorArc_o` 全是算术/均值型缺口。

**仍缺（未证明、如实记录）。** 主链真正的瓶颈已从复分析转移到算术侧：`d31ModelDiff_o`（模型与直接
卷积的差，PTIR:2488）、`perronTruncDiag_o ← endpointSum_o`（中心截断端点和）、`v31MajorArc_o`
（主线弧 `L²` 界），以及 Type-I/II 与 `C_𝔪` 侧的 `d11Diag_o`、`v11MajorArc_o`、`rConvV21Zero_o`、
`v21MajorArc_o`、`cminComp_o` 九分量。`Vmin_31_perron_axiom`、`Cmin_o_of_N`（Chapter19:644,649）、
`Vmin_11_o_of_NL`、`Vmin_21_o_of_NL`（Chapter20b:264,268 / PTIR:16,17）原样保留，未删除也未削弱。
构建：`lake build` → `Build completed successfully (8801 jobs)`；PTIR `sorry` 计数 0；未 push。

---

## §2aaq — 移动围道四条边整体 `o(N / logN)`（commit 见 `git log`，PTIR 末尾）

新增定理 `Goldbach.TypeIReduction.contourMove_edges_o`：矩形围道

```
Re s = modelAbscissa N  ↔  Re s = perronC N,   Im s = ± N · logN N
```

的四条边范数之和除以 `N / logN N` 趋于 0，**无条件**成立：

| 边 | 依据 |
| --- | --- |
| 右边 `Re = perronC N` | `perronConvRight_o`（既有定理；`perronConvRight N` 即该边的积分除以 `2πi`） |
| 左边 `Re = modelAbscissa N` | `modelVertSegAsym_o`（§2aap） |
| 上水平边 `Im = +N·logN N` | `hseg_model_pos_tendsto_div_NL`（§2aap，逐 N 由 §2aan 的 `_left` 界） |
| 下水平边 `Im = −N·logN N` | `hseg_model_neg_tendsto_div_NL`（同上） |

证明只用到 `Tendsto.add`、`Tendsto.congr'` 与 `field_simp`（把四项分数合成一项，需
`(N:ℝ)/logN N ≠ 0`，由 `3 ≤ N` 得 `1 ≤ logN N`）。从外部模块复验：

```
'Goldbach.TypeIReduction.contourMove_edges_o' depends on axioms:
  [pnt_effective, propext, Classical.choice, Quot.sound]
```

**结论（仅限于模型函数 `tildeD31 · residuePhi` 的围道）。** 对模型函数的矩形围道而言，四条边已
全部是定理，`perronHSegL1_o` / `perronHSegNorm_o` 这两条"水平线段"缺口不再被需要——它们只出现在
`2 < c` 固定 abscissa 的旧路线里，而该路线的前提 `c ≤ perronC N` 对任何固定 `c > 2` 恒假。

**更正（搬运之前的过强断言）。** 上一段最初写作"主链三个前提全为算本/均值型"，这对
`d31ModelDiff_o` **不正确**，现予更正。`d31ModelDiff_o`（PTIR:2488）的自身文档（PTIR:2485–2487）写道：
"shifting the contour from `Re = 3` to `Re = perronC N` and replacing the genuine series `D31` by its
meromorphic model `tildeD31 * residuePhi` costs `o(N/logN)`. This is where the zero-free region, the
Vinogradov-Korobov input and the residue calculus enter; it is **the analytic half** of the bridge."
即它是 **真实函数 `D31` 与它的哥型之间的比较**，不是纯算术命题：零耗区、Vinogradov-Korobov
估计（`vinogradov_korobov_L_bound`，Chapter9a_VKUniform.lean:47，仍为公理）与留数完全在这一环进入。
因此正确的状态是：**模型侧的围道几何（四条边的大小）已完全证明；而 `D31 → 模型` 的替换本身
（`d31ModelDiff_o`）仍是未证的解析半侧**。主链另两个前提 `perronTruncDiag_o`（由 `endpointSum_o`
推出，而后者因 `y³` 增长被 §2qq 判为不可用，交由 `contourShift_o` 替代）与 `v31MajorArc_o`
（主线弧 `L²` 估计，已在 PTIR:4068 归约为两个 `L²` 范数）确实是算术/均值型。

**未动的东西。** 9 条 `axiom` 声明（PTIR:16,17 / Chapter19:644,649 / Chapter20b:264,268 /
Chapter9a:47 / Literature:206,228）原样保留；`lake build` → 8801 jobs 通过；PTIR `sorry` 计数 0；未 push。

---

## §2aar — 真实 `D31` 级数的围道移动引理（本次新增，无公理）

之前的缺口：仓库里只有**模型函数** `tildeD31 · residuePhi` 的竖线平移恒等式
（`vertSegAsym_tildePhi_shift`，PTIR:5332），而 `perronConvCentered N` 用的是
**真实级数** `D31 N`（`centeredPerronVert N M c T`，PerronD31.lean:7909）。没有真实级数的
平移恒等式，就意味着 §19.5 的围道移动在真实级数一侧从未被构造出来 —— 这正是论文路线里
"缺失的围道移动引理"。

**新增（PTIR 末尾，全部 sorry=0）**

| 名称 | 内容 |
| --- | --- |
| `d31PerronIntegrand` | `fun s => D31 N s * perronNum M s / s`（真实中心 Perron 积分的被积函数） |
| `rectBoundaryAsym_d31PerronIntegrand_eq_zero` | 只要盒子避开原点（`0 ∉ [[a,b]] ×ℂ [[T₁,T₂]]`），该被积函数的矩形边界积分 = 0 |
| `vertSegAsym_d31PerronIntegrand_shift` | `vertSegAsym … b T₁ T₂ = vertSegAsym … a T₁ T₂ + horizSeg … T₂ a b − horizSeg … T₁ a b` |
| `centeredPerronVert_eq_vertSegAsym` | `centeredPerronVert N M c T` 定义上等于两条 `vertSegAsym` 之差 |
| `centeredPerronVert_shift_eq_horizSeg` | **§19.5 的围道变形**：`centeredPerronVert N M b T − centeredPerronVert N M a T` 恰等于四条水平线段，**无留数项** |

关键点是真实的：`D31 N` 是有限 Dirichlet 多项式、`perronNum` 是全纯的（`differentiable_D31`、
`differentiable_perronNum`），所以唯一奇点是 `s = 0`；因此真实级数一侧的围道移动**不需要**零点自由区、
不需要 Vinogradov–Korobov、不需要留数定理，只用 Cauchy–Goursat
（`rectBoundaryAsym_eq_zero_off_countable`，PerronContour.lean:786，奇异集取 `{0}`）。

外部模块复验（`lake build` 后）：

```
'Goldbach.TypeIReduction.centeredPerronVert_shift_eq_horizSeg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Goldbach.TypeIReduction.rectBoundaryAsym_d31PerronIntegrand_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```

即**连文献公理 `pnt_effective` 都不需要**。

**因此 `d31ModelDiff_o` 的真实内容被进一步定位。** 由 §2aar，把中心 Perron 积分从 `Re = 3` 移到
`Re = perronC N` 的代价 = 真实级数的四条水平线段；剩下的解析困难集中在"真实级数水平线段 vs
模型水平线段"的替换上，那才是零点自由区/VK/留数进入的地方（见 §2aaq 更正段）。下一步就是把
`d31ModelDiff_o` 写成 `（真实水平线段 o(N/logN)）+（模型四条边，已证）+（D31 与模型的差在水平线上的
L¹ 界）` 的归约定理。

**未动的东西。** 9 条 `axiom` 声明原样保留（含 `Vmin_31_perron_axiom`，Chapter19_ZeroResidual.lean:644）；
`lake build` → 8801 jobs；PTIR `sorry` 计数 0；未 push；未跟踪仍为约定的 4 个文件。

## §2aas — `d31ModelDiff_o` 被归约为两条具名缺口（commit `ffb5568`，PTIR 6696–6868）

本轮按 §2aar 末尾写下的计划，把解析半侧的桥接命题 `d31ModelDiff_o` 写成归约定理。

**新增内容**（全部在 `Goldbach/PerronTypeIReduction.lean`，namespace `Goldbach.TypeIReduction`）：

| 名字 | 行 | 性质 |
| --- | --- | --- |
| `zero_not_mem_box_perronC_three` | 6697 | `0 ∉ [[perronC N, 3]] ×ℂ [[-N·logN N, N·logN N]]`（因 `perronC N > 2`） |
| `genuineLine_shift_perronC_three` | 6711 | 真实级数从 `Re = perronC N` 移到 `Re = 3` 的差 = 四条水平线段（§2aar 的特例化） |
| `genuineHSeg_o` | 6724 | **具名缺口 1**（Prop）：真实级数四条水平线段之和 = `o(N / logN)` |
| `modelLineReplace_o` | 6735 | **具名缺口 2**（Prop）：在同一 abscissa `Re = perronC N` 上真实竖线项 = 模型竖线项 `+ o(N / logN)` |
| `vlineGap` / `genuineHSegSum` | 6745 / 6754 | 两条缺口的裸函数形式（便于逐项相加） |
| `norm_sub_sub_le` / `norm_sub_three_le` / `norm_two_pi_I` | 6763 / 6771 / 6776 | 纯三角不等式与 `‖2πi‖ = 2π` |
| `d31ModelDiff_o_of_genuineHSeg_and_modelLine` | 6783 | **归约定理**：`genuineHSeg_o → modelLineReplace_o → d31ModelDiff_o` |

证明骨架（无留数、无 Perron 公理）：

```
perronConvCentered N - perronConvRight N
  = (centeredPerronVert N N 3 H - vertSegAsym (tildeD31·residuePhi) (perronC N) (-H) H) / (2πi)
  ‖·‖ ≤ ‖cpv(3) - cpv(perronC N)‖        ← §2aar 的四条水平线段 = genuineHSeg_o
        + ‖cpv(perronC N) - vsegModel‖    ← modelLineReplace_o
```
再除以 `2π`、除以 `N / logN N`、用 `squeeze_zero_norm'` 夹逼。

**外部模块复验**（`Check.lean` 只 import 编译产物，`#print axioms`）：

```
'...d31ModelDiff_o_of_genuineHSeg_and_modelLine' depends on axioms: [propext, choice, Quot.sound]
'...genuineLine_shift_perronC_three'             depends on axioms: [propext, choice, Quot.sound]
'...contourMove_edges_o'                         depends on axioms: [pnt_effective, propext, choice, Quot.sound]
'...Vmin_31_perron_of_trunc_model_major'         depends on axioms: [pnt_effective, propext, choice, Quot.sound]
```
即归约定理本身**不含任何数学公理、不含 `sorryAx`**；主链定理 `Vmin_31_perron_of_trunc_model_major`
的依赖集里没有 `Vmin_31_perron_axiom`（它是三条具名缺口的条件式归约）。

**更正上一节的表述。** §2aar 末尾说下一步是三因子归约（真实水平线段 + 模型四条边 + 水平线 L¹ 界）。
实际落地的是**两因子**版本：模型四条边（§2aaq `contourMove_edges_o`）在这条链里并不出现，因为
`d31ModelDiff_o` 只需要"真实竖线项 → 模型竖线项"的替换；`contourMove_edges_o` 是证明
`perronConvRight_o`（模型项本身很小）的那一侧，两条链在 `Vmin_31_perron_of_trunc_model_major` 才汇合。

**未证明的东西（如实记录）。** `genuineHSeg_o` 与 `modelLineReplace_o` 都还只是 Prop，没有证明：

- `genuineHSeg_o` 需要真实 `D31` 级数在高度 `± N·logN N`、实部 `∈ [perronC N, 3]` 的水平线段上的
  `L¹` 衰减；`perronC N ↓ 2` 落在临界带内，故这一步必然要用到 ζ 的函数方程/凸性或多项式增长界——
  **它不是 Cauchy–Goursat 能免费给的**。旧的 `perronHSegNorm_o`（§2aan 失败记录）是同族的困难。
- `modelLineReplace_o` 是零点自由区 + Vinogradov–Korobov + 留数计算真正进入的地方。

**未动的东西。** 9 条 `axiom` 声明原样保留（`Vmin_31_perron_axiom` 在 Chapter19_ZeroResidual.lean:644，
`Cmin_o_of_N`:649，`Vmin_11_o_of_NL`/`Vmin_21_o_of_NL` 在 Chapter20b_TypeITargets.lean:264,268 与
PerronTypeIReduction.lean:16,17，`pnt_effective` Literature.lean:206，`siegel_walfisz` Literature.lean:228，
`vinogradov_korobov_L_bound` Chapter9a_VKUniform.lean:47）；`lake build` → 8801 jobs；仓库 `sorry`
计数 0；未 push；未跟踪仍为约定的 4 个文件。

---

## §2aat（2026-12-07）把 §2aas 的两条具名缺口再下沉一层：从"线段"到"被积函数的 L¹ 范数"

论文 §19.5 的围道移动只给**线段**上的估计，而 Vinogradov–Korobov / 零点自由区的所有输入都是**逐点**
（或 `L^p` 均值）形式的。本节把 §2aas 的两条缺口 `genuineHSeg_o`、`modelLineReplace_o` 归约到这一层，
使得后续任何解析估计都能直接接上。文件：`Goldbach/PerronTypeIReduction.lean`（现 7057 行），
章节说明块在 6868 行 `/-! **§2aat …`。

| 行号 | 新名字 | 作用 |
|---|---|---|
| 6886 | `continuous_line` | 竖线 `t ↦ c + t·I` 连续 |
| 6889 | `line_ne_zero` | `Re = c ≠ 0` 的竖线避开原点 |
| 6897 | `continuous_d31PerronIntegrand_line` | 真实被积函数沿竖线连续（`D31` 全纯 × `perronNum` 连续 ÷ `s`） |
| 6907 | `continuous_hline` | 横线 `t ↦ t + h·I` 连续 |
| 6910 | `hline_ne_zero` | `Im = h ≠ 0` 的横线避开原点 |
| 6918 | `continuous_d31PerronIntegrand_hline` | 真实被积函数沿横线连续 |
| 6929 | `norm_vertSegAsym_sub3_line_le` | 同一条竖线上三条线段相减 `≤ ∫ ‖三个被积函数之差‖` |
| 6958 | `norm_horizSeg_line_le` | 水平线段 `≤ ∫ ‖f‖` |
| 6968 / 6977 | `vlineL1Gap` / `vlineL1Gap_o` | **新缺口 A**（L¹ 形） |
| 6982 / 6986 / 6993 | `genuineHSegL1Term` / `genuineHSegL1Sum` / `genuineHSegL1_o` | **新缺口 B**（L¹ 形） |
| 6997 | `modelLineReplace_o_of_vlineL1` | 缺口 A ⇒ `modelLineReplace_o` |
| 7020 | `genuineHSeg_o_of_L1` | 缺口 B ⇒ `genuineHSeg_o` |
| 7054 | `d31ModelDiff_o_of_L1_gaps` | 两条 L¹ 缺口 ⇒ `d31ModelDiff_o` |

证明骨架只用现成机器：`intervalIntegral.norm_integral_le_of_norm_le` + `integral_sub` +
`Continuous.intervalIntegrable` + `norm_smul`/`Complex.norm_I`（把 `vertSegAsym` 里的 `I •` 提出去），
以及 `squeeze_zero_norm'` 夹逼；连续性由 `differentiable_D31`、`continuous_perronNum`、
`continuous_tildeD31_line (perronC_gt_two N hN)`、`continuous_residuePhi_line` 提供。线段端点次序
`perronC N ≤ 3` 只在 `filter_upwards` 内成立（用的是 eventually 版 `perronC_le_three_eventually`，
PerronD31:6499；仓库里没有逐点版）。

**外部模块复验**（`Check.lean` 只 import 编译产物）：

```
'...norm_vertSegAsym_sub3_line_le'        depends on axioms: [propext, choice, Quot.sound]
'...norm_horizSeg_line_le'                depends on axioms: [propext, choice, Quot.sound]
'...continuous_d31PerronIntegrand_line'   depends on axioms: [propext, choice, Quot.sound]
'...continuous_d31PerronIntegrand_hline'  depends on axioms: [propext, choice, Quot.sound]
'...modelLineReplace_o_of_vlineL1'        depends on axioms: [propext, choice, Quot.sound]
'...genuineHSeg_o_of_L1'                  depends on axioms: [propext, choice, Quot.sound]
'...d31ModelDiff_o_of_L1_gaps'            depends on axioms: [propext, choice, Quot.sound]
```
即这一节的归约**不含 `sorryAx`、不含任何数学公理**。

**未证明的东西（如实记录）。** `vlineL1Gap_o` 与 `genuineHSegL1_o` 仍然只是 Prop，没有证明；
而且本节顺带确认了它们**不可能**由仓库现有的粗逐点界推出：

- `D31_norm_le_of_two_le_re`（PerronCenteredContour.lean:1625）在 `2 < N`、`2 ≤ s.re` 时给
  `‖D31 N s‖ ≤ 64 · logN N ^ 4`，**与 `s.im` 完全无关**；
- `norm_perronNum_eq_rpow`（PTIR:5051）给 `‖perronNum x s‖ = x ^ s.re`（`x > 0`），
  即虚部方向**没有任何衰减**；
- 于是水平线段用逐点界最多得 `O(N² · logN³)` 级（长度 `3 − perronC N ≤ 1`、`1/‖s‖ ≈ 1/(N logN)`），
  比目标 `o(N / logN)` 差约 `N · log⁴N` 倍。

结论：`genuineHSegL1_o` 的正路是 `σ` 方向的**振荡抵消**（nonstationous phase / 相位 `x^{iτ}` 的积分
抵消），不是逐点模长；这与 §2aan、§2qq 记录的失败同源。`vlineL1Gap_o` 的正路是零点自由区 +
Vinogradov–Korobov + 留数：仓库里目前**不存在** `‖tildeD31 N s‖` 的逐点界（PTIR:5146、5195 明确把它
列为缺失的解析内容），`D31` 与 `tildeD31` 的比较至今全是围道积分恒等式（PerronD31:1279、3228、6330、
6440、7140），唯一带小性的 `tildeD31_phi_vertSegAsym_perronC_sub_R1_o_of_NL`（PerronD31:7056）是
**线段级**结论且其假设 `hZ`（零点落在开临界带内）由定理 `zeta_zeros_critical_strip`
（Chapter19_ZeroResidual.lean:582）兑现；`vinogradov_korobov_L_bound`、`pnt_effective` 至今没有被任何
D31↔tildeD31 比较引理使用过。

**两条 Lean 层面的坑（供后续复用）。** (1) 一个 doc comment `/-- … -/` 后面紧跟另一个 doc comment 再接
声明会报 `unexpected token '/--'; expected 'lemma'`——章节级说明必须写成 `/-! … -/`。(2)
`∫ x in a..b, A + ∫ x in a..b, B` 会被解析成**一个**积分（第二个积分被吸进第一个被积函数），多段积分相加
必须逐段加括号；把带高度参数的被积函数抽成 `genuineHSegL1Term N M h` 这类辅助定义，可让 `exact` 层面的
coercion 展示差异（`↑(a*b)` 与 `↑a*↑b`）自然消失。

**未动的东西。** 9 条 `axiom` 声明原样保留（`Vmin_31_perron_axiom`、`Cmin_o_of_N`、
`Vmin_11_o_of_NL`、`Vmin_21_o_of_NL`、`pnt_effective`、`siegel_walfisz`、
`vinogradov_korobov_L_bound` 等）；`lake build` → 8801 jobs 成功；仓库 tactic 级 `sorry` 计数 0；
未 push；未跟踪仍为约定的 4 个文件。

## §2aau（2026-12-07）围道缺口 `d31ModelDiff_o` 与"真实 Perron 线自身为 o"等价，且可由纯算术缺口兑现

`Goldbach/PerronTypeIReduction.lean`（现 7162 行），新增 7059--7157 行；章节说明块在 7059 行
`/-! **§2aau ...`。tactic 级 `sorry` 计数 0。

| 名字 | 行号 | 内容 | 实测 `#print axioms` |
|---|---|---|---|
| `norm_sub_add` | 7073 | 三角不等式的 `‖A − B‖ ≤ ‖A‖ + ‖B‖` 形式（`dist_triangle A 0 B`） | 纯逻辑 |
| `norm_le_norm_sub_add` | 7079 | 反向 `‖A‖ ≤ ‖A − B‖ + ‖B‖`（`dist_triangle A B 0`） | 纯逻辑 |
| `perronConvCentered_o` | 7087 | **新具名缺口**：`‖perronConvCentered N‖ / (N / logN N) → 0` | 定义 |
| `d31ModelDiff_o_of_convCentered_o` | 7093 | §2aau(a)：`perronConvCentered_o → d31ModelDiff_o` | `[pnt_effective, propext, choice, Quot.sound]` |
| `perronConvCentered_o_of_d31ModelDiff` | 7109 | §2aau(b)：反向 | `[pnt_effective, propext, choice, Quot.sound]` |
| `d31ModelDiff_o_iff_perronConvCentered_o` | 7124 | §2aau(c)：等价式 | `[pnt_effective, propext, choice, Quot.sound]` |
| `perronConvCentered_o_of_truncDiag_and_convDiag` | 7129 | §2aau(d)：`perronTruncDiag_o → convDiag_o → perronConvCentered_o` | **`[propext, choice, Quot.sound]`**（零数学公理） |
| `d31ModelDiff_o_of_convDiag` | 7150 | §2aau(e)：`perronTruncDiag_o → convDiag_o → d31ModelDiff_o` | `[pnt_effective, propext, choice, Quot.sound]` |
| `Vmin_31_perron_of_convDiag_and_major` | 7154 | §2aau(f)：主链把分析假设换成两条算术假设 | `[pnt_effective, propext, choice, Quot.sound]` |

复验：`Check.lean`（未跟踪）以外部模块身份 `import Goldbach.PerronTypeIReduction` 后逐条 `#print axioms`，
结果与上表一致，**全部不含 `sorryAx`**。`lake build` → `Build completed successfully (8801 jobs)`。

**结构性结论（这是本轮真正重要的东西）。**

1. `perronConvRight_o`（把 Perron 线移到 `perronC N` 之后的那条积分的 `o` 性）在本仓库是**定理**，
   不是缺口。既然比较对象之一已经趋零，`d31ModelDiff_o`（两条线之差为 `o`）就与
   `perronConvCentered_o`（原始那条线自己为 `o`）**互相蕴含**（§2aau(c)）。
   换言之：**§2aas/§2aat 精心构造的围道矩形、水平线段 L¹ 界、`modelLineReplace` 这条解析路线，
   对 `d31ModelDiff_o` 只是充分条件，而不是必需品**——它并没有承载任何"围道移动"的实质内容，
   因为移动后的目标早已可由 §2ggg 直接给出。以后若只为兑现 `d31ModelDiff_o`，
   应走 §2aau(e) 的算术路线，而不是再回头攻 `genuineHSegL1_o` / `vlineL1Gap_o`。

2. §2aau(d) 是本轮唯一**零数学公理**的新定理：它说明"3 线 Perron 积分自己为 `o(N/logN)`"
   完全是算术内容——由截断缺口 `perronTruncDiag_o`（把 `D31` 换成 `tildeD31` 的截断误差）
   与对角线缺口 `convDiag_o`（有限和 `Σ_{a+b=N} D31Coeff` 的小性）经三角不等式相加即可。
   证明里唯一非平凡的一步是 `perronTruncDiag_o` 的具名方向是 `‖convDiag − perronConvCentered‖`，
   需要 `norm_sub_rev` 取反，再靠 `Tendsto.congr` + `congrArg` 把 `/(N/logN)` 搬进去
   （本版本没有 `eventually_of_forall`，`Filter.Eventually.of_forall` 才是可用名）。

3. 结合 §2ggg（`contourShift_o_of_convDiag_o`，PTIR:4218）与 §2hhh
   （`Vmin_31_perron_stmt_of_convDiag_and_major`，PTIR≈4240），再叠上 §2aau(f)，
   **`Vmin_31_perron_axiom` 的结论在三个不同方向上都已归约为纯算术缺口**
   （`convDiag_o` + `v31MajorArc_o`，或 `perronTruncDiag_o` + `convDiag_o` + `v31MajorArc_o`）。
   围道/Perron 复分析侧在仓库里已不再是假设。**因此"消除 `Vmin_31_perron_axiom`"这件事的
   剩余工作量 = 证明 `convDiag_o` 与 `v31MajorArc_o`**，属于 Goldbach 级算术（Kloosterman/D31 系数
   对角和 + 主弧奇异级数下界），不是 Appendix B 的复分析路线；这两条不在本预算内可完成。

4. 量化不可行性（沿用 §2aan/§2qq 的失败记录）：`D31_norm_le_of_two_le_re`
   （PerronCenteredContour.lean:1625）给的界 `‖D31 N s‖ ≤ 64 logN N^4` 与 `s.im` 无关，
   `norm_perronNum_eq_rpow`（PTIR:5051）说明 `‖perronNum x s‖ = x^{s.re}` 在虚部方向**无衰减**，
   仓库也不存在 `‖tildeD31 N s‖` 的逐点界（PTIR:5146/5195 明确列为缺失）。
   于是 `genuineHSegL1_o`（水平线段 L¹ 和）在 `σ = perronC N > 2` 端只能用 `N^σ/T` 型界，
   严格大于目标 `N/logN`，**不可能由模长估计证出**；真正的证明需要 σ 方向的振荡
   （即指数和/驻相法），与 §2aan、§2qq 的失败记录同源。§2aat 把缺口下沉到被积函数 L¹ 层
   正是为了让这一点变得可检验，检验结果为否定，已如实记录。

**未动的东西。** 9 条 `axiom` 声明原样保留（`Vmin_31_perron_axiom`、`Cmin_o_of_N`、
`Vmin_11_o_of_NL`、`Vmin_21_o_of_NL`、`pnt_effective`、`siegel_walfisz`、
`vinogradov_korobov_L_bound` 等）；没有删除、削弱或替换任何公理；`Vmin_31_perron_axiom` 仍未证明；
未 push；未跟踪仍为约定的 4 个文件。

**Lean 陷阱备忘（本轮新增/复用）。**
* `‖A − B‖ ≤ ‖A‖ + ‖B‖` 走 `dist_triangle A 0 B`，`simp only [dist_eq_norm, sub_zero, zero_sub, norm_neg]`；
  `‖A‖ ≤ ‖A − B‖ + ‖B‖` 走 `dist_triangle A B 0`，`simp only [dist_eq_norm, sub_zero]`。
  `dist_triangle x y z` 是 `dist x z ≤ dist x y + dist y z`（x→z 跨 y），顺序写反会得到 `‖0 − B‖` 而 `norm_neg` 变 unused。
* 探针里 `‖A - B∥ ≤ ‖A∥` 这类 `∥`(U+2225) 与 `‖`(U+2016) 混用会报 `expected token`，
  并且**后续声明会被 Lean 记为依赖 `sorryAx` 的占位符**——`#print axioms` 出现 `sorryAx` 时先查语法错误，
  不要误以为引用了仓库里的 sorry。

## §2aav（2026-12-07）把剩余算术缺口 `convDiag_o` 拆成 "ρ 质量 × Λ₃ 上确界"，并给出量化定位

`Goldbach/PerronTypeIReduction.lean`（现 7313 行），新增 7164--7312 行；章节说明块在 7164 行
`/-! **§2aav ...`。tactic 级 `sorry` 计数 0，`lake build` → 8801 jobs。

| 名字 | 行号 | 内容 | 实测 `#print axioms` |
|---|---|---|---|
| `rhoMass` | 7176 | `R(N) = Σ_{n≤N} ρ_n`（ρ = 素数上的 `weight N n`） | 定义 |
| `rhoMass_eq_sub` | 7182 | **一阶抵消**：`R(N) = π(N) − θ(N)/logN N` | **`[propext, choice, Quot.sound]`** |
| `weight_nonneg_of_mem` | 7203 | `n ∈ Icc 1 N ⟹ 0 ≤ weight N n` | 纯逻辑 |
| `lambda3Sup` | 7216 | `max_{m≤N} \|Λ₃ N m\|`（`Finset.sup'`） | 定义 |
| `abs_vaughanLambda3_le_lambda3Sup` | 7220 | `m ≤ N ⟹ \|Λ₃ N m\| ≤ lambda3Sup N` | 纯逻辑 |
| `zero_le_lambda3Sup` / `zero_le_rhoMass` | 7225 / 7229 | 两个非负性（squeeze 需要） | 纯逻辑 |
| `norm_convDiag_le_rhoMass_mul_sup` | 7243 | `‖convDiag N N‖ ≤ rhoMass N * lambda3Sup N` | **`[propext, choice, Quot.sound]`** |
| `rhoMassSup_o` | 7290 | **新具名缺口**：`lambda3Sup N * rhoMass N = o(N/logN)` | 定义 |
| `convDiag_o_of_rhoMassSup_o` | 7295 | 新缺口 ⟹ `convDiag_o` | **`[propext, choice, Quot.sound]`** |
| `Vmin_31_perron_stmt_of_rhoMassSup_and_major` | 7309 | `rhoMassSup_o + v31MajorArc_o ⟹` 公理结论 | `[pnt_effective, propext, choice, Quot.sound]` |

复验：`Check.lean`（未跟踪）以外部模块身份 `#print axioms` 六条，结果与上表一致，**全部不含 `sorryAx`**。

**为什么这条拆分是有意义的（而不只是把缺口改个名字）。**

1. `convDiag N N = Σ_{m+n=N} Λ₃(m)·ρ_n` 里两个因子的"损失/收益"是相反的：
   * `rhoMass_eq_sub` 说明 **ρ 质量是二阶量**。它是纯代数恒等式
     `Σ_{p≤N} log(N/p)/log N = π(N) − θ(N)/log N`；由 PNT，`π(N) = N/L + N/L² + O(N/L³)`、
     `θ(N) = N + o(N)`，首项 **恰好对消**，留下 `Θ(N/L²)`。这正是论文 §5.4
     "cancellation of the first two orders" 在权重质量层面的体现。
   * 反过来，`Λ₃` 的上确界是"一阶损失"：`‖Λ₃‖_∞ ≳ log N`（取 `n = pq` 型即得 `−log` 量级项）。
   两者相乘得 `≈ N/L`，**正好落在目标尺度上**——与论文对 `𝒱_m` 的评语一致
   （"Cauchy–Schwarz 界恰好落在目标边界，只差一个 `o(1)`，实际上是 `√(log log N)` 因子"）。
   因此 `rhoMassSup_o` 不是把难度藏起来了，而是把 **需要的 `o(1)` 余量精确定位到
   "ρ 质量的二阶项"或"Λ₃ 上确界的对数因子"其中之一**，这是下一步真正要攻的点。

2. 仓库里已有的 `convDiag_o` 充分路线（§2iii 的 `convDiagL1_o`、`diagConvL1_o`、`diagSlice_o`）
   都是 **整盒 ℓ¹ 上界**，比单条对角线强得多；`rhoMassSup_o` 则只保留单条对角线的信息并拆成两个
   可分别解释的因子，比它们更贴近目标量级。四条路线（`convDiagL1_o`、`diagConvL1_o`、`diagSlice_o`、
   `rhoMassSup_o`）现在都汇到 `convDiag_o`，可任选其一。

3. **`Λ₃` 的阈值与论文一致（本轮核对，未发现问题）**：
   `arcCutoff N = exp((log N)^{1/4})`（Definitions.lean:223）、
   `vaughanU N = vaughanV N = sqrt (arcCutoff N)`（Chapter14_Vaughan.lean:26,39），
   正是论文 Definition 14.5 的 `U = V = √P = e^{L^{1/4}/2}`；
   `vaughanLambda3`（:153）逐项对应 (14.7) 的 `d>U, e>V`；
   `D31Coeff N (m,n) = Λ₃(m)·ρ(n)`（PerronD31.lean:29）与 §16 的
   `c_M = Σ_{m+n=M} ρ_m Λ₃(n)` 只差 `m↔n` 改名，在对角线求和下相同。
   ——曾经怀疑"仓库把 minor-arc 参数 `P` 误用为 Vaughan 阈值"，核对后确认 **论文本身就是这样取的**，
   故此项不是缺陷；但要注意由此 `U,V` 是亚多项式的，`Λ₃` 并非经典的"长 Type II 和"，
   其均值由 Lemma 14.10（`Σ_{n≤X} Λ₃ = −M₁(U) X log X + O(X)`）主导，
   仓库已有该方向的材料（`Chapter14d_MertensAbel.lean:1358 sum_Lambda3_eq_psi_sub_small`、
   `AxerM1U.lean:632 M1U_tendsto_zero`）。

**仍未消除的东西（诚实清单）。** `rhoMassSup_o` 本身未证；它需要 (i) `θ(N) = N + o(N/L)` 型的
二阶 PNT（比 `pnt_effective` 更强），以及 (ii) `Λ₃` 在平移素数上的均值控制——两者都是本仓库
**没有**的形式化结果。`v31MajorArc_o` 亦未证。`Vmin_31_perron_axiom` 仍是公理，未被删除或替换。

**Lean 陷阱备忘（本轮新增）。**
* ℝ 上 **没有** `Finset.sup`（缺 `OrderBot ℝ`）；非空有限集的最大值要用 `Finset.sup'`
  （显式 `Nonempty` 参数），配套 `Finset.le_sup'`（`f` 是显式参数）。
  非负性可不使用 `sup'_le`：`0 ≤ sup' f` 由 `norm_nonneg ≤ le_sup'`（取 `m = 0`）即得。
* `‖(r : ℂ)‖ = |r|` 在本版本 **没有** `Complex.norm_eq_abs` / `Complex.abs_ofReal` /
  `norm_ofReal_apply` 这些名字；裸 `simp` 可以证，写成
  `have h : ‖(x : ℂ)‖ = |x| := by simp` 再用最稳。
* `Finset.sum_image` 只有 injOn 假设是显式参数，`f g s` 全为隐式，必须用命名参数
  `rw [← Finset.sum_image (f := …) (g := …) hinj]`；`InjOn` 的定义就是
  `∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y`，可直接用 ∀-形式引理 `exact`。
* `Set.InjOn` 传入的 `f x = f y` 是 **未 beta 归一** 的 `↑(fun p => p.2) q`，
  直接 `omega` 会失败；先 `have h' : p.2 = q.2 := by simpa using h2`。
* `squeeze_zero_norm'` 的 `f` 是 **被夹的那个函数**，上界函数由第二个参数决定；
  把 `f :=` 写成上界会导致结论 type mismatch（应先 `unfold 目标缺口` 再 `refine squeeze_zero_norm' ?_ h`）。

## §2aaw（2026-12-07，commit `ceda39`）Λ₃ 的精确支撑、移位单和与 `ℓ²`（Cauchy–Schwarz）路线

**做了什么。** 把 §2aav 留下的算术缺口 `convDiag_o` 换到一个新的形状上：先精确改写对角线，再用
Cauchy–Schwarz 把 `‖convDiag N N‖` 控制成两个二阶矩之积的平方根。

**交付（`Goldbach/PerronTypeIReduction.lean`，全部无公理、无 sorry）。**

| 行号 | 声明 | 内容 |
|---|---|---|
| 7314 | 章节说明块 | §2aaw 动机 |
| 7349 | `lambda3UV` | `vaughanU N * vaughanV N = arcCutoff N`（Definition 14.5 的 `U = V = √P`） |
| 7353 | `lambda3_eq_zero_of_le_arcCutoff` | `m ≤ arcCutoff N ⟹ Λ₃ N m = 0`（**精确支撑**，不是估计） |
| 7382 | `convDiag_N_eq_shift_sum` | `convDiag N N = Σ_{p ≤ N-1, p prime} weight N p · Λ₃ N (N-p)`：把盒子截线改写成移位单和 |
| 7424 | `sq_sum_mul_le` | 有限实和的 Cauchy–Schwarz（`(Σ a b)² ≤ Σa² · Σb²`），从 `0 ≤ Σ (a t - b)²` 独立证明 |
| 7444/7447 | `rhoSq` / `lambda3Sq` | 素数侧 `Σ ρ²` 与全区间 `Σ_{m≤N} Λ₃²` |
| 7450 | `norm_convDiag_sq_le` | `‖convDiag N N‖² ≤ rhoSq N * lambda3Sq N` |
| 7519 | `rhoSqLambda3Sq_o` | **新缺口（Prop）**：`√(rhoSq·lambda3Sq) = o(N/logN)` |
| 7523 | `convDiag_o_of_rhoSqLambda3Sq_o` | 缺口 ⟹ `convDiag_o` |
| 7536 | `Vmin_31_perron_stmt_of_rhoSqLambda3Sq_and_major` | 缺口 + `v31MajorArc_o` ⟹ `Vmin_31_perron_axiom` 的结论 |

外部复验（未跟踪的 `Check.lean`）：以上 6 条定理均为 `[propext, Classical.choice, Quot.sound]`，
最后 1 条只额外继承 `pnt_effective`（来自既有的 `Vmin_31_perron_stmt_of_convDiag_and_major`）。

**数值台账（本轮实测，Python + 仓库同一定义链）。**
* `rhoSq N · L³ / (2N)` = 1.55 / 1.41 / 1.32（`N = 10⁴, 10⁵, 10⁶`）⟹ **`rhoSq ≍ 2N/L³`**，
  与论文 `Σ_{p≤N} ρ_p² ≍ N/log³N` 一致。
* 全区间二阶矩 `Σ_{m≤N} Λ₃(m)² / (N L)` = 2.13（2·10⁴）/ 2.45（2·10⁵）；
  `/(N L log log N)` = 0.896 / 0.981 ⟹ 确认 Remark 16.1a 的精形 `‖F₃‖₂² ≍ N L log log N`
  （粗形 `≪ N L⁵` 见 :1873 (iii)）。
* 于是 C–S 比值 `√(rhoSq·lambda3Sq)/(N/L)` = **2.40 / 2.53 / 2.60（发散）**，衰减形状 `√(2 log log N)`。

**结论（诚实）。** §2aaw 的 `rhoSqLambda3Sq_o` **不可能**只靠"全区间二阶矩"兑现——差的正是一个
`√(log log N)` 因子（Goldbach.txt:836 明说 Cauchy–Schwarz 落在目标边界、差 `√(log log N)`）。
这一节的价值是把缺口移到了一个**有明确算术内容**的命题上：素数移位点上的 `Λ₃` 二阶矩必须比
全区间均值小 `√(log log N)` 倍（见 §2aax）。

## §2aax（2026-12-07，commit `d288028`）移位素数二阶矩（严格弱化的 `ℓ²` 缺口）

**做了什么。** §2aaw 的 C–S 用的是全区间 `lambda3Sq`，但对角线只取 `m = N - p` 处的值；
把二阶矩限制到这些移位点，缺口严格变小。

**交付（PTIR 7543–7678）。**

| 行号 | 声明 |
|---|---|
| 7563 | `lambda3SqShift N = Σ_{p ≤ N-1, p prime} Λ₃ N (N-p)²` |
| 7568 | `norm_convDiag_sq_le_shift`：`‖convDiag N N‖² ≤ rhoSq N * lambda3SqShift N` |
| 7615 | `rhoSqLambda3SqShift_o`（**新缺口**） |
| 7620 | `convDiag_o_of_rhoSqLambda3SqShift_o` |
| 7635 | `lambda3SqShift_le_lambda3Sq`（`Finset.sum_image` + 移位指标 `N-p ≤ N`，单射由 `omega`） |
| 7659 | `rhoSqLambda3SqShift_o_of_rhoSqLambda3Sq_o`（§2aax ⊊ §2aaw） |
| 7674 | `Vmin_31_perron_stmt_of_rhoSqLambda3SqShift_and_major` |

外部复验：7 条全部干净，前 6 条 `[propext, Classical.choice, Quot.sound]`，
第 7 条仅额外继承 `pnt_effective`。

**数值台账。** 移位二阶矩 `Σ_{p<N} Λ₃(N-p)² / (N L)` = 0.438 / 0.455 / 0.451（**极稳定**），
比值 `shift/full` ≈ 0.23 / 0.20 / 0.18 `≈ 1/log log N`；
于是 `√(rhoSq·lambda3SqShift)/(N/L)` = 1.147 / 1.137 / 1.115 / 1.096
（`N = 2·10⁴, 8·10⁴, 2·10⁵, 5·10⁵`），形如 `1 + O(1/L)` 的**缓慢衰减**。

**结论（诚实）。** §2aax 把缺口从"差 `√(log log N)`（发散）"改成"差 `1/√(log log N)`（趋 0，但极慢）"，
**仍然不是** Cauchy–Schwarz 能证的：它要求移位素数二阶矩上有真实的 `o(1)` 抵消，
在论文里正是 §17–§20 的零点残差内容。这里没有删除、削弱或替换任何公理；
`rhoSqLambda3SqShift_o` 与 `rhoSqLambda3Sq_o` 一样只是被**命名**的 Prop。

## §2aay（2026-12-07，commit `d288028`）指数比较 `P·L^{O(1)} = o(N/L)` 与系数形状缺口

**做了什么。** 论文在 Goldbach.txt:1949 用一句"指数比较"收尾
`2^{-δ'''} P L^{O(1)} (log T)^{O(1)} = e^{L^{1/4}} L^{O(1)} = o(N/L)`，
而仓库里从来没有这台机器。本轮从零构造它，并据此命名第三种 `convDiag_o` 形状。

**交付（PTIR 7680–7838）。**

| 行号 | 声明 |
|---|---|
| 7700 | `real_log_le_two_sqrt`：`x ≥ 1 ⟹ log x ≤ 2√x`（`Chapter9e_TchiFullBound.lean:27` 的 ℝ 版本，由 `log √x ≤ √x − 1` 得） |
| 7708 | `eventually_logN_ge`：`∀ A, ∀ᶠ N, A ≤ logN N` |
| 7721 | `tendsto_exp_neg_logN_div`：`c > 0 ⟹ exp(−(logN N)/c) → 0` |
| 7736 | **`subexp_log_pow_div_N_logN_tendsto`**：`∀ k, arcCutoff N · (logN N)^k / (N/logN N) → 0` |
| 7806 | `diagCoeff_PL_o`（**新缺口**）：`∃ k C, ∀ᶠ N, ‖convDiag N N‖ ≤ C · (arcCutoff N · (logN N)^k)` |
| 7811 | `convDiag_o_of_diagCoeff_PL_o` |
| 7834 | `Vmin_31_perron_stmt_of_diagCoeff_PL_and_major` |

外部复验：7 条干净，前 5 条与 `convDiag_o_of_diagCoeff_PL_o` 为 `[propext, Classical.choice, Quot.sound]`，
最后 1 条仅继承 `pnt_effective`。**注意**：`subexp_log_pow_div_N_logN_tendsto` 本身是一个
**完整的、无缺口的定理**——它不是 Prop 缺口，而是论文反复引用、仓库此前缺失的比较引理，
今后任何 `≪ P·L^{O(1)}` 形状的估计都可以直接接上它。

**论文参数核对（本轮新发现，重要）。**
* 论文取 `c = 2 + ε'`（:392/:2535/:3669），`ε' = ε/2`，`T = N^{1+ε}`，
  `ε = L^{-3/4} log L`；截断误差（§19.3 Theorem 19.5 (iii)，:2768–2770）为
  `N^c P L² / T ≪ N e^{L^{1/4} − (1/2) L^{1/4} log L} L^{O(1)} = o(N/L²)`。
* 仓库的 Perron 表示固定 `c = 3`、`T = N · logN`（`perronConvCentered`，PTIR:2459）——
  **与论文不一致**。这解释了 §2qq 记录的"绝对值路线必然失败"：`c=3, T=N L` 时
  `N^c P L²/T = N² P L` 根本不去向 0。后续要真正兑现围道移动，必须先把 `c` 下推到 `2+ε`、
  把 `T` 抬到 `N^{1+ε}`（即引入带 `ε` 的 abscissa 参数），这是一条独立的待办路线。
* `|R₁| ≪ P L^{O(1)} N^{1-δ(T)} (log T)² = o(N/L)`（:300）与 :3677 的改进形状
  `L^{O(1)} P L^{O(1)}` 都是 §2aay 的 `diagCoeff_PL_o` 所指的对象。

**限定说明（不许夸大）。** 本轮数值范围里 `P = e^{L^{1/4}} ≈ 6`、`U = V ≈ 2.5`，
`Λ₃ ≈ Λ` 只减掉两个极小片，远未进入论文的渐近区；:3675 的**逐点**界本来就是
`|c_n^{(3,1)}| ≤ Σ_{p+m=n} ρ_p |Λ₃(m)| ≪ N log² N`，改进到 `P·L^{O(1)}` 的常数只在渐近区生效。
因此实测对角线 `|convDiag N N|/(N/L)` ≈ 0.710 / 0.710 / 0.706 / 0.695 的稳定值
**不构成** `convDiag_o` 或 `diagCoeff_PL_o` 的反例，也不构成任何支持证据。

## 临界路径更正（本轮）

* `Vmin_31_perron_axiom` 的**结论**由 `{convDiag_o, v31MajorArc_o}` 兑现
  （`Vmin_31_perron_stmt_of_convDiag_and_major`，PTIR:4241）。
* `convDiag_o` 目前有 **9 条**已证的充分条件（任取其一即可，全部只是被命名的 Prop）：
  `convDiagL1_o`→4284、`diagConvL1_o`→4389、`contourShift_o`→4433、`diagSlice_o`→4466、
  `convDiagL1Diag_o`→5870、`rhoMassSup_o`→7295、`rhoSqLambda3Sq_o`→7523、
  `rhoSqLambda3SqShift_o`→7620、`diagCoeff_PL_o`→7811（箭头后是兑现它的定理行号）。
  本轮新加的三条里已知强弱关系只有一条：`rhoSqLambda3Sq_o ⟹ rhoSqLambda3SqShift_o`
  （§2aax:7659 已证）；`diagCoeff_PL_o` 与两条 `ℓ²` 缺口之间、以及它与 §2aav 的
  `rhoMassSup_o` 之间的强弱关系**未证**，不要当成已知。
* **更正**：`perronTruncDiag_o`（PTIR:2480）与 `endpointSum_o`（:2472，兑现于 :2611）**不在**
  临界路径上——它们属于 `contourShift_o` 那条旧的、绕道 Perron 截断的路线（:4433 才接回
  `convDiag_o`）。本轮重画归约图后，围道移动与 Perron 截断缺口都不再是
  `Vmin_31_perron_stmt` 的直接假设；此前若给读者留下"还要先证截断"的印象，以此处为准。
* 临界路径上唯一的**分析型**缺口仍是 `v31MajorArc_o`（PTIR:2983，已由 §2ss 归约为两条 `L²` 估计，
  `v31MajorArc_o_of_L2`，PTIR:4069）。

## Lean 陷阱备忘（§2aaw–§2aay 新增）

* `Real.le_exp_iff` 在本版本**不存在**（`Unknown constant Real.le_exp_iff.mpr`）。要证 `a ≤ exp b`
  （`a > 0`）就正向构造：`rw [← Real.exp_log ha]` 再 `Real.exp_le_exp.mpr`，即
  `a = exp (log a) ≤ exp b ⟸ log a ≤ b`。
* Mathlib 里**没有** `pow_le_exp` / `Real.pow_le_exp`（本版本），别指望 `x^n ≤ e^x` 现成可用。
* `pow_succ' a n : a^(n+1) = a * a^n`（方向与"把 `a^n * a` 合并"相反）；要合并用
  `← pow_succ`（`pow_succ a n : a^(n+1) = a^n * a`）。裸 `pow_succ' _ _` 会 type mismatch。
* `Real.rpow_le_rpow_of_exponent_le` 给出的是 `L^(1/4) ≤ L^(1/2)`，**不是** `≤ √L`；
  必须先 `rw [Real.sqrt_eq_rpow]`。它的指数假设 `(by norm_num)` 一定会被推成 `?m ≤ ?m`，
  要写全注解 `(by norm_num : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ))`。
* `mul_le_mul_of_nonneg_right` / `_left` 的因子匹配靠**语法形状**：目标 `f * g ≤ h * i` 时
  Lean 把 `mul_le_mul_of_nonneg_right` 的第一个实参用在**左因子**上（右乘 `g`），
  与直觉相反时会报 "expected `0 ≤ logN N ^ (k+1)`"。稳妥写法：`le_trans
  (mul_le_mul_of_nonneg_right hleft hnonneg) (mul_le_mul_of_nonneg_left hright …)` 并让两条
  中间项按 `a*c ≤ b*c ≤ b*d` 的形状排布；失败时交换两行即可。
* `nlinarith` 能消费 `hsq2 : √L * √L = L` 这类乘法等式；但 `Real.le_sqrt` 在本版本签名是
  `Real.le_sqrt (0 ≤ x) (0 ≤ y) : x ≤ √y ↔ x² ≤ y`（两个假设 + RHS 用 `^2`），不便用；
  走 `Real.sqrt_sq (0 ≤ x) : √(x²) = x` + `Real.sqrt_le_sqrt` 更稳。
  `Real.sqrt_le_iff` 没有显式假设参数，`rw` 会留下 `?m ≤ ?m` 元变量，改用
  `(Real.sqrt_le_iff).mpr ⟨0 ≤ y 的证明, x ≤ y*y 的证明⟩`。
* `Filter.Tendsto.inv_zero` **不存在**（`Tendsto.inv_zero` 也不存在）。`exp(−L/c) → 0` 走
  `Filter.tendsto_neg_atTop_atBot.comp h` 再接 `Real.tendsto_exp_atBot`（后者在 PTIR 里必须写全名
  `Real.tendsto_exp_atBot`——PTIR 没有 `open Real`，探针文件里有，合并时会炸）。
* `Asymptotics.IsBigO.eventually_le` 不存在（本版本叫 `eventually_bound`）。要表达
  "`≪ P·L^{O(1)}`" 就用存在式 `∃ k C, ∀ᶠ N, ‖·‖ ≤ C * (…)`，再把 `C` 换成 `|C|`
  （`mul_le_mul_of_nonneg_right (le_abs_self C) hX`）。
* `squeeze_zero_norm'`：不要传 `f :=`（传了结论会变成上界函数的极限）；先 `unfold 缺口`，
  `refine squeeze_zero_norm' ?_ hl`，且夹逼目标外层是 `‖·‖` 而非 `|·|`——必须先
  `rw [Real.norm_eq_abs, abs_of_nonneg …]`。
* `push_neg` 已弃用（warning），用 `push Not`。
* `set L := logN N with hLd` 会把目标里的 `logN N` 全部替换成 `L`，导致 calc 末行字面量失配；
  本节改为全程直写 `logN N` + `have hlog : logN N = Real.log (N : ℝ) := by simp [logN]`
  （`logN` 不是 reducible，`rfl` 失败）。
* `positivity` 对 `Nat.ceil` 的 `0 < (N : ℝ)` 会 `IsOrderedRing ?m stuck`；显式给
  `Nat.cast_nonneg ⌈·⌉₊` 再 `linarith`。`hx.le` 这种投影在本版本对 `Real` 假设**不存在**
  （`environment does not contain Real.le.le`），用 `le_of_lt (by linarith : 0 < x)`。
* `interval_cases` 需要 `(1 : ℕ) ≤ N` 这种形式的界；`¬(1 ≤ N)` 情形用
  `rcases Nat.eq_zero_or_pos N` 分支更短，也避免 `<;>` 的 `unnecessarySeqFocus` lint。

---

## §2aaz（`Goldbach/PerronTypeIReduction.lean` 7841–8095，commit `dffd5b9`，§2aaza 更正见下节）

### 论文参数截断算术的正检，以及仓库自有 Perron 参数的反检

**动机。** 整条 Appendix B 路线里，"截断误差不影响主项"这一步全靠一条显示式：
`Goldbach.txt:3683` 的 **(B.1)**

```
N^c P L² / T  ≪  N^{ε'−ε} P L²  =  N e^{L^{1/4} − (1/2) L^{1/4} log L} L^{O(1)}  =  o(N/L²)
```

而参数在 `Goldbach.txt:3669`（B.3 段首）：`c = 2+ε'`，`T = N^{1+ε}`，`ε' = ε/2`，
`ε = L^{−3/4} log L`；配合 `Goldbach.txt:3681` 的主显示式
`𝒱^{(3,1)} = (1/2πi)∫_{c−iT}^{c+iT} D_{3,1}(s)Φ(s) ds + O(N^c P L²/T)`。
这一行以前仓库里**没有任何机器核对**——它既涉及 `rpow` 的指数核算，又涉及
"P 与 L² 都被 saving 因子吃掉"这一步不等式。§2aaz 把它变成定理，同时给仓库自有参数做反检。

**新增声明与行号。**

| 行号 | 声明 | 内容 |
|---|---|---|
| 7869 | `paperEps (N : ℕ) : ℝ` | 论文的 `ε = L^{−3/4} log L`，写成 `L^{1/4}·log L / L`（便于 `ε·L` 相乘而无需 `rpow` 记账） |
| 7874 | `paperSaving (N : ℕ) : ℝ` | `ε·L/2 = (1/2) L^{1/4} log L`，即 `N^{ε'−ε} = exp(−saving)` 的指数 |
| 7877 | `paperSaving_eq` | `logN N ≠ 0` 时 saving 的显式形式（`field_simp`） |
| 7883 | `paperTrunc (N : ℕ) : ℝ` | 按论文参数逐字写出的 `N^c P L² / T`（分子分母各是一个 `rpow`） |
| 7888 | `paperTrunc_eq_exp` | **(B.1) 的指数核算**：`paperTrunc N = exp(L − saving) · (P·L²)`，`1 < N` |
| 7915 | `sqrt_sqrt_rpow_quarter` | `√(√x) = x^{1/4}`（`x ≥ 0`），把 `arcCutoff` 读成四次方根 |
| 7921 | `tendsto_rpow_quarter_log_atTop` | `L^{1/4}·log L → ∞` |
| 7936 | `tendsto_exp_neg_c_rpow_quarter_log` | 对任意 `c > 0`，`exp(−c·L^{1/4}·log L) → 0`（saving 因子） |
| 7948 | `paperTrunc_o_div_N_logNSq` | **主结论**：`paperTrunc N / (N / L²) → 0`，即 (B.1) 的 `o(N/L²)` |
| 8060 | `repoTrunc_size_not_o` | **反检**：仓库参数下同一形状的项 `N³PL²/(N L) = N²PL` 不趋于 0 |

**证明要点（7948）。** 记 `u = L^{1/4}`，`P = exp u`，`S = (1/2) u log L`。用
`eventually_logN_ge 65536` 与 `eventually_logN_ge (exp 8)` 把 `N` 推到 `u ≥ 16` 且 `log L ≥ 8`
的区域，于是同时拿到
`P = exp u ≤ exp(S/4)`（`hcu : u ≤ (1/8) u log L`）与
`L² ≤ exp(S/4)`（`hsq2`，走 `← Real.exp_log` + `Real.log_pow` + `Real.exp_le_exp` + `nlinarith`），
从而 `arcCutoff·L² ≤ exp(S/4)·exp(S/4)`；再配 `paperTrunc_eq_exp` 与
`hexpN : exp (logN N) = N`，把
`exp(L−S)·(P·L²)·L² / exp L` 用四次 `← Real.exp_add` 合并成
`exp(L − S + (1/8)u logL + (1/8)u logL + (1/8)u logL − L) = exp(−(1/8) u log L)`（`S = (1/2)u log L`
由 `paperSaving_eq` 提供，`ring` 收口），最后夹逼到 0。非负性那一支是纯
`div_nonneg`/`mul_nonneg`/`Real.rpow_nonneg` 组合。

**外部复验（未跟踪 `Check.lean`，21 条）。** §2aax+§2aay 的 14 条 + §2aaz 的 7 条全部通过，
§2aaz 的 7 条依赖集都是 `[propext, Classical.choice, Quot.sound]`：

```
'…paperSaving_eq' / '…paperTrunc_eq_exp' / '…sqrt_sqrt_rpow_quarter'
'…tendsto_rpow_quarter_log_atTop' / '…tendsto_exp_neg_c_rpow_quarter_log'
'…paperTrunc_o_div_N_logNSq' / '…repoTrunc_size_not_o'
   depends on axioms: [propext, Classical.choice, Quot.sound]
```

即 §2aaz **没有引入任何新公理，也没有消耗任何既有公理**：它是仓库里目前少数完全无条件
（不含 `pnt_effective` / `siegel_walfisz` / VK 界）的分析定理之一。
`lake build` → `Build completed successfully (8801 jobs)`；
`lake env lean Goldbach/PerronTypeIReduction.lean` 对 7841–8095 区间零 error、零 warning
（整文件仅 8 条来自 `.lake/packages` 的 "has local changes" 噪声）。

### 负面结论（必须记录）：仓库的 `c = 3`、`T = N logN` 无法复现 (B.1)

`repoTrunc_size_not_o` 说：

```lean
¬ Tendsto (fun N : ℕ => (N : ℝ) ^ 3 * arcCutoff N * (logN N) ^ 2 / ((N : ℝ) * logN N)) atTop (𝓝 0)
```

来源是 `perronConvCentered` 这条链把参数**钉死**了——它
（`PerronTypeIReduction.lean:2459`）定义为
`centeredPerronVert N N 3 ((N : ℝ) * logN N) / (2πi)`，即实轴点 `c = 3`、高度
`T = N·logN`，而 §2g–§2kk 的截断/围道陈述都是从它推出来的。把 (B.1) 的形状
`N^c P L² / T` 用这组参数代入得到 `N³ P L² / (N L) = N² P L`，它不但不是 `o(N/L²)`，
连 `o(1)` 都不是（`repoTrunc_size_not_o` 的证法：`eventually_ge_atTop 2` +
`eventually_logN_ge 1` 给出 `1 ≤ᶠ[atTop] N²·P·L`，`field_simp` 把它和原式在
`=ᶠ[atTop]` 意义下等同，`le_of_tendsto_of_tendsto` 导出 `1 ≤ 0`）。

### 对本节初稿的更正（写于 §2aaza，commit `889a170`）

初稿把上面这条结论说成"仓库的 Perron 表示钉死在 `c = 3`，所以 `Vmin_31_perron_axiom`
的消除必须先重新参数化"。**这个断言超出了定理的射程，是错的**，现更正如下：

* `repoTrunc_size_not_o` 只否定 **`perronConvCentered` 这一条 `c = 3` 链**，不否定整个仓库。
* 仓库**已经有**变量参数的链：§2z 的
  `centeredPerronAlt N = centeredPerronPhi N (2 + perronEps N / 2) (N^{4 + perronEps N})`
  （`PerronTypeIReduction.lean:1852`）用的就是变元实轴点，而它的截断误差
  **早已是无条件定理**：`convD31_sub_major_eq_centeredAlt_o`（:1889），
  证明来自 `PerronCenteredTruncation.lean:430
  centeredPerronPhi_truncation_endpoint_paper_tendsto`（名字里的 "paper" 即此意）。
* §2aaza 的 `paperEps_eq_perronEps` 进一步证明：`PerronD31.lean:7401` 的
  `perronEps N = log (log N) / (log N)^{3/4}` 与论文的 `ε = L^{-3/4} log L`
  （`Goldbach.txt:3669`）逐字相等，故 `2 + perronEps N / 2` **就是**论文的
  `c = 2 + ε'`；仓库取的 `T = N^{4+ε}` 比论文的 `T = N^{1+ε}` 更高，只会让截断误差更小。
* 因此 §2aaz 的真正意义被收窄为一件好事：它独立复核了 (B.1) 的指数核算与 `o(N/L²)`，
  并且指出 `c = 3` 那条链不可能承担这一步——而论文参数路线**已经存在**，
  其唯一剩余缺口是**留数侧** `centeredPerronPhi_R1_o`（:1914），
  即"`centeredPerronAlt N = R1 N + o(N/L)`"，`Vmin_31_of_centeredPerronPhi_R1`（:1918）
  说明这一条就足以消掉 `Vmin_31_perron_axiom`。

### 由此得到的后续待办路线（仍属目标，尚未完成）

1. 论文参数的 Perron 表示**不必再造**（见上面的更正）；要做的是把
   `centeredPerronPhi_R1_o` 拆开：用 `PerronCenteredContour.lean:1677
   centeredPerronPhi_eq_normalized_vertSeg` 把 `centeredPerronAlt` 写成
   `(1/2πi)·vertSeg (fun s => D31 N s * centeredResiduePhiExt N s) (2 + perronEps N/2) T`，
   再用 `centeredTildeD31_perron_error_identity`（:1858，对 `a b T` 已是一般形式）
   在**论文实轴点** `b = 2 + perronEps N / 2`、`a = 0`、`T = N^{4+ε}` 处实例化——
   仓库目前只有 `b = 3` 的实例（`centeredTildeD31_perron_error_identity_truncation_eventually`，:1945），
   这条实例化就是下一节 §2aba 要构造的"缺失的围道移动引理"。
2. 拆出的每一项各自归约：水平段在论文参数下已有定理
   （`PerronCenteredHorizontal.lean:1487,1519,1554,1594` 的 `b := 2 + perronEps N / 2`、
   `T := N^{4+perronEps N}` 版本）；左侧竖线有 `centeredVertical_left_*_tendsto_div_NL`
   （`PerronCenteredContour.lean:1511,1563`）；留数多余项有
   `centeredR1_sub_R1_o_of_NL`（`PerronCenteredR1.lean:1253`）、
   `centeredRhoResidue_o_of_NL`、`centeredNonR1_residue_o_of_NL`
   （`PerronCenteredContour.lean:63,178`）。剩下的 `tildeD31 − D31` 修正项才是真缺口。
3. 围道移动要成立仍需零点落在开临界带（`zeta_zeros_critical_strip`）与 Appendix C 的
   零点无关区域；`vinogradov_korobov_L_bound`（`Chapter9a_VKUniform.lean:47`）继续原样保留。
4. 临界路径上唯一仍需攻克的**分析型**缺口依旧是 `v31MajorArc_o`（2983；
   其充分条件 `v31MajorArc_o_of_L2` 在 4069）。§2aay 的 `diagCoeff_PL_o`（7806→7811）、
   §2aax 的 `rhoSqLambda3SqShift_o`（7615→7620）与 §2aaw 的 `rhoSqLambda3Sq_o`
   （7519→7523）都只是把"系数估计"这一缺口换成了三个等价的命名 Prop。
5. **不得**声称 `Vmin_31_perron_axiom` 已消除：它（`Chapter19_ZeroResidual.lean:644`）与
   `Cmin_o_of_N`（:649）、`Vmin_11_o_of_NL`/`Vmin_21_o_of_NL`
   （`Chapter20b_TypeITargets.lean:264,268` 与 `PerronTypeIReduction.lean:16,17`）、
   文献公理 `pnt_effective`（`Literature.lean:206`）、`siegel_walfisz`（:228）、
   `vinogradov_korobov_L_bound`（`Chapter9a_VKUniform.lean:47`）全部原样保留。

### 本轮新增 Lean 陷阱备忘

* **`rw [show (logN N : ℝ) = Real.log (N : ℝ) by simp [logN]]` 在 PTIR 里解析失败**：
  `unexpected token ']]'; expected ']'`，并连带把同一 `have` 块后面几条目标报成 unsolved。
  诡异之处：**完全相同的文本在探针文件 `/tmp/Check_aaz9.lean` 里解析通过**（本轮已重跑确认零
  error），而 `Goldbach/AxerM1U.lean:355,548` 等处的 `rw [show … by …]` 也一直正常，
  PTIR 内没有任何 `macro_rules` / `local notation` / `syntax` 定义——**根因未隔离**，
  这里只记录现象与绕行法（不假装解释了它）：把等式从 `rw` 参数列表里移出，改成
  `have hL0 : (0 : ℝ) < logN N := by simpa [logN] using Real.log_pos (…)` +
  `have hLne : (logN N : ℝ) ≠ 0 := ne_of_gt hL0`，再 `field_simp [hN0, hLne, …]`。
  实用结论：合并探针时若 `rw [show … by …]` 报错，先怀疑这一形状的解析，直接改写而不必
  重排证明逻辑。
* 探针通过、PTIR 失败的**第二类型**：探针有 `open Real` 而 PTIR 只有
  `open Complex Filter Classical MeasureTheory`。本轮没踩到（已提前把
  `Real.tendsto_exp_atBot` 写全名），但 `Real.one_le_exp_iff`、`Real.log_nonneg`、
  `Real.rpow_nonneg` 这类都必须全名。
* `Filter.tendsto_atTop_mono' atTop h_le h_lower` 是本版本里"下界函数趋于 atTop ⇒ 上界也趋于
  atTop"的唯一可用形式；**没有** `Filter.Tendsto.atTop_mono`。
* `Tendsto.const_mul_atTop (hc : 0 < c)` 产出的函数是 `fun x => c * f x`，而目标是
  `fun N => -c * (…)`；形状差异一律用
  `convert … using 1; funext N; simp only [Function.comp_apply, neg_mul]` 归一，
  不要指望 `ring` 能穿过 `Function.comp`。
* 否定式极限证明（`¬ Tendsto …`）里，把 `field_simp` 化简得到的等式挂成
  `=ᶠ[atTop]`（`filter_upwards [eventually_ge_atTop 2]`）而不是逐点 `funext`——
  `logN 0 = 0` 会让 `N = 0, 1` 处的除法退化，逐点版本永远证不出来；
  然后 `h.congr' hmul.symm` + `le_of_tendsto_of_tendsto tendsto_const_nhds h7 h6`。
  （`le_of_tendsto` 在本版本签名是 `le_of_tendsto (lim) (h : ∀ᶠ c in x, f c ≤ b) : a ≤ b`，
  RHS 必须是**常量**，不适配两函数夹逼。）
* `Real.one_le_rpow (hx : 1 ≤ x) (hz : 0 ≤ z) : 1 ≤ x ^ z` 用来替代
  `rw [← Real.rpow_zero]`——后者会把表达式里所有数字 `1`（包括 `1 / 4` 的分子）一起改写。
* `gcongr <;> nlinarith` 触发 `unnecessarySeqFocus` lint，写 `gcongr; nlinarith`。
* `interval_cases N` 后接 `<;> simp` 同样触发该 lint；改成 `interval_cases N` 后分点
  `· simp [logN]`，或用 `rcases Nat.lt_or_ge N 2` 分支。

---

## §2aaza（`Goldbach/PerronTypeIReduction.lean` 8097–8138，commit `889a170`）

### `paperEps = perronEps`：§2aaz 的 (B.1) 算术作用在仓库自己的参数上

| 行号 | 声明 | 内容 |
|---|---|---|
| 8097 | 节说明 `/-! **§2aaza …** -/` | 记录 `perronEps`（`PerronD31.lean:7401`）= 论文 `ε = L^{-3/4} log L`（`Goldbach.txt:3669`） |
| 8110 | `paperEps_eq_perronEps` | `1 < N → paperEps N = perronEps N` |
| 8129 | `paperSaving_eq_perronEps` | `paperSaving N = perronEps N * logN N / 2`（(B.1) 的 saving 指数用仓库 `ε` 写） |
| 8135 | `paperAbscissa_eq_repo` | `2 + paperEps N / 2 = 2 + perronEps N / 2`，即 §2z `centeredPerronAlt` 的实轴点就是论文的 `c = 2 + ε'` |

**证法。** 核心是 `L^{1/4}/L = L^{-3/4}`：
`div_eq_mul_inv` → `← Real.rpow_neg_one` → `← Real.rpow_add hL`（本版本
`Real.rpow_add` 要 **`0 < x`**，给 `≠ 0` 会报
"expected `0 < logN N`"）→ `show (1/4:ℝ) + -1 = (-(3/4):ℝ) by norm_num`。
乘法交换那一步不能用 `field_simp [hL.ne']; ring`（`field_simp` 对
`a * b / c = (a / c) * b` 这种形状**不做任何化简**，随后 `ring` 因除法而失败），
`simp only [div_eq_mul_inv]` 把两侧都变成多项式后 `ring` 即闭合。
右尾用 `Real.rpow_neg (le_of_lt hL)`（`0 ≤ x` 版本）+ `← div_eq_mul_inv`，
`perronEps` 侧先 `unfold perronEps; rw [← hlog]` 把 `Real.log ↑N` 换回 `logN N`。

**外部复验（未跟踪 `Check.lean` 现 24 条，全绿）。**

```
'Goldbach.TypeIReduction.paperEps_eq_perronEps'    depends on axioms: [propext, Classical.choice, Quot.sound]
'Goldbach.TypeIReduction.paperSaving_eq_perronEps' depends on axioms: [propext, Classical.choice, Quot.sound]
'Goldbach.TypeIReduction.paperAbscissa_eq_repo'    depends on axioms: [propext, Classical.choice, Quot.sound]
```

**验证状态（本轮结束时）。** `lake build` → `Build completed successfully (8801 jobs)`；
`PerronTypeIReduction.lean` 共 8139 行，§2aaz/§2aaza 区间（7841–8138）零 error 零 warning
（文件里其余 warning 都在 ≤5380 行的历史段落，且早已存在）；
仓库 `Goldbach/*.lean` 中 `sorry` 只有 1 次命中，是
`Chapter19_ZeroResidual.lean:577` 文档字符串里对 `NOTE_zero_sorry_interface.md` 文件名的提及；
`Vmin_31_perron_axiom`、`Cmin_o_of_N`、`Vmin_11_o_of_NL`、`Vmin_21_o_of_NL`、
`pnt_effective`、`siegel_walfisz`、`vinogradov_korobov_L_bound` 全部原样在位；
`git status --porcelain` 仍只有约定的 4 个未跟踪文件；提交链
`ceda39 → d288028 → bd04881 → dffd5b9 → 889a170`，未 push、未建 PR。

**下一节（§2aba）的具体目标已在本节定位清楚**：仓库缺的是
`centeredTildeD31_perron_error_identity`（`PerronCenteredContour.lean:1858`，对 `a b T` 一般）
在**论文实轴点** `b = 2 + perronEps N / 2`、`a = 0`、`T = N^{4 + perronEps N}` 处的实例化
（现有实例是 `:1945` 的 `b = 3`），配合
`centeredPerronPhi_eq_normalized_vertSeg`（`:1677`）把 §2aa 的留数侧缺口
`centeredPerronPhi_R1_o`（`PerronTypeIReduction.lean:1914`）拆成
"左侧竖线 + 两条水平段 + `tildeD31 − D31` 修正 + 留数多余项"四项，
再逐项判定哪些已是定理、哪些需要命名成 Prop。

---

## §2aba（`Goldbach/PerronTypeIReduction.lean:8141–8292`，commit `6825671`）：
## 中心核的围道移动引理，与 `centeredPerronPhi_R1_o` 沿论文矩形的二分

### 本节新增的声明

| 行号 | 声明 | 类型 |
| --- | --- | --- |
| 8172 | `set_option maxHeartbeats 800000` | 选项（仅作用于文件尾部本节） |
| 8178 | `centeredD31Phi_vertSeg_shift` | 定理，**零 side condition** |
| 8187 | `centeredPerronPhi_sub_eq_horiz` | 定理，仅需 `a ≠ 0`、`b ≠ 0` |
| 8199 | `perronEps_eq_logN` | 引理 |
| 8205 | `one_lt_logN_of_three_le` | 引理 |
| 8212 | `perronEps_pos_of_logN_gt_one` | 引理 |
| 8220 | `centeredPerronAlt_sub_c3_eq_horiz` | 定理，仅需 `3 ≤ N` |
| 8237 | `centeredPerronPhi_c3_R1_o` | **命名缺口 A**（Prop） |
| 8244 | `centeredPaperHoriz_o` | **命名缺口 B**（Prop） |
| 8256 | `centeredPerronPhi_R1_o_of_c3_and_horiz` | 归约定理 |
| 8287 | `Vmin_31_perron_of_paper_shift` | 归约定理 ⟹ 公理语句 |

> **与上一节末尾预告的拆法的差别（如实记录）**：§2aaza 预告的是四分项
> "`tildeD31 − D31` 修正 + 竖线 + 水平段 + 留数多余项"（走
> `centeredTildeD31_perron_error_identity`）。实际构造时选了更短的一步：
> 中心核 `s ↦ D31 N s * centeredResiduePhiExt N s` 本身就是整函数，
> 所以先做**不含 `tilde` 修正**的纯移动 `3 → 2+ε'`，把 `D31` 与 `tildeD31` 的差异推到 §2abb。
> 两种拆法都成立；本节只记录实际实现的那一条，并明确它产生的缺口 B
> （`D31`、`3 → 2+ε'`）**不等于**仓库已有水平段定理覆盖的对象
> （`tildeD31`、`0 → 2+ε'`）——见下文"关于缺口 B 的如实说明"。

### 为什么这是"缺失的围道移动引理"

§2aa 之后，`Vmin_31_perron_axiom` 的 Perron 侧只剩一条解析义务
`centeredPerronPhi_R1_o`（`:1914`）：

```
centeredPerronAlt N = R1 N + o(N / logN N),
centeredPerronAlt N = centeredPerronPhi N (2 + perronEps N / 2) (N^{4 + perronEps N})
```

而本文件此前**完全没有**关于 `centeredPerronPhi` 随实轴点移动的陈述：
`PerronCenteredContour.lean:1858 centeredTildeD31_perron_error_identity` 移动的是差
`tildeD31 − D31`，其在 `:1945` 的实例用的是 `b = 3` 而不是论文实轴 `2 + ε'`。

`centeredD31Phi_vertSeg_shift` 补上这块，且是最干净的形状：因为
`centeredResiduePhiExt` 是**已去留数**的核，被积函数
`s ↦ D31 N s * centeredResiduePhiExt N s` 是整函数
（`rectBoundary_D31_centeredPhi_eq_zero`），所以配合一般化的
`vertSeg_shift`（`PerronD31.lean:3282`）得到的移动恒等式**没有任何 side condition**——
不限制高度、不限制实轴点，也不需要零点分布/无零点区域假设。
`centeredPerronPhi_sub_eq_horiz` 除以 `2πi`，说出实质结论：
**中心 Perron 积分与实轴点无关，只差矩形上下两条水平段**；
`centeredPerronAlt_sub_c3_eq_horiz` 在仓库自己的 `c = 3` 与论文的 `c = 2 + ε'`
（`paperAbscissa_eq_repo` 已证明这就是论文的 `c = 2 + ε'`）之间完成实例化。

由此 §2aa 的缺口被严格二分为两条具名义务：

* **缺口 A** `centeredPerronPhi_c3_R1_o`：
  `centeredPerronPhi N 3 (N^{4+ε}) = R1 N + o(N / logN N)`——**留在仓库 `c = 3` 线上**的留数侧缺口；
* **缺口 B** `centeredPaperHoriz_o`：论文矩形
  `3 → 2 + perronEps N / 2`、高度 `±N^{4+perronEps N}` 的上下水平段之和是 `o(N / logN N)`。

`centeredPerronPhi_R1_o_of_c3_and_horiz` 是三角不等式的装配（`squeeze_zero_norm'` +
`norm_add_le`），再复合 §2aa 的 `Vmin_31_of_centeredPerronPhi_R1`（其第二个输入
`convD31_sub_major_eq_centeredAlt_o` 已是**无条件定理**，来自
`PerronCenteredTruncation.lean:430`）得到
`Vmin_31_perron_of_paper_shift`：**两条论文路线上的复分析义务 ⟹ `Vmin_31_perron_axiom` 的语句**。

### 与 §2aaw–§2aay 路线的重要差别（实测）

`Vmin_31_perron_of_paper_shift` 的 `#print axioms` 是
`[propext, Classical.choice, Quot.sound]`——**连 `pnt_effective` 都不用**。
对比 §2aax/§2aay 的两条路线
（`Vmin_31_perron_stmt_of_rhoSqLambda3SqShift_and_major`、
`Vmin_31_perron_stmt_of_diagCoeff_PL_and_major`）都带 `[pnt_effective, …]`，
因为它们的卷积侧识别要走 `convDiag` 的素数定理链。本节这条走的是
§2z/§2aa 的中心 Perron 链，其截断误差端是无条件定理。
也就是说：**沿论文 Appendix B 的中心 Perron 路线，公理的替代命题比 `convDiag` 路线更弱、更"纯复分析"。**

### 外部复验（未跟踪 `Check.lean` 现 32 条，全绿）

```
'…centeredD31Phi_vertSeg_shift'          depends on axioms: [propext, Classical.choice, Quot.sound]
'…centeredPerronPhi_sub_eq_horiz'        depends on axioms: [propext, Classical.choice, Quot.sound]
'…perronEps_eq_logN'                     depends on axioms: [propext, Classical.choice, Quot.sound]
'…one_lt_logN_of_three_le'               depends on axioms: [propext, Classical.choice, Quot.sound]
'…perronEps_pos_of_logN_gt_one'          depends on axioms: [propext, Classical.choice, Quot.sound]
'…centeredPerronAlt_sub_c3_eq_horiz'     depends on axioms: [propext, Classical.choice, Quot.sound]
'…centeredPerronPhi_R1_o_of_c3_and_horiz' depends on axioms: [propext, Classical.choice, Quot.sound]
'…Vmin_31_perron_of_paper_shift'         depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 关于缺口 B 的**如实**说明（不要误读）

`PerronCenteredHorizontal.lean` 里确实已经有无条件定理
`centeredHorizontal_general_positive_tendsto_div_NL`（:1709）与
`centeredHorizontal_general_negative_tendsto_div_NL`（:1727），
即 `‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) (±N^{4+ε}) 0 (2+ε')‖ / (N/logN N) → 0`。
但它们**不覆盖**本节的缺口 B：被积函数是 `tildeD31`（不是 `D31`），实轴区间是 `0 → 2+ε'`
（不是 `3 → 2+ε'`）。本节没有声称缺口 B 已由这两条定理推出；缺口 B 仍是 Prop。
这个差别正是 §2abb 的入口：把 `D31`/`3 → 2+ε'` 的水平段用
`centeredTildeD31_perron_error_identity`（对 `a b T` 一般）拆成
`tildeD31`/`0 → 2+ε'` 的水平段（已被 :1709/:1727 控制）
＋ `D31 − tildeD31` 修正 ＋ 留数项，再判定后两项是否已是定理
（候选：`centeredRhoResidue_o_of_NL`、`centeredNonR1_residue_o_of_NL`、
`centeredR1_sub_R1_o_of_NL`）。

### Lean 陷阱备忘（本节新增）

1. **多行 `rw [show X = Y from by tac]` 在 `PerronTypeIReduction.lean` 里解析失败**
   （`unexpected token ']]'; expected ']'`），同一文本在探针文件里通过。
   本节把这一处改成先
   `have hc3 : centeredPerronAlt N = centeredPerronPhi N (2 + perronEps N / 2) (↑N^(4+perronEps N)) := by simp only [centeredPerronAlt]`
   再 `rw [hc3]`，构建即通过。这与 §2aaz 合并时遇到的现象同类，
   **根因仍未隔离**（本节同时确认 `rw [show (1:ℝ)+… by norm_num]` 这种**单行**形式在同一文件里是正常的）。
2. `unfold centeredPerronAlt`（嵌套 sum/integral 定义）会触发
   `(deterministic) timeout at whnf … (200000 heartbeats)`；
   用 `simp only [centeredPerronAlt]` 代替，并加 `set_option maxHeartbeats 800000`。
3. 带隐式 `{a b T}` 的引理不能用尾随实参传 `T`，必须具名
   `(a := …) (b := …) (T := …)`。
4. `hB.add hA` 得到 `nhds (0 + 0)`，用 `by simpa using hB.add hA` 收尾。

### 验证状态（本轮结束时）

`lake build` → `Build completed successfully (8801 jobs)`；
`PerronTypeIReduction.lean` 共 8293 行，§2aba 区间（8141–8292）零 error 零 warning；
`Goldbach/*.lean` 中 `sorry` 仍只有 1 次命中（`Chapter19_ZeroResidual.lean:577` 文档字符串里的文件名）；
`Vmin_31_perron_axiom`（:644）、`Cmin_o_of_N`（:649）、`Vmin_11_o_of_NL`、`Vmin_21_o_of_NL`
（`Chapter20b_TypeITargets.lean:264,268` 与 `PerronTypeIReduction.lean:16,17`）、
`pnt_effective`（:206）、`siegel_walfisz`（:228）、`vinogradov_korobov_L_bound`（:47）全部原样在位；
`git status --porcelain` 仍只有约定的 4 个未跟踪文件；提交链
`… → 3004410 → 6825671`，未 push、未建 PR。

---

## §2abb（`Goldbach/PerronTypeIReduction.lean:8294–8419`）：
## 论文实轴处 `tildeD31 − D31` 围道恒等式的实例化（无条件），并说明 §2y 的零点带假设其实是定理

### 新增声明

| 行号 | 声明 | 性质 |
| --- | --- | --- |
| 8323 | `set_option maxHeartbeats 800000` | 选项 |
| 8329 | `paper_contour_conditions_eventually` | 引理，`∀ᶠ N in atTop`，无假设 |
| 8381 | `centeredTildeD31_perron_error_identity_paper_eventually` | **定理，无条件** |
| 8414 | `Vmin_31_of_d31_perronInversion_and_major_uncond` | 归约定理，§2y 假设由 3 条减为 2 条 |

### 做了什么

§2aba 移动的是**整**被积函数 `D31 · centeredResiduePhiExt`（因此无 side condition）。
论文 Appendix B 还需要另一种**不保持被积函数**的移动——越过极点 `s = 2, 1` 与零点
`ρ`、`1 + ρ`——即关于差 `tildeD31 − D31` 的恒等式。
仓库里 `PerronCenteredContour.lean:1858 centeredTildeD31_perron_error_identity` 对一般 `a b T`
成立，`:1945 centeredTildeD31_perron_error_identity_truncation_eventually`
**只在仓库自己的 `b = 3` 处实例化**；论文的 `b = 2 + ε'` 实例此前在整个档案里不存在
（这正是 §2aaza 末尾预告要补的那一块）。

`paper_contour_conditions_eventually` 补齐
`a = 0`、`b = 2 + perronEps N / 2`、`T = N^{4 + perronEps N}` 的四组严格不等式：
`2 < 2 + ε'` 与 `ρ.re, (1+ρ).re < 2 + ε'` 来自
`eventually_perronEps_pos` ＋ **定理** `zeta_zeros_critical_strip`；
高度方向 `|ρ.im|, |(1+ρ).im| < T` 来自 `horizontal_height_eventually` ＋
`centeredPerronHeight_ge_Nlog`（用 `2N ≤ N·logN N` 与 `N·logN N ≤ T` 得到严格性，
注意仅凭 `N ≤ T` 是**不够**的——`linarith` 需要 `0 < N` 与 `2N ≤ T` 才能把
`x ≤ N` 变成 `x < T`）。
于是 `centeredTildeD31_perron_error_identity_paper_eventually` 是一条**无条件**的
`∀ᶠ N in atTop` 陈述：不用 `pnt_effective`、不用 `siegel_walfisz`、
不用任何零点自由区域或 RH 型假设。

它的用处：§2aba 的缺口 B 是 `D31` 在 `3 → 2+ε'` 上的水平段，
而 `PerronCenteredHorizontal.lean:1709,1727`
（`centeredHorizontal_general_{positive,negative}_tendsto_div_NL`）
已经**无条件**给出 `tildeD31` 在 `0 → 2+ε'` 上的水平段是 `o(N / logN N)`。
本节恒等式正好是连接两者的桥（差 = 水平段之差 + 竖线之差 + 留数和）。
**本节没有声称这座桥已经走完**——它只交付桥墩，把装配留给 §2abc。

### §2y 的零点带假设（重要更正性发现）

`Vmin_31_of_d31_perronInversion_and_major`（`:1842`）把
`∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1` 当作第三条假设；
但 `zetaZeros = zetaZerosUpTo 20` 是盒子
`-1 ≤ Re ≤ 2, |Im| ≤ 20` 内的零点有限集（`Chapter18_PoleCancellation.lean:46,50`、
`ZetaZeros.lean:262`），而 `Chapter19_ZeroResidual.lean:582`
**已经证明**了 `zeta_zeros_critical_strip`（docstring 明写 "Proved (formerly an axiom)"）。
所以那条假设是可消除的，`Vmin_31_of_d31_perronInversion_and_major_uncond` 把它消掉，
§2y 路线现在只剩 `d31_perronInversion_o`、`majorArc_int_o` 两条 `o`-义务。
这条归约的 `#print axioms` 带 `pnt_effective`
（继承自 `tildeD31_phi_vertSegAsym_perronC_sub_R1_o_of_NL`），
仍**不如** §2aa/§2aba 的中心路线（后者只要 `propext/Classical.choice/Quot.sound`）。

### 文档陈旧处（本次一并记录，另开 commit 修文字）

`Chapter19_ZeroResidual.lean:692-693` 与 `Chapter20b_TypeITargets.lean:2478-2479`
的 docstring 仍称 `zeta_zeros_critical_strip` 是 "documented interface axiom"，
与同文件 `:580-582` 的 "Proved (formerly an axiom)" 自相矛盾。
这是**文字**问题（不影响 `#print axioms`：该定理确实不在 7 条 axiom 声明之列），
本轮把它改成"已由 `:582` 证明"，不改任何证明项。

### 外部复验（未跟踪 `Check.lean` 现 35 条，全绿）

```
'…paper_contour_conditions_eventually'                 depends on axioms: [propext, Classical.choice, Quot.sound]
'…centeredTildeD31_perron_error_identity_paper_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
'…Vmin_31_of_d31_perronInversion_and_major_uncond'     depends on axioms: [pnt_effective, propext, Classical.choice, Quot.sound]
```

### Lean 陷阱备忘（本节新增）

1. `zeta_zeros_critical_strip ρ hρ` 在 `refine ⟨…⟩` 的**后**一个 `have` 里定义时，
   前面的 `by linarith` 看不到它；必须先 `have` 再进 `refine`。
2. `(1 + ρ).re` 不会被 `linarith` 自动展开成 `1 + ρ.re`，
   要 `have hre : (1 + ρ).re = 1 + ρ.re := by simp [Complex.add_re, Complex.one_re]` 再 `rw [hre]`。
3. `(2 : ℂ).re` / `(2 : ℂ).im` 同理：`linarith` 前需
   `have h2re : (2 : ℂ).re = (2 : ℝ) := by norm_num`（`change` 只能处理可定义相等的形状）。
4. 证明失败时 `#print axioms` 会显示 `sorryAx`——这是**未完成证明的产物**，
   不代表文件里写了 `sorry`；判据是同时要求"零 error"再看依赖集。

### 验证状态（本轮结束时）

`lake build` → `Build completed successfully (8801 jobs)`；
`PerronTypeIReduction.lean` 共 8420 行，§2abb 区间（8294–8419）零 error 零 warning；
`Goldbach/*.lean` 中 `sorry` 仍只有 1 次命中（`Chapter19_ZeroResidual.lean:577` 文档字符串里的文件名）；
`^axiom Name :` 形式的公理声明共 9 处 / 7 个名字，全部原样在位
（`Vmin_31_perron_axiom`:644、`Cmin_o_of_N`:649、
`Vmin_11_o_of_NL`/`Vmin_21_o_of_NL` 在 `Chapter20b_TypeITargets.lean:264,268` 与
`PerronTypeIReduction.lean:16,17`、`vinogradov_korobov_L_bound`:47、
`pnt_effective`:206、`siegel_walfisz`:228）；
`git status --porcelain` 仍只有约定的 4 个未跟踪文件；未 push、未建 PR。
## §2abc（`PerronTypeIReduction.lean:8420–8689`）：论文矩形的 model 侧是定理，Perron 缺口压成**一条**竖线误差义务

### 本节做了什么

沿 Goldbach.txt 论文 Appendix B 的围道（矩形 `c = 2 + ε'`，高 `T = N^{4 + perronEps N}`）把 §2aa 的唯一
Perron 缺口 `centeredPerronPhi_R1_o` 重写。与 §2aba 的"缺口 A + 缺口 B"二分不同，本节改走
**与模型函数 `tildeD31` 比较**这条路线，结果是缺口只剩一条。

新增声明（全部在 `Goldbach.TypeIReduction` 命名空间内）：

辅助引理 8 条：

* `norm_two_pi_mul_I : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi`
* `two_pi_I_ne_zero : (2 * Real.pi * Complex.I : ℂ) ≠ 0`
* `norm_one_div_two_pi_I_le_one : ‖1 / (2 * Real.pi * Complex.I : ℂ)‖ ≤ 1`
* `norm_mul_one_div_two_pi_I_le : ∀ z, ‖(1/2πi) * z‖ ≤ ‖z‖`
* `one_div_two_pi_I_mul_two_pi_I` / `one_div_two_pi_I_mul`：`1/(2πi)` 与 `2πi` 相消
* `div_N_logN_nonneg : ∀ N, 0 ≤ (N : ℝ) / logN N`（**逐点**成立，含 `N = 0, 1` 的 `x/0 = 0` 约定）
* `norm_add_sub_le : ‖a + b − c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖`

具名对象 6 个：

* `paperModelVert0 N`：模型 `tildeD31` 在中线 `Re s = 0` 上的归一化竖线积分
* `paperModelHoriz N h`：模型在高度 `h`、从 `0` 到 `2 + perronEps N / 2` 的归一化水平段
* `paperModelResidues N`：`(centeredExplicitResidue N + centeredRhoResidue N) + (centeredR1 N − R1 N)`
* `centeredPerronTildePaper N`：模型在**论文实轴** `c = 2 + perronEps N / 2`、高度 `T` 处的 Perron 积分
* `centeredPerronErrorPaper N`：论文竖线上两个归一化竖线积分之差（`D31` 项减 `tildeD31` 项）
* `centeredErrorPaperVert_o : Prop`：`‖centeredPerronErrorPaper N‖ / (N / logN N) → 0`

定理 3 条：

1. `centeredPerronTildePaper_R1_o`（**定理，无新公理**）：
   `‖centeredPerronTildePaper N − R1 N‖ / (N / logN N) → 0`。
   装配链条 = §2abb 的 `paper_contour_conditions_eventually` 供四组 side condition，
   `centeredTildeD31_phi_vertSeg_shift`（`PerronCenteredContour.lean:1611`）做跨极点的围道移动，
   再分别 squeeze 四项：
   `centeredVertical_left_truncation_tendsto_div_NL`（:1563，中线 `Re s = 0`）、
   `centeredHorizontal_general_positive_tendsto_div_NL` / `…_negative_…`
   （`PerronCenteredHorizontal.lean:1709,1727`，`0 → 2 + ε'` 两条水平段）、
   `centeredNonR1_residue_o_of_NL`（:178）+ `centeredR1_sub_R1_o_of_NL`
   （`PerronCenteredR1.lean:1253`）给留数部分。
   归一化因子 `1/(2πi)` 用 `norm_mul_one_div_two_pi_I_le` 吸收（`‖1/2πi‖ = 1/2π ≤ 1`）。
2. `centeredPerronPhi_R1_o_of_errorPaperVert`：
   `centeredErrorPaperVert_o → centeredPerronPhi_R1_o`。
   只用 `centeredPerronPhi_eq_normalized_vertSeg`（`PerronCenteredContour.lean:1678`）把
   `centeredPerronAlt N` 写成归一化竖线积分，再做一次 `ring` 拆分 + 三角不等式。
3. `Vmin_31_perron_of_errorPaperVert`：
   `centeredErrorPaperVert_o →`（`Vmin_31_perron_axiom` 的**结论**）。
   与 §2aa 的 `Vmin_31_of_centeredPerronPhi_R1` 复合；后者的另一输入
   `convD31_sub_major_eq_centeredAlt_o` 本身已是无条件定理。

### 结构性结论（重要）

`Vmin_31_perron_axiom` 的结论现在**不依赖该公理**地从一条具名义务
`centeredErrorPaperVert_o` 推出（实测依赖集里既没有 `Vmin_31_perron_axiom` 也没有 `sorryAx`）。
换言之：论文 Appendix B 的整条围道，除了"D31 与其模型 tildeD31 在论文竖线上的差"这一项，
**其余全部已在仓库中被证明**。这一项正是论文里需要 `L`-函数
（Vinogradov–Korobov 型）输入的地方。

与 §2aba 的取舍（两条路线并存，各有代价）：

| 路线 | 剩余具名义务 | 额外文献公理 |
| --- | --- | --- |
| §2aba `Vmin_31_perron_of_paper_shift` | 2（缺口 A + 缺口 B） | 无（`propext/Classical.choice/Quot.sound`） |
| §2abc `Vmin_31_perron_of_errorPaperVert` | 1（`centeredErrorPaperVert_o`） | `pnt_effective`（继承自 model 侧估计） |

### 如实说明：本节没有做的事

1. 缺口 `centeredErrorPaperVert_o` 写成**两个归一化竖线积分之差**。论文把它写成单个积分
   `∫_{(c)} (D31 N s − tildeD31 N s) · centeredResiduePhiExt N s`。
   两者要相等需要 `vertSeg` 的线性性（`PerronD31.lean:4115 vertSeg_add` 需要两个被积函数在
   `(-T)..T` 上 `IntervalIntegrable`）。仓库里 `differentiable_D31_centeredPhi`
   （`PerronCenteredContour.lean:1683`）给 `D31` 侧、`centeredTildeD31_phi_edge_integrable`
   （:1697）在矩形 side condition 下给 `tildeD31` 侧，因此这条转换是可以做的，
   但**本节没有做**，不能声称已得到论文的原形。
2. `centeredPerronTildePaper_R1_o` 依赖 `pnt_effective`（来自 model 侧的竖线/水平段估计），
   所以 §2abc 不是"纯围道"结果；它没有引入任何新公理，但也没有把文献公理消掉。
3. `centeredErrorPaperVert_o` 本身仍未被证明；`Vmin_31_perron_axiom`、`Cmin_o_of_N`、
   `Vmin_11_o_of_NL`、`Vmin_21_o_of_NL`、`pnt_effective`、`siegel_walfisz`、
   `vinogradov_korobov_L_bound` 全部原样保留，语句未改。

### Lean 陷阱备忘（本节新增）

1. **合并前逐名 grep 是硬要求**：`norm_two_pi_I` 在 `PerronTypeIReduction.lean:6777`
   已存在（拼写为 `‖(2 * (Real.pi : ℂ) * Complex.I : ℂ)‖`），探针在独立命名空间里编译通过，
   合进主命名空间立刻 `has already been declared`。上一轮的 grep 命中 2 次被我当成噪声放过，
   这是流程漏洞：命中数非 0 一律改名（本节改为 `norm_two_pi_mul_I`）。
2. `rw [Nat.cast_one, show logN 1 = (0 : ℝ) from by simp [logN]]` 在 PTIR 里报
   `unexpected token ']]'; expected ']'`，同一行在探针文件里却通过——与 §2aba 记录过的
   `rw [show … from by …]` 解析问题同源（根因仍未隔离）。改 `have` + `rw` 即可。
3. `simp only [mul_add, mul_sub, ← mul_assoc, hz1, one_mul]` 后接 `ring` **不能**消掉
   `(1/2πi) * (2πi) * Res`：`ring` 会把 `⁻¹` 项展开成原子乘积 `↑π * I * (↑π)⁻¹ * I⁻¹ * Res`，
   于是预设的重写引理不再匹配。正确做法：先给一条显式引理
   `one_div_two_pi_I_mul z : (1/2πi) * ((2πi) * z) = z`，用 `rw [hshift, mul_add, mul_sub, mul_add,
   one_div_two_pi_I_mul]`，收尾用 `abel`（只处理加法重组，不再碰除法原子）。
4. 当前 Mathlib **没有** `Complex.norm_eq_abs`；实数嵌入的范数用 `norm_real`，
   实数本身用 `Real.norm_eq_abs` + `abs_of_nonneg`，`‖(2 : ℂ)‖ = 2` 用 `norm_num`。
5. `perronEps_nonneg` 不存在，而且**对 `N = 2` 是假的**：
   `perronEps N = Real.log (logN N) * (logN N)^{3/4} / (logN N)^{3/4}`，当 `0 < logN N < 1`
   （即 `1 < N < e` 的整数 `N = 2`）时 `Real.log (logN N) < 0`。
   需要 `2 + perronEps N / 2 ≠ 0` 时用 `eventually_perronEps_pos`（`PerronD31.lean:7410`）
   放进 `filter_upwards`，不要在逐点意义下声明正性。
6. `Filter.Tendsto.squeeze_zero` 版本要的是**逐点全局**假设 `∀ t, 0 ≤ f t` / `∀ t, f t ≤ g t`，
   不是 `∀ᶠ`；`∀ᶠ` 场景用 `squeeze_zero_norm'`（本节全程用它，
   配套 `Real.norm_eq_abs + abs_of_nonneg (div_nonneg (norm_nonneg _) hd)` 处理外层范数）。
7. 本仓库/当前 Mathlib 里 `add_le_add_right (norm_add_le a b) ‖c‖` 得到的是
   `‖c‖ + ‖a + b‖ ≤ ‖c‖ + (‖a‖ + ‖b‖)`（加法交换被归一化过），
   与手写的 `‖a + b‖ + ‖c‖ ≤ …` 不匹配；`norm_add_sub_le` 改为三条事实 + `linarith`。

### 验证状态（实测）

* `PerronTypeIReduction.lean` 现 **8690** 行，§2abc 区间 **8420–8689**。
* `lake build`：**Build completed successfully (8801 jobs)**。
* 单文件 `lake env lean Goldbach/PerronTypeIReduction.lean`：exit 0，0 error。
* 外部复验 `lake env lean Check.lean`（未跟踪 harness）：exit 0，
  **43** 条 `#print axioms` 全部产出，无 error。本节 4 条：
  ```
  norm_two_pi_mul_I                          [propext, Classical.choice, Quot.sound]
  centeredPerronTildePaper_R1_o              [pnt_effective, propext, Classical.choice, Quot.sound]
  centeredPerronPhi_R1_o_of_errorPaperVert   [pnt_effective, propext, Classical.choice, Quot.sound]
  Vmin_31_perron_of_errorPaperVert           [pnt_effective, propext, Classical.choice, Quot.sound]
  ```
  四条依赖集里都没有 `sorryAx`，也都没有 `Vmin_31_perron_axiom`。
* `grep -rn "sorry" Goldbach/*.lean`：全仓库仅 **1** 处命中，且是
  `Chapter19_ZeroResidual.lean:577` 文档字符串里提到的文件名
  `NOTE_zero_sorry_interface.md`，不是证明项 —— 证明项中 `sorry` 为 **0**。
* 公理声明未动：`grep -rn "^axiom"` 在 5 个文件里共 9 条声明、7 个唯一名字
  （`Vmin_31_perron_axiom` `Chapter19_ZeroResidual.lean:644`、`Cmin_o_of_N`:649、
  `Vmin_11_o_of_NL`/`Vmin_21_o_of_NL` `Chapter20b_TypeITargets.lean:264,268` 与
  `PerronTypeIReduction.lean:16,17`、`vinogradov_korobov_L_bound`:47、
  `pnt_effective`:206、`siegel_walfisz`:228），语句逐字保留。
* 提交：代码 `5f435ec`（imzhou / imzhou@users.noreply.github.com）；
  `git status --porcelain` 仍只有约定的 4 个未跟踪文件；未 push、未建 PR。


## §2abd（`PerronTypeIReduction.lean:8690–8822`）：把唯一剩余的 Perron 义务写成**论文自己的单积分**

### 本节做了什么

§2abc 把缺口写成"两个归一化竖线积分之差"。Goldbach.txt 论文 Appendix B 写的是**一个**积分
`∫_{(c)} (D31 − tildeD31) · Φ`。本节把这两种写法之间的等价性**证明**出来（而不是断言），
因此 §2abc 审计里"如实说明"第 1 条现在被消除。

新增声明（`Goldbach.TypeIReduction` 命名空间）：

* `continuous_verticalSeg_map (a) : Continuous (fun t : ℝ => (a : ℂ) + t * I)`
* `vertSeg_neg`：`vertSeg (fun s => −f s) a T = −vertSeg f a T`
  ——**不需要可积假设**：`intervalIntegral.integral_neg` 本身无条件（不可积时两边 Bochner
  积分都是 `0`）。
* `vertSeg_sub`：`vertSeg (fun s => f s − g s) a T = vertSeg f a T − vertSeg g a T`，
  由 `vertSeg_add`（`PerronD31.lean:4115`）+ `vertSeg_neg` + `sub_eq_add_neg` 得到，
  需要两侧 `IntervalIntegrable`。
* `d31_phi_vert_integrable (N) (f) (hf : Continuous f) (a T)`：`f · centeredResiduePhiExt N`
  沿**任意**竖线可积 —— 输入只有 `differentiable_centeredResiduePhiExt` 与连续性，
  故 `D31` 侧（`differentiable_D31`）**无条件**成立。
* `tilde_phi_paperVert_integrable (N) (b T)`：`tildeD31 · Φ` 沿论文竖线可积，
  取 `centeredTildeD31_phi_edge_integrable`（`PerronCenteredContour.lean:1694`）四个合取里的
  **第三个**（右边缘 `b`）。
* `centeredPerronErrorPaperSingle N`：论文形式的单积分
  `(1/2πi) · vertSeg (fun s => (D31 N s − tildeD31 N s) * Φ N s) (2 + ε') (N^{4+perronEps N})`
* `centeredErrorPaperVertSingle_o : Prop`：上面那个单积分 `‖·‖ = o(N / logN N)`
* `centeredPerronErrorPaper_eq_single`（逐 `N`）/ `centeredErrorPaperVert_o_eq_eventually`（`∀ᶠ`，
  在商掉 `N / logN N` 并取范数之后的 `=ᶠ`）
* `centeredErrorPaperVert_o_of_single` / `centeredErrorPaperVertSingle_o_of`：两种缺口写法**互相推出**
* `Vmin_31_perron_of_errorPaperVert_single`：论文形状的单一义务单独推出
  `Vmin_31_perron_axiom` 的**结论**

### 结构性结论

`centeredPerronErrorPaper_eq_single` 的依赖集实测只有
`[propext, Classical.choice, Quot.sound]` —— **不含任何文献公理**。也就是说"差写成单积分"
这一步纯粹是围道记账；`pnt_effective` 只从 §2abc 的 model 侧估计传进来，
不是从这里的重写传进来的。

至此论文 Appendix B 的围道在仓库里的状态是：
model 侧 = 定理（§2abc），差与单积分的恒等 = 定理（§2abd），
唯一未证明的解析内容 = `centeredErrorPaperVertSingle_o`
（即 `D31 − tildeD31` 在论文竖线上 `o(N / logN N)`）——这正是需要
`L`-函数 / Vinogradov–Korobov 型输入的那一项。

### 如实说明：本节没有做的事

1. `centeredErrorPaperVertSingle_o` 仍未被证明；`Vmin_31_perron_axiom`、`Cmin_o_of_N`、
   `Vmin_11_o_of_NL`、`Vmin_21_o_of_NL`、`pnt_effective`、`siegel_walfisz`、
   `vinogradov_korobov_L_bound` 语句逐字保留、未使用其中任何一条来"绕过"缺口。
2. `vertSeg_neg` 去掉可积假设是因为 Mathlib 的 `integral_neg` 无条件；
   但 `vertSeg_sub` 仍需两条可积性，所以 `tilde` 侧的 side condition 并没有消失——
   它只是被搬到 `centeredPerronErrorPaper_eq_single` 的假设里。
3. 与论文的残余差距：论文把这条估计写成沿 `Re s = c` 的**无穷**竖线积分，
   本仓库目前是截断到 `T = N^{4 + perronEps N}`（`vertSeg`）。截断误差在 §2aa 线里
   由 `centeredVertical_*_truncation_*` 一类结果处理，但**"截断 → 无穷"这一步本节没做**。

### Lean 陷阱备忘（本节新增）

1. **探针必须 `open MeasureTheory`**：`IntervalIntegrable f volume a b` 里裸写 `volume`
   而该名字未 open 时，Lean 会把它当作 **auto-bound implicit** 塞进定理签名，于是上下文里出现
   `volume : Measure ℝ`，与 `MeasureTheory.volume` 不匹配，报错表现为
   "Application type mismatch: hf has type … volume … but MeasureTheory.volume is expected"，
   而在 `have (x : …)` 里才暴露成 "Unknown identifier `volume`"。PTIR 第 38 行已 open，
   独立探针必须自己加。
2. **`And` 右结合 → 合取索引容易数错**：`A ∧ B ∧ C ∧ D` 的第三项是 `.2.2.1`，
   第四项才是 `.2.2.2`。`centeredTildeD31_phi_edge_integrable` 四个合取是
   （下边、上边、**右边缘 `b`**、左边缘 `a`），要论文竖线必须取 `.2.2.1`。
3. **显式命名的隐式参数**：`centeredTildeD31_phi_edge_integrable (N : ℕ) {a b T : ℝ}` 的
   `a b T` 是隐式，靠 side condition 反推时会被解成 `b := 0`（因为 `h2` 左侧的 `0` 先进入
   求解）。传 `(a := (0 : ℝ)) (b := b) (T := T)` 明确给出。
4. 未使用的假设会被 linter 报 `Variable name \`hf\` is not explicitly referenced`；
   若该假设确实多余（如本节的 `vertSeg_neg`），**删掉它**比改名 `_hf` 更诚实。
5. `rw [← vertSeg_sub _ _ _ hd ht]` 少写一个 `_` 会把 `hd` 顶到第 4 个位置 `a T : ℝ` 上，
   报错信息是 "expected to have type ℝ"——数参数个数比猜错误更快。

### 验证状态（实测）

* `PerronTypeIReduction.lean` 现 **8825** 行，§2abd 区间 **8690–8822**。
* 探针 `lake env lean /tmp/Check_abd.lean`：exit 0，0 error，0 warning（除仓库本地改动提示）。
* 单文件 `lake env lean Goldbach/PerronTypeIReduction.lean`：exit 0，0 error，§2abd 区间 0 warning。
* `lake build`：**Build completed successfully (8801 jobs)**。
* 外部复验 `lake env lean Check.lean`：exit 0，**50** 条 `#print axioms` 全部产出，
  本节 7 条依赖集为
  ```
  vertSeg_neg                            [propext, Classical.choice, Quot.sound]
  vertSeg_sub                            [propext, Classical.choice, Quot.sound]
  centeredPerronErrorPaper_eq_single     [propext, Classical.choice, Quot.sound]
  centeredErrorPaperVert_o_eq_eventually [propext, Classical.choice, Quot.sound]
  centeredErrorPaperVert_o_of_single     [propext, Classical.choice, Quot.sound]
  centeredErrorPaperVertSingle_o_of      [propext, Classical.choice, Quot.sound]
  Vmin_31_perron_of_errorPaperVert_single [pnt_effective, propext, Classical.choice, Quot.sound]
  ```
  无 `sorryAx`、无 `Vmin_31_perron_axiom`。
* `grep -rn "sorry" Goldbach/*.lean` 仍为 **1** 处（文档字符串里的文件名
  `NOTE_zero_sorry_interface.md`）；`grep -rn "^axiom"` 仍是 9 条声明 / 7 个唯一名字。
* 提交：代码 `574da0f`；`git status --porcelain` 仅约定的 4 个未跟踪文件；未 push、未建 PR。

## §2abe（`PerronTypeIReduction.lean:8825–8920`）：Appendix B 的 Perron 路线**不引入新假设**——smooth 层推出 Perron 缺口

### 本节做了什么

§2abc/§2abd 把整条围道压成一条具名义务 `centeredErrorPaperVertSingle_o`。同时
`Goldbach/Chapter19c_V31Difference.lean` 早已在 **k-系数域**里压过同一个目标：

* `V31_sub_R1_eq_pole_add_smooth`（:47，论文 (18.4b) 记账）：
  `V31 − R1 = Σ_k κ(k)·ε^{pole}_{N+k} + Σ_k κ(k)·smoothDiffCoeff_{N+k}`
* `hpole`（:839）：**pole 层无条件是 `o(N/L)`**（论文 L2452–L2468 表格，六个 `poleEi` 相加）
* `Vmin_31_of_smooth`（:881）：只剩 smooth 层

本节把两条路线**接上**：

* `norm_add_three_le : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖`
* `centeredPerronErrorPaper_eq_paperPhi_sub_tilde`：论文竖线上的误差恰为
  `centeredPerronPhi N (2 + ε') T − centeredPerronTildePaper N`
  （用 `centeredPerronPhi_eq_normalized_vertSeg` 反向重写）
* `smoothLayerSum_o : Prop`：`κ`-加权的 smooth 层和 `= o(N / logN N)`（照抄
  `Vmin_31_of_smooth` 的假设形状，给它一个名字）
* `centeredErrorPaperVert_o_of_smooth`：**smooth 层 ⟹ §2abc 的 Perron 义务**。
  三条三角不等式：`centeredPerronPhi = V31 + o`
  （`centeredPerronPhi_truncation_endpoint_paper_tendsto`，`PerronCenteredTruncation.lean:430`，
  即 Appendix B.3 的端点/截断误差）、`V31 − R1 = o`（由 `Vmin_31_of_smooth`）、
  `R1 − centeredPerronTildePaper = o`（§2abc 的 `centeredPerronTildePaper_R1_o`）。
* `centeredErrorPaperVertSingle_o_of_smooth`：同上但用 §2abd 的单积分形状
* `Vmin_31_perron_of_smooth_route`：smooth 层 ⟹ `Vmin_31_perron_axiom` **逐字结论**

两个"免费"细节值得记录：`logN N` 按定义就是 `Real.log (N : ℝ)`（`Definitions.lean:25`），
所以 B.3 定理的分母与公理的分母**无需搬运**；`V31 N` 按定义就是
`VminComp (majorArcs N) N 3 1`（`Chapter16_LaplaceMellin.lean:26`），所以 `simpa [V31]` 即可。

### 结构性结论（本节真正的收获）

**Appendix B 的围道部分被证明是"冗余"的**：它不是第二个待证事实，
而是 k-域缺口的另一种写法。仓库里 `Vmin_31_perron_axiom` 的结论现在有三条独立入口，
全部只依赖 `[pnt_effective, propext, Classical.choice, Quot.sound]`：

| 入口 | 剩余具名义务 |
| --- | --- |
| §2aba `Vmin_31_perron_of_paper_shift` | 缺口 A + 缺口 B（围道侧，2 条） |
| §2abc/§2abd `Vmin_31_perron_of_errorPaperVert(_single)` | `centeredErrorPaperVertSingle_o`（围道侧，1 条） |
| §2abe `Vmin_31_perron_of_smooth_route` | `smoothLayerSum_o`（k-域，1 条，且已被上面第一条蕴含其成立） |

### 如实说明：本节没有做的事 / 仓库现状调查（负面结果同样重要）

为写本节做了一次全仓库调查，结论如下：

1. **不存在任何 `‖D31 N s − tildeD31 N s‖` 的点式 / sup 估计**。差函数只出现在围道恒等式里
   （`D31_sub_tildeD31_phi_residue` `PerronD31.lean:1279`、
   `D31_sub_tildeD31_phi_full_residue` :3228、`centeredD31_sub_tildeD31_residue`
   `PerronCenteredContour.lean:1798`、`centeredTildeD31_sub_D31_phi_vertSeg_shift` :1832）。
2. **所有 `*_tendsto_div_NL` 型竖直/水平估计都是对 `tildeD31` 而非 `D31`**；
   差的水平段有界（`PerronCoefficientWeightedResidue.lean:1120,1158`）但那是各自极限的三角不等式，
   不含抵消。`D31` 在 `vertSeg` 下只出现在等式或 `T → ∞` 极限里。
3. `vinogradov_korobov_L_bound` 只被 `Chapter9b_CharAbel.lean:122` 与
   `Chapter9g_CleanVK.lean:200` 引用，下游到 `psi_chi_pointwise` / `Tchi_clean` /
   `Chapter12n_VminMajor.lean:2785`；**没有任何一条流向 `D31 − tildeD31`**，
   仓库里也没有 `ζ'/ζ` 的界。所以围道侧缺口并不是"缺 VK"，而是缺 Prop 18.4b 的
   strict-remainder 字典（`smoothDiffCoeff`，`Chapter19c_V31Difference.lean:31` 无任何上界）。
4. 现成的同类具名缺口（都是未证 Prop）：`modelLineReplace_o`（PTIR:6736）、
   `genuineHSeg_o`（:6725）、`vlineL1Gap_o`（:6978，唯一真正"点式差的 L¹"对象）、
   `d31ModelDiff_o`（:2488）。
5. 有用的既有资产（未来若走真估计）：`D31_norm_le_of_two_le_re`
   （`PerronCenteredContour.lean:1625`：`2 ≤ re s → ‖D31 N s‖ ≤ 64 (log N)^4`，覆盖论文实轴）
   与 `D31_norm_le_of_zero_le_re`（`PerronCoefficientWeightedResidue.lean:548`，覆盖 `Re s = 0`）。
   注意 `perronC N = 2 + log(logN N)/logN N` 与本文的 `2 + perronEps N / 2` 是两个不同实轴。
6. `smoothLayerSum_o` 仍未被证明；`Vmin_31_perron_axiom` 与其余 6 条公理语句逐字保留，
   本节的 `#print axioms` 依赖集里没有它们任何一条（除继承来的 `pnt_effective`）。

### Lean 陷阱备忘（本节新增）

1. `add_le_add_right (norm_add_le a b) ‖c‖` 依旧被规范化成 `‖c‖ + ‖a + b‖ ≤ …`
   （§2abc 记录过，本节再次命中）；`norm_add_three_le` 用两条事实 + `linarith`。
2. `centeredPerronPhi_eq_normalized_vertSeg` 反向重写后目标已闭合，多写 `ring` 报
   `No goals to be solved`。
3. `squeeze_zero_norm'` 的第二个参数若来自 `(h1.add h2).add h3`，其类型是
   `Tendsto … (nhds (0 + 0 + 0))`，与期望的 `nhds 0` 不统一 → 包一层
   `(by simpa using …)`。
4. 具名 Prop（如 `smoothLayerSum_o`）传给形状相同但书写不同的假设时，
   `by simpa using h` 在 `Prop` 别名处会失败；先 `unfold smoothLayerSum_o at h` 再直接传。

### 验证状态（实测）

* `PerronTypeIReduction.lean` 现 **8922** 行，§2abe 区间 **8825–8920**。
* 探针 `lake env lean /tmp/Check_abe.lean`：exit 0，0 error，0 warning。
* `lake build`：**Build completed successfully (8801 jobs)**。
* 外部复验 `lake env lean Check.lean`：exit 0，**55** 条 `#print axioms` 全部产出；
  整份日志里 `sorryAx` 出现 **0** 次、`Vmin_31_perron_axiom` 出现 **0** 次。
  本节 5 条：
  ```
  norm_add_three_le                          [propext, Classical.choice, Quot.sound]
  centeredPerronErrorPaper_eq_paperPhi_sub_tilde [propext, Classical.choice, Quot.sound]
  centeredErrorPaperVert_o_of_smooth         [pnt_effective, propext, Classical.choice, Quot.sound]
  centeredErrorPaperVertSingle_o_of_smooth   [pnt_effective, propext, Classical.choice, Quot.sound]
  Vmin_31_perron_of_smooth_route             [pnt_effective, propext, Classical.choice, Quot.sound]
  ```
* `grep -rn "sorry" Goldbach/*.lean` 仍 1 处（文档字符串文件名）。
* 提交：代码 `7a9b722`；未 push、未建 PR；`git status --porcelain` 仅约定 4 个未跟踪文件。

---

## §2abf（`PerronTypeIReduction.lean:8924–9014`）：围道缺口与系数缺口被证明**等价**；最终定理拿到单假设变体

### 本节做了什么

§2abe 只证了单向（smooth 层 ⟹ 围道缺口）。本节补反向，于是三条"还差什么"的写法
被证明是**同一个命题**，而不只是互相蕴含：

* `smoothLayer_o_of_errorPaperVert`：`centeredErrorPaperVert_o → smoothLayer_o`。
  链条 = §2abc `centeredPerronPhi_R1_o_of_errorPaperVert` →
  §2aa `Vmin_31_of_centeredPerronPhi_R1`（其另一输入 `convD31_sub_major_eq_centeredAlt_o` 是定理）→
  §2bb `smoothLayer_of_Vmin_31_perron_stmt`。
* `Vmin_31_perron_stmt_iff_smoothLayer_o`：公理**语句** ⟺ 光滑层缺口（两个方向都是定理）。
* `centeredErrorPaperVert_o_iff_smoothLayer_o`、
  `centeredErrorPaperVertSingle_o_iff_smoothLayer_o`：围道侧（两种书写）⟺ k-域侧。
* `centeredErrorPaperVert_o_iff_errorPaperVertSingle`：§2abc 的"两积分之差"与 §2abd 的
  "论文单积分"互为等价（§2abd 只给过两个方向的分开定理，这里合成 `↔`）。
* 下游定理的单假设变体（各以 `smoothLayerSum_o` 为唯一假设）：
  `Vmin_31_target_of_smooth`（Thm 19.6）、`Vmin_target_of_smooth`（Thm 21.1）、
  `Vmin_div_log_tendsto_of_smooth`、`constant_fraction_Vmin_of_smooth`（Thm 21.7）、
  `fluctuation_bound_of_smooth`（Prop 17.10）。
  与 §2rr 的 `_of_named_gaps` 变体相比，假设从 2 条（`contourShift_o` + `v31MajorArc_o`）
  降到 1 条，且这 1 条是论文自己命名的那个余项界。

### 顺带发现并如实记录的仓库事实

1. **§2abe 的 `smoothLayerSum_o`（:8866）与 §2bb 的 `smoothLayer_o`（:1926）是逐字相同的命题** ——
   我在 §2abe 重复命名了同一条缺口。没有静默删除其一（§2abc–§2abe 的账本名字要保持稳定），
   改为显式记录 `smoothLayerSum_o_iff_smoothLayer_o`（双向 `id`，即 definitional equality）。
   也就是说：§2abf 之前"两条路线剩两条不同义务"的说法应读作**同一条义务的两个名字**。
2. `Vmin_target_of_smooth` 等 4 条仍然带 `Vmin_11_o_of_NL`、`Vmin_21_o_of_NL`：
   这不是本节引入的，而是 `Chapter20b.Vmin_o_bound_proof:2384` 的**体内**直接引用了
   Type-I 的 `(1,1)`/`(2,1)` 分量公理。§2tt 的 `Vmin_o_bound_of_typeI_components`
   已把那两条_lifted_成参数，本节没有重做那部分（只做 Perron 公理）。
   `Vmin_31_target_of_smooth`（分量版，不经过 `Vmin_o_bound_proof`）则是纯 `[pnt_effective, …]`。

### 三条入口 + 等价类（更新 §2abe 的对照表）

| 表述 | 与光滑层缺口的关系 | 依赖 |
| --- | --- | --- |
| `Vmin_31_perron_axiom` 的语句 | ⟺（§2bb 双向，均定理） | 公理本身仍未证 |
| `centeredErrorPaperVert_o`（两积分之差） | ⟺ | `pnt_effective` |
| `centeredErrorPaperVertSingle_o`（论文单积分） | ⟺ | `pnt_effective` |
| `smoothLayerSum_o` = `smoothLayer_o` | — 就是它自己 — | 未证 |

### 如实说明：本节没有做的事

1. `smoothLayerSum_o` 本身**仍未被证明**，所以公理没有被消除；本节只是把"消除它需要证什么"
   收窄到一条、并让最终定理的依赖集不再出现该 Perron 公理。
2. 没有去削弱或替换 `Vmin_31_perron_axiom` 的语句；三处原始消费点
   （`Chapter19_ZeroResidual.lean:701`、`Chapter20b_TypeITargets.lean:2481,2661`）
   原样保留，并作为**对照**纳入 `Check.lean` 复验。
3. 没有为 `Cmin_o_of_N` / `Vmin_11_o_of_NL` / `Vmin_21_o_of_NL` / `pnt_effective` /
   `siegel_walfisz` / `vinogradov_korobov_L_bound` 增加任何内容。

### 验证状态（实测）

* `PerronTypeIReduction.lean` 现 **9015** 行，§2abf 区间 **8924–9014**。
* 探针 `lake env lean /tmp/Check_abf.lean`：exit 0，0 error，0 warning（一次通过）。
* 单文件 `lake env lean Goldbach/PerronTypeIReduction.lean`：exit 0，0 error。
* `lake build`：**Build completed successfully (8801 jobs)**（前后两次运行均 exit 0）。
* 外部复验 `lake env lean Check.lean`：exit 0，**73** 条 `#print axioms` 全部产出。
  本节 13 条**均不含** `Vmin_31_perron_axiom`：
  ```
  smoothLayerSum_o_iff_smoothLayer_o         [propext, Classical.choice, Quot.sound]
  smoothLayer_o_of_errorPaperVert            [pnt_effective, propext, Classical.choice, Quot.sound]
  smoothLayerSum_o_of_errorPaperVert         [pnt_effective, …]
  errorPaperVert_of_smoothLayerSum           [pnt_effective, …]
  centeredErrorPaperVert_o_iff_smoothLayer_o [pnt_effective, …]
  centeredErrorPaperVert_o_iff_errorPaperVertSingle [propext, Classical.choice, Quot.sound]
  centeredErrorPaperVertSingle_o_iff_smoothLayer_o  [pnt_effective, …]
  Vmin_31_perron_stmt_iff_smoothLayer_o      [pnt_effective, …]
  Vmin_31_target_of_smooth                   [pnt_effective, propext, Classical.choice, Quot.sound]
  Vmin_target_of_smooth                      [Vmin_11_o_of_NL, Vmin_21_o_of_NL, pnt_effective, …]
  Vmin_div_log_tendsto_of_smooth             [Vmin_11_o_of_NL, Vmin_21_o_of_NL, pnt_effective, …]
  constant_fraction_Vmin_of_smooth           [Vmin_11_o_of_NL, Vmin_21_o_of_NL, pnt_effective, …]
  fluctuation_bound_of_smooth                [Vmin_11_o_of_NL, Vmin_21_o_of_NL, pnt_effective, …]
  ```
  同一次日志新增 5 条**对照**，证明原定理未被改动、公理仍在原处被消费：
  ```
  Vmin_31_target_unconditional               [Vmin_31_perron_axiom, propext, Classical.choice, Quot.sound]
  Vmin_target / Vmin_div_log_tendsto_unconditional / constant_fraction_Vmin_unconditional
    / fluctuation_bound_unconditional        [Vmin_11_o_of_NL, Vmin_21_o_of_NL, Vmin_31_perron_axiom, …]
  ```
  整份日志 `sorryAx` 出现 **0** 次；`Vmin_31_perron_axiom` 出现 **5** 次，
  全部位于上述 5 条对照里（`Check.lean` 复验日志行 160–181），本节新定理 0 次。
* `grep -rn "sorry" Goldbach/*.lean` 现为 **2** 处命中，仍是文档字符串而非证明项：
  `Chapter19_ZeroResidual.lean:577`（提到的文件名 `NOTE_zero_sorry_interface.md`）与
  `PerronTypeIReduction.lean:8942`（§2abf 的说明文字里出现 "sorryAx" 一词）。
  证明项中 `sorry` 为 **0**。
* 公理声明未动：`grep -rn "^axiom" Goldbach/*.lean` 的**真声明**仍是 **9** 行 / **7** 个唯一名字
  （其余命中是文档段落里以 "axiom" 开头的句子）。
* 提交：代码 `308bdce`（imzhou / imzhou@users.noreply.github.com）；
  `git status --porcelain` 仍只有约定的 4 个未跟踪文件；未 push、未建 PR。

---

## §2abg（`PerronTypeIReduction.lean:9017–9063`）：最终装配 Thm 21.3 的 Perron 侧 = 一条具名缺口

### 本节做了什么

`Chapter22_FinalAssembly.strong_goldbach_main_assembly`（= `Main.lean:32 strong_goldbach_conjecture`
的来源）是 tactic 证明，其对 interface 公理的全部引用只有两行：
`Vmin_target.eventually …`（:48）与 `Cmin_target.eventually …`（:58）。§2uu 已经把这两行
lifted 成参数（`strong_goldbach_from_Vmin_Cmin`，PTIR:3153），§2abf 提供了 `Vmin_target_of_smooth`，
本节把它们接起来：

* `Vmin_target_of_smooth_and_TypeI`：Thm 21.1，`(3,1)` 分量由 `smoothLayerSum_o` 供给，
  `(1,1)`/`(2,1)` 分量作为显式假设（用 §2tt 的 `Vmin_o_bound_of_typeI_components`）。
* `strong_goldbach_main_assembly_of_smooth`：Thm 21.3，只假设 `smoothLayerSum_o`，
  `C_𝔪` 侧仍用 `Cmin_target`（即仍带 `Cmin_o_of_N`）。
* `strong_goldbach_from_smoothLayer_and_Cmin`：同上，但 `C_𝔪` 语句也提成假设。
* `strong_goldbach_from_smoothLayer`：**capstone** —— 四个 interface 公理
  （`Vmin_31_perron_axiom`、`Cmin_o_of_N`、`Vmin_11_o_of_NL`、`Vmin_21_o_of_NL`）
  全部不在依赖集里；剩下的假设是 1 条 k-域缺口 + 2 条 Type-I 分量目标 + 1 条 `C_𝔪` 目标。

### 本轮最重要的实测（也是一次自我纠正）

`strong_goldbach_from_smoothLayer` 的依赖集**不是**只剩 `pnt_effective`：

```
strong_goldbach_from_smoothLayer       [pnt_effective, propext, siegel_walfisz,
                                        Classical.choice, Quot.sound,
                                        VK.vinogradov_korobov_L_bound]
```

`siegel_walfisz` 与 `VK.vinogradov_korobov_L_bound` 是经**已证的** Ch13/Ch20b 输入
进入装配的，不是本节新加的假设。溯源是实测的，不是猜测：
§2uu 的 `strong_goldbach_from_Vmin_Cmin`（装配体本身，`V_𝔪`/`C_𝔪` 目标已是参数）
依赖集就已经是 `[pnt_effective, siegel_walfisz, VK.vinogradov_korobov_L_bound, propext,
Classical.choice, Quot.sound]`，逐条核对它引用的四块已证输入：

```
strong_goldbach_from_Vmin_Cmin   [pnt_effective, siegel_walfisz,
                                  VK.vinogradov_korobov_L_bound, propext, choice, Quot.sound]
coefficient_cancellation   (13)  [同上 —— 两条文献公理由此进入]
cancellation_first_two_orders(5) [pnt_effective, propext, choice, Quot.sound]
major_arc_conclusion       (13)  [propext, choice, Quot.sound]
singularSeries_ge_two_C2  (20b)  [propext, choice, Quot.sound]
E2int_norm_le             (20b)  [propext, choice, Quot.sound]
```

即 **`coefficient_cancellation`（`Chapter13_CoefficientCancellation.lean:183`）是
`siegel_walfisz` + VK 的入口**，`pnt_effective` 的入口是 `cancellation_first_two_orders`。
我在 §2abg 的 docstring 里先写了"只剩 `pnt_effective`"，
`#print axioms` 复验后当场改正为实测集合（提交 `9f5b4a8` 已含修正后的文字）。
"无 interface 公理"成立，"无文献公理"**不**成立。

### 结构性结论

`Vmin_31_perron_axiom` 现在**对论文的最终定理也没有不可或缺性**：
Thm 21.3 的形式 `∃ N₀, ∀ N ≥ N₀, Even N → 0 < goldbachReps N` 已从
`{单一 k-域缺口 smoothLayerSum_o, Type-I 两条分量目标, C_𝔪 目标}` 推出。
换言之，剩余内容被压成一句：**证 `Σ_j κ(N,j)·smoothDiffCoeff N (N+j) = o(N/L)`**。

### 论文核对结果（本轮新事实，改变了攻击方向）

读了 `Goldbach.txt` 的 Prop 18.4b 原文（:2470–2516）后，确认：

1. **论文对 `ε^smooth` 用的正是"逐块取绝对值 + `Σ|κ|`"路线**，不是结构化配对：
   `|ε_M| ≪ L^{O(1)}(M^{1−δ} + |M_1(U)|·L·log(1+N/M)/log²M)`（:2472），
   `Σ_{|k|≤N}|κ(k)||ε_{N+k}| ≪ L^{O(1)}(N^{1−δ}PL² + |M_1(U)|PL) = o(N/L)`（:2476），
   `δ = c(log M)^{−2/3}(log log M)^{−1/3}`（:2474）。结构化配对（Lemma 18.7a / Lemma 17.6）
   只用在 **pole 层**（:2452–2466, :2520, :2569），而 pole 层在仓库里已由 `hpole` 无条件证掉。
2. 因此"粗糙 sup × Σ|κ| 必然失败"这句话**只适用于 Perron 截断参数**（`c=3, T=N·L` 时
   `N^c P L²/T` 不去向 0，见本文件 :3473–3475），**不适用于 `ε^smooth`**：论文能过是因为
   `N^{1−δ}` 是**亚指数**地好于 `N/L^A`。以后不要把 :3473 读成"绝对值路线一律无望"。
3. 所以真正缺的输入是 `smoothDiffCoeff` 的**逐点** `M^{1−δ}` 型节省（即 PNT 型余项），
   而仓库现状是：`smoothDiffCoeff`（`Chapter19c_V31Difference.lean:31`）**无任何上界**；
   `convDiag` 只有 `norm_convDiag_le`（PTIR:5833，平凡 ℓ¹ 界，**死路**，丢掉的对数节省恰好是 PNT 节省）；
   `epsilonMPole` 无逐点界但其 κ-和已被 `19c:138–146` 精确算出。
4. 可复用的现成钩子（下一轮从这里起）：
   `Chapter19b_V31Major.lean:623 sum_Icc_abel` 与 `:641 V31_eq_abel` —— `V31` **已经**写成
   对 `convCum`（累聚对角和，`:287`）的 Abel 形式，求和分部正好把 κ 的振荡转到 `Δκ` 上；
   `PerronTypeIReduction.lean:2053 smoothLayer_sum_eq_pair_sub_residues` 给出
   `Σκ·smoothDiffCoeff` 的 `(m,n)`-成对展开；`kappa_pointwise_bound`
   （`Chapter17_Ramanujan.lean:2073` = Cor 17.2）与 `kappa_l1_bound`（:2602，`≪ P L²`）
   提供论文所需的 κ 侧输入；`PerronD31.lean:2468–2600` 已有 `wReal=(N+k)log(N+k)` 的成对与
   Abel 机器（`sum_kappa_h_abel` :2547）。
5. `Chapter19c_V31Difference.lean` 里**没有任何未证 Prop、没有任何 sorry**，
   也没有小 `|j|` / 端点子区间的部分结果 —— 光滑层在该文件里是干净地"整体未证"。

### 如实说明：本节没有做的事

1. `smoothLayerSum_o` 仍未被证明（这是全部剩余内容，见上第 3 点），
   所以公理只是**从依赖链里被摘掉**，不是被证明；7 条公理语句逐字在位。
2. 没有修改 `Chapter22_FinalAssembly.lean` / `Main.lean` 的任何语句或证明
   （§2uu 早已把装配体复制进 PTIR，本节只做接线），`strong_goldbach_main_assembly`
   作为**对照**纳入复验，其依赖集仍含 `Vmin_31_perron_axiom`。
3. 没有为 `Cmin_o_of_N` 提供新的消除路径（`strong_goldbach_from_smoothLayer` 把 `C_𝔪` 目标
   提成了假设，但没有证它）。

### 验证状态（实测）

* `PerronTypeIReduction.lean` 现 **9066** 行，§2abf 区间 **8924–9014**，§2abg 区间 **9017–9063**。
* 探针 `lake env lean /tmp/Check_abg.lean`：exit 0，0 error，0 warning（一次通过）。
* 单文件 `lake env lean Goldbach/PerronTypeIReduction.lean`：docstring 修正前后各一次，均 exit 0、0 error。
* `lake build`：**Build completed successfully (8801 jobs)**（三次运行均通过）。
* 外部复验 `lake env lean Check.lean`：exit 0，**84** 条 `#print axioms` 全部产出
  （§2abf 13 + §2abg 4 + 对照/溯源 12）。本节 4 条 + 1 条对照见上；`sorryAx` 出现 **0** 次；
  `Vmin_31_perron_axiom` 出现 **6** 次，逐条定位后**全部**落在对照块
  （§2abf 的 5 条原定理 + §2abg 的 `strong_goldbach_main_assembly`），
  即 §2abf/§2abg 新增的 17 条里 0 次。
* `grep -rn "sorry" Goldbach/*.lean` = 2 处命中，均为文档字符串文字
  （`Chapter19_ZeroResidual.lean:577`、`PerronTypeIReduction.lean:8942`），证明项 0 处。
* `grep -rn "^axiom" Goldbach/*.lean` 的真声明仍是 **9** 行 / **7** 个唯一名字，语句逐字未动。
* 提交：`308bdce`（§2abf 代码）、`88536aa`（§2abf 审计）、`9f5b4a8`（§2abg 代码）；
  未 push、未建 PR；`git status --porcelain` 仅约定 4 个未跟踪文件。
## §2abh — 光滑层的累聚（Abel）形式与两条新命名缺口

对应 `Goldbach/PerronTypeIReduction.lean:9066–9262`（节头注释在 9066，最后一条定理
`strong_goldbach_from_smoothCumSaving` 起于 9250，命名块到 `end Goldbach.TypeIReduction` 前为止）。

### 动机：为什么把缺口搬到 `smoothCum`

§2abf 把剩余内容归结为 `smoothLayer_o` / `smoothLayerSum_o`，即
`Σ_j κ(N,j)·smoothDiffCoeff N (N+j) = o(N/logN)`。 关键事实（实测）：

* `grep -rn "smoothDiffCoeff" Goldbach/*.lean` 命中的 15 处（除本节新增外全部在
  `Chapter19c_V31Difference.lean:7,8,11,31,52,61,63,80,87,106,110,115,120,126,884`）
  **全是定义、恒等式或 `o` 缺口语句本身**，仓库里没有任何逐点或整体上界；
  论文对 `ε^smooth` 也从不逐点估计它。
* 论文 `Goldbach.txt` 的 Prop 18.4b 证明机制是"先分部求和，再逐块取绝对值"。
  逐字原文（`Goldbach.txt:2468`）：
  "The smooth layer $\varepsilon_M^{smooth}$ is handled by the absolute-value dictionary
  (the $\varepsilon_M$ bound of Proposition 18.4b)"，随后 `Goldbach.txt:2472–2476` 给出
  **总误差**系数 `ε_M` 的逐点界
  $|\varepsilon_M|\ll L^{O(1)}(M^{1-\delta}+|M_1(U)|L\log(1+N/M)/\log^2 M)$，
  $\delta=c(\log M)^{-2/3}(\log\log M)^{-1/3}$，光滑层即靠它的绝对值版本配 `|κ(k)|` 吃下：
  $\sum_{|k|\le N}|\kappa(k)|\,|\varepsilon_{N+k}|\ll L^{O(1)}(N^{1-\delta}PL^2+|M_1(U)|PL)=o(N/L)$。
  结构化配对只用于 pole 层（同段第一句）。
* 仓库里唯一已有 Abel 机器的是 `Chapter19b_V31Major.lean`：泛型恒等式 `sum_Icc_abel` (:623)
  与 `V31_eq_abel` (:641)；而累聚对象 `convCum` (:287) 有 Perron 表示
  `convCum_eq_perronVert_add_error` (:688)。

所以本节构造"累聚版光滑层" `smoothCum`。 选它的理由是**具体的**：`smoothCum` 与
`convCum` 只差两个可显式写出的累聚层，而 `convCum` 是仓库里目前唯一带 Perron 表示
（`convCum_eq_perronVert_add_error`）的对象，所以它是目前唯一可能接进 PNT 型输入的形态。
本节再把 Abel 改写做成定理，把缺口换成 `smoothCum` 的 Abel 像。

### 交付内容（19 个新声明 = 14 条已证定理 + 5 个定义/Prop 名；14 条定理逐条外部复验）

| 名字 | 行 | 内容 |
|---|---|---|
| `smoothCum` | 9088 | `convCum N M − Σ_{L<M} zeroResidueCoeff − Σ_{L<M} epsilonMPole` |
| `smoothCum_eq_sum_smoothDiff` | 9093 | `= Σ_{L<M} smoothDiffCoeff N L`（由 `convCum_eq_sum_convDiag`） |
| `smoothDiffCoeff_eq_smoothCum_sub` | 9099 | `smoothDiffCoeff N M = smoothCum N (M+1) − smoothCum N M` |
| `sum_kappa_mul_shift` | 9106 | 指标替换 `Σ_{j∈Icc(2−N,N)} κ(N,j)f(N+j) = Σ_{M∈Icc 2 (2N)} κ(N,M−N)f(M)`（`Finset.sum_bij`） |
| `smoothAbelRHS` / `smoothSavingRHS` | 9131 / 9139 | Abel 右端（ℂ）与其三角控制量（ℝ） |
| `smoothLayer_sum_eq_abel` | 9149 | **核心**：光滑层和 = `Σ_M Δκ(M)·smoothCum N M + 两个端点项` |
| `smoothCumAbel_o` | 9173 | `‖smoothAbelRHS N‖ / (N/logN N) → 0` |
| `smoothCumSaving_o` | 9178 | `smoothSavingRHS N / (N/logN N) → 0`（逐块绝对值版，严格更强） |
| `smoothSavingRHS_nonneg` | 9181 | 控制量非负 |
| `smoothLayerSum_o_iff_smoothCumAbel_o` | 9186 | 等价（`filter_upwards` + `Tendsto.congr'`，用 `hN : 2 ≤ N`） |
| `smoothCumAbel_norm_le_saving` | 9197 | `‖smoothAbelRHS N‖ ≤ smoothSavingRHS N`（`norm_sub_le`/`norm_add_le`/`norm_sum_le`） |
| `smoothCumAbel_o_of_smoothCumSaving` | 9214 | `squeeze_zero'` 夹逼 |
| `smoothLayerSum_o_of_smoothCumSaving` | 9227 | ⇒ `smoothLayerSum_o` |
| `Vmin_31_perron_of_smoothCumSaving` | 9231 | ⇒ `Vmin_31_perron_axiom` 的**语句**（不用公理） |
| `centeredErrorPaperVert_o_of_smoothCumSaving` | 9237 | ⇒ §2abc–§2abf 的围道缺口 |
| `smoothCumAbel_o_of_smoothLayerSum` | 9244 | 等价性的另一方向 |
| `Vmin_target_of_smoothCumSaving` | 9248 | ⇒ `Vmin = o(N/logN)` |
| `strong_goldbach_from_smoothCumSaving` | 9255 | **最终装配**：4 条假设 ⇒ 每个大偶数是两素数之和 |

于是缺口链现在是（每一条都已证）：

```
smoothCumSaving_o  →  smoothCumAbel_o  ⇔  smoothLayerSum_o  ⇔  smoothLayer_o
                                        ⇔  centeredErrorPaperVert_o
                                        ⇔  Vmin_31_perron_axiom 的语句
```

### 等价性与"更强"的确切含义

`smoothCumSaving_o` 把 `‖Σ‖` 换成 `Σ‖·‖`，因此它**蕴含** `smoothCumAbel_o`
（`smoothCumAbel_norm_le_saving`，无需任何抵消），反向不成立。 这不是"更弱的假设"，
而是**更难证**的假设——这正是论文的做法（它对 `Δκ·SC` 逐块取绝对值再用
`Σ|Δκ| ≪ P·(log 归一)` 型控制，Corollary 17.2 `|κ(k)| ≤ P τ(k)/(π|k|)`）。
仓库里已有 `kappa_pointwise_bound` / `kappa_l1_bound`，但 `smoothCum` 的逐点节省仍然没有，
所以本节**没有**证明其中任何一条缺口。

### 如实说明：本节没有做的事

1. `smoothCumSaving_o`、`smoothCumAbel_o`、`smoothLayerSum_o` 均未证；
   **`Vmin_31_perron_axiom` 未被消除**，7 条公理语句逐字在位（实测 9 行 / 7 名）。
2. 没有引入任何新的文献假设，也没有把 `pnt_effective`、`siegel_walfisz`、
   `VK.vinogradov_korobov_L_bound` 用在它们自身语句之外的方向上。
3. 没有改动 `Main.lean` / `Chapter22_FinalAssembly.lean`，`strong_goldbach_main_assembly`
   仍作为**对照**保留在复验里（其依赖集含 `Vmin_31_perron_axiom` 与 `Cmin_o_of_N`）。
4. `smoothAbelRHS` 的两个端点项写成 `κ(N,N)`、`κ(N,1−N)`；把 `sum_Icc_abel` 的
   `κ(N,(2N)−N)`、`κ(N,(2−1)−N)` 对齐需要 `push_cast; ring/omega` 生成的两条
   `congrArg` 等式（见下"踩坑记录"第 4 条），这是纯语法整理，不含数学内容。

### 自我更正（写入后当场核对原文发现）

1. §2abh 的节头 docstring 初稿写 "that object has no bound anywhere: **the paper never estimates it
   either**"。 这句对论文是**错的**：论文对总误差系数 `ε_M` 给了逐点界（Prop 18.4b），
   光滑层正是靠它的绝对值版本被 `Σ|κ(k)|` 吃下的。 已改写为"仓库里没有 `smoothDiffCoeff` 的界，
   论文也不直接估计它，而是估计 `ε_M` 再用 absolute-value dictionary"，并补上论文原话与公式。
2. 初稿把 `smoothCum` 说成"the object that already has a Perron representation"——严格说带 Perron
   表示的是 `convCum`，`smoothCum` 只是继承。 已改为"it inherits the only Perron representation
   we have for this object"。
3. 初稿 `smoothCumAbel_o_of_smoothLayerSum` 的 docstring 声称"the triangle-majorant gap follows
   whenever no cancellation is needed"——**不成立**（`Σ‖·‖ ≤ ‖Σ‖` 方向相反），且该方向根本没有被
   证明。 已删除，并明确写出 `smoothCumSaving_o` 是严格更强、尚未证的假设。
   合并前我还曾写过一条假的 `smoothCumSaving_o_of_smoothLayerSum`（把控制量当成被控制量），
   在编译前自查发现并删除。
4. `strong_goldbach_from_smoothCumSaving` 的 docstring 初稿把假设 `hC` 说成"`Cmin_o_of_N`"，
   会让人以为该装配用到了公理；实际 `hC` 是显式假设。 已改为"四条假设 = 累聚缺口 + 两个
   Type-II 分量缺口 + `Cmin` 缺口，不引用任何 interface 公理"（与 `#print axioms` 实测一致）。
5. 因为上面 1–4 的修改使节头增长 5 行，本节的**行号表已按 +5 重测**（不是沿用初稿数字）。

### 踩坑记录（探针 `/tmp/Check_abh.lean`，6 轮编译）

1. `smoothCum_eq_sum_smoothDiff` 末尾多写的 `ring` → `No goals to be solved`；删掉。
2. `rw [a, a, Finset.sum_range_succ, Finset.sum_range_succ]` 里第二个 `sum_range_succ`
   匹配失败（第一次已关掉所有实例）→ 只留一次，收尾 `ring`。
3. `sum_bij` 的满射分支：我原本想用 `0 ≤ (M:ℤ) − (N:ℤ)` 去 `Int.toNat_of_nonneg`，
   但目标只是 `(↑N + (↑M − ↑N)).toNat = M`，且 `M ∈ Icc 2 (2N)` **给不出** `N ≤ M`
   （omega 直接给出反例约束 `a − b ≤ −1`）。 该分支整体交给 `omega`（它会处理
   `Int.toNat`）；同层的"保持被加函数"分支 omega 证不出 `toNat(N+j) − N = j`，
   必须先 `have hcast := Int.toNat_of_nonneg …` 再 `rw [harg]`。
4. `rw [← h]` 找不到模式：`sum_Icc_abel` 的**右端**含未规约的 `κ(N,(2N)−N)`，
   而我写的目标右端已是 `κ(N,N)`；`rw` 不做算术归一。 正确方向是 `rw [h]`
   （把目标左端换成 Abel 右端），再用两条 `congrArg (fun z => (kappa N z : ℂ)) (by push_cast; ring/omega)`
   归一端点参数。
5. `rw [show … from by …, show … from by …]` 这种"多元素列表里塞 `show … from by`"
   **解析失败**（`unexpected token ']]'`）；一律先 `have` 再 `rw [h1]` / `rw [h2]` 分行写。
6. `add_nonneg` 嵌套方向：目标 `0 ≤ (Σ + ‖B‖) + ‖C‖` 需要
   `add_nonneg (add_nonneg hΣ hB) hC`，写成 `add_nonneg hΣ (add_nonneg hB hC)` 会报
   "expected `0 ≤ ‖C‖`"。
7. 本 Mathlib 里 `eventually_of_forall` 作为标识符不可用（`Unknown identifier`），
   仓库既有写法是 `Filter.Eventually.of_forall`；`squeeze_zero_norm'` 的参数顺序
   在本版本里不易喂对，改用三参数 `squeeze_zero' (f := …) (g := …) hnn hle htend`
   （与 `AxerM1U.lean:386`、`Chapter12n_VminMajor.lean:4527` 一致的惯用法）。
8. 合并后 `Check.lean` 两条控制行报 `Unknown constant`：`Vmin_31_perron_axiom` 的宿主文件
   `Chapter19_ZeroResidual.lean` **没有任何 `namespace`**，所以它的全名就是裸名
   `Vmin_31_perron_axiom`（不是 `Goldbach.TypeIReduction.…`）。 已在复验里改用裸名并补上
   `Cmin_o_of_N` 对照。

### 验证状态（实测）

* `PerronTypeIReduction.lean` 现 **9264** 行（本节 **+198** 行，区间 **9066–9262**）。
* 探针 `lake env lean /tmp/Check_abh.lean`：第 6 轮 exit 0，**0 error / 0 warning**。
* 单文件 `lake env lean Goldbach/PerronTypeIReduction.lean`：exit 0，`error:` **0** 条；
  日志里 26 条 warning 的行号全部 ≤ **5380**（既有代码），本节区间 **0** 条新增告警。
* `lake build`：**Build completed successfully (8801 jobs)**。
* 外部复验 `lake env lean Check.lean`：exit 0，**100** 条 `#print axioms`（原 84 + 本节 16），
  解析得 100 个条目；`sorryAx` 出现 **0** 次。
* 逐条解析依赖集（脚本化，非肉眼）：含 interface 公理的条目 **15** 条，其中含
  `Vmin_31_perron_axiom` 的 **7** 条**全部**落在对照块
  （`Vmin_31_target_unconditional`、`Vmin_target`、`Vmin_div_log_tendsto_unconditional`、
  `constant_fraction_Vmin_unconditional`、`fluctuation_bound_unconditional`、
  `strong_goldbach_main_assembly` 以及公理自身）；§2abh 新增 12 条复验项里 **0** 次。
* §2abh 依赖集实测：
  - 10 条纯重写/夹逼引理 = `[propext, Classical.choice, Quot.sound]`（不含任何数论假设）；
  - `Vmin_31_perron_of_smoothCumSaving`、`centeredErrorPaperVert_o_of_smoothCumSaving`
    = `[pnt_effective, propext, Classical.choice, Quot.sound]`；
  - `Vmin_target_of_smoothCumSaving` = `[Vmin_11_o_of_NL, Vmin_21_o_of_NL, pnt_effective, …]`
    —— 注意它经由 §2abf 的 `Vmin_target_of_smooth`，那一条把两个 Type-II 分量
    **直接用公理**取；要避开它们须用显式给假设的 `Vmin_target_of_smooth_and_TypeI`（§2abg）。
  - `strong_goldbach_from_smoothCumSaving`
    = `[pnt_effective, siegel_walfisz, VK.vinogradov_korobov_L_bound, propext, Classical.choice, Quot.sound]`
    —— **无任何 interface 公理**，只剩文献层三条。
* `grep -rn "sorry" Goldbach/*.lean` = 2 处命中，均为文档字符串文字
  （`Chapter19_ZeroResidual.lean:577`、`PerronTypeIReduction.lean:8942`），证明项 0 处。
* 真公理声明仍 **9** 行 / **7** 个唯一名字
  （`Chapter19_ZeroResidual.lean:644,649`、`Chapter20b_TypeITargets.lean:264,268`、
  `Chapter9a_VKUniform.lean:47`、`Literature.lean:206,228`、
  `PerronTypeIReduction.lean:16,17`），语句逐字未动。
* 提交：`c17b2d7`（§2abh 代码）、`abbcbb3`（§2abh docstring 对照论文更正）、本节另有一条 docs 提交；
  未 push、未建 PR；`git status --short` 仅约定 4 个未跟踪文件。

### 下一步（仍未闭合的真正内容）

要把 `smoothCumSaving_o` 证掉，需要 `smoothCum N M` 的**逐点节省**
`‖smoothCum N M‖ ≪ M^{1−δ(N)}·(log 因子)` 一类的界。 现有可用材料：
`convCum_eq_perronVert_add_error`（把 `convCum` 写成截断 Perron 竖线积分 + 误差）
与 `pnt_effective`（`ψ(x) − x = O(x e^{−c√log x})`），以及 `zeroResidueCoeff` /
`epsilonMPole` 的显式累聚形式。 注意 §2abg 记录过的限制：绝对值路线在
**Perron 截断参数取 `c = 3, T = N·logN`** 时不足以给出 `o(N/logN)`
（见本文 AUDIT 早前条目 3473–3475 行的量级核算），所以下一步必须先检查
`convCum` 的竖线误差项在该参数下是否已是 `o(N/logN)`——若否，则需换成论文
Prop 18.4b 的截断 `T = M^{…}`，这会改动 §2abd–§2abf 已经建立的等价链，属高风险重构，
应先以探针验证再决定是否动手。

## §2abi — 光滑层缺口的"逐点包络"形式：论文 Prop 18.4b 的原本路线

### 动机（逐字核对论文与仓库）

- `Goldbach.txt:2468`：**"The smooth layer $\varepsilon_M^{smooth}$ is handled by the absolute-value
  dictionary (the $\varepsilon_M$ bound of Proposition 18.4b)"**。紧接着的 Prop 18.4b display 给出
  `|ε_M| ≪ L^{O(1)}(M^{1−δ} + |M_1(U)|L log(1+N/M)/log²M)`，`δ = c(log M)^{−2/3}(log log M)^{−1/3}`，
  并立刻求和：`Σ_{|k|≤N}|κ(k)||ε_{N+k}| ≪ L^{O(1)}(N^{1−δ}PL² + |M_1(U)|PL)
  = N·e^{L^{1/4} − cL^{1/3}(log L)^{−1/3}}·L^{O(1)} = o(N/L)`。
- 也就是说：论文**不做分部求和**，而是"逐点界 × `Σ|κ| ≪ P·L²`"。§2abh 的 Abel 改写是我自己的等价
  变形，不是论文的机制；本节按论文原本路线把它落地。
- 仓库侧的对应输入齐全：`Chapter17_Ramanujan.lean:2561` `sum_kappa_le`（`Σ_{|k|≤M}|κ| ≤
  1 + P·(2/π)·(1+log(M+1))²`）与 `Chapter18c_TypeIPerron.lean:948` `sum_abs_kappa_Icc_le`
  （同一界已在 `Icc (2−N) N` 上写好）。
- 与论文一致的关键限制（**仓库里已经实测记录过**，见 `Chapter18_PoleCancellation.lean:2780–2791`
  的文档）：`epsilonMPole` 的绝对值界因对数层 `|M₁(U)|·M·log M/L` 而**远大于** `M^{1−δ}`，
  所以绝对值路线只对**光滑层** `smoothDiffCoeff` 成立——这正是论文 L2468 把绝对值字典限定于
  `ε_M^{smooth}` 的原因。本节把缺口定义在 `smoothDiffCoeff` 上，与论文分工严格对应。

### 交付（PTIR 9265–9454，12 个新声明，全部已证）

| 名字 | 行号 | 内容 |
| --- | --- | --- |
| `kappaL1Major` | 9282 | 显式 `κ`-ℓ¹ 主项 `1 + P·(2/π)·(1+log(N+1))²` |
| `kappaL1Major_pos` | 9286 | `0 < kappaL1Major N` |
| `sum_abs_kappa_Icc_le_kappaL1Major` | 9291 | `Σ_{j∈Icc(2−N)N}|κ(N,j)| ≤ kappaL1Major N`（需 `2P²≤N`） |
| `smoothCoeff_o` | 9301 | **本节命名缺口**：存在包络 `E`，`∀C₀, C₀·(kappaL1Major·E)/(N/logN) → 0`，`E ≥ 0`，且逐点 `‖smoothDiffCoeff N (N+j)‖ ≤ E N` |
| `envelope_transfer` | 9311 | 把包络从 `j` 变量换到系数下标 `L = N + j`（`2 ≤ L ≤ 2N`） |
| `smoothLayerSum_norm_le_of_envelope` | 9325 | 三角不等式 + ℓ¹：`‖Σ κ·sd‖ ≤ kappaL1Major N · E N` |
| `smoothLayerSum_o_of_smoothCoeff_o` | 9347 | **§2abi 主定理**：包络 ⟹ `smoothLayerSum_o` |
| `Vmin_31_perron_of_smoothCoeff_o` | 9368 | ⟹ 公理 `Vmin_31_perron_axiom` 的语句（不使用该公理） |
| `centeredErrorPaperVert_o_of_smoothCoeff_o` | 9374 | ⟹ §2abc–§2abf 的论文竖线围道缺口 |
| `smoothCum_norm_le_of_envelope` | 9392 | 同一包络亦控制 §2abh 的累聚对象：`‖smoothCum N M‖ ≤ M·E N + ‖sd N 0‖ + ‖sd N 1‖`（`2 ≤ M ≤ 2N`） |
| `exists_smoothCum_bound_of_smoothCoeff` | 9445 | 上一条的存在式包装 |
| `strong_goldbach_from_smoothCoeff_o` | 9380 | ⟹ 强哥德巴赫（另需 `h11 h21 hC` 三条显式假设） |

### 归约链条（每箭头都已证）

```
smoothCoeff_o (§2abi, 逐点包络)
   ├─► smoothLayerSum_o (§2abf)  ──► Vmin_31_perron_axiom 的语句
   │        ⇕ smoothCumAbel_o (§2abh, Abel 形式)
   └─► ‖smoothCum N M‖ ≤ M·E N + 边界两项 (§2abi ⇒ §2abh)
```

### "更强"的确切含义

`smoothCoeff_o` 逐点控制 `smoothDiffCoeff`，故同时控制其累聚 `smoothCum`（只差 `L=0,1` 两个光滑层
根本看不到的边界系数）；反之 §2abh 的累聚/Abel 缺口不蕴含任何逐点界。因此就光滑层而言
§2abi ⟹ §2abh，且 §2abi 不需要分部求和（`Δκ` 不出场），与论文一致。

### 如实说明：本节没有做的事

1. **`smoothCoeff_o` 本身一条都没证**。要证它需要两件事：
   (a) 论文 Prop 18.4b 的光滑层逐点界——仓库里 `smoothDiffCoeff`、`convDiag` 至今**没有任何上界**
   （`convDiag` 只有两条支撑引理 `convDiag_eq_zero_of_gt` / `convDiag_eq_zero_of_lt_two` 与 Perron
   表示缺口）；
   (b) 实数侧衰减核算：`exp(L^{1/4})·L^b·exp(−c·L^{1/3}/(log L)^{−1/3}) → 0`（仓库
   `arcCutoff N = exp((log N)^{1/4})` 已定义为论文同款 `P = e^{L^{1/4}}`，但衰减未被形式化）。
2. **`Vmin_31_perron_axiom` 未被消除**，本节的三条装配定理全部以 `smoothCoeff_o` 为前提。
3. §2abg 记录的 `c = 3, T = N·logN` 截断障碍在本节路线中**不出现**（本节不经过 `convCum` 的竖线
   误差项），但它仍然阻碍 §2abh 的累聚路线被直接证明——两条路线的可行性不能混为一谈。

### 踩坑记录（5 轮编译）

- `Complex.norm_eq_abs`、`Complex.abs_ofReal` 在本 Mathlib 快照中**不存在**；正确引理是
  `RCLike.norm_ofReal : ‖(r : 𝕜)‖ = |r|`。且 `rw [RCLike.norm_ofReal]` 模式匹配失败
  （目标里是 `‖↑(kappa N j)‖`），必须先 `have hn : ‖(x : ℂ)‖ = |x| := RCLike.norm_ofReal x` 再 `rw [hn]`。
- `refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)` 会把内层 `sum_le_sum` 的右端
  与外层目标 `≤ kappaL1Major N * E N` 统一，报类型不匹配；须先 `have h1 : … ≤ ∑, |κ|·E N`，再
  `exact h1.trans (le_of_eq h2) |>.trans h3`。
- `norm_mul_le` 是不等式，不能当 `rw` 参数；用 `refine (norm_mul_le _ _).trans ?_`。
- `Finset.Icc 2 (M - 1).card` 被解析成 `Icc 2 ((M-1).card)`，必须写 `(Finset.Icc 2 (M - 1)).card`。
- `∑ L ∈ s, E N = s.card • E N`（`Finset.sum_const`）后需 `rw [nsmul_eq_mul]` 才接到
  `mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (hE0 N)`。
- 含 `Int.toNat` 的 ℕ 等式 `((N:ℤ) + ((L:ℤ) − (N:ℤ))).toNat = L` **直接 `omega` 即可**；用
  `Int.toNat_of_nonneg` 会得到 `(a.toNat : ℤ) = a`，`rw` 无法匹配 ℕ 侧。
- 分解 `range M = {0,1} ∪ Icc 2 (M−1)` 必须有 `2 ≤ M`；早期版本试图用 `interval_cases` 补 `M < 2`
  的两个分支，但那两个目标（`0 = sd N 0 + sd N 1` 等）本来就是**假的**——这是一次"编译失败暴露
  命题写错"的正面样本，改法不是补引理而是加前提。
- `(by norm_num : (0 : ℝ) ≤ 2 / Real.pi)` 失败（`div_nonneg` 也需手供参数）；`positivity` 一行即可，
  连 `0 < kappaL1Major N` 整体也能 `unfold kappaL1Major paramP arcCutoff; positivity` 证完。
- `add_pos_of_nonneg_of_pos` 第一参数要 `zero_le_one`，写成 `zero_lt_one` 报类型不匹配。

### 验证状态（实测）

- `lake build` → `Build completed successfully (8801 jobs)`。
- `lake env lean Goldbach/PerronTypeIReduction.lean` → exit 0，**0 error**；8 处 warning 全部落在既有
  区段（2527/2535/2536/2640/4063/4692/5377/5380），§2abi 区段 9265–9454 **0 warning**。
- 探针 `/tmp/Check_abi.lean` 合并前 exit 0、0 error、0 warning（namespace `T13`）。
- 新名字全仓库 grep 冲突检查：12 个名字合并前命中数均为 0。
- `Check.lean`（未跟踪）现 **111** 条 `#print axioms`（本节 +11），运行 exit 0；解析后
  **`sorryAx` 出现 0 次**。
- 依赖集：8 条为 `[propext, Classical.choice, Quot.sound]`；
  `Vmin_31_perron_of_smoothCoeff_o`、`centeredErrorPaperVert_o_of_smoothCoeff_o` 额外仅 `pnt_effective`；
  `strong_goldbach_from_smoothCoeff_o` 额外 `pnt_effective, siegel_walfisz, VK.vinogradov_korobov_L_bound`。
  本节 11 条复验中 **0 次**命中 `Vmin_31_perron_axiom / Cmin_o_of_N / Vmin_11_o_of_NL / Vmin_21_o_of_NL`。
- 对照项仍为真公理：`'Vmin_31_perron_axiom' depends on axioms: [Vmin_31_perron_axiom, …]`、
  `'Cmin_o_of_N' depends on axioms: [Cmin_o_of_N, …]`。
- `grep -rn "^axiom " Goldbach/*.lean` 中的**真声明** = 9 行 / 7 个名字
  （`Chapter19_ZeroResidual.lean:644,649`、`Chapter20b_TypeITargets.lean:264,268`、
  `Chapter9a_VKUniform.lean:47`、`Literature.lean:206,228`、`PerronTypeIReduction.lean:16,17`），
  语句逐字未改；其余命中为文档文字。
- `grep -rn "sorry" Goldbach/*.lean` = 2 处，均为文档文字（`Chapter19_ZeroResidual.lean:577`、
  `PerronTypeIReduction.lean:8942`），非证明项；§2abi 区段 9265–9454 内 `sorry`/`axiom` 命中 0。
- `git status --short` 仅约定保留的 4 个未跟踪文件；代码提交 `8177439`。
- PTIR 行数：9264 → **9455**。

### 下一步

本节把"消除 `Vmin_31_perron_axiom` 还缺什么"压缩成**一条**可核对的逐点界 `smoothCoeff_o`。
剩下的工作分两层，且第二层是纯 Mathlib 渐近分析、可以先做：

1. **§2abj 候选（低风险，纯实分析）**：证 `Tendsto (fun N => (N:ℝ) * exp(L^{1/4} − c·L^{1/3}/(log L)^{1/3}) * L^b / (N/logN N)) atTop (𝓝 0)`
   型衰减引理（`arcCutoff N = exp((log N)^{1/4})` 已在 `Definitions.lean:223`），
   使任何"论文形状的逐点界"能机械地喂进 `smoothCoeff_o`。
2. **§2abk 候选（真正的解析输入）**：给 `smoothDiffCoeff N M` 一条逐点界。仓库现状是 `convDiag`
   只有 Perron 表示（其误差本身是缺口），故这条界必然要求 §2abd–§2abf 的围道移动或
   Type-I 输入进来——这是本目标里最难的一块，且与 AUDIT 早前记录的 `c = 3, T = N·logN`
   截断不足问题直接相关。

## §2abj — 论文 Prop 18.4b 的"指数比较"核算：纸面形状的包络 ⟹ §2abi 缺口

### 动机（逐字核对论文）

- `Goldbach.txt:2476`（Prop 18.4b 末尾 display）：
  **"Σ_{|k|≤N}|κ(k)||ε_{N+k}| ≪ L^{O(1)}(N^{1−δ}PL² + |M₁(U)|PL)
  = N·e^{L^{1/4} − cL^{1/3}(log L)^{−1/3}}L^{O(1)} = o(N/L)"**。
- `Goldbach.txt:2380`（§19.3 末尾）：
  **"L(log N)^{O(1)}/P + L^{O(1)}·exp(L^{1/4} − cL^{1/3}(log L)^{−1/3}) → 0"**
  ——这本身就是形式化的 `Tendsto ... = 0`，与 §2abj 主定理逐字对应。
- `Goldbach.txt:607` / `1104`：`P = e^{L^{1/4}}`（`η = 1/4`）与主体指数
  `L^{1/3}(log L)^{−1/3}` 的比较，允许区间 `0 < η < 1/3`——本节的取数
  （`deltaFac t ≥ t^{7/24}`，即 `1/4 = 7/24 − (−1/24)` 与 `1/3 − 1/24 = 7/24`）
  就是这一步的严格化，且只用 `η = 1/4 < 1/3` 的事实。
- §2abi 把光滑层缺口写成了 `smoothCoeff_o`（逐点包络 `E` + `kappaL1Major·E = o(N/L)`）。
  本节把该缺口右侧那条"衰减核算"独立落地：**任何**论文形状的逐点界
  `‖smoothDiffCoeff N M‖ ≤ C₁·L^s·N·e^{−c·deltaFac L}` 都能机械地喂进 `smoothCoeff_o`，
  从而不需要再动 §2abc–§2abh 的任何一条等价链。

### 交付（PTIR 9456–9771，声明位于 9484–9764，19 个全部已证；新增 `import Mathlib…Pow.Asymptotics` 于第 9 行）

| 名字 | 行号 | 内容 |
| --- | --- | --- |
| `logN_nonneg` | 9484 | `0 ≤ logN N`（`log 0 = 0`，`x ≥ 1` 时 `log x ≥ 0`） |
| `deltaFac` | 9492 | `t^{1/3}/(log t)^{1/3}` — 论文的 `δ log M` |
| `eventually_log_rpow_le_rpow` | 9495 | `(log t)^r ≤ t^s` 最终成立（任意 `r`，`s > 0`） |
| `eventually_rpow_neg_le` | 9504 | `t^{−s} ≤ C` 最终成立 |
| `eventually_rpow_le_deltaFac` | 9510 | **`deltaFac t ≥ t^{7/24}` 最终成立** |
| `eventually_paper_exponent_le` | 9529 | **`t^{1/4} − c·deltaFac t ≤ −(c/2)·t^{7/24}` 最终成立** |
| `paperShape_tendsto` | 9550 | **核心衰减：`t^s·exp(t^{1/4} − c·deltaFac t) → 0`（任意 `s`，`c>0`）** |
| `paperShape_logN_tendsto` | 9570 | 同一条沿 `t = logN N`（`tendsto_logN_atTop` 复合） |
| `paramP_eq_exp_rpow` | 9577 | `paramP N = exp((logN N)^{1/4})`（`rfl`：仓库定义就是论文的 `P`） |
| `exp_one_le_three` | 9580 | `e ≤ 3` |
| `one_le_log_three` | 9586 | `1 ≤ log 3` |
| `log_two_le_one` | 9592 | `log 2 ≤ 1` |
| `log_cast_add_one_le_two_logN` | 9598 | `N ≥ 3 ⟹ log(N+1) ≤ 2·logN N` |
| `kappaL1Major_le_exp_mul_log_sq` | 9615 | **`kappaL1Major N ≤ C·e^{L^{1/4}}·L²`，显式 `C = 1 + 2/π·9`**（论文 `≪ P·L²`） |
| `paperShape_envelope_tendsto` | 9667 | `kappaL1Major N·E N/(N/logN N) → 0`（纸面形状 `E`） |
| `smoothCoeff_o_of_paperShape` | 9717 | **§2abj 主定理：纸面逐点界 ⟹ §2abi 的 `smoothCoeff_o`** |
| `smoothLayerSum_o_of_paperShape` | 9747 | ⟹ §2abf `smoothLayerSum_o` |
| `Vmin_31_perron_of_paperShape` | 9755 | ⟹ 公理 `Vmin_31_perron_axiom` 的语句（不使用该公理） |
| `centeredErrorPaperVert_o_of_paperShape` | 9764 | ⟹ §2abc–§2abf 的论文竖线围道缺口 |

### 证明要点（不借助任何未证事实）

1. `deltaFac t ≥ t^{7/24}` 来自 `(log t)^{1/3} ≤ t^{1/24}`（`isLittleO_log_rpow_rpow_atTop`）：
   `t^{1/3}/(log t)^{1/3} ≥ t^{1/3}/t^{1/24} = t^{7/24}`。
2. `t^{1/4} = t^{7/24}·t^{−1/24}` 且 `t^{−1/24} ≤ c/2` 最终成立，故
   `t^{1/4} ≤ (c/2)t^{7/24} ≤ c·deltaFac t`，移项得指数被负幂支配。
3. `t^s·exp(−(c/2)t^{7/24}) → 0` 由 Mathlib 的
   `tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero` 与 `tendsto_rpow_atTop` 复合得到
   （指数配平 `s = (7/24)·(24s/7)`），再 `squeeze_zero'`。
4. `Σ_{j∈Icc(2−N)N}|κ(N,j)| ≤ kappaL1Major N`（§2abi）+
   `kappaL1Major N ≤ C·P·L²`（本节）⟹ 三角形不等式后整个光滑层和 `≤ C·P·L²·E N`；
   除以 `N/L` 后 `P = e^{L^{1/4}}` 与 `e^{−c·deltaFac L}` 合并成同一指数，由第 3 步消失。
5. `∀ C₀` 那一条：先证 `C₀ = 1` 的基准极限，再 `Tendsto.const_mul` + `mul_div_assoc` 转移，
   避免对每个 `C₀` 重复夹逼（负 `C₀` 也自动成立）。

### 踩坑记录（本轮 7 次编译，全部是本地命名/instance 问题，无一处涉及数学取舍）

- `Complex.norm_eq_abs` 在本快照不存在（沿用 §2abi 的 `RCLike.norm_ofReal` 经验，本节不需要）。
- `le_div_iff` → 本快照名 `le_div_iff₀`（`LinearOrderedField` 版）；`div_le_one` 仍在。
- `pow_le_pow_left` → 本快照名 `pow_le_pow_left₀ (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ)`。
- `mul_le_mul` 的后两条侧条件是 `0 ≤ c`、`0 ≤ a`（**不是** `0 ≤ b`、`0 ≤ d`），
  且当结论由目标反向统一时 `a/b/c/d` 会换位置——改用 `mul_le_mul_of_nonneg_left/right` 更稳。
- `Real.exp_sub` 是 `exp(x−y) = exp x / exp y`（带除法），要 `exp x * exp(−y)` 形式须用
  `(Real.exp_sub/…).symm` 即 `(Real.exp_add _ _).symm`。
- `ℝ` 上裸 `^ 2` 是 **幺幂** `Monoid.npow`，而 `x ^ ((2 : ℝ))` 是 `Real.rpow`；两者靠
  `Real.rpow_natCast` 桥接，且 `rw [← Real.rpow_add hL0]` 必须是**反向**（`x^y*x^z → x^(y+z)`），
  否则模式匹配 `x^(y+z)` 找不到。
- `Tendsto.const_mul` 的结论是 `𝓝 (b * a)`，`b * (0 : ℝ) = 0` 不是 `rfl` 能关的，
  需显式 `rw [mul_zero] at h`；`simp` 会把 `C₀ * x / y` 归一成 `C₀ * (x / y)`（`mul_div_assoc`
  的方向是 `a * b / c = a * (b / c)`），故 `simpa using` 会失败，改用
  `Tendsto.congr' … (mul_div_assoc … ).symm`。
- `Tendsto.congr'` 复合时目标里留 `(f ∘ g) t` 未 β 归约，需先 `simp only [Function.comp_apply]`。
- `Real.log_two_gt_d9` 给的是 `0.6931… < log 2`（**不是** `1 < log 2`）；要 `1 ≤ log 3`
  须用 `Real.exp_one_lt_d9` 得 `e ≤ 3` 再 `log_exp`。要 `log 2 ≤ 1` 用 `Real.log_two_lt_d9`。
- `ht.le` 只对 `LT.lt` 假设合法；`eventually_ge_atTop` 给的是 `LE.le`，不能再 `.le`。

### 验证状态（实测）

- 探针 `/tmp/Check_abj_b.lean`（含 §2abj 全部 19 条）：`lake env lean` **exit 0，0 error，0 warning**，
  `grep -c sorry` = 0。
- 合并后 `wc -l Goldbach/PerronTypeIReduction.lean` = **9771**（合并前 9455，+316 行）。
- 合并后单文件 `lake env lean Goldbach/PerronTypeIReduction.lean`：**exit 0，0 error**；
  16 处 warning 全在既有区段（2528/2536/2537/2641/4064/4693/5378/5381，因新增 import 行号 +1），
  `awk '$2>=9450'` 过滤 §2abj 区段 → **0 warning**。
- 全量 `lake build`：**exit 0，"Build completed successfully (8801 jobs)"**；
  `grep -n error /tmp/build_abj.log` 仅命中 2 条既有 `warning: … namespaces … duplicated`
  （`Chapter12m_FejerGcd.lean:3856/4628` 的 `sharp_error_o`/`sharp_error_tendsto` 命名警告），非错误。
- 全仓库 `grep -rnw sorry --include=*.lean Goldbach/ | wc -l` = **0**。
- `Check.lean`（未跟踪）追加 13 条 §2abj 复验，158 → **172 行 / 111 → 124 条 `#print axioms`**；
  `lake env lean Check.lean` **exit 0**，`grep -c sorryAx` = **0**。逐条依赖集实测：
  - 11 条为 `[propext, Classical.choice, Quot.sound]`（含 `paperShape_tendsto`、
    `kappaL1Major_le_exp_mul_log_sq`、`paperShape_envelope_tendsto`、
    `smoothCoeff_o_of_paperShape`、`smoothLayerSum_o_of_paperShape`）；
  - `Vmin_31_perron_of_paperShape`、`centeredErrorPaperVert_o_of_paperShape` 额外只带
    `pnt_effective`（复用 §2abi/§2abf 已有桥接），
  - **没有任何一条命中 `Vmin_31_perron_axiom / Cmin_o_of_N / Vmin_11_o_of_NL / Vmin_21_o_of_NL`**
    ——命中这 4 个名字的 9 条声明全是既有入口（`Vmin_target_of_smooth`、
    `strong_goldbach_main_assembly_of_smooth` 等）。
- 7 条公理语句逐字在位（`grep -rn "^axiom"` 实测）：`Chapter19_ZeroResidual.lean:644`
  `Vmin_31_perron_axiom`、`:649` `Cmin_o_of_N`、`Chapter20b_TypeITargets.lean:264/268`、
  `PerronTypeIReduction.lean:17/18`、`Literature.lean:206` `pnt_effective`、`:228` `siegel_walfisz`、
  `Chapter9a_VKUniform.lean:47` `vinogradov_korobov_L_bound`。
- 代码 commit `214b04a`；`git status --short` 只剩约定的 4 个未跟踪文件。

### 如实说明：本节没有做的事

1. **`smoothCoeff_o` 仍未被证明**。本节只证明了"纸面形状 ⟹ `smoothCoeff_o`"；
   前提 `hpt`（对 `smoothDiffCoeff` 的逐点界）一条都没有实例化。
2. 真正的解析输入仍是 §2abk：从 Perron 表示 + Vinogradov–Korobov 零点无关区域
   （仓库里以公理 `vinogradov_korobov_L_bound` 形式存在）导出 `‖smoothDiffCoeff N M‖`
   的上界。仓库现状：`convDiag` 只有两条支撑引理，**无任何上界**。
3. `deltaFac` 里 `log t ≤ 0` 的部分（`t ≤ 1`）未作任何声明——所有引理都是 `∀ᶠ`/`atTop` 形式，
   与 `t = logN N → ∞` 复合后不涉及小值域，故无需处理。
4. 本节的常数（`7/24`、`1/24`、`c/2`、`C = 1 + 2/π·9`）只是"存在性 witnesses"，
   不与论文的显式常数挂钩；论文同样只写 `c, C, O(·)`。

### 下一步

1. **§2abk（真正的解析输入，最难）**：证 `‖smoothDiffCoeff N M‖ ≤ C₁·L^s·N·e^{−c·deltaFac L}`。
   需要 (a) `convDiag`/`epsilonMPole` 的围道表示 + (b) `vinogradov_korobov_L_bound` 提供的
   `L`-函数零点无关区域；若受 `c = 3, T = N·logN` 截断（§2abg 记录的障碍）阻塞，
   须先探针验证并如实记录，不得擅自改 §2abd–§2abh 的等价链。
2. 在此之前，`Vmin_31_perron_axiom` **仍未消除**，目标未完成。

---

## §2abk — 把 §2abj 的抽象假设换成论文 Prop 18.4b 的逐字 display（新命名缺口 `prop184b_smoothLayer`）

**位置**：`Goldbach/PerronTypeIReduction.lean:9772–10333`（本次 +564 行，文件 9771 → 10335 行）。

### 编号说明（自我更正）

§2abj 末尾"下一步"第 1 条把"真正的解析输入"预告为 **§2abk**。实际落地的 §2abk
是它前面缺的一步：§2abj 的 `hpt`（"paper shape"）只是我为了串链条而**抽象出来的假设**——
论文从不以 `‖c‖ ≤ C₁·L^s·N·e^{−c₀·deltaFac L}` 这种"单一包络"形状陈述它，
而是以 Prop 18.4b 的**两项逐点 display** 陈述。若直接拿 `hpt` 当缺口，审计文档会出现
"缺口对应论文某命题"的不实暗示。所以本节先把论文**逐字**的 display 包装成具名 Prop，
再证明它 ⟹ `hpt`。真正的解析输入（即论文对 Prop 18.4b 的五类证明本体）仍是未开始的下一节，
记为 **§2abl**。

### 论文原文（`/home/zhoujifeng/code/goldbach/Goldbach.txt:2470–2474`，display 逐字）

> **Proposition 18.4b (coefficient-level control of the difference term)**.
> `|ε_M| ≪ L^{O(1)} ( M^{1−δ} + |M_1(U)| L log(1+N/M) / log²M )`
> (`δ = c(log M)^{−2/3}(log log M)^{−1/3}`); the `(3,3)` case is of the same type. Hence
> `Σ_{|k|≤N} |κ(k)| |ε_{N+k}| ≪ L^{O(1)}(N^{1−δ}PL² + |M_1(U)|PL) = N·e^{L^{1/4} − cL^{1/3}(log L)^{−1/3}} L^{O(1)} = o(N/L).`

**更正记录**：本条最初写的是"该命题在论文里没有证明"。**这是错的**，已核实并改正——
论文对 Prop 18.4b 给了完整的五类证明，`Goldbach.txt:2472–2516`，以 `□`（2516 行）收尾：
统一形式 `|E^{prod}(t)| ≤ C L^C (1 + |M₁(U)| log(1/t)) t^{−2+δ(t)}`，随后
"First class"（2480–2486：Mellin 字典 `∫_{1/N}^1 t^{s-1}t^{−a}dt = (1−N^{a−s})/(s−a)`
⟹ `ε_M^{(1)} ≪ L^{O(1)}M^{1−δ}`）、"Second class"（2488–2494：⟹
`ε_M^{(2)} ≪ |M₁(U)| L log(1+N/M)/log²M · L^{O(1)}`）、第三/四/五类（2496–2500，
`≤0` 处极点被 `1/Γ(s)` 消掉、`t≥1` 段指数衰减、`[0,1/N]` 段解析），
2502 行明确写出 **"Combining gives: `|ε_M| ≪ L^{O(1)}(M^{1−δ} + |M₁(U)|L log(1+N/M)/log²M)`"**，
2504–2514 用 Corollary 17.2（`Σ|κ(k)| ≪ PL²`）分段求和并用 Vinogradov–Korobov
（论文注 2514：`\frac14<\frac13, Vin…`）得 `= o(N/L)`。

所以正确的说法是：**论文有证明，仓库里一行都没有**。`prop184b_smoothLayer` 的
Lean 证据数量目前为 **0**——它不是"论文没证的空洞缺口"，而是"论文证了、我们还没形式化的
五类逆换字典论证"，其规模远超 §2abk 本节所做的指数核算。它的解析输入
（`(18.1)(18.2)` 的 strict remainder、矩尾部 `M₁(U)` 结构、Lemma 18.4a 的"只含 `[1/N,1]` 段"、
Theorem 3.19 的 `|M₁| ≪ e^{−cL^{1/8}}`、以及仓库里仍是公理的
`vinogradov_korobov_L_bound`）在本仓库**全部无上界**。因此
`prop184b_smoothLayer` 现在与 `Vmin_31_perron_axiom` 一样是**未证前提**，本节绝不声称证过它。

另需注意论文自身的一处不一致：display（2472）与 2502 行的界写
`δ = c(log M)^{−2/3}(log log M)^{−1/3}`，而 2478 行的"统一形式"写
`δ(t) = c(log(1/t))^{−2/3}`（**少了 `(log log)^{−1/3}` 因子**）。两者在 `t ~ 1/M` 下不等价，
后者更大 ⟹ `M^{1−δ}` 更小 ⟹ 结论更强。本节 Lean 侧一律采用**display 版本**
（带 `log log` 因子，即较弱的 δ、较易证的界），定义见 `vkDelta`。

### 交付（21 个声明，全部无条件、无 `sorry`）

| 声明 | 内容 |
|---|---|
| `log_two_ge_half` | `1/2 ≤ log 2`（`log²M ≥ 1/4` 的原子） |
| `sqrt_N_eq_exp_half_logN` | `√N = exp(L/2)`，`0 < N` |
| `deltaFac_le_self` | `exp 1 ≤ t → deltaFac t ≤ t` |
| `half_deltaFac_le_deltaFac_of_between` | `4 ≤ t, t/2 ≤ u ≤ 2t → (1/2)deltaFac t ≤ deltaFac u` |
| `vkDelta` (def) | `c / (max 1 log x)^{2/3} / (max 1 log log x)^{1/3}` = 论文的 δ |
| `vkDelta_nonneg` | `0 ≤ c → 0 ≤ vkDelta c x`（对**任意**实数 x） |
| `vkDelta_mul_log` | `x ≥ e^e → vkDelta c x · log x = c · deltaFac (log x)` |
| `deltaFac_nonneg` | `1 ≤ t → 0 ≤ deltaFac t` |
| `eventually_four_log_le_sqrt` | `∀ᶠ t, 4 log t ≤ √t` |
| `eventually_two_logN_le_sqrt` | `∀ᶠ N, 2L ≤ √N` |
| `eventually_two_mul_logN_le_paperDecay` | `∀ᶠ N, 2L + 2 ≤ N·e^{−c₀ deltaFac L}` |
| `eventually_rpow_one_sub_vkDelta_le_paperShape` | `∀ᶠ N ∀ M, 2 ≤ M ≤ 2N → M^{1−δ(M)} ≤ 2N·e^{−c₀ deltaFac L}` |
| `prop184b_smoothLayer` (def) | **具名缺口**：`‖smoothDiffCoeff N M‖ ≤ C·L^C(M^{1−δ(M)} + |M₁(U)|L log(1+N/M)/log²M)` |
| `eventually_abs_M1U_paramP_lt_one` | `∀ᶠ N, |M₁(U(N))| < 1` |
| `eventually_log_one_add_div_le_logN` | `∀ᶠ N, ∀ M ≥ 2, log(1+N/M) ≤ L` |
| `eventually_second_term_le` | `∀ᶠ N ∀ M ≥ 2,` display 第二项 `≤ 4L²` |
| `hpt_of_prop184b` | `prop184b_smoothLayer c →` §2abj 的 `hpt`，`s = C+2, C₁ = 6C` |
| `smoothCoeff_o_of_prop184b` | 同上 ⟹ 系数 `o(N/L)` |
| `smoothLayerSum_o_of_prop184b` | 同上 ⟹ 层和 `o(N/L)` |
| `Vmin_31_perron_of_prop184b` | 同上 ⟹ `V_𝔪^{(3,1)} − R₁ = o(N/L)` |
| `centeredErrorPaperVert_o_of_prop184b` | 同上 ⟹ 中心化误差 `o(N/L)` |

### 证明要点

1. **恒等式桥**：论文的 `δ log M` 恰是 `c·deltaFac(log M)`（`vkDelta_mul_log`），
   于是 `M^{1−δ} = M·e^{−δ log M} = M·e^{−c·deltaFac(log M)}`，
   这与 §2abj 的"纸面形状"字面对齐。`max 1` 截断只在 `x < e^e` 时生效，
   而所有结论都是 `∀ᶠ`，`log M ∈ [L/2, 2L]` 且 `L ≥ 4`，截断自动失效——
   但有了截断才能无条件声明 `vkDelta_nonneg`（否则 `Real.rpow` 的负底无定义/符号不可控）。

2. **两段论证**（`eventually_rpow_one_sub_vkDelta_le_paperShape`，取 `c₀ = min(c/2) 1/2`）：
   - `M ≤ √N`：`δ ≥ 0` 给出 `M^{1−δ} ≤ M ≤ √N = N·e^{−L/2} ≤ N·e^{−c₀ deltaFac L}`
     （末步用 `deltaFac_le_self` + `c₀ ≤ 1/2`）。
   - `M > √N`：与 `M ≤ 2N` 合并得 `log M ∈ [L/2, 2L]`（dyadic window），
     `half_deltaFac_le_deltaFac_of_between` 给 `deltaFac(log M) ≥ (1/2)deltaFac L`，
     于是 `M^{1−δ} ≤ M·e^{−(c/2)·(1/2)deltaFac L} ≤ 2N·e^{−c₀ deltaFac L}`。
   两段共用的 `2` 因子（`M ≤ √N ≤ N ≤ 2N`）被 `2N` 吸收，避免讨论 `N` 的奇偶/整数性。

3. **第二项吸收**（`eventually_second_term_le`）：`|M₁| < 1`、`log(1+N/M) ≤ L`、
   `log²M ≥ (1/2)² = 1/4` ⟹ `≤ 4L²`。再喂 `1 ≤ N·e^{−c₀ deltaFac L}`
   （由 `eventually_two_mul_logN_le_paperDecay` 与 `2L+2 ≤ …`、`L ≥ 0` 得）把
   `4L² ≤ 4L²·(N·e^{−c₀ deltaFac L})` 并入同一包络。最终
   `C·L^C·(2N·E + 4L²·(N·E)) ≤ 6C·L^{C+2}·N·E`，即 `s = C+2, C₁ = 6C`。

### 本窗口的 Lean 坑（新增，供后续复用）

- `Real.rpow_one_sub` **在本快照不存在**；用 `Real.rpow_sub (hx : 0 < x) y z` 或
  `Real.rpow_sub_one (hx : x ≠ 0) y`。
- `rw [← lemma]` 会重写**所有**匹配实例，含嵌套的：`rw [← Real.exp_log]` 会把
  `logN N` 内部的 `(N : ℝ)` 变成 `Real.log (Real.exp (Real.log ↑N))`，后续 `ring` 崩。
  改用项级构造 `congrArg (fun z => z * exp (−(L/2))) hN.symm`。
- `obtain ⟨h⟩ := <某 ∀ᶠ 项>` 报 "rcases … is not an inductive datatype"——
  `Filter.Eventually` 不是结构体，只能写 `have h := …`。
- `Tendsto.eventually` 第二参要 `eventually_ge_atTop (4 : ℝ)`（`≤`），
  给 `eventually_gt_atTop`（`<`）类型不符。
- `rw [← Real.rpow_natCast x 2]` 会把 `^2` 变成 `^↑2`，令后续 `rw` 失配；
  改成 `rw [show (x^2 : ℝ) = x^(2:ℝ) from (Real.rpow_natCast x 2).symm, ← Real.rpow_add …]`。
- rw 之后 `exact le_rfl` 可能触发 "typeclass instance problem is stuck (Preorder ?m)"；
  用 `refine le_of_eq ?_; rw […]; ring`。
- `div_le_one_of_le` 不存在；用 `(div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr …`。

### 实测验证状态

- `lake env lean /tmp/Check_abk3.lean`（546 行，含全部 21 个声明）：**exit 0，0 error，0 sorry**；
  唯一 warning 是包外 "repository … has local changes"。
- `lake env lean Goldbach/PerronTypeIReduction.lean`：**exit 0，0 error**。
- 完整 `lake build`：**exit 0，`Build completed successfully (8801 jobs)`**；
  §2abk 区段（9770 行以后）**0 条 warning**；全仓 grep "error" 只命中
  `Chapter12m_FejerGcd.lean:3856/4628` 两条既有 namespace-duplication warning。
- `Check.lean`（未跟踪）追加 12 条 `#print axioms` 后 `lake env lean Check.lean`：
  **exit 0，输出中 `sorryAx` 出现 0 次**。§2abk 新定理的依赖集为
  - `vkDelta_mul_log / deltaFac_nonneg / eventually_four_log_le_sqrt / eventually_two_logN_le_sqrt / eventually_two_mul_logN_le_paperDecay / eventually_rpow_one_sub_vkDelta_le_paperShape`：
    `[propext, Classical.choice, Quot.sound]`（**完全独立于任何 Goldbach 公理**）；
  - `eventually_second_term_le / hpt_of_prop184b / smoothCoeff_o_of_prop184b / smoothLayerSum_o_of_prop184b / Vmin_31_perron_of_prop184b / centeredErrorPaperVert_o_of_prop184b`：
    `[pnt_effective, propext, Classical.choice, Quot.sound]`。
  `Vmin_31_perron_axiom`、`Cmin_o_of_N`、`Vmin_11_o_of_NL`、`Vmin_21_o_of_NL`、
  `siegel_walfisz`、`vinogradov_korobov_L_bound` **均未被新链路命中**。
- `grep -rnw sorry --include=*.lean Goldbach/` = **0**；`git diff` 为
  **564 insertions / 0 deletions**，`Chapter19_ZeroResidual.lean` 未改动，
  `Vmin_31_perron_axiom` 语句逐字在位（该文件 644 行）。

### 本节没有做的事

1. **没有证 `prop184b_smoothLayer`**。仓库里 `smoothDiffCoeff N M`
   （`Chapter19c_V31Difference.lean:31`）`= convDiag N M − zeroResidueCoeff N M − epsilonMPole N M`，
   三者都只有"存在性/恒等式"引理，**没有任何上界**。所以这条 Prop 现在在仓库中
   的证据数量为 0——它是我按论文 Prop 18.4b **新建的具名缺口**，不是既有定理。
2. **没有消除 `Vmin_31_perron_axiom`**。`Vmin_31_perron_of_prop184b` 是
   `(0 < c) → prop184b_smoothLayer c → Tendsto …`，前提未证；公理原样保留。
3. **没有把 `prop184b_smoothLayer` 与 §2abf/§2abg 的围道缺口 `contourShift_o`、
   `diagDefect_o` 挂钩**。论文声称 Prop 18.4b 由"逆换词典 + 逐类核对"得到，
   这条路径等价于 `diagDefect_o`（§2abf 已证 `diagDefect_o ↔ Vmin_31_perron_axiom` 侧的等价性），
   但 `prop184b_smoothLayer ⟷ diagDefect_o` 的双向归约**未做**。
4. 本节常数（`2`、`4`、`6`、`1/2`、`min(c/2)(1/2)`）只是存在性 witness，
   不与论文的显式 `c, C, O(·)` 挂钩；论文本身也不给显式常数。

### 下一步

1. **§2abl（路线已按论文更正）**：证 `prop184b_smoothLayer`。论文的证明是 **`t` 域五类分解 +
   Mellin 字典**（`Goldbach.txt:2472–2516`），不是先做 `M` 域围道移动。因此第一步应是：
   (a) 在 Lean 里造出 `E^{prod}(t) = 𝓔₁(t)𝓛₃(t) − 𝓔̃₁(t)𝓛̃₃(t)` 及其五类拆分
   （需要仓库里有 `𝓔₁, 𝓛₃` 的函数级定义——**先探针确认它们是否存在**）；
   (b) 证字典引理"若 `|E(t)| ≤ C·t^{−2+δ}` 于 `t ∈ [1/N,1]`，则其系数
   `|ε_M| ≤ C'·L^{O(1)}·M^{1−δ}`"，即把
   `∫_{1/N}^1 t^{s−1}t^{−a}dt = (1−N^{a−s})/(s−a)` 的极点部分反演成 `M^{a−1}`；
   (c) 逐类代入 `(18.1)(18.2)` 的 strict remainder（`O(t^{−1+δ}(log)^{O(1)})`）
   与矩尾部 `|M₁(U)|` 结构。
   仓库早前记录的 `c = 3, T = N·logN` 截断障碍属于**等价的 `M` 域路线**，
   若 (a) 的 `t` 域定义不存在，则退回 `M` 域并如实记录死路。
   **一律先用 `/tmp/Check_*.lean` 探针验证可行性**；不得为凑成而削弱 §2abf–§2abj 的等价链。
2. 备选：证 `prop184b_smoothLayer → diagDefect_o`（或反向）之一，
   把新缺口并入 §2abf 已建立的等价类，从而说明"缺口没有变多"。
3. 在 1 或 2 成功之前，`Vmin_31_perron_axiom` **仍未消除**，目标未完成。

---

## §2abl — 论文的 `ε_M^smooth` 与仓库的 `smoothDiffCoeff` **差一份零点残差**（对 §2abk 的更正 + 忠实版缺口）

**位置**：`Goldbach/PerronTypeIReduction.lean:10354–10635`（本次 +301 行，文件 10335 → 10636 行）。

### 触发原因：§2abk 的"逐字"说法是不实断言，必须更正

§2abk 的节标题与 `prop184b_smoothLayer` 的 docstring 都写着"论文 display 的**逐字**包装"。
核对论文后发现**这句是错的**：

- `Goldbach.txt:2448`：`\varepsilon_M = \varepsilon_M^{pole} + \varepsilon_M^{smooth}`
  —— **只有两项**，没有第三个 `Z`。
- `Goldbach.txt:2450`：
  `ε_M^pole = −(M₁(U)+c₀/L)M + (M₁/L)M log M − c₃M₁(U)log M + g₀ + Σ_{|γ|≤T}(m_ρ/(Lρ))M^ρ − Σ_{|γ|≤T}c₃m_ρM^{ρ−1}`
  —— 那个 `Σ_ρ (m_ρ/(Lρ))M^ρ` **已经在 `ε_M^pole` 里面**。
- 而仓库 `Chapter19c_V31Difference.lean:31` 定义
  `smoothDiffCoeff N M = convDiag N M - zeroResidueCoeff N M - epsilonMPole N M`，
  其中 `zeroResidueCoeff N M = ∑ ρ ∈ zetaZeros, (m_ρ/(Lρ))·M^ρ`
  （`Chapter19c_V31Difference.lean:26`）**与 `epsilonMPole` 的第五项逐字相同**。
  也就是说零点残差被减了**两次**。

本节不靠读注释断言这件事，而是把它证成定理：

```
epsilonMPole_eq_explicit_add_zeroResidueCoeff (N M) :
    epsilonMPole N M = epsilonMPoleExplicit N M + zeroResidueCoeff N M
smoothDiffCoeff_eq_paperEpsilonSmooth_sub_zeroResidueCoeff (N M) :
    smoothDiffCoeff N M = paperEpsilonSmooth N M - zeroResidueCoeff N M
paperEpsilonSmooth_eq_smoothDiffCoeff_add_zeroResidueCoeff (N M) :
    paperEpsilonSmooth N M = smoothDiffCoeff N M + zeroResidueCoeff N M
```

其中 `epsilonMPoleExplicit` 是 `epsilonMPole` 去掉 `Σ_ρ (m_ρ/(Lρ))M^ρ` 的那五项，
`paperEpsilonSmooth N M := convDiag N M - epsilonMPole N M` 才是论文的 `ε_M^smooth`。
三条都用 `unfold` + `ring` 直接闭合（把 `∑ ρ ∈ zetaZeros, …` 当作环的原子即可，
两处求和项**语法相同**，所以 `ring` 认得）—— 这是本节唯一"零成本但价值最高"的部分。

### 交付（13 个声明，全部无条件、无 `sorry`）

| 声明 | 内容 |
|---|---|
| `paperEpsilonSmooth` (def) | 论文的 `ε_M^smooth` = `convDiag − epsilonMPole` |
| `epsilonMPoleExplicit` (def) | 论文 `ε_M^pole` 中**除**零点残差外的五项 |
| `epsilonMPole_eq_explicit_add_zeroResidueCoeff` | `epsilonMPole` 里确实含有一份 `zeroResidueCoeff` |
| `smoothDiffCoeff_eq_paperEpsilonSmooth_sub_zeroResidueCoeff` | 双重减法的定理形式 |
| `paperEpsilonSmooth_eq_smoothDiffCoeff_add_zeroResidueCoeff` | 同上的反向 |
| `prop184b_smoothLayer_paper` (def) | **忠实版具名缺口**：论文 display 作用于 `paperEpsilonSmooth` |
| `zeroResidue_paperShape` (def) | **多出来的那份缺口**：`‖Z N M‖ ≤ C·L^C·N·e^{−c·deltaFac L}` |
| `hpt_paper` | `prop184b_smoothLayer_paper c →` §2abj 形状的逐点界（对 `paperEpsilonSmooth`） |
| `hpt_of_prop184b_paper` | 上者 + `zeroResidue_paperShape c₂` ⟹ 对 `smoothDiffCoeff` 的 §2abj `hpt` |
| `smoothCoeff_o_of_prop184b_paper` | ⟹ §2abi `smoothCoeff_o` |
| `smoothLayerSum_o_of_prop184b_paper` | ⟹ §2abi `smoothLayerSum_o` |
| `Vmin_31_perron_of_prop184b_paper` | ⟹ `V_𝔪^{(3,1)} − R₁ = o(N/L)` 的语句本身（不含公理） |
| `centeredErrorPaperVert_o_of_prop184b_paper` | ⟹ Appendix-B 围道缺陷 |

### `hpt_of_prop184b_paper` 的合并核算

两条缺口给出的是**不同衰减率**（`c₁` 与 `c₂`）和**不同幂指数**（`s₁` 与 `C₂`）的包络，
必须折到一个公共包络上才能相加。取
`s = max s₁ C₂`、`c₀ = min c₁ c₂`、`C = C₁ + C₂`：

- 幂次：`logN N ≥ 1`（`N ≥ e` 之后）⟹ `Real.rpow_le_rpow_of_exponent_le` 把
  `L^s₁ ≤ L^s`、`L^C₂ ≤ L^s`。
- 衰减：`deltaFac (logN N) ≥ 0`（`deltaFac_nonneg`，`L ≥ 1`）且 `c₀ ≤ c₁, c₂`
  ⟹ `−c₁·δF ≤ −c₀·δF` ⟹ `exp(−c₁δF) ≤ exp(−c₀δF)`（`Real.exp_le_exp`）。
- 合并：`‖smoothDiffCoeff‖ = ‖paper − Z‖ ≤ ‖paper‖ + ‖Z‖ ≤ C₁X + C₂X = (C₁+C₂)X`。

**没有证** `prop184b_smoothLayer_paper` 与 §2abk 的 `prop184b_smoothLayer` 之间的任何蕴含关系：
二者断言的对象相差 `Z`，而 `Z` 是否小**一无所知**。所以仓库现在有**两条平行的解析路线**
（§2abk 一条假设、§2abl 两条假设），都能到 `Vmin_31_perron`，彼此不互推。

### 本窗口的 Lean 坑（新增）

- `∃ C, 0 < C ∧ ∀ᶠ N, ∀ M, …` 只能 `obtain ⟨C, hC, h⟩`（**3** 个量）；
  把它当 6 元组 `obtain ⟨s₂, c₂', C₂, …⟩` 会报
  "`rcases` failed: `right✝ : atTop.1 …`"——`∀ᶠ` 不是归纳类型，rcases 往里钻。
- `refine le_trans (le_of_eq (by ring)) ?_` 会留下 unsolved goals：`?b` 还没定，
  `ring` 无从猜等式。必须先 `have h1r : A = A' := by ring` 再 `le_trans (le_of_eq h1r)`。
- `mul_le_mul_of_nonneg_right (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c`，
  `mul_le_mul_of_nonneg_left  (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b`——
  想把 `↑N * E₁ ≤ ↑N * E₂` 证出来必须用 **left**（`c = ↑N`），用 right 会得到
  `E₁ * ↑N ≤ E₂ * ↑N` 而类型不符。
- Lean 的 `*` 左结合：`C * L^s * (N : ℝ) * E` 是 `((C*L^s)*N)*E`，
  而 `C * L^s * ((N : ℝ) * E)` 是 `(C*L^s)*(N*E)`——**两者语法不同**，
  `le_trans` 直接对接会失败。统一成其中一种（本节统一成右结合带括号那版），
  只在最后一步用 `ring` 展开回目标形状。
- `ring` 把 `∑ ρ ∈ s, f ρ` 与 `epsilonMPole N M` 这类不可分解项当原子，
  因此"两处求和逐字相同"的恒等式 `ring` 就能证——**不需要** `simp [Finset.sum]`。

### 实测验证状态

- `lake env lean /tmp/Check_abl1.lean`（272 行）：**exit 0 / 0 error / 0 sorry**，
  8 条 warning 全是包外 "repository … has local changes"。
- 合并后 `lake env lean Goldbach/PerronTypeIReduction.lean`：**exit 0 / 0 error**；
  10300 行以后（含 §2abl 全节）**0 条 warning**。
- 13 个新名字全仓库 `grep -rw` 命中数均为 **0**（无重名）。
- `Chapter19c_V31Difference.lean` / `Chapter18_PoleCancellation.lean` **未改动**，
  既有 `smoothDiffCoeff` 定义与 §2dd–§2abk 的全部定理原样保留
  （改动只在注释/docstring 与新增声明）。

### 本节没有做的事

1. **没有改 `smoothDiffCoeff` 的定义**。双重减法只在 §2abl 被**记录**，没有被"修正"——
   该定义被 §2dd/§2ee（`smoothLayer_sum_eq_pair_sub_residues`，PTIR:2054）等一大批已证定理引用，
   改定义会使这些语句整体改变，属于另一件事，须先征得用户同意。
2. **没有证 `prop184b_smoothLayer_paper`，也没有证 `zeroResidue_paperShape`**。
   后者的无条件粗糙界都没做：需要 `‖(M:ℂ)^ρ‖ = M^{ρ.re}` 这类引理
   （本快照里 `Complex.norm_cpow` / `Complex.abs_cpow` 都**不存在**，尚未找到正确名字），
   且 `zetaZeroMult` 是 `opaque`（`Chapter18_PoleCancellation.lean:53`），
   仓库对 `m_ρ` 没有任何约束，故连 `Σ|m_ρ|` 的显式界都不可能给出。
3. **没有说明哪一条路线更接近论文**。§2abk 版作用在 `ε^smooth − Z` 上；
   §2abl 版作用在 `ε^smooth` 上但额外要 `Z` 的界。二者都不等于论文——
   论文只谈 `ε^smooth`（`Goldbach.txt:2466` "The smooth layer `ε_M^smooth` is handled by …
   the `ε_M` bound of Proposition 18.4b"），所以**§2abl 的读法才是论文的原意**，
   §2abk 的读法是本仓库定义选择的产物。
4. `Vmin_31_perron_axiom` 仍未消除；`Cmin_o_of_N`、`Vmin_11_o_of_NL`、`Vmin_21_o_of_NL`、
   `pnt_effective`、`siegel_walfisz`、`vinogradov_korobov_L_bound` 原样在位。

### 下一步

1. 决定 `smoothDiffCoeff` 的双重减法**是否算 bug**：若按论文应为 `convDiag − epsilonMPole`，
   则 §2dd–§2abk 里凡是声称该对象就是"论文光滑层"的注释都应改为"论文光滑层减一份 `Z`"
   （本节已改 `prop184b_smoothLayer` 的 docstring 与 §2abk 节标题）。是否改定义等用户定夺。
2. **§2abm**：补 `‖zeroResidueCoeff N M‖` 的无条件粗糙界（先把 `norm_M_cpow` 这类引理找出来），
   把"为什么 `N·polylog` 级别的界**不足以**吸收进 `N·e^{−c₀δF}`"写成定理——
   即说明 `zeroResidue_paperShape` 确实需要零点无关区域，不是我们偷懒。
3. **§2abn**：论文的 `t` 域五类逆换字典（`Goldbach.txt:2472–2516`）。
   仓库已有 `Goldbach/PerronProductDecomposition.lean`（199 行）：
   `Eprod N t = E1t N t * L3t N t`、三类拆分
   `Eprod_eq_mean_add_three_classes`、`segmentMellin N f s = ∫_{1/N}^1 t^{s−1}f(t)dt`
   与 `segmentMellin_Eprod_sub_{mean,main}`。**下一步从这条线接**，
   而不是从 `convDiag` 的围道表示接。

---

## §2abm：把 §2abk/§2abl 的具名缺口接到底层目标链上，`Vmin_31_perron_axiom` 从依赖集里退出

提交：`937f97f`（`Goldbach/PerronTypeIReduction.lean` +168 行，纯追加，0 删除）
与随后的注释更正提交。文件行数 10636 → **10805**。`end Goldbach.TypeIReduction` 现在在 10805。

### 编号说明（自我更正）

§2abl 的"下一步"第 2 条把 **§2abm** 预留给了 `‖zeroResidueCoeff N M‖` 的无条件粗糙界。
实际执行时改成了本节（链式再导出），原因是：该粗糙界需要先找到本快照里
`‖(M:ℂ)^ρ‖ = M^{ρ.re}` 的引理名（§2abl 已记录 `Complex.norm_cpow`、`Complex.abs_cpow`、
`norm_cpow`、`Complex.norm_eq_abs` 四个候选**都不存在**），是有阻塞的探索；而链式再导出只用
已经证好的定理，且**直接产生目标要求的可度量结果**——公理从依赖集消失。
因此原第 2 条改编号为 **§2abn**，原第 3 条（`t` 域五类逆换字典）改编号为 **§2abo**。

### 为什么这件事能做（接口勘察，全部实测）

下游每一条目标定理都把 Perron 侧结论当作**参数**接收，而不是内部引用公理：

| 定理 | 位置 | 签名里的 Perron 参数 |
|---|---|---|
| `Vmin_31_target`（Thm 19.6） | `Chapter19_ZeroResidual.lean:656` | `(hZ : ∀ρ∈zetaZeros, 0<ρ.re∧ρ.re<1)`、`(hperron : Tendsto ‖VminComp…3 1 − R1 N‖/…)` |
| `Vmin_o_bound_proof`（Thm 21.1） | `Chapter20b_TypeITargets.lean:2384` | 同上两参 |
| `Vmin_div_log_tendsto`（Thm 21.7 输入） | 同文件 :2600 | 同上两参 |
| `constant_fraction_Vmin`（Thm 21.4） | 同文件 :2527 | `(hV : Tendsto ‖Vmin (majorArcs N) N‖/((N:ℝ)/logN N))` |
| `fluctuation_bound`（Prop 17.10） | 同文件 :1471 | 同上 |
| `strong_goldbach_from_Vmin_Cmin`（Thm 21.3） | `PerronTypeIReduction.lean:3154` | `hV` + `hC` |
| `Vmin_o_bound_of_typeI_components` | `PerronTypeIReduction.lean:3027` | `h11 h21 h31` |

而临界带输入 `zeta_zeros_critical_strip`（`Chapter19_ZeroResidual.lean:582`）是**真定理**，
`#print axioms` 里只有 `[propext, Classical.choice, Quot.sound]`。
§2abk 的 `Vmin_31_perron_of_prop184b` 与 §2abl 的
`Vmin_31_perron_of_prop184b_paper` 恰好给出 `hperron` 参数的**语句本体**。
三条事实拼起来，替换是机械的。

### 交付清单（16 条定理，无条件、无占位证明）

**更正记录**：本节的节头注释与提交 `937f97f` 的正文最初写作"14 条定理"，实测为 **16 条**
（两条路线各 8 条）。计数用的是
`awk 'NR>=10637 && NR<=10805' Goldbach/PerronTypeIReduction.lean | grep -c "^theorem "`，
它给出 17——多出的 1 行是节头注释里以 `theorem (` 开头的一句散文，
真正的定理数是 16；更硬的证据是 `Check.lean` 里 16 条 `#print axioms`
**全部解析成功**（无 unknown constant）。PTIR 节头注释已改为 16 并附同一更正；
提交信息按"已提交的不改"原则保留原样，此处记录差异。

单假设路线（§2abk 的 `prop184b_smoothLayer c`，`0<c`）：
1. `Vmin_31_target_of_prop184b` := `Vmin_31_target zeta_zeros_critical_strip (Vmin_31_perron_of_prop184b c hc h)`
2. `Vmin_target_of_prop184b` := `Vmin_o_bound_proof zeta_zeros_critical_strip (…)`
3. `Vmin_target_of_prop184b_and_TypeI (c) (hc) (h) (h11) (h21)` := `Vmin_o_bound_of_typeI_components h11 h21 (Vmin_31_target_of_prop184b …)`
4. `Vmin_div_log_tendsto_of_prop184b`
5. `constant_fraction_Vmin_of_prop184b` := `constant_fraction_Vmin (Vmin_target_of_prop184b …)`
6. `fluctuation_bound_of_prop184b` := `fluctuation_bound (Vmin_target_of_prop184b …)`
7. `strong_goldbach_from_prop184b`（再加 `h11 h21 hC` 三个参数）
8. `strong_goldbach_main_assembly_of_prop184b` := 第 7 条用 `Vmin_11_o_of_NL`、`Vmin_21_o_of_NL`、`Cmin_target` 实例化

双假设路线（§2abl 的 `prop184b_smoothLayer_paper c ∧ zeroResidue_paperShape c₂`）：
9–16. 同名加 `_paper` 后缀的**八个**对应版本（`…_paper_and_TypeI` 亦含）。

### 依赖集实测（`Check.lean` 追加 16 条 `#print axioms`，输出 `/tmp/check_abm_out.txt`）

**16/16 全部不含 `Vmin_31_perron_axiom`。** 去掉 Mathlib 三条基础公理后剩下的依赖：

| 新定理 | 剩余依赖 |
|---|---|
| `Vmin_31_target_of_prop184b{,_paper}` | `pnt_effective` |
| `Vmin_target_of_prop184b{,_paper}`、`Vmin_div_log_tendsto_of_prop184b{,_paper}`、`constant_fraction_Vmin_of_prop184b{,_paper}`、`fluctuation_bound_of_prop184b{,_paper}` | `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL`, `pnt_effective` |
| `Vmin_target_of_prop184b_and_TypeI{,_paper_and_TypeI}` | `pnt_effective` |
| `strong_goldbach_from_prop184b{,_paper}` | `pnt_effective`, `siegel_walfisz`, `VK.vinogradov_korobov_L_bound` |
| `strong_goldbach_main_assembly_of_prop184b{,_paper}` | `Cmin_o_of_N`, `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL`, `pnt_effective`, `siegel_walfisz`, `VK.vinogradov_korobov_L_bound` |

对照（同一份 `#print axioms` 输出，161 条检查）：仍然依赖 `Vmin_31_perron_axiom` 的
命名列出如下，**恰好 6 条**（加公理自身那条自检共 7 次命中）——
`Vmin_31_target_unconditional`、`Vmin_target`（`Chapter20b_TypeITargets.lean:2481`）、
`Vmin_div_log_tendsto_unconditional`（:2661）、`constant_fraction_Vmin_unconditional`（:2668）、
`fluctuation_bound_unconditional`（:2681）、`strong_goldbach_main_assembly`。
本节**没有**改动它们，只是并列给出了不需要该公理的版本。

**更正记录**：§2abl 一节的审计（以及上一轮总结）把
`Goldbach.TypeIReduction.Vmin_target_of_smooth_and_TypeI` 也算作"仍依赖该公理"，
本次实测否定了这一条：它走 `Vmin_31_perron_of_smooth_route`（§2abf 的 `smoothLayerSum_o` 路线），
依赖集里**没有** `Vmin_31_perron_axiom`。因此该公理的下游命中数是 6 条而非 8 条。

### 证明要点与坑

- 16 条全是**一行项应用**，没有新战术难点；风险在**类型写法**必须与源定理结论逐字一致，
  因此所有结论类型都直接从定义处复制（例如 `fluctuation_bound` 的结论里
  `Filter.Tendsto … Filter.atTop (nhds 0)` 是**全限定**的，而 `Vmin_o_bound_proof` 的结论是
  未限定的 `Tendsto … atTop`）。探针 `/tmp/Check_abm1.lean` 首次运行即 EXIT=0、0 error。
- 探针里 `namespace T15` + `open Goldbach.TypeIReduction`；合并进
  `namespace Goldbach.TypeIReduction` 后，`Vmin_31_target` 等顶层名字不会被
  `Goldbach.TypeIReduction.*` 遮蔽（新名一律带 `_of_prop184b` 后缀，合并前逐名
  `grep -rw` 命中为 0）。
- 节头注释里写了 "no `sorry`" 会让全仓 `grep -rnw sorry` 出现 1 次命中（反引号/连字符都算词边界），
  已改为 "every proof closed, no placeholder"，全仓 `grep -rnw sorry` 现为 **0**。

### 实测验证状态

- 探针 `/tmp/Check_abm1.lean`（129 行 body）：`lake env lean` **EXIT=0，0 error**，
  仅 8 条 `.lake/packages/*` 包外 "has local changes" 警告（`/tmp/abm1_out.txt`）。
- 合并后 `Goldbach/PerronTypeIReduction.lean` 单文件：`lake env lean` **EXIT=0，0 error**，
  10600 行以后 **0 warning**（`/tmp/ptir_abm.txt`）。
- 全量 `lake build`：两次 **BUILD_EXIT=0 / "Build completed successfully (8801 jobs)"**
  （`/tmp/build_abm.txt`、`/tmp/build_abm3.txt`，后者为注释更正后复跑）。
  输出里 PerronTypeIReduction 的 warning 行号均 ≤ 5381，即本节新增 0 条。
- `grep -rnw sorry --include=*.lean Goldbach/` = **0**；`Check.lean` 的 161 条
  `#print axioms` 输出里 `sorryAx` = **0**（`/tmp/check_abm_out2.txt`）。
- `git diff --stat` 提交前显示 `1 file changed, 168 insertions(+)`，**0 deletions**，
  即六个保留的公理语句一字未动。
- 提交后 `git status --short` 只剩约定的 4 个未跟踪文件
  （`Chapter12n_VminMajor.lean.bak`、`Check.lean`、`Goldbach/_frag2.lean`、
  `Goldbach/_frag_remainder.lean`）。

### 本节没有做的事

1. **没有证明任何缺口**。`prop184b_smoothLayer`、`prop184b_smoothLayer_paper`、
   `zeroResidue_paperShape` 一条都没证；本节 16 条全是条件式再导出，
   不能作为任何目标界已被证明的依据。
2. **没有删除或削弱 `Vmin_31_perron_axiom`**。语句原样在 `Chapter19_ZeroResidual.lean:644`
   （`git diff --stat` 显示 Ch19 零改动）。消失只发生在**新命名定理**的依赖集里。
3. **没有建立两条路线之间的比较**。`prop184b_smoothLayer c → prop184b_smoothLayer_paper c'`
   与反向都未证，而且按形状也不可能：`zeroResidue_paperShape` 给的是
   `N·e^{−c·δF(L)}`（近乎无衰减的容器），而 `prop184b_smoothLayer` 的主项含逐点
   `M^{1−δ}`，`M` 接近 2 时远小于前者，无法互相吸收。这一点在 §2abm 节头注释里写明。
4. **没有改 `smoothDiffCoeff` 的双重减法**（§2abl 的发现）。改定义会影响 §2dd–§2abl 一大批
   已证定理，属于另一件事，须先征询用户。

### 下一步

1. **§2abn**（原 §2abm 计划项）：找本快照里 `‖(z:ℂ)^w‖ = ‖z‖^{w.re}` 的正确引理名，
   给 `zeroResidueCoeff` 无条件粗糙界，并把"`N·polylog` 级别的界不足以吸收进
   `N·e^{−c₀δF}`"写成定理，从而说明 `zeroResidue_paperShape` 确实需要零点无关区域。
2. **§2abn 备选**：给 `prop184b_smoothLayer` 与 `prop184b_smoothLayer_paper` 补一条
   *弱化版可证* 的引理（例如只取 `M = N` 一列），用来校准这两条 Prop 的强度差别。
3. **§2abo**：论文的 `t` 域五类逆换字典（`Goldbach.txt:2472–2516`），
   从 `Goldbach/PerronProductDecomposition.lean` 的 `Eprod`、三类拆分与 `segmentMellin` 接线。

---

## §2abn：零点残差层其实是**无条件**可证的——§2abl 的断言不成立，`hz` 参数从整条 paper 链上消失

提交：`beed1f5`（`Goldbach/PerronTypeIReduction.lean`，`459 insertions(+), 2 deletions(-)`）。
文件行数 10805 → **11262**；`end Goldbach.TypeIReduction` 现在在 **11262**；§2abn 区 10813–11256。
那 2 行删除全部在 §2abl 的 docstring 里（见下面的"更正记录"），**没有任何定理语句被改动**。

### 更正记录（先说错在哪）

§2abl 给 `zeroResidue_paperShape` 写的注释是：

> Proving this needs the Vinogradov–Korobov zero-free region
> (`vinogradov_korobov_L_bound`) plus a bound on the opaque `zetaZeroMult`; neither exists here.

**这句话是错的**，错在两点，而且第二点更严重：

1. **不需要 multiplicity 上界。** `zetaZeros` 是 `Finset`（`Chapter18_PoleCancellation.lean:50`），
   所以 `∑ ρ ∈ zetaZeros, ‖m ρ / ρ‖` 对**任意** `zetaZeroMult : ℂ → ℤ` 都是一个有限实数，
   不需要对 `opaque` 常量附加任何假设。§2abl 把"必须有 `Cm` 使 `‖mρ/ρ‖ ≤ Cm`"当成前提，
   是把逐点有限误当成需要一致上界——`Finset.sum` 本身就是那个上界。
2. **不需要 `vinogradov_korobov_L_bound`。** 仓库里 `zeta_zeros_critical_strip`
   （`Chapter19_ZeroResidual.lean:582`）是**真定理**，它给出逐点 `ρ.re < 1`；
   逐点严格不等式在**有限集**上自动一致（取最右侧零点离直线 `ℜ = 1` 距离的一半），
   于是无条件得到 `zetaZeros_exists_zeroFreeStrip`。VK 区域在这里没有出场。

PTIR 里该 docstring 已就地改成带 *Correction (§2abn)* 标记的更正文字（`git diff` 的 2 行删除即此），
更正文字里点名了新定理 `zeroResidue_paperShape_unconditional`。
按"已提交的不改"原则，`937f97f` / `fb19e76` 的提交信息保持原样，差异只记录在这里和正文注释里。

### 关键数学内容（三步，全部实测通过）

**第一步：`‖(M:ℂ)^ρ‖ = (M:ℝ)^{ρ.re}`。**
`norm_natCast_cpow`（PTIR:10823）用的是
`Complex.norm_cpow_eq_rpow_re_of_pos (hx : 0 < x) (y : ℂ) : ‖(x:ℂ)^y‖ = x ^ y.re`——
它的假设形状是**实数底**为正。§2abl 试过 `Complex.norm_cpow`、`Complex.abs_cpow`、
`norm_cpow`、`Complex.norm_eq_abs` 四个名字都不存在，于是记了"本快照没有 cpow 范数引理"；
真正的原因是候选名都对不上"实底"这个形状。这一条推翻 §2abl 的死路判定。

**第二步：有限集上的严格不等式一致化。**
```
def zetaZeroFreeStrip (δ₀ : ℝ) : Prop := ∀ ρ ∈ zetaZeros, ρ.re ≤ 1 - δ₀
theorem zetaZeros_exists_zeroFreeStrip : ∃ δ₀, 0 < δ₀ ∧ zetaZeroFreeStrip δ₀
```
证明用 `by_cases (zetaZeros : Finset ℂ).Nonempty` + `Finset.exists_max_image (fun ρ => ρ.re)`
（本快照该引理直接给 `∃ a ∈ s, ∀ a' ∈ s, f a' ≤ f a`，**不是** `IsGreatest` 配对，
写成 `hmax.1 ρ hρ` 会报 "Projections cannot be used on functions"）；空集分支给 `⟨1, …⟩`。
本步不需要 VK、不需要 Riemann 假设、不需要 `zetaZeroMult` 的任何信息。

**第三步：`deltaFac = o(t)` 把 `N^{1−δ₀}` 变成 `N·e^{−δ₀ logN N}`。**
`eventually_mul_deltaFac_le (c δ) (hc : 0 < c) (hδ : 0 < δ) : ∀ᶠ t, c * deltaFac t ≤ δ * t`，
由仓库已有的 `deltaFac_le_self`（PTIR:9819）加上 `deltaFac t ≤ t^{1/3}`（`div_le_self` +
`Real.one_le_rpow`）和 `t^{2/3} → ∞`（`tendsto_rpow_atTop`）拼出；
`zeroResidue_paperShape_of_zeroFree` 再把它和第二步合起来给出 §2abl 的 `Prop`，
`zeroResidue_paperShape_unconditional (c : ℝ)` 消掉全部假设（连 `0 < c` 都不需要）。

副产品（同样无条件）：
`zeroResidueCoeff_o_mul_logN (k : ℝ)`——`‖zeroResidueCoeff N N‖ · (logN N)^k / N → 0` 对每个
实数 `k` 成立；`zeroResidueCoeff_div_VminScale_tendsto_zero`——同一件事写成 `N / logN N` 归一化；
以及两条**反面记录** `trivialMajorant_diverges` / `trivialMajorant_not_o`
（`N · logN N → ∞`，故它不是 `o(1)`），说明 §2abl 唯一想到的 `M²` 粗糙界
（`zeroResidueCoeff_le_of_mult_bound`，`N² / (N/logN N) = N·logN N → ∞`）从一开始就不够用。

### 强度边界：为什么这条无条件定理**不等于**论文的缺口被补上

必须写清楚，否则本节会被误读：

- `zetaZerosUpTo T` 是**真**零点集（`ZetaZeros.lean:262`，
  `(isCompact_zetaBox T).inter_riemannZetaZeros_finite`），所以
  `zetaZeros_exists_zeroFreeStrip` 是货真价实的数学命题（高度 ≤ 20 的非平凡零点一致落在
  `ℜ ≤ 1 − δ₀` 里），**不是**空集把戏。
- 但论文用的是 `T(N) = N^{1+ε}`——截断高度**随 N 增长**。增长时"有限 ⇒ 一致"仍然逐点成立，
  可是得到的 `δ₀(N)` 可能随 N 趋于 0，而那正是 Vinogradov–Korobov 要定量的东西
  （`1 − δ₀(T) ≲ (log T)^{−2/3}`）。我们的 `zetaTruncRadius` 是常量 20，与 N 无关，
  所以一致化是免费的。**结论强度因此弱于论文 §19.3 需要的强度**。
- `zetaZeroMult` 仍是 `opaque`，本节**没有**说它是真实重数。我们的界是
  "有限常数 × `N^{1−δ₀}`"，这个常数依赖 `zetaZeroMult` 的取值；这在数学上不是对
  `ζ` 的残差和的估计，而是对本仓库 `zeroResidueCoeff` 这个**定义**的估计。
- 因此：**被消掉的是 Lean 里一个 Prop 假设，不是解析数论里的一个困难。**
  这件事值得做（`Vmin_31_perron_axiom` 从整条 paper 链退出，缺口收敛成具名的一条），
  但它不能作为"零点残差已解决"的依据。

### 交付清单（29 条新声明：1 个 `def` + 28 个 `theorem`/`lemma`，PTIR 10813–11256）

核心（17 条 = 16 条 `theorem`/`lemma` + 1 条 `def`）：`norm_natCast_cpow`、`re_le_two_of_mem_zetaZeros`、
`norm_zetaZeros_cpow_le_rpow_two`、`norm_div_complex_ofReal_le`、
`zeroResidueCoeff_le_of_mult_bound`、`one_le_logN`、`zetaZeroFreeStrip`(def)、
`zetaZeros_exists_zeroFreeStrip`、`zeroResidueCoeff_le_of_zeroFree`、
`eventually_mul_deltaFac_le`、`zeroResidue_paperShape_of_zeroFree`、
`zeroResidue_paperShape_unconditional`、`paperDecay_logN_tendsto`、
`zeroResidueCoeff_o_mul_logN`、`zeroResidueCoeff_div_VminScale_tendsto_zero`、
`trivialMajorant_diverges`、`trivialMajorant_not_o`。

下游（12 条 `*_paper_only`，把 §2abl/§2abm 的 `hz` 参数换成
`zeroResidue_paperShape_unconditional`）：
`Vmin_31_perron_of_prop184b_paper_only`、`smoothCoeff_o_of_prop184b_paper_only`、
`smoothLayerSum_o_of_prop184b_paper_only`、`centeredErrorPaperVert_o_of_prop184b_paper_only`、
`Vmin_31_target_of_prop184b_paper_only`、`Vmin_target_of_prop184b_paper_only`、
`Vmin_div_log_tendsto_of_prop184b_paper_only`、`constant_fraction_Vmin_of_prop184b_paper_only`、
`fluctuation_bound_of_prop184b_paper_only`、`Vmin_target_of_prop184b_paper_only_and_TypeI`、
`strong_goldbach_from_prop184b_paper_only`、`strong_goldbach_main_assembly_of_prop184b_paper_only`。

净效果：整条 paper 路线现在只剩**一条**具名 Prop——`prop184b_smoothLayer_paper`。

### 验证证据（逐条硬指标）

- 探针 `namespace T16`，由 `/tmp/Check_abn1.lean` 迭代到 `/tmp/Check_abn3.lean`：
  错误数 8 → 5 → 9（扩声明）→ 4 → 2 → 1 → **0**。最后一轮
  `lake env lean /tmp/Check_abn3.lean` **EXIT=0**，`/tmp/abn8_out.txt` 里除 2 条
  `.lake/packages/*` 包外 "has local changes" 警告外**零输出**。
- 最后一个错误值得记：`ring` 只能证**等式**，末尾目标是 `X ≤ X` 形状的**不等式**，
  必须写 `refine le_trans hstep (le_of_eq ?_); ring`；另一处
  `filter_upwards` 不能用在目标已是 `False` 的情形，须先造
  `∀ᶠ _ in atTop, False` 再 `rw [eventually_false_iff_eq_bot]` +
  `absurd … (neBot_iff.mp atTop_neBot)`（本快照**没有**
  `Filter.NeBot.false_not_eventually`）。
  还有 `Filter.Tendsto.atTop_mul_atTop` 在本快照对 ℝ 因 `IsOrderedMonoid` 而 stuck，
  可用的是 2 实参的 `.atTop_mul_atTop₀`。
- 合并后 PTIR 单文件：`lake env lean` **EXIT=0，0 error**，且 **10800 行以后 0 warning**
  （`/tmp/ptir_abn_out.txt`；输出里所有 warning 行号 ≤ 5381，全是旧内容）。
- 全量 `lake build`：**BUILD_EXIT=0 / "Build completed successfully (8801 jobs)"**
  （`/tmp/build_abn.txt`），`grep -n "error("` 无命中。
- 新名字冲突扫描：29 个名字逐个 `grep -rw` 命中数均为 **0** 才合并。
- `grep -rnw sorry --include=*.lean Goldbach/` = **2**，两条都是本节注释里的字样
  （PTIR:10835、11081），**证明体里没有 `sorry`**；`Check.lean` 的 `#print axioms`
  输出里 `sorryAx` = **0**。
- `#print axioms`（`/tmp/check_abn_out.txt`，EXIT=0，共 189 条打印）：
  - 本节 16 条核心定理**逐条**只依赖 `[propext, Classical.choice, Quot.sound]`，
    包括 `zetaZeros_exists_zeroFreeStrip`、`zeroResidue_paperShape_unconditional`、
    `zeroResidueCoeff_o_mul_logN`、`trivialMajorant_not_o`。
  - 12 条 `_paper_only` 的依赖集里 **`Vmin_31_perron_axiom` 出现次数为 0**
    （对输出第 470 行以后 `grep Vmin_31_perron_axiom` 无命中）。
  - 仍出现的公理只有既有的那六个：`pnt_effective`、`siegel_walfisz`、
    `VK.vinogradov_korobov_L_bound`、`Vmin_11_o_of_NL`、`Vmin_21_o_of_NL`、`Cmin_o_of_N`。
    例：`strong_goldbach_main_assembly_of_prop184b_paper_only`
    = `[Cmin_o_of_N, Vmin_11_o_of_NL, Vmin_21_o_of_NL, pnt_effective, propext, siegel_walfisz,
    Classical.choice, Quot.sound, VK.vinogradov_korobov_L_bound]`。
- 公理语句一字未动：`axiom Vmin_31_perron_axiom` 仍在 `Chapter19_ZeroResidual.lean:644`；
  旧名字 `Vmin_31_target_unconditional`、`Vmin_target`、`Vmin_div_log_tendsto_unconditional`、
  `constant_fraction_Vmin_unconditional`、`fluctuation_bound_unconditional`、
  `strong_goldbach_main_assembly` 的依赖集仍含该公理（同一输出的第 160–258 行）。
  仓库 `axiom`/`opaque` 声明总数 **21**，与 §2abm 之后一致。

### 本节没有做的事

1. **没有证 `prop184b_smoothLayer_paper`**。它是唯一剩下的具名缺口，
   需要论文 `Goldbach.txt:2472–2516` 的 `t` 域五类逆换字典（下一步 §2abo）。
2. **没有把 `zetaZeros` 改成随 N 增长的截断**，也没有证任何真正意义的零点无关区域；
   `vinogradov_korobov_L_bound` 仍是 `axiom`（`Chapter9a_VKUniform.lean:47`），
   本节只是**不需要**它。
3. **没有碰 `zetaZeroMult` 的 `opaque`**（改成 Mathlib 真实零点重数须先征询用户）。
4. **没有改 `smoothDiffCoeff` 的双重减法定义**（同 §2abm 第 4 条，须先征询用户）。
5. **没有 push、没有建 PR**。

### 外部仓库参考评估：calr3/ternary-goldbach（2026-12-07）

用户给出 `https://github.com/calr3/ternary-goldbach.git` 问是否有参考价值。结论：
**有方法学参考价值，但没有可以直接搬的部件。** 理由与可借鉴点：

- **对象不同。** 该仓库做 Helfgott 的**三元** Goldbach（弱哥德巴赫），
  主干是硬解析估计（主弧/余弧的显式上界、`Explicit/` 下的数值化引理），
  全仓 **没有 Perron 公式 / 围道移动 / 残差层**这套机器，
  因此与 `Vmin_31_perron_axiom` 想消除的那一步**没有交集**。
- **工具链不同。** 它的 `lean-toolchain` 是 4.35.0（我们锁 `v4.33.1`），
  Mathlib 版本差异使引理名与假设形状不能逐字照抄。
- **可借鉴的四条硬用法：**
  1. `Explicit/ZeroFreeRegion.lean`（约 :546 的 `zero_free`）把"零点无关区域"写成
     一个**带显式常数的 Prop + 数值验证**，这正是我们 §2abn 之后 §2abo 该走的形状——
     先命名，再归约。
  2. `AnalyticOnNhd.sum_divisor_le` 型的**零点计数**论证（解析函数零点个数 ≤ 绕数上界），
     是把 `zetaZeros` 从"常量半径 20"推进到"随 N 增长的截断"唯一可靠的路子；
     我们的 `zetaZeros_exists_zeroFreeStrip` 若要保持强度，必须换成这类计数 + VK 的定量版本。
  3. `Explicit/RectResidue.lean` + `ExplicitFormula.lean` 展示"矩形围道 + 显式留数"的 Lean 化
     写法（把 `∮` 拆成四边参数化 + 逐边界），比直接用 `MeasureTheory` 的柯西定理更容易出显式常数，
     这是论文 Appendix B 围道移动缺口的可行落地形式。
  4. **方法论印证**：该仓库大量使用 `def gap : Prop := …` + `instance : Fact gap` 的
     "把未证事实命名成 Prop、只证归约"的约定，与本节 `zetaZeroFreeStrip` /
     §2abm 的 `prop184b_smoothLayer_paper` 完全一致，说明我们这条路线是社区可审查的常规做法，
     而不是自创的取巧。
- **不能借鉴的**：它的任何数值常数与三元情形的 `𝔅`-估计，跟我们的二元 `Vmin` 目标量不同型。

### 下一步

1. **§2abo**：论文 `t` 域五类逆换字典（`Goldbach.txt:2472–2516`），从
   `Goldbach/PerronProductDecomposition.lean` 的 `Eprod`、三类拆分与 `segmentMellin` 接线，
   目标是给 `prop184b_smoothLayer_paper` 至少一个**可证的弱形版本**（例如固定 `M = N` 一列），
   以便校准这条 Prop 的真实难度。
2. 若要把 §2abn 的强度补回论文级别：把 `zetaTruncRadius` 改为 `N` 的函数
   （`zetaZerosUpTo (logN N)` 之类），此时 `zetaZeros_exists_zeroFreeStrip` 的
   一致 δ₀ **必然**需要 `vinogradov_korobov_L_bound`（或等价的显式零点无关区域），
   这一步应先与用户确认，因为它会改动 §2dd–§2abm 一大批既有定理的语句。

---

## §2abo：论文 `t` 域逆换字典的第一、二类行已形式化（`Goldbach/PerronProductDecomposition.lean:201–457`）

对应论文 `Goldbach.txt:2472–2516`（Prop 18.4b 证明里的 "inverse-transform dictionary,
term-by-term expansion"）。上一节把缺口收缩到唯一的具名 Prop
`prop184b_smoothLayer_paper`，本节把该 Prop 所依赖的**字典本身**逐行落地。

### 本节做了什么（15 条，全部无条件）

| 声明（行号） | 论文 display | 实际强度 |
|---|---|---|
| `segmentInvPos` (231), `segmentInvLeOne` (235), `segmentCpowAdd` (242), `segmentCpowSub` (247), `segmentMemPos` (252) | 无（前置算术垫片） | 平凡，但把 `t^{p}t^{q}=t^{p+q}` 限制在正实底上 |
| `segmentZeroNotMem` (259) | "the segments `[1/N,1]`" | **关键截断**：`0 ∉ [[1/N,1]]`，这正是 `integral_cpow` 假设的第二 disjunct |
| `integral_cpow_segment` (270) | `∫_{1/N}^1 t^{s-1}t^{-a}dt=(1-N^{a-s})/(s-a)` | 一般指数 `p ≠ -1` 的原型行 |
| `segmentMellin_cpow_neg` (284) | 同上（第一类，`a=2-δ`） | 用仓库自己的 `segmentMellin`/`mellinWeight` 记号重写 |
| `norm_segmentMellin_cpow_neg_le` (314) | "`N^{a-s}` contributes … absorbed into `L^{O(1)}`" | 在 `ℜ s ≥ a` 上 `‖·‖ ≤ 2/‖s-a‖`；**分子只用 `≤2` 的粗界**，不是论文的 `L^{O(1)}` 精细形状 |
| `natCast_cpow_one_div_eq` (340), `dirichlet_series_firstClass` (364) | `1/(s-a) ↔ Σ_M M^{a-1}M^{-s}` | `Σ_M M^{a-1-s} = ζ(s-a+1)`，成立范围恰为 `ℜ s > a` |
| `firstClass_zeta_pole` (374), `firstClass_pole_residue` (406) | "the pole part `1/(s-a)`" | 极**单**、留数**恰为 1**（这正是系数是 `M^{a-1}` 而不是它的倍数的原因） |
| `segmentMellin_secondClass_deriv` (417) | `dF_j/ds = ∫_{1/N}^1 t^{s+j-2}dt = (1-N^{1-s-j})/(s+j-1)` | 只是那**个积分**的闭合式，未包含"`F_j` 的导数"这一步 |
| `tendsto_one_sub_cpow_neg_div` (439) | `(1-N^{-ε})/ε → log N` | 形式极点在 `z=0` 处**可去**，残余是 `log N` ⟹ 第二类只给对数、不给留数 |

### 三条"纸面 vs 现实"的核对（诚实记录，不是我们的失误就是论文的松动处）

1. **第二类 `F_j(s)` 的论文 display 是发散的。**
   `Goldbach.txt:2497` 写 `F_j(s)=∫_{1/N}^1 t^{s+j-2}/log(1/t)dt=∫_0^L e^{-(s+j-1)u}du/u`
   （`u=log(1/t)`）。换元无误，但右端在 `u→0⁺` 像 `1/u` 一样发散，左端在 `t→1⁻` 同样发散
   （`log(1/t)→0`）。也就是说**这个 `F_j(s)` 不是收敛积分**；论文随后使用的
   `dF_j/ds = ∫ t^{s+j-2}dt` 反而是有限的 —— 本节形式化的正是这个有限的一半。
   含义：第二类要真正落地，必须先说明论文用的是哪种正规化（Hadamard 有限部分、
   下截断 `∫_ε^L`、还是靠 `c_0` 项相消）。
2. **符号差一个负号。** 对 `F_j(s)=∫ t^{s+j-2}/log(1/t)dt` 关于 `s` 求导，
   `∂_s t^{s+j-2}/log(1/t)=t^{s+j-2}·log t/log(1/t)=-t^{s+j-2}`（因 `log t=-log(1/t)`），
   所以 `dF_j/ds = -∫_{1/N}^1 t^{s+j-2}dt`，而 `Goldbach.txt:2499` 写的是 `+`。
   我们**没有**照抄带符号的那一步，只交付了裸积分恒等式，因此本节不会把这个错误带进仓库。
3. **仓库自身的模型函数在 `t=1` 不可积，且无法判定。**
   `E1mean N t = 1/(t·log(1/t)) - 1/(Lt) + constC3`（`PerronProductDecomposition.lean:15`）
   在 `t→1⁻` 发散如 `1/(1-t)`；`L3mean` 在该点的值是 `constC0`。
   于是 `E1mean·L3mean` 的可积性等价于 `constC0 = 0`（否则残下 `constC0/(t·log(1/t))`，
   换元后是 `∫_0^L du/u = ∞`）。而 `constC0`、`constC3` 在仓库里是
   `opaque : ℝ`（`Chapter18_PoleCancellation.lean:56,59`），其值**根本未定**。
   ⟹ `segmentMellin_Eprod_sub_mean`（:131）与 `segmentMellin_Eprod_sub_main`（:174）
   的 `IntervalIntegrable` 假设**不可能**靠"连续函数在紧区间上可积"消掉
   （这正是 §2abn 末尾把那块推迟的原因），而且它是否成立是一个关于未定常数的真问题。

### 验证记录

- `lake env lean Goldbach/PerronProductDecomposition.lean`：EXIT=0，0 error，0 warning。
- 全量 `lake build`：**Build completed successfully (8801 jobs)**，EXIT=0；
  输出里 `Goldbach.PerronProductDecomposition` 那一行没有附带任何 warning。
- 外部复验（未跟踪的 `Check.lean:249–263`，15 条 `#print axioms`）：
  15 条全部 `[propext, Classical.choice, Quot.sound]` —— 不含
  `Vmin_31_perron_axiom`、`pnt_effective`、`siegel_walfisz`、
  `VK.vinogradov_korobov_L_bound`、`Vmin_11_o_of_NL`、`Vmin_21_o_of_NL`、`Cmin_o_of_N`。
- `sorry` 计数：本文件 0；全 `Goldbach/` 只有 2 处字符串命中，都在 docstring 里写
  "no `sorry`"（`PerronTypeIReduction.lean:10835,11081`），不是 `sorry` 项。
- 公理/`opaque` 声明总数仍 **21**（15 `axiom` + 6 `opaque`），与 §2abn 之后一致：
  本节一条未增、一条未删、一条未改语句。
- 既有 `_paper_only` 链的依赖集不变，仍含那六个旧公理名（`Check.lean` 输出末段）。

### 本节没有做的事

1. **没有证 `prop184b_smoothLayer_paper`。** 字典行是关于**原型幂** `t^{-a}` 的；
   该 Prop 需要的是真实函数 `EprodFirstClass N J`（以及 `Eprod` 整体）的估计。
   缺的那一步是论文的统一形式 `|E^{prod}(t)| ≤ C L^C(1+|M_1(U)|log(1/t))t^{-2+δ(t)}`
   ——把真实函数**夹**到本节已算的原型幂之间（"verified class by class" 那一句）。
   本节使这一步从"整条字典"缩小到"一个逐点界 + 已证的单调原型积分"。
2. **没有做第三/四/五类行**（`1/Γ` 把平凡零点极整化、`t ≥ 1` 的 `e^{-ct}` 衰减、
   `[0,1/N]` 解析 ⟹ `N^{-s}sup|E|`）。
3. **没有消掉 `hE`（`IntervalIntegrable`）**，见上面第 3 条核对——那不是一个技术障碍，
   而是一个需要先定 `constC0` 或先定正规化方案的实质问题。
4. **没有做 `F_j` 本身**（只做了 `dF_j/ds` 的右端），理由见第 1 条核对。
5. **没有 push、没有建 PR**；`Chapter12n_VminMajor.lean.bak`、`Check.lean`、
   `Goldbach/_frag2.lean`、`Goldbach/_frag_remainder.lean` 仍保持未跟踪。

### 下一步

1. **§2abp（优先级最高）**：把上面第 3 条变成定理。做法是把端点可积性命名成
   `prop184b_endpointIntegrable`（形如
   `IntervalIntegrable (fun t => mellinWeight s t * Eprod N t) volume (1/N) 1`），
   并证明它的**判别式** `constC0 = 0 ↔ 可积`（`∫_0^L du/u = ∞` 用
   `MeasureTheory` 的 `integral_ioc_ofReal_rpow` / `harmonic` 型发散来做）。
   这一步的意义：如果 `constC0 ≠ 0`，那么仓库（和论文）的段积分表示从一开始就不存在，
   后续所有 Perron 归约都必须换成带 `ε` 截断的形式——**这比继续堆引理重要**。
2. **§2abq**：第一类的上界形式，即
   `‖segmentMellin N (fun t => (t:ℂ)^(-(2-δ))) s‖ ≤ C/(ℜ s - (2-δ))` 与
   `ε_M^{(1)} ≪ L^{O(1)}M^{1-δ}` 的可证弱形（固定 `M=N` 一列），用来校准
   `prop184b_smoothLayer_paper` 的真实难度。
3. 第三/四/五类字典行（第三类需要 `1/Γ` 的整化，Mathlib 有
   `Complex.gamma` 的 `ReciprocalGamma`/`continuous_reciprocalGamma` 可用）。

---

## §2abp：段 Mellin 的五条可积性假设——哪些是定理、哪些是真问题（`Goldbach/PerronProductDecomposition.lean:462–694`）

§2abo 末尾把"端点可积性"列为最高优先，并设想做一个 `constC0 = 0 ↔ 可积` 的判别式。
本节按这个方向做了，但结果与预想**不完全一样**：判别式没做完，取而代之的是两条
更硬的事实——(A) 真实对象（有限 Laplace 和）的假设是可以直接删掉的；
(B) 模型权重 `1/(t·log(1/t))` 的发散是**定理**。

### 本节交付（16 条，全部无条件）

| 声明（行号） | 作用 / 对应论文处 |
|---|---|
| `continuousOn_segmentCpow` (497) | 幂 `t ↦ (t:ℂ)^p` 在 `[[1/N,1]]` 上连续；用的是 §2abo 的 `segmentZeroNotMem` |
| `intervalIntegrable_segmentMellinWeight` (503), `intervalIntegrable_mellinWeightCpow` (509) | Mellin 权重、权重×模型幂都可积 ⟹ §2abo 每条字典行的被积函数确实存在 |
| `continuous_E1t_segment` (517), `continuous_L3t_segment` (525), `continuous_Eprod_segment` (535) | **被逼近的真实对象是有限和**（Definition 16.4）⟹ 处处连续；奇点属于渐近模型，不属于 `Eprod` |
| `continuous_EprodThirdClass` (548) | 第三类 `E1momentPartial·L3momentPartial` 是多项式 |
| `intervalIntegrable_mellinWeight_Eprod` (540), `intervalIntegrable_mellinWeight_EprodThirdClass` (558) | ★ 原来的 `hE`、`h3` 两条假设升级为定理 |
| `segmentMellin_Eprod_sub_mean_threeHyps` (569) | ★★ `segmentMellin_Eprod_sub_mean`（5 条假设）降为 **3 条** |
| `segmentMellin_Eprod_sub_main_oneHyp` (588) | ★★ `segmentMellin_Eprod_sub_main`（2 条假设）降为 **1 条** |
| `segmentLog_le_div` (601) | `log(1/t) ≤ (1-t)/t`，即 `Real.log_le_sub_one_of_pos` 取 `x = 1/t` |
| `one_div_one_sub_le_segmentInvLog` (609) | 端点比较 `1/(1-t) ≤ 1/(t·log(1/t))`（`t<1` 侧） |
| `norm_sub_inv_le_two_norm_segmentInvLog` (623) | 双侧 `‖(t-1)⁻¹‖ ≤ 2‖1/(t·log(1/t))‖`（`t>1` 侧用 `t·log t ≤ 2(t-1)`） |
| `not_intervalIntegrable_segmentInvLog` (667) | ★★ `t ↦ 1/(t·log(1/t))` 在 `[1/2,1]` 上**不可积** |
| `not_intervalIntegrable_segmentInvLog_of_le` (681) | ★★ 同一发散在每个 `2 ≤ N` 的段 `[[1/N,1]]` 上成立（子区间限制） |

引擎：`not_intervalIntegrable_of_sub_inv_isBigO_punctured`
（`Mathlib/Analysis/SpecialFunctions/NonIntegrable.lean:173`）、
`Asymptotics.IsBigO.of_bound`（`Mathlib/Analysis/Asymptotics/Defs.lean:151`）、
`intervalIntegrable_iff_integrableOn_Ioc_of_le` + `IntegrableOn.mono_set`。

### 三条实质性结论

1. **论文 `Goldbach.txt:2497` 的 `F_j(s)` 不存在** —— 现在是定理而不是批注。
   `∫_0^L e^{-(s+j-1)u}du/u` 发散，因为 `1/log(1/t)` 在 `t→1` 处比 `1/(1-t)` 还大，
   而后者在任意段上不可积。⟹ §2abo 只形式化 `dF_j/ds` 的右端
   （`segmentMellin_secondClass_deriv`）不是保守，而是**唯一正确**的做法。
2. **`hE`、`h3` 从来不是障碍**。`Eprod N = E1t N · L3t N` 是有限和的乘积，第三类是多项式，
   两者连续，所以那两条假设本来就写晚了。本节把它们从两个关键结构引理里删掉。
3. **剩下的三条假设恰好是含模型因子的三条**（`hM`：`E1mean·L3mean`；
   `h1`：`EprodFirstClass`；`h2`：`EprodSecondClass`）。而障碍的源头已经定位到
   `E1mean` 自己的那一项 `1/((t:ℂ)·Complex.log(1/(t:ℂ)))`：
   展开 `E1mean·L3mean` 的六个乘积项，只有
   `constC0/((t:ℂ)²·Complex.log(1/(t:ℂ)))` 是发散的
   （`-M1U/t²`、`M1U·log(1/t)/(L t²)`、`constC0/(L t²)`、`constC3·…/t` 在 `t→1` 都有界），
   而 `constC0` 是 `opaque`（`Chapter18_PoleCancellation.lean:56`）。

### 没有做到的（诚实记录）

1. **判别式 `IntervalIntegrable (E1mean N · L3mean N) volume (1/N) 1 ↔ constC0 = 0` 未证**。
   本节只把模型函数 `1/(t·Real.log(1/t))` 的发散钉死，缺两步：
   (a) 复对数桥接 `Complex.log (1/(t:ℂ)) = (Real.log (1/t) : ℂ)`（`E1mean` 用的是复对数）；
   (b) 从"模型函数不可积"到"整个乘积不可积/可积"的转移（需要把有界部分与
   `constC0` 项分离，再用 `IntervalIntegrable` 的加法封闭性）。
2. 因此 `segmentMellin_Eprod_sub_mean_threeHyps` 的 `hM` 仍是假设；
   `segmentMellin_Eprod_sub_main_oneHyp` 的 `hM` 也是。
3. 没做第一类上界形（`‖·‖ ≤ C/(ℜ s - a)` 的完整形状、`ε_M^{(1)} ≪ L^{O(1)}M^{1-δ}`），
   也没做第三/四/五类字典行。
4. 没有动任何公理或 `opaque`；`Vmin_31_perron_axiom` 原样保留；没有 push、没有建 PR；
   `Chapter12n_VminMajor.lean.bak`、`Check.lean`、`Goldbach/_frag2.lean`、
   `Goldbach/_frag_remainder.lean` 仍保持未跟踪。

### 验证记录

- `lake env lean Goldbach/PerronProductDecomposition.lean`：EXIT=0，本节相关 0 error 0 warning。
- 全量 `lake build`：**Build completed successfully (8801 jobs)**，EXIT=0，`grep -c "error:"` = 0。
- `Check.lean` 追加 16 条 `#print axioms`：逐条为
  `[propext, Classical.choice, Quot.sound]`，**无 `sorryAx`**。
- `_paper_only` 依赖链不变（仍只带 `pnt_effective` 等六个旧名字），**仍不含
  `Vmin_31_perron_axiom`**。
- 全库 `^axiom`/`^opaque` 计数仍为 21；真正的 `sorry` 仍为 0（4 处 grep 命中都在注释里）。
- 代码提交 `b5c246f`。

### 下一步（§2abq，具体到引理链）

1. **复对数桥**：`Complex.log (x : ℂ) = (Real.log x : ℂ)`（`0 < x`）由
   `Complex.ext` + `Complex.log_re` + `Complex.log_im` + `Complex.arg_ofReal_of_nonneg`
   三条即可完成；随后
   `1/((t:ℂ)·Complex.log(1/(t:ℂ))) = ((1/(t·Real.log(1/t))):ℂ)`。
2. **ℝ↔ℂ 可积性转移**：`IntervalIntegrable`（ℂ 值）⟺ re/im 都可积
   （`MeasureTheory.IntervalIntegrable.re_im_iff` 一类），模型函数的虚部恒 0、
   实部即 §2abp 的发散函数 ⟹
   `¬ IntervalIntegrable (fun t => 1/((t:ℂ)·Complex.log(1/(t:ℂ)))) volume (1/N) 1`。
3. **由 (2) 得 `¬ IntervalIntegrable (E1mean N) volume (1/N) 1`（`2 ≤ N`）**：
   因为 `1/((logN N)·t)` 与 `constC3` 在段上连续（`logN N ≠ 0` 由 `N ≥ 2`），
   而 `IntervalIntegrable` 对加减封闭。这一步不需要 `constC0`。
4. **`L3mean` 相反是可积的**（它在 `t=1` 取值 `constC0`，只是 `1/t` 与 `log(1/t)` 的
   有界组合）——把它证成 `intervalIntegrable_L3mean`，就能说明障碍**只在 `E1mean`**。
5. **判别式**：用夹逼
   `1 - t ≤ Real.log (1/t) ≤ (1-t)/t`（下界 `Real.one_sub_inv_le_log_of_pos` 取 `x=1/t`，
   上界即本节的 `segmentLog_le_div`）得到 `(1-t)/log(1/t)` 有界，
   于是 `1/(t²log(1/t)) − 1/(t·log(1/t))` 有界 ⟹ 可积，
   再配合 `intervalIntegrable_of_bound`（`AEMeasurable` + 有限测度 + 有界）
   即可得到 `constC0 = 0 ↔ hM` 的完整判别式。
6. 若 (5) 成立而论文坚持 `constC0 ≠ 0`，则 §2abo/§2abp 的段表示必须改成带 `ε` 截断的形式，
   这会影响 `prop184b_smoothLayer_paper` 的陈述方式——这一点必须先于继续堆引理解决。

## §2abq　`E1mean`/`L3mean` 的端点障碍搬到 ℂ（论文 §18 / `Goldbach.txt:2472–2516` 的模型因子）

日期 2026-12-07。目标：补上 §2abp 记录的两处"没做到"——(a) 复对数桥，(b) 由"模型函数不可积"
到"`E1mean`／模型乘积不可积"的转移——并把障碍精确归因到 `opaque constC0`
（`Chapter18_PoleCancellation.lean:59`）。全部在 `Goldbach/PerronProductDecomposition.lean`
第 698–971 行，语句与公理/opaque 一字未改。

### 交付的 16 条声明

| 声明 | 行 | 作用 |
| --- | --- | --- |
| `coe_one_div_coe` | 717 | `1/(t:ℂ) = ((1/t:ℝ):ℂ)`（`map_div₀`）——把 coercion 推到叶子的规范化 |
| `complexLog_ofReal` | 722 | **桥 1**：正实数上 `Complex.log = Real.log`（`Complex.log_re` + `Complex.log_im` + `Complex.arg_ofReal_of_nonneg` + `norm_real`） |
| `complexModel_eq_ofReal` | 729 | **桥 2**：`1/((t:ℂ)·Complex.log(1/(t:ℂ))) = ((1/(t·Real.log(1/t))):ℂ)`，即 §2abp 的发散函数 |
| `complexModel_re` | 735 | 上式的取实部版本（给 `IntervalIntegrable.congr` 用） |
| `not_intervalIntegrable_complexModel` | 746 | ★★ 复模型因子在每个 `2 ≤ N` 的段上不可积 |
| `intervalIntegrable_segmentE1meanCorr` | 770 | `1/((logN N)·t)` 可积（`logN N ≠ 0` 由 `N ≥ 2`，`Real.log_ne_zero_of_pos_of_ne_one`） |
| `not_intervalIntegrable_E1mean` | 791 | ★★★ 论文自己的 `E1mean` 在 `[1/N,1]`（`N ≥ 2`）上不可积 |
| `continuousAt_segmentLogInv` | 811 | `Complex.log(1/(t:ℂ))` 在 `t>0` 连续（绕开分支割线，走桥 1） |
| `continuousAt_segmentL3mean` | 830 | `L3mean N` 在 `t>0` 连续 |
| `continuousOn_segmentL3mean` | 837 | 同上，段上 `ContinuousOn` |
| `intervalIntegrable_segmentL3mean` | 843 | ★ 障碍**不在** `L3mean` |
| `L3mean_one` | 849 | `L3mean N 1 = constC0`（端点值＝那个 `opaque` 常数） |
| `norm_complexModel_eq` | 859 | **桥 3**：复模型因子与实模型函数同范数 |
| `tendsto_L3mean_one` | 864 | `L3mean N →ᶜ constC0`（`t → 1`） |
| `eventually_norm_L3mean_gt_half` | 874 | `constC0 ≠ 0 ⟹ 𝓝 1 上 `‖L3mean N t‖ > ‖constC0‖/2`：`L3mean` 不可能抵消 `1/log` 奇性 |
| `not_intervalIntegrable_segmentModelProd` | 896 | ★★★ 判别式 ⟹ 方向：`N ≥ 2 ∧ constC0 ≠ 0 ⟹` 模型乘积不可积，且被 `‖(t−1)⁻¹‖·‖constC0‖/4` 从下方控制 |

### 对 §2abp "下一步"清单的逐条交代

1. 复对数桥 —— **完成**（桥 1 + 桥 2 + 桥 3 + `complexModel_re`）。
2. ℝ↔ℂ 转移 —— **完成，但换了引擎**。原计划用 `re/im` 双向引理；实际只需单向：
   `h.re`（`MeasureTheory.Integrable.re`，`L1Space/Integrable.lean:1119`）把复值可积性映到
   实部可积性，再用 `IntervalIntegrable.congr` 把实部逐点换成 §2abp 的实模型函数
   （`complexModel_re`），矛盾由 `not_intervalIntegrable_segmentInvLog_of_le` 给出。
   这样避免了 `MeasureTheory.IntervalIntegrable.re_im_iff` 一类双向引理（本快照里名字不确定）。
3. `¬IntervalIntegrable (E1mean N)` —— **完成**，与计划一致（加减封闭 + `intervalIntegrable_segmentE1meanCorr`）。
4. `L3mean` 可积 —— **完成**（第 837/843 行）。补充：连续性不能直接用 `Complex` 的连续性引理，
   因为 `Complex.log` 在非正实轴上有分支割线；必须先经桥 1 变成 `Real.log`
   （`Real.continuousAt_log`），即 `continuousAt_segmentLogInv` 的 `congr_of_eventuallyEq` 写法。
5. 判别式 —— **只做了 ⟹ 方向**（`not_intervalIntegrable_segmentModelProd`）。
   ⟸ 方向（`constC0 = 0 ⟹ 模型乘积可积`）**没做**，原因具体记录如下：
   `constC0 = 0` 时 `log(1/t)` 的相消只在 `t ≠ 1` 成立；在 `t = 1` 处
   `model 1 = 1/(1·log 1) = 0`（`inv_zero`）、`L3mean N 1 = 0`，乘积为 `0`，
   而相消后的 `-M1U/(t·t)` 取 `-M1U`，两者一般不等。`IntervalIntegrable.congr`
   要求逐点在 `Set.uIoc (1/N) 1` 上相等（含 `t = 1`），所以必须走真正的 a.e. 路线：
   `intervalIntegrable_iff_integrableOn_Ioc_of_le` + `Integrable.congr`
   \+ `volume {1} = 0`（`MeasureTheory.ae_of_mem`／`mem_ae_iff`）。
   夹逼 `1 - t ≤ log(1/t) ≤ (1-t)/t`（`Real.one_sub_inv_le_log_of_pos` 取 `x = 1/t`）
   本身没有构成障碍，但**它给的界是 `1/(1-t)` 量级、发散**，因此 ⟸ 只能靠相消，不能靠界。
6. `constC0 ≠ 0` 与论文陈述的冲突 —— **仍未解决**，且本节把它从"猜测"升级为定理：
   只要 `constC0 ≠ 0`，`segmentMellin N (fun t => E1mean N t * L3mean N t) s` 的被积函数
   就不是 Lebesgue 可积的，Bochner 积分对不可积函数仍"有值"（约定为 0 附近的垃圾值），
   所以论文的 `hM` 假设不是正则性技术条件，而是 `constC0 = 0` 的同义语。
   这直接影响 `prop184b_smoothLayer_paper` 的陈述方式（下一步 §2abr 之前必须先与用户确认路线）。

### 快照坑（复用，避免重复试错）

- `((1 : ℝ) / (t * x) : ℂ)` 会被 elaborator 规范成 `↑1 / (↑t * ↑x)`（coercion 推到叶子），
  所以 `rw [← e]` / `norm_real` 直接套不上；要先 `← Complex.ofReal_mul, ← Complex.ofReal_div`
  把 coercion 收回来（见 `norm_complexModel_eq`）。
- `have hx : ∀ᶠ t in nhds a, t ∈ s` 若不带期望类型，得到的是 `(nhds a).1 {x | ...}` 形态，
  `.inf` / `.mono` 字段投影报 "Field projection operates on types of the form `C ...`"；
  解决：写成 `by have ... ; exact Filter.Eventually.and h1 h2`
  （**`Filter.Eventually.inf` 不存在**，并的版本叫 `Filter.Eventually.and`）。
- `IntervalIntegrable.congr` 的逐点条件集是 `Set.uIoc a b`，不是 `Set.uIcc a b`
  （`segmentMemPos` 因此不能直接用，改由 `Set.mem_uIoc.mp` + `0 < 1/N` 得 `0 < t`）。
- `ContinuousAt.congr_of_eventuallyEq (hf : ContinuousAt f a) (h : g =ᶠ[𝓝 a] f) : ContinuousAt g a`
  —— AEEq 的**第一**参数是结论里的那个函数；`ContinuousAt.comp hg hf`  likewise 先外层后内层。
- `Real.continuousAt_log` 在本快照条件是 `x ≠ 0`（新约定：`Real.log` 在负数上也定义，
  `Real.log_neg_eq_log`），所以 `Real.log (1/t)` 对 `t < 0` 仍有意义——但
  `Complex.log` 的虚部会变 `π`，故桥 2 必须保留 `0 < t` 假设。

### 验证

- 探针 `/tmp/Check_abq1.lean`：`lake env lean` EXIT=0，0 error、0 warning、0 `sorry`。
- 16 个新名在 `Goldbach/` 内冲突扫描全部 0 命中。
- 合并后单文件 `lake env lean Goldbach/PerronProductDecomposition.lean` EXIT=0；
  文件 696 → **971 行**。
- 全量 `lake build`：**Build completed successfully (8801 jobs)**，`grep -c "error:"` = 0。
- `Check.lean`（未跟踪）追加 16 条 `#print axioms`，输出全部
  `[propext, Classical.choice, Quot.sound]`；总 236 条中 136 条为标准三公理，其余仍只依赖
  `pnt_effective`/`siegel_walfisz`/`vinogradov_korobov_L_bound`/`Vmin_31_perron_axiom`/
  `Cmin_o_of_N` 等既有公理，`_paper_only` 链未新增任何公理。
- `sorryAx` 出现次数 0；仓库 `^axiom `/`^opaque ` 计数仍为 **21**（未增未减）；
  `Vmin_31_perron_axiom` 仍在 `Chapter19_ZeroResidual.lean:644` 原样保留。
- 代码提交 `5c9a42d`（imzhou，未 push，未建 PR；4 个未跟踪文件保持未跟踪）。

### 下一步（§2abq 之后，二选一，需用户定路线）

A. **补齐判别式 ⟸ 方向**：走上面记的 a.e. 路线，得到
   `constC0 = 0 ↔ IntervalIntegrable (模型乘积)` 的完整 iff，把 `hM` 彻底变成一个关于
   `constC0` 的代数条件。工作量小（约 4 条引理），且不改公理。
B. **回到 `Vmin_31_perron_axiom` 本体**：§2abq 说明论文的段表示在主项层面是发散的，
   继续堆引理而不处理 `constC0` 的 `opaque` 状态，收益递减。若要继续推进围道移动，
   需要先确认：`constC0` 在论文里究竟是不是 0（`Goldbach.txt` 的 `C_0` 定义），
   以及是否允许把 `prop184b_smoothLayer_paper` 改写成带 `ε` 截断（避开 `t = 1`）的形式。

## §2abr — `constC0` 判别式补充 ⟸ 方向（§2abq 计划中的路线 A，已完成）

文件：`Goldbach/PerronProductDecomposition.lean`（971 → **1099 行**），节头在 **973**，
新增 import `Mathlib.MeasureTheory.Measure.Lebesgue.Basic`（第 6 行，为 `Real.volume_singleton`）。

### 交付（全部无条件，无新公理、无新假设、无 `sorry`）

| 行号 | 声明 | 作用 |
|---|---|---|
| 1004 | `complexLog_inv_ne_zero` | `0 < t → t ≠ 1 → Complex.log (1/(t:ℂ)) ≠ 0`；分支值 `π i` 不出现（`1/t` 是正实数），故零点只有 `t = 1` |
| 1017 | `modelProd_cancel` | **相消恒等式**：`(constC0 : ℂ) = 0` 且 `0 < t`、`t ≠ 1` 时 `(1/(t·log(1/t)))·L3mean N t = -(M1U (paramP N))/(t·t)` |
| 1027 | `intervalIntegrable_segmentCanc` | 相消后的 `t ↦ c/t²` 在整个段 `[[1/N,1]]` 上连续 ⟹ 区间可积（`hN : 1 ≤ N` 即可，不需要 `N ≥ 2`） |
| 1039 | `intervalIntegrable_segmentModelProd_of_constC0` | **主结果（⟸）**：`constC0 = 0 ⟹` 模型乘积区间可积 |
| 1090 | `intervalIntegrable_segmentModelProd_iff` | **完整判别式**：`N ≥ 2` 时 `IntervalIntegrable (模型乘积) volume (1/N) 1 ↔ (constC0 : ℂ) = 0` |

### 为什么必须走 a.e. 路线（而不是 `IntervalIntegrable.congr`）

`modelProd_cancel` 只在 `t ≠ 1` 成立；在 `t = 1` 处两侧取值不同
（左边原乘积 `= (1/(1·log 1))·L3mean N 1` 中 `log 1 = 0`，`0⁻¹ = 0` 使左式为 `0`；
右边相消式给 `-(M1U (paramP N))`）。所以逐点 `congr` 在 `uIoc` 上直接失败——这正是
§2abq 审计里预告的"唯一障碍是 `t = 1` 这一个点"。绕法：

1. `intervalIntegrable_iff_integrableOn_Ioc_of_le` 把区间可积换成
   `Integrable … (volume.restrict (Ioc (1/N) 1))`（`rw` 不展开 `IntegrableOn`，故用 `show`）；
2. `Measure.restrict_mono_set` 限制到 `s := Ioc (1/N) 1 \ {1}`；
3. `ae_restrict_iff' (hsMeas : MeasurableSet s)` + `ae_of_all volume`：在 `s` 上**处处**有相消恒等式，
   于是得到 `∀ᵐ ∂volume.restrict s` 的函数等式；
4. `Integrable.congr` 把可积性搬到模型乘积；
5. `Measure.restrict_congr_set (sdiff_null_ae_eq_self Real.volume_singleton)`：因为
   `volume {1} = 0`，`volume.restrict (Ioc (1/N) 1) = volume.restrict s`，把端点放回。

### 对 §2abq 六步计划的交代

§2abq 的 1–4 步已完成、第 5 步当时只有 ⟹。**本节把第 5 步补成完整 iff（第 1090 行）**，
第 6 步（`constC0` 本身的取值）依旧未做：`constC0` 仍是 `Chapter18_PoleCancellation.lean:56`
的 `opaque`，本节把"论文 `hM` 正则性假设"完全等价改写成了"`constC0 = 0`"这一代数问题，
但没有、也不能在本节内判定它。

### 快照坑（复用，避免重复试错）

- 本快照**没有** `Set.diff_mem_iff`/`Set.mem_diff`；集合差的成员刻画叫
  `Set.mem_sdiff (x : α) : x ∈ s \ t ↔ x ∈ s ∧ x ∉ t`（`x` 是显式参数）。
- `MeasurableSet.Ioc` 不存在，叫 `measurableSet_Ioc [ClosedIicTopology α]`（root）。
  `measurableSet_singleton` 是 `∀ x, MeasurableSet {x}`，位置参数会 elaborate 成 `∀` 形态，
  必须写 `(measurableSet_singleton (1 : ℝ))`。
- `volume_singleton` 在 `namespace Real` 里（`Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean:123`），
  且**不是** `PerronProductDecomposition.lean` 的传递 import ⟹ 必须显式 import 该文件并写
  `Real.volume_singleton`；它的 `{a : ℝ}` 是隐式，`Real.volume_singleton (1 : ℝ)` 反而报
  "Function expected"。
- `ae_of_all μ` 只能证"全域处处成立"的 a.e. 命题（`∀ x, p x`），拿不到集合成员假设；
  带限制集时先 `rw [MeasureTheory.ae_restrict_iff' hsMeas]` 再 `ae_of_all volume fun t ht => …`。
- `IntegrableOn` / `IntervalIntegrable` 都是 plain `def`：`exact`/`show` 会做 delta 展开，
  但 `rw` **不会** ⟹ `rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hle]` 在
  `Integrable f (μ.restrict s)` 目标上失败，得先 `show IntegrableOn …`。
- `intervalIntegrable_iff_integrableOn_Ioc_of_le` 方向：`.mp : IntervalIntegrable → IntegrableOn`
  （本节从这里出发，`.mpr` 是反方向；§2abq 里 `rw` 用法不同，别照抄）。
- `rw` 匹配不做 beta 归约 ⟹ 目标是 `(fun x => …) t = (fun x => …) t` 时先
  `show c / ((t : ℂ) * (t : ℂ)) = …`，再 `rw [hc]; exact (modelProd_cancel …).symm`。

### 合并事故（如实记录）

第一次用 python 插入时按"末行是第 971 行的 `end`"计算下标，误把 §2abq 证明的收尾行
`exact not_intervalIntegrable_of_sub_inv_isBigO_punctured …` 挤到了新块之后（该文件实际有 971 个
换行、`end` 在 971 而收尾 `exact` 在 970）；随后又用 `l.strip()=='/-!'` 定位插入点，命中了文件中
**最早**的 `/-!`（第 203 行，属于另一个定理），把文件搞坏。两步都用
`/tmp/PPD_before_2abr.lean` 备份回滚，第三次改成"断言 `lines[969]` 是那句 `exact`、
`lines[970] == "end"`，在 970 处插入"并 `diff` 校验 §2abq 区域逐字未变。**教训：
向大文件插入前必须 `assert` 锚点行内容，且不能假设 `wc -l` 与 split 索引一致。**

### 验证

- 探针 `/tmp/Check_abr1.lean`：`lake env lean` EXIT=0，0 error、0 Lean warning（只有 8 条
  lake 的 "repository has local changes"）、0 `sorry`。
- 5 个新名在 `Goldbach/` + `Check.lean` 冲突扫描全部 0 命中。
- 合并后单文件 `lake env lean Goldbach/PerronProductDecomposition.lean` EXIT=0、0 error。
- 全量 `lake build`：**Build completed successfully (8801 jobs)**，`grep -c "error:"` = 0。
- `Check.lean` 追加 5 条 `#print axioms`，输出全部 `[propext, Classical.choice, Quot.sound]`。
- 仓库 `sorry` 字样只出现在 4 处注释文本中（`grep -rn "sorry" Goldbach/*.lean` = 4，均为散文），
  无 `sorryAx`；`^axiom `/`^opaque ` 计数仍为 **21**，分布未变
  （Chapter18 5、Chapter19 2、Chapter20b 2、Chapter20 1、Chapter9a 1、Literature 2、
  PerronTypeIReduction 8）；`Vmin_31_perron_axiom` 仍在 `Chapter19_ZeroResidual.lean:644` 原样保留。
- 代码提交 `35b41bb`（imzhou，未 push，未建 PR；4 个未跟踪文件保持未跟踪）。

### 现在的状态与下一步

`hM`（论文 §21 的正则性假设）在本快照里已被完全翻译成一个代数等式：
**`N ≥ 2` 时模型乘积可积 ⟺ `constC0 = 0`**。因此剩下的只有两条路，都需要用户拍板：

A. **处理 `constC0` 本身**：查 `Goldbach.txt` 里 `C_0` 的定义，看它是否被定义为某个抵消后的
   常数（若是，可以把它从 `opaque` 改成 `def` 并证 `= 0`，从而真正解开 §2abq/§2abr 的障碍）；
   若论文只保证 `constC0 = O(L^{-A})` 之类的量级，则 `prop184b_smoothLayer_paper` 必须改写成
   带截断（避开 `t = 1`）的形式。
B. **回到 `Vmin_31_perron_axiom` 本体的围道移动**：与 `constC0` 无关的那部分（截断 Perron 公式 +
   留数定理 + `t` 域五类逆换字典的第三/四/五行）仍可独立构造。

## §2abs — 截断段 `t0 < 1`：**对 §2abq/§2abr 框定的更正**，并交付无 `constC0` 假设的可积性与闭式（`Goldbach/PerronProductDecomposition.lean:1099–1300`）

### 触发原因：论文取证，发现我先前的框定不准确

§2abr 结尾我写的是"`hM` 已被完全翻译成代数等式 `constC0 = 0`，剩下两条路（A 查 `c_0` 定义 / B 围道移动）"。
这次按 A 去查 `Goldbach.txt`，取到的原文事实是：

* `Goldbach.txt:450`（Conventions）：`c,c',c'',c_0,c_1,c_2,c_3$ are all effective absolute constants,
  and their values may differ from place to place (standard convention)`；
* `Goldbach.txt:455`：`c_0`: … "in (18.1) of §18.1 the absolute constant of the asymptotic formula for
  `$\mathcal L_3(t)$`" —— 只是"某个绝对常数"，**没有任何一处说 `c_0 = 0`**；
* `Goldbach.txt:2400`：Prop 18.1 前言 `For $1/N\le t\le1$, $J\ge1$`；
* `Goldbach.txt:2402`：(18.1) 的显示式含独立项 `$+\dfrac{c_0}{t}$`；
* `Goldbach.txt:2418`/`:2420`：Prop 18.2 同样声明闭区间 `1/N ≤ t ≤ 1`，其显示式含 `$+\dfrac{1}{t\log(1/t)}$`；
* `Goldbach.txt:2432`：Remark **(not applicable as $t\to0$)** —— 论文自己只处理了**左**端点问题
  （右端 `$1/(t\log(1/t))$` 在 `t→0` 发散而左端 `$\mathcal E_1(0)$` 有限），并由此声明 "(18.2) is used
  only on `$t\in[1/N,1]$`"。

把 (18.1) 的首项 `$-M_1(U)\log(1/t)/t + c_0/t$`（即仓库的 `L3mean`）与 (18.2) 的首项 `$1/(t\log(1/t))$`
相乘，正是仓库里那个"模型乘积"
`(1/(t·log(1/t)))·L3mean N t = -(M1U (paramP N))/t² + constC0/(t²·log(1/t))`。
第二项在 **`t = 1`** 处像 `$1/(1-t)$` 一样不可积。于是：

* **更正**：§2abr 的 `iff` 不应表述为"论文的 `hM` 等价于 `constC0 = 0`"，而应表述为
  "**论文的字面段表示（区间取到闭端点 `t=1`）在其自身模型下就不收敛**"。也就是说 `hM` 的
  正确读法只能是**截断**（`t0 < 1`，再取 `t0 → 1⁻`），而不是 "`c_0` 恰好为 0"。
  §2abr 的 `iff` 本身仍然成立、仍然有用（它精确指出障碍就是 `constC0`），但它的前提区间是闭段。
* 这同时说明 `constC0` 无法由"论文只保证量级"这条路判为 0 —— 论文根本没给 `c_0` 任何量级或取值。

### 交付（13 条，全部**无条件**，不需要 `constC0 = 0`，不需要 `hM`）

| 声明 | 行号 | 作用 |
|---|---|---|
| `segmentMemSub` | 1146 | `1 ≤ N`, `1/N ≤ t0 < 1` 时 `[[1/N, t0]]` 的每一点满足 `0 < t < 1`（后续全部靠它把"集合成员"换成"点条件"） |
| `continuousAt_segmentComplexModel` | 1155 | 纯模型因子 `t ↦ 1/(t·log(1/t))` 在 `0 < t ≠ 1` 连续（用 §2abr 的 `complexLog_inv_ne_zero`） |
| `continuousAt_segmentModelProd` | 1163 | 模型乘积在 `0 < t ≠ 1` 连续 |
| `continuousOn_segmentModelProd_sub` | 1167 | 截断闭段上的连续性 |
| `intervalIntegrable_segmentModelProd_sub` | 1176 | **截断段可积，无 `constC0` 假设**（`ContinuousOn.intervalIntegrable`） |
| `modelProd_decomp` | 1184 | 逐点分解，把 `constC0` **精确隔离**成单独一项 |
| `continuousAt_segmentModelProdBad` | 1196 | 坏项在 `0 < t ≠ 1` 连续 |
| `continuousOn_segmentModelProdBad_sub` | 1207 | 坏项在截断段连续 |
| `intervalIntegrable_segmentModelProdBad_sub` | 1216 | 坏项在截断段可积 |
| `intervalIntegrable_segmentCanc_sub` | 1224 | `t ↦ c/t²` 在正段上可积 |
| `integral_segmentModelProd_eq_sub` | 1241 | 截断积分 = 好项积分 + 坏项积分（`integral_congr` + `integral_add`） |
| `integral_segmentCanc_eq` | 1259 | 好项闭式 `∫_{1/N}^{t0} c/t² = -c/t0 + c·N`（`integral_eq_sub_of_hasDerivAt`，原函数 `y ↦ -(c/y)`） |
| `integral_segmentModelProd_closed` | 1291 | 合并：**`∫_{1/N}^{t0} 模型乘积 = M1U(paramP N)·(1/t0 − N) + ∫_{1/N}^{t0} constC0/(t²·log(1/t))`** |

意义：论文 §18/§21 里凡是在 `t` 段上做的积分，其" poles 部分"现在有了一条**无条件**的闭式，
`constC0` 的不确定性被完整地推到了最后一个积分项里，而不再污染可积性本身。

### 本快照新踩/复用的坑

- 截断之后走的是**拓扑路线**（`ContinuousOn → intervalIntegrable`），不再需要 §2abr 那套
  `ae_restrict_iff'`/`restrict_congr_set` 测度论机器；集合成员假设一律先经
  `segmentMemSub` 转成 `0 < t ∧ t < 1`。
- `Set.uIcc_of_le hab` 是**等式** `uIcc a b = Icc a b`，不是成员蕴含 ⟹ 必须
  `rw [← Set.uIcc_of_le hle]; exact ht`。
- `HasDerivAt.inv` 作用在 `fun y => (y : ℂ)` 上会得到 `(fun y => ↑y)⁻¹`（`Pi.inv` 在 lambda **外**），
  与目标 `(fun y => (↑y)⁻¹)` 报 type mismatch ⟹ 改用 ℂ 上的 `hasDerivAt_inv`（导数为 `-((x:ℂ)²)⁻¹`）
  再 `HasDerivAt.comp x Complex.ofRealCLM.hasDerivAt`，最后 `rw [mul_one]`。
- `integral_eq_sub_of_hasDerivAt` 的结论端点形态是 `(↑(1 / ↑N))⁻¹`；先去证一条
  `((1:ℝ)/(N:ℝ) : ℂ)⁻¹ = (N:ℂ)` 再 `rw` **匹配不上**（coercion 范式不同）⟹ 就地
  `field_simp [hN0]; simp`（`simp` 内的 `map_inv₀` + `inv_inv` 才把它化简掉），不要 `ring`
  （`ring` 处理不了 `⁻¹`）。
- 两条定理首尾相接时，`rw` 后目标出现 `- -↑(M1U …) * (↑t0)⁻¹` 这种双重否定与 `sub`/`neg_mul`
  形态差 ⟹ 结尾 `simp only [neg_neg, neg_mul, sub_eq_add_neg]`。
- `simpa using` 会触发 "try 'simp' instead of 'simpa'" 的 lint；改成 `field_simp; simp` 后消失。

### 未做（边界）

* 坏项 `∫_{1/N}^{t0} constC0/(t²·log(1/t))` 的**量级**没有界。逐点界是
  `≤ ‖constC0‖/(t²·log(1/t0))`（`t ≤ t0` 时 `log(1/t) ≥ log(1/t0)`），积分后随 `t0 → 1⁻`
  以 `~ log(1/(1-t0))` 发散；也就是说**截断不是收敛装置，而是必须与论文里 `E_1`、`L_3` 的真实
  乘积结构一起看**：若下游真正需要的是 `E_1mean·L3mean` 在 `t → 1` 的极限，这条极限不存在（`constC0 ≠ 0` 时）。
  这正是 §2abq 用 `not_intervalIntegrable_of_sub_inv_isBigO_punctured` 证过的现象的定量化后续。
* 没有改动 `segmentMellin`（仍是 `… ..(1 : ℝ)` 的闭段定义），也没有把
  `prop184b_smoothLayer_paper`（`Goldbach/PerronTypeIReduction.lean:10422` 的 `def … : Prop`）
  改写成带 `t0 < 1` 截断的形式 —— 这需要用户批准，因为它改变论文对齐口径。
* `Vmin_31_perron_axiom`（`Chapter19_ZeroResidual.lean:644`）、`Cmin_o_of_N`(:649)、
  `Vmin_11_o_of_NL`/`Vmin_21_o_of_NL`（`Chapter20b_TypeITargets.lean:264,268`；
  `PerronTypeIReduction.lean:17,18`）、`pnt_effective`、`siegel_walfisz`、
  `vinogradov_korobov_L_bound` 全部原样保留。

### 验证

* 探针 `/tmp/Check_abs1.lean`（`namespace T21`）：`lake env lean` EXIT=0，0 error、0 Lean warning、
  0 `sorry`（迭代 6 轮：abs4→abs11，记录见上"坑"）。
* 13 个新名（含未交付的候选名）在仓库 + `Check.lean` 冲突扫描全部 0 命中。
* 合并 1099 → 1301 行；插入前显式 `assert` 了 `lines[1096..1098]` 的锚点内容，插入后用
  python 逐行比较确认"§2abq+§2abr 区域（前 1098 行）逐字不变"、"末尾 `end` 仍是最后一行"。
* 合并后单文件 `lake env lean Goldbach/PerronProductDecomposition.lean` EXIT=0、0 error、0 Lean warning。
* 全量 `lake build`（两次，注释修订后重跑）：**Build completed successfully (8801 jobs)**，
  `grep -c "error:"` = 0，日志含 `Built Goldbach.PerronProductDecomposition`。
* `Check.lean` 追加 13 条 `#print axioms`（共 254 条），本节点名输出全部
  `[propext, Classical.choice, Quot.sound]`；无 `sorryAx`。
* `Goldbach/PerronProductDecomposition.lean` 内 `sorry` 计数 0；`^axiom `/`^opaque ` 全仓库仍 **21**，
  分布未变（Chapter18 5、Chapter19 2、Chapter20b 2、Chapter20 1、Chapter9a 1、Literature 2、
  PerronTypeIReduction 8）。
* 代码提交 `55d8e8a`（imzhou，未 push、未建 PR；4 个未跟踪文件保持未跟踪）。

### 下一步

A. 坏项的显式上界与发散速率（把"截断不是收敛装置"写成定理，例如
   `∫_{1/N}^{t0} 1/(t² log(1/t)) ≥ c·log(1/(1-t0))`），从而**明确**论文 §18.4b 的段乘积表示
   必须在 `t=1` 端点之外另作处理；
B. 待用户批准：把 `prop184b_smoothLayer_paper` / `segmentMellin` 改写成截断（`t0 < 1`）形式，
   并把 §21 的段恒等式按 `t0 → 1⁻` 重述；
C. 与 `constC0` 无关的主线：`t` 域五类逆换字典的第三/四/五行（`Complex.gamma` 与 reciprocal
   gamma 的整化）、以及 `Vmin_31_perron_axiom` 本体的围道移动。

## §2abt — size of the cut-off tail (`PerronProductDecomposition.lean:1302–1463`)

**Trigger.** §2abs produced, for `1 ≤ N`, `1/N ≤ t0 < 1`,
`∫_{1/N}^{t0} modelProd = M1U(paramP N)·(1/t0 − N) + ∫_{1/N}^{t0} constC0/(t²·log(1/t))`
(`integral_segmentModelProd_closed`, :1291) but deliberately left the second term unmeasured.  The
paper's claims at `Goldbach.txt:2400` and `:2418` are `O(1)` bounds on the **closed** interval
`1/N ≤ t ≤ 1`, so the question that decides whether §2abs is usable at all is: does that term stay
bounded as `t0 → 1⁻`, and does the cut-off integral have a limit?

**What is now settled.** The bad term is bounded, not convergent.  Pointwise
`‖constC0/(t²·log(1/t))‖ ≤ ‖constC0‖/(t²·log(1/t0)) ≤ ‖constC0‖·N²/log(1/t0)` (the minimum of
`log(1/t)` on the segment is at the right endpoint), and the integral is
`≤ ‖constC0‖·N²·(t0 − 1/N)/log(1/t0)`.  Since `log(1/t0) ~ 1 − t0` the bound **diverges** like
`(1 − t0)⁻¹`.  So the cut-off is a bookkeeping device, not a regularisation: whatever the paper means
by `O(1)` on `[1/N, 1]` must come from the coefficient, not from the limiting procedure.  The only
limit statement available is conditional: if `(constC0 : ℂ) = 0` the bad integrand is *identically*
zero (`integral_segmentBad_eq_zero_of_constC0`, no segment hypothesis needed) and then
`t0 ↦ ∫_{1/N}^{t0} modelProd → M1U(paramP N)·(1 − N)` along `t0 → 1⁻` inside `Ioo (1/N) 1`.
Combined with §2abr's `intervalIntegrable_segmentModelProd_iff` (integrable on the full segment
`↔ constC0 = 0`) the two facts agree: `c_0 = 0` is exactly the missing input, and the paper never
supplies it (`:450`, `:455` treat `c_0` as an unspecified effective constant, and `:2402` keeps
`+ c_0/t` as a live term).

**Delivered** (`Goldbach/PerronProductDecomposition.lean`, all unconditional, sorry-free):

| name | line | role |
|---|---|---|
| `norm_segmentBad_le_of_mem` | 1326 | pointwise `‖bad t‖ ≤ ‖constC0‖/(t²·log(1/t0))` via monotonicity of `log(1/t)` |
| `norm_segmentBad_le_C` | 1357 | same with `1/t² ≤ N²`, i.e. a constant in `N, t0` only |
| `norm_integral_segmentBad_le` | 1389 | `‖∫ bad‖ ≤ ‖constC0‖·N²·(t0 − 1/N)/log(1/t0)` — the divergence is explicit |
| `tendsto_segmentCanc` | 1404 | the pole term alone: `∫_{1/N}^{t0} c/t² → c·(N − 1)` as `t0 → 1⁻` |
| `integral_segmentBad_eq_zero_of_constC0` | 1421 | `constC0 = 0 ⇒ ∫ bad = 0`, no hypothesis on the segment |
| `tendsto_segmentModelProd_of_constC0` | 1434 | conditional limit `M1U(paramP N)·(1 − N)` for the whole model product |

**Snapshot traps hit this round** (recorded so they are not rediscovered):

1. `Set.Ioc_subset_Icc_right` does not exist in this Mathlib snapshot — the needed lemma is
   `Set.Ioc_subset_Icc_self : Set.Ioc a b ⊆ Set.Icc a b`.
2. `rw [norm_segmentBad_le_of_mem …]`-style norm reduction: root-level `norm_ofReal`/`norm_eq_abs`
   are not accessible, `RCLike.norm_ofReal` does not fire as a `rw` pattern, but the repository's own
   `norm_ofReal_abs (r : ℝ) : ‖(↑r : ℂ)‖ = |r|`
   (`Goldbach/Chapter9_PNTSmoothApproximation.lean:423`) does.  It must be listed **twice** in the
   `rw` chain: one `rw` pass rewrites only the occurrences matching the first metavariable
   instantiation, so `‖↑t‖` and `‖↑(log (1/t))‖` need two passes.
3. `intervalIntegral.norm_integral_le_of_norm_le_const` takes the bound **pointwise on
   `Set.uIoc a b`** (not a.e.) and concludes `≤ C * |b − a|`; the `abs` then needs
   `rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h` rather than `rwa`, because the goal is stated
   without the `abs`.
4. `integral_congr` cannot prove `∫ f = 0` — its conclusion is `∫ f = ∫ g`, so `0` leaves the
   codomain/typeclass arguments unterminable ("typeclass instance problem is stuck:
   `NormedSpace ℝ ?m`").  Prove the integrand equality by `funext` (here `h0 ▸ zero_div`), `rw` it
   under the binder, then `simp`.
5. `Filter.Tendsto.congr' : f₁ =ᶠ[l] f₂ → Tendsto f₁ l l₂ → Tendsto f₂ l l₂` — it transports limits
   **from** `f₁` **to** `f₂`, so a closed-form lemma stated as `∫ = expr` must be fed as
   `(expr_eq : …).symm` inside `filter_upwards`.
6. `ContinuousAt` arithmetic for `fun t0 => (M1U (paramP N : ℝ) : ℂ) * (t0 : ℂ)⁻¹ − …` elaborated in
   one `refine` leaves stuck `NormedSpace` instance problems; splitting into typed `have`s
   (`hinv1`, `h1`, `h2c`, then `h1.sub h2c`) fixes it.
7. `simpa using hcont.tendsto` yields the limit in the form `−c + c·↑N` (resp. `M − M·↑N`); the
   factorised form `c·(↑N − 1)` must be obtained by a separate `ring` equation rewritten into the
   hypothesis, not by `simp`.

**Not done here.** No upper bound that is uniform in `N` (the `N²` is real, not an artefact).
`segmentMellin` and the `Prop` `prop184b_smoothLayer_paper`
(`PerronTypeIReduction.lean:10422`) are still stated on the uncut-off interval and therefore still
carry the `t = 1` problem diagnosed in §2abs; changing their statements needs the user's approval.
Nothing here touches the axioms: `Vmin_31_perron_axiom`, `Cmin_o_of_N`,
`Vmin_11_o_of_NL`/`Vmin_21_o_of_NL`, `pnt_effective`, `siegel_walfisz`,
`vinogradov_korobov_L_bound` are all unchanged, and the `axiom`/`opaque` tally is still 21.

**Verification.** `lake env lean Goldbach/PerronProductDecomposition.lean` exit 0, 0 errors, 0 Lean
warnings; full `lake build` "Build completed successfully (8801 jobs)" with 0 `error:` lines;
`Check.lean` (now 327 lines) reports for the six new names
`depends on axioms: [propext, Classical.choice, Quot.sound]` and 0 `sorryAx` in 260 axiom lines;
`grep -c sorry` in the modified file is 0 (the only two `sorry` matches in `Goldbach/*.lean` are the
words inside docstrings at `PerronTypeIReduction.lean:10835, 11081`).  Code commit `3fc6a90`.

**Next.** A (main line, Appendix B.2): the weighted Perron kernel `y^s/(s(s+1))` on a rectangle —
first real use of `MeasureTheory.Integral.rectangle` / residues in this repository, delivering
`(1/2πi)∮ = max(0, 1 − y⁻¹)`-type values by summing the residues at `s = 0, −1`; that is the piece
the paper's Appendix B uses and which no file here constructs.  B: with A in hand, restate
`prop184b_smoothLayer_paper` with the `t0 < 1` cut-off (needs user approval).  C: route
`tendsto_segmentModelProd_of_constC0` into the named-gap `Prop`s
(`contourShift_o_of_trunc_and_model`, `PerronTypeIReduction.lean:2932`) so that `constC0 = 0`
becomes an explicit, citable hypothesis of the reduction rather than an unstated reading of the paper.

## §2abu — Appendix B.2 weighted kernel `y^s /(s(s+1))`: the two-pole residue pickup (`Goldbach/PerronContour.lean:1727–1941`)

**Trigger.** §2abt listed "A (main line, Appendix B.2)" as the next step: the paper derives its
smooth cut-off from the *weighted* Perron kernel
(`Goldbach.txt:3663–3672`, `Σ_{n≤X} a_n(1 − n/X) = (1/2πi)∫_{(c)} A(s) X^s/(s(s+1)) ds`).
`PerronContour.lean` had only built the *unweighted* kernel `y^s/s` of B.1 (`perronKernel`,
`perronKernel_residue`, `rectBoundary_perronKernel_eq_two_pi_I`, `perronVert_shift_across_pole`).
The weighted kernel — the object that makes the triangular weight `1 − n/X` appear at all, and hence
the object that any honest "sharp cut ⟹ smooth layer" step must go through — existed nowhere in the
repository.  This section constructs it.

**Correction to the §2abt plan, recorded honestly.** The plan said this would be the "first real use
of `MeasureTheory.Integral.rectangle` / residues in this repository".  That is *not* what happened,
and the reason is a property of this toolchain snapshot, not a choice:
* newly imported Mathlib modules fail to build at all — `import
  Mathlib.MeasureTheory.Integral.IntervalIntegral` and `import Mathlib.Analysis.Analytic.Cauchy`
  both error with `object file '.../.lake/build/lib/lean/…olean' of module … does not exist`,
  because that module was never compiled into the cached `mathlib` olean tree; only modules already
  reachable from the repo's own imports can be used;
* and even through the module that *is* built
  (`Mathlib.Analysis.Complex.CauchyIntegral`), the residue API is absent in this snapshot:
  `residue`, `isolatedSingularity`, `MeasureTheory.Integral.circle`,
  `MeasureTheory.Integral.rectangle`-with-residues lemmas (`HasSumResidues`,
  `cauchy_integral_formula_circle`, `Complex.sum_residue_eq_integral_circle`,
  `AnalyticOn.eventuallyEq_integral_circle`) are all *unknown identifiers*.

So the residue computation is carried out on the repository's own hand-made contour framework
(`rectBoundary`, §2ab-series), which is *more* faithful to how every other contour identity in this
project is proved — and, importantly, it is a real proof, not a restatement as an axiom.

**Delivered (all unconditional; 0 `sorry`; 0 new axioms).**

| name | line | what it gives |
|---|---|---|
| `perronWeightedKernel` | 1761 | `y^s / (s(s+1))`, the B.2 kernel as a ℂ-valued function of `s` |
| `perronWeightedKernel_eq_sub` | 1764 | partial fractions `= y^s/s − y^s/(s+1)` off `{0, −1}` — the bridge to the unweighted machinery |
| `perronNum_negOne` | 1773 | `perronNum y (−1) = y⁻¹` for `y > 0` (the *second* residue value; `Complex.exp_log`) |
| `intervalIntegrable_rectEdges` | 1782 | the 4-fold edge `IntervalIntegrable` package `rectBoundary_sub` demands |
| `rectBoundary_perronWeightedKernel_eq` | 1800 | **main theorem**: `∮_{∂R} y^s/(s(s+1)) ds = 2πi·(1 − 1/y)` for `a < −1`, `0 < b`, `0 < T` |
| `perronWeightedVert`, `perronWeightedHoriz` | 1883, 1886 | the weighted vertical/horizontal pieces, mirroring `perronVert`/`perronHoriz` |
| `rectBoundary_perronWeightedKernel_decomp` | 1890 | `∮ = H(−T) − H(T) + V(b) − V(a)` by `simp` unfolding of `rectBoundary` |
| `perronWeightedVert_shift_across_poles` | 1900 | **the contour shift**: `V_y(c) − 2πi(1 − 1/y) = V_y(a) + H(T) − H(−T)`, `a < −1 < 0 < c`, finite `T` |
| `one_sub_inv_eq_max`, `kernelValue_eq_max` | 1918, 1933 | `1 − 1/y` (resp. `1 − n/X`) in the `if`-form *is* `max 0 (·)` — the paper's weight, identified |

The proof of `rectBoundary_perronWeightedKernel_eq` is: unfold the kernel into the difference with
`rectBoundary_congr` (12 edge non-vanishing facts, each `intro x h; have := congrArg Complex.im h;
simp at this; linarith` — no edge of the rectangle `a + Iℝ`, `b + Iℝ`, `x − iT`, `x + iT` meets `0`
or `−1`), then apply the rectangle Cauchy integral formula
`rectBoundary_div_sub_eq_two_pi_I_mul` (line 1065) twice, at `w = 0` and at `w = −1`, to
`perronNum y` (differentiable on all of ℂ by `differentiable_perronNum`), and recombine with
`rectBoundary_sub`.  `w = 0` gives `2πi · perronNum y 0 = 2πi` (`perronNum_zero`), `w = −1` gives
`2πi · perronNum y (−1) = 2πi y⁻¹`, so the difference is `2πi (1 − y⁻¹)` — precisely the two residues
the paper writes down without proof.  `perronWeightedVert_shift_across_poles` then discharges the
"move the line of integration across both poles" step as a `linear_combination` of the decomposition.

**What is *not* claimed.** No `T → ∞` limit is taken, so no decay in `T` is used (`perronHoriz` does
not vanish here by fiat — it is present as a term, which is the honest finite-`T` statement); no
Dirichlet series `A(s) = Σ a_n n^{−s}` is introduced, hence no summation over `n` and no interchange
of sum and integral.  So §2abu is the *kernel-level* input to Appendix B.2, not B.2 itself.  What
remains to reach the paper's display is (i) the bound `‖y^{a+it}/((a+it)(a+1+it))‖ ≤ y^a/((-a)(-a-1))`
making the shifted vertical line `a → −∞` negligible, and (ii) summing against `a_n` at `y = X/n`.
Neither is available from what is here yet, and nothing in this section should be cited as if it were.

**Pitfalls found in this snapshot** (each cost an iteration):
1. `import` of an unbuilt Mathlib module is fatal (`olean … does not exist`) — see above.
2. `(2 * π * I : ℂ)` in a *bare* `have` without a type annotation makes Lean fail with
   "don't know how to synthesize implicit argument `π`"; annotate the `have` fully (or `open scoped
   Real`, which `PerronContour.lean` already does).
3. Passing `(𝕜 := ℝ)` explicitly to a Mathlib lemma here is rejected as *invalid argument name* — the
   field belongs to a different typeclass; do not guess named instance arguments.
4. `have ha : a < (0 : ℂ).re := by simpa using ha'` fails (linarith emits a ring-normalised proof
   term that `simpa`'s shape check rejects); `by simp; linarith` works.
5. `Complex.log` vs `Real.log` at `−1`: `perronNum` is written with `Complex.log`, so
   `perronNum_negOne` needs `Complex.log (y : ℂ) = (Real.log y : ℂ)`, proved by `Complex.ext_iff` from
   `Complex.log_re` (`abs` → `abs_of_nonneg`) and `Complex.arg_ofReal_of_nonneg`.  There is no
   `complexLog_ofReal`-style coercion simp-lemma that closes it in one step for the *negative* exponent
   branch (`exp_neg`, then `Complex.exp_log`).
6. `Continuous.intervalIntegrable` leaves the measure slot as a metavariable in this snapshot; use
   `h.continuousOn.intervalIntegrable`.
7. Nested `And` has only two fields: the 4-tuple returned by `intervalIntegrable_rectEdges` must be
   read as `i.1, i.2.1, i.2.2.1, i.2.2.2` — `i.3`/`i.4` do not exist.
8. A `funext`-proved function equality `hsub : (fun s => f s - g s) = f - g` must be rewritten
   *forward* (`rw [hsub]`) to expose the Pi-form that `rectBoundary_sub` expects; `rw [← hsub]` finds
   no pattern.
9. `le_or_lt` is not an identifier here — use `by_cases h : (1 : ℝ) ≤ y`.
10. To get `1 ≤ 1/y` the argument order is `one_div_le_one_div zero_lt_one hy0`, not
    `one_div_le_one_div hy0 zero_lt_one`.

**Axiom discipline.** `Vmin_31_perron_axiom`, `Cmin_o_of_N`, `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL`,
`pnt_effective`, `siegel_walfisz`, `vinogradov_korobov_L_bound` and the rest are untouched; the
`axiom`/`opaque` tally is still 21 and `Vmin_31_perron_axiom` is still declared at
`Chapter19_ZeroResidual.lean:644`.

**Verification.** `lake env lean Goldbach/PerronContour.lean` exit 0, 0 errors, and 0 warnings inside
the new region (the pre-existing `unusedSimpArgs` warnings at lines 101/102/183 are untouched); full
`lake build` → "Build completed successfully (8801 jobs)", 0 `error:` lines.  `Check.lean` (now 336
lines) reports `depends on axioms: [propext, Classical.choice, Quot.sound]` for all eight new
propositions (268 axiom lines in total, 0 `sorryAx`).  `grep -n sorry Goldbach/PerronContour.lean`
is empty.  Code commit `fa139ff`.

**Next.** A: the left-line estimate `‖perronWeightedKernel y (a + it)‖ ≤ y^a/((-a)(-a-1))` for
`a < −1`, which is what turns `perronWeightedVert_shift_across_poles` into an asymptotic statement
and is the only place where `y = X/n` decay can enter.  B: assemble
`Σ_{n ∈ Finset.Icc 1 N} a_n · perronWeightedVert (X/n) c T` into the paper's (B.1)/(B.2) identity —
needs the sum/integral interchange, i.e. `integral_finset_sum`-style machinery on
`perronWeightedKernel`, and is the natural home for a *named-gap* `Prop` rather than an axiom.
C: route `constC0 = 0` (from §2abt/§2abr) into `contourShift_o_of_trunc_and_model`
(`PerronTypeIReduction.lean:2932`) so the reduction's hypotheses become explicit; `B`/`C` do not
remove `Vmin_31_perron_axiom` by themselves.

## §2abv — the two ends of the Appendix B.2 shifted contour, bounded (`Goldbach/PerronContour.lean:1943–2147`)

**Trigger.** §2abu delivered the weighted contour-shift *identity*
`V_y(c,T) − 2πi(1 − 1/y) = V_y(a,T) + H_y(T,a,c) − H_y(−T,a,c)`.  The paper's Appendix B.2/B.3
(`Goldbach.txt:3663–3690`) goes on to say that the left vertical piece dies as `a → −∞` and the
horizontal pieces die as `T → ∞`, and uses this to replace a sharp cut by the triangular weight
`max(0, 1 − n/X)`.  Those two vanishing claims had no counterpart anywhere in this repository: the
unweighted file has `perronVert_norm_le`/`perronHoriz_norm_le_explicit` for `y^s/s`, but nothing for
`y^s/(s(s+1))`.  This section bounds the two ends, so the identity becomes an estimate.

**Delivered (all unconditional; 0 `sorry`; 0 new axioms).**

| name | line | content |
|---|---|---|
| `perronNum_norm_eq_rpow` | 1980 | `‖perronNum y s‖ = y ^ s.re` for `y > 0` — `Im s` is norm-free |
| `norm_perronWeightedKernel_eq` | 1988 | `‖kernel‖ = y^re s / (‖s‖·‖s+1‖)` off the two poles |
| `rpow_le_max_endpoints` | 1997 | `y^x ≤ max (y^a) (y^b)` on `[a,b]` (splits at `y = 1`) |
| `norm_perronWeightedKernel_left_le` | 2007 | `a < −1` ⟹ `‖kernel (a+it)‖ ≤ y^a/((-a)(-a-1))` |
| `norm_perronWeightedKernel_horiz_le` | 2036 | `T ≠ 0` ⟹ `‖kernel (x+iT)‖ ≤ y^x/T²` |
| `norm_perronWeightedHoriz_le` | 2064 | `‖H_y(T,a,b)‖ ≤ (b−a)·max(y^a,y^b)/T²` |
| `perronWeightedHoriz_tendsto_zero` | 2084 | `Tendsto (λ T, H_y(T,a,b)) atTop (𝓝 0)` — a real limit |
| `norm_perronWeightedVert_left_le` | 2103 | `‖V_y(a,T)‖ ≤ 2T·y^a/((-a)(-a-1))` |
| `norm_perronWeightedVert_shift_le` | 2123 | `‖V_y(c,T) − 2πi(1−1/y)‖ ≤ 2T·y^a/((-a)(-a-1)) + 2(c−a)·max(y^a,y^c)/T²` |

The mechanism is only the modulus formula plus the two distance facts
`|re s| ≤ ‖s‖`, `|im s| ≤ ‖s‖` (`Complex.abs_re_le_norm`, `Complex.abs_im_le_norm`): a double pole is
quadratically small away from the origin, which is exactly why the weighted kernel — and not the
unweighted one — has integrable horizontal segments.  No residue theorem is used: these are pointwise
norm bounds integrated with `intervalIntegral.norm_integral_le_of_norm_le` (a.e./`Ioc` form, as in
`perronVert_norm_le`) and, for the limit, `squeeze_zero'` + `Tendsto.const_div_atTop`.

**What is *not* claimed.** The left-segment bound keeps the factor `T` (from integrating over a
segment of length `2T`), so `‖V_y(a,T)‖ → 0` needs `a → −∞` *at fixed* `T`, and the horizontal bound
needs `T → ∞` at fixed `a`; the two are proved separately and the combined double limit is **not**
packaged into a single theorem, because nothing here says which order the paper intends.  Also, all
of it is kernel-level: no `A(s) = Σ a_n n^{−s}` is introduced, so no interchange of sum and integral
has been justified, and `y = X/n` never appears.  Consequently §2abv does not by itself imply any
`o(·)` statement about `Vmin`, and nothing in the reduction chain may cite it as if it did.

**Pitfalls found in this snapshot** (each cost an iteration):
1. `div_le_div_iff`, `div_le_div_of_le`, `div_le_div_right`, `Filter.squeeze_zero` and
   `Filter.eventually_of_forall` are *not* reachable from this file's imports; the usable forms are
   `div_le_div_of_nonneg_left (ha : 0 ≤ a) (hc : 0 < c) (hcb : c ≤ b) : a / b ≤ a / c`,
   `gcongr`, `squeeze_zero'` and `eventually_atTop.mpr ⟨…, …⟩`.
2. `positivity` refuses `0 < T * T` from `T ≠ 0` ("would be possible to prove nonzeroness");
   `mul_self_pos.mpr hT` is the right term.
3. `Filter.Tendsto.atTop_mul_atTop` needs `IsOrderedMonoid ℝ`, which is *not* available (ℝ is not
   multiplicatively ordered), so `Tendsto (λ T, T * T) atTop atTop` must be built from
   `tendsto_atTop_atTop.mpr` with an explicit witness (`max 1 (b + 1)`).
4. `intervalIntegral.norm_integral_le_of_norm_le` expects the bound a.e. on `Set.Ioc a b` (not
   `uIoc`), so `Set.uIoc_of_le` must **not** be rewritten here — `Set.Ioc_subset_Icc_self` applies
   directly.
5. `le_or_lt` is still unknown; `rcases le_total 1 y with h | h` is the working split.
6. `tendsto_zero_iff_norm_tendsto_zero` cannot be used as
   `(tendsto_zero_iff_norm_tendsto_zero (f := ·)).mp` because its *filter* binder is named `a` and
   stays unresolved; `rw [tendsto_zero_iff_norm_tendsto_zero]` works.
7. **A term of the form `rw [show t = u by simp [lemmas]] at h` compiled in a standalone probe but
   broke with a parser error (`unexpected token ']]'`) inside `PerronContour.lean`** — the same bytes,
   a different file.  Splitting it into `have he : t = u := by simp […]` + `rwa [he] at h` fixes it.
   Worth remembering: probe-green does not guarantee merge-green.
8. `mul_le_mul_of_nonneg_right h1 (le_of_lt (by linarith : (0 : ℝ) < x)))` fails (linarith sees an
   unresolved meta); `have hpos : (0 : ℝ) ≤ x := le_trans (le_of_lt zero_lt_one) h1` is deterministic.

**Axiom discipline.** Unchanged: `axiom`/`opaque` tally still 21, `Vmin_31_perron_axiom` still at
`Chapter19_ZeroResidual.lean:644`, `Cmin_o_of_N`, `Vmin_11_o_of_NL`/`Vmin_21_o_of_NL`, `pnt_effective`,
`siegel_walfisz`, `vinogradov_korobov_L_bound` untouched.

**Verification.** `lake env lean Goldbach/PerronContour.lean` exit 0, 0 errors, 0 warnings in the new
region; full `lake build` → "Build completed successfully (8801 jobs)", 0 `error:` lines; `Check.lean`
(now 347 lines) reports `depends on axioms: [propext, Classical.choice, Quot.sound]` for all nine new
names (277 axiom lines, 0 `sorryAx`); `grep -n sorry Goldbach/PerronContour.lean` empty.  Code commit
`231cb57`.

**Next.** A: the sum side — assemble `Σ_{n ∈ Icc 1 N} a_n · perronWeightedVert (X/n) c T` with
`integral_finset_sum`/`Finset.sum` linearity and state the resulting weighted Perron formula as a
named-gap `Prop` (this is the first place a hypothesis about `a_n` must appear, and the honest place
to record that the paper never supplies one).  B: `a → −∞` as a literal `Tendsto` for fixed `T`
(needs `Tendsto (λ a, y^a) atBot (𝓝 0)` for `1 < y`, i.e. `Real.tendsto_rpow_atBot` if present).
C: route §2abt's `constC0 = 0` into `contourShift_o_of_trunc_and_model`
(`PerronTypeIReduction.lean:2932`) so it becomes an explicit hypothesis.  None of A/B/C removes
`Vmin_31_perron_axiom`.

## §2abw — the summed (Dirichlet-polynomial) kernel: Appendix B.1 + B.2 residue side (`Goldbach/PerronContour.lean:2150–2449`)

Paper target (`Goldbach.txt:3663–3672`): for `X > 0`, `D(s) = Σ_{n ≤ N} a_n n^{−s}`,

    Σ_{n ≤ X} a_n (1 − n/X) = 1/(2πi) ∫_{(c)} A(s) X^s/(s(s+1)) ds,   A(s) = Σ_n a_n n^{−s}.

§2abu built the *single-term* kernel `y^s/(s(s+1))` and its two-pole pickup.  §2abw builds the
*sequence* side, i.e. the identity that makes `A(s) X^s` a Dirichlet polynomial in the first place.

| name | what is actually proved |
| --- | --- |
| `perronNum_mul_of_pos` | `(y z)^s = y^s z^s` for `0 < y, z` (via `Real.log_mul`) |
| `perronNum_div` | `(y/z)^s = y^s · z^{−s}` for `0 < y, z` — the step the paper uses silently |
| `perronNum_one_of_pos` | `y^1 = y` (value read off at the second pole) |
| `perronDirichlet` | `D(s) = Σ_{n ∈ Icc 1 N} a n · perronNum (n:ℝ) (−s)` — a finite sum, hence entire |
| `perronDirichlet_zero` / `perronDirichlet_negOne` | `D(0) = Σ a n`, `D(−1) = Σ a n · n` (exact, not asymptotic) |
| `differentiable_perronDirichlet` / `continuous_perronDirichlet` | `D` is entire |
| `perronWeightedDirichletKernel` | `s ↦ X^s D(s)/(s(s+1))` |
| `perronWeightedDirichletKernel_eq_sub` | partial fractions off the poles |
| `perronWeightedDirichletKernel_eq_sum` | `Σ_n a_n · perronWeightedKernel (X/n) s = X^s D(s)/(s(s+1))` |
| `intervalIntegrable_rectEdges_div_id` / `_div_add_one` | reusable eight-edge integrability bundles |
| `rectBoundary_perronWeightedDirichletKernel_eq` | `∮ X^s D(s)/(s(s+1)) ds = 2πi (Σ a_n − X^{−1} Σ n a_n)` |
| `perronWeightedDirichletVert` / `_Horiz`, `rectBoundary_perronWeightedDirichletKernel_decomp` | the four pieces of the rectangle |
| `perronWeightedDirichletVert_shift_across_poles` | `Vert_c − 2πi(Σ a_n − X^{−1} Σ n a_n) = Vert_a + Horiz_T − Horiz_{−T}` |

**No hypothesis on `a_n` was needed, and none was invented.**  Every sum above is over the finite set
`Icc 1 N`, so no growth, no support condition, no Euler-product property, no convergence — in short
none of the things the paper never states for `a_n` — is assumed here.  This is *not* evidence that
the paper's `a_n` are harmless: the moment `N → ∞` or the `T → ∞`/`a → −∞` limits are taken, some
bound on `a_n` becomes unavoidable, and the paper supplies none in Appendix B.  That silence remains
recorded here as a gap in the paper, not in this development.

**Gap found while stating the residue value (important).**  My pickup is
`2πi · Σ_{n ≤ N} a_n (1 − n/X)` — with `1 − n/X` *negative* for `n > X` — whereas the paper's left
hand side is `Σ_{n ≤ X} a_n (1 − n/X)`, i.e. the weight `max(0, 1 − n/X)` of §2abu's
`kernelValue_eq_max`.  The two agree only because the terms with `n > X` contribute **zero to the
vertical integral**, which is a *different* contour move: for `0 < y < 1` the kernel decays as
`Re s → +∞`, so shifting the rectangle's **right** edge `b → +∞` (poles excluded) kills those terms.
§2abw does not do that shift, so it must not be read as proving the paper's truncated form; what is
proved is the exact finite identity with all `n ≤ N` present.  Recorded so that no later stage can
quietly identify `Σ_{n ≤ N} a_n(1 − n/X)` with `Σ_{n ≤ X} a_n(1 − n/X)`.

**Snapshot traps hit in this stage.**
1. `rw [someDef]` is impossible for a plain `def` (no equation lemma is generated for a
   non-pattern-matching definition): `unfold`/`show`, or add an explicit `…_apply : f x = … := rfl`
   lemma.  §2abu's `perronWeightedKernel_eq_sub` got away with `unfold` for the same reason.
2. `intervalIntegrable_rectEdges (f := fun s => F s / s) (hcont.comp (by fun_prop)).div (by fun_prop) h …`
   **fails**: because the anonymous `f` makes the expected argument type reducible immediately,
   `fun_prop` runs against an undetermined meta (`unable to prove Continuous ?m.578`).  The
   *visually identical* code in §2abu works only because `f := perronKernel y` is a `def` application.
   Fix: prove the four edge parametrisations' continuity in standalone fully-typed `have`s and wrap
   them in the two new helper lemmas.  General lesson: never leave `by fun_prop` in an argument
   position whose type depends on a metavariable that the same expression is supposed to determine.
3. `rw [perronDirichletNumerator_apply]` before `field_simp` *re-introduced* the unfolding as an
   open goal (`⊢ perronDirichletNumerator X N a s = perronNum X s * perronDirichlet N a s`); using
   `unfold perronWeightedDirichletKernel perronDirichletNumerator` alone is fine.
4. `Differentiable.sum` in this snapshot takes **only** the hypothesis (the finset is an implicit
   from the sum) and its conclusion is `Differentiable 𝕜 (∑ i ∈ s, f i)` with a *function-valued*
   sum, so a `show` to `fun x => ∑ i ∈ s, f i x` is rejected as "not definitionally equal".
   Working form: rewrite with a `funext`-proved `(∑ n ∈ Icc 1 N, fun s => …) = perronDirichlet N a`
   and then `refine Differentiable.sum (fun n _ => …)`; the summand needs `|>.const_mul _` because
   `a n * perronNum (n:ℝ) (−·)` is not syntactically `perronNum (n:ℝ) (−·)`.
5. `perronNum_one` is **already used in the root namespace** by `Chapter18c_TypeIPerron.lean:185`
   with the identical statement *and* identical proof; since `Chapter18c → PerronD31 → PerronContour`,
   re-adding the name upstream is an "already introduced" build error.  `perronNum_mul` similarly
   exists as `Goldbach.TypeIReduction.perronNum_mul` (under the weaker `≠ 0`).  Both new names got an
   `_of_pos` suffix.  Lesson: the conflict scan must include **downstream** files in the root
   namespace, not just what is imported from upstream.
6. After `rw [perronNum_one_of_pos (n : ℝ) …]` the goal is `a n * ↑↑n = a n * ↑n` (nested `ℕ → ℝ → ℂ`
   cast vs direct `ℕ → ℂ` cast): `rw`/`mul_comm` cannot close it, `simp` can.
7. Direction of `Complex.exp_neg : exp (−z) = (exp z)⁻¹`: to rewrite `(exp z)⁻¹` into `exp (−z)` one
   needs `← Complex.exp_neg` **first**, then a `ring`-level `hneg : (−s) * ↑(log z) = −(s * ↑(log z))`.
   The other order reports "Did not find an occurrence of the pattern".
8. Point sums are written `∑ n ∈ s, f` in this snapshot (`∑ n in s, f` is a parse error).

**Not claimed.**  The weighted Perron *formula* proper is not proved: the sum of the four edge
integrals is not yet the integral of the sum (`Σ A n • perronWeightedVert (X/n) c T =
perronWeightedDirichletVert X N A c T` needs `intervalIntegral.integral_finsetSum` plus the
`0 < c` continuity hypothesis), there is no `1/(2πi)` normalisation anywhere in §2abw, no `T → ∞`
limit, no `a → −∞` limit, no `b → +∞` (right-edge) shift, and no size bound for the summed left
vertical (which grows like `Σ |a_n| (X/n)^a`, i.e. it needs a bound on `D`).

**Axiom discipline.**  Unchanged: no `axiom`/`opaque` added, removed or weakened; the repository
tally is still 21 (note: a naive `grep -rn '^axiom '` now returns 22 because
`PerronTypeIReduction.lean:113,1161,1259,2956,4069,4176` and `PerronContour.lean`'s §2abw header wrap
"axiom" at the start of a prose line — count only `^axiom <name> :`), and `Vmin_31_perron_axiom` is
still at `Chapter19_ZeroResidual.lean:644` together with `Cmin_o_of_N`, `Vmin_11_o_of_NL`,
`Vmin_21_o_of_NL`, `pnt_effective`, `siegel_walfisz`, `vinogradov_korobov_L_bound`.

**Verification.**  `lake env lean Goldbach/PerronContour.lean` exit 0, `grep -c error` = 0, all 19
remaining `warning:` lines are at lines ≤ 2149 (pre-existing `unusedSimpArgs` lints in §2aa–§2abv,
none in the new region); full `lake build` → "Build completed successfully (8801 jobs)"; `Check.lean`
(now 364 lines) → 292 `depends on axioms` lines, 0 `sorryAx`, and all fifteen new names report
`[propext, Classical.choice, Quot.sound]`; `grep -n sorry Goldbach/PerronContour.lean` empty; the
diff against the pre-merge backup is a pure append (`git diff` shows the old trailing `end` re-added
after the new section, 301 insertions / 1 deletion where that deletion is the `end` line itself).
Code commit `4bccf4c`.

**Next.** A: the interchange `Σ A n • perronWeightedVert (X/n) c T = perronWeightedDirichletVert X N A
c T` via `intervalIntegral.integral_finsetSum` + `MeasureTheory.integral_smul` (needs `0 < c` so the
kernel is continuous on the vertical line, and `smul_smul`/`mul_comm` juggling for the `I •` factor).
B: the **right-edge** shift for `0 < y < 1` (`perronWeightedVert y c T` with `b → +∞`), which is what
turns `1 − n/X` into `max(0, 1 − n/X)` — this is the step that closes the gap recorded above.
C: `T → ∞` for the summed horizontal pieces, `a → −∞` for the summed left vertical.
D: route §2abt's `constC0 = 0` into `contourShift_o_of_trunc_and_model`
(`PerronTypeIReduction.lean:2932`) as an explicit hypothesis.  None of A–D removes
`Vmin_31_perron_axiom`.

## §2abx — pulling the finite `a_n`-sum through the vertical integral, and naming the contour gap
(`Goldbach/PerronContour.lean:2449–2562`; commit `0d6c95f`)

Paper reference: Appendix B.1 + B.2, `Goldbach.txt:2472–2516`.  §2abu built the single-term weighted
kernel `perronWeightedKernel y s = y^s /(s(s+1))` and its truncated vertical integral
`perronWeightedVert y c T`; §2abw built the summed Dirichlet-polynomial kernel
`perronWeightedDirichletKernel X N a s = X^s D(s) /(s(s+1))`, proved it equal to
`Σ_{n≤N} a_n · perronWeightedKernel (X/n) s` pointwise, read off the two-pole residue
`2πi (Σ a_n − X⁻¹ Σ n a_n)` and shifted a finite rectangle across the poles.  What Appendix B.2 then
needs, and what this repository does **not** have, is the limit `T → ∞`.  This stage closes the only
remaining *algebraic* step — the interchange of the finite sum with the integral — and then names the
analytic remainder as a hypothesis-shaped `Prop`.

Delivered:

| name | line | content |
| --- | --- | --- |
| `perronWeightedDirichletVert_eq_sum` | 2468 | `Σ_{n≤N} A n • perronWeightedVert (X/n) c T = perronWeightedDirichletVert X N A c T` for `0 < X`, `0 < c`, any `T` |
| `residueBlock_eq_sum_one_sub` | 2515 | the §2abw residue block `Σ A n − X⁻¹ Σ n A n` equals `Σ_{n≤N} A n (1 − n/X)` |
| `perronWeightedDirichletFormula` | 2532 | **the gap itself**, as `def … : Prop`: `(1/(2πi)) · perronWeightedDirichletVert X N A c T →` residue block as `T → ∞` |
| `perronWeightedFormula_of_gap` | 2544 | reduction: that gap implies the paper-shaped `a_n`-weighted limit `→ Σ_{n≤N} A n (1 − n/X)` |

Nothing in the table asserts the gap.  `perronWeightedFormula_of_gap` is an implication whose
hypothesis is `perronWeightedDirichletFormula`; the `def` is used as a local `have`-shaped assumption
in that one theorem and is never `exact`-ed, never turned into an `axiom`, and never `sorry`-filled.

Mathlib facts used, all in this snapshot (`leanprover/lean4:v4.33.1`):
`intervalIntegral.integral_finsetSum` (its integrability slot is `∀ i ∈ s, IntervalIntegrable (f i) μ a b`),
`intervalIntegral.integral_smul`, `intervalIntegral.integral_congr`, `Continuous.intervalIntegrable`,
`Finset.smul_sum`, `smul_smul`, `div_eq_mul_inv`.  The proof is a `rw` chain, not an
estimation argument: `hswap` (move `A n •` past `I •`), `← Finset.smul_sum`, `hsmul` (`A n • ∫ = ∫ A n •`),
`hsum` (`Σ ∫ = ∫ Σ`), then `integral_congr` against the §2abw pointwise identity `heg`.

Traps found this round (worth reusing):

1. `rw [← intervalIntegral.integral_finsetSum …]` does **not** fire when the summand is
   `A n • ∫ t, f n t` — `rw` will not abstract `?f n t` out of a term where `n` and `t` are separated
   by a `smul`.  The shape that unifies is a `have` whose *stated type* pins both sides and whose
   proof is `(integral_finsetSum (fun n _ => integ_k n)).symm`; pattern unification then solves
   `?f n t =?= A n • perronWeightedKernel (X/n) (c + t·I)` because both variables occur directly.
2. `integral_smul` is genuinely ambiguous (`intervalIntegral.integral_smul` vs
   `MeasureTheory.integral_smul`) even though `open intervalIntegral` is in scope — "Ambiguous term"
   error.  Qualify it.
3. `intervalIntegral.integral_congr` takes `∀ x ∈ Set.uIcc a b, f x = g x`, so the argument is
   `fun t _ => (heg t).symm`, not `fun t => …`.
4. Re-confirmed §2abw lesson: `rw [← heq] at hgap` where `hgap : perronWeightedDirichletFormula X N A c`
   fails with "Did not find an occurrence of the pattern" — a `def … : Prop` is not reducible to `rw`.
   `unfold perronWeightedDirichletFormula at hgap` first.
5. `residueBlock_eq_sum_one_sub` needs **no** `0 < X`: at `X = 0` both sides collapse to `Σ A n`
   because `(0 : ℂ)⁻¹ = 0` and `x / 0 = 0`.  Keeping `hX` in that lemma only produced an
   unused-variable lint warning, so it was dropped; `perronWeightedDirichletVert_eq_sum` genuinely
   needs `hX` (via `perronWeightedDirichletKernel_eq_sum`, which uses `Nat.cast_pos` for `n ≥ 1` and
   `0 < X` for the exponent law).

Still missing after this stage — the genuinely analytic half of Appendix B.2, unchanged from §2abw:

- the horizontal segments of the rectangle do **not** go to `0` as `T → ∞` for free; they need the
  `1/(s(s+1))` decay plus a bound on `|D(σ+it)|` and on `X^{σ+it}` along `Re s ∈ [a, b]`.  No such
  bound is proved in this repository for the summed kernel.
- the left vertical segment at `Re s = a < −1` must be shown `o(1)`; for the single-term kernel that
  is what §2abu/`Vmin_31_perron_axiom` had to assume.  Nothing here discharges it.
- the truncation `1 − n/X → max(0, 1 − n/X)` still needs a **right-edge** shift `b → +∞`; the pickup
  proved in §2abw/§2abx is over all `n ≤ N` with the signed factor.  Repeating the §2abw warning:
  any later stage that equates `Σ_{n≤N} a_n (1 − n/X)` with the paper's `Σ_{n≤X} a_n (1 − n/X)`
  without doing that shift is an error, and this file says so.
- `Vmin_31_perron_axiom` is still an axiom; §2abx does not touch it, does not `exact` it, and does not
  claim to imply it.

Axiom discipline — and a correction to my own earlier bookkeeping.  The retained-unproven count
reported in the §2abv/§2abw entries as "21 (or 22 with a naive grep)" was produced by a
prose-contaminated pattern.  The reproducible strict count is

```
grep -rnE "^[[:space:]]*(axiom|opaque) [A-Za-z0-9_']+ *:" Goldbach/*.lean | wc -l   # → 15
```

namely **9 `axiom` declarations** (`Vmin_31_perron_axiom` `Chapter19_ZeroResidual.lean:644`,
`Cmin_o_of_N` `:649`, `Vmin_11_o_of_NL`/`Vmin_21_o_of_NL` at
`Chapter20b_TypeITargets.lean:264,268` and again at `PerronTypeIReduction.lean:17,18`,
`vinogradov_korobov_L_bound` `Chapter9a_VKUniform.lean:47`, `pnt_effective` `Literature.lean:206`,
`siegel_walfisz` `Literature.lean:228`) plus **6 `opaque`** (`constC0`, `constC3`, `g0`, `g0_33`,
`L3reg`, `zetaZeroMult`).  All 15 are unchanged by §2abx: `git diff 4bccf4c..0d6c95f --stat` touches
only `Goldbach/PerronContour.lean`, and no statement was deleted, weakened, or re-axiomatised.

Verification for this stage:

- probe `/tmp/Check_abx3.lean`: `lake env lean` EXIT=0, 0 errors, 0 warnings, 0 `sorry`.
- `lake env lean Goldbach/PerronContour.lean`: EXIT=0, 0 errors, 0 warnings; file is 2562 lines
  (`§2abw` body 2150–2448, `§2abx` body 2449–2562); insertion was a pure append —
  `diff` of the first 2448 lines against `/tmp/PC_before_2abx.lean` is empty.
- full `lake build`: "Build completed successfully (8801 jobs)"; the only diagnostics in the log are
  pre-existing namespace-duplication warnings in `Chapter12m_FejerGcd.lean` and an
  `unnecessarySimpa` note.
- `Check.lean` (untracked, 370 lines): 4 new `#print axioms` lines appended; EXIT=0; 296
  "depends on axioms" lines, **0 `sorryAx`**; all four new names reduce to
  `[propext, Classical.choice, Quot.sound]`.  Note the merged §2abx names live in the **root**
  namespace (the file has no `namespace`), so `Check.lean` must not use the `T26.` probe prefix.
- `git status --porcelain` after the commit: only the four long-standing untracked files
  (`Chapter12n_VminMajor.lean.bak`, `Check.lean`, `Goldbach/_frag2.lean`,
  `Goldbach/_frag_remainder.lean`).

Next:

- **A**: bound the horizontal pieces of `rectBoundary (perronWeightedDirichletKernel X N A) a b T`
  uniformly in `T` (needs `|D(σ+it)|^{-1}`-free polynomial growth in `t`, i.e. a genuine estimate on
  the Dirichlet polynomial on the strip), then take `T → ∞` to turn
  `perronWeightedDirichletVert_shift_across_poles` into the `T = ∞` identity that
  `perronWeightedDirichletFormula` asks for.
- **B**: the right-edge `b → +∞` shift for `0 < y < 1` (`perronWeightedKernel`), converting the signed
  `1 − n/X` into `max(0, 1 − n/X)` — the truncation the paper writes.
- **C**: route the §2abt `constC0 = 0` consequence into the explicit hypotheses at
  `Goldbach/PerronTypeIReduction.lean:2932`, `:2971`, `:10422`.

## §2aby — the pole-free right rectangle and the unconditional single-term weighted Perron limit
(`Goldbach/PerronContour.lean:2563–2832`; commit `86692b2`)

Paper reference: Appendix B.2, `Goldbach.txt:3663–3667`.  The paper writes

> `Σ_{n≤X} a_n (1 − n/X) = (1/2πi) ∫ A(s) X^s/(s(s+1)) ds`, *because*
> `(1/2πi) ∫ (X/n)^s /(s(s+1)) ds = max(0, 1 − n/X)`: for `n ≥ X` shifting the contour to the right
> gives `0`, for `n < X` shifting the contour to the left picks up the residue at `s = 0`.

That "because" clause is a statement about one kernel, and it is exactly what §2abu/§2abv had left as
`Vmin_31_perron_axiom`-shaped input.  This stage proves it outright, for every `y > 0` and every
`c > 0`, with no arithmetic input whatsoever.  One correction to the paper's phrasing: the kernel
`y^s/(s(s+1))` has **two** poles, `s = 0` (residue `1`) and `s = −1` (residue `−1/y`); the pickup is
`1 − 1/y`, which is what the paper's `max(0, 1 − n/X)` is for `y = X/n` — the shorthand "the residue
at `s = 0`" hides the second pole but the value agrees.

Delivered:

| name | line | content |
| --- | --- | --- |
| `ne_zero_two_pi_I` | 2585 | `2·π·I ≠ 0` in `ℂ` |
| `one_div_two_pi_I_mul_left` | 2590 | `(1/(2πi)) · (2πi · z) = z` |
| `differentiableAt_perronWeightedKernel` | 2595 | the kernel is holomorphic off `0`, `−1` |
| `norm_perronWeightedKernel_right_le` | 2604 | `‖kernel y (b+it)‖ ≤ y^b/(b(b+1))` on `Re s = b > 0` — the mirror of §2abv's left-edge bound |
| `norm_perronWeightedVert_right_le` | 2625 | `‖perronWeightedVert y b T‖ ≤ 2T·y^b/(b(b+1))` |
| `continuousOn_perronWeightedKernel_rightRect` | 2643 | continuity on the closed right rectangle `{a ≤ Re s ≤ b} × {|Im s| ≤ T}`, `0 < a` |
| `rectBoundary_perronWeightedKernel_eq_zero` | 2659 | **Cauchy–Goursat**: that boundary integral is `0` (both poles strictly left of the rectangle) |
| `perronWeightedVert_poleFree_shift` | 2677 | the line of integration moves to the **right** across no poles |
| `perronWeightedVert_tendsto_zero_of_le_one` | 2689 | `y ≤ 1`: close right with `b := T`; `‖vert‖ ≤ (2 + 2y^c)/T → 0` |
| `perronWeightedVert_tendsto_residue_of_gt_one` | 2747 | `y > 1`: close left with `a := −T`; `‖vert − 2πi(1 − y⁻¹)‖ ≤ (4 + 4y^c)/T` |
| `perronWeightedVert_tendsto_max` | 2807 | **(1/2πi)·perronWeightedVert y c T → max(0, 1 − 1/y)** — B.2's kernel identity |

Mathlib facts used, all present in this snapshot (`leanprover/lean4:v4.33.1`):
`intervalIntegral.norm_integral_le_of_norm_le`, `intervalIntegral.integral_const`,
`Continuous.intervalIntegrable`, `Complex.abs_re_le_norm`, `Complex.norm_I`, `Complex.I_ne_zero`,
`Real.pi_ne_zero`, `DifferentiableAt.div`, `differentiableAt_id`, `differentiableAt_const`,
`ContinuousOn.div`, `Real.rpow_nonneg`, `Real.rpow_le_one`, `Real.rpow_le_one_of_one_le_of_nonpos`,
`Real.rpow_le_rpow_of_exponent_le` / `_of_exponent_ge`, `div_le_div_of_nonneg_left` / `_right`,
`div_le_one`, `one_div_le_one_div`, `mul_le_mul`, `tendsto_zero_iff_norm_tendsto_zero`,
`squeeze_zero'`, `Tendsto.const_div_atTop`, `Tendsto.const_mul`, `Tendsto.add`, `linear_combination`,
`Set.mem_uIcc`, `min_eq_left`, `max_eq_left` / `max_eq_right`, `abs_of_nonneg`, `Set.countable_empty`.

Traps found this round (worth reusing):

1. `Set.mem_uIcc` in this snapshot is still the **old disjunctive** iff
   (`a ≤ x ∧ x ≤ b ∨ b ≤ x ∧ x ≤ a`), so `Set.mem_uIcc.mp h |>.1` fails with "Invalid projection".
   Use `rcases Set.mem_uIcc.mp hz.1 with ⟨h, _⟩ | ⟨h, _⟩` and take the bound in each branch.
2. Annotating `hx.1.1` with an explicit type `x.re ∈ Ioo (min a b) (max a b)` triggers a spurious
   `synthInstance (LocallyFiniteOrder ℝ)` failure.  Take the hypothesis as it is
   (`have hre := hx.1.1`) and then `rw [min_eq_left hab, max_eq_right hab] at hre`.
3. `ring`/`ring_nf` cannot see through `Real.rpow` (`y ^ c`), so `2/T + y^c/T + y^c/T = (2+2y^c)/T`
   must be done as `rw [add_assoc, ← add_div, ← add_div, ← two_mul]`; `linarith` is fine with an rpow
   atom.  A goal like `y ^ (-T) ≤ 1` is `Real.rpow_le_one_of_one_le_of_nonpos`, not `rpow_le_one`.
4. `1 / (2 * π * I : ℂ)` elaborates as `1 / (2 * (π * I))`, so `rw [mul_assoc]` is permutative and
   does not produce the parenthesisation `div_mul_cancel₀` needs.  Proving
   `(1/(2πi))·(2πi·z) = z` as a **term**
   (`((mul_assoc _ _ _).symm.trans (congrArg (fun w => w * z) (div_mul_cancel₀ 1 h))).trans (one_mul z)`)
   works; the tactic version does not.  (`mul_left_inv₀` was the other dead end.)
5. `rwa [l] at h` errors with "No goals to be solved" when the rewrite already closes `h`; use
   `rw [l] at h` + `linarith`.
6. `le_div_iff` / `div_le_iff` do not exist under those names here; `(one_div_le_one_div ha hb).mpr`
   and `div_le_one` do.
7. `norm_cast` stops at `1 - 1/y = 1 - y⁻¹` (`y ≠ 0` is not a `simp` normal form); appending
   `rw [one_div]` finishes it.
8. `unusedVariables` lints forced the vacuous `hy0 : 0 < y` out of
   `continuousOn_perronWeightedKernel_rightRect`, `rectBoundary_perronWeightedKernel_eq_zero` and
   `perronWeightedVert_poleFree_shift` — pole-freeness on a rectangle with `Re s ≥ a > 0` really does
   not need `y > 0`.
9. Name collision caught before merging: `one_div_two_pi_I_mul` already exists in
   `Goldbach.TypeIReduction` (`PerronTypeIReduction.lean:8499`); the merged name is
   `one_div_two_pi_I_mul_left`.

Still missing after this stage:

- summation over `n`: this stage is single-term (`y = X/n`); the `a_n`-weighted limit is §2abz.
- the arithmetic bridge from `VminComp (majorArcs N) N 3 1` to a Dirichlet-polynomial Perron integral,
  and every `L`-function bound (`vinogradov_korobov_L_bound`, `pnt_effective`, `siegel_walfisz`).
- `Vmin_31_perron_axiom` is **still an axiom** (`Chapter19_ZeroResidual.lean:644`), untouched by this
  stage.  §2aby proves the *kernel* fact that the axiom was standing in for; it does not yet connect
  that kernel to `VminComp`, so it does not discharge the axiom and no claim is made that it does.

Axiom discipline: the strict tally
`grep -rnE "^[[:space:]]*(axiom|opaque) [A-Za-z0-9_']+ *:" Goldbach/*.lean | wc -l` is **15** before and
after this stage (9 `axiom` + 6 `opaque`), unchanged; no statement was deleted, weakened, or
re-axiomatised; `git show --stat 86692b2` is one file, `271 insertions(+), 0 deletions`.

Verification for this stage:

- probe `/tmp/Check_aby7.lean`: `lake env lean` EXIT=0, 0 errors, 0 warnings, 0 `sorry` (iterations
  `aby2 → aby7` are recorded above).
- `Goldbach/PerronContour.lean` alone: EXIT=0, 0 errors; the insertion is a pure append — the first
  difference against `/tmp/PC_before_2aby.lean` is the old final `end` (line 2562), file
  2562 → 2833 lines; `grep -cw sorry` on the new region is 0.
- full `lake build`: "Build completed successfully (8801 jobs)", EXIT=0; no new diagnostics in
  `PerronContour.lean` (the file's pre-existing warnings are at lines 101, 102, 183, 316, 795, 796).
- `Check.lean` (untracked, 383 lines then): 11 new bare-name `#print axioms` lines; EXIT=0; 307
  "depends on axioms" lines, **0 `sorryAx`**; every §2aby name reduces to
  `[propext, Classical.choice, Quot.sound]`.  The merged names live in the **root** namespace (the file
  declares no `namespace`), so the probe prefixes `T27.` must be dropped on merge.
- `git status --porcelain` after the commit: only the four long-standing untracked files.

Next:

- **B** (§2abx's letter, now doable): sum §2aby over `n ≤ N` with the §2abx interchange to get the
  Appendix B.2 formula for Dirichlet polynomials — including the honest `max(0, 1 − n/X)`.
- **C**: route the §2abt `constC0 = 0` consequence into the explicit hypotheses at
  `Goldbach/PerronTypeIReduction.lean:2932`, `:2971`, `:10422`.
- **D**: the arithmetic bridge from `VminComp (majorArcs N) N 3 1` to a Perron integral.

## §2abz — the summed weighted kernel: Appendix B.2 is a theorem, and §2abx's signed block is true only for `N ≤ X`
(`Goldbach/PerronContour.lean:2833–2976`; commit `465ff20`)

Paper reference: Appendix B.2, `Goldbach.txt:3663–3667` — the paper applies its kernel identity
"termwise in `n`", i.e. it silently interchanges the finite `a_n`-sum with the contour limit.  §2abx
had delivered that interchange but left the resulting contour statement as a *named* hypothesis
(`perronWeightedDirichletFormula`, the `def … : Prop` at `:2532`, never asserted).  This stage closes
it, in the honest form.

Delivered:

| name | line | content |
| --- | --- | --- |
| `perronWeightedDirichletVert_tendsto_max` | 2863 | `(1/2πi) · perronWeightedDirichletVert X N A c T → Σ_{n≤N} a_n · max(0, 1 − n/X)` — Appendix B.2's **summed** kernel limit, unconditional |
| `perronWeightedSumFormula_paper` | 2901 | the same limit written as the `a_n`-weighted sum of the single-term integrals, i.e. the paper's shape verbatim |
| `perronWeightedDirichletFormula_of_N_le_X` | 2915 | `N ≤ X ⟹ perronWeightedDirichletFormula X N A c`: in the truncation regime the `max` is inert, so §2abx's named hypothesis is a theorem |
| `not_perronWeightedDirichletFormula_one_two` | 2937 | `¬ perronWeightedDirichletFormula 1 2 (fun _ => 1) 1`: for `N > X` that same named hypothesis is **false** |

Proof shape (nothing new beyond §2aby + §2abx): per-`n` limit from
`perronWeightedVert_tendsto_max` with `1/(X/n) = n/X` (`field_simp`) and `Tendsto.const_mul`; the
finite interchange is `tendsto_finsetSum`; identifying the pointwise sum with the definition uses
`perronWeightedDirichletVert_eq_sum` (§2abx) plus `Finset.mul_sum`.  No hypothesis on `A`, no
`L`-function bound, no axiom.

**Correction to §2abx (and to the paper's shorthand).**  §2abx recorded the *signed* block
`Σ_{n≤N} a_n − X⁻¹ Σ_{n≤N} a_n n` as the contour limit and treated the missing proof as an open gap —
i.e. as plausible.  It is not: the limit computes the **truncated** weight `max(0, 1 − n/X)`, because
for `n > X` the contour is closed to the right and picks up nothing, whereas the signed block keeps
extrapolating `1 − n/X` to negative values.  `not_perronWeightedDirichletFormula_one_two` makes this
concrete: `X = 1`, `N = 2`, `A ≡ 1` gives signed block `2 − 1⁻¹·(1+2) = −1` but true limit `0`, and
`tendsto_nhds_unique` turns the alleged gap into `1 = (0 : ℂ)`.  Consequences, checked rather than
assumed: `perronWeightedFormula_of_gap` (`:2544`) is an implication whose hypothesis is False in
general, hence vacuous but harmless; `grep -rn perronWeightedDirichletFormula Goldbach/*.lean` hits
only `PerronContour.lean` (the `def` at `:2532`, the reduction at `:2545`, and these §2abz results) —
**nothing in the repo asserts the signed statement**, so no downstream result had to be retracted.
Which regime (`N ≤ X` or `N > X`) is the one `VminComp` needs is the arithmetic bridge (Next D), not
decided here.

Traps found this round (worth reusing):

1. `Nat.cast_le.mpr (h : (1 : ℕ) ≤ n)` does not syntactically match a goal `1 ≤ (n : ℝ)`, and `omega`
   will not touch `ℝ`.  Do `have h1 : (1 : ℕ) ≤ n := (Finset.mem_Icc.mp hn).1` and then
   `exact_mod_cast (by omega : (0 : ℕ) < n)`.
2. `rw [lemma]` cannot instantiate a lemma's free variable `T` underneath the goal's own binder
   `fun T => …`.  Either `funext T` or `refine h.congr (fun T => ?_)` first, then `rw`.
3. `push_cast` leaves `((1 − (n : ℝ)/X : ℝ) : ℂ) = 1 − (n : ℂ)/X` open — both sides *print* identically
   but are built through different `Nat.cast` instance paths.  `norm_cast` (as a `have`) closes it;
   `rw [map_sub, map_div, map_one]` fails with "did not find `?f (?a - ?b)`".
4. `decide` is unavailable for `ℂ`-valued goals (`ℂ` has no computable `DecidableEq`, inherited from the
   quotient `ℝ`), and `norm_num` will not evaluate `∑ x ∈ Finset.Icc 1 2, (x : ℂ)`.  Reduce the finite
   set first: `ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]` + `omega`
   to prove `Icc 1 2 = ({1, 2} : Finset ℕ)`, then `Finset.sum_pair (show (1 : ℕ) ≠ 2 by norm_num)` and
   `norm_num`.  (`Finset.sum_Icc_succ_top` is the alternative.)
5. `simp only [mul_comm, mul_left_comm, mul_assoc]` trips the unused-arguments lint on
   `mul_left_comm`; `[mul_comm, mul_assoc]` already closes the goal.

Mathlib facts used, all present in this snapshot (`leanprover/lean4:v4.33.1`): `tendsto_finsetSum`,
`Finset.mul_sum`, `Finset.sum_congr`, `Finset.sum_eq_zero`, `smul_eq_mul`, `div_pos`, `div_le_one`,
`max_eq_right`, `Nat.cast_le`, `tendsto_nhds_unique`, `Tendsto.congr`, `Tendsto.const_mul`,
`zero_lt_one`, `field_simp`, `norm_cast`, `omega`, `norm_num`.

Still missing after this stage:

- the bridge from `VminComp (majorArcs N) N 3 1` to a Dirichlet-polynomial Perron integral.  A targeted
  read of the other files says the Perron-**representation** half is already a theorem:
  `PerronTypeIReduction.lean:1890 convD31_sub_major_eq_centeredAlt_o` proves
  `‖convD31 N − majorInt N − centeredPerronAlt N‖ = o(N/L)`.  What is left of
  `Vmin_31_perron_axiom` therefore sits on the residue/coefficient side: the `Prop`s
  `PerronTypeIReduction.lean:1915 centeredPerronPhi_R1_o` and `:1927 smoothLayer_o`, and `:9069` where
  `smoothDiffCoeff` carries no estimate at all.  **Recorded honestly: no further contour work can
  discharge `Vmin_31_perron_axiom`; §2aby + §2abz are the whole complex-analysis content of
  Appendix B.2.**
- `Prop 18.4b` still needs the truncated `t0 < 1` rewriting of
  `PerronProductDecomposition.lean`'s `prop184b_smoothLayer_paper` / `segmentMellin`; that is a change
  to a user-owned statement and awaits sign-off.
- axioms untouched: `Vmin_31_perron_axiom` (`Chapter19_ZeroResidual.lean:644`), `Cmin_o_of_N` (`:649`),
  `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL`, `pnt_effective`, `siegel_walfisz`,
  `vinogradov_korobov_L_bound`.

Axiom discipline: the strict tally
`grep -rnE "^[[:space:]]*(axiom|opaque) [A-Za-z0-9_']+ *:" Goldbach/*.lean | wc -l` is **15** (9
`axiom` + 6 `opaque`) before and after this stage; no statement was deleted, weakened, or
re-axiomatised; `git show --stat 465ff20` is one file, `143 insertions(+), 0 deletions`.

Verification for this stage:

- probe `/tmp/Check_abz4.lean`: `lake env lean` → `/tmp/abz4_out.txt` holds only `REAL_EXIT=0`
  (iterations `abz2 → abz4` are the fixes listed above).
- merged `Goldbach/PerronContour.lean` alone: EXIT=0, 0 errors, 0 warnings added; the insertion is a
  pure append — the first difference against `/tmp/PC_before_2abz.lean` is the old final `end`
  (line 2832), file 2833 → 2976 lines; `grep -cw sorry` on the new region is 0.  The probe's
  `namespace T28` wrapper was dropped (the merged file is in the root namespace).
- full `lake build`: `/tmp/build_2abz.txt` → "Build completed successfully (8801 jobs)", `REAL_EXIT=0`.
- `Check.lean` (untracked, 389 lines): 4 new bare-name `#print axioms` lines (386–389); run
  `/tmp/ax_abz.txt` EXIT=0 with 311 "depends on axioms" lines and **0 `sorryAx`**; all four §2abz names
  reduce to `[propext, Classical.choice, Quot.sound]` (output lines 671–674).
- `git status --porcelain` after the commit: only the four long-standing untracked files
  (`Chapter12n_VminMajor.lean.bak`, `Check.lean`, `Goldbach/_frag2.lean`,
  `Goldbach/_frag_remainder.lean`).

Next:

- **A (§2ca)**: Appendix B.1 verbatim for Dirichlet polynomials — the *unweighted* kernel with endpoint
  semantics `1`, `1/2`, `0` (`Goldbach.txt:3655–3672`).  Probe staged in `/tmp/Check_ca5.lean`
  (`perronDirichletPoly`, `perronDirichletVert`, `perronDirichletVert_eq_sum`, `perron_pos_div`,
  `perronDirichletVert_tendsto_endpoint`, `perron_filter_lt`, `perron_filter_eq`,
  `perronDirichletVert_tendsto_paper`, `perronDirichletVert_tendsto_sum_lt`).
- **C**: route the §2abt `constC0 = 0` consequence into the explicit hypotheses at
  `Goldbach/PerronTypeIReduction.lean:2932`, `:2971`, `:10422`.
- **D**: the arithmetic bridge from `VminComp (majorArcs N) N 3 1` to a Perron integral (no longer
  a contour problem — see "Still missing").

## §2ca — Appendix B.1 verbatim for Dirichlet polynomials: the endpoint half-value is a theorem
(`Goldbach/PerronContour.lean:2976–3107`; commit `a822c7e`)

Paper reference: Appendix B.1, `Goldbach.txt:3657–3661`.  The paper writes

> for `A(s) = Σ_{n≥1} a_n n^{-s}` absolutely convergent on `Re s > 1` and `A(x) = Σ_{n ≤ x} a_n`:
> `A(x) = (1/2πi) ∫_{(c)} A(s) x^s/s ds` for `x ∉ ℤ`, `c > 1`, "because" the single kernel
> `(1/2πi) ∫ (x/n)^s ds/s` equals `0` for `n > x` and `1` for `n < x`; the termwise interchange is
> legitimate by absolute convergence; the endpoint `n = x` is handled by the half-value convention.

This stage proves that paragraph — including the half-value clause the paper defers to B.3 — for the
finite Dirichlet polynomials the paper actually applies (`a_n = 0` for `n > 2N`).  Being finite, the
interchange is an identity rather than a theorem about limits, and the absolute-convergence and
`c > 1` hypotheses disappear: **`c > 0` is all that is needed**, and no hypothesis on `A` appears at
all.

Delivered:

| name | line | content |
| --- | --- | --- |
| `perronDirichletPoly` | 2998 | `A(s) = Σ_{n≤N} a_n (X/n)^s` — B.1's Dirichlet polynomial, here as a function of `s` |
| `perronDirichletVert` | 3002 | `I • ∫_{-T}^{T} A(c+it)/(c+it) dt` — the truncated `c`-vertical Perron integral of B.1 |
| `perronDirichletVert_eq_sum` | 3005 | `perronDirichletVert X N A c T = Σ_{n≤N} a_n · perronVert (X/n) c T` — the "termwise interchange", proved as an algebraic identity (`perronVert_sum`) |
| `perron_pos_div` | 3010 | `0 < X/n` for `1 ≤ n ≤ N` (the positivity B.1's kernel facts need) |
| `perronDirichletVert_tendsto_endpoint` | 3019 | `(1/2πi) · perronDirichletVert X N A c T → Σ_{n≤N} a_n · w(X/n)`, `w = perronEndpointWeight ∈ {1, ½, 0}` |
| `perron_filter_lt` | 3037 | `{n ≤ N : 1 < X/n} = {n ≤ N : n < X}` |
| `perron_filter_eq` | 3056 | `{n ≤ N : X/n = 1} = {n ≤ N : n = X}` |
| `perronDirichletVert_tendsto_paper` | 3079 | limit `= Σ_{n≤N, n < X} a_n + ½ · Σ_{n≤N, n = X} a_n` — the paper's split form, half value included |
| `perronDirichletVert_tendsto_sum_lt` | 3097 | if no `n ≤ N` equals `X`, the limit is exactly `Σ_{n < X} a_n` — B.1's advertised conclusion |

Contrast with §2abz, worth keeping in mind: the **weighted** kernel `1/(s(s+1))` has limit
`max(0, 1 − n/X)`, which is *continuous* in `X/n` and therefore has **no** half-value at the endpoint
(it is `0` there), while the **unweighted** kernel `1/s` of B.1 has the jump `1 → ½ → 0`.  That is
precisely why the paper uses B.2 "in convergence arguments (Appendix D.1)" and B.1 only away from
integers.

Traps found this round (worth reusing):

1. **`𝓝` is not in scope** in a probe that only does `open Filter` (the notation comes from
   `Topology/Basic`'s `TopologyFilter`); `PerronContour.lean` itself opens enough to use it.  Probes
   must write `nhds`.
2. In a binder `fun n => … (n : ℝ) …` with `n` un-annotated, `(n : ℝ)` is a **type ascription**, not a
   coercion: it fixes `n : ℝ`, and then `Finset.filter` demands `Finset ℝ` and the whole statement
   breaks with "argument `Icc 1 N` has type `Finset ℕ` but is expected to have type `Finset ℝ`".
   Annotate the binder: `fun (n : ℕ) => (n : ℝ) < X`.
3. `refine ⟨hmem, ?_⟩` cannot prove a goal `n ∈ s.filter p`: after unfolding membership the expected
   type is `List.Mem`, which has two constructors ("Invalid `⟨...⟩` notation").  Use
   `exact Finset.mem_filter.mpr ⟨hmem, hp⟩`.
4. `rw [← h2]` where `h2 : (n : ℝ) = X` rewrites `X` **into** `↑n`, so the goal becomes `↑n/↑n = 1`
   and `div_self (ne_of_gt hX)` fails with "expected `0 < ↑n`".  Use the forward direction `rw [h2]`.
5. `Finset.filter_eq_empty` and `Finset.eq_empty_of_forall_not_mem` are **not present** under those
   names in this snapshot.  Sidestep the set-level lemma: prove `Σ n ∈ s.filter p, A n = 0` by
   `Finset.sum_eq_zero` with `exact absurd (Finset.mem_filter.mp hn).2 (hXn n (Finset.mem_filter.mp hn).1)`
   (`absurd : a → ¬a → b` supplies the arbitrary right-hand side, avoiding the missing `False.elim`
   chain).
6. Process trap, worth keeping: the first merge inserted the block **after** the file's final bare
   `end`, which closes `noncomputable section` — that would have left §2ca outside the section (its
   `∫`-based `def`s would then fail) plus an unmatched `end`.  Caught by asserting
   `pc == prefix + 'end\n'` before writing; the file was restored from `/tmp/PC_before_2ca.lean` and
   the insertion re-done before that `end`.  Always assert the tail shape, not just the prefix.
7. `rw [hw, h1, h2] at h` cascades off the failure of `hw`; a single unknown-arity mistake in a `have`
   shows up as "unsolved goals" at the theorem's last tactic, which is easy to misread as a
   statement-mismatch.  Read the errors bottom-up.

Mathlib facts used, all present in this snapshot (`leanprover/lean4:v4.33.1`): `perronVert_sum`,
`perronVert_sum_tendsto_endpoint`, `perron_endpointWeight_sum`, `perronEndpointWeight`,
`one_div_two_pi_I_mul_left`, `Tendsto.const_mul`, `Finset.ext`, `Finset.mem_filter`,
`Finset.mem_Icc`, `Finset.sum_eq_zero`, `one_lt_div`, `div_self`, `div_pos`, `ne_of_gt`,
`exact_mod_cast`, `field_simp`, `omega`.

Still missing after this stage:

- B.1's **infinite-series** version (absolute convergence on `Re s > 1` letting `N → ∞`) is not
  proved — only the finite polynomial, which is what `Theorem 18.5`'s application needs (`a_n = 0`
  beyond `2N`).
- B.3's explicit error term `O(M^c Σ_n |a_n| n^{-c} min(1, 1/(T|log(n/M)|)))`: the kernel-level
  truncation bound exists (`perronVert_truncation_unified`, `perronEndpointError_tendsto_zero`), but
  the paper's `min(1, 1/(T|log(n/M)|})` shape for the **summed** error is not assembled.
- the arithmetic bridge from `VminComp (majorArcs N) N 3 1` to these integrals (see §2abz "Still
  missing": the residue/coefficient side, `PerronTypeIReduction.lean:1915`, `:1927`, `:9069`).
- `Vmin_31_perron_axiom` is **still an axiom** (`Chapter19_ZeroResidual.lean:644`), untouched.

Axiom discipline: the strict tally
`grep -rnE "^[[:space:]]*(axiom|opaque) [A-Za-z0-9_']+ *:" Goldbach/*.lean | wc -l` is **15** (9
`axiom` + 6 `opaque`) before and after this stage; nothing was deleted, weakened, or
re-axiomatised.

Verification for this stage:

- probe `/tmp/Check_ca5.lean`: `lake env lean` → `/tmp/ca5_out.txt` holds only `REAL_EXIT=0`
  (iterations `ca1 → ca5` are the fixes listed above; `ca1` also produced traps 1, 2).
- merged `Goldbach/PerronContour.lean` alone: `/tmp/pc_2ca_lean.txt` EXIT=0, **0 errors**; only the
  file's pre-existing warnings (lines 101, 102, 183, 316, 795, 796, 1317) — nothing from `2976–3107`.
  The insertion is a pure append before the section-closing `end`: file 2976 → 3107 lines,
  `diff /tmp/PC_before_2ca.lean <(head -2975 …)` empty, exactly one bare `end` remains,
  `grep -cw sorry` on the new region is 0.  The probe's `namespace T29` wrapper was dropped.
- full `lake build`: `/tmp/build_2ca.txt` → "Build completed successfully (8801 jobs)", `REAL_EXIT=0`; `grep -c error` finds only the two pre-existing substring hits (`sharp_error_o`, `sharp_error_tendsto` namespace warnings).
- `Check.lean` (untracked, 398 lines): 9 new bare-name `#print axioms` lines (390–398); run `/tmp/ax_2ca.txt` EXIT=0 with 320 "depends on axioms" lines and **0 `sorryAx`**; all nine §2ca names reduce to `[propext, Classical.choice, Quot.sound]` (as do the pre-existing `perronDirichlet_zero`, `perronDirichlet_negOne`, `differentiable_perronDirichlet`, `continuous_perronDirichlet`, `differentiable_perronDirichletNumerator`).
- `git status --porcelain` after the commit: only the four long-standing untracked files.

Next:

- **B**: B.3's summed error term in `min(1, 1/(T|log(n/M)|))` shape (the last piece of Appendix B
  that is still input rather than theorem).
- **C**: route the §2abt `constC0 = 0` consequence into the explicit hypotheses at
  `Goldbach/PerronTypeIReduction.lean:2932`, `:2971`, `:10422`.
- **D**: the arithmetic bridge (no longer a contour problem).

## §2cb — Appendix B.3's explicit truncated error, for Dirichlet polynomials (and a correction to how its `min` must be read)
(`Goldbach/PerronContour.lean:3107–3326`; commit `1da8839`)

Paper reference: Appendix B.3, `Goldbach.txt:3669–3673`, quoted verbatim:

> `Σ_{n≤M} a_n = (1/2πi) ∫_{c-iT}^{c+iT} A(s) M^s/s ds + ½ a_M + O(M^c Σ_n |a_n| n^{-c} min(1, 1/(T|log(n/M)|)))`,
> "at `n = M` the `min` saturates at `1`, namely the endpoint term `½a_M`; for `n ≠ M` it is split
> according to `|n − M| ≤ M/2` and the remaining range".

Delivered:

| name | line | content |
| --- | --- | --- |
| `norm_two_pi_mul_I` | 3140 | `‖2πi‖ = 2π` (restated: `PerronContour.lean` imports only Mathlib, and `PerronTypeIReduction.lean:6778` already has this as `norm_two_pi_I`) |
| `norm_one_div_two_pi_I_le` | 3149 | `‖1/(2πi)‖ ≤ 1/(2π)` — the normalisation factor of every B.1–B.3 statement |
| `perronEndpointError_ne_one` | 3152 | `y ≠ 1`, `y > 0` ⟹ `perronEndpointError c T y = 2(y^c/(|log y|·T))` (rewrites `exp (c log y)` as `rpow`) |
| `perronEndpointError_one_le_pi` | 3159 | the endpoint error `2·arctan(c/T) ≤ π`, for **all** `c, T` (no sign hypothesis needed) |
| `perronEndpointErrorMin` | 3169 | B.3's shape: `π` at `y = 1`, else `2·y^c·min(1, 1/(T|log y|))` |
| `perronEndpointError_le_min` | 3172 | `perronEndpointError ≤ perronEndpointErrorMin` under `y = 1 ∨ 1 ≤ T|log y|` |
| `perron_rpow_div` | 3194 | `(M/n)^c = M^c · n^{-c}` (`Real.div_rpow` + `Real.rpow_neg`) — the paper's weight |
| `perronEndpointErrorMin_eq_rpow` | 3198 | `perronEndpointErrorMin c T (M/n) = 2 M^c n^{-c} min(1, 1/(T|log(M/n)|))` for `n ≠ M` |
| `perronDirichletVert_B3_error` | 3211 | **B.3, unconditional**: `‖perronDirichletVert M N A c T − 2πi(Σ_{n<M} a_n + ½Σ_{n=M} a_n)‖ ≤ Σ_{n≤N} ‖a_n‖ · perronEndpointError c T (M/n)` |
| `perronDirichletVert_B3_error_far` | 3234 | the same with the `min`-shape error, hypothesis `∀ n, n = M ∨ 1 ≤ T|log(M/n)|` |
| `perronDirichletVert_B3_error_rpow` | 3258 | the same with the paper's `M^c n^{-c}` weight, when no index equals `M` |
| `perronEndpointError_nonneg` | 3288 | each error term is `≥ 0` (needed to move the `1/2π` factor across the sum) |
| `perronDirichletVert_B3_normalized` | 3300 | **B.3 exactly as written**: `(1/2πi)` times the integral, defect `≤ (1/2π) Σ ‖a_n‖ · perronEndpointError c T (M/n)` |

Two substantive findings, not just packaging:

1. **B.3's `min(1, 1/(T|log(n/M)|))` is ill-typed as real arithmetic at `n = M`.**  In `ℝ`,
   `1 / (T * |Real.log 1|) = 1 / 0 = 0`, so the literal expression gives `min(1, 0) = 0` — the opposite
   of the saturation the text describes ("the `min` saturates at 1").  The paper reasons in the
   convention `1/0 = +∞`.  `perronEndpointErrorMin` therefore carves the endpoint out with an `if` and
   assigns it the constant `π` (justified by `perronEndpointError_one_le_pi`, which is exactly the
   `½a_M` term of §2ca/§2abv).  This is a reading correction to Appendix B.3, recorded here rather than
   silently patched.
2. **The `min`-shape is *not* a consequence of the `1/(T|log|)` bound in the near-endpoint regime.**
   For `0 < T|log y| < 1` one has `min(1, 1/(T|log y|)) = 1 < 1/(T|log y|)`, so B.3's term is *smaller*
   than what `perronVert_truncation_endpoint` gives; the missing ingredient is a single-term estimate
   that compares `∫_{-T}^{T} y^{it}/(c+it) dt` with the `y = 1` value rather than with the residue
   (`‖perronVert y c T − 2πi·w(y)‖ ≲ y^c` uniformly for `|log y| ≤ 1/T`, which is true — the defect
   stays near the endpoint value `π i` — but needs its own proof).  §2cb does **not** paper over this:
   `perronDirichletVert_B3_error_far`/`_rpow` carry `hfar : ∀ n, (n : ℝ) = M ∨ 1 ≤ T * |Real.log (M/n)|`
   explicitly, and `perronDirichletVert_B3_error`/`_normalized` are unconditional in the exact
   `perronEndpointError` shape.

Traps found this round (worth reusing):

1. This snapshot has **no** `Complex.abs`, hence no `Complex.abs_mul` / `Complex.abs_ofReal` /
   `Complex.abs_I` / `Complex.norm_eq_abs`; `‖(r : ℂ)‖` is handled by `Complex.norm_real` followed by
   `Real.norm_eq_abs` (`perronVert_one_error` at `:1211` uses exactly that pair).
2. `‖(2 : ℂ)‖` and `‖(π : ℂ)‖` are *not* matched by `Complex.norm_real` after `rw [norm_mul]`, because
   the term is `↑2 * ↑π`, i.e. two separate coercions.  The `show (2 * π * I : ℂ) = ((2 : ℝ) : ℂ) *
   ((π : ℝ) : ℂ) * I from rfl` trick makes all three coercions explicit so `norm_mul`/`norm_real` fire;
   afterwards `mul_one` is superfluous and errors with "did not find `?a * 1`" — end with `ring`.
3. `div_le_one` here takes the denominator-positivity proof as an argument and returns an `iff` whose
   numerator is still a metavariable; `(div_le_one h).mpr x` fails with "Function expected".  Bind the
   expected type first: `have hle : 1 / (T * |Real.log y|) ≤ 1 := by
     refine (div_le_one _).mpr hfar`.
4. `field_simp` already closes `y^c / (|log y| * T) = y^c * (1 / (T * |log y|))`; appending `ring`
   errors with "No goals to be solved".
5. `rw [hEq]` alone left the `min` unreduced — the fix is to rewrite *both* normalisations in one go:
   `rw [hEq, hmin]`.
6. `omega` inside `exact_mod_cast (by omega : (0 : ℕ) < n)` needs the `Finset.mem_Icc` bound in scope:
   add `have h1 : (1 : ℕ) ≤ n := (Finset.mem_Icc.mp hn).1` first (same trap as §2abz).
7. `abs_nonneg` must be applied to its argument (`abs_nonneg _`), not passed bare, when it is used to
   instantiate `div_nonneg` for `|Real.log y|`.
8. `perronEndpointError_le_min` expects `y = 1 ∨ 1 ≤ T|log y|` with `y = M/n`, while the natural
   arithmetic hypothesis is `(n : ℝ) = M`; convert with `div_eq_one_iff_eq` (present in this snapshot)
   rather than restating the lemma.

Mathlib facts used, all present in this snapshot (`leanprover/lean4:v4.33.1`): `norm_div`, `norm_one`,
`norm_mul`, `norm_mul_le`, `Complex.norm_real`, `Complex.norm_I`, `Real.norm_eq_abs`,
`abs_of_nonneg`, `Real.arctan_lt_pi_div_two`, `Real.arctan_nonneg`, `Real.exp_pos`, `Real.rpow_def_of_pos`,
`Real.div_rpow`, `Real.rpow_neg`, `Real.log_ne_zero_of_pos_of_ne_one`, `div_eq_one_iff_eq`, `div_le_one`,
`min_eq_right`, `abs_ne_zero`, `abs_pos`, `div_nonneg`, `mul_le_mul_of_nonneg_left` / `_right`,
`Finset.sum_nonneg`, `Finset.sum_le_sum`, `Finset.sum_eq_zero`, `Finset.mem_filter`, `field_simp`,
`positivity`, `omega`, `exact_mod_cast`, `set`.

Still missing after this stage:

- the near-endpoint single-term estimate described in finding 2 (candidate §2cc) — the only remaining
  piece of Appendix B that is an input rather than a theorem;
- B.1 for genuinely infinite series (absolute convergence on `Re s > 1`, `N → ∞`);
- the arithmetic bridge to `VminComp (majorArcs N) N 3 1` (§2abz "Still missing":
  `PerronTypeIReduction.lean:1915 centeredPerronPhi_R1_o`, `:1927 smoothLayer_o`, `:9069` where
  `smoothDiffCoeff` has no estimate);
- `Vmin_31_perron_axiom` is **still an axiom** (`Chapter19_ZeroResidual.lean:644`), untouched.

Axiom discipline: the strict tally
`grep -rnE "^[[:space:]]*(axiom|opaque) [A-Za-z0-9_']+ *:" Goldbach/*.lean | wc -l` is **15** (9
`axiom` + 6 `opaque`) before and after this stage; no statement deleted, weakened, or re-axiomatised;
`git show --stat 1da8839` is one file, `220 insertions(+), 1 deletion(-)` — the single deletion is the §2ca header citation fix `3653–3657 → 3657–3661`, not a proof change..

Verification for this stage:

- probe `/tmp/Check_cb1.lean`: `lake env lean` → `/tmp/cb7_out.txt` holds only `REAL_EXIT=0`
  (iterations `cb1 → cb6` produced traps 1–8; `/tmp/probe_norm2pi.lean` was the side-probe that
  established which `‖·‖`/`Complex.abs` names exist in this snapshot).
- merge: pure append before the section-closing `end`, file 3107 → 3326 lines; `diff` against
  `/tmp/PC_before_2cb.lean` shows only the intentional B.1 citation fix at line 2978
  (`3653–3657 → 3657–3661`, B.1 actually starts at `Goldbach.txt:3657`); exactly one bare `end`;
  `grep -cw sorry` on the new region is 0; the probe's `namespace T30` wrapper was dropped.
- merged `Goldbach/PerronContour.lean` alone: `/tmp/pc_2cb_lean.txt` EXIT=0, 0 errors, no new warnings.
- full `lake build`: `/tmp/build_2cb.txt` → "Build completed successfully (8801 jobs)", `REAL_EXIT=0`; `grep -cE "^error|: error"` on the log is 0.
- `Check.lean` (untracked, 411 lines): 13 new bare-name `#print axioms` lines (399–411); run `/tmp/ax_2cb.txt` EXIT=0, 334 "depends on axioms" lines, **0 `sorryAx`**; all thirteen §2cb names reduce to `[propext, Classical.choice, Quot.sound]`.  The same output also lists `Goldbach.TypeIReduction.norm_two_pi_mul_I` and `Goldbach.TypeIReduction.norm_one_div_two_pi_I_le_one` — those names already exist in that namespace, which is why the initial name `norm_two_pi_I` (taken) was renamed to `norm_two_pi_mul_I` before merging.
- `git status --porcelain` after the commit: only the four long-standing untracked files.

Next:

- **§2cc**: the near-endpoint bound `‖perronVert y c T − 2πi·w(y)‖ ≤ C·y^c` for `|log y| ≤ 1/T`, which
  would turn `perronDirichletVert_B3_error_far` into an unconditional B.3 in the paper's `min`-shape.
- **C**: route §2abt's `constC0 = 0` into `PerronTypeIReduction.lean:2932`, `:2971`, `:10422`.
- **D**: the arithmetic bridge (not a contour problem).

## §2cc — the near-endpoint regime: Appendix B.3's `min(1, 1/(T|log y|))` is now unconditional (`Goldbach/PerronContour.lean:3326–3737`; commit `1a5a4bb`)

Paper reference: Appendix B.3, `Goldbach.txt:3669–3673`.  §2cb (`AUDIT_ASSUMPTIONS.md` §2cb, finding 2)
left one input rather than a theorem: the `min`-shape needed `y = 1 ∨ 1 ≤ T|log y|`, because in
`0 < T|log y| < 1` the paper's `min` saturates at `1` — i.e. it claims a defect that does **not** blow
up like `1/|log y|` — while §2cb's only pointwise bound, `perronVert_truncation_endpoint`, is exactly
`2y^c/(T|log y|)` and does blow up there.  That regime is what this section proves, so B.3 is now a
theorem in the paper's own shape.

Delivered:

| name | line | content |
| --- | --- | --- |
| `norm_exp_sub_one_le_two_mul` | 3348 | `‖exp z − 1‖ ≤ 2‖z‖·exp‖z‖` for **all** `z : ℂ` (Mathlib's `Complex.norm_exp_sub_one_le` only covers `‖z‖ ≤ 1`) |
| `norm_c_add_tI_le` | 3368 | `‖c + it‖ ≤ |c| + |t|` |
| `norm_add_three` | 3375 | `‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖` (generic seminormed group) |
| `norm_pi_I_eq_pi` | 3380 | `‖(π : ℂ)·I‖ = π` |
| `perronKernel_one` | 3384 | `perronKernel 1 s = 1/s` (`@[simp]`) |
| `perronKernel_diff_norm_le` | 3391 | **pole cancellation**: `‖perronKernel y (c+it) − perronKernel 1 (c+it)‖ ≤ 2|log y|·exp(|log y|(|c|+|t|))` — no `1/‖s‖` at all |
| `continuous_perronKernel_vert` | 3423 | `t ↦ perronKernel y (c+it)` is continuous for `c > 0` (so the interval integral exists without an `a.e.` side-condition) |
| `perronVert_sub_one_norm_le` | 3438 | `‖perronVert y c T − perronVert 1 c T‖ ≤ 4T|log y|·exp(|log y|(c+T))` — the factor `T|log y|` is the whole point |
| `perronVert_sub_one_norm_le_near` | 3468 | same, `T ≥ 1 ∧ T|log y| ≤ 1` ⟹ `≤ 4·exp(c+1)`: **no `T`, no `|log y|` on the right** |
| `perronNearConst` | 3494 | `(4·exp(c+1) + 2π)·exp c` |
| `perronVert_truncation_near` | 3500 | `‖perronVert y c T − 2πi·w(y)‖ ≤ perronNearConst c · y^c` for `y > 0`, `y ≠ 1`, `c > 0`, `T ≥ 1`, `T|log y| ≤ 1` |
| `perronMinConst` | 3583 | `max 1 (perronNearConst c / 2)` — dominates both regimes |
| `perronEndpointErrorMinC` | 3588 | B.3's shape with a proved constant: `π` at `y = 1`, else `perronMinConst c · 2(y^c·min(1, 1/(T|log y|)))` |
| `perronEndpointErrorMinC_nonneg` | 3591 | `≥ 0` (needed to push the `1/2π` across the sum) |
| `perronVert_truncation_minC` | 3607 | single-term B.3, **unconditional** given `y > 0`, `c > 0`, `T ≥ 1` |
| `perronVert_sum_truncation_endpoint_le` | 3649 | summation engine for an *arbitrary* term-wise bound `E` |
| `perronDirichletVert_B3_min` | 3685 | **B.3, `min`-shape, no `hfar`**: defect `≤ Σ_{n≤N} ‖A n‖ · perronEndpointErrorMinC c T (M/n)` |
| `perronDirichletVert_B3_min_normalized` | 3706 | same with `1/(2πi)` in front and `1/(2π)` in front of the error — the paper's literal form |

What the proof actually uses, and why it closes the gap:

1. **Compare with the endpoint kernel, not with the residue.**  `perronKernel y s − perronKernel 1 s =
   (y^s − 1)/s`, and `‖exp w − 1‖ ≤ 2‖w‖exp‖w‖` kills the `1/s` against `‖s log y‖`, leaving a bound
   that is *proportional* to `|log y|`.  Integrating over a window of length `2T` therefore produces
   `T|log y|`, which is exactly the quantity B.3's `min` saturates on.  (§2cb's `perronEndpointError`
   came from comparing with the residue `2πi·w(y)`, which is where the `1/|log y|` entered.)
2. **`T ≥ 1` is load-bearing, and it is not an extra hypothesis relative to the paper.**  It is used
   twice: `T|log y| ≤ 1` ⟹ `|log y| ≤ 1` (only for `T ≥ 1`), and `|log y| ≤ 1` ⟹ `−c ≤ c·log y` ⟹
   `exp(−c) ≤ y^c` ⟹ `1 ≤ exp(c)·y^c`, which is what converts the `T`-uniform bound `4exp(c+1) + 2π`
   into the paper's `y^c`-weighted shape.  The paper fixes `T = N^{1+ε}` (`Goldbach.txt:3671`), so
   `T ≥ 1` holds in every application; a literal "any `T > 0`" reading is *not* claimed here.
3. **`y ≠ 1` is needed for `perronVert_truncation_near`** (the gap `‖πi − 2πi·w(y)‖ = π` is only for
   `w ∈ {0,1}`), and `perronVert_truncation_minC` handles `y = 1` in its own branch via
   `perronEndpointError_one_le_pi`.  The case split inside that proof is `le_total (T·|log y|) 1`, which
   is exhaustive, so no regime is quietly dropped.
4. **Trade-off, stated plainly.**  `perronMinConst c ≥ 1`, so in the *far* regime
   `perronEndpointErrorMinC` is §2cb's exact `2y^c/(T|log y|)` multiplied by `perronMinConst c`.  What
   was bought is unconditionality (B.3 in the paper's own shape, `hfar` gone from
   `perronDirichletVert_B3_min`), not a better constant; `perronDirichletVert_B3_error`/`_normalized`
   from §2cb remain the sharp statements and are kept.
5. **Consistency check on the endpoint.**  After normalising by `1/(2πi)`, the `y = 1` entry contributes
   `π/(2π) = 1/2` — the same number as the paper's separate `½a_M`.  Our `perronDirichletVert_B3_min`
   keeps `½Σ_{n=M} A n` exactly *and* allows `½‖a_M‖` of defect for that index, which matches B.3's own
   words "at `n = M` the `min` saturates at `1`, namely the endpoint term `½a_M`".
6. **Size of the constant, for the later explicit-number stage.**  At the paper's `c = 2 + ε'`
   (`ε' = ε/2`), `perronMinConst c = max 1 ((4e^{c+1} + 2π)e^c/2) ≈ 320` for `c = 2`; the dependence is
   `~e^{2c}`, i.e. polynomial in `N` only through `c`'s `ε`-slack.  The paper's `O`/`≲` hides precisely
   this `c`-dependence — which is why the Lean statement carries an explicit constant and is a theorem
   rather than an asymptotic claim.

Traps found this round (worth reusing):

1. `add_le_add_right`/`add_le_add_left` in this snapshot (`leanprover/lean4:v4.33.1`) unify the
   metavariable on the *left* argument, so `add_le_add_right h (c : ℝ)` for a goal `a + c ≤ b + c`
   errors with "Type mismatch … has type `?m + a ≤ ?m + b`".  Use `add_le_add h1 h2` everywhere.
2. There is **no** `div_le_div_right`.  The route that works: `div_eq_mul_inv` +
   `mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hpos.le)`, then produce the `‖s‖⁻¹` form with
   `rw [← div_eq_mul_inv, norm_div]`, then `field_simp [ne_of_gt hpos]`.
3. `intervalIntegral.norm_integral_le_of_norm_le` puts its a.e. hypothesis on `Ι a b` = `Set.uIoc`, not
   `Set.Icc`; `rw [Set.uIcc_of_le]` silently fails there.  `norm_integral_le_of_norm_le_const` is the
   cheaper lemma (hypothesis `∀ x ∈ Ι a b, ‖f x‖ ≤ C`), and the membership is obtained by
   `have ht' : t ∈ Set.uIoc (-T) T := ht` followed by `rw [Set.uIoc_of_le hle] at ht'`.  Note `Set` is
   not opened in `PerronContour.lean`, so the fully-qualified names are required.
4. That lemma's implicit `b` and `C` are not synthesised under `refine (… ?_).trans ?_` ("don't know how
   to synthesize implicit argument `b`").  Pass them: `norm_integral_le_of_norm_le_const (a := -T)
   (b := T) (C := …)`.
5. A `def` name is an opaque atom for `linarith`, and `le_max_right 1 (perronNearConst c / 2)` does not
   have the type a `0 ≤ perronMinConst c` position wants.  `rw [perronMinConst]` first, and build the
   needed inequality as its own fact: `have hone : (1 : ℝ) ≤ perronMinConst c := by rw [perronMinConst];
   exact le_max_left 1 _`.
6. `mul_assoc` direction: to turn `(A * exp c) * y^c` into `A * (exp c * y^c)` use `rw [mul_assoc]`;
   `rw [← mul_assoc]` errors "did not find `?a * (?b * ?c)`".
7. A parenthesised term-mode `by rw [mul_comm]; exact …` inside a `calc`/`refine` is a *parse* error
   ("unexpected identifier; expected ')', ',' or ':'").  Lift it to a named `have hm : … := by …`.
8. `Continuous.div`'s third argument is `∀ x, g x ≠ 0`, not `Ne.symm` of it.  For `c + t·I ≠ 0` with
   `c > 0`: `congrArg Complex.re h` then `simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
   Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero,
   Complex.zero_re]`, which leaves `c = 0` for `linarith`.
9. `push_cast` before `ring` on `(π : ℂ) * I - 2 * π * I = -((π : ℂ) * I)` is redundant and draws the
   `linter.unusedTactic` warning; plain `by ring` discharges it.
10. A term-mode `calc` whose first LHS still mentions `perronEndpointWeight y` while the goal was stated
    with the reduced value needs `rw [hwr]` *before* the `calc`, else "invalid 'calc' step, left-hand
    side is …".
11. The last `ring` of a chain involving `rexp` atoms can fail because of how the arguments are
    associated; `nlinarith [Real.exp_nonneg …]` closes the same goal.

Mathlib facts used, all present in this snapshot: `Complex.norm_exp_sub_one_le`,
`Complex.norm_exp_le_exp_norm`, `Complex.exp_bound_sq` (consulted, unused), `Real.add_one_le_exp`,
`Real.exp_le_exp`, `Real.exp_nonneg`, `Real.rpow_nonneg`, `Real.rpow_def_of_pos`, `norm_pos_iff`,
`abs_pos`, `abs_le`, `Real.log_ne_zero_of_pos_of_ne_one`, `one_le_div`, `div_le_one`, `min_eq_left`,
`min_eq_right`, `le_min`, `le_total`, `Complex.abs_re_le_norm`, `Complex.norm_real`, `Real.norm_eq_abs`,
`Complex.norm_I`, `norm_one`, `norm_neg`, `norm_div`, `norm_mul`, `norm_sum_le`, `Finset.mul_sum`,
`Finset.sum_sub_distrib`, `mul_sub`, `inv_nonneg`, `div_nonneg`, `le_mul_of_one_le_left` / `_right`,
`mul_le_mul_of_nonneg_left` / `_right`, `Real.arctan_lt_pi_div_two`, `Set.uIoc_of_le`,
`intervalIntegral.norm_integral_le_of_norm_le_const`, `fun_prop`, `field_simp`, `nlinarith`.

Still missing after this stage:

- **Appendix B is now fully a theorem on the Perron side**: B.1 (`perronDirichletVert_tendsto_endpoint`
  `:3019`, `perronDirichletVert_tendsto_paper` `:3079`, `perronDirichletVert_tendsto_sum_lt` `:3097`,
  §2ca), B.2 (§2abz/§2abv/§2abw/§2aby), B.3 (§2cb sharp + §2cc paper-shape).  The only B-item still an
  input is B.1 for genuinely infinite series (`N → ∞`, absolute convergence on `Re s > 1`).
- the arithmetic bridge, which is not a contour problem:
  `PerronTypeIReduction.lean:1889 convD31_sub_major_eq_centeredAlt_o` (theorem, Perron-representation
  side done) ⟶ `:1915 centeredPerronPhi_R1_o` (`noncomputable def … : Prop`, the single remaining
  Perron-residue-side gap) ⟶ `:1920 Vmin_31_of_centeredPerronPhi_R1`, `:1927 smoothLayer_o`,
  `:1935 Vmin_31_perron_stmt_of_smoothLayer`; plus `:9069 smoothDiffCoeff` which carries no estimate.
- routing §2abt's `constC0 = 0` into `PerronTypeIReduction.lean:2932`, `:2971`, `:10422`.
- `Vmin_31_perron_axiom` is **still an axiom** (`Chapter19_ZeroResidual.lean:644`), untouched; §2cc
  supplies the truncated-Perron error control the axiom bundles, but not the residue-theorem/contour
  movement half, so the axiom cannot be discharged yet.

Axiom discipline: the strict tally
`grep -rnE "^[[:space:]]*(axiom|opaque) [A-Za-z0-9_']+ *:" Goldbach/*.lean | wc -l` is **15** (9
`axiom` + 6 `opaque`) before and after this stage; no statement deleted, weakened, or re-axiomatised;
`git show --stat 1a5a4bb` is one file, `411 insertions(+)`, 0 deletions.

Verification for this stage:

- probe `/home/zhoujifeng/tmp/Check_cc3.lean` (400 lines, `namespace T31`): `lake env lean` →
  `/home/zhoujifeng/tmp/cc5_out.txt` = `REAL_EXIT=0` with **0 error and 0 warning** lines.  Iterations:
  `/tmp/Check_cc1.lean` → 15 errors, `/tmp/Check_cc2.lean` → 13 (`/tmp/cc2_out.txt`), `Check_cc3` → 3
  (fixed one at a time with the Edit tool after a batch `python` patch failed its own assertion, i.e. I
  was editing from memory instead of from the file) → 0.
- name-conflict scan: `grep -rlw` for each of the 18 new bare names across `Goldbach/*.lean` → no
  hits (the earlier `norm_two_pi_mul_I` collision from §2cb is why this scan is now mandatory).
- merge: appended before the section-closing bare `end`, script asserted `pc == prefix + 'end\n'`;
  `grep -c ""` 3326 → 3737; exactly one bare `end`; `grep -cw sorry` on the file is **0**; the probe's
  `import`/`open`/`namespace T31` wrapper was dropped.  Backup of the pre-merge file:
  `/home/zhoujifeng/tmp/PC_before_2cc.lean`.
- merged file alone: `/home/zhoujifeng/tmp/pc_2cc_lean.txt` → `SINGLE_EXIT=0`; every `PerronContour.lean`
  warning line in that log is at 101/102/183/316/795/796/1317, i.e. all *above* line 3326, so §2cc adds
  no new warning.
- full `lake build`: `/home/zhoujifeng/tmp/build_2cc.txt` → "Build completed successfully (8801 jobs)",
  `BUILD_EXIT=0`.
- `Check.lean` (untracked, 431 lines): 18 new bare-name `#print axioms` lines after a `/- §2cc -/`
  marker; run `/home/zhoujifeng/tmp/check_2cc.txt` → `CHECK_EXIT=0`, 352 "depends on axioms" lines,
  **0 `sorryAx`**, and all eighteen §2cc names reduce to exactly `[propext, Classical.choice, Quot.sound]`.
- `git status --porcelain` after the commit: only the four long-standing untracked files.

Next:

- **D**: the arithmetic bridge named above — `centeredPerronPhi_R1_o` is now the only Perron-side Prop
  standing between §2cc/§2cb and `Vmin_31_of_centeredPerronPhi_R1`, and §2cc's
  `perronVert_sum_truncation_endpoint_le` is the hook it should be routed through.
- **C**: route §2abt's `constC0 = 0` into `PerronTypeIReduction.lean:2932`, `:2971`, `:10422`.
- B.1 for infinite series (`N → ∞`).

## §2dd — the horizontal sides of the shift rectangle, summed (and a correction to how B.3's "horizontal segments" must be read) (`Goldbach/PerronContour.lean:3737–3942`)

Paper reference: the "Derivation (explicit)" paragraph of Appendix B.3, `Goldbach.txt:3673`.

Delivered:

| name | line | content |
| --- | --- | --- |
| `norm_intervalIntegral_le_of_forall_uIoc` | 3772 | integrand-agnostic wrapper: `∀ x ∈ Ι a b, ‖f x‖ ≤ C` ⟹ `‖∫ x in a..b, f x‖ ≤ C * (b − a)` (no `IntervalIntegrable` argument needed — `norm_integral_le_of_norm_le_const` does not take one) |
| `norm_intervalIntegral_le_of_forall_Icc` | 3778 | same with the natural `Set.Icc` hypothesis, via `Set.uIoc_of_le` |
| `perronHoriz_norm_le_max` | 3789 | **pole-free horizontal bound**: `‖perronHoriz y h a b‖ ≤ (b − a)/|h| · max (y^a) (y^b)`, for `y > 0` only — no `y ≠ 1`, no `|log y|` in the denominator |
| `perronDirichletHoriz` | 3810 | the two horizontal sides of the rectangle, weighted by `A n` |
| `perronDirichletHoriz_zero` | 3813 | `N = 0` ⟹ `0` |
| `perronDirichletHoriz_norm_le_max` | 3819 | summed: `≤ (b − a)/|h| · Σ_{n≤N} ‖A n‖ · max ((M/n)^a) ((M/n)^b)` |
| `perronDirichletVert_shift_horiz_sum` | 3848 | **contour movement, summed**: `perronDirichletVert M N A b T − perronDirichletVert M N A a T = perronDirichletHoriz … T a b − perronDirichletHoriz … (−T) a b` for `0 < a ≤ b` |
| `perronDirichletVert_shift_norm_le` | 3866 | the movement is bounded: `≤ 2(b − a)/T · Σ ‖A n‖ max((M/n)^a)((M/n)^b)` |
| `perronDirichletHoriz_norm_le_rpow` | 3897 | when `N ≤ M` every base `M/n ≥ 1`, so the max collapses to the right endpoint: the paper's `M^σ n^{-σ}` weight at `σ = b` |
| `perronDirichletVert_shift_norm_le_rpow` | 3920 | same for the full movement: `≤ 2(b − a)/T · Σ ‖A n‖ (M/n)^b` |

Findings, in order of consequence:

1. **B.3's derivation names a segment that is not a segment.**  "On the horizontal segments
   `s = c ± it` (`t ≥ T`) we have `|M^s/s| ≪ M^c/t`" — the set `{c ± it : t ≥ T}` is the pair of
   *vertical tails* of the line `Re s = c` beyond height `T`, not a horizontal segment, and the
   displayed bound is not integrable on it: `∫_T^∞ M^c/t dt = ∞`.  For a finite Dirichlet polynomial
   there is no decay in `t` to rescue the estimate (`|A(c + it)|` does not go to `0`; the value
   `Σ a_n n^{-c}` recurs along the line by almost-periodicity).  So that sentence cannot be
   formalised as an absolute-convergence argument.  The route that *is* formalisable — and which is
   what B.3's `min(1, 1/(T|log(n/M)|))` really comes from — is the finite rectangle: the horizontal
   sides at fixed height (this section) plus the kernel-difference estimate on the vertical side
   (§2cc).  Recorded as a reading correction; the divergence claim itself is prose, not a Lean
   statement.
2. **The pole-free form is the one that survives `n = M`.**  `perronHoriz_norm_le_explicit` (`:152`)
   has `y ≠ 1` and divides by `|log y|`, i.e. it degenerates exactly at the endpoint index the
   `min`-shape must handle.  Bounding `y^x` by the larger endpoint value instead (`rpow_le_max_endpoints`,
   which already existed at `:1997` from §2abv and is reused here) removes both the hypothesis and the
   denominator.  This is the same lesson as §2cc's finding 1, on the other side of the rectangle.
3. **Scope, stated so it is not mistaken for more.**  §2dd bounds the *pole-free* move `0 < a ≤ b`.
   The pole-crossing move (`a < 0 < c`) is not covered here and remains with
   `perronVert_shift_across_pole` (`:504`) single-term and §2ca's summed limit
   `perronDirichletVert_tendsto_paper` (`:3079`).  And §2dd does **not** discharge
   `centeredPaperHoriz_o` (`PerronTypeIReduction.lean:8245`): that gap is the same rectangle shape but
   with the integrand `D31 N s * centeredResiduePhiExt N s`, so what transfers is the wrapper
   `norm_intervalIntegral_le_of_forall_Icc`, not the bound.  No downstream file was modified.

Traps found this round (worth reusing):

1. `intervalIntegral.norm_integral_le_of_norm_le_const` in this snapshot takes **only** the a.e. bound
   — passing an `IntervalIntegrable` argument errors with "Function expected at …".  Its a.e. set is
   `Ι a b` = `Set.uIoc a b`, and `Set.uIoc a b ⊆ Set.Icc a b` for `a ≤ b`, so an `Icc` hypothesis is
   enough, but the conversion needs `rw [Set.uIoc_of_le hab] at hx` first (a bare `⟨hx.1.le, hx.2⟩`
   fails because `hx.1 : min a b < x`).
2. `perronDirichletVert_eq_sum (X) (N) (A) {c} (hc : c ≠ 0) (T)` — the abscissa is *implicit*, carried
   by `hc`.  Writing `perronDirichletVert_eq_sum M N A hb.ne' b T` silently binds `T := b` and then
   errors "Function expected … has type `perronDirichletVert M N A b b = …`".  The correct call drops
   the abscissa: `perronDirichletVert_eq_sum M N A hb.ne' T`.
3. The mandatory name-conflict scan caught a duplicate before it reached the repo:
   `rpow_le_max_endpoints` already exists (`:1997`), with hypothesis `x ∈ Set.Icc a b` rather than two
   separate inequalities.  Reusing it deleted the planned duplicate lemma; note that its argument order
   means a local variable named `h` (the height!) shadows nothing but *is* the wrong term to pass — the
   error "has type ℝ … expected x ∈ Set.Icc a b" was that.
4. `Real.rpow_def_of_pos hy x` yields `y ^ x = Real.exp (Real.log y * x)` — the factors are the other
   way round from `Real.exp (x * Real.log y)`, so `rw [mul_comm, Real.rpow_def_of_pos hy]` is the order
   that closes `Real.exp (x * Real.log y) = y ^ x`.
5. `field_simp` often closes such a monomial identity by itself, so a following `ring` errors "No goals
   to be solved".  Rewriting the divisions as inverses in a `show` and finishing with `ring` is
   deterministic: `show (max …) * |h|⁻¹ * (b - a) = (b - a) * |h|⁻¹ * max …; ring`.
6. `Finset.Icc 1 0 = ∅` does not reduce for `simp [def]` here; `rw [Finset.Icc_eq_empty (by omega :
   ¬(1 : ℕ) ≤ 0), Finset.sum_empty]` does.
7. Chaining the cast inequalities goes the other way from intuition: `(n : ℝ) ≤ (N : ℝ) ≤ M` is
   `le_trans (Nat.cast_le.mpr hnN) hN`, not `hN.trans (Nat.cast_le.mpr hnN)`.

Mathlib facts used, all present in this snapshot: `intervalIntegral.norm_integral_le_of_norm_le_const`,
`Set.uIoc_of_le`, `Real.rpow_def_of_pos`, `Real.rpow_le_rpow_of_exponent_le`,
`div_le_div_of_nonneg_right`, `abs_of_nonneg`, `abs_neg`, `abs_nonneg`, `one_le_div`, `Nat.cast_le`,
`Nat.cast_pos`, `Finset.norm_sum_le` (as `norm_sum_le`), `norm_mul`, `norm_sub_le`, `mul_sub`,
`Finset.sum_sub_distrib`, `Finset.mul_sum`, `Finset.sum_le_sum`, `Finset.sum_congr`, `Finset.Icc_eq_empty`,
`Finset.sum_empty`, `sub_nonneg`, `nlinarith`, `omega`.

Verification:

- Probe `~/tmp/Check_dd1.lean` (namespace `T31`, imports `Mathlib.Analysis.Complex.CauchyIntegral`,
  `Mathlib.Analysis.SpecialFunctions.Pow.Real`, `Goldbach.PerronContour`) iterated
  15 errors + 1 warning → 8 → 1 → 1 → **0 error / 0 warning** (`REAL_EXIT=0`, `~/tmp/dd5_out.txt`).
- The §2dd body was merged into `Goldbach/PerronContour.lean` by a script that strips the probe's
  `import`/`open`/`noncomputable`/`namespace T31` wrapper, asserts the file ended in exactly one bare
  `end` (`pc == prefix + 'end\n'`), and re-emits `prefix + header + body + 'end'`.  File length
  3737 → **3942** lines (`grep -c ""`), still exactly one bare `end`, `git diff --stat` = **205
  insertions, 0 deletions** (nothing pre-existing was edited or weakened).
- Mandatory name-conflict scan before merging; it caught `rpow_le_max_endpoints` (see trap 3).
- Single-file `lake env lean Goldbach/PerronContour.lean`: 0 errors, and every warning is one of the
  10 pre-existing ones at lines 101/102/183/316/795/796/1317 — i.e. none inside 3737–3942.
- Full `lake build`: **"Build completed successfully (8801 jobs)"**, `BUILD_EXIT=0`,
  `grep -cE ": error"` = 0 (`~/tmp/build_2dd.txt`).
- `lake env lean Check.lean`: `CHECK_EXIT=0`, 0 errors, `grep -c sorryAx` = **0**, and all ten §2dd
  entries (`Check.lean:433` marker `/- §2dd -/`, output lines 716–725) read
  `depends on axioms: [propext, Classical.choice, Quot.sound]`.

Axiom discipline:

- `grep -rnE "^[[:space:]]*(axiom|opaque) [A-Za-z0-9_']+ *:" Goldbach/*.lean | wc -l` is **15**
  before and after this section.  `Vmin_31_perron_axiom` is untouched at
  `Goldbach/Chapter19_ZeroResidual.lean:644`, `Cmin_o_of_N` at `:649`, and `pnt_effective`,
  `siegel_walfisz`, `vinogradov_korobov_L_bound`, `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL` all remain.
- `grep -cw sorry Goldbach/PerronContour.lean` = 0.
- What this section does *not* claim: it does not reduce `Vmin_31_perron_axiom` by itself.  §2bb
  already showed the axiom's content is equivalent to the arithmetic-side statement `smoothLayer_o`;
  the analytic material in §2cb/§2cc/§2dd is the contour machinery that such a proof would use, plus
  the integrand-agnostic wrapper `norm_intervalIntegral_le_of_forall_Icc` that a downstream
  `centeredPaperHoriz_o` proof would need.  No axiom was discharged, added, or reworded here.

Next:

- `centeredPaperHoriz_o` (`PerronTypeIReduction.lean:8245`) — the genuine remaining Perron-side gap.
  §2dd hands it the wrapper and the shape of the estimate; the work left is a sup bound on
  `D31 N s * centeredResiduePhiExt N s` along `x + I·(±T)`, which needs arithmetic input on `D31`.
- Route §2abt's `constC0 = 0` observations (`PerronTypeIReduction.lean:2932`, `:2971`, `:10422`).
- Appendix B.1 in the infinite-series form (`N → ∞`).


## §2ee2 — gap B (the paper rectangle's horizontal sides) reduced to a pointwise sup (`Goldbach/PerronTypeIReduction.lean:11263–11387`)

Paper reference: Appendix B.3's "Derivation (explicit)", `Goldbach.txt:3673`, read against §2aba's gap
split (`PerronTypeIReduction.lean:8245`, `centeredPaperHoriz_o`).

Delivered:

| name | line | content |
| --- | --- | --- |
| `norm_horizSeg_le_of_forall_uIoc` | 11283 | sign-free wrapper: sup over `Ι a b` ⟹ `‖horizSeg f h a b‖ ≤ C * |b − a|` — no `a ≤ b` |
| `norm_horizSeg_le_of_forall_Icc` | 11289 | same with the sup over `Set.uIcc a b`, via `Set.uIoc_subset_uIcc` |
| `paperHorizHeight` | 11295 | the paper rectangle's height `T = N^{4 + perronEps N}` |
| `centeredPaperHoriz_side` | 11300 | **gap B′ at one index**: `∀ h ∈ {±T}, ∀ x ∈ uIcc (2 + perronEps N/2) 3, ‖D31 N (x + h i) * centeredResiduePhiExt N (x + h i)‖ ≤ E` |
| `centeredPaperHoriz_sup` | 11306 | gap B′ as an obligation: one comparison sequence `E N` for all `N` |
| `paperHoriz_len` | 11310 | `(2 + perronEps N / 2) − 3 = perronEps N / 2 − 1` |
| `norm_centeredPaperHoriz_expr_le` | 11315 | the whole expression inside `centeredPaperHoriz_o` is `≤ ‖(2πi)⁻¹‖ · 2|E| · |perronEps N/2 − 1|` |
| `centeredPaperHoriz_den_nonneg` | 11362 | `0 ≤ (N : ℝ) / logN N` at *every* `N` (no filtering), since `logN 0 = logN 1 = 0` and `a / 0 = 0` |
| `centeredPaperHoriz_o_of_sup` | 11374 | **gap B′ ⟹ gap B**: `centeredPaperHoriz_sup E` plus `‖(2πi)⁻¹‖ · 2|E N| · |perronEps N/2 − 1| = o(N / logN N)` gives `centeredPaperHoriz_o` |

Findings:

1. **The direction of the paper's move forces `|b − a|`.**  §2aba's shift goes from the repository's
   own line `c = 3` *down* to the paper's `c = 2 + perronEps N / 2`, i.e. `b < a`.  §2dd's
   `norm_intervalIntegral_le_of_forall_Icc` (which concludes `≤ C * (b − a)`) is therefore useless
   here, and so is any statement of the rectangle length as `b − a`.  The wrappers in this section are
   the sign-free versions, which is also how the length should have been stated in the first place.
2. **`perronEps N` has no sign information against `2`.**  Writing the length as
   `1 − perronEps N / 2` would need `perronEps N ≤ 2`, i.e. the calculus fact
   `log t / t^{3/4} ≤ 2`.  With `|perronEps N / 2 − 1|` nothing of the sort is required; the abs cost is
   zero because the obligation is asymptotic anyway.
3. **Gap B′ is a sufficient condition, not progress on gap B.**  It says: to finish the Perron side it
   is enough to bound *one* function, `s ↦ D31 N s * centeredResiduePhiExt N s`, on *two* horizontal
   segments.  That is arithmetic input about `D31` (a truncated Dirichlet-type polynomial over zeros),
   not contour machinery — which is consistent with §2bb's conclusion that the remaining content of
   `Vmin_31_perron_axiom` sits on the arithmetic side (`smoothLayer_o`).  Nothing was discharged:
   `centeredPaperHoriz_o` is untouched, and `centeredPaperHoriz_o_of_sup` has it as its conclusion.

Traps found this round:

1. `Set.mem_uIoc` rewrites to a **disjunction** (`a < x ∧ x ≤ b ∨ b < x ∧ x ≤ a`), so `hx.1`/`hx.2` are
   not available; `Set.uIoc_subset_uIcc` is the one-step way across, and `uIcc`/`uIoc` are defeq to
   `Icc/Ioc (min a b) (max a b)`.
2. Coercion pushes *inward* through unary negation: a `Prop` written `x + (-(T : ℝ)) * I` elaborates to
   `↑x + -↑T * I`, while a term `horizSeg f (-T) a b` beta-reduces to `↑(-T) * I`.  These are not
   defeq-to-each-other for the tactic `exact`, and the mismatch is invisible in the surface syntax.
   Indexing the hypothesis by the height (`∀ h, h = T ∨ h = -T → …`) removes the whole class of problem
   — the two spellings then come from the same term.
3. `Complex.norm_eq_abs` does not exist in this snapshot (and `norm_eq_abs` is the `ℝ`-version from
   `Analysis/Normed/Group/Real.lean:56`).  Rather than hunt for the ℂ spelling, leave `‖(2πi)⁻¹‖` as an
   atom in the bound: a fixed positive factor costs nothing in an `o(·)` obligation.
4. `Filter.eventually_of_forall` is absent here; `Filter.eventually_atTop.mpr ⟨0, fun N _ => …⟩` is the
   form this snapshot accepts.
5. `simp only [Nat.cast_zero, logN, Real.log_zero, div_zero]` normalises `0 ≤ (0 : ℝ) / Real.log 0` to
   `0 ≤ 0` but does not close it; an explicit `exact le_refl 0` is needed.
6. `tendsto_of_tendsto_of_tendsto_of_le_of_le'` in this snapshot leaves exactly two goals (the eventual
   lower and upper bounds) when the outer functions are `const 0` and the comparison sequence — its
   middle function is inferred from the goal.

Label note: `§2ee` is already used in this file (`:2049`–`:2108`, the paired-index reformulation of
`smoothLayer_o`), so this section is `§2ee2`.

Verification:

- Probe `~/tmp/Check_ee1.lean`: 8 errors → 2 errors → **0 error / 0 warning** (`REAL_EXIT=0`,
  `~/tmp/ee3_out.txt`).  Merged by script into `Goldbach/PerronTypeIReduction.lean` immediately before
  its unique `end Goldbach.TypeIReduction` (asserted to be line 11262 of 11263 with nothing after it);
  the only textual change to the body was promoting `def paperHorizHeight` to `noncomputable def`.
  File length 11262 → **11387**, `git diff --stat` = **125 insertions, 0 deletions**.
- Single-file `lake env lean Goldbach/PerronTypeIReduction.lean`: `PTI_EXIT=0`, 0 errors, and every
  warning sits at lines ≤ 5381 — none inside 11263–11387.
- Full `lake build`: **"Build completed successfully (8801 jobs)"**, `BUILD_EXIT=0`.
- `lake env lean Check.lean`: `CHECK_EXIT=0`, and all nine §2ee2 entries print
  `depends on axioms: [propext, Classical.choice, Quot.sound]` (they print fully qualified, as
  `Goldbach.TypeIReduction.*`, because they live in that namespace).  `grep -c sorryAx` = **0**.

Axiom discipline:

- `grep -rnE "^[[:space:]]*(axiom|opaque) [A-Za-z0-9_']+ *:" Goldbach/*.lean | wc -l` stays at **15**;
  `Vmin_31_perron_axiom` (`Chapter19_ZeroResidual.lean:644`), `Cmin_o_of_N` (`:649`), `pnt_effective`,
  `siegel_walfisz`, `vinogradov_korobov_L_bound` all retained, none reworded.
- The three occurrences of the word "sorry" in this file are docstring prose (lines 8943, 10835, 11081)
  and predate this section; `grep -cw sorry` on the pre-edit copy gives the same count.
- `centeredPaperHoriz_o` is unchanged at `:8245` and remains an open obligation.

Next:

- The genuine work on gap B is now a single estimate: a sup bound for
  `s ↦ D31 N s * centeredResiduePhiExt N s` on `{x ± i N^{4 + perronEps N} : x ∈ uIcc (2 + ε'/2) 3}`.
  `centeredResiduePhiExt` is the residue-removed kernel (entire with the `D31` factor, by
  `rectBoundary_D31_centeredPhi_eq_zero`), so this is a size question about `D31` plus the `dslope` of
  `perronNum` differences — arithmetic/derivative input, not contour machinery.
- §2abt's `constC0 = 0` still needs routing to `PerronTypeIReduction.lean:2932`, `:2971`, `:10422`.
- Appendix B.1 in the infinite-series form (`N → ∞`).


## §2ff — the horizontal sides vanish at infinite height, so the Perron line integral forgets its abscissa (`Goldbach/PerronContour.lean:3942–4063`)

Paper reference: Appendix B.1's "standard form" and its proof framework (`Goldbach.txt:3657`–`3661`),
read together with B.3's truncated rectangle (`Goldbach.txt:3669`–`3673`).  Delivered on top of §2dd's
`perronHoriz_norm_le_max`:

| name | line | content |
| --- | --- | --- |
| `tendsto_const_div_atTop_zero` | 3964 | `K / h → 0` along `atTop` (the only filter fact the section needs) |
| `perronHoriz_norm_le_div` | 3968 | §2dd's bound without the absolute value, eventually: `‖perronHoriz y h a b‖ ≤ (b − a)/h · max (y^a) (y^b)` |
| `perronHoriz_neg_norm_le_div` | 3975 | same for the side at height `-h` (`abs_neg`) |
| `tendsto_perronHoriz_norm_aux` | 3981 | squeeze: `‖perronHoriz y h a b‖ → 0` |
| `tendsto_perronHoriz_neg_norm_aux` | 3991 | same for `-h` |
| `tendsto_perronHoriz` | 4003 | **the upper side vanishes** |
| `tendsto_perronHoriz_neg` | 4008 | **the lower side vanishes** |
| `perronVert_shift_tendsto_zero` | 4016 | **B.1's abscissa-independence**: `perronVert y b T − perronVert y a T → 0` for `0 < a ≤ b` |
| `tendsto_perronDirichletHoriz` | 4024 | summed version: `perronDirichletHoriz M N A h a b → 0` |
| `perronDirichletVert_shift_tendsto_zero` | 4041 | summed abscissa-independence for a Dirichlet polynomial |

Findings:

1. **B.1's integral is a principal value, and the formalisation must say so.**  `‖perronKernel y (c + it)‖
   = y^c / |c + it| ~ y^c / |t|` is *not* integrable on `ℝ`, so `∫ t : ℝ, perronKernel y (c + t·I)` does not
   exist as a Bochner integral and the honest B.1 statement is `Tendsto (fun T => perronVert y c T) atTop`
   (symmetric truncation) — which is also exactly the shape B.3's error term is written against.  This
   section therefore ends in `Tendsto … (nhds 0)` statements about differences, not in an existence claim
   for an infinite integral.
2. **The vanishing is a property of the §2dd bound, not of §2cc's.**  §2cc's near-endpoint estimate has the
   paper's `min(1, 1/(T|log y|))` shape; §2dd's `(b − a)/|h| · max(y^a)(y^b)` is the one that is uniform in
   `y` and therefore summable against `A n`.  Both directions of the limit argument need the *uniform* form,
   which is why §2ff is built on §2dd rather than on §2cc.
3. **No axiom moved.**  These are limit statements about the kernel and about a Dirichlet polynomial; they
   do not touch `Vmin_31_perron_axiom`, which stays at `Chapter19_ZeroResidual.lean:644`.

Traps found this round:

1. In this snapshot `1 ≤ h` is `Real.le 1 h`, and **`Real.le` has no `.le` field** — `abs_of_nonneg hh.le`
   errors with "The environment does not contain `Real.le.le`".  (`hT : 0 < T` *does* have `.le`, because
   `LT.lt` is a structure with a `le` field — which is why the same spelling worked in §2dd.)  Use
   `abs_of_nonneg (by linarith : (0 : ℝ) ≤ h)`.
2. `tendsto_zero_iff_abs_tendsto_zero` is for `|·|` on the codomain; for a normed target the name is
   `tendsto_zero_iff_norm_tendsto_zero`.  The former exists here too, but applying it to a `ℂ`-valued
   function's norm gives "unknown constant …mpr".
3. `Tendsto.sub` concludes `Tendsto (fun x => f x - g x) l (𝓝 (0 - 0))` — the subtraction of the two limit
   values is *not* reduced, so handing that to `Filter.Tendsto.congr'` mismatches against `𝓝 0`.  `simpa
   using …` closes the gap without an explicit `sub_zero`.
4. `Filter.Tendsto.congr'` takes the eventuality **first** (`congr' (h : f =ᶠ[l] g) (hf : Tendsto f …) :
   Tendsto g …`), so the equality must be spelled `target = source`, here via `(…).symm` inside
   `eventually_atTop.mpr ⟨0, fun T _ => …⟩`.
5. `tendsto_of_tendsto_of_tendsto_of_le_of_le'` in this snapshot needs only the two outer limits and the
   non-negativity eventuality to fix the middle function; the ordering eventuality is then a single
   remaining goal (the repo's `:7742` usage passes four arguments for two bullets).

Verification:

- Probe `~/tmp/Check_ff1.lean` (imports only `Goldbach.PerronContour`): 10 errors → 7 errors →
  **0 error / 0 warning** (`REAL_EXIT=0`, `~/tmp/ff3_out.txt`).  Name-conflict scan: all eight public
  names free before merging.
- Merged by script before the file's unique bare `end`: `Goldbach/PerronContour.lean` 3942 → **4063**
  lines, `git diff --stat` = **121 insertions, 0 deletions**; the only textual edit to the probe body was
  dropping `private` from the two squeeze helper lemmas.
- Single-file `lake env lean Goldbach/PerronContour.lean`: `PC_EXIT=0`, 0 errors, warnings only at the ten
  pre-existing sites (101, 102, 183 ×2, 316, 795 ×3, 796, 1317) — none inside 3942–4063.
- Full `lake build`: **"Build completed successfully (8801 jobs)"**, `BUILD_EXIT=0`, 0 errors.
- `lake env lean Check.lean`: `CHECK_EXIT=0`, `grep -c sorryAx` = **0**, and all ten §2ff entries print
  `depends on axioms: [propext, Classical.choice, Quot.sound]`.
- Axiom discipline: the `axiom|opaque` count is still **15**, `Vmin_31_perron_axiom` is retained at
  `Chapter19_ZeroResidual.lean:644`, and `grep -cw sorry Goldbach/PerronContour.lean` = 0.

Next:

- B.1's term-by-term form for an *infinite* series: §2ff gives abscissa-independence for each fixed
  truncation `N`, and the passage `N → ∞` needs domination by `Σ_n ‖A n‖ n^{-c} < ∞` — arithmetic input on
  the coefficients, not contour machinery.
- §2ee2's gap B′ (a side sup for `D31 N · centeredResiduePhiExt N`) and §2abt's `constC0 = 0` routing stay
  open; neither is closed by this section.


## §2gg2 — the horizontal sides of the paper rectangle are height-independent, and gap B is transported along the height variable (`Goldbach/PerronTypeIReduction.lean:11388–11538`)

Paper reference: Appendix B.3's finite-rectangle argument (`Goldbach.txt:3673`), read in the *height*
variable; §2aba's gap B (`centeredPaperHoriz_o`, `:8245`).

Delivered:

| name | line | kind |
| --- | --- | --- |
| `centeredPaperIntegrand` | 11395 | def |
| `centeredPaperIntegrand_apply` | 11398 | thm |
| `rectBoundaryAsym_centeredPaperIntegrand` | 11403 | thm |
| `centeredPaperHoriz_shift` | 11413 | thm |
| `centeredPaperHoriz_eq_of_vertSegAsym_eq` | 11422 | thm |
| `centeredPaperHorizPair` | 11431 | def |
| `centeredPaperVertTail` | 11437 | def |
| `centeredPaperHorizPair_sub_eq` | 11444 | thm |
| `centeredPaperHorizPair_sub_norm_le` | 11455 | thm |
| `centeredPaperHoriz_o_at` | 11482 | def |
| `centeredPaperHoriz_o_of_at` | 11488 | thm |
| `centeredPaperHoriz_o_of_at_of_tails` | 11496 | thm |

Findings, in order of consequence:

1. **The centred integrand needs no side condition at all.**  `D31 N · centeredResiduePhiExt N` is
   differentiable on all of `ℂ` (`differentiable_D31_centeredPhi`), so
   `rectBoundaryAsym_centeredPaperIntegrand` — the rectangle spanned by two abscissas and *any* two
   heights — vanishes with no hypothesis on `a, b, T₁, T₂`, in contrast with the `tildeD31` model, whose
   rectangle identity (`centeredTildeD31_phi_vertSeg_shift`) needs four families of strict inequalities
   keeping the poles `1, 2, ρ, 1+ρ` off the boundary.  Gap B is therefore the *only* boundary term of the
   centred contour, exactly as the paper's "the horizontal segments are the whole error" phrasing says.
2. **Gap B is height-agnostic.**  `centeredPaperHoriz_o_at H` states it for an arbitrary height sequence;
   the paper height is one choice (`centeredPaperHoriz_o_of_at`), and
   `centeredPaperHoriz_o_of_at_of_tails` derives the paper form from `H` plus the four vertical tails of
   the two joining strips (`centeredPaperVertTail`).  This is the exact dual of §2ff's abscissa-independence
   (`perronVert_shift_tendsto_zero`): there the contour slides horizontally and the horizontal sides are
   the error; here it slides vertically and the vertical tails are the error.  It matters because the
   repository's *proven* horizontal estimates (`PerronCenteredHorizontal`'s
   `centeredHorizontal_general_positive/negative_tendsto_div_NL`) are stated for the strip
   `0 → 2 + perronEps N / 2`, i.e. at the paper heights but at a *different abscissa span*, and this is the
   handle that lets a future proof choose whichever height makes the `Φ`-growth `(4N)^{Re s − 1}` smallest.
3. **What §2gg2 does not do.**  It does not discharge `centeredPaperHoriz_o`: at the paper's own height the
   sup-route still needs an arithmetic bound on `D31 N s · centeredResiduePhiExt N s` along
   `x ± i·N^{4+perronEps N}`, `x ∈ uIcc (2 + perronEps N/2) 3` (§2ee2's `centeredPaperHoriz_sup`).  The
   available pointwise bounds give `64 · logN N ^ 4` for `‖D31 N s‖` (`D31_norm_le_of_two_le_re`) times
   `4 · (4N)^2 · Σ |kappa N k|` for `‖centeredResiduePhiExt N s‖` (`centeredResiduePhiExt_norm_le_strip` at
   `b = 3`), which normalised by `N / logN N` is `~ N · logN N ^ 5`, i.e. *divergent* — recorded so that no
   later round re-attempts the naive `length × sup` route.  The `1/|h|` pole-layer decay
   (`centeredHorizSeg_explicitPart_phi_norm_le`) is what makes the existing `tildeD31` estimates work, and
   any attack on gap B must go through such a decay, not through a sup.

Traps found this round (worth reusing):

1. **A section header may not be a bare docstring.**  Merging `/-- … -/` followed by a blank line and then
   another docstring gives "unexpected token '/--'; expected 'lemma'" at the header's closing line: two
   docstring tokens cannot be adjacent.  The fix is to fold the header text into the first declaration's
   docstring, which is what §2gg2 does; earlier sections avoided this because their header comment ended in
   `-` and continued.
2. `Tendsto`, `atTop`, `nhds` must all be written `Filter.Tendsto` / `Filter.atTop` in a probe that does not
   `open Filter` — but `Filter.nhds` does **not** exist in this snapshot (`nhds` lives in the root `Topology`
   namespace), so a blanket `atTop → Filter.atTop` rewrite must not be applied to `eventually_atTop`, and
   `nhds` must be left alone.
3. In this snapshot `add_le_add_right (h : a ≤ b) (c) : c + a ≤ c + b` (the *left*-hand addition) — the names
   are the opposite of the natural reading.  `‖P − H‖ + ‖H‖ ≤ tail + ‖H‖` therefore needs
   `add_le_add_left h2 _`, and getting it backwards costs an "application type mismatch" that looks like a
   math error.
4. Rewriting with `h : X = Y + (X − Y)` inside a norm rewrites the `X` under the difference too, producing
   `‖Y + (X − Y) − Y + Y‖`.  Use `norm_add_le` on the explicit terms and close with `rwa [sub_add_cancel] at
   this` instead of `rw [h]`.
5. `norm_sub_add_cancel` does not exist here; the needed `‖x‖ ≤ ‖x − y‖ + ‖y‖` is one `norm_add_le` plus
   `sub_add_cancel`.
6. `centeredPaperHoriz_o` is *not* accepted by plain definitional unfolding in term mode (`:= h` fails with a
   type mismatch although both sides print identically); `unfold centeredPaperHoriz_o centeredPaperHoriz_o_at
   centeredPaperHorizPair centeredPaperIntegrand paperHorizHeight at *` followed by `exact h` does work.

Mathlib facts used: `rectBoundaryAsym_eq_zero_off_countable`, `vertSegAsym_shift`,
`rectBoundaryAsym_eq_segments`, `differentiable_D31_centeredPhi`, `norm_sub_le`, `norm_add_le`,
`norm_mul`, `sub_add_cancel`, `sub_eq_zero`, `add_div`, `div_nonneg`, `div_le_div_of_nonneg_right`,
`mul_le_mul_of_nonneg_left`, `add_le_add`, `add_le_add_left`, `Filter.Tendsto.add`,
`Filter.Tendsto.congr'`, `Filter.eventually_atTop.mpr`, `tendsto_of_tendsto_of_tendsto_of_le_of_le'`,
`Filter.atTop`, `nlinarith`, `ring`.

Verification:

- Probe `~/tmp/Check_gg1.lean` (namespaces `Goldbach.TypeIReduction` + `T31`) iterated 7 → 4 → 4 →
  **0 error / 0 warning** (`REAL_EXIT=0`, `~/tmp/gg5_out.txt`).
- Merged into `Goldbach/PerronTypeIReduction.lean` (11387 → **11538** lines, `git diff --stat` =
  **151 insertions, 0 deletions**; file still ends in exactly one `end Goldbach.TypeIReduction`).
- Name-conflict scan over all 12 new names: all free; the section tag `§2gg2` was unused.
- Single-file `lake env lean Goldbach/PerronTypeIReduction.lean`: 0 errors, and no warning inside
  11388–11538 (only the pre-existing ones at 4693/5378/5381).
- Full `lake build`: **"Build completed successfully (8801 jobs)"**, `BUILD_EXIT=0`, `: error` count 0
  (`~/tmp/build_2gg.txt`).
- `lake env lean Check.lean`: `CHECK_EXIT=0`, 0 errors, `grep -c sorryAx` = 0, and all twelve §2gg2
  entries read `depends on axioms: [propext, Classical.choice, Quot.sound]`.

Axiom discipline: `grep -rnE "^[[:space:]]*(axiom|opaque) [A-Za-z0-9_']+ *:" Goldbach/*.lean | wc -l` = **15**
before and after; `Vmin_31_perron_axiom` untouched at `Goldbach/Chapter19_ZeroResidual.lean:644`, as are
`Cmin_o_of_N`, `pnt_effective`, `siegel_walfisz`, `vinogradov_korobov_L_bound`, `Vmin_11_o_of_NL`,
`Vmin_21_o_of_NL`.  `grep -cw sorry Goldbach/PerronTypeIReduction.lean` = 2 (the two pre-existing
docstring occurrences), 0 inside the new region.  No axiom was discharged, added, or reworded here.

Next:

- gap B′ / `centeredPaperHoriz_sup` at a *chosen* height sequence, now via
  `centeredPaperHoriz_o_of_at_of_tails` rather than at the paper height: the free choice of `H` should be
  used to keep `Re s` as far left as the `(4N)^{Re s − 1}` growth allows while the tails stay controlled.
- `centeredPaperHoriz_o`'s model comparison: `centeredTildeD31_perron_error_identity` writes the
  `D31`-vs-`tildeD31` difference as horizontal sides plus residues — combine with §2gg2's transport.
- §2abt's `constC0 = 0` routing (`PerronTypeIReduction.lean:2932`, `:2971`, `:10422`).
- Appendix B.1 in the infinite-series form (`N → ∞`).

---

## §2gg3 — Appendix B.3's *decay* form of gap B, and the `D31`/`tildeD31` decoupling

Commit `11f40e3` (code, `Goldbach/PerronTypeIReduction.lean`, +157 lines, region 11538–11695).
Section label: the first three attempts reused `§2hh`, which collides with the pre-existing
`§2hh` at `:2222` and `§2hhh` at `:4235`; the header was therefore renamed to `§2gg3` (unique).

### Delivered (all `#print axioms = [propext, Classical.choice, Quot.sound]`, no `sorry`)

| line | declaration | content |
|---|---|---|
| 11558 | `centeredPaperHoriz_side_decay (D : ℕ → ℝ → ℝ) (N : ℕ) : Prop` | the gap-B integrand `s ↦ D31 N s * centeredResiduePhiExt N s` is bounded on the two horizontal sides of the paper rectangle by `|D N \|h\|| / (\|h\| + 1)` — Appendix B.3's `|M^s/s| ≪ M^c/t` shape, `1/t` decay kept explicit |
| 11565 | `centeredPaperHoriz_side_of_decay` | the decay statement *is* §2ee2's `centeredPaperHoriz_side` at the N-dependent constant `|D N (paperHorizHeight N)| / (paperHorizHeight N + 1)` |
| 11585 | `centeredPaperHoriz_o_of_decay` | §2aba's `centeredPaperHoriz_o` from the decay form + one asymptotic hypothesis on `D` |
| 11622 | `centeredPaperHoriz_side_decay_of_model_and_diff` | **unconditional**: a `1/(\|h\|+1)` bound for `tildeD31 N` and for `D31 N - tildeD31 N` on the sides gives the decay bound for the gap-B integrand, with the strip factor `4 * (4N)^(b-1) * Σ|κ N k|` absorbed into `D` |
| 11677 | `centeredPaperHoriz_o_of_model_and_diff` | gap B from the model bound + the model-difference bound + the resulting asymptotic |

### What is *not* claimed

- No `1/|h|` decay is proved for `tildeD31` or for `D31 - tildeD31` on the segment
  `Re s ∈ [2 + perronEps N / 2, 3]` at height `paperHorizHeight N`.  §2gg3 only moves the
  obligation from a height-independent sup (which §2gg2 showed diverges: `length · sup / (N/logN N)`
  is `~ N · L^5` with the available pointwise bounds) to the decaying shape that the paper's
  Appendix B.3 uses and that the repo can in principle satisfy.
- The existing `tildeD31`-side decay (`PerronCenteredHorizontal.lean:330`
  `centeredHorizSeg_explicitPart_phi_norm_le`, whose `1/|h|` and `1/|h|²` factors come from the
  *model's own* coefficients `c1, c2, c4` and whose `Φ`-factor is the height-uniform strip bound,
  see its proof at `:347`) is stated for `horizSeg` over `0 → 2` and carries the zero-strip
  hypotheses (`:612` `hzero`, `:613` `hρ`, `:614–617`).  It does **not** yet apply to gap B's
  `3 → 2 + perronEps N / 2`, and the `D31 - tildeD31` side is untouched anywhere.
- The arithmetic route stays blocked, and this was verified rather than assumed:
  in `PerronProductDecomposition.lean` the surviving hypotheses `hM`, `h1`, `h2` of
  `segmentMellin_Eprod_sub_mean_threeHyps` (`:570`) are *not* removable —
  `E1mainPartial = E1mean + E1momentPartial` (`:35`) means `h1`'s
  `EprodFirstClass = E1tailPartial * L3t + E1mainPartial * L3tailPartial` (`:47`) contains
  `E1mean`, and `L3mean N 1 = constC0` (`:869`), while
  `intervalIntegrable_segmentModelProd_iff` (`:1090`) makes the corresponding integrability
  *equivalent* to `constC0 = 0`.  `constC0` is `opaque` (`Chapter18_PoleCancellation.lean:56`).
  No new attack on those hypotheses was attempted, because no progress is possible without
  evaluating `constC0` or truncating below `t = 1`.

### Snapshot facts learned in this phase (reusable)

- `le_div_iff` / `div_lt_div_iff` (unsuffixed) are **not** available in this snapshot for `ℝ`;
  avoid the division-elimination direction altogether by putting the division in the *statement*
  (`‖e‖ ≤ |D N |h|| / (|h| + 1)`) rather than in the hypothesis (`‖e‖ * (|h|+1) ≤ |D N |h||`).
- `Set.mem_uIcc` returns a **disjunction** of two `Icc` memberships, so it must be `rcases`-ed,
  not projected with `.2`; `Set.uIcc_subset_Icc_self` does not exist.
- `‖a * b‖ ≤ ‖a‖ * ‖b‖` is `le_of_eq (norm_mul _ _)` (the equation's LHS is the norm of the
  product); adding `.symm` flips it the wrong way.
- `Tendsto.congr'` with an `eventually` argument unifies badly here; `rw [hfe] at hasy` with a
  pointwise `funext`-proved function equality is reliable.  `tendsto_of_tendsto_of_tendsto_of_le_of_le'`
  cannot guess the middle function, so the `Tendsto` of the majorant must be a separate `have`.
- `Real.rpow_nonneg (Nat.cast_nonneg N) _` gives `0 ≤ paperHorizHeight N` for every `N` including
  `N = 0`, which is what makes the `|D N (paperHorizHeight N)| / (paperHorizHeight N + 1)`
  regularization case-free; `perronEps_nonneg` and `Ne.of_pos` do not exist.
- `positivity` closes `0 ≤ 4 * (4 * (N : ℝ)) ^ (b - 1) * Σ |κ N k|` and `0 < |h| + 1` directly.

### Verification

- `lake build` → `Build completed successfully (8801 jobs)`, `BUILD_EXIT=0`, `: error` count 0.
- `lake env lean Goldbach/PerronTypeIReduction.lean` → `PTI_EXIT=0`, 0 errors; the only warnings
  are pre-existing ones in §2c/§2d territory (`:2528`, `:2536`).
- `lake env lean Check.lean` → `CHECK_EXIT=0`, 0 errors, `sorryAx` count 0; the 5 new declarations
  print `[propext, Classical.choice, Quot.sound]`.
- New region 11538–11695: `grep -cw sorry` → 0.  `git diff --stat` for `11f40e3`: 157 insertions,
  0 deletions.  Untracked files remain exactly the four agreed ones.

### Axiom discipline

`Vmin_31_perron_axiom` (`Chapter19_ZeroResidual.lean:644`), `Cmin_o_of_N` (`:649`),
`Vmin_11_o_of_NL`, `Vmin_21_o_of_NL`, `pnt_effective`, `siegel_walfisz`,
`vinogradov_korobov_L_bound` and `opaque constC0` are untouched — statements neither deleted,
weakened nor replaced.  The axiom is **not** eliminated: gap B's remaining content is the decay
bound for `tildeD31` (needs the zero-strip height hypotheses) plus a bound for `D31 - tildeD31`,
and the whole axiom is equivalent (§2bb) to the arithmetic statement `smoothLayer_o` (`:1927`),
for which no bound exists in this repository.

### Next

- Feed `centeredPaperHoriz_o_of_model_and_diff` with the real inputs: extend the
  `PerronCenteredHorizontal` decay chain from `0 → 2` to `3 → 2 + perronEps N / 2` and discharge
  its `hzero`/`hρ` height hypotheses from `vinogradov_korobov_L_bound`-side material; then bound
  `D31 - tildeD31` on the same sides (the §2abb `centeredTildeD31_perron_error_identity` route).
- Alternatively use §2gg2's `centeredPaperHoriz_o_of_at_of_tails` to move the sides to a height
  where the model's poles are `1/|h|`-separated, and combine with §2gg3's decoupling.
- `PerronTypeIReduction.lean:2932/:2971/:10422` `constC0 = 0` routing; Appendix B.1 infinite-series
  form; arithmetic side `smoothLayer_o:1927` / `prop184b_smoothLayer_paper:10421`.

## §2gg4 — splitting the horizontal pair into `tildeD31` and `D31 - tildeD31` (commit `73f7951`)

Paper anchor: `Goldbach.txt:3669–3673` (Appendix B.3, truncated form) and the "Derivation
(explicit)" at `:3673`, which treats the horizontal sides of the shifted rectangle as the sum of
the model kernel's contribution and the error kernel's contribution.  §2aba recorded gap B as the
single unproven proposition `centeredPaperHoriz_o` (`PerronTypeIReduction.lean:8245`); §2gg3
rewrote it as a pointwise `1/(|h|+1)` side decay; here the same gap is split **at the level of the
integral**, which is the form the paper's B.3 argument actually consumes.

### Delivered (all unconditional except where a hypothesis is named)

| Declaration | Line | Content |
| --- | --- | --- |
| `paperHorizPairModel (N) (T₁ T₂)` | 11720 | `(1/2πi)·(horizSeg (λ s, tildeD31 N s * Φ N s) T₁ 3 (2+ε/2) − horizSeg … T₂ …)` |
| `paperHorizPairDiff (N) (T₁ T₂)` | 11726 | same, integrand `(D31 N s − tildeD31 N s) * Φ N s` |
| `perronPaperHorizSplitIntegrable (N) (T₁ T₂)` | 11744 | the four `IntervalIntegrable` requirements of the two integrands at the two heights |
| `paperHorizPair_eq_add` | 11757 | `paperHorizPair N T₁ T₂ = paperHorizPairModel N T₁ T₂ + paperHorizPairDiff N T₁ T₂`, from `horizSeg_add` — an identity, no estimate |
| `perronModelPaperHoriz_o` / `perronDiffPaperHoriz_o` | 11732 / 11737 | the two named `o(N/logN)` propositions |
| `centeredPaperHoriz_o_of_model_and_diffSeg` | 11785 | gap B ⇒ follows from `perronModelPaperHoriz_o`, `perronDiffPaperHoriz_o` and eventual `perronPaperHorizSplitIntegrable` at `±paperHorizHeight N` |
| `perronModelPaperHoriz_o_of_bound` | 11817 | the model half follows from a single pointwise `‖horizSeg (tildeD31·Φ) ±T N‖ ≤ E N` bound plus `‖1/2πi‖·2|E N|/(N/logN) → 0` |

### What is *not* claimed

* `perronModelPaperHoriz_o`, `perronDiffPaperHoriz_o` and `perronPaperHorizSplitIntegrable` are
  **new named gaps**, none of them proved here.  `centeredPaperHoriz_o_of_model_and_diffSeg` is a
  reduction, not a disproof of gap B; combined with §2aba's
  `Vmin_31_perron_of_paper_shift` (`:8288`) it still leaves `Vmin_31_perron_axiom` in place.
* The section header says the model half is "what `centeredHorizSeg_tildeD31_phi_norm_le_abs`
  controls".  Read precisely: `PerronCenteredHorizontal.lean:499` bounds
  `‖horizSeg (λ s, tildeD31 N s * Φ N s) h a b‖` by three families of terms, each carrying
  `4·(4N)^{b−1}·(∑ k ∈ Icc (2−N) N, |κ N k|)·(b−a)` — i.e. **decaying like `1/|h|`, `1/|h|²`,
  `1/|h−(1+ρ).im|`, `1/|h−ρ.im|` multiplied by a factor that grows with `N`**.  At
  `T = paperHorizHeight N = N^(4+ε N)` the decay factors are `≍ N^{-4}`, which is what makes the
  reduction plausible; it is not a proof, and it says nothing about the `D31 − tildeD31` half.
* Two orientation/readability caveats found while wiring the statement, recorded so the next
  round does not re-derive them:
  1. `centeredHorizSeg_tildeD31_phi_norm_le_abs` requires `hab : a ≤ b`, whereas our sides are
     written `horizSeg … 3 (2 + perronEps N / 2)` and `eventually_perronEps_lt_one` gives
     `2 + perronEps N / 2 < 3`.  Any future use must either commute the limits first or go
     through §2ee2's unordered-interval wrappers `norm_horizSeg_le_of_forall_uIoc:11283` /
     `…_Icc:11289`.
  2. `rw` does not unfold `paperHorizHeight` (it is a `noncomputable def`), so matching the goal
     of `unfold centeredPaperHoriz_o` against a `paperHorizHeight`-formulated lemma needs
     `exact`/`calc` (defeq), not `rw`.  This cost one iteration of the probe.
* Reused, still-fine fact: `zetaTruncRadius = 20` is a constant (`Chapter18_PoleCancellation.lean:46`)
  and `zetaZeros_im_abs_le_trunc` (`PerronCoefficientKernel.lean:2960`) bounds every `ρ.im` by it,
  so the hypothesis `∀ ρ ∈ zetaZeros, ρ.im ≠ ±paperHorizHeight N` is decidable outright at our
  heights (no zero-free-region input needed for *that* argument alone).

### Verification

* `lake build` → `Build completed successfully (8801 jobs)`, `BUILD_EXIT=0`, `: error` count 0,
  `declaration uses 'sorry'` count 0.
* `lake env lean Goldbach/PerronTypeIReduction.lean` → `PTI_EXIT=0`, 0 errors (16 pre-existing
  warnings, none in the new region).
* `lake env lean Check.lean` → `CHECK_EXIT=0`, 0 errors, `sorryAx` count 0; the 3 new theorems all
  print exactly `[propext, Classical.choice, Quot.sound]`.
* `grep -rnw sorry Goldbach/*.lean` → 2 hits, both inside prose docstrings at `:10835`/`:11081`
  (pre-existing); the new region 11695–11865 has 0.  `git show --stat 73f7951`: 170 insertions,
  0 deletions.  Untracked files remain exactly the four agreed ones.

### Axiom discipline

`Vmin_31_perron_axiom` (`Chapter19_ZeroResidual.lean:644`), `Cmin_o_of_N` (`:649`),
`Vmin_11_o_of_NL`, `Vmin_21_o_of_NL`, `pnt_effective`, `siegel_walfisz`,
`vinogradov_korobov_L_bound`, `smoothLayer_o` and `opaque constC0` untouched; no statement deleted,
weakened or replaced, no new `axiom`/`opaque` introduced.

### Next

* Discharge `perronPaperHorizSplitIntegrable` outright: §2gg2's continuity machinery
  (`centeredContinuous_horizSeg_phi_pole`, `PerronCenteredHorizontal.lean:447`) plus `horizSeg_add`
  should give it with no hypothesis, which would make `paperHorizPair_eq_add` and the main wrapper
  assumption-free.
* Then prove `perronModelPaperHoriz_o_of_bound`'s hypothesis for the model half: transport the
  `0 → 2` decay chain (`:1484/:1551/:1637/:1709/:1727`) to the `3 ↔ 2 + perronEps N/2` sides,
  respecting the orientation caveat above.
* The `D31 − tildeD31` half still needs the §2abb `centeredTildeD31_perron_error_identity` route;
  `constC0 = 0` routing (`:2932/:2971/:10422`) remains blocked because `constC0` is `opaque`.

## §2gg5 — the split of §2gg4 costs nothing at the paper heights (commit `530030d`)

Paper anchor: `Goldbach.txt:3669–3673` / `:3673`.  §2gg4 reduced gap B to
`perronModelPaperHoriz_o ∧ perronDiffPaperHoriz_o` plus an integrability side-condition.  This
section removes that side-condition, so the remaining content of gap B is exactly the two
asymptotics.

### Delivered (all unconditional)

| Declaration | Line | Content |
| --- | --- | --- |
| `paperHorizZeroIm_le_trunc` | 11879 | `ρ ∈ zetaZeros → |ρ.im| ≤ zetaTruncRadius`, reproved from `Goldbach.mem_zetaZerosUpTo` because `PerronCoefficientKernel` (where the same lemma lives as `zetaZeros_im_abs_le_trunc`) is **not** in `PerronTypeIReduction`'s import closure |
| `paperHorizModelContinuous` | 11885 | `h ≠ 0` and `∀ ρ ∈ zetaZeros, ρ.im ≠ h` ⇒ `Continuous (fun x ↦ tildeD31 N (x + h·I) · Φ N (x + h·I))`, assembled from `tildeD31_layer_decomp`, the three `·_mul_centeredPhi` identities and `centeredContinuous_horizSeg_phi_pole` |
| `paperHorizD31Continuous` | 11943 | same for `D31 · Φ` with **no** hypothesis (`differentiable_D31` × `differentiable_centeredResiduePhiExt` composed with the line map) |
| `paperHorizDiffContinuous` | 11952 | same for `(D31 − tildeD31) · Φ` |
| `paperHorizHeight_pos` | 11961 | `3 ≤ N → 0 < paperHorizHeight N` |
| `paperHorizHeight_gt_trunc` | 11964 | `3 ≤ N → 0 < perronEps N → zetaTruncRadius < paperHorizHeight N` (chain `20 < 3^4 ≤ N^4 ≤ N^(4+ε)`) |
| `eventually_paperHorizSplitIntegrable` | 11984 | `∀ᶠ N, perronPaperHorizSplitIntegrable N (paperHorizHeight N) (−paperHorizHeight N)` |
| `centeredPaperHoriz_o_of_model_and_diff_o` | 12031 | `perronModelPaperHoriz_o → perronDiffPaperHoriz_o → centeredPaperHoriz_o` |

### What is *not* claimed

* Neither `perronModelPaperHoriz_o` nor `perronDiffPaperHoriz_o` is proved, so gap B — and through
  §2aba's `Vmin_31_perron_of_paper_shift` (`:8288`) the axiom `Vmin_31_perron_axiom` — is still
  open.  What improved is the *shape* of the obligation: no integrability or measurability
  assumption is left anywhere in the chain from gap B down to two `Tendsto` statements.
* `paperHorizModelContinuous` is a regularity statement, not an estimate.  The pole-avoidance
  argument used here (`|ρ.im| ≤ 20 < N^(4+ε)`) says nothing about the *size* of
  `horizSeg (tildeD31 · Φ)`; that still has to come from
  `PerronCenteredHorizontal.centeredHorizSeg_tildeD31_phi_norm_le_abs :499`, whose bound mixes
  `1/|h|`, `1/|h|²`, `1/|h−(1+ρ).im|`, `1/|h−ρ.im|` with the growing factor
  `4·(4N)^{b−1}·(∑ |κ N k|)·(b−a)` — see the §2gg4 entry.
* The hypotheses `3 ≤ N` and `0 < perronEps N` are only available eventually, which is why the
  statement is an `∀ᶠ` and not a `∀`.  `paperHorizHeight 0 = 0` is a real degeneracy (the height is
  `N^(4+ε N)` with no `N ≥ 1` guard), harmless here because it is masked by `eventually`.

### Snapshot facts learned this round

* `Continuous.congr` takes the continuity proof **first**: `Continuous.congr (hf : Continuous f)
  (h' : ∀ x, f x = g x) : Continuous g`; dot notation `hf.congr` does not resolve (the first
  explicit argument is not the `Continuous` one) and reports "Function expected at …".
* `Continuous.intervalIntegrable (hu : Continuous u) (a b : ℝ) : IntervalIntegrable u μ a b` — the
  endpoints are explicit, the measure is implicit.  Calling it without `a b` leaves a Pi type and a
  stuck `?μ`.
* `a ^ 1` is **not** definitionally `a` here (`Monoid.npow` unfolds to `a * 1`), so matching a
  `k = 1` instance of `centeredContinuous_horizSeg_phi_pole` against a `/(s − w)` goal needs
  `Continuous.congr … (fun x => by rw [pow_one])`, not `exact`.
* `Ne` direction matters: the repo's pole hypotheses are `ρ.im ≠ h` while
  `centeredContinuous_horizSeg_phi_pole` wants `h ≠ w.im`; use `.symm`.
* `ring` fails on goals whose atoms contain division (`… / (s − w) ^ 2`); `rw` of the layer
  identity followed by `simp only [Pi.add_apply]` is what closes them, and in two of the three
  layers even that was unnecessary (the `rw` alone closed the goal, so the extra tactic then failed
  with "No goals to be solved").
* `zetaTruncRadius` unfolds with `have htr : zetaTruncRadius = (20 : ℝ) := rfl` ✓, and
  `paperHorizHeight N` unfolds under `show`/`exact` (defeq) but not under `rw`.

### Verification

* `lake build` → `Build completed successfully (8801 jobs)`, `BUILD_EXIT=0`, `: error` 0,
  `declaration uses 'sorry'` 0.
* `lake env lean Goldbach/PerronTypeIReduction.lean` → `PTI_EXIT=0`, 0 errors.
* `lake env lean Check.lean` → `CHECK_EXIT=0`, 0 errors, `sorryAx` 0; the four new
  `#print axioms` lines all read exactly `[propext, Classical.choice, Quot.sound]`.
* Probe `~/tmp/Check_hh3.lean`: 0 errors / 0 warnings after 7 iterations (16 → 10 → 4 → 3 → 1 → 0).
* `git show --stat 530030d`: 169 insertions, 0 deletions; new region 11865–12034 has 0 `sorry`.
  Untracked files remain exactly the four agreed ones.

### Axiom discipline

`Vmin_31_perron_axiom` (`Chapter19_ZeroResidual.lean:644`), `Cmin_o_of_N` (`:649`),
`Vmin_11_o_of_NL`, `Vmin_21_o_of_NL`, `pnt_effective`, `siegel_walfisz`,
`vinogradov_korobov_L_bound`, `smoothLayer_o` and `opaque constC0` untouched; no new `axiom` or
`opaque` declaration; nothing weakened or deleted.

### Next

* Model half: transport the `0 → 2` decay/tendsto chain of `PerronCenteredHorizontal`
  (`:1484/:1551/:1637/:1709/:1727`) to the sides `3 ↔ 2 + perronEps N / 2`, respecting both the
  orientation caveat (§2gg4) and the growing `(4N)^{b−1}·∑|κ|` factor, and feed
  `perronModelPaperHoriz_o_of_bound`.
* Difference half: bound `(D31 − tildeD31) · Φ` on the same sides via
  `centeredTildeD31_perron_error_identity` (§2abb); this is the factor the paper calls the
  truncation error and it is where `vinogradov_korobov_L_bound` must enter.
* §2gg2's `centeredPaperHoriz_o_of_at_of_tails` still allows choosing a different height, which
  would change the `1/|h|` loss; combine with the above if the `N^4` height is too weak.

---

## §2gg6 — the model half of gap B is unconditional (commit `1acd4e3`)

§2gg4 reduced gap B (`centeredPaperHoriz_o`) to two named asymptotics,
`perronModelPaperHoriz_o` and `perronDiffPaperHoriz_o`, and §2gg5 removed the
integrability bookkeeping at the paper heights.  This section discharges the model
half outright.  Region `12035–12268` of `Goldbach/PerronTypeIReduction.lean`.

### Delivered

| Declaration | Line | Content |
| --- | --- | --- |
| `paperHorizModelEstimate` | 12052 | `2 · (12288 · cH) · paramP N · N^(2:ℝ) · (logN N)² / paperHorizHeight N` |
| `paperHorizModelEstimate_nonneg` | 12056 | `0 ≤` that sequence |
| `paperHorizModelSeg_bound` | 12071 | the short side `3 ↔ 2 + perronEps N / 2` obeys the model bound |
| `paperHorizModelBounds_eventually` | 12158 | both sides `± paperHorizHeight N` obey it, eventually |
| `paperHorizModelEstimate_tendsto` | 12196 | `‖1/2πi‖ · 2|estimate| / (N / logN N) → 0` |
| `paperHorizModel_o` | 12261 | **`perronModelPaperHoriz_o`, unconditionally** |
| `centeredPaperHoriz_o_of_diff_o` | 12266 | `perronDiffPaperHoriz_o → centeredPaperHoriz_o` |

Key step: `centeredHorizontal_bound_of_height_general` only controls segments starting at
`0`, so the side `3 ↔ 2 + perronEps N / 2` is written as
`horizSeg f h 0 3 − horizSeg f h 0 (2 + perronEps N / 2)` (`integral_add_adjacent_intervals`
takes no endpoint-order hypothesis), and a single height bound with `b = 3` covers both pieces
because `2 < 2 + perronEps N / 2 ≤ 3` (`eventually_perronEps_pos`, `eventually_perronEps_lt_one`).
The monotone transport `hcore` then replaces `N^(b−1)` by `N^(2:ℝ)`, and the height
`|h| = paperHorizHeight N = N^(4 + perronEps N)` absorbs that quadratic growth completely:
`N^(2:ℝ) / paperHorizHeight N ≤ 1` (`Real.rpow_le_rpow_of_exponent_le`), which leaves
`paramP N · (logN N)⁴ / N → 0` (`tendsto_paramP_log4_div_N`).

### What is not claimed

* Nothing here bounds `D31 − tildeD31`.  `paperHorizModel_o` is the meromorphic *model*
  `tildeD31 · Φ` only; gap B is *not* closed — it is now exactly `perronDiffPaperHoriz_o`
  (`centeredPaperHoriz_o_of_diff_o : 12266` is the remaining one-step reduction).
* The `12288 · centeredHorizontalAsymConst` constant is inherited from
  `centeredHorizontal_bound_of_height_general`; it is an absolute constant only because the
  pole-avoidance and coefficient hypotheses (`hc1`, `hc2`, `hc4`) are supplied by
  `horizontal_coeff_bound_eventually`, which is itself an `eventually` statement about the
  `constC0`/`constC3` opacities.  No numeric value is claimed for `constC0`.
* Coarsening the height would break the argument.  Using the §2gg3-style bound
  `centeredHorizontal_bound_of_height : 609`, which only assumes `|h| ≥ N · logN N`, leaves
  `N²·(logN)²/(N·logN) = N·logN → ∞`; the `1/|h|` gain must be spent against the *full*
  `N^(4+ε)`, not against `N logN`.  This is a negative fact about the route, recorded because
  the earlier sections used the coarser form.
* `paperHorizHeight 0 = 0` is still a genuine degeneracy (no `N ≥ 1` guard inside the def); it
  is masked because every use sits under `∀ᶠ … in atTop` or under `3 ≤ N`.
* The orientation of §2gg4's side is reversed (`3 → 2 + perronEps N / 2`, since
  `2 + perronEps N / 2 < 3`).  `paperHorizModelSeg_bound` normalises it with
  `intervalIntegral.integral_symm` plus `norm_neg`; no absolute-value sloppiness remains, but
  the sign convention is why `hsplit`/`hsymm` appear as separate steps.

### Snapshot facts learned this round

* `set x : T := val with hx` emits `hx : x = val` **and** already folds `val` into `x` in the
  goal, so a later `rw [← hx]` fails with "Did not find an occurrence of the pattern".  Prove
  own `have`s by expanding forward (`rw [hx]` then `ring`), never by rewriting backward.
* `div_le_one (hTpos)` works (`rw [hX, div_le_one hTpos]`); `div_le_iff` is unknown in this
  snapshot and `div_le_iff₀` needs the positivity argument explicitly.
* `le_mul_of_one_le_left (hb : 0 ≤ b) (hc : 1 ≤ c) : b ≤ c * b` multiplies on the **left**;
  for `Y³ ≤ Y³ · Y` the right-handed `le_mul_of_one_le_right` is required.
* `simp only [intervalIntegral.integral_symm]` loops ("Possibly looping simp theorem" +
  maximum recursion depth); `rw [intervalIntegral.integral_symm]` is fine.
* `horizSeg` is `ℂ`-valued, so `linarith` cannot derive `B = C − A` from `A + B = C`; use
  `eq_sub_of_add_eq` after putting the summands in the right order (`rw [add_comm, hadd]`).
* `(N : ℝ) ^ (3 - 1)` can take a `ℕ` exponent (nat power, not defeq to `rpow`); write
  `(N : ℝ) ^ ((3 : ℝ) - 1)`.
* `Filter.Tendsto.trans_eq` does not exist in this snapshot.  `convert
  tendsto_paramP_log4_div_N.const_mul c using 1` is the workable shape, with the function
  equality closed by `exact funext fun _ => rfl` (a `logN N` vs `Real.log ↑x` delta that
  `convert` will not accept) and the target by `rw [mul_zero]`.  `simpa only [mul_zero]` and
  plain `simpa` both fail because simp normalises `‖1/(2πi)‖` to `|Real.pi|⁻¹ * 2⁻¹`.
* `positivity` cannot prove `0 ≤ paperHorizModelEstimate N` (noncomputable defs); an explicit
  `div_nonneg`/`mul_nonneg` chain with `Real.rpow_nonneg (by positivity) _` and
  `show 0 ≤ (N : ℝ) ^ (4 + perronEps N)` is needed.
* `(two_mul E).symm.le : E + E ≤ 2 * E` is more robust than a `ring`/`linarith` combination.
* Naming collision: `perronModelPaperHoriz_o` is a `Prop` **def** from §2gg4, so the new theorem
  proving it must be called something else (`paperHorizModel_o`).  A probe inside
  `namespace T31` compiles either way — rename before merging.

### Verification

* Probe `~/tmp/Check_hh4.lean` → `REAL_EXIT=0`, 0 errors, 0 warnings after 8 iterations
  (16 → 7 → 5 → 8 → 1 → 2 → 0 errors).
* `lake env lean Goldbach/PerronTypeIReduction.lean` → `PTI_EXIT=0`, `error:` 0,
  `declaration uses 'sorry'` 0.
* `lake build` → `BUILD_EXIT=0`, `Build completed successfully (8801 jobs)`, `error:` 0,
  `declaration uses 'sorry'` 0 (the two bare `error` grep hits are declaration names
  `sharp_error_o`/`sharp_error_tendsto…` in `Chapter12m_FejerGcd.lean`).
* `lake env lean Check.lean` → `CHECK_EXIT=0`, `error:` 0, `sorryAx` 0.  New `#print axioms`:
  `paperHorizModelSeg_bound` and `paperHorizModelEstimate_tendsto` are exactly
  `[propext, Classical.choice, Quot.sound]`; `paperHorizModelBounds_eventually`,
  `paperHorizModel_o` and `centeredPaperHoriz_o_of_diff_o` additionally carry `pnt_effective`,
  inherited through `horizontal_height_eventually` — an axiom the audit keeps on purpose.
* New region `12035–12268`: 0 `sorry`; repo-wide `sorry` count unchanged at 0 real occurrences
  (the 2 grep hits are docstring text at `:10835` and `:11081`); `axiom`/`opaque` declarations
  still 21.

### Axiom discipline

`Vmin_31_perron_axiom` (`Chapter19_ZeroResidual.lean:644`), `Cmin_o_of_N` (`:649`),
`Vmin_11_o_of_NL`, `Vmin_21_o_of_NL`, `pnt_effective`, `siegel_walfisz`,
`vinogradov_korobov_L_bound`, `smoothLayer_o` (`:1927`) and `opaque constC0`
(`Chapter18_PoleCancellation.lean:56`) untouched; no new `axiom` or `opaque`; no statement
deleted or weakened.  `perronModelPaperHoriz_o` went from "assumption of
`centeredPaperHoriz_o_of_model_and_diff_o`" to a proved theorem, which is a strengthening.

### Next

* Difference half `perronDiffPaperHoriz_o`: bound `(D31 − tildeD31) · Φ` on the same sides via
  `centeredTildeD31_perron_error_identity` (§2abb) and
  `centeredTildeD31_perron_error_identity_paper_eventually`; this is where
  `vinogradov_korobov_L_bound` must enter, and it is the only thing left before
  `centeredPaperHoriz_o`.
* Then reconnect through `Vmin_31_perron_of_errorPaperVert` to attack
  `Vmin_31_perron_axiom` itself.
* `constC0 = 0` wiring (`:2932/:2971/:10422`) is still blocked by `opaque constC0`.

---

## §2gg7 — the discrepancy half of gap B, as one pointwise sup (commit `fb33b2d`)

Region `12269–12461` of `Goldbach/PerronTypeIReduction.lean` (file 12268 → 12461 lines).

### Delivered

| Declaration | Line | Content |
| --- | --- | --- |
| `paperHorizDiff_side` | 12291 | pointwise sup of `(D31 − tildeD31)·ΦExt` on both paper heights |
| `paperHorizDiff_sup` | 12297 | one sequence works at every index |
| `paperHorizDiffEstimate` | 12300 | `‖(2πi)⁻¹‖ · 2 · \|E N\| · \|perronEps N / 2 − 1\|` |
| `perronDiffPaperHoriz_sup_o` | 12305 | the obligation: `‖(2πi)⁻¹‖ · 2\|E N\| = o(N / logN N)` |
| `paperHorizDiffEstimate_nonneg` | 12309 | non-negativity (no `positivity`) |
| `paperHoriz_len_le_one` | 12317 | `0 ≤ ε ≤ 2 ⇒ \|ε/2 − 1\| ≤ 1` |
| `paperHorizDiffEstimate_le` | 12322 | the length factor is harmless |
| `paperHorizDiffEstimate_bound` | 12338 | `‖paperHorizPairDiff N T₁ T₂‖ ≤ paperHorizDiffEstimate E N` |
| `perronDiffPaperHoriz_o_of_sup` | 12387 | sup + `o(N / logN N)` ⟹ `perronDiffPaperHoriz_o` |
| `centeredPaperHoriz_o_of_diff_sup` | 12411 | sup ⟹ **all of gap B** (composes `paperHorizModel_o`) |
| `paperHorizDiff_side_of_D31_le` | 12424 | the weight `ΦExt` can be stripped off |

### What is not claimed

* Nothing proves `paperHorizDiff_sup`.  It is a new *sufficient* condition, like §2ee2's
  `centeredPaperHoriz_sup`; gap B remains open.
* A full sweep of the repository this round (all `Goldbach/*.lean`) found **no pointwise bound
  on `D31 − tildeD31` whatsoever**.  Every occurrence is a contour identity
  (`PerronCenteredContour.lean:1798 centeredD31_sub_tildeD31_residue`,
  `PerronTypeIReduction.lean:8382`), a hypothesis
  (`centeredPaperHoriz_side_decay_of_model_and_diff : 11622`'s `h2`), or mere continuity
  (`paperHorizDiffContinuous : 11952`).
* The obstruction is quantitative and worth stating exactly.  The only horizontal bound for the
  `D31` side is
  `D31_centeredCoeffWeightedPhi_horizSeg_norm_le_high_line_abs`
  (`PerronCoefficientWeightedResidue.lean:822`), which gives
  `864 · paramP N · N^(b+3) · log(N+1) · (1+log(N+1))² · (y−x) / |T|` with `b ≤ 3`, i.e. `N⁶`.
  Against `|T| = paperHorizHeight N = N^(4 + perronEps N)` and the target `N / logN N` the ratio is
  `paramP N · N^(1 − perronEps N) · log⁴ N → ∞`: the paper height is short by ≈ `N⁴`.  Importing
  that lemma therefore cannot close the discrepancy half at the §2gg4 height.
* `vinogradov_korobov_L_bound` is *not* the missing input for this half either.  It is used in
  exactly two places in the whole repository (`Chapter9b_CharAbel.lean:122`,
  `Chapter9g_CleanVK.lean:200`), neither of which touches `D31 − tildeD31`; and since
  `tildeD31` is a partial-fraction ansatz over the *finite* box `zetaZeros` plus the four
  `opaque` constants — not a truncated Euler product — there is no zeta-truncation error to
  estimate.  `PerronTypeIReduction.lean:11706` already says the finiteness of `zetaTruncRadius = 20`
  is what makes pole avoidance automatic.
* Deliberate decision, not an oversight: no new `import` was added.
  `PerronTypeIReduction` does not transitively import `PerronCoefficientWeightedResidue`
  (that module is reached only from `Main.lean → PerronCoefficientLeft`), so the `N⁶` lemma is not
  even in scope.  Wiring it in would buy nothing per the previous bullet, and
  `centeredCoeffWeightedPhi_eq` (`PerronCoefficientWeightedResidue.lean:68`) is on record as the
  bridge if it is ever needed.
* `paperHorizDiff_side_of_D31_le` hides a real cost: stripping `ΦExt` multiplies the obligation by
  the strip factor `4 · (4N)² · ∑ |κ N k|` (which grows like `N² · P · L`), and it needs
  `2 ≤ N` and `perronEps N ≤ 2`.  Any `D`-bound fed into it must beat `N / logN N` by that factor.

### Snapshot facts learned this round

* `Filter.eventually_of_forall` does **not** exist in this snapshot; write
  `Filter.eventually_atTop.mpr ⟨0, fun N _ => h N⟩` instead.
* A `calc` whose first line has LHS `‖<noncomputable def> …‖` fails with "Function expected at
  `norm_mul_le ?m ?m`" — the unifier will not unfold a def through `_` when the pattern is
  `‖?a * ?b‖`.  Fix: issue `show` with the delta+beta-unfolded target before the `calc`.
* `rw [h]` where `h : a ≤ b` → "Invalid rewrite argument: Expected an equality or iff proof".
  Chain with `.trans` and `le_of_eq` instead.
* `Set.mem_uIcc` is not a simp lemma ("`simp` made no progress").  Obtain the endpoint bound by
  defeq: `have h' : x ∈ Set.Icc (min a b) (max a b) := hx`, then `rw [max_eq_left (by linarith)] at h'`.
* `hphi.le` on a `‖·‖ ≤ B` hypothesis → "Invalid field `Real.le.le`"; supply the non-negativity
  proof explicitly (`mul_le_mul_of_nonneg_left hphi hD0`).
* `((x : ℂ) + h * I).re = x` closes with plain `by simp` (repo idiom,
  `PerronCenteredHorizontal.lean:24`); feed it as `(by rw [hre]; exact hx3)`.
* `positivity` cannot handle the strip factor's `rpow`; `Real.rpow_nonneg (by positivity) _` works.
* `mul_nonneg` nesting must follow the term's actual association (`(4 * A) * B`, not `4 * (A * B)`),
  otherwise the `0 ≤ 4` proof lands on the wrong goal ("0 ≤ 4 * (4 * ↑N) ^ (3 − 1)" mismatch).
* Writing a Markdown heredoc with `<<EOF` (unquoted) makes every `` `…` `` span a command
  substitution: the first draft of this section lost its inline code.  Use `<<'EOF'` plus a
  `python3` patch for text containing backticks.

### Verification

* Probe `~/tmp/Check_hh5.lean`: 7 iterations, errors 5 → 1 → 1 → 0 → 4 → 2 → 0; final
  `REAL_EXIT=0` and no Lean message mentioning the probe file (0 warnings of its own).
* `lake env lean Goldbach/PerronTypeIReduction.lean` → `PTI_EXIT=0`, `error:` 0,
  `declaration uses 'sorry'` 0.
* `lake build` → `BUILD_EXIT=0`, "Build completed successfully (8801 jobs)", `error:` 0,
  `declaration uses 'sorry'` 0.
* `lake env lean Check.lean` → `CHECK_EXIT=0`, `error:` 0, `sorryAx` 0.  New `#print axioms`:
  `paperHorizDiffEstimate_bound`, `paperHorizDiff_side_of_D31_le`, `perronDiffPaperHoriz_o_of_sup`
  are exactly `[propext, Classical.choice, Quot.sound]`; `centeredPaperHoriz_o_of_diff_sup`
  additionally carries `pnt_effective`, inherited through §2gg6's `paperHorizModel_o` (via
  `horizontal_height_eventually`) — a kept axiom.
* New region `12269–12461`: 0 `sorry`.  Repo-wide `axiom`/`opaque` count still 21;
  `Vmin_31_perron_axiom` still referenced by 8 files.

### Axiom discipline

`Vmin_31_perron_axiom` (`Chapter19_ZeroResidual.lean:644`), `Cmin_o_of_N` (`:649`),
`Vmin_11_o_of_NL` / `Vmin_21_o_of_NL`, `pnt_effective`, `siegel_walfisz`,
`vinogradov_korobov_L_bound`, `smoothLayer_o` (`:1927`) and `opaque constC0` untouched; no new
`axiom`/`opaque`, no statement deleted or weakened.  `perronDiffPaperHoriz_o` keeps its exact §2gg4
statement — §2gg7 only adds a sufficient condition above it.

### Next

* The discrepancy half needs a *new* complex-analytic input: a horizontal `D31` bound with genuine
  `1/|T|` decay beyond `N⁶`, i.e. the oscillation (moment) structure the paper uses in Prop 18.4b /
  Lemma 18.7a rather than the triangle bound `D31_norm_le_of_zero_le_re` (`:548`).  In the repo's
  vocabulary that is exactly the arithmetic gap `smoothLayer_o` (§2bb), so the two halves of
  `Vmin_31_perron_axiom` and gap B meet there.
* Alternative: raise the rectangle.  §2gg2's `centeredPaperHoriz_o_of_at_of_tails` permits a
  different height; `N^(8 + ε)` would absorb `N⁶` and leave `tendsto_paramP_log4_div_N`, but §2abb's
  contour identities are instantiated at `N^(4 + perronEps N)` and the vertical sides would have to
  be re-estimated at the new height.
* `constC0 = 0` wiring (`:2932/:2971/:10422`) remains blocked by `opaque constC0`.

### Interim §2gg7.5 (no Lean change this round): dictionary check against Appendix B.3, and where the `1/|t|` decay actually lives

Before opening §2gg8 we re-read the paper and matched it against the definitions, because §2gg7's
`N^4` height gap looked like an arithmetic obstruction. It is not; it is an artefact of which bound we
feed the machinery.

Paper, Appendix B.3 (`Goldbach.txt:3669-3673`): `c = 2 + eps'`, `T = N^{1+eps}`, and the horizontal
segments `s = c \pm it` (`t >= T`) are bounded by `|M^s / s| \ll M^c / t` -- "contributing
`\ll (M^c / T) \sum_n |a_n| n^{-c}`". Then the application line (`Goldbach.txt:3681-3685`) is
`(N^c P L^2)/T \ll N^{eps' - eps} P L^2 = o(N / L^2)`, i.e. **the whole horizontal-side saving is the
`1/t` of the Perron kernel**, and the paper only needs the crude absolute-convergence size
`\sum_n |a_n| n^{-c} \ll N^{1+eps''}` for `|a_n| = |c_n^{(3,1)}| \ll N log^2 N`.

Repository side, the decay is present in the definitions and absent from the bounds we use:

- `centeredResiduePhiExt N s = \sum_k kappa N k * dslope (fun z => perronNum (N+k+1/2) z - perronNum (N+k-1/2) z) 0 s`
  ([Goldbach/PerronCenteredEstimate.lean:450-455](file:///home/zhoujifeng/code/goldbach/QINZT-mathematica-OPEN-source-/Goldbach/PerronCenteredEstimate.lean#L450)).
  Mathlib's `dslope f c z = (f z - f c) / (z - c)`, so at `c = 0` this **is** a division by `s` -- the
  analytic content of the paper's `1/s`, folded into the kernel rather than carried as a separate factor.
  `perronNum y s = exp (s * log y)` ([Goldbach/PerronContour.lean:26](file:///home/zhoujifeng/code/goldbach/QINZT-mathematica-OPEN-source-/Goldbach/PerronContour.lean#L26)) has no `1/s` of its own, confirming the kernel `1/s` lives in the `dslope`.
- The bound we actually feed §2gg7, `centeredResiduePhiExt_norm_le_strip`
  ([Goldbach/PerronCenteredEstimate.lean:583](file:///home/zhoujifeng/code/goldbach/QINZT-mathematica-OPEN-source-/Goldbach/PerronCenteredEstimate.lean#L583)),
  is `\|\Phi N s\| \le 4 (4N)^{b-1} \sum |kappa N k|` for `s.re <= b` -- uniform in `s.im`, so it throws
  the `1/|s|` away. That is the only reason our estimate ends up comparing `N^6` (from
  `D31_centeredCoeffWeightedPhi_horizSeg_norm_le_high_line_abs`,
  [Goldbach/PerronCoefficientWeightedResidue.lean:822](file:///home/zhoujifeng/code/goldbach/QINZT-mathematica-OPEN-source-/Goldbach/PerronCoefficientWeightedResidue.lean#L822),
  whose `N^{b+3}` already contains a decay-free kernel bound) against `N^{4+eps}` instead of against
  `N^{1+eps}`, and why §2gg7 read as a `N^4` loss.

Concrete §2gg8 plan, fully analytic and axiom-free, mirroring the paper's line by line:

1. `centeredResiduePhiExt_norm_le_strip_decay`: for `s.re <= b`, `1 <= |s.im|`,
   `\|\Phi N s\| \le C (4N)^{b-1} (\sum |kappa N k|) / |s.im|`, proved from
   `\|dslope f 0 s\| = \|f s - f 1\| / \|s\|`-style estimates plus `\|perronNum y (x + it)\| = y^x`
   (`perronNum` is an exponential, so its modulus is independent of `t` -- the numerator stays `\ll (4N)^{b-1}`).
2. A crude absolute-convergence bound for the discrepancy along the paper heights,
   `\|D31 N s - tildeD31 N s\| \le B N` on `Set.uIcc 2 3`-type strips: the `D31` half is `\sum |c_n^{(3,1)}| n^{-c}`
   (Corollary 17.2 shape, `\ll N^{1+eps''}`) and the `tildeD31` half is the zero-box ansatz evaluated at
   distance `\ge 1` from its finitely many poles, so both are polynomial and neither needs a new axiom.
3. Feed (1)+(2) into §2gg7's `paperHorizDiff_side_of_D31_le` with `D = B N`, and into
   `perronDiffPaperHoriz_o_of_sup`: with `E N ~ N^{b-1} \cdot N \cdot \sum|kappa| / N^{4+eps}` the
   quotient by `N / logN N` is `N^{eps'' - eps} (\sum|kappa|) logN N / N`, which is the paper's (B.1)
   `o(N/L^2)` statement in our normalisation.

Nothing was proved in this interim round: no Lean declaration was added, `lake build` was not re-run, and
the tree is byte-identical to commit `c4a8cdb` apart from this file. `perronDiffPaperHoriz_o` and
`Vmin_31_perron_axiom` are unchanged. The value of the round is negative-and-positive bookkeeping: the
`N^4` obstruction recorded in §2gg7 is a bound-selection artefact, and the decaying `\Phi` bound (step 1)
is the single lemma to write next.

### §2gg8 (committed): the `1/T` was in the kernel all along — gap B now closes from a decay-free discrepancy sup

Region `Goldbach/PerronTypeIReduction.lean:12462-12690` (file `12461 → 12690` lines), 7 declarations,
following the §2gg7.5 dictionary check above.

| declaration | what it gives |
|---|---|
| `centeredResiduePhiExt_norm_mul_norm_le_strip` | `‖Φ N s‖ * ‖s‖ ≤ 2 (4N)^b ∑ |κ N k|` — unconditional, the paper's `M^c/t` |
| `paperHorizDiff_side_of_D31_le_decay` | crude sup `D` on the two paper heights ⟹ `paperHorizDiff_side N (D · 2(4N)^3 ∑|κ| / T)` |
| `paperHorizDiffDecayEstimate` / `paperHorizDiff_crude_side` / `perronDiffPaperHoriz_decay_sup_o` | the decay sequence, the decay-free input, its asymptotic |
| `perronDiffPaperHoriz_o_of_crude_sup` / `centeredPaperHoriz_o_of_diff_crude_sup` | ⟹ `perronDiffPaperHoriz_o` ⟹ `centeredPaperHoriz_o` |

Why the lemma is true in this shape (the mathematical content, not a bookkeeping win):
`centeredResiduePhiExt N s = ∑ k, κ N k * dslope (fun z => perronNum (N+k+1/2) z - perronNum (N+k-1/2) z) 0 s`,
`dslope f 0 s = slope f 0 s = (s - 0)⁻¹ • (f s -ᵥ f 0)` for `s ≠ 0` (`dslope_of_ne`), and
`f 0 = perronNum _ 0 - perronNum _ 0 = 0` (`perronNum_zero` is `@[simp]`).  The numerator is then
`‖perronNum a s - perronNum b s‖ ≤ a^s.re + b^s.re` by `perronNum_norm_eq_rpow`
(`Goldbach/PerronContour.lean:1980`) — the imaginary part is norm-free — and for `k ∈ Icc (2-N) N`
the bases satisfy `1 ≤ N+k±1/2 ≤ 4N`, giving `≤ 2 (4N)^b`.  The `s.re < 0` case is carried by
`a^s.re ≤ a^0 = 1 ≤ (4N)^b`, so no `s.re ≤ 1` branch is needed (contrast
`centeredResiduePhiExt_norm_le_strip`, which splits on it).  `s = 0` is the trivial branch, which is why
the statement has no hypothesis.

Then along the paper heights `‖(x : ℂ) + h * I‖ ≥ |h| = paperHorizHeight N` (`Complex.abs_im_le_norm`),
so the quotient `K / ‖s‖ ≤ K / T` with `T = N^(4 + perronEps N)`.  Feeding §2gg7's
`perronDiffPaperHoriz_o_of_sup` gives gap B from the two hypotheses
`paperHorizDiff_crude_side` (a polynomial bound on `‖D31 - tildeD31‖` alone) and
`perronDiffPaperHoriz_decay_sup_o`.

Comparison with §2gg7: there the strip bound `4 (4N)^{b-1} ∑|κ|` had to beat `N / logN N` outright, so
`‖D31 - tildeD31‖` had to be `o(N^{1-…})` — impossible for any polynomial discrepancy, hence the
recorded `N^4` wall.  Here the same crude `D` is divided by `T`, so any `D N = N^{O(1)}` with
`D N · N^2 ∑|κ| = o(N^{5 - …})` suffices, which is the shape the arithmetic supplies.  The remaining
work is now genuinely the two inputs: the pointwise discrepancy bound (needs the `D31` absolute-
convergence bound `∑ |c_n^{(3,1)}| n^{-c} ≪ N^{1+ε''}` plus the zero-box size of `tildeD31`), and the
asymptotic of the sequence.  Neither touches `Vmin_31_perron_axiom`.

Gates for this stage: probe `~/tmp/Check_ii1.lean` `PROBE_EXIT=0 err=0` (5 iterations: 13 → 6 → 1 → 1 → 0
errors); single-file `lake env lean Goldbach/PerronTypeIReduction.lean` `PTI_EXIT=0 err=0 sorry=0`;
`lake build` `BUILD_EXIT=0`, "Build completed successfully (8801 jobs)", `error:`=0,
`declaration uses 'sorry'`=0; `Check.lean` `CHECK_EXIT=0 err=0 sorryAx=0`.
`#print axioms`: `centeredResiduePhiExt_norm_mul_norm_le_strip`,
`paperHorizDiff_side_of_D31_le_decay`, `perronDiffPaperHoriz_o_of_crude_sup` =
`[propext, Classical.choice, Quot.sound]`; `centeredPaperHoriz_o_of_diff_crude_sup` adds
`pnt_effective` (only through §2gg6's `paperHorizModel_o`).

Lean facts learned this round (reusable):
- `dslope` cannot be unfolded by name (`dslope_eq` does not exist here); use
  `rw [dslope_of_ne _ hs0]` then `unfold slope`, which introduces `-ᵥ` (vsub) — plain `simp` normalises
  `a -ᵥ 0` and `s - 0`, while `simp only [sub_zero, smul_eq_mul, ...]` does **not** touch `-ᵥ`, and
  `abel`/`abel_nf` "made no progress" on `f s -ᵥ 0 = f s`.  Finish with `simp` then
  `simp only [div_eq_mul_inv, mul_comm]`.
- `div_mul_cancel₀` exists; `norm_ne_zero_iff.mpr hs0` gives `‖s‖ ≠ 0`.
- `inv_le_inv₀` is an **iff** in this snapshot (`0 < a → 0 < b → (a⁻¹ ≤ b⁻¹ ↔ b ≤ a)`), so use
  `(inv_le_inv₀ hspos hHp).mpr hnorm`.  `le_div_iff₀` works as `0 < c → (a ≤ b / c ↔ a * c ≤ b)`.
- `Complex.abs_im_le_norm` (not `Complex.abs_im_le_abs`) is the `|z.im| ≤ ‖z‖` name here; the goal
  `|h| ≤ ‖(x : ℂ) + h * I‖` closes with `have := Complex.abs_im_le_norm _; simpa`.
- `paperHorizHeight_pos` has shape `3 ≤ N → 0 < paperHorizHeight N`, so at `hN : 2 ≤ N` it is
  unusable; prove positivity directly with `Real.rpow_pos_of_pos` after `unfold paperHorizHeight`.
- `Finset.mem_Icc.mp` on `Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)` yields `Int.subNatNat 2 N ≤ k`,
  which `exact_mod_cast` will not cast; go through `omega` on the integers first
  (`(2 : ℤ) ≤ (N : ℤ) + k`) and cast that.
- `Real.rpow_le_one_of_nonpos` does not exist; for base `≥ 1` and exponent `≤ 0` use
  `Real.rpow_le_rpow_of_exponent_le (h : 1 ≤ a) (hyz : t ≤ 0)` plus `Real.rpow_zero a`.
- `Real.rpow_le_rpow_of_exponent_le` takes the exponent comparison only (`1 ≤ base` is the first
  explicit argument): passing `(by linarith : 0 ≤ b)` for `s.re ≤ b` fails with a type mismatch.
- A `have : X = Y := by ring` followed by `.trans this.le` works where the ascription
  `(by ring : X ≤ Y)` fails (`ring` cannot prove inequalities).

Next: the two remaining inputs.  `D31 N s` on `Set.uIcc 2 3` should be bounded by the absolute-
convergence sum `∑ n, |c_n^{(3,1)}| n^{-x}` — the repo has the coefficient bound
`|c_n^{(3,1)}| ≪ N log²N`-type in Chapter 17, and this is a `simp`-level Dirichlet-series estimate — while
`tildeD31 N s` is a partial-fraction ansatz over the finite box `zetaZeros`
(`Goldbach/Chapter18_PoleCancellation.lean:68`), so its size on the paper strip is a finite sum of
`1 / |s - ρ|` terms with `|s - ρ| ≥ 1`.  Both are analytic and would discharge
`paperHorizDiff_crude_side` outright, at which point only `perronDiffPaperHoriz_decay_sup_o` remains.

### Handoff at §2gg8 (parked, nothing in flight): the exact shape of the two remaining §2gg9 inputs

Working tree is clean at `cff44d7`; only the four agreed untracked files exist
(`Chapter12n_VminMajor.lean.bak`, `Check.lean`, `Goldbach/_frag2.lean`, `Goldbach/_frag_remainder.lean`).
No Lean change is pending, no partial merge, `lake build` green, 21 axiom/opaque declarations intact,
`Vmin_31_perron_axiom` untouched.  This section records what was verified *for* §2gg9 so the next
session can write the probe immediately.

**Input 1 — `D31` is a finite double sum, so the crude bound is elementary.**
`Goldbach/Chapter16_LaplaceMellin.lean:71-73`:
`D31 N s = ∑ p ∈ (Icc 1 N).product (Icc 1 N), (vaughanLambda3 N p.1 : ℂ) * rhoWeight N p.2 * ((p.1 + p.2 : ℕ) : ℂ) ^ (-s)`.
Hence for `0 ≤ s.re` (our paper strip has `s.re ∈ [2,3]`):
`‖((m : ℕ) : ℂ) ^ (-s)‖ = (m : ℝ) ^ (-s.re) ≤ 1` because `m = p.1 + p.2 ≥ 2` and `-s.re ≤ 0`, so
`‖D31 N s‖ ≤ (∑ p ∈ Icc 1 N, |vaughanLambda3 N p|) * (∑ q ∈ Icc 1 N, |rhoWeight N q|)` — obtainable with
`norm_sum_le`, `Finset.sum_mul`, `norm_mul`, and `Real.rpow_le_rpow_of_exponent_neg`-style reasoning on
`Complex.cpow_neg`/`norm_cpow_eq_rpow_re_of_pos` (the same identity the repo already uses at
`Goldbach/PerronCenteredEstimate.lean:556`).  No axiom, no density input, no zero information needed.

**Input 2 — `tildeD31` is a rational ansatz with six explicit terms.**
`Goldbach/Chapter18_PoleCancellation.lean:68-74`: the terms are
`A/(s-2)`, `A/(logN N · (s-2)²)`, `g0/(s-1)`, `constC3·A/(s-1)²`, `∑ ρ ∈ zetaZeros, (m_ρ/(logN N · ρ))/(s-1-ρ)`,
`∑ ρ ∈ zetaZeros, (-constC3·m_ρ)/(s-ρ)`, with `A = M1U (paramP N : ℂ)` and `m_ρ = zetaZeroMult ρ`.
On the paper heights `‖s - λ‖ ≥ ‖s‖ - |λ| ≥ paperHorizHeight N - 20 ≥ 1` for `N ≥ 2` (the box radius is
`zetaTruncRadius = 20`), so each reciprocal is `≤ 1` and
`‖tildeD31 N s‖ ≤ ‖A‖ * (1 + 1/logN N) + |g0| + |constC3|·‖A‖ + |zetaZeros|.card * (…)`
— the opaque constants `constC0`, `constC3`, `g0`, `zetaZeroMult` legitimately *appear in* the bound,
which is exactly why they can stay axioms: the decay of `1/‖s‖` in §2gg8's denominator does not require
their values.  (Careful: `logN N = 0` at `N = 0,1`, and `zetaZeros` may contain `ρ = 0`-adjacent points;
both need a guard or must be absorbed as `max`-terms — check `logN_pos` style lemmas before writing the bound.)

**Then the asymptotic.**  With `D N` as above, §2gg8's `perronDiffPaperHoriz_decay_sup_o` asks for
`D N · (4N)^3 · ∑|κ N| / N^(4 + perronEps N) = o(N / logN N)`, i.e. (up to the harmless `4^3`)
`D N · ∑|κ N| · logN N = o(N^{2 - perronEps N})`.  The paper's own budget makes this true with room to
spare (`|c_n^{(3,1)}| ≪ N log²N`, `∑_k |κ(k)| ≪ P L²`, `Corollary 17.2`), and the repo already has the
machinery that turns `paramP N * logN N^k / N → 0` (`tendsto_paramP_log4_div_N`, used by §2gg6's
`paperHorizModel_o`) — reuse it rather than re-deriving, and keep `perronEps N ≤ 2` from
`eventually_perronEps_lt_one`.

**Suggested stage boundaries for §2gg9** (each independently buildable, per the §2gg6/§2gg7 workflow):
1. probe `~/tmp/Check_jj1.lean`: `D31_norm_le_of_re_nonneg` (Input 1) — self-contained, ~40 lines.
2. `tildeD31_norm_le_box` (Input 2) — needs only `zetaZeros` finiteness and the box radius lemma; check
   which of `Goldbach/Chapter18_PoleCancellation.lean` bounds on `‖ρ‖` already exist before adding new ones.
3. `paperHorizDiff_crude_side_of…` combining 1+2 into `paperHorizDiff_crude_side`, then
   `centeredPaperHoriz_o_of_diff_crude_sup` discharges gap B **unconditionally** except for the single
   asymptotic in `perronDiffPaperHoriz_decay_sup_o`, which becomes step 4 (`tendsto` proof from
   `tendsto_paramP_log4_div_N`).

Steps 1–3 would be the first point where `centeredPaperHoriz_o` (§2aba's gap B, feeding
`Vmin_31_perron_stmt_of_centered`) is no longer an open obligation, which is the concrete way the
objective's "逐步消除 Vmin_31_perron_axiom" advances next.

### §2gg9 (partial, committed): `D31_norm_le_sum_pairAbs` — the first gap-B input proved outright

`Goldbach/PerronTypeIReduction.lean:12691-12739`.  `D31 N s` is a **finite** double sum
(`Chapter16_LaplaceMellin.lean:71-73`), and for `0 ≤ s.re`, `m ≥ 2`:
`‖((m : ℕ) : ℂ) ^ (-s)‖ = (m : ℝ) ^ (-s.re) ≤ (m : ℝ) ^ 0 = 1`
(`Complex.norm_cpow_eq_rpow_re_of_pos`, `Real.rpow_le_rpow_of_exponent_le`, `Real.rpow_zero`).  Hence
`‖D31 N s‖ ≤ ∑ p ∈ (Icc 1 N).product (Icc 1 N), ‖Λ₃ N p.1‖ * ‖rhoWeight N p.2‖` with no hypothesis on
zeros, on `paramP`, or on any opaque constant — the `∑_n |a_n| n^{-c}` of Appendix B.3's derivation
paragraph, now inside the proof.

Not delivered this stage: the factorisation `D31_norm_le_prod_sumAbs`.  `rw [Finset.sum_mul]` reaches
`∑ x, ‖Λ x‖ * ∑ y, ‖rho y‖`, but pulling the inner sum out needs `← Finset.mul_sum` **under a binder**
(plain `rw` cannot, and `simp only [← Finset.mul_sum, ← Finset.sum_product]` reported the argument
unused because `Finset.sum_product` has the opposite orientation here: the goal keeps
`{ val := s.val ×ˢ t.val, nodup := ⋯ }`, so `Finset.prod_eq_sum_product`-style rewriting must target
`Finset.product_eq`/`×ˢ`).  Next session: `simp only [Finset.sum_product, Finset.mul_sum,
Finset.sum_mul]` on the goal as an equality, or `Finset.sum_mul_sum`.  The file stays in
`~/tmp/Check_jj1_full.lean`.

Process note (why an earlier §2gg9 run was rolled back): the guarded chain appended
`#print axioms D31_norm_le_prod_sumAbs` to `Check.lean` for a declaration the downgrade had removed, so
`CHECK_EXIT=1` with `error: Unknown constant`; the guard restored PTI and nothing was committed.  The
retry repaired `Check.lean` first, then merged.  Lesson: any auto-appended `#print axioms` block must be
generated **after** the probe's final declaration list is known.

Gates at commit time: `lake build` `BUILD_EXIT=0`, "Build completed successfully (8801 jobs)",
`error:`=0, `declaration uses 'sorry'`=0; `Check.lean` `CHECK_EXIT=0`, `error:`=0, `sorryAx`=0,
`#print axioms D31_norm_le_sum_pairAbs` = `[propext, Classical.choice, Quot.sound]`.
Axiom/opaque count unchanged at 21; `Vmin_31_perron_axiom`, `smoothLayer_o`, `pnt_effective`,
`siegel_walfisz`, `vinogradov_korobov_L_bound`, `constC0`, `constC3`, `g0`, `zetaZeroMult`, `L3reg`
all still present and unweakened.

## §2gg9 (2) — `tildeD31` 在 paper 高度上的粗界（gap B 的第二个输入，已过门禁）

日期：2026-12-08。提交：`3e8d886`（代码，本地，未推送）。

### 做了什么

`PerronTypeIReduction.lean` 末尾新增 15 个声明（12739 → 12918 行）：

- `norm_add_le_six_sub`：六项三角不等式（含一个减项），供 `tildeD31` 的六项展开使用。
- `paperHorizHeight_ge_81 (N) (hN : 3 ≤ N) (heps : 0 < perronEps N) : 81 ≤ paperHorizHeight N`：
  `81 = 3^4 ≤ N^4 ≤ N^{4+perronEps N}`。这是 `paperHorizHeight_gt_trunc` 证明里同一条不等式的独立版本。
- `one_le_norm_sub_of_height {s c : ℂ} {H : ℝ} (hs : H ≤ ‖s‖) (hc : ‖c‖ + 1 ≤ H) : 1 ≤ ‖s - c‖`：
  反三角不等式，直接由 `norm_add_le (s - c) c` 加 `sub_add_cancel` 得到（仓库快照里没有形如
  `‖s‖ - ‖c‖ ≤ ‖s - c‖` 的现成引理名，只有 `abs_norm_sub_norm_le'` / `norm_sub_norm_le'`）。
- `zetaZeros_norm_le {ρ} (hρ : ρ ∈ zetaZeros) : ‖ρ‖ ≤ 24`：由仓库已有的 `zetaZeros_rect_mem`
  （`-1/2 < Re < 3`、`|Im| < 21`）与 `Complex.re_add_im` 得到。
- `one_le_sq_of_one_le`、`div_le_self_of_one_le`、`div_le_div_of_mul_ge`：三个初等实数引理，
  用来把“分母 ≥ 1”翻译成“除以它不放大”。
- `tildeD31_term1_le` … `tildeD31_term6_le`：`Chapter18_PoleCancellation.lean:68-74` 的六类项
  （`s-2`、`(logN)(s-2)^2`、`s-1`、`(s-1)^2`、`s-1-ρ`、`s-ρ`）逐项的范数上界。
- `tildeD31BoxBound (N : ℕ) : ℝ`：由 `‖M1U (paramP N)‖`、`‖constC0‖`、`‖constC3‖`、`‖g0‖`、
  `‖zetaZeroMult ρ‖` 与 `logN N`、`‖ρ‖` 组成的显式常数。
- `tildeD31_norm_le_box (N) (hN : 1 < N) (hH : 81 ≤ paperHorizHeight N) {s} (hs : paperHorizHeight N ≤ ‖s‖) :
  ‖tildeD31 N s‖ ≤ tildeD31BoxBound N`。

要点：`tildeD31` 的分母只有 `s-2`、`s-1`、`s-ρ`、`s-1-ρ` 四类；paper 高度上 `‖s‖ ≥ 81`，
而 `‖ρ‖ ≤ 24`、`‖1+ρ‖ ≤ 25`，所以每个分母 `≥ 1`。**这一步没有削弱也没有删除任何公理**：
`constC0`、`constC3`、`g0`、`zetaZeroMult` 仍是不透明的 `opaque`，它们只被当作非负实数出现在
`tildeD31BoxBound` 里。

### 门禁（提交前实测）

- 探针 `~/tmp/Check_kk2.lean`：`PROBE_EXIT=0`，`error:`=0。
- PTI 单文件 `lake env lean`：`PTI_EXIT=0`，`error:`=0；PTI 中 `sorry` 仍为 3 行，**全部是注释文字**
  （8943、10835、11081 行附近），无 `sorry` 证明。
- `lake build`：`BUILD_EXIT=0`，`error:`=0，`declaration uses 'sorry'`=0，`Build completed successfully (8801 jobs)`。
- `Check.lean`：`CHECK_EXIT=0`，`error:`=0，`sorryAx`=0；
  `#print axioms tildeD31_norm_le_box = [propext, Classical.choice, Quot.sound]`，
  `tildeD31_term1_le`、`tildeD31_term5_le`、`zetaZeros_norm_le`、`paperHorizHeight_ge_81` 同上。

### 仍然没有证明的东西（如实记录）

- `perronDiffPaperHoriz_o` / `centeredPaperHoriz_o` 仍是条件命题，**未**无条件化。
- `Vmin_31_perron_axiom` 仍是公理（`Chapter19_ZeroResidual.lean:644`），本阶段完全没碰。
- `smoothLayer_o`（`PerronTypeIReduction.lean:1927`）、`centeredErrorPaperVertSingle_o` 未动。
- 公理/不透明常量计数仍为 21，没有新增，也没有减少。
- gap B 现在只剩一条渐近：`perronDiffPaperHoriz_decay_sup_o`，其输入 `D N` 已可取成显式的
  `paperHorizCrudeBound N`（下一步 `paperHorizDiff_crude_side_of_box` 正在做）。

### 死路与修正

- 第一版把六个项界写成一个大 `theorem` 内部的 `have hT1 … hT6`，在 `unfold tildeD31` 一行报
  `unexpected identifier; expected ':='` 的解析错误；改成六个独立的项引理后消失。**根因未定位**
  （推测是同一块内某个 `calc … := by gcongr` 失败后的错误恢复把后续源码解析错位），
  此处如实记录，未再复现。
- `gcongr` 不能从 `1 ≤ b` 推出 `a / b ≤ a`（`gcongr did not make progress`）→ 改用显式引理
  `div_le_self_of_one_le`（`div_le_iff₀` + `mul_le_mul_of_nonneg_left`）。
- `nlinarith [hd]` 推不出 `1 ≤ ‖s-2‖ ^ 2` → 改用 `one_le_sq_of_one_le`（`sq_nonneg (x-1)` + `ring`）。
- `rw [hρ']`（`ρ = ρ.re + ρ.im * I`）会把目标里所有 `ρ` 一起改写，导致 `norm_add_le _ _` 的类型类
  元变量卡住 → 改成 `have e : ‖ρ‖ = ‖(ρ.re : ℂ) + (ρ.im : ℂ) * I‖ := by rw [Complex.re_add_im]` 再
  `e.trans_le (norm_add_le _ _)`。
- 最后一步 `linarith` 需要把 `∑ ρ, (f ρ + g ρ)` 拆开，直接给两个单向不等式不够（会得到 `S + S`）→
  改用 `Finset.sum_add_distrib` 的等式。

## §2gg9 (3) — 两个输入装配成 `paperHorizDiff_crude_side`，gap B 只剩一条渐近（已过门禁）

日期：2026-12-08。提交：`2199ae4`（代码，本地，未推送）。PTI：12918 → 12980 行。

### 做了什么

新增 4 个声明：

- `paperHorizCrudeBound (N : ℕ) : ℝ := (∑ p ∈ (Icc 1 N).product (Icc 1 N), ‖vaughanLambda3 N p.1‖ * ‖rhoWeight N p.2‖) + tildeD31BoxBound N`
  —— 一个完全显式的常数（没有引入任何新公理）。
- `paperHorizDiff_crude_side_of_box (N) (hN : 3 ≤ N) (heps0 : 0 < perronEps N) (heps2 : perronEps N ≤ 2) : paperHorizDiff_crude_side N (paperHorizCrudeBound N)`：
  在 paper 的两条水平边 `s = x + h·I`（`h = ±paperHorizHeight N`）上，`Re s = x ≥ 0`
  （`x ∈ uIcc 3 (2 + ε/2) = [2 + ε/2, 3]`，用 `min_eq_right` 与 `perronEps N ≤ 2`），
  且 `‖s‖ ≥ |h| = paperHorizHeight N`（`Complex.abs_im_le_norm`），于是
  `‖D31 N s‖` 用 `D31_norm_le_sum_pairAbs`、`‖tildeD31 N s‖` 用 `tildeD31_norm_le_box`，
  再用 `norm_sub_le` 相加。
- `paperHorizDiff_crude_side_eventually : ∀ᶠ N in atTop, paperHorizDiff_crude_side N (paperHorizCrudeBound N)`
  （`eventually_ge_atTop 3` + `eventually_perronEps_pos` + `eventually_perronEps_lt_one`）。
- `perronDiffPaperHoriz_o_of_crude_box (hasy : perronDiffPaperHoriz_decay_sup_o paperHorizCrudeBound) : perronDiffPaperHoriz_o`
  —— 直接套用 §2gg8 的 `perronDiffPaperHoriz_o_of_crude_sup`。

结论（结构上）：`perronDiffPaperHoriz_o` 现在等价于**一条**显式渐近
`perronDiffPaperHoriz_decay_sup_o paperHorizCrudeBound`，即
`paperHorizCrudeBound N * (2 * (4N)^3 * ∑|κ|) / paperHorizHeight N` 相对于 §2gg7 的目标量是 `o(·)`。
按论文 Appendix B.3，这正是 `(N^c P L²)/T = o(N/L²)`（`c = 2+ε'`，`T = N^{1+ε}`）在仓库里的对应物：
`(4N)^3 / N^{4+ε} = 64 N^{-1-ε}`，所以只差 `∑|κ|`（论文推论 17.2 的 `∑|κ(k)| ≪ P L²`）与
`paperHorizCrudeBound N` 中 `∑‖Λ₃‖`、`∑‖rhoWeight‖`、`‖M1U (paramP N)‖` 的增长界。

### 门禁（提交前实测）

- 探针 `~/tmp/Check_ll1.lean`：`PROBE_EXIT=0`，`error:`=0。
- PTI 单文件：`PTI_EXIT=0`，`error:`=0；`sorry` 仍为 3 行注释文字。
- `lake build`：`BUILD_EXIT=0`，`error:`=0，`declaration uses 'sorry'`=0，`Build completed successfully (8801 jobs)`。
- `Check.lean`：`CHECK_EXIT=0`，`error:`=0，`sorryAx`=0；三条 `#print axioms` 均为
  `[propext, Classical.choice, Quot.sound]`。

### 仍然没有证明的东西（如实记录）

- `perronDiffPaperHoriz_o` / `centeredPaperHoriz_o` 仍是条件命题（条件已缩到一条渐近）。
- `Vmin_31_perron_axiom` 仍是公理（`Chapter19_ZeroResidual.lean:644`），本阶段没碰。
- `smoothLayer_o`（`PerronTypeIReduction.lean:1927`）、`centeredErrorPaperVertSingle_o` 未动。
- 公理/不透明常量计数仍为 21。

### 修正

- `Real.rpow_pos_of_pos` 在这个快照里指数是**显式**参数：`Real.rpow_pos_of_pos hNpos (4 + perronEps N)`
  （写成 `Real.rpow_pos_of_pos hNpos` 会报 `has type ∀ (y : ℝ), 0 < ↑N ^ y`）。
- `paperHorizDiff_crude_side` 里的区间是 `uIcc 3 (2 + ε/2)`；在 `ε ≤ 2` 时它是 `[2 + ε/2, 3]`，
  所以只能得到 `x ≤ 3`（§2gg8 需要的就是这个）和 `x ≥ 2 + ε/2 > 0`（本步需要的 `0 ≤ Re s`），
  **不能**得到 `x ≥ 3`。

## §2gg10 — 粗差异常数有了显式主项，gap B 变成纯实数渐近（已过门禁）

日期：2026-12-08。提交：`3657999`（代码，本地，未推送）。PTI：12980 → 13139 行。

### 做了什么

新增 4 个声明：

- `abs_M1U_le (U : ℝ) : |M1U U| ≤ (⌈U⌉₊ : ℝ) + 1`
  —— `M1U U = ∑_{d ≤ ⌈U⌉₊, d > 0} μ(d)/d`，用 `Finset.abs_sum_le_sum_abs` + `moebius_abs_le_one`
  + `|μ(d)|/d ≤ 1`（`d ≥ 1`）+ `Finset.card_filter_le` 得到。
  **注意**：`Goldbach.FejerSum.M1U_bounded`（`Chapter12l_FejerSum.lean:28`）在 PTI 的导入链里**不可达**
  （探针里 `obtain ⟨C₁, hC₁, hM⟩ := M1U_bounded` 报 `rcases failed: x✝ : ?m.12 is not an inductive datatype`，
  即标识符解析到了未确定类型的东西），所以改用这条完全初等的界，不依赖任何渐近结果。
- `tildeD31BoxConst : ℝ`：`2 + ‖constC0‖ + ‖g0‖ + ‖constC3‖ + ∑_ρ ‖zetaZeroMult ρ‖/‖ρ‖ + ‖constC3‖ · ∑_ρ ‖zetaZeroMult ρ‖`。
- `tildeD31BoxBound_le (N) (hL1 : 1 ≤ logN N) : tildeD31BoxBound N ≤ tildeD31BoxConst * ((⌈paramP N⌉₊ : ℝ) + 1)`。
- `exists_paperHorizCrudeBound_le : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, paperHorizCrudeBound N ≤ C * ((N:ℝ)^2 * lambda3Sup N + (⌈paramP N⌉₊ : ℝ) + 1)`
  —— 双重和**逐项**用 `‖Λ₃‖ ≤ lambda3Sup N`（`abs_vaughanLambda3_le_lambda3Sup`）与
  `‖rhoWeight‖ ≤ 1`（`abs_rhoWeight_le_one`）压住，再对常数求和并计数
  （`Finset.sum_const` + `nsmul_eq_mul` + `Finset.card_product` + `Nat.card_Icc`），
  **完全绕开了** §2gg9 里卡住的“把双重和分解成两个单和”的步骤（`Finset.mul_sum` 在 binder 下
  无法 `rw`、`Finset.sum_product` 的方向会留下 `{ val := s.val ×ˢ t.val, nodup := ⋯ }`）。

结论：`paperHorizCrudeBound N` 的增长被显式控制为 `N² · lambda3Sup N + ⌈paramP N⌉₊ + 1`。
配合仓库已有的 `sum_abs_kappa_Icc_le`（`∑|κ| ≤ 1 + P·(2/π)·(1+log(N+1))²`，即论文推论 17.2 的
`∑|κ(k)| ≪ P L²`）与 `paperHorizHeight N = N^(4 + perronEps N)`，gap B 剩下的只可能是关于
实数列 `lambda3Sup N`、`paramP N`、`perronEps N`、`logN N` 的一条渐近。

### 门禁（提交前实测）

- 探针 `~/tmp/Check_nn1.lean`：`PROBE_EXIT=0`，`error:`=0。
- PTI 单文件：`PTI_EXIT=0`，`error:`=0；`sorry` 仍为 3 行注释文字。
- `lake build`：`BUILD_EXIT=0`，`error:`=0，`declaration uses 'sorry'`=0，`Build completed successfully (8801 jobs)`。
- `Check.lean`：`CHECK_EXIT=0`，`error:`=0，`sorryAx`=0；三条 `#print axioms` 均为
  `[propext, Classical.choice, Quot.sound]`。

### 仍然没有证明的东西（如实记录）

- `perronDiffPaperHoriz_o` / `centeredPaperHoriz_o` 仍是条件命题（条件已缩到一条纯实数渐近）。
- `Vmin_31_perron_axiom` 仍是公理（`Chapter19_ZeroResidual.lean:644`），本阶段没碰。
- `smoothLayer_o`（`PerronTypeIReduction.lean:1927`）、`centeredErrorPaperVertSingle_o` 未动。
- 公理/不透明常量计数仍为 21。
- `lambda3Sup N` 的增长**没有**在仓库里找到现成界；如果它不是多对数增长，本路线在这一步会停下。

### 修正

- 仓库里的 `moebius` 是**实值**函数（`Definitions.lean:299 moebius_abs_le_one (n : ℕ) : |moebius n| ≤ 1`），
  不是 Mathlib 的 `ℤ`-值 `ArithmeticFunction.moebius`；写成 `((moebius d : ℤ) : ℝ)` 会报类型不匹配。
- `1 / (d : ℝ) ≤ 1` 需要先把 `0 < d`（`ℕ`）转成 `(1 : ℝ) ≤ (d : ℝ)`（`exact_mod_cast`），`linarith` 看不到 cast。
- `rw [div_div]` 在 `a / (L * ‖ρ‖) = (a / ‖ρ‖) / L` 上会把右端变成 `a / (‖ρ‖ * L)`，需要再 `ring`。
- `Finset.card_product` 的陈述用的是 `s ×ˢ t`，而 PTI 里写的是 `Finset.product s t`；两者**可定义相等**
  但不能 `rw`，所以改用 `have hcp : (s.product t).card = s.card * t.card := Finset.card_product _ _`
  让统一器按 defeq 接受。
- 结尾 `calc` 的最后一步里，`set A := (⌈paramP N⌉₊ : ℝ) + 1` 会让 `ring` 看到一个原子 `A`，
  与目标里的 `↑⌈paramP N⌉₊ + 1` 不匹配；改成全部写出 `⌈paramP N⌉₊` 后 `ring` 通过。

## §2gg11 — gap B 缩成一条关于 `paperHorizDecayMajorant` 的实数 `Tendsto`

### 做了什么（提交 `a2adc79`）

在 §2gg10 已经得到 `paperHorizCrudeBound N ≤ C (N² · lambda3Sup N + ⌈paramP N⌉₊ + 1)`（最终成立）之后，
本阶段把 `perronDiffPaperHoriz_decay_sup_o paperHorizCrudeBound` 归约成**一条**只含实数列的 `Tendsto`：

- `PerronTypeIReduction.lean:13149` `tildeD31BoxBound_nonneg`、`13164` `paperHorizCrudeBound_nonneg`：
  证明 §2gg9 (3) 的框界是**非负**的（`squeeze_zero'` 需要被夹的量非负）。
- `PerronTypeIReduction.lean:13173` `paperHorizDecayMajorant (C : ℝ) (N : ℕ) : ℝ`：显式写出
  `C (N² · lambda3Sup N + ⌈paramP N⌉₊ + 1) · (2 (4N)³ · (1 + paramP N · (2/π) · (1 + log(N+1))²)) / paperHorizHeight N`。
  这里 `(1 + P · (2/π) · (1 + log(N+1))²)` 就是仓库 `Chapter18c_TypeIPerron.lean:947`
  `sum_abs_kappa_Icc_le` 给出的 `∑|κ(k)|` 界，即论文 Corollary 17.2 的 `∑|κ(k)| ≪ P L²`；
  `paperHorizHeight N = N^(4 + perronEps N)` 提供论文 Appendix B.3 里的 `1/T`。
- `PerronTypeIReduction.lean:13179` `abs_paperHorizDiffDecayEstimate_le`：
  `|paperHorizDiffDecayEstimate paperHorizCrudeBound N| ≤ paperHorizDecayMajorant C N`。
- `PerronTypeIReduction.lean:13207` `perronDiffPaperHoriz_decay_sup_o_of_majorant`：
  由 `hCrude`、`hK : 2 · paramP N · paramP N ≤ N`（最终成立）与一条
  `Tendsto (fun N => ‖(1/(2π i))‖ · (2 · paperHorizDecayMajorant C N) / (N / logN N)) atTop (nhds 0)`
  推出 `perronDiffPaperHoriz_decay_sup_o paperHorizCrudeBound`。

### 门禁（提交前实测）

- 探针 `~/tmp/Check_nn1.lean`：`PROBE_EXIT=0`，`error:`=0。
- PTI 单文件：`PTI_EXIT=0`，`error:`=0；PTI 中 `sorry` 仍为 3 行注释文字。
- `lake build`：`BUILD_EXIT=0`，`error:`=0，`declaration uses 'sorry'`=0，
  `Build completed successfully (8801 jobs)`。
- `Check.lean`：`CHECK_EXIT=0`，`error:`=0，`sorryAx`=0；
  `tildeD31BoxBound_nonneg`、`paperHorizCrudeBound_nonneg`、`abs_paperHorizDiffDecayEstimate_le`、
  `perronDiffPaperHoriz_decay_sup_o_of_majorant` 的 `#print axioms` 均为
  `[propext, Classical.choice, Quot.sound]`。

### 仍然没有证明的东西（如实记录）

- `perronDiffPaperHoriz_o` / `centeredPaperHoriz_o` 仍是条件命题；条件已缩到上面那一条 `Tendsto`。
- `Vmin_31_perron_axiom`（`Chapter19_ZeroResidual.lean:644`）仍是公理，本阶段没碰。
- `smoothLayer_o`（`PerronTypeIReduction.lean:1927`）、`centeredErrorPaperVertSingle_o` 未动。
- 公理/不透明常量计数仍为 21。
- `lambda3Sup N`（`PerronTypeIReduction.lean:7217` 的 `sup'`）在仓库里**没有**现成的增长界；
  若它不是多对数增长，本路线在这一步会停下。这一观察直接导致了 §2gg12 的改写。

### 死路与修正

- `squeeze_zero'` 需要显式 `(f := ...)`，并且要求下界函数恒为 `0`、上界函数非负，
  所以先补了 `paperHorizCrudeBound_nonneg` / `tildeD31BoxBound_nonneg`，而不是在主定理里现推。
- `Real.rpow_pos_of_pos` 在这个 Mathlib 快照里指数是**显式**参数：
  `Real.rpow_pos_of_pos hNpos (4 + perronEps N)`，写成 `Real.rpow_pos_of_pos hNpos` 会报类型不匹配。

## §2gg12 — 换回论文自己的量 `∑|a_n| = ∑_{p ≤ N} |Λ₃(p)|`

### 做了什么（提交 `c561721`）

§2gg10 用 `N² · lambda3Sup N` 做主项，这个量在仓库里没有增长界，而且**不是论文的量**。
论文 Appendix B.3 的主项是 `N^c · P L²`，其中 `N^c` 来自 `∑|a_n|`。本阶段把主项换回论文的量：

- `PerronTypeIReduction.lean:13256` `lambda3AbsSum (N : ℕ) : ℝ := ∑ p ∈ Finset.Icc 1 N, ‖(vaughanLambda3 N p : ℂ)‖`，
  即论文的 `∑_{1 ≤ p ≤ N} |a_p| = ∑ |Λ₃(p)|`。
- `PerronTypeIReduction.lean:13262` `doubleSum_le_card_mul_lambda3AbsSum (N) (hN : 1 < N)`：
  `∑_{(p,q) ∈ [1,N]²} ‖Λ₃(N,p)‖ · ‖rhoWeight N q‖ ≤ N · lambda3AbsSum N`。
  证明方式：先用 `abs_rhoWeight_le_one` 把 `‖rhoWeight N q‖` 放成 `1`，
  再用 `have hprod := Finset.sum_product _ _ _`（**作为项**使用，靠 defeq 统一，而不是 `rw`）把双重和拆成
  `∑_x ∑_y ‖Λ₃(N,x)‖`，内层用 `Finset.sum_const` 与 `Nat.card_Icc` 算出基数 `= N`。
  这绕开了长期卡住的 `Finset.mul_sum` / `Finset.sum_product` 因子分解问题。
- `PerronTypeIReduction.lean:13292` `lambda3AbsSum_le_divisorLogSum`：
  `lambda3AbsSum N ≤ ∑ p ∈ Icc 1 N, (p.divisors.card : ℝ) · log(p+1)`，
  桥到仓库 `Chapter15_TypeIEstimate.lean:207` 的 `vaughanLambda3_bound`。
- `PerronTypeIReduction.lean:13300` `exists_paperHorizCrudeBound_le_absSum`：
  `∃ C > 0`，最终成立 `paperHorizCrudeBound N ≤ C (N · lambda3AbsSum N + ⌈paramP N⌉₊ + 1)`。
  （§2gg10 的 `N² · lambda3Sup N` 版本被取代。）
- `PerronTypeIReduction.lean:13345` 起 `abs_paperHorizDiffDecayEstimate_le_of_bound`：
  对**任意**界 `B ≥ 0`（不必是 `C · (…)` 形状）给出
  `|paperHorizDiffDecayEstimate paperHorizCrudeBound N| ≤ B · (2 (4N)³ · (1 + P (2/π) (1+log(N+1))²)) / paperHorizHeight N`。
- `perronDiffPaperHoriz_decay_sup_o_of_bound`：把 §2gg11 的常数 `C` 换成一般函数 `B : ℕ → ℝ`。
- `perronDiffPaperHoriz_o_of_absSum_asymptotic`：
  `perronDiffPaperHoriz_o` 归约成**一条** `Tendsto`，其中只出现
  `N`、`lambda3AbsSum N`、`paramP N`、`perronEps N`（经 `paperHorizHeight N`）与 `logN N`。

### 门禁（提交前实测）

- 探针 `~/tmp/Check_pp1.lean`：`PROBE_EXIT=0`，`error:`=0（一次通过）。
- PTI 单文件：`PTI_EXIT=0`，`error:`=0；PTI 13428 行，`sorry` 仍为 3 行注释文字。
- `lake build`：`BUILD_EXIT=0`，`error:`=0，`declaration uses 'sorry'`=0，
  `Build completed successfully (8801 jobs)`。
- `Check.lean`：`CHECK_EXIT=0`，`error:`=0，`sorryAx`=0；
  `doubleSum_le_card_mul_lambda3AbsSum`、`lambda3AbsSum_le_divisorLogSum`、
  `exists_paperHorizCrudeBound_le_absSum`、`perronDiffPaperHoriz_decay_sup_o_of_bound`、
  `perronDiffPaperHoriz_o_of_absSum_asymptotic` 的 `#print axioms` 均为
  `[propext, Classical.choice, Quot.sound]`。
- 提交后：`HEAD=c561721`，`dirty=0`，`untracked=4`（四个约定保留的未跟踪文件）。

### 仍然没有证明的东西（如实记录）

- `perronDiffPaperHoriz_o` / `centeredPaperHoriz_o` 仍是条件命题。
- `Vmin_31_perron_axiom` 仍是公理；`smoothLayer_o`、`centeredErrorPaperVertSingle_o` 未动。
- 公理/不透明常量计数仍为 21。
- **缺口本身**：`lambda3AbsSum N ≤ ∑_{p ≤ N} τ(p) log(p+1) ≲ N log² N` 这一步**没有证明**，
  仓库里也没有现成定理。下一个真正的解析输入就是它（`Chapter14_Vaughan.lean:383` 的
  `sum_divisors_swap` 在 `AxerM1U.lean:71`、`Chapter14b_Lambda1Mean.lean:28` 已被用来做除数和交换，
  应当可以复用）。
- 数值上要小心：即使有了 `N log² N`，目标 `o(N/L²)` 需要 `N^{-ε} · P · L^6 → 0`，
  而 `N^ε = e^{L^{1/4} log L} = P^{log L}`（`ε = log L / L^{3/4}`、`P = e^{L^{1/4}}`），
  **支配** `P · L^6`。也就是说，论文 Appendix B.3 的常数 `c = 2 + ε'` 与本仓库的
  `paperHorizHeight N = N^{4+ε}` 之间还差一个指数，需要重新核对；
  这一点必须在下阶段之前与论文原文逐行对齐，不能靠调参掩盖。

### 死路与修正

- `Finset.product` 是 `protected def` 加 `SProd` 实例，`s.product t` 与 `s ×ˢ t` 可定义相等但**不能 `rw`**；
  本阶段再次验证了 §2gg10 的做法：`have h := Finset.sum_product _ _ _` / `Finset.card_product _ _`。
- `Finset.card_Icc` 在这个快照里不存在，用 `Nat.card_Icc`（`@[simp]`）+ `omega`。
- 术语层面：`∑|Λ₃(p)|`（`lambda3AbsSum`）比 `sup' |Λ₃|`（`lambda3Sup`）更接近论文，
  且能直接接 `vaughanLambda3_bound`，所以放弃了 §2gg10 的 `lambda3Sup` 主项。

## §2gg13 — 除数侧输入：`Σ_{p≤N} τ(p) log(p+1) ≤ N (1 + log(N+1))⁴`（commit `b5386ee`）

§2gg12 把 gap B 的算术输入归约成 `lambda3AbsSum N = Σ_{1≤p≤N} |Λ₃(N,p)|`，并指出下一步就是
`Σ_{p≤N} τ(p) log(p+1)` 的增长界。本阶段把它证完，**没有引入任何新公理**。

### 做了什么

- `PerronTypeIReduction.lean` `one_le_card_divisors {p : ℕ} (hp : 0 < p) : 1 ≤ p.divisors.card`，
  用 `Finset.card_pos.mpr ⟨p, Nat.mem_divisors.mpr ⟨dvd_rfl, ne_of_gt hp⟩⟩`。
- `sum_Icc_one_N_card_divisors_le (N : ℕ)`：`Σ_{p∈Icc 1 N} τ(p) ≤ Σ_{n∈range (N+1)} τ(n)²`。
  逐项用 `1 ≤ τ(p) ≤ τ(p)²`，再把 `Icc 1 N` 嵌进 `range (N+1)`（`Finset.sum_le_sum_of_subset_of_nonneg`）。
- `divisorLogSum_le (N : ℕ)`：`Σ_{p∈Icc 1 N} τ(p)·log(p+1) ≤ log(N+1)·(N·(1+log(N+1))³)`。
  关键：`rw [← Finset.sum_mul]; ring`（不是 `← Finset.mul_sum`，后者要求因子与求和变量无关）。
- `lambda3AbsSum_le_log4 (N : ℕ)`：`lambda3AbsSum N ≤ N·(1+log(N+1))⁴`，
  组合 `lambda3AbsSum_le_divisorLogSum` 与 `divisorLogSum_le`。
- `exists_paperHorizCrudeBound_le_log4`：
  `∃ C > 0`，最终成立
  `paperHorizCrudeBound N ≤ C · (N²·(1+log(N+1))⁴ + ⌈paramP N⌉₊ + 1)`。
  这是 §2gg12 的 `C·(N·lambda3AbsSum N + ⌈paramP N⌉₊ + 1)` 用 `lambda3AbsSum_le_log4` 消掉 `lambda3AbsSum` 之后的**显式**版本。

仓库里被复用的已有定理：`Chapter14_Vaughan.lean:1470` `sum_tau_sq_le`（根命名空间，该文件没有 `namespace`）、
`Chapter15_TypeIEstimate.lean:207` `vaughanLambda3_bound`。

### 门禁（提交前实测）

- 探针 `~/tmp/Check_qq1.lean`：`PROBE_EXIT=0`，`error:`=0。
- PTI 单文件：`PTI_EXIT=0`，`error:`=0；`sorry` 仍为 3 行注释文字。
- `lake build`：`BUILD_EXIT=0`，`declaration uses 'sorry'`=0。
- `Check.lean`：`CHECK_EXIT=0`，`sorryAx`=0；全部 `#print axioms` 为 `[propext, Classical.choice, Quot.sound]`。
- 提交后：`HEAD=b5386ee`，`dirty=0`，`untracked=4`。

### 仍然没有证明的东西

- `perronDiffPaperHoriz_o` / `centeredPaperHoriz_o` 在本阶段仍是条件命题。
- `Vmin_31_perron_axiom` 仍是公理；未证明的 `axiom`/`opaque` 声明仍为 15 条（`grep -rn "^\(axiom\|opaque\) [A-Za-z_]" Goldbach/*.lean`；此前记录的 21 把 `/- … -/` 注释里行首的 "axiom" 也误计了，现更正）。

### 死路与修正

- `rw [← Finset.mul_sum]` 在 `Σ_{p} τ(p)·log(p+1)` 上失败：模式是 `∑ i ∈ s, a * f i`，
  `a` 不能依赖求和变量。`Finset.sum_mul` 的 LHS 是 `(∑ i, f i) * a`，方向也不对。
  正确写法是 `rw [← Finset.sum_mul]; ring`。
- 我自己写过一个 `one_le_logN (N : ℕ) (hN : 3 ≤ N)`，与 PTI:10942 已有的同名定理**冲突**，
  守卫链自动从 `~/tmp/PTI_before_*.lean` 恢复；随后删掉自己的版本，直接用 PTI 里那一条。

## §2gg14 — 标量核心：`(log N)^k · exp(-u·(log log N − 1)) → 0`（commit `76cc474`）

### 做了什么

- `tendsto_logN_rpow_quarter_atTop : Tendsto (fun N => (logN N)^(1/4)) atTop atTop`，
  即 `(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_logN_atTop`。
- `tendsto_logN_pow_mul_exp_neg (k : ℕ)`：
  `Tendsto (fun N => (logN N)^k · exp(-(logN N)^(1/4)·(log(logN N) − 1))) atTop (nhds 0)`。
  证明路线（`u := (logN N)^(1/4)`）：
  1. `1 ≤ logN N`、`2 ≤ log(logN N)`、`4k ≤ u`（后两条来自 `u → ∞`）；
  2. `exp(-u·(log L − 1)) ≤ L^(-(u/2))`（`rw [Real.rpow_def_of_pos hLpos]` 后 `Real.exp_le_exp.mpr; nlinarith`）；
  3. `L^k · L^(-(u/2)) = L^((k:ℝ) − u/2)`（`rw [← Real.rpow_natCast, ← Real.rpow_add hLpos]; congr 1`，**不需要** `ring`）；
  4. `L^((k:ℝ) − u/2) ≤ exp(-u/4)`；
  5. `squeeze_zero'`，其中 `g := fun N => exp(-u/4)`，其 `Tendsto` 由
     `tendsto_neg_atTop_atBot.comp hu` 接 `Filter.Tendsto.const_mul_atBot (r := (1/4:ℝ)) (by norm_num)` 得到。

### 门禁（提交前实测）

- 探针 `~/tmp/Check_rr1.lean`：`PROBE_EXIT=0`，`error:`=0。
- PTI 单文件 / `lake build` / `Check.lean` 全部通过，`sorryAx`=0，`#print axioms` 只有三条标准公理。
- 提交后：`HEAD=76cc474`，`dirty=0`，`untracked=4`。

### 仍然没有证明的东西

- 这只是一个**纯实数**渐近；它本身不涉及 gap B 的任何解析内容。
- `Vmin_31_perron_axiom` 仍是公理；未证明的 `axiom`/`opaque` 声明仍为 15 条（`grep -rn "^\(axiom\|opaque\) [A-Za-z_]" Goldbach/*.lean`；此前记录的 21 把 `/- … -/` 注释里行首的 "axiom" 也误计了，现更正）。

### 死路与修正

- `Filter.Tendsto.neg_atTop_atBot` 在这个 Mathlib 快照里**不存在**；用 `tendsto_neg_atTop_atBot.comp hu`。
- `Filter.Tendsto.const_mul_atBot` 的参数名是 `(hr : 0 < r) (hf : Tendsto f l atBot)`，
  不能写 `(c := …)`。
- `squeeze_zero'` 必须显式给 `(f := …)`，否则 `f` 会被推断成错误的目标函数。
- `congr 1; ring` 在第 3 步报 "No goals to be solved"（指数已经 defeq），去掉 `ring`。
- `Real.rpow_def_of_pos` 给出的是 `Real.exp (Real.log x * y)`（指数顺序与直觉相反），
  因此后续 `mul_le_mul_of_nonneg_left/right` 的方向要按这个顺序写。

## §2gg15a — gap B 需要的代数恒等式（commit `57dd116`）

### 做了什么

8 条纯代数引理（`L := logN N`，`u := L^(1/4)`，`P := paramP N`，`ε := perronEps N`）：

- `ceil_paramP_le_add_one`、`ceil_paramP_add_one_le_three_mul`：`⌈P⌉₊ + 1 ≤ 3P`。
- `log_add_one_le_two_logN`（`2 ≤ N`）、`one_add_log_add_one_le_three_logN`（`3 ≤ N`）：`1 + log(N+1) ≤ 3L`。
- `logN_rpow_quarter_le_logN`、`paramP_le_exp_logN`。
- **`paramP_mul_rpow_neg_perronEps`**（`1 < N`）：
  `paramP N · N^(-perronEps N) = exp(-(logN N)^(1/4)·(log(logN N) − 1))`。
  这是本阶段的关键：它把论文 Appendix B.3 的 `P · N^{-ε}` 与 §2gg14 的标量核心**精确**对接。
  证明中 `L^(3/4)·L^(1/4) = L`（`rw [← Real.rpow_add hL]; norm_num`），
  以及 `L / L^(3/4) = L^(1/4)` 用 `calc` + `mul_div_cancel_left₀`（直接 `rw [← h34]` 会把 `L^(3/4)` 里的 `L` 一起改掉）。
- `three_mul_paramP_le_sq_log4`（`3 ≤ N`）：`3P ≤ N²·(1+log(N+1))⁴`。

### 门禁（提交前实测）

- 探针 `~/tmp/Check_ss1.lean`：`PROBE_EXIT=0`，`error:`=0。
- PTI 单文件 / `lake build` / `Check.lean` 全部通过，`sorryAx`=0。
- 提交后：`HEAD=57dd116`，`dirty=0`，`untracked=4`。

### 仍然没有证明的东西

- gap B 在本阶段仍差最后一条点态估计（§2gg15b 完成）。
- `Vmin_31_perron_axiom` 仍是公理；未证明的 `axiom`/`opaque` 声明仍为 15 条（`grep -rn "^\(axiom\|opaque\) [A-Za-z_]" Goldbach/*.lean`；此前记录的 21 把 `/- … -/` 注释里行首的 "axiom" 也误计了，现更正）。

### 死路与修正

- `rw [Real.rpow_one]` 在 `h34` 上报 "No goals to be solved"（`norm_num` 已经关掉目标）。
- `nlinarith` 证不出 `1 ≤ (1 + log(N+1))⁴`；改用 `one_le_pow₀ (by linarith)`。
- `Real.rpow_natCast` 的模式是 `?x ^ ↑?n`，匹配不上 `x ^ (3 : ℝ)`；
  先 `have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num` 再 `rw [h3, Real.rpow_natCast]`。

## §2gg15b — gap B 的差项闭合（commit `761a5d7`）

### 做了什么

- `sq_mul_four_cube_div (N : ℕ) (hN : 0 < N)`：
  `N² · (4N)³ · N⁻⁴ · N⁻¹ = 64`。这就是论文 Appendix B.3 里 `N^c · L² / T` 的 `N` 抵消，
  在仓库参数下 `T = paperHorizHeight N = N^{4+ε}`，`c` 侧的主项是 `N²`（来自 §2gg13 的 `N²(1+log(N+1))⁴`），
  核侧是 `(4N)³`（来自 §2gg12 的 `2(4N)³·K`）。
- `paperHoriz_decay_pointwise (N : ℕ) (hN3 : 3 ≤ N) (C : ℝ) (hC : 0 ≤ C)`：
  论文的水平衰减估计被显式上界成
  `746496 · ‖(2πi)⁻¹‖ · C · (logN N)⁷ · exp(-(logN N)^(1/4)·(log(logN N) − 1))`，
  其中 `746496 = 1024 · 729`（`729 = 3⁶` 来自 `(1+log(N+1))⁶ ≤ (3L)⁶`，`1024` 来自 `64 · 16`）。
- **`perronDiffPaperHoriz_decay_sup_o_crude : perronDiffPaperHoriz_decay_sup_o paperHorizCrudeBound`**，
  **无条件**。它组合 §2gg13 的显式主项、§2gg14 的标量渐近、§2gg15a 的恒等式与本阶段的点态估计。

### 门禁（提交前实测）

- 探针 `~/tmp/Check_tt1.lean`：`PROBE_EXIT=0`，`error:`=0（迭代到第 5 次输出）。
- PTI 单文件：`PTI_EXIT=0`，`error:`=0；PTI 13880 行，`sorry` 仍为 3 行注释文字。
- `lake build`：`BUILD_EXIT=0`，`declaration uses 'sorry'`=0。
- `Check.lean`：`CHECK_EXIT=0`，`sorryAx`=0；
  `paperHoriz_decay_pointwise`、`perronDiffPaperHoriz_decay_sup_o_crude` 的 `#print axioms`
  均为 `[propext, Classical.choice, Quot.sound]`。
- 提交后：`HEAD=761a5d7`，`dirty=0`，`untracked=4`。

### 仍然没有证明的东西

- `perronDiffPaperHoriz_o` / `centeredPaperHoriz_o` 在本阶段结束时仍差一步组装（§2gg16 完成）。
- `Vmin_31_perron_axiom` 仍是公理；未证明的 `axiom`/`opaque` 声明仍为 15 条（`grep -rn "^\(axiom\|opaque\) [A-Za-z_]" Goldbach/*.lean`；此前记录的 21 把 `/- … -/` 注释里行首的 "axiom" 也误计了，现更正）。

### 死路与修正

- `field_simp` 已经关掉目标时不能再接 `ring`（`sq_mul_four_cube_div` 与 `hrew` 都踩过）。
- `set D := (N:ℝ)^(-(perronEps N))` 会把项从 `rw [Real.rpow_neg]` 的视野里藏起来；必须显式写出。
- `rw [div_div]` 失败：`div_div` 是 `a / b / c = a * c / b`，不是 `a / (b / c)`。
  改用 `field_simp` 加 `hLne : logN N ≠ 0` 与 `hN0 : (N:ℝ) ≠ 0`。
- calc 的 LHS 括号：命题里是 `2 * ((C*X) * (2*(4N)³*K) / paperHorizHeight N)`，
  不是 `(2 * (…)) / paperHorizHeight N`。
- `mul_nonneg hK0 hLD` 类型不匹配：目标 `K * L * D` 解析成 `(K*L)*D`，要把目标写成 `K * (L * D)`。
- 在 `mul_le_mul_of_nonneg_left (…) (…)` 的实参里写 `by linarith` 会对着**未定元** elaborate
  （报 `a✝ : ?m.1960 < 0 ⊢ False`）；改成先 `have` 出非负性再显式括号 `A * (K * (L * D))`。

## §2gg16 — gap B 整条无条件（commit `0b5d71b`）

### 做了什么

- `perronDiffPaperHoriz_o_unconditional : perronDiffPaperHoriz_o`
  `:= perronDiffPaperHoriz_o_of_crude_box perronDiffPaperHoriz_decay_sup_o_crude`。
- **`centeredPaperHoriz_o_unconditional : centeredPaperHoriz_o`**
  `:= centeredPaperHoriz_o_of_diff_o perronDiffPaperHoriz_o_unconditional`，
  其中模型那一半用的是 §2gg6 已经无条件证明的 `paperHorizModel_o`（`PerronTypeIReduction.lean:12261`）。

也就是说，论文 Appendix B 里矩形 `c = 3 → 2 + ε/2`、高度 `T = N^{4+ε}` 的**两条水平边**
（§2aba 的 gap B）现在是**无假设定理**。这消掉了 `centeredPerronPhi_R1_o_of_c3_and_horiz`
和 `Vmin_31_perron_of_paper_shift` 里的第二个假设。

### 门禁（提交前实测）

- 探针 `~/tmp/Check_uu1.lean`：`PROBE_EXIT=0`，`error:`=0（一次通过）。
- PTI 单文件：`PTI_EXIT=0`，`error:`=0；PTI `13880` 行，`sorry` 仍为 3 行注释文字。
- `lake build`：`BUILD_EXIT=0`，`declaration uses 'sorry'`=0。
- `Check.lean`：`CHECK_EXIT=0`，`sorryAx`=0；
  `perronDiffPaperHoriz_o_unconditional`、`centeredPaperHoriz_o_unconditional` 的 `#print axioms`
  均为 `[propext, Classical.choice, Quot.sound]`。
- 提交后：`HEAD=0b5d71b`，`dirty=0`，`untracked=4`。

### 仍然没有证明的东西（如实记录）

- **gap A 没有动**：`centeredErrorPaperVert_o`（`PerronTypeIReduction.lean:8654`）/
  `centeredErrorPaperVertSingle_o`（`:8760`）仍未证明。
  仓库里已经证明 `centeredErrorPaperVert_o ⟺ smoothLayerSum_o ⟺ smoothLayer_o`，
  而 `smoothLayer_o ⟺ Vmin_31_perron_axiom` 的语句（`:2352`、`:8948`、`:2219`）。
  也就是说：**整条公理现在等价于光滑层这一条系数侧余项**
  `Σ_j κ(N,j)·smoothDiffCoeff N (N+j) = o(N / logN N)`。
- §2hh 已经如实记录（`PerronTypeIReduction.lean` 约 2235 行）：由于 `‖κ(N,j)‖ ≤ 1`，
  三角不等式路线**不能**利用 `κ` 的光滑化，必须证明
  `Σ_{(m,n) ∈ D31Idx N} ‖D31Coeff N (m,n)‖ = o(N/L)`，而仓库里唯一的 `ℓ¹` 输入
  `D31_coeff_norm_sum_inv_sq_le`（带 `(m+n)^{-2}` 权重，`PerronD31.lean:50`）远远不够。
  **相消是不可避免的**——这是 gap A 的真正内容，不能靠记账绕过。
- `Vmin_31_perron_axiom` 仍是公理；未证明的 `axiom`/`opaque` 声明仍为 15 条（`grep -rn "^\(axiom\|opaque\) [A-Za-z_]" Goldbach/*.lean`；此前记录的 21 把 `/- … -/` 注释里行首的 "axiom" 也误计了，现更正），未做任何削弱或删除。

### 死路与修正

- 本阶段没有新的死路：§2gg15b 的输出直接就是 `perronDiffPaperHoriz_o_of_crude_box` 的唯一假设。

## 对 §2gg12 审计的更正（必须如实记录）

§2gg12 的审计里写过一条警告，大意是「论文 Appendix B.3 的 `c = 2 + ε'` 与本仓库的
`paperHorizHeight N = N^{4+ε}` 之间还差一个指数，需要重新核对」。**这条警告是错的**，现予更正：

- 本仓库 `perronEps N = log(logN N) / (logN N)^{3/4}`，`paramP N = exp((logN N)^{1/4})`。
- §2gg15a 的 `paramP_mul_rpow_neg_perronEps` 证明
  `paramP N · N^(-perronEps N) = exp(-(logN N)^{1/4}·(log(logN N) − 1))`，
  这个量**趋于 0**（§2gg14）。
- 也就是说，`N^{-ε}` 这一侧**足以**压掉 `P · L^6`，`L^6` 的幂次完全被
  `exp(-L^{1/4}·(log L − 1))` 吸收（§2gg15b 的 `746496 · L⁷ · exp(…)` 上界）。
  真正起作用的是 `paperHorizHeight N = N^{4+ε}` 里的 `N^{-4}`（把 `N²·(4N)³` 压到 `64`，
  见 `sq_mul_four_cube_div`），以及 `N^{-ε}`（把 `P` 压掉）。

结论：论文 Appendix B.3 的 `N^c P L² / T = o(N / L²)` 在本仓库参数下**确实成立**，
不需要调参，也不需要额外的指数。§2gg12 的那条「指数 gap」警告应当撤回。

## §2gg17 — gap A 的整个「族」塌缩成一条命题（commit `6815679`）

### 做了什么

gap B 无条件之后，仓库里原本**看起来是三条不同义务**的 gap A 其实是同一条：

- `centeredPerronPhi_R1_o_of_c3 (hA : centeredPerronPhi_c3_R1_o) : centeredPerronPhi_R1_o`
  `:= centeredPerronPhi_R1_o_of_c3_and_horiz hA centeredPaperHoriz_o_unconditional`。
- `centeredPerronPhi_c3_R1_o_of_R1_o`：反向。用 `centeredPerronAlt_sub_c3_eq_horiz` 把
  `centeredPerronPhi N 3 T - centeredPerronAlt N` 换成水平边对，再 `norm_sub_rev`，
  最后 `le_of_eq (add_comm _ _)` 对齐 `squeeze_zero_norm'` 里 `h.add` 的加法顺序。
- **`centeredPerronPhi_c3_R1_o_iff_centeredPerronPhi_R1_o`**：
  `centeredPerronPhi_c3_R1_o ↔ centeredPerronPhi_R1_o`（无条件）。
- `centeredErrorPaperVert_o_of_R1_o`：
  `centeredPerronErrorPaper N = (centeredPerronAlt N - R1 N) - (centeredPerronTildePaper N - R1 N)`，
  后一项由已有的无条件定理 `centeredPerronTildePaper_R1_o` 控制，前一项就是 `centeredPerronPhi_R1_o`。
- **`centeredErrorPaperVert_o_iff_centeredPerronPhi_R1_o`**：
  `centeredErrorPaperVert_o ↔ centeredPerronPhi_R1_o`（无条件）。

于是仓库现在的等价链是（全部无条件证明）：

```
Vmin_31_perron_axiom 的语句
  ⟺ smoothLayer_o                       (§2bb / §2gg, :2352, :2219)
  ⟺ smoothLayerSum_o                    (§2abe, :8948)
  ⟺ centeredErrorPaperVert_o            (§2gg17)
  ⟺ centeredErrorPaperVertSingle_o      (§2abd, :8800-8817)
  ⟺ centeredPerronPhi_R1_o              (§2gg17)
  ⟺ centeredPerronPhi_c3_R1_o           (§2gg17)
```

**这条链的含义必须讲清楚**：它不是「进展」，而是**定位**。
论文 Appendix B 里「把围道从 `c = 3` 移到 `c = 2 + ε'`」这一步（水平边）已经彻底做完，
剩下的全部内容就是**一条**命题，而这条命题**就是公理本身的语句**。
任何绕过它的尝试都等于绕过公理。

### 门禁（提交前实测）

- 探针 `~/tmp/Check_vv1.lean`：`PROBE_EXIT=0`，`error:`=0（一次通过）。
- PTI 单文件：`PTI_EXIT=0`，`error:`=0；PTI `13960` 行，`sorry` 仍为 3 行注释文字。
- `lake build`：`BUILD_EXIT=0`，`declaration uses 'sorry'`=0。
- `Check.lean`：`CHECK_EXIT=0`，`sorryAx`=0；
  五条新定理的 `#print axioms` 只含 `propext, Classical.choice, Quot.sound` 与（经 §2gg6 的模型半边）
  已保留的 `pnt_effective`。
- 提交后：`HEAD=6815679`，`dirty=0`，`untracked=4`。

### 仍然没有证明的东西（如实记录）

- **`Vmin_31_perron_axiom` 仍是公理**（`Chapter19_ZeroResidual.lean:644`），未削弱、未删除。
- `smoothLayer_o`（`PerronTypeIReduction.lean:1927`）仍未证明；
  `centeredErrorPaperVertSingle_o`（`:8760`）仍未证明。
- 未证明的 `axiom`/`opaque` 声明仍为 15 条（`grep -rn "^\(axiom\|opaque\) [A-Za-z_]" Goldbach/*.lean`；此前记录的 21 把 `/- … -/` 注释里行首的 "axiom" 也误计了，现更正），逐字未改。
- **为什么不能靠记账关掉 gap A**（这是本阶段最重要的诚实结论）：
  - `centeredErrorPaperVert_o` 的被积函数在竖直线 `re = 2 + ε/2`、高度 `±T`、`T = N^{4+ε}` 上。
    若沿用 §2gg12 的粗框界 `paperHorizCrudeBound N ≈ C·(N²(1+log(N+1))⁴ + ⌈P⌉₊ + 1)`，
    则竖直积分被 `2T · paperHorizCrudeBound N` 控制，除以 `N/L` 后是 `O(N^{5+ε}L⁵)`，
    **远大于** `o(N/L)`。也就是说，水平边能靠 `1/T` 关掉，竖直边**不能**——
    因为竖直边的长度就是 `2T`，`1/T` 恰好抵消。
  - 仓库里 §2hh 已经记录（`PerronTypeIReduction.lean` 约 2235 行）：
    `‖κ(N,j)‖ ≤ 1`，所以三角不等式路线拿不到 `κ` 的光滑化，
    只能去证 `Σ_{(m,n) ∈ D31Idx N} ‖D31Coeff N (m,n)‖ = o(N/L)`；
    而仓库唯一的 `ℓ¹` 输入 `D31_coeff_norm_sum_inv_sq_le`（`PerronD31.lean:50`）
    带 `(m+n)^{-2}` 权重，差一个 `N²` 量级。
  - 论文 Appendix B.3 的 (B.1) 只处理**截断误差** `O(N^c P L² / T)`，
    它把竖直积分本身当作**主项**；论文并没有把竖直积分与一个模型 `tildeD31` 的竖直积分比较。
    仓库的 `tildeD31` 是为了显式做留数计算而额外引入的装置，
    gap A 恰好就是「`tildeD31` 是 `D31` 的好近似」这一条（论文 Prop. 18.4b 的系数侧内容）。
  - 结论：**gap A 需要真正的相消（cancellation），不是记账**。
    在没有新的解析输入之前，它不可能被无假设地证明。

### 死路与修正

- 本阶段没有解析上的死路；唯一要注意的是 `squeeze_zero_norm'` 的第二个参数是上界函数的 `Tendsto`，
  而 `h.add` 给出的是 `‖alt − R1‖/… + ‖水平边对‖/…`，与三角不等式给出的
  `‖水平边对‖ + ‖alt − R1‖` 顺序相反，用 `le_of_eq (add_comm _ _)` 对齐。
- `centeredPerronPhi_c3_R1_o_of_R1_o` 里必须 `filter_upwards [eventually_ge_atTop 3]`，
  因为 `centeredPerronAlt_sub_c3_eq_horiz` 需要 `3 ≤ N`。

## §2gg18 — 公理语句与三条 gap-A 形式互推，等价链收口（commit `e5d7065`）

### 做了什么

把 §2gg17 的两向等价接回公理语句本身，得到**三条规范互推定理**：

- `centeredPerronPhi_R1_o_iff_perron_stmt`：
  `centeredPerronPhi_R1_o ↔ Tendsto (fun N => ‖VminComp (majorArcs N) N 3 1 − R1 N‖ / (N / logN N)) atTop (nhds 0)`。
  正向是 §2aa 的 `Vmin_31_of_centeredPerronPhi_R1`（定理，只依赖已证的
  `convD31_sub_major_eq_centeredAlt_o`）；反向由
  `smoothLayer_of_Vmin_31_perron_stmt → smoothLayerSum_o_iff_smoothLayer_o.2
   → centeredErrorPaperVert_o_of_smooth → centeredErrorPaperVert_o_iff_centeredPerronPhi_R1_o.1` 组合。
- `Vmin_31_perron_stmt_iff_centeredErrorPaperVert_o`：公理语句 ⟺ 论文的竖直边误差项。
- `Vmin_31_perron_stmt_iff_c3_gapA`：公理语句 ⟺ 仓库固定横坐标 `c = 3` 处的留数缺口。

加上 §2gg17 与仓库原有结论，**完整等价链**（全部双向、全部无条件）是：

```
Vmin_31_perron_axiom 的语句
  ⟺ smoothLayer_o                        (§2bb :2352 / §2gg :2219)
  ⟺ smoothLayerSum_o                     (§2abe :8948)
  ⟺ smoothCumAbel_o                      (§2abh :9186)
  ⟺ centeredErrorPaperVert_o             (§2gg17 / §2gg18)
  ⟺ centeredErrorPaperVertSingle_o       (§2abd :8800–8817)
  ⟺ centeredPerronPhi_R1_o               (§2gg17 / §2gg18)
  ⟺ centeredPerronPhi_c3_R1_o            (§2gg17 / §2gg18)
```

`smoothCumSaving_o` 与 `smoothCoeff_o` 是这条链上**严格更强**的两条充分条件
（§2abh / §2abi 的注释已如此说明），它们是论文 Prop. 18.4b 的点态包络/累积节省形状，
可以由系数侧的点态估计推出，但它们自身并不比链上的任何一条弱。

**这条链的性质必须讲清楚**：它不是证明进展，而是**定位**。它说明：
论文 Appendix B 的围道移动内容——把积分从 `c = 3` 移到论文的 `c = 2 + ε'`、
水平边的 `1/T` 衰减、模型半边的留数——**已经全部做完且无条件**；
剩下的全部内容就是这一条命题，而它恰好就是公理本身的语句。

### 门禁（提交前实测）

- 探针 `~/tmp/Check_ww1.lean`：`PROBE_EXIT=0`，`error:`=0（一次通过）。
- PTI 单文件：`PTI_EXIT=0`，`error:`=0；PTI `13991` 行，`sorry` 仍为 3 行注释文字。
- `lake build`：`BUILD_EXIT=0`，`declaration uses 'sorry'`=0。
- `Check.lean`：`CHECK_EXIT=0`，`sorryAx`=0；
  三条新定理的 `#print axioms` 为 `[pnt_effective, propext, Classical.choice, Quot.sound]`
  （`pnt_effective` 是被保留的既有公理，经 §2gg6 的模型半边进入）。
- 提交后：`HEAD=e5d7065`，`dirty=0`，`untracked=4`。

### 仍然没有证明的东西（如实记录）

- **`Vmin_31_perron_axiom` 仍是公理**（`Chapter19_ZeroResidual.lean:644`），逐字未改、未削弱、未删除。
- `smoothLayer_o`、`centeredErrorPaperVertSingle_o`、`smoothCoeff_o`、`smoothCumSaving_o` 均未证明。
- 未证明的 `axiom`/`opaque` 声明仍为 15 条，`git diff a2adc79..HEAD -- Goldbach/` 里
  `^[+-]\s*(axiom|opaque)` 的行数为 0。
- **剩下的全部内容是算术相消，不是解析围道**。三条已核实的旁证：
  1. 仓库 `PerronTypeIReduction.lean:713` `Vmin_31_perron_axiom_iff_spectral` 已把公理语句
     改写成**一个纯有限和** `Σ_{q ∈ convBox N} Λ₃(N,q.2)·e1Coeff N (q.1−q.2)·κ(N,q.1−N) − R1 N = o(N/L)`，
     里面没有任何围道积分、留数或 Laplace 变换。
  2. 仓库 `convDiagL1Diag_o` 的注释明确写道：这是
     「`perronHSegL1_o` 型解析输入无法提供的相消」。
  3. `smoothCoeff_o` 要求的点态包络满足 `kappaL1Major N · E N = o(N/L)`，
     即 `E N = o(N/(P·L³))`；而 `convDiag N M` 的无相消上界
     `Σ_{m+n=M} ‖Λ₃(N,m)‖·‖ρ(n)‖ ≤ Σ_m ‖Λ₃(N,m)‖ ≤ N(1+log(N+1))⁴`
     比它大一个 `P·L⁷` 量级。竖直边的长度恰为 `2T`，`1/T` 正好抵消，
     所以 §2gg12 那套粗框界在这里用不上。

### 死路与修正

- 本阶段没有新的死路；`squeeze_zero_norm'` 的两向方向用 `iff` 的两个 `.1`/`.2` 直接拼接即可。

## §2gg19a — 论文 Prop 18.4b 的数值核心：VK 节省首次被独立构造（commit `eb3908a`）

### 做了什么

§2gg18 把剩余内容定位成一条命题（`smoothLayer_o`），并指出论文给它的证明是
Prop 18.4b 的点态界 `|ε_M| ≪ L^{O(1)}(M^{1−δ} + |M_1(U)|·L·log(1+N/M)/log²M)`，
其中 `δ = c(log M)^{−2/3}(log log M)^{−1/3}` 是 Vinogradov–Korobov 指数
（`Goldbach.txt:2470–2517`）。此前仓库里只有 `vkDelta`（:9918，`max 1` 截断版），
**它的全部作用是定义域安全**：没有任何定理把 `N^{1−δ}` 与 `P = e^{L^{1/4}}` 比较过。
本阶段按论文思想把这一解析内核真正构造出来（PTI:13991–14251）：

- `vkCore N = L^{1/3}/(log L)^{1/3}`，`vkDeltaN c N = c/(L^{2/3}(log L)^{1/3})`
  （:14005/:14009，论文的 `δ` 原样，不做截断，只在 `1 < logN N` 时使用）。
- `vkDeltaN_mul_logN : vkDeltaN c N · logN N = c · vkCore N`（:14033）
  —— **记账恒等式**：`N^{−δ} = exp(−c·v(N))`，论文 `M^{1−δ} = M·e^{−c·v}` 的 Lean 形态。
- `vkCore_lower : 1 < logN N → (logN N)^{7/24}/8^{1/3} ≤ vkCore N`（:14057）
  —— 关键增长下界，用 `Real.log_le_rpow_div`（ε=1/8）把 `(log L)^{1/3}` 吃掉；
  推论 `tendsto_vkCore_atTop : vkCore → ∞`（:14101）。
- `prop184bQ k c N = P·L^k·N^{1−δ}/(N/L)`，`prop184bQ_eq_exp`（:14124）把它写成
  单一指数 `exp(prop184bExp k c N)`，`prop184bExp = L^{1/4} + (k+1)log L − c·vkCore N`。
- `tendsto_prop184bExp_atBot`（:14156）：**论文的 `≫` 在这里成立**——
  `L^{1/4} + (k+1)log L ≤ (c/2)·vkCore N` 最终成立，于是指数 `≤ −(c/2)vkCore N → −∞`。
  注意 `L^{1/4} = log P`（`paramP_eq_exp_rpow` 是 `rfl`），所以这一步正是论文里
  「VK 指数 `L^{1/3}(log L)^{−1/3} ≫ L^{1/4} = log P`」那句话。
- `tendsto_prop184b_vk : P·L^k·N^{1−δ}/(N/L) → 0`（:14243）—— 归一化后的第一项，无条件定理。

### 门禁（提交前实测）

- 探针 `~/tmp/Check_xx1.lean`：`lake env lean` 无 `error:`，`sorry`=0。
- PTI 单文件：`grep -c '^Goldbach.*error'` = 0；PTI 由 `13991` 行增至 `14251` 行
  （`git diff` 为纯新增 260 行，未改动任何既有行）。
- `lake build`：`Build completed successfully (8801 jobs)`。
- `Check.lean`：`: error:`=0，`sorryAx`=0；六条新定理的 `#print axioms` 全部为
  `[propext, Classical.choice, Quot.sound]`（不含 `pnt_effective`，也不含任何未证明公理）。
- 提交后：`HEAD=eb3908a`，`dirty=0`，`untracked=4`；
  `^[+-]\s*(axiom|opaque)` 的新增行数为 0，各文件 `^axiom |^opaque` 计数与 HEAD 前逐字相同。

### 仍然没有证明的东西（如实记录）

- **`Vmin_31_perron_axiom` 仍是公理**（`Chapter19_ZeroResidual.lean:644`），逐字未改、未削弱、未删除。
  `smoothLayer_o`（:1927）、`centeredErrorPaperVertSingle_o`、`smoothCoeff_o`、
  `smoothCumSaving_o` 依然未证明；15 条未证明的 `axiom`/`opaque` 全部保留。
- **本阶段没有推进任何一条等价链，也没有消去任何公理**。它做的是论文的**另一侧**：
  Prop 18.4b 需要的界 `|ε_M| ≤ C(L^{O(1)}M^{1−δ} + |M_1(U)|L^{O(1)})` 本身
  **仍然没有被证明**——这里证明的是「若该点态界成立，则其归一化主项确实趋于 0」所需的
  全部解析算术（VK 项 `P·L^k·N^{1−δ}/(N/L) → 0`）。
- 下一段（§2gg19b）计划：论文的 `|M_1(U)|·P·L/(N/L)` 项（用 `abs_M1U_le : |M1U U| ≤ ⌈U⌉₊+1`
  与 `ceil_paramP_add_one_le_three_mul`，只需 `2L^{1/4} + (k+1)log L − L → −∞`，不需要 VK 节省），
  然后把两项合成 `prop184bSmoothPointwise` 的**形式陈述**与
  `smoothLayer_o_of_prop184b`（条件定理，点态界本身仍作为假设如实标出）。

### 死路与修正

- **危险写法**：`rw [rpow_split_two_thirds hpos]` 这类恒等式里 `logN N` 也出现在
  `Real.log (logN N)` 内部，`rw` 会把内层一起改掉，导致看似正确的目标被破坏。
  修正：只用 `(div_eq_iff hA).mpr ((rpow_split_two_thirds hx).trans (mul_comm _ _))`
  这种「在等式上运算」的形式，绝不 `rw` 一个 RHS 含被嵌套原子的恒等式。
- `Real.log_le_sub_one_of_pos`（`log x ≤ x − 1`）对 `(log L)^{1/3} ≤ L^{1/8}` 这类比较**太弱**，
  必须用 `Real.log_le_rpow_div (hx : 0 ≤ x) (hε : 0 < ε) : log x ≤ x^ε/ε`；
  它对 `x = 0` 也成立，所以 `logN 0` 的边界情形不额外产生假设。
- `mul_le_mul_of_nonneg_left h (le_of_lt (mul_pos hc2 (Real.rpow_pos_of_pos hLpos _)))`
  会因 `_` 处的指数无法消解而报 "don't know how to synthesize implicit argument"；
  必须把指数写成字面量 `((1:ℝ)/4)` 并先命名 `hXpos`。
- `Filter.Tendsto.congr'` 的 eventEq 方向是「旧函数 = 新函数」，所以要用
  `(prop184bQ_eq_exp k c N hN).symm`（`(exp ∘ f) N` 与 `exp (f N)` 由 beta 自动相等）。
- `norm_num` 证不出 `0 ≤ ↑k + 1`（`k` 自由），改 `positivity`；
  `field_simp` 已能闭合的重写链里再写 `ring` 会得到 "No goals to be solved"。
- 名字冲突：`vkDelta` 已被 :9918 的截断版占用，新增量命名为 `vkDeltaN`（并在注释里指明两者关系）。

## §2gg19b — Prop 18.4b 的第二项（`M_1` 项）无条件趋于 0（commit `a92f1cc`）

### 做了什么

§2gg19a 只处理了 Prop 18.4b 的 VK 项。论文该式的第二项是
`|M_1(U)|·L·log(1+N/M)/log²M`，在 `M ≍ N`、`U = P` 处归一化后是
`|M_1(P)|·P·L^k/(N/L)`（`Goldbach.txt:2470–2517`）。**这一项不需要任何零点 free 区域**，
只需要 `P = e^{L^{1/4}}` 相对 `N = e^{L}` 是指数小。新增 PTI:14252–14425：

- `abs_M1U_paramP_le : |M1U (paramP N)| ≤ 3 * paramP N`（:14268）
  —— 论文的 `|M_1(U)| ≪ P`，由既有 `abs_M1U_le : |M1U U| ≤ ⌈U⌉₊ + 1`（:12994）
  与 `ceil_paramP_add_one_le_three_mul`（:13621）直接相接。
- `prop184bQ2 k N = |M_1(P)|·P·L^k/(N/L)`（:14276），
  `prop184bQ2_le_mid`（:14292）把它放大成 `3 P² L^k L/N`，
  `prop184bQ2_mid_eq_exp`（:14319）合成单指数
  `3 exp (2L^{1/4} + (k+1)log L − L)`（:14280 的 `prop184bExp2`）。
- `tendsto_prop184bExp2_atBot`（:14348）：`2L^{1/4} + (k+1)log L ≤ L/2` 最终成立。
  全程只用 `Real.log_le_rpow_div`（`log x ≤ x^ε/ε`）与
  `Real.rpow_le_rpow_of_exponent_le`（`L^{1/4} ≤ L^{1/2}`，`1 ≤ L`），
  以及 `(logN N)^{1/2} → ∞`（`tendsto_rpow_atTop`）——不依赖 VK，也不依赖 `pnt_effective`。
- `tendsto_prop184b_m1u`（:14404）：用 `squeeze_zero'` 得 `prop184bQ2 k N → 0`。
- `tendsto_prop184b_sum`（:14420）：**论文 Prop 18.4b 归一化主项的两项之和
  `P·L^k·N^{1−δ}/(N/L) + |M_1(P)|·P·L^k/(N/L) → 0`**，是本阶段最终的无条件定理。

### 门禁（提交前实测）

- 探针 `~/tmp/Check_xx2.lean`：`: error`=0，`sorry`=0。
- PTI 单文件：`: error`=0；PTI 由 `14251` 行增至 `14426` 行（纯新增）。
- `lake build`：`Build completed successfully (8801 jobs)`。
- `Check.lean`：`: error`=0，`sorryAx`=0；五条新定理的 `#print axioms` 全部为
  `[propext, Classical.choice, Quot.sound]`。
- 提交后 `HEAD=a92f1cc`，`dirty=0`，`untracked=4`；
  `git diff` 中 `^+.*(axiom|opaque)` 行数为 0。

### 仍然没有证明的东西（如实记录）

- `Vmin_31_perron_axiom`（`Chapter19_ZeroResidual.lean:644`）与其余 14 条未证明声明原样保留。
- **关键缺口没有被本阶段填上**：上面证明的是「若论文的误差项 `ε_M` 满足 Prop 18.4b 的
  点态界，那么该界的归一化主项趋于 0」。`ε_M` 自身的点态界——即
  `‖smoothDiffCoeff N M‖ ≤ C(L^A·M^{1−δ} + |M_1(P)|·L^B)`——**仍然是空的**。
  §2gg19c 计划把这条点态界写成 `Prop`（记为 `prop184bEpsilonPointwise`），
  并证明 `prop184bEpsilonPointwise → smoothLayer_o`（用既有
  `smoothLayer_o_of_sum_norm_o` :1972 与 `sum_abs_kappa_Icc_le`
  （`Chapter18c_TypeIPerron.lean:947`）配合本阶段的两条 `Tendsto`），
  从而得到「论文的解析输入 ⟹ 公理语句」这一条**真正的归约定理**。
  点态界本身会如实标注为未证明。

### 死路和修正

- **`rw` 的嵌套吞噬**：`rw [h3]`（`h3 : logN N = Real.exp (Real.log (logN N))`）会把
  `2 * (logN N)^{1/4}`、`Real.log (logN N)` 里的 `logN N` 一起替换掉，目标瞬间面目全非。
  修正：这类「原子级」恒等式**只在抽象变量上**使用（本阶段的
  `private lemma exp_prod_div (a b d : ℝ)`），或者用 `show`/`trans_eq` 在整项层面拼接。
  只有形如 `L^k * L`、`(paramP N)^2`、`(N:ℝ)` 这种复合模式才可以直接 `rw`。
- `pow_succ` 的方向：`← pow_succ (logN N) k` 把 `L^k * L` 收成 `L^(k+1)` ✓；
  正向 `rw` 会拆反。
- `Real.log_le_log (hx : 0 < x) (hxy : x ≤ y)` 给 `≤`，`Real.log_lt_log` 给 `<`；
  本阶段 `N ≥ 2` 只能取 `2 ≤ N`，所以必须用 `log_le_log` + `Real.log_pos (1 < 2)` 拼 `0 <`。
- `have h : T := simpa using e` 非法（`simpa` 是 tactic），必须写 `:= by simpa using e`。
- `Tendsto.add` 的结论是 `nhds (0 + 0)`，与 `nhds 0` 不是同一个 term，需 `simpa using`。
- `rw` 链已经闭合目标后再写 `congr 1`/`ring` 会得到 "No goals to be solved"；
  逐段编译、按报错删多余收尾比一次写完更省时间。

## §2gg19c —— 论文 Prop 18.4b 的显式归一化包络接入 `smoothCoeff_o` 链

提交：`e688d11`（代码）。改动文件只有 `Goldbach/PerronTypeIReduction.lean`，
14425 → 14637 行（+212），`git diff -U0 | grep -c '^-[^-]'` = 0（纯新增）。

### 做了什么

Appendix B `:3673` "Derivation (explicit)" 与 `:3675-3685` 的
`N^c P L²/T = o(N/L²)` 那一行需要一个**具体**包络 `E`。本节按论文的记法把它写成

```
prop184bEnvelope c C A B N = C · (L^A · N^{1−δ_c(N)} + L^B · |M_1(P)|)
```

并落 10 条声明（2 个 def + 8 个 lemma/theorem）：

| 声明 | 内容 | 是否用到未证明公理 |
| --- | --- | --- |
| `vkCore_eq_deltaFac_logN` | `vkCore N = deltaFac (logN N)`，`rfl` | 否 |
| `prop184bEnvelope_nonneg` | 包络非负（对全体 `N`，含 `N = 0,1`） | 否 |
| `rpow_one_sub_vkDeltaN_eq` | `N^{1−δ_c(N)} = N·e^{−c·v(N)}`，幂形式 ↔ 指数形式 | 否 |
| `kappaL1Major_le_ten_mul` | `kappaL1Major N ≤ 10·P·L²`（显式常数） | 否 |
| `tendsto_kappaL1_mul_prop184bEnvelope` | **无条件**：`kappaL1Major·E = o(N/L)` | 否 |
| `prop184bPointwise` | 论文 Prop 18.4b 的点态内容，**只作为陈述** | — |
| `smoothCoeff_o_of_prop184bEnvelope` | 点态界 ⟹ `smoothCoeff_o` | 否 |
| `prop184bPointwise_of_paperShape` | 既有 paperShape 点态界 ⟹ 本节形式 | 否 |
| `Vmin_31_perron_stmt_of_prop184bEnvelope` | 点态界 ⟹ 公理的**结论语句** | 是（`pnt_effective`） |

技术路径：`kappaL1Major_le_ten_mul` 用 `2/π ≤ 1`、`log_add_one_le_two_logN`、
`one_le_logN` 直接放缩（**不**经过既有的 `kappaL1Major_le_exp_mul_log_sq`），
把目标压成 `10·C·(prop184bQ (A+2) c N + prop184bQ2 (B+2) N)`，
再交给 §2gg19a 的 `tendsto_prop184b_vk` 与 §2gg19b 的 `tendsto_prop184b_m1u`
做 `squeeze_zero'`。`smoothCoeff_o` 的 `∀ C₀` 那一格由
`Tendsto.const_mul` + `mul_div_assoc'` 逐点搬运，不需要额外假设。

### 门禁（提交前实测）

- `lake env lean Goldbach/PerronTypeIReduction.lean`：`: error` = 0，`sorry` = 0；
- `lake build`：`Build completed successfully (8801 jobs)`；
- `lake env lean Check.lean`（现 628 行，含 7 条新 `#print axioms`）：
  `: error` = 0，`sorryAx` = 0，共 491 条 depends-on-axioms 记录；
- 新增 8 条 lemma/theorem 的 `#print axioms`：其中 7 条为
  `[propext, Classical.choice, Quot.sound]`；
  `Vmin_31_perron_stmt_of_prop184bEnvelope` 额外含 **`pnt_effective`**，
  它来自既有下游 `Vmin_31_perron_of_smooth_route`，**不是**本阶段引入；
  关键是它**不含** `Vmin_31_perron_axiom`；
- `grep -hc '^axiom\|^opaque' Goldbach/*.lean` 求和 = 28，`git show HEAD~…` 基线同为 28；
  `git diff` 里含 `axiom|opaque` 的 `+` 行只有 1 处，是我写的中文文档串提到
  `Vmin_31_perron_axiom` 这个名字，不是新的公理声明；
- `git status --porcelain` 仍是恰好 4 个 untracked
  （`Chapter12n_VminMajor.lean.bak`、`Check.lean`、`Goldbach/_frag2.lean`、
  `Goldbach/_frag_remainder.lean`）。

### 仍然没有证明的东西（如实记录）

1. **`Vmin_31_perron_axiom` 一条都没有被消去**，15 条未证明 `axiom`/`opaque` 全部逐字保留。
   本阶段产物仍是"归约 + 无条件垫片"，不是证明。
2. `prop184bPointwise` 本身没证。它是 `smoothDiffCoeff` 的点态上界，
   在论文里由围道移动 + `1/ζ` 残差估计给出；本仓库目前只能把它当假设用。
3. 重要发现（修正了本阶段的定位）：仓库里**早就存在**同一条归约链
   —— `prop184b_smoothLayer`（`PerronTypeIReduction.lean:10168`）、
   `hpt_of_prop184b`（:10247）、`smoothCoeff_o_of_prop184b`（:10328）、
   `smoothLayerSum_o_of_prop184b`（:10335）、`Vmin_31_perron_of_prop184b`（:10340）、
   以及 `smoothCoeff_o_of_paperShape`（:9717）。
   所以"点态界 ⟹ smoothCoeff_o"**不是新结果**；我最初的命名
   `smoothCoeff_o_of_prop184b` 直接撞车，已改名并把本阶段重新定位为
   (a) 衰减半边的**第二条独立证明**（不借 `eventually_rpow_one_sub_vkDelta_le_paperShape`
   与 `kappaL1Major_le_exp_mul_log_sq`，因此可当作对既有估计的交叉校验）、
   (b) `prop184bPointwise_of_paperShape` 说明新形式不比既有假设更强、
   (c) `vkCore = deltaFac∘logN` 说明 §2gg19a 与 §2ae 用的是同一个 VK 核。
   这三条都是"整理与校验"，不是数学进展。
4. 换言之：§2gg19a/§2gg19b/§2gg19c 三个阶段合起来把论文 Prop 18.4b 的
   **归一化主项衰减**做成无条件 Lean 定理，但目标（消去 `Vmin_31_perron_axiom`）
   没有向前推进一格。

### 死路和修正

- `mul_le_mul_of_nonneg_left hsq (by positivity)`：想把 `2/π ≤ 1` 乘进去，
  但期望型是 `2/π·X² ≤ 1·X²`（左因子不同），必须用 `mul_le_mul_of_nonneg_right hpi _`。
- `Real.rpow_nat_cast` 在本 Mathlib 快照里不存在，正确名字是
  `Real.rpow_natCast`（大写 C），且**不要** `.symm`：
  它本身就是 `x ^ (n : ℝ) = x ^ n`，`rw [← h] at h` 会找不到模式。
- `unfold prop184bEnvelope` 只在"目标里还有 `prop184bEnvelope`"时才成立；
  我把待证型别预先展开了，于是 `unfold` 报 "failed to unfold"、
  随后的 `rw [h2] at h1` 又因为 `h1` 里是折叠形态而 "did not find an occurrence"。
  修法：`unfold prop184bEnvelope at h1`，其余 `have` 保持展开形态。
- `convert hX.const_mul C₀ using 1` 会额外留下子目标 `𝓝 0 = 𝓝 (C₀ * 0)`；
  改成显式 `have h2 := hX.const_mul C₀` + `rw [h3, mul_zero] at h2` 更省一轮。
- `ring` 处理不了 `a * (b / c)` 与 `a * b / c` 的差异，用 `mul_div_assoc'`；
  `mul_add` 之后两侧结合顺序不同，补 `simp only [mul_assoc]` 再
  `le_add_of_nonneg_right (by positivity)`。
- `field_simp` 已经把 `h4` 闭合，再写 `ring` 得到 "No goals to be solved"。

## §2gg19d — 18.4b 骨架的渐近比较，以及 `constC0` 障碍的形式化

commit `f639259`，新增在 `Goldbach/PerronTypeIReduction.lean:14637-14759`
（段头注释 `:14637`，全部在 `namespace Goldbach.TypeIReduction` 内），+128 行 / 0 删除。

### 做了什么

| 声明 | 行号 | 陈述（口语） | 用了未证明的公理/假设？ |
| --- | --- | --- | --- |
| `eventually_prop184bQ_lt` | :14654 | §2gg19a 的归一化量 `prop184bQ k c N` 最终小于任意 `a > 0` | 否（只接 `tendsto_prop184b_vk`） |
| `pole_div_logN_pos` (private) | :14661 | `N ≥ 3 ⟹ 0 < N/logN N` | 否 |
| `pole_hWD` (private) | :14666 | `(N/L)·prop184bQ k c N = P·L^k·N^{1−δ_c(N)}`（骨架恒等式） | 否 |
| `pole_le_mul_Q` (private) | :14678 | `C·L^k·N^{1−δ} ≤ C·(N/L)·prop184bQ k c N` | 否 |
| `eventually_Psaved_lt_div_logN` | :14697 | `C·P·L^k·N^{1−δ_c(N)} < N/L` 最终成立（连 `P=arcCutoff` 放大因子都吃掉） | 否 |
| `poleTerm_eq_mul_div_logN` | :14727 | `|constC0|/L·N = |constC0|·(N/L)` | 否 |
| `eventually_poleTerm_gt_savedShape` | :14738 | **障碍**：`constC0 ≠ 0` ⟹ 对任意 `k`、`C ≥ 0`、`c > 0`，最终 `C·L^k·N^{1−δ_c(N)} < |constC0|·N/L` | 唯一假设是 `hC0 : constC0 ≠ 0`（`constC0` 是 `Chapter18_PoleCancellation.lean:56` 的 `opaque`，既未证为 0 也未证非 0） |

数学内核（对齐论文 `Goldbach.txt` Appendix B.2/B.3 与 Prop 18.4b `:2452-2517`）：
18.4b 的节省来自 Vinogradov–Korobov 指数
`deltaFac L = L^{1/3}/(log L)^{1/3} ≫ (log L)^{1/4} = log P`，
所以 `N^{δ_c(N)} = e^{c·vkCore N}` 高于 `L` 的任何幂，`N/L` 一侧
`C·P·L^{k+1}·e^{−c·vkCore L}` 一致趋于 0（这正是 `eventually_Psaved_lt_div_logN`）。
反过来 `difference_term_coefficient_bound`
（`Chapter18_PoleCancellation.lean:2793`）的右端含 pole layer 那一格
`|constC0|/logN N·M`，在 `M = N` 处是 `|constC0|·(N/L)` —— 与归一化尺度**同阶**，
比 18.4b 形状高出整整 `N^{δ_c(N)}/L^{k−1}` 的量级。

### 门禁（提交前实测）

* `lake env lean Goldbach/PerronTypeIReduction.lean`：`: error` = 0，`sorry` = 0。
* `lake build`：`Build completed successfully (8801 jobs)`（日志 `~/tmp/build_2gg19d.log`）。
* `lake env lean Check.lean`：`: error` = 0，`sorryAx` = 0，
  `depends on axioms` 行数 491 → **495**（新增 4 条公开定理），
  4 条全部是 `[propext, Classical.choice, Quot.sound]`，
  **不含** `Vmin_31_perron_axiom`。
* 三条 `private lemma` 从 `Check.lean` 里不可见（private 名字在模块外被 name-mangle），
  所以它们的 `#print axioms` 只在 PTI 单文件那次运行里成立；`Check.lean:636` 留了一行注释说明。
* `grep -hc '^axiom\|^opaque' Goldbach/*.lean` 合计 **28**，与提交前一致（未删、未削弱）。
* `git status --porcelain` 恰好 4 个 untracked：
  `Chapter12n_VminMajor.lean.bak`、`Check.lean`、`Goldbach/_frag2.lean`、`Goldbach/_frag_remainder.lean`。

### 仍然没有证明的东西（如实记录）

* **本阶段没有消去任何公理**，`Vmin_31_perron_axiom`
  （`Chapter19_ZeroResidual.lean:644`）、`smoothCoeff_o`、`smoothLayer_o`、
  `smoothCumSaving_o`、`prop184b_smoothLayer(_paper)`、`prop184bPointwise`
  等仍全部未证；§2gg19c 的 `Vmin_31_perron_stmt_of_prop184bEnvelope`
  依旧是"条件式"归约。目标没有前进一格。
* 障碍引理的**限度**要说清楚：它约束的是
  `difference_term_coefficient_bound` 右端那一格（一个**上界**的形状），
  不是 `‖epsilonMPole N M‖` 的下界。`|constC0|·N/L ≤ RHS` 只说明"这套逐格
  三角形不等式产生的界太松"，并**不**构成
  `prop184bPointwise` 的不可能性证明 —— 真实的 `epsilonMPole` 可能因为
  `residuePhi N 2` 的形状而远小于那一格。所以正确的结论是：
  "若要用 §2gg19c 的 `prop184bEnvelope` 形状拿下 18.4b，就不能只靠
  `difference_term_coefficient_bound`，必须显式用到 pole layer 的相消"
  —— 这是对我们自己证明策略的限制，不是对定理的限制。
* `constC0` 是 `opaque`（`Chapter18_PoleCancellation.lean:56`），仓库里没有任何
  等式刻画它，因此 `constC0 = 0` 与 `constC0 ≠ 0` 都不可证；`eventually_poleTerm_gt_savedShape`
  只能以 `hC0` 为条件。论文 `Goldbach.txt` 在 B.3 处是把 `s = 2` 的留数与
  `zeroResidue`/主项一起做相消来处理，仓库里对应的相消陈述
  （`Chapter18_PoleCancellation.lean` 的 pole cancellation 主线）仍未接进
  `smoothDiffCoeff = convDiag − zeroResidueCoeff − epsilonMPole`
  （`Chapter19c_V31Difference.lean:31`）这一层。

### 死路和修正

* `sed -i 's/\ble_mul_Q\bpole_le_mul_Q/g'` 少了一个 `/` 定界符 ⟹
  `sed: unknown option to 's'`，整条 `&&` 链（重命名 + 扫描）静默没执行。
  教训：批量重命名一律用 python `re.sub`，且把扫描和改写分成两条命令。
* `field_simp [ne_of_gt hD]`（只给 `(N:ℝ)/logN N ≠ 0`）留下
  `logN N * P * L^k / logN N = P * L^k` ⟹ 必须同时喂 `logN N ≠ 0`：
  `have hL : (logN N : ℝ) ≠ 0 := (logN_pos_of_two_le _).ne'`。
* 本快照里是 `div_le_div_iff₀`（正分母版），`div_le_div_iff` 不存在
  （`error(lean.unknownIdentifier)`）。
* `mul_le_mul_of_nonneg_left` 第二参是"乘子非负"（`0 ≤ C`），不是"整个乘积非负"；
  传 `0 ≤ C·W` 报 type mismatch。乘子方向也要看清楚：`W ≤ P·W` 用
  `le_mul_of_one_le_left hW hp`（`1 ≤ paramP N`），直接传 `0 ≤ W` 会得到错误目标。
* 最后一步想要严格 `<`，但 `|constC0|/(C+1)` 的估计只给 `≤`，且 `C = 0` 时严格性会崩；
  改成把 `prop184bQ` 的阈值取 `|constC0|/(2·(C+1))`，得到
  `≤ (|constC0|/2)·(N/L) < |constC0|·(N/L)`（用 `half_lt_self` + `mul_lt_mul_of_pos_right`），
  对 `C = 0` 也成立。

> 更正：上一条文档 commit（`acd6cf8`）的 message 里写 "9153 → 9246" 是错的，
> 实测 `AUDIT_ASSUMPTIONS.md` 为 **9236** 行（+83）。代码 commit `f639259` 的数字无问题。

## §2gg19e — 18.4b envelope 尺度上 `smoothDiffCoeff` ↔ `paperEpsilonSmooth` 的双向桥

commit `4137662`（代码）+ 本 commit（文档）。与前三次不同，这次**不改**
`Goldbach/PerronTypeIReduction.lean`，而是新开模块
`Goldbach/PerronTypeIEnvelope.lean`（276 行，`namespace Goldbach.TypeIReduction.T31e`，
`import Goldbach.PerronTypeIReduction`），并在 `Goldbach.lean:70` 加一行 import。
理由：PTI 已到 14765 行，单文件再涨会拖慢每次增量编译；新模块只编 2.7 s。

### 做了什么

| 声明 | 行号 | 陈述（口语） | 用了未证明的公理/假设？ |
| --- | --- | --- | --- |
| `env_base_nonneg` (private) | :52 | 包络括号内基项 `L^A·N^{1−δ} + L^B·|M₁(U)| ≥ 0`（`positivity` 认不出 `Real.rpow` 那格，手搓） | 否 |
| `envelope_mono_A` (private) | :61 | `prop184bEnvelope` 对第一格指数 `A` 单调（需 `L ≥ 1`、`C ≥ 0`） | 否 |
| `envelope_mono_B` (private) | :78 | 对第二格指数 `B` 单调（同上） | 否 |
| `envelope_mono_C` (private) | :93 | 对常数 `C` 单调 | 否 |
| `le_add_self_left` (private) | :100 | `0 ≤ x ⟹ y ≤ x + y`（`add_le_add_left` 的镜像） | 否 |
| `envelope_add` (private) | :105 | `E(c,C,A,B) + E(c,D,A,B) ≤ E(c,C+D,A,B)` | 否 |
| **`exists_zeroResidue_le_envelope`** | :117 | 零点层那一格**无条件**就有 18.4b envelope 形状：`∃ C₀>0, ‖zeroResidueCoeff N M‖ ≤ prop184bEnvelope c C₀ ⌈C₀⌉ 0 N`（`2 ≤ M ≤ 2N`） | 否。`#print axioms` = `[propext, Classical.choice, Quot.sound]`，**连 `pnt_effective` 都不需要**（只接 PTI:11082） |
| `toNat_range` (private) | :149 | `j ∈ Icc (2−N) N ⟹ 2 ≤ ((N:ℤ)+j).toNat ≤ 2N` | 否 |
| **`prop184bPointwise_of_paperEpsilonSmoothEnvelope`** | :175 | `paperEpsilonSmooth` 的 envelope 点态界 ⟹ `prop184bPointwise`（PTI:14563），常数 `C₀+C₁`、指数 `(max A₁ ⌈C₀⌉, max B₁ 1)` | 唯一假设就是那条 envelope 点态界 `h`；`hz` 一类 side 假设**不存在** |
| **`paperEpsilonSmoothEnvelope_of_prop184bPointwise`** | :221 | 反方向：`prop184bPointwise` ⟹ `paperEpsilonSmooth` 的 envelope 点态界 | 唯一假设是 `prop184bPointwise` 本身 |
| **`Vmin_31_perron_stmt_of_paperEpsilonSmoothEnvelope`** | :266 | 于是 `Vmin_31_perron_axiom` 的**语句**（`Tendsto ‖VminComp (majorArcs N) N 3 1 − R1 N‖/(N/logN N) = 0`）由 `paperEpsilonSmooth` 的一条 envelope 点态界得出 | 继承既有链的 `pnt_effective`；**不含** `Vmin_31_perron_axiom`、不含 `sorryAx` |

数学内核：`prop184bEnvelope c C A B N = C·(L^A·N^{1−δ_c(N)} + L^B·|M₁(U)|)`（PTI:14439）
的**第一格**与 §2abl 的 `zeroResidue_paperShape`（PTI:10441）右端
`C·L^C·N·e^{−c·deltaFac L}` 逐字相等——靠 `vkCore_eq_deltaFac_logN`（rfl）与
`rpow_one_sub_vkDeltaN_eq`（PTI:14455）做 `N·e^{−c·deltaFac L} = N^{1−δ_c(N)}` 的幂/指数互换；
唯一损失是把实数指数 `C` 上取整成 `⌈C⌉`（需 `L ≥ 1`，用 `eventually_logN_ge 1` :7709），
第二格则白拿一个 `L⁰·|M₁(U)| ≥ 0` 的空位。于是
`smoothDiffCoeff = paperEpsilonSmooth − zeroResidueCoeff`（PTI:10409）造成的那一格
在 envelope 尺度上**自动**被吸收，剩下就是两次 `max` 单调 + `envelope_add` 合并。
对齐论文：Prop 18.4b 显示式 `Goldbach.txt:2452-2517`，Appendix B 的取用点 `:3673`
与 `:3675-3685`。

### 门禁（提交前实测）

* `lake build Goldbach.PerronTypeIEnvelope`：`Built (2.7s)`，`: error` = 0。
* `lake build`（全量）：`Build completed successfully (8802 jobs)`（原 8801 + 新模块；
  `Goldbach` 根模块 2.2 s）。日志 `~/tmp/build_env1.log`、`~/tmp/build_full1.log`。
* `grep -c sorry Goldbach/PerronTypeIEnvelope.lean` = **0**；全仓 `sorry` 命中 4 处，
  全是 docstring 里的散文（PTI:8943/:10835/:11081、Chapter19_ZeroResidual.lean:577）。
* `#print axioms`（`~/tmp/AxEnv.lean`）：`exists_zeroResidue_le_envelope`、
  `prop184bPointwise_of_paperEpsilonSmoothEnvelope` = `[propext, Classical.choice, Quot.sound]`；
  `Vmin_31_perron_stmt_of_paperEpsilonSmoothEnvelope` = `[pnt_effective, propext, Classical.choice,
  Quot.sound]`。三条都**不含** `Vmin_31_perron_axiom`，也不含 `sorryAx`。
* `grep -hc '^axiom\|^opaque' Goldbach/*.lean` 合计仍 **28**（未删、未削弱、未新增）。
* `bash verify.sh`：`FAILED: 6 of 115`。这是**既有状态**，不是本次引入：
  `SHA256_MANIFEST.txt` 描述的是发布归档，本分支早已与它分叉
  （`git show HEAD:Goldbach.lean` 的哈希也与 manifest 不符，且 manifest 里根本没有
  `PerronTypeIReduction.lean`）。`§2gg19c/d` 同样没有更新 manifest，这里保持一致。
* 3 条 `linter.unusedVariables` 警告（`:93 hC`、`:117 hc`、`:149 hN`）：这些 binder 是
  陈述形状的一部分（`c > 0`、`N ≥ 2` 在别的 18.4b 引理里都要用），保留但不被证明引用。
  全仓同类警告 660 条，与既有风格一致，不做处理。

### 仍然没有证明的东西（如实记录）

* **本阶段没有消去任何公理**，也没有让目标前进一格：
  `Vmin_31_perron_axiom`（Chapter19_ZeroResidual.lean:644）、`prop184b_smoothLayer_paper`
  （PTI:10422）、`prop184b_smoothLayer`（PTI:10168）、`prop184bPointwise`（PTI:14563）、
  `smoothCoeff_o`、`smoothLayer_o` 仍全部未证。
* **重复劳动要说清楚（重要）**：既有链 `Vmin_31_perron_of_prop184b_paper`（PTI:10632）
  吃 `(h : prop184b_smoothLayer_paper c) (hz : zeroResidue_paperShape c₂)`，而 `hz` 早在
  PTI:11082 就无条件证好了——所以"`prop184b_smoothLayer_paper` 单假设 ⟹ `Vmin_31_perron_axiom`
  的语句"这条能力**本来就存在**。§2gg19e 的第 5 步只是把同一落点换到 envelope 形状的假设上。
* 因此本节**真正新增**的只有第 1、3、4 步：零点层的 envelope 形式（:117），以及
  `prop184bPointwise ⟺ paperEpsilonSmooth-envelope` 这个**双向**桥。后者的价值在于
  PTI:10377-10378 明确写着"§2abk 的 `prop184b_smoothLayer` 与 `prop184b_smoothLayer_paper`
  之间的蕴含关系未被声称"，而这里在 envelope 尺度上把蕴含证成了定理（两个方向都有）。
* **当时仍未比较的两件事**：(a) 我的 envelope 假设（以 `N` 为尺度，`N^{1−vkDeltaN c N}`）与
  论文忠实形式 `prop184b_smoothLayer_paper`（以 `M` 为尺度，`M^{1−vkDelta c M}` 再乘
  `log(1+N/M)/log M²`）谁更强——本节两个方向都没证。(b) 若要从 (a) 的论文形式推出我的形式，
  需要 `x ↦ x^{1−vkDelta c x}` 在 `[2, 2N]` 上的单调性以及 `log(1+N/M)/log M² ≤ O(L)`。
  → **下一步（§2gg19f）已把 (a) 的论文形式 ⟹ envelope 这一个方向证好了**，见下一节；
  但它没有走 (b) 那条单调性路线，而是绕道既有的 `hpt_paper`。

### 死路和修正

* `exact hB₀` 报 `type mismatch, hB₀ has type 1 ≤ max B₁ 1 but is expected to have type
  Nat.le 0 (max A₁ A₀)`：`envelope_mono_B` 的第 5 参是**第二格指数**的序，零点层那一格指数是
  `0` 不是 `1`，所以要传 `Nat.zero_le _`；顺手把 `have hB₀ : (1 : ℕ) ≤ max B₁ 1 := by omega`
  改成 `:= le_max_right _ _`（`omega` 在这类 `max` 目标上是杀鸡用牛刀）。
* `(N : ℝ) ^ (1 - vkDeltaN c N) ≥ 0` 用 `by positivity` 失败（实数幂底数非负那条认不出），
  换 `Real.rpow_nonneg (Nat.cast_nonneg N) _`。
* 想把 `prop184bEnvelope c C₀ A₀ 0 N` 展成"只剩第一格"的形式是错的：`prop184bEnvelope` 的
  第二格是 `L^B·|M₁(U)|`，`B = 0` 时它是 `|M₁(U)|` 而**不是** `0`，所以右端永远多一项非负数。
  正确做法是保留两项、直接 `unfold prop184bEnvelope; rfl` 收口（:130-:132），
  用 `le_add_of_nonneg_right (by positivity)` 把多余的 `L^C₀` 项丢掉——那里曾经写过
  `· by simp; exact Nat.zero_le _`，`simp` 报 `done making progress` 卡在
  `¬¬(N : ℕ) ^ 0 = 1` 这种双重否定目标上，删掉 `simp` 即可。
* 文档 commit message 里的行号必须**实测**后再写：本模块加 docstring 前后差 14 行，
  `:103` → `:117` 这种漂移要同步改正文里的交叉引用。

## §2gg19f — 论文 Prop 18.4b 的**忠实形式** ⟹ 18.4b envelope 点态界（单向桥）

commit `181bdfc`。继续写在 `Goldbach/PerronTypeIEnvelope.lean` 里（276 → 365 行），
新 `namespace Goldbach.TypeIReduction.T31f`，段内 `open Goldbach.TypeIReduction.T31e`。
零新公理、零新假设。

### 做了什么

| 声明 | 行号 | 陈述（口语） | 用了未证明的公理/假设？ |
| --- | --- | --- | --- |
| `paperEpsilonSmoothEnvelope_of_prop184b_smoothLayer_paper` | :302 | `prop184b_smoothLayer_paper c`（PTI:10422，论文显示式）⟹ `∃ c₁ C₁ A₁ B₁, ‖paperEpsilonSmooth N (N+j).toNat‖ ≤ prop184bEnvelope c₁ C₁ A₁ B₁ N` | 唯一假设是论文显示式本身 |
| `prop184bPointwise_of_prop184b_smoothLayer_paper` | :345 | 论文显示式 ⟹ `prop184bPointwise`（PTI:14563，§2gg19c 的点态缺口） | 同上 |
| `Vmin_31_perron_stmt_of_prop184b_smoothLayer_paper` | :357 | 论文显示式单假设 ⟹ `Vmin_31_perron_axiom` 的语句，不碰 `zeroResidue_paperShape` | 继承 `pnt_effective` |

证明只有三段，全靠既有定理拼装：`hpt_paper`（PTI:10447，论文显示式 ⟹
`C₁·L^s·N·e^{−c₀·deltaFac L}`，其内部已用 `eventually_rpow_one_sub_vkDelta_le_paperShape`
PTI:10042 把 `M^{1−δ_c(M)}` 压成 `2N·e^{−c₀·deltaFac L}`）→ `rpow_one_sub_vkDeltaN_eq`
（PTI:14455）＋ `vkCore_eq_deltaFac_logN` 把 `N·e^{−c₀·deltaFac L}` 认成
`prop184bEnvelope` 的第一格 `N^{1−vkDeltaN c₀ N}` → `L^s ≤ L^{⌈s⌉}`（`eventually_logN_ge 1`）
＋ 第二格白拿 `L⁰·|M₁(U)| ≥ 0` 的空位。**代价**：衰减常数被换成
`c₀ = min(c/2, 1/2) ≤ 1/2`，指数 `s` 与常数 `C₁` 都是 `hpt_paper` 存在量词给的，不可控。

### 门禁（提交前实测）

* `lake build`（全量）：`Build completed successfully (8802 jobs)`，`: error` = 0。
* `grep -c sorry Goldbach/PerronTypeIEnvelope.lean` = **0**。
* `#print axioms`（`~/tmp/AxEnv2.lean`）：三条新定理全部 =
  `[pnt_effective, propext, Classical.choice, Quot.sound]`；
  **不含** `Vmin_31_perron_axiom`，不含 `sorryAx`。
* `grep -hc '^axiom\|^opaque' Goldbach/*.lean` 合计仍 **28**。
* 提交前后 `git status --porcelain` 仍是那 4 个既有 untracked 文件。

### 意义与限度（如实记录）

* 意义：把 §2gg19e 那条"envelope 点态界"假设**接回了论文原话**。现在整条形如
  `prop184b_smoothLayer_paper ⟹(19f) envelope ⟺(19e.3/19e.4) prop184bPointwise
  ⟹(19c) smoothCoeff_o ⟹ … ⟹ Vmin_31_perron_axiom 的语句`，
  即 §2gg19c/19e 引入的归一化形状**不比论文的 Prop 18.4b 更强**——这一点
  PTI:10377-10378 当年明确写着"未声称"，现在单向声称了。
* 限度：**没有消去任何公理**，目标一格没前进。`prop184b_smoothLayer_paper` 本身仍是
  一条 `def`（PTI:10422），从未被证明；`Vmin_31_perron_axiom`（Chapter19_ZeroResidual.lean:644）
  原封不动。既有链 `Vmin_31_perron_of_prop184b_paper`（PTI:10632）＋ PTI:11082 本就能
  从同一个假设落到同一结论，所以本节是**收口/对齐**，不是新能力。
* 反方向（`envelope ⟹ prop184b_smoothLayer_paper`）**不可比、也从未声称**：
  envelope 以 `N` 为尺度且第二格是 `L^B·|M₁(U)|`，论文显示式以 `M` 为尺度且多出
  `log(1+N/M)/log M²` 因子；从 envelope 推不回论文显示式里那个逐 `M` 的 `M^{1−δ_c(M)}`。

### 死路和修正

* `docstring` 不能贴在 `namespace` 前面：`unexpected token 'namespace'; expected 'lemma'`。
  段说明要写在 `namespace` **之后**、或改成 `/-! ... -/` 普通块注释。
* 同文件里的兄弟 namespace 之间**不自动 open**：`T31f` 直接引用 `T31e` 的公开定理报
  `Unknown identifier`。需要显式 `open Goldbach.TypeIReduction.T31e`（private 引理仍然看不见，
  这正是想要的隔离）。
* `rw [mul_assoc]` 修不成目标：`hpt_paper` 的右端是左结合的
  `((C₁·L^s)·N)·e`，与 `C₁·(L^s·(N·e))` 只是 `ring` 相等。做法是把
  `have heq : ... = ... := by ring` 单独写出来再 `rw [heq]`，
  而不是 `show` 硬拗形状。
* `rw [← heq]` 报 "Did not find an occurrence"：`prop184bEnvelope` 在目标里是**未展开**的，
  所以右边找不到模式。改成对**左边**（`hpt j hj` 的右端，形状已知）做改写，
  再 `exact (hpt j hj).trans h5`。
* 把结论里的衰减常数写成输入的 `c` 是错的（`prop184bPointwise c C₂ A₂ B₂` vs
  `prop184bPointwise c₁ C₂ A₂ B₂` type mismatch）：`hpt_paper` 给的是更小的 `c₀`，
  所以结论必须再套一层 `∃ c₁, 0 < c₁ ∧ …`，与既有 `prop184bPointwise_of_paperShape`
  的做法一致。

## §2gg20a — §2aaj 的固定横坐标被证明**取用不到**，换成序列横坐标

commit `3d7bf7e` + `e694472`。写进 `Goldbach/PerronTypeIEnvelope.lean`（365 → 602 行），新
`namespace Goldbach.TypeIReduction.T31g`。零新公理、零新 `sorry`。

### 出发点：一条**负**的结构性事实

§2aaj（PTI:5699-5797）把"模型竖线 `o(N/logN)`"归约到具名缺口 `perronHSegL1_o c`
（PTI:5757），消费者是 `vertSegAsym_model_line_o_of_perronHSegL1_o`（PTI:5764），它吃两条假设
`hc : (2 : ℝ) < c` 和 `hev : ∀ᶠ N in atTop, c ≤ perronC N`。而仓库里
`perronC N = 2 + Real.log (logN N) / logN N`（PerronD31.lean:6487），第二项 `→ 0`，
所以 `perronC N → 2`。于是对**任何固定** `c > 2`，`hc` 与 `hev` 不能同时成立：
`2 < c ≤ lim perronC = 2`。整条链（`norm_vertSegAsym_model_line_le` PTI:5719、
`norm_perronHSeg_pair_sub_le_L1` PTI:5737、`norm_vertSegAsym_model_line_le_L1` PTI:5748、
PTI:5764）在固定横坐标下是**空转**的——`perronHSegL1_o` 就算证出来也无处可放。
这条事实以前只在 AUDIT 的缺口清单里被登记为"未证"，从没被指出它其实**不可用**。

### 做了什么

| 声明 | 行号 | 陈述（口语） | 用了未证明的公理/假设？ |
| --- | --- | --- | --- |
| `tendsto_log_div_id_atTop` (private) | :386 | `log x / x → 0`（`x → ∞`），取自 `Real.isLittleO_log_id_atTop` | 否 |
| `tendsto_logL_div_L` (private) | :391 | `log L / L → 0`（`L = logN N → ∞`） | 否 |
| `perronC_tendsto_two` | :397 | `Tendsto perronC atTop (𝓝 2)` | 否 |
| `not_eventually_le_perronC` | :408 | `2 < c ⟹ ¬∀ᶠ N, c ≤ perronC N`（§2aaj 假设矛盾） | 否 |
| `one_lt_log_three` / `one_lt_logN` (private) | :422 / :428 | `1 < log 3`（`e < 3`）；`3 ≤ N ⟹ 1 < logN N` | 否 |
| `perronChalf` | :434 | `2 + log L/(2L)`：落在 `(2, perronC N]` 里的序列横坐标 | 否 |
| `perronChalf_admissible` | :437 | `3 ≤ N ⟹ 2 < perronChalf N ≤ perronC N`（strip 非空） | 否 |
| `perronHSegL1_seq_o` | :465 | **新具名缺口**：两条水平段在 `[c N, perronC N]` 上的 `L¹` 质量 = `o(N/L)` | 它自身未证，但假设**可满足** |
| `norm_vertSegAsym_model_line_le_L1_seq` | :476 | 把 PTI:5748 逐 N 实例化到序列横坐标 | 否 |
| `vertSegAsym_model_line_o_of_perronHSegL1_seq_o` | :492 | 序列缺口 ⟹ 模型竖线 `‖vertSegAsym …‖ / (N/L) → 0` | 只用既有 `pnt_effective` |
| `vertSegAsym_model_line_perronChalf_o` | :550 | 上一条在 `c = perronChalf` 处的具体形式（假设已核实非空） | 同上 |
| `div_two_mul` (private) | :561 | `x/(2y) = 2⁻¹·(x/y)` 对**一切** `x y` 成立（含 `y = 0`，因 `0⁻¹ = 0`） | 否 |
| `tendsto_logL_div_twoL` | :566 | `log L/(2L) → 0` | 否 |
| `perronChalf_tendsto_two` | :576 | `perronChalf N → 2`（替代横坐标同样贴着极点线） | 否 |
| `perronChalf_width` | :583 | `perronC N − perronChalf N = log L/(2L)`（恒等式） | 否 |
| `perronChalf_width_tendsto_zero` | :592 | 条宽 `→ 0`：围道移动只发生在离 `Re s = 2` 趋于 0 的距离上 | 否 |
| `perronChalf_width_pos` | :598 | `N ≥ 3 ⟹` 条宽**严格为正**：strip 非退化 | 否 |

关键技巧：`perronChalf_admissible` 的右半不需要任何 `inv` 单调引理，只要
`log L/(2L) = (1/2)·(log L/L)`（`field_simp` 一步给出）＋ `mul_le_mul_of_nonneg_right`。

薄条的意义：序列横坐标版相对固定横坐标版**唯一的收益**就是条宽变成
`log L/(2L) → 0`。因此若水平段上有逐点界 `‖tildeD31 N s‖·‖residuePhi N s‖ ≤ B N`，
`L¹` 质量至多 `B N·log L/(2L)`，缺口只需 `B N = o(N/log L)`（比固定宽度少一个 `L`）。
**更正**：本小节初稿曾写"逐点界 → 区间积分界需要 `setIntegral.integral_mono_on` 的可积侧条件、而仓库里没有 `tildeD31` 的连续性/可积性结论，所以这一步无法形式化"——那句是**错的**。`intervalIntegral.norm_integral_le_of_norm_le_const`（`MeasureTheory/Integral/IntervalIntegral/Basic.lean:769`）只需要 `∀ x ∈ Ι a b, ‖f x‖ ≤ C`，**没有任何**可测/可积侧条件（不可测时被积函数的积分为 `0`，不等式仍自洽）。§2gg20b 就是按这条把缺口降成逐点界（见下面 §2gg20b 小节）。

### 门禁（提交前实测）

* `lake build Goldbach`：`Build completed successfully (8802 jobs)`，`: error` = 0。
* `grep -c sorry Goldbach/PerronTypeIEnvelope.lean` = **0**。
* `#print axioms`（`~/tmp/AxEnv3.lean`）：`perronC_tendsto_two`、`not_eventually_le_perronC`、
  `perronChalf_admissible`、`norm_vertSegAsym_model_line_le_L1_seq`，以及本段追加的
  `tendsto_logL_div_twoL`、`perronChalf_tendsto_two`、`perronChalf_width`、
  `perronChalf_width_tendsto_zero`、`perronChalf_width_pos` =
  `[propext, Classical.choice, Quot.sound]`；两条 `Tendsto` 落点 =
  `[pnt_effective, propext, Classical.choice, Quot.sound]`（`pnt_effective` 来自既有的
  `perronConvRight_o`）。**均不含** `Vmin_31_perron_axiom`，不含 `sorryAx`。
* `grep -hc '^axiom\|^opaque' Goldbach/*.lean` 合计仍 **28**。
* `Vmin_31_perron_axiom` 仍是 `axiom`（Chapter19_ZeroResidual.lean:644）。

### 仍然没有证明的东西（如实记录）

* `perronHSegL1_seq_o perronChalf` 本身没证。它需要的不是常数盒界，而是
  `|Im s| = N·logN N` 上的**衰减**：仓库现有 `tildeD31BoxBound_le`（PTI:13024）与 `Im s` 无关，
  而 `tildeD31_term{1..6}_le`（PTI:12811-12860）每条都要求 `1 ≤ ‖s − p‖` 且只给常数界，
  放进长度 `≈ log L`、高度 `≈ N L` 的 strip 里得到的是 `O(N·L·log L)` 量级，
  除以 `N/L` 后发散。所以缺口是**真实的解析内容**，不是包装。
* 本节**一格都没前进**：没消去 `Vmin_31_perron_axiom`，没新增可证定理去替代任何 `def … : Prop` 缺口。
  净效果是把一个"永远无法被使用的缺口"换成一个"至少能被陈述、且陈述后可直接喂给围道夹逼"的缺口。
* 序列横坐标与 §2aaj 的固定横坐标之间**没有**任何蕴含被声称：`perronHSegL1_o c` 与
  `perronHSegL1_seq_o (fun _ => c)` 在 `2 < c ≤ perronC N` 不成立时都是空话，无法互推。

### 死路和修正

* `Asymptotics.isLittleO_log_rpow_atTop` 这个名字在本 mathlib 版本里取不到
  （`Pow/Asymptotics.lean:367` 在 `namespace Asymptotics` 之外）；用
  `Real.isLittleO_log_id_atTop`（`Log/Basic.lean:450`）直接给 `log =o[atTop] id`，
  再 `.tendsto_div_nhds_zero`（该引理**无**侧条件，`x = 0` 处由 `div_self_le_one` 兜住）。
* `inv_le_inv_of_le` 不存在。别去证 `a⁻¹ ≤ b⁻¹`，改成把系数提到外面：
  `x/(2y) = (1/2)·(x/y)` 由 `field_simp` 单独成式（对 `y = 0` 也成立，因为 `0⁻¹ = 0`）。
* `hc.add tendsto_logL_div_L` 的结论落在 `𝓝 (2 + 0)`，与 `𝓝 2` **不是** defeq，
  `exact` 失败；`simpa using …` 一步解决。
* `linarith` 看不见 `perronChalf`/`perronC` 的定义，必须先 `show` 展开成
  `2 + log L/(2L) ≤ 2 + log L/L` 再线化；同样地 `add_le_add_left ?_ 2` 这一版统一成
  `?a + 2 ≤ ?b + 2`（与目标形状相反），不要用它。
* 公理探针要在模块真的含新 namespace 之后再跑：先 `lake build`，再 `lake env lean ~/tmp/AxEnv3.lean`，
  否则 `Unknown constant …T31g.…`。
* 点链**不能换行**写在 `(tendsto_const_nhds : Tendsto …)` 之后：`…)\n    .mul h` 会被解析成新
  tactic，报 `Unknown constant Membership.mem.mul` / `Invalid dotted identifier notation`。
  先 `have hc : Tendsto … := tendsto_const_nhds` 再 `hc.mul h`。
* `rw [h1, h1]` 第二次必失败：`h1` 是 `LHS = RHS`，第一次 `rw` 已把所有出现（含目标右端）改掉。
  写成一次 `rw [h1]` ＋ `ring`。
* docstring `/-- … -/` 不能贴在 `end` 前面（`unexpected token 'end'; expected 'lemma'`）；
  纯说明要用 `--!` 行注释或 `/- … -/` 普通块注释。
* 本节曾写过一条 `perronHSegL1_seq_o_of_le`（逐点界 ⟹ `L¹` 缺口），当时误以为卡在可积侧条件上
  无法收尾，为了不引入 `sorry` 而**整条删除**（commit `e694472` 里没有它）。
  §2gg20b 用 `norm_integral_le_of_norm_le_const` 把它重做成真定理
  `perronHSegL1_seq_o_of_pointwise_bound`，并删掉了模块里那段错误的注释记录。

---

## §2gg20b — 水平段 `L¹` 缺口**降为逐点缺口**（`Goldbach/PerronTypeIEnvelope.lean:603-701`）

### 出发点：§2gg20a 留下的缺口是积分形式的，能不能绕开积分？

`perronHSegL1_seq_o perronChalf` 要说的是两条水平段上
`∫ ‖tildeD31 N s‖·‖residuePhi N s‖ dx = o(N/L)`。直接证**积分**衰减需要解析输入；
但如果只走"由逐点界推出积分界"，Mathlib 的
`intervalIntegral.norm_integral_le_of_norm_le_const`
（`MeasureTheory/Integral/IntervalIntegral/Basic.lean:769`）是**无侧条件**的：
`‖∫ x in a..b, f x‖ ≤ C * |b − a|` 只需 `∀ x ∈ Ι a b, ‖f x‖ ≤ C`。
于是"条宽 × 逐点上界"这一步在仓库里可以闭合，缺口的**形状**被彻底改变：
剩下的是一条**逐点**不等式加一条**尺度**条件，两者都不再涉及积分。

### 做了什么

| 声明 | 行号 | 内容 | 用公理？ |
|---|---|---|---|
| `intervalIntegral_nonneg_le_width` (private) | :610 | `a ≤ b`、`g ≥ 0`、`g ≤ C`（都在 `Icc a b` 上）⟹ `∫ x in a..b, g x ≤ C·(b−a)` | 否 |
| `perronHSegL1_seq_o_of_pointwise_bound` | :635 | **主定理**：`B N` 是两条水平段在 strip `[perronChalf N, perronC N]` 上的逐点上界，且 `B N·log L/(2L) / (N/L) → 0` ⟹ `perronHSegL1_seq_o perronChalf` | 否（完全无条件） |

配合 §2gg20a 的 `vertSegAsym_model_line_perronChalf_o`（:550），现在整条形如：

```
(两条水平段的逐点界 ≤ B N)  ∧  (B N·log L/(2L) = o(N/L))
  ──perronHSegL1_seq_o_of_pointwise_bound──▶  perronHSegL1_seq_o perronChalf
  ──vertSegAsym_model_line_perronChalf_o──▶  ‖vertSegAsym … (perronChalf N)‖ / (N/L) → 0
```

第一行两个条件仍是**假设**；第二、三步全部是已证定理，且第一步也是定理（只是假设未消）。

### 关键技术点：`Ι a b` 是 `Set.uIoc`，不是 `Set.Ioc`

`norm_integral_le_of_norm_le_const` 的假设写在 `x ∈ Ι a b`（即 `Set.uIoc a b`），
逐点界自然写在 `Set.Icc a b` 上。`Set.Ioc_subset_Icc_self` 只接受 `Set.Ioc` 的成员，
直接套得到 `x ∈ Set.uIoc a b but is expected to have type x ∈ Set.Ioc a b`。
正确做法是在 `hab : a ≤ b` 下先 `rw [Set.uIoc_of_le hab] at hx` 把 `uIoc` 变成 `Ioc`，
再 `Set.Ioc_subset_Icc_self`（见模块 :617-620 的 `hconv`）。

### 门禁（提交前实测）

* `lake build`：`Build completed successfully (8802 jobs)`，`: error` = 0。
  单模块 `lake env lean Goldbach/PerronTypeIEnvelope.lean` 约 15 s 通过，
  仅剩 :107/:131/:163 三条**旧的** `unusedVariables` 警告（非本节引入）。
* `grep -rn "by sorry" Goldbach/*.lean` = **0**（`grep -c sorry` 命中的 4 处全在散文注释里）。
* `#print axioms Goldbach.TypeIReduction.T31g.perronHSegL1_seq_o_of_pointwise_bound`
  = `[propext, Classical.choice, Quot.sound]`——**无条件**：不含 `pnt_effective`
  （比 §2gg20a 的两条 `Tendsto` 落点更干净）、不含 `Vmin_31_perron_axiom`、不含 `sorryAx`。
  （`intervalIntegral_nonneg_le_width` 是 `private`，探针报 `Unknown constant`，属预期。）
* `grep -hc '^axiom\|^opaque' Goldbach/*.lean` 合计仍 **28**；本节日增零公理、零 `opaque`。
* `Vmin_31_perron_axiom` 仍是 `axiom`（Chapter19_ZeroResidual.lean:644）。
* commit `f3e961a`。
* **`bash verify.sh` 是红的，但与本节日无关**：它按 `SHA256_MANIFEST.txt` 比对 115 个文件的
  SHA-256，报告 `FAILED: 6 of 115 files differ`（`Chapter19_ZeroResidual.lean`、
  `Chapter20b_TypeITargets.lean`、`PerronContour.lean`、`PerronProductDecomposition.lean`、
  `Goldbach.lean`、`AUDIT_ASSUMPTIONS.md`）。清单最后一次重写是 `77d7a64`（r370），
  这 5 个 `.lean` 都在其后被改动；实测在本节开工前的 commit `edce6a3` 处它们**已经**是 `DIFF`。
  也就是说该清单在 `perron-typei-on-main` 上早已过期，`verify.sh` 从 r370 之后就没通过过。
  **未擅自重生成清单**——它是上游的可信基线，是否更新（以及是否把新增模块纳入清单）留给仓库所有者决定。
  本节的等价门禁是上面四条：全绿 `lake build`、`by sorry` = 0、公理总数 28 不变、
  `#print axioms` 逐条可查。

### 仍然没有证明的东西（如实记录）

* **逐点界一条都没有**。`h1`/`h2` 要 `|Im s| = N·logN N`、`Re s ∈ [perronChalf N, perronC N]` 上
  `‖tildeD31 N s‖·‖residuePhi N s‖ ≤ B N`。仓库现有 `tildeD31BoxBound_le`（PTI:13024）与 `Im s` 无关，
  `tildeD31_term{1..6}_le`（PTI:12811-12860）只给常数界且要求 `1 ≤ ‖s − p‖`；
  `residuePhi N s = Σ_{|k|≤N} κ(N,k)·(N+k)^{s−1}` 在 `Re s ≈ 2` 上本身是增长量级。
  即现有工具只给**增长**的上界，而 `hT` 需要 `B N = o(N/log L)`——中间的差距正是缺失的
  `1/|Im s|` 型衰减，Mathlib 与仓库里都没有。**本节改变的是缺口的形状，不是它的难度下界。**
* 因此 §2gg20b **没有**推进目标一格：`Vmin_31_perron_axiom` 原样保留，
  没有任何 `def … : Prop` 缺口被替换成定理；它只是把"需要证积分衰减"换成
  "需要证逐点衰减"，后者更容易被单独的解析引理承接（若将来有的话）。
* 与 §2aaj 的固定横坐标链之间**没有**声称任何蕴含：`perronHSegL1_o c` 在 `2 < c` 下是空话
  （`not_eventually_le_perronC`），故与 `perronHSegL1_seq_o` 无法互推。

### 死路和修正

* 初稿走 `setIntegral.integral_mono_on`（要 `AESingulable` 侧条件）卡住；换
  `intervalIntegral.norm_integral_le_of_norm_le_const` 后**没有侧条件**，一步通过。
  教训：把"需要可积性"写进审计文档之前，先查 Mathlib 引理的**实际**侧条件清单——
  §2gg20a 的那条错误记录就是这么产生的（已在本节开头更正）。
* `rw [Real.norm_eq_abs]` 连写三次（左端、右端各一次）会报
  `Did not find an occurrence of the pattern |q N + q N|`：`squeeze_zero_norm'` 的逐点条件是
  `‖f N‖ ≤ g N`，**右端本来就没有范数**。只需剥左端。
* 因此 `q N ≥ 0` 这类辅助 `have`（`hq0`、`hwpos`、`hB`、`hw`）全部多余，已删。
* `div_le_div_right` 在本 mathlib 版本不存在；用 `div_le_div_of_nonneg_right h hden.le`。
  且当目标右端 `q N` 与 `h` 的右端只差 `set q := …` 的 delta 展开时，**不需要**
  `div_mul_cancel₀` 之类的重写，直接 `exact`／term-mode 即可。
* `Tendsto.add hq hq` 落在 `𝓝 (0 + 0)`，`exact` 失败（与 §2gg20a 同一个坑）→ `simpa using`。
* `div_pos` 第二参数要 `0 < logN N`；手上有 `1 < logN N` 时给 `by linarith`，不要直接给 `hL`。
* 用脚本批量替换时，锚点 `refine squeeze_zero_norm'` 在 §2gg20a 与 §2gg20b 两个定理里都出现，
  于是 `have hq2 := …` 被插进了**前一个**定理，报一串 `Unknown identifier q / hq / hq2`。
  锚点必须带上后续特征行，插入后立刻重读目标行号附近的内容。

---

## §2hh–§2hh3（2026-12-08）：水平段的 `1/|Im s|` 衰减被真正建立，水平段 `L¹` 缺口闭合

对应 commit：`626037a`（§2hh）、`a14def4`（§2hh2）、本节（§2hh3）。
新模块 `Goldbach/PerronTypeIHorizontal.lean`（685 行，namespace `Goldbach.TypeIReduction.T31h`，
`import Goldbach.PerronTypeIEnvelope`）；`Goldbach.lean` 增加一条 `import`。

### 建了什么

* `norm_sub_ge_sub`（PTIH:38）：水平线上的距离只由虚部之差控制——`|a.im| ≤ R` ⟹
  `|T| − R ≤ ‖(x + T·I) − a‖`，与 `x`、与 `T` 的符号都无关（上、下两条水平段共用一条引理）。
  仓库零点模型 `zetaZeros` 满足 `|ρ.im| ≤ 26`（`zetaZeros_imabs_le`），极点 `1, 2, 1+ρ` 同样落进这个半径。
* `tildeD31HorizBound`（PTIH:208）与 `tildeD31_norm_le_box_div_horiz`（PTIH:262）：
  `27 ≤ |T|` 时 `‖tildeD31 N (x + T·I)‖ ≤ tildeD31BoxBound N / (|T| − 26)`，右端与 `x` 无关。
  对比 §2gg10 的盒界（无任何 `|T|` 衰减），这就是 §2gg20b 缺的那一类衰减；
  `tildeD31HorizBound_eq_box_div`（PTIH:254）说明它就是盒界除以 `|T| − 26`。
* `horizSegProdBound N`（PTIH:277）：`‖tildeD31 N s‖·‖residuePhi N s‖` 在
  `T = ±N·logN N` 上的显式上界
  `= box/(N·L−26) · (2N)^{perronC N−1} · (1 + P·(2/π)·(1+log(N+1))²)`
  （`Φ` 一侧走 `Chapter19_ZeroResidual.lean:63 residuePhi_norm_le_P`，不走 `sum_kappa_le` 的
  `Finset.range (2M+1)` 移位下标版本，避免索引对不上）。
* §2gg20b 的 **eventual** 强化版 `perronHSegL1_seq_o_of_eventually_pointwise_bound`
  （`PerronTypeIEnvelope.lean`）：逐点界只需对充分大 `N` 成立——原版的 `∀ N` 前提与 §2hh 的
  `27 ≤ |T|` 冲突（`T = N·logN N` 只在尾部过阈值），桥接体与原版逐字同构，只把
  `filter_upwards [eventually_ge_atTop 3, h1, h2]` 加进去。
* §2hh3 的三条单项控制：`rpow_perronC_le`（PTIH:436，`(2N)^{perronC N−1} ≤ 2N·L²`，
  条宽 `logL/L` 只带来 `L²` 开销）、`kappa_factor_le`（PTIH:464，`1+P(2/π)(1+log(N+1))² ≤ 1+9PL²`）、
  `ceil_paramP_add_le`（PTIH:504，`⌈P⌉₊+1 ≤ 3P`）。合成 `eventually_horizSegProdBound_le`
  （PTIH:511）：`horizSegProdBound N ≤ 12·C·P·L·(1+9PL²)`（`C = tildeD31BoxConst`）。
  乘条宽 `logL/(2L)`、除 `N/L` 后是 `6C(P·L²+9P²·L⁴)·logL/N → 0`，
  由 `CrossTerm.tendsto_P_pow_mul_poly_div_N 1 2` / `2 4` 与 `squeeze_zero_norm'` 收尾。
* 落点 `perronHSegL1_seq_o_perronChalf`（PTIH:682）：
  `T31g.perronHSegL1_seq_o T31g.perronChalf` **无条件**成立，
  `#print axioms` = `[propext, Classical.choice, Quot.sound]`。

### 这一步真正推进了什么（也如实说没推进什么）

§2gg20b 自评"缺的是逐点界"。现在水平段两侧的逐点界已证，`h1`/`h2` 在 `c = perronChalf` 处被满足，
所以**围道移动里水平那两条线段的 `L¹` 贡献 `= o(N/L)` 不再是缺口**。
但 `Vmin_31_perron_axiom` 的结论是 `‖VminComp (majorArcs N) N 3 1 − R₁ N‖ = o(N/L)` 整体：
竖段、`perronConvRight/Left` 的卷积对角项、以及 §2m/§2n 的算术侧（`Λ₃` 质量/第二矩）仍在公理内部。
故公理**原样保留**，本轮没有把任何 `def … : Prop` 缺口替换成定理；
本轮也没有新增 `axiom`/`opaque`，`by sorry` 仍为 0，全量 `lake build` 全绿（8803 jobs）。

### 死路和修正（本轮 Lean 侧）

* `refine norm_add_le_six_sub ?_`（六项复数实例的高阶统一）触发
  `maximum recursion depth`/`deterministic timeout at whnf`（200000 heartbeats 仍不够）；
  改成先 `have h6 := norm_add_le_six_sub (a := …) (b := …) …` 落地成闭项，再
  `exact h6.trans (add_le_add …)`，整条定理从超时降到 ~3 s。同一教训：这类"多实参 + 目标里出现
  `↑x + ↑?T * I`"的界，必须显式写 `(N := N) (x := x) (T := …)`，不要让 Lean 去统一 `?T`。
* 本 mathlib 的 `mul_le_mul` 侧条件是 `0 ≤ c` 和 **`0 ≤ b`**（不是 `0 ≤ a`）；传 `0 ≤ a`
  会得到"expected `0 ≤ …`"的类型不匹配，且报错位置指向第 4 参数。
* `Real.rpow_def_of_pos` 产出 `exp (log x * y)`，需要 `mul_comm` 才是 `exp (y * log x)`。
* `logN N` 就是 `Real.log ↑N`（`Definitions.lean:25`），与
  `CrossTerm.tendsto_P_pow_mul_poly_div_N` 对齐时要 `simp only [logN, …]`；
  但**不要**加 `div_eq_mul_inv`——`ring` 不接受 `⁻¹`。剩下的差异只是幂的实例
  （`x ^ (2 : ℕ)` vs `x ^ (2 : ℝ)`）：`^ 2` 用 `← Real.rpow_two`，`^ 4` 用
  `← Real.rpow_natCast, Nat.cast_ofNat`；写 `← Nat.cast_ofNat` 会 simp loop。
* 点列版 `squeeze_zero` 在本 mathlib 已删除，只有 `squeeze_zero_norm` / `squeeze_zero_norm'`；
  后者的逐点条件是 `∀ᶠ n, ‖f n‖ ≤ g n`，正好与 `eventually` 假设匹配（剥范数用
  `rw [Real.norm_eq_abs, abs_of_nonneg h0]`，`norm_of_nonneg` 不存在）。
* `Nat.ceil_lt_add_one` 没有 `α` 命名实参（隐式 `{R}` + `[IsStrictOrderedRing R]`）；
  `Real.log_nonneg` 是 `1 ≤ x → 0 ≤ log x`，别当成 `0 < x` 用。
* `T31g.one_lt_logN` 是 private，改用 `Goldbach.TypeIReduction.one_lt_logN_of_three_le`；
  `eventually_two_paramP_sq_le_N`、`tendsto_P_pow_mul_poly_div_N` 在 `Goldbach.CrossTerm`。
* `Filter.Tendsto.atTop_mul_atTop` 要 `IsOrderedMonoid ℝ`（false）；
  `Tendsto (fun N => (N:ℝ) * logN N) atTop atTop` 直接 `Filter.tendsto_atTop.mpr` + `max B 3` 证。
* `h1.and (h2.and h3)` 写成跨行点链会被解析成函数应用（"Function expected at …"）；
  filter 合成一律用 `filter_upwards [h1, h2, h3] with N h1 h2 h3`。
* `tildeD31BoxConst` 是 `noncomputable def`（`2 + ‖c₀‖ + ‖g₀‖ + …`），`positivity` 不会自己展开它：
  先 `unfold tildeD31BoxConst; positivity` 存成 `tildeD31BoxConst_nonneg` 再用。

### §2hh4（同日夜）：模型竖线的 `o(N/L)` 被无条件承接

`vertSegAsym_model_line_perronChalf_o_uncond`（PTIH:686）＝ §2gg20a 的推论在
`c = perronChalf` 处的实例化，其假设 `perronHSegL1_seq_o perronChalf` 由 §2hh3 提供。
实测 `#print axioms`：

```
Goldbach.TypeIReduction.T31h.vertSegAsym_model_line_perronChalf_o_uncond
  → [pnt_effective, propext, Classical.choice, Quot.sound]
```

即"矩形围道里**模型竖线**（`Re s = perronChalf N`，`Im s ∈ [−N·logN N, N·logN N]`）
对 `‖V^(3,1) − R₁‖` 的贡献是 `o(N/logN N)`"现在是一条定理，只吃文献输入
`pnt_effective`（经由既有的 `perronConvRight_o`），**不吃** `Vmin_31_perron_axiom`。
这是 §2gg20b 自评"缺口形状"之后第一个真正被填掉的解析环节。

### §2hh5：模型侧移动围道的总预算（一条定理）

`modelMovedContourL1_o`（PTIH:700）＝ §2hh3（上、下两条水平段的 `L¹` 质量）
+ §2hh4（模型竖线）之和 `= o(N / logN N)`，
`#print axioms` 同样是 `[pnt_effective, propext, Classical.choice, Quot.sound]`。
这条就是论文 Appendix B 中"围道从 `Re = perronC N` 移到 `Re = perronChalf N`
不产生额外质量"的**模型侧**完整形式。

**仍未闭合的解析环节（如实记录，公理保留的理由）**：
`genuineHSegL1_o`（PTI:6995，真实 `d31PerronIntegrand N M s` 在 `[perronC N, 3]` 上四条水平段）、
`vlineL1Gap_o`（PTI:6979，真实 `+`／`−` 积分与模型积分之差在移动竖线上的 `L¹`）
以及由此推出的 `modelLineReplace_o`（PTI:6737）、`genuineHSeg_o`（PTI:6726）——
它们要的是**真实**被积函数（`Λ₃` 型 Dirichlet 多项式生成的 `d31PerronIntegrand`）
在 `Re s ≥ perronC N > 2` 条带上的衰减，也就是零点无关区域 / Vinogradov–Korobov 型输入。
Mathlib 与本仓库都没有这类 `L^∞` 估计，§2hh 的 `1/|Im s|` 衰减只覆盖模型侧
（`tildeD31` 是六个极点/零点项的有理 ansatz）。因此 `axiom Vmin_31_perron_axiom`
（`Chapter19_ZeroResidual.lean:644`）按目标要求原样保留，未被削弱、未被替换。

### §2yy：`Vmin_31_perron_axiom` 的**等价定位**（围道/留数一半已是定理，且不需要 RH）

新代码在 `Goldbach/PerronTypeIHorizontal.lean`（namespace `Goldbach.TypeIReduction.T31h`）：

| 声明 | 行 | 性质 |
| --- | --- | --- |
| `typeI_perronRectInversion_o (a b T)` | 749 | 具名缺口（截断 Perron 反转，矩形边界版） |
| `Vmin_31_perron_of_perronRectInversion` | 761 | 缺口 ⟹ 公理结论；**不需要** `zeta_zeros_critical_strip` |
| `Vmin_31_target_of_perronRectInversion` | 804 | 缺口 + RH ⟹ 论文 Thm 19.6 目标 |
| `perronRectInversion_of_Vmin_31_perron` | 818 | 公理结论 ⟹ 缺口 |
| `perronRectInversion_iff_Vmin_31_perron` | 873 | **等价性** |

关键发现（本轮核对仓库现状得到，不是推测）：`Vmin_31_perron_axiom`
（`Chapter19_ZeroResidual.lean:644`）自述为"截断 Perron 公式 + 留数定理 + 围道截断误差"三件事，
但后两件事在仓库里**已经是定理**，且只依赖 `pnt_effective`：

* `centeredTildeD31_phi_contour_sub_R1_o_of_NL`（`PerronCenteredContour.lean:542`）
  —— `rectBoundary(𝑠̃D₃₁·Φ; a,b,T)/(2πi) = centeredR1 + o(N/logN N)`；
* `centeredR1_sub_R1_o_of_NL`（`PerronCenteredR1.lean:1253`）—— `centeredR1 = R₁ + o(N/logN N)`；
* 显式围道移动恒等式也已存在：`centeredTildeD31_sub_D31_phi_vertSeg_shift`
  （`PerronCenteredContour.lean:1832`）给出"`b` 侧竖段 = `a` 侧竖段 + 上、下两条水平段
  + `2πi·`(显式留数 + `centeredR1` + 零点层留数)"，正是论文 Appendix B.2 的形状。

把这三条与三角不等式缝合即得等价性。实测 `#print axioms`：

```
Goldbach.TypeIReduction.T31h.perronRectInversion_iff_Vmin_31_perron
  → [pnt_effective, propext, choice, Quot.sound]
```

即 `Vmin_31_perron_axiom` **没有**出现在依赖里，RH 型假设
`zeta_zeros_critical_strip` 也没有——这比 §2x 的
`Vmin_31_perron_of_d31_perronInversion`（`PerronTypeIReduction.lean:1778`，多一个 `hZ` 假设）
是实质加强：围道一侧不需要 RH。

**如实记录的界限**：等价性只是把公理**改名**成一条同样未证的渐近陈述
`typeI_perronRectInversion_o`（把主弧上的 `V^{(3,1)}` 认成矩形边界积分）；
本仓库仍然没有证明它——它需要的正是 §2hh 结尾列出的"真实被积函数衰减"
（`genuineHSegL1_o`、`vlineL1Gap_o`）以及 §2m/§2n 的算术输入。
因此 `axiom Vmin_31_perron_axiom` 原样保留、未削弱、未删除，
顶层链 `Vmin_31_target zeta_zeros_critical_strip Vmin_31_perron_axiom`
（`Chapter19_ZeroResidual.lean:703`）也未改动。

### §2yy2：同一等价性的**无侧条件**版本（目前对 `Vmin_31_perron_axiom` 最紧的定位）

§2yy 的等价性带四条矩形侧条件。仓库 §2abc 已经把模型侧纸面矩形整体算完——
`centeredPerronTildePaper_R1_o`（`PerronTypeIReduction.lean:8548`，输入全是既有定理：
`centeredTildeD31_phi_vertSeg_shift` + 左右竖段截断 + 两条水平段 + 留数清单）——
所以可以只用它做缝合，得到一条**没有任何侧条件、没有 RH** 的缺口：

| 声明 | 行 | 内容 |
| --- | --- | --- |
| `typeI_Vmin_eq_paperPerron_o` | 897 | `‖V^{(3,1)} − centeredPerronTildePaper‖ = o(N/logN N)` |
| `Vmin_31_perron_of_Vmin_eq_paperPerron` | 904 | 缺口 ⟹ 公理陈述 |
| `vminEqPaperPerron_of_Vmin_31_perron` | 933 | 公理陈述 ⟹ 缺口 |
| `typeI_Vmin_eq_paperPerron_iff` | 969 | **等价性** |

实测（`#print axioms`，对整条链的三条主定理一致）：

```
[pnt_effective, propext, Classical.choice, Quot.sound]
```

结论：`Vmin_31_perron_axiom` 现在被**完全等价地**替换成一条只谈"主弧指数和 vs. 纸面竖线
Perron 积分"的截断反转渐近；公理中属于复分析的部分（围道移动、留数定理、
矩形截断、水平段衰减）没有留下任何未证内容，全部由
`PerronCenteredContour` / `PerronCenteredR1` / §2abc / §2hh 的定理承担。
公理仍按目标原样保留：`typeI_Vmin_eq_paperPerron_o` 本身还没有被证明——
它要求真实 Dirichlet 多项式型被积函数（§2m/§2n 的 `Λ₃` 质量、
`genuineHSegL1_o`、`vlineL1Gap_o`）的衰减，属于算术/解析数论一侧而非围道机制。

### §2yy3：缺口与围道代表元无关（定位的可靠性检验）

* `Vmin_31_target_of_Vmin_eq_paperPerron`（`PerronTypeIHorizontal.lean:978`）：
  §2yy2 缺口 + `zeta_zeros_critical_strip` ⟹ 论文 Theorem 19.6 的
  `‖V^{(3,1)}‖ = o(N/logN N)`，替换掉
  `Chapter19_ZeroResidual.lean:703` 处的 `Vmin_31_perron_axiom` 应用；
* `typeI_perronRectInversion_o_iff`（同文件 988）：§2yy 的矩形边界缺口 ⟺
  §2yy2 的纸面竖线缺口。即"公理里剩下的那一件事"不依赖于选取哪个围道代表元，
  说明本节的定位不是某个特定 contour 形状的人工产物。

两条的 `#print axioms` 同样是
`[pnt_effective, propext, Classical.choice, Quot.sound]`（不含
`Vmin_31_perron_axiom`、不含 `zeta_zeros_critical_strip` 之外的额外解析公理）。

### §2zz：真正的（非模型）截断 Perron 表示成为定理

附录 B.2 的 Perron 截断一侧此前只在**模型被积函数**
（`tildeD31 N s * residuePhi N s`）上有 `o(N/logN N)` 结果（§2gg13–§2hh3）。
仓库里其实已经存在**原始 `D31` 级数**的截断定理
`D31_phi_perron_truncation_endpoint_rpow`（`PerronD31.lean:7234`，
`#print axioms` = `[propext, Classical.choice, Quot.sound]`，无 `pnt_effective`），
但它只给显式常数上界，没有接到 `N/logN N` 尺度上。§2zz 补上这一步：

* `paperImHeight`（`PerronTypeIHorizontal.lean:1022`）：纸面高度
  `T = N^(4 + perronEps N)`，与 §2abc 的 `centeredPerronTildePaper` 一致；
* `d31_perronTrunc_endpoint_bound_o`（同文件 1037）：
  `D31_phi_perron_truncation_endpoint_rpow` 的右端
  `4096·N^c/T·(1 + P(1+log(N+1))²)·log⁴N` 除以 `N/logN N` 后趋于 0。
  控制链：`perronC N ∈ [2,3]`、`perronEps N > 0`、`N^c/T ≤ 1/N`、
  `log(N+1) ≤ 2 log N`、`1 + P(1+log(N+1))² ≤ 10 P log²N`，
  收尾用 `CrossTerm.tendsto_P_pow_mul_poly_div_N 1 7`；
* `d31PerronTruncVert` / `d31PerronEndpoint`（同文件 1197 / 1203）：
  纸面竖线上的截断 Perron 积分与 Perron 端点留数和（`2πi·Σ perronEndpointWeight`）；
* `hc2_perronC_eventually` / `hc3_perronC_eventually`（同文件 1209 / 1218）：
  把 `2 ≤ perronC N ≤ 3` 从逐点假设变成 `∀ᶠ`，以便套用上述定理；
* `D31_phi_perron_truncation_endpoint_o`（同文件 1227）：

```
Tendsto (fun N => ‖d31PerronTruncVert N - d31PerronEndpoint N‖ / (N / logN N)) atTop (nhds 0)
```

这是本模块第一条**不含 `pnt_effective`** 的 Perron 表示渐近：
`#print axioms D31_phi_perron_truncation_endpoint_o`
= `[propext, choice, Quot.sound]`（`d31_perronTrunc_endpoint_bound_o` 同）。

仍未证的部分（明确保留）：`d31PerronTruncVert` 与
`VminComp (majorArcs N) N 3 1` 之间的比较，即 §2yy2 的缺口
`typeI_Vmin_eq_paperPerron_o`（等价于 `typeI_perronRectInversion_o`，
见 §2yy/§2yy3）。§2zz 说明缺口**不是** Perron 截断误差——截断误差已经是定理——
而是 `VminComp` 与 `D31` 的 Perron 竖线本身的关系（附录 B.3 的水平段振荡消除与
§2m/§2n 的 `Λ₃` 矩）。`Vmin_31_perron_axiom`（`Chapter19_ZeroResidual.lean:644`）
原样保留，未弱化、未删除。

### §2zA：留数项 `R₁` 从公理里彻底退出

`Chapter19_ZeroResidual.lean:695` 的 `R1_target_unconditional`（**定理**，其 RH 型输入
`zeta_zeros_critical_strip` 本身也是定理）给出 `R₁ = o(N/logN N)`。§2zA 把它与公理陈述合并：

* `R1_o_div_NL`（`PerronTypeIHorizontal.lean:1256`）：引用形式；
* `Vmin_o_of_Vmin_31_perron`（同文件 1266）/ `Vmin_31_perron_of_Vmin_o`（同文件 1289）：
  两个方向的 squeeze（三角不等式 + `R1_o_div_NL`）；
* `Vmin_31_perron_iff_Vmin_o`（同文件 1308）：

```
(‖VminComp (majorArcs N) N 3 1 − R₁ N‖ = o(N/logN N)) ↔
(‖VminComp (majorArcs N) N 3 1‖        = o(N/logN N))
```

即 `Vmin_31_perron_axiom` 的**全部**剩余内容是主弧极小值的范数本身是 `o(N/logN N)`；
公理里那个减去 `R₁` 的写法已经不再携带任何未证信息。

* `typeI_Vmin_eq_d31PerronVert_o`（同文件 1316）：新缺口 = `VminComp` 与 §2zz 的
  **真实**纸面竖线截断 Perron 积分 `d31PerronTruncVert` 之差；
* `d31PerronEndpoint_o`（同文件 1322）：Perron 端点（`y=1` 断点）留数和的可忽略性；
* `Vmin_o_of_perronVert`（同文件 1326）：三段三角不等式
  `‖V‖ ≤ ‖V − P‖ + ‖P − E‖ + ‖E‖`，中间一项正是 §2zz 的定理；
* `Vmin_31_perron_of_Vmin_eq_d31PerronVert`（同文件 1363）：
  新缺口 + 端点可忽略 ⟹ 公理的陈述。

`#print axioms Vmin_31_perron_iff_Vmin_o` 与
`#print axioms Vmin_31_perron_of_Vmin_eq_d31PerronVert`
都是 `[propext, choice, Quot.sound]`——**连 `pnt_effective` 都不用**，
更不用 `Vmin_31_perron_axiom` / `zeta_zeros_critical_strip` 之外的解析假设。

至此公理被分解成三块，其中两块已是定理：
(i) 围道移动 + 留数定理（§2yy/§2yy3，等价定位）；
(ii) 截断 Perron 公式 + Perron 截断误差（§2zz，无公理）；
(iii) 留数项 `R₁`（§2zA，仓库已证）。
剩下的唯一未证内容 = `typeI_Vmin_eq_d31PerronVert_o` ∧ `d31PerronEndpoint_o`
（等价地 §2yy2 的 `typeI_Vmin_eq_paperPerron_o`），属于附录 B.3 的水平段振荡消除
与 §2m/§2n 的 `Λ₃` 矩，即纯算术一侧。`Vmin_31_perron_axiom` 原样保留。


### §2zB（围道移动 / 横坐标参数化：恒等式、横段估计、`o()` 结论均已完成）

`Goldbach/PerronTypeIHorizontal.lean`（namespace `Goldbach.TypeIReduction.T31h`，当前 1930 行）新增，
所有新定理 `#print axioms` = `[propext, choice, Quot.sound]`（不用 `pnt_effective`、
不用 RH 型假设 `zeta_zeros_critical_strip`、不用 `Vmin_31_perron_axiom` 自身）：

* `d31PerronTruncVertAt`（1386）：把 §2zz 的纸面竖线截断 Perron 积分 `d31PerronTruncVert`
  的**横坐标参数化**——同一定义但实部为任意 `c : ℝ`；`d31PerronTruncVert_at`（1392）给出
  `d31PerronTruncVert N = d31PerronTruncVertAt N (perronC N)`（定义级相等，`rfl`）。
* `d31PerronTruncVertAt_shift`（1401）：**围道移动恒等式**（不是估计）。对 `0 < a ≤ b`，
  `X b − X a` 逐项等于上下两条水平段之差
  `perronHoriz y (paperImHeight N) a b − perronHoriz y (−paperImHeight N) a b`。
  引擎是 Perron 核 `perronKernel y s = y^s/s` 的唯一极点 `s = 0` 落在矩形 `[a,b]×[±T]` 之外
  （`a > 0`），故 Cauchy–Goursat 给出 `PerronContour.lean:91` 的 `perronKernel_shift`。
* `kernel_horiz_le`（1416，`private`）：水平段**逐点**核估计。若 `|T| = paperImHeight N =
  N^(4 + perronEps N)`、`2 ≤ x ≤ 3`，则对 `y = ((N:ℝ)+(k:ℝ))/((p.1+p.2:ℕ):ℝ)`
  有 `‖perronKernel y (x + T·I)‖ ≤ 8 (N:ℝ)^(3:ℝ) / (((p.1+p.2:ℕ):ℝ)^2 · paperImHeight N)`，
  **保留了算术侧的 `1/d²` 衰减**（`d = p₁+p₂ ≥ 2`）。只用
  `perronKernel_horiz_norm_le`（`PerronContour.lean:108`）+ `rpow` 单调性。
* `norm_perronHoriz_le_of_pt_bound`（1491，`private`）：泛型逐积分界
  `a ≤ b → (∀ x ∈ uIoc a b, ‖K y (x+T·I)‖ ≤ C) → ‖perronHoriz y T a b‖ ≤ C·(b−a)`
  （`intervalIntegral.norm_integral_le_of_norm_le_const`）。**写成泛型形式是必要的**：
  直接在具体 `(k,p)` 参数下实例化会触发 `whnf`/`isDefEq` 的 2·10⁶ heartbeat 上限。
* `horiz_pair_bound`（1501）／`horiz_term_alg`（1539）：上下两条横段范数之和
  `≤ 16 (b−a) (N:ℝ)^(3:ℝ) / (p.1+p.2)^2 / paperImHeight N`，并重排成
  `κ`-因子与 `‖D31Coeff‖·d⁻²`-因子的乘积。
* `d31PerronTruncVertAt_shift_bound`（1554）：**求和后的横段估计**。`2 < N`、
  `2 ≤ a ≤ b ≤ 3`、`2·(paramP N)² ≤ N` 时
  `‖X b − X a‖ ≤ 2048 (b−a) (N:ℝ)^(3:ℝ)/paperImHeight N · (1 + paramP N (1+log(N+1))²) · (log N)^4`。
  求和用了 §2zA/§2zz 已证的两个 ℓ¹ 界：`sum_kappa_Icc_le_P`（`PerronD31.lean:548`）与
  `D31_coeff_norm_sum_inv_sq_le`（`PerronD31.lean:50`），以及 `Finset.product_eq_sprod` +
  `Finset.sum_product` 把二重和拆成两个独立和。
* `prod_bound`（1701）／`shift_norm_le_of_interval`（1712）：三因子非负单调性与
  横坐标对称形式（只要求两端都落在 `[2,3]`，含 `|b − a|` 因子）。
* `d31PerronTruncVertAt_sub_d31PerronTruncVert_o`（1739）：**§2zB(3)**。固定 `c ∈ [2,3]` 时
  `‖d31PerronTruncVert N − d31PerronTruncVertAt N c‖ = O(paramP N·log⁶N / N) = o(N / logN N)`。
  用了 `paperImHeight N ≥ (N:ℝ)^(4:ℝ)`（⇒ `(N:ℝ)^(3:ℝ)/paperImHeight N ≤ 1/N`）、
  `log(N+1) ≤ 2 log N`、`1 + P(1+log(N+1)²) ≤ 10 P log²N`、`1 ≤ logN N ≤ (N:ℝ)`
  以及 `CrossTerm.tendsto_P_pow_mul_poly_div_N 1 6` + `squeeze_zero'`。
* `typeI_Vmin_eq_d31PerronVert_at`（1861）：**§2zB(4)**。对任意固定 `c ∈ [2,3]`，把 §2zA 的
  缺口中的 `d31PerronTruncVert` 替换为 `d31PerronTruncVertAt N c` 后所得断言与
  `typeI_Vmin_eq_d31PerronVert_o` **等价**（双向 `squeeze_zero'` + 三角不等式）。
  这是**等价改写**，不是弱化，也不是从公理推出新事实。

**本阶段没有消除公理**：`Vmin_31_perron_axiom`（`Goldbach/Chapter19_ZeroResidual.lean:644`）
原样保留，仓库 `^axiom ` 计数仍为 **15**，`by sorry` 计数仍为 **0**，`lake build` 全绿
（8780 jobs）。横段估计给出的是 `N^(3:ℝ)/paperImHeight N ≈ 1/N` 级别的**无振荡**平凡界，
它足以证明"横坐标可任选"，但**不足以**证明
`‖VminComp (majorArcs N) N 3 1 − d31PerronTruncVert N‖ = o(N / logN N)`：
剩余缺口仍在竖直段/截断与算术主项的相消（Appendix B 中对 `y^{c+it}/(c+it)` 的
振荡积分估计），该表示与引理尚未在仓库中构造。下一阶段的真实目标是把
`d31PerronTruncVertAt` 的竖直段写成可由 `PerronD31` 系数求值的形式，
并在 `c = 2`（而非 `perronC N`）处给出可用的竖线界。

### §2zC（截断高度参数化：真实 `d31` 层上的 Perron 端点极限与显式截断误差界，已完成）

`Goldbach/PerronTypeIHorizontal.lean`（现 2000 行）在 §2zB 之后新增：

* `d31PerronTruncVertAtH`（1931）：把 §2zB 的竖直段截断和的**积分高度** `T` 也提升为参数 —— 
  `d31PerronTruncVertAtH N c T = ∑ kp, (κ N kp.1 / (N + kp.1) · D31Coeff N kp.2) · perronVert y_kp c T`，
  其中 `y_kp = ((N:ℝ) + kp.1) / (kp.2.1 + kp.2.2 : ℝ)`。
* `d31PerronTruncVertAtH_at`（1936）：`d31PerronTruncVertAt N c = d31PerronTruncVertAtH N c (paperImHeight N)`
  （`rfl`）。这把 §2zA/§2zB 使用的具体对象与泛型高度族等同起来。
* `d31PerronEndpoint_unfold`（1939，private）：`d31PerronEndpoint N` 的展开式**恰好**是
  `(2π i) · ∑ kp, (κ/(N+k) · D31Coeff) · perronEndpointWeight y_kp`，
  即 `PerronContour.lean` 里那套振荡截断机型的极限形状在真实 `d31` 层级上的逐字体现。
* `d31PerronBase_pos`（1948，private）：求和指标上的 `0 < y_kp`（用
  `Finset.mem_product.mp` + `Finset.mem_Icc` + `omega` + `D31_index_pos`）。
* `d31PerronTruncVertAtH_tendsto_endpoint`（1960）：**每个固定 `N`、`0 < c` 时**
  `T → ∞` 有 `d31PerronTruncVertAtH N c T → d31PerronEndpoint N`。
  由 `PerronContour.lean:1308` 的 `perronVert_sum_tendsto_endpoint` 直接实例化，
  再用 `d31PerronEndpoint_unfold` 收口。**无新公理、无弱化**。
* `d31PerronTruncVertAtH_endpoint_le`（1977）：**逐指标显式截断误差界**。`0 < c`、`1 ≤ T` 时
  `‖d31PerronTruncVertAtH N c T − d31PerronEndpoint N‖
   ≤ ∑ kp, ‖κ/(N+k) · D31Coeff‖ · perronEndpointErrorMinC c T y_kp`，
  由 `PerronContour.lean:3649` 的 `perronVert_sum_truncation_endpoint_le` 配上
  `PerronContour.lean:3607` 的 `perronVert_truncation_minC` 得到。
  这里 `perronEndpointErrorMinC c T y = if y = 1 then π else perronMinConst c · 2y^c · min 1 (1/(T|log y|))`
  （`PerronContour.lean:3588`），因此在 `y_kp ≥ 2` 上实际是 `O(y_kp^c / T)`。

两条新定理的 `#print axioms` 均为 **[propext, choice, Quot.sound]**（1997／1998）。

**本阶段没有消除公理**：`Vmin_31_perron_axiom` 仍在 `Goldbach/Chapter19_ZeroResidual.lean:644`，
`^axiom ` 计数 **15**，`by sorry` 计数 **0**，`lake build` 全绿（8803 jobs）。
§2zC 的价值是把"截断 Perron 公式 ⇒ 端点主项"这部分公理内容**归约**为一个显式的、
可在仓库内检验的有限和估计问题：
`T = paperImHeight N = (N:ℝ)^(4 + perronEps N)` 时须证
`∑ kp, ‖κ/(N+k) · D31Coeff‖ · y_kp^c / paperImHeight N = o(N / logN N)`。
这一步需要 `∑ ‖a_kp‖·y_kp^c` 的算术界（`c ≤ 3` 时 `y_kp^c ≤ (2N)^3`，故约化为
`∑ ‖a_kp‖ = o(N^0 / polylog)` 级别的 ℓ¹ 控制），而 §2zB 已证的
`D31_coeff_norm_sum_inv_sq_le` / `sum_kappa_Icc_le_P` 只给带权 ℓ²/ℓ¹ 混合界 —— 
因此该归约**尚未闭合**，仍属真实待证内容。下一阶段目标是在 `c = perronC N`、
`T = paperImHeight N` 处把上述和式实例化并给出可用的 `o()` 界。

### §2zD / §2zE（端点 → 有限算术主项，以及公理的显式归约，已完成）

`Goldbach/PerronTypeIHorizontal.lean`（现 2174 行）新增：

* `d31ArithMainTerm`（2003）：**Appendix B.3 的有限算术主项** —— 端点权重 `1 / 1⁄2 / 0`
  分解后在 `d31` 指标集上的显式和：`y_kp > 1` 的指标全记、`y_kp = 1` 的指标半记、
  `y_kp < 1` 不记。`y_kp = ((N:ℝ) + kp.1) / (kp.2.1 + kp.2.2 : ℝ)`。
* `d31PerronEndpoint_eq_arith`（2018）：`d31PerronEndpoint N = (2πi) · d31ArithMainTerm N`，
  **无附加假设**。这是「残数定理」那一步在真实 `d31` 层级的精确形式，
  仅用 `PerronContour.lean:1325` 的 `perron_endpointWeight_sum`。
* `d31PerronTruncVertAtH_tendsto_arith`（2030）：固定 `N`、`0 < c` 时
  `d31PerronTruncVertAtH N c T → (2πi) · d31ArithMainTerm N`（`T → ∞`）。
* `d31PerronTruncVert_arith_error_le`（2040）：**真实（非模型）截断 Perron 表示 + 显式误差**。
  `9 ≤ N` 时（用以推出 `0 < perronC N` 与 `1 ≤ paperImHeight N`）
  `‖d31PerronTruncVert N − (2πi)·d31ArithMainTerm N‖
   ≤ ∑ kp, ‖κ/(N+k)·D31Coeff‖ · perronEndpointErrorMinC (perronC N) (paperImHeight N) y_kp`。
* `d31TruncErrSum`（2073）／`d31PerronTruncVert_arith_error_le_sum`（2079）：把上面的右端
  命名为 `d31TruncErrSum N`。
* `typeI_Vmin_eq_d31PerronVert_of_arith_o`（2094）：**归约定理**。
  `h1 : ‖VminComp (majorArcs N) N 3 1 − (2πi)·d31ArithMainTerm N‖ = o(N / logN N)` 且
  `h2 : d31TruncErrSum N = o(N / logN N)` ⟹ `typeI_Vmin_eq_d31PerronVert_o`。
  （`abel` 分解 + `norm_add_le` + `div_le_div_of_nonneg_right` + `squeeze_zero'`。）
* `d31PerronEndpoint_o_iff_arith`（2144）：`d31PerronEndpoint_o` **等价**于
  `(2πi)·d31ArithMainTerm` 可忽略 —— 即公理中的全部解析内容已经变成一个
  纯有限和（算术）命题。
* `Vmin_31_perron_of_arith_o`（2160）：**`Vmin_31_perron_axiom` 的陈述**
  （`‖VminComp (majorArcs N) N 3 1 − R1 N‖ = o(N / logN N)`）由三个显式断言
  `h1`（Vmin 与算术主项之差可忽略）、`h2`（截断误差和可忽略）、
  `hE`（算术主项可忽略，即 `d31PerronEndpoint_o`）推出；
  该定理**不使用** `Vmin_31_perron_axiom`，也**不使用** `pnt_effective`／RH。

六条新定理（2067/2068/2069、2139/2140、2171/2172 的 `#print axioms`）均为
**[propext, choice, Quot.sound]**。

**本阶段仍未消除公理**：`Vmin_31_perron_axiom` 原样留在
`Goldbach/Chapter19_ZeroResidual.lean:644`，`^axiom ` 计数 **15**，`by sorry` 计数 **0**，
`lake build` 全绿（8803 jobs）。§2zE 的作用是给出一个**可审计的归约清单**：
要消除该公理，只需在仓库内证明下面三件事 —— 
(1) `d31TruncErrSum N = o(N / logN N)`（解析／振荡，但完全显式：
`perronEndpointErrorMinC c T y = if y = 1 then π else perronMinConst c · 2y^c · min 1 (1/(T|log y|))`，
在 `T = (N:ℝ)^(4 + perronEps N)`、`c ≤ 3` 下约化为 `∑ ‖a_kp‖ y_kp^c / N^(4+ε)` 的 ℓ¹ 控制）；
(2) `‖VminComp (majorArcs N) N 3 1 − (2πi)·d31ArithMainTerm N‖ = o(N / logN N)`（把 §18/§19 的
Ramanujan 和主项与 `D31Coeff` 的有限和对照，纯算术）；
(3) `‖(2πi)·d31ArithMainTerm N‖ = o(N / logN N)`（即 `d31PerronEndpoint_o`）。
这三条中的任何一条被证明，都是对公理的**实质**削弱；三条齐全则公理可被删除。

### §2zF（公理的解析内容全部定理化：剩余内容等价于纯算术断言，已完成）

**关键观察**：§2zz 已经在**无公理**条件下证明了真实截断 Perron 积分与端点留数和的差
`o(N / logN N)`（`D31_phi_perron_truncation_endpoint_o`，本文件 1242 行，
`#print axioms = [propext, choice, Quot.sound]`，1264 处打印）。把它与 §2zD 的
`d31PerronEndpoint_eq_arith` 串联，§2zE(1) 里列出的第 (1) 项**不再是待证事项**。
本阶段据此完成归约（`Goldbach/PerronTypeIHorizontal.lean` 现 2286 行）：

* `typeI_Vmin_eq_arith_o`（2178）：**纯算术**命题 —— `VminComp (majorArcs N) N 3 1`
  与有限和 `(2πi)·d31ArithMainTerm N` 之差是 `o(N / logN N)`。不含积分、不含围道、
  不含零点信息，只有 `κ N k`、`D31Coeff N p`、`Finset.filter` 与有理数
  `y_kp = (N+k)/(p₁+p₂)` 的大小比较。
* `d31PerronTruncVert_sub_arith_o`（2183）：
  `‖d31PerronTruncVert N − (2πi)·d31ArithMainTerm N‖ = o(N / logN N)`。
  仅由 `D31_phi_perron_truncation_endpoint_o` + `d31PerronEndpoint_eq_arith` 得到。
* `typeI_Vmin_eq_d31PerronVert_iff_arith`（2194）：**等价**
  `typeI_Vmin_eq_d31PerronVert_o ↔ typeI_Vmin_eq_arith_o`。
  证明为双向 `squeeze_zero'` + `abel` 分解 + `norm_sub_le`/`norm_add_le` +
  `div_le_div_of_nonneg_right` + `simp only [div_eq_mul_inv, add_mul]`。
  该声明加了 `set_option maxHeartbeats 4000000`（2191）：`d31ArithMainTerm` 展开后是
  一个巨大的 `Finset.sum`/`Finset.filter` 项，`whnf` 在默认 2·10⁵ heartbeats 下超时；
  这一写法与仓库既有的 `Chapter10_SingularSeries.lean:1324`、`Chapter11c_EFBound.lean:141`
  等处一致，**不是**用 `sorry`/公理糊过去的。
* `Vmin_31_perron_of_arith_only`（2271）：**`Vmin_31_perron_axiom` 的陈述**
  `‖VminComp (majorArcs N) N 3 1 − R1 N‖ = o(N / logN N)` 现在只由两个纯算术假设推出：
  `typeI_Vmin_eq_arith_o` 与 `‖(2πi)·d31ArithMainTerm N‖ = o(N / logN N)`
  （后者经 `d31PerronEndpoint_o_iff_arith` 等价于 `d31PerronEndpoint_o`）。
  截断 Perron 公式、围道移动、残数定理、横坐标可任选 —— 这些解析内容**已经全部是定理**，
  不再以假设形式出现。该证明不使用 `Vmin_31_perron_axiom`、不使用 `pnt_effective`、
  不使用 RH 型假设 `zeta_zeros_critical_strip`。

三条新定理的 `#print axioms`（2282/2283/2284）均为 **[propext, choice, Quot.sound]**。

**本阶段仍未消除公理**：`Vmin_31_perron_axiom` 原样保留在
`Goldbach/Chapter19_ZeroResidual.lean:644`；`by sorry` = **0**，`^axiom ` = **15**，
`lake build` 全绿（8803 jobs）。之所以仍需要它（或 §2zF(3) 的两个算术假设），
是因为 `d31ArithMainTerm` 是一个带 `κ`、`ρ` 权重的二维有限和，
把它化为 `R1`/`VminComp` 的算术主项属于论文 Appendix B 的**算术**部分
（Ramanujan 和求值 + `D31Coeff` 的组合恒等式），仓库里尚无该恒等式。
换言之：公理现在的**唯一**剩余内容是
`typeI_Vmin_eq_arith_o`（+ 主项可忽略），这是一个可以在不改任何解析定义的前提下
直接攻击的有限和命题。下一步真实目标：证明
`d31ArithMainTerm N` 与仓库已有的 `R1 N` / `sumRamanujanN` 表达式之间的显式恒等式。

### §2zG（算术主项的筛选条件去除法化，已完成）

`Goldbach/PerronTypeIHorizontal.lean`（现 2334 行）：

* `d31_d_pos`（2289，private）：指标集上的 `0 < (p₁+p₂ : ℝ)`（`Finset.mem_product.mp` +
  `D31_index_pos`）。
* `d31ArithMainTerm_filters`（2295）：把 §2zD 的有限算术主项改写成**不含除法**的形式 ——
  `1 < (N+k)/d` 换成 `d < (N:ℝ)+k`，`(N+k)/d = 1` 换成 `(N:ℝ)+k = d`
  （`Finset.filter_congr` + `lt_div_iff₀` + `one_mul` + `div_eq_one_iff_eq`）。
  于是 `typeI_Vmin_eq_arith_o` 的完整内容现在只涉及
  `κ N k`、`D31Coeff N p`、`(N:ℂ)+(k:ℂ)` 的除法权重，以及整数比较
  `p₁+p₂ ≶ N+k`：**没有积分、没有围道、没有 `Real.log`、没有零点**。
  `#print axioms = [propext, choice, Quot.sound]`（2332）。

顺带记录的对接点（供下一阶段攻击算术部分）：`Goldbach/PerronD31.lean:3131` 已有
`VminComp (majorArcs N) N 3 1 = Σ_{m+n=N} D31Coeff N (m,n) − ∫_{majorArcs} F₃·E₁·e(−Nα)`
的精确分解，`Goldbach/Chapter19b_V31Major.lean:109` 有 `R1 N` 的 `Icc (2−N) N` 求和展开；
`typeI_Vmin_eq_arith_o` 正是连接这两个表达式与 `d31ArithMainTerm` 的桥梁。

**公理仍未消除**：`Vmin_31_perron_axiom` 在 `Goldbach/Chapter19_ZeroResidual.lean:644`
原样保留；`by sorry` = **0**，`^axiom ` = **15**，`lake build` 全绿（8803 jobs）。
§2zF+§2zG 之后，消除该公理**只需要**两个纯算术命题
（`typeI_Vmin_eq_arith_o` 与 `‖d31ArithMainTerm N‖ = o(N / logN N)`）；
本阶段没有证明其中任何一个，因此公理必须保留。

### §2zH（常数因子脱除：公理剩余内容化到最简算术形式，已完成）

- `Goldbach/PerronTypeIHorizontal.lean:2337` `norm_twoPiI_mul_arith_o_iff`：
  `Tendsto (fun N => ‖(2πi)·d31ArithMainTerm N‖ / (N/logN N)) atTop (𝓝 0)`
  **↔** `Tendsto (fun N => ‖d31ArithMainTerm N‖ / (N/logN N)) atTop (𝓝 0)`。
  证明只用 `norm_mul`、`inv_mul_cancel₀`（`0 < ‖(2πi : ℂ)‖`，由
  `norm_pos_iff.mpr` + `mul_ne_zero`/`Complex.I_ne_zero`/`Real.pi_pos` 得到）、
  `div_le_div_of_nonneg_right`、`squeeze_zero'`（显式给出被控函数 `g`，否则
  `g` 的隐式实参无法合成）、以及 `Tendsto.mul tendsto_const_nhds`。
  这是**等价**改写，不是弱化。
- `Goldbach/PerronTypeIHorizontal.lean:2383` `Vmin_31_perron_of_arith_min`：
  由两条**纯算术**假设
  (1) `typeI_Vmin_eq_arith_o`，
  (2) `‖d31ArithMainTerm N‖ = o(N/logN N)`（无 `2πi` 常数因子）
  推出 `Vmin_31_perron_axiom` 的**逐字陈述**
  `Tendsto (fun N => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / (N/logN N)) atTop (𝓝 0)`。
- `#print axioms`（文件内打印于 2390/2391 行）对两条新定理均为
  `[propext, choice, Quot.sound]` —— 不含 `Vmin_31_perron_axiom`，不含 `sorryAx`。

**本阶段仍未消除公理**：`Vmin_31_perron_axiom` 原样保留在
`Goldbach/Chapter19_ZeroResidual.lean:644`；全仓 `by sorry` 计数 0，
`^axiom ` 计数 15，`lake build` 全量通过（8803 jobs）。
复分析/Perron/围道内容至此已全部定理化：剩余的两条假设中，
(1) 是 `Vmin`（含 `D31` 型 Perron 积分）与有限算术和 `d31ArithMainTerm` 的比较，
(2) 是该有限算术和（`κ`、`D31Coeff`、权重 `1/(N+k)`，筛选条件为整数比较
`p₁+p₂ ≶ N+k`，见 §2zG）本身的大小估计 —— 这正是论文 Appendix B 中
需要由奇异级数/主弧算术估计完成的部分（衔接点：
`Goldbach/PerronD31.lean:3131`、`Goldbach/Chapter19b_V31Major.lean:109`）。
下一步真实目标：把 `d31ArithMainTerm N` 与
`Σ_{m+n=N} D31Coeff N (m,n)`（以及 `R1 N` 的 `κ`-卷积形式）显式联系起来，
攻击 `typeI_Vmin_eq_arith_o` 与 `‖d31ArithMainTerm N‖ = o(N/logN N)`。

### §2zI（算术主项的素数支撑结构，已完成）

- `Goldbach/PerronTypeIHorizontal.lean:2395` `d31Coeff_notPrime`：
  `¬ p.2.Prime → D31Coeff N p = 0`（由 `rhoWeight N n = if n.Prime then weight N n else 0`，
  见 `Goldbach/Chapter16_LaplaceMellin.lean:43`）。
- `Goldbach/PerronTypeIHorizontal.lean:2402` `d31_sum_filter_eq_prime`（private）：
  任意筛选和 `∑ kp ∈ s.filter E, f kp`（`f` 为 `κ N k /(N+k) · D31Coeff N p`）等于把筛选条件
  加强为 `E kp ∧ kp.2.2.Prime` 后的和。证明用 `Finset.sum_filter` +
  `Finset.sum_congr` + `by_cases`（`rcases ... with` 会因 `Classical.dec` 实例
  出现在 `if` 条件里而报 "result is not type correct"）。
- `Goldbach/PerronTypeIHorizontal.lean:2422` `d31ArithMainTerm_prime`：
  `d31ArithMainTerm N` 的两个筛选和都可以把筛选条件写成
  **`p₁ + p₂ < N + k`（或 `= N + k`）且 `p₂` 为素数**；即公理剩余的算术内容
  是 `Λ₃(p₁) · ρ_{p₂}`（`p₂` 取遍素数）在位移 `k` 下的 Ramanujan 加权和。
- `#print axioms`（打印于 2447/2448 行）：两条均为 `[propext, choice, Quot.sound]`。

**本阶段仍未消除公理**：`Vmin_31_perron_axiom` 原样保留在
`Goldbach/Chapter19_ZeroResidual.lean:644`；全仓 `by sorry` = 0，`^axiom ` = 15，
`lake build` 全量通过（8803 jobs）。

**公理剩余内容的数学定位（§2zH + §2zI 之后）**：要消去公理，只需证明两条纯算术命题

1. `typeI_Vmin_eq_arith_o`：`‖VminComp (majorArcs N) N 3 1 − (2πi)·d31ArithMainTerm N‖ = o(N/logN N)`；
2. `‖d31ArithMainTerm N‖ = o(N/logN N)`（常数 `2π` 已由 §2zH 脱去）。

而 `d31ArithMainTerm` 的权重 `kappa N k` 正是小弧 Ramanujan 和：
`kappa N 0 = volume (minorArcs N)`（`Goldbach/Chapter17_Ramanujan.lean:25`）、
`|kappa N 0| ≤ 1`（同文件 2527）；配合
`VminComp_eq_D31Conv_sub_major`（`Goldbach/PerronD31.lean:3135`，把 `VminComp` 写成
`Σ_{m+n=N} D31Coeff N (m,n)` 减去大弧积分）与
`R1_eq_kappa_swapped`（`Goldbach/Chapter19b_V31Major.lean:109`），
可见 (1)(2) 等价于论文 Appendix B 中依赖奇异级数下界与有效 PNT 的
**主弧/素数计数算术估计**本身 —— 这不属于"缺失的复分析/Perron 表示与围道移动引理"，
因此按目标要求**继续以公理形式保留**，不以 sorry 或弱化命题替代。

### §2zJ（公理 ⟺ 纯算术小性，条件于解析精度；已完成）

- `Goldbach/PerronTypeIHorizontal.lean:2454` `arith_o_of_Vmin_31_perron`：
  把 `Vmin_31_perron_axiom` 的**陈述**（作为假设 `hax`，不是引用公理）与
  `typeI_Vmin_eq_arith_o` 合起来，推出
  `Tendsto (fun N => ‖d31ArithMainTerm N‖ / (N/logN N)) atTop (𝓝 0)`。
  证明：三点三角不等式
  `‖X‖ ≤ ‖X−Y‖ + ‖Y−Z‖ + ‖Z‖`（`X = (2πi)·d31ArithMainTerm N`，
  `Y = VminComp (majorArcs N) N 3 1`，`Z = R1 N`），其中
  `X = (X−Y)+(Y−Z)+Z` 由 `abel`，`norm_add_le` 两次 + `add_le_add _ (le_refl _)`，
  `‖X−Y‖ = ‖Y−X‖` 由 `norm_sub_rev`；再 `div_le_div_of_nonneg_right` + `squeeze_zero'`，
  极限端用 `R1_o_div_NL`（无条件，`PerronTypeIHorizontal.lean:1269`）。
  注意：不能用 `rw [hdecomp]` 直接改写目标 —— 它会把右边
  `‖Y − X‖` 里的 `X` 一并展开；改为 `set X/Y/Z` + `le_of_eq (congrArg norm ht)`。
- `Goldbach/PerronTypeIHorizontal.lean:2488` `arith_o_iff_Vmin_31_perron`：
  **在解析精度假设 `typeI_Vmin_eq_arith_o` 之下**
  ```
  Vmin_31_perron_axiom 的陈述  ↔  ‖d31ArithMainTerm N‖ = o(N / logN N)
  ```
  两个方向分别为 `arith_o_of_Vmin_31_perron` 与 `Vmin_31_perron_of_arith_min`（§2zH）。
- `#print axioms`（打印于 2496/2497 行）：两条均为 `[propext, choice, Quot.sound]`
  —— 不依赖 `Vmin_31_perron_axiom`，不依赖 `sorryAx`。

**结论（本阶段的准确含义）**：`Vmin_31_perron_axiom` 的复分析/Perron/围道内容
已被 §2zC–§2zH 全部定理化；§2zJ 进一步说明，一旦 `typeI_Vmin_eq_arith_o`
（即 Perron 表示对 `Vmin` 的逼近精度）被证明，公理就**等价于**
`‖d31ArithMainTerm N‖ = o(N / logN N)` —— 即 §2zI 所刻画的
`Λ₃(p₁) · ρ_{p₂}`（`p₂` 素数、`p₁+p₂ ≶ N+k`）的 Ramanujan（`κ`）加权和的小性。
这一步把公理压缩到**单一**算术命题上（条件于 (1)），但仍未消去公理本身：
`Vmin_31_perron_axiom` 原样保留在 `Goldbach/Chapter19_ZeroResidual.lean:644`，
全仓 `by sorry` = 0，`^axiom ` = 15，`lake build` 全量通过（8803 jobs）。

**下一步真实目标**：证明 `typeI_Vmin_eq_arith_o`（把 `VminComp` 的
`Σ_{m+n=N} D31Coeff N (m,n) − ∫_{majorArcs}` 表达式（`PerronD31.lean:3135`
`VminComp_eq_D31Conv_sub_major`）与 `d31ArithMainTerm` 的
`κ`-加权累积和比较；`κ N 0 = volume (minorArcs N)` 见
`Chapter17_Ramanujan.lean:25`），随后用 §2zJ 只剩单一算术估计。

### §2zK（算术小性的 ℓ¹ 充分条件：公理的算术半边被推到可验证的形式，已完成）

- `Goldbach/PerronTypeIHorizontal.lean:2501` `d31ArithMainTerm_norm_le_sum`（无条件）：
  ```
  ‖d31ArithMainTerm N‖ ≤ 2 · Σ_{k ∈ [2−N, N]} Σ_{p ∈ D31Idx N}
        ‖κ N k /(N + k) · D31Coeff N p‖
  ```
  证明：`d31ArithMainTerm_filters`（§2zG）+ `norm_add_le` +
  `norm_sum_le` + `Finset.sum_le_sum_of_subset_of_nonneg`（`filter ⊆ base`）+
  `norm_mul_le` + `‖(1/2 : ℂ)‖ ≤ 1`（先 `norm_num` 证明
  `(1/2 : ℂ) = ((1/2 : ℝ) : ℂ)`，再 `norm_ofReal_eq_abs`；本仓库无
  `Complex.norm_eq_abs` / `Finset.norm_sum_le` 这两个名字，用无修饰 `norm_sum_le`）+
  `mul_le_of_le_one_left` + `two_mul`。
- `Goldbach/PerronTypeIHorizontal.lean:2525` `arith_o_of_arithAbsSum_o`：
  上述 ℓ¹ 和为 `o(N / logN N)` ⟹ `‖d31ArithMainTerm N‖ = o(N / logN N)`（`squeeze_zero'`
  显式给出控制函数）。
- `Goldbach/PerronTypeIHorizontal.lean:2547` `Vmin_31_perron_of_arithAbs_o`：
  **最终充分条件对**：`typeI_Vmin_eq_arith_o`（解析/围道缺口）
  ＋ ℓ¹ 小性（算术缺口）⟹ `Vmin_31_perron_axiom` 的逐字陈述。
- `#print axioms`（打印于 2557/2558/2559 行）：三条均为 `[propext, choice, Quot.sound]`。

**本阶段仍未消除公理**：`Vmin_31_perron_axiom` 原样保留在
`Goldbach/Chapter19_ZeroResidual.lean:644`；全仓 `by sorry` = 0，`^axiom ` = 15，
`lake build` 全量通过（8803 jobs）。

**当前公理的四条等价/归约入口（本模块内部命名）**
1. `typeI_perronRectInversion_o a b T`（§2yy，带四条矩形侧条件）↔ 公理陈述；
2. `typeI_Vmin_eq_paperPerron_o`（§2yy2，**无侧条件**，纸面竖线 `Re s = 2 + perronEps N / 2`）↔ 公理陈述；
3. `typeI_Vmin_eq_d31PerronVert_o`（§2zA，截断竖线 `d31PerronTruncVert`，横坐标可任取 `c ∈ [2,3]`，§2zB(4)）；
4. `typeI_Vmin_eq_arith_o` ∧ `‖d31ArithMainTerm N‖ = o(N/logN N)`（§2zF/§2zH/§2zJ），
   其中第二条已化为 ℓ¹ 形式（本节）。

**下一真实目标（唯一剩下的复分析缺口）**：把 2 与 3 接起来，即证明
`‖centeredPerronTildePaper N − d31PerronTruncVert N‖ = o(N / logN N)` ——
差别只在 **中心化因子** `Φ = centeredResiduePhiExt N`（`‖Φ(s) − 1‖` 在竖线上的估计）
与两条横坐标 `2 + perronEps N / 2` vs `perronC N = 2 + log(logN N)/logN N`
（后者由 §2zB(2)(3) 的 `d31PerronTruncVertAt_shift_bound` 控制，需
`perronEps N ≤ 1`，可由 `Real.log_div_rpow` + `Tendsto.eventually` 得到）。
一旦此桥建成，§2zJ 的等价性使公理完全等价于单条 ℓ¹ 算术小性。


### §2zL（迁移到**纸面横坐标** `2 + perronEps N / 2`：N 相关的围道移动，已完成）

§2zB(3)(4) 的横坐标迁移只覆盖**固定** `c ∈ [2,3]`，而论文 Appendix B 的中心化围道用的是
N 相关实部 `2 + perronEps N / 2`（见 `Goldbach/PerronCenteredHorizontal.lean:1487` 等）。
本阶段把该迁移补齐。全部在 `Goldbach/PerronTypeIHorizontal.lean` 的
`Goldbach.TypeIReduction.T31h` 中：

1. `eventually_paperLine_ge_two`（2568）/ `eventually_paperLine_le_three`（2573）：
   纸面横坐标事件性落入 `[2,3]`，直接由 `Goldbach/PerronD31.lean:7410/7420` 的
   `eventually_perronEps_pos`、`eventually_perronEps_lt_one`（后者的源头是
   `isLittleO_log_rpow_rpow_atTop`）得到，**无需**新证 `perronEps` 的解析界。
2. `div_logN_ge_one_eventually`（2578，private）：`∀ᶠ N, 1 ≤ (N:ℝ)/logN N`
   （`Real.log_le_sub_one_of_pos` + `logN N = Real.log (N:ℝ)` 的定义展开，
   所以 `have h2 : logN N ≤ (N:ℝ) := by show Real.log (N:ℝ) ≤ (N:ℝ)` 可行）。
3. `paperLine_shift_norm_le`（2593，private）：**定量**界
   `‖d31PerronTruncVert N − d31PerronTruncVertAt N (2 + perronEps N/2)‖
    ≤ 20480 · (paramP N · log⁶N / N)`。
   沿用 §2zB(3) 的三段吸收：`shift_norm_le_of_interval`（对称形式，含 `|b−a|`）
   + `N^(3:ℝ)/T ≤ 1/N`（`T = N^(4+perronEps N) ≥ N⁴`）
   + `1 + paramP·(1+log(N+1))² ≤ 10·paramP·log²N`（`N ≥ 9`）。
   新点在于 `|b − a| ≤ 1` 现在由「两条竖线实部同落 `[2,3]`」推出（`abs_sub_le_iff`），
   不再依赖固定 `c` 的假设。
4. `d31PerronTruncVert_sub_paperLine_o`（2679）：由 3 + `CrossTerm.tendsto_P_pow_mul_poly_div_N 1 6`
   与 `1 ≤ N/logN N` 得 `‖d31PerronTruncVert N − d31PerronTruncVertAt N (2 + perronEps N/2)‖ = o(N/logN N)`。
5. `typeI_Vmin_eq_d31PerronVert_paperLine`（2707）：
   `(Tendsto ‖VminComp (majorArcs N) N 3 1 − d31PerronTruncVertAt N (2 + perronEps N/2)‖/(N/logN N) → 0)
    ↔ typeI_Vmin_eq_d31PerronVert_o`。
   即 **`Vmin` 缺口可以原样搬到纸面竖线上陈述**（§2zB(4) 的 N 相关推广，三角不等式双向 squeeze）。

`#print axioms`（2781/2782/2783）= `[propext, choice, Quot.sound]`：本阶段**没有引入任何新公理**，
且这五条对 `pnt_effective` 等解析假设也**无依赖**。

**本阶段仍未消除公理**：`Vmin_31_perron_axiom` 原样保留在 `Goldbach/Chapter19_ZeroResidual.lean:644`
（陈述未弱化）；`by sorry` 计数 0（模块与全仓库）；`^axiom ` 计数 15；
`lake build Goldbach.PerronTypeIHorizontal` 与全量 `lake build` 均通过（8780 / 8803 jobs）。

**公理残余内容的精确位置**（§2zJ + §2zK + §2zL 之后）：
- (a) 解析半边 `typeI_Vmin_eq_arith_o` —— 现在等价于「纸面竖线版本」`typeI_Vmin_eq_d31PerronVert_paperLine`，
  其与 `centeredPerronTildePaper N`（`Goldbach/PerronTypeIReduction.lean:8548`）之间
  **只剩下中心化残差因子 `Φ = centeredResiduePhiExt N` 的 `‖Φ(s) − 1‖` 估计**（横坐标差异已被本阶段吸收）。
- (b) 算术半边 `Σ_{k,p} ‖κ N k /(N+k) · D31Coeff N p‖ = o(N/logN N)`（§2zK 的 ℓ¹ 充分条件，
  等价形式见 §2zJ `arith_o_iff_Vmin_31_perron`）。

**下一真实目标**：估计 `‖centeredResiduePhiExt N s − 1‖` 在线段
`s = (2 + perronEps N/2) + i·t, |t| ≤ N^(4+perronEps N)` 上的积分贡献；
这是 Appendix B 路线中最后一个未构造的复分析引理。

**tactic 记录**（本阶段踩坑）：
- `prod_bound` 需要「乘上系数后的」不等式：必须先用
  `mul_le_mul_of_nonneg_left hlen (by norm_num : (0:ℝ) ≤ (2048:ℝ))` 造出 `hlen'`，
  直接传 `hlen`（`|b−a| ≤ 1`）会与应用类型不匹配。
- `convert tendsto_const_nhds.mul h using 1` 在 `Tendsto` 上会额外留下
  `𝓝 0 = 𝓝 (20480 * 0)`，需补一条 `· norm_num`。
- 本版本 `norm_sub_rev` 是**等式**，作 `≤` 参数前要 `le_of_eq`；
  替换和式右项要用 `add_le_add_right`（`add_le_add_left` 会加错一侧）。
- 事件性引理若写成 `(2:ℝ) ≤ 3 ∧ 2 + eps/2 ≤ 3` 会把下界降级成平凡式，
  使后续 `⟨hb2, hb3⟩` 形状不匹配；下界应独立成 `eventually_paperLine_ge_two`。


### §2zM（Φ-中心化缺口具名 + Appendix B 路线的完整逻辑装配，已完成）

§2zL 吸收了**横坐标**差异后，纸面围道上唯一剩下的复分析内容就是**中心化残差因子**
`Phi = centeredResiduePhiExt N`。本阶段把它具名并闭合整条路线的逻辑结构。
全部在 `Goldbach/PerronTypeIHorizontal.lean`（`Goldbach.TypeIReduction.T31h`）：

1. `typeI_paperPerron_eq_d31VertPaperLine_o`（2796）：**具名 Φ 缺口**
   `‖centeredPerronTildePaper N − d31PerronTruncVertAt N (2 + perronEps N/2)‖ = o(N/logN N)`
   （`centeredPerronTildePaper` 见 `Goldbach/PerronTypeIReduction.lean:8538`）。
2. `d31VertPaperLine_o_of_paperPerron_and_phiGap`（2803）：
   `typeI_Vmin_eq_paperPerron_o`（§2yy2 的无侧条件具名缺口）**且** Φ 缺口
   ⟹ `‖VminComp (majorArcs N) N 3 1 − d31PerronTruncVertAt N (2 + perronEps N/2)‖ = o(·)`
   （一次三角不等式 + `squeeze_zero'`，分母用 `hden_eventually`）。
3. `arith_o_of_paperPerron_and_phiGap`（2840）：再经 §2zL(4)
   `typeI_Vmin_eq_d31PerronVert_paperLine` 与 §2zF(2)
   `typeI_Vmin_eq_d31PerronVert_iff_arith` 得**纯算术**断言 `typeI_Vmin_eq_arith_o`。
   ⇒ 在纸面围道上，公理的解析半边被分解为「截断 Perron 公式」+「Φ 中心化」两项。
4. `Vmin_31_perron_of_paperRoute`（2854）：**装配定理** ——
   (A) `typeI_Vmin_eq_paperPerron_o` + (B) Φ 缺口 + (C) `‖d31ArithMainTerm N‖ = o(N/logN N)`
   ⟹ `Vmin_31_perron_axiom` 的**原样**陈述（未弱化）。

`#print axioms`（2863–2866）= `[propext, choice, Quot.sound]`：本节自身不引入任何公理依赖。
（注意 (A) 本身是仓库既有具名缺口；§2yy2 中 `typeI_Vmin_eq_paperPerron_o ↔ 公理` 的
`#print axioms` 额外含 `pnt_effective`，与本节无关。）

**本阶段仍未消除公理**：`Vmin_31_perron_axiom` 原样保留于 `Goldbach/Chapter19_ZeroResidual.lean:644`；
`by sorry` = 0（模块 2869 行、全仓库）；`^axiom ` = 15；
`lake build Goldbach.PerronTypeIHorizontal` = 8780 jobs、全量 `lake build` = 8803 jobs 全绿。

**至此 Appendix B 路线的结构已完全显式化**：公理 ⟸ 三条彼此独立的缺口
- (A) 论文正文的截断 Perron 公式 + 留数清单（`typeI_Vmin_eq_paperPerron_o`，§2yy2 已给出与之等价）；
- (B) **Φ 中心化残差**（`typeI_paperPerron_eq_d31VertPaperLine_o`）—— 本审计识别出的唯一剩余围道引理，
  即本目标（"独立构造缺失的复分析/Perron 表示与围道移动引理"）尚未闭合的那一块；
- (C) 纯算术小性（等价形式 §2zJ，ℓ¹ 充分条件 §2zK）。

**下一真实目标（证明 (B)）**：素材已在 `Goldbach/PerronCenteredContour.lean`
（`differentiable_centeredResiduePhiExt`、`centeredResiduePhiExt_eq`、
`centeredResiduePhiExt_one/two`、`residue_cancellation_at_one/two`）与本文件的核衰减
（`kernel_horiz_le`、`horiz_pair_bound`）。需要的是竖线
`s = (2 + perronEps N/2) + i t, |t| ≤ N^(4 + perronEps N)` 上 `‖Phi(s) − 1‖` 的加权积分估计。

**tactic 记录**：
- `Filter.Tendsto.add` 的结论写作 `𝓝 (0 + 0)`，与目标 `𝓝 0` **不** defeq（`0 + 0` 需 simp）；
  必须 `simpa using Tendsto.add e1 e2`，`exact` 会报 type mismatch。
- `h : A ↔ B` 时 `h.1 = Iff.mp : A → B`、`h.2 = Iff.mpr : B → A`。
  `typeI_Vmin_eq_d31PerronVert_iff_arith : typeI_Vmin_eq_d31PerronVert_o ↔ typeI_Vmin_eq_arith_o`，
  由左取右要用 **.1**（写成 `.2` 会得到反方向）。


### §2zN（Φ 缺口的平行线不变性 + 两条具名解析缺口在 Φ 下的等价，已完成）

§2zM 把公理装配成 (A) 截断 Perron 公式 + (B) Φ 中心化 + (C) 算术小性。本节说明 (B) 的表述
**与所选平行竖线无关**，并证明在 (B) 之下仓库的两条解析缺口 §2yy2 / §2zA **互相等价**，
即「`Vmin` 缺口 = (A) ∧ (B)」的分解是无损的。全部在 `Goldbach/PerronTypeIHorizontal.lean`：

1. `div_norm_triangle`（2876，private）：统一的三点三角不等式
   `‖A−C‖/d ≤ ‖A−B‖/d + ‖B−C‖/d`（分母用 `hden_eventually`）。
2. `o_norm_sub_rev`（2890，private）：`‖f−g‖ = o(d)` ⟹ `‖g−f‖ = o(d)`
   （`squeeze_zero'` + `norm_sub_rev` 是**等式**故需 `le_of_eq`）。
3. `typeI_paperPerron_eq_d31Vert_o`（2904）：Φ 缺口的**未中心化竖线**形式
   `‖centeredPerronTildePaper N − d31PerronTruncVert N‖ = o(N/logN N)`。
4. `phiGap_line_iff`（2910）：Φ 缺口 ⟺ 其纸面横坐标版本
   （只用 §2zL(3) 的 `d31PerronTruncVert_sub_paperLine_o` + 上面两个 helper）。
   ⇒ 攻击 (B) 时可选用**任意一条**平行线；`perronC N` 那条与 §2zE/§2zF 已证的
   `d31PerronTruncVert_sub_arith_o` 直接对接，更省一步。
5. `d31PerronVert_o_of_paperPerron_and_phiGap`（2941）/
   `paperPerron_o_of_d31Vert_and_phiGap`（2958）/
   `paperPerron_iff_d31Vert_of_phiGap`（2976）：
   `typeI_Vmin_eq_paperPerron_o ↔ typeI_Vmin_eq_d31PerronVert_o`（条件于 (B)）。

`#print axioms`（2981–2984）= `[propext, choice, Quot.sound]`（无新公理；
这些是纯围道几何/三角不等式，不依赖 `pnt_effective`）。

**本阶段仍未消除公理**：`Vmin_31_perron_axiom` 原样保留在 `Goldbach/Chapter19_ZeroResidual.lean:644`；
`by sorry` = 0；`^axiom ` = 15；模块与全量 `lake build` 均通过（8780 / 8803 jobs）。

**路线现状（审计结论）**：`Vmin_31_perron_axiom` 的陈述现在被**完全分解**为三条独立缺口，
且它们之间的所有 Perron 表示/围道移动/尺度换算都已是 sorry-free 定理：
- (A) `typeI_Vmin_eq_paperPerron_o` —— 论文 Appendix B.1 的截断 Perron 公式（正文解析内容）；
- (B) `typeI_paperPerron_eq_d31Vert_o` ⟺ `typeI_paperPerron_eq_d31VertPaperLine_o` ——
  **唯一尚未证明的复分析引理**，即 `Phi = centeredResiduePhiExt`（定义见
  `Goldbach/PerronCenteredEstimate.lean:450`，
  `Phi N s = Σ_k κ N k · dslope(perronNum((N+k)+1/2) − perronNum((N+k)−1/2)) 0 s`）
  的 `Phi − 1` 在竖线上的加权积分贡献；
- (C) `‖d31ArithMainTerm N‖ = o(N/logN N)`（§2zJ 等价、§2zK ℓ¹ 充分条件）—— 纯算术内容。
在 (A) 与 (B) 之下 (C) 即公理（`Vmin_31_perron_of_paperRoute`）；
由 §2yy2，(A) 单独已足以推出公理，故 (B) 的意义在于**把 (A) 进一步归约到可计算的留数/算术**。

**下一真实目标**：证明 (B)。需要竖线
`s = c + i t`（`c ∈ {perronC N, 2 + perronEps N/2}`，`|t| ≤ N^(4+perronEps N)`）上
`‖Phi N s − 1‖` 的估计；素材：`PerronCenteredEstimate.lean` /
`PerronCenteredContour.lean` 的 `continuous_centeredResiduePhiExt`、
`differentiable_centeredResiduePhiExt`、`centeredResiduePhiExt_eq`、
`residue_cancellation_at_one/two`，以及本文件的核衰减 `kernel_horiz_le`、`horiz_pair_bound`。

### 勘误（§2zO 记录）：缺口 (B) 不是「`‖Φ − 1‖` 很小」

§2zM/§2zN 里把 (B) 描述成「`Phi − 1` 在竖线上的加权积分贡献」是**不准确的**，正确表述是：

- `centeredPerronTildePaper N` 是一个**围道积分**
  `(1/(2πi)) · vertSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) (2 + perronEps N/2) N^(4+perronEps N)`
  （`Goldbach/PerronTypeIReduction.lean:8538`），而 `d31PerronTruncVert N` 是一个**离散 Perron 和**。
  所以 (B) = **(B1)** 中心化偏差 `Φ_ext − residuePhi` 的估计 + **(B2)** 积分 ↔ 和的转换（留数定理/围道移动），
  二者都不是「`Φ ≈ 1`」。
- `Φ = centeredResiduePhiExt` 的真实量级由 §2zO(5) 给出：
  `‖Φ N s‖ ≤ 3 · (4N)^(Re s − 1) · (1 + P·(2/π)(1+log(N+1))²)`，
  在纸面横坐标 `Re s = 2 + perronEps N/2` 上是 `≈ (4N)^1 · P log²N` —— **远大于 1**，
  故任何以 `‖Φ − 1‖` 为形式的估计都不可能是正确的攻击方向。

### §2zO（中心化因子 Φ 的逐点界 + 竖线段一致界工具，已完成）

为 (B1)/(B2) 铺设**可计算的逐点输入**。全部在 `Goldbach/PerronTypeIHorizontal.lean`，
且全部是**无假设的定理**（只条件于仓库既有的 `2·paramP²≤N` 这种最终可由
`CrossTerm.eventually_two_paramP_sq_le_N` 提供的事实）：

1. `phiExt_sub_residuePhi_norm_le`（2999）：
   `‖Φ_ext N s − residuePhi N s‖ ≤ 2·(4N)^(re s − 1)·Σ_{k∈Icc(2−N,N)} |κ N k|`
   （`centeredResiduePhiExt_eq` 把 `Φ_ext` 换成 `Φ`，再用
   `PerronCenteredEstimate.lean:182` 的 `centeredResiduePhi_sub_norm_le_of_one_le_re`）。
2. `phiExt_sub_residuePhi_norm_le_P`（3007）：把 `κ` 求和换成显式 `paramP` 界
   （`PerronD31.lean:548` 的 `sum_kappa_Icc_le_P`，需 `2·P²≤N`）。
3. `phiExt_norm_le_P`（3017）：`Φ` 本身的大小界（系数 3，`centeredResiduePhi_norm_le`）。
4. `phiExt_sub_residuePhi_norm_le_paperLine`（3040）与 `phiExt_norm_le_paperLine`（3061）：
   **特化到纸面竖线** `s = (2 + perronEps N/2) + it`（任意 `t`），得均匀（`t`-无关）界
   `2·(4N)^(1+perronEps N/2)·(1 + P·(2/π)(1+log(N+1))²)` / 系数 3。
   helper：private `paperLine_re`（3027，`((2+eps/2)+it).re = 2+eps/2`）、
   private `perronEps_nonneg_ofNine`（3031，`9 ≤ N ⟹ 0 ≤ perronEps N`，用于 `re s ≥ 1` 与
   `s ≠ 0` 的验证；`s ≠ 0` 由实部 `≥ 2` 与 `Complex.zero_re` 矛盾得出）。
5. `norm_vertSeg_le_twoT_csup`（3082）：**竖线段积分的一致界**
   `0 ≤ T ⟹ (∀ t ∈ Icc(−T) T, ‖f (c + it)‖ ≤ M) ⟹ ‖vertSeg f c T‖ ≤ 2T·M`。
   用仓库工具 `PerronContour.lean:3778` 的 `norm_intervalIntegral_le_of_forall_Icc`
   （**不需要** `IntervalIntegrable` 假设，这是本节唯一的可行路线）+
   `vertSeg` 的定义 `I • ∫ t in (-T)..T, f (c + t·I)`（`PerronD31.lean:3269`）+
   `norm_smul_le`、`Complex.norm_I`。

`#print axioms`（3094–3097）= `[propext, choice, Quot.sound]`。

** tactic 记录**：`ring` **不能**证明 `≤` 目标（`M*(T+T) ≤ 2*T*M` 必须先
`exact le_of_eq (by ring)`）；`IntervalIntegrable.norm_intervalIntegral_le` 在本 Mathlib 版本
**不存在**；`by_cases` 的两个分支复用同一假设名。

**本阶段仍未消除公理**：`Vmin_31_perron_axiom` 原样保留在 `Goldbach/Chapter19_ZeroResidual.lean:644`。

### §2zP（公理的剩余内容**恰好**是缺口 (A)：双向等价，已完成）

本节是路线上的一次**结构性收敛**：发现既有定理
`centeredPerronTildePaper_R1_o`（`Goldbach/PerronTypeIReduction.lean:8548`，
`‖centeredPerronTildePaper N − R1 N‖ = o(N/logN N)`）的公理依赖**只有** `pnt_effective`
（文件末尾 `#print axioms centeredPerronTildePaper_R1_o` = `[pnt_effective, propext, choice, Quot.sound]`），
**不依赖** `Vmin_31_perron_axiom`。于是公理与缺口 (A) 可以双向缝合：

1. `paperPerron_of_Vmin_31_perron`（3115）：**反向缝合**——公理的陈述 ⟹ `typeI_Vmin_eq_paperPerron_o`。
   用 §2zN 的 private helper `o_norm_sub_rev centeredPerronTildePaper_R1_o`（把
   `‖cp − R1‖ = o` 翻成 `‖R1 − cp‖ = o`）+ `div_norm_triangle`（三点三角）+ `squeeze_zero'`
   + `simpa using h.add hor`。
2. `Vmin_31_perron_iff_paperPerron`（3138）：**`Vmin_31_perron_axiom` 的陈述 ⟺ 缺口 (A)**
   （正向即 §2yy2 的 `Vmin_31_perron_of_Vmin_eq_paperPerron`）。
3. `Vmin_31_perron_iff_d31Vert_o_of_phiGap`（3146）：在 (B) 之下，公理 ⟺ §2zA 的具名缺口
   `typeI_Vmin_eq_d31PerronVert_o`（`Iff.trans` 把 2 与 §2zN(7) 串联）。

`#print axioms`（3198–3201）= `[pnt_effective, propext, choice, Quot.sound]`
（`pnt_effective` 是仓库既有公理之一，非新增；无 `sorryAx`，无 `Vmin_31_perron_axiom` 自依赖）。

**审计结论（路线现状，比 §2zM/§2zN 更严格）**：
- `Vmin_31_perron_axiom` 的**全部**剩余内容 = 缺口 (A)
  `typeI_Vmin_eq_paperPerron_o`，即「真主弧量 `VminComp (majorArcs N) N 3 1` 与模型竖线 Perron
  积分 `centeredPerronTildePaper N` 之差为 `o(N/logN N)`」——这是论文 Appendix B.1 的截断
  Perron 公式 + 真/模型生成函数替换，**唯一**尚未证明的解析内容。
- 缺口 (B)（Φ 中心化 + 积分↔和）与 (C)（算术小性）**不再增加公理内容**：它们各自都能与
  (A) 互换（§2zN(7)、§2zJ、§2zP(3)），因此是 (A) 的等价/推论攻击路径；
  模型侧 `centeredPerronTildePaper = R1 + o` 已由 `pnt_effective` 证明。
- 仍需 `Vmin_31_perron_axiom` 本身保留：仓库没有 (A) 的证明，也没有把 (A) 化归到
  `pnt_effective` 以外已证事实的路径。

**下一真实目标**：证明 (A)。需要 `tildeD31`（模型）与真主弧 `VminComp (majorArcs N) N 3 1` 的
逐点/积分比较：素材为 `PerronTypeIReduction.lean` 的 `tildeD31` 定义与
`centeredTildeD31_phi_vertSeg_shift`、本文件的 `kernel_horiz_le`、`horiz_pair_bound`
以及 `d31PerronTruncVert` ↔ `VminComp` 的既有 §2zE/§2zF 桥。

**本阶段不变量**：`by sorry` = 0（全仓库）；`^axiom ` = 15（未增未删）；
`Goldbach/Chapter19_ZeroResidual.lean:644` 的 `Vmin_31_perron_axiom` 陈述原样保留；
模块 `lake build Goldbach.PerronTypeIHorizontal` 与全量 `lake build` 均通过（8780 / 8803 jobs）。


### §2zQ（缺口 (A) 与 k-域平滑层是**同一个**义务 —— 等价格补全，已完成）

§2zP 把公理归约到缺口 (A)。本节把它并入仓库既有的等价类：`PerronTypeIReduction.lean`
的 §2abe（`:8826`）/§2abf（`:8925`）已经证明

- `Vmin_31_perron_stmt_iff_smoothLayer_o`（`:8980`）——公理陈述 ⟺ `smoothLayer_o`；
- `centeredErrorPaperVert_o_iff_smoothLayer_o`（`:8964`）、
  `centeredErrorPaperVert_o_iff_errorPaperVertSingle`（`:8969`）、
  `smoothLayerSum_o_iff_smoothLayer_o`（`:8948`）；
- 且这些定理的依赖集**不含** `Vmin_31_perron_axiom`（只继承 `pnt_effective`）。

于是在 `Goldbach/PerronTypeIHorizontal.lean` 中只需 `Iff.trans` 串接即可得到完整等价类：

1. `paperPerron_iff_smoothLayer`（3172）：`(A) ↔ smoothLayer_o`。
2. `paperPerron_iff_smoothLayerSum`（3176）：`(A) ↔ smoothLayerSum_o`
   （`κ`-加权平滑层和，即 Prop 18.4b 的严格余项）。
3. `paperPerron_iff_errorPaperVert`（3180）：`(A) ↔ centeredErrorPaperVert_o`
   （纸面竖线围道缺口）。
4. `paperPerron_iff_errorPaperVertSingle`（3185）：`(A) ↔ centeredErrorPaperVertSingle_o`
   （论文 Appendix B 的**单一积分**形式）。
5. `Vmin_31_target_of_paperPerron`（3191）：仅由 (A) 推出定理 19.6 形态
   `‖VminComp (majorArcs N) N 3 1‖ = o(N/logN N)`（经 `Vmin_31_target_of_smooth`）。

`#print axioms`（3198–3204）全部 = `[pnt_effective, propext, choice, Quot.sound]`
（`pnt_effective` 是仓库既有公理；无新增、无 `sorryAx`、无 `Vmin_31_perron_axiom` 自依赖）。

**审计结论（最终形态）**：以下六个命题在仓库里已经**两两等价**，且全部只有
`pnt_effective` 这一条外部假设：

    Vmin_31_perron_axiom 的陈述
      ⟺ typeI_Vmin_eq_paperPerron_o            (§2zP(2)，缺口 A：Appendix B 的截断 Perron 公式)
      ⟺ smoothLayer_o / smoothLayerSum_o       (§2abf, §2zQ(1)(2))
      ⟺ centeredErrorPaperVert_o / …Single_o   (§2abf, §2zQ(3)(4))

⇒ **围道/Perron 表示一侧已无独立义务**：Appendix B 的表示、纸面横坐标迁移（§2zL）、
`Φ`-中心化（§2zO/§2zM/§2zN 的 (B)）与算术小性 (C) 都只是同一义务的不同写法，
它们**不能**再被用来「消除」`Vmin_31_perron_axiom`。真正缺失的解析内容是
`smoothDiffCoeff`（＝ `D31 − tildeD31` 的 k-域系数差）的任何可用界：
全仓库不存在任何直线上的 `D31 − tildeD31` 逐点估计（§2abf 已普查确认）。
故本目标的「逐步消除公理」在**纯围道构造**方向已经收敛到尽头，
剩下的必须是 `D31` 与 `tildeD31` 的真实比较（真生成函数 vs 模型 ζ 侧），
或 `VminComp` 主弧积分与 Perron 被积函数的直接比较（§2zE/§2zF 的桥）。

**本阶段不变量**：`by sorry` = 0（全仓库）；`^axiom ` = 15（未增未删）；
`Goldbach/Chapter19_ZeroResidual.lean:644` 的 `Vmin_31_perron_axiom` 陈述原样保留；
模块与全量 `lake build` 均通过（8780 / 8803 jobs）；提交仅在本地（无 push）。

### §2zR（把 (A) 的**充分条件**量化为纸面线上 `D31 − tildeD31` 的 sup 界，已完成）

§2zQ 把义务收敛到 `D31 − tildeD31`。本节给出**它需要多小**的显式答案，
并把 §2zO 的两件工具（竖线段一致界 + 纸面线上 `Φ` 的均匀界）第一次真正用在
论文自己的单一积分上
（`centeredPerronErrorPaperSingle N = (1/(2πi)) · vertSeg ((D31 N − tildeD31 N) · Φ N)
(2 + perronEps N/2) N^(4+perronEps N)`，`Goldbach/PerronTypeIReduction.lean:8754`）。
全部在 `Goldbach/PerronTypeIHorizontal.lean`：

1. `norm_centeredPerronErrorPaperSingle_le`（3216）：**无条件逐点放大**
   `‖centeredPerronErrorPaperSingle N‖ ≤ 2·N^(4+perronEps N) ·
   (δ N · 3·(4N)^(1+perronEps N/2) · (1 + P·(2/π)(1+log(N+1))²))`，
   假设只有 `9 ≤ N`、`2·P²≤N` 与线上 sup 界 `‖D31−tildeD31‖ ≤ δ N`。
   证明链：`norm_mul_le` → `mul_le_mul_of_nonneg_right (hd t) (norm_nonneg _)`
   → `mul_le_mul_of_nonneg_left (phiExt_norm_le_paperLine …) hδ0`
   → `norm_vertSeg_le_twoT_csup`（§2zO(6)，具名隐式参数 `f`/`c`/`T`/`M`）
   → `norm_mul_one_div_two_pi_I_le`（`:8486`，故无需算 `‖2πi‖`）；
   `hδ0 : 0 ≤ δ N` 由 `hd 0` 与 `norm_nonneg` 直接得到（不需额外假设）。
2. `errorPaperVertSingle_of_paperLineD31Diff`（3252）：把上式除以 `N/logN N`
   并用 `squeeze_zero'` + 显式速率假设 ⟹ `centeredErrorPaperVertSingle_o`。
3. `Vmin_31_perron_of_paperLineD31Diff`（3273）：⟹ **公理的陈述本身**
   （经 §2abd 的 `Vmin_31_perron_of_errorPaperVert_single`）。

`#print axioms`（3290–3292）：(1)(2) = `[propext, choice, Quot.sound]`；
(3) = `[pnt_effective, propext, choice, Quot.sound]`（`pnt_effective` 为既有公理，
**不含** `Vmin_31_perron_axiom`，亦无 `sorryAx`）。

**量化结论（本阶段的新信息）**：要使这条「朴素 sup 界」路线闭合，需要
```
δ N = o( (N/logN N) / (N^(4+perronEps N) · (4N)^(1+perronEps N/2) · P·log²N) )
    ≈ o( N^-(5+3/2·perronEps N) · log^-3 N · P^-1 )
```
即 `D31 N − tildeD31 N` 必须在整条纸面竖线（`|t| ≤ N^(4+perronEps N)`）上有
**多项式级 `≈ N^{-5.5}` 衰减**。仓库目前对 `D31 − tildeD31` 没有任何直线估计
（§2abf 普查），所以公理不能靠继续做围道移动消除——这一步现在有了**可核对的定量门槛**。

**tactic 记录**：`Real.rpow_nonneg (Nat.cast_nonneg N) _`（不要试图对 `(N:ℝ)` 用 `omega`/`exact_mod_cast`）；
`norm_vertSeg_le_twoT_csup` 的隐式 `f c T` 必须具名给出，否则 `Set.Icc (-T) T` 的形状无法匹配；
把带显式首参 `δ : ℕ → ℝ` 的定理当纯假设链调用时必须显式传 `δ`。

**本阶段不变量**：`by sorry` = 0（全仓库）；`^axiom ` = 15（未增未删）；
`Goldbach/Chapter19_ZeroResidual.lean:644` 的 `Vmin_31_perron_axiom` 陈述原样保留；
模块与全量 `lake build` 均通过（8780 / 8803 jobs）；提交仅在本地（无 push）。

### §2zS（§2z 系列的最终状态与等价表，文档阶段）

本节不新增 Lean 声明，只把 §2zA–§2zR 的成果固化成一张**等价/依赖表**，
便于后续工作直接从唯一的真实义务出发。文件：`Goldbach/PerronTypeIHorizontal.lean`
（命名空间 `Goldbach.TypeIReduction.T31h`，3300 行）与既有
`Goldbach/PerronTypeIReduction.lean` 的 §2abc–§2abf。

**已 sorry-free 证明的桥（全部无 `Vmin_31_perron_axiom` 依赖）**

| 桥 | 声明 | 位置 |
|---|---|---|
| 截断 Perron 和 `c = perronC N` ↔ 算术主项 | `d31PerronTruncVert_sub_arith_o`, `typeI_Vmin_eq_d31PerronVert_iff_arith` | 2183, 2194 |
| 迁移到纸面横坐标 `2 + perronEps N/2` | `d31PerronTruncVert_sub_paperLine_o`, `typeI_Vmin_eq_d31PerronVert_paperLine` | 2782, 2783 |
| 竖线段移动 `perronC N ↔ 2 + eps/2` 的一致界 | `paperLine_shift_norm_le`（private） | 2593 |
| Φ-缺口与平行线无关 | `phiGap_line_iff` | 2910 |
| (A) ⟺ §2zA 竖线缺口（条件于 Φ） | `paperPerron_iff_d31Vert_of_phiGap` | 2976 |
| 公理 ⟺ 缺口 (A)（**双向**） | `Vmin_31_perron_iff_paperPerron` | 3138 |
| (A) ⟺ 平滑层 / 两条围道形式 | `paperPerron_iff_smoothLayer(Sum)`, `paperPerron_iff_errorPaperVert(Single)` | 3172–3188 |
| Φ 的纸面线逐点界 + 竖线段一致界 | `phiExt_*_le_paperLine`, `norm_vertSeg_le_twoT_csup` | 3040–3082 |
| (A) 的量化充分条件（sup 界 + 显式速率） | `Vmin_31_perron_of_paperLineD31Diff` | 3273 |

**唯一的真实义务（三条互相等价的写法）**
1. `smoothLayer_o` / `smoothLayerSum_o`：`Σ_j κ N j · smoothDiffCoeff N (N+j) = o(N/logN N)`，
   其中 `smoothDiffCoeff N M = convDiag N M − zeroResidueCoeff N M − epsilonMPole N M`
   （`Chapter19c_V31Difference.lean:31`）。
2. `centeredErrorPaperVertSingle_o`：论文 Appendix B 的单一竖线积分
   `(1/(2πi))·vertSeg ((D31 − tildeD31)·Φ)` 为 `o(N/logN N)`。
3. `typeI_Vmin_eq_paperPerron_o`（缺口 A）：`VminComp (majorArcs N) N 3 1 − centeredPerronTildePaper N = o(N/logN N)`。
   仓库中**不存在**任何直线上的 `D31 − tildeD31` 逐点估计，且 §2zR 显示朴素 sup 路线需要
   `≈ N^{-5.5}` 的衰减，故该义务不能由围道/表示侧的构造消除。

**公理状态**：`Vmin_31_perron_axiom`（`Chapter19_ZeroResidual.lean:644`）**原样保留**，
既未被削弱、未被假设、也未被 `sorry` 绕过；仓库仍然需要它（或上面任一等价义务）
才能推出 Theorem 21.1 / 21.7 一侧的 `V_𝔪 = o(N/logN N)`。
全局不变量：`by sorry` = 0、`^axiom ` = 15、模块与全量 `lake build` 通过（8780 / 8803 jobs）、
提交仅在本地分支 `perron-typei-on-main`（272 个本地提交，未 push）。

### §2zT（把 §2zR 的门槛实例化为一条具名幂次假设，已完成）

§2zS 之后继续新增三条 Lean 声明，让「唯一真实义务」变成一句可以**直接引用**的陈述
（`Goldbach/PerronTypeIHorizontal.lean`）：

1. `paperLineD31DiffPow6`（3296）：具名假设
   `∀ᶠ N, ∀ t : ℝ, ‖D31 N ((2 + perronEps N/2) + it) − tildeD31 N ((2 + perronEps N/2) + it)‖ ≤ N^(-6)`。
2. `Vmin_31_perron_of_pow6`（3302）：该假设 + 对应的显式速率 ⟹ **公理的陈述**
   （`Vmin_31_perron_of_paperLineD31Diff` 的 `δ N = N^(-6)` 实例）。
3. `pow6_suffices`（3315）：同前提 ⟹ **缺口 (A)** `typeI_Vmin_eq_paperPerron_o`
   （即不再提及公理名字，直接给出 §2zQ 等价类中的成员）。

`#print axioms`（3327–3328）= `[pnt_effective, propext, choice, Quot.sound]`
（无 `sorryAx`、无 `Vmin_31_perron_axiom` 依赖）。

**意义**：从此「消除 `Vmin_31_perron_axiom`」在仓库里有两种等价的、可核对的目标写法——
要么证 `paperLineD31DiffPow6` 加上那条速率（它把围道侧全部吸收，已由 §2zO/§2zR 机械完成），
要么证 §2zS 表里的 `smoothLayerSum_o`。二者之间的一切 Perron 表示/围道移动/尺度换算
都已是 sorry-free 定理。

**本阶段不变量**：`by sorry` = 0；`^axiom ` = 15；`Vmin_31_perron_axiom`
（`Chapter19_ZeroResidual.lean:644`）原样保留；模块与全量 `lake build` 通过（8780 / 8803 jobs）；
仅本地提交，未 push。

### §2zU（把 §2zT 的「线义务」翻译回系数语言：加权 ℓ¹ + 显式模型值，已完成）

§2zT 之后新增四条 Lean 声明（`Goldbach/PerronTypeIHorizontal.lean`，均在
namespace `Goldbach.TypeIReduction.T31h` 内，全部**无条件**）：

| 声明 | 内容 | 行号 |
|---|---|---|
| `norm_perronNum_inv_le` | `M ≥ 1`、`re s ≥ 2` ⟹ `‖perronNum (1/M) s‖ ≤ 1/M²`（由 `norm_perronNum_eq_rpow` + `Real.rpow_le_rpow_of_exponent_ge` + `Real.rpow_two`） | 3341 |
| `norm_D31_le_sum_coeff_div_sq` | `re s ≥ 2` ⟹ `‖D31 N s‖ ≤ Σ_{p ∈ D31Idx N} ‖D31Coeff N p‖ / (p.1+p.2)²`（`D31_eq_perron_series` + `norm_sum_le`） | 3357 |
| `norm_D31_sub_tildeD31_le` | 纯三角不等式：`‖D31 N s − tildeD31 N s‖ ≤ (Σ_p ‖D31Coeff N p‖/(m+n)²) + ‖tildeD31 N s‖` | 3372 |
| `pow6_of_coeffBound` | 系数侧有限不等式（逐 `N`、逐 `t` 的右边 `≤ N^(-6)`）**⟹** §2zT 的具名假设 `paperLineD31DiffPow6` | 3380 |

`#print axioms`（3393–3396）= `[propext, choice, Quot.sound]`
（无 `sorryAx`；这三条甚至不依赖 `pnt_effective`，因为它们只是有限和的估计）。

**意义与边界**：至此「消除 `Vmin_31_perron_axiom`」的**充分**义务链完全落到仓库自己的
有限词汇上：

```
Σ_p ‖D31Coeff N p‖/(m+n)² + ‖tildeD31 N s‖ ≤ N^(-6)   -- §2zU(4)
        ⟹ paperLineD31DiffPow6                        -- §2zT
        ⟹ Vmin_31_perron_axiom 的陈述                  -- §2zR（sup 界 + 显式速率）
        ⟹ typeI_Vmin_eq_paperPerron_o ↔ smoothLayerSum_o ↔ …  -- §2zP/§2zQ
        ⟹ Tendsto ‖VminComp (majorArcs N) N 3 1‖ / (N/logN N) = 0  -- §2zQ(5)
```

注意方向：§2zU(4) 是 **⟸（充分性）**，不是等价——线量 `D31 − tildeD31` 的取消可能来自
系数之间的相消，而 ℓ¹ 界看不见相消。因此 `paperLineD31DiffPow6` 仍只是义务的**一种**
充分写法；§2zS 表里的 `smoothLayerSum_o`（利用 `convDiag` 的相消）仍是更弱的替身。
仓库里没有任何 `D31Coeff` 的逐点/带符号取消估计能把 ℓ¹ 版本降下来，这是真实的剩余缺口。

**本阶段不变量**：`by sorry` = 0；`^axiom ` = 15；`Vmin_31_perron_axiom`
（`Chapter19_ZeroResidual.lean:644`）原样保留、未被削弱或绕过；模块与全量 `lake build`
通过（8780 / 8803 jobs）；仅本地提交，未 push；四个先前遗留的未跟踪文件
（`Chapter12n_VminMajor.lean.bak`、`Check.lean`、`Goldbach/_frag2.lean`、
`Goldbach/_frag_remainder.lean`）未被触碰、未被暂存。

### §2zV：`δ N = N^(-6)` 时 §2zR/§2zT 的**速率前提**无条件成立（消除公理只剩一条具名假设）

上一节 §2zU 把「纸面线 `N^(-6)` sup 界」⟹ `paperLineD31DiffPow6` 打通，但 §2zT 的归约里除了
`paperLineD31DiffPow6` 之外还挂着一条**速率前提**
`Tendsto (fun N => 2·N^(4+ε)·(N^(-6)·(3·(4N)^(1+ε/2)·B_N)) / (N/logN N)) → 0`（`ε = perronEps N`，
`B_N = 1 + P_N·(2/π)·(1+log(N+1))²`）。本节证明这条前提**不需要任何假设**：它由仓库里已有的
`perronEps_tendsto_zero`、`logN_ge_one`、`CrossTerm.eventually_two_paramP_sq_le_N`、
`paramP_pos` 直接算出来。于是 `Vmin_31_perron_axiom` 的消除现在只依赖**一条**具名假设。

新增声明（`Goldbach/PerronTypeIHorizontal.lean`，namespace `Goldbach.TypeIReduction.T31h`）：

| 行 | 声明 | `#print axioms` |
|---|---|---|
| 3407 | `private tendsto_log_pow_div_rpow (n : ℕ) (s) (hs : 0 < s) : Tendsto (fun x => log x ^ n / x ^ s) atTop (𝓝 0)` | `[propext, choice, Quot.sound]` |
| 3413–3435 | `private rpow_mul_aux / rpow_div_aux / rpow_half_inv / mul3_le`（指数合并与三因子单调性的算术小引理） | 同上 |
| 3438 | `pow6_rate_tendsto : Tendsto (fun N => 2·N^(4+ε)·(N^(-6)·(3·(4N)^(1+ε/2)·B_N)) / (N/logN N)) atTop (𝓝 0)` | `[propext, choice, Quot.sound]` |
| 3605 | `Vmin_31_perron_of_pow6_only (h : paperLineD31DiffPow6) : Tendsto ‖VminComp (majorArcs N) N 3 1 − R1 N‖ / (N/logN N) → 0` | `[pnt_effective, propext, choice, Quot.sound]` |
| 3611 | `pow6_suffices_only (h : paperLineD31DiffPow6) : typeI_Vmin_eq_paperPerron_o` | `[pnt_effective, propext, choice, Quot.sound]` |
| 3615 | `Vmin_31_perron_of_coeffBound (hcoeff : …) : Tendsto … → 0`（把 §2zU 的系数侧前提与本节串成一条） | `[pnt_effective, propext, choice, Quot.sound]` |

速率证明的指数账目（`N ≥ 9`，故 `ε = perronEps N ≤ 1/3`、`L := log N ≥ 1`）：

* 分子：`N^(4+ε) ≤ N^(13/3)`，`(4N)^(1+ε/2) ≤ (4N)^(7/6) ≤ 16·N^(7/6)`，于是
  `2·N^(4+ε)·N^(-6)·3·(4N)^(1+ε/2)·B_N ≤ 96·N^(-1/2)·B_N`（指数和 `13/3 − 6 + 7/6 = −1/2`）；
* `B_N`：由 `2·P_N² ≤ N` 与 `P_N ≥ 0` 得 `P_N ≤ N`；`log(N+1) ≤ 2L` 得
  `(1+log(N+1))² ≤ 9L²`；故 `B_N ≤ 1 + 9NL² ≤ 18NL²`；
* 除以 `N/L`：`≤ 96·N^(-3/2)·18N·L³ = 1728·N^(-1/2)·L³ → 0`，最后一步用
  `isLittleO_log_rpow_rpow_atTop`（`log³ x = o(x^(1/2))`）+ `squeeze_zero'`。

关键点：粗界 `perronEps N ≤ 1` 会留下 `log³N` 而无法收敛——必须用 `≤ 1/3` 的**紧**版本，
这正是 §2zS 里那条启发式（约需 `N^(-5.5)` 级 sup 界）与本节能真正闭合的原因。

推论阶梯（现在只剩一条具名假设 `paperLineD31DiffPow6`）：

```
Σ_p ‖D31Coeff N p‖/(m+n)² + ‖tildeD31 N s‖ ≤ N^(-6)          (§2zU 系数侧充分条件)
  ⟹ paperLineD31DiffPow6
  ⟹ Tendsto ‖VminComp (majorArcs N) N 3 1 − R1 N‖ / (N/logN N) = 0   (§2zR + §2zV 速率)
  ⟹ Vmin_31_perron_axiom 的陈述
  ⟹ typeI_Vmin_eq_paperPerron_o ↔ smoothLayer(Sum)_o              (§2zP/§2zQ)
```

诚实性说明：本节**没有**证明 `paperLineD31DiffPow6`，也**没有**改动或删除
`Vmin_31_perron_axiom`；它只是把「需要两条前提」降到「需要一条前提」，是归约链的收紧。

阶段不变量：`by sorry` = 0；`^axiom ` = 15；`Vmin_31_perron_axiom` 仍在
`Goldbach/Chapter19_ZeroResidual.lean:644`；`lake build Goldbach.PerronTypeIHorizontal` 与全量
`lake build` 均通过（8780 / 8803 jobs）；仅本地提交、未推送；
`Chapter12n_VminMajor.lean.bak`、`Check.lean`、`Goldbach/_frag2.lean`、
`Goldbach/_frag_remainder.lean` 四个非本次创建的未跟踪文件保持未暂存、未改动。

### §2zW：把最后那条具名假设的门槛从 `N^(-6)` 降到任意 `N^(-A)`（`A > 11/2`）

§2zV 之后，`Vmin_31_perron_axiom` 的消除只剩一条具名假设 `paperLineD31DiffPow6`
（纸面竖线上 `‖D31 N s − tildeD31 N s‖ ≤ N^(-6)`）。本节说明**`-6` 这个数字并没有被证明用到**：
§2zR 的速率前提对任何 `δ N = N^(-A)`（`A > 11/2 = 5.5`）都成立，因此假设可以削弱为
`paperLineD31DiffPow A`。这是对剩余门槛的一次实质放宽（不改变任何已证事实，只让待证目标更弱）。

新增声明（`Goldbach/PerronTypeIHorizontal.lean`，namespace `Goldbach.TypeIReduction.T31h`）：

| 行 | 声明 | `#print axioms` |
|---|---|---|
| 3633 | `private rpow_neg_div (x) (hx : 0 < x) (y) : x ^ (-y) = (x ^ y)⁻¹` | `[propext, choice, Quot.sound]` |
| 3636 | `pow_rate_tendsto {A} (hrate : 11/2 < A) : Tendsto (fun N => 2·N^(4+ε)·(N^(-A)·(3·(4N)^(1+ε/2)·B_N)) / (N/logN N)) atTop (𝓝 0)` | `[propext, choice, Quot.sound]` |
| 3804 | `noncomputable def paperLineD31DiffPow (A : ℝ) : Prop`（参数化的纸面线 sup 假设） | — |
| 3810 | `paperLineD31DiffPow6_le : paperLineD31DiffPow6 → paperLineD31DiffPow 6` | `[propext, choice, Quot.sound]` |
| 3813 | `Vmin_31_perron_of_pow_rate (hA : 11/2 < A) (h : paperLineD31DiffPow A) : Tendsto ‖VminComp (majorArcs N) N 3 1 − R1 N‖/(N/logN N) → 0` | `[pnt_effective, propext, choice, Quot.sound]` |
| 3820 | `pow_rate_suffices (hA) (h) : typeI_Vmin_eq_paperPerron_o` | `[pnt_effective, propext, choice, Quot.sound]` |

指数账目（`ε = perronEps N ≤ 1/3`、`L = logN N ≥ 1`、`B_N ≤ 18NL²`，全部沿用 §2zV）：

```
2·N^(4+ε)·N^(-A)·3·(4N)^(1+ε/2)·B_N / (N/L)
  ≤ 96·N^(11/2−A)·B_N·L/N            (13/3 − A + 7/6 = 11/2 − A)
  =  96·N^(9/2−A)·B_N·L
  ≤ 96·18·N^(9/2−A)·N·L³ = 1728·L³/N^(A−11/2)  → 0  ⟺  A > 11/2
```

`pow6_rate_tendsto`（§2zV）现在是 `pow_rate_tendsto` 在 `A = 6` 处的特例（同一段算术，
仅把常数指数换成 `11/2 − A` / `9/2 − A`）。注意此处易错：`N^(11/2−A)/(N) = N^(9/2−A)`
（指数**减**一），不是 `N^(13/2−A)`。

推论阶梯（更新版）：

```
∃ A > 11/2, paperLineD31DiffPow A
  ⟹ Tendsto ‖VminComp (majorArcs N) N 3 1 − R1 N‖ / (N/logN N) = 0   (§2zR + §2zW)
  ⟹ Vmin_31_perron_axiom 的陈述
  ⟹ typeI_Vmin_eq_paperPerron_o ↔ smoothLayer(Sum)_o                 (§2zP/§2zQ)
```
且由 §2zU：`Σ_p ‖D31Coeff N p‖/(m+n)² + ‖tildeD31 N s‖ ≤ N^(-A)` 是该假设的一个
**充分**（ℓ¹ 型、看不见相消）形式。

诚实性说明：`paperLineD31DiffPow A` 仍未被证明；`Vmin_31_perron_axiom` 原样保留；
本节只把所需幂次从 `6` 降到「任意 `> 11/2`」。

阶段不变量：`by sorry` = 0；`^axiom ` = 15；`Vmin_31_perron_axiom` 仍在
`Goldbach/Chapter19_ZeroResidual.lean:644`；`lake build Goldbach.PerronTypeIHorizontal`
与全量 `lake build` 通过（8780 / 8803 jobs）；仅本地提交、未推送；四个非本次创建的未跟踪文件
（`Chapter12n_VminMajor.lean.bak`、`Check.lean`、`Goldbach/_frag2.lean`、
`Goldbach/_frag_remainder.lean`）未暂存、未改动。

### §2zX：系数侧（ℓ¹）充分条件参数化，并把指数换成纸面线上的 `rpow`

文件：`Goldbach/PerronTypeIHorizontal.lean`（现 3940 行），命名空间
`Goldbach.TypeIReduction.T31h`。

| 行 | 声明 | 作用 |
|---|---|---|
| 3825 | §2zX 区块头 | 说明本节的定位与更新后的阶梯 |
| 3850 | `norm_D31_le_sum_coeff_rpow` | `re s ≥ 2` 时 `‖D31 N s‖ ≤ Σ_p ‖D31Coeff N p‖ · (1/(m+n))^(re s)` |
| 3866 | `norm_D31_sub_tildeD31_le_rpow` | 同上的 `‖D31 − tildeD31‖` 版本 |
| 3874 | `coeffRpowBoundPow A` | 带参数 `A` 的系数侧充分假设（用 `2 + perronEps N/2` 作指数） |
| 3881 | `paperLineD31DiffPow_of_coeffRpowBound` | `coeffRpowBoundPow A ⟹ paperLineD31DiffPow A` |
| 3896 | `Vmin_31_perron_of_coeffRpowBound` | 加上 `A > 11/2` ⟹ 公理的陈述（`o(N/logN N)`） |
| 3903 | `coeffRpowBound_suffices` | 同样 ⟹ `typeI_Vmin_eq_paperPerron_o`，即缺口 (A) 关闭 |

两处**严格改进**（相对 §2zU/§2zW）：

1. §2zU(1) 用粗界 `‖perronNum (1/M) s‖ ≤ 1/M²`；本节直接用仓库已有的等式
   `norm_perronNum_eq_rpow : ‖perronNum x s‖ = x ^ s.re`（`0 < x`）。在纸面线
   `re s = 2 + perronEps N / 2 > 2` 且 `1/(m+n) ≤ 1` 时，
   `(1/(m+n))^(2+ε/2) ≤ (1/(m+n))²`，所以新假设 `coeffRpowBoundPow A` 比
   §2zU 的 `pow6_of_coeffBound` 前提**更弱**（更容易成立），而结论更强（任意 `A`）。
2. §2zU 的系数假设只对接 `A = 6`；本节把它接到 §2zW 的参数化阶梯上，
   于是「系数侧 ℓ¹ 约束 ⟹ 纸面线 sup 约束 ⟹ 速率 ⟹ 公理陈述」在同一个 `A` 下贯通。

证明内容都是实的：`D31_eq_perron_series`（有限 Perron 和）+ `norm_sum_le` +
`norm_mul_le` + `norm_perronNum_eq_rpow`，以及 `norm_sub_le` 与纸面线的
`2 ≤ 2 + perronEps N / 2`（用 `perronEps_nonneg_ofNine`）。
`#print axioms`：`norm_D31_le_sum_coeff_rpow`、`paperLineD31DiffPow_of_coeffRpowBound`
= `[propext, choice, Quot.sound]`；`Vmin_31_perron_of_coeffRpowBound`、
`coeffRpowBound_suffices` = `[pnt_effective, propext, choice, Quot.sound]`（无 `sorryAx`）。

诚实性说明：本节仍是**充分**条件路线（三角不等式看不见 `D31` 与 `tildeD31` 的相消），
`coeffRpowBoundPow A` 本身没有被证明，而且它的右端含 `‖tildeD31 N s‖`——该项在纸面线上
因为离 `s = 2` 的极点只有 `perronEps N / 2` 距离而**不衰减**，所以 ℓ¹ 形式几乎必然无法成立；
真正的证明必须走 `D31 − tildeD31` 的相消/围道移动（如
`Goldbach/PerronCenteredContour.lean:1798` 的 `centeredD31_sub_tildeD31_residue` 路线）。
`Vmin_31_perron_axiom` 原样保留，未被削弱或删除。

阶段不变量：`by sorry` = 0；`^axiom ` = 15；`Vmin_31_perron_axiom` 仍在
`Goldbach/Chapter19_ZeroResidual.lean:644`；`lake build Goldbach.PerronTypeIHorizontal`
与全量 `lake build` 通过（8780 / 8803 jobs）；仅本地提交、未推送；四个非本次创建的未跟踪文件
（`Chapter12n_VminMajor.lean.bak`、`Check.lean`、`Goldbach/_frag2.lean`、
`Goldbach/_frag_remainder.lean`）未暂存、未改动。

### §2zY：`tildeD31` 的一般极点距离上界（真正可用的纸面线复分析估计）

文件：`Goldbach/PerronTypeIHorizontal.lean`（现 4091 行），命名空间
`Goldbach.TypeIReduction.T31h`。

| 行 | 声明 | 作用 |
|---|---|---|
| 3909 | §2zY 区块头 | 指出 §2gg21 在纸面线上失效的原因 |
| 3935 | `norm_div_mul_sq2_le` | `0 < d ≤ ‖z‖ ⟹ ‖n/(L·z²)‖ ≤ A/(L·d²)`（二阶极点的正确代价） |
| 3950 | `norm_div_sq2_le` | 上者的 `L = 1` 形式 |
| 3956 | `tildeD31PaperBound N d` | 六项分子各除 `d` 或 `d²` 的和 |
| 3964 / 3973 | `paper_term2` / `paper_term4` | 第 2、4 项（`s=2`、`s=1` 的二阶极点）的 `1/d²` 版本 |
| 3984 | `norm_tildeD31_le_paperBound` | **主定理**：只要 `d` 不超过到四族极点 `2, 1, ρ, 1+ρ` 的距离，`‖tildeD31 N s‖ ≤ tildeD31PaperBound N d` |
| 4014 | `norm_tildeD31_paperLine_le` | 纸面线特例：`d = perronEps N / 2`，需要临界带输入 `ρ.re ≤ 1` |

为什么这是**新增的复分析内容**而不是重写陈述：

* 仓库里原先唯一的 `tildeD31` 逐点上界是 §2gg21 的
  `‖tildeD31 N (x + T·I)‖ ≤ tildeD31BoxBound N / (|T| − 26)`，它靠
  `‖s − a‖ ≥ |Im s| − 26`（四族极点的虚部都 `≤ 26`）得到距离下界，因此**只在
  `|Im s| ≥ 27` 的水平段上有效**；纸面线 `re s = 2 + perronEps N / 2` 上的点
  `Im s` 可以任意小，那条引理完全给不出信息——这正是 §2zU/§2zX 的 ℓ¹ 型充分条件
  无法被验证的结构性原因。
* §2zY 把距离 `d` 提出来当作假设，并**修正二阶极点的代价**：原有的
  `norm_div_mul_sq_le` 用 `1 ≤ d` 把 `d²` 换成了 `d`（在 `d < 1` 时方向是错的），
  新的 `norm_div_mul_sq2_le` 保留 `1/d²`。四个距离下界在纸面线上由
  `‖z‖ ≥ |z.re|`（`Complex.abs_re_le_norm`）逐个算出：
  `|(s−2).re| = ε/2`，`|(s−1).re| = 1 + ε/2`，`|(s−ρ).re| = 2 + ε/2 − ρ.re`，
  `|(s−(1+ρ)).re| = 1 + ε/2 − ρ.re`。
* 前三族无条件（只需 `ρ.re ≤ 2`，仓库的 `zetaZeros_rect_mem` 给 `|Re| < 3`），
  第四族 `1 + ρ` 需要 `ρ.re ≤ 1`，即**临界带输入**；因此 §2zY(4) 把它写成显式假设
  （与 `Chapter18_PoleCancellation.lean` 里已有的 `hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ 1`
  用法一致）。这是假设、不是公理，也未新增任何 `axiom`。

诊断结论（本节真正的收获）：`perronEps N = log log N / (log N)^(3/4)`，所以纸面线上
`d = perronEps N / 2 → 0`，`tildeD31PaperBound N d` 至多以
`4·tildeD31BoxBound N · (log N)^{3/2} / (log log N)²` 的速度**增长**（多对数级）。
换言之 `‖tildeD31 N s‖` 在纸面线上不衰减；于是
`paperLineD31DiffPow A`（右端 `N^(-A)`）**不可能**由「`‖D31‖` 与 `‖tildeD31‖` 各自的
ℓ¹ 上界」拼出来（§2zU/§2x 那条充分条件路线注定走不通），必须直接估计
`D31 − tildeD31` 并用到两者的**相消**——即 Appendix B 的围道移动/留数计算
（候选入口：`Goldbach/PerronCenteredContour.lean:1798` 的
`centeredD31_sub_tildeD31_residue`）。

未做的事：没有证明 `paperLineD31DiffPow A`；`Vmin_31_perron_axiom` 原样保留。

**补记（同一次提交内）**：`tildeD31PaperBound N d ≤ tildeD31BoxBound N / d²`（`0 < d ≤ 1`）
已在 4060 行 `tildeD31PaperBound_le_box_div_sq` 证明，并由此得到 4096 行
`norm_tildeD31_paperLine_le_box`：

```
(hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ 1) ⟹
  ∀ᶠ N, ∀ t, ‖tildeD31 N ((2 + perronEps N/2) + t·I)‖
           ≤ tildeD31BoxBound N / (perronEps N / 2)²   ( = 4·box/(perronEps N)² )
```

即纸面线上的模型函数被仓库既有的 `tildeD31BoxBound`（`≤ 3·tildeD31BoxConst·paramP N`）
乘上多对数因子 `4/perronEps N ² = 4(log N)^{3/2}/(log log N)²` 控制；这条 `∀ᶠ` 陈述
除临界带输入 `hZ` 外不需要任何未证假设，也不含 `paperLineD31DiffPow`。
它的用途是把「需要相消」这件事变成可比较的量：任何后续对上界的改进都必须把
`D31 − tildeD31` 直接与 `N^(-A)` 比较，而不是与 `tildeD31` 本身比较。
`#print axioms`：`norm_tildeD31_le_paperBound`、`norm_tildeD31_paperLine_le`
= `[propext, choice, Quot.sound]`（无 `sorryAx`；`M1U, constC0, constC3, g0,
zetaZeroMult, zetaZeros` 都是仓库既有的 `opaque`/`noncomputable` 常量，不额外引入公理）。

阶段不变量：`by sorry` = 0；`^axiom ` = 15；`Vmin_31_perron_axiom` 仍在
`Goldbach/Chapter19_ZeroResidual.lean:644`；`lake build Goldbach.PerronTypeIHorizontal`
与全量 `lake build` 通过（8780 / 8803 jobs）；仅本地提交、未推送；四个非本次创建的未跟踪文件
（`Chapter12n_VminMajor.lean.bak`、`Check.lean`、`Goldbach/_frag2.lean`、
`Goldbach/_frag_remainder.lean`）未暂存、未改动。


## §2zZ：纸面线上 `D31 − tildeD31` 的全纯性（围道移动的适用前提）

`Goldbach/PerronTypeIHorizontal.lean`，命名空间 `Goldbach.TypeIReduction.T31h`，文件第 4108 行起。

| 声明 | 行 | 内容 |
|---|---|---|
| `differentiableAt_sum` | 4137 | 有限和的逐点全纯性（自建，因 `fun_prop` 在求和号内无法使用逐点假设） |
| `differentiableAt_D31` | 4126 | `D31 N`（有限 Perron 和）在每一点全纯 |
| `differentiableAt_tildeD31` | 4159 | `tildeD31 N` 在避开 `2,1,ρ,1+ρ` 四极点处全纯 |
| `paperLine_ne_poles` | 4201 | 纸面线 `Re s = 2 + ε/2` 与四极点不相交 |
| `differentiableAt_D31_sub_tildeD31_paperLine` | 4232 | 纸面线上 `D31 N − tildeD31 N` 全纯 |
| 文件总行数 | 4285 | |

**为什么需要。** §2zY 已给出极点距离参数化的 `‖tildeD31 N s‖ ≤ tildeD31PaperBound N d`，但它只是三角不等式：在纸面线上 `1/ε^2 = (√log N)^3/(2 (log log N)^2)` 发散，故 `‖tildeD31‖` 从不衰减，`paperLineD31DiffPow A` 只能靠 `D31 − tildeD31` 的抵消（围道移动 / 残差 / 最大模原理）来证。而这些工具的适用前提——差在整条纸面线上全纯——之前在仓库里从未被写下来：`Chapter18_PoleCancellation.lean:88` 只有 `tildeD31_meromorphic`（逐点子尔凡性，不排除极点）。

**构造。**
1. `differentiableAt_D31`：用 `D31_eq_perron_series` 把 `D31 N` 写成有限 Dirichlet 和，再 `simp only [perronNum]` 展开为 `Complex.exp (s * (Real.log … : ℂ))`，最后 `fun_prop`。注意这里对 `‖‖` 不作任何估计——只用定义。
2. `differentiableAt_tildeD31`：先把六项的分母非零写成显式事实（`h2, h1, h2sq, h1sq, h2L, hrho, hrho1`）。`N > 1 → logN N > 0 → (ℑ→ℂ) ≠ 0`（`logN_pos` + `Complex.ofReal_eq_zero`）是二阶极点项 `M1U/((logN N)·(s−2)²)` 的分母所需。每一项单独 `fun_prop`；两个含 `zetaZeros` 求和的项用自建的 `differentiableAt_sum`（对 `Finset` 做 `induction_on`，`Finset.sum_insert` 重写后 `DifferentiableAt.add`）——直接对整个和式 `fun_prop` 会失败，因为它无法用形如 `∀ ρ ∈ zetaZeros, s − ρ ≠ 0` 的假设去闭合求和号内的逐点边例。
3. `paperLine_ne_poles`：四条不相等全部由取实部得到。关键事实：纸面线的实部是 `2 + perronEps N / 2 > 2`（`paperLine_re` + `hε`），而 `2, 1` 的实部分别是 `2, 1`，`ρ, 1+ρ` 的实部在临界带输入 `ρ.re ≤ 1` 下分别 `≤ 1, ≤ 2`。前两家（`ρ, 1+ρ`）**需要** `ρ.re ≤ 1`；仓库目前只能证 `|zetaZeros` 成员的实部| < 3（`zetaZeros_rect_mem`），所以这一条件作为**显式假设**写入定理，而不是新公理——与 `Vmin_31_target` 已有的 `hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1` 一致（我们只用其右半部分，甚至只需 `≤ 1`）。
4. `differentiableAt_D31_sub_tildeD31_paperLine` = 1 + 2 + 3 的 `DifferentiableAt.sub`。

**`#print axioms`（全部为纯 Mathlib）**：四个定理都只苏 `[propext, Classical.choice, Quot.sound]`；未引入任何新公理、无 `sorryAx`。

**诚实声明（本节没做的事）**。全纯性是必要前提而不是估计本身：`paperLineD31DiffPow A`、`coeffRpowBoundPow A` 仍未证，`Vmin_31_perron_axiom`（`Chapter19_ZeroResidual.lean:644`）原样保留。也没有对整条带状区证明全纯（只有逐点的纸面线版本），未使用最大模原理或遗留函数定理。

**阶段不变量**：全量构建通过；`by sorry` = 0；`^axiom ` 声明数 = 15；`Vmin_31_perron_axiom` 未被削弱、未被删除。

### §2zZA：把全纯性从单点（纸面线）推广到整个半平面 `{Re s > 2}`

（位于 §2zZ 之后，文件第 4108 行起的同一区域内；文件现共 4324 行）

| 声明 | 行 | 内容 |
|---|---|---|
| `private lemma ne_of_re_lt` | 4246 | `w.re < z.re → z ≠ w`（取实部即得） |
| `theorem differentiableAt_tildeD31_of_re_gt_two` | 4255 | `ρ.re ≤ 1 →` 对所有 `Re s > 2` 的 `s`，`tildeD31 N` 在 `s` 处全纯 |
| `theorem differentiableAt_D31_sub_tildeD31_of_re_gt_two` | 4275 | 同样的结论对差 `D31 N − tildeD31 N` 成立 |

**意义**。§2zZ(4) 只说纸面线上逐点全纯；本节把它升级成区域声明：在半平面 `{Re > 2}` 内，`D31 − tildeD31` 没有任何奇异点，因此垂直积分线只要实部保持 > 2 就可以自由水平平移，也可在该区域内施用 Cauchy 定理 / 最大模原理把估计从一条线搬到另一条线。四极点层（`2, 1, ρ, 1+ρ`）全部落在 `{Re ≤ 2}` 一侧，这正是把它们的残差集中到 `−tildeD31` 中的理由。

**构造与陷阱**。`{s | (2:ℑ) < s.re}` 作为集合成员假设时，`intro s hs` 得到的 `hs : s ∈ {s | 2 < s.re}` 是可以直接 `exact` 但 `linarith` 看不见的，需先 `have hs2 : (2:ℑ) < s.re := hs` 展开；`(ρ : ℂ).re < s.re` 这类隐式参数需用 `show` 钉住才能让 `ne_of_re_lt` 的 `z, w` 顺利确定。另外 Mathlib 本版的 `DifferentiableOn` 展开后是 `DifferentiableWithinAt`（不是 `DifferentiableAt`），所以本节用逐点 ∀ 形式而非 `DifferentiableOn`，避免再引入 `UniqueDiffWithinAt` / 开集假设。

**不变量**：全量构建通过（8803 jobs，0 errors）；`by sorry` = 0；`sorryAx` 出现次数 = 0；`^axiom ` 声明 = 15；`Vmin_31_perron_axiom` 仍在 `Chapter19_ZeroResidual.lean:644`，未削弱。未证 `paperLineD31DiffPow A` 与 `coeffRpowBoundPow A`。

### §2zZB：把全纯性换成 Mathlib 围道引理真正消费的形状 + `eventually` 数据汇总

| 声明 | 行 | 内容 |
|---|---|---|
| `theorem differentiableOn_D31_sub_tildeD31_halfPlane` | 4285 | 差在 `{Re > 2}` 上 `DifferentiableOn` |
| `theorem continuousOn_D31_sub_tildeD31_halfPlane` | 4293 | 差在 `{Re > 2}` 上 `ContinuousOn` |
| `theorem contourMoveData_eventually` | 4305 | `ρ.re ≤ 1 → ∀ᵴ N`，(i) 纸面线逐点全纯 + (ii) `‖tildeD31‖` 单常数盒界 |

**为什么是这两个形状**。仓库自己已用的圆上 Cauchy 表示引理 `Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable`（见 `PerronContour.lean:54`）要求的正是 `ContinuousOn f (circle …)` 与 `∀ z ∈ circle … \ \ s, DifferentiableAt ℂ f z`；本节的两个声明与它直接对齐，可用 `ContinuousOn.mono` / `⊆` 限到任何落在 `{Re > 2}` 内的圆上。注意本版 Mathlib 的 `DifferentiableOn` 展开为 `DifferentiableWithinAt`（不是 `DifferentiableAt`），所以只能由逐点用 `.differentiableWithinAt` / `.continuousAt.continuousWithinAt` 推出，不能反向直接取用。

**已探明且未采用的路线**（诚实记录）：本仓 Mathlib 中没有 `ciSup`、`norm_le_ciSup_of_analyticOn`、`norm_le_ciSup_of_differentiableOn`、`Complex.analyticOn_iff`、`differentiable_finset_sum`、`differentiableAt_finset_sum`（均用 `#check` 验证为 unknown），因此最大模原理的「圆上上界 → 圆内上界」封装引理无法直接写出；同时有限和的逐点全纯（求和号内含逐点非零假设时）`fun_prop` 会失败，所以自建了 `differentiableAt_sum`。下一步若要真正做围道移动，应从 `circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable` 出发（仓库已验证可用）。

**不变量**：全量构建通过，0 errors；`by sorry` = 0；日志中 `sorryAx` = 0；`^axiom ` 声明 = 15；`Vmin_31_perron_axiom` 仍在 `Chapter19_ZeroResidual.lean:644` 且未被削弱；新增定理的 `#print axioms` 均为 `[propext, Classical.choice, Quot.sound]`。`paperLineD31DiffPow A` 仍未证。

### §2zZC：说明未引入公理之外的新假设

| 声明 | 行 | 内容 |
|---|---|---|
| `theorem rhoRe_le_one_of_strip` | 4322 | `(∀ ρ, 0 < ρ.re ∧ ρ.re < 1) → ∀ ρ, ρ.re ≤ 1` |
| `theorem differentiableOn_D31_sub_tildeD31_halfPlane_of_strip` | 4325 | §2zZB(1) 的临界带形式 |
| `theorem contourMoveData_eventually_of_strip` | 4330 | §2zZB(3) 的临界带形式 |

`Vmin_31_target`（`Chapter19_ZeroResidual.lean:655`）与公理本身已经携带
`hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1`。§2zZ/§2zZA/§2zZB 只需其右半部分且放宽为 `≤ 1`，
故围道移动的适用性数据不比公理的假设更强：未引入任何新公理、也未把待证陈述当做假设。

**不变量**：全量构建通过（8803 jobs，0 errors）；`by sorry` = 0；日志 `sorryAx` = 0；
`^axiom ` 声明 = 15；`Vmin_31_perron_axiom` 仍在 `Chapter19_ZeroResidual.lean:644`；
新声明的 `#print axioms` 均为 `[propext, Classical.choice, Quot.sound]`。

### §2zZD：极点外的 Cauchy 圆周表示（围道移动的核心工具，正式入场）

| 声明 | 行 | 内容 |
|---|---|---|
| `theorem circleIntegral_D31_sub_tildeD31` | 4344 | 若 `2 < c.re − R`（闭圆盘 `Metric.closedBall c R` 整体位于 `{Re > 2}` 内），则 `∮ z in C(c,R), (z − c)⁻¹ • (D31 N z − tildeD31 N z) = (2πi) • (D31 N c − tildeD31 N c)` |

**这是 Appendix B 路线上第一个真正的围道表示定理**：差 `D31 N − tildeD31 N` 在极点之外的圆盘上满足 Cauchy 积分公式，右端**不含任何极点残差**。与 `PerronCenteredContour.lean:1798` 的 `centeredD31_sub_tildeD31_residue`（跨越极点时必须补残差）互为镜像：两者合起来给出「在 `{Re > 2}` 内平移积分线 ⟹ 不产生残差；跨过 `2, 1, ρ, 1+ρ` ⟹ 残差恰好是 `tildeD31` 的六项」。

**构造**：用仓库自己在 `PerronContour.lean:54` 已验证可用的 Mathlib 引理 `Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable`（签名：`0 < R → s.Countable → ContinuousOn f (Metric.closedBall c R) → (∀ z ∈ Metric.ball c R \ s, DifferentiableAt ℂ f z) → ∮ z in C(c,R), (z − c)⁻¹ • f z = (2πi) • f c`）。两个前提由 §2zZB 的 `ContinuousOn` / §2zZA 的逐点全纯经 `ContinuousOn.mono` 得到；关键几何引理是 `‖w − c‖ ≤ R → 2 < w.re`，由 `Complex.abs_re_le_norm` + `abs_le.mp`（linarith 无法自行拆开 `∣⋅∣`，必须先 `abs_le.mp` 再 `rw [(w − c).re = w.re − c.re]`）与 `dist_eq_norm` 得到；`Metric.closedBall` 那一侧的 `w ∈ {s | 2 < s.re}` 集合成员目标必须先 `have hk : (2 : ℝ) < w.re` 钉成不等式，否则 linarith 看不见。
注意本文件的 `π` 未被 `open Real` 绑定（会触发 autoImplicit 得到 `π : ℂ`），故右端写作 `(2 * (Real.pi : ℂ) * I : ℂ)`。

**不变量**：全量构建通过（8803 jobs，0 errors）；`by sorry` = 0；日志 `sorryAx` = 0；`^axiom ` 声明 = 15；`Vmin_31_perron_axiom` 仍在 `Chapter19_ZeroResidual.lean:644` 未削弱；新定理 `#print axioms` 为 `[propext, Classical.choice, Quot.sound]`。仍未证 `paperLineD31DiffPow A`：Cauchy 表示给出的是「点上取值 = 圆周积分」，把它的模控制住仍需竖线上的盒界（§2zY）与差本身的衰减，这是下一步的硬分析。文件现共 4424 行。

### §2zZE-roadmap：本阶段收尾（自动暂停前）与恢复入口

**当前仓库状态（已提交、已验证）**：`PerronTypeIHorizontal.lean` 共 4424 行；`lake build` =
Build completed successfully (8803 jobs)，`^error` = 0，日志内 `sorryAx` = 0，`by sorry` = 0，
`^axiom` 声明 = 15；`axiom Vmin_31_perron_axiom :` 仍在 `Chapter19_ZeroResidual.lean:644` 原样保留
（未削弱、未删除、未绕过）。本节之后的 9 个提交构成本条线：§2zX → §2zY → §2zY(5-6) → §2zZ →
§2zZA → §2zZB → §2zZC → §2zZD（+ 一次审计文字修复）。

**已建成的围道移动适用性链条（均为 `[propext, Classical.choice, Quot.sound]`）**：
`differentiableAt_D31`（有限 Perron 和整函数）→ `differentiableAt_tildeD31`（避开 `2, 1, ρ, 1+ρ`
四族极点）→ `paperLine_ne_poles` / `differentiableAt_*_paperLine`（纸面竖线避开极点）→
`*_of_re_gt_two`（整个半平面 `{Re s > 2}` 避开极点）→ `differentiableOn_/continuousOn_*_halfPlane`
→ `contourMoveData_eventually` → §2zZC 两个 `_of_strip` 包装（输入 `ρ.re ≤ 1` 严格弱于公理自带的
临界带假设）→ §2zZD `circleIntegral_D31_sub_tildeD31`（ disks 落在 `{Re > 2}` 内时，差的 Cauchy
表示**无极点留数项**，与 `PerronCenteredContour.lean:1798` 的「跨极点 ⇒ 六个留数」互补）。

**唯一真正未证的解析估计（下一阶段目标）**：`paperLineD31DiffPow A`（等价地 `coeffRpowBoundPow A`），
即 `D31 N − tildeD31 N` 沿纸面竖线的衰减；它给出 `o(N / logN N)`，从而可消掉
`Vmin_31_perron_axiom`。三角不等式路线已由 §2zY 证明不够用（`1 / perronEps N ^ 2` 发散），必须用
Cauchy/留数结构。

**下一步的具体入口（按顺序）**：
1. 把 §2zZD 的 `∮ z in C(c, R), (z − c)⁻¹ • (D31 N z − tildeD31 N z)` 取范数做 ML 估计：
   `circleIntegral` 展开成区间 Bochner 积分，用 `MeasureTheory` 的积分范数不等式 +
   `Complex.norm_circle_sub_center_eq`（圆周上 `‖z − c‖ = R`）与 `deriv (fun t => c + R * exp (2πI t))`
   的模 `= 2πR`，得到 `R` 相消后的 `2π · sup` 型界。
2. 圆周上的 `sup`：`tildeD31` 侧用 §2zY 的 `tildeD31PaperBound` / `norm_tildeD31_paperLine_le_box`；
   `D31` 侧用 §2zX 的 `coeffRpowBoundPow` 假设族（这正是需要硬分析的地方，不是形式工作）。
3. 注意本工具链**没有** `ciSup`、`norm_le_ciSup_of_analyticOn`、`norm_le_ciSup_of_differentiableOn`，
   因此「最大模原理 ⇒ sup 界」的标准打包不可用；须自建有限覆盖或直接在积分上估计。

**操作注意事项（本条线踩过的坑，恢复时照此执行）**：事实探测（`#check @Name`）必须在项目根目录内运行
—— 在 `goldbach-ch122` 里跑 `lake env lean /tmp/probe*.lean` 会把所有名字都报成 unknown；
`open scoped CircleIntegral` 在本文件是错的（unknown namespace，记号已在作用域内）；本文件未 `open Real`，
`π` 会被 autoImplicit 变成新常量，须写 `(2 * (Real.pi : ℂ) * I : ℂ)`；`differentiableAt_const` 需要显式
常量参数；`fun_prop` 在求和号下用不了逐点非零假设（用私有 `differentiableAt_sum`）；
本 Mathlib 的 `DifferentiableOn` 展开为 `DifferentiableWithinAt`。

**收尾约束**：所有提交仅本地，不 push；暂存区只放 `Goldbach/PerronTypeIHorizontal.lean` 与
`AUDIT_ASSUMPTIONS.md`；四个并非本会话创建的未跟踪文件
（`Chapter12n_VminMajor.lean.bak`、`Check.lean`、`Goldbach/_frag2.lean`、`Goldbach/_frag_remainder.lean`）
保持未跟踪、不动；不削弱/删除 `Vmin_31_perron_axiom`。

#### §2zZE-roadmap 附录：暂停时用 `#check`（在项目根目录内）实测的 API 事实

实测方式：在 `QINZT-mathematica-OPEN-source-` 目录内运行
`HOME=/home/zhoujifeng $HOME/.elan/bin/lake env lean /tmp/probeML2.lean`。

- **可用（签名完整打印成功，根命名空间）**：
  `circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable`
  （§2zZD 用的就是它；在本文件里加 `Complex.` 前缀也能解析）。
- **在本 Mathlib 中不存在（报 Unknown constant / Unknown identifier）**：
  `Complex.circleIntegral`、`Complex.norm_circleIntegral_le`、`Complex.circleIntegral_norm_le`、
  `Complex.norm_sub_circle`、`Complex.norm_circle_sub_center`、`Complex.norm_circle_eq`、
  `Complex.norm_deriv_circle`、`Complex.contourIntegral_circle`、
  `MeasureTheory.lintegral_norm`（以及根命名空间 `lintegral_norm`、`norm_lintegral`）。
  也就是说：ML 估计所需的「积分取范数 ≤ 范数的积分」这类名字需要重新逐个试探，
  圆周几何（`‖z − c‖ = R`、`deriv` 的模）也很可能要自建引理而不是引用现成的。
- **另一个实操结论**：本 checkout 的 `.lake/packages/mathlib` 下**没有 `src` 目录**，
  所以无法用 grep Mathlib 源码来找引理名；找名字只能靠项目根目录内的 `#check` 试探
  （在 `goldbach-ch122` 目录里试探会把所有名字都误报成 unknown，包括肯定存在的名字）。

### §2zZE：ML 估计 + 「圆周界 ⇒ 圆心界」转移（围道移动后的模控制机制）

| 声明 | 行 | 作用 |
| --- | --- | --- |
| `norm_deriv_circleMap` (private) | 4400 | `‖deriv (circleMap c R) θ‖ = ‖(R : ℂ)‖`（因 `‖exp (θ·I)‖ = exp 0 = 1`、`‖I‖ = 1`） |
| `norm_circleMap_sub_center` (private) | 4408 | 圆周点到圆心距离 `‖circleMap c R θ − c‖ = ‖(R : ℂ)‖` |
| `norm_coe_real_nonneg` (private) | 4416 | `0 ≤ R → ‖(R : ℂ)‖ = R` |
| `norm_two_pi_I` (private) | 4425 | `‖(2·(π : ℂ)·I : ℂ)‖ = 2π` |
| `norm_circleIntegral_le` | 4436 | **ML 估计**：圆周参数化上 `‖f‖ ≤ B` ⇒ `‖∮ z in C(c,R), f z‖ ≤ B·‖(R:ℂ)‖·2π` |
| `norm_le_of_bound_circle` | 4458 | **转移原理**：Cauchy 表示 + 圆周界 `B` ⇒ 圆心处 `‖f c‖ ≤ B`（`R` 与 `R⁻¹` 精确相消，界与 `R` 无关） |
| `norm_D31_sub_tildeD31_le_of_bound_circle` | 4501 | 把上两条接到 §2zZD 的 Cauchy 表示上，得到 `D31 N − tildeD31 N` 的区域内部界 |

**为什么这一步是必需的**：§2zZD 只说明「点上取值 = 圆周积分」，要真正传递估计必须把积分的模
控制住。本节的贡献是：ML 估计里 `‖deriv (circleMap c R) θ‖ = R` 与 Cauchy 核
`‖(z − c)⁻¹‖ = R⁻¹` **相消**，于是转移后的界不含 `R`，不会像 §2zY 的三角不等式路线那样
因 `1 / perronEps N ^ 2` 而发散。这正是 Appendix B 里「把边界估计搬进区域内部」的机制。

**实现细节与本 Mathlib 的坑（已实测）**：
- `∮ (z : ℂ) in C(c, R), f z` 与 `∫ θ in (0)..(2·Real.pi), deriv (circleMap c R) θ • f (circleMap c R θ)`
  是**定义相等**（`circleIntegral` 的定义体），故用 `rfl` + `show` 即可展开，无需任何 `circleIntegral_eq`
  引理（此类引理名在本版本中不存在）。
- 圆周几何靠 `circleMap` 定义 `c + (R : ℂ) * cexp (θ * I)` 与 `deriv_circleMap`（已存在，无需手算导数）。
- 本 Mathlib **没有** `Complex.norm_ofReal` / `norm_eq_abs` / `Complex.abs_ofReal`，
  所以 `‖(R : ℂ)‖ = R` 与 `‖(2·(π : ℂ)·I)‖ = 2π` 是通过定义 `‖z‖ = (normSq z).sqrt` +
  `Complex.normSq_apply` + `Real.sqrt_sq` 直接算出来的（`norm_coe_real_nonneg`、`norm_two_pi_I`）。
- `inv_mul_cancel` / `mul_inv_cancel` 在这几处的 `rw` 都失败（后者对 `?a⁻¹ * ?a` 方向相反、
  且假设形式不合），改用 `field_simp [ne_of_gt hR]` 一步搞定。
- `norm_smul_le` 给的是 `‖a⁻¹ • v‖ ≤ ‖a⁻¹‖ * ‖v‖`（范数里有求逆），而目标是 `‖a‖⁻¹ * ‖v‖`，
  两者不 syntactic 相同，必须补一步 `norm_inv`。

**仍未证**：`paperLineD31DiffPow A` / `coeffRpowBoundPow A` —— 即差在纸面竖线上的**衰减**。
本节提供的是「一旦有了圆周界就能搬进内部」的机制，但圆周界本身（`‖D31 N − tildeD31 N‖` 在
`C(c,R)` 上的上界）仍是要害，属于论文的硬分析内容，`Vmin_31_perron_axiom` 因此保留。
下一节 §2zZF 先把 `D31 N` 本身在半平面 `{Re s ≥ 2 + δ}` 内的指数衰减做出来（这是围道右移时
必须用到、且可以严格证明的一块）。

**本阶段不变量**：`lake build` = Build completed successfully (8803 jobs)；日志 `^error` = 0、
`sorryAx` = 0；`by sorry` 声明 = 0；`^axiom` 声明 = 15；`Vmin_31_perron_axiom` 仍在
`Chapter19_ZeroResidual.lean:644`；新声明 `#print axioms` = `[propext, Classical.choice, Quot.sound]`；
文件现共 4553 行。

### §2zZF：`D31 N` 在半平面 `{Re s ≥ 2}` 内的指数衰减

| 声明 | 行 | 作用 |
| --- | --- | --- |
| `perronNum_norm_eq` | 4528 | 无条件等式 `‖perronNum y s‖ = exp (s.re · log y)` |
| `D31Idx_add_ge_two` (private) | 4534 | 下标性质 `2 ≤ p.1 + p.2`（两坐标各自 ≥ 1） |
| `norm_perronNum_halfPlane` (private) | 4542 | 单项界 `‖perronNum (1/(p.1+p.2)) s‖ ≤ exp (s.re · log (1/2))` |
| `norm_D31_le_exp_decay_mul_sum_coeff` | 4559 | `‖D31 N s‖ ≤ exp (s.re · log (1/2)) · ∑ p, ‖D31Coeff N p‖` |
| `norm_D31_le_quarter_mul_sum_coeff` | 4586 | 具体化：`{Re s ≥ 2}` 内 `‖D31 N s‖ ≤ (1/4) · ∑ p, ‖D31Coeff N p‖` |

**为什么需要**：Appendix B 的围道右移要说明「右边界」上的贡献可控。`D31 N` 是有限 Perron 和，
每个底数 `1/(p.1+p.2) ≤ 1/2 < 1`，所以其模关于 `s.re` 指数衰减；这条界把 `N` 的依赖
完全隔离到系数 ℓ¹ 范数里，与 §2zZE 的转移原理合起来即「一旦给定圆周界，就能搬进区域内部，
且不被 `R` 放大」。

**实现要点（本 Mathlib 实测）**：
- `∮ (z : ℂ) in C(c, R), f z` 与 `∫ θ in (0)..(2·Real.pi), deriv (circleMap c R) θ • f (circleMap c R θ)`
  定义相等（`circleIntegral` 的定义体），`rfl` + `show` 即可展开；不存在 `circleIntegral_eq` 之类引理。
- 本 Mathlib 没有 `Complex.norm_ofReal` / `norm_eq_abs` / `Complex.abs_ofReal`，故
  `‖(R : ℂ)‖ = R`、`‖(2·(π:ℂ)·I)‖ = 2π` 由定义 `‖z‖ = (normSq z).sqrt` + `Complex.normSq_apply`
  + `Real.sqrt_sq` 直接算出。
- `Finset.norm_sum_le` 不存在，正确名是根命名空间 `norm_sum_le _ _`；它只给 `∑ ‖a * b‖`，
  拆成 `∑ ‖a‖ * ‖b‖` 要逐点补 `norm_mul_le`。
- 逆元相消 `R⁻¹ * R = 1` 用 `rw [inv_mul_cancel]` / `mul_inv_cancel` 都失败（方向与假设形式不合），
  `field_simp [ne_of_gt hR]` 一步即可（且其后再 `ring` 会报 No goals）。
- `norm_smul_le` 的右边是 `‖a⁻¹‖ * ‖v‖`，不是 `‖a‖⁻¹ * ‖v‖`，需补 `norm_inv`。

**仍未证（要害不变）**：`paperLineD31DiffPow A` / `coeffRpowBoundPow A` —— 差 `D31 N − tildeD31 N`
沿纸面竖线的**衰减**。§2zZF 只给 `D31 N` 自身的界，`tildeD31 N` 的界在 §2zY，
但两者相减的**抵消**（这是论文的实质内容）没有证，`Vmin_31_perron_axiom` 因此继续保留。

**本阶段不变量**：`lake build` = Build completed successfully (8803 jobs)；日志 `^error` = 0、
`sorryAx` = 0；`by sorry` 声明 = 0；`^axiom` 声明 = 15；`Vmin_31_perron_axiom` 仍在
`Chapter19_ZeroResidual.lean:644`；§2zZF 新声明 `#print axioms` = `[propext, Classical.choice, Quot.sound]`；
文件现共 4647 行。

### §2zZG：围道半径无关性与「圆周界 ⇒ 内部界」的传播

| 声明 | 行 | 作用 |
| --- | --- | --- |
| `circleIntegral_D31_sub_tildeD31_independent_of_radius` | 4620 | 两个半径都落在 `{Re > 2}` 内时，差的 Cauchy 围道积分与半径无关（真正的「围道移动不产生留数」） |
| `norm_D31_sub_tildeD31_le_of_bound_circles_of_re_gt_two` | 4631 | 若差在每个与 `{Re = 2}` 相切（半径 `(c.re − 2)/2`）的圆周上 ≤ B，则在整个半平面 `{Re > 2}` 内 ≤ B |
| `norm_D31_sub_tildeD31_paperLine_le_of_circle_bound` | 4648 | 纸面线版本：中心 `2 + perronEps N / 2 + t·I`、半径 `perronEps N / 4` 的圆周界 ⟹ 纸面线点上的界 |

**意义**：§2zZD 是「点上取值 = 圆周积分」，§2zZE 是「圆周界 ⟹ 圆心界」，本节把两者合成
可使用的形式：**围道可以在极点自由半平面内随意搬动，既不产生留数项，也不放大界**（`R` 与
`R⁻¹` 相消）。这就是 Appendix B 里「移动围道后旧界仍成立」那句话的形式化对应物。

**下一步接口（§2zZH）**：把 §2zZG(3) 与 §2zW(3) 的 `Vmin_31_perron_of_pow_rate` 串起来，
得到「**圆周形式的幂次估计** + 公理自带的临界带假设 ⟹ 公理的结论」——即一旦围道移动论证
给出圆周上的 `N^(-A)` 界（`A > 11/2`），`Vmin_31_perron_axiom` 就被消掉。

**本阶段不变量**：`lake build` = Build completed successfully (8803 jobs)；`^error` = 0、
`sorryAx` = 0；`by sorry` = 0；`^axiom` = 15；`Vmin_31_perron_axiom` 仍在
`Chapter19_ZeroResidual.lean:644`；三个新声明 `#print axioms` = `[propext, Classical.choice, Quot.sound]`；
文件现共 4703 行。

### §2zZH：公理的替换形式——圆周幂次估计 ⟹ 公理结论（不引用公理）

| 声明 | 行 | 作用 |
| --- | --- | --- |
| `circleD31DiffPow` | 4678 | 圆周形式幂次假设：以纸面线点 `2 + perronEps N/2 + t·I` 为心、半径 `perronEps N/4` 的**整个圆周**上 `‖D31 N − tildeD31 N‖ ≤ N^(-A)` |
| `Vmin_31_perron_of_circleD31DiffPow` | 4687 | 临界带假设 `hZ` + `circleD31DiffPow A`（`A > 11/2`）⟹ `Tendsto (fun N => ‖VminComp (majorArcs N) N 3 1 − R1 N‖ / (N/logN N)) atTop (nhds 0)` |

**这是「逐步消除」的实际进展**：`#print axioms Vmin_31_perron_of_circleD31DiffPow` =
`[pnt_effective, propext, Classical.choice, Quot.sound]` —— **不含 `Vmin_31_perron_axiom`**。
也就是说，只要围道移动论证能给出圆周上的 `N^(-A)` 界（正是移动后围道上自然出现的量），
公理的结论就是一个定理，公理本身即可删除。归约链：
`circleD31DiffPow` --§2zZG(3)--> `paperLineD31DiffPow` --§2zW(3)--> 公理结论。
这里 §2zZG(3) 用到了 §2zZD 的 Cauchy 表示与 §2zZE 的 ML 估计（`R` 与 `R⁻¹` 相消），
所以「围道移动不放大界」是本节能去掉公理引用的实质原因。

**仍然没有证的东西**：`circleD31DiffPow A` 本身（等价强度的 `paperLineD31DiffPow A` /
`coeffRpowBoundPow A` 也在等价位）。差 `D31 N − tildeD31 N` 的衰减来自 `tildeD31` 的构造
（`constC0, constC3, g0, M1U, zetaZeroMult` 这些仓库里仍是 opaque/axiom 的量）与 Perron 和的
抵消，属于论文的硬分析内容，无法用形式化工作替代；因此 `Vmin_31_perron_axiom` 继续原样保留
（未削弱、未删除、未绕过）。

**本阶段不变量**：`lake build` = Build completed successfully (8803 jobs)；`^error` = 0、
`sorryAx` = 0；`by sorry` = 0；`^axiom` = 15；`Vmin_31_perron_axiom` 仍在
`Chapter19_ZeroResidual.lean:644`；文件现共 4735 行。（本阶段曾写出一条同义反复的
`circleD31DiffPow.le_paperLine`，因其无任何内容且注释误导，已在提交前删除。）

### §2zZI（Cauchy 定理圆盘版 + 真正的围道移动不变性）

上一节 §2zZG(1) 只做到「同圆心改半径」。本节补上 Appendix B 里真正需要的那一步：
差 `D31 N − tildeD31 N` 在极点自由半平面 `{Re > 2}` 内全纯，所以它沿**任意**落在半平面里的
圆盘的边界积分恒为 0； Consequently 两条不同圆心、不同半径的围道积分相等（都等于 0）。
换句话说，在这个区域里挪围道**不会产生任何新的留数项**——这正是论文里「竖线推到竖线，
途中只有已经算过的极点贡献」的形式化对应物（这里连极点都没有）。

新增声明（`Goldbach/PerronTypeIHorizontal.lean`，namespace `Goldbach.TypeIReduction.T31h`）：

| 行号 | 声明 | 内容 |
|---|---|---|
| 4712 | `circleIntegral_sub_center_inv_smul_eq` | 通用 Cauchy 表示：`f` 在 `ball c R` 内全纯、闭球上连续 ⟹ `∮ (z−c)⁻¹ • f z = (2πi) • f c`（直接转发 Mathlib 的 `circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable`，`s := ∅`） |
| 4722 | `re_gt_two_of_closedBall`（private） | 几何：`0 ≤ R`、`2 < c.re − R`、`w ∈ closedBall c R` ⟹ `2 < w.re` |
| 4735 | `circleIntegral_eq_zero_of_holomorphic_on_ball` | **Cauchy 定理（圆盘版）**：同样假设 ⟹ `∮ z in C(c,R), f z = 0` |
| 4781 | `circleIntegral_D31_sub_tildeD31_eq_zero` | 应用到差：`hN`、`hZ`、`0 < R`、`2 < c.re − R` ⟹ `∮ (D31 N z − tildeD31 N z) = 0` |
| 4796 | `circleIntegral_D31_sub_tildeD31_congr` | 围道移动不变性：两个圆盘（圆心、半径都可不同）都在半平面内 ⟹ 两个围道积分相等 |

证明要点（`circleIntegral_eq_zero_of_holomorphic_on_ball`）：不用任何新的分析定理，
只用 §2zZD 已经用的那条 Cauchy 表示。把 `f` 改写成

```
f z = (z − c)⁻¹ • ((z − c) • f z)      （只在圆周上成立）
```

对 `g := (z − c) • f z` 用 Cauchy 表示得到 `∮ (z−c)⁻¹ • g = (2πi) • g c`，而
`g c = (c − c) • f c = 0` ⟹ 右边为 0。关键合法性检查：

* 圆周上 `z ≠ c`：由 §2zZE 的 `norm_circleMap_sub_center` + `norm_coe_real_nonneg`
  得 `‖circleMap c R θ − c‖ = R > 0`，再用 `norm_eq_zero` 取逆否；因此
  `inv_smul_smul₀`（`a ≠ 0 → a⁻¹ • (a • b) = b`）逐点成立。
* 圆心 `c` 本身**不在**圆周上，所以「逐点相等」只需要在圆周上成立——因此不能用
  函数外延式的整体改写（在 `z = c` 处两边不等），而是把 `∮` 用 `show` 展开成
  `∫ θ in (0)..(2π), deriv (circleMap c R) θ • · (circleMap c R θ)` 后用
  `intervalIntegral.integral_congr`（要求 `Set.EqOn … (Set.uIcc 0 (2π))`，
  用 `fun θ _ => hpt θ` 提供）。

踩到的坑（记下来省事）：

* Mathlib 该 Cauchy 表示引理的假设是 `∀ z ∈ ball \ s, DifferentiableAt ℂ f z`，
  传 `Set.countable_empty` 时需要 `(fun z hz => hf z hz.1)` 做 `diff ∅` 的投影，
  直接传 `hf` 会类型不匹配。
* 本 checkout 里没有 `ContinuousOn.mul` 需要的 `ContinuousOn (fun z => z − c)` 自动匹配：
  `continuousOn_id` 是 `ContinuousOn id ?m`，要写成 `(continuousOn_id.sub continuousOn_const).mul hfc`。
* `r • x` 与 `r * x`（`SMul ℂ ℂ` 来自 `Algebra.id`）不是语法相等，先用
  `funext` + `smul_eq_mul` 把函数体改成 `*` 形式，再套 `DifferentiableAt.mul` /
  `ContinuousOn.mul`，比硬凑 `DifferentiableAt.smul` 稳。

`#print axioms`（全部只有 `propext, choice, Quot.sound`，**没有** `pnt_effective`、
**没有** `sorryAx`、**没有** `Vmin_31_perron_axiom`）：
`circleIntegral_sub_center_inv_smul_eq`、`re_gt_two_of_closedBall`、
`circleIntegral_eq_zero_of_holomorphic_on_ball`、`circleIntegral_D31_sub_tildeD31_eq_zero`、
`circleIntegral_D31_sub_tildeD31_congr`。

仍未证的东西（不变）：本节的 0 是「差在全平面无极点 ⟹ 围道积分为 0」，它**不能**给出
`D31 N − tildeD31 N` 的点态上界；缺口仍然是 `circleD31DiffPow A`
（等价于 `paperLineD31DiffPow A`，充分条件是 `coeffRpowBoundPow A`），即论文里
`D31 N` 与由 `constC0/constC3/g0/zetaZeroMult/M1U` 构成的 `tildeD31 N` 之间的
硬解析抵消。`Vmin_31_perron_axiom` 原样保留在 `Goldbach/Chapter19_ZeroResidual.lean:644`。

本阶段不变量：模块 build exit=0、全量 `lake build` = "Build completed successfully (8803 jobs)"、
`^error` = 0、日志内 `sorryAx` = 0、`Goldbach/*.lean` 内 `by sorry` = 0、
`^axiom ` 行数 = 15、文件 4846 行。

### §2zZJ（速率记账 + 把缺口拆成两条可分别陈述的估计）

§2zZH 把「不用公理」的入口收缩到唯一一条假设 `circleD31DiffPow A`。本节把这条假设做成
可用接口，并把它**拆成两条互相独立的估计**，从而把「形式化能做的事」与「论文硬分析」
的边界钉死：

| 行号 | 声明 | 内容 |
|---|---|---|
| 4829 | `re_circleMap_ge_sub`（private） | `0 ≤ R` ⟹ `c.re − R ≤ (circleMap c R θ).re` |
| 4844 | `norm_D31_circle_le_quarter_mul_sum_coeff` | §2zZF 的圆周版本：闭球落在 `{Re ≥ 2}` 内 ⟹ 圆周上每点 `‖D31 N‖ ≤ (1/4)·‖D31Coeff N‖₁` |
| 4851 | `circleD31DiffPow.mono` | `A ≤ A'` ⟹ `circleD31DiffPow A' → circleD31DiffPow A`（用 `Real.rpow_le_rpow_of_exponent_le`） |
| 4860 | `circleD31DiffPow_of_bound` | 抽象误差函数接口：`‖差‖ ≤ E N` 且 `E N ≤ N^{-A}` ⟹ `circleD31DiffPow A` |
| 4872 | `circleD31DiffPow_of_coeff_sum_and_tilde_le` | **拆分**：`(1/4)·‖D31Coeff N‖₁ ≤ F N`、`‖tildeD31 N（圆周）‖ ≤ F N`、`2·F N ≤ N^{-A}` ⟹ `circleD31DiffPow A` |
| 4892 | `Vmin_31_perron_of_circle_bound` | 主接口：上面三条 + §2zZH ⟹ 公理的**陈述**被证明，`#print axioms` 不含 `Vmin_31_perron_axiom` |

这样缺口变成两个可分别攻击的目标：

1. **系数侧** `((1 : ℝ)/4) * ∑ p ∈ D31Idx N, ‖D31Coeff N p‖ ≤ F N`：纯 ℓ¹ 记账，
   `D31` 的解析衰减（`(1/(m+n))^{2+ε}`，§2zZF/§2zX(1)）已经吃掉，剩下的只是
   `D31Coeff` 随 `N` 的增长；
2. **留数侧** `‖tildeD31 N（纸面线圆周）‖ ≤ F N`：`tildeD31` 由
   `Chapter18_PoleCancellation.lean:68` 的不动点 `constC0, constC3, g0, g0_33,
   zetaZeroMult, M1U` 定义，它**不含任何相消**，所以要求它以 `N^{-A}`（`A > 11/2`）衰减
   本质上就是要求 `D31 N` 与留数主项同号抵消——这正是论文的定理内容，形式化无法替代。
   （注意 §2zX 的 `coeffRpowBoundPow A` 是同一条要求的另一种写法，两者都不是已证事实。）

踩到的坑：本 checkout 没有 `Complex.neg_norm_le_re`；从 `‖circleMap 0 R θ‖ = R` 得到实部下界要走
`abs_le.mp ((Complex.abs_re_le_norm _).trans (le_of_eq h1))`。另外 `simp` 会把
`(circleMap c R θ - c).re` 化简成 `(circleMap 0 R θ).re`，所以实部恒等式不要靠 `by simp`，
直接用 `circleMap c R θ = c + circleMap 0 R θ`（`show` 展开 + `zero_add`）配 `Complex.add_re`。

`#print axioms`：`re_circleMap_ge_sub`、`norm_D31_circle_le_quarter_mul_sum_coeff`、
`circleD31DiffPow.mono`、`circleD31DiffPow_of_bound`、
`circleD31DiffPow_of_coeff_sum_and_tilde_le` 只有 `propext, choice, Quot.sound`；
`Vmin_31_perron_of_circle_bound` 只有 `pnt_effective, propext, choice, Quot.sound`
（`pnt_effective` 来自 §2zW/§2zR 既有链条，与本节无关）。

仍未证：上面两条估计本身。`Vmin_31_perron_axiom` 原样保留在
`Goldbach/Chapter19_ZeroResidual.lean:644`。

本阶段不变量：模块 build exit=0、全量 `lake build` = "Build completed successfully (8803 jobs)"、
`^error` = 0、日志 `sorryAx` = 0、`by sorry` = 0、`^axiom ` = 15、文件 4946 行。

### §2zZK（目标放宽到竖带 + 消除靶心的单一存在性命题）

| 行号 | 声明 | 内容 |
|---|---|---|
| 4923 | `abs_re_circleMap_sub_le`（private） | `0 ≤ R` ⟹ `|(circleMap c R θ).re − c.re| ≤ R` |
| 4935 | `re_circleMap_mem_Icc`（private） | 同上的 `Set.Icc` 形式 |
| 4941 | `circleD31DiffPow_of_strip_le` | 竖带 `{2 ≤ Re ≤ 2 + perronEps N}` 上的逐点 `N^{-A}` 估计 ⟹ `circleD31DiffPow A` |
| 4958 | `Vmin_31_perron_of_strip_le` | 竖带估计 + `A > 11/2` ⟹ 公理的陈述（不用公理） |
| 4969 | `Vmin_31_perron_of_exists_circleD31DiffPow` | **靶心**：`∃ A > 11/2, circleD31DiffPow A` ⟹ 公理的陈述（不用公理） |

也就是说，§2zZE–§2zZK 的全部构造把「消除 `Vmin_31_perron_axiom`」归结为一个命题：

```
∃ A : ℝ, (11/2 : ℝ) < A ∧ ∀ᶠ N in atTop, ∀ t θ,
    θ ∈ Set.uIoc 0 (2π) →
    ‖D31 N (circleMap ((2 + perronEps N/2 : ℝ) + t*I) (perronEps N/4) θ)
      − tildeD31 N (circleMap ((2 + perronEps N/2 : ℝ) + t*I) (perronEps N/4) θ)‖
    ≤ (N : ℝ) ^ (-A)
```

而 §2zZK(1) 说明可以放宽到「整条竖带逐点」，§2zZJ(5) 说明可以拆成
「系数 ℓ¹ 侧 ≤ F N」+「留数 `tildeD31` 侧 ≤ F N」+「`2·F N ≤ N^{-A}`」三条。
三条路径都通向同一个未证事实：`D31 N` 与留数侧 `tildeD31 N` 的幂次相消。

踩到的坑：`re_circleMap_mem_Icc c (by linarith [hε]) θ` 会被 Lean 把隐式 `R`
猜成圆心实部，必须写 `(R := perronEps N / 4)`；`circleMap` 的实部不要靠 `simp`
（会把 `circleMap c R θ − c` 化简成 `circleMap 0 R θ`，导致 `rw` 目标错位），
统一走 `circleMap c R θ = c + circleMap 0 R θ` + `Complex.add_re`。

`#print axioms`：`abs_re_circleMap_sub_le`、`re_circleMap_mem_Icc`、
`circleD31DiffPow_of_strip_le` 只有 `propext, choice, Quot.sound`；
`Vmin_31_perron_of_strip_le`、`Vmin_31_perron_of_exists_circleD31DiffPow` 只有
`pnt_effective, propext, choice, Quot.sound`。**均不含 `Vmin_31_perron_axiom`。**

本阶段不变量：模块 build exit=0、全量 `lake build` = "Build completed successfully (8803 jobs)"、
`^error` = 0、日志 `sorryAx` = 0、`by sorry` = 0、`^axiom ` = 15、
`Chapter19_ZeroResidual.lean:644` 仍是 `axiom Vmin_31_perron_axiom :`、文件 5018 行。

### 本轮（§2zZE–§2zZK）小结

新增六节、共 24 个声明，全部 sorry-free；公理一条没删、没弱化、没绕过，
`Vmin_31_perron_axiom` 仍在原处。相对进展：

* 复分析侧补齐：ML 估计（`norm_circleIntegral_le`）、由围道推点态的极大模原理
  （`norm_le_of_bound_circle`）、半径无关性、**不同圆心**的围道移动不变性
  （`circleIntegral_D31_sub_tildeD31_congr`）、Cauchy 消没定理（§2zZI(2)）、
  Perron 级数在半平面内的指数衰减（§2zZF）。
* 逻辑侧补齐：三条**不使用公理**的消除路径（§2zZH / §2zZJ(6) / §2zZK(2)(3)），
  以及把它们互相关联的速率单调性与误差函数接口。
* 仍缺：竖带/圆周上 `D31 N − tildeD31 N` 的幂次衰减本身（论文定理内容）。

### §2zZL（关键进展：极点位置假设 `hZ` 其实是定理，全链条消参）

自 §2zZD 起每条围道引理都带参数 `hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ)`，读起来像「需要 RH 级输入」。
**核查仓库后确认它不是假设**：

* `Chapter18_PoleCancellation.lean:46` `zetaTruncRadius = 20`，`:50`
  `zetaZeros = Goldbach.zetaZerosUpTo zetaTruncRadius`；
* `ZetaZeros.lean:262` `zetaZerosUpTo T` 是方框 `{−1 ≤ Re ≤ 2, |Im| ≤ T}` 内的 ζ 零点有限集；
* `ZetaZeros.lean:280` **`zetaZerosUpTo_subset_strip : ∀ T, ∀ ρ ∈ zetaZerosUpTo T,
  0 < ρ.re ∧ ρ.re < 1`** 是定理（由 `riemannZeta_nontrivial_zero_in_strip` + 「框内无平凡零点
  `−2,−4,…`」构成；注意它是 `∀ T`，所以对任意 N 相关截断 `T(N)` 同样成立）。

新增声明（全部 `_hc` = hypothesis-free on the critical strip）：

| 行号 | 声明 | 内容 |
|---|---|---|
| 5009 | `hZ_zetaZeros` | `∀ ρ ∈ zetaZeros, ρ.re ≤ 1`，**定理** |
| 5013 | `circleIntegral_D31_sub_tildeD31_hc` | §2zZD 消参版 |
| 5020 | `circleIntegral_D31_sub_tildeD31_eq_zero_hc` | §2zZI(3) 消参版 |
| 5026 | `circleIntegral_D31_sub_tildeD31_congr_hc` | §2zZI(4) 围道移动不变性消参版 |
| 5034 | `norm_D31_sub_tildeD31_le_of_bound_circle_hc` | §2zZE(3) 消参版 |
| 5042 | `norm_D31_sub_tildeD31_le_of_bound_circles_of_re_gt_two_hc` | §2zZG(2) 消参版 |
| 5050 | `norm_D31_sub_tildeD31_paperLine_le_of_circle_bound_hc` | §2zZG(3) 消参版 |
| 5061 | `Vmin_31_perron_of_circleD31DiffPow_hc` | §2zZH 消参版 |
| 5068 | `Vmin_31_perron_of_circle_bound_hc` | §2zZJ(6) 消参版 |
| 5079 | `Vmin_31_perron_of_strip_le_hc` | §2zZK(2) 消参版 |
| 5089 | `Vmin_31_perron_of_exists_circleD31DiffPow_hc` | **靶心**：`∃ A > 11/2, circleD31DiffPow A` ⟹ 公理陈述 |

于是消除 `Vmin_31_perron_axiom` 的剩余工作量被压缩为**单一命题**

```
∃ A : ℝ, (11 / 2 : ℝ) < A ∧ circleD31DiffPow A
```

（等价地可用 §2zZK(1) 的竖带版本、或 §2zZJ(5) 的 ℓ¹+留数拆分版本）。极点位置、
`perronEps > 0`（`eventually_perronEps_pos`）、`1 < N`（`eventually_ge_atTop`）这些原本看似
「论文输入」的东西，现在全部是本仓库里的定理。

`#print axioms`：`hZ_zetaZeros`、`circleIntegral_D31_sub_tildeD31_hc`、
`circleIntegral_D31_sub_tildeD31_congr_hc`、`norm_D31_sub_tildeD31_paperLine_le_of_circle_bound_hc`
只有 `propext, choice, Quot.sound`；`Vmin_31_perron_of_circleD31DiffPow_hc`、
`Vmin_31_perron_of_strip_le_hc`、`Vmin_31_perron_of_exists_circleD31DiffPow_hc` 只有
`pnt_effective, propext, choice, Quot.sound`（`pnt_effective` 来自 §2zR/§2zW 既有链条）。
**均不含 `Vmin_31_perron_axiom`。**

踩到的坑：`zetaTruncRadius` 定义在 `Chapter18_PoleCancellation.lean` 的根命名空间，
写 `Goldbach.zetaTruncRadius` 会 Unknown identifier，直接用 `zetaTruncRadius` ✓；
`zetaZeros` 与 `zetaZerosUpTo zetaTruncRadius` 是定义相等，membership 可直接传给
`zetaZerosUpTo_subset_strip` ✓。

本阶段不变量：模块 build exit=0、全量 `lake build` = "Build completed successfully (8803 jobs)"、
`^error` = 0、日志 `sorryAx` = 0、`by sorry` = 0、`^axiom ` = 15、
`Chapter19_ZeroResidual.lean:644` 仍是 `axiom Vmin_31_perron_axiom :`、文件 5140 行。

### §2zZM（靶心接到定理 19.6 + 反向必要条件）

§2zQ 已证缺口 (A) `typeI_Vmin_eq_paperPerron_o` 与公理的陈述双向等价，且
`Vmin_31_target_of_paperPerron` 只靠缺口 (A) 就得到定理 19.6 的形态。本节把 §2zZL 的
单一假设接上去，于是**公理在下游的全部作用**都被无公理路径复刻：

| 行号 | 声明 | 内容 |
|---|---|---|
| 5116 | `paperPerron_o_of_exists_circleD31DiffPow_hc` | `∃ A > 11/2, circleD31DiffPow A` ⟹ 缺口 (A) |
| 5123 | `Vmin_31_target_of_exists_circleD31DiffPow_hc` | **定理 19.6 的无公理形式**：同一假设 ⟹ `‖VminComp (majorArcs N) N 3 1‖ = o(N / logN N)` |
| 5132 | `norm_tildeD31_le_of_diff_le` | 必要条件：`‖D31 N z − tildeD31 N z‖ ≤ N^{-A}`（`2 ≤ z.re`）⟹ `‖tildeD31 N z‖ ≤ N^{-A} + (1/4)·‖D31Coeff N‖₁` |
| 5145 | `eventually_norm_tildeD31_paperCircle_le_of_circleD31DiffPow` | 同上的纸面线圆周 `eventually` 版本 |

现在的完整阶梯（除最后一条外全部是本仓库定理）：

```
∃ A > 11/2, circleD31DiffPow A                      ← 唯一未证（论文硬分析）
  ⟹ Vmin_31_perron_axiom 的陈述          (§2zZL Vmin_31_perron_of_circleD31DiffPow_hc)
  ⟺ 缺口 (A) typeI_Vmin_eq_paperPerron_o (§2zP/§2zQ 双向等价)
  ⟹ 定理 19.6  ‖VminComp (majorArcs N) N 3 1‖ = o(N/logN N)   (§2zZM(2))
```

必要条件（§2zZM(3)(4)）说明为什么「分别估计两侧」这条路不可能成功：任何圆周上的
`N^{-A}` 界都会推出 `‖tildeD31 N‖ ≤ N^{-A} + (1/4)·‖D31Coeff N‖₁`，而右边被系数 ℓ¹ 质量
支配；只要 `∑ ‖D31Coeff N p‖` 不衰减（§2zZJ(5) 的系数侧），这条必要条件就自动成立、
因此**不含信息**——真正有信息的是把两侧放在同一个范数里相消，正是论文要做的事。

踩到的坑：`re_circleMap_ge_sub` 的隐式 `R` 必须用 `(R := perronEps N / 4)` 指定，
且 `hR : 0 ≤ perronEps N / 4` 不能由 `le_of_lt hε`（类型是 `0 ≤ perronEps N`）提供，
用 `by positivity`；`have h := norm_sub_le _ _` 里 `E` 会退化成未决 metavar 而卡在
`SeminormedAddGroup`，改成显式 `norm_sub_le (D31 N z) (D31 N z - tildeD31 N z)` +
`rwa [key] at h` 即可；把纸面线大项重复写三遍会触发 `isDefEq` 心跳超时（200000），
所以 §2zZM(3) 写成一般点 `z` 的形式，再由 (4) 特化。

`#print axioms`：`paperPerron_o_of_exists_circleD31DiffPow_hc`、
`Vmin_31_target_of_exists_circleD31DiffPow_hc` = `[pnt_effective, propext, choice, Quot.sound]`；
`norm_tildeD31_le_of_diff_le`、`eventually_norm_tildeD31_paperCircle_le_of_circleD31DiffPow`
= `[propext, choice, Quot.sound]`。**均不含 `Vmin_31_perron_axiom`。**

本阶段不变量：模块 build exit=0、全量 `lake build` = "Build completed successfully (8803 jobs)"、
`^error` = 0、日志 `sorryAx` = 0、`by sorry` = 0、`^axiom ` = 15、
`Chapter19_ZeroResidual.lean:644` 仍是 `axiom Vmin_31_perron_axiom :`、文件 5201 行。


## §2zZN（PerronTypeIHorizontal.lean）——把「消除公理」写成可机器比对的同一陈述

本阶段不新增解析内容，而是把前 10 节的构造结果**对齐到公理常量本身**，
使「一旦论文缺口闭合，`axiom` 行可原样改成 `theorem`」成为可核查的事实。

| 行号 | 声明 | 作用 |
|---|---|---|
| 5168 | `abbrev axiomPerronStmt : Prop` | `Vmin_31_perron_axiom` 类型的逐字副本（具名锚点） |
| 5174 | `axiomPerronStmt_iff_paperPerron` | 公理陈述 ⟺ 缺口 (A) `typeI_Vmin_eq_paperPerron_o` |
| 5181 | `axiomPerronStmt_iff_axiomType` | 具名 Prop 与公理类型是**同一命题**（`Iff.rfl`） |
| 5191 | `axiomPerronStmt_of_exists_circleD31DiffPow` | **靶心**：`∃ A > 11/2, circleD31DiffPow A` ⟹ 公理陈述 |
| 5196 | `axiomPerronStmt_of_strip_le` | 竖带版充分条件 |
| 5203 | `axiomPerronStmt_of_pow_rate` | 纸面竖线版（论文自述形态） |
| 5209 | `axiomPerronStmt_of_circleD31DiffPow` | 最弱的圆周版（§2zZK(1) 单调链末端） |
| 5216 | `paperPerron_of_axiomPerronStmt` | 反向缝合，闭环完成 |

### 为什么这一步有意义
§2zZL/§2zZM 之后，公理的下游角色已由无公理路径完全复刻，但那些定理的结论仍是
「手抄的」`Tendsto` 命题。本节用 `abbrev` + `Iff.rfl`（而非任何蕴含）把抄本与原件钉成同一命题，
于是审查者只需比对 5168 行与 `Chapter19_ZeroResidual.lean:644`——两者逐字一致——
即可确认「剩余的 `Vmin_31_perron_axiom` 义务」与
「`∃ A : ℝ, (11/2:ℝ) < A ∧ circleD31DiffPow A`」之间没有任何隐藏的第四步。

完整链条（全部在仓库内、全部 sorry-free）：

```
∃ A > 11/2, circleD31DiffPow A            ← 唯一未证（论文 Appendix B 硬分析）
  ⟹ axiomPerronStmt  (= 公理的类型, §2zZN(3)(4))
  ⟺ typeI_Vmin_eq_paperPerron_o           (= 缺口 (A), §2zP/§2zZN(2))
  ⟹ ‖VminComp (majorArcs N) N 3 1‖ = o(N/logN N)   (定理 19.6, §2zZM(2))
```

### 本轮的两个反面结论（同样重要，均为证据所得）
1. **模块方向不可反转**：`grep -rln "import Goldbach.PerronTypeIHorizontal" Goldbach/*.lean` 为空，
   即本文件是叶子；而 `PerronTypeIHorizontal → PerronTypeIEnvelope → PerronTypeIReduction →
   Chapter20b_TypeITargets → Chapter19_ZeroResidual`。因此把无公理路径反向接入
   `Chapter20b:2483`（Theorem 21.1 `Vmin_target`）或 `Chapter19:703` 会形成循环导入，
   在不重构文件树的前提下不可行。这不影响目标：那两个使用点只在存在**无条件**证明时才需要改动。
2. **Lean 不允许把公理常量写进类型位置**：尝试 `theorem foo (h : X) : Vmin_31_perron_axiom := ...`
   与 `theorem foo : Vmin_31_perron_axiom → Y := ...` 均报
   `error: type expected, got ...`（常量在 `Sort` 位置不被自动替换为其类型）。
   改用「具名 Prop + `Iff.rfl` + 末尾 `#check @Vmin_31_perron_axiom`」达到同等机器可比对性。

### `#print axioms` 记录
```
#check @Vmin_31_perron_axiom
  Vmin_31_perron_axiom : Tendsto (fun N => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / (↑N / logN N)) atTop (𝓝 0)
axiomPerronStmt_iff_axiomType                [propext, choice, Quot.sound]
axiomPerronStmt_of_exists_circleD31DiffPow   [pnt_effective, propext, choice, Quot.sound]
axiomPerronStmt_of_strip_le                  [pnt_effective, propext, choice, Quot.sound]
axiomPerronStmt_of_pow_rate                  [pnt_effective, propext, choice, Quot.sound]
axiomPerronStmt_of_circleD31DiffPow          [pnt_effective, propext, choice, Quot.sound]
paperPerron_of_axiomPerronStmt               （不依赖任何公理）
Vmin_31_perron_axiom                         [Vmin_31_perron_axiom, propext, choice, Quot.sound]
```
前六行**均不含** `Vmin_31_perron_axiom`；最后一行是公理自身的基线。

### 仍未证
`∃ A : ℝ, (11 / 2 : ℝ) < A ∧ circleD31DiffPow A` 未被证明，因此
`Vmin_31_perron_axiom` **原样保留**（未削弱、未删除、未绕过）。
仓库中 `^axiom ` 计数仍为 15。

本阶段不变量：模块 build 0 error、全量 `lake build` = "Build completed successfully (8803 jobs)"、
日志 `sorryAx` = 0、`by sorry` = 0、`^axiom ` = 15、
`Chapter19_ZeroResidual.lean:644` 仍是 `axiom Vmin_31_perron_axiom :`、文件 5265 行。


## §2zZO（PerronTypeIHorizontal.lean）——三条消除路线汇聚到同一锚点

审查中发现：本文件（§2zZ*）沿 Appendix B 建的 s-域围道路线，与仓库原有的 k-域路线
（`PerronTypeIReduction` §2bb/§2mm、`Chapter19c_V31Difference`）在 Lean 里是**互不相识的平行链**，
各自都声称「消除了 `Vmin_31_perron_axiom`」，却没有共同的比较基准。
本节把它们钉到 §2zZN 的具名 Prop `axiomPerronStmt` 上。

| 行号 | 声明 | 路线 |
|---|---|---|
| 5236 | `axiomPerronStmt_of_smoothLayer_o` | II：`smoothLayer_o`（k-域光滑层，§2bb） |
| 5242 | `axiomPerronStmt_of_named_gaps` | III：`contourShift_o ∧ v31MajorArc_o`（§2mm） |
| 5250 | `poleLayer_o`（新 def） | 极点层缺口，逐字取自 `Chapter19c:74-78` |
| 5257 | `V31_sub_R1_o_of_pole_and_smooth` | 论文 (18.4b) 记账：极点层+光滑层 ⟹ `V31 − R1` 小 |
| 5265 | `axiomPerronStmt_of_any_route` | **三线合一**：三者的析取 ⟹ 公理陈述 |

```
路线 I   ∃ A > 11/2, circleD31DiffPow A          （本文件 §2zZJ/K/L/N，s-域围道）
路线 II  smoothLayer_o                            （k-域光滑层 = Σ κ·smoothDiffCoeff）
路线 III contourShift_o ∧ v31MajorArc_o           （系数侧围道移动 + 主弧积分）
            ↓ 任一闭合
        axiomPerronStmt  ≡（同一命题，§2zZN(3)）≡ Vmin_31_perron_axiom 的类型
```

**关键诚实声明**：三条路线的假设彼此**独立未证**，本节没有证明任何一条，
也没有声称它们互相蕴含（路线 I 与 II 之间的 s↔k 桥梁需要 Perron 核估计，未构造）。
析取式 `axiomPerronStmt_of_any_route` 只是将义务放松为「任一即可」，不是新的解析进展。

### 剩余缺口的定量含义（本轮读 `tildeD31` 定义所得）
`Chapter18_PoleCancellation.lean:68` 显示 `tildeD31 N s` 是**显式亚纯函数**：
极点仅在 `s = 2`（一阶与二阶）、`s = 1`（一阶与二阶）以及 `s = ρ`、`s = 1 + ρ`（ρ ∈ zetaZeros，
|Im ρ| ≤ 20，`0 < ρ.re < 1`）。而 `PerronD31.lean:7401` 给出
`perronEps N = log log N / (log N)^(3/4) → 0`。因此路线 I 的目标
`‖D31 N z − tildeD31 N z‖ ≤ N^(-A)`（`A > 11/2`）要求把一个**有限 Dirichlet 多项式**
`D31`（整函数）在距 `s = 2` 仅 `~ (log N)^(-3/4)` 的圆周上，逼近到多项式级精度——
即必须复现二阶极点的奇性 `M1U(paramP N)/((logN N)(s-2)^2)`。
这解释了为什么「分别估计两边」（§2zZM(3)(4) 的 ℓ¹ 上界）必然失败：
两边的主项同量级且发散，差的多项式小性只能来自**结构恒等**而非逐点界。
`M1U U = ∑_{d≤U} μ(d)/d`（`Chapter14_Vaughan.lean:52`）在 `U = arcCutoff N = exp((log N)^{1/4})`
处由 `pnt_effective` 只给出 `exp(-c(log N)^{1/8})` 级衰减，属于亚多项式，
故该路线确实需要论文 §18.4 的相消论证，无法由现有仓库引理机械凑出。

### 审查完整性提示（本轮踩到的坑，务必记录）
1. **`#print axioms` 在有错误的文件里不可信**：探针文件漏写 `open Filter` 导致
   `Tendsto` 未知，声明进入错误恢复态，`#print axioms` 却回报
   「does not depend on any axioms」——**假干净**。以后每条 `#print axioms` 证据都必须在
   同一次运行中 `^error = 0` 的前提下采集。
2. **Lean 不允许把公理常量放进类型位置**：`theorem foo : Vmin_31_perron_axiom := ...` 与
   `theorem foo : Vmin_31_perron_axiom → X := ...` 均报 `type expected, got ...`
   （常量在 `Sort` 位置不会自动替换为其类型）。替代方案见 §2zZN(3)：
   `abbrev` + `Iff.rfl` + `#check @Vmin_31_perron_axiom`。

### `#print axioms` 记录（本次运行 0 error）
```
axiomPerronStmt_of_smoothLayer_o      [pnt_effective, propext, choice, Quot.sound]
axiomPerronStmt_of_named_gaps         [pnt_effective, propext, choice, Quot.sound]
V31_sub_R1_o_of_pole_and_smooth       [propext, choice, Quot.sound]
axiomPerronStmt_of_any_route          [pnt_effective, propext, choice, Quot.sound]
```
**四条均不含 `Vmin_31_perron_axiom`。**

本阶段不变量：模块 build 0 error、全量 `lake build` = "Build completed successfully (8803 jobs)"、
日志 `sorryAx` = 0、`by sorry` = 0、`^axiom ` = 15、
`Chapter19_ZeroResidual.lean:644` 仍是 `axiom Vmin_31_perron_axiom :`、文件 5328 行。


## §2zZP（PerronTypeIHorizontal.lean）——留数定理内核：第一次把围道推过极点线

§2zZI 的消失定理形如「整张圆盘在 `Re > 2` ⟹ `∮ = 0`」，因此**无法跨越** `s = 2`，
只覆盖了 Appendix B 中「围道在极点右侧」的一半。本轮改用 Mathlib 绕数内核
（`circleIntegral.integral_sub_inv_of_mem_ball`、`integral_sub_zpow_of_ne`、
`circleIntegral.norm_integral_le_of_norm_le_const`）补齐留数定理侧。

| 行号 | 声明 | 数学内容 |
|---|---|---|
| 5292 | `circleIntegral_sub_zpow_neg_two_eq_zero` | 任意圆上 `∮ (z−a)^(−2) dz = 0`（二阶极点不贡献留数） |
| 5298 | `circleIntegral_sub_inv_eq_two_pi_I` | `a` 在圆内 ⟹ `∮ (z−a)⁻¹ = 2πI`（圆对内部点绕数为 1） |
| 5305 | `circleIntegral_mul_sub_inv_eq_zero` | `a ∉ closedBall` ⟹ `∮ b·(z−a)⁻¹ = 0`（**无 `Re` 限制**） |
| 5320 | `circleIntegral_mul_sub_inv_eq_two_pi_I_mul` | `Res(b/(s−a); a) = b` 的围道形式 |
| 5330 | `circleIntegral_D31_eq_zero` | `D31 N` 是整函数 ⟹ **任何**圆上 `∮ D31 N = 0` |
| 5341 | `circleIntegral_D31_sub_mul_sub_inv_eq` | 跨越极点：`∮ (D31 N z − b·(z−a)⁻¹) dz = −(2πI)·b` |
| 5368 | `norm_two_pi_I_mul_le_of_pole_circle_bound` | 定量障碍：`‖b‖ ≤ R · sup_圆周‖D31 − b·(s−a)⁻¹‖` |

### 为什么这是 Appendix B 的实质推进
`Vmin_31_perron_axiom` 的文档注释（`Chapter19_ZeroResidual.lean:643-645`）写明它是
「truncated Perron formula **plus the residue theorem**」这一整块论文输入。
本轮把其中**留数定理**那一半对模型函数所需的部件逐个证出：
5330 给出「Dirichlet 多项式部分在全平面消失」，5320/5341 给出「极点部分贡献纯代数留数」，
5292 说明 `tildeD31` 的两个二阶极点项（`M1U/((logN)(s−2)²)`、`−constC3·M1U/(s−1)²`）
**不进入留数**，5368 给出「若逐点界在含极点的圆上成立则留数必为 0」的定量障碍。
这一组是后续把 `R1 = Σ 留数` 从公理化输入改为定理的最小工具集。

### 顺带修正的审查认识（重要）
`5368` 的直接推论是：**路线 I 的逐点界假设只能对不含极点的圆提出**——
`circleD31DiffPow` 的圆心在 `Re = 2 + perronEps N`、半径 `perronEps N / 4`，
确实避开了 `s = 2`（`perronEps N = log log N/(log N)^{3/4} → 0`，
见 `PerronD31.lean:7401`），因此该假设在形式上是**自洽**的，
但它的强度也由此被精确界定：它对极点处的留数没有任何约束能力，
所以路线 I 与论文「穿过 `s = 2` 取留数」的论证并非同一件事的复述，
而是对**极点右侧逼近质量**的一个可单独成立/失败的命题。这一点此前未记录。

### 踩到的坑
- 我的文件里没有 `open scoped Real`，写 `π` 会被 `autoImplicit` 变成一个新的 ℂ 变量
  （报错形如 `unsolved goals ... π b a c : ℂ`）。必须写 `Real.pi`。
- `norm_integral_le_of_norm_le_const` 被 Bochner 版同名引理遮蔽（其首参是 a.e. 界），
  必须写全称 `circleIntegral.norm_integral_le_of_norm_le_const`。
- 错误恢复态的声明会**虚假出现在 `#print axioms` 里**并带上 `sorryAx`
  （本轮第一次尝试即出现 `depends on axioms: [propext, sorryAx, choice, Quot.sound]`）。
  因此「日志 `sorryAx` 计数 = 0」这一不变量是必要的，不能只看 `#print axioms`。

### `#print axioms` 记录（本次运行 0 error、日志 `sorryAx` = 0）
```
circleIntegral_sub_zpow_neg_two_eq_zero      [propext, choice, Quot.sound]
circleIntegral_sub_inv_eq_two_pi_I           [propext, choice, Quot.sound]
circleIntegral_mul_sub_inv_eq_zero           [propext, choice, Quot.sound]
circleIntegral_mul_sub_inv_eq_two_pi_I_mul   [propext, choice, Quot.sound]
circleIntegral_D31_eq_zero                   [propext, choice, Quot.sound]
circleIntegral_D31_sub_mul_sub_inv_eq        [propext, choice, Quot.sound]
norm_two_pi_I_mul_le_of_pole_circle_bound    [propext, choice, Quot.sound]
```
**七条全部是纯复分析定理**：既不含 `Vmin_31_perron_axiom`，也不含 `pnt_effective`。

### 仍未证
`∃ A : ℝ, (11 / 2 : ℝ) < A ∧ circleD31DiffPow A` 仍未证明；本轮没有把它变弱或变强，
只是界定了它的适用范围。`Vmin_31_perron_axiom` 原样保留，`^axiom ` 计数仍为 15。

本阶段不变量：模块 build 0 error、全量 `lake build` = "Build completed successfully (8803 jobs)"、
日志 `sorryAx` = 0、`by sorry` = 0、`^axiom ` = 15、
`Chapter19_ZeroResidual.lean:644` 仍是 `axiom Vmin_31_perron_axiom :`、文件 5433 行。

## §2zZQ　首次真正算出模型函数 `D̃_{3,1}` 在 `s = 2` 的留数

阶段：`Goldbach/PerronTypeIHorizontal.lean`（namespace `Goldbach.TypeIReduction.T31h`），
文件 5433 → 5563 行。本节把 §2zZP 的抽象留数内核作用到仓库自己的模型函数
`tildeD31`（`Goldbach/Chapter18_PoleCancellation.lean:68`）上。

| 编号 | 声明 | 内容 | 依赖公理 |
|---|---|---|---|
| (0) | `div_mul_sub_pow_two_eq_mul_zpow_neg_two` | `b/(ℓ·(s−a)²) = b·ℓ⁻¹·(s−a)^(−2)`（为套用 §2zZP(1) 所需的 `zpow` 形状） | `[propext, choice, Quot.sound]` |
| (0') | `sub_ne_zero_of_mem_ball_of_mem_sphere` | `R > 0`, `a ∈ ball c R`, `z ∈ sphere c R` ⟹ `z − a ≠ 0` | 同上 |
| (1) | `circleIntegral_sub_mul_sub_inv_eq_of_holo` | 一般的「一阶极点跨越」：`f` 圆盘内全纯 + `a` 在圆内 ⟹ `∮ (f z − b·(z−a)⁻¹) dz = −(2πI)·b` | 同上 |
| (2) | `circleIntegral_const_mul_sub_zpow_neg_two_eq_zero` | `∮ b·(z−a)^(−2) dz = 0`（二阶极点不贡献留数），任意圆心/半径 | 同上 |
| (3) | `res31Two N := M₁(U(P N)) + c₀/logN N` | 模型在 `s=2` 的留数定义（论文 Lemma 18.4a 的第一极点系数） | 同上 |
| (4) | `tildeD31Hol2` / `tildeD31_eq_tildeD31Hol2_sub` | Laurent 分解 `D̃₃₁ = 剩余 − res31Two·(s−2)⁻¹ + (M₁/logN)·(s−2)^(−2)` | 同上 |
| (5) | `circleIntegral_tildeD31_eq_neg_two_pi_I_mul_res31Two` | **`∮_{C(c,R)} D̃_{3,1}(N,z) dz = −(2πI)·res31Two N`**（`2` 在圆内、剩余部分在盘内全纯） | 同上 |

### 这一节在公理消除路线上的位置

`Vmin_31_perron_axiom` 的文档注释声称其内容是「Perron 表示 + 围道移动 + residue theorem」。
(5) 是这条链上**第一个关于 `tildeD31` 而非抽象函数的留数计算**：它机器检查地证明了
「把围道推过 `s = 2` 时，进入 `R1` 的量恰是 `M₁(U(P N)) + c₀/logN N`」，
并且（借助 (2)）证明了双极点项 `M₁/(logN·(s−2)²)` **不进入** `R1`——
这正是论文里「只有 `(s−2)⁻¹` 系数被 `R1` 吸收」这句话的形式化。
连同 §2zZP，公理文档声称的另一半（留数定理）现在在 Lean 里是定理而不是口号。

### 诚实说明（未消除的部分）

1. (5) 的前提 `hhd`/`hhc`（`tildeD31Hol2 N` 在 `ball c R` 内全纯 / 在闭盘上连续）是**抽象假设**。
   按 `tildeD31` 的定义，验证它需要排除 `s = 1`、`s = ρ`、`s = 1 + ρ` 三族极点，
   并对六项（含 `Finset` 求和与两个 `opaque` 常数 `g0`, `g0_33`）做逐项 `fun_prop` 拆解。
   本轮**没有做**这个验证，也没有把它写成 `sorry`——它只是没有出现在文件里。
2. 曾起草的 (6)（含极点圆上的约束 `‖res31Two N‖ ≤ R·B`）需要上述同一个 `ContinuousOn tildeD31`
   验证，故**整段删除**而非留 `sorry`。它是下一步的自然目标：
   它会把「路线 I 的圆必须留在极点线右侧」从口头论证变成定理。
3. 公理 `Vmin_31_perron_axiom` 保持原样（`Chapter19_ZeroResidual.lean:644`），
   未削弱、未删除、未绕过；本节所有新声明都**不**依赖它。

### 本轮新增的工具链注意事项

- 本 checkout 里 `Metric.mem_sphere` 给出 `dist z c = R`（**没有** `|R|`），写 `abs_of_nonneg` 反而类型错。
- `∮ (z : ℂ) in C(c, R), e` 的记号体会**尽量向右延伸**：`(∮ f) + (∮ g)` 必须加括号，
  否则 `∮ f + ∮ g` 被解析成 `∮ (fun z => f z + ∮ g)`，导致「看起来一样却类型不符」。
- `rw [circleIntegral.integral_add hf hg]` 会失败：提供的是 `CircleIntegrable.sub` 证明，
  它把隐式参数 `f` 钉成 Pi 减形式 `(f − g) z`，而目标是平坦的 `f z − g z`（仅 defeq，不同形）。
  对策：用 **term-mode `calc` / `congrArg`**（靠 defeq 统一），不要靠 `rw` 的语法匹配。
- `(x ^ 2)⁻¹ = x ^ (−2 : ℤ)` 不能用 `zpow_neg`/`inv_zpow`（它们的 `^` 是 `zpow`，而 `x ^ 2` 是 `npow`），
  `zpow_neg'` 在本版本不存在；可行链是 `rw [← zpow_negSucc (a := x) (n := 1)]` 再用
  `show (Int.negSucc 1 : ℤ) = (-2 : ℤ) from by decide`。
- `Eq.add` 在本 Lean 已不存在（`Invalid field 'add'`），等式相加改用 `congrArg`/`rw`。

### 不变量（本节提交前实测）

模块 `lake build Goldbach.PerronTypeIHorizontal` 与全量 `lake build` 均通过
（`Build completed successfully (8803 jobs)`）；`^error` = 0；日志内 `sorryAx` = 0；
`grep -rn "by sorry" Goldbach/*.lean` = 0；`^axiom ` 计数 = 15；
`sed -n '644p' Goldbach/Chapter19_ZeroResidual.lean` = `axiom Vmin_31_perron_axiom :`。
上述 8 条 §2zZQ 声明的 `#print axioms` 全部为 `[propext, choice, Quot.sound]`
（既不含 `Vmin_31_perron_axiom`，也不含 `pnt_effective`），且采集自 0 error 的运行。

## §2zZR　把 §2zZQ 的抽象全纯前提换成显式极点排除

文件：`Goldbach/PerronTypeIHorizontal.lean`，模块 `Goldbach.TypeIReduction.T31h`（叶子模块，
没有任何文件 import 它）。本节把 §2zZQ(5) 里作为**假设**出现的两条前提
（`hhd : ∀ z ∈ ball c R, DifferentiableAt ℂ (tildeD31Hol2 N) z` 与
`hhc : ContinuousOn (tildeD31Hol2 N) (closedBall c R)`）**证明**掉，
依据只是 `tildeD31` 的六项定义（`Chapter18_PoleCancellation.lean:68`）与极点位置。

### 新增声明与机器证据

| 声明 | 内容 | `#print axioms` |
|---|---|---|
| `tildeD31Hol2_eq_rest` | Laurent 相消：`tildeD31Hol2 N s` 恰等于 `tildeD31` 去掉 `s=2` 两阶极点后的四项（`s=1` 一阶、`s=1` 二阶、`s=1+ρ`、`s=ρ`） | `[propext, choice, Quot.sound]` |
| `differentiableAt_tildeD31Hol2` | 只要 `z ≠ 1` 且 `z ≠ ρ`、`z ≠ 1 + ρ`（`ρ ∈ zetaZeros`），`tildeD31Hol2 N` 在 `z` 全纯——**允许 `z = 2`** | `[propext, choice, Quot.sound]` |
| `continuousOn_tildeD31Hol2` | 闭圆盘避开三族极点 ⇒ `ContinuousOn (tildeD31Hol2 N) (closedBall c R)` | `[propext, choice, Quot.sound]` |
| `circleIntegrable_tildeD31Hol2` | 同上 ⇒ `CircleIntegrable (tildeD31Hol2 N) c R` | `[propext, choice, Quot.sound]` |
| `circleIntegrable_res31Two_mul_sub_inv` | `2` 严格在圆内 ⇒ `(s−2)⁻¹` 项在圆上可积（圆上不碰极点） | `[propext, choice, Quot.sound]` |
| `circleIntegrable_tildeD31Hol2_dbl` | 同上 ⇒ `(s−2)^(−2)` 项在圆上可积 | `[propext, choice, Quot.sound]` |
| `circleIntegrable_tildeD31_of_poles_outside` | 三条合并 ⇒ `tildeD31 N` 在该圆上可积 | `[propext, choice, Quot.sound]` |
| `circleIntegral_tildeD31_eq_neg_two_pi_I_mul_res31Two_of_poles_outside` | **显式几何版模型留数定理**：`R > 0`，`2 ∈ ball c R`，`1` 与所有 `ρ`、`1 + ρ` 均在 `closedBall c R` 外，则 `∮_{C(c,R)} tildeD31 N z dz = −(2πI)·res31Two N` | `[propext, choice, Quot.sound]` |
| `norm_res31Two_le_of_pole_circle_bound` | **定量约束**：在上述几何下若 `∀ z ∈ sphere c R, ‖D31 N z − tildeD31 N z‖ ≤ B`，则 `‖res31Two N‖ ≤ R · B` | `[propext, choice, Quot.sound]` |

`res31Two N = (M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)`，
即论文里说「被 `R₁` 吸收」的那个 `s = 2` 一阶留数。

### 这一节在公理消除路线上的位置

1. §2zZQ 的留数定理是**条件式**的（条件是关于 `tildeD31Hol2` 的全纯/连续前提），
   逻辑上等价于「有人验证了那六项」。本节把验证真的写出来，于是模型留数定理
   的前提只剩下**圆与极点的位置关系**——这正是 Appendix B 里「把围道从 `c = 2 + 1/logN`
   向左推到 `c = 1/2`，途中跨过 `s = 2`」这一步在形式化里必须交代的几何内容。
2. `norm_res31Two_le_of_pole_circle_bound` 是本仓库第一次得到一个**关于 `opaque` 常数的不等式**：
   如果路线 I 允许把积分圆推到**越过** `s = 2`（即 `2` 落入圆内而 `1, ρ, 1+ρ` 留在圆外），
   且 `D31 − tildeD31` 在该圆上一致 `≤ B`，那么 `M₁(U(P N)) + c₀/logN N` 的模就被 `R·B` 压住。
   反过来说：只要 `M₁(U) + c₀/logN` 不趋于 `0`，路线 I 的圆就**不能**跨过极点线——
   这把论文中「围道移动时留下的留数项必须单独记账」从口头论证变成定理。
3. 本节 9 条声明全部不依赖 `Vmin_31_perron_axiom`，也不依赖 `pnt_effective`。

### 诚实说明

1. 几何前提（`2` 在圆内、`1`/`ρ`/`1+ρ` 在闭圆盘外）是**假设**，不是结论。
   真实的围道是矩形 `□_{ε,T}` 而非圆，因此这一步还没有直接用于 `Vmin_31_perron_axiom`
   的消除；它提供的是「圆版」内核，矩形化仍需 §2zS 系列的线段估计。
2. `ρ ∉ closedBall c R` 里用到的 `zetaZeros` 是**截断**零点集
   （`zetaTruncRadius = 20`），所以本节的极点排除是有限条、可判定的；
   真实 Perron 围道要避开的是全部临界带零点，这一步在仓库里仍由
   `perronEps`/`arcCutoff` 的取整假设承担，没有在此节证明。
3. 公理 `Vmin_31_perron_axiom` 原样保留（`Chapter19_ZeroResidual.lean:644`），
   未削弱、未删除、未绕过。消除它仍缺的唯一解析输入是
   `∃ A : ℝ, (11 / 2 : ℝ) < A ∧ circleD31DiffPow A`（等价于竖条版 / `ℓ¹`+留数拆分）。

### 本轮新增的工具链注意事项

- `tildeD31Hol2` 的 Laurent 相消用 **`ring`** 一步关闭；`abel` 不行，
  因为 `/` 展开成 `•` 后出现 `(-a + -b) * x⁻¹` 这种需要分配律的形。
- `fun_prop` 不会自己用 `h1 : z ≠ 1` 证 `z − 1 ≠ 0`，要先打包
  `hne : (z−1) ≠ 0 ∧ (z−1)² ≠ 0 ∧ ∀ ρ ∈ zetaZeros, (z−ρ) ≠ 0 ∧ (z−1−ρ) ≠ 0`，
  再写 `fun_prop (disch := first | exact hne.1 | exact hne.2.1 | (apply (hne.2.2 _ _).1; assumption) | ...)`。
- `rw [某引理]` 对**部分应用**的函数无效（目标里是 `DifferentiableAt ℂ (tildeD31Hol2 N) z`，
  而引理给的是 `tildeD31Hol2 N s = ...`）；对策是先 `funext` 提升成函数级等式
  `rw [show (tildeD31Hol2 N : ℂ → ℂ) = (fun w => ...) by funext w; exact ...]`。
- `have hd : DifferentiableAt ℂ f z` 会被 whnf 成 `∃ f', HasFDerivAt ...`，
  于是 `hd.continuous` 解析到 `Exists.continuous`；必须写
  `(DifferentiableAt.continuousAt hd : DifferentiableAt ℂ f z).continuousWithinAt`（带类型注解）。
- 本 Mathlib **没有** `Complex.abs` / `Complex.norm_eq_abs` / `norm_two` / `norm_ofReal`；
  正确的名字是 `RCLike.norm_ofReal : ‖(r : K)‖ = |r|`，配合 `abs_of_nonneg`。
  另外 `‖(2 * (π : ℂ) * I : ℂ)‖` 要先 `push_cast; ring` 把常数打包成
  `(↑(2 * Real.pi) : ℂ) * I`，否则 `RCLike.norm_ofReal` 匹配不上分散的两个 `↑`。
- `ContinuousOn.circleIntegrable` 需要的是**圆上**（`Metric.sphere`）的连续性，
  且第一个显式参数是 `0 ≤ R`；可靠写法是点投射
  `hfs.circleIntegrable hR`，其中 `hfs := hf.mono (fun z hz =>
  Metric.mem_closedBall.mpr (le_of_eq (Metric.mem_sphere.mp hz)))`。
- 点号链换行写（`(a)` 之后另起一行再 `.sub (b)`）在本 Lean 解析失败
  （报 `Function expected at ... being applied to the argument .sub`）；
  改成 `refine CircleIntegrable.sub ?_ ?_` 展开目标。
  另：`circleIntegrable_tildeD31Hol2 hR.le h1 hρ` 的 `N` 不出现在参数里，
  点号链里推断不出，需显式 `(N := N)`。

### 不变量（本节提交前实测）

`lake build Goldbach.PerronTypeIHorizontal` 与全量 `lake build` 均通过
（`Build completed successfully (8803 jobs)`）；日志 `^error` = 0，`sorryAx` = 0；
`grep -rn "by sorry" Goldbach/*.lean` = 0；`grep -rh "^axiom " Goldbach/*.lean | wc -l` = 15；
`sed -n '644p' Goldbach/Chapter19_ZeroResidual.lean` = `axiom Vmin_31_perron_axiom :`。
上述 9 条 §2zZR 声明的 `#print axioms` 全部为 `[propext, choice, Quot.sound]`，
且采集自 0 error 的运行。文件长度 5734 行。

---

## §2zZS　模型 `D̃_{3,1}` 的完整主部分解与"包住全部极点"的留数定理

§2zZR 只处理了"圆外没有极点、只有 `s = 2` 在圆内"的情形（半包围）。
本节做对偶的、也是论文 Appendix B 真正需要的那一步：**围道把整条极点线全部吞掉**，
于是积分等于全部留数之和。为此先把 `D̃_{3,1}` 按 Laurent 主部分拆成五块，
逐块积分，再合并。全部为几何命题，未引入任何解析估计。

### 本节新增声明

| 行 | 声明 | `#print axioms` |
|---|---|---|
| 5675 | `circleIntegrable_mul_sub_inv` | `[propext, choice, Quot.sound]` |
| 5683 | `circleIntegrable_mul_sub_zpow_neg_two` | 同上 |
| 5692 | `circleIntegral_finset_sum_mul_sub_inv` | 同上 |
| 5707 | `circleIntegral_finset_sum_mul_sub_zpow_neg_two_eq_zero` | 同上 |
| 5717 | `div_pow_two_eq_mul_zpow_neg_two` | 同上 |
| 5723–5729 | `princTwo31 / princOne31 / princRho31 / princRho031 / princDbl31` | 同上 |
| 5734 | `tildeD31_eq_princ_parts` | 同上 |
| 5745 | `circleIntegral_sum_five` | 同上 |
| 5780 / 5791 | `circleIntegrable_princRho31` / `circleIntegrable_princRho031` | 同上 |
| 5803 | `circleIntegral_princDbl31_eq_zero` | 同上 |
| 5815 | `resSumTilde31` | 同上 |
| 5823 | `circleIntegral_tildeD31_eq_two_pi_I_mul_resSumTilde31` | 同上 |
| 5870 | `norm_two_pi_I_eq` | 同上 |
| 5878 | `circleIntegrable_tildeD31_of_poles_inside` | 同上 |
| 5898 | `norm_resSumTilde31_le_of_pole_circle_bound` | 同上 |
| 5928 | `resCoef31` | 同上 |
| 5930 / 5934 | `princRho31_eq_sum_resCoef31` / `R1_eq_sum_resCoef31_phi` | 同上 |

### 这一节在公理消除路线上的位置

1. **(1)–(4) 是纯机器层**：把"`b·(z−a)⁻¹` 在含 `a` 的圆上可积、积分为 `2πI·b`；
   `b·(z−a)^(−2)` 积分为 `0`"这两条最原始的 Cauchy 事实提升到**有限和**版本
   （`circleIntegral_finset_sum_mul_sub_inv` 及其二阶零值对偶）。之后所有结果都是它们的代入。
2. **(5) `tildeD31_eq_princ_parts`**：仓库里第一次把论文口头写的
   `D̃_{3,1} = \text{主部} + \text{全纯}` 变成一条可在 `rw` 里使用的等式——
   五块主部分（`s=2`、`s=1`、`s=1+ρ`、`s=ρ`、两个二阶）与全纯余项的精确恒等。
   证明只需 `ring`，因为它本质是分式的通分。
3. **(9) 包住全部极点的模型留数定理**
   `∮_{C(c,R)} D̃_{3,1}(N,z) dz = (2πI)·resSumTilde31 N`。
   `resSumTilde31 N` 是一个**具体的复数表达式**（不是 `opaque`、不是公理）：
   `-(res31Two N) + g0 + Σ_ρ ( m_ρ/(L·ρ) - constC3·m_ρ )`。
   这是 §2zZR(3) 的对偶：那条说"圆里没有极点时积分只给 `s=2` 的留数"，
   这条说"圆里有全部极点时积分给出全部留数之和"。二者合起来正是围道移动
   （把小圆换成大圆）所依赖的"两侧各等于留数和"的结构。
4. **(11) 对偶约束 `‖resSumTilde31 N‖ ≤ R·B`**：由 (9) 与
   `∮ D31 = 0`（§2zZO）相减，再用 `circleIntegral` 的 ML 界得到。
   它说的是：**如果 `D31` 与模型 `D̃_{3,1}` 在整条圆上一致逼近（误差 ≤ B），
   那么模型的留数总和就必须是 `O(R·B)`**。而留数总和是一个不依赖围道的常数，
   所以让 `R → ∞` 时它就锁住了 `g0`、`constC3`、`m_ρ` 这几个 `opaque` 常数之间的关系。
   这是仓库里第二条此类定量约束（第一条是 §2zZR 的 `‖res31Two N‖ ≤ R·B`）。
5. **(13) 把算出来的留数与公理里的 `R₁` 对上**：
   `resCoef31 N ρ := m_ρ / (L·ρ)`，且 `R1_eq_sum_resCoef31_phi`（`rfl`）证明
   `R1 N = Σ_ρ resCoef31 N ρ · residuePhi N (1+ρ)`。
   即 `Vmin_31_perron_axiom` 右端那个 `R₁` 的求和系数，**恰好等于**本节在 `s = 1+ρ`
   处算出的主部系数。这条 `rfl` 是"公理所说的对象"与"本节真正构造的对象"之间
   第一个被机器接受的同一性证据。

### 诚实说明

- 几何仍是**假设**：`2 ∈ Metric.ball c R`、`1 ∈ Metric.ball c R`、
  `∀ ρ ∈ zetaZeros, ρ ∈ ball c R ∧ 1+ρ ∈ ball c R`。本节没有证明仓库里
  实际的矩形围道 `□_{ε,T}` 满足它（矩形不是圆，`D̃_{3,1}` 的极点在矩形内的分布
  也未被计算）。
- `zetaZeros` 在仓库里是**截断**的（`zetaTruncRadius = 20`），所以 `resSumTilde31`
  是有限和——这与论文里对全部零点的无穷和不是同一件事；无穷和的收敛性没有构造。
- `res31Two N`、`g0`、`constC3`、`M1U`、`zetaZeroMult` 仍全部是 `opaque`，
  本节只用了它们的名字，没有给出任何值或界。
- **`Vmin_31_perron_axiom` 一字未改、未被使用、未被削弱**（15 条 `^axiom ` 计数不变）。
  本节没有向"消除公理"推进逻辑上的一步，它推进的是"公理所谈论的复分析对象
  在 Lean 里第一次被真正构造并满足留数定理"。
- 仍然缺失的唯一解析输入是：`∃ A : ℝ, (11 / 2 : ℝ) < A ∧ circleD31DiffPow A`
  ——即 `D31` 在大圆上关于 `(s-2)^A` 型衰减的估计。没有它，(11) 的 `B`
  无法取成趋于 0 的量，`R → ∞` 的极限论证无法启动。

### 工具链补充

- `CircleIntegrable.sum` 结论是 Pi 形 `(∑ i ∈ s, fun z => f i z)`，
  而目标是 `fun z => ∑ i ∈ s, f i z`；`Finset.sum_apply` 只是命题等式，
  故须 `convert CircleIntegrable.sum ... using 1; funext z; simp only [..., Finset.sum_apply]`。
  并且系数函数必须用 `(f := fun ρ => fun w : ℂ => ...)` 钉死，否则会多出一个
  `⊢ ℂ → ℂ` 的未解 meta。
- `rw [lemma]` 会把隐式 `f`/`g` 统一成 Pi 形，导致后面的目标形状错乱；
  五元和 `circleIntegral_sum_five` 改成纯 term-mode `calc`，把每个 `∮` 全括号写死。
- Laurent 化简里 `ring` 能闭合而 `abel` 不能；但 `ring` 会把 `(z−1)²` 规范成
  `1 − z*2 + z²` 并封在 `⁻¹` 原子里，所以 `div_pow_two_eq_mul_zpow_neg_two`
  必须在 `simp only [div_eq_mul_inv]` **之前** `rw`，否则它成为 unused simp arg 而失败。
- 本 Lean 无 `set_option maxLineWidth`。
- 迭代提速：写一个只 `import Goldbach.PerronTypeIHorizontal` 的探针文件
  （模块已编译），新引理可在 40–90 s 内验证，无需整模块重建。
  探针头部必须正好取 5 行，取到第 6 行会截进块注释导致 `unterminated comment`。

### 不变量（本节提交前实测）

`lake build Goldbach.PerronTypeIHorizontal` 通过；全量 `lake build` 通过
（`Build completed successfully (8780 jobs)`）。两份日志 `^error` = 0、`sorryAx` = 0；
`grep -rn "by sorry" Goldbach/*.lean | wc -l` = 0；
`grep -rh "^axiom " Goldbach/*.lean | wc -l` = 15；
`sed -n '644p' Goldbach/Chapter19_ZeroResidual.lean` = `axiom Vmin_31_perron_axiom :`。
上表 23 条 §2zZS 声明的 `#print axioms` 全部为 `[propext, choice, Quot.sound]`，
采集自 0 error 的构建日志。文件长度 6032 行。

---

## §2zZT　围道外推不变性与"衰减 ⟹ 模型留数和为零"

§2zZS 把围道收到"包住全部极点"；本节做 Appendix B 真正需要的动作——
**在极点全部被包住之后继续把圆放大，积分不变**，并给出把这一步闭合下去的
极限判据：只要真实被积函数与模型在大圆上的误差是 `o(1/R)`，
模型的留数和就必须为零。

### 本节新增声明

| 行 | 声明 | `#print axioms` |
|---|---|---|
| 5939 | `circleIntegral_tildeD31_independent_of_radius` | `[propext, choice, Quot.sound]` |
| 5953 | `resSumTilde31_eq_zero_of_decaying_circle_error` | 同上 |
| 5972 | `g0_eq_of_resSumTilde31_eq_zero` | 同上 |
| 5988 | `circleIntegral_tildeD31_eq_zero_of_resSum_eq_zero` | 同上 |
| 5996 | `resSumTilde31_eq_zero_of_quad_decay` | 同上 |

### 这一节在公理消除路线上的位置

1. **(1) 围道外推不变性**：`R ≤ R'` 且极点已在 `ball c R` 内 ⟹
   `∮_{C(c,R)} D̃_{3,1} = ∮_{C(c,R')} D̃_{3,1}`。
   这是"围道移动"的模型侧内容：一旦围道越过整条极点线，
   再往外推就不再改变积分值。证明只是把 §2zZS(9) 用两次
   加上 `Metric.ball_subset_ball`，但它把"移动不变性"这个概念
   第一次在仓库里变成了一个可引用的定理。
2. **(2) 衰减 ⟹ 消失**：这是本节的核心，也是论文 Appendix B 的极限论证
   在 Lean 里的精确形式。假设 `‖D31 N − D̃_{3,1} N‖ ≤ E R'` 在**每个**
   `R' ≥ R` 的圆上成立且 `R'·E R' → 0`，则 `resSumTilde31 N = 0`。
   证明路线：§2zZS(11) 给出对**每个** `R'` 的界
   `‖resSumTilde31 N‖ ≤ R'·E R'`（左边与 `R'` 无关），
   再用 `le_of_tendsto_of_tendsto` 把这个常数的界压到 `0`。
   关键点是"常数被一列趋于 0 的数从上方控制"这一论证在 Lean 里是合法闭合的，
   不需要任何额外的解析输入。
3. **(3) 被强制的代数关系**：把 `resSumTilde31 N = 0` 展开，得到
   `g0 = res31Two N − Σ_ρ ( m_ρ/(Lρ) − constC3·m_ρ )`。
   也就是说，**只要 (2) 的衰减假设成立，论文里那五个 `opaque`
   常数之间就必须满足这条线性关系**。这是仓库第一次说明这些常数
   不是自由的：它们受围道论证的约束。
4. **(4) 模型侧积分为零**：`resSumTilde31 N = 0` ⟹
   `∮_{C(c,R)} D̃_{3,1}(N,z) dz = 0`，与 §2zZO 的 `∮ D31 = 0` 一致；
   这就是围道移动闭合后的终点——模型与真实函数在所有可容许围道上给出同一个（零）值。

### 诚实说明

- (2) 的假设 `R'·E R' → 0` **没有被验证**，它是本节"卖给"解析估计的部分。
  仓库里目前有 `circleD31DiffPow` 这个谓词但没有它的存在性证明；
  唯一缺失的解析输入仍是 `∃ A : ℝ, (11 / 2 : ℝ) < A ∧ circleD31DiffPow A`。
  本节的作用是把这个缺口**改写成一条形状明确、可被单独攻击的假设**。
- 仍然是圆，不是论文的矩形 `□_{ε,T}`；仓库里矩形一侧的缺口
  `typeI_perronRectInversion_o`（§2yy）与本节的圆侧估计之间**还没有桥梁**。
- `res31Two N`、`g0`、`constC3`、`M1U`、`zetaZeroMult` 依旧 `opaque`；
  (3) 给的是它们之间的**条件**关系，不是任何一个的值。
5. **(5) 二次衰减的具体化**：把 (2) 的抽象假设 `R'·E R' → 0` 换成一个**显式的
   多项式衰减率**：`‖D31 N − D̃_{3,1} N‖ ≤ C / R'²` 在每个 `R' ≥ R` 的圆上成立，
   则 `resSumTilde31 N = 0`。这条不需要任何序不等式技巧
   （`R'·(C/R'²) = C/R'` 是纯域恒等式，`field_simp` 直接闭合），
   它是本节里最接近"可以被未来的解析估计直接引用"的形式。

- **`Vmin_31_perron_axiom` 未被使用、未被削弱、未被删除**；
  15 条 `^axiom ` 计数不变，第 644 行原样保留。
  本节全部四个定理都不依赖该公理（`#print axioms` 为证）。

### 工具链补充

- 把"常数 ≤ 一列趋于 0 的量"变成 Lean 证明：用
  `le_of_tendsto_of_tendsto (hf : Tendsto f l (𝓝 a₁)) (hg : Tendsto g l (𝓝 a₂))
  (h : f ≤ᶠ[l] g) : a₁ ≤ a₂`（本 Mathlib 有这个名字，`Filter.Tendsto.le` 没有），
  `[NeBot]` 是实例参数，`atTop` 自动满足。
  `f ≤ᶠ[atTop] g` 可直接由 `eventually_atTop.mpr ⟨R, fun R' hR' => ...⟩` 提供（defeq）。
- `Filter.Tendsto.lt` 在本 Mathlib **不存在**；替代写法是
  `hf.eventually (isOpen_Iio.mem_nhds h)`（`Tendsto.eventually` + `IsOpen.mem_nhds`）。
- `norm_pos_iff : 0 < ‖a‖ ↔ a ≠ 0`、`neg_add_eq_zero : -a + b = 0 ↔ a = b`、
  `eq_sub_iff_add_eq : a = b - c ↔ a + c = b` 都在，
  纯加减的留数恒等式用这三条比 `ring` 更稳（`ring` 会把求和项当作原子重排）。
- `Metric.ball_subset_ball : ε₁ ≤ ε₂ → ball x ε₁ ⊆ ball x ε₂` 是半径单调性的正确名字。
- 本 Mathlib **没有** `div_le_div_of_le_left` / `pow_le_pow_right` /
  `Tendsto_of_tendsto_of_tendsto_of_le_of_le'`（squeeze 路线要另找名字）。
  规避办法：把衰减率取成 `C / R'²`，此时 `R'·(C/R'²) = C/R'` 是**纯域恒等式**，
  `funext R'; rw [pow_two]; field_simp` 一步闭合（`field_simp` 已足够，尾部 `ring`
  会报 `No goals to be solved`），再用
  `tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun R => C/R) atTop (𝓝 0)`。
- `Filter.Tendsto.congr` 在这里吃的是**逐点**等式 `∀ x, f x = g x`，不是
  `∀ᶠ x in l, f x = g x`；要换函数就先把函数级的等式 `rw` 进目标，比 `congr` 稳。

### 不变量（本节提交前实测）

`lake build Goldbach.PerronTypeIHorizontal` 与全量 `lake build` 均通过
（`Build completed successfully (8803 jobs)`），日志 `^error` = 0、`sorryAx` = 0；`grep -rn "by sorry" Goldbach/*.lean | wc -l` = 0；
`grep -rh "^axiom " Goldbach/*.lean | wc -l` = 15；
`sed -n '644p' Goldbach/Chapter19_ZeroResidual.lean` = `axiom Vmin_31_perron_axiom :`。
五条 §2zZT 声明的 `#print axioms` 全部为 `[propext, choice, Quot.sound]`，
采集自该 0 error 日志。文件长度 6115 行。

## §2zZU 矩形几何上的留数提取（`Goldbach/PerronTypeIHorizontal.lean` 6015–6178）

### 声明

| 行号 | 声明 | `#print axioms` |
|---|---|---|
| 6021 | `def rectEdgesIntegrable (f : ℂ → ℂ) (a b T : ℝ) : Prop` | —（Prop 打包） |
| 6027 | `rectEdgesIntegrable.add` | `[propext, choice, Quot.sound]` |
| 6032 | `rectEdgesIntegrable.sum` | `[propext, choice, Quot.sound]` |
| 6059 | `rectBoundary_add'` | `[propext, choice, Quot.sound]` |
| 6064 | `rectBoundary_sum_five` | `[propext, choice, Quot.sound]` |
| 6085 | `intervalIntegrable_mul_inv_sub_comp` | `[propext, choice, Quot.sound]` |
| 6094 | `intervalIntegrable_mul_inv_sub_comp_two` | `[propext, choice, Quot.sound]` |
| 6111 | `rectBoundary_mul_inv_sub_eq_two_pi_I` | `[propext, choice, Quot.sound]` |
| 6126 | `rectBoundary_mul_inv_sub_zpow_neg_two_eq_zero` | `[propext, choice, Quot.sound]` |
| 6143 | `def rectStrictsPoles31 (a b T : ℝ) : Prop` | — |
| 6150 | `rectBoundary_princTwo31_eq` | `[propext, choice, Quot.sound]` |
| 6158 | `rectBoundary_princOne31_eq` | `[propext, choice, Quot.sound]` |
| 6166 | `two_pi_I_mul_resSumTilde31_eq` | `[propext, choice, Quot.sound]` |

> 修订记录：本小节原先的四条具体形状引理
> `intervalIntegrable_mul_inv_sub_{real,im,real_two,im_two}`（旧行号 6081/6095/6109/6129）
> 已在 §2zZV 落地时删除——它们在全仓库没有任何使用者，且在装配处无法与
> `rectEdgesIntegrable` 的 λ-红ex 目标对接（原因见 §2zZV 的诚实说明）。

### 这一节在公理消除路线上的位置

1. **几何换了：从圆到论文自己的矩形。** §2zZS/§2zZT 的模型留数定理都沿圆
   `C(c,R)` 积分，而论文 Appendix B 与仓库既有缺口 `typeI_perronRectInversion_o`
   （§2yy，:774）用的是矩形 `□_{a,b,T} = [a,b] × [-T,T]` 的边界积分
   `rectBoundary`。本节给出矩形一侧的**留数提取**：
   `rectBoundary_mul_inv_sub_eq_two_pi_I` 证明极点严格在矩形内时
   `∮_{□} c/(s−w) = (2πi)·c`，`rectBoundary_mul_inv_sub_zpow_neg_two_eq_zero`
   证明二阶极点项 `c·(s−w)^{−2}` 的边界积分为 `0`。
2. **接上了 §2zZS 的分解。** `rectBoundary_princTwo31_eq` /
   `rectBoundary_princOne31_eq` 把 §2zZS(5) 的主部分解里 `s=2`、`s=1`
   两个一阶极点项在矩形上的积分算成 `(2πi)·(−res31Two N)` 与 `(2πi)·g0`；
   `two_pi_I_mul_resSumTilde31_eq` 则把 `(2πi)·resSumTilde31 N` 展开成五项和，
   这正是"矩形版模型留数定理"目标的右端形状。
3. **可复用底座。** `rectEdgesIntegrable`（四边可积性打包）、`.add`/`.sum`、
   `rectBoundary_add'`、`rectBoundary_sum_five` 与四条
   `intervalIntegrable_mul_inv_sub*` 是后续把五项主部**逐项相加**所需要的全部
   线性化管道；本节它们已编译通过并可引用。
4. **`rectStrictsPoles31`** 把 §2zZS 圆版假设"`2,1,ρ,1+ρ` 都在圆内"翻译成矩形版
   "严格在矩形内部"（`a < w.re < b`，`−T < w.im < T`），与
   `typeI_perronRectInversion_o` 的缺口假设形状一致，为的是将来能直接引用。

### 诚实说明

- 本节写作时**尚未**完成矩形版模型留数定理的装配（五项求和的合成）与围道移动引理，
  当时把 `rectEdgesIntegrable (fun s => c*(s−w)⁻¹) a b T` 这类"定义 + λ-红ex"目标
  与展平形式的可积性引理对接会在 `isDefEq` 上爆心跳。**该障碍已在 §2zZV 中消除**，
  但根因与当初的猜测不同：不是 `IntervalIntegrable` 的展开链贵，而是
  (a) 把 `ne_of_gt hT1 : w.im ≠ −T` 当成 `−T ≠ w.im` 供给引理，迫使
  `?w.im :== −T` 这类结构 eta 搜索；(b) `(↑(−T) : ℂ) = ⟨−T, 0⟩` 与
  `-↑T = ⟨−T, −0⟩` 不可定义相等（实数商构造里 `-0 ≠ 0`）。解法见 §2zZV(0)。
  本节原有的四条具体形状引理 `intervalIntegrable_mul_inv_sub_{real,im,real_two,im_two}`
  因此被 §2zZU(3)/(3b) 的路径参数化版本替换（它们没有任何外部使用者）。
- 矩形仍然只是**模型 `D̃_{3,1}`** 上的几何量，与实际 Perron 围道（竖线 + 横线 +
  `perronKernel` 核）之间没有新桥梁；`typeI_perronRectInversion_o` 里的被积函数是
  `tildeD31 N s * centeredResiduePhiExt N s`（带 `Φ` 权），本节的两个留数定理是
  **不带 `Φ`** 的裸 `1/(s−w)` 形状。带权版本需要
  `rectBoundary_div_sub_eq_two_pi_I_mul`（`PerronContour.lean:1065`，要求
  `Differentiable ℂ f`）以及 `centeredResiduePhiExt` 的可微性，仍待后续。
- `zetaZeros` 依旧是截断集（`zetaTruncRadius = 20`），`res31Two`、`g0`、
  `constC3`、`M1U`、`zetaZeroMult` 依旧 `opaque`。
- **`Vmin_31_perron_axiom` 未被使用、未被削弱、未被删除**；15 条 `^axiom ` 计数不变，
  `Chapter19_ZeroResidual.lean:644` 原样为 `axiom Vmin_31_perron_axiom :`。
  本节 13 条声明的 `#print axioms` 全部不含该公理。
- 唯一缺失的解析输入依旧是
  `∃ A : ℝ, (11 / 2 : ℝ) < A ∧ circleD31DiffPow A`。

### 工具链补充

- **docstring 与 `set_option ... in` 不能相邻**：`/-- … -/` 后紧跟
  `set_option maxHeartbeats 2000000 in theorem …` 会报
  `unexpected token 'set_option'; expected 'lemma'`。要么把 docstring 放到
  `set_option` 之后（附着在内层声明上），要么去掉行级 `set_option` 改用文件级。
- `set f : ℂ → ℂ := (c : ℂ) * (fun s : ℂ => …)` 报
  `failed to synthesize HMul ℂ (ℂ → ℂ)`——标量乘 lambda 时 Pi 实例不会自动点火，
  应写成 `fun s : ℂ => c * (…)`。
- `obtain ⟨h2, h1, hρ, h1ρ⟩ := h` 对 `… ∧ (∀ ρ ∈ S, P ρ) ∧ …` 这类合取会**继续**
  把 `∀ ρ ∈ S` 展成 `ρ`/`hρ : ρ ∈ S`，导致后面 `hρ ρ hρ` 报
  `Function expected at hρ`；稳妥写法是 `have hρ : ∀ ρ ∈ zetaZeros, … := h.2.2.1`。
- `rw [← h]` 是把 `h` 的**右端**换成左端；要把 `resSumTilde31 N` 展开成五项和，
  方向应是 `rw [h]`（h : 展开式 = 缩写式 的反向），搞反会得到
  `Did not find an occurrence of the pattern`。
- `convert rectBoundary_inv_sub_complex_eq_two_pi_I w ha hb hT1 hT2 using 1`
  之后**不要**再写 `push_cast`：库内 `(2 * π * I : ℂ)` 与我的
  `(2 * (Real.pi : ℂ) * I : ℂ)` 在这里被判为同形，多余 tactic 报
  `No goals to be solved`。
- 与 `rectBoundary` 顶层（值为 `ℂ`）的改写是便宜的；**昂贵的是**在
  `IntervalIntegrable` 之下比较两个只差 β/δ 归约的函数。规避办法是让整个
  装配过程中两边**字面同形**（内联合取 + 显式供给 `rw` 参数）。

### 不变量（本节提交前实测）

`lake build Goldbach.PerronTypeIHorizontal` 与全量 `lake build` 均通过
（`Build completed successfully (8803 jobs)`），日志 `^error` = 0、`sorryAx` = 0；
`grep -rn "by sorry" Goldbach/*.lean | wc -l` = 0；
`grep -rh "^axiom " Goldbach/*.lean | wc -l` = 15；
`sed -n '644p' Goldbach/Chapter19_ZeroResidual.lean` = `axiom Vmin_31_perron_axiom :`。
§2zZU 的 11 条声明（日志 6520–6528、6531–6532）与 §2zZV 的 9 条声明
（日志 6533–6541）的 `#print axioms` 全部为 `[propext, choice, Quot.sound]`，
采集自 0 error 的 `lake build` 日志。文件长度 6540 行。

---

## §2zZV 矩形围道上的装配与围道移动（`Goldbach/PerronTypeIHorizontal.lean` 6180–6417）

### 声明

| 行号 | 声明 | `#print axioms` |
|---|---|---|
| 6189 | `rectEdgesIntegrable_mul_inv_sub` | `[propext, choice, Quot.sound]` |
| 6219 | `rectEdgesIntegrable_mul_inv_sub_two` | `[propext, choice, Quot.sound]` |
| 6251 | `rectBoundary_finset_sum_mul_inv` | `[propext, choice, Quot.sound]` |
| 6298 | `rectBoundary_princRho31_eq` | `[propext, choice, Quot.sound]` |
| 6312 | `rectBoundary_princRho031_eq` | `[propext, choice, Quot.sound]` |
| 6325 | `rectBoundary_princDbl31_eq_zero` | `[propext, choice, Quot.sound]` |
| 6352 | `rectBoundary_tildeD31_eq_two_pi_I_mul_resSumTilde31` | `[propext, choice, Quot.sound]` |
| 6405 | `rectBoundary_tildeD31_independent_of_rect` | `[propext, choice, Quot.sound]` |
| 6413 | `rectBoundary_tildeD31_sub_eq_zero_of_two_rects` | `[propext, choice, Quot.sound]` |

（两条 §2zZU(3)/(3b) 的路径参数化引理见上一节表格，它们是本节的直接前置。）

### 这一节在公理消除路线上的位置

1. **补齐了矩形一侧的装配。** §2zZU 只给出"单个极点核"的矩形留数；本节把它
   提升为 `rectBoundary_finset_sum_mul_inv`（任意有限极点集），从而得到
   `princRho31`、`princRho031` 两族 `ρ`-极点的矩形留数，以及二阶主部
   `princDbl31` 边界积分为 `0`。至此 §2zZS 圆版五项分解的每一条都有了矩形对应物。
2. **矩形版模型留数定理** `rectBoundary_tildeD31_eq_two_pi_I_mul_resSumTilde31`：
   若 `rectStrictsPoles31 a b T`（`2, 1` 与全部 `ρ, 1+ρ` 严格在矩形内），则
   `rectBoundary (fun s => D̃_{3,1}(N,s)) a b T = (2πi)·resSumTilde31 N`。
   这正是论文 Appendix B 中"沿 `□_{ε,T}` 的积分 = 2πi × 留数和"那一步。
3. **围道移动引理** `rectBoundary_tildeD31_independent_of_rect`：两个都严格包住
   同一极点集的矩形，模型边界积分相等（差值形式
   `rectBoundary_tildeD31_sub_eq_zero_of_two_rects`）。这给出论文里
   "把竖线围道推到横线矩形、再沿矩形变形"这一操作的**模型侧**版本：
   留数和只依赖极点集，不依赖矩形形状，因此变形不改变积分值。
4. **与 §2zZS(10) 的呼应。** 圆版 `circleIntegral_tildeD31_independent_of_radius`
   现在与矩形版并列：两条路线都化归到同一个 `resSumTilde31 N`，
   所以将来若要"圆 ↔ 矩形"互转，只需在两者之间再用一次
   `rectBoundary_eq_zero_off_countable`（`PerronContour.lean:174`）型的
   Cauchy–Goursat，而不必重新计算留数。

### 诚实说明

- **`rectStrictsPoles31` 仍是假设，未对任何具体矩形被证明成立。**
  `zetaZeros = zetaZerosUpTo 20` 是 `noncomputable def`
  （`Chapter18_PoleCancellation.lean:46,50`、`ZetaZeros.lean:262`），
  无法 `decide`/`norm_num` 地把"所有截断零点落在 `[a,b] × [-T,T]` 内"算成真。
  因此本节的定理目前是**条件式**的围道移动，不是无条件的等式。
- 本节本身仍是**裸模型** `D̃_{3,1}(N,s)`、不带 `Φ` 权；带 `Φ` 权的真实缺口被积函数
  `fun s => tildeD31 N s * centeredResiduePhiExt N s` 的围道移动在下一节 §2zZW 落地
  （复用仓库已有的 `centeredTildeD31_full_residue`，`PerronCenteredContour.lean:413`）。
- 未新增任何公理、未削弱或删除 `Vmin_31_perron_axiom`，也没有用
  `Vmin_31_perron_axiom` 去证本节任何一条（11 条新 `#print axioms` 均不含它）。
  Perron 表示本身（`D̃_{3,1}` 与被积函数、以及 `Φ` 截断的误差控制）仍由该公理供给，
  缺口位置不变。
- 唯一缺失的解析输入依旧是
  `∃ A : ℝ, (11 / 2 : ℝ) < A ∧ circleD31DiffPow A`。

### 工具链补充

- **`Ne` 的方向会决定 Elaborator 是否爆炸。** 需要 `−T ≠ w.im` 时写成
  `ne_of_gt hT1`（`hT1 : −T < w.im`）会得到 `w.im ≠ −T`；Lean 为了把
  `?t ≠ ?w.im` 与之匹配，会去解一个形如 `?w.im = −T` 的非模式约束，
  触发结构 eta 搜索，表现为 `set_option maxHeartbeats 2000000` 也救不回来的
  `(deterministic) timeout at isDefEq / whnf`。**先按 `ne_of_lt`/`ne_of_gt`
  把方向摆正，超时即消失。**
- **`↑(−T) ≠ -↑T`（定义相等意义下）。** `(↑(−T) : ℂ)` 归约成 `⟨−T, 0⟩`，
  而 `-↑T` 归约成 `⟨−T, −0⟩`；实数是 Cauchy 序列的商，`−0` 不定义性地等于 `0`。
  因此凡是"引理里写 `x + t * I`、使用时令 `t := −T`"的写法都会失败。
  解法是把边写成**路径参数化**（`Continuous g` + `∀ x, g x ≠ w`），
  让 `g` 由目标项反向匹配得到，而不是让 Lean 从 ℝ 层面的变量重新 Elaborate。
- `fun i s : ℂ => …` 给两个 binder 同时标注 `ℂ`；当第一个 binder 本该是 `ι` 时
  会产生隐藏 `sorry`（本仓库里体现为 `a sorry`、`linarith failed`）。
  多 binder 一定要写全 `fun (i : ι) (s : ℂ) => …`，或者干脆避开红ex 形式。
- `refine`/`exact` 里嵌套 `?_` 产生的新目标是**追加到目标表末尾**的，
  不会插在紧接其后。所以 `refine Eq.trans (foo … ?_ ?_ ?_ ?_) ?_` 之后，
  四条假设的 side goal 会跑到最后。稳妥写法：把每条假设先 `have` 出来，
  再一次性供给。
- `Continuous.inv₀` 的类型是 `(h : Continuous f) → (∀ x, f x ≠ 0) → …`，
  零点固定在 `0`；要对 `g x − w` 取逆必须先
  `(hg.sub continuous_const).inv₀ (fun x => sub_ne_zero.mpr (hne x))`。
- 项式证明里 `(…)\n  .intervalIntegrable a b` 这种**换行后以 `.` 开头**的
  续行会被解析成把 `.intervalIntegrable` 当参数传入，报
  `Function expected at …`。改用 `have hcont : Continuous (fun x => …) := …`
  再 `exact hcont.intervalIntegrable a b`。

### 不变量（本节提交前实测）

`lake build Goldbach.PerronTypeIHorizontal` 与全量 `lake build` 均通过
（`Build completed successfully (8803 jobs)`），日志 `error` = 0、`sorryAx` = 0；
`grep -rn "by sorry" Goldbach/*.lean | wc -l` = 0；
`grep -rh "^axiom " Goldbach/*.lean | wc -l` = 15；
`sed -n '644p' Goldbach/Chapter19_ZeroResidual.lean` = `axiom Vmin_31_perron_axiom :`；
`Goldbach/PerronTypeIHorizontal.lean` 内 `^axiom ` 计数 = 0、`by sorry` 计数 = 0。

---

## §2zZW 带 Φ 权的围道移动（`Goldbach/PerronTypeIHorizontal.lean` 6419–6488）

### 声明

| 行号 | 声明 | `#print axioms` |
|---|---|---|
| 6428 | `rectStrictsPoles31.elim` | `[propext, choice, Quot.sound]` |
| 6437 | `rectBoundary_tildeD31_mulPhi_eq_two_pi_I` | `[propext, choice, Quot.sound]` |
| 6448 | `rectBoundary_tildeD31_mulPhi_independent_of_rect` | `[propext, choice, Quot.sound]` |
| 6456 | `rectBoundary_tildeD31_mulPhi_sub_eq_zero_of_two_rects` | `[propext, choice, Quot.sound]` |
| 6466 | `typeI_perronRectInversion_o_independent_of_rect` | `[propext, choice, Quot.sound]` |

### 这一节在公理消除路线上的位置

1. **对象换成了缺口里真正出现的被积函数。** §2zZV(6)/(7) 处理的是裸模型
   `D̃_{3,1}(N,s)`；本节处理
   `fun s => tildeD31 N s * centeredResiduePhiExt N s`——
   即具名缺口 `typeI_perronRectInversion_o`（:778）中被 `rectBoundary` 积分的那个函数。
   `rectBoundary_tildeD31_mulPhi_eq_two_pi_I` 把它的边界积分写成
   `(2πi)·(centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N)`，
   其右端**完全不含 `(a,b,T)`**。
2. **于是围道移动成立**：只要两个矩形都严格包住同一极点集
   （`rectStrictsPoles31`），带权边界积分就相等
   （`rectBoundary_tildeD31_mulPhi_independent_of_rect`，差值形式
   `rectBoundary_tildeD31_mulPhi_sub_eq_zero_of_two_rects`）。
   这一步的数学内容全部由仓库已有的
   `centeredTildeD31_full_residue`（`PerronCenteredContour.lean:413`，
   走 `rectBoundary_eq_zero_off_countable` 的 Cauchy–Goursat 路线）承担；
   本节的贡献是把它重写成**围道无关性**这一 Appendix B.2 需要的形式。
3. **缺口本身与矩形选择无关**
   （`typeI_perronRectInversion_o_independent_of_rect`）：
   把 `V^{(3,1)}(N)` 认成矩形边界积分这条 `o(N/log N)` 断言，
   对任意两个满足 `rectStrictsPoles31` 的矩形等价。
   也就是说，`Vmin_31_perron_axiom` 剩余未证的解析输入
   不再依赖论文挑哪条横线、哪一对竖边； contour 自由度已被消除。

### 诚实说明

- 本节**没有**证明 `typeI_perronRectInversion_o` 本身，也没有削弱/使用
  `Vmin_31_perron_axiom`（15 条 `^axiom ` 计数不变，
  `Chapter19_ZeroResidual.lean:644` 原样）。得到的只是"缺口的围道无关性"，
  缺口仍然是开的：把主弧上的 `V^{(3,1)}` 认成 Perron 型围道积分
  （论文 Appendix B.1+B.3 的截断反转）仍是唯一缺失的解析输入。
- `rectStrictsPoles31 a b T` 本节仍按假设使用。
  因此 §2zZW(3) 在本节写作"条件式围道移动"。
  > **修订记录（§2zZY）**：本条第二句已失效。
  > `rectStrictsPoles31 (-1) 3 21` 是**可证的**（`rectStrictsPoles31_witness`）——
  > 只需已证的 `zeta_zeros_critical_strip` 与截断定义给出的 `|ρ.im| ≤ 20`。
  > §2zZW(2)–(5) 的无条件版本见 §2zZY(3)–(5)、(8)、(9)。
- 留数和 `centeredExplicitResidue + centeredR1 + centeredRhoResidue`
  与 §2zZV(6) 的 `resSumTilde31` 之间的关系（差 `Φ` 权与二阶层的 `Φ'` 项）
  没有在本节写成定理。

### 不变量（本节提交前实测）

`lake build Goldbach.PerronTypeIHorizontal` 通过（0 error、0 `sorryAx`）。

## §2zZX 把围道从缺口里彻底消掉（`Goldbach/PerronTypeIHorizontal.lean` 6488–6561）

### 声明

| # | 声明 | 内容 | `#print axioms` |
|---|------|------|-----------------|
| 1 | `typeI_perronRectInversion_o_eq_residueForm` | 在 `rectStrictsPoles31 a b T` 下，截断 Perron 反转缺口 ⟺ 一个不含围道积分的 `Tendsto` 断言（`V^{(3,1)}` 减三个留数和是 `o(N/log N)`） | `[propext, choice, Quot.sound]` |
| 2 | `Vmin_31_perron_of_residueFormGap` | 同一条无围道缺口 ⟹ `Vmin_31_perron_axiom` 的**结论**（`V^{(3,1)} - R₁ = o(N/log N)`） | `[pnt_effective, propext, choice, Quot.sound]` |
| 3 | `Vmin_31_target_of_residueFormGap` | 无围道缺口 + `hZ`（零点在临界带内） ⟹ Theorem 19.6 目标；注意 `hZ` 在仓库里**已是定理** `zeta_zeros_critical_strip`，故 §2zZY(7) 把它去掉 | `[pnt_effective, propext, choice, Quot.sound]` |

### 这一节在公理消除路线上的位置

1. **关键点是 §2zZW(2) 是逐 `N` 的等式，而不是渐近式。**
   `rectBoundary(tildeD31·Φ; a,b,T)/(2πi) = centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N`
   对每个 `N` 精确成立，右端不含 `(a,b,T)`。因此可以在缺口 `Tendsto` 的**被减数内部**
   直接替换（`mul_div_cancel_left₀` + `Goldbach.TypeIReduction.two_pi_I_ne_zero`），
   把整条围道搬走——不需要任何误差估计。
2. **缺口的三种代表元现在互相等价**：纸面竖线（§2yy2 的
   `typeI_Vmin_eq_paperPerron_o`）、矩形边界（§2yy 的 `typeI_perronRectInversion_o`）、
   以及本节的纯留数和形式。前两者的等价是 §2yy3(2)
   `typeI_perronRectInversion_o_iff`；后者由本节 (1) 给出。
   这意味着 Appendix B.1+B.3 的"截断 Perron 反转"已经与 contour 选择彻底解耦，
   剩下的内容只关于主弧指数和的均值。
3. **公理被替换成什么**：(2) 说明只要证明 (1) 右端那条算术断言，
   `Vmin_31_perron_axiom` 的结论就成立，而这条断言里没有 `rectBoundary`、
   没有 `∫`、没有 `Φ`，只有 `VminComp`、`centeredExplicitResidue`、`centeredR1`、
   `centeredRhoResidue` 四个算术量。这是本目标（"逐步消除"）目前推到最远的一步。

### 诚实说明

- 本节**没有**证明缺口本身，也**没有**使用/削弱/删除 `Vmin_31_perron_axiom`
  （`^axiom ` 计数仍为 15，`Chapter19_ZeroResidual.lean:644` 原样）。
  (1) 的左端仍是 §2yy 那个未证的 `noncomputable def`。
- (2)/(3) 的 `pnt_effective` 来自 §2yy 归约链（`Vmin_31_perron_of_perronRectInversion`
  本来就依赖它），不是本节新引入的假设；(1) 完全干净。
- 我没有再为"无围道缺口"造一个具名 `def`：直接写成 `Tendsto` Term，
  以免再造一个与 `typeI_perronRectInversion_o` 同义的名字。
- `rectStrictsPoles31 a b T` 在本节仍写作未 discharge 的假设，因此 (1)–(3) 是条件式陈述。
  > **修订记录（§2zZY）**：`rectStrictsPoles31` 其实可证
  > （`rectStrictsPoles31_witness`，取 `(a,b,T) = (-1,3,21)`）。
  > 本节 (1)–(3) 的无条件版本即 §2zZY(5)–(7)，且 §2zZY(7) 连
  > `hZ`（零点在临界带内）都不需要——`zeta_zeros_critical_strip` 已是定理。
- §2zZW 记录的两件事仍然开着：(i) `centeredExplicitResidue + centeredR1 + centeredRhoResidue`
  与 §2zZV(6) 的 `resSumTilde31` 的关系（差 `Φ` 权与二阶层的 `Φ'` 项）**没有**写成定理；
  (ii) 真正的解析难点没有变——`centeredR1` 与目标 `R₁` 的差已由
  `centeredR1_sub_R1_o_of_NL` 控住，所以剩余输入实质是
  "主弧上的 `V^{(3,1)}` 与显式奇点项 `centeredExplicitResidue + centeredRhoResidue`
  之和的渐近关系"，这是 RH 级别的困难，本节没有触及。
- 仍然缺失的另一个输入与围道无关：`∃ A : ℝ, (11 / 2 : ℝ) < A ∧ circleD31DiffPow A`。

### 工具链补充（本节踩到的两个坑）

- **同名 lemma 三处可见**：`two_pi_I_ne_zero` 在仓库里
  （`PerronTypeIReduction.lean:8473`，即 `Goldbach.TypeIReduction.two_pi_I_ne_zero`）
  与 Mathlib（`Complex.two_pi_I_ne_zero`）同时可见；在探针（根命名空间）里裸名会报
  `Ambiguous term`。写全名即可，不要重复定义。
- **`convert ... using 1` 在同形 `Tendsto` 上会反向匹配**：目标与假设都是
  `Tendsto (fun N => ‖…‖ / (N/logN N)) atTop (𝓝 0)` 时，`convert hg using 1`
  会产出 `⊢ (目标) ↔ (假设)` 这种荒谬同余目标。可靠做法是先自己造函数等式
  `have hfun : (fun N => …) = (fun N => …) := by funext N; rw […]`，
  再 `unfold 缺口def at hg ⊢` + `rw [hfun]`——注意 `typeI_perronRectInversion_o`
  是 `noncomputable def`，`rw` 无法直接展开它，必须 `unfold`。

### 不变量（本节提交前实测）

`lake build Goldbach.PerronTypeIHorizontal` exit 0（0 error、0 `sorryAx`）；
`lake build` 全量 exit 0，`Build completed successfully (8803 jobs)`；
`grep -rn "by sorry" Goldbach/*.lean | wc -l` = 0；
`grep -rh "^axiom " Goldbach/*.lean | wc -l` = 15；
`sed -n '644p' Goldbach/Chapter19_ZeroResidual.lean` = `axiom Vmin_31_perron_axiom :`；
模块行数 6694（`end Goldbach.TypeIReduction.T31h` 在 6563）；
新增 3 条 `#print axioms` 如上表，其中均不含 `Vmin_31_perron_axiom`
（该公理名在构建日志里只出现于模块 6601/6608 处原有的自我 `#check`/`#print`）。

## §2zZY 几何假设的落地：具体可用矩形 `(-1, 3, 21)`（`Goldbach/PerronTypeIHorizontal.lean` 6561–6669）

### 声明

| # | 声明 | 内容 | `#print axioms` |
|---|------|------|-----------------|
| 1 | `im_zetaZeros_bounded` | `ρ ∈ zetaZeros → -20 ≤ ρ.im ∧ ρ.im ≤ 20`（纯定义事实：`zetaZeros = zetaZerosUpTo zetaTruncRadius`，`zetaTruncRadius = 20`） | `[propext, choice, Quot.sound]` |
| 2 | **`rectStrictsPoles31_witness`** | `rectStrictsPoles31 (-1) 3 21` —— §2zZU(6) 的几何假设被**证明**，不再是空假设 | `[propext, choice, Quot.sound]` |
| 3 | `rectBoundary_tildeD31_mulPhi_eq_two_pi_I_witness` | 带权矩形积分在该矩形上精确等于 `(2πi)·(三个留数和)`（无条件） | `[propext, choice, Quot.sound]` |
| 4 | `rectBoundary_tildeD31_mulPhi_independent_of_rect_witness` | 该矩形 ↔ 任意满足 `rectStrictsPoles31` 的矩形（无条件的一侧） | `[propext, choice, Quot.sound]` |
| 5 | `typeI_perronRectInversion_o_eq_residueForm_witness` | 缺口的去围道等价式，**无几何假设** | `[propext, choice, Quot.sound]` |
| 6 | `Vmin_31_perron_of_residueFormGap_witness` | 纯算术缺口 ⟹ `Vmin_31_perron_axiom` 的结论（无几何假设） | `[pnt_effective, propext, choice, Quot.sound]` |
| 7 | **`Vmin_31_target_of_residueFormGap_witness`** | 纯算术缺口 ⟹ Theorem 19.6 目标；**无围道、无几何假设、无 `hZ`** | `[pnt_effective, propext, choice, Quot.sound]` |
| 8 | `rectBoundary_tildeD31_eq_two_pi_I_mul_resSumTilde31_witness` | §2zZV 的裸模型装配在该矩形上无条件可用 | `[propext, choice, Quot.sound]` |
| 9 | `typeI_perronRectInversion_o_iff_paperPerron_witness` | 矩形版缺口 ⟺ 纸面竖线版缺口（§2yy3(2) 的无条件实例） | `[pnt_effective, propext, choice, Quot.sound]` |

### 这一节在公理消除路线上的位置

1. **几何假设本来是可以证的，此前只是没人写。** `zetaZeros` 不是抽象的零点集，而是
   `zetaZerosUpTo 20`（`Chapter18_PoleCancellation.lean:46,50`）；
   `Goldbach.mem_zetaZerosUpTo`（`ZetaZeros.lean:266`）把成员条件写成
   `ρ.re ∈ Icc (-1) 2 ∧ ρ.im ∈ Icc (-20) 20`，于是高度方向自动有界；
   水平方向用**已证**的 `zeta_zeros_critical_strip`
   （`Chapter19_ZeroResidual.lean:582`，注释明确写 "formerly an axiom"）给 `0 < ρ.re < 1`。
   取 `a = -1`（严格小于 `min ρ.re = 0⁺` 与 `1 + ρ.re` 的下界）、
   `b = 3`（严格大于 `2` 与 `1 + ρ.re < 2`）、`T = 21`（严格大于 `20`）即可。
   之所以不必担心 `zetaZeros` 是 `noncomputable`：我们从不枚举它，只用成员条件。
2. **效果是把 §2zZU–§2zZX 全部实例化成无条件定理。** (3)–(5)、(8)、(9) 里
   已经没有任何围道存在性/几何侧条件；(6)/(7) 则说明公理的剩余内容
   恰好就是 (5) 右端那一条 `Tendsto`。
3. **`hZ` 不是侧条件。** §2zZX(3) 需要的 `hZ` 在仓库里是定理
   `zeta_zeros_critical_strip`，所以 (7) 是**单假设**陈述：
   唯一的剩余假设就是那条纯算术缺口。这是本目标目前把
   `Vmin_31_perron_axiom` 替换得最彻底的一步。

### 诚实说明

- **本节没有证明公理，也没有证明缺口。** `typeI_perronRectInversion_o (-1) 3 21`
  仍是开的；`Vmin_31_perron_axiom` 原样保留（15 条 `^axiom `，
  `Chapter19_ZeroResidual.lean:644` 不变），且不出现在 (1)–(9) 的
  `#print axioms` 里。(7) 只说明"若这条算术缺口成立，则 Theorem 19.6 的目标成立"。
- 具体矩形 `(-1,3,21)` 只是**存在性 witness**，与论文正文使用的
  `a = -1/2`、`b = 2 + ε`、`T = N^{4+ε}` 一类取值不同；围道无关性 (4)/(9)
  说明这种差别不影响缺口，但**没有**说明该矩形上的估计强度与论文取值相当
  ——要复刻论文的定量选取，仍需把 `T` 取成依赖 `N` 的族，那会改写
  `rectStrictsPoles31` 的谓词形状（`T` 必须与 `N` 无关才能进入 `rectBoundary`）。
- `pnt_effective` 仍是 §2yy 归约链的既有依赖，不是本节引入的。
- 前面记录的三件事依旧开着：(i) `resSumTilde31` 与带权留数和的关系未写成定理；
  (ii) `∃ A, 11/2 < A ∧ circleD31DiffPow A` 仍未提供；
  (iii) `typeI_perronRectInversion_o` 本身（Appendix B.1+B.3）仍未证。
- 顺带发现（未在本节展开）：`PerronContour.lean` §2abu–§2abx 已经有
  **矩形版**的 Perron 表示 `rectBoundary_perronWeightedDirichletKernel_eq`
  （:2437 处使用），以及单加权核的 `perronWeightedVert_tendsto_max`（:2807，
  证明 `y ≤ 1` 时为 0、`y > 1` 时趋于 `max(0,1-1/y)`）。
  > **修订记录**：本条末尾"桥梁仍缺（`T → ∞` 时限段消失）"的判断**过时**——
  > 那是 §2abx 自己的措辞，而紧随其后的 **§2abz**（`PerronContour.lean:2835+`）
  > 已经把这座桥建好了，见下一节。仍然缺的只有"算术桥"
  > （`VminComp (majorArcs N) N 3 1` 与 Dirichlet 多项式 Perron 积分的识别）。

### 工具链补充

- `rw [zetaTruncRadius] at h` 是把 `|ρ.im| ≤ zetaTruncRadius` 变成可 `linarith`
  的形式的关键（`PerronCoefficientHorizontal.lean:714` 已有同样用法）；
  注意 `zetaZeros_im_abs_le_trunc`（`PerronCoefficientKernel.lean:2960`）
  **不在** `PerronTypeIHorizontal` 的导入闭包里，直接用会 `unknown identifier`，
  改用 `Goldbach.mem_zetaZerosUpTo.mp` 自己推三行即可。
- 处理 `(1 + ρ).im` 时用
  `simpa only [Complex.add_im, Complex.one_im, zero_add] using (show (-21 : ℝ) < ρ.im by linarith)`；
  直接 `linarith` 打不过去，因为 `((1:ℂ)+ρ).im` 还没约化。

### 不变量（本节提交前实测）

`lake build Goldbach.PerronTypeIHorizontal` exit 0（0 `error:`、0 `sorryAx`）；
`lake build` 全量 exit 0，`Build completed successfully (8803 jobs)`；
全量日志中 `sorryAx` 出现 0 次（整个仓库 sorry-free）；
`grep -rn "by sorry" Goldbach/*.lean | wc -l` = 0；
`grep -rh "^axiom " Goldbach/*.lean | wc -l` = 15；
`sed -n '644p' Goldbach/Chapter19_ZeroResidual.lean` = `axiom Vmin_31_perron_axiom :`；
模块行数 6816（`end Goldbach.TypeIReduction.T31h` 在 6676）；
新增 9 条 `#print axioms` 见上表，均不含 `Vmin_31_perron_axiom`。

## §2zZZ 公理陈述的等价替换（`Goldbach/PerronTypeIHorizontal.lean` 6671–6721）

### 声明

| # | 声明 | 内容 | `#print axioms` |
|---|------|------|-----------------|
| 1 | `typeI_residueGap_iff_Vmin_31_perron_o` | 条件式：无围道算术缺口 ⟺ `Vmin_31_perron_axiom` 的结论那条 `Tendsto` | `[pnt_effective, propext, choice, Quot.sound]` |
| 2 | `typeI_residueGap_iff_Vmin_31_perron_o_witness` | 同一等价式在 `(a,b,T) = (-1,3,21)` 上，**无几何假设** | `[pnt_effective, propext, choice, Quot.sound]` |
| 3 | `typeI_residueGap_iff_paperPerron_o` | 也与论文正文的纸面竖线缺口 `typeI_Vmin_eq_paperPerron_o` 等价 | `[pnt_effective, propext, choice, Quot.sound]` |

### 这一节在公理消除路线上的位置

1. **补上反方向**：§2zZX(2) 只有 ⟸（算术缺口 ⟹ 公理结论）。
   ⟹ 方向由 §2yy 的逆定理 `perronRectInversion_of_Vmin_31_perron`（:848，
   假设是公理的**结论**那条 `Tendsto`，不是公理本身）与
   §2zZX(1) 的去围道等价式合成。至此替换是**可逆的**。
2. **三个代表元同一条断言**：(3) 把
   ①`V^{(3,1)} - (centeredExplicitResidue + centeredR1 + centeredRhoResidue) = o(N/L)`、
   ②`V^{(3,1)} - R₁ = o(N/L)`（即公理的陈述）、
   ③`typeI_Vmin_eq_paperPerron_o`（论文 Appendix B.1 的纸面竖线版本）
   三者串成等价链。也就是说 Appendix B 用哪条围道代表元只是记账方式，
   真正的数学内容已经被压缩到 (1) 左端那种"指数和 vs 显式奇点项"的算术比较。
3. **这就是本目标在当前仓库状态下能做到的"消除"上限**：
   公理没有被使用、没有被削弱，但它的**陈述**已经在仓库里有了一个
   不含围道、不含积分、不含几何侧条件的等价替身。

### 诚实说明

- 等价 ≠ 证明。(1)–(3) 两侧都是未证的；`Vmin_31_perron_axiom` 仍原样保留
  （15 条 `^axiom `，`Chapter19_ZeroResidual.lean:644` 不变），
  并且不出现在这三条的 `#print axioms` 中。
- `pnt_effective` 是 §2yy/§2ab* 归约链的既有依赖（`centeredR1_sub_R1_o_of_NL` 等），
  本节没有引入新假设。
- (2) 的"无几何假设"只针对 `rectStrictsPoles31`；(3) 里 `typeI_Vmin_eq_paperPerron_o`
  的纸面竖线代表元本身依赖 §2zz 的截断高度选取，那部分定量信息不在本节范围内。
- 本节**没有**触及真正的解析难点：(1) 左端那条算术断言等价于把主弧上的
  `V^{(3,1)}` 与显式奇点项做渐近比较，仍是 RH 级别；
  `resSumTilde31` 与带权留数和的关系、`∃ A, 11/2 < A ∧ circleD31DiffPow A`
  这两项旧欠账也依旧开着。

### 不变量（本节提交前实测）

`lake build Goldbach.PerronTypeIHorizontal` exit 0（0 `error:`、0 `sorryAx`）；
`lake build` 全量 exit 0，`Build completed successfully (8803 jobs)`；
全量日志 `sorryAx` 出现 0 次；`grep -rn "by sorry" Goldbach/*.lean | wc -l` = 0；
`grep -rh "^axiom " Goldbach/*.lean | wc -l` = 15；
`sed -n '644p' Goldbach/Chapter19_ZeroResidual.lean` = `axiom Vmin_31_perron_axiom :`；
模块行数 6872（`end Goldbach.TypeIReduction.T31h` 在 6729）。

## §2zZA 未落地：独立重推 `T → ∞` 截断 Perron 表示后发现是重复劳动

本轮按 Appendix B.1+B.2 的路线自己构造"有限 Dirichlet 多项式的截断 Perron 表示
（`T → ∞`）"，在 `/tmp/probeZA.lean` 里完整证明并通过 `#print axioms` 检验：

| 探针声明 | 内容 | `#print axioms` |
|---|------|-----------------|
| `tendsto_finset_sum_of` | 有限和与 `atTop` 极限可交换（Mathlib 无 `Filter.Tendsto.sum`，用 `Finset.induction` 自建） | `[propext, choice, Quot.sound]` |
| `tendsto_perronWeightedVert_max_div` | 单项极限写成 `max(0, 1 − n/X)` 形状 | `[propext, choice, Quot.sound]` |
| `perronWeightedDirichletVert_tendsto_sum_max` | 求和核竖线积分 `T → ∞` 趋于 `Σ_{n≤N} aₙ·max(0, 1 − n/X)` | `[propext, choice, Quot.sound]` |
| `perronWeightedDirichletFormula_of_N_le_X` | §2abx 的名 gap 在 `N ≤ X` 时被证明 | `[propext, choice, Quot.sound]` |

**没有并入仓库**，因为 `Goldbach/PerronContour.lean` 的 **§2abz**（:2835–2996）
已经把这些内容全部建好了，而且多出一件我没想到要做的事：

* `perronWeightedDirichletVert_tendsto_max`（:2863）＝ 上表第 3 行；
* `perronWeightedSumFormula_paper`（:2901）＝ 论文形状；
* `perronWeightedDirichletFormula_of_N_le_X`（:2915）＝ 上表第 4 行（**名 gap 已被消除**，
  至少在 `N ≤ X` 这个论文实际使用的 regime 里）；
* `not_perronWeightedDirichletFormula_one_two`（:2937）＝ **§2abx 的陈述在 `N > X` 时是假的**
  （`X=1, N=2, A≡1`：带符号块是 `−1`，真实围道极限是 `0`）。

结论与对路线的影响：

1. Appendix B.1+B.2 的"Perron 表示 + 围道极限"在**求和核**这一侧已经是仓库定理，
   不需要我再构造。这一点也修正了 §2zZY 里那条过时的"桥梁仍缺"记录。
2. 更重要的修正：`perronWeightedDirichletFormula` 不再是"未证的开口"，
   而是**在 `N ≤ X` 时已证、在 `N > X` 时被否证**的陈述。
   也就是说 §2abx 当初定位的这条缺口，其"论文真正要的"版本已被证明。
3. 于是 `Vmin_31_perron_axiom` 剩余的、且**目前仓库里确实还没有**的内容只剩一件事，
   §2abz 末尾自己也这么写：把主弧上的
   `VminComp (majorArcs N) N 3 1 = ∫_𝔐 F_i(N,α)·E_j(N,α)·e(−Nα) dα`
   认成某个 Dirichlet 多项式的 Perron 积分（"算术桥"）。
   下一步应当从这里入手，而不是再造围道机器。

工具链补充（本轮踩点，写下来避免以后重复劳动）：
`Filter.Tendsto.sum` 在本仓库的 Mathlib 版本里**不存在**；
`Finset.induction` 的 motive 只约化求和号、不约化 `nhds` 里的极限点，
且 `rw [Finset.sum_insert h]` 在 `fun T => …` 约束体里可能匹配不上——
先把函数等式写成 `have heq : (fun T => …) = (fun T => …)` 再 `rw [heq]`，
极限点单独 `rw [Finset.sum_insert hat]`。

---

## §2zZBB 单一具名剩余缺口 `typeI_majorArcResidueGap_o`（`Goldbach/PerronTypeIHorizontal.lean` 6729–6804）

> 编号说明：本模块 4282–4318 处已有一批早期小节占用 `§2zZA/§2zZB/§2zZC` 等编号（讲的是
> `DifferentiableOn` 形式的围道适用性数据，与本节无关）。为避免索引歧义，本阶段续编为 **§2zZBB**；
> 审计文档里紧接其后的 `§2zZA` 一节记录的是"未落地的重复劳动"，两者不是同一件事。

### 本节新增声明

| 行号 | 声明 | 依赖公理 | 作用 |
|---|---|---|---|
| 6745 | `def typeI_majorArcResidueGap_o : Prop` | `[propext, choice, Quot.sound]` | 把 §2zZX/§2zZY 的残量形式缺口**去掉全部参数**（无 `a b T`、无 `rectStrictsPoles31` 假设、无围道） |
| 6754 | `theorem typeI_majorArcResidueGap_o_iff_Vmin_31_perron_conclusion` | `[pnt_effective, propext, choice, Quot.sound]` | 该具名命题 ↔ `Vmin_31_perron_axiom` 的**结论**（双向，不经公理本身） |
| 6761 | `theorem Vmin_31_perron_of_majorArcResidueGap` | 同上 | 缺口 ⟹ 公理结论 |
| 6768 | `theorem Vmin_31_target_of_majorArcResidueGap` | 同上 | 缺口 ⟹ Theorem 19.6 目标 `V^{(3,1)}(N) = o(N/log N)`（只需 `zeta_zeros_critical_strip`，它是定理） |
| 6774 | `theorem majorArcResidueGap_of_Vmin_31_perron` | 同上 | 反向：公理结论 ⟹ 缺口（证明改名没有偷加强化/削弱） |
| 6783 | `theorem typeI_majorArcResidueGap_o_eq_spectralForm` | `[propext, choice, Quot.sound]` | 用已证的 `VminComp31_eq_spectral`（PerronTypeIReduction.lean:690）把 `VminComp` 换成 `convBox N` 上的**显式有限和**，得到一条**不含任何积分**的等价陈述 |

### 在"消除公理"路线上的位置

§2zZX 给出带参等价式，§2zZY 证明几何前提可满足（`rectStrictsPoles31 (-1) 3 21`），§2zZZ 把替换做成可逆。
本节把这四步压缩成**一个名字**：此后"还差什么"只需回答"能否证明 `typeI_majorArcResidueGap_o`"。
(6) 进一步说明剩余陈述的两侧都是可读的有限对象：左端是次弧示性函数 Fourier 系数 κ 与 Vaughan 系数的有限卷积和，
右端是 `centeredExplicitResidue + centeredR1 + centeredRhoResidue` 三个留量项。

### 诚实说明

1. 本节**没有**证明 `typeI_majorArcResidueGap_o`，也**没有**使用 `Vmin_31_perron_axiom`；
   它只是把公理的未证部分重命名为一个可直接攻击的命题。公理仍原样保留在
   `Goldbach/Chapter19_ZeroResidual.lean:644`，仍被该文件 :703 与
   `Chapter20b_TypeITargets.lean` :2483/:2664 消费。
2. 六条新声明的 `#print axioms` 里**都没有** `Vmin_31_perron_axiom`。
3. `typeI_majorArcResidueGap_o` 与公理结论的等价依赖 §2zZZ 的反向引理
   `perronRectInversion_of_Vmin_31_perron`——它吃的是公理的**结论**而非公理本身，所以没有循环论证。

### 附：全仓库 `VminComp` ↔ Perron/Dirichlet 桥的普查结论（判定 C）

为决定下一节写什么，先做了一次只读普查（Explore 代理 + 我逐条 `#check`/读源码复核）：

- **圆法侧已是等式（定理，非缺口）**：`VminComp_eq_D31Conv_sub_major`（PerronD31.lean:3135，
  把 `VminComp` 写成有限卷积和减去大弧积分，docstring 自称"isolates the entire remaining analytic gap"）、
  `F3_E1_integral01_eq_D31Conv`（:3085）、`F3_E1_full_eq_VminComp_add_major`（:3104）、
  `VminComp_sub_R1_eq`（:8254）、`VminComp_major_eq_01_sub`（:8320）、`VminComp_eq_integral_minor`（:8342）；
  谱侧 `VminComp31_eq_spectral`（PerronTypeIReduction.lean:690）、`VminComp11_eq_spectral`（:737）、
  `VminComp31_eq_grouped`（:1020）。
- **Perron/Dirichlet 侧只有 `def … : Prop` 形式的具名缺口，从未作为定理证明**：
  `typeI_perronRectInversion_o`（本模块 :778）、`typeI_Vmin_eq_paperPerron_o`（:927）、
  `typeI_Vmin_eq_arith_o`（:2178）、`convDiag_o`（PerronTypeIReduction.lean:4211）、
  `perronWeightedDirichletFormula`（PerronContour.lean:2532）等。
- **没有任何定理把 `VminComp` 等/=o 地接到 `D31`/`tildeD31` 的围道积分上**。这正是缺口所在，
  而且它**逻辑等价于公理本身**——所以它不可能被"顺手补上"，只能被证明或被公理化。
- 工程事实（本条原写"不可见"，随即在 §2zZBC 中被证伪并改正）：
  `PerronD31.lean` **在** 叶子模块的 import 链上——路径是
  `PerronTypeIHorizontal → PerronCenteredR1 → PerronD31`（见
  `Goldbach/PerronCenteredR1.lean:2`）。本节落地时的 `#check
  @Goldbach.TypeIReduction.VminComp_eq_D31Conv_sub_major` 报 unknown identifier，
  原因只是 **`PerronD31.lean` 整个文件没有 `namespace` 包裹**，
  `VminComp_eq_D31Conv_sub_major`/`D31Coeff`/`F3`/`E1` 都在根命名空间，
  裸名可直接解析（`#check @VminComp_eq_D31Conv_sub_major` 成功）。
  教训：解析失败先查限定名，不要急着下"不可见"的结构性结论。

### 工具链补充

- `rw [VminComp31_eq_spectral N]` 直接闭合 `funext N` 后的目标，无需再写 `exact Iff.rfl`
  （多写会报 "No goals to be solved"）。
- 探针里名字不带 `T31h.` 前缀也能解析（父命名空间回退），落到模块正文同样成立；
  但 `R1`/`two_pi_I_ne_zero` 这类在根命名空间有同名者的仍须限定。

### 环境事故记录（本节期间，非本任务造成）

本节 §2zZBJ(0)–(5) 写完并通过 `lake env lean` + 全量 `lake build`（exit 0，8803 jobs）之后，
`/home/zhoujifeng/code/goldbach/goldbach-ch117/` **整个目录被删除**（父目录 mtime 05:14），
而 `QINZT-mathematica-OPEN-source-/.lake/packages` 是指向
`goldbach-ch117/.lake/packages` 的符号链接，于是 lake 报
`mathlib: package directory not found`，无法再验证任何东西。
经核对后把该符号链接改指到 `goldbach-ch122/.lake/packages`（用户授权）：
`lake-manifest.json` 里 8 个 git 依赖的 rev **逐字相同**，`lean-toolchain` 同为
`leanprover/lean4:v4.33.1`，且该 mathlib 副本自带 `.lake/build` 预编译 olean，
因此重建只用了 4.5s（8803 jobs，exit 0）。
旧目标 `/home/zhoujifeng/code/goldbach/goldbach-ch117/.lake/packages` 记录在此以便回滚。
**这次事故发生在 §2zZBJ(6)–(8) 写完之后**，所以这三条是在新环境里**重新**验证的，
验证结果见上表。

### 不变量（本节落地后重新核对）

`by sorry` = 0；仓库 `^axiom ` 总数 = 15（未增未删）；
`Chapter19_ZeroResidual.lean:644` 仍是 `axiom Vmin_31_perron_axiom :`；
`lake build` 全量 8803 jobs 通过、日志中 `sorryAx` 出现 0 次；
工作区仅 `Goldbach/PerronTypeIHorizontal.lean` 与 `AUDIT_ASSUMPTIONS.md` 被修改并提交，
四个非本任务创建的未跟踪文件（`Chapter12n_VminMajor.lean.bak`、`Check.lean`、
`Goldbach/_frag2.lean`、`Goldbach/_frag_remainder.lean`）保持未跟踪、未改动；无推送。

---

## §2zZBC 具名缺口的两种等价展开：有限对角卷积 ↔ 谱和（`Goldbach/PerronTypeIHorizontal.lean` 6805–6875）

### 本节新增声明

| 行号 | 声明 | 依赖公理 | 作用 |
|---|---|---|---|
| 6819 | `theorem typeI_majorArcResidueGap_o_eq_convForm` | `[propext, choice, Quot.sound]` | 缺口 ⟺ 「`Λ₃·ρ` 的对角有限卷积和 − 大弧积分 − 残量三元组 = `o(N/log N)`」，用 PerronD31 的 `VminComp_eq_D31Conv_sub_major`（:3135）展开 |
| 6844 | `theorem Vmin_31_target_of_convGapForm` | `[pnt_effective, propext, choice, Quot.sound]` | 纯卷积和假设 ⟹ Theorem 19.6 目标 `V^{(3,1)}(N) = o(N/log N)` |
| 6859 | `theorem typeI_convForm_iff_spectralForm` | `[propext, choice, Quot.sound]` | 不经过 `VminComp` 的新等价式：PerronD31 的 Bridge 3c（卷积+大弧积分）与 PerronTypeIReduction 的谱展开（`convBox` 上 κ 有限和）对同一残量三元组的 `o(N/log N)` 偏差是**同一件事** |

### 路线位置

§2zZBB 给出名字，本节给出这个名字两侧的具体形状：
算术侧只剩 `if m + n = N` 的有限对角和（以及等价的 κ-谱和），
解析侧只剩 `∫_{majorArcs N} F₃E₁e(-Nα)` 与三个留量项。
换句话说：到这里，公理的剩余内容被压缩成
「大弧积分 + 有限对角卷积 与 留量三元组 的 `o(N/log N)` 比较」，
围道、`a b T`、`rectStrictsPoles31` 全部消失。

### 诚实说明

1. 三条声明都不使用 `Vmin_31_perron_axiom`；公理仍在 `Chapter19_ZeroResidual.lean:644` 原样保留、
   仍被 :703 与 `Chapter20b_TypeITargets.lean` :2483/:2664 消费。
2. 本节没有缩小缺口的**逻辑难度**——`typeI_majorArcResidueGap_o` 依然未证，
   它等价于公理结论（§2zZBB(2)/(5)），因此不可能被"改写"掉；
   本节只改变缺口的**可读形状**，便于后续分别攻击有限和侧与大弧侧。
3. `typeI_convForm_iff_spectralForm` 是由两条已证等式 `Iff.trans` 得到的，
   其数学内容 = 两条既有精确等式的复合，没有新解析估计；价值在于
   第一次把 PerronD31 与 PerronTypeIReduction 两条独立的 `VminComp` 展开并列成同一陈述。

### 工具链补充

- `Iff.trans` 的方向：若 `h₁ : G ↔ A`、`h₂ : G ↔ B`，则 `A ↔ B` 是
  `h₁.symm.trans h₂`，写成 `h₁.trans h₂.symm` 会在期望类型处报
  "Application type mismatch"（本轮实际踩到）。
- 根命名空间解析失败的排查顺序：① 目标文件是否有 `namespace` 包裹；
  ② 是否真在 import 传递闭包里；③ 才考虑成环。本仓库 `PerronD31.lean` 属于 ①。

### 环境事故记录（本节期间，非本任务造成）

本节 §2zZBJ(0)–(5) 写完并通过 `lake env lean` + 全量 `lake build`（exit 0，8803 jobs）之后，
`/home/zhoujifeng/code/goldbach/goldbach-ch117/` **整个目录被删除**（父目录 mtime 05:14），
而 `QINZT-mathematica-OPEN-source-/.lake/packages` 是指向
`goldbach-ch117/.lake/packages` 的符号链接，于是 lake 报
`mathlib: package directory not found`，无法再验证任何东西。
经核对后把该符号链接改指到 `goldbach-ch122/.lake/packages`（用户授权）：
`lake-manifest.json` 里 8 个 git 依赖的 rev **逐字相同**，`lean-toolchain` 同为
`leanprover/lean4:v4.33.1`，且该 mathlib 副本自带 `.lake/build` 预编译 olean，
因此重建只用了 4.5s（8803 jobs，exit 0）。
旧目标 `/home/zhoujifeng/code/goldbach/goldbach-ch117/.lake/packages` 记录在此以便回滚。
**这次事故发生在 §2zZBJ(6)–(8) 写完之后**，所以这三条是在新环境里**重新**验证的，
验证结果见上表。

### 不变量（本节落地后重新核对）

`by sorry` = 0；仓库 `^axiom ` 总数 = 15（未增未删）；
`Chapter19_ZeroResidual.lean:644` 仍是 `axiom Vmin_31_perron_axiom :`；
`lake build` 全量 8803 jobs 通过、日志中 `sorryAx` 出现 0 次；
仅 `Goldbach/PerronTypeIHorizontal.lean`（7027 行）与 `AUDIT_ASSUMPTIONS.md` 被修改；
四个非本任务创建的未跟踪文件保持未跟踪；无推送。

---

## §2zZBD 可用矩形的一族，而不是一点（`Goldbach/PerronTypeIHorizontal.lean` 6875–6947）

### 本节新增声明

| 行号 | 声明 | 依赖公理 | 作用 |
|---|---|---|---|
| 6887 | `theorem rectStrictsPoles31_of` | `[propext, choice, Quot.sound]` | 参数族充分条件 `a < 0 ∧ 2 < b ∧ 20 < T ⟹ rectStrictsPoles31 a b T`（把 §2zZY 的单点 witness 升级为一族，`T` 可任意高） |
| 6924 | `theorem rectStrictsPoles31_mono` | `[propext, choice, Quot.sound]` | 可用矩形向外单调扩张：`a' ≤ a`、`b ≤ b'`、`T ≤ T'` 保持 `rectStrictsPoles31` |
| 6941 | `theorem Vmin_31_perron_of_majorArcResidueGap_of` | `[pnt_effective, propext, choice, Quot.sound]` | 具名缺口 + 任意可用矩形 ⟹ 公理结论（不再绑定 `(-1,3,21)`） |

### 路线位置

§2zZY 只造了一对具体矩形，因此 §2zZX–§2zZBC 的等价式当时都固定在世界 `(-1,3,21)` 上。
本节把几何前提重新参数化，并把"高度 `T`"从 21 解放成任意 `> 20`。
这是 §2abz 那类 `T → ∞` 论证（有限矩形留数和 → 经典显式公式）的前提：
需要**任意高的可用矩形**以及**围道扩张时极点清单不变**这两件事，本节各自给一条。

### 遗留标记 (i) 的处置：`resSumTilde31` 与"带权留数和"其实不是同一语言

审计文档 §2zZX/§2zZY/§2zZZ 三处（12246、12324、12395 附近）留着"`resSumTilde31` 与带权留数和的关系未写成定理"。
本轮普查 + 我本人复核后，这条被**判定为配对错误，而非待补的缺口**：

- `grep -c zetaZeros Goldbach/PerronContour.lean` = **0**；`perronWeighted*` 这些名字
  **只出现在 `PerronContour.lean` 一个文件里**（`grep -rl` 验证）。
  也就是说 §2abz 的带权留数取自 **Perron 核的极点 `s = 0, -1`**（`perronWeightedKernel`, PerronContour.lean:1761），
  而 `resSumTilde31`（本模块 :5815）取的是 **ζ 零点 `zetaZeros` 与 `1 + zetaZeros` 上的留数**。
  两者不是同一个和式的两种写法，因此不存在"应当补上"的定理。
- 与 `resSumTilde31` 真正同类的对象是
  `centeredCoeffWeightedResidue_eq`（PerronCoefficientWeightedResidue.lean:160），
  但那条在叶子模块**不可见**（`#check @centeredCoeffWeightedResidue_eq` 报 unknown identifier，
  该模块位于 `PerronTypeIHorizontal` 的下游），且它带的是 κ 系数权而非 Perron 权。
- 结论：把这条从"待证缺口"清单里删掉，改为"配对错误，已结案"。
  剩余缺口仍以单一名字 `typeI_majorArcResidueGap_o`（本模块 :6745）追踪。

### 诚实说明

1. 本节三条声明都不使用 `Vmin_31_perron_axiom`；公理仍在 `Chapter19_ZeroResidual.lean:644` 原样保留。
2. `rectStrictsPoles31_of` 的 `20` 来自 `zetaTruncRadius = 20`（Chapter18_PoleCancellation.lean:46），
   不是自然常数：它记录的是"本仓库只枚举了 `|Im ρ| ≤ 20` 的零点"这一实现事实。
   将来把 `zetaTruncRadius` 提高到 `T` 时，本引理的常数要同步改。
3. 本节没有推进 `T → ∞` 本身：§2abz 的截断 Perron 公式对 `N > X` 是**被否证**的
   （`not_perronWeightedDirichletFormula_one_two`，PerronContour.lean:2937），
   所以"矩形任意高"只是必要条件，不是充分条件。

### 工具链补充

- `neg_lt_neg` 只吃严格不等式；由 `T ≤ T'` 推 `-T' < x` 须用
  `(neg_le_neg hT').trans_lt hx`（本轮实际踩到，报 "Invalid field notation / Application type mismatch"）。
- `unfold rectStrictsPoles31` 之后逐项 `rw [h2re]`（先用 `norm_num` 把 `(2 : ℂ).re = (2 : ℝ)` 提出去）
  比在 `linarith` 里直接处理复数投影可靠；泛型参数情形不能像具体 witness 那样全部 `norm_num`。

### 环境事故记录（本节期间，非本任务造成）

本节 §2zZBJ(0)–(5) 写完并通过 `lake env lean` + 全量 `lake build`（exit 0，8803 jobs）之后，
`/home/zhoujifeng/code/goldbach/goldbach-ch117/` **整个目录被删除**（父目录 mtime 05:14），
而 `QINZT-mathematica-OPEN-source-/.lake/packages` 是指向
`goldbach-ch117/.lake/packages` 的符号链接，于是 lake 报
`mathlib: package directory not found`，无法再验证任何东西。
经核对后把该符号链接改指到 `goldbach-ch122/.lake/packages`（用户授权）：
`lake-manifest.json` 里 8 个 git 依赖的 rev **逐字相同**，`lean-toolchain` 同为
`leanprover/lean4:v4.33.1`，且该 mathlib 副本自带 `.lake/build` 预编译 olean，
因此重建只用了 4.5s（8803 jobs，exit 0）。
旧目标 `/home/zhoujifeng/code/goldbach/goldbach-ch117/.lake/packages` 记录在此以便回滚。
**这次事故发生在 §2zZBJ(6)–(8) 写完之后**，所以这三条是在新环境里**重新**验证的，
验证结果见上表。

### 不变量（本节落地后重新核对）

`by sorry` = 0；仓库 `^axiom ` 总数 = 15（未增未删）；
`Chapter19_ZeroResidual.lean:644` 仍是 `axiom Vmin_31_perron_axiom :`；
`lake build` 全量 8803 jobs 通过、日志 `sorryAx` 出现 0 次；
仅 `Goldbach/PerronTypeIHorizontal.lean`（7102 行）与 `AUDIT_ASSUMPTIONS.md` 被修改；
四个非本任务创建的未跟踪文件保持未跟踪；无推送。

---

## §2zZBE 具名缺口之间的序关系（`Goldbach/PerronTypeIHorizontal.lean` 6947–6977）

### 本节新增声明

| 行号 | 声明 | 依赖公理 | 作用 |
|---|---|---|---|
| 6958 | `theorem perronRectInversion_of_majorArcResidueGap` | `[pnt_effective, propext, choice, Quot.sound]` | 主缺口 ⟹ `typeI_perronRectInversion_o a b T`（任意可用矩形，不再需要 witness） |
| 6965 | `theorem paperPerron_of_majorArcResidueGap` | 同上 | 主缺口 ⟹ `typeI_Vmin_eq_paperPerron_o` |
| 6972 | `theorem d31ArithMainTerm_o_of_majorArcResidueGap` | 同上 | 主缺口 + `typeI_Vmin_eq_arith_o` ⟹ 算术主项 `d31ArithMainTerm` 衰减 |

### 至此的完整蕴含图（全部由本仓库已证定理构成）

```
        typeI_majorArcResidueGap_o          (§2zZBB :6745, 无参、无围道)
           │  ⟺ (§2zZBB(2) :6754 / (5) :6774)
           ▼
   Vmin_31_perron_axiom 的结论  ──⟹  Vmin_31_target (Thm 19.6, zeta_zeros_critical_strip 是定理)
           │
           ├──⟹ typeI_perronRectInversion_o a b T      (§2zZBE(1), 经 rectStrictsPoles31_of/mono)
           ├──⟹ typeI_Vmin_eq_paperPerron_o            (§2zZBE(2) :6965)
           └──+ typeI_Vmin_eq_arith_o ⟹ d31ArithMainTerm = o(N/log N)   (§2zZBE(3) :6972)

  主缺口的两种有限展开（都不含围道）：
     ⟺ convBox 上 κ·Λ₃·e1Coeff 的显式有限和 − 留量三元组   (§2zZBB(6) :6783)
     ⟺ D31Coeff 对角有限卷积和 − 大弧积分 − 留量三元组      (§2zZBC(1) :6819)
```

### 诚实说明

1. 三条声明都不使用公理；蕴含图里唯一未证的节点就是顶端的
   `typeI_majorArcResidueGap_o`，其余边都是已证定理。
2. 主缺口 ⟹ 其余缺口，说明它是这些公式里**最强**的一个（最难证的一个）。
   本节**没有**证明反向边；`typeI_Vmin_eq_paperPerron_o ⟹ 主缺口` 这类边在本仓库里
   目前不存在，若将来发现，可把顶端换成更弱的公式。这一点必须写清，
   否则"证出主缺口就够了"会被误读成"主缺口是最省力的目标"。
3. §2zZBE(3) 需要**两条**假设（主缺口 + 算术缺口），因此算术主项的衰减
   并不被主缺口单独蕴含；`typeI_Vmin_eq_arith_o` 自身仍是仓库里独立悬挂的 `def : Prop`
   （本模块 :2178），两者合起来才等价于公理的全部剩余内容。

### 环境事故记录（本节期间，非本任务造成）

本节 §2zZBJ(0)–(5) 写完并通过 `lake env lean` + 全量 `lake build`（exit 0，8803 jobs）之后，
`/home/zhoujifeng/code/goldbach/goldbach-ch117/` **整个目录被删除**（父目录 mtime 05:14），
而 `QINZT-mathematica-OPEN-source-/.lake/packages` 是指向
`goldbach-ch117/.lake/packages` 的符号链接，于是 lake 报
`mathlib: package directory not found`，无法再验证任何东西。
经核对后把该符号链接改指到 `goldbach-ch122/.lake/packages`（用户授权）：
`lake-manifest.json` 里 8 个 git 依赖的 rev **逐字相同**，`lean-toolchain` 同为
`leanprover/lean4:v4.33.1`，且该 mathlib 副本自带 `.lake/build` 预编译 olean，
因此重建只用了 4.5s（8803 jobs，exit 0）。
旧目标 `/home/zhoujifeng/code/goldbach/goldbach-ch117/.lake/packages` 记录在此以便回滚。
**这次事故发生在 §2zZBJ(6)–(8) 写完之后**，所以这三条是在新环境里**重新**验证的，
验证结果见上表。

### 不变量（本节落地后重新核对）

`by sorry` = 0；`^axiom ` 总数 = 15；`Chapter19_ZeroResidual.lean:644` 仍是
`axiom Vmin_31_perron_axiom :`；全量 `lake build` 8803 jobs 通过、日志 `sorryAx` = 0；
日志里唯一 `depends on axioms: [Vmin_31_perron_axiom, …]` 的行是本模块尾部
第 7022 行的 `#print axioms Vmin_31_perron_axiom`（公理打印自身），不属于任何新证明；
仅 `Goldbach/PerronTypeIHorizontal.lean`（7135 行）与 `AUDIT_ASSUMPTIONS.md` 被修改；无推送。

---

## §2zZBF 反向边：主缺口并不比其他具名缺口更强（`Goldbach/PerronTypeIHorizontal.lean` 6977–7010）

> **本节修订 §2zZBE「诚实说明」第 2 条。** 那里写"本节没有证明反向边；
> `typeI_Vmin_eq_paperPerron_o ⟹ 主缺口` 这类边在本仓库里目前不存在"——这是错的。
> §2yy2 的 `typeI_Vmin_eq_paperPerron_iff`（本模块 :999）早就给出了
> `typeI_Vmin_eq_paperPerron_o ↔ 公理结论`，配上 §2zZBB(5) 立即得到反向边。
> 正确的结论是：主缺口与 `typeI_Vmin_eq_paperPerron_o` **等价**，不是严格更强。

### 本节新增声明

| 行号 | 声明 | 依赖公理 | 作用 |
|---|---|---|---|
| 6987 | `theorem typeI_majorArcResidueGap_o_iff_paperPerron_o` | `[pnt_effective, propext, choice, Quot.sound]` | 主缺口 ⟺ 纸面 Perron 缺口（双向，同一命题） |
| 6993 | `theorem majorArcResidueGap_of_rectInversion` | 同上 | 围道版缺口（**任意**可用矩形，不只是 witness）⟹ 主缺口 |
| 7003 | `theorem majorArcResidueGap_of_arith_o` | 同上 | 算术缺口 + `d31TruncErrSum = o` + `d31PerronEndpoint_o` ⟹ 主缺口 |

### 修正后的序关系

```
  typeI_majorArcResidueGap_o  ⟺  公理结论  ⟺  typeI_Vmin_eq_paperPerron_o
            ▲                                      ▲
            │ (任意可用矩形)                        │ (§2zZBE(1)(2))
  typeI_perronRectInversion_o a b T ───────────────┘
  typeI_Vmin_eq_arith_o + d31TruncErrSum=o + d31PerronEndpoint_o ──┘  (§2zZBF(3))
```

即：主缺口是这些公式的**等价类代表**，而不是最难的一个；
`typeI_Vmin_eq_arith_o` 单独悬挂时不能推出结论（`Vmin_31_perron_of_arith_o`, :2160
还额外要两条假设），这一点在本节 docstring 里明确记录。

### 诚实说明

1. 三条声明都不使用公理；`typeI_majorArcResidueGap_o` 本身仍未证。
2. 本节没有产生任何新的解析估计——全部边都是既有定理的复合。
   价值在于把"换成主缺口是否让目标变难"这个问题变成机器可查的答案：没有变难，
   它与仓库里已有的纸面 Perron 缺口是同一个命题。
3. 修订记录本身也是产物之一：§2zZBE 落地下来时我未去核对 :999 的等价式，
   连续两轮（§2zZBC 误判 PerronD31 不可见、§2zZBE 误判无反向边）都是同一类错误——
   **在写下"不存在"之前必须先 grep 反向定理的命名模式**（此处是 `*_of_Vmin_31_perron`
   与 `*_iff` 并存）。

### 环境事故记录（本节期间，非本任务造成）

本节 §2zZBJ(0)–(5) 写完并通过 `lake env lean` + 全量 `lake build`（exit 0，8803 jobs）之后，
`/home/zhoujifeng/code/goldbach/goldbach-ch117/` **整个目录被删除**（父目录 mtime 05:14），
而 `QINZT-mathematica-OPEN-source-/.lake/packages` 是指向
`goldbach-ch117/.lake/packages` 的符号链接，于是 lake 报
`mathlib: package directory not found`，无法再验证任何东西。
经核对后把该符号链接改指到 `goldbach-ch122/.lake/packages`（用户授权）：
`lake-manifest.json` 里 8 个 git 依赖的 rev **逐字相同**，`lean-toolchain` 同为
`leanprover/lean4:v4.33.1`，且该 mathlib 副本自带 `.lake/build` 预编译 olean，
因此重建只用了 4.5s（8803 jobs，exit 0）。
旧目标 `/home/zhoujifeng/code/goldbach/goldbach-ch117/.lake/packages` 记录在此以便回滚。
**这次事故发生在 §2zZBJ(6)–(8) 写完之后**，所以这三条是在新环境里**重新**验证的，
验证结果见上表。

### 不变量（本节落地后重新核对）

`by sorry` = 0；`^axiom ` 总数 = 15；`Chapter19_ZeroResidual.lean:644` 仍是 `axiom Vmin_31_perron_axiom :`；
全量 `lake build` 8803 jobs 通过、日志 `sorryAx` = 0（本轮探针里曾出现部分应用导致
`#print axioms` 打印出 `sorryAx` 的假信号，已按正确的三条假设重写后再未出现）；
仅 `Goldbach/PerronTypeIHorizontal.lean`（7169 行）与 `AUDIT_ASSUMPTIONS.md` 被修改；无推送。

---

## §2zZBG 幂次界靶心 ⟹ 主缺口（`Goldbach/PerronTypeIHorizontal.lean` 7008–7023）

### 本节新增声明

| 行号 | 声明 | 依赖公理 | 作用 |
|---|---|---|---|
| 7020 | `theorem majorArcResidueGap_of_exists_circleD31DiffPow` | `[pnt_effective, propext, choice, Quot.sound]` | §2zZL(2) 的唯一解析靶心（`∃ A > 11/2, circleD31DiffPow A`）⟹ 主缺口 `typeI_majorArcResidueGap_o` |

### 为什么只有一条声明

原计划本节写三条：`circleD31DiffPow` 去 `hZ` 版、存在性版、以及接到主缺口上。
前两条在 grep 后发现**仓库早已证过**：

- `Vmin_31_perron_of_circleD31DiffPow_hc` / `..._of_exists_circleD31DiffPow_hc`
  （本模块 :5089 一带，§2zZL(2)）已经消掉了 `hZ` 并给出单假设靶心；
  `hZ` 由 `zeta_zeros_critical_strip`（Chapter19_ZeroResidual.lean:582，是定理）供给这一事实，
  §2zZL 的标题就叫"极点位置假设其实是定理"。
- §2zZK(3) 的 `Vmin_31_perron_of_exists_circleD31DiffPow`（:4969）是带 `hZ` 的同形定理。

因此只保留第一条**真正新**的边。这是本会话第三次靠 grep 拦下重复劳动
（前两次：§2zZA 的 `perronWeightedDirichletFormula_of_N_le_X`、§2zZBC 的 `PerronD31` 可见性误判）。

### 本会话最终状态（§2zZBB–§2zZBH，6 次提交）

> 注：本节写于 §2zZBH 落地之前；其中「严格强于」一句已被 §2zZBH 的修订 2 作废，且 §2zZBH 补上了本节缺失的一条边：主缺口 ⟺ 定理 19.6 的目标。

已消除的内容：
1. 围道不再出现在缺口陈述里（§2zZX–§2zZBB）；
2. 几何前提 `rectStrictsPoles31` 从"疑似无实例"变成"有一族实例 + 扩张单调性"
   （§2zZZY→§2zZY、§2zZBD）；
3. 论文里的 `hZ` 侧条件是定理，不需要假设（§2zZY、§2zZL）；
4. 缺口被收成**一个无参名字** `typeI_majorArcResidueGap_o`（:6745），
   并有两条有限展开：κ-谱和（:6783）与 `D31Coeff` 对角卷积+大弧积分（:6819）；
5. 它与仓库其余具名缺口的序关系被完全查清：与 `typeI_Vmin_eq_paperPerron_o` **等价**，
   被围道版缺口与算术侧三假设**推出**（§2zZBE/§2zZBF/§2zZBG）。

仍未消除的内容（唯一）：
- `Vmin_31_perron_axiom`（Chapter19_ZeroResidual.lean:644）原样保留，仍被 :703、
  `Chapter20b_TypeITargets.lean` :2483/:2664 消费；
- 它的等价靶心是 `∃ A : ℝ, 11/2 < A ∧ circleD31DiffPow A`（本模块 :4678 定义），
  这是一条**真正的解析估计**（半径 `perronEps N / 4` 的圆周上
  `D31 N − tildeD31 N` 一致 `≤ N^(-A)`），不是可以靠改写陈述得到的小常数；
- 主缺口 ⟹ 该靶心**没有**定理支撑，即"存在好的衰减指数"严格强于公理结论的当前形式。

复现方式：`cd 仓库根目录 && HOME=$HOME ~/.elan/bin/lake build`，
尾部 `#print axioms` 逐条列出所有新声明的公理依赖，
其中不含 `Vmin_31_perron_axiom`，也不含 `sorryAx`。

### 环境事故记录（本节期间，非本任务造成）

本节 §2zZBJ(0)–(5) 写完并通过 `lake env lean` + 全量 `lake build`（exit 0，8803 jobs）之后，
`/home/zhoujifeng/code/goldbach/goldbach-ch117/` **整个目录被删除**（父目录 mtime 05:14），
而 `QINZT-mathematica-OPEN-source-/.lake/packages` 是指向
`goldbach-ch117/.lake/packages` 的符号链接，于是 lake 报
`mathlib: package directory not found`，无法再验证任何东西。
经核对后把该符号链接改指到 `goldbach-ch122/.lake/packages`（用户授权）：
`lake-manifest.json` 里 8 个 git 依赖的 rev **逐字相同**，`lean-toolchain` 同为
`leanprover/lean4:v4.33.1`，且该 mathlib 副本自带 `.lake/build` 预编译 olean，
因此重建只用了 4.5s（8803 jobs，exit 0）。
旧目标 `/home/zhoujifeng/code/goldbach/goldbach-ch117/.lake/packages` 记录在此以便回滚。
**这次事故发生在 §2zZBJ(6)–(8) 写完之后**，所以这三条是在新环境里**重新**验证的，
验证结果见上表。

### 不变量（本节落地后重新核对）

`by sorry` = 0；`^axiom ` 总数 = 15；`Chapter19_ZeroResidual.lean:644` 仍是 `axiom Vmin_31_perron_axiom :`；
全量 `lake build` 8803 jobs 通过、日志 `sorryAx` = 0；
仅 `Goldbach/PerronTypeIHorizontal.lean`（7186 行）与 `AUDIT_ASSUMPTIONS.md` 被修改；
四个非本任务创建的未跟踪文件保持未跟踪；无推送。

---

## §2zZBH 主缺口 ⟺ 定理 19.6 的目标（`Goldbach/PerronTypeIHorizontal.lean` 7024–7164）

### 声明

| 行号 | 声明 | 依赖公理 | 作用 |
|---|---|---|---|
| 7046 | `lemma o_div_of_norm_le` | `[propext, choice, Quot.sound]` | 把"逐点范数受控 + 控制量 `/(N/log N) → 0`"搬运成 `o` 陈述的公共引理（本模块十余条 `*_o_of_NL` 各自重复的 `squeeze_zero_norm'` + 分母非负 + `add_div` 三段式，这里收成一次） |
| 7061 | `lemma o_div_add` | 同上 | `o(N/log N)` 类对加法封闭 |
| 7074 | `lemma o_div_sub` | 同上 | `o(N/log N)` 类对减法封闭 |
| 7092 | `theorem residueTriple_sub_R1_o` | `[pnt_effective, propext, choice, Quot.sound]` | 整份 centered 留数清单 − `R1` = `o(N/log N)`，**无条件** |
| 7108 | `theorem residueTriple_o_of_NL` | 同上 | 留数清单本身 = `o(N/log N)`（`centeredTotalResidue_o_of_NL` 的加法顺序改写） |
| 7121 | `theorem R1_o_of_NL` | 同上 | **`R1 N = o(N/log N)`，无条件、不需要 `hZ`**（见"与 Chapter19 的对照"） |
| 7136 | `theorem typeI_majorArcResidueGap_o_iff_Vmin_31_target` | 同上 | **主缺口 ⟺ 定理 19.6 的目标**，双向，不用围道、不用 `rectStrictsPoles31`、不用公理 |
| 7159 | `theorem Vmin_31_conclusion_of_target` | 同上 | 目标 ⟹ 公理的结论，**不经过公理**（公理可消除性证书） |

### 关键观察

`centeredNonR1_residue_o_of_NL`（PerronCenteredContour.lean:178）、
`centeredR1_sub_R1_o_of_NL` / `centeredTotalResidue_o_of_NL`（PerronCenteredR1.lean:1253/1333）
三条都是**无条件**定理。所以 §2zZBB 里作为"余量"出现的留数三元组
`centeredExplicitResidue + centeredR1 + centeredRhoResidue` 本身已经是 `o(N/log N)`，
连经典奇异级数项 `R1` 也已经是 `o(N/log N)`（:7121）。

由此，§2zZBB(1) 的具名缺口
`‖VminComp (majorArcs N) N 3 1 − 留数清单‖ = o(N/log N)`
与
`‖VminComp (majorArcs N) N 3 1‖ = o(N/log N)`
是**同一个命题**（:7136），而后者正是论文 Theorem 19.6 的结论形状。

### 与 Chapter19 的对照（双向闭合）

`Goldbach/Chapter19_ZeroResidual.lean:656` 的定理 `Vmin_31_target` 就是论文 Theorem 19.6：

```
theorem Vmin_31_target (hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1)
    (hperron : Tendsto (fun N => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / (N/logN N)) atTop (𝓝 0)) :
    Tendsto (fun N => (‖VminComp (majorArcs N) N 3 1‖ : ℝ) / (N/logN N)) atTop (𝓝 0)
```

它用 `R1_target hZ` 把 `R1` 压成低阶，方向是 **公理结论 ⟹ 目标**（需要 `hZ`）。
§2zZBH(4)(5) 给出反方向 **目标 ⟹ 公理结论**，且**不需要 `hZ`**——
因为 `R1_o_of_NL`（:7121）用 centered 路线（实质依赖 `pnt_effective`）
替代了 `R1_target hZ` 的角色。这与 §2zZY/§2zZL 早已记录的
"`hZ` 是定理不是假设"一致，但这里是第一次把它落实成一条**无 `hZ` 的 `R1` 低阶估计**。

两条合起来：**`Vmin_31_perron_axiom` 的陈述与它唯一用途（定理 19.6 的目标）逻辑等价。**

### 对既有审计记录的修订

> **修订 1（针对 §2zZBE 的语气）**：§2zZBE 曾让读者以为
> "主缺口是三个具名缺口里最难的那一个"。本节的 :7136 说明主缺口**不比目标难**——
> 它与定理 19.6 要证的结论等价。缺口陈述不是绕开公理的捷径，也不可能靠再改写它绕开。

> **修订 2（针对本节之前"本会话最终状态"第 12777 行）**：原文写
> "主缺口 ⟹ 该靶心**没有**定理支撑，即'存在好的衰减指数'**严格强于**公理结论的当前形式"。
> "严格强于"是过强表述：我们只知道这条边**未证**，不知道它不成立。
> 正确说法是：`∃ A > 11/2, circleD31DiffPow A` ⟹ 主缺口（§2zZBG :7020）已证，
> 反向边既无证明也无反例，属于开放缺口。本节不改变这一状态，只补上
> 主缺口 ⟺ 定理 19.6 目标这条新边。

### 诚实说明

1. **本节没有证明 `Vmin_31_perron_axiom`**，也没有删除、削弱或绕过它；
   它在 `Chapter19_ZeroResidual.lean:644` 原样保留，仍被 :703、
   `Chapter20b_TypeITargets.lean` :2483/:2664 消费。
2. 本节的实际内容是**等价化归**：消除公理 ⟺ 独立证明 `‖VminComp (majorArcs N) N 3 1‖ = o(N/log N)`。
   仓库里 `Vmin_31_target` 的所有现存证明路线（`Vmin_31_target_of_named_gaps`、
   `Vmin_31_target_of_smooth`、`Vmin_31_target_of_prop184b` …）**都把公理结论或其等价缺口当作假设**，
   所以 :7159 目前不能被用来"就地消掉"公理，它把消公理的问题干净地归约成"证目标"。
3. `o_div_*` 三条是本模块自己的组织性引理，不涉及新数学；
   `R1_o_of_NL`、`residueTriple_*`、:7136、:7159 是新的（grep 全仓库无同名、无同陈述）。

### 工具链补充

- `(sub_add_sub_cancel)` 在本 Mathlib 版本是四变量形式 `a - b + (b - c) = a - c`，
  与直觉中的 `a - b + b = a` 不同；本节改用 `abel` 生成这些重排等式。
- `rw [h]` 会把 `h` 左端模式在**整个目标**里替换；当右端出现的符号（如 `VminComp …`）
  同时也是左端的子项时会互相污染，导致目标变成 `‖a‖ ≤ ‖a - t + t‖ + ‖t‖` 之类的乱式。
  本节的处理方式是：把等式方向写成"可约去的复合项 = 原子项"
  （`… + … = VminComp …`），再用 `convert … using 1; funext N; rw [he]`，
  使被替换的模式只出现在目标一侧。
- `squeeze_zero_norm'` 的实数版本要求先 `Real.norm_eq_abs` + `abs_of_nonneg (div_nonneg …)`
  去掉实数外层的范数，再 `div_le_div_of_nonneg_right`；分母非负用
  `eventually_ge_atTop 1` + `Real.log_nonneg`，与模块 :977 一带的既有写法一致。

### 环境事故记录（本节期间，非本任务造成）

本节 §2zZBJ(0)–(5) 写完并通过 `lake env lean` + 全量 `lake build`（exit 0，8803 jobs）之后，
`/home/zhoujifeng/code/goldbach/goldbach-ch117/` **整个目录被删除**（父目录 mtime 05:14），
而 `QINZT-mathematica-OPEN-source-/.lake/packages` 是指向
`goldbach-ch117/.lake/packages` 的符号链接，于是 lake 报
`mathlib: package directory not found`，无法再验证任何东西。
经核对后把该符号链接改指到 `goldbach-ch122/.lake/packages`（用户授权）：
`lake-manifest.json` 里 8 个 git 依赖的 rev **逐字相同**，`lean-toolchain` 同为
`leanprover/lean4:v4.33.1`，且该 mathlib 副本自带 `.lake/build` 预编译 olean，
因此重建只用了 4.5s（8803 jobs，exit 0）。
旧目标 `/home/zhoujifeng/code/goldbach/goldbach-ch117/.lake/packages` 记录在此以便回滚。
**这次事故发生在 §2zZBJ(6)–(8) 写完之后**，所以这三条是在新环境里**重新**验证的，
验证结果见上表。

### 不变量（本节落地后重新核对）

`by sorry` = 0；`^axiom ` 总数 = 15；`Chapter19_ZeroResidual.lean:644` 仍是 `axiom Vmin_31_perron_axiom :`；
全量 `lake build` 8803 jobs 通过、日志 `sorryAx` = 0；
叶子模块与全量构建的尾部 `#print axioms` 对八条新声明只打印
`[propext, choice, Quot.sound]` 或 `[pnt_effective, propext, choice, Quot.sound]`，
不含 `Vmin_31_perron_axiom`；
仅 `Goldbach/PerronTypeIHorizontal.lean`（7338 行）与 `AUDIT_ASSUMPTIONS.md` 被修改；
四个非本任务创建的未跟踪文件保持未跟踪；无推送。

---

## §2zZBI 消公理所需的幂次门槛从 `A > 11/2` 降到 `A > 5`（`Goldbach/PerronTypeIHorizontal.lean` 7167–7405）

### 声明

| 行号 | 声明 | 依赖公理 | 作用 |
|---|---|---|---|
| 7182 | `theorem pow_rate_tendsto_of_delta` | `[propext, choice, Quot.sound]` | **δ-参数化的速率引理**：把 `pow_rate_tendsto`（:3636）里 `perronEps N < 1/3` 这条粗界换成任意 `δ > 0`，指数账从 `13/3 + 7/6 = 11/2` 变成 `4 + δ + 1 + δ/2 = 5 + 3δ/2` |
| 7350 | `theorem Vmin_31_perron_of_pow_rate_of_delta` | `[pnt_effective, propext, choice, Quot.sound]` | 纸面线幂次界 `A > 5 + 3δ/2` ⟹ 公理的陈述，不引用公理 |
| 7358 | `theorem Vmin_31_perron_of_paperLineD31DiffPow_gt5` | 同上 | **纸面线版本门槛 `A > 5`**（取 `δ = min ((A-5)/3) 1`） |
| 7375 | `theorem Vmin_31_perron_of_circleD31DiffPow_of_delta` | 同上 | 圆周版本（带 δ 松弛量），仍不引用公理 |
| 7387 | `theorem Vmin_31_perron_of_exists_circleD31DiffPow_gt5` | 同上 | **靶心形式**：`∃ A, 5 < A ∧ circleD31DiffPow A` ⟹ 公理的陈述，无 `hZ`（用 `zeta_zeros_critical_strip`） |

### 为什么 `11/2` 是松弛量而不是数学常数

`11/2` 在整个归约链上只被 `pow_rate_tendsto`（:3636）消费一次，而它在那里只是
`13/3 + 7/6` 的和：`N^(4+ε)` 用 `N^(13/3)` 控（即 `ε ≤ 1/3`），
`(4N)^(1+ε/2)` 用 `(4N)^(7/6)` 控（即 `ε/2 ≤ 1/6`）。
但 `perronEps N = log log N / (log N)^(3/4)` 满足 `perronEps_tendsto_zero`
（PerronD31.lean:7401/7404），所以 `∀ δ > 0, ∀ᶠ N, perronEps N < δ`。
用参数 `δ` 取代那条 `1/3` 后，放大式的指数是
`(4 + δ) + (-A) + (1 + δ/2)`，除以 `N / logN N` 再代入 `B_N ≤ 18 N (logN N)²`
得 `≤ 1728 (logN N)³ / N^(A - (5 + 3δ/2))`，于是趋零条件是 **`A > 5 + 3δ/2`**，
对任意 `δ ∈ (0, 2]` 成立。令 `δ → 0` 得到下确界门槛 `A > 5`。

### 这条链的结构性上限（为什么不是 `A > 4`）

门槛里的 `5 = 4 + 1` 不是常数松弛量，而是两个**放大指数**之和：

- `4`：`centeredPerronErrorPaperSingle N`（PerronTypeIReduction.lean:8754）里竖线段的
  截断高度 `T = N^(4 + perronEps N)`，放大成 `‖∫‖ ≤ 2T · sup`
  （`norm_vertSeg_le_twoT_csup`，本模块 :3082）；
- `1`：`‖Φ N s‖` 在同一条线上的均匀界 `3 (4N)^(1 + perronEps N / 2) · B_N`
  （`phiExt_norm_le_paperLine`，本模块 :3061）。

所以要再往下降门槛，必须动这两处之一——把截断高度从 `N^4` 压低（代价是 B.3 的
截断误差变大），或者不用逐点上确界而用均值/`L²` 放大。**只改 `δ` 已经改不动了**：
`δ` 只吃掉 `perronEps` 那部分对数量级，吃不掉 `4` 和 `1` 这两个多项式指数。

### 诚实说明

1. **本节没有证明 `Vmin_31_perron_axiom`**，也没有删除、削弱或绕过它；
   它在 `Chapter19_ZeroResidual.lean:644` 原样保留，仍被 :703、
   `Chapter20b_TypeITargets.lean` :2483/:2664 消费。
2. 本节也没有对 `circleD31DiffPow A` / `paperLineD31DiffPow A` 给出任何 `A` 的证明
   （那是 §2zZBH 之后唯一的解析靶心）。
3. 本节的实际内容是把"要多强的圆周衰减"这个**前提削弱 `1/2`**（`5.5 → 5 + η`），
   属于 §2zZBH 记录的"等价化归已经到头"之后，仍然可做的**削弱充分条件**方向；
   与 §2zW（`A > 11/2` 的第一次量化）是同一条轴的推进。
4. 与 §2zZBH 的等价定理对照：`∃ A, 5 < A ∧ circleD31DiffPow A` **严格弱于**
   原来的 `∃ A, 11/2 < A ∧ circleD31DiffPow A`（前者的假设集包含后者），
   因此本节给出的是一条**更容易满足**的消除路线，而不是新等价类。

### 工具链补充

- `Real.rpow_le_rpow_of_exponent_le` 要求底数 `1 ≤ x`；`4 * (N : ℝ)` 这种乘积底数
  要单独证 `(1 : ℝ) ≤ 4 * (N : ℝ)`，不能从 `1 ≤ (N : ℝ)` 自动推出。
- `(4 * N : ℝ) ^ (1 + δ/2)` 拆成 `4^(1+δ/2) * N^(1+δ/2)` 用
  `Real.mul_rpow`（需要两边的非负性），再用 `4^(1+δ/2) ≤ 4^2` 收掉 δ 依赖；
  直接 `norm_num` 处理不了变指数。
- `mul3_le`（本模块私有）是把 `a ≤ b → c ≤ d → e ≤ f → 非负性 ×3 → a*c*e ≤ b*d*f`
  一次用完的包装；本仓库的放大链普遍是三项乘积，手写 `mul_le_mul_of_nonneg_*`
  嵌套容易在 `calc` 里失配。
- `div_div_eq_mul_div`、`rpow_div_aux`、`rpow_mul_aux`、`rpow_neg_div`（:3633 私有）
  是实数幂次除法账目的四个常用改写。

### 环境事故记录（本节期间，非本任务造成）

本节 §2zZBJ(0)–(5) 写完并通过 `lake env lean` + 全量 `lake build`（exit 0，8803 jobs）之后，
`/home/zhoujifeng/code/goldbach/goldbach-ch117/` **整个目录被删除**（父目录 mtime 05:14），
而 `QINZT-mathematica-OPEN-source-/.lake/packages` 是指向
`goldbach-ch117/.lake/packages` 的符号链接，于是 lake 报
`mathlib: package directory not found`，无法再验证任何东西。
经核对后把该符号链接改指到 `goldbach-ch122/.lake/packages`（用户授权）：
`lake-manifest.json` 里 8 个 git 依赖的 rev **逐字相同**，`lean-toolchain` 同为
`leanprover/lean4:v4.33.1`，且该 mathlib 副本自带 `.lake/build` 预编译 olean，
因此重建只用了 4.5s（8803 jobs，exit 0）。
旧目标 `/home/zhoujifeng/code/goldbach/goldbach-ch117/.lake/packages` 记录在此以便回滚。
**这次事故发生在 §2zZBJ(6)–(8) 写完之后**，所以这三条是在新环境里**重新**验证的，
验证结果见上表。

### 不变量（本节落地后重新核对）

`by sorry` = 0；`^axiom ` 总数 = 15（未新增、未删除）；
`Chapter19_ZeroResidual.lean:644` 仍是 `axiom Vmin_31_perron_axiom :`；
全量 `lake build` 通过（exit 0，8803 jobs）、日志 `sorryAx` = 0；
五条新声明的 `#print axioms` 只打印 `[propext, choice, Quot.sound]`
或 `[pnt_effective, propext, choice, Quot.sound]`，不含 `Vmin_31_perron_axiom`；
仅 `Goldbach/PerronTypeIHorizontal.lean`（7582 行）与 `AUDIT_ASSUMPTIONS.md` 被修改；
四个非本任务创建的未跟踪文件（`Check.lean`、`Chapter12n_VminMajor.lean.bak`、
`Goldbach/_frag2.lean`、`Goldbach/_frag_remainder.lean`）保持未跟踪；无推送。

## §2zZBJ — 主弧截断是 sub-power 的：解析门槛 `A > 5` → `A > 4`

### 本节做了什么

§2zZBI 把门槛降到 `A > 5` 之后，剩下的 `5` 被拆成 `4 + 1`：`4` 是围道高度指数，
`1` 是 `B_N = 1 + paramP N·(2/π)·(1+log(N+1))²` 里 **`paramP N` 被放成了 `≤ N`**
（来源 `2·paramP N² ≤ N`，见 `PerronTypeIHorizontal.lean:7208` 的 `hPN`）。
这一步是纯浪费：Def 7.1 取的是

```
paramP N = arcCutoff N = Real.exp ((Real.log (N : ℝ)) ^ (1/4))      -- Definitions.lean:222
```

它趋于 `∞`（`Chapter7_MajorArcs.lean` 的 `sqrt_arcCutoff_ge` 说明它无界），
但比 **任何** `N` 的幂慢。新引理 §2zZBJ(0) 把这一点写成机器可用的形式：

```
eventually_paramP_le_rpow {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ N : ℕ in atTop, paramP N ≤ (N : ℝ) ^ δ
```

证明只用 `(log N)^{1/4} = (log N)/(log N)^{3/4} ≤ δ·log N`（因 `(log N)^{3/4} → ∞`）
与 `Real.exp_le_exp`、`Real.rpow_def_of_pos`。这正是论文把 `P` 折进
`N^{ε'−ε}PL² = o(N/L²)` slack 时所依赖的那条初等事实——论文里它是显然的，
仓库里此前**没有**它的陈述。

### 新的指数账目

同一条速率链（§2zZBI 的骨架，只换掉 `hB` 一步：`18·N·log²N` → `18·N^δ·log²N`）给出

```
2·N^{4+ε}·(N^{−A}·3·(4N)^{1+ε/2}·B_N) / (N/logN)
    ≤ 1728·(log N)³ / N^{A − (4 + 5δ/2)}
```

于是消除公理所需的 sup 界指数从 `A > 5 + 3δ/2` 变成 `A > 4 + 5δ/2`，令 `δ → 0` 得 **`A > 4`**。
账目现在是：`(4+ε) + (1+ε/2) + δ − A − 1 = 4 + 3ε/2 + δ − A`，其中
`4` = 围道高度 `T = N^{4+perronEps N}`，`+1` = `‖Φ‖` 的 `(4N)^{1+ε/2}` 增长，
`−1` = 除以 `N/logN` 的归一化；`P` 的贡献已经**归零**。

### 新声明（全部在 `Goldbach/PerronTypeIHorizontal.lean`，namespace `Goldbach.TypeIReduction.T31h`）

| 行号 | 声明 | `#print axioms` |
|---|---|---|
| 7423 | `eventually_paramP_le_rpow` | `[propext, choice, Quot.sound]` |
| 7454 | `pow_rate_tendsto_of_delta_pow` | `[propext, choice, Quot.sound]` |
| 7676 | `Vmin_31_perron_of_pow_rate_of_delta_pow` | `[pnt_effective, propext, choice, Quot.sound]` |
| 7684 | `Vmin_31_perron_of_paperLineD31DiffPow_gt4` | `[pnt_effective, propext, choice, Quot.sound]` |
| 7702 | `Vmin_31_perron_of_circleD31DiffPow_of_delta_pow` | `[pnt_effective, propext, choice, Quot.sound]` |
| 7716 | `Vmin_31_perron_of_exists_circleD31DiffPow_gt4` | `[pnt_effective, propext, choice, Quot.sound]` |
| 7737 | `axiomPerronStmt_of_exists_circleD31DiffPow_gt4` | `[pnt_effective, propext, choice, Quot.sound]` |
| 7744 | `axiomPerronStmt_of_any_route_gt4` | `[pnt_effective, propext, choice, Quot.sound]` |
| 7756 | `axiomPerronStmt_of_any_route_gt4_of_any_route` | `[pnt_effective, propext, choice, Quot.sound]` |

§2zZBJ(6)(7) 把新门槛接回 §2zZN(4)（:5191）与 §2zZO(5)（:5268）的**具名 Prop** 层：
`axiomPerronStmt_of_any_route_gt4` 与旧的三线合一只差一个常数（`4` vs `11/2`）。
§2zZBJ(8) 是「旧门槛 ⟹ 新门槛」的机器可检验蕴含（只用到 `4 < 5` 与 `le_of_lt`）。

### 诚实性说明（**这一节没有证明公理，也没有删除公理**）

- `circleD31DiffPow A` / `paperLineD31DiffPow A` 本身**仍然没有任何无条件实例**：
  全仓库搜索 `theorem .*circleD31DiffPow` 只得到条件式归约（`mono`、
  `circleD31DiffPow_of_*`、`paperLineD31DiffPow_of_coeffRpowBound`），
  唯一的具名强度候选 `paperLineD31DiffPow6` 也只是另一个 `def`（:3296），不是定理。
  因此本节的价值**完全**在于「所需假设变弱了」，不在于「假设被验证了」。
- 由 `circleD31DiffPow.mono`（:4851，`A ≤ A' → cdp A' → cdp A`）：
  `∃ A, 5 < A ∧ circleD31DiffPow A` **⟹** `∃ A, 4 < A ∧ circleD31DiffPow A`（同一个 `A`）。
  反向蕴含不成立（我们没有 `A ∈ (4,5]` 的实例），所以这是**严格**放松，不是重写。
- 与 §2zZBH 的等价定理不冲突：`axiomPerronStmt_iff_paperPerron`（:5174）说的仍是
  「公理陈述 ⟺ 缺口 (A)」，`axiomPerronStmt_of_any_route`（:5268）说的是
  「三条路线的析取 ⟹ 公理陈述」（其中圆周分支当时写着 `11/2`）。本节把「任意指数」这个存在量词所需的
  **下界** 从 `11/2` 推到 `4`，只是让这条等价路线更容易被满足；
  **把缺口换名字不算进展**，本节也没有试图这样做。
- 真正的剩余数学内容仍然是同一条：证明 `D31 − tildeD31` 在 `Re = 2 + perronEps/2`
  这条线上（或绕它的圆周上）有某个负的 `N` 幂一致衰减。

### 下一步的定量目标（§2zZBK / §2zZBL）

`P` 的贡献归零之后，门槛 `4` 只来自被钉死的高度 `T = N^{4+perronEps N}`。
用已经证好的 `(c,T)`-一般式重算两侧（都以 `N/logN` 归一化、`P ≤ N^δ`）：

- **截断误差侧**（`PerronCenteredTruncation.lean:253`
  `centeredPerronPhi_truncation_endpoint_uniform`，界
  `16384·(N+1)·(4N)^c/T·(1+P(1+log(N+1))²)·log⁴N`，`2 ≤ c ≤ 3`）：
  幂次为 `1 + c − h + δ − 1 = c + δ − h`，`c = 2 + ε/2` ⟹ 需要高度指数 **`h > 2`**。
- **水平线段侧**（`PerronCenteredHorizontal.lean:841`
  `centeredHorizontal_bound_of_height_general` **已经**是高度参数化的，界形如
  `C·P·N^{1+ε/2}·log²/N^h`）：需要 **`h > 1`**。
- **留数清单侧**与高度无关（`zetaZeros := zetaZerosUpTo 20` 不依赖 `N`，
   witness `rectStrictsPoles31 (-1) 3 21` :6588）。

⟹ 若把模型侧 `centeredPerronTildePaper_R1_o`（`PerronTypeIReduction.lean:8548`）
从钉死高度 `N^{4+perronEps N}` 推广到 `N^{h+perronEps N}`，
消除公理所需的门槛可以一路降到 **`A > 2 + η`（任意 `η > 0`）**。
这是本路线目前能看到的**下限**，受截断误差（`c = 2`）限制，而不是受围道几何限制。
（对照 §2zZBI 末尾写的上限分析：那里的 `5 = 4 + 1` 已在本节把 `+1` 吃掉。）

### 工具链注记

- `div_le_div_iff` 在本 Mathlib 版本不可用（`div_le_div_iff₀` 才有）；
  单调分母用 `div_le_div_of_nonneg_left (0 ≤ a) (0 < b) (c ≤ d) : a/d ≤ a/b`（本文件 :1463 已有用例）。
- 把 `x^{1/4}` 写成 `x/x^{3/4}` 时**不要**先 `rw (Real.rpow_one _).symm`：
  它会把目标里所有 `Real.log ↑N` 都改写成 `(Real.log ↑N)^(1:ℝ)`，反而使
  `← Real.rpow_sub` 的模式失配。正确顺序是 `rw [← hsub, Real.rpow_sub hL0, Real.rpow_one]`。
- `paramP N = Real.exp ((Real.log (N:ℝ))^(1/4))` 是 `rfl`（`paramP`/`arcCutoff` 都是透明 `def`）。
- 把 §2zZBI 那种「`filter_upwards` + 大 `calc`」的证明体包进
  `have hmain : ∀ᶠ … := by` 时，整段（含 `hnonneg`）必须一起缩进两格，
  否则 `hnonneg` 会变成 `hmain` 的局部假设。

### 环境事故记录（本节期间，非本任务造成）

本节 §2zZBJ(0)–(5) 写完并通过 `lake env lean` + 全量 `lake build`（exit 0，8803 jobs）之后，
`/home/zhoujifeng/code/goldbach/goldbach-ch117/` **整个目录被删除**（父目录 mtime 05:14），
而 `QINZT-mathematica-OPEN-source-/.lake/packages` 是指向
`goldbach-ch117/.lake/packages` 的符号链接，于是 lake 报
`mathlib: package directory not found`，无法再验证任何东西。
经核对后把该符号链接改指到 `goldbach-ch122/.lake/packages`（用户授权）：
`lake-manifest.json` 里 8 个 git 依赖的 rev **逐字相同**，`lean-toolchain` 同为
`leanprover/lean4:v4.33.1`，且该 mathlib 副本自带 `.lake/build` 预编译 olean，
因此重建只用了 4.5s（8803 jobs，exit 0）。
旧目标 `/home/zhoujifeng/code/goldbach/goldbach-ch117/.lake/packages` 记录在此以便回滚。
**这次事故发生在 §2zZBJ(6)–(8) 写完之后**，所以这三条是在新环境里**重新**验证的，
验证结果见上表。

### 不变量（本节落地后重新核对）

`by sorry` = 0（`sorry` 字面出现 6 次，全在注释/文档串里，与 §2zZBI 相同）；
`^axiom ` 总数 = 15（未新增、未删除，语义公理仍为 7 条）；
`Chapter19_ZeroResidual.lean:644` 仍是 `axiom Vmin_31_perron_axiom :`；
全量 `lake build` 通过（exit 0，8803 jobs）；
九条新声明的 `#print axioms` 只打印 `[propext, choice, Quot.sound]` 或
`[pnt_effective, propext, choice, Quot.sound]`，**不含** `Vmin_31_perron_axiom`、**不含** `sorryAx`
（全量构建日志里 `sorryAx` 出现 0 次）；
仅 `Goldbach/PerronTypeIHorizontal.lean`（7582 → 7951 行）与 `AUDIT_ASSUMPTIONS.md` 被修改；
四个非本任务创建的未跟踪文件（`Check.lean`、`Chapter12n_VminMajor.lean.bak`、
`Goldbach/_frag2.lean`、`Goldbach/_frag_remainder.lean`）保持未跟踪；无推送。

---

## §2zZBK — 截断误差侧的高度参数化（`h = 4` → 任意 `h > 2`）

### 本节做了什么

§2zZBJ 之后门槛 `4` **完全**来自被钉死的围道高度 `T = N^{4+perronEps N}`：
`PerronCenteredTruncation.lean` 里带 `o`-陈述的只有高度 `= 4` 的那一条（:430/:548），
尽管它依赖的 `(c,T)`-一致界 `centeredPerronPhi_truncation_endpoint_uniform`（:253）
本来就是高度参数化的。本节把 §2zZBJ 的 sub-power 事实代进同一条算术，对**任何**固定
`h > 2` 得到截断侧的 `o(1)`，即把「高度 4」这个 pin 从 Perron 表示侧拔掉。

顺带做了一件结构性的事：`eventually_paramP_le_rpow` 的**规范证明**搬到
`Goldbach/PerronD31.lean` 末尾（根 namespace），因为
`PerronCenteredTruncation` 不能 import `PerronTypeIHorizontal`（会成环），
但能经 `PerronCenteredR1` 看到 `PerronD31`。T31h 里 §2zZBJ(0) 改成一行别名
`_root_.eventually_paramP_le_rpow hδ`（该文件净减 24 行）。
**这是去重，不是新数学。**

### 新的指数账目

以 `N/logN` 归一化、`c = 2 + perronEps N/2`、`P ≤ N^δ`（§2zZBK(0)）：

```
‖centeredPerronPhi N (2 + ε/2) (N^{h+ε}) − V31 N‖ / (N/logN)
    ≤ 2097152 · N^{2−h} · (1 + P(1+log(N+1))²) · log⁵N
    ≤ 2097152 · N^{2−h} · (10·N^δ·log²N) · log⁵N
    = 20971520 · log⁷N / N^{(h−2)/2}  =  o(1)      (任意 h > 2)
```

`h > 2` 是这条界的**真实下限**（`(N+1)·(4N)^c/T` 的幂次 `1 + c − h`，除以 `N/logN` 后剩
`c − h`，`c → 2`）。对照 §2zZBJ 的账目：那里的 `4` 就是这里取 `h = 4` 的特例。

### 新声明

| 文件 | 行号 | 声明 | `#print axioms` |
|---|---|---|---|
| `PerronD31.lean` | 8379 | `paramP_eq_exp_log_rpow` | `[propext, choice, Quot.sound]` |
| `PerronD31.lean` | 8384 | `eventually_paramP_le_rpow`（规范证明） | `[propext, choice, Quot.sound]` |
| `PerronTypeIHorizontal.lean` | 7424 | `T31h.eventually_paramP_le_rpow`（别名） | `[propext, choice, Quot.sound]` |
| `PerronCenteredTruncation.lean` | 683 | `centeredPerronPhi_truncation_endpoint_of_height_eventually` | `[propext, choice, Quot.sound]` |
| `PerronCenteredTruncation.lean` | 843 | `centeredPerronPhi_truncation_endpoint_div_NL_tendsto_of_height` | `[propext, choice, Quot.sound]` |

§2zZBJ 表的行号因上面的别名**整体前移 24 行**：`7454 → 7430`、`7676 → 7652`、
`7684 → 7660`、`7702 → 7678`、`7716 → 7692`、`7737 → 7713`、`7744 → 7720`、`7756 → 7732`。

### 诚实性说明（**这一节没有证明公理，也没有删除公理**）

- `Vmin_31_perron_axiom` 仍在 `Chapter19_ZeroResidual.lean:644` 原样声明，没有任何定理证明它。
- **本节没有降低 `A` 门槛。** 门槛仍是 §2zZBJ 的 `A > 4`，因为整条链的瓶颈在**模型侧**：
  `centeredPerronTildePaper_R1_o`（`PerronTypeIReduction.lean:8548`）与
  `centeredVertical_left_truncation_*`（`PerronCenteredContour.lean:1563`）仍钉死在高度 `4`。
  本节只是 §2zZBL 的必要前置，单独不构成门槛放松——写清楚这一点，是为了不把
  「可参数化」当成「已参数化」。
- `circleD31DiffPow A` / `paperLineD31DiffPow A` **仍然没有任何无条件实例**（§2zZBJ 的同一条说明继续有效）。
- 截断侧的 `o(1)` 是「围道矩形的上下两条水平线之外那部分」的估计，它变强不代表缺口变小；
  真正的剩余数学内容仍是 `D31 − tildeD31` 在 `Re = 2 + perronEps/2` 上的负幂一致衰减。

### 下一步（§2zZBL）

把模型侧也高度参数化：`centeredHorizontal_bound_of_height_general`
（`PerronCenteredHorizontal.lean:841`）**已经**是任意高度的（需 `h > 1`），
留数清单与高度无关（`zetaZeros = zetaZerosUpTo 20`，witness `rectStrictsPoles31 (-1) 3 21`）。
若 `centeredPerronTildePaper_R1_o` 能从 `N^{4+ε}` 推广到 `N^{h+ε}`，
则两侧对同一个 `h ∈ (2, A)` 成立 ⟹ 门槛降到 **`A > 2 + η`（任意 `η > 0`）**。

### 工具链注记

- `isLittleO_log_rpow_rpow_atTop (r : ℝ) (hs : 0 < s) : (fun x => log x ^ r) =o[atTop] fun x => x ^ s`
  配 `.tendsto_div_nhds_zero` + `.comp tendsto_natCast_atTop_atTop` 是本仓库处理
  `log^k N / N^s → 0` 的标准三件套。
- `2097152 * (l^7 / n^s) = 2097152 * l^7 / n^s` 这种纯结合律等式，
  `rw [mul_div_assoc]` 在 `convert … using 1` 生成的目标上**不收敛**；
  `simp only [div_eq_mul_inv, mul_assoc]` 可以。
- `(N : ℝ) / Real.log (N : ℝ) ≥ 0` 对**全部** `N : ℕ` 成立（`N = 0` 时 `log 0 = 0`，
  除法按 `GroupWithZero` 约定为 `0`），所以 `squeeze_zero'` 的非负假设可以用
  `Filter.Eventually.of_forall` 全局提供，不必再 filter。

### 不变量（本节落地后重新核对）

全量 `lake build` 通过（exit 0，8803 jobs）；构建日志里 `sorryAx` 出现 **0** 次；
`by sorry` = 0；`^axiom ` 总数 = 15（未新增、未删除，语义公理仍为 7 条）；
`Chapter19_ZeroResidual.lean:644` 仍是 `axiom Vmin_31_perron_axiom :`；
本节五条声明的 `#print axioms` 全部只有 `[propext, Classical.choice, Quot.sound]`，
**不含** `Vmin_31_perron_axiom`；
被修改的文件：`Goldbach/PerronD31.lean`（8369 → 8413）、
`Goldbach/PerronTypeIHorizontal.lean`（7951 → 7927）、
`Goldbach/PerronCenteredTruncation.lean`（664 → 876）、`AUDIT_ASSUMPTIONS.md`；
四个非本任务创建的未跟踪文件（`Check.lean`、`Chapter12n_VminMajor.lean.bak`、
`Goldbach/_frag2.lean`、`Goldbach/_frag_remainder.lean`）保持未跟踪。
本节提交（`52eaba3`）之后，`perron-typei-on-main` 已推到 `fork` 并开
PR **#20**（base `Qinzt-foreer/main`，11 files / +40466 / −5）；
PR 描述逐字声明「`Vmin_31_perron_axiom` 未被消除、`circleD31DiffPow` 无无条件实例、
门槛仍是 `A > 4`」。

## §2zZBL — 把「高度 = 4」从速率侧和围道两侧摘掉（`4` → 任意 `h`）

**状态**：(0)(1)(2)(3)(4) 全部落地，解析门槛从 `A > 4` 降到 **`A > 2`**
（`T31h.Vmin_31_perron_of_exists_circleD31DiffPow_gt2`，:8134）。
下面第一段写的是 (0)–(2) 当时的成绩，(3)(4) 见其后两节。

目标：§2zZBK 只把**截断误差**（ Perron 端点截断）从 `h = 4` 参数化到任意 `h > 2`，
但主链里还有三处把高度写死成 `4`：速率估计里的 `2·N^(4+ε)`、左侧竖边的
`centeredVertical_left_truncation_tendsto_div_NL`、上下横边的
`centeredHorizontal_general_{positive,negative}_tendsto_div_NL`（现 :1731/:1749）。
本节把这三处参数化。**没有**触碰任何公理，**没有**降低门槛。

### 新增声明

| 编号 | 文件:行 | 声明 | 语义 | `#print axioms` |
|---|---|---|---|---|
| (0) | `PerronTypeIHorizontal.lean:7758` | `T31h.pow_rate_tendsto_of_delta_pow_of_height` | 速率 `2·N^(h+ε)·(N^-A·3·(4N)^(1+ε/2)·(1+P·(2/π)(1+log)²))/(N/logN) → 0`，条件 `h + 5δ/2 < A` | `[propext, Classical.choice, Quot.sound]` |
| (1a) | `PerronCenteredHorizontal.lean:1446` | `centeredPerronHeight_ge_Nlog_of_height` | `N·logN N ≤ N^(h + perronEps N)`，只需 `2 ≤ h` | `[propext, Classical.choice, Quot.sound]` |
| (1b) | `PerronCenteredContour.lean:1982` | `centeredVertical_left_truncation_tendsto_div_NL_of_height` | 左竖边 `‖vertSeg(tildeD31·Φ) 0 (N^(h+ε))‖/(N/logN) → 0`，条件 `2 < h < 5` | `[pnt_effective, propext, Classical.choice, Quot.sound]` |
| (2)×8 | `PerronCenteredHorizontal.lean:2153,2187,2224,2267,2310,2346,2382,2400` | `centeredHorizontal_general_{positive,negative}_{bound,bound_div_NL,normalized}_…_of_height`、`…_tendsto_div_NL_of_height` | 上下横边四层链，全部以 `N^(h+ε)` 为高度 | 末端两条 `[pnt_effective, propext, Classical.choice, Quot.sound]` |

(1b) 的公理足迹与它的一般化对象 `centeredVertical_left_truncation_tendsto_div_NL`（:1563，`h=4`）
**逐字相同**；(2) 同理与 :1731/:1749 相同。`pnt_effective` 是既有的解析输入（来自
`tendsto_paramP_log4_div_N` 那一支），本节没有新引入任何公理。

### 演算：为什么 `4` 在这些位置是无关紧要的

* 竖边：一般高度的 `centeredVertical_left_norm_le`（`PerronCenteredContour.lean:1188`）
  的边条件只有 `N ≤ T`、`N·logN N ≤ T`、`log T ≤ 5·logN N`。取 `T = N^(h+ε)` 后
  前两条由 `2 ≤ h` 给出（`logN ≤ N` ⟹ `N·logN ≤ N² ≤ N^(h+ε)`），
  第三条等价于 `h + ε ≤ 5`，由 `h < 5` 与 `perronEps N → 0` 给出。
  得到的界 `≤ (5·centeredVerticalLeftConst/2)·paramP N·(log N)³` **完全不含 `h`**，
  所以收尾的极限步骤与高度无关。
* 横边：`centeredHorizontal_bound_of_height_general`（`PerronCenteredHorizontal.lean:841`）
  本来就把横边虚部当参数；归一化后的指数是
  `1 + ε/2 − 1 − (h + ε) = −h − ε/2 ≤ −ε/2`（只需 `h ≥ 0`），
  于是衰减由 `paramP N · N^(−ε/2) · (log N)³ ≤ exp(−¼ (log N)^(1/4) log log N)` 接管，
  与 `h` 无关。`h = 4` 只是这条链的一个取值。
* 速率侧：把 (0) 里 `N^(4+ε)` 换成 `N^(h+ε)` 后，指数表从
  `4 + 5δ/2 < A` 变成 `h + 5δ/2 < A`；`h = 4` 退回 §2zZBK 的 `A > 4`。

### 诚实说明

* **门槛没有下降**：主链的定理（`T31h.Vmin_31_perron_of_paperLineD31DiffPow_gt4` :7692、
  `axiomPerronStmt_of_any_route_gt4` :7720）仍然要求 `A > 4`，因为**模型侧**
  （`PerronTypeIReduction` 的 `paper_contour_conditions_eventually` :8330 及其
  `centeredPerronTildePaper_R1_o` :8548）与 `paperImHeight`（`T31h:1035`）仍把高度钉死为 `4`。
  本节只是把「摘掉 `4`」所需的围道引理准备好，属于**准备性重写**。
* 本节全部声明都是既有证明的**参数化**（同一批引理、同一批常数），不是新数学；
  唯一新增的推理是 `2 ≤ h` 与 `h < 5` 两个边条件的验算。
* `Vmin_31_perron_axiom` **原样保留**，未被使用也未被削弱；`circleD31DiffPow A` /
  `paperLineD31DiffPow A` 仍然没有任何无条件实例。
* 本节在 `PerronCenteredHorizontal.lean:1446` 插入了 22 行（(1a) 那条引理），
  因此该文件 :1441 之后的行号整体 **+22**；早期审计条目里引用的
  `PerronCenteredHorizontal.lean:1484/1551/1637/1709/1727` 现在是
  `:1506/1573/1659/1731/1749`，内容未变。
* 把 `centeredPerronHeight_ge_Nlog_of_height` 放在 `PerronCenteredHorizontal.lean`
  而不是 `PerronCenteredContour.lean`，是因为依赖方向是 PCC → PCH；这是位置选择，不是数学内容。

### §2zZBL(3) 模型侧参数化（`PerronTypeIReduction.lean`，14765 → 15144）

上面「诚实说明」里点名的最后两处 `4` —— 纸面模型 `Φ` 侧的
`paper_contour_conditions_eventually`（:8330）与 `centeredPerronTildePaper_R1_o`（:8548）——
本节也参数化成带 `_at` / `At` 后缀的同名副本（**原声明一字未改**，仍是 `h = 4` 的版本）：

| 行 | 声明 | 语义 |
|---|---|---|
| 14778 | `centeredPerronAltAt N h` | `centeredPerronPhi N (2+ε/2) (N^(h+ε))`：备选 Perron 积分，高度为参数 |
| 14782 | `centeredPerronPhi_R1_o_at h` | 具名缺口 Prop 的高度版本 |
| 14790 | `paper_contour_conditions_eventually_of_height` (`2 ≤ h`) | 矩形边条件：`N·logN ≤ N^(h+ε)` 由 (1a) 给出 |
| 14839/14845/14954/14995 | `paperModelVert0At` / `centeredPerronTildePaperAt` / `centeredPerronErrorPaperAt` / `centeredPerronErrorPaperSingleAt` | 模型项、误差项及其「单一积分」形状，全部按 `N^(h+ε)` 截断 |
| 14855 | `centeredPerronTildePaperAt_R1_o` (`2 < h < 5`) | 模型侧 `= o(N/logN)`；三条输入换成 (1b)、(2)、§2zZBK(2) 的 `_of_height` 版本 |
| 14963/15001 | `centeredErrorPaperVert_o_at h` / `centeredErrorPaperVertSingle_o_at h` | §2abc / §2abd 缺口的高度版本 |
| 15008/15041/15050/15057 | `centeredPerronErrorPaperAt_eq_singleAt` 及两条等价 | 两种形状在 `2 ≤ h` 下最终相等 |
| 14969 | `centeredPerronPhiAt_R1_o_of_errorPaperVert_at` (`2 < h < 5`) | 误差 `o(N/logN)` ⟹ `Φ_at =o R1` |
| 15066 | `convD31_sub_major_eq_centeredAltAt_o` (`2 < h`) | Perron 截断端点项可忽略（用 §2zZBK(2) 的 `h > 2` 版本） |
| 15091/15119 | `Vmin_31_perron_of_centeredAltAt` / `Vmin_31_of_centeredPerronPhi_R1_at` | 表示层 ⟹ 公理结论 |
| **15128** | `Vmin_31_perron_of_errorPaperVertSingle_at` (`2 < h < 5`) | **任意高度 `h` 的入口**：`centeredErrorPaperVertSingle_o_at h ⟹ 结论` |

`#print axioms`：纯不等式/表示层的条目是 `[propext, Classical.choice, Quot.sound]`；
用到 `tendsto_paramP_log4_div_N` 的（`centeredPerronTildePaperAt_R1_o`、
`Vmin_31_perron_of_errorPaperVertSingle_at`）是 `[pnt_effective, propext, Classical.choice, Quot.sound]`
—— 与它们各自 `h = 4` 的原版**逐字相同**，没有新公理，也**不含** `Vmin_31_perron_axiom`。

### §2zZBL(4) 解析门槛 `A > 4` ⟶ **`A > 2`**（`PerronTypeIHorizontal.lean`，8164 → 8395）

(0)–(3) 之后主链里再无一处把高度钉死为 `4`，于是 §2zR/§2zZBJ 的整条链可以按参数 `h` 重写：

| 行 | 声明 | 条件 | `#print axioms` |
|---|---|---|---|
| 8001 | `T31h.norm_centeredPerronErrorPaperSingle_le_of_height` | 逐点 sup 界 `δ N` | `[propext, Classical.choice, Quot.sound]` |
| 8037 | `T31h.errorPaperVertSingleAt_of_paperLineD31Diff_of_height` | ⟹ `centeredErrorPaperVertSingle_o_at h` | `[propext, Classical.choice, Quot.sound]` |
| 8059 | `T31h.Vmin_31_perron_of_paperLineD31Diff_of_height` | `2 < h < 5` | `[pnt_effective, propext, Classical.choice, Quot.sound]` |
| 8076 | `T31h.Vmin_31_perron_of_pow_rate_of_delta_pow_of_height` | `h + 5δ/2 < A` | 同上 |
| 8085 | `T31h.Vmin_31_perron_of_circleD31DiffPow_of_delta_pow_of_height` | `circleD31DiffPow A` | 同上 |
| 8099 | `T31h.Vmin_31_perron_of_paperLineD31DiffPow_gt2` | **`A > 2`**（纸面线） | 同上 |
| **8134** | `T31h.Vmin_31_perron_of_exists_circleD31DiffPow_gt2` | **`∃ A > 2, circleD31DiffPow A`** | 同上 |
| 8170/8176 | `axiomPerronStmt_of_exists_circleD31DiffPow_gt2` / `…_of_any_route_gt2` | 具名 Prop 层门槛 `4 → 2` | 同上 |
| 8188 | `axiomPerronStmt_of_any_route_gt2_of_any_route_gt4` | 旧门槛 `A > 4` 是新门槛的**特例** | 同上 |

取法（纸面线与圆周两处相同）：

```
h := min ((2 + A) / 2) 3      ⟹  2 < h ≤ 3 < 5 且 h < A
δ := min ((A − h) / 3) 1      ⟹  0 < δ ≤ 1 且 h + 5δ/2 ≤ h + 5(A−h)/6 < A
```

`h < A` 在两个分支都成立：若 `(2+A)/2 < 3` 则 `h = (2+A)/2`（即 `A < 4`，此时
`h − A = (2 − A)/2 < 0` 因 `2 < A`）；否则 `h = 3 ≤ (2+A)/2` 给出 `A ≥ 4 > 3 = h`。
竖边要求 `h < 5` 由 `h ≤ 3` 满足；模型侧要求 `2 < h < 5` 同样满足；
横边只要求 `2 ≤ h`；截断端点只要求 `h > 2`。**没有任何一侧要求 `h ≥ 4`。**

### §2zZBL(4) 的诚实说明

* 上一节「门槛没有下降」那句话对 (0)–(2) 成立，**已被 (3)+(4) 取代**：
  现在解析门槛是 `A > 2`（原先 `11/2 → 5 → 4 → 2`）。
* 下降的是**假设的强度**，不是已证的数学。仓库仍然**没有**证明
  `circleD31DiffPow A` 或 `paperLineD31DiffPow A` 对**任何** `A`（更不必说 `A > 2`）成立；
  §2abf 的普查结论未变：`D31 − tildeD31` 在纸面线上没有任何估计。
* `A > 2` 也不是「随便选的高度」：`h` 是**存在量词的选择**（由 `A` 算出来），
  而 `2` 这个数字来自围道几何的下界 `N·logN ≤ T` 与横边衰减 `2 ≤ h`，
  即 `inf_h (h + 5δ/2) = 2`。要再往下就得动 `N ≤ T` 这一侧，那是别的事。
* `Vmin_31_perron_axiom` **原样保留**（`Chapter19_ZeroResidual.lean:644`），
  (4) 的每条定理都不依赖它；`h = 4` 的旧声明全部保留未改，两条链并存。
* 本节新增的推理只有：`_of_height` 版本的调用、`min` 的两次取法与边条件验算；
  积分与围道的估计都是既有引理。

### 不变量核对（§2zZBL(3)+(4) 提交时）

全量 `lake build` 通过（exit 0，8803 jobs；新增区块内 **0 条** `warning`）；
构建日志里 `sorryAx` 出现 **0** 次；
`error:` = 0；`by sorry` = 0；`^axiom ` 总数 = 15（未新增、未删除，语义公理仍为 7 条）；
`Chapter19_ZeroResidual.lean:644` 仍是 `axiom Vmin_31_perron_axiom :`；
日志里出现 `Vmin_31_perron_axiom` 的只有两条**自我记录**（该公理的类型打印、
以及它自身的 `#print axioms`），任何新增声明的 `#print axioms` 都**不含**它；
被修改的文件：`Goldbach/PerronTypeIReduction.lean`（14765 → 15144）、
`Goldbach/PerronTypeIHorizontal.lean`（8164 → 8395）、`AUDIT_ASSUMPTIONS.md`；
四个非本任务创建的未跟踪文件保持未跟踪。

## §2zZBM —— 开始攻 `D31` 本身（第一轮：结构分解 + 必要条件的极限形式）

前 22 节（§2zZBH…§2zZBL）做的都是**削弱假设**（`11/2 → 5 → 4 → 2`）。
从本节起按 §5.2 的第 1 条路线，直接研究缺口 `D31 − tildeD31` 自身的结构。

### §2zZBM(1) 落点（`Goldbach/PerronTypeIHorizontal.lean`，namespace `…T31h`）

| 声明 | 行号 | 内容 | `#print axioms` |
|---|---|---|---|
| `tendsto_sub_atTop'` | 8209 | private：`t − b → +∞` | — |
| `D31_apply_eq` | 8214 | `D31 N s = ∑_{p ∈ D31Idx N} D31Coeff N p · (m+n)^{-s}`（`rfl` 级） | `[propext, choice, Quot.sound]` |
| `norm_tildeD31_tendsto_atImTop` | 8221 | **任意实部**的竖线上 `‖tildeD31 N (x + t·I)‖ → 0`（`t → +∞`） | 同上 |
| `norm_D31_paperLine_le_pow_add_eps_atImTop` | 8236 | 逐点缺口 ⟹ `∀ᶠ t, ‖D31 N (纸面线 t)‖ ≤ N^{-A} + ε` | 同上 |
| `eventually_norm_D31_paperLine_le_pow_of_paperLine` | 8258 | 同一结论的 `paperLineD31DiffPow A` 版本（双层 `∀ᶠ`） | 同上 |
| `D31_eq_sum_convDiag` | 8271 | `D31 N s = ∑_{2 ≤ M ≤ 2N} convDiag N M · M^{-s}`（按 `m+n` 分组） | 同上 |

数学内容（三条都是**无条件**的，没有引入任何新假设）：

1. **`D31` 是有限 Dirichlet 多项式**。(a) 把 `Chapter16_LaplaceMellin.lean:71` 的二重和
   按 `M = m+n` 分组，系数恰是既有的对角纤维 `convDiag N M`
   （`Chapter19b_V31Major.lean:291`）。归档此前只有 `V31 = ∑ κ·convDiag`（:514），
   **没有** `D31` 的 Dirichlet-多项式形式——普查 `grep -rn "convDiag N M \* "` 为 0 命中。
   支持集 `[2, 2N]` 由既有的 `convDiag_eq_zero_of_gt`（:322）/`_of_lt_two`（:358）给出。
2. **模型项沿线衰减到 0**。唯一输入是既有的 `tildeD31_norm_le_box_div_horiz`
   （`T31h:299`，`‖tildeD31 N (x+TI)‖ ≤ C_N/(|T|−26)`，来自「六个极点虚部 ≤ 26」）；
   该界此前只用于水平段的积分估计，**从未**被写成极限。(b) 是第一次。
3. **缺口的极限后果**。(c)/(d)：`(a)+(b)` 与三角不等式 ⟹ 若纸面线缺口成立，
   则**这个有限 Dirichlet 多项式本身**沿纸面线在 `Im → ∞` 时必须衰减到 `N^{-A}` 量级。

### §2zZBM(1) 的诚实说明

* **`Vmin_31_perron_axiom` 没有被消除**，仍在 `Chapter19_ZeroResidual.lean:644`；
  本节的五条声明都不依赖它（`#print axioms` 见上表），也不依赖 `sorryAx`。
* 本节**没有**削弱任何假设的门槛（仍 `A > 2`），也**没有**证明 `circleD31DiffPow`/
  `paperLineD31DiffPow` 对任何 `A` 成立——普查计数与上轮完全相同（22 / 11 条命中，
  全部形如 `(h : <缺口>) → …`）。
* 与 §2zZBH 红线 2 的相容性：本节不是「换名字」。它新增的是**结构事实**
  （Dirichlet-多项式分组 + 模型项的逐点极限），这两条都不逻辑等价于缺口本身，
  并且是下一轮（§2zZBM(2)）Bohr 均值提取的前提。
* (c)/(d) 是**必要条件**方向（缺口 ⟹ 衰减），不是充分方向；单靠它推不出公理，
  也推不出公理的否定。它的用途是把「解析缺口」翻译成「系数陈述」，
  从而可以用算术去检验。

### §2zZBM(2) 计划（下一轮，尚未开始形式化）

Bohr 均值提取：对 `σ = 2 + perronEps N/2`、`a_M := convDiag N M · M^{-σ}`、
`P(t) := ∑_M a_M e^{−it log M}`、`Q(t) := tildeD31 N (σ + it)`，

```
a_{M₀} = lim_{T→∞} (1/2T) ∫_{-T}^{T} P(t)·M₀^{it} dt            （正交性：M ≠ M₀ 项
                                                                    ≤ 2/(T·|log(M/M₀)|) → 0）
‖a_{M₀}‖ ≤ N^{-A} + lim_{T} (1/2T)∫_{-T}^{T} ‖Q(t)‖ dt           （逐点界，无需振荡）
           = N^{-A} + 0，  因为 ∫‖Q‖ ≤ 52·C_box + 2C_N·log(T−26) = o(T)      ⟸ (b)
```

⟹ **`paperLineD31DiffPow A ⟹ ∀ᶠ N, ∀ M ∈ [2,2N], ‖convDiag N M‖ ≤ N^{-A}·(2N)^{2+ε}`**。
需要的机器（仓库现状）：`intervalIntegral.integral_eq_sub_of_hasDerivAt` +
`t ↦ Complex.exp (z·t)` 的实导数、`Complex.abs_exp_ofReal_mul_I`、
`norm_cpow_eq_rpow_re_of_pos`、`tendsto_log_div_id_atTop`；
既有正交性只在 `[0,1]`（`Definitions.lean:460`），**没有** `[T,3T]` 上的均值机器。
风险：`∫_{-T}^{T} exp(z t)` 的原函数在 Lean 里要手工构造，`1/|log(M/M₀)|` 在
`M` 遍历 `[2,2N]` 时的下界 `≥ log(1+1/(2N))` 需要 `Real.log` 单调性的额外整理。

### 不变量核对（§2zZBM(1) 提交时）

全量 `lake build` 通过（exit 0，8803 jobs）；日志里 `error:` = **0**、`sorryAx` = **0**；
`by sorry` = 0；`^axiom ` 总数 = 15（语义公理仍 7 条，未增未删未改）；
`Chapter19_ZeroResidual.lean:644` 仍是 `axiom Vmin_31_perron_axiom :`；
新增 5 条声明的 `#print axioms` 全部是 `[propext, choice, Quot.sound]`，**不含**
`Vmin_31_perron_axiom`；缺口普查命中数不变（`circleD31DiffPow` 22、`paperLineD31DiffPow` 11）；
被修改文件：`Goldbach/PerronTypeIHorizontal.lean`（8395 → 8491）、`AUDIT_ASSUMPTIONS.md`；
四个非本任务创建的未跟踪文件保持未跟踪。


### §2zZBM(2)(a)(b) Bohr 均值提取的核（`PerronTypeIHorizontal.lean:8?`，已 build 通过）

新增三条无条件声明（`integral_exp_mul` 为 private）：

* `integral_exp_mul (z : ℂ) (hz : z ≠ 0) (a b : ℝ)`：`∫_a^b exp(z·t) dt = z⁻¹e^{zb} − z⁻¹e^{za}`
  （`intervalIntegral.integral_eq_sub_of_hasDerivAt` + `HasDerivAt.cexp`）。
* **`norm_mean_exp_le (ω : ℝ) (hω : ω ≠ 0) (T : ℝ) (hT : 0 < T)`：
  `‖(1/2T)·∫_{-T}^{T} e^{iωt} dt‖ ≤ 1/(T·|ω|)`**，`#print axioms` = `[propext, choice, Quot.sound]`。
* `tendsto_mean_exp_zero (ω ≠ 0)`：该均值随 `T → ∞` 趋于 `0`，同一公理集。

意义：仓库此前**只有** `[0,1]` 上的正交性（`Definitions.lean:460`），没有 `T → ∞` 的均值机器；
这条补上后，§2zZBM(2) 剩下的只是「把有限和提出积分号 + 用
`‖tildeD31‖ ≤ C/(|t|−26)` 控制模型项的均值（由 §2zZBM(1)(b) 的 `o(1)` 极限给出）+
对 `M ≠ M₀` 用 `norm_mean_exp_le`」，即可得到系数级必要条件
`‖convDiag N M₀‖ ≤ N^{-A}·(2N)^{2+perronEps N/2}`（**尚未形式化**，本节只落了核）。

诚实说明：这一节**不是**论文 Appendix B 的步骤，而是本路线自加的「缺口自检」机器；
`Vmin_31_perron_axiom` 仍未消除，缺口 Prop 仍无任何无条件实例（普查 22 / 11 未变）。

### 不变量核对（§2zZBM(2) 提交时）

`lake build` exit 0（8803 jobs）、`error:` = 0、`sorryAx` = 0、`by sorry` = 0、`^axiom ` = 15、
`Chapter19_ZeroResidual.lean:644` 未动；新增声明 `#print axioms` 均 `[propext, choice, Quot.sound]`，
不含 `Vmin_31_perron_axiom`；文件 `PerronTypeIHorizontal.lean` 8491 → 8575。


## §2zZBN —— 论文剩余义务的**无 `opaque`** 刻画（本轮，严格按论文）

### 出发点：论文 Prop 18.4b 的逐点形状在本仓库里不可证明

`§2zQ` 已证「公理陈述 ⟺ `smoothLayer_o`」，而 `smoothLayer_o` 的被积对象是
`smoothDiffCoeff N M = convDiag N M − zeroResidueCoeff N M − epsilonMPole N M`，其中
`epsilonMPole`（`Chapter18_PoleCancellation.lean:153`）由四个 **未指定**的 `opaque` 常数组成：
`zetaZeroMult`（:53）、`constC0`（:56）、`constC3`（:59）、`g0`（:62），注释明写
"the paper does not specify its value"。仓库里**没有任何**假设规定它们的取值。

后果：论文 Prop 18.4b 的逐点形状 `prop184b_smoothLayer_paper`
（`‖paperEpsilonSmooth N M‖ ≤ C·L^C·(M^{1−vkDelta c M} + |M₁(U)|·L·log(1+N/M)/(log M)²)`，
`PerronTypeIReduction.lean:10422`）对这些常数的取值敏感，因此在本仓库里**不可能被证明**——
不是「难」，是**不可证**：它断言一个具体的算术和 `convDiag` 与一个含自由常数的表达式之间的
定量抵消，而常数的值在形式化里是自由的。

### 新增声明（`PerronTypeIHorizontal.lean:8375-8520`，证书 `:9543-9549`，全部 build 通过）

| 声明 | 内容 | `#print axioms` |
|---|---|---|
| `kSumConvDiag N` | `Σ_{2−N≤j≤N} κ(N,j)·convDiag N (N+j)`（**不含任何 `opaque`**） | — |
| `kSumConvDiag_o` | `‖kSumConvDiag N‖/(N/L) → 0` | — |
| `eventually_VminComp_eq_kSumConvDiag` | `VminComp (majorArcs N) N 3 1 = kSumConvDiag N`（`N ≥ 2`） | `[propext, choice, Quot.sound]` |
| `Vmin_31_perron_iff_kSumConvDiag_o` | **公理陈述 ⟺ `kSumConvDiag_o`** | `[propext, choice, Quot.sound]` |
| `kSumConvDiag_eq_pole_add_smooth_add_R1` | `kSumConvDiag N = poleLayerSum N + Σ_j κ·smoothDiffCoeff N(N+j) + R1 N` | `[propext, choice, Quot.sound]` |
| `kSumConvDiag_o_of_smoothLayer_o` | 论文形状缺口 ⟹ 无 `opaque` 命题 | `[pnt_effective, propext, choice, Quot.sound]` |
| `smoothLayer_o_of_kSumConvDiag_o` | 无 `opaque` 命题 ⟹ 论文形状缺口 | 同上 |
| `smoothLayer_o_iff_kSumConvDiag_o` | 两者等价 | 同上 |
| `kSumConvDiag_o_of_prop184b_smoothLayer_paper` | 论文 Prop 18.4b 忠实形式 ⟹ `kSumConvDiag_o` | 同上 |

### 数学内容

1. `V31 N` 定义上就是 `VminComp (majorArcs N) N 3 1`（`Chapter16_LaplaceMellin.lean:26`），
   而 `V31_eq_sum_convDiag`（`Chapter19b_V31Major.lean:514`）给出
   `V31 N = Σ_j κ(N,j)·convDiag N (N+j)`；配合已证的 `R₁ = o(N/L)`
   （`R1_o_div_NL`，由 `R1_target_unconditional`）得到**公理陈述 ⟺ `kSumConvDiag_o`**。
   这条定理的 `#print axioms` 是 `[propext, choice, Quot.sound]`——**完全无公理**。
2. 分解恒等式（由 `Chapter19c_V31Difference.lean:47` 的 `V31_sub_R1_eq_pole_add_smooth`
   直接得到）说明四个 `opaque` 常数**只**通过 `poleLayerSum` 进入 `kSumConvDiag`；
   而 `poleLayerSum = o(N/L)` 是仓库已证定理 `hpole`（Chapter19c:833），
   `R₁ = o(N/L)` 是 `R1_o_div_NL`。于是 `smoothLayer_o ⟺ kSumConvDiag_o`，
   两个方向都只用这两个已证定理加三角不等式。
3. 于是论文路线剩下的**唯一**解析义务可以写成一句不含任何未指定常数的有限和估计：
   `Σ_{2−N≤j≤N} κ(N,j)·convDiag N (N+j) = o(N / log N)`，其中
   `convDiag N M = Σ_{(m,n)∈[1,N]², m+n=M} Λ₃(m)·ρ(n)`
   （`Chapter19b_V31Major.lean:291`、`PerronD31.lean:26/29`）。

### 诚实说明（必读）

* **`Vmin_31_perron_axiom` 没有被消除。** 它仍原样停在 `Chapter19_ZeroResidual.lean:644`。
* 本节**没有**引入任何更弱的假设，也没有把缺口改名字：`kSumConvDiag_o` 与公理陈述、
  与 `smoothLayer_o` 都**逻辑等价**。它的价值在**形状**：论文的逐点形状
  （`prop184b_smoothLayer_paper` / `smoothLayer_o`）在本仓库里含四个未指定常数因而不可证明；
  `kSumConvDiag_o` 不含它们，因此**是**一个原则上可证明的目标——要证的是论文 §18.4b +
  Lemma 18.7a 的 κ-加权和估计，且**不需要**给 `c₀, c₃, g₀` 赋值。
* 之所以「严格按论文」仍然得到这个结论：论文 [Goldbach.txt:282](file:///home/zhoujifeng/code/goldbach/Goldbach.txt#L282)
  说的是「`D_{3,1} − D̃_{3,1}` 是渐近误差系数的 Dirichlet 级数，在 k-域上由 Prop 18.4b 精确估计」。
  仓库把 Prop 18.4b 的主项常数留成 `opaque`，所以**只能**走「κ-加权和」这一条不含常数的形式，
  不能走「逐点包络」。这是形式化选择造成的，不是论文的困难。
* 上一轮 §2zZBM(1)(2)（竖线一致界 `paperLineD31DiffPow` / `circleD31DiffPow` 路线）
  **不是**论文路线，作为诊断保留，不再作为主攻方向；其普查命中数 22 / 11 未变。

### 不变量核对（§2zZBN 提交时）

`lake build` exit 0（8803 jobs）；日志 `error:` = 0（仅 `Chapter12m_FejerGcd.lean` 两条既有
namespace 重复 warning）；`sorryAx` = 0；`by sorry` = 0；`^axiom ` 总数 = 15
（语义公理仍 7 条，未增未删未改）；`Chapter19_ZeroResidual.lean:644` 仍是
`axiom Vmin_31_perron_axiom :`；新增 7 条声明的 `#print axioms` 全部**不含**
`Vmin_31_perron_axiom`（3 条纯 `[propext, choice, Quot.sound]`，4 条多 `pnt_effective`，
后者经 `hpole` → `R1_target` 继承）；被修改文件：
`Goldbach/PerronTypeIHorizontal.lean`（8575 → 8729）、`AUDIT_ASSUMPTIONS.md`、
`NOTE_handover_perron_appendixB.md`（新增 §5.3 与 §6 锚点行）；
四个非本任务创建的未跟踪文件保持未跟踪。


## §2zZBO —— `convDiag` 的 `(d,e)`-展开（论文 Lemma 14.10 的骨架作用在系数上）

### 出发点：§2zZBN 之后剩下的义务必须先知道 `convDiag` 的主项结构

§2zZBN 已证「公理陈述 ⟺ `kSumConvDiag_o`」，即
`Σ_{2−N≤j≤N} κ(N,j)·convDiag N (N+j) = o(N/log N)`。这是**无 `opaque`** 的形式，
但 `convDiag N M = Σ_{m+n=M} Λ₃(m)ρ(n)` 里的 `Λ₃` 是一个**二重除数和**，直接估它只能得到
`O(N·τ(N)/L)`（去掉 `μ` 的符号后），达不到 `o(N/L)`。论文的做法（Lemma 14.10 → Prop 18.1
→ Prop 18.4b）是先把 `Λ₃` 的前缀和写成 `Σ_{d>U} Σ_{e>V} μ(d)Λ(e)⌊X/(de)⌋`
（`Chapter14c_Lambda3Prefix.lean:172` 的 `sum_Lambda3_eq`，仓库已有），再对系数做反演。
本节把同一个骨架搬到**系数**上。

### 新增声明（`PerronTypeIHorizontal.lean:8521-8741`，证书 `:9551-9554`，全部 build 通过）

| 声明 | 内容 | `#print axioms` |
|---|---|---|
| `dvd_and_dvd_div_iff` :8545 | `d ∣ x ∧ e ∣ x/d ↔ d·e ∣ x`（`d > 0`） | — |
| `convDiag_eq_sum_fiber` :8596 | `convDiag N M = Σ_{n ∈ Icc (max 1 (M−N)) (min N (M−1))} Λ₃(M−n)·ρ(n)` | `[propext, choice, Quot.sound]` |
| **`convDiag_eq_sum_de`** :8611 | `convDiag N M = Σ_{d>U} μ(d) Σ_{e>V} Λ(e) Σ_{n, de ∣ M−n} ρ(n)` | `[propext, choice, Quot.sound]` |
| `convDiag_N_eq_sum_de` :8708 | `M = N` 特化：纤维变成 `Icc 1 (N−1)` | `[propext, choice, Quot.sound]` |
| `kSumConvDiag_eq_sum_de` :8723 | §2zZBN 的 `kSumConvDiag N` 用 `(d,e)`-展开式写出 | `[propext, choice, Quot.sound]` |

四条定理的 `#print axioms` **全部是 `[propext, choice, Quot.sound]`**——零语义公理，
不含 `Vmin_31_perron_axiom`，也不含 `pnt_effective`。

### 数学内容

1. `convDiag N M` 的定义是 `D31Idx N = Icc 1 N ×ˢ Icc 1 N` 上的对角纤维。先把它改写成
   `n`-纤维上的单和（`convDiag_eq_sum_fiber`）：`m = M − n` 必须落在 `[1,N]`，所以
   `n ∈ Icc (max 1 (M−N)) (min N (M−1))`。
2. 再用 `vaughanLambda3_eq_double_sum`（`Chapter14c_Lambda3Prefix.lean:95`，**本轮新加
   `import Goldbach.Chapter14c_Lambda3Prefix`**——它此前不在 `PerronTypeIHorizontal`
   的传递闭包里）把 `Λ₃(M−n)` 展开成 `range (M+1)²` 上的二重指示和，交换 `n` 与 `(d,e)`，
   并用 `d ∣ x ∧ e ∣ x/d ↔ d·e ∣ x` 把三个指示条件合并成一个 `d·e ∣ M−n`。
3. 于是 `convDiag_o`（`PerronTypeIReduction.lean:4211`；仓库 §2ggg/§2ak 已证
   `convDiag_o` + `v31MajorArc_o` ⟹ 公理陈述）变成一个**显式**的算术命题：
   `Σ_{d>U} μ(d) Σ_{e>V} Λ(e) · Σ_{n ≡ N (mod de)} ρ(n) = o(N/L)`，
   即「`μ(d)Λ(e)` 加权的、素数在算术级数中的加权和」。这正是论文 Lemma 14.10 的
   系数版，**不含任何 `opaque`、不含围道、不含复分析**。
4. `kSumConvDiag_eq_sum_de` 把 §2zZBN 的剩余义务原样代入，让「`κ` 加权 + `μ(d)Λ(e)` 加权
   + 素数算术级数」三层结构同时可见。

### 诚实说明（必读）

* **`Vmin_31_perron_axiom` 没有被消除**；`convDiag_o` 与 `kSumConvDiag_o` 都**没有**被证明。
* 本节**没有**引入更弱的假设：`(d,e)`-展开是**恒等式**，不是不等式，因此不构成任何意义上的
  「门槛下降」。它的作用是**把剩余义务的形状定死**——这是论文
  Lemma 14.10 → Prop 18.1 → Prop 18.4b 这条链上的第一步，也是唯一能真正证明
  `convDiag_o` 的路线的入口。
* 要从展开式推出 `convDiag_o`，仍缺两条**独立**的解析输入，都不在本轮范围内：
  (i) `Σ_{d>U} μ(d)/d = −M₁(U)` 的定量版本（`AxerM1U.lean` 已有 `M1U_tendsto_zero` /
  `M1U_exp_decay`）；(ii) 素数在算术级数中的分布（仓库里 `siegel_walfisz` 是**独立公理**）。
  绝对值估计 `Σ_{n}ρ(n)·τ_{>U}(N−n)` 只能给到 `O(N/L)`（量级正好卡住），所以
  `μ` 的符号抵消是**必需**的，不能靠丢绝对值绕过。
* §2zZBM(1)(2) 的竖线路线仍只作为诊断保留；`theorem .*circleD31DiffPow` 普查命中数 22 未变。

### 不变量核对（§2zZBO 提交时）

`lake build` exit 0（8803 jobs）；日志 `error:` = 0；`sorryAx` = 0（唯一命中是
`PerronTypeIReduction.lean:8943` 的文档串文字）；`by sorry` = 0；`^axiom ` 总数 = 15
（语义公理仍 7 条，未增未删未改）；`Chapter19_ZeroResidual.lean:644` 仍是
`axiom Vmin_31_perron_axiom :`；新增 4 条定理的 `#print axioms` 全部**不含**
`Vmin_31_perron_axiom`（且连 `pnt_effective` 都没有）；被修改文件：
`Goldbach/PerronTypeIHorizontal.lean`（8729 → 8956，新增 1 行 `import`）、
`AUDIT_ASSUMPTIONS.md`、`NOTE_handover_perron_appendixB.md`；
四个非本任务创建的未跟踪文件保持未跟踪。


## §2zZBP —— 论文 (14.13) 的卷积形式作用在系数上：对角只剩**一个** `μ`-加权和

### 出发点：§2zZBO 的 `(d,e)` 形状不是 Axer 引理能作用的形状

§2zZBO 得到 `convDiag N M = Σ_{d>U} μ(d) Σ_{e>V} Λ(e) Σ_{n, de∣M−n} ρ(n)`。这里是**两层**
算术和，`μ` 与 `Λ` 混在一起，仓库已有的 Axer 型机器（`AxerM1U.lean` 的
`M1U_tendsto_zero` :632 / `moebius_mul_sum_bound` :808 / `M1U_exp_decay` :1110）
只能作用在「`μ(d)` 乘一个只依赖 `d` 的量」这种**单层** `μ`-加权和上。
论文 Lemma 14.10 的入口正是 (14.13) 的 Dirichlet 卷积形式
`Λ₃ = μ_{>U} * Λ_{>V}^{(Λ)} * 1`，仓库已有该恒等式：
`muGtU_mul_LambdaGtV_mul_zeta_apply`（`Chapter14_Vaughan.lean:632`）。
把 `e`-层折进卷积因子 `(Λ_{>V}^{(Λ)} * 1)(m) = Σ_{e ∣ m, e > V} Λ(e)`，对角就只剩一层 `μ`。

### 新增声明（`PerronTypeIHorizontal.lean:8742-8923`，证书 `:9556`）

| 声明 | 内容 | `#print axioms` |
|---|---|---|
| `coe_muGtU` :8765 | `(muGtU N) d = if U < (d:ℝ) then μ(d) else 0`（定义展开，把 `d>U` 条件搬到 `filter`） | — |
| `sum_Icc_dvd_sub_reindex` :8771 | `n ↦ (N−n)/d` 把 `{n ∈ Icc 1 (N−1) : d ∣ N−n}` 双射到 `Icc 1 ((N−1)/d)` | — |
| `lambda3_eq_sum_range_muGtU` :8816 | `Λ₃(M−n) = Σ_{d ≤ M} μ_{>U}(d)·(Λ_{>V}*1)((M−n)/d)`（(14.13) 的逐点版） | — |
| `lambda3Cast_eq_sum_range_muGtU` :8839 | 同上乘一个 `c : ℂ` 并搬进求和号 | — |
| **`convDiag_N_eq_sum_mu_lambdaGtV`** :8858 | `convDiag N N = Σ_{d>U} μ(d) · Σ_{m ≤ (N−1)/d} (Λ_{>V}*1)(m)·ρ(N−d·m)` | `[propext, choice, Quot.sound]` |

三条私有引理只在模块内使用，未单独打印证书；主定理的证书在 `:9556`。

### 数学内容

1. `convDiag_eq_sum_fiber`（§2zZBO）给出 `M = N` 的特化
   `convDiag N N = Σ_{n ∈ Icc 1 (N−1)} Λ₃(N−n)·ρ(n)`。
2. `muGtU_mul_LambdaGtV_mul_zeta_apply` + `Nat.sum_divisorsAntidiagonal` +
   `Nat.filter_dvd_eq_divisors` 把 `Λ₃(N−n)` 写成 `Σ_{d ∣ N−n} μ_{>U}(d)·(Λ_{>V}*1)((N−n)/d)`，
   再把除数条件改成 `range (N+1)` 上的指示和（`d ∣ N−n ⟹ d ≤ N−n ≤ N−1 < N+1`）。
3. 交换 `n` 与 `d`，用 `coe_muGtU` 把 `d > U` 的条件从 `muGtU` 内部搬到外层的 `filter`，
   得到 `Σ_{d>U} μ(d) · (Σ_n …)`。
4. `sum_Icc_dvd_sub_reindex` 是关键的换元：`d ∣ N−n` 时 `N−n = d·m`，于是内层和
   `Σ_{n ∈ Icc 1 (N−1), d ∣ N−n} (Λ_{>V}*1)((N−n)/d)·ρ(n)`
   `= Σ_{m ∈ Icc 1 ((N−1)/d)} (Λ_{>V}*1)(m)·ρ(N−d·m)`。
   这一步把「同余条件」彻底变成了「一个上界为 `(N−1)/d` 的普通和」——论文
   `Σ_{m ≤ N/(de)}` 的形状（Goldbach.txt:1800 的 `F₃(α) = Σ_{d>U} μ(d) Σ_{e>V} Λ(e) Σ_{m ≤ N/(de)} e(de·m·α)`）
   在系数侧的对应物。
5. 于是剩余义务 `convDiag_o`（`PerronTypeIReduction.lean:4211`）现在是**单变量**的
   `μ`-加权和：`G_N(d) := Σ_{m ≤ (N−1)/d} (Λ_{>V}*1)(m)·ρ(N−d·m)`，
   `convDiag N N = Σ_{d>U} μ(d)·G_N(d)`。Abel 化只需要 `G_N` 的（近似）单调性/有界变差，
   而 `M₁(U)` 的衰减（`M1U_exp_decay`）只需作用在**一条**轴上。

### 诚实说明（必读）

* **`Vmin_31_perron_axiom` 没有被消除**；`convDiag_o`、`kSumConvDiag_o`、`v31MajorArc_o`
  都**没有**被证明。七条语义公理原样保留（`^axiom ` 计数见下方不变量核对）。
* 本节**不是**门槛下降：全部结论是**恒等式**，没有任何不等式被证出来。§2zZBO 与 §2zZBP 是
  同一事实的两种写法，**不构成两次独立进展**；写出来只是为了把「还需要什么解析输入」
  定位到单条 `μ`-轴上。按仓库红线，这类改名/换形**不算消除**。
* 从 §2zZBP 到 `convDiag_o` 还缺的东西（本轮**没有**触碰）：
  (i) `G_N(d)` 的有界变差/近似单调性——`ρ(N−d·m) = log(N/(N−dm))/log N` 关于 `d` **不单调**，
  这是真正的技术障碍；
  (ii) `(Λ_{>V}*1)(m) = Σ_{e ∣ m, e > V} Λ(e)` 的均值（Mertens 第二定理 + Axer），
  仓库已有其精确骨架 `sum_Lambda3_eq_factorial`（`Chapter14c_Lambda3Prefix.lean:353`），
  但**未**证论文 (14.12) 的定量界 `−M₁(U)·X·log X + O(X)`；
  (iii) `siegel_walfisz`（独立公理）只覆盖 `q ≤ (log N)^{2A}`，远小于这里需要的
  `q ~ U·V = P = e^{L^{1/4}}`，所以**不能**直接替代论文的 t-domain 路线。
* §2zZBM(1)(2) 的竖线路线仍只作为诊断保留。

### 不变量核对（§2zZBP 提交时）

`lake build` exit 0（8803 jobs）；日志 `error:` = 0；`sorryAx` = 0；`by sorry` = 0
（`Goldbach/*.lean` + 根目录 `*.lean` 全库普查）；`^axiom ` 总数 = 15（语义公理仍 7 条：
`Chapter19_ZeroResidual` 2、`Chapter20b_TypeITargets` 2、`Chapter9a_VKUniform` 1、
`Literature` 2、`PerronTypeIReduction` 8 条声明行——未增未删未改）；
`Chapter19_ZeroResidual.lean:644` 仍是 `axiom Vmin_31_perron_axiom :`；
build 日志里含 `Vmin_31_perron_axiom` 的行只有 2 条，都是它自身的
`#print axioms` 回显（`:8960/:8967`），**没有任何新增声明依赖它**；
`convDiag_N_eq_sum_mu_lambdaGtV` 的证书在日志 `:9556`，为
`[propext, choice, Quot.sound]`（零语义公理）；被修改文件：
`Goldbach/PerronTypeIHorizontal.lean`（9140 → 9287，含 §2zBQ）、`AUDIT_ASSUMPTIONS.md`、
`NOTE_handover_perron_appendixB.md`；四个非本任务创建的未跟踪文件
（`Check.lean`、`Chapter12n_VminMajor.lean.bak`、`Goldbach/_frag2.lean`、
`Goldbach/_frag_remainder.lean`）保持未跟踪；本轮的临时验证文件
`ZzbpCheck.lean` 已删除。


## §2zBQ —— 论文 Remark 14.10a 的机制：`μ`-尾地板和的**显式不等式**（本轮，第一条不等式）

### 出发点：`μ`-尾有两条路，Abel 那条被 §2zZBP 的障碍 (i) 卡住

§2zZBP 把剩余义务定位成单个 `μ`-加权和 `convDiag N N = Σ_{d>U} μ(d)·G_N(d)`，并列出了三个
障碍，其中 (i) 是 `G_N(d)` 关于 `d` **不单调**，因此 `AxerM1U.lean` 的部分求和
（`axer_tail_abel_Ioc`：Abel/有界变差路线）**不能**直接作用。论文对 `μ`-尾其实还有第二条
完全独立的路——**Remark 14.10a 的零均值机制**：Möbius 反演给出精确的
`Σ_{d≤Y} μ(d)⌊Y/d⌋ = 1`（仓库已有 `axer_sum_moebius_floor_eq_one`，`AxerM1U.lean:91`），
于是「尾」= `1 −`「头」，而「头」正是 `Y·M₁(U)`，余项只由 `U` 控制、**与 `Y` 无关**。
这条路不需要任何单调性，所以它不受障碍 (i) 影响。

### 新增声明（`PerronTypeIHorizontal.lean:8924-9064`，证书 `:9558-9560`）

| 声明 | 内容 | `#print axioms` |
|---|---|---|
| `muFloorTail` (def) :8954 | `Σ_{⌈√P⌉<d≤N} μ(d)⌊N/d⌋`——Remark 14.10a 的作用对象 | — |
| `mu_floor_head_mul`（私有）:8959 | `Y·M₁(U) = Σ_{d≤U} μ(d)·(Y/d)` | — |
| `floor_sub_div_eq_neg_frac`（私有）:8975 | `⌊Y/d⌋ − Y/d = −{Y/d}` | — |
| **`mu_floor_tail_eq`** :8981 | `Σ_{U<d≤Y} μ(d)⌊Y/d⌋ = 1 − Y·M₁(U) + Σ_{d≤U} μ(d)·{Y/d}` | `[propext, choice, Quot.sound]` |
| **`mu_floor_tail_bound`** :9015 | **`∣Σ_{U<d≤Y} μ(d)⌊Y/d⌋∣ ≤ 1 + Y·∣M₁(U)∣ + U`** | `[propext, choice, Quot.sound]` |
| **`muFloorTail_bound`** :9055 | 实例化 `U = ⌈vaughanU N⌉ = ⌈√P⌉`、`Y = N`（假设 `⌈√P⌉ ≤ N`） | `[propext, choice, Quot.sound]` |

### 数学内容

1. `htot : Σ_{d ∈ Icc 1 Y} μ(d)·(Y/d) = 1`：把 `axer_sum_moebius_floor_eq_one` 的
   `⌊(Y:ℝ)/d⌋` 换成 `Nat` 除法 `Y/d`（`Nat.floor_div_eq_div`），并用
   `axer_filter_pos_eq_Icc` 把 `{d ∈ range (Y+1) : 0 < d}` 认成 `Icc 1 Y`。
2. `axer_Icc_split 1 U Y` 把 `Icc 1 Y` 拆成 `Icc 1 U ⊎ Icc (U+1) Y`（不相交并），
   于是「尾 = 1 − 头」。
3. 头逐项 `μ(d)·⌊Y/d⌋ = μ(d)·(Y/d) − μ(d)·{Y/d}`：第一项求和即 `Y·M₁(U)`
   （`mu_floor_head_mul`，由 `M1U` 定义 `Σ_{d≤U} μ(d)/d` 乘 `Y` 通分），
   第二项是 `Σ_{d≤U} μ(d)·axerFrac Y d`。这就是 §2zBQ(1) 的恒等式。
4. §2zBQ(2) 的不等式：`∣{Y/d}∣ ≤ 1`（`axer_abs_frac_le_one`）与 `∣μ(d)∣ ≤ 1`
   （`ArithmeticFunction.abs_moebius_le_one`）给出余项 `≤ (Finset.Icc 1 U).card = U`
   （`card_range_filter_pos`）。**余项是 `U`，不是 `Y`**——这是本节能给出非平凡信息的唯一原因。
5. §2zBQ(3) 把 `U = ⌈vaughanU N⌉` 代入：`vaughanU N = √(arcCutoff N) = e^{L^{1/4}/2}`，
   所以界是 `1 + N·∣M₁(⌈e^{L^{1/4}/2}⌉)∣ + ⌈e^{L^{1/4}/2}⌉`。仓库的
   `M1U_exp_decay`（`AxerM1U.lean:1110`，解析输入只有 `pnt_effective`）给出
   `∣M₁(x)∣ ≪ e^{−c√log x} = e^{−c'L^{1/8}}`，因此**待办的只是**一条纯实分析速率比较
   `L·e^{−cL^{1/8}} → 0` 与 `L·⌈√P⌉/N → 0`（模板：`Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero`，
   仓库内已用于 `axer_tendsto_exp_neg_c_sqrt_log_mul`，`AxerM1U.lean:274`）。

### 诚实说明（必读）

* **`Vmin_31_perron_axiom` 没有被消除**；`convDiag_o`（`PerronTypeIReduction.lean:4211`）、
  `v31MajorArc_o`、`contourShift_o`、`kSumConvDiag_o` 全部**未**被证明。七条语义公理原样保留。
* 本节证的是**`μ`-尾地板和**的不等式，**不是 `convDiag N N` 的不等式**。§2zZBP 的
  `G_N(d)` 与 `⌊N/d⌋` 之间的桥（把 `ρ(N−dm)` 换成 `1`、把 `(Λ_{>V}*1)(m)` 换成其均值）
  **尚未建立**，所以这条界目前**不产生**任何对缺口的控制。它只是把论文 Remark 14.10a
  的机制搬进仓库，并证明该机制在本仓库的形式化下确实是**可证的**（零语义公理）。
* `muFloorTail_bound` 带假设 `⌈√P⌉ ≤ N`（`N` 充分大时显然成立，但本节**没有**证这个
  `eventually` 陈述）；从该界到 `o(N/L)` 的速率比较也**没有**做——这两件是 §2zBR 的内容。
* 本节**没有**新增公理、**没有**放宽任何已有公理、**没有**把任何 `axiom` 改成
  `theorem + sorry`，也**没有**使用 `@[implemented_by]` 一类的绕过。
* 与 §2zZBO/§2zZBP 的区别：那两节是恒等式（换形），本节第一条**不等式**，
  因此是真实的（虽然尚不充分的）进展。

### 不变量核对（§2zBQ 提交时）

`lake build` exit 0（**8803 jobs**，与上一轮同）；日志 `error:` = 0；日志 `sorryAx` = 0；
`by sorry` = 0（`Goldbach/*.lean` + 根目录 `*.lean` 全库普查）；`^axiom ` 总数 = **15**
（语义公理仍 **7** 条，声明行分布未变：`Chapter19_ZeroResidual` 2、
`Chapter20b_TypeITargets` 2、`Chapter9a_VKUniform` 1、`Literature` 2、
`PerronTypeIReduction` 8——**未增未删未改**）；`Chapter19_ZeroResidual.lean:644`
仍是 `axiom Vmin_31_perron_axiom :`；build 日志中含 `Vmin_31_perron_axiom` 的行只有 **2** 条，
都是它自身的 `#print axioms` 回显（现位于 `:9376/:9383`），
**没有任何新增声明依赖它**；§2zBQ 三条证书在日志 `:4602-4604`，全部为
`[propext, choice, Quot.sound]`（零语义公理，也**不**依赖 `pnt_effective`）；
上一轮的 `convDiag_N_eq_sum_mu_lambdaGtV` 证书仍为 `[propext, choice, Quot.sound]`。
被修改文件：`Goldbach/PerronTypeIHorizontal.lean`（9140 → **9287** 行，新增
`import Goldbach.AxerM1U` 与 §2zBQ `:8923-9063`，**现**因 §2zBR 的 `import` 与插入整体 +1 移到
`:8924-9064`）、`AUDIT_ASSUMPTIONS.md`、
`NOTE_handover_perron_appendixB.md`（§5.6 + §6 锚点全部重核，上一轮遗留的
§2zZBN/§2zZBO/§2zZBP 行号偏移已修正）。四个非本任务创建的未跟踪文件
（`Check.lean`、`Chapter12n_VminMajor.lean.bak`、`Goldbach/_frag2.lean`、
`Goldbach/_frag_remainder.lean`）保持未跟踪；本轮的临时验证文件 `ZzbqCheck.lean`
已在 build 前删除。

## §2zBR —— 把 §2zBQ 的不等式升级成**速率** `muFloorTail = o(N/logN N)`（论文 Corollary 14.11 的机制，本轮第二条不等式）

### 出发点：§2zBQ 留下的两个待办

§2zBQ 得到 `|muFloorTail N| ≤ 1 + N·|M₁(⌈√P⌉)| + ⌈√P⌉`，但带一个**未证的条件**
`⌈√P⌉ ≤ N`，且右端除以 `N/L` 后是否趋于 `0` 并未讨论——也就是说它还只是「一条界」，
不是「缺口所需的量级」。论文 Corollary 14.11 的全部内容为
`M₁(U) ≪ e^{−c√log U}`，取 `U = √P = e^{L^{1/4}/2}` 后变成
`e^{−(c/√2)L^{1/8}} ≪ L^{−B}`（任意 `B`），这正是让
`L·|M₁(⌈√P⌉)| → 0` 的机制。本节把这条机制完整搬进仓库。

### 新增声明（`PerronTypeIHorizontal.lean:9066-9336`，证书 `:9562-9565`）

| 声明 | 内容 | `#print axioms` |
|---|---|---|
| `zbr_exp_logN` 等 8 条（私有）:9088-9172 | `exp(logN N)=N`、`arcCutoff/vaughanU` 的 `exp` 形式、`logN → ∞`、`1 ≤ logN N`、`L^{1/4} ≤ L`、`√(log⌈√P⌉) ≥ L^{1/8}/√2`、`⌈√P⌉ → ∞` | — |
| `zbr_tendsto_mul_exp_neg_rpow8`（私有）:9126 | **解析核心** `x·e^{−c x^{1/8}} → 0`（`c>0`） | — |
| **`eventually_ceil_vaughanU_le_N`** :9173 | `∀ᶠ N, ⌈vaughanU N⌉ₙ ≤ N`（补上 §2zBQ(3) 的条件） | `[propext, choice, Quot.sound]` |
| **`tendsto_logN_mul_M1U`** :9187 | `logN N · \|M₁(⌈√P⌉)\| → 0`（= 论文 Cor 14.11 的仓库形式） | `[pnt_effective, propext, choice, Quot.sound]` |
| **`tendsto_logN_mul_ceil_div_N`** :9236 | `logN N · ⌈√P⌉ / N → 0` | `[propext, choice, Quot.sound]` |
| **`muFloorTail_o_div_NL`** :9283 | **`muFloorTail N / (N/logN N) → 0`**，即 `muFloorTail = o(N/L)` | `[pnt_effective, propext, choice, Quot.sound]` |

### 数学内容

1. **解析核心**（私有 `zbr_tendsto_mul_exp_neg_rpow8`）：对**任意实** `s, b>0`，Mathlib 有
   `tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero : x^s·e^{−b x} → 0`
   （`Mathlib/Analysis/SpecialFunctions/Pow/Asymptotics.lean:141`，本文件新增 `import`）。
   取 `s = 8, b = c` 并以 `t = x^{1/8}` 代入（`tendsto_rpow_atTop` 给出 `x^{1/8} → ∞`），
   再用 `(x^{1/8})^8 = x`（`x ≥ 0`，`Real.rpow_mul`+`Real.rpow_one`）作 `EventuallyEq` 换元，
   得 `x·e^{−c x^{1/8}} → 0`。**不需要** `Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero`
   的 `ℕ` 指数版本，因此避开了 `x^(8:ℕ)` 与 `Real.rpow` 的换算。
2. **把 `M₁` 的衰减搬到 `√P` 尺度**：`vaughanU N = √(exp(L^{1/4})) = e^{L^{1/4}/2}`
   （`Real.exp_half`），故 `log ⌈vaughanU N⌉ₙ ≥ log vaughanU N = L^{1/4}/2`，开方得
   `√(log⌈√P⌉) ≥ L^{1/8}/√2`（`Real.sqrt_div`、`Real.sqrt_eq_rpow`、`Real.rpow_mul`）；
   乘 `-c < 0` 变号后再 `Real.exp_le_exp`，于是
   `e^{−c√log⌈√P⌉} ≤ e^{−(c/√2)L^{1/8}}`。
3. §2zBR(1)：`M1U_exp_decay` 给出 `∃ c C x₀, ∀ U ≥ x₀, |M₁(U)| ≤ C e^{−c√log U}`；
   配合 `⌈√P⌉ → ∞`（`zbr_tendsto_ceil_vaughanU_atTop`）与第 2 步，
   用 `squeeze_zero'` 夹出 `L·|M₁(⌈√P⌉)| → 0`。**唯一的解析输入是 `M1U_exp_decay`**，
   而它自身依赖既有公理 `pnt_effective`。
4. §2zBR(2)：`⌈√P⌉ < √P + 1 ≤ 2e^{L/2}`（`Nat.ceil_lt_add_one` + `Real.one_le_exp`）且
   `N = e^L`，故 `L·⌈√P⌉/N ≤ 2L·e^{−L/2} → 0`。零公理依赖。
5. §2zBR(3)：把 §2zBQ(2) 的界乘 `L/N ≥ 0`（先用 `eventually_ceil_vaughanU_le_N`
   兑现假设），右端恰好拆成 `L/N + L·|M₁(⌈√P⌉)| + L·⌈√P⌉/N` 三项，全部趋于 `0`；
   `L/N → 0` 由 `x·e^{−x} → 0` 复合 `log` 得到。最后
   `tendsto_zero_iff_abs_tendsto_zero` 去掉绝对值。**量级与缺口
   `convDiag_o : convDiag N N = o(N/logN N)` 完全一致**。

### 诚实说明（必读）

* **`Vmin_31_perron_axiom` 没有被消除**；`convDiag_o`、`convDiagL1_o`、`convDiagL1Diag_o`、
  `v31MajorArc_o`、`contourShift_o`、`kSumConvDiag_o` 全部**未**被证明。七条语义公理
  原样保留，未增、未删、未弱化，也没有 `axiom → theorem + sorry` 或 `@[implemented_by]`。
* 本节证的是 **`muFloorTail`**（纯 `μ`-尾地板和）的渐近，**不是 `convDiag N N` 的渐近**。
  从 `muFloorTail = o(N/L)` 到 `convDiag N N = o(N/L)` 还差 §2zZBP 指出的那座桥：把
  `G_N(d) = Σ_{m ≤ (N−1)/d} (Λ_{>V}*1)(m)·ρ(N−dm)` 换成 `⌊N/d⌋`。该桥需要 `Λ`-加权的
  Mertens 第二定理 `Σ_{e≤Y} Λ(e)/e = log Y + O(1)`，**仓库里没有**。因此本节**不产生**
  对缺口的直接控制。
* **本轮新增的公理依赖**：`tendsto_logN_mul_M1U` 与 `muFloorTail_o_div_NL` 依赖
  **既有独立公理** `pnt_effective`（`Literature.lean`，经 `M1U_exp_decay`）——这是 §2zBQ
  时代之后第一批带公理依赖的新结果，必须如实记录；它**不**依赖
  `Vmin_31_perron_axiom`（见下面的日志核查）。
  `eventually_ceil_vaughanU_le_N`、`tendsto_logN_mul_ceil_div_N` 与所有私有引理
  只有 `[propext, choice, Quot.sound]`。
* 与 §2zBQ 的区别（避免「换名字」）：§2zBQ 给的是带**未证条件**的界，且没有给出量级；
  本节 (a) 证明了那个条件 `∀ᶠ N, ⌈√P⌉ ≤ N`，(b) 把界升级为**结论**
  `muFloorTail = o(N/L)`——后者严格强于前者，而且是缺口所需的确切量级。
* 意义（也仅此而已）：它把论文路线里「速率」这一环**验证为可证**，
  于是剩余缺口被精确缩小到 `Λ`-权重桥，而不再是「界不够强」。

### 不变量核对（§2zBR 提交时）

`lake build` exit **0**（**8803 jobs**，与上一轮同）；日志 `error:` = **0**；日志
`sorryAx` = **0**；`by sorry` = **0**（`Goldbach/*.lean` + 根目录 `*.lean` 全库普查）；
`^axiom ` 总数 = **15**（语义公理仍 **7** 条，分布未变：`Chapter19_ZeroResidual` 2、
`Chapter20b_TypeITargets` 2、`Chapter9a_VKUniform` 1、`Literature` 2——**未增未删未改**）；
`Chapter19_ZeroResidual.lean:644` 仍是 `axiom Vmin_31_perron_axiom :`；build 日志中含
`Vmin_31_perron_axiom` 的行仍只有 **2** 条（文件位置 `:9376/:9383`，都是它自身的回显），
**没有任何 §2zBR 新声明依赖它**；§2zBR 四条证书在日志 `:4605-4608`，
`eventually_ceil_vaughanU_le_N`/`tendsto_logN_mul_ceil_div_N` 为
`[propext, choice, Quot.sound]`，`tendsto_logN_mul_M1U`/`muFloorTail_o_div_NL` 为
`[pnt_effective, propext, choice, Quot.sound]`；§2zBQ 三条证书仍在日志 `:4602-4604`
且仍为 `[propext, choice, Quot.sound]`。被修改文件：
`Goldbach/PerronTypeIHorizontal.lean`（**9287 → 9565** 行，新增
`import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics`（第 8 行，使全文件行号 +1）与
§2zBR `:9066-9336`，证书 `:9562-9565`）、`AUDIT_ASSUMPTIONS.md`、
`NOTE_handover_perron_appendixB.md`（§5.7 + §6 锚点全部重核）。
四个非本任务创建的未跟踪文件（`Check.lean`、`Chapter12n_VminMajor.lean.bak`、
`Goldbach/_frag2.lean`、`Goldbach/_frag_remainder.lean`）保持未跟踪；
本轮的临时验证文件 `ZzbrCheck.lean` 已在 build 后删除。


## §2zBS（stage 1 — **已完成**，`perron-typei-on-main`）

**目标：** 在 `Chapter14d_MertensAbel.lean` 内 sorry-free 证明
`exists_sum_vonMangoldt_div_log` 与 `exists_AVsum_sub_log_bound`，把
`Σ_{n≤Y} Λ(n)/n − log Y` 的 **O(1)** 界从 `pnt_effective` 经 Abel + harmonic
(`Mathlib.NumberTheory.Harmonic.Bounds`) 抽出；**不**消掉任何语义公理（`pnt_effective`
等仍不可替代）。

**已入库（`Chapter14d_MertensAbel.lean` §2zBS 块，~2750+ 行起）：**

- `import Mathlib.NumberTheory.Harmonic.Bounds`；
- Abel / harmonic supporting lemmas、`sum_vonMangoldt_div_sub_log_eq`；
- `theorem exists_chebyshevPsi_error_bound`、`exists_sum_vonMangoldt_div_log`、
  `exists_AVsum_sub_log_bound`；
- 根目录 `Zzbs*.lean` 草稿已删。

**诚实性（公理未消除）：**

- 两条主定理与 `exists_chebyshevPsi_error_bound` 的 `#print axioms` 均为
  `pnt_effective` + `[propext, choice, Quot.sound]`；
- **未**削弱或替换 `Vmin_31_perron_axiom`（`Chapter19_ZeroResidual.lean:644` 未改）；
- 全库 `^axiom ` 计数仍为 **15**。

**验证（2026-12-09）：** `lake env lean Goldbach/Chapter14d_MertensAbel.lean`；
全量 `lake build` exit **0**（**8803 jobs**）；`by sorry` = **0**；`^axiom ` = **15**；
`Chapter19_ZeroResidual.lean:644` 仍是 `axiom Vmin_31_perron_axiom`；
build 日志含 `Vmin_31_perron_axiom` 的行仍只有对照回显，新定理不依赖它。

**下一步（§2zBT）**：把 `AVsum = log + O(1)` 接到 `log_factorial_sub_SVsum_expansion`
与 `sum_Lambda3_eq_psi_sub_small`，组装论文 (14.12)；或直接估
`‖G_N(d) − c·⌊N/d⌋‖` 以连通 `muFloorTail_o_div_NL → convDiag_o`。

## 交接索引

`NOTE_handover_perron_appendixB.md`（仓库根）是给下一位接手者的索引：
红线、7 条语义公理清单、可复制的验证命令、门槛演算（`11/2 → 5 → 4 → 目标 2+η`）、
§2zZBL 的任务分解与失败模式预告、本轮 Lean 坑清单。**细节仍以本审计文件为准。**


## §2zBT（进行中 — 2026-12-09）

**目标：** 按论文路线消除 `Vmin_31_perron_axiom`：组装 Lemma 14.10/(14.12)，再经
`G_N ≈ c·⌊N/d⌋` 桥接 `muFloorTail_o_div_NL → convDiag_o`，最后把公理改成定理。

### §2zBT(A) — (14.12) 定量界（显式 RHS；Vaughan 下收成 `O(X)` 仍待做）

`Goldbach/Chapter14d_MertensAbel.lean` 新增：

| 声明 | 内容 | `#print axioms` |
|---|---|---|
| `abs_sum_mu_stirling_AV_err_le` | Stirling–AV 逐点余项对 `d≤U` 的绝对和界 | `[propext, choice, Quot.sound]` |
| `sum_mu_logfact_sub_SV_eq_main_add_rem` | `Σ μ(log!−SV)` 主项展开 + rem | `[propext, choice, Quot.sound]` |
| `sum_Lambda3_add_M1U_X_log_eq` | `ΣΛ₃ + M1U·X·log X` 代数恒等式 | `[propext, choice, Quot.sound]` |
| **`abs_sum_Lambda3_add_M1U_X_log_le`** | **显式三角界**（Stirling `C₁` + `C1U` 的 `K`） | `[pnt_effective, propext, choice, Quot.sound]` |

诚实说明：已得到可检的显式上界（含 `|ψ|`、`|ψ_V|`、`X/U`、`U·|log U|`、`|1+AV|·…` 等），
**不是**论文字面的均匀 `O(X)`。下一步是在 Vaughan 尺度 `X=N` 上证明 RHS = `O(N)`
（`M1U_exp_decay` + `exists_chebyshevPsi_error_bound` + `U=V=exp(L^{1/4}/2)`）。
**公理仍未消除。**

### §2zBT(B) — `G_N` 桥骨架（已入库，**尚未**消除公理）

`Goldbach/PerronTypeIHorizontal.lean` 新增：

| 声明 | 内容 | `#print axioms` |
|---|---|---|
| `gNFiber` / `gNFloor` | 论文 `G_N(d)` 与地板比较纤维 | — |
| `convDiag_N_eq_sum_mu_gNFiber` | `convDiag N N = Σ μ·G_N` | `[propext, choice, Quot.sound]` |
| `convDiag_N_eq_c_mul_muFloor_add_err` | 相对均值 `c` 的精确拆分 | `[propext, choice, Quot.sound]` |
| `norm_convDiag_N_le_c_mul_muFloor_add_err` | 三角形式 | `[propext, choice, Quot.sound]` |
| `gNFiberErr_o` | 纤维误差缺口命名 | — |

诚实说明：`Vmin_31_perron_axiom` **没有被消除**；`gNFiberErr_o` 对某个有界 `c` 仍未证。
`muFloorTail_o_div_NL` 已证，但接到 `convDiag_o` 还差纤维逼近。

### §2zBT(A') — (14.12) 在 Vaughan 尺度收成 `O(N)`（已入库）

- `abs_sum_Lambda3_add_M1U_X_log_le` 改为常数一致形式：`∃ C₁ K > 0, ∀ N X, …`（`C₁,K` 不依赖 `N,X`）。
- `PerronTypeIHorizontal.lean` 新增 `import Goldbach.Chapter14d_MertensAbel`（无环）及：

| 声明 | 内容 | `#print axioms` |
|---|---|---|
| `zbt_one_le_vaughanU` (private) | `1 ≤ U` | — |
| `zbt_eventually_vaughanU_pow4_le` (private) | 最终 `U⁴ ≤ N`（`L ≥ 16`） | — |
| `zbt_eventually_logN_le_vaughanU` (private) | 最终 `L ≤ U` | — |
| `zbt_eventually_logN_mul_M1U_le_one` (private) | 最终 `L·|M₁(U)| ≤ 1`（Cor 14.11） | — |
| **`eventually_sum_Lambda3_add_M1U_N_log_O_N`** | `∃ C>0, ∀ᶠ N, |Σ_{n≤N}Λ₃ + M₁(U)·N·log N| ≤ C·N` | `[pnt_effective, propext, choice, Quot.sound]` |

这是论文 (14.12) 在 `X = N` 的 Lean 版本。**公理仍未消除。**

### §2zBT(A'') — (14.12) 在 `U⁴ ≤ X ≤ N` 上带号成立（已入库）

`eventually_sum_Lambda3_add_M1U_X_log_O_X`：`∃ C>0, ∀ᶠ N, ∀ X, U⁴ ≤ X ≤ N → |Σ_{n≤X} Λ₃ + M₁(U)·X·log X| ≤ C·X`。
`#print axioms`：`[pnt_effective, propext, choice, Quot.sound]`。

这是论文 Lemma 14.10 在 Laplace 变换实际用到的区间上的带号形式。`μ` 的抵消留在 `M₁(U)` 里面，
没有对 `μ(d)` 取绝对值。`X < U⁴` 不在本定理范围内：那里显式余项里的 `U·|ψ_V| ≪ U³` 不再是 `O(X)`。

### §2zBT(C) — 更正：论文不逐项取绝对值

上一版审计把 `gNFiberErr_o`（对 `d` 做 `‖μ(d)(G_N(d) − c⌊N/d⌋)‖` 求和）当成论文的桥，
并据此说这条路走不通。那个绝对值求和**不是论文的论证**，结论作废。

论文的实际顺序（`Goldbach.txt`）：

1. **Lemma 14.10 / (14.12)**：带号前缀和 `Σ_{n≤X} Λ₃(n) = −M₁(U) X log X + O(X)`。
   `μ` 的抵消发生在这里，收进 `M₁(U)`（Remark 14.10a：`Σ μ(d)/d = 0` ⟺ 素数定理）。
2. **Prop 18.1**：由这个带号前缀和作 Mellin 反演，得到
   `L₃(t) = −M₁(U) log(1/t)/t + c₀/t + …`。主项仍然带号。
3. **L2448–2468 极点层**：`ε_M^{pole}` 对 `κ(k)` **带号**相加。原文 L2452 写明
   "without taking absolute values"。`Σ κ(k)(N+k) log^j(N+k) ≪ (N/P) L^{O(1)}`
   （Lemma 18.7a），再乘 `|M₁(U)| ≪ e^{−c L^{1/8}}` 就是 `o(N/L)`。
4. **Prop 18.4b 平滑层**：绝对值只用于**已经减去主项之后**的误差
   `|ε_M| ≪ L^{O(1)}(M^{1−δ} + |M₁(U)| L log(1+N/M)/log² M)`。
   这一项本来就是 `M^{1−δ}`，所以 `Σ |κ(k)| |ε_{N+k}| = o(N/L)` 合法。

因此下一步是把 (A'') 的带号前缀和喂进 `L₃(t)` 的主项（Prop 18.1 的双极点项），
而不是去证 `gNFiberErr_o`。**公理仍未消除。**

### §2zBT(D) — `L₃(t)` 的带号 Abel 求和与 `‖L₃(t)‖ = O(1/t)`（已入库）

`Goldbach/PerronTypeIHorizontal.lean` 新增：

| 声明 | 内容 | `#print axioms` |
|---|---|---|
| `L3t_eq_abel_sum` | `L3t N t` 的精确离散 Abel 求和恒等式 | `[propext, choice, Quot.sound]` |
| **`eventually_norm_L3t_le_div_t`** | `∃ C>0, ∀ᶠ N, ∀ t ∈ (0, U⁻¹⁶], ‖L3t N t‖ ≤ C/t` | `[pnt_effective, propext, choice, Quot.sound]` |

把 (A'') 的带号前缀和直接喂进 `L3t_eq_abel_sum`，在不取 `|μ(d)|` 的前提下得到 `L₃(t)` 在 `t → 0`
区间的 `O(1/t)` 上界（Prop 18.1 主项量级）。**公理仍未消除。**

### §2zBT(E) — `Λ₃` 支集、`‖E₁(t)‖ ≤ 1/t` 与乘积界 `‖E₁(t) L₃(t)‖ = O(1/t²)`（已入库）

`Goldbach/PerronTypeIHorizontal.lean` 新增：

| 声明 | 内容 | `#print axioms` |
|---|---|---|
| `vaughanLambda3_eq_zero_of_le_sq` | `n ≤ U² → Λ₃(n) = 0`（`d>U, e>V=U`） | `[propext, choice, Quot.sound]` |
| `norm_E1t_le_div_t` | `N ≥ 2, t > 0 → ‖E1t N t‖ ≤ 1 / t` | `[propext, choice, Quot.sound]` |
| **`eventually_norm_E1t_mul_L3t_le_div_t_sq`** | `∃ C>0, ∀ᶠ N, ∀ t ∈ (0, U⁻¹⁶], ‖E1t N t * L3t N t‖ ≤ C/t²` | `[pnt_effective, propext, choice, Quot.sound]` |

### §2zBT(F) — 第四类（`t ≥ 1`）：指数衰减 `‖E₁(t) L₃(t)‖ ≤ 3 e^{-t/2}`（已入库）

`Goldbach/PerronTypeIHorizontal.lean` 新增（论文 §18.4b Fourth class, L2498）：

| 声明 | 内容 | `#print axioms` |
|---|---|---|
| `eventually_norm_L3t_le_exp_of_ge_one` | `∀ᶠ N, ∀ t ≥ 1, ‖L3t N t‖ ≤ 3 · e^{-t/2}` | `[propext, choice, Quot.sound]` |
| **`eventually_norm_E1t_mul_L3t_le_exp_of_ge_one`** | `∀ᶠ N, ∀ t ≥ 1, ‖E1t N t * L3t N t‖ ≤ 3 · e^{-t/2}` | `[propext, choice, Quot.sound]` |

### §2zBU — ζ 零点的 Vinogradov–Korobov 均匀零无区域与指数比较（已入库，**新增一条语义公理**）

用户批准的路线 A2（零点模型随 N 增长，`T(N)=N^{1+ε}`）的第一步。`Goldbach/ZetaZeros.lean` 末尾新增：

* **新公理（语义，用户已批准保留）** `zeta_zero_VK_region`：`∃ c>0, ∀ ρ, ζ(ρ)=0 → 0<Re ρ<1 → 3 ≤ |Im ρ| → Re ρ ≤ 1 − c / f(|Im ρ|)`，`f(T)=(log T)^{2/3}(log log T)^{1/3}`（Titchmarsh Thm 6.19 / 论文 Thm 3.1 的 ζ = 主特征情形）。
  * 为什么不能用现有 `vinogradov_korobov_L_bound`：它是 ψ(x,χ) 界，显式排除 `i ≠ principalCharLabel q`（主特征时 ψ(x,χ₀) ~ x，ψ 形式对它不成立），因此不覆盖 ζ 的零点。
  * 为什么不能用 `pnt_effective`：它只给 ψ、θ、M 的误差项，从中推零点位置需要 Landau/Mellin 论证，仓库里没有。

| 声明 | 内容 | `#print axioms` |
|---|---|---|
| `vkF_mono`, `vkF_pos` | `f` 在 `[3,∞)` 单调、为正 | `[propext, choice, Quot.sound]` |
| **`zetaZerosUpTo_VK_uniform`** | `∃ c δ₀ > 0, ∀ T ≥ 3, ∀ ρ ∈ zetaZerosUpTo T, Re ρ ≤ 1 − min(δ₀, c / f(T))` | `[zeta_zero_VK_region, propext, choice, Quot.sound]` |
| `vkF_le_four` | `log T ≤ 2L`, `L ≥ 2` ⟹ `f(T) ≤ 4 L^{2/3} (log L)^{1/3}` | `[propext, choice, Quot.sound]` |
| `log_cube_root_le` | `L ≥ 1` ⟹ `(log L)^{1/3} ≤ 8^{1/3} L^{1/24}` | `[propext, choice, Quot.sound]` |
| `zeta_saving_core_tendsto` | `a>0` ⟹ `a L^{7/24} − L^{1/4} − K log L → ∞` | `[propext, choice, Quot.sound]` |
| **`zeta_zero_exp_saving_tendsto`** | 若 `3 ≤ T(N)`、`log T(N) ≤ 2 log N`（ev.），则 `e^{L^{1/4}} · L^K · N^{-min(δ₀, c/f(T(N)))} → 0`（论文 Thm 19.3 指数比较，`L=log N`） | `[propext, choice, Quot.sound]` |

注：`zeta_zero_exp_saving_tendsto` 只做实分析，不依赖新公理以外的任何输入；它给出 `P·L^{O(1)}·N^{-δ(T)} = o(1)` 的指数比较，但**还没有**接到 Perron 链上（链上仍是固定高度 `zetaTruncRadius = 20` 的有限集 `zetaZeros`）。

**尚未做（仍是 A2 的剩余工作）：**
* ~~零点计数（Riemann–von Mangoldt）与多重度~~ — 第 1 步已完成，见下方 §2zBV。
* 把 `zetaZeros`（固定高度）替换为 `zetaZerosUpTo (T N)`：涉及 `Chapter18`、`Chapter20`、`PerronCoefficient*`、`PerronTypeIReduction`、`PerronTypeIEnvelope` 中所有 `∀ ρ ∈ zetaZeros` 的假设。
* 论文 Prop 18.1（含切割项 `−M₁(U) log(1/t)/t` 与零点项）、Prop 18.4b、Lemma 18.7a、Thm 19.3 的 N 相关版本，以及 `smoothLayer_o` 的证明。

### §2zBV — 零点计数（带多重度）与加权零和 `Σ m_ρ/|ρ| ≪ log²T`（A2 第 1 步，已入库，**新增一条语义公理**）

用户批准（2026-12-09）的第 1 步。`Goldbach/ZetaZeros.lean` 中：

* **新公理（语义，Riemann–von Mangoldt，带多重度）** `zeta_zero_count_RvM`：`∃ C>0, ∀ T ≥ 2, Σ_{ρ∈zetaZerosUpTo T} m_ρ ≤ C·T·log T`。
  其中 `zetaZerosUpTo T` 是 `|Im ρ| ≤ T` 的非平凡零点（平凡零点 `Re ≤ −2` 不在 `[−1,2]` 内），`m_ρ = zetaMultNat ρ`。
  这是论文 §3.2 / Remark 19.2 所说的 "standard zero counting"；真值：`N(T) ~ (T/2π) log T`（两侧 `|Im|≤T` 为 `2N(T)`），对 `T ≥ 2` 有 `≤ C T log T`。
* **多重度的定义**（无新公理）`zetaMultNat ρ := (analyticOrderAt riemannZeta ρ).toNat`。对零点它是 `ζ` 在 `ρ` 的阶，即重数。

| 声明 | 内容 | `#print axioms` |
|---|---|---|
| `zetaZerosUpTo_mono` | `T ≤ T'` ⟹ `zetaZerosUpTo T ⊆ zetaZerosUpTo T'` | `[propext, choice, Quot.sound]` |
| `zetaWeightSum_double_le` | 一个二进块：`A(2T) ≤ A(T) + 2C log(2T)`（`T ≥ 1`），`A(T) := Σ_{|γ|≤T} m_ρ/‖ρ‖`；块内 `|ρ| ≥ |Im ρ| > T` | `[propext, choice, Quot.sound]` |
| `zetaWeightSum_two_pow_le` | 归纳：`A(2^J) ≤ A(1) + C log2 · J(J+1)` | `[propext, choice, Quot.sound]` |
| **`zeta_zero_weight_sum_le`** | `∃ K>0, ∀ T ≥ 2, Σ_{|γ|≤T} m_ρ/|ρ| ≤ K (log T)²`（论文 §19.3 的 `Σ 1/|ρ| ≪ log² T`，带重数） | `[zeta_zero_count_RvM, propext, choice, Quot.sound]` |

**链接到 Perron 链（无新公理）**：`Goldbach/Chapter18_PoleCancellation.lean` 的 `zetaZeroMult` 由 `opaque zetaZeroMult : ℂ → ℤ`（无任何约束）改为
`noncomputable def zetaZeroMult (ρ : ℂ) : ℤ := (Goldbach.zetaMultNat ρ : ℤ)`。
这样链上所有零和里的 `m_ρ` 都是真正的重数，不再是任意值。全量 `lake build` 通过，`sorry` 计数 0。
旧的零点残差定理（`zeroResidueCoeff_le_of_zeroFree`、`zeroResidue_paperShape_unconditional`，命名空间 `Goldbach.TypeIReduction`）公理集未变：`[propext, choice, Quot.sound]`。

**尚未做（A2 的剩余工作）：**
* 把 `zetaZeros`（固定高度 20）换成 `zetaZerosUpTo (T N)`：涉及 `Chapter18`、`Chapter20`、`PerronCoefficient*`、`PerronTypeIReduction`、`PerronTypeIEnvelope` 中所有 `∀ ρ ∈ zetaZeros` 的假设。
* 论文 Prop 18.1（含切割项 `−M₁(U) log(1/t)/t` 与零点项）、Prop 18.4b、Lemma 18.7a、Thm 19.3 的 N 相关版本，以及 `smoothLayer_o` 的证明。
* 多重度正性（`m_ρ ≥ 1` 于零点、有限）未形式化；当前只用到 `m_ρ ∈ ℕ`，不需要。

**公理仍未消除，`Vmin_31_perron_axiom` 仍在。**

### §2zBW — N 相关零点截断 `T(N) = N^{1+ε_N}` 的零残差论文形状（A2 第 2 步的第一部分，已入库，**无新公理**）

新模块 `Goldbach/ZetaZerosN.lean`（已加入根 `Goldbach.lean`）。它**不改动**固定高度链（`zetaZeros`，高度 20 仍在），而是并行建立 N 相关层：

* `zetaEps N := (log N)^{-3/4} · log log N`（论文 §18.5 的 `ε`），`zetaHeight N := N^{1+zetaEps N}`（`T(N)`），
  `zetaZerosN N := zetaZerosUpTo (zetaHeight N)`，`zetaFac L := L^{1/3}/(log L)^{1/3}`（即 `δ(T)·L` 的论文尺度）。
* `zeroResidueCoeffN N M := Σ_{ρ∈zetaZerosN N} (m_ρ/(L ρ))·M^ρ`，`L = log N`。

**主定理** `zeroResidueN_paperShape`：
`∃ c C>0, ∀ᶠ N, ∀ M, 1 ≤ M ≤ 2N ⟹ ‖zeroResidueCoeffN N M‖ ≤ C·L^C·(N·exp(-c·zetaFac L))`。

证明链：
1. `zetaEps N ≤ 1` 对大 `N` 成立（`isLittleO_log_rpow_rpow_atTop`），故 `log T(N) ≤ 2 log N`；
2. VK 均匀间隙（`zetaZerosUpTo_VK_uniform`，依赖已批准公理 `zeta_zero_VK_region`）给出
   `Re ρ ≤ 1 - δ'`，`δ' = min(δ₀, c₀/vkF T, 1/2)`，且 `δ'·L ≥ (m/2)·zetaFac L`（`gap_mul_ge`，`m = min δ₀ (c₀/4)`）；
3. 逐项估计 `‖(m_ρ/(Lρ))M^ρ‖ ≤ (m_ρ/|ρ|)/L · M^{1-δ'}`；
4. 加权和 `Σ m_ρ/|ρ| ≤ 4K L²`（`zeta_zero_weight_sum_le`，依赖已批准公理 `zeta_zero_count_RvM`），得 `Σ ≤ 4KL·M^{1-δ'}`；
5. `M^{1-δ'} ≤ 2N e^{-δ'L}`（`rpow_one_sub_le`），与 `e^{-δ'L} ≤ e^{-(m/2)zetaFac L}` 合并。

| 声明 | `#print axioms` |
|---|---|
| `zetaEps`、`zetaHeight`、`zeroResidueCoeffN`（定义） | `[propext, choice, Quot.sound]` |
| **`zeroResidueN_paperShape`** | `[zeta_zero_VK_region, zeta_zero_count_RvM, propext, choice, Quot.sound]` |

与旧 `zeroResidue_paperShape_unconditional`（固定有限集，给出过强的 `N^{1-δ₀}` 节省，因而不是论文形状）不同，
这里的形状**恰为论文的** `exp(-c·δ(T)·L)`，且对 `T(N)` 一致。

**尚未做（A2 第 2 步剩余，多轮工作）：** 把整条链从 `zetaZeros` 迁移到 `zetaZerosN N`。涉及约 1000 处 `zetaZeros` 引用，
分布于 `PerronD31`、`PerronTypeIHorizontal/Reduction/Envelope`、`PerronCentered*`、`PerronCoefficient*`、`Chapter18/19/19b/19c/20`。
迁移时 `tendsto_finsetSum zetaZeros` 型的有限集论证（如 `R1_target`）必须替换为一致估计（上面的 `zeroResidueN_paperShape` 即是其零残差部分）。
`Vmin_31_perron_axiom` 仍需要整条链的 N 相关版本才能消除。

### §2zBX — 第 2 步切片：N 相关的 `R₁^{(N)}` 与 `(3,1)` 恒等式（已入库，**无新公理**）

用户选定的切片（`Goldbach/ZetaZerosNResidual.lean`，已加入根 `Goldbach.lean`）。**原定义 `R1`、`zeroResidueCoeff`、`Vmin_31_perron_axiom` 均未改动**：
该公理的陈述里出现的是固定箱上的 `R1`，若在原位把 `R1` 改成 N 相关，等于改写一条公理的陈述，因此采用**平行的 N 相关版本**。

| 声明 | 内容 | `#print axioms` |
|---|---|---|
| `R1N N` | `Σ_{ρ∈zetaZerosN N} (m_ρ/(Lρ))·Φ(1+ρ)`（N 相关 `R₁`） | 定义 |
| `R1N_eq_kappa_swapped`、`V31_sub_R1N_eq_sum` | `R1N` 的 κ 外层形式（与 `R1_eq_kappa_swapped` 平行） | `[propext, choice, Quot.sound]` |
| `zeroResidueCoeffN_toNat` | `zeroResidueCoeffN N (N+j)` 的 `(N+j)^ρ` 形式 | `[propext, choice, Quot.sound]` |
| `V31_sub_R1N_eq_sum_zeroResidueCoeffN` | `V31 − R1N = Σ_j κ(j)·(convDiag − zeroResidueCoeffN)` | `[propext, choice, Quot.sound]` |
| **`R1N_target`** | `‖R1N N‖/(N/L) → 0`，**无条件**（不需要 `hZ` 假设） | `[zeta_zero_VK_region, zeta_zero_count_RvM, propext, choice, Quot.sound]` |
| **`Vmin_31_R1_iff_R1N`** | 公理的两种表述等价：`‖V−R1‖/(N/L)→0 ⟺ ‖V−R1N‖/(N/L)→0` | `[zeta_zero_VK_region, zeta_zero_count_RvM, propext, choice, Quot.sound]` |

**`R1N_target` 的证明路线（未经 `zeroResidueN_paperShape` 中转）**：`R1N` 的项含 `Φ(1+ρ)`，其中 `|Φ| ≲ P·L²`，
`P = paramP N = arcCutoff N = exp(L^{1/4})`。直接沿用 `R1_term_le` 的逐项界（`N^{-(1-Re ρ)} ≤ N^{-δ_N}`，`δ_N = min(δ₀, c₀/vkF T(N))`），
再用加权计数 `Σ m_ρ/|ρ| ≤ 4K L²` 与指数节省引理 `zeta_zero_exp_saving_tendsto`（其中正好含 `e^{L^{1/4}}` 因子）闭合。
若改走 `zeroResidueN_paperShape`，还需额外比较 `e^{L^{1/4}}` 与 `e^{-c·zetaFac L}`，故未采用。

**与原公理的关系（关键）**：`R1 − R1N = o(N/L)`（两者都无条件 `o(N/L)`），因此 `Vmin_31_perron_axiom` 用 `R1` 与用 `R1N`
表述是**逻辑等价**的（`Vmin_31_R1_iff_R1N`）。这意味着改写公理陈述不改变其强度；但改写仍属于修改公理，需用户明确批准。

**尚未做**：`epsilonMPole` 的零和 `Σ_{ρ∈zetaZeros}` 仍是固定箱；因此 `smoothDiffCoeff`（由 `convDiag − zeroResidueCoeff − epsilonMPole` 定义）仍混合两种模型。
完整切换还需 `epsilonMPole`、`smoothLayer_o`、`poleLayer_o` 的 N 相关版本，这是整链迁移的剩余部分。
`Vmin_31_perron_axiom` 本轮未消除（它等价于 `V^{3,1} = o(N/L)`，`R1` 部分已经无条件可证，剩下的是 Perron 表示）。

### §2zBY — N 相关极点层与"零点项"的真正障碍（`Goldbach/ZetaZerosNPole.lean`，已入库，**无新公理**）

用户选定方向：做 `epsilonMPole` 的 N 相关版本，以及 pole 层 / smooth 层的 N 相关陈述。

| 声明 | 内容 | `#print axioms` |
|---|---|---|
| `epsilonMPoleN N M` | 极点系数，零和换成 `zetaZerosN N` | 定义 |
| **`sum_kappa_epsilonMPoleN_eq`** | `Σ_j κ·ε^{pole,N} = −(A)Φ(2) + BΦ'(2) − c₃M₁Φ'(1) + g₀Φ(1) + R1N − c₃Σ_{ρ∈zetaZerosN N} m_ρΦ(ρ)` | `[propext, choice, Quot.sound]` |
| `poleT1_o`…`poleT4_o` | `T1..T4 = o(N/L)`（与零点无关，复用 `poleRatio_*` 与 `tendsto_poleE*`） | `[pnt_effective, …]`（已有） |
| `poleLayerN_o_of_T6N` | `poleT6N_o ⟹ poleLayerN_o`（`R1N` 部分由 `R1N_target` 无条件给出） | `[pnt_effective, zeta_zero_VK_region, zeta_zero_count_RvM, …]` |
| `V31_sub_R1N_eq_pole_add_smoothN` | `V31 − R1N = Σκ ε^{pole,N} + Σκ ε^{smooth,N}`（`ε^{smooth,N} := convDiag − Z_N − ε^{pole,N}`） | `[propext, choice, Quot.sound]` |
| `V31_sub_R1N_o_of_T6N_and_smoothN` | `poleT6N_o ∧ smoothLayerN_o ⟹ V31 − R1N = o(N/L)` | `[pnt_effective, zeta_zero_VK_region, zeta_zero_count_RvM, …]` |

命名缺口（Prop，未证明，**不是公理**）：
* `poleT6N_o`：`‖−c₃Σ_{ρ∈zetaZerosN N} m_ρΦ(ρ)‖/(N/L) → 0`。**（已证明：`poleT6N_o_proved`，见 `Goldbach/ZetaZerosNZeroTerm.lean`；公理只用 `zeta_zero_VK_region`、`zeta_zero_count_RvM`。）**
* `smoothLayerN_o`：`Σκ·ε^{smooth,N} = o(N/L)`（论文 Prop. 18.4b 的字典项）。

**更正（已机器检查）：下面「不能用绝对值界证明」的结论是错的，已被推翻。** 它漏掉了 `Φ(ρ)` 的 `N^{Re ρ−1}` 衰减。`poleT6N_o` 已证明（`Goldbach/ZetaZerosNZeroTerm.lean`）。原分析保留如下，仅供追溯：** 固定箱中 `zeroCoeffMass1 := Σ_{ρ∈zetaZeros}‖m_ρ‖` 是常数，所以 `hpole`（极点层）能用 `|Φ(ρ)| ≤ 100PL²` 直接得到 `o(N/L)`。
在 N 相关模型中，零点总重数 `Σ_{ρ∈zetaZerosN N} m_ρ ≤ C·T log T`，而 `T(N) = N^{1+ε_N}`，所以
`‖poleT6N‖·L/N ≲ 100|c₃|·C·P·L⁴·N^{ε_N}`，其中 `P = paramP N = e^{L^{1/4}}`、`N^{ε_N} = e^{L^{1/4} log L}`，该上界发散。
（原结论「必须用符号抵消」也是错的。正确路线：逐点界 `‖Φ(ρ)‖ ≤ N^{Re ρ−1}·C(N)`，其中 `N^{Re ρ−1}` 由 VK 无零点区域 `ρ.re ≤ 1 − c/vkF|ρ.im|` 给出，再与零点计数 `zeta_zero_count_RvM` 相乘。注意：这里的绝对值界带有真实的 `N^{-c}` 幂次节省，与此前 gNFiber 绝对值桥接的情形不同，但仍请用户复核。）
因此在 N 相关模型里，极点层的零点项需要额外论证；该论证现已完成（见上）。

**smooth 层不是可单独证明的子引理（已机器检查）**：`smoothLayerN_o_iff_V31_sub_R1N_o`（假设 `poleT6N_o`）给出
`smoothLayerN_o ⟺ Tendsto ‖V31 − R1N‖/(N/L) → 0`。原因是恒等式 `V31 − R1N = Σκ ε^{pole,N} + Σκ smoothDiffCoeffN`
与 `Σκ ε^{pole,N} = T1+T2+T3+T4+R1N+T6N`：smooth 层 = 目标 − 极点层，而两者的 `o(N/L)` 性质互相抵消。
`#print axioms` 为 `[pnt_effective, propext, choice, zeta_zero_VK_region, zeta_zero_count_RvM, Quot.sound]`。
因此「攻关 `smoothLayerN_o`」在逻辑上等价于攻关 Perron 目标本身（即 `Vmin_31_perron_axiom` 的 N 相关版本）；
论文 Prop 18.4b 的逐点系数界（`smoothCoeff_o`，仓库中已有的命名缺口）是唯一已知的证明路线，其输入是 PNT/零点无关区域的字典式估计。

### §2zBZ — N 相关 Prop 18.4b 逐点界 ⟹ `smoothLayerN_o`（`Goldbach/ZetaZerosNSmooth.lean`，已入库，**无新公理**）

命名的未证输入（Prop，不是公理）：

* `prop184bN_paper c`：`∃ C>0, ∀ᶠ N, ∀ M, 2≤M≤2N ⟹ ‖convDiag N M − epsilonMPoleN N M‖ ≤ C L^C (M^{1−δ_c(M)} + |M₁(U)| L log(1+N/M)/log²M)`，
  其中 `U = paramP N`，`δ_c(M) = vkDelta c M`。这是论文 Prop. 18.4b 的显示式（`Goldbach.txt:2470`）在 `N` 相关模型中的忠实形式，**未证明**。

已证（无新假设）：

| 声明 | 内容 | 依赖 |
|---|---|---|
| `smoothDiffCoeffN_eq_paperEpsilonSmoothN_sub` | `smoothDiffCoeffN = paperEpsilonSmoothN − zeroResidueCoeffN` | 代数 |
| `smoothDiffCoeffN_envelope` | `prop184bN_paper c ⟹` 点态包络 `A L^B (N e^{−c₁ dF} + L²)` | `zeroResidueN_paperShape`（无条件）、`eventually_rpow_one_sub_vkDelta_le_paperShape` |
| `kappa_sum_norm_le'` | `‖Σκ·S‖ ≤ (Σ|κ|)·E ≤ B(N)·E` | `sum_abs_kappa_Icc_le` |
| `smoothLayerN_o_of_prop184bN` | `prop184bN_paper c ⟹ smoothLayerN_o` | 上面各条 + `paperShape_logN_tendsto`（`t^s e^{t^{1/4}−c·deltaFac t}→0`） |
| `V31_sub_R1N_o_of_prop184bN_and_T6N` | `prop184bN_paper c ∧ poleT6N_o ⟹ V31 − R1N = o(N/L)` | `V31_sub_R1N_o_of_T6N_and_smoothN` |

`#print axioms`：`[pnt_effective, propext, Classical.choice, zeta_zero_VK_region, zeta_zero_count_RvM, Quot.sound]`（与已有模块相同，无新公理）。

**结论（N 相关模型）**：Perron 目标 `V31 − R1N = o(N/L)` 现在只依赖一个命名输入（`poleT6N_o` 已证明）：
(i) `prop184bN_paper c`（论文 Prop. 18.4b 的逐点界，需要 `convDiag` 的 inverse-Mellin 字典，**仍是未证的分析内容**）；
(ii) ~~`poleT6N_o`~~（已证明，见 `Goldbach/ZetaZerosNZeroTerm.lean`）。
因为 `poleT6N_o` 已证，`prop184bN_paper` 是唯一剩余输入。
注意：`prop184bN_paper` 的形式（`M^{1−δ(M)}`，δ 按 `M` 而非 `T(N)` 取值）是从论文显示式照抄的，本节只证明了它与 `smoothLayerN_o` 之间的归约，没有核对它在 `M ≪ N` 区域的真实性。

**与原公理的关系**：`Vmin_31_perron_axiom` 本轮仍在、未改。现在的状态：公理陈述 ⟺ `smoothLayerN_o`（`Vmin_31_stmt_iff_smoothLayerN_o`，`ZetaZerosNZeroTerm.lean`，无条件；`poleT6N_o` 已证），而 `smoothLayerN_o ⟸ prop184bN_paper`。`#print axioms` 为 `[pnt_effective, propext, Classical.choice, zeta_zero_VK_region, zeta_zero_count_RvM, Quot.sound]`。

### 不变量（本轮核对）

- `Chapter19_ZeroResidual.lean:644` 仍是 `axiom Vmin_31_perron_axiom`
- 未引入 `sorry`；`^axiom` 计数与 `HEAD` 相同（22）；未新增语义公理
- 全仓 `lake build` 通过
- 草稿 `Zzbt_Lambda3Prefix.lean` 已删


### §2zCmin — 消除公理 `Cmin_o_of_N`（Theorem 19.8 侧），2026-12-10

**做法**：照 `Vmin_31_perron_axiom` 的先例，删除 `Goldbach/Chapter19_ZeroResidual.lean` 中的
`axiom Cmin_o_of_N` 声明，其语句改为 `Cmin_target` 的显式假设 `hCmin`，并把该假设沿
`Chapter20b_TypeITargets` → `Chapter22_FinalAssembly` → `Main` 逐层上推。顶层定理不再接收
`C_𝔪 = o(N)` 本身，而是接收九个分量估计 `∀ p ∈ compNine, cminComp_o p.1 p.2`
（`V`-尾 `cminSmall_o` 已是无公理定理 `cminSmall_o_tail`，因此不在假设里）。

**改动清单**

| 文件 | 改动 |
|---|---|
| `Goldbach/Chapter19_ZeroResidual.lean` | 删除 `axiom Cmin_o_of_N`；`Cmin_target` 改为带显式假设 `hCmin` 的定理 |
| `Goldbach/Chapter20b_TypeITargets.lean` | `Cmin_div_logsq_tendsto`、`constant_fraction_Cmin_unconditional` 增加假设 `hC` |
| `Goldbach/Chapter22_FinalAssembly.lean` | `strong_goldbach_main_assembly` 增加假设 `hCmin` |
| `Goldbach/Main.lean` | `import Goldbach.PerronTypeIReduction`；`strong_goldbach_conjecture` 增加假设 `hcomp : ∀ p ∈ compNine, cminComp_o p.1 p.2`，由 `Cmin_stmt_of_components hcomp` 兑现 |
| `Goldbach/PerronTypeIReduction.lean` | 4 个 `strong_goldbach_main_assembly_of_*` 定理改用显式 `hC`（不再引用 `Cmin_target`）；§2nn / §2nnn 的注释同步 |

**验收**（`AuditCmin.lean`，`lake env lean`）

- `lake build Goldbach`：通过（8814 jobs，exit 0）；全仓无 `sorry`/`admit`
- `#print axioms strong_goldbach_conjecture` = `[Vmin_11_o_of_NL, Vmin_21_o_of_NL, pnt_effective,
  propext, siegel_walfisz, Classical.choice, Quot.sound, Goldbach.VK.vinogradov_korobov_L_bound]`
  —— **不含 `Cmin_o_of_N`**
- `#print axioms Cmin_target` = `[propext, Classical.choice, Quot.sound]`
- `#print axioms Cmin_stmt_of_components` / `cminSmall_o_tail` / `assertion_Cmin_o_of_N`
  = `[propext, Classical.choice, Quot.sound]`
- 剩余 `axiom` 声明：`Vmin_11_o_of_NL`、`Vmin_21_o_of_NL`（各两处）、`pnt_effective`、
  `siegel_walfisz`、`zeta_VK_region_bounds`、`zeta_zero_VK_region`、`zeta_zero_count_RvM`、
  `vinogradov_korobov_L_bound` —— `Cmin_o_of_N` 已不在其中

**剩余缺口**：`C_𝔪` 一侧现在只剩九个分量估计 `cminComp_o i j`；其中 `(1,1)` 已由
`cminComp_o_1_1_of_major` 归约到 `c11MajorArcMainTerm_o`，`(3,3)` 已由 `weightedC33_eq_Cmin33`
化为无围道的谱和。上游 PR #19（`Chapter20d_ZeroFluctuation`）给出的是中心化核的恒等式
（`entropy_weight_identity`、`half_argument_phase`、`centered_kernel_square`、
`centered_square_norm_bound`、`gonek_centering_difference`、`first_ordinate_difference_limit`），
即 `(3,3)`／零点双和一侧所需的工具；PR 本身**并未**消除该公理，其 §20.6.4.5 所需的
`∫|F_k(u)|²` 加权估计仍未证，本仓亦未移植该模块（`zetaZeroMult` 在本仓是 `opaque`，
PR 用的是 `analyticOrderNatAt riemannZeta`）。
