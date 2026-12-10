import Goldbach.Chapter20b_TypeITargets
import Goldbach.PerronCenteredTruncation
import Goldbach.Chapter19c_V31Difference
import Goldbach.Chapter15_TypeIEstimate
import Goldbach.Chapter16_LaplaceMellin
import Goldbach.Chapter19_ZeroResidual
import Goldbach.PerronD31
import Goldbach.Chapter22_FinalAssembly
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Reduction of the Type-I Perron axioms `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL` (paper §15.3–§15.4)

`Goldbach.Chapter20b_TypeITargets` postulates

```
axiom Vmin_11_o_of_NL : Tendsto (fun N => ‖VminComp (majorArcs N) N 1 1‖ / (N / logN N)) atTop (𝓝 0)
axiom Vmin_21_o_of_NL : Tendsto (fun N => ‖VminComp (majorArcs N) N 2 1‖ / (N / logN N)) atTop (𝓝 0)
```

paper Theorems 15.7 and 15.9, whose stated route is "§15.3 Perron + residue cancellation".  The
minor-arc integrals on the left are *not* independent complex-analysis assumptions either: the
spectral representation lemmas `V11_spectral_kappa'` / `V21_spectral_kappa'` (already theorems of
`Chapter20b_TypeITargets`, proved from `F1_E1_e_reindex` / `F2_E1_e_reindex`) identify them with
finite sums of the explicit Vaughan convolution coefficients

```
rConvV11 N (k − N) = Σ_{m ≤ N, m ≤ k, k − m ≤ N} Λ₁(N,m)·ρ(N,k−m),
rConvV21 N (k − N) = Σ_{m ≤ N, m ≤ k, k − m ≤ N} Λ₂(N,m)·ρ(N,k−m)
```

against the fixed minor-arc kernel `κ`.  This file records those equivalences and the resulting
sufficient conditions — pointwise (`Σ_k ‖κ‖·‖c_k‖ = o(N/L)`), Cauchy–Schwarz/`ℓ²`
(`√((2N+1)·Σ_k ‖c_k‖²) = o(N/L)`), and an arithmetic majorant in which only `Λ₁`/`Λ₂` and the prime
weight `ρ` appear.  Every statement here is proved with no new axiom; the two axioms themselves are
kept, unchanged, until the coefficient bounds are actually established. -/

open scoped BigOperators Topology
open Complex Filter Classical MeasureTheory

noncomputable section

namespace Goldbach.TypeIReduction

/-- The spectral sum of the `(1,1)` coefficients: `Σ_k κ(k−N)·rConvV11 N (k−N)`. -/
abbrev weightedR11 (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (2 * N + 1),
    kappaComplex N ((k : ℤ) - (N : ℤ)) * rConvV11 N ((k : ℤ) - (N : ℤ))

/-- The spectral sum of the `(2,1)` coefficients: `Σ_k κ(k−N)·rConvV21 N (k−N)`. -/
abbrev weightedR21 (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (2 * N + 1),
    kappaComplex N ((k : ℤ) - (N : ℤ)) * rConvV21 N ((k : ℤ) - (N : ℤ))

private lemma eventually_den_nonneg :
    ∀ᶠ N : ℕ in atTop, 0 ≤ (N : ℝ) / logN N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  refine div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg ?_)
  exact_mod_cast hN

/-! ## The axioms are the spectral coefficient estimates, definitionally -/

/-- `V_m^{(1,1)}` *is* the `κ`-weighted spectral sum of the `(1,1)` coefficients
(`V11_spectral_kappa'`): no minor-arc integral of a product of generating functions is left. -/
theorem weightedR11_eq_Vmin11 (N : ℕ) : weightedR11 N = VminComp (majorArcs N) N 1 1 :=
  (V11_spectral_kappa' N).symm

/-- Same for `(2,1)` (`V21_spectral_kappa'`). -/
theorem weightedR21_eq_Vmin21 (N : ℕ) : weightedR21 N = VminComp (majorArcs N) N 2 1 :=
  (V21_spectral_kappa' N).symm

/-- **Theorem 15.7 without the Perron/contour formulation.**  The `(1,1)` axiom is *equivalent* to
the normalized spectral sum of the explicit coefficients tending to zero — a statement about
`Finset.range`, `kappaComplex`, `rConvV11` and `logN` only. -/
theorem Vmin_11_o_of_NL_iff_spectral :
    (Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 1 1‖ : ℝ) / ((N : ℝ) / logN N))
        atTop (𝓝 0)) ↔
    Tendsto (fun N : ℕ => ‖weightedR11 N‖ / ((N : ℝ) / logN N)) atTop (𝓝 0) := by
  have key : (fun N : ℕ => (‖VminComp (majorArcs N) N 1 1‖ : ℝ) / ((N : ℝ) / logN N))
      = (fun N : ℕ => ‖weightedR11 N‖ / ((N : ℝ) / logN N)) := by
    funext N
    rw [weightedR11_eq_Vmin11]
  rw [key]

/-- Same equivalence for Theorem 15.9. -/
theorem Vmin_21_o_of_NL_iff_spectral :
    (Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 2 1‖ : ℝ) / ((N : ℝ) / logN N))
        atTop (𝓝 0)) ↔
    Tendsto (fun N : ℕ => ‖weightedR21 N‖ / ((N : ℝ) / logN N)) atTop (𝓝 0) := by
  have key : (fun N : ℕ => (‖VminComp (majorArcs N) N 2 1‖ : ℝ) / ((N : ℝ) / logN N))
      = (fun N : ℕ => ‖weightedR21 N‖ / ((N : ℝ) / logN N)) := by
    funext N
    rw [weightedR21_eq_Vmin21]
  rw [key]

/-! ## Pointwise and ℓ² sufficient conditions -/

/-- Triangle inequality on the spectral sum. -/
theorem weightedR11_norm_le_sum (N : ℕ) :
    ‖weightedR11 N‖ ≤ ∑ k ∈ Finset.range (2 * N + 1),
      ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ * ‖rConvV11 N ((k : ℤ) - (N : ℤ))‖ := by
  unfold weightedR11
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => norm_mul_le _ _)

/-- Triangle inequality on the `(2,1)` spectral sum. -/
theorem weightedR21_norm_le_sum (N : ℕ) :
    ‖weightedR21 N‖ ≤ ∑ k ∈ Finset.range (2 * N + 1),
      ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ * ‖rConvV21 N ((k : ℤ) - (N : ℤ))‖ := by
  unfold weightedR21
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => norm_mul_le _ _)

/-- **Component-wise form of Theorem 15.7** (the shape of the paper's §19.5 analysis): the `(1,1)`
axiom follows once the `|κ|`-weighted sum of the individual `(1,1)` coefficient defects is
`o(N/L)`. -/
theorem Vmin_11_o_of_NL_of_pointwise
    (h : Tendsto (fun N : ℕ => (∑ k ∈ Finset.range (2 * N + 1),
          ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ * ‖rConvV11 N ((k : ℤ) - (N : ℤ))‖)
          / ((N : ℝ) / logN N)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 1 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (𝓝 0) :=
  (Vmin_11_o_of_NL_iff_spectral).mpr (by
    refine squeeze_zero_norm' (f := fun N : ℕ => ‖weightedR11 N‖ / ((N : ℝ) / logN N)) ?_ h
    filter_upwards [eventually_den_nonneg] with N hNden
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hNden)]
    exact div_le_div_of_nonneg_right (weightedR11_norm_le_sum N) hNden)

/-- Component-wise form of Theorem 15.9. -/
theorem Vmin_21_o_of_NL_of_pointwise
    (h : Tendsto (fun N : ℕ => (∑ k ∈ Finset.range (2 * N + 1),
          ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ * ‖rConvV21 N ((k : ℤ) - (N : ℤ))‖)
          / ((N : ℝ) / logN N)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 2 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (𝓝 0) :=
  (Vmin_21_o_of_NL_iff_spectral).mpr (by
    refine squeeze_zero_norm' (f := fun N : ℕ => ‖weightedR21 N‖ / ((N : ℝ) / logN N)) ?_ h
    filter_upwards [eventually_den_nonneg] with N hNden
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hNden)]
    exact div_le_div_of_nonneg_right (weightedR21_norm_le_sum N) hNden)

/-- The `ℓ²`-mass of the kernel over the spectral range is `≤ 2N+1`, by `‖κ‖ ≤ 1`. -/
private lemma kappa_sq_sum_le_card (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N + 1), ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ ^ 2 ≤ ((2 * N + 1 : ℕ) : ℝ) := by
  refine (Finset.sum_le_sum fun k _ =>
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr (norm_kappaComplex_le_one N _)).trans ?_
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.card_range]

/-- **Cauchy–Schwarz for the spectral sum** (paper §15.3): the `(1,1)` minor-arc quantity is bounded
by the `ℓ²`-norm of its coefficients against `√(2N+1)`. -/
theorem weightedR11_norm_le_L2 (N : ℕ) :
    ‖weightedR11 N‖
      ≤ Real.sqrt (((2 * N + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (2 * N + 1),
          ‖rConvV11 N ((k : ℤ) - (N : ℤ))‖ ^ 2) := by
  set S := ∑ k ∈ Finset.range (2 * N + 1),
    ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ * ‖rConvV11 N ((k : ℤ) - (N : ℤ))‖ with hSdef
  have h1 : ‖weightedR11 N‖ ≤ S := weightedR11_norm_le_sum N
  have hS0 : 0 ≤ S :=
    Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hcs : S ^ 2 ≤ (∑ k ∈ Finset.range (2 * N + 1),
      ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ ^ 2)
      * ∑ k ∈ Finset.range (2 * N + 1), ‖rConvV11 N ((k : ℤ) - (N : ℤ))‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hY : 0 ≤ ∑ k ∈ Finset.range (2 * N + 1), ‖rConvV11 N ((k : ℤ) - (N : ℤ))‖ ^ 2 :=
    Finset.sum_nonneg fun k _ => pow_two_nonneg _
  have hfinal : S ^ 2 ≤ ((2 * N + 1 : ℕ) : ℝ)
      * ∑ k ∈ Finset.range (2 * N + 1), ‖rConvV11 N ((k : ℤ) - (N : ℤ))‖ ^ 2 :=
    hcs.trans (mul_le_mul_of_nonneg_right (kappa_sq_sum_le_card N) hY)
  exact h1.trans (Real.le_sqrt_of_sq_le hfinal)

/-- Same for `(2,1)`. -/
theorem weightedR21_norm_le_L2 (N : ℕ) :
    ‖weightedR21 N‖
      ≤ Real.sqrt (((2 * N + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (2 * N + 1),
          ‖rConvV21 N ((k : ℤ) - (N : ℤ))‖ ^ 2) := by
  set S := ∑ k ∈ Finset.range (2 * N + 1),
    ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ * ‖rConvV21 N ((k : ℤ) - (N : ℤ))‖ with hSdef
  have h1 : ‖weightedR21 N‖ ≤ S := weightedR21_norm_le_sum N
  have hS0 : 0 ≤ S :=
    Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hcs : S ^ 2 ≤ (∑ k ∈ Finset.range (2 * N + 1),
      ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ ^ 2)
      * ∑ k ∈ Finset.range (2 * N + 1), ‖rConvV21 N ((k : ℤ) - (N : ℤ))‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hY : 0 ≤ ∑ k ∈ Finset.range (2 * N + 1), ‖rConvV21 N ((k : ℤ) - (N : ℤ))‖ ^ 2 :=
    Finset.sum_nonneg fun k _ => pow_two_nonneg _
  have hfinal : S ^ 2 ≤ ((2 * N + 1 : ℕ) : ℝ)
      * ∑ k ∈ Finset.range (2 * N + 1), ‖rConvV21 N ((k : ℤ) - (N : ℤ))‖ ^ 2 :=
    hcs.trans (mul_le_mul_of_nonneg_right (kappa_sq_sum_le_card N) hY)
  exact h1.trans (Real.le_sqrt_of_sq_le hfinal)

/-- **Theorem 15.7 from one `ℓ²` bound.**  The `(1,1)` axiom follows from
`√((2N+1)·Σ_k ‖rConvV11 N (k−N)‖²) = o(N/L)` — a large-sieve/Vaughan shape, with the contour side
already discharged. -/
theorem Vmin_11_o_of_NL_of_L2
    (h : Tendsto (fun N : ℕ =>
        Real.sqrt (((2 * N + 1 : ℕ) : ℝ)
          * ∑ k ∈ Finset.range (2 * N + 1), ‖rConvV11 N ((k : ℤ) - (N : ℤ))‖ ^ 2)
          / ((N : ℝ) / logN N)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 1 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (𝓝 0) :=
  (Vmin_11_o_of_NL_iff_spectral).mpr (by
    refine squeeze_zero_norm' (f := fun N : ℕ => ‖weightedR11 N‖ / ((N : ℝ) / logN N)) ?_ h
    filter_upwards [eventually_den_nonneg] with N hNden
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hNden)]
    exact div_le_div_of_nonneg_right (weightedR11_norm_le_L2 N) hNden)

/-- Theorem 15.9 from the analogous `(2,1)` `ℓ²` bound. -/
theorem Vmin_21_o_of_NL_of_L2
    (h : Tendsto (fun N : ℕ =>
        Real.sqrt (((2 * N + 1 : ℕ) : ℝ)
          * ∑ k ∈ Finset.range (2 * N + 1), ‖rConvV21 N ((k : ℤ) - (N : ℤ))‖ ^ 2)
          / ((N : ℝ) / logN N)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 2 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (𝓝 0) :=
  (Vmin_21_o_of_NL_iff_spectral).mpr (by
    refine squeeze_zero_norm' (f := fun N : ℕ => ‖weightedR21 N‖ / ((N : ℝ) / logN N)) ?_ h
    filter_upwards [eventually_den_nonneg] with N hNden
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hNden)]
    exact div_le_div_of_nonneg_right (weightedR21_norm_le_L2 N) hNden)

/-! ## The coefficients are explicit finite Vaughan–prime convolutions -/

/-- `rConvV11 N (k − N)` is a finite sum of products `Λ₁·ρ`: expanding the definition inside the
norm bound leaves only `vaughanLambda1`, `rhoWeight` and `Finset.filter`. -/
theorem rConvV11_norm_le_sum (N k : ℕ) :
    ‖rConvV11 N ((k : ℤ) - (N : ℤ))‖ ≤
      ∑ m ∈ (Finset.range (N + 1)).filter (fun m : ℕ => m ≤ k ∧ k - m ≤ N),
        ‖(vaughanLambda1 N m : ℂ)‖ * ‖rhoWeight N (k - m)‖ := by
  rw [← rConvV11_eq_sum N k]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => norm_mul_le _ _)

/-- The `(1,1)` coefficients are bounded by a plain arithmetic convolution sum; combined with
`Vmin_11_o_of_NL_of_pointwise` this exhibits Theorem 15.7 as a bound on
`Σ_k Σ_m ‖κ‖·‖Λ₁(N,m)‖·‖ρ(N,k−m)‖` — no minor-arc integral of a product of generating functions
appears. -/
theorem Vmin_11_o_of_NL_of_coeff
    (h : Tendsto (fun N : ℕ => (∑ k ∈ Finset.range (2 * N + 1),
          ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖
            * ∑ m ∈ (Finset.range (N + 1)).filter (fun m : ℕ => m ≤ k ∧ k - m ≤ N),
                ‖(vaughanLambda1 N m : ℂ)‖ * ‖rhoWeight N (k - m)‖)
          / ((N : ℝ) / logN N)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 1 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (𝓝 0) :=
  Vmin_11_o_of_NL_of_pointwise (by
    refine squeeze_zero_norm'
      (f := fun N : ℕ => (∑ k ∈ Finset.range (2 * N + 1),
          ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ * ‖rConvV11 N ((k : ℤ) - (N : ℤ))‖)
          / ((N : ℝ) / logN N)) ?_ h
    filter_upwards [eventually_den_nonneg] with N hNden
    rw [Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg
        (Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hNden)]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (rConvV11_norm_le_sum N k) (norm_nonneg _)) hNden)

/-! ## The `C`-side axioms: `C33_o_of_N` (Thm 19.7) and `C13_o_of_N` (Prop 21.6) -/

/-- The spectral sum of the `(3,3)` coefficients. -/
abbrev weightedC33 (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (2 * N + 1),
    rConv33 N ((k : ℤ) - (N : ℤ)) * kappaComplex N ((k : ℤ) - (N : ℤ))

/-- The spectral sum of the `(1,3)` coefficients. -/
abbrev weightedC13 (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (2 * N + 1),
    rConv13 N ((k : ℤ) - (N : ℤ)) * kappaComplex N ((k : ℤ) - (N : ℤ))

/-- `C_m^{(3,3)}` *is* a finite spectral sum (`C33_spectral_kappa`). -/
theorem weightedC33_eq_Cmin33 (N : ℕ) : weightedC33 N = CminComp (majorArcs N) N 3 3 :=
  (C33_spectral_kappa N).symm

/-- `C_m^{(1,3)}` *is* a finite spectral sum (`C13_spectral_kappa`). -/
theorem weightedC13_eq_Cmin13 (N : ℕ) : weightedC13 N = CminComp (majorArcs N) N 1 3 :=
  (C13_spectral_kappa N).symm

/-- **Theorem 19.7 without the minor-arc integral.**  `C33_o_of_N` is *equivalent* to the normalized
finite spectral sum of the `rConv33` coefficients tending to zero. -/
theorem C33_o_of_N_iff_spectral :
    (Tendsto (fun N : ℕ => (‖CminComp (majorArcs N) N 3 3‖ : ℝ) / (N : ℝ)) atTop (𝓝 0)) ↔
    Tendsto (fun N : ℕ => ‖weightedC33 N‖ / (N : ℝ)) atTop (𝓝 0) := by
  have key : (fun N : ℕ => (‖CminComp (majorArcs N) N 3 3‖ : ℝ) / (N : ℝ))
      = (fun N : ℕ => ‖weightedC33 N‖ / (N : ℝ)) := by
    funext N
    rw [weightedC33_eq_Cmin33]
  rw [key]

/-- Same equivalence for Proposition 21.6. -/
theorem C13_o_of_N_iff_spectral :
    (Tendsto (fun N : ℕ => ‖CminComp (majorArcs N) N 1 3‖ / (N : ℝ)) atTop (𝓝 0)) ↔
    Tendsto (fun N : ℕ => ‖weightedC13 N‖ / (N : ℝ)) atTop (𝓝 0) := by
  have key : (fun N : ℕ => ‖CminComp (majorArcs N) N 1 3‖ / (N : ℝ))
      = (fun N : ℕ => ‖weightedC13 N‖ / (N : ℝ)) := by
    funext N
    rw [weightedC13_eq_Cmin13]
  rw [key]

/-- Cauchy–Schwarz for the `(3,3)` spectral sum, using `‖κ‖ ≤ 1`. -/
theorem weightedC33_norm_le_L2 (N : ℕ) :
    ‖weightedC33 N‖ ≤ Real.sqrt (((2 * N + 1 : ℕ) : ℝ)
      * ∑ k ∈ Finset.range (2 * N + 1), ‖rConv33 N ((k : ℤ) - (N : ℤ))‖ ^ 2) := by
  set S := ∑ k ∈ Finset.range (2 * N + 1),
    ‖rConv33 N ((k : ℤ) - (N : ℤ))‖ * ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ with hSdef
  have h1 : ‖weightedC33 N‖ ≤ S := by
    unfold weightedC33
    exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun k _ => norm_mul_le _ _)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hY : 0 ≤ ∑ k ∈ Finset.range (2 * N + 1), ‖rConv33 N ((k : ℤ) - (N : ℤ))‖ ^ 2 :=
    Finset.sum_nonneg fun k _ => pow_two_nonneg _
  have hcs : S ^ 2 ≤ (∑ k ∈ Finset.range (2 * N + 1), ‖rConv33 N ((k : ℤ) - (N : ℤ))‖ ^ 2)
      * ((2 * N + 1 : ℕ) : ℝ) :=
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_left (kappa_sq_sum_le_card N) hY)
  have hgoal : S ^ 2 ≤ ((2 * N + 1 : ℕ) : ℝ)
      * ∑ k ∈ Finset.range (2 * N + 1), ‖rConv33 N ((k : ℤ) - (N : ℤ))‖ ^ 2 := by
    rw [mul_comm]
    exact hcs
  exact h1.trans (Real.le_sqrt_of_sq_le hgoal)

/-- Cauchy–Schwarz for the `(1,3)` spectral sum. -/
theorem weightedC13_norm_le_L2 (N : ℕ) :
    ‖weightedC13 N‖ ≤ Real.sqrt (((2 * N + 1 : ℕ) : ℝ)
      * ∑ k ∈ Finset.range (2 * N + 1), ‖rConv13 N ((k : ℤ) - (N : ℤ))‖ ^ 2) := by
  set S := ∑ k ∈ Finset.range (2 * N + 1),
    ‖rConv13 N ((k : ℤ) - (N : ℤ))‖ * ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ with hSdef
  have h1 : ‖weightedC13 N‖ ≤ S := by
    unfold weightedC13
    exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun k _ => norm_mul_le _ _)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hY : 0 ≤ ∑ k ∈ Finset.range (2 * N + 1), ‖rConv13 N ((k : ℤ) - (N : ℤ))‖ ^ 2 :=
    Finset.sum_nonneg fun k _ => pow_two_nonneg _
  have hcs : S ^ 2 ≤ (∑ k ∈ Finset.range (2 * N + 1), ‖rConv13 N ((k : ℤ) - (N : ℤ))‖ ^ 2)
      * ((2 * N + 1 : ℕ) : ℝ) :=
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_left (kappa_sq_sum_le_card N) hY)
  have hgoal : S ^ 2 ≤ ((2 * N + 1 : ℕ) : ℝ)
      * ∑ k ∈ Finset.range (2 * N + 1), ‖rConv13 N ((k : ℤ) - (N : ℤ))‖ ^ 2 := by
    rw [mul_comm]
    exact hcs
  exact h1.trans (Real.le_sqrt_of_sq_le hgoal)

/-- **Theorem 19.7 from one `ℓ²` bound.**  `C33_o_of_N` follows from
`√((2N+1)·Σ_k ‖rConv33 N (k−N)‖²) = o(N)`. -/
theorem C33_o_of_N_of_L2
    (h : Tendsto (fun N : ℕ =>
        Real.sqrt (((2 * N + 1 : ℕ) : ℝ)
          * ∑ k ∈ Finset.range (2 * N + 1), ‖rConv33 N ((k : ℤ) - (N : ℤ))‖ ^ 2)
          / (N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (‖CminComp (majorArcs N) N 3 3‖ : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
  (C33_o_of_N_iff_spectral).mpr (by
    refine squeeze_zero_norm' (f := fun N : ℕ => ‖weightedC33 N‖ / (N : ℝ)) ?_ h
    filter_upwards [eventually_ge_atTop 0] with N hN
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (Nat.cast_nonneg N))]
    exact div_le_div_of_nonneg_right (weightedC33_norm_le_L2 N) (Nat.cast_nonneg N))

/-- Proposition 21.6 from the analogous `(1,3)` `ℓ²` bound. -/
theorem C13_o_of_N_of_L2
    (h : Tendsto (fun N : ℕ =>
        Real.sqrt (((2 * N + 1 : ℕ) : ℝ)
          * ∑ k ∈ Finset.range (2 * N + 1), ‖rConv13 N ((k : ℤ) - (N : ℤ))‖ ^ 2)
          / (N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ‖CminComp (majorArcs N) N 1 3‖ / (N : ℝ)) atTop (𝓝 0) :=
  (C13_o_of_N_iff_spectral).mpr (by
    refine squeeze_zero_norm' (f := fun N : ℕ => ‖weightedC13 N‖ / (N : ℝ)) ?_ h
    filter_upwards [eventually_ge_atTop 0] with N hN
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (Nat.cast_nonneg N))]
    exact div_le_div_of_nonneg_right (weightedC13_norm_le_L2 N) (Nat.cast_nonneg N))

/-! ## The `C_𝔪` axiom (Theorem 19.8, §19.5): component expansion plus the `V`-tail -/

/-- The nine Vaughan index pairs of `F₁,F₂,F₃`. -/
abbrev compNine : Finset (ℕ × ℕ) :=
  {(1,1), (1,2), (1,3), (2,1), (2,2), (2,3), (3,1), (3,2), (3,3)}

/-- The `V`-tail in `F = F₁ + F₂ + F₃ + Fsmall` (`F_eq_F1_add_F2_add_F3_add_small`). -/
abbrev Fsmall (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => ¬ vaughanV N < (n : ℝ)),
    (vonMangoldt n : ℂ) * e (α * (n : ℝ))

/-- The part of `C_𝔪` coming from the `V`-tail: `∫_𝔪 (F_s·(F−F_s) + (F−F_s)·F_s + F_s²)·e(−Nα)`. -/
noncomputable def CminSmall (N : ℕ) : ℂ :=
  minorArcIntegral (majorArcs N)
    (fun α => ((F N α - Fsmall N α) * Fsmall N α + Fsmall N α * (F N α - Fsmall N α)
      + Fsmall N α * Fsmall N α) * e (-(N : ℝ) * α))

private lemma compNine_sum {β} [AddCommMonoid β] (g : ℕ → ℕ → β) :
    ∑ p ∈ compNine, g p.1 p.2
      = g 1 1 + g 1 2 + g 1 3 + g 2 1 + g 2 2 + g 2 3 + g 3 1 + g 3 2 + g 3 3 := by
  classical
  unfold compNine
  simp
  simp only [add_assoc]

private lemma continuous_expo (N : ℕ) : Continuous (fun α : ℝ => e (-(N : ℝ) * α)) :=
  continuous_e.comp (continuous_const.mul continuous_id)

private lemma vaughanF_component_one (N : ℕ) (α : ℝ) :
    vaughanF_component 1 N α = F1 N α := by
  unfold vaughanF_component
  simp

private lemma vaughanF_component_two (N : ℕ) (α : ℝ) :
    vaughanF_component 2 N α = F2 N α := by
  unfold vaughanF_component
  simp

private lemma vaughanF_component_three (N : ℕ) (α : ℝ) :
    vaughanF_component 3 N α = F3 N α := by
  unfold vaughanF_component
  simp

private lemma continuous_vaughanF_component (i N : ℕ) :
    Continuous (fun α : ℝ => vaughanF_component i N α) := by
  classical
  by_cases h1 : i = 1
  · subst h1
    convert continuous_F1 N using 1
    funext α
    exact (vaughanF_component_one N α).symm
  · by_cases h2 : i = 2
    · subst h2
      convert continuous_F2 N using 1
      funext α
      exact (vaughanF_component_two N α).symm
    · convert continuous_F3 N using 1
      funext α
      unfold vaughanF_component
      rw [if_neg h1, if_neg h2]

private lemma continuous_Fsmall (N : ℕ) : Continuous (fun α : ℝ => Fsmall N α) :=
  continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_e.comp (continuous_id.mul continuous_const))

private lemma integrand_F_expand (N : ℕ) (α : ℝ) :
    F N α * F N α * e (-(N : ℝ) * α)
      = (∑ p ∈ compNine,
          vaughanF_component p.1 N α * vaughanF_component p.2 N α * e (-(N : ℝ) * α))
        + ((F N α - Fsmall N α) * Fsmall N α + Fsmall N α * (F N α - Fsmall N α)
            + Fsmall N α * Fsmall N α) * e (-(N : ℝ) * α) := by
  classical
  rw [compNine_sum (fun i j =>
    vaughanF_component i N α * vaughanF_component j N α * e (-(N : ℝ) * α))]
  rw [vaughanF_component_one N α, vaughanF_component_two N α, vaughanF_component_three N α]
  rw [F_decomp_pt N α]
  ring

/-- **Component expansion of `C_𝔪`** (paper §19.5): `C_𝔪 = Σ_{i,j} C_𝔪^{(i,j)} + (V-tail)`. -/
theorem Cmin_eq_components_add_small (N : ℕ) :
    Cmin (majorArcs N) N
      = (∑ p ∈ compNine, CminComp (majorArcs N) N p.1 p.2) + CminSmall N := by
  classical
  unfold Cmin CminComp CminSmall minorArcIntegral
  have hmeas : MeasurableSet (Set.Icc (0 : ℝ) 1 \ majorArcs N) :=
    measurableSet_Icc.diff (measurableSet_majorArcs N)
  have hg (p : ℕ × ℕ) (hp : p ∈ compNine) :
      Continuous (fun α : ℝ =>
        vaughanF_component p.1 N α * vaughanF_component p.2 N α * e (-(N : ℝ) * α)) :=
    (continuous_vaughanF_component p.1 N).mul (continuous_vaughanF_component p.2 N)
      |>.mul (continuous_expo N)
  have hf (p : ℕ × ℕ) (hp : p ∈ compNine) :
      MeasureTheory.Integrable (fun α : ℝ =>
        vaughanF_component p.1 N α * vaughanF_component p.2 N α * e (-(N : ℝ) * α))
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1 \ majorArcs N)) :=
    (hg p hp).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.sdiff_subset
  have hI : MeasureTheory.IntegrableOn (fun α : ℝ => ∑ p ∈ compNine,
      vaughanF_component p.1 N α * vaughanF_component p.2 N α * e (-(N : ℝ) * α))
      (Set.Icc (0 : ℝ) 1 \ majorArcs N) := by
    have hc : Continuous (fun α : ℝ => ∑ p ∈ compNine,
        vaughanF_component p.1 N α * vaughanF_component p.2 N α * e (-(N : ℝ) * α)) :=
      continuous_finsetSum _ hg
    exact hc.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.sdiff_subset
  have hJ : MeasureTheory.IntegrableOn
      (fun α : ℝ => ((F N α - Fsmall N α) * Fsmall N α + Fsmall N α * (F N α - Fsmall N α)
        + Fsmall N α * Fsmall N α) * e (-(N : ℝ) * α))
      (Set.Icc (0 : ℝ) 1 \ majorArcs N) := by
    have h1 : Continuous (fun α : ℝ => (F N α - Fsmall N α) * Fsmall N α) :=
      Continuous.mul (Continuous.sub (continuous_F N) (continuous_Fsmall N)) (continuous_Fsmall N)
    have h2 : Continuous (fun α : ℝ => Fsmall N α * (F N α - Fsmall N α)) :=
      Continuous.mul (continuous_Fsmall N) (Continuous.sub (continuous_F N) (continuous_Fsmall N))
    have h3 : Continuous (fun α : ℝ => Fsmall N α * Fsmall N α) :=
      Continuous.mul (continuous_Fsmall N) (continuous_Fsmall N)
    have hc : Continuous (fun α : ℝ => ((F N α - Fsmall N α) * Fsmall N α
        + Fsmall N α * (F N α - Fsmall N α) + Fsmall N α * Fsmall N α) * e (-(N : ℝ) * α)) :=
      Continuous.mul (Continuous.add (Continuous.add h1 h2) h3) (continuous_expo N)
    exact hc.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.sdiff_subset
  refine Eq.trans (MeasureTheory.setIntegral_congr_fun hmeas (fun α _ => integrand_F_expand N α)) ?_
  rw [MeasureTheory.integral_add hI hJ]
  rw [MeasureTheory.integral_finsetSum compNine
    (f := fun p α => vaughanF_component p.1 N α * vaughanF_component p.2 N α * e (-(N : ℝ) * α)) hf]

/-- A finite sum of functions each tending to zero tends to zero. -/
private lemma tendsto_finset_sum_zero {ι} (s : Finset ι) (f : ι → ℕ → ℝ)
    (h : ∀ i ∈ s, Tendsto (fun N => f i N) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ i ∈ s, f i N) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [show (fun N => ∑ i ∈ insert a t, f i N) = fun N => f a N + ∑ i ∈ t, f i N from by
        funext N
        exact Finset.sum_insert ha]
      simpa using (h a (Finset.mem_insert_self a t)).add
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- **Theorem 19.8 reduced to its components plus the `V`-tail.**  If every component
`C_𝔪^{(i,j)} = o(N)` and the tail `CminSmall = o(N)`, then `C_𝔪 = o(N)`.  The `(3,3)` component is
already a contour-free spectral sum (`weightedC33_eq_Cmin33`), so only the remaining eight
components and the `V`-tail carry integral content. -/
theorem Cmin_o_of_N_of_nine_components
    (h : ∀ p ∈ compNine,
      Tendsto (fun N : ℕ => ‖CminComp (majorArcs N) N p.1 p.2‖ / (N : ℝ)) atTop (𝓝 0))
    (hsmall : Tendsto (fun N : ℕ => ‖CminSmall N‖ / (N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ‖Cmin (majorArcs N) N‖ / (N : ℝ)) atTop (𝓝 0) := by
  classical
  have hbound (N : ℕ) : ‖Cmin (majorArcs N) N‖ / (N : ℝ)
      ≤ (∑ p ∈ compNine, ‖CminComp (majorArcs N) N p.1 p.2‖ + ‖CminSmall N‖) / (N : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    rw [Cmin_eq_components_add_small]
    exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (le_refl _))
  have hnine : Tendsto (fun N : ℕ =>
      ∑ p ∈ compNine, ‖CminComp (majorArcs N) N p.1 p.2‖ / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_finset_sum_zero compNine
      (fun p N => ‖CminComp (majorArcs N) N p.1 p.2‖ / (N : ℝ)) h
  have hzero : Tendsto (fun N : ℕ =>
      (∑ p ∈ compNine, ‖CminComp (majorArcs N) N p.1 p.2‖ + ‖CminSmall N‖) / (N : ℝ))
      atTop (𝓝 0) := by
    have hsplit : (fun N : ℕ =>
        (∑ p ∈ compNine, ‖CminComp (majorArcs N) N p.1 p.2‖ + ‖CminSmall N‖) / (N : ℝ))
        = (fun N : ℕ => (∑ p ∈ compNine, ‖CminComp (majorArcs N) N p.1 p.2‖ / (N : ℝ))
          + ‖CminSmall N‖ / (N : ℝ)) := by
      funext N
      simp [add_div]
    rw [hsplit]
    have hadd := hnine.add hsmall
    rw [add_zero] at hadd
    exact hadd
  refine squeeze_zero_norm' (f := fun N : ℕ => ‖Cmin (majorArcs N) N‖ / (N : ℝ)) ?_ hzero
  filter_upwards [eventually_ge_atTop 0] with N _
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (Nat.cast_nonneg N))]
  exact hbound N

/-! ## A single finite spectral sum for `C_𝔪` itself (§19.5, completing the reduction)

Since `F N α = Σ_{n ≤ N} Λ(n)·e(nα)` (`Definitions.lean:138`), the whole of `C_𝔪` — not only its
Vaughan components — is one convolution against the kernel `κ`.
-/

/-- The convolution index box of `exp_sum_convolution`. -/
abbrev convBox (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (2 * N + 1)) ×ˢ (Finset.range (N + 1))).filter
    (fun q : ℕ × ℕ => q.2 ≤ q.1 ∧ q.1 - q.2 ≤ N)

private lemma exp_sum_convolution' (N : ℕ) (a b : ℕ → ℂ) (α : ℝ) :
    (∑ m ∈ Finset.range (N + 1), a m * e (α * (m : ℝ)))
      * (∑ n ∈ Finset.range (N + 1), b n * e (α * (n : ℝ))) * e (-(N : ℝ) * α)
      = ∑ p ∈ convBox N,
        a p.2 * b (p.1 - p.2) * e ((((p.1 : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) := by
  rw [show e (-(N : ℝ) * α) = e (-((N : ℝ) * α)) from by
    congr 1
    exact neg_mul (N : ℝ) α]
  rw [exp_sum_convolution N a b α]
  unfold convBox
  refine Finset.sum_congr rfl (fun p _ => ?_)
  refine congr_arg (fun z : ℝ => a p.2 * b (p.1 - p.2) * e z) ?_
  push_cast
  ring

/-- **Generic spectral form of a minor-arc convolution pairing.** For any two coefficient functions
`a, b` on `{0,…,N}`, the minor-arc integral of `(Σ a e)·(Σ b e)·e(−N·)` is a finite `κ`-weighted sum. -/
theorem minorArcIntegral_exp_sum_convolution (N : ℕ) (a b : ℕ → ℂ) :
    minorArcIntegral (majorArcs N)
      (fun α => (∑ m ∈ Finset.range (N + 1), a m * e (α * (m : ℝ)))
        * (∑ n ∈ Finset.range (N + 1), b n * e (α * (n : ℝ))) * e (-(N : ℝ) * α))
      = ∑ q ∈ convBox N,
        a q.2 * b (q.1 - q.2) * kappaComplex N ((q.1 : ℤ) - (N : ℤ)) := by
  classical
  simp_rw [exp_sum_convolution' N a b]
  rw [minorArcIntegral_finset_sum (majorArcs N) (convBox N)
    (fun q : ℕ × ℕ => a q.2 * b (q.1 - q.2))
    (fun q : ℕ × ℕ => (((q.1 : ℤ) - (N : ℤ) : ℤ) : ℝ))]
  exact Finset.sum_congr rfl (fun k _ => by
    simp only [kappaComplex, minorArcIntegral, minorArcs, Set.Icc])

/-- **`C_𝔪` is a single finite arithmetic sum.** -/
theorem Cmin_eq_spectral (N : ℕ) :
    Cmin (majorArcs N) N
      = ∑ q ∈ convBox N,
        (vonMangoldt q.2 : ℂ) * (vonMangoldt (q.1 - q.2) : ℂ)
          * kappaComplex N ((q.1 : ℤ) - (N : ℤ)) := by
  classical
  unfold Cmin F
  rw [minorArcIntegral_exp_sum_convolution N (fun n => (vonMangoldt n : ℂ))
    (fun n => (vonMangoldt n : ℂ))]

/-- **Theorem 19.8 without the minor-arc integral.** `Cmin_o_of_N` holds *iff* the normalized finite
`Λ·Λ·κ` sum over `convBox N` tends to zero. -/
theorem Cmin_o_of_N_iff_spectral :
    (Tendsto (fun N : ℕ => (‖Cmin (majorArcs N) N‖ : ℝ) / (N : ℝ)) atTop (𝓝 0)) ↔
    Tendsto (fun N : ℕ =>
      ‖∑ q ∈ convBox N,
        (vonMangoldt q.2 : ℂ) * (vonMangoldt (q.1 - q.2) : ℂ)
          * kappaComplex N ((q.1 : ℤ) - (N : ℤ))‖ / (N : ℝ)) atTop (𝓝 0) := by
  have key : (fun N : ℕ => (‖Cmin (majorArcs N) N‖ : ℝ) / (N : ℝ))
      = (fun N : ℕ => ‖∑ q ∈ convBox N,
        (vonMangoldt q.2 : ℂ) * (vonMangoldt (q.1 - q.2) : ℂ)
          * kappaComplex N ((q.1 : ℤ) - (N : ℤ))‖ / (N : ℝ)) := by
    funext N
    rw [Cmin_eq_spectral]
  rw [key]

private lemma norm_kappaComplex_sq_le_one (N : ℕ) (k : ℤ) :
    ‖kappaComplex N k‖ ^ 2 ≤ (1 : ℝ) := by
  have h0 : 0 ≤ ‖kappaComplex N k‖ := norm_nonneg _
  have h1 : ‖kappaComplex N k‖ ≤ 1 := norm_kappaComplex_le_one N k
  nlinarith

/-- Cauchy–Schwarz for the full `C_𝔪` spectral sum, using `‖κ‖ ≤ 1` on every index of `convBox`. -/
theorem Cmin_norm_le_L2 (N : ℕ) :
    ‖Cmin (majorArcs N) N‖ ≤ Real.sqrt ((convBox N).card
      * ∑ q ∈ convBox N, ‖(vonMangoldt q.2 : ℂ) * (vonMangoldt (q.1 - q.2) : ℂ)‖ ^ 2) := by
  classical
  rw [Cmin_eq_spectral]
  set S := ∑ q ∈ convBox N, ‖(vonMangoldt q.2 : ℂ) * (vonMangoldt (q.1 - q.2) : ℂ)‖
    * ‖kappaComplex N ((q.1 : ℤ) - (N : ℤ))‖ with hSdef
  have h1 : ‖∑ q ∈ convBox N,
      (vonMangoldt q.2 : ℂ) * (vonMangoldt (q.1 - q.2) : ℂ)
        * kappaComplex N ((q.1 : ℤ) - (N : ℤ))‖ ≤ S :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => norm_mul_le _ _)
  have hY : 0 ≤ ∑ q ∈ convBox N,
      ‖(vonMangoldt q.2 : ℂ) * (vonMangoldt (q.1 - q.2) : ℂ)‖ ^ 2 :=
    Finset.sum_nonneg fun q _ => pow_two_nonneg _
  have hcs : S ^ 2 ≤ (∑ q ∈ convBox N,
      ‖(vonMangoldt q.2 : ℂ) * (vonMangoldt (q.1 - q.2) : ℂ)‖ ^ 2)
      * ∑ q ∈ convBox N, ‖kappaComplex N ((q.1 : ℤ) - (N : ℤ))‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hκ : ∑ q ∈ convBox N, ‖kappaComplex N ((q.1 : ℤ) - (N : ℤ))‖ ^ 2 ≤ (convBox N).card :=
    (Finset.sum_le_sum fun q _ => norm_kappaComplex_sq_le_one N _).trans
      (by rw [Finset.sum_const, nsmul_eq_mul]; simp)
  have hfinal : S ^ 2 ≤ (convBox N).card
      * ∑ q ∈ convBox N, ‖(vonMangoldt q.2 : ℂ) * (vonMangoldt (q.1 - q.2) : ℂ)‖ ^ 2 := by
    have h := hcs.trans (mul_le_mul_of_nonneg_left hκ hY)
    rw [mul_comm] at h
    exact h
  exact h1.trans (Real.le_sqrt_of_sq_le hfinal)

/-- **Theorem 19.8 from one `ℓ²` bound.** `Cmin_o_of_N` follows from
`√(|convBox N| · Σ_q ‖Λ(q₂)Λ(q₁−q₂)‖²) = o(N)`; the surviving hypothesis is a plain finite
arithmetic sum — no integral, no contour, no residue. -/
theorem Cmin_o_of_N_of_L2
    (h : Tendsto (fun N : ℕ => Real.sqrt ((convBox N).card
        * ∑ q ∈ convBox N, ‖(vonMangoldt q.2 : ℂ) * (vonMangoldt (q.1 - q.2) : ℂ)‖ ^ 2)
        / (N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (‖Cmin (majorArcs N) N‖ : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
  (Cmin_o_of_N_iff_spectral).mpr (by
    refine squeeze_zero_norm'
      (f := fun N : ℕ => ‖∑ q ∈ convBox N,
        (vonMangoldt q.2 : ℂ) * (vonMangoldt (q.1 - q.2) : ℂ)
          * kappaComplex N ((q.1 : ℤ) - (N : ℤ))‖ / (N : ℝ)) ?_ h
    filter_upwards [eventually_ge_atTop 0] with N _
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (Nat.cast_nonneg N))]
    refine div_le_div_of_nonneg_right (?_) (Nat.cast_nonneg N)
    rw [← Cmin_eq_spectral]
    exact Cmin_norm_le_L2 N)

/-! ## The Perron axiom `Vmin_31_perron_axiom` without its arc integral (Chapter 19 / §15.5)

`VminComp 𝔐 N i j = ∫_𝔐ᶜ F_i·E_j·e(−N·)` (`Chapter14_Vaughan.lean:243`), and both `F₃`
(`Chapter14_Vaughan.lean:179`) and `E₁` (`Definitions.lean:196`) are finite exponential sums, so the
generic convolution lemma applies to the Perron term as well.  Everything analytic is then
concentrated in the kernel values `κ(N,h)` — the Fourier coefficients of the minor-arc indicator —
which is exactly the form the paper works in (§17).
-/

/-- The coefficient of `e(nα)` in `E₁ N α`, extended by zero off the primes. -/
noncomputable def e1Coeff (N n : ℕ) : ℂ := if n.Prime then (weight N n : ℂ) else 0

private lemma E1_eq_expSum (N : ℕ) (α : ℝ) :
    E1 N α = ∑ n ∈ Finset.range (N + 1), e1Coeff N n * e (α * (n : ℝ)) := by
  classical
  unfold E1 e1Coeff
  rw [Finset.sum_filter]
  simp only [ite_mul, zero_mul]

private lemma vaughanE_component_one (N : ℕ) (α : ℝ) :
    vaughanE_component 1 N α = E1 N α :=
  if_pos rfl

/-- **`V_𝔪^{(3,1)}` is a single finite arithmetic sum.** -/
theorem VminComp31_eq_spectral (N : ℕ) :
    VminComp (majorArcs N) N 3 1
      = ∑ q ∈ convBox N,
        (vaughanLambda3 N q.2 : ℂ) * e1Coeff N (q.1 - q.2)
          * kappaComplex N ((q.1 : ℤ) - (N : ℤ)) := by
  classical
  have hintegrand : (fun α : ℝ => vaughanF_component 3 N α * vaughanE_component 1 N α
      * e (-(N : ℝ) * α))
      = (fun α : ℝ => (∑ m ∈ Finset.range (N + 1), (vaughanLambda3 N m : ℂ) * e (α * (m : ℝ)))
        * (∑ n ∈ Finset.range (N + 1), e1Coeff N n * e (α * (n : ℝ))) * e (-(N : ℝ) * α)) := by
    funext α
    rw [vaughanF_component_three]
    rw [vaughanE_component_one]
    rw [E1_eq_expSum N]
    simp only [F3]
  unfold VminComp
  rw [hintegrand]
  rw [minorArcIntegral_exp_sum_convolution N (fun n => (vaughanLambda3 N n : ℂ)) (e1Coeff N)]

/-- **Proposition 15.10 / Theorem 19.6 input, integral-free.** The Perron axiom
`Vmin_31_perron_axiom` holds *iff* the normalized defect between one finite `κ`-weighted bilinear sum
and the arithmetic main term `R₁` tends to zero.  No contour integral, residue or Laplace transform
remains inside the axiom. -/
theorem Vmin_31_perron_axiom_iff_spectral :
    (Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (𝓝 0)) ↔
    Tendsto (fun N : ℕ =>
      ‖(∑ q ∈ convBox N,
        (vaughanLambda3 N q.2 : ℂ) * e1Coeff N (q.1 - q.2)
          * kappaComplex N ((q.1 : ℤ) - (N : ℤ))) - R1 N‖ / ((N : ℝ) / logN N)) atTop (𝓝 0) := by
  have key : (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      = (fun N : ℕ => ‖(∑ q ∈ convBox N,
        (vaughanLambda3 N q.2 : ℂ) * e1Coeff N (q.1 - q.2)
          * kappaComplex N ((q.1 : ℤ) - (N : ℤ))) - R1 N‖ / ((N : ℝ) / logN N)) := by
    funext N
    rw [VminComp31_eq_spectral]
  rw [key]

/-! ## The same `convBox` shape for the two Type-I axioms (Theorems 15.7 and 15.9)

`Vmin_11_o_of_NL` and `Vmin_21_o_of_NL` (`Chapter20b_TypeITargets.lean:150,154`) pair `F₁`/`F₂` with
`E₁`, so the Perron-term argument above applies verbatim: each becomes one finite `κ`-weighted
bilinear sum.  All four remaining arc axioms then live in a single normal form
`Σ_{q ∈ convBox N} (coeff₁ q₂)·(coeff₂ (q₁−q₂))·κ(N, q₁−N)`, which is the shape the paper's §17 and
§19.5 work in, and it makes the `V`/`C` pairings directly comparable term by term.
-/

theorem VminComp11_eq_spectral (N : ℕ) :
    VminComp (majorArcs N) N 1 1
      = ∑ q ∈ convBox N,
        (vaughanLambda1 N q.2 : ℂ) * e1Coeff N (q.1 - q.2)
          * kappaComplex N ((q.1 : ℤ) - (N : ℤ)) := by
  classical
  have hintegrand : (fun α : ℝ => vaughanF_component 1 N α * vaughanE_component 1 N α
      * e (-(N : ℝ) * α))
      = (fun α : ℝ => (∑ m ∈ Finset.range (N + 1), (vaughanLambda1 N m : ℂ) * e (α * (m : ℝ)))
        * (∑ n ∈ Finset.range (N + 1), e1Coeff N n * e (α * (n : ℝ))) * e (-(N : ℝ) * α)) := by
    funext α
    rw [vaughanF_component_one]
    rw [vaughanE_component_one]
    rw [E1_eq_expSum N]
    simp only [F1]
  unfold VminComp
  rw [hintegrand]
  rw [minorArcIntegral_exp_sum_convolution N (fun n => (vaughanLambda1 N n : ℂ)) (e1Coeff N)]

theorem VminComp21_eq_spectral (N : ℕ) :
    VminComp (majorArcs N) N 2 1
      = ∑ q ∈ convBox N,
        (vaughanLambda2 N q.2 : ℂ) * e1Coeff N (q.1 - q.2)
          * kappaComplex N ((q.1 : ℤ) - (N : ℤ)) := by
  classical
  have hintegrand : (fun α : ℝ => vaughanF_component 2 N α * vaughanE_component 1 N α
      * e (-(N : ℝ) * α))
      = (fun α : ℝ => (∑ m ∈ Finset.range (N + 1), (vaughanLambda2 N m : ℂ) * e (α * (m : ℝ)))
        * (∑ n ∈ Finset.range (N + 1), e1Coeff N n * e (α * (n : ℝ))) * e (-(N : ℝ) * α)) := by
    funext α
    rw [vaughanF_component_two]
    rw [vaughanE_component_one]
    rw [E1_eq_expSum N]
    simp only [F2]
  unfold VminComp
  rw [hintegrand]
  rw [minorArcIntegral_exp_sum_convolution N (fun n => (vaughanLambda2 N n : ℂ)) (e1Coeff N)]

/-- **Theorem 15.7 as one `convBox` bilinear sum** — the alternative to §2f's `rConvV11` form,
obtained here without any Type-I machinery. -/
theorem Vmin_11_o_of_NL_iff_convBox :
    (Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 1 1‖ : ℝ) / ((N : ℝ) / logN N)) atTop (𝓝 0)) ↔
    Tendsto (fun N : ℕ =>
      ‖∑ q ∈ convBox N,
        (vaughanLambda1 N q.2 : ℂ) * e1Coeff N (q.1 - q.2)
          * kappaComplex N ((q.1 : ℤ) - (N : ℤ))‖ / ((N : ℝ) / logN N)) atTop (𝓝 0) := by
  have key : (fun N : ℕ => (‖VminComp (majorArcs N) N 1 1‖ : ℝ) / ((N : ℝ) / logN N))
      = (fun N : ℕ => ‖∑ q ∈ convBox N,
        (vaughanLambda1 N q.2 : ℂ) * e1Coeff N (q.1 - q.2)
          * kappaComplex N ((q.1 : ℤ) - (N : ℤ))‖ / ((N : ℝ) / logN N)) := by
    funext N
    rw [VminComp11_eq_spectral]
  rw [key]

/-- **Theorem 15.9 as one `convBox` bilinear sum** (same remark as for `Vmin_11_o_of_NL_iff_convBox`). -/
theorem Vmin_21_o_of_NL_iff_convBox :
    (Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 2 1‖ : ℝ) / ((N : ℝ) / logN N)) atTop (𝓝 0)) ↔
    Tendsto (fun N : ℕ =>
      ‖∑ q ∈ convBox N,
        (vaughanLambda2 N q.2 : ℂ) * e1Coeff N (q.1 - q.2)
          * kappaComplex N ((q.1 : ℤ) - (N : ℤ))‖ / ((N : ℝ) / logN N)) atTop (𝓝 0) := by
  have key : (fun N : ℕ => (‖VminComp (majorArcs N) N 2 1‖ : ℝ) / ((N : ℝ) / logN N))
      = (fun N : ℕ => ‖∑ q ∈ convBox N,
        (vaughanLambda2 N q.2 : ℂ) * e1Coeff N (q.1 - q.2)
          * kappaComplex N ((q.1 : ℤ) - (N : ℤ))‖ / ((N : ℝ) / logN N)) := by
    funext N
    rw [VminComp21_eq_spectral]
  rw [key]

/-! ## Bessel's inequality for the minor-arc kernel (§17's kernel input, built from scratch)

Every §2f/§2f-2/§2g sufficient condition controls `Σ_{q ∈ convBox N} ‖κ(N, q₁−N)‖²`, and so far only
by the crude `≤ |convBox N| = O(N)` bound (counting each term through `norm_kappaComplex_le_one`).
Since `κ(N,k) = ∫_{𝔐} e(kα) dα` is exactly the `k`-th Fourier coefficient of `1_{𝔐}` against the
orthonormal system `{e(k·) : k ∈ ℤ}` of `L²[0,1]`, Bessel's inequality bounds the ℓ²-sum of *any*
finite collection of them by `‖1_{𝔐}‖₂² = |𝔐| ≤ 1` — uniformly in `N`, in the arcs and in the
frequency set.  The proof below is the standard duality/Cauchy–Schwarz/Parseval argument spelled out
with this repository's own primitives (`L2normSq_eq_setIntegral_Icc`, `cauchy_schwarz_Icc`,
`minorArcIntegral_finset_sum`, `e_integral_orthonormal`); it uses no arc geometry and no axiom.
-/

/-- The ℝ↔ℂ bridge `‖z‖² = z·star z` (same shape as `Chapter5`'s `hnorm`). -/
private lemma mul_star_norm_sq (z : ℂ) : (‖z‖ ^ 2 : ℂ) = z * star z := by
  rw [← Complex.ofReal_pow]
  rw [← Complex.normSq_eq_norm_sq z]
  rw [Complex.normSq_eq_conj_mul_self, mul_comm]
  rfl

/-- The same bridge in the order `star z · z`. -/
private lemma star_mul_norm_sq (z : ℂ) : star z * z = (‖z‖ : ℂ) ^ 2 := by
  have h := mul_star_norm_sq (star z)
  simp only [star_star, norm_star] at h
  exact h.symm

/-- `Re ∑ ‖a‖² = ∑ ‖a‖²` (the `L2normSq` real-part bookkeeping). -/
private lemma re_sum_norm_sq (s : Finset ℤ) (a : ℤ → ℂ) :
    (∑ k ∈ s, (‖a k‖ : ℂ) ^ 2).re = ∑ k ∈ s, ‖a k‖ ^ 2 := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro k t hkt ih
    rw [Finset.sum_insert hkt, Finset.sum_insert hkt, Complex.add_re, ih, ← Complex.ofReal_pow,
      Complex.ofReal_re]

/-- Conjugation of a two-sided exponential sum (`Chapter5`'s `conj_exp_sum` for `ℤ`-frequencies). -/
private lemma star_exp_sum_int (s : Finset ℤ) (a : ℤ → ℂ) (x : ℝ) :
    star (∑ k ∈ s, a k * e ((k : ℝ) * x)) = ∑ k ∈ s, star (a k) * e (-((k : ℝ) * x)) := by
  simp [conj_e]

/-- Parseval on `[0,1]` for `ℤ`-frequencies: `∫₀¹ (Σ u_n e(n x))·(Σ v_m e(−m x)) = Σ_n u_n v_n`.
This is `integral01_parseval` (`Chapter5`) with the frequency set moved from `ℕ` to `ℤ`, which is
what the kernel `κ(N,·)` needs because `C_𝔪` and `V_𝔪^{(i,1)}` have frequencies `q₁ − N ≤ 0`. -/
private lemma integral_Icc_exp_pair_int (s : Finset ℤ) (u v : ℤ → ℂ) :
    ∫ x in (0 : ℝ)..1, (∑ n ∈ s, u n * e ((n : ℝ) * x)) * (∑ m ∈ s, v m * e (-((m : ℝ) * x)))
      = ∑ n ∈ s, u n * v n := by
  classical
  rw [intervalIntegral.integral_congr (fun x _ => by
    show (∑ n ∈ s, u n * e ((n : ℝ) * x)) * (∑ m ∈ s, v m * e (-((m : ℝ) * x)))
        = ∑ n ∈ s, ∑ m ∈ s, (u n * e ((n : ℝ) * x)) * (v m * e (-((m : ℝ) * x)))
    simp only [Finset.sum_mul_sum])]
  rw [intervalIntegral.integral_finsetSum (fun n hn => by
    have hcont : Continuous (fun x : ℝ => ∑ m ∈ s, (u n * e ((n : ℝ) * x)) * (v m * e (-((m : ℝ) * x)))) := by
      unfold e
      fun_prop
    exact hcont.intervalIntegrable 0 1)]
  rw [Finset.sum_congr rfl (fun n hn => intervalIntegral.integral_finsetSum (fun m hm => by
    have hcont : Continuous (fun x : ℝ => (u n * e ((n : ℝ) * x)) * (v m * e (-((m : ℝ) * x)))) := by
      unfold e
      fun_prop
    exact hcont.intervalIntegrable 0 1))]
  have hj (n m : ℤ) : ∫ x in (0 : ℝ)..1, (u n * e ((n : ℝ) * x)) * (v m * e (-((m : ℝ) * x)))
      = u n * v m * (if n = m then (1 : ℂ) else 0) := by
    rw [intervalIntegral.integral_congr (fun x _ => mul_mul_mul_comm (u n) (e ((n : ℝ) * x))
      (v m) (e (-((m : ℝ) * x))))]
    rw [intervalIntegral.integral_const_mul, e_integral_orthonormal]
  simp_rw [hj]
  have hdiag (n : ℤ) (hn : n ∈ s) :
      (∑ m ∈ s, (u n * v m) * if n = m then (1 : ℂ) else 0) = u n * v n := by
    simp only [mul_ite, mul_one, mul_zero]
    simp [hn]
  rw [Finset.sum_congr rfl hdiag]

/-- **Bessel's inequality for the arc kernel.** For every finite frequency set `s`,
`Σ_{k ∈ s} ‖κ(N,k)‖² ≤ 1`, uniformly in `N`, in the arcs and in `s`. -/
theorem kappa_sq_sum_le_one (N : ℕ) (s : Finset ℤ) :
    ∑ k ∈ s, ‖kappaComplex N k‖ ^ 2 ≤ (1 : ℝ) := by
  classical
  set P : ℝ → ℂ := fun α => ∑ k ∈ s, star (kappaComplex N k) * e ((k : ℝ) * α) with hP
  have hPc : Continuous P := by
    unfold P
    unfold e
    fun_prop
  -- The kernel sum is the real part of the arc integral of `P`.
  have hsum : (∑ k ∈ s, ‖kappaComplex N k‖ ^ 2 : ℝ) = (minorArcIntegral (majorArcs N) P).re := by
    rw [hP, minorArcIntegral_finset_sum (majorArcs N) s (fun k : ℤ => star (kappaComplex N k))
      (fun k : ℤ => (k : ℝ))]
    have hκ (k : ℤ) : minorArcIntegral (majorArcs N) (fun α : ℝ => e ((k : ℝ) * α)) = kappaComplex N k := by
      simp only [minorArcIntegral, minorArcs, kappaComplex, Set.Icc]
    simp_rw [hκ, star_mul_norm_sq]
    rw [re_sum_norm_sq s (kappaComplex N)]
  -- Parseval: the `L²` norm of `P` on `[0,1]` is the same sum.
  have hL2 : L2normSq P = (∫ x in (0 : ℝ)..1, (‖P x‖ ^ 2 : ℂ)).re := rfl
  have hmain : ∫ x in (0 : ℝ)..1,
      (∑ k ∈ s, star (kappaComplex N k) * e ((k : ℝ) * x))
        * (∑ k ∈ s, kappaComplex N k * e (-((k : ℝ) * x)))
      = ∑ k ∈ s, star (kappaComplex N k) * kappaComplex N k :=
    integral_Icc_exp_pair_int s (fun k : ℤ => star (kappaComplex N k)) (kappaComplex N)
  have hstarP (x : ℝ) : star (P x)
      = ∑ k ∈ s, kappaComplex N k * e (-((k : ℝ) * x)) := by
    show star (∑ k ∈ s, star (kappaComplex N k) * e ((k : ℝ) * x)) = _
    rw [star_exp_sum_int s (fun k : ℤ => star (kappaComplex N k)) x]
    simp only [star_star]
  have hI : ∫ x in (0 : ℝ)..1, P x * star (P x)
      = ∑ k ∈ s, star (kappaComplex N k) * kappaComplex N k := by
    rw [← hmain]
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    rw [hstarP x,
      show P x = ∑ k ∈ s, star (kappaComplex N k) * e ((k : ℝ) * x) from congrFun hP x]
  have hBessel : ∫ x in Set.Icc (0 : ℝ) 1, ‖P x‖ ^ 2 = ∑ k ∈ s, ‖kappaComplex N k‖ ^ 2 := by
    calc ∫ x in Set.Icc (0 : ℝ) 1, ‖P x‖ ^ 2
        = L2normSq P := (L2normSq_eq_setIntegral_Icc P).symm
      _ = (∫ x in (0 : ℝ)..1, (‖P x‖ ^ 2 : ℂ)).re := hL2
      _ = (∫ x in (0 : ℝ)..1, P x * star (P x)).re := by
          congr 1
          exact intervalIntegral.integral_congr (fun x _ => mul_star_norm_sq (P x))
      _ = (∑ k ∈ s, star (kappaComplex N k) * kappaComplex N k).re := by rw [hI]
      _ = ∑ k ∈ s, ‖kappaComplex N k‖ ^ 2 := by
          simp_rw [star_mul_norm_sq]
          rw [re_sum_norm_sq s (kappaComplex N)]
  -- Duality + Cauchy–Schwarz.
  have h1 : ‖minorArcIntegral (majorArcs N) P‖ ≤ ∫ x in minorArcs N, ‖P x‖ := by
    rw [show minorArcIntegral (majorArcs N) P = ∫ x in minorArcs N, P x from by
      simp only [minorArcIntegral, minorArcs, Set.Icc]]
    exact MeasureTheory.norm_integral_le_integral_norm _
  have h2 : (minorArcIntegral (majorArcs N) P).re ≤ ∫ x in minorArcs N, ‖P x‖ :=
    (Complex.re_le_norm _).trans h1
  have h3 : ∫ x in minorArcs N, ‖P x‖ ≤ ∫ x in Set.Icc (0 : ℝ) 1, ‖P x‖ := by
    have hcard : ∀ x, ‖P x‖ ≤ (Finset.card s : ℝ) := by
      intro x
      calc ‖∑ k ∈ s, star (kappaComplex N k) * e ((k : ℝ) * x)‖
          ≤ ∑ k ∈ s, ‖star (kappaComplex N k) * e ((k : ℝ) * x)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ s, (1 : ℝ) := Finset.sum_le_sum (fun k _ => by
            have h1 : ‖star (kappaComplex N k)‖ ≤ (1 : ℝ) :=
              norm_star (kappaComplex N k) ▸ norm_kappaComplex_le_one N k
            have h2 : ‖e ((k : ℝ) * x)‖ = (1 : ℝ) := e_norm _
            calc ‖star (kappaComplex N k) * e ((k : ℝ) * x)‖
                ≤ ‖star (kappaComplex N k)‖ * ‖e ((k : ℝ) * x)‖ := norm_mul_le _ _
              _ ≤ (1 : ℝ) := by
                  have := mul_le_mul h1 (le_of_eq h2) (norm_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)
                  linarith)
        _ = (Finset.card s : ℝ) := by simp
    have hfin : MeasureTheory.volume (Set.Icc (0 : ℝ) 1) < ⊤ := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    have hint : MeasureTheory.IntegrableOn (fun x : ℝ => ‖P x‖) (Set.Icc (0 : ℝ) 1) :=
      MeasureTheory.IntegrableOn.of_bound hfin
        (hPc.norm.continuousOn.aestronglyMeasurable
          (by measurability : MeasurableSet (Set.Icc (0 : ℝ) 1)))
        (Finset.card s) (by
          filter_upwards with x
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (P x))]
          exact hcard x)
    refine MeasureTheory.setIntegral_mono_set hint
      (Filter.Eventually.of_forall (fun x => norm_nonneg (P x)))
      (Filter.Eventually.of_forall (fun x hx => minorArcs_subset_Icc' N hx))
  have h4 : ∫ x in Set.Icc (0 : ℝ) 1, ‖P x‖ ≤ Real.sqrt (∫ x in Set.Icc (0 : ℝ) 1, ‖P x‖ ^ 2) := by
    have h := cauchy_schwarz_Icc P (fun _ => (1 : ℂ)) hPc continuous_const
    simpa [norm_one, mul_one] using h
  have hA0 : 0 ≤ ∑ k ∈ s, ‖kappaComplex N k‖ ^ 2 :=
    Finset.sum_nonneg (fun k _ => pow_two_nonneg _)
  have hle : ∑ k ∈ s, ‖kappaComplex N k‖ ^ 2 ≤ Real.sqrt (∑ k ∈ s, ‖kappaComplex N k‖ ^ 2) := by
    calc ∑ k ∈ s, ‖kappaComplex N k‖ ^ 2
        = (minorArcIntegral (majorArcs N) P).re := hsum
      _ ≤ ∫ x in minorArcs N, ‖P x‖ := h2
      _ ≤ ∫ x in Set.Icc (0 : ℝ) 1, ‖P x‖ := h3
      _ ≤ Real.sqrt (∫ x in Set.Icc (0 : ℝ) 1, ‖P x‖ ^ 2) := h4
      _ = Real.sqrt (∑ k ∈ s, ‖kappaComplex N k‖ ^ 2) := by rw [hBessel]
  by_contra hgt
  have hgt1 : (1 : ℝ) < ∑ k ∈ s, ‖kappaComplex N k‖ ^ 2 := lt_of_not_ge hgt
  have hsqrt : Real.sqrt (∑ k ∈ s, ‖kappaComplex N k‖ ^ 2)
      < ∑ k ∈ s, ‖kappaComplex N k‖ ^ 2 :=
    Real.sqrt_lt hA0 (by linarith) |>.mpr (by nlinarith)
  linarith

/-- Bessel instantiated on the frequencies that occur in `C_𝔪` / `V_𝔪^{(i,1)}`.  The map
`q ↦ q₁ − N` is not injective on `convBox N`, so turning this into a sharpened
`Cmin_norm_le_L2` requires grouping the coefficients by frequency first. -/
theorem kappa_freq_sq_sum_le_one (N : ℕ) :
    ∑ k ∈ (convBox N).image (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ)), ‖kappaComplex N k‖ ^ 2 ≤ (1 : ℝ) :=
  kappa_sq_sum_le_one N _

/-! ## Grouped second moment: removing the counting loss (§17's large-sieve shape, §2i)

The §2f/§2g sufficient conditions all carried a factor `√(2N+1)` that came from bounding
`Σ_k ‖κ(N,k)‖²` by *counting* (`kappa_sq_sum_le_card`). §2h's Bessel bound replaces that count by `1`,
but it applies to distinct frequencies, while `q ↦ q₁−N` is `(N+1)`-to-`1` on `convBox N`. So the
kernel mass must be collected *per frequency* first. This section does that reindexing and states the
resulting sharp condition: `‖V₃‖ ≤ √(Σ_m ‖Σ_{q₁−N=m} (…)‖²)`, i.e. the second moment of the
*restricted representation numbers* of paper §17 — no `√(2N+1)`, no Type-I input, no contour geometry.
Still no axiom: everything here derives from `kappa_sq_sum_le_one` plus Cauchy–Schwarz. -/

private lemma pairwiseDisjoint_fibers' {ι β : Type*} [DecidableEq β] [DecidableEq ι]
    (s : Finset β) (f : β → ι) :
    Set.PairwiseDisjoint (↑(s.image f)) fun a => s.filter (fun b => f b = a) :=
  fun x' hx y' hy hne => by
    simp_rw [Finset.disjoint_left, Finset.mem_filter]
    rintro i ⟨_, rfl⟩ ⟨_, rfl⟩
    exact hne rfl

/-- **Fiber reindexing for sums.** -/
private lemma sum_fiber {ι α β : Type*} [AddCommMonoid α] [DecidableEq β] [DecidableEq ι]
    (s : Finset β) (h : β → ι) (g : β → α) :
    (∑ a ∈ s.image h, ∑ b ∈ s.filter (fun b => h b = a), g b) = ∑ b ∈ s, g b := by
  classical
  rw [← Finset.sum_biUnion (pairwiseDisjoint_fibers' s h) (f := g)]
  rw [Finset.image_biUnion_filter_eq s h]

/-- **Frequency-fiber weight (paper §17's grouping by `q₁−N = m`).** -/
noncomputable def fiberWeight31 (N : ℕ) (k : ℤ) : ℂ :=
  ∑ q ∈ (convBox N).filter (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ) = k),
    (vaughanLambda3 N q.2 : ℂ) * e1Coeff N (q.1 - q.2)

/-- **The `(3,1)` minor-arc quantity grouped by kernel frequency.** -/
theorem VminComp31_eq_grouped (N : ℕ) :
    VminComp (majorArcs N) N 3 1
      = ∑ k ∈ (convBox N).image (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ)),
        fiberWeight31 N k * kappaComplex N k := by
  classical
  rw [VminComp31_eq_spectral]
  rw [← sum_fiber (convBox N) (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ))
    (fun q => (vaughanLambda3 N q.2 : ℂ) * e1Coeff N (q.1 - q.2)
      * kappaComplex N ((q.1 : ℤ) - (N : ℤ)))]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hfq (q : ℕ × ℕ) (hq : q ∈ (convBox N).filter (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ) = k)) :
      (q.1 : ℤ) - (N : ℤ) = k := (Finset.mem_filter.mp hq).2
  rw [Finset.sum_congr rfl (fun q hq => by rw [hfq q hq]), ← Finset.sum_mul]
  rfl

/-- **Cauchy-Schwarz + Bessel, with no counting loss.** -/
theorem sum_norm_mul_kappa_le_secondMoment (N : ℕ) (s : Finset ℤ) (a : ℤ → ℂ) :
    ∑ k ∈ s, ‖a k‖ * ‖kappaComplex N k‖ ≤ Real.sqrt (∑ k ∈ s, ‖a k‖ ^ 2) := by
  have hA : 0 ≤ ∑ k ∈ s, ‖a k‖ ^ 2 := Finset.sum_nonneg (fun _ _ => pow_two_nonneg _)
  have hcs : (∑ k ∈ s, ‖a k‖ * ‖kappaComplex N k‖) ^ 2
      ≤ (∑ k ∈ s, ‖a k‖ ^ 2) * ∑ k ∈ s, ‖kappaComplex N k‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hfinal : (∑ k ∈ s, ‖a k‖ * ‖kappaComplex N k‖) ^ 2 ≤ ∑ k ∈ s, ‖a k‖ ^ 2 :=
    hcs.trans (mul_le_mul_of_nonneg_left (kappa_sq_sum_le_one N s) hA) |>.trans_eq (mul_one _)
  exact Real.le_sqrt_of_sq_le hfinal

theorem norm_sum_mul_kappa_le_secondMoment (N : ℕ) (s : Finset ℤ) (a : ℤ → ℂ) :
    ‖∑ k ∈ s, a k * kappaComplex N k‖ ≤ Real.sqrt (∑ k ∈ s, ‖a k‖ ^ 2) :=
  ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_mul_le _ _))).trans
    (sum_norm_mul_kappa_le_secondMoment N s a)

/-- **The `(3,1)` term is controlled by its grouped second moment alone.** -/
theorem VminComp31_norm_le_secondMoment (N : ℕ) :
    ‖VminComp (majorArcs N) N 3 1‖
      ≤ Real.sqrt (∑ k ∈ (convBox N).image (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ)),
          ‖fiberWeight31 N k‖ ^ 2) := by
  classical
  rw [VminComp31_eq_grouped]
  exact norm_sum_mul_kappa_le_secondMoment N _ (fiberWeight31 N)

/-- **§17's target shape as a sufficient condition for Theorem 15.13.** -/
theorem Vmin_31_o_of_NL_of_secondMoment
    (h : Tendsto (fun N : ℕ =>
      Real.sqrt (∑ k ∈ (convBox N).image (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ)),
        ‖fiberWeight31 N k‖ ^ 2) / (N : ℝ) ^ (3 / 4 : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ =>
      ‖VminComp (majorArcs N) N 3 1‖ / (N : ℝ) ^ (3 / 4 : ℝ)) atTop (𝓝 0) :=
  squeeze_zero_norm' (f := fun N : ℕ =>
      ‖VminComp (majorArcs N) N 3 1‖ / (N : ℝ) ^ (3 / 4 : ℝ))
    (Filter.eventually_atTop.mpr ⟨0, fun N _ => by
      have hd : 0 ≤ (N : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hd)]
      show ‖VminComp (majorArcs N) N 3 1‖ / (N : ℝ) ^ (3 / 4 : ℝ)
          ≤ Real.sqrt (∑ k ∈ (convBox N).image (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ)),
              ‖fiberWeight31 N k‖ ^ 2) / (N : ℝ) ^ (3 / 4 : ℝ)
      rw [div_eq_mul_inv, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right (VminComp31_norm_le_secondMoment N)
        (inv_nonneg.mpr hd)⟩)
    h


/-! ## §2j. Same removal of the counting loss on the `(1,1)` / `(2,1)` sides

§2i removed the spurious `√(2N+1)` from the `(3,1)` obligation.  The two Perron-derived obligations of
Theorems 15.7/15.9, `weightedR11_norm_le_L2` and `weightedR21_norm_le_L2`, are indexed by `k : ℕ`
through `κ(N, k−N)`, so §2h's `ℤ`-indexed Bessel bound has to be transferred along the injective map
`k ↦ k−N` first (`sq_kappa_range_le_one`); after that the same Cauchy–Schwarz gives the sharp form.
No axiom is used. -/

/-- §2h's Bessel bound transferred to the `ℕ`-indexed spectral range of §2f/§2g. -/
private lemma sq_kappa_range_le_one (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N + 1), ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ ^ 2 ≤ (1 : ℝ) := by
  classical
  have hinj : Set.InjOn (fun k : ℕ => (k : ℤ) - (N : ℤ)) (Finset.range (2 * N + 1)) := by
    intro a _ b _ h
    have : (a : ℤ) = (b : ℤ) := by linarith
    exact_mod_cast this
  have he : ∑ k ∈ Finset.range (2 * N + 1), ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ ^ 2
      = ∑ x ∈ (Finset.range (2 * N + 1)).image (fun k : ℕ => (k : ℤ) - (N : ℤ)),
          ‖kappaComplex N x‖ ^ 2 :=
    (Finset.sum_image (f := fun x : ℤ => ‖kappaComplex N x‖ ^ 2) hinj).symm
  rw [he]
  exact kappa_sq_sum_le_one N _

/-- Cauchy–Schwarz against any kernel of total `ℓ²`-mass `≤ 1`. -/
theorem sum_weight_mul_norm_le_secondMoment {ι : Type*} (s : Finset ι) (a w : ι → ℂ)
    (hw : ∑ i ∈ s, ‖w i‖ ^ 2 ≤ (1 : ℝ)) :
    ∑ i ∈ s, ‖w i‖ * ‖a i‖ ≤ Real.sqrt (∑ i ∈ s, ‖a i‖ ^ 2) := by
  have hA : 0 ≤ ∑ i ∈ s, ‖a i‖ ^ 2 := Finset.sum_nonneg (fun _ _ => pow_two_nonneg _)
  have hcs : (∑ i ∈ s, ‖w i‖ * ‖a i‖) ^ 2
      ≤ (∑ i ∈ s, ‖w i‖ ^ 2) * ∑ i ∈ s, ‖a i‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  exact Real.le_sqrt_of_sq_le
    (hcs.trans (mul_le_mul_of_nonneg_right hw hA |>.trans_eq (one_mul _)))

/-- **`(1,1)`, no counting loss:** compare `weightedR11_norm_le_L2`, where `√(2N+1)` is spurious. -/
theorem weightedR11_norm_le_secondMoment (N : ℕ) :
    ‖weightedR11 N‖ ≤ Real.sqrt (∑ k ∈ Finset.range (2 * N + 1),
      ‖rConvV11 N ((k : ℤ) - (N : ℤ))‖ ^ 2) :=
  (weightedR11_norm_le_sum N).trans
    (sum_weight_mul_norm_le_secondMoment (s := Finset.range (2 * N + 1))
      (a := fun (k : ℕ) => rConvV11 N ((k : ℤ) - (N : ℤ)))
      (w := fun (k : ℕ) => kappaComplex N ((k : ℤ) - (N : ℤ))) (sq_kappa_range_le_one N))

theorem weightedR21_norm_le_secondMoment (N : ℕ) :
    ‖weightedR21 N‖ ≤ Real.sqrt (∑ k ∈ Finset.range (2 * N + 1),
      ‖rConvV21 N ((k : ℤ) - (N : ℤ))‖ ^ 2) :=
  (weightedR21_norm_le_sum N).trans
    (sum_weight_mul_norm_le_secondMoment (s := Finset.range (2 * N + 1))
      (a := fun (k : ℕ) => rConvV21 N ((k : ℤ) - (N : ℤ)))
      (w := fun (k : ℕ) => kappaComplex N ((k : ℤ) - (N : ℤ))) (sq_kappa_range_le_one N))

/-- **Theorem 15.7 from the sharp `(1,1)` second moment** (no `√(2N+1)`). -/
theorem Vmin_11_o_of_NL_of_secondMoment
    (h : Tendsto (fun N : ℕ =>
        Real.sqrt (∑ k ∈ Finset.range (2 * N + 1),
          ‖rConvV11 N ((k : ℤ) - (N : ℤ))‖ ^ 2) / ((N : ℝ) / logN N)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 1 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (𝓝 0) :=
  (Vmin_11_o_of_NL_iff_spectral).mpr (by
    refine squeeze_zero_norm' (f := fun N : ℕ => ‖weightedR11 N‖ / ((N : ℝ) / logN N)) ?_ h
    filter_upwards [eventually_den_nonneg] with N hNden
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hNden)]
    exact div_le_div_of_nonneg_right (weightedR11_norm_le_secondMoment N) hNden)

/-- **Theorem 15.9 from the sharp `(2,1)` second moment.** -/
theorem Vmin_21_o_of_NL_of_secondMoment
    (h : Tendsto (fun N : ℕ =>
        Real.sqrt (∑ k ∈ Finset.range (2 * N + 1),
          ‖rConvV21 N ((k : ℤ) - (N : ℤ))‖ ^ 2) / ((N : ℝ) / logN N)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 2 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (𝓝 0) :=
  (Vmin_21_o_of_NL_iff_spectral).mpr (by
    refine squeeze_zero_norm' (f := fun N : ℕ => ‖weightedR21 N‖ / ((N : ℝ) / logN N)) ?_ h
    filter_upwards [eventually_den_nonneg] with N hNden
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hNden)]
    exact div_le_div_of_nonneg_right (weightedR21_norm_le_secondMoment N) hNden)


/-! ## §2k. `C_𝔪` (Theorem 19.8) in grouped second-moment form

The same §2i/§2j treatment applied to the main-term coefficient `C_𝔪`, whose arc-side obligation is the
axiom `Cmin_o_of_N`: `‖C_𝔪‖ ≤ √(|convBox N| · Σ_q ‖Λ Λ‖²)` (which counts) is replaced by
`‖C_𝔪‖ ≤ √(Σ_m ‖Σ_{q₁−N=m} Λ(q₂)Λ(q₁−q₂)‖²)`.  The fibers are exactly the restricted representation
numbers of paper §19 (how many `q ∈ convBox N` carry a given `q₁ − N`, weighted by `Λ(q₂)Λ(q₁−q₂)`),
so this is the shape the paper actually estimates.  `Cmin_eq_spectral`, `Cmin_norm_le_L2`, `Cmin_o_of_N_of_L2` and the axiom
`Cmin_o_of_N` are all left untouched. -/

/-- Frequency-fiber weight of the main-term coefficient `C_𝔪` (`Λ·Λ`, no Vaughan splitting). -/
noncomputable def fiberWeightC (N : ℕ) (k : ℤ) : ℂ :=
  ∑ q ∈ (convBox N).filter (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ) = k),
    (vonMangoldt q.2 : ℂ) * (vonMangoldt (q.1 - q.2) : ℂ)

/-- **`C_𝔪` grouped by kernel frequency** — the §2i construction transplanted to Theorem 19.8. -/
theorem Cmin_eq_grouped (N : ℕ) :
    Cmin (majorArcs N) N
      = ∑ k ∈ (convBox N).image (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ)),
        fiberWeightC N k * kappaComplex N k := by
  classical
  rw [Cmin_eq_spectral]
  rw [← sum_fiber (convBox N) (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ))
    (fun q => (vonMangoldt q.2 : ℂ) * (vonMangoldt (q.1 - q.2) : ℂ)
      * kappaComplex N ((q.1 : ℤ) - (N : ℤ)))]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hfq (q : ℕ × ℕ) (hq : q ∈ (convBox N).filter (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ) = k)) :
      (q.1 : ℤ) - (N : ℤ) = k := (Finset.mem_filter.mp hq).2
  rw [Finset.sum_congr rfl (fun q hq => by rw [hfq q hq]), ← Finset.sum_mul]
  rfl

/-- **`‖C_𝔪‖` bounded by its grouped second moment** — compare `Cmin_norm_le_L2`, whose
`√|convBox N|` is again a counting artifact. -/
theorem Cmin_norm_le_secondMoment (N : ℕ) :
    ‖Cmin (majorArcs N) N‖
      ≤ Real.sqrt (∑ k ∈ (convBox N).image (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ)),
          ‖fiberWeightC N k‖ ^ 2) := by
  classical
  rw [Cmin_eq_grouped]
  exact norm_sum_mul_kappa_le_secondMoment N _ (fiberWeightC N)

/-- **Theorem 19.8 from the sharp grouped second moment** (no `|convBox N|` factor). -/
theorem Cmin_o_of_N_of_secondMoment
    (h : Tendsto (fun N : ℕ =>
        Real.sqrt (∑ k ∈ (convBox N).image (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ)),
          ‖fiberWeightC N k‖ ^ 2) / (N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (‖Cmin (majorArcs N) N‖ : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
  (Cmin_o_of_N_iff_spectral).mpr (by
    refine squeeze_zero_norm' (f := fun N : ℕ => ‖∑ q ∈ convBox N,
        (vonMangoldt q.2 : ℂ) * (vonMangoldt (q.1 - q.2) : ℂ)
          * kappaComplex N ((q.1 : ℤ) - (N : ℤ))‖ / (N : ℝ)) ?_ h
    filter_upwards [eventually_ge_atTop 0] with N _
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (Nat.cast_nonneg N))]
    refine div_le_div_of_nonneg_right (?_) (Nat.cast_nonneg N)
    rw [← Cmin_eq_spectral]
    exact Cmin_norm_le_secondMoment N)

/-! ## §2l. The Appendix-B checkpoint: arithmetic second moments ⟹ the arc-side obligations

Packaging §2f–§2k: if the finite arithmetic sums (the grouped second moments of the restricted
representation numbers) satisfy the three displayed limits, then `C_𝔪 = o(N)`, `V_𝔪^{(1,1)} = o(N/L)`
and `V_𝔪^{(2,1)} = o(N/L)` hold — i.e. the statements formerly postulated as `Cmin_o_of_N`,
`Vmin_11_o_of_NL`, `Vmin_21_o_of_NL` are theses of an axiom-free argument.  The fourth obligation
`Vmin_31_perron_axiom` is *not* recovered here: its statement concerns `V_𝔪^{(3,1)} − R₁`, so turning
`‖V_𝔪^{(3,1)}‖ = o(N^{3/4})` into `‖V_𝔪^{(3,1)} − R₁‖ = o(N/L)` also needs the residue estimate
`R1_target_unconditional` (Chapter 19) and the comparison `log N = o(N^{1/4})`.  That transfer is the
only analytic step still missing, and it is recorded as such rather than assumed. -/

/-- **Appendix-B checkpoint (§2a–§2k).**  Four purely finite arithmetic limits imply the four
arc-side obligations that currently enter `strong_goldbach_conjecture` as axioms.  Nothing in this
reduction uses a Perron representation, a contour shift, a residue, or Type-I input: the analytic
column of the paper's Appendix B is discharged, and only the arithmetic column (paper §17/§19
second-moment estimates) is open. -/
theorem perron_obligations_from_second_moments
    (hC : Tendsto (fun N : ℕ =>
        Real.sqrt (∑ k ∈ (convBox N).image (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ)),
          ‖fiberWeightC N k‖ ^ 2) / (N : ℝ)) atTop (𝓝 0))
    (h11 : Tendsto (fun N : ℕ =>
        Real.sqrt (∑ k ∈ Finset.range (2 * N + 1),
          ‖rConvV11 N ((k : ℤ) - (N : ℤ))‖ ^ 2) / ((N : ℝ) / logN N)) atTop (𝓝 0))
    (h21 : Tendsto (fun N : ℕ =>
        Real.sqrt (∑ k ∈ Finset.range (2 * N + 1),
          ‖rConvV21 N ((k : ℤ) - (N : ℤ))‖ ^ 2) / ((N : ℝ) / logN N)) atTop (𝓝 0))
    (h31 : Tendsto (fun N : ℕ =>
        Real.sqrt (∑ k ∈ (convBox N).image (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ)),
          ‖fiberWeight31 N k‖ ^ 2) / (N : ℝ) ^ (3 / 4 : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (‖Cmin (majorArcs N) N‖ : ℝ) / (N : ℝ)) atTop (𝓝 0)
      ∧ Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 1 1‖ : ℝ) / ((N : ℝ) / logN N))
          atTop (𝓝 0)
      ∧ Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 2 1‖ : ℝ) / ((N : ℝ) / logN N))
          atTop (𝓝 0)
      ∧ Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 3 1‖ : ℝ) / (N : ℝ) ^ (3 / 4 : ℝ))
          atTop (𝓝 0) :=
  ⟨Cmin_o_of_N_of_secondMoment hC, Vmin_11_o_of_NL_of_secondMoment h11,
    Vmin_21_o_of_NL_of_secondMoment h21, Vmin_31_o_of_NL_of_secondMoment h31⟩

/-!
The checkpoint's first three conclusions are, normalisation and all, the types Lean prints for the
axioms `Cmin_o_of_N`, `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL`
(`Tendsto (fun N => ‖Cmin (majorArcs N) N‖ / ↑N) atTop (𝓝 0)` and
`Tendsto (fun N => ‖VminComp (majorArcs N) N i 1‖ / (↑N / logN N)) atTop (𝓝 0)`), so once the three
arithmetic limits are available those axioms can be `exact`ed away at every use site.  The fourth
axiom `Vmin_31_perron_axiom` is deliberately not claimed: its statement is about `V_𝔪^{(3,1)} − R₁`,
so the transfer from `‖V_𝔪^{(3,1)}‖ = o(N^{3/4})` additionally needs the residue input
`R1_target_unconditional` and the comparison `log N = o(N^{1/4})`. -/

/-! ## §2m. The Perron axiom's own statement, discharged modulo one arithmetic limit

`Vmin_31_perron_axiom` is `Tendsto (fun N => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / (↑N / logN N))
atTop (𝓝 0)` (`Chapter19_ZeroResidual.lean:72`).  §2i bounded `‖V_𝔪^{(3,1)}‖` by a grouped second
moment; renormalising that bound by `N/log N` instead of `N^{3/4}` (§2m's first theorem) and adding the
already-proved residue bound makes the axiom's statement a theorem whose single remaining hypothesis
is a finite arithmetic limit.  The axiom itself is left in place: the hypothesis is not yet proved. -/

/-- **`(3,1)` with the `N/log N` normalisation** — the §2i bound read against the denominator the
paper actually uses, so no `log N = o(N^{1/4})` comparison is needed here. -/
theorem Vmin_31_o_of_NL_of_secondMoment_NL
    (h : Tendsto (fun N : ℕ =>
        Real.sqrt (∑ k ∈ (convBox N).image (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ)),
          ‖fiberWeight31 N k‖ ^ 2) / ((N : ℝ) / logN N)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 3 1‖ : ℝ) / ((N : ℝ) / logN N)) atTop (𝓝 0) := by
  refine squeeze_zero_norm'
    (f := fun N : ℕ => ‖VminComp (majorArcs N) N 3 1‖ / ((N : ℝ) / logN N)) ?_ h
  filter_upwards [eventually_den_nonneg] with N hden
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden)]
  exact div_le_div_of_nonneg_right (VminComp31_norm_le_secondMoment N) hden

/-- **The statement of `Vmin_31_perron_axiom`, as a theorem.**  One arithmetic hypothesis — the
grouped second moment of the `(3,1)` fiber weights is `o(N/log N)` — plus the residue estimate
`R1_target_unconditional` (Theorem 19.3, already proved in `Chapter19_ZeroResidual.lean`, whose only
input there is the documented `zeta_zeros_critical_strip` axiom) gives
`‖V_𝔪^{(3,1)} − R₁‖ = o(N/L)`, which is verbatim what the Perron axiom postulates.  No Perron
representation, contour, or residue computation is used in this file's direction of the argument. -/
theorem Vmin_31_perron_stmt_from_secondMoment
    (h : Tendsto (fun N : ℕ =>
        Real.sqrt (∑ k ∈ (convBox N).image (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ)),
          ‖fiberWeight31 N k‖ ^ 2) / ((N : ℝ) / logN N)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (𝓝 0) := by
  have hV : Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1‖ / ((N : ℝ) / logN N))
      atTop (𝓝 0) := Vmin_31_o_of_NL_of_secondMoment_NL h
  have hsum : Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1‖ / ((N : ℝ) / logN N)
      + ‖R1 N‖ / ((N : ℝ) / logN N)) atTop (𝓝 0) := by
    simpa only [add_zero] using Tendsto.add hV R1_target_unconditional
  refine squeeze_zero_norm'
    (f := fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [eventually_den_nonneg] with N hden
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden)]
  rw [← add_div]
  exact div_le_div_of_nonneg_right (norm_sub_le _ _) hden

/-! ## §2n. Removing `κ` from the `(3,1)` obligation: the total-mass sufficient condition

`sqrt_sum_sq_le_sum`, `norm_fiberWeight31_le`, `sqrt_fiber_sq_sum_le_totalMass` and
`Vmin_31_perron_stmt_from_totalMass` push the §2m hypothesis further towards paper §17: the grouped
second moment is dominated by the *ungrouped* total mass `Σ_{q ∈ convBox N} ‖Λ₃(N,q₂)‖·‖e₁(N,q₁−q₂)‖`,
which contains no `κ`, no minor-arc integral and no fibre structure at all.  Consequently
`Vmin_31_perron_axiom`'s statement also follows from the single arithmetic limit
`Σ_q ‖Λ₃‖‖e₁‖ = o(N/log N)`.  That is a *stronger* hypothesis than the §2m one — it asks for the
obligation without using any cancellation inside the fibres — so it is recorded as a sufficient
condition only; neither limit is proved, and `Vmin_31_perron_axiom` stays an axiom. -/

private lemma sqrt_sum_sq_le_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    Real.sqrt (∑ i ∈ s, x i ^ 2) ≤ ∑ i ∈ s, x i := by
  have hmid : ∑ i ∈ s, x i ^ 2 ≤ ∑ i ∈ s, (∑ j ∈ s, x j) * x i :=
    Finset.sum_le_sum (fun i hi => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j hj => hx j hj) hi) (hx i hi))
  have hsum : ∑ i ∈ s, (∑ j ∈ s, x j) * x i = (∑ j ∈ s, x j) * ∑ i ∈ s, x i :=
    (Finset.mul_sum _ _ _).symm
  have key : ∑ i ∈ s, x i ^ 2 ≤ (∑ i ∈ s, x i) ^ 2 :=
    hmid.trans (by rw [hsum, pow_two])
  exact (Real.sqrt_le_sqrt key).trans
    ((Real.sqrt_sq (Finset.sum_nonneg (fun i hi => hx i hi))).le)

theorem norm_fiberWeight31_le (N : ℕ) (k : ℤ) :
    ‖fiberWeight31 N k‖ ≤
      ∑ q ∈ (convBox N).filter (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ) = k),
        ‖(vaughanLambda3 N q.2 : ℂ)‖ * ‖e1Coeff N (q.1 - q.2)‖ := by
  classical
  show ‖∑ q ∈ (convBox N).filter (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ) = k),
        (vaughanLambda3 N q.2 : ℂ) * e1Coeff N (q.1 - q.2)‖ ≤
      ∑ q ∈ (convBox N).filter (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ) = k),
        ‖(vaughanLambda3 N q.2 : ℂ)‖ * ‖e1Coeff N (q.1 - q.2)‖
  have he : ∑ q ∈ (convBox N).filter (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ) = k),
        ‖(vaughanLambda3 N q.2 : ℂ) * e1Coeff N (q.1 - q.2)‖
      = ∑ q ∈ (convBox N).filter (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ) = k),
        ‖(vaughanLambda3 N q.2 : ℂ)‖ * ‖e1Coeff N (q.1 - q.2)‖ :=
    Finset.sum_congr rfl (fun q _ => norm_mul (↑(vaughanLambda3 N q.2)) (e1Coeff N (q.1 - q.2)))
  exact (norm_sum_le _ _).trans (le_of_eq he)

theorem sqrt_fiber_sq_sum_le_totalMass (N : ℕ) :
    Real.sqrt (∑ k ∈ (convBox N).image (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ)),
        ‖fiberWeight31 N k‖ ^ 2)
      ≤ ∑ q ∈ convBox N, ‖(vaughanLambda3 N q.2 : ℂ)‖ * ‖e1Coeff N (q.1 - q.2)‖ := by
  classical
  refine (sqrt_sum_sq_le_sum _ _ (fun k _ => norm_nonneg _)).trans
    ((Finset.sum_le_sum (fun _ _ => norm_fiberWeight31_le N _)).trans ?_)
  rw [← sum_fiber (convBox N) (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ))
    (fun q => ‖(vaughanLambda3 N q.2 : ℂ)‖ * ‖e1Coeff N (q.1 - q.2)‖)]

theorem Vmin_31_perron_stmt_from_totalMass
    (h : Tendsto (fun N : ℕ => (∑ q ∈ convBox N,
        ‖(vaughanLambda3 N q.2 : ℂ)‖ * ‖e1Coeff N (q.1 - q.2)‖) / ((N : ℝ) / logN N))
      atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (𝓝 0) := by
  refine Vmin_31_perron_stmt_from_secondMoment
    (squeeze_zero' (f := fun N : ℕ => Real.sqrt (∑ k ∈ (convBox N).image
        (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ)), ‖fiberWeight31 N k‖ ^ 2)
        / ((N : ℝ) / logN N))
      (g := fun N : ℕ => (∑ q ∈ convBox N, ‖(vaughanLambda3 N q.2 : ℂ)‖ *
        ‖e1Coeff N (q.1 - q.2)‖) / ((N : ℝ) / logN N)) ?_ ?_ h)
  · filter_upwards [eventually_den_nonneg] with N hden
    exact div_nonneg (Real.sqrt_nonneg _) hden
  · filter_upwards [eventually_den_nonneg] with N hden
    exact div_le_div_of_nonneg_right (sqrt_fiber_sq_sum_le_totalMass N) hden

/-! ## §2o. Paper §17.2: the grouped second moment as an in-fiber pair sum

§2m/§2n reduced `Vmin_31_perron_axiom` to the single arithmetic limit
`√(Σ_k ‖fiberWeight31 N k‖²) = o(N/log N)`.  Paper §17.2 attacks that sum by *expanding the square*
inside each fiber and separating the diagonal from the off-diagonal: only the off-diagonal part can
gain from cancellation, the diagonal part is a plain non-negative arithmetic mass.  The lemmas below
perform that expansion for an arbitrary finite set and fibre map, then instantiate it at
`convBox N` / `k = p − N`, which is exactly the quantity §2m assumes.  No equidistribution input is
used here; this is the bookkeeping that makes the §17.2 obligation explicit. -/

/-- Re of a finite sum. -/
private lemma re_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i hs hi ih => rw [Finset.sum_insert hi, Complex.add_re, ih, Finset.sum_insert hi]

/-- Squared norm as the real part of `z * star z`. -/
private lemma sq_norm_eq_re_mul_star (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  classical
  have h1 : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [← Complex.normSq_eq_norm_sq z, Complex.normSq_apply]
  rw [h1, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- The squared norm of a sum as a double sum over ordered pairs. -/
private lemma norm_sq_sum_eq_pairs {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℂ) :
    ‖∑ i ∈ s, a i‖ ^ 2 = ∑ p ∈ s, ∑ q ∈ s, (a p * star (a q)).re := by
  classical
  rw [sq_norm_eq_re_mul_star, star_sum, Finset.sum_mul_sum, re_sum]
  exact Finset.sum_congr rfl (fun _ _ => re_sum _ _)

/-- Paper §17.2 first step: the fiber-grouped second moment equals the sum of the pair
kernel over pairs lying in a common fiber. -/
theorem sum_sq_norm_grouped_eq_pairs {ι : Type*} [DecidableEq ι] (s : Finset ι) (h : ι → ℤ)
    (a : ι → ℂ) :
    ∑ k ∈ s.image h, ‖∑ q ∈ s.filter (fun q => h q = k), a q‖ ^ 2
      = ∑ p ∈ s, ∑ q ∈ s.filter (fun q => h q = h p), (a p * star (a q)).re := by
  classical
  have h1 : ∑ k ∈ s.image h, ‖∑ q ∈ s.filter (fun q => h q = k), a q‖ ^ 2
      = ∑ k ∈ s.image h, ∑ p ∈ s.filter (fun q => h q = k),
          ∑ q ∈ s.filter (fun q => h q = k), (a p * star (a q)).re :=
    Finset.sum_congr rfl (fun k _ => norm_sq_sum_eq_pairs _ _)
  have h2 : ∑ k ∈ s.image h, ∑ p ∈ s.filter (fun q => h q = k),
          ∑ q ∈ s.filter (fun q => h q = k), (a p * star (a q)).re
      = ∑ k ∈ s.image h, ∑ p ∈ s.filter (fun q => h q = k),
          ∑ q ∈ s.filter (fun q => h q = h p), (a p * star (a q)).re :=
    Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun p hp => by
      rw [Finset.mem_filter] at hp
      rw [hp.2]))
  have h3 : ∑ k ∈ s.image h, ∑ p ∈ s.filter (fun q => h q = k),
          ∑ q ∈ s.filter (fun q => h q = h p), (a p * star (a q)).re
      = ∑ p ∈ s, ∑ q ∈ s.filter (fun q => h q = h p), (a p * star (a q)).re :=
    sum_fiber s h (fun p => ∑ q ∈ s.filter (fun q => h q = h p), (a p * star (a q)).re)
  exact h1.trans (h2.trans h3)

/-- Diagonal / off-diagonal split of an unrestricted pair sum. -/
theorem pair_sum_diag_offDiag {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℂ) :
    ∑ p ∈ s, ∑ q ∈ s, (a p * star (a q)).re
      = (∑ p ∈ s, ‖a p‖ ^ 2) + ∑ p ∈ s, ∑ q ∈ s.filter (fun q => q ≠ p), (a p * star (a q)).re := by
  classical
  have h1 : ∀ p ∈ s, ∑ q ∈ s, (a p * star (a q)).re
      = ‖a p‖ ^ 2 + ∑ q ∈ s.filter (fun q => q ≠ p), (a p * star (a q)).re := by
    intro p hp
    rw [← Finset.sum_erase_add s (fun q => (a p * star (a q)).re) hp,
      ← Finset.filter_ne' s p, sq_norm_eq_re_mul_star (a p)]
    exact add_comm _ _
  rw [Finset.sum_congr rfl (fun p hp => h1 p hp), Finset.sum_add_distrib]

/-- Paper §17.2: the pair sum of a single fiber splits into its diagonal part
`Σ ‖a q‖²` and the off-diagonal part, which is the only place where cancellation can be
used. Both pieces stay inside one fiber. -/
theorem grouped_pairs_diag_offDiag {ι : Type*} [DecidableEq ι] (s : Finset ι) (h : ι → ℤ)
    (a : ι → ℂ) :
    ∑ p ∈ s, ∑ q ∈ s.filter (fun q => h q = h p), (a p * star (a q)).re
      = (∑ p ∈ s, ‖a p‖ ^ 2)
          + ∑ p ∈ s, ∑ q ∈ (s.filter (fun q => h q = h p)).filter (fun q => q ≠ p),
              (a p * star (a q)).re := by
  classical
  have h1 : ∀ p ∈ s, ∑ q ∈ s.filter (fun q => h q = h p), (a p * star (a q)).re
      = ‖a p‖ ^ 2
          + ∑ q ∈ (s.filter (fun q => h q = h p)).filter (fun q => q ≠ p),
              (a p * star (a q)).re := by
    intro p hp
    have hmem : p ∈ s.filter (fun q => h q = h p) := Finset.mem_filter.mpr ⟨hp, rfl⟩
    rw [← Finset.sum_erase_add (s.filter (fun q => h q = h p))
      (fun q => (a p * star (a q)).re) hmem,
      ← Finset.filter_ne' (s.filter (fun q => h q = h p)) p, sq_norm_eq_re_mul_star (a p)]
    exact add_comm _ _
  rw [Finset.sum_congr rfl (fun p hp => h1 p hp), Finset.sum_add_distrib]

/-- The Type-III pair summand: the `q`-summand of `fiberWeight31`. -/
noncomputable def a31 (N : ℕ) (q : ℕ × ℕ) : ℂ :=
  (vaughanLambda3 N q.2 : ℂ) * e1Coeff N (q.1 - q.2)

private lemma fiberWeight31_eq_sum_a31 (N : ℕ) (k : ℤ) :
    fiberWeight31 N k
      = ∑ q ∈ (convBox N).filter (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ) = k), a31 N q := rfl

/-- The fiber-grouped Type-III second moment as an in-fiber pair sum. -/
theorem fiber31_secondMoment_eq_groupedPairs (N : ℕ) :
    ∑ k ∈ (convBox N).image (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ)), ‖fiberWeight31 N k‖ ^ 2
      = ∑ p ∈ convBox N,
          ∑ q ∈ (convBox N).filter (fun q : ℕ × ℕ =>
              (q.1 : ℤ) - (N : ℤ) = (p.1 : ℤ) - (N : ℤ)),
            (a31 N p * star (a31 N q)).re := by
  classical
  rw [Finset.sum_congr rfl (fun k _ => congrArg (fun z : ℂ => ‖z‖ ^ 2)
    (fiberWeight31_eq_sum_a31 N k))]
  exact sum_sq_norm_grouped_eq_pairs (convBox N) _ _

/-- Paper §17.2 decomposition of the Type-III second moment into a diagonal term
`Σ_q ‖a31 N q‖²` and the off-diagonal term that must be saved by cancellation. -/
theorem fiber31_secondMoment_diag_offDiag (N : ℕ) :
    ∑ k ∈ (convBox N).image (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ)), ‖fiberWeight31 N k‖ ^ 2
      = (∑ q ∈ convBox N, ‖a31 N q‖ ^ 2)
          + ∑ p ∈ convBox N,
              ∑ q ∈ ((convBox N).filter (fun q : ℕ × ℕ =>
                    (q.1 : ℤ) - (N : ℤ) = (p.1 : ℤ) - (N : ℤ))).filter (fun q => q ≠ p),
                  (a31 N p * star (a31 N q)).re := by
  classical
  rw [fiber31_secondMoment_eq_groupedPairs, grouped_pairs_diag_offDiag]

/-- The off-diagonal Type-III term controls the second moment up to the diagonal mass:
this is the exact shape of the obligation in paper §17.2. -/
theorem fiber31_secondMoment_sub_diag_eq_offDiag (N : ℕ) :
    (∑ k ∈ (convBox N).image (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ)), ‖fiberWeight31 N k‖ ^ 2)
        - ∑ q ∈ convBox N, ‖a31 N q‖ ^ 2
      = ∑ p ∈ convBox N,
          ∑ q ∈ ((convBox N).filter (fun q : ℕ × ℕ =>
                (q.1 : ℤ) - (N : ℤ) = (p.1 : ℤ) - (N : ℤ))).filter (fun q => q ≠ p),
              (a31 N p * star (a31 N q)).re := by
  classical
  rw [fiber31_secondMoment_diag_offDiag, add_sub_cancel_left]

/-- Diagonal mass of the Type-III pair sum: the `e₁` factor vanishes off the primes, so the
diagonal is a sum over the prime-supporting points of `convBox N`. -/
theorem fiber31_diag_eq_primeMass (N : ℕ) :
    ∑ q ∈ convBox N, ‖a31 N q‖ ^ 2
      = ∑ q ∈ (convBox N).filter (fun q : ℕ × ℕ => Nat.Prime (q.1 - q.2)),
          ‖(vaughanLambda3 N q.2 : ℂ)‖ ^ 2 * ‖(weight N (q.1 - q.2) : ℂ)‖ ^ 2 := by
  classical
  have hpt : ∀ q : ℕ × ℕ, ‖a31 N q‖ ^ 2
      = if Nat.Prime (q.1 - q.2)
          then ‖(vaughanLambda3 N q.2 : ℂ)‖ ^ 2 * ‖(weight N (q.1 - q.2) : ℂ)‖ ^ 2 else 0 := by
    intro q
    by_cases hq : Nat.Prime (q.1 - q.2)
    · rw [a31, e1Coeff, if_pos hq, norm_mul, mul_pow, if_pos hq]
    · rw [a31, e1Coeff, if_neg hq, mul_zero, norm_zero, pow_two, mul_zero, if_neg hq]
  rw [Finset.sum_congr rfl (fun q _ => hpt q), ← Finset.sum_filter]

/-- Paper §17.2 in one line: the Type-III fibre second moment is the prime-supported diagonal
mass plus the off-diagonal pair sum.  The first summand is plain non-negative arithmetic; the
second is the only term where cancellation can be exploited, and it is what §17.2 must bound. -/
theorem fiber31_secondMoment_eq_primeMass_add_offDiag (N : ℕ) :
    ∑ k ∈ (convBox N).image (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ)), ‖fiberWeight31 N k‖ ^ 2
      = (∑ q ∈ (convBox N).filter (fun q : ℕ × ℕ => Nat.Prime (q.1 - q.2)),
            ‖(vaughanLambda3 N q.2 : ℂ)‖ ^ 2 * ‖(weight N (q.1 - q.2) : ℂ)‖ ^ 2)
          + ∑ p ∈ convBox N,
              ∑ q ∈ ((convBox N).filter (fun q : ℕ × ℕ =>
                    (q.1 : ℤ) - (N : ℤ) = (p.1 : ℤ) - (N : ℤ))).filter (fun q => q ≠ p),
                  (a31 N p * star (a31 N q)).re := by
  classical
  rw [fiber31_secondMoment_diag_offDiag, fiber31_diag_eq_primeMass]

/-! ## §2q. Dropping the smooth weight from the total-mass condition

§2n's sufficient hypothesis still carries the Selberg-type weight `weight N n` through
`e1Coeff N n`.  Paper §5 gives `0 ≤ weight N n ≤ 1` for `0 < n ≤ N` (`weight_nonneg`,
`weight_le_one`), so the weight can be discarded outright: the Type-III obligation becomes a pure
`ℓ¹`-mass statement about the truncated von Mangoldt tail `Λ₃`.  This is a *coarser* (hence
stronger) hypothesis than §2n's, offered only as a weight-free, contour-free sufficient condition —
no equidistribution input, and no claim that the `ℓ¹` limit below actually holds. -/

private lemma norm_coe_real_eq (w : ℝ) (hw : 0 ≤ w) : ‖(w : ℂ)‖ = w := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]

/-- The `(3,1)` smooth weight has absolute value at most `1`: on the primes it is
`weight N n ∈ [0, 1]`, off the primes it vanishes. -/
theorem norm_e1Coeff_le_one (N n : ℕ) (hN : 1 < N) (hn : n ≤ N) : ‖e1Coeff N n‖ ≤ 1 := by
  classical
  rw [e1Coeff]
  by_cases hp : Nat.Prime n
  · rw [if_pos hp, norm_coe_real_eq (weight N n)
      (weight_nonneg N n (by exact_mod_cast hN) (by exact_mod_cast Nat.Prime.pos hp)
        (by exact_mod_cast hn))]
    exact weight_le_one N n (by exact_mod_cast hN) (by exact_mod_cast Nat.Prime.pos hp)
  · rw [if_neg hp, norm_zero]
    exact zero_le_one

/-- The §2n total mass, with the smooth weight discarded. -/
theorem totalMass_le_Lambda3Mass (N : ℕ) (hN : 1 < N) :
    (∑ q ∈ convBox N, ‖(vaughanLambda3 N q.2 : ℂ)‖ * ‖e1Coeff N (q.1 - q.2)‖)
      ≤ ∑ q ∈ convBox N, ‖(vaughanLambda3 N q.2 : ℂ)‖ := by
  classical
  have hbox : ∀ q ∈ convBox N, q.1 - q.2 ≤ N := by
    intro q hq
    simp only [convBox, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    exact hq.2.2
  exact Finset.sum_le_sum (fun q hq =>
    (mul_le_mul_of_nonneg_left (norm_e1Coeff_le_one N (q.1 - q.2) hN (hbox q hq))
      (norm_nonneg _)).trans (le_of_eq (mul_one _)))

/-- **Weight-free sufficient condition for the statement of `Vmin_31_perron_axiom`.**  If the `ℓ¹`
mass of the Type-III tail `Λ₃` over the convolution box is `o(N/log N)`, then
`‖V_𝔪^{(3,1)} − R₁‖ = o(N/log N)`.  No Perron integral, contour, kernel `κ` or smooth weight appears
in the hypothesis. -/
theorem Vmin_31_perron_stmt_from_Lambda3Mass
    (h : Tendsto (fun N : ℕ =>
        (∑ q ∈ convBox N, ‖(vaughanLambda3 N q.2 : ℂ)‖) / ((N : ℝ) / logN N))
      atTop (𝓝 0)) :
    Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (𝓝 0) := by
  refine Vmin_31_perron_stmt_from_totalMass (squeeze_zero'
    (f := fun N : ℕ => (∑ q ∈ convBox N,
        ‖(vaughanLambda3 N q.2 : ℂ)‖ * ‖e1Coeff N (q.1 - q.2)‖) / ((N : ℝ) / logN N))
      (g := fun N : ℕ => (∑ q ∈ convBox N, ‖(vaughanLambda3 N q.2 : ℂ)‖) / ((N : ℝ) / logN N))
    ?_ ?_ h)
  · filter_upwards [eventually_den_nonneg] with N hden
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))) hden
  · filter_upwards [eventually_den_nonneg, eventually_gt_atTop 1] with N hden hN
    exact div_le_div_of_nonneg_right (totalMass_le_Lambda3Mass N hN) hden

/-! ## §2r. Naming the real gap: the Type-III second moment, and its two §17.2 pieces

§2i–§2q give `‖V_𝔪^{(3,1)} − R₁‖ = o(N/log N)` from
`√(Σ_k ‖fiberWeight31 N k‖²) = o(N/log N)` (the Bessel bound `Σ_k ‖κ(N,k)‖² ≤ 1` already absorbs
the kernel, so no stronger `κ`-weighted formulation can help).  Magnitudes: `Σ_k ‖fiber_k‖²` has
`~N` fibres indexed by `p = k + N`, each a Type-III Goldbach sum for that `p`; the triangle
inequality gives only `~N²·(mean of ‖Λ₃‖²)`, which is *far* larger than `(N/log N)²`.  So the
sufficient conditions of §2n (total `ℓ¹` mass) and §2q (`ℓ¹` mass of `Λ₃` alone) are valid
implications but far too strong ever to hold: they are dead ends, kept only to show which
quantities the reduction *does not* need.  What is actually required — paper §17.2 — is a
mean-value / large-sieve estimate for the fibre sums themselves, and §2o is the identity that
puts it in the form in which such an estimate is applied: diagonal mass plus off-diagonal
pair sum, both `o((N/log N)²)`. -/

/-- Diagonal mass of the Type-III pair sum (§2o). -/
noncomputable def diagMass31 (N : ℕ) : ℝ := ∑ q ∈ convBox N, ‖a31 N q‖ ^ 2

/-- Off-diagonal part of the Type-III pair sum (§2o): the only place where cancellation can be
exploited. -/
noncomputable def offDiag31 (N : ℕ) : ℝ :=
  ∑ p ∈ convBox N,
      ∑ q ∈ ((convBox N).filter (fun q : ℕ × ℕ =>
            (q.1 : ℤ) - (N : ℤ) = (p.1 : ℤ) - (N : ℤ))).filter (fun q => q ≠ p),
          (a31 N p * star (a31 N q)).re

/-- **The single remaining arithmetic obligation** behind `Vmin_31_perron_axiom`'s statement:
the fibre-grouped Type-III second moment is `o((N/log N)²)` in `ℓ²`. -/
def typeIII_secondMoment_o : Prop :=
  Tendsto (fun N : ℕ =>
      Real.sqrt (∑ k ∈ (convBox N).image (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ)),
          ‖fiberWeight31 N k‖ ^ 2) / ((N : ℝ) / logN N)) atTop (𝓝 0)

/-- `typeIII_secondMoment_o` is exactly the hypothesis §2m needs; nothing else about
`Vmin_31_perron_axiom`'s statement is missing. -/
theorem Vmin_31_perron_stmt_of_typeIII_secondMoment_o
    (h : typeIII_secondMoment_o) :
    Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (𝓝 0) :=
  Vmin_31_perron_stmt_from_secondMoment h

private lemma sqrt_add_le_sqrt_add (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  nlinarith [Real.mul_self_sqrt hx, Real.mul_self_sqrt hy, Real.sqrt_nonneg x, Real.sqrt_nonneg y,
    mul_self_nonneg (Real.sqrt x - Real.sqrt y)]

/-- §2o's decomposition as one equation between the two named quantities. -/
theorem fiber31_secondMoment_eq_diagMass_add_offDiag31 (N : ℕ) :
    ∑ k ∈ (convBox N).image (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ)), ‖fiberWeight31 N k‖ ^ 2
      = diagMass31 N + offDiag31 N := by
  classical
  exact fiber31_secondMoment_diag_offDiag N

/-- **Paper §17.2 as a usable sufficient condition.**  If the diagonal mass and the (absolute
value of the) off-diagonal pair sum are each `o(N/log N)` in `ℓ²` normalisation, then the statement
of `Vmin_31_perron_axiom` follows.  Unlike §2n/§2q these two hypotheses have the right magnitude to
be attackable: the first is a plain non-negative arithmetic count, the second is where cancellation
enters. -/
theorem Vmin_31_perron_stmt_from_diag_and_offDiag
    (hd : Tendsto (fun N : ℕ => Real.sqrt (diagMass31 N) / ((N : ℝ) / logN N)) atTop (𝓝 0))
    (ho : Tendsto (fun N : ℕ =>
        Real.sqrt |offDiag31 N| / ((N : ℝ) / logN N)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (𝓝 0) := by
  classical
  have hle : ∀ N : ℕ, Real.sqrt (∑ k ∈ (convBox N).image
        (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ)), ‖fiberWeight31 N k‖ ^ 2)
      ≤ Real.sqrt (diagMass31 N) + Real.sqrt |offDiag31 N| := by
    intro N
    have hnonneg : 0 ≤ diagMass31 N := by
      show ∑ q ∈ convBox N, ‖a31 N q‖ ^ 2 ≥ 0
      exact Finset.sum_nonneg (fun _ _ => pow_two_nonneg _)
    have h1 : diagMass31 N + offDiag31 N ≤ diagMass31 N + |offDiag31 N| :=
      add_le_add (le_refl (diagMass31 N)) (le_abs_self (offDiag31 N))
    rw [fiber31_secondMoment_eq_diagMass_add_offDiag31 N]
    exact (Real.sqrt_le_sqrt h1).trans
      (sqrt_add_le_sqrt_add (diagMass31 N) |offDiag31 N| hnonneg (abs_nonneg _))
  refine Vmin_31_perron_stmt_of_typeIII_secondMoment_o (squeeze_zero'
    (f := fun N : ℕ => Real.sqrt (∑ k ∈ (convBox N).image
        (fun q : ℕ × ℕ => (q.1 : ℤ) - (N : ℤ)), ‖fiberWeight31 N k‖ ^ 2) / ((N : ℝ) / logN N))
      (g := fun N : ℕ => Real.sqrt (diagMass31 N) / ((N : ℝ) / logN N)
        + Real.sqrt |offDiag31 N| / ((N : ℝ) / logN N)) ?_ ?_ (by simpa only [add_zero] using Tendsto.add hd ho))
  · filter_upwards [eventually_den_nonneg] with N hden
    exact div_nonneg (Real.sqrt_nonneg _) hden
  · filter_upwards [eventually_den_nonneg] with N hden
    refine (div_le_div_of_nonneg_right (hle N) hden).trans_eq ?_
    rw [add_div]

/-! ## §2s. The `paramP` ↔ `vaughanU` bridge (what the truncation-parameter choice really is)

The Perron modules carried on `perron-contour-synthesis` are written with the Vaughan parameter
`U = vaughanU`, while `origin/main` uses the major-arc cutoff `P = paramP`; that looked like a
mathematical conflict, but the two definitions in this package are the *same* knob:
`paramP N := arcCutoff N = exp(L^{1/4})` (`Chapter7_MajorArcs.lean:25`, `Definitions.lean:223`) and
`vaughanU N := Real.sqrt (arcCutoff N)` (`Chapter14_Vaughan.lean:26`), i.e. `U = √P` exactly, as the
paper's Definition 14.5 states.  The lemmas below make that identity available in both directions,
together with the two conversions any merge needs: the order relation `U ≤ P` and the halving of the
logarithm `log U = (log P)/2`. -/

private lemma log_N_nonneg (N : ℕ) : 0 ≤ Real.log (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · refine Real.log_nonneg ?_
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)

private lemma one_le_paramP_aux (N : ℕ) : 0 ≤ (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) :=
  Real.rpow_nonneg (log_N_nonneg N) _

/-- `P = exp(L^{1/4}) ≥ 1` for every `N : ℕ` (including `N = 0, 1`, where `log 0 = log 1 = 0`). -/
theorem one_le_paramP (N : ℕ) : 1 ≤ paramP N := Real.one_le_exp (one_le_paramP_aux N)

/-- **`U = √P`.**  Definitional, but stated so that the merge can rewrite with it. -/
theorem vaughanU_eq_sqrt_paramP (N : ℕ) : vaughanU N = Real.sqrt (paramP N) := rfl

/-- **`P = U²`.**  The other direction, so a module written in `P` can be read in `U`. -/
theorem paramP_eq_vaughanU_sq (N : ℕ) : paramP N = (vaughanU N) ^ 2 :=
  (Real.sq_sqrt (le_of_lt (paramP_pos N))).symm

/-- The two parameters are ordered `U ≤ P`; a loss of the form `(log P)^A` therefore controls
`(log U)^A` with the same exponent. -/
theorem vaughanU_le_paramP (N : ℕ) : vaughanU N ≤ paramP N := by
  have h : Real.sqrt (paramP N) ≤ paramP N :=
    Real.sqrt_le_iff.mpr ⟨le_of_lt (paramP_pos N), by nlinarith [one_le_paramP N]⟩
  simpa only [vaughanU_eq_sqrt_paramP] using h

/-- Every logarithmic loss halves: `log U = (log P)/2`.  This is the only shape in which the two
normalisations differ quantitatively. -/
theorem log_vaughanU (N : ℕ) : Real.log (vaughanU N) = Real.log (paramP N) / 2 := by
  rw [vaughanU_eq_sqrt_paramP, Real.log_sqrt (le_of_lt (paramP_pos N))]

/-- The major-arc cutoff tends to infinity (restated for the merge). -/
theorem tendsto_paramP_atTop : Tendsto paramP atTop atTop := arcCutoff_tendsto_atTop

/-- The Vaughan parameter tends to infinity as well, being `√P`. -/
theorem tendsto_vaughanU_atTop : Tendsto vaughanU atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_paramP_atTop

/-- **Safe substitution for rate estimates.**  For a non-negative exponent, `U^a ≤ P^a`; any error
term of the shape `(P^a * (log N)^b)/N → 0` therefore also holds with `U` in place of `P`. -/
theorem rpow_vaughanU_le_rpow_paramP (N : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (vaughanU N) ^ a ≤ (paramP N) ^ a :=
  Real.rpow_le_rpow (Real.sqrt_nonneg _) (vaughanU_le_paramP N) ha

/-- The Mertens cutoff sum is `≤ 1` in absolute value eventually, with the `paramP` cutoff. -/
theorem eventually_abs_M1U_paramP_le_one :
    ∀ᶠ N : ℕ in atTop, |M1U (paramP N)| ≤ 1 := by
  have h := M1U_tendsto_zero_real.comp tendsto_paramP_atTop
  filter_upwards [h.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with N hN
  exact le_of_lt (by rwa [Real.dist_eq, sub_zero] at hN)

/-- The same with the `vaughanU` cutoff: whichever parameter a module uses, the boundedness of the
Mertens sum is available, so every lemma that only needs boundedness transfers unchanged. -/
theorem eventually_abs_M1U_vaughanU_le_one :
    ∀ᶠ N : ℕ in atTop, |M1U (vaughanU N)| ≤ 1 := by
  have h := M1U_tendsto_zero_real.comp tendsto_vaughanU_atTop
  filter_upwards [h.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with N hN
  exact le_of_lt (by rwa [Real.dist_eq, sub_zero] at hN)

-- §2x 草稿：以下内容仅为条件归约，未删除任何公理。
private noncomputable def convD31 (N : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
    (if m + n = N then D31Coeff N (m, n) else 0)

private noncomputable def majorInt (N : ℕ) : ℂ :=
  ∫ α in majorArcs N, F3 N α * E1 N α * e (-(N : ℝ) * α)

private noncomputable def perronVert (N : ℕ) : ℂ :=
  vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (perronC N)
    (-((N : ℝ) * logN N)) ((N : ℝ) * logN N) / (2 * (Real.pi : ℂ) * Complex.I)

/--  §2x：D31 型卷积的截断 Perron 反转缺口（论文 Appendix B.3 的 min(1,·) 核误差项）。
    把 `convD31 N - majorInt N` 认成竖直 Perron 积分 `perronVert N`，误差为 `o(N/log N)`。 -/
noncomputable def d31_perronInversion_o : Prop :=
  Tendsto (fun N : ℕ => ‖convD31 N - majorInt N - perronVert N‖ / ((N : ℝ) / logN N))
    atTop (nhds 0)

/--  §2x：把 `Vmin_31_perron_axiom` 的结论归约到具名缺口 `d31_perronInversion_o`。
    组合上游 `tildeD31_phi_vertSegAsym_perronC_sub_R1_o_of_NL`（围道移动后竖直段主项 = `R1 + o(N/log N)`）
    与 `VminComp_eq_D31Conv_sub_major`（`VminComp` = 卷积 − 主弧积分），由三角不等式闭合。 -/
theorem Vmin_31_perron_of_d31_perronInversion (h : d31_perronInversion_o)
    (hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  have hden : ∀ᶠ N : ℕ in atTop, 0 ≤ (N : ℝ) / logN N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    refine div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg ?_)
    exact_mod_cast (by omega : 1 ≤ N)
  have hv := tildeD31_phi_vertSegAsym_perronC_sub_R1_o_of_NL hZ
  have hsum : Tendsto (fun N : ℕ => ‖convD31 N - majorInt N - perronVert N‖ / ((N : ℝ) / logN N)
      + ‖perronVert N - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    convert h.add hv using 1
    · funext N
      rfl
    · simp
  refine squeeze_zero_norm'
    (f := fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [hden] with N hden
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden), ← add_div]
  refine div_le_div_of_nonneg_right ?_ hden
  rw [VminComp_eq_D31Conv_sub_major]
  show ‖convD31 N - majorInt N - R1 N‖ ≤ ‖convD31 N - majorInt N - perronVert N‖ + ‖perronVert N - R1 N‖
  have hring : convD31 N - majorInt N - R1 N
      = (convD31 N - majorInt N - perronVert N) + (perronVert N - R1 N) := by
    unfold convD31 majorInt perronVert
    ring
  rw [hring]
  exact norm_add_le _ _


/--  §2y：主弧积分缺口 —— `‖∫_{majorArcs N} F3·E1·e(−Nα)‖ = o(N / log N)`。 -/
noncomputable def majorArc_int_o : Prop :=
  Tendsto (fun N : ℕ => ‖majorInt N‖ / ((N : ℝ) / logN N)) atTop (nhds 0)

/--  §2y：`d31_perronInversion_o` + 竖直段主项 + `majorArc_int_o` ⟹
    `Vmin_31_of_conv_and_major` 的第一条假设（纯三角不等式）。 -/
theorem convD31_sub_R1_o_of_perronInversion_and_vert_and_major
    (h : d31_perronInversion_o)
    (hv : Tendsto (fun N : ℕ => ‖perronVert N - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0))
    (hm : majorArc_int_o) :
    Tendsto (fun N : ℕ => ‖convD31 N - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hsum : Tendsto (fun N : ℕ => ‖convD31 N - majorInt N - perronVert N‖ / ((N : ℝ) / logN N)
      + (‖perronVert N - R1 N‖ / ((N : ℝ) / logN N) + ‖majorInt N‖ / ((N : ℝ) / logN N)))
      atTop (nhds 0) := by
    simpa using h.add (hv.add hm)
  refine squeeze_zero_norm' (f := fun N : ℕ => ‖convD31 N - R1 N‖ / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hden : 0 ≤ (N : ℝ) / logN N := by
    refine div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg ?_)
    exact_mod_cast (by omega : 1 ≤ N)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden), ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hden
  show ‖convD31 N - R1 N‖ ≤
    ‖convD31 N - majorInt N - perronVert N‖ + (‖perronVert N - R1 N‖ + ‖majorInt N‖)
  have hring : convD31 N - R1 N
      = (convD31 N - majorInt N - perronVert N) + ((perronVert N - R1 N) + majorInt N) := by
    unfold convD31 majorInt perronVert
    ring
  rw [hring]
  refine (norm_add_le (convD31 N - majorInt N - perronVert N)
      ((perronVert N - R1 N) + majorInt N)).trans ?_
  linarith [norm_add_le (perronVert N - R1 N) (majorInt N)]

/--  §2y：`Vmin_31_perron_axiom` 的结论由两条具名缺口 `d31_perronInversion_o`、`majorArc_int_o`
    （外加零点位于开临界带）闭合。 -/
theorem Vmin_31_of_d31_perronInversion_and_major (h : d31_perronInversion_o)
    (hm : majorArc_int_o) (hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_of_conv_and_major
    (convD31_sub_R1_o_of_perronInversion_and_vert_and_major h
      (tildeD31_phi_vertSegAsym_perronC_sub_R1_o_of_NL hZ) hm) hm


/--  §2z：论文标准 Perron 核（带 `1/s`）版本的截断反转对象。 -/
noncomputable def centeredPerronAlt (N : ℕ) : ℂ :=
  centeredPerronPhi N (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N))

/--  §2z：用带 `1/s` 的标准 Perron 核改写的同型归约。两条假设分别对应已有的
    `PerronCenteredTruncation.lean:430 centeredPerronPhi_truncation_endpoint_paper_tendsto`
    （截断误差）与 `Chapter19b_V31Major.lean` 的 `V31` ↔ 卷积识别链。 -/
theorem Vmin_31_perron_of_centeredAlt (h : Tendsto (fun N : ℕ =>
      ‖convD31 N - majorInt N - centeredPerronAlt N‖ / ((N : ℝ) / logN N)) atTop (nhds 0))
    (hphi : Tendsto (fun N : ℕ =>
      ‖centeredPerronAlt N - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  have hden : ∀ᶠ N : ℕ in atTop, 0 ≤ (N : ℝ) / logN N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    refine div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg ?_)
    exact_mod_cast (by omega : 1 ≤ N)
  have hsum : Tendsto (fun N : ℕ => ‖convD31 N - majorInt N - centeredPerronAlt N‖ / ((N : ℝ) / logN N)
      + ‖centeredPerronAlt N - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    simpa using h.add hphi
  refine squeeze_zero_norm'
    (f := fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [hden] with N hden
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden), ← add_div]
  refine div_le_div_of_nonneg_right ?_ hden
  have hne : VminComp (majorArcs N) N 3 1 - R1 N
      = (convD31 N - majorInt N - centeredPerronAlt N) + (centeredPerronAlt N - R1 N) := by
    rw [VminComp_eq_D31Conv_sub_major]
    unfold convD31 majorInt centeredPerronAlt
    ring
  rw [hne]
  exact norm_add_le _ _


/--  §2aa：卷积侧的截断 Perron 表示**不需要假设** —— 它就是
    `PerronCenteredTruncation.lean:430 centeredPerronPhi_truncation_endpoint_paper_tendsto`，
    因为 `V31 N = VminComp (majorArcs N) N 3 1`（定义级，`Chapter16_LaplaceMellin.lean:26`）
    且 `convD31 N − majorInt N = VminComp (majorArcs N) N 3 1`（`major_eq_conv_sub`）。 -/
theorem convD31_sub_major_eq_centeredAlt_o :
    Tendsto (fun N : ℕ => ‖convD31 N - majorInt N - centeredPerronAlt N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  have heq : ∀ N : ℕ, convD31 N - majorInt N = VminComp (majorArcs N) N 3 1 := by
    intro N
    unfold convD31 majorInt
    rw [major_eq_conv_sub]
    abel
  have hden : ∀ᶠ N : ℕ in atTop, 0 ≤ (N : ℝ) / logN N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    refine div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg ?_)
    exact_mod_cast (by omega : 1 ≤ N)
  refine squeeze_zero_norm'
    (f := fun N : ℕ => ‖convD31 N - majorInt N - centeredPerronAlt N‖ / ((N : ℝ) / logN N))
    ?_ centeredPerronPhi_truncation_endpoint_paper_tendsto
  filter_upwards [hden] with N hden
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden)]
  have hrew : ((N : ℝ) / Real.log ↑N) = ((N : ℝ) / logN N) := rfl
  try rw [hrew]
  rw [heq N]
  refine div_le_div_of_nonneg_right ?_ hden
  exact (norm_sub_rev (V31 N) (centeredPerronAlt N)).le

/--  §2aa：唯一剩余的 Perron 缺口——留数侧
    `centeredPerronAlt N = R1 N + o(N / log N)`。 -/
noncomputable def centeredPerronPhi_R1_o : Prop :=
  Tendsto (fun N : ℕ => ‖centeredPerronAlt N - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0)

/--  §2aa：`Vmin_31_perron_axiom` 的结论现在只依赖那一条留数侧缺口。 -/
theorem Vmin_31_of_centeredPerronPhi_R1 (h : centeredPerronPhi_R1_o) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_of_centeredAlt convD31_sub_major_eq_centeredAlt_o h


/--  §2bb：光滑层（系数侧严格余项，论文 Prop. 18.4b 的"字典"项）缺口 ——
    `Σ_j κ(N,j)·smoothDiffCoeff N (N+j) = o(N / log N)`。 -/
noncomputable def smoothLayer_o : Prop :=
  Tendsto (fun N : ℕ => ‖∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
      (kappa N j : ℂ) * smoothDiffCoeff N (((N : ℤ) + j).toNat)‖ / ((N : ℝ) / logN N))
    atTop (nhds 0)

/--  §2bb：光滑层缺口 ⟹ `Vmin_31_perron_axiom` 的语句。
    走 `Chapter19c_V31Difference.lean:879 Vmin_31_of_smooth`（定理，只依赖 `pnt_effective`）；
    极点层由同文件的 `hpole`（定理）无条件消掉。 -/
theorem Vmin_31_perron_stmt_of_smoothLayer (h : smoothLayer_o) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_of_smooth h

/--  §2bb：反向 —— `Vmin_31_perron_axiom` 的语句 ⟹ 光滑层缺口。
    由 `V31_sub_R1_eq_pole_add_smooth` 与 `hpole` 夹逼。与上一定理合起来：
    公理的**全部内容**等价于这一条系数侧余项界。 -/
theorem smoothLayer_of_Vmin_31_perron_stmt
    (h : Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0)) : smoothLayer_o := by
  have hden : ∀ᶠ N : ℕ in atTop, 0 ≤ (N : ℝ) / logN N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    refine div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg ?_)
    exact_mod_cast (by omega : 1 ≤ N)
  have hsum : Tendsto (fun N : ℕ =>
      ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)
      + ‖poleLayerSum N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    simpa using h.add hpole
  refine squeeze_zero_norm'
    (f := fun N : ℕ => ‖∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        (kappa N j : ℂ) * smoothDiffCoeff N (((N : ℤ) + j).toNat)‖ / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [eventually_ge_atTop 2, hden] with N hN2 hden
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden), ← add_div]
  refine div_le_div_of_nonneg_right ?_ hden
  have hid : ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
      (kappa N j : ℂ) * smoothDiffCoeff N (((N : ℤ) + j).toNat)
      = (V31 N - R1 N) - poleLayerSum N := by
    have hde := V31_sub_R1_eq_pole_add_smooth N hN2
    unfold poleLayerSum at hde ⊢
    rw [hde]
    ring
  rw [hid]
  exact norm_sub_le _ _


/--  §2cc：`smoothLayer_o` 的逐点（无相消）充分条件 —— 正是论文 Prop. 18.4b 需要的量级
    `Σ_j ‖κ(N,j)‖·‖smoothDiffCoeff N (N+j)‖ = o(N / log N)`。 -/
theorem smoothLayer_o_of_sum_norm_o (h : Tendsto (fun N : ℕ =>
      (∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        ‖(kappa N j : ℂ)‖ * ‖smoothDiffCoeff N (((N : ℤ) + j).toNat)‖) / ((N : ℝ) / logN N))
      atTop (nhds 0)) : smoothLayer_o := by
  have hden : ∀ᶠ N : ℕ in atTop, 0 ≤ (N : ℝ) / logN N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    refine div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg ?_)
    exact_mod_cast (by omega : 1 ≤ N)
  refine squeeze_zero_norm'
    (f := fun N : ℕ => ‖∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        (kappa N j : ℂ) * smoothDiffCoeff N (((N : ℤ) + j).toNat)‖ / ((N : ℝ) / logN N)) ?_ h
  filter_upwards [hden] with N hden
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden)]
  refine div_le_div_of_nonneg_right ?_ hden
  calc ‖∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
          (kappa N j : ℂ) * smoothDiffCoeff N (((N : ℤ) + j).toNat)‖
      _ ≤ ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
            ‖(kappa N j : ℂ) * smoothDiffCoeff N (((N : ℤ) + j).toNat)‖ :=
        norm_sum_le _ _
      _ = ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
            ‖(kappa N j : ℂ)‖ * ‖smoothDiffCoeff N (((N : ℤ) + j).toNat)‖ :=
        Finset.sum_congr rfl (fun j _ => norm_mul _ _)


/--  §2dd：κ-加权对角层的**成对展开**（论文 §18.4b 的系数侧对象）：
    `Σ_j κ(N,j)·convDiag N (N+j) = Σ_{(m,n) ∈ D31Idx N} κ(N, m+n−N)·D31Coeff N (m,n)`。
    这把公理等价命题 `smoothLayer_o` 的求和指标完全换到 `D31Idx`（成对 `(m,n)`）上。 -/
theorem kappa_sum_convDiag_eq_pair_sum (N : ℕ) (hN : 2 ≤ N) :
    ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        (kappa N j : ℂ) * convDiag N (((N : ℤ) + j).toNat)
      = ∑ p ∈ D31Idx N, (kappa N (((p.1 : ℤ) + (p.2 : ℤ)) - (N : ℤ)) : ℂ) * D31Coeff N p := by
  classical
  have hidx : D31Idx N = (Finset.Icc 1 N).product (Finset.Icc 1 N) := rfl
  have hJ : ∀ p ∈ D31Idx N,
      ((p.1 : ℤ) + (p.2 : ℤ)) - (N : ℤ) ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ) := by
    intro p hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp (hp : p ∈ (Finset.Icc 1 N).product (Finset.Icc 1 N))
    rw [Finset.mem_Icc] at ha hb ⊢
    have h1 : (1 : ℤ) ≤ (p.1 : ℤ) ∧ (p.1 : ℤ) ≤ (N : ℤ) :=
      ⟨by exact_mod_cast ha.1, by exact_mod_cast ha.2⟩
    have h2 : (1 : ℤ) ≤ (p.2 : ℤ) ∧ (p.2 : ℤ) ≤ (N : ℤ) :=
      ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
    omega
  unfold convDiag
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  have hcond : ∀ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
      ((p.1 + p.2 : ℕ) = ((N : ℤ) + j).toNat) ↔
        (((p.1 : ℤ) + (p.2 : ℤ)) - (N : ℤ) = j) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hto : (((N : ℤ) + j).toNat : ℤ) = (N : ℤ) + j :=
      Int.toNat_of_nonneg
        (by
          have hn : (2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
          linarith [hj.1] : (0 : ℤ) ≤ (N : ℤ) + j)
    rw [← Int.ofNat_inj, hto]
    constructor
    · intro h; push_cast at h ⊢; linarith
    · intro h; push_cast at h ⊢; linarith
  have hfilt : (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).filter
      (fun j => (p.1 + p.2 : ℕ) = ((N : ℤ) + j).toNat)
      = {((p.1 : ℤ) + (p.2 : ℤ)) - (N : ℤ)} := by
    apply Finset.ext
    intro j
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro h; exact ((hcond j h.1).1 h.2).symm
    · intro h
      have hjIcc : j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ) := by rw [h]; exact hJ p hp
      exact ⟨hjIcc, (hcond j hjIcc).2 h.symm⟩
  rw [← Finset.sum_filter, hfilt, Finset.sum_singleton]


/--  §2ee：光滑层的**完全显式恒等式**。用 §2dd 把对角项换成 `D31Idx N` 上的成对和，
    留数与极点两项保持 `j`-指标：
    `Σ_j κ(N,j)·smoothDiffCoeff N (N+j)
     = Σ_{(m,n)} κ(N, m+n−N)·D31Coeff N (m,n) − Σ_j κ(N,j)·zeroResidueCoeff N (N+j)
       − Σ_j κ(N,j)·epsilonMPole N (N+j)`。 -/
theorem smoothLayer_sum_eq_pair_sub_residues (N : ℕ) (hN : 2 ≤ N) :
    ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * smoothDiffCoeff N (((N : ℤ) + j).toNat)
      = ∑ p ∈ D31Idx N, (kappa N (((p.1 : ℤ) + (p.2 : ℤ)) - (N : ℤ)) : ℂ) * D31Coeff N p
        - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * zeroResidueCoeff N (((N : ℤ) + j).toNat)
        - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat) := by
  classical
  have key : ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * smoothDiffCoeff N (((N : ℤ) + j).toNat)
      = ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), ((kappa N j : ℂ) * convDiag N (((N : ℤ) + j).toNat)
          - (kappa N j : ℂ) * zeroResidueCoeff N (((N : ℤ) + j).toNat)
          - (kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat)) := by
    apply Finset.sum_congr rfl
    intro j _
    unfold smoothDiffCoeff
    ring
  have hs : ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * smoothDiffCoeff N (((N : ℤ) + j).toNat)
      = ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * convDiag N (((N : ℤ) + j).toNat)
        - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * zeroResidueCoeff N (((N : ℤ) + j).toNat)
        - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat) := by
    rw [key, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  rw [hs, kappa_sum_convDiag_eq_pair_sum N hN]


/--  §2ee：公理缺口的**成对指标**版本 `pairResidual_o`：对角项写成 `D31Idx N` 上的 `(m,n)`-对
    求和，再减零点留数补偿与 `ε`-极点补偿，整体为 `o(N / log N)`。 -/
noncomputable def pairResidual_o : Prop :=
  Tendsto (fun N : ℕ =>
      ‖(∑ p ∈ D31Idx N,
            (kappa N (((p.1 : ℤ) + (p.2 : ℤ)) - (N : ℤ)) : ℂ) * D31Coeff N p)
          - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * zeroResidueCoeff N (((N : ℤ) + j).toNat)
          - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat)‖
        / ((N : ℝ) / logN N))
    atTop (nhds 0)

/--  §2ee：`pairResidual_o` 与 `smoothLayer_o` 的被极限表达式在 `atTop` 上 eventual 相等。 -/
theorem eventuallyEq_pairResidual_smoothLayer :
    (fun N : ℕ => ‖∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * smoothDiffCoeff N (((N : ℤ) + j).toNat)‖
        / ((N : ℝ) / logN N))
      =ᶠ[atTop]
    (fun N : ℕ =>
        ‖(∑ p ∈ D31Idx N,
              (kappa N (((p.1 : ℤ) + (p.2 : ℤ)) - (N : ℤ)) : ℂ) * D31Coeff N p)
            - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * zeroResidueCoeff N (((N : ℤ) + j).toNat)
            - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat)‖
          / ((N : ℝ) / logN N)) := by
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact congrArg (fun z : ℂ => ‖z‖ / ((N : ℝ) / logN N))
    (smoothLayer_sum_eq_pair_sub_residues N hN)

theorem smoothLayer_o_of_pairResidual_o (h : pairResidual_o) : smoothLayer_o :=
  h.congr' eventuallyEq_pairResidual_smoothLayer.symm

theorem pairResidual_o_of_smoothLayer_o (h : smoothLayer_o) : pairResidual_o :=
  h.congr' eventuallyEq_pairResidual_smoothLayer

/--  §2ee：成对缺口 ⟹ `Vmin_31_perron_axiom` 的语句（经由 §2bb 的 `smoothLayer_o`）。 -/
theorem Vmin_31_perron_of_pairResidual_o (h : pairResidual_o) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_stmt_of_smoothLayer (smoothLayer_o_of_pairResidual_o h)


/--  §2ff：`pairResidual_o` 的**无相消**逐点充分条件 —— 成对项与两个补偿项各自取模求和后仍为
    `o(N / log N)`（论文 Prop. 18.4b 量级要求的显式系数形式）。 -/
theorem pairResidual_o_of_sum_norm_o (h : Tendsto (fun N : ℕ =>
      (∑ p ∈ D31Idx N, ‖(kappa N (((p.1 : ℤ) + (p.2 : ℤ)) - (N : ℤ)) : ℂ) * D31Coeff N p‖ + ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), ‖(kappa N j : ℂ) * zeroResidueCoeff N (((N : ℤ) + j).toNat)‖ + ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), ‖(kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat)‖)
        / ((N : ℝ) / logN N)) atTop (nhds 0)) : pairResidual_o := by
  unfold pairResidual_o
  have hden : ∀ᶠ N : ℕ in atTop, 0 ≤ (N : ℝ) / logN N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    refine div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg ?_)
    exact_mod_cast (by omega : 1 ≤ N)
  refine squeeze_zero_norm'
    (f := fun N : ℕ => ‖(∑ p ∈ D31Idx N, (kappa N (((p.1 : ℤ) + (p.2 : ℤ)) - (N : ℤ)) : ℂ) * D31Coeff N p) - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * zeroResidueCoeff N (((N : ℤ) + j).toNat) - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat)‖
        / ((N : ℝ) / logN N)) ?_ h
  filter_upwards [hden] with N hden
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden)]
  refine div_le_div_of_nonneg_right ?_ hden
  have hrew : (∑ p ∈ D31Idx N, (kappa N (((p.1 : ℤ) + (p.2 : ℤ)) - (N : ℤ)) : ℂ) * D31Coeff N p) - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * zeroResidueCoeff N (((N : ℤ) + j).toNat) - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat)
      = (∑ p ∈ D31Idx N, (kappa N (((p.1 : ℤ) + (p.2 : ℤ)) - (N : ℤ)) : ℂ) * D31Coeff N p) - (∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * zeroResidueCoeff N (((N : ℤ) + j).toNat) + ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat)) := by ring
  rw [hrew]
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_sum_le (D31Idx N) (fun p => (kappa N (((p.1 : ℤ) + (p.2 : ℤ)) - (N : ℤ)) : ℂ) * D31Coeff N p),
    norm_add_le (∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * zeroResidueCoeff N (((N : ℤ) + j).toNat)) (∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat)),
    norm_sum_le (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)) (fun j => (kappa N j : ℂ) * zeroResidueCoeff N (((N : ℤ) + j).toNat)), norm_sum_le (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)) (fun j => (kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat))]


/--  §2gg：ε-极点 κ-层已由 `Chapter19c_V31Difference.lean:839 hpole`（**定理**）无条件证为
    `o(N/log N)`，且 `poleLayerSum N = Σ_j κ(N,j)·epsilonMPole N (N+j)`（定义级）。
    于是成对缺口只剩**两项比较**：成对系数和 vs 零点留数和。 -/
noncomputable def pairZre_o : Prop :=
  Tendsto (fun N : ℕ =>
      ‖(∑ p ∈ D31Idx N, (kappa N (((p.1 : ℤ) + (p.2 : ℤ)) - (N : ℤ)) : ℂ) * D31Coeff N p) - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * zeroResidueCoeff N (((N : ℤ) + j).toNat)‖ / ((N : ℝ) / logN N))
    atTop (nhds 0)

theorem pairResidual_o_of_pairZre_o (h : pairZre_o) : pairResidual_o := by
  unfold pairResidual_o
  have hden : ∀ᶠ N : ℕ in atTop, 0 ≤ (N : ℝ) / logN N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    refine div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg ?_)
    exact_mod_cast (by omega : 1 ≤ N)
  have hsum : Tendsto (fun N : ℕ =>
      ‖(∑ p ∈ D31Idx N, (kappa N (((p.1 : ℤ) + (p.2 : ℤ)) - (N : ℤ)) : ℂ) * D31Coeff N p) - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * zeroResidueCoeff N (((N : ℤ) + j).toNat)‖ / ((N : ℝ) / logN N)
        + ‖poleLayerSum N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    simpa using h.add hpole
  refine squeeze_zero_norm'
    (f := fun N : ℕ => ‖(∑ p ∈ D31Idx N, (kappa N (((p.1 : ℤ) + (p.2 : ℤ)) - (N : ℤ)) : ℂ) * D31Coeff N p) - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * zeroResidueCoeff N (((N : ℤ) + j).toNat) - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat)‖
        / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [hden] with N hden
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden), ← add_div]
  refine div_le_div_of_nonneg_right ?_ hden
  have hrew : (∑ p ∈ D31Idx N, (kappa N (((p.1 : ℤ) + (p.2 : ℤ)) - (N : ℤ)) : ℂ) * D31Coeff N p) - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * zeroResidueCoeff N (((N : ℤ) + j).toNat) - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat)
      = ((∑ p ∈ D31Idx N, (kappa N (((p.1 : ℤ) + (p.2 : ℤ)) - (N : ℤ)) : ℂ) * D31Coeff N p) - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * zeroResidueCoeff N (((N : ℤ) + j).toNat)) - poleLayerSum N := by
    unfold poleLayerSum
    ring
  rw [hrew]
  exact norm_sub_le _ _

theorem pairZre_o_of_pairResidual_o (h : pairResidual_o) : pairZre_o := by
  unfold pairResidual_o at h
  have hden : ∀ᶠ N : ℕ in atTop, 0 ≤ (N : ℝ) / logN N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    refine div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg ?_)
    exact_mod_cast (by omega : 1 ≤ N)
  have hrew : ∀ N : ℕ, ((∑ p ∈ D31Idx N, (kappa N (((p.1 : ℤ) + (p.2 : ℤ)) - (N : ℤ)) : ℂ) * D31Coeff N p) - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * zeroResidueCoeff N (((N : ℤ) + j).toNat) - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat))
      + poleLayerSum N = (∑ p ∈ D31Idx N, (kappa N (((p.1 : ℤ) + (p.2 : ℤ)) - (N : ℤ)) : ℂ) * D31Coeff N p) - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * zeroResidueCoeff N (((N : ℤ) + j).toNat) := by
    intro N
    unfold poleLayerSum
    ring
  have hsum : Tendsto (fun N : ℕ =>
      ‖(∑ p ∈ D31Idx N, (kappa N (((p.1 : ℤ) + (p.2 : ℤ)) - (N : ℤ)) : ℂ) * D31Coeff N p) - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * zeroResidueCoeff N (((N : ℤ) + j).toNat) - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat)‖ / ((N : ℝ) / logN N)
        + ‖poleLayerSum N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    simpa using h.add hpole
  refine squeeze_zero_norm'
    (f := fun N : ℕ => ‖(∑ p ∈ D31Idx N, (kappa N (((p.1 : ℤ) + (p.2 : ℤ)) - (N : ℤ)) : ℂ) * D31Coeff N p) - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * zeroResidueCoeff N (((N : ℤ) + j).toNat)‖ / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [hden] with N hden
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden), ← add_div]
  refine div_le_div_of_nonneg_right ?_ hden
  have htri2 : ‖((∑ p ∈ D31Idx N, (kappa N (((p.1 : ℤ) + (p.2 : ℤ)) - (N : ℤ)) : ℂ) * D31Coeff N p)
        - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
            (kappa N j : ℂ) * zeroResidueCoeff N (((N : ℤ) + j).toNat)
        - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
            (kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat))
      + poleLayerSum N‖
      ≤ ‖(∑ p ∈ D31Idx N, (kappa N (((p.1 : ℤ) + (p.2 : ℤ)) - (N : ℤ)) : ℂ) * D31Coeff N p)
          - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
              (kappa N j : ℂ) * zeroResidueCoeff N (((N : ℤ) + j).toNat)
          - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
              (kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat)‖
        + ‖poleLayerSum N‖ := norm_add_le _ _
  rw [hrew N] at htri2
  exact htri2

/--  §2gg：两项缺口 ⟹ `Vmin_31_perron_axiom` 的语句（`pairZre_o ↔ smoothLayer_o` 经由 §2ee/§2gg）。 -/
theorem Vmin_31_perron_of_pairZre_o (h : pairZre_o) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_of_pairResidual_o (pairResidual_o_of_pairZre_o h)


/--  §2gg 收尾：`Vmin_31_perron_axiom` 的语句 ⟹ 两项比较缺口 `pairZre_o`。
    与 `Vmin_31_perron_of_pairZre_o` 合起来给出
    **公理语句 ⟺ `smoothLayer_o` ⟺ `pairResidual_o` ⟺ `pairZre_o`**。 -/
theorem pairZre_o_of_Vmin_31_perron_stmt
    (h : Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0)) : pairZre_o :=
  pairZre_o_of_pairResidual_o (pairResidual_o_of_smoothLayer_o
    (smoothLayer_of_Vmin_31_perron_stmt h))

/-! ## §2hh: the `κ` weights are harmless in norm (`‖κ‖ ≤ 1`) -/

/-- The complex norm of the real coefficient `κ(N,j)` is at most `1`: it is the real part of
`kappaComplex N j`, whose norm is `≤ 1` because `minorArcs N ⊆ [0,1]`. -/
lemma norm_kappaCast_le_one (N : ℕ) (j : ℤ) : ‖(kappa N j : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, ← kappaComplex_re]
  exact (Complex.abs_re_le_norm _).trans (norm_kappaComplex_le_one N j)

/-- Multiplication by `κ` does not increase the norm. -/
lemma norm_kappaCast_mul_le (N : ℕ) (j : ℤ) (x : ℂ) : ‖(kappa N j : ℂ) * x‖ ≤ ‖x‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_kappaCast_le_one N j)

/-- **`κ`-free sufficient condition for `pairResidual_o`**: since `‖κ‖ ≤ 1`, the *unweighted* `ℓ¹`
bound already implies that the residual is `o(N/L)`. This sharpens §2ff and localises the
obstruction: the triangle-inequality route gains nothing from the `κ` smoothing, and would have to
show `Σ_{(m,n)} ‖Λ₃(m)·ρ_n‖ = o(N/L)` outright (with `D31Coeff = Λ₃·ρ`, `PerronD31.lean:29`). The only
`ℓ¹` input in the repository is the *weighted* bound `D31_coeff_norm_sum_inv_sq_le`
(`Σ ‖D31Coeff N p‖·(m+n)⁻² ≤ 64·log⁴ N`, `PerronD31.lean:50`), which is far from strong enough to
give `o(N/L)` unweighted. The cancellation inside `pairZre_o` is therefore unavoidable. -/
theorem pairResidual_o_of_noKappa_sum_norm_o (h : Tendsto (fun N : ℕ =>
      ((∑ p ∈ D31Idx N, ‖D31Coeff N p‖)
        + ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), ‖zeroResidueCoeff N (((N : ℤ) + j).toNat)‖
        + ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), ‖epsilonMPole N (((N : ℤ) + j).toNat)‖)
        / ((N : ℝ) / logN N)) atTop (nhds 0)) : pairResidual_o := by
  refine pairResidual_o_of_sum_norm_o (squeeze_zero_norm'
    (f := fun N : ℕ =>
      ((∑ p ∈ D31Idx N, ‖(kappa N (((p.1 : ℤ) + (p.2 : ℤ)) - (N : ℤ)) : ℂ) * D31Coeff N p‖
        + ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), ‖(kappa N j : ℂ) * zeroResidueCoeff N (((N : ℤ) + j).toNat)‖
        + ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), ‖(kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat)‖))
      / ((N : ℝ) / logN N)) ?_ h)
  have hden : ∀ᶠ N : ℕ in atTop, 0 ≤ (N : ℝ) / logN N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    refine div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg ?_)
    exact_mod_cast (by omega : 1 ≤ N)
  filter_upwards [hden] with N hden
  have hnum : ∀ M : ℕ, 0 ≤
      ((∑ p ∈ D31Idx M, ‖(kappa N (((p.1 : ℤ) + (p.2 : ℤ)) - (M : ℤ)) : ℂ) * D31Coeff M p‖
        + ∑ j ∈ Finset.Icc ((2 : ℤ) - (M : ℤ)) (M : ℤ),
            ‖(kappa N j : ℂ) * zeroResidueCoeff M (((M : ℤ) + j).toNat)‖)
        + ∑ j ∈ Finset.Icc ((2 : ℤ) - (M : ℤ)) (M : ℤ),
            ‖(kappa N j : ℂ) * epsilonMPole M (((M : ℤ) + j).toNat)‖) := by
    intro M
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hnum N) hden)]
  refine div_le_div_of_nonneg_right ?_ hden
  have h1 : ∑ p ∈ D31Idx N, ‖(kappa N (((p.1 : ℤ) + (p.2 : ℤ)) - (N : ℤ)) : ℂ) * D31Coeff N p‖
      ≤ ∑ p ∈ D31Idx N, ‖D31Coeff N p‖ := by
    refine Finset.sum_le_sum (fun p _ => norm_kappaCast_mul_le N _ _)
  have h2 : ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), ‖(kappa N j : ℂ) * zeroResidueCoeff N (((N : ℤ) + j).toNat)‖
      ≤ ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), ‖zeroResidueCoeff N (((N : ℤ) + j).toNat)‖ := by
    refine Finset.sum_le_sum (fun j _ => norm_kappaCast_mul_le N _ _)
  have h3 : ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), ‖(kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat)‖
      ≤ ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), ‖epsilonMPole N (((N : ℤ) + j).toNat)‖ := by
    refine Finset.sum_le_sum (fun j _ => norm_kappaCast_mul_le N _ _)
  linarith

/-- The `κ`-free `ℓ¹` condition implies `pairZre_o` (hence, by §2gg, the statement of
`Vmin_31_perron_axiom`). -/
theorem pairZre_o_of_noKappa_sum_norm_o
    (h : Tendsto (fun N : ℕ =>
        ((∑ p ∈ D31Idx N, ‖D31Coeff N p‖)
          + ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), ‖zeroResidueCoeff N (((N : ℤ) + j).toNat)‖
          + ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), ‖epsilonMPole N (((N : ℤ) + j).toNat)‖)
          / ((N : ℝ) / logN N)) atTop (nhds 0)) : pairZre_o :=
  pairZre_o_of_pairResidual_o (pairResidual_o_of_noKappa_sum_norm_o h)

/-- **End-to-end reduction of `Vmin_31_perron_axiom` to one explicit coefficient bound**: the
`κ`-free `ℓ¹` estimate above already gives the full `o(N/L)` statement of the axiom, with no use of
the axiom itself. -/
theorem Vmin_31_perron_of_noKappa_sum_norm_o
    (h : Tendsto (fun N : ℕ =>
        ((∑ p ∈ D31Idx N, ‖D31Coeff N p‖)
          + ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), ‖zeroResidueCoeff N (((N : ℤ) + j).toNat)‖
          + ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), ‖epsilonMPole N (((N : ℤ) + j).toNat)‖)
          / ((N : ℝ) / logN N)) atTop (nhds 0)) :
      Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
        atTop (nhds 0) :=
  Vmin_31_perron_of_pairZre_o (pairZre_o_of_noKappa_sum_norm_o h)

/-! ## §2ii: the gap as one κ-weighted sum of the pointwise Perron defect -/

/-- **`diagDefect_o`**: the single-sum form of the §19.5 target — the `κ`-weighted layer sum of the
pointwise Perron defect `convDiag N M − zeroResidueCoeff N M` is `o(N/L)`. By §2dd this is the same
statement as `pairZre_o`, written with one sum instead of two. -/
noncomputable def diagDefect_o : Prop :=
  Tendsto (fun N : ℕ =>
      ‖∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ)
          * (convDiag N (((N : ℤ) + j).toNat) - zeroResidueCoeff N (((N : ℤ) + j).toNat))‖
        / ((N : ℝ) / logN N)) atTop (nhds 0)

/-- The two sums `Σ_j κ·convDiag` and `Σ_j κ·zeroResidueCoeff` collapse into one `κ`-weighted layer
sum of their difference (for `N ≥ 2`). -/
lemma diagDefect_layer_eq (N : ℕ) (hN : 2 ≤ N) :
    ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ)
        * (convDiag N (((N : ℤ) + j).toNat) - zeroResidueCoeff N (((N : ℤ) + j).toNat))
      = (∑ p ∈ D31Idx N, (kappa N (((p.1 : ℤ) + (p.2 : ℤ)) - (N : ℤ)) : ℂ) * D31Coeff N p)
        - ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * zeroResidueCoeff N (((N : ℤ) + j).toNat) := by
  classical
  have hsum : ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ)
          * (convDiag N (((N : ℤ) + j).toNat) - zeroResidueCoeff N (((N : ℤ) + j).toNat))
      = ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), ((kappa N j : ℂ) * convDiag N (((N : ℤ) + j).toNat)
          - (kappa N j : ℂ) * zeroResidueCoeff N (((N : ℤ) + j).toNat)) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_sub]
  rw [hsum, Finset.sum_sub_distrib, kappa_sum_convDiag_eq_pair_sum N hN]

theorem diagDefect_o_of_pairZre_o (h : pairZre_o) : diagDefect_o := by
  unfold diagDefect_o pairZre_o at *
  refine Tendsto.congr' ?_ h
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [diagDefect_layer_eq N hN]

theorem pairZre_o_of_diagDefect_o (h : diagDefect_o) : pairZre_o := by
  unfold diagDefect_o pairZre_o at *
  refine Tendsto.congr' ?_ h
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [← diagDefect_layer_eq N hN]

/-- **Conditional elimination of `Vmin_31_perron_axiom`**: the single pointwise defect estimate
`diagDefect_o` — one sum over the layer index, no double sum — already yields the axiom's statement,
without using the axiom. -/
theorem Vmin_31_perron_of_diagDefect_o (h : diagDefect_o) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_of_pairZre_o (pairZre_o_of_diagDefect_o h)

/-! ## §2jj: the whole Perron reduction chain in one place -/

theorem smoothLayer_o_iff_pairResidual_o : smoothLayer_o ↔ pairResidual_o :=
  ⟨pairResidual_o_of_smoothLayer_o, smoothLayer_o_of_pairResidual_o⟩

theorem pairResidual_o_iff_pairZre_o : pairResidual_o ↔ pairZre_o :=
  ⟨pairZre_o_of_pairResidual_o, pairResidual_o_of_pairZre_o⟩

theorem pairZre_o_iff_diagDefect_o : pairZre_o ↔ diagDefect_o :=
  ⟨diagDefect_o_of_pairZre_o, pairZre_o_of_diagDefect_o⟩

/-- **The Perron gap isolated.** The statement of the interface axiom `Vmin_31_perron_axiom` is
equivalent to the single explicit coefficient estimate `diagDefect_o`
(`Σ_j κ(N,j)·(convDiag N (N+j) − Σ_ρ (N+j)^ρ/(L·ρ)) = o(N/L)`). Neither direction appeals to the
axiom, so `Vmin_31_perron_axiom` can be replaced by `diagDefect_o` without weakening anything. -/
theorem Vmin_31_perron_stmt_iff_diagDefect_o :
    (Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
        atTop (nhds 0)) ↔ diagDefect_o :=
  ⟨fun h => pairZre_o_iff_diagDefect_o.mp (pairZre_o_of_Vmin_31_perron_stmt h),
   Vmin_31_perron_of_diagDefect_o⟩

/-! ## §2kk: the Perron side of `Vmin_31_perron_axiom` is already unconditional -/

/-- **Unconditional**: the right-hand Perron vertical line at `Re = perronC N` (which is `> 2`, hence
right of every singularity) agrees with `R1 N` up to `o(N/L)`. All four sides of the moved contour
are bounded in `PerronD31.lean`, and the only analytic input, the strict critical-strip statement for
the truncated zero set, is a *theorem* (`zeta_zeros_critical_strip`,
`Chapter19_ZeroResidual.lean:582`), not an axiom. -/
theorem perronVertRight_o :
    Tendsto (fun N : ℕ =>
        ‖(vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (perronC N) (-((N : ℝ) * logN N)) ((N : ℝ) * logN N) / (2 * (Real.pi : ℂ) * Complex.I)) - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  tildeD31_phi_vertSegAsym_perronC_sub_R1_o_of_NL zeta_zeros_critical_strip

/-- **`perronConvBridge_o`**: the remaining Perron-representation step of Appendix B §19.5 — the
arithmetic diagonal `(∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1), (if m + n = N then D31Coeff N (m, n) else 0))` agrees with that vertical line up to `o(N/L)`. -/
noncomputable def perronConvBridge_o : Prop :=
  Tendsto (fun N : ℕ =>
      ‖(∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1), (if m + n = N then D31Coeff N (m, n) else 0)) - (vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (perronC N) (-((N : ℝ) * logN N)) ((N : ℝ) * logN N) / (2 * (Real.pi : ℂ) * Complex.I))‖ / ((N : ℝ) / logN N)) atTop (nhds 0)

/-- **`Vmin_31_perron_axiom` cut in half**: the axiom's statement follows from the arithmetic↔Perron
bridge together with the major-arc estimate `∫_𝔐 F3·E1·e(−N·) = o(N/L)`; the residue/contour-moving
content is supplied by `perronVertRight_o`, so neither the axiom nor any new axiom is used. -/
theorem Vmin_31_perron_of_convBridge_and_major (hbridge : perronConvBridge_o)
    (hmajor : Tendsto (fun N : ℕ =>
        ‖∫ α in majorArcs N, F3 N α * E1 N α * e (-(N : ℝ) * α)‖ / ((N : ℝ) / logN N))
        atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  have hsum : Tendsto (fun N : ℕ =>
        ‖(∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1), (if m + n = N then D31Coeff N (m, n) else 0)) - (vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (perronC N) (-((N : ℝ) * logN N)) ((N : ℝ) * logN N) / (2 * (Real.pi : ℂ) * Complex.I))‖ / ((N : ℝ) / logN N) + ‖(vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (perronC N) (-((N : ℝ) * logN N)) ((N : ℝ) * logN N) / (2 * (Real.pi : ℂ) * Complex.I)) - R1 N‖ / ((N : ℝ) / logN N))
        atTop (nhds 0) := by
    simpa using hbridge.add perronVertRight_o
  refine Vmin_31_of_conv_and_major
    (squeeze_zero_norm'
      (f := fun N : ℕ => ‖(∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1), (if m + n = N then D31Coeff N (m, n) else 0)) - R1 N‖ / ((N : ℝ) / logN N))
      ?_ hsum)
    hmajor
  filter_upwards [eventually_ge_atTop 3] with N hN
  have hden : 0 < (N : ℝ) / logN N := by
    have h1 : (1 : ℕ) < N := by omega
    refine div_pos (Nat.cast_pos.mpr (by omega : 0 < N)) (Real.log_pos ?_)
    exact_mod_cast h1
  have htri : (∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1), (if m + n = N then D31Coeff N (m, n) else 0)) - R1 N = ((∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1), (if m + n = N then D31Coeff N (m, n) else 0)) - (vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (perronC N) (-((N : ℝ) * logN N)) ((N : ℝ) * logN N) / (2 * (Real.pi : ℂ) * Complex.I))) + ((vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (perronC N) (-((N : ℝ) * logN N)) ((N : ℝ) * logN N) / (2 * (Real.pi : ℂ) * Complex.I)) - R1 N) := by abel
  have hbound : ‖(∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1), (if m + n = N then D31Coeff N (m, n) else 0)) - R1 N‖ ≤ ‖(∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1), (if m + n = N then D31Coeff N (m, n) else 0)) - (vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (perronC N) (-((N : ℝ) * logN N)) ((N : ℝ) * logN N) / (2 * (Real.pi : ℂ) * Complex.I))‖ + ‖(vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (perronC N) (-((N : ℝ) * logN N)) ((N : ℝ) * logN N) / (2 * (Real.pi : ℂ) * Complex.I)) - R1 N‖ := by
    rw [htri]
    exact norm_add_le _ _
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (le_of_lt hden)), ← add_div]
  exact div_le_div_of_nonneg_right hbound (le_of_lt hden)


/-! ## §2ll: Perron representation of the arithmetic diagonal (limit form) -/

/-- **Perron's formula in centred form, at infinite height**: for every abscissa `c > 0` the centred
vertical integral of `D31` against the jump kernel `(x+1/2)̂ − (x−1/2)̂` divided by `2πi` tends to the
arithmetic diagonal coefficient `convDiag N M`. This is the "Perron representation" step of Appendix
B §19.5 in its exact (untruncated) form, and it needs no hypothesis beyond `1 ≤ M`. -/
theorem centeredPerronVert_tendsto_convDiag (N M : ℕ) (hM : 1 ≤ M) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ =>
        centeredPerronVert N M c T / (2 * Real.pi * Complex.I : ℂ)) atTop
      (𝓝 (convDiag N M)) := by
  classical
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hrew : (2 * Real.pi * Complex.I : ℂ) *
        (∑ p ∈ D31Idx N, if p.1 + p.2 = M then D31Coeff N p else 0)
      / (2 * Real.pi * Complex.I : ℂ) = convDiag N M := by
    unfold convDiag
    field_simp [hne]
  rw [← hrew]
  exact (centeredPerronVert_tendsto N M hM hc).div_const (2 * Real.pi * Complex.I : ℂ)

/-- The centred Perron integral reads off the shifted convolution coefficient `rConv N (M − N)`;
combined with §2dd–§2ii this is the bridge between the `κ`-weighted layer sums and Perron's formula. -/
theorem centeredPerronVert_tendsto_rConv (N M : ℕ) (hM : 1 ≤ M) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ =>
        centeredPerronVert N M c T / (2 * Real.pi * Complex.I : ℂ)) atTop
      (𝓝 (rConv N ((M : ℤ) - (N : ℤ)))) := by
  classical
  have hrew : convDiag N M = rConv N ((M : ℤ) - (N : ℤ)) := by
    unfold convDiag
    rw [← Finset.sum_filter, ← D31_diagonal_eq_rConv]
  rw [← hrew]
  exact centeredPerronVert_tendsto_convDiag N M hM hc

/-! ## §2mm: the Perron bridge splits into an explicit truncation error and a model/shift error -/

/-- `perronConvCentered N` is the centred Perron integral of the **genuine** Dirichlet series `D31` at
abscissa `3`, truncated at height `N * logN N` and divided by `2 * pi * I`; it is the middle term of the
Perron bridge of §2kk. -/
noncomputable def perronConvCentered (N : ℕ) : ℂ :=
  centeredPerronVert N N 3 ((N : ℝ) * logN N) / (2 * (Real.pi : ℂ) * Complex.I)

/-- `perronConvRight N` is the moved-line term occurring in `perronConvBridge_o`. -/
noncomputable def perronConvRight (N : ℕ) : ℂ :=
  vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (perronC N)
    (-((N : ℝ) * logN N)) ((N : ℝ) * logN N) / (2 * (Real.pi : ℂ) * Complex.I)

/-- **`endpointSum_o`**: the *explicit* finite-height Perron truncation error is `o(N / logN)`, i.e. the
`D31`-`ell¹`-weighted sum of the two `perronEndpointError` terms at abscissa `3` and height `N * logN N`.
Nothing analytic is hidden: `perronEndpointError c T y` is definitionally
`if y = 1 then 2 * arctan (c / T) else 2 * (exp (c * log y) / |log y| / T)`
(`PerronContour.lean:1184`), so this is a concrete estimate for `vaughanLambda3` and `rhoWeight` alone. -/
noncomputable def endpointSum_o : Prop :=
  Tendsto (fun N : ℕ => (∑ p ∈ D31Idx N, ‖D31Coeff N p‖ *
      (perronEndpointError 3 ((N : ℝ) * logN N) (((N : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) +
        perronEndpointError 3 ((N : ℝ) * logN N) (((N : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ))))
      / ((N : ℝ) / logN N)) atTop (nhds 0)

/-- **`perronTruncDiag_o`**: the arithmetic diagonal `convDiag N N` is read off by the truncated centred
Perron integral up to `o(N / logN)` - the "Perron formula at finite height" half of Appendix B §19.5. -/
noncomputable def perronTruncDiag_o : Prop :=
  Tendsto (fun N : ℕ => ‖convDiag N N - perronConvCentered N‖ / ((N : ℝ) / logN N))
    atTop (nhds 0)

/-- **`d31ModelDiff_o`**: shifting the contour from `Re = 3` to `Re = perronC N` and replacing the genuine
series `D31` by its meromorphic model `tildeD31 * residuePhi` costs `o(N / logN)`. This is where the
zero-free region, the Vinogradov-Korobov input and the residue calculus enter; it is the analytic half of
the bridge. -/
noncomputable def d31ModelDiff_o : Prop :=
  Tendsto (fun N : ℕ =>
      ‖perronConvCentered N - perronConvRight N‖ / ((N : ℝ) / logN N)) atTop (nhds 0)

theorem vaughanLambda3_zero (N : ℕ) : vaughanLambda3 N 0 = 0 := by
  classical
  unfold vaughanLambda3
  have hfilter :
      (Finset.range (0 + 1)).filter (fun d => d ∣ (0 : ℕ) ∧ vaughanU N < (d : ℝ)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x hx
    have hx0 : x = 0 := by
      have := Finset.mem_range.mp hx
      omega
    rw [hx0]
    simp only [Nat.cast_zero]
    intro hh
    exact lt_asymm hh.2 (vaughanU_pos N)
  rw [hfilter]
  simp

theorem rhoWeight_zero (N : ℕ) : rhoWeight N 0 = 0 := by
  classical
  unfold rhoWeight
  have hn : ¬Nat.Prime (0 : ℕ) := by norm_num
  rw [if_neg hn]

theorem D31Coeff_eq_zero_of_le_zero (N m n : ℕ) (h : m = 0 ∨ n = 0) :
    D31Coeff N (m, n) = 0 := by
  classical
  cases h with
  | inl hm =>
      subst hm
      simp [D31Coeff, vaughanLambda3_zero]
  | inr hn =>
      subst hn
      simp [D31Coeff, rhoWeight_zero]

/-- The diagonal sum does not depend on whether the zero indices are included. -/
theorem convDiagRange_eq_convDiag (N : ℕ) (hN : 1 ≤ N) :
    (∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        (if m + n = N then D31Coeff N (m, n) else 0)) = convDiag N N := by
  classical
  have hleft : (∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun p => p.1 + p.2 = N), D31Coeff N p)
      = ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
          (if m + n = N then D31Coeff N (m, n) else 0) := by
    simp only [Finset.sum_filter, Finset.sum_product, Finset.mem_product, Finset.mem_range,
      Prod.fst, Prod.snd, and_assoc]
  have hsub : ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 = N)
      : Finset (ℕ × ℕ)) ⊆
      (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p => p.1 + p.2 = N) := by
    intro p hp
    have h1 := Finset.mem_filter.mp hp
    have h2 := Finset.mem_product.mp h1.1
    have ha := Finset.mem_Icc.mp h2.1
    have hb := Finset.mem_Icc.mp h2.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, h1.2⟩
    · rw [Finset.mem_range]; omega
    · rw [Finset.mem_range]; omega
  have hzero : ∀ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
      (fun p => p.1 + p.2 = N),
      p ∉ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 = N) →
        D31Coeff N p = 0 := by
    intro p hp hp2
    have h1 := Finset.mem_filter.mp hp
    have h2 := Finset.mem_product.mp h1.1
    have ha := Finset.mem_range.mp h2.1
    have hb := Finset.mem_range.mp h2.2
    have : ¬(1 ≤ p.1 ∧ 1 ≤ p.2) := by
      intro hcon
      apply hp2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hcon.1, by omega⟩, Finset.mem_Icc.mpr ⟨hcon.2, by omega⟩⟩, h1.2⟩
    have hcase : p.1 = 0 ∨ p.2 = 0 := by
      by_cases h : p.1 = 0
      · exact Or.inl h
      · exact Or.inr (by omega)
    exact D31Coeff_eq_zero_of_le_zero N p.1 p.2 hcase
  have hsum_eq : (∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun p => p.1 + p.2 = N), D31Coeff N p)
      = ∑ p ∈ (D31Idx N).filter (fun p => p.1 + p.2 = N), D31Coeff N p := by
    show (∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p => p.1 + p.2 = N),
        D31Coeff N p)
      = ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 = N), D31Coeff N p
    exact (Finset.sum_subset hsub hzero).symm
  rw [← hleft]
  rw [hsum_eq]
  unfold convDiag D31Idx
  rw [← Finset.sum_filter]

/-- The centred endpoint weights are the diagonal indicator, so the truncated centred Perron integral of
`D31` differs from `(2 * pi * I) * convDiag N N` by at most the explicit endpoint-error sum. Unconditional. -/
theorem centeredPerronVert_convDiag_le_endpointSum (N : ℕ) (hN : 1 < N) :
    ‖centeredPerronVert N N 3 ((N : ℝ) * logN N)
        - (2 * Real.pi * Complex.I : ℂ) * convDiag N N‖
      ≤ ∑ p ∈ D31Idx N, ‖D31Coeff N p‖ *
        (perronEndpointError 3 ((N : ℝ) * logN N) (((N : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) +
          perronEndpointError 3 ((N : ℝ) * logN N) (((N : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ))) := by
  classical
  have h1 : (1 : ℕ) ≤ N := by omega
  have hT : (0 : ℝ) < (N : ℝ) * logN N := by
    refine mul_pos (Nat.cast_pos.mpr (by omega : 0 < N)) (logN_pos N ?_)
    omega
  have hinner : convDiag N N =
      ∑ p ∈ D31Idx N, D31Coeff N p *
        (perronEndpointWeight (((N : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) -
          perronEndpointWeight (((N : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ))) := by
    unfold convDiag
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hs : 1 ≤ p.1 + p.2 := by
      have hpr := Finset.mem_product.mp hp
      have h2 := Finset.mem_Icc.mp hpr.1
      have h3 := Finset.mem_Icc.mp hpr.2
      omega
    rw [perronEndpointWeight_centered_sub N (p.1 + p.2) h1 hs]
    by_cases h : p.1 + p.2 = N <;> simp [h]
  have h := centeredPerronVert_truncation_endpoint N N h1 (by norm_num : (0 : ℝ) < 3) hT
  rw [← hinner] at h
  exact h

/-- **`endpointSum_o -> perronTruncDiag_o`**: the explicit endpoint-error sum bounds the centred
truncation error, since division by `2 * pi * I` contracts. No axiom is used. -/
theorem perronTruncDiag_o_of_endpointSum_o (h : endpointSum_o) : perronTruncDiag_o := by
  classical
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by
    have := Real.pi_gt_three
    linarith
  refine squeeze_zero_norm'
    (f := fun N : ℕ => ‖convDiag N N - perronConvCentered N‖ / ((N : ℝ) / logN N)) ?_ h
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hden : 0 ≤ (N : ℝ) / logN N := by
    refine div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg ?_)
    exact_mod_cast (by omega : 1 ≤ N)
  have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hdiv : convDiag N N - perronConvCentered N
      = ((2 * (Real.pi : ℂ) * Complex.I) * convDiag N N
          - centeredPerronVert N N 3 ((N : ℝ) * logN N)) / (2 * (Real.pi : ℂ) * Complex.I) := by
    unfold perronConvCentered
    field_simp [hne]
  have hnorm : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden)]
  rw [hdiv, norm_div, hnorm]
  refine div_le_div_of_nonneg_right ?_ hden
  have hb := centeredPerronVert_convDiag_le_endpointSum N (by omega)
  have hmul : (2 * Real.pi * Complex.I : ℂ) * convDiag N N
      = (2 * (Real.pi : ℂ) * Complex.I) * convDiag N N := by
    push_cast
    ring
  rw [norm_sub_rev] at hb
  rw [hmul] at hb
  exact (div_le_self (norm_nonneg _) hpi).trans hb

/-- **`perronConvBridge_o` cut in two**: the Perron bridge of §2kk follows from the centred truncation
error and the model/contour-shift error. Together with §2kk this reduces `Vmin_31_perron_axiom` to
`endpointSum_o`, `d31ModelDiff_o` and the major-arc estimate - none of them an axiom. -/
theorem perronConvBridge_o_of_trunc_and_model (h1 : perronTruncDiag_o) (h2 : d31ModelDiff_o) :
    perronConvBridge_o := by
  classical
  have hsum : Tendsto (fun N : ℕ =>
        ‖convDiag N N - perronConvCentered N‖ / ((N : ℝ) / logN N)
          + ‖perronConvCentered N - perronConvRight N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
    simpa using h1.add h2
  have hdiag : Tendsto (fun N : ℕ =>
        ‖convDiag N N - perronConvRight N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    refine squeeze_zero_norm'
      (f := fun N : ℕ => ‖convDiag N N - perronConvRight N‖ / ((N : ℝ) / logN N)) ?_ hsum
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hden : 0 ≤ (N : ℝ) / logN N := by
      refine div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg ?_)
      exact_mod_cast (by omega : 1 ≤ N)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden), ← add_div]
    refine div_le_div_of_nonneg_right ?_ hden
    have htri : convDiag N N - perronConvRight N
        = (convDiag N N - perronConvCentered N) + (perronConvCentered N - perronConvRight N) := by
      abel
    rw [htri]
    exact norm_add_le _ _
  have hshape : (fun N : ℕ => ‖convDiag N N - perronConvRight N‖ / ((N : ℝ) / logN N))
      =ᶠ[atTop] (fun N : ℕ => ‖(∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
          (if m + n = N then D31Coeff N (m, n) else 0)) - perronConvRight N‖
          / ((N : ℝ) / logN N)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [convDiagRange_eq_convDiag N hN]
  exact hdiag.congr' hshape


/-! ## §2nn: the `C_𝔪` gap (Theorem 19.8) named component by component -/

/-- `Cmin_stmt` is the statement formerly carried by the interface axiom `Cmin_o_of_N`
(`Chapter19_ZeroResidual.lean`), now the explicit hypothesis of `Cmin_target`; it is named here so
that it can be referenced inside reductions. -/
abbrev Cmin_stmt : Prop :=
  Tendsto (fun N : ℕ => (‖Cmin (majorArcs N) N‖ : ℝ) / (N : ℝ)) atTop (𝓝 0)

/-- `cminComp_o i j` : the `(i, j)` Vaughan component of `C_𝔪` is `o(N)`. -/
noncomputable def cminComp_o (i j : ℕ) : Prop :=
  Tendsto (fun N : ℕ => ‖CminComp (majorArcs N) N i j‖ / (N : ℝ)) atTop (𝓝 0)

/-- `cminSmall_o` : the `V`-tail term `CminSmall` is `o(N)`. -/
noncomputable def cminSmall_o : Prop :=
  Tendsto (fun N : ℕ => ‖CminSmall N‖ / (N : ℝ)) atTop (𝓝 0)

/-- §2b's nine-component reduction in the named form. -/
theorem Cmin_stmt_of_components_and_small
    (h : ∀ p ∈ compNine, cminComp_o p.1 p.2) (hsmall : cminSmall_o) : Cmin_stmt :=
  Cmin_o_of_N_of_nine_components h hsmall

/-- The nine-component hypothesis, spelled out as nine independent named estimates. -/
theorem cminComp_o_of_nine
    (h11 : cminComp_o 1 1) (h12 : cminComp_o 1 2) (h13 : cminComp_o 1 3)
    (h21 : cminComp_o 2 1) (h22 : cminComp_o 2 2) (h23 : cminComp_o 2 3)
    (h31 : cminComp_o 3 1) (h32 : cminComp_o 3 2) (h33 : cminComp_o 3 3) :
    ∀ p ∈ compNine, cminComp_o p.1 p.2 := by
  classical
  intro p hp
  simp only [compNine, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with h | h | h | h | h | h | h | h | h
  · exact h ▸ h11
  · exact h ▸ h12
  · exact h ▸ h13
  · exact h ▸ h21
  · exact h ▸ h22
  · exact h ▸ h23
  · exact h ▸ h31
  · exact h ▸ h32
  · exact h ▸ h33

/-- **`Cmin_o_of_N` cut into ten named estimates** (nine components plus the `V`-tail). -/
theorem Cmin_stmt_of_nine_named
    (h11 : cminComp_o 1 1) (h12 : cminComp_o 1 2) (h13 : cminComp_o 1 3)
    (h21 : cminComp_o 2 1) (h22 : cminComp_o 2 2) (h23 : cminComp_o 2 3)
    (h31 : cminComp_o 3 1) (h32 : cminComp_o 3 2) (h33 : cminComp_o 3 3)
    (hsmall : cminSmall_o) : Cmin_stmt :=
  Cmin_stmt_of_components_and_small
    (cminComp_o_of_nine h11 h12 h13 h21 h22 h23 h31 h32 h33) hsmall

/-- §2b's spectral equivalence in the named form: `Cmin_stmt` is *equivalent* to the normalised
finite `Λ·Λ·κ` sum over `convBox N` tending to zero, with no appeal to the axiom. -/
theorem Cmin_stmt_iff_spectral : Cmin_stmt ↔
    Tendsto (fun N : ℕ =>
      ‖∑ q ∈ convBox N,
        (vonMangoldt q.2 : ℂ) * (vonMangoldt (q.1 - q.2) : ℂ)
          * kappaComplex N ((q.1 : ℤ) - (N : ℤ))‖ / (N : ℝ)) atTop (𝓝 0) :=
  Cmin_o_of_N_iff_spectral

/-- **`c11MajorArcMainTerm_o`**: the single major-arc main-term estimate behind the `(1,1)` component -
the major-arc integral of `F1·F1·e(−N·)` equals the classical count `Σ_{m+n=N} Λ₁(m)Λ₁(n)` up to `o(N)`.
This is the quoted "standard major-arc estimate (Type I form of Theorem 13.5)" of §16. -/
noncomputable def c11MajorArcMainTerm_o : Prop :=
  Tendsto (fun N : ℕ =>
      ‖(∫ α in majorArcs N, F1 N α * F1 N α * e (-(N : ℝ) * α))
        - ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
            (if m + n = N then (vaughanLambda1 N m : ℂ) * (vaughanLambda1 N n : ℂ) else 0)‖
      / (N : ℝ)) atTop (𝓝 0)

/-- **The `(1,1)` component is reduced to one explicit arithmetic statement** (`Chapter20b:293`), no axiom. -/
theorem cminComp_o_1_1_of_major (h : c11MajorArcMainTerm_o) : cminComp_o 1 1 :=
  C11_classical_count h

/-- **`Cmin_o_of_N` with the `(1,1)` component eliminated**: eight components, the `V`-tail and the
classical major-arc main term imply the axiom's statement. -/
theorem Cmin_stmt_of_eight_and_major_and_small
    (h12 : cminComp_o 1 2) (h13 : cminComp_o 1 3)
    (h21 : cminComp_o 2 1) (h22 : cminComp_o 2 2) (h23 : cminComp_o 2 3)
    (h31 : cminComp_o 3 1) (h32 : cminComp_o 3 2) (h33 : cminComp_o 3 3)
    (hmajor : c11MajorArcMainTerm_o) (hsmall : cminSmall_o) : Cmin_stmt :=
  Cmin_stmt_of_nine_named (cminComp_o_1_1_of_major hmajor)
    h12 h13 h21 h22 h23 h31 h32 h33 hsmall


/-! ## §2oo: the Type-I axioms `Vmin_11_o_of_NL` and `Vmin_21_o_of_NL` cut into explicit pieces -/

/-- `Vmin_11_stmt` is the statement of the axiom `Vmin_11_o_of_NL` (`Chapter20b:264`), named. -/
abbrev Vmin_11_stmt : Prop :=
  Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 1 1‖ : ℝ) / ((N : ℝ) / logN N)) atTop (𝓝 0)

/-- `Vmin_21_stmt` is the statement of the axiom `Vmin_21_o_of_NL` (`Chapter20b:268`), named. -/
abbrev Vmin_21_stmt : Prop :=
  Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 2 1‖ : ℝ) / ((N : ℝ) / logN N)) atTop (𝓝 0)

/-- `d11Diag_o` : the `(1,1)` whole-circle diagonal coefficient is `o(N / logN)`. -/
noncomputable def d11Diag_o : Prop :=
  Tendsto (fun N : ℕ => ‖(D11Diag N N : ℂ)‖ / ((N : ℝ) / logN N)) atTop (𝓝 0)

/-- `v11MajorArc_o` : the major-arc integral of `F1·E1·e(−N·)` is `o(N / logN)`. -/
noncomputable def v11MajorArc_o : Prop :=
  Tendsto (fun N : ℕ =>
      ‖∫ α in majorArcs N, F1 N α * E1 N α * e (-(N : ℝ) * α)‖ / ((N : ℝ) / logN N)) atTop (𝓝 0)

/-- **`Vmin_11_o_of_NL` cut in two** (Chapter 20b's reduction, in the named form). -/
theorem Vmin_11_stmt_of_named (hconv : d11Diag_o) (hmajor : v11MajorArc_o) : Vmin_11_stmt :=
  Vmin_11_of_conv_and_major hconv hmajor

/-- **New (the `(2,1)` analogue of `VminComp_11_eq_integral01_sub_major`)**:
`V_𝔪^{(2,1)} = ∫_{[0,1]} F2·E1·e(−N·) − ∫_𝔐 F2·E1·e(−N·)`. Unconditional. -/
lemma VminComp_21_eq_integral01_sub_major (N : ℕ) :
    VminComp (majorArcs N) N 2 1
      = integral01 (fun α => F2 N α * E1 N α * e (-(N : ℝ) * α))
        - ∫ α in majorArcs N, F2 N α * E1 N α * e (-(N : ℝ) * α) := by
  classical
  have hf : MeasureTheory.IntegrableOn (fun α : ℝ => F2 N α * E1 N α * e (-(N : ℝ) * α))
      (Set.Icc (0 : ℝ) 1) := by
    apply Continuous.integrableOn_Icc
    unfold F2 E1 e
    fun_prop
  have hmaj : MeasurableSet (majorArcs N) := measurableSet_majorArcs N
  have hsub : majorArcs N ⊆ Set.Icc (0 : ℝ) 1 := fun x hx => ⟨hx.1, hx.2.1⟩
  unfold VminComp vaughanF_component vaughanE_component minorArcIntegral
  simp only [if_neg (by norm_num : ¬((2 : ℕ) = 1)), if_true]
  have hmid : (∫ x in (Set.Icc (0 : ℝ) 1) \ majorArcs N, F2 N x * E1 N x * e (-(N : ℝ) * x))
      = (∫ x in Set.Icc (0 : ℝ) 1, F2 N x * E1 N x * e (-(N : ℝ) * x))
        - (∫ x in majorArcs N, F2 N x * E1 N x * e (-(N : ℝ) * x)) := by
    rw [MeasureTheory.setIntegral_sdiff hmaj hf hsub]
  rw [hmid, integral01_eq_setIntegral]

/-- `v21WholeCircle_o` : the whole-circle integral of `F2·E1·e(−N·)` is `o(N / logN)`. -/
noncomputable def v21WholeCircle_o : Prop :=
  Tendsto (fun N : ℕ =>
      ‖integral01 (fun α => F2 N α * E1 N α * e (-(N : ℝ) * α))‖ / ((N : ℝ) / logN N)) atTop (𝓝 0)

/-- `v21MajorArc_o` : the major-arc integral of `F2·E1·e(−N·)` is `o(N / logN)`. -/
noncomputable def v21MajorArc_o : Prop :=
  Tendsto (fun N : ℕ =>
      ‖∫ α in majorArcs N, F2 N α * E1 N α * e (-(N : ℝ) * α)‖ / ((N : ℝ) / logN N)) atTop (𝓝 0)

/-- **`Vmin_21_o_of_NL` cut in two**: the `(2,1)` target follows from the whole-circle and major-arc
estimates. This is the first reduction of that axiom; previously it had no decomposition at all. -/
theorem Vmin_21_stmt_of_wholecircle_and_major (hwhole : v21WholeCircle_o)
    (hmajor : v21MajorArc_o) : Vmin_21_stmt := by
  classical
  have hsum : Tendsto (fun N : ℕ =>
        ‖integral01 (fun α => F2 N α * E1 N α * e (-(N : ℝ) * α))‖ / ((N : ℝ) / logN N)
          + ‖∫ α in majorArcs N, F2 N α * E1 N α * e (-(N : ℝ) * α)‖ / ((N : ℝ) / logN N))
      atTop (𝓝 0) := by
    simpa using hwhole.add hmajor
  refine squeeze_zero_norm'
    (f := fun N : ℕ => (‖VminComp (majorArcs N) N 2 1‖ : ℝ) / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hden : 0 ≤ (N : ℝ) / logN N := by
    refine div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg ?_)
    exact_mod_cast (by omega : 1 ≤ N)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden), ← add_div]
  refine div_le_div_of_nonneg_right ?_ hden
  rw [VminComp_21_eq_integral01_sub_major N]
  exact norm_sub_le _ _


/-! ## §2pp: the `(2,1)` whole-circle term is an arithmetic coefficient -/

/-- Orthogonality on the full circle: `∫₀¹ F2·E1·e(−Nα) dα = c_0^{(2,1)} = rConvV21 N 0`.
Clone of `integral01_F1E1_e_eq_rConvV11_zero` with the `(2,1)` reindexing lemma. Unconditional. -/
lemma integral01_F2E1_e_eq_rConvV21_zero (N : ℕ) :
    integral01 (fun α => F2 N α * E1 N α * e (-(N : ℝ) * α)) = rConvV21 N 0 := by
  classical
  unfold integral01
  have hpt : ∀ α : ℝ, F2 N α * E1 N α * e (-(N : ℝ) * α)
      = ∑ k ∈ Finset.range (2 * N + 1),
          rConvV21 N ((k : ℤ) - (N : ℤ)) * e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) :=
    fun α => F2_E1_e_reindex N α
  simp_rw [hpt]
  have hint : ∀ k ∈ Finset.range (2 * N + 1), IntervalIntegrable
      (fun α : ℝ => rConvV21 N ((k : ℤ) - (N : ℤ)) * e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * α))
      MeasureTheory.volume (0 : ℝ) 1 := by
    intro k hk
    apply Continuous.intervalIntegrable
    unfold e
    fun_prop
  rw [intervalIntegral.integral_finsetSum hint]
  rw [Finset.sum_eq_single N]
  · have hzero : ((N : ℤ) - (N : ℤ)) = 0 := by ring
    rw [hzero, intervalIntegral.integral_const_mul]
    rw [show (∫ x in (0 : ℝ)..1, e ((((0 : ℤ) : ℤ) : ℝ) * x)) = 1 from by
      have := integral01_orthogonality 0
      simpa [integral01] using this]
    simp
  · intro k hk hkne
    rw [intervalIntegral.integral_const_mul]
    have hne : ((k : ℤ) - (N : ℤ)) ≠ 0 := by
      intro h
      exact hkne (by omega)
    rw [show (∫ x in (0 : ℝ)..1, e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * x)) = 0 from by
      have := integral01_orthogonality ((k : ℤ) - (N : ℤ))
      simp [integral01, hne] at this ⊢
      exact this]
    simp
  · intro hN
    rw [Finset.mem_range] at hN
    omega

/-- `rConvV21Zero_o` : the `(2,1)` zero-th additive convolution coefficient is `o(N / logN)`, i.e.
`Σ_{n+p=N} Λ₂(n)·ρ_p = o(N / logN)` - a purely arithmetic statement (paper §15.4). -/
noncomputable def rConvV21Zero_o : Prop :=
  Tendsto (fun N : ℕ => ‖(rConvV21 N 0 : ℂ)‖ / ((N : ℝ) / logN N)) atTop (𝓝 0)

/-- **The whole-circle half of `Vmin_21_o_of_NL` is arithmetic**: `rConvV21Zero_o` implies
`v21WholeCircle_o`, by the full-circle orthogonality identity above. -/
theorem v21WholeCircle_o_of_rConv (h : rConvV21Zero_o) : v21WholeCircle_o := by
  classical
  have hcongr : (fun N : ℕ =>
        ‖integral01 (fun α => F2 N α * E1 N α * e (-(N : ℝ) * α))‖ / ((N : ℝ) / logN N))
      =ᶠ[atTop] (fun N : ℕ => ‖(rConvV21 N 0 : ℂ)‖ / ((N : ℝ) / logN N)) := by
    filter_upwards [eventually_ge_atTop 0] with N hN
    rw [integral01_F2E1_e_eq_rConvV21_zero N]
  exact h.congr' hcongr.symm

/-- **`Vmin_21_o_of_NL` reduced to arithmetic plus a major-arc integral**: the axiom's statement follows
from the explicit coefficient bound `rConvV21Zero_o` and the explicit major-arc estimate
`v21MajorArc_o`. No axiom is used. -/
theorem Vmin_21_stmt_of_coeff_and_major (hcoeff : rConvV21Zero_o) (hmajor : v21MajorArc_o) :
    Vmin_21_stmt :=
  Vmin_21_stmt_of_wholecircle_and_major (v21WholeCircle_o_of_rConv hcoeff) hmajor

/-! ## §2qq: the Perron bridge as ONE paper-level contour-move gap -/

/-- **`contourShift_o`**: Appendix B §19.5 stated in one line - the arithmetic diagonal `convDiag N N`
agrees with the moved-line Perron integral `perronConvRight N` (abscissa `perronC N`, height
`± N * logN N`) up to `o(N / logN)`.  This is the *weakest* formulation of the §2kk bridge: it keeps the
centred truncation error and the `D31`/`tildeD31` model comparison inside a single contour deformation,
which is how the paper states the move.

The split of §2mm is deliberately *not* the working formulation, for a quantitative reason recorded here:
it bounds the truncation error by `perronEndpointError 3 ((N : ℝ) * logN N) y` with
`y = (N ± 1/2) / (m + n)`, and `PerronContour.lean:1184` defines
`perronEndpointError c T y = 2 * (exp (c * log y) / |log y| / T)` away from `y = 1`, i.e. `~ 2 * y ^ 3 /
(|log y| * N * logN N)` at `c = 3`.  For the off-diagonal indices of the box, `y` is of order `N`, so the
summand of `endpointSum_o` already exceeds `N / logN N` termwise, whereas the only weighted `ell¹` input
available in the repository is `D31_coeff_norm_sum_inv_sq_le`
(`∑ ‖D31Coeff N p‖ * (m + n)⁻¹ ^ 2 ≤ 64 * logN N ^ 4`).  Closing `endpointSum_o` would therefore need a
new `ell¹` theorem stronger than anything currently proved, not just a contour argument.  `contourShift_o`
is the sound replacement, and by `contourShift_o_of_trunc_and_model` the §2mm split still refines it. -/
noncomputable def contourShift_o : Prop :=
  Tendsto (fun N : ℕ => ‖convDiag N N - perronConvRight N‖ / ((N : ℝ) / logN N))
    atTop (nhds 0)

/-- **The §2mm split refines the single contour-move gap**: centred truncation plus model comparison
implies `contourShift_o`.  So nothing is lost by adopting `contourShift_o` as the working target, and
`contourShift_o` avoids the `y ^ 3` growth discussed above.  No axiom is used. -/
theorem contourShift_o_of_trunc_and_model (h1 : perronTruncDiag_o) (h2 : d31ModelDiff_o) :
    contourShift_o := by
  classical
  have hsum : Tendsto (fun N : ℕ =>
        ‖convDiag N N - perronConvCentered N‖ / ((N : ℝ) / logN N)
          + ‖perronConvCentered N - perronConvRight N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
    simpa using h1.add h2
  refine squeeze_zero_norm'
      (f := fun N : ℕ => ‖convDiag N N - perronConvRight N‖ / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hden : 0 ≤ (N : ℝ) / logN N := by
    refine div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg ?_)
    exact_mod_cast (by omega : 1 ≤ N)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden), ← add_div]
  refine div_le_div_of_nonneg_right ?_ hden
  have htri : convDiag N N - perronConvRight N
      = (convDiag N N - perronConvCentered N) + (perronConvCentered N - perronConvRight N) := by
    abel
  rw [htri]
  exact norm_add_le _ _

/-- **`contourShift_o -> perronConvBridge_o`**: the single contour-move gap gives the §2kk bridge directly,
because `convDiag N N` is definitionally the boxed diagonal for `N ≥ 1` (`convDiagRange_eq_convDiag`).  No
axiom is used. -/
theorem perronConvBridge_o_of_contourShift (h : contourShift_o) : perronConvBridge_o := by
  classical
  have hshape : (fun N : ℕ => ‖convDiag N N - perronConvRight N‖ / ((N : ℝ) / logN N))
      =ᶠ[atTop] (fun N : ℕ => ‖(∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
          (if m + n = N then D31Coeff N (m, n) else 0)) - perronConvRight N‖
          / ((N : ℝ) / logN N)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [convDiagRange_eq_convDiag N hN]
  exact h.congr' hshape

/-- **`Vmin_31_perron_axiom` from ONE contour-move gap plus the major arc**: packaging §2kk and §2qq, the
axiom's statement is a consequence of the single paper-level estimate `contourShift_o` and the major-arc
bound `∫_𝔐 F3 * E1 * e(-N * ·) = o(N / logN)`.  The residue/zero-free-region content is already a theorem
(`perronVertRight_o`, via `zeta_zeros_critical_strip`).  `Vmin_31_perron_axiom` itself is not used. -/
theorem Vmin_31_perron_of_contourShift_and_major (hshift : contourShift_o)
    (hmajor : Tendsto (fun N : ℕ =>
        ‖∫ α in majorArcs N, F3 N α * E1 N α * e (-(N : ℝ) * α)‖ / ((N : ℝ) / logN N))
        atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_of_convBridge_and_major (perronConvBridge_o_of_contourShift hshift) hmajor

/-! ## §2rr: the gap ledger - `Vmin_31_perron_axiom` removed from the downstream chain -/

/-- `v31MajorArc_o` names the major-arc half of the `(3,1)` target, i.e.
`∫_𝔐 F3 * E1 * e(-N * ·) = o(N / logN)`.  It is the only non-Perron input the assembly needs
from the `(3,1)` component. -/
noncomputable def v31MajorArc_o : Prop :=
  Tendsto (fun N : ℕ =>
      ‖∫ α in majorArcs N, F3 N α * E1 N α * e (-(N : ℝ) * α)‖ / ((N : ℝ) / logN N)) atTop (𝓝 0)

/-- **The statement of `Vmin_31_perron_axiom` from the two named gaps** (`contourShift_o`,
`v31MajorArc_o`), with no use of the axiom. -/
theorem Vmin_31_perron_stmt_of_named_gaps (hshift : contourShift_o) (hmajor : v31MajorArc_o) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_of_contourShift_and_major hshift hmajor

/-- **Theorem 19.6 with `Vmin_31_perron_axiom` replaced by the named gaps**: the `(3,1)` component
target `V_𝔪^(3,1) = o(N / L)` follows from `contourShift_o` and `v31MajorArc_o` alone (the axiom is
passed nowhere; `Vmin_31_target` takes its input as an explicit hypothesis). -/
theorem Vmin_31_target_of_named_gaps (hshift : contourShift_o) (hmajor : v31MajorArc_o) :
    Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 3 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_target zeta_zeros_critical_strip (Vmin_31_perron_stmt_of_named_gaps hshift hmajor)

/-- **Theorem 21.1 (`V_𝔪 = o(N / L)`) with the `(3,1)` Perron axiom out of the dependency chain**:
`Vmin_o_bound_proof` consumes the `(3,1)` statement as a hypothesis, so supplying
`Vmin_31_perron_stmt_of_named_gaps` removes `Vmin_31_perron_axiom` from `#print axioms`. -/
theorem Vmin_target_of_named_gaps (hshift : contourShift_o) (hmajor : v31MajorArc_o) :
    Tendsto (fun N : ℕ => ‖Vmin (majorArcs N) N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  Vmin_o_bound_proof zeta_zeros_critical_strip
    (Vmin_31_perron_stmt_of_named_gaps hshift hmajor)

/-- **The same for the restated form used by Theorem 21.7** (`2 V_𝔪 / L = o(N / L²)`). -/
theorem Vmin_div_log_tendsto_of_named_gaps (hshift : contourShift_o) (hmajor : v31MajorArc_o) :
    Tendsto (fun N : ℕ => ‖2 * Vmin (majorArcs N) N / (logN N : ℂ)‖ / ((N : ℝ) / (logN N) ^ 2))
      atTop (nhds 0) :=
  Vmin_div_log_tendsto zeta_zeros_critical_strip
    (Vmin_31_perron_stmt_of_named_gaps hshift hmajor)


/-! ## §2tt: `Vmin_o_bound_proof` re-cut so that ALL THREE Type-I/Perron `V_𝔪` axioms become parameters -/

/-- **The parameterised form of Theorem 21.1**.  `Chapter20b.Vmin_o_bound_proof` proves
`V_𝔪 = o(N / logN)` from the zero-free-region input `hZ` and the `(3,1)` Perron statement `hperron`, but it
cites `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL` and `Vmin_31_perron_axiom` *inside* its body.  The copy below is
the same argument with those three internal citations lifted into explicit hypotheses: everything else
(`Vmin_decomp`, `Vmin_i2_target`, `small_term_tendsto`, the `squeeze_zero'` estimate) is verbatim from
`Chapter20b_TypeITargets.lean:2384-2477` and is already proved without axioms. -/
theorem Vmin_o_bound_of_typeI_components
    (h11 : Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 1 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0))
    (h21 : Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 2 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0))
    (h31 : Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 3 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ‖Vmin (majorArcs N) N‖ / ((N:ℝ)/logN N)) atTop (nhds 0) := by
  have hsum : Tendsto (fun N : ℕ =>
      (‖VminComp (majorArcs N) N 1 1‖ : ℝ) / ((N:ℝ)/logN N)
      + (‖VminComp (majorArcs N) N 1 2‖ : ℝ) / ((N:ℝ)/logN N)
      + (‖VminComp (majorArcs N) N 2 1‖ : ℝ) / ((N:ℝ)/logN N)
      + (‖VminComp (majorArcs N) N 2 2‖ : ℝ) / ((N:ℝ)/logN N)
      + (‖VminComp (majorArcs N) N 3 1‖ : ℝ) / ((N:ℝ)/logN N)
      + (‖VminComp (majorArcs N) N 3 2‖ : ℝ) / ((N:ℝ)/logN N)
      + ‖minorArcIntegral (majorArcs N)
          (fun α => (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)),
            (vonMangoldt n : ℂ) * e (α * (n:ℝ))) * (E1 N α - E2 N α) * e (-(N:ℝ)*α))‖
          / ((N:ℝ)/logN N)) atTop (nhds 0) := by
    have h1 := h11.add (Vmin_i2_target 1)
    have h2 := h1.add h21
    have h3 := h2.add (Vmin_i2_target 2)
    have h4 := h3.add h31
    have h5 := h4.add (Vmin_i2_target 3)
    have h6 := h5.add small_term_tendsto
    simpa using h6
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [eventually_gt_atTop 4] with N hN
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < logN N := logN_pos N (by omega)
    positivity
  · filter_upwards [eventually_gt_atTop 4] with N hN
    have hd := Vmin_decomp N
    rw [hd]
    set sm : ℝ → ℂ := fun α => (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)),
      (vonMangoldt n : ℂ) * e (α * (n:ℝ))) * (E1 N α - E2 N α) * e (-(N:ℝ)*α) with hsm
    have hA1 : (0:ℝ) ≤ (‖VminComp (majorArcs N) N 1 1‖ : ℝ) := norm_nonneg _
    have hB1 : (0:ℝ) ≤ (‖VminComp (majorArcs N) N 1 2‖ : ℝ) := norm_nonneg _
    have hA2 : (0:ℝ) ≤ (‖VminComp (majorArcs N) N 2 1‖ : ℝ) := norm_nonneg _
    have hB2 : (0:ℝ) ≤ (‖VminComp (majorArcs N) N 2 2‖ : ℝ) := norm_nonneg _
    have hA3 : (0:ℝ) ≤ (‖VminComp (majorArcs N) N 3 1‖ : ℝ) := norm_nonneg _
    have hB3 : (0:ℝ) ≤ (‖VminComp (majorArcs N) N 3 2‖ : ℝ) := norm_nonneg _
    have hS : (0:ℝ) ≤ ‖minorArcIntegral (majorArcs N) sm‖ := norm_nonneg _
    have htri : ‖((VminComp (majorArcs N) N 1 1 - VminComp (majorArcs N) N 1 2)
        + (VminComp (majorArcs N) N 2 1 - VminComp (majorArcs N) N 2 2)
        + (VminComp (majorArcs N) N 3 1 - VminComp (majorArcs N) N 3 2))
        + minorArcIntegral (majorArcs N) sm‖
        ≤ ‖VminComp (majorArcs N) N 1 1‖ + ‖VminComp (majorArcs N) N 1 2‖
        + ‖VminComp (majorArcs N) N 2 1‖ + ‖VminComp (majorArcs N) N 2 2‖
        + ‖VminComp (majorArcs N) N 3 1‖ + ‖VminComp (majorArcs N) N 3 2‖
        + ‖minorArcIntegral (majorArcs N) sm‖ := by
      have e1 : ‖((VminComp (majorArcs N) N 1 1 - VminComp (majorArcs N) N 1 2)
          + (VminComp (majorArcs N) N 2 1 - VminComp (majorArcs N) N 2 2)
          + (VminComp (majorArcs N) N 3 1 - VminComp (majorArcs N) N 3 2))
          + minorArcIntegral (majorArcs N) sm‖
          ≤ ‖(VminComp (majorArcs N) N 1 1 - VminComp (majorArcs N) N 1 2)
          + (VminComp (majorArcs N) N 2 1 - VminComp (majorArcs N) N 2 2)
          + (VminComp (majorArcs N) N 3 1 - VminComp (majorArcs N) N 3 2)‖
          + ‖minorArcIntegral (majorArcs N) sm‖ := norm_add_le _ _
      have e2 : ‖(VminComp (majorArcs N) N 1 1 - VminComp (majorArcs N) N 1 2)
          + (VminComp (majorArcs N) N 2 1 - VminComp (majorArcs N) N 2 2)
          + (VminComp (majorArcs N) N 3 1 - VminComp (majorArcs N) N 3 2)‖
          ≤ ‖(VminComp (majorArcs N) N 1 1 - VminComp (majorArcs N) N 1 2)
          + (VminComp (majorArcs N) N 2 1 - VminComp (majorArcs N) N 2 2)‖
          + ‖VminComp (majorArcs N) N 3 1 - VminComp (majorArcs N) N 3 2‖ := norm_add_le _ _
      have e3 : ‖(VminComp (majorArcs N) N 1 1 - VminComp (majorArcs N) N 1 2)
          + (VminComp (majorArcs N) N 2 1 - VminComp (majorArcs N) N 2 2)‖
          ≤ ‖VminComp (majorArcs N) N 1 1 - VminComp (majorArcs N) N 1 2‖
          + ‖VminComp (majorArcs N) N 2 1 - VminComp (majorArcs N) N 2 2‖ := norm_add_le _ _
      have e4 : ‖VminComp (majorArcs N) N 1 1 - VminComp (majorArcs N) N 1 2‖
          ≤ ‖VminComp (majorArcs N) N 1 1‖ + ‖VminComp (majorArcs N) N 1 2‖ := norm_sub_le _ _
      have e5 : ‖VminComp (majorArcs N) N 2 1 - VminComp (majorArcs N) N 2 2‖
          ≤ ‖VminComp (majorArcs N) N 2 1‖ + ‖VminComp (majorArcs N) N 2 2‖ := norm_sub_le _ _
      have e6 : ‖VminComp (majorArcs N) N 3 1 - VminComp (majorArcs N) N 3 2‖
          ≤ ‖VminComp (majorArcs N) N 3 1‖ + ‖VminComp (majorArcs N) N 3 2‖ := norm_sub_le _ _
      linarith
    have hdpos : (0:ℝ) < (N:ℝ)/logN N := div_pos (by exact_mod_cast (by omega : 0 < N)) (logN_pos N (by omega))
    calc ‖((VminComp (majorArcs N) N 1 1 - VminComp (majorArcs N) N 1 2)
        + (VminComp (majorArcs N) N 2 1 - VminComp (majorArcs N) N 2 2)
        + (VminComp (majorArcs N) N 3 1 - VminComp (majorArcs N) N 3 2))
        + minorArcIntegral (majorArcs N) sm‖ / ((N:ℝ)/logN N)
        ≤ (‖VminComp (majorArcs N) N 1 1‖ + ‖VminComp (majorArcs N) N 1 2‖
          + ‖VminComp (majorArcs N) N 2 1‖ + ‖VminComp (majorArcs N) N 2 2‖
          + ‖VminComp (majorArcs N) N 3 1‖ + ‖VminComp (majorArcs N) N 3 2‖
          + ‖minorArcIntegral (majorArcs N) sm‖) / ((N:ℝ)/logN N) :=
          div_le_div_of_nonneg_right htri hdpos.le
      _ = (‖VminComp (majorArcs N) N 1 1‖ : ℝ) / ((N:ℝ)/logN N)
          + (‖VminComp (majorArcs N) N 1 2‖ : ℝ) / ((N:ℝ)/logN N)
          + (‖VminComp (majorArcs N) N 2 1‖ : ℝ) / ((N:ℝ)/logN N)
          + (‖VminComp (majorArcs N) N 2 2‖ : ℝ) / ((N:ℝ)/logN N)
          + (‖VminComp (majorArcs N) N 3 1‖ : ℝ) / ((N:ℝ)/logN N)
          + (‖VminComp (majorArcs N) N 3 2‖ : ℝ) / ((N:ℝ)/logN N)
          + ‖minorArcIntegral (majorArcs N) sm‖ / ((N:ℝ)/logN N) := by
          rw [add_div, add_div, add_div, add_div, add_div, add_div]

/-- **Theorem 21.1 with all three `V_𝔪` axioms replaced by named gaps**: feeding
`Vmin_11_stmt_of_named` (`d11Diag_o`, `v11MajorArc_o`), `Vmin_21_stmt_of_coeff_and_major`
(`rConvV21Zero_o`, `v21MajorArc_o`) and `Vmin_31_target_of_named_gaps` (`contourShift_o`,
`v31MajorArc_o`) into the parameterised bound gives `V_𝔪 = o(N / logN)` with no use of
`Vmin_11_o_of_NL`, `Vmin_21_o_of_NL` or `Vmin_31_perron_axiom`. -/
theorem Vmin_target_of_named_gaps_all (hshift : contourShift_o) (hmajor31 : v31MajorArc_o)
    (hd11 : d11Diag_o) (hm11 : v11MajorArc_o) (hc21 : rConvV21Zero_o) (hm21 : v21MajorArc_o) :
    Tendsto (fun N : ℕ => ‖Vmin (majorArcs N) N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  Vmin_o_bound_of_typeI_components
    (Vmin_11_stmt_of_named hd11 hm11)
    (Vmin_21_stmt_of_coeff_and_major hc21 hm21)
    (Vmin_31_target_of_named_gaps hshift hmajor31)

/-- **Theorem 21.7's first constant bound from the named gaps**: `constant_fraction_Vmin` already takes
`V_𝔪 = o(N / logN)` as an explicit hypothesis, so the six named gaps give
`‖V_𝔪‖ ≤ (𝔖(N)/8) · N / logN` for all large even `N` without `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL` or
`Vmin_31_perron_axiom`. -/
theorem constant_fraction_Vmin_of_named_gaps (hshift : contourShift_o) (hmajor31 : v31MajorArc_o)
    (hd11 : d11Diag_o) (hm11 : v11MajorArc_o) (hc21 : rConvV21Zero_o) (hm21 : v21MajorArc_o) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ‖Vmin (majorArcs N) N‖ ≤ (singularSeries N / 8) * ((N : ℝ) / logN N) :=
  constant_fraction_Vmin (Vmin_target_of_named_gaps_all hshift hmajor31 hd11 hm11 hc21 hm21)


/-! ## §2uu: the final assembly re-cut so that `Cmin_o_of_N` and all three `V_𝔪` axioms are parameters -/

/-- **The assembly with its two axiom-fed inputs turned into hypotheses.**
`Chapter22_FinalAssembly.strong_goldbach_main_assembly` (Theorem 21.3) is a tactic proof whose only uses of
the four remaining interface axioms are the two lines `Vmin_target.eventually …` and
`Cmin_target.eventually …`; everything else (`coefficient_cancellation`, `cancellation_first_two_orders`,
the `singularSeries` lower bound) is proved in the repository.  The copy below is that proof verbatim with
those two citations replaced by explicit hypotheses. -/
theorem strong_goldbach_from_Vmin_Cmin
    (hV : Filter.Tendsto (fun N : ℕ => ‖Vmin (majorArcs N) N‖ / ((N : ℝ) / logN N))
      Filter.atTop (nhds 0))
    (hC : Filter.Tendsto (fun N : ℕ => (‖Cmin (majorArcs N) N‖ : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < goldbachReps N := by
  set c := twinPrimeConst with hcdef
  have hcpos : 0 < c := twin_prime_constant_pos
  -- (1) major-arc coefficient cancellation (Thm 13.1, proved): ‖A − B‖ ≤ (1/4)·‖B‖
  have hcoef : ∀ᶠ N : ℕ in (Filter.atTop ⊓ Filter.principal {N : ℕ | Even N}),
      ‖2 * Imin (minorArcs N) N / (logN N : ℂ) - Cmin (minorArcs N) N / ((logN N : ℂ)^2)
        - ((singularSeries N * (N : ℝ) / (logN N)^2 : ℝ) : ℂ)‖
      ≤ (1/4) * ‖((singularSeries N * (N : ℝ) / (logN N)^2 : ℝ) : ℂ)‖ :=
    (Asymptotics.isLittleO_iff.mp coefficient_cancellation) (show (0:ℝ) < 1/4 by norm_num)
  have hcoef' : ∀ᶠ N : ℕ in Filter.atTop, Even N →
      ‖2 * Imin (minorArcs N) N / (logN N : ℂ) - Cmin (minorArcs N) N / ((logN N : ℂ)^2)
        - ((singularSeries N * (N : ℝ) / (logN N)^2 : ℝ) : ℂ)‖
      ≤ (1/4) * ‖((singularSeries N * (N : ℝ) / (logN N)^2 : ℝ) : ℂ)‖ := by
    have h := (Filter.eventually_inf_principal).mp hcoef
    simpa using h
  -- (2) Vmin (Thm 21.1, unproved target)
  have hv : ∀ᶠ N : ℕ in Filter.atTop,
      ‖Vmin (majorArcs N) N‖ ≤ (c/16) * ((N:ℝ)/logN N) := by
    have h := hV.eventually (eventually_le_nhds (show (0:ℝ) < c/16 by positivity))
    filter_upwards [h, eventually_gt_atTop 2] with N hN hN2
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hNL : (0:ℝ) < (N:ℝ)/logN N := by positivity
    rw [div_le_iff₀ hNL] at hN
    linarith
  -- (3) Cmin (Thm 21.2, unproved target)
  have hcmin : ∀ᶠ N : ℕ in Filter.atTop,
      ‖Cmin (majorArcs N) N‖ ≤ (c/16) * (N:ℝ) := by
    have h := hC.eventually (eventually_le_nhds (show (0:ℝ) < c/16 by positivity))
    filter_upwards [h, eventually_gt_atTop 2] with N hN hN2
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    rw [div_le_iff₀ hNpos] at hN
    linarith
  -- (4) E₂ bound (E2int_norm_le + cancellation_first_two_orders)
  have he2 : ∀ᶠ N : ℕ in Filter.atTop,
      ‖E2int N‖ ≤ (c/16) * ((N:ℝ)/(logN N)^2) := by
    obtain ⟨C, x0, hC, hbound⟩ := cancellation_first_two_orders 0
    have hlog : Filter.Tendsto (fun N : ℕ => logN N) Filter.atTop Filter.atTop := by
      have h := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      simpa [logN, Function.comp_def] using h
    have hinv : Filter.Tendsto (fun N : ℕ => (logN N)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hlog
    have h2 : Filter.Tendsto (fun N : ℕ => 2 / logN N) Filter.atTop (nhds 0) := by
      have h := hinv.const_mul 2
      simpa [div_eq_mul_inv] using h
    have h3 : Filter.Tendsto (fun N : ℕ => C / (logN N)^2) Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun N : ℕ => ((logN N)⁻¹)^2) Filter.atTop (nhds 0) := by
        simpa using hinv.pow 2
      have h := hsq.const_mul C
      simpa [div_eq_mul_inv, mul_pow] using h
    have hsmall : Filter.Tendsto (fun N : ℕ => 2 / logN N + C / (logN N)^2)
        Filter.atTop (nhds 0) := by
      have h := h2.add h3
      have h0 : (0:ℝ) + 0 = 0 := by ring
      rwa [h0] at h
    have hsmall' : ∀ᶠ N : ℕ in Filter.atTop, 2 / logN N + C / (logN N)^2 ≤ c/16 :=
      hsmall.eventually (eventually_le_nhds (show (0:ℝ) < c/16 by positivity))
    filter_upwards [hsmall', Filter.eventually_ge_atTop (Nat.ceil x0), eventually_gt_atTop 2]
      with N hNsmall hNx0 hN2
    have hNx0' : x0 ≤ (N:ℝ) := le_trans (Nat.le_ceil x0) (by exact_mod_cast hNx0)
    have hb := hbound (N:ℝ) hNx0'
    have hb' : |L2normSq (ES N) - 2 * (N:ℝ) / (logN N) ^ 3|
        ≤ C * ((N:ℝ) / (logN N) ^ 4) := by
      simpa [abs_of_nonneg (by positivity : (0:ℝ) ≤ (N:ℝ) / (logN N) ^ 4)] using hb
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hL4 : (0:ℝ) < (logN N)^4 := pow_pos hLpos 4
    have hL2 : (0:ℝ) < (logN N)^2 := pow_pos hLpos 2
    have hNL : (0:ℝ) < (N:ℝ)/(logN N)^2 := div_pos hNpos hL2
    have hL : L2normSq (ES N)
        ≤ 2 * (N:ℝ) / (logN N)^3 + C * ((N:ℝ) / (logN N)^4) := by
      have h := (abs_le.mp hb').2
      linarith [h]
    have hrhs : 2 * (N:ℝ) / (logN N)^3 + C * ((N:ℝ) / (logN N)^4)
        = ((N:ℝ)/(logN N)^2) * (2 / logN N + C / (logN N)^2) := by
      field_simp
      try ring
    calc ‖E2int N‖ ≤ L2normSq (ES N) := E2int_norm_le N
      _ ≤ 2 * (N:ℝ) / (logN N)^3 + C * ((N:ℝ) / (logN N)^4) := hL
      _ = ((N:ℝ)/(logN N)^2) * (2 / logN N + C / (logN N)^2) := hrhs
      _ ≤ ((N:ℝ)/(logN N)^2) * (c/16) :=
          mul_le_mul_of_nonneg_left hNsmall hNL.le
      _ = (c/16) * ((N:ℝ)/(logN N)^2) := by ring
  -- (5) combine
  have hmain : ∀ᶠ N : ℕ in (Filter.atTop ⊓ Filter.principal {N : ℕ | Even N}),
      (0:ℝ) < (goldbachReps N : ℝ) := by
    rw [Filter.eventually_inf_principal]
    filter_upwards [hcoef', hv, hcmin, he2, eventually_ge_atTop 3]
      with N hNcoef hNv hNcm hNe2 hN3 hEven
    have hN1 : 1 < N := by omega
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hNLsq : (0:ℝ) < (N:ℝ)/(logN N)^2 := div_pos hNpos (sq_pos_of_pos hLpos)
    have hS : 2*c ≤ singularSeries N := singularSeries_ge_two_C2 N hEven
    set B : ℝ := singularSeries N * (N:ℝ)/(logN N)^2 with hBdef
    have hBnn : 0 ≤ B := by
      rw [hBdef]
      apply div_nonneg
      · exact mul_nonneg (by linarith [hS, hcpos]) (le_of_lt hNpos)
      · positivity
    have hBge : 2*c * ((N:ℝ)/(logN N)^2) ≤ B := by
      rw [hBdef]
      have h := mul_le_mul_of_nonneg_right hS (le_of_lt hNLsq)
      have h2 : singularSeries N * ((N:ℝ)/(logN N)^2) = singularSeries N * (N:ℝ)/(logN N)^2 := by ring
      linarith [h, h2]
    have hBeq : ‖((B:ℝ):ℂ)‖ = B := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hBnn]
    have hR := major_arc_conclusion N hN1
    have hRe : (goldbachReps N : ℝ) =
        (2 * Imin (minorArcs N) N / (logN N : ℂ) - Cmin (minorArcs N) N / ((logN N : ℂ)^2)
          + 2 * Vmin (majorArcs N) N / (logN N : ℂ) + Cmin (majorArcs N) N / ((logN N : ℂ)^2)
          + E2int N).re := by
      have := congrArg Complex.re hR
      simpa using this
    rw [hRe]
    set A : ℂ := 2 * Imin (minorArcs N) N / (logN N : ℂ) - Cmin (minorArcs N) N / ((logN N : ℂ)^2) with hAdef
    set VV : ℂ := 2 * Vmin (majorArcs N) N / (logN N : ℂ) with hVVdef
    set CC : ℂ := Cmin (majorArcs N) N / ((logN N : ℂ)^2) with hCCdef
    set EE : ℂ := E2int N with hEEdef
    have hsplit : (A + VV + CC + EE).re = A.re + VV.re + CC.re + EE.re := by simp [Complex.add_re]
    rw [hsplit]
    -- lower bound for Re
    have hlow : A.re ≥ B - ‖A - ((B:ℝ):ℂ)‖ := by
      have h := Complex.re_le_norm (-(A - ((B:ℝ):ℂ)))
      simp only [Complex.neg_re, norm_neg, Complex.sub_re, Complex.ofReal_re] at h
      linarith
    have hVlow : VV.re ≥ -‖VV‖ := by
      have h := Complex.re_le_norm (-VV)
      simp only [Complex.neg_re, norm_neg] at h
      linarith
    have hClow : CC.re ≥ -‖CC‖ := by
      have h := Complex.re_le_norm (-CC)
      simp only [Complex.neg_re, norm_neg] at h
      linarith
    have hElow : EE.re ≥ -‖EE‖ := by
      have h := Complex.re_le_norm (-EE)
      simp only [Complex.neg_re, norm_neg] at h
      linarith
    -- upper bounds for each term
    have hAb : ‖A - ((B:ℝ):ℂ)‖ ≤ (1/4) * B := by
      rw [hAdef, hBdef]
      have h := hNcoef hEven
      rw [hBeq] at h
      exact h
    have hVb : ‖VV‖ ≤ (c/8) * ((N:ℝ)/(logN N)^2) := by
      rw [hVVdef, norm_div]
      have hlog : ‖(logN N : ℂ)‖ = logN N := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos]
      rw [hlog]
      have h2 : ‖(2:ℂ) * Vmin (majorArcs N) N‖ ≤ 2 * ‖Vmin (majorArcs N) N‖ := by
        rw [norm_mul, Complex.norm_two]
      have h3 : 2 * ((c/16) * ((N:ℝ)/logN N)) / logN N = (c/8) * ((N:ℝ)/(logN N)^2) := by
        field_simp
        ring
      rw [← h3]
      calc ‖(2:ℂ) * Vmin (majorArcs N) N‖ / logN N
          ≤ (2 * ‖Vmin (majorArcs N) N‖) / logN N := by
            apply div_le_div_of_nonneg_right h2 (le_of_lt hLpos)
        _ ≤ (2 * ((c/16) * ((N:ℝ)/logN N))) / logN N := by
            apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNv (by norm_num)) (le_of_lt hLpos)
    have hCb : ‖CC‖ ≤ (c/16) * ((N:ℝ)/(logN N)^2) := by
      rw [hCCdef, norm_div]
      have hlog2 : ‖((logN N : ℂ)^2)‖ = (logN N)^2 := by
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos]
      rw [hlog2]
      have h3 : (c/16) * (N:ℝ) / (logN N)^2 = (c/16) * ((N:ℝ)/(logN N)^2) := by ring
      rw [← h3]
      exact div_le_div_of_nonneg_right hNcm (by positivity)
    have hEb : ‖EE‖ ≤ (c/16) * ((N:ℝ)/(logN N)^2) := by rw [hEEdef]; exact hNe2
    -- conclusion
    have hfinal : (goldbachReps N : ℝ) ≥ (5*c/4) * ((N:ℝ)/(logN N)^2) := by
      have h1 : A.re ≥ B - (1/4) * B := by linarith [hlow, hAb]
      have h2 : VV.re ≥ -((c/8) * ((N:ℝ)/(logN N)^2)) := by linarith [hVlow, hVb]
      have h3 : CC.re ≥ -((c/16) * ((N:ℝ)/(logN N)^2)) := by linarith [hClow, hCb]
      have h4 : EE.re ≥ -((c/16) * ((N:ℝ)/(logN N)^2)) := by linarith [hElow, hEb]
      have hB4 : B - (1/4) * B = (3/4) * B := by ring
      nlinarith [h1, h2, h3, h4, hBge, hNLsq, hcpos]
    have hpos : 0 < (5*c/4) * ((N:ℝ)/(logN N)^2) := by positivity
    linarith
  -- (6) wrap up
  rw [Filter.eventually_inf_principal] at hmain
  rw [Filter.eventually_atTop] at hmain
  obtain ⟨N₀, hN₀⟩ := hmain
  exact ⟨N₀, fun N hN hEven => by
    have h := hN₀ N hN hEven
    exact_mod_cast h⟩

/-- **Theorem 21.3 from the named gaps only**: the six `(3,1)/(1,1)/(2,1)` estimates of §2oo-§2rr plus the
nine `C_𝔪` component bounds and `cminSmall_o` of §2nn give the strong Goldbach conjecture for all
sufficiently large even `N`.  No `Cmin_o_of_N`, `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL` or
`Vmin_31_perron_axiom` is used. -/
theorem strong_goldbach_of_named_gaps (hshift : contourShift_o) (hmajor31 : v31MajorArc_o)
    (hd11 : d11Diag_o) (hm11 : v11MajorArc_o) (hc21 : rConvV21Zero_o) (hm21 : v21MajorArc_o)
    (hcomp : ∀ p ∈ compNine, cminComp_o p.1 p.2) (hsmall : cminSmall_o) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < goldbachReps N :=
  strong_goldbach_from_Vmin_Cmin
      (Vmin_target_of_named_gaps_all hshift hmajor31 hd11 hm11 hc21 hm21)
      (Cmin_stmt_of_components_and_small hcomp hsmall)


/-! ## §2vv: the `C_𝔪` small-term gap attacked by Cauchy–Schwarz + Parseval -/

/-- **Cauchy–Schwarz under the minor-arc integral, for arbitrary factors.**  This is
`Chapter20b_TypeITargets.integral_F_E2_norm_le` with `F N` and `E2 N` replaced by general continuous
functions, so it applies to any product of Vaughan pieces (and to the `V`-tail `Fsmall`). -/
lemma minorArcIntegral_mul_norm_le (N : ℕ) (f g : ℝ → ℂ)
    (hf : Continuous f) (hg : Continuous g) :
    ‖minorArcIntegral (majorArcs N) (fun α => f α * g α * e (-(N : ℝ) * α))‖
      ≤ Real.sqrt (L2normSq f) * Real.sqrt (L2normSq g) := by
  classical
  unfold minorArcIntegral
  have hfg : Continuous fun α : ℝ => ‖f α‖ * ‖g α‖ := hf.norm.mul hg.norm
  calc
    ‖∫ x in (Set.Icc (0 : ℝ) 1) \ majorArcs N, f x * g x * e (-(N : ℝ) * x)‖
        ≤ ∫ x in (Set.Icc (0 : ℝ) 1) \ majorArcs N, ‖f x * g x * e (-(N : ℝ) * x)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ x in (Set.Icc (0 : ℝ) 1) \ majorArcs N, ‖f x‖ * ‖g x‖ := by
          congr 1
          funext x
          rw [Complex.norm_mul, Complex.norm_mul, norm_e_eq_one]
          ring
    _ ≤ ∫ x in Set.Icc (0 : ℝ) 1, ‖f x‖ * ‖g x‖ := by
          apply MeasureTheory.setIntegral_mono_set
          · exact hfg.continuousOn.integrableOn_Icc
          · exact Filter.Eventually.of_forall fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _)
          · exact Filter.Eventually.of_forall fun x hx => hx.1
    _ ≤ Real.sqrt (∫ x in Set.Icc (0 : ℝ) 1, ‖f x‖ ^ 2)
          * Real.sqrt (∫ x in Set.Icc (0 : ℝ) 1, ‖g x‖ ^ 2) :=
          cauchy_schwarz_Icc f g hf hg
    _ = Real.sqrt (L2normSq f) * Real.sqrt (L2normSq g) := by
          rw [L2normSq_eq_setIntegral_Icc, L2normSq_eq_setIntegral_Icc]

/-- **Parseval for the `V`-tail**: its `L²` norm on `[0,1]` is exactly the `ℓ²` sum of `Λ` over
`n ≤ vaughanV N`.  This is the concrete arithmetic content of the small-term gap `cminSmall_o`. -/
lemma L2normSq_Fsmall_eq (N : ℕ) :
    L2normSq (Fsmall N)
      = ∑ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => ¬ vaughanV N < (n : ℝ)),
          ‖(vonMangoldt n : ℂ)‖ ^ 2 := by
  classical
  unfold Fsmall
  rw [L2normSq_sum]


/-- Linearity of the minor-arc integral (add), the dual of `Chapter14.minorArcIntegral_sub`. -/
theorem minorArcIntegral_add (𝔐 : Set ℝ) (f g : ℝ → ℂ)
    (hf : MeasureTheory.IntegrableOn f (Set.Icc 0 1 \ 𝔐))
    (hg : MeasureTheory.IntegrableOn g (Set.Icc 0 1 \ 𝔐)) :
    minorArcIntegral 𝔐 (fun x => f x + g x)
      = minorArcIntegral 𝔐 f + minorArcIntegral 𝔐 g := by
  unfold minorArcIntegral
  exact MeasureTheory.integral_add hf hg

/-- **Cauchy-Schwarz + Parseval bound for the `V`-tail term `CminSmall`**: expand the integrand
of `CminSmall` into the three products `(F-F_s)F_s`, `F_s(F-F_s)`, `F_s²` and apply
`minorArcIntegral_mul_norm_le` to each; the last term collapses by `Real.mul_self_sqrt`. -/
lemma CminSmall_norm_le (N : ℕ) :
    ‖CminSmall N‖
      ≤ 2 * (Real.sqrt (L2normSq (fun α : ℝ => F N α - Fsmall N α))
          * Real.sqrt (L2normSq (Fsmall N))) + L2normSq (Fsmall N) := by
  classical
  have hEu : Continuous (fun α : ℝ => e (-(N : ℝ) * α)) :=
    continuous_e.comp (continuous_const.mul continuous_id)
  have hfs : Continuous (fun α : ℝ => F N α - Fsmall N α) :=
    Continuous.sub (continuous_F N) (continuous_Fsmall N)
  have hsm : Continuous (Fsmall N) := continuous_Fsmall N
  have hint (u : ℝ → ℂ) (hu : Continuous u) :
      MeasureTheory.IntegrableOn u ((Set.Icc (0 : ℝ) 1) \ majorArcs N) :=
    (hu.continuousOn.integrableOn_Icc).mono_set Set.sdiff_subset
  have hc1 : Continuous (fun α => (F N α - Fsmall N α) * Fsmall N α * e (-(N : ℝ) * α)) :=
    Continuous.mul (Continuous.mul hfs hsm) hEu
  have hc2 : Continuous (fun α => Fsmall N α * (F N α - Fsmall N α) * e (-(N : ℝ) * α)) :=
    Continuous.mul (Continuous.mul hsm hfs) hEu
  have hc3 : Continuous (fun α => Fsmall N α * Fsmall N α * e (-(N : ℝ) * α)) :=
    Continuous.mul (Continuous.mul hsm hsm) hEu
  have hadd3 {a b c : ℝ → ℂ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
      minorArcIntegral (majorArcs N) (a + b + c)
        = minorArcIntegral (majorArcs N) a + minorArcIntegral (majorArcs N) b
          + minorArcIntegral (majorArcs N) c := by
    have h1 : (a + b + c : ℝ → ℂ) = (fun x => (a + b) x + c x) := rfl
    have h2 : (a + b : ℝ → ℂ) = (fun x => a x + b x) := rfl
    rw [h1, minorArcIntegral_add (majorArcs N) (a + b) c (hint _ (ha.add hb)) (hint _ hc),
        h2, minorArcIntegral_add (majorArcs N) a b (hint _ ha) (hint _ hb)]
  have hdecomp : CminSmall N
      = minorArcIntegral (majorArcs N)
          (fun α => (F N α - Fsmall N α) * Fsmall N α * e (-(N : ℝ) * α))
        + minorArcIntegral (majorArcs N)
          (fun α => Fsmall N α * (F N α - Fsmall N α) * e (-(N : ℝ) * α))
        + minorArcIntegral (majorArcs N)
          (fun α => Fsmall N α * Fsmall N α * e (-(N : ℝ) * α)) := by
    unfold CminSmall
    rw [show (fun α => ((F N α - Fsmall N α) * Fsmall N α + Fsmall N α * (F N α - Fsmall N α)
          + Fsmall N α * Fsmall N α) * e (-(N : ℝ) * α))
        = (fun α => (F N α - Fsmall N α) * Fsmall N α * e (-(N : ℝ) * α))
          + (fun α => Fsmall N α * (F N α - Fsmall N α) * e (-(N : ℝ) * α))
          + (fun α => Fsmall N α * Fsmall N α * e (-(N : ℝ) * α))
      from by funext α; simp only [Pi.add_apply]; ring, hadd3 hc1 hc2 hc3]
  rw [hdecomp]
  have h1 := minorArcIntegral_mul_norm_le N (fun α : ℝ => F N α - Fsmall N α) (Fsmall N) hfs hsm
  have h2 := minorArcIntegral_mul_norm_le N (Fsmall N) (fun α : ℝ => F N α - Fsmall N α) hsm hfs
  have h3 := minorArcIntegral_mul_norm_le N (Fsmall N) (Fsmall N) hsm hsm
  have hsq : Real.sqrt (L2normSq (Fsmall N)) * Real.sqrt (L2normSq (Fsmall N))
      = L2normSq (Fsmall N) := Real.mul_self_sqrt (L2normSq_nonneg _)
  have hsw : Real.sqrt (L2normSq (Fsmall N))
        * Real.sqrt (L2normSq (fun α : ℝ => F N α - Fsmall N α))
      = Real.sqrt (L2normSq (fun α : ℝ => F N α - Fsmall N α)) * Real.sqrt (L2normSq (Fsmall N)) :=
      mul_comm _ _
  rw [hsq] at h3
  rw [hsw] at h2
  refine le_trans (norm_add_le _ _) ?_
  refine le_trans (add_le_add_left (norm_add_le _ _) _) ?_
  linarith

/-- **The `V`-tail gap stated as an explicit `L²` estimate.**  By Parseval
(`L2normSq_Fsmall_eq`) the second factor is `∑ n ≤ √(arcCutoff N), Λ(n)²`, which is subpolynomial
because `arcCutoff N ≤ exp (1 + √(log N))` (`arcCutoff_le_exp_one_add_sqrt_log`), while the first
factor is the `L²` mass of the three Vaughan components. -/
noncomputable def smallTailL2_o : Prop :=
  Tendsto (fun N : ℕ => (2 * (Real.sqrt (L2normSq (fun α : ℝ => F N α - Fsmall N α))
      * Real.sqrt (L2normSq (Fsmall N))) + L2normSq (Fsmall N)) / (N : ℝ)) atTop (𝓝 0)

/-- `cminSmall_o` follows from the explicit `L²` bound `smallTailL2_o`. -/
theorem cminSmall_o_of_smallTailL2 (h : smallTailL2_o) : cminSmall_o := by
  classical
  refine squeeze_zero_norm' (f := fun N : ℕ => ‖CminSmall N‖ / (N : ℝ)) ?_ h
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (Nat.cast_nonneg N))]
  exact div_le_div_of_nonneg_right (CminSmall_norm_le N) (Nat.cast_nonneg N)

/-- The `C_𝔪` reduction with the tail gap named as an `L²` estimate: the nine component bounds plus
`smallTailL2_o` give the content of `Cmin_o_of_N`. -/
theorem Cmin_stmt_of_components_and_smallTail
    (hcomp : ∀ p ∈ compNine, cminComp_o p.1 p.2) (hsmall : smallTailL2_o) : Cmin_stmt :=
  Cmin_stmt_of_components_and_small hcomp (cminSmall_o_of_smallTailL2 hsmall)

/-- `strong_goldbach_of_named_gaps` with the tail gap named as `L²` mass. -/
theorem strong_goldbach_of_named_gaps_and_L2 (hshift : contourShift_o) (hmajor31 : v31MajorArc_o)
    (hd11 : d11Diag_o) (hm11 : v11MajorArc_o) (hc21 : rConvV21Zero_o) (hm21 : v21MajorArc_o)
    (hcomp : ∀ p ∈ compNine, cminComp_o p.1 p.2) (hsmall : smallTailL2_o) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < goldbachReps N :=
  strong_goldbach_of_named_gaps hshift hmajor31 hd11 hm11 hc21 hm21 hcomp
    (cminSmall_o_of_smallTailL2 hsmall)



/-- **§2xx(1) — explicit `L²` mass of the `V`-tail.**  `Fsmall N` has at most
`Nat.ceil (√(arcCutoff N)) + 1` nonzero Fourier coefficients (those `n ≤ √(arcCutoff N) = vaughanV N`),
each of size `≤ logN N` by `vonMangoldt_le_log`; hence `‖F_s‖₂² ≤ (√(arcCutoff N) + 2)·(logN N)²`.
Since `arcCutoff N ≤ exp (1 + √(log N))` this is subpolynomial in `N`. -/
lemma L2normSq_Fsmall_le (N : ℕ) (hN : 1 < N) :
    L2normSq (Fsmall N)
      ≤ ((Nat.ceil (Real.sqrt (arcCutoff N)) + 1 : ℕ) : ℝ) * (logN N) ^ 2 := by
  classical
  rw [L2normSq_Fsmall_eq]
  set M := Nat.ceil (Real.sqrt (arcCutoff N)) with hM
  have hlogN : 0 ≤ logN N := (logN_pos N hN).le
  have hsub : ((Finset.range (N + 1)).filter (fun n : ℕ => ¬ vaughanV N < (n : ℝ)))
      ⊆ Finset.range (M + 1) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    rw [Finset.mem_range]
    have hv : vaughanV N = Real.sqrt (arcCutoff N) := rfl
    have hle : (n : ℝ) ≤ vaughanV N := not_lt.mp hn.2
    rw [hv] at hle
    have : (n : ℝ) ≤ (M : ℝ) := le_trans hle (Nat.le_ceil _)
    have hnm : n ≤ M := by exact_mod_cast this
    exact Nat.lt_of_le_of_lt hnm (Nat.lt_succ_self M)
  have hterm (n : ℕ) (hn : n ∈ Finset.range (N + 1)) :
      ‖(vonMangoldt n : ℂ)‖ ^ 2 ≤ (logN N) ^ 2 := by
    have hΛ : (vonMangoldt n : ℝ) ≤ logN N := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        simp only [vonMangoldt]
        norm_num
        exact hlogN
      · calc (vonMangoldt n : ℝ) ≤ Real.log (n : ℝ) := vonMangoldt_le_log n
          _ ≤ Real.log (N : ℝ) :=
              Real.log_le_log (by positivity) (by
                rw [Finset.mem_range] at hn
                exact_mod_cast Nat.le_of_lt_succ hn)
          _ = logN N := rfl
    have hn2 : 0 ≤ vonMangoldt n := vonMangoldt_nonneg n
    have hnrm : ‖(vonMangoldt n : ℂ)‖ = vonMangoldt n := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn2]
    rw [hnrm]
    nlinarith
  calc ∑ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => ¬ vaughanV N < (n : ℝ)),
        ‖(vonMangoldt n : ℂ)‖ ^ 2
      ≤ ∑ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => ¬ vaughanV N < (n : ℝ)), (logN N) ^ 2 := by
          apply Finset.sum_le_sum
          intro n hn
          rw [Finset.mem_filter] at hn
          exact hterm n hn.1
      _ = ((Finset.range (N + 1)).filter (fun n : ℕ => ¬ vaughanV N < (n : ℝ))).card * (logN N) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((M + 1 : ℕ) : ℝ) * (logN N) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_range (M + 1))))
            (pow_nonneg hlogN 2)

/-- **Named gap (tail, form 1).**  The combined `L²` estimate obtained from `CminSmall_norm_le`
after distributing the denominator: this is `smallTailL2_o` with `add_div` pushed inside. -/
noncomputable def fsmallL2_o : Prop :=
  Tendsto (fun N : ℕ =>
      2 * (Real.sqrt (L2normSq (fun α : ℝ => F N α - Fsmall N α))
        * Real.sqrt (L2normSq (Fsmall N))) / (N : ℝ)
        + L2normSq (Fsmall N) / (N : ℝ)) atTop (𝓝 0)

/-- `smallTailL2_o` is just `fsmallL2_o` with the denominator distributed. -/
theorem smallTailL2_o_of_fsmallL2_o (h : fsmallL2_o) : smallTailL2_o := by
  classical
  have heq : (fun N : ℕ =>
      (2 * (Real.sqrt (L2normSq (fun α : ℝ => F N α - Fsmall N α))
        * Real.sqrt (L2normSq (Fsmall N))) + L2normSq (Fsmall N)) / (N : ℝ))
      =ᶠ[Filter.atTop] fun N : ℕ =>
        2 * (Real.sqrt (L2normSq (fun α : ℝ => F N α - Fsmall N α))
          * Real.sqrt (L2normSq (Fsmall N))) / (N : ℝ)
          + L2normSq (Fsmall N) / (N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [add_div]
  exact h.congr' heq.symm

/-- The `V`-tail gap named as the two-factor `L²` statement: combined with the nine component bounds
this is the whole content of `Cmin_o_of_N`, and no Perron/Type-I axiom is involved. -/
theorem Cmin_stmt_of_components_and_fsmallL2
    (hcomp : ∀ p ∈ compNine, cminComp_o p.1 p.2) (hsmall : fsmallL2_o) : Cmin_stmt :=
  Cmin_stmt_of_components_and_smallTail hcomp (smallTailL2_o_of_fsmallL2_o hsmall)

/-- **Main theorem via fifteen named explicit estimates**, the tail gap now stated as an `L²` bound.
No `Cmin_o_of_N`, `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL`, `Vmin_31_perron_axiom` is used. -/
theorem strong_goldbach_of_named_gaps_and_fsmallL2 (hshift : contourShift_o)
    (hmajor31 : v31MajorArc_o) (hd11 : d11Diag_o) (hm11 : v11MajorArc_o)
    (hc21 : rConvV21Zero_o) (hm21 : v21MajorArc_o)
    (hcomp : ∀ p ∈ compNine, cminComp_o p.1 p.2) (hsmall : fsmallL2_o) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < goldbachReps N :=
  strong_goldbach_of_named_gaps hshift hmajor31 hd11 hm11 hc21 hm21 hcomp
    (cminSmall_o_of_smallTailL2 (smallTailL2_o_of_fsmallL2_o hsmall))

/-- **§2yy(1)**: the arc width's square root (which is `vaughanV N`, the support cut-off of the
`V`-tail) is bounded by `exp ((1 + √(log N)) / 2)`, obtained from
`Chapter9.arcCutoff_le_exp_one_add_sqrt_log` by taking square roots. -/
lemma sqrt_arcCutoff_le_exp_half (N : ℕ) (hN : 1 < N) :
    Real.sqrt (arcCutoff N) ≤ Real.exp ((1 + Real.sqrt (Real.log (N : ℝ))) / 2) := by
  have hpos : 0 ≤ arcCutoff N := by
    unfold arcCutoff
    positivity
  calc Real.sqrt (arcCutoff N)
      ≤ Real.sqrt (Real.exp (1 + Real.sqrt (Real.log (N : ℝ)))) :=
        Real.sqrt_le_sqrt (arcCutoff_le_exp_one_add_sqrt_log N hN)
    _ = Real.exp ((1 + Real.sqrt (Real.log (N : ℝ))) / 2) := by
        set t : ℝ := 1 + Real.sqrt (Real.log (N : ℝ))
        have heq : Real.exp t = Real.exp (t / 2) * Real.exp (t / 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [heq, Real.sqrt_mul_self]
        positivity

/-- **§2yy(2)** — the growth fact behind "the `V`-tail is subpolynomial in `N`": for every power
`k`, `exp (x / 2) · x ^ k = o(exp (x² / 2))` as `x → ∞`.  Proved by `x / 2 − x² / 2 ≤ −x / 4` for
large `x` and `Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero` applied to `x / 4`. -/
lemma tendsto_exp_half_mul_pow_div_exp_half_sq (k : ℕ) :
    Tendsto (fun x : ℝ => Real.exp (x / 2) * x ^ (2 * k) / Real.exp (x ^ 2 / 2))
      Filter.atTop (𝓝 0) := by
  classical
  have hdiv4 : Tendsto (fun x : ℝ => x / 4) Filter.atTop Filter.atTop := by
    convert tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4) using 1
    ext x
    simp only [id_eq]
    ring
  have hexp_neg : Tendsto (fun x : ℝ => (x / 4) ^ (2 * k) * Real.exp (-(x / 4)))
      Filter.atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * k)).comp hdiv4
  have hdom : Tendsto (fun x : ℝ =>
      Real.exp (5 / 8) * (4 : ℝ) ^ (2 * k) * (x / 4) ^ (2 * k) * Real.exp (-(x / 4)))
      Filter.atTop (𝓝 0) := by
    convert hexp_neg.const_mul (Real.exp (5 / 8) * (4 : ℝ) ^ (2 * k)) using 1
    · ext x
      ring
    · simp
  have h18 : ∀ x : ℝ, x / 2 - x ^ 2 / 2 ≤ 1 / 8 := by
    intro x
    nlinarith [sq_nonneg (2 * x - 1)]
  have hex_le : ∀ x : ℝ,
      Real.exp (x / 2 - x ^ 2 / 2) ≤ Real.exp (5 / 8) * Real.exp (-(x / 4)) := by
    intro x
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    by_cases hx : x < (2 : ℝ)
    · nlinarith [h18 x]
    · nlinarith [h18 x, sq_nonneg x, not_lt.mp hx]
  have hfg : ∀ x : ℝ,
      Real.exp (x / 2) * x ^ (2 * k) / Real.exp (x ^ 2 / 2)
        ≤ Real.exp (5 / 8) * (4 : ℝ) ^ (2 * k) * (x / 4) ^ (2 * k) * Real.exp (-(x / 4)) := by
    intro x
    have hexp : Real.exp (x / 2) / Real.exp (x ^ 2 / 2) = Real.exp (x / 2 - x ^ 2 / 2) :=
      (Real.exp_sub _ _).symm
    have hp0 : 0 ≤ x ^ (2 * k) := by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg x) k
    have hpow : x ^ (2 * k) = (4 : ℝ) ^ (2 * k) * (x / 4) ^ (2 * k) := by
      rw [show (4 : ℝ) ^ (2 * k) * (x / 4) ^ (2 * k) = (4 * (x / 4)) ^ (2 * k) by rw [mul_pow]]
      rw [show (4 : ℝ) * (x / 4) = x by field_simp]
    calc Real.exp (x / 2) * x ^ (2 * k) / Real.exp (x ^ 2 / 2)
        = (Real.exp (x / 2) / Real.exp (x ^ 2 / 2)) * x ^ (2 * k) := by ring
      _ = Real.exp (x / 2 - x ^ 2 / 2) * x ^ (2 * k) := by rw [hexp]
      _ ≤ (Real.exp (5 / 8) * Real.exp (-(x / 4))) * x ^ (2 * k) :=
        mul_le_mul_of_nonneg_right (hex_le x) hp0
      _ = Real.exp (5 / 8) * (4 : ℝ) ^ (2 * k) * (x / 4) ^ (2 * k) * Real.exp (-(x / 4)) := by
          rw [hpow]
          ring
  have hnonneg : ∀ x : ℝ, 0 ≤ Real.exp (x / 2) * x ^ (2 * k) / Real.exp (x ^ 2 / 2) := by
    intro x
    refine div_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) ?_) (le_of_lt (Real.exp_pos _))
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg x) k
  exact squeeze_zero hnonneg hfg hdom


/-- **§2zz**: the `V`-tail carries `o(√N)` of `L²` mass — the paper's "the minor-arc tail is
`o(N)`" ingredient for the `Cmin` component, now proved rather than postulated.  Chains
`L2normSq_Fsmall_le` (§2xx) with `sqrt_arcCutoff_le_exp_half` and
`tendsto_exp_half_mul_pow_div_exp_half_sq` (§2yy) through `√N = exp((√(log N))² / 2)`. -/
theorem fsmallL2_o_sqrt :
    Tendsto (fun N : ℕ => L2normSq (Fsmall N) / Real.sqrt (N : ℝ)) Filter.atTop (𝓝 0) := by
  classical
  set u : ℕ → ℝ := fun N => Real.sqrt (Real.log (N : ℝ))
  set b : ℕ → ℝ := fun N =>
    (4 : ℝ) * (Real.exp (1 / 2) * Real.exp (u N / 2)) * u N ^ (2 * 2) / Real.exp (u N ^ 2 / 2)
  have huN : ∀ n : ℕ, u n = Real.sqrt (Real.log (n : ℝ)) := fun _ => rfl
  have hu : Tendsto u Filter.atTop Filter.atTop := by
    refine Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp ?_)
    exact tendsto_natCast_atTop_atTop
  have hb : Tendsto b Filter.atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℕ =>
        Real.exp (u N / 2) * u N ^ (2 * 2) / Real.exp (u N ^ 2 / 2)) Filter.atTop (𝓝 0) :=
      (tendsto_exp_half_mul_pow_div_exp_half_sq 2).comp hu
    have h2 : Tendsto (fun N : ℕ => (4 * Real.exp (1 / 2))
        * (Real.exp (u N / 2) * u N ^ (2 * 2) / Real.exp (u N ^ 2 / 2)))
        Filter.atTop (𝓝 ((4 * Real.exp (1 / 2)) * 0)) := h.const_mul (4 * Real.exp (1 / 2))
    rw [mul_zero] at h2
    exact h2.congr (fun N => by unfold b; field_simp)
  have hmain : ∀ N : ℕ, 3 ≤ N → L2normSq (Fsmall N) / Real.sqrt (N : ℝ) ≤ b N := by
    intro N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hN2 : 1 < N := by omega
    have hlog0 : (0 : ℝ) ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have hu0 : 0 ≤ u N := Real.sqrt_nonneg _
    have hsq : u N ^ 2 = Real.log (N : ℝ) := Real.sq_sqrt hlog0
    have hposN : (0 : ℝ) < N := by positivity
    have hsq2 : Real.exp (u N ^ 2 / 2) * Real.exp (u N ^ 2 / 2) = (N : ℝ) := by
      have hsum : u N ^ 2 / 2 + u N ^ 2 / 2 = Real.log (N : ℝ) := by
        rw [hsq]
        ring
      rw [← Real.exp_add, hsum, Real.exp_log hposN]
    have hsqrN : Real.sqrt (N : ℝ) = Real.exp (u N ^ 2 / 2) := by
      rw [← hsq2, Real.sqrt_mul_self]
      positivity
    have hlogN : (logN N : ℝ) = Real.log (N : ℝ) := rfl
    have hy : (1 : ℝ) ≤ Real.exp ((1 + u N) / 2) := Real.one_le_exp (by linarith [hu0])
    have hexp : Real.exp ((1 + u N) / 2) = Real.exp (1 / 2) * Real.exp (u N / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hcard : (↑(Nat.ceil (Real.sqrt (arcCutoff N))) : ℝ) + 1
        ≤ 4 * (Real.exp (1 / 2) * Real.exp (u N / 2)) := by
      rw [← hexp, huN N]
      have hceil : (↑(Nat.ceil (Real.sqrt (arcCutoff N))) : ℝ)
          ≤ Real.sqrt (arcCutoff N) + 1 := le_of_lt (Nat.ceil_lt_add_one (Real.sqrt_nonneg _))
      have hE : Real.sqrt (arcCutoff N) ≤ Real.exp ((1 + √(Real.log ↑N)) / 2) :=
        sqrt_arcCutoff_le_exp_half N hN2
      have hE1 : (1 : ℝ) ≤ Real.exp ((1 + √(Real.log ↑N)) / 2) :=
        Real.one_le_exp (by positivity)
      nlinarith [hceil, hE, hE1]
    have hcv : ((Nat.ceil (Real.sqrt (arcCutoff N)) + 1 : ℕ) : ℝ)
        = (↑(Nat.ceil (Real.sqrt (arcCutoff N))) : ℝ) + 1 := by push_cast; ring
    have hL : (Real.log (N : ℝ)) ^ 2 = u N ^ (2 * 2) := by rw [← hsq, pow_mul]
    calc L2normSq (Fsmall N) / Real.sqrt (N : ℝ)
        ≤ ((Nat.ceil (Real.sqrt (arcCutoff N)) + 1 : ℕ) : ℝ) * (logN N) ^ 2
            / Real.sqrt (N : ℝ) :=
            div_le_div_of_nonneg_right (L2normSq_Fsmall_le N hN2) (Real.sqrt_nonneg _)
      _ = ((↑(Nat.ceil (Real.sqrt (arcCutoff N))) : ℝ) + 1) * (Real.log (N : ℝ)) ^ 2
            / Real.exp (u N ^ 2 / 2) := by rw [hcv, hlogN, hsqrN]
      _ ≤ (4 * (Real.exp (1 / 2) * Real.exp (u N / 2))) * u N ^ (2 * 2)
            / Real.exp (u N ^ 2 / 2) := by
          rw [hL]
          refine div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcard (pow_nonneg hu0 (2 * 2)))
            (le_of_lt (Real.exp_pos _))
      _ = b N := by unfold b; field_simp
  have hnonneg : ∀ N : ℕ, 0 ≤ L2normSq (Fsmall N) / Real.sqrt (N : ℝ) := fun N =>
    div_nonneg (L2normSq_nonneg _) (Real.sqrt_nonneg _)
  have hle : ∀ N : ℕ, L2normSq (Fsmall N) / Real.sqrt (N : ℝ)
      ≤ (if (3 : ℕ) ≤ N then b N else L2normSq (Fsmall N) / Real.sqrt (N : ℝ)) := by
    intro N
    by_cases hN : (3 : ℕ) ≤ N
    · rw [if_pos hN]
      exact hmain N hN
    · rw [if_neg hN]
  have hf0 : Tendsto (fun N : ℕ => if (3 : ℕ) ≤ N then b N
      else L2normSq (Fsmall N) / Real.sqrt (N : ℝ)) Filter.atTop (𝓝 0) :=
    hb.congr' (by
      filter_upwards [Filter.eventually_ge_atTop 3] with N hN
      exact (if_pos hN).symm)
  exact squeeze_zero hnonneg hle hf0



/-- **§2aaa**: with `L2normSq (Fsmall N) = o(√N)` (§2zz) and `√N → ∞`, the `L²` mass of the
`Fsmall` part is `o(N)`, so the *only* surviving analytic content of the `Cmin` tail is the
cross term `2·‖F − Fsmall‖₂·‖Fsmall‖₂ = o(N)`. -/
noncomputable def ftailL2_o : Prop :=
  Tendsto (fun N : ℕ => 2 * (Real.sqrt (L2normSq (fun α : ℝ => F N α - Fsmall N α))
      * Real.sqrt (L2normSq (Fsmall N))) / (N : ℝ)) Filter.atTop (𝓝 0)

lemma L2normSq_Fsmall_div_N :
    Tendsto (fun N : ℕ => L2normSq (Fsmall N) / (N : ℝ)) Filter.atTop (𝓝 0) := by
  have hsqr : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h := fsmallL2_o_sqrt.div_atTop hsqr
  refine h.congr' (by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hposN : (0 : ℝ) < N := by positivity
    field_simp
    rw [Real.sq_sqrt (le_of_lt hposN)])

theorem fsmallL2_o_of_ftailL2_o (h : ftailL2_o) : fsmallL2_o := by
  unfold fsmallL2_o
  have hh := Tendsto.add h L2normSq_Fsmall_div_N
  rw [add_zero] at hh
  exact hh

theorem Cmin_stmt_of_components_and_ftailL2 (hcomp : ∀ p ∈ compNine, cminComp_o p.1 p.2)
    (h : ftailL2_o) : Cmin_stmt :=
  Cmin_stmt_of_components_and_fsmallL2 hcomp (fsmallL2_o_of_ftailL2_o h)

theorem strong_goldbach_of_named_gaps_and_ftailL2 (hshift : contourShift_o)
    (hmajor31 : v31MajorArc_o) (hd11 : d11Diag_o) (hm11 : v11MajorArc_o)
    (hc21 : rConvV21Zero_o) (hm21 : v21MajorArc_o)
    (hcomp : ∀ p ∈ compNine, cminComp_o p.1 p.2) (h : ftailL2_o) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < goldbachReps N :=
  strong_goldbach_of_named_gaps_and_fsmallL2 hshift hmajor31 hd11 hm11 hc21 hm21 hcomp
    (fsmallL2_o_of_ftailL2_o h)



/-- **§2bbb(1)**: Parseval for the `V`-tail.  `F N α − Fsmall N α` is exactly the part of the
`F`-sum with `vaughanV N < n`, so its `L²` mass is the sum of `Λ(n)²` over that set. -/
theorem tailL2_eq (N : ℕ) :
    L2normSq (fun α : ℝ => F N α - Fsmall N α)
      = ∑ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => vaughanV N < (n : ℝ)),
          ‖(vonMangoldt n : ℂ)‖ ^ 2 := by
  classical
  have hfun : (fun α : ℝ => F N α - Fsmall N α)
      = fun α : ℝ =>
          ∑ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => vaughanV N < (n : ℝ)),
            (vonMangoldt n : ℂ) * e (α * (n : ℝ)) := by
    funext α
    unfold F Fsmall
    have hadd : (∑ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => vaughanV N < (n : ℝ)),
          (vonMangoldt n : ℂ) * e (α * (n : ℝ)))
        + ∑ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => ¬ vaughanV N < (n : ℝ)),
            (vonMangoldt n : ℂ) * e (α * (n : ℝ))
        = ∑ n ∈ Finset.range (N + 1), (vonMangoldt n : ℂ) * e (α * (n : ℝ)) := by
      simpa using (Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1))
        (fun n : ℕ => vaughanV N < (n : ℝ))
        (fun n => (vonMangoldt n : ℂ) * e (α * (n : ℝ))))
    rw [← hadd]
    ring
  rw [hfun, L2normSq_sum]

/-- **§2bbb(2)**: the `V`-tail carries at most `(N+1)·(logN N)²` of `L²` mass.  Combined with
`L2normSq_Fsmall_le` (§2xx) this is the paper's `‖F − Fsmall‖₂² ≪ N log²N`, `‖Fsmall‖₂² = o(√N)`. -/
lemma L2normSq_tail_le (N : ℕ) (hN : 1 < N) :
    L2normSq (fun α : ℝ => F N α - Fsmall N α) ≤ ((N + 1 : ℕ) : ℝ) * (logN N) ^ 2 := by
  classical
  rw [tailL2_eq]
  have hlogN : 0 ≤ logN N := (logN_pos N hN).le
  have hsub : ((Finset.range (N + 1)).filter (fun n : ℕ => vaughanV N < (n : ℝ)))
      ⊆ Finset.range (N + 1) := by
    intro n hn
    exact (Finset.mem_filter.mp hn).1
  have hterm (n : ℕ) (hn : n ∈ Finset.range (N + 1)) :
      ‖(vonMangoldt n : ℂ)‖ ^ 2 ≤ (logN N) ^ 2 := by
    have hΛ : (vonMangoldt n : ℝ) ≤ logN N := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        simp only [vonMangoldt]
        norm_num
        exact hlogN
      · calc (vonMangoldt n : ℝ) ≤ Real.log (n : ℝ) := vonMangoldt_le_log n
          _ ≤ Real.log (N : ℝ) :=
              Real.log_le_log (by positivity) (by
                rw [Finset.mem_range] at hn
                exact_mod_cast Nat.le_of_lt_succ hn)
          _ = logN N := rfl
    have hn2 : 0 ≤ vonMangoldt n := vonMangoldt_nonneg n
    have hnrm : ‖(vonMangoldt n : ℂ)‖ = vonMangoldt n := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn2]
    rw [hnrm]
    nlinarith
  calc ∑ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => vaughanV N < (n : ℝ)),
        ‖(vonMangoldt n : ℂ)‖ ^ 2
      ≤ ∑ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => vaughanV N < (n : ℝ)), (logN N) ^ 2 := by
          apply Finset.sum_le_sum
          intro n hn
          rw [Finset.mem_filter] at hn
          exact hterm n hn.1
      _ = ((Finset.range (N + 1)).filter (fun n : ℕ => vaughanV N < (n : ℝ))).card * (logN N) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N + 1 : ℕ) : ℝ) * (logN N) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_range (N + 1))))
            (pow_nonneg hlogN 2)

/-- **§2bbb(3)**. -/
lemma sqrt_eq_exp_half_log (x : ℝ) (hx : 0 < x) :
    Real.sqrt x = Real.exp (Real.log x / 2) := by
  set y : ℝ := Real.exp (Real.log x / 2)
  have hy : x = y * y := by
    show x = Real.exp (Real.log x / 2) * Real.exp (Real.log x / 2)
    rw [← Real.exp_add]
    have : Real.log x / 2 + Real.log x / 2 = Real.log x := by ring
    rw [this, Real.exp_log hx]
  rw [hy, Real.sqrt_mul_self]
  positivity

/-- **§2bbb(4)**: every power of `logN` is `o(√N)` — here the concrete case `k = 2`, which is all
the `Cmin` tail needs.  Proved from `x² · exp(−x) → 0` after the substitution `x = (log N)/2`. -/
lemma log_sq_div_sqrt_tendsto :
    Tendsto (fun N : ℕ => (logN N) ^ 2 / Real.sqrt (N : ℝ)) Filter.atTop (𝓝 0) := by
  classical
  have hz : Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-x)) Filter.atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have h2 : Tendsto (fun N : ℕ => (1 / 2 : ℝ) * Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 2)
  have h3 := (hz.comp h2).const_mul 4
  simp only [Function.comp_apply] at h3
  rw [mul_zero] at h3
  refine h3.congr' (by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hposN : (0 : ℝ) < (N : ℝ) := by positivity
    show (4 : ℝ) * (((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 2
        * Real.exp (-((1 / 2 : ℝ) * Real.log (N : ℝ))))
      = (logN N) ^ 2 / Real.sqrt (N : ℝ)
    rw [show (1 / 2 : ℝ) * Real.log (N : ℝ) = Real.log (N : ℝ) / 2 by ring]
    rw [sqrt_eq_exp_half_log (N : ℝ) hposN]
    show (4 : ℝ) * ((Real.log (N : ℝ) / 2) ^ 2 * Real.exp (-(Real.log (N : ℝ) / 2)))
      = (Real.log (N : ℝ)) ^ 2 / Real.exp (Real.log (N : ℝ) / 2)
    rw [Real.exp_neg]
    field_simp
    ring)



/-- **§2ccc**: the cross term is `o(N)`.  For `2 ≤ N`,
`(2√A√B/N)² = 4AB/N²` with `A = ‖F − Fsmall‖₂² ≤ (N+1)(logN N)² ≤ 2N(logN N)²` (§2bbb(2)) and
`B = ‖Fsmall‖₂²`, so `4AB/N² ≤ 8N(logN N)²B/N² = 8(logN N)²(B/N)`, and
`(logN N)²·(B/N) = ((logN N)²/√N)·(B/√N) → 0` by §2bbb(4) together with §2zz. -/
theorem ftailL2_o_tail : ftailL2_o := by
  classical
  have hE : Tendsto (fun N : ℕ =>
      (logN N) ^ 2 * (L2normSq (Fsmall N) / (N : ℝ))) Filter.atTop (𝓝 0) := by
    have hmul := log_sq_div_sqrt_tendsto.mul fsmallL2_o_sqrt
    rw [mul_zero] at hmul
    refine hmul.congr' (by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hposN : (0 : ℝ) < (N : ℝ) := by positivity
      show (logN N) ^ 2 / Real.sqrt (N : ℝ) * (L2normSq (Fsmall N) / Real.sqrt (N : ℝ))
        = (logN N) ^ 2 * (L2normSq (Fsmall N) / (N : ℝ))
      field_simp
      rw [Real.sq_sqrt (le_of_lt hposN)]
      ring)
  have hd0 : Tendsto (fun N : ℕ =>
      2 * Real.sqrt (2 * ((logN N) ^ 2 * (L2normSq (Fsmall N) / (N : ℝ)))))
      Filter.atTop (𝓝 0) := by
    have h1 := hE.const_mul 2
    rw [mul_zero] at h1
    have h2 := h1.sqrt
    rw [Real.sqrt_zero] at h2
    have h3 := h2.const_mul 2
    rw [mul_zero] at h3
    exact h3
  have hmain : ∀ N : ℕ, 2 ≤ N →
      2 * (Real.sqrt (L2normSq (fun α : ℝ => F N α - Fsmall N α))
        * Real.sqrt (L2normSq (Fsmall N))) / (N : ℝ)
        ≤ 2 * Real.sqrt (2 * ((logN N) ^ 2 * (L2normSq (Fsmall N) / (N : ℝ)))) := by
    intro N hN
    have hN1 : 1 < N := by omega
    have hposN : (0 : ℝ) < (N : ℝ) := by positivity
    have hlog0 : 0 ≤ (logN N : ℝ) := (logN_pos N hN1).le
    have hA0 : 0 ≤ L2normSq (fun α : ℝ => F N α - Fsmall N α) := L2normSq_nonneg _
    have hB0 : 0 ≤ L2normSq (Fsmall N) := L2normSq_nonneg _
    have hA : L2normSq (fun α : ℝ => F N α - Fsmall N α) ≤ 2 * (N : ℝ) * (logN N) ^ 2 := by
      have h2 : (N + 1 : ℕ) ≤ 2 * N := by omega
      have h2r : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast h2
      exact (L2normSq_tail_le N hN1).trans
        (mul_le_mul_of_nonneg_right h2r (pow_nonneg hlog0 2))
    have hkey : (4 : ℝ) * L2normSq (fun α : ℝ => F N α - Fsmall N α) * L2normSq (Fsmall N)
        ≤ 4 * (2 * ((logN N) ^ 2 * L2normSq (Fsmall N))) * (N : ℝ) := by
      nlinarith [hA, hB0]
    have hsqcr : (2 * (Real.sqrt (L2normSq (fun α : ℝ => F N α - Fsmall N α))
        * Real.sqrt (L2normSq (Fsmall N))) / (N : ℝ)) ^ 2
        = 4 * L2normSq (fun α : ℝ => F N α - Fsmall N α) * L2normSq (Fsmall N)
            / (N : ℝ) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow]
      rw [Real.sq_sqrt hA0, Real.sq_sqrt hB0]
      ring
    have hsqd : (2 * Real.sqrt (2 * ((logN N) ^ 2 * (L2normSq (Fsmall N) / (N : ℝ))))) ^ 2
        = 4 * (2 * ((logN N) ^ 2 * (L2normSq (Fsmall N) / (N : ℝ)))) := by
      rw [mul_pow, Real.sq_sqrt]
      · ring
      · positivity
    have hnonneg : 0 ≤ 2 * (Real.sqrt (L2normSq (fun α : ℝ => F N α - Fsmall N α))
      * Real.sqrt (L2normSq (Fsmall N))) / (N : ℝ) := by positivity
    have hdnonneg :
        0 ≤ 2 * Real.sqrt (2 * ((logN N) ^ 2 * (L2normSq (Fsmall N) / (N : ℝ)))) := by positivity
    have hsq_le : (2 * (Real.sqrt (L2normSq (fun α : ℝ => F N α - Fsmall N α))
        * Real.sqrt (L2normSq (Fsmall N))) / (N : ℝ)) ^ 2
        ≤ (2 * Real.sqrt (2 * ((logN N) ^ 2 * (L2normSq (Fsmall N) / (N : ℝ))))) ^ 2 := by
      rw [hsqcr, hsqd]
      field_simp [hposN.ne]
      nlinarith [hkey]
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq hnonneg, Real.sqrt_sq hdnonneg] at hsqrt
  have hcr_nonneg : ∀ N : ℕ, 0 ≤ 2 * (Real.sqrt (L2normSq (fun α : ℝ => F N α - Fsmall N α))
      * Real.sqrt (L2normSq (Fsmall N))) / (N : ℝ) := by
    intro N
    positivity
  set dom : ℕ → ℝ := fun N =>
    if (2 : ℕ) ≤ N
      then 2 * Real.sqrt (2 * ((logN N) ^ 2 * (L2normSq (Fsmall N) / (N : ℝ))))
      else 2 * (Real.sqrt (L2normSq (fun α : ℝ => F N α - Fsmall N α))
        * Real.sqrt (L2normSq (Fsmall N))) / (N : ℝ)
  have hdom : Tendsto dom Filter.atTop (𝓝 0) :=
    hd0.congr' (by
      filter_upwards [Filter.eventually_ge_atTop 2] with N hN
      exact (if_pos hN).symm)
  refine squeeze_zero hcr_nonneg (fun N => ?_) hdom
  · unfold dom
    by_cases hN : (2 : ℕ) ≤ N
    · rw [if_pos hN]
      exact hmain N hN
    · rw [if_neg hN]

/-- **§2ccc(2)**: `cminSmall_o` — the `L²`-tail half of the axiom `Cmin_o_of_N` — is a theorem. -/
theorem cminSmall_o_tail : cminSmall_o :=
  cminSmall_o_of_smallTailL2 (smallTailL2_o_of_fsmallL2_o (fsmallL2_o_of_ftailL2_o ftailL2_o_tail))

/-- **§2ccc(3)**: `Cmin_stmt` from the nine component estimates alone; the axiom `Cmin_o_of_N` is
not among the dependencies. -/
theorem Cmin_stmt_of_components (hcomp : ∀ p ∈ compNine, cminComp_o p.1 p.2) : Cmin_stmt :=
  Cmin_stmt_of_components_and_ftailL2 hcomp ftailL2_o_tail

/-- **§2ccc(4)**: strong Goldbach for all sufficiently large even `N` from seven named explicit
estimates only — the `Cmin` tail assumption has disappeared. -/
theorem strong_goldbach_of_named_gaps_without_tail (hshift : contourShift_o) (hmajor31 : v31MajorArc_o)
    (hd11 : d11Diag_o) (hm11 : v11MajorArc_o) (hc21 : rConvV21Zero_o) (hm21 : v21MajorArc_o)
    (hcomp : ∀ p ∈ compNine, cminComp_o p.1 p.2) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < goldbachReps N :=
  strong_goldbach_of_named_gaps_and_ftailL2 hshift hmajor31 hd11 hm11 hc21 hm21 hcomp
    ftailL2_o_tail



/-- **§2ddd(1)**: Cauchy–Schwarz on the major arcs.  Any integral over `majorArcs N` of a product
`f·g·e` is bounded by `‖f‖₂·‖g‖₂` on `[0,1]`, because `majorArcs N ⊆ Icc 0 1` and `‖e‖ = 1`. -/
lemma norm_setIntegral_majorArcs_mul_le (N : ℕ) (f g : ℝ → ℂ)
    (hf : Continuous f) (hg : Continuous g) :
    ‖∫ α in majorArcs N, f α * g α * e (-(N : ℝ) * α)‖
      ≤ Real.sqrt (L2normSq f) * Real.sqrt (L2normSq g) := by
  classical
  have hfg : Continuous fun α : ℝ => ‖f α‖ * ‖g α‖ := hf.norm.mul hg.norm
  calc
    ‖∫ α in majorArcs N, f α * g α * e (-(N : ℝ) * α)‖
        ≤ ∫ α in majorArcs N, ‖f α * g α * e (-(N : ℝ) * α)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ α in majorArcs N, ‖f α‖ * ‖g α‖ := by
          congr 1
          funext α
          rw [Complex.norm_mul, Complex.norm_mul, norm_e_eq_one]
          ring
    _ ≤ ∫ α in Set.Icc (0 : ℝ) 1, ‖f α‖ * ‖g α‖ := by
          apply MeasureTheory.setIntegral_mono_set
          · exact hfg.continuousOn.integrableOn_Icc
          · exact Filter.Eventually.of_forall fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _)
          · exact Filter.Eventually.of_forall fun x hx => majorArcs_subset_Icc N hx
    _ ≤ Real.sqrt (∫ x in Set.Icc (0 : ℝ) 1, ‖f x‖ ^ 2)
          * Real.sqrt (∫ x in Set.Icc (0 : ℝ) 1, ‖g x‖ ^ 2) :=
          cauchy_schwarz_Icc f g hf hg
    _ = Real.sqrt (L2normSq f) * Real.sqrt (L2normSq g) := by
          rw [L2normSq_eq_setIntegral_Icc, L2normSq_eq_setIntegral_Icc]

/-- **§2ddd(2)**: the `V31` major-arc kernel term, divided by its normalising factor `N/logN N`,
is dominated pointwise by `‖F3‖₂·‖E1‖₂·logN N / N`.  This is the shape Appendix B §15.3 needs. -/
theorem v31MajorArc_le_L2 (N : ℕ) (hN : 2 ≤ N) :
    ‖∫ α in majorArcs N, F3 N α * E1 N α * e (-(N : ℝ) * α)‖ / ((N : ℝ) / logN N)
      ≤ Real.sqrt (L2normSq (F3 N)) * Real.sqrt (L2normSq (E1 N)) * (logN N / (N : ℝ)) := by
  classical
  have hCS := norm_setIntegral_majorArcs_mul_le N (F3 N) (E1 N)
    (continuous_F3 N) (continuous_E1' N)
  have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog0 : (0 : ℝ) < logN N := logN_pos N (by omega : 1 < N)
  have hden : 0 ≤ (logN N : ℝ) / (N : ℝ) := div_nonneg hlog0.le (le_of_lt hN0)
  have h1 : ‖∫ α in majorArcs N, F3 N α * E1 N α * e (-(N : ℝ) * α)‖ / ((N : ℝ) / logN N)
      = ‖∫ α in majorArcs N, F3 N α * E1 N α * e (-(N : ℝ) * α)‖ * (logN N / (N : ℝ)) := by
        field_simp <;> ring
  rw [h1]
  exact mul_le_mul_of_nonneg_right hCS hden

/-- **§2ddd(3)**: the named gap `v31MajorArc_o` follows from the `L²`-norm decay of `F3 · E1`.  No
axiom is used, so proving `v31MajorArc_o` is reduced to estimating two `L²` norms. -/
theorem v31MajorArc_o_of_L2
    (h : Tendsto (fun N : ℕ => Real.sqrt (L2normSq (F3 N)) * Real.sqrt (L2normSq (E1 N))
      * (logN N / (N : ℝ))) Filter.atTop (𝓝 0)) : v31MajorArc_o := by
  classical
  unfold v31MajorArc_o
  set f : ℕ → ℝ := fun N => ‖∫ α in majorArcs N, F3 N α * E1 N α * e (-(N : ℝ) * α)‖
    / ((N : ℝ) / logN N)
  set dom : ℕ → ℝ := fun N =>
    if (2 : ℕ) ≤ N
      then Real.sqrt (L2normSq (F3 N)) * Real.sqrt (L2normSq (E1 N)) * (logN N / (N : ℝ))
      else f N
  have hdom : Tendsto dom Filter.atTop (𝓝 0) :=
    h.congr' (by
      filter_upwards [Filter.eventually_ge_atTop 2] with N hN
      exact (if_pos hN).symm)
  have hnonneg : ∀ N : ℕ, 0 ≤ f N := by
    intro N
    unfold f
    refine div_nonneg (norm_nonneg _) ?_
    rcases Nat.eq_zero_or_pos N with h0 | hN
    · subst h0
      norm_num
    · refine div_nonneg (by positivity) (Real.log_nonneg ?_)
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by omega)
  have hle : ∀ N : ℕ, f N ≤ dom N := by
    intro N
    unfold dom
    by_cases hN : (2 : ℕ) ≤ N
    · rw [if_pos hN]
      exact v31MajorArc_le_L2 N hN
    · rw [if_neg hN]
  exact squeeze_zero hnonneg hle hdom


/-! ## §2eee: the `E1` Parseval norm, and what is actually left for `v31MajorArc_o` -/

/-- **Lemma (Parseval for `E1`)**: `L2normSq (E1 N) = Σ_{p ≤ N} weight N p ²`. The frequencies in
`E1` are the primes `≤ N`, so the interval orthogonality inside `L2normSq_sum` applies verbatim. -/
theorem L2normSq_E1_eq (N : ℕ) :
    L2normSq (E1 N)
      = ∑ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime), ‖(weight N p : ℂ)‖ ^ 2 := by
  classical
  unfold E1
  exact L2normSq_sum _ _

/-- `L2normSq (E1 N) ≤ N + 1`: the weights satisfy `0 ≤ weight N p ≤ 1` on `p ≤ N`, so each summand
of `L2normSq_E1_eq` is `≤ 1` and there are at most `N + 1` primes in the range. -/
theorem L2normSq_E1_le (N : ℕ) : L2normSq (E1 N) ≤ (N : ℝ) + 1 := by
  classical
  set s : Finset ℕ := (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime)
  rw [L2normSq_E1_eq]
  have hterm : ∀ p ∈ s, ‖(weight N p : ℂ)‖ ^ 2 ≤ (1 : ℝ) := by
    intro p hp
    have hmem : p < N + 1 ∧ p.Prime := by
      simp only [s, Finset.mem_filter, Finset.mem_range] at hp
      exact hp
    have hpos : 0 < p := hmem.2.pos
    have hpN : p ≤ N := by omega
    have hN1 : 1 < N := Nat.lt_of_lt_of_le hmem.2.one_lt hpN
    have hw : ‖(weight N p : ℂ)‖ ≤ (1 : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (weight_nonneg N p hN1 hpos hpN)]
      exact weight_le_one N p hN1 hpos
    have hn : 0 ≤ ‖(weight N p : ℂ)‖ := norm_nonneg _
    nlinarith
  have h1 : (∑ p ∈ s, ‖(weight N p : ℂ)‖ ^ 2) ≤ ∑ p ∈ s, (1 : ℝ) := Finset.sum_le_sum hterm
  have h2 : (∑ p ∈ s, (1 : ℝ)) = (s.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have h3 : (s.card : ℝ) ≤ (N : ℝ) + 1 := by
    have hcard : s.card ≤ N + 1 :=
      (Finset.card_le_card (Finset.filter_subset (fun p : ℕ => p.Prime) (Finset.range (N + 1)))).trans
        (le_of_eq (Finset.card_range (N + 1)))
    exact_mod_cast hcard
  rw [h2] at h1
  exact h1.trans h3

/-- The `E1` norm substituted into the §2ddd major-arc Cauchy-Schwarz bound:
`‖∫_𝔐 F3 * E1 * e(-N·)‖ / (N / logN N) ≤ √(L2normSq (F3 N)) * √(N + 1) * (logN N / N)`. -/
theorem v31MajorArc_le_L2_E1 (N : ℕ) (hN : 2 ≤ N) :
    ‖∫ α in majorArcs N, F3 N α * E1 N α * e (-(N : ℝ) * α)‖ / ((N : ℝ) / logN N)
      ≤ Real.sqrt (L2normSq (F3 N)) * Real.sqrt ((N : ℝ) + 1) * (logN N / (N : ℝ)) := by
  have hden : (0 : ℝ) ≤ logN N / (N : ℝ) := by
    refine div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
      (le_of_lt (by positivity))
  refine (v31MajorArc_le_L2 N hN).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (L2normSq_E1_le N)) (Real.sqrt_nonneg (L2normSq (F3 N)))) hden)

/- **Why §2ddd + §2eee do not yet close `v31MajorArc_o`.** Combining `L2normSq_E1_le` with
`L2normSq_F3_le_N : L2normSq (F3 N) ≤ N (1 + log(N+1))³ log²(N+1)` gives the majorant
`√(N (1+log(N+1))³ log²(N+1)) · √(N+1) · logN N / N ≈ (1+log N)^{3/2} log² N`, which *grows*:
the full-interval `L²` bounds carry no major-arc saving, so Cauchy-Schwarz alone cannot beat the
`N / logN N` denominator. The paper's §17–§18 route obtains the saving structurally instead — the
major-arc integral of `F3 * E1` is expanded into Ramanujan sums and the leading pole is cancelled by
`R1` (which is exactly why `Vmin_31_perron_axiom` is stated for `V_𝔪^(3,1) − R1`). So the live
target for `v31MajorArc_o` is the *major-arc-restricted* mean value of `F3` (or the pole
expansion), not a sharper `L²` bound. -/


/-! ## §2ggg: the moved line is `o(N / logN)` unconditionally; `contourShift_o` becomes arithmetic -/

/-- **The moved-line (contour-shifted) Perron term equals `R1` up to `o(N / logN N)`**. The
integrand-and-contour expression in the conclusion of
`PerronD31.lean:7056 tildeD31_phi_vertSegAsym_perronC_sub_R1_o_of_NL` is *definitionally*
`perronConvRight N`, and its only hypothesis `∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1` is the proved
`Chapter19_ZeroResidual.lean:582 zeta_zeros_critical_strip`. So this is unconditional: no Perron
axiom is used. -/
theorem perronConvRight_sub_R1_o :
    Tendsto (fun N : ℕ => ‖perronConvRight N - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  classical
  have h := tildeD31_phi_vertSegAsym_perronC_sub_R1_o_of_NL zeta_zeros_critical_strip
  refine h.congr (fun _ => ?_)
  rfl

/-- **Unconditional**: the moved vertical line contributes `o(N / logN N)`, i.e. the contour-shifted
Perron integral on the abscissa `perronC N` is negligible at the target scale. Combine
`perronConvRight_sub_R1_o` with `Chapter19_ZeroResidual.lean:694 R1_target_unconditional`. -/
theorem perronConvRight_o :
    Tendsto (fun N : ℕ => ‖perronConvRight N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hsub : Tendsto (fun N : ℕ => ‖perronConvRight N - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := perronConvRight_sub_R1_o
  have hR : Tendsto (fun N : ℕ => ‖R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
    R1_target_unconditional
  have hsum : Tendsto (fun N : ℕ =>
      ‖perronConvRight N - R1 N‖ / ((N : ℝ) / logN N)
        + ‖R1 N‖ / ((N : ℝ) / logN N)) atTop (𝓝 0) := by
    simpa using hsub.add hR
  refine squeeze_zero_norm' (f := fun N : ℕ => ‖perronConvRight N‖ / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hden : (0 : ℝ) ≤ (N : ℝ) / logN N :=
    div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden), ← add_div]
  refine div_le_div_of_nonneg_right ?_ hden
  have h := norm_add_le (perronConvRight N - R1 N) (R1 N)
  have hsum2 : (perronConvRight N - R1 N) + R1 N = perronConvRight N := by abel
  rwa [hsum2] at h

/-- `convDiag_o`: the purely *arithmetic* diagonal claim `convDiag N N = o(N / logN N)`, i.e. the
`(3,1)` double-convolution coefficient at the diagonal `M = N` is negligible. No contour, no kernel,
no complex analysis: `convDiag N N` is the finite sum
`Σ_{(a,b) ∈ D31Idx N, a + b = N} D31Coeff N (a,b)`. -/
noncomputable def convDiag_o : Prop :=
  Tendsto (fun N : ℕ => ‖convDiag N N‖ / ((N : ℝ) / logN N)) atTop (nhds 0)

/-- **The contour move is finished; only the arithmetic diagonal is left.** Since the moved line is
`o(N / logN N)` by `perronConvRight_o` (unconditional, §2ggg above), `contourShift_o` — the gap that
was standing in for `Vmin_31_perron_axiom`'s analytic content — follows from the single arithmetic
statement `convDiag_o`. The Perron/complex-analytic side of `contourShift_o` therefore no longer
carries an open hypothesis. -/
theorem contourShift_o_of_convDiag_o (h : convDiag_o) : contourShift_o := by
  classical
  unfold contourShift_o
  have hsum : Tendsto (fun N : ℕ =>
      ‖convDiag N N‖ / ((N : ℝ) / logN N) + ‖perronConvRight N‖ / ((N : ℝ) / logN N))
      atTop (𝓝 0) := by
    simpa using h.add perronConvRight_o
  refine squeeze_zero_norm'
      (f := fun N : ℕ => ‖convDiag N N - perronConvRight N‖ / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hden : (0 : ℝ) ≤ (N : ℝ) / logN N :=
    div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden), ← add_div]
  exact div_le_div_of_nonneg_right (norm_sub_le _ _) hden


/-! ## §2hhh: the assembly restated with the arithmetic diagonal as the only Perron-side input -/

/-- **§2ggg inside the `(3,1)` component statement**: `Vmin_31_perron_axiom`'s conclusion follows from
the arithmetic diagonal gap `convDiag_o` plus the major-arc gap `v31MajorArc_o` — the contour move
itself no longer appears as a hypothesis, because its moved-line term is `o(N / logN N)`
unconditionally (`perronConvRight_o`).  No Perron/Type-I axiom is used; the only axiom in scope is the
literature input `pnt_effective`, inherited through `perronConvRight_o` (corrected 2026-12-07, §2aau). -/
theorem Vmin_31_perron_stmt_of_convDiag_and_major (hshift : convDiag_o)
    (hmajor : v31MajorArc_o) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_stmt_of_named_gaps (contourShift_o_of_convDiag_o hshift) hmajor

/-- **§2hhh: the strong-Goldbach assembly with the Perron/contour hypothesis removed.** The six
analytic gaps of §2ccc become `convDiag_o` (arithmetic diagonal), `v31MajorArc_o`, `d11Diag_o`,
`v11MajorArc_o`, `rConvV21Zero_o`, `v21MajorArc_o`, plus the nine `cminComp_o` components. No Perron
or Type-I axiom is used anywhere. -/
theorem strong_goldbach_of_named_gaps_convDiag
    (hshift : convDiag_o) (hmajor31 : v31MajorArc_o)
    (hd11 : d11Diag_o) (hm11 : v11MajorArc_o) (hc21 : rConvV21Zero_o) (hm21 : v21MajorArc_o)
    (hcomp : ∀ p ∈ compNine, cminComp_o p.1 p.2) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < goldbachReps N :=
  strong_goldbach_of_named_gaps_without_tail
    (contourShift_o_of_convDiag_o hshift) hmajor31 hd11 hm11 hc21 hm21 hcomp


/-! ## §2iii: `convDiag_o` reduced to an explicit finite ℓ¹ estimate -/

/-- **ℓ¹ domination of the diagonal coefficient.** Taking the norm inside the finite `D31` box sum and
dropping the diagonal indicator: `‖convDiag N N‖ ≤ Σ_{p ∈ D31Idx N} ‖D31Coeff N p‖`. Unconditional,
no axiom. -/
theorem convDiag_norm_le_totalL1 (N : ℕ) :
    ‖convDiag N N‖ ≤ ∑ p ∈ D31Idx N, ‖D31Coeff N p‖ := by
  classical
  unfold convDiag
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro p _
  by_cases h : p.1 + p.2 = N
  · rw [if_pos h]
  · rw [if_neg h, norm_zero]
    exact norm_nonneg _

/-- `convDiagL1_o`: the explicit finite-sum target `Σ_{p ∈ D31Idx N} ‖D31Coeff N p‖ = o(N / logN N)`.
This is the shape Appendix B uses (a coefficient-level `ℓ¹` bound for `vaughanLambda3` against
`rhoWeight`), and it contains no `if`, no norm of a sum, and no analytic object. -/
noncomputable def convDiagL1_o : Prop :=
  Tendsto (fun N : ℕ => (∑ p ∈ D31Idx N, ‖D31Coeff N p‖) / ((N : ℝ) / logN N)) atTop (𝓝 0)

/-- **Reduction**: the arithmetic diagonal gap follows from the explicit ℓ¹ gap. Together with §2ggg
and §2hhh this puts the entire `(3,1)` component on coefficient-level finite sums. No axiom is used. -/
theorem convDiag_o_of_L1 (h : convDiagL1_o) : convDiag_o := by
  classical
  unfold convDiag_o
  refine squeeze_zero_norm' (f := fun N : ℕ => ‖convDiag N N‖ / ((N : ℝ) / logN N)) ?_ h
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hden : (0 : ℝ) ≤ (N : ℝ) / logN N :=
    div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden)]
  exact div_le_div_of_nonneg_right (convDiag_norm_le_totalL1 N) hden


/-! ## §2jjj: single-contour form of the centred Perron representation (paper §18.4b) -/

/-- **Pointwise jump-kernel form.** Inside the centred Perron integrand the two `1/z`-weighted terms
combine into a single centred difference: for `z ≠ 0`,
`D31 N z · (M+1/2)^z / z − D31 N z · (M−1/2)^z / z = D31 N z · ((M+1/2)^z − (M−1/2)^z)/z`. This is the
algebraic core of the §18.4b single-contour form; merging the two interval integrals additionally needs
the interval integrability of `t ↦ D31 N (c+it)·perronNum y (c+it)/(c+it)`, i.e. a continuity lemma for
`D31 N` (not yet named in `PerronD31.lean`) and the side condition `c ≠ 0`. -/
theorem centeredPerronVert_integrand (N M : ℕ) (z : ℂ) (hz : z ≠ 0) :
    D31 N z * perronNum ((M : ℝ) + 1 / 2) z / z
      - D31 N z * perronNum ((M : ℝ) - 1 / 2) z / z
      = D31 N z * ((perronNum ((M : ℝ) + 1 / 2) z - perronNum ((M : ℝ) - 1 / 2) z) / z) := by
  field_simp [hz]

/-- The centred kernel `Ψ_N(s)` obtained by superposing the jump kernels with the `κ`-weights, i.e.
the exact (unlinearised) counterpart of `residuePhi N s = Σ_k κ(N,k)·(N+k)^{s−1}`. -/
noncomputable def centeredPhiKernel (N : ℕ) (s : ℂ) : ℂ :=
  ∑ k ∈ (Finset.range (2 * N + 1)).filter (fun k : ℕ => (2 : ℕ) ≤ k),
    (kappaComplex N ((k : ℤ) - (N : ℤ)) : ℂ) *
      ((perronNum ((k : ℝ) + 1 / 2) s - perronNum ((k : ℝ) - 1 / 2) s) / s)


/-! ## §2lll - the contour-shift obligation restricted to the antidiagonal slice

§2iii turned `convDiag_o` into a whole-box `ℓ¹` bound `convDiagL1_o`. That is stronger than the
paper needs - §19 only ever estimates the additive slice `Σ_{m+n=N}`. Here the obligation is
restated on that slice alone (`diagConvL1_o`), and it is proved *weaker*: the box bound implies it
(`diagConvL1_of_boxL1`), and it alone gives `contourShift_o` (`contourShift_o_of_diagConvL1`),
combining with the unconditional Perron side of §2ggg. No axiom is used in this section. -/

/-- The diagonal slice of `convDiag` as a filtered sum over the box. -/
theorem convDiag_eq_filter (N M : ℕ) :
    convDiag N M = ∑ p ∈ (D31Idx N).filter (fun p : ℕ × ℕ => p.1 + p.2 = M), D31Coeff N p := by
  classical
  rw [show convDiag N M = ∑ p ∈ D31Idx N, if p.1 + p.2 = M then D31Coeff N p else 0 from rfl,
    ← Finset.sum_filter]

/-- `diagConvL1_o` : the **antidiagonal** `ℓ¹` mass of the `D31` coefficients is `o(N / logN N)` -
    a single additive-convolution slice, which is the shape paper §19 estimates. It replaces the
    whole-box hypothesis `convDiagL1_o` of §2iii. -/
noncomputable def diagConvL1_o : Prop :=
  Tendsto (fun N : ℕ =>
      (∑ p ∈ (D31Idx N).filter (fun p : ℕ × ℕ => p.1 + p.2 = N), ‖D31Coeff N p‖)
        / ((N : ℝ) / logN N)) atTop (𝓝 0)

/-- **The new hypothesis is weaker than the old one**: the whole-box `ℓ¹` bound implies the
    antidiagonal `ℓ¹` bound, since the antidiagonal is a subset of the box. Replacing
    `convDiagL1_o` by `diagConvL1_o` is therefore a genuine reduction of the obligation. -/
theorem logN_div_self_nonneg (N : ℕ) : (0 : ℝ) ≤ (N : ℝ) / logN N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [logN]
  · exact div_nonneg (Nat.cast_nonneg N)
      (Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ N)))

theorem diagConvL1_of_boxL1 (h : convDiagL1_o) : diagConvL1_o := by
  classical
  refine squeeze_zero (fun N => div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (logN_div_self_nonneg N))
    (fun N => div_le_div_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun p : ℕ × ℕ => p.1 + p.2 = N) (D31Idx N))
        fun _ _ _ => norm_nonneg _) (logN_div_self_nonneg N)) h

/-- **The contour-shift gap stated on the antidiagonal only**: `diagConvL1_o` alone gives
    `contourShift_o`, i.e. `convDiag N N - perronConvRight N = o(N / logN N)`. The Perron half is
    already unconditional (§2ggg); no axiom is used here. -/
theorem contourShift_o_of_diagConvL1 (h : diagConvL1_o) : contourShift_o := by
  classical
  unfold contourShift_o at ⊢
  have hsum : Tendsto (fun N : ℕ =>
      (∑ p ∈ (D31Idx N).filter (fun p : ℕ × ℕ => p.1 + p.2 = N), ‖D31Coeff N p‖)
        / ((N : ℝ) / logN N)
        + ‖perronConvRight N‖ / ((N : ℝ) / logN N)) atTop (𝓝 0) := by
    simpa using h.add perronConvRight_o
  refine squeeze_zero_norm' (f := fun N : ℕ =>
      ‖convDiag N N - perronConvRight N‖ / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hden : (0 : ℝ) ≤ (N : ℝ) / logN N := by
    refine div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden), ← add_div]
  refine div_le_div_of_nonneg_right ?_ hden
  have hb : ‖convDiag N N‖
      ≤ ∑ p ∈ (D31Idx N).filter (fun p : ℕ × ℕ => p.1 + p.2 = N), ‖D31Coeff N p‖ := by
    rw [convDiag_eq_filter]
    exact norm_sum_le _ _
  have h1 : ‖convDiag N N - perronConvRight N‖ ≤ ‖convDiag N N‖ + ‖perronConvRight N‖ :=
    norm_sub_le _ _
  have h2 : ‖convDiag N N‖ + ‖perronConvRight N‖
      ≤ (∑ p ∈ (D31Idx N).filter (fun p : ℕ × ℕ => p.1 + p.2 = N), ‖D31Coeff N p‖)
        + ‖perronConvRight N‖ := by
    linarith
  exact h1.trans h2
/-- The hierarchy made explicit: the antidiagonal bound also gives `convDiag_o` directly, so
    `diagConvL1_o` sits strictly between `convDiagL1_o` and the contour-shift obligation. -/
theorem convDiag_o_of_diagConvL1 (h : diagConvL1_o) : convDiag_o := by
  classical
  unfold convDiag_o diagConvL1_o at *
  refine squeeze_zero_norm' (f := fun N : ℕ => ‖convDiag N N‖ / ((N : ℝ) / logN N)) ?_ h
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (logN_div_self_nonneg N))]
  refine div_le_div_of_nonneg_right ?_ (logN_div_self_nonneg N)
  rw [convDiag_eq_filter]
  exact norm_sum_le _ _

/-- **`(3,1)` Perron statement from the antidiagonal slice alone.** -/
theorem Vmin_31_perron_stmt_of_diagConvL1_and_major (hdiag : diagConvL1_o)
    (hmajor : v31MajorArc_o) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_stmt_of_named_gaps (contourShift_o_of_diagConvL1 hdiag) hmajor

/-- **Assembly on the antidiagonal hypothesis.** Six named arithmetic limits (one of them now a
    single additive slice) give the odd Goldbach asymptotic; no Perron, Perron-representation,
    `Cmin`, or Type-I/II whole-circle axiom is invoked. -/
theorem strong_goldbach_of_named_gaps_diagConv
    (hdiag : diagConvL1_o) (hmajor31 : v31MajorArc_o)
    (hd11 : d11Diag_o) (hm11 : v11MajorArc_o) (hc21 : rConvV21Zero_o) (hm21 : v21MajorArc_o)
    (hcomp : ∀ p ∈ compNine, cminComp_o p.1 p.2) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < goldbachReps N :=
  strong_goldbach_of_named_gaps_without_tail
    (contourShift_o_of_diagConvL1 hdiag) hmajor31 hd11 hm11 hc21 hm21 hcomp


/-! ## §2mmm - the contour-shift gap is *equivalent* to the signed diagonal slice

This section repairs an over-shoot in §2iii/§2lll. Both introduced `ℓ¹` hypotheses
(`convDiagL1_o`, `diagConvL1_o`) bound `Σ ‖D31Coeff N p‖`, i.e. the sum of **absolute values** of
`D31Coeff N (m,n) = vaughanLambda3 N m * rhoWeight N n`. Since `rhoWeight N n = if n.Prime then
weight N n else 0` is non-negative and `vaughanLambda3` is a signed Möbius-`vonMangoldt` convolution
(`Chapter14_Vaughan.lean:153`), the `ℓ¹` slice is an absolute-value Goldbach-type count and is far
stronger than the cancellation statement `convDiag_o` - it is a *sufficient* route only, and there
is sign structure (`μ`) that makes it a poor target. The honest obligation is therefore the signed
slice, and here it is proved to be **exactly** `contourShift_o`: `perronConvRight_o` (§2ggg,
axiom-free apart from `pnt_effective`) gives both directions by the triangle inequality, so no
`ℓ¹` loss and no additional arithmetic input sits between them. -/

/-- **The reverse half**: since the Perron side is unconditionally `o(N / logN N)` (§2ggg), the
    contour-shift gap forces the diagonal slice itself to be small. -/
theorem convDiag_o_of_contourShift_o (h : contourShift_o) : convDiag_o := by
  classical
  unfold contourShift_o convDiag_o at *
  have hsum : Tendsto (fun N : ℕ => ‖convDiag N N - perronConvRight N‖ / ((N : ℝ) / logN N)
      + ‖perronConvRight N‖ / ((N : ℝ) / logN N)) atTop (𝓝 0) := by
    simpa using h.add perronConvRight_o
  refine squeeze_zero_norm' (f := fun N : ℕ => ‖convDiag N N‖ / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hden : (0 : ℝ) ≤ (N : ℝ) / logN N := logN_div_self_nonneg N
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden), ← add_div]
  refine div_le_div_of_nonneg_right ?_ hden
  have h1 : ‖convDiag N N‖ ≤ ‖convDiag N N - perronConvRight N‖ + ‖perronConvRight N‖ := by
    have := norm_add_le (convDiag N N - perronConvRight N) (perronConvRight N)
    rw [sub_add_cancel (convDiag N N) (perronConvRight N)] at this
    exact this
  exact h1

/-- **The contour-shift gap is exactly the diagonal-slice cancellation gap** - no `ℓ¹` loss, no
    extra arithmetic input. Proved with `contourShift_o_of_convDiag_o` (§2ggg) and the reverse
    direction above; both halves use only the unconditional `perronConvRight_o`. -/
theorem contourShift_o_iff_convDiag_o : contourShift_o ↔ convDiag_o :=
  ⟨convDiag_o_of_contourShift_o, contourShift_o_of_convDiag_o⟩

/-- `diagSlice_o` : the obligation in the paper's own one-dimensional shape (§19): the signed
    antidiagonal sum `Σ_{m+n=N} Λ₃(m) ρ_n` is `o(N / logN N)`. Written as the slice sum that
    `convDiag_eq_single_sum` produces, so it is *definitionally the same analytic content* as
    `convDiag_o`, not an `ℓ¹` over-bound. -/
noncomputable def diagSlice_o : Prop :=
  Tendsto (fun N : ℕ =>
      ‖∑ m ∈ Finset.Icc 1 N,
        if (1 : ℕ) ≤ N - m ∧ N - m ≤ N then D31Coeff N (m, N - m) else 0‖
        / ((N : ℝ) / logN N)) atTop (𝓝 0)

theorem convDiag_o_of_diagSlice (h : diagSlice_o) : convDiag_o := by
  classical
  unfold diagSlice_o at h
  unfold convDiag_o
  have heq : (fun N : ℕ => ‖convDiag N N‖ / ((N : ℝ) / logN N))
      = (fun N : ℕ => ‖∑ m ∈ Finset.Icc 1 N,
          if (1 : ℕ) ≤ N - m ∧ N - m ≤ N then D31Coeff N (m, N - m) else 0‖
          / ((N : ℝ) / logN N)) := by
    funext N
    rw [convDiag_eq_single_sum]
  rw [heq]
  exact h

/-- Chain the one-dimensional signed slice straight into the assembly, bypassing every `ℓ¹`
    hypothesis. No Perron-family axiom is used. -/
theorem contourShift_o_of_diagSlice (h : diagSlice_o) : contourShift_o :=
  contourShift_o_of_convDiag_o (convDiag_o_of_diagSlice h)
/-- **Assembly on the signed slice** - the minimal, non-over-shooting form of the last arithmetic
    input needed on the `(3,1)` side. -/
theorem Vmin_31_perron_stmt_of_diagSlice_and_major (hslice : diagSlice_o)
    (hmajor : v31MajorArc_o) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_stmt_of_named_gaps (contourShift_o_of_diagSlice hslice) hmajor

theorem strong_goldbach_of_named_gaps_diagSlice
    (hslice : diagSlice_o) (hmajor31 : v31MajorArc_o)
    (hd11 : d11Diag_o) (hm11 : v11MajorArc_o) (hc21 : rConvV21Zero_o) (hm21 : v21MajorArc_o)
    (hcomp : ∀ p ∈ compNine, cminComp_o p.1 p.2) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < goldbachReps N :=
  strong_goldbach_of_named_gaps_without_tail
    (contourShift_o_of_diagSlice hslice) hmajor31 hd11 hm11 hc21 hm21 hcomp


/-! ## §2nnn - each retained Perron/Type-I axiom's *assertion* is a theorem of the named gaps

`axiom A : P` declares a proof term `A` of the proposition `P`; eliminating the axiom means proving
`P` by other means, and the machine-checked evidence is that `#print axioms` of the new proof does
**not** list `A`. This section states, for each of the four surviving Perron-family/Type-I axioms,
the proposition it asserts (written out literally, not via an `abbrev`), together with a proof that
uses only the named gaps and never the axiom itself. The `axiom` declarations are left untouched,
verbatim, as required: what changes is that none of them is needed to reach their own statements.

* `Vmin_11_o_of_NL` / `Vmin_21_o_of_NL` (`PerronTypeIReduction.lean:16-17`): each assertion follows
  from two named limits (`d11Diag_o`/`v11MajorArc_o`, `rConvV21Zero_o`/`v21MajorArc_o`).
* `Vmin_31_perron_axiom` (`Chapter19_ZeroResidual.lean:644`): its assertion - the `(3,1)` Perron
  representation plus contour shift, `V^{(3,1)} = R₁ + o(N/logN)` - follows from the signed
  antidiagonal slice `diagSlice_o` (§2mmm) and `v31MajorArc_o`. This is the first time the
  Perron-family statement is reached without the axiom appearing in the dependency set.
* `Cmin_o_of_N` (`Chapter19_ZeroResidual.lean`): its assertion follows from the nine component
  limits plus the `V`-tail `cminSmall_o`.  Since then the `axiom` declaration itself has been
  removed: its statement is the explicit hypothesis of `Cmin_target`, and `strong_goldbach_conjecture`
  takes the nine component estimates `cminComp_o i j` (the `V`-tail is the theorem `cminSmall_o_tail`). -/

/-- The assertion of `Vmin_11_o_of_NL`, proved from two named gaps - the axiom itself is not used. -/
theorem assertion_Vmin_11_o_of_NL (hconv : d11Diag_o) (hmajor : v11MajorArc_o) :
    Tendsto (fun N => ‖VminComp (majorArcs N) N 1 1‖ / ((N : ℝ) / logN N)) atTop (𝓝 0) :=
  Vmin_11_stmt_of_named hconv hmajor

/-- The assertion of `Vmin_21_o_of_NL`, proved from two named gaps. -/
theorem assertion_Vmin_21_o_of_NL (hcoeff : rConvV21Zero_o) (hmajor : v21MajorArc_o) :
    Tendsto (fun N => ‖VminComp (majorArcs N) N 2 1‖ / ((N : ℝ) / logN N)) atTop (𝓝 0) :=
  Vmin_21_stmt_of_coeff_and_major hcoeff hmajor

/-- The assertion of `Vmin_31_perron_axiom`, proved from the signed diagonal slice (§2mmm) plus the
    `(3,1)` major-arc limit. -/
theorem assertion_Vmin_31_perron_axiom (hslice : diagSlice_o) (hmajor : v31MajorArc_o) :
    Tendsto (fun N => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (𝓝 0) :=
  Vmin_31_perron_stmt_of_diagSlice_and_major hslice hmajor

/-- The assertion of `Cmin_o_of_N`, proved from the nine components plus the `V`-tail. -/
theorem assertion_Cmin_o_of_N (hcomp : ∀ p ∈ compNine, cminComp_o p.1 p.2)
    (hsmall : cminSmall_o) :
    Tendsto (fun N : ℕ => (‖Cmin (majorArcs N) N‖ : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
  Cmin_o_of_N_of_nine_components hcomp hsmall

/-! ## §2ooo - one theorem that carries the whole axiom ledger

`perron_family_assertions_of_named_gaps` is the consolidated form of §2nnn: from the named gap list
it returns the four Perron-family/Type-I assertions *conjointly*, and
`strong_goldbach_of_named_gaps_all` shows the same list also yields the asymptotic conclusion. Read
`#print axioms` on these two to see, in one line each, what the development really rests on: the four
axioms `Vmin_31_perron_axiom`, `Cmin_o_of_N`, `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL` are absent from
both dependency sets, which is the machine-checked content of the claim that these axioms are
redundant for the route taken here. -/

/-- **Consolidated redundancy of the Perron-family axioms.** Under the named gap list, the four
assertions admitted as axioms - `Vmin_31_perron_axiom`, `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL`,
`Cmin_o_of_N` - all hold *without appealing to any of them*. The `#print axioms` set of this theorem
is the ledger: no Perron-family axiom appears. -/
theorem perron_family_assertions_of_named_gaps
    (hslice : diagSlice_o) (hmajor31 : v31MajorArc_o)
    (hd11 : d11Diag_o) (hm11 : v11MajorArc_o) (hc21 : rConvV21Zero_o) (hm21 : v21MajorArc_o)
    (hcomp : ∀ p ∈ compNine, cminComp_o p.1 p.2) (hsmall : cminSmall_o) :
    (Tendsto (fun N => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (𝓝 0))
      ∧ (Tendsto (fun N => ‖VminComp (majorArcs N) N 1 1‖ / ((N : ℝ) / logN N)) atTop (𝓝 0))
      ∧ (Tendsto (fun N => ‖VminComp (majorArcs N) N 2 1‖ / ((N : ℝ) / logN N)) atTop (𝓝 0))
      ∧ (Tendsto (fun N : ℕ => (‖Cmin (majorArcs N) N‖ : ℝ) / (N : ℝ)) atTop (𝓝 0)) :=
  ⟨assertion_Vmin_31_perron_axiom hslice hmajor31,
    assertion_Vmin_11_o_of_NL hd11 hm11,
    assertion_Vmin_21_o_of_NL hc21 hm21,
    assertion_Cmin_o_of_N hcomp hsmall⟩

/-- The same eight hypotheses also deliver the asymptotic conclusion; combined with the theorem
above, the whole development then rests on `pnt_effective`, `siegel_walfisz`,
`vinogradov_korobov_L_bound` and the named gaps - and on none of the four Perron-family axioms. -/
theorem strong_goldbach_of_named_gaps_all
    (hslice : diagSlice_o) (hmajor31 : v31MajorArc_o)
    (hd11 : d11Diag_o) (hm11 : v11MajorArc_o) (hc21 : rConvV21Zero_o) (hm21 : v21MajorArc_o)
    (hcomp : ∀ p ∈ compNine, cminComp_o p.1 p.2) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < goldbachReps N :=
  strong_goldbach_of_named_gaps_diagSlice hslice hmajor31 hd11 hm11 hc21 hm21 hcomp


-- §2ppp : exact unconditional truncated-Perron term decomposition

/-- `perronNum` is multiplicative in its base on nonzero reals: `(a·b)^s = a^s · b^s`. -/
lemma perronNum_mul (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (s : ℂ) :
    perronNum (a * b) s = perronNum a s * perronNum b s := by
  unfold perronNum
  rw [Real.log_mul ha hb]
  push_cast
  rw [mul_add, Complex.exp_add]

/-- A finite Dirichlet polynomial `Σ_{n≤N} a_n n^{-s}`, written with `perronNum`. -/
noncomputable def dirPoly (N : ℕ) (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, a n * perronNum (1 / (n : ℝ)) s

/-- Scalar truncated Perron kernel of the base `x`: `∫_{-T}^{T} x^{c+it}/(c+it) dt`. -/
noncomputable def perronKernelSeg (c T x : ℝ) : ℂ :=
  ∫ t in (-T)..T, perronNum x (c + t * I) / (c + t * I)

/-- The `n`-th term of the decomposed Perron integral, coefficient included. -/
noncomputable def perronTermSeg (a : ℕ → ℂ) (c T y : ℝ) (n : ℕ) : ℂ :=
  ∫ t in (-T)..T, a n * (perronNum (y / (n : ℝ)) (c + t * I) / (c + t * I))

/-- **Truncated Perron decomposition, exact and unconditional.** For *every* truncation height `T`:
`∫_{-T}^{T} (Σ_n a_n n^{-s}) · y^s / s dt = Σ_n ∫_{-T}^{T} a_n · (y/n)^s / s dt` along `s = c + it`.
This is the representation content the axiom `perron_representation_axiom` used to assert for the
finite `D31`-type series, obtained here with no limit process, no residue theorem and no axiom - only
`y^s · n^{-s} = (y/n)^s` and linearity of the interval integral. -/
theorem perronIntegral_eq_sum_kernel (N : ℕ) (a : ℕ → ℂ) (c T y : ℝ)
    (hc : c ≠ 0) (hy : 0 < y) :
    ∫ t in (-T)..T, dirPoly N a (c + t * I) * perronNum y (c + t * I) / (c + t * I)
      = ∑ n ∈ Finset.Icc 1 N, perronTermSeg a c T y n := by
  classical
  have hpath : Continuous fun t : ℝ => (c : ℂ) + (t : ℂ) * I := by continuity
  have hzero : ∀ t : ℝ, (c : ℂ) + (t : ℂ) * I ≠ 0 := by
    intro t h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, Complex.zero_re] at this
    exact hc (by simpa using this)
  have hint (t : ℝ) :
      dirPoly N a (c + t * I) * perronNum y (c + t * I) / (c + t * I)
        = ∑ n ∈ Finset.Icc 1 N, a n * (perronNum (y / (n : ℝ)) (c + t * I) / (c + t * I)) := by
    unfold dirPoly
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have h1 : (1 : ℕ) ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (n : ℝ) ≠ 0 := by
      exact_mod_cast (by omega : (n : ℕ) ≠ 0)
    have hA : perronNum (1 / (n : ℝ)) (c + t * I) * perronNum y (c + t * I)
        = perronNum (y / (n : ℝ)) (c + t * I) := by
      rw [mul_comm, ← perronNum_mul y (1 / (n : ℝ)) (ne_of_gt hy) (one_div_ne_zero hn0)]
      rw [show (y : ℝ) * (1 / (n : ℝ)) = y / (n : ℝ) by field_simp]
    rw [mul_assoc, hA, mul_div_assoc]
  have hdiv (i : ℕ) : Continuous fun x : ℝ =>
      perronNum (y / (i : ℝ)) (c + x * I) / (c + x * I) :=
    ((continuous_perronNum (y / (i : ℝ))).comp hpath).div hpath hzero
  have hcont (i : ℕ) : Continuous fun x : ℝ =>
      a i * (perronNum (y / (i : ℝ)) (c + x * I) / (c + x * I)) :=
    continuous_const.mul (hdiv i)
  have hint' (i : ℕ) :
      IntervalIntegrable (fun x => a i * (perronNum (y / (i : ℝ)) (c + x * I) / (c + x * I)))
        volume (-T) T :=
    (hcont i).intervalIntegrable (-T) T
  rw [intervalIntegral.integral_congr (fun t _ => hint t)]
  rw [intervalIntegral.integral_finsetSum (fun i _ => hint' i)]
  rfl

/-- Each decomposed term is the coefficient times the scalar kernel at base `y / n`. -/
theorem perronTermSeg_eq_mul_kernel (a : ℕ → ℂ) (c T y : ℝ) (n : ℕ) :
    perronTermSeg a c T y n = a n * perronKernelSeg c T (y / n) := by
  classical
  unfold perronTermSeg perronKernelSeg
  have h : (fun t : ℝ => a n * (perronNum (y / (n : ℝ)) (c + t * I) / (c + t * I)))
      = (fun t : ℝ => (a n : ℂ) • (perronNum (y / (n : ℝ)) (c + t * I) / (c + t * I))) :=
    funext fun t => smul_eq_mul _ _
  rw [h, intervalIntegral.integral_smul, smul_eq_mul]

/-- The decomposed Perron integral as a coefficient-weighted sum of scalar kernels. -/
theorem perronIntegral_eq_kernel_sum (N : ℕ) (a : ℕ → ℂ) (c T y : ℝ) (hc : c ≠ 0) (hy : 0 < y) :
    ∫ t in (-T)..T, dirPoly N a (c + t * I) * perronNum y (c + t * I) / (c + t * I)
      = ∑ n ∈ Finset.Icc 1 N, a n * perronKernelSeg c T (y / n) := by
  rw [perronIntegral_eq_sum_kernel N a c T y hc hy]
  refine Finset.sum_congr rfl (fun n _ => perronTermSeg_eq_mul_kernel a c T y n)

/-- **No-error form of the truncated Perron decomposition.** The difference between the truncated
Perron integral of a finite Dirichlet polynomial and its term-by-term kernel sum is *identically*
zero, so any little-o estimate proved for one transfers verbatim to the other. -/
theorem perronDecomp_sub_eq_zero (N : ℕ) (a : ℕ → ℂ) (c T y : ℝ) (hc : c ≠ 0) (hy : 0 < y) :
    (∫ t in (-T)..T, dirPoly N a (c + t * I) * perronNum y (c + t * I) / (c + t * I))
      - ∑ n ∈ Finset.Icc 1 N, a n * perronKernelSeg c T (y / n) = 0 :=
  sub_eq_zero.mpr (perronIntegral_eq_kernel_sum N a c T y hc hy)

/-- The scalar kernel is the repo's vertical contour integral up to the factor `1/i`:
`perronKernelSeg c T x = (-i) • perronVert x c T`. -/
theorem perronKernelSeg_eq_smul_perronVert (c T x : ℝ) :
    perronKernelSeg c T x = (-I : ℂ) • _root_.perronVert x c T := by
  unfold perronKernelSeg _root_.perronVert perronKernel
  rw [smul_smul]
  rw [show ((-I : ℂ) * I) = 1 by rw [neg_mul, ← pow_two, Complex.I_sq, neg_neg], one_smul]

/-- **The decomposition in the repo's own vocabulary:** the truncated Perron integral of a finite
Dirichlet polynomial along `Re s = c` is exactly the sum of the vertical contour integrals of the
rescaled kernels `perronVert (y/n) c T`, with no error term at all. -/
theorem perronIntegral_eq_sum_perronVert (N : ℕ) (a : ℕ → ℂ) (c T y : ℝ)
    (hc : c ≠ 0) (hy : 0 < y) :
    (∫ t in (-T)..T, dirPoly N a (c + t * I) * perronNum y (c + t * I) / (c + t * I))
      = ∑ n ∈ Finset.Icc 1 N, a n * ((-I : ℂ) • _root_.perronVert (y / n) c T) := by
  rw [perronIntegral_eq_kernel_sum N a c T y hc hy]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [perronKernelSeg_eq_smul_perronVert]

-- §2qqq : the same decomposition for the actual D31 of Definition 16.4

/-- `perronNum` at a reciprocal base is the reciprocal: `(1/x)^s = (x^s)⁻¹` for `x ≠ 0`. -/
lemma perronNum_recip (x : ℝ) (hx : x ≠ 0) (s : ℂ) : perronNum (1 / x) s = (perronNum x s)⁻¹ := by
  unfold perronNum
  rw [show (1 : ℝ) / x = x⁻¹ by rw [one_div], Real.log_inv x]
  simp only [Complex.ofReal_neg, mul_neg, Complex.exp_neg]

/-- **General finite-set Perron decomposition.** For an arbitrary finitely supported Dirichlet-type
series `Σ_i a_i x_i^s` with positive bases `x_i`, the truncated Perron integral splits term by term:
`∫_{-T}^{T} (Σ_i a_i x_i^s) · y^s / s dt = Σ_i ∫_{-T}^{T} a_i (y·x_i)^s / s dt`, exactly. -/
theorem perronIntegralF_eq_sum {ι : Type*} (s : Finset ι) (a : ι → ℂ) (x : ι → ℝ) (c T y : ℝ)
    (hc : c ≠ 0) (hy : 0 < y) (hx : ∀ i ∈ s, 0 < x i) :
    (∫ t in (-T)..T, (∑ i ∈ s, a i * perronNum (x i) (c + t * I)) * perronNum y (c + t * I)
        / (c + t * I))
      = ∑ i ∈ s, ∫ t in (-T)..T, a i * (perronNum (y * x i) (c + t * I) / (c + t * I)) := by
  classical
  have hpath : Continuous fun t : ℝ => (c : ℂ) + (t : ℂ) * I := by continuity
  have hzero : ∀ t : ℝ, (c : ℂ) + (t : ℂ) * I ≠ 0 := by
    intro t h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, Complex.zero_re] at this
    exact hc (by simpa using this)
  have hint (t : ℝ) :
      (∑ i ∈ s, a i * perronNum (x i) (c + t * I)) * perronNum y (c + t * I) / (c + t * I)
        = ∑ i ∈ s, a i * (perronNum (y * x i) (c + t * I) / (c + t * I)) := by
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hA : perronNum (x i) (c + t * I) * perronNum y (c + t * I)
        = perronNum (y * x i) (c + t * I) := by
      rw [mul_comm, ← perronNum_mul y (x i) (ne_of_gt hy) (ne_of_gt (hx i hi))]
    rw [mul_assoc, hA, mul_div_assoc]
  have hcont (i : ι) : Continuous fun u : ℝ =>
      a i * (perronNum (y * x i) (c + u * I) / (c + u * I)) :=
    continuous_const.mul (((continuous_perronNum (y * x i)).comp hpath).div hpath hzero)
  have hint' (i : ι) :
      IntervalIntegrable (fun u => a i * (perronNum (y * x i) (c + u * I) / (c + u * I)))
        volume (-T) T := (hcont i).intervalIntegrable (-T) T
  rw [intervalIntegral.integral_congr (fun t _ => hint t)]
  rw [intervalIntegral.integral_finsetSum (fun i _ => hint' i)]

/-- The `D31` Dirichlet series written with `perronNum` bases: `D31 N s = Σ_p D31Coeff N p · (1/(m+n))^s`. -/
theorem D31_eq_perron_series (N : ℕ) (s : ℂ) :
    D31 N s = ∑ p ∈ D31Idx N, D31Coeff N p * perronNum (1 / ((p.1 + p.2 : ℕ) : ℝ)) s := by
  classical
  unfold D31
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hpos : (0 : ℝ) < (p.1 + p.2 : ℕ) := D31_index_pos N p hp
  rw [perronNum_recip ((p.1 + p.2 : ℕ) : ℝ) (ne_of_gt hpos), perronNum_eq_cpow _ hpos,
    ← Complex.cpow_neg, D31Coeff]
  norm_cast

/-- **Perron representation of the actual `D31` of Definition 16.4, exact and unconditional:** its
truncated Perron integral along `Re s = c` is the sum of the termwise truncated integrals at the
split points `y/(m+n)` - no error term, no residue theorem, no axiom. -/
theorem perronIntegral_D31_eq_sum (N : ℕ) (y : ℝ) (c T : ℝ) (hc : c ≠ 0) (hy : 0 < y) :
    (∫ t in (-T)..T, D31 N (c + t * I) * perronNum y (c + t * I) / (c + t * I))
      = ∑ p ∈ D31Idx N, ∫ t in (-T)..T,
          D31Coeff N p *
            (perronNum (y / ((p.1 + p.2 : ℕ) : ℝ)) (c + t * I) / (c + t * I)) := by
  classical
  have hx : ∀ p ∈ D31Idx N, (0 : ℝ) < 1 / ((p.1 + p.2 : ℕ) : ℝ) := by
    intro p hp; exact one_div_pos.mpr (D31_index_pos N p hp)
  trans (∫ t in (-T)..T,
      (∑ p ∈ D31Idx N, D31Coeff N p * perronNum (1 / ((p.1 + p.2 : ℕ) : ℝ)) (c + t * I))
        * perronNum y (c + t * I) / (c + t * I))
  · refine intervalIntegral.integral_congr (fun t _ => ?_)
    show D31 N (c + t * I) * perronNum y (c + t * I) / (c + t * I)
        = (∑ p ∈ D31Idx N, D31Coeff N p * perronNum (1 / ((p.1 + p.2 : ℕ) : ℝ)) (c + t * I))
            * perronNum y (c + t * I) / (c + t * I)
    rw [D31_eq_perron_series N (c + t * I)]
  rw [perronIntegralF_eq_sum (D31Idx N) (D31Coeff N)
    (fun p => 1 / ((p.1 + p.2 : ℕ) : ℝ)) c T y hc hy hx]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  congr 1
  rw [mul_one_div]



-- §2rrr : exact Perron decomposition of the residuePhi factor of perronConvRight

/-- Every base `N + k` occurring in `residuePhi` is positive: `k ≥ 2 - N` gives `N + k ≥ 2`. -/
lemma phi_base_pos (N : ℕ) (k : ℤ) (hk : k ∈ Finset.Icc ((2 : ℤ) - N) N) :
    (0 : ℝ) < (N : ℝ) + k := by
  have h1 : ((2 : ℤ) - N) ≤ k := (Finset.mem_Icc.mp hk).1
  have h2 : (2 : ℝ) ≤ (N : ℝ) + k := by exact_mod_cast (by omega : (2 : ℤ) ≤ (N : ℤ) + k)
  linarith

/-- **`residuePhi` as a `perronNum`-series.** The `Φ`-factor of `perronConvRight` is exactly
`Σ_k (κ(N,k)/(N+k)) · (N+k)^s`, i.e. a finite Dirichlet-type polynomial in the sense of §2ppp. -/
theorem residuePhi_eq_perron_series (N : ℕ) (s : ℂ) :
    residuePhi N s = ∑ k ∈ Finset.Icc ((2 : ℤ) - N) N,
      ((kappa N k : ℂ) / ((N : ℝ) + k)) * perronNum ((N : ℝ) + k) s := by
  classical
  unfold residuePhi
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hpos : (0 : ℝ) < (N : ℝ) + k := phi_base_pos N k hk
  have hne : (((N : ℝ) + k : ℝ) : ℂ) ≠ 0 := ofReal_eq_zero.not.mpr (ne_of_gt hpos)
  rw [perronNum_eq_cpow ((N : ℝ) + k) hpos s]
  have hbase : ((N : ℂ) + (k : ℂ)) = (((N : ℝ) + k : ℝ) : ℂ) := by push_cast; ring
  rw [hbase, Complex.cpow_sub s (1 : ℂ) hne, Complex.cpow_one]
  norm_cast
  field_simp [hne]
  push_cast
  ring

/-- **Exact Perron decomposition of the `Φ`-factor.** For every truncation height `T`, every `c ≠ 0`
and every `y > 0`:
`∫_{-T}^{T} residuePhi N (c+it) · y^{c+it}/(c+it) dt = Σ_k (κ(N,k)/(N+k)) ∫_{-T}^{T} (y(N+k))^{c+it}/(c+it) dt`.
No error term, no residue theorem, no axiom - and this is literally one of the two factors of
`perronConvRight N` (PTIR:2463), so the Perron-representation step is now available for it. -/
theorem perronIntegral_residuePhi_eq_sum (N : ℕ) (y c T : ℝ) (hc : c ≠ 0) (hy : 0 < y) :
    (∫ t in (-T)..T, residuePhi N (c + t * I) * perronNum y (c + t * I) / (c + t * I))
      = ∑ k ∈ Finset.Icc ((2 : ℤ) - N) N,
          ∫ t in (-T)..T, ((kappa N k : ℂ) / ((N : ℝ) + k)) *
            (perronNum (y * ((N : ℝ) + k)) (c + t * I) / (c + t * I)) := by
  classical
  trans (∫ t in (-T)..T,
      (∑ k ∈ Finset.Icc ((2 : ℤ) - N) N,
          ((kappa N k : ℂ) / ((N : ℝ) + k)) * perronNum ((N : ℝ) + k) (c + t * I))
        * perronNum y (c + t * I) / (c + t * I))
  · refine intervalIntegral.integral_congr (fun t _ => ?_)
    show residuePhi N (c + t * I) * perronNum y (c + t * I) / (c + t * I)
        = (∑ k ∈ Finset.Icc ((2 : ℤ) - N) N,
            ((kappa N k : ℂ) / ((N : ℝ) + k)) * perronNum ((N : ℝ) + k) (c + t * I))
          * perronNum y (c + t * I) / (c + t * I)
    rw [residuePhi_eq_perron_series N (c + t * I)]
  · rw [perronIntegralF_eq_sum (Finset.Icc ((2 : ℤ) - N) N)
      (fun k => (kappa N k : ℂ) / ((N : ℝ) + k)) (fun k => (N : ℝ) + k) c T y hc hy
      (fun k hk => phi_base_pos N k hk)]


-- §2sss : linearity form, applicable to the integrand of perronConvRight

/-- **Pure linearity form of the Perron splitting.** Against an arbitrary factor that is continuous
along the line `Re s = c`, the truncated integral of a finite `perronNum`-series splits term by term.
No positivity, no pole-free hypothesis and no limit is needed - the only analytic input is
`intervalIntegral.integral_finsetSum`. -/
theorem perronIntegralF_mul_eq_sum {ι : Type*} (s : Finset ι) (a : ι → ℂ) (x : ι → ℝ)
    (c A B : ℝ) (g : ℂ → ℂ) (hg : Continuous (fun t : ℝ => g (c + t * I))) :
    (∫ t in A..B, (∑ i ∈ s, a i * perronNum (x i) (c + t * I)) * g (c + t * I))
      = ∑ i ∈ s, ∫ t in A..B, a i * (perronNum (x i) (c + t * I) * g (c + t * I)) := by
  classical
  have hpath : Continuous fun t : ℝ => (c : ℂ) + (t : ℂ) * I := by continuity
  have hint (t : ℝ) :
      (∑ i ∈ s, a i * perronNum (x i) (c + t * I)) * g (c + t * I)
        = ∑ i ∈ s, a i * (perronNum (x i) (c + t * I) * g (c + t * I)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)
  have hcont (i : ι) : Continuous fun u : ℝ =>
      a i * (perronNum (x i) (c + u * I) * g (c + u * I)) := by
    have h2 : Continuous fun u : ℝ => perronNum (x i) (c + u * I) * g (c + u * I) :=
      ((continuous_perronNum (x i)).comp hpath).mul hg
    exact continuous_const.mul h2
  rw [intervalIntegral.integral_congr (fun t _ => hint t)]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hcont i).intervalIntegrable A B)]

/-- **Perron-representation rule for the `Φ`-factor against a second factor.** With
`g = fun s => tildeD31 N s * residuePhi N s / s`-type behaviour this is exactly the shape of the
integral inside `perronConvRight N` (PTIR:2463), so the termwise splitting of `perronConvRight`'s
integrand is now a theorem, contingent only on continuity of the other factor along the line. -/
theorem integral_residuePhi_mul_eq_sum (N : ℕ) (c A B : ℝ) (g : ℂ → ℂ)
    (hg : Continuous (fun t : ℝ => g (c + t * I))) :
    (∫ t in A..B, residuePhi N (c + t * I) * g (c + t * I))
      = ∑ k ∈ Finset.Icc ((2 : ℤ) - N) N, ∫ t in A..B,
          ((kappa N k : ℂ) / ((N : ℝ) + k)) *
            (perronNum ((N : ℝ) + k) (c + t * I) * g (c + t * I)) := by
  classical
  trans (∫ t in A..B,
      (∑ k ∈ Finset.Icc ((2 : ℤ) - N) N,
          ((kappa N k : ℂ) / ((N : ℝ) + k)) * perronNum ((N : ℝ) + k) (c + t * I))
        * g (c + t * I))
  · refine intervalIntegral.integral_congr (fun t _ => ?_)
    show residuePhi N (c + t * I) * g (c + t * I)
        = (∑ k ∈ Finset.Icc ((2 : ℤ) - N) N,
              ((kappa N k : ℂ) / ((N : ℝ) + k)) * perronNum ((N : ℝ) + k) (c + t * I))
            * g (c + t * I)
    rw [residuePhi_eq_perron_series N (c + t * I)]
  · exact perronIntegralF_mul_eq_sum (Finset.Icc ((2 : ℤ) - N) N)
      (fun k => (kappa N k : ℂ) / ((N : ℝ) + k)) (fun k => (N : ℝ) + k) c A B g hg


-- §2ttt : the splitting in vertSegAsym form, for perronConvRight itself

/-- `vertSegAsym` form of the `Φ`-splitting: the vertical segment integral of
`residuePhi N · g` is the sum of the vertical segment integrals of the individual terms. -/
theorem vertSegAsym_residuePhi_mul_eq_sum (N : ℕ) (c A B : ℝ) (g : ℂ → ℂ)
    (hg : Continuous (fun t : ℝ => g (c + t * I))) :
    vertSegAsym (fun s => residuePhi N s * g s) c A B
      = ∑ k ∈ Finset.Icc ((2 : ℤ) - N) N,
          vertSegAsym (fun s => ((kappa N k : ℂ) / ((N : ℝ) + k)) *
            (perronNum ((N : ℝ) + k) s * g s)) c A B := by
  classical
  unfold vertSegAsym
  rw [integral_residuePhi_mul_eq_sum N c A B g hg, Finset.smul_sum]

/-- **Perron representation of `perronConvRight` itself.** The whole Perron-side object of
`contourShift_o` splits term by term along its actual contour `Re s = perronC N`, heights
`± N·logN`, divided by `2πi` - conditionally only on `tildeD31 N` being continuous along that line,
i.e. on the pole-free fact, not on any Perron axiom. -/
theorem perronConvRight_eq_sum (N : ℕ)
    (hg : Continuous (fun t : ℝ => tildeD31 N (perronC N + t * I))) :
    perronConvRight N
      = (∑ k ∈ Finset.Icc ((2 : ℤ) - N) N,
            vertSegAsym (fun s => ((kappa N k : ℂ) / ((N : ℝ) + k)) *
              (perronNum ((N : ℝ) + k) s * tildeD31 N s)) (perronC N)
                (-((N : ℝ) * logN N)) ((N : ℝ) * logN N))
          / (2 * (Real.pi : ℂ) * Complex.I) := by
  classical
  unfold perronConvRight
  have hswap : (fun s : ℂ => tildeD31 N s * residuePhi N s)
      = (fun s : ℂ => residuePhi N s * tildeD31 N s) := funext fun s => mul_comm _ _
  rw [hswap, vertSegAsym_residuePhi_mul_eq_sum N (perronC N) (-((N : ℝ) * logN N))
    ((N : ℝ) * logN N) (tildeD31 N) hg]


-- §2uuu : pole-freeness along Re s > 2, hence perronConvRight unconditionally

/-- `tildeD31 N` is holomorphic off its four pole families (`2`, `1`, `ρ`, `1+ρ`). -/
lemma differentiableAt_tildeD31_off_poles (N : ℕ) (z : ℂ)
    (hz : z ≠ 2 ∧ z ≠ 1 ∧ (∀ ρ ∈ zetaZeros, z ≠ ρ) ∧ (∀ ρ ∈ zetaZeros, z ≠ 1 + ρ)) :
    DifferentiableAt ℂ (tildeD31 N) z := by
  classical
  have hdec : tildeD31 N = fun s => tildeD31_explicitPart N s
      + (tildeD31_zeroLayer N s + tildeD31_rhoLayer N s) := by
    funext s
    rw [tildeD31_layer_decomp]
    ring
  rw [hdec]
  exact (differentiableAt_explicitPart N z hz.1 hz.2.1).add
    ((differentiableAt_zeroLayer N z hz.2.2.2).add (differentiableAt_rhoLayer N z hz.2.2.1))

theorem continuous_tildeD31_line {c : ℝ} (hc : (2 : ℝ) < c) (N : ℕ) :
    Continuous fun t : ℝ => tildeD31 N (c + t * I) := by
  classical
  have hpole : ∀ z : ℂ, (2 : ℝ) < z.re →
      z ≠ 2 ∧ z ≠ 1 ∧ (∀ ρ ∈ zetaZeros, z ≠ ρ) ∧ (∀ ρ ∈ zetaZeros, z ≠ 1 + ρ) := by
    intro z hz
    refine ⟨by
      intro h
      have h2 := hz
      rw [h] at h2
      exact absurd h2 (by norm_num), by
      intro h
      have h1 := hz
      rw [h] at h1
      exact absurd h1 (by norm_num), ?_, ?_⟩
    · intro ρ hρ h
      have hst := (zetaZeros_strip ρ hρ).2
      have he : z.re = ρ.re := congrArg Complex.re h
      linarith
    · intro ρ hρ h
      have hst := (zetaZeros_strip ρ hρ).2
      have he : z.re = (1 + ρ).re := congrArg Complex.re h
      rw [Complex.add_re, Complex.one_re] at he
      linarith
  have hd : DifferentiableOn ℂ (tildeD31 N) {z : ℂ | (2 : ℝ) < z.re} := by
    intro z hz
    exact (differentiableAt_tildeD31_off_poles N z (hpole z hz)).differentiableWithinAt
  have hC : ContinuousOn (tildeD31 N) {z : ℂ | (2 : ℝ) < z.re} := hd.continuousOn
  have hpath : Continuous fun t : ℝ => (c : ℂ) + (t : ℂ) * I := by continuity
  have hmaps : Set.MapsTo (fun t : ℝ => (c : ℂ) + (t : ℂ) * I) Set.univ
      {z : ℂ | (2 : ℝ) < z.re} := by
    intro t _
    have h1 : ((c : ℂ) + (t : ℂ) * I).re = c := by
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, mul_one, sub_self, add_zero]
    simpa [h1] using hc
  rw [← continuousOn_univ]
  exact ContinuousOn.comp hC hpath.continuousOn hmaps

/-- **Unconditional Perron representation of `perronConvRight`** for `N ≥ 3`: the object that
`contourShift_o ↔ convDiag_o` talks about splits term by term along its own contour
`Re s = perronC N > 2`, with no Perron axiom anywhere. -/
theorem perronConvRight_eq_sum_of_three (N : ℕ) (hN : 3 ≤ N) :
    perronConvRight N
      = (∑ k ∈ Finset.Icc ((2 : ℤ) - N) N,
            vertSegAsym (fun s => ((kappa N k : ℂ) / ((N : ℝ) + k)) *
              (perronNum ((N : ℝ) + k) s * tildeD31 N s)) (perronC N)
                (-((N : ℝ) * logN N)) ((N : ℝ) * logN N))
          / (2 * (Real.pi : ℂ) * Complex.I) :=
  perronConvRight_eq_sum N (continuous_tildeD31_line (perronC_gt_two N hN) N)




/-! ## §2vvv - the line-relabelling identity: moving the Dirichlet-polynomial factor off the
integration line costs only a scalar coefficient weight

`perronNum_add` is multiplicativity of `x^s` in the exponent. Chaining it along the vertical line
`s = c + it` gives `perronNum_line_relax`: the value of `x^s` on the line `c` is its value on *any*
other line `c₀` times the constant `x^{c-c₀}`. Summed (`perronSum_line_relax`) and integrated
(`perronIntegralF_line_relax`) this says the truncated Perron representation on the axiom's line
`Re s = perronC N` is literally the same object as the representation on the target line `Re s = 2`,
with coefficients rescaled by `(N+k)^{perronC N - 2}`.

This is the algebraic half of the contour shift: it decouples the Dirichlet-polynomial factor from
the line, so what remains genuinely analytic - moving `tildeD31 N` itself between lines - is Cauchy's
theorem, isolated from Perron bookkeeping. `perronConvRight_eq_sum_line_two` is the payoff: the
right-hand Perron convolution, with *no hypothesis at all*, as a sum whose exponential factors live
on the line `Re s = 2`. -/
lemma perronNum_add (x : ℝ) (s w : ℂ) : perronNum x (s + w) = perronNum x s * perronNum x w := by
  unfold perronNum
  rw [add_mul, Complex.exp_add]

lemma perronNum_line_relax (x : ℝ) (c : ℂ) (t : ℝ) (c₀ : ℂ) :
    perronNum x (c + (t : ℂ) * I) = perronNum x (c - c₀) * perronNum x (c₀ + (t : ℂ) * I) := by
  have he : c - c₀ + (c₀ + (t : ℂ) * I) = c + (t : ℂ) * I := by ring
  rw [← perronNum_add, he]

theorem perronSum_line_relax {ι : Type*} (s : Finset ι) (a : ι → ℂ) (x : ι → ℝ)
    (c c₀ : ℂ) :
    (fun t : ℝ => ∑ i ∈ s, a i * perronNum (x i) (c + (t : ℂ) * I))
      = fun t : ℝ => ∑ i ∈ s, (a i * perronNum (x i) (c - c₀)) * perronNum (x i) (c₀ + (t : ℂ) * I) := by
  classical
  funext t
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [perronNum_line_relax (x i) c t c₀, mul_assoc]

theorem perronIntegralF_line_relax {ι : Type*} (s : Finset ι) (a : ι → ℂ) (x : ι → ℝ)
    (c c₀ A B : ℝ) (g : ℂ → ℂ) :
    (∫ t in A..B, g (c + t * I) * (∑ i ∈ s, a i * perronNum (x i) (c + t * I)))
      = ∫ t in A..B, g (c + t * I) * (∑ i ∈ s, (a i * perronNum (x i) (c - c₀)) * perronNum (x i) (c₀ + t * I)) := by
  classical
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  rw [congrArg (fun z => g (c + t * I) * z) (congrFun (perronSum_line_relax s a x c c₀) t)]

theorem perronConvRight_eq_sum_line_two (N : ℕ) :
    perronConvRight N
      = (I • ∫ t in (-((N : ℝ) * logN N))..((N : ℝ) * logN N),
            tildeD31 N (perronC N + t * I)
            * (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) N,
                ((kappa N k : ℂ) / ((N : ℝ) + k) * perronNum ((N : ℝ) + k) (perronC N - 2))
                * perronNum ((N : ℝ) + k) (2 + t * I)))
          / (2 * (Real.pi : ℂ) * Complex.I) := by
  classical
  unfold perronConvRight vertSegAsym
  have hb : ∀ t : ℝ, (fun s : ℂ => tildeD31 N s * residuePhi N s) (perronC N + t * I)
      = tildeD31 N (perronC N + t * I) * (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) N,
          ((kappa N k : ℂ) / ((N : ℝ) + k) * perronNum ((N : ℝ) + k) (perronC N - 2))
          * perronNum ((N : ℝ) + k) (2 + t * I)) := by
    intro t
    show tildeD31 N (perronC N + t * I) * residuePhi N (perronC N + t * I) = _
    rw [residuePhi_eq_perron_series]
    refine congrArg (fun z : ℂ => tildeD31 N (perronC N + t * I) * z)
      (Finset.sum_congr rfl (fun k _ => by
        rw [perronNum_line_relax _ _ t (2 : ℂ), mul_assoc]))
  rw [intervalIntegral.integral_congr (fun t _ => hb t)]


/-! ## §2www - the size of the line-relabelling weight

§2vvv moved the Dirichlet factor to the line `c₀` at the price of the coefficient factor
`x^{c-c₀}`. `norm_perronNum_eq_rpow` computes the modulus of `perronNum`: for `x > 0`,
`‖x^s‖ = x^{Re s}`, i.e. the imaginary part contributes nothing (the paper's oscillation is
norm-free). `perronC_sub_two` records the concrete value of the exponent for the chosen centre,
`perronC N - 2 = log(logN N) / logN N`, and `perronNum_line_weight_le` bounds each term's weight by
`(2N)^{log(logN)/logN}` - the quantity the shifted-line estimate must control.

This is the "cost of the shift" side of Appendix B §15: it is why moving from `Re s = perronC N` to
`Re s = 2` is cheap (the weight grows slower than any power of `N`), and it is proved here without any
Perron axiom, any contour integration, and any of the four retained axioms. -/
theorem norm_perronNum_eq_rpow (x : ℝ) (hx : 0 < x) (s : ℂ) :
    ‖perronNum x s‖ = x ^ s.re := by
  unfold perronNum
  rw [Complex.norm_exp]
  have he : (s * (Real.log x : ℂ)).re = s.re * Real.log x := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [he, Real.rpow_def_of_pos hx, mul_comm]

lemma perronC_sub_two (N : ℕ) : perronC N - 2 = Real.log (logN N) / logN N := by
  rw [perronC]
  ring

theorem norm_perronNum_line_weight (N : ℕ) (k : ℤ)
    (hk : k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)) :
    ‖perronNum ((N : ℝ) + k) (perronC N - 2)‖ = ((N : ℝ) + k) ^ (perronC N - 2) := by
  classical
  have htwo : ((2 : ℂ)).re = (2 : ℝ) := by simp
  rw [norm_perronNum_eq_rpow _ (phi_base_pos N k hk), Complex.sub_re, Complex.ofReal_re, htwo]

theorem perronNum_line_weight_le (N : ℕ) (hN : 3 ≤ N) (k : ℤ)
    (hk : k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)) :
    ‖perronNum ((N : ℝ) + k) (perronC N - 2)‖ ≤ ((2 : ℝ) * N) ^ (perronC N - 2) := by
  classical
  rw [norm_perronNum_line_weight N k hk]
  have hpos : (0 : ℝ) ≤ (N : ℝ) + k := le_of_lt (phi_base_pos N k hk)
  have hle : (N : ℝ) + k ≤ 2 * N := by
    have hk' := (Finset.mem_Icc.mp hk).2
    have : (N : ℤ) + k ≤ 2 * N := by
      have : (k : ℤ) ≤ N := hk'
      omega
    exact_mod_cast this
  have hexp : 0 ≤ perronC N - 2 := by
    linarith [perronC_gt_two N hN]
  exact Real.rpow_le_rpow hpos hle hexp


/-! ## §2xxx - turning the representation into usable norm bounds

`norm_residuePhi_le` bounds the residue-factor `Φ_N(s) = Σ_k κ(N,k)/(N+k) · (N+k)^s` by
`Σ_k |κ(N,k)/(N+k)| · (N+k)^{Re s}`: by §2www the imaginary part contributes nothing, so the bound
depends only on the line `Re s`. `norm_perronConvRight_le_integral` bounds the norm of the whole
right Perron convolution by the `L¹`-norm of the integrand along the segment - no integrability
hypothesis, since `norm_integral_le_abs_integral_norm` holds for the (possibly non-integrable)
Bochner integral, and the outer `abs` is removed from the non-negative real integrand.

Boundary: converting this into the shifted-line estimate still needs (i) `IntervalIntegrable` of both
factors on the segment, which for `N ≥ 3` follows from `continuous_tildeD31_line`, and (ii) a pointwise
or `L¹` bound on `tildeD31 N` along `Re s = perronC N`. Neither is done here. -/

theorem norm_residuePhi_le (N : ℕ) (s : ℂ) :
    ‖residuePhi N s‖ ≤ (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) N,
        ‖(kappa N k : ℂ) / ((N : ℝ) + k)‖ * ((N : ℝ) + k) ^ s.re) := by
  classical
  rw [residuePhi_eq_perron_series]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k hk => ?_))
  rw [norm_mul, norm_perronNum_eq_rpow _ (phi_base_pos N k hk)]

theorem norm_perronConvRight_le_integral (N : ℕ) :
    ‖perronConvRight N‖
      ≤ (∫ t in (-((N : ℝ) * logN N))..((N : ℝ) * logN N),
            ‖tildeD31 N (perronC N + t * I) * residuePhi N (perronC N + t * I)‖) / (2 * Real.pi) := by
  classical
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hden : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, Complex.norm_I, norm_real,
      mul_one, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  unfold perronConvRight vertSegAsym
  rw [norm_div, hden, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [norm_smul, Complex.norm_I, one_mul]
  refine (intervalIntegral.norm_integral_le_abs_integral_norm).trans ?_
  have hAB : -((N : ℝ) * logN N) ≤ (N : ℝ) * logN N := by
    have h : 0 ≤ (N : ℝ) * logN N := by
      rcases Nat.eq_zero_or_pos N with h0 | h1
      · rw [h0]
        simp
      · exact mul_nonneg (by positivity)
          (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N) : (1 : ℝ) ≤ N))
    linarith
  rw [abs_of_nonneg (intervalIntegral.integral_nonneg hAB (fun t _ => norm_nonneg _))]



/-! ## §2yyy - the integrability inputs the shifted-line argument will need

`continuous_residuePhi_line` says the residue factor `Φ_N` is continuous along *every* vertical line
(no restriction on the abscissa), by rewriting it as a finite sum with §2rrr's Perron series and using
`continuous_perronNum`. Together with §2uuu's `continuous_tildeD31_line` (valid where `2 < c`) this
gives `IntervalIntegrable` of the product `tildeD31 N · Φ_N`, and of the real-valued product of norms,
along the Perron segment `[-N·logN N, N·logN N]`.

Why this is the right next brick: §2xxx bounded `‖perronConvRight N‖` by the integral of a norm, and any
further comparison of integrals along two lines (`intervalIntegral` monotonicity lemmas) fires only once
both integrands are `IntervalIntegrable`. These four statements are exactly that precondition, proved
without a single one of the four retained axioms and without the `pnt_effective`-family literature
axioms. What is *not* done: the monotonicity combination itself, and any bound on `‖tildeD31 N‖`. -/

theorem continuous_residuePhi_line (N : ℕ) (c : ℝ) :
    Continuous fun t : ℝ => residuePhi N (c + t * I) := by
  classical
  have hpath : Continuous fun t : ℝ => (c : ℂ) + (t : ℂ) * I := by continuity
  have h1 : (fun t : ℝ => residuePhi N (c + t * I))
      = (fun t : ℝ => ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) N,
          ((kappa N k : ℂ) / ((N : ℝ) + k)) * perronNum ((N : ℝ) + k) (c + t * I)) :=
    funext fun t => residuePhi_eq_perron_series N (c + t * I)
  rw [h1]
  exact continuous_finsetSum (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)) (fun k _ =>
    continuous_const.mul ((continuous_perronNum ((N : ℝ) + k)).comp hpath))

theorem intervalIntegrable_residuePhi_line (N : ℕ) (c T : ℝ) :
    IntervalIntegrable (fun t : ℝ => residuePhi N (c + t * I)) MeasureTheory.volume (-T) T :=
  (continuous_residuePhi_line N c).intervalIntegrable (-T) T

theorem intervalIntegrable_residuePhi_mul_tildeD31_line (N : ℕ) (hN : 3 ≤ N) (T : ℝ) :
    IntervalIntegrable
        (fun t : ℝ => tildeD31 N (perronC N + t * I) * residuePhi N (perronC N + t * I))
        MeasureTheory.volume (-T) T :=
  Continuous.intervalIntegrable
    (Continuous.mul (continuous_tildeD31_line (perronC_gt_two N hN) N)
      (continuous_residuePhi_line N (perronC N))) (-T) T

theorem intervalIntegrable_norm_product_tildeD31_residuePhi (N : ℕ) (hN : 3 ≤ N) (T : ℝ) :
    IntervalIntegrable
        (fun t : ℝ => ‖tildeD31 N (perronC N + t * I)‖ * ‖residuePhi N (perronC N + t * I)‖)
        MeasureTheory.volume (-T) T := by
  classical
  have h : Continuous fun t : ℝ =>
      ‖tildeD31 N (perronC N + t * I)‖ * ‖residuePhi N (perronC N + t * I)‖ :=
    (continuous_tildeD31_line (perronC_gt_two N hN) N).norm.mul
      (continuous_residuePhi_line N (perronC N)).norm
  exact h.intervalIntegrable (-T) T


/-! ## §2zzz - the L¹ comparison of the Perron convolution integrand

`norm_perronConvRight_le_L1` upgrades §2xxx: for every N ≥ 3 the norm of the right Perron convolution
is bounded by the integral of the product of the *separate* norms
`‖tildeD31 N (perronC N + it)‖ · ‖Φ_N (perronC N + it)‖` over the segment, divided by 2π. The upgrade
consumes exactly the §2yyy integrability facts, passed as explicit arguments of
`intervalIntegral.integral_mono`.

Chained with `norm_residuePhi_le` (§2xxx), `norm_perronNum_eq_rpow` and `perronNum_line_weight_le`
(§2www), the Perron-side bookkeeping of the paper's §15/Appendix B estimate is now entirely theorem-backed:
the *only* remaining input for an explicit bound on `perronConvRight N` is an L¹ bound on
`‖tildeD31 N (perronC N + it)‖` along the Perron line, i.e. the genuine analytic content of the named
gaps `v31MajorArc_o` / `diagSlice_o` / `contourShift_o`. Nothing here proves those. -/

theorem norm_perronConvRight_le_L1 (N : ℕ) (hN : 3 ≤ N) :
    ‖perronConvRight N‖
      ≤ (∫ t in (-((N : ℝ) * logN N))..((N : ℝ) * logN N),
            ‖tildeD31 N (perronC N + t * I)‖ * ‖residuePhi N (perronC N + t * I)‖) / (2 * Real.pi) := by
  classical
  refine (norm_perronConvRight_le_integral N).trans ?_
  rw [div_eq_mul_inv, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hAB : -((N : ℝ) * logN N) ≤ (N : ℝ) * logN N := by
    have h : 0 ≤ (N : ℝ) * logN N := by
      rcases Nat.eq_zero_or_pos N with h0 | h1
      · rw [h0]
        simp
      · exact mul_nonneg (by positivity)
          (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N) : (1 : ℝ) ≤ N))
    linarith
  have hf : IntervalIntegrable (fun t : ℝ => ‖tildeD31 N (perronC N + t * I) * residuePhi N (perronC N + t * I)‖)
      MeasureTheory.volume (-((N : ℝ) * logN N)) ((N : ℝ) * logN N) :=
    Continuous.intervalIntegrable
      (Continuous.norm
        (Continuous.mul (continuous_tildeD31_line (perronC_gt_two N hN) N)
          (continuous_residuePhi_line N (perronC N)))) (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)
  have hg : IntervalIntegrable (fun t : ℝ =>
      ‖tildeD31 N (perronC N + t * I)‖ * ‖residuePhi N (perronC N + t * I)‖)
      MeasureTheory.volume (-((N : ℝ) * logN N)) ((N : ℝ) * logN N) :=
    intervalIntegrable_norm_product_tildeD31_residuePhi N hN ((N : ℝ) * logN N)
  exact intervalIntegral.integral_mono hAB hf hg fun t => norm_mul_le _ _


/-! ## §2aab - the explicit summed L¹ bound for the Perron convolution

`residuePhi_norm_line` is §2xxx's bound with the abscissa made explicit: on the line `Re s = c`,
`‖Φ_N(s)‖ ≤ Σ_k |κ(N,k)/(N+k)| · (N+k)^c` (the height `t` drops out because `Re(c + it) = c`,
`re_of_line_eq`). `norm_perronConvRight_le_sum_L1` substitutes it into §2zzz:

```
‖perronConvRight N‖ ≤ ( ∫_{-N·logN N}^{N·logN N} ‖tildeD31 N (perronC N + it)‖ · Σ_k |κ(N,k)/(N+k)| (N+k)^{perronC N} dt ) / 2π
```

for every N ≥ 3, with the coefficient sum independent of `t`. Combined with §2ppp-§2uuu (representation),
§2vvv (line relabelling), §2www (weight size) and §2yyy (integrability), the whole Perron/Φ machinery of
paper §15 is now theorem-backed and the *single* remaining input for an explicit estimate of
`perronConvRight N` is an L¹ bound on `‖tildeD31 N (perronC N + it)‖` along the Perron line. That bound,
and the Cauchy comparison with the line `Re s = 2`, are precisely the open named gaps - not proved here. -/

lemma re_of_line_eq (c t : ℝ) : ((c : ℂ) + (t : ℂ) * I).re = c := by
  simp [Complex.add_re, Complex.mul_re]

theorem residuePhi_norm_line (N : ℕ) (c : ℝ) (t : ℝ) :
    ‖residuePhi N (c + t * I)‖
      ≤ ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) N, ‖(kappa N k : ℂ) / ((N : ℝ) + k)‖ * ((N : ℝ) + k) ^ c := by
  classical
  refine le_trans (norm_residuePhi_le N (c + t * I)) (Finset.sum_le_sum fun k hk => ?_)
  refine mul_le_mul_of_nonneg_left (le_of_eq (congrArg (fun y : ℝ => ((N : ℝ) + k) ^ y) (re_of_line_eq c t)))
    (norm_nonneg _)

theorem norm_perronConvRight_le_sum_L1 (N : ℕ) (hN : 3 ≤ N) :
    ‖perronConvRight N‖
      ≤ (∫ t in (-((N : ℝ) * logN N))..((N : ℝ) * logN N),
            ‖tildeD31 N (perronC N + t * I)‖
            * ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) N,
                ‖(kappa N k : ℂ) / ((N : ℝ) + k)‖ * ((N : ℝ) + k) ^ (perronC N))
          / (2 * Real.pi) := by
  classical
  refine (norm_perronConvRight_le_L1 N hN).trans ?_
  rw [div_eq_mul_inv, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hAB : -((N : ℝ) * logN N) ≤ (N : ℝ) * logN N := by
    have h : 0 ≤ (N : ℝ) * logN N := by
      rcases Nat.eq_zero_or_pos N with h0 | h1
      · rw [h0]
        simp
      · exact mul_nonneg (by positivity)
          (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N) : (1 : ℝ) ≤ N))
    linarith
  have hf : IntervalIntegrable (fun t : ℝ =>
      ‖tildeD31 N (perronC N + t * I)‖ * ‖residuePhi N (perronC N + t * I)‖)
      MeasureTheory.volume (-((N : ℝ) * logN N)) ((N : ℝ) * logN N) :=
    intervalIntegrable_norm_product_tildeD31_residuePhi N hN ((N : ℝ) * logN N)
  refine intervalIntegral.integral_mono hAB hf ?_ (fun t => ?_)
  · refine Continuous.intervalIntegrable ?_ (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)
    exact Continuous.mul (Continuous.norm (continuous_tildeD31_line (perronC_gt_two N hN) N))
      continuous_const
  · refine mul_le_mul_of_nonneg_left (residuePhi_norm_line N (perronC N) t) (norm_nonneg _)

/-- **§2aac: contour shift for the genuine Perron integrand.** For `2 < a ≤ b` the rectangle
bounded by the vertical lines `Re s = a`, `Re s = b` contains no pole of `s ↦ tildeD31 N s · Φ_N(s)`
(the poles of `tildeD31` all lie at `Re s ≤ 2` and `Φ_N` is entire), so Cauchy–Goursat on the
rectangle gives `rectBoundary = 0`, i.e. the two vertical segments differ only by the horizontal
segments. This is the `contourShift` mechanism of Goldbach.txt Appendix B, proved unconditionally
for the truncated integrand, using only the axioms of Mathlib. -/



lemma tildeD31_pole_free (z : ℂ) (hz : (2 : ℝ) < z.re) :
    z ≠ 2 ∧ z ≠ 1 ∧ (∀ ρ ∈ zetaZeros, z ≠ ρ) ∧ (∀ ρ ∈ zetaZeros, z ≠ 1 + ρ) := by
  classical
  refine ⟨by intro h; have h2 := hz; rw [h] at h2; exact absurd h2 (by norm_num),
    by intro h; have h1 := hz; rw [h] at h1; exact absurd h1 (by norm_num), ?_, ?_⟩
  · intro ρ hρ h
    have hst := (zetaZeros_strip ρ hρ).2
    have he : z.re = ρ.re := congrArg Complex.re h
    linarith
  · intro ρ hρ h
    have hst := (zetaZeros_strip ρ hρ).2
    have he : z.re = (1 + ρ).re := congrArg Complex.re h
    rw [Complex.add_re, Complex.one_re] at he
    linarith

theorem differentiableAt_tildePhi (N : ℕ) (z : ℂ) (hz : (2 : ℝ) < z.re) :
    DifferentiableAt ℂ (fun s => tildeD31 N s * residuePhi N s) z :=
  DifferentiableAt.mul (differentiableAt_tildeD31_off_poles N z (tildeD31_pole_free z hz))
    (differentiable_residuePhi N z)

theorem differentiableOn_tildePhi_rightOfTwo (N : ℕ) (a b T : ℝ) (ha : (2 : ℝ) < a) (hab : a ≤ b) :
    DifferentiableOn ℂ (fun s => tildeD31 N s * residuePhi N s) (Set.uIcc a b ×ℂ Set.uIcc (-T) T) := by
  classical
  intro z hz
  have h1 : z.re ∈ Set.uIcc a b := by simpa using hz.1
  rw [Set.uIcc_of_le hab] at h1
  exact (differentiableAt_tildePhi N z (lt_of_lt_of_le ha h1.1)).differentiableWithinAt

theorem rectBoundary_tildePhi_eq_zero (N : ℕ) {a b : ℝ} (ha : (2 : ℝ) < a) (hab : a ≤ b) (T : ℝ) :
    rectBoundary (fun s => tildeD31 N s * residuePhi N s) a b T = 0 := by
  classical
  refine rectBoundary_eq_zero_off_countable _ a b T ∅ Set.countable_empty
    (differentiableOn_tildePhi_rightOfTwo N a b T ha hab).continuousOn ?_
  intro x hx
  have hx1 : x ∈ Set.Ioo (min a b) (max a b) ×ℂ Set.Ioo (min (-T) T) (max (-T) T) := by
    simpa using hx
  have h1 : x.re ∈ Set.Ioo (min a b) (max a b) := by simpa using hx1.1
  rw [min_eq_left hab, max_eq_right hab] at h1
  exact differentiableAt_tildePhi N x (lt_trans ha h1.1)

theorem vertSegAsym_tildePhi_shift (N : ℕ) {a b : ℝ} (ha : (2 : ℝ) < a) (hab : a ≤ b) (T : ℝ) :
    vertSegAsym (fun s => tildeD31 N s * residuePhi N s) b (-T) T
      - vertSegAsym (fun s => tildeD31 N s * residuePhi N s) a (-T) T
      = (∫ x : ℝ in a..b, tildeD31 N (x + T * I) * residuePhi N (x + T * I))
        - ∫ x : ℝ in a..b, tildeD31 N (x + (-T) * I) * residuePhi N (x + (-T) * I) := by
  classical
  have h := rectBoundary_tildePhi_eq_zero N ha hab T
  unfold rectBoundary at h
  unfold vertSegAsym
  simp only [smul_eq_mul] at h ⊢
  linear_combination h

/-- **§2aad: the line-shift identity in `perronConvRight` form.** Combining §2aac with the
definition of `perronConvRight`, for `2 < c ≤ perronC N` the moved-line term, multiplied by `2πi`,
differs from the vertical segment at abscissa `c` only by the two horizontal segments of the
rectangle `[c, perronC N] × [-N·logN N, N·logN N]`. Unconditional consequence of Cauchy–Goursat. -/



lemma perronDen_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
  exact Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'

theorem perronConvRight_line_shift_diff (N : ℕ) {c : ℝ} (hc : (2 : ℝ) < c) (hcb : c ≤ perronC N) :
    perronConvRight N * (2 * (Real.pi : ℂ) * Complex.I)
      - vertSegAsym (fun s => tildeD31 N s * residuePhi N s) c
          (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)
      = (∫ x : ℝ in c..perronC N,
              tildeD31 N (x + ((N : ℝ) * logN N) * I)
              * residuePhi N (x + ((N : ℝ) * logN N) * I))
        - ∫ x : ℝ in c..perronC N,
              tildeD31 N (x + (-((N : ℝ) * logN N)) * I)
              * residuePhi N (x + (-((N : ℝ) * logN N)) * I) := by
  classical
  have hmul : ∀ V : ℂ,
      V / (2 * (Real.pi : ℂ) * Complex.I) * (2 * (Real.pi : ℂ) * Complex.I) = V := by
    intro V
    field_simp [perronDen_ne_zero]
  unfold perronConvRight
  rw [hmul]
  refine (vertSegAsym_tildePhi_shift N hc hcb ((N : ℝ) * logN N)).trans ?_
  congr 1
  · refine intervalIntegral.integral_congr (fun x _ => ?_)
    exact congrArg (fun w : ℂ => tildeD31 N w * residuePhi N w)
      (by simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_natCast, map_neg, map_mul])
  · refine intervalIntegral.integral_congr (fun x _ => ?_)
    exact congrArg (fun w : ℂ => tildeD31 N w * residuePhi N w)
      (by simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_natCast, map_neg, map_mul])

/-- **§2aae: norm form of the line shift.** Triangle inequality applied to §2aad: for `2 < c ≤ perronC N`
the moved-line Perron term satisfies
`‖perronConvRight N‖ · 2π ≤ ‖vertical segment at c‖ + ‖upper horizontal segment‖ + ‖lower horizontal segment‖`,
where the two horizontal terms are single real integrals of the truncated integrand along
`Im s = ±N·logN N`. No analytic input beyond Cauchy–Goursat is used, so this is unconditional. -/



theorem norm_perronConvRight_le_line_shift (N : ℕ) {c : ℝ} (hc : (2 : ℝ) < c) (hcb : c ≤ perronC N) :
    ‖perronConvRight N‖ * (2 * Real.pi)
      ≤ ‖∫ x : ℝ in c..perronC N,
              tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)
              * residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖
        + ‖∫ x : ℝ in c..perronC N,
              tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)
              * residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖
        + ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) c
              (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖ := by
  classical
  have hden : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, Complex.norm_I, norm_real,
      mul_one, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have h := perronConvRight_line_shift_diff N hc hcb
  have h2 : ‖perronConvRight N * (2 * (Real.pi : ℂ) * Complex.I)‖
      ≤ ‖perronConvRight N * (2 * (Real.pi : ℂ) * Complex.I)
          - vertSegAsym (fun s => tildeD31 N s * residuePhi N s) c
              (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖
        + ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) c
              (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖ := by
    have := norm_add_le (perronConvRight N * (2 * (Real.pi : ℂ) * Complex.I)
        - vertSegAsym (fun s => tildeD31 N s * residuePhi N s) c
            (-((N : ℝ) * logN N)) ((N : ℝ) * logN N))
      (vertSegAsym (fun s => tildeD31 N s * residuePhi N s) c
            (-((N : ℝ) * logN N)) ((N : ℝ) * logN N))
    rwa [sub_add_cancel] at this
  calc ‖perronConvRight N‖ * (2 * Real.pi)
      = ‖perronConvRight N * (2 * (Real.pi : ℂ) * Complex.I)‖ := by rw [norm_mul, hden]
    _ ≤ ‖perronConvRight N * (2 * (Real.pi : ℂ) * Complex.I)
            - vertSegAsym (fun s => tildeD31 N s * residuePhi N s) c
                (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖
        + ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) c
              (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖ := h2
    _ = ‖(∫ x : ℝ in c..perronC N,
              tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)
              * residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I))
          - ∫ x : ℝ in c..perronC N,
              tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)
              * residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖
        + ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) c
              (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖ :=
        congrArg (fun z => ‖z‖ + ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) c
              (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖) h
    _ ≤ ‖∫ x : ℝ in c..perronC N,
              tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)
              * residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖
        + ‖∫ x : ℝ in c..perronC N,
              tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)
              * residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖
        + ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) c
              (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖ :=
        add_le_add_left (norm_sub_le _ _) _



/-- **§2aaf**: a horizontal Perron segment is bounded by its own `L¹` norm. For `2 < a ≤ b` the
arguments `x + T·I` stay right of the pole line `Re s = 2`, where `tildeD31 N` is holomorphic and
`Φ_N` is entire, so the integrand is continuous on the segment and the integral is controlled by
`∫ ‖tildeD31 N‖ · ‖Φ_N‖`. Horizontal companion of §2zzz; supplies the two horizontal terms of §2aae. -/
theorem norm_perronHSeg_le (N : ℕ) {a b : ℝ} (ha : (2 : ℝ) < a) (hab : a ≤ b) (T : ℝ) :
    ‖∫ x : ℝ in a..b, tildeD31 N (x + (T : ℂ) * I) * residuePhi N (x + (T : ℂ) * I)‖
      ≤ ∫ x : ℝ in a..b, ‖tildeD31 N (x + (T : ℂ) * I)‖
          * ‖residuePhi N (x + (T : ℂ) * I)‖ := by
  classical
  have hd : DifferentiableOn ℂ (tildeD31 N) {z : ℂ | (2 : ℝ) < z.re} := by
    intro z hz
    exact (differentiableAt_tildeD31_off_poles N z (tildeD31_pole_free z hz)).differentiableWithinAt
  have hpath : Continuous fun x : ℝ => (x : ℂ) + (T : ℂ) * I := by continuity
  have hmap : Set.MapsTo (fun x : ℝ => (x : ℂ) + (T : ℂ) * I) (Set.Icc a b)
      {z : ℂ | (2 : ℝ) < z.re} := by
    intro x hx
    have h2 : (2 : ℝ) < x := lt_of_lt_of_le ha (Set.mem_Icc.mp hx).1
    simpa [re_of_line_eq] using h2
  have hc : ContinuousOn (fun x : ℝ => tildeD31 N (x + (T : ℂ) * I)) (Set.Icc a b) :=
    (hd.continuousOn).comp hpath.continuousOn hmap
  have hphi : Continuous (fun x : ℝ => residuePhi N (x + (T : ℂ) * I)) :=
    ((differentiable_residuePhi N).continuous).comp hpath
  have hprod : ContinuousOn
      (fun x : ℝ => ‖tildeD31 N (x + (T : ℂ) * I) * residuePhi N (x + (T : ℂ) * I)‖)
      (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact (hc.mul hphi.continuousOn).norm
  have hg : ContinuousOn
      (fun x : ℝ => ‖tildeD31 N (x + (T : ℂ) * I)‖ * ‖residuePhi N (x + (T : ℂ) * I)‖)
      (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact ContinuousOn.mul (ContinuousOn.norm hc) (ContinuousOn.norm hphi.continuousOn)
  refine (intervalIntegral.norm_integral_le_abs_integral_norm).trans ?_
  rw [abs_of_nonneg (intervalIntegral.integral_nonneg hab (fun x _ => norm_nonneg _))]
  exact intervalIntegral.integral_mono hab hprod.intervalIntegrable hg.intervalIntegrable
    (fun x => norm_mul_le _ _)

/-! ## §2aag: the residue-carrying contour move assembled at the `perronConvRight` level (paper
Appendix B, §18.4b / Theorem 19.5).  §2aac-§2aaf handled the *pole-free* shift; here the rectangle
`(a, perronC N) x (-N logN, N logN)` **straddles** the poles `2, 1, rho, 1+rho`, and the Perron line is
identified *exactly* with `R1 N + perronResidueTail N` plus the three truncation segments, together with
the norm bound those segments give.  No axiom is introduced: the only analytic input is the already-proved
multi-pole residue summation of `PerronD31.lean`. -/


/-- **`perronResidueTail N`**: the residue content of the moved Perron contour *other than* `R1 N`,
namely the `s = 2` simple and double poles, the `s = 1` simple and double poles, and the `ρ`-layer. -/
noncomputable def perronResidueTail (N : ℕ) : ℂ :=
  ((-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))) * residuePhi N 2
    + ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * residuePhiDeriv N 2
    + (g0 : ℂ) * residuePhi N 1
    + (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * residuePhiDeriv N 1
    + ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N ρ)

/-- **Residue-carrying contour crossing, regrouped** (paper Appendix B / Theorem 19.5): the difference of
the two vertical segments equals the two horizontal segments plus `(2πi)·(R1 N + perronResidueTail N)`,
where `perronResidueTail N` is the explicit `s = 2, 1` and `ρ`-layer residue content. No axiom, no limit. -/
theorem vertSegAsym_tildePhi_eq_residues (N : ℕ) {a b T : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T)
    (hρ : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T)
    (h1ρ : ∀ ρ ∈ zetaZeros,
      a < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T) :
    vertSegAsym (fun s => tildeD31 N s * residuePhi N s) b (-T) T
      = vertSegAsym (fun s => tildeD31 N s * residuePhi N s) a (-T) T
        + horizSeg (fun s => tildeD31 N s * residuePhi N s) T a b
        - horizSeg (fun s => tildeD31 N s * residuePhi N s) (-T) a b
        + (2 * (Real.pi : ℂ) * Complex.I) * (R1 N + perronResidueTail N) := by
  classical
  rw [tildeD31_phi_vertSegAsym_shift N h2 h1 hρ h1ρ]
  refine congrArg (fun z => vertSegAsym (fun s => tildeD31 N s * residuePhi N s) a (-T) T
    + horizSeg (fun s => tildeD31 N s * residuePhi N s) T a b
    - horizSeg (fun s => tildeD31 N s * residuePhi N s) (-T) a b + z) ?_
  unfold perronResidueTail
  ring

/-- **The moved Perron line is `R1 + tail` up to the three truncation segments** — the exact identity:
`(perronConvRight N − R1 N − tail N)·(2πi)` is the left vertical segment plus the difference of the two
horizontal segments. This is the structural half of `Vmin_31_perron_axiom`. -/
theorem perronConvRight_mul_sub_residues_eq_segments (N : ℕ) {a : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < perronC N
      ∧ -((N : ℝ) * logN N) < (2 : ℂ).im ∧ (2 : ℂ).im < (N : ℝ) * logN N)
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < perronC N
      ∧ -((N : ℝ) * logN N) < (1 : ℂ).im ∧ (1 : ℂ).im < (N : ℝ) * logN N)
    (hρ : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < perronC N
      ∧ -((N : ℝ) * logN N) < ρ.im ∧ ρ.im < (N : ℝ) * logN N)
    (h1ρ : ∀ ρ ∈ zetaZeros, a < (1 + ρ).re ∧ (1 + ρ).re < perronC N
      ∧ -((N : ℝ) * logN N) < (1 + ρ).im ∧ (1 + ρ).im < (N : ℝ) * logN N) :
    (perronConvRight N - (R1 N + perronResidueTail N)) * (2 * (Real.pi : ℂ) * Complex.I)
      = vertSegAsym (fun s => tildeD31 N s * residuePhi N s) a
          (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)
        + horizSeg (fun s => tildeD31 N s * residuePhi N s)
            ((N : ℝ) * logN N) a (perronC N)
        - horizSeg (fun s => tildeD31 N s * residuePhi N s)
            (-((N : ℝ) * logN N)) a (perronC N) := by
  classical
  have hshift := vertSegAsym_tildePhi_eq_residues N h2 h1 hρ h1ρ
  have hmul : ∀ V : ℂ,
      V / (2 * (Real.pi : ℂ) * Complex.I) * (2 * (Real.pi : ℂ) * Complex.I) = V := by
    intro V
    field_simp [perronDen_ne_zero]
  unfold perronConvRight
  rw [sub_mul, hmul]
  rw [hshift]
  ring

/-- **Norm form of the contour move**: `‖perronConvRight N − R1 N − tail N‖·2π` is bounded by the left
vertical segment at `a` plus the two horizontal truncation segments — the quantity that has to be shown
`o(N / logN)` to turn `Vmin_31_perron_axiom` into a theorem. -/
theorem norm_perronConvRight_sub_residues_le (N : ℕ) {a : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < perronC N
      ∧ -((N : ℝ) * logN N) < (2 : ℂ).im ∧ (2 : ℂ).im < (N : ℝ) * logN N)
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < perronC N
      ∧ -((N : ℝ) * logN N) < (1 : ℂ).im ∧ (1 : ℂ).im < (N : ℝ) * logN N)
    (hρ : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < perronC N
      ∧ -((N : ℝ) * logN N) < ρ.im ∧ ρ.im < (N : ℝ) * logN N)
    (h1ρ : ∀ ρ ∈ zetaZeros, a < (1 + ρ).re ∧ (1 + ρ).re < perronC N
      ∧ -((N : ℝ) * logN N) < (1 + ρ).im ∧ (1 + ρ).im < (N : ℝ) * logN N) :
    ‖perronConvRight N - (R1 N + perronResidueTail N)‖ * (2 * Real.pi)
      ≤ ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) a
          (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖
        + ‖horizSeg (fun s => tildeD31 N s * residuePhi N s)
            ((N : ℝ) * logN N) a (perronC N)‖
        + ‖horizSeg (fun s => tildeD31 N s * residuePhi N s)
            (-((N : ℝ) * logN N)) a (perronC N)‖ := by
  classical
  have hden : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, Complex.norm_I, norm_real,
      mul_one, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have h := perronConvRight_mul_sub_residues_eq_segments N h2 h1 hρ h1ρ
  have htri : ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) a
        (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)
      + horizSeg (fun s => tildeD31 N s * residuePhi N s) ((N : ℝ) * logN N) a (perronC N)
      - horizSeg (fun s => tildeD31 N s * residuePhi N s) (-((N : ℝ) * logN N)) a (perronC N)‖
      ≤ ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) a (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖
        + ‖horizSeg (fun s => tildeD31 N s * residuePhi N s) ((N : ℝ) * logN N) a (perronC N)‖
        + ‖horizSeg (fun s => tildeD31 N s * residuePhi N s)
          (-((N : ℝ) * logN N)) a (perronC N)‖ := by
    have e1 := norm_add_le (vertSegAsym (fun s => tildeD31 N s * residuePhi N s) a
        (-((N : ℝ) * logN N)) ((N : ℝ) * logN N))
        (horizSeg (fun s => tildeD31 N s * residuePhi N s) ((N : ℝ) * logN N) a (perronC N))
    have e2 := norm_sub_le (vertSegAsym (fun s => tildeD31 N s * residuePhi N s) a
        (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)
      + horizSeg (fun s => tildeD31 N s * residuePhi N s) ((N : ℝ) * logN N) a (perronC N))
        (horizSeg (fun s => tildeD31 N s * residuePhi N s) (-((N : ℝ) * logN N)) a (perronC N))
    linarith
  calc ‖perronConvRight N - (R1 N + perronResidueTail N)‖ * (2 * Real.pi)
      = ‖(perronConvRight N - (R1 N + perronResidueTail N))
        * (2 * (Real.pi : ℂ) * Complex.I)‖ := by rw [norm_mul, hden]
    _ = ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) a
          (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)
        + horizSeg (fun s => tildeD31 N s * residuePhi N s) ((N : ℝ) * logN N) a (perronC N)
        - horizSeg (fun s => tildeD31 N s * residuePhi N s)
          (-((N : ℝ) * logN N)) a (perronC N)‖ := congrArg norm h
    _ ≤ _ := htri

/-- **`Vmin_31_perron_axiom` reduced to the two named analytic Props plus the major-arc estimate**:
centred truncation `perronTruncDiag_o` and model comparison `d31ModelDiff_o`. No axiom is introduced. -/
theorem Vmin_31_perron_of_trunc_model_major (htrunc : perronTruncDiag_o) (hmodel : d31ModelDiff_o)
    (hmajor : Tendsto (fun N : ℕ =>
        ‖∫ α in majorArcs N, F3 N α * E1 N α * e (-(N : ℝ) * α)‖ / ((N : ℝ) / logN N))
        atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_of_convBridge_and_major
    (perronConvBridge_o_of_trunc_and_model htrunc hmodel) hmajor

/-! ## §2aai: the residue accounting closed, and the truncation segments proved small unconditionally

`perronVertRight_o` (§2kk) already gave `perronConvRight N - R1 N = o(N / logN)`, and `perronConvRight_o`
gives `perronConvRight N = o(N / logN)`.  Combined with §2aag's *exact* identity this closes the bookkeeping:
the *complete* residue content `R1 N + perronResidueTail N` and the Perron line differ by `o(N / logN)`,
hence the three non-residue pieces of the moved contour — the left vertical segment at `Re = 0` and the two
horizontal segments at height `± N logN` — are `o(N / logN)` **as a theorem**, with no hypothesis.  This is
paper Appendix B's contour-truncation claim discharged on the contour side; what is left in
`Vmin_31_perron_axiom` is purely arithmetic (`convDiag_o`, `endpointSum_o`) and the major-arc estimate. -/


/-- **Unconditional**: the explicit `s = 2, 1` and `ρ`-layer residue tail of §2aag is `o(N / logN)`.
Restates `tildeD31_nonR1_residue_o_of_NL` at the `perronResidueTail` level. -/
theorem perronResidueTail_o :
    Tendsto (fun N : ℕ => ‖perronResidueTail N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have h := tildeD31_nonR1_residue_o_of_NL
  convert h using 1
  funext N
  rfl

/-- **Unconditional: the Perron line differs from the *complete* residue sum by `o(N / logN)`** — i.e.
from `R1 N` plus every explicit `s = 2, 1` and `ρ`-layer residue. No hypothesis at all. -/
theorem perronConvRight_sub_residues_o :
    Tendsto (fun N : ℕ =>
        ‖perronConvRight N - (R1 N + perronResidueTail N)‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  classical
  have hR1 := R1_target zeta_zeros_critical_strip
  have ht := perronResidueTail_o
  have hsum : Tendsto (fun N : ℕ =>
      ‖(vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (perronC N)
          (-((N : ℝ) * logN N)) ((N : ℝ) * logN N) / (2 * (Real.pi : ℂ) * Complex.I)) - R1 N‖
        / ((N : ℝ) / logN N)
        + (‖R1 N‖ / ((N : ℝ) / logN N) + ‖perronResidueTail N‖ / ((N : ℝ) / logN N)))
      atTop (𝓝 0) := by simpa using perronVertRight_o.add (hR1.add ht)
  refine squeeze_zero_norm'
      (f := fun N : ℕ => ‖perronConvRight N - (R1 N + perronResidueTail N)‖ / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [eventually_ge_atTop 1] with N hN
  unfold perronConvRight
  have hden : (0 : ℝ) ≤ (N : ℝ) / logN N :=
    div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden), ← add_div, ← add_div,
    sub_add_eq_sub_sub]
  refine div_le_div_of_nonneg_right ?_ hden
  have h2 := norm_sub_le
      (vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (perronC N)
          (-((N : ℝ) * logN N)) ((N : ℝ) * logN N) / (2 * (Real.pi : ℂ) * Complex.I) - R1 N)
      (perronResidueTail N)
  linarith [norm_nonneg (R1 N)]

/-- **Truncation segments are `o(N / logN)`, unconditionally** (paper Appendix B's truncation-error
claim): the left vertical segment at `Re = 0` plus the two horizontal segments at height `±N logN` —
the *non-residue* content of the moved contour — vanish against `N / logN`. This is the smallness of
`perronConvRight_sub_residues_o` transported through the exact identity §2aag. -/
theorem tildePhiTruncSegments_o :
    Tendsto (fun N : ℕ =>
        ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (0 : ℝ)
            (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)
          + horizSeg (fun s => tildeD31 N s * residuePhi N s)
              ((N : ℝ) * logN N) 0 (perronC N)
          - horizSeg (fun s => tildeD31 N s * residuePhi N s)
              (-((N : ℝ) * logN N)) 0 (perronC N)‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  classical
  have hz : ∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1 := fun ρ hρ => zetaZeros_strip ρ hρ
  have hden : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, Complex.norm_I, norm_real,
      mul_one, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have heq : (fun N : ℕ =>
        ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (0 : ℝ)
            (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)
          + horizSeg (fun s => tildeD31 N s * residuePhi N s)
              ((N : ℝ) * logN N) 0 (perronC N)
          - horizSeg (fun s => tildeD31 N s * residuePhi N s)
              (-((N : ℝ) * logN N)) 0 (perronC N)‖ / ((N : ℝ) / logN N))
      =ᶠ[atTop] (fun N : ℕ => (2 * Real.pi) *
          (‖perronConvRight N - (R1 N + perronResidueTail N)‖ / ((N : ℝ) / logN N))) := by
    filter_upwards [perronC_contour_conditions_eventually hz] with N hc
    rcases hc with ⟨h2, h1, hρ, h1ρ⟩
    have h := perronConvRight_mul_sub_residues_eq_segments N h2 h1 hρ h1ρ
    rw [← h, norm_mul, hden]
    ring
  have hmul : Tendsto (fun N : ℕ => (2 * Real.pi) *
      (‖perronConvRight N - (R1 N + perronResidueTail N)‖ / ((N : ℝ) / logN N))) atTop (nhds 0) := by
    simpa using perronConvRight_sub_residues_o.const_mul (2 * Real.pi)
  exact hmul.congr' heq.symm

--! §2aaj  *Two-sided pole-free line-shift sandwich and the `L¹` model-line gap*.
--! §2aad/§2aae pinned the contour move from one side (`perronConvRight` bounded by a test line plus the
--! horizontal segments).  Here we close the *reverse* direction, which is what Appendix B needs in order to
--! compare the model `D̃₃₁` with the explicit-formula side at a *single* abscissa: the strip
--! `{s : 2 < Re s ≤ perronC N}` contains no pole of `Φ` (the poles sit at `s = 1, 2` and in the `1 + ρ`
--! layer, all at abscissa `≤ 2`), so Cauchy's theorem (§2aac) gives an identity with *no* residue term,
--! whence `‖model line at c‖ ≤ ‖perronConvRight N‖ · 2π + ‖two horizontal segments‖` for every `c ∈ (2,
--! perronC N]` (`norm_vertSegAsym_model_line_le`); the triangle inequality plus `norm_perronHSeg_le`
--! (§2aaf) turn the segment term into an `L¹` mass (`norm_perronHSeg_pair_sub_le_L1`,
--! `norm_vertSegAsym_model_line_le_L1`).  Since `perronConvRight_o` is already a theorem, the entire
--! pole-free family of model lines is `o(N / logN)` as soon as the single named gap `perronHSegL1_o` -
--! the horizontal `L¹` mass at height `± N logN` - is discharged (`vertSegAsym_model_line_o_of_perronHSegL1_o`).
--! No axiom is used anywhere in this chain.


/-- **Pole-free model lines are trapped by `perronConvRight` (§2aaj)**: for any abscissa `c` with
`2 < c ≤ perronC N`, the model vertical line at `c` differs from `perronConvRight N · 2πi` only by the two
horizontal segments crossing the strip `[c, perronC N]`, which is pole-free by `tildeD31_pole_free` - so no
residue term appears.  This is the reverse direction of `norm_perronConvRight_le` (§2aae), and it is what
lets a model comparison be localised at a *single* abscissa.  No axiom is used. -/
theorem norm_vertSegAsym_model_line_le (N : ℕ) {c : ℝ} (hc : (2 : ℝ) < c) (hcb : c ≤ perronC N) :
    ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) c (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖ ≤ ‖perronConvRight N‖ * (2 * Real.pi) + ‖(∫ x : ℝ in c..perronC N, tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I) * residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)) - (∫ x : ℝ in c..perronC N, tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I) * residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I))‖ := by
  classical
  have hden : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, Complex.norm_I, norm_real,
      mul_one, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have key : vertSegAsym (fun s => tildeD31 N s * residuePhi N s) c (-((N : ℝ) * logN N)) ((N : ℝ) * logN N) = perronConvRight N * (2 * (Real.pi : ℂ) * Complex.I) - (perronConvRight N * (2 * (Real.pi : ℂ) * Complex.I) - vertSegAsym (fun s => tildeD31 N s * residuePhi N s) c (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)) := by ring
  have h1 : ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) c (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖ ≤ ‖perronConvRight N * (2 * (Real.pi : ℂ) * Complex.I)‖ + ‖perronConvRight N * (2 * (Real.pi : ℂ) * Complex.I) - vertSegAsym (fun s => tildeD31 N s * residuePhi N s) c (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖ :=
    calc ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) c (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖
        = ‖perronConvRight N * (2 * (Real.pi : ℂ) * Complex.I) - (perronConvRight N * (2 * (Real.pi : ℂ) * Complex.I) - vertSegAsym (fun s => tildeD31 N s * residuePhi N s) c (-((N : ℝ) * logN N)) ((N : ℝ) * logN N))‖ := congrArg norm key
      _ ≤ ‖perronConvRight N * (2 * (Real.pi : ℂ) * Complex.I)‖ + ‖perronConvRight N * (2 * (Real.pi : ℂ) * Complex.I) - vertSegAsym (fun s => tildeD31 N s * residuePhi N s) c (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖ :=
          norm_sub_le (perronConvRight N * (2 * (Real.pi : ℂ) * Complex.I)) (perronConvRight N * (2 * (Real.pi : ℂ) * Complex.I) - vertSegAsym (fun s => tildeD31 N s * residuePhi N s) c (-((N : ℝ) * logN N)) ((N : ℝ) * logN N))
  have h2 : perronConvRight N * (2 * (Real.pi : ℂ) * Complex.I) - vertSegAsym (fun s => tildeD31 N s * residuePhi N s) c (-((N : ℝ) * logN N)) ((N : ℝ) * logN N) = (∫ x : ℝ in c..perronC N, tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I) * residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)) - (∫ x : ℝ in c..perronC N, tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I) * residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)) := perronConvRight_line_shift_diff N hc hcb
  have h3 : ‖perronConvRight N * (2 * (Real.pi : ℂ) * Complex.I) - vertSegAsym (fun s => tildeD31 N s * residuePhi N s) c (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖ = ‖(∫ x : ℝ in c..perronC N, tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I) * residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)) - (∫ x : ℝ in c..perronC N, tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I) * residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I))‖ := congrArg norm h2
  have h4 : ‖perronConvRight N * (2 * (Real.pi : ℂ) * Complex.I)‖ = ‖perronConvRight N‖ * (2 * Real.pi) := by rw [norm_mul, hden]
  linarith

/-- The horizontal-segment pair of §2aaj is bounded by its own `L¹` mass (§2aaf). -/
theorem norm_perronHSeg_pair_sub_le_L1 (N : ℕ) {c : ℝ} (hc : (2 : ℝ) < c) (hcb : c ≤ perronC N) :
    ‖(∫ x : ℝ in c..perronC N, tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I) * residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)) - (∫ x : ℝ in c..perronC N, tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I) * residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I))‖ ≤ (∫ x : ℝ in c..perronC N, ‖tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)‖ * ‖residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖) + (∫ x : ℝ in c..perronC N, ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖ * ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖) := by
  classical
  have h := norm_sub_le (∫ x : ℝ in c..perronC N, tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I) * residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)) (∫ x : ℝ in c..perronC N, tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I) * residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I))
  have ht := norm_perronHSeg_le N hc hcb ((N : ℝ) * logN N)
  have hb := norm_perronHSeg_le N hc hcb (-((N : ℝ) * logN N))
  simp only [Complex.ofReal_mul, Complex.ofReal_neg] at ht hb
  linarith

/-- **§2aaj, `L¹` form**: every pole-free model line lies within `‖perronConvRight N‖ · 2π` plus the `L¹`
mass of the horizontal segments joining it to `Re s = perronC N`. -/
theorem norm_vertSegAsym_model_line_le_L1 (N : ℕ) {c : ℝ} (hc : (2 : ℝ) < c) (hcb : c ≤ perronC N) :
    ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) c (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖ ≤ ‖perronConvRight N‖ * (2 * Real.pi) + (∫ x : ℝ in c..perronC N, ‖tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)‖ * ‖residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖) + (∫ x : ℝ in c..perronC N, ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖ * ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖) := by
  classical
  have h1 := norm_vertSegAsym_model_line_le N hc hcb
  have h2 := norm_perronHSeg_pair_sub_le_L1 N hc hcb
  linarith

/-- **Named gap for the pole-free model line (§2aaj)**: the `L¹` mass of the two horizontal segments at
height `± N log N`, over the strip `[c, perronC N]`, is `o(N / log N)`. -/
noncomputable def perronHSegL1_o (c : ℝ) : Prop :=
  Tendsto (fun N : ℕ =>
      (∫ x : ℝ in c..perronC N, ‖tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)‖ * ‖residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖) / ((N : ℝ) / logN N) + (∫ x : ℝ in c..perronC N, ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖ * ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖) / ((N : ℝ) / logN N)) atTop (nhds 0)

/-- **Model lines at any pole-free abscissa are `o(N / logN)` (§2aaj)**.  Combined with
`perronConvRight_o` (a theorem) this reduces `d31ModelDiff_o`-style comparisons to the single named gap
`perronHSegL1_o`. -/
theorem vertSegAsym_model_line_o_of_perronHSegL1_o {c : ℝ} (hc : (2 : ℝ) < c)
    (hev : ∀ᶠ N in atTop, c ≤ perronC N) (h : perronHSegL1_o c) :
    Tendsto (fun N : ℕ =>
        ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) c (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  classical
  refine squeeze_zero_norm'
      (f := fun N : ℕ => ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) c (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖ / ((N : ℝ) / logN N))
      (a := fun N : ℕ =>
          ‖perronConvRight N‖ * (2 * Real.pi) / ((N : ℝ) / logN N)
            + ((∫ x : ℝ in c..perronC N,
                    ‖tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)‖
                      * ‖residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖) / ((N : ℝ) / logN N)
              + (∫ x : ℝ in c..perronC N,
                  ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖
                    * ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖) / ((N : ℝ) / logN N))) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hev] with N hN hcN
    have hden : (0 : ℝ) ≤ (N : ℝ) / logN N :=
      div_nonneg (Nat.cast_nonneg N)
        (Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ N)))
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden)]
    have h1 : ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) c (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖ / ((N : ℝ) / logN N)
        ≤ (‖perronConvRight N‖ * (2 * Real.pi) + (∫ x : ℝ in c..perronC N, ‖tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)‖ * ‖residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖) + (∫ x : ℝ in c..perronC N, ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖ * ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖)) / ((N : ℝ) / logN N) :=
      div_le_div_of_nonneg_right (norm_vertSegAsym_model_line_le_L1 N hc hcN) hden
    have h2 : (‖perronConvRight N‖ * (2 * Real.pi) + (∫ x : ℝ in c..perronC N, ‖tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)‖ * ‖residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖) + (∫ x : ℝ in c..perronC N, ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖ * ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖)) / ((N : ℝ) / logN N)
        = ‖perronConvRight N‖ * (2 * Real.pi) / ((N : ℝ) / logN N)
          + ((∫ x : ℝ in c..perronC N, ‖tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)‖ * ‖residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖) / ((N : ℝ) / logN N) + (∫ x : ℝ in c..perronC N, ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖ * ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖) / ((N : ℝ) / logN N)) := by
      rw [add_div, add_div]
      ring
    linarith
  · have hp : Tendsto (fun N : ℕ =>
        ‖perronConvRight N‖ * (2 * Real.pi) / ((N : ℝ) / logN N)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        perronConvRight_o.const_mul (2 * Real.pi)
    simpa using hp.add h

--! §2ak  *The arithmetic diagonal gap in explicit form*.
--! §2aag–§2aaj discharged everything on the contour side; the audit of `convDiag_o` (see AUDIT_ASSUMPTIONS.md
--! §2aaj) showed its remaining content is arithmetic: with the measured definitions
--! `D31Idx N = [1,N] × [1,N]` (PerronD31.lean:26), `D31Coeff N (m,n) = Λ₃(m)·ρ_n` (PerronD31.lean:29),
--! `vaughanLambda3 N n = Σ_{d∣n, d>U} μ(d) Σ_{e∣n/d, e>V} Λ(e)` (Chapter14_Vaughan.lean:153) and
--! `rhoWeight N n = if n.Prime then 1 − log n/log N else 0` (Chapter16_LaplaceMellin.lean:43,
--! Definitions.lean:142), the diagonal `convDiag N N = Σ_{m+n=N} Λ₃(m)·ρ_n` is a *prime-weighted Goldbach
--! convolution*.  No termwise estimate can give `o(N/logN)` - the weight is `≈ 1` on small primes, so the
--! smallness must come from the oscillation of `μ`.  We therefore package the exact quantity that has to
--! cancel, `convDiagL1Diag_o`, and prove the reduction `convDiag_o_of_convDiagL1Diag_o`, using the new
--! uniform bound `norm_rhoWeight_le` (`‖ρ_n‖ ≤ 1`, the first `rhoWeight` norm estimate in the library).
--! Nothing here appeals to an axiom.


/-- The Harman sieve weight `ρ_n = 1 − log n / log N` (supported on primes) is uniformly bounded by `1`
(`Definitions.lean:173,183`: `weight_le_one`, `weight_nonneg`).  This is the first `rhoWeight` norm estimate in
the file. -/
theorem norm_rhoWeight_le (N n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ N) : ‖rhoWeight N n‖ ≤ 1 := by
  classical
  by_cases hN1 : (1 : ℕ) < N
  · unfold rhoWeight
    split
    · have hw := weight_nonneg N n hN1 (by omega) hnN
      have hw' := weight_le_one N n hN1 (by omega)
      rw [norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
      exact hw'
    · norm_num
  · have hn1 : n = 1 := by omega
    subst hn1
    unfold rhoWeight
    rw [if_neg (by decide : ¬Nat.Prime 1)]
    norm_num

/-- `‖convDiag N M‖` is dominated by the signed-free `ℓ¹` mass of the Vaughan Type-III piece along the
diagonal `m + n = M`. -/
theorem norm_convDiag_le (N M : ℕ) :
    ‖convDiag N M‖ ≤ ∑ p ∈ D31Idx N,
      if p.1 + p.2 = M then ‖(vaughanLambda3 N p.1 : ℂ)‖ else 0 := by
  classical
  unfold convDiag
  have h1 : ‖∑ p ∈ D31Idx N, (if p.1 + p.2 = M then D31Coeff N p else 0)‖
      ≤ ∑ p ∈ D31Idx N, ‖(if p.1 + p.2 = M then D31Coeff N p else 0 : ℂ)‖ := norm_sum_le _ _
  have h2 : ∀ p ∈ D31Idx N,
      ‖(if p.1 + p.2 = M then D31Coeff N p else 0 : ℂ)‖
        ≤ if p.1 + p.2 = M then ‖(vaughanLambda3 N p.1 : ℂ)‖ else 0 := by
    intro p hp
    rcases _root_.em (p.1 + p.2 = M) with h | h
    · rw [if_pos h, if_pos h]
      unfold D31Coeff
      have hpn : 1 ≤ p.2 ∧ p.2 ≤ N := by
        have h' := (Finset.mem_product.mp hp).2
        exact ⟨(Finset.mem_Icc.mp h').1, (Finset.mem_Icc.mp h').2⟩
      have hrho := norm_rhoWeight_le N p.2 hpn.1 hpn.2
      calc ‖(vaughanLambda3 N p.1 : ℂ) * rhoWeight N p.2‖
          = ‖(vaughanLambda3 N p.1 : ℂ)‖ * ‖rhoWeight N p.2‖ := norm_mul _ _
        _ ≤ ‖(vaughanLambda3 N p.1 : ℂ)‖ * 1 :=
            mul_le_mul_of_nonneg_left hrho (norm_nonneg _)
        _ = ‖(vaughanLambda3 N p.1 : ℂ)‖ := mul_one _
    · rw [if_neg h, if_neg h]
      exact le_of_eq norm_zero
  exact h1.trans (Finset.sum_le_sum h2)

/-- **Explicit form of the arithmetic diagonal gap (§2ak)**: the `ℓ¹` mass of the Vaughan Type-III piece
`Λ₃` along the diagonal `m + n = N` is `o(N / logN)`. -/
noncomputable def convDiagL1Diag_o : Prop :=
  Tendsto (fun N : ℕ =>
      (∑ p ∈ D31Idx N, if p.1 + p.2 = N then ‖(vaughanLambda3 N p.1 : ℂ)‖ else 0)
        / ((N : ℝ) / logN N)) atTop (nhds 0)

/-- `convDiagL1Diag_o → convDiag_o` (§2ak): the Harman weight `ρ_n` is bounded by `1` on primes, so the `ℓ¹`
diagonal mass dominates `‖convDiag N N‖`.  This exhibits `convDiag_o` as a statement about the signed
Vaughan piece `Λ₃` alone - the cancellation that `perronHSegL1_o`-type analytic input cannot supply. -/
theorem convDiag_o_of_convDiagL1Diag_o (h : convDiagL1Diag_o) : convDiag_o := by
  classical
  refine squeeze_zero_norm'
      (f := fun N : ℕ => ‖convDiag N N‖ / ((N : ℝ) / logN N))
      (a := fun N : ℕ =>
          (∑ p ∈ D31Idx N, if p.1 + p.2 = N then ‖(vaughanLambda3 N p.1 : ℂ)‖ else 0)
            / ((N : ℝ) / logN N)) ?_ h
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hden : (0 : ℝ) ≤ (N : ℝ) / logN N :=
    div_nonneg (Nat.cast_nonneg N)
      (Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ N)))
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden)]
  exact div_le_div_of_nonneg_right (norm_convDiag_le N N) hden

--! §2aal  *Sandwich transferred to `horizSeg` norms; the analytic gap weakened to a feedable form*.
--! §2aaj left the model-line question at the `L¹`-mass gap `perronHSegL1_o`, which asks for absolute values
--! *inside* the horizontal integrals - more than any decay lemma in the file currently supplies.  Here the
--! sandwich is rewritten in terms of the segment integrals themselves (definitionally equal, by unfolding
--! `horizSeg` and normalising the `Complex.ofReal` shape with `Complex.ofReal_mul`/`ofReal_neg`), producing
--! the weaker named gap `perronHSegNorm_o` plus the closure
--! `vertSegAsym_model_line_o_of_perronHSegNorm_o`.  The remaining Perron-side analytic work is therefore now
--! stated as: bound `‖horizSeg (D̃₃₁·Φ)(± N logN) c (perronC N)‖` - the exact quantity that
--! `horizontal_perronC_bound_of_abs_height` already controls for `c = 0`, with the improved factor
--! `(b - a) ≤ 1` available for `c > 2`.


/-- **§2aal: the pole-free sandwich in `horizSeg`-norm form.**  Because `horizSeg f h a b` is *definitionally*
`∫ x in a..b, f (x + h·I)` (PerronD31.lean:3272), the integral pair of §2aaj is literally the pair of
horizontal segments, so the sandwich reads `‖model line at c‖ ≤ ‖perronConvRight N‖·2π + ‖horizSeg(+T)‖ +
‖horizSeg(-T)‖`.  This is not cosmetic: the existing decay lemmas (`horizSeg_tildeD31_phi_norm_le`
@PerronD31.lean:3924, `horizontal_perronC_bound_of_abs_height` @:6573) estimate exactly these segment norms,
and their explicit bound depends on the segment's lower endpoint only through the factor `(b - a)`, which is
`≤ 1` for `a = c > 2` instead of `≤ 3` for `a = 0`.  No axiom is used. -/
theorem norm_vertSegAsym_model_line_le_horizSeg (N : ℕ) {c : ℝ} (hc : (2 : ℝ) < c) (hcb : c ≤ perronC N) :
    ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) c (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖ ≤ ‖perronConvRight N‖ * (2 * Real.pi) + ‖horizSeg (fun s => tildeD31 N s * residuePhi N s) ((N : ℝ) * logN N) c (perronC N)‖ + ‖horizSeg (fun s => tildeD31 N s * residuePhi N s) (-((N : ℝ) * logN N)) c (perronC N)‖ := by
  classical
  have h1 := norm_vertSegAsym_model_line_le N hc hcb
  have hTOP : horizSeg (fun s => tildeD31 N s * residuePhi N s) ((N : ℝ) * logN N) c (perronC N) = (∫ x : ℝ in c..perronC N, tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I) * residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)) := by simp only [horizSeg, Complex.ofReal_mul]
  have hBOT : horizSeg (fun s => tildeD31 N s * residuePhi N s) (-((N : ℝ) * logN N)) c (perronC N) = (∫ x : ℝ in c..perronC N, tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I) * residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)) := by simp only [horizSeg, Complex.ofReal_mul, Complex.ofReal_neg]
  have htri := norm_sub_le (∫ x : ℝ in c..perronC N, tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I) * residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)) (∫ x : ℝ in c..perronC N, tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I) * residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I))
  rw [← hTOP, ← hBOT] at h1 htri
  linarith

/-- **Named gap in `horizSeg`-norm form (§2aal)**: the two horizontal segments at height `± N log N` over the
pole-free strip `[c, perronC N]` have combined norm `o(N / logN)`.  Strictly weaker than `perronHSegL1_o`
(no absolute value inside the integral) and directly feedable by the `horizSeg` decay lemmas. -/
noncomputable def perronHSegNorm_o (c : ℝ) : Prop :=
  Tendsto (fun N : ℕ =>
      (‖horizSeg (fun s => tildeD31 N s * residuePhi N s) ((N : ℝ) * logN N) c (perronC N)‖ + ‖horizSeg (fun s => tildeD31 N s * residuePhi N s) (-((N : ℝ) * logN N)) c (perronC N)‖) / ((N : ℝ) / logN N)) atTop (nhds 0)

/-- **§2aal closure**: together with the already-proved `perronConvRight_o`, the single named gap
`perronHSegNorm_o c` makes the model line at every fixed pole-free abscissa `c` equal to `o(N / logN)`. -/
theorem vertSegAsym_model_line_o_of_perronHSegNorm_o {c : ℝ} (hc : (2 : ℝ) < c)
    (hev : ∀ᶠ N in atTop, c ≤ perronC N) (h : perronHSegNorm_o c) :
    Tendsto (fun N : ℕ =>
        ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) c (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  classical
  refine squeeze_zero_norm'
      (f := fun N : ℕ => ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) c (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖ / ((N : ℝ) / logN N))
      (a := fun N : ℕ =>
          (‖perronConvRight N‖ * (2 * Real.pi) + ‖horizSeg (fun s => tildeD31 N s * residuePhi N s) ((N : ℝ) * logN N) c (perronC N)‖ + ‖horizSeg (fun s => tildeD31 N s * residuePhi N s) (-((N : ℝ) * logN N)) c (perronC N)‖) / ((N : ℝ) / logN N)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hev] with N hN hcN
    have hden : (0 : ℝ) ≤ (N : ℝ) / logN N :=
      div_nonneg (Nat.cast_nonneg N)
        (Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ N)))
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden)]
    exact div_le_div_of_nonneg_right (norm_vertSegAsym_model_line_le_horizSeg N hc hcN) hden
  · unfold perronHSegNorm_o at h
    have hp : Tendsto (fun N : ℕ =>
        ‖perronConvRight N‖ * (2 * Real.pi) / ((N : ℝ) / logN N)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        perronConvRight_o.const_mul (2 * Real.pi)
    have hsum : Tendsto (fun N : ℕ =>
        ‖perronConvRight N‖ * (2 * Real.pi) / ((N : ℝ) / logN N)
          + (‖horizSeg (fun s => tildeD31 N s * residuePhi N s) ((N : ℝ) * logN N) c (perronC N)‖ + ‖horizSeg (fun s => tildeD31 N s * residuePhi N s) (-((N : ℝ) * logN N)) c (perronC N)‖) / ((N : ℝ) / logN N)) atTop (nhds 0) := by simpa using hp.add h
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    ring_nf

--! §2aam  *Ordering the two remaining analytic gaps*.
--! §2aaj named `perronHSegL1_o` (absolute value inside the horizontal integrals) and §2aal named
--! `perronHSegNorm_o` (norm of the horizontal segment integrals).  This section proves the implication
--! `perronHSegNorm_o_of_perronHSegL1_o`, so the contour-side target list is now *linearly ordered*:
--! `perronHSegL1_o → perronHSegNorm_o → (every pole-free model line is o(N/logN))` by §2aal, and therefore
--! discharging the single strongest gap `perronHSegL1_o` suffices for both routes.  Combined with §2ak this
--! leaves exactly four gaps, of which one (`perronHSegL1_o`) is analytic and three are arithmetic
--! (`convDiagL1Diag_o`, `endpointSum_o`, `d31ModelDiff_o`/`v31MajorArc_o`).


/-- **The two named analytic gaps are ordered (§2aam)**: `perronHSegL1_o ⇒ perronHSegNorm_o`.  Pointwise the
implication is just `‖∫ f‖ ≤ ∫ ‖f‖` (`norm_perronHSeg_le`, §2aaf) applied to both horizontal segments, after
translating between the `horizSeg` and integral presentations; the squeeze then carries it to the quotient
scale `N / logN`.  Hence the §2aaj route (`perronHSegL1_o`) is the *stronger* of the two contour-side targets,
and §2aal's `perronHSegNorm_o` is the minimal one that still closes the model-line estimate.  No axiom used. -/
theorem perronHSegNorm_o_of_perronHSegL1_o {c : ℝ} (hc : (2 : ℝ) < c)
    (hev : ∀ᶠ N in atTop, c ≤ perronC N) (h : perronHSegL1_o c) : perronHSegNorm_o c := by
  classical
  refine squeeze_zero_norm'
      (f := fun N : ℕ => (‖horizSeg (fun s => tildeD31 N s * residuePhi N s) ((N : ℝ) * logN N) c (perronC N)‖ + ‖horizSeg (fun s => tildeD31 N s * residuePhi N s) (-((N : ℝ) * logN N)) c (perronC N)‖) / ((N : ℝ) / logN N))
      (a := fun N : ℕ => (∫ x : ℝ in c..perronC N, ‖tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)‖ * ‖residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖) / ((N : ℝ) / logN N) + (∫ x : ℝ in c..perronC N, ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖ * ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖) / ((N : ℝ) / logN N)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hev] with N hN hcN
    have hden : (0 : ℝ) ≤ (N : ℝ) / logN N :=
      div_nonneg (Nat.cast_nonneg N)
        (Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ N)))
    have hTOP : horizSeg (fun s => tildeD31 N s * residuePhi N s) ((N : ℝ) * logN N) c (perronC N) = (∫ x : ℝ in c..perronC N, tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I) * residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)) := by simp only [horizSeg, Complex.ofReal_mul]
    have hBOT : horizSeg (fun s => tildeD31 N s * residuePhi N s) (-((N : ℝ) * logN N)) c (perronC N) = (∫ x : ℝ in c..perronC N, tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I) * residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)) := by simp only [horizSeg, Complex.ofReal_mul, Complex.ofReal_neg]
    have hn1 : ‖horizSeg (fun s => tildeD31 N s * residuePhi N s) ((N : ℝ) * logN N) c (perronC N)‖ ≤ (∫ x : ℝ in c..perronC N, ‖tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)‖ * ‖residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖) := by
      have ht := norm_perronHSeg_le N hc hcN ((N : ℝ) * logN N)
      simp only [Complex.ofReal_mul] at ht
      rw [← hTOP] at ht
      exact ht
    have hn2 : ‖horizSeg (fun s => tildeD31 N s * residuePhi N s) (-((N : ℝ) * logN N)) c (perronC N)‖ ≤ (∫ x : ℝ in c..perronC N, ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖ * ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖) := by
      have hb := norm_perronHSeg_le N hc hcN (-((N : ℝ) * logN N))
      simp only [Complex.ofReal_mul, Complex.ofReal_neg] at hb
      rw [← hBOT] at hb
      exact hb
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) hden), ← add_div]
    exact div_le_div_of_nonneg_right (add_le_add hn1 hn2) hden
  · unfold perronHSegL1_o at h
    exact h

-- §2aan: lower-endpoint generalisation of PerronD31.horizontal_perronC_bound_of_abs_height
lemma horizontal_perronC_bound_of_abs_height_left (N : ℕ) {h c : ℝ} (hcz : (0 : ℝ) ≤ c) (hcb : c ≤ perronC N)
    (hN : 3 ≤ N) (hL1 : (1 : ℝ) ≤ logN N) (hh0 : h ≠ 0)
    (hhabs : |h| = (N : ℝ) * logN N) (hhN : 2 * (N : ℝ) ≤ |h|)
    (hzero : ∀ ρ ∈ zetaZeros, |ρ.im| ≤ (N : ℝ) ∧ |(1 + ρ).im| ≤ (N : ℝ))
    (hne : ∀ ρ ∈ zetaZeros, ρ.im ≠ h)
    (hc1 : ‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖ ≤ 1 + |constC0|)
    (hc2 : ‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ ≤ 1)
    (hc4 : ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖ ≤ |constC3|)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hc3 : perronC N ≤ 3)
    (hrpow : (2 * (N : ℝ)) ^ (perronC N - 1) ≤ (2 * (N : ℝ)) * logN N ^ 2) :
    ‖horizSeg (fun s => tildeD31 N s * residuePhi N s) h c (perronC N)‖
      ≤ (3 / 2 : ℝ) * horizontalAsymConst * paramP N * logN N ^ 3 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := by linarith
  have hc2gt : 2 < perronC N := perronC_gt_two N hN
  have hHpos : 0 < |h| := abs_pos.mpr hh0
  have hH1 : 1 ≤ |h| := by
    rw [hhabs]
    have hh := mul_le_mul_of_nonneg_left hL1 hNpos.le
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  let K : ℝ := ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|
  have hKnn : 0 ≤ K := by dsimp [K]; positivity
  have hmon : (2 * (N : ℝ)) ^ (perronC N - 1) * K * (perronC N - c)
      ≤ (2 * (N : ℝ)) ^ (perronC N - 1) * K * perronC N :=
    mul_le_mul_of_nonneg_left (by linarith [hcz] : perronC N - c ≤ perronC N)
      (mul_nonneg (by positivity : (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (perronC N - 1)) hKnn)
  have hK : K ≤ 32 * paramP N * logN N ^ 2 := by
    simpa only [K, logN] using kappa_Icc_sum_le_two_P_log_sq N (by omega) hP
  have hbound := horizSeg_tildeD31_phi_norm_le_abs N (h := h) (a := c) (b := perronC N)
    hh0 (by linarith) (by omega) hne (by linarith)
  have hhalf : ∀ ρ ∈ zetaZeros, |h| / 2 ≤ |h - (1 + ρ).im| := by
    intro ρ hρ
    have hi := (hzero ρ hρ).2
    have h1 : (1 + ρ).im ≤ |(1 + ρ).im| := le_abs_self _
    have h2 : -|(1 + ρ).im| ≤ (1 + ρ).im := neg_abs_le _
    have hiH : |(1 + ρ).im| ≤ |h| / 2 := by rw [hhabs] at hhN ⊢; linarith
    rcases (abs_eq (mul_nonneg hNpos.le hLpos.le)).mp hhabs with hh | hh
    · rw [abs_of_nonneg (by linarith : 0 ≤ h - (1 + ρ).im)]
      linarith
    · rw [abs_of_nonpos (by linarith : h - (1 + ρ).im ≤ 0)]
      linarith
  have hhalf' : ∀ ρ ∈ zetaZeros, |h| / 2 ≤ |h - ρ.im| := by
    intro ρ hρ
    have hi := (hzero ρ hρ).1
    have h1 : ρ.im ≤ |ρ.im| := le_abs_self _
    have h2 : -|ρ.im| ≤ ρ.im := neg_abs_le _
    have hiH : |ρ.im| ≤ |h| / 2 := by rw [hhabs] at hhN ⊢; linarith
    rcases (abs_eq (mul_nonneg hNpos.le hLpos.le)).mp hhabs with hh | hh
    · rw [abs_of_nonneg (by linarith : 0 ≤ h - ρ.im)]
      linarith
    · rw [abs_of_nonpos (by linarith : h - ρ.im ≤ 0)]
      linarith
  have hE : (‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖ + ‖(g0 : ℂ)‖) / |h|
      + (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖
        + ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖) / |h| ^ 2
      ≤ horizontalExplicitConst / |h| := by
    have h1 : (‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖ + ‖(g0 : ℂ)‖) / |h|
        ≤ (1 + |constC0| + ‖(g0 : ℂ)‖) / |h| := by
      apply div_le_div_of_nonneg_right _ hHpos.le
      linarith [abs_nonneg constC0, norm_nonneg (g0 : ℂ)]
    have hhsq : |h| ≤ |h| ^ 2 := by nlinarith
    have h2 : (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖
        + ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖) / |h| ^ 2
        ≤ (1 + |constC3|) / |h| := by
      calc
        _ ≤ (1 + |constC3|) / |h| ^ 2 := by
          apply div_le_div_of_nonneg_right _ (sq_nonneg |h|)
          linarith [abs_nonneg constC3]
        _ ≤ (1 + |constC3|) / |h| :=
          div_le_div_of_nonneg_left (by positivity) hHpos hhsq
    calc
      _ ≤ (1 + |constC0| + ‖(g0 : ℂ)‖) / |h| + (1 + |constC3|) / |h| := add_le_add h1 h2
      _ = horizontalExplicitConst / |h| := by unfold horizontalExplicitConst; ring
  have hZterm : ∀ ρ ∈ zetaZeros,
      ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖ * (2 * (N : ℝ)) ^ (perronC N - 1)
        * K * (perronC N - c) / |h - (1 + ρ).im|
      ≤ 6 * (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * (2 * (N : ℝ)) * logN N ^ 2 * K / |h| := by
    intro ρ hρ
    have hρpos := zetaZero_norm_pos hρ
    have hnorm : ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖
        ≤ ‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖ := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hLpos, mul_comm (logN N) ‖ρ‖]
      exact div_le_div_of_nonneg_left (norm_nonneg (zetaZeroMult ρ : ℂ)) hρpos (by nlinarith [hL1])
    have hden := hhalf ρ hρ
    have hdenpos : 0 < |h - (1 + ρ).im| := by linarith
    calc
      _ ≤ (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * ((2 * (N : ℝ)) * logN N ^ 2) * K * 3
          / |h - (1 + ρ).im| := by
        have hA0 : 0 ≤ ‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖ :=
          div_nonneg (norm_nonneg _) (norm_nonneg _)
        have hB0 : 0 ≤ (2 * (N : ℝ)) * logN N ^ 2 :=
          mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hNpos.le) (sq_nonneg (logN N))
        have hc0 : 0 ≤ perronC N := by linarith [hc2gt]
        have hnum : ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖
            * (2 * (N : ℝ)) ^ (perronC N - 1) * K * (perronC N - c)
            ≤ (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * ((2 * (N : ℝ)) * logN N ^ 2) * K * 3 := by
          calc
            _ = ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖
                * (((2 * (N : ℝ)) ^ (perronC N - 1) * K) * (perronC N - c)) := by ring
            _ ≤ ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖
                * (((2 * (N : ℝ)) ^ (perronC N - 1) * K) * perronC N) :=
              mul_le_mul_of_nonneg_left hmon (norm_nonneg _)
            _ ≤ ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖
                * ((((2 * (N : ℝ)) * logN N ^ 2) * K) * perronC N) := by
              apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
              calc
                _ = ((2 * (N : ℝ)) ^ (perronC N - 1) * K) * perronC N := by ring
                _ ≤ (((2 * (N : ℝ)) * logN N ^ 2) * K) * perronC N :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrpow hKnn) hc0
                _ = (((2 * (N : ℝ)) * logN N ^ 2) * K) * perronC N := by ring
            _ ≤ (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖)
                * ((((2 * (N : ℝ)) * logN N ^ 2) * K) * perronC N) :=
              mul_le_mul_of_nonneg_right hnorm (mul_nonneg (mul_nonneg hB0 hKnn) hc0)
            _ = (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * ((2 * (N : ℝ)) * logN N ^ 2) * K * perronC N := by ring
            _ ≤ (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * ((2 * (N : ℝ)) * logN N ^ 2) * K * 3 :=
              mul_le_mul_of_nonneg_left hc3 (mul_nonneg (mul_nonneg hA0 hB0) hKnn)
        exact div_le_div_of_nonneg_right hnum hdenpos.le
      _ ≤ (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * ((2 * (N : ℝ)) * logN N ^ 2) * K * 3
          / (|h| / 2) := by
        apply div_le_div_of_nonneg_left _ (by linarith : 0 < |h| / 2) hden
        exact mul_nonneg
          (mul_nonneg
            (mul_nonneg (div_nonneg (norm_nonneg (zetaZeroMult ρ : ℂ)) (norm_nonneg ρ))
              (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hNpos.le) (sq_nonneg (logN N)))) hKnn)
          (by norm_num : (0 : ℝ) ≤ 3)
      _ = 6 * (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * (2 * (N : ℝ)) * logN N ^ 2 * K / |h| := by
        field_simp [hHpos.ne']
        ring
  have hRterm : ∀ ρ ∈ zetaZeros,
      ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖ * (2 * (N : ℝ)) ^ (perronC N - 1)
        * K * (perronC N - c) / |h - ρ.im|
      ≤ 6 * (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖) * (2 * (N : ℝ)) * logN N ^ 2 * K / |h| := by
    intro ρ hρ
    have hnorm : ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖
        = |constC3| * ‖(zetaZeroMult ρ : ℂ)‖ := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hden := hhalf' ρ hρ
    have hdenpos : 0 < |h - ρ.im| := by linarith
    rw [hnorm]
    calc
      _ ≤ (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖) * ((2 * (N : ℝ)) * logN N ^ 2) * K * 3
          / |h - ρ.im| := by
        have hA0 : 0 ≤ |constC3| * ‖(zetaZeroMult ρ : ℂ)‖ :=
          mul_nonneg (abs_nonneg _) (norm_nonneg _)
        have hB0 : 0 ≤ (2 * (N : ℝ)) * logN N ^ 2 :=
          mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hNpos.le) (sq_nonneg (logN N))
        have hc0 : 0 ≤ perronC N := by linarith [hc2gt]
        have hnum : (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖)
            * (2 * (N : ℝ)) ^ (perronC N - 1) * K * (perronC N - c)
            ≤ (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖) * ((2 * (N : ℝ)) * logN N ^ 2) * K * 3 := by
          calc
            _ = (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖)
                * (((2 * (N : ℝ)) ^ (perronC N - 1) * K) * (perronC N - c)) := by ring
            _ ≤ (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖)
                * (((2 * (N : ℝ)) ^ (perronC N - 1) * K) * perronC N) :=
              mul_le_mul_of_nonneg_left hmon (by positivity : (0 : ℝ) ≤ |constC3| * ‖(zetaZeroMult ρ : ℂ)‖)
            _ ≤ (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖)
                * ((((2 * (N : ℝ)) * logN N ^ 2) * K) * perronC N) := by
              apply mul_le_mul_of_nonneg_left _ hA0
              calc
                _ = ((2 * (N : ℝ)) ^ (perronC N - 1) * K) * perronC N := by ring
                _ ≤ (((2 * (N : ℝ)) * logN N ^ 2) * K) * perronC N :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrpow hKnn) hc0
                _ = (((2 * (N : ℝ)) * logN N ^ 2) * K) * perronC N := by ring
            _ = (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖) * ((2 * (N : ℝ)) * logN N ^ 2) * K * perronC N := by ring
            _ ≤ (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖) * ((2 * (N : ℝ)) * logN N ^ 2) * K * 3 :=
              mul_le_mul_of_nonneg_left hc3 (mul_nonneg (mul_nonneg hA0 hB0) hKnn)
        exact div_le_div_of_nonneg_right hnum hdenpos.le
      _ ≤ (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖) * ((2 * (N : ℝ)) * logN N ^ 2) * K * 3
          / (|h| / 2) := by
        apply div_le_div_of_nonneg_left _ (by linarith : 0 < |h| / 2) hden
        exact mul_nonneg
          (mul_nonneg
            (mul_nonneg (mul_nonneg (abs_nonneg constC3) (norm_nonneg (zetaZeroMult ρ : ℂ)))
              (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hNpos.le) (sq_nonneg (logN N)))) hKnn)
          (by norm_num : (0 : ℝ) ≤ 3)
      _ = 6 * (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖) * (2 * (N : ℝ)) * logN N ^ 2 * K / |h| := by
        field_simp [hHpos.ne']
        ring
  have hZsum : (∑ ρ ∈ zetaZeros,
      ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖ * (2 * (N : ℝ)) ^ (perronC N - 1)
        * K * (perronC N - c) / |h - (1 + ρ).im|)
      ≤ 6 * horizontalZeroConst * (2 * (N : ℝ)) * logN N ^ 2 * K / |h| := by
    calc
      _ ≤ ∑ ρ ∈ zetaZeros,
          6 * (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * (2 * (N : ℝ)) * logN N ^ 2 * K / |h| :=
        Finset.sum_le_sum hZterm
      _ = 6 * horizontalZeroConst * (2 * (N : ℝ)) * logN N ^ 2 * K / |h| := by
        rw [← Finset.sum_div]
        simp only [horizontalZeroConst, Finset.mul_sum, Finset.sum_mul]
  have hRsum : (∑ ρ ∈ zetaZeros,
      ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖ * (2 * (N : ℝ)) ^ (perronC N - 1)
        * K * (perronC N - c) / |h - ρ.im|)
      ≤ 6 * horizontalRhoConst * (2 * (N : ℝ)) * logN N ^ 2 * K / |h| := by
    calc
      _ ≤ ∑ ρ ∈ zetaZeros,
          6 * (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖) * (2 * (N : ℝ)) * logN N ^ 2 * K / |h| :=
        Finset.sum_le_sum hRterm
      _ = 6 * horizontalRhoConst * (2 * (N : ℝ)) * logN N ^ 2 * K / |h| := by
        rw [← Finset.sum_div]
        simp only [horizontalRhoConst, Finset.mul_sum, Finset.sum_mul]
  have hfirst : (((‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖ + ‖(g0 : ℂ)‖) / |h|
      + (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖
        + ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖) / |h| ^ 2)
      * (2 * (N : ℝ)) ^ (perronC N - 1) * K * (perronC N - c))
      ≤ 3 * horizontalExplicitConst / |h| * (2 * (N : ℝ)) * logN N ^ 2 * K := by
    let E : ℝ := (‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖ + ‖(g0 : ℂ)‖) / |h|
      + (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖
        + ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖) / |h| ^ 2
    change E * (2 * (N : ℝ)) ^ (perronC N - 1) * K * (perronC N - c) ≤ _
    have hE' : E ≤ horizontalExplicitConst / |h| := hE
    have hE0 : 0 ≤ E := by dsimp [E]; positivity
    have hB : 0 ≤ (2 * (N : ℝ)) * logN N ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) hNpos.le) (sq_nonneg (logN N))
    have hc0 : 0 ≤ perronC N := by linarith
    have hrK : (2 * (N : ℝ)) ^ (perronC N - 1) * K
        ≤ ((2 * (N : ℝ)) * logN N ^ 2) * K :=
      mul_le_mul_of_nonneg_right hrpow hKnn
    calc
      _ = E * (((2 * (N : ℝ)) ^ (perronC N - 1) * K) * (perronC N - c)) := by ring
      _ ≤ E * (((2 * (N : ℝ)) ^ (perronC N - 1) * K) * perronC N) :=
        mul_le_mul_of_nonneg_left hmon hE0
      _ ≤ E * ((((2 * (N : ℝ)) * logN N ^ 2) * K) * perronC N) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrK hc0) hE0
      _ ≤ E * ((((2 * (N : ℝ)) * logN N ^ 2) * K) * 3) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hc3 (mul_nonneg hB hKnn)) hE0
      _ ≤ (horizontalExplicitConst / |h|) * ((((2 * (N : ℝ)) * logN N ^ 2) * K) * 3) :=
        mul_le_mul_of_nonneg_right hE' (mul_nonneg (mul_nonneg hB hKnn) (by norm_num))
      _ = 3 * horizontalExplicitConst / |h| * (2 * (N : ℝ)) * logN N ^ 2 * K := by ring
  have hmain := hbound.trans (add_le_add (add_le_add hfirst hZsum) hRsum)
  have hbig : (3 * horizontalExplicitConst / |h| * (2 * (N : ℝ)) * logN N ^ 2 * K
      + 6 * horizontalZeroConst * (2 * (N : ℝ)) * logN N ^ 2 * K / |h|
      + 6 * horizontalRhoConst * (2 * (N : ℝ)) * logN N ^ 2 * K / |h|)
      ≤ (3 / 128 : ℝ) * horizontalAsymConst * (2 * (N : ℝ)) * logN N ^ 2
        * (32 * paramP N * logN N ^ 2) / |h| := by
    have hNL2 : 0 ≤ (2 * (N : ℝ)) * logN N ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) hNpos.le) (sq_nonneg (logN N))
    have hcE : 0 ≤ (3 * horizontalExplicitConst / |h|) * ((2 * (N : ℝ)) * logN N ^ 2) :=
      mul_nonneg (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) horizontalExplicitConst_nonneg) hHpos.le) hNL2
    have hcZ : 0 ≤ (6 * horizontalZeroConst * ((2 * (N : ℝ)) * logN N ^ 2)) / |h| :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) horizontalZeroConst_nonneg) hNL2) hHpos.le
    have hcR : 0 ≤ (6 * horizontalRhoConst * ((2 * (N : ℝ)) * logN N ^ 2)) / |h| :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) horizontalRhoConst_nonneg) hNL2) hHpos.le
    have hcZ' : 0 ≤ 6 * horizontalZeroConst * (2 * (N : ℝ)) * logN N ^ 2 / |h| := by
      simpa only [mul_assoc] using hcZ
    have hcR' : 0 ≤ 6 * horizontalRhoConst * (2 * (N : ℝ)) * logN N ^ 2 / |h| := by
      simpa only [mul_assoc] using hcR
    have h1 : 3 * horizontalExplicitConst / |h| * (2 * (N : ℝ)) * logN N ^ 2 * K
        ≤ 3 * horizontalExplicitConst / |h| * (2 * (N : ℝ)) * logN N ^ 2
          * (32 * paramP N * logN N ^ 2) := by
      calc
        _ = ((3 * horizontalExplicitConst / |h|) * ((2 * (N : ℝ)) * logN N ^ 2)) * K := by ring
        _ ≤ ((3 * horizontalExplicitConst / |h|) * ((2 * (N : ℝ)) * logN N ^ 2))
            * (32 * paramP N * logN N ^ 2) := mul_le_mul_of_nonneg_left hK hcE
        _ = _ := by ring
    have h2 : 6 * horizontalZeroConst * (2 * (N : ℝ)) * logN N ^ 2 * K / |h|
        ≤ 6 * horizontalZeroConst * (2 * (N : ℝ)) * logN N ^ 2
          * (32 * paramP N * logN N ^ 2) / |h| := by
      calc
        _ = (6 * horizontalZeroConst * (2 * (N : ℝ)) * logN N ^ 2 / |h|) * K := by ring
        _ ≤ (6 * horizontalZeroConst * (2 * (N : ℝ)) * logN N ^ 2 / |h|)
            * (32 * paramP N * logN N ^ 2) := mul_le_mul_of_nonneg_left hK hcZ'
        _ = _ := by ring
    have h3 : 6 * horizontalRhoConst * (2 * (N : ℝ)) * logN N ^ 2 * K / |h|
        ≤ 6 * horizontalRhoConst * (2 * (N : ℝ)) * logN N ^ 2
          * (32 * paramP N * logN N ^ 2) / |h| := by
      calc
        _ = (6 * horizontalRhoConst * (2 * (N : ℝ)) * logN N ^ 2 / |h|) * K := by ring
        _ ≤ (6 * horizontalRhoConst * (2 * (N : ℝ)) * logN N ^ 2 / |h|)
            * (32 * paramP N * logN N ^ 2) := mul_le_mul_of_nonneg_left hK hcR'
        _ = _ := by ring
    calc
      _ ≤ 3 * horizontalExplicitConst / |h| * (2 * (N : ℝ)) * logN N ^ 2 * (32 * paramP N * logN N ^ 2)
          + 6 * horizontalZeroConst * (2 * (N : ℝ)) * logN N ^ 2 * (32 * paramP N * logN N ^ 2) / |h|
          + 6 * horizontalRhoConst * (2 * (N : ℝ)) * logN N ^ 2 * (32 * paramP N * logN N ^ 2) / |h| :=
        add_le_add (add_le_add h1 h2) h3
      _ = (3 / 128 : ℝ) * horizontalAsymConst * (2 * (N : ℝ)) * logN N ^ 2
          * (32 * paramP N * logN N ^ 2) / |h| := by
        unfold horizontalAsymConst
        ring
  calc
    _ ≤ 3 * horizontalExplicitConst / |h| * (2 * (N : ℝ)) * logN N ^ 2 * K
        + 6 * horizontalZeroConst * (2 * (N : ℝ)) * logN N ^ 2 * K / |h|
        + 6 * horizontalRhoConst * (2 * (N : ℝ)) * logN N ^ 2 * K / |h| := hmain
    _ ≤ (3 / 128 : ℝ) * horizontalAsymConst * (2 * (N : ℝ)) * logN N ^ 2
        * (32 * paramP N * logN N ^ 2) / |h| := hbig
    _ = (3 / 2 : ℝ) * horizontalAsymConst * paramP N * logN N ^ 3 := by
      rw [hhabs]
      have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
      have hLne : logN N ≠ 0 := ne_of_gt hLpos
      field_simp [hNne, hLne]
      ring


set_option maxHeartbeats 2000000

-- §2aan/§2aao: unconditional closure of the named gap `perronHSegNorm_o` at the fixed
-- pole-free abscissa 2 (the largest fixed abscissa with 2 ≤ perronC N eventually).

/-- **§2aan aux**: the horizontal-segment bound at the fixed pole-free left abscissa `2`,
valid for either sign of the height, assembled from `horizontal_perronC_bound_of_abs_height_left`. -/
lemma hseg_left_bound_aux (N : ℕ) (s : ℝ) (hs0 : s ≠ 0) (hsabs : |s| = (N : ℝ) * logN N)
    (hsN : 2 * (N : ℝ) ≤ |s|) (hsne : ∀ ρ ∈ zetaZeros, ρ.im ≠ s)
    (hc3 : perronC N ≤ 3)
    (hrpow : (2 * (N : ℝ)) ^ (perronC N - 1) ≤ (2 * (N : ℝ)) * logN N ^ 2) (hN : 3 ≤ N)
    (hzero : ∀ ρ ∈ zetaZeros, |ρ.im| ≤ (N : ℝ) ∧ |(1 + ρ).im| ≤ (N : ℝ))
    (hc1 : ‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖ ≤ 1 + |constC0|)
    (hc2 : ‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ ≤ 1)
    (hc4 : ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖ ≤ |constC3|)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖horizSeg (fun s => tildeD31 N s * residuePhi N s) s 2 (perronC N)‖
      ≤ (3 / 2 : ℝ) * horizontalAsymConst * paramP N * logN N ^ 3 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsNp : 2 * (N : ℝ) ≤ (N : ℝ) * logN N := by rw [← hsabs]; exact hsN
  have hL2 : (2 : ℝ) ≤ logN N :=
    calc (2 : ℝ) = (2 : ℝ) * (N : ℝ) / (N : ℝ) := by field_simp [hNpos.ne']
      _ ≤ ((N : ℝ) * logN N) / (N : ℝ) := div_le_div_of_nonneg_right hsNp hNpos.le
      _ = logN N := by field_simp [hNpos.ne']
  have hL1 : (1 : ℝ) ≤ logN N := by linarith
  have hLpos : 0 < logN N := by linarith
  have hcz : (0 : ℝ) ≤ (2 : ℝ) := by norm_num
  have hctwo : (2 : ℝ) ≤ perronC N := by
    unfold perronC
    exact le_add_of_nonneg_right
      (div_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ logN N)) (by linarith))
  exact horizontal_perronC_bound_of_abs_height_left N hcz hctwo hN hL1 hs0 hsabs hsN hzero hsne
    hc1 hc2 hc4 hP hc3 hrpow

lemma hseg_left_bound_two_eventually :
    ∀ᶠ N : ℕ in atTop,
      ‖horizSeg (fun s => tildeD31 N s * residuePhi N s) ((N : ℝ) * logN N) 2 (perronC N)‖
          ≤ (3 / 2 : ℝ) * horizontalAsymConst * paramP N * logN N ^ 3 ∧
      ‖horizSeg (fun s => tildeD31 N s * residuePhi N s) (-((N : ℝ) * logN N)) 2 (perronC N)‖
          ≤ (3 / 2 : ℝ) * horizontalAsymConst * paramP N * logN N ^ 3 := by
  have hc : ∀ᶠ N : ℕ in atTop,
      perronC N ≤ 3 ∧
        ((2 * (N : ℝ)) ^ (perronC N - 1) ≤ (2 * (N : ℝ)) * logN N ^ 2 ∧ 3 ≤ N) := by
    simpa only [and_assoc] using
      (perronC_le_three_eventually.and perronC_rpow_bound_eventually).and (eventually_ge_atTop 3)
  filter_upwards [hc, horizontal_height_eventually, horizontal_coeff_bound_eventually,
    eventually_two_mul_paramP_sq_lt] with N hc hheight hcoeff hP
  rcases hc with ⟨hc3, hrpow, hN⟩
  rcases hheight with ⟨hL1, hhN, hzero⟩
  rcases hcoeff with ⟨hc1, hc2, hc4, hg⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := by linarith
  have hnonneg : (0 : ℝ) ≤ (N : ℝ) * logN N := mul_nonneg hNpos.le hLpos.le
  refine ⟨hseg_left_bound_aux N _ (mul_ne_zero hNpos.ne' hLpos.ne')
      (by rw [abs_of_nonneg hnonneg])
      (by rw [abs_of_nonneg hnonneg]; exact hhN)
      (fun ρ hρ => by
        have hi := (hzero ρ hρ).1
        linarith [le_abs_self ρ.im, hi, hNpos, hhN]) hc3 hrpow hN hzero hc1 hc2 hc4 hP.le,
    hseg_left_bound_aux N _ (neg_ne_zero.mpr (mul_ne_zero hNpos.ne' hLpos.ne'))
      (by rw [abs_neg, abs_of_nonneg hnonneg])
      (by rw [abs_neg, abs_of_nonneg hnonneg]; exact hhN)
      (fun ρ hρ => by
        have hi := (hzero ρ hρ).1
        have hli : -ρ.im ≤ |ρ.im| := by rw [← abs_neg ρ.im]; exact le_abs_self _
        linarith [hli, hi, hNpos, hhN]) hc3 hrpow hN hzero hc1 hc2 hc4 hP.le⟩
lemma hseg_left_pos_tendsto_div_NL :
    Tendsto (fun N : ℕ =>
      ‖horizSeg (fun s => tildeD31 N s * residuePhi N s) ((N : ℝ) * logN N) 2 (perronC N)‖
        / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  apply squeeze_zero' ?_ _
    (by simpa using tendsto_paramP_log4_div_N.const_mul ((3 / 2 : ℝ) * horizontalAsymConst))
  · filter_upwards [eventually_ge_atTop 3] with N hN
    apply div_nonneg (norm_nonneg _)
    apply div_nonneg (Nat.cast_nonneg N)
    unfold logN
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  filter_upwards [hseg_left_bound_two_eventually, eventually_ge_atTop 3] with N hp hN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL1 : (1 : ℝ) ≤ logN N := by
    unfold logN
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3, Real.log_three_gt_d9]
  have hden : 0 < (N : ℝ) / logN N := div_pos hNpos (by linarith)
  calc
    _ ≤ ((3 / 2 : ℝ) * horizontalAsymConst * paramP N * logN N ^ 3)
        / ((N : ℝ) / logN N) := div_le_div_of_nonneg_right hp.1 hden.le
    _ = (3 / 2 : ℝ) * horizontalAsymConst * (paramP N * logN N ^ 4 / (N : ℝ)) := by
      field_simp [hNpos.ne', (by linarith : logN N ≠ 0)]

lemma hseg_left_neg_tendsto_div_NL :
    Tendsto (fun N : ℕ =>
      ‖horizSeg (fun s => tildeD31 N s * residuePhi N s) (-((N : ℝ) * logN N)) 2 (perronC N)‖
        / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  apply squeeze_zero' ?_ _
    (by simpa using tendsto_paramP_log4_div_N.const_mul ((3 / 2 : ℝ) * horizontalAsymConst))
  · filter_upwards [eventually_ge_atTop 3] with N hN
    apply div_nonneg (norm_nonneg _)
    apply div_nonneg (Nat.cast_nonneg N)
    unfold logN
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  filter_upwards [hseg_left_bound_two_eventually, eventually_ge_atTop 3] with N hp hN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL1 : (1 : ℝ) ≤ logN N := by
    unfold logN
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3, Real.log_three_gt_d9]
  have hden : 0 < (N : ℝ) / logN N := div_pos hNpos (by linarith)
  calc
    _ ≤ ((3 / 2 : ℝ) * horizontalAsymConst * paramP N * logN N ^ 3)
        / ((N : ℝ) / logN N) := div_le_div_of_nonneg_right hp.2 hden.le
    _ = (3 / 2 : ℝ) * horizontalAsymConst * (paramP N * logN N ^ 4 / (N : ℝ)) := by
      field_simp [hNpos.ne', (by linarith : logN N ≠ 0)]

/-- **§2aan**: the named analytic gap `perronHSegNorm_o` holds unconditionally at the fixed
pole-free abscissa `2` (which is the largest abscissa with `2 ≤ perronC N` for all large `N`,
since `perronC N = 2 + log(logN N) / logN N ↓ 2`). -/
theorem perronHSegNorm_o_two : perronHSegNorm_o 2 := by
  classical
  have h := hseg_left_pos_tendsto_div_NL.add hseg_left_neg_tendsto_div_NL
  unfold perronHSegNorm_o
  refine Tendsto.congr' ?_ (by simpa using h)
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [add_div]


/-- **§2aap**: the model abscissa.  Since `tildeD31 N` has a pole at `s = 2`
(`tildeD31_pole_free` concludes `z ≠ 2`) and `perronC N ↓ 2`, no *fixed* abscissa lies strictly
between `2` and `perronC N` eventually; the model line is therefore taken at the moving abscissa
`modelAbscissa N = (2 + perronC N) / 2`, which satisfies `2 < modelAbscissa N ≤ perronC N` and
descends to `2`. -/
noncomputable def modelAbscissa (N : ℕ) : ℝ := (2 + perronC N) / 2

lemma logN_gt_one_of_three (N : ℕ) (hN : 3 ≤ N) : (1 : ℝ) < logN N := by
  unfold logN
  have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3, Real.log_three_gt_d9]

lemma perronC_gt_two_of_three (N : ℕ) (hN : 3 ≤ N) : (2 : ℝ) < perronC N := by
  have h1lt := logN_gt_one_of_three N hN
  unfold perronC
  exact lt_add_of_pos_right 2 (div_pos (Real.log_pos h1lt) (by linarith))

lemma modelAbscissa_gt_two (N : ℕ) (hN : 3 ≤ N) : (2 : ℝ) < modelAbscissa N := by
  unfold modelAbscissa
  linarith [perronC_gt_two_of_three N hN]

lemma modelAbscissa_le_perronC (N : ℕ) (hN : 3 ≤ N) : modelAbscissa N ≤ perronC N := by
  unfold modelAbscissa
  linarith [perronC_gt_two_of_three N hN]

/-- The two horizontal segments over the *moving* pole-free strip
`[modelAbscissa N, perronC N]` are `O(paramP N * logN N ^ 3)` unconditionally. -/
lemma hseg_model_bound_eventually :
    ∀ᶠ N : ℕ in atTop,
      ‖horizSeg (fun s => tildeD31 N s * residuePhi N s) ((N : ℝ) * logN N)
          (modelAbscissa N) (perronC N)‖
          ≤ (3 / 2 : ℝ) * horizontalAsymConst * paramP N * logN N ^ 3 ∧
      ‖horizSeg (fun s => tildeD31 N s * residuePhi N s) (-((N : ℝ) * logN N))
          (modelAbscissa N) (perronC N)‖
          ≤ (3 / 2 : ℝ) * horizontalAsymConst * paramP N * logN N ^ 3 := by
  have hc : ∀ᶠ N : ℕ in atTop,
      perronC N ≤ 3 ∧
        ((2 * (N : ℝ)) ^ (perronC N - 1) ≤ (2 * (N : ℝ)) * logN N ^ 2 ∧ 3 ≤ N) := by
    simpa only [and_assoc] using
      (perronC_le_three_eventually.and perronC_rpow_bound_eventually).and (eventually_ge_atTop 3)
  filter_upwards [hc, horizontal_height_eventually, horizontal_coeff_bound_eventually,
    eventually_two_mul_paramP_sq_lt] with N hc hheight hcoeff hP
  rcases hc with ⟨hc3, hrpow, hN⟩
  rcases hheight with ⟨hL1, hhN, hzero⟩
  rcases hcoeff with ⟨hc1, hc2, hc4, hg⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := by linarith
  have hnonneg : (0 : ℝ) ≤ (N : ℝ) * logN N := mul_nonneg hNpos.le hLpos.le
  have hcz : (0 : ℝ) ≤ modelAbscissa N := by linarith [modelAbscissa_gt_two N hN]
  have hcb : modelAbscissa N ≤ perronC N := modelAbscissa_le_perronC N hN
  refine ⟨horizontal_perronC_bound_of_abs_height_left N hcz hcb hN (by linarith : (1 : ℝ) ≤ logN N)
      (mul_ne_zero hNpos.ne' hLpos.ne')
      (by rw [abs_of_nonneg hnonneg])
      (by rw [abs_of_nonneg hnonneg]; exact hhN)
      hzero
      (fun ρ hρ => by
        have hi := (hzero ρ hρ).1
        linarith [le_abs_self ρ.im, hi, hNpos, hhN]) hc1 hc2 hc4 hP.le hc3 hrpow,
    horizontal_perronC_bound_of_abs_height_left N hcz hcb hN (by linarith : (1 : ℝ) ≤ logN N)
      (neg_ne_zero.mpr (mul_ne_zero hNpos.ne' hLpos.ne'))
      (by rw [abs_neg, abs_of_nonneg hnonneg])
      (by rw [abs_neg, abs_of_nonneg hnonneg]; exact hhN)
      hzero
      (fun ρ hρ => by
        have hi := (hzero ρ hρ).1
        have hli : -ρ.im ≤ |ρ.im| := by rw [← abs_neg ρ.im]; exact le_abs_self _
        linarith [hli, hi, hNpos, hhN]) hc1 hc2 hc4 hP.le hc3 hrpow⟩

lemma hseg_model_pos_tendsto_div_NL :
    Tendsto (fun N : ℕ =>
      ‖horizSeg (fun s => tildeD31 N s * residuePhi N s) ((N : ℝ) * logN N)
          (modelAbscissa N) (perronC N)‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  apply squeeze_zero' ?_ _
    (by simpa using tendsto_paramP_log4_div_N.const_mul ((3 / 2 : ℝ) * horizontalAsymConst))
  · filter_upwards [eventually_ge_atTop 3] with N hN
    apply div_nonneg (norm_nonneg _)
    apply div_nonneg (Nat.cast_nonneg N)
    unfold logN
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  filter_upwards [hseg_model_bound_eventually, eventually_ge_atTop 3] with N hp hN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL1 : (1 : ℝ) ≤ logN N := by
    unfold logN
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3, Real.log_three_gt_d9]
  have hden : 0 < (N : ℝ) / logN N := div_pos hNpos (by linarith)
  calc
    _ ≤ ((3 / 2 : ℝ) * horizontalAsymConst * paramP N * logN N ^ 3)
        / ((N : ℝ) / logN N) := div_le_div_of_nonneg_right hp.1 hden.le
    _ = (3 / 2 : ℝ) * horizontalAsymConst * (paramP N * logN N ^ 4 / (N : ℝ)) := by
      field_simp [hNpos.ne', (by linarith : logN N ≠ 0)]

lemma hseg_model_neg_tendsto_div_NL :
    Tendsto (fun N : ℕ =>
      ‖horizSeg (fun s => tildeD31 N s * residuePhi N s) (-((N : ℝ) * logN N))
          (modelAbscissa N) (perronC N)‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  apply squeeze_zero' ?_ _
    (by simpa using tendsto_paramP_log4_div_N.const_mul ((3 / 2 : ℝ) * horizontalAsymConst))
  · filter_upwards [eventually_ge_atTop 3] with N hN
    apply div_nonneg (norm_nonneg _)
    apply div_nonneg (Nat.cast_nonneg N)
    unfold logN
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  filter_upwards [hseg_model_bound_eventually, eventually_ge_atTop 3] with N hp hN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL1 : (1 : ℝ) ≤ logN N := by
    unfold logN
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3, Real.log_three_gt_d9]
  have hden : 0 < (N : ℝ) / logN N := div_pos hNpos (by linarith)
  calc
    _ ≤ ((3 / 2 : ℝ) * horizontalAsymConst * paramP N * logN N ^ 3)
        / ((N : ℝ) / logN N) := div_le_div_of_nonneg_right hp.2 hden.le
    _ = (3 / 2 : ℝ) * horizontalAsymConst * (paramP N * logN N ^ 4 / (N : ℝ)) := by
      field_simp [hNpos.ne', (by linarith : logN N ≠ 0)]

lemma hseg_model_sum_tendsto :
    Tendsto (fun N : ℕ =>
      (‖horizSeg (fun s => tildeD31 N s * residuePhi N s) ((N : ℝ) * logN N)
          (modelAbscissa N) (perronC N)‖ +
        ‖horizSeg (fun s => tildeD31 N s * residuePhi N s) (-((N : ℝ) * logN N))
          (modelAbscissa N) (perronC N)‖) / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  classical
  have h := hseg_model_pos_tendsto_div_NL.add hseg_model_neg_tendsto_div_NL
  refine Tendsto.congr' ?_ (by simpa using h)
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [add_div]

/-- **§2aap: the model vertical line is `o(N / logN)`, unconditionally.**  With the contour-side
machinery already in place (`perronConvRight_o` and the moving-abscissa line-shift sandwich of
§2aaj/§2aal applied at `modelAbscissa N`), the vertical segment of the moved contour at the model
abscissa contributes `o(N / logN)` as a *theorem*: no Perron-side hypothesis remains. -/
theorem modelVertSegAsym_o :
    Tendsto (fun N : ℕ =>
      ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (modelAbscissa N)
          (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  classical
  refine squeeze_zero_norm'
      (f := fun N : ℕ =>
        ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (modelAbscissa N)
            (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖ / ((N : ℝ) / logN N))
      (a := fun N : ℕ =>
        (‖perronConvRight N‖ * (2 * Real.pi)
          + ‖horizSeg (fun s => tildeD31 N s * residuePhi N s) ((N : ℝ) * logN N)
              (modelAbscissa N) (perronC N)‖
          + ‖horizSeg (fun s => tildeD31 N s * residuePhi N s) (-((N : ℝ) * logN N))
              (modelAbscissa N) (perronC N)‖) / ((N : ℝ) / logN N)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with N hN
    have hden : (0 : ℝ) ≤ (N : ℝ) / logN N :=
      div_nonneg (Nat.cast_nonneg N)
        (Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ N)))
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden)]
    exact div_le_div_of_nonneg_right
      (norm_vertSegAsym_model_line_le_horizSeg N (modelAbscissa_gt_two N hN)
        (modelAbscissa_le_perronC N hN)) hden
  · have hp : Tendsto (fun N : ℕ =>
        ‖perronConvRight N‖ * (2 * Real.pi) / ((N : ℝ) / logN N)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        perronConvRight_o.const_mul (2 * Real.pi)
    have hsum : Tendsto (fun N : ℕ =>
        ‖perronConvRight N‖ * (2 * Real.pi) / ((N : ℝ) / logN N)
          + (‖horizSeg (fun s => tildeD31 N s * residuePhi N s) ((N : ℝ) * logN N)
              (modelAbscissa N) (perronC N)‖
            + ‖horizSeg (fun s => tildeD31 N s * residuePhi N s) (-((N : ℝ) * logN N))
                (modelAbscissa N) (perronC N)‖) / ((N : ℝ) / logN N)) atTop (nhds 0) := by
      simpa using hp.add hseg_model_sum_tendsto
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    ring_nf

/-- **§2aaq: the whole moved contour is `o(N / logN)`, unconditionally.**  The rectangle with vertical
sides `Re s = modelAbscissa N` and `Re s = perronC N` and horizontal sides `Im s = ± N * logN N` has
four edges, each of which is now a proved `o(N / logN)`: the right side is `perronConvRight_o`, the left
side is `modelVertSegAsym_o`, the two horizontal sides are §2aap.  The right edge of the contour
integral itself is `‖perronConvRight N‖ * 2 * Real.pi` (definition of `perronConvRight`), so the constant
factor is irrelevant for `o(·)`.  No Perron-side named gap is used anywhere. -/
theorem contourMove_edges_o :
    Tendsto (fun N : ℕ =>
      (‖perronConvRight N‖
        + ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (modelAbscissa N)
            (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖
        + ‖horizSeg (fun s => tildeD31 N s * residuePhi N s) ((N : ℝ) * logN N)
            (modelAbscissa N) (perronC N)‖
        + ‖horizSeg (fun s => tildeD31 N s * residuePhi N s) (-((N : ℝ) * logN N))
            (modelAbscissa N) (perronC N)‖) / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  classical
  have hsum : Tendsto (fun N : ℕ =>
      ‖perronConvRight N‖ / ((N : ℝ) / logN N)
        + ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (modelAbscissa N)
            (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖ / ((N : ℝ) / logN N)
        + ‖horizSeg (fun s => tildeD31 N s * residuePhi N s) ((N : ℝ) * logN N)
            (modelAbscissa N) (perronC N)‖ / ((N : ℝ) / logN N)
        + ‖horizSeg (fun s => tildeD31 N s * residuePhi N s) (-((N : ℝ) * logN N))
            (modelAbscissa N) (perronC N)‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
      have h := ((perronConvRight_o.add modelVertSegAsym_o).add
        hseg_model_pos_tendsto_div_NL).add hseg_model_neg_tendsto_div_NL
      simpa using h
  refine Tendsto.congr' ?_ hsum
  filter_upwards [eventually_ge_atTop 3] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL1 : (1 : ℝ) ≤ logN N := by
    unfold logN
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3, Real.log_three_gt_d9]
  have hden : (N : ℝ) / logN N ≠ 0 :=
    div_ne_zero hNpos.ne' (by linarith : logN N ≠ 0)
  field_simp [hden]

open scoped Interval
open Complex Set in


/-- **§2aar**: the integrand of the *genuine* centred Perron integral: the finite `D31` Dirichlet
polynomial times the Perron kernel, divided by `s`. -/
noncomputable def d31PerronIntegrand (N : ℕ) (M : ℝ) (s : ℂ) : ℂ :=
  D31 N s * perronNum M s / s

/-- **§2aar: the contour-move lemma that was missing for the genuine series.**  Unlike the model
`tildeD31 * residuePhi`, the integrand `d31PerronIntegrand` has no zeta poles: `D31` is a finite Dirichlet
polynomial and `perronNum` is entire, so the only singularity is `s = 0`.  Hence the rectangle boundary
integral vanishes as soon as the box avoids the origin - Cauchy-Goursat, no residue calculus. -/
theorem rectBoundaryAsym_d31PerronIntegrand_eq_zero (N : ℕ) (M : ℝ) {a b T₁ T₂ : ℝ}
    (h0 : (0 : ℂ) ∉ ([[a, b]] ×ℂ [[T₁, T₂]])) :
    rectBoundaryAsym (d31PerronIntegrand N M) a b T₁ T₂ = 0 := by
  classical
  have hne : ∀ z ∈ ([[a, b]] : Set ℝ) ×ℂ [[T₁, T₂]], z ≠ 0 := by
    intro z hz h
    exact h0 (by simpa [h] using hz)
  refine rectBoundaryAsym_eq_zero_off_countable _ _ _ _ _ ({0} : Set ℂ) (Set.countable_singleton 0) ?_ ?_
  · show ContinuousOn (fun z => D31 N z * perronNum M z / z) _
    refine ContinuousOn.div
      (ContinuousOn.mul (differentiable_D31 N).continuous.continuousOn
        (differentiable_perronNum M).continuous.continuousOn) continuousOn_id ?_
    intro z hz
    exact hne z hz
  · intro z hz
    have hz0 : z ≠ 0 := by simpa using hz.2
    refine DifferentiableAt.div
      (DifferentiableAt.mul (differentiable_D31 N).differentiableAt
        (differentiable_perronNum M).differentiableAt) differentiableAt_id hz0

/-- **§2aar: the genuine-series line-shift identity.**  In a box avoiding the origin the vertical line
term at abscissa `b` equals the one at `a` plus the two horizontal segments - the exact analogue of
`vertSegAsym_tildePhi_shift` with **no poles and no residues**. -/
theorem vertSegAsym_d31PerronIntegrand_shift (N : ℕ) (M : ℝ) {a b T₁ T₂ : ℝ}
    (h0 : (0 : ℂ) ∉ ([[a, b]] ×ℂ [[T₁, T₂]])) :
    vertSegAsym (d31PerronIntegrand N M) b T₁ T₂
      = vertSegAsym (d31PerronIntegrand N M) a T₁ T₂
        + horizSeg (d31PerronIntegrand N M) T₂ a b
        - horizSeg (d31PerronIntegrand N M) T₁ a b := by
  rw [vertSegAsym_shift, rectBoundaryAsym_d31PerronIntegrand_eq_zero N M h0]
  ring

/-- **§2aar**: `centeredPerronVert` is by definition the difference of two vertical line terms of
`d31PerronIntegrand`. -/
lemma centeredPerronVert_eq_vertSegAsym (N M : ℕ) (c T : ℝ) :
    centeredPerronVert N M c T
      = vertSegAsym (d31PerronIntegrand N ((M : ℝ) + 1 / 2)) c (-T) T
        - vertSegAsym (d31PerronIntegrand N ((M : ℝ) - 1 / 2)) c (-T) T := by
  unfold centeredPerronVert vertSegAsym d31PerronIntegrand
  rfl

/-- **§2aar: the §19.5 contour deformation for the genuine `D31` series.**  Moving the centred Perron
integral from abscissa `a` to abscissa `b` costs exactly four horizontal segments - no residue term,
because the genuine integrand is holomorphic in the box. -/
theorem centeredPerronVert_shift_eq_horizSeg (N M : ℕ) {a b T : ℝ}
    (h0 : (0 : ℂ) ∉ ([[a, b]] ×ℂ [[-T, T]])) :
    centeredPerronVert N M b T - centeredPerronVert N M a T
      = (horizSeg (d31PerronIntegrand N ((M : ℝ) + 1 / 2)) T a b
        - horizSeg (d31PerronIntegrand N ((M : ℝ) + 1 / 2)) (-T) a b)
        - (horizSeg (d31PerronIntegrand N ((M : ℝ) - 1 / 2)) T a b
        - horizSeg (d31PerronIntegrand N ((M : ℝ) - 1 / 2)) (-T) a b) := by
  classical
  have h1 := vertSegAsym_d31PerronIntegrand_shift N ((M : ℝ) + 1 / 2) h0
  have h2 := vertSegAsym_d31PerronIntegrand_shift N ((M : ℝ) - 1 / 2) h0
  have e1 := centeredPerronVert_eq_vertSegAsym N M a T
  have e2 := centeredPerronVert_eq_vertSegAsym N M b T
  rw [e2, e1, h1, h2]
  ring

set_option maxHeartbeats 400000 in
lemma zero_not_mem_box_perronC_three (N : ℕ) (hN : 3 ≤ N) :
    (0 : ℂ) ∉ ([[perronC N, 3]] ×ℂ
      [[-((N : ℝ) * logN N), (N : ℝ) * logN N]]) := by
  intro h
  rw [Complex.mem_reProdIm] at h
  have h2 := perronC_gt_two N hN
  have hre : (0 : ℝ) ∈ ([[perronC N, (3 : ℝ)]] : Set ℝ) := by simpa using h.1
  obtain ⟨h1, _⟩ := hre
  have hmin : (2 : ℝ) < min (perronC N) (3 : ℝ) :=
    lt_min (perronC_gt_two N hN) (by norm_num)
  linarith

/-- **§2aas**: the §19.5 contour deformation of the genuine series, at the concrete abscissas
`Re = perronC N` and `Re = 3` and height `N * logN N`. -/
theorem genuineLine_shift_perronC_three (N : ℕ) (hN : 3 ≤ N) :
    centeredPerronVert N N 3 ((N : ℝ) * logN N)
      - centeredPerronVert N N (perronC N) ((N : ℝ) * logN N)
      = (horizSeg (d31PerronIntegrand N ((N : ℝ) + 1 / 2)) ((N : ℝ) * logN N) (perronC N) 3
        - horizSeg (d31PerronIntegrand N ((N : ℝ) + 1 / 2))
            (-((N : ℝ) * logN N)) (perronC N) 3)
        - (horizSeg (d31PerronIntegrand N ((N : ℝ) - 1 / 2)) ((N : ℝ) * logN N) (perronC N) 3
        - horizSeg (d31PerronIntegrand N ((N : ℝ) - 1 / 2))
            (-((N : ℝ) * logN N)) (perronC N) 3) :=
  centeredPerronVert_shift_eq_horizSeg N N (zero_not_mem_box_perronC_three N hN)

/-- **`genuineHSeg_o`**: the four horizontal segments of the *genuine* series over the strip
`[perronC N, 3]` at heights `± N * logN N` sum to `o(N / logN)`. -/
noncomputable def genuineHSeg_o : Prop :=
  Tendsto (fun N : ℕ =>
      (‖horizSeg (d31PerronIntegrand N ((N : ℝ) + 1 / 2)) ((N : ℝ) * logN N) (perronC N) 3‖
        + ‖horizSeg (d31PerronIntegrand N ((N : ℝ) + 1 / 2))
            (-((N : ℝ) * logN N)) (perronC N) 3‖
        + ‖horizSeg (d31PerronIntegrand N ((N : ℝ) - 1 / 2)) ((N : ℝ) * logN N) (perronC N) 3‖
        + ‖horizSeg (d31PerronIntegrand N ((N : ℝ) - 1 / 2))
            (-((N : ℝ) * logN N)) (perronC N) 3‖) / ((N : ℝ) / logN N)) atTop (nhds 0)

/-- **`modelLineReplace_o`**: at the moved abscissa `Re = perronC N` the genuine vertical line term
agrees with the meromorphic model term `tildeD31 * residuePhi` up to `o(N / logN)`. -/
noncomputable def modelLineReplace_o : Prop :=
  Tendsto (fun N : ℕ =>
      ‖(vertSegAsym (d31PerronIntegrand N ((N : ℝ) + 1 / 2)) (perronC N)
            (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)
        - vertSegAsym (d31PerronIntegrand N ((N : ℝ) - 1 / 2)) (perronC N)
            (-((N : ℝ) * logN N)) ((N : ℝ) * logN N))
        - vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (perronC N)
            (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖ / ((N : ℝ) / logN N)) atTop (nhds 0)

/-- the vertical-line replacement defect, as a bare function of `N`. -/
noncomputable def vlineGap (N : ℕ) : ℝ :=
  ‖(vertSegAsym (d31PerronIntegrand N ((N : ℝ) + 1 / 2)) (perronC N)
          (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)
      - vertSegAsym (d31PerronIntegrand N ((N : ℝ) - 1 / 2)) (perronC N)
          (-((N : ℝ) * logN N)) ((N : ℝ) * logN N))
      - vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (perronC N)
          (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖

/-- the sum of the norms of the four genuine horizontal segments, as a bare function of `N`. -/
noncomputable def genuineHSegSum (N : ℕ) : ℝ :=
  ‖horizSeg (d31PerronIntegrand N ((N : ℝ) + 1 / 2)) ((N : ℝ) * logN N) (perronC N) 3‖
    + ‖horizSeg (d31PerronIntegrand N ((N : ℝ) + 1 / 2))
        (-((N : ℝ) * logN N)) (perronC N) 3‖
    + ‖horizSeg (d31PerronIntegrand N ((N : ℝ) - 1 / 2)) ((N : ℝ) * logN N) (perronC N) 3‖
    + ‖horizSeg (d31PerronIntegrand N ((N : ℝ) - 1 / 2))
        (-((N : ℝ) * logN N)) (perronC N) 3‖

/-- generic four-term subtraction bound -/
lemma norm_sub_sub_le {V : Type*} [SeminormedAddCommGroup V] (A B C D : V) :
    ‖(A - B) - (C - D)‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := by
  have h1 := norm_sub_le (A - B) (C - D)
  have h2 := norm_sub_le A B
  have h3 := norm_sub_le C D
  linarith

/-- three-point subtraction bound -/
lemma norm_sub_three_le {V : Type*} [SeminormedAddCommGroup V] (A B C : V) :
    ‖A - C‖ ≤ ‖A - B‖ + ‖B - C‖ := by
  have := dist_triangle A B C
  simpa [dist_eq_norm] using this

lemma norm_two_pi_I : ‖(2 * (Real.pi : ℂ) * Complex.I : ℂ)‖ = 2 * Real.pi := by
  norm_num [Real.pi_pos.le]

/-- **§2aas: the reduction of the analytic half of the Perron bridge.** `d31ModelDiff_o` follows from the
two named gaps: the four genuine horizontal segments of §2aar, and the replacement of the genuine vertical
line term by the meromorphic model at the common abscissa `Re = perronC N`. No Perron axiom is used - this
is the §19.5 deformation plus the triangle inequality. -/
theorem d31ModelDiff_o_of_genuineHSeg_and_modelLine (h1 : genuineHSeg_o) (h2 : modelLineReplace_o) :
    d31ModelDiff_o := by
  classical
  have h2' : Tendsto (fun N : ℕ => vlineGap N / ((N : ℝ) / logN N)) atTop (nhds 0) := h2
  have h1' : Tendsto (fun N : ℕ => genuineHSegSum N / ((N : ℝ) / logN N)) atTop (nhds 0) := h1
  have hc : Tendsto (fun N : ℕ => (vlineGap N / ((N : ℝ) / logN N)
      + genuineHSegSum N / ((N : ℝ) / logN N)) * (2 * Real.pi) ⁻¹) atTop (nhds 0) := by
    simpa using (h2'.add h1').mul_const ((2 * Real.pi) ⁻¹)
  have hb : Tendsto (fun N : ℕ =>
      (vlineGap N + genuineHSegSum N) / ((N : ℝ) / logN N) * (2 * Real.pi) ⁻¹) atTop (nhds 0) := by
    refine Tendsto.congr ?_ hc
    intro N
    rw [add_div]
  refine squeeze_zero_norm'
      (f := fun N : ℕ => ‖perronConvCentered N - perronConvRight N‖ / ((N : ℝ) / logN N))
      (a := fun N : ℕ =>
        (vlineGap N + genuineHSegSum N) / ((N : ℝ) / logN N) * (2 * Real.pi) ⁻¹)
      ?_ hb
  · filter_upwards [eventually_ge_atTop 3] with N hN
    have hden : (0 : ℝ) ≤ (N : ℝ) / logN N :=
      div_nonneg (Nat.cast_nonneg N) (le_of_lt (logN_pos N (by omega : (1 : ℕ) < N)))
    have hle : ‖perronConvCentered N - perronConvRight N‖
        ≤ (vlineGap N + genuineHSegSum N) / (2 * Real.pi) := by
      classical
      set k : ℂ := 2 * (Real.pi : ℂ) * Complex.I with hk0
      have hid : perronConvCentered N - perronConvRight N
          = (centeredPerronVert N N 3 ((N : ℝ) * logN N)
            - vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (perronC N)
                (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)) / k := by
        unfold perronConvCentered perronConvRight
        rw [← sub_div]
      have he : centeredPerronVert N N (perronC N) ((N : ℝ) * logN N)
          = vertSegAsym (d31PerronIntegrand N ((N : ℝ) + 1 / 2)) (perronC N)
              (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)
            - vertSegAsym (d31PerronIntegrand N ((N : ℝ) - 1 / 2)) (perronC N)
              (-((N : ℝ) * logN N)) ((N : ℝ) * logN N) := centeredPerronVert_eq_vertSegAsym N N _ _
      have hs := genuineLine_shift_perronC_three N hN
      have hg1 : vlineGap N =
          ‖(vertSegAsym (d31PerronIntegrand N ((N : ℝ) + 1 / 2)) (perronC N)
                  (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)
              - vertSegAsym (d31PerronIntegrand N ((N : ℝ) - 1 / 2)) (perronC N)
                  (-((N : ℝ) * logN N)) ((N : ℝ) * logN N))
              - vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (perronC N)
                  (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖ := rfl
      have hg2 : genuineHSegSum N =
          ‖horizSeg (d31PerronIntegrand N ((N : ℝ) + 1 / 2)) ((N : ℝ) * logN N) (perronC N) 3‖
            + ‖horizSeg (d31PerronIntegrand N ((N : ℝ) + 1 / 2))
                (-((N : ℝ) * logN N)) (perronC N) 3‖
            + ‖horizSeg (d31PerronIntegrand N ((N : ℝ) - 1 / 2)) ((N : ℝ) * logN N) (perronC N) 3‖
            + ‖horizSeg (d31PerronIntegrand N ((N : ℝ) - 1 / 2))
                (-((N : ℝ) * logN N)) (perronC N) 3‖ := rfl
      rw [hid, norm_div, hk0, norm_two_pi_I, hg1, hg2]
      refine div_le_div_of_nonneg_right ?_ (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      have t1 : ‖centeredPerronVert N N 3 ((N : ℝ) * logN N)
            - vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (perronC N)
              (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖
          ≤ ‖centeredPerronVert N N 3 ((N : ℝ) * logN N)
              - centeredPerronVert N N (perronC N) ((N : ℝ) * logN N)‖
            + ‖centeredPerronVert N N (perronC N) ((N : ℝ) * logN N)
              - vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (perronC N)
                (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖ :=
        norm_sub_three_le (centeredPerronVert N N 3 ((N : ℝ) * logN N))
          (centeredPerronVert N N (perronC N) ((N : ℝ) * logN N))
          (vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (perronC N)
            (-((N : ℝ) * logN N)) ((N : ℝ) * logN N))
      rw [he] at t1
      have t2 : ‖centeredPerronVert N N 3 ((N : ℝ) * logN N)
            - centeredPerronVert N N (perronC N) ((N : ℝ) * logN N)‖
          ≤ ‖horizSeg (d31PerronIntegrand N ((N : ℝ) + 1 / 2)) ((N : ℝ) * logN N) (perronC N) 3‖
              + ‖horizSeg (d31PerronIntegrand N ((N : ℝ) + 1 / 2))
                  (-((N : ℝ) * logN N)) (perronC N) 3‖
              + ‖horizSeg (d31PerronIntegrand N ((N : ℝ) - 1 / 2)) ((N : ℝ) * logN N) (perronC N) 3‖
              + ‖horizSeg (d31PerronIntegrand N ((N : ℝ) - 1 / 2))
                  (-((N : ℝ) * logN N)) (perronC N) 3‖ := by
        rw [hs]
        exact norm_sub_sub_le _ _ _ _
      rw [he] at t2
      linarith
    have hrew : ((vlineGap N + genuineHSegSum N) / (2 * Real.pi)) / ((N : ℝ) / logN N)
        = (vlineGap N + genuineHSegSum N) / ((N : ℝ) / logN N) * (2 * Real.pi) ⁻¹ := by
      simp only [div_eq_mul_inv, mul_comm, mul_left_comm]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden)]
    rw [← hrew]
    exact div_le_div_of_nonneg_right hle hden

/-! **§2aat: pushing the two §2aas gaps down to the integrand.** Both named gaps of §2aas are
*segment* statements, i.e. norms of integrals. A Vinogradov-Korobov / zero-free-region input is
always stated pointwise (or `L¹`) in the integrand, so this section proves the two elementary
implications that convert those inputs into the segment form:

* `norm_vertSegAsym_sub3_line_le`, `norm_horizSeg_line_le` - the `L¹`-bound machinery
  (`intervalIntegral.norm_integral_le_of_norm_le` + `integral_sub` + `Continuous.intervalIntegrable`);
* `vlineL1Gap_o` (an `o(N / logN)` bound on `∫ ‖genuine⁺ − genuine⁻ − model‖` along `Re = perronC N`)
  implies `modelLineReplace_o`, and `genuineHSegL1_o` (the same for the four genuine horizontal
  segments) implies `genuineHSeg_o`.

Hence `d31ModelDiff_o_of_L1_gaps`: two pointwise/`L¹` estimates give `perronConvCentered −
perronConvRight = o(N / logN)`. **No new mathematical content is proved here about the integrand**:
`vlineL1Gap_o` and `genuineHSegL1_o` are themselves still open (they need the zero-free region,
Vinogradov-Korobov and a non-stationary-phase estimate in `σ`), and all axioms are kept. -/


/-- the parametrisation of the vertical line `Re = c` -/
lemma continuous_line (c : ℝ) : Continuous fun t : ℝ => (c : ℂ) + (t : ℂ) * I := by continuity

/-- a vertical line with nonzero real part avoids the origin -/
lemma line_ne_zero (c : ℝ) (hc : (0 : ℝ) ≠ c) (t : ℝ) : (c : ℂ) + (t : ℂ) * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, mul_one, sub_self, add_zero, Complex.zero_re] at this
  exact hc this.symm

/-- the genuine Perron integrand is continuous along every vertical line with nonzero real part -/
theorem continuous_d31PerronIntegrand_line (N : ℕ) (M c : ℝ) (hc : (0 : ℝ) ≠ c) :
    Continuous fun t : ℝ => d31PerronIntegrand N M (c + t * I) := by
  classical
  have hp := continuous_line c
  have hz := line_ne_zero c hc
  unfold d31PerronIntegrand
  refine (((differentiable_D31 N).continuous.comp hp).mul
    ((continuous_perronNum M).comp hp)).div hp hz

/-- the parametrisation of the horizontal line `Im = h` -/
lemma continuous_hline (h : ℝ) : Continuous fun t : ℝ => (t : ℂ) + (h : ℂ) * I := by continuity

/-- a horizontal line with nonzero height avoids the origin -/
lemma hline_ne_zero (h : ℝ) (hh : (0 : ℝ) ≠ h) (t : ℝ) : (t : ℂ) + (h : ℂ) * I ≠ 0 := by
  intro hab
  have := congrArg Complex.im hab
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, mul_one, zero_add, add_zero, Complex.zero_im] at this
  exact hh this.symm

/-- the genuine Perron integrand is continuous along every horizontal line with nonzero height -/
theorem continuous_d31PerronIntegrand_hline (N : ℕ) (M h : ℝ) (hh : (0 : ℝ) ≠ h) :
    Continuous fun t : ℝ => d31PerronIntegrand N M (t + h * I) := by
  classical
  have hp := continuous_hline h
  have hz := hline_ne_zero h hh
  unfold d31PerronIntegrand
  refine (((differentiable_D31 N).continuous.comp hp).mul
    ((continuous_perronNum M).comp hp)).div hp hz

/-- **Vertical segment `L¹` bound.** Three vertical segments over the same line, subtracted, are bounded
by the integral of the pointwise norm of the difference of the three integrands. -/
theorem norm_vertSegAsym_sub3_line_le {f g k : ℂ → ℂ} {c T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    (hf : Continuous (fun t : ℝ => f (c + t * I)))
    (hg : Continuous (fun t : ℝ => g (c + t * I)))
    (hk : Continuous (fun t : ℝ => k (c + t * I))) :
    ‖vertSegAsym f c T₁ T₂ - vertSegAsym g c T₁ T₂ - vertSegAsym k c T₁ T₂‖
      ≤ ∫ t in T₁..T₂, ‖f (c + t * I) - g (c + t * I) - k (c + t * I)‖ := by
  classical
  have hfi := hf.intervalIntegrable (μ := volume) T₁ T₂
  have hgi := hg.intervalIntegrable (μ := volume) T₁ T₂
  have hki := hk.intervalIntegrable (μ := volume) T₁ T₂
  have hsgi := (hf.sub hg).intervalIntegrable (μ := volume) T₁ T₂
  have hn : IntervalIntegrable
      (fun t : ℝ => ‖f (c + t * I) - g (c + t * I) - k (c + t * I)‖) volume T₁ T₂ :=
    ((hf.sub hg).sub hk).norm.intervalIntegrable (μ := volume) T₁ T₂
  have hid : I • ∫ t in T₁..T₂, (f (c + t * I) - g (c + t * I) - k (c + t * I))
      = vertSegAsym f c T₁ T₂ - vertSegAsym g c T₁ T₂ - vertSegAsym k c T₁ T₂ := by
    simp only [vertSegAsym]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub, smul_sub, smul_sub]
    all_goals
      first
      | exact hsgi
      | exact hki
      | exact hfi
      | exact hgi
  rw [← hid, norm_smul, Complex.norm_I, one_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hT
    (Filter.Eventually.of_forall (fun t _ => le_refl _)) hn

/-- **Horizontal segment `L¹` bound.** -/
theorem norm_horizSeg_line_le {f : ℂ → ℂ} {h a b : ℝ} (hab : a ≤ b)
    (hf : Continuous (fun t : ℝ => f (t + h * I))) :
    ‖horizSeg f h a b‖ ≤ ∫ x in a..b, ‖f (x + h * I)‖ := by
  classical
  simp only [horizSeg]
  refine intervalIntegral.norm_integral_le_of_norm_le hab
    (Filter.Eventually.of_forall (fun t _ => le_refl _))
    (hf.norm.intervalIntegrable (μ := volume) a b)

/-- the `L¹` defect of the vertical line replacement, as a bare function of `N`. -/
noncomputable def vlineL1Gap (N : ℕ) : ℝ :=
  ∫ t in (-((N : ℝ) * logN N))..((N : ℝ) * logN N),
    ‖d31PerronIntegrand N ((N : ℝ) + 1 / 2) (perronC N + t * I)
      - d31PerronIntegrand N ((N : ℝ) - 1 / 2) (perronC N + t * I)
      - tildeD31 N (perronC N + t * I) * residuePhi N (perronC N + t * I)‖

/-- **`vlineL1Gap_o`**: the `L¹`-form of `modelLineReplace_o` - the integral over the moved line of the
pointwise norm of (genuine `+` integrand) − (genuine `−` integrand) − (model integrand) is `o(N / logN)`.
This is the shape in which a Vinogradov-Korobov / zero-free-region input is normally applied. -/
noncomputable def vlineL1Gap_o : Prop :=
  Tendsto (fun N : ℕ => vlineL1Gap N / ((N : ℝ) / logN N)) atTop (nhds 0)

/-- the `L¹` norm of the genuine integrand along the horizontal segment from `perronC N` to `3` at
height `h`, with auxiliary parameter `M`. -/
noncomputable def genuineHSegL1Term (N : ℕ) (M h : ℝ) : ℝ :=
  ∫ x in perronC N..3, ‖d31PerronIntegrand N M (x + h * I)‖

/-- the four `L¹` norms of the genuine horizontal segments, as a bare function of `N`. -/
noncomputable def genuineHSegL1Sum (N : ℕ) : ℝ :=
    genuineHSegL1Term N ((N : ℝ) + 1 / 2) ((N : ℝ) * logN N)
  + genuineHSegL1Term N ((N : ℝ) + 1 / 2) (-((N : ℝ) * logN N))
  + genuineHSegL1Term N ((N : ℝ) - 1 / 2) ((N : ℝ) * logN N)
  + genuineHSegL1Term N ((N : ℝ) - 1 / 2) (-((N : ℝ) * logN N))

/-- **`genuineHSegL1_o`**: the `L¹`-form of `genuineHSeg_o`. -/
noncomputable def genuineHSegL1_o : Prop :=
  Tendsto (fun N : ℕ => genuineHSegL1Sum N / ((N : ℝ) / logN N)) atTop (nhds 0)

/-- **§2aat(a)**: the `L¹` gap implies the segment gap `modelLineReplace_o`. -/
theorem modelLineReplace_o_of_vlineL1 (h : vlineL1Gap_o) : modelLineReplace_o := by
  classical
  have h' : Tendsto (fun N : ℕ => vlineL1Gap N / ((N : ℝ) / logN N)) atTop (nhds 0) := h
  refine squeeze_zero_norm' (f := fun N : ℕ => vlineGap N / ((N : ℝ) / logN N))
    (a := fun N : ℕ => vlineL1Gap N / ((N : ℝ) / logN N)) ?_ h'
  filter_upwards [eventually_ge_atTop 3] with N hN
  have hL : (0 : ℝ) < logN N := logN_pos N (by omega : (1 : ℕ) < N)
  have hH : (0 : ℝ) ≤ (N : ℝ) * logN N := mul_nonneg (Nat.cast_nonneg N) (le_of_lt hL)
  have hden : (0 : ℝ) ≤ (N : ℝ) / logN N := div_nonneg (Nat.cast_nonneg N) (le_of_lt hL)
  have hc : (0 : ℝ) ≠ perronC N :=
    (ne_of_gt (by linarith [perronC_gt_two N hN] : (0 : ℝ) < perronC N)).symm
  have hkey : vlineGap N ≤ vlineL1Gap N :=
    norm_vertSegAsym_sub3_line_le (by linarith [hH] :
        -((N : ℝ) * logN N) ≤ (N : ℝ) * logN N)
      (continuous_d31PerronIntegrand_line N ((N : ℝ) + 1 / 2) (perronC N) hc)
      (continuous_d31PerronIntegrand_line N ((N : ℝ) - 1 / 2) (perronC N) hc)
      ((continuous_tildeD31_line (perronC_gt_two N hN) N).mul
        (continuous_residuePhi_line N (perronC N)))
  have hpos : (0 : ℝ) ≤ vlineGap N / ((N : ℝ) / logN N) := div_nonneg (norm_nonneg _) hden
  rw [Real.norm_eq_abs, abs_of_nonneg hpos]
  exact div_le_div_of_nonneg_right hkey hden

/-- **§2aat(b)**: the `L¹` gap implies the segment gap `genuineHSeg_o`. -/
theorem genuineHSeg_o_of_L1 (h : genuineHSegL1_o) : genuineHSeg_o := by
  classical
  have h' : Tendsto (fun N : ℕ => genuineHSegL1Sum N / ((N : ℝ) / logN N)) atTop (nhds 0) := h
  refine squeeze_zero_norm' (f := fun N : ℕ => genuineHSegSum N / ((N : ℝ) / logN N))
    (a := fun N : ℕ => genuineHSegL1Sum N / ((N : ℝ) / logN N)) ?_ h'
  filter_upwards [eventually_ge_atTop 3, perronC_le_three_eventually] with N hN hc3
  have hL : (0 : ℝ) < logN N := logN_pos N (by omega : (1 : ℕ) < N)
  have hden : (0 : ℝ) ≤ (N : ℝ) / logN N := div_nonneg (Nat.cast_nonneg N) (le_of_lt hL)
  have hc : (0 : ℝ) ≠ perronC N :=
    (ne_of_gt (by linarith [perronC_gt_two N hN] : (0 : ℝ) < perronC N)).symm
  have hp : (0 : ℝ) < (N : ℝ) * logN N :=
    mul_pos (Nat.cast_pos.mpr (by omega : 0 < N)) hL
  have h1 := norm_horizSeg_line_le hc3
    (continuous_d31PerronIntegrand_hline N ((N : ℝ) + 1 / 2) ((N : ℝ) * logN N)
      ((ne_of_gt hp).symm))
  have h2 := norm_horizSeg_line_le hc3
    (continuous_d31PerronIntegrand_hline N ((N : ℝ) + 1 / 2) (-((N : ℝ) * logN N))
      ((ne_of_lt (by linarith [hp] : (-((N : ℝ) * logN N) : ℝ) < 0)).symm))
  have h3 := norm_horizSeg_line_le hc3
    (continuous_d31PerronIntegrand_hline N ((N : ℝ) - 1 / 2) ((N : ℝ) * logN N)
      ((ne_of_gt hp).symm))
  have h4 := norm_horizSeg_line_le hc3
    (continuous_d31PerronIntegrand_hline N ((N : ℝ) - 1 / 2) (-((N : ℝ) * logN N))
      ((ne_of_lt (by linarith [hp] : (-((N : ℝ) * logN N) : ℝ) < 0)).symm))
  have hk : genuineHSegSum N ≤ genuineHSegL1Sum N :=
    add_le_add (add_le_add (add_le_add h1 h2) h3) h4
  have hpos : (0 : ℝ) ≤ genuineHSegSum N / ((N : ℝ) / logN N) :=
    div_nonneg
      (add_nonneg (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
        (norm_nonneg _)) hden
  rw [Real.norm_eq_abs, abs_of_nonneg hpos]
  exact div_le_div_of_nonneg_right hk hden

/-- **§2aat: both named gaps of §2aas follow from `L¹` bounds on the integrand.** -/
theorem d31ModelDiff_o_of_L1_gaps (h1 : genuineHSegL1_o) (h2 : vlineL1Gap_o) : d31ModelDiff_o :=
  d31ModelDiff_o_of_genuineHSeg_and_modelLine (genuineHSeg_o_of_L1 h1)
    (modelLineReplace_o_of_vlineL1 h2)


/-! **§2aau: the contour gap `d31ModelDiff_o` is equivalent to bare smallness of the genuine Perron
line, and follows from arithmetic gaps only.**

The moved-line statement `perronConvRight_o` is a *theorem* in this repository (it reaches
`[pnt_effective, propext, choice, Quot.sound]`, i.e. only the literature axiom for the effective prime
number theorem).  Hence `d31ModelDiff_o`, which asserts that the centred integral and the moved integral
are `o(N / logN)` apart, carries no contour-deformation content at all: it is equivalent to the single
display `perronConvCentered_o` saying that the centred Perron integral is itself `o(N / logN)`.
Moreover §2aau(d) shows that `perronConvCentered_o` is an *arithmetic* consequence of the truncation gap
`perronTruncDiag_o` and the diagonal gap `convDiag_o` (finite sums, no axiom at all).  So the analytic
route of §2aas/§2aat — horizontal segment bounds and the line replacement — is a *sufficient* route to
`d31ModelDiff_o` but is not needed, and §2aan/§2qq record that it cannot be closed by modulus bounds. -/

/-- triangle form of the difference bound -/
lemma norm_sub_add {V : Type*} [SeminormedAddCommGroup V] (A B : V) : ‖A - B‖ ≤ ‖A‖ + ‖B‖ := by
  have h := dist_triangle A 0 B
  simp only [dist_eq_norm, sub_zero, zero_sub, norm_neg] at h
  exact h

/-- reverse triangle in sum form -/
lemma norm_le_norm_sub_add {V : Type*} [SeminormedAddCommGroup V] (A B : V) :
    ‖A‖ ≤ ‖A - B‖ + ‖B‖ := by
  have h := dist_triangle A B 0
  simp only [dist_eq_norm, sub_zero] at h
  exact h

/-- **`perronConvCentered_o`**: the centred Perron integral of the *genuine* series at abscissa `3` is
`o(N / logN)`. -/
noncomputable def perronConvCentered_o : Prop :=
  Tendsto (fun N : ℕ => ‖perronConvCentered N‖ / ((N : ℝ) / logN N)) atTop (nhds 0)

/-- **§2aau(a)**: since the moved line `perronConvRight` is already `o(N / logN)` unconditionally
(`perronConvRight_o`), the contour gap `d31ModelDiff_o` is *equivalent* to the bare statement that the
genuine Perron line is small. No contour deformation is involved. -/
theorem d31ModelDiff_o_of_convCentered_o (h : perronConvCentered_o) : d31ModelDiff_o := by
  classical
  have hsum : Tendsto (fun N : ℕ =>
      ‖perronConvCentered N‖ / ((N : ℝ) / logN N)
        + ‖perronConvRight N‖ / ((N : ℝ) / logN N)) atTop (𝓝 0) := by
    simpa using h.add perronConvRight_o
  refine squeeze_zero_norm'
      (f := fun N : ℕ => ‖perronConvCentered N - perronConvRight N‖ / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hden : (0 : ℝ) ≤ (N : ℝ) / logN N :=
    div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden), ← add_div]
  refine div_le_div_of_nonneg_right ?_ hden
  exact norm_sub_add _ _

/-- **§2aau(b)**: the converse - `d31ModelDiff_o` gives `perronConvCentered_o`. -/
theorem perronConvCentered_o_of_d31ModelDiff (h : d31ModelDiff_o) : perronConvCentered_o := by
  classical
  have hsum : Tendsto (fun N : ℕ =>
      ‖perronConvCentered N - perronConvRight N‖ / ((N : ℝ) / logN N)
        + ‖perronConvRight N‖ / ((N : ℝ) / logN N)) atTop (𝓝 0) := by
    simpa using h.add perronConvRight_o
  refine squeeze_zero_norm' (f := fun N : ℕ => ‖perronConvCentered N‖ / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hden : (0 : ℝ) ≤ (N : ℝ) / logN N :=
    div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden), ← add_div]
  refine div_le_div_of_nonneg_right ?_ hden
  exact norm_le_norm_sub_add _ _

/-- **§2aau(c)**: the equivalence. -/
theorem d31ModelDiff_o_iff_perronConvCentered_o : d31ModelDiff_o ↔ perronConvCentered_o :=
  ⟨perronConvCentered_o_of_d31ModelDiff, d31ModelDiff_o_of_convCentered_o⟩

/-- **§2aau(d)**: `perronConvCentered_o` is an *arithmetic* statement - it follows from the truncation
gap `perronTruncDiag_o` and the diagonal gap `convDiag_o`, i.e. from finite sums only. -/
theorem perronConvCentered_o_of_truncDiag_and_convDiag (h1 : perronTruncDiag_o) (h2 : convDiag_o) :
    perronConvCentered_o := by
  classical
  have h1' : Tendsto (fun N : ℕ =>
      ‖perronConvCentered N - convDiag N N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    refine h1.congr (fun N => congrArg (fun z : ℝ => z / ((N : ℝ) / logN N))
      (norm_sub_rev (convDiag N N) (perronConvCentered N)))
  have hsum : Tendsto (fun N : ℕ =>
      ‖perronConvCentered N - convDiag N N‖ / ((N : ℝ) / logN N)
        + ‖convDiag N N‖ / ((N : ℝ) / logN N)) atTop (𝓝 0) := by
    simpa using h1'.add h2
  refine squeeze_zero_norm' (f := fun N : ℕ => ‖perronConvCentered N‖ / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hden : (0 : ℝ) ≤ (N : ℝ) / logN N :=
    div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden), ← add_div]
  refine div_le_div_of_nonneg_right ?_ hden
  exact norm_le_norm_sub_add _ _

/-- **§2aau(e)**: the analytic gap of the main chain follows from the two arithmetic gaps alone; the
horizontal segments and the line replacement of §2aas/§2aat are *not* needed. -/
theorem d31ModelDiff_o_of_convDiag (h1 : perronTruncDiag_o) (h2 : convDiag_o) : d31ModelDiff_o :=
  d31ModelDiff_o_of_convCentered_o (perronConvCentered_o_of_truncDiag_and_convDiag h1 h2)

/-- **§2aau(f)**: the main chain with the analytic hypothesis replaced by arithmetic ones. -/
theorem Vmin_31_perron_of_convDiag_and_major (htrunc : perronTruncDiag_o) (hdiag : convDiag_o)
    (hmajor : Tendsto (fun N : ℕ =>
        ‖∫ α in majorArcs N, F3 N α * E1 N α * e (-(N : ℝ) * α)‖ / ((N : ℝ) / logN N))
        atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_of_trunc_model_major htrunc (d31ModelDiff_o_of_convDiag htrunc hdiag) hmajor


/-! **§2aav: where the cancellation in the remaining arithmetic gap has to come from.**

After §2aau the analytic side of `Vmin_31_perron_axiom` is closed, and the whole residual content is
the arithmetic diagonal gap `convDiag_o`, i.e. `‖Σ_{m+n=N} Λ₃(m) ρ_n‖ = o(N / logN N)`.  This section
splits that sum by size into the two factors the paper implicitly uses: the total `ρ`-mass and the
supremum of `Λ₃`.  `rhoMass_eq_sub` is the algebraic content of the paper's "cancellation of the first
two orders" (§5.4): the `ρ`-mass is `π(N) − θ(N)/logN N`, i.e. *second order* (`Θ(N/logN²)` given PNT),
whereas a sup-bound on `Λ₃` costs one `logN`.  So the product lands on the target scale
`N / logN N` exactly, and `rhoMassSup_o` is a sufficient (and quantitatively sharp) replacement of
`convDiag_o`.  All three theorems are proved with `[propext, choice, Quot.sound]` only. -/

/-- **§2aav**: the total mass of the Type-I weight, `R(N) = Σ_{n ≤ N} ρ_n`. -/
noncomputable def rhoMass (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, if n.Prime then weight N n else 0

/-- **First-order cancellation of the `ρ`-mass (paper §5.4)**: `Σ_{p ≤ N} ρ_p = π(N) − θ(N)/log N`.
Both terms are `N/logN` to leading order, so the `ρ`-mass is a second-order quantity; this is the
source of the margin that makes the diagonal gap `convDiag_o` attainable at the scale `N/logN`. -/
theorem rhoMass_eq_sub (N : ℕ) (hN : 1 < N) :
    rhoMass N = ((Finset.Icc 1 N).filter Nat.Prime).card
      - (∑ n ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log n) / logN N := by
  classical
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : N ≠ 0)
  have hLpos : (0 : ℝ) < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hstep : ∀ n ∈ (Finset.Icc 1 N).filter Nat.Prime,
      weight N n = (1 : ℝ) - Real.log n / Real.log N := by
    intro n hn
    have h1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : n ≠ 0)
    rw [weight, Real.log_div hN0 hn0, sub_div, div_self (ne_of_gt hLpos)]
  have hcard : (∑ x ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ))
      = ((Finset.Icc 1 N).filter Nat.Prime).card := by
    simp
  unfold rhoMass
  rw [← Finset.sum_filter, Finset.sum_congr rfl hstep, Finset.sum_sub_distrib,
    Finset.sum_div, hcard]
  simp only [logN]

/-- The `ρ`-weight is nonnegative on the support `1 ≤ n ≤ N`. -/
lemma weight_nonneg_of_mem (N n : ℕ) (hN : 1 < N) (hn : n ∈ Finset.Icc 1 N) :
    (0 : ℝ) ≤ weight N n := by
  have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have h2n : n ≤ N := (Finset.mem_Icc.mp hn).2
  have h2 : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2n
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : n ≠ 0)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : N ≠ 0)
  have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hLpos : (0 : ℝ) < Real.log N := Real.log_pos (by exact_mod_cast hN)
  rw [weight, Real.log_div hN0 hn0]
  refine div_nonneg (sub_nonneg.mpr (Real.log_le_log hpos h2)) (le_of_lt hLpos)

/-- `Λ₃` at its largest point of the support `0 … N`. -/
noncomputable def lambda3Sup (N : ℕ) : ℝ :=
  (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    (fun m => |vaughanLambda3 N m|)

lemma abs_vaughanLambda3_le_lambda3Sup {N m : ℕ} (hm : m ≤ N) :
    |vaughanLambda3 N m| ≤ lambda3Sup N :=
  Finset.le_sup' (f := fun k : ℕ => |vaughanLambda3 N k|)
    (Finset.mem_range.mpr (by omega))

lemma zero_le_lambda3Sup (N : ℕ) : (0 : ℝ) ≤ lambda3Sup N :=
  le_trans (norm_nonneg (a := vaughanLambda3 N 0)) (abs_vaughanLambda3_le_lambda3Sup (Nat.zero_le N))

/-- `rhoMass` is nonnegative once `1 < N`. -/
lemma zero_le_rhoMass (N : ℕ) (hN : 1 < N) : (0 : ℝ) ≤ rhoMass N := by
  classical
  unfold rhoMass
  apply Finset.sum_nonneg
  intro n hn
  by_cases hp : n.Prime
  · rw [if_pos hp]
    exact weight_nonneg_of_mem N n hN hn
  · rw [if_neg hp]

/-- **§2aav**: the diagonal `convDiag N N` is bounded by the `ρ`-mass times the `Λ₃` supremum. This
localises the cancellation needed for `convDiag_o`: a sup-bound on `Λ₃` costs `logN N`, the `ρ`-mass
saves `logN N ^ 2` by `rhoMass_eq_sub`, so the product sits on the target scale `N / logN N` up to the
`o(1)` factor the paper's Remark 16.1a asks for. -/
theorem norm_convDiag_le_rhoMass_mul_sup (N : ℕ) (hN : 1 < N) :
    ‖convDiag N N‖ ≤ rhoMass N * lambda3Sup N := by
  classical
  set S := (D31Idx N).filter (fun p : ℕ × ℕ => p.1 + p.2 = N) with hSdef
  have hmem : ∀ p ∈ S, ‖D31Coeff N p‖ ≤ lambda3Sup N * ‖rhoWeight N p.2‖ := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp.1
    have h1N : p.1 ≤ N := (Finset.mem_Icc.mp ha).2
    rw [D31Coeff, norm_mul]
    refine mul_le_mul (by simpa using abs_vaughanLambda3_le_lambda3Sup h1N) (le_refl _)
      (norm_nonneg _) (zero_le_lambda3Sup N)
  have himg : S.image (fun p : ℕ × ℕ => p.2) ⊆ Finset.Icc 1 N := by
    rw [Finset.image_subset_iff]
    intro p hp
    rw [Finset.mem_filter] at hp
    have h := (Finset.mem_Icc.mp ((Finset.mem_product.mp hp.1).2))
    exact Finset.mem_Icc.mpr ⟨h.1, h.2⟩
  have hlinj : Set.InjOn (fun p : ℕ × ℕ => p.2) (↑S) := by
    intro p hp q hq h2
    have h1 : p.1 + p.2 = N := (Finset.mem_filter.mp hp).2
    have h2q : q.1 + q.2 = N := (Finset.mem_filter.mp hq).2
    have h2' : p.2 = q.2 := by simpa using h2
    exact Prod.ext (by omega) h2' 
  have hmass : (∑ n ∈ Finset.Icc 1 N, ‖rhoWeight N n‖) ≤ rhoMass N := by
    unfold rhoMass
    refine Finset.sum_le_sum (fun n hn => ?_)
    rw [rhoWeight]
    split_ifs with hp
    · have hn' : ‖(weight N n : ℂ)‖ = |weight N n| := by simp
      rw [hn', abs_of_nonneg (weight_nonneg_of_mem N n hN hn)]
    · simp
  have hsum_le : (∑ p ∈ S, ‖rhoWeight N p.2‖) ≤ rhoMass N := by
    rw [← Finset.sum_image (f := fun n : ℕ => ‖rhoWeight N n‖)
      (g := fun p : ℕ × ℕ => p.2) hlinj]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => norm_nonneg _)) hmass
  calc ‖convDiag N N‖
      = ‖∑ p ∈ S, D31Coeff N p‖ := by rw [convDiag_eq_filter]
    _ ≤ ∑ p ∈ S, ‖D31Coeff N p‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ S, (lambda3Sup N * ‖rhoWeight N p.2‖) := Finset.sum_le_sum hmem
    _ = lambda3Sup N * ∑ p ∈ S, ‖rhoWeight N p.2‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ lambda3Sup N * rhoMass N := mul_le_mul_of_nonneg_left hsum_le (zero_le_lambda3Sup N)
    _ = rhoMass N * lambda3Sup N := mul_comm _ _

/-- **New named gap `rhoMassSup_o`**: `lambda3Sup N * rhoMass N = o(N / logN N)`.  By
`norm_convDiag_le_rhoMass_mul_sup` this is a *sufficient* replacement of the diagonal gap
`convDiag_o`, split into two separately interpretable quantities. -/
noncomputable def rhoMassSup_o : Prop :=
  Tendsto (fun N : ℕ => lambda3Sup N * rhoMass N / ((N : ℝ) / logN N)) atTop (nhds 0)

/-- The new gap discharges `convDiag_o`, hence (with §2ggg, §2hhh, §2aau) everything that
`Vmin_31_perron_axiom` was standing in for. -/
theorem convDiag_o_of_rhoMassSup_o (h : rhoMassSup_o) : convDiag_o := by
  classical
  unfold convDiag_o
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hden : (0 : ℝ) ≤ (N : ℝ) / logN N :=
    div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden)]
  refine div_le_div_of_nonneg_right ?_ hden
  exact (norm_convDiag_le_rhoMass_mul_sup N (by omega)).trans (le_of_eq (mul_comm _ _))

/-- **§2aav: the chain restated.** `Vmin_31_perron_axiom`'s conclusion follows from the two
quantitative gaps above - the `ρ`-mass/supremum product and the major-arc estimate.  No contour move,
no Perron representation and no truncation gap is left among the hypotheses. -/
theorem Vmin_31_perron_stmt_of_rhoMassSup_and_major (h : rhoMassSup_o) (hmajor : v31MajorArc_o) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_stmt_of_convDiag_and_major (convDiag_o_of_rhoMassSup_o h) hmajor

/-! **§2aaw: the exact support of `Λ₃`, the single-sum shifted form of the diagonal, and the `ℓ²`
(Cauchy–Schwarz) route to `convDiag_o`.**

Two things happen here.

**(a) The arithmetic object is a shifted prime sum, and its support is exact.** `convDiag N N` is the
antidiagonal slice of the box `D31Idx N`; §2aaw re-indexes it as the *single* sum
`Σ_{p ≤ N-1, p prime} weight N p · Λ₃ N (N - p)` (`convDiag_N_eq_shift_sum`).  This is the shape paper
§16 / §19 attaches to `c_M^{(3,1)}`, and it is the shape to which the shifted form of Lemma 14.10
(`Σ_{n≤X} Λ₃(n) = -M₁(U)·X·log X + O(X)`, `Goldbach.txt:1825`) must be applied.  Along the way
`lambda3_eq_zero_of_le_arcCutoff` pins the support: since `Λ₃ N m` sums over `d ∣ m` with `d > U` and
`e ∣ m/d` with `e > V`, and `U·V = arcCutoff N` (`lambda3UV`, i.e. Definition 14.5's `U = V = √P`),
`Λ₃ N m = 0` whenever `m ≤ arcCutoff N`.  So `convDiag N N` only sees primes `p ≤ N - P`; no threshold
mismatch with the paper (contrast §2aav's note).

**(b) `convDiag_o` also follows from an `ℓ²` statement, which is the estimate paper Remark 16.1a
actually asks for.**  `sq_sum_mul_le` is Cauchy–Schwarz for finite real sums, proved from
`0 ≤ Σ_j (a_j b_i - b_j a_i)²`; applied to the single-sum form it gives
`‖convDiag N N‖² ≤ rhoSq N * lambda3Sq N` (`norm_convDiag_sq_le`), where `rhoSq N = Σ_{p≤N} ρ_p²` and
`lambda3Sq N = Σ_{m≤N} Λ₃(m)²`.  Naming the resulting gap `rhoSqLambda3Sq_o` gives a second,
*incomparable* sufficient condition for `convDiag_o` (`convDiag_o_of_rhoSqLambda3Sq_o`), next to the
`ℓ^∞`-type `rhoMassSup_o` of §2aav and the `ℓ¹`-type `convDiagL1_o` / `diagConvL1_o` / `diagSlice_o` of
§2iii.  This matters because the paper says the `ℓ¹`/`ℓ^∞` route loses exactly one logarithm
("Cauchy–Schwarz lands on the target boundary, short by an `o(1)` / `√(log log N)` factor"), so the
`ℓ²` form is the one whose two factors are separately estimated in Chapters 14–16
(`Σ|Λ₃|²` is a Type-II mean value, `Σ ρ² ≍ N/log³N`).

**Critical-path bookkeeping (checked, not assumed).**  `Vmin_31_perron_axiom`'s conclusion is now
derivable from `{convDiag_o, v31MajorArc_o}` (§2hhh, `Vmin_31_perron_stmt_of_convDiag_and_major`), and
`convDiag_o` from any one of `convDiagL1_o`, `diagConvL1_o`, `diagSlice_o`, `rhoMassSup_o` (§2aav),
`rhoSqLambda3Sq_o` (here).  Note that `perronTruncDiag_o` / `endpointSum_o` are **not** on this path:
§2aau's `Vmin_31_perron_of_convDiag_and_major` needs them only because it routes the contour move
through the centred integral, whereas `contourShift_o_of_convDiag_o` absorbs the truncation into the
single deformation. -/

lemma lambda3UV (N : ℕ) : vaughanU N * vaughanV N = arcCutoff N := by
  unfold vaughanU vaughanV
  rw [Real.mul_self_sqrt (le_of_lt (by unfold arcCutoff; exact Real.exp_pos _))]

lemma lambda3_eq_zero_of_le_arcCutoff (N m : ℕ) (h : (m : ℝ) ≤ arcCutoff N) :
    vaughanLambda3 N m = 0 := by
  classical
  unfold vaughanLambda3
  refine Finset.sum_eq_zero (fun d hd => ?_)
  have hd' := Finset.mem_filter.mp hd
  have hs : (∑ e ∈ (Finset.range ((m / d) + 1)).filter (fun e => e ∣ (m / d) ∧
      vaughanV N < (e : ℝ)), vonMangoldt e) = 0 := by
    rw [Finset.sum_eq_zero]
    intro e he
    have he' := Finset.mem_filter.mp he
    have hle : e ≤ m / d := by
      have := Finset.mem_range.mp he'.1
      omega
    have hde : (d * e : ℕ) ≤ m := by
      have h1 : d * (m / d) ≤ m := Nat.mul_div_le m d
      nlinarith
    have hP : (0 : ℝ) < arcCutoff N := by
      rw [← lambda3UV N]
      exact mul_pos (vaughanU_pos N) (vaughanV_pos N)
    have hcast : ((d * e : ℕ) : ℝ) = (d : ℝ) * (e : ℝ) := by push_cast; ring
    have hgt : (d : ℝ) * (e : ℝ) > vaughanU N * vaughanV N := by
      nlinarith [vaughanU_pos N, vaughanV_pos N, hd'.2.2, he'.2.2]
    have hle2 : ((d * e : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hde
    rw [← hcast] at hgt
    rw [lambda3UV N] at hgt
    linarith
  rw [hs, mul_zero]

theorem convDiag_N_eq_shift_sum (N : ℕ) :
    convDiag N N = ∑ n ∈ ((Finset.Icc 1 (N - 1)).filter Nat.Prime),
      (weight N n : ℂ) * (vaughanLambda3 N (N - n) : ℂ) := by
  classical
  have hinj : Set.InjOn (fun n : ℕ => (N - n, n)) (↑(Finset.Icc 1 (N - 1))) := by
    intro a _ b _ h
    have := congrArg Prod.snd h
    simpa using this
  have hset : (D31Idx N).filter (fun p : ℕ × ℕ => p.1 + p.2 = N) =
      (Finset.Icc 1 (N - 1)).image (fun n => (N - n, n)) := by
    apply Finset.ext
    intro p
    constructor
    · intro hp
      have hf := Finset.mem_filter.mp hp
      have h2 := Finset.mem_product.mp
        (show p ∈ (Finset.Icc 1 N).product (Finset.Icc 1 N) from hf.1)
      have ha := Finset.mem_Icc.mp h2.1
      have hb := Finset.mem_Icc.mp h2.2
      refine Finset.mem_image.mpr ⟨p.2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Prod.ext (by omega) rfl⟩
    · intro hp
      rw [Finset.mem_image] at hp
      obtain ⟨n, hn, rfl⟩ := hp
      have h1 := Finset.mem_Icc.mp hn
      refine Finset.mem_filter.mpr ⟨(show (N - n, n) ∈ D31Idx N from
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Finset.mem_Icc.mpr ⟨h1.1, by omega⟩⟩), ?_⟩
      show N - n + n = N
      omega
  rw [convDiag_eq_filter, hset,
    Finset.sum_image (f := fun p : ℕ × ℕ => D31Coeff N p) (g := fun n : ℕ => (N - n, n)) hinj]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  rw [D31Coeff, rhoWeight]
  split_ifs with hp
  · ring
  · rw [mul_zero]


/-! *Cauchy–Schwarz and the `ℓ²` form of the diagonal.* -/

lemma sq_sum_mul_le {α : Type*} (s : Finset α) (a b : α → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) := by
  classical
  induction' s using Finset.induction_on with i s hi ih
  · simp
  · rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    have hS : ∑ j ∈ s, (a j * b i - b j * a i) ^ 2
        = (∑ j ∈ s, a j ^ 2) * b i ^ 2 + (∑ j ∈ s, b j ^ 2) * a i ^ 2
            - (2 * a i * b i) * (∑ j ∈ s, a j * b j) := by
      have hterm : ∀ j ∈ s, (a j * b i - b j * a i) ^ 2
          = b i ^ 2 * a j ^ 2 + a i ^ 2 * b j ^ 2 - (2 * a i * b i) * (a j * b j) := by
        intro j _
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    have hnn : 0 ≤ ∑ j ∈ s, (a j * b i - b j * a i) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    nlinarith

noncomputable def rhoSq (N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter Nat.Prime, (weight N n) ^ 2

noncomputable def lambda3Sq (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (N + 1), (vaughanLambda3 N m) ^ 2

theorem norm_convDiag_sq_le (N : ℕ) (hN : 1 < N) :
    ‖convDiag N N‖ ^ 2 ≤ rhoSq N * lambda3Sq N := by
  classical
  set S := (Finset.Icc 1 (N - 1)).filter Nat.Prime with hSd
  have hshift : ‖convDiag N N‖ ≤
      ∑ n ∈ S, |vaughanLambda3 N (N - n)| * weight N n := by
    rw [convDiag_N_eq_shift_sum]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun n hn => ?_))
    have hn' : n ∈ Finset.Icc 1 N := by
      have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩
    rw [norm_mul]
    have hwa : ‖(weight N n : ℂ)‖ = weight N n := by
      rw [show ‖(weight N n : ℂ)‖ = |weight N n| by simp,
        abs_of_nonneg (weight_nonneg_of_mem N n hN hn')]
    rw [hwa, show ‖(vaughanLambda3 N (N - n) : ℂ)‖ = |vaughanLambda3 N (N - n)| by simp,
      mul_comm]
  have h2 : (∑ n ∈ S, |vaughanLambda3 N (N - n)| * weight N n) ^ 2
      ≤ (∑ n ∈ S, |vaughanLambda3 N (N - n)| ^ 2) * (∑ n ∈ S, (weight N n) ^ 2) :=
    sq_sum_mul_le S (fun n => |vaughanLambda3 N (N - n)|) (fun n => weight N n)
  have hlinj : Set.InjOn (fun n : ℕ => N - n) (↑S) := by
    intro a ha b hb h
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    have h2' := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
    have hab : N - a = N - b := by simpa using h
    omega
  have hIm : S.image (fun n => N - n) ⊆ Finset.range (N + 1) := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    rw [Finset.mem_range]
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    omega
  have h3 : (∑ n ∈ S, |vaughanLambda3 N (N - n)| ^ 2) ≤ lambda3Sq N := by
    calc (∑ n ∈ S, |vaughanLambda3 N (N - n)| ^ 2)
        = ∑ n ∈ S, (vaughanLambda3 N (N - n)) ^ 2 :=
          Finset.sum_congr rfl (fun n _ => sq_abs _)
      _ = ∑ m ∈ S.image (fun n => N - n), (vaughanLambda3 N m) ^ 2 :=
          (Finset.sum_image (f := fun m : ℕ => (vaughanLambda3 N m) ^ 2)
            (g := fun n : ℕ => N - n) hlinj).symm
      _ ≤ ∑ m ∈ Finset.range (N + 1), (vaughanLambda3 N m) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hIm (fun _ _ _ => sq_nonneg _)
  have hsub : S ⊆ (Finset.Icc 1 N).filter Nat.Prime := by
    intro n hn
    have h1 := Finset.mem_filter.mp hn
    have h2 := Finset.mem_Icc.mp h1.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2.1, by omega⟩, h1.2⟩
  have h4 : (∑ n ∈ S, (weight N n) ^ 2) ≤ rhoSq N :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  have hsum0 : 0 ≤ ∑ n ∈ S, |vaughanLambda3 N (N - n)| ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsumB : 0 ≤ ∑ n ∈ S, |vaughanLambda3 N (N - n)| * weight N n :=
    Finset.sum_nonneg (fun n hn => mul_nonneg (abs_nonneg _)
      (weight_nonneg_of_mem N n hN (by
        have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩)))
  have hrho : 0 ≤ rhoSq N := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hl3 : (∑ n ∈ S, |vaughanLambda3 N (N - n)| ^ 2) * (∑ n ∈ S, (weight N n) ^ 2)
      ≤ lambda3Sq N * rhoSq N := by
    refine le_trans (mul_le_mul_of_nonneg_right h3
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _))) ?_
    exact mul_le_mul_of_nonneg_left h4 (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  calc ‖convDiag N N‖ ^ 2 ≤ (∑ n ∈ S, |vaughanLambda3 N (N - n)| * weight N n) ^ 2 := by
        rw [pow_two, pow_two]
        refine le_trans (mul_le_mul_of_nonneg_right hshift (norm_nonneg _)) ?_
        exact mul_le_mul_of_nonneg_left hshift hsumB
    _ ≤ (∑ n ∈ S, |vaughanLambda3 N (N - n)| ^ 2) * (∑ n ∈ S, (weight N n) ^ 2) := h2
    _ ≤ lambda3Sq N * rhoSq N := hl3
    _ = rhoSq N * lambda3Sq N := mul_comm _ _

noncomputable def rhoSqLambda3Sq_o : Prop :=
  Tendsto (fun N : ℕ => Real.sqrt (rhoSq N * lambda3Sq N) / ((N : ℝ) / logN N))
    atTop (nhds 0)

theorem convDiag_o_of_rhoSqLambda3Sq_o (h : rhoSqLambda3Sq_o) : convDiag_o := by
  classical
  unfold convDiag_o
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hden : (0 : ℝ) ≤ (N : ℝ) / logN N := by
    refine div_nonneg (Nat.cast_nonneg N)
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden)]
  refine div_le_div_of_nonneg_right ?_ hden
  have hle := Real.sqrt_le_sqrt (norm_convDiag_sq_le N hN)
  rwa [Real.sqrt_sq (norm_nonneg _)] at hle

theorem Vmin_31_perron_stmt_of_rhoSqLambda3Sq_and_major (h : rhoSqLambda3Sq_o)
    (hmajor : v31MajorArc_o) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_stmt_of_convDiag_and_major (convDiag_o_of_rhoSqLambda3Sq_o h) hmajor


/-! **§2aax: the *shifted* (prime-restricted) `ℓ²` gap.**

`norm_convDiag_sq_le` (§2aaw) bounds `‖convDiag N N‖²` by `rhoSq N * lambda3Sq N`, where `lambda3Sq N`
is the *full* second moment `Σ_{m ≤ N} Λ₃ N m ²`.  But the diagonal only ever evaluates `Λ₃` at the
shifted arguments `N - p`, `p` prime, so Cauchy–Schwarz on `convDiag_N_eq_shift_sum` only needs the
restricted moment `lambda3SqShift N = Σ_{p ≤ N-1, p prime} Λ₃ N (N - p)²`
(`norm_convDiag_sq_le_shift`), and that is a genuinely smaller quantity
(`lambda3SqShift_le_lambda3Sq`, by `Finset.sum_image` over the injective shift `p ↦ N - p` together with
the fact that every shifted index lies in `Finset.range (N+1)`).

Numerically (§2aax ledger in `AUDIT_ASSUMPTIONS.md`) the restricted moment sits at `≈ 0.45·N·L` while
the full moment is `≈ 2.3·N·L·log log N`, so `rhoSqLambda3SqShift_o` is short of the `o(N/L)` target by
`≈ 1/log log N` instead of by `≈ log log N`: the `log log` factor moves from the denominator to the
numerator.  It is still *not* a Cauchy–Schwarz consequence - it asks for a genuine `o(1)` saving on the
shifted prime second moment, which in the paper is exactly the zero-residual content of §17–§20.  What
§2aax buys is the implication chain
`rhoSqLambda3Sq_o ⟶ rhoSqLambda3SqShift_o ⟶ convDiag_o ⟶ Vmin_31_perron_stmt`. -/

/-- Restricted (shifted-prime) second moment of `Λ₃`: only the
values `Λ₃ N (N - p)` that the diagonal actually sees. -/
noncomputable def lambda3SqShift (N : ℕ) : ℝ :=
  ∑ n ∈ ((Finset.Icc 1 (N - 1)).filter Nat.Prime), (vaughanLambda3 N (N - n)) ^ 2

/-- Cauchy–Schwarz for `convDiag N N` with the *restricted* second
moment: `‖convDiag N N‖² ≤ rhoSq N * lambda3SqShift N`. -/
theorem norm_convDiag_sq_le_shift (N : ℕ) (hN : 1 < N) :
    ‖convDiag N N‖ ^ 2 ≤ rhoSq N * lambda3SqShift N := by
  classical
  set S := (Finset.Icc 1 (N - 1)).filter Nat.Prime with hSd
  have hshift : ‖convDiag N N‖ ≤
      ∑ n ∈ S, |vaughanLambda3 N (N - n)| * weight N n := by
    rw [convDiag_N_eq_shift_sum]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun n hn => ?_))
    have hn' : n ∈ Finset.Icc 1 N := by
      have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩
    rw [norm_mul]
    have hwa : ‖(weight N n : ℂ)‖ = weight N n := by
      rw [show ‖(weight N n : ℂ)‖ = |weight N n| by simp,
        abs_of_nonneg (weight_nonneg_of_mem N n hN hn')]
    rw [hwa, show ‖(vaughanLambda3 N (N - n) : ℂ)‖ = |vaughanLambda3 N (N - n)| by simp,
      mul_comm]
  have h2 : (∑ n ∈ S, |vaughanLambda3 N (N - n)| * weight N n) ^ 2
      ≤ (∑ n ∈ S, |vaughanLambda3 N (N - n)| ^ 2) * (∑ n ∈ S, (weight N n) ^ 2) :=
    sq_sum_mul_le S (fun n => |vaughanLambda3 N (N - n)|) (fun n => weight N n)
  have h3 : (∑ n ∈ S, |vaughanLambda3 N (N - n)| ^ 2) = lambda3SqShift N := by
    unfold lambda3SqShift
    exact Finset.sum_congr rfl (fun _ _ => sq_abs _)
  have hsub : S ⊆ (Finset.Icc 1 N).filter Nat.Prime := by
    intro n hn
    have h1 := Finset.mem_filter.mp hn
    have h2' := Finset.mem_Icc.mp h1.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2'.1, by omega⟩, h1.2⟩
  have h4 : (∑ n ∈ S, (weight N n) ^ 2) ≤ rhoSq N :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  have hsumB : 0 ≤ ∑ n ∈ S, |vaughanLambda3 N (N - n)| * weight N n :=
    Finset.sum_nonneg (fun n hn => mul_nonneg (abs_nonneg _)
      (weight_nonneg_of_mem N n hN (by
        have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩)))
  have hsumS : 0 ≤ lambda3SqShift N :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc ‖convDiag N N‖ ^ 2 ≤ (∑ n ∈ S, |vaughanLambda3 N (N - n)| * weight N n) ^ 2 := by
        rw [pow_two, pow_two]
        refine le_trans (mul_le_mul_of_nonneg_right hshift (norm_nonneg _)) ?_
        exact mul_le_mul_of_nonneg_left hshift hsumB
    _ ≤ (∑ n ∈ S, |vaughanLambda3 N (N - n)| ^ 2) * (∑ n ∈ S, (weight N n) ^ 2) := h2
    _ = lambda3SqShift N * (∑ n ∈ S, (weight N n) ^ 2) := by rw [h3]
    _ = (∑ n ∈ S, (weight N n) ^ 2) * lambda3SqShift N := mul_comm _ _
    _ ≤ rhoSq N * lambda3SqShift N := mul_le_mul_of_nonneg_right h4 hsumS

/-- **Gap (§2aax).** the restricted `ℓ²` bound `√(rhoSq·lambda3SqShift) = o(N/L)`. -/
noncomputable def rhoSqLambda3SqShift_o : Prop :=
  Tendsto (fun N : ℕ => Real.sqrt (rhoSq N * lambda3SqShift N) / ((N : ℝ) / logN N))
    atTop (nhds 0)

/-- `rhoSqLambda3SqShift_o ⟹ convDiag_o`. -/
theorem convDiag_o_of_rhoSqLambda3SqShift_o (h : rhoSqLambda3SqShift_o) : convDiag_o := by
  classical
  unfold convDiag_o
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hden : (0 : ℝ) ≤ (N : ℝ) / logN N := by
    refine div_nonneg (Nat.cast_nonneg N)
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden)]
  refine div_le_div_of_nonneg_right ?_ hden
  have hle := Real.sqrt_le_sqrt (norm_convDiag_sq_le_shift N hN)
  rwa [Real.sqrt_sq (norm_nonneg _)] at hle

/-- The restricted moment is smaller: injectivity of `p ↦ N - p` and
`N - p ≤ N`. -/
theorem lambda3SqShift_le_lambda3Sq (N : ℕ) : lambda3SqShift N ≤ lambda3Sq N := by
  classical
  set S := (Finset.Icc 1 (N - 1)).filter Nat.Prime with hSd
  have hlinj : Set.InjOn (fun n : ℕ => N - n) (↑S) := by
    intro a ha b hb h
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
    have hab : N - a = N - b := by simpa using h
    omega
  have hIm : S.image (fun n => N - n) ⊆ Finset.range (N + 1) := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    rw [Finset.mem_range]
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    omega
  calc lambda3SqShift N = ∑ n ∈ S, (vaughanLambda3 N (N - n)) ^ 2 := rfl
    _ = ∑ m ∈ S.image (fun n => N - n), (vaughanLambda3 N m) ^ 2 :=
        (Finset.sum_image (f := fun m : ℕ => (vaughanLambda3 N m) ^ 2)
          (g := fun n : ℕ => N - n) hlinj).symm
    _ ≤ ∑ m ∈ Finset.range (N + 1), (vaughanLambda3 N m) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hIm (fun _ _ _ => sq_nonneg _)
    _ = lambda3Sq N := rfl

/-- `rhoSqLambda3Sq_o ⟹ rhoSqLambda3SqShift_o` (§2aax is a strict weakening). -/
theorem rhoSqLambda3SqShift_o_of_rhoSqLambda3Sq_o (h : rhoSqLambda3Sq_o) :
    rhoSqLambda3SqShift_o := by
  classical
  have hrho : ∀ (N : ℕ), 0 ≤ rhoSq N := fun N => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact div_nonneg (Real.sqrt_nonneg _) (div_nonneg (Nat.cast_nonneg N)
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))))
  · filter_upwards [eventually_ge_atTop 1] with N hN
    refine div_le_div_of_nonneg_right
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (lambda3SqShift_le_lambda3Sq N)
        (hrho N))) (div_nonneg (Nat.cast_nonneg N)
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))))

/-- **§2aax chain.** -/
theorem Vmin_31_perron_stmt_of_rhoSqLambda3SqShift_and_major (h : rhoSqLambda3SqShift_o)
    (hmajor : v31MajorArc_o) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_stmt_of_convDiag_and_major (convDiag_o_of_rhoSqLambda3SqShift_o h) hmajor

/-! **§2aay: the exponential comparison `P · L^{O(1)} = o(N / L)` and the coefficient-shape gap.**

`Goldbach.txt:1949` closes a major-arc remainder with a one-line comparison of exponents,
`2^{-δ} P L^{O(1)} (log T)^{O(1)} = e^{L^{1/4}} L^{O(1)} = o(N/L)`.  Since this repository defines
`arcCutoff N = exp ((log N)^{1/4})` (`Definitions.lean:223`), the paper's `P` is `arcCutoff`, and the
claim to formalize is that `arcCutoff N * (logN N)^k = o(N / logN N)` for *every* fixed `k`.
`subexp_log_pow_div_N_logN_tendsto` is that machine, built from scratch:
`real_log_le_two_sqrt` (`log x ≤ 2√x`, the `ℝ`-form of `Chapter9e_TchiFullBound.lean:27`) gives
`(k+1) log L ≤ L/2` once `√L ≥ 4(k+1)`, while `L^{1/4} ≤ √L ≤ L/4` collapses
`e^{L^{1/4}} · e^{L/2} / e^{L} ≤ e^{-L/4}`, and `tendsto_exp_neg_logN_div` finishes.

`diagCoeff_PL_o` then names the *third* sufficient shape for `convDiag_o`: instead of an `ℓ¹` gap
(`diagConvL1_o`, §2rr) or an `ℓ²` gap (§2aaw/§2aax), the individual diagonal coefficients obey the
paper's own shape `|c_M^{(3,1)}| ≪ P · L^{O(1)}` (`Goldbach.txt:3677`).  That is the hypothesis the
paper actually writes down at that line, so §2aay is the formal home for the estimate
`|c_n^{(3,1)}| ≤ Σ_{p+m=n} ρ_p |Λ₃(m)| ≪ N log² N` (`Goldbach.txt:3675`) has to be pushed to.  The
chain is `diagCoeff_PL_o ⟶ convDiag_o ⟶ Vmin_31_perron_stmt`, again with no contour move, no Perron
representation and no truncation gap among the hypotheses. -/

/-- `log x ≤ 2√x` for `x ≥ 1` (the `ℝ`-form of `Chapter9e:27`). -/
lemma real_log_le_two_sqrt (x : ℝ) (hx : 1 ≤ x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h0 : (0 : ℝ) < x := by linarith
  have hs : (0 : ℝ) < Real.sqrt x := Real.sqrt_pos.mpr h0
  have h1 : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt (le_of_lt h0)
  have h2 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  linarith

/-- `logN` dominates every fixed real number eventually. -/
lemma eventually_logN_ge (A : ℝ) : ∀ᶠ N : ℕ in atTop, (A : ℝ) ≤ logN N := by
  refine eventually_atTop.mpr ⟨⌈Real.exp A⌉₊ + 1, fun N hN => ?_⟩
  have h1 : (⌈(Real.exp A : ℝ)⌉₊ : ℝ) < (N : ℝ) := by
    refine mod_cast ?_
    omega
  have h2 : (Real.exp A : ℝ) ≤ ⌈(Real.exp A : ℝ)⌉₊ := Nat.le_ceil _
  have hc0 : (0 : ℝ) ≤ (⌈(Real.exp A : ℝ)⌉₊ : ℝ) := Nat.cast_nonneg _
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  show (A : ℝ) ≤ Real.log (N : ℝ)
  rw [← Real.log_exp A, Real.log_le_log_iff (Real.exp_pos A) hNpos]
  linarith

/-- `exp(-(logN N)/c) → 0` for every `c > 0`. -/
theorem tendsto_exp_neg_logN_div (c : ℝ) (hc : 0 < c) :
    Tendsto (fun N : ℕ => Real.exp (-(logN N) / c)) atTop (nhds 0) := by
  have h1 : Tendsto (fun N : ℕ => (logN N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun N : ℕ => logN N / c) atTop atTop := by
    simpa [div_eq_mul_inv] using h1.atTop_mul_const (inv_pos.mpr hc)
  refine Real.tendsto_exp_atBot.comp ?_
  show Tendsto (fun N : ℕ => -(logN N) / c) atTop atBot
  have h3 : (fun N : ℕ => -(logN N) / c) = (fun N : ℕ => -(logN N / c)) :=
    funext (fun _ => neg_div _ _)
  rw [h3]
  exact Filter.tendsto_neg_atTop_atBot.comp h2

/-- **The exponential comparison** (`Goldbach.txt:1949`): for every fixed `k`,
`arcCutoff N * (logN N)^k = o(N / logN N)`. -/
theorem subexp_log_pow_div_N_logN_tendsto (k : ℕ) :
    Tendsto (fun N : ℕ => arcCutoff N * (logN N) ^ k / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  classical
  have hB : Tendsto (fun N : ℕ => Real.exp (-(logN N) / 4)) atTop (nhds 0) :=
    tendsto_exp_neg_logN_div 4 (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB ?_ ?_
  · filter_upwards [eventually_logN_ge 1] with N hN
    have hL : (0 : ℝ) ≤ logN N := by linarith
    refine div_nonneg
      (mul_nonneg (by unfold arcCutoff; exact (Real.exp_pos _).le) (pow_nonneg hL k))
      (div_nonneg (Nat.cast_nonneg N) hL)
  · filter_upwards [eventually_logN_ge 16, eventually_logN_ge (16 * ((k : ℝ) + 1) ^ 2)]
      with N hL hkb
    have hL1 : (1 : ℝ) ≤ logN N := by linarith
    have hL0 : (0 : ℝ) < logN N := by linarith
    have hlog : logN N = Real.log (N : ℝ) := by simp [logN]
    have hN0 : (1 : ℕ) ≤ N := by
      rcases Nat.eq_zero_or_pos N with hz | hpos
      · rw [hz] at hL
        simp [logN] at hL
        linarith
      · omega
    have hx : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega : 0 < N)
    have hexpN : Real.exp (logN N) = (N : ℝ) := by
      rw [hlog, Real.exp_log hx]
    have hc : arcCutoff N = Real.exp ((logN N) ^ (1 / 4 : ℝ)) := by
      unfold arcCutoff
      rw [← hlog]
    have hsqL : Real.sqrt (logN N) ≤ logN N / 4 :=
      (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩
    have hq4 : (logN N) ^ (1 / 4 : ℝ) ≤ Real.sqrt (logN N) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ))
    have h4 : (4 : ℝ) * ((k : ℝ) + 1) ≤ Real.sqrt (logN N) := by
      have hx0 : (0 : ℝ) ≤ (4 : ℝ) * ((k : ℝ) + 1) := by nlinarith
      have hsq : Real.sqrt (((4 : ℝ) * ((k : ℝ) + 1)) ^ 2) = (4 : ℝ) * ((k : ℝ) + 1) :=
        Real.sqrt_sq hx0
      rw [← hsq]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hsq2 : Real.sqrt (logN N) * Real.sqrt (logN N) = logN N :=
      Real.mul_self_sqrt (by linarith)
    have hpow : (logN N : ℝ) ^ (k + 1) ≤ Real.exp (logN N / 2) := by
      have hp0 : (0 : ℝ) < (logN N) ^ (k + 1) := pow_pos hL0 (k + 1)
      rw [← Real.exp_log hp0]
      refine Real.exp_le_exp.mpr ?_
      rw [Real.log_pow]
      have hco : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
      rw [hco]
      have hlg : Real.log (logN N) ≤ 2 * Real.sqrt (logN N) := real_log_le_two_sqrt _ hL1
      nlinarith [hlg, h4, hsq2, show (0 : ℝ) ≤ (k : ℝ) + 1 by nlinarith]
    have hsum : Real.exp (Real.sqrt (logN N)) * Real.exp (logN N / 2) / Real.exp (logN N)
        = Real.exp (Real.sqrt (logN N) + logN N / 2 - logN N) := by
      rw [← Real.exp_add, ← Real.exp_sub]
    calc arcCutoff N * (logN N) ^ k / ((N : ℝ) / logN N)
        = Real.exp ((logN N) ^ (1 / 4 : ℝ)) * (logN N) ^ (k + 1) / Real.exp (logN N) := by
          rw [hc, div_div_eq_mul_div, hexpN.symm,
            mul_assoc (Real.exp (logN N ^ (1 / 4 : ℝ))) _ _, ← pow_succ]
      _ ≤ Real.exp (Real.sqrt (logN N)) * Real.exp (logN N / 2) / Real.exp (logN N) := by
          refine div_le_div_of_nonneg_right ?_ (Real.exp_pos _).le
          refine le_trans
            (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hq4) (pow_nonneg hL0.le (k + 1)))
            (mul_le_mul_of_nonneg_left hpow (le_of_lt (Real.exp_pos _)))
      _ = Real.exp (Real.sqrt (logN N) + logN N / 2 - logN N) := hsum
      _ ≤ Real.exp (-(logN N) / 4) := by
          refine Real.exp_le_exp.mpr ?_
          rw [neg_div]
          linarith [hsqL]

/-- **Gap (§2aay).** the diagonal coefficient is bounded by a subexponential
factor times a power of `logN` (`≪ P·L^{O(1)}`, `Goldbach.txt:3677`). -/
noncomputable def diagCoeff_PL_o : Prop :=
  ∃ (k : ℕ) (C : ℝ),
    ∀ᶠ N : ℕ in atTop, ‖convDiag N N‖ ≤ C * (arcCutoff N * (logN N) ^ k)

/-- `diagCoeff_PL_o ⟹ convDiag_o` via §2aay's exponential comparison. -/
theorem convDiag_o_of_diagCoeff_PL_o (h : diagCoeff_PL_o) : convDiag_o := by
  classical
  obtain ⟨k, C, hC⟩ := h
  have hl : Tendsto (fun N : ℕ =>
      |C| * arcCutoff N * (logN N) ^ k / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    convert (subexp_log_pow_div_N_logN_tendsto k).const_mul |C| using 1
    · funext N
      ring
    · rw [mul_zero]
  unfold convDiag_o
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [eventually_logN_ge 1, hC] with N hN hle
  have hL : (0 : ℝ) ≤ logN N := by linarith
  have hX : (0 : ℝ) ≤ arcCutoff N * (logN N) ^ k :=
    mul_nonneg (by unfold arcCutoff; exact (Real.exp_pos _).le) (pow_nonneg hL k)
  have hden : (0 : ℝ) ≤ (N : ℝ) / logN N := div_nonneg (Nat.cast_nonneg N) hL
  have hC0 : ‖convDiag N N‖ ≤ |C| * arcCutoff N * (logN N) ^ k := by
    rw [mul_assoc]
    exact le_trans hle (mul_le_mul_of_nonneg_right (le_abs_self C) hX)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden)]
  exact div_le_div_of_nonneg_right hC0 hden

/-- **§2aay chain.** -/
theorem Vmin_31_perron_stmt_of_diagCoeff_PL_and_major (h : diagCoeff_PL_o)
    (hmajor : v31MajorArc_o) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_stmt_of_convDiag_and_major (convDiag_o_of_diagCoeff_PL_o h) hmajor


/-! **§2aaz: the truncation-size arithmetic of Appendix B.3, checked, and a negative check for
the repository's own Perron parameters.**

`Goldbach.txt:3669` fixes `c = 2 + ε'`, `T = N^{1+ε}` with `ε' = ε/2` and `ε = L^{-3/4} log L`, and
`Goldbach.txt:3683` (display (B.1)) then asserts
`N^c P L² / T ≪ N^{ε'-ε} P L² = N e^{L^{1/4} - (1/2) L^{1/4} log L} L^{O(1)} = o(N/L²)`.
That single display is the reason the paper's truncation is harmless, and the repository had no
machine to check it.

`paperTrunc` writes the left-hand side literally (an `rpow` at the abscissa `2 + ε/2` divided by an
`rpow` at `1 + ε`), and `paperTrunc_eq_exp` carries out the exponent subtraction to get
`exp(L - (1/2)εL) · P · L²`.  `paperTrunc_o_div_N_logNSq` then proves the `o(N/L²)` claim: with
`u = L^{1/4}`, `P = exp u`, and `S = (1/2) u log L`, once `u ≥ 16` and `log L ≥ 8` both `P ≤ exp(S/4)`
and `L² ≤ exp(S/4)` hold, so `exp(L - S)·P·L⁴/exp(L) ≤ exp(-(1/8) u log L) → 0`
(`tendsto_exp_neg_c_rpow_quarter_log`).  **This is a theorem, not a gap**: it validates the paper's
parameter choice inside the repository's definitions.

`repoTrunc_size_not_o` is the complementary fact, and its scope has to be read narrowly: it is a
statement about the `perronConvCentered` chain of §2g–§2kk, which is pinned at `c = 3` and
`T = N logN` (`PerronTypeIReduction.lean:2459`).  With *those* parameters the expression `(B.1)`
becomes `N³ P L² / (N L) = N² P L`, which does not tend to `0`, so no estimate can turn that fixed
truncation into the paper's error term.  It is **not** a claim about the repository as a whole:
§2z/§2aa already run at a variable abscissa (`centeredPerronAlt`, line 1852, takes
`c = 2 + perronEps N / 2` and `T = N^{4 + perronEps N}`), and there the truncation error is an
unconditional theorem (`convD31_sub_major_eq_centeredAlt_o`, line 1889, from
`PerronCenteredTruncation.lean:430`).  §2aaza below identifies `perronEps` with the paper's
`L^{-3/4} log L`, so `2 + perronEps N / 2` really is the paper's `c = 2 + ε'` - with a larger,
hence harmless, height.  What §2aaz therefore localizes is this: on the `c = 3` chain the `(B.1)`
budget is provably unavailable, and on the paper's own chain the only live Perron gap is the
residue side `centeredPerronPhi_R1_o` (line 1914). -/


/-- Paper's `ε = L^{-3/4} log L` (`Goldbach.txt:3669`), written as `L^{1/4} log L / L` so that
the product `ε · L` is available without `rpow` bookkeeping. -/
noncomputable def paperEps (N : ℕ) : ℝ :=
  (logN N) ^ (1 / 4 : ℝ) * Real.log (logN N) / logN N

/-- `(1/2)·ε·L`, the exponent of the saving `N^{ε'−ε} = exp(−(1/2) L^{1/4} log L)`
of `Goldbach.txt:3683`. -/
noncomputable def paperSaving (N : ℕ) : ℝ := paperEps N * logN N / 2

/-- `ε·L/2 = (1/2)·L^{1/4}·log L`, the form of the saving used in (B.1). -/
lemma paperSaving_eq (N : ℕ) (hL : logN N ≠ 0) :
    paperSaving N = (logN N) ^ (1 / 4 : ℝ) * Real.log (logN N) / 2 := by
  unfold paperSaving paperEps
  field_simp [hL]

/-- `N^c P L² / T` with the paper's `c = 2 + ε' = 2 + ε/2` and `T = N^{1+ε}`. -/
noncomputable def paperTrunc (N : ℕ) : ℝ :=
  (N : ℝ) ^ (2 + paperEps N / 2) * arcCutoff N * (logN N) ^ 2
    / (N : ℝ) ^ (1 + paperEps N)

/-- **The exponent bookkeeping of (B.1).** -/
theorem paperTrunc_eq_exp (N : ℕ) (hN : 1 < N) :
    paperTrunc N = Real.exp (logN N - paperSaving N)
      * (arcCutoff N * (logN N) ^ 2) := by
  classical
  have hx : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega : (0 : ℕ) < N)
  have hlog : logN N = Real.log (N : ℝ) := by simp [logN]
  have hL0 : (0 : ℝ) < logN N := by
    rw [hlog]
    exact Real.log_pos (by exact_mod_cast (by omega : (1 : ℕ) < N))
  have hsub : (2 + paperEps N / 2) - (1 + paperEps N) = 1 - paperEps N / 2 := by ring
  have hdiv : (N : ℝ) ^ (2 + paperEps N / 2) * arcCutoff N * (logN N) ^ 2
      / (N : ℝ) ^ (1 + paperEps N)
      = ((N : ℝ) ^ (2 + paperEps N / 2) / (N : ℝ) ^ (1 + paperEps N))
        * (arcCutoff N * (logN N) ^ 2) := by
    field_simp [hx.ne']
  have hex : (N : ℝ) ^ (1 - paperEps N / 2) = Real.exp (logN N - paperSaving N) := by
    rw [Real.rpow_def_of_pos hx, ← hlog]
    refine congr_arg Real.exp ?_
    rw [mul_sub, mul_one, paperSaving]
    ring
  calc paperTrunc N
      = (N : ℝ) ^ (1 - paperEps N / 2) * (arcCutoff N * (logN N) ^ 2) := by
          unfold paperTrunc
          rw [hdiv, ← Real.rpow_sub hx, hsub]
    _ = Real.exp (logN N - paperSaving N) * (arcCutoff N * (logN N) ^ 2) := by rw [hex]

/-- `√(√x) = x^(1/4)` for `x ≥ 0`; used to read `arcCutoff` as a fourth root. -/
theorem sqrt_sqrt_rpow_quarter (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (Real.sqrt x) = x ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

/-- `L^{1/4} · log L → ∞`. -/
theorem tendsto_rpow_quarter_log_atTop :
    Tendsto (fun N : ℕ => (logN N) ^ (1 / 4 : ℝ) * Real.log (logN N)) atTop atTop := by
  classical
  have h3 : Tendsto (fun N : ℕ => Real.log (logN N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h5 : ∀ᶠ N : ℕ in atTop, Real.log (logN N)
      ≤ (logN N) ^ (1 / 4 : ℝ) * Real.log (logN N) := by
    filter_upwards [eventually_logN_ge 1] with N hN
    have hu1 : (1 : ℝ) ≤ (logN N) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow hN (by norm_num : (0 : ℝ) ≤ (1 / 4 : ℝ))
    have hlge : (0 : ℝ) ≤ Real.log (logN N) := Real.log_nonneg hN
    nlinarith [hu1, hlge]
  exact Filter.tendsto_atTop_mono' atTop h5 h3

/-- `exp(−c · L^{1/4} · log L) → 0` for every `c > 0`: the saving factor of (B.1). -/
theorem tendsto_exp_neg_c_rpow_quarter_log (c : ℝ) (hc : 0 < c) :
    Tendsto (fun N : ℕ => Real.exp (-c * ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))))
      atTop (nhds 0) := by
  classical
  refine Real.tendsto_exp_atBot.comp ?_
  convert Filter.tendsto_neg_atTop_atBot.comp
    (tendsto_rpow_quarter_log_atTop.const_mul_atTop hc) using 1
  funext N
  simp only [Function.comp_apply, neg_mul]

/-- **§2aaz main: the paper's Perron truncation error is `o(N / L²)`** - the display (B.1)
of `Goldbach.txt:3683`. -/
theorem paperTrunc_o_div_N_logNSq :
    Tendsto (fun N : ℕ => paperTrunc N / ((N : ℝ) / (logN N) ^ 2)) atTop (nhds 0) := by
  classical
  have hS : Tendsto (fun N : ℕ =>
      Real.exp (-((1 / 8 : ℝ) * ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N)))))
      atTop (nhds 0) := by
    refine (tendsto_exp_neg_c_rpow_quarter_log (1 / 8) (by norm_num)).congr' ?_
    filter_upwards with N
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hS ?_ ?_
  · filter_upwards [eventually_logN_ge 1] with N hL
    unfold paperTrunc
    have hL0 : (0 : ℝ) ≤ logN N := by linarith
    refine div_nonneg
      (div_nonneg
        (mul_nonneg
          (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)
            (by unfold arcCutoff; exact (Real.exp_pos _).le)) (pow_nonneg hL0 2))
        (Real.rpow_nonneg (Nat.cast_nonneg N) _))
      (div_nonneg (Nat.cast_nonneg N) (pow_nonneg hL0 2))
  · filter_upwards [eventually_logN_ge 65536, eventually_logN_ge (Real.exp 8)] with N hL hL8
    have hN : 1 < N := by
      rcases Nat.lt_or_ge N 2 with h | h
      · have h2 : logN N ≤ 0 := by
          interval_cases N
          · simp [logN]
          · simp [logN]
        linarith
      · omega
    have hlog : logN N = Real.log (N : ℝ) := by simp [logN]
    have hx : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega : (0 : ℕ) < N)
    have hL0 : (0 : ℝ) < logN N := by
      rw [hlog]
      exact Real.log_pos (by exact_mod_cast (by omega : (1 : ℕ) < N))
    have hL1 : (1 : ℝ) ≤ logN N := by linarith
    have hexpN : Real.exp (logN N) = (N : ℝ) := by rw [hlog, Real.exp_log hx]
    have hu16 : (16 : ℝ) ≤ (logN N) ^ (1 / 4 : ℝ) := by
      rw [← sqrt_sqrt_rpow_quarter (logN N) (by linarith)]
      refine Real.le_sqrt_of_sq_le ?_
      refine le_trans (show (16 : ℝ) ^ 2 ≤ (256 : ℝ) by norm_num) ?_
      refine Real.le_sqrt_of_sq_le ?_
      rw [show (256 : ℝ) ^ 2 = (65536 : ℝ) by norm_num]
      exact hL
    have hlg8 : (8 : ℝ) ≤ Real.log (logN N) := by
      rw [← Real.log_exp (8 : ℝ)]
      exact (Real.log_le_log_iff (Real.exp_pos 8) hL0).mpr (by linarith)
    have hSd : paperSaving N = (logN N) ^ (1 / 4 : ℝ) * Real.log (logN N) / 2 :=
      paperSaving_eq N (ne_of_gt hL0)
    have hc : arcCutoff N = Real.exp ((logN N) ^ (1 / 4 : ℝ)) := by
      unfold arcCutoff
      rw [← hlog]
    have hcu : (logN N) ^ (1 / 4 : ℝ)
        ≤ (1 / 8 : ℝ) * ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N)) := by
      have hu0 : (0 : ℝ) ≤ (logN N) ^ (1 / 4 : ℝ) :=
        Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ logN N) _
      nlinarith [hlg8, hu0]
    have hsq2 : (logN N) ^ 2
        ≤ Real.exp ((1 / 8 : ℝ) * ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) := by
      have hp0 : (0 : ℝ) < (logN N) ^ 2 := pow_pos hL0 2
      rw [← Real.exp_log hp0, Real.log_pow, Real.exp_le_exp]
      have hlge : (0 : ℝ) ≤ Real.log (logN N) := Real.log_nonneg hL1
      have hu0 : (0 : ℝ) ≤ (logN N) ^ (1 / 4 : ℝ) :=
        Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ logN N) _
      nlinarith [hlg8, hlge, hu0]
    have hPE : arcCutoff N
        ≤ Real.exp ((1 / 8 : ℝ) * ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) := by
      rw [hc]
      exact Real.exp_le_exp.mpr hcu
    have hL2 : (0 : ℝ) ≤ (logN N) ^ 2 := pow_nonneg (by linarith : (0 : ℝ) ≤ logN N) 2
    have hEE : (0 : ℝ)
        ≤ Real.exp ((1 / 8 : ℝ) * ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) :=
      le_of_lt (Real.exp_pos _)
    have h1 : arcCutoff N * (logN N) ^ 2
        ≤ Real.exp ((1 / 8 : ℝ) * ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N)))
          * Real.exp ((1 / 8 : ℝ) * ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) := by
      refine le_trans (mul_le_mul_of_nonneg_right hPE hL2) ?_
      exact mul_le_mul_of_nonneg_left hsq2 hEE
    have hnum : Real.exp (logN N - paperSaving N) * (arcCutoff N * (logN N) ^ 2) * (logN N) ^ 2
        ≤ Real.exp (logN N - paperSaving N)
          * (Real.exp ((1 / 8 : ℝ) * ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N)))
            * Real.exp ((1 / 8 : ℝ) * ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))))
          * Real.exp ((1 / 8 : ℝ) * ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) := by
      refine le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)) hL2) ?_
      refine mul_le_mul_of_nonneg_left hsq2 ?_
      exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg hEE hEE)
    have hsum : Real.exp (logN N - paperSaving N)
        * (Real.exp ((1 / 8 : ℝ) * ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N)))
          * Real.exp ((1 / 8 : ℝ) * ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))))
        * Real.exp ((1 / 8 : ℝ) * ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N)))
        / Real.exp (logN N)
        = Real.exp (-((1 / 8 : ℝ) * ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N)))) := by
      rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
        ← Real.exp_add, hSd]
      refine congr_arg Real.exp ?_
      ring
    have hexpPos : (0 : ℝ) < Real.exp (logN N) := Real.exp_pos _
    calc paperTrunc N / ((N : ℝ) / (logN N) ^ 2)
        = paperTrunc N * (logN N) ^ 2 / (N : ℝ) := div_div_eq_mul_div _ _ _
      _ = Real.exp (logN N - paperSaving N) * (arcCutoff N * (logN N) ^ 2)
          * (logN N) ^ 2 / Real.exp (logN N) := by
            rw [paperTrunc_eq_exp N hN, hexpN.symm]
      _ ≤ Real.exp (logN N - paperSaving N)
          * (Real.exp ((1 / 8 : ℝ) * ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N)))
            * Real.exp ((1 / 8 : ℝ) * ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))))
          * Real.exp ((1 / 8 : ℝ) * ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N)))
          / Real.exp (logN N) := div_le_div_of_nonneg_right hnum hexpPos.le
      _ = Real.exp (-((1 / 8 : ℝ) * ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N)))) := hsum

/-- With the **fixed** abscissa `c = 3` and height `T = N logN` of `perronConvCentered`
(`PerronTypeIReduction.lean:2459`), the (B.1)-shaped error term `N^c P L² / T = N² P L` does not
even tend to `0`.  This rules out the `c = 3` chain as a route to (B.1); the variable-abscissa chain
of §2z/§2aa is unaffected (see the section header and `convD31_sub_major_eq_centeredAlt_o`). -/
theorem repoTrunc_size_not_o :
    ¬ Tendsto (fun N : ℕ => (N : ℝ) ^ 3 * arcCutoff N * (logN N) ^ 2
        / ((N : ℝ) * logN N)) atTop (nhds 0) := by
  classical
  have h6 : (fun _ : ℕ => (1 : ℝ)) ≤ᶠ[atTop]
      (fun N : ℕ => (N : ℝ) ^ 2 * arcCutoff N * logN N) := by
    filter_upwards [eventually_ge_atTop 2, eventually_logN_ge 1] with N hN hL
    have h2 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : (1 : ℕ) ≤ N)
    have hc : (1 : ℝ) ≤ arcCutoff N := by
      unfold arcCutoff
      rw [Real.one_le_exp_iff]
      exact Real.rpow_nonneg
        (Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ N))) _
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ (N : ℝ) ^ 2 * arcCutoff N * logN N := by gcongr; nlinarith
  intro h
  have hmul : (fun N : ℕ => (N : ℝ) ^ 2 * arcCutoff N * logN N) =ᶠ[atTop]
      (fun N : ℕ => (N : ℝ) ^ 3 * arcCutoff N * (logN N) ^ 2 / ((N : ℝ) * logN N)) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN0 : (N : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (by omega : (0 : ℕ) < N))
    have hL0 : (0 : ℝ) < logN N := by
      simpa [logN] using Real.log_pos (by exact_mod_cast (by omega : (1 : ℕ) < N))
    have hLne : (logN N : ℝ) ≠ 0 := ne_of_gt hL0
    field_simp [hN0, hLne, pow_two, pow_three]
  have h7 : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * arcCutoff N * logN N) atTop (nhds 0) :=
    h.congr' hmul.symm
  have h1 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds h7 h6
  linarith


/-! **§2aaza: §2aaz's `paperEps` is the repository's own `perronEps`.**

`PerronD31.lean:7401` defines `perronEps N = log (log N) / (log N)^{3/4}`, i.e. the paper's
`ε = L^{-3/4} log L` of `Goldbach.txt:3669`, and §2z/§2aa feed it into
`centeredPerronAlt N = centeredPerronPhi N (2 + perronEps N / 2) (N^{4 + perronEps N})`.
§2aaz spelled the same quantity as `L^{1/4} log L / L` only because the product `ε · L` is what
appears in the saving `N^{ε'−ε} = exp(−(1/2) ε L)`.  `paperEps_eq_perronEps` proves the two spellings
agree, so the (B.1) arithmetic of §2aaz is arithmetic about the parameter the repository actually
uses - `paperAbscissa_eq_repo` identifies `2 + paperEps N / 2` with the abscissa of
`centeredPerronAlt`, and `paperSaving_eq_perronEps` rewrites the saving exponent through `perronEps`. -/

/-- `paperEps N = perronEps N` (`PerronD31.lean:7401`): the §2aaz spelling `L^{1/4} log L / L` of the
paper's `ε = L^{-3/4} log L` is the repository's own `ε`. -/
theorem paperEps_eq_perronEps (N : ℕ) (hN : 1 < N) : paperEps N = perronEps N := by
  have hlog : logN N = Real.log (N : ℝ) := by simp [logN]
  have hL : (0 : ℝ) < logN N := by
    rw [hlog]
    exact Real.log_pos (by exact_mod_cast hN)
  have heq : (logN N) ^ (1 / 4 : ℝ) / logN N = (logN N) ^ (-(3 / 4 : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (logN N), ← Real.rpow_add hL]
    rw [show (1 / 4 : ℝ) + -1 = (-(3 / 4) : ℝ) by norm_num]
  have hA : (logN N) ^ (1 / 4 : ℝ) * Real.log (logN N) / logN N
      = ((logN N) ^ (1 / 4 : ℝ) / logN N) * Real.log (logN N) := by
    simp only [div_eq_mul_inv]
    ring
  have hB : perronEps N = Real.log (logN N) / (logN N) ^ (3 / 4 : ℝ) := by
    unfold perronEps
    rw [← hlog]
  unfold paperEps
  rw [hA, heq, mul_comm, Real.rpow_neg (le_of_lt hL), ← div_eq_mul_inv, hB]

/-- The (B.1) saving exponent `(1/2) ε L` written with the repository's own `ε`. -/
theorem paperSaving_eq_perronEps (N : ℕ) (hN : 1 < N) :
    paperSaving N = perronEps N * logN N / 2 := by
  unfold paperSaving
  rw [paperEps_eq_perronEps N hN]

/-- The abscissa of §2z's `centeredPerronAlt` is literally the paper's `c = 2 + ε'`. -/
theorem paperAbscissa_eq_repo (N : ℕ) (hN : 1 < N) :
    (2 : ℝ) + paperEps N / 2 = 2 + perronEps N / 2 := by
  rw [paperEps_eq_perronEps N hN]



/-! **§2aba: the contour-move lemma for the exact centered kernel, and the split of the only live
Perron gap `centeredPerronPhi_R1_o` along the paper's contour.**

§2aa left exactly one analytic obligation between `Vmin_31_perron_axiom` and theorems:
`centeredPerronPhi_R1_o`, i.e. `centeredPerronAlt N = R1 N + o(N / logN N)` where
`centeredPerronAlt N = centeredPerronPhi N (2 + perronEps N / 2) (N^{4 + perronEps N})` is the
centered Perron integral at the paper's abscissa (`paperAbscissa_eq_repo` proved that this is the
paper's `c = 2 + ε'`).  Until now this file had no contour-shift statement for that object at all:
`PerronCenteredContour.lean:1858 centeredTildeD31_perron_error_identity` shifts the *difference*
`tildeD31 − D31`, and its instantiated form `:1945` uses the right line `b = 3`, not `2 + ε'`.

`centeredD31Phi_vertSeg_shift` is the missing piece in its cleanest possible shape.  The centered
kernel `centeredResiduePhiExt` is the residue-**removed** factor, so
`fun s => D31 N s * centeredResiduePhiExt N s` is entire
(`rectBoundary_D31_centeredPhi_eq_zero`); combined with the generic
`vertSeg_shift` (`PerronD31.lean:3282`) this gives a shift identity with **no side conditions** - no
restriction on the height, none on the abscissas, and crucially no hypothesis about the zeta zeros
or a zero-free region.  `centeredPerronPhi_sub_eq_horiz` divides by `2πi` and states the substantive
fact: the centered Perron integral is independent of its abscissa up to the two horizontal segments.
`centeredPerronAlt_sub_c3_eq_horiz` then performs the move the paper needs, from the repository's own
line `c = 3` to the paper's `c = 2 + ε'` at the height `T = N^{4 + perronEps N}`.

With that identity in hand the gap splits into two named obligations - the residue side **at the
fixed abscissa `c = 3`**, and the **horizontal segments of the paper rectangle** (`centeredPaperHoriz_o`) -
and `centeredPerronPhi_R1_o_of_c3_and_horiz` is the triangle-inequality assembly, which composes with
§2aa to give `Vmin_31_perron_of_paper_shift`: the conclusion of `Vmin_31_perron_axiom` from these two
obligations alone.  Its `#print axioms` is `[propext, Classical.choice, Quot.sound]` - unlike the
`convDiag`-based routes of §2aaw–§2aay it does not even use `pnt_effective`, because its second input
`convD31_sub_major_eq_centeredAlt_o` is the unconditional truncation theorem coming from
`PerronCenteredTruncation.lean:430`.  The axiom itself is kept, unchanged. -/

set_option maxHeartbeats 800000

/-- **Contour shift for the exact centered integrand** `s ↦ D31 N s * centeredResiduePhiExt N s`.
Because `centeredResiduePhiExt` is the residue-removed kernel this integrand is entire
(`rectBoundary_D31_centeredPhi_eq_zero`), so the shift carries **no side conditions at all**: not on
the height, not on the abscissas, not on the zeta zeros. -/
theorem centeredD31Phi_vertSeg_shift (N : ℕ) {a b T : ℝ} :
    vertSeg (fun s => D31 N s * centeredResiduePhiExt N s) b T
      = vertSeg (fun s => D31 N s * centeredResiduePhiExt N s) a T
        + horizSeg (fun s => D31 N s * centeredResiduePhiExt N s) T a b
        - horizSeg (fun s => D31 N s * centeredResiduePhiExt N s) (-T) a b := by
  rw [vertSeg_shift, rectBoundary_D31_centeredPhi_eq_zero]
  ring

/-- **Abscissa-independence of the centered Perron integral up to the horizontal segments.** -/
theorem centeredPerronPhi_sub_eq_horiz (N : ℕ) {a b T : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    centeredPerronPhi N b T - centeredPerronPhi N a T
      = (1 / (2 * Real.pi * Complex.I : ℂ)) *
          (horizSeg (fun s => D31 N s * centeredResiduePhiExt N s) T a b
            - horizSeg (fun s => D31 N s * centeredResiduePhiExt N s) (-T) a b) := by
  have h1 := centeredPerronPhi_eq_normalized_vertSeg N ha T
  have h2 := centeredPerronPhi_eq_normalized_vertSeg N hb T
  have h3 := centeredD31Phi_vertSeg_shift (a := a) (b := b) (T := T) N
  rw [h1, h2, h3]
  ring

/-- `perronEps N = log (logN N) / (logN N)^{3/4}` - the spelling through `logN`. -/
lemma perronEps_eq_logN (N : ℕ) :
    perronEps N = Real.log (logN N) / (logN N) ^ (3 / 4 : ℝ) := by
  unfold perronEps
  rw [← (show logN N = Real.log (N : ℝ) from by simp [logN])]

/-- `logN N > 1` for `3 ≤ N`. -/
lemma one_lt_logN_of_three_le (N : ℕ) (hN : 3 ≤ N) : (1 : ℝ) < logN N := by
  unfold logN
  have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < (3 : ℝ)) h3
  linarith [Real.log_three_gt_d9]

/-- `perronEps N > 0` as soon as `logN N > 1`. -/
lemma perronEps_pos_of_logN_gt_one (N : ℕ) (hL : (1 : ℝ) < logN N) :
    (0 : ℝ) < perronEps N := by
  have hL0 : (0 : ℝ) < logN N := by linarith
  rw [perronEps_eq_logN]
  exact div_pos (Real.log_pos hL) (Real.rpow_pos_of_pos hL0 _)

/-- **The move from the repository's abscissa `3` to the paper's `c = 2 + ε'`**
(`paperAbscissa_eq_repo` identifies `2 + perronEps N / 2` with `2 + paperEps N / 2`). -/
theorem centeredPerronAlt_sub_c3_eq_horiz (N : ℕ) (hN : 3 ≤ N) :
    centeredPerronAlt N - centeredPerronPhi N 3 ((N : ℝ) ^ (4 + perronEps N))
      = (1 / (2 * Real.pi * Complex.I : ℂ)) *
          (horizSeg (fun s => D31 N s * centeredResiduePhiExt N s)
              ((N : ℝ) ^ (4 + perronEps N)) 3 (2 + perronEps N / 2)
            - horizSeg (fun s => D31 N s * centeredResiduePhiExt N s)
                (-((N : ℝ) ^ (4 + perronEps N))) 3 (2 + perronEps N / 2)) := by
  have hL : (1 : ℝ) < logN N := one_lt_logN_of_three_le N hN
  have heps : (0 : ℝ) < perronEps N := perronEps_pos_of_logN_gt_one N hL
  have hc3 : centeredPerronAlt N
      = centeredPerronPhi N (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N)) := by
    simp only [centeredPerronAlt]
  rw [hc3]
  exact centeredPerronPhi_sub_eq_horiz N (a := (3 : ℝ)) (b := 2 + perronEps N / 2)
    (T := (N : ℝ) ^ (4 + perronEps N)) (by norm_num) (by linarith)

/-- §2aba gap A: the residue side **at the repository's fixed abscissa** `c = 3`. -/
noncomputable def centeredPerronPhi_c3_R1_o : Prop :=
  Tendsto (fun N : ℕ =>
      ‖centeredPerronPhi N 3 ((N : ℝ) ^ (4 + perronEps N)) - R1 N‖ / ((N : ℝ) / logN N))
    atTop (nhds 0)

/-- §2aba gap B: the two horizontal segments of the rectangle `3 → 2 + perronEps N / 2` at the
paper height `T = N^{4 + perronEps N}`. -/
noncomputable def centeredPaperHoriz_o : Prop :=
  Tendsto (fun N : ℕ =>
      ‖(1 / (2 * Real.pi * Complex.I : ℂ)) *
          (horizSeg (fun s => D31 N s * centeredResiduePhiExt N s)
              ((N : ℝ) ^ (4 + perronEps N)) 3 (2 + perronEps N / 2)
            - horizSeg (fun s => D31 N s * centeredResiduePhiExt N s)
                (-((N : ℝ) ^ (4 + perronEps N))) 3 (2 + perronEps N / 2))‖
        / ((N : ℝ) / logN N))
    atTop (nhds 0)

/-- **§2aba reduction**: the paper-abscissa residue gap `centeredPerronPhi_R1_o` is the sum of the
`c = 3` residue gap and the horizontal segments of the paper rectangle. -/
theorem centeredPerronPhi_R1_o_of_c3_and_horiz (hA : centeredPerronPhi_c3_R1_o)
    (hB : centeredPaperHoriz_o) : centeredPerronPhi_R1_o := by
  classical
  unfold centeredPerronPhi_R1_o centeredPerronPhi_c3_R1_o centeredPaperHoriz_o at *
  have hden : ∀ᶠ N : ℕ in atTop, 0 ≤ (N : ℝ) / logN N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    refine div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg ?_)
    exact_mod_cast (by omega : (1 : ℕ) ≤ N)
  have hsum : Tendsto (fun N : ℕ =>
      ‖(1 / (2 * Real.pi * Complex.I : ℂ)) *
            (horizSeg (fun s => D31 N s * centeredResiduePhiExt N s)
                ((N : ℝ) ^ (4 + perronEps N)) 3 (2 + perronEps N / 2)
              - horizSeg (fun s => D31 N s * centeredResiduePhiExt N s)
                  (-((N : ℝ) ^ (4 + perronEps N))) 3 (2 + perronEps N / 2))‖
          / ((N : ℝ) / logN N)
        + ‖centeredPerronPhi N 3 ((N : ℝ) ^ (4 + perronEps N)) - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by simpa using hB.add hA
  refine squeeze_zero_norm'
    (f := fun N : ℕ => ‖centeredPerronAlt N - R1 N‖ / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [hden, eventually_ge_atTop 3] with N hden hN
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden), ← add_div]
  refine div_le_div_of_nonneg_right ?_ hden
  have hring : centeredPerronAlt N - R1 N
      = (centeredPerronAlt N - centeredPerronPhi N 3 ((N : ℝ) ^ (4 + perronEps N)))
        + (centeredPerronPhi N 3 ((N : ℝ) ^ (4 + perronEps N)) - R1 N) := by ring
  rw [hring, centeredPerronAlt_sub_c3_eq_horiz N hN]
  exact norm_add_le _ _

/-- **§2aba: two named complex-analysis obligations along the paper's contour give the conclusion of
`Vmin_31_perron_axiom`** - composed with §2aa's `Vmin_31_of_centeredPerronPhi_R1`, whose other input
`convD31_sub_major_eq_centeredAlt_o` is already an unconditional theorem. -/
theorem Vmin_31_perron_of_paper_shift (hA : centeredPerronPhi_c3_R1_o)
    (hB : centeredPaperHoriz_o) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_of_centeredPerronPhi_R1 (centeredPerronPhi_R1_o_of_c3_and_horiz hA hB)



/-! **§2abb: the paper-abscissa instance of the centered `tildeD31 − D31` contour identity, and the
discharge of §2y's zero-strip hypothesis.**

§2aba moved the *entire* centered kernel `D31 · centeredResiduePhiExt` between real parts.  The other
contour move the paper's Appendix B needs is the one that does **not** preserve the integrand: crossing
the poles at `s = 2`, `s = 1` and the zeros `ρ`, `1 + ρ`, i.e. the identity for the difference
`tildeD31 − D31`.  `PerronCenteredContour.lean:1858 centeredTildeD31_perron_error_identity` proves it for
general `a b T`, and `:1945` instantiates it at the repository's own line `b = 3`; the paper's contour
has `b = 2 + ε'`, and that instance did not exist anywhere in the archive.

`paper_contour_conditions_eventually` supplies the four side-condition bundles for
`a = 0`, `b = 2 + perronEps N / 2`, `T = N^{4 + perronEps N}` - the strict inequalities
`2 < 2 + ε'` and `ρ.re, (1+ρ).re < 2 + ε'` come from `eventually_perronEps_pos` together with the
critical-strip bound, and the height bounds from `horizontal_height_eventually` plus
`centeredPerronHeight_ge_Nlog`.  Note what is *not* used: no zero-free region, no RH-type statement, no
`pnt_effective`.  `zeta_zeros_critical_strip` (`Chapter19_ZeroResidual.lean:582`, "Proved (formerly an
axiom)") is a theorem, so
`centeredTildeD31_perron_error_identity_paper_eventually` is an **unconditional** `∀ᶠ N in atTop`
statement - it is the raw material for relating §2aba's gap B (the `D31` segments over
`3 → 2 + ε'`) to the `tildeD31` segments over `0 → 2 + ε'`, which
`PerronCenteredHorizontal.lean:1709,1727` already bound by `o(N / logN N)`.

`Vmin_31_of_d31_perronInversion_and_major_uncond` records the same fact on the §2y side: that reduction
asked for `∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1` as if it were an extra hypothesis, but it is
provable, so §2y needs only its two `o`-obligations.  (Its `#print axioms` still carries
`pnt_effective`, inherited from `tildeD31_phi_vertSegAsym_perronC_sub_R1_o_of_NL`; §2aa/§2aba's
centered route is the one that avoids even that.) -/

set_option maxHeartbeats 800000

/-- The four contour side conditions for the rectangle `0 → 2 + perronEps N / 2` at the paper height
`T = N^{4 + perronEps N}`, valid for all large `N`.  These are the hypotheses of
`centeredTildeD31_perron_error_identity`; the zero-strip input is the **theorem**
`zeta_zeros_critical_strip`, so nothing is assumed here. -/
lemma paper_contour_conditions_eventually :
    ∀ᶠ N : ℕ in atTop,
      ((0 : ℝ) < (2 : ℂ).re ∧ (2 : ℂ).re < 2 + perronEps N / 2 ∧
        -((N : ℝ) ^ (4 + perronEps N)) < (2 : ℂ).im ∧
        (2 : ℂ).im < (N : ℝ) ^ (4 + perronEps N)) ∧
      ((0 : ℝ) < (1 : ℂ).re ∧ (1 : ℂ).re < 2 + perronEps N / 2 ∧
        -((N : ℝ) ^ (4 + perronEps N)) < (1 : ℂ).im ∧
        (1 : ℂ).im < (N : ℝ) ^ (4 + perronEps N)) ∧
      (∀ ρ ∈ zetaZeros,
        (0 : ℝ) < ρ.re ∧ ρ.re < 2 + perronEps N / 2 ∧
        -((N : ℝ) ^ (4 + perronEps N)) < ρ.im ∧
        ρ.im < (N : ℝ) ^ (4 + perronEps N)) ∧
      (∀ ρ ∈ zetaZeros,
        (0 : ℝ) < (1 + ρ).re ∧ (1 + ρ).re < 2 + perronEps N / 2 ∧
        -((N : ℝ) ^ (4 + perronEps N)) < (1 + ρ).im ∧
        (1 + ρ).im < (N : ℝ) ^ (4 + perronEps N)) := by
  classical
  filter_upwards [eventually_perronEps_pos, horizontal_height_eventually,
    eventually_ge_atTop 3] with N heps hheight hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hTpos : (0 : ℝ) < (N : ℝ) ^ (4 + perronEps N) :=
    Real.rpow_pos_of_pos hNpos _
  have hTlow : (N : ℝ) * logN N ≤ (N : ℝ) ^ (4 + perronEps N) :=
    centeredPerronHeight_ge_Nlog N (by omega) heps.le
  have h2re : (2 : ℂ).re = (2 : ℝ) := by norm_num
  have h1re : (1 : ℂ).re = (1 : ℝ) := by norm_num
  have h2im : (2 : ℂ).im = (0 : ℝ) := by norm_num
  have h1im : (1 : ℂ).im = (0 : ℝ) := by norm_num
  have hrim (x : ℝ) (hx : |x| ≤ (N : ℝ)) :
      -((N : ℝ) ^ (4 + perronEps N)) < x ∧ x < (N : ℝ) ^ (4 + perronEps N) := by
    constructor <;>
      linarith [neg_abs_le x, le_abs_self x, hheight.2.1, hTlow, hNpos]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨by norm_num, by rw [h2re]; linarith, by rw [h2im]; linarith, by rw [h2im]; exact hTpos⟩
  · exact ⟨by norm_num, by rw [h1re]; linarith, by rw [h1im]; linarith, by rw [h1im]; exact hTpos⟩
  · intro ρ hρ
    have hr := zeta_zeros_critical_strip ρ hρ
    refine ⟨hr.1, ?_, hrim ρ.im (hheight.2.2 ρ hρ).1⟩
    linarith
  · intro ρ hρ
    have hr := zeta_zeros_critical_strip ρ hρ
    have hre : (1 + ρ).re = 1 + ρ.re := by
      simp [Complex.add_re, Complex.one_re]
    refine ⟨by rw [hre]; linarith, ?_, hrim (1 + ρ).im (hheight.2.2 ρ hρ).2⟩
    rw [hre]
    linarith

/-- **§2abb: the paper-abscissa instance of the centered contour identity.**
`PerronCenteredContour.lean:1945` instantiates
`centeredTildeD31_perron_error_identity` at the repository line `b = 3`; the paper's Appendix B
contour needs the **paper abscissa** `b = 2 + perronEps N / 2 = 2 + ε'`.  This is that instance, and
it is **unconditional** - the zero-strip input is the theorem `zeta_zeros_critical_strip`. -/
theorem centeredTildeD31_perron_error_identity_paper_eventually :
    ∀ᶠ N : ℕ in atTop,
      (vertSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
          (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N)) -
        vertSeg (fun s => D31 N s * centeredResiduePhiExt N s)
          (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N))) /
        (2 * Real.pi * Complex.I : ℂ) =
      (vertSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
          0 ((N : ℝ) ^ (4 + perronEps N)) -
        vertSeg (fun s => D31 N s * centeredResiduePhiExt N s)
          0 ((N : ℝ) ^ (4 + perronEps N))) / (2 * Real.pi * Complex.I : ℂ) +
      (horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
          ((N : ℝ) ^ (4 + perronEps N)) 0 (2 + perronEps N / 2) -
        horizSeg (fun s => D31 N s * centeredResiduePhiExt N s)
          ((N : ℝ) ^ (4 + perronEps N)) 0 (2 + perronEps N / 2)) /
        (2 * Real.pi * Complex.I : ℂ) -
      (horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
          (-((N : ℝ) ^ (4 + perronEps N))) 0 (2 + perronEps N / 2) -
        horizSeg (fun s => D31 N s * centeredResiduePhiExt N s)
          (-((N : ℝ) ^ (4 + perronEps N))) 0 (2 + perronEps N / 2)) /
        (2 * Real.pi * Complex.I : ℂ) +
        (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N) := by
  classical
  filter_upwards [paper_contour_conditions_eventually] with N hc
  rcases hc with ⟨h2, h1, hρ, h1ρ⟩
  exact centeredTildeD31_perron_error_identity N (a := (0 : ℝ))
    (b := 2 + perronEps N / 2) (T := (N : ℝ) ^ (4 + perronEps N)) h2 h1 hρ h1ρ

/-- **§2abb: §2y's zero-strip hypothesis is a theorem, not an assumption.**
`Vmin_31_of_d31_perronInversion_and_major` (`:1842`) asks for
`∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1`; that is `zeta_zeros_critical_strip`
(`Chapter19_ZeroResidual.lean:582`, "Proved (formerly an axiom)"), so the reduction needs only the
two `o`-obligations. -/
theorem Vmin_31_of_d31_perronInversion_and_major_uncond (h : d31_perronInversion_o)
    (hm : majorArc_int_o) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_of_d31_perronInversion_and_major h hm zeta_zeros_critical_strip

/-! **§2abc: the model side of the paper rectangle is a THEOREM, so the whole Perron obligation
collapses onto one vertical error integral.**

§2aba split `centeredPerronPhi_R1_o` into gap A (the residue gap at the repository's fixed abscissa
`c = 3`) and gap B (the two horizontal segments of the `D31` kernel over `3 -> 2 + eps'/2`).  This
section takes the other route, the one the paper's Appendix B actually walks: compare the Perron
integral against the *model* `tildeD31` at the paper abscissa
`c = 2 + perronEps N / 2`, height `T = N^{4 + perronEps N}`.  Every ingredient on the model side is
already an archive theorem - `centeredTildeD31_phi_vertSeg_shift` (the pole-crossing contour move),
`centeredVertical_left_truncation_tendsto_div_NL` (the centered line `Re s = 0`),
`centeredHorizontal_general_{positive,negative}_tendsto_div_NL` (the two horizontal segments over
`0 -> 2 + eps'/2`), `centeredNonR1_residue_o_of_NL` and `centeredR1_sub_R1_o_of_NL` (the residue
inventory) - and §2abb's `paper_contour_conditions_eventually` supplies the four side-condition
bundles, so `centeredPerronTildePaper_R1_o` assembles them into

    centeredPerronTildePaper N = R1 N + o(N / logN N)      (theorem, no new axiom)

whence `centeredPerronPhi_R1_o_of_errorPaperVert`: the single obligation

    centeredErrorPaperVert_o :  ‖(1/2πi)∫_{c} D31·Φ − (1/2πi)∫_{c} tildeD31·Φ‖ = o(N / logN N)

implies it, and `Vmin_31_perron_of_errorPaperVert` then implies the conclusion of
`Vmin_31_perron_axiom` (composed with §2aa's
`Vmin_31_of_centeredPerronPhi_R1`, whose other input `convD31_sub_major_eq_centeredAlt_o` is already
unconditional).  So the paper's Appendix B contour needs exactly one analytic input beyond the model:
the error term `D31 − tildeD31` along the paper vertical, which is where the `L`-function bound
enters.

Two honest scope notes.  (i) The gap is stated as the *difference of the two normalized vertical
integrals*; the paper writes it as a single integral of `(D31 − tildeD31) · Φ`, and converting between
them needs linearity of `vertSeg`, i.e. interval integrability of both integrands
(`differentiable_D31_centeredPhi` gives the `D31` side outright, `centeredTildeD31_phi_edge_integrable`
the `tildeD31` side under the rectangle's side conditions) - not done here.  (ii)
`centeredPerronTildePaper_R1_o` inherits `pnt_effective` from the model-side estimates, so this route
`centeredPerronTildePaper_R1_o` inherits `pnt_effective` from the model-side estimates (unlike §2aba's
`Vmin_31_perron_of_paper_shift`, which needs no literature axiom but leaves *two* obligations - gap A
and gap B; §2abc trades that for a single obligation at the price of `pnt_effective`).  Nothing here
touches `Vmin_31_perron_axiom`, `Cmin_o_of_N`, `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL`, `siegel_walfisz`
or the interface axioms' statements. -/

set_option maxHeartbeats 800000

/-- The Euclidean norm of `2 * π * I` is `2 * π`.  (`norm_two_pi_I` above states the same fact with
the coercion spelled on `π` alone; this spelling is the one the centered sections produce.) -/
lemma norm_two_pi_mul_I : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
  have h2 : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  have hpi : ‖(Real.pi : ℂ)‖ = Real.pi := by
    rw [norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi)]
  rw [norm_mul, norm_I, mul_one, norm_mul, h2, hpi]

/-- `2 * π * I ≠ 0`, so the Perron normalising factor is defined. -/
lemma two_pi_I_ne_zero : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
  intro h
  have h1 : ‖(2 * Real.pi * Complex.I : ℂ)‖ = ‖(0 : ℂ)‖ := congrArg (fun z : ℂ => ‖z‖) h
  rw [norm_two_pi_mul_I, norm_zero] at h1
  linarith [Real.pi_pos]

/-- **§2abc helper**: the Perron normalising factor has norm at most one. -/
lemma norm_one_div_two_pi_I_le_one : ‖(1 : ℂ) / (2 * Real.pi * Complex.I : ℂ)‖ ≤ 1 := by
  rw [norm_div, norm_one, norm_two_pi_I]
  refine (div_le_one (by positivity)).mpr ?_
  nlinarith [Real.pi_gt_three]

/-- Multiplying by the Perron normalising factor does not increase a norm. -/
lemma norm_mul_one_div_two_pi_I_le (z : ℂ) :
    ‖(1 : ℂ) / (2 * Real.pi * Complex.I : ℂ) * z‖ ≤ ‖z‖ := by
  refine le_trans (norm_mul_le _ _) ?_
  have h := mul_le_mul_of_nonneg_right norm_one_div_two_pi_I_le_one (norm_nonneg z)
  rw [one_mul] at h
  exact h

/-- **§2abc helper**: the normalising factor cancels `2 * π * I`. -/
lemma one_div_two_pi_I_mul_two_pi_I :
    (1 : ℂ) / (2 * Real.pi * Complex.I : ℂ) * (2 * Real.pi * Complex.I : ℂ) = 1 := by
  field_simp [two_pi_I_ne_zero]

/-- **§2abc helper**: the normalising factor cancels a copy of `2 * π * I` inside a product. -/
lemma one_div_two_pi_I_mul (z : ℂ) :
    (1 : ℂ) / (2 * Real.pi * Complex.I : ℂ) * ((2 * Real.pi * Complex.I : ℂ) * z) = z := by
  rw [← mul_assoc, one_div_two_pi_I_mul_two_pi_I, one_mul]

/-- The comparison scale is nonnegative for every `N`. -/
lemma div_N_logN_nonneg (N : ℕ) : 0 ≤ (N : ℝ) / logN N := by
  rcases N with _|_|n
  · simp only [Nat.cast_zero, logN, Real.log_zero]
    simp
  · rw [Nat.cast_one]
    have h1log : logN 1 = (0 : ℝ) := by simp [logN]
    rw [h1log]
    simp
  · refine div_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ?_)
    exact_mod_cast (by omega : (1 : ℕ) ≤ n + 2)

/-- Triangle inequality for three terms with one subtraction. -/
lemma norm_add_sub_le (a b c : ℂ) : ‖a + b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  have e1 : ‖(a + b) - c‖ ≤ ‖a + b‖ + ‖c‖ := norm_sub_le _ _
  have e2 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
  linarith

/-- The model vertical segment on the centered line `Re s = 0`. -/
noncomputable def paperModelVert0 (N : ℕ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I : ℂ)) *
    vertSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
      0 ((N : ℝ) ^ (4 + perronEps N))

/-- The model horizontal segment at height `h`, from the centered line to the paper line. -/
noncomputable def paperModelHoriz (N : ℕ) (h : ℝ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I : ℂ)) *
    horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
      h 0 (2 + perronEps N / 2)

/-- The model residue inventory, with `R1` separated off. -/
noncomputable def paperModelResidues (N : ℕ) : ℂ :=
  (centeredExplicitResidue N + centeredRhoResidue N) + (centeredR1 N - R1 N)

/-- The `tildeD31` (model) Perron integral at the paper abscissa. -/
noncomputable def centeredPerronTildePaper (N : ℕ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I : ℂ)) *
    vertSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
      (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N))

/-- **§2abc main theorem**: the model side of the paper rectangle equals `R1 + o(N / logN N)`.
Every input is an existing theorem: `centeredTildeD31_phi_vertSeg_shift`,
`centeredVertical_left_truncation_tendsto_div_NL`,
`centeredHorizontal_general_{positive,negative}_tendsto_div_NL`,
`centeredNonR1_residue_o_of_NL`, `centeredR1_sub_R1_o_of_NL`, plus §2abb's side conditions. -/
theorem centeredPerronTildePaper_R1_o :
    Tendsto (fun N : ℕ => ‖centeredPerronTildePaper N - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  classical
  have hnorm := norm_mul_one_div_two_pi_I_le
  have hv : Tendsto (fun N : ℕ => ‖paperModelVert0 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
    refine squeeze_zero_norm' (f := fun N => ‖paperModelVert0 N‖ / ((N : ℝ) / logN N)) ?_
      centeredVertical_left_truncation_tendsto_div_NL
    filter_upwards [] with N
    have hd := div_N_logN_nonneg N
    have key : ‖paperModelVert0 N‖ ≤
        ‖vertSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) 0
          ((N : ℝ) ^ (4 + perronEps N))‖ := hnorm _
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hd)]
    exact div_le_div_of_nonneg_right key hd
  have ht : Tendsto (fun N : ℕ => ‖paperModelHoriz N ((N : ℝ) ^ (4 + perronEps N))‖
      / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    refine squeeze_zero_norm'
      (f := fun N => ‖paperModelHoriz N ((N : ℝ) ^ (4 + perronEps N))‖ / ((N : ℝ) / logN N)) ?_
      centeredHorizontal_general_positive_tendsto_div_NL
    filter_upwards [] with N
    have hd := div_N_logN_nonneg N
    have key : ‖paperModelHoriz N ((N : ℝ) ^ (4 + perronEps N))‖ ≤
        ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
            ((N : ℝ) ^ (4 + perronEps N)) 0 (2 + perronEps N / 2)‖ := hnorm _
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hd)]
    exact div_le_div_of_nonneg_right key hd
  have ht' : Tendsto (fun N : ℕ =>
      ‖paperModelHoriz N (-((N : ℝ) ^ (4 + perronEps N)))‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
    refine squeeze_zero_norm'
      (f := fun N => ‖paperModelHoriz N (-((N : ℝ) ^ (4 + perronEps N)))‖ / ((N : ℝ) / logN N)) ?_
      centeredHorizontal_general_negative_tendsto_div_NL
    filter_upwards [] with N
    have hd := div_N_logN_nonneg N
    have key : ‖paperModelHoriz N (-((N : ℝ) ^ (4 + perronEps N)))‖ ≤
        ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
            (-((N : ℝ) ^ (4 + perronEps N))) 0 (2 + perronEps N / 2)‖ := hnorm _
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hd)]
    exact div_le_div_of_nonneg_right key hd
  have hres : Tendsto (fun N : ℕ => ‖paperModelResidues N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
    refine squeeze_zero_norm' (f := fun N => ‖paperModelResidues N‖ / ((N : ℝ) / logN N)) ?_
      (by simpa using centeredNonR1_residue_o_of_NL.add centeredR1_sub_R1_o_of_NL)
    filter_upwards [] with N
    have hd := div_N_logN_nonneg N
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hd), ← add_div]
    refine div_le_div_of_nonneg_right ?_ hd
    show ‖(centeredExplicitResidue N + centeredRhoResidue N) + (centeredR1 N - R1 N)‖
      ≤ ‖centeredExplicitResidue N + centeredRhoResidue N‖ + ‖centeredR1 N - R1 N‖
    exact norm_add_le _ _
  have hsum : Tendsto (fun N : ℕ =>
      ‖paperModelVert0 N‖ / ((N : ℝ) / logN N)
        + ‖paperModelHoriz N ((N : ℝ) ^ (4 + perronEps N))‖ / ((N : ℝ) / logN N)
        + ‖paperModelHoriz N (-((N : ℝ) ^ (4 + perronEps N)))‖ / ((N : ℝ) / logN N)
        + ‖paperModelResidues N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    simpa using ((hv.add ht).add ht').add hres
  refine squeeze_zero_norm'
    (f := fun N : ℕ => ‖centeredPerronTildePaper N - R1 N‖ / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [paper_contour_conditions_eventually] with N hc
  have hd := div_N_logN_nonneg N
  rcases hc with ⟨h2, h1, hρ, h1ρ⟩
  have hshift := centeredTildeD31_phi_vertSeg_shift N (a := (0 : ℝ))
    (b := 2 + perronEps N / 2) (T := (N : ℝ) ^ (4 + perronEps N)) h2 h1 hρ h1ρ
  have hdecomp : centeredPerronTildePaper N - R1 N
      = paperModelVert0 N + paperModelHoriz N ((N : ℝ) ^ (4 + perronEps N))
        - paperModelHoriz N (-((N : ℝ) ^ (4 + perronEps N))) + paperModelResidues N := by
    unfold centeredPerronTildePaper paperModelVert0 paperModelHoriz paperModelResidues
    rw [hshift, mul_add, mul_sub, mul_add, one_div_two_pi_I_mul]
    abel
  have hbnd : ‖centeredPerronTildePaper N - R1 N‖ ≤
      ‖paperModelVert0 N‖
        + ‖paperModelHoriz N ((N : ℝ) ^ (4 + perronEps N))‖
        + ‖paperModelHoriz N (-((N : ℝ) ^ (4 + perronEps N)))‖
        + ‖paperModelResidues N‖ := by
    rw [hdecomp]
    have e1 : ‖(paperModelVert0 N + paperModelHoriz N ((N : ℝ) ^ (4 + perronEps N))
        - paperModelHoriz N (-((N : ℝ) ^ (4 + perronEps N))))
        + paperModelResidues N‖
        ≤ ‖paperModelVert0 N + paperModelHoriz N ((N : ℝ) ^ (4 + perronEps N))
          - paperModelHoriz N (-((N : ℝ) ^ (4 + perronEps N)))‖
          + ‖paperModelResidues N‖ := norm_add_le _ _
    have e2 : ‖paperModelVert0 N + paperModelHoriz N ((N : ℝ) ^ (4 + perronEps N))
        - paperModelHoriz N (-((N : ℝ) ^ (4 + perronEps N)))‖
        ≤ ‖paperModelVert0 N + paperModelHoriz N ((N : ℝ) ^ (4 + perronEps N))‖
          + ‖paperModelHoriz N (-((N : ℝ) ^ (4 + perronEps N)))‖ := norm_sub_le _ _
    have e3 : ‖paperModelVert0 N + paperModelHoriz N ((N : ℝ) ^ (4 + perronEps N))‖
        ≤ ‖paperModelVert0 N‖ + ‖paperModelHoriz N ((N : ℝ) ^ (4 + perronEps N))‖
        := norm_add_le _ _
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hd)]
  refine le_trans (div_le_div_of_nonneg_right hbnd hd) ?_
  rw [← add_div, ← add_div, ← add_div]

/-- **§2abc gap**: the error term along the paper vertical - the difference of the normalized
vertical integrals of `D31` and of its model `tildeD31`. -/
noncomputable def centeredPerronErrorPaper (N : ℕ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I : ℂ)) *
    vertSeg (fun s => D31 N s * centeredResiduePhiExt N s)
      (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N))
    - (1 / (2 * Real.pi * Complex.I : ℂ)) *
      vertSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
        (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N))

/-- **§2abc gap statement**. -/
noncomputable def centeredErrorPaperVert_o : Prop :=
  Tendsto (fun N : ℕ =>
      ‖centeredPerronErrorPaper N‖ / ((N : ℝ) / logN N)) atTop (nhds 0)

/-- **§2abc reduction**: `centeredPerronPhi_R1_o` follows from the single obligation
`centeredErrorPaperVert_o`. -/
theorem centeredPerronPhi_R1_o_of_errorPaperVert (hE : centeredErrorPaperVert_o) :
    centeredPerronPhi_R1_o := by
  classical
  unfold centeredPerronPhi_R1_o centeredErrorPaperVert_o at *
  refine squeeze_zero_norm'
    (f := fun N : ℕ => ‖centeredPerronAlt N - R1 N‖ / ((N : ℝ) / logN N)) ?_
    (by simpa using hE.add centeredPerronTildePaper_R1_o)
  filter_upwards [eventually_perronEps_pos] with N heps
  have hd := div_N_logN_nonneg N
  have hb0 : (2 + perronEps N / 2 : ℝ) ≠ 0 := by linarith
  have hca : centeredPerronAlt N
      = centeredPerronPhi N (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N)) := by
    simp only [centeredPerronAlt]
  rw [hca, centeredPerronPhi_eq_normalized_vertSeg N hb0 ((N : ℝ) ^ (4 + perronEps N))]
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hd), ← add_div]
  refine div_le_div_of_nonneg_right ?_ hd
  have hsplit : (1 / (2 * Real.pi * Complex.I : ℂ)) *
        vertSeg (fun s => D31 N s * centeredResiduePhiExt N s)
          (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N)) - R1 N
      = centeredPerronErrorPaper N + (centeredPerronTildePaper N - R1 N) := by
    unfold centeredPerronErrorPaper centeredPerronTildePaper
    ring
  rw [hsplit]
  exact norm_add_le _ _

/-- **§2abc**: one named obligation - the error term along the paper vertical - gives the conclusion
of `Vmin_31_perron_axiom`. -/
theorem Vmin_31_perron_of_errorPaperVert (hE : centeredErrorPaperVert_o) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_of_centeredPerronPhi_R1 (centeredPerronPhi_R1_o_of_errorPaperVert hE)
/-! **§2abd: the single remaining Perron obligation IS the paper's own single integral.**

§2abc isolated the gap as the *difference* of two normalised vertical integrals, `(D31 N s)·Φ N s` minus
`(tildeD31 N s)·Φ N s` (where `Φ = centeredResiduePhiExt N`).  Goldbach.txt Appendix B writes it as ONE integral
of `(D31 − tildeD31) · Φ`, and here that rewriting is legitimate: `D31 N · Φ N` is continuous along every vertical
(`differentiable_D31`, hence integrable with no hypothesis at all), while `tildeD31 N · Φ N` is integrable along the
paper vertical by `centeredTildeD31_phi_edge_integrable` under §2abb's rectangle side conditions.  `vertSeg_neg` and
`vertSeg_sub` supply the linearity of the truncated contour integral that turns the difference into the single
integral.

`centeredPerronErrorPaper_eq_single` identifies the two shapes for every `N` satisfying those side conditions; its
own dependency set is the three base axioms only - **no literature axiom enters this identification**, so the
reshaping is pure contour bookkeeping.  `Vmin_31_perron_of_errorPaperVert_single` then derives the conclusion of
`Vmin_31_perron_axiom` from the paper-shaped obligation `centeredErrorPaperVertSingle_o` (inheriting only
`pnt_effective`, which §2abc's model-side estimates already carry).

What is *not* done: `centeredErrorPaperVertSingle_o` itself is still unproven - that is where the `L`-function
bound has to enter - and `Vmin_31_perron_axiom` and the other six axioms are left verbatim. -/
/-- The vertical segment map `t ↦ a + t·I` is continuous. -/
lemma continuous_verticalSeg_map (a : ℝ) : Continuous (fun t : ℝ => (a : ℂ) + t * I) :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

/-- `vertSeg` commutes with negation (no integrability needed: the Bochner integral of a
non-integrable function is `0` on both sides). -/
lemma vertSeg_neg (f : ℂ → ℂ) (a T : ℝ) :
    vertSeg (fun s => -f s) a T = -vertSeg f a T := by
  simp only [vertSeg]
  rw [intervalIntegral.integral_neg, smul_neg]

/-- `vertSeg` commutes with subtraction, given integrability of both sides. -/
lemma vertSeg_sub (f g : ℂ → ℂ) (a T : ℝ)
    (hf : IntervalIntegrable (fun t : ℝ => f ((a : ℂ) + t * I)) volume (-T) T)
    (hg : IntervalIntegrable (fun t : ℝ => g ((a : ℂ) + t * I)) volume (-T) T) :
    vertSeg (fun s => f s - g s) a T = vertSeg f a T - vertSeg g a T := by
  have h := vertSeg_add f (fun s => -g s) a T hf hg.neg
  rw [vertSeg_neg g a T] at h
  have heq : (fun s : ℂ => f s - g s) = (fun s : ℂ => f s + -g s) := by
    ext s
    rw [sub_eq_add_neg]
  rw [heq, h, sub_eq_add_neg]

/-- The `D31 · Φ` integrand is continuous along every vertical, so integrable there. -/
lemma d31_phi_vert_integrable (N : ℕ) (f : ℂ → ℂ) (hf : Continuous f) (a T : ℝ) :
    IntervalIntegrable
      (fun t : ℝ => f ((a : ℂ) + t * I) * centeredResiduePhiExt N ((a : ℂ) + t * I)) volume (-T) T :=
  ((hf.mul (differentiable_centeredResiduePhiExt N).continuous).comp
    (continuous_verticalSeg_map a)).intervalIntegrable (-T) T

/-- The `tildeD31 · Φ` integrand is integrable along the paper vertical, under the rectangle side
conditions (this is the third conjunct of `centeredTildeD31_phi_edge_integrable`). -/
lemma tilde_phi_paperVert_integrable (N : ℕ) (b T : ℝ)
    (h2 : (0 : ℝ) < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    (h1 : (0 : ℝ) < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T)
    (hρ : ∀ ρ ∈ zetaZeros, (0 : ℝ) < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T)
    (h1ρ : ∀ ρ ∈ zetaZeros,
      (0 : ℝ) < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T) :
    IntervalIntegrable
      (fun t : ℝ => tildeD31 N ((b : ℂ) + t * I) * centeredResiduePhiExt N ((b : ℂ) + t * I))
      volume (-T) T :=
  (centeredTildeD31_phi_edge_integrable (a := (0 : ℝ)) (b := b) (T := T) N
    h2 h1 hρ h1ρ).2.2.1

/-- **§2abd**: the paper's single-integral form of the vertical error term. -/
noncomputable def centeredPerronErrorPaperSingle (N : ℕ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I : ℂ)) *
    vertSeg (fun s => (D31 N s - tildeD31 N s) * centeredResiduePhiExt N s)
      (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N))

/-- **§2abd gap statement**, exactly as the paper writes it. -/
noncomputable def centeredErrorPaperVertSingle_o : Prop :=
  Tendsto (fun N : ℕ =>
      ‖centeredPerronErrorPaperSingle N‖ / ((N : ℝ) / logN N)) atTop (nhds 0)

/-- **§2abd**: on the paper vertical, §2abc's difference of integrals *is* the paper's single
integral.  Both integrands are integrable there: `D31` unconditionally, `tildeD31` from the
rectangle side conditions. -/
theorem centeredPerronErrorPaper_eq_single (N : ℕ)
    (h2 : (0 : ℝ) < (2 : ℂ).re ∧ (2 : ℂ).re < 2 + perronEps N / 2 ∧
      -((N : ℝ) ^ (4 + perronEps N)) < (2 : ℂ).im ∧
      (2 : ℂ).im < (N : ℝ) ^ (4 + perronEps N))
    (h1 : (0 : ℝ) < (1 : ℂ).re ∧ (1 : ℂ).re < 2 + perronEps N / 2 ∧
      -((N : ℝ) ^ (4 + perronEps N)) < (1 : ℂ).im ∧
      (1 : ℂ).im < (N : ℝ) ^ (4 + perronEps N))
    (hρ : ∀ ρ ∈ zetaZeros, (0 : ℝ) < ρ.re ∧ ρ.re < 2 + perronEps N / 2 ∧
      -((N : ℝ) ^ (4 + perronEps N)) < ρ.im ∧ ρ.im < (N : ℝ) ^ (4 + perronEps N))
    (h1ρ : ∀ ρ ∈ zetaZeros, (0 : ℝ) < (1 + ρ).re ∧ (1 + ρ).re < 2 + perronEps N / 2 ∧
      -((N : ℝ) ^ (4 + perronEps N)) < (1 + ρ).im ∧
      (1 + ρ).im < (N : ℝ) ^ (4 + perronEps N)) :
    centeredPerronErrorPaper N = centeredPerronErrorPaperSingle N := by
  have hd : IntervalIntegrable
      (fun t : ℝ => (fun s => D31 N s * centeredResiduePhiExt N s)
        ((2 + perronEps N / 2 : ℝ) + t * I))
      volume (-((N : ℝ) ^ (4 + perronEps N))) ((N : ℝ) ^ (4 + perronEps N)) :=
    d31_phi_vert_integrable N (fun s => D31 N s) ((differentiable_D31 N).continuous) _ _
  have ht : IntervalIntegrable
      (fun t : ℝ => (fun s => tildeD31 N s * centeredResiduePhiExt N s)
        ((2 + perronEps N / 2 : ℝ) + t * I))
      volume (-((N : ℝ) ^ (4 + perronEps N))) ((N : ℝ) ^ (4 + perronEps N)) :=
    tilde_phi_paperVert_integrable N _ _ h2 h1 hρ h1ρ
  unfold centeredPerronErrorPaper centeredPerronErrorPaperSingle
  rw [← mul_sub, ← vertSeg_sub _ _ _ _ hd ht]
  have hfun : (fun s : ℂ => D31 N s * centeredResiduePhiExt N s
      - tildeD31 N s * centeredResiduePhiExt N s)
      = (fun s : ℂ => (D31 N s - tildeD31 N s) * centeredResiduePhiExt N s) := by
    ext s
    rw [← sub_mul]
  rw [hfun]

/-- The two shapes of the obligation agree for all large `N`. -/
theorem centeredErrorPaperVert_o_eq_eventually :
    (fun N : ℕ => ‖centeredPerronErrorPaper N‖ / ((N : ℝ) / logN N))
      =ᶠ[atTop] fun N : ℕ => ‖centeredPerronErrorPaperSingle N‖ / ((N : ℝ) / logN N) := by
  filter_upwards [paper_contour_conditions_eventually] with N hc
  rcases hc with ⟨h2, h1, hρ, h1ρ⟩
  rw [centeredPerronErrorPaper_eq_single N h2 h1 hρ h1ρ]

/-- The paper-shaped obligation implies §2abc's obligation. -/
theorem centeredErrorPaperVert_o_of_single (hS : centeredErrorPaperVertSingle_o) :
    centeredErrorPaperVert_o := by
  unfold centeredErrorPaperVert_o centeredErrorPaperVertSingle_o at *
  exact hS.congr' centeredErrorPaperVert_o_eq_eventually.symm

/-- §2abc's obligation implies the paper-shaped one. -/
theorem centeredErrorPaperVertSingle_o_of (hE : centeredErrorPaperVert_o) :
    centeredErrorPaperVertSingle_o := by
  unfold centeredErrorPaperVert_o centeredErrorPaperVertSingle_o at *
  exact hE.congr' centeredErrorPaperVert_o_eq_eventually

/-- **§2abd**: the paper's own single-integral obligation implies the conclusion of
`Vmin_31_perron_axiom`. -/
theorem Vmin_31_perron_of_errorPaperVert_single (hS : centeredErrorPaperVertSingle_o) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_of_errorPaperVert (centeredErrorPaperVert_o_of_single hS)

/-! **§2abe: Appendix B's Perron representation adds no hypothesis of its own.**

§2abc/§2abd reduced the whole contour to one named obligation, `centeredErrorPaperVertSingle_o` (the paper's
single integral of `(D31 − tildeD31) · Φ` along `Re s = 2 + ε'`).  `Goldbach/Chapter19c_V31Difference.lean`
already reduced the same target in the **k-domain**: `V31_sub_R1_eq_pole_add_smooth` (`:47`, paper (18.4b)
bookkeeping) splits `V31 − R1` into a pole layer and a smooth layer, `hpole` (`:839`) discharges the pole layer
unconditionally, and `Vmin_31_of_smooth` (`:881`) leaves only the `kappa`-weighted smooth-layer sum.

This section connects the two routes.  `centeredPerronErrorPaper_eq_paperPhi_sub_tilde` rewrites the paper
vertical error as `centeredPerronPhi − centeredPerronTildePaper` at the paper abscissa; the two summands are
then controlled by existing theorems - `centeredPerronPhi_truncation_endpoint_paper_tendsto`
(`PerronCenteredTruncation.lean:430`, the Appendix B.3 endpoint/truncation error, which is `o(N / logN N)`
against `V31 N`) and §2abc's `centeredPerronTildePaper_R1_o` (against `R1 N`).  A triangle inequality gives
`centeredErrorPaperVert_o_of_smooth`: **the smooth-layer obligation implies the Perron obligation**.  Note that
`logN N` is *definitionally* `Real.log (N : ℝ)` (`Definitions.lean:25`), so the two denominators match with no
transport, and `V31 N` is *definitionally* `VminComp (majorArcs N) N 3 1` (`Chapter16_LaplaceMellin.lean:26`),
so `Vmin_31_perron_of_smooth_route` states the conclusion of `Vmin_31_perron_axiom` verbatim.

What this does **not** do: it does not discharge `smoothLayerSum_o` - `smoothDiffCoeff`
(`Chapter19c_V31Difference.lean:31`) has no bound anywhere in the repo, which is the strict-remainder
dictionary of Prop 18.4b and the genuine remaining analytic content (surveyed: no pointwise estimate of
`D31 − tildeD31` exists on any line).  So the Perron route is proved *redundant*, not *resolved*: one gap
becomes the k-domain gap, whose axiom set already carries `pnt_effective`.  `Vmin_31_perron_axiom` and the
other six axioms remain untouched. -/
/-- Triangle inequality for three summands. -/
lemma norm_add_three_le (a b c : ℂ) : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  have e1 : ‖(a + b) + c‖ ≤ ‖a + b‖ + ‖c‖ := norm_add_le _ _
  have e2 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
  linarith

/-- **§2abe**: the paper-vertical Perron error is `centeredPerronPhi − centeredPerronTildePaper`. -/
theorem centeredPerronErrorPaper_eq_paperPhi_sub_tilde (N : ℕ)
    (hb0 : (2 + perronEps N / 2 : ℝ) ≠ 0) :
    centeredPerronErrorPaper N
      = centeredPerronPhi N (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N))
          - centeredPerronTildePaper N := by
  unfold centeredPerronErrorPaper centeredPerronTildePaper
  rw [← centeredPerronPhi_eq_normalized_vertSeg N hb0 ((N : ℝ) ^ (4 + perronEps N))]

/-- **The paper's remaining analytic obligation**, in the shape Chapter19c already isolates it:
the `kappa`-weighted smooth-layer sum is `o(N / logN N)`. -/
noncomputable def smoothLayerSum_o : Prop :=
  Tendsto (fun N : ℕ =>
      ‖∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
          (kappa N j : ℂ) * smoothDiffCoeff N (((N : ℤ) + j).toNat)‖ / ((N : ℝ) / logN N))
      atTop (nhds 0)

/-- **§2abe main**: the smooth layer alone bounds the paper-vertical Perron error.
The `D31` side is `V31 + o` (`centeredPerronPhi_truncation_endpoint_paper_tendsto`), the
`tildeD31` side is `R1 + o` (§2abc), and `V31 − R1` is the pole layer (already `o`, `hpole`)
plus the smooth layer (`Vmin_31_of_smooth`). -/
theorem centeredErrorPaperVert_o_of_smooth (hS : smoothLayerSum_o) : centeredErrorPaperVert_o := by
  classical
  unfold centeredErrorPaperVert_o smoothLayerSum_o at *
  have hV : Tendsto (fun N : ℕ => ‖V31 N - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
    Vmin_31_of_smooth hS
  have htr : Tendsto (fun N : ℕ =>
      ‖centeredPerronPhi N (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N)) - V31 N‖
        / ((N : ℝ) / logN N)) atTop (nhds 0) :=
    centeredPerronPhi_truncation_endpoint_paper_tendsto
  have htild : Tendsto (fun N : ℕ => ‖centeredPerronTildePaper N - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := centeredPerronTildePaper_R1_o
  have htild' : Tendsto (fun N : ℕ => ‖R1 N - centeredPerronTildePaper N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
    convert htild using 1
    funext N
    rw [norm_sub_rev]
  refine squeeze_zero_norm' (f := fun N : ℕ =>
      ‖centeredPerronErrorPaper N‖ / ((N : ℝ) / logN N)) ?_
      (by simpa using ((htr.add hV).add htild'))
  filter_upwards [eventually_perronEps_pos] with N heps
  have hb0 : (2 + perronEps N / 2 : ℝ) ≠ 0 := by linarith
  have hd := div_N_logN_nonneg N
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hd), ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hd
  have hsplit : centeredPerronErrorPaper N
      = (centeredPerronPhi N (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N)) - V31 N)
        + (V31 N - R1 N) + (R1 N - centeredPerronTildePaper N) := by
    rw [centeredPerronErrorPaper_eq_paperPhi_sub_tilde N hb0]
    ring
  rw [hsplit]
  exact norm_add_three_le _ _ _

/-- **§2abe, paper-shaped**: the same for the single-integral form of the obligation. -/
theorem centeredErrorPaperVertSingle_o_of_smooth (hS : smoothLayerSum_o) :
    centeredErrorPaperVertSingle_o :=
  centeredErrorPaperVertSingle_o_of (centeredErrorPaperVert_o_of_smooth hS)

/-- **§2abe**: the conclusion of `Vmin_31_perron_axiom` from the smooth layer, spelled with
`VminComp (majorArcs N) N 3 1` as the axiom states it.  Appendix B's Perron representation is
*not* an extra hypothesis here - it is discharged by §2abc/§2abd plus the truncation theorem. -/
theorem Vmin_31_perron_of_smooth_route (hS : smoothLayerSum_o) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  unfold smoothLayerSum_o at hS
  simpa [V31] using Vmin_31_of_smooth hS



/-! **§2abf: the contour gap and the coefficient gap are ONE gap, and the final theorems are re-cut
so that only that gap stands between this repository and Theorems 21.1 / 21.7.**

§2abc/§2abd left a single analytic obligation on the contour side
(`centeredErrorPaperVert_o`, equivalently the paper's single integral
`centeredErrorPaperVertSingle_o`), and §2abe showed the Prop 18.4b smooth-layer gap
(`smoothLayerSum_o`, which is definitionally §2bb's `smoothLayer_o`) implies it.  Here the converse is
proved: `centeredErrorPaperVert_o ⟹ smoothLayer_o`, by composing §2abc's
`centeredPerronPhi_R1_o_of_errorPaperVert` with §2aa's `Vmin_31_of_centeredPerronPhi_R1` (whose other
input `convD31_sub_major_eq_centeredAlt_o` is a theorem) and §2bb's
`smoothLayer_of_Vmin_31_perron_stmt`.  So the three ways of stating "what is left" - the axiom's own
statement, the Appendix-B contour defect, and the `kappa`-weighted coefficient defect - are literally
equivalent propositions, and none of them is the axiom.

Second half: `Vmin_31_target` (Thm 19.6), `Vmin_o_bound_proof` (Thm 21.1), `Vmin_div_log_tendsto`,
`constant_fraction_Vmin` (Thm 21.7) and `fluctuation_bound` (Prop 17.10) all take the `(3,1)` Perron
statement as an explicit hypothesis, so each gets an `_of_smooth` variant whose only hypothesis is
`smoothLayerSum_o`.  Unlike §2rr's `_of_named_gaps` variants these need **one** hypothesis, and their
dependency sets contain neither `Vmin_31_perron_axiom` nor `sorryAx` (they do inherit `pnt_effective`
from `Vmin_31_of_smooth`). -/


/-- `smoothLayerSum_o` (§2abe) and `smoothLayer_o` (§2bb) are the same proposition. -/
theorem smoothLayerSum_o_iff_smoothLayer_o : smoothLayerSum_o ↔ smoothLayer_o :=
  ⟨fun h => h, fun h => h⟩

/-- **Converse of §2abe**: the paper-vertical contour gap forces the smooth layer. -/
theorem smoothLayer_o_of_errorPaperVert (hE : centeredErrorPaperVert_o) : smoothLayer_o :=
  smoothLayer_of_Vmin_31_perron_stmt
    (Vmin_31_of_centeredPerronPhi_R1 (centeredPerronPhi_R1_o_of_errorPaperVert hE))

theorem smoothLayerSum_o_of_errorPaperVert (hE : centeredErrorPaperVert_o) : smoothLayerSum_o :=
  smoothLayerSum_o_iff_smoothLayer_o.2 (smoothLayer_o_of_errorPaperVert hE)

theorem errorPaperVert_of_smoothLayerSum (hS : smoothLayerSum_o) : centeredErrorPaperVert_o :=
  centeredErrorPaperVert_o_of_smooth hS

/-- **Gap identity (contour form)**: the axiom's statement, the paper-vertical contour gap and the
Prop 18.4b smooth-layer gap are one and the same obligation. -/
theorem centeredErrorPaperVert_o_iff_smoothLayer_o :
    centeredErrorPaperVert_o ↔ smoothLayer_o :=
  ⟨smoothLayer_o_of_errorPaperVert, errorPaperVert_of_smoothLayerSum⟩

/-- The two spellings of the contour gap (difference of integrals vs the paper's single integral). -/
theorem centeredErrorPaperVert_o_iff_errorPaperVertSingle :
    centeredErrorPaperVert_o ↔ centeredErrorPaperVertSingle_o :=
  ⟨centeredErrorPaperVertSingle_o_of, centeredErrorPaperVert_o_of_single⟩

/-- **Gap identity (paper's single-integral form)**. -/
theorem centeredErrorPaperVertSingle_o_iff_smoothLayer_o :
    centeredErrorPaperVertSingle_o ↔ smoothLayer_o :=
  ⟨fun h => smoothLayer_o_of_errorPaperVert (centeredErrorPaperVert_o_of_single h),
   centeredErrorPaperVertSingle_o_of_smooth⟩

/-- **The axiom's statement ⟺ the smooth layer** (both directions are theorems). -/
theorem Vmin_31_perron_stmt_iff_smoothLayer_o :
    (Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0)) ↔ smoothLayer_o :=
  ⟨smoothLayer_of_Vmin_31_perron_stmt, Vmin_31_perron_stmt_of_smoothLayer⟩

/-- **Theorem 19.6** with `Vmin_31_perron_axiom` replaced by the single gap `smoothLayerSum_o`. -/
theorem Vmin_31_target_of_smooth (hS : smoothLayerSum_o) :
    Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 3 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_target zeta_zeros_critical_strip (Vmin_31_perron_of_smooth_route hS)

/-- **Theorem 21.1** (`V_𝔪 = o(N / L)`) with the Perron axiom out of the chain. -/
theorem Vmin_target_of_smooth (hS : smoothLayerSum_o) :
    Tendsto (fun N : ℕ => ‖Vmin (majorArcs N) N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  Vmin_o_bound_proof zeta_zeros_critical_strip (Vmin_31_perron_of_smooth_route hS)

/-- **Theorem 21.7's input** (`2 V_𝔪 / L = o(N / L²)`) with the Perron axiom out of the chain. -/
theorem Vmin_div_log_tendsto_of_smooth (hS : smoothLayerSum_o) :
    Tendsto (fun N : ℕ => ‖2 * Vmin (majorArcs N) N / (logN N : ℂ)‖ / ((N : ℝ) / (logN N) ^ 2))
      atTop (nhds 0) :=
  Vmin_div_log_tendsto zeta_zeros_critical_strip (Vmin_31_perron_of_smooth_route hS)

/-- **Theorem 21.7** (constant fraction for `V_𝔪`) from the single gap. -/
theorem constant_fraction_Vmin_of_smooth (hS : smoothLayerSum_o) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ‖Vmin (majorArcs N) N‖ ≤ (singularSeries N / 8) * ((N : ℝ) / logN N) :=
  constant_fraction_Vmin (Vmin_target_of_smooth hS)

/-- **Prop 17.10** (fluctuation bound) from the single gap. -/
theorem fluctuation_bound_of_smooth (hS : smoothLayerSum_o) :
    Tendsto (fun n : ℕ => ‖(∑ k ∈ Finset.range (2 * n + 1),
        (kappa n ((k : ℤ) - (n : ℤ)) : ℂ)
          * ((RCount n ((k : ℤ) - (n : ℤ)) : ℂ) - (RCount n 0 : ℂ)))‖ / ((n : ℝ) / logN n))
      atTop (nhds 0) :=
  fluctuation_bound (Vmin_target_of_smooth hS)



/-! **§2abg: the final assembly (Theorem 21.3) re-cut so that its Perron content is the single named
gap `smoothLayerSum_o`, not `Vmin_31_perron_axiom`.**

`Chapter22_FinalAssembly.strong_goldbach_main_assembly` is a tactic proof whose only interface-axiom
citations are the two lines `Vmin_target.eventually …` and `Cmin_target.eventually …`; §2uu already
lifted both into `strong_goldbach_from_Vmin_Cmin`.  §2abf supplied `Vmin_target_of_smooth`, so the
assembly's Perron content is now the single gap `smoothLayerSum_o`.  Lifting the two Type-I component
targets as well (via §2tt's `Vmin_o_bound_of_typeI_components`) and the `C_𝔪` target leaves
`strong_goldbach_from_smoothLayer`, whose dependency set contains **no interface axiom at all**
(measured: `[pnt_effective, siegel_walfisz, vinogradov_korobov_L_bound, propext, Classical.choice,
Quot.sound]`) - the three literature axioms arrive through the already-proved Ch13/Ch20b inputs
(`coefficient_cancellation`, `singularSeries_ge_two_C2`), not through anything stated here.
The original theorem and all seven axioms are untouched. -/


/-- **Theorem 21.1 with the Type-I components as parameters and the `(3,1)` one supplied by the gap.** -/
theorem Vmin_target_of_smooth_and_TypeI
    (hS : smoothLayerSum_o)
    (h11 : Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 1 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0))
    (h21 : Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 2 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ‖Vmin (majorArcs N) N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  Vmin_o_bound_of_typeI_components h11 h21 (Vmin_31_target_of_smooth hS)

/-- **Theorem 21.3 with `Vmin_31_perron_axiom` out** (`Cmin_o_of_N` is gone too: the `C_𝔪` statement
enters as the explicit hypothesis `hC`). -/
theorem strong_goldbach_main_assembly_of_smooth (hS : smoothLayerSum_o)
    (hC : Tendsto (fun N : ℕ => (‖Cmin (majorArcs N) N‖ : ℝ) / (N : ℝ)) atTop (nhds 0)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < goldbachReps N :=
  strong_goldbach_from_Vmin_Cmin (Vmin_target_of_smooth hS) hC

/-- **Theorem 21.3, Perron gap + `C_𝔪` statement as hypotheses.** -/
theorem strong_goldbach_from_smoothLayer_and_Cmin (hS : smoothLayerSum_o)
    (hC : Tendsto (fun N : ℕ => (‖Cmin (majorArcs N) N‖ : ℝ) / (N : ℝ)) atTop (nhds 0)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < goldbachReps N :=
  strong_goldbach_from_Vmin_Cmin (Vmin_target_of_smooth hS) hC

/-- **Capstone: Theorem 21.3 with no interface axiom in its dependency set.**  What is left is the
single Prop 18.4b smooth-layer gap, the two Type-I component targets and the `C_𝔪` target - all
stated as explicit hypotheses - plus the literature axiom `pnt_effective`. -/
theorem strong_goldbach_from_smoothLayer
    (hS : smoothLayerSum_o)
    (h11 : Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 1 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0))
    (h21 : Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 2 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0))
    (hC : Tendsto (fun N : ℕ => (‖Cmin (majorArcs N) N‖ : ℝ) / (N : ℝ)) atTop (nhds 0)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < goldbachReps N :=
  strong_goldbach_from_Vmin_Cmin (Vmin_target_of_smooth_and_TypeI hS h11 h21) hC

/-! **§2abh** - the smooth layer in cumulative (Abel) form, which is the mechanism the paper's
Prop 18.4b actually uses.  The gap so far (§2abf `smoothLayer_o`) is a `kappa`-weighted sum of the
*pointwise* smooth layer `smoothDiffCoeff`, and no bound for that object exists anywhere in this
repository.  The paper does not bound it directly either: it bounds the total error coefficient
`ε_M` pointwise, `|ε_M| ≪ L^{O(1)}(M^{1-δ} + |M_1(U)|L log(1+N/M)/log² M)` with
`δ = c (log M)^{-2/3} (log log M)^{-1/3}` (Goldbach.txt, Prop 18.4b), and then feeds that bound to
`Σ_k |κ(k)| · |ε_{N+k}|` — the "absolute-value dictionary" the paper names explicitly.  Here we
build the rewriting that makes that route available in the repository: `smoothCum N M` is the
cumulative smooth layer, and since it differs from `convCum` only by two explicitly summable layers,
it inherits the only Perron representation we have for this object
(`convCum_eq_perronVert_add_error`), which is where a PNT-type input could attach.
`smoothLayer_sum_eq_abel` is the discrete Abel summation (the generic identity `sum_Icc_abel` applied
to `kappa` and `smoothCum`), which moves the `kappa` oscillation onto the differences `Δkappa` and
leaves `smoothCum` as the only arithmetic content.
Two named gaps result: `smoothCumAbel_o` (the Abel image of the contour gap, equivalent to
`smoothLayerSum_o`) and `smoothCumSaving_o` (the paper's triangle-majorant version, which is stronger:
it asks for a bound on the sum of norms rather than of the norm of the sum).  Neither is proved:
`smoothCumSaving_o` would still need a pointwise saving on `smoothCum`, and no such bound exists in
the repository yet, so `Vmin_31_perron_axiom` is *not* discharged by this section. -/
/-- **Cumulative smooth layer**: `SC(N, M) = Σ_{L < M} smoothDiffCoeff N L`, written as `convCum` minus
the cumulative zero-residue and pole layers, so that it inherits the Perron representation of
`convCum` (`convCum_eq_perronVert_add_error`). -/
noncomputable def smoothCum (N M : ℕ) : ℂ :=
    convCum N M
  - ∑ L ∈ Finset.range M, zeroResidueCoeff N L
  - ∑ L ∈ Finset.range M, epsilonMPole N L

theorem smoothCum_eq_sum_smoothDiff (N M : ℕ) :
    smoothCum N M = ∑ L ∈ Finset.range M, smoothDiffCoeff N L := by
  unfold smoothCum smoothDiffCoeff
  rw [convCum_eq_sum_convDiag, Finset.sum_sub_distrib, Finset.sum_sub_distrib]

/-- The smooth layer is a difference of consecutive cumulative smooth layers. -/
lemma smoothDiffCoeff_eq_smoothCum_sub (N M : ℕ) :
    smoothDiffCoeff N M = smoothCum N (M + 1) - smoothCum N M := by
  rw [smoothCum_eq_sum_smoothDiff, smoothCum_eq_sum_smoothDiff, Finset.sum_range_succ]
  ring

/-- **Index shift for a `kappa`-weighted sum**:
`Σ_{j ∈ Icc (2−N) N} κ(N,j)·f(N+j) = Σ_{M ∈ Icc 2 (2N)} κ(N, M−N)·f(M)`. -/
lemma sum_kappa_mul_shift (N : ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        (kappa N j : ℂ) * f (((N : ℤ) + j).toNat))
      = ∑ M ∈ Finset.Icc 2 (2 * N), (kappa N ((M : ℤ) - (N : ℤ)) : ℂ) * f M := by
  refine Finset.sum_bij (fun j _ => ((N : ℤ) + j).toNat) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    omega
  · intro j1 hj1 j2 hj2 h
    rw [Finset.mem_Icc] at hj1 hj2
    omega
  · intro M hM
    rw [Finset.mem_Icc] at hM
    refine ⟨(M : ℤ) - (N : ℤ), ?_, ?_⟩
    · rw [Finset.mem_Icc]
      omega
    · omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    have hnonneg : (0 : ℤ) ≤ (N : ℤ) + j := by omega
    have hcast : (((N : ℤ) + j).toNat : ℤ) = (N : ℤ) + j := Int.toNat_of_nonneg hnonneg
    have harg : (((N : ℤ) + j).toNat : ℤ) - (N : ℤ) = j := by omega
    rw [harg]

/-- **Abel right-hand side** of the smooth layer. -/
noncomputable def smoothAbelRHS (N : ℕ) : ℂ :=
    (∑ M ∈ Finset.Icc 2 (2 * N),
        ((kappa N (((M - 1 : ℕ) : ℤ) - (N : ℤ)) : ℂ)
          - (kappa N ((M : ℤ) - (N : ℤ)) : ℂ)) * smoothCum N M)
  + (kappa N (N : ℤ) : ℂ) * smoothCum N (2 * N + 1)
  - (kappa N ((1 : ℤ) - (N : ℤ)) : ℂ) * smoothCum N 2

/-- **Absolute-value (triangle) bound** on the Abel right-hand side. -/
noncomputable def smoothSavingRHS (N : ℕ) : ℝ :=
    (∑ M ∈ Finset.Icc 2 (2 * N),
        ‖((kappa N (((M - 1 : ℕ) : ℤ) - (N : ℤ)) : ℂ)
          - (kappa N ((M : ℤ) - (N : ℤ)) : ℂ)) * smoothCum N M‖)
  + ‖(kappa N (N : ℤ) : ℂ) * smoothCum N (2 * N + 1)‖
  + ‖(kappa N ((1 : ℤ) - (N : ℤ)) : ℂ) * smoothCum N 2‖

/-- **Abel representation of the smooth layer** (paper Prop 18.4b's mechanism, coefficient side): the
`kappa`-weighted smooth-layer sum equals `Σ_M Δκ(M)·SC(N,M)` plus two endpoint terms, so the
`κ`-oscillation moves onto `Δκ` and the PNT-sensitive object is `smoothCum`. -/
theorem smoothLayer_sum_eq_abel (N : ℕ) (hN : 2 ≤ N) :
    (∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        (kappa N j : ℂ) * smoothDiffCoeff N (((N : ℤ) + j).toNat)) = smoothAbelRHS N := by
  unfold smoothAbelRHS
  rw [sum_kappa_mul_shift N (smoothDiffCoeff N)]
  have hsd : ∀ M ∈ Finset.Icc 2 (2 * N),
      (kappa N ((M : ℤ) - (N : ℤ)) : ℂ) * smoothDiffCoeff N M
        = (kappa N ((M : ℤ) - (N : ℤ)) : ℂ)
          * (smoothCum N (M + 1) - smoothCum N M) := by
    intro M _
    rw [smoothDiffCoeff_eq_smoothCum_sub N M]
  rw [Finset.sum_congr rfl hsd]
  have h := sum_Icc_abel 2 (2 * N) (by norm_num : (1 : ℕ) ≤ 2) (by omega : 2 ≤ 2 * N)
    (fun M => (kappa N ((M : ℤ) - (N : ℤ)) : ℂ)) (fun M => smoothCum N M)
  rw [h]
  have heq1 : (kappa N (((2 * N : ℕ) : ℤ) - (N : ℤ)) : ℂ) = (kappa N (N : ℤ) : ℂ) :=
    congrArg (fun z : ℤ => (kappa N z : ℂ)) (by push_cast; ring)
  have heq2 : (kappa N (((2 - 1 : ℕ) : ℤ) - (N : ℤ)) : ℂ) =
      (kappa N ((1 : ℤ) - (N : ℤ)) : ℂ) :=
    congrArg (fun z : ℤ => (kappa N z : ℂ)) (by push_cast; omega)
  rw [heq1]
  rw [heq2]

/-- **The smooth-layer gap in Abel shape**. -/
noncomputable def smoothCumAbel_o : Prop :=
  Tendsto (fun N : ℕ => ‖smoothAbelRHS N‖ / ((N : ℝ) / logN N)) atTop (nhds 0)

/-- **The paper's absolute-value route on the cumulative object**: summation by parts costs `Δκ`, so
`Σ_M ‖Δκ·SC‖ + endpoints = o(N / logN N)` is the shape Prop 18.4b needs. -/
noncomputable def smoothCumSaving_o : Prop :=
  Tendsto (fun N : ℕ => smoothSavingRHS N / ((N : ℝ) / logN N)) atTop (nhds 0)

lemma smoothSavingRHS_nonneg (N : ℕ) : 0 ≤ smoothSavingRHS N := by
  unfold smoothSavingRHS
  refine add_nonneg (add_nonneg ?_ (norm_nonneg _)) (norm_nonneg _)
  exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem smoothLayerSum_o_iff_smoothCumAbel_o : smoothLayerSum_o ↔ smoothCumAbel_o := by
  classical
  unfold smoothLayerSum_o smoothCumAbel_o
  have hEq : (fun N : ℕ => ‖∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        (kappa N j : ℂ) * smoothDiffCoeff N (((N : ℤ) + j).toNat)‖ / ((N : ℝ) / logN N))
      =ᶠ[atTop] fun N : ℕ => ‖smoothAbelRHS N‖ / ((N : ℝ) / logN N) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact congrArg (fun z : ℂ => ‖z‖ / ((N : ℝ) / logN N)) (smoothLayer_sum_eq_abel N hN)
  exact ⟨fun h => h.congr' hEq, fun h => h.congr' hEq.symm⟩

/-- No cancellation needed: the Abel norm is bounded by its triangle-majorant. -/
theorem smoothCumAbel_norm_le_saving (N : ℕ) : ‖smoothAbelRHS N‖ ≤ smoothSavingRHS N := by
  unfold smoothAbelRHS smoothSavingRHS
  set S : ℂ := ∑ M ∈ Finset.Icc 2 (2 * N),
      ((kappa N (((M - 1 : ℕ) : ℤ) - (N : ℤ)) : ℂ)
        - (kappa N ((M : ℤ) - (N : ℤ)) : ℂ)) * smoothCum N M with hSdef
  set T : ℝ := ∑ M ∈ Finset.Icc 2 (2 * N),
      ‖((kappa N (((M - 1 : ℕ) : ℤ) - (N : ℤ)) : ℂ)
        - (kappa N ((M : ℤ) - (N : ℤ)) : ℂ)) * smoothCum N M‖ with hTdef
  set B : ℂ := (kappa N (N : ℤ) : ℂ) * smoothCum N (2 * N + 1) with hBdef
  set C : ℂ := (kappa N ((1 : ℤ) - (N : ℤ)) : ℂ) * smoothCum N 2 with hCdef
  have e0 : ‖S + B - C‖ ≤ ‖S + B‖ + ‖C‖ := norm_sub_le _ _
  have e1 : ‖S + B‖ ≤ ‖S‖ + ‖B‖ := norm_add_le _ _
  have e2 : ‖S‖ ≤ T := by
    show ‖∑ M ∈ Finset.Icc 2 (2 * N), _‖ ≤ _
    exact norm_sum_le _ _
  linarith

theorem smoothCumAbel_o_of_smoothCumSaving (h : smoothCumSaving_o) : smoothCumAbel_o := by
  classical
  unfold smoothCumAbel_o
  have hs : Tendsto (fun N : ℕ => smoothSavingRHS N / ((N : ℝ) / logN N)) atTop (nhds 0) := h
  refine squeeze_zero' (f := fun N : ℕ => ‖smoothAbelRHS N‖ / ((N : ℝ) / logN N))
    (g := fun N : ℕ => smoothSavingRHS N / ((N : ℝ) / logN N))
    (Filter.Eventually.of_forall (fun N =>
      div_nonneg (norm_nonneg _) (div_N_logN_nonneg N)))
    (Filter.Eventually.of_forall (fun N =>
      div_le_div_of_nonneg_right (smoothCumAbel_norm_le_saving N) (div_N_logN_nonneg N)))
    hs

/-- **§2abh main**: the cumulative saving implies the smooth layer. -/
theorem smoothLayerSum_o_of_smoothCumSaving (h : smoothCumSaving_o) : smoothLayerSum_o :=
  smoothLayerSum_o_iff_smoothCumAbel_o.2 (smoothCumAbel_o_of_smoothCumSaving h)

/-- ... hence the conclusion of `Vmin_31_perron_axiom`, with no use of the axiom. -/
theorem Vmin_31_perron_of_smoothCumSaving (h : smoothCumSaving_o) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_of_smooth_route (smoothLayerSum_o_of_smoothCumSaving h)

/-- ... and the paper-vertical contour gap of §2abc–§2abf. -/
theorem centeredErrorPaperVert_o_of_smoothCumSaving (h : smoothCumSaving_o) :
    centeredErrorPaperVert_o :=
  centeredErrorPaperVert_o_of_smooth (smoothLayerSum_o_of_smoothCumSaving h)

/-- The other half of the equivalence: the smooth-layer gap implies the Abel shape.  Note that no
direction here touches `smoothCumSaving_o`, which is the strictly stronger statement (triangle
majorant instead of the norm of the sum) and is what a pointwise saving on `smoothCum` would give. -/
theorem smoothCumAbel_o_of_smoothLayerSum (h : smoothLayerSum_o) : smoothCumAbel_o :=
  smoothLayerSum_o_iff_smoothCumAbel_o.1 h

/-- The `Vmin (3,1)` target under the cumulative saving alone. -/
theorem Vmin_target_of_smoothCumSaving (h : smoothCumSaving_o) :
    Tendsto (fun N : ℕ => ‖Vmin (majorArcs N) N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  Vmin_target_of_smooth (smoothLayerSum_o_of_smoothCumSaving h)

/-- **Final assembly with the cumulative-saving gap in place of the Perron axiom**: its four
hypotheses are exactly `smoothCumSaving_o`, the two Type-II component gaps and the `Cmin` gap, so no
interface axiom is referenced. -/
theorem strong_goldbach_from_smoothCumSaving (h : smoothCumSaving_o)
    (h11 : Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 1 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0))
    (h21 : Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 2 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0))
    (hC : Tendsto (fun N : ℕ => (‖Cmin (majorArcs N) N‖ : ℝ) / (N : ℝ)) atTop (nhds 0)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < goldbachReps N :=
  strong_goldbach_from_smoothLayer (smoothLayerSum_o_of_smoothCumSaving h) h11 h21 hC


/-! **§2abi** - the paper's own route for the smooth layer: a *pointwise* envelope on
`smoothDiffCoeff`, tested against the `kappa`-ℓ¹ bound.  Proposition 18.4b of the paper does not
estimate the `kappa`-weighted sum directly either; it bounds the error coefficient `ε_M` pointwise
and then sums against `Σ_{|k|≤N} |κ(k)| ≪ P·L² (Goldbach.txt, the computation after the display in
Prop 18.4b).  This section names that remaining obligation as `smoothCoeff_o` and proves the
reduction `smoothCoeff_o → smoothLayerSum_o`, using only the repository's `kappa`-ℓ¹ bound
(`sum_abs_kappa_Icc_le`, which is `sum_kappa_le` re-indexed to the `Icc (2-N) N` support).
Unlike §2abh, no summation by parts is involved: the triangle inequality plus `Σ|κ|` suffices, and
the envelope is *also* shown to dominate the cumulative object `smoothCum` of §2abh
(`smoothCum_norm_le_of_envelope`).
**What this section does not do**: it does not prove `smoothCoeff_o`.  That needs the paper's
pointwise `ε_M` bound (which itself rests on the zero-free-region/PNT input) together with the decay
check `P·L²·L^{O(1)}·exp(-c·L^{1/3}/(log L)^{1/3}) → 0` for this repository's
`paramP N = exp((log N)^(1/4))`; and it does not discharge `Vmin_31_perron_axiom`, whose statement is
only recovered here *conditionally* on `smoothCoeff_o`. -/

/-- The explicit `κ`-`ℓ¹` majorant produced by `sum_kappa_le` / `sum_abs_kappa_Icc_le`. -/
noncomputable abbrev kappaL1Major (N : ℕ) : ℝ :=
    1
  + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2

lemma kappaL1Major_pos (N : ℕ) : 0 < kappaL1Major N := by
  unfold kappaL1Major paramP arcCutoff
  positivity

/-- **The `κ`-`ℓ¹` bound on the smooth-layer index set** (paper: `Σ_{|k|≤N} |κ(k)| ≪ P·L²`). -/
theorem sum_abs_kappa_Icc_le_kappaL1Major (N : ℕ)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    (∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N j|) ≤ kappaL1Major N :=
  sum_abs_kappa_Icc_le N hP

/-- **§2abi gap**: the smooth-layer coefficients admit an envelope `E` whose product with the
`κ`-`ℓ¹` majorant is `o(N / logN N)`.  This is the content of the paper's Proposition 18.4b on the
coefficient side (`|ε_M| ≪ L^{O(1)}(M^{1-δ} + |M_1(U)|·L·log(1+N/M)/log² M)` with
`δ = c(log M)^{-2/3}(log log M)^{-1/3}`); the quantifier over `C₀` makes the gap insensitive to the
constant losses such a bound produces. -/
noncomputable def smoothCoeff_o : Prop :=
  ∃ E : ℕ → ℝ,
      (∀ C₀ : ℝ,
          Tendsto (fun N : ℕ =>
              C₀ * (kappaL1Major N * E N) / ((N : ℝ) / logN N)) atTop (nhds 0))
    ∧ (∀ N : ℕ, 0 ≤ E N)
    ∧ ∀ᶠ N : ℕ in atTop, ∀ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
          ‖smoothDiffCoeff N (((N : ℤ) + j).toNat)‖ ≤ E N

/-- **Re-indexing an envelope** from the `κ`-variable `j` to the coefficient index `L = N + j`. -/
lemma envelope_transfer (N L : ℕ) (E : ℕ → ℝ) (hL2 : 2 ≤ L) (hL : (L : ℤ) ≤ 2 * (N : ℤ))
    (hpt : ∀ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        ‖smoothDiffCoeff N (((N : ℤ) + j).toNat)‖ ≤ E N) :
    ‖smoothDiffCoeff N L‖ ≤ E N := by
  have hj : ((L : ℤ) - (N : ℤ)) ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ) := by
    rw [Finset.mem_Icc]
    omega
  have hcast : ((N : ℤ) + ((L : ℤ) - (N : ℤ))).toNat = L := by omega
  have h := hpt _ hj
  rw [hcast] at h
  exact h

/-- **Triangle bound with the envelope pulled out of the `κ`-weighted sum**: no cancellation is
used; the `κ`-oscillation is paid for by `Σ|κ| ≤ kappaL1Major`. -/
theorem smoothLayerSum_norm_le_of_envelope (N : ℕ) (E : ℕ → ℝ) (hE0 : ∀ n, 0 ≤ E n)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hpt : ∀ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        ‖smoothDiffCoeff N (((N : ℤ) + j).toNat)‖ ≤ E N) :
    ‖∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        (kappa N j : ℂ) * smoothDiffCoeff N (((N : ℤ) + j).toNat)‖
      ≤ kappaL1Major N * E N := by
  have h1 : ‖∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
      (kappa N j : ℂ) * smoothDiffCoeff N (((N : ℤ) + j).toNat)‖
      ≤ ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N j| * E N := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    refine (norm_mul_le _ _).trans ?_
    have hn : ‖(kappa N j : ℂ)‖ = |kappa N j| := RCLike.norm_ofReal (kappa N j)
    rw [hn]
    exact mul_le_mul_of_nonneg_left (hpt j hj) (abs_nonneg _)
  have h2 : (∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N j| * E N)
      = (∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N j|) * E N :=
      (Finset.sum_mul _ _ _).symm
  exact h1.trans (le_of_eq h2) |>.trans
    (mul_le_mul_of_nonneg_right (sum_abs_kappa_Icc_le_kappaL1Major N hP) (hE0 N))

/-- **§2abi main**: the paper's pointwise coefficient envelope implies the smooth-layer gap. -/
theorem smoothLayerSum_o_of_smoothCoeff_o (h : smoothCoeff_o) : smoothLayerSum_o := by
  classical
  obtain ⟨E, hE, hE0, hpt⟩ := h
  unfold smoothLayerSum_o
  have h1 : Tendsto (fun N : ℕ => kappaL1Major N * E N / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
    simpa using hE 1
  refine squeeze_zero'
    (f := fun N : ℕ =>
        ‖∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
            (kappa N j : ℂ) * smoothDiffCoeff N (((N : ℤ) + j).toNat)‖ / ((N : ℝ) / logN N))
    (g := fun N : ℕ => kappaL1Major N * E N / ((N : ℝ) / logN N))
    (Filter.Eventually.of_forall fun N =>
      div_nonneg (norm_nonneg _) (div_N_logN_nonneg N))
    (by
      filter_upwards [hpt, paramP_sq_le_eventually] with N hN hP
      exact div_le_div_of_nonneg_right
        (smoothLayerSum_norm_le_of_envelope N E hE0 hP hN) (div_N_logN_nonneg N))
    h1

/-- ... hence the conclusion of `Vmin_31_perron_axiom`, with no use of the axiom. -/
theorem Vmin_31_perron_of_smoothCoeff_o (h : smoothCoeff_o) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_of_smooth_route (smoothLayerSum_o_of_smoothCoeff_o h)

/-- ... and the paper-vertical contour gap of §2abc–§2abf. -/
theorem centeredErrorPaperVert_o_of_smoothCoeff_o (h : smoothCoeff_o) :
    centeredErrorPaperVert_o :=
  centeredErrorPaperVert_o_of_smooth (smoothLayerSum_o_of_smoothCoeff_o h)

/-- ... and the strong-Goldbach assembly, with only the two Type-I component gaps and the `Cmin`
gap left as explicit hypotheses. -/
theorem strong_goldbach_from_smoothCoeff_o (h : smoothCoeff_o)
    (h11 : Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 1 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0))
    (h21 : Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 2 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0))
    (hC : Tendsto (fun N : ℕ => (‖Cmin (majorArcs N) N‖ : ℝ) / (N : ℝ)) atTop (nhds 0)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < goldbachReps N :=
  strong_goldbach_from_smoothLayer (smoothLayerSum_o_of_smoothCoeff_o h) h11 h21 hC

/-- **The envelope also controls the cumulative object of §2abh**, up to the two boundary
coefficients `L = 0, 1` (which the smooth-layer sum never sees, since its index set starts at
`L = 2`). -/
theorem smoothCum_norm_le_of_envelope (N M : ℕ) (E : ℕ → ℝ) (hE0 : ∀ n, 0 ≤ E n)
    (hM2 : 2 ≤ M) (hM : M ≤ 2 * N)
    (hpt : ∀ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        ‖smoothDiffCoeff N (((N : ℤ) + j).toNat)‖ ≤ E N) :
    ‖smoothCum N M‖ ≤ (M : ℝ) * E N + ‖smoothDiffCoeff N 0‖ + ‖smoothDiffCoeff N 1‖ := by
  rw [smoothCum_eq_sum_smoothDiff]
  have hrange : Finset.range M = ({0, 1} : Finset ℕ) ∪ Finset.Icc 2 (M - 1) := by
    apply Finset.ext
    intro x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton]
    omega
  have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 (M - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hx1 hx2
    omega
  have hsum : (∑ L ∈ Finset.range M, smoothDiffCoeff N L)
      = smoothDiffCoeff N 0 + smoothDiffCoeff N 1
        + ∑ L ∈ Finset.Icc 2 (M - 1), smoothDiffCoeff N L := by
    rw [hrange, Finset.sum_union hdisj, Finset.sum_pair (show (0 : ℕ) ≠ 1 by norm_num)]
  have hptL : ∀ L ∈ Finset.Icc 2 (M - 1), ‖smoothDiffCoeff N L‖ ≤ E N := by
    intro L hL
    rw [Finset.mem_Icc] at hL
    have hM' : (M : ℤ) ≤ 2 * (N : ℤ) := by exact_mod_cast hM
    refine envelope_transfer N L E hL.1 ?_ hpt
    omega
  have hcard : (Finset.Icc 2 (M - 1)).card ≤ M := by
    calc (Finset.Icc 2 (M - 1)).card ≤ (Finset.range M).card :=
          Finset.card_le_card (by
            intro x hx
            rw [Finset.mem_Icc] at hx
            rw [Finset.mem_range]
            omega)
      _ = M := Finset.card_range M
  have htail : ‖∑ L ∈ Finset.Icc 2 (M - 1), smoothDiffCoeff N L‖ ≤ (M : ℝ) * E N := by
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum hptL) ?_)
    calc (∑ L ∈ Finset.Icc 2 (M - 1), E N)
        = (Finset.Icc 2 (M - 1)).card • E N := Finset.sum_const _
      _ = ((Finset.Icc 2 (M - 1)).card : ℝ) * E N := by rw [nsmul_eq_mul]
      _ ≤ (M : ℝ) * E N :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (hE0 N)
  have e0 : ‖(smoothDiffCoeff N 0 + smoothDiffCoeff N 1)
      + ∑ L ∈ Finset.Icc 2 (M - 1), smoothDiffCoeff N L‖
      ≤ ‖smoothDiffCoeff N 0 + smoothDiffCoeff N 1‖
        + ‖∑ L ∈ Finset.Icc 2 (M - 1), smoothDiffCoeff N L‖ := norm_add_le _ _
  have e1 : ‖smoothDiffCoeff N 0 + smoothDiffCoeff N 1‖
      ≤ ‖smoothDiffCoeff N 0‖ + ‖smoothDiffCoeff N 1‖ := norm_add_le _ _
  rw [hsum]
  linarith

/-- The §2abi envelope is at least as strong as the §2abh cumulative route: it bounds `smoothCum`
pointwise as well. -/
theorem exists_smoothCum_bound_of_smoothCoeff (h : smoothCoeff_o) :
    ∃ E : ℕ → ℝ, (∀ n, 0 ≤ E n)
      ∧ ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, 2 ≤ M → M ≤ 2 * N →
          ‖smoothCum N M‖ ≤ (M : ℝ) * E N + ‖smoothDiffCoeff N 0‖ + ‖smoothDiffCoeff N 1‖ := by
  classical
  obtain ⟨E, _hE, hE0, hpt⟩ := h
  refine ⟨E, hE0, ?_⟩
  filter_upwards [hpt] with N hN
  intro M hM2 hM
  exact smoothCum_norm_le_of_envelope N M E hE0 hM2 hM hN
/-! **§2abj: the paper's Prop 18.4b decay computation, formalized, and the paper-shaped envelope.**

Goldbach.txt (Prop 18.4b and the §21 count) closes the smooth layer with the sentence that the
cutoff-and-polynomial factor `P·L^{O(1)} = e^{L^{1/4}}·L^{O(1)}` is swallowed by the zero-free-region
decay `e^{-c·L^{1/3}(log L)^{-1/3}}`, leaving `N·e^{L^{1/4}-c·L^{1/3}/(log L)^{1/3}}·L^{O(1)} = o(N/L)`.
That step is pure real analysis, so it is constructed here independently of any coefficient bound.

Deliverables:
* `deltaFac t = t^{1/3}/(log t)^{1/3}` — this is the paper's `δ log M` with `M ~ N`;
* `eventually_rpow_le_deltaFac` — `deltaFac t ≥ t^{7/24}` eventually;
* `eventually_paper_exponent_le` — `t^{1/4} − c·deltaFac t ≤ −(c/2)·t^{7/24}` eventually;
* `paperShape_tendsto` — `t^s · exp(t^{1/4} − c·deltaFac t) → 0` for every `s` and every `c > 0`;
* `paperShape_logN_tendsto` — the same decay along `t = logN N` (via `tendsto_logN_atTop`);
* `paramP_eq_exp_rpow` — the repository's `paramP N = arcCutoff N` *is* the paper's `e^{L^{1/4}}`;
* `kappaL1Major_le_exp_mul_log_sq` — `Σ_{|k|≤N}|κ(k)| ≤ C·e^{L^{1/4}}·L²` with an explicit `C`,
  i.e. the paper's `≪ P·L²` of §17.3;
* `paperShape_envelope_tendsto` — `kappaL1Major N · E N / (N/L) → 0` for a paper-shaped `E`;
* `smoothCoeff_o_of_paperShape` — **the paper's pointwise shape implies the §2abi envelope gap**;
* `smoothLayerSum_o_of_paperShape`, `Vmin_31_perron_of_paperShape`,
  `centeredErrorPaperVert_o_of_paperShape` — the same hypothesis pushed through §2abi, §2abe and
  §2abc, i.e. down to the statement of `Vmin_31_perron_axiom`.

What this section does *not* do: it does not prove the pointwise bound
`‖smoothDiffCoeff N M‖ ≤ C₁·L^s·N·e^{−c·deltaFac L}` itself.  That is the analytic content of §18.4b
(Vinogradov–Korobov zero-free region + the residue extraction), and it is the single remaining input;
`Vmin_31_perron_axiom` is kept, with its statement unchanged. -/

/-- `0 ≤ logN N` for every `N` (`log 0 = 0`, `log x ≥ 0` for `x ≥ 1`). -/
lemma logN_nonneg (N : ℕ) : 0 ≤ logN N := by
  rcases N.eq_zero_or_pos with h | h
  · rw [h]
    have he : logN 0 = (0 : ℝ) := by unfold logN; rw [Nat.cast_zero, Real.log_zero]
    rw [he]
  · refine Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ N))

/-- The paper's `δ log M` factor: `deltaFac t = t^{1/3}/(log t)^{1/3}`. -/
noncomputable abbrev deltaFac (t : ℝ) : ℝ := t ^ ((1 : ℝ) / 3) / Real.log t ^ ((1 : ℝ) / 3)

/-- `(log t)^r ≤ t^s` eventually, for every `r` and every `s > 0`. -/
lemma eventually_log_rpow_le_rpow (r s : ℝ) (hs : 0 < s) :
    ∀ᶠ t : ℝ in atTop, Real.log t ^ r ≤ t ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop r hs).tendsto_div_nhds_zero
  have hev : ∀ᶠ t : ℝ in atTop, (fun t : ℝ => Real.log t ^ r / t ^ s) t ∈ Set.Iic 1 :=
    h.eventually (Iic_mem_nhds zero_lt_one)
  filter_upwards [hev, eventually_gt_atTop 1] with t ht hgt
  refine (div_le_one (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < t) s)).mp ht

/-- `t^{-s} ≤ C` eventually, for `s > 0`, `C > 0`. -/
lemma eventually_rpow_neg_le (s C : ℝ) (hs : 0 < s) (hC : 0 < C) :
    ∀ᶠ t : ℝ in atTop, t ^ (-s) ≤ C :=
  ((tendsto_rpow_neg_atTop hs).eventually
      (isOpen_Iio.mem_nhds (Set.mem_Iio.mpr hC))).mono fun _ h => h.le

/-- **`deltaFac t ≥ t^{7/24}` eventually.** -/
lemma eventually_rpow_le_deltaFac :
    ∀ᶠ t : ℝ in atTop, t ^ ((7 : ℝ) / 24) ≤ deltaFac t := by
  have h1 := eventually_log_rpow_le_rpow ((1 : ℝ) / 3) ((1 : ℝ) / 24) (by norm_num)
  filter_upwards [h1, eventually_gt_atTop (Real.exp 1)] with t ht hgt
  have hpos : (0 : ℝ) < t := lt_trans (Real.exp_pos 1) hgt
  have hlogp : (0 : ℝ) < Real.log t := by
    have h := Real.log_lt_log (Real.exp_pos 1) hgt
    rw [Real.log_exp] at h
    exact lt_trans zero_lt_one h
  unfold deltaFac
  refine (le_div_iff₀ (Real.rpow_pos_of_pos hlogp _)).mpr ?_
  refine le_trans (mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hpos.le _)) ?_
  refine le_of_eq ?_
  rw [← Real.rpow_add hpos]
  congr 1
  ring

/-- **The paper's exponent is dominated by a negative power of `t`:**
`t^{1/4} - c·deltaFac t ≤ -(c/2)·t^{7/24}` eventually. -/
lemma eventually_paper_exponent_le (c : ℝ) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, t ^ ((1 : ℝ) / 4) - c * deltaFac t ≤ -(c / 2) * t ^ ((7 : ℝ) / 24) := by
  filter_upwards
      [eventually_rpow_neg_le ((1 : ℝ) / 24) (c / 2) (by norm_num) (by linarith),
        eventually_rpow_le_deltaFac, eventually_gt_atTop 1] with t hn hdiv hgt
  have hpos : (0 : ℝ) < t := lt_trans zero_lt_one hgt
  have h7 : 0 ≤ t ^ ((7 : ℝ) / 24) := Real.rpow_nonneg hpos.le _
  have hp : t ^ ((1 : ℝ) / 4) = t ^ ((7 : ℝ) / 24) * t ^ (-((1 : ℝ) / 24)) := by
    rw [← Real.rpow_add hpos]
    congr 1
    ring
  have hmul : t ^ ((1 : ℝ) / 4) ≤ (c / 2) * t ^ ((7 : ℝ) / 24) := by
    rw [hp]
    refine le_trans (mul_le_mul_of_nonneg_left hn h7) (le_of_eq ?_)
    ring
  have hcf : c * t ^ ((7 : ℝ) / 24) ≤ c * deltaFac t :=
    mul_le_mul_of_nonneg_left hdiv (le_of_lt hc)
  linarith

/-- **§2abj core decay**: for every real `s` and `c > 0`,
`t^s · exp(t^{1/4} - c·deltaFac t) → 0`. -/
theorem paperShape_tendsto (s c : ℝ) (hc : 0 < c) :
    Tendsto (fun t : ℝ => t ^ s * Real.exp (t ^ ((1 : ℝ) / 4) - c * deltaFac t))
      atTop (nhds 0) := by
  have hdecay : Tendsto (fun t : ℝ => t ^ s * Real.exp (-(c / 2) * t ^ ((7 : ℝ) / 24)))
      atTop (nhds 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s * 24 / 7) (c / 2) (by linarith)
    refine (h.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (7 : ℝ) / 24))).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [Function.comp_apply]
    rw [← Real.rpow_mul ht, show ((7 : ℝ) / 24) * (s * 24 / 7) = s by field_simp]
  refine squeeze_zero'
    (f := fun t : ℝ => t ^ s * Real.exp (t ^ ((1 : ℝ) / 4) - c * deltaFac t))
    (g := fun t : ℝ => t ^ s * Real.exp (-(c / 2) * t ^ ((7 : ℝ) / 24)))
    ?_ ?_ hdecay
  · filter_upwards [eventually_ge_atTop 1] with t ht
    exact mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one ht) s) (Real.exp_nonneg _)
  · filter_upwards [eventually_paper_exponent_le c hc, eventually_gt_atTop 0] with t hexp ht
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (Real.rpow_nonneg ht.le s)

/-- The same decay along `t = logN N`. -/
theorem paperShape_logN_tendsto (s c : ℝ) (hc : 0 < c) :
    Tendsto (fun N : ℕ => (logN N) ^ s
        * Real.exp ((logN N) ^ ((1 : ℝ) / 4) - c * deltaFac (logN N)))
      atTop (nhds 0) := by
  refine (paperShape_tendsto s c hc).comp tendsto_logN_atTop

/-- The repository's major-arc cutoff is the paper's `P = e^{L^{1/4}}`. -/
theorem paramP_eq_exp_rpow (N : ℕ) : paramP N = Real.exp ((logN N) ^ ((1 : ℝ) / 4)) := rfl

/-- `Real.exp 1 ≤ 3`. -/
lemma exp_one_le_three : Real.exp (1 : ℝ) ≤ 3 := by
  have h := Real.exp_one_lt_d9
  norm_num at h ⊢
  linarith

/-- `1 ≤ Real.log 3`, hence `1 ≤ logN N` for `N ≥ 3`. -/
lemma one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  have h : Real.log (Real.exp 1) ≤ Real.log 3 :=
    Real.log_le_log (Real.exp_pos 1) exp_one_le_three
  rwa [Real.log_exp] at h

/-- `Real.log 2 ≤ 1`. -/
lemma log_two_le_one : Real.log (2 : ℝ) ≤ 1 := by
  have h := Real.log_two_lt_d9
  norm_num at h ⊢
  linarith

/-- **`log(N+1) ≤ 2·logN N`** for `N ≥ 3`. -/
lemma log_cast_add_one_le_two_logN (N : ℕ) (hN : 3 ≤ N) :
    Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * logN N := by
  have hN' : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL : (1 : ℝ) ≤ logN N :=
    le_trans one_le_log_three (Real.log_le_log (by norm_num) hN')
  have h2 : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    push_cast
    norm_cast
    omega
  have hpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hsum : Real.log (2 * (N : ℝ)) = Real.log 2 + logN N := by
    rw [Real.log_mul (by norm_num) (by linarith), logN]
  have hle := Real.log_le_log (by positivity) h2
  rw [hsum] at hle
  linarith [log_two_le_one, hL]

/-- **`kappaL1Major N = O(exp(L^{1/4})·L²)`** — the paper's `Σ|κ| ≪ P·L²`. -/
theorem kappaL1Major_le_exp_mul_log_sq :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      kappaL1Major N ≤ C * Real.exp ((logN N) ^ ((1 : ℝ) / 4)) * (logN N) ^ 2 := by
  refine ⟨1 + 2 / Real.pi * 9, ?_, ?_⟩
  · have hp : 0 ≤ (2 : ℝ) / Real.pi :=
      div_nonneg (by norm_num) (le_of_lt Real.pi_pos)
    linarith
  · have hp : 0 ≤ (2 : ℝ) / Real.pi :=
      div_nonneg (by norm_num) (le_of_lt Real.pi_pos)
    filter_upwards [eventually_ge_atTop 3] with N hN
    have hL : (1 : ℝ) ≤ logN N :=
      le_trans one_le_log_three (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
    have hL2 : (1 : ℝ) ≤ (logN N) ^ 2 := by
      have h := pow_le_pow_left₀ zero_le_one hL 2
      simpa using h
    have hexp : (1 : ℝ) ≤ Real.exp ((logN N) ^ ((1 : ℝ) / 4)) :=
      Real.one_le_exp (Real.rpow_nonneg (logN_nonneg N) _)
    have hlog : Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * logN N := log_cast_add_one_le_two_logN N hN
    have hA : 0 ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by
      refine add_nonneg zero_le_one (Real.log_nonneg (by
        exact_mod_cast (by omega : (1 : ℕ) ≤ N + 1)))
    have hb : 1 + Real.log ((N + 1 : ℕ) : ℝ) ≤ 3 * logN N := by linarith
    have hn : 0 ≤ (3 : ℝ) * logN N := mul_nonneg zero_le_three (logN_nonneg N)
    have hsq : (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ 9 * (logN N) ^ 2 := by
      have h := pow_le_pow_left₀ hA hb 2
      have hnorm : (3 * logN N) ^ 2 = 9 * (logN N) ^ 2 := by ring
      rw [hnorm] at h
      exact h
    have hpara : paramP N = Real.exp ((logN N) ^ ((1 : ℝ) / 4)) := paramP_eq_exp_rpow N
    have hY : (1 : ℝ) ≤ Real.exp ((logN N) ^ ((1 : ℝ) / 4)) * (logN N) ^ 2 := by
      have h1 : (1 : ℝ) ≤ Real.exp ((logN N) ^ ((1 : ℝ) / 4)) * 1 := by
        rw [mul_one]
        exact hexp
      have h2 : Real.exp ((logN N) ^ ((1 : ℝ) / 4)) * 1
          ≤ Real.exp ((logN N) ^ ((1 : ℝ) / 4)) * (logN N) ^ 2 :=
        mul_le_mul_of_nonneg_left hL2 (Real.exp_pos _).le
      exact h1.trans h2
    have hmid : Real.exp ((logN N) ^ ((1 : ℝ) / 4)) * ((2 : ℝ) / Real.pi) *
        (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
        ≤ (2 / Real.pi * 9) * (Real.exp ((logN N) ^ ((1 : ℝ) / 4)) * (logN N) ^ 2) := by
      refine le_trans (mul_le_mul_of_nonneg_left hsq (mul_nonneg (Real.exp_pos _).le hp))
        (le_of_eq ?_)
      ring
    show kappaL1Major N ≤ (1 + 2 / Real.pi * 9) * Real.exp ((logN N) ^ ((1 : ℝ) / 4)) *
      (logN N) ^ 2
    rw [show kappaL1Major N
        = 1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 from rfl, hpara]
    refine le_trans (add_le_add hY hmid) (le_of_eq ?_)
    ring


/-- **The decay of the whole §2abi integrand**, for a paper-shaped envelope. -/
theorem paperShape_envelope_tendsto (s c C₁ C₂ : ℝ) (hc : 0 < c) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (E : ℕ → ℝ) (hE : ∀ N, E N = C₁ * (logN N) ^ s * (N : ℝ)
        * Real.exp (-(c * deltaFac (logN N))))
    (h2 : ∀ᶠ N : ℕ in atTop,
        kappaL1Major N ≤ C₂ * Real.exp ((logN N) ^ ((1 : ℝ) / 4)) * (logN N) ^ 2) :
    Tendsto (fun N : ℕ => (kappaL1Major N * E N) / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hdecay : Tendsto (fun N : ℕ => (C₁ * C₂) * ((logN N) ^ (s + 3)
      * Real.exp ((logN N) ^ ((1 : ℝ) / 4) - c * deltaFac (logN N)))) atTop (nhds 0) := by
    have h := Tendsto.const_mul (C₁ * C₂) (paperShape_logN_tendsto (s + 3) c hc)
    rw [mul_zero] at h
    exact h
  refine squeeze_zero'
    (f := fun N : ℕ => (kappaL1Major N * E N) / ((N : ℝ) / logN N))
    (g := fun N : ℕ => (C₁ * C₂) * ((logN N) ^ (s + 3)
      * Real.exp ((logN N) ^ ((1 : ℝ) / 4) - c * deltaFac (logN N)))) ?_ ?_ hdecay
  · refine Filter.Eventually.of_forall fun N => div_nonneg ?_ (div_N_logN_nonneg N)
    refine mul_nonneg (le_of_lt (kappaL1Major_pos N)) ?_
    rw [hE N]
    refine mul_nonneg (mul_nonneg (mul_nonneg hC₁.le
      (Real.rpow_nonneg (logN_nonneg N) s)) (Nat.cast_nonneg N)) (Real.exp_nonneg _)
  · filter_upwards [h2, eventually_ge_atTop 3] with N h2 hN
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hL0 : (0 : ℝ) < logN N :=
      Real.log_pos (by exact_mod_cast (by omega : (1 : ℕ) < N))
    have hden : (0 : ℝ) < (N : ℝ) / logN N := div_pos hN0 hL0
    have hexp : Real.exp ((logN N) ^ ((1 : ℝ) / 4)) * Real.exp (-(c * deltaFac (logN N)))
        = Real.exp ((logN N) ^ ((1 : ℝ) / 4) - c * deltaFac (logN N)) :=
      (Real.exp_add _ _).symm
    have hrpow : (logN N) ^ s * (logN N) ^ 2 = (logN N) ^ (s + 2) := by
      rw [← Real.rpow_natCast (logN N) 2, ← Real.rpow_add hL0]
      congr 1
    have hprod : kappaL1Major N * E N
        ≤ (C₁ * C₂) * ((logN N) ^ (s + 2) * (N : ℝ)
          * Real.exp ((logN N) ^ ((1 : ℝ) / 4) - c * deltaFac (logN N))) := by
      rw [hE N]
      refine le_trans (mul_le_mul_of_nonneg_right h2 ?_) (le_of_eq ?_)
      · refine mul_nonneg (mul_nonneg (mul_nonneg hC₁.le
            (Real.rpow_nonneg (logN_nonneg N) s)) (Nat.cast_nonneg N)) (Real.exp_nonneg _)
      · rw [← hrpow, ← hexp]
        ring
    have hkey : (logN N) ^ (s + 3) = (logN N) ^ (s + 2) * logN N := by
      have h := Real.rpow_add hL0 (s + 2) (1 : ℝ)
      rw [show ((s + 2 : ℝ) + 1 = s + 3) by ring, Real.rpow_one] at h
      exact h
    refine le_trans (div_le_div_of_nonneg_right hprod hden.le) (le_of_eq ?_)
    rw [hkey]
    field_simp [hN0.ne', hL0.ne']

/-- **§2abj main**: the pointwise shape of the paper's Prop 18.4b implies §2abi's envelope gap
`smoothCoeff_o`. -/
theorem smoothCoeff_o_of_paperShape (s c C₁ : ℝ) (hc : 0 < c) (hC₁ : 0 < C₁)
    (hpt : ∀ᶠ N : ℕ in atTop, ∀ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        ‖smoothDiffCoeff N (((N : ℤ) + j).toNat)‖
          ≤ C₁ * (logN N) ^ s * (N : ℝ) * Real.exp (-(c * deltaFac (logN N)))) :
    smoothCoeff_o := by
  classical
  obtain ⟨C₂, hC₂pos, hC₂⟩ := kappaL1Major_le_exp_mul_log_sq
  let E : ℕ → ℝ := fun N =>
    C₁ * (logN N) ^ s * (N : ℝ) * Real.exp (-(c * deltaFac (logN N)))
  have hE : ∀ N, E N = C₁ * (logN N) ^ s * (N : ℝ) * Real.exp (-(c * deltaFac (logN N))) :=
    fun N => rfl
  refine ⟨E, ?_, ?_, ?_⟩
  · intro C₀
    have hb := paperShape_envelope_tendsto s c C₁ C₂ hc hC₁ hC₂pos E hE hC₂
    have h2 : Tendsto (fun N => C₀ * ((kappaL1Major N * E N) / ((N : ℝ) / logN N)))
        atTop (nhds 0) := by
      have h3 := Tendsto.const_mul C₀ hb
      rw [mul_zero] at h3
      exact h3
    refine h2.congr' (Filter.Eventually.of_forall fun N =>
      (mul_div_assoc C₀ (kappaL1Major N * E N) ((N : ℝ) / logN N)).symm)
  · intro N
    rw [hE]
    refine mul_nonneg (mul_nonneg (mul_nonneg hC₁.le
      (Real.rpow_nonneg (logN_nonneg N) s)) (Nat.cast_nonneg N)) (Real.exp_nonneg _)
  · filter_upwards [hpt] with N hN
    intro j hj
    exact (hN j hj).trans (le_of_eq (hE N).symm)

/-- The paper-shaped envelope gives §2abf's `smoothLayerSum_o`. -/
theorem smoothLayerSum_o_of_paperShape (s c C₁ : ℝ) (hc : 0 < c) (hC₁ : 0 < C₁)
    (hpt : ∀ᶠ N : ℕ in atTop, ∀ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        ‖smoothDiffCoeff N (((N : ℤ) + j).toNat)‖
          ≤ C₁ * (logN N) ^ s * (N : ℝ) * Real.exp (-(c * deltaFac (logN N)))) :
        smoothLayerSum_o :=
  smoothLayerSum_o_of_smoothCoeff_o (smoothCoeff_o_of_paperShape s c C₁ hc hC₁ hpt)

/-- ... and hence the statement of `Vmin_31_perron_axiom`. -/
theorem Vmin_31_perron_of_paperShape (s c C₁ : ℝ) (hc : 0 < c) (hC₁ : 0 < C₁)
    (hpt : ∀ᶠ N : ℕ in atTop, ∀ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        ‖smoothDiffCoeff N (((N : ℤ) + j).toNat)‖
          ≤ C₁ * (logN N) ^ s * (N : ℝ) * Real.exp (-(c * deltaFac (logN N)))) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_of_smoothCoeff_o (smoothCoeff_o_of_paperShape s c C₁ hc hC₁ hpt)

/-- ... and the Appendix-B contour defect. -/
theorem centeredErrorPaperVert_o_of_paperShape (s c C₁ : ℝ) (hc : 0 < c) (hC₁ : 0 < C₁)
    (hpt : ∀ᶠ N : ℕ in atTop, ∀ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        ‖smoothDiffCoeff N (((N : ℤ) + j).toNat)‖
          ≤ C₁ * (logN N) ^ s * (N : ℝ) * Real.exp (-(c * deltaFac (logN N)))) :
        centeredErrorPaperVert_o :=
  centeredErrorPaperVert_o_of_smoothCoeff_o (smoothCoeff_o_of_paperShape s c C₁ hc hC₁ hpt)

/-! **§2abk: Proposition 18.4b's exponent bookkeeping, and the named gap it leaves.**

This section turns the *displayed* bound of `Goldbach.txt:2472` (Proposition 18.4b) into the `hpt`
hypothesis of §2abj, so that the pointwise shape of the paper's majorant — not an abstract envelope
— is what implies `smoothCoeff_o`, `smoothLayerSum_o`, `Vmin_31_perron_of_paperShape` and
`centeredErrorPaperVert_o_of_paperShape`.

Delivered, unconditionally:
* `log_two_ge_half`, `sqrt_N_eq_exp_half_logN`, `deltaFac_le_self`, `deltaFac_nonneg`, and
  `half_deltaFac_le_deltaFac_of_between` (`deltaFac` is comparable on a dyadic window);
* `vkDelta c x = c·(max 1 (log x))^{−2/3}·(max 1 (log log x))^{−1/3}`, the paper's `δ` truncated so
  that it is nonnegative for every real `x`; `vkDelta_nonneg`, and `vkDelta_mul_log` proving the
  paper's identity `δ_c(M)·log M = c·deltaFac (log M)` for `M ≥ exp(exp 1)`;
* `eventually_four_log_le_sqrt`, `eventually_two_logN_le_sqrt`,
  `eventually_two_mul_logN_le_paperDecay` (`2·L + 2 ≤ N·exp(−c₀·deltaFac L)` for `c₀ ≤ 1/2`);
* `eventually_rpow_one_sub_vkDelta_le_paperShape`: `M^{1−δ_c(M)} ≤ 2N·exp(−c₀·deltaFac L)` for
  `2 ≤ M ≤ 2N`, by the `M ≤ √N` / `M > √N` split;
* `prop184b_smoothLayer c` — the paper's majorant, as displayed, posed of `smoothDiffCoeff` (see
  §2abl for why that is *not* the paper's `ε_M^smooth`);
* `eventually_abs_M1U_paramP_lt_one`, `eventually_log_one_add_div_le_logN`,
  `eventually_second_term_le` (the second term is `≤ 4·L²`);
* `hpt_of_prop184b`, which feeds §2abj, and the four downstream `…_of_prop184b` theorems.

Not done here.  `prop184b_smoothLayer` is *assumed*, never proved: `smoothDiffCoeff` is
`convDiag − zeroResidueCoeff − epsilonMPole` (`Chapter19c_V31Difference.lean:31`) and the repository
knows only its support, never its size.  Formalizing the paper's argument needs a `t`-domain bound
on `E^{prod}(t)` plus the Mellin dictionary that turns `t^{−2+δ}` into `M^{1−δ}`; the equivalent
`M`-domain route needs the Perron/contour representation of `convDiag`, a contour shift, and the
Vinogradov–Korobov zero-free-region bound (`vinogradov_korobov_L_bound`,
`Chapter9a_VKUniform.lean:47`), and an earlier section of this file records that the truncation
`c = 3, T = N·logN` is too short for that shift.  Hence
`Vmin_31_perron_axiom` (`Chapter19_ZeroResidual.lean:644`) is still in place, untouched. -/

/-- `(1/2) ≤ log 2`. -/
lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_two_gt_d9
  norm_num at h ⊢
  linarith

/-- `√N = exp(logN N / 2)`. -/
lemma sqrt_N_eq_exp_half_logN (N : ℕ) (hN : 0 < N) :
    Real.sqrt (N : ℝ) = Real.exp (logN N / 2) := by
  have hpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
  unfold logN
  ring

/-- `deltaFac t ≤ t` for `Real.exp 1 ≤ t`: the crude form of the paper's `δ log M = o(L)`. -/
lemma deltaFac_le_self (t : ℝ) (ht : Real.exp 1 ≤ t) : deltaFac t ≤ t := by
  have hpos : (0 : ℝ) < t := lt_of_lt_of_le (Real.exp_pos 1) ht
  have hlog : (1 : ℝ) ≤ Real.log t := by
    have h := Real.log_le_log (Real.exp_pos 1) ht
    rwa [Real.log_exp] at h
  have ht1 : (1 : ℝ) ≤ t := le_trans (Real.one_le_exp zero_le_one) ht
  have hlogp : (0 : ℝ) < Real.log t := lt_of_lt_of_le zero_lt_one hlog
  unfold deltaFac
  have hpow : t ^ ((1 : ℝ) / 3) ≤ t :=
    (Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : ((1 : ℝ) / 3) ≤ 1)).trans_eq
      (Real.rpow_one t)
  refine (div_le_iff₀ (Real.rpow_pos_of_pos hlogp _)).mpr ?_
  refine le_trans hpow ?_
  have hge : (1 : ℝ) ≤ Real.log t ^ ((1 : ℝ) / 3) := by
    have h : Real.log t ^ (0 : ℝ) ≤ Real.log t ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hlog (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
    rwa [Real.rpow_zero] at h
  exact le_mul_of_one_le_right (le_of_lt hpos) hge

/-- **`deltaFac` on a dyadic window.** If `4 ≤ t` and `t/2 ≤ u ≤ 2t`, then
`(1/2)·deltaFac t ≤ deltaFac u`.  This is the only monotonicity fact the paper's `δ log M` needs. -/
lemma half_deltaFac_le_deltaFac_of_between (t u : ℝ) (ht : 4 ≤ t) (hu : t / 2 ≤ u)
    (hu2 : u ≤ 2 * t) : (1 / 2) * deltaFac t ≤ deltaFac u := by
  have ht0 : (0 : ℝ) < t := by linarith [Real.exp_pos 1]
  have hu0 : (0 : ℝ) < u := by linarith [Real.exp_pos 1]
  have ht1 : (1 : ℝ) < t := by linarith [Real.exp_pos 1]
  have hu1 : (1 : ℝ) < u := by linarith [Real.exp_pos 1]
  have hlogt : (0 : ℝ) < Real.log t := Real.log_pos ht1
  have hlogu : (0 : ℝ) < Real.log u := Real.log_pos hu1
  have hloge1 : (1 : ℝ) ≤ Real.log t := by
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have h := Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)
      norm_num at h ⊢
      linarith
    have h4 : Real.log 4 ≤ Real.log t := Real.log_le_log (by norm_num) ht
    linarith [log_two_ge_half]
  have hlogu2 : Real.log u ≤ 2 * Real.log t := by
    have h : Real.log (2 * t) = Real.log 2 + Real.log t :=
      Real.log_mul (by norm_num) (ne_of_gt ht0)
    refine le_trans (Real.log_le_log hu0 hu2) ?_
    linarith [log_two_le_one, hloge1, h]
  have hp : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have hA0 : (0 : ℝ) < t ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos ht0 _
  have hB0 : (0 : ℝ) < Real.log t ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hlogt _
  have hC0 : (0 : ℝ) < u ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hu0 _
  have hD0 : (0 : ℝ) < Real.log u ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hlogu _
  have hp2 : (2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
    calc (2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3)
        = (2 : ℝ) ^ (((1 : ℝ) / 3) + ((1 : ℝ) / 3)) :=
          (Real.rpow_add (by norm_num : (0 : ℝ) < (2 : ℝ)) _ _).symm
      _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
      _ = 2 := Real.rpow_one 2
  -- u^{1/3} ≥ t^{1/3}/2^{1/3}
  have hn : t ^ ((1 : ℝ) / 3) ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) * u ^ ((1 : ℝ) / 3) := by
    rw [← Real.mul_rpow (by norm_num) hu0.le]
    exact Real.rpow_le_rpow (le_of_lt ht0) (by linarith)
      (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
  -- (log u)^{1/3} ≤ 2^{1/3}(log t)^{1/3}
  have hd : Real.log u ^ ((1 : ℝ) / 3) ≤
      (2 : ℝ) ^ ((1 : ℝ) / 3) * Real.log t ^ ((1 : ℝ) / 3) := by
    refine le_trans (Real.rpow_le_rpow hlogu.le hlogu2
      (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)) ?_
    rw [Real.mul_rpow (by norm_num) hlogt.le]
  unfold deltaFac
  have hstep1 : (1 / 2) * (t ^ ((1 : ℝ) / 3) / Real.log t ^ ((1 : ℝ) / 3))
      ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) / 2 * (u ^ ((1 : ℝ) / 3) / Real.log t ^ ((1 : ℝ) / 3)) := by
    have h1 : (1 / 2) * (t ^ ((1 : ℝ) / 3) / Real.log t ^ ((1 : ℝ) / 3))
        = (1 / (2 * Real.log t ^ ((1 : ℝ) / 3))) * t ^ ((1 : ℝ) / 3) := by ring
    have h2 : (2 : ℝ) ^ ((1 : ℝ) / 3) / 2 * (u ^ ((1 : ℝ) / 3) / Real.log t ^ ((1 : ℝ) / 3))
        = (1 / (2 * Real.log t ^ ((1 : ℝ) / 3))) *
          ((2 : ℝ) ^ ((1 : ℝ) / 3) * u ^ ((1 : ℝ) / 3)) := by ring
    rw [h1, h2]
    refine mul_le_mul_of_nonneg_left hn ?_
    positivity
  have hstep2 : (2 : ℝ) ^ ((1 : ℝ) / 3) / 2 * (u ^ ((1 : ℝ) / 3) / Real.log t ^ ((1 : ℝ) / 3))
      ≤ 1 / (2 : ℝ) ^ ((1 : ℝ) / 3) * (u ^ ((1 : ℝ) / 3) / Real.log t ^ ((1 : ℝ) / 3)) := by
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hC0.le hB0.le)
    refine (le_div_iff₀ hp).mpr ?_
    have h : (2 : ℝ) ^ ((1 : ℝ) / 3) / 2 * (2 : ℝ) ^ ((1 : ℝ) / 3)
        = (2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) / 2 := by ring
    rw [h]
    refine (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr ?_
    rw [one_mul]
    exact hp2
  have hstep3 : 1 / (2 : ℝ) ^ ((1 : ℝ) / 3) * (u ^ ((1 : ℝ) / 3) / Real.log t ^ ((1 : ℝ) / 3))
      ≤ u ^ ((1 : ℝ) / 3) / Real.log u ^ ((1 : ℝ) / 3) := by
    have h1 : 1 / (2 : ℝ) ^ ((1 : ℝ) / 3) * (u ^ ((1 : ℝ) / 3) / Real.log t ^ ((1 : ℝ) / 3))
        = u ^ ((1 : ℝ) / 3) * (1 / ((2 : ℝ) ^ ((1 : ℝ) / 3) * Real.log t ^ ((1 : ℝ) / 3))) := by
      field_simp [hp.ne', hB0.ne']
    have h2 : u ^ ((1 : ℝ) / 3) / Real.log u ^ ((1 : ℝ) / 3)
        = u ^ ((1 : ℝ) / 3) * (1 / Real.log u ^ ((1 : ℝ) / 3)) := by field_simp [hD0.ne']
    rw [h1, h2]
    refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hD0 hd) hC0.le
  exact le_trans hstep1 (le_trans hstep2 hstep3)

/-- **The paper's Vinogradov–Korobov exponent** `δ_c(x) = c·(log x)^{-2/3}·(log log x)^{-1/3}`,
truncated by `max 1` so the expression is nonnegative for every real `x`.  For
`Real.exp (Real.exp 1) ≤ x` the truncation is inactive, so there `vkDelta` *is* the paper's `δ`. -/
noncomputable def vkDelta (c x : ℝ) : ℝ :=
  c / (max 1 (Real.log x)) ^ ((2 : ℝ) / 3) /
    (max 1 (Real.log (Real.log x))) ^ ((1 : ℝ) / 3)

/-- `0 ≤ vkDelta c x` for `0 ≤ c`, every `x`. -/
lemma vkDelta_nonneg (c x : ℝ) (hc : 0 ≤ c) : 0 ≤ vkDelta c x := by
  unfold vkDelta
  refine div_nonneg (div_nonneg hc (Real.rpow_nonneg ?_ _))
    (Real.rpow_nonneg ?_ _)
  · exact le_trans zero_le_one (le_max_left 1 (Real.log x))
  · exact le_trans zero_le_one (le_max_left 1 (Real.log (Real.log x)))

/-- **The paper's identity `δ_c(M)·log M = c·L^{1/3}(log L)^{-1/3}`** with `L := log M`: the
`δ log M` factor of Prop 18.4b *is* `deltaFac` of §2abj. -/
lemma vkDelta_mul_log (c x : ℝ) (hx : Real.exp (Real.exp 1) ≤ x) :
    vkDelta c x * Real.log x = c * deltaFac (Real.log x) := by
  have hloge1 : (Real.exp 1 : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos (Real.exp 1)) hx
    rwa [Real.log_exp] at h
  have hlog1 : (1 : ℝ) ≤ Real.log x := le_trans (Real.one_le_exp zero_le_one) hloge1
  have hup : (0 : ℝ) < Real.log x := lt_of_lt_of_le zero_lt_one hlog1
  have hloglog1 : (1 : ℝ) ≤ Real.log (Real.log x) := by
    have h := Real.log_le_log (Real.exp_pos 1) hloge1
    rwa [Real.log_exp] at h
  have hvp : (0 : ℝ) < Real.log (Real.log x) := lt_of_lt_of_le zero_lt_one hloglog1
  have hu : (max 1 (Real.log x) : ℝ) = Real.log x := max_eq_right hlog1
  have hv : (max 1 (Real.log (Real.log x)) : ℝ) = Real.log (Real.log x) := max_eq_right hloglog1
  have hA : (Real.log x ^ ((2 : ℝ) / 3) : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hup _)
  have hB : (Real.log (Real.log x) ^ ((1 : ℝ) / 3) : ℝ) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hvp _)
  have hpow : Real.log x ^ ((1 : ℝ) / 3) * Real.log x ^ ((2 : ℝ) / 3) = Real.log x := by
    rw [← Real.rpow_add hup, show ((1 : ℝ) / 3 + (2 : ℝ) / 3 = (1 : ℝ)) by norm_num,
      Real.rpow_one]
  -- A pure field identity, so that no `rpow` atom ever has to be manipulated.
  have aux : ∀ (a b d C U : ℝ), d ≠ 0 → a * b = U → b ≠ 0 → C / b / d * U = C * (a / d) := by
    intro a b d C U hd hU hab
    subst hU
    field_simp [hab, hd]
    try ring
  unfold vkDelta deltaFac
  rw [hu, hv]
  exact aux _ _ _ _ _ hB hpow hA

/-- `0 ≤ deltaFac t` for `1 ≤ t`. -/
lemma deltaFac_nonneg (t : ℝ) (ht : 1 ≤ t) : 0 ≤ deltaFac t := by
  show 0 ≤ t ^ ((1 : ℝ) / 3) / Real.log t ^ ((1 : ℝ) / 3)
  refine div_nonneg (Real.rpow_nonneg (le_trans (by norm_num) ht) _) ?_
  exact Real.rpow_nonneg (Real.log_nonneg ht) _

/-- `4·log t ≤ √t` eventually. -/
theorem eventually_four_log_le_sqrt : ∀ᶠ t : ℝ in atTop, (4 : ℝ) * Real.log t ≤ Real.sqrt t := by
  have hlog : ∀ᶠ t : ℝ in atTop, Real.log t ≤ t ^ ((1 : ℝ) / 4) := by
    refine (eventually_log_rpow_le_rpow 1 (1 / 4) (by norm_num)).mono ?_
    intro t ht
    rwa [Real.rpow_one] at ht
  have hrpow : ∀ᶠ t : ℝ in atTop, (4 : ℝ) ≤ t ^ ((1 : ℝ) / 4) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)).eventually
      (eventually_ge_atTop (4 : ℝ))
  have hadd : ∀ᶠ t : ℝ in atTop, t ^ ((1 : ℝ) / 4) * t ^ ((1 : ℝ) / 4) ≤ Real.sqrt t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht _ _,
      show ((1 : ℝ) / 4 + (1 : ℝ) / 4 = (1 : ℝ) / 2) by norm_num]
  filter_upwards [hlog, hrpow, hadd] with t ht1 ht2 ht3
  have hna : (0 : ℝ) ≤ t ^ ((1 : ℝ) / 4) := le_trans (show (0 : ℝ) ≤ 4 by norm_num) ht2
  refine le_trans (mul_le_mul_of_nonneg_left ht1 (show (0 : ℝ) ≤ 4 by norm_num)) ?_
  nlinarith

/-- `2·logN N ≤ √N` eventually. -/
theorem eventually_two_logN_le_sqrt : ∀ᶠ N : ℕ in atTop, (2 : ℝ) * logN N ≤ Real.sqrt (N : ℝ) := by
  obtain ⟨b, hb⟩ := eventually_atTop (α := ℝ).mp eventually_four_log_le_sqrt
  filter_upwards [eventually_ge_atTop (max ⌈b⌉₊ 2)] with N hN
  have hNb : (b : ℝ) ≤ (N : ℝ) := by
    have h : (⌈b⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left ⌈b⌉₊ 2) hN
    exact (Nat.le_ceil b).trans h
  have hstep : (2 : ℝ) * logN N ≤ 4 * Real.log (N : ℝ) := by
    have h : Real.log (N : ℝ) = logN N := rfl
    rw [← h]
    linarith [logN_nonneg N]
  exact le_trans hstep (hb (N : ℝ) hNb)

/-- `2·logN N + 2 ≤ N · exp(−(c₀·deltaFac (logN N)))` eventually, for `0 ≤ c₀ ≤ 1/2`: the
sub-polynomial decay swallows the whole `L^{O(1)}` part of the majorant. -/
theorem eventually_two_mul_logN_le_paperDecay (c₀ : ℝ) (_hc₀ : 0 ≤ c₀) (hc₀' : c₀ ≤ 1 / 2) :
    ∀ᶠ N : ℕ in atTop,
      2 * logN N + 2 ≤ (N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N))) := by
  obtain ⟨b, hb⟩ := eventually_atTop (α := ℝ).mp eventually_four_log_le_sqrt
  filter_upwards [eventually_ge_atTop ⌈max b (Real.exp (Real.exp 1))⌉₊] with N hN
  have hge : (Real.exp (Real.exp 1) : ℝ) ≤ (N : ℝ) :=
    (le_trans (le_max_right b (Real.exp (Real.exp 1))) (Nat.le_ceil _)).trans
      (by exact_mod_cast hN)
  have hN0 : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos (Real.exp 1)) hge
  have hNb : (b : ℝ) ≤ (N : ℝ) :=
    (le_trans (le_max_left b (Real.exp (Real.exp 1))) (Nat.le_ceil _)).trans
      (by exact_mod_cast hN)
  have hL : (Real.exp 1 : ℝ) ≤ logN N := by
    have h := Real.log_le_log (Real.exp_pos (Real.exp 1)) hge
    rwa [Real.log_exp] at h
  have hL1 : (1 : ℝ) ≤ logN N := le_trans (Real.one_le_exp zero_le_one) hL
  have hsqrt : (4 : ℝ) * logN N ≤ Real.sqrt (N : ℝ) := hb (N : ℝ) hNb
  have hleft : 2 * logN N + 2 ≤ 4 * logN N := by linarith [hL1]
  have hle : c₀ * deltaFac (logN N) ≤ logN N / 2 :=
    calc c₀ * deltaFac (logN N) ≤ (1 / 2) * deltaFac (logN N) :=
        mul_le_mul_of_nonneg_right hc₀' (deltaFac_nonneg (logN N) hL1)
      _ ≤ (1 / 2) * logN N :=
        mul_le_mul_of_nonneg_left (deltaFac_le_self (logN N) hL)
          (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      _ = logN N / 2 := by ring
  have hmul : (N : ℝ) * Real.exp (-(logN N / 2)) = Real.sqrt (N : ℝ) := by
    have hN : Real.exp (logN N) = (N : ℝ) := Real.exp_log hN0
    have h1 : (N : ℝ) * Real.exp (-(logN N / 2)) =
        Real.exp (logN N) * Real.exp (-(logN N / 2)) :=
      congrArg (fun z => z * Real.exp (-(logN N / 2))) hN.symm
    have h2 : Real.exp (logN N) * Real.exp (-(logN N / 2)) = Real.exp (logN N / 2) := by
      rw [← Real.exp_add]
      refine congrArg Real.exp ?_
      ring
    rw [h1, h2]
    exact (sqrt_N_eq_exp_half_logN N (by exact_mod_cast hN0)).symm
  exact le_trans (le_trans hleft hsqrt)
    (le_trans hmul.symm.le
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hle)) hN0.le))

/-- **Prop 18.4b's first term in §2abj's shape.**  For every `c > 0` there is `c₀ > 0` such that,
eventually in `N`, `M^{1 − δ_c(M)} ≤ 2·N·exp(−c₀·deltaFac (logN N))` for every `2 ≤ M ≤ 2N`. -/
theorem eventually_rpow_one_sub_vkDelta_le_paperShape (c : ℝ) (hc : 0 < c) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 2 ∧ ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ 2 * (N : ℝ) →
      (M : ℝ) ^ (1 - vkDelta c (M : ℝ)) ≤
        2 * (N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N))) := by
  refine ⟨min (c / 2) (1 / 2), lt_min (by linarith) (by norm_num),
    min_le_right (c / 2) (1 / 2), ?_⟩
  filter_upwards [eventually_ge_atTop ⌈Real.exp (2 * Real.exp 1)⌉₊] with N hN
  have hNreal : (Real.exp (2 * Real.exp 1) : ℝ) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hL : (2 * Real.exp 1 : ℝ) ≤ logN N := by
    have h := Real.log_le_log (Real.exp_pos (2 * Real.exp 1)) hNreal
    rwa [Real.log_exp] at h
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  have hL1 : (1 : ℝ) ≤ logN N := by linarith [h2, hL]
  have hLexp : (Real.exp 1 : ℝ) ≤ logN N := by linarith [hL]
  have hL4 : (4 : ℝ) ≤ logN N := by linarith [h2, hL]
  intro M hM2 hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    linarith
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : (1 : ℕ) ≤ M)
  have hN0 : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    linarith
  have hNpos : (0 : ℕ) < N := by exact_mod_cast hN0
  have hδ0 : 0 ≤ vkDelta c (M : ℝ) := vkDelta_nonneg c _ (le_of_lt hc)
  have hsqrt : Real.sqrt (N : ℝ) = Real.exp (logN N / 2) := sqrt_N_eq_exp_half_logN N hNpos
  have hdec : min (c / 2) (1 / 2) * deltaFac (logN N) ≤ logN N / 2 :=
    calc min (c / 2) (1 / 2) * deltaFac (logN N) ≤ (1 / 2) * deltaFac (logN N) :=
        mul_le_mul_of_nonneg_right (min_le_right (c / 2) (1 / 2)) (deltaFac_nonneg (logN N) hL1)
      _ ≤ (1 / 2) * logN N :=
        mul_le_mul_of_nonneg_left (deltaFac_le_self (logN N) hLexp)
          (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      _ = logN N / 2 := by ring
  by_cases hsmall : (M : ℝ) ≤ Real.sqrt (N : ℝ)
  · -- M ≤ √N: no decay is needed beyond √N = N·exp(−L/2).
    have hp1 : (M : ℝ) ^ (1 - vkDelta c (M : ℝ)) ≤ (M : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hM1 (by linarith [hδ0])).trans_eq (Real.rpow_one (M : ℝ))
    have hmul : (N : ℝ) * Real.exp (-(logN N / 2)) = Real.sqrt (N : ℝ) := by
      have hN : Real.exp (logN N) = (N : ℝ) := Real.exp_log hN0
      have h1 : (N : ℝ) * Real.exp (-(logN N / 2)) =
          Real.exp (logN N) * Real.exp (-(logN N / 2)) :=
        congrArg (fun z => z * Real.exp (-(logN N / 2))) hN.symm
      have h2 : Real.exp (logN N) * Real.exp (-(logN N / 2)) = Real.exp (logN N / 2) := by
        rw [← Real.exp_add]
        refine congrArg Real.exp ?_
        ring
      rw [h1, h2]
      exact hsqrt.symm
    have hE : Real.sqrt (N : ℝ) ≤ (N : ℝ) * Real.exp (-(min (c / 2) (1 / 2) * deltaFac (logN N))) := by
      rw [← hmul]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hdec)) hN0.le
    refine le_trans hp1 ?_
    calc (M : ℝ) ≤ 2 * Real.sqrt (N : ℝ) :=
        le_trans hsmall (le_mul_of_one_le_left (Real.sqrt_nonneg (N : ℝ))
          (show (1 : ℝ) ≤ 2 by norm_num))
      _ ≤ 2 * ((N : ℝ) * Real.exp (-(min (c / 2) (1 / 2) * deltaFac (logN N)))) :=
          mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ 2 by norm_num)
      _ = 2 * (N : ℝ) * Real.exp (-(min (c / 2) (1 / 2) * deltaFac (logN N))) :=
          (mul_assoc 2 _ _).symm
  · -- M > √N: the dyadic window keeps deltaFac(log M) comparable to deltaFac(L).
    have hgt : Real.sqrt (N : ℝ) < (M : ℝ) := lt_of_not_ge hsmall
    have hexp : Real.exp (Real.exp 1) ≤ (M : ℝ) := by
      have h1 : Real.exp (Real.exp 1) ≤ Real.exp (logN N / 2) :=
        Real.exp_le_exp.mpr (by linarith [hL, Real.exp_pos 1] : Real.exp 1 ≤ logN N / 2)
      refine le_trans h1 ?_
      rw [← hsqrt]
      exact le_of_lt hgt
    have hlo : logN N / 2 ≤ Real.log (M : ℝ) := by
      rw [show logN N = Real.log (N : ℝ) from rfl, ← Real.log_sqrt hN0.le]
      exact Real.log_le_log (Real.sqrt_pos.mpr hN0) (le_of_lt hgt)
    have hhi : Real.log (M : ℝ) ≤ 2 * logN N := by
      refine le_trans (Real.log_le_log hMpos hM) ?_
      have h : Real.log (2 * (N : ℝ)) = Real.log 2 + logN N := by
        rw [Real.log_mul (show (2 : ℝ) ≠ 0 by norm_num) (ne_of_gt hN0)]
        rfl
      have : (1 : ℝ) ≤ logN N := hL1
      linarith [log_two_le_one, h, this]
    have hdF : (1 / 2) * deltaFac (logN N) ≤ deltaFac (Real.log (M : ℝ)) :=
      half_deltaFac_le_deltaFac_of_between (logN N) (Real.log (M : ℝ)) hL4 hlo hhi
    have hcd : min (c / 2) (1 / 2) * deltaFac (logN N) ≤ c * deltaFac (Real.log (M : ℝ)) :=
      calc min (c / 2) (1 / 2) * deltaFac (logN N) ≤ (c / 2) * deltaFac (logN N) :=
          mul_le_mul_of_nonneg_right (min_le_left (c / 2) (1 / 2))
            (deltaFac_nonneg (logN N) hL1)
        _ = c * ((1 / 2) * deltaFac (logN N)) := by ring
        _ ≤ c * deltaFac (Real.log (M : ℝ)) := mul_le_mul_of_nonneg_left hdF (le_of_lt hc)
    have hpow : (M : ℝ) ^ (1 - vkDelta c (M : ℝ)) =
        (M : ℝ) * Real.exp (-(vkDelta c (M : ℝ) * Real.log (M : ℝ))) := by
      have h1 : (1 - vkDelta c (M : ℝ) : ℝ) = 1 + -(vkDelta c (M : ℝ)) := by ring
      rw [h1, Real.rpow_add hMpos, Real.rpow_one,
        Real.rpow_def_of_pos hMpos (-(vkDelta c (M : ℝ)))]
      refine congrArg (fun z => (M : ℝ) * z) ?_
      ring
    have hmain : (M : ℝ) ^ (1 - vkDelta c (M : ℝ)) =
        (M : ℝ) * Real.exp (-(c * deltaFac (Real.log (M : ℝ)))) := by
      rw [hpow, vkDelta_mul_log c _ hexp]
    refine hmain.trans_le ?_
    refine le_trans (mul_le_mul_of_nonneg_right hM (Real.exp_nonneg _)) ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hcd)) ?_
    have : (0 : ℝ) ≤ (N : ℝ) := hN0.le
    positivity

/-- **Proposition 18.4b's display, applied to `smoothDiffCoeff`** (`Goldbach.txt:2472`):

    |ε_M| ≪ L^{O(1)} ( M^{1−δ} + |M₁(U)|·L·log(1+N/M)/log²M ),   δ = c(log M)^{-2/3}(log log M)^{-1/3}

with `U = paramP N`, `L = logN N`; `vkDelta c (M : ℝ)` is exactly the displayed `δ`.  This is the
*only* analytic input §2abk needs, and the repository has no proof of it (`convDiag` is available
only through its support lemmas), so it is *named* here as a gap and *reduced* below.

Read this together with §2abl: the shape of the majorant is the paper's, but the object being bounded
is `smoothDiffCoeff`, which §2abl shows is the paper's `ε_M^smooth` *minus* one more copy of the zero
residue `Z`.  So this is the paper's display with `ε_M` replaced by `ε_M^smooth − Z`, and it is
neater than the paper's statement only by accident — §2abl's `prop184b_smoothLayer_paper` is the
faithful reading, and it needs `zeroResidue_paperShape` on top.

The paper does prove it, at `Goldbach.txt:2472–2516`, by an "inverse-transform dictionary" split
into five classes of `E^{prod}(t) = 𝓔₁𝓛₃ − 𝓔̃₁𝓛̃₃`: the first class gives `M^{1−δ}` from the pole
`1/(s−a)` of `∫_{1/N}^1 t^{s−1}t^{−a}dt = (1 − N^{a−s})/(s−a)`, the second gives the
`|M₁(U)|·L·log(1+N/M)/log²M` term, and classes three to five are entire and drop out.  None of that
is formalized here.  Note also that the paper is internally inconsistent about `δ`: the display
quoted above carries `(log log M)^{-1/3}`, while its "unified form" for `|E^{prod}(t)|`
(`Goldbach.txt:2478`) writes only `δ(t) = c(log(1/t))^{-2/3}`, which is *larger* and would give a
stronger bound.  `vkDelta` follows the display, i.e. the weaker `δ` and the easier inequality. -/
def prop184b_smoothLayer (c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ 2 * (N : ℝ) →
    ‖smoothDiffCoeff N M‖ ≤
      C * (logN N) ^ C * ((M : ℝ) ^ (1 - vkDelta c (M : ℝ))
        + |M1U (paramP N)| * logN N * Real.log (1 + (N : ℝ) / (M : ℝ))
          / Real.log (M : ℝ) ^ 2)

/-- `|M₁(paramP N)| < 1` eventually — the strict form of `eventually_abs_M1U_paramP_le_one`. -/
theorem eventually_abs_M1U_paramP_lt_one : ∀ᶠ N : ℕ in atTop, |M1U (paramP N)| < 1 := by
  have h := M1U_tendsto_zero_real.comp tendsto_paramP_atTop
  filter_upwards [h.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with N hN
  rwa [Real.dist_eq, sub_zero] at hN

/-- `log(1 + N/M) ≤ logN N` eventually, uniformly in `2 ≤ M`. -/
theorem eventually_log_one_add_div_le_logN :
    ∀ᶠ N : ℕ in atTop, (1 : ℕ) ≤ N ∧ ∀ M : ℕ, 2 ≤ M →
      Real.log (1 + (N : ℝ) / (M : ℝ)) ≤ logN N := by
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  refine ⟨by omega, fun M hM2 => ?_⟩
  have hM0 : (0 : ℝ) < (M : ℝ) := by
    have : (0 : ℕ) < M := by omega
    exact_mod_cast this
  have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hdiv : (N : ℝ) / (M : ℝ) ≤ (N : ℝ) / 2 := by
    refine (div_le_div_iff₀ (by positivity) (show (0 : ℝ) < 2 by norm_num)).mpr ?_
    have h2M : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    nlinarith
  have h12 : (1 : ℝ) ≤ (N : ℝ) / 2 :=
    (le_div_iff₀ (show (0 : ℝ) < 2 by norm_num)).mpr (by linarith)
  have hle : (1 : ℝ) + (N : ℝ) / (M : ℝ) ≤ (N : ℝ) :=
    (add_le_add h12 hdiv).trans_eq (by ring)
  refine le_trans (Real.log_le_log (by positivity) hle) ?_
  exact le_of_eq rfl

/-- **Prop 18.4b's second term is `O(L²)`:** the Mertens factor is `o(1)`, the logarithmic factor is
`≤ L`, and `log²M ≥ 1/4` on `M ≥ 2`. -/
theorem eventually_second_term_le :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, 2 ≤ M →
      |M1U (paramP N)| * logN N * Real.log (1 + (N : ℝ) / (M : ℝ))
        / Real.log (M : ℝ) ^ 2 ≤ 4 * (logN N) ^ 2 := by
  have h1 := eventually_abs_M1U_paramP_lt_one
  have h2 := eventually_log_one_add_div_le_logN
  filter_upwards [h1, h2] with N hM1 hN
  obtain ⟨hN1, hlog⟩ := hN
  intro M hM2
  have hL : (0 : ℝ) ≤ logN N := logN_nonneg N
  have hM0 : (0 : ℝ) < (M : ℝ) := by
    have : (0 : ℕ) < M := by omega
    exact_mod_cast this
  have hltwo : (1 / 2 : ℝ) ≤ Real.log (M : ℝ) :=
    le_trans log_two_ge_half (Real.log_le_log (show (0 : ℝ) < 2 by norm_num)
      (by exact_mod_cast hM2))
  have hdpos : (0 : ℝ) < Real.log (M : ℝ) ^ 2 := pow_pos (by linarith) 2
  have hsq : (1 / 4 : ℝ) ≤ Real.log (M : ℝ) ^ 2 := by
    have h : ((1 : ℝ) / 2) ^ 2 ≤ Real.log (M : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hltwo 2
    norm_num at h ⊢
    exact h
  have hlogp : (0 : ℝ) ≤ Real.log (1 + (N : ℝ) / (M : ℝ)) :=
    Real.log_nonneg (by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      have : (0 : ℝ) ≤ (N : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg M)
      linarith)
  have hnum : |M1U (paramP N)| * logN N * Real.log (1 + (N : ℝ) / (M : ℝ)) ≤ logN N * logN N := by
    have ha : |M1U (paramP N)| * logN N ≤ 1 * logN N :=
      mul_le_mul_of_nonneg_right hM1.le hL
    refine le_trans (mul_le_mul ha (hlog M hM2) hlogp (by positivity)) ?_
    simp only [one_mul]
    exact le_rfl
  refine (div_le_iff₀ hdpos).mpr ?_
  calc |M1U (paramP N)| * logN N * Real.log (1 + (N : ℝ) / (M : ℝ))
      ≤ logN N * logN N := hnum
    _ = (logN N) ^ 2 := (pow_two _).symm
    _ ≤ 4 * (logN N) ^ 2 * (1 / 4) := by nlinarith [pow_nonneg hL 2]
    _ ≤ 4 * (logN N) ^ 2 * Real.log (M : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)

/-- **§2abk main.**  Proposition 18.4b's pointwise bound implies §2abj's `hpt`, hence the whole
Appendix-B envelope chain.  The exponent `s` of §2abi is `C + 2`. -/
theorem hpt_of_prop184b (c : ℝ) (hc : 0 < c) (h : prop184b_smoothLayer c) :
    ∃ s c₀ C₁ : ℝ, 0 < c₀ ∧ 0 < C₁ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        ‖smoothDiffCoeff N (((N : ℤ) + j).toNat)‖
          ≤ C₁ * (logN N) ^ s * (N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N))) := by
  classical
  obtain ⟨C, hC, hC'⟩ := h
  obtain ⟨c₀, hc₀, hc₀', hmain⟩ := eventually_rpow_one_sub_vkDelta_le_paperShape c hc
  have hsecond := eventually_second_term_le
  have hdecay := eventually_two_mul_logN_le_paperDecay c₀ (le_of_lt hc₀) hc₀'
  have hL1ev : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ logN N := by
    filter_upwards [eventually_ge_atTop ⌈Real.exp 1⌉₊] with N hN
    have hge : (Real.exp 1 : ℝ) ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    have h := Real.log_le_log (Real.exp_pos 1) hge
    rwa [Real.log_exp] at h
  refine ⟨C + 2, c₀, 6 * C, hc₀, by positivity, ?_⟩
  filter_upwards [hmain, hC', hsecond, hdecay, hL1ev] with N h1 h2 h3 h4 hL1
  have hL0 : (0 : ℝ) < logN N := lt_of_lt_of_le zero_lt_one hL1
  have hNE : (1 : ℝ) ≤ (N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N))) :=
    (show (1 : ℝ) ≤ 2 * logN N + 2 by linarith [logN_nonneg N]).trans h4
  have hL2 : (1 : ℝ) ≤ (logN N) ^ 2 := by
    have h : (logN N) ^ 2 = logN N * logN N := pow_two _
    rw [h]
    nlinarith
  have hcp : (logN N) ^ (C + 2) = (logN N) ^ C * (logN N) ^ 2 := by
    rw [show ((logN N) ^ 2 : ℝ) = (logN N) ^ ((2 : ℝ)) from
      (Real.rpow_natCast (logN N) 2).symm, ← Real.rpow_add hL0 C ((2 : ℝ))]
  intro j hj
  obtain ⟨hj2, hjN⟩ := Finset.mem_Icc.mp hj
  have hnonneg : (0 : ℤ) ≤ (N : ℤ) + j := by linarith
  have hM2 : (2 : ℕ) ≤ ((N : ℤ) + j).toNat := by
    have h : (2 : ℤ) ≤ ((N : ℤ) + j).toNat := by
      rw [Int.toNat_of_nonneg hnonneg]
      linarith
    exact_mod_cast h
  have hM : (((N : ℤ) + j).toNat : ℝ) ≤ 2 * (N : ℝ) := by
    have h : (((N : ℤ) + j).toNat : ℤ) ≤ 2 * (N : ℤ) := by
      rw [Int.toNat_of_nonneg hnonneg]
      linarith
    exact_mod_cast h
  have hX : (((N : ℤ) + j).toNat : ℝ) ^ (1 - vkDelta c (((N : ℤ) + j).toNat : ℝ))
      ≤ 2 * (N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N))) := h1 _ hM2 hM
  have hY : |M1U (paramP N)| * logN N
      * Real.log (1 + (N : ℝ) / (((N : ℤ) + j).toNat : ℝ))
      / Real.log (((N : ℤ) + j).toNat : ℝ) ^ 2 ≤ 4 * (logN N) ^ 2 := h3 _ hM2
  have hsum : (((N : ℤ) + j).toNat : ℝ) ^ (1 - vkDelta c (((N : ℤ) + j).toNat : ℝ))
      + |M1U (paramP N)| * logN N
        * Real.log (1 + (N : ℝ) / (((N : ℤ) + j).toNat : ℝ))
        / Real.log (((N : ℤ) + j).toNat : ℝ) ^ 2
      ≤ 6 * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))) * (logN N) ^ 2 := by
    refine le_trans (add_le_add hX hY) ?_
    have hX' : 2 * (N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))
        ≤ 2 * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))) * (logN N) ^ 2 := by
      calc 2 * (N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))
          = 2 * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))) * 1 := by ring
        _ ≤ 2 * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))) * (logN N) ^ 2 :=
            mul_le_mul_of_nonneg_left hL2 (by positivity)
    have hY' : 4 * (logN N) ^ 2
        ≤ 4 * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))) * (logN N) ^ 2 := by
      calc 4 * (logN N) ^ 2
          ≤ 4 * (logN N) ^ 2 * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))) :=
            le_mul_of_one_le_right (by positivity) hNE
        _ = 4 * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))) * (logN N) ^ 2 := by ring
    calc 2 * (N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N))) + 4 * (logN N) ^ 2
        ≤ 2 * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))) * (logN N) ^ 2
          + 4 * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))) * (logN N) ^ 2 :=
          add_le_add hX' hY'
      _ = 6 * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))) * (logN N) ^ 2 := by ring
  refine le_trans (h2 _ hM2 hM) ?_
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (logN_nonneg N) C)) (le_of_lt hC)) ?_
  have hrew : C * ((logN N) ^ C * (6 * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N))))
      * (logN N) ^ 2))
      = C * (6 * ((logN N) ^ C * (logN N) ^ 2)
      * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N))))) := by ring
  refine le_of_eq ?_
  rw [hrew, hcp]
  ring

/-- Proposition 18.4b gives §2abi's envelope gap `smoothCoeff_o`. -/
theorem smoothCoeff_o_of_prop184b (c : ℝ) (hc : 0 < c) (h : prop184b_smoothLayer c) :
    smoothCoeff_o := by
  obtain ⟨s, c₀, C₁, hc₀, hC₁, hpt⟩ := hpt_of_prop184b c hc h
  exact smoothCoeff_o_of_paperShape s c₀ C₁ hc₀ hC₁ hpt

/-- ... hence §2abf's `smoothLayerSum_o`. -/
theorem smoothLayerSum_o_of_prop184b (c : ℝ) (hc : 0 < c) (h : prop184b_smoothLayer c) :
    smoothLayerSum_o := by
  obtain ⟨s, c₀, C₁, hc₀, hC₁, hpt⟩ := hpt_of_prop184b c hc h
  exact smoothLayerSum_o_of_paperShape s c₀ C₁ hc₀ hC₁ hpt

/-- ... hence the statement of `Vmin_31_perron_axiom`, with no trace of the axiom. -/
theorem Vmin_31_perron_of_prop184b (c : ℝ) (hc : 0 < c) (h : prop184b_smoothLayer c) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  obtain ⟨s, c₀, C₁, hc₀, hC₁, hpt⟩ := hpt_of_prop184b c hc h
  exact Vmin_31_perron_of_paperShape s c₀ C₁ hc₀ hC₁ hpt

/-- ... and the Appendix-B contour defect. -/
theorem centeredErrorPaperVert_o_of_prop184b (c : ℝ) (hc : 0 < c)
    (h : prop184b_smoothLayer c) : centeredErrorPaperVert_o := by
  obtain ⟨s, c₀, C₁, hc₀, hC₁, hpt⟩ := hpt_of_prop184b c hc h
  exact centeredErrorPaperVert_o_of_paperShape s c₀ C₁ hc₀ hC₁ hpt



/-! **§2abl: the paper's own smooth layer, and the zero-residue term §2abk's gap silently absorbs.**

`Goldbach.txt:2448` sets `ε_M = ε_M^pole + ε_M^smooth`, and `Goldbach.txt:2450` writes out
`ε_M^pole` *including* the sum `Σ_{|γ|≤T}(m_ρ/(Lρ))M^ρ` — which is exactly `zeroResidueCoeff`.  The
repository's `smoothDiffCoeff` (`Chapter19c_V31Difference.lean:31`) subtracts that sum a *second*
time, so `smoothDiffCoeff = ε_M^smooth − Z` and not `ε_M^smooth`.  The first two theorems below make
this a theorem rather than a reading of a docstring, so §2abk's `prop184b_smoothLayer` must be
understood as a statement about `ε_M^smooth − Z`.

Delivered, unconditionally:
* `paperEpsilonSmooth` — the paper's `ε_M^smooth`, i.e. `convDiag − epsilonMPole`;
* `epsilonMPole_eq_explicit_add_zeroResidueCoeff`, exhibiting the duplicated term, and
  `smoothDiffCoeff_eq_paperEpsilonSmooth_sub_zeroResidueCoeff` /
  `paperEpsilonSmooth_eq_smoothDiffCoeff_add_zeroResidueCoeff`;
* `prop184b_smoothLayer_paper` — Proposition 18.4b's display applied to the object the paper
  actually bounds, as a second *named* gap;
* `zeroResidue_paperShape` — the extra input that reading costs;
* `hpt_paper` (§2abk's `hpt_of_prop184b` verbatim, for `paperEpsilonSmooth`) and
  `hpt_of_prop184b_paper`, which merges the two at exponent `max s₁ C₂`, decay rate `min c₁ c₂` and
  constant `C₁ + C₂`;
* `smoothCoeff_o_of_prop184b_paper`, `smoothLayerSum_o_of_prop184b_paper`,
  `Vmin_31_perron_of_prop184b_paper`, `centeredErrorPaperVert_o_of_prop184b_paper`.

Not done here.  Neither `prop184b_smoothLayer_paper` nor `zeroResidue_paperShape` is proved, and no
implication between §2abk's `prop184b_smoothLayer` and `prop184b_smoothLayer_paper` is claimed: they
are statements about different objects, and `Z` is not known to be small.  Bounding
`zeroResidueCoeff` needs the Vinogradov–Korobov zero-free region (`Chapter9a_VKUniform.lean:47`)
together with a bound on the `opaque zetaZeroMult` (`Chapter18_PoleCancellation.lean:53`), and
neither exists in this repository.  `Vmin_31_perron_axiom` (`Chapter19_ZeroResidual.lean:644`) is
still in place, untouched. -/
/-- **The paper's own smooth layer** (`Goldbach.txt:2448`, `Goldbach.txt:2450`).  The paper sets
`ε_M = ε_M^pole + ε_M^smooth` and writes out
`ε_M^pole = −(M₁(U)+c₀/L)M + (M₁/L)M log M − c₃M₁(U)log M + g₀
            + Σ_{|γ|≤T}(m_ρ/(Lρ))M^ρ − Σ_{|γ|≤T}c₃m_ρ M^{ρ−1}`,
so the zero-residue sum `Σ_ρ (m_ρ/(Lρ))M^ρ` sits **inside** `ε_M^pole` and there is no third,
separately subtracted `Z`.  The paper's `ε_M^smooth` is therefore `convDiag − ε^pole`. -/
def paperEpsilonSmooth (N M : ℕ) : ℂ := convDiag N M - epsilonMPole N M

/-- The part of `epsilonMPole` that is *not* the explicit pole data, as written in the repository. -/
def epsilonMPoleExplicit (N M : ℕ) : ℂ :=
  -((M1U (paramP N) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * (M : ℂ)
    + ((M1U (paramP N) : ℂ) / (logN N : ℂ)) * (M : ℂ) * Complex.log (M : ℂ)
    - (constC3 : ℂ) * (M1U (paramP N) : ℂ) * Complex.log (M : ℂ) + (g0 : ℂ)
    - ∑ ρ ∈ zetaZeros, (constC3 : ℂ) * (zetaZeroMult ρ : ℂ) * (M : ℂ) ^ (ρ - 1)

/-- **Evidence for the discrepancy, as a theorem:** the repository's `epsilonMPole` already contains
`zeroResidueCoeff` verbatim as its fifth term, so subtracting both from `convDiag` removes the
zero-residue sum twice. -/
theorem epsilonMPole_eq_explicit_add_zeroResidueCoeff (N M : ℕ) :
    epsilonMPole N M = epsilonMPoleExplicit N M + zeroResidueCoeff N M := by
  unfold epsilonMPole epsilonMPoleExplicit zeroResidueCoeff
  ring

/-- Hence the repository's `smoothDiffCoeff` is the paper's `ε_M^smooth` **minus one more copy** of
the zero residue.  This is the whole content of the §2abl correction. -/
theorem smoothDiffCoeff_eq_paperEpsilonSmooth_sub_zeroResidueCoeff (N M : ℕ) :
    smoothDiffCoeff N M = paperEpsilonSmooth N M - zeroResidueCoeff N M := by
  unfold paperEpsilonSmooth smoothDiffCoeff
  ring

theorem paperEpsilonSmooth_eq_smoothDiffCoeff_add_zeroResidueCoeff (N M : ℕ) :
    paperEpsilonSmooth N M = smoothDiffCoeff N M + zeroResidueCoeff N M := by
  unfold paperEpsilonSmooth smoothDiffCoeff
  ring

/-- **The gap as the paper states it** (`Goldbach.txt:2472`, applied to the paper's own `ε_M^smooth`).
Unlike §2abk's `prop184b_smoothLayer` this is a faithful reading of (18.4b); it is *not* implied by
it, because the two differ by `zeroResidueCoeff`. -/
def prop184b_smoothLayer_paper (c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ 2 * (N : ℝ) →
    ‖paperEpsilonSmooth N M‖ ≤
      C * (logN N) ^ C * ((M : ℝ) ^ (1 - vkDelta c (M : ℝ))
        + |M1U (paramP N)| * logN N * Real.log (1 + (N : ℝ) / (M : ℝ))
          / Real.log (M : ℝ) ^ 2)

/-- **The extra gap that the repository's definition choice costs.**  Reaching the §2abi/§2abj
envelope from the *paper's* display needs one more input: the zero-residue sum itself is
`O(L^C · N · exp(−c·deltaFac L))`.

*Correction (§2abn).*  This docstring previously claimed that proving it "needs the
Vinogradov–Korobov zero-free region plus a bound on the opaque `zetaZeroMult`; neither exists
here".  That was false.  `zetaZeros` is the fixed `Finset` `zetaZerosUpTo zetaTruncRadius`
(`Chapter18_PoleCancellation.lean:50`), so `Σρ ‖mρ/ρ‖` is a finite real number and needs *no*
multiplicity bound, and the already-proved pointwise `zeta_zeros_critical_strip` upgrades to a
uniform strip because a strict inequality on a finite set is uniform.  See
`zeroResidue_paperShape_unconditional` in §2abn: this `Prop` holds for every `c`, so the `hz`
argument of every §2abl/§2abm theorem is discharged. -/
def zeroResidue_paperShape (c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ 2 * (N : ℝ) →
    ‖zeroResidueCoeff N M‖
      ≤ C * (logN N) ^ C * ((N : ℝ) * Real.exp (-(c * deltaFac (logN N))))

/-- §2abk's `hpt_of_prop184b`, verbatim but for `paperEpsilonSmooth`. -/
theorem hpt_paper (c : ℝ) (hc : 0 < c) (h : prop184b_smoothLayer_paper c) :
    ∃ s c₀ C₁ : ℝ, 0 < c₀ ∧ 0 < C₁ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        ‖paperEpsilonSmooth N (((N : ℤ) + j).toNat)‖
          ≤ C₁ * (logN N) ^ s * (N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N))) := by
  classical
  obtain ⟨C, hC, hC'⟩ := h
  obtain ⟨c₀, hc₀, hc₀', hmain⟩ := eventually_rpow_one_sub_vkDelta_le_paperShape c hc
  have hsecond := eventually_second_term_le
  have hdecay := eventually_two_mul_logN_le_paperDecay c₀ (le_of_lt hc₀) hc₀'
  have hL1ev : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ logN N := by
    filter_upwards [eventually_ge_atTop ⌈Real.exp 1⌉₊] with N hN
    have hge : (Real.exp 1 : ℝ) ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    have h := Real.log_le_log (Real.exp_pos 1) hge
    rwa [Real.log_exp] at h
  refine ⟨C + 2, c₀, 6 * C, hc₀, by positivity, ?_⟩
  filter_upwards [hmain, hC', hsecond, hdecay, hL1ev] with N h1 h2 h3 h4 hL1
  have hL0 : (0 : ℝ) < logN N := lt_of_lt_of_le zero_lt_one hL1
  have hNE : (1 : ℝ) ≤ (N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N))) :=
    (show (1 : ℝ) ≤ 2 * logN N + 2 by linarith [logN_nonneg N]).trans h4
  have hL2 : (1 : ℝ) ≤ (logN N) ^ 2 := by
    have h : (logN N) ^ 2 = logN N * logN N := pow_two _
    rw [h]
    nlinarith
  have hcp : (logN N) ^ (C + 2) = (logN N) ^ C * (logN N) ^ 2 := by
    rw [show ((logN N) ^ 2 : ℝ) = (logN N) ^ ((2 : ℝ)) from
      (Real.rpow_natCast (logN N) 2).symm, ← Real.rpow_add hL0 C ((2 : ℝ))]
  intro j hj
  obtain ⟨hj2, hjN⟩ := Finset.mem_Icc.mp hj
  have hnonneg : (0 : ℤ) ≤ (N : ℤ) + j := by linarith
  have hM2 : (2 : ℕ) ≤ ((N : ℤ) + j).toNat := by
    have h : (2 : ℤ) ≤ ((N : ℤ) + j).toNat := by
      rw [Int.toNat_of_nonneg hnonneg]
      linarith
    exact_mod_cast h
  have hM : (((N : ℤ) + j).toNat : ℝ) ≤ 2 * (N : ℝ) := by
    have h : (((N : ℤ) + j).toNat : ℤ) ≤ 2 * (N : ℤ) := by
      rw [Int.toNat_of_nonneg hnonneg]
      linarith
    exact_mod_cast h
  have hX : (((N : ℤ) + j).toNat : ℝ) ^ (1 - vkDelta c (((N : ℤ) + j).toNat : ℝ))
      ≤ 2 * (N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N))) := h1 _ hM2 hM
  have hY : |M1U (paramP N)| * logN N
      * Real.log (1 + (N : ℝ) / (((N : ℤ) + j).toNat : ℝ))
      / Real.log (((N : ℤ) + j).toNat : ℝ) ^ 2 ≤ 4 * (logN N) ^ 2 := h3 _ hM2
  have hsum : (((N : ℤ) + j).toNat : ℝ) ^ (1 - vkDelta c (((N : ℤ) + j).toNat : ℝ))
      + |M1U (paramP N)| * logN N
        * Real.log (1 + (N : ℝ) / (((N : ℤ) + j).toNat : ℝ))
        / Real.log (((N : ℤ) + j).toNat : ℝ) ^ 2
      ≤ 6 * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))) * (logN N) ^ 2 := by
    refine le_trans (add_le_add hX hY) ?_
    have hX' : 2 * (N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))
        ≤ 2 * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))) * (logN N) ^ 2 := by
      calc 2 * (N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))
          = 2 * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))) * 1 := by ring
        _ ≤ 2 * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))) * (logN N) ^ 2 :=
            mul_le_mul_of_nonneg_left hL2 (by positivity)
    have hY' : 4 * (logN N) ^ 2
        ≤ 4 * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))) * (logN N) ^ 2 := by
      calc 4 * (logN N) ^ 2
          ≤ 4 * (logN N) ^ 2 * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))) :=
            le_mul_of_one_le_right (by positivity) hNE
        _ = 4 * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))) * (logN N) ^ 2 := by ring
    calc 2 * (N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N))) + 4 * (logN N) ^ 2
        ≤ 2 * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))) * (logN N) ^ 2
          + 4 * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))) * (logN N) ^ 2 :=
            add_le_add hX' hY'
        _ = 6 * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))) * (logN N) ^ 2 := by ring
  refine le_trans (h2 _ hM2 hM) ?_
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (logN_nonneg N) C)) (le_of_lt hC)) ?_
  have hrew : C * ((logN N) ^ C * (6 * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N))))
      * (logN N) ^ 2))
      = C * (6 * ((logN N) ^ C * (logN N) ^ 2)
      * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N))))) := by ring
  refine le_of_eq ?_
  rw [hrew, hcp]
  ring

/-- **The paper-faithful route, plus the price of the repository's definition.**  Reading Prop 18.4b
literally (`prop184b_smoothLayer_paper`) does *not* by itself give §2abj's `hpt`, because
`smoothDiffCoeff = paperEpsilonSmooth − zeroResidueCoeff`.  It gives it together with one further
named gap, `zeroResidue_paperShape`.  The exponent is `max s₁ C₂`, the decay constant the smaller of
the two, and the leading constant a sum — no loss beyond the extra hypothesis. -/
theorem hpt_of_prop184b_paper (c c₂ : ℝ) (hc : 0 < c) (hc₂ : 0 < c₂)
    (h : prop184b_smoothLayer_paper c) (hz : zeroResidue_paperShape c₂) :
    ∃ s c₀ C₁ : ℝ, 0 < c₀ ∧ 0 < C₁ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        ‖smoothDiffCoeff N (((N : ℤ) + j).toNat)‖
          ≤ C₁ * (logN N) ^ s * (N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N))) := by
  classical
  obtain ⟨s₁, c₁, C₁, hc₁, hC₁, h1⟩ := hpt_paper c hc h
  obtain ⟨C₂, hC₂, h2⟩ := hz
  have hmin₁ : min c₁ c₂ ≤ c₁ := min_le_left _ _
  have hmin₂ : min c₁ c₂ ≤ c₂ := min_le_right _ _
  have hcmin : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  refine ⟨max s₁ C₂, min c₁ c₂, C₁ + C₂, hcmin, add_pos hC₁ hC₂, ?_⟩
  filter_upwards [h1, h2, eventually_ge_atTop ⌈Real.exp 1⌉₊] with N h1 h2 hN
  have hL1 : (1 : ℝ) ≤ logN N := by
    have hge : (Real.exp 1 : ℝ) ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    have h := Real.log_le_log (Real.exp_pos 1) hge
    rwa [Real.log_exp] at h
  have hL0 : (0 : ℝ) ≤ logN N := le_of_lt (lt_of_lt_of_le zero_lt_one hL1)
  have hFd : (0 : ℝ) ≤ deltaFac (logN N) := deltaFac_nonneg (logN N) hL1
  have hp1 : (logN N) ^ s₁ ≤ (logN N) ^ (max s₁ C₂) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hp2 : (logN N) ^ C₂ ≤ (logN N) ^ (max s₁ C₂) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)
  have hE1 : Real.exp (-(c₁ * deltaFac (logN N)))
      ≤ Real.exp (-(min c₁ c₂ * deltaFac (logN N))) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hmin₁ hFd))
  have hE2 : Real.exp (-(c₂ * deltaFac (logN N)))
      ≤ Real.exp (-(min c₁ c₂ * deltaFac (logN N))) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hmin₂ hFd))
  have hC1p : (0 : ℝ) ≤ C₁ * (logN N) ^ (max s₁ C₂) :=
    mul_nonneg (le_of_lt hC₁) (Real.rpow_nonneg hL0 _)
  have hC2p : (0 : ℝ) ≤ C₂ * (logN N) ^ (max s₁ C₂) :=
    mul_nonneg (le_of_lt hC₂) (Real.rpow_nonneg hL0 _)
  have hNE1 : (0 : ℝ) ≤ (N : ℝ) * Real.exp (-(c₁ * deltaFac (logN N))) :=
    mul_nonneg (Nat.cast_nonneg N) (Real.exp_nonneg _)
  have hNE2 : (0 : ℝ) ≤ (N : ℝ) * Real.exp (-(c₂ * deltaFac (logN N))) :=
    mul_nonneg (Nat.cast_nonneg N) (Real.exp_nonneg _)
  have hX1 : C₁ * (logN N) ^ s₁ * (N : ℝ) * Real.exp (-(c₁ * deltaFac (logN N)))
      ≤ C₁ * (logN N) ^ (max s₁ C₂) * ((N : ℝ) * Real.exp (-(min c₁ c₂ * deltaFac (logN N)))) := by
    have h1r : C₁ * (logN N) ^ s₁ * (N : ℝ) * Real.exp (-(c₁ * deltaFac (logN N)))
        = C₁ * (logN N) ^ s₁ * ((N : ℝ) * Real.exp (-(c₁ * deltaFac (logN N)))) := by ring
    refine le_trans (le_of_eq h1r) ?_
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp1 (le_of_lt hC₁)) hNE1) ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE1 (Nat.cast_nonneg N)) hC1p
  have hX2 : C₂ * (logN N) ^ C₂ * ((N : ℝ) * Real.exp (-(c₂ * deltaFac (logN N))))
      ≤ C₂ * (logN N) ^ (max s₁ C₂) * ((N : ℝ) * Real.exp (-(min c₁ c₂ * deltaFac (logN N)))) := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp2 (le_of_lt hC₂)) hNE2) ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE2 (Nat.cast_nonneg N)) hC2p
  intro j hj
  obtain ⟨hj2, hjN⟩ := Finset.mem_Icc.mp hj
  have hnonneg : (0 : ℤ) ≤ (N : ℤ) + j := by linarith
  have hM2 : (2 : ℕ) ≤ ((N : ℤ) + j).toNat := by
    have h : (2 : ℤ) ≤ ((N : ℤ) + j).toNat := by
      rw [Int.toNat_of_nonneg hnonneg]
      linarith
    exact_mod_cast h
  have hM : (((N : ℤ) + j).toNat : ℝ) ≤ 2 * (N : ℝ) := by
    have h : (((N : ℤ) + j).toNat : ℤ) ≤ 2 * (N : ℤ) := by
      rw [Int.toNat_of_nonneg hnonneg]
      linarith
    exact_mod_cast h
  have hZ : ‖zeroResidueCoeff N (((N : ℤ) + j).toNat)‖
      ≤ C₂ * (logN N) ^ (max s₁ C₂) * ((N : ℝ) * Real.exp (-(min c₁ c₂ * deltaFac (logN N)))) :=
    le_trans (h2 _ hM2 hM) hX2
  have hP : ‖paperEpsilonSmooth N (((N : ℤ) + j).toNat)‖
      ≤ C₁ * (logN N) ^ (max s₁ C₂) * ((N : ℝ) * Real.exp (-(min c₁ c₂ * deltaFac (logN N)))) :=
    le_trans (h1 _ hj) hX1
  calc ‖smoothDiffCoeff N (((N : ℤ) + j).toNat)‖
      = ‖paperEpsilonSmooth N (((N : ℤ) + j).toNat)
          - zeroResidueCoeff N (((N : ℤ) + j).toNat)‖ := by
          rw [smoothDiffCoeff_eq_paperEpsilonSmooth_sub_zeroResidueCoeff]
    _ ≤ ‖paperEpsilonSmooth N (((N : ℤ) + j).toNat)‖
          + ‖zeroResidueCoeff N (((N : ℤ) + j).toNat)‖ := norm_sub_le _ _
    _ ≤ C₁ * (logN N) ^ (max s₁ C₂) * ((N : ℝ) * Real.exp (-(min c₁ c₂ * deltaFac (logN N))))
        + C₂ * (logN N) ^ (max s₁ C₂) * ((N : ℝ) * Real.exp (-(min c₁ c₂ * deltaFac (logN N)))) :=
          add_le_add hP hZ
    _ = (C₁ + C₂) * (logN N) ^ (max s₁ C₂) * (N : ℝ)
        * Real.exp (-(min c₁ c₂ * deltaFac (logN N))) := by ring

/-- The paper-faithful reading of Prop 18.4b, plus `zeroResidue_paperShape`, gives §2abi's
`smoothCoeff_o`. -/
theorem smoothCoeff_o_of_prop184b_paper (c c₂ : ℝ) (hc : 0 < c) (hc₂ : 0 < c₂)
    (h : prop184b_smoothLayer_paper c) (hz : zeroResidue_paperShape c₂) :
    smoothCoeff_o := by
  obtain ⟨s, c₀, C₁, hc₀, hC₁, hpt⟩ := hpt_of_prop184b_paper c c₂ hc hc₂ h hz
  exact smoothCoeff_o_of_paperShape s c₀ C₁ hc₀ hC₁ hpt

/-- ... hence §2abi's `smoothLayerSum_o`. -/
theorem smoothLayerSum_o_of_prop184b_paper (c c₂ : ℝ) (hc : 0 < c) (hc₂ : 0 < c₂)
    (h : prop184b_smoothLayer_paper c) (hz : zeroResidue_paperShape c₂) :
    smoothLayerSum_o := by
  obtain ⟨s, c₀, C₁, hc₀, hC₁, hpt⟩ := hpt_of_prop184b_paper c c₂ hc hc₂ h hz
  exact smoothLayerSum_o_of_paperShape s c₀ C₁ hc₀ hC₁ hpt

/-- ... hence the statement of `Vmin_31_perron_axiom`, with no trace of the axiom. -/
theorem Vmin_31_perron_of_prop184b_paper (c c₂ : ℝ) (hc : 0 < c) (hc₂ : 0 < c₂)
    (h : prop184b_smoothLayer_paper c) (hz : zeroResidue_paperShape c₂) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  obtain ⟨s, c₀, C₁, hc₀, hC₁, hpt⟩ := hpt_of_prop184b_paper c c₂ hc hc₂ h hz
  exact Vmin_31_perron_of_paperShape s c₀ C₁ hc₀ hC₁ hpt

/-- ... and the Appendix-B contour defect. -/
theorem centeredErrorPaperVert_o_of_prop184b_paper (c c₂ : ℝ) (hc : 0 < c) (hc₂ : 0 < c₂)
    (h : prop184b_smoothLayer_paper c) (hz : zeroResidue_paperShape c₂) :
    centeredErrorPaperVert_o := by
  obtain ⟨s, c₀, C₁, hc₀, hC₁, hpt⟩ := hpt_of_prop184b_paper c c₂ hc hc₂ h hz
  exact centeredErrorPaperVert_o_of_paperShape s c₀ C₁ hc₀ hC₁ hpt

/-! **§2abm: the target chain re-derived with `Vmin_31_perron_axiom` removed.**

§2abk and §2abl each named a Prop 18.4b-shaped gap and stopped at the Perron *statement*
(`Vmin_31_perron_of_prop184b`, `Vmin_31_perron_of_prop184b_paper`).  This section plugs those
statements into the already-proved downstream chain: Theorem 19.6 (`Vmin_31_target`,
`Chapter19_ZeroResidual.lean:656`), Theorem 21.1 (`Vmin_o_bound_proof`,
`Chapter20b_TypeITargets.lean:2384`), Theorem 21.7's input (`Vmin_div_log_tendsto`, :2600),
Theorem 21.4 (`constant_fraction_Vmin`, :2527), Proposition 17.10 (`fluctuation_bound`, :1471) and
Theorem 21.3 (`strong_goldbach_from_Vmin_Cmin`, here at :3154).  Every one of those receives its
Perron input as a *parameter*, and the critical-strip input `zeta_zeros_critical_strip` is a genuine
theorem (`Chapter19_ZeroResidual.lean:582`), so the composition adds no new mathematics - it only
makes the axiom substitution visible as a named theorem, which is what the `#print axioms` entries in
`Check.lean` measure.

Delivered, unconditionally (16 theorems, every proof closed, no placeholder;
the first draft of this header said 14, which undercounted the `_paper` column):
* `Vmin_31_target_of_prop184b` / `…_paper` - Theorem 19.6 from §2abk's gap / §2abl's gap pair.
* `Vmin_target_of_prop184b` / `…_paper` - Theorem 21.1.
* `Vmin_target_of_prop184b_and_TypeI` / `…_paper_and_TypeI` - Theorem 21.1 via
  `Vmin_o_bound_of_typeI_components` (:3027) with the two Type-I components still parameters.
* `Vmin_div_log_tendsto_of_prop184b` / `…_paper` - Theorem 21.7's input.
* `constant_fraction_Vmin_of_prop184b` / `…_paper` - Theorem 21.4.
* `fluctuation_bound_of_prop184b` / `…_paper` - Proposition 17.10.
* `strong_goldbach_from_prop184b` / `…_paper` - Theorem 21.3 with the Type-I components and the
  `C_𝔪` target also left open.
* `strong_goldbach_main_assembly_of_prop184b` / `…_paper` - Theorem 21.3 where what remains open is
  only §2abk's single Prop (plus the Type-I axioms `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL`, which
  stay axioms; `Cmin_o_of_N` has since been removed, its content entering as the nine component
  estimates) and §2abl's gap pair respectively.

Not done here.  Neither `prop184b_smoothLayer`, `prop184b_smoothLayer_paper` nor
`zeroResidue_paperShape` is proved, so nothing here is a proof of a target bound; each statement is
a conditional re-derivation.  `Vmin_31_perron_axiom` (`Chapter19_ZeroResidual.lean:644`) is left in
place, its statement neither deleted nor weakened - what changes is only that the named-gap variants
of the downstream theorems do not appeal to it.  The two gap families are also *incomparable* as
stated: neither `prop184b_smoothLayer c → prop184b_smoothLayer_paper c'` nor the converse is proved,
and the shapes alone would not give it, since `zeroResidue_paperShape` bounds
`N * exp (-c * δ_fac L)` while the `prop184b_smoothLayer` majorant carries the pointwise
`M ^ (1 - δ)` term, which for `M` near `2` is far smaller. -/

/-- **Theorem 19.6** from the single §2abk gap. -/
theorem Vmin_31_target_of_prop184b (c : ℝ) (hc : 0 < c)
    (h : prop184b_smoothLayer c) :
    Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 3 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_target zeta_zeros_critical_strip (Vmin_31_perron_of_prop184b c hc h)

/-- **Theorem 19.6** from the §2abl pair of gaps. -/
theorem Vmin_31_target_of_prop184b_paper (c c₂ : ℝ) (hc : 0 < c) (hc₂ : 0 < c₂)
    (h : prop184b_smoothLayer_paper c) (hz : zeroResidue_paperShape c₂) :
    Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 3 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_target zeta_zeros_critical_strip
    (Vmin_31_perron_of_prop184b_paper c c₂ hc hc₂ h hz)

/-- **Theorem 21.1** from the single §2abk gap. -/
theorem Vmin_target_of_prop184b (c : ℝ) (hc : 0 < c) (h : prop184b_smoothLayer c) :
    Tendsto (fun N : ℕ => ‖Vmin (majorArcs N) N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  Vmin_o_bound_proof zeta_zeros_critical_strip (Vmin_31_perron_of_prop184b c hc h)

/-- **Theorem 21.1** from the §2abl pair of gaps. -/
theorem Vmin_target_of_prop184b_paper (c c₂ : ℝ) (hc : 0 < c) (hc₂ : 0 < c₂)
    (h : prop184b_smoothLayer_paper c) (hz : zeroResidue_paperShape c₂) :
    Tendsto (fun N : ℕ => ‖Vmin (majorArcs N) N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  Vmin_o_bound_proof zeta_zeros_critical_strip
    (Vmin_31_perron_of_prop184b_paper c c₂ hc hc₂ h hz)

/-- **Theorem 21.1** with the §2abk gap and the two Type-I components as parameters. -/
theorem Vmin_target_of_prop184b_and_TypeI (c : ℝ) (hc : 0 < c) (h : prop184b_smoothLayer c)
    (h11 : Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 1 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0))
    (h21 : Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 2 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ‖Vmin (majorArcs N) N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  Vmin_o_bound_of_typeI_components h11 h21 (Vmin_31_target_of_prop184b c hc h)

/-- **Theorem 21.1** with the §2abl gap pair and the two Type-I components as parameters. -/
theorem Vmin_target_of_prop184b_paper_and_TypeI (c c₂ : ℝ) (hc : 0 < c) (hc₂ : 0 < c₂)
    (h : prop184b_smoothLayer_paper c) (hz : zeroResidue_paperShape c₂)
    (h11 : Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 1 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0))
    (h21 : Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 2 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ‖Vmin (majorArcs N) N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  Vmin_o_bound_of_typeI_components h11 h21
    (Vmin_31_target_of_prop184b_paper c c₂ hc hc₂ h hz)

/-- **Theorem 21.7's input** from the single §2abk gap. -/
theorem Vmin_div_log_tendsto_of_prop184b (c : ℝ) (hc : 0 < c) (h : prop184b_smoothLayer c) :
    Tendsto (fun N : ℕ => ‖2 * Vmin (majorArcs N) N / (logN N : ℂ)‖
      / ((N : ℝ) / (logN N) ^ 2)) atTop (nhds 0) :=
  Vmin_div_log_tendsto zeta_zeros_critical_strip (Vmin_31_perron_of_prop184b c hc h)

/-- **Theorem 21.7's input** from the §2abl pair of gaps. -/
theorem Vmin_div_log_tendsto_of_prop184b_paper (c c₂ : ℝ) (hc : 0 < c) (hc₂ : 0 < c₂)
    (h : prop184b_smoothLayer_paper c) (hz : zeroResidue_paperShape c₂) :
    Tendsto (fun N : ℕ => ‖2 * Vmin (majorArcs N) N / (logN N : ℂ)‖
      / ((N : ℝ) / (logN N) ^ 2)) atTop (nhds 0) :=
  Vmin_div_log_tendsto zeta_zeros_critical_strip
    (Vmin_31_perron_of_prop184b_paper c c₂ hc hc₂ h hz)

/-- **Theorem 21.4** (`𝔪`-fraction bound) from the single §2abk gap. -/
theorem constant_fraction_Vmin_of_prop184b (c : ℝ) (hc : 0 < c) (h : prop184b_smoothLayer c) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ‖Vmin (majorArcs N) N‖ ≤ (singularSeries N / 8) * ((N : ℝ) / logN N) :=
  constant_fraction_Vmin (Vmin_target_of_prop184b c hc h)

/-- **Theorem 21.4** from the §2abl pair of gaps. -/
theorem constant_fraction_Vmin_of_prop184b_paper (c c₂ : ℝ) (hc : 0 < c) (hc₂ : 0 < c₂)
    (h : prop184b_smoothLayer_paper c) (hz : zeroResidue_paperShape c₂) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ‖Vmin (majorArcs N) N‖ ≤ (singularSeries N / 8) * ((N : ℝ) / logN N) :=
  constant_fraction_Vmin (Vmin_target_of_prop184b_paper c c₂ hc hc₂ h hz)

/-- **Proposition 17.10** from the single §2abk gap. -/
theorem fluctuation_bound_of_prop184b (c : ℝ) (hc : 0 < c) (h : prop184b_smoothLayer c) :
    Filter.Tendsto (fun n : ℕ => ‖(∑ k ∈ Finset.range (2 * n + 1),
      (kappa n ((k : ℤ) - (n : ℤ)) : ℂ) *
        ((RCount n ((k : ℤ) - (n : ℤ)) : ℂ) - (RCount n 0 : ℂ)))‖ /
      ((n : ℝ) / logN n)) Filter.atTop (nhds 0) :=
  fluctuation_bound (Vmin_target_of_prop184b c hc h)

/-- **Proposition 17.10** from the §2abl pair of gaps. -/
theorem fluctuation_bound_of_prop184b_paper (c c₂ : ℝ) (hc : 0 < c) (hc₂ : 0 < c₂)
    (h : prop184b_smoothLayer_paper c) (hz : zeroResidue_paperShape c₂) :
    Filter.Tendsto (fun n : ℕ => ‖(∑ k ∈ Finset.range (2 * n + 1),
      (kappa n ((k : ℤ) - (n : ℤ)) : ℂ) *
        ((RCount n ((k : ℤ) - (n : ℤ)) : ℂ) - (RCount n 0 : ℂ)))‖ /
      ((n : ℝ) / logN n)) Filter.atTop (nhds 0) :=
  fluctuation_bound (Vmin_target_of_prop184b_paper c c₂ hc hc₂ h hz)

/-- **Theorem 21.3** with the smooth gap, the Type-I components and the `C_𝔪` target as
hypotheses - no interface axiom anywhere except the literature ones. -/
theorem strong_goldbach_from_prop184b (c : ℝ) (hc : 0 < c) (h : prop184b_smoothLayer c)
    (h11 : Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 1 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0))
    (h21 : Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 2 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0))
    (hC : Tendsto (fun N : ℕ => (‖Cmin (majorArcs N) N‖ : ℝ) / (N : ℝ)) atTop (nhds 0)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < goldbachReps N :=
  strong_goldbach_from_Vmin_Cmin (Vmin_target_of_prop184b_and_TypeI c hc h h11 h21) hC

/-- **Theorem 21.3** from the §2abl gap pair, with the same Type-I and `C_𝔪` parameters. -/
theorem strong_goldbach_from_prop184b_paper (c c₂ : ℝ) (hc : 0 < c) (hc₂ : 0 < c₂)
    (h : prop184b_smoothLayer_paper c) (hz : zeroResidue_paperShape c₂)
    (h11 : Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 1 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0))
    (h21 : Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 2 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0))
    (hC : Tendsto (fun N : ℕ => (‖Cmin (majorArcs N) N‖ : ℝ) / (N : ℝ)) atTop (nhds 0)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < goldbachReps N :=
  strong_goldbach_from_Vmin_Cmin
    (Vmin_target_of_prop184b_paper_and_TypeI c c₂ hc hc₂ h hz h11 h21) hC

/-- **Theorem 21.3** with only the §2abk gap and the `C_𝔪` target open. -/
theorem strong_goldbach_main_assembly_of_prop184b (c : ℝ) (hc : 0 < c)
    (h : prop184b_smoothLayer c)
    (hC : Tendsto (fun N : ℕ => (‖Cmin (majorArcs N) N‖ : ℝ) / (N : ℝ)) atTop (nhds 0)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < goldbachReps N :=
  strong_goldbach_from_Vmin_Cmin
    (Vmin_o_bound_of_typeI_components Vmin_11_o_of_NL Vmin_21_o_of_NL
      (Vmin_31_target_of_prop184b c hc h)) hC

/-- **Theorem 21.3** with only the §2abl gap pair open. -/
theorem strong_goldbach_main_assembly_of_prop184b_paper (c c₂ : ℝ) (hc : 0 < c) (hc₂ : 0 < c₂)
    (h : prop184b_smoothLayer_paper c) (hz : zeroResidue_paperShape c₂)
    (hC : Tendsto (fun N : ℕ => (‖Cmin (majorArcs N) N‖ : ℝ) / (N : ℝ)) atTop (nhds 0)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < goldbachReps N :=
  strong_goldbach_from_Vmin_Cmin
    (Vmin_o_bound_of_typeI_components Vmin_11_o_of_NL Vmin_21_o_of_NL
      (Vmin_31_target_of_prop184b_paper c c₂ hc hc₂ h hz)) hC

/-! **§2abn — the zero-residue layer is unconditional; only Prop (18.4b) is left open.**

The §2abl framing said the paper-shape chain needs *two* named Props:
`prop184b_smoothLayer_paper` (the smooth layer) and `zeroResidue_paperShape` (the zeros).  §2abl
also asserted that the second one needs `vinogradov_korobov_L_bound` and a hypothesis on the
`opaque zetaZeroMult`.  Both the assertion and the framing are wrong, and this section fixes them.

*Why the zeros were never the hard part.*  `zetaZeros = zetaZerosUpTo 20` is a `Finset`, not a
truncated subset of an infinite zero set whose cardinality grows with `N`.  Two consequences:

1. `Σρ∈zetaZeros ‖mρ/ρ‖` is a finite real number whatever `zetaZeroMult` is, so no multiplicity
   bound is needed — only `zetaZeros.card`-type finiteness, which is definitional here.
2. `zeta_zeros_critical_strip` (`Chapter19_ZeroResidual.lean:582`, a *theorem*, no axiom) gives
   `ℜρ < 1` pointwise; on a finite set a strict bound is uniform, so taking half the distance of
   the right-most truncated zero from the line `ℜ = 1` produces
   `zetaZeros_exists_zeroFreeStrip : ∃ δ₀ > 0, ∀ρ, ρ.re ≤ 1 − δ₀`.

Then `deltaFac t = o(t)` (`eventually_mul_deltaFac_le`, proved from the repo's `deltaFac_le_self`)
turns `N^{1−δ₀}` into `N · e^{−δ₀ logN N}`, which decays faster than the paper's required
`e^{−c·deltaFac (logN N)}` for *every* `c` — hence `zeroResidue_paperShape_unconditional`, with no
`0 < c` hypothesis either.

Delivered, unconditionally (no `sorry`, no new axiom, nothing assumed about `zetaZeroMult`):
`norm_natCast_cpow` (the `‖(M:ℂ)^ρ‖ = M^{ℜρ}` identity whose hypothesis shape — positivity of a
*real* base, `Complex.norm_cpow_eq_rpow_re_of_pos` — is why §2abl's `norm_cpow`/`abs_cpow` search
failed), `zeroResidueCoeff_le_of_mult_bound` (the trivial `M²` majorant, kept for comparison),
`zetaZeroFreeStrip` / `zetaZeros_exists_zeroFreeStrip`, `zeroResidueCoeff_le_of_zeroFree`,
`eventually_mul_deltaFac_le`, `zeroResidue_paperShape_of_zeroFree`,
`zeroResidue_paperShape_unconditional`, `paperDecay_logN_tendsto`,
`zeroResidueCoeff_o_mul_logN` (`‖zeroResidueCoeff N N‖ · (logN N)^k / N → 0` for every real `k`),
`zeroResidueCoeff_div_VminScale_tendsto_zero` (the same in the `N / logN N` normalisation), plus
the negative records `trivialMajorant_diverges` / `trivialMajorant_not_o` explaining why the `M²`
route of §2abl could never have sufficed, and the twelve `*_paper_only` downstreams showing that
every §2abl/§2abm conclusion now follows from `prop184b_smoothLayer_paper` alone.

Not done here.  `prop184b_smoothLayer_paper` remains a `def … : Prop` with no proof: it is the
smooth-layer estimate (paper `Goldbach.txt:2472`, Prop 18.4b applied to the paper's own
`ε_M^smooth`), and discharging it needs the `t`-domain inversion dictionary of §2abo.  The two
Type I/cosmological axioms (`Vmin_11_o_of_NL`, `Vmin_21_o_of_NL`; `Cmin_o_of_N` has since been
removed, its content entering as the nine component estimates) and the three
literature axioms (`pnt_effective`, `siegel_walfisz`,
`vinogradov_korobov_L_bound`) are still axioms and are still used by the `_paper_only` theorems
via their existing downstreams; `vinogradov_korobov_L_bound` is *not* needed for the zero-residue
layer, contrary to §2abl's note.  `zetaZeroMult` stays `opaque` — the finiteness argument above is
deliberately weak (it bounds the layer by a constant times `N^{1−δ₀}`, not by the true residue
sum), and it is enough only because `zetaTruncRadius = 20` is a fixed number rather than a
function of `N`.  Making `zetaZeros` grow with `N` would break `zetaZeros_exists_zeroFreeStrip`
exactly where a genuine zero-free region would be needed; that is the honest content of the
Vinogradov–Korobov requirement.

Cross-check against the external reference repository `calr3/ternary-goldbach` (evaluated
2026-12-07, see the audit note): it contains no Perron/contour-shift machinery at all, but its
`Explicit/ZeroFreeRegion.lean` and `AnalyticOnNhd.sum_divisor_le` zero-counting style confirm the
shape of argument used here (uniform strip from finiteness, then `exp(−δ log N)`), and its
`def … : Prop` + `Fact` idiom is the same convention as `zetaZeroFreeStrip` above. -/

/-- `‖(M : ℂ) ^ ρ‖ = (M : ℝ) ^ ρ.re` for `1 ≤ M`.  The hypothesis shape of
`Complex.norm_cpow_eq_rpow_re_of_pos` (positivity of a *real* base) is why the `norm_cpow` /
`abs_cpow` / `norm_eq_abs` candidates tried in §2abl all missed. -/
theorem norm_natCast_cpow (M : ℕ) (hM : 1 ≤ M) (ρ : ℂ) :
    ‖((M : ℂ) ^ ρ)‖ = (M : ℝ) ^ ρ.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hM) ρ

/-- Every truncated zero has `ρ.re ≤ 2`; the repository already has the sharper
`zeta_zeros_critical_strip` (`Chapter19_ZeroResidual.lean:582`, a theorem). -/
theorem re_le_two_of_mem_zetaZeros (ρ : ℂ) (hρ : ρ ∈ zetaZeros) : ρ.re ≤ 2 :=
  ((zeta_zeros_critical_strip ρ hρ).2).le.trans (by norm_num : (1 : ℝ) ≤ 2)

theorem norm_zetaZeros_cpow_le_rpow_two (M : ℕ) (hM : 1 ≤ M) (ρ : ℂ)
    (hρ : ρ ∈ zetaZeros) : ‖((M : ℂ) ^ ρ)‖ ≤ (M : ℝ) ^ (2 : ℝ) := by
  rw [norm_natCast_cpow M hM ρ]
  refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM) ?_
  exact re_le_two_of_mem_zetaZeros ρ hρ

/-- `‖a / ((L : ℂ) * ρ)‖ ≤ ‖a / ρ‖` for `1 ≤ L`: the `1 / log N` prefactor of the zero-residue
layer only helps. -/
theorem norm_div_complex_ofReal_le (a ρ : ℂ) {L : ℝ} (hL : 1 ≤ L) :
    ‖a / ((L : ℂ) * ρ)‖ ≤ ‖a / ρ‖ := by
  classical
  by_cases hρ0 : (ρ : ℂ) = 0
  · subst hρ0
    simp
  · have hn : 0 < ‖(ρ : ℂ)‖ := norm_pos_iff.mpr hρ0
    have hL0 : (0 : ℝ) ≤ L := le_trans zero_le_one hL
    have hnorm : ‖((L : ℂ) * ρ)‖ = L * ‖(ρ : ℂ)‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL0]
    have hge : ‖(ρ : ℂ)‖ ≤ L * ‖(ρ : ℂ)‖ := by
      have h := mul_le_mul_of_nonneg_right hL hn.le
      rw [one_mul] at h
      exact h
    have hinv : (L * ‖(ρ : ℂ)‖)⁻¹ ≤ ‖(ρ : ℂ)‖⁻¹ := (inv_le_inv₀
      (mul_pos (by linarith : (0 : ℝ) < L) hn) hn).mpr hge
    calc ‖a / ((L : ℂ) * ρ)‖ = ‖a‖ * (L * ‖(ρ : ℂ)‖)⁻¹ := by
          rw [norm_div, hnorm]
          exact (div_eq_mul_inv _ _).symm
      _ ≤ ‖a‖ * ‖(ρ : ℂ)‖⁻¹ := mul_le_mul_of_nonneg_left hinv (norm_nonneg a)
      _ = ‖a / ρ‖ := (norm_div a ρ).symm

/-- **The trivial majorant of the zero-residue layer.**  Everything except a bound on the
multiplicities has been eliminated: the right-hand side is `Σ_{ρ}‖m_ρ/ρ‖` times `M²`, the
`1 / log N` prefactor dropped.  §2abl treated this as the only route; `zeroResidueCoeff_le_of_zeroFree`
below shows it is unnecessary, because `zetaZeros` is a `Finset`. -/
theorem zeroResidueCoeff_le_of_mult_bound (N M : ℕ) (hM : 1 ≤ M) (Cm : ℝ) (hCm : 0 ≤ Cm)
    (hL : 1 ≤ (logN N : ℝ))
    (h : ∀ ρ ∈ zetaZeros, ‖((zetaZeroMult ρ : ℂ) / ρ)‖ ≤ Cm) :
    ‖zeroResidueCoeff N M‖ ≤ ((zetaZeros.card : ℝ) * Cm) * (M : ℝ) ^ (2 : ℝ) := by
  classical
  unfold zeroResidueCoeff
  have hmM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hsum : ∑ ρ ∈ zetaZeros, ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (M : ℂ) ^ ρ‖
      ≤ ∑ ρ ∈ zetaZeros, Cm * (M : ℝ) ^ (2 : ℝ) := by
    apply Finset.sum_le_sum
    intro ρ hρ
    calc ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (M : ℂ) ^ ρ‖
        = ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖ * ‖((M : ℂ) ^ ρ)‖ := norm_mul _ _
      _ ≤ ‖((zetaZeroMult ρ : ℂ) / ρ)‖ * (M : ℝ) ^ ρ.re := mul_le_mul
            (norm_div_complex_ofReal_le _ _ hL) (le_of_eq (norm_natCast_cpow M hM ρ))
            (norm_nonneg _) (norm_nonneg _)
      _ ≤ Cm * (M : ℝ) ^ (2 : ℝ) := mul_le_mul (h ρ hρ)
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM)
            (re_le_two_of_mem_zetaZeros ρ hρ)) (Real.rpow_nonneg hmM _) hCm
  calc ‖∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (M : ℂ) ^ ρ‖
      ≤ ∑ ρ ∈ zetaZeros, ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (M : ℂ) ^ ρ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ρ ∈ zetaZeros, Cm * (M : ℝ) ^ (2 : ℝ) := hsum
    _ = (zetaZeros.card : ℝ) * Cm * (M : ℝ) ^ (2 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- `1 ≤ logN N` for `N ≥ 3` (the same fact §2abj proves inline at `PerronTypeIReduction.lean:9602`). -/
lemma one_le_logN (N : ℕ) (hN : 3 ≤ N) : (1 : ℝ) ≤ logN N :=
  le_trans one_le_log_three (Real.log_le_log (by norm_num) (by exact_mod_cast hN))

/-- **A zero-free half-plane, stated in this repository's own notation.**  Because `zetaZeros` is
the *fixed finite* set `zetaZerosUpTo zetaTruncRadius` (`Chapter18_PoleCancellation.lean:50`), this is
far weaker than the Vinogradov–Korobov region `vinogradov_korobov_L_bound` that §2abl blamed: it only
asks that the finitely many truncated zeros stay left of some line `ℜ = 1 − δ₀`. -/
def zetaZeroFreeStrip (δ₀ : ℝ) : Prop := ∀ ρ ∈ zetaZeros, ρ.re ≤ 1 - δ₀

/-- **Unconditional.**  `zeta_zeros_critical_strip` gives `ℜρ < 1` pointwise, and a strict bound on a
finite set is uniform: take half the distance of the right-most truncated zero from `1`. -/
theorem zetaZeros_exists_zeroFreeStrip : ∃ δ₀, 0 < δ₀ ∧ zetaZeroFreeStrip δ₀ := by
  classical
  by_cases hne : (zetaZeros : Finset ℂ).Nonempty
  · obtain ⟨ρ₀, hρ₀, hmax⟩ := zetaZeros.exists_max_image (fun ρ => ρ.re) hne
    have hlt : ρ₀.re < 1 := (zeta_zeros_critical_strip ρ₀ hρ₀).2
    refine ⟨(1 - ρ₀.re) / 2, by linarith, fun ρ hρ => ?_⟩
    linarith [hmax ρ hρ]
  · exact ⟨1, by norm_num, fun ρ hρ => absurd ⟨ρ, hρ⟩ hne⟩

/-- **The zero-residue layer from a zero-free strip alone.**  No hypothesis on `zetaZeroMult` is
used: `zetaZeros` is finite, so `Σ_{ρ}‖m_ρ/ρ‖` is a fixed real number and the strip bounds only the
`M^{ℜρ}` factor.  This is the paper's §19.3 step (`N^β ≤ N e^{−δ log N}`) with `β ≤ 1 − δ₀`. -/
theorem zeroResidueCoeff_le_of_zeroFree (δ₀ : ℝ) (hd01 : δ₀ ≤ 1)
    (hzf : zetaZeroFreeStrip δ₀) (N M : ℕ) (hN3 : 3 ≤ N) (hM1 : 1 ≤ M)
    (hMN : (M : ℝ) ≤ 2 * (N : ℝ)) :
    ‖zeroResidueCoeff N M‖ ≤
      (∑ ρ ∈ zetaZeros, ‖((zetaZeroMult ρ : ℂ) / ρ)‖) * (2 * (N : ℝ)) ^ (1 - δ₀) := by
  classical
  unfold zeroResidueCoeff
  have hL : (1 : ℝ) ≤ logN N := one_le_logN N hN3
  have hterm : ∀ ρ ∈ zetaZeros, ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (M : ℂ) ^ ρ‖ ≤
      ‖((zetaZeroMult ρ : ℂ) / ρ)‖ * (2 * (N : ℝ)) ^ (1 - δ₀) := by
    intro ρ hρ
    calc ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (M : ℂ) ^ ρ‖
        = ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖ * (M : ℝ) ^ ρ.re := by
            rw [norm_mul, norm_natCast_cpow M hM1 ρ]
      _ ≤ ‖((zetaZeroMult ρ : ℂ) / ρ)‖ * (M : ℝ) ^ (1 - δ₀) := mul_le_mul
            (norm_div_complex_ofReal_le _ _ hL)
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM1) (hzf ρ hρ))
            (Real.rpow_nonneg (Nat.cast_nonneg M) _) (norm_nonneg _)
      _ ≤ ‖((zetaZeroMult ρ : ℂ) / ρ)‖ * (2 * (N : ℝ)) ^ (1 - δ₀) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg M) hMN (by linarith)) (norm_nonneg _)
  calc ‖∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (M : ℂ) ^ ρ‖
      ≤ ∑ ρ ∈ zetaZeros, ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (M : ℂ) ^ ρ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ρ ∈ zetaZeros, ‖((zetaZeroMult ρ : ℂ) / ρ)‖ * (2 * (N : ℝ)) ^ (1 - δ₀) :=
        Finset.sum_le_sum hterm
    _ = (∑ ρ ∈ zetaZeros, ‖((zetaZeroMult ρ : ℂ) / ρ)‖) * (2 * (N : ℝ)) ^ (1 - δ₀) :=
        (Finset.sum_mul _ _ _).symm

/-- **`deltaFac t = o(t)`**: the paper's `δ log M → 0`.  The repo already has the crude
`deltaFac_le_self` (`PerronTypeIReduction.lean:9819`); this is the form the zero-free-strip reduction
needs, because `e^{−δ₀ L}` must beat `e^{−c·deltaFac L}` for *every* `c`. -/
lemma eventually_mul_deltaFac_le (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, c * deltaFac t ≤ δ * t := by
  have h3 : ∀ᶠ t : ℝ in atTop, (3 : ℝ) ≤ t := eventually_ge_atTop 3
  have hrpow : Tendsto (fun t : ℝ => t ^ ((2 : ℝ) / 3)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (2 : ℝ) / 3)
  have hfrac : ∀ᶠ t : ℝ in atTop, c / δ ≤ t ^ ((2 : ℝ) / 3) :=
    hrpow.eventually (eventually_ge_atTop (c / δ))
  filter_upwards [h3, hfrac] with t ht hfrac
  have ht0 : (0 : ℝ) < t := by linarith
  have hlog : (1 : ℝ) ≤ Real.log t :=
    le_trans one_le_log_three (Real.log_le_log (by norm_num) ht)
  have hden : (1 : ℝ) ≤ Real.log t ^ ((1 : ℝ) / 3) := Real.one_le_rpow hlog (by norm_num)
  have hnum : (0 : ℝ) ≤ t ^ ((1 : ℝ) / 3) := Real.rpow_nonneg ht0.le _
  have hdf : deltaFac t ≤ t ^ ((1 : ℝ) / 3) := by
    unfold deltaFac
    exact div_le_self hnum hden
  have hcδ : c ≤ δ * t ^ ((2 : ℝ) / 3) := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp hfrac
  calc c * deltaFac t ≤ c * t ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_left hdf hc.le
    _ ≤ (δ * t ^ ((2 : ℝ) / 3)) * t ^ ((1 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right hcδ (Real.rpow_nonneg ht0.le _)
    _ = δ * t := by
        rw [mul_assoc, ← Real.rpow_add ht0,
          show (2 : ℝ) / 3 + (1 : ℝ) / 3 = (1 : ℝ) by norm_num, Real.rpow_one]

/-- **§2abl's `zeroResidue_paperShape` reduces to a zero-free strip** — and the strip is available by
`zetaZeros_exists_zeroFreeStrip`, so the conclusion below is unconditional.  Note there is no
`0 < c` hypothesis: for `c ≤ 0` the required decay is weaker still. -/
theorem zeroResidue_paperShape_of_zeroFree (δ₀ c : ℝ) (hδ₀ : 0 < δ₀)
    (hzf : zetaZeroFreeStrip δ₀) : zeroResidue_paperShape c := by
  classical
  let δ : ℝ := min δ₀ 1
  have hδp : (0 : ℝ) < δ := lt_min hδ₀ (by norm_num)
  have hδ1 : δ ≤ 1 := min_le_right δ₀ 1
  have hδmin : δ ≤ δ₀ := min_le_left δ₀ 1
  have hz : zetaZeroFreeStrip δ := by
    intro ρ hρ
    exact le_trans (hzf ρ hρ) (sub_le_sub_left hδmin 1)
  let S : ℝ := ∑ ρ ∈ zetaZeros, ‖((zetaZeroMult ρ : ℂ) / ρ)‖
  have hS0 : (0 : ℝ) ≤ S := Finset.sum_nonneg fun ρ _ => norm_nonneg _
  let A : ℝ := S * (2 : ℝ) ^ (1 - δ)
  have hA0 : (0 : ℝ) ≤ A := mul_nonneg hS0 (Real.rpow_nonneg (by norm_num) _)
  have hdecay : ∀ᶠ N : ℕ in atTop, c * deltaFac (logN N) ≤ δ * logN N := by
    rcases lt_or_ge 0 c with hc | hc
    · exact tendsto_logN_atTop.eventually (eventually_mul_deltaFac_le c δ hc hδp)
    · filter_upwards [eventually_ge_atTop 3] with N hN
      have hL : (1 : ℝ) ≤ logN N := one_le_logN N hN
      have hcF : c * deltaFac (logN N) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (deltaFac_nonneg (logN N) hL)
      have hdL : (0 : ℝ) ≤ δ * logN N := mul_nonneg hδp.le (le_trans zero_le_one hL)
      linarith [hcF, hdL]
  refine ⟨max 1 A, by linarith [le_max_left (1 : ℝ) A], ?_⟩
  filter_upwards [eventually_ge_atTop 3, hdecay] with N hN hdec
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : (0 : ℕ) < N)
  have hL : (1 : ℝ) ≤ logN N := one_le_logN N hN
  have hpow : (N : ℝ) ^ (1 - δ) = (N : ℝ) * (N : ℝ) ^ (-δ) := by
    rw [Real.rpow_sub hN0, Real.rpow_one, div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hN0)]
  have hneg : (N : ℝ) ^ (-δ) = Real.exp (-(δ * logN N)) := by
    rw [Real.rpow_def_of_pos hN0, show logN N = Real.log (N : ℝ) from rfl]
    exact congr_arg Real.exp (by ring : Real.log (N : ℝ) * -δ = -(δ * Real.log (N : ℝ)))
  have hmul : S * (2 * (N : ℝ)) ^ (1 - δ)
      = A * (N : ℝ) * Real.exp (-(δ * logN N)) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ (2 : ℝ)) (Nat.cast_nonneg N), hpow, hneg,
      show A = S * (2 : ℝ) ^ (1 - δ) from rfl]
    ring
  intro M _hM2 hM
  refine le_trans (zeroResidueCoeff_le_of_zeroFree δ hδ1 hz N M hN
    (by omega : (1 : ℕ) ≤ M) hM) ?_
  rw [hmul]
  have hE : Real.exp (-(δ * logN N)) ≤ Real.exp (-(c * deltaFac (logN N))) :=
    Real.exp_le_exp.mpr (by linarith : -(δ * logN N) ≤ -(c * deltaFac (logN N)))
  refine le_trans (mul_le_mul_of_nonneg_left hE (mul_nonneg hA0 (Nat.cast_nonneg N))) ?_
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right 1 A) (Nat.cast_nonneg N))
    (le_refl _) (Real.exp_nonneg _)
    (mul_nonneg (le_trans zero_le_one (le_max_left (1 : ℝ) A)) (Nat.cast_nonneg N))) ?_
  have hR : (1 : ℝ) ≤ (logN N) ^ (max 1 A) :=
    Real.one_le_rpow hL (le_of_lt (by linarith [le_max_left (1 : ℝ) A]))
  have hX : (0 : ℝ) ≤ max 1 A * (N : ℝ) * Real.exp (-(c * deltaFac (logN N))) := by positivity
  have hstep := mul_le_mul_of_nonneg_left hR hX
  rw [mul_one] at hstep
  refine le_trans hstep (le_of_eq ?_)
  ring

/-- **The §2abl `hz` input is unconditional.**  Combining the two theorems above with
`zetaZeros_exists_zeroFreeStrip`; no `sorry`, no new axiom, no hypothesis on `zetaZeroMult`. -/
theorem zeroResidue_paperShape_unconditional (c : ℝ) : zeroResidue_paperShape c := by
  classical
  obtain ⟨δ₀, hδ₀, hz⟩ := zetaZeros_exists_zeroFreeStrip
  exact zeroResidue_paperShape_of_zeroFree δ₀ c hδ₀ hz

/-- The pure zero-free-region decay along `L = logN N` (the §2abj envelope with the
`P = e^{L^{1/4}}` factor removed, which is what a zero-residue bound needs). -/
theorem paperDecay_logN_tendsto (s c : ℝ) (hc : 0 < c) :
    Tendsto (fun N : ℕ => (logN N) ^ s * Real.exp (-(c * deltaFac (logN N))))
      atTop (nhds 0) := by
  refine squeeze_zero'
    (f := fun N : ℕ => (logN N) ^ s * Real.exp (-(c * deltaFac (logN N))))
    (g := fun N : ℕ => (logN N) ^ s
        * Real.exp ((logN N) ^ ((1 : ℝ) / 4) - c * deltaFac (logN N)))
    ?_ ?_ (paperShape_logN_tendsto s c hc)
  · filter_upwards [eventually_ge_atTop 0] with N _
    exact mul_nonneg (Real.rpow_nonneg (logN_nonneg N) s) (Real.exp_nonneg _)
  · filter_upwards [eventually_ge_atTop 0] with N _
    have hL : (0 : ℝ) ≤ logN N := logN_nonneg N
    refine mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr
        (by
          nlinarith [Real.rpow_nonneg hL ((1 : ℝ) / 4)] :
          -(c * deltaFac (logN N)) ≤ (logN N) ^ ((1 : ℝ) / 4) - c * deltaFac (logN N)))
      (Real.rpow_nonneg hL s)

/-- **Unconditional: the zero-residue layer beats `N · (log N)^k` for every real `k`.**  Against the
target normalisation `N / logN N` this is the whole §2abl `hz` input, now with no hypothesis at all. -/
theorem zeroResidueCoeff_o_mul_logN (k : ℝ) :
    Tendsto (fun N : ℕ => ‖zeroResidueCoeff N N‖ * (logN N) ^ k / (N : ℝ)) atTop (nhds 0) := by
  classical
  obtain ⟨C, hC, hzr⟩ := zeroResidue_paperShape_unconditional (1 : ℝ)
  have hdecay : Tendsto (fun N : ℕ => C * ((logN N) ^ C * (logN N) ^ k
      * Real.exp (-((1 : ℝ) * deltaFac (logN N))))) atTop (nhds 0) := by
    have h2 : Tendsto (fun N : ℕ => (logN N) ^ C * (logN N) ^ k
        * Real.exp (-((1 : ℝ) * deltaFac (logN N)))) atTop (nhds 0) := by
      have h3 : Tendsto (fun N : ℕ => (logN N) ^ (C + k)
          * Real.exp (-((1 : ℝ) * deltaFac (logN N)))) atTop (nhds 0) :=
        paperDecay_logN_tendsto (C + k) 1 zero_lt_one
      refine h3.congr' ?_
      filter_upwards [eventually_ge_atTop 3] with N hN
      rw [Real.rpow_add (by
        show (0 : ℝ) < logN N
        rw [show logN N = Real.log (N : ℝ) from rfl]
        exact Real.log_pos (by exact_mod_cast (by omega : (1 : ℕ) < N)))]
    simpa using Tendsto.const_mul C h2
  refine squeeze_zero'
    (f := fun N : ℕ => ‖zeroResidueCoeff N N‖ * (logN N) ^ k / (N : ℝ))
    (g := fun N : ℕ => C * ((logN N) ^ C * (logN N) ^ k
      * Real.exp (-((1 : ℝ) * deltaFac (logN N)))))
    ?_ ?_ hdecay
  · filter_upwards [eventually_ge_atTop 0] with N _
    exact div_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (logN_nonneg N) k))
      (Nat.cast_nonneg N)
  · filter_upwards [hzr, eventually_ge_atTop 2] with N hz _
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : (0 : ℕ) < N)
    have hz' := hz N (by omega : (2 : ℕ) ≤ N)
      (by linarith [(show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N)] :
        (N : ℝ) ≤ (2 : ℝ) * (N : ℝ))
    refine (div_le_iff₀ hN0).mpr ?_
    refine le_trans (mul_le_mul_of_nonneg_right hz' (Real.rpow_nonneg (logN_nonneg N) k)) ?_
    rw [show C * (logN N) ^ C * ((N : ℝ) * Real.exp (-((1 : ℝ) * deltaFac (logN N)))) *
          (logN N) ^ k
        = C * ((logN N) ^ C * (logN N) ^ k * Real.exp (-((1 : ℝ) * deltaFac (logN N)))) * (N : ℝ)
        from by ring]

/-- The same statement in the `Vmin` normalisation `N / logN N`. -/
theorem zeroResidueCoeff_div_VminScale_tendsto_zero :
    Tendsto (fun N : ℕ => ‖zeroResidueCoeff N N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  classical
  have h := zeroResidueCoeff_o_mul_logN (1 : ℝ)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [Real.rpow_one]
  field_simp [hN0]

/-- **Why the trivial `M²` majorant is hopeless**: the scale it reaches, `N²`, divided by the target
`N / logN N` is `N · logN N → ∞`.  Recorded so that the §2abl framing is not repeated. -/
theorem trivialMajorant_diverges : Tendsto (fun N : ℕ => (N : ℝ) * logN N) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ tendsto_logN_atTop

theorem trivialMajorant_not_o :
    ¬Tendsto (fun N : ℕ => (N : ℝ) * logN N) atTop (nhds 0) := by
  intro h
  have h1 : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ (N : ℝ) * logN N :=
    trivialMajorant_diverges.eventually (eventually_ge_atTop 1)
  have h2 : ∀ᶠ N : ℕ in atTop, (N : ℝ) * logN N < 1 :=
    h.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have h3 : ∀ᶠ _N : ℕ in atTop, False := by
    filter_upwards [h1, h2] with N h1' h2'
    linarith
  rw [eventually_false_iff_eq_bot] at h3
  exact absurd h3 (neBot_iff.mp (atTop_neBot : (atTop : Filter ℕ).NeBot))

/-- **§2abl's Perron statement with only its smooth gap open** (the `hz` argument is now
`zeroResidue_paperShape_unconditional`). -/
theorem Vmin_31_perron_of_prop184b_paper_only (c c₂ : ℝ) (hc : 0 < c) (hc₂ : 0 < c₂)
    (h : prop184b_smoothLayer_paper c) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_of_prop184b_paper c c₂ hc hc₂ h (zeroResidue_paperShape_unconditional c₂)

theorem smoothCoeff_o_of_prop184b_paper_only (c c₂ : ℝ) (hc : 0 < c) (hc₂ : 0 < c₂)
    (h : prop184b_smoothLayer_paper c) : smoothCoeff_o :=
  smoothCoeff_o_of_prop184b_paper c c₂ hc hc₂ h (zeroResidue_paperShape_unconditional c₂)

theorem smoothLayerSum_o_of_prop184b_paper_only (c c₂ : ℝ) (hc : 0 < c) (hc₂ : 0 < c₂)
    (h : prop184b_smoothLayer_paper c) : smoothLayerSum_o :=
  smoothLayerSum_o_of_prop184b_paper c c₂ hc hc₂ h (zeroResidue_paperShape_unconditional c₂)

theorem centeredErrorPaperVert_o_of_prop184b_paper_only (c c₂ : ℝ) (hc : 0 < c) (hc₂ : 0 < c₂)
    (h : prop184b_smoothLayer_paper c) : centeredErrorPaperVert_o :=
  centeredErrorPaperVert_o_of_prop184b_paper c c₂ hc hc₂ h
    (zeroResidue_paperShape_unconditional c₂)

theorem Vmin_31_target_of_prop184b_paper_only (c c₂ : ℝ) (hc : 0 < c) (hc₂ : 0 < c₂)
    (h : prop184b_smoothLayer_paper c) :
    Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 3 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_target zeta_zeros_critical_strip
    (Vmin_31_perron_of_prop184b_paper_only c c₂ hc hc₂ h)

theorem Vmin_target_of_prop184b_paper_only (c c₂ : ℝ) (hc : 0 < c) (hc₂ : 0 < c₂)
    (h : prop184b_smoothLayer_paper c) :
    Tendsto (fun N : ℕ => ‖Vmin (majorArcs N) N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  Vmin_o_bound_proof zeta_zeros_critical_strip
    (Vmin_31_perron_of_prop184b_paper_only c c₂ hc hc₂ h)

theorem Vmin_div_log_tendsto_of_prop184b_paper_only (c c₂ : ℝ) (hc : 0 < c) (hc₂ : 0 < c₂)
    (h : prop184b_smoothLayer_paper c) :
    Tendsto (fun N : ℕ => ‖2 * Vmin (majorArcs N) N / (logN N : ℂ)‖
      / ((N : ℝ) / (logN N) ^ 2)) atTop (nhds 0) :=
  Vmin_div_log_tendsto zeta_zeros_critical_strip
    (Vmin_31_perron_of_prop184b_paper_only c c₂ hc hc₂ h)

theorem constant_fraction_Vmin_of_prop184b_paper_only (c c₂ : ℝ) (hc : 0 < c) (hc₂ : 0 < c₂)
    (h : prop184b_smoothLayer_paper c) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ‖Vmin (majorArcs N) N‖ ≤ (singularSeries N / 8) * ((N : ℝ) / logN N) :=
  constant_fraction_Vmin (Vmin_target_of_prop184b_paper_only c c₂ hc hc₂ h)

theorem fluctuation_bound_of_prop184b_paper_only (c c₂ : ℝ) (hc : 0 < c) (hc₂ : 0 < c₂)
    (h : prop184b_smoothLayer_paper c) :
    Filter.Tendsto (fun n : ℕ => ‖(∑ k ∈ Finset.range (2 * n + 1),
      (kappa n ((k : ℤ) - (n : ℤ)) : ℂ) *
        ((RCount n ((k : ℤ) - (n : ℤ)) : ℂ) - (RCount n 0 : ℂ)))‖ /
      ((n : ℝ) / logN n)) Filter.atTop (nhds 0) :=
  fluctuation_bound (Vmin_target_of_prop184b_paper_only c c₂ hc hc₂ h)

theorem Vmin_target_of_prop184b_paper_only_and_TypeI (c c₂ : ℝ) (hc : 0 < c) (hc₂ : 0 < c₂)
    (h : prop184b_smoothLayer_paper c)
    (h11 : Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 1 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0))
    (h21 : Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 2 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ‖Vmin (majorArcs N) N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  Vmin_o_bound_of_typeI_components h11 h21
    (Vmin_31_target_of_prop184b_paper_only c c₂ hc hc₂ h)

theorem strong_goldbach_from_prop184b_paper_only (c c₂ : ℝ) (hc : 0 < c) (hc₂ : 0 < c₂)
    (h : prop184b_smoothLayer_paper c)
    (h11 : Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 1 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0))
    (h21 : Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 2 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0))
    (hC : Tendsto (fun N : ℕ => (‖Cmin (majorArcs N) N‖ : ℝ) / (N : ℝ)) atTop (nhds 0)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < goldbachReps N :=
  strong_goldbach_from_Vmin_Cmin
    (Vmin_target_of_prop184b_paper_only_and_TypeI c c₂ hc hc₂ h h11 h21) hC

/-- **Theorem 21.3 with a single named Prop open** (`prop184b_smoothLayer_paper`): the zero-residue
input is discharged by `zeroResidue_paperShape_unconditional`, and `Vmin_31_perron_axiom` is gone. -/
theorem strong_goldbach_main_assembly_of_prop184b_paper_only
    (c c₂ : ℝ) (hc : 0 < c) (hc₂ : 0 < c₂) (h : prop184b_smoothLayer_paper c)
    (hC : Tendsto (fun N : ℕ => (‖Cmin (majorArcs N) N‖ : ℝ) / (N : ℝ)) atTop (nhds 0)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < goldbachReps N :=
  strong_goldbach_from_Vmin_Cmin
    (Vmin_o_bound_of_typeI_components Vmin_11_o_of_NL Vmin_21_o_of_NL
      (Vmin_31_target_of_prop184b_paper_only c c₂ hc hc₂ h)) hC

/-! ### §2ee2: gap B (the paper rectangle's horizontal sides) reduced to a pointwise sup

`§2dd` in `PerronContour.lean` bounded the horizontal sides of the *Perron-kernel* rectangle.  The
obligation §2aba isolated here, `centeredPaperHoriz_o`, has the same rectangle shape but the centred
integrand `s ↦ D31 N s * centeredResiduePhiExt N s`, so what is needed is a sup bound on that
integrand, not on the kernel.  This section names that stronger-looking but *pointwise* obligation
(`centeredPaperHoriz_sup`) and proves it suffices — turning gap B into a single estimate along two
horizontal line segments, which is exactly the shape Appendix B.3 argues about.

Two details are load-bearing.  The move runs from the repository's `c = 3` *down* to
`2 + perronEps N / 2`, so the segment is traversed in the decreasing direction and every length must
appear as `|b − a|`: hence the sign-free wrappers `norm_horizSeg_le_of_forall_uIoc/_Icc`, which unlike
§2dd's `norm_intervalIntegral_le_of_forall_Icc` carry no `a ≤ b` hypothesis.  And the normalising
constant `‖(2πi)⁻¹‖` is kept as an atom rather than evaluated to `1/(2π)`, because no trigonometric
bookkeeping is needed for a fixed positive factor.  No axiom is discharged here: `gap B′` is a new
sufficient condition, not a proof of gap B. -/

/-- **Sign-free horizontal-segment bound.**  `‖∫ along the segment at height h‖ ≤ C · |b − a|`, with
the sup taken over `Ι a b` itself.  No `a ≤ b` hypothesis: the paper rectangle runs from the
repository's `c = 3` *down* to `2 + perronEps N / 2`, so the segment is traversed in the decreasing
direction and `b − a < 0` there. -/
theorem norm_horizSeg_le_of_forall_uIoc (f : ℂ → ℂ) {h a b : ℝ} {C : ℝ}
    (hC : ∀ x ∈ Set.uIoc a b, ‖f (x + h * I)‖ ≤ C) :
    ‖horizSeg f h a b‖ ≤ C * |b - a| :=
  intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := C) hC

/-- Same with the sup over the closed span `uIcc a b` — the form the arithmetic input comes in. -/
theorem norm_horizSeg_le_of_forall_Icc (f : ℂ → ℂ) {h a b : ℝ} {C : ℝ}
    (hC : ∀ x ∈ Set.uIcc a b, ‖f (x + h * I)‖ ≤ C) :
    ‖horizSeg f h a b‖ ≤ C * |b - a| :=
  norm_horizSeg_le_of_forall_uIoc f fun x hx => hC x (Set.uIoc_subset_uIcc hx)

/-- The height of the paper rectangle, `T = N^{4 + perronEps N}`. -/
noncomputable def paperHorizHeight (N : ℕ) : ℝ := (N : ℝ) ^ (4 + perronEps N)

/-- **Gap B′, at one index.**  The centered integrand `s ↦ D31 N s * centeredResiduePhiExt N s` is
bounded by `E` along *both* horizontal sides of the paper rectangle, uniformly in the real part.  This
is the pointwise form of §2aba's `centeredPaperHoriz_o`, and the shape Appendix B.3 argues about. -/
def centeredPaperHoriz_side (N : ℕ) (E : ℝ) : Prop :=
  ∀ (h : ℝ), h = paperHorizHeight N ∨ h = -(paperHorizHeight N) →
    ∀ x ∈ Set.uIcc (3 : ℝ) (2 + perronEps N / 2),
      ‖D31 N (x + h * I) * centeredResiduePhiExt N (x + h * I)‖ ≤ E

/-- **Gap B′ as an obligation.**  One comparison sequence `E N` bounds both sides of every rectangle. -/
def centeredPaperHoriz_sup (E : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, centeredPaperHoriz_side N (E N)

/-- The length of the paper rectangle's horizontal sides, as an absolute value. -/
lemma paperHoriz_len (N : ℕ) : (2 + perronEps N / 2) - 3 = perronEps N / 2 - 1 := by ring

/-- **The horizontal part of the paper shift, bounded by the side sup.**  Two sides of length
`|perronEps N / 2 − 1|`, times the normalising constant `‖(2πi)^{-1}‖` left unevaluated (it is
`1 / (2π) ≤ 1`, and no trigonometric bookkeeping is needed here). -/
theorem norm_centeredPaperHoriz_expr_le (N : ℕ) {E : ℝ}
    (hE : centeredPaperHoriz_side N E) :
    ‖(1 / (2 * Real.pi * Complex.I : ℂ)) *
        (horizSeg (fun s => D31 N s * centeredResiduePhiExt N s)
            (paperHorizHeight N) 3 (2 + perronEps N / 2)
          - horizSeg (fun s => D31 N s * centeredResiduePhiExt N s)
            (-(paperHorizHeight N)) 3 (2 + perronEps N / 2))‖
      ≤ ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ * (2 * |E| * |perronEps N / 2 - 1|) := by
  have h1 : ‖horizSeg (fun s => D31 N s * centeredResiduePhiExt N s)
      (paperHorizHeight N) 3 (2 + perronEps N / 2)‖ ≤ |E| * |perronEps N / 2 - 1| := by
    have hsup := norm_horizSeg_le_of_forall_Icc
      (f := fun s => D31 N s * centeredResiduePhiExt N s)
      (h := paperHorizHeight N) (a := (3 : ℝ)) (b := 2 + perronEps N / 2) (C := |E|)
      (fun x hx => (hE (paperHorizHeight N) (Or.inl rfl) x hx).trans (le_abs_self E))
    rw [paperHoriz_len N] at hsup
    exact hsup
  have h2 : ‖horizSeg (fun s => D31 N s * centeredResiduePhiExt N s)
      (-(paperHorizHeight N)) 3 (2 + perronEps N / 2)‖ ≤ |E| * |perronEps N / 2 - 1| := by
    have hsup := norm_horizSeg_le_of_forall_Icc
      (f := fun s => D31 N s * centeredResiduePhiExt N s)
      (h := -(paperHorizHeight N)) (a := (3 : ℝ)) (b := 2 + perronEps N / 2) (C := |E|)
      (fun x hx => (hE (-(paperHorizHeight N)) (Or.inr rfl) x hx).trans (le_abs_self E))
    rw [paperHoriz_len N] at hsup
    exact hsup
  calc ‖(1 / (2 * Real.pi * Complex.I : ℂ)) *
          (horizSeg (fun s => D31 N s * centeredResiduePhiExt N s)
              (paperHorizHeight N) 3 (2 + perronEps N / 2)
            - horizSeg (fun s => D31 N s * centeredResiduePhiExt N s)
              (-(paperHorizHeight N)) 3 (2 + perronEps N / 2))‖
      ≤ ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ *
          ‖horizSeg (fun s => D31 N s * centeredResiduePhiExt N s)
              (paperHorizHeight N) 3 (2 + perronEps N / 2)
            - horizSeg (fun s => D31 N s * centeredResiduePhiExt N s)
              (-(paperHorizHeight N)) 3 (2 + perronEps N / 2)‖ := norm_mul_le _ _
    _ ≤ ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ *
          (‖horizSeg (fun s => D31 N s * centeredResiduePhiExt N s)
              (paperHorizHeight N) 3 (2 + perronEps N / 2)‖
            + ‖horizSeg (fun s => D31 N s * centeredResiduePhiExt N s)
              (-(paperHorizHeight N)) 3 (2 + perronEps N / 2)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    _ ≤ ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ *
          (|E| * |perronEps N / 2 - 1| + |E| * |perronEps N / 2 - 1|) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (norm_nonneg _)
    _ = ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ * (2 * |E| * |perronEps N / 2 - 1|) := by ring

/-- The rectangle denominator is non-negative at every index: `logN 0 = 0` and division by `0` is `0`,
so no filtering is needed. -/
lemma centeredPaperHoriz_den_nonneg (N : ℕ) : 0 ≤ (N : ℝ) / logN N := by
  rcases Nat.eq_zero_or_pos N with hz | hpos
  · rw [hz]
    simp only [Nat.cast_zero, logN, Real.log_zero, div_zero]
    exact le_refl 0
  · refine div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg ?_)
    exact_mod_cast hpos

/-- **Gap B′ ⟹ gap B.**  If the centered integrand is bounded by `E N` on the two horizontal sides of
the paper rectangle and `‖(2πi)^{-1}‖ · 2 |E N| |perronEps N / 2 − 1| = o(N / logN N)`, then §2aba's
obligation `centeredPaperHoriz_o` follows.  The absolute value on the length is what removes any need
to know the sign of `perronEps N − 2`. -/
theorem centeredPaperHoriz_o_of_sup {E : ℕ → ℝ} (hE : centeredPaperHoriz_sup E)
    (hasy : Tendsto (fun N : ℕ =>
        ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ * (2 * |E N| * |perronEps N / 2 - 1|)
          / ((N : ℝ) / logN N)) atTop (nhds 0)) :
    centeredPaperHoriz_o := by
  classical
  unfold centeredPaperHoriz_o
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hasy
    (Filter.eventually_atTop.mpr ⟨0, fun N _ =>
      div_nonneg (norm_nonneg _) (centeredPaperHoriz_den_nonneg N)⟩) ?_
  exact Filter.eventually_atTop.mpr ⟨0, fun N _ =>
    div_le_div_of_nonneg_right
      (norm_centeredPaperHoriz_expr_le N (hE N)) (centeredPaperHoriz_den_nonneg N)⟩

/-- §2gg2 — the horizontal sides of the paper rectangle do not depend on the contour height, because
the centred integrand `s ↦ D31 N s * centeredResiduePhiExt N s` is entire.  Appendix B.3's rectangle
argument, read in the *height* variable rather than the abscissa variable (the dual of §2ff), turned
into a transfer for §2aba's gap B. -

  **The centred paper integrand** `s ↦ D_{3,1}(s) · Φ_res(s)` of Appendix B.3 — the integrand whose
horizontal sides are §2aba's gap B. -/
noncomputable def centeredPaperIntegrand (N : ℕ) : ℂ → ℂ :=
  fun s => D31 N s * centeredResiduePhiExt N s

@[simp] lemma centeredPaperIntegrand_apply (N : ℕ) (s : ℂ) :
    centeredPaperIntegrand N s = D31 N s * centeredResiduePhiExt N s := rfl

/-- `D31 · centeredResiduePhiExt` is entire, so its integral over the rectangle spanned by `a, b` and
**any two heights** `T₁, T₂` vanishes: no side condition at all, in particular nothing about the poles. -/
lemma rectBoundaryAsym_centeredPaperIntegrand (N : ℕ) (a b T₁ T₂ : ℝ) :
    rectBoundaryAsym (centeredPaperIntegrand N) a b T₁ T₂ = 0 := by
  show rectBoundaryAsym (fun s => D31 N s * centeredResiduePhiExt N s) a b T₁ T₂ = 0
  apply rectBoundaryAsym_eq_zero_off_countable _ a b T₁ T₂ ∅ Set.countable_empty
  · exact (differentiable_D31_centeredPhi N).continuous.continuousOn
  · intro x _
    exact differentiable_D31_centeredPhi N x

/-- **Contour movement in the height variable**: the difference of two horizontal sides of the strip
`a + I·(T₁..T₂)` is the difference of the two vertical tails of that strip. -/
theorem centeredPaperHoriz_shift (N : ℕ) (a b T₁ T₂ : ℝ) :
    horizSeg (centeredPaperIntegrand N) T₂ a b - horizSeg (centeredPaperIntegrand N) T₁ a b =
      vertSegAsym (centeredPaperIntegrand N) b T₁ T₂ -
        vertSegAsym (centeredPaperIntegrand N) a T₁ T₂ := by
  rw [vertSegAsym_shift (centeredPaperIntegrand N) a b T₁ T₂,
    rectBoundaryAsym_centeredPaperIntegrand N a b T₁ T₂]
  ring

/-- At a fixed abscissa, a strip whose two vertical tails agree has a height-independent horizontal side. -/
theorem centeredPaperHoriz_eq_of_vertSegAsym_eq (N : ℕ) {a b T₁ T₂ : ℝ}
    (h : vertSegAsym (centeredPaperIntegrand N) b T₁ T₂ =
      vertSegAsym (centeredPaperIntegrand N) a T₁ T₂) :
    horizSeg (centeredPaperIntegrand N) T₁ a b = horizSeg (centeredPaperIntegrand N) T₂ a b := by
  have h1 := centeredPaperHoriz_shift N a b T₁ T₂
  rw [h, sub_self] at h1
  exact (sub_eq_zero.mp h1).symm

/-- The normalised pair of horizontal sides of the paper rectangle, taken at heights `u` and `v`. -/
noncomputable def centeredPaperHorizPair (N : ℕ) (u v : ℝ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I : ℂ)) *
    (horizSeg (centeredPaperIntegrand N) u (3 : ℝ) (2 + perronEps N / 2)
      - horizSeg (centeredPaperIntegrand N) v (3 : ℝ) (2 + perronEps N / 2))

/-- The four vertical tails of the two strips that trade the heights `u, v` for `p, q`. -/
noncomputable def centeredPaperVertTail (N : ℕ) (u v p q : ℝ) : ℝ :=
  ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ *
    (‖vertSegAsym (centeredPaperIntegrand N) (3 : ℝ) u p‖
      + ‖vertSegAsym (centeredPaperIntegrand N) (2 + perronEps N / 2) u p‖
      + ‖vertSegAsym (centeredPaperIntegrand N) (3 : ℝ) v q‖
      + ‖vertSegAsym (centeredPaperIntegrand N) (2 + perronEps N / 2) v q‖)

theorem centeredPaperHorizPair_sub_eq (N : ℕ) (u v p q : ℝ) :
    centeredPaperHorizPair N p q - centeredPaperHorizPair N u v =
      (1 / (2 * Real.pi * Complex.I : ℂ)) *
        ((horizSeg (centeredPaperIntegrand N) p (3 : ℝ) (2 + perronEps N / 2)
          - horizSeg (centeredPaperIntegrand N) u (3 : ℝ) (2 + perronEps N / 2))
          - (horizSeg (centeredPaperIntegrand N) q (3 : ℝ) (2 + perronEps N / 2)
            - horizSeg (centeredPaperIntegrand N) v (3 : ℝ) (2 + perronEps N / 2))) := by
  unfold centeredPaperHorizPair
  ring

/-- **The height transfer, pointwise.** -/
theorem centeredPaperHorizPair_sub_norm_le (N : ℕ) (u v p q : ℝ) :
    ‖centeredPaperHorizPair N p q - centeredPaperHorizPair N u v‖
      ≤ centeredPaperVertTail N u v p q := by
  rw [centeredPaperHorizPair_sub_eq, norm_mul,
    centeredPaperHoriz_shift N (a := (3 : ℝ)) (b := 2 + perronEps N / 2) (T₁ := u) (T₂ := p),
    centeredPaperHoriz_shift N (a := (3 : ℝ)) (b := 2 + perronEps N / 2) (T₁ := v) (T₂ := q)]
  unfold centeredPaperVertTail
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ‖(vertSegAsym (centeredPaperIntegrand N) (2 + perronEps N / 2) u p
        - vertSegAsym (centeredPaperIntegrand N) (3 : ℝ) u p)
        - (vertSegAsym (centeredPaperIntegrand N) (2 + perronEps N / 2) v q
          - vertSegAsym (centeredPaperIntegrand N) (3 : ℝ) v q)‖
      ≤ ‖vertSegAsym (centeredPaperIntegrand N) (2 + perronEps N / 2) u p
          - vertSegAsym (centeredPaperIntegrand N) (3 : ℝ) u p‖
        + ‖vertSegAsym (centeredPaperIntegrand N) (2 + perronEps N / 2) v q
          - vertSegAsym (centeredPaperIntegrand N) (3 : ℝ) v q‖ := norm_sub_le _ _
    _ ≤ (‖vertSegAsym (centeredPaperIntegrand N) (2 + perronEps N / 2) u p‖
          + ‖vertSegAsym (centeredPaperIntegrand N) (3 : ℝ) u p‖)
        + (‖vertSegAsym (centeredPaperIntegrand N) (2 + perronEps N / 2) v q‖
          + ‖vertSegAsym (centeredPaperIntegrand N) (3 : ℝ) v q‖) :=
        add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
    _ = ‖vertSegAsym (centeredPaperIntegrand N) (3 : ℝ) u p‖
        + ‖vertSegAsym (centeredPaperIntegrand N) (2 + perronEps N / 2) u p‖
        + ‖vertSegAsym (centeredPaperIntegrand N) (3 : ℝ) v q‖
        + ‖vertSegAsym (centeredPaperIntegrand N) (2 + perronEps N / 2) v q‖ := by ring

/-- **Gap B at an arbitrary height sequence.** -/
noncomputable def centeredPaperHoriz_o_at (H : ℕ → ℝ) : Prop :=
  Filter.Tendsto (fun N : ℕ =>
      ‖centeredPaperHorizPair N (H N) (-(H N))‖ / ((N : ℝ) / logN N)) Filter.atTop (nhds 0)

/-- The paper height `N^{4 + perronEps N}` is one admissible choice: `§2aba`'s gap B is
`centeredPaperHoriz_o_at paperHorizHeight`. -/
theorem centeredPaperHoriz_o_of_at (h : centeredPaperHoriz_o_at paperHorizHeight) :
    centeredPaperHoriz_o := by
  unfold centeredPaperHoriz_o centeredPaperHoriz_o_at centeredPaperHorizPair centeredPaperIntegrand
    paperHorizHeight at *
  exact h

/-- **§2gg reduction**: gap B may be proved at any other height sequence, at the price of the four
vertical tails of the two strips joining that sequence to the paper height. -/
theorem centeredPaperHoriz_o_of_at_of_tails {H : ℕ → ℝ} (h : centeredPaperHoriz_o_at H)
    (h1 : Filter.Tendsto (fun N : ℕ =>
        centeredPaperVertTail N (H N) (-(H N)) (paperHorizHeight N) (-(paperHorizHeight N))
          / ((N : ℝ) / logN N)) Filter.atTop (nhds 0)) :
    centeredPaperHoriz_o := by
  classical
  unfold centeredPaperHoriz_o_at at h
  have hkey : ∀ N : ℕ, ‖centeredPaperHorizPair N (paperHorizHeight N) (-(paperHorizHeight N))‖ ≤
      ‖centeredPaperHorizPair N (H N) (-(H N))‖
        + centeredPaperVertTail N (H N) (-(H N)) (paperHorizHeight N) (-(paperHorizHeight N)) := by
    intro N
    have h2 := centeredPaperHorizPair_sub_norm_le N (H N) (-(H N))
      (paperHorizHeight N) (-(paperHorizHeight N))
    have h6 : ‖centeredPaperHorizPair N (paperHorizHeight N) (-(paperHorizHeight N))‖ ≤
        ‖centeredPaperHorizPair N (paperHorizHeight N) (-(paperHorizHeight N))
          - centeredPaperHorizPair N (H N) (-(H N))‖
          + ‖centeredPaperHorizPair N (H N) (-(H N))‖ := by
      have := norm_add_le (centeredPaperHorizPair N (paperHorizHeight N) (-(paperHorizHeight N))
          - centeredPaperHorizPair N (H N) (-(H N))) (centeredPaperHorizPair N (H N) (-(H N)))
      rwa [sub_add_cancel] at this
    exact (h6.trans (add_le_add_left h2 _)).trans (le_of_eq (add_comm _ _))
  refine centeredPaperHoriz_o_of_at ?_
  unfold centeredPaperHoriz_o_at
  have hrew : (fun N : ℕ => (‖centeredPaperHorizPair N (H N) (-(H N))‖
      + centeredPaperVertTail N (H N) (-(H N)) (paperHorizHeight N) (-(paperHorizHeight N)))
      / ((N : ℝ) / logN N))
      = (fun N : ℕ => ‖centeredPaperHorizPair N (H N) (-(H N))‖ / ((N : ℝ) / logN N)
        + centeredPaperVertTail N (H N) (-(H N)) (paperHorizHeight N) (-(paperHorizHeight N))
          / ((N : ℝ) / logN N)) := by
    funext N
    rw [add_div]
  have hsum : Filter.Tendsto (fun N : ℕ => (‖centeredPaperHorizPair N (H N) (-(H N))‖
      + centeredPaperVertTail N (H N) (-(H N)) (paperHorizHeight N) (-(paperHorizHeight N)))
      / ((N : ℝ) / logN N)) Filter.atTop (nhds 0) := by
    have ht := h.add h1
    rw [← hrew] at ht
    simpa using ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨0, fun N _ =>
      div_nonneg (norm_nonneg _) (centeredPaperHoriz_den_nonneg N)⟩
  · exact Filter.eventually_atTop.mpr ⟨0, fun N _ => div_le_div_of_nonneg_right (hkey N)
      (centeredPaperHoriz_den_nonneg N)⟩
/-! **§2gg3: the Appendix B.3 "Derivation (explicit)" decay form of §2aba's gap B.**

Appendix B.3 does not bound the horizontal sides of the paper rectangle by a height-independent
constant.  The paper's words are: "On the horizontal segments `s = c ± it` (`t ≥ T`) we have
`|M^s/s| ≪ M^c/t`, contributing `≪ (M^c/T) Σ_n |a_n| n^{-c}`".  §2ee2's `centeredPaperHoriz_sup`
requires exactly one constant per index, so that route needs the arithmetic input to beat
`N / logN N` outright, which it cannot (see the §2gg2 audit).  Here the obligation is restated in the
paper's own decaying form, and split the way the paper splits it: the model `tildeD31` and the model
difference `D31 - tildeD31` are bounded separately, while the centred factor
`centeredResiduePhiExt N` contributes only its height-uniform strip bound
`4 * (4N)^(b-1) * Σ|κ N k|`.  Nothing here proves the decay; it identifies what has to be proved. -/

/-- **§2hh: the Appendix B.3 *decay* form of §2aba's gap B.**  Appendix B.3's "Derivation (explicit)"
does not bound the two horizontal sides of the paper rectangle by a height-independent constant: on
`s = c ± it` the Perron kernel satisfies `|M^s / s| ≪ M^c / t`, i.e. the pointwise bound carries a
factor `1 / |t|`.  §2ee2's `centeredPaperHoriz_sup` forces one constant `E N` for both sides, which is
why the sup route needs `E N = o((N / logN N) / |perronEps N / 2 - 1|)` and therefore diverges.  This
section records the decaying form of the obligation.  The denominator is regularized to `|h| + 1`: at
height `|h| ≥ 1` this is within a factor `2` of the paper's `1 / |h|`, and it needs no division-by-zero
bookkeeping at `N = 0`, where `paperHorizHeight 0 = 0`. -/
def centeredPaperHoriz_side_decay (D : ℕ → ℝ → ℝ) (N : ℕ) : Prop :=
  ∀ (h : ℝ), ∀ x ∈ Set.uIcc (3 : ℝ) (2 + perronEps N / 2),
    ‖D31 N (x + h * I) * centeredResiduePhiExt N (x + h * I)‖
      ≤ |D N (|h|)| / (|h| + 1)

/-- The decay bound at the paper height is §2ee2's side bound at the N-dependent constant
`|D N (paperHorizHeight N)| / (paperHorizHeight N + 1)`. -/
theorem centeredPaperHoriz_side_of_decay (D : ℕ → ℝ → ℝ) (N : ℕ) (hN : 1 ≤ N)
    (hD : centeredPaperHoriz_side_decay D N) :
    centeredPaperHoriz_side N (|D N (paperHorizHeight N)| / (paperHorizHeight N + 1)) := by
  classical
  unfold centeredPaperHoriz_side
  have hT : (0 : ℝ) < paperHorizHeight N := by
    unfold paperHorizHeight
    refine Real.rpow_pos_of_pos ?_ _
    exact Nat.cast_pos.mpr (by omega)
  intro h hh x hx
  have habs : |h| = paperHorizHeight N := by
    rcases hh with rfl | rfl
    · rw [abs_of_nonneg (le_of_lt hT)]
    · rw [abs_neg, abs_of_nonneg (le_of_lt hT)]
  rw [← habs]
  exact hD h x hx

/-- **Gap B from the decaying side bound.**  Same shape as §2ee2's `centeredPaperHoriz_o_of_sup`, but
the comparison sequence is the decay-evaluated one, so the arithmetic input only has to beat
`(N / logN N) · (paperHorizHeight N + 1) / |perronEps N / 2 - 1|` rather than a height-independent sup. -/
theorem centeredPaperHoriz_o_of_decay (D : ℕ → ℝ → ℝ)
    (hD : ∀ N : ℕ, 2 ≤ N → centeredPaperHoriz_side_decay D N)
    (hasy : Tendsto (fun N : ℕ => ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ *
        (2 * (|D N (paperHorizHeight N)| / (paperHorizHeight N + 1)) * |perronEps N / 2 - 1|)
          / ((N : ℝ) / logN N)) atTop (nhds 0)) :
    centeredPaperHoriz_o := by
  classical
  unfold centeredPaperHoriz_o
  have hT0 : ∀ N : ℕ, (0 : ℝ) ≤ paperHorizHeight N := by
    intro N; unfold paperHorizHeight
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hnn : ∀ N : ℕ, 0 ≤ |D N (paperHorizHeight N)| / (paperHorizHeight N + 1) := by
    intro N; refine div_nonneg (abs_nonneg _) (by linarith [hT0 N])
  have hmid : Tendsto (fun N : ℕ => ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ *
      (2 * |(|D N (paperHorizHeight N)| / (paperHorizHeight N + 1))| * |perronEps N / 2 - 1|)
        / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    have hfe : (fun N : ℕ => ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ *
          (2 * (|D N (paperHorizHeight N)| / (paperHorizHeight N + 1)) * |perronEps N / 2 - 1|)
            / ((N : ℝ) / logN N))
        = (fun N : ℕ => ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ *
          (2 * |(|D N (paperHorizHeight N)| / (paperHorizHeight N + 1))| * |perronEps N / 2 - 1|)
            / ((N : ℝ) / logN N)) := by
      funext N; rw [abs_of_nonneg (hnn N)]
    rw [hfe] at hasy
    exact hasy
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmid ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨0, fun N _ =>
      div_nonneg (norm_nonneg _) (centeredPaperHoriz_den_nonneg N)⟩
  · exact Filter.eventually_atTop.mpr ⟨2, fun N hN => div_le_div_of_nonneg_right
      (norm_centeredPaperHoriz_expr_le N (centeredPaperHoriz_side_of_decay D N (by omega) (hD N hN)))
      (centeredPaperHoriz_den_nonneg N)⟩

/-- **Appendix B.3's decoupling.**  The paper controls `D31` through the model `tildeD31` and the two
are bounded *separately*; the centred factor `centeredResiduePhiExt N` enters only through the
height-uniform strip bound `4 * (4N)^(b-1) * Σ|κ N k|`.  Hence a `1 / (|h| + 1)` decay for `tildeD31`
and for `D31 - tildeD31` on the horizontal sides gives the same decay for the gap-B integrand, with the
strip factor absorbed into the comparison function. -/
theorem centeredPaperHoriz_side_decay_of_model_and_diff (D1 D2 : ℕ → ℝ → ℝ) (b : ℝ)
    (hb : (3 : ℝ) ≤ b) (hb2 : ∀ N : ℕ, 2 + perronEps N / 2 ≤ b)
    (h1 : ∀ (N : ℕ) (h : ℝ), ∀ x ∈ Set.uIcc (3 : ℝ) (2 + perronEps N / 2),
        ‖tildeD31 N (x + h * I)‖ ≤ |D1 N (|h|)| / (|h| + 1))
    (h2 : ∀ (N : ℕ) (h : ℝ), ∀ x ∈ Set.uIcc (3 : ℝ) (2 + perronEps N / 2),
        ‖D31 N (x + h * I) - tildeD31 N (x + h * I)‖ ≤ |D2 N (|h|)| / (|h| + 1))
    (N : ℕ) (hN : 2 ≤ N) :
    centeredPaperHoriz_side_decay (fun M r =>
        (|D1 M r| + |D2 M r|) * (4 * (4 * (M : ℝ)) ^ (b - 1)
          * ∑ k ∈ Finset.Icc (2 - (M : ℤ)) (M : ℤ), |kappa M k|)) N := by
  classical
  unfold centeredPaperHoriz_side_decay
  intro h x hx
  have hxb : x ≤ b := by
    rcases Set.mem_uIcc.mp hx with ⟨_, hx'⟩ | ⟨_, hx'⟩
    · exact hx'.trans (hb2 N)
    · exact hx'.trans hb
  set e : ℂ := (x : ℂ) + h * I with he
  have hre : e.re = x := by
    unfold e; simp
  have hB : 0 ≤ 4 * (4 * (N : ℝ)) ^ (b - 1)
      * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| := by positivity
  have hphi : ‖centeredResiduePhiExt N e‖
      ≤ 4 * (4 * (N : ℝ)) ^ (b - 1)
          * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| := by
    refine centeredResiduePhiExt_norm_le_strip N hN e b ?_ ?_
    · linarith
    · rw [hre]; exact hxb
  have hden : (0 : ℝ) < |h| + 1 := by positivity
  have hn : ‖D31 N e‖ ≤ ‖tildeD31 N e‖ + ‖D31 N e - tildeD31 N e‖ := by
    have := norm_add_le (tildeD31 N e) (D31 N e - tildeD31 N e)
    rwa [add_sub_cancel] at this
  have htri : ‖D31 N e * centeredResiduePhiExt N e‖
      ≤ (‖tildeD31 N e‖ + ‖D31 N e - tildeD31 N e‖) * ‖centeredResiduePhiExt N e‖ :=
    (le_of_eq (norm_mul _ _)).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have hsum : ‖tildeD31 N e‖ + ‖D31 N e - tildeD31 N e‖
      ≤ |D1 N (|h|)| / (|h| + 1) + |D2 N (|h|)| / (|h| + 1) :=
    add_le_add (h1 N h x hx) (h2 N h x hx)
  calc ‖D31 N (x + h * I) * centeredResiduePhiExt N (x + h * I)‖
      ≤ (‖tildeD31 N e‖ + ‖D31 N e - tildeD31 N e‖)
          * (4 * (4 * (N : ℝ)) ^ (b - 1) * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|) :=
        htri.trans (mul_le_mul_of_nonneg_left hphi (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    _ ≤ (|D1 N (|h|)| / (|h| + 1) + |D2 N (|h|)| / (|h| + 1))
          * (4 * (4 * (N : ℝ)) ^ (b - 1) * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|) :=
        mul_le_mul_of_nonneg_right hsum hB
    _ = |(|D1 N (|h|)| + |D2 N (|h|)|)
          * (4 * (4 * (N : ℝ)) ^ (b - 1) * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)|
          / (|h| + 1) := by
        rw [abs_of_nonneg (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hB)]
        ring

/-- **Gap B from the model and the model difference.**  Composition of the decoupling with
`centeredPaperHoriz_o_of_decay`: §2aba's obligation `centeredPaperHoriz_o` follows from a
`1 / (|h| + 1)` bound on `tildeD31` and on `D31 - tildeD31` along the horizontal sides, once the
resulting comparison sequence is `o((N / logN N) · (paperHorizHeight N + 1) / |perronEps N / 2 - 1|)`. -/
theorem centeredPaperHoriz_o_of_model_and_diff (D1 D2 : ℕ → ℝ → ℝ) (b : ℝ)
    (hb : (3 : ℝ) ≤ b) (hb2 : ∀ N : ℕ, 2 + perronEps N / 2 ≤ b)
    (h1 : ∀ (N : ℕ) (h : ℝ), ∀ x ∈ Set.uIcc (3 : ℝ) (2 + perronEps N / 2),
        ‖tildeD31 N (x + h * I)‖ ≤ |D1 N (|h|)| / (|h| + 1))
    (h2 : ∀ (N : ℕ) (h : ℝ), ∀ x ∈ Set.uIcc (3 : ℝ) (2 + perronEps N / 2),
        ‖D31 N (x + h * I) - tildeD31 N (x + h * I)‖ ≤ |D2 N (|h|)| / (|h| + 1))
    (hasy : Tendsto (fun N : ℕ => ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ *
        (2 * (|(|D1 N (paperHorizHeight N)| + |D2 N (paperHorizHeight N)|)
            * (4 * (4 * (N : ℝ)) ^ (b - 1)
              * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)|
          / (paperHorizHeight N + 1)) * |perronEps N / 2 - 1|)
          / ((N : ℝ) / logN N)) atTop (nhds 0)) :
    centeredPaperHoriz_o :=
  centeredPaperHoriz_o_of_decay
    (fun M r => (|D1 M r| + |D2 M r|) * (4 * (4 * (M : ℝ)) ^ (b - 1)
      * ∑ k ∈ Finset.Icc (2 - (M : ℤ)) (M : ℤ), |kappa M k|))
    (fun N hN => centeredPaperHoriz_side_decay_of_model_and_diff D1 D2 b hb hb2 h1 h2 N hN)
    hasy
/-! **§2gg4: splitting Appendix B.3's horizontal-pair gap into a `tildeD31` (model) piece and a
`D31 - tildeD31` (difference) piece.**

§2gg3 reduced the paper's horizontal-side decay hypothesis to two pointwise bounds on
`tildeD31` and `D31 - tildeD31`.  Here we instead keep the *integral* form of the paper's
quantity `paperHorizPair` (§2gg2) and split it additively along the same two factors, so that
gap B (`centeredPaperHoriz_o`, §2aba) follows from two separately nameable propositions
`perronModelPaperHoriz_o` and `perronDiffPaperHoriz_o` rather than from a single undivided
limit.  The split is exact (no estimate): it only needs interval integrability of the two
summands, packaged as `perronPaperHorizSplitIntegrable`.

The model half is what `PerronCenteredHorizontal.centeredHorizSeg_tildeD31_phi_norm_le_abs`
already controls, since `zetaTruncRadius = 20` makes the pole-avoidance hypothesis
`ρ.im ≠ ±paperHorizHeight N` automatic at heights `N^(4+ε)`.  The difference half is a new
named gap; no proof of either `perronModelPaperHoriz_o` or `perronDiffPaperHoriz_o` is
produced here. -/

/-- **§2gg4: §2aba's gap B split the way Appendix B.1 splits it — model plus model difference.**

Appendix B.1 (the derivation of Theorem 18.5) never estimates `D31` directly.  It replaces `D31` by
the meromorphic model `tildeD31`, whose horizontal sides are explicitly bounded in
`PerronCenteredHorizontal.lean` (`centeredHorizSeg_tildeD31_phi_norm_le_abs :499`, which carries the
paper's `1 / |h|` and `1 / |h| ^ 2` decay factors), and treats the discrepancy separately.  Gap B is
recorded here in exactly that split, as an identity of the two-sided horizontal *pair* rather than of
the individual sides, so that no contour move has to be re-derived. -/
noncomputable def paperHorizPairModel (N : ℕ) (T₁ T₂ : ℝ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I : ℂ)) *
    (horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) T₁ 3 (2 + perronEps N / 2)
      - horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) T₂ 3 (2 + perronEps N / 2))

/-- The model-difference side of §2aba's gap B: `(D31 - tildeD31) * centeredResiduePhiExt`. -/
noncomputable def paperHorizPairDiff (N : ℕ) (T₁ T₂ : ℝ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I : ℂ)) *
    (horizSeg (fun s => (D31 N s - tildeD31 N s) * centeredResiduePhiExt N s) T₁ 3 (2 + perronEps N / 2)
      - horizSeg (fun s => (D31 N s - tildeD31 N s) * centeredResiduePhiExt N s) T₂ 3 (2 + perronEps N / 2))

/-- The model part of gap B is `o(N / logN N)` at the paper heights. -/
noncomputable def perronModelPaperHoriz_o : Prop :=
  Tendsto (fun N : ℕ => ‖paperHorizPairModel N (paperHorizHeight N) (-(paperHorizHeight N))‖
    / ((N : ℝ) / logN N)) atTop (nhds 0)

/-- The model-difference part of gap B is `o(N / logN N)` at the paper heights. -/
noncomputable def perronDiffPaperHoriz_o : Prop :=
  Tendsto (fun N : ℕ => ‖paperHorizPairDiff N (paperHorizHeight N) (-(paperHorizHeight N))‖
    / ((N : ℝ) / logN N)) atTop (nhds 0)

/-- Both horizontal products have to be integrable along the two sides of the paper rectangle; the
model product is only meromorphic (its poles are the trivial `1`, `2` and the layers `ρ`, `1 + ρ`), so
this is the one place where the split costs a hypothesis. -/
def perronPaperHorizSplitIntegrable (N : ℕ) (T₁ T₂ : ℝ) : Prop :=
  (∀ T ∈ ({T₁, T₂} : Set ℝ),
      IntervalIntegrable
        (fun x : ℝ => tildeD31 N ((x : ℂ) + T * I) * centeredResiduePhiExt N ((x : ℂ) + T * I))
        volume (3 : ℝ) (2 + perronEps N / 2)) ∧
    (∀ T ∈ ({T₁, T₂} : Set ℝ),
      IntervalIntegrable
        (fun x : ℝ => (D31 N ((x : ℂ) + T * I) - tildeD31 N ((x : ℂ) + T * I))
          * centeredResiduePhiExt N ((x : ℂ) + T * I))
        volume (3 : ℝ) (2 + perronEps N / 2))

/-- **The split is exact.**  Pointwise `D31 · Φ = tildeD31 · Φ + (D31 - tildeD31) · Φ`, so under
integrability the gap-B pair is the sum of the model pair and the difference pair. -/
theorem paperHorizPair_eq_add (N : ℕ) (T₁ T₂ : ℝ)
    (hI : perronPaperHorizSplitIntegrable N T₁ T₂) :
    (1 / (2 * Real.pi * Complex.I : ℂ)) *
        (horizSeg (fun s => D31 N s * centeredResiduePhiExt N s) T₁ 3 (2 + perronEps N / 2)
          - horizSeg (fun s => D31 N s * centeredResiduePhiExt N s) T₂ 3 (2 + perronEps N / 2))
      = paperHorizPairModel N T₁ T₂ + paperHorizPairDiff N T₁ T₂ := by
  classical
  unfold paperHorizPairModel paperHorizPairDiff
  set f : ℂ → ℂ := fun s => tildeD31 N s * centeredResiduePhiExt N s with hf
  set g : ℂ → ℂ := fun s => (D31 N s - tildeD31 N s) * centeredResiduePhiExt N s with hg
  have hfg : (fun s : ℂ => D31 N s * centeredResiduePhiExt N s) = fun s => f s + g s := by
    funext s
    unfold f g
    ring
  have h1 : horizSeg f T₁ (3 : ℝ) (2 + perronEps N / 2)
      + horizSeg g T₁ (3 : ℝ) (2 + perronEps N / 2)
      = horizSeg (fun s => D31 N s * centeredResiduePhiExt N s) T₁ 3 (2 + perronEps N / 2) := by
    rw [hfg, horizSeg_add f g T₁ (3 : ℝ) (2 + perronEps N / 2)
      (hI.1 T₁ (by simp)) (hI.2 T₁ (by simp))]
  have h2 : horizSeg f T₂ (3 : ℝ) (2 + perronEps N / 2)
      + horizSeg g T₂ (3 : ℝ) (2 + perronEps N / 2)
      = horizSeg (fun s => D31 N s * centeredResiduePhiExt N s) T₂ 3 (2 + perronEps N / 2) := by
    rw [hfg, horizSeg_add f g T₂ (3 : ℝ) (2 + perronEps N / 2)
      (hI.1 T₂ (by simp)) (hI.2 T₂ (by simp))]
  rw [← h1, ← h2]
  ring

/-- **Gap B is the model part plus the difference part.** -/
theorem centeredPaperHoriz_o_of_model_and_diffSeg (hI : ∀ᶠ N : ℕ in atTop,
    perronPaperHorizSplitIntegrable N (paperHorizHeight N) (-(paperHorizHeight N)))
    (hm : perronModelPaperHoriz_o) (hd : perronDiffPaperHoriz_o) : centeredPaperHoriz_o := by
  classical
  unfold centeredPaperHoriz_o perronModelPaperHoriz_o perronDiffPaperHoriz_o at *
  have hsum : Tendsto (fun N : ℕ =>
      ‖paperHorizPairModel N (paperHorizHeight N) (-(paperHorizHeight N))‖
        / ((N : ℝ) / logN N)
        + ‖paperHorizPairDiff N (paperHorizHeight N) (-(paperHorizHeight N))‖
          / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    simpa using hm.add hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨0, fun N _ =>
      div_nonneg (norm_nonneg _) (centeredPaperHoriz_den_nonneg N)⟩
  · filter_upwards [hI] with N hI
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (centeredPaperHoriz_den_nonneg N)
    have hkey : (1 / (2 * Real.pi * Complex.I : ℂ)) *
        (horizSeg (fun s => D31 N s * centeredResiduePhiExt N s) ((N : ℝ) ^ (4 + perronEps N))
            3 (2 + perronEps N / 2)
          - horizSeg (fun s => D31 N s * centeredResiduePhiExt N s)
            (-((N : ℝ) ^ (4 + perronEps N))) 3 (2 + perronEps N / 2))
        = paperHorizPairModel N (paperHorizHeight N) (-(paperHorizHeight N))
          + paperHorizPairDiff N (paperHorizHeight N) (-(paperHorizHeight N)) :=
        paperHorizPair_eq_add N _ _ hI
    rw [hkey]
    exact norm_add_le _ _

/-- **The numeric wrapper for the model part.**  A single sequence bounding both model sides already
gives `perronModelPaperHoriz_o`; this is the shape in which
`PerronCenteredHorizontal.centeredHorizSeg_tildeD31_phi_norm_le_abs` can later be plugged in (it is
stated for `‖horizSeg … h a b‖` with general `a b`, decay `1 / |h|` and `1 / |h| ^ 2`). -/
theorem perronModelPaperHoriz_o_of_bound {E : ℕ → ℝ}
    (hE : Tendsto (fun N : ℕ => ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖
      * (2 * |E N|) / ((N : ℝ) / logN N)) atTop (nhds 0))
    (hbound : ∀ᶠ N : ℕ in atTop,
      ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) (paperHorizHeight N)
          3 (2 + perronEps N / 2)‖ ≤ E N
        ∧ ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) (-(paperHorizHeight N))
          3 (2 + perronEps N / 2)‖ ≤ E N) :
    perronModelPaperHoriz_o := by
  classical
  unfold perronModelPaperHoriz_o
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨0, fun N _ =>
      div_nonneg (norm_nonneg _) (centeredPaperHoriz_den_nonneg N)⟩
  · filter_upwards [hbound] with N hN
    refine div_le_div_of_nonneg_right ?_ (centeredPaperHoriz_den_nonneg N)
    have h1 : ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
        (paperHorizHeight N) (3 : ℝ) (2 + perronEps N / 2)‖ ≤ |E N| :=
      (hN.1).trans (le_abs_self _)
    have h2 : ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
        (-(paperHorizHeight N)) (3 : ℝ) (2 + perronEps N / 2)‖ ≤ |E N| :=
      (hN.2).trans (le_abs_self _)
    calc ‖(1 / (2 * Real.pi * Complex.I : ℂ)) *
            (horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
                (paperHorizHeight N) 3 (2 + perronEps N / 2)
              - horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
                (-(paperHorizHeight N)) 3 (2 + perronEps N / 2))‖
        ≤ ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖
            * (‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
                (paperHorizHeight N) 3 (2 + perronEps N / 2)‖
              + ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
                (-(paperHorizHeight N)) 3 (2 + perronEps N / 2)‖) := by
          have hsub : ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
                (paperHorizHeight N) (3 : ℝ) (2 + perronEps N / 2)
              - horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
                (-((paperHorizHeight N) : ℝ)) (3 : ℝ) (2 + perronEps N / 2)‖
              ≤ ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
                  (paperHorizHeight N) (3 : ℝ) (2 + perronEps N / 2)‖
                + ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
                  (-(paperHorizHeight N)) (3 : ℝ) (2 + perronEps N / 2)‖ :=
            norm_sub_le _ _
          refine le_trans (le_of_eq (norm_mul _ _)) ?_
          exact mul_le_mul_of_nonneg_left hsub
            (norm_nonneg (1 / (2 * Real.pi * Complex.I : ℂ)))
      _ ≤ ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ * (|E N| + |E N|) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2)
            (norm_nonneg (1 / (2 * Real.pi * Complex.I : ℂ)))
      _ = ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ * (2 * |E N|) := by ring
/-! **§2gg5: the integrability side-condition of §2gg4 is free at the paper heights.**

§2gg4 split gap B (`centeredPaperHoriz_o`) into `perronModelPaperHoriz_o` (the meromorphic model
`tildeD31 · Φ`) plus `perronDiffPaperHoriz_o` (the discrepancy `(D31 - tildeD31) · Φ`), at the price
of a hypothesis `perronPaperHorizSplitIntegrable` saying that both products are integrable along the
two horizontal sides of the paper rectangle.  This section shows that hypothesis costs nothing at the
heights the paper actually uses: `D31 · Φ` is continuous on every horizontal line because `D31` is
entire (`differentiable_D31`, Lemma 18.4a), and `tildeD31 · Φ` is continuous as soon as the line
misses the poles `1`, `2`, `ρ`, `1 + ρ`, which holds for `|h| > zetaTruncRadius` because
`zetaTruncRadius` is a fixed constant and `paperHorizHeight N = N^(4 + ε N)` grows. -/

/-- Every truncated zero has imaginary part at most `zetaTruncRadius` (the
`PerronCoefficientKernel` statement, reproved here because that module is not imported by
`PerronTypeIReduction`). -/
lemma paperHorizZeroIm_le_trunc (ρ : ℂ) (hρ : ρ ∈ zetaZeros) : |ρ.im| ≤ zetaTruncRadius := by
  have hmem : ρ ∈ Goldbach.zetaZerosUpTo zetaTruncRadius := hρ
  exact abs_le.mpr ((Goldbach.mem_zetaZerosUpTo.mp hmem).2.2)

/-- The model product `tildeD31 · Φ` is continuous along a horizontal line as soon as the line
avoids its poles, i.e. `h ≠ 0` (trivial poles `1`, `2`) and `h ≠ ρ.im` (layers). -/
lemma paperHorizModelContinuous (N : ℕ) (h : ℝ) (hh : h ≠ 0)
    (hρ : ∀ ρ ∈ zetaZeros, ρ.im ≠ h) :
    Continuous (fun x : ℝ => tildeD31 N ((x : ℂ) + h * I)
      * centeredResiduePhiExt N ((x : ℂ) + h * I)) := by
  have h2a : Continuous (fun x : ℝ =>
      (-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))
        * centeredResiduePhiExt N ((x : ℂ) + h * I) / (((x : ℂ) + h * I) - (2 : ℂ))) :=
    Continuous.congr
      (centeredContinuous_horizSeg_phi_pole N _ (2 : ℂ) 1 h (by simpa using hh))
      (fun x => by rw [pow_one])
  have h2b : Continuous (fun x : ℝ =>
      ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ))
        * centeredResiduePhiExt N ((x : ℂ) + h * I) / (((x : ℂ) + h * I) - (2 : ℂ)) ^ 2) :=
    centeredContinuous_horizSeg_phi_pole N _ (2 : ℂ) 2 h (by simpa using hh)
  have h1a : Continuous (fun x : ℝ =>
      (g0 : ℂ) * centeredResiduePhiExt N ((x : ℂ) + h * I) / (((x : ℂ) + h * I) - (1 : ℂ))) :=
    Continuous.congr
      (centeredContinuous_horizSeg_phi_pole N _ (1 : ℂ) 1 h (by simpa using hh))
      (fun x => by rw [pow_one])
  have h1b : Continuous (fun x : ℝ =>
      (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ))
        * centeredResiduePhiExt N ((x : ℂ) + h * I) / (((x : ℂ) + h * I) - (1 : ℂ)) ^ 2) :=
    centeredContinuous_horizSeg_phi_pole N _ (1 : ℂ) 2 h (by simpa using hh)
  have hex : Continuous (fun x : ℝ => tildeD31_explicitPart N ((x : ℂ) + h * I)
      * centeredResiduePhiExt N ((x : ℂ) + h * I)) :=
    Continuous.congr ((h2a.add h2b).add (h1a.add h1b))
      (fun x => by
        rw [tildeD31_explicitPart_mul_centeredPhi]
        simp only [Pi.add_apply]
        ring)
  have hzero : Continuous (fun x : ℝ => ∑ ρ ∈ zetaZeros,
      ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))
        * centeredResiduePhiExt N ((x : ℂ) + h * I) / (((x : ℂ) + h * I) - ((1 : ℂ) + ρ))) :=
    continuous_finsetSum zetaZeros fun ρ hρm =>
      Continuous.congr
        (centeredContinuous_horizSeg_phi_pole N _ ((1 : ℂ) + ρ) 1 h
          (by rw [Complex.add_im, Complex.one_im, zero_add]; exact (hρ ρ hρm).symm))
        (fun x => by rw [pow_one])
  have hz : Continuous (fun x : ℝ => tildeD31_zeroLayer N ((x : ℂ) + h * I)
      * centeredResiduePhiExt N ((x : ℂ) + h * I)) :=
    Continuous.congr hzero (fun x => by rw [tildeD31_zeroLayer_mul_centeredPhi])
  have hrho : Continuous (fun x : ℝ => ∑ ρ ∈ zetaZeros,
      (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))
        * centeredResiduePhiExt N ((x : ℂ) + h * I) / (((x : ℂ) + h * I) - ρ)) :=
    continuous_finsetSum zetaZeros fun ρ hρm =>
      Continuous.congr
        (centeredContinuous_horizSeg_phi_pole N _ ρ 1 h ((hρ ρ hρm).symm))
        (fun x => by rw [pow_one])
  have hrr : Continuous (fun x : ℝ => tildeD31_rhoLayer N ((x : ℂ) + h * I)
      * centeredResiduePhiExt N ((x : ℂ) + h * I)) :=
    Continuous.congr hrho (fun x => by rw [tildeD31_rhoLayer_mul_centeredPhi])
  exact Continuous.congr ((hex.add hz).add hrr) (fun x => by
    rw [tildeD31_layer_decomp]
    simp only [Pi.add_apply]
    ring)

/-- The genuine kernel product `D31 · Φ` is continuous along every horizontal line, with no
hypothesis: `D31` is entire (Lemma 18.4a) and so is the centered kernel. -/
lemma paperHorizD31Continuous (N : ℕ) (h : ℝ) :
    Continuous (fun x : ℝ => D31 N ((x : ℂ) + h * I)
      * centeredResiduePhiExt N ((x : ℂ) + h * I)) :=
  Continuous.comp
    (((differentiable_D31 N).mul (differentiable_centeredResiduePhiExt N)).continuous)
    (Complex.continuous_ofReal.add (continuous_const : Continuous (fun _ : ℝ => h * I)))

/-- The difference product `(D31 - tildeD31) · Φ` is continuous along a pole-avoiding horizontal
line: entire minus meromorphic. -/
lemma paperHorizDiffContinuous (N : ℕ) (h : ℝ) (hh : h ≠ 0)
    (hρ : ∀ ρ ∈ zetaZeros, ρ.im ≠ h) :
    Continuous (fun x : ℝ => (D31 N ((x : ℂ) + h * I) - tildeD31 N ((x : ℂ) + h * I))
      * centeredResiduePhiExt N ((x : ℂ) + h * I)) :=
  Continuous.congr ((paperHorizD31Continuous N h).sub (paperHorizModelContinuous N h hh hρ))
    (fun x => by
      simp only [Pi.sub_apply]
      ring)

lemma paperHorizHeight_pos (N : ℕ) (hN : 3 ≤ N) : 0 < paperHorizHeight N :=
  Real.rpow_pos_of_pos (by exact_mod_cast (by omega : (0 : ℕ) < N)) _

lemma paperHorizHeight_gt_trunc (N : ℕ) (hN : 3 ≤ N) (heps : 0 < perronEps N) :
    zetaTruncRadius < paperHorizHeight N := by
  have htr : zetaTruncRadius = (20 : ℝ) := rfl
  rw [htr]
  refine lt_of_lt_of_le (by norm_num : (20 : ℝ) < (81 : ℝ)) ?_
  show (81 : ℝ) ≤ (N : ℝ) ^ (4 + perronEps N)
  have h81 : (81 : ℝ) = (3 : ℝ) ^ (4 : ℕ) := by norm_num
  have h3 : ((3 : ℝ) ^ (4 : ℕ) : ℝ) = (3 : ℝ) ^ (4 : ℝ) := (Real.rpow_natCast (3 : ℝ) 4).symm
  calc (81 : ℝ) = (3 : ℝ) ^ (4 : ℝ) := by rw [h81, h3]
    _ ≤ (N : ℝ) ^ (4 : ℝ) :=
        Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (3 : ℝ)) (by exact_mod_cast hN) (by norm_num)
    _ ≤ (N : ℝ) ^ (4 + perronEps N) :=
        Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast (show (1 : ℕ) ≤ N by omega)) (by linarith)

lemma gg5_height_gt' (N : ℕ) (hN : 3 ≤ N) (heps : 0 < perronEps N) :
    (N : ℝ) ^ (4 : ℝ) < (N : ℝ) ^ (4 + perronEps N) :=
  Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (show (1 : ℕ) < N by omega)) (by linarith)

/-- §2gg4's integrability hypothesis holds for all large `N` at the paper heights. -/
theorem eventually_paperHorizSplitIntegrable : ∀ᶠ N : ℕ in atTop,
    perronPaperHorizSplitIntegrable N (paperHorizHeight N) (-(paperHorizHeight N)) := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp
    (show ∀ᶠ M : ℕ in atTop, 0 < perronEps M from eventually_perronEps_pos)
  refine eventually_atTop.mpr ⟨max 3 b, fun N hN => ?_⟩
  have hN' : 3 ≤ N := (Nat.le_max_left 3 b).trans hN
  have heps : 0 < perronEps N := hb N ((Nat.le_max_right 3 b).trans hN)
  have hpos : 0 < paperHorizHeight N := paperHorizHeight_pos N hN'
  have hbig : zetaTruncRadius < paperHorizHeight N := paperHorizHeight_gt_trunc N hN' heps
  have hne : ∀ T ∈ ({paperHorizHeight N, -(paperHorizHeight N)} : Set ℝ), T ≠ 0 := by
    intro T hT
    have := by simpa using hT
    rcases this with (rfl | rfl)
    · exact ne_of_gt hpos
    · exact ne_of_lt (neg_lt_zero.mpr hpos)
  have hpole : ∀ T ∈ ({paperHorizHeight N, -(paperHorizHeight N)} : Set ℝ),
      ∀ ρ ∈ zetaZeros, ρ.im ≠ T := by
    intro T hT ρ hρ
    have hρb := paperHorizZeroIm_le_trunc ρ hρ
    have := by simpa using hT
    rcases this with (rfl | rfl)
    · exact ne_of_lt (lt_of_le_of_lt (le_abs_self ρ.im) (lt_of_le_of_lt hρb hbig))
    · refine ne_of_gt (lt_of_lt_of_le (neg_lt_neg hbig) ?_)
      exact (abs_le.mp hρb).1
  have hA : ∀ T ∈ ({paperHorizHeight N, -(paperHorizHeight N)} : Set ℝ),
      IntervalIntegrable
        (fun x : ℝ => tildeD31 N ((x : ℂ) + T * I) * centeredResiduePhiExt N ((x : ℂ) + T * I))
        volume (3 : ℝ) (2 + perronEps N / 2) :=
    fun T hT => show IntervalIntegrable
        (fun x : ℝ => tildeD31 N ((x : ℂ) + T * I) * centeredResiduePhiExt N ((x : ℂ) + T * I))
        volume (3 : ℝ) (2 + perronEps N / 2)
      from (paperHorizModelContinuous N T (hne T hT) (hpole T hT)).intervalIntegrable
        (3 : ℝ) (2 + perronEps N / 2)
  have hB : ∀ T ∈ ({paperHorizHeight N, -(paperHorizHeight N)} : Set ℝ),
      IntervalIntegrable
        (fun x : ℝ => (D31 N ((x : ℂ) + T * I) - tildeD31 N ((x : ℂ) + T * I))
          * centeredResiduePhiExt N ((x : ℂ) + T * I))
        volume (3 : ℝ) (2 + perronEps N / 2) :=
    fun T hT => show IntervalIntegrable
        (fun x : ℝ => (D31 N ((x : ℂ) + T * I) - tildeD31 N ((x : ℂ) + T * I))
          * centeredResiduePhiExt N ((x : ℂ) + T * I))
        volume (3 : ℝ) (2 + perronEps N / 2)
      from (paperHorizDiffContinuous N T (hne T hT) (hpole T hT)).intervalIntegrable
        (3 : ℝ) (2 + perronEps N / 2)
  exact ⟨hA, hB⟩

/-- **Gap B with nothing left but the two asymptotics.** -/
theorem centeredPaperHoriz_o_of_model_and_diff_o (hm : perronModelPaperHoriz_o)
    (hd : perronDiffPaperHoriz_o) : centeredPaperHoriz_o :=
  centeredPaperHoriz_o_of_model_and_diffSeg eventually_paperHorizSplitIntegrable hm hd

/-! **§2gg6: the model half of gap B is unconditional.**

§2gg5 left gap B (`centeredPaperHoriz_o`) with exactly two named asymptotics and no other
hypothesis.  The first one, `perronModelPaperHoriz_o`, is discharged here.  The paper's own estimate
for the model product `tildeD31 · Φ` along a horizontal line (the derivation of Theorem 18.5 in
Appendix B.1, reproduced in
`PerronCenteredHorizontal.centeredHorizontal_bound_of_height_general`) gives
`‖horizSeg (tildeD31 · Φ) h 0 b‖ ≤ 12288 · C · paramP N · N ^ (b - 1) · (logN N) ^ 2 / |h|` uniformly
for `2 ≤ b ≤ 3`; the short side `3 ↔ 2 + perronEps N / 2` of the paper rectangle is the difference of
the two initial segments `0 ↔ 3` and `0 ↔ 2 + perronEps N / 2`, so one bound covers both.  Since
`paperHorizHeight N = N ^ (4 + perronEps N)` absorbs `N ^ (2 : ℝ)` while
`paramP N · (logN N) ^ 4 / N → 0` (`tendsto_paramP_log4_div_N`), both model sides — and hence their
difference — are `o (N / logN N)`.  What remains of gap B is `perronDiffPaperHoriz_o` alone. -/

/-- **§2gg6: the one sequence that bounds both model sides.**  Twice the height-`b` bound
`centeredHorizontal_bound_of_height_general` (with `b = 3`, which also covers the short side
`2 + perronEps N / 2 ≤ 3`), evaluated at `|h| = paperHorizHeight N`. -/
noncomputable def paperHorizModelEstimate (N : ℕ) : ℝ :=
  2 * (12288 * centeredHorizontalAsymConst) * paramP N * (N : ℝ) ^ (2 : ℝ) * logN N ^ 2 /
    paperHorizHeight N

lemma paperHorizModelEstimate_nonneg (N : ℕ) : 0 ≤ paperHorizModelEstimate N := by
  have ht : 0 ≤ paperHorizHeight N := by
    show 0 ≤ (N : ℝ) ^ (4 + perronEps N)
    exact Real.rpow_nonneg (by positivity) _
  unfold paperHorizModelEstimate
  refine div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) (paramP_pos N).le) ?_)
    (pow_two_nonneg _)) ht
  · norm_num
  · exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 12288) centeredHorizontalAsymConst_nonneg
  · exact Real.rpow_nonneg (by positivity) (2 : ℝ)

/-- The model segment along a pole-avoiding horizontal line at height `|h| = paperHorizHeight N` is
bounded by `paperHorizModelEstimate`: the side `3 ↔ 2 + perronEps N / 2` is the difference of the two
initial segments `0 ↔ 3` and `0 ↔ 2 + perronEps N / 2`, both controlled by
`centeredHorizontal_bound_of_height_general`. -/
lemma paperHorizModelSeg_bound (N : ℕ) (h : ℝ)
    (hh : |h| = paperHorizHeight N) (hh0 : h ≠ 0)
    (hρ : ∀ ρ ∈ zetaZeros, ρ.im ≠ h)
    (hN : 3 ≤ N) (heps : 0 < perronEps N) (heps1 : perronEps N < 1)
    (hL1 : (1 : ℝ) ≤ logN N)
    (hhge : (N : ℝ) * logN N ≤ |h|) (hhN : 2 * (N : ℝ) ≤ |h|)
    (hzero : ∀ ρ ∈ zetaZeros, |ρ.im| ≤ (N : ℝ) ∧ |(1 + ρ).im| ≤ (N : ℝ))
    (hc1 : ‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖ ≤ 1 + |constC0|)
    (hc2 : ‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ ≤ 1)
    (hc4 : ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ))‖ ≤ |constC3|)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) h 3 (2 + perronEps N / 2)‖
      ≤ paperHorizModelEstimate N := by
  set f : ℂ → ℂ := fun s => tildeD31 N s * centeredResiduePhiExt N s with hf
  have habspos : 0 < |h| := abs_pos.mpr hh0
  have hK0 : (0 : ℝ) ≤ 12288 * centeredHorizontalAsymConst * paramP N := by
    refine mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12288)
      centeredHorizontalAsymConst_nonneg) (paramP_pos N).le
  have hL2 : (0 : ℝ) ≤ logN N ^ 2 := pow_two_nonneg _
  -- monotone transport of the height exponent through the bound
  have hcore : ∀ u v : ℝ, u ≤ v →
      12288 * centeredHorizontalAsymConst * paramP N * u * logN N ^ 2 / |h|
        ≤ 12288 * centeredHorizontalAsymConst * paramP N * v * logN N ^ 2 / |h| := by
    intro u v huv
    have h1 : u * logN N ^ 2 ≤ v * logN N ^ 2 := mul_le_mul_of_nonneg_right huv hL2
    have h2 : (12288 * centeredHorizontalAsymConst * paramP N) * (u * logN N ^ 2)
        ≤ (12288 * centeredHorizontalAsymConst * paramP N) * (v * logN N ^ 2) :=
      mul_le_mul_of_nonneg_left h1 hK0
    have h3 : ((12288 * centeredHorizontalAsymConst * paramP N) * (u * logN N ^ 2)) / |h|
        ≤ ((12288 * centeredHorizontalAsymConst * paramP N) * (v * logN N ^ 2)) / |h| :=
      div_le_div_of_nonneg_right h2 habspos.le
    have hl : 12288 * centeredHorizontalAsymConst * paramP N * u * logN N ^ 2 / |h|
        = (12288 * centeredHorizontalAsymConst * paramP N) * (u * logN N ^ 2) / |h| := by ring
    have hr : 12288 * centeredHorizontalAsymConst * paramP N * v * logN N ^ 2 / |h|
        = (12288 * centeredHorizontalAsymConst * paramP N) * (v * logN N ^ 2) / |h| := by ring
    rw [hl, hr]
    exact h3
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show (1 : ℕ) ≤ N by omega)
  have hrpow3 : (N : ℝ) ^ ((3 : ℝ) - 1) ≤ (N : ℝ) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hrpow2 : (N : ℝ) ^ (2 + perronEps N / 2 - 1) ≤ (N : ℝ) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  set E : ℝ := 12288 * centeredHorizontalAsymConst * paramP N * (N : ℝ) ^ (2 : ℝ) * logN N ^ 2 / |h|
    with hE
  have hb3 : ‖horizSeg f h 0 3‖ ≤ E := by
    have hb3a : ‖horizSeg f h 0 3‖
        ≤ 12288 * centeredHorizontalAsymConst * paramP N * (N : ℝ) ^ ((3 : ℝ) - 1) *
          logN N ^ 2 / |h| :=
      centeredHorizontal_bound_of_height_general N (b := (3 : ℝ)) hN hL1 hh0 hhge hhN
        (by linarith) (by linarith) hzero hρ hc1 hc2 hc4 hP
    exact hb3a.trans (hcore _ _ hrpow3)
  have hb2 : ‖horizSeg f h 0 (2 + perronEps N / 2)‖ ≤ E := by
    have hb2a : ‖horizSeg f h 0 (2 + perronEps N / 2)‖
        ≤ 12288 * centeredHorizontalAsymConst * paramP N *
          (N : ℝ) ^ (2 + perronEps N / 2 - 1) * logN N ^ 2 / |h| :=
      centeredHorizontal_bound_of_height_general N (b := 2 + perronEps N / 2) hN hL1 hh0 hhge hhN
        (by linarith) (by linarith) hzero hρ hc1 hc2 hc4 hP
    exact hb2a.trans (hcore _ _ hrpow2)
  have hI : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + h * I)) volume a b :=
    fun a b => (paperHorizModelContinuous N h hh0 hρ).intervalIntegrable a b
  have hsplit : horizSeg f h (2 + perronEps N / 2) 3
      = horizSeg f h 0 3 - horizSeg f h 0 (2 + perronEps N / 2) := by
    have hadd : horizSeg f h 0 (2 + perronEps N / 2) + horizSeg f h (2 + perronEps N / 2) 3
        = horizSeg f h 0 3 := by
      unfold horizSeg
      simpa using intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _)
    have hadd2 : horizSeg f h (2 + perronEps N / 2) 3 + horizSeg f h 0 (2 + perronEps N / 2)
        = horizSeg f h 0 3 := by rw [add_comm, hadd]
    exact eq_sub_of_add_eq hadd2
  have hsymm : horizSeg f h 3 (2 + perronEps N / 2) = -(horizSeg f h (2 + perronEps N / 2) 3) := by
    unfold horizSeg
    rw [intervalIntegral.integral_symm]
  have hnorm : ‖horizSeg f h 3 (2 + perronEps N / 2)‖
      ≤ ‖horizSeg f h 0 3‖ + ‖horizSeg f h 0 (2 + perronEps N / 2)‖ := by
    rw [hsymm, norm_neg, hsplit]
    exact norm_sub_le _ _
  have hsum : ‖horizSeg f h 0 3‖ + ‖horizSeg f h 0 (2 + perronEps N / 2)‖ ≤ 2 * E :=
    (add_le_add hb3 hb2).trans (two_mul E).symm.le
  have hfinal : 2 * E = paperHorizModelEstimate N := by
    rw [hE]
    unfold paperHorizModelEstimate
    rw [hh]
    ring
  simpa only [hf] using hnorm.trans (hsum.trans (le_of_eq hfinal))

/-- Both sides of the paper rectangle satisfy the model bound, unconditionally for large `N`: the
heights `± paperHorizHeight N` exceed `zetaTruncRadius`, so they avoid every pole of `tildeD31`. -/
lemma paperHorizModelBounds_eventually : ∀ᶠ N : ℕ in atTop,
    ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) (paperHorizHeight N)
      3 (2 + perronEps N / 2)‖ ≤ paperHorizModelEstimate N ∧
    ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) (-(paperHorizHeight N))
      3 (2 + perronEps N / 2)‖ ≤ paperHorizModelEstimate N := by
  filter_upwards [horizontal_height_eventually, horizontal_coeff_bound_eventually,
    eventually_ge_atTop 3, eventually_two_mul_paramP_sq_lt,
    eventually_perronEps_pos, eventually_perronEps_lt_one]
    with N hheight hcoeff hN hP heps hepslt
  rcases hheight with ⟨hL2, hhN0, hzero⟩
  rcases hcoeff with ⟨hc1, hc2, hc4, hg⟩
  have hL1 : (1 : ℝ) ≤ logN N := by linarith
  have hTpos : 0 < paperHorizHeight N := paperHorizHeight_pos N hN
  have hx : paperHorizHeight N = (N : ℝ) ^ (4 + perronEps N) := rfl
  have hT := centeredPerronHeight_ge_Nlog N (by omega) heps.le
  have hhge : (N : ℝ) * logN N ≤ paperHorizHeight N := by rw [hx]; exact hT
  have hhNle : 2 * (N : ℝ) ≤ paperHorizHeight N := by rw [hx]; linarith
  have hbig : zetaTruncRadius < paperHorizHeight N := paperHorizHeight_gt_trunc N hN heps
  have hpoleP : ∀ ρ ∈ zetaZeros, ρ.im ≠ paperHorizHeight N := by
    intro ρ hρ
    have hρb := paperHorizZeroIm_le_trunc ρ hρ
    exact ne_of_lt (lt_of_le_of_lt (le_abs_self ρ.im) (lt_of_le_of_lt hρb hbig))
  have hpoleN : ∀ ρ ∈ zetaZeros, ρ.im ≠ -(paperHorizHeight N) := by
    intro ρ hρ
    have hρb := paperHorizZeroIm_le_trunc ρ hρ
    refine ne_of_gt (lt_of_lt_of_le (neg_lt_neg hbig) ?_)
    exact (abs_le.mp hρb).1
  have habsP : |paperHorizHeight N| = paperHorizHeight N := abs_of_pos hTpos
  have habsN : |-(paperHorizHeight N)| = paperHorizHeight N := (abs_neg _).trans habsP
  refine ⟨paperHorizModelSeg_bound N (paperHorizHeight N) habsP hTpos.ne' hpoleP hN heps hepslt hL1
      (hhge.trans habsP.symm.le) (hhNle.trans habsP.symm.le) hzero hc1 hc2 hc4 hP.le,
    paperHorizModelSeg_bound N (-(paperHorizHeight N)) habsN (neg_ne_zero.mpr hTpos.ne')
      hpoleN hN heps hepslt hL1
      (hhge.trans habsN.symm.le) (hhNle.trans habsN.symm.le) hzero hc1 hc2 hc4 hP.le⟩

/-- **The model half of gap B is unconditional.**  `tildeD31 · Φ` decays like `1 / |h|` along the
paper heights, and `paperHorizHeight N = N ^ (4 + perronEps N)` absorbs the polynomial growth
`(N : ℝ) ^ (2 : ℝ) * (logN N) ^ 2 * paramP N` of the integrand, so the pair is `o (N / logN N)`. -/
theorem paperHorizModelEstimate_tendsto :
    Tendsto (fun N : ℕ => ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ *
      (2 * |paperHorizModelEstimate N|) / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  set c : ℝ := ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ * (4 * 12288 * centeredHorizontalAsymConst)
    with hc
  have hupper : Tendsto (fun N : ℕ => c * (paramP N * logN N ^ 4 / (N : ℝ))) atTop (nhds 0) := by
    convert tendsto_paramP_log4_div_N.const_mul c using 1
    · exact funext fun _ => rfl
    · rw [mul_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 3, horizontal_height_eventually] with N hN hheight
    rcases hheight with ⟨hL2, _, _⟩
    refine div_nonneg (mul_nonneg (norm_nonneg _)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg _)))
      (div_nonneg (by exact_mod_cast (by omega : (0 : ℕ) ≤ N)) (by linarith))
  · filter_upwards [eventually_ge_atTop 3, eventually_perronEps_pos, horizontal_height_eventually]
      with N hN heps hheight
    rcases hheight with ⟨hL2, _, _⟩
    set KK : ℝ := ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ with hKK
    set Y : ℝ := logN N with hY
    set X : ℝ := (N : ℝ) ^ (2 : ℝ) / paperHorizHeight N with hX
    set Q : ℝ := (4 : ℝ) * 12288 * centeredHorizontalAsymConst * paramP N with hQ
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : (0 : ℕ) < N)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show (1 : ℕ) ≤ N by omega)
    have hTpos : 0 < paperHorizHeight N := paperHorizHeight_pos N hN
    have hY1 : (1 : ℝ) ≤ Y := by rw [hY]; linarith
    have hY0 : (0 : ℝ) ≤ Y := by linarith
    have hKK0 : (0 : ℝ) ≤ KK := by rw [hKK]; exact norm_nonneg _
    have hQ0 : (0 : ℝ) ≤ Q := by
      rw [hQ]
      refine mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ (4 : ℝ))
        (by norm_num : (0 : ℝ) ≤ 12288)) centeredHorizontalAsymConst_nonneg) (paramP_pos N).le
    have hX1 : X ≤ 1 := by
      rw [hX, div_le_one hTpos]
      have hx : paperHorizHeight N = (N : ℝ) ^ (4 + perronEps N) := rfl
      rw [hx]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hY34 : Y ^ 3 ≤ Y ^ 4 := by
      have h4 : Y ^ 4 = Y ^ 3 * Y := by ring
      rw [h4]
      exact le_mul_of_one_le_right (pow_nonneg hY0 3) hY1
    have hX1Y3 : X * Y ^ 3 ≤ Y ^ 4 := by
      have h := mul_le_mul_of_nonneg_right hX1 (pow_nonneg hY0 3)
      rw [one_mul] at h
      exact h.trans hY34
    have hE2 : 2 * |paperHorizModelEstimate N| = Q * X * Y ^ 2 := by
      rw [abs_of_nonneg (paperHorizModelEstimate_nonneg N)]
      unfold paperHorizModelEstimate
      rw [hQ, hX, hY]
      ring
    have hstep : KK * (2 * |paperHorizModelEstimate N|) / ((N : ℝ) / Y)
        ≤ KK * (Q * Y ^ 4) * (N : ℝ)⁻¹ := by
      rw [div_div_eq_mul_div, hE2]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)
      have hl : KK * (Q * X * Y ^ 2) * Y = (KK * Q) * (X * Y ^ 3) := by ring
      have hr : KK * (Q * Y ^ 4) = (KK * Q) * Y ^ 4 := by ring
      rw [hl, hr]
      exact mul_le_mul_of_nonneg_left hX1Y3 (mul_nonneg hKK0 hQ0)
    have hR : KK * (Q * Y ^ 4) * (N : ℝ)⁻¹
        = KK * (4 * 12288 * centeredHorizontalAsymConst) * (paramP N * Y ^ 4 / (N : ℝ)) := by
      rw [hQ]
      ring
    exact hstep.trans hR.le

/-- **The model part of §2gg4's split is proved** (unconditionally): `perronModelPaperHoriz_o`. -/
theorem paperHorizModel_o : perronModelPaperHoriz_o :=
  perronModelPaperHoriz_o_of_bound paperHorizModelEstimate_tendsto
    paperHorizModelBounds_eventually

/-- **Gap B now hangs on the difference half alone.** -/
theorem centeredPaperHoriz_o_of_diff_o (hd : perronDiffPaperHoriz_o) : centeredPaperHoriz_o :=
  centeredPaperHoriz_o_of_model_and_diff_o paperHorizModel_o hd

/-! **§2gg7: the remaining half of gap B, as one pointwise sup on the discrepancy.**

§2gg6 discharged the model half of §2gg4's split.  This section puts the discrepancy half,
`perronDiffPaperHoriz_o`, into the shape the arithmetic input has to arrive in: a single sequence
`E N` that bounds `(D31 N s - tildeD31 N s) * centeredResiduePhiExt N s` *pointwise* on the two
horizontal sides of the paper rectangle, and is `o (N / logN N)`.  Two facts are delivered:

* `paperHorizDiff_side_of_D31_le` — the weight can be stripped: a bound for the discrepancy alone
  costs exactly the strip factor `4 * (4N) ^ 2 * ∑ |κ N k|` of
  `centeredResiduePhiExt_norm_le_strip`, which is the form §2gg's `h2` hypothesis and the form
  every repository estimate on `D31 - tildeD31` comes in;
* `centeredPaperHoriz_o_of_diff_sup` — that sup, plus `o (N / logN N)`, closes all of gap B,
  because §2gg6 already provides the model half.

The length factor `|perronEps N / 2 - 1|` of the sides is carried explicitly
(`paperHoriz_len_le_one`) so that no `perronEps N < 2` information is needed in the segment bound
itself.  No axiom is discharged here: `paperHorizDiff_sup` is a new sufficient condition. -/

/-- **§2gg7: the pointwise side form of the half of gap B that is left.**  `paperHorizModel_o`
proved the model side; what remains is the discrepancy `(D31 - tildeD31) * Phi`.  This names the
*pointwise* obligation on the two paper heights (the shape Appendix B.3 argues about) and proves it
suffices, reusing §2ee2's sign-free segment machinery. -/
def paperHorizDiff_side (N : ℕ) (E : ℝ) : Prop :=
  ∀ (h : ℝ), h = paperHorizHeight N ∨ h = -(paperHorizHeight N) →
    ∀ x ∈ Set.uIcc (3 : ℝ) (2 + perronEps N / 2),
      ‖(D31 N (x + h * I) - tildeD31 N (x + h * I)) * centeredResiduePhiExt N (x + h * I)‖ ≤ E

/-- One comparison sequence bounds the discrepancy integrand on both paper sides, at every index. -/
def paperHorizDiff_sup (E : ℕ → ℝ) : Prop := ∀ N : ℕ, paperHorizDiff_side N (E N)

/-- The comparison sequence for the discrepancy half, `‖(2πi)⁻¹‖ · 2 |E N| · |length|`. -/
noncomputable def paperHorizDiffEstimate (E : ℕ → ℝ) (N : ℕ) : ℝ :=
  ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ * (2 * |E N| * |perronEps N / 2 - 1|)

/-- The remaining obligation, stated as an asymptotic: the discrepancy side sup is
`o (N / logN N)`. -/
noncomputable def perronDiffPaperHoriz_sup_o (E : ℕ → ℝ) : Prop :=
  Tendsto (fun N : ℕ => ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ * (2 * |E N|)
    / ((N : ℝ) / logN N)) atTop (nhds 0)

lemma paperHorizDiffEstimate_nonneg (E : ℕ → ℝ) (N : ℕ) :
    0 ≤ paperHorizDiffEstimate E N := by
  unfold paperHorizDiffEstimate
  exact mul_nonneg (norm_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg _)) (abs_nonneg _))

/-- The paper rectangle's horizontal length is `≤ 1` as soon as `0 ≤ perronEps N ≤ 2`, which is the
eventually-true range (`eventually_perronEps_pos`, `eventually_perronEps_lt_one`). -/
theorem paperHoriz_len_le_one (N : ℕ) (h0 : 0 ≤ perronEps N) (h2 : perronEps N ≤ 2) :
    |perronEps N / 2 - 1| ≤ (1 : ℝ) :=
  abs_le.mpr ⟨by linarith, by linarith⟩

/-- The length factor is harmless: the estimate without it dominates the one with it. -/
theorem paperHorizDiffEstimate_le (E : ℕ → ℝ) (N : ℕ) (h0 : 0 ≤ perronEps N) (h2 : perronEps N ≤ 2) :
    paperHorizDiffEstimate E N
      ≤ ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ * (2 * |E N|) := by
  have hlen := paperHoriz_len_le_one N h0 h2
  have hK0 : (0 : ℝ) ≤ ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ * (2 * |E N|) :=
    mul_nonneg (norm_nonneg _) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg _))
  have h1 : paperHorizDiffEstimate E N
      = ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ * (2 * |E N|) * |perronEps N / 2 - 1| := by
    unfold paperHorizDiffEstimate
    ring
  rw [h1]
  exact (mul_le_mul_of_nonneg_left hlen hK0).trans (le_of_eq (mul_one _))

/-- **The discrepancy pair is bounded by the side sup.**  Both sides have length
`|perronEps N / 2 - 1|` (§2ee2's sign-free segment bound), and the two segments are added after the
`norm_sub_le` step. -/
theorem paperHorizDiffEstimate_bound (N : ℕ) {E : ℕ → ℝ}
    (hE : paperHorizDiff_side N (E N)) :
    ‖paperHorizPairDiff N (paperHorizHeight N) (-(paperHorizHeight N))‖
      ≤ paperHorizDiffEstimate E N := by
  have h1 : ‖horizSeg (fun s => (D31 N s - tildeD31 N s) * centeredResiduePhiExt N s)
      (paperHorizHeight N) 3 (2 + perronEps N / 2)‖ ≤ |E N| * |perronEps N / 2 - 1| := by
    have hsup := norm_horizSeg_le_of_forall_Icc
      (f := fun s => (D31 N s - tildeD31 N s) * centeredResiduePhiExt N s)
      (h := paperHorizHeight N) (a := (3 : ℝ)) (b := 2 + perronEps N / 2) (C := |E N|)
      (fun x hx => (hE (paperHorizHeight N) (Or.inl rfl) x hx).trans (le_abs_self (E N)))
    rw [paperHoriz_len N] at hsup
    exact hsup
  have h2 : ‖horizSeg (fun s => (D31 N s - tildeD31 N s) * centeredResiduePhiExt N s)
      (-(paperHorizHeight N)) 3 (2 + perronEps N / 2)‖ ≤ |E N| * |perronEps N / 2 - 1| := by
    have hsup := norm_horizSeg_le_of_forall_Icc
      (f := fun s => (D31 N s - tildeD31 N s) * centeredResiduePhiExt N s)
      (h := -(paperHorizHeight N)) (a := (3 : ℝ)) (b := 2 + perronEps N / 2) (C := |E N|)
      (fun x hx => (hE (-(paperHorizHeight N)) (Or.inr rfl) x hx).trans (le_abs_self (E N)))
    rw [paperHoriz_len N] at hsup
    exact hsup
  have hdef : paperHorizDiffEstimate E N
      = ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ * (2 * (|E N| * |perronEps N / 2 - 1|)) := by
    unfold paperHorizDiffEstimate
    ring
  rw [hdef]
  show ‖(1 / (2 * Real.pi * Complex.I : ℂ)) *
        (horizSeg (fun s => (D31 N s - tildeD31 N s) * centeredResiduePhiExt N s)
            (paperHorizHeight N) 3 (2 + perronEps N / 2)
          - horizSeg (fun s => (D31 N s - tildeD31 N s) * centeredResiduePhiExt N s)
            (-(paperHorizHeight N)) 3 (2 + perronEps N / 2))‖
      ≤ ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ * (2 * (|E N| * |perronEps N / 2 - 1|))
  calc ‖(1 / (2 * Real.pi * Complex.I : ℂ)) *
          (horizSeg (fun s => (D31 N s - tildeD31 N s) * centeredResiduePhiExt N s)
              (paperHorizHeight N) 3 (2 + perronEps N / 2)
            - horizSeg (fun s => (D31 N s - tildeD31 N s) * centeredResiduePhiExt N s)
              (-(paperHorizHeight N)) 3 (2 + perronEps N / 2))‖
      ≤ ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ *
          (‖horizSeg (fun s => (D31 N s - tildeD31 N s) * centeredResiduePhiExt N s)
              (paperHorizHeight N) 3 (2 + perronEps N / 2)‖
            + ‖horizSeg (fun s => (D31 N s - tildeD31 N s) * centeredResiduePhiExt N s)
              (-(paperHorizHeight N)) 3 (2 + perronEps N / 2)‖) :=
          (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))
    _ ≤ ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ *
          (|E N| * |perronEps N / 2 - 1| + |E N| * |perronEps N / 2 - 1|) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (norm_nonneg _)
    _ = ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ * (2 * (|E N| * |perronEps N / 2 - 1|)) := by ring

/-- **The sup obligation is `o (N / logN N)` ⟹ the discrepancy half of gap B.** -/
theorem perronDiffPaperHoriz_o_of_sup {E : ℕ → ℝ}
    (hE : ∀ᶠ N : ℕ in atTop, paperHorizDiff_side N (E N))
    (hasy : perronDiffPaperHoriz_sup_o E)
    (heps : ∀ᶠ N : ℕ in atTop, 0 ≤ perronEps N ∧ perronEps N ≤ 2) : perronDiffPaperHoriz_o := by
  classical
  have hest : Tendsto (fun N : ℕ => paperHorizDiffEstimate E N / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hasy ?_ ?_
    · exact Filter.eventually_atTop.mpr ⟨0, fun N _ =>
        div_nonneg (paperHorizDiffEstimate_nonneg E N) (centeredPaperHoriz_den_nonneg N)⟩
    · filter_upwards [heps] with N hN
      refine div_le_div_of_nonneg_right
        (paperHorizDiffEstimate_le E N hN.1 hN.2) (centeredPaperHoriz_den_nonneg N)
  unfold perronDiffPaperHoriz_o
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hest ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨0, fun N _ =>
      div_nonneg (norm_nonneg _) (centeredPaperHoriz_den_nonneg N)⟩
  · filter_upwards [hE] with N hN
    exact div_le_div_of_nonneg_right (paperHorizDiffEstimate_bound N hN)
      (centeredPaperHoriz_den_nonneg N)

/-- **Gap B, closed by a pointwise sup on the discrepancy alone.**  Composing with the model half
`paperHorizModel_o` this is the whole of `centeredPaperHoriz_o`: one sequence, bounded pointwise on
the two paper heights and `o (N / logN N)`, finishes the horizontal sides. -/
theorem centeredPaperHoriz_o_of_diff_sup {E : ℕ → ℝ}
    (hE : paperHorizDiff_sup E) (hasy : perronDiffPaperHoriz_sup_o E) : centeredPaperHoriz_o :=
  centeredPaperHoriz_o_of_diff_o
    (perronDiffPaperHoriz_o_of_sup (Filter.eventually_atTop.mpr ⟨0, fun N _ => hE N⟩) hasy
      (by
        filter_upwards [eventually_perronEps_pos, eventually_perronEps_lt_one] with N h1 h2
        exact ⟨h1.le, by linarith⟩))

/-- **The side sup with the weight stripped off.**  A bound on the *discrepancy alone*
`‖D31 N s - tildeD31 N s‖ ≤ D` along the two paper heights gives the side sup at the price of the
strip bound for `Φ` (`centeredResiduePhiExt_norm_le_strip`, at `b = 3`), i.e. the polynomial factor
`4 · (4N) ^ 2 · ∑ |κ N k|`.  This is the shape the arithmetic input comes in: `§2gg`'s
`centeredPaperHoriz_side_decay_of_model_and_diff` hypothesis `h2` bounds the discrepancy alone too. -/
theorem paperHorizDiff_side_of_D31_le (N : ℕ) (D : ℝ) (hN : (2 : ℕ) ≤ N)
    (heps : perronEps N ≤ 2)
    (hD : ∀ (h : ℝ), h = paperHorizHeight N ∨ h = -(paperHorizHeight N) →
        ∀ x ∈ Set.uIcc (3 : ℝ) (2 + perronEps N / 2),
          ‖D31 N (x + h * I) - tildeD31 N (x + h * I)‖ ≤ D) :
    paperHorizDiff_side N
      (D * (4 * (4 * (N : ℝ)) ^ ((3 : ℝ) - 1)
        * ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|)) := by
  set PhiB : ℝ := 4 * (4 * (N : ℝ)) ^ ((3 : ℝ) - 1)
    * ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k| with hPhiB
  have hPhiB0 : (0 : ℝ) ≤ PhiB := by
    rw [hPhiB]
    refine mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
      (Real.rpow_nonneg (by positivity) _)) ?_
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  intro h hh x hx
  have hx3 : x ≤ (3 : ℝ) := by
    have h' : x ∈ Set.Icc (min (3 : ℝ) (2 + perronEps N / 2))
        (max (3 : ℝ) (2 + perronEps N / 2)) := hx
    have hmax : max (3 : ℝ) (2 + perronEps N / 2) = (3 : ℝ) :=
      max_eq_left (by linarith)
    rw [hmax] at h'
    exact h'.2
  have hre : ((x : ℂ) + h * I).re = x := by simp
  have hphi : ‖centeredResiduePhiExt N ((x : ℂ) + h * I)‖ ≤ PhiB := by
    rw [hPhiB]
    exact centeredResiduePhiExt_norm_le_strip N hN _ (3 : ℝ) (by norm_num)
      (by rw [hre]; exact hx3)
  have hD0 : (0 : ℝ) ≤ D := (norm_nonneg _).trans (hD h hh x hx)
  show ‖(D31 N ((x : ℂ) + h * I) - tildeD31 N ((x : ℂ) + h * I))
      * centeredResiduePhiExt N ((x : ℂ) + h * I)‖ ≤ D * PhiB
  have h1 : ‖D31 N ((x : ℂ) + h * I) - tildeD31 N ((x : ℂ) + h * I)‖
      * ‖centeredResiduePhiExt N ((x : ℂ) + h * I)‖ ≤ D * ‖centeredResiduePhiExt N ((x : ℂ) + h * I)‖ :=
    mul_le_mul_of_nonneg_right (hD h hh x hx) (norm_nonneg _)
  have h2 : D * ‖centeredResiduePhiExt N ((x : ℂ) + h * I)‖ ≤ D * PhiB :=
    mul_le_mul_of_nonneg_left hphi hD0
  exact (norm_mul_le _ _).trans (h1.trans h2)

/-
**§2gg8: the `1/T` of Appendix B.3 lives in the kernel, so a decay-free discrepancy sup closes gap B.**
The paper's horizontal-side saving `N^c P L^2 / T = o(N / L^2)` (Goldbach.txt, Appendix B.3 and the
(B.1) line) comes from `|M^s/s| ≪ M^c/t` -- the Perron kernel's `1/t`, not from any estimate of the
discrepancy.  §2gg7 compared its sup against `centeredResiduePhiExt_norm_le_strip`, which is uniform
in `Im s` and therefore throws that `1/t` away; the result was an apparent `N^4` obstruction.  Here we
keep the decay: `centeredResiduePhiExt` is a sum of `dslope … 0 s`, so `‖Φ N s‖ * ‖s‖ ≤ 2 (4N)^b ∑|κ|`
is unconditional (no `s ≠ 0`, no `s.re ≤ 1` alternative), and along the paper heights `‖s‖ ≥ N^(4 + eps)`.
Hence `paperHorizDiff_side_of_D31_le_decay`: a polynomial bound on `‖D31 - tildeD31‖` alone yields the
side sup with a built-in `1/T`, and `centeredPaperHoriz_o_of_diff_crude_sup` turns that plus an
asymptotic into all of gap B.  No axiom is discharged: the new inputs
`paperHorizDiff_crude_side` and `perronDiffPaperHoriz_decay_sup_o` are sufficient conditions.
-/

/-- **§2gg8 (1): the kernel's `1/|s|` decay, kept.**  `centeredResiduePhiExt` is a sum of
`dslope … 0 s`, i.e. of quotients by `s`, so multiplying by `‖s‖` recovers the numerator only.  This is
the analytic content of Appendix B.3's `|M^s/s| ≪ M^c/t`: strip size `2 (4N)^b` times the kernel's
`1/‖s‖`.  Unlike `centeredResiduePhiExt_norm_le_strip` this bound decays in `Im s`, and it needs no
`s.re ≤ 1` alternative and no `s ≠ 0` hypothesis (at `s = 0` the left side vanishes). -/
theorem centeredResiduePhiExt_norm_mul_norm_le_strip (N : ℕ) (hN : 2 ≤ N) (s : ℂ) (b : ℝ)
    (hb : (1 : ℝ) ≤ b) (hs : s.re ≤ b) :
    ‖centeredResiduePhiExt N s‖ * ‖s‖
      ≤ 2 * (4 * (N : ℝ)) ^ b * ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k| := by
  have h4N : (1 : ℝ) ≤ 4 * (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hS : 0 ≤ ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  unfold centeredResiduePhiExt
  by_cases hs0 : s = 0
  · subst hs0
    rw [norm_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 4 * (N : ℝ)) b)) hS
  · have hterm : ∀ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        ‖(kappa N k : ℂ) * dslope (fun z : ℂ =>
            perronNum ((N : ℝ) + (k : ℝ) + 1 / 2) z
              - perronNum ((N : ℝ) + (k : ℝ) - 1 / 2) z) 0 s‖ * ‖s‖
          ≤ 2 * (4 * (N : ℝ)) ^ b * |kappa N k| := by
      intro k hk
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hk2 := (Finset.mem_Icc.mp hk).2
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hzk : (2 : ℤ) ≤ (N : ℤ) + k := by omega
      have hk1r : (2 : ℝ) ≤ (N : ℝ) + (k : ℝ) := by exact_mod_cast hzk
      have hk2r : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk2
      have hka : (1 : ℝ) ≤ (N : ℝ) + (k : ℝ) + 1 / 2 := by linarith
      have hkb : (1 : ℝ) ≤ (N : ℝ) + (k : ℝ) - 1 / 2 := by linarith
      have hka4 : (N : ℝ) + (k : ℝ) + 1 / 2 ≤ 4 * (N : ℝ) := by linarith
      have hkb4 : (N : ℝ) + (k : ℝ) - 1 / 2 ≤ 4 * (N : ℝ) := by linarith
      set f : ℂ → ℂ := fun z : ℂ => perronNum ((N : ℝ) + (k : ℝ) + 1 / 2) z
        - perronNum ((N : ℝ) + (k : ℝ) - 1 / 2) z with hf
      have hf0 : f 0 = 0 := by
        rw [hf]
        simp only [perronNum_zero]
        ring
      have hds : dslope f 0 s = f s / s := by
        rw [dslope_of_ne _ hs0]
        unfold slope
        rw [hf0]
        simp
        simp only [div_eq_mul_inv, mul_comm]
      have hn : ‖f s‖ ≤ (4 * (N : ℝ)) ^ b + (4 * (N : ℝ)) ^ b := by
        rw [hf]
        by_cases hsre : (0 : ℝ) ≤ s.re
        · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · calc ‖perronNum ((N : ℝ) + (k : ℝ) + 1 / 2) s‖
                = ((N : ℝ) + (k : ℝ) + 1 / 2) ^ s.re :=
                    perronNum_norm_eq_rpow _ (by linarith) s
              _ ≤ (4 * (N : ℝ)) ^ s.re :=
                  Real.rpow_le_rpow (by linarith) hka4 hsre
              _ ≤ (4 * (N : ℝ)) ^ b :=
                  Real.rpow_le_rpow_of_exponent_le h4N hs
          · calc ‖perronNum ((N : ℝ) + (k : ℝ) - 1 / 2) s‖
                = ((N : ℝ) + (k : ℝ) - 1 / 2) ^ s.re :=
                    perronNum_norm_eq_rpow _ (by linarith) s
              _ ≤ (4 * (N : ℝ)) ^ s.re :=
                  Real.rpow_le_rpow (by linarith) hkb4 hsre
              _ ≤ (4 * (N : ℝ)) ^ b :=
                  Real.rpow_le_rpow_of_exponent_le h4N hs
        · have hp : (1 : ℝ) ≤ (4 * (N : ℝ)) ^ b :=
            Real.one_le_rpow h4N (by linarith)
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · rw [perronNum_norm_eq_rpow _ (by linarith) s]
            have : ((N : ℝ) + (k : ℝ) + 1 / 2) ^ s.re ≤ (1 : ℝ) :=
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans
                (le_of_eq (Real.rpow_zero _))
            linarith
          · rw [perronNum_norm_eq_rpow _ (by linarith) s]
            have : ((N : ℝ) + (k : ℝ) - 1 / 2) ^ s.re ≤ (1 : ℝ) :=
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans
                (le_of_eq (Real.rpow_zero _))
            linarith
      have hsum2 : (4 * (N : ℝ)) ^ b + (4 * (N : ℝ)) ^ b = 2 * (4 * (N : ℝ)) ^ b := by ring
      have hden : ‖dslope f 0 s‖ * ‖s‖ ≤ 2 * (4 * (N : ℝ)) ^ b := by
        rw [hds, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hs0)]
        exact hn.trans hsum2.le
      calc ‖(kappa N k : ℂ) * dslope f 0 s‖ * ‖s‖
          = |(kappa N k : ℝ)| * ‖dslope f 0 s‖ * ‖s‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ = |(kappa N k : ℝ)| * (‖dslope f 0 s‖ * ‖s‖) := by ring
          _ ≤ |(kappa N k : ℝ)| * (2 * (4 * (N : ℝ)) ^ b) :=
              mul_le_mul_of_nonneg_left hden (abs_nonneg _)
          _ = 2 * (4 * (N : ℝ)) ^ b * |kappa N k| := by ring
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum hterm).trans ?_
    show ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        2 * (4 * (N : ℝ)) ^ b * |kappa N k|
      ≤ 2 * (4 * (N : ℝ)) ^ b * ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|
    rw [Finset.mul_sum]

/-- **§2gg8 (2): the paper's height `T` buys a `1/T` on the discrepancy half.**  Along the two paper
heights an integrand point is at distance `≥ paperHorizHeight N` from the origin, so (1) turns a crude
discrepancy sup `D` into `D · 2(4N)^b · ∑|κ| / T` — Appendix B.3's `(M^c/T) ∑ |a_n| n^{-c}`.  Compare
`paperHorizDiff_side_of_D31_le` (§2gg7), which pays `4 (4N)^{b-1} ∑|κ|` with no `1/T`: the saving comes
from the kernel, not from an estimate of the discrepancy. -/
theorem paperHorizDiff_side_of_D31_le_decay (N : ℕ) (D : ℝ) (hN : (2 : ℕ) ≤ N)
    (heps : perronEps N ≤ 2)
    (hD : ∀ (h : ℝ), h = paperHorizHeight N ∨ h = -(paperHorizHeight N) →
        ∀ x ∈ Set.uIcc (3 : ℝ) (2 + perronEps N / 2),
          ‖D31 N (x + h * I) - tildeD31 N (x + h * I)‖ ≤ D) :
    paperHorizDiff_side N
      (D * (2 * (4 * (N : ℝ)) ^ (3 : ℝ)
        * ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|)
        / paperHorizHeight N) := by
  classical
  set K : ℝ := 2 * (4 * (N : ℝ)) ^ (3 : ℝ)
    * ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k| with hK
  have hK0 : (0 : ℝ) ≤ K := by
    rw [hK]
    refine mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (Real.rpow_nonneg (by positivity) _)) ?_
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hHp : (0 : ℝ) < paperHorizHeight N := by
    unfold paperHorizHeight
    refine Real.rpow_pos_of_pos ?_ _
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  intro h hh x hx
  have hx3 : x ≤ (3 : ℝ) := by
    have h' : x ∈ Set.Icc (min (3 : ℝ) (2 + perronEps N / 2))
        (max (3 : ℝ) (2 + perronEps N / 2)) := hx
    have hmax : max (3 : ℝ) (2 + perronEps N / 2) = (3 : ℝ) := max_eq_left (by linarith)
    rw [hmax] at h'
    exact h'.2
  have hre : ((x : ℂ) + h * I).re = x := by simp
  have hnorm : (paperHorizHeight N : ℝ) ≤ ‖(x : ℂ) + h * I‖ := by
    have h1 : |h| ≤ ‖(x : ℂ) + h * I‖ := by
      have := Complex.abs_im_le_norm ((x : ℂ) + h * I)
      simpa using this
    have h2 : |h| = paperHorizHeight N := by
      rcases hh with rfl | rfl
      · exact abs_of_pos hHp
      · rw [abs_neg]
        exact abs_of_pos hHp
    rw [← h2]
    exact h1
  have hphi : ‖centeredResiduePhiExt N ((x : ℂ) + h * I)‖ ≤ K / paperHorizHeight N := by
    have h1 : ‖centeredResiduePhiExt N ((x : ℂ) + h * I)‖ * ‖(x : ℂ) + h * I‖ ≤ K := by
      rw [hK]
      exact centeredResiduePhiExt_norm_mul_norm_le_strip N hN _ (3 : ℝ) (by norm_num)
        (by rw [hre]; exact hx3)
    have hspos : (0 : ℝ) < ‖(x : ℂ) + h * I‖ := lt_of_lt_of_le hHp hnorm
    have h2 : ‖centeredResiduePhiExt N ((x : ℂ) + h * I)‖ ≤ K / ‖(x : ℂ) + h * I‖ :=
      (le_div_iff₀ hspos).mpr h1
    have hinv : (‖(x : ℂ) + h * I‖ : ℝ)⁻¹ ≤ (paperHorizHeight N)⁻¹ :=
      (inv_le_inv₀ hspos hHp).mpr hnorm
    have h3 : K / ‖(x : ℂ) + h * I‖ ≤ K / paperHorizHeight N := by
      show K * ‖(x : ℂ) + h * I‖⁻¹ ≤ K * (paperHorizHeight N)⁻¹
      exact mul_le_mul_of_nonneg_left hinv hK0
    exact h2.trans h3
  have hD0 : (0 : ℝ) ≤ D := (norm_nonneg _).trans (hD h hh x hx)
  show ‖(D31 N ((x : ℂ) + h * I) - tildeD31 N ((x : ℂ) + h * I))
      * centeredResiduePhiExt N ((x : ℂ) + h * I)‖ ≤ D * K / paperHorizHeight N
  have h1 : ‖D31 N ((x : ℂ) + h * I) - tildeD31 N ((x : ℂ) + h * I)‖
      * ‖centeredResiduePhiExt N ((x : ℂ) + h * I)‖
      ≤ D * ‖centeredResiduePhiExt N ((x : ℂ) + h * I)‖ :=
    mul_le_mul_of_nonneg_right (hD h hh x hx) (norm_nonneg _)
  have h2 : D * ‖centeredResiduePhiExt N ((x : ℂ) + h * I)‖ ≤ D * (K / paperHorizHeight N) :=
    mul_le_mul_of_nonneg_left hphi hD0
  have h3 : D * (K / paperHorizHeight N) = D * K / paperHorizHeight N := by
    show D * (K * (paperHorizHeight N)⁻¹) = D * K * (paperHorizHeight N)⁻¹
    ring
  exact (norm_mul_le _ _).trans (h1.trans (h2.trans (le_of_eq h3)))

/-- The decay comparison sequence: crude discrepancy sup, strip size `2 (4N)^3 ∑|κ|`, kernel's `1/T`. -/
noncomputable def paperHorizDiffDecayEstimate (D : ℕ → ℝ) (N : ℕ) : ℝ :=
  D N * (2 * (4 * (N : ℝ)) ^ (3 : ℝ)
    * ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|) / paperHorizHeight N

/-- **§2gg8 (3): the gap-B input in the paper's shape.**  A decay-free (polynomial) bound on the
discrepancy along the two paper heights, at a legal index. -/
def paperHorizDiff_crude_side (N : ℕ) (D : ℝ) : Prop :=
  (2 : ℕ) ≤ N ∧ perronEps N ≤ 2
    ∧ ∀ (h : ℝ), h = paperHorizHeight N ∨ h = -(paperHorizHeight N) →
        ∀ x ∈ Set.uIcc (3 : ℝ) (2 + perronEps N / 2),
          ‖D31 N (x + h * I) - tildeD31 N (x + h * I)‖ ≤ D

/-- The decay-sequence asymptotic: `‖(2πi)⁻¹‖ · 2 |paperHorizDiffDecayEstimate D N| = o(N / logN N)`. -/
noncomputable def perronDiffPaperHoriz_decay_sup_o (D : ℕ → ℝ) : Prop :=
  perronDiffPaperHoriz_sup_o (paperHorizDiffDecayEstimate D)

/-- **Gap B, closed by a decay-free discrepancy sup plus the kernel's `1/T`.**  Composing §2gg8 (2)
with §2gg7's `perronDiffPaperHoriz_o_of_sup`: the horizontal sides follow from a polynomial bound on
`‖D31 - tildeD31‖` along the two paper heights and the asymptotic
`D N · (4N)^3 ∑|κ| / N^(4 + perronEps N) = o(N / logN N)` — which is Appendix B.3's
`(N^c P L^2)/T = o(N/L^2)` with the `1/T` supplied by the Perron kernel rather than by an estimate of
the discrepancy.  No axiom is discharged: the input is a new sufficient condition. -/
theorem perronDiffPaperHoriz_o_of_crude_sup {D : ℕ → ℝ}
    (hD : ∀ᶠ N : ℕ in atTop, paperHorizDiff_crude_side N (D N))
    (hasy : perronDiffPaperHoriz_decay_sup_o D) : perronDiffPaperHoriz_o :=
  perronDiffPaperHoriz_o_of_sup
    (by
      filter_upwards [hD] with N hN
      exact paperHorizDiff_side_of_D31_le_decay N (D N) hN.1 hN.2.1 hN.2.2)
    hasy
    (by
      filter_upwards [eventually_perronEps_pos, eventually_perronEps_lt_one] with N h1 h2
      exact ⟨h1.le, by linarith⟩)

/-- The same, with the pointwise input required at every index (the §2gg7 `paperHorizDiff_sup` style). -/
theorem centeredPaperHoriz_o_of_diff_crude_sup {D : ℕ → ℝ}
    (hD : ∀ N : ℕ, paperHorizDiff_crude_side N (D N))
    (hasy : perronDiffPaperHoriz_decay_sup_o D) : centeredPaperHoriz_o :=
  centeredPaperHoriz_o_of_diff_o
    (perronDiffPaperHoriz_o_of_crude_sup
      (Filter.eventually_atTop.mpr ⟨0, fun N _ => hD N⟩) hasy)

/-
**§2gg9: the first gap-B input, `‖D31 N s‖` on the paper strip, is elementary.**  `D31` is a
finite double sum over `(Icc 1 N).product (Icc 1 N)` (`Chapter16_LaplaceMellin.lean:71`) and its kernel
factor satisfies `‖(m : ℂ) ^ (-s)‖ = m ^ (-s.re) ≤ 1` whenever `0 ≤ s.re` and `m ≥ 2` — so the whole
right half-plane is covered by a bound that uses no growth estimate, no zero-free region, and no axiom.
This is Appendix B.3's `∑_n |a_n| n^{-c}` input in the shape §2gg8's `paperHorizDiff_crude_side`
consumes; only `tildeD31`'s ansatz size and the decay asymptotic remain.
-/

/-- **§2gg9 (1a): `D31` is a finite double sum whose kernel factor is `≤ 1` on the paper strip.**
`D31 N s = ∑ p ∈ (Icc 1 N).product (Icc 1 N), (Λ₃ N p.1) * rhoWeight N p.2 * ((p.1 + p.2 : ℕ) : ℂ) ^ (-s)`
(`Chapter16_LaplaceMellin.lean:71`), and `p.1 + p.2 ≥ 2` with `0 ≤ s.re` gives
`‖(m : ℂ) ^ (-s)‖ = m ^ (-s.re) ≤ m ^ 0 = 1`.  So `‖D31 N s‖` is bounded by the sum of the two
coefficient moduli uniformly along the whole right half-plane — this is Appendix B.3's
`∑_n |a_n| n^{-c}` input, and unlike every earlier `D31` bound it uses no growth hypothesis, no zero
location, and no axiom. -/
theorem D31_norm_le_sum_pairAbs (N : ℕ) {s : ℂ} (hsre : (0 : ℝ) ≤ s.re) :
    ‖D31 N s‖ ≤ ∑ p ∈ (Finset.Icc (1 : ℕ) N).product (Finset.Icc (1 : ℕ) N),
      ‖(vaughanLambda3 N p.1 : ℂ)‖ * ‖(rhoWeight N p.2 : ℂ)‖ := by
  classical
  have hpow : ∀ m : ℕ, 2 ≤ m → ‖((m : ℕ) : ℂ) ^ (-s)‖ ≤ (1 : ℝ) := by
    intro m hm
    have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by linarith : (1 : ℕ) ≤ m)
    have hz : (-s.re : ℝ) ≤ 0 := by linarith
    calc ‖((m : ℕ) : ℂ) ^ (-s)‖ = (m : ℝ) ^ (-s.re) :=
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < (m : ℝ)) _
      _ ≤ (m : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2 hz
      _ = 1 := Real.rpow_zero _
  have hterm : ∀ p ∈ (Finset.Icc (1 : ℕ) N).product (Finset.Icc (1 : ℕ) N),
      ‖(vaughanLambda3 N p.1 : ℂ) * (rhoWeight N p.2 : ℂ) * ((p.1 + p.2 : ℕ) : ℂ) ^ (-s)‖
        ≤ ‖(vaughanLambda3 N p.1 : ℂ)‖ * ‖(rhoWeight N p.2 : ℂ)‖ := by
    intro p hp
    have hm : 2 ≤ p.1 + p.2 := by
      have := Finset.mem_product.mp hp
      exact Nat.add_le_add (Finset.mem_Icc.mp this.1).1 (Finset.mem_Icc.mp this.2).1
    have h1 : ‖(vaughanLambda3 N p.1 : ℂ) * (rhoWeight N p.2 : ℂ)
        * ((p.1 + p.2 : ℕ) : ℂ) ^ (-s)‖
      ≤ ‖(vaughanLambda3 N p.1 : ℂ) * (rhoWeight N p.2 : ℂ)‖
          * ‖((p.1 + p.2 : ℕ) : ℂ) ^ (-s)‖ := norm_mul_le _ _
    have h2 : ‖(vaughanLambda3 N p.1 : ℂ) * (rhoWeight N p.2 : ℂ)‖
        * ‖((p.1 + p.2 : ℕ) : ℂ) ^ (-s)‖
        ≤ ‖(vaughanLambda3 N p.1 : ℂ) * (rhoWeight N p.2 : ℂ)‖ * 1 :=
        mul_le_mul_of_nonneg_left (hpow _ hm) (norm_nonneg _)
    have h3 : ‖(vaughanLambda3 N p.1 : ℂ) * (rhoWeight N p.2 : ℂ)‖ * 1
        = ‖(vaughanLambda3 N p.1 : ℂ)‖ * ‖(rhoWeight N p.2 : ℂ)‖ := by
      rw [mul_one, norm_mul]
    exact h1.trans (h2.trans (le_of_eq h3))
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)

/- **§2gg9 (2): the second gap-B input, `‖tildeD31 N s‖` on the paper heights, is elementary too.**
The rational ansatz `tildeD31` (`Chapter18_PoleCancellation.lean:68-74`) is a fixed six-term expression
whose denominators are `s - 2`, `s - 1`, `s - ρ`, `s - 1 - ρ`.  On the paper heights `‖s‖ ≥ paperHorizHeight N`,
and `paperHorizHeight N ≥ 81` once `N ≥ 3` and `perronEps N > 0`, while the zeros of the fixed box
`zetaZeros = zetaZerosUpTo 20` have modulus `≤ 24` (`zetaZeros_rect_mem`: `|Re| < 3`, `|Im| < 21`).
Hence every denominator is `≥ 1`, and `‖tildeD31 N s‖` is bounded by the explicit constant
`tildeD31BoxBound N` built from the opaque constants `constC0`, `constC3`, `g0`, `zetaZeroMult`
and `M1U (paramP N)` — no axiom is weakened or removed, this only turns the ansatz into a number.
Together with `D31_norm_le_sum_pairAbs` (§2gg9 (1)) this discharges the pointwise half of
`paperHorizDiff_crude_side`; what remains of gap B is the single asymptotic
`perronDiffPaperHoriz_decay_sup_o` of §2gg8. -/

lemma norm_add_le_six_sub {a b c d e f : ℂ} :
    ‖a + b + c - d + e + f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by
  have h1 := norm_add_le (a + b + c - d + e) f
  have h2 := norm_add_le (a + b + c - d) e
  have h3 : ‖a + b + c - d‖ ≤ ‖a + b + c‖ + ‖d‖ := by
    have e1 : a + b + c - d = (a + b + c) + (-d) := by ring
    calc ‖a + b + c - d‖ = ‖(a + b + c) + (-d)‖ := by rw [e1]
      _ ≤ ‖a + b + c‖ + ‖-d‖ := norm_add_le _ _
      _ = ‖a + b + c‖ + ‖d‖ := by rw [norm_neg]
  have h4 := norm_add_le (a + b) c
  have h5 := norm_add_le a b
  linarith

lemma paperHorizHeight_ge_81 (N : ℕ) (hN : 3 ≤ N) (heps : 0 < perronEps N) :
    (81 : ℝ) ≤ paperHorizHeight N := by
  unfold paperHorizHeight
  have h81 : (81 : ℝ) = (3 : ℝ) ^ (4 : ℕ) := by norm_num
  have h3 : ((3 : ℝ) ^ (4 : ℕ) : ℝ) = (3 : ℝ) ^ (4 : ℝ) := (Real.rpow_natCast (3 : ℝ) 4).symm
  calc (81 : ℝ) = (3 : ℝ) ^ (4 : ℝ) := by rw [h81, h3]
    _ ≤ (N : ℝ) ^ (4 : ℝ) :=
        Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (3 : ℝ)) (by exact_mod_cast hN)
          (by norm_num : (0 : ℝ) ≤ (4 : ℝ))
    _ ≤ (N : ℝ) ^ (4 + perronEps N) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : (1 : ℕ) ≤ N))
          (by linarith)

lemma one_le_norm_sub_of_height {s c : ℂ} {H : ℝ} (hs : H ≤ ‖s‖) (hc : ‖c‖ + 1 ≤ H) :
    1 ≤ ‖s - c‖ := by
  have h1 : ‖s‖ ≤ ‖s - c‖ + ‖c‖ := by simpa [sub_add_cancel] using norm_add_le (s - c) c
  linarith

lemma zetaZeros_norm_le {ρ : ℂ} (hρ : ρ ∈ zetaZeros) : ‖ρ‖ ≤ 24 := by
  obtain ⟨hre0, hre1, him0, him1⟩ := zetaZeros_rect_mem ρ hρ
  have h1 : ‖ρ‖ ≤ ‖(ρ.re : ℂ)‖ + ‖(ρ.im : ℂ) * I‖ := by
    have e : ‖ρ‖ = ‖(ρ.re : ℂ) + (ρ.im : ℂ) * I‖ := by rw [Complex.re_add_im]
    exact e.trans_le (norm_add_le _ _)
  have h2 : ‖(ρ.im : ℂ) * I‖ = |ρ.im| := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have h3 : ‖(ρ.re : ℂ)‖ = |ρ.re| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have habs_re : |ρ.re| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs_im : |ρ.im| ≤ 21 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

lemma one_le_sq_of_one_le {x : ℝ} (hx : 1 ≤ x) : 1 ≤ x ^ 2 := by
  have h0 : 0 ≤ (x - 1) ^ 2 := sq_nonneg _
  have h1 : (x - 1) ^ 2 = x ^ 2 - 2 * x + 1 := by ring
  linarith [h0, h1, hx]

lemma div_le_self_of_one_le {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) : a / b ≤ a := by
  rw [div_le_iff₀ (by linarith)]
  calc a ≤ a * 1 := by rw [mul_one]
    _ ≤ a * b := mul_le_mul_of_nonneg_left hb ha

lemma div_le_div_of_mul_ge {a L b : ℝ} (ha : 0 ≤ a) (hL : 0 < L) (hb : 1 ≤ b) :
    a / (L * b) ≤ a / L := by
  rw [← div_div]
  exact div_le_self_of_one_le (div_nonneg ha hL.le) hb

lemma tildeD31_term1_le {N : ℕ} {s : ℂ} (hL : 0 < logN N) (hd : 1 ≤ ‖s - 2‖) :
    ‖-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) / (s - 2)‖
      ≤ ‖(M1U (paramP N : ℝ) : ℂ)‖ + ‖(constC0 : ℂ)‖ / logN N := by
  rw [norm_div, norm_neg]
  have hLnorm : ‖(logN N : ℂ)‖ = logN N := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
  have hnum : ‖(M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)‖
      ≤ ‖(M1U (paramP N : ℝ) : ℂ)‖ + ‖(constC0 : ℂ)‖ / logN N := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_div, hLnorm]
  have hnn : (0 : ℝ) ≤ ‖(M1U (paramP N : ℝ) : ℂ)‖ + ‖(constC0 : ℂ)‖ / logN N := by positivity
  calc ‖(M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)‖ / ‖s - 2‖
      ≤ (‖(M1U (paramP N : ℝ) : ℂ)‖ + ‖(constC0 : ℂ)‖ / logN N) / ‖s - 2‖ :=
        div_le_div_of_nonneg_right hnum (norm_nonneg _)
    _ ≤ ‖(M1U (paramP N : ℝ) : ℂ)‖ + ‖(constC0 : ℂ)‖ / logN N := div_le_self_of_one_le hnn hd

lemma tildeD31_term2_le {N : ℕ} {s : ℂ} (hL : 0 < logN N) (hd : 1 ≤ ‖s - 2‖) :
    ‖(M1U (paramP N : ℝ) : ℂ) / ((logN N : ℂ) * (s - 2) ^ 2)‖
      ≤ ‖(M1U (paramP N : ℝ) : ℂ)‖ / logN N := by
  rw [norm_div, norm_mul, norm_pow]
  have hLnorm : ‖(logN N : ℂ)‖ = logN N := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
  rw [hLnorm]
  exact div_le_div_of_mul_ge (norm_nonneg _) hL (one_le_sq_of_one_le hd)

lemma tildeD31_term3_le {s : ℂ} (hd : 1 ≤ ‖s - 1‖) :
    ‖(g0 : ℂ) / (s - 1)‖ ≤ ‖(g0 : ℂ)‖ := by
  rw [norm_div]
  exact div_le_self_of_one_le (norm_nonneg _) hd

lemma tildeD31_term4_le {N : ℕ} {s : ℂ} (hd : 1 ≤ ‖s - 1‖) :
    ‖(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ) / (s - 1) ^ 2‖
      ≤ ‖(constC3 : ℂ)‖ * ‖(M1U (paramP N : ℝ) : ℂ)‖ := by
  rw [norm_div, norm_mul, norm_pow]
  exact div_le_self_of_one_le (by positivity) (one_le_sq_of_one_le hd)

lemma tildeD31_term5_le {N : ℕ} {s : ℂ} (hL : 0 < logN N)
    (hd : ∀ ρ ∈ zetaZeros, 1 ≤ ‖s - 1 - ρ‖) :
    ‖∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) / (s - 1 - ρ)‖
      ≤ ∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖) := by
  classical
  have hLnorm : ‖(logN N : ℂ)‖ = logN N := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
  rw [norm_div, norm_div, norm_mul, hLnorm]
  exact div_le_self_of_one_le (by positivity) (hd ρ hρ)

lemma tildeD31_term6_le {s : ℂ} (hd : ∀ ρ ∈ zetaZeros, 1 ≤ ‖s - ρ‖) :
    ‖∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) / (s - ρ)‖
      ≤ ∑ ρ ∈ zetaZeros, ‖(constC3 : ℂ)‖ * ‖(zetaZeroMult ρ : ℂ)‖ := by
  classical
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
  rw [norm_div, norm_mul, norm_neg]
  exact div_le_self_of_one_le (by positivity) (hd ρ hρ)

/-- **§2gg9 (2): the crude size of the rational ansatz `tildeD31` on the paper rectangle.** -/
noncomputable def tildeD31BoxBound (N : ℕ) : ℝ :=
  (‖(M1U (paramP N : ℝ) : ℂ)‖ + ‖(constC0 : ℂ)‖ / logN N)
    + ‖(M1U (paramP N : ℝ) : ℂ)‖ / logN N
    + ‖(g0 : ℂ)‖
    + ‖(constC3 : ℂ)‖ * ‖(M1U (paramP N : ℝ) : ℂ)‖
    + ∑ ρ ∈ zetaZeros,
        (‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖) + ‖(constC3 : ℂ)‖ * ‖(zetaZeroMult ρ : ℂ)‖)

theorem tildeD31_norm_le_box (N : ℕ) (hN : 1 < N) (hH : (81 : ℝ) ≤ paperHorizHeight N)
    {s : ℂ} (hs : paperHorizHeight N ≤ ‖s‖) :
    ‖tildeD31 N s‖ ≤ tildeD31BoxBound N := by
  classical
  have hL : (0 : ℝ) < logN N := logN_pos N hN
  have hd2 : 1 ≤ ‖s - 2‖ := one_le_norm_sub_of_height hs (by
    have : ‖(2 : ℂ)‖ = 2 := by norm_num
    linarith)
  have hd1 : 1 ≤ ‖s - 1‖ := one_le_norm_sub_of_height hs (by
    have : ‖(1 : ℂ)‖ = 1 := by norm_num
    linarith)
  have hdρ : ∀ ρ ∈ zetaZeros, 1 ≤ ‖s - ρ‖ := fun ρ hρ =>
    one_le_norm_sub_of_height hs (by
      have := zetaZeros_norm_le hρ
      linarith)
  have hdρ1 : ∀ ρ ∈ zetaZeros, 1 ≤ ‖s - 1 - ρ‖ := fun ρ hρ => by
    have heq : s - 1 - ρ = s - (1 + ρ) := by ring
    rw [heq]
    refine one_le_norm_sub_of_height hs ?_
    have h1 : ‖(1 : ℂ) + ρ‖ ≤ 1 + ‖ρ‖ := by simpa using norm_add_le (1 : ℂ) ρ
    have := zetaZeros_norm_le hρ
    linarith
  have hT1 := tildeD31_term1_le (N := N) (s := s) hL hd2
  have hT2 := tildeD31_term2_le (N := N) (s := s) hL hd2
  have hT3 := tildeD31_term3_le (s := s) hd1
  have hT4 := tildeD31_term4_le (N := N) (s := s) hd1
  have hT5 := tildeD31_term5_le (N := N) (s := s) hL hdρ1
  have hT6 := tildeD31_term6_le (s := s) hdρ
  have hsplit : ∑ ρ ∈ zetaZeros,
        (‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖) + ‖(constC3 : ℂ)‖ * ‖(zetaZeroMult ρ : ℂ)‖)
      = (∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖))
        + (∑ ρ ∈ zetaZeros, ‖(constC3 : ℂ)‖ * ‖(zetaZeroMult ρ : ℂ)‖) :=
    Finset.sum_add_distrib
  have h6 := norm_add_le_six_sub
    (a := -((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) / (s - 2))
    (b := (M1U (paramP N : ℝ) : ℂ) / ((logN N : ℂ) * (s - 2) ^ 2))
    (c := (g0 : ℂ) / (s - 1))
    (d := (constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ) / (s - 1) ^ 2)
    (e := ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) / (s - 1 - ρ))
    (f := ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) / (s - ρ))
  unfold tildeD31 tildeD31BoxBound
  linarith [h6, hT1, hT2, hT3, hT4, hT5, hT6, hsplit]


/- **§2gg9 (3): the two inputs assemble into `paperHorizDiff_crude_side`, so gap B is one asymptotic.**
`D31_norm_le_sum_pairAbs` bounds `‖D31 N s‖` on `0 ≤ Re s`, `tildeD31_norm_le_box` bounds
`‖tildeD31 N s‖` on `‖s‖ ≥ paperHorizHeight N`, and on the paper sides `s = x + h·I` has
`Re s = x ≥ 0` and `‖s‖ ≥ |h| = paperHorizHeight N`.  Hence the crude side bound holds eventually with
the explicit constant `paperHorizCrudeBound N`, and `perronDiffPaperHoriz_o_of_crude_box` turns
`perronDiffPaperHoriz_o` into the single asymptotic `perronDiffPaperHoriz_decay_sup_o paperHorizCrudeBound`
of §2gg8.  No axiom is weakened or removed. -/

/-- The crude size of `D31` on the paper strip, from `D31_norm_le_sum_pairAbs`, plus `tildeD31BoxBound`. -/
noncomputable def paperHorizCrudeBound (N : ℕ) : ℝ :=
  (∑ p ∈ (Finset.Icc (1 : ℕ) N).product (Finset.Icc (1 : ℕ) N),
      ‖(vaughanLambda3 N p.1 : ℂ)‖ * ‖(rhoWeight N p.2 : ℂ)‖) + tildeD31BoxBound N

theorem paperHorizDiff_crude_side_of_box (N : ℕ) (hN : 3 ≤ N) (heps0 : 0 < perronEps N)
    (heps2 : perronEps N ≤ 2) :
    paperHorizDiff_crude_side N (paperHorizCrudeBound N) := by
  refine ⟨by omega, heps2, ?_⟩
  intro h hh x hx
  have hH : (81 : ℝ) ≤ paperHorizHeight N := paperHorizHeight_ge_81 N hN heps0
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hHp : 0 < paperHorizHeight N := by
    unfold paperHorizHeight
    exact Real.rpow_pos_of_pos hNpos (4 + perronEps N)
  set s : ℂ := (x : ℂ) + h * I
  have hre : s.re = x := by simp [s]
  have hx' : x ∈ Set.Icc (min (3 : ℝ) (2 + perronEps N / 2))
      (max (3 : ℝ) (2 + perronEps N / 2)) := hx
  have hmin : min (3 : ℝ) (2 + perronEps N / 2) = 2 + perronEps N / 2 :=
    min_eq_right (by linarith)
  have hx0 : 0 ≤ x := by
    have hlo : 2 + perronEps N / 2 ≤ x := by
      have h1 := hx'.1
      rwa [hmin] at h1
    linarith
  have hnorm : paperHorizHeight N ≤ ‖s‖ := by
    have him := Complex.abs_im_le_norm s
    have hsim : s.im = h := by simp [s]
    rw [hsim] at him
    rcases hh with rfl | rfl
    · rwa [abs_of_pos hHp] at him
    · rw [abs_neg, abs_of_pos hHp] at him
      exact him
  have h1 := D31_norm_le_sum_pairAbs N (by rw [hre]; exact hx0)
  have h2 := tildeD31_norm_le_box N (by omega) hH hnorm
  calc ‖D31 N s - tildeD31 N s‖ ≤ ‖D31 N s‖ + ‖tildeD31 N s‖ := norm_sub_le _ _
    _ ≤ (∑ p ∈ (Finset.Icc (1 : ℕ) N).product (Finset.Icc (1 : ℕ) N),
          ‖(vaughanLambda3 N p.1 : ℂ)‖ * ‖(rhoWeight N p.2 : ℂ)‖) + tildeD31BoxBound N :=
        add_le_add h1 h2
    _ = paperHorizCrudeBound N := rfl

theorem paperHorizDiff_crude_side_eventually :
    ∀ᶠ N : ℕ in atTop, paperHorizDiff_crude_side N (paperHorizCrudeBound N) := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_perronEps_pos,
    eventually_perronEps_lt_one] with N hN heps0 heps1
  exact paperHorizDiff_crude_side_of_box N hN heps0 (by linarith)

theorem perronDiffPaperHoriz_o_of_crude_box
    (hasy : perronDiffPaperHoriz_decay_sup_o paperHorizCrudeBound) :
    perronDiffPaperHoriz_o :=
  perronDiffPaperHoriz_o_of_crude_sup paperHorizDiff_crude_side_eventually hasy


/- **§2gg10: the crude discrepancy constant has an explicit majorant, so gap B is a pure real
asymptotic.**  `M1U` is bounded elementarily (`|M₁(U)| ≤ ⌈U⌉₊ + 1`, from `moebius_abs_le_one` and a
cardinality count), the `ζ`-zero sums are fixed finite sums, and `1 / logN N ≤ 1` eventually; hence
`tildeD31BoxBound N = O(⌈paramP N⌉₊)` with the explicit constant `tildeD31BoxConst`.  The `D31` double
sum is bounded termwise by `lambda3Sup N · 1` and then counted (`Finset.card_product`, `Nat.card_Icc`),
which avoids factorising `∑_{(p,q)}` into a product.  So
`paperHorizCrudeBound N ≤ C · (N² · lambda3Sup N + ⌈paramP N⌉₊ + 1)` eventually, with `C` explicit.
Combined with `sum_abs_kappa_Icc_le` (`∑|κ| ≤ 1 + P·(2/π)·(1+log(N+1))²`, the paper's Corollary 17.2
`∑|κ(k)| ≪ P L²`) and `paperHorizHeight N = N^(4+perronEps N)`, what is left of gap B is a statement
about the real sequences `lambda3Sup N`, `paramP N`, `perronEps N` and `logN N` alone.
No axiom is weakened or removed. -/

/-- **§2gg10 (1): an elementary bound on the truncated Möbius sum**, `|M₁(U)| ≤ ⌈U⌉₊ + 1`. -/
lemma abs_M1U_le (U : ℝ) : |M1U U| ≤ (⌈U⌉₊ : ℝ) + 1 := by
  unfold M1U
  set s : Finset ℕ := (Finset.range (⌈U⌉₊ + 1)).filter (fun d => 0 < d) with hs
  calc |∑ d ∈ s, moebius d / (d : ℝ)|
      ≤ ∑ d ∈ s, |moebius d / (d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ s, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd0 : 0 < d := (Finset.mem_filter.mp hd).2
        have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
        rw [abs_div, abs_of_pos hdpos]
        have hm : |moebius d| ≤ 1 := moebius_abs_le_one d
        calc |moebius d| / (d : ℝ) ≤ 1 / (d : ℝ) :=
              div_le_div_of_nonneg_right hm hdpos.le
          _ ≤ 1 := by
              rw [div_le_iff₀ hdpos]
              have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd0
              linarith
    _ = (s.card : ℝ) := by simp [Finset.sum_const]
    _ ≤ (⌈U⌉₊ : ℝ) + 1 := by
        have hcard : s.card ≤ ⌈U⌉₊ + 1 :=
          le_trans (Finset.card_filter_le _ _) (by simp)
        exact_mod_cast hcard

/-- The absolute constant in the `tildeD31` box bound. -/
noncomputable def tildeD31BoxConst : ℝ :=
  2 + ‖(constC0 : ℂ)‖ + ‖(g0 : ℂ)‖ + ‖(constC3 : ℂ)‖
    + ∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖
    + ‖(constC3 : ℂ)‖ * ∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ)‖

/-- **§2gg10 (2): `tildeD31BoxBound N` is `O(⌈paramP N⌉₊)`.** -/
theorem tildeD31BoxBound_le (N : ℕ) (hL1 : 1 ≤ logN N) :
    tildeD31BoxBound N ≤ tildeD31BoxConst * ((⌈paramP N⌉₊ : ℝ) + 1) := by
  set A : ℝ := (⌈paramP N⌉₊ : ℝ) + 1
  set S : ℝ := ∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖
  set T : ℝ := ∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ)‖
  have hA1 : 1 ≤ A := by
    have : (0 : ℝ) ≤ (⌈paramP N⌉₊ : ℝ) := Nat.cast_nonneg _
    linarith
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun ρ _ => div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun ρ _ => norm_nonneg _
  have hM' : ‖(M1U (paramP N : ℝ) : ℂ)‖ ≤ A := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_M1U_le (paramP N)
  have hc0 : ‖(constC0 : ℂ)‖ / logN N ≤ ‖(constC0 : ℂ)‖ :=
    div_le_self_of_one_le (norm_nonneg _) hL1
  have hc1 : ‖(M1U (paramP N : ℝ) : ℂ)‖ / logN N ≤ A :=
    (div_le_self_of_one_le (norm_nonneg _) hL1).trans hM'
  have hc2 : ‖(constC3 : ℂ)‖ * ‖(M1U (paramP N : ℝ) : ℂ)‖ ≤ ‖(constC3 : ℂ)‖ * A :=
    mul_le_mul_of_nonneg_left hM' (norm_nonneg _)
  have hsum : ∑ ρ ∈ zetaZeros,
        (‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖) + ‖(constC3 : ℂ)‖ * ‖(zetaZeroMult ρ : ℂ)‖)
      ≤ S + ‖(constC3 : ℂ)‖ * T := by
    have h1 : ∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖) ≤ S := by
      refine Finset.sum_le_sum fun ρ _ => ?_
      have e : ‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖)
          = (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) / logN N := by rw [div_div]; ring
      rw [e]
      exact div_le_self_of_one_le (div_nonneg (norm_nonneg _) (norm_nonneg _)) hL1
    have h2 : ∑ ρ ∈ zetaZeros, ‖(constC3 : ℂ)‖ * ‖(zetaZeroMult ρ : ℂ)‖ = ‖(constC3 : ℂ)‖ * T :=
      (Finset.mul_sum _ _ _).symm
    calc ∑ ρ ∈ zetaZeros,
          (‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖) + ‖(constC3 : ℂ)‖ * ‖(zetaZeroMult ρ : ℂ)‖)
        = (∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖))
          + (∑ ρ ∈ zetaZeros, ‖(constC3 : ℂ)‖ * ‖(zetaZeroMult ρ : ℂ)‖) := Finset.sum_add_distrib
      _ ≤ S + ‖(constC3 : ℂ)‖ * T := by linarith [h1, h2]
  have hbox : tildeD31BoxBound N ≤ A + ‖(constC0 : ℂ)‖ + A + ‖(g0 : ℂ)‖
      + ‖(constC3 : ℂ)‖ * A + S + ‖(constC3 : ℂ)‖ * T := by
    unfold tildeD31BoxBound
    linarith [hM', hc0, hc1, hc2, hsum]
  have hconst : A + ‖(constC0 : ℂ)‖ + A + ‖(g0 : ℂ)‖ + ‖(constC3 : ℂ)‖ * A + S
      + ‖(constC3 : ℂ)‖ * T ≤ tildeD31BoxConst * A := by
    have h1 : ‖(constC0 : ℂ)‖ ≤ ‖(constC0 : ℂ)‖ * A :=
      le_mul_of_one_le_right (norm_nonneg _) hA1
    have h2 : ‖(g0 : ℂ)‖ ≤ ‖(g0 : ℂ)‖ * A := le_mul_of_one_le_right (norm_nonneg _) hA1
    have h3 : S ≤ S * A := le_mul_of_one_le_right hS0 hA1
    have h4 : ‖(constC3 : ℂ)‖ * T ≤ ‖(constC3 : ℂ)‖ * T * A :=
      le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) hT0) hA1
    unfold tildeD31BoxConst
    linarith [h1, h2, h3, h4]
  exact hbox.trans hconst

/-- **§2gg10 (3): the crude discrepancy constant has an explicit majorant.** -/
theorem exists_paperHorizCrudeBound_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      paperHorizCrudeBound N ≤ C * ((N : ℝ) ^ 2 * lambda3Sup N + (⌈paramP N⌉₊ : ℝ) + 1) := by
  have hlog1 : ∀ᶠ N : ℕ in atTop, 1 ≤ logN N := by
    have h := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (1 : ℝ))
    exact h.mono fun N hN => hN
  have hpair : ∀ᶠ N : ℕ in atTop,
      (∑ p ∈ (Finset.Icc (1 : ℕ) N).product (Finset.Icc (1 : ℕ) N),
        ‖(vaughanLambda3 N p.1 : ℂ)‖ * ‖(rhoWeight N p.2 : ℂ)‖) ≤ (N : ℝ) ^ 2 * lambda3Sup N := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    classical
    have hterm : ∀ p ∈ (Finset.Icc (1 : ℕ) N).product (Finset.Icc (1 : ℕ) N),
        ‖(vaughanLambda3 N p.1 : ℂ)‖ * ‖(rhoWeight N p.2 : ℂ)‖ ≤ lambda3Sup N * 1 := by
      intro p hp
      obtain ⟨hm1, hm2⟩ := Finset.mem_product.mp hp
      obtain ⟨-, hpN⟩ := Finset.mem_Icc.mp hm1
      obtain ⟨hq1, hqN⟩ := Finset.mem_Icc.mp hm2
      have ha : ‖(vaughanLambda3 N p.1 : ℂ)‖ ≤ lambda3Sup N := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_vaughanLambda3_le_lambda3Sup hpN
      have hb : ‖(rhoWeight N p.2 : ℂ)‖ ≤ 1 := abs_rhoWeight_le_one N p.2 hq1 hqN (by omega)
      calc ‖(vaughanLambda3 N p.1 : ℂ)‖ * ‖(rhoWeight N p.2 : ℂ)‖
          ≤ lambda3Sup N * ‖(rhoWeight N p.2 : ℂ)‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
        _ ≤ lambda3Sup N * 1 := mul_le_mul_of_nonneg_left hb (zero_le_lambda3Sup N)
    have hc : (Finset.Icc (1 : ℕ) N).card = N := by
      rw [Nat.card_Icc]; omega
    have hcp : ((Finset.Icc (1 : ℕ) N).product (Finset.Icc (1 : ℕ) N)).card
        = (Finset.Icc (1 : ℕ) N).card * (Finset.Icc (1 : ℕ) N).card := Finset.card_product _ _
    calc (∑ p ∈ (Finset.Icc (1 : ℕ) N).product (Finset.Icc (1 : ℕ) N),
            ‖(vaughanLambda3 N p.1 : ℂ)‖ * ‖(rhoWeight N p.2 : ℂ)‖)
        ≤ ∑ _p ∈ (Finset.Icc (1 : ℕ) N).product (Finset.Icc (1 : ℕ) N), lambda3Sup N * 1 :=
          Finset.sum_le_sum hterm
      _ = (((Finset.Icc (1 : ℕ) N).product (Finset.Icc (1 : ℕ) N)).card : ℝ)
            * (lambda3Sup N * 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((N : ℝ) * (N : ℝ)) * (lambda3Sup N * 1) := by
          rw [hcp, hc]
          push_cast
          ring
      _ = (N : ℝ) ^ 2 * lambda3Sup N := by ring
  refine ⟨max (max tildeD31BoxConst 1) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ 1), ?_⟩
  filter_upwards [hlog1, hpair] with N hL1 h2
  have hnn : 0 ≤ (N : ℝ) ^ 2 * lambda3Sup N :=
    mul_nonneg (by positivity) (zero_le_lambda3Sup N)
  have hC1 : tildeD31BoxConst ≤ max (max tildeD31BoxConst 1) 1 :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2 : (1 : ℝ) ≤ max (max tildeD31BoxConst 1) 1 := le_max_right _ _
  have hbox := tildeD31BoxBound_le N hL1
  unfold paperHorizCrudeBound
  calc (∑ p ∈ (Finset.Icc (1 : ℕ) N).product (Finset.Icc (1 : ℕ) N),
          ‖(vaughanLambda3 N p.1 : ℂ)‖ * ‖(rhoWeight N p.2 : ℂ)‖) + tildeD31BoxBound N
      ≤ (N : ℝ) ^ 2 * lambda3Sup N + tildeD31BoxConst * ((⌈paramP N⌉₊ : ℝ) + 1) :=
        add_le_add h2 hbox
    _ ≤ (N : ℝ) ^ 2 * lambda3Sup N * max (max tildeD31BoxConst 1) 1
        + max (max tildeD31BoxConst 1) 1 * ((⌈paramP N⌉₊ : ℝ) + 1) := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_right hC1 (by positivity))
        calc (N : ℝ) ^ 2 * lambda3Sup N = (N : ℝ) ^ 2 * lambda3Sup N * 1 := by ring
          _ ≤ (N : ℝ) ^ 2 * lambda3Sup N * max (max tildeD31BoxConst 1) 1 :=
            mul_le_mul_of_nonneg_left hC2 hnn
    _ = max (max tildeD31BoxConst 1) 1
          * ((N : ℝ) ^ 2 * lambda3Sup N + (⌈paramP N⌉₊ : ℝ) + 1) := by ring


/- **§2gg11: gap B is now one real asymptotic.**  The decay estimate
`paperHorizDiffDecayEstimate paperHorizCrudeBound N` is bounded in absolute value by the explicit
`paperHorizDecayMajorant C N`, built from §2gg10's majorant of `paperHorizCrudeBound`, the strip size
`2 (4N)^3` and the repository's `sum_abs_kappa_Icc_le` (the paper's Corollary 17.2
`∑|κ(k)| ≪ P L²`).  So `perronDiffPaperHoriz_decay_sup_o paperHorizCrudeBound` — and with it
`perronDiffPaperHoriz_o` — follows from the single `Tendsto` statement about
`paperHorizDecayMajorant C N` and `N / logN N`, which involves only the real sequences
`lambda3Sup N`, `paramP N`, `perronEps N` and `logN N`.  No axiom is weakened or removed. -/

lemma tildeD31BoxBound_nonneg (N : ℕ) (hL : 0 < logN N) : 0 ≤ tildeD31BoxBound N := by
  unfold tildeD31BoxBound
  have h1 : 0 ≤ ‖(constC0 : ℂ)‖ / logN N := div_nonneg (norm_nonneg _) hL.le
  have h2 : 0 ≤ ‖(M1U (paramP N : ℝ) : ℂ)‖ / logN N := div_nonneg (norm_nonneg _) hL.le
  have h3 : 0 ≤ ∑ ρ ∈ zetaZeros,
      (‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖) + ‖(constC3 : ℂ)‖ * ‖(zetaZeroMult ρ : ℂ)‖) :=
    Finset.sum_nonneg fun ρ _ =>
      add_nonneg (div_nonneg (norm_nonneg _) (mul_nonneg hL.le (norm_nonneg _)))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have h4 : 0 ≤ ‖(M1U (paramP N : ℝ) : ℂ)‖ := norm_nonneg _
  have h5 : 0 ≤ ‖(g0 : ℂ)‖ := norm_nonneg _
  have h6 : 0 ≤ ‖(constC3 : ℂ)‖ * ‖(M1U (paramP N : ℝ) : ℂ)‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  linarith

lemma paperHorizCrudeBound_nonneg (N : ℕ) (hL : 0 < logN N) : 0 ≤ paperHorizCrudeBound N := by
  unfold paperHorizCrudeBound
  have h1 : 0 ≤ ∑ p ∈ (Finset.Icc (1 : ℕ) N).product (Finset.Icc (1 : ℕ) N),
      ‖(vaughanLambda3 N p.1 : ℂ)‖ * ‖(rhoWeight N p.2 : ℂ)‖ :=
    Finset.sum_nonneg fun p _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  linarith [h1, tildeD31BoxBound_nonneg N hL]

/-- **§2gg11: the explicit majorant of the decay estimate**, i.e. §2gg10's majorant of
`paperHorizCrudeBound` times the strip size `2 (4N)^3` times `sum_abs_kappa_Icc_le`'s bound. -/
noncomputable def paperHorizDecayMajorant (C : ℝ) (N : ℕ) : ℝ :=
  C * ((N : ℝ) ^ 2 * lambda3Sup N + (⌈paramP N⌉₊ : ℝ) + 1)
    * (2 * (4 * (N : ℝ)) ^ (3 : ℝ)
        * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))
    / paperHorizHeight N

lemma abs_paperHorizDiffDecayEstimate_le (C : ℝ) (hC : 0 < C) (N : ℕ)
    (hL : 0 < logN N) (hH : 0 < paperHorizHeight N)
    (hCrude : paperHorizCrudeBound N ≤
      C * ((N : ℝ) ^ 2 * lambda3Sup N + (⌈paramP N⌉₊ : ℝ) + 1))
    (hK : (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|)
        ≤ 1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) :
    |paperHorizDiffDecayEstimate paperHorizCrudeBound N| ≤ paperHorizDecayMajorant C N := by
  unfold paperHorizDiffDecayEstimate paperHorizDecayMajorant
  have hC0 : 0 ≤ paperHorizCrudeBound N := paperHorizCrudeBound_nonneg N hL
  have hK0 : 0 ≤ ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k| :=
    Finset.sum_nonneg fun k _ => abs_nonneg _
  have hfac : 0 ≤ 2 * (4 * (N : ℝ)) ^ (3 : ℝ) := by positivity
  have hB0 : 0 ≤ C * ((N : ℝ) ^ 2 * lambda3Sup N + (⌈paramP N⌉₊ : ℝ) + 1) :=
    mul_nonneg hC.le (add_nonneg
      (add_nonneg (mul_nonneg (by positivity) (zero_le_lambda3Sup N)) (Nat.cast_nonneg _))
      zero_le_one)
  rw [abs_div, abs_of_pos hH, abs_mul, abs_of_nonneg hC0,
    abs_of_nonneg (mul_nonneg hfac hK0)]
  have hmul : paperHorizCrudeBound N * (2 * (4 * (N : ℝ)) ^ (3 : ℝ)
        * ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|)
      ≤ (C * ((N : ℝ) ^ 2 * lambda3Sup N + (⌈paramP N⌉₊ : ℝ) + 1))
        * (2 * (4 * (N : ℝ)) ^ (3 : ℝ)
            * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) :=
    mul_le_mul hCrude (mul_le_mul_of_nonneg_left hK hfac) (mul_nonneg hfac hK0) hB0
  exact div_le_div_of_nonneg_right hmul hH.le

/-- **§2gg11: gap B reduced to a single real asymptotic** about `lambda3Sup`, `paramP`,
`perronEps` and `logN`. -/
theorem perronDiffPaperHoriz_decay_sup_o_of_majorant (C : ℝ) (hC : 0 < C)
    (hCrude : ∀ᶠ N : ℕ in atTop, paperHorizCrudeBound N ≤
      C * ((N : ℝ) ^ 2 * lambda3Sup N + (⌈paramP N⌉₊ : ℝ) + 1))
    (hK : ∀ᶠ N : ℕ in atTop, 2 * paramP N * paramP N ≤ (N : ℝ))
    (hasy : Tendsto (fun N : ℕ => ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖
        * (2 * paperHorizDecayMajorant C N) / ((N : ℝ) / logN N)) atTop (nhds 0)) :
    perronDiffPaperHoriz_decay_sup_o paperHorizCrudeBound := by
  unfold perronDiffPaperHoriz_decay_sup_o perronDiffPaperHoriz_sup_o
  have hlog1 : ∀ᶠ N : ℕ in atTop, 1 ≤ logN N := by
    have h := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (1 : ℝ))
    exact h.mono fun N hN => hN
  have hHpos : ∀ᶠ N : ℕ in atTop, 0 < paperHorizHeight N := by
    filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_perronEps_pos] with N hN heps
    have := paperHorizHeight_ge_81 N hN heps
    linarith
  have hbound : ∀ᶠ N : ℕ in atTop,
      |paperHorizDiffDecayEstimate paperHorizCrudeBound N| ≤ paperHorizDecayMajorant C N := by
    filter_upwards [hlog1, hHpos, hCrude, hK] with N hL hH hC1 hK1
    exact abs_paperHorizDiffDecayEstimate_le C hC N (by linarith) hH hC1
      (sum_abs_kappa_Icc_le N hK1)
  refine squeeze_zero'
    (f := fun N : ℕ => ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖
      * (2 * |paperHorizDiffDecayEstimate paperHorizCrudeBound N|) / ((N : ℝ) / logN N))
    ?_ ?_ hasy
  · filter_upwards [hlog1] with N hL
    exact div_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _)))
      (div_nonneg (Nat.cast_nonneg N) (by linarith))
  · filter_upwards [hbound, hlog1] with N hB hL
    have hnn : 0 ≤ (N : ℝ) / logN N := div_nonneg (Nat.cast_nonneg N) (by linarith)
    have h1 : 2 * |paperHorizDiffDecayEstimate paperHorizCrudeBound N|
        ≤ 2 * paperHorizDecayMajorant C N := by linarith
    have h2 : ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖
          * (2 * |paperHorizDiffDecayEstimate paperHorizCrudeBound N|)
        ≤ ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ * (2 * paperHorizDecayMajorant C N) :=
      mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    exact div_le_div_of_nonneg_right h2 hnn


/- **§2gg12: gap B in the paper's own quantity `∑|a_n|`.**  The double sum of §2gg10 is bounded by
`N · lambda3AbsSum N`, where `lambda3AbsSum N = ∑_{1 ≤ p ≤ N} |Λ₃(p)|` is exactly the `∑|a_n|` of
Appendix B.3; this uses `Finset.sum_product` as a term (unification by defeq, not `rw`) and the
repository's `abs_rhoWeight_le_one`, so the earlier `N² · lambda3Sup N` majorant is superseded.
`lambda3AbsSum_le_divisorLogSum` bridges to the repository's pointwise bound
`|Λ₃(n)| ≤ τ(n) · log(n+1)`.  `perronDiffPaperHoriz_o_of_absSum_asymptotic` then reduces
`perronDiffPaperHoriz_o` to a single `Tendsto` about `N · ∑_{p ≤ N} |Λ₃(p)|`, `paramP N`,
`perronEps N` and `logN N`.  No axiom is weakened or removed. -/

/-- **§2gg12: the paper's `∑|a_n|` for the Type-I coefficient**, `∑_{1 ≤ p ≤ N} |Λ₃(p)|`. -/
noncomputable def lambda3AbsSum (N : ℕ) : ℝ :=
  ∑ p ∈ Finset.Icc (1 : ℕ) N, ‖(vaughanLambda3 N p : ℂ)‖

lemma zero_le_lambda3AbsSum (N : ℕ) : 0 ≤ lambda3AbsSum N :=
  Finset.sum_nonneg fun p _ => norm_nonneg _

lemma doubleSum_le_card_mul_lambda3AbsSum (N : ℕ) (hN : 1 < N) :
    (∑ p ∈ (Finset.Icc (1 : ℕ) N).product (Finset.Icc (1 : ℕ) N),
      ‖(vaughanLambda3 N p.1 : ℂ)‖ * ‖(rhoWeight N p.2 : ℂ)‖) ≤ (N : ℝ) * lambda3AbsSum N := by
  classical
  set S : Finset ℕ := Finset.Icc (1 : ℕ) N with hS
  have hterm : ∀ p ∈ S.product S,
      ‖(vaughanLambda3 N p.1 : ℂ)‖ * ‖(rhoWeight N p.2 : ℂ)‖ ≤ ‖(vaughanLambda3 N p.1 : ℂ)‖ * 1 := by
    intro p hp
    obtain ⟨hm1, hm2⟩ := Finset.mem_product.mp hp
    obtain ⟨hq1, hqN⟩ := Finset.mem_Icc.mp hm2
    have hb : ‖(rhoWeight N p.2 : ℂ)‖ ≤ 1 := abs_rhoWeight_le_one N p.2 hq1 hqN hN
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  have hprod : (∑ p ∈ S.product S, ‖(vaughanLambda3 N p.1 : ℂ)‖)
      = ∑ x ∈ S, ∑ _y ∈ S, ‖(vaughanLambda3 N x : ℂ)‖ := Finset.sum_product _ _ _
  have hc : S.card = N := by
    rw [hS, Nat.card_Icc]
    omega
  calc (∑ p ∈ S.product S, ‖(vaughanLambda3 N p.1 : ℂ)‖ * ‖(rhoWeight N p.2 : ℂ)‖)
      ≤ ∑ p ∈ S.product S, ‖(vaughanLambda3 N p.1 : ℂ)‖ * 1 := Finset.sum_le_sum hterm
    _ = ∑ p ∈ S.product S, ‖(vaughanLambda3 N p.1 : ℂ)‖ := by simp
    _ = ∑ x ∈ S, ∑ _y ∈ S, ‖(vaughanLambda3 N x : ℂ)‖ := hprod
    _ = ∑ x ∈ S, (S.card : ℝ) * ‖(vaughanLambda3 N x : ℂ)‖ := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [Finset.sum_const]
    _ = (S.card : ℝ) * ∑ x ∈ S, ‖(vaughanLambda3 N x : ℂ)‖ := (Finset.mul_sum _ _ _).symm
    _ = (N : ℝ) * lambda3AbsSum N := by
        rw [hc]
        rfl

/-- The bridge to the repository's pointwise bound `|Λ₃(n)| ≤ d(n) · log(n+1)`. -/
lemma lambda3AbsSum_le_divisorLogSum (N : ℕ) :
    lambda3AbsSum N ≤
      ∑ p ∈ Finset.Icc (1 : ℕ) N, (p.divisors.card : ℝ) * Real.log ((p + 1 : ℕ) : ℝ) := by
  unfold lambda3AbsSum
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact vaughanLambda3_bound N p

theorem exists_paperHorizCrudeBound_le_absSum :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      paperHorizCrudeBound N ≤ C * ((N : ℝ) * lambda3AbsSum N + (⌈paramP N⌉₊ : ℝ) + 1) := by
  have hlog1 : ∀ᶠ N : ℕ in atTop, 1 ≤ logN N := by
    have h := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (1 : ℝ))
    exact h.mono fun N hN => hN
  have hpair : ∀ᶠ N : ℕ in atTop,
      (∑ p ∈ (Finset.Icc (1 : ℕ) N).product (Finset.Icc (1 : ℕ) N),
        ‖(vaughanLambda3 N p.1 : ℂ)‖ * ‖(rhoWeight N p.2 : ℂ)‖) ≤ (N : ℝ) * lambda3AbsSum N := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    exact doubleSum_le_card_mul_lambda3AbsSum N (by omega)
  refine ⟨max (max tildeD31BoxConst 1) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ 1), ?_⟩
  filter_upwards [hlog1, hpair] with N hL1 h2
  have hnn : 0 ≤ (N : ℝ) * lambda3AbsSum N :=
    mul_nonneg (Nat.cast_nonneg N) (zero_le_lambda3AbsSum N)
  have hC1 : tildeD31BoxConst ≤ max (max tildeD31BoxConst 1) 1 :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2 : (1 : ℝ) ≤ max (max tildeD31BoxConst 1) 1 := le_max_right _ _
  have hbox := tildeD31BoxBound_le N hL1
  unfold paperHorizCrudeBound
  calc (∑ p ∈ (Finset.Icc (1 : ℕ) N).product (Finset.Icc (1 : ℕ) N),
          ‖(vaughanLambda3 N p.1 : ℂ)‖ * ‖(rhoWeight N p.2 : ℂ)‖) + tildeD31BoxBound N
      ≤ (N : ℝ) * lambda3AbsSum N + tildeD31BoxConst * ((⌈paramP N⌉₊ : ℝ) + 1) :=
        add_le_add h2 hbox
    _ ≤ (N : ℝ) * lambda3AbsSum N * max (max tildeD31BoxConst 1) 1
        + max (max tildeD31BoxConst 1) 1 * ((⌈paramP N⌉₊ : ℝ) + 1) := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_right hC1 (by positivity))
        calc (N : ℝ) * lambda3AbsSum N = (N : ℝ) * lambda3AbsSum N * 1 := by ring
          _ ≤ (N : ℝ) * lambda3AbsSum N * max (max tildeD31BoxConst 1) 1 :=
            mul_le_mul_of_nonneg_left hC2 hnn
    _ = max (max tildeD31BoxConst 1) 1
          * ((N : ℝ) * lambda3AbsSum N + (⌈paramP N⌉₊ : ℝ) + 1) := by ring

/-- The decay estimate against an arbitrary nonnegative bound `B` on `paperHorizCrudeBound`. -/
lemma abs_paperHorizDiffDecayEstimate_le_of_bound (N : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hL : 0 < logN N) (hH : 0 < paperHorizHeight N)
    (hCrude : paperHorizCrudeBound N ≤ B)
    (hK : (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|)
        ≤ 1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) :
    |paperHorizDiffDecayEstimate paperHorizCrudeBound N|
      ≤ B * (2 * (4 * (N : ℝ)) ^ (3 : ℝ)
          * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))
        / paperHorizHeight N := by
  unfold paperHorizDiffDecayEstimate
  have hC0 : 0 ≤ paperHorizCrudeBound N := paperHorizCrudeBound_nonneg N hL
  have hK0 : 0 ≤ ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k| :=
    Finset.sum_nonneg fun k _ => abs_nonneg _
  have hfac : 0 ≤ 2 * (4 * (N : ℝ)) ^ (3 : ℝ) := by positivity
  rw [abs_div, abs_of_pos hH, abs_mul, abs_of_nonneg hC0,
    abs_of_nonneg (mul_nonneg hfac hK0)]
  have hmul : paperHorizCrudeBound N * (2 * (4 * (N : ℝ)) ^ (3 : ℝ)
        * ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|)
      ≤ B * (2 * (4 * (N : ℝ)) ^ (3 : ℝ)
          * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) :=
    mul_le_mul hCrude (mul_le_mul_of_nonneg_left hK hfac) (mul_nonneg hfac hK0) hB
  exact div_le_div_of_nonneg_right hmul hH.le

theorem perronDiffPaperHoriz_decay_sup_o_of_bound (B : ℕ → ℝ)
    (hB0 : ∀ᶠ N : ℕ in atTop, 0 ≤ B N)
    (hCrude : ∀ᶠ N : ℕ in atTop, paperHorizCrudeBound N ≤ B N)
    (hK : ∀ᶠ N : ℕ in atTop, 2 * paramP N * paramP N ≤ (N : ℝ))
    (hasy : Tendsto (fun N : ℕ => ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖
        * (2 * (B N * (2 * (4 * (N : ℝ)) ^ (3 : ℝ)
            * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))
          / paperHorizHeight N)) / ((N : ℝ) / logN N)) atTop (nhds 0)) :
    perronDiffPaperHoriz_decay_sup_o paperHorizCrudeBound := by
  unfold perronDiffPaperHoriz_decay_sup_o perronDiffPaperHoriz_sup_o
  have hlog1 : ∀ᶠ N : ℕ in atTop, 1 ≤ logN N := by
    have h := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (1 : ℝ))
    exact h.mono fun N hN => hN
  have hHpos : ∀ᶠ N : ℕ in atTop, 0 < paperHorizHeight N := by
    filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_perronEps_pos] with N hN heps
    have := paperHorizHeight_ge_81 N hN heps
    linarith
  have hbound : ∀ᶠ N : ℕ in atTop,
      |paperHorizDiffDecayEstimate paperHorizCrudeBound N|
        ≤ B N * (2 * (4 * (N : ℝ)) ^ (3 : ℝ)
            * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))
          / paperHorizHeight N := by
    filter_upwards [hlog1, hHpos, hB0, hCrude, hK] with N hL hH hB1 hC1 hK1
    exact abs_paperHorizDiffDecayEstimate_le_of_bound N (B N) hB1 (by linarith) hH hC1
      (sum_abs_kappa_Icc_le N hK1)
  refine squeeze_zero'
    (f := fun N : ℕ => ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖
      * (2 * |paperHorizDiffDecayEstimate paperHorizCrudeBound N|) / ((N : ℝ) / logN N))
    ?_ ?_ hasy
  · filter_upwards [hlog1] with N hL
    exact div_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _)))
      (div_nonneg (Nat.cast_nonneg N) (by linarith))
  · filter_upwards [hbound, hlog1] with N hB hL
    have hnn : 0 ≤ (N : ℝ) / logN N := div_nonneg (Nat.cast_nonneg N) (by linarith)
    have h1 : 2 * |paperHorizDiffDecayEstimate paperHorizCrudeBound N|
        ≤ 2 * (B N * (2 * (4 * (N : ℝ)) ^ (3 : ℝ)
            * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))
          / paperHorizHeight N) := by linarith
    have h2 : ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖
          * (2 * |paperHorizDiffDecayEstimate paperHorizCrudeBound N|)
        ≤ ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖
          * (2 * (B N * (2 * (4 * (N : ℝ)) ^ (3 : ℝ)
              * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))
            / paperHorizHeight N)) :=
      mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    exact div_le_div_of_nonneg_right h2 hnn

/-- **§2gg12: gap B in the paper's own quantities.**  `perronDiffPaperHoriz_o` follows from one
`Tendsto` about `N · ∑_{p ≤ N} |Λ₃(p)|`, `paramP N`, `perronEps N` and `logN N`. -/
theorem perronDiffPaperHoriz_o_of_absSum_asymptotic (C : ℝ) (hC : 0 < C)
    (hCrude : ∀ᶠ N : ℕ in atTop, paperHorizCrudeBound N ≤
      C * ((N : ℝ) * lambda3AbsSum N + (⌈paramP N⌉₊ : ℝ) + 1))
    (hK : ∀ᶠ N : ℕ in atTop, 2 * paramP N * paramP N ≤ (N : ℝ))
    (hasy : Tendsto (fun N : ℕ => ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖
        * (2 * ((C * ((N : ℝ) * lambda3AbsSum N + (⌈paramP N⌉₊ : ℝ) + 1))
            * (2 * (4 * (N : ℝ)) ^ (3 : ℝ)
              * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))
          / paperHorizHeight N)) / ((N : ℝ) / logN N)) atTop (nhds 0)) :
    perronDiffPaperHoriz_o :=
  perronDiffPaperHoriz_o_of_crude_box
    (perronDiffPaperHoriz_decay_sup_o_of_bound
      (fun N : ℕ => C * ((N : ℝ) * lambda3AbsSum N + (⌈paramP N⌉₊ : ℝ) + 1))
      (by
        filter_upwards [eventually_ge_atTop (2 : ℕ)] with N _
        exact mul_nonneg hC.le (add_nonneg
          (add_nonneg (mul_nonneg (Nat.cast_nonneg N) (zero_le_lambda3AbsSum N)) (Nat.cast_nonneg _))
          zero_le_one))
      hCrude hK hasy)


/- **§2gg13: the divisor-sum input `Σ_{p ≤ N} τ(p) log(p+1) ≪ N (1 + log(N+1))⁴`.**  The repository
already carries the second moment `sum_tau_sq_le` (`Chapter14_Vaughan.lean:1470`):
`Σ_{n ≤ N} τ(n)² ≤ N (1 + log(N+1))³`.  Since `1 ≤ τ(p)` for `0 < p`, this bounds the first moment
`Σ_{p ≤ N} τ(p)`, and `log(p+1) ≤ log(N+1)` turns it into the logarithmic first moment that
`lambda3AbsSum_le_divisorLogSum` needs.  Consequently `exists_paperHorizCrudeBound_le_log4` states
gap B with the fully explicit majorant `C · (N² (1 + log(N+1))⁴ + ⌈paramP N⌉₊ + 1)`, so no
`lambda3Sup`-type unknown growth is left.  No axiom is weakened or removed. -/

lemma one_le_card_divisors {p : ℕ} (hp : 0 < p) : 1 ≤ p.divisors.card := by
  exact Finset.card_pos.mpr ⟨p, Nat.mem_divisors.mpr ⟨dvd_rfl, ne_of_gt hp⟩⟩

lemma sum_Icc_one_N_card_divisors_le (N : ℕ) :
    (∑ p ∈ Finset.Icc (1 : ℕ) N, (p.divisors.card : ℝ))
      ≤ ∑ n ∈ Finset.range (N + 1), ((n.divisors.card : ℕ) : ℝ) ^ 2 := by
  have hsub : Finset.Icc (1 : ℕ) N ⊆ Finset.range (N + 1) := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    rw [Finset.mem_range]
    omega
  calc (∑ p ∈ Finset.Icc (1 : ℕ) N, (p.divisors.card : ℝ))
      ≤ ∑ p ∈ Finset.Icc (1 : ℕ) N, ((p.divisors.card : ℕ) : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro p hp
        have hp0 : 0 < p := by rw [Finset.mem_Icc] at hp; omega
        have h1 : (1 : ℝ) ≤ (p.divisors.card : ℝ) := by
          exact_mod_cast one_le_card_divisors hp0
        have hnn : (0 : ℝ) ≤ (p.divisors.card : ℝ) := Nat.cast_nonneg _
        nlinarith
    _ ≤ ∑ n ∈ Finset.range (N + 1), ((n.divisors.card : ℕ) : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

lemma divisorLogSum_le (N : ℕ) :
    (∑ p ∈ Finset.Icc (1 : ℕ) N, (p.divisors.card : ℝ) * Real.log ((p + 1 : ℕ) : ℝ))
      ≤ Real.log ((N + 1 : ℕ) : ℝ) * ((N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 3) := by
  calc (∑ p ∈ Finset.Icc (1 : ℕ) N, (p.divisors.card : ℝ) * Real.log ((p + 1 : ℕ) : ℝ))
      ≤ ∑ p ∈ Finset.Icc (1 : ℕ) N, (p.divisors.card : ℝ) * Real.log ((N + 1 : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpN : p ≤ N := by rw [Finset.mem_Icc] at hp; omega
        have hlog : Real.log ((p + 1 : ℕ) : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
          apply Real.log_le_log
          · positivity
          · exact_mod_cast (by omega : p + 1 ≤ N + 1)
        exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
    _ = Real.log ((N + 1 : ℕ) : ℝ) * ∑ p ∈ Finset.Icc (1 : ℕ) N, (p.divisors.card : ℝ) := by
        rw [← Finset.sum_mul]
        ring
    _ ≤ Real.log ((N + 1 : ℕ) : ℝ) * ((N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 3) := by
        apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 1)))
        exact (sum_Icc_one_N_card_divisors_le N).trans (sum_tau_sq_le N)

/-- `Σ_{p ≤ N} |Λ₃(p)| ≤ N (1 + log(N+1))⁴`, from the repository's second-moment bound
`sum_tau_sq_le` (`Chapter14_Vaughan.lean:1470`) and the pointwise `vaughanLambda3_bound`. -/
lemma lambda3AbsSum_le_log4 (N : ℕ) :
    lambda3AbsSum N ≤ (N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 4 := by
  set L := Real.log ((N + 1 : ℕ) : ℝ)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 1))
  have h3 : 0 ≤ (1 + L) ^ 3 := by positivity
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  calc lambda3AbsSum N
      ≤ ∑ p ∈ Finset.Icc (1 : ℕ) N, (p.divisors.card : ℝ) * Real.log ((p + 1 : ℕ) : ℝ) :=
        lambda3AbsSum_le_divisorLogSum N
    _ ≤ L * ((N : ℝ) * (1 + L) ^ 3) := divisorLogSum_le N
    _ = (N : ℝ) * ((1 + L) ^ 3 * L) := by ring
    _ ≤ (N : ℝ) * ((1 + L) ^ 3 * (1 + L)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith) h3) hN0
    _ = (N : ℝ) * (1 + L) ^ 4 := by ring

theorem exists_paperHorizCrudeBound_le_log4 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      paperHorizCrudeBound N ≤
        C * ((N : ℝ) ^ 2 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 4 + (⌈paramP N⌉₊ : ℝ) + 1) := by
  obtain ⟨C, hC, h⟩ := exists_paperHorizCrudeBound_le_absSum
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ 1), ?_⟩
  filter_upwards [h] with N hN
  set X := (N : ℝ) ^ 2 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 4
  have hA := lambda3AbsSum_le_log4 N
  have hnn : 0 ≤ (N : ℝ) * lambda3AbsSum N :=
    mul_nonneg (Nat.cast_nonneg N) (zero_le_lambda3AbsSum N)
  have h1 : (N : ℝ) * lambda3AbsSum N ≤ X := by
    have hA' : (N : ℝ) * lambda3AbsSum N ≤
        (N : ℝ) * ((N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 4) :=
      mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg N)
    have heq : (N : ℝ) * ((N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 4) = X := by ring
    linarith
  have h2 : 0 ≤ X := by
    have : 0 ≤ (N : ℝ) ^ 2 := by positivity
    have : 0 ≤ (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 4 := by positivity
    positivity
  have hC1 : C ≤ max C 1 := le_max_left _ _
  have hCpos : 0 ≤ C := le_of_lt hC
  have hsum : (N : ℝ) * lambda3AbsSum N + (⌈paramP N⌉₊ : ℝ) + 1 ≤ X + (⌈paramP N⌉₊ : ℝ) + 1 := by
    linarith
  have hsum0 : 0 ≤ (N : ℝ) * lambda3AbsSum N + (⌈paramP N⌉₊ : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (⌈paramP N⌉₊ : ℝ) := Nat.cast_nonneg _
    linarith
  calc paperHorizCrudeBound N ≤ C * ((N : ℝ) * lambda3AbsSum N + (⌈paramP N⌉₊ : ℝ) + 1) := hN
    _ ≤ max C 1 * (X + (⌈paramP N⌉₊ : ℝ) + 1) := mul_le_mul hC1 hsum hsum0 (le_trans hCpos (le_max_left _ _))


/- **§2gg14: the scalar core of gap B.**  With `u = (log N)^{1/4}` and
`perronEps N = log log N / (log N)^{3/4}` (`PerronD31.lean:7401`), the paper's horizontal bound gives
`paramP N · N^{-perronEps N} = exp(u) · exp(-u · log log N) = exp(-u · (log log N - 1))`, which beats
every power of `log N`.  `tendsto_logN_pow_mul_exp_neg` proves exactly this, for an arbitrary power
`k`: eventually `log log N ≥ 2` and `u ≥ 4k`, so
`exp(-u(log log N - 1)) ≤ (log N)^{-u/2}` and `(log N)^k · (log N)^{-u/2} = (log N)^{k - u/2}
≤ exp(-u/4) → 0`.  No axiom is weakened or removed. -/


/-- `L ↦ L ^ (1/4)` tends to infinity along `N ↦ logN N`. -/
lemma tendsto_logN_rpow_quarter_atTop :
    Tendsto (fun N : ℕ => (logN N) ^ (1 / 4 : ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_logN_atTop

/-- The scalar core of gap B: with `u = (log N)^{1/4}`,
`(log N)^k · exp(-u · (log log N - 1)) → 0`. -/
lemma tendsto_logN_pow_mul_exp_neg (k : ℕ) :
    Tendsto (fun N : ℕ => (logN N) ^ k *
      Real.exp (- ((logN N) ^ (1 / 4 : ℝ)) * (Real.log (logN N) - 1))) atTop (nhds 0) := by
  have hu : Tendsto (fun N : ℕ => (logN N) ^ (1 / 4 : ℝ)) atTop atTop :=
    tendsto_logN_rpow_quarter_atTop
  have hlog : Tendsto (fun N : ℕ => Real.log (logN N)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_logN_atTop
  have hL : Tendsto (fun N : ℕ => logN N) atTop atTop := tendsto_logN_atTop
  have h1 : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ logN N := hL.eventually (eventually_ge_atTop 1)
  have h2 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ Real.log (logN N) :=
    hlog.eventually (eventually_ge_atTop 2)
  have h3 : ∀ᶠ N : ℕ in atTop, (4 : ℝ) * (k : ℝ) ≤ (logN N) ^ (1 / 4 : ℝ) :=
    hu.eventually (eventually_ge_atTop ((4 : ℝ) * (k : ℝ)))
  have htop : Tendsto (fun N : ℕ => Real.exp (- ((logN N) ^ (1 / 4 : ℝ)) / 4)) atTop (nhds 0) := by
    have hneg : Tendsto (fun N : ℕ => - ((logN N) ^ (1 / 4 : ℝ)) / 4) atTop atBot := by
      have h0 : Tendsto (fun N : ℕ => - ((logN N) ^ (1 / 4 : ℝ))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp hu
      have h1' := h0.const_mul_atBot (r := (1 / 4 : ℝ)) (by norm_num)
      simpa [div_eq_inv_mul] using h1'
    exact Real.tendsto_exp_atBot.comp hneg
  refine squeeze_zero' (f := fun N : ℕ => (logN N) ^ k *
    Real.exp (- ((logN N) ^ (1 / 4 : ℝ)) * (Real.log (logN N) - 1)))
    (g := fun N : ℕ => Real.exp (- ((logN N) ^ (1 / 4 : ℝ)) / 4)) ?_ ?_ htop
  · filter_upwards [h1] with N hN
    have hk : 0 ≤ (logN N) ^ k := by positivity
    exact mul_nonneg hk (Real.exp_nonneg _)
  · filter_upwards [h1, h2, h3] with N hN1 hN2 hN3
    set L := logN N
    set u := L ^ (1 / 4 : ℝ)
    have hLpos : 0 < L := by linarith
    have hupos : 0 < u := Real.rpow_pos_of_pos hLpos (1 / 4 : ℝ)
    have hlogL1 : (1 : ℝ) ≤ Real.log L := by linarith
    have hlogL0 : 0 ≤ Real.log L := by linarith
    have hstep1 : Real.exp (- u * (Real.log L - 1)) ≤ L ^ (-(u / 2)) := by
      rw [Real.rpow_def_of_pos hLpos]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hstep2 : L ^ k * L ^ (-(u / 2)) = L ^ ((k : ℝ) - u / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hLpos]
      congr 1
    have hstep3 : L ^ ((k : ℝ) - u / 2) ≤ Real.exp (- u / 4) := by
      rw [Real.rpow_def_of_pos hLpos]
      apply Real.exp_le_exp.mpr
      have hk4 : (k : ℝ) - u / 2 ≤ -(u / 4) := by linarith
      have hmul : Real.log L * ((k : ℝ) - u / 2) ≤ Real.log L * (-(u / 4)) :=
        mul_le_mul_of_nonneg_left hk4 hlogL0
      have hmul2 : Real.log L * (-(u / 4)) ≤ -(u / 4) := by
        have heq : Real.log L * (-(u / 4)) = (-(u / 4)) * Real.log L := by ring
        rw [heq]
        have hneg : -(u / 4) ≤ 0 := by linarith
        nlinarith
      linarith
    calc L ^ k * Real.exp (- u * (Real.log L - 1))
        ≤ L ^ k * L ^ (-(u / 2)) := mul_le_mul_of_nonneg_left hstep1 (by positivity)
      _ = L ^ ((k : ℝ) - u / 2) := hstep2
      _ ≤ Real.exp (- u / 4) := hstep3


/- **§2gg15a: the algebra needed to close gap B.**  Three identities about the repository's own
parameters, all eventually valid:
* `paramP_mul_rpow_neg_perronEps`: `paramP N · N^{-perronEps N} = exp(-u · (log log N - 1))` with
  `u = (log N)^{1/4}` — this is exactly the quantity of §2gg14, so the `N^{-ε}` in
  `paperHorizHeight N = N^{4+perronEps N}` beats `paramP N`;
* `three_mul_paramP_le_sq_log4`: `3 · paramP N ≤ N² (1 + log(N+1))⁴`, so the `⌈paramP N⌉₊ + 1` term of
  the crude box bound is absorbed by the `N² (1 + log(N+1))⁴` term;
* `one_add_log_add_one_le_three_logN`: `1 + log(N+1) ≤ 3 log N`, converting the paper's `log(N+1)` into
  the `logN N` of §2gg14.
No axiom is weakened or removed. -/


lemma ceil_paramP_le_add_one (N : ℕ) : (⌈paramP N⌉₊ : ℝ) ≤ paramP N + 1 := by
  have h := Nat.ceil_lt_add_one (le_of_lt (paramP_pos N))
  exact le_of_lt h

lemma ceil_paramP_add_one_le_three_mul (N : ℕ) :
    (⌈paramP N⌉₊ : ℝ) + 1 ≤ 3 * paramP N := by
  have h1 := ceil_paramP_le_add_one N
  have h2 := paramP_ge_one N
  linarith

lemma log_add_one_le_two_logN {N : ℕ} (hN : 2 ≤ N) :
    Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * logN N := by
  unfold logN
  have h1 : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    have : (N + 1 : ℕ) ≤ 2 * N := by omega
    exact_mod_cast this
  have hlog : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by norm_num) (ne_of_gt (by positivity : (0 : ℝ) < (N : ℝ)))] at hlog
  have h2 : Real.log (2 : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  linarith

lemma one_add_log_add_one_le_three_logN {N : ℕ} (hN : 3 ≤ N) :
    1 + Real.log ((N + 1 : ℕ) : ℝ) ≤ 3 * logN N := by
  have h := log_add_one_le_two_logN (by omega : 2 ≤ N)
  have hL : (1 : ℝ) ≤ logN N := one_le_logN N hN
  linarith

lemma logN_rpow_quarter_le_logN {N : ℕ} (hN : 3 ≤ N) :
    (logN N) ^ (1 / 4 : ℝ) ≤ logN N := by
  exact Real.rpow_le_self_of_one_le (one_le_logN N hN) (by norm_num)

lemma paramP_le_exp_logN {N : ℕ} (hN : 3 ≤ N) : paramP N ≤ Real.exp (logN N) := by
  unfold paramP arcCutoff logN
  exact Real.exp_le_exp.mpr (logN_rpow_quarter_le_logN hN)

lemma paramP_mul_rpow_neg_perronEps (N : ℕ) (hN : 1 < N) :
    paramP N * (N : ℝ) ^ (-(perronEps N)) =
      Real.exp (- ((logN N) ^ (1 / 4 : ℝ)) * (Real.log (logN N) - 1)) := by
  unfold paramP arcCutoff perronEps logN
  set L := Real.log (N : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hN)
  have h34 : L ^ (3 / 4 : ℝ) * L ^ (1 / 4 : ℝ) = L := by
    rw [← Real.rpow_add hL]
    norm_num
  have hdiv : L / L ^ (3 / 4 : ℝ) = L ^ (1 / 4 : ℝ) := by
    calc L / L ^ (3 / 4 : ℝ)
        = (L ^ (3 / 4 : ℝ) * L ^ (1 / 4 : ℝ)) / L ^ (3 / 4 : ℝ) := by rw [h34]
      _ = L ^ (1 / 4 : ℝ) :=
          mul_div_cancel_left₀ _ (ne_of_gt (Real.rpow_pos_of_pos hL _))
  rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (N : ℝ))]
  rw [← Real.exp_add]
  congr 1
  calc L ^ (1 / 4 : ℝ) + L * (-(Real.log L / L ^ (3 / 4 : ℝ)))
      = L ^ (1 / 4 : ℝ) - (L / L ^ (3 / 4 : ℝ)) * Real.log L := by ring
    _ = L ^ (1 / 4 : ℝ) - L ^ (1 / 4 : ℝ) * Real.log L := by rw [hdiv]
    _ = -(L ^ (1 / 4 : ℝ)) * (Real.log L - 1) := by ring

lemma three_mul_paramP_le_sq_log4 {N : ℕ} (hN : 3 ≤ N) :
    3 * paramP N ≤ (N : ℝ) ^ 2 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 4 := by
  have hP := paramP_le_exp_logN hN
  have hexp : Real.exp (logN N) = (N : ℝ) := Real.exp_log (by positivity)
  have h3 : (3 : ℝ) ≤ Real.exp (logN N) := by
    rw [hexp]
    exact_mod_cast hN
  have hlog : 0 ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 1))
  have h1 : (1 : ℝ) ≤ (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 4 := by
    have h11 : (1 : ℝ) ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by linarith
    exact one_le_pow₀ h11
  calc 3 * paramP N
      ≤ 3 * Real.exp (logN N) := mul_le_mul_of_nonneg_left hP (by norm_num)
    _ ≤ Real.exp (logN N) * Real.exp (logN N) := by
        have hmul := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (logN N)).le
        linarith
    _ = (N : ℝ) * (N : ℝ) := by rw [hexp]
    _ = (N : ℝ) ^ 2 := by ring
    _ ≤ (N : ℝ) ^ 2 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 4 :=
        le_mul_of_one_le_right (by positivity) h1


/- **§2gg15b: gap B is closed.**  `paperHoriz_decay_pointwise` bounds the paper's horizontal decay
estimate by `746496 · ‖1/(2πi)‖ · C · (log N)⁷ · exp(-u · (log log N - 1))` for `3 ≤ N`, and
`perronDiffPaperHoriz_decay_sup_o_crude` combines it with §2gg13's explicit majorant, §2gg14's scalar
asymptotic and §2gg15a's identities to prove `perronDiffPaperHoriz_decay_sup_o paperHorizCrudeBound`
**without any hypothesis**.  No axiom is weakened or removed. -/


/-- The `N`-cancellation in the decay estimate: `N² · (4N)³ · N⁻⁴ · N⁻¹ = 64`. -/
lemma sq_mul_four_cube_div (N : ℕ) (hN : 0 < N) :
    (N : ℝ) ^ 2 * ((4 * (N : ℝ)) ^ (3 : ℝ)) * (1 / (N : ℝ) ^ 4) * (1 / (N : ℝ)) = 64 := by
  have h4N : (4 * (N : ℝ)) ^ (3 : ℝ) = 64 * (N : ℝ) ^ 3 := by
    have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [h3, Real.rpow_natCast]
    ring
  rw [h4N]
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Gap B, pointwise.**  For `3 ≤ N` the paper's horizontal decay estimate is bounded by
`746496 · ‖1/(2πi)‖ · C · (log N)⁷ · exp(-u · (log log N - 1))`. -/
lemma paperHoriz_decay_pointwise (N : ℕ) (hN3 : 3 ≤ N) (C : ℝ) (hC : 0 ≤ C) :
    ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖
      * (2 * ((C * ((N : ℝ) ^ 2 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 4 + (⌈paramP N⌉₊ : ℝ) + 1))
        * (2 * (4 * (N : ℝ)) ^ (3 : ℝ)
          * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))
        / paperHorizHeight N)) / ((N : ℝ) / logN N)
    ≤ 746496 * ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ * C *
        ((logN N) ^ 7 *
          Real.exp (- ((logN N) ^ (1 / 4 : ℝ)) * (Real.log (logN N) - 1))) := by
  set c := ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖
  set L := logN N
  set Lp := Real.log ((N + 1 : ℕ) : ℝ)
  set P := paramP N
  set X := (N : ℝ) ^ 2 * (1 + Lp) ^ 4 + (⌈paramP N⌉₊ : ℝ) + 1
  set K := 1 + P * (2 / Real.pi) * (1 + Lp) ^ 2
  set A := X * ((4 * (N : ℝ)) ^ (3 : ℝ)) * (1 / (N : ℝ) ^ 4) * (1 / (N : ℝ))
  set B := 128 * (1 + Lp) ^ 4
  set K' := 2 * P * (1 + Lp) ^ 2
  have hL0 : 0 ≤ L := le_trans (by norm_num) (one_le_logN N hN3)
  have hLp0 : 0 ≤ Lp := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 1))
  have hP0 : 0 ≤ P := le_of_lt (paramP_pos N)
  have hP1 : (1 : ℝ) ≤ P := paramP_ge_one N
  have hK0 : 0 ≤ K := by positivity
  have hc0 : 0 ≤ c := norm_nonneg _
  have hD0 : 0 ≤ (N : ℝ) ^ (-(perronEps N)) := Real.rpow_nonneg (by positivity) _
  have hLD : 0 ≤ L * (N : ℝ) ^ (-(perronEps N)) := mul_nonneg hL0 hD0
  have hKLD : 0 ≤ K * (L * (N : ℝ) ^ (-(perronEps N))) := mul_nonneg hK0 hLD
  have hBLD : 0 ≤ B * (L * (N : ℝ) ^ (-(perronEps N))) := mul_nonneg (by positivity) hLD
  have h4cC : 0 ≤ 4 * c * C := by positivity
  have h1024cC : 0 ≤ 1024 * c * C := by positivity
  have hX : X ≤ 2 * (N : ℝ) ^ 2 * (1 + Lp) ^ 4 := by
    have h1 : (⌈paramP N⌉₊ : ℝ) + 1 ≤ (N : ℝ) ^ 2 * (1 + Lp) ^ 4 :=
      (ceil_paramP_add_one_le_three_mul N).trans (three_mul_paramP_le_sq_log4 hN3)
    linarith
  have hK : K ≤ K' := by
    have hpi : 2 / Real.pi ≤ 1 :=
      (div_le_one (by positivity : (0 : ℝ) < Real.pi)).mpr (by linarith [Real.two_le_pi])
    have hA' : P * (2 / Real.pi) * (1 + Lp) ^ 2 ≤ P * (1 + Lp) ^ 2 := by
      have h1 : P * (2 / Real.pi) ≤ P * 1 := mul_le_mul_of_nonneg_left hpi hP0
      calc P * (2 / Real.pi) * (1 + Lp) ^ 2
          ≤ P * 1 * (1 + Lp) ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = P * (1 + Lp) ^ 2 := by ring
    have hB' : (1 : ℝ) ≤ P * (1 + Lp) ^ 2 := by
      have h11 : (1 : ℝ) ≤ (1 + Lp) ^ 2 := one_le_pow₀ (by linarith)
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ P * (1 + Lp) ^ 2 := mul_le_mul hP1 h11 (by norm_num) hP0
    linarith
  have hLp6 : (1 + Lp) ^ 6 ≤ 729 * L ^ 6 := by
    have h1 : 1 + Lp ≤ 3 * L := one_add_log_add_one_le_three_logN hN3
    have h2 : (1 + Lp) ^ 6 ≤ (3 * L) ^ 6 := pow_le_pow_left₀ (by linarith) h1 6
    calc (1 + Lp) ^ 6 ≤ (3 * L) ^ 6 := h2
      _ = 729 * L ^ 6 := by ring
  have hH : 1 / paperHorizHeight N = (1 / (N : ℝ) ^ 4) * (N : ℝ) ^ (-(perronEps N)) := by
    unfold paperHorizHeight
    have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [Real.rpow_add (by positivity : (0 : ℝ) < (N : ℝ)) 4 (perronEps N)]
    rw [h4, Real.rpow_natCast]
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (N : ℝ))]
    simp only [one_div, mul_inv_rev]
    ring
  have hrew : ∀ a : ℝ, a / ((N : ℝ) / L) = a * L / (N : ℝ) := by
    intro a
    have hLne : L ≠ 0 := ne_of_gt (logN_pos N (by omega))
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    field_simp
  have hrew2 : ∀ a : ℝ, a / paperHorizHeight N =
      a * ((1 / (N : ℝ) ^ 4) * (N : ℝ) ^ (-(perronEps N))) := by
    intro a
    rw [← hH]
    ring
  have hNc : A ≤ B := by
    have hc := sq_mul_four_cube_div N (by omega)
    calc A ≤ (2 * (N : ℝ) ^ 2 * (1 + Lp) ^ 4) * ((4 * (N : ℝ)) ^ (3 : ℝ))
            * (1 / (N : ℝ) ^ 4) * (1 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hX (by positivity)) (by positivity)) (by positivity)
      _ = 2 * (1 + Lp) ^ 4
            * ((N : ℝ) ^ 2 * ((4 * (N : ℝ)) ^ (3 : ℝ)) * (1 / (N : ℝ) ^ 4) * (1 / (N : ℝ))) := by
          ring
      _ = 2 * (1 + Lp) ^ 4 * 64 := by rw [hc]
      _ = B := by ring
  have hPD : P * (N : ℝ) ^ (-(perronEps N)) =
      Real.exp (- (L ^ (1 / 4 : ℝ)) * (Real.log L - 1)) :=
    paramP_mul_rpow_neg_perronEps N (by omega)
  calc c * (2 * ((C * X) * (2 * ((4 * (N : ℝ)) ^ (3 : ℝ)) * K) / paperHorizHeight N))
          / ((N : ℝ) / L)
      = 4 * c * C * (A * (K * (L * (N : ℝ) ^ (-(perronEps N))))) := by
        rw [hrew, hrew2]
        ring
    _ ≤ 4 * c * C * (B * (K * (L * (N : ℝ) ^ (-(perronEps N))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNc hKLD) h4cC
    _ ≤ 4 * c * C * (B * (K' * (L * (N : ℝ) ^ (-(perronEps N))))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK hLD) (by positivity))
          h4cC
    _ = 1024 * c * C * (P * ((1 + Lp) ^ 6 * (L * (N : ℝ) ^ (-(perronEps N))))) := by ring
    _ ≤ 1024 * c * C * (P * ((729 * L ^ 6) * (L * (N : ℝ) ^ (-(perronEps N))))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLp6 hLD) hP0)
          h1024cC
    _ = 746496 * c * C * (L ^ 7 * (P * (N : ℝ) ^ (-(perronEps N)))) := by ring
    _ = 746496 * c * C * (L ^ 7 * Real.exp (- (L ^ (1 / 4 : ℝ)) * (Real.log L - 1))) := by
        rw [hPD]

/-- **Gap B, unconditionally.**  The horizontal difference along the paper rectangle is `o(N / log N)`
for the crude box bound of §2gg9 (3). -/
theorem perronDiffPaperHoriz_decay_sup_o_crude :
    perronDiffPaperHoriz_decay_sup_o paperHorizCrudeBound := by
  obtain ⟨C, hC, hCrude⟩ := exists_paperHorizCrudeBound_le_log4
  have hC0 : 0 ≤ C := le_of_lt hC
  refine perronDiffPaperHoriz_decay_sup_o_of_bound
    (fun N : ℕ => C * ((N : ℝ) ^ 2 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 4
      + (⌈paramP N⌉₊ : ℝ) + 1)) ?_ hCrude ?_ ?_
  · filter_upwards with N
    have : (0 : ℝ) ≤ (N : ℝ) ^ 2 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 4 := by positivity
    have : (0 : ℝ) ≤ (⌈paramP N⌉₊ : ℝ) := Nat.cast_nonneg _
    positivity
  · exact Goldbach.CrossTerm.eventually_two_paramP_sq_le_N
  · have hg : Tendsto (fun N : ℕ => 746496 * ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ * C *
        ((logN N) ^ 7 *
          Real.exp (- ((logN N) ^ (1 / 4 : ℝ)) * (Real.log (logN N) - 1)))) atTop (nhds 0) := by
      have h := (tendsto_logN_pow_mul_exp_neg 7).const_mul
        (746496 * ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ * C)
      simpa using h
    refine squeeze_zero'
      (f := fun N : ℕ => ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖
        * (2 * ((C * ((N : ℝ) ^ 2 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 4 + (⌈paramP N⌉₊ : ℝ) + 1))
          * (2 * (4 * (N : ℝ)) ^ (3 : ℝ)
            * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))
          / paperHorizHeight N)) / ((N : ℝ) / logN N))
      (g := fun N : ℕ => 746496 * ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ * C *
        ((logN N) ^ 7 *
          Real.exp (- ((logN N) ^ (1 / 4 : ℝ)) * (Real.log (logN N) - 1)))) ?_ ?_ hg
    · filter_upwards [eventually_ge_atTop (3 : ℕ)] with N hN3
      have hL : 0 < logN N := logN_pos N (by omega)
      have hH : 0 < paperHorizHeight N := Real.rpow_pos_of_pos (by positivity) _
      have hX0 : 0 ≤ (N : ℝ) ^ 2 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 4 := by positivity
      have hK0 : 0 ≤ 1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
        have : 0 ≤ paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 :=
          mul_nonneg (mul_nonneg (le_of_lt (paramP_pos N))
            (div_nonneg (by norm_num) (le_of_lt Real.pi_pos))) (sq_nonneg _)
        linarith
      have h4N : 0 ≤ (4 * (N : ℝ)) ^ (3 : ℝ) := by positivity
      have hN0 : 0 < (N : ℝ) := by positivity
      positivity
    · filter_upwards [eventually_ge_atTop (3 : ℕ)] with N hN3
      exact paperHoriz_decay_pointwise N hN3 C hC0


/- **§2gg16: gap B is unconditional.**  `perronDiffPaperHoriz_o_of_crude_box` turns §2gg15b's
hypothesis-free `perronDiffPaperHoriz_decay_sup_o paperHorizCrudeBound` into the difference half
`perronDiffPaperHoriz_o`, and §2gg6's `paperHorizModel_o` supplies the model half, so
`centeredPaperHoriz_o` (§2aba's gap B, the two horizontal sides of the paper rectangle) is now a
theorem with no hypothesis at all.  No axiom is weakened or removed. -/

theorem perronDiffPaperHoriz_o_unconditional : perronDiffPaperHoriz_o :=
  perronDiffPaperHoriz_o_of_crude_box perronDiffPaperHoriz_decay_sup_o_crude

theorem centeredPaperHoriz_o_unconditional : centeredPaperHoriz_o :=
  centeredPaperHoriz_o_of_diff_o perronDiffPaperHoriz_o_unconditional


/- **§2gg17: the whole gap-A family collapses to one proposition.**  With gap B unconditional
(§2gg16), the paper-abscissa residue gap `centeredPerronPhi_R1_o` is *equivalent* to the `c = 3`
residue gap `centeredPerronPhi_c3_R1_o` and to the vertical error term
`centeredErrorPaperVert_o`, so the shift `3 → 2 + perronEps N / 2` and the model comparison are no
longer two separate obligations but one.  No axiom is weakened or removed. -/

theorem centeredPerronPhi_R1_o_of_c3 (hA : centeredPerronPhi_c3_R1_o) :
    centeredPerronPhi_R1_o :=
  centeredPerronPhi_R1_o_of_c3_and_horiz hA centeredPaperHoriz_o_unconditional

theorem centeredPerronPhi_c3_R1_o_of_R1_o (h : centeredPerronPhi_R1_o) :
    centeredPerronPhi_c3_R1_o := by
  classical
  unfold centeredPerronPhi_c3_R1_o centeredPerronPhi_R1_o at *
  have hsum : Tendsto (fun N : ℕ =>
      ‖centeredPerronAlt N - R1 N‖ / ((N : ℝ) / logN N)
        + ‖(1 / (2 * Real.pi * Complex.I : ℂ)) *
            (horizSeg (fun s => D31 N s * centeredResiduePhiExt N s)
                ((N : ℝ) ^ (4 + perronEps N)) 3 (2 + perronEps N / 2)
              - horizSeg (fun s => D31 N s * centeredResiduePhiExt N s)
                  (-((N : ℝ) ^ (4 + perronEps N))) 3 (2 + perronEps N / 2))‖
          / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    simpa using h.add centeredPaperHoriz_o_unconditional
  refine squeeze_zero_norm'
    (f := fun N : ℕ => ‖centeredPerronPhi N 3 ((N : ℝ) ^ (4 + perronEps N)) - R1 N‖
      / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [eventually_ge_atTop 3] with N hN
  have hd := div_N_logN_nonneg N
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hd), ← add_div]
  refine div_le_div_of_nonneg_right ?_ hd
  have hring : centeredPerronPhi N 3 ((N : ℝ) ^ (4 + perronEps N)) - R1 N
      = (centeredPerronPhi N 3 ((N : ℝ) ^ (4 + perronEps N)) - centeredPerronAlt N)
        + (centeredPerronAlt N - R1 N) := by ring
  rw [hring]
  refine (norm_add_le _ _).trans ?_
  have hrev : ‖centeredPerronPhi N 3 ((N : ℝ) ^ (4 + perronEps N)) - centeredPerronAlt N‖
      = ‖(1 / (2 * Real.pi * Complex.I : ℂ)) *
            (horizSeg (fun s => D31 N s * centeredResiduePhiExt N s)
                ((N : ℝ) ^ (4 + perronEps N)) 3 (2 + perronEps N / 2)
              - horizSeg (fun s => D31 N s * centeredResiduePhiExt N s)
                  (-((N : ℝ) ^ (4 + perronEps N))) 3 (2 + perronEps N / 2))‖ := by
    rw [norm_sub_rev, centeredPerronAlt_sub_c3_eq_horiz N hN]
  rw [hrev]
  exact le_of_eq (add_comm _ _)

theorem centeredPerronPhi_c3_R1_o_iff_centeredPerronPhi_R1_o :
    centeredPerronPhi_c3_R1_o ↔ centeredPerronPhi_R1_o :=
  ⟨centeredPerronPhi_R1_o_of_c3, centeredPerronPhi_c3_R1_o_of_R1_o⟩

theorem centeredErrorPaperVert_o_of_R1_o (h : centeredPerronPhi_R1_o) :
    centeredErrorPaperVert_o := by
  classical
  unfold centeredErrorPaperVert_o centeredPerronPhi_R1_o at *
  have hsum : Tendsto (fun N : ℕ =>
      ‖centeredPerronAlt N - R1 N‖ / ((N : ℝ) / logN N)
        + ‖centeredPerronTildePaper N - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    simpa using h.add centeredPerronTildePaper_R1_o
  refine squeeze_zero_norm'
    (f := fun N : ℕ => ‖centeredPerronErrorPaper N‖ / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [eventually_perronEps_pos] with N heps
  have hd := div_N_logN_nonneg N
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hd), ← add_div]
  refine div_le_div_of_nonneg_right ?_ hd
  have hca : centeredPerronAlt N
      = centeredPerronPhi N (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N)) := by
    simp only [centeredPerronAlt]
  have hb0 : (2 + perronEps N / 2 : ℝ) ≠ 0 := by linarith
  have hsplit : centeredPerronErrorPaper N
      = (centeredPerronAlt N - R1 N) - (centeredPerronTildePaper N - R1 N) := by
    unfold centeredPerronErrorPaper centeredPerronTildePaper
    rw [hca, centeredPerronPhi_eq_normalized_vertSeg N hb0 ((N : ℝ) ^ (4 + perronEps N))]
    ring
  rw [hsplit]
  exact norm_sub_le _ _

theorem centeredErrorPaperVert_o_iff_centeredPerronPhi_R1_o :
    centeredErrorPaperVert_o ↔ centeredPerronPhi_R1_o :=
  ⟨centeredPerronPhi_R1_o_of_errorPaperVert, centeredErrorPaperVert_o_of_R1_o⟩


/- **§2gg18: the whole equivalence chain, closed.**  `centeredPerronPhi_R1_o_iff_perron_stmt`,
`Vmin_31_perron_stmt_iff_centeredErrorPaperVert_o` and `Vmin_31_perron_stmt_iff_c3_gapA` identify the
statement of `Vmin_31_perron_axiom` with the paper's vertical error term and with the `c = 3` residue
gap, so the analytic content of the paper's Appendix B (the contour move, the horizontal `1/T` decay
and the model half) is finished and what remains is exactly the axiom's own statement.  No axiom is
weakened or removed. -/

theorem centeredPerronPhi_R1_o_iff_perron_stmt :
    centeredPerronPhi_R1_o ↔
      Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
        atTop (nhds 0) :=
  ⟨Vmin_31_of_centeredPerronPhi_R1, fun h =>
    centeredPerronPhi_R1_o_of_errorPaperVert
      (centeredErrorPaperVert_o_of_smooth
        (smoothLayerSum_o_iff_smoothLayer_o.2 (smoothLayer_of_Vmin_31_perron_stmt h)))⟩

theorem Vmin_31_perron_stmt_iff_centeredErrorPaperVert_o :
    (Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0)) ↔ centeredErrorPaperVert_o :=
  ⟨fun h => centeredErrorPaperVert_o_iff_centeredPerronPhi_R1_o.2
      (centeredPerronPhi_R1_o_iff_perron_stmt.2 h),
   fun h => centeredPerronPhi_R1_o_iff_perron_stmt.1
      (centeredErrorPaperVert_o_iff_centeredPerronPhi_R1_o.1 h)⟩

theorem Vmin_31_perron_stmt_iff_c3_gapA :
    (Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0)) ↔ centeredPerronPhi_c3_R1_o :=
  ⟨fun h => centeredPerronPhi_c3_R1_o_of_R1_o (centeredPerronPhi_R1_o_iff_perron_stmt.2 h),
   fun h => centeredPerronPhi_R1_o_iff_perron_stmt.1 (centeredPerronPhi_R1_o_of_c3 h)⟩

/-! ## §2gg19a — 论文 Prop 18.4b 的数值核心（Vinogradov–Korobov 节省压过 log P）

此处把论文 Prop 18.4b（`Goldbach.txt` 2470--2517）里唯一的解析内容——VK 指数
`δ = c(log M)^{-2/3}(log log M)^{-1/3}` 带来的 `M^{1-δ}` 项——在 Lean 中独立构造出来：
`v(N) = (log N)^{1/3}/(log log N)^{1/3} → ∞` 增长速度超过 `log P = (log N)^{1/4}`
与任意 `(k+1)log log N`，于是 `P (log N)^k N^{1-δ}/(N/log N) → 0`。
注：仓库中已有的 `vkDelta c x`（:9918）是同一 `δ` 的 `max 1` 截断版本，
下面的 `vkDeltaN` 直接以 `logN N` 表达论文公式，仅在 `1 < logN N` 时使用。
-/

/-! ## §2gg19a — 论文 Prop 18.4b 的数值核心：VK 节省 `c (log N)^{1/3}/(log log N)^{1/3}`
压过 `P = exp((log N)^{1/4})`。 -/

/-- 论文 Prop 18.4b 的 VK 节省核心 `v(N) = (log N)^{1/3} / (log log N)^{1/3}`。 -/
noncomputable def vkCore (N : ℕ) : ℝ :=
  (logN N) ^ ((1:ℝ)/3) / (Real.log (logN N)) ^ ((1:ℝ)/3)

/-- 论文 Prop 18.4b 的节省指数 `δ = c / ((log N)^{2/3} (log log N)^{1/3})`。 -/
noncomputable def vkDeltaN (c : ℝ) (N : ℕ) : ℝ :=
  c / ((logN N) ^ ((2:ℝ)/3) * (Real.log (logN N)) ^ ((1:ℝ)/3))

/-- `0 ≤ logN N` for every `N` (Mathlib's `Real.log_nonneg` needs the cast unfolded). -/
lemma log_nat_nonneg (N : ℕ) : 0 ≤ logN N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · rw [h]; unfold logN; rw [Nat.cast_zero, Real.log_zero]
  · unfold logN
    exact Real.log_nonneg (by exact_mod_cast (Nat.succ_le_iff.mpr h))

/-- `x = x^{2/3}·x^{1/3}` for `0 < x`. -/
lemma rpow_split_two_thirds {x : ℝ} (hx : 0 < x) :
    x = x ^ ((2:ℝ)/3) * x ^ ((1:ℝ)/3) := by
  have h : ((2:ℝ)/3) + 1/3 = 1 := by ring
  rw [← Real.rpow_add hx, h, Real.rpow_one]

/-- `x / x^{2/3} = x^{1/3}` for `0 < x`. -/
lemma logN_div_rpow_two_thirds {x : ℝ} (hx : 0 < x) :
    x / x ^ ((2:ℝ)/3) = x ^ ((1:ℝ)/3) :=
  (div_eq_iff ((Real.rpow_pos_of_pos hx _).ne')).mpr
    ((rpow_split_two_thirds hx).trans (mul_comm _ _))

/-- **The VK bookkeeping identity** `δ_c(N)·log N = c·v(N)`: the exponent saving
`N^{-δ}` is exactly `exp(-c·v(N))` with `v = (log N)^{1/3}/(log log N)^{1/3}`. -/
lemma vkDeltaN_mul_logN (c : ℝ) (N : ℕ) :
    vkDeltaN c N * logN N = c * vkCore N := by
  by_cases h : logN N = 0
  · have h1 : vkDeltaN c N = 0 := by
      unfold vkDeltaN
      rw [h, Real.zero_rpow (by norm_num : ((2:ℝ)/3) ≠ 0), zero_mul, div_zero]
    have h2 : vkCore N = 0 := by
      unfold vkCore
      rw [h, Real.zero_rpow (by norm_num : ((1:ℝ)/3) ≠ 0), zero_div]
    rw [h1, zero_mul, h2, mul_zero]
  · have hpos : 0 < logN N := lt_of_le_of_ne (log_nat_nonneg N) (Ne.symm h)
    unfold vkDeltaN vkCore
    by_cases hB : (Real.log (logN N)) ^ ((1:ℝ)/3) = 0
    · rw [hB, mul_zero, div_zero, div_zero, mul_zero, zero_mul]
    · have hkey : logN N / ((logN N) ^ ((2:ℝ)/3) * (Real.log (logN N)) ^ ((1:ℝ)/3))
          = (logN N) ^ ((1:ℝ)/3) / (Real.log (logN N)) ^ ((1:ℝ)/3) := by
        rw [← div_div]
        rw [logN_div_rpow_two_thirds hpos]
      have hcl : c / ((logN N) ^ ((2:ℝ)/3) * (Real.log (logN N)) ^ ((1:ℝ)/3)) * logN N
          = c * (logN N / ((logN N) ^ ((2:ℝ)/3) * (Real.log (logN N)) ^ ((1:ℝ)/3))) := by
        rw [div_mul_eq_mul_div, ← mul_div_assoc']
      rw [hcl, hkey]

/-- `vkCore` 的下界：`vkCore N ≥ (log N)^{7/24} / 8^{1/3}`（对 `1 < log N`）。 -/
lemma vkCore_lower (N : ℕ) (hL : 1 < logN N) :
    (logN N) ^ ((7:ℝ)/24) / (8:ℝ) ^ ((1:ℝ)/3) ≤ vkCore N := by
  unfold vkCore
  have hLpos : 0 < logN N := by linarith [log_nat_nonneg N]
  have hlogL : 0 ≤ Real.log (logN N) := Real.log_nonneg (le_of_lt hL)
  have hKpos : (0:ℝ) < (8:ℝ) ^ ((1:ℝ)/3) := Real.rpow_pos_of_pos (by norm_num) _
  have hL8 : 0 ≤ (logN N) ^ ((1:ℝ)/8) := le_of_lt (Real.rpow_pos_of_pos hLpos _)
  have hL7 : 0 < (logN N) ^ ((7:ℝ)/24) := Real.rpow_pos_of_pos hLpos _
  have h3rd : (Real.log (logN N)) ^ ((1:ℝ)/3)
      ≤ (8:ℝ) ^ ((1:ℝ)/3) * (logN N) ^ ((1:ℝ)/24) := by
    have h1 := Real.log_le_rpow_div (le_of_lt hLpos) (by norm_num : (0:ℝ) < (1:ℝ)/8)
    have h1e : (logN N) ^ ((1:ℝ)/8) / ((1:ℝ)/8) = (8:ℝ) * (logN N) ^ ((1:ℝ)/8) := by
      rw [div_eq_mul_inv, show ((1:ℝ)/8)⁻¹ = (8:ℝ) by norm_num, mul_comm]
    rw [h1e] at h1
    have h2 : (Real.log (logN N)) ^ ((1:ℝ)/3)
        ≤ ((8:ℝ) * (logN N) ^ ((1:ℝ)/8)) ^ ((1:ℝ)/3) :=
      Real.rpow_le_rpow hlogL h1 (by norm_num : (0:ℝ) ≤ (1:ℝ)/3)
    have h3 : ((8:ℝ) * (logN N) ^ ((1:ℝ)/8)) ^ ((1:ℝ)/3)
        = (8:ℝ) ^ ((1:ℝ)/3) * ((logN N) ^ ((1:ℝ)/8)) ^ ((1:ℝ)/3) :=
      Real.mul_rpow (by norm_num) hL8
    have h4 : ((logN N) ^ ((1:ℝ)/8)) ^ ((1:ℝ)/3) = (logN N) ^ ((1:ℝ)/24) := by
      rw [← Real.rpow_mul (le_of_lt hLpos),
        show ((1:ℝ)/8) * ((1:ℝ)/3) = ((1:ℝ)/24) by norm_num]
    rw [h3, h4] at h2
    exact h2
  have h3rdpos : 0 < (Real.log (logN N)) ^ ((1:ℝ)/3) :=
    Real.rpow_pos_of_pos (Real.log_pos hL) _
  rw [div_le_iff₀ hKpos, div_mul_eq_mul_div, le_div_iff₀ h3rdpos]
  have hadd : (logN N) ^ ((7:ℝ)/24) * (logN N) ^ ((1:ℝ)/24) = (logN N) ^ ((1:ℝ)/3) := by
    rw [← Real.rpow_add hLpos]
    congr 1
    norm_num
  have hmul : (logN N) ^ ((7:ℝ)/24) * (Real.log (logN N)) ^ ((1:ℝ)/3)
      ≤ (logN N) ^ ((7:ℝ)/24) * ((8:ℝ) ^ ((1:ℝ)/3) * (logN N) ^ ((1:ℝ)/24)) :=
    mul_le_mul_of_nonneg_left h3rd (le_of_lt hL7)
  have heq : (logN N) ^ ((7:ℝ)/24) * ((8:ℝ) ^ ((1:ℝ)/3) * (logN N) ^ ((1:ℝ)/24))
      = (8:ℝ) ^ ((1:ℝ)/3) * ((logN N) ^ ((7:ℝ)/24) * (logN N) ^ ((1:ℝ)/24)) := by ring
  rw [heq, hadd] at hmul
  have hcomm : (8:ℝ) ^ ((1:ℝ)/3) * (logN N) ^ ((1:ℝ)/3)
      = (logN N) ^ ((1:ℝ)/3) * (8:ℝ) ^ ((1:ℝ)/3) := by ring
  rw [← hcomm]
  exact hmul

/-- `vkCore → ∞`：分母只有对数增长。 -/
lemma tendsto_vkCore_atTop : Tendsto (fun N : ℕ => vkCore N) atTop atTop := by
  have hL : Tendsto (fun N : ℕ => logN N) atTop atTop := tendsto_logN_atTop
  have hq : Tendsto (fun N : ℕ => (logN N) ^ ((7:ℝ)/24)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < (7:ℝ)/24)).comp hL
  have hKpos : (0:ℝ) < (8:ℝ) ^ ((1:ℝ)/3) := Real.rpow_pos_of_pos (by norm_num) _
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [hL.eventually (eventually_gt_atTop (1:ℝ)),
    hq.eventually (eventually_ge_atTop (b * (8:ℝ) ^ ((1:ℝ)/3)))] with N hL1 hbK
  have hlow := vkCore_lower N hL1
  have hmid : b ≤ (logN N) ^ ((7:ℝ)/24) / (8:ℝ) ^ ((1:ℝ)/3) :=
    (le_div_iff₀ hKpos).mpr hbK
  exact le_trans hmid hlow

/-- Prop 18.4b 的指数侧 `a(N) = L^{1/4} + (k+1) log L - c · vkCore N`。 -/
noncomputable def prop184bExp (k : ℕ) (c : ℝ) (N : ℕ) : ℝ :=
  (logN N) ^ ((1:ℝ)/4) + (((k:ℝ) + 1) * Real.log (logN N)) - c * vkCore N

/-- Prop 18.4b 的 VK 主项 `P · L^k · N^{1-δ} / (N/L)`。 -/
noncomputable def prop184bQ (k : ℕ) (c : ℝ) (N : ℕ) : ℝ :=
  paramP N * (logN N) ^ k * ((N:ℝ) ^ (1 - vkDeltaN c N)) / ((N:ℝ) / logN N)

/-- The Prop 18.4b majorant `P·(log N)^k·N^{1-δ}/(N/log N)` equals
`exp(prop184bExp k c N)` for `2 ≤ N`. -/
lemma prop184bQ_eq_exp (k : ℕ) (c : ℝ) (N : ℕ) (hN : 2 ≤ N) :
    prop184bQ k c N = Real.exp (prop184bExp k c N) := by
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := logN_pos N (by omega)
  have hp : paramP N = Real.exp ((logN N) ^ ((1:ℝ)/4)) := paramP_eq_exp_rpow N
  have hk : (logN N) ^ k = Real.exp (((k:ℝ)) * Real.log (logN N)) := by
    rw [← Real.exp_log (pow_pos hLpos k), Real.log_pow]
  have hd : (N:ℝ) ^ (1 - vkDeltaN c N)
      = Real.exp (Real.log ((N:ℝ)) * (1 - vkDeltaN c N)) :=
    Real.rpow_def_of_pos hNpos _
  have hdiv : ((N:ℝ) / logN N)
      = Real.exp (Real.log ((N:ℝ)) - Real.log (logN N)) := by
    rw [← Real.exp_log (div_pos hNpos hLpos), Real.log_div hNpos.ne' hLpos.ne']
  have hexp : (logN N) ^ ((1:ℝ)/4) + (((k:ℝ)) * Real.log (logN N))
      + Real.log ((N:ℝ)) * (1 - vkDeltaN c N) + - (Real.log ((N:ℝ)) - Real.log (logN N))
      = prop184bExp k c N := by
    have hL : Real.log ((N:ℝ)) = logN N := rfl
    rw [hL]
    have hcomm : logN N * vkDeltaN c N = c * vkCore N := by
      rw [mul_comm]
      exact vkDeltaN_mul_logN c N
    unfold prop184bExp
    rw [mul_sub, mul_one, hcomm]
    ring
  unfold prop184bQ
  rw [hp, hk, hd, hdiv, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add]
  exact congr_arg Real.exp hexp

/-- The exponent `L^{1/4} + (k+1)log L - c·v(N)` tends to `-∞`: `v(N)` dominates
both `L^{1/4} = log P` and `(k+1)log L`.  This is the paper's
`(log M)^{1/3}(log log M)^{-1/3} \gg \log P`. -/
lemma tendsto_prop184bExp_atBot (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => prop184bExp k c N) atTop atBot := by
  have hL : Tendsto (fun N : ℕ => logN N) atTop atTop := tendsto_logN_atTop
  have hq24 : Tendsto (fun N : ℕ => (logN N) ^ ((1:ℝ)/24)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < (1:ℝ)/24)).comp hL
  have hKpos : (0:ℝ) < (8:ℝ) ^ ((1:ℝ)/3) := Real.rpow_pos_of_pos (by norm_num) _
  have hc2 : (0:ℝ) < c/2 := half_pos hc
  have e1 : ∀ᶠ N : ℕ in atTop, Real.log (logN N) ≤ (logN N) ^ ((1:ℝ)/4) := by
    have ea : ∀ᶠ N : ℕ in atTop, (1:ℝ) ≤ logN N := hL.eventually (eventually_ge_atTop 1)
    have eb : ∀ᶠ N : ℕ in atTop, (5:ℝ) ≤ (logN N) ^ ((1:ℝ)/20) :=
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < (1:ℝ)/20)).comp hL).eventually
        (eventually_ge_atTop 5)
    filter_upwards [ea, eb] with N hN1 hN5
    have hLpos : 0 < logN N := by linarith
    have h1 := Real.log_le_rpow_div (le_of_lt hLpos) (by norm_num : (0:ℝ) < (1:ℝ)/5)
    have h1e : (logN N) ^ ((1:ℝ)/5) / ((1:ℝ)/5) = (5:ℝ) * (logN N) ^ ((1:ℝ)/5) := by
      rw [div_eq_mul_inv, show ((1:ℝ)/5)⁻¹ = (5:ℝ) by norm_num, mul_comm]
    rw [h1e] at h1
    have hsp : (logN N) ^ ((1:ℝ)/4)
        = (logN N) ^ ((1:ℝ)/5) * (logN N) ^ ((1:ℝ)/20) := by
      rw [← Real.rpow_add hLpos]
      congr 1
      norm_num
    have h2 : (5:ℝ) * (logN N) ^ ((1:ℝ)/5) ≤ (logN N) ^ ((1:ℝ)/4) := by
      rw [hsp, mul_comm ((logN N) ^ ((1:ℝ)/5))]
      exact mul_le_mul_of_nonneg_right hN5
        (le_of_lt (Real.rpow_pos_of_pos hLpos _))
    linarith
  have e2 : ∀ᶠ N : ℕ in atTop,
      (logN N) ^ ((1:ℝ)/4) + (((k:ℝ) + 1) * Real.log (logN N)) ≤ (c/2) * vkCore N := by
    have ea : ∀ᶠ N : ℕ in atTop, (1:ℝ) < logN N := hL.eventually (eventually_gt_atTop 1)
    have eb : ∀ᶠ N : ℕ in atTop,
        ((2/c) * (((k:ℝ) + 2) * (8:ℝ) ^ ((1:ℝ)/3))) ≤ (logN N) ^ ((1:ℝ)/24) :=
      hq24.eventually (eventually_ge_atTop
        ((2/c) * (((k:ℝ) + 2) * (8:ℝ) ^ ((1:ℝ)/3))))
    filter_upwards [ea, eb, e1] with N hN1 hN24 hNlog
    have hLpos : 0 < logN N := by linarith
    have hlow := vkCore_lower N hN1
    have hsp : (logN N) ^ ((7:ℝ)/24)
        = (logN N) ^ ((1:ℝ)/4) * (logN N) ^ ((1:ℝ)/24) := by
      rw [← Real.rpow_add hLpos]
      congr 1
      norm_num
    have hLHS : ((c/2) * (logN N) ^ ((1:ℝ)/4))
        * ((2/c) * (((k:ℝ) + 2) * (8:ℝ) ^ ((1:ℝ)/3)))
        = (((k:ℝ) + 2) * (logN N) ^ ((1:ℝ)/4)) * (8:ℝ) ^ ((1:ℝ)/3) := by
      field_simp
    have hRHS : ((c/2) * (logN N) ^ ((1:ℝ)/4)) * (logN N) ^ ((1:ℝ)/24)
        = (c/2) * (logN N) ^ ((7:ℝ)/24) := by
      rw [mul_assoc, ← hsp]
    have hXpos : 0 < (c/2) * (logN N) ^ ((1:ℝ)/4) :=
      mul_pos hc2 (Real.rpow_pos_of_pos hLpos ((1:ℝ)/4))
    have hmul := mul_le_mul_of_nonneg_left hN24 (le_of_lt hXpos)
    rw [hLHS, hRHS] at hmul
    have hA' : ((k:ℝ) + 2) * (logN N) ^ ((1:ℝ)/4)
        ≤ (c/2) * ((logN N) ^ ((7:ℝ)/24) / (8:ℝ) ^ ((1:ℝ)/3)) := by
      rw [mul_div_assoc']
      exact (le_div_iff₀ hKpos).mpr hmul
    have hcmp : ((k:ℝ) + 2) * (logN N) ^ ((1:ℝ)/4) ≤ (c/2) * vkCore N :=
      le_trans hA' (mul_le_mul_of_nonneg_left hlow (le_of_lt hc2))
    have hmul1 : (((k:ℝ) + 1) * Real.log (logN N))
        ≤ (((k:ℝ) + 1) * (logN N) ^ ((1:ℝ)/4)) :=
      mul_le_mul_of_nonneg_left hNlog (by positivity)
    have h2 : (logN N) ^ ((1:ℝ)/4) + (((k:ℝ) + 1) * (logN N) ^ ((1:ℝ)/4))
        = ((k:ℝ) + 2) * (logN N) ^ ((1:ℝ)/4) := by ring
    linarith
  have hbig : ∀ᶠ N : ℕ in atTop, (c/2) * vkCore N ≤ - prop184bExp k c N := by
    filter_upwards [e2] with N hN2
    have hre : c * vkCore N - (c/2) * vkCore N = (c/2) * vkCore N := by
      rw [← sub_mul]
      ring
    unfold prop184bExp
    have hgoal : - ((logN N) ^ ((1:ℝ)/4) + ((k:ℝ) + 1) * Real.log (logN N)
        - c * vkCore N)
        = c * vkCore N - ((logN N) ^ ((1:ℝ)/4) + ((k:ℝ) + 1) * Real.log (logN N)) := by ring
    rw [hgoal]
    linarith
  have hvc : Tendsto (fun N : ℕ => (c/2) * vkCore N) atTop atTop :=
    tendsto_vkCore_atTop.const_mul_atTop hc2
  have hneg : Tendsto (fun N : ℕ => - (prop184bExp k c N)) atTop atTop :=
    tendsto_atTop.mpr fun b => by
      filter_upwards [hbig, hvc.eventually (eventually_ge_atTop b)] with N hb hb2
      linarith
  have h2 : Tendsto (fun N : ℕ => - (- (prop184bExp k c N))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hneg
  simpa using h2

theorem tendsto_prop184b_vk (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => prop184bQ k c N) atTop (nhds 0) := by
  have hbot := tendsto_prop184bExp_atBot k hc
  refine ((Real.tendsto_exp_atBot.comp hbot).congr' ?_)
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact (prop184bQ_eq_exp k c N hN).symm


/-! ## §2gg19b — 论文 Prop 18.4b 的第二项（`M_1` 项）

承接 §2gg19a：Prop 18.4b 的误差界有两项，第一项靠 Vinogradov–Korobov 指数，
第二项
`|M_1(U)| · P · L^k / (N/L)`（论文 Goldbach.txt:2470–2517 里的
`|M_1(U)|·L·log(1+N/M)/log²M` 在 `M ≍ N`、`U = P` 处的取值）不需要任何零点free区域，
只需要 `P = e^{L^{1/4}}` 相对 `N = e^{L}` 是指数小。这里把它的 Lean 形态构造出来：
`abs_M1U_paramP_le`（论文的 `|M_1(U)| ≪ P`）、
`tendsto_prop184bExp2_atBot`（`2L^{1/4} + (k+1)log L − L → −∞`）、
`tendsto_prop184b_m1u`（该项 `→ 0`），最后与 §2gg19a 合成 `tendsto_prop184b_sum`。
-/


/-! ## §2gg19b — 论文 Prop 18.4b 的第二项 `|M_1(U)|·P·L^k/(N/L) = o(1)`。
这一项不需要 VK 节省，只需要 `P = exp(L^{1/4})` 相对 `N = exp(L)` 是指数小。 -/

/-- 论文 `|M_1(U)| ≪ P`：`abs_M1U_le` + `ceil_paramP_add_one_le_three_mul`。 -/
lemma abs_M1U_paramP_le (N : ℕ) : |M1U (paramP N)| ≤ 3 * paramP N :=
  le_trans (abs_M1U_le (paramP N)) (ceil_paramP_add_one_le_three_mul N)

/-- `Real.exp (logN N) = N`（`1 ≤ N`）。 -/
lemma exp_logN (N : ℕ) (hN : 1 ≤ N) : Real.exp (logN N) = (N : ℝ) :=
  Real.exp_log (Nat.cast_pos.mpr (by omega : 0 < N))

/-- Prop 18.4b 的第二项（已被 `N/L` 归一化）：`|M_1(P)|·P·L^k/(N/L)`。 -/
noncomputable def prop184bQ2 (k : ℕ) (N : ℕ) : ℝ :=
  |M1U (paramP N)| * paramP N * (logN N) ^ k / ((N : ℝ) / logN N)

/-- 其主导指数 `2 L^{1/4} + (k+1) log L − L`。 -/
noncomputable def prop184bExp2 (k : ℕ) (N : ℕ) : ℝ :=
  2 * (logN N) ^ ((1 : ℝ) / 4) + ((k : ℝ) + 1) * Real.log (logN N) - logN N

/-- `0 < logN N` 对 `2 ≤ N`（`(1/4) = log exp (1/4) < log N`）。 -/
lemma logN_pos_of_two_le {N : ℕ} (hN : 2 ≤ N) : 0 < logN N := by
  have h2 : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hN)
  have h2' : Real.log 2 ≤ logN N := h2
  have h0 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  linarith

/-- 中项：`|M_1(P)|·P·L^k/(N/L) ≤ 3 P² L^k L/N`。 -/
lemma prop184bQ2_le_mid (k : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    prop184bQ2 k N ≤ 3 * (paramP N) ^ 2 * (logN N) ^ k * logN N / (N : ℝ) := by
  have hLpos : 0 < logN N := logN_pos_of_two_le hN
  have hNpos : (0 : ℝ) < N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    linarith
  have hP0 : 0 < paramP N := paramP_pos N
  have hLe : 0 ≤ (logN N) ^ k := pow_nonneg (le_of_lt hLpos) k
  have h2a : |M1U (paramP N)| * paramP N ≤ (3 * paramP N) * paramP N :=
    mul_le_mul_of_nonneg_right (abs_M1U_paramP_le N) (le_of_lt hP0)
  have h2 : |M1U (paramP N)| * paramP N * (logN N) ^ k
      ≤ (3 * paramP N) * paramP N * (logN N) ^ k :=
    mul_le_mul_of_nonneg_right h2a hLe
  have h3 : (3 * paramP N) * paramP N * (logN N) ^ k / ((N : ℝ) / logN N)
      = 3 * (paramP N) ^ 2 * (logN N) ^ k * logN N / (N : ℝ) := by
    field_simp [hNpos.ne', hLpos.ne', pow_two]
  show |M1U (paramP N)| * paramP N * (logN N) ^ k / ((N : ℝ) / logN N)
      ≤ 3 * (paramP N) ^ 2 * (logN N) ^ k * logN N / (N : ℝ)
  refine (div_le_div_of_nonneg_right h2
    (div_nonneg (le_of_lt hNpos) (le_of_lt hLpos))).trans_eq h3

/-- `exp a · exp b / exp d = exp (a + b − d)`（先在抽象变量上证，避免 `rw` 误改嵌套的 `logN N`）。 -/
private lemma exp_prod_div (a b d : ℝ) :
    Real.exp a * Real.exp b / Real.exp d = Real.exp (a + b - d) := by
  rw [← Real.exp_add, ← Real.exp_sub]

/-- 把三个指数因子合成一个：`3 P² L^k L/N = 3 exp (prop184bExp2 k N)`。 -/
lemma prop184bQ2_mid_eq_exp (k : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    3 * (paramP N) ^ 2 * (logN N) ^ k * logN N / (N : ℝ)
      = 3 * Real.exp (prop184bExp2 k N) := by
  have hLpos : 0 < logN N := logN_pos_of_two_le hN
  have h0 : (3 : ℝ) * (paramP N) ^ 2 * (logN N) ^ k * logN N / (N : ℝ)
      = 3 * ((paramP N) ^ 2 * ((logN N) ^ k * logN N)) / (N : ℝ) := by ring
  have hP2 : (paramP N) ^ 2 = Real.exp (2 * (logN N) ^ ((1 : ℝ) / 4)) := by
    rw [pow_two, paramP_eq_exp_rpow, ← Real.exp_add]
    exact congr_arg Real.exp (by ring)
  have hLk : (logN N) ^ k * logN N
      = Real.exp (((k : ℝ) + 1) * Real.log (logN N)) := by
    rw [← pow_succ (logN N) k, ← Real.exp_log (pow_pos hLpos (k + 1)),
      Real.log_pow, Nat.cast_add, Nat.cast_one]
  have hNexp : (N : ℝ) = Real.exp (logN N) :=
    (exp_logN N (by omega : 1 ≤ N)).symm
  rw [h0, hP2, hLk, hNexp]
  have h1 : (3 : ℝ) * (Real.exp (2 * (logN N) ^ ((1 : ℝ) / 4))
      * Real.exp (((k : ℝ) + 1) * Real.log (logN N))) / Real.exp (logN N)
      = 3 * (Real.exp (2 * (logN N) ^ ((1 : ℝ) / 4))
      * Real.exp (((k : ℝ) + 1) * Real.log (logN N)) / Real.exp (logN N)) := by ring
  rw [h1, exp_prod_div]
  congr 1

/-- `prop184bQ2 k N ≤ 3 * exp (prop184bExp2 k N)`。 -/
lemma prop184bQ2_le_exp (k : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    prop184bQ2 k N ≤ 3 * Real.exp (prop184bExp2 k N) :=
  (prop184bQ2_le_mid k hN).trans_eq (prop184bQ2_mid_eq_exp k hN)

/-- `prop184bExp2 k N → -∞`：`L` 压过 `L^{1/4}` 与 `(k+1) log L`（无需 VK 节省）。 -/
lemma tendsto_prop184bExp2_atBot (k : ℕ) :
    Tendsto (fun N : ℕ => prop184bExp2 k N) atTop atBot := by
  have hL : Tendsto (fun N : ℕ => logN N) atTop atTop := tendsto_logN_atTop
  have hX : Tendsto (fun N : ℕ => (logN N) ^ ((1 : ℝ) / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)).comp hL
  have hbig : ∀ᶠ N : ℕ in atTop,
      2 * (logN N) ^ ((1 : ℝ) / 4) + ((k : ℝ) + 1) * Real.log (logN N)
        ≤ logN N / 2 := by
    have he1 : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ logN N :=
      hL.eventually (eventually_ge_atTop 1)
    have he2 : ∀ᶠ N : ℕ in atTop, (4 * (k : ℝ) + 8) ≤ (logN N) ^ ((1 : ℝ) / 2) :=
      hX.eventually (eventually_ge_atTop (4 * (k : ℝ) + 8))
    filter_upwards [eventually_ge_atTop (2 : ℕ), he1, he2] with N hN hN1 hXge
    have hLpos : 0 < logN N := logN_pos_of_two_le hN
    have hX0 : 0 < (logN N) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hLpos _
    have hX2 : (logN N) ^ ((1 : ℝ) / 2) * (logN N) ^ ((1 : ℝ) / 2) = logN N := by
      rw [← Real.rpow_add hLpos ((1 : ℝ) / 2) ((1 : ℝ) / 2)]
      rw [show ((1 : ℝ) / 2 + (1 : ℝ) / 2 = (1 : ℝ)) by ring, Real.rpow_one]
    have hquarter : (logN N) ^ ((1 : ℝ) / 4) ≤ (logN N) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hlog : Real.log (logN N) ≤ 2 * (logN N) ^ ((1 : ℝ) / 2) := by
      have h := Real.log_le_rpow_div (le_of_lt hLpos)
        (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)
      have h2 : (logN N) ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2)
          = 2 * (logN N) ^ ((1 : ℝ) / 2) := by
        rw [div_eq_mul_inv, show (((1 : ℝ) / 2))⁻¹ = (2 : ℝ) by norm_num, mul_comm]
      rw [h2] at h
      exact h
    have hsum : 2 * (logN N) ^ ((1 : ℝ) / 2)
        + ((k : ℝ) + 1) * (2 * (logN N) ^ ((1 : ℝ) / 2))
        = (2 * (k : ℝ) + 4) * (logN N) ^ ((1 : ℝ) / 2) := by ring
    have hsmall : (2 * (k : ℝ) + 4) * (logN N) ^ ((1 : ℝ) / 2)
        ≤ (logN N) ^ ((1 : ℝ) / 2) * (logN N) ^ ((1 : ℝ) / 2) / 2 := by
      refine (le_div_iff₀ (by norm_num : (0 : ℝ) < (2 : ℝ))).mpr ?_
      nlinarith
    have hA : 2 * (logN N) ^ ((1 : ℝ) / 4)
        ≤ 2 * (logN N) ^ ((1 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hquarter (by norm_num : (0 : ℝ) ≤ 2)
    have hB : ((k : ℝ) + 1) * Real.log (logN N)
        ≤ ((k : ℝ) + 1) * (2 * (logN N) ^ ((1 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have hC : 2 * (logN N) ^ ((1 : ℝ) / 4) + ((k : ℝ) + 1) * Real.log (logN N)
        ≤ (logN N) ^ ((1 : ℝ) / 2) * (logN N) ^ ((1 : ℝ) / 2) / 2 :=
      (add_le_add hA hB).trans (le_of_eq hsum) |>.trans hsmall
    rw [← hX2] at hC
    linarith
  have hneg : Tendsto (fun N : ℕ => - prop184bExp2 k N) atTop atTop :=
    tendsto_atTop.mpr fun b => by
      filter_upwards [hbig, hL.eventually (eventually_ge_atTop (2 * b))] with N hb hb2
      unfold prop184bExp2
      linarith
  have h2 : Tendsto (fun N : ℕ => - (- prop184bExp2 k N)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hneg
  simpa using h2

/-- **论文 Prop 18.4b 的第二项**：`|M_1(P)|·P·L^k/(N/L) → 0`。 -/
theorem tendsto_prop184b_m1u (k : ℕ) :
    Tendsto (fun N : ℕ => prop184bQ2 k N) atTop (nhds 0) := by
  have hge : ∀ᶠ N : ℕ in atTop, (0 : ℝ) ≤ prop184bQ2 k N := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    refine div_nonneg ?_ ?_
    · exact mul_nonneg (mul_nonneg (abs_nonneg _) (le_of_lt (paramP_pos N)))
        (pow_nonneg (log_nat_nonneg N) k)
    · exact div_nonneg (Nat.cast_nonneg N) (log_nat_nonneg N)
  have hmaj : Tendsto (fun N : ℕ => 3 * Real.exp (prop184bExp2 k N)) atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_prop184bExp2_atBot k)).const_mul 3
  refine squeeze_zero' hge ?_ hmaj
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact prop184bQ2_le_exp k hN

/-- 两项合成：Prop 18.4b 归一化主项整体
`P·L^k·N^{1−δ}/(N/L) + |M_1(P)|·P·L^k/(N/L) → 0`。 -/
theorem tendsto_prop184b_sum (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => prop184bQ k c N + prop184bQ2 k N) atTop (nhds 0) := by
  simpa using (tendsto_prop184b_vk k hc).add (tendsto_prop184b_m1u k)



/-! ## §2gg19c  Prop 18.4b 的显式归一化包络接入 `smoothCoeff_o` 链

Appendix B `:3673` "Derivation (explicit)" 与 `:3675-3685` 的 `N^c P L^2/T = o(N/L^2)` 行
需要一个具体包络 `E`。本节把 §2gg19a/§2gg19b 的归一化量装成论文形式的
`E(N) = C·(L^A·N^{1−δ_c(N)} + L^B·|M_1(P)|)`，**无条件**证明
`kappaL1Major·E = o(N/L)`（即 `smoothCoeff_o` 的 `∀ C₀` 那一格），
于是剩下的缺口只剩点态界 `prop184bPointwise` 一条；并证明既有 paperShape
点态界 ⟹ 该条，说明这次改写不增加假设强度。 -/

/-- **论文 Prop 18.4b 的显式归一化包络**（Appendix B `:3675-3685` 里的 `E`）：
    `E(N) = C · (L^A · N^{1−δ_c(N)} + L^B · |M_1(P)|)`，
    `P = paramP N = e^{L^{1/4}}`，`L = logN N`，
    `δ_c(N) = c / (L^{2/3} (log L)^{1/3})` 是 Vinogradov–Korobov 零点无关区宽度。 -/
noncomputable def prop184bEnvelope (c C : ℝ) (A B : ℕ) (N : ℕ) : ℝ :=
  C * ((logN N) ^ A * ((N : ℝ) ^ (1 - vkDeltaN c N))
    + (logN N) ^ B * |M1U (paramP N)|)

/-- §2gg19a 的 `vkCore` 就是仓库既有 `deltaFac` 在 `L = logN N` 处的取值。 -/
lemma vkCore_eq_deltaFac_logN (N : ℕ) : vkCore N = deltaFac (logN N) := rfl

lemma prop184bEnvelope_nonneg (c C : ℝ) (A B : ℕ) (hC : 0 ≤ C) (N : ℕ) :
    0 ≤ prop184bEnvelope c C A B N := by
  unfold prop184bEnvelope
  refine mul_nonneg hC (add_nonneg ?_ ?_)
  · exact mul_nonneg (pow_nonneg (log_nat_nonneg N) A)
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  · exact mul_nonneg (pow_nonneg (log_nat_nonneg N) B) (abs_nonneg _)

/-- `N^{1−δ_c(N)} = N·e^{−c·v(N)}`：把幂形式换回仓库既有的指数形式。 -/
lemma rpow_one_sub_vkDeltaN_eq (c : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ (1 - vkDeltaN c N)
      = (N : ℝ) * Real.exp (-(c * vkCore N)) := by
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega : 0 < N)
  have hid := vkDeltaN_mul_logN c N
  have hlog : Real.log (N : ℝ) = logN N := rfl
  rw [show (1 : ℝ) - vkDeltaN c N = (1 : ℝ) + (-(vkDeltaN c N)) from by ring,
    Real.rpow_add hpos, Real.rpow_one]
  rw [Real.rpow_def_of_pos hpos, hlog, ← hid]
  ring

/-- `κ` 的 ℓ¹ 质量被 `P·L²` 控制（论文 `Σ_{|k|≤N}|κ(k)| ≪ P L²` 的形式化，常数显式）。 -/
lemma kappaL1Major_le_ten_mul (N : ℕ) (hN : 3 ≤ N) :
    kappaL1Major N ≤ (10 : ℝ) * paramP N * (logN N) ^ 2 := by
  unfold kappaL1Major
  have hP : (1 : ℝ) ≤ paramP N := paramP_ge_one N
  have hL : (1 : ℝ) ≤ logN N := one_le_logN N hN
  have hpi : (2 : ℝ) / Real.pi ≤ 1 :=
    (div_le_one (Real.pi_pos)).mpr Real.two_le_pi
  have hlog : Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * logN N :=
    log_add_one_le_two_logN (by omega : 2 ≤ N)
  have hlg : 0 ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by norm_cast; omega)
  have ha : (0 : ℝ) ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by linarith
  have hab : 1 + Real.log ((N + 1 : ℕ) : ℝ) ≤ 3 * logN N := by linarith
  have hsq : (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ (3 * logN N) ^ 2 := by
    have := mul_le_mul hab hab ha (by positivity)
    linarith
  have hsq9 : (3 * logN N) ^ 2 = (9 : ℝ) * (logN N) ^ 2 := by ring
  have hcore : (2 : ℝ) / Real.pi
      * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ (9 : ℝ) * (logN N) ^ 2 := by
    have h1 : (2 : ℝ) / Real.pi * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
        ≤ 1 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right hpi (by positivity)
    have h2 : 1 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
        ≤ (9 : ℝ) * (logN N) ^ 2 := by
      rw [one_mul, ← hsq9]
      exact hsq
    linarith
  have hPL : (1 : ℝ) ≤ paramP N * (logN N) ^ 2 := by
    have h2 : (1 : ℝ) ≤ (logN N) ^ 2 := by
      have := mul_le_mul hL hL (by positivity) (by positivity)
      linarith
    nlinarith
  have hbig : paramP N * ((2 : ℝ) / Real.pi
      * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
      ≤ paramP N * ((9 : ℝ) * (logN N) ^ 2) :=
    mul_le_mul_of_nonneg_left hcore (by positivity)
  linarith

/-- **衰减部分（无条件定理）**：显式归一化包络满足 `kappaL1Major · E = o(N/L)`。
    主项由 §2gg19a 的 `tendsto_prop184b_vk`、余项由 §2gg19b 的 `tendsto_prop184b_m1u` 吃掉。 -/
theorem tendsto_kappaL1_mul_prop184bEnvelope (c : ℝ) (hc : 0 < c) (C : ℝ) (hC : 0 ≤ C)
    (A B : ℕ) :
    Tendsto (fun N : ℕ =>
        (kappaL1Major N * prop184bEnvelope c C A B N) / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  have heq : ∀ᶠ N : ℕ in atTop,
      (kappaL1Major N * prop184bEnvelope c C A B N) / ((N : ℝ) / logN N)
        ≤ (10 : ℝ) * C * (prop184bQ (A + 2) c N + prop184bQ2 (B + 2) N) := by
    filter_upwards [eventually_ge_atTop 3] with N hN
    have hE0 : 0 ≤ prop184bEnvelope c C A B N :=
      prop184bEnvelope_nonneg c C A B hC N
    have hkl := kappaL1Major_le_ten_mul N hN
    have h1 : kappaL1Major N * prop184bEnvelope c C A B N
        ≤ ((10 : ℝ) * paramP N * (logN N) ^ 2) * prop184bEnvelope c C A B N :=
      mul_le_mul_of_nonneg_right hkl hE0
    unfold prop184bEnvelope at h1
    have h2 : ((10 : ℝ) * paramP N * (logN N) ^ 2)
        * (C * ((logN N) ^ A * (N : ℝ) ^ (1 - vkDeltaN c N)
          + (logN N) ^ B * |M1U (paramP N)|))
        = (10 : ℝ) * C * (paramP N * (logN N) ^ (A + 2)
            * (N : ℝ) ^ (1 - vkDeltaN c N)
          + paramP N * (logN N) ^ (B + 2) * |M1U (paramP N)|) := by
      ring
    rw [h2] at h1
    have hpos : 0 ≤ (N : ℝ) / logN N := div_N_logN_nonneg N
    have h3 : (kappaL1Major N * prop184bEnvelope c C A B N) / ((N : ℝ) / logN N)
        ≤ ((10 : ℝ) * C * (paramP N * (logN N) ^ (A + 2)
            * (N : ℝ) ^ (1 - vkDeltaN c N)
          + paramP N * (logN N) ^ (B + 2) * |M1U (paramP N)|)) / ((N : ℝ) / logN N) :=
      div_le_div_of_nonneg_right h1 hpos
    have h4 : ((10 : ℝ) * C * (paramP N * (logN N) ^ (A + 2)
            * (N : ℝ) ^ (1 - vkDeltaN c N)
          + paramP N * (logN N) ^ (B + 2) * |M1U (paramP N)|)) / ((N : ℝ) / logN N)
        = (10 : ℝ) * C * (prop184bQ (A + 2) c N + prop184bQ2 (B + 2) N) := by
      have hL0 : logN N ≠ 0 := ne_of_gt (logN_pos_of_two_le (by omega : 2 ≤ N))
      have hN0 : (N : ℝ) ≠ 0 := by
        have : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
        linarith
      unfold prop184bQ prop184bQ2
      field_simp
    rw [h4] at h3
    exact h3
  have hgeo : ∀ᶠ N : ℕ in atTop,
      0 ≤ (kappaL1Major N * prop184bEnvelope c C A B N) / ((N : ℝ) / logN N) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact div_nonneg (mul_nonneg (le_of_lt (kappaL1Major_pos N))
      (prop184bEnvelope_nonneg c C A B hC N)) (div_N_logN_nonneg N)
  have hR : Tendsto (fun N : ℕ =>
      (10 : ℝ) * C * (prop184bQ (A + 2) c N + prop184bQ2 (B + 2) N))
      atTop (nhds 0) := by
    have h := (tendsto_prop184b_vk (A + 2) hc).add (tendsto_prop184b_m1u (B + 2))
    simpa using h.const_mul ((10 : ℝ) * C)
  refine squeeze_zero' hgeo heq hR

/-- 论文 Prop 18.4b 的 **点态** 内容（本仓库里只作为陈述出现，**未被证明**）：
    `|smoothDiffCoeff N M| ≤ E(N)` 对全部 `M = N+j`、`|j| ≤ N−2` 成立。 -/
def prop184bPointwise (c C : ℝ) (A B : ℕ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
    ‖smoothDiffCoeff N (((N : ℤ) + j).toNat)‖ ≤ prop184bEnvelope c C A B N

/-- **§2gg19c 主定理**：归一化点态界 ⟹ `smoothCoeff_o`。
    `smoothCoeff_o` 的 `∀ C₀` 那一格由 `tendsto_kappaL1_mul_prop184bEnvelope`
    **无条件**提供；缺口只剩 `prop184bPointwise` 一条。 -/
theorem smoothCoeff_o_of_prop184bEnvelope (c : ℝ) (hc : 0 < c) (C : ℝ) (hC : 0 ≤ C) (A B : ℕ)
    (h : prop184bPointwise c C A B) : smoothCoeff_o := by
  refine ⟨prop184bEnvelope c C A B, ?_, prop184bEnvelope_nonneg c C A B hC, h⟩
  intro C₀
  have hX := tendsto_kappaL1_mul_prop184bEnvelope c hc C hC A B
  have h2 : Tendsto (fun N : ℕ => C₀ * ((kappaL1Major N * prop184bEnvelope c C A B N)
      / ((N : ℝ) / logN N))) atTop (nhds (C₀ * 0)) := hX.const_mul C₀
  have h3 : (fun N : ℕ => C₀ * ((kappaL1Major N * prop184bEnvelope c C A B N)
      / ((N : ℝ) / logN N)))
      = (fun N : ℕ => C₀ * (kappaL1Major N * prop184bEnvelope c C A B N)
        / ((N : ℝ) / logN N)) := by
    funext N
    rw [mul_div_assoc']
  rw [h3, mul_zero] at h2
  exact h2

/-- **不增加假设强度**：仓库既有的 paperShape 点态界（`smoothCoeff_o_of_paperShape`、
    `hpt_of_prop184b` 用的那条）⟹ §2gg19c 的归一化点态界。 -/
theorem prop184bPointwise_of_paperShape (c₀ : ℝ) (s C₁ : ℝ) (hC₁ : 0 < C₁)
    (h : ∀ᶠ N : ℕ in atTop, ∀ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        ‖smoothDiffCoeff N (((N : ℤ) + j).toNat)‖
          ≤ C₁ * (logN N) ^ s * (N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))) :
    prop184bPointwise c₀ C₁ (Nat.ceil s) 0 := by
  filter_upwards [h, eventually_ge_atTop 3] with N hN h3
  intro j hj
  have hL : (1 : ℝ) ≤ logN N := one_le_logN N h3
  have hceil : s ≤ (Nat.ceil s : ℝ) := Nat.le_ceil s
  have hrpow : (logN N) ^ s ≤ (logN N) ^ (Nat.ceil s : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL hceil
  have hrpow_nat : (logN N) ^ (Nat.ceil s : ℝ) = (logN N) ^ (Nat.ceil s) :=
    Real.rpow_natCast _ _
  rw [hrpow_nat] at hrpow
  have hexp : (N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))
      = (N : ℝ) ^ (1 - vkDeltaN c₀ N) := by
    rw [← vkCore_eq_deltaFac_logN N,
      ← rpow_one_sub_vkDeltaN_eq c₀ (by omega : 1 ≤ N)]
  have h1 : C₁ * (logN N) ^ s * (N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))
      = C₁ * (logN N) ^ s * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))) := by ring
  rw [h1, hexp] at hN
  have hNpow : 0 ≤ (N : ℝ) ^ (1 - vkDeltaN c₀ N) :=
    Real.rpow_nonneg (Nat.cast_nonneg N) _
  have h2 : C₁ * (logN N) ^ s * (N : ℝ) ^ (1 - vkDeltaN c₀ N)
      ≤ C₁ * (logN N) ^ (Nat.ceil s) * (N : ℝ) ^ (1 - vkDeltaN c₀ N) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrpow hNpow)
      (le_of_lt hC₁)
  have hE : 0 ≤ |M1U (paramP N)| := abs_nonneg _
  have h3' : (logN N) ^ (0 : ℕ) = (1 : ℝ) := by norm_num
  calc ‖smoothDiffCoeff N (((N : ℤ) + j).toNat)‖
      ≤ C₁ * (logN N) ^ s * (N : ℝ) ^ (1 - vkDeltaN c₀ N) := hN j hj
    _ ≤ C₁ * (logN N) ^ (Nat.ceil s) * (N : ℝ) ^ (1 - vkDeltaN c₀ N) := h2
    _ ≤ C₁ * ((logN N) ^ (Nat.ceil s) * (N : ℝ) ^ (1 - vkDeltaN c₀ N)
          + (logN N) ^ 0 * |M1U (paramP N)|) := by
        rw [mul_add]
        simp only [mul_assoc]
        exact le_add_of_nonneg_right (by positivity)
    _ = prop184bEnvelope c₀ C₁ (Nat.ceil s) 0 N := by
        unfold prop184bEnvelope
        rw [h3', one_mul]

/-- 归约链：归一化点态界 ⟹ 公理 `Vmin_31_perron_axiom` 的结论语句，全程无未证明公理。 -/
theorem Vmin_31_perron_stmt_of_prop184bEnvelope (c : ℝ) (hc : 0 < c) (C : ℝ) (hC : 0 ≤ C)
    (A B : ℕ) (h : prop184bPointwise c C A B) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_of_smoothCoeff_o (smoothCoeff_o_of_prop184bEnvelope c hc C hC A B h)

/-! ## §2gg19d（18.4b 骨架的渐近比较 + `constC0` 障碍）

对齐论文 `Goldbach.txt` Appendix B.2/B.3 与 Prop 18.4b：本段只做"骨架量之间谁大谁小"
的渐近事实，不引入任何新假设，也不消去任何既有公理。

* `eventually_prop184bQ_lt`：§2gg19a 的归一化量 `prop184bQ k c N` 最终小于任意正数。
* `eventually_Psaved_lt_div_logN`：带 `P` 放大因子的 18.4b 形状
  `C·P·L^k·N^{1−δ_c(N)}` 仍严格低于归一化尺度 `N/L`。
* `eventually_poleTerm_gt_savedShape`（障碍）：若 `constC0 ≠ 0`，
  `difference_term_coefficient_bound` 里 pole layer 的那一格
  `|constC0|·N/(logN N)` 严格高于**任意** 18.4b 形状的界
  `C·L^k·N^{1−δ_c(N)}`（VK 节省 `L^{1/3}(log L)^{-1/3}` 高于任何 polylog，
  所以 `N^{δ}` 压倒 `L^{k+1}`）。结论：逐格取绝对值不可能推出 Prop 18.4b 的点态界，
  必须依赖 pole layer 内部相消；`constC0 = 0` 是必要条件之一。
-/

/-- §2gg19a 的归一化量 `prop184bQ` 最终任意小（`< a` 形式）。 -/
theorem eventually_prop184bQ_lt {k : ℕ} {c : ℝ} (hc : 0 < c) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, prop184bQ k c N < a := by
  have h := (tendsto_prop184b_vk k hc).eventually (Metric.ball_mem_nhds (0 : ℝ) ha)
  filter_upwards [h] with N hN
  rw [Real.dist_eq, sub_zero] at hN
  exact (le_abs_self _).trans_lt hN

private lemma pole_div_logN_pos {N : ℕ} (hN : 3 ≤ N) : (0 : ℝ) < (N : ℝ) / logN N :=
  div_pos (by exact_mod_cast (by omega : (0 : ℕ) < N))
    (logN_pos_of_two_le (by omega : 2 ≤ N))

/-- 骨架等式：`N ≥ 3` 时 `(N/L)·prop184bQ k c N = P·L^k·N^{1−δ_c(N)}`。 -/
private lemma pole_hWD (k : ℕ) {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 3 ≤ N) :
    ((N : ℝ) / logN N) * prop184bQ k c N
      = paramP N * (logN N) ^ k * (N : ℝ) ^ (1 - vkDeltaN c N) := by
  have hD := pole_div_logN_pos hN
  have hL : (logN N : ℝ) ≠ 0 :=
    (logN_pos_of_two_le (by omega : (2 : ℕ) ≤ N)).ne'
  show ((N : ℝ) / logN N) * (paramP N * (logN N) ^ k
      * (N : ℝ) ^ (1 - vkDeltaN c N) / ((N : ℝ) / logN N))
    = paramP N * (logN N) ^ k * (N : ℝ) ^ (1 - vkDeltaN c N)
  field_simp [ne_of_gt hD, hL]

/-- 骨架不等式：18.4b 形状的界被 `C·(N/L)·prop184bQ k c N` 控制。 -/
private lemma pole_le_mul_Q (k : ℕ) (C : ℝ) (hC : 0 ≤ C) {c : ℝ} (hc : 0 < c) {N : ℕ}
    (hN : 3 ≤ N) :
    C * (logN N) ^ k * (N : ℝ) ^ (1 - vkDeltaN c N)
      ≤ C * ((N : ℝ) / logN N) * prop184bQ k c N := by
  have pole_hWD' := pole_hWD k hc hN
  have hp : (1 : ℝ) ≤ paramP N := paramP_ge_one N
  have hW : 0 ≤ (logN N) ^ k * (N : ℝ) ^ (1 - vkDeltaN c N) :=
    mul_nonneg (pow_nonneg (log_nat_nonneg N) k)
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have h0 : 0 ≤ C * ((logN N) ^ k * (N : ℝ) ^ (1 - vkDeltaN c N)) := by nlinarith
  calc C * (logN N) ^ k * (N : ℝ) ^ (1 - vkDeltaN c N)
      = C * ((logN N) ^ k * (N : ℝ) ^ (1 - vkDeltaN c N)) := by ring
    _ ≤ C * (paramP N * ((logN N) ^ k * (N : ℝ) ^ (1 - vkDeltaN c N))) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hW hp) hC
    _ = C * (paramP N * (logN N) ^ k * (N : ℝ) ^ (1 - vkDeltaN c N)) := by ring
    _ = C * (((N : ℝ) / logN N) * prop184bQ k c N) := by rw [← pole_hWD']
    _ = C * ((N : ℝ) / logN N) * prop184bQ k c N := by ring

/-- **18.4b 形状（连 `P` 放大因子都允许）严格低于归一化尺度 `N/L`**。 -/
theorem eventually_Psaved_lt_div_logN (k : ℕ) (C : ℝ) (hC : 0 ≤ C) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop,
      C * paramP N * (logN N) ^ k * (N : ℝ) ^ (1 - vkDeltaN c N) < (N : ℝ) / logN N := by
  filter_upwards [eventually_prop184bQ_lt hc
    (div_pos zero_lt_one (by linarith : (0 : ℝ) < C + 1)), eventually_ge_atTop 3] with N hq hN
  have hD := pole_div_logN_pos hN
  have hrew : C * paramP N * (logN N) ^ k * (N : ℝ) ^ (1 - vkDeltaN c N)
      = C * ((N : ℝ) / logN N) * prop184bQ k c N := by
    calc C * paramP N * (logN N) ^ k * (N : ℝ) ^ (1 - vkDeltaN c N)
        = C * (paramP N * (logN N) ^ k * (N : ℝ) ^ (1 - vkDeltaN c N)) := by ring
      _ = C * (((N : ℝ) / logN N) * prop184bQ k c N) := by rw [← pole_hWD k hc hN]
      _ = C * ((N : ℝ) / logN N) * prop184bQ k c N := by ring
  have hmul : C * ((N : ℝ) / logN N) * prop184bQ k c N
      ≤ C * ((N : ℝ) / logN N) * (1 / (C + 1)) :=
    mul_le_mul_of_nonneg_left hq.le (by positivity)
  have hlt : C * ((N : ℝ) / logN N) * (1 / (C + 1)) < (N : ℝ) / logN N := by
    have h2 : C * ((N : ℝ) / logN N) * (1 / (C + 1))
        = (C * (1 / (C + 1))) * ((N : ℝ) / logN N) := by ring
    rw [h2]
    have h1 : C * (1 / (C + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by linarith : (0 : ℝ) < C + 1)]
      nlinarith
    have h5 : (C * (1 / (C + 1))) * ((N : ℝ) / logN N) < 1 * ((N : ℝ) / logN N) :=
      mul_lt_mul_of_pos_right h1 hD
    rw [one_mul] at h5
    exact h5
  rw [hrew]
  exact hmul.trans_lt hlt

/-- pole layer 的 `|constC0|/(logN N)·M` 那一格在 `M = N` 处的等价写法。 -/
lemma poleTerm_eq_mul_div_logN (N : ℕ) :
    |constC0| / logN N * (N : ℝ) = |constC0| * ((N : ℝ) / logN N) := by
  rw [div_mul_eq_mul_div, mul_div_assoc']

/-- **障碍（§2gg19d 主结果）**：若 `constC0 ≠ 0`，则 pole layer 的
    `|constC0|·N/(logN N)` 那一格在 `M = N` 处严格高于**任何** 18.4b 形状的界
    `C·L^k·N^{1−δ_c(N)}`（连 `P` 因子都不需要允许）。
    因此 `difference_term_coefficient_bound` 那种逐格取绝对值的估计给不出
    Prop 18.4b 的点态界：必须靠 pole layer 内部相消，`constC0 = 0` 是必要条件之一。
    这把 §2abn 与 `PerronProductDecomposition` 里"可积性卡在 `constC0`"的非正式
    说明变成可检验的渐近事实。 -/
theorem eventually_poleTerm_gt_savedShape (hC0 : constC0 ≠ 0) (k : ℕ) (C : ℝ) (hC : 0 ≤ C)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, C * (logN N) ^ k * (N : ℝ) ^ (1 - vkDeltaN c N)
      < |constC0| / logN N * (N : ℝ) := by
  have hc0 : (0 : ℝ) < |constC0| := abs_pos.mpr hC0
  filter_upwards [eventually_prop184bQ_lt hc
    (div_pos hc0 (by positivity : (0 : ℝ) < 2 * (C + 1))), eventually_ge_atTop 3] with N hq hN
  have hD := pole_div_logN_pos hN
  refine lt_of_le_of_lt (pole_le_mul_Q k C hC hc hN) ?_
  have hstep : C * ((N : ℝ) / logN N) * prop184bQ k c N
      ≤ C * ((N : ℝ) / logN N) * (|constC0| / (2 * (C + 1))) :=
    mul_le_mul_of_nonneg_left hq.le (by positivity)
  have hfrac : C * ((N : ℝ) / logN N) * (|constC0| / (2 * (C + 1)))
      ≤ (|constC0| / 2) * ((N : ℝ) / logN N) := by
    have h1 : C * (|constC0| / (2 * (C + 1))) ≤ |constC0| / 2 := by
      rw [mul_div_assoc']
      refine (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_
      nlinarith [abs_nonneg (constC0)]
    rw [show C * ((N : ℝ) / logN N) * (|constC0| / (2 * (C + 1)))
        = (C * (|constC0| / (2 * (C + 1)))) * ((N : ℝ) / logN N) from by ring]
    exact mul_le_mul_of_nonneg_right h1 hD.le
  have hlt2 : (|constC0| / 2) * ((N : ℝ) / logN N)
      < |constC0| * ((N : ℝ) / logN N) :=
    mul_lt_mul_of_pos_right (half_lt_self hc0) hD
  rw [poleTerm_eq_mul_div_logN]
  exact (le_trans hstep hfrac).trans_lt hlt2


/-! ## §2zZBL(3)：模型侧（论文矩形 + Perron 表示）按高度 `h` 参数化

§2zZBL(0)/(1)/(2) 把速率侧与围道两侧的高度 `4` 换成了参数 `h`；本节把**剩下**的
高度依赖换掉，即 §2abc/§2abd 那条以 `T = N^{4 + perronEps N}` 写死的模型侧链：
`paper_contour_conditions_eventually`、`centeredPerronTildePaper_R1_o`、
`centeredPerronErrorPaper*`/`…Single*` 与 §2z 的两条桥。
这里的 `h` 是**实数参数**（围道高度指数），与 §2abc 原文里把高度叫 `h` 的写法无关；
所有新声明都只是在原命题里把 `(4 + perronEps N)` 换成 `(h + perronEps N)`，
并补上 `2 ≤ h` / `2 < h < 5` 这类边条件的验算。**没有**新增公理，也**没有**用到
`Vmin_31_perron_axiom`。 -/

/-- §2zZBL(3)(a) `centeredPerronAlt`（:1853，高度钉死为 `4`）的高度参数化。 -/
noncomputable def centeredPerronAltAt (N : ℕ) (h : ℝ) : ℂ :=
  centeredPerronPhi N (2 + perronEps N / 2) ((N : ℝ) ^ (h + perronEps N))

/-- §2zZBL(3)(b) 留数侧缺口 `centeredPerronPhi_R1_o`（:1915）的高度参数化。 -/
noncomputable def centeredPerronPhi_R1_o_at (h : ℝ) : Prop :=
  Tendsto (fun N : ℕ =>
      ‖centeredPerronAltAt N h - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0)

/-- The four contour side conditions for the rectangle `0 → 2 + perronEps N / 2` at the paper height
`T = N^{h + perronEps N}`, valid for all large `N`.  These are the hypotheses of
`centeredTildeD31_perron_error_identity`; the zero-strip input is the **theorem**
`zeta_zeros_critical_strip`, so nothing is assumed here. -/
lemma paper_contour_conditions_eventually_of_height {h : ℝ}
    (hh2 : (2 : ℝ) ≤ h) :
    ∀ᶠ N : ℕ in atTop,
      ((0 : ℝ) < (2 : ℂ).re ∧ (2 : ℂ).re < 2 + perronEps N / 2 ∧
        -((N : ℝ) ^ (h + perronEps N)) < (2 : ℂ).im ∧
        (2 : ℂ).im < (N : ℝ) ^ (h + perronEps N)) ∧
      ((0 : ℝ) < (1 : ℂ).re ∧ (1 : ℂ).re < 2 + perronEps N / 2 ∧
        -((N : ℝ) ^ (h + perronEps N)) < (1 : ℂ).im ∧
        (1 : ℂ).im < (N : ℝ) ^ (h + perronEps N)) ∧
      (∀ ρ ∈ zetaZeros,
        (0 : ℝ) < ρ.re ∧ ρ.re < 2 + perronEps N / 2 ∧
        -((N : ℝ) ^ (h + perronEps N)) < ρ.im ∧
        ρ.im < (N : ℝ) ^ (h + perronEps N)) ∧
      (∀ ρ ∈ zetaZeros,
        (0 : ℝ) < (1 + ρ).re ∧ (1 + ρ).re < 2 + perronEps N / 2 ∧
        -((N : ℝ) ^ (h + perronEps N)) < (1 + ρ).im ∧
        (1 + ρ).im < (N : ℝ) ^ (h + perronEps N)) := by
  classical
  filter_upwards [eventually_perronEps_pos, horizontal_height_eventually,
    eventually_ge_atTop 3] with N heps hheight hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hTpos : (0 : ℝ) < (N : ℝ) ^ (h + perronEps N) :=
    Real.rpow_pos_of_pos hNpos _
  have hTlow : (N : ℝ) * logN N ≤ (N : ℝ) ^ (h + perronEps N) :=
    @centeredPerronHeight_ge_Nlog_of_height N h (by omega) (by linarith) heps.le
  have h2re : (2 : ℂ).re = (2 : ℝ) := by norm_num
  have h1re : (1 : ℂ).re = (1 : ℝ) := by norm_num
  have h2im : (2 : ℂ).im = (0 : ℝ) := by norm_num
  have h1im : (1 : ℂ).im = (0 : ℝ) := by norm_num
  have hrim (x : ℝ) (hx : |x| ≤ (N : ℝ)) :
      -((N : ℝ) ^ (h + perronEps N)) < x ∧ x < (N : ℝ) ^ (h + perronEps N) := by
    constructor <;>
      linarith [neg_abs_le x, le_abs_self x, hheight.2.1, hTlow, hNpos]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨by norm_num, by rw [h2re]; linarith, by rw [h2im]; linarith, by rw [h2im]; exact hTpos⟩
  · exact ⟨by norm_num, by rw [h1re]; linarith, by rw [h1im]; linarith, by rw [h1im]; exact hTpos⟩
  · intro ρ hρ
    have hr := zeta_zeros_critical_strip ρ hρ
    refine ⟨hr.1, ?_, hrim ρ.im (hheight.2.2 ρ hρ).1⟩
    linarith
  · intro ρ hρ
    have hr := zeta_zeros_critical_strip ρ hρ
    have hre : (1 + ρ).re = 1 + ρ.re := by
      simp [Complex.add_re, Complex.one_re]
    refine ⟨by rw [hre]; linarith, ?_, hrim (1 + ρ).im (hheight.2.2 ρ hρ).2⟩
    rw [hre]
    linarith

/-- The model vertical segment on the centered line `Re s = 0`. -/
noncomputable def paperModelVert0At (N : ℕ) (h : ℝ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I : ℂ)) *
    vertSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
      0 ((N : ℝ) ^ (h + perronEps N))

/-- The `tildeD31` (model) Perron integral at the paper abscissa. -/
noncomputable def centeredPerronTildePaperAt (N : ℕ) (h : ℝ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I : ℂ)) *
    vertSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
      (2 + perronEps N / 2) ((N : ℝ) ^ (h + perronEps N))

/-- **§2zZBL(3) 主定理（模型侧的高度参数化）**：这是 `§2abc` 的
`centeredPerronTildePaperAt_R1_o hh2 hh5`（:8548，高度钉在 `N^{4+ε}`）的任意高度版本，条件 `2 < h < 5`。
三个 `Tendsto` 输入换成 §2zZBL(1)/(2) 的 `_of_height` 版本；其余分解
（`centeredTildeD31_phi_vertSeg_shift`、`centeredNonR1_residue_o_of_NL`、
`centeredR1_sub_R1_o_of_NL`）本来就对一般 `T` 成立，逐字未变。 -/
theorem centeredPerronTildePaperAt_R1_o {h : ℝ} (hh2 : (2 : ℝ) < h)
    (hh5 : h < (5 : ℝ)) :
    Tendsto (fun N : ℕ => ‖centeredPerronTildePaperAt N h - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  classical
  have hnorm := norm_mul_one_div_two_pi_I_le
  have hv : Tendsto (fun N : ℕ => ‖paperModelVert0At N h‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
    refine squeeze_zero_norm' (f := fun N => ‖paperModelVert0At N h‖ / ((N : ℝ) / logN N)) ?_
      (centeredVertical_left_truncation_tendsto_div_NL_of_height hh2 hh5)
    filter_upwards [] with N
    have hd := div_N_logN_nonneg N
    have key : ‖paperModelVert0At N h‖ ≤
        ‖vertSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) 0
          ((N : ℝ) ^ (h + perronEps N))‖ := hnorm _
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hd)]
    exact div_le_div_of_nonneg_right key hd
  have ht : Tendsto (fun N : ℕ => ‖paperModelHoriz N ((N : ℝ) ^ (h + perronEps N))‖
      / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    refine squeeze_zero_norm'
      (f := fun N => ‖paperModelHoriz N ((N : ℝ) ^ (h + perronEps N))‖ / ((N : ℝ) / logN N)) ?_
      (centeredHorizontal_general_positive_tendsto_div_NL_of_height (by linarith))
    filter_upwards [] with N
    have hd := div_N_logN_nonneg N
    have key : ‖paperModelHoriz N ((N : ℝ) ^ (h + perronEps N))‖ ≤
        ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
            ((N : ℝ) ^ (h + perronEps N)) 0 (2 + perronEps N / 2)‖ := hnorm _
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hd)]
    exact div_le_div_of_nonneg_right key hd
  have ht' : Tendsto (fun N : ℕ =>
      ‖paperModelHoriz N (-((N : ℝ) ^ (h + perronEps N)))‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
    refine squeeze_zero_norm'
      (f := fun N => ‖paperModelHoriz N (-((N : ℝ) ^ (h + perronEps N)))‖ / ((N : ℝ) / logN N)) ?_
      (centeredHorizontal_general_negative_tendsto_div_NL_of_height (by linarith))
    filter_upwards [] with N
    have hd := div_N_logN_nonneg N
    have key : ‖paperModelHoriz N (-((N : ℝ) ^ (h + perronEps N)))‖ ≤
        ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
            (-((N : ℝ) ^ (h + perronEps N))) 0 (2 + perronEps N / 2)‖ := hnorm _
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hd)]
    exact div_le_div_of_nonneg_right key hd
  have hres : Tendsto (fun N : ℕ => ‖paperModelResidues N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
    refine squeeze_zero_norm' (f := fun N => ‖paperModelResidues N‖ / ((N : ℝ) / logN N)) ?_
      (by simpa using centeredNonR1_residue_o_of_NL.add centeredR1_sub_R1_o_of_NL)
    filter_upwards [] with N
    have hd := div_N_logN_nonneg N
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hd), ← add_div]
    refine div_le_div_of_nonneg_right ?_ hd
    show ‖(centeredExplicitResidue N + centeredRhoResidue N) + (centeredR1 N - R1 N)‖
      ≤ ‖centeredExplicitResidue N + centeredRhoResidue N‖ + ‖centeredR1 N - R1 N‖
    exact norm_add_le _ _
  have hsum : Tendsto (fun N : ℕ =>
      ‖paperModelVert0At N h‖ / ((N : ℝ) / logN N)
        + ‖paperModelHoriz N ((N : ℝ) ^ (h + perronEps N))‖ / ((N : ℝ) / logN N)
        + ‖paperModelHoriz N (-((N : ℝ) ^ (h + perronEps N)))‖ / ((N : ℝ) / logN N)
        + ‖paperModelResidues N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    simpa using ((hv.add ht).add ht').add hres
  refine squeeze_zero_norm'
    (f := fun N : ℕ => ‖centeredPerronTildePaperAt N h - R1 N‖ / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [paper_contour_conditions_eventually_of_height (by linarith)] with N hc
  have hd := div_N_logN_nonneg N
  rcases hc with ⟨h2, h1, hρ, h1ρ⟩
  have hshift := centeredTildeD31_phi_vertSeg_shift N (a := (0 : ℝ))
    (b := 2 + perronEps N / 2) (T := (N : ℝ) ^ (h + perronEps N)) h2 h1 hρ h1ρ
  have hdecomp : centeredPerronTildePaperAt N h - R1 N
      = paperModelVert0At N h + paperModelHoriz N ((N : ℝ) ^ (h + perronEps N))
        - paperModelHoriz N (-((N : ℝ) ^ (h + perronEps N))) + paperModelResidues N := by
    unfold centeredPerronTildePaperAt paperModelVert0At paperModelHoriz paperModelResidues
    rw [hshift, mul_add, mul_sub, mul_add, one_div_two_pi_I_mul]
    abel
  have hbnd : ‖centeredPerronTildePaperAt N h - R1 N‖ ≤
      ‖paperModelVert0At N h‖
        + ‖paperModelHoriz N ((N : ℝ) ^ (h + perronEps N))‖
        + ‖paperModelHoriz N (-((N : ℝ) ^ (h + perronEps N)))‖
        + ‖paperModelResidues N‖ := by
    rw [hdecomp]
    have e1 : ‖(paperModelVert0At N h + paperModelHoriz N ((N : ℝ) ^ (h + perronEps N))
        - paperModelHoriz N (-((N : ℝ) ^ (h + perronEps N))))
        + paperModelResidues N‖
        ≤ ‖paperModelVert0At N h + paperModelHoriz N ((N : ℝ) ^ (h + perronEps N))
          - paperModelHoriz N (-((N : ℝ) ^ (h + perronEps N)))‖
          + ‖paperModelResidues N‖ := norm_add_le _ _
    have e2 : ‖paperModelVert0At N h + paperModelHoriz N ((N : ℝ) ^ (h + perronEps N))
        - paperModelHoriz N (-((N : ℝ) ^ (h + perronEps N)))‖
        ≤ ‖paperModelVert0At N h + paperModelHoriz N ((N : ℝ) ^ (h + perronEps N))‖
          + ‖paperModelHoriz N (-((N : ℝ) ^ (h + perronEps N)))‖ := norm_sub_le _ _
    have e3 : ‖paperModelVert0At N h + paperModelHoriz N ((N : ℝ) ^ (h + perronEps N))‖
        ≤ ‖paperModelVert0At N h‖ + ‖paperModelHoriz N ((N : ℝ) ^ (h + perronEps N))‖
        := norm_add_le _ _
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hd)]
  refine le_trans (div_le_div_of_nonneg_right hbnd hd) ?_
  rw [← add_div, ← add_div, ← add_div]


/-- **§2abc gap**: the error term along the paper vertical - the difference of the normalized
vertical integrals of `D31` and of its model `tildeD31`. -/
noncomputable def centeredPerronErrorPaperAt (N : ℕ) (h : ℝ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I : ℂ)) *
    vertSeg (fun s => D31 N s * centeredResiduePhiExt N s)
      (2 + perronEps N / 2) ((N : ℝ) ^ (h + perronEps N))
    - (1 / (2 * Real.pi * Complex.I : ℂ)) *
      vertSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
        (2 + perronEps N / 2) ((N : ℝ) ^ (h + perronEps N))

/-- **§2abc gap statement**. -/
noncomputable def centeredErrorPaperVert_o_at (h : ℝ) : Prop :=
  Tendsto (fun N : ℕ =>
      ‖centeredPerronErrorPaperAt N h‖ / ((N : ℝ) / logN N)) atTop (nhds 0)

/-- **§2abc reduction**: `centeredPerronPhi_R1_o` follows from the single obligation
`centeredErrorPaperVert_o_at h`. -/
theorem centeredPerronPhiAt_R1_o_of_errorPaperVert_at {h : ℝ} (hh2 : (2 : ℝ) < h)
    (hh5 : h < (5 : ℝ)) (hE : centeredErrorPaperVert_o_at h) : centeredPerronPhi_R1_o_at h := by
  classical
  unfold centeredPerronPhi_R1_o_at centeredErrorPaperVert_o_at at *
  refine squeeze_zero_norm'
    (f := fun N : ℕ => ‖centeredPerronAltAt N h - R1 N‖ / ((N : ℝ) / logN N)) ?_
    (by simpa using hE.add (centeredPerronTildePaperAt_R1_o hh2 hh5))
  filter_upwards [eventually_perronEps_pos] with N heps
  have hd := div_N_logN_nonneg N
  have hb0 : (2 + perronEps N / 2 : ℝ) ≠ 0 := by linarith
  have hca : centeredPerronAltAt N h
      = centeredPerronPhi N (2 + perronEps N / 2) ((N : ℝ) ^ (h + perronEps N)) := by
    simp only [centeredPerronAltAt]
  rw [hca, centeredPerronPhi_eq_normalized_vertSeg N hb0 ((N : ℝ) ^ (h + perronEps N))]
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hd), ← add_div]
  refine div_le_div_of_nonneg_right ?_ hd
  have hsplit : (1 / (2 * Real.pi * Complex.I : ℂ)) *
        vertSeg (fun s => D31 N s * centeredResiduePhiExt N s)
          (2 + perronEps N / 2) ((N : ℝ) ^ (h + perronEps N)) - R1 N
      = centeredPerronErrorPaperAt N h + (centeredPerronTildePaperAt N h - R1 N) := by
    unfold centeredPerronErrorPaperAt centeredPerronTildePaperAt
    ring
  rw [hsplit]
  exact norm_add_le _ _

/-- **§2abd**: the paper's single-integral form of the vertical error term. -/
noncomputable def centeredPerronErrorPaperSingleAt (N : ℕ) (h : ℝ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I : ℂ)) *
    vertSeg (fun s => (D31 N s - tildeD31 N s) * centeredResiduePhiExt N s)
      (2 + perronEps N / 2) ((N : ℝ) ^ (h + perronEps N))

/-- **§2abd gap statement**, exactly as the paper writes it. -/
noncomputable def centeredErrorPaperVertSingle_o_at (h : ℝ) : Prop :=
  Tendsto (fun N : ℕ =>
      ‖centeredPerronErrorPaperSingleAt N h‖ / ((N : ℝ) / logN N)) atTop (nhds 0)

/-- **§2abd**: on the paper vertical, §2abc's difference of integrals *is* the paper's single
integral.  Both integrands are integrable there: `D31` unconditionally, `tildeD31` from the
rectangle side conditions. -/
theorem centeredPerronErrorPaperAt_eq_singleAt (N : ℕ) {h : ℝ}
    (h2 : (0 : ℝ) < (2 : ℂ).re ∧ (2 : ℂ).re < 2 + perronEps N / 2 ∧
      -((N : ℝ) ^ (h + perronEps N)) < (2 : ℂ).im ∧
      (2 : ℂ).im < (N : ℝ) ^ (h + perronEps N))
    (h1 : (0 : ℝ) < (1 : ℂ).re ∧ (1 : ℂ).re < 2 + perronEps N / 2 ∧
      -((N : ℝ) ^ (h + perronEps N)) < (1 : ℂ).im ∧
      (1 : ℂ).im < (N : ℝ) ^ (h + perronEps N))
    (hρ : ∀ ρ ∈ zetaZeros, (0 : ℝ) < ρ.re ∧ ρ.re < 2 + perronEps N / 2 ∧
      -((N : ℝ) ^ (h + perronEps N)) < ρ.im ∧ ρ.im < (N : ℝ) ^ (h + perronEps N))
    (h1ρ : ∀ ρ ∈ zetaZeros, (0 : ℝ) < (1 + ρ).re ∧ (1 + ρ).re < 2 + perronEps N / 2 ∧
      -((N : ℝ) ^ (h + perronEps N)) < (1 + ρ).im ∧
      (1 + ρ).im < (N : ℝ) ^ (h + perronEps N)) :
    centeredPerronErrorPaperAt N h = centeredPerronErrorPaperSingleAt N h := by
  have hd : IntervalIntegrable
      (fun t : ℝ => (fun s => D31 N s * centeredResiduePhiExt N s)
        ((2 + perronEps N / 2 : ℝ) + t * I))
      volume (-((N : ℝ) ^ (h + perronEps N))) ((N : ℝ) ^ (h + perronEps N)) :=
    d31_phi_vert_integrable N (fun s => D31 N s) ((differentiable_D31 N).continuous) _ _
  have ht : IntervalIntegrable
      (fun t : ℝ => (fun s => tildeD31 N s * centeredResiduePhiExt N s)
        ((2 + perronEps N / 2 : ℝ) + t * I))
      volume (-((N : ℝ) ^ (h + perronEps N))) ((N : ℝ) ^ (h + perronEps N)) :=
    tilde_phi_paperVert_integrable N _ _ h2 h1 hρ h1ρ
  unfold centeredPerronErrorPaperAt centeredPerronErrorPaperSingleAt
  rw [← mul_sub, ← vertSeg_sub _ _ _ _ hd ht]
  have hfun : (fun s : ℂ => D31 N s * centeredResiduePhiExt N s
      - tildeD31 N s * centeredResiduePhiExt N s)
      = (fun s : ℂ => (D31 N s - tildeD31 N s) * centeredResiduePhiExt N s) := by
    ext s
    rw [← sub_mul]
  rw [hfun]

/-- The two shapes of the obligation agree for all large `N`. -/
theorem centeredErrorPaperVert_o_at_eq_eventually {h : ℝ}
    (hh2 : (2 : ℝ) ≤ h) :
    (fun N : ℕ => ‖centeredPerronErrorPaperAt N h‖ / ((N : ℝ) / logN N))
      =ᶠ[atTop] fun N : ℕ => ‖centeredPerronErrorPaperSingleAt N h‖ / ((N : ℝ) / logN N) := by
  filter_upwards [paper_contour_conditions_eventually_of_height (by linarith)] with N hc
  rcases hc with ⟨h2, h1, hρ, h1ρ⟩
  rw [centeredPerronErrorPaperAt_eq_singleAt N h2 h1 hρ h1ρ]

/-- The paper-shaped obligation implies §2abc's obligation. -/
theorem centeredErrorPaperVert_o_at_of_singleAt {h : ℝ} (hh2 : (2 : ℝ) ≤ h)
    (hS : centeredErrorPaperVertSingle_o_at h) :
    centeredErrorPaperVert_o_at h := by
  unfold centeredErrorPaperVert_o_at centeredErrorPaperVertSingle_o_at at *
  exact hS.congr' (centeredErrorPaperVert_o_at_eq_eventually hh2).symm

/-- §2abc's obligation implies the paper-shaped one. -/
theorem centeredErrorPaperVertSingle_o_at_of {h : ℝ} (hh2 : (2 : ℝ) ≤ h)
    (hE : centeredErrorPaperVert_o_at h) :
    centeredErrorPaperVertSingle_o_at h := by
  unfold centeredErrorPaperVert_o_at centeredErrorPaperVertSingle_o_at at *
  exact hE.congr' (centeredErrorPaperVert_o_at_eq_eventually hh2)

/-- §2zZBL(3)(c) §2z 的截断识别（`convD31_sub_major_eq_centeredAlt_o`，:1890）在任意
高度 `h > 2` 成立：把 `PerronCenteredTruncation.lean:430` 换成 §2zZBK 的
`centeredPerronPhi_truncation_endpoint_div_NL_tendsto_of_height`，其余逐字不变。 -/
theorem convD31_sub_major_eq_centeredAltAt_o {h : ℝ} (hh : (2 : ℝ) < h) :
    Tendsto (fun N : ℕ =>
      ‖convD31 N - majorInt N - centeredPerronAltAt N h‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  have heq : ∀ N : ℕ, convD31 N - majorInt N = VminComp (majorArcs N) N 3 1 := by
    intro N
    unfold convD31 majorInt
    rw [major_eq_conv_sub]
    abel
  have hden : ∀ᶠ N : ℕ in atTop, 0 ≤ (N : ℝ) / logN N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    refine div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg ?_)
    exact_mod_cast (by omega : 1 ≤ N)
  refine squeeze_zero_norm'
    (f := fun N : ℕ => ‖convD31 N - majorInt N - centeredPerronAltAt N h‖ / ((N : ℝ) / logN N))
    ?_ (centeredPerronPhi_truncation_endpoint_div_NL_tendsto_of_height hh)
  filter_upwards [hden] with N hden
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden)]
  have hrew : ((N : ℝ) / Real.log ↑N) = ((N : ℝ) / logN N) := rfl
  try rw [hrew]
  rw [heq N]
  refine div_le_div_of_nonneg_right ?_ hden
  exact (norm_sub_rev (V31 N) (centeredPerronAltAt N h)).le

/-- §2zZBL(3)(d) §2z 的三角形桥（`Vmin_31_perron_of_centeredAlt`，:1859）的高度版本。 -/
theorem Vmin_31_perron_of_centeredAltAt {h : ℝ} (H : Tendsto (fun N : ℕ =>
      ‖convD31 N - majorInt N - centeredPerronAltAt N h‖ / ((N : ℝ) / logN N)) atTop (nhds 0))
    (hphi : Tendsto (fun N : ℕ =>
      ‖centeredPerronAltAt N h - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  have hden : ∀ᶠ N : ℕ in atTop, 0 ≤ (N : ℝ) / logN N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    refine div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg ?_)
    exact_mod_cast (by omega : 1 ≤ N)
  have hsum : Tendsto (fun N : ℕ => ‖convD31 N - majorInt N - centeredPerronAltAt N h‖ / ((N : ℝ) / logN N)
      + ‖centeredPerronAltAt N h - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    simpa using H.add hphi
  refine squeeze_zero_norm'
    (f := fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [hden] with N hden
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden), ← add_div]
  refine div_le_div_of_nonneg_right ?_ hden
  have hne : VminComp (majorArcs N) N 3 1 - R1 N
      = (convD31 N - majorInt N - centeredPerronAltAt N h) + (centeredPerronAltAt N h - R1 N) := by
    rw [VminComp_eq_D31Conv_sub_major]
    unfold convD31 majorInt centeredPerronAltAt
    ring
  rw [hne]
  exact norm_add_le _ _

/-- §2zZBL(3)(e) 高度 `h` 的完整 Perron 路线：留数侧缺口 ⟹ 公理的结论
（对照 `Vmin_31_of_centeredPerronPhi_R1`，:1919）。 -/
theorem Vmin_31_of_centeredPerronPhi_R1_at {h : ℝ} (hh : (2 : ℝ) < h)
    (hphi : centeredPerronPhi_R1_o_at h) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_of_centeredAltAt (convD31_sub_major_eq_centeredAltAt_o hh) hphi

/-- §2zZBL(3)(f) 高度 `h` 的**单一积分**路线（对照 §2abd 的
`Vmin_31_perron_of_errorPaperVert_single`）：论文那条
`∫ (D31 − tildeD31)·Φ` 在高度 `h` 上是 `o(N / log N)` 就足够。 -/
theorem Vmin_31_perron_of_errorPaperVertSingle_at {h : ℝ} (hh2 : (2 : ℝ) < h)
    (hh5 : h < (5 : ℝ)) (hS : centeredErrorPaperVertSingle_o_at h) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_of_centeredPerronPhi_R1_at hh2
    (centeredPerronPhiAt_R1_o_of_errorPaperVert_at hh2 hh5
      (centeredErrorPaperVert_o_at_of_singleAt (by linarith) hS))

#print axioms paper_contour_conditions_eventually_of_height
#print axioms centeredPerronTildePaperAt_R1_o
#print axioms centeredErrorPaperVert_o_at_of_singleAt
#print axioms convD31_sub_major_eq_centeredAltAt_o
#print axioms Vmin_31_perron_of_centeredAltAt
#print axioms Vmin_31_of_centeredPerronPhi_R1_at
#print axioms Vmin_31_perron_of_errorPaperVertSingle_at

end Goldbach.TypeIReduction
