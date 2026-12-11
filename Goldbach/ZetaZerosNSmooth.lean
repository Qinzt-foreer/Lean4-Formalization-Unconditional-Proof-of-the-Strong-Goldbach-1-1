import Goldbach.ZetaZerosNPole
import Goldbach.PerronTypeIReduction

/-!
# `N`-dependent smooth layer from the paper's pointwise Proposition 18.4b

Contents (no new axiom, no new `opaque`):

* `paperEpsilonSmoothN N M := convDiag N M − epsilonMPoleN N M` (the paper's `ε_M^{smooth}` in the
  `N`-dependent model, before the zero residue is removed).
* `prop184bN_paper c`: the `N`-dependent pointwise form of paper Prop. 18.4b
  (`|ε_M| ≪ L^C (M^{1−δ_c(M)} + |M₁(U)| L log(1+N/M)/log²M)` for `2 ≤ M ≤ 2N`).
  **This is the single named analytic input; it is not proved here.**
* `smoothDiffCoeffN_eq_paperEpsilonSmoothN_sub`: `smoothDiffCoeffN = paperEpsilonSmoothN − zeroResidueCoeffN`.
* `smoothLayerN_o_of_prop184bN`: `prop184bN_paper c ⟹ smoothLayerN_o`.  The proof uses only the
  pointwise statement, the unconditional zero-residue bound `zeroResidueN_paperShape`, the `κ`-ℓ¹ bound
  `sum_abs_kappa_Icc_le`, the `M^{1−δ}` shape `eventually_rpow_one_sub_vkDelta_le_paperShape`, and the
  decay `paperShape_logN_tendsto`.

Consequence: in the `N`-dependent model the smooth-layer gap is reduced to `prop184bN_paper`.
The zero term `poleT6N_o` (see `ZetaZerosNPole`) is still needed separately to reach the Perron target.
-/

open Filter Topology
open scoped BigOperators

namespace Goldbach

open TypeIReduction

/-- The `N`-dependent paper smooth numerator `convDiag − ε^{pole,N}`. -/
noncomputable def paperEpsilonSmoothN (N M : ℕ) : ℂ :=
  convDiag N M - epsilonMPoleN N M

/-- **Named analytic input: paper Prop. 18.4b in its `N`-dependent pointwise form.** Not proved. -/
def prop184bN_paper (c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ 2 * (N : ℝ) →
    ‖paperEpsilonSmoothN N M‖ ≤
      C * (logN N) ^ C * ((M : ℝ) ^ (1 - vkDelta c (M : ℝ))
        + |M1U (paramP N)| * logN N * Real.log (1 + (N : ℝ) / (M : ℝ))
          / Real.log (M : ℝ) ^ 2)

lemma smoothDiffCoeffN_eq_paperEpsilonSmoothN_sub (N M : ℕ) :
    smoothDiffCoeffN N M = paperEpsilonSmoothN N M - zeroResidueCoeffN N M := by
  unfold smoothDiffCoeffN paperEpsilonSmoothN
  ring

lemma zetaFac_eq_deltaFac' (L : ℝ) : zetaFac L = deltaFac L := rfl

lemma deltaFac_nonneg' {t : ℝ} (ht : 1 ≤ t) : 0 ≤ deltaFac t := by
  show 0 ≤ t ^ ((1 : ℝ) / 3) / Real.log t ^ ((1 : ℝ) / 3)
  exact div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (Real.log_nonneg ht) _)

lemma deltaFac_le_self' {t : ℝ} (ht : Real.exp 1 ≤ t) : deltaFac t ≤ t := by
  have ht1 : (1 : ℝ) ≤ t := le_trans (Real.one_le_exp zero_le_one) ht
  have hlog : (1 : ℝ) ≤ Real.log t := by
    have h := Real.log_le_log (Real.exp_pos 1) ht
    rwa [Real.log_exp] at h
  have hden : (1 : ℝ) ≤ Real.log t ^ ((1 : ℝ) / 3) := Real.one_le_rpow hlog (by norm_num)
  have hnum : t ^ ((1 : ℝ) / 3) ≤ t := by
    calc t ^ ((1 : ℝ) / 3) ≤ t ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
      _ = t := Real.rpow_one t
  show t ^ ((1 : ℝ) / 3) / Real.log t ^ ((1 : ℝ) / 3) ≤ t
  exact (div_le_self (Real.rpow_nonneg (by linarith) _) hden).trans hnum

lemma eventually_deltaFac_logN_le' : ∀ᶠ N : ℕ in atTop, deltaFac (logN N) ≤ logN N :=
  (tendsto_logN_atTop.eventually (eventually_ge_atTop (Real.exp 1))).mono
    fun _ hN => deltaFac_le_self' hN

lemma eventually_one_le_logN' : ∀ᶠ N : ℕ in atTop, 1 ≤ logN N := by
  filter_upwards [eventually_ge_atTop 3] with N hN
  unfold logN
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by exact_mod_cast hN : (3 : ℝ) ≤ N)
  linarith [Real.log_three_gt_d9]

/-- Pointwise envelope for the `N`-dependent smooth coefficient, from `prop184bN_paper`. -/
lemma smoothDiffCoeffN_envelope (hVK_ax : ZetaZeroVKRegion)
    (c : ℝ) (hc : 0 < c) (h : prop184bN_paper c) :
    ∃ A B c₁ : ℝ, 0 < A ∧ 0 < B ∧ 0 < c₁ ∧
      ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ 2 * (N : ℝ) →
        ‖smoothDiffCoeffN N M‖ ≤
          A * (logN N) ^ B * ((N : ℝ) * Real.exp (-(c₁ * deltaFac (logN N))) + (logN N) ^ 2) := by
  obtain ⟨C, hC, hpr⟩ := h
  obtain ⟨c₀, hc₀, hc₀', hshape⟩ := eventually_rpow_one_sub_vkDelta_le_paperShape c hc
  obtain ⟨cz, Cz, hcz, hCz, hzres⟩ := zeroResidueN_paperShape hVK_ax
  have hc₁ : 0 < min c₀ cz := lt_min hc₀ hcz
  refine ⟨5 * C + Cz, max C Cz, min c₀ cz, by linarith, lt_of_lt_of_le hC (le_max_left _ _), hc₁, ?_⟩
  filter_upwards [hpr, hshape, hzres, eventually_ge_atTop 3, eventually_abs_M1U_paramP_le_one]
    with N hpr' hshape' hzres' hN3 hM1
  intro M hM2 hMN
  have hN3r : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hL1 : (1 : ℝ) ≤ logN N := by
    unfold logN
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hN3r
    linarith [Real.log_three_gt_d9]
  have hLnn : 0 ≤ logN N := by linarith
  have hMr2 : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  have hNr2 : (2 : ℝ) ≤ N := by linarith
  have hMpos : (0 : ℝ) < M := by linarith
  -- the paper's pointwise bound and the shape bound for `M^{1-δ}`
  have hp := hpr' M hM2 hMN
  have hsh := hshape' M hM2 hMN
  have hlogM : (0.69 : ℝ) < Real.log M := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hMr2
    linarith [Real.log_two_gt_d9]
  have hY : (1 / 3 : ℝ) ≤ Real.log M ^ 2 := by nlinarith
  have hX : Real.log (1 + (N : ℝ) / (M : ℝ)) ≤ logN N := by
    have h1 : 1 + (N : ℝ) / (M : ℝ) ≤ (N : ℝ) := by
      have h2 : (N : ℝ) / (M : ℝ) ≤ (N : ℝ) / 2 :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) hMr2
      linarith
    unfold logN
    exact Real.log_le_log (by positivity) h1
  have hX0 : 0 ≤ Real.log (1 + (N : ℝ) / (M : ℝ)) := by
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ (N : ℝ) / (M : ℝ) := by positivity
    linarith
  have hterm : |M1U (paramP N)| * logN N * Real.log (1 + (N : ℝ) / (M : ℝ))
      / Real.log (M : ℝ) ^ 2 ≤ 3 * (logN N) ^ 2 := by
    have hnum : |M1U (paramP N)| * logN N * Real.log (1 + (N : ℝ) / (M : ℝ)) ≤ (logN N) ^ 2 := by
      have h1 : |M1U (paramP N)| * logN N ≤ logN N := mul_le_of_le_one_left hLnn hM1
      have h2 := mul_le_mul h1 hX hX0 hLnn
      nlinarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg (logN N)) (by linarith : (0 : ℝ) ≤ 3 * Real.log M ^ 2 - 1)]
  -- the zero residue bound, with `zetaFac = deltaFac`
  have hZ := hzres' M (by omega) hMN
  rw [zetaFac_eq_deltaFac'] at hZ
  have hdF0 : 0 ≤ deltaFac (logN N) := deltaFac_nonneg' hL1
  -- exponentials
  have he1 : Real.exp (-(c₀ * deltaFac (logN N)))
      ≤ Real.exp (-(min c₀ cz * deltaFac (logN N))) := by
    apply Real.exp_le_exp.mpr
    have := min_le_left c₀ cz
    nlinarith
  have hez : Real.exp (-(cz * deltaFac (logN N)))
      ≤ Real.exp (-(min c₀ cz * deltaFac (logN N))) := by
    apply Real.exp_le_exp.mpr
    have := min_le_right c₀ cz
    nlinarith
  -- powers of `L`
  have hLC : (logN N) ^ C ≤ (logN N) ^ (max C Cz) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hLCz : (logN N) ^ Cz ≤ (logN N) ^ (max C Cz) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)
  have hLCnn : 0 ≤ (logN N) ^ C := Real.rpow_nonneg hLnn _
  have hLCznn : 0 ≤ (logN N) ^ Cz := Real.rpow_nonneg hLnn _
  have hLBnn : 0 ≤ (logN N) ^ (max C Cz) := Real.rpow_nonneg hLnn _
  have hNnn : (0 : ℝ) ≤ N := by linarith
  have hE1nn : 0 ≤ Real.exp (-(min c₀ cz * deltaFac (logN N))) := Real.exp_nonneg _
  -- paper part
  have hA : (M : ℝ) ^ (1 - vkDelta c (M : ℝ)) + |M1U (paramP N)| * logN N
      * Real.log (1 + (N : ℝ) / (M : ℝ)) / Real.log (M : ℝ) ^ 2
      ≤ 2 * (N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N))) + 3 * (logN N) ^ 2 :=
    add_le_add hsh hterm
  have hp2 : ‖paperEpsilonSmoothN N M‖ ≤
      C * (logN N) ^ C * (2 * (N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N))) + 3 * (logN N) ^ 2) :=
    le_trans hp (mul_le_mul_of_nonneg_left hA (mul_nonneg hC.le hLCnn))
  -- combine with the zero residue
  have hS : ‖smoothDiffCoeffN N M‖ ≤ ‖paperEpsilonSmoothN N M‖ + ‖zeroResidueCoeffN N M‖ := by
    rw [smoothDiffCoeffN_eq_paperEpsilonSmoothN_sub]
    exact norm_sub_le _ _
  have hZ' : ‖zeroResidueCoeffN N M‖ ≤ Cz * (logN N) ^ Cz
      * ((N : ℝ) * Real.exp (-(min c₀ cz * deltaFac (logN N)))) :=
    le_trans hZ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hez hNnn) (mul_nonneg hCz.le hLCznn))
  -- the final algebra
  have hfin : C * (logN N) ^ C * (2 * (N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N))) + 3 * (logN N) ^ 2)
      + Cz * (logN N) ^ Cz * ((N : ℝ) * Real.exp (-(min c₀ cz * deltaFac (logN N))))
      ≤ (5 * C + Cz) * (logN N) ^ (max C Cz)
        * ((N : ℝ) * Real.exp (-(min c₀ cz * deltaFac (logN N))) + (logN N) ^ 2) := by
    set e := Real.exp (-(min c₀ cz * deltaFac (logN N))) with he
    set E1 := Real.exp (-(c₀ * deltaFac (logN N))) with hE1
    set LB := (logN N) ^ (max C Cz) with hLB
    set LC := (logN N) ^ C with hLCdef
    set LCz := (logN N) ^ Cz with hLCzdef
    have hL2nn : 0 ≤ (logN N) ^ 2 := sq_nonneg _
    have hprod : LC * E1 ≤ LB * e := mul_le_mul hLC he1 (Real.exp_nonneg _) hLBnn
    have P1 : C * LC * (2 * (N : ℝ) * E1) ≤ C * LB * (2 * (N : ℝ) * e) := by
      have h1 := mul_le_mul_of_nonneg_left hprod (mul_nonneg hC.le (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ)))
      calc C * LC * (2 * (N : ℝ) * E1) = C * (2 * (N : ℝ)) * (LC * E1) := by ring
        _ ≤ C * (2 * (N : ℝ)) * (LB * e) := h1
        _ = C * LB * (2 * (N : ℝ) * e) := by ring
    have P2 : C * LC * (3 * (logN N) ^ 2) ≤ C * LB * (3 * (logN N) ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left hLC hC.le
    have P3 : Cz * LCz * ((N : ℝ) * e) ≤ Cz * LB * ((N : ℝ) * e) := by
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hNnn hE1nn)
      exact mul_le_mul_of_nonneg_left hLCz hCz.le
    have hsplit : C * LC * (2 * (N : ℝ) * E1 + 3 * (logN N) ^ 2)
        = C * LC * (2 * (N : ℝ) * E1) + C * LC * (3 * (logN N) ^ 2) := by ring
    have hrhs : (5 * C + Cz) * LB * ((N : ℝ) * e + (logN N) ^ 2)
        = C * LB * (2 * (N : ℝ) * e) + C * LB * (3 * (logN N) ^ 2) + Cz * LB * ((N : ℝ) * e)
          + (3 * C * LB * ((N : ℝ) * e) + 2 * C * LB * (logN N) ^ 2 + Cz * LB * (logN N) ^ 2) := by
      ring
    have hextra : 0 ≤ 3 * C * LB * ((N : ℝ) * e) + 2 * C * LB * (logN N) ^ 2
        + Cz * LB * (logN N) ^ 2 := by
      have h1 : 0 ≤ 3 * C * LB * ((N : ℝ) * e) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) hLBnn) (mul_nonneg hNnn hE1nn)
      have h2 : 0 ≤ 2 * C * LB * (logN N) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) hLBnn) hL2nn
      have h3 : 0 ≤ Cz * LB * (logN N) ^ 2 := mul_nonneg (mul_nonneg hCz.le hLBnn) hL2nn
      linarith
    rw [hsplit, hrhs]
    linarith [P1, P2, P3, hextra]
  calc ‖smoothDiffCoeffN N M‖
      ≤ ‖paperEpsilonSmoothN N M‖ + ‖zeroResidueCoeffN N M‖ := hS
    _ ≤ C * (logN N) ^ C * (2 * (N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N))) + 3 * (logN N) ^ 2)
          + Cz * (logN N) ^ Cz * ((N : ℝ) * Real.exp (-(min c₀ cz * deltaFac (logN N)))) :=
        add_le_add hp2 hZ'
    _ ≤ (5 * C + Cz) * (logN N) ^ (max C Cz)
          * ((N : ℝ) * Real.exp (-(min c₀ cz * deltaFac (logN N))) + (logN N) ^ 2) := hfin

/-- `κ`-weighted sum bound: `‖Σ_j κ(j)·S(j)‖ ≤ (Σ_j |κ(j)|)·E ≤ B(N)·E`. -/
lemma kappa_sum_norm_le' (N : ℕ) (hP2 : 2 * paramP N * paramP N ≤ (N : ℝ))
    (S : ℤ → ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hS : ∀ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), ‖S j‖ ≤ E) :
    ‖∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * S j‖
      ≤ (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) * E := by
  have h1 : ‖∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ) * S j‖
      ≤ ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N j| * E := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hS j hj) (abs_nonneg _)
  have h2 : ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N j| * E
      = (∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N j|) * E :=
    (Finset.sum_mul _ _ _).symm
  have h3 := sum_abs_kappa_Icc_le N hP2
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 hE

/-- The budget `1 + P(2/π)(1+log(N+1))² ≤ 10 P L²`. -/
lemma kappa_budget_le' (N : ℕ) (hN : 2 ≤ N) (hL : 1 ≤ logN N) :
    1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
      ≤ 10 * paramP N * (logN N) ^ 2 := by
  have hP1 : 1 ≤ paramP N := by
    rw [paramP_eq_exp_rpow]
    exact Real.one_le_exp (Real.rpow_nonneg (by linarith) _)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog : Real.log ((N + 1 : ℕ) : ℝ) ≤ logN N + 1 := by
    have h1 : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have : N + 1 ≤ 2 * N := by omega
      exact_mod_cast this
    have h2 : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < N + 1)) h1
    rw [Real.log_mul (by norm_num) hNpos.ne'] at h2
    unfold logN
    linarith [Real.log_two_lt_d9]
  have h0 : 0 ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 1))
  have hsq : (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ 9 * (logN N) ^ 2 := by
    have h3 : 1 + Real.log ((N + 1 : ℕ) : ℝ) ≤ 3 * logN N := by linarith
    have h4 : 0 ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by linarith
    nlinarith
  have hpi : 2 / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hP0 : 0 ≤ paramP N := by linarith
  have h6 : paramP N * (2 / Real.pi) ≤ paramP N := by
    have := mul_le_mul_of_nonneg_left hpi hP0
    linarith
  have h7 : paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
      ≤ paramP N * (9 * (logN N) ^ 2) :=
    mul_le_mul h6 hsq (by positivity) hP0
  have h8 : 1 ≤ paramP N * (logN N) ^ 2 := by nlinarith
  nlinarith

/-- **Smooth layer, `N`-dependent, from the paper's pointwise Proposition 18.4b.**
`prop184bN_paper c ⟹ smoothLayerN_o`. -/
theorem smoothLayerN_o_of_prop184bN (hVK_ax : ZetaZeroVKRegion)
    (c : ℝ) (hc : 0 < c) (h : prop184bN_paper c) :
    smoothLayerN_o := by
  obtain ⟨A, B, c₁, hA, hB, hc₁, henv⟩ := smoothDiffCoeffN_envelope hVK_ax c hc h
  have hG : Tendsto (fun N : ℕ =>
      (10 * A) * ((logN N) ^ (B + 3) * Real.exp ((logN N) ^ ((1 : ℝ) / 4) - c₁ * deltaFac (logN N)))
      + (10 * A) * ((logN N) ^ (B + 5) * Real.exp ((logN N) ^ ((1 : ℝ) / 4) - 1 * deltaFac (logN N))))
      atTop (nhds 0) := by
    have h1 := (paperShape_logN_tendsto (B + 3) c₁ hc₁).const_mul (10 * A)
    have h2 := (paperShape_logN_tendsto (B + 5) 1 one_pos).const_mul (10 * A)
    have h3 := h1.add h2
    rw [mul_zero, add_zero] at h3
    exact h3
  have hP2 := paramP_sq_le_eventually
  have hL1 := eventually_one_le_logN'
  have hdF := eventually_deltaFac_logN_le'
  refine squeeze_zero' (Eventually.of_forall fun N => div_nonneg (norm_nonneg _) (zetaRes_den_nonneg N))
    ?_ hG
  filter_upwards [henv, hP2, eventually_ge_atTop 2, hL1, hdF] with N hEnv hP2N hN2 hL1N hdFN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := by linarith
  have hLnn : 0 ≤ logN N := hLpos.le
  set L := logN N with hLdef
  set dF := deltaFac L with hdFdef
  set E := A * L ^ B * ((N : ℝ) * Real.exp (-(c₁ * dF)) + L ^ 2) with hEdef
  have hE0 : 0 ≤ E := by
    apply mul_nonneg (mul_nonneg hA.le (Real.rpow_nonneg hLnn _))
    exact add_nonneg (mul_nonneg hNpos.le (Real.exp_nonneg _)) (sq_nonneg _)
  have hS : ∀ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
      ‖smoothDiffCoeffN N (((N : ℤ) + j).toNat)‖ ≤ E := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    have hnn : (0 : ℤ) ≤ (N : ℤ) + j := by omega
    have hcast : (((N : ℤ) + j).toNat : ℤ) = (N : ℤ) + j := Int.toNat_of_nonneg hnn
    have hM2 : 2 ≤ ((N : ℤ) + j).toNat := by omega
    have hMr : (((N : ℤ) + j).toNat : ℝ) = (N : ℝ) + (j : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hcast
      push_cast at this
      linarith
    have hjR : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj2
    have hMle : (((N : ℤ) + j).toNat : ℝ) ≤ 2 * (N : ℝ) := by
      rw [hMr]; linarith
    exact hEnv _ hM2 hMle
  have hsum := kappa_sum_norm_le' N hP2N (fun j => smoothDiffCoeffN N (((N : ℤ) + j).toNat)) E hE0 hS
  have hbudget := kappa_budget_le' N hN2 hL1N
  -- exponent identities
  have hPdef : paramP N = Real.exp (L ^ ((1 : ℝ) / 4)) := paramP_eq_exp_rpow N
  have hNexp : (N : ℝ) = Real.exp L := by
    rw [hLdef]; unfold logN; rw [Real.exp_log hNpos]
  have hL3 : L ^ (B + 3) = L ^ B * L ^ 2 * L := by
    rw [Real.rpow_add hLpos]
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hL5 : L ^ (B + 5) = L ^ B * L ^ 2 * L * L ^ 2 := by
    rw [Real.rpow_add hLpos]
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hPe : Real.exp (L ^ ((1 : ℝ) / 4) - c₁ * dF)
      = Real.exp (L ^ ((1 : ℝ) / 4)) * Real.exp (-(c₁ * dF)) := by
    rw [sub_eq_add_neg, Real.exp_add]
  have hPN : Real.exp (L ^ ((1 : ℝ) / 4)) / (N : ℝ)
      ≤ Real.exp (L ^ ((1 : ℝ) / 4) - 1 * dF) := by
    rw [one_mul, sub_eq_add_neg, Real.exp_add, div_le_iff₀ hNpos, hNexp]
    have h1 : 1 ≤ Real.exp (L - dF) := Real.one_le_exp (by linarith)
    have h2 : Real.exp (-dF) * Real.exp L = Real.exp (L - dF) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (L ^ ((1 : ℝ) / 4))
        = Real.exp (L ^ ((1 : ℝ) / 4)) * 1 := (mul_one _).symm
      _ ≤ Real.exp (L ^ ((1 : ℝ) / 4)) * Real.exp (L - dF) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
      _ = Real.exp (L ^ ((1 : ℝ) / 4)) * (Real.exp (-dF) * Real.exp L) := by rw [h2]
      _ = Real.exp (L ^ ((1 : ℝ) / 4)) * Real.exp (-dF) * Real.exp L := by ring
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hstep1 : ‖∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        (kappa N j : ℂ) * smoothDiffCoeffN N (((N : ℤ) + j).toNat)‖ / ((N : ℝ) / L)
      ≤ (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) * E * L / (N : ℝ) := by
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hLnn) hNpos.le
  refine le_trans hstep1 ?_
  have hBE : (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) * E * L / (N : ℝ)
      ≤ (10 * paramP N * L ^ 2) * E * L / (N : ℝ) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbudget hE0) hLnn) hNpos.le
  refine le_trans hBE ?_
  have hG_eq : (10 * paramP N * L ^ 2) * E * L / (N : ℝ)
      = (10 * A) * (L ^ (B + 3) * Real.exp (L ^ ((1 : ℝ) / 4) - c₁ * dF))
        + (10 * A) * (L ^ (B + 5) * (Real.exp (L ^ ((1 : ℝ) / 4)) / (N : ℝ))) := by
    rw [hPdef, hEdef, hPe, hL3, hL5]
    field_simp
  rw [hG_eq]
  refine add_le_add le_rfl ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hPN (Real.rpow_nonneg hLnn _)) (by linarith)

/-- **Reduction of the `N`-dependent Perron target to two named inputs.**
`prop184bN_paper c` (paper Prop. 18.4b, pointwise) and the zero term `poleT6N_o` give
`V^{3,1} − R₁^{(N)} = o(N/L)`. -/
theorem V31_sub_R1N_o_of_prop184bN_and_T6N (hVK_ax : ZetaZeroVKRegion)
    (c : ℝ) (hc : 0 < c) (h : prop184bN_paper c)
    (h6 : poleT6N_o) :
    Tendsto (fun N : ℕ => ‖V31 N - R1N N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  V31_sub_R1N_o_of_T6N_and_smoothN hVK_ax h6 (smoothLayerN_o_of_prop184bN hVK_ax c hc h)

end Goldbach
