import Goldbach.Chapter19c_V31Difference
import Goldbach.ZetaZerosN

/-!
# Step 2 (slice): the `N`-dependent residue `R₁^{(N)}` and the `(3,1)` identity

Paper Theorem 19.3 / (19.6) with the truncation `T(N) = N^{1+ε_N}` (see `Goldbach/ZetaZerosN.lean`).

The fixed-box chain (`R1`, `zeroResidueCoeff`, `Vmin_31_perron_axiom`) is **left untouched**: the
The statement of `Vmin_31_perron_axiom` uses the fixed `R1`, and rewriting it would change that axiom.
This module provides the parallel `N`-dependent objects:

* `R1N N := Σ_{ρ∈zetaZerosN N} (m_ρ/(Lρ))·Φ(1+ρ)`;
* `R1N_target : ‖R1N N‖/(N/L) → 0`, **unconditionally** from the approved zero axioms
  (`zeta_zero_VK_region`, `zeta_zero_count_RvM`) through `zeta_zero_exp_saving_tendsto`;
* `V31_sub_R1N_eq_sum_zeroResidueCoeffN`: `V31 - R1N = Σ_j κ(j)·(convDiag − zeroResidueCoeffN)`.
-/

noncomputable section

open Filter Topology

namespace Goldbach

/-- The `N`-dependent residue sum `R₁^{(N)} = Σ_{ρ∈zetaZerosN N} (m_ρ/(Lρ))·Φ(1+ρ)`. -/
noncomputable def R1N (N : ℕ) : ℂ :=
  ∑ ρ ∈ zetaZerosN N, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * residuePhi N (1 + ρ)

lemma R1N_eq_kappa_zero_sum (N : ℕ) :
    R1N N = ∑ ρ ∈ zetaZerosN N, ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
      ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (kappa N k : ℂ) *
        ((N : ℂ) + (k : ℂ)) ^ ρ := by
  simp only [R1N, residuePhi]
  apply Finset.sum_congr rfl
  intro ρ hρ
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [show (1 + ρ) - 1 = ρ by ring]
  ring

lemma R1N_eq_kappa_swapped (N : ℕ) :
    R1N N = ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
      (kappa N k : ℂ) * ∑ ρ ∈ zetaZerosN N,
        ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * ((N : ℂ) + (k : ℂ)) ^ ρ := by
  rw [R1N_eq_kappa_zero_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ρ hρ
  ring

/-- `V31 - R1^{(N)}` as a single termwise-difference sum over `j in Icc (2-N) N`. -/
lemma V31_sub_R1N_eq_sum (N : ℕ) (hN : 2 ≤ N) :
    V31 N - R1N N = ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
      (kappa N j : ℂ) * (rConv N j - ∑ ρ ∈ zetaZerosN N,
        ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * ((N : ℂ) + (j : ℂ)) ^ ρ) := by
  rw [V31_eq_sum_Icc N hN, R1N_eq_kappa_swapped, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_sub]

/-- `zeroResidueCoeffN` at the index `N + j` in the `(N + j)^ρ` form. -/
lemma zeroResidueCoeffN_toNat (N : ℕ) (j : ℤ) (h : (0 : ℤ) ≤ (N : ℤ) + j) :
    zeroResidueCoeffN N ((N : ℤ) + j).toNat
      = ∑ ρ ∈ zetaZerosN N, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * ((N : ℂ) + (j : ℂ)) ^ ρ := by
  unfold zeroResidueCoeffN
  have hcast : ((((N : ℤ) + j).toNat : ℕ) : ℂ) = (N : ℂ) + (j : ℂ) := by
    have h3 : ((((N : ℤ) + j).toNat : ℕ) : ℤ) = (N : ℤ) + j := Int.toNat_of_nonneg h
    have h4 : ((((N : ℤ) + j).toNat : ℕ) : ℂ) = ((((N : ℤ) + j).toNat : ℕ) : ℤ) := by push_cast; ring
    rw [h4, h3]; push_cast; ring
  rw [hcast]


lemma R1N_term_le (N : ℕ) (hN : 2 < N) (hP : 2 * paramP N * paramP N ≤ (N : ℝ))
    (ρ : ℂ) (hρre : 0 < ρ.re) (hρlt : ρ.re < 1) :
    ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ) * residuePhi N (1 + ρ)‖ * (logN N) / (N : ℝ)
      ≤ (4 * ‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖)
          * (paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 - ρ.re))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := by
    unfold logN
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hρne : ρ ≠ 0 := by
    intro h
    rw [h] at hρre
    simp at hρre
  have hnormρ : 0 < ‖ρ‖ := norm_pos_iff.mpr hρne
  have hLne : (logN N : ℂ) ≠ 0 := by exact_mod_cast hLpos.ne'
  have hs : (1 : ℝ) ≤ (1 + ρ).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hΦ := residuePhi_norm_le_P N (1 + ρ) hs hP
  have hre : (1 + ρ).re - 1 = ρ.re := by
    simp only [Complex.add_re, Complex.one_re]
    ring
  rw [hre] at hΦ
  have hK2 := one_add_PhiConst_le N (by omega : 2 ≤ N)
  have hnorm_ratio : ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)‖
      = ‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖) := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos]
  rw [norm_mul, hnorm_ratio]
  have hcoef : (0 : ℝ) ≤ ‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖) :=
    div_nonneg (norm_nonneg _) (mul_pos hLpos hnormρ).le
  have hstep : ‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖) * ‖residuePhi N (1 + ρ)‖ * logN N / (N : ℝ)
      ≤ ‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖)
          * ((2 * (N : ℝ)) ^ (ρ.re)
              * (2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) * logN N / (N : ℝ) := by
    apply div_le_div_of_nonneg_right _ hNpos.le
    apply mul_le_mul_of_nonneg_right _ hLpos.le
    exact mul_le_mul_of_nonneg_left (hΦ.trans (mul_le_mul_of_nonneg_left hK2
      (Real.rpow_nonneg (by positivity) _))) hcoef
  refine hstep.trans ?_
  have h2pow : (2 * (N : ℝ)) ^ (ρ.re) = 2 ^ (ρ.re) * (N : ℝ) ^ (ρ.re) :=
    Real.mul_rpow (by norm_num) hNpos.le
  have h2le : (2 : ℝ) ^ (ρ.re) ≤ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (le_of_lt hρlt)
    simpa using h
  have hNpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (ρ.re) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) hρre.le
  have hneg : (N : ℝ) ^ (-(1 - ρ.re)) = (N : ℝ) ^ (ρ.re - 1) := by
    congr 1
    ring
  rw [hneg]
  have hNrpow2 : (N : ℝ) ^ (ρ.re - 1) = (N : ℝ) ^ (ρ.re) / (N : ℝ) := by
    rw [Real.rpow_sub hNpos, Real.rpow_one]
  rw [hNrpow2, h2pow]
  have hLHS_eq : ‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖)
      * (2 ^ (ρ.re) * (N : ℝ) ^ (ρ.re)
          * (2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) * logN N / (N : ℝ)
      = (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖)
        * (paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
        * ((2:ℝ) * (2:ℝ) ^ (ρ.re)) * ((N : ℝ) ^ (ρ.re) / (N : ℝ)) := by
    field_simp [hLpos.ne', hNpos.ne']
    try ring
  rw [hLHS_eq]
  rw [show (4 * ‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖)
      = 4 * (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) from by rw [mul_div_assoc]]
  have hA0 : (0 : ℝ) ≤ ‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖ := div_nonneg (norm_nonneg _) hnormρ.le
  have hP0 : (0 : ℝ) ≤ paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 :=
    mul_nonneg (paramP_pos N).le (sq_nonneg _)
  have hXN0 : (0 : ℝ) ≤ (N : ℝ) ^ (ρ.re) / (N : ℝ) :=
    div_nonneg (le_trans (by norm_num : (0:ℝ) ≤ 1) hNpow_ge1) hNpos.le
  have hcoord : (2:ℝ) * (2:ℝ) ^ (ρ.re) ≤ 4 := by nlinarith [h2le]
  calc (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖)
        * (paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
        * ((2:ℝ) * (2:ℝ) ^ (ρ.re)) * ((N : ℝ) ^ (ρ.re) / (N : ℝ))
      ≤ (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖)
        * (paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
        * 4 * ((N : ℝ) ^ (ρ.re) / (N : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ hXN0
        exact mul_le_mul_of_nonneg_left hcoord (mul_nonneg hA0 hP0)
      _ = 4 * (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖)
        * (paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 * ((N : ℝ) ^ (ρ.re) / (N : ℝ))) := by
        ring

lemma V31_sub_R1N_eq_sum_convDiag (N : ℕ) (hN : 2 ≤ N) :
    V31 N - R1N N = ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
      (kappa N j : ℂ) * (convDiag N (((N : ℤ) + j).toNat)
        - ∑ ρ ∈ zetaZerosN N,
            ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * ((N : ℂ) + (j : ℂ)) ^ ρ) := by
  rw [V31_sub_R1N_eq_sum N hN]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Icc] at hj
  have hnonneg : (0 : ℤ) ≤ (N : ℤ) + j := by omega
  have hcast : ((((N : ℤ) + j).toNat : ℤ)) = (N : ℤ) + j := Int.toNat_of_nonneg hnonneg
  have h2 : 2 ≤ ((N : ℤ) + j).toNat := by omega
  have h := rConv_eq_convDiag N (((N : ℤ) + j).toNat) h2
  have hj' : (((((N : ℤ) + j).toNat : ℤ) - (N : ℤ))) = j := by omega
  have hr : rConv N j = convDiag N (((N : ℤ) + j).toNat) := by
    rw [← hj']
    have hidx : ((N : ℤ) + ((((N : ℤ) + j).toNat : ℤ) - (N : ℤ))).toNat
        = ((N : ℤ) + j).toNat := by
      rw [show (N : ℤ) + ((((N : ℤ) + j).toNat : ℤ) - (N : ℤ))
          = (((N : ℤ) + j).toNat : ℤ) by ring]
      omega
    rw [hidx]
    exact h
  rw [hr]

/-- `log(N+1) ≤ 2 log N` for `N ≥ 3`. -/
lemma log_succ_le_two_logN {N : ℕ} (hN : 3 ≤ N) :
    Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hle : ((N + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by push_cast; nlinarith
  have h := Real.log_le_log (by positivity) hle
  rw [Real.log_pow] at h
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [h2] at h
  exact h

/-- Eventually `3 ≤ T(N)` and `log T(N) ≤ 2 log N`. -/
lemma eventually_zetaHeight_bounds :
    ∀ᶠ N : ℕ in atTop, 3 ≤ zetaHeight N ∧ Real.log (zetaHeight N) ≤ 2 * Real.log (N : ℝ) := by
  filter_upwards [eventually_zetaEps_le_one, eventually_ge_atTop 3] with N hε1 hN3
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hlog1 : 1 < Real.log (N : ℝ) := zetaN_one_lt_log hNr
  have hLnn : 0 ≤ Real.log (N : ℝ) := by linarith
  have hε0 : 0 ≤ zetaEps N := zetaEps_nonneg hlog1.le
  refine ⟨le_trans hNr (zetaHeight_ge_N hN1 hε0), ?_⟩
  rw [log_zetaHeight (by linarith : (0 : ℝ) < N)]
  have h1 : zetaEps N * Real.log (N : ℝ) ≤ 1 * Real.log (N : ℝ) :=
    mul_le_mul_of_nonneg_right hε1 hLnn
  have h2 : (1 + zetaEps N) * Real.log (N : ℝ)
      = Real.log (N : ℝ) + zetaEps N * Real.log (N : ℝ) := by ring
  linarith

/-- **Paper Theorem 19.3 for the truncated zero set:** `R₁^{(N)} = o(N/L)`, unconditionally from the
approved zero axioms (no fixed height and no extra critical-strip hypothesis). -/
theorem R1N_target (hVK_ax : ZetaZeroVKRegion) :
    Tendsto (fun N : ℕ => ‖R1N N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  obtain ⟨c0, δ0, hc0, hδ0, hVK⟩ := zetaZerosUpTo_VK_uniform hVK_ax
  obtain ⟨K, hK, hKb⟩ := zeta_zero_weight_sum_le zeta_zero_count_RvM_proved
  have hsave := zeta_zero_exp_saving_tendsto c0 δ0 hc0 hδ0 zetaHeight
    eventually_zetaHeight_bounds 4
  have hbound : Tendsto (fun N : ℕ => 144 * K * (Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ))
      * (Real.log (N : ℝ)) ^ (4 : ℝ)
      * Real.exp (-(min δ0 (c0 / vkF (zetaHeight N))) * Real.log (N : ℝ)))) atTop (nhds 0) := by
    have h := hsave.const_mul (144 * K)
    rw [mul_zero] at h
    exact h
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [eventually_ge_atTop 3, paramP_sq_le_eventually,
    eventually_zetaHeight_bounds] with N hN3 hP hTb
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hL1 : 1 < logN N := zetaN_one_lt_log hNr
  have hLpos : 0 < logN N := by linarith
  have hTb2 : Real.log (zetaHeight N) ≤ 2 * logN N := hTb.2
  obtain ⟨δN, hδN⟩ : ∃ δN : ℝ, δN = min δ0 (c0 / vkF (zetaHeight N)) := ⟨_, rfl⟩
  have hzero : ∀ ρ ∈ zetaZerosN N, ρ.re ≤ 1 - δN := fun ρ hρ => by
    rw [hδN]; exact hVK (zetaHeight N) hTb.1 ρ hρ
  have hterm : ∀ ρ ∈ zetaZerosN N,
      ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ) * residuePhi N (1 + ρ)‖ * logN N / (N : ℝ)
        ≤ (4 * (zetaMultNat ρ : ℝ) / ‖ρ‖)
          * (paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 * (N : ℝ) ^ (-δN)) := by
    intro ρ hρ
    have hstrip := zetaZerosUpTo_subset_strip (zetaHeight N) ρ hρ
    have h := R1N_term_le N (by omega) hP ρ hstrip.1 hstrip.2
    have hmult : ‖(zetaZeroMult ρ : ℂ)‖ = (zetaMultNat ρ : ℝ) := by
      unfold zetaZeroMult
      rw [Int.cast_natCast, Complex.norm_natCast]
    rw [hmult] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (paramP_pos N).le (sq_nonneg _))
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hzero ρ hρ])
  have hsumR : ‖R1N N‖ / ((N : ℝ) / logN N)
      ≤ ∑ ρ ∈ zetaZerosN N, (4 * (zetaMultNat ρ : ℝ) / ‖ρ‖)
          * (paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 * (N : ℝ) ^ (-δN)) := by
    have hmp : ‖R1N N‖ / ((N : ℝ) / logN N) = ‖R1N N‖ * logN N / (N : ℝ) := by
      field_simp
    have hR : ‖R1N N‖ ≤ ∑ ρ ∈ zetaZerosN N,
        ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ) * residuePhi N (1 + ρ)‖ := by
      unfold R1N
      exact norm_sum_le _ _
    rw [hmp]
    calc ‖R1N N‖ * logN N / (N : ℝ)
        ≤ (∑ ρ ∈ zetaZerosN N,
            ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ) * residuePhi N (1 + ρ)‖)
            * logN N / (N : ℝ) := by
          apply div_le_div_of_nonneg_right _ hNpos.le
          exact mul_le_mul_of_nonneg_right hR hLpos.le
      _ = ∑ ρ ∈ zetaZerosN N,
            ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ) * residuePhi N (1 + ρ)‖
              * logN N / (N : ℝ) := by
          rw [Finset.sum_mul, Finset.sum_div]
      _ ≤ _ := Finset.sum_le_sum hterm
  have hW : ∑ ρ ∈ zetaZerosN N, ((zetaMultNat ρ : ℝ) / ‖ρ‖) ≤ 4 * K * (logN N) ^ 2 := by
    have h := hKb (zetaHeight N) (by linarith [hTb.1])
    have hlogT0 : 0 ≤ Real.log (zetaHeight N) := Real.log_nonneg (by linarith [hTb.1])
    have hsq : (Real.log (zetaHeight N)) ^ 2 ≤ (2 * logN N) ^ 2 := by nlinarith
    have hdef : zetaWeightSum (zetaHeight N)
        = ∑ ρ ∈ zetaZerosN N, ((zetaMultNat ρ : ℝ) / ‖ρ‖) := rfl
    rw [← hdef]
    nlinarith [mul_le_mul_of_nonneg_left hsq hK.le]
  have hQ : (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ 9 * (logN N) ^ 2 := by
    have h1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * logN N := log_succ_le_two_logN hN3
    have h0 : 0 ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
      apply Real.log_nonneg
      have : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact this
    have h2 : 1 + Real.log ((N + 1 : ℕ) : ℝ) ≤ 3 * logN N := by linarith
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * logN N - (1 + Real.log ((N + 1 : ℕ) : ℝ)))
      (by linarith : (0 : ℝ) ≤ 3 * logN N + (1 + Real.log ((N + 1 : ℕ) : ℝ)))]
  have hP' : paramP N = Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) := rfl
  have hNexp : (N : ℝ) ^ (-δN) = Real.exp (-δN * Real.log (N : ℝ)) := by
    rw [Real.rpow_def_of_pos hNpos]
    congr 1
    ring
  have hL4 : (Real.log (N : ℝ)) ^ (4 : ℝ) = (Real.log (N : ℝ)) ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hK0 : 0 ≤ K := hK.le
  have hX0 : 0 ≤ paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 * (N : ℝ) ^ (-δN) :=
    mul_nonneg (mul_nonneg (paramP_pos N).le (sq_nonneg _)) (Real.rpow_nonneg hNpos.le _)
  have hnonneg : 0 ≤ ‖R1N N‖ / ((N : ℝ) / logN N) :=
    div_nonneg (norm_nonneg _) (div_nonneg hNpos.le hLpos.le)
  rw [Real.norm_of_nonneg hnonneg, ← hδN]
  calc ‖R1N N‖ / ((N : ℝ) / logN N)
      ≤ ∑ ρ ∈ zetaZerosN N, (4 * (zetaMultNat ρ : ℝ) / ‖ρ‖)
          * (paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 * (N : ℝ) ^ (-δN)) := hsumR
    _ = (4 * (paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 * (N : ℝ) ^ (-δN)))
          * ∑ ρ ∈ zetaZerosN N, ((zetaMultNat ρ : ℝ) / ‖ρ‖) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ρ _
        ring
    _ ≤ (4 * (paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 * (N : ℝ) ^ (-δN)))
          * (4 * K * (logN N) ^ 2) :=
        mul_le_mul_of_nonneg_left hW (mul_nonneg (by norm_num) hX0)
    _ ≤ 144 * K * (Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) * (Real.log (N : ℝ)) ^ (4 : ℝ)
          * Real.exp (-δN * Real.log (N : ℝ))) := by
        rw [hP', hNexp, hL4]
        unfold logN
        have hP0 : 0 ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) := (Real.exp_pos _).le
        have hE0 : 0 ≤ Real.exp (-δN * Real.log (N : ℝ)) := (Real.exp_pos _).le
        calc 4 * (Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
                * Real.exp (-δN * Real.log (N : ℝ))) * (4 * K * (Real.log (N : ℝ)) ^ 2)
            = (16 * K * (Real.log (N : ℝ)) ^ 2 * Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ))
                * Real.exp (-δN * Real.log (N : ℝ))) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
              ring
          _ ≤ (16 * K * (Real.log (N : ℝ)) ^ 2 * Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ))
                * Real.exp (-δN * Real.log (N : ℝ))) * (9 * (Real.log (N : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left hQ
                (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0)
                  (sq_nonneg _)) hP0) hE0)
          _ = 144 * K * (Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) * (Real.log (N : ℝ)) ^ 4
                * Real.exp (-δN * Real.log (N : ℝ))) := by ring

/-- **`V31 − R1^{(N)}` in the `zeroResidueCoeffN` form.** The `N`-dependent residue layer is
`convDiag − zeroResidueCoeffN`, summed against `κ`. -/
theorem V31_sub_R1N_eq_sum_zeroResidueCoeffN (N : ℕ) (hN : 2 ≤ N) :
    V31 N - R1N N = ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
      (kappa N j : ℂ) * (convDiag N (((N : ℤ) + j).toNat)
        - zeroResidueCoeffN N (((N : ℤ) + j).toNat)) := by
  rw [V31_sub_R1N_eq_sum_convDiag N hN]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Icc] at hj
  have hnonneg : (0 : ℤ) ≤ (N : ℤ) + j := by omega
  rw [zeroResidueCoeffN_toNat N j hnonneg]

/-- The normalizing denominator `N / log N` is nonnegative. -/
lemma zetaRes_den_nonneg (N : ℕ) : 0 ≤ (N : ℝ) / logN N := by
  unfold logN
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  · exact div_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast h))

/-- Adding a `o(N/L)` perturbation does not change the `o(N/L)` property. -/
lemma tendsto_norm_div_add_iff {f g : ℕ → ℂ}
    (hg : Tendsto (fun N : ℕ => ‖g N‖ / ((N : ℝ) / logN N)) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ‖f N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) ↔
      Tendsto (fun N : ℕ => ‖f N + g N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  constructor
  · intro hf
    refine squeeze_zero (fun N => div_nonneg (norm_nonneg _) (zetaRes_den_nonneg N))
      (fun N => ?_) (by simpa using hf.add hg)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (norm_add_le _ _) (zetaRes_den_nonneg N)
  · intro hfg
    refine squeeze_zero (fun N => div_nonneg (norm_nonneg _) (zetaRes_den_nonneg N))
      (fun N => ?_) (by simpa using hfg.add hg)
    have h1 : ‖f N‖ ≤ ‖f N + g N‖ + ‖g N‖ := by
      have := norm_sub_le (f N + g N) (g N)
      simpa using this
    rw [← add_div]
    exact div_le_div_of_nonneg_right h1 (zetaRes_den_nonneg N)

/-- **The two forms of the `(3,1)` Perron interface agree.**  Since `R₁ - R₁^{(N)} = o(N/L)`
(both are `o(N/L)` unconditionally), stating `Vmin_31_perron_axiom` with the `N`-dependent residue
`R1N` is logically equivalent to the current statement with the fixed-box `R1`. -/
theorem Vmin_31_R1_iff_R1N (hVK_ax : ZetaZeroVKRegion) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
        atTop (nhds 0) ↔
      Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1N N‖ / ((N : ℝ) / logN N))
        atTop (nhds 0) := by
  have hR1 := R1_target zeta_zeros_critical_strip
  have hdiff : Tendsto (fun N : ℕ => ‖R1 N - R1N N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    refine squeeze_zero (fun N => div_nonneg (norm_nonneg _) (zetaRes_den_nonneg N))
      (fun N => ?_) (by simpa using hR1.add (R1N_target hVK_ax))
    rw [← add_div]
    exact div_le_div_of_nonneg_right (norm_sub_le _ _) (zetaRes_den_nonneg N)
  have key := tendsto_norm_div_add_iff (f := fun N : ℕ => VminComp (majorArcs N) N 3 1 - R1 N)
    hdiff
  simp only [sub_add_sub_cancel] at key
  exact key

end Goldbach
