import Goldbach.Chapter18_PoleCancellation
import Goldbach.ZetaRvM

/-!
# Step 2 (A2): the N-dependent zero truncation `T(N) = N^{1+ε}`

Paper §18.5 / §19.3: the zeros are truncated at height `T(N) = N^{1+ε}` with
`ε = L^{-3/4} log L`, `L = log N`.  The zero-free region then gives the saving
`N^{-δ(T)}` with `δ(T)·L ≍ L^{1/3}/(log L)^{1/3}` (`zetaFac L` below).

The existing chain still uses the fixed finite set `zetaZeros` (height `zetaTruncRadius = 20`).
This module builds the **N-dependent** zero residue layer `zeroResidueCoeffN` and proves the paper's
shape for it, using only the two approved zero axioms (`zeta_zero_VK_region`,
`zeta_zero_count_RvM`) through `zetaZerosUpTo_VK_uniform` and `zeta_zero_weight_sum_le`.

Main result: `zeroResidueN_paperShape`.
-/

noncomputable section

open Filter Topology

namespace Goldbach

/-- `ε_N = (log N)^{-3/4} · log log N` (paper §18.5). -/
def zetaEps (N : ℕ) : ℝ := Real.log (N : ℝ) ^ (-(3 / 4 : ℝ)) * Real.log (Real.log (N : ℝ))

/-- The paper's truncation height `T(N) = N^{1+ε_N}`. -/
def zetaHeight (N : ℕ) : ℝ := (N : ℝ) ^ (1 + zetaEps N)

/-- The N-dependent truncated zero set `zetaZerosUpTo (T(N))`. -/
def zetaZerosN (N : ℕ) : Finset ℂ := zetaZerosUpTo (zetaHeight N)

/-- The paper's saving scale `zetaFac L = L^{1/3}/(log L)^{1/3}`, so that `δ(T)·L ≍ zetaFac L`. -/
def zetaFac (L : ℝ) : ℝ := L ^ (1 / 3 : ℝ) / Real.log L ^ (1 / 3 : ℝ)

/-- The N-dependent zero residue `Z_N(M) = Σ_{ρ ∈ zetaZerosN N} (m_ρ/(L ρ)) M^ρ`, `L = log N`. -/
def zeroResidueCoeffN (N M : ℕ) : ℂ :=
  ∑ ρ ∈ zetaZerosN N, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (M : ℂ) ^ ρ

/-! ### Elementary facts -/

lemma zetaN_one_lt_log {y : ℝ} (hy : 3 ≤ y) : 1 < Real.log y := by
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hy
  linarith [Real.log_three_gt_d9]

lemma zetaFac_nonneg {L : ℝ} (hL : 3 ≤ L) : 0 ≤ zetaFac L := by
  unfold zetaFac
  have hl := zetaN_one_lt_log hL
  exact div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)

lemma zetaFac_le_rpow {L : ℝ} (hL : 3 ≤ L) : zetaFac L ≤ L ^ (1 / 3 : ℝ) := by
  unfold zetaFac
  have hl := zetaN_one_lt_log hL
  exact div_le_self (Real.rpow_nonneg (by linarith) _)
    (Real.one_le_rpow hl.le (by norm_num))

/-- `zetaFac L = L / X` with `X = L^{2/3} (log L)^{1/3}`. -/
lemma zetaFac_eq_div {L : ℝ} (hL : 3 ≤ L) :
    zetaFac L = L / (L ^ (2 / 3 : ℝ) * Real.log L ^ (1 / 3 : ℝ)) := by
  have hLpos : 0 < L := by linarith
  have hl := zetaN_one_lt_log hL
  have hlpos : 0 < Real.log L ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hsplit : L ^ (1 / 3 : ℝ) * L ^ (2 / 3 : ℝ) = L := by
    rw [← Real.rpow_add hLpos]; norm_num
  unfold zetaFac
  rw [div_eq_div_iff hlpos.ne' (by positivity)]
  calc L ^ (1 / 3 : ℝ) * (L ^ (2 / 3 : ℝ) * Real.log L ^ (1 / 3 : ℝ))
      = (L ^ (1 / 3 : ℝ) * L ^ (2 / 3 : ℝ)) * Real.log L ^ (1 / 3 : ℝ) := by ring
    _ = L * Real.log L ^ (1 / 3 : ℝ) := by rw [hsplit]

/-- **Gap-times-L bound.**  For `T ≥ 3` with `log T ≤ 2L`, `L ≥ 3`:
`min(δ₀, c₀/4) · zetaFac L ≤ min(δ₀, c₀/f(T)) · L`. -/
lemma gap_mul_ge {c0 δ0 T L : ℝ} (hc0 : 0 < c0) (hδ0 : 0 < δ0) (hT3 : 3 ≤ T)
    (hTlog : Real.log T ≤ 2 * L) (hL3 : 3 ≤ L) :
    min δ0 (c0 / 4) * zetaFac L ≤ min δ0 (c0 / vkF T) * L := by
  have hLpos : 0 < L := by linarith
  have hl := zetaN_one_lt_log hL3
  have hm : 0 < min δ0 (c0 / 4) := lt_min hδ0 (by linarith)
  have hvkpos : 0 < vkF T := vkF_pos hT3
  have hLa : (2 : ℝ) ≤ L := by linarith
  have hvk := vkF_le_four hT3 hTlog hLa
  set X : ℝ := L ^ (2 / 3 : ℝ) * Real.log L ^ (1 / 3 : ℝ) with hX_def
  have hX1 : 1 ≤ X :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith) (by norm_num))
      (Real.one_le_rpow hl.le (by norm_num))
  have hXpos : 0 < X := by linarith
  have hvk' : vkF T ≤ 4 * X := by
    calc vkF T ≤ 4 * L ^ (2 / 3 : ℝ) * Real.log L ^ (1 / 3 : ℝ) := hvk
      _ = 4 * X := by rw [hX_def]; ring
  have hd1 : min δ0 (c0 / 4) / X ≤ min δ0 (c0 / vkF T) := by
    refine le_min ?_ ?_
    · exact (div_le_self hm.le hX1).trans (min_le_left _ _)
    · calc min δ0 (c0 / 4) / X ≤ (c0 / 4) / X :=
            div_le_div_of_nonneg_right (min_le_right _ _) hXpos.le
        _ = c0 / (4 * X) := by rw [div_div]
        _ ≤ c0 / vkF T := div_le_div_of_nonneg_left hc0.le hvkpos hvk'
  rw [zetaFac_eq_div hL3, ← hX_def]
  have : min δ0 (c0 / 4) * (L / X) = min δ0 (c0 / 4) / X * L := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right hd1 hLpos.le

/-! ### The height `T(N)` -/

lemma eventually_zetaEps_le_one : ∀ᶠ N : ℕ in atTop, zetaEps N ≤ 1 := by
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ L : ℝ in atTop, Real.log L ^ (1 : ℝ) / L ^ (3 / 4 : ℝ) ≤ 1 := by
    have h := (isLittleO_log_rpow_rpow_atTop (r := 1) (by norm_num : (0 : ℝ) < 3 / 4)).tendsto_div_nhds_zero
    exact h.eventually (Iic_mem_nhds zero_lt_one)
  filter_upwards [hL.eventually hev, hL.eventually_ge_atTop 1] with N hN hN1
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have h' := hN
  rw [Real.rpow_one] at h'
  unfold zetaEps
  rw [Real.rpow_neg hLpos.le]
  calc (Real.log (N : ℝ) ^ (3 / 4 : ℝ))⁻¹ * Real.log (Real.log (N : ℝ))
      = Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) ^ (3 / 4 : ℝ) := by ring
    _ ≤ 1 := h'

lemma zetaEps_nonneg {N : ℕ} (hN : 1 ≤ Real.log (N : ℝ)) : 0 ≤ zetaEps N := by
  unfold zetaEps
  exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg hN)

lemma log_zetaHeight {N : ℕ} (hN : 0 < (N : ℝ)) :
    Real.log (zetaHeight N) = (1 + zetaEps N) * Real.log (N : ℝ) := by
  unfold zetaHeight
  rw [Real.log_rpow hN]

lemma zetaHeight_ge_N {N : ℕ} (hN1 : (1 : ℝ) ≤ N) (hε : 0 ≤ zetaEps N) :
    (N : ℝ) ≤ zetaHeight N := by
  unfold zetaHeight
  calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (N : ℝ) ^ (1 + zetaEps N) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

/-! ### The residue estimate -/

/-- `M^{1-δ} ≤ 2N · e^{-δ log N}` for `1 ≤ M ≤ 2N`, `0 ≤ δ ≤ 1/2`. -/
lemma rpow_one_sub_le {N M : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hN : (1 : ℝ) ≤ N)
    (hM1 : (1 : ℝ) ≤ M) (hMN : (M : ℝ) ≤ 2 * (N : ℝ)) :
    (M : ℝ) ^ (1 - δ) ≤ 2 * (N : ℝ) * Real.exp (-(δ * Real.log (N : ℝ))) := by
  have hM0 : (0 : ℝ) ≤ M := by linarith
  have hNpos : 0 < (N : ℝ) := by linarith
  have h1 : (M : ℝ) ^ (1 - δ) ≤ (2 * (N : ℝ)) ^ (1 - δ) :=
    Real.rpow_le_rpow hM0 hMN (by linarith)
  have h2 : (2 * (N : ℝ)) ^ (1 - δ) = (2 : ℝ) ^ (1 - δ) * (N : ℝ) ^ (1 - δ) :=
    Real.mul_rpow (by norm_num) hNpos.le
  have h3 : (2 : ℝ) ^ (1 - δ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 - δ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have h4 : (N : ℝ) ^ (1 - δ) = (N : ℝ) * Real.exp (-(δ * Real.log (N : ℝ))) := by
    rw [Real.rpow_def_of_pos hNpos, show Real.log (N : ℝ) * (1 - δ)
        = Real.log (N : ℝ) + -(δ * Real.log (N : ℝ)) by ring, Real.exp_add, Real.exp_log hNpos]
  have h5 : (0 : ℝ) ≤ (N : ℝ) ^ (1 - δ) := Real.rpow_nonneg hNpos.le _
  calc (M : ℝ) ^ (1 - δ) ≤ (2 * (N : ℝ)) ^ (1 - δ) := h1
    _ = (2 : ℝ) ^ (1 - δ) * (N : ℝ) ^ (1 - δ) := h2
    _ ≤ 2 * (N : ℝ) ^ (1 - δ) := mul_le_mul_of_nonneg_right h3 h5
    _ = 2 * (N : ℝ) * Real.exp (-(δ * Real.log (N : ℝ))) := by rw [h4]; ring

/-- Termwise bound: each zero contributes at most `(m_ρ/‖ρ‖)/L · M^{1-δ}` when `Re ρ ≤ 1-δ`. -/
lemma zeroTerm_norm_le (N M : ℕ) {ρ : ℂ} {δ : ℝ} (hM1 : (1 : ℝ) ≤ M)
    (hLnn : 0 ≤ logN N) (hρre : ρ.re ≤ 1 - δ) :
    ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (M : ℂ) ^ ρ‖
      ≤ ((zetaMultNat ρ : ℝ) / ‖ρ‖) / logN N * (M : ℝ) ^ (1 - δ) := by
  have hMpos : 0 < M := by
    have : (0 : ℝ) < M := by linarith
    exact_mod_cast this
  have hmult : ‖(zetaZeroMult ρ : ℂ)‖ = (zetaMultNat ρ : ℝ) := by
    unfold zetaZeroMult
    rw [Int.cast_natCast, Complex.norm_natCast]
  have hre : (M : ℝ) ^ ρ.re ≤ (M : ℝ) ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hM1 hρre
  rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos hMpos, hmult,
    Complex.norm_real, Real.norm_of_nonneg hLnn]
  have hnn : 0 ≤ (zetaMultNat ρ : ℝ) / (logN N * ‖ρ‖) := by
    apply div_nonneg (Nat.cast_nonneg _)
    exact mul_nonneg hLnn (norm_nonneg _)
  calc (zetaMultNat ρ : ℝ) / (logN N * ‖ρ‖) * (M : ℝ) ^ ρ.re
      ≤ (zetaMultNat ρ : ℝ) / (logN N * ‖ρ‖) * (M : ℝ) ^ (1 - δ) :=
        mul_le_mul_of_nonneg_left hre hnn
    _ = ((zetaMultNat ρ : ℝ) / ‖ρ‖) / logN N * (M : ℝ) ^ (1 - δ) := by ring

/-! ### The N-dependent zero residue: paper shape -/

/-- **Paper-shape zero residue for the N-dependent truncation `T(N) = N^{1+ε}`.**
`‖Z_N(M)‖ ≤ C L^C · N · exp(-c · zetaFac L)` for `1 ≤ M ≤ 2N`, eventually in `N`.
Depends only on the two approved zero axioms `zeta_zero_VK_region` and `zeta_zero_count_RvM`
(no fixed height). -/
theorem zeroResidueN_paperShape (hVK_ax : ZetaZeroVKRegion) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ 2 * (N : ℝ) →
      ‖zeroResidueCoeffN N M‖
        ≤ C * (logN N) ^ C * ((N : ℝ) * Real.exp (-(c * zetaFac (logN N)))) := by
  obtain ⟨c0, δ0, hc0, hδ0, hVK⟩ := zetaZerosUpTo_VK_uniform hVK_ax
  obtain ⟨K, hK, hKb⟩ := zeta_zero_weight_sum_le zeta_zero_count_RvM_proved
  have hm : 0 < min δ0 (c0 / 4) := lt_min hδ0 (by linarith)
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : ∀ᶠ N : ℕ in atTop, min δ0 (c0 / 4) ≤ (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) :=
    hL.eventually ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).eventually_ge_atTop _)
  refine ⟨min δ0 (c0 / 4) / 2, max (8 * K) 1, by positivity, by positivity, ?_⟩
  filter_upwards [hL.eventually_ge_atTop 3, eventually_zetaEps_le_one,
    eventually_ge_atTop 3, hpow] with N hL3 hε1 hN3 hpowN
  intro M hM1 hMN
  have hM1r : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hLpos : 0 < logN N := by
    show 0 < Real.log (N : ℝ)
    linarith
  have hLnn : 0 ≤ logN N := hLpos.le
  have hL1 : (1 : ℝ) ≤ logN N := by
    show 1 ≤ Real.log (N : ℝ)
    linarith
  have hL3' : (3 : ℝ) ≤ logN N := by
    show 3 ≤ Real.log (N : ℝ)
    exact hL3
  have hε0 : 0 ≤ zetaEps N := zetaEps_nonneg (by linarith)
  have hT_ge : (N : ℝ) ≤ zetaHeight N := zetaHeight_ge_N hN1 hε0
  have hT3 : 3 ≤ zetaHeight N := le_trans hNr hT_ge
  have hTlog : Real.log (zetaHeight N) ≤ 2 * logN N := by
    have hlogT : Real.log (zetaHeight N) = (1 + zetaEps N) * logN N := by
      rw [log_zetaHeight (by linarith : (0 : ℝ) < N)]
      rfl
    rw [hlogT]
    have h1 : zetaEps N * logN N ≤ 1 * logN N := mul_le_mul_of_nonneg_right hε1 hLnn
    have h2 : (1 + zetaEps N) * logN N = logN N + zetaEps N * logN N := by ring
    linarith
  -- the uniform exponent δ' = min(δ_N, 1/2)
  obtain ⟨δ', hδ'def⟩ : ∃ δ' : ℝ, δ' = min (min δ0 (c0 / vkF (zetaHeight N))) (1 / 2) :=
    ⟨_, rfl⟩
  have hδ'0 : 0 ≤ δ' := by
    rw [hδ'def]
    exact le_min (le_min hδ0.le (div_nonneg hc0.le (vkF_pos hT3).le)) (by norm_num)
  have hδ'1 : δ' ≤ 1 / 2 := by rw [hδ'def]; exact min_le_right _ _
  have hδ'd : δ' ≤ min δ0 (c0 / vkF (zetaHeight N)) := by
    rw [hδ'def]; exact min_le_left _ _
  -- every zero of the truncated set lies to the left of `1 - δ'`
  have hzero : ∀ ρ ∈ zetaZerosN N, ρ.re ≤ 1 - δ' := by
    intro ρ hρ
    have h := hVK (zetaHeight N) hT3 ρ hρ
    linarith
  -- the saving δ' · L dominates (m/2) · zetaFac L
  have hgap := gap_mul_ge hc0 hδ0 hT3 hTlog hL3'
  have hfac := zetaFac_le_rpow hL3'
  have hm : 0 < min δ0 (c0 / 4) := lt_min hδ0 (by linarith)
  have hsplit : (logN N) ^ (2 / 3 : ℝ) * (logN N) ^ (1 / 3 : ℝ) = logN N := by
    rw [← Real.rpow_add hLpos]; norm_num
  have hmfac : min δ0 (c0 / 4) * zetaFac (logN N) ≤ logN N := by
    calc min δ0 (c0 / 4) * zetaFac (logN N)
        ≤ min δ0 (c0 / 4) * (logN N) ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hfac hm.le
      _ ≤ (logN N) ^ (2 / 3 : ℝ) * (logN N) ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right hpowN (Real.rpow_nonneg hLnn _)
      _ = logN N := hsplit
  have hfac0 : 0 ≤ zetaFac (logN N) := zetaFac_nonneg hL3'
  have hδL : min δ0 (c0 / 4) / 2 * zetaFac (logN N) ≤ δ' * logN N := by
    rcases le_total (min δ0 (c0 / vkF (zetaHeight N))) (1 / 2) with hle | hle
    · have hδeq : δ' = min δ0 (c0 / vkF (zetaHeight N)) := by
        rw [hδ'def]; exact min_eq_left hle
      rw [hδeq]
      have := hgap
      nlinarith
    · have hδeq : δ' = 1 / 2 := by
        rw [hδ'def]; exact min_eq_right hle
      rw [hδeq]
      nlinarith
  -- Riemann–von Mangoldt bound on the weighted zero sum
  have hW : zetaWeightSum (zetaHeight N) ≤ 4 * K * (logN N) ^ 2 := by
    have h := hKb (zetaHeight N) (by linarith)
    have hlogT0 : 0 ≤ Real.log (zetaHeight N) :=
      Real.log_nonneg (by linarith)
    have hsq : (Real.log (zetaHeight N)) ^ 2 ≤ (2 * logN N) ^ 2 := by
      nlinarith
    nlinarith
  -- termwise sum
  have hsum : ‖zeroResidueCoeffN N M‖
      ≤ zetaWeightSum (zetaHeight N) / logN N * (M : ℝ) ^ (1 - δ') := by
    unfold zeroResidueCoeffN
    refine (norm_sum_le _ _).trans ?_
    calc ∑ ρ ∈ zetaZerosN N, ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (M : ℂ) ^ ρ‖
        ≤ ∑ ρ ∈ zetaZerosN N, ((zetaMultNat ρ : ℝ) / ‖ρ‖) / logN N * (M : ℝ) ^ (1 - δ') :=
          Finset.sum_le_sum (fun ρ hρ => zeroTerm_norm_le N M hM1r hLnn (hzero ρ hρ))
      _ = (∑ ρ ∈ zetaZerosN N, (zetaMultNat ρ : ℝ) / ‖ρ‖) / logN N * (M : ℝ) ^ (1 - δ') := by
          rw [← Finset.sum_mul, ← Finset.sum_div]
      _ = zetaWeightSum (zetaHeight N) / logN N * (M : ℝ) ^ (1 - δ') := rfl
  -- W/L ≤ 4KL
  have hWL : zetaWeightSum (zetaHeight N) / logN N ≤ 4 * K * logN N := by
    rw [div_le_iff₀ hLpos]
    nlinarith [hW]
  have hpowbound := rpow_one_sub_le hδ'0 hδ'1 hN1 hM1r hMN
  have hpow_le : (M : ℝ) ^ (1 - δ') ≤ 2 * (N : ℝ) * Real.exp (-(δ' * logN N)) := hpowbound
  have hstep1 : zetaWeightSum (zetaHeight N) / logN N * (M : ℝ) ^ (1 - δ')
      ≤ 4 * K * logN N * (2 * (N : ℝ) * Real.exp (-(δ' * logN N))) := by
    apply mul_le_mul hWL hpow_le (Real.rpow_nonneg (by linarith) _)
    positivity
  -- exponential comparison
  have hexp : Real.exp (-(δ' * logN N))
      ≤ Real.exp (-(min δ0 (c0 / 4) / 2 * zetaFac (logN N))) :=
    Real.exp_le_exp.mpr (by linarith [hδL])
  have hNe : 0 ≤ 8 * K * logN N * (N : ℝ) := by positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = max (8 * K) 1 := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by rw [hC]; exact le_max_right _ _
  have hC8 : 8 * K ≤ C := by rw [hC]; exact le_max_left _ _
  have hLC : logN N ≤ (logN N) ^ C := by
    calc logN N = (logN N) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (logN N) ^ C := Real.rpow_le_rpow_of_exponent_le hL1 hC1
  have hCL : 8 * K * logN N ≤ C * (logN N) ^ C := by
    calc 8 * K * logN N ≤ C * logN N := mul_le_mul_of_nonneg_right hC8 hLnn
      _ ≤ C * (logN N) ^ C := mul_le_mul_of_nonneg_left hLC (by linarith)
  have hfinal : 4 * K * logN N * (2 * (N : ℝ) * Real.exp (-(δ' * logN N)))
      ≤ C * (logN N) ^ C * ((N : ℝ) * Real.exp (-(min δ0 (c0 / 4) / 2 * zetaFac (logN N)))) := by
    have hNexp : 0 ≤ (N : ℝ) := by linarith
    calc 4 * K * logN N * (2 * (N : ℝ) * Real.exp (-(δ' * logN N)))
        = (8 * K * logN N) * ((N : ℝ) * Real.exp (-(δ' * logN N))) := by ring
      _ ≤ (8 * K * logN N) * ((N : ℝ) * Real.exp (-(min δ0 (c0 / 4) / 2 * zetaFac (logN N)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hexp hNexp
      _ ≤ C * (logN N) ^ C * ((N : ℝ) * Real.exp (-(min δ0 (c0 / 4) / 2 * zetaFac (logN N)))) := by
          apply mul_le_mul_of_nonneg_right hCL
          exact mul_nonneg hNexp (Real.exp_pos _).le
  rw [← hC]
  exact hsum.trans (hstep1.trans hfinal)

end Goldbach
