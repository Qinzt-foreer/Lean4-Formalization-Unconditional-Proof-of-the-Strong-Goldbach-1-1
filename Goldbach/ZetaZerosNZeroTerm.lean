import Goldbach.ZetaZerosNPole
import Goldbach.ZetaZerosNResidual
import Goldbach.SwWeighted

/-!
# Step 2 (slice): the zero term `poleT6N_o` is proved (no new axiom)

`poleT6N N = −c₃ Σ_{ρ∈zetaZerosN N} m_ρ Φ(ρ)`.  Two inputs:

* **pointwise bound** (Ramanujan decomposition of `κ`, paper (17.1) and Cor. 17.2): for `k ≠ 0`,
  `|κ(k)| ≤ 2(P+1)/Q` (`abs_kappa_le_two_P_div_Q`), and `|κ(0)| ≤ 1`.  Summing the `k`-sum
  `Σ_k (N+k)^{β-1} ≤ (2N)^β (1 + log 2N)` for `0 ≤ β = Re s ≤ 1` gives
  `‖Φ(s)‖ ≤ N^{β-1} · (1 + 4P(P+1)(1+log 2N))`  (`residuePhi_norm_le_zero`).
  This is the `N^{β-1}` decay that the absolute bound needs; `residuePhi_norm_le` is only for `Re s ≥ 1`.
* **zero side**: the approved VK-uniform gap `zetaZerosUpTo_VK_uniform` and the approved zero
  count/weight bound `zeta_zero_weight_sum_le` (through `zeta_zero_exp_saving_tendsto`).

Together: `poleT6N_o_proved : poleT6N_o`.  No axiom is added or changed.
-/

noncomputable section

open Filter Topology

namespace Goldbach

/-- Reindex `k ↦ (N+k).toNat` on `Icc (2−N) N` into `Icc 1 (2N)` (nonnegative summands). -/
lemma sum_Icc_toNat_le (N : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), f (((N : ℤ) + k).toNat)
      ≤ ∑ n ∈ Finset.Icc 1 (2 * N), f n := by
  have hinj : Set.InjOn (fun k : ℤ => ((N : ℤ) + k).toNat)
      ((Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ) : Finset ℤ) : Set ℤ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    have e1 := Int.toNat_of_nonneg (show (0 : ℤ) ≤ (N : ℤ) + a by omega)
    have e2 := Int.toNat_of_nonneg (show (0 : ℤ) ≤ (N : ℤ) + b by omega)
    have hab' : ((N : ℤ) + a).toNat = ((N : ℤ) + b).toNat := hab
    omega
  have hsub : (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).image (fun k : ℤ => ((N : ℤ) + k).toNat)
      ⊆ Finset.Icc 1 (2 * N) := by
    intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨k, hk, hkn⟩ := hn
    rw [Finset.mem_Icc] at hk
    have e := Int.toNat_of_nonneg (show (0 : ℤ) ≤ (N : ℤ) + k by omega)
    rw [← hkn, Finset.mem_Icc]
    constructor <;> omega
  calc ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), f (((N : ℤ) + k).toNat)
      = ∑ n ∈ (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).image (fun k : ℤ => ((N : ℤ) + k).toNat),
          f n := (Finset.sum_image hinj).symm
    _ ≤ ∑ n ∈ Finset.Icc 1 (2 * N), f n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hf n)

/-- `Σ_{n ≤ 2N} n^{β-1} ≤ (2N)^β (1 + log 2N)` for `β ≥ 0`. -/
lemma sum_Icc_rpow_sub_one_le (N : ℕ) (β : ℝ) (hβ0 : 0 ≤ β) :
    ∑ n ∈ Finset.Icc 1 (2 * N), (n : ℝ) ^ (β - 1)
      ≤ (2 * (N : ℝ)) ^ β * (1 + Real.log (2 * (N : ℝ))) := by
  have hpt : ∀ n ∈ Finset.Icc 1 (2 * N),
      (n : ℝ) ^ (β - 1) ≤ (2 * (N : ℝ)) ^ β * (1 / (n : ℝ)) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hnle : (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hn.2
    rw [Real.rpow_sub_one hn0.ne', mul_one_div]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hn0.le hnle hβ0) hn0.le
  calc ∑ n ∈ Finset.Icc 1 (2 * N), (n : ℝ) ^ (β - 1)
      ≤ ∑ n ∈ Finset.Icc 1 (2 * N), (2 * (N : ℝ)) ^ β * (1 / (n : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = (2 * (N : ℝ)) ^ β * ∑ n ∈ Finset.Icc 1 (2 * N), (1 / (n : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ (2 * (N : ℝ)) ^ β * (1 + Real.log (2 * (N : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
        have h := sum_Icc_inv_le_log (2 * N)
        push_cast at h
        exact h

/-- Pointwise split bound: `‖Φ(s)‖ ≤ N^{β-1} + (2/Q)(P+1)·(2N)^β(1+log 2N)`, `β = Re s ≥ 0`. -/
lemma residuePhi_norm_le_split (N : ℕ) (hN : 2 ≤ N)
    (hP : 2 * paramP N * paramP N < (N : ℝ)) (s : ℂ) (hs0 : 0 ≤ s.re) :
    ‖residuePhi N s‖ ≤ (N : ℝ) ^ (s.re - 1)
      + 2 / paramQ N * (paramP N + 1) * ((2 * (N : ℝ)) ^ s.re * (1 + Real.log (2 * (N : ℝ)))) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hP0 : 0 ≤ paramP N := (paramP_pos N).le
  have hQ : 0 < paramQ N := div_pos hNpos (paramP_pos N)
  have hg0 : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (s.re - 1) := fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hterm : ∀ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
      ‖(kappa N k : ℂ) * ((N : ℂ) + (k : ℂ)) ^ (s - 1)‖
        = |kappa N k| * ((((N : ℤ) + k).toNat : ℕ) : ℝ) ^ (s.re - 1) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk' : (2 : ℝ) - (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hpos : (0 : ℝ) < (N : ℝ) + (k : ℝ) := by linarith
    have hcastZ : ((((N : ℤ) + k).toNat : ℕ) : ℝ) = (N : ℝ) + (k : ℝ) := by
      have e : ((((N : ℤ) + k).toNat : ℕ) : ℤ) = (N : ℤ) + k :=
        Int.toNat_of_nonneg (by omega)
      exact_mod_cast e
    have hc : (N : ℂ) + (k : ℂ) = (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) := by simp
    have hre : (s - 1).re = s.re - 1 := by simp
    rw [hcastZ, hc, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.norm_real,
      Real.norm_eq_abs, hre]
  have hsplit : ‖residuePhi N s‖ ≤ ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
      |kappa N k| * ((((N : ℤ) + k).toNat : ℕ) : ℝ) ^ (s.re - 1) := by
    unfold residuePhi
    exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl hterm))
  have h0mem : (0 : ℤ) ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ) := by
    rw [Finset.mem_Icc]; constructor <;> omega
  rw [← Finset.add_sum_erase _ _ h0mem] at hsplit
  have hterm0 : |kappa N 0| * ((((N : ℤ) + 0).toNat : ℕ) : ℝ) ^ (s.re - 1)
      ≤ (N : ℝ) ^ (s.re - 1) := by
    have h0 : (((N : ℤ) + 0).toNat : ℕ) = N := by simp
    rw [h0]
    exact mul_le_of_le_one_left (hg0 N) (abs_kappa_le_one N 0)
  have hA : ∑ k ∈ (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).erase 0,
      |kappa N k| * ((((N : ℤ) + k).toNat : ℕ) : ℝ) ^ (s.re - 1)
      ≤ ∑ k ∈ (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).erase 0,
          2 / paramQ N * (paramP N + 1) * ((((N : ℤ) + k).toNat : ℕ) : ℝ) ^ (s.re - 1) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
    exact mul_le_mul_of_nonneg_right (abs_kappa_le_two_P_div_Q N k hk0 hP) (hg0 _)
  have hB : ∑ k ∈ (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).erase 0,
      ((((N : ℤ) + k).toNat : ℕ) : ℝ) ^ (s.re - 1)
      ≤ ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
          ((((N : ℤ) + k).toNat : ℕ) : ℝ) ^ (s.re - 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun k _ _ => hg0 _)
  have hW : ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
      ((((N : ℤ) + k).toNat : ℕ) : ℝ) ^ (s.re - 1)
      ≤ (2 * (N : ℝ)) ^ s.re * (1 + Real.log (2 * (N : ℝ))) :=
    (sum_Icc_toNat_le N (fun n : ℕ => (n : ℝ) ^ (s.re - 1)) hg0).trans
      (sum_Icc_rpow_sub_one_le N s.re hs0)
  rw [← Finset.mul_sum] at hA
  have hA0 : 0 ≤ 2 / paramQ N * (paramP N + 1) :=
    mul_nonneg (div_nonneg (by norm_num) hQ.le) (by linarith)
  calc ‖residuePhi N s‖
      ≤ |kappa N 0| * ((((N : ℤ) + 0).toNat : ℕ) : ℝ) ^ (s.re - 1)
          + ∑ k ∈ (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).erase 0,
              |kappa N k| * ((((N : ℤ) + k).toNat : ℕ) : ℝ) ^ (s.re - 1) := hsplit
    _ ≤ (N : ℝ) ^ (s.re - 1)
          + 2 / paramQ N * (paramP N + 1) * ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
              ((((N : ℤ) + k).toNat : ℕ) : ℝ) ^ (s.re - 1) :=
        add_le_add hterm0 (hA.trans (mul_le_mul_of_nonneg_left hB hA0))
    _ ≤ (N : ℝ) ^ (s.re - 1)
          + 2 / paramQ N * (paramP N + 1) * ((2 * (N : ℝ)) ^ s.re * (1 + Real.log (2 * (N : ℝ)))) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hW hA0)

/-- **Pointwise bound** for `0 ≤ Re s ≤ 1`:
`‖Φ(s)‖ ≤ N^{Re s − 1} · (1 + 4P(P+1)(1 + log 2N))`. -/
lemma residuePhi_norm_le_zero (N : ℕ) (hN : 2 ≤ N)
    (hP : 2 * paramP N * paramP N < (N : ℝ)) (s : ℂ) (hs0 : 0 ≤ s.re) (hs1 : s.re ≤ 1) :
    ‖residuePhi N s‖ ≤ (N : ℝ) ^ (s.re - 1)
      * (1 + 4 * (paramP N * (paramP N + 1)) * (1 + Real.log (2 * (N : ℝ)))) := by
  have h := residuePhi_norm_le_split N hN hP s hs0
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hP1 : 1 ≤ paramP N := paramP_ge_one N
  have hP0 : 0 ≤ paramP N := by linarith
  have hPne : paramP N ≠ 0 := by linarith
  have hQ : paramQ N = (N : ℝ) / paramP N := rfl
  have hA : 2 / paramQ N * (paramP N + 1) = 2 * (paramP N * (paramP N + 1)) / (N : ℝ) := by
    rw [hQ, div_div_eq_mul_div]; ring
  have hX0 : 0 ≤ 1 + Real.log (2 * (N : ℝ)) := by
    have h2N : (1 : ℝ) ≤ 2 * (N : ℝ) := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N
    linarith
  have hpow : (2 * (N : ℝ)) ^ s.re = (2 : ℝ) ^ s.re * (N : ℝ) ^ s.re :=
    Real.mul_rpow (by norm_num) hNpos.le
  have hNsub : (N : ℝ) ^ (s.re - 1) = (N : ℝ) ^ s.re / (N : ℝ) := Real.rpow_sub_one hNpos.ne' _
  have h2le : (2 : ℝ) ^ s.re ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs1
    simpa using this
  have hkey : 2 / paramQ N * (paramP N + 1) * ((2 * (N : ℝ)) ^ s.re * (1 + Real.log (2 * (N : ℝ))))
      = (2 : ℝ) ^ s.re * (2 * (paramP N * (paramP N + 1)) * (1 + Real.log (2 * (N : ℝ))))
          * (N : ℝ) ^ (s.re - 1) := by
    rw [hA, hpow, hNsub]
    field_simp
    try ring
  have hZ0 : 0 ≤ 2 * (paramP N * (paramP N + 1)) * (1 + Real.log (2 * (N : ℝ))) :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hP0 (by linarith))) hX0
  have hYpos : 0 ≤ (N : ℝ) ^ (s.re - 1) := Real.rpow_nonneg hNpos.le _
  calc ‖residuePhi N s‖
      ≤ (N : ℝ) ^ (s.re - 1) + 2 / paramQ N * (paramP N + 1)
          * ((2 * (N : ℝ)) ^ s.re * (1 + Real.log (2 * (N : ℝ)))) := h
    _ = (N : ℝ) ^ (s.re - 1) + (2 : ℝ) ^ s.re
          * (2 * (paramP N * (paramP N + 1)) * (1 + Real.log (2 * (N : ℝ))))
          * (N : ℝ) ^ (s.re - 1) := by rw [hkey]
    _ ≤ (N : ℝ) ^ (s.re - 1) + 2 * (2 * (paramP N * (paramP N + 1)) * (1 + Real.log (2 * (N : ℝ))))
          * (N : ℝ) ^ (s.re - 1) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2le hZ0) hYpos)
    _ = (N : ℝ) ^ (s.re - 1)
          * (1 + 4 * (paramP N * (paramP N + 1)) * (1 + Real.log (2 * (N : ℝ)))) := by ring

/-- Nonnegativity of the constant `1 + 4P(P+1)(1+log 2N)`. -/
lemma Cprime_nonneg (N : ℕ) (hN : 2 ≤ N) :
    0 ≤ 1 + 4 * (paramP N * (paramP N + 1)) * (1 + Real.log (2 * (N : ℝ))) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hP1 : 1 ≤ paramP N := paramP_ge_one N
  have hX0 : 0 ≤ 1 + Real.log (2 * (N : ℝ)) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * N by linarith)
    linarith
  have h4 : 0 ≤ 4 * (paramP N * (paramP N + 1)) :=
    mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))
  have := mul_nonneg h4 hX0
  linarith

/-- `Σ_{ρ∈zetaZerosUpTo T} m_ρ ≤ 2T · Σ m_ρ/‖ρ‖` for `T ≥ 2`. -/
lemma sum_mult_le_two_T_weightSum (T : ℝ) (hT : 2 ≤ T) :
    ∑ ρ ∈ zetaZerosUpTo T, (zetaMultNat ρ : ℝ) ≤ 2 * T * zetaWeightSum T := by
  unfold zetaWeightSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ρ hρ
  have hstrip := zetaZerosUpTo_subset_strip T ρ hρ
  have hre := (mem_zetaZerosUpTo.mp hρ).2.1
  have him := (mem_zetaZerosUpTo.mp hρ).2.2
  have hre_abs : |ρ.re| ≤ 2 := abs_le.mpr ⟨by linarith [hre.1, hstrip.1], by linarith [hstrip.2]⟩
  have him_abs : |ρ.im| ≤ T := abs_le.mpr ⟨him.1, him.2⟩
  have hnorm : ‖ρ‖ ≤ 2 * T := by
    have := Complex.norm_le_abs_re_add_abs_im ρ
    linarith
  have hρne : ρ ≠ 0 := by
    intro h
    have h1 := hstrip.1
    rw [h] at h1
    simp at h1
  have hn : 0 < ‖ρ‖ := norm_pos_iff.mpr hρne
  have hm0 : (0 : ℝ) ≤ (zetaMultNat ρ : ℝ) := Nat.cast_nonneg _
  calc (zetaMultNat ρ : ℝ) = (zetaMultNat ρ : ℝ) / ‖ρ‖ * ‖ρ‖ := (div_mul_cancel₀ _ hn.ne').symm
    _ ≤ (zetaMultNat ρ : ℝ) / ‖ρ‖ * (2 * T) :=
        mul_le_mul_of_nonneg_left hnorm (div_nonneg hm0 hn.le)
    _ = 2 * T * ((zetaMultNat ρ : ℝ) / ‖ρ‖) := by ring

/-- The zero term: `‖poleT6N N‖ ≤ ‖c₃‖·(N^{-δ}·C'(N))·Σ_{ρ∈zetaZerosN N} m_ρ` when all zeros
satisfy `Re ρ ≤ 1 − δ`. -/
lemma poleT6N_norm_le (N : ℕ) (hN : 2 ≤ N) (hP : 2 * paramP N * paramP N < (N : ℝ))
    (δ : ℝ) (hzero : ∀ ρ ∈ zetaZerosN N, ρ.re ≤ 1 - δ) :
    ‖poleT6N N‖ ≤ ‖(constC3 : ℂ)‖
      * (((N : ℝ) ^ (-δ)) * (1 + 4 * (paramP N * (paramP N + 1)) * (1 + Real.log (2 * (N : ℝ))))
          * ∑ ρ ∈ zetaZerosN N, (zetaMultNat ρ : ℝ)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hC0 := Cprime_nonneg N hN
  have hterm : ∀ ρ ∈ zetaZerosN N,
      ‖(zetaZeroMult ρ : ℂ) * residuePhi N ρ‖
        ≤ ((N : ℝ) ^ (-δ) * (1 + 4 * (paramP N * (paramP N + 1)) * (1 + Real.log (2 * (N : ℝ)))))
          * (zetaMultNat ρ : ℝ) := by
    intro ρ hρ
    have hstrip := zetaZerosUpTo_subset_strip (zetaHeight N) ρ hρ
    have hmult : ‖(zetaZeroMult ρ : ℂ)‖ = (zetaMultNat ρ : ℝ) := by
      unfold zetaZeroMult
      rw [Int.cast_natCast, Complex.norm_natCast]
    have hΦ := residuePhi_norm_le_zero N hN hP ρ hstrip.1.le hstrip.2.le
    have hpow : (N : ℝ) ^ (ρ.re - 1) ≤ (N : ℝ) ^ (-δ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hzero ρ hρ])
    have hΦ' : ‖residuePhi N ρ‖ ≤ (N : ℝ) ^ (-δ)
        * (1 + 4 * (paramP N * (paramP N + 1)) * (1 + Real.log (2 * (N : ℝ)))) :=
      hΦ.trans (mul_le_mul_of_nonneg_right hpow (by linarith [hC0]))
    rw [norm_mul, hmult]
    exact (mul_le_mul_of_nonneg_left hΦ' (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)
  unfold poleT6N
  rw [norm_neg, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum hterm

/-- Power-of-log comparison along `x → ∞`: eventually `(log x)^a ≤ c · x^s`. -/
lemma eventually_log_rpow_le (a s c : ℝ) (hs : 0 < s) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, Real.log L ^ a ≤ c * L ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop a hs).bound hc
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with L hL hL1
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hL' : ‖Real.log L ^ a‖ ≤ c * ‖L ^ s‖ := hL
  rwa [Real.norm_of_nonneg (Real.rpow_nonneg hlog a),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) s)] at hL'

/-- The real-variable margin: `2 L^{1/4}(1+log L) ≤ δ₀ L` and
`8 L^{1/4}(1+log L) L^{2/3}(log L)^{1/3} ≤ c₀ L`, eventually. -/
lemma eventually_margin_real (c0 δ0 : ℝ) (hc0 : 0 < c0) (hδ0 : 0 < δ0) :
    ∀ᶠ L : ℝ in atTop, 3 ≤ L ∧
      2 * (L ^ (1 / 4 : ℝ) * (1 + Real.log L)) ≤ δ0 * L ∧
      8 * (L ^ (1 / 4 : ℝ) * (1 + Real.log L)) * (L ^ (2 / 3 : ℝ) * Real.log L ^ (1 / 3 : ℝ))
        ≤ c0 * L := by
  have h1 := eventually_log_rpow_le 1 (3 / 4) (δ0 / 4) (by norm_num) (by linarith)
  have h2 := eventually_log_rpow_le 2 (1 / 12) (c0 / 16) (by norm_num) (by linarith)
  filter_upwards [h1, h2, eventually_ge_atTop (3 : ℝ)] with L hA hB hL3
  have hL0 : 0 < L := by linarith
  have hℓ : 1 ≤ Real.log L := by
    have he : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    have h := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ L by linarith)
    rwa [Real.log_exp] at h
  have hℓ0 : 0 ≤ Real.log L := by linarith
  have hu0 : 0 ≤ L ^ (1 / 4 : ℝ) := Real.rpow_nonneg hL0.le _
  have hv0 : 0 ≤ L ^ (2 / 3 : ℝ) := Real.rpow_nonneg hL0.le _
  have hℓ1 : 1 + Real.log L ≤ 2 * Real.log L := by linarith
  have hℓ3 : Real.log L ^ (1 / 3 : ℝ) ≤ Real.log L := by
    have := Real.rpow_le_rpow_of_exponent_le hℓ (show (1 / 3 : ℝ) ≤ 1 by norm_num)
    simpa using this
  have e1 : L ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ) = L := by
    rw [← Real.rpow_add hL0]; norm_num
  have e2 : L ^ (1 / 4 : ℝ) * L ^ (2 / 3 : ℝ) * L ^ (1 / 12 : ℝ) = L := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]; norm_num
  have hA' : Real.log L ≤ δ0 / 4 * L ^ (3 / 4 : ℝ) := by simpa using hA
  have hB' : Real.log L * Real.log L ≤ c0 / 16 * L ^ (1 / 12 : ℝ) := by
    have h := hB
    rw [Real.rpow_two, pow_two] at h
    exact h
  refine ⟨hL3, ?_, ?_⟩
  · have h4 : L ^ (1 / 4 : ℝ) * (1 + Real.log L) ≤ L ^ (1 / 4 : ℝ) * (2 * Real.log L) :=
      mul_le_mul_of_nonneg_left hℓ1 hu0
    have h5 : L ^ (1 / 4 : ℝ) * Real.log L ≤ L ^ (1 / 4 : ℝ) * (δ0 / 4 * L ^ (3 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hA' hu0
    have h6 : L ^ (1 / 4 : ℝ) * (δ0 / 4 * L ^ (3 / 4 : ℝ)) = δ0 / 4 * L := by
      calc L ^ (1 / 4 : ℝ) * (δ0 / 4 * L ^ (3 / 4 : ℝ))
          = δ0 / 4 * (L ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ)) := by ring
        _ = δ0 / 4 * L := by rw [e1]
    linarith
  · have hX : L ^ (2 / 3 : ℝ) * Real.log L ^ (1 / 3 : ℝ) ≤ L ^ (2 / 3 : ℝ) * Real.log L :=
      mul_le_mul_of_nonneg_left hℓ3 hv0
    have h4 : L ^ (1 / 4 : ℝ) * (1 + Real.log L) ≤ L ^ (1 / 4 : ℝ) * (2 * Real.log L) :=
      mul_le_mul_of_nonneg_left hℓ1 hu0
    have c1 : 8 * (L ^ (1 / 4 : ℝ) * (1 + Real.log L)) * (L ^ (2 / 3 : ℝ) * Real.log L ^ (1 / 3 : ℝ))
        ≤ 8 * (L ^ (1 / 4 : ℝ) * (2 * Real.log L)) * (L ^ (2 / 3 : ℝ) * Real.log L) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left h4 (by norm_num)
      · exact hX
      · exact mul_nonneg hv0 (Real.rpow_nonneg hℓ0 _)
      · exact mul_nonneg (by norm_num) (mul_nonneg hu0 (by linarith))
    have c2 : 8 * (L ^ (1 / 4 : ℝ) * (2 * Real.log L)) * (L ^ (2 / 3 : ℝ) * Real.log L)
        = 16 * (L ^ (1 / 4 : ℝ) * L ^ (2 / 3 : ℝ)) * (Real.log L * Real.log L) := by
      ring
    have c3 : 16 * (L ^ (1 / 4 : ℝ) * L ^ (2 / 3 : ℝ)) * (Real.log L * Real.log L)
        ≤ 16 * (L ^ (1 / 4 : ℝ) * L ^ (2 / 3 : ℝ)) * (c0 / 16 * L ^ (1 / 12 : ℝ)) :=
      mul_le_mul_of_nonneg_left hB' (mul_nonneg (by norm_num) (mul_nonneg hu0 hv0))
    have c4 : 16 * (L ^ (1 / 4 : ℝ) * L ^ (2 / 3 : ℝ)) * (c0 / 16 * L ^ (1 / 12 : ℝ))
        = c0 * L := by
      linear_combination c0 * e2
    linarith

/-- Final real inequality for the zero term (pure algebra). -/
lemma pole_chain_final (c X1 X2 P L K s E C' : ℝ)
    (hc : 0 ≤ c) (hX1 : 0 ≤ X1) (hX2 : 0 ≤ X2) (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 0 ≤ s)
    (hs' : s ≤ 4 * L ^ 2) (hC' : C' ≤ 17 * P * P * L) (hPE : P * P * X1 * X2 ≤ P * E) :
    c * X1 * C' * (2 * K * s * L) * X2 ≤ 136 * c * K * (L ^ 4 * (P * E)) := by
  have hP2 : 0 ≤ P * P := mul_self_nonneg P
  have hKL : 0 ≤ K * L := mul_nonneg hK hL
  have hA : 0 ≤ c * X1 := mul_nonneg hc hX1
  have h1 : c * X1 * C' ≤ c * X1 * (17 * P * P * L) := mul_le_mul_of_nonneg_left hC' hA
  have hsL : 2 * K * s * L ≤ 2 * K * (4 * L ^ 2) * L := by
    nlinarith [mul_nonneg hKL (sub_nonneg.mpr hs')]
  have hsL0 : 0 ≤ 2 * K * s * L :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK) hs) hL
  have hR0 : 0 ≤ c * X1 * (17 * P * P * L) := by
    have h17 : 0 ≤ 17 * P * P * L := by
      have := mul_nonneg hP2 hL
      linarith
    exact mul_nonneg hA h17
  have h2 : c * X1 * C' * (2 * K * s * L) ≤ c * X1 * (17 * P * P * L) * (2 * K * (4 * L ^ 2) * L) :=
    mul_le_mul h1 hsL hsL0 hR0
  have h4 : c * X1 * C' * (2 * K * s * L) * X2
      ≤ c * X1 * (17 * P * P * L) * (2 * K * (4 * L ^ 2) * L) * X2 :=
    mul_le_mul_of_nonneg_right h2 hX2
  have h3 : c * X1 * (17 * P * P * L) * (2 * K * (4 * L ^ 2) * L) * X2
      = 136 * c * K * (L ^ 4 * (P * P * X1 * X2)) := by ring
  have h5 : 136 * c * K * (L ^ 4 * (P * P * X1 * X2)) ≤ 136 * c * K * (L ^ 4 * (P * E)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPE (pow_nonneg hL 4))
      (mul_nonneg (mul_nonneg (by norm_num) hc) hK)
  calc c * X1 * C' * (2 * K * s * L) * X2
      ≤ c * X1 * (17 * P * P * L) * (2 * K * (4 * L ^ 2) * L) * X2 := h4
    _ = 136 * c * K * (L ^ 4 * (P * P * X1 * X2)) := h3
    _ ≤ 136 * c * K * (L ^ 4 * (P * E)) := h5

/-- **Zero term is `o(N/L)`**: `poleT6N_o` holds, from the pointwise bound and the approved
zero axioms only. -/
theorem poleT6N_o_proved (hVK_ax : ZetaZeroVKRegion) : poleT6N_o := by
  obtain ⟨c0, δ0, hc0, hδ0, hVK⟩ := zetaZerosUpTo_VK_uniform hVK_ax
  obtain ⟨K, hK, hKb⟩ := zeta_zero_weight_sum_le zeta_zero_count_RvM_proved
  have hsave := zeta_zero_exp_saving_tendsto (c0 / 2) (δ0 / 2) (half_pos hc0) (half_pos hδ0)
    zetaHeight eventually_zetaHeight_bounds 4
  have hbig : Tendsto (fun N : ℕ => (136 * ‖(constC3 : ℂ)‖ * K) *
      (Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) * (Real.log (N : ℝ)) ^ (4 : ℝ) *
        Real.exp (-(min (δ0 / 2) ((c0 / 2) / vkF (zetaHeight N))) * Real.log (N : ℝ))))
      atTop (𝓝 0) := by
    have h := hsave.const_mul (136 * ‖(constC3 : ℂ)‖ * K)
    rw [mul_zero] at h
    exact h
  have hLN : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hmarg := hLN.eventually (eventually_margin_real c0 δ0 hc0 hδ0)
  unfold poleT6N_o
  refine squeeze_zero_norm' ?_ hbig
  filter_upwards [eventually_ge_atTop 3, eventually_two_mul_paramP_sq_lt,
    eventually_zetaHeight_bounds, hmarg] with N hN3 hP hTb hmg
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (N : ℝ) := ⟨_, rfl⟩
  have hlogN : logN N = L := by subst hL; rfl
  show ‖‖poleT6N N‖ / ((N : ℝ) / logN N)‖ ≤ (136 * ‖(constC3 : ℂ)‖ * K) *
      (Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) * (Real.log (N : ℝ)) ^ (4 : ℝ) *
        Real.exp (-(min (δ0 / 2) ((c0 / 2) / vkF (zetaHeight N))) * Real.log (N : ℝ)))
  rw [hlogN, ← hL]
  rw [← hL] at hmg
  obtain ⟨hL3, hc1, hc2⟩ := hmg
  have hNr3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hNpos : (0 : ℝ) < N := by linarith
  have hN2 : 2 ≤ N := by omega
  have hL0 : 0 < L := by linarith
  have hL2 : (2 : ℝ) ≤ L := by linarith
  have hT3 : (3 : ℝ) ≤ zetaHeight N := hTb.1
  have hTlog : Real.log (zetaHeight N) ≤ 2 * L := by rw [hL]; exact hTb.2
  have hTpos : 0 < zetaHeight N := by linarith
  have hT0 : 0 ≤ Real.log (zetaHeight N) := Real.log_nonneg (by linarith)
  have hℓ0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min δ0 (c0 / vkF (zetaHeight N)) := ⟨_, rfl⟩
  have hzero : ∀ ρ ∈ zetaZerosN N, ρ.re ≤ 1 - δ := by
    intro ρ hρ
    rw [hδdef]
    exact hVK (zetaHeight N) hT3 ρ hρ
  have hA := poleT6N_norm_le N hN2 hP δ hzero
  have hS := sum_mult_le_two_T_weightSum (zetaHeight N) (by linarith)
  have hW := hKb (zetaHeight N) (by linarith)
  have hsumle : ∑ ρ ∈ zetaZerosN N, (zetaMultNat ρ : ℝ)
      ≤ 2 * zetaHeight N * (K * (Real.log (zetaHeight N)) ^ 2) :=
    hS.trans (mul_le_mul_of_nonneg_left hW (by linarith))
  have hC0 := Cprime_nonneg N hN2
  have hY0 : 0 ≤ (N : ℝ) ^ (-δ)
      * (1 + 4 * (paramP N * (paramP N + 1)) * (1 + Real.log (2 * (N : ℝ)))) :=
    mul_nonneg (Real.rpow_nonneg hNpos.le _) hC0
  have hbound1 : ‖poleT6N N‖ ≤ ‖(constC3 : ℂ)‖ * (((N : ℝ) ^ (-δ)
      * (1 + 4 * (paramP N * (paramP N + 1)) * (1 + Real.log (2 * (N : ℝ)))))
      * (2 * zetaHeight N * (K * (Real.log (zetaHeight N)) ^ 2))) :=
    hA.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsumle hY0) (norm_nonneg _))
  -- N^{-δ} = exp(L·(-δ))
  have hNδ : (N : ℝ) ^ (-δ) = Real.exp (L * (-δ)) := by
    rw [Real.rpow_def_of_pos hNpos, hL]
  -- T/N = exp(ε L)
  have hTN : zetaHeight N / (N : ℝ) = Real.exp (zetaEps N * L) := by
    have h1 : zetaEps N * L = Real.log (zetaHeight N) - Real.log (N : ℝ) := by
      rw [log_zetaHeight hNpos, hL]; ring
    rw [h1, Real.exp_sub, Real.exp_log hTpos, Real.exp_log hNpos]
  -- ε L = L^{1/4} log L
  have hεL : zetaEps N * L = L ^ (1 / 4 : ℝ) * Real.log L := by
    have hz : zetaEps N = L ^ (-(3 / 4 : ℝ)) * Real.log L := by
      unfold zetaEps; rw [hL]
    have hpow : L ^ (-(3 / 4 : ℝ)) * L = L ^ (1 / 4 : ℝ) := by
      rw [show (1 / 4 : ℝ) = -(3 / 4) + 1 by norm_num, Real.rpow_add hL0, Real.rpow_one]
    rw [hz]
    calc L ^ (-(3 / 4 : ℝ)) * Real.log L * L = (L ^ (-(3 / 4 : ℝ)) * L) * Real.log L := by ring
      _ = L ^ (1 / 4 : ℝ) * Real.log L := by rw [hpow]
  -- P = exp(L^{1/4})
  have hPexp : paramP N = Real.exp (L ^ (1 / 4 : ℝ)) := by
    unfold paramP arcCutoff; rw [hL]
  have hlog2N : 1 + Real.log (2 * (N : ℝ)) ≤ 2 * L := by
    rw [Real.log_mul (by norm_num) hNpos.ne']
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hC'le : 1 + 4 * (paramP N * (paramP N + 1)) * (1 + Real.log (2 * (N : ℝ)))
      ≤ 17 * paramP N * paramP N * L := by
    have hP1 : 1 ≤ paramP N := paramP_ge_one N
    have hP0 : 0 ≤ paramP N := by linarith
    have h2 : paramP N * (paramP N + 1) ≤ paramP N * (2 * paramP N) :=
      mul_le_mul_of_nonneg_left (by linarith) hP0
    have hX0 : 0 ≤ 1 + Real.log (2 * (N : ℝ)) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * N by linarith)
      linarith
    have h3 : 4 * (paramP N * (paramP N + 1)) * (1 + Real.log (2 * (N : ℝ)))
        ≤ 4 * (paramP N * (2 * paramP N)) * (2 * L) := by
      have hA4 : 4 * (paramP N * (paramP N + 1)) ≤ 4 * (paramP N * (2 * paramP N)) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
      have hb0 : 0 ≤ 4 * (paramP N * (2 * paramP N)) := by
        have : 0 ≤ paramP N * (2 * paramP N) := mul_nonneg hP0 (by linarith)
        linarith
      exact mul_le_mul hA4 hlog2N hX0 hb0
    have hPP : 1 ≤ paramP N * paramP N := one_le_mul_of_one_le_of_one_le hP1 hP1
    have h4 : 1 ≤ paramP N * paramP N * L :=
      one_le_mul_of_one_le_of_one_le hPP (by linarith)
    linarith
  have hs' : Real.log (zetaHeight N) ^ 2 ≤ 4 * L ^ 2 := by
    have h := mul_le_mul hTlog hTlog hT0 (by linarith : (0 : ℝ) ≤ 2 * L)
    calc Real.log (zetaHeight N) ^ 2 = Real.log (zetaHeight N) * Real.log (zetaHeight N) := sq _
      _ ≤ 2 * L * (2 * L) := h
      _ = 4 * L ^ 2 := by ring
  -- margins
  have hw0 : 0 ≤ 2 * (L ^ (1 / 4 : ℝ) * (1 + Real.log L)) / L := by
    refine div_nonneg ?_ hL0.le
    exact mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg hL0.le _) (by linarith))
  have hw1 : 2 * (L ^ (1 / 4 : ℝ) * (1 + Real.log L)) / L ≤ δ0 := by
    rw [div_le_iff₀ hL0]; linarith
  have hw2 : 2 * (L ^ (1 / 4 : ℝ) * (1 + Real.log L)) / L ≤ c0 / vkF (zetaHeight N) := by
    rw [le_div_iff₀ (vkF_pos hT3)]
    have hv4 := vkF_le_four hT3 hTlog hL2
    calc 2 * (L ^ (1 / 4 : ℝ) * (1 + Real.log L)) / L * vkF (zetaHeight N)
        ≤ 2 * (L ^ (1 / 4 : ℝ) * (1 + Real.log L)) / L
            * (4 * L ^ (2 / 3 : ℝ) * Real.log L ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hv4 hw0
      _ = 8 * (L ^ (1 / 4 : ℝ) * (1 + Real.log L)) * (L ^ (2 / 3 : ℝ) * Real.log L ^ (1 / 3 : ℝ))
            / L := by ring
      _ ≤ c0 := by rw [div_le_iff₀ hL0]; exact hc2
  have hwδ : 2 * (L ^ (1 / 4 : ℝ) * (1 + Real.log L)) / L ≤ δ := by
    rw [hδdef]; exact le_min hw1 hw2
  have hmarg2 : L ^ (1 / 4 : ℝ) + zetaEps N * L ≤ δ * L / 2 := by
    have hwL : 2 * (L ^ (1 / 4 : ℝ) * (1 + Real.log L)) / L * L
        = 2 * (L ^ (1 / 4 : ℝ) * (1 + Real.log L)) := div_mul_cancel₀ _ hL0.ne'
    have := mul_le_mul_of_nonneg_right hwδ hL0.le
    rw [hεL]
    linarith
  have hm : min (δ0 / 2) ((c0 / 2) / vkF (zetaHeight N)) ≤ δ / 2 := by
    rw [hδdef]
    rcases min_choice δ0 (c0 / vkF (zetaHeight N)) with h | h
    · rw [h]; exact min_le_left _ _
    · rw [h]; exact le_trans (min_le_right _ _) (le_of_eq (by ring))
  have hmL := mul_le_mul_of_nonneg_right hm hL0.le
  have hexp : Real.exp (L ^ (1 / 4 : ℝ)) * Real.exp (L ^ (1 / 4 : ℝ)) * Real.exp (L * (-δ))
        * Real.exp (zetaEps N * L)
      ≤ Real.exp (L ^ (1 / 4 : ℝ))
          * Real.exp (-(min (δ0 / 2) ((c0 / 2) / vkF (zetaHeight N))) * L) := by
    calc Real.exp (L ^ (1 / 4 : ℝ)) * Real.exp (L ^ (1 / 4 : ℝ)) * Real.exp (L * (-δ))
          * Real.exp (zetaEps N * L)
        = Real.exp (L ^ (1 / 4 : ℝ) + L ^ (1 / 4 : ℝ) + L * (-δ) + zetaEps N * L) := by
          simp only [Real.exp_add]
      _ ≤ Real.exp (L ^ (1 / 4 : ℝ)
            + -(min (δ0 / 2) ((c0 / 2) / vkF (zetaHeight N))) * L) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (L ^ (1 / 4 : ℝ))
            * Real.exp (-(min (δ0 / 2) ((c0 / 2) / vkF (zetaHeight N))) * L) :=
          Real.exp_add _ _
  have hPE : paramP N * paramP N * Real.exp (L * (-δ)) * Real.exp (zetaEps N * L)
      ≤ paramP N * Real.exp (-(min (δ0 / 2) ((c0 / 2) / vkF (zetaHeight N))) * L) := by
    rw [hPexp]; exact hexp
  have hmain := pole_chain_final ‖(constC3 : ℂ)‖ (Real.exp (L * (-δ))) (Real.exp (zetaEps N * L))
    (paramP N) L K (Real.log (zetaHeight N) ^ 2)
    (Real.exp (-(min (δ0 / 2) ((c0 / 2) / vkF (zetaHeight N))) * L))
    (1 + 4 * (paramP N * (paramP N + 1)) * (1 + Real.log (2 * (N : ℝ))))
    (norm_nonneg _) (Real.exp_pos _).le (Real.exp_pos _).le hK.le hL0.le (sq_nonneg _) hs' hC'le hPE
  have h4' : L ^ (4 : ℝ) = L ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (div_nonneg hNpos.le hL0.le)), div_div_eq_mul_div]
  calc ‖poleT6N N‖ * L / (N : ℝ)
      ≤ ‖(constC3 : ℂ)‖ * (((N : ℝ) ^ (-δ)
          * (1 + 4 * (paramP N * (paramP N + 1)) * (1 + Real.log (2 * (N : ℝ)))))
          * (2 * zetaHeight N * (K * (Real.log (zetaHeight N)) ^ 2))) * L / (N : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbound1 hL0.le) hNpos.le
    _ = ‖(constC3 : ℂ)‖ * Real.exp (L * (-δ))
          * (1 + 4 * (paramP N * (paramP N + 1)) * (1 + Real.log (2 * (N : ℝ))))
          * (2 * K * (Real.log (zetaHeight N)) ^ 2 * L) * (zetaHeight N / (N : ℝ)) := by
        rw [hNδ]; ring
    _ = ‖(constC3 : ℂ)‖ * Real.exp (L * (-δ))
          * (1 + 4 * (paramP N * (paramP N + 1)) * (1 + Real.log (2 * (N : ℝ))))
          * (2 * K * (Real.log (zetaHeight N)) ^ 2 * L) * Real.exp (zetaEps N * L) := by
        rw [hTN]
    _ ≤ 136 * ‖(constC3 : ℂ)‖ * K
          * (L ^ 4 * (paramP N * Real.exp (-(min (δ0 / 2) ((c0 / 2) / vkF (zetaHeight N))) * L))) :=
        hmain
    _ = 136 * ‖(constC3 : ℂ)‖ * K * (Real.exp ((L) ^ (1 / 4 : ℝ)) * (L) ^ (4 : ℝ)
          * Real.exp (-(min (δ0 / 2) ((c0 / 2) / vkF (zetaHeight N))) * L)) := by
        rw [hPexp, h4']; ring

/-- **What remains of `Vmin_31_perron_axiom`.**  With the zero term `poleT6N_o` now proved, the
axiom's statement is equivalent to the `N`-dependent smooth layer `smoothLayerN_o`
(paper Prop. 18.4b).  So `smoothLayerN_o` is the single open input for eliminating the axiom. -/
theorem Vmin_31_stmt_iff_smoothLayerN_o (hVK_ax : ZetaZeroVKRegion) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
        atTop (nhds 0)
      ↔ smoothLayerN_o :=
  (Vmin_31_R1_iff_R1N hVK_ax).trans
    (smoothLayerN_o_iff_V31_sub_R1N_o hVK_ax (poleT6N_o_proved hVK_ax)).symm

end Goldbach
