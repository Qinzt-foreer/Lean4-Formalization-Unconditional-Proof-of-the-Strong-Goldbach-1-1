import Goldbach.ZetaZeros
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.MeasureTheory.Function.Floor

/-!
# Riemann–von Mangoldt zero counting `N(T) ≤ C T log T` (0 axioms)

Proves `ZetaZeroCountRvM` (`Goldbach/ZetaZeros.lean`) from scratch using only Mathlib:
1. One-step Euler–Maclaurin analytic continuation of `riemannZeta` to `{Re s > 0, Im s ≠ 0}`,
   yielding `‖ζ(s)‖ ≤ 2 + 5 ‖s‖` for `Re s ≥ 1/5`, `|Im s| ≥ 2`.
2. Elementary lower bound `‖ζ(2 + i t)‖ ≥ 1/4`.
3. Mathlib's Jensen inequality (`AnalyticOnNhd.sum_divisor_le`) on discs
   `B(2 + i k, 8/5) ⊂ B(2 + i k, 9/5)`, which stay inside `Re z ≥ 1/5` and cover
   `[1/2, 1] × [k - 1/2, k + 1/2]`.
4. Functional-equation symmetry `ζ(1 - s) = χ(s) ζ(s)` giving `zetaMultNat (1 - ρ) = zetaMultNat ρ`,
   which doubles the `[1/2, 1]` bound to cover the full critical strip `(0, 1)`.
-/

noncomputable section

open Complex Real MeasureTheory Filter Topology Set Metric MeromorphicOn

namespace Goldbach

/-! ### 1. One-step Euler–Maclaurin representation of `riemannZeta` on `Re s > 0` -/

/-- One-step Euler–Maclaurin formula for `ζ(s)`, analytic on `{Re s > 0, s ≠ 1}`. -/
def emZeta (s : ℂ) : ℂ :=
  1 / (s - 1) + 1 - s * ∫ x in Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)

private lemma norm_cpow_ofReal_pos {x : ℝ} (hx : 0 < x) (w : ℂ) :
    ‖(x : ℂ) ^ w‖ = x ^ w.re := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]

private lemma integrableOn_fract_mul_cpow {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) := by
  have hint : IntegrableOn (fun x : ℝ => x ^ (-s.re - 1)) (Ioi (1 : ℝ)) := by
    apply integrableOn_Ioi_rpow_of_lt
    · linarith
    · norm_num
  refine hint.mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    have h1 : Measurable (fun x : ℝ => ((Int.fract x : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp measurable_fract
    have h2 : Measurable (fun x : ℝ => (x : ℂ) ^ (-s - 1)) :=
      (Complex.continuous_ofReal.measurable.pow_const (-s - 1))
    exact h1.mul h2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg x),
      norm_cpow_ofReal_pos hx0]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    calc Int.fract x * x ^ (-s.re - 1)
        ≤ 1 * x ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right (Int.fract_lt_one x).le (Real.rpow_nonneg hx0.le _)
      _ = x ^ (-s.re - 1) := one_mul _

private lemma hasDerivAt_ofReal_cpow_const {x : ℝ} (hx : 0 < x) (w : ℂ) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ w) (w * (x : ℂ) ^ (w - 1)) x := by
  have h1 : HasDerivAt (fun z : ℂ => z ^ w) (w * (x : ℂ) ^ (w - 1)) (x : ℂ) := by
    simpa using (hasDerivAt_id (x : ℂ)).cpow_const (Or.inl (by simp [hx]))
  simpa using h1.comp_ofReal

private lemma integral_fract_unit_step (k : ℕ) (hk : 1 ≤ k) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    -s * ∫ x in (k : ℝ)..((k : ℝ) + 1), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) =
      ((k : ℂ) + 1) ^ (-s)
        + (((k : ℂ) + 1) ^ (1 - s) - (k : ℂ) ^ (1 - s)) / (s - 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hcongr : ∫ x in (k : ℝ)..((k : ℝ) + 1), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) =
      ∫ x in (k : ℝ)..((k : ℝ) + 1), ((x : ℂ) ^ (-s) - (k : ℂ) * (x : ℂ) ^ (-s - 1)) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ x : ℝ, x ≠ (k : ℝ) + 1 := by
      rw [ae_iff]; simp
    filter_upwards [hne] with x hx_ne hx_mem
    rw [uIoc_of_le (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)] at hx_mem
    have hx_pos : (0 : ℝ) < x := lt_trans hk_pos hx_mem.1
    have hx_ne0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    have hfl : ⌊x⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by exact_mod_cast hx_mem.1.le, by
        have hlt : x < (k : ℝ) + 1 := lt_of_le_of_ne hx_mem.2 hx_ne
        exact_mod_cast hlt⟩
    have hfr : ((Int.fract x : ℝ) : ℂ) = (x : ℂ) - (k : ℂ) := by
      unfold Int.fract; rw [hfl]; push_cast; rfl
    rw [hfr]
    calc ((x : ℂ) - (k : ℂ)) * (x : ℂ) ^ (-s - 1)
        = (x : ℂ) * (x : ℂ) ^ (-s - 1) - (k : ℂ) * (x : ℂ) ^ (-s - 1) := by ring
      _ = (x : ℂ) ^ (1 : ℂ) * (x : ℂ) ^ (-s - 1) - (k : ℂ) * (x : ℂ) ^ (-s - 1) := by
          rw [Complex.cpow_one]
      _ = (x : ℂ) ^ (-s) - (k : ℂ) * (x : ℂ) ^ (-s - 1) := by
          rw [← Complex.cpow_add _ _ hx_ne0]; congr 2; ring
  rw [hcongr]
  have hcont1 : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s)) (uIcc (k : ℝ) ((k : ℝ) + 1)) := by
    intro x hx
    rw [uIcc_of_le (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)] at hx
    have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le hk_pos hx.1
    exact ((hasDerivAt_ofReal_cpow_const hx_pos (-s)).continuousAt).continuousWithinAt
  have hcont2 : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s - 1)) (uIcc (k : ℝ) ((k : ℝ) + 1)) := by
    intro x hx
    rw [uIcc_of_le (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)] at hx
    have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le hk_pos hx.1
    exact ((hasDerivAt_ofReal_cpow_const hx_pos (-s - 1)).continuousAt).continuousWithinAt
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hms : -s ≠ 0 := neg_ne_zero.mpr hs0
  have hint1 : ∫ x in (k : ℝ)..((k : ℝ) + 1), (x : ℂ) ^ (-s) =
      (((k : ℂ) + 1) ^ (1 - s) - (k : ℂ) ^ (1 - s)) / (1 - s) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => (x : ℂ) ^ (1 - s) / (1 - s))
      (f' := fun x : ℝ => (x : ℂ) ^ (-s))
      (a := (k : ℝ)) (b := (k : ℝ) + 1)
      (fun x hx => by
        rw [uIcc_of_le (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)] at hx
        have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le hk_pos hx.1
        have hd := (hasDerivAt_ofReal_cpow_const hx_pos (1 - s)).div_const (1 - s)
        exact hd.congr_deriv (by
          rw [show (1 - s) - 1 = -s by ring, mul_div_cancel_left₀ _ h1s]))
      (hcont1.intervalIntegrable)
    rw [hftc]
    push_cast
    ring
  have hint2 : ∫ x in (k : ℝ)..((k : ℝ) + 1), (x : ℂ) ^ (-s - 1) =
      (((k : ℂ) + 1) ^ (-s) - (k : ℂ) ^ (-s)) / (-s) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => (x : ℂ) ^ (-s) / (-s))
      (f' := fun x : ℝ => (x : ℂ) ^ (-s - 1))
      (a := (k : ℝ)) (b := (k : ℝ) + 1)
      (fun x hx => by
        rw [uIcc_of_le (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)] at hx
        have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le hk_pos hx.1
        have hd := (hasDerivAt_ofReal_cpow_const hx_pos (-s)).div_const (-s)
        exact hd.congr_deriv (by rw [mul_div_cancel_left₀ _ hms]))
      (hcont2.intervalIntegrable)
    rw [hftc]
    push_cast
    ring
  have hsplit : ∫ x in (k : ℝ)..((k : ℝ) + 1), ((x : ℂ) ^ (-s) - (k : ℂ) * (x : ℂ) ^ (-s - 1)) =
      (∫ x in (k : ℝ)..((k : ℝ) + 1), (x : ℂ) ^ (-s)) -
        (k : ℂ) * ∫ x in (k : ℝ)..((k : ℝ) + 1), (x : ℂ) ^ (-s - 1) := by
    rw [intervalIntegral.integral_sub hcont1.intervalIntegrable
      (hcont2.intervalIntegrable.const_mul _), intervalIntegral.integral_const_mul]
  rw [hsplit, hint1, hint2]
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hpow_k : (k : ℂ) * (k : ℂ) ^ (-s) = (k : ℂ) ^ (1 - s) := by
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc (k : ℂ) * (k : ℂ) ^ (-s) = (k : ℂ) ^ (1 : ℂ) * (k : ℂ) ^ (-s) := by rw [Complex.cpow_one]
      _ = (k : ℂ) ^ (1 - s) := by rw [← Complex.cpow_add _ _ hk0]; ring_nf
  have hpow_k1 : ((k : ℂ) + 1) * ((k : ℂ) + 1) ^ (-s) = ((k : ℂ) + 1) ^ (1 - s) := by
    have hk10 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
    calc ((k : ℂ) + 1) * ((k : ℂ) + 1) ^ (-s)
        = ((k : ℂ) + 1) ^ (1 : ℂ) * ((k : ℂ) + 1) ^ (-s) := by rw [Complex.cpow_one]
      _ = ((k : ℂ) + 1) ^ (1 - s) := by rw [← Complex.cpow_add _ _ hk10]; ring_nf
  have h1 : -s * ((((k : ℂ) + 1) ^ (1 - s) - (k : ℂ) ^ (1 - s)) / (1 - s) -
      (k : ℂ) * ((((k : ℂ) + 1) ^ (-s) - (k : ℂ) ^ (-s)) / (-s))) =
      s * (((k : ℂ) + 1) ^ (1 - s) - (k : ℂ) ^ (1 - s)) / (s - 1) -
        (k : ℂ) * (((k : ℂ) + 1) ^ (-s) - (k : ℂ) ^ (-s)) := by
    have h1s_eq : (1 : ℂ) - s = -(s - 1) := by ring
    rw [h1s_eq]
    field_simp [hs0, hs1']
    ring
  rw [h1]
  have h2 : s * (((k : ℂ) + 1) ^ (1 - s) - (k : ℂ) ^ (1 - s)) / (s - 1) =
      (((k : ℂ) + 1) ^ (1 - s) - (k : ℂ) ^ (1 - s)) +
        (((k : ℂ) + 1) ^ (1 - s) - (k : ℂ) ^ (1 - s)) / (s - 1) := by
    field_simp [hs1']
    ring
  rw [h2]
  linear_combination hpow_k - hpow_k1

private lemma emZeta_partial (N : ℕ) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    1 / (s - 1) + 1 - s * ∫ x in (1 : ℝ)..((N : ℝ) + 1),
        ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) =
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + ((N : ℂ) + 1) ^ (-s) +
        ((N : ℂ) + 1) ^ (1 - s) / (s - 1) := by
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs
  induction N with
  | zero =>
    simp [Complex.one_cpow]; ring
  | succ N ih =>
    have hsplit : ∫ x in (1 : ℝ)..(((N + 1 : ℕ) : ℝ) + 1),
          ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) =
        (∫ x in (1 : ℝ)..((N : ℝ) + 1), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) +
        (∫ x in ((N : ℝ) + 1)..(((N + 1 : ℕ) : ℝ) + 1),
          ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) := by
      have hint_all := integrableOn_fract_mul_cpow hs
      have hint_a : IntervalIntegrable (fun x : ℝ => ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
          volume (1 : ℝ) ((N : ℝ) + 1) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) N])]
        exact hint_all.mono_set (fun x hx => hx.1)
      have hint_b : IntervalIntegrable (fun x : ℝ => ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
          volume ((N : ℝ) + 1) (((N + 1 : ℕ) : ℝ) + 1) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by push_cast; linarith)]
        exact hint_all.mono_set (fun x hx =>
          lt_of_le_of_lt (by linarith [Nat.cast_nonneg (α := ℝ) N] : (1 : ℝ) ≤ (N : ℝ) + 1) hx.1)
      exact (intervalIntegral.integral_add_adjacent_intervals hint_a hint_b).symm
    rw [hsplit, mul_add]
    have hstep := integral_fract_unit_step (N + 1) (by omega) hs0 hs1
    push_cast at hstep ⊢
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    push_cast
    linear_combination ih + hstep

private lemma emZeta_eq_riemannZeta_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    emZeta s = riemannZeta s := by
  have hs0 : 0 < s.re := lt_trans zero_lt_one hs
  have hs1 : s ≠ 1 := fun h => by rw [h] at hs; simp at hs
  have hs_ne0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs; linarith
  have hint := integrableOn_fract_mul_cpow hs0
  have hI : Tendsto (fun N : ℕ => ∫ x in (1 : ℝ)..((N : ℝ) + 1),
      ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
      atTop (nhds (∫ x in Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))) := by
    have ht := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1 hint tendsto_id
    exact ht.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hLHS : Tendsto (fun N : ℕ => 1 / (s - 1) + 1 - s * ∫ x in (1 : ℝ)..((N : ℝ) + 1),
      ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
      atTop (nhds (emZeta s)) := by
    unfold emZeta
    exact tendsto_const_nhds.sub (tendsto_const_nhds.mul hI)
  have hsum : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s))
      atTop (nhds (riemannZeta s)) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs]
    have hsumm : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ s) := by
      rw [← summable_norm_iff]
      have : (fun n : ℕ => ‖(1 : ℂ) / (n : ℂ) ^ s‖) = fun n : ℕ => ((n : ℝ) ^ s.re)⁻¹ := by
        funext n
        rcases n with _ | n
        · simp [Complex.zero_cpow hs_ne0, Real.zero_rpow hs0.ne']
        · rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n), one_div]
      rw [this]
      exact Real.summable_nat_rpow_inv.mpr hs
    have ht := hsumm.hasSum.tendsto_sum_nat
    have heq : ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) =
        ∑ n ∈ Finset.range (N + 1), (1 : ℂ) / (n : ℂ) ^ s := by
      intro N
      rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (by omega : 1 ≤ N + 1)]
      have h0 : ∑ n ∈ Finset.Ico (0 : ℕ) 1, (1 : ℂ) / (n : ℂ) ^ s = 0 := by
        simp [Complex.zero_cpow hs_ne0]
      rw [h0, zero_add]
      rw [show Finset.Ico 1 (N + 1) = Finset.Icc 1 N by ext n; simp]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Complex.cpow_neg, one_div]
    simp_rw [heq]
    exact ht.comp (tendsto_add_atTop_nat 1)
  have ht1 : Tendsto (fun N : ℕ => ((N : ℂ) + 1) ^ (-s)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ N : ℕ, ‖((N : ℂ) + 1) ^ (-s)‖ = ((N : ℝ) + 1) ^ (-s.re) := fun N => by
      have : ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, norm_cpow_ofReal_pos (by positivity)]; simp
    simp_rw [hnorm]
    exact (tendsto_rpow_neg_atTop hs0).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht2 : Tendsto (fun N : ℕ => ((N : ℂ) + 1) ^ (1 - s) / (s - 1)) atTop (nhds 0) := by
    have hbase : Tendsto (fun N : ℕ => ((N : ℂ) + 1) ^ (1 - s)) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ N : ℕ, ‖((N : ℂ) + 1) ^ (1 - s)‖ = ((N : ℝ) + 1) ^ (-(s.re - 1)) := fun N => by
        have : ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, norm_cpow_ofReal_pos (by positivity)]
        congr 1; simp
      simp_rw [hnorm]
      exact (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using hbase.div_const (s - 1)
  have hRHS : Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) +
      ((N : ℂ) + 1) ^ (-s) + ((N : ℂ) + 1) ^ (1 - s) / (s - 1))
      atTop (nhds (riemannZeta s)) := by
    simpa using (hsum.add ht1).add ht2
  have hEq : (fun N : ℕ => 1 / (s - 1) + 1 - s * ∫ x in (1 : ℝ)..((N : ℝ) + 1),
      ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) =
      fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) +
        ((N : ℂ) + 1) ^ (-s) + ((N : ℂ) + 1) ^ (1 - s) / (s - 1) :=
    funext fun N => emZeta_partial N hs0 hs1
  rw [hEq] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

private lemma differentiableAt_emZeta {s0 : ℂ} (hs0 : 0 < s0.re) (hs1 : s0 ≠ 1) :
    DifferentiableAt ℂ emZeta s0 := by
  have hI : DifferentiableAt ℂ
      (fun s : ℂ => ∫ x in Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) s0 := by
    set ε : ℝ := s0.re / 2 with hε_def
    have hε : 0 < ε := half_pos hs0
    set F : ℂ → ℝ → ℂ := fun s x => ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)
    set F' : ℂ → ℝ → ℂ := fun s x =>
      ((Int.fract x : ℝ) : ℂ) * ((x : ℂ) ^ (-s - 1) * (-Complex.log (x : ℂ)))
    set bound : ℝ → ℝ := fun x => x ^ (-(1 + ε)) * Real.log x
    have hbound_int : IntegrableOn bound (Ioi (1 : ℝ)) := by
      have hsub : IntegrableOn (fun x : ℝ => (2 / ε) * x ^ (-(1 + ε / 2))) (Ioi (1 : ℝ)) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (2 / ε)
      refine hsub.mono' ?_ ?_
      · exact ((measurable_id.pow_const _).mul Real.measurable_log).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 < x := lt_trans zero_lt_one hx
        have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx.le
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) hlog_nn)]
        have hlog_le : Real.log x ≤ (2 / ε) * x ^ (ε / 2) := by
          have h1 : Real.log (x ^ (ε / 2)) ≤ x ^ (ε / 2) :=
            le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 _)) (by linarith)
          rw [Real.log_rpow hx0] at h1
          calc Real.log x = (2 / ε) * ((ε / 2) * Real.log x) := by field_simp
            _ ≤ (2 / ε) * x ^ (ε / 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
        calc x ^ (-(1 + ε)) * Real.log x
            ≤ x ^ (-(1 + ε)) * ((2 / ε) * x ^ (ε / 2)) :=
              mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hx0.le _)
          _ = (2 / ε) * (x ^ (-(1 + ε)) * x ^ (ε / 2)) := by ring
          _ = (2 / ε) * x ^ (-(1 + ε / 2)) := by
              rw [← Real.rpow_add hx0]; congr 2; ring
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (bound := bound) (μ := volume.restrict (Ioi (1 : ℝ)))
      (Metric.ball_mem_nhds s0 hε)
      (Filter.Eventually.of_forall fun s => by
        refine Measurable.aestronglyMeasurable ?_
        exact (Complex.continuous_ofReal.measurable.comp measurable_fract).mul
          (Complex.continuous_ofReal.measurable.pow_const (-s - 1)))
      (integrableOn_fract_mul_cpow hs0)
      (by
        refine Measurable.aestronglyMeasurable ?_
        exact (Complex.continuous_ofReal.measurable.comp measurable_fract).mul
          ((Complex.continuous_ofReal.measurable.pow_const (-s0 - 1)).mul
            (Complex.measurable_log.comp Complex.continuous_ofReal.measurable).neg))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs_ball
        have hx0 : 0 < x := lt_trans zero_lt_one hx
        have hs_re : ε ≤ s.re := by
          have hdist : |s.re - s0.re| ≤ ‖s - s0‖ := by
            simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s0)
          have hlt : ‖s - s0‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hs_ball
          linarith [(abs_le.mp (hdist.trans hlt.le)).1]
        have hlogx : Complex.log (x : ℂ) = ((Real.log x : ℝ) : ℂ) :=
          (Complex.ofReal_log hx0.le).symm
        dsimp [F', bound]
        rw [norm_mul, norm_mul, norm_neg, hlogx, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Int.fract_nonneg x), Real.norm_of_nonneg (Real.log_nonneg hx.le),
          norm_cpow_ofReal_pos hx0]
        have hre : (-s - 1).re = -s.re - 1 := by simp
        rw [hre]
        have hpow_le : x ^ (-s.re - 1) ≤ x ^ (-(1 + ε)) :=
          Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
        calc Int.fract x * (x ^ (-s.re - 1) * Real.log x)
            ≤ 1 * (x ^ (-(1 + ε)) * Real.log x) := by
              refine mul_le_mul (Int.fract_lt_one x).le
                (mul_le_mul_of_nonneg_right hpow_le (Real.log_nonneg hx.le))
                (mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.log_nonneg hx.le)) zero_le_one
          _ = x ^ (-(1 + ε)) * Real.log x := one_mul _)
      hbound_int
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s _
        have hx0 : 0 < x := lt_trans zero_lt_one hx
        have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
        have h1 : HasDerivAt (fun w : ℂ => -w - 1) (-1 : ℂ) s := by
          simpa using (hasDerivAt_id s).neg.sub_const 1
        have h2 : HasDerivAt (fun w : ℂ => (x : ℂ) ^ (-w - 1))
            ((x : ℂ) ^ (-s - 1) * Complex.log (x : ℂ) * (-1)) s :=
          h1.const_cpow (Or.inl hx_ne)
        have h3 := h2.const_mul ((Int.fract x : ℝ) : ℂ)
        exact h3.congr_deriv (by ring))
    exact hd.2.differentiableAt
  unfold emZeta
  have h1 : DifferentiableAt ℂ (fun s : ℂ => (1 : ℂ) / (s - 1)) s0 :=
    (differentiableAt_const 1).div ((differentiableAt_id).sub_const 1) (sub_ne_zero.mpr hs1)
  exact (h1.add (differentiableAt_const 1)).sub (differentiableAt_id.mul hI)

private lemma emZeta_eq_riemannZeta_of_im_ne_zero {s : ℂ} (hs : 0 < s.re) (him : s.im ≠ 0) :
    emZeta s = riemannZeta s := by
  rcases lt_or_gt_of_ne him with hneg | hpos
  · -- Fourth quadrant `{w | 0 < w.re ∧ w.im < 0}`
    set U : Set ℂ := {w : ℂ | 0 < w.re ∧ w.im < 0}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_im continuous_const)
    have hU_conv : Convex ℝ U := by
      intro x hx y hy a b ha hb hab
      refine ⟨?_, ?_⟩
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        by_cases ha0 : a = 0
        · subst ha0; have hb1 : b = 1 := by linarith
          subst hb1; simpa using hy.1
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          nlinarith [hx.1, hy.1]
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        by_cases ha0 : a = 0
        · subst ha0; have hb1 : b = 1 := by linarith
          subst hb1; simpa using hy.2
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          nlinarith [hx.2, hy.2]
    have hd1 : DifferentiableOn ℂ emZeta U := fun w hw =>
      (differentiableAt_emZeta hw.1 (fun h => by
        have := congrArg Complex.im h; simp at this; linarith [hw.2])).differentiableWithinAt
    have hd2 : DifferentiableOn ℂ riemannZeta U := fun w hw =>
      (differentiableAt_riemannZeta (fun h => by
        have := congrArg Complex.im h; simp at this; linarith [hw.2])).differentiableWithinAt
    have h1 : AnalyticOnNhd ℂ emZeta U := hd1.analyticOnNhd hU_open
    have h2 : AnalyticOnNhd ℂ riemannZeta U := hd2.analyticOnNhd hU_open
    have hz0 : (2 : ℂ) - Complex.I ∈ U := by simp [U]
    have hfreq : ∃ᶠ w in 𝓝[≠] ((2 : ℂ) - Complex.I), emZeta w = riemannZeta w := by
      have hnhds : {w : ℂ | 1 < w.re} ∈ 𝓝 ((2 : ℂ) - Complex.I) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
      exact (Filter.Eventually.mono (nhdsWithin_le_nhds hnhds)
        (fun w hw => emZeta_eq_riemannZeta_of_one_lt hw)).frequently
    exact h1.eqOn_of_preconnected_of_frequently_eq h2 hU_conv.isPreconnected hz0 hfreq ⟨hs, hneg⟩
  · -- First quadrant `{w | 0 < w.re ∧ 0 < w.im}`
    set U : Set ℂ := {w : ℂ | 0 < w.re ∧ 0 < w.im}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_const Complex.continuous_im)
    have hU_conv : Convex ℝ U := by
      intro x hx y hy a b ha hb hab
      refine ⟨?_, ?_⟩
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        by_cases ha0 : a = 0
        · subst ha0; have hb1 : b = 1 := by linarith
          subst hb1; simpa using hy.1
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          nlinarith [hx.1, hy.1]
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        by_cases ha0 : a = 0
        · subst ha0; have hb1 : b = 1 := by linarith
          subst hb1; simpa using hy.2
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          nlinarith [hx.2, hy.2]
    have hd1 : DifferentiableOn ℂ emZeta U := fun w hw =>
      (differentiableAt_emZeta hw.1 (fun h => by
        have := congrArg Complex.im h; simp at this; linarith [hw.2])).differentiableWithinAt
    have hd2 : DifferentiableOn ℂ riemannZeta U := fun w hw =>
      (differentiableAt_riemannZeta (fun h => by
        have := congrArg Complex.im h; simp at this; linarith [hw.2])).differentiableWithinAt
    have h1 : AnalyticOnNhd ℂ emZeta U := hd1.analyticOnNhd hU_open
    have h2 : AnalyticOnNhd ℂ riemannZeta U := hd2.analyticOnNhd hU_open
    have hz0 : (2 : ℂ) + Complex.I ∈ U := by simp [U]
    have hfreq : ∃ᶠ w in 𝓝[≠] ((2 : ℂ) + Complex.I), emZeta w = riemannZeta w := by
      have hnhds : {w : ℂ | 1 < w.re} ∈ 𝓝 ((2 : ℂ) + Complex.I) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
      exact (Filter.Eventually.mono (nhdsWithin_le_nhds hnhds)
        (fun w hw => emZeta_eq_riemannZeta_of_one_lt hw)).frequently
    exact h1.eqOn_of_preconnected_of_frequently_eq h2 hU_conv.isPreconnected hz0 hfreq ⟨hs, hpos⟩

/-- Elementary polynomial upper bound on `ζ(s)` for `Re s ≥ 1/5` and `|Im s| ≥ 2`. -/
lemma norm_riemannZeta_le_of_re_ge_one_fifth {s : ℂ} (hre : (1 / 5 : ℝ) ≤ s.re)
    (him : (2 : ℝ) ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 2 + 5 * ‖s‖ := by
  have him0 : s.im ≠ 0 := fun h => by rw [h] at him; norm_num at him
  rw [← emZeta_eq_riemannZeta_of_im_ne_zero (by linarith) him0]
  unfold emZeta
  have h1 : ‖(1 : ℂ) / (s - 1)‖ ≤ 1 / 2 := by
    rw [norm_div, norm_one]
    have hsub : (2 : ℝ) ≤ ‖s - 1‖ := by
      calc (2 : ℝ) ≤ |s.im| := him
        _ = |(s - 1).im| := by simp
        _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hI_le : ‖∫ x in Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ ≤ 5 := by
    have hdom : IntegrableOn (fun x : ℝ => x ^ (-(6 / 5 : ℝ))) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    have hval : ∫ x in Ioi (1 : ℝ), x ^ (-(6 / 5 : ℝ)) = 5 := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
      norm_num
    calc ‖∫ x in Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖
        ≤ ∫ x in Ioi (1 : ℝ), ‖((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioi (1 : ℝ), x ^ (-(6 / 5 : ℝ)) := by
          refine setIntegral_mono_on ?_ hdom measurableSet_Ioi fun x hx => ?_
          · exact (integrableOn_fract_mul_cpow (by linarith)).norm
          · have hx0 : 0 < x := lt_trans zero_lt_one hx
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg x),
              norm_cpow_ofReal_pos hx0]
            have hre' : (-s - 1).re = -s.re - 1 := by simp
            rw [hre']
            calc Int.fract x * x ^ (-s.re - 1)
                ≤ 1 * x ^ (-(6 / 5 : ℝ)) :=
                  mul_le_mul (Int.fract_lt_one x).le
                    (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith))
                    (Real.rpow_nonneg hx0.le _) zero_le_one
              _ = x ^ (-(6 / 5 : ℝ)) := one_mul _
      _ = 5 := hval
  calc ‖1 / (s - 1) + 1 - s * ∫ x in Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖
      ≤ ‖1 / (s - 1) + 1‖ + ‖s * ∫ x in Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ :=
        norm_sub_le _ _
    _ ≤ (‖(1 : ℂ) / (s - 1)‖ + ‖(1 : ℂ)‖) +
          ‖s‖ * ‖∫ x in Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ := by
        gcongr; exact norm_add_le _ _; exact (norm_mul _ _).le
    _ ≤ (1 / 2 + 1) + ‖s‖ * 5 := by rw [norm_one]; gcongr
    _ ≤ 2 + 5 * ‖s‖ := by linarith

/-- General-cutoff Euler–Maclaurin tail bound for `ζ(s)` on `Re s > 0, Im s ≠ 0`:
`‖ζ(s) - ∑_{n=1}^N n^{-s}‖ ≤ (N+1)^{-Re s} + (N+1)^{1 - Re s} / |Im s| + (‖s‖ / Re s) * (N+1)^{-Re s}`. -/
lemma norm_riemannZeta_sub_partial_le (N : ℕ) {s : ℂ} (hre : 0 < s.re) (him : s.im ≠ 0) :
    ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤
      ((N : ℝ) + 1) ^ (-s.re) + ((N : ℝ) + 1) ^ (1 - s.re) / |s.im| +
        ‖s‖ / s.re * ((N : ℝ) + 1) ^ (-s.re) := by
  have hs1 : s ≠ 1 := fun h => by rw [h] at him; simp at him
  have hN1_ge1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hsplit : ∫ x in Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) =
      (∫ x in (1 : ℝ)..((N : ℝ) + 1), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) +
      (∫ x in Ioi ((N : ℝ) + 1), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) := by
    have hint := integrableOn_fract_mul_cpow hre
    have hunion : Ioi (1 : ℝ) = Ioc (1 : ℝ) ((N : ℝ) + 1) ∪ Ioi ((N : ℝ) + 1) :=
      (Set.Ioc_union_Ioi_eq_Ioi hN1_ge1).symm
    have hdisj : Disjoint (Ioc (1 : ℝ) ((N : ℝ) + 1)) (Ioi ((N : ℝ) + 1)) :=
      Set.Ioc_disjoint_Ioi_same
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hint.mono_set (fun x hx => hx.1))
      (hint.mono_set (fun x hx => lt_of_le_of_lt hN1_ge1 hx)),
      intervalIntegral.integral_of_le hN1_ge1]
  have hrep : riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) =
      ((N : ℂ) + 1) ^ (-s) + ((N : ℂ) + 1) ^ (1 - s) / (s - 1) -
      s * ∫ x in Ioi ((N : ℝ) + 1), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
    rw [← emZeta_eq_riemannZeta_of_im_ne_zero hre him]
    unfold emZeta
    rw [hsplit, mul_add]
    have hpart := emZeta_partial N hre hs1
    linear_combination hpart
  rw [hrep]
  have hterm1 : ‖((N : ℂ) + 1) ^ (-s)‖ = ((N : ℝ) + 1) ^ (-s.re) := by
    rw [show ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_ofReal_pos hN1_pos]
    simp
  have hterm2 : ‖((N : ℂ) + 1) ^ (1 - s) / (s - 1)‖ ≤ ((N : ℝ) + 1) ^ (1 - s.re) / |s.im| := by
    rw [norm_div, show ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_ofReal_pos hN1_pos]
    have hre' : (1 - s).re = 1 - s.re := by simp
    rw [hre']
    have him_pos : 0 < |s.im| := abs_pos.mpr him
    have hsub : |s.im| ≤ ‖s - 1‖ := by
      calc |s.im| = |(s - 1).im| := by simp
        _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hN1_pos.le _) him_pos hsub
  have hterm3 : ‖∫ x in Ioi ((N : ℝ) + 1), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ ≤
      ((N : ℝ) + 1) ^ (-s.re) / s.re := by
    have hdom : IntegrableOn (fun x : ℝ => x ^ (-s.re - 1)) (Ioi ((N : ℝ) + 1)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hN1_pos
    have hval : ∫ x in Ioi ((N : ℝ) + 1), x ^ (-s.re - 1) = ((N : ℝ) + 1) ^ (-s.re) / s.re := by
      rw [integral_Ioi_rpow_of_lt (by linarith) hN1_pos]
      have : -s.re - 1 + 1 = -s.re := by ring
      rw [this]; ring
    calc ‖∫ x in Ioi ((N : ℝ) + 1), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖
        ≤ ∫ x in Ioi ((N : ℝ) + 1), ‖((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioi ((N : ℝ) + 1), x ^ (-s.re - 1) := by
          refine setIntegral_mono_on ?_ hdom measurableSet_Ioi fun x hx => ?_
          · exact ((integrableOn_fract_mul_cpow hre).mono_set
              (fun x hx => lt_of_le_of_lt hN1_ge1 hx)).norm
          · have hx0 : 0 < x := lt_trans hN1_pos hx
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg x),
              norm_cpow_ofReal_pos hx0]
            have hre' : (-s - 1).re = -s.re - 1 := by simp
            rw [hre']
            calc Int.fract x * x ^ (-s.re - 1)
                ≤ 1 * x ^ (-s.re - 1) :=
                  mul_le_mul_of_nonneg_right (Int.fract_lt_one x).le (Real.rpow_nonneg hx0.le _)
              _ = x ^ (-s.re - 1) := one_mul _
      _ = ((N : ℝ) + 1) ^ (-s.re) / s.re := hval
  calc ‖((N : ℂ) + 1) ^ (-s) + ((N : ℂ) + 1) ^ (1 - s) / (s - 1) -
        s * ∫ x in Ioi ((N : ℝ) + 1), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖
      ≤ ‖((N : ℂ) + 1) ^ (-s) + ((N : ℂ) + 1) ^ (1 - s) / (s - 1)‖ +
        ‖s * ∫ x in Ioi ((N : ℝ) + 1), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ :=
        norm_sub_le _ _
    _ ≤ (‖((N : ℂ) + 1) ^ (-s)‖ + ‖((N : ℂ) + 1) ^ (1 - s) / (s - 1)‖) +
        ‖s‖ * ‖∫ x in Ioi ((N : ℝ) + 1), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ := by
        gcongr; exact norm_add_le _ _; exact (norm_mul _ _).le
    _ ≤ (((N : ℝ) + 1) ^ (-s.re) + ((N : ℝ) + 1) ^ (1 - s.re) / |s.im|) +
        ‖s‖ * (((N : ℝ) + 1) ^ (-s.re) / s.re) := by rw [hterm1]; gcongr
    _ = ((N : ℝ) + 1) ^ (-s.re) + ((N : ℝ) + 1) ^ (1 - s.re) / |s.im| +
        ‖s‖ / s.re * ((N : ℝ) + 1) ^ (-s.re) := by ring

/-! ### 2. Lower bound `‖ζ(2 + i t)‖ ≥ 1/4` -/

lemma quarter_le_norm_riemannZeta_two_add_I (t : ℝ) :
    (1 / 4 : ℝ) ≤ ‖riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  set s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = 2 := by simp [s]
  have hs1 : 1 < s.re := by linarith
  have hs_ne0 : s ≠ 0 := fun h => by rw [h] at hs1; simp at hs1; linarith
  rw [zeta_eq_tsum_one_div_nat_cpow hs1]
  have hsumm : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ s) := by
    rw [← summable_norm_iff]
    have : (fun n : ℕ => ‖(1 : ℂ) / (n : ℂ) ^ s‖) = fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹ := by
      funext n
      rcases n with _ | n
      · simp [Complex.zero_cpow hs_ne0]
      · rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n), hs_re, one_div]
    rw [this]
    exact Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hsplit : ∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ s =
      (1 : ℂ) + ∑' n : ℕ, (1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ s := by
    rw [hsumm.tsum_eq_zero_add]
    have hsumm1 : Summable (fun n : ℕ => (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) :=
      hsumm.comp_injective Nat.succ_injective
    rw [hsumm1.tsum_eq_zero_add]
    have h0 : (1 : ℂ) / ((0 : ℕ) : ℂ) ^ s = 0 := by simp [Complex.zero_cpow hs_ne0]
    have h1 : (1 : ℂ) / ((1 : ℕ) : ℂ) ^ s = 1 := by simp
    simp only [h0, h1, zero_add]
  rw [hsplit]
  have htail_le : ‖∑' n : ℕ, (1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ s‖ ≤ 3 / 4 := by
    have hsumm2 : Summable (fun n : ℕ => ‖(1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ s‖) :=
      hsumm.norm.comp_injective (fun a b (h : a + 2 = b + 2) => by omega)
    have hnorm_eq : ∀ n : ℕ, ‖(1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ s‖ = (1 : ℝ) / (((n : ℝ) + 2) ^ 2) := by
      intro n
      rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (by omega), hs_re]
      push_cast
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have htele_summ : Summable (fun n : ℕ => (1 : ℝ) / (((n : ℝ) + 2) * ((n : ℝ) + 3))) := by
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
        ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective
          (fun a b (h : a + 2 = b + 2) => by omega : Function.Injective (fun n : ℕ => n + 2)))
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat, one_div]
      exact inv_anti₀ (by positivity) (by nlinarith)
    have htsum_tele : ∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 2) * ((n : ℝ) + 3)) = 1 / 2 := by
      have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 : ℝ) / (((n : ℝ) + 2) * ((n : ℝ) + 3)) =
          1 / 2 - 1 / ((N : ℝ) + 2) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast; field_simp; ring
      have ht : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
          (1 : ℝ) / (((n : ℝ) + 2) * ((n : ℝ) + 3))) atTop (nhds (1 / 2)) := by
        simp_rw [hpart]
        have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 2)) atTop (nhds 0) := by
          simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub hinv
      exact tendsto_nhds_unique htele_summ.hasSum.tendsto_sum_nat ht
    have hs2 : Summable (fun n : ℕ => (1 : ℝ) / (((n : ℝ) + 2) ^ 2)) :=
      hsumm2.congr hnorm_eq
    have hsum_split : ∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 2) ^ 2) =
        1 / 4 + ∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 3) ^ 2) := by
      rw [hs2.tsum_eq_zero_add]
      have h0 : (1 : ℝ) / (((0 : ℕ) : ℝ) + 2) ^ 2 = 1 / 4 := by norm_num
      rw [h0]
      congr 1; exact tsum_congr fun n => by push_cast; ring_nf
    calc ‖∑' n : ℕ, (1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ s‖
        ≤ ∑' n : ℕ, ‖(1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ s‖ := norm_tsum_le_tsum_norm hsumm2
      _ = ∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 2) ^ 2) := by simp_rw [hnorm_eq]
      _ = 1 / 4 + ∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 3) ^ 2) := hsum_split
      _ ≤ 1 / 4 + ∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
          refine add_le_add le_rfl (Summable.tsum_le_tsum (fun n => ?_) ?_ htele_summ)
          · exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
          · exact (hs2.comp_injective Nat.succ_injective).congr fun n => by
              simp only [Function.comp_apply, Nat.cast_succ]; ring_nf
      _ = 1 / 4 + 1 / 2 := by rw [htsum_tele]
      _ = 3 / 4 := by norm_num
  have hrev := norm_sub_norm_le (1 : ℂ) (-(∑' n : ℕ, (1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ s))
  rw [sub_neg_eq_add, norm_one, norm_neg] at hrev
  linarith

/-! ### 3. Functional-equation symmetry `zetaMultNat (1 - ρ) = zetaMultNat ρ` -/

private lemma analyticAt_riemannZeta_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ riemannZeta s := by
  have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
  exact (hd.analyticOnNhd isOpen_compl_singleton) s hs

lemma zetaMultNat_one_sub {ρ : ℂ} (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1) :
    zetaMultNat (1 - ρ) = zetaMultNat ρ := by
  unfold zetaMultNat
  set g : ℂ → ℂ := fun s =>
    2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos ((Real.pi : ℂ) * s / 2)
  have hg_an : AnalyticAt ℂ g ρ := by
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hdiff : DifferentiableOn ℂ g {s : ℂ | 0 < s.re} := by
      intro s hs
      have hs_pos : 0 < s.re := hs
      have hΓs : DifferentiableAt ℂ Complex.Gamma s :=
        Complex.differentiableAt_Gamma s (fun m => fun h => by
          have hre := congrArg Complex.re h; simp at hre; linarith)
      have hpow : DifferentiableAt ℂ (fun w : ℂ => (2 * (Real.pi : ℂ)) ^ (-w)) s :=
        ((differentiableAt_id : DifferentiableAt ℂ id s).neg).const_cpow (Or.inl h2pi)
      have hcos : DifferentiableAt ℂ (fun w : ℂ => Complex.cos ((Real.pi : ℂ) * w / 2)) s :=
        (Complex.differentiable_cos _).comp s
          (((differentiableAt_const _).mul differentiableAt_id).div_const 2)
      exact ((((differentiableAt_const 2).mul hpow).mul hΓs).mul hcos).differentiableWithinAt
    exact (hdiff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)) ρ hre0
  have hg_ne : g ρ ≠ 0 := by
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hpow : (2 * (Real.pi : ℂ)) ^ (-ρ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero h2pi]; exact Complex.exp_ne_zero _
    have hΓ : Complex.Gamma ρ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre0
    have hcos : Complex.cos ((Real.pi : ℂ) * ρ / 2) ≠ 0 := by
      intro hc
      rw [Complex.cos_eq_zero_iff] at hc
      obtain ⟨k, hk⟩ := hc
      have hre := congrArg Complex.re hk
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      have hre_l : ((Real.pi : ℂ) * ρ / 2).re = Real.pi * ρ.re / 2 := by simp
      have hre_r : ((2 * (k : ℂ) + 1) * (Real.pi : ℂ) / 2).re = (2 * (k : ℝ) + 1) * Real.pi / 2 := by
        simp
      rw [hre_l, hre_r] at hre
      have h1 : ρ.re = 2 * (k : ℝ) + 1 := by
        have h2 : Real.pi * ρ.re = Real.pi * (2 * (k : ℝ) + 1) := by linarith
        exact mul_left_cancel₀ hpi.ne' h2
      have h0lt : (0 : ℝ) < ((2 * k + 1 : ℤ) : ℝ) := by push_cast; linarith
      have hlt1 : ((2 * k + 1 : ℤ) : ℝ) < (1 : ℝ) := by push_cast; linarith
      have h0' : (0 : ℤ) < 2 * k + 1 := by exact_mod_cast h0lt
      have h1' : 2 * k + 1 < (1 : ℤ) := by exact_mod_cast hlt1
      omega
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow) hΓ) hcos
  have hfe : (fun s : ℂ => riemannZeta (1 - s)) =ᶠ[𝓝 ρ] fun s => g s * riemannZeta s := by
    have hmem : {s : ℂ | 0 < s.re ∧ s.re < 1} ∈ 𝓝 ρ :=
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds ⟨hre0, hre1⟩
    filter_upwards [hmem] with s hs
    have hne_neg : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n h => by
      have hre := congrArg Complex.re h; simp at hre; linarith [hs.1]
    have hne1 : s ≠ 1 := fun h => by
      have hre := congrArg Complex.re h; simp at hre; linarith [hs.2]
    simpa [g] using riemannZeta_one_sub hne_neg hne1
  have hζ_an : AnalyticAt ℂ riemannZeta ρ :=
    analyticAt_riemannZeta_of_ne_one (fun h => by rw [h] at hre1; simp at hre1)
  have hord1 : analyticOrderAt (fun s : ℂ => riemannZeta (1 - s)) ρ =
      analyticOrderAt riemannZeta ρ := by
    rw [analyticOrderAt_congr hfe]
    change analyticOrderAt (g * riemannZeta) ρ = analyticOrderAt riemannZeta ρ
    rw [analyticOrderAt_mul hg_an hζ_an,
      hg_an.analyticOrderAt_eq_zero.mpr hg_ne, zero_add]
  have hζ_an' : AnalyticAt ℂ riemannZeta (1 - ρ) :=
    analyticAt_riemannZeta_of_ne_one (fun h => by
      have hre := congrArg Complex.re h; simp at hre; linarith)
  have hcomp : analyticOrderAt (fun s : ℂ => riemannZeta (1 - s)) ρ =
      analyticOrderAt riemannZeta (1 - ρ) := by
    rcases hζ_an'.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · have h1 : analyticOrderAt riemannZeta (1 - ρ) = ⊤ := analyticOrderAt_eq_top.mpr hzero
      have h2 : analyticOrderAt (fun s : ℂ => riemannZeta (1 - s)) ρ = ⊤ := by
        rw [analyticOrderAt_eq_top]
        have hcont : ContinuousAt (fun s : ℂ => (1 : ℂ) - s) ρ := by fun_prop
        exact hcont.eventually hzero
      rw [h1, h2]
    · have hne_top : analyticOrderAt riemannZeta (1 - ρ) ≠ ⊤ := by
        intro htop
        have hzero := analyticOrderAt_eq_top.mp htop
        have : ∀ᶠ z in 𝓝[≠] (1 - ρ), False := by
          filter_upwards [nhdsWithin_le_nhds hzero, hne] with z h0 h1 using h1 h0
        exact Filter.NeBot.ne (inferInstance : Filter.NeBot (𝓝[≠] (1 - ρ))) (by simpa using this)
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
      rw [← hn]
      obtain ⟨h, hh_an, hh_ne, hh_eq⟩ := hζ_an'.analyticOrderAt_eq_natCast.mp hn.symm
      have hcomp_an : AnalyticAt ℂ (fun s : ℂ => riemannZeta (1 - s)) ρ :=
        hζ_an'.comp (analyticAt_const.sub analyticAt_id)
      rw [hcomp_an.analyticOrderAt_eq_natCast]
      refine ⟨fun s => (-1 : ℂ) ^ n * h (1 - s),
        analyticAt_const.mul (hh_an.comp (analyticAt_const.sub analyticAt_id)),
        mul_ne_zero (pow_ne_zero n (by norm_num)) hh_ne, ?_⟩
      have hcont : ContinuousAt (fun s : ℂ => (1 : ℂ) - s) ρ := by fun_prop
      filter_upwards [hcont.eventually hh_eq] with s hs
      simp only [smul_eq_mul] at hs ⊢
      rw [hs]
      have hsub : (1 : ℂ) - s - (1 - ρ) = -(s - ρ) := by ring
      rw [hsub, neg_eq_neg_one_mul, mul_pow]
      ring
  rw [← hcomp, hord1]

/-! ### 4. Unit-strip zero count via Jensen's inequality -/

private lemma divisor_eq_zetaMultNat {c : ℂ} {r : ℝ} {ρ : ℂ}
    (h_an : AnalyticOnNhd ℂ riemannZeta (closedBall c |r|))
    (hρ : ρ ∈ closedBall c |r|) :
    ((divisor riemannZeta (closedBall c |r|) ρ : ℤ) : ℝ) = (zetaMultNat ρ : ℝ) := by
  rw [h_an.divisor_apply hρ]
  unfold zetaMultNat
  cases h : analyticOrderAt riemannZeta ρ with
  | top => simp
  | coe n => simp

/-- Unit vertical strip `[1/2, 1] × [t₀ - 1/2, t₀ + 1/2]` at `|t₀| ≥ 5`:
sum of multiplicities of `ζ`-zeros is `≤ log(4(5|t₀| + 22)) / log(9/8)`. -/
lemma sum_zetaMultNat_unit_strip_le (T t₀ : ℝ) (ht₀ : 5 ≤ |t₀|) :
    ∑ ρ ∈ (zetaZerosUpTo T).filter (fun ρ => (1 / 2 : ℝ) ≤ ρ.re ∧ |ρ.im - t₀| ≤ 1 / 2),
        (zetaMultNat ρ : ℝ) ≤
      Real.log (4 * (5 * |t₀| + 22)) / Real.log (9 / 8) := by
  set c : ℂ := (2 : ℂ) + (t₀ : ℂ) * Complex.I
  set r : ℝ := 8 / 5
  set R : ℝ := 9 / 5
  set M : ℝ := 5 * |t₀| + 22
  have hr_pos : 0 < |r| := by norm_num [r]
  have hrR : |r| < |R| := by norm_num [r, R]
  have hM1 : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg t₀]
  have hc_re : c.re = 2 := by simp [c]
  have hc_im : c.im = t₀ := by simp [c]
  have hc_norm : ‖c‖ ≤ 2 + |t₀| := by
    calc ‖c‖ ≤ ‖(2 : ℂ)‖ + ‖(t₀ : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = 2 + |t₀| := by simp [Complex.norm_real]
  have hball_re_im : ∀ z ∈ closedBall c |R|, (1 / 5 : ℝ) ≤ z.re ∧ (2 : ℝ) ≤ |z.im| ∧ ‖z‖ ≤ |t₀| + 4 := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hRabs : |R| = 9 / 5 := by norm_num [R]
    rw [hRabs] at hz
    have hre_diff : |z.re - 2| ≤ 9 / 5 := by
      calc |z.re - 2| = |(z - c).re| := by simp [hc_re]
        _ ≤ ‖z - c‖ := Complex.abs_re_le_norm _
        _ ≤ 9 / 5 := hz
    have him_diff : |z.im - t₀| ≤ 9 / 5 := by
      calc |z.im - t₀| = |(z - c).im| := by simp [hc_im]
        _ ≤ ‖z - c‖ := Complex.abs_im_le_norm _
        _ ≤ 9 / 5 := hz
    refine ⟨by linarith [(abs_le.mp hre_diff).1], ?_, ?_⟩
    · have htri := abs_sub_abs_le_abs_sub t₀ z.im
      rw [abs_sub_comm] at htri
      linarith
    · calc ‖z‖ = ‖(z - c) + c‖ := by ring_nf
        _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ 9 / 5 + (2 + |t₀|) := by linarith
        _ ≤ |t₀| + 4 := by linarith
  have h_an : AnalyticOnNhd ℂ riemannZeta (closedBall c |R|) := fun z hz => by
    have ⟨_, him, _⟩ := hball_re_im z hz
    exact analyticAt_riemannZeta_of_ne_one (fun h => by rw [h] at him; simp at him; norm_num at him)
  have hc_lb : (1 / 4 : ℝ) ≤ ‖riemannZeta c‖ := quarter_le_norm_riemannZeta_two_add_I t₀
  have hc_ne : riemannZeta c ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hc_lb; linarith
  have hf_bd : ∀ z ∈ sphere c |R|, ‖riemannZeta z‖ ≤ M := fun z hz => by
    have ⟨hre, him, hzn⟩ := hball_re_im z (sphere_subset_closedBall hz)
    have h1 := norm_riemannZeta_le_of_re_ge_one_fifth hre him
    dsimp [M]; linarith
  have hjensen := h_an.sum_divisor_le hr_pos hrR hM1 hc_ne hf_bd
  have hsub_ball : ∀ ρ ∈ (zetaZerosUpTo T).filter
      (fun ρ => (1 / 2 : ℝ) ≤ ρ.re ∧ |ρ.im - t₀| ≤ 1 / 2), ρ ∈ closedBall c |r| := by
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    have hstrip := zetaZerosUpTo_subset_strip T ρ hρ.1
    rw [mem_closedBall, dist_eq_norm, show |r| = 8 / 5 by norm_num [r]]
    have hsq : ‖ρ - c‖ ^ 2 ≤ (8 / 5 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h1 : (ρ - c).re = ρ.re - 2 := by simp [hc_re]
      have h2 : (ρ - c).im = ρ.im - t₀ := by simp [hc_im]
      rw [h1, h2]
      have hre_bd : (ρ.re - 2) * (ρ.re - 2) ≤ (3 / 2 : ℝ) ^ 2 := by nlinarith [hρ.2.1, hstrip.2]
      have him_bd : (ρ.im - t₀) * (ρ.im - t₀) ≤ (1 / 2 : ℝ) ^ 2 := by
        have := abs_le.mp hρ.2.2; nlinarith
      nlinarith
    nlinarith [norm_nonneg (ρ - c)]
  have h_an_r : AnalyticOnNhd ℂ riemannZeta (closedBall c |r|) :=
    h_an.mono (closedBall_subset_closedBall hrR.le)
  set S := (zetaZerosUpTo T).filter (fun ρ => (1 / 2 : ℝ) ≤ ρ.re ∧ |ρ.im - t₀| ≤ 1 / 2)
  have hS_le : ∑ ρ ∈ S, (zetaMultNat ρ : ℝ) ≤
      ((∑ᶠ u, divisor riemannZeta (closedBall c |r|) u : ℤ) : ℝ) := by
    have hfin : (divisor riemannZeta (closedBall c |r|)).support.Finite :=
      (divisor riemannZeta (closedBall c |r|)).finiteSupport (isCompact_closedBall _ _)
    have hfin_eq : ∑ᶠ u, divisor riemannZeta (closedBall c |r|) u =
        ∑ u ∈ hfin.toFinset ∪ S, divisor riemannZeta (closedBall c |r|) u :=
      finsum_eq_sum_of_support_subset _ (fun u hu => Finset.mem_union_left S (hfin.mem_toFinset.mpr hu))
    rw [hfin_eq]
    push_cast
    calc ∑ ρ ∈ S, (zetaMultNat ρ : ℝ)
        = ∑ ρ ∈ S, ((divisor riemannZeta (closedBall c |r|) ρ : ℤ) : ℝ) := by
          refine Finset.sum_congr rfl fun ρ hρ => (divisor_eq_zetaMultNat h_an_r (hsub_ball ρ hρ)).symm
      _ ≤ ∑ ρ ∈ hfin.toFinset ∪ S, ((divisor riemannZeta (closedBall c |r|) ρ : ℤ) : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun u _ _ => ?_
          exact_mod_cast h_an_r.divisor_nonneg u
  have hlog_le : Real.log (M / ‖riemannZeta c‖) / Real.log (R / r) ≤
      Real.log (4 * (5 * |t₀| + 22)) / Real.log (9 / 8) := by
    have hRr : R / r = 9 / 8 := by norm_num [R, r]
    rw [hRr]
    have hlog98 : 0 < Real.log (9 / 8 : ℝ) := Real.log_pos (by norm_num)
    refine div_le_div_of_nonneg_right ?_ hlog98.le
    refine Real.log_le_log (div_pos (by linarith) (norm_pos_iff.mpr hc_ne)) ?_
    rw [div_le_iff₀ (norm_pos_iff.mpr hc_ne)]
    have hM_nn : 0 ≤ M := by linarith
    calc M = (4 * M) * (1 / 4) := by ring
      _ ≤ (4 * M) * ‖riemannZeta c‖ := mul_le_mul_of_nonneg_left hc_lb (by linarith)
  linarith

/-! ### 5. Main theorem: `zeta_zero_count_RvM_proved : ZetaZeroCountRvM` (0 axioms) -/

/-- **Riemann–von Mangoldt zero-counting upper bound (0 axioms)**:
`∃ C > 0, ∀ T ≥ 2, ∑ ρ ∈ zetaZerosUpTo T, (zetaMultNat ρ : ℝ) ≤ C * T * Real.log T`. -/
theorem zeta_zero_count_RvM_proved : ZetaZeroCountRvM := by
  set B5 : ℝ := ∑ ρ ∈ zetaZerosUpTo 5, (zetaMultNat ρ : ℝ)
  have hB5_nn : 0 ≤ B5 := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  set K0 : ℝ := 1 / Real.log (9 / 8)
  have hK0_pos : 0 < K0 := div_pos one_pos (Real.log_pos (by norm_num))
  -- For T ≥ 2: `log(4(5(T+1) + 22)) = log(20 T + 108) ≤ log(74 T) = log 74 + log T ≤ 10 log T`
  set C : ℝ := B5 / (2 * Real.log 2) + 80 * K0 + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ B5 / (2 * Real.log 2) := div_nonneg hB5_nn (by positivity)
    linarith
  refine ⟨C, hC_pos, fun T hT2 => ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT2
  have hTlogT : 2 * Real.log 2 ≤ T * Real.log T := by nlinarith
  -- Split `zetaZerosUpTo T` into `|ρ.im| ≤ 5` and `5 < |ρ.im|`.
  set S_low := (zetaZerosUpTo T).filter (fun ρ => |ρ.im| ≤ 5)
  set S_hi := (zetaZerosUpTo T).filter (fun ρ => ¬ |ρ.im| ≤ 5)
  have hsplit1 : ∑ ρ ∈ zetaZerosUpTo T, (zetaMultNat ρ : ℝ) =
      (∑ ρ ∈ S_low, (zetaMultNat ρ : ℝ)) + (∑ ρ ∈ S_hi, (zetaMultNat ρ : ℝ)) := by
    exact (Finset.sum_filter_add_sum_filter_not (zetaZerosUpTo T) _ _).symm
  have hlow_le : ∑ ρ ∈ S_low, (zetaMultNat ρ : ℝ) ≤ B5 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => ?_) (fun _ _ _ => Nat.cast_nonneg _)
    rw [Finset.mem_filter] at hρ
    obtain ⟨hζ, hre, _⟩ := mem_zetaZerosUpTo.mp hρ.1
    exact mem_zetaZerosUpTo.mpr ⟨hζ, hre, abs_le.mp hρ.2⟩
  -- Split `S_hi` into `1/2 ≤ ρ.re` and `ρ.re < 1/2`; map the second into the first via `ρ ↦ 1 - ρ`.
  set S_hi_R := S_hi.filter (fun ρ => (1 / 2 : ℝ) ≤ ρ.re)
  set S_hi_L := S_hi.filter (fun ρ => ¬ (1 / 2 : ℝ) ≤ ρ.re)
  have hsplit2 : ∑ ρ ∈ S_hi, (zetaMultNat ρ : ℝ) =
      (∑ ρ ∈ S_hi_R, (zetaMultNat ρ : ℝ)) + (∑ ρ ∈ S_hi_L, (zetaMultNat ρ : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not S_hi _ _).symm
  have hL_le_R : ∑ ρ ∈ S_hi_L, (zetaMultNat ρ : ℝ) ≤ ∑ ρ ∈ S_hi_R, (zetaMultNat ρ : ℝ) := by
    have hinj : Set.InjOn (fun ρ : ℂ => 1 - ρ) (S_hi_L : Set ℂ) :=
      fun a _ b _ h => by linear_combination -h
    have hmap_sub : S_hi_L.image (fun ρ : ℂ => 1 - ρ) ⊆ S_hi_R := by
      intro w hw
      rw [Finset.mem_image] at hw
      obtain ⟨ρ, hρ, rfl⟩ := hw
      rw [Finset.mem_filter] at hρ
      have hρ_hi := hρ.1
      rw [Finset.mem_filter] at hρ_hi
      have hstrip := zetaZerosUpTo_subset_strip T ρ hρ_hi.1
      have hζ0 : riemannZeta ρ = 0 := (mem_zetaZerosUpTo.mp hρ_hi.1).1
      have him_bd : ρ.im ∈ Icc (-T) T := (mem_zetaZerosUpTo.mp hρ_hi.1).2.2
      have hne_neg : ∀ n : ℕ, ρ ≠ -(n : ℂ) := fun n h => by
        have := congrArg Complex.re h; simp at this; linarith [hstrip.1]
      have hne1 : ρ ≠ 1 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith [hstrip.2]
      have hζ1 : riemannZeta (1 - ρ) = 0 := by
        rw [riemannZeta_one_sub hne_neg hne1, hζ0, mul_zero]
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨mem_zetaZerosUpTo.mpr ⟨hζ1, ?_, ?_⟩, ?_⟩, ?_⟩
      · simp only [mem_Icc, Complex.sub_re, Complex.one_re]; constructor <;> linarith [hstrip.1, hstrip.2]
      · simp only [mem_Icc, Complex.sub_im, Complex.one_im, zero_sub]
        exact ⟨by linarith [him_bd.2], by linarith [him_bd.1]⟩
      · simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg]; exact hρ_hi.2
      · simp only [Complex.sub_re, Complex.one_re]; linarith [not_le.mp hρ.2]
    calc ∑ ρ ∈ S_hi_L, (zetaMultNat ρ : ℝ)
        = ∑ ρ ∈ S_hi_L, (zetaMultNat (1 - ρ) : ℝ) := by
          refine Finset.sum_congr rfl fun ρ hρ => ?_
          rw [Finset.mem_filter] at hρ
          have hstrip := zetaZerosUpTo_subset_strip T ρ (Finset.mem_filter.mp hρ.1).1
          rw [zetaMultNat_one_sub hstrip.1 hstrip.2]
      _ = ∑ w ∈ S_hi_L.image (fun ρ : ℂ => 1 - ρ), (zetaMultNat w : ℝ) :=
          (Finset.sum_image (f := fun w : ℂ => (zetaMultNat w : ℝ)) hinj).symm
      _ ≤ ∑ w ∈ S_hi_R, (zetaMultNat w : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hmap_sub (fun _ _ _ => Nat.cast_nonneg _)
  -- Cover `S_hi_R` by integer heights `k ∈ Icc (-⌈T⌉₊) (⌈T⌉₊)` with `5 ≤ |k|`.
  set M : ℕ := Nat.ceil T
  set Kset : Finset ℤ := (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun k => 5 ≤ |(k : ℝ)|)
  have hcover : S_hi_R ⊆ Kset.biUnion (fun k =>
      (zetaZerosUpTo T).filter (fun ρ => (1 / 2 : ℝ) ≤ ρ.re ∧ |ρ.im - (k : ℝ)| ≤ 1 / 2)) := by
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    have hρ_hi := Finset.mem_filter.mp hρ.1
    have him_gt5 : 5 < |ρ.im| := not_le.mp hρ_hi.2
    have him_leT : |ρ.im| ≤ T := abs_le.mpr (mem_zetaZerosUpTo.mp hρ_hi.1).2.2
    set k : ℤ := round ρ.im
    have hdist : |ρ.im - (k : ℝ)| ≤ 1 / 2 := abs_sub_round ρ.im
    have hk_ge5 : 5 ≤ |(k : ℝ)| := by
      have htri : |ρ.im| - |(k : ℝ)| ≤ |ρ.im - (k : ℝ)| := abs_sub_abs_le_abs_sub _ _
      have hgt : (9 / 2 : ℝ) < |(k : ℝ)| := by linarith
      have habs_int : |(k : ℝ)| = ((|k| : ℤ) : ℝ) := by norm_cast
      rw [habs_int] at hgt ⊢
      have h5 : (5 : ℤ) ≤ |k| := by
        by_contra hlt; push Not at hlt
        have : ((|k| : ℤ) : ℝ) ≤ 4 := by exact_mod_cast (show |k| ≤ 4 by omega)
        linarith
      exact_mod_cast h5
    have hk_leM : -(M : ℤ) ≤ k ∧ k ≤ (M : ℤ) := by
      have hTM : T ≤ (M : ℝ) := Nat.le_ceil T
      have h1 : |ρ.im| ≤ (M : ℝ) := him_leT.trans hTM
      have h2 : |(k : ℝ)| ≤ (M : ℝ) + 1 / 2 := by
        have := abs_sub_abs_le_abs_sub (k : ℝ) ρ.im
        rw [abs_sub_comm] at this
        linarith
      have h3 : |k| ≤ (M : ℤ) := by
        by_contra hlt; push Not at hlt
        have h4 : ((M : ℤ) + 1 : ℤ) ≤ |k| := by omega
        have h5 : (M : ℝ) + 1 ≤ |(k : ℝ)| := by exact_mod_cast h4
        linarith
      exact abs_le.mp h3
    rw [Finset.mem_biUnion]
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hk_leM, hk_ge5⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hρ_hi.1, hρ.2, hdist⟩
  have hsum_union_le : ∀ A B : Finset ℂ,
      ∑ ρ ∈ A ∪ B, (zetaMultNat ρ : ℝ) ≤
        (∑ ρ ∈ A, (zetaMultNat ρ : ℝ)) + ∑ ρ ∈ B, (zetaMultNat ρ : ℝ) := by
    intro A B
    have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun ρ => (zetaMultNat ρ : ℝ))
    have h2 : (0 : ℝ) ≤ ∑ ρ ∈ A ∩ B, (zetaMultNat ρ : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  have hhi_R_le : ∑ ρ ∈ S_hi_R, (zetaMultNat ρ : ℝ) ≤
      ∑ k ∈ Kset, Real.log (4 * (5 * |(k : ℝ)| + 22)) / Real.log (9 / 8) := by
    calc ∑ ρ ∈ S_hi_R, (zetaMultNat ρ : ℝ)
        ≤ ∑ ρ ∈ Kset.biUnion (fun k =>
            (zetaZerosUpTo T).filter (fun ρ => (1 / 2 : ℝ) ≤ ρ.re ∧ |ρ.im - (k : ℝ)| ≤ 1 / 2)),
            (zetaMultNat ρ : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ ∑ k ∈ Kset, ∑ ρ ∈ (zetaZerosUpTo T).filter
            (fun ρ => (1 / 2 : ℝ) ≤ ρ.re ∧ |ρ.im - (k : ℝ)| ≤ 1 / 2), (zetaMultNat ρ : ℝ) := by
          classical
          refine Finset.induction_on Kset (by simp) fun a s ha ih => ?_
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          calc ∑ ρ ∈ ((zetaZerosUpTo T).filter
                (fun ρ => (1 / 2 : ℝ) ≤ ρ.re ∧ |ρ.im - (a : ℝ)| ≤ 1 / 2)) ∪
                s.biUnion (fun k => (zetaZerosUpTo T).filter
                  (fun ρ => (1 / 2 : ℝ) ≤ ρ.re ∧ |ρ.im - (k : ℝ)| ≤ 1 / 2)), (zetaMultNat ρ : ℝ)
              ≤ (∑ ρ ∈ (zetaZerosUpTo T).filter
                  (fun ρ => (1 / 2 : ℝ) ≤ ρ.re ∧ |ρ.im - (a : ℝ)| ≤ 1 / 2), (zetaMultNat ρ : ℝ)) +
                (∑ ρ ∈ s.biUnion (fun k => (zetaZerosUpTo T).filter
                  (fun ρ => (1 / 2 : ℝ) ≤ ρ.re ∧ |ρ.im - (k : ℝ)| ≤ 1 / 2)), (zetaMultNat ρ : ℝ)) :=
                hsum_union_le _ _
            _ ≤ _ := add_le_add le_rfl ih
      _ ≤ ∑ k ∈ Kset, Real.log (4 * (5 * |(k : ℝ)| + 22)) / Real.log (9 / 8) := by
          refine Finset.sum_le_sum fun k hk => ?_
          exact sum_zetaMultNat_unit_strip_le T (k : ℝ) (Finset.mem_filter.mp hk).2
  have hterm_le : ∀ k ∈ Kset,
      Real.log (4 * (5 * |(k : ℝ)| + 22)) / Real.log (9 / 8) ≤ 10 * K0 * Real.log T := by
    intro k hk
    have hk_mem := (Finset.mem_filter.mp hk).1
    have hk_leM : |(k : ℝ)| ≤ (M : ℝ) := by
      have h1 : -(M : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (M : ℝ) :=
        ⟨by exact_mod_cast (Finset.mem_Icc.mp hk_mem).1,
         by exact_mod_cast (Finset.mem_Icc.mp hk_mem).2⟩
      exact abs_le.mpr h1
    have hM_le : (M : ℝ) ≤ T + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have harg_le : 4 * (5 * |(k : ℝ)| + 22) ≤ T ^ (10 : ℕ) := by
      have h2_10 : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) := by norm_num
      have hT10 : (512 : ℝ) * T ≤ T ^ (10 : ℕ) := by
        have h9 : (512 : ℝ) ≤ T ^ (9 : ℕ) := by
          calc (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) := by norm_num
            _ ≤ T ^ (9 : ℕ) := pow_le_pow_left₀ (by norm_num) hT2 9
        calc (512 : ℝ) * T ≤ T ^ (9 : ℕ) * T := mul_le_mul_of_nonneg_right h9 (by linarith)
          _ = T ^ (10 : ℕ) := by ring
      linarith
    have hlog_le : Real.log (4 * (5 * |(k : ℝ)| + 22)) ≤ 10 * Real.log T := by
      calc Real.log (4 * (5 * |(k : ℝ)| + 22))
          ≤ Real.log (T ^ (10 : ℕ)) :=
            Real.log_le_log (by linarith [abs_nonneg (k : ℝ)]) harg_le
        _ = 10 * Real.log T := by rw [Real.log_pow]; push_cast; ring
    have hlog98 : 0 < Real.log (9 / 8 : ℝ) := Real.log_pos (by norm_num)
    calc Real.log (4 * (5 * |(k : ℝ)| + 22)) / Real.log (9 / 8)
        ≤ (10 * Real.log T) / Real.log (9 / 8) := div_le_div_of_nonneg_right hlog_le hlog98.le
      _ = 10 * K0 * Real.log T := by dsimp [K0]; ring
  have hcard_le : (Kset.card : ℝ) ≤ 4 * T := by
    have hsub_card : Kset.card ≤ (Finset.Icc (-(M : ℤ)) (M : ℤ)).card := Finset.card_filter_le _ _
    have hIcc_card : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
      rw [Int.card_Icc]; omega
    have hM_le : (M : ℝ) ≤ T + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have h1 : (Kset.card : ℝ) ≤ 2 * (M : ℝ) + 1 := by exact_mod_cast (hsub_card.trans_eq hIcc_card)
    linarith
  have hhi_R_final : ∑ ρ ∈ S_hi_R, (zetaMultNat ρ : ℝ) ≤ 40 * K0 * T * Real.log T := by
    calc ∑ ρ ∈ S_hi_R, (zetaMultNat ρ : ℝ)
        ≤ ∑ _k ∈ Kset, (10 * K0 * Real.log T) := hhi_R_le.trans (Finset.sum_le_sum hterm_le)
      _ = (Kset.card : ℝ) * (10 * K0 * Real.log T) := by simp
      _ ≤ (4 * T) * (10 * K0 * Real.log T) :=
          mul_le_mul_of_nonneg_right hcard_le (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
      _ = 40 * K0 * T * Real.log T := by ring
  have hB5_le : B5 ≤ (B5 / (2 * Real.log 2)) * (T * Real.log T) := by
    calc B5 = (B5 / (2 * Real.log 2)) * (2 * Real.log 2) := by field_simp
      _ ≤ (B5 / (2 * Real.log 2)) * (T * Real.log T) :=
          mul_le_mul_of_nonneg_left hTlogT (div_nonneg hB5_nn (by positivity))
  have htotal : ∑ ρ ∈ zetaZerosUpTo T, (zetaMultNat ρ : ℝ) ≤
      B5 + 2 * (40 * K0 * T * Real.log T) := by linarith
  have hC_eq : C * T * Real.log T =
      (B5 / (2 * Real.log 2)) * (T * Real.log T) + 80 * K0 * T * Real.log T + T * Real.log T := by
    dsimp [C]; ring
  linarith

end Goldbach
