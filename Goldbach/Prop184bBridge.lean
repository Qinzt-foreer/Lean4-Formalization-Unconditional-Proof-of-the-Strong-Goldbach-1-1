import Goldbach.Prop182E1Asymptotics
import Goldbach.ZetaZerosNZeroTerm

/-!
# Bridge from Propositions 18.1 & 18.2 to `prop184bN_paper` and `Vmin_31_perron_axiom`

This module connects the `N`-dependent setups of Propositions 18.1 (`Prop181L3Asymptotics`) and
18.2 (`Prop182E1Asymptotics`) to the `smoothLayerN_o` / `Vmin_31_perron_axiom` reduction chain:

* `EprodFirstClass_eq_decomp`: exact algebraic decomposition of `EprodFirstClass N J t` into the
  zero-sum cross term, strict-remainder × main terms, and strict-remainder × strict-remainder term;
* `norm_L3mean_le`: explicit pointwise bound on `L3mean N t` for `t ∈ (0, 1]`;
* `prop181_182_E1rem_L3mean_bound`: combining `prop182N_bound` with `norm_L3mean_le` gives the
  `O((|M1U(P)| log(1/t) + |c₀|) * L^C * t^{-2 + δ(1/t)})` bound on `E1strictRemN * L3mean`;
* `mellinDict_to_prop184bN`: named analytic input (Prop, **not** an axiom) packaging the Mellin
  inverse-transform dictionary from the `t`-domain bounds of Props. 18.1 & 18.2 to the coefficient
  bound `prop184bN_paper c`;
* `Vmin_31_stmt_of_prop181_182_dict`: conditional theorem showing that
  `prop181N_bound c J ∧ prop182N_bound c J ∧ mellinDict_to_prop184bN c J` implies the statement of
  `Vmin_31_perron_axiom` (using `poleT6N_o_proved`, `smoothLayerN_o_of_prop184bN`, and
  `Vmin_31_stmt_iff_smoothLayerN_o`).
-/

open scoped BigOperators
open Complex Filter MeasureTheory

noncomputable section

namespace Goldbach

open TypeIReduction

/-- Exact decomposition of `EprodFirstClass N J t` into the `L3zeroSumN` cross term, the
strict-remainder × main terms, and the strict-remainder × strict-remainder term. -/
lemma EprodFirstClass_eq_decomp (N J : ℕ) (t : ℝ) :
    EprodFirstClass N J t =
      E1mainPartial N J t * L3zeroSumN N t
      + E1mainPartial N J t * L3strictRemN N J t
      + E1strictRemN N J t * L3mainPartial N J t
      + E1strictRemN N J t * L3zeroSumN N t
      + E1strictRemN N J t * L3strictRemN N J t := by
  unfold EprodFirstClass E1strictRemN L3strictRemN L3tailPartial E1tailPartial
  unfold L3mainPartial E1mainPartial
  ring

/-- Explicit pointwise bound on `L3mean N t` for `t ∈ (0, 1]`. -/
lemma norm_L3mean_le (N : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ‖L3mean N t‖ ≤ (|M1U (paramP N : ℝ)| * Real.log (1 / t) + |constC0|) * t ^ (-1 : ℝ) := by
  unfold L3mean
  have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
  have h1tpos : 0 < 1 / t := one_div_pos.mpr ht0
  have hlog_eq : Complex.log (1 / (t : ℂ)) = ((Real.log (1 / t) : ℝ) : ℂ) := by
    rw [show (1 : ℂ) / (t : ℂ) = (((1 / t : ℝ) : ℂ)) by push_cast; rfl]
    exact (Complex.ofReal_log (le_of_lt h1tpos)).symm
  have hlog_nn : 0 ≤ Real.log (1 / t) := Real.log_nonneg ((one_le_div ht0).mpr ht1)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, hlog_eq]
  have hnum : ‖(-(M1U (paramP N : ℝ) : ℂ) * ((Real.log (1 / t) : ℝ) : ℂ) + (constC0 : ℂ))‖
      ≤ |M1U (paramP N : ℝ)| * Real.log (1 / t) + |constC0| := by
    calc ‖(-(M1U (paramP N : ℝ) : ℂ) * ((Real.log (1 / t) : ℝ) : ℂ) + (constC0 : ℂ))‖
        ≤ ‖-(M1U (paramP N : ℝ) : ℂ) * ((Real.log (1 / t) : ℝ) : ℂ)‖ + ‖(constC0 : ℂ)‖ :=
          norm_add_le _ _
      _ = |M1U (paramP N : ℝ)| * Real.log (1 / t) + |constC0| := by
          rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nn]
  rw [div_eq_mul_inv, ← Real.rpow_neg_one t]
  exact mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg (le_of_lt ht0) _)

/-- Combining `prop182N_bound` with `norm_L3mean_le` bounds `E1strictRemN * L3mean` on `[1/N, 1]`
by `O((|M1U(P)| log(1/t) + |c₀|) * L^C * t^{-2 + δ(1/t)})`. -/
theorem prop181_182_E1rem_L3mean_bound (c : ℝ) (J : ℕ) (h2 : prop182N_bound c J) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, 1 / (N : ℝ) ≤ t → t ≤ 1 →
      ‖E1strictRemN N J t * L3mean N t‖ ≤
        C * (logN N) ^ C * (|M1U (paramP N : ℝ)| * Real.log (1 / t) + |constC0|)
          * t ^ ((-2 : ℝ) + vkDelta c (1 / t)) := by
  obtain ⟨C, hC, hf⟩ := h2
  refine ⟨C, hC, ?_⟩
  filter_upwards [hf, Filter.eventually_ge_atTop 2] with N hN hN2
  intro t ht1 ht2
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hN2)
  have htpos : 0 < t := lt_of_lt_of_le (one_div_pos.mpr hNpos) ht1
  have hlog_nn : 0 ≤ Real.log (1 / t) := Real.log_nonneg ((one_le_div htpos).mpr ht2)
  have hb1 := hN t ht1 ht2
  have hb2 := norm_L3mean_le N htpos ht2
  have hrpow : t ^ ((-1 : ℝ) + vkDelta c (1 / t)) * t ^ (-1 : ℝ)
      = t ^ ((-2 : ℝ) + vkDelta c (1 / t)) := by
    rw [← Real.rpow_add htpos]
    congr 1
    ring
  rw [norm_mul]
  calc ‖E1strictRemN N J t‖ * ‖L3mean N t‖
      ≤ (C * (logN N) ^ C * t ^ ((-1 : ℝ) + vkDelta c (1 / t))) *
          ((|M1U (paramP N : ℝ)| * Real.log (1 / t) + |constC0|) * t ^ (-1 : ℝ)) := by
        exact mul_le_mul hb1 hb2 (norm_nonneg _)
          (mul_nonneg (mul_nonneg (le_of_lt hC)
            (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hN2))) _))
            (Real.rpow_nonneg (le_of_lt htpos) _))
    _ = C * (logN N) ^ C * (|M1U (paramP N : ℝ)| * Real.log (1 / t) + |constC0|)
          * (t ^ ((-1 : ℝ) + vkDelta c (1 / t)) * t ^ (-1 : ℝ)) := by ring
    _ = C * (logN N) ^ C * (|M1U (paramP N : ℝ)| * Real.log (1 / t) + |constC0|)
          * t ^ ((-2 : ℝ) + vkDelta c (1 / t)) := by rw [hrpow]

/-- Explicit pointwise bound on `E1mean N t` for `t ∈ (0, 1/2]` and `N ≥ 2`. -/
lemma norm_E1mean_le {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht0 : 0 < t) (ht2 : t ≤ 1 / 2) :
    ‖E1mean N t‖ ≤ (2 / Real.log 2 + |constC3|) * t ^ (-1 : ℝ) := by
  unfold E1mean
  have h1t_ge : (2 : ℝ) ≤ 1 / t := by
    rw [le_div_iff₀ ht0]; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1t_ge : Real.log 2 ≤ Real.log (1 / t) :=
    Real.log_le_log (by norm_num) h1t_ge
  have hlog1t_pos : 0 < Real.log (1 / t) := lt_of_lt_of_le hlog2_pos hlog1t_ge
  have hlogN_ge : Real.log 2 ≤ logN N :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlogN_pos : 0 < logN N := lt_of_lt_of_le hlog2_pos hlogN_ge
  have h1tpos : 0 < 1 / t := one_div_pos.mpr ht0
  have hlog_eq : Complex.log (1 / (t : ℂ)) = ((Real.log (1 / t) : ℝ) : ℂ) := by
    rw [show (1 : ℂ) / (t : ℂ) = (((1 / t : ℝ) : ℂ)) by push_cast; rfl]
    exact (Complex.ofReal_log (le_of_lt h1tpos)).symm
  have ht1 : t ≤ 1 := by linarith
  have hterm1 : ‖1 / ((t : ℂ) * Complex.log (1 / (t : ℂ)))‖ ≤ (1 / Real.log 2) * t ^ (-1 : ℝ) := by
    rw [hlog_eq, norm_div, norm_one, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0, abs_of_pos hlog1t_pos,
        Real.rpow_neg_one, ← div_eq_mul_inv, div_div, mul_comm (Real.log 2) t]
    exact one_div_le_one_div_of_le (mul_pos ht0 hlog2_pos)
      (mul_le_mul_of_nonneg_left hlog1t_ge ht0.le)
  have hterm2 : ‖1 / ((logN N : ℂ) * (t : ℂ))‖ ≤ (1 / Real.log 2) * t ^ (-1 : ℝ) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlogN_pos, abs_of_pos ht0,
        Real.rpow_neg_one, ← div_eq_mul_inv, div_div]
    exact one_div_le_one_div_of_le (mul_pos hlog2_pos ht0)
      (mul_le_mul_of_nonneg_right hlogN_ge ht0.le)
  have hterm3 : ‖(constC3 : ℂ)‖ ≤ |constC3| * t ^ (-1 : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, Real.rpow_neg_one]
    have h1le : (1 : ℝ) ≤ t⁻¹ := (one_le_inv₀ ht0).mpr ht1
    calc |constC3| = |constC3| * 1 := (mul_one _).symm
      _ ≤ |constC3| * t⁻¹ := mul_le_mul_of_nonneg_left h1le (abs_nonneg _)
  calc ‖1 / ((t : ℂ) * Complex.log (1 / (t : ℂ))) - 1 / ((logN N : ℂ) * (t : ℂ)) + (constC3 : ℂ)‖
      ≤ ‖1 / ((t : ℂ) * Complex.log (1 / (t : ℂ))) - 1 / ((logN N : ℂ) * (t : ℂ))‖ + ‖(constC3 : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ (‖1 / ((t : ℂ) * Complex.log (1 / (t : ℂ)))‖ + ‖1 / ((logN N : ℂ) * (t : ℂ))‖) + ‖(constC3 : ℂ)‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ ((1 / Real.log 2) * t ^ (-1 : ℝ) + (1 / Real.log 2) * t ^ (-1 : ℝ)) + |constC3| * t ^ (-1 : ℝ) :=
        add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = (2 / Real.log 2 + |constC3|) * t ^ (-1 : ℝ) := by ring

/-- Combining `prop181N_bound` with `norm_E1mean_le` bounds `E1mean * L3strictRemN` on `[1/N, 1/2]`
by `O((log(1/t) + 1)^C * t^{-2 + δ(1/t)})`. -/
theorem prop181_182_E1mean_L3rem_bound (c : ℝ) (J : ℕ) (h1 : prop181N_bound c J) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, 1 / (N : ℝ) ≤ t → t ≤ 1 / 2 →
      ‖E1mean N t * L3strictRemN N J t‖ ≤
        C * (Real.log (1 / t) + 1) ^ C * t ^ ((-2 : ℝ) + vkDelta c (1 / t)) := by
  obtain ⟨C1, hC1, hf⟩ := h1
  set K : ℝ := 2 / Real.log 2 + |constC3|
  have hK_pos : 0 < K := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  set C : ℝ := max (K * C1) C1
  have hC_pos : 0 < C := lt_of_lt_of_le hC1 (le_max_right _ _)
  have hC1_le : C1 ≤ C := le_max_right _ _
  have hKC1_le : K * C1 ≤ C := le_max_left _ _
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [hf, Filter.eventually_ge_atTop 2] with N hN hN2
  intro t ht1 ht2
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hN2)
  have htpos : 0 < t := lt_of_lt_of_le (one_div_pos.mpr hNpos) ht1
  have ht_le1 : t ≤ 1 := by linarith
  have hlog1t_nn : 0 ≤ Real.log (1 / t) := Real.log_nonneg ((one_le_div htpos).mpr ht_le1)
  have hlog1t1 : 1 ≤ Real.log (1 / t) + 1 := by linarith
  have hb1 := hN t ht1 ht_le1
  have hb2 := norm_E1mean_le hN2 htpos ht2
  have hrpow : t ^ (-1 : ℝ) * t ^ ((-1 : ℝ) + vkDelta c (1 / t))
      = t ^ ((-2 : ℝ) + vkDelta c (1 / t)) := by
    rw [← Real.rpow_add htpos]; congr 1; ring
  have hpow_le : (Real.log (1 / t) + 1) ^ C1 ≤ (Real.log (1 / t) + 1) ^ C :=
    Real.rpow_le_rpow_of_exponent_le hlog1t1 hC1_le
  rw [norm_mul]
  calc ‖E1mean N t‖ * ‖L3strictRemN N J t‖
      ≤ (K * t ^ (-1 : ℝ)) * (C1 * (Real.log (1 / t) + 1) ^ C1 * t ^ ((-1 : ℝ) + vkDelta c (1 / t))) :=
        mul_le_mul hb2 hb1 (norm_nonneg _) (mul_nonneg hK_pos.le (Real.rpow_nonneg htpos.le _))
    _ = (K * C1) * (Real.log (1 / t) + 1) ^ C1 * (t ^ (-1 : ℝ) * t ^ ((-1 : ℝ) + vkDelta c (1 / t))) := by ring
    _ = (K * C1) * (Real.log (1 / t) + 1) ^ C1 * t ^ ((-2 : ℝ) + vkDelta c (1 / t)) := by rw [hrpow]
    _ ≤ C * (Real.log (1 / t) + 1) ^ C * t ^ ((-2 : ℝ) + vkDelta c (1 / t)) := by
        have hstep : (K * C1) * (Real.log (1 / t) + 1) ^ C1 ≤ C * (Real.log (1 / t) + 1) ^ C :=
          mul_le_mul hKC1_le hpow_le (by positivity) hC_pos.le
        exact mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg htpos.le _)

/-- **Named analytic input (Mellin inverse-transform dictionary to `prop184bN_paper`).**
Not proved: packages the five-class inverse-Mellin coefficient dictionary of Proposition 18.4b
from the `t`-domain strict remainder bounds of Propositions 18.1 and 18.2. -/
def mellinDict_to_prop184bN (c : ℝ) (J : ℕ) : Prop :=
  prop181N_bound c J → prop182N_bound c J → prop184bN_paper c

/-- Full conditional chain to the statement of `Vmin_31_perron_axiom`:
Propositions 18.1 & 18.2 + the Mellin coefficient dictionary imply `Vmin_31_perron_axiom`. -/
theorem Vmin_31_stmt_of_prop181_182_dict (hVK_ax : ZetaZeroVKRegion)
    (c : ℝ) (hc : 0 < c) (J : ℕ)
    (h181 : prop181N_bound c J) (h182 : prop182N_bound c J)
    (hdict : mellinDict_to_prop184bN c J) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  (Vmin_31_stmt_iff_smoothLayerN_o hVK_ax).mpr
    (smoothLayerN_o_of_prop184bN hVK_ax c hc (hdict h181 h182))

/-- Corrected `[1/N, 1]` Mellin coefficient dictionary (using `prop181N_contour_bound` and
`prop182N_contour_bound`, without the small-`t` moment terms). -/
def mellinDict_contour_to_prop184bN (c : ℝ) : Prop :=
  prop181N_contour_bound c → prop182N_contour_bound c → prop184bN_paper c

/-- Corrected conditional chain to the statement of `Vmin_31_perron_axiom` using the
mathematically valid `[1/N, 1]` contour bounds. -/
theorem Vmin_31_stmt_of_contour_dict (hVK_ax : ZetaZeroVKRegion)
    (c : ℝ) (hc : 0 < c)
    (h181 : prop181N_contour_bound c) (h182 : prop182N_contour_bound c)
    (hdict : mellinDict_contour_to_prop184bN c) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  (Vmin_31_stmt_iff_smoothLayerN_o hVK_ax).mpr
    (smoothLayerN_o_of_prop184bN hVK_ax c hc (hdict h181 h182))

/-- Exact `[1/N, 1]` contour decomposition of `Eprod N t = E1t N t * L3t N t` without small-`t`
moment terms. -/
lemma Eprod_eq_contour_decomp (N : ℕ) (t : ℝ) :
    Eprod N t =
      E1mean N t * L3mean N t
      + E1mean N t * L3zeroSumN N t
      + E1mean N t * L3contourRemN N t
      + E1contourRemN N t * L3mean N t
      + E1contourRemN N t * L3zeroSumN N t
      + E1contourRemN N t * L3contourRemN N t := by
  unfold Eprod E1contourRemN L3contourRemN
  ring

/-- Combining `prop181N_contour_bound` and `prop182N_contour_bound` bounds
`E1contourRemN * L3contourRemN` on `[1/N, 1]` by `O((log(1/t)+1)^C * L^C * t^{-2 + 2δ(1/t)})`. -/
theorem prop181_182_contour_rem_mul_bound (c : ℝ)
    (h1 : prop181N_contour_bound c) (h2 : prop182N_contour_bound c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, 1 / (N : ℝ) ≤ t → t ≤ 1 →
      ‖E1contourRemN N t * L3contourRemN N t‖ ≤
        C * (Real.log (1 / t) + 1) ^ C * (logN N) ^ C * t ^ ((-2 : ℝ) + 2 * vkDelta c (1 / t)) := by
  obtain ⟨C1, hC1, hf1⟩ := h1
  obtain ⟨C2, hC2, hf2⟩ := h2
  set C : ℝ := max (C1 * C2) (max C1 C2)
  have hC_pos : 0 < C := lt_of_lt_of_le hC1 (le_trans (le_max_left C1 C2) (le_max_right _ _))
  have hC1_le : C1 ≤ C := le_trans (le_max_left C1 C2) (le_max_right _ _)
  have hC2_le : C2 ≤ C := le_trans (le_max_right C1 C2) (le_max_right _ _)
  have hC12_le : C1 * C2 ≤ C := le_max_left _ _
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [hf1, hf2, Filter.eventually_ge_atTop 3] with N hN1 hN2 hN3
  intro t ht1 ht2
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 3) hN3)
  have htpos : 0 < t := lt_of_lt_of_le (one_div_pos.mpr hNpos) ht1
  have hlog1t_nn : 0 ≤ Real.log (1 / t) := Real.log_nonneg ((one_le_div htpos).mpr ht2)
  have hlog1t1 : 1 ≤ Real.log (1 / t) + 1 := by linarith
  have hlogN1 : 1 ≤ logN N := by
    have h3 : Real.exp 1 ≤ (N : ℝ) :=
      le_trans (le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num : (2.7182818286 : ℝ) ≤ (3 : ℝ)))
        (by exact_mod_cast hN3)
    simpa [logN] using Real.log_le_log (Real.exp_pos 1) h3
  have hb1 := hN1 t ht1 ht2
  have hb2 := hN2 t ht1 ht2
  have hmul : ‖E1contourRemN N t * L3contourRemN N t‖ ≤
      (C2 * (logN N) ^ C2 * t ^ ((-1 : ℝ) + vkDelta c (1 / t))) *
      (C1 * (Real.log (1 / t) + 1) ^ C1 * t ^ ((-1 : ℝ) + vkDelta c (1 / t))) := by
    rw [norm_mul]
    exact mul_le_mul hb2 hb1 (norm_nonneg _) (by positivity)
  have hrpow : t ^ ((-1 : ℝ) + vkDelta c (1 / t)) * t ^ ((-1 : ℝ) + vkDelta c (1 / t))
      = t ^ ((-2 : ℝ) + 2 * vkDelta c (1 / t)) := by
    rw [← Real.rpow_add htpos]; congr 1; ring
  have hp1 : (Real.log (1 / t) + 1) ^ C1 ≤ (Real.log (1 / t) + 1) ^ C :=
    Real.rpow_le_rpow_of_exponent_le hlog1t1 hC1_le
  have hp2 : (logN N) ^ C2 ≤ (logN N) ^ C :=
    Real.rpow_le_rpow_of_exponent_le hlogN1 hC2_le
  calc ‖E1contourRemN N t * L3contourRemN N t‖
      ≤ (C1 * C2) * (Real.log (1 / t) + 1) ^ C1 * (logN N) ^ C2
          * (t ^ ((-1 : ℝ) + vkDelta c (1 / t)) * t ^ ((-1 : ℝ) + vkDelta c (1 / t))) := by linarith
    _ = (C1 * C2) * (Real.log (1 / t) + 1) ^ C1 * (logN N) ^ C2
          * t ^ ((-2 : ℝ) + 2 * vkDelta c (1 / t)) := by rw [hrpow]
    _ ≤ C * (Real.log (1 / t) + 1) ^ C * (logN N) ^ C
          * t ^ ((-2 : ℝ) + 2 * vkDelta c (1 / t)) := by
        have hstep1 : (C1 * C2) * (Real.log (1 / t) + 1) ^ C1 ≤ C * (Real.log (1 / t) + 1) ^ C :=
          mul_le_mul hC12_le hp1 (by positivity) (by positivity)
        have hstep2 : (C1 * C2) * (Real.log (1 / t) + 1) ^ C1 * (logN N) ^ C2
            ≤ C * (Real.log (1 / t) + 1) ^ C * (logN N) ^ C :=
          mul_le_mul hstep1 hp2 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hstep2 (by positivity)

/-! ## Exact Mellin–convolution link between `Eprod N t` and `convDiag N M` -/

/-- Exact exponential-series representation of `Eprod N t = E1t N t * L3t N t` in terms of
the diagonal convolution coefficients `convDiag N M` (`2 ≤ M ≤ 2N`). -/
theorem Eprod_eq_sum_convDiag (N : ℕ) (t : ℝ) :
    Eprod N t =
      ∑ M ∈ Finset.Icc 2 (2 * N),
        convDiag N M * Complex.exp (-(((M : ℝ) : ℂ) * (t : ℂ))) := by
  have hprod : Eprod N t =
      ∑ p ∈ D31Idx N, D31Coeff N p * Complex.exp (-((((p.1 + p.2 : ℕ) : ℝ) : ℂ) * (t : ℂ))) := by
    unfold Eprod E1t L3t D31Idx D31Coeff
    rw [Finset.sum_mul, Finset.product_eq_sprod, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hexp : Complex.exp (-(((m : ℝ) : ℂ) * (t : ℂ))) *
        Complex.exp (-(((n : ℝ) : ℂ) * (t : ℂ))) =
        Complex.exp (-((((n + m : ℕ) : ℝ) : ℂ) * (t : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc rhoWeight N m * Complex.exp (-(((m : ℝ) : ℂ) * (t : ℂ))) *
          (((vaughanLambda3 N n : ℝ) : ℂ) * Complex.exp (-(((n : ℝ) : ℂ) * (t : ℂ))))
        = (((vaughanLambda3 N n : ℝ) : ℂ) * rhoWeight N m) *
            (Complex.exp (-(((m : ℝ) : ℂ) * (t : ℂ))) *
              Complex.exp (-(((n : ℝ) : ℂ) * (t : ℂ)))) := by ring
      _ = (((vaughanLambda3 N n : ℝ) : ℂ) * rhoWeight N m) *
            Complex.exp (-((((n + m : ℕ) : ℝ) : ℂ) * (t : ℂ))) := by rw [hexp]
  rw [hprod]
  unfold convDiag
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp1 : 1 ≤ p.1 ∧ p.1 ≤ N := Finset.mem_Icc.mp (Finset.mem_product.mp hp).1
  have hp2 : 1 ≤ p.2 ∧ p.2 ≤ N := Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
  have hmem : p.1 + p.2 ∈ Finset.Icc 2 (2 * N) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [Finset.sum_eq_single (p.1 + p.2)]
  · simp
  · intro M _ hne
    simp [Ne.symm hne]
  · intro hnot; exact absurd hmem hnot

/-- Exact Mellin transform of `Eprod N` for `Re s > 1`:
`mellin (Eprod N) s = Γ(s) · ∑_{M=2}^{2N} convDiag N M · M^{-s}` (0 axioms). -/
theorem mellin_Eprod_eq_convDiag (N : ℕ) {s : ℂ} (hs : 1 < s.re) :
    mellin (Eprod N) s =
      Complex.Gamma s * ∑ M ∈ Finset.Icc 2 (2 * N), convDiag N M * (M : ℂ) ^ (-s) := by
  have hs0 : 0 < s.re := by linarith
  unfold mellin
  have hcongr : Set.EqOn
      (fun t : ℝ => (t : ℂ) ^ (s - 1) • Eprod N t)
      (fun t : ℝ => ∑ M ∈ Finset.Icc 2 (2 * N),
        convDiag N M * (((t : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(((M : ℝ) : ℂ) * (t : ℂ)))))
      (Set.Ioi (0 : ℝ)) := by
    intro t _
    simp only [smul_eq_mul, Eprod_eq_sum_convDiag N t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ => by ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  rw [integral_finsetSum _ fun M hM =>
    (integrable_laplaceTerm M (by have := (Finset.mem_Icc.mp hM).1; omega) s hs0).const_mul _]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  have hMpos : 0 < M := by have := (Finset.mem_Icc.mp hM).1; omega
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  rw [integral_const_mul, Complex.integral_cpow_mul_exp_neg_mul_Ioi hs0 hMR]
  have hinv : (((M : ℝ) : ℂ))⁻¹ ^ s = (M : ℂ) ^ (-s) := by
    rw [Complex.cpow_neg, Complex.inv_cpow_eq_ite, if_neg]
    · push_cast; rfl
    · rw [Complex.arg_ofReal_of_nonneg (le_of_lt hMR)]
      exact Real.pi_ne_zero.symm
  rw [one_div, hinv]
  ring

/-- Finite Dirichlet polynomial of the diagonal convolution `convDiag N M`:
`∑_{M=2}^{2N} convDiag N M · M^{-s}`. -/
def convDiagDirichlet (N : ℕ) (s : ℂ) : ℂ :=
  ∑ M ∈ Finset.Icc 2 (2 * N), convDiag N M * (M : ℂ) ^ (-s)

/-- `Eprod N` is continuous everywhere on `ℝ` (product of two continuous functions). -/
lemma continuous_Eprod (N : ℕ) : Continuous (Eprod N) :=
  (continuous_E1t N).mul (continuous_L3t N)

/-- `Eprod N` is Mellin-convergent at every `σ > 1`. -/
lemma mellinConvergent_Eprod (N : ℕ) {σ : ℝ} (hσ : 1 < σ) :
    MellinConvergent (Eprod N) (σ : ℂ) := by
  unfold MellinConvergent
  have hσ0 : 0 < (σ : ℂ).re := by simp; linarith
  have hsum : IntegrableOn
      (fun t : ℝ => ∑ M ∈ Finset.Icc 2 (2 * N),
        convDiag N M * (((t : ℝ) : ℂ) ^ ((σ : ℂ) - 1)
          * Complex.exp (-(((M : ℝ) : ℂ) * ((t : ℝ) : ℂ)))))
      (Set.Ioi (0 : ℝ)) volume := by
    refine integrable_finsetSum _ fun M hM => ?_
    exact (integrable_laplaceTerm M (by have := (Finset.mem_Icc.mp hM).1; omega) (σ : ℂ) hσ0).const_mul _
  refine hsum.congr_fun ?_ measurableSet_Ioi
  intro t _
  simp only [smul_eq_mul, Eprod_eq_sum_convDiag N t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ => by ring

/-- Unconditional Mellin inversion for `Eprod N` along `Re s = 5/2` for every `t > 0` (0 axioms):
`mellinInv (5/2) (fun s => Γ(s) · convDiagDirichlet N s) t = Eprod N t`. -/
theorem mellinInv_Eprod_five_halves (N : ℕ) {t : ℝ} (ht : 0 < t) :
    mellinInv (5 / 2 : ℝ) (fun s : ℂ => Complex.Gamma s * convDiagDirichlet N s) t = Eprod N t := by
  have hcont : Continuous (fun y : ℝ =>
      Complex.Gamma (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        convDiagDirichlet N (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    refine Continuous.mul ?_ ?_
    · refine continuous_iff_continuousAt.mpr fun y => ?_
      have hne : ∀ n : ℕ, (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) ≠ -(n : ℂ) := by
        intro n h; have hre := congrArg Complex.re h; simp at hre; linarith
      exact ContinuousAt.comp (g := Complex.Gamma)
        (f := fun y : ℝ => ((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
        (Complex.differentiableAt_Gamma _ hne).continuousAt (by fun_prop)
    · unfold convDiagDirichlet
      refine continuous_finsetSum _ fun M hM => continuous_const.mul ?_
      have hM0 : (0 : ℝ) < ((M : ℂ)).re := by
        simp; exact_mod_cast (by have := (Finset.mem_Icc.mp hM).1; omega : 0 < M)
      refine Continuous.cpow continuous_const
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg) ?_
      intro _; exact Or.inl hM0
  set B : ℝ := ∑ M ∈ Finset.Icc 2 (2 * N), ‖convDiag N M‖
  have hB : ∀ y : ℝ, ‖convDiagDirichlet N (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B := by
    intro y
    unfold convDiagDirichlet
    calc ‖∑ M ∈ Finset.Icc 2 (2 * N), convDiag N M *
            (M : ℂ) ^ (-(((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖
        ≤ ∑ M ∈ Finset.Icc 2 (2 * N), ‖convDiag N M *
            (M : ℂ) ^ (-(((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ := norm_sum_le _ _
      _ ≤ B := by
          refine Finset.sum_le_sum fun M hM => ?_
          have hM1 : 1 ≤ M := by have := (Finset.mem_Icc.mp hM).1; omega
          rw [norm_mul, Complex.norm_natCast_cpow_of_pos hM1]
          have hre : (-(((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re = -(5 / 2 : ℝ) := by simp
          rw [hre]
          have hle1 : (M : ℝ) ^ (-(5 / 2 : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hM1) (by norm_num)
          calc ‖convDiag N M‖ * (M : ℝ) ^ (-(5 / 2 : ℝ))
              ≤ ‖convDiag N M‖ * 1 := mul_le_mul_of_nonneg_left hle1 (norm_nonneg _)
            _ = ‖convDiag N M‖ := mul_one _
  have hV : VerticalIntegrable (fun s : ℂ => Complex.Gamma s * convDiagDirichlet N s) (5 / 2 : ℝ) := by
    have hdom : Integrable (fun y : ℝ =>
        B * ‖Complex.Gamma (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖) :=
      verticalIntegrable_Gamma_five_halves.norm.const_mul B
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _)
  have hEq : VerticalIntegrable (mellin (Eprod N)) (5 / 2 : ℝ) := by
    refine hV.congr ?_
    filter_upwards with y
    have hre : 1 < (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I).re := by simp; norm_num
    exact (mellin_Eprod_eq_convDiag N hre).symm
  have hinv := mellinInv_mellin_eq (5 / 2 : ℝ) (Eprod N) ht
    (mellinConvergent_Eprod N (by norm_num)) hEq (continuous_Eprod N).continuousAt
  have hcongr : mellinInv (5 / 2 : ℝ) (fun s : ℂ => Complex.Gamma s * convDiagDirichlet N s) t
      = mellinInv (5 / 2 : ℝ) (mellin (Eprod N)) t := by
    unfold mellinInv
    congr 1
    refine integral_congr_ae ?_
    filter_upwards with y
    have hre : 1 < (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I).re := by simp; norm_num
    rw [mellin_Eprod_eq_convDiag N hre]; rfl
  rw [hcongr, hinv]

/-- Exact Perron coefficient-extraction formula for `convDiag N M` (`2 ≤ M ≤ 2N`):
for any `c > 0`, as `T → ∞`, the half-integer Perron vertical integral difference
`(2πi)⁻¹ · (perronDirichletVert (M + 1/2) (2N) A c T - perronDirichletVert (M - 1/2) (2N) A c T)`
converges to `convDiag N M` (0 axioms). -/
theorem convDiag_eq_perron_diff_tendsto (N M : ℕ) (hM2 : 2 ≤ M) (hMN : M ≤ 2 * N)
    {c : ℝ} (hc : 0 < c) :
    let A : ℕ → ℂ := fun n => if 2 ≤ n then convDiag N n else 0
    Tendsto
      (fun T : ℝ =>
        (1 / (2 * Real.pi * Complex.I : ℂ)) *
          (perronDirichletVert ((M : ℝ) + 1 / 2) (2 * N) A c T -
            perronDirichletVert ((M : ℝ) - 1 / 2) (2 * N) A c T))
      atTop (nhds (convDiag N M)) := by
  intro A
  have hMp : (0 : ℝ) < (M : ℝ) + 1 / 2 := by positivity
  have hMm : (0 : ℝ) < (M : ℝ) - 1 / 2 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    linarith
  have hne_p : ∀ n ∈ Finset.Icc (1 : ℕ) (2 * N), (n : ℝ) ≠ (M : ℝ) + 1 / 2 := by
    intro n _ h
    have h2 : (2 * n : ℤ) = 2 * (M : ℤ) + 1 := by
      have h' : (2 : ℝ) * (n : ℝ) = (2 : ℝ) * (M : ℝ) + 1 := by linarith
      exact_mod_cast h'
    omega
  have hne_m : ∀ n ∈ Finset.Icc (1 : ℕ) (2 * N), (n : ℝ) ≠ (M : ℝ) - 1 / 2 := by
    intro n _ h
    have h2 : (2 * n : ℤ) = 2 * (M : ℤ) - 1 := by
      have h' : (2 : ℝ) * (n : ℝ) = (2 : ℝ) * (M : ℝ) - 1 := by linarith
      exact_mod_cast h'
    omega
  have ht1 := perronDirichletVert_tendsto_sum_lt ((M : ℝ) + 1 / 2) hMp (2 * N) A hc hne_p
  have ht2 := perronDirichletVert_tendsto_sum_lt ((M : ℝ) - 1 / 2) hMm (2 * N) A hc hne_m
  have hdiff := ht1.sub ht2
  have hsum_diff :
      (∑ n ∈ (Finset.Icc 1 (2 * N)).filter (fun n : ℕ => (n : ℝ) < (M : ℝ) + 1 / 2), A n) -
      (∑ n ∈ (Finset.Icc 1 (2 * N)).filter (fun n : ℕ => (n : ℝ) < (M : ℝ) - 1 / 2), A n) =
      convDiag N M := by
    have hsub : (Finset.Icc 1 (2 * N)).filter (fun n : ℕ => (n : ℝ) < (M : ℝ) - 1 / 2) ⊆
        (Finset.Icc 1 (2 * N)).filter (fun n : ℕ => (n : ℝ) < (M : ℝ) + 1 / 2) := by
      intro n hn
      rw [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, by linarith [hn.2]⟩
    have hsdiff :
        ((Finset.Icc 1 (2 * N)).filter (fun n : ℕ => (n : ℝ) < (M : ℝ) + 1 / 2)) \
        ((Finset.Icc 1 (2 * N)).filter (fun n : ℕ => (n : ℝ) < (M : ℝ) - 1 / 2)) = {M} := by
      ext n
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hlt⟩, hnot⟩
        have hge : (M : ℝ) - 1 / 2 ≤ (n : ℝ) := by
          by_contra hlt2
          exact hnot ⟨by omega, by linarith⟩
        have h1 : n ≤ M := by
          by_contra hgt
          have : (M : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show M + 1 ≤ n by omega)
          linarith
        have h2 : M ≤ n := by
          by_contra hlt3
          have : (n : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (show n + 1 ≤ M by omega)
          linarith
        omega
      · rintro rfl
        refine ⟨⟨⟨by omega, hMN⟩, by linarith⟩, ?_⟩
        rintro ⟨_, hlt⟩
        linarith
    rw [← Finset.sum_sdiff hsub, hsdiff, Finset.sum_singleton]
    simp [A, hM2]
  rw [hsum_diff] at hdiff
  refine hdiff.congr fun T => ?_
  ring

/-- `perronDirichlet (2 * N) A s` agrees identically with `convDiagDirichlet N s`
for `A n = if 2 ≤ n then convDiag N n else 0`. -/
lemma perronDirichlet_convDiag_eq (N : ℕ) (s : ℂ) :
    perronDirichlet (2 * N) (fun n => if 2 ≤ n then convDiag N n else 0) s =
      convDiagDirichlet N s := by
  unfold perronDirichlet convDiagDirichlet
  by_cases hN0 : N = 0
  · subst hN0; simp
  · have h1 : (1 : ℕ) ∈ Finset.Icc 1 (2 * N) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hsplit : Finset.Icc 1 (2 * N) = insert 1 (Finset.Icc 2 (2 * N)) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 (2 * N) := by simp
    rw [hsplit, Finset.sum_insert hnot]
    simp only [show ¬(2 ≤ (1 : ℕ)) by omega, ↓reduceIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun M hM => ?_
    have hM2 : 2 ≤ M := (Finset.mem_Icc.mp hM).1
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    simp only [hM2, ↓reduceIte]
    rw [perronNum_eq_cpow (M : ℝ) hMpos]
    congr 1

/-- End-to-end Mellin–Perron identity for `Eprod N` (`Re s > 1`, 0 axioms):
`mellin (Eprod N) s = Γ(s) · perronDirichlet (2 * N) (fun n => if 2 ≤ n then convDiag N n else 0) s`. -/
theorem mellin_Eprod_eq_perronDirichlet (N : ℕ) {s : ℂ} (hs : 1 < s.re) :
    mellin (Eprod N) s =
      Complex.Gamma s *
        perronDirichlet (2 * N) (fun n => if 2 ≤ n then convDiag N n else 0) s := by
  rw [perronDirichlet_convDiag_eq, mellin_Eprod_eq_convDiag N hs]
  rfl

/-- Explicit finite-`T` Perron truncation error for extracting a single coefficient `convDiag N M`
(`2 ≤ M ≤ 2N`, `c > 0`, `T > 0`, 0 axioms). -/
theorem convDiag_perron_diff_error (N M : ℕ) (hM2 : 2 ≤ M) (hMN : M ≤ 2 * N)
    {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    let A : ℕ → ℂ := fun n => if 2 ≤ n then convDiag N n else 0
    ‖(1 / (2 * Real.pi * Complex.I : ℂ)) *
        (perronDirichletVert ((M : ℝ) + 1 / 2) (2 * N) A c T -
          perronDirichletVert ((M : ℝ) - 1 / 2) (2 * N) A c T)
      - convDiag N M‖ ≤
      (1 / (2 * Real.pi)) *
        ∑ n ∈ Finset.Icc 1 (2 * N),
          ‖A n‖ * (perronEndpointError c T (((M : ℝ) + 1 / 2) / (n : ℝ)) +
            perronEndpointError c T (((M : ℝ) - 1 / 2) / (n : ℝ))) := by
  intro A
  have hMp : (0 : ℝ) < (M : ℝ) + 1 / 2 := by positivity
  have hMm : (0 : ℝ) < (M : ℝ) - 1 / 2 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    linarith
  have hne_p : ∀ n ∈ Finset.Icc (1 : ℕ) (2 * N), (n : ℝ) ≠ (M : ℝ) + 1 / 2 := by
    intro n _ h
    have h2 : (2 * n : ℤ) = 2 * (M : ℤ) + 1 := by
      have h' : (2 : ℝ) * (n : ℝ) = (2 : ℝ) * (M : ℝ) + 1 := by linarith
      exact_mod_cast h'
    omega
  have hne_m : ∀ n ∈ Finset.Icc (1 : ℕ) (2 * N), (n : ℝ) ≠ (M : ℝ) - 1 / 2 := by
    intro n _ h
    have h2 : (2 * n : ℤ) = 2 * (M : ℤ) - 1 := by
      have h' : (2 : ℝ) * (n : ℝ) = (2 : ℝ) * (M : ℝ) - 1 := by linarith
      exact_mod_cast h'
    omega
  have hB1 := perronDirichletVert_B3_error ((M : ℝ) + 1 / 2) hMp (2 * N) A hc hT
  have hB2 := perronDirichletVert_B3_error ((M : ℝ) - 1 / 2) hMm (2 * N) A hc hT
  have heq1 : (∑ n ∈ (Finset.Icc 1 (2 * N)).filter (fun n : ℕ => (n : ℝ) = (M : ℝ) + 1 / 2), A n) = 0 :=
    Finset.sum_eq_zero fun n hn => absurd (Finset.mem_filter.mp hn).2 (hne_p n (Finset.mem_filter.mp hn).1)
  have heq2 : (∑ n ∈ (Finset.Icc 1 (2 * N)).filter (fun n : ℕ => (n : ℝ) = (M : ℝ) - 1 / 2), A n) = 0 :=
    Finset.sum_eq_zero fun n hn => absurd (Finset.mem_filter.mp hn).2 (hne_m n (Finset.mem_filter.mp hn).1)
  rw [heq1, mul_zero, add_zero] at hB1
  rw [heq2, mul_zero, add_zero] at hB2
  have hsum_diff :
      (∑ n ∈ (Finset.Icc 1 (2 * N)).filter (fun n : ℕ => (n : ℝ) < (M : ℝ) + 1 / 2), A n) -
      (∑ n ∈ (Finset.Icc 1 (2 * N)).filter (fun n : ℕ => (n : ℝ) < (M : ℝ) - 1 / 2), A n) =
      convDiag N M := by
    have hsub : (Finset.Icc 1 (2 * N)).filter (fun n : ℕ => (n : ℝ) < (M : ℝ) - 1 / 2) ⊆
        (Finset.Icc 1 (2 * N)).filter (fun n : ℕ => (n : ℝ) < (M : ℝ) + 1 / 2) := by
      intro n hn
      rw [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, by linarith [hn.2]⟩
    have hsdiff :
        ((Finset.Icc 1 (2 * N)).filter (fun n : ℕ => (n : ℝ) < (M : ℝ) + 1 / 2)) \
        ((Finset.Icc 1 (2 * N)).filter (fun n : ℕ => (n : ℝ) < (M : ℝ) - 1 / 2)) = {M} := by
      ext n
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hlt⟩, hnot⟩
        have hge : (M : ℝ) - 1 / 2 ≤ (n : ℝ) := by
          by_contra hlt2
          exact hnot ⟨by omega, by linarith⟩
        have h1 : n ≤ M := by
          by_contra hgt
          have : (M : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show M + 1 ≤ n by omega)
          linarith
        have h2 : M ≤ n := by
          by_contra hlt3
          have : (n : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (show n + 1 ≤ M by omega)
          linarith
        omega
      · rintro rfl
        refine ⟨⟨⟨by omega, hMN⟩, by linarith⟩, ?_⟩
        rintro ⟨_, hlt⟩
        linarith
    rw [← Finset.sum_sdiff hsub, hsdiff, Finset.sum_singleton]
    simp [A, hM2]
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hrew :
      (1 / (2 * Real.pi * Complex.I : ℂ)) *
          (perronDirichletVert ((M : ℝ) + 1 / 2) (2 * N) A c T -
            perronDirichletVert ((M : ℝ) - 1 / 2) (2 * N) A c T)
        - convDiag N M =
      (1 / (2 * Real.pi * Complex.I : ℂ)) *
        ((perronDirichletVert ((M : ℝ) + 1 / 2) (2 * N) A c T -
            (2 * Real.pi * Complex.I : ℂ) *
              ∑ n ∈ (Finset.Icc 1 (2 * N)).filter (fun n : ℕ => (n : ℝ) < (M : ℝ) + 1 / 2), A n) -
         (perronDirichletVert ((M : ℝ) - 1 / 2) (2 * N) A c T -
            (2 * Real.pi * Complex.I : ℂ) *
              ∑ n ∈ (Finset.Icc 1 (2 * N)).filter (fun n : ℕ => (n : ℝ) < (M : ℝ) - 1 / 2), A n)) := by
    rw [← hsum_diff]
    field_simp [h2piI]
    ring
  rw [hrew, norm_mul]
  have hnorm_inv : ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hnorm_inv]
  have hsub_le := norm_sub_le
    (perronDirichletVert ((M : ℝ) + 1 / 2) (2 * N) A c T -
      (2 * Real.pi * Complex.I : ℂ) *
        ∑ n ∈ (Finset.Icc 1 (2 * N)).filter (fun n : ℕ => (n : ℝ) < (M : ℝ) + 1 / 2), A n)
    (perronDirichletVert ((M : ℝ) - 1 / 2) (2 * N) A c T -
      (2 * Real.pi * Complex.I : ℂ) *
        ∑ n ∈ (Finset.Icc 1 (2 * N)).filter (fun n : ℕ => (n : ℝ) < (M : ℝ) - 1 / 2), A n)
  have hsum_add :
      (∑ n ∈ Finset.Icc 1 (2 * N), ‖A n‖ * perronEndpointError c T (((M : ℝ) + 1 / 2) / (n : ℝ))) +
      (∑ n ∈ Finset.Icc 1 (2 * N), ‖A n‖ * perronEndpointError c T (((M : ℝ) - 1 / 2) / (n : ℝ))) =
      ∑ n ∈ Finset.Icc 1 (2 * N),
        ‖A n‖ * (perronEndpointError c T (((M : ℝ) + 1 / 2) / (n : ℝ)) +
          perronEndpointError c T (((M : ℝ) - 1 / 2) / (n : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  calc (1 / (2 * Real.pi)) *
        ‖(perronDirichletVert ((M : ℝ) + 1 / 2) (2 * N) A c T -
            (2 * Real.pi * Complex.I : ℂ) *
              ∑ n ∈ (Finset.Icc 1 (2 * N)).filter (fun n : ℕ => (n : ℝ) < (M : ℝ) + 1 / 2), A n) -
         (perronDirichletVert ((M : ℝ) - 1 / 2) (2 * N) A c T -
            (2 * Real.pi * Complex.I : ℂ) *
              ∑ n ∈ (Finset.Icc 1 (2 * N)).filter (fun n : ℕ => (n : ℝ) < (M : ℝ) - 1 / 2), A n)‖
      ≤ (1 / (2 * Real.pi)) *
          ((∑ n ∈ Finset.Icc 1 (2 * N), ‖A n‖ * perronEndpointError c T (((M : ℝ) + 1 / 2) / (n : ℝ))) +
           (∑ n ∈ Finset.Icc 1 (2 * N), ‖A n‖ * perronEndpointError c T (((M : ℝ) - 1 / 2) / (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left (le_trans hsub_le (add_le_add hB1 hB2)) (by positivity)
    _ = (1 / (2 * Real.pi)) *
          ∑ n ∈ Finset.Icc 1 (2 * N),
            ‖A n‖ * (perronEndpointError c T (((M : ℝ) + 1 / 2) / (n : ℝ)) +
              perronEndpointError c T (((M : ℝ) - 1 / 2) / (n : ℝ))) := by rw [hsum_add]

/-- Exact Mellin-ratio representation of `perronDirichletVert X (2N) A c T` for `X > 0` and
`c > 1` (0 axioms): on `Re s = c > 1`, `perronDirichletPoly X (2N) A s = X^s · mellin (Eprod N) s / Γ(s)`. -/
theorem perronDirichletVert_convDiag_eq_mellin (N : ℕ) {X c : ℝ} (hX : 0 < X) (hc : 1 < c) (T : ℝ) :
    let A : ℕ → ℂ := fun n => if 2 ≤ n then convDiag N n else 0
    perronDirichletVert X (2 * N) A c T =
      Complex.I * ∫ y : ℝ in (-T)..T,
        ((X : ℂ) ^ ((c : ℂ) + (y : ℂ) * Complex.I) *
          (mellin (Eprod N) ((c : ℂ) + (y : ℂ) * Complex.I) /
            Complex.Gamma ((c : ℂ) + (y : ℂ) * Complex.I))) /
          ((c : ℂ) + (y : ℂ) * Complex.I) := by
  intro A
  unfold perronDirichletVert
  simp only [smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun y _ => ?_
  set s : ℂ := (c : ℂ) + (y : ℂ) * Complex.I
  have hs_re : 1 < s.re := by simp [s, hc]
  have hΓ_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hpoly : perronDirichletPoly X (2 * N) A s =
      (X : ℂ) ^ s * perronDirichlet (2 * N) A s := by
    unfold perronDirichletPoly perronDirichlet
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    rw [perronNum_div X (n : ℝ) hX hn0 s, perronNum_eq_cpow X hX s]
    ring
  rw [hpoly, mellin_Eprod_eq_perronDirichlet N hs_re, mul_div_cancel_left₀ _ hΓ_ne]

/-! ## Concrete `c0N`-based pole layer and equivalence with `Vmin_31_perron_axiom` -/

/-- Concrete pole-layer coefficient `epsilonMPoleConcrete N M` using the exact `w = 1`
Laurent residue `c0N N` instead of `opaque constC0`. -/
noncomputable def epsilonMPoleConcrete (N M : ℕ) : ℂ :=
    -((M1U (paramP N) : ℂ) + (c0N N : ℂ) / (logN N : ℂ)) * (M : ℂ)
    + ((M1U (paramP N) : ℂ) / (logN N : ℂ)) * (M : ℂ) * Complex.log (M : ℂ)
    - (constC3 : ℂ) * (M1U (paramP N) : ℂ) * Complex.log (M : ℂ)
    + (g0 : ℂ)
    + ∑ ρ ∈ zetaZerosN N, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (M : ℂ) ^ ρ
    - ∑ ρ ∈ zetaZerosN N, (constC3 : ℂ) * (zetaZeroMult ρ : ℂ) * (M : ℂ) ^ (ρ - 1)

/-- Concrete smooth-layer `κ`-sum using `epsilonMPoleConcrete`. -/
noncomputable def smoothLayerConcreteSum (N : ℕ) : ℂ :=
  ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
    (kappa N j : ℂ) * (convDiag N (((N : ℤ) + j).toNat) -
      epsilonMPoleConcrete N (((N : ℤ) + j).toNat) - zeroResidueCoeffN N (((N : ℤ) + j).toNat))

/-- Concrete smooth-layer `o(N / logN N)` target. -/
def smoothLayerConcrete_o : Prop :=
  Tendsto (fun N : ℕ => ‖smoothLayerConcreteSum N‖ / ((N : ℝ) / logN N)) atTop (nhds 0)

/-- Replacing `opaque constC0` with the concrete Laurent residue `c0N N` preserves the
`o(N / logN N)` smooth-layer target: `smoothLayerConcrete_o ↔ smoothLayerN_o`. -/
theorem smoothLayerConcrete_o_iff_smoothLayerN_o :
    smoothLayerConcrete_o ↔ smoothLayerN_o := by
  let origSum : ℕ → ℂ := fun N =>
    ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
      (kappa N j : ℂ) * smoothDiffCoeffN N (((N : ℤ) + j).toNat)
  have hdiff_eq : ∀ N : ℕ,
      smoothLayerConcreteSum N - origSum N =
        (((c0N N : ℂ) - (constC0 : ℂ)) / (logN N : ℂ)) * residuePhi N 2 := by
    intro N
    unfold smoothLayerConcreteSum residuePhi
    dsimp only [origSum]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_ge : (2 : ℤ) ≤ (N : ℤ) + j := by
      have := (Finset.mem_Icc.mp hj).1; omega
    have htoNat : (((((N : ℤ) + j).toNat : ℕ) : ℂ)) = (((N : ℤ) + j : ℤ) : ℂ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ (N : ℤ) + j)
    unfold smoothDiffCoeffN epsilonMPoleConcrete epsilonMPoleN
    rw [show (2 : ℂ) - 1 = 1 by ring, Complex.cpow_one, htoNat]
    push_cast
    ring
  have hdiff_o : Tendsto
      (fun N : ℕ => ‖smoothLayerConcreteSum N - origSum N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
    obtain ⟨Cc, hCc, hc0_le⟩ := abs_c0N_eventually_le_log_cube
    have hlog3_div_P : Tendsto (fun N : ℕ => (logN N) ^ 3 / paramP N) atTop (nhds 0) := by
      have hinv : Tendsto (fun N : ℕ => ((Nat.factorial 16 : ℝ)) / logN N) atTop (nhds 0) := by
        have hL_top : Tendsto (fun N : ℕ => logN N) atTop atTop :=
          Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
        simpa using tendsto_const_nhds.div_atTop hL_top
      refine squeeze_zero_norm' ?_ hinv
      filter_upwards [Filter.eventually_ge_atTop 3] with N hN3
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hL : (1 : ℝ) ≤ logN N := by
        have h3 : Real.exp 1 ≤ (N : ℝ) :=
          le_trans (le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num : (2.7182818286 : ℝ) ≤ (3 : ℝ)))
            (by exact_mod_cast hN3)
        simpa [logN] using Real.log_le_log (Real.exp_pos 1) h3
      have hLpos : 0 < logN N := by linarith
      have hPpos : 0 < paramP N := paramP_pos N
      rw [Real.norm_of_nonneg (by positivity)]
      have hexp16 : ((logN N) ^ ((1 : ℝ) / 4)) ^ 16 / (Nat.factorial 16 : ℝ) ≤ paramP N := by
        unfold paramP arcCutoff
        exact Real.pow_div_factorial_le_exp _ (Real.rpow_nonneg hLpos.le _) 16
      have hpow16 : ((logN N) ^ ((1 : ℝ) / 4)) ^ 16 = (logN N) ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
        norm_num
      rw [hpow16] at hexp16
      have hfac_pos : (0 : ℝ) < (Nat.factorial 16 : ℝ) := by positivity
      rw [div_le_div_iff₀ hPpos hLpos]
      have hmul : (logN N) ^ 4 ≤ (Nat.factorial 16 : ℝ) * paramP N := by
        rwa [div_le_iff₀ hfac_pos, mul_comm] at hexp16
      have heq : (logN N) ^ 3 * logN N = (logN N) ^ 4 := by ring
      linarith
    have hdom : Tendsto (fun N : ℕ => (9 * (Cc + |constC0|)) * ((logN N) ^ 3 / paramP N))
        atTop (nhds 0) := by
      simpa using hlog3_div_P.const_mul (9 * (Cc + |constC0|))
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [hc0_le, Goldbach.EvenMoment.eventually_paramP_pow4_le',
      Filter.eventually_gt_atTop 4, Filter.eventually_ge_atTop 3] with N hc0 hP4 hN4 hN3
    have hN1 : 1 ≤ N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hL : (1 : ℝ) ≤ logN N := by
      have h3 : Real.exp 1 ≤ (N : ℝ) :=
        le_trans (le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num : (2.7182818286 : ℝ) ≤ (3 : ℝ)))
          (by exact_mod_cast hN3)
      simpa [logN] using Real.log_le_log (Real.exp_pos 1) h3
    have hLpos : 0 < logN N := by linarith
    have hPpos : 0 < paramP N := paramP_pos N
    have hphi := residuePhi_two_norm_le N hN1 hP4 hN4
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (by positivity)), hdiff_eq N,
      norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hLpos.le]
    have hsub_le : ‖(c0N N : ℂ) - (constC0 : ℂ)‖ ≤ (Cc + |constC0|) * (logN N) ^ 3 := by
      have h1 : ‖(c0N N : ℂ) - (constC0 : ℂ)‖ = |c0N N - constC0| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [h1]
      have hcube : (1 : ℝ) ≤ (logN N) ^ 3 := one_le_pow₀ hL
      have h1_le : |constC0| ≤ |constC0| * (logN N) ^ 3 := by
        calc |constC0| = |constC0| * 1 := (mul_one _).symm
          _ ≤ |constC0| * (logN N) ^ 3 := mul_le_mul_of_nonneg_left hcube (abs_nonneg _)
      calc |c0N N - constC0| ≤ |c0N N| + |constC0| := abs_sub _ _
        _ ≤ Cc * (logN N) ^ 3 + |constC0| * (logN N) ^ 3 := add_le_add hc0 h1_le
        _ = (Cc + |constC0|) * (logN N) ^ 3 := by ring
    calc ‖(c0N N : ℂ) - (constC0 : ℂ)‖ / logN N * ‖residuePhi N 2‖ / ((N : ℝ) / logN N)
        = ‖(c0N N : ℂ) - (constC0 : ℂ)‖ * ‖residuePhi N 2‖ / (N : ℝ) := by
          field_simp [hLpos.ne', hNpos.ne']
      _ ≤ ((Cc + |constC0|) * (logN N) ^ 3) * (9 * (N : ℝ) / paramP N) / (N : ℝ) := by
          gcongr
      _ = (9 * (Cc + |constC0|)) * ((logN N) ^ 3 / paramP N) := by
          field_simp [hNpos.ne', hPpos.ne']
  constructor
  · intro hC
    unfold smoothLayerN_o
    refine squeeze_zero_norm' ?_ (by simpa using hC.add hdiff_o)
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN3
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < logN N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (by positivity)), ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc ‖origSum N‖
        = ‖smoothLayerConcreteSum N - (smoothLayerConcreteSum N - origSum N)‖ := by ring_nf
      _ ≤ ‖smoothLayerConcreteSum N‖ + ‖smoothLayerConcreteSum N - origSum N‖ := norm_sub_le _ _
  · intro hN
    unfold smoothLayerConcrete_o
    refine squeeze_zero_norm' ?_ (by simpa using hN.add hdiff_o)
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN3
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < logN N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (by positivity)), ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc ‖smoothLayerConcreteSum N‖
        = ‖origSum N + (smoothLayerConcreteSum N - origSum N)‖ := by ring_nf
      _ ≤ ‖origSum N‖ + ‖smoothLayerConcreteSum N - origSum N‖ := norm_add_le _ _

/-- Equivalence between `Vmin_31_perron_axiom`'s statement and `smoothLayerConcrete_o`
(using the concrete `w = 1` Laurent residue `c0N N`, with no `opaque constC0` obstruction). -/
theorem Vmin_31_stmt_iff_smoothLayerConcrete_o (hVK_ax : ZetaZeroVKRegion) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) ↔ smoothLayerConcrete_o :=
  (Vmin_31_stmt_iff_smoothLayerN_o hVK_ax).trans smoothLayerConcrete_o_iff_smoothLayerN_o.symm

/-! ## Complex-ray Mellin rotation for `Eprod N` (Block 3) -/

/-- Complex-argument product `EprodZ N z = E1z N z * L3z N z`. -/
def EprodZ (N : ℕ) (z : ℂ) : ℂ := E1z N z * L3z N z

/-- On the real axis, `EprodZ N (t : ℂ) = Eprod N t`. -/
lemma EprodZ_ofReal (N : ℕ) (t : ℝ) : EprodZ N (t : ℂ) = Eprod N t := by
  unfold EprodZ Eprod L3z L3t
  rw [E1z_ofReal]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1; simp [mul_comm]

/-- Expansion of `EprodZ N z` as a finite exponential sum `∑_{M=2}^{2N} convDiag N M * e^{-M z}`. -/
lemma EprodZ_eq_sum_convDiag (N : ℕ) (z : ℂ) :
    EprodZ N z = ∑ M ∈ Finset.Icc 2 (2 * N), convDiag N M * Complex.exp (-(M : ℂ) * z) := by
  unfold EprodZ E1z L3z
  rw [mul_comm, Finset.sum_mul_sum, ← Finset.sum_product']
  have hmaps : ∀ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, p.1 + p.2 ∈ Finset.Icc 2 (2 * N) := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp ⊢
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun M _ => ?_
  unfold convDiag D31Idx D31Coeff
  rw [Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hsum : p.1 + p.2 = M
  · simp only [if_pos hsum]
    have hexp : Complex.exp (-(M : ℂ) * z) =
        Complex.exp (-(p.1 : ℂ) * z) * Complex.exp (-(p.2 : ℂ) * z) := by
      rw [← Complex.exp_add, ← hsum]; push_cast; congr 1; ring
    rw [hexp]; ring
  · simp [if_neg hsum]

/-- Helper: `t ^ (a - 1) * exp (-δ * t)` is integrable on `(0, ∞)` for `a > 0, δ > 0`. -/
private lemma integrableOn_rpow_mul_exp_neg_Ioi {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * Real.exp (-δ * t)) (Set.Ioi (0 : ℝ)) volume := by
  have h0 : Integrable ((Set.Ioi (0 : ℝ)).indicator (fun x : ℝ => Real.exp (-x) * x ^ (a - 1))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (Real.GammaIntegral_convergent ha)
  have h1 := h0.comp_mul_left' hδ.ne'
  have h2 : IntegrableOn (fun t : ℝ => Real.exp (-(δ * t)) * (δ * t) ^ (a - 1)) (Set.Ioi (0 : ℝ)) volume := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine h1.congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    by_cases ht : 0 < t
    · have hδt : 0 < δ * t := mul_pos hδ ht
      rw [Set.indicator_of_mem (show δ * t ∈ Set.Ioi 0 from hδt),
        Set.indicator_of_mem (show t ∈ Set.Ioi 0 from ht)]
    · have hδt : ¬ (0 < δ * t) := fun h => ht (pos_of_mul_pos_right h hδ.le)
      rw [Set.indicator_of_notMem (show δ * t ∉ Set.Ioi 0 from hδt),
        Set.indicator_of_notMem (show t ∉ Set.Ioi 0 from ht)]
  refine IntegrableOn.congr_fun (h2.const_mul (δ ^ (-(a - 1)))) (fun t ht => ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht
  rw [Real.mul_rpow hδ.le ht0.le, show -(δ * t) = -δ * t by ring]
  have hpow : δ ^ (-(a - 1)) * δ ^ (a - 1) = 1 := by
    rw [← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero]
  calc δ ^ (-(a - 1)) * (Real.exp (-δ * t) * (δ ^ (a - 1) * t ^ (a - 1)))
      = (δ ^ (-(a - 1)) * δ ^ (a - 1)) * (t ^ (a - 1) * Real.exp (-δ * t)) := by ring
    _ = t ^ (a - 1) * Real.exp (-δ * t) := by rw [hpow, one_mul]

/-- Analytic continuation of `∫_0^∞ t^{s-1} e^{-w t} dt = w^{-s} Γ(s)` to `Re w > 0`
(for `Re s > 0`), via the identity theorem from `(0, ∞)`. -/
lemma integral_cpow_mul_exp_neg_complex_Ioi {s w : ℂ} (hs : 0 < s.re) (hw : 0 < w.re) :
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-w * (t : ℂ)) =
      w ^ (-s) * Complex.Gamma s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let F : ℂ → ℂ := fun z => ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-z * (t : ℂ))
  let G : ℂ → ℂ := fun z => z ^ (-s) * Complex.Gamma s
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U :=
    (convex_halfSpace_re_gt 0).isPreconnected
  have hG_ana : AnalyticOnNhd ℂ G U := by
    intro z hz
    have hdiff : DifferentiableOn ℂ G U := fun ζ hζ =>
      ((differentiableAt_id.cpow_const (Or.inl hζ)).mul (differentiableAt_const _)).differentiableWithinAt
    exact hdiff.analyticAt (hU_open.mem_nhds hz)
  have hF_ana : AnalyticOnNhd ℂ F U := by
    intro z₀ hz₀
    have hdiff : DifferentiableOn ℂ F U := by
      intro z hz
      set δ : ℝ := z.re / 2 with hδ_def
      have hδ : 0 < δ := half_pos hz
      have hderiv_at : HasDerivAt F
          (∫ t in Set.Ioi (0 : ℝ), -(t : ℂ) * ((t : ℂ) ^ (s - 1) * Complex.exp (-z * (t : ℂ)))) z := by
        refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (F := fun ζ t => (t : ℂ) ^ (s - 1) * Complex.exp (-ζ * (t : ℂ)))
          (F' := fun ζ t => -(t : ℂ) * ((t : ℂ) ^ (s - 1) * Complex.exp (-ζ * (t : ℂ))))
          (bound := fun t => (2 / δ) * (t ^ (s.re - 1) * Real.exp (-(δ / 2) * t)))
          (Metric.ball_mem_nhds z hδ)
          (Filter.Eventually.of_forall fun ζ => ?_) ?_ ?_ ?_ ?_ ?_).2
        · -- AEStronglyMeasurable of integrand
          refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
          have ht0 : 0 < t := ht
          exact ((Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr (by linarith))).continuousWithinAt).mul
            ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousWithinAt)
        · -- Integrable at `z`
          refine (integrableOn_rpow_mul_exp_neg_Ioi hs hδ).mono' ?_ ?_
          · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
            have ht0 : 0 < t := ht
            exact ((Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr (by linarith))).continuousWithinAt).mul
              ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousWithinAt)
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have ht0 : 0 < t := ht
            rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re, Complex.norm_exp]
            have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
            rw [hre]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hδ_def])) (Real.rpow_nonneg ht0.le _)
        · -- AEStronglyMeasurable of derivative at `z`
          refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
          have ht0 : 0 < t := ht
          exact (Complex.continuous_ofReal.neg.continuousWithinAt).mul
            (((Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr (by linarith))).continuousWithinAt).mul
              ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousWithinAt))
        · -- Bound on derivative on `ball z δ`
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          intro ζ hζ
          have ht0 : 0 < t := ht
          have hζ_re : δ < ζ.re := by
            have h1 := Complex.abs_re_le_norm (ζ - z)
            rw [show (ζ - z).re = ζ.re - z.re by simp] at h1
            have h2 : ‖ζ - z‖ < δ := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hζ
            have h3 : |ζ.re - z.re| < δ := lt_of_le_of_lt h1 h2
            linarith [(abs_lt.mp h3).1, hδ_def]
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0.le,
            norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re, Complex.norm_exp]
          have hre : (-ζ * (t : ℂ)).re = -ζ.re * t := by simp
          rw [hre]
          have hbound_t : t * Real.exp (-ζ.re * t) ≤ (2 / δ) * Real.exp (-(δ / 2) * t) := by
            have h1 : (δ / 2) * t ≤ Real.exp ((δ / 2) * t) := by linarith [Real.add_one_le_exp ((δ / 2) * t)]
            have h2 : t * Real.exp (-(δ / 2) * t) ≤ 2 / δ := by
              rw [show -(δ / 2) * t = -((δ / 2) * t) by ring, Real.exp_neg, ← div_eq_mul_inv,
                div_le_div_iff₀ (Real.exp_pos _) hδ]
              nlinarith
            have h3 : Real.exp (-ζ.re * t) ≤ Real.exp (-(δ / 2) * t) * Real.exp (-(δ / 2) * t) := by
              rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by nlinarith)
            calc t * Real.exp (-ζ.re * t)
                ≤ t * (Real.exp (-(δ / 2) * t) * Real.exp (-(δ / 2) * t)) := mul_le_mul_of_nonneg_left h3 ht0.le
              _ = (t * Real.exp (-(δ / 2) * t)) * Real.exp (-(δ / 2) * t) := by ring
              _ ≤ (2 / δ) * Real.exp (-(δ / 2) * t) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          calc t * (t ^ (s.re - 1) * Real.exp (-ζ.re * t))
              = t ^ (s.re - 1) * (t * Real.exp (-ζ.re * t)) := by ring
            _ ≤ t ^ (s.re - 1) * ((2 / δ) * Real.exp (-(δ / 2) * t)) :=
                mul_le_mul_of_nonneg_left hbound_t (Real.rpow_nonneg ht0.le _)
            _ = (2 / δ) * (t ^ (s.re - 1) * Real.exp (-(δ / 2) * t)) := by ring
        · -- Integrability of `(2 / δ) * (t^(s.re - 1) * exp(-(δ/2) * t))`
          exact (integrableOn_rpow_mul_exp_neg_Ioi hs (by positivity)).const_mul (2 / δ)
        · -- Pointwise `HasDerivAt`
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
          intro ζ _
          have h1 : HasDerivAt (fun ξ : ℂ => -ξ * (t : ℂ)) (-(t : ℂ)) ζ := by
            simpa using ((hasDerivAt_id ζ).neg.mul_const (t : ℂ))
          have h2 := h1.cexp.const_mul ((t : ℂ) ^ (s - 1))
          have hval : (t : ℂ) ^ (s - 1) * (Complex.exp (-ζ * (t : ℂ)) * -(t : ℂ)) =
              -(t : ℂ) * ((t : ℂ) ^ (s - 1) * Complex.exp (-ζ * (t : ℂ))) := by ring
          rwa [hval] at h2
      exact hderiv_at.differentiableAt.differentiableWithinAt
    exact hdiff.analyticAt (hU_open.mem_nhds hz₀)
  -- `F` and `G` agree on `{w : ℂ | ∃ r : ℝ, 0 < r ∧ w = r}`, which accumulates at `1 ∈ U`.
  have hfreq : ∃ᶠ z in nhdsWithin (1 : ℂ) {1}ᶜ, F z = G z := by
    rw [Filter.frequently_iff]
    intro S hS
    rw [mem_nhdsWithin] at hS
    obtain ⟨V, hV_open, h1V, hVS⟩ := hS
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open 1 h1V
    let r : ℝ := 1 + ε / 2
    have hr_pos : 0 < r := by positivity
    have hr_ne : (r : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp [r] at this; linarith
    have hr_ball : (r : ℂ) ∈ Metric.ball (1 : ℂ) ε := by
      rw [Metric.mem_ball, Complex.dist_eq]
      have : (r : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) := by dsimp [r]; push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    refine ⟨(r : ℂ), hVS ⟨hball hr_ball, hr_ne⟩, ?_⟩
    dsimp [F, G]
    have h1 := Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hr_pos
    have h2 : (1 / (r : ℂ)) ^ s = (r : ℂ) ^ (-s) := by
      rw [one_div, Complex.cpow_neg]
      rw [Complex.inv_cpow_eq_ite]
      have : (r : ℂ).arg ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg hr_pos.le]; exact Real.pi_ne_zero.symm
      rw [if_neg this]
    rw [← h2, ← h1]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    congr 1; congr 1; ring
  exact hF_ana.eqOn_of_preconnected_of_frequently_eq hG_ana hU_conn (by simp [U]) hfreq hw

/-- Complex-ray Mellin rotation for `Eprod N`: for `Re s > 0` and `|φ| < π / 2`,
`mellin (Eprod N) s = e^{i φ s} ∫_0^∞ r^{s-1} EprodZ N (r e^{iφ}) dr`. -/
lemma mellin_Eprod_eq_ray (N : ℕ) {s : ℂ} (hs : 0 < s.re) {φ : ℝ} (hφ : |φ| < Real.pi / 2) :
    mellin (Eprod N) s =
      Complex.exp (Complex.I * (φ : ℂ) * s) *
        ∫ r in Set.Ioi (0 : ℝ),
          (r : ℂ) ^ (s - 1) * EprodZ N ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) := by
  have hcos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hφ).1], by linarith [(abs_lt.mp hφ).2]⟩
  have harg_mem : (Complex.I * (φ : ℂ)).im ∈ Set.Ioc (-Real.pi) Real.pi := by
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, Set.mem_Ioc]
    exact ⟨by linarith [(abs_lt.mp hφ).1, Real.pi_pos], by linarith [(abs_lt.mp hφ).2, Real.pi_pos]⟩
  have hint_term : ∀ (w : ℂ), 0 < w.re →
      IntegrableOn (fun r : ℝ => (r : ℂ) ^ (s - 1) * Complex.exp (-w * (r : ℂ))) (Set.Ioi 0) volume := by
    intro w hw
    refine (integrableOn_rpow_mul_exp_neg_Ioi hs hw).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun r hr => ?_) measurableSet_Ioi
      have hr0 : 0 < r := hr
      exact ((Complex.continuousAt_ofReal_cpow_const r (s - 1) (Or.inr (by linarith))).continuousWithinAt).mul
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousWithinAt)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := hr
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr0, Complex.sub_re, Complex.one_re, Complex.norm_exp]
      have hre : (-w * (r : ℂ)).re = -w.re * r := by simp
      rw [hre]
  -- Expand LHS using `EprodZ_ofReal` and `EprodZ_eq_sum_convDiag`
  have hlhs : mellin (Eprod N) s =
      ∑ M ∈ Finset.Icc 2 (2 * N), convDiag N M * ((M : ℂ) ^ (-s) * Complex.Gamma s) := by
    unfold mellin
    have hcongr : ∀ r ∈ Set.Ioi (0 : ℝ),
        (r : ℂ) ^ (s - 1) • Eprod N r =
          ∑ M ∈ Finset.Icc 2 (2 * N),
            convDiag N M * ((r : ℂ) ^ (s - 1) * Complex.exp (-(M : ℂ) * (r : ℂ))) := by
      intro r _
      rw [smul_eq_mul, ← EprodZ_ofReal, EprodZ_eq_sum_convDiag, Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ => by ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
      MeasureTheory.integral_finset_sum]
    · refine Finset.sum_congr rfl fun M hM => ?_
      rw [MeasureTheory.integral_const_mul]
      have hMpos : (0 : ℝ) < (M : ℝ) := by
        have := (Finset.mem_Icc.mp hM).1; exact_mod_cast (by omega : 0 < M)
      rw [integral_cpow_mul_exp_neg_complex_Ioi hs (by simpa using hMpos)]
    · intro M hM
      have hMpos : (0 : ℝ) < (M : ℝ) := by
        have := (Finset.mem_Icc.mp hM).1; exact_mod_cast (by omega : 0 < M)
      exact (hint_term (M : ℂ) (by simpa using hMpos)).const_mul _
  -- Expand RHS integral using `EprodZ_eq_sum_convDiag`
  have hrhs : ∫ r in Set.Ioi (0 : ℝ),
        (r : ℂ) ^ (s - 1) * EprodZ N ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) =
      ∑ M ∈ Finset.Icc 2 (2 * N),
        convDiag N M * (((M : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ^ (-s) * Complex.Gamma s) := by
    have hcongr : ∀ r ∈ Set.Ioi (0 : ℝ),
        (r : ℂ) ^ (s - 1) * EprodZ N ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) =
          ∑ M ∈ Finset.Icc 2 (2 * N),
            convDiag N M * ((r : ℂ) ^ (s - 1) *
              Complex.exp (-((M : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) * (r : ℂ))) := by
      intro r _
      rw [EprodZ_eq_sum_convDiag, Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ => ?_
      have hexp : -(M : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) =
          -((M : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) * (r : ℂ) := by ring
      rw [hexp]; ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
      MeasureTheory.integral_finset_sum]
    · refine Finset.sum_congr rfl fun M hM => ?_
      rw [MeasureTheory.integral_const_mul]
      have hMpos : (0 : ℝ) < (M : ℝ) := by
        have := (Finset.mem_Icc.mp hM).1; exact_mod_cast (by omega : 0 < M)
      have hw_re : 0 < ((M : ℂ) * Complex.exp (Complex.I * (φ : ℂ))).re := by
        have h1 : (Complex.exp (Complex.I * (φ : ℂ))).re = Real.cos φ := by
          rw [mul_comm, Complex.exp_ofReal_mul_I_re]
        have h2 : ((M : ℂ) * Complex.exp (Complex.I * (φ : ℂ))).re =
            (M : ℝ) * (Complex.exp (Complex.I * (φ : ℂ))).re := by
          simp
        rw [h2, h1]; exact mul_pos hMpos hcos
      rw [integral_cpow_mul_exp_neg_complex_Ioi hs hw_re]
    · intro M hM
      have hMpos : (0 : ℝ) < (M : ℝ) := by
        have := (Finset.mem_Icc.mp hM).1; exact_mod_cast (by omega : 0 < M)
      have hw_re : 0 < ((M : ℂ) * Complex.exp (Complex.I * (φ : ℂ))).re := by
        have h1 : (Complex.exp (Complex.I * (φ : ℂ))).re = Real.cos φ := by
          rw [mul_comm, Complex.exp_ofReal_mul_I_re]
        have h2 : ((M : ℂ) * Complex.exp (Complex.I * (φ : ℂ))).re =
            (M : ℝ) * (Complex.exp (Complex.I * (φ : ℂ))).re := by
          simp
        rw [h2, h1]; exact mul_pos hMpos hcos
      exact (hint_term _ hw_re).const_mul _
  rw [hlhs, hrhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  have hcpow : ((M : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ^ (-s) =
      (M : ℂ) ^ (-s) * Complex.exp (-(Complex.I * (φ : ℂ) * s)) := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by
      have := (Finset.mem_Icc.mp hM).1; exact_mod_cast (by omega : 0 < M)
    have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
    have hprod_eq : (M : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) =
        Complex.exp (Complex.log (M : ℂ) + Complex.I * (φ : ℂ)) := by
      rw [Complex.exp_add, Complex.exp_log hMne]
    have him : (Complex.log (M : ℂ) + Complex.I * (φ : ℂ)).im ∈ Set.Ioc (-Real.pi) Real.pi := by
      have hlog_im : (Complex.log (M : ℂ)).im = 0 := by
        rw [show (M : ℂ) = ((M : ℝ) : ℂ) by simp, ← Complex.ofReal_log hMpos.le, Complex.ofReal_im]
      simpa [Complex.add_im, hlog_im] using harg_mem
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hMne (Complex.exp_ne_zero _)),
      Complex.cpow_def_of_ne_zero hMne, hprod_eq, Complex.log_exp him.1 him.2, ← Complex.exp_add]
    congr 1; ring
  rw [hcpow]
  have hcancel : Complex.exp (Complex.I * (φ : ℂ) * s) *
      Complex.exp (-(Complex.I * (φ : ℂ) * s)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  calc convDiag N M * ((M : ℂ) ^ (-s) * Complex.Gamma s)
      = 1 * (convDiag N M * ((M : ℂ) ^ (-s) * Complex.Gamma s)) := (one_mul _).symm
    _ = (Complex.exp (Complex.I * (φ : ℂ) * s) * Complex.exp (-(Complex.I * (φ : ℂ) * s))) *
          (convDiag N M * ((M : ℂ) ^ (-s) * Complex.Gamma s)) := by rw [hcancel]
    _ = Complex.exp (Complex.I * (φ : ℂ) * s) *
          (convDiag N M * (((M : ℂ) ^ (-s) * Complex.exp (-(Complex.I * (φ : ℂ) * s))) *
            Complex.Gamma s)) := by ring

end Goldbach
