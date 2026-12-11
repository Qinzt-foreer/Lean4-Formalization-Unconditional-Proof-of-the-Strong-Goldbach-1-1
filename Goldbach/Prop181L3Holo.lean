import Goldbach.Prop181L3ComplexRay

/-!
# Holomorphic Mellin-inversion layer for `L3z` (complex-ray extension)

Auxiliary bounds for `Γ(w) z^{-w}` on sectors `|arg z| ≤ π/2 - c`, used to identify the complex
Laplace series `L3zInf N z` with its vertical Mellin integral on `Re z > 0` by the identity theorem.
-/

namespace Goldbach

open scoped BigOperators
open Filter MeasureTheory

/-- If `c ‖z‖ ≤ Re z` with `0 < c ≤ 1/2`, then `|arg z| ≤ π/2 - c`. -/
lemma abs_arg_le_pi_div_two_sub_of_re_ge {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) {z : ℂ}
    (hz : c * ‖z‖ ≤ z.re) : |Complex.arg z| ≤ Real.pi / 2 - c := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  by_cases hz0 : z = 0
  · subst hz0
    rw [Complex.arg_zero, abs_zero]
    linarith
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hcos : Real.cos (Complex.arg z) = z.re / ‖z‖ := Complex.cos_arg hz0
  have hc_le : c ≤ Real.cos |Complex.arg z| := by
    rw [Real.cos_abs, hcos, le_div_iff₀ hnorm]
    linarith
  have hsin : Real.sin c ≤ c := Real.sin_le hc0.le
  have hcos_shift : Real.cos (Real.pi / 2 - c) = Real.sin c := Real.cos_pi_div_two_sub c
  by_contra hcon
  push_neg at hcon
  have hlt : Real.cos |Complex.arg z| < Real.cos (Real.pi / 2 - c) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (Complex.abs_arg_le_pi z) hcon
  linarith

/-- Uniform bound `‖Γ(w) z^{-w}‖ ≤ C_c ‖z‖^{-Re w} e^{-(c/2)|Im w|}` on the strip
`1/2 ≤ Re w ≤ 7/2`, for every `z ≠ 0` with `c ‖z‖ ≤ Re z`. -/
lemma norm_Gamma_mul_cpow_le_of_re_ge {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) {z : ℂ}
    (hz : c * ‖z‖ ≤ z.re) (hz0 : z ≠ 0) {w : ℂ} (h1 : (1 / 2 : ℝ) ≤ w.re) (h2 : w.re ≤ (7 / 2 : ℝ)) :
    ‖Complex.Gamma w * z ^ (-w)‖ ≤
      64000 * Real.sqrt (2 * Real.pi) * c ^ (-3 : ℝ) * ‖z‖ ^ (-w.re) * Real.exp (-(c / 2) * |w.im|) := by
  have harg := abs_arg_le_pi_div_two_sub_of_re_ge hc0 hc1 hz
  have hrep : (‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ)) = z := by
    rw [mul_comm Complex.I]
    exact Complex.norm_mul_exp_arg_mul_I z
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have key := norm_Gamma_mul_ray_cpow_neg_le hr hc0 (by linarith) harg h1 h2
  rw [hrep] at key
  exact key


/-! ## Seven-halves line: holomorphy of `z ↦ ∫ Γ(w) L₃(w) z^{-w}` and identification with `L3zInf` -/

section SevenLineHolo

open Real Set Topology Metric


noncomputable section

/-- The vertical line `Re w = 7/2`, parametrised by `y ∈ ℝ`. -/
def sevenLine (y : ℝ) : ℂ := ((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I

lemma sevenLine_re (y : ℝ) : (sevenLine y).re = 7 / 2 := by simp [sevenLine]

lemma sevenLine_im (y : ℝ) : (sevenLine y).im = y := by simp [sevenLine]

lemma continuous_sevenLine : Continuous sevenLine := by
  unfold sevenLine; fun_prop

lemma norm_sevenLine_le (y : ℝ) : ‖sevenLine y‖ ≤ 7 / 2 * (1 + |y|) := by
  have h1 : ‖sevenLine y‖ ≤ 7 / 2 + |y| := by
    unfold sevenLine
    calc ‖((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I‖
        ≤ ‖((7 / 2 : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = 7 / 2 + |y| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 2)]
  have := abs_nonneg y
  linarith

lemma integrable_exp_neg_mul_abs' {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : ℝ => Real.exp (-b * |y|)) := by
  have hpos : IntegrableOn (fun y : ℝ => Real.exp (-b * y)) (Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 hb
  have hIci : IntegrableOn (fun y : ℝ => Real.exp (-b * |y|)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine hpos.congr_fun (fun y hy => ?_) measurableSet_Ioi
    simp [abs_of_pos (Set.mem_Ioi.mp hy)]
  have hIic : IntegrableOn (fun y : ℝ => Real.exp (-b * |y|)) (Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have h2 : IntegrableOn (fun y : ℝ => Real.exp (-b * -y)) (Iio 0) := by
      have := hpos.comp_neg
      rwa [Set.neg_Ioi, neg_zero] at this
    refine h2.congr_fun (fun y hy => ?_) measurableSet_Iio
    simp [abs_of_neg (Set.mem_Iio.mp hy)]
  have hall := hIic.union hIci
  rw [Set.Iic_union_Ici, integrableOn_univ] at hall
  exact hall

lemma integrable_one_add_abs_mul_exp_neg' {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : ℝ => (1 + |y|) * Real.exp (-b * |y|)) := by
  have hb2 : 0 < b / 2 := half_pos hb
  have h1 : Integrable (fun y : ℝ => (1 + 2 / b) * Real.exp (-(b / 2) * |y|)) :=
    (integrable_exp_neg_mul_abs' hb2).const_mul (1 + 2 / b)
  refine Integrable.mono' h1 ?_ (Filter.Eventually.of_forall fun y => ?_)
  · exact (by fun_prop : Continuous fun y : ℝ => (1 + |y|) * Real.exp (-b * |y|)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    have hu0 : 0 ≤ (b / 2) * |y| := by positivity
    have hcore : 1 + |y| ≤ (1 + 2 / b) * (1 + (b / 2) * |y|) := by
      have h2b : 2 / b * ((b / 2) * |y|) = |y| := by
        field_simp
      have h2b0 : 0 ≤ 2 / b := by positivity
      nlinarith [abs_nonneg y]
    have hexpu : Real.exp (-((b / 2) * |y|)) * (1 + (b / 2) * |y|) ≤ 1 := by
      have h := Real.add_one_le_exp ((b / 2) * |y|)
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      linarith
    have hsplit : Real.exp (-b * |y|) = Real.exp (-(b / 2) * |y|) * Real.exp (-(b / 2) * |y|) := by
      rw [← Real.exp_add]; congr 1; ring
    have hE1 : 0 ≤ Real.exp (-(b / 2) * |y|) := (Real.exp_pos _).le
    have hE2 : Real.exp (-(b / 2) * |y|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg y])
    have h2pos : 0 ≤ 1 + 2 / b := by positivity
    rw [hsplit]
    calc (1 + |y|) * (Real.exp (-(b / 2) * |y|) * Real.exp (-(b / 2) * |y|))
        = ((1 + |y|) * Real.exp (-(b / 2) * |y|)) * Real.exp (-(b / 2) * |y|) := by ring
      _ ≤ ((1 + 2 / b) * (1 + (b / 2) * |y|) * Real.exp (-(b / 2) * |y|)) * Real.exp (-(b / 2) * |y|) := by
          apply mul_le_mul_of_nonneg_right _ hE1
          apply mul_le_mul_of_nonneg_right hcore hE1
      _ = (1 + 2 / b) * (Real.exp (-(b / 2) * |y|) * (1 + (b / 2) * |y|)) * Real.exp (-(b / 2) * |y|) := by ring
      _ ≤ (1 + 2 / b) * 1 * Real.exp (-(b / 2) * |y|) := by
          apply mul_le_mul_of_nonneg_right _ hE1
          apply mul_le_mul_of_nonneg_left (by simpa [mul_comm] using hexpu) h2pos
      _ = (1 + 2 / b) * Real.exp (-(b / 2) * |y|) := by ring

lemma norm_L3meromorphic_seven_halves_le (N : ℕ) (y : ℝ) :
    ‖L3meromorphic N (sevenLine y)‖ ≤ ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  have hbound_series : Summable (fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
    have h := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
    simpa using h
  have hterm_le : ∀ n : ℕ,
      ‖((vaughanLambda3 N n : ℝ) : ℂ) * (n : ℂ) ^ (-(sevenLine y))‖ ≤ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      have hz : vaughanLambda3 N 0 = 0 := by
        have h := abs_vaughanLambda3_le_sq N 0; simpa using h
      simp [hz]
    · have hn : 0 < n := Nat.pos_of_ne_zero hn0
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast_cpow_of_pos hn]
      have hre : (-(sevenLine y)).re = -(7 / 2 : ℝ) := by simp [sevenLine_re]
      rw [hre]
      calc |vaughanLambda3 N n| * (n : ℝ) ^ (-(7 / 2 : ℝ))
          ≤ ((n : ℝ)) ^ 2 * (n : ℝ) ^ (-(7 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (abs_vaughanLambda3_le_sq N n)
              (Real.rpow_nonneg (le_of_lt hnR) _)
        _ = (n : ℝ) ^ ((2 : ℝ) + (-(7 / 2 : ℝ))) := by
            rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnR]; norm_num
        _ = ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← Real.rpow_neg (le_of_lt hnR)]; congr 1; norm_num
  have hre2 : 2 < (sevenLine y).re := by rw [sevenLine_re]; norm_num
  rw [← L3dirichletInf_eq_meromorphic N hre2]
  unfold L3dirichletInf
  calc ‖∑' n : ℕ, ((vaughanLambda3 N n : ℝ) : ℂ) * (n : ℂ) ^ (-(sevenLine y))‖
      ≤ ∑' n : ℕ, ‖((vaughanLambda3 N n : ℝ) : ℂ) * (n : ℂ) ^ (-(sevenLine y))‖ :=
        norm_tsum_le_tsum_norm
          (hbound_series.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hterm_le n))
    _ ≤ ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
        Summable.tsum_le_tsum (fun n => hterm_le n)
          (hbound_series.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hterm_le n))
          hbound_series

lemma exists_sector_ball {z0 : ℂ} (hz0 : 0 < z0.re) :
    ∃ c ε : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ 0 < ε ∧ ε ≤ ‖z0‖ / 2 ∧
      ∀ z ∈ Metric.ball z0 ε, c * ‖z‖ ≤ z.re ∧ 0 < z.re ∧ ‖z0‖ / 2 ≤ ‖z‖ := by
  have hnorm : 0 < ‖z0‖ := lt_of_lt_of_le hz0 (Complex.re_le_norm z0)
  refine ⟨z0.re / (3 * ‖z0‖), min (z0.re / 2) (‖z0‖ / 2), ?_, ?_, ?_, ?_, ?_⟩
  · exact div_pos hz0 (mul_pos (by norm_num) hnorm)
  · rw [div_le_iff₀ (mul_pos (by norm_num) hnorm)]
    linarith [Complex.re_le_norm z0]
  · exact lt_min (half_pos hz0) (half_pos hnorm)
  · exact min_le_right _ _
  · intro z hz
    have hn : ‖z - z0‖ < min (z0.re / 2) (‖z0‖ / 2) := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have h1 : ‖z - z0‖ < z0.re / 2 := lt_of_lt_of_le hn (min_le_left _ _)
    have h2 : ‖z - z0‖ < ‖z0‖ / 2 := lt_of_lt_of_le hn (min_le_right _ _)
    have hre : |z.re - z0.re| ≤ ‖z - z0‖ := by
      have h := Complex.abs_re_le_norm (z - z0)
      simpa [Complex.sub_re] using h
    have h3 := abs_lt.mp (lt_of_le_of_lt hre h1)
    have hzre : 0 < z.re := by linarith [h3.1]
    have hnz : ‖z‖ ≤ 3 / 2 * ‖z0‖ := by
      have h4 : z0 + (z - z0) = z := by ring
      have h5 := norm_add_le z0 (z - z0)
      rw [h4] at h5
      linarith
    have hnz' : ‖z0‖ / 2 ≤ ‖z‖ := by
      have h4 : z + (z0 - z) = z0 := by ring
      have h5 := norm_add_le z (z0 - z)
      rw [h4] at h5
      have h6 : ‖z0 - z‖ = ‖z - z0‖ := norm_sub_rev _ _
      linarith
    refine ⟨?_, hzre, hnz'⟩
    calc (z0.re / (3 * ‖z0‖)) * ‖z‖ ≤ (z0.re / (3 * ‖z0‖)) * (3 / 2 * ‖z0‖) :=
          mul_le_mul_of_nonneg_left hnz (div_pos hz0 (mul_pos (by norm_num) hnorm)).le
      _ = z0.re / 2 := by
          rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (by norm_num) hnorm.ne')]
          ring
      _ ≤ z.re := by linarith [h3.1]

lemma ne_zero_of_re_pos {ζ : ℂ} (h : 0 < ζ.re) : ζ ≠ 0 := by
  rintro rfl
  simp at h

lemma continuous_line_of_diff {g : ℂ → ℂ} (hg : ∀ y : ℝ, DifferentiableAt ℂ g (sevenLine y)) :
    Continuous fun y : ℝ => g (sevenLine y) :=
  continuous_iff_continuousAt.2 fun y => (hg y).continuousAt.comp continuous_sevenLine.continuousAt

lemma differentiableAt_L3meromorphic_of_one_lt {N : ℕ} {w : ℂ} (hw : 1 < w.re) :
    DifferentiableAt ℂ (L3meromorphic N) w := by
  have hw1 : w ≠ 1 := by
    intro h; rw [h] at hw; simp at hw
  have hζ : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hw
  have hζ_diff : DifferentiableAt ℂ riemannZeta w := differentiableAt_riemannZeta hw1
  have hM : DifferentiableAt ℂ (M_le_U N) w := by
    unfold M_le_U
    exact DifferentiableAt.fun_sum fun d hd =>
      (differentiableAt_const _).mul (DifferentiableAt.const_cpow differentiableAt_id.neg
        (Or.inl (Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hd).1; omega))))
  have hLV : DifferentiableAt ℂ (L_le_V N) w := by
    unfold L_le_V
    exact DifferentiableAt.fun_sum fun d hd =>
      (differentiableAt_const _).mul (DifferentiableAt.const_cpow differentiableAt_id.neg
        (Or.inl (Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hd).1; omega))))
  have hζ'_diff : DifferentiableAt ℂ (deriv riemannZeta) w := by
    have hopen : IsOpen ({(1 : ℂ)}ᶜ) := isOpen_compl_singleton
    have hdiff_on : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
      fun ζ hζ' => (differentiableAt_riemannZeta hζ').differentiableWithinAt
    exact (hdiff_on.deriv hopen).differentiableAt (hopen.mem_nhds hw1)
  unfold L3meromorphic
  exact ((((differentiableAt_const 1).div hζ_diff hζ).sub hM).mul
    (((hζ'_diff.div hζ_diff hζ).neg).sub hLV)).mul hζ_diff

lemma differentiableAt_L3mellinIntegrandZ {N : ℕ} {z w : ℂ} (hz : z ≠ 0) (hw : 1 < w.re) :
    DifferentiableAt ℂ (fun u => L3mellinIntegrandZ N z u) w := by
  have hΓ : DifferentiableAt ℂ Complex.Gamma w :=
    Complex.differentiableAt_Gamma w fun n h => by
      have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz_diff : DifferentiableAt ℂ (fun ξ : ℂ => z ^ (-ξ)) w :=
    DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl hz)
  unfold L3mellinIntegrandZ
  exact (hΓ.mul (differentiableAt_L3meromorphic_of_one_lt hw)).mul hz_diff

lemma continuous_L3mellinIntegrandZ_line (N : ℕ) {ζ : ℂ} (hζ0 : ζ ≠ 0) :
    Continuous fun y : ℝ => L3mellinIntegrandZ N ζ (sevenLine y) :=
  continuous_line_of_diff (g := fun w => L3mellinIntegrandZ N ζ w) fun y =>
    differentiableAt_L3mellinIntegrandZ hζ0 (by rw [sevenLine_re]; norm_num)

/-- Holomorphic-in-`z` integrand on the line `Re w = 7/2`, with `z^{-w}` differentiated. -/
def sevenDeriv (N : ℕ) (ζ : ℂ) (y : ℝ) : ℂ :=
  Complex.Gamma (sevenLine y) * L3meromorphic N (sevenLine y) *
    ((-(sevenLine y)) * ζ ^ (-(sevenLine y) - 1))

lemma hasDerivAt_L3mellinIntegrandZ_line (N : ℕ) {ζ : ℂ} (hζ : 0 < ζ.re) (y : ℝ) :
    HasDerivAt (fun u : ℂ => L3mellinIntegrandZ N u (sevenLine y)) (sevenDeriv N ζ y) ζ := by
  unfold L3mellinIntegrandZ sevenDeriv
  have h := ((hasDerivAt_id ζ).cpow_const (c := -(sevenLine y)) (Or.inl hζ)).const_mul
    (Complex.Gamma (sevenLine y) * L3meromorphic N (sevenLine y))
  exact h.congr_deriv (by simp only [id]; ring)

lemma norm_L3mellinIntegrandZ_line_le {N : ℕ} {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) {ζ : ℂ}
    (hζ : c * ‖ζ‖ ≤ ζ.re) (hζ0 : ζ ≠ 0) {r0 : ℝ} (hr0 : 0 < r0) (hr : r0 ≤ ‖ζ‖) (y : ℝ) :
    ‖L3mellinIntegrandZ N ζ (sevenLine y)‖ ≤
      (∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) *
        (64000 * Real.sqrt (2 * Real.pi) * c ^ (-3 : ℝ) * r0 ^ (-(7 / 2 : ℝ))) *
        ((1 + |y|) * Real.exp (-(c / 2) * |y|)) := by
  have hG := norm_Gamma_mul_cpow_le_of_re_ge hc0 hc1 hζ hζ0
    (w := sevenLine y) (by rw [sevenLine_re]; norm_num) (by rw [sevenLine_re])
  rw [sevenLine_re, sevenLine_im] at hG
  have hpow : ‖ζ‖ ^ (-(7 / 2 : ℝ)) ≤ r0 ^ (-(7 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hr0 hr (by norm_num)
  have hB := norm_L3meromorphic_seven_halves_le N y
  have hB0 : 0 ≤ ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := tsum_nonneg fun n => by positivity
  have hE : 0 ≤ Real.exp (-(c / 2) * |y|) := (Real.exp_pos _).le
  have hKpos : 0 ≤ 64000 * Real.sqrt (2 * Real.pi) * c ^ (-3 : ℝ) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hc0.le _)
  have hr0p : 0 ≤ r0 ^ (-(7 / 2 : ℝ)) := Real.rpow_nonneg hr0.le _
  have heq : L3mellinIntegrandZ N ζ (sevenLine y) =
      L3meromorphic N (sevenLine y) * (Complex.Gamma (sevenLine y) * ζ ^ (-(sevenLine y))) := by
    unfold L3mellinIntegrandZ; ring
  have h1 : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
  have hstep : 64000 * Real.sqrt (2 * Real.pi) * c ^ (-3 : ℝ) * ‖ζ‖ ^ (-(7 / 2 : ℝ)) * Real.exp (-(c / 2) * |y|)
      ≤ 64000 * Real.sqrt (2 * Real.pi) * c ^ (-3 : ℝ) * r0 ^ (-(7 / 2 : ℝ)) *
        ((1 + |y|) * Real.exp (-(c / 2) * |y|)) := by
    have hKE : 0 ≤ (64000 * Real.sqrt (2 * Real.pi) * c ^ (-3 : ℝ)) * Real.exp (-(c / 2) * |y|) :=
      mul_nonneg hKpos hE
    calc 64000 * Real.sqrt (2 * Real.pi) * c ^ (-3 : ℝ) * ‖ζ‖ ^ (-(7 / 2 : ℝ)) * Real.exp (-(c / 2) * |y|)
        = ((64000 * Real.sqrt (2 * Real.pi) * c ^ (-3 : ℝ)) * Real.exp (-(c / 2) * |y|)) * ‖ζ‖ ^ (-(7 / 2 : ℝ)) := by ring
      _ ≤ ((64000 * Real.sqrt (2 * Real.pi) * c ^ (-3 : ℝ)) * Real.exp (-(c / 2) * |y|)) * r0 ^ (-(7 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow hKE
      _ ≤ ((64000 * Real.sqrt (2 * Real.pi) * c ^ (-3 : ℝ)) * Real.exp (-(c / 2) * |y|)) * r0 ^ (-(7 / 2 : ℝ)) * (1 + |y|) :=
          le_mul_of_one_le_right (mul_nonneg hKE hr0p) h1
      _ = 64000 * Real.sqrt (2 * Real.pi) * c ^ (-3 : ℝ) * r0 ^ (-(7 / 2 : ℝ)) *
        ((1 + |y|) * Real.exp (-(c / 2) * |y|)) := by ring
  rw [heq, norm_mul]
  calc ‖L3meromorphic N (sevenLine y)‖ * ‖Complex.Gamma (sevenLine y) * ζ ^ (-(sevenLine y))‖
      ≤ (∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) *
          (64000 * Real.sqrt (2 * Real.pi) * c ^ (-3 : ℝ) * r0 ^ (-(7 / 2 : ℝ)) *
            ((1 + |y|) * Real.exp (-(c / 2) * |y|))) :=
        mul_le_mul hB (hG.trans hstep) (norm_nonneg _) hB0
    _ = _ := by ring

lemma norm_sevenDeriv_le {N : ℕ} {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) {ζ : ℂ}
    (hζ : c * ‖ζ‖ ≤ ζ.re) (hζ0 : ζ ≠ 0) {r0 : ℝ} (hr0 : 0 < r0) (hr : r0 ≤ ‖ζ‖) (y : ℝ) :
    ‖sevenDeriv N ζ y‖ ≤
      (∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) * (7 / 2) * r0⁻¹ *
        (64000 * Real.sqrt (2 * Real.pi) * c ^ (-3 : ℝ) * r0 ^ (-(7 / 2 : ℝ))) *
        ((1 + |y|) * Real.exp (-(c / 2) * |y|)) := by
  have hG := norm_Gamma_mul_cpow_le_of_re_ge hc0 hc1 hζ hζ0
    (w := sevenLine y) (by rw [sevenLine_re]; norm_num) (by rw [sevenLine_re])
  rw [sevenLine_re, sevenLine_im] at hG
  have hpow : ‖ζ‖ ^ (-(7 / 2 : ℝ)) ≤ r0 ^ (-(7 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hr0 hr (by norm_num)
  have hB := norm_L3meromorphic_seven_halves_le N y
  have hB0 : 0 ≤ ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := tsum_nonneg fun n => by positivity
  have hE : 0 ≤ Real.exp (-(c / 2) * |y|) := (Real.exp_pos _).le
  have hKpos : 0 ≤ 64000 * Real.sqrt (2 * Real.pi) * c ^ (-3 : ℝ) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hc0.le _)
  have hr0p : 0 ≤ r0 ^ (-(7 / 2 : ℝ)) := Real.rpow_nonneg hr0.le _
  have hinv : ‖ζ‖⁻¹ ≤ r0⁻¹ := inv_anti₀ hr0 hr
  have hW : ‖-(sevenLine y)‖ ≤ 7 / 2 * (1 + |y|) := by
    rw [norm_neg]; exact norm_sevenLine_le y
  have hKE : 0 ≤ (64000 * Real.sqrt (2 * Real.pi) * c ^ (-3 : ℝ)) * Real.exp (-(c / 2) * |y|) :=
    mul_nonneg hKpos hE
  have hGb : ‖Complex.Gamma (sevenLine y) * ζ ^ (-(sevenLine y))‖ ≤
      64000 * Real.sqrt (2 * Real.pi) * c ^ (-3 : ℝ) * r0 ^ (-(7 / 2 : ℝ)) *
        Real.exp (-(c / 2) * |y|) := by
    calc ‖Complex.Gamma (sevenLine y) * ζ ^ (-(sevenLine y))‖
        ≤ 64000 * Real.sqrt (2 * Real.pi) * c ^ (-3 : ℝ) * ‖ζ‖ ^ (-(7 / 2 : ℝ)) *
            Real.exp (-(c / 2) * |y|) := hG
      _ ≤ 64000 * Real.sqrt (2 * Real.pi) * c ^ (-3 : ℝ) * r0 ^ (-(7 / 2 : ℝ)) *
            Real.exp (-(c / 2) * |y|) := by
          have := mul_le_mul_of_nonneg_left hpow hKE
          linarith [this]
  have hfac : sevenDeriv N ζ y =
      (L3meromorphic N (sevenLine y) * (-(sevenLine y)) * ζ⁻¹) *
        (Complex.Gamma (sevenLine y) * ζ ^ (-(sevenLine y))) := by
    unfold sevenDeriv
    rw [Complex.cpow_sub _ _ hζ0, Complex.cpow_one]
    ring
  rw [hfac, norm_mul, norm_mul, norm_mul, norm_inv]
  have s1 : ‖L3meromorphic N (sevenLine y)‖ * ‖-(sevenLine y)‖ ≤
      (∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) * (7 / 2 * (1 + |y|)) :=
    mul_le_mul hB hW (norm_nonneg _) hB0
  have s2 : ‖L3meromorphic N (sevenLine y)‖ * ‖-(sevenLine y)‖ * ‖ζ‖⁻¹ ≤
      (∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) * (7 / 2 * (1 + |y|)) * r0⁻¹ :=
    mul_le_mul s1 hinv (inv_nonneg.mpr (norm_nonneg _))
      (mul_nonneg hB0 (by positivity))
  have s3 := mul_le_mul s2 hGb (norm_nonneg _)
    (mul_nonneg (mul_nonneg hB0 (by positivity)) (inv_nonneg.mpr hr0.le))
  calc ‖L3meromorphic N (sevenLine y)‖ * ‖-(sevenLine y)‖ * ‖ζ‖⁻¹ *
        ‖Complex.Gamma (sevenLine y) * ζ ^ (-(sevenLine y))‖
      ≤ (∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) * (7 / 2 * (1 + |y|)) * r0⁻¹ *
          (64000 * Real.sqrt (2 * Real.pi) * c ^ (-3 : ℝ) * r0 ^ (-(7 / 2 : ℝ)) *
            Real.exp (-(c / 2) * |y|)) := s3
    _ = (∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) * (7 / 2) * r0⁻¹ *
        (64000 * Real.sqrt (2 * Real.pi) * c ^ (-3 : ℝ) * r0 ^ (-(7 / 2 : ℝ))) *
        ((1 + |y|) * Real.exp (-(c / 2) * |y|)) := by ring

lemma differentiableAt_sevenDeriv_g {N : ℕ} {z0 : ℂ} (hz0 : z0 ≠ 0) {w : ℂ} (hw : 1 < w.re) :
    DifferentiableAt ℂ
      (fun w : ℂ => Complex.Gamma w * L3meromorphic N w * ((-w) * z0 ^ (-w - 1))) w := by
  have hΓ : DifferentiableAt ℂ Complex.Gamma w :=
    Complex.differentiableAt_Gamma w fun n h => by
      have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz_diff : DifferentiableAt ℂ (fun ξ : ℂ => z0 ^ (-ξ - 1)) w :=
    DifferentiableAt.const_cpow ((differentiableAt_id.neg).sub_const 1) (Or.inl hz0)
  exact (hΓ.mul (differentiableAt_L3meromorphic_of_one_lt hw)).mul
    (differentiableAt_id.neg.mul hz_diff)

lemma differentiableAt_L3seven (N : ℕ) {z0 : ℂ} (hz0 : 0 < z0.re) :
    DifferentiableAt ℂ (fun z => ∫ y : ℝ, L3mellinIntegrandZ N z (sevenLine y)) z0 := by
  obtain ⟨c, ε, hc0, hc1, hε, _hεle, hsec⟩ := exists_sector_ball hz0
  have hnorm : 0 < ‖z0‖ := lt_of_lt_of_le hz0 (Complex.re_le_norm z0)
  have hr0 : 0 < ‖z0‖ / 2 := half_pos hnorm
  have hball : Metric.ball z0 ε ∈ 𝓝 z0 := Metric.ball_mem_nhds z0 hε
  have h_meas : ∀ᶠ ζ in 𝓝 z0,
      AEStronglyMeasurable (fun y : ℝ => L3mellinIntegrandZ N ζ (sevenLine y)) volume :=
    eventually_of_mem hball fun ζ hζ =>
      (continuous_L3mellinIntegrandZ_line N (ne_zero_of_re_pos (hsec ζ hζ).2.1)).aestronglyMeasurable
  have h_int : Integrable (fun y : ℝ => L3mellinIntegrandZ N z0 (sevenLine y)) volume := by
    refine Integrable.mono'
      ((integrable_one_add_abs_mul_exp_neg' (half_pos hc0)).const_mul
        ((∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) *
          (64000 * Real.sqrt (2 * Real.pi) * c ^ (-3 : ℝ) * (‖z0‖ / 2) ^ (-(7 / 2 : ℝ)))))
      (continuous_L3mellinIntegrandZ_line N (ne_zero_of_re_pos hz0)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    exact norm_L3mellinIntegrandZ_line_le hc0 hc1 (hsec z0 (Metric.mem_ball_self hε)).1
      (ne_zero_of_re_pos hz0) hr0 (by linarith) y
  have h_meas' : AEStronglyMeasurable (fun y : ℝ => sevenDeriv N z0 y) volume :=
    (continuous_line_of_diff (g := fun w : ℂ =>
        Complex.Gamma w * L3meromorphic N w * ((-w) * z0 ^ (-w - 1)))
      fun y => differentiableAt_sevenDeriv_g (ne_zero_of_re_pos hz0)
        (by rw [sevenLine_re]; norm_num)).aestronglyMeasurable
  have h_bd : ∀ᵐ y ∂(volume : Measure ℝ), ∀ ζ ∈ Metric.ball z0 ε,
      ‖sevenDeriv N ζ y‖ ≤ (∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) * (7 / 2) * (‖z0‖ / 2)⁻¹ *
        (64000 * Real.sqrt (2 * Real.pi) * c ^ (-3 : ℝ) * (‖z0‖ / 2) ^ (-(7 / 2 : ℝ))) *
        ((1 + |y|) * Real.exp (-(c / 2) * |y|)) := by
    refine Filter.Eventually.of_forall fun y ζ hζ => ?_
    obtain ⟨h1, h2, h3⟩ := hsec ζ hζ
    exact norm_sevenDeriv_le hc0 hc1 h1 (ne_zero_of_re_pos h2) hr0 h3 y
  have h_bdint : Integrable (fun y : ℝ =>
      (∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) * (7 / 2) * (‖z0‖ / 2)⁻¹ *
        (64000 * Real.sqrt (2 * Real.pi) * c ^ (-3 : ℝ) * (‖z0‖ / 2) ^ (-(7 / 2 : ℝ))) *
        ((1 + |y|) * Real.exp (-(c / 2) * |y|))) volume :=
    (integrable_one_add_abs_mul_exp_neg' (half_pos hc0)).const_mul _
  have h_diff : ∀ᵐ y ∂(volume : Measure ℝ), ∀ ζ ∈ Metric.ball z0 ε,
      HasDerivAt (fun u : ℂ => L3mellinIntegrandZ N u (sevenLine y)) (sevenDeriv N ζ y) ζ := by
    refine Filter.Eventually.of_forall fun y ζ hζ => ?_
    exact hasDerivAt_L3mellinIntegrandZ_line N (hsec ζ hζ).2.1 y
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun ζ y => L3mellinIntegrandZ N ζ (sevenLine y))
    (F' := fun ζ y => sevenDeriv N ζ y)
    (bound := fun y => (∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) * (7 / 2) * (‖z0‖ / 2)⁻¹ *
        (64000 * Real.sqrt (2 * Real.pi) * c ^ (-3 : ℝ) * (‖z0‖ / 2) ^ (-(7 / 2 : ℝ))) *
        ((1 + |y|) * Real.exp (-(c / 2) * |y|)))
    hball h_meas h_int h_meas' h_bd h_bdint h_diff
  exact hderiv.2.differentiableAt

lemma differentiableAt_L3zInf (N : ℕ) {z0 : ℂ} (hz0 : 0 < z0.re) :
    DifferentiableAt ℂ (L3zInf N) z0 := by
  have hδpos : 0 < z0.re / 2 := half_pos hz0
  have hU : IsOpen {z : ℂ | z0.re / 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hz0U : z0 ∈ {z : ℂ | z0.re / 2 < z.re} := by
    show z0.re / 2 < z0.re
    linarith
  have hdiff : ∀ n : ℕ, DifferentiableOn ℂ
      (fun w : ℂ => if 1 ≤ n then (vaughanLambda3 N n : ℂ) * Complex.exp (-(n : ℂ) * w) else 0)
      {z : ℂ | z0.re / 2 < z.re} := by
    intro n
    by_cases hn : 1 ≤ n
    · simp only [hn, if_true]
      exact (Differentiable.mul (differentiable_const _)
        ((differentiable_id.const_mul (-(n : ℂ))).cexp)).differentiableOn
    · simp only [hn, if_false]
      exact (differentiable_const _).differentiableOn
  have hsum := Complex.differentiableOn_tsum_of_summable_norm
    (F := fun (n : ℕ) (w : ℂ) =>
      if 1 ≤ n then (vaughanLambda3 N n : ℂ) * Complex.exp (-(n : ℂ) * w) else 0)
    (u := fun n : ℕ => (n : ℝ) ^ 2 * Real.exp (-(z0.re / 2) * n))
    (summable_pow_mul_exp_neg_nat_mul 2 hδpos) hdiff hU (fun n w hw => ?_)
  · exact hsum.differentiableAt (hU.mem_nhds hz0U)
  · have hw' : z0.re / 2 < w.re := hw
    by_cases hn : 1 ≤ n
    · simp only [hn, if_true]
      rw [norm_mul, Complex.norm_exp, Complex.norm_real]
      have hre : (-(n : ℂ) * w).re = -(n : ℝ) * w.re := by simp
      rw [hre]
      have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hexp : Real.exp (-(n : ℝ) * w.re) ≤ Real.exp (-(z0.re / 2) * n) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have habs : ‖vaughanLambda3 N n‖ ≤ (n : ℝ) ^ 2 := by
        rw [Real.norm_eq_abs]; exact abs_vaughanLambda3_le_sq N n
      exact mul_le_mul habs hexp (Real.exp_pos _).le (by positivity)
    · simp only [hn, if_false, norm_zero]
      positivity

/-- Identity on the positive real axis, from the real Mellin inversion. -/
lemma L3seven_ofReal (N : ℕ) {t : ℝ} (ht : 0 < t) :
    (fun z : ℂ => ∫ y : ℝ, L3mellinIntegrandZ N z (sevenLine y)) (t : ℂ) =
      2 * (Real.pi : ℂ) * L3tInf N t := by
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hinv : L3tInf N t = (2 * (Real.pi : ℂ))⁻¹ * ∫ y : ℝ, L3mellinIntegrand N t (sevenLine y) := by
    rw [← mellinInv_L3tInf_seven_halves N ht]
    unfold mellinInv
    simp only [smul_eq_mul, one_div, Complex.real_smul]
    congr 1
    · push_cast; ring
    · congr 1
      funext y
      unfold L3mellinIntegrand sevenLine
      push_cast
      ring_nf
  show ∫ y : ℝ, L3mellinIntegrandZ N (t : ℂ) (sevenLine y) = _
  rw [hinv, ← mul_assoc, mul_inv_cancel₀ h2pi, one_mul]
  rfl

/-- Identity theorem: the seven-halves Mellin integral equals `2πi`-free `2π · L3zInf` on `Re z > 0`. -/
theorem L3seven_eq_two_pi_L3zInf (N : ℕ) {z : ℂ} (hz : 0 < z.re) :
    (∫ y : ℝ, L3mellinIntegrandZ N z (sevenLine y)) = 2 * (Real.pi : ℂ) * L3zInf N z := by
  have hV_open : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hV_conn : IsPreconnected {w : ℂ | 0 < w.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hG1_diff : DifferentiableOn ℂ (fun w : ℂ => ∫ y : ℝ, L3mellinIntegrandZ N w (sevenLine y))
      {w : ℂ | 0 < w.re} :=
    fun w hw => (differentiableAt_L3seven N hw).differentiableWithinAt
  have hG2_diff : DifferentiableOn ℂ (fun w : ℂ => 2 * (Real.pi : ℂ) * L3zInf N w)
      {w : ℂ | 0 < w.re} :=
    fun w hw => ((differentiableAt_L3zInf N hw).const_mul _).differentiableWithinAt
  have h1V : (1 : ℂ) ∈ {w : ℂ | 0 < w.re} := by
    show (0 : ℝ) < (1 : ℂ).re
    simp
  have hfreq : ∃ᶠ w in nhdsWithin (1 : ℂ) {1}ᶜ,
      (∫ y : ℝ, L3mellinIntegrandZ N w (sevenLine y)) = 2 * (Real.pi : ℂ) * L3zInf N w := by
    rw [Filter.frequently_iff]
    intro S hS
    rw [mem_nhdsWithin] at hS
    obtain ⟨U, hU_open, h1U, hUS⟩ := hS
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open 1 h1U
    have hr_ne : ((1 + ε / 2 : ℝ) : ℂ) ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    have hr_ball : ((1 + ε / 2 : ℝ) : ℂ) ∈ Metric.ball (1 : ℂ) ε := by
      rw [Metric.mem_ball, Complex.dist_eq]
      have : ((1 + ε / 2 : ℝ) : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    refine ⟨((1 + ε / 2 : ℝ) : ℂ), hUS ⟨hball hr_ball, hr_ne⟩, ?_⟩
    have hr_pos : (0 : ℝ) < 1 + ε / 2 := by linarith
    rw [L3zInf_ofReal]
    exact L3seven_ofReal N hr_pos
  have hEq := (hG1_diff.analyticOnNhd hV_open).eqOn_of_preconnected_of_frequently_eq
    (hG2_diff.analyticOnNhd hV_open) hV_conn h1V hfreq
  exact hEq hz

end

end SevenLineHolo

end Goldbach
