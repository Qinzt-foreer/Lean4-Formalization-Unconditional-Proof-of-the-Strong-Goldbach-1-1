import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Truncated Perron contour machinery (paper Appendix B)

This module independently constructs the truncated Perron formula building blocks used in
Theorem 18.5 / Theorem 19.5 of the paper, following Appendix B.1 (standard Perron) and
B.3 (truncated Perron with explicit error).

The first milestone is the core residue fact: the Perron kernel `y^s / s` has a simple pole
at `s = 0` with residue `y^0 = 1`, so its circle integral equals `2πi`.
-/

open Complex MeasureTheory intervalIntegral Filter Set
open scoped Real NNReal ENNReal Topology Interval

noncomputable section

/-- The Perron numerator `y^s = exp (s · log y)` for `y > 0`, an entire function of `s`. -/
def perronNum (y : ℝ) (s : ℂ) : ℂ := Complex.exp (s * (Real.log y : ℂ))

@[simp] lemma perronNum_zero (y : ℝ) : perronNum y 0 = 1 := by
  simp [perronNum]

lemma continuous_perronNum (y : ℝ) : Continuous (perronNum y) := by
  unfold perronNum
  fun_prop

lemma differentiable_perronNum (y : ℝ) : Differentiable ℂ (perronNum y) := by
  unfold perronNum
  fun_prop

lemma differentiableAt_perronNum (y : ℝ) (s : ℂ) : DifferentiableAt ℂ (perronNum y) s :=
  (differentiable_perronNum y) s

/-- For `y > 0`, `perronNum y s` agrees with the complex power `(y : ℂ) ^ s`. -/
lemma perronNum_eq_cpow (y : ℝ) (hy : 0 < y) (s : ℂ) :
    perronNum y s = (y : ℂ) ^ s := by
  rw [perronNum, Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne')]
  congr 1
  rw [Complex.ofReal_log hy.le, mul_comm]

/-- **Residue of the Perron kernel at `s = 0` is `1`** (paper Appendix B.1):
for any `y` and `R > 0`, `∮_{C(0,R)} y^s / s ds = 2πi`. The numerator `y^s` is entire with
value `1` at `0`, so the simple-pole Cauchy formula gives residue `1`. -/
theorem perronKernel_residue (y : ℝ) (R : ℝ) (hR : 0 < R) :
    (∮ s in C(0, R), perronNum y s / s) = (2 * π * I : ℂ) := by
  have h := Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable
    (f := perronNum y) (c := 0) (R := R) (s := ∅) hR Set.countable_empty
    (continuous_perronNum y).continuousOn (fun z _ => differentiableAt_perronNum y z)
  rw [perronNum_zero, smul_eq_mul, mul_one] at h
  have hcong : (∮ s in C(0, R), perronNum y s / s) =
      ∮ z in C(0, R), (z - 0)⁻¹ • perronNum y z := by
    apply circleIntegral.integral_congr hR.le
    intro z _
    simp only [div_eq_mul_inv, sub_zero, smul_eq_mul]
    ring
  rw [hcong, h]

/-- The Perron kernel `y^s / s`, holomorphic away from the simple pole at `s = 0`. -/
def perronKernel (y : ℝ) (s : ℂ) : ℂ := perronNum y s / s

lemma differentiableAt_perronKernel (y : ℝ) {s : ℂ} (hs : s ≠ 0) :
    DifferentiableAt ℂ (perronKernel y) s :=
  (differentiableAt_perronNum y s).div (by fun_prop) hs

lemma differentiableOn_perronKernel (y : ℝ) {s : Set ℂ} (hs : (0 : ℂ) ∉ s) :
    DifferentiableOn ℂ (perronKernel y) s :=
  fun _x hx =>
    (differentiableAt_perronKernel y (ne_of_mem_of_not_mem hx hs)).differentiableWithinAt

/-- Vertical contour integral of the Perron kernel at real part `c`, height `T`:
`I • ∫_{-T}^{T} y^{c+it}/(c+it) dt`, i.e. `∫_{c-iT}^{c+iT} y^s/s ds`. -/
def perronVert (y : ℝ) (c T : ℝ) : ℂ :=
  I • ∫ t : ℝ in (-T)..T, perronKernel y (c + t * I)

/-- Horizontal contour integral of the Perron kernel at height `h`, from real part `a` to `b`. -/
def perronHoriz (y : ℝ) (h a b : ℝ) : ℂ :=
  ∫ x : ℝ in a..b, perronKernel y (x + h * I)

/-- **Pole-free contour shift** (rectangle Cauchy-Goursat): when the closed rectangle
`[a,b] × [-T,T]` avoids the pole `0` (here `0 < a ≤ b`), the difference of the two vertical
contour integrals equals the difference of the two horizontal ones. This is the contour-shift
identity of Appendix B used to move the Perron line of integration. -/
theorem perronKernel_shift (y : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (T : ℝ) :
    perronVert y b T - perronVert y a T = perronHoriz y T a b - perronHoriz y (-T) a b := by
  have h0 : (0 : ℂ) ∉ ([[a, b]] ×ℂ [[-T, T]]) := by
    intro h
    have h1 : (0 : ℝ) ∈ uIcc a b := by simpa using h.1
    rw [uIcc_of_le hab] at h1
    exact absurd h1.1 (not_le.mpr ha)
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (perronKernel y)
    (a - T * I) (b + T * I) (differentiableOn_perronKernel y (by simpa using h0))
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re,
    Complex.neg_im, mul_zero, mul_one, sub_zero, zero_sub, add_zero, zero_add, smul_eq_mul] at h
  simp only [perronVert, perronHoriz, smul_eq_mul]
  linear_combination h

/-- Pointwise norm of the Perron kernel on a horizontal line `Im s = T` (`T ≠ 0`):
`‖y^{x+iT}/(x+iT)‖ = y^x / ‖x+iT‖ ≤ y^x / |T|`, since `‖x+iT‖ ≥ |T|`. -/
lemma perronKernel_horiz_norm_le (y : ℝ) {T : ℝ} (hT : T ≠ 0) (x : ℝ) :
    ‖perronKernel y (x + T * I)‖ ≤ Real.exp (x * Real.log y) / |T| := by
  have hnorm : ‖perronKernel y (x + T * I)‖ =
      Real.exp (x * Real.log y) / ‖(x : ℂ) + T * I‖ := by
    simp only [perronKernel, perronNum, norm_div, Complex.norm_exp]
    congr 1
    simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero]
  have him : |T| ≤ ‖(x : ℂ) + T * I‖ := by
    have := Complex.abs_im_le_norm ((x : ℂ) + T * I)
    simpa using this
  rw [hnorm]
  exact div_le_div_of_nonneg_left (Real.exp_nonneg _) (abs_pos.mpr hT) him

/-- **Horizontal segment bound** (paper Appendix B.3 truncation error): for `T ≠ 0` and `a ≤ b`,
`‖∫_a^b y^{x+iT}/(x+iT) dx‖ ≤ (∫_a^b y^x dx) / |T|`. This is the engine of the
`O(y^c / (T |log y|))` truncation error after evaluating `∫_a^b y^x dx = (y^b - y^a)/log y`. -/
theorem perronHoriz_norm_le (y : ℝ) {T : ℝ} (hT : T ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    ‖perronHoriz y T a b‖ ≤ (∫ x : ℝ in a..b, Real.exp (x * Real.log y)) / |T| := by
  have hg : IntervalIntegrable (fun x : ℝ => Real.exp (x * Real.log y) / |T|) volume a b :=
    (by fun_prop : Continuous (fun x : ℝ => Real.exp (x * Real.log y) / |T|)).intervalIntegrable a b
  simp only [perronHoriz]
  calc ‖∫ x : ℝ in a..b, perronKernel y (x + T * I)‖
      ≤ ∫ x : ℝ in a..b, Real.exp (x * Real.log y) / |T| :=
        intervalIntegral.norm_integral_le_of_norm_le hab
          (Eventually.of_forall (fun x _ => perronKernel_horiz_norm_le y hT x)) hg
    _ = (∫ x : ℝ in a..b, Real.exp (x * Real.log y)) / |T| :=
        intervalIntegral.integral_div _ _

/-- Real exponential interval integral: `∫_a^b exp(x·c) dx = (exp(b·c) - exp(a·c))/c` for `c ≠ 0`. -/
theorem integral_exp_mul_real {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ x : ℝ in a..b, Real.exp (x * c) = (Real.exp (b * c) - Real.exp (a * c)) / c := by
  have h := intervalIntegral.mul_integral_comp_mul_left (f := Real.exp) (c := c) (a := a) (b := b)
  rw [_root_.integral_exp] at h
  have hcomm : (∫ x : ℝ in a..b, Real.exp (x * c)) = ∫ x : ℝ in a..b, Real.exp (c * x) :=
    intervalIntegral.integral_congr (fun x _ => by rw [mul_comm])
  rw [hcomm]
  have hI : ∫ x : ℝ in a..b, Real.exp (c * x) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
    rw [← h]
    field_simp
  rw [hI, mul_comm c b, mul_comm c a]

/-- **Explicit horizontal bound** (B.3): for `y > 0`, `y ≠ 1`, `T ≠ 0`, `a ≤ b`,
`‖∫_a^b y^{x+iT}/(x+iT) dx‖ ≤ (y^b - y^a)/(log y · |T|)` (written with `exp`). -/
theorem perronHoriz_norm_le_explicit (y : ℝ) (hy0 : 0 < y) (hy1 : y ≠ 1) {T : ℝ} (hT : T ≠ 0)
    {a b : ℝ} (hab : a ≤ b) :
    ‖perronHoriz y T a b‖ ≤
      (Real.exp (b * Real.log y) - Real.exp (a * Real.log y)) / Real.log y / |T| := by
  have hlog : Real.log y ≠ 0 := by
    intro h
    apply hy1
    rw [← Real.exp_log hy0, h, Real.exp_zero]
  calc ‖perronHoriz y T a b‖
      ≤ (∫ x : ℝ in a..b, Real.exp (x * Real.log y)) / |T| := perronHoriz_norm_le y hT hab
    _ = (Real.exp (b * Real.log y) - Real.exp (a * Real.log y)) / Real.log y / |T| := by
        rw [integral_exp_mul_real hlog a b]

/-- The CCW boundary integral of `f` over the rectangle `[a,b] × [-T,T]`, expressed as four real
interval integrals (bottom − top + right − left), matching mathlib's rectangle Cauchy-Goursat. -/
def rectBoundary (f : ℂ → ℂ) (a b T : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f (x + (-T) * I)) - (∫ x : ℝ in a..b, f (x + T * I)) +
    I • (∫ t : ℝ in (-T)..T, f (b + t * I)) - I • (∫ t : ℝ in (-T)..T, f (a + t * I))

/-- Rectangle Cauchy-Goursat with a countable exceptional set: if `f` is continuous on the closed
rectangle and complex differentiable off a countable set in the open rectangle, its boundary
integral vanishes. -/
theorem rectBoundary_eq_zero_off_countable (f : ℂ → ℂ) (a b T : ℝ) (s : Set ℂ) (hs : s.Countable)
    (Hc : ContinuousOn f ([[a, b]] ×ℂ [[-T, T]]))
    (Hd : ∀ x ∈ Ioo (min a b) (max a b) ×ℂ Ioo (min (-T) T) (max (-T) T) \ s,
      DifferentiableAt ℂ f x) :
    rectBoundary f a b T = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    f (a - T * I) (b + T * I) s hs (by simpa using Hc) (by simpa using Hd)
  simp only [rectBoundary, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_neg, mul_zero, mul_one,
    sub_zero, zero_sub, add_zero, zero_add, smul_eq_mul] at h ⊢
  linear_combination h

/-- The difference quotient `dslope (y^·) 0 s = (y^s - 1)/s` has a removable singularity at `0`,
so it is continuous on the whole closed rectangle and holomorphic off `{0}`; its boundary
integral vanishes. This isolates the entire holomorphic part of the Perron kernel. -/
theorem rectBoundary_dslope_perronNum_zero (y : ℝ) {a b T : ℝ}
    (ha : a < 0) (hb : 0 < b) (hT : 0 < T) :
    rectBoundary (dslope (perronNum y) 0) a b T = 0 := by
  have hab : a ≤ b := le_of_lt (ha.trans hb)
  have hT' : -T ≤ T := by linarith
  have hnhds : ([[a, b]] ×ℂ [[-T, T]] : Set ℂ) ∈ 𝓝 (0 : ℂ) := by
    rw [uIcc_of_le hab, uIcc_of_le hT']
    refine mem_nhds_iff.mpr ⟨Ioo a b ×ℂ Ioo (-T) T, ?_, isOpen_Ioo.reProdIm isOpen_Ioo, ?_⟩
    · intro z hz
      exact ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
    · constructor <;> simp [ha, hb, hT]
  apply rectBoundary_eq_zero_off_countable _ a b T {0} (countable_singleton 0)
  · rw [continuousOn_dslope hnhds]
    exact ⟨(continuous_perronNum y).continuousOn, differentiableAt_perronNum y 0⟩
  · intro x hx
    have hx0 : x ≠ 0 := fun h => hx.2 (Set.mem_singleton_iff.mpr h)
    rw [differentiableAt_dslope_of_ne hx0]
    exact differentiableAt_perronNum y x

/-- Pointwise decomposition away from the pole: `y^s/s = (y^s - 1)/s + 1/s`, where the first
term is the (holomorphic) difference quotient `dslope (y^·) 0 s`. -/
lemma perronKernel_eq_dslope_add_inv (y : ℝ) {s : ℂ} (hs : s ≠ 0) :
    perronKernel y s = dslope (perronNum y) 0 s + 1 / s := by
  have hd : dslope (perronNum y) 0 s = (perronNum y s - 1) / s := by
    rw [dslope_of_ne _ hs, slope, perronNum_zero, sub_zero, smul_eq_mul, vsub_eq_sub,
      div_eq_mul_inv, mul_comm]
  rw [hd, perronKernel, ← add_div, sub_add_cancel]

/-- `rectBoundary` depends only on the values of `f` on the four edges. -/
theorem rectBoundary_congr (f g : ℂ → ℂ) (a b T : ℝ)
    (hbot : ∀ x ∈ uIcc a b, f (x + (-T) * I) = g (x + (-T) * I))
    (htop : ∀ x ∈ uIcc a b, f (x + T * I) = g (x + T * I))
    (hright : ∀ t ∈ uIcc (-T) T, f (b + t * I) = g (b + t * I))
    (hleft : ∀ t ∈ uIcc (-T) T, f (a + t * I) = g (a + t * I)) :
    rectBoundary f a b T = rectBoundary g a b T := by
  simp only [rectBoundary]
  rw [intervalIntegral.integral_congr hbot, intervalIntegral.integral_congr htop,
    intervalIntegral.integral_congr hright, intervalIntegral.integral_congr hleft]

/-- `rectBoundary` is additive (given edge integrability). -/
theorem rectBoundary_add (f g : ℂ → ℂ) (a b T : ℝ)
    (hfb : IntervalIntegrable (fun x : ℝ => f (x + (-T) * I)) volume a b)
    (hft : IntervalIntegrable (fun x : ℝ => f (x + T * I)) volume a b)
    (hfr : IntervalIntegrable (fun t : ℝ => f (b + t * I)) volume (-T) T)
    (hfl : IntervalIntegrable (fun t : ℝ => f (a + t * I)) volume (-T) T)
    (hgb : IntervalIntegrable (fun x : ℝ => g (x + (-T) * I)) volume a b)
    (hgt : IntervalIntegrable (fun x : ℝ => g (x + T * I)) volume a b)
    (hgr : IntervalIntegrable (fun t : ℝ => g (b + t * I)) volume (-T) T)
    (hgl : IntervalIntegrable (fun t : ℝ => g (a + t * I)) volume (-T) T) :
    rectBoundary (f + g) a b T = rectBoundary f a b T + rectBoundary g a b T := by
  simp only [rectBoundary, Pi.add_apply, smul_eq_mul]
  rw [intervalIntegral.integral_add hfb hgb, intervalIntegral.integral_add hft hgt,
    intervalIntegral.integral_add hfr hgr, intervalIntegral.integral_add hfl hgl]
  ring

/-- `rectBoundary` is subtractive (given edge integrability). -/
theorem rectBoundary_sub (f g : ℂ → ℂ) (a b T : ℝ)
    (hfb : IntervalIntegrable (fun x : ℝ => f (x + (-T) * I)) volume a b)
    (hft : IntervalIntegrable (fun x : ℝ => f (x + T * I)) volume a b)
    (hfr : IntervalIntegrable (fun t : ℝ => f (b + t * I)) volume (-T) T)
    (hfl : IntervalIntegrable (fun t : ℝ => f (a + t * I)) volume (-T) T)
    (hgb : IntervalIntegrable (fun x : ℝ => g (x + (-T) * I)) volume a b)
    (hgt : IntervalIntegrable (fun x : ℝ => g (x + T * I)) volume a b)
    (hgr : IntervalIntegrable (fun t : ℝ => g (b + t * I)) volume (-T) T)
    (hgl : IntervalIntegrable (fun t : ℝ => g (a + t * I)) volume (-T) T) :
    rectBoundary (f - g) a b T = rectBoundary f a b T - rectBoundary g a b T := by
  simp only [rectBoundary, Pi.sub_apply, smul_eq_mul]
  rw [intervalIntegral.integral_sub hfb hgb, intervalIntegral.integral_sub hft hgt,
    intervalIntegral.integral_sub hfr hgr, intervalIntegral.integral_sub hfl hgl]
  ring

/-- **Finite-sum linearity of the rectangle boundary integral**: the boundary integral of a finite
sum of functions equals the sum of their boundary integrals, provided each summand is integrable on
all four edges. This is the assembly tool for multi-pole residue summation. -/
theorem rectBoundary_finset_sum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ) (a b T : ℝ)
    (hb : ∀ i ∈ S, IntervalIntegrable (fun x : ℝ => f i (x + (-T) * I)) volume a b)
    (ht : ∀ i ∈ S, IntervalIntegrable (fun x : ℝ => f i (x + T * I)) volume a b)
    (hr : ∀ i ∈ S, IntervalIntegrable (fun t : ℝ => f i (b + t * I)) volume (-T) T)
    (hl : ∀ i ∈ S, IntervalIntegrable (fun t : ℝ => f i (a + t * I)) volume (-T) T) :
    rectBoundary (fun s => ∑ i ∈ S, f i s) a b T = ∑ i ∈ S, rectBoundary (f i) a b T := by
  simp only [rectBoundary, smul_eq_mul]
  rw [intervalIntegral.integral_finsetSum (fun i hi => hb i hi),
    intervalIntegral.integral_finsetSum (fun i hi => ht i hi),
    intervalIntegral.integral_finsetSum (fun i hi => hr i hi),
    intervalIntegral.integral_finsetSum (fun i hi => hl i hi),
    Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

/-- **Residue-pickup reduction**: on a rectangle `[a,b] × [-T,T]` straddling the pole (`a < 0 < b`,
`T > 0`), the boundary integral of the Perron kernel equals that of the pure pole `1/s`. The entire
holomorphic part `(y^s - 1)/s` contributes nothing (its boundary integral vanishes). -/
theorem rectBoundary_perronKernel_eq_inv (y : ℝ) {a b T : ℝ}
    (ha : a < 0) (hb : 0 < b) (hT : 0 < T) :
    rectBoundary (perronKernel y) a b T = rectBoundary (fun s => 1 / s) a b T := by
  have hne_bot : ∀ x : ℝ, (x : ℂ) + (-T) * I ≠ 0 := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_top : ∀ x : ℝ, (x : ℂ) + T * I ≠ 0 := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_right : ∀ t : ℝ, (b : ℂ) + t * I ≠ 0 := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hne_left : ∀ t : ℝ, (a : ℂ) + t * I ≠ 0 := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hds : Continuous (dslope (perronNum y) 0) := by
    rw [← continuousOn_univ, continuousOn_dslope (by simp)]
    exact ⟨(continuous_perronNum y).continuousOn, differentiableAt_perronNum y 0⟩
  have hcong : rectBoundary (perronKernel y) a b T =
      rectBoundary (fun s => dslope (perronNum y) 0 s + 1 / s) a b T := by
    apply rectBoundary_congr
    · intro x _; exact perronKernel_eq_dslope_add_inv y (hne_bot x)
    · intro x _; exact perronKernel_eq_dslope_add_inv y (hne_top x)
    · intro t _; exact perronKernel_eq_dslope_add_inv y (hne_right t)
    · intro t _; exact perronKernel_eq_dslope_add_inv y (hne_left t)
  rw [hcong, show (fun s => dslope (perronNum y) 0 s + 1 / s) =
      (dslope (perronNum y) 0 + fun s => 1 / s) from rfl]
  rw [rectBoundary_add (dslope (perronNum y) 0) (fun s => 1 / s) a b T
    ((hds.comp (by fun_prop)).intervalIntegrable a b)
    ((hds.comp (by fun_prop)).intervalIntegrable a b)
    ((hds.comp (by fun_prop)).intervalIntegrable (-T) T)
    ((hds.comp (by fun_prop)).intervalIntegrable (-T) T)
    ((continuous_const.div (by fun_prop) hne_bot).intervalIntegrable a b)
    ((continuous_const.div (by fun_prop) hne_top).intervalIntegrable a b)
    ((continuous_const.div (by fun_prop) hne_right).intervalIntegrable (-T) T)
    ((continuous_const.div (by fun_prop) hne_left).intervalIntegrable (-T) T),
    rectBoundary_dslope_perronNum_zero y ha hb hT, zero_add]

/-- The odd integrand `t/(c²+t²)` integrates to zero over the symmetric interval `[-T,T]`. -/
lemma integral_div_sq_add_sq_odd (c : ℝ) (hc : c ≠ 0) (T : ℝ) :
    ∫ t : ℝ in (-T)..T, t / (c ^ 2 + t ^ 2) = 0 := by
  have hf : ∀ x : ℝ, (-x) / (c ^ 2 + (-x) ^ 2) = -(x / (c ^ 2 + x ^ 2)) := fun x => by ring
  have h1 : ∫ x : ℝ in (-T)..T, x / (c ^ 2 + x ^ 2) =
      ∫ x : ℝ in (-T)..T, (-x) / (c ^ 2 + (-x) ^ 2) := by
    have := intervalIntegral.integral_comp_neg (f := fun t : ℝ => t / (c ^ 2 + t ^ 2))
      (a := -T) (b := T)
    simpa using this.symm
  have h2 : ∫ x : ℝ in (-T)..T, (-x) / (c ^ 2 + (-x) ^ 2) =
      -∫ x : ℝ in (-T)..T, x / (c ^ 2 + x ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x _
    exact hf x
  linarith

/-- Vertical edge integral of the pure pole: for `c ≠ 0`,
`∫_{-T}^{T} 1/(c+it) dt = 2·arctan(T/c)` (a real number). The imaginary part vanishes by oddness. -/
theorem integral_one_div_add_mul_I_symm (c : ℝ) (hc : c ≠ 0) (T : ℝ) :
    ∫ t : ℝ in (-T)..T, (1 : ℂ) / ((c : ℂ) + (t : ℂ) * I) = (2 * Real.arctan (T / c) : ℂ) := by
  have hDpos : ∀ t : ℝ, (0 : ℝ) < c ^ 2 + t ^ 2 :=
    fun t => by nlinarith [sq_pos_of_ne_zero hc, sq_nonneg t]
  have hDne : ∀ t : ℝ, (c ^ 2 + t ^ 2 : ℝ) ≠ 0 := fun t => (hDpos t).ne'
  have hcD : Continuous (fun t : ℝ => c / (c ^ 2 + t ^ 2)) :=
    continuous_const.div (by fun_prop) hDne
  have htD : Continuous (fun t : ℝ => t / (c ^ 2 + t ^ 2)) :=
    continuous_id.div (by fun_prop) hDne
  have halg : ∀ t : ℝ, (1 : ℂ) / ((c : ℂ) + (t : ℂ) * I) =
      ((c / (c ^ 2 + t ^ 2) : ℝ) : ℂ) - I * ((t / (c ^ 2 + t ^ 2) : ℝ) : ℂ) := by
    intro t
    have hne : (c : ℂ) + (t : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; exact hc this
    have hden : (c : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by
      have : (c : ℂ) ^ 2 + (t : ℂ) ^ 2 = ((c ^ 2 + t ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this]; exact_mod_cast hDne t
    have hprod : ((c : ℂ) - (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I) = (c : ℂ) ^ 2 + (t : ℂ) ^ 2 := by
      ring_nf; simp only [pow_two, Complex.I_mul_I]; ring
    have h1 : (1 : ℂ) / ((c : ℂ) + (t : ℂ) * I) =
        ((c : ℂ) - (t : ℂ) * I) / ((c : ℂ) ^ 2 + (t : ℂ) ^ 2) := by
      rw [div_eq_div_iff hne hden, one_mul, ← hprod]
    rw [h1]
    push_cast
    ring
  have hodd := integral_div_sq_add_sq_odd c hc T
  have hreal : ∫ t : ℝ in (-T)..T, c / (c ^ 2 + t ^ 2) = 2 * Real.arctan (T / c) := by
    rw [integral_div_sq_add_sq, show (-T) / c = -(T / c) by ring, Real.arctan_neg]
    ring
  have hsplit : ∫ t : ℝ in (-T)..T, (1 : ℂ) / ((c : ℂ) + (t : ℂ) * I) =
      (((∫ t : ℝ in (-T)..T, c / (c ^ 2 + t ^ 2)) : ℝ) : ℂ)
        - I * (((∫ t : ℝ in (-T)..T, t / (c ^ 2 + t ^ 2)) : ℝ) : ℂ) := by
    have hcong : ∫ t : ℝ in (-T)..T, (1 : ℂ) / ((c : ℂ) + (t : ℂ) * I) =
        ∫ t : ℝ in (-T)..T, (((c / (c ^ 2 + t ^ 2) : ℝ) : ℂ)
          - I * ((t / (c ^ 2 + t ^ 2) : ℝ) : ℂ)) := by
      apply intervalIntegral.integral_congr; intro t _; exact halg t
    rw [hcong, intervalIntegral.integral_sub
      (f := fun t : ℝ => ((c / (c ^ 2 + t ^ 2) : ℝ) : ℂ))
      (g := fun t : ℝ => I * ((t / (c ^ 2 + t ^ 2) : ℝ) : ℂ))
      ((Complex.continuous_ofReal.comp hcD).intervalIntegrable _ _)
      ((continuous_const.mul (Complex.continuous_ofReal.comp htD)).intervalIntegrable _ _),
      intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal]
  rw [hsplit, hreal, hodd]
  push_cast
  ring

/-- Horizontal pair of the pure pole: for `T ≠ 0`,
`∫_a^b 1/(x-iT) dx - ∫_a^b 1/(x+iT) dx = 2·(arctan(b/T) - arctan(a/T))·i`,
since `1/(x-iT) - 1/(x+iT) = 2iT/(x²+T²)`. -/
theorem integral_one_div_sub_add_mul_I_pair (T : ℝ) (hT : T ≠ 0) (a b : ℝ) :
    (∫ x : ℝ in a..b, (1 : ℂ) / ((x : ℂ) - (T : ℂ) * I))
      - (∫ x : ℝ in a..b, (1 : ℂ) / ((x : ℂ) + (T : ℂ) * I))
      = (2 * (Real.arctan (b / T) - Real.arctan (a / T)) : ℝ) * I := by
  have hne1 : ∀ x : ℝ, (x : ℂ) - (T : ℂ) * I ≠ 0 := by
    intro x h; have := congrArg Complex.im h; simp at this; exact hT (by linarith)
  have hne2 : ∀ x : ℝ, (x : ℂ) + (T : ℂ) * I ≠ 0 := by
    intro x h; have := congrArg Complex.im h; simp at this; exact hT (by linarith)
  have hDpos : ∀ x : ℝ, (0 : ℝ) < x ^ 2 + T ^ 2 :=
    fun x => by nlinarith [sq_pos_of_ne_zero hT, sq_nonneg x]
  have hf1 : IntervalIntegrable (fun x : ℝ => (1 : ℂ) / ((x : ℂ) - (T : ℂ) * I)) volume a b :=
    (continuous_const.div (by fun_prop) hne1).intervalIntegrable a b
  have hf2 : IntervalIntegrable (fun x : ℝ => (1 : ℂ) / ((x : ℂ) + (T : ℂ) * I)) volume a b :=
    (continuous_const.div (by fun_prop) hne2).intervalIntegrable a b
  have halg : ∀ x : ℝ, (1 : ℂ) / ((x : ℂ) - (T : ℂ) * I) - (1 : ℂ) / ((x : ℂ) + (T : ℂ) * I)
      = ((2 * T / (x ^ 2 + T ^ 2) : ℝ) : ℂ) * I := by
    intro x
    have hD : (x : ℂ) ^ 2 + (T : ℂ) ^ 2 ≠ 0 := by
      have : (x : ℂ) ^ 2 + (T : ℂ) ^ 2 = ((x ^ 2 + T ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this]; exact_mod_cast (hDpos x).ne'
    have hprod : ((x : ℂ) - (T : ℂ) * I) * ((x : ℂ) + (T : ℂ) * I) = (x : ℂ) ^ 2 + (T : ℂ) ^ 2 := by
      ring_nf; simp only [pow_two, Complex.I_mul_I]; ring
    have h1 : (1 : ℂ) / ((x : ℂ) - (T : ℂ) * I) - (1 : ℂ) / ((x : ℂ) + (T : ℂ) * I)
        = (2 * (T : ℂ) * I) / ((x : ℂ) ^ 2 + (T : ℂ) ^ 2) := by
      rw [div_sub_div _ _ (hne1 x) (hne2 x), ← hprod]; ring
    rw [h1]; push_cast; ring
  have hreal : ∫ x : ℝ in a..b, 2 * T / (x ^ 2 + T ^ 2)
      = 2 * (Real.arctan (b / T) - Real.arctan (a / T)) := by
    have hcong : ∫ x : ℝ in a..b, 2 * T / (x ^ 2 + T ^ 2)
        = ∫ x : ℝ in a..b, 2 * T * (T ^ 2 + x ^ 2)⁻¹ := by
      apply intervalIntegral.integral_congr; intro x _
      show 2 * T / (x ^ 2 + T ^ 2) = 2 * T * (T ^ 2 + x ^ 2)⁻¹
      rw [add_comm (x ^ 2) (T ^ 2)]; ring
    rw [hcong, intervalIntegral.integral_const_mul, integral_inv_sq_add_sq hT]
    field_simp
  calc (∫ x : ℝ in a..b, (1 : ℂ) / ((x : ℂ) - (T : ℂ) * I))
        - (∫ x : ℝ in a..b, (1 : ℂ) / ((x : ℂ) + (T : ℂ) * I))
      = ∫ x : ℝ in a..b, ((1 : ℂ) / ((x : ℂ) - (T : ℂ) * I)
          - (1 : ℂ) / ((x : ℂ) + (T : ℂ) * I)) := (intervalIntegral.integral_sub hf1 hf2).symm
    _ = ∫ x : ℝ in a..b, ((2 * T / (x ^ 2 + T ^ 2) : ℝ) : ℂ) * I := by
        apply intervalIntegral.integral_congr; intro x _; exact halg x
    _ = (∫ x : ℝ in a..b, ((2 * T / (x ^ 2 + T ^ 2) : ℝ) : ℂ)) * I :=
        intervalIntegral.integral_mul_const _ _
    _ = (((∫ x : ℝ in a..b, 2 * T / (x ^ 2 + T ^ 2)) : ℝ) : ℂ) * I := by
        rw [intervalIntegral.integral_ofReal]
    _ = (2 * (Real.arctan (b / T) - Real.arctan (a / T)) : ℝ) * I := by rw [hreal]

/-- **Canonical winding integral = 2πi** (paper Appendix B.1 residue): on a rectangle straddling
the pole (`a < 0 < b`, `T > 0`), the CCW boundary integral of the pure pole `1/s` equals `2πi`.
The horizontal pair gives `2(arctan(b/T)-arctan(a/T))·i`, the vertical pair gives
`2(arctan(T/b)-arctan(T/a))·i`, and `arctan u + arctan u⁻¹ = ±π/2` sums them to `2πi`. -/
theorem rectBoundary_inv_eq_two_pi_I {a b T : ℝ} (ha : a < 0) (hb : 0 < b) (hT : 0 < T) :
    rectBoundary (fun s => 1 / s) a b T = (2 * π * I : ℂ) := by
  have hTne : T ≠ 0 := hT.ne'
  have hpair := integral_one_div_sub_add_mul_I_pair T hTne a b
  have hright := integral_one_div_add_mul_I_symm b hb.ne' T
  have hleft := integral_one_div_add_mul_I_symm a ha.ne T
  have hbT : 0 < b / T := div_pos hb hT
  have haT : a / T < 0 := div_neg_of_neg_of_pos ha hT
  have hinvb : Real.arctan (T / b) = π / 2 - Real.arctan (b / T) := by
    rw [show T / b = (b / T)⁻¹ by rw [inv_div], Real.arctan_inv_of_pos hbT]
  have hinva : Real.arctan (T / a) = -(π / 2) - Real.arctan (a / T) := by
    rw [show T / a = (a / T)⁻¹ by rw [inv_div], Real.arctan_inv_of_neg haT]
  have hbot : (∫ x : ℝ in a..b, (1 : ℂ) / ((x : ℂ) + (-(T : ℂ)) * I))
      = ∫ x : ℝ in a..b, (1 : ℂ) / ((x : ℂ) - (T : ℂ) * I) := by
    apply intervalIntegral.integral_congr; intro x _
    show (1 : ℂ) / ((x : ℂ) + (-(T : ℂ)) * I) = (1 : ℂ) / ((x : ℂ) - (T : ℂ) * I)
    rw [show (x : ℂ) + (-(T : ℂ)) * I = (x : ℂ) - (T : ℂ) * I by ring]
  simp only [rectBoundary, smul_eq_mul]
  rw [hbot, hpair, hright, hleft, hinvb, hinva]
  push_cast
  ring

/-- **Rectangle residue-pickup for the Perron kernel** (paper Appendix B.1): on a rectangle
`[a,b] × [-T,T]` straddling the simple pole `s = 0` (`a < 0 < b`, `T > 0`), the CCW boundary
integral of `y^s / s` equals `2πi`, independent of `y` (residue `y^0 = 1`). Combines the
holomorphic-part reduction with the canonical winding integral. -/
theorem rectBoundary_perronKernel_eq_two_pi_I (y : ℝ) {a b T : ℝ}
    (ha : a < 0) (hb : 0 < b) (hT : 0 < T) :
    rectBoundary (perronKernel y) a b T = (2 * π * I : ℂ) := by
  rw [rectBoundary_perronKernel_eq_inv y ha hb hT, rectBoundary_inv_eq_two_pi_I ha hb hT]

/-- Pointwise norm of the Perron kernel on a vertical line `Re s = c` (`c ≠ 0`):
`‖y^{c+it}/(c+it)‖ = y^c / ‖c+it‖ ≤ y^c / |c|`, since `‖c+it‖ ≥ |c|`. -/
lemma perronKernel_vert_norm_le (y : ℝ) {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    ‖perronKernel y (c + t * I)‖ ≤ Real.exp (c * Real.log y) / |c| := by
  have hnorm : ‖perronKernel y (c + t * I)‖ =
      Real.exp (c * Real.log y) / ‖(c : ℂ) + t * I‖ := by
    simp only [perronKernel, perronNum, norm_div, Complex.norm_exp]
    congr 1
    simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero]
  have hre : |c| ≤ ‖(c : ℂ) + t * I‖ := by
    have := Complex.abs_re_le_norm ((c : ℂ) + t * I)
    simpa using this
  rw [hnorm]
  exact div_le_div_of_nonneg_left (Real.exp_nonneg _) (abs_pos.mpr hc) hre

/-- **Vertical segment bound**: for `c ≠ 0`, `T ≥ 0`,
`‖∫_{c-iT}^{c+iT} y^s/s ds‖ ≤ y^c · 2T / |c|`. -/
theorem perronVert_norm_le (y : ℝ) {c : ℝ} (hc : c ≠ 0) {T : ℝ} (hT : 0 ≤ T) :
    ‖perronVert y c T‖ ≤ Real.exp (c * Real.log y) * (2 * T) / |c| := by
  have hle : -T ≤ T := by linarith
  have hg : IntervalIntegrable (fun _ : ℝ => Real.exp (c * Real.log y) / |c|) volume (-T) T :=
    continuous_const.intervalIntegrable _ _
  simp only [perronVert, smul_eq_mul]
  calc ‖I * ∫ t : ℝ in (-T)..T, perronKernel y (c + t * I)‖
      = ‖∫ t : ℝ in (-T)..T, perronKernel y (c + t * I)‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ ∫ t : ℝ in (-T)..T, Real.exp (c * Real.log y) / |c| :=
        intervalIntegral.norm_integral_le_of_norm_le hle
          (Eventually.of_forall (fun t _ => perronKernel_vert_norm_le y hc t)) hg
    _ = (T - -T) * (Real.exp (c * Real.log y) / |c|) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
    _ = Real.exp (c * Real.log y) * (2 * T) / |c| := by ring

/-- **Single-term contour shift across the pole** (paper Appendix B.1/B.3): for `a < 0 < c`,
`T > 0`, the vertical Perron integral at `c` equals the residue `2πi` plus the left vertical
integral at `a` plus the two horizontal segments. This is the exact finite identity underlying
the truncated Perron single-term evaluation. -/
theorem perronVert_shift_across_pole (y : ℝ) {a c : ℝ} (ha : a < 0) (hc : 0 < c)
    (T : ℝ) (hT : 0 < T) :
    perronVert y c T - (2 * π * I : ℂ) =
      perronVert y a T + perronHoriz y T a c - perronHoriz y (-T) a c := by
  have h := rectBoundary_perronKernel_eq_two_pi_I y ha hc hT
  have hrect : rectBoundary (perronKernel y) a c T =
      perronHoriz y (-T) a c - perronHoriz y T a c + perronVert y c T - perronVert y a T := by
    simp only [rectBoundary, perronVert, perronHoriz, Complex.ofReal_neg]
  rw [hrect] at h
  linear_combination h

/-- **Truncated Perron single-term error bound** (paper Appendix B.3): for `y > 0`, `y ≠ 1`,
`a < 0 < c`, `T > 0`, the vertical Perron integral at `c` differs from the residue `2πi` by at most
`y^a · 2T/|a| + 2·(y^c - y^a)/(log y · |T|)`. The first term is the left vertical segment (vanishing
as `a → -∞` when `y > 1`), the second is the pair of horizontal truncation segments. -/
theorem perronVert_truncation_error (y : ℝ) (hy0 : 0 < y) (hy1 : y ≠ 1) {a c : ℝ}
    (ha : a < 0) (hc : 0 < c) {T : ℝ} (hT : 0 < T) :
    ‖perronVert y c T - (2 * π * I : ℂ)‖ ≤
      Real.exp (a * Real.log y) * (2 * T) / |a|
        + 2 * ((Real.exp (c * Real.log y) - Real.exp (a * Real.log y)) / Real.log y / |T|) := by
  have hab : a ≤ c := le_of_lt (ha.trans hc)
  have hvert := perronVert_norm_le y ha.ne hT.le
  have htop := perronHoriz_norm_le_explicit y hy0 hy1 hT.ne' hab
  have hbot := perronHoriz_norm_le_explicit y hy0 hy1 (neg_ne_zero.mpr hT.ne') hab
  rw [perronVert_shift_across_pole y ha hc T hT]
  calc ‖perronVert y a T + perronHoriz y T a c - perronHoriz y (-T) a c‖
      ≤ ‖perronVert y a T‖ + ‖perronHoriz y T a c‖ + ‖perronHoriz y (-T) a c‖ := by
        have h1 := norm_sub_le (perronVert y a T + perronHoriz y T a c) (perronHoriz y (-T) a c)
        have h2 := norm_add_le (perronVert y a T) (perronHoriz y T a c)
        linarith
    _ ≤ Real.exp (a * Real.log y) * (2 * T) / |a|
        + ((Real.exp (c * Real.log y) - Real.exp (a * Real.log y)) / Real.log y / |T|)
        + ((Real.exp (c * Real.log y) - Real.exp (a * Real.log y)) / Real.log y / |-T|) := by
        linarith [hvert, htop, hbot]
    _ = Real.exp (a * Real.log y) * (2 * T) / |a|
        + 2 * ((Real.exp (c * Real.log y) - Real.exp (a * Real.log y)) / Real.log y / |T|) := by
        rw [abs_neg]; ring

/-- **Truncated Perron single-term evaluation, `y > 1` case** (paper Appendix B.1/B.3):
for `y > 1`, `c > 0`, `T > 0`, shifting the left endpoint `a → -∞` kills the left vertical segment
(`y^a → 0`), leaving `‖∫_{c-iT}^{c+iT} y^s/s ds - 2πi‖ ≤ 2·y^c/(log y · T)`. Thus
`(1/2πi)∫_{c-iT}^{c+iT} y^s/s ds → 1` with explicit `O(y^c/(T log y))` truncation error. -/
theorem perronVert_truncation_y_gt_one (y : ℝ) (hy : 1 < y) {c : ℝ} (hc : 0 < c)
    {T : ℝ} (hT : 0 < T) :
    ‖perronVert y c T - (2 * π * I : ℂ)‖ ≤ 2 * (Real.exp (c * Real.log y) / Real.log y / T) := by
  set ly := Real.log y with hly_def
  have hly : 0 < ly := Real.log_pos hy
  have hy0 : 0 < y := by linarith
  set L := 2 * (Real.exp (c * ly) / ly / T) with hL
  have hE : Tendsto (fun a : ℝ => Real.exp (a * ly)) atBot (nhds 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_mul_const_atBot_of_pos hly).mpr tendsto_id)
  have hbound : Tendsto (fun a : ℝ => Real.exp (a * ly) * (2 * T) + L) atBot (nhds L) := by
    have := (hE.mul_const (2 * T)).add (tendsto_const_nhds (x := L))
    simpa using this
  have hkey : ∀ᶠ a : ℝ in atBot,
      ‖perronVert y c T - (2 * π * I : ℂ)‖ ≤ Real.exp (a * ly) * (2 * T) + L := by
    filter_upwards [Iic_mem_atBot (-1)] with a ha
    have ha' : a ≤ -1 := ha
    have ha0 : a < 0 := by linarith
    have ha1 : 1 ≤ |a| := by rw [abs_of_nonpos (by linarith : a ≤ 0)]; linarith
    have hfin := perronVert_truncation_error y hy0 hy.ne' ha0 hc hT
    simp only [← hly_def] at hfin
    have h1 : Real.exp (a * ly) * (2 * T) / |a| ≤ Real.exp (a * ly) * (2 * T) :=
      div_le_self (by positivity) ha1
    have hstep : (Real.exp (c * ly) - Real.exp (a * ly)) / ly / T ≤ Real.exp (c * ly) / ly / T := by
      gcongr
      linarith [Real.exp_nonneg (a * ly)]
    have h2 : 2 * ((Real.exp (c * ly) - Real.exp (a * ly)) / ly / |T|) ≤ L := by
      rw [hL, abs_of_pos hT]
      linarith [hstep]
    linarith [hfin, h1, h2]
  exact ge_of_tendsto hbound hkey

/-- **Truncated Perron single-term evaluation, `y < 1` case** (paper Appendix B.1/B.3):
for `0 < y < 1`, `c > 0`, `T > 0`, shifting the right endpoint `B → +∞` crosses no pole and kills
the right vertical segment (`y^B → 0`), leaving `‖∫_{c-iT}^{c+iT} y^s/s ds‖ ≤ 2·y^c/(|log y|·T)`.
Thus `(1/2πi)∫_{c-iT}^{c+iT} y^s/s ds → 0` with explicit `O(y^c/(T|log y|))` truncation error. -/
theorem perronVert_truncation_y_lt_one (y : ℝ) (hy0 : 0 < y) (hy : y < 1) {c : ℝ} (hc : 0 < c)
    {T : ℝ} (hT : 0 < T) :
    ‖perronVert y c T‖ ≤ 2 * (Real.exp (c * Real.log y) / (-Real.log y) / T) := by
  set ly := Real.log y with hly_def
  have hly : ly < 0 := Real.log_neg hy0 hy
  have hy1 : y ≠ 1 := ne_of_lt hy
  set L := 2 * (Real.exp (c * ly) / (-ly) / T) with hL
  have hE : Tendsto (fun B : ℝ => Real.exp (B * ly)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_mul_const_atBot_of_neg hly).mpr tendsto_id)
  have hbound : Tendsto (fun B : ℝ => Real.exp (B * ly) * (2 * T) + L) atTop (nhds L) := by
    have := (hE.mul_const (2 * T)).add (tendsto_const_nhds (x := L))
    simpa using this
  have hkey : ∀ᶠ B : ℝ in atTop, ‖perronVert y c T‖ ≤ Real.exp (B * ly) * (2 * T) + L := by
    filter_upwards [Ici_mem_atTop (max 1 c)] with B hB
    have hB1 : 1 ≤ B := le_trans (le_max_left 1 c) hB
    have hBc : c ≤ B := le_trans (le_max_right 1 c) hB
    have hBpos : 0 < B := by linarith
    have hB1' : 1 ≤ |B| := by rw [abs_of_nonneg (by linarith : 0 ≤ B)]; linarith
    have hshift := perronKernel_shift y hc hBc T
    have hvert := perronVert_norm_le y (ne_of_gt hBpos) hT.le
    have htop := perronHoriz_norm_le_explicit y hy0 hy1 hT.ne' hBc
    have hbot := perronHoriz_norm_le_explicit y hy0 hy1 (neg_ne_zero.mpr hT.ne') hBc
    simp only [← hly_def] at hvert htop hbot
    rw [abs_neg] at hbot
    have heq : perronVert y c T =
        perronVert y B T - perronHoriz y T c B + perronHoriz y (-T) c B := by
      linear_combination -hshift
    rw [heq]
    have htri : ‖perronVert y B T - perronHoriz y T c B + perronHoriz y (-T) c B‖
        ≤ ‖perronVert y B T‖ + ‖perronHoriz y T c B‖ + ‖perronHoriz y (-T) c B‖ := by
      have h1 := norm_add_le (perronVert y B T - perronHoriz y T c B) (perronHoriz y (-T) c B)
      have h2 := norm_sub_le (perronVert y B T) (perronHoriz y T c B)
      linarith
    have hv : Real.exp (B * ly) * (2 * T) / |B| ≤ Real.exp (B * ly) * (2 * T) :=
      div_le_self (by positivity) hB1'
    have hstep : (Real.exp (B * ly) - Real.exp (c * ly)) / ly / |T|
        ≤ Real.exp (c * ly) / (-ly) / T := by
      have hrewrite : (Real.exp (B * ly) - Real.exp (c * ly)) / ly
          = (Real.exp (c * ly) - Real.exp (B * ly)) / (-ly) := by ring
      rw [hrewrite, abs_of_pos hT]
      gcongr <;> linarith [Real.exp_nonneg (B * ly)]
    have h2 : 2 * ((Real.exp (B * ly) - Real.exp (c * ly)) / ly / |T|) ≤ L := by
      rw [hL]; linarith [hstep]
    linarith [htri, hvert, htop, hbot, hv, h2]
  exact ge_of_tendsto hbound hkey

/-- **Term-by-term linearity** (paper Appendix B.1 termwise interchange): the vertical Perron
integral of a finite Dirichlet-type sum `Σ_i a_i y_i^s` equals the sum of the single-term vertical
integrals `Σ_i a_i · perronVert y_i c T`. This is the legitimate finite interchange underlying the
truncated Perron formula (absolute convergence is automatic for a finite sum). -/
theorem perronVert_sum {ι : Type*} (s : Finset ι) (a : ι → ℂ) (y : ι → ℝ) {c : ℝ} (hc : c ≠ 0)
    (T : ℝ) :
    I • ∫ t : ℝ in (-T)..T, (∑ i ∈ s, a i * perronNum (y i) (c + t * I)) / (c + t * I)
      = ∑ i ∈ s, a i * perronVert (y i) c T := by
  have hne : ∀ t : ℝ, (c : ℂ) + t * I ≠ 0 := by
    intro t h; have := congrArg Complex.re h; simp at this; exact hc this
  have hker : ∀ i, Continuous (fun t : ℝ => perronKernel (y i) (c + t * I)) := by
    intro i
    simp only [perronKernel]
    exact ((continuous_perronNum (y i)).comp (by fun_prop)).div (by fun_prop) hne
  have hcont : ∀ i, Continuous (fun t : ℝ => a i * perronKernel (y i) (c + t * I)) :=
    fun i => continuous_const.mul (hker i)
  have hpoint : ∀ t : ℝ, (∑ i ∈ s, a i * perronNum (y i) (c + t * I)) / (c + t * I)
      = ∑ i ∈ s, a i * perronKernel (y i) (c + t * I) := by
    intro t
    simp only [perronKernel, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _; ring
  simp only [hpoint]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hcont i).intervalIntegrable _ _)]
  simp only [perronVert, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul]
  ring

/-- **Unified single-term bound**: for `y > 0`, `y ≠ 1`, `c > 0`, `T > 0`,
`‖perronVert y c T - 2πi·1_{y>1}‖ ≤ 2·y^c/(|log y|·T)`, combining the `y > 1` (residue `1`) and
`y < 1` (residue `0`) cases. -/
theorem perronVert_truncation_unified (y : ℝ) (hy0 : 0 < y) (hy1 : y ≠ 1) {c : ℝ} (hc : 0 < c)
    {T : ℝ} (hT : 0 < T) :
    ‖perronVert y c T - (2 * π * I : ℂ) * (if 1 < y then (1 : ℂ) else 0)‖
      ≤ 2 * (Real.exp (c * Real.log y) / |Real.log y| / T) := by
  rcases lt_or_gt_of_ne hy1 with h | h
  · have habs : |Real.log y| = -Real.log y := abs_of_neg (Real.log_neg hy0 h)
    have hif : (if 1 < y then (1 : ℂ) else 0) = 0 := if_neg (by linarith)
    rw [hif, mul_zero, sub_zero, habs]
    exact perronVert_truncation_y_lt_one y hy0 h hc hT
  · have habs : |Real.log y| = Real.log y := abs_of_pos (Real.log_pos h)
    have hif : (if 1 < y then (1 : ℂ) else 0) = 1 := if_pos h
    rw [hif, mul_one, habs]
    exact perronVert_truncation_y_gt_one y h hc hT

/-- **General finite truncated Perron formula with explicit error** (paper Appendix B.1/B.3,
Theorem 18.5 engine): for a finite family of coefficients `a_i` and positive bases `y_i ≠ 1`,
`c > 0`, `T > 0`, the term-by-term vertical Perron sum differs from the residue pickup
`2πi · Σ_{y_i>1} a_i` by at most `Σ_i ‖a_i‖ · 2·y_i^c/(|log y_i|·T)`. -/
theorem perronVert_sum_truncation {ι : Type*} (s : Finset ι) (a : ι → ℂ) (y : ι → ℝ)
    (hy0 : ∀ i ∈ s, 0 < y i) (hy1 : ∀ i ∈ s, y i ≠ 1) {c : ℝ} (hc : 0 < c) {T : ℝ} (hT : 0 < T) :
    ‖∑ i ∈ s, a i * perronVert (y i) c T
        - (2 * π * I : ℂ) * ∑ i ∈ s.filter (fun i => 1 < y i), a i‖
      ≤ ∑ i ∈ s, ‖a i‖ * (2 * (Real.exp (c * Real.log (y i)) / |Real.log (y i)| / T)) := by
  have hind : ∑ i ∈ s, a i * (if 1 < y i then (1 : ℂ) else 0)
      = ∑ i ∈ s.filter (fun i => 1 < y i), a i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 1 < y i <;> simp [h]
  have hterm : ∑ i ∈ s, a i * ((2 * π * I : ℂ) * (if 1 < y i then (1 : ℂ) else 0))
      = (2 * π * I : ℂ) * ∑ i ∈ s.filter (fun i => 1 < y i), a i := by
    rw [← hind, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _; ring
  have hdecomp : ∑ i ∈ s, a i * perronVert (y i) c T
      - (2 * π * I : ℂ) * ∑ i ∈ s.filter (fun i => 1 < y i), a i
      = ∑ i ∈ s, a i * (perronVert (y i) c T
          - (2 * π * I : ℂ) * (if 1 < y i then (1 : ℂ) else 0)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, hterm]
  rw [hdecomp]
  calc ‖∑ i ∈ s, a i * (perronVert (y i) c T
        - (2 * π * I : ℂ) * (if 1 < y i then (1 : ℂ) else 0))‖
      ≤ ∑ i ∈ s, ‖a i * (perronVert (y i) c T
          - (2 * π * I : ℂ) * (if 1 < y i then (1 : ℂ) else 0))‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, ‖a i‖ * ‖perronVert (y i) c T
          - (2 * π * I : ℂ) * (if 1 < y i then (1 : ℂ) else 0)‖ := by
        apply Finset.sum_congr rfl; intro i _; rw [norm_mul]
    _ ≤ ∑ i ∈ s, ‖a i‖ * (2 * (Real.exp (c * Real.log (y i)) / |Real.log (y i)| / T)) := by
        apply Finset.sum_le_sum; intro i hi
        exact mul_le_mul_of_nonneg_left
          (perronVert_truncation_unified (y i) (hy0 i hi) (hy1 i hi) hc hT) (norm_nonneg _)

/-- **Perron numerator scaling** (the Dirichlet-series ↔ Perron-kernel bridge): for `M, n > 0`,
`M^s · n^{-s} = (M/n)^s`, i.e. `perronNum M s * (n:ℂ)^(-s) = perronNum (M/n) s`. This turns a
Dirichlet polynomial `Σ a_n n^{-s}` times `M^s` into a sum of Perron numerators `(M/n)^s`. -/
lemma perronNum_mul_cpow_neg (M n : ℝ) (hM : 0 < M) (hn : 0 < n) (s : ℂ) :
    perronNum M s * (n : ℂ) ^ (-s) = perronNum (M / n) s := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : (n : ℂ) ^ (-s) = Complex.exp (-s * (Real.log n : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hn', Complex.ofReal_log hn.le]
    congr 1; ring
  simp only [perronNum, h1, ← Complex.exp_add]
  congr 1
  have hlog : (Real.log (M / n) : ℂ) = (Real.log M : ℂ) - (Real.log n : ℂ) := by
    rw [Real.log_div hM.ne' hn.ne']; push_cast; ring
  rw [hlog]
  ring

/-- **Inversion-kernel bridge**: for `x > 0`, `x^{s-1} = x^s / x = perronNum x s / x`. This turns
the `Φ(s) = Σ κ(k)(N+k)^{s-1}` inversion kernel into Perron numerators weighted by `κ(k)/(N+k)`. -/
lemma perronNum_cpow_sub_one (x : ℝ) (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ (s - 1) = perronNum x s / (x : ℂ) := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [perronNum_eq_cpow x hx, Complex.cpow_sub s 1 hx', Complex.cpow_one]

/-- **Residue pickup at a real pole** (contour-shift building block): for a real `r` straddled by
the rectangle (`a < r < b`), `rectBoundary (fun s => 1/(s-r)) a b T = 2πi`. This generalises
`rectBoundary_inv_eq_two_pi_I` (pole at `0`) by translating the contour, and is the residue
pickup at the real poles `s = 1, 2` of `tildeD31` used in the Theorem 18.5/19.5 synthesis. -/
lemma rectBoundary_inv_sub_real_eq_two_pi_I (r : ℝ) {a b T : ℝ}
    (ha : a < r) (hb : r < b) (hT : 0 < T) :
    rectBoundary (fun s => 1 / (s - (r : ℂ))) a b T = (2 * π * I : ℂ) := by
  have hbot : (∫ x : ℝ in a..b, 1 / ((x + (-T) * I) - (r : ℂ)))
      = ∫ x : ℝ in (a - r)..(b - r), 1 / (x + (-T) * I) := by
    have h : (fun x : ℝ => 1 / ((x + (-T) * I) - (r : ℂ)))
        = (fun x : ℝ => (fun u : ℝ => 1 / (u + (-T) * I)) (x - r)) := by
      funext x
      show (1 : ℂ) / ((x + (-T) * I) - (r : ℂ)) = 1 / (((x - r) : ℝ) + (-T) * I)
      congr 1; push_cast; ring
    rw [h, intervalIntegral.integral_comp_sub_right (fun u : ℝ => 1 / (u + (-T) * I)) r]
  have htop : (∫ x : ℝ in a..b, 1 / ((x + T * I) - (r : ℂ)))
      = ∫ x : ℝ in (a - r)..(b - r), 1 / (x + T * I) := by
    have h : (fun x : ℝ => 1 / ((x + T * I) - (r : ℂ)))
        = (fun x : ℝ => (fun u : ℝ => 1 / (u + T * I)) (x - r)) := by
      funext x
      show (1 : ℂ) / ((x + T * I) - (r : ℂ)) = 1 / (((x - r) : ℝ) + T * I)
      congr 1; push_cast; ring
    rw [h, intervalIntegral.integral_comp_sub_right (fun u : ℝ => 1 / (u + T * I)) r]
  have hvb : (∫ t : ℝ in (-T)..T, 1 / ((b + t * I) - (r : ℂ)))
      = ∫ t : ℝ in (-T)..T, 1 / (((b - r) : ℝ) + t * I) := by
    apply intervalIntegral.integral_congr; intro t _
    dsimp only; congr 1; push_cast; ring
  have hva : (∫ t : ℝ in (-T)..T, 1 / ((a + t * I) - (r : ℂ)))
      = ∫ t : ℝ in (-T)..T, 1 / (((a - r) : ℝ) + t * I) := by
    apply intervalIntegral.integral_congr; intro t _
    dsimp only; congr 1; push_cast; ring
  have hshift : rectBoundary (fun s => 1 / (s - (r : ℂ))) a b T
      = rectBoundary (fun s => 1 / s) (a - r) (b - r) T := by
    simp only [rectBoundary]
    rw [hbot, htop, hvb, hva]
  rw [hshift]
  exact rectBoundary_inv_eq_two_pi_I (by linarith) (by linarith) hT

/-- The CCW boundary integral of `f` over the rectangle `[a,b] × [T₁,T₂]` with **arbitrary**
bottom/top heights `T₁ ≤ T₂` (generalising `rectBoundary`, which uses the symmetric `[-T,T]`). -/
def rectBoundaryAsym (f : ℂ → ℂ) (a b T₁ T₂ : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f (x + T₁ * I)) - (∫ x : ℝ in a..b, f (x + T₂ * I)) +
    I • (∫ t : ℝ in T₁..T₂, f (b + t * I)) - I • (∫ t : ℝ in T₁..T₂, f (a + t * I))

/-- The symmetric `rectBoundary` is the special case `T₁ = -T`, `T₂ = T` of `rectBoundaryAsym`. -/
lemma rectBoundaryAsym_neg_symm (f : ℂ → ℂ) (a b T : ℝ) :
    rectBoundaryAsym f a b (-T) T = rectBoundary f a b T := by
  simp only [rectBoundaryAsym, rectBoundary, Complex.ofReal_neg]

/-- Rectangle Cauchy-Goursat with arbitrary heights: if `f` is continuous on the closed rectangle
`[a,b] × [T₁,T₂]` and holomorphic off a countable set in its interior, the boundary integral vanishes. -/
theorem rectBoundaryAsym_eq_zero_off_countable (f : ℂ → ℂ) (a b T₁ T₂ : ℝ) (s : Set ℂ)
    (hs : s.Countable) (Hc : ContinuousOn f ([[a, b]] ×ℂ [[T₁, T₂]]))
    (Hd : ∀ x ∈ Ioo (min a b) (max a b) ×ℂ Ioo (min T₁ T₂) (max T₁ T₂) \ s,
      DifferentiableAt ℂ f x) :
    rectBoundaryAsym f a b T₁ T₂ = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    f (a + T₁ * I) (b + T₂ * I) s hs (by simpa using Hc) (by simpa using Hd)
  simp only [rectBoundaryAsym, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_neg, mul_zero, mul_one,
    sub_zero, zero_sub, add_zero, zero_add, smul_eq_mul] at h ⊢
  linear_combination h

/-- `1/s` is holomorphic on any rectangle avoiding the origin. -/
lemma differentiableOn_inv_of_zero_not_mem {a b T₁ T₂ : ℝ}
    (h0 : (0 : ℂ) ∉ ([[a, b]] ×ℂ [[T₁, T₂]])) :
    DifferentiableOn ℂ (fun s => 1 / s) ([[a, b]] ×ℂ [[T₁, T₂]]) := by
  apply DifferentiableOn.div (differentiableOn_const _) (differentiableOn_id)
  intro x hx
  exact fun h => h0 (by simpa [h] using hx)

/-- The boundary integral of `1/s` vanishes on any rectangle avoiding the origin (Cauchy-Goursat). -/
lemma rectBoundaryAsym_inv_eq_zero {a b T₁ T₂ : ℝ}
    (h0 : (0 : ℂ) ∉ ([[a, b]] ×ℂ [[T₁, T₂]])) :
    rectBoundaryAsym (fun s => 1 / s) a b T₁ T₂ = 0 := by
  have hcont : ContinuousOn (fun s : ℂ => 1 / s) ([[a, b]] ×ℂ [[T₁, T₂]]) := by
    apply ContinuousOn.div continuousOn_const continuousOn_id
    intro x hx
    show x ≠ 0
    intro h
    exact h0 (by rw [h] at hx; exact hx)
  have hdiff : ∀ x ∈ Ioo (min a b) (max a b) ×ℂ Ioo (min T₁ T₂) (max T₁ T₂) \ (∅ : Set ℂ),
      DifferentiableAt ℂ (fun s => 1 / s) x := by
    intro x hx
    have hx' : x ∈ ([[a, b]] ×ℂ [[T₁, T₂]]) :=
      ⟨Set.Ioo_subset_Icc_self hx.1.1, Set.Ioo_subset_Icc_self hx.1.2⟩
    have hx0 : x ≠ 0 := fun h => h0 (by rw [h] at hx'; exact hx')
    exact (differentiableAt_const (1 : ℂ)).div differentiableAt_id hx0
  exact rectBoundaryAsym_eq_zero_off_countable _ a b T₁ T₂ ∅ Set.countable_empty hcont hdiff

/-- **Asymmetric rectangle winding integral = 2πi**: for `a < 0 < b` and `T₁ < 0 < T₂`, the CCW
boundary integral of `1/s` over `[a,b] × [T₁,T₂]` equals `2πi`. Proved by inserting a symmetric
rectangle `[-T',T']` (`T' = min(-T₁,T₂)`) and applying Cauchy-Goursat to the two pole-free strips;
this generalises `rectBoundary_inv_eq_two_pi_I` to arbitrary heights, the engine for picking up
**complex** poles (the zero-poles `s = 1+ρ` of Theorem 19.3). -/
theorem rectBoundaryAsym_inv_eq_two_pi_I {a b T₁ T₂ : ℝ}
    (ha : a < 0) (hb : 0 < b) (h1 : T₁ < 0) (h2 : 0 < T₂) :
    rectBoundaryAsym (fun s => 1 / s) a b T₁ T₂ = (2 * π * I : ℂ) := by
  set T' := min (-T₁) T₂ with hT'def
  have hT'pos : 0 < T' := by rw [hT'def]; exact lt_min (by linarith) h2
  have hT'le1 : T' ≤ -T₁ := by rw [hT'def]; exact min_le_left _ _
  have hT'le2 : T' ≤ T₂ := by rw [hT'def]; exact min_le_right _ _
  have hca : Continuous (fun t : ℝ => (1 : ℂ) / ((a : ℂ) + t * I)) :=
    continuous_const.div (by fun_prop)
      (fun t h => by have := congrArg Complex.re h; simp at this; exact ha.ne this)
  have hcb : Continuous (fun t : ℝ => (1 : ℂ) / ((b : ℂ) + t * I)) :=
    continuous_const.div (by fun_prop)
      (fun t h => by have := congrArg Complex.re h; simp at this; exact hb.ne' this)
  have hsa : ∫ t : ℝ in T₁..T₂, (1 : ℂ) / ((a : ℂ) + t * I)
      = (∫ t : ℝ in T₁..(-T'), (1 : ℂ) / ((a : ℂ) + t * I))
        + (∫ t : ℝ in (-T')..T', (1 : ℂ) / ((a : ℂ) + t * I))
        + (∫ t : ℝ in T'..T₂, (1 : ℂ) / ((a : ℂ) + t * I)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hca.intervalIntegrable T₁ T') (hca.intervalIntegrable T' T₂),
        ← intervalIntegral.integral_add_adjacent_intervals
        (hca.intervalIntegrable T₁ (-T')) (hca.intervalIntegrable (-T') T')]
  have hsb : ∫ t : ℝ in T₁..T₂, (1 : ℂ) / ((b : ℂ) + t * I)
      = (∫ t : ℝ in T₁..(-T'), (1 : ℂ) / ((b : ℂ) + t * I))
        + (∫ t : ℝ in (-T')..T', (1 : ℂ) / ((b : ℂ) + t * I))
        + (∫ t : ℝ in T'..T₂, (1 : ℂ) / ((b : ℂ) + t * I)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcb.intervalIntegrable T₁ T') (hcb.intervalIntegrable T' T₂),
        ← intervalIntegral.integral_add_adjacent_intervals
        (hcb.intervalIntegrable T₁ (-T')) (hcb.intervalIntegrable (-T') T')]
  have hdecomp : rectBoundaryAsym (fun s => 1 / s) a b T₁ T₂
      = rectBoundaryAsym (fun s => 1 / s) a b T₁ (-T')
        + rectBoundaryAsym (fun s => 1 / s) a b (-T') T'
        + rectBoundaryAsym (fun s => 1 / s) a b T' T₂ := by
    simp only [rectBoundaryAsym, smul_eq_mul]
    rw [hsa, hsb]
    ring
  have hbot : rectBoundaryAsym (fun s => 1 / s) a b T₁ (-T') = 0 := by
    apply rectBoundaryAsym_inv_eq_zero
    intro h
    have hh : (0 : ℝ) ∈ uIcc T₁ (-T') := by simpa using h.2
    rw [Set.uIcc_of_le (by linarith : T₁ ≤ -T')] at hh
    linarith [hh.2]
  have htop : rectBoundaryAsym (fun s => 1 / s) a b T' T₂ = 0 := by
    apply rectBoundaryAsym_inv_eq_zero
    intro h
    have hh : (0 : ℝ) ∈ uIcc T' T₂ := by simpa using h.2
    rw [Set.uIcc_of_le (by linarith : T' ≤ T₂)] at hh
    linarith [hh.1]
  have hmid : rectBoundaryAsym (fun s => 1 / s) a b (-T') T'
      = rectBoundary (fun s => 1 / s) a b T' := rectBoundaryAsym_neg_symm _ a b T'
  rw [hdecomp, hbot, htop, hmid, zero_add, add_zero]
  exact rectBoundary_inv_eq_two_pi_I ha hb hT'pos

/-- **Residue pickup at a complex pole** (the zero-pole engine of Theorem 19.3 Step 1): for a
complex `w` straddled by the rectangle (`a < w.re < b`, `-T < w.im < T`),
`rectBoundary (fun s => 1/(s-w)) a b T = 2πi`. Translating the contour by `w` reduces it to the
asymmetric rectangle winding integral around `0`. This generalises the real-pole pickup
`rectBoundary_inv_sub_real_eq_two_pi_I` to the **complex** zero-poles `s = 1+ρ` of `tildeD31`. -/
theorem rectBoundary_inv_sub_complex_eq_two_pi_I (w : ℂ) {a b T : ℝ}
    (ha : a < w.re) (hb : w.re < b) (hT1 : -T < w.im) (hT2 : w.im < T) :
    rectBoundary (fun s => 1 / (s - w)) a b T = (2 * π * I : ℂ) := by
  have hw : w = (w.re : ℂ) + (w.im : ℂ) * I := (Complex.re_add_im w).symm
  have hbot : (∫ x : ℝ in a..b, 1 / ((x + (-T) * I) - w))
      = ∫ x : ℝ in (a - w.re)..(b - w.re), 1 / (x + (-T - w.im) * I) := by
    have h : (fun x : ℝ => 1 / ((x + (-T) * I) - w))
        = (fun x : ℝ => (fun u : ℝ => 1 / (u + (-T - w.im) * I)) (x - w.re)) := by
      funext x; conv_lhs => rw [hw]
      show (1 : ℂ) / ((x + (-T) * I) - ((w.re : ℂ) + (w.im : ℂ) * I))
        = 1 / (((x - w.re) : ℝ) + (-T - w.im) * I)
      congr 1; push_cast; ring
    rw [h, intervalIntegral.integral_comp_sub_right (fun u : ℝ => 1 / (u + (-T - w.im) * I)) w.re]
  have htop : (∫ x : ℝ in a..b, 1 / ((x + T * I) - w))
      = ∫ x : ℝ in (a - w.re)..(b - w.re), 1 / (x + (T - w.im) * I) := by
    have h : (fun x : ℝ => 1 / ((x + T * I) - w))
        = (fun x : ℝ => (fun u : ℝ => 1 / (u + (T - w.im) * I)) (x - w.re)) := by
      funext x; conv_lhs => rw [hw]
      show (1 : ℂ) / ((x + T * I) - ((w.re : ℂ) + (w.im : ℂ) * I))
        = 1 / (((x - w.re) : ℝ) + (T - w.im) * I)
      congr 1; push_cast; ring
    rw [h, intervalIntegral.integral_comp_sub_right (fun u : ℝ => 1 / (u + (T - w.im) * I)) w.re]
  have hvb : (∫ t : ℝ in (-T)..T, 1 / ((b + t * I) - w))
      = ∫ t : ℝ in (-T - w.im)..(T - w.im), 1 / (((b - w.re) : ℝ) + t * I) := by
    have h : (fun t : ℝ => 1 / ((b + t * I) - w))
        = (fun t : ℝ => (fun u : ℝ => 1 / (((b - w.re) : ℝ) + u * I)) (t - w.im)) := by
      funext t; conv_lhs => rw [hw]
      show (1 : ℂ) / ((b + t * I) - ((w.re : ℂ) + (w.im : ℂ) * I))
        = 1 / (((b - w.re) : ℝ) + ((t - w.im) : ℝ) * I)
      congr 1; push_cast; ring
    rw [h, intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => 1 / (((b - w.re) : ℝ) + u * I)) w.im]
  have hva : (∫ t : ℝ in (-T)..T, 1 / ((a + t * I) - w))
      = ∫ t : ℝ in (-T - w.im)..(T - w.im), 1 / (((a - w.re) : ℝ) + t * I) := by
    have h : (fun t : ℝ => 1 / ((a + t * I) - w))
        = (fun t : ℝ => (fun u : ℝ => 1 / (((a - w.re) : ℝ) + u * I)) (t - w.im)) := by
      funext t; conv_lhs => rw [hw]
      show (1 : ℂ) / ((a + t * I) - ((w.re : ℂ) + (w.im : ℂ) * I))
        = 1 / (((a - w.re) : ℝ) + ((t - w.im) : ℝ) * I)
      congr 1; push_cast; ring
    rw [h, intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => 1 / (((a - w.re) : ℝ) + u * I)) w.im]
  have hshift : rectBoundary (fun s => 1 / (s - w)) a b T
      = rectBoundaryAsym (fun s => 1 / s) (a - w.re) (b - w.re) (-T - w.im) (T - w.im) := by
    simp only [rectBoundary, rectBoundaryAsym, smul_eq_mul]
    rw [hbot, htop, hvb, hva]
    push_cast
    ring
  rw [hshift]
  exact rectBoundaryAsym_inv_eq_two_pi_I (by linarith) (by linarith) (by linarith) (by linarith)

/-- **The pure double pole winds to zero**: for `w` straddled by the rectangle,
`rectBoundary (fun s => 1/(s-w)²) a b T = 0`. The function has the single-valued primitive
`G(s) = -1/(s-w)` on `ℂ\{w}`; the four edge integrals telescope to zero by the fundamental theorem
of calculus. This is the `n=1` case of the Cauchy derivative formula (residue of a double pole of
`1/(s-w)²` is `0`). -/
lemma rectBoundary_inv_sub_sq_eq_zero (w : ℂ) {a b T : ℝ}
    (ha : a < w.re) (hb : w.re < b) (hT1 : -T < w.im) (hT2 : w.im < T) :
    rectBoundary (fun s => 1 / (s - w) ^ 2) a b T = 0 := by
  have hne_bot : ∀ x : ℝ, (x : ℂ) + (-T) * I ≠ w := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_top : ∀ x : ℝ, (x : ℂ) + T * I ≠ w := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_right : ∀ t : ℝ, (b : ℂ) + t * I ≠ w := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hne_left : ∀ t : ℝ, (a : ℂ) + t * I ≠ w := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  set G : ℂ → ℂ := fun s => -(s - w)⁻¹ with hG
  have hFb : ∀ x : ℝ, HasDerivAt (fun x : ℝ => G ((x : ℂ) + (-T) * I))
      (1 / ((x : ℂ) + (-T) * I - w) ^ 2) x := by
    intro x
    have h1 : HasDerivAt (fun s : ℂ => s + (-T) * I - w) 1 (x : ℂ) :=
      ((hasDerivAt_id' (x := (x : ℂ))).add_const ((-T) * I)).sub_const w
    have h2 := (h1.inv (sub_ne_zero.mpr (hne_bot x))).neg
    simpa [hG, neg_div] using h2.comp_ofReal
  have hFt : ∀ x : ℝ, HasDerivAt (fun x : ℝ => G ((x : ℂ) + T * I))
      (1 / ((x : ℂ) + T * I - w) ^ 2) x := by
    intro x
    have h1 : HasDerivAt (fun s : ℂ => s + T * I - w) 1 (x : ℂ) :=
      ((hasDerivAt_id' (x := (x : ℂ))).add_const (T * I)).sub_const w
    have h2 := (h1.inv (sub_ne_zero.mpr (hne_top x))).neg
    simpa [hG, neg_div] using h2.comp_ofReal
  have hFr : ∀ t : ℝ, HasDerivAt (fun t : ℝ => G ((b : ℂ) + t * I))
      (I / ((b : ℂ) + t * I - w) ^ 2) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℂ => (b : ℂ) + s * I - w) (1 * I) (t : ℂ) :=
      (((hasDerivAt_id' (x := (t : ℂ))).mul_const I).const_add (b : ℂ)).sub_const w
    have h2 := (h1.inv (sub_ne_zero.mpr (hne_right t))).neg
    simpa [hG, neg_div] using h2.comp_ofReal
  have hFl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => G ((a : ℂ) + t * I))
      (I / ((a : ℂ) + t * I - w) ^ 2) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℂ => (a : ℂ) + s * I - w) (1 * I) (t : ℂ) :=
      (((hasDerivAt_id' (x := (t : ℂ))).mul_const I).const_add (a : ℂ)).sub_const w
    have h2 := (h1.inv (sub_ne_zero.mpr (hne_left t))).neg
    simpa [hG, neg_div] using h2.comp_ofReal
  have hIb : IntervalIntegrable (fun x : ℝ => 1 / ((x : ℂ) + (-T) * I - w) ^ 2) volume a b :=
    (continuous_const.div (by fun_prop)
      (fun x => pow_ne_zero 2 (sub_ne_zero.mpr (hne_bot x)))).intervalIntegrable a b
  have hIt : IntervalIntegrable (fun x : ℝ => 1 / ((x : ℂ) + T * I - w) ^ 2) volume a b :=
    (continuous_const.div (by fun_prop)
      (fun x => pow_ne_zero 2 (sub_ne_zero.mpr (hne_top x)))).intervalIntegrable a b
  have hIr : IntervalIntegrable (fun t : ℝ => I / ((b : ℂ) + t * I - w) ^ 2) volume (-T) T :=
    (continuous_const.div (by fun_prop)
      (fun t => pow_ne_zero 2 (sub_ne_zero.mpr (hne_right t)))).intervalIntegrable (-T) T
  have hIl : IntervalIntegrable (fun t : ℝ => I / ((a : ℂ) + t * I - w) ^ 2) volume (-T) T :=
    (continuous_const.div (by fun_prop)
      (fun t => pow_ne_zero 2 (sub_ne_zero.mpr (hne_left t)))).intervalIntegrable (-T) T
  have hbot : (∫ x : ℝ in a..b, 1 / ((x : ℂ) + (-T) * I - w) ^ 2)
      = G ((b : ℂ) + (-T) * I) - G ((a : ℂ) + (-T) * I) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hFb x) hIb
  have htop : (∫ x : ℝ in a..b, 1 / ((x : ℂ) + T * I - w) ^ 2)
      = G ((b : ℂ) + T * I) - G ((a : ℂ) + T * I) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hFt x) hIt
  have hright : I * (∫ t : ℝ in (-T)..T, 1 / ((b : ℂ) + t * I - w) ^ 2)
      = G ((b : ℂ) + T * I) - G ((b : ℂ) + (-T) * I) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hFr t) hIr
    rw [← intervalIntegral.integral_const_mul]
    rw [show (fun t : ℝ => I * (1 / ((b : ℂ) + t * I - w) ^ 2))
        = (fun t : ℝ => I / ((b : ℂ) + t * I - w) ^ 2) from by funext t; ring]
    simpa only [Complex.ofReal_neg] using hftc
  have hleft : I * (∫ t : ℝ in (-T)..T, 1 / ((a : ℂ) + t * I - w) ^ 2)
      = G ((a : ℂ) + T * I) - G ((a : ℂ) + (-T) * I) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hFl t) hIl
    rw [← intervalIntegral.integral_const_mul]
    rw [show (fun t : ℝ => I * (1 / ((a : ℂ) + t * I - w) ^ 2))
        = (fun t : ℝ => I / ((a : ℂ) + t * I - w) ^ 2) from by funext t; ring]
    simpa only [Complex.ofReal_neg] using hftc
  simp only [rectBoundary, smul_eq_mul]
  rw [hbot, htop, hright, hleft]
  ring

/-- `rectBoundary` commutes with scalar multiplication. -/
lemma rectBoundary_smul (c : ℂ) (f : ℂ → ℂ) (a b T : ℝ) :
    rectBoundary (fun s => c • f s) a b T = c • rectBoundary f a b T := by
  simp only [rectBoundary, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- Pointwise simple-pole decomposition: `f s/(s-w) = dslope f w s + f w/(s-w)` for `s ≠ w`,
where `dslope f w s = (f s - f w)/(s-w)` has a removable singularity at `w`. -/
lemma div_sub_eq_dslope_add (f : ℂ → ℂ) (w : ℂ) {s : ℂ} (hs : s ≠ w) :
    f s / (s - w) = dslope f w s + f w / (s - w) := by
  have hd : dslope f w s = (f s - f w) / (s - w) := by
    rw [dslope_of_ne _ hs, slope, vsub_eq_sub, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [hd, ← add_div, sub_add_cancel]

/-- The difference quotient `dslope f w` of an entire `f` has a removable singularity at `w`, so it
is continuous on the closed rectangle and holomorphic off `{w}`; its boundary integral vanishes. -/
lemma rectBoundary_dslope_eq_zero (f : ℂ → ℂ) (w : ℂ) {a b T : ℝ}
    (ha : a < w.re) (hb : w.re < b) (hT1 : -T < w.im) (hT2 : w.im < T)
    (hf : Differentiable ℂ f) :
    rectBoundary (dslope f w) a b T = 0 := by
  have hab : a ≤ b := le_of_lt (ha.trans hb)
  have hTle : -T ≤ T := by linarith
  have hnhds : ([[a, b]] ×ℂ [[-T, T]] : Set ℂ) ∈ 𝓝 w := by
    rw [uIcc_of_le hab, uIcc_of_le hTle]
    refine mem_nhds_iff.mpr ⟨Ioo a b ×ℂ Ioo (-T) T, ?_, isOpen_Ioo.reProdIm isOpen_Ioo, ?_⟩
    · intro z hz; exact ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2⟩
    · exact ⟨⟨ha, hb⟩, ⟨hT1, hT2⟩⟩
  have hds : Continuous (dslope f w) := by
    rw [← continuousOn_univ, continuousOn_dslope (by simp)]
    exact ⟨hf.continuous.continuousOn, hf w⟩
  apply rectBoundary_eq_zero_off_countable _ a b T {w} (countable_singleton w)
  · exact hds.continuousOn
  · intro x hx
    have hxw : x ≠ w := fun h => hx.2 (Set.mem_singleton_iff.mpr h)
    rw [differentiableAt_dslope_of_ne hxw]
    exact hf x

/-- **Rectangle Cauchy integral formula / residue pickup** (paper Theorem 19.3 Step 1 engine):
for an entire `f` and a complex `w` straddled by the rectangle (`a < w.re < b`, `-T < w.im < T`),
`rectBoundary (fun s => f s/(s-w)) a b T = 2πi · f w`. The holomorphic difference quotient
contributes nothing, leaving `f w` times the canonical winding integral. Applied to the entire
kernel `Φ` this gives `Res_{s=1+ρ}[tildeD31·Φ] = (m_ρ/(Lρ))·Φ(1+ρ)`, the summand of `R1`. -/
theorem rectBoundary_div_sub_eq_two_pi_I_mul (f : ℂ → ℂ) (w : ℂ) {a b T : ℝ}
    (ha : a < w.re) (hb : w.re < b) (hT1 : -T < w.im) (hT2 : w.im < T)
    (hf : Differentiable ℂ f) :
    rectBoundary (fun s => f s / (s - w)) a b T = (2 * π * I : ℂ) * f w := by
  have hne_bot : ∀ x : ℝ, (x : ℂ) + (-T) * I ≠ w := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_top : ∀ x : ℝ, (x : ℂ) + T * I ≠ w := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_right : ∀ t : ℝ, (b : ℂ) + t * I ≠ w := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hne_left : ∀ t : ℝ, (a : ℂ) + t * I ≠ w := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hds : Continuous (dslope f w) := by
    rw [← continuousOn_univ, continuousOn_dslope (by simp)]
    exact ⟨hf.continuous.continuousOn, hf w⟩
  have hcong : rectBoundary (fun s => f s / (s - w)) a b T
      = rectBoundary (fun s => dslope f w s + f w / (s - w)) a b T := by
    apply rectBoundary_congr
    · intro x _; exact div_sub_eq_dslope_add f w (hne_bot x)
    · intro x _; exact div_sub_eq_dslope_add f w (hne_top x)
    · intro t _; exact div_sub_eq_dslope_add f w (hne_right t)
    · intro t _; exact div_sub_eq_dslope_add f w (hne_left t)
  have hfw_bot : Continuous (fun x : ℝ => f w / ((x : ℂ) + (-T) * I - w)) :=
    continuous_const.div (by fun_prop) (fun x => sub_ne_zero.mpr (hne_bot x))
  have hfw_top : Continuous (fun x : ℝ => f w / ((x : ℂ) + T * I - w)) :=
    continuous_const.div (by fun_prop) (fun x => sub_ne_zero.mpr (hne_top x))
  have hfw_right : Continuous (fun t : ℝ => f w / ((b : ℂ) + t * I - w)) :=
    continuous_const.div (by fun_prop) (fun t => sub_ne_zero.mpr (hne_right t))
  have hfw_left : Continuous (fun t : ℝ => f w / ((a : ℂ) + t * I - w)) :=
    continuous_const.div (by fun_prop) (fun t => sub_ne_zero.mpr (hne_left t))
  rw [hcong, show (fun s => dslope f w s + f w / (s - w))
      = (dslope f w + fun s => f w / (s - w)) from rfl]
  rw [rectBoundary_add (dslope f w) (fun s => f w / (s - w)) a b T
    ((hds.comp (by fun_prop)).intervalIntegrable a b)
    ((hds.comp (by fun_prop)).intervalIntegrable a b)
    ((hds.comp (by fun_prop)).intervalIntegrable (-T) T)
    ((hds.comp (by fun_prop)).intervalIntegrable (-T) T)
    (hfw_bot.intervalIntegrable a b) (hfw_top.intervalIntegrable a b)
    (hfw_right.intervalIntegrable (-T) T) (hfw_left.intervalIntegrable (-T) T),
    rectBoundary_dslope_eq_zero f w ha hb hT1 hT2 hf, zero_add]
  have hsmul : (fun s => f w / (s - w)) = (fun s => f w • (1 / (s - w))) := by
    funext s; rw [smul_eq_mul]; ring
  rw [hsmul, rectBoundary_smul, rectBoundary_inv_sub_complex_eq_two_pi_I w ha hb hT1 hT2,
    smul_eq_mul]
  ring

/-- Pointwise double-pole decomposition: `f s/(s-w)² = dslope f w s/(s-w) + f w/(s-w)²` for `s ≠ w`.
The first term has only a simple pole (with entire numerator `dslope f w`); the second is the pure
double pole `f w/(s-w)²` whose boundary integral vanishes. -/
lemma div_sub_sq_eq_dslope_add (f : ℂ → ℂ) (w : ℂ) {s : ℂ} (hs : s ≠ w) :
    f s / (s - w) ^ 2 = dslope f w s / (s - w) + f w / (s - w) ^ 2 := by
  have hd : dslope f w s = (f s - f w) / (s - w) := by
    rw [dslope_of_ne _ hs, slope, vsub_eq_sub, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [hd, div_div, ← pow_two, ← add_div, sub_add_cancel]

/-- **Rectangle Cauchy derivative formula / second-order residue pickup**: for an entire `f` and a
complex `w` straddled by the rectangle, `rectBoundary (fun s => f s/(s-w)²) a b T = 2πi · deriv f w`.
The double-pole kernel splits into a simple pole with entire numerator `dslope f w` (picked up by the
first-order engine, giving `2πi · dslope f w w = 2πi · deriv f w`) plus the pure double pole
`f w/(s-w)²` whose boundary integral is zero. This evaluates `Res_{s=2}` and `Res_{s=1}` of the
double-pole layers of `tildeD31·Φ`. -/
theorem rectBoundary_div_sub_sq_eq_two_pi_I_mul_deriv (f : ℂ → ℂ) (w : ℂ) {a b T : ℝ}
    (ha : a < w.re) (hb : w.re < b) (hT1 : -T < w.im) (hT2 : w.im < T)
    (hf : Differentiable ℂ f) :
    rectBoundary (fun s => f s / (s - w) ^ 2) a b T = (2 * π * I : ℂ) * deriv f w := by
  have hne_bot : ∀ x : ℝ, (x : ℂ) + (-T) * I ≠ w := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_top : ∀ x : ℝ, (x : ℂ) + T * I ≠ w := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_right : ∀ t : ℝ, (b : ℂ) + t * I ≠ w := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hne_left : ∀ t : ℝ, (a : ℂ) + t * I ≠ w := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hds_diff : Differentiable ℂ (dslope f w) := by
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope (s := Set.univ) univ_mem,
      differentiableOn_univ]
    exact hf
  have hds : Continuous (dslope f w) := hds_diff.continuous
  have hg_bot : Continuous (fun x : ℝ => dslope f w ((x : ℂ) + (-T) * I) / ((x : ℂ) + (-T) * I - w)) :=
    (hds.comp (by fun_prop)).div (by fun_prop) (fun x => sub_ne_zero.mpr (hne_bot x))
  have hg_top : Continuous (fun x : ℝ => dslope f w ((x : ℂ) + T * I) / ((x : ℂ) + T * I - w)) :=
    (hds.comp (by fun_prop)).div (by fun_prop) (fun x => sub_ne_zero.mpr (hne_top x))
  have hg_right : Continuous (fun t : ℝ => dslope f w ((b : ℂ) + t * I) / ((b : ℂ) + t * I - w)) :=
    (hds.comp (by fun_prop)).div (by fun_prop) (fun t => sub_ne_zero.mpr (hne_right t))
  have hg_left : Continuous (fun t : ℝ => dslope f w ((a : ℂ) + t * I) / ((a : ℂ) + t * I - w)) :=
    (hds.comp (by fun_prop)).div (by fun_prop) (fun t => sub_ne_zero.mpr (hne_left t))
  have hfw_bot : Continuous (fun x : ℝ => f w / ((x : ℂ) + (-T) * I - w) ^ 2) :=
    continuous_const.div (by fun_prop) (fun x => pow_ne_zero 2 (sub_ne_zero.mpr (hne_bot x)))
  have hfw_top : Continuous (fun x : ℝ => f w / ((x : ℂ) + T * I - w) ^ 2) :=
    continuous_const.div (by fun_prop) (fun x => pow_ne_zero 2 (sub_ne_zero.mpr (hne_top x)))
  have hfw_right : Continuous (fun t : ℝ => f w / ((b : ℂ) + t * I - w) ^ 2) :=
    continuous_const.div (by fun_prop) (fun t => pow_ne_zero 2 (sub_ne_zero.mpr (hne_right t)))
  have hfw_left : Continuous (fun t : ℝ => f w / ((a : ℂ) + t * I - w) ^ 2) :=
    continuous_const.div (by fun_prop) (fun t => pow_ne_zero 2 (sub_ne_zero.mpr (hne_left t)))
  have hcong : rectBoundary (fun s => f s / (s - w) ^ 2) a b T
      = rectBoundary (fun s => dslope f w s / (s - w) + f w / (s - w) ^ 2) a b T := by
    apply rectBoundary_congr
    · intro x _; exact div_sub_sq_eq_dslope_add f w (hne_bot x)
    · intro x _; exact div_sub_sq_eq_dslope_add f w (hne_top x)
    · intro t _; exact div_sub_sq_eq_dslope_add f w (hne_right t)
    · intro t _; exact div_sub_sq_eq_dslope_add f w (hne_left t)
  rw [hcong, show (fun s => dslope f w s / (s - w) + f w / (s - w) ^ 2)
      = ((fun s => dslope f w s / (s - w)) + (fun s => f w / (s - w) ^ 2)) from rfl]
  rw [rectBoundary_add (fun s => dslope f w s / (s - w)) (fun s => f w / (s - w) ^ 2) a b T
    (hg_bot.intervalIntegrable a b) (hg_top.intervalIntegrable a b)
    (hg_right.intervalIntegrable (-T) T) (hg_left.intervalIntegrable (-T) T)
    (hfw_bot.intervalIntegrable a b) (hfw_top.intervalIntegrable a b)
    (hfw_right.intervalIntegrable (-T) T) (hfw_left.intervalIntegrable (-T) T)]
  rw [rectBoundary_div_sub_eq_two_pi_I_mul (dslope f w) w ha hb hT1 hT2 hds_diff, dslope_same]
  have hsmul : (fun s => f w / (s - w) ^ 2) = (fun s => f w • (1 / (s - w) ^ 2)) := by
    funext s; rw [smul_eq_mul]; ring
  rw [hsmul, rectBoundary_smul, rectBoundary_inv_sub_sq_eq_zero w ha hb hT1 hT2, smul_zero, add_zero]

/-- The half-value endpoint weight in Perron's formula: `1` above the endpoint, `1/2` at it,
and `0` below it. -/
def perronEndpointWeight (y : ℝ) : ℂ :=
  if 1 < y then 1 else if y = 1 then 1 / 2 else 0

/-- The explicit endpoint-aware single-term truncation error. -/
def perronEndpointError (c T y : ℝ) : ℝ :=
  if y = 1 then 2 * Real.arctan (c / T)
  else 2 * (Real.exp (c * Real.log y) / |Real.log y| / T)

/-- At the endpoint `y = 1`, the truncated Perron integral is exactly
`2·arctan(T/c)·I`; hence its normalized limit is `1/2`. -/
theorem perronVert_one (c T : ℝ) (hc : c ≠ 0) :
    perronVert 1 c T = (2 * Real.arctan (T / c) : ℝ) * I := by
  simp only [perronVert, perronKernel, perronNum, Real.log_one, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, one_div]
  simp only [← one_div]
  rw [integral_one_div_add_mul_I_symm c hc T]
  push_cast
  ring

/-- Exact endpoint error: for `c > 0` and `T > 0`, the endpoint Perron integral differs from
`π·I` by `2·arctan(c/T)`, which tends to zero as `T → ∞`. -/
theorem perronVert_one_error {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ‖perronVert 1 c T - (π : ℂ) * I‖ = 2 * Real.arctan (c / T) := by
  have hcT : 0 < c / T := div_pos hc hT
  have hinv : Real.arctan (T / c) = π / 2 - Real.arctan (c / T) := by
    rw [show T / c = (c / T)⁻¹ by rw [inv_div], Real.arctan_inv_of_pos hcT]
  rw [perronVert_one c T hc.ne']
  have heq : (2 * Real.arctan (T / c) : ℝ) * I - (π : ℂ) * I
      = ((2 * Real.arctan (T / c) - π : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [heq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hnonneg : 0 ≤ 2 * Real.arctan (c / T) := by
    have := Real.arctan_nonneg.mpr hcT.le
    linarith
  rw [show 2 * Real.arctan (T / c) - π = -(2 * Real.arctan (c / T)) by linarith [hinv],
    abs_neg, abs_of_nonneg hnonneg]

/-- Endpoint-aware single-term Perron estimate, including the half-value contribution at `y = 1`. -/
theorem perronVert_truncation_endpoint (y : ℝ) (hy : 0 < y) {c : ℝ} (hc : 0 < c)
    {T : ℝ} (hT : 0 < T) :
    ‖perronVert y c T - (2 * π * I : ℂ) * perronEndpointWeight y‖
      ≤ perronEndpointError c T y := by
  rcases lt_trichotomy y 1 with hlt | heq | hgt
  · have hy1 : y ≠ 1 := ne_of_lt hlt
    have hw : perronEndpointWeight y = 0 := by
      simp [perronEndpointWeight, not_lt.mpr hlt.le, hy1]
    have he : perronEndpointError c T y =
        2 * (Real.exp (c * Real.log y) / |Real.log y| / T) := by simp [perronEndpointError, hy1]
    rw [hw, mul_zero, sub_zero, he]
    have h := perronVert_truncation_unified y hy hy1 hc hT
    have hif : (if 1 < y then (1 : ℂ) else 0) = 0 := if_neg (not_lt.mpr hlt.le)
    rw [hif, mul_zero, sub_zero] at h
    simpa [abs_of_neg (Real.log_neg hy hlt)] using h
  · subst y
    have hw : perronEndpointWeight 1 = 1 / 2 := by simp [perronEndpointWeight]
    have he : perronEndpointError c T 1 = 2 * Real.arctan (c / T) := by simp [perronEndpointError]
    rw [hw, he]
    have hhalf : (2 * π * I : ℂ) * (1 / 2 : ℂ) = (π : ℂ) * I := by ring
    rw [hhalf]
    exact (perronVert_one_error hc hT).le
  · have hy1 : y ≠ 1 := ne_of_gt hgt
    have hw : perronEndpointWeight y = 1 := by simp [perronEndpointWeight, hgt]
    have he : perronEndpointError c T y =
        2 * (Real.exp (c * Real.log y) / |Real.log y| / T) := by simp [perronEndpointError, hy1]
    rw [hw, mul_one, he]
    have h := perronVert_truncation_unified y hy hy1 hc hT
    have hif : (if 1 < y then (1 : ℂ) else 0) = 1 := if_pos hgt
    rw [hif, mul_one] at h
    simpa [abs_of_pos (Real.log_pos hgt)] using h

/-- Finite endpoint-aware truncated Perron formula (paper Appendix B.3): the residue pickup uses
weight `1`, `1/2`, or `0` according as `y_i > 1`, `y_i = 1`, or `y_i < 1`, and the explicit error
sum includes the exact endpoint error `2·arctan(c/T)`. -/
theorem perronVert_sum_truncation_endpoint {ι : Type*} (s : Finset ι) (a : ι → ℂ) (y : ι → ℝ)
    (hy : ∀ i ∈ s, 0 < y i) {c : ℝ} (hc : 0 < c) {T : ℝ} (hT : 0 < T) :
    ‖∑ i ∈ s, a i * perronVert (y i) c T
        - (2 * π * I : ℂ) * ∑ i ∈ s, a i * perronEndpointWeight (y i)‖
      ≤ ∑ i ∈ s, ‖a i‖ * perronEndpointError c T (y i) := by
  have hterm : ∑ i ∈ s, a i * ((2 * π * I : ℂ) * perronEndpointWeight (y i))
      = (2 * π * I : ℂ) * ∑ i ∈ s, a i * perronEndpointWeight (y i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hdecomp : ∑ i ∈ s, a i * perronVert (y i) c T
      - (2 * π * I : ℂ) * ∑ i ∈ s, a i * perronEndpointWeight (y i)
      = ∑ i ∈ s, a i * (perronVert (y i) c T
          - (2 * π * I : ℂ) * perronEndpointWeight (y i)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, hterm]
  rw [hdecomp]
  calc ‖∑ i ∈ s, a i * (perronVert (y i) c T
        - (2 * π * I : ℂ) * perronEndpointWeight (y i))‖
      ≤ ∑ i ∈ s, ‖a i * (perronVert (y i) c T
          - (2 * π * I : ℂ) * perronEndpointWeight (y i))‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, ‖a i‖ * ‖perronVert (y i) c T
        - (2 * π * I : ℂ) * perronEndpointWeight (y i)‖ := by
        apply Finset.sum_congr rfl; intro i _; rw [norm_mul]
    _ ≤ ∑ i ∈ s, ‖a i‖ * perronEndpointError c T (y i) := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left
          (perronVert_truncation_endpoint (y i) (hy i hi) hc hT) (norm_nonneg _)

lemma perronEndpointError_tendsto_zero (c y : ℝ) :
    Tendsto (fun T : ℝ => perronEndpointError c T y) atTop (𝓝 0) := by
  by_cases hy : y = 1
  · subst y
    simp only [perronEndpointError]
    have h : Tendsto (fun T : ℝ => c / T) atTop (𝓝 0) := by
      simpa only [id_eq] using (tendsto_const_nhds (x := c)).div_atTop tendsto_id
    have ha := (Real.continuous_arctan.tendsto (0 : ℝ)).comp h
    simpa [Function.comp_def] using ha.const_mul 2
  · simp only [perronEndpointError, if_neg hy]
    simpa only [id_eq, ← mul_div_assoc] using
      (tendsto_const_nhds (x := 2 * (Real.exp (c * Real.log y) / |Real.log y|))).div_atTop
        tendsto_id

lemma perronVert_tendsto_endpoint (y : ℝ) (hy : 0 < y) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ => perronVert y c T) atTop
      (𝓝 ((2 * π * I : ℂ) * perronEndpointWeight y)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_eq_norm]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (perronEndpointError_tendsto_zero c y)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact perronVert_truncation_endpoint y hy hc hT

theorem perronVert_sum_tendsto_endpoint {ι : Type*}
    (s : Finset ι) (a : ι → ℂ) (y : ι → ℝ)
    (hy : ∀ i ∈ s, 0 < y i) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ => ∑ i ∈ s, a i * perronVert (y i) c T) atTop
      (𝓝 ((2 * π * I : ℂ) * ∑ i ∈ s, a i * perronEndpointWeight (y i))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_eq_norm]
  have hsum : Tendsto (fun T : ℝ => ∑ i ∈ s, ‖a i‖ * perronEndpointError c T (y i))
      atTop (𝓝 0) := by
    simpa using tendsto_finset_sum s (fun i hi =>
      ((perronEndpointError_tendsto_zero c (y i)).const_mul ‖a i‖))
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hsum
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact perronVert_sum_truncation_endpoint s a y hy hc hT

/-- The endpoint-weighted finite main term splits into the strict inequality part plus half of
the equality part, exactly as in Appendix B.3. -/
lemma perron_endpointWeight_sum {ι : Type*} (s : Finset ι) (a : ι → ℂ) (y : ι → ℝ) :
    (∑ i ∈ s, a i * perronEndpointWeight (y i))
      = (∑ i ∈ s.filter (fun i => 1 < y i), a i)
        + (1 / 2 : ℂ) * ∑ i ∈ s.filter (fun i => y i = 1), a i := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => 1 < y i)
    (fun i => a i * perronEndpointWeight (y i))]
  have hgt : (∑ i ∈ s.filter (fun i => 1 < y i), a i * perronEndpointWeight (y i))
      = ∑ i ∈ s.filter (fun i => 1 < y i), a i := by
    apply Finset.sum_congr rfl
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    simp [perronEndpointWeight, h]
  rw [hgt]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (s.filter (fun i => ¬ 1 < y i))
    (fun i => y i = 1) (fun i => a i * perronEndpointWeight (y i))]
  have hfilter : (s.filter (fun i => ¬ 1 < y i)).filter (fun i => y i = 1)
      = s.filter (fun i => y i = 1) := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · intro h
      have hn : ¬ 1 < y i := by simp [h.2]
      exact ⟨⟨h.1, hn⟩, h.2⟩
  rw [hfilter]
  have heq : (∑ i ∈ s.filter (fun i => y i = 1),
      a i * perronEndpointWeight (y i))
      = (1 / 2 : ℂ) * ∑ i ∈ s.filter (fun i => y i = 1), a i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hieq : y i = 1 := (Finset.mem_filter.mp hi).2
    simp [perronEndpointWeight, hieq, mul_comm]
  have hrest : (∑ i ∈ (s.filter (fun i => ¬ 1 < y i)).filter (fun i => ¬ y i = 1),
      a i * perronEndpointWeight (y i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_filter.mp hi
    have hngt : ¬ 1 < y i := (Finset.mem_filter.mp hi'.1).2
    have hne : y i ≠ 1 := hi'.2
    have hlt : y i < 1 := lt_of_le_of_ne (le_of_not_gt hngt) hne
    simp [perronEndpointWeight, not_lt.mpr hlt.le, hne]
  rw [heq, hrest, add_zero]

set_option maxHeartbeats 800000 in
lemma rectBoundaryAsym_inv_sub_eq_two_pi_I (w : ℂ) {a b T₁ T₂ : ℝ}
    (ha : a < w.re) (hb : w.re < b) (h1 : T₁ < w.im) (h2 : w.im < T₂) :
    rectBoundaryAsym (fun s => 1 / (s - w)) a b T₁ T₂ = (2 * π * I : ℂ) := by
  have hbot : (∫ x : ℝ in a..b, 1 / ((x + T₁ * I) - w))
      = ∫ x : ℝ in (a - w.re)..(b - w.re),
        1 / ((x : ℂ) + ((T₁ - w.im : ℝ) : ℂ) * I) := by
    have h : (fun x : ℝ => 1 / ((x + T₁ * I) - w))
        = (fun x : ℝ => (fun u : ℝ => 1 / ((u : ℂ) + ((T₁ - w.im : ℝ) : ℂ) * I))
          (x - w.re)) := by
      funext x
      congr 1
      apply Complex.ext <;>
        simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im]
    rw [h, intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => 1 / ((u : ℂ) + ((T₁ - w.im : ℝ) : ℂ) * I)) w.re]
  have htop : (∫ x : ℝ in a..b, 1 / ((x + T₂ * I) - w))
      = ∫ x : ℝ in (a - w.re)..(b - w.re),
        1 / ((x : ℂ) + ((T₂ - w.im : ℝ) : ℂ) * I) := by
    have h : (fun x : ℝ => 1 / ((x + T₂ * I) - w))
        = (fun x : ℝ => (fun u : ℝ => 1 / ((u : ℂ) + ((T₂ - w.im : ℝ) : ℂ) * I))
          (x - w.re)) := by
      funext x
      congr 1
      apply Complex.ext <;>
        simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im]
    rw [h, intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => 1 / ((u : ℂ) + ((T₂ - w.im : ℝ) : ℂ) * I)) w.re]
  have hvb : (∫ t : ℝ in T₁..T₂, 1 / ((b + t * I) - w))
      = ∫ t : ℝ in (T₁ - w.im)..(T₂ - w.im),
        1 / ((b : ℂ) - (w.re : ℂ) + (t : ℂ) * I) := by
    have h : (fun t : ℝ => 1 / ((b + t * I) - w))
        = (fun t : ℝ => (fun u : ℝ => 1 / ((b : ℂ) - (w.re : ℂ) + (u : ℂ) * I))
          (t - w.im)) := by
      funext t
      congr 1
      apply Complex.ext <;>
        simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im]
    rw [h, intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => 1 / ((b : ℂ) - (w.re : ℂ) + (u : ℂ) * I)) w.im]
  have hva : (∫ t : ℝ in T₁..T₂, 1 / ((a + t * I) - w))
      = ∫ t : ℝ in (T₁ - w.im)..(T₂ - w.im),
        1 / ((a : ℂ) - (w.re : ℂ) + (t : ℂ) * I) := by
    have h : (fun t : ℝ => 1 / ((a + t * I) - w))
        = (fun t : ℝ => (fun u : ℝ => 1 / ((a : ℂ) - (w.re : ℂ) + (u : ℂ) * I))
          (t - w.im)) := by
      funext t
      congr 1
      apply Complex.ext <;>
        simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im]
    rw [h, intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => 1 / ((a : ℂ) - (w.re : ℂ) + (u : ℂ) * I)) w.im]
  have hshift : rectBoundaryAsym (fun s => 1 / (s - w)) a b T₁ T₂
      = rectBoundaryAsym (fun s => 1 / s) (a - w.re) (b - w.re) (T₁ - w.im) (T₂ - w.im) := by
    simp only [rectBoundaryAsym, Complex.ofReal_sub]
    rw [hbot, htop, hvb, hva]
    simp only [Complex.ofReal_sub]
  rw [hshift]
  exact rectBoundaryAsym_inv_eq_two_pi_I (by linarith) (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 800000 in
lemma rectBoundaryAsym_div_sub_eq_two_pi_I_mul (f : ℂ → ℂ) (w : ℂ) {a b T₁ T₂ : ℝ}
    (ha : a < w.re) (hb : w.re < b) (h1 : T₁ < w.im) (h2 : w.im < T₂)
    (hf : Differentiable ℂ f) :
    rectBoundaryAsym (fun s => f s / (s - w)) a b T₁ T₂ = (2 * π * I : ℂ) * f w := by
  have hne_bot : ∀ x : ℝ, (x : ℂ) + T₁ * I ≠ w := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_top : ∀ x : ℝ, (x : ℂ) + T₂ * I ≠ w := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_right : ∀ t : ℝ, (b : ℂ) + t * I ≠ w := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hne_left : ∀ t : ℝ, (a : ℂ) + t * I ≠ w := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hdsdiff : Differentiable ℂ (dslope f w) := by
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope (s := Set.univ) univ_mem,
      differentiableOn_univ]
    exact hf
  have hds : Continuous (dslope f w) := hdsdiff.continuous
  have hdszero : rectBoundaryAsym (dslope f w) a b T₁ T₂ = 0 := by
    apply rectBoundaryAsym_eq_zero_off_countable _ a b T₁ T₂ ∅ Set.countable_empty
      hdsdiff.continuous.continuousOn
    intro x _
    exact hdsdiff x
  have hbot : (∫ x : ℝ in a..b, f ((x : ℂ) + T₁ * I) / ((x : ℂ) + T₁ * I - w))
      = ∫ x : ℝ in a..b, dslope f w ((x : ℂ) + T₁ * I)
        + f w / ((x : ℂ) + T₁ * I - w) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact div_sub_eq_dslope_add f w (hne_bot x)
  have htop : (∫ x : ℝ in a..b, f ((x : ℂ) + T₂ * I) / ((x : ℂ) + T₂ * I - w))
      = ∫ x : ℝ in a..b, dslope f w ((x : ℂ) + T₂ * I)
        + f w / ((x : ℂ) + T₂ * I - w) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact div_sub_eq_dslope_add f w (hne_top x)
  have hright : (∫ t : ℝ in T₁..T₂, f ((b : ℂ) + t * I) / ((b : ℂ) + t * I - w))
      = ∫ t : ℝ in T₁..T₂, dslope f w ((b : ℂ) + t * I)
        + f w / ((b : ℂ) + t * I - w) := by
    apply intervalIntegral.integral_congr
    intro t _
    exact div_sub_eq_dslope_add f w (hne_right t)
  have hleft : (∫ t : ℝ in T₁..T₂, f ((a : ℂ) + t * I) / ((a : ℂ) + t * I - w))
      = ∫ t : ℝ in T₁..T₂, dslope f w ((a : ℂ) + t * I)
        + f w / ((a : ℂ) + t * I - w) := by
    apply intervalIntegral.integral_congr
    intro t _
    exact div_sub_eq_dslope_add f w (hne_left t)
  have hds_bot : Continuous (fun x : ℝ => dslope f w ((x : ℂ) + T₁ * I)) :=
    hds.comp (by fun_prop)
  have hds_top : Continuous (fun x : ℝ => dslope f w ((x : ℂ) + T₂ * I)) :=
    hds.comp (by fun_prop)
  have hds_right : Continuous (fun t : ℝ => dslope f w ((b : ℂ) + t * I)) :=
    hds.comp (by fun_prop)
  have hds_left : Continuous (fun t : ℝ => dslope f w ((a : ℂ) + t * I)) :=
    hds.comp (by fun_prop)
  have hfw_bot : Continuous (fun x : ℝ => f w / ((x : ℂ) + T₁ * I - w)) :=
    continuous_const.div (by fun_prop) (fun x => sub_ne_zero.mpr (hne_bot x))
  have hfw_top : Continuous (fun x : ℝ => f w / ((x : ℂ) + T₂ * I - w)) :=
    continuous_const.div (by fun_prop) (fun x => sub_ne_zero.mpr (hne_top x))
  have hfw_right : Continuous (fun t : ℝ => f w / ((b : ℂ) + t * I - w)) :=
    continuous_const.div (by fun_prop) (fun t => sub_ne_zero.mpr (hne_right t))
  have hfw_left : Continuous (fun t : ℝ => f w / ((a : ℂ) + t * I - w)) :=
    continuous_const.div (by fun_prop) (fun t => sub_ne_zero.mpr (hne_left t))
  have hcong : rectBoundaryAsym (fun s => f s / (s - w)) a b T₁ T₂
      = rectBoundaryAsym (fun s => dslope f w s + f w / (s - w)) a b T₁ T₂ := by
    simp only [rectBoundaryAsym]
    rw [hbot, htop, hright, hleft]
  have hadd : rectBoundaryAsym (fun s => dslope f w s + f w / (s - w)) a b T₁ T₂
      = rectBoundaryAsym (dslope f w) a b T₁ T₂
        + rectBoundaryAsym (fun s => f w / (s - w)) a b T₁ T₂ := by
    simp only [rectBoundaryAsym]
    rw [intervalIntegral.integral_add (hds_bot.intervalIntegrable a b)
        (hfw_bot.intervalIntegrable a b),
      intervalIntegral.integral_add (hds_top.intervalIntegrable a b)
        (hfw_top.intervalIntegrable a b),
      intervalIntegral.integral_add (hds_right.intervalIntegrable T₁ T₂)
        (hfw_right.intervalIntegrable T₁ T₂),
      intervalIntegral.integral_add (hds_left.intervalIntegrable T₁ T₂)
        (hfw_left.intervalIntegrable T₁ T₂)]
    simp only [smul_add]
    abel
  rw [hcong, hadd, hdszero, zero_add]
  have hscale : rectBoundaryAsym (fun s => f w / (s - w)) a b T₁ T₂
      = f w * rectBoundaryAsym (fun s => 1 / (s - w)) a b T₁ T₂ := by
    simp only [rectBoundaryAsym, div_eq_mul_inv, intervalIntegral.integral_const_mul]
    ring
  rw [hscale, rectBoundaryAsym_inv_sub_eq_two_pi_I w ha hb h1 h2]
  ring

set_option maxHeartbeats 800000 in
lemma rectBoundaryAsym_inv_sub_sq_eq_zero (w : ℂ) {a b T₁ T₂ : ℝ}
    (ha : a < w.re) (hb : w.re < b) (h1 : T₁ < w.im) (h2 : w.im < T₂) :
    rectBoundaryAsym (fun s => 1 / (s - w) ^ 2) a b T₁ T₂ = 0 := by
  have hne_bot : ∀ x : ℝ, (x : ℂ) + T₁ * I ≠ w := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_top : ∀ x : ℝ, (x : ℂ) + T₂ * I ≠ w := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_right : ∀ t : ℝ, (b : ℂ) + t * I ≠ w := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hne_left : ∀ t : ℝ, (a : ℂ) + t * I ≠ w := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  set G : ℂ → ℂ := fun s => -(s - w)⁻¹ with hG
  have hFb : ∀ x : ℝ, HasDerivAt (fun x : ℝ => G ((x : ℂ) + T₁ * I))
      (1 / ((x : ℂ) + T₁ * I - w) ^ 2) x := by
    intro x
    have h1' : HasDerivAt (fun s : ℂ => s + T₁ * I - w) 1 (x : ℂ) :=
      ((hasDerivAt_id' (x := (x : ℂ))).add_const (T₁ * I)).sub_const w
    have h2' := (h1'.inv (sub_ne_zero.mpr (hne_bot x))).neg
    simpa [hG, neg_div] using h2'.comp_ofReal
  have hFt : ∀ x : ℝ, HasDerivAt (fun x : ℝ => G ((x : ℂ) + T₂ * I))
      (1 / ((x : ℂ) + T₂ * I - w) ^ 2) x := by
    intro x
    have h1' : HasDerivAt (fun s : ℂ => s + T₂ * I - w) 1 (x : ℂ) :=
      ((hasDerivAt_id' (x := (x : ℂ))).add_const (T₂ * I)).sub_const w
    have h2' := (h1'.inv (sub_ne_zero.mpr (hne_top x))).neg
    simpa [hG, neg_div] using h2'.comp_ofReal
  have hFr : ∀ t : ℝ, HasDerivAt (fun t : ℝ => G ((b : ℂ) + t * I))
      (I / ((b : ℂ) + t * I - w) ^ 2) t := by
    intro t
    have h1' : HasDerivAt (fun s : ℂ => (b : ℂ) + s * I - w) (1 * I) (t : ℂ) :=
      (((hasDerivAt_id' (x := (t : ℂ))).mul_const I).const_add (b : ℂ)).sub_const w
    have h2' := (h1'.inv (sub_ne_zero.mpr (hne_right t))).neg
    simpa [hG, neg_div] using h2'.comp_ofReal
  have hFl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => G ((a : ℂ) + t * I))
      (I / ((a : ℂ) + t * I - w) ^ 2) t := by
    intro t
    have h1' : HasDerivAt (fun s : ℂ => (a : ℂ) + s * I - w) (1 * I) (t : ℂ) :=
      (((hasDerivAt_id' (x := (t : ℂ))).mul_const I).const_add (a : ℂ)).sub_const w
    have h2' := (h1'.inv (sub_ne_zero.mpr (hne_left t))).neg
    simpa [hG, neg_div] using h2'.comp_ofReal
  have hIb : IntervalIntegrable (fun x : ℝ => 1 / ((x : ℂ) + T₁ * I - w) ^ 2) volume a b :=
    (continuous_const.div (by fun_prop)
      (fun x => pow_ne_zero 2 (sub_ne_zero.mpr (hne_bot x)))).intervalIntegrable a b
  have hIt : IntervalIntegrable (fun x : ℝ => 1 / ((x : ℂ) + T₂ * I - w) ^ 2) volume a b :=
    (continuous_const.div (by fun_prop)
      (fun x => pow_ne_zero 2 (sub_ne_zero.mpr (hne_top x)))).intervalIntegrable a b
  have hIr : IntervalIntegrable (fun t : ℝ => I / ((b : ℂ) + t * I - w) ^ 2) volume T₁ T₂ :=
    (continuous_const.div (by fun_prop)
      (fun t => pow_ne_zero 2 (sub_ne_zero.mpr (hne_right t)))).intervalIntegrable T₁ T₂
  have hIl : IntervalIntegrable (fun t : ℝ => I / ((a : ℂ) + t * I - w) ^ 2) volume T₁ T₂ :=
    (continuous_const.div (by fun_prop)
      (fun t => pow_ne_zero 2 (sub_ne_zero.mpr (hne_left t)))).intervalIntegrable T₁ T₂
  have hbot : (∫ x : ℝ in a..b, 1 / ((x : ℂ) + T₁ * I - w) ^ 2)
      = G ((b : ℂ) + T₁ * I) - G ((a : ℂ) + T₁ * I) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hFb x) hIb
  have htop : (∫ x : ℝ in a..b, 1 / ((x : ℂ) + T₂ * I - w) ^ 2)
      = G ((b : ℂ) + T₂ * I) - G ((a : ℂ) + T₂ * I) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hFt x) hIt
  have hright : I * (∫ t : ℝ in T₁..T₂, 1 / ((b : ℂ) + t * I - w) ^ 2)
      = G ((b : ℂ) + T₂ * I) - G ((b : ℂ) + T₁ * I) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hFr t) hIr
    rw [← intervalIntegral.integral_const_mul]
    rw [show (fun t : ℝ => I * (1 / ((b : ℂ) + t * I - w) ^ 2))
        = (fun t : ℝ => I / ((b : ℂ) + t * I - w) ^ 2) from by funext t; ring]
    exact hftc
  have hleft : I * (∫ t : ℝ in T₁..T₂, 1 / ((a : ℂ) + t * I - w) ^ 2)
      = G ((a : ℂ) + T₂ * I) - G ((a : ℂ) + T₁ * I) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hFl t) hIl
    rw [← intervalIntegral.integral_const_mul]
    rw [show (fun t : ℝ => I * (1 / ((a : ℂ) + t * I - w) ^ 2))
        = (fun t : ℝ => I / ((a : ℂ) + t * I - w) ^ 2) from by funext t; ring]
    exact hftc
  simp only [rectBoundaryAsym, smul_eq_mul]
  rw [hbot, htop, hright, hleft]
  ring

set_option maxHeartbeats 800000 in
lemma rectBoundaryAsym_div_sub_sq_eq_two_pi_I_mul_deriv (f : ℂ → ℂ) (w : ℂ)
    {a b T₁ T₂ : ℝ} (ha : a < w.re) (hb : w.re < b) (h1 : T₁ < w.im) (h2 : w.im < T₂)
    (hf : Differentiable ℂ f) :
    rectBoundaryAsym (fun s => f s / (s - w) ^ 2) a b T₁ T₂
      = (2 * π * I : ℂ) * deriv f w := by
  have hne_bot : ∀ x : ℝ, (x : ℂ) + T₁ * I ≠ w := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_top : ∀ x : ℝ, (x : ℂ) + T₂ * I ≠ w := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_right : ∀ t : ℝ, (b : ℂ) + t * I ≠ w := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hne_left : ∀ t : ℝ, (a : ℂ) + t * I ≠ w := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hdsdiff : Differentiable ℂ (dslope f w) := by
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope (s := Set.univ) univ_mem,
      differentiableOn_univ]
    exact hf
  have hds : Continuous (dslope f w) := hdsdiff.continuous
  have hg_bot : Continuous (fun x : ℝ => dslope f w ((x : ℂ) + T₁ * I) / ((x : ℂ) + T₁ * I - w)) :=
    (hds.comp (by fun_prop)).div (by fun_prop) (fun x => sub_ne_zero.mpr (hne_bot x))
  have hg_top : Continuous (fun x : ℝ => dslope f w ((x : ℂ) + T₂ * I) / ((x : ℂ) + T₂ * I - w)) :=
    (hds.comp (by fun_prop)).div (by fun_prop) (fun x => sub_ne_zero.mpr (hne_top x))
  have hg_right : Continuous (fun t : ℝ => dslope f w ((b : ℂ) + t * I) / ((b : ℂ) + t * I - w)) :=
    (hds.comp (by fun_prop)).div (by fun_prop) (fun t => sub_ne_zero.mpr (hne_right t))
  have hg_left : Continuous (fun t : ℝ => dslope f w ((a : ℂ) + t * I) / ((a : ℂ) + t * I - w)) :=
    (hds.comp (by fun_prop)).div (by fun_prop) (fun t => sub_ne_zero.mpr (hne_left t))
  have hfw_bot : Continuous (fun x : ℝ => f w / ((x : ℂ) + T₁ * I - w) ^ 2) :=
    continuous_const.div (by fun_prop) (fun x => pow_ne_zero 2 (sub_ne_zero.mpr (hne_bot x)))
  have hfw_top : Continuous (fun x : ℝ => f w / ((x : ℂ) + T₂ * I - w) ^ 2) :=
    continuous_const.div (by fun_prop) (fun x => pow_ne_zero 2 (sub_ne_zero.mpr (hne_top x)))
  have hfw_right : Continuous (fun t : ℝ => f w / ((b : ℂ) + t * I - w) ^ 2) :=
    continuous_const.div (by fun_prop) (fun t => pow_ne_zero 2 (sub_ne_zero.mpr (hne_right t)))
  have hfw_left : Continuous (fun t : ℝ => f w / ((a : ℂ) + t * I - w) ^ 2) :=
    continuous_const.div (by fun_prop) (fun t => pow_ne_zero 2 (sub_ne_zero.mpr (hne_left t)))
  have hbot : (∫ x : ℝ in a..b, f ((x : ℂ) + T₁ * I) / ((x : ℂ) + T₁ * I - w) ^ 2)
      = ∫ x : ℝ in a..b, dslope f w ((x : ℂ) + T₁ * I) / ((x : ℂ) + T₁ * I - w)
        + f w / ((x : ℂ) + T₁ * I - w) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x _
    exact div_sub_sq_eq_dslope_add f w (hne_bot x)
  have htop : (∫ x : ℝ in a..b, f ((x : ℂ) + T₂ * I) / ((x : ℂ) + T₂ * I - w) ^ 2)
      = ∫ x : ℝ in a..b, dslope f w ((x : ℂ) + T₂ * I) / ((x : ℂ) + T₂ * I - w)
        + f w / ((x : ℂ) + T₂ * I - w) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x _
    exact div_sub_sq_eq_dslope_add f w (hne_top x)
  have hright : (∫ t : ℝ in T₁..T₂, f ((b : ℂ) + t * I) / ((b : ℂ) + t * I - w) ^ 2)
      = ∫ t : ℝ in T₁..T₂, dslope f w ((b : ℂ) + t * I) / ((b : ℂ) + t * I - w)
        + f w / ((b : ℂ) + t * I - w) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t _
    exact div_sub_sq_eq_dslope_add f w (hne_right t)
  have hleft : (∫ t : ℝ in T₁..T₂, f ((a : ℂ) + t * I) / ((a : ℂ) + t * I - w) ^ 2)
      = ∫ t : ℝ in T₁..T₂, dslope f w ((a : ℂ) + t * I) / ((a : ℂ) + t * I - w)
        + f w / ((a : ℂ) + t * I - w) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t _
    exact div_sub_sq_eq_dslope_add f w (hne_left t)
  have hcong : rectBoundaryAsym (fun s => f s / (s - w) ^ 2) a b T₁ T₂
      = rectBoundaryAsym (fun s => dslope f w s / (s - w) + f w / (s - w) ^ 2) a b T₁ T₂ := by
    simp only [rectBoundaryAsym]
    rw [hbot, htop, hright, hleft]
  have hadd : rectBoundaryAsym (fun s => dslope f w s / (s - w) + f w / (s - w) ^ 2) a b T₁ T₂
      = rectBoundaryAsym (fun s => dslope f w s / (s - w)) a b T₁ T₂
        + rectBoundaryAsym (fun s => f w / (s - w) ^ 2) a b T₁ T₂ := by
    simp only [rectBoundaryAsym]
    rw [intervalIntegral.integral_add (hg_bot.intervalIntegrable a b)
        (hfw_bot.intervalIntegrable a b),
      intervalIntegral.integral_add (hg_top.intervalIntegrable a b)
        (hfw_top.intervalIntegrable a b),
      intervalIntegral.integral_add (hg_right.intervalIntegrable T₁ T₂)
        (hfw_right.intervalIntegrable T₁ T₂),
      intervalIntegral.integral_add (hg_left.intervalIntegrable T₁ T₂)
        (hfw_left.intervalIntegrable T₁ T₂)]
    simp only [smul_add]
    abel
  rw [hcong, hadd, rectBoundaryAsym_div_sub_eq_two_pi_I_mul (dslope f w) w
    ha hb h1 h2 hdsdiff, dslope_same]
  have hscale : rectBoundaryAsym (fun s => f w / (s - w) ^ 2) a b T₁ T₂
      = f w * rectBoundaryAsym (fun s => 1 / (s - w) ^ 2) a b T₁ T₂ := by
    simp only [rectBoundaryAsym, div_eq_mul_inv, intervalIntegral.integral_const_mul]
    ring
  rw [hscale, rectBoundaryAsym_inv_sub_sq_eq_zero w ha hb h1 h2, mul_zero, add_zero]

theorem rectBoundaryAsym_congr (f g : ℂ → ℂ) (a b T₁ T₂ : ℝ)
    (hbot : ∀ x ∈ uIcc a b, f (x + T₁ * I) = g (x + T₁ * I))
    (htop : ∀ x ∈ uIcc a b, f (x + T₂ * I) = g (x + T₂ * I))
    (hright : ∀ t ∈ uIcc T₁ T₂, f (b + t * I) = g (b + t * I))
    (hleft : ∀ t ∈ uIcc T₁ T₂, f (a + t * I) = g (a + t * I)) :
    rectBoundaryAsym f a b T₁ T₂ = rectBoundaryAsym g a b T₁ T₂ := by
  simp only [rectBoundaryAsym]
  rw [intervalIntegral.integral_congr hbot, intervalIntegral.integral_congr htop,
    intervalIntegral.integral_congr hright, intervalIntegral.integral_congr hleft]

theorem rectBoundaryAsym_add (f g : ℂ → ℂ) (a b T₁ T₂ : ℝ)
    (hfb : IntervalIntegrable (fun x : ℝ => f (x + T₁ * I)) volume a b)
    (hft : IntervalIntegrable (fun x : ℝ => f (x + T₂ * I)) volume a b)
    (hfr : IntervalIntegrable (fun t : ℝ => f (b + t * I)) volume T₁ T₂)
    (hfl : IntervalIntegrable (fun t : ℝ => f (a + t * I)) volume T₁ T₂)
    (hgb : IntervalIntegrable (fun x : ℝ => g (x + T₁ * I)) volume a b)
    (hgt : IntervalIntegrable (fun x : ℝ => g (x + T₂ * I)) volume a b)
    (hgr : IntervalIntegrable (fun t : ℝ => g (b + t * I)) volume T₁ T₂)
    (hgl : IntervalIntegrable (fun t : ℝ => g (a + t * I)) volume T₁ T₂) :
    rectBoundaryAsym (f + g) a b T₁ T₂
      = rectBoundaryAsym f a b T₁ T₂ + rectBoundaryAsym g a b T₁ T₂ := by
  simp only [rectBoundaryAsym, Pi.add_apply, smul_eq_mul]
  rw [intervalIntegral.integral_add hfb hgb, intervalIntegral.integral_add hft hgt,
    intervalIntegral.integral_add hfr hgr, intervalIntegral.integral_add hfl hgl]
  ring

theorem rectBoundaryAsym_finset_sum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ)
    (a b T₁ T₂ : ℝ)
    (hb : ∀ i ∈ S, IntervalIntegrable (fun x : ℝ => f i (x + T₁ * I)) volume a b)
    (ht : ∀ i ∈ S, IntervalIntegrable (fun x : ℝ => f i (x + T₂ * I)) volume a b)
    (hr : ∀ i ∈ S, IntervalIntegrable (fun t : ℝ => f i (b + t * I)) volume T₁ T₂)
    (hl : ∀ i ∈ S, IntervalIntegrable (fun t : ℝ => f i (a + t * I)) volume T₁ T₂) :
    rectBoundaryAsym (fun s => ∑ i ∈ S, f i s) a b T₁ T₂
      = ∑ i ∈ S, rectBoundaryAsym (f i) a b T₁ T₂ := by
  simp only [rectBoundaryAsym, smul_eq_mul]
  rw [intervalIntegral.integral_finsetSum (fun i hi => hb i hi),
    intervalIntegral.integral_finsetSum (fun i hi => ht i hi),
    intervalIntegral.integral_finsetSum (fun i hi => hr i hi),
    intervalIntegral.integral_finsetSum (fun i hi => hl i hi),
    Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

/-!
### §2abu — the Appendix B.2 weighted kernel `y^s /(s(s+1))`

Appendix B.2 of the paper (`Goldbach.txt:3663–3672`) derives the weighted Perron formula
`Σ_{n≤X} a_n (1 − n/X) = 1/(2πi) ∫_{(c)} A(s) X^s /(s(s+1)) ds` from the kernel identity
`1/(2πi) ∫_{(c)} y^s /(s(s+1)) ds = max(0, 1 − 1/y)`: the pole at `s = 0` contributes `y^0/1 = 1`
and the pole at `s = −1` contributes `−y^{−1}`, while closing the contour to the *right* for
`y ≤ 1` picks up nothing.  Everything before this section used the *unweighted* kernel `y^s / s`
(B.1); the weighted kernel — the one that actually makes the smooth cut-off `1 − n/X` appear, and
hence the one the reduction chain needs in order to trade the sharp cut for a smooth layer — had not
been constructed anywhere in this repository.

Delivered here, unconditionally and without any new axiom:

* `perronWeightedKernel` and its partial fractions `perronWeightedKernel_eq_sub`;
* `perronNum_negOne`, i.e. `perronNum y (−1) = y⁻¹` for `y > 0`;
* `intervalIntegrable_rectEdges`, the edge-integrability package needed by `rectBoundary_sub`;
* `rectBoundary_perronWeightedKernel_eq`: the **two-pole residue pickup**
  `∮_{∂([a,b]×[-T,T])} y^s/(s(s+1)) ds = 2πi·(1 − 1/y)` for `a < −1 < 0 < b`, `T > 0`, obtained from
  the rectangle Cauchy integral formula applied at `0` and at `−1`;
* `perronWeightedVert`/`perronWeightedHoriz`, `rectBoundary_perronWeightedKernel_decomp` and
  `perronWeightedVert_shift_across_poles`: the **finite contour shift** for the weighted integral —
  right vertical = residue term + left vertical + horizontal segments, with no `T → ∞` limit taken;
* `one_sub_inv_eq_max` / `kernelValue_eq_max`: the residue value is exactly the paper's triangular
  weight `max(0, 1 − n/X)`.

Not done here: the `T → ∞` limit and the vanishing of the horizontal/shifted vertical pieces are
*not* proved (they need decay in `T`, cf. `perronVert_truncation_error` for the unweighted case), and
no Dirichlet-series input is used, so no `a_n` or `A(s)` appears.  The axioms are untouched. -/

/-- **The Appendix B.2 kernel.** The weighted Perron formula of `Goldbach.txt:3663–3672`
(`Σ_{n≤X} a_n(1 − n/X) = 1/(2πi) ∫_{(c)} A(s)X^s/(s(s+1)) ds`) uses the kernel
`s ↦ y^s/(s(s+1))`, whose poles at `s = 0` and `s = −1` produce the triangular weight
`max(0, 1 − 1/y)`.  This module constructs that residue pickup from scratch. -/
def perronWeightedKernel (y : ℝ) (s : ℂ) : ℂ := perronNum y s / (s * (s + 1))

/-- Partial fractions: `y^s/(s(s+1)) = y^s/s − y^s/(s+1)`. -/
lemma perronWeightedKernel_eq_sub {y : ℝ} {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ -1) :
    perronWeightedKernel y s = perronKernel y s - perronNum y s / (s + 1) := by
  have h1 : (s : ℂ) + 1 ≠ 0 := fun h => hs1 (eq_neg_iff_add_eq_zero.mpr h)
  have h2 : (s : ℂ) * (s + 1) ≠ 0 := mul_ne_zero hs0 h1
  unfold perronWeightedKernel perronKernel
  field_simp [hs0, h1, h2]
  ring

/-- `y^{−1} = 1/y` for `y > 0`, at the second pole of the B.2 kernel. -/
lemma perronNum_negOne {y : ℝ} (hy0 : 0 < y) : perronNum y (-1) = (y : ℂ)⁻¹ := by
  have hne : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
  have hlog : Complex.log (y : ℂ) = (Real.log y : ℂ) := by
    refine Complex.ext_iff.mpr ⟨?_, ?_⟩
    · rw [Complex.log_re, norm_real, Real.norm_eq_abs, abs_of_nonneg hy0.le, Complex.ofReal_re]
    · rw [Complex.log_im, Complex.arg_ofReal_of_nonneg hy0.le, Complex.ofReal_im]
  rw [perronNum, neg_mul, one_mul, exp_neg, ← hlog, Complex.exp_log hne]

/-- All four edge integrals of `f` exist once `f` is continuous on the four edge parametrisations. -/
lemma intervalIntegrable_rectEdges {f : ℂ → ℂ} {a b T : ℝ}
    (hb : Continuous fun x : ℝ => f ((x : ℂ) + (-T) * I))
    (ht : Continuous fun x : ℝ => f ((x : ℂ) + T * I))
    (hr : Continuous fun t : ℝ => f ((b : ℂ) + t * I))
    (hl : Continuous fun t : ℝ => f ((a : ℂ) + t * I)) :
    IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (-T) * I)) volume a b ∧
      IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + T * I)) volume a b ∧
      IntervalIntegrable (fun t : ℝ => f ((b : ℂ) + t * I)) volume (-T) T ∧
      IntervalIntegrable (fun t : ℝ => f ((a : ℂ) + t * I)) volume (-T) T :=
  ⟨hb.continuousOn.intervalIntegrable, ht.continuousOn.intervalIntegrable,
    hr.continuousOn.intervalIntegrable, hl.continuousOn.intervalIntegrable⟩

/-- **Rectangle residue pickup for the Appendix B.2 kernel.** If the rectangle `[a,b] × [-T,T]`
contains both poles (`a < −1`, `0 < b`, `T > 0`), its CCW boundary integral of `y^s/(s(s+1))` is
`2πi · (1 − 1/y)`: the residue `y^0/1 = 1` at `s = 0` plus the residue `y^{−1}/(−1) = −1/y` at
`s = −1`.  This is the computation behind `Goldbach.txt:3663–3672`, where the weighted Perron
integral `1/(2πi) ∫_{(c)} A(s)X^s/(s(s+1)) ds` reproduces the triangular weight `max(0, 1 − n/X)`;
no file in this repository had it. -/
theorem rectBoundary_perronWeightedKernel_eq (y : ℝ) (hy0 : 0 < y) {a b T : ℝ}
    (ha : a < -1) (hb : 0 < b) (hT : 0 < T) :
    rectBoundary (perronWeightedKernel y) a b T
      = (2 * π * I : ℂ) * ((1 : ℂ) - (y : ℂ)⁻¹) := by
  -- the four edges avoid both poles
  have hn_bot : ∀ x : ℝ, ((x : ℂ) + (-T) * I) ≠ 0 := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hn_top : ∀ x : ℝ, ((x : ℂ) + T * I) ≠ 0 := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hn_right : ∀ t : ℝ, ((b : ℂ) + t * I) ≠ 0 := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hn_left : ∀ t : ℝ, ((a : ℂ) + t * I) ≠ 0 := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hs_bot : ∀ x : ℝ, ((x : ℂ) + (-T) * I) ≠ -1 := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hs_top : ∀ x : ℝ, ((x : ℂ) + T * I) ≠ -1 := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hs_right : ∀ t : ℝ, ((b : ℂ) + t * I) ≠ -1 := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hs_left : ∀ t : ℝ, ((a : ℂ) + t * I) ≠ -1 := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hd_bot : ∀ x : ℝ, ((x : ℂ) + (-T) * I) + 1 ≠ 0 := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hd_top : ∀ x : ℝ, ((x : ℂ) + T * I) + 1 ≠ 0 := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hd_right : ∀ t : ℝ, ((b : ℂ) + t * I) + 1 ≠ 0 := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hd_left : ∀ t : ℝ, ((a : ℂ) + t * I) + 1 ≠ 0 := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  -- partial fractions on the boundary
  have hcong : rectBoundary (perronWeightedKernel y) a b T
      = rectBoundary (fun s => perronKernel y s - perronNum y s / (s + 1)) a b T :=
    rectBoundary_congr (perronWeightedKernel y)
      (fun s => perronKernel y s - perronNum y s / (s + 1)) a b T
      (fun x _ => perronWeightedKernel_eq_sub (hn_bot x) (hs_bot x))
      (fun x _ => perronWeightedKernel_eq_sub (hn_top x) (hs_top x))
      (fun t _ => perronWeightedKernel_eq_sub (hn_right t) (hs_right t))
      (fun t _ => perronWeightedKernel_eq_sub (hn_left t) (hs_left t))
  -- the eight edge integrals
  have i1 := intervalIntegrable_rectEdges (f := perronKernel y)
    (((continuous_perronNum y).comp (by fun_prop)).div (by fun_prop) hn_bot)
    (((continuous_perronNum y).comp (by fun_prop)).div (by fun_prop) hn_top)
    (((continuous_perronNum y).comp (by fun_prop)).div (by fun_prop) hn_right)
    (((continuous_perronNum y).comp (by fun_prop)).div (by fun_prop) hn_left)
  have i2 := intervalIntegrable_rectEdges (f := fun s => perronNum y s / (s + 1))
    (((continuous_perronNum y).comp (by fun_prop)).div (by fun_prop) hd_bot)
    (((continuous_perronNum y).comp (by fun_prop)).div (by fun_prop) hd_top)
    (((continuous_perronNum y).comp (by fun_prop)).div (by fun_prop) hd_right)
    (((continuous_perronNum y).comp (by fun_prop)).div (by fun_prop) hd_left)
  -- the two residues, from the rectangle Cauchy integral formula
  have ha0 : a < (0 : ℂ).re := by simp; linarith
  have hb0 : (0 : ℂ).re < b := by simp; linarith
  have hT1 : -T < (0 : ℂ).im := by simp; linarith
  have hT2 : (0 : ℂ).im < T := by simp; linarith
  have ha_1 : a < (-1 : ℂ).re := by simp; linarith
  have hb_1 : (-1 : ℂ).re < b := by simp; linarith
  have hT1' : -T < (-1 : ℂ).im := by simp; linarith
  have hT2' : (-1 : ℂ).im < T := by simp; linarith
  have hA : rectBoundary (fun s : ℂ => perronNum y s / (s - 0)) a b T
      = (2 * π * I : ℂ) * perronNum y 0 :=
    rectBoundary_div_sub_eq_two_pi_I_mul (perronNum y) (0 : ℂ) ha0 hb0 hT1 hT2
      (differentiable_perronNum y)
  have hB : rectBoundary (fun s : ℂ => perronNum y s / (s - (-1))) a b T
      = (2 * π * I : ℂ) * perronNum y (-1) :=
    rectBoundary_div_sub_eq_two_pi_I_mul (perronNum y) (-1 : ℂ) ha_1 hb_1 hT1' hT2'
      (differentiable_perronNum y)
  have hA2 : rectBoundary (perronKernel y) a b T = (2 * π * I : ℂ) := by
    have hf : (fun s : ℂ => perronNum y s / (s - 0)) = perronKernel y := by
      funext s
      simp [perronKernel, sub_zero]
    rw [← hf, hA, perronNum_zero, mul_one]
  have hB2 : rectBoundary (fun s => perronNum y s / (s + 1)) a b T = (2 * π * I : ℂ) * (y : ℂ)⁻¹ := by
    have hf : (fun s : ℂ => perronNum y s / (s - (-1))) = fun s => perronNum y s / (s + 1) := by
      funext s
      simp [sub_neg_eq_add]
    rw [← hf, hB, perronNum_negOne hy0]
  have hsub : (fun s : ℂ => perronKernel y s - perronNum y s / (s + 1))
      = perronKernel y - fun s : ℂ => perronNum y s / (s + 1) := rfl
  rw [hcong, hsub, rectBoundary_sub (perronKernel y) (fun s => perronNum y s / (s + 1)) a b T
    i1.1 i1.2.1 i1.2.2.1 i1.2.2.2 i2.1 i2.2.1 i2.2.2.1 i2.2.2.2, hA2, hB2]
  ring

/-- Vertical and horizontal pieces of the B.2 kernel, mirroring `perronVert`/`perronHoriz`. -/
def perronWeightedVert (y : ℝ) (c T : ℝ) : ℂ :=
  I • ∫ t : ℝ in (-T)..T, perronWeightedKernel y (c + t * I)

def perronWeightedHoriz (y : ℝ) (h a b : ℝ) : ℂ :=
  ∫ x : ℝ in a..b, perronWeightedKernel y (x + h * I)

/-- The rectangle boundary integral of the B.2 kernel as bottom − top + right − left. -/
theorem rectBoundary_perronWeightedKernel_decomp (y : ℝ) {a b T : ℝ} :
    rectBoundary (perronWeightedKernel y) a b T
      = perronWeightedHoriz y (-T) a b - perronWeightedHoriz y T a b
        + perronWeightedVert y b T - perronWeightedVert y a T := by
  simp only [rectBoundary, perronWeightedVert, perronWeightedHoriz, Complex.ofReal_neg, smul_eq_mul]

/-- **Contour shift for the weighted (Appendix B.2) Perron integral.** For `a < −1 < 0 < c` and
`T > 0`, the vertical integral of `y^s/(s(s+1))` at abscissa `c` differs from the two-pole residue
term `2πi·(1 − 1/y)` by the left vertical integral at `a` plus the two horizontal segments.  This is
the finite identity that makes the paper's `(1 − n/X)`-weighting rigorous without letting `T → ∞`. -/
theorem perronWeightedVert_shift_across_poles (y : ℝ) (hy0 : 0 < y) {a c : ℝ} (ha : a < -1)
    (hc : 0 < c) (T : ℝ) (hT : 0 < T) :
    perronWeightedVert y c T - (2 * π * I : ℂ) * ((1 : ℂ) - (y : ℂ)⁻¹)
      = perronWeightedVert y a T + perronWeightedHoriz y T a c
        - perronWeightedHoriz y (-T) a c := by
  have h : rectBoundary (perronWeightedKernel y) a c T
      = (2 * π * I : ℂ) * ((1 : ℂ) - (y : ℂ)⁻¹) :=
    rectBoundary_perronWeightedKernel_eq y hy0 ha hc hT
  have hrect : rectBoundary (perronWeightedKernel y) a c T =
      perronWeightedHoriz y (-T) a c - perronWeightedHoriz y T a c
        + perronWeightedVert y c T - perronWeightedVert y a T := by
    simp only [rectBoundary, perronWeightedVert, perronWeightedHoriz, Complex.ofReal_neg, smul_eq_mul]
  rw [hrect] at h
  linear_combination h

/-- **The triangular weight, exactly as in Appendix B.2.** For `y > 0` the residue value `1 − 1/y`
is `max(0, 1 − 1/y)`: it is `0` when `y ≤ 1`, which is why closing the contour to the right for
`n > X` kills those terms. -/
lemma one_sub_inv_eq_max (y : ℝ) (hy0 : 0 < y) :
    (if (1 : ℝ) ≤ y then (1 : ℝ) - 1 / y else 0) = max 0 (1 - 1 / y) := by
  by_cases h : (1 : ℝ) ≤ y
  · rw [if_pos h, max_eq_right]
    have h1 : (1 : ℝ) / y ≤ 1 := by
      have := one_div_le_one_div hy0 zero_lt_one |>.mpr h
      simpa using this
    linarith
  · rw [if_neg h, max_eq_left]
    have h1 : (1 : ℝ) ≤ 1 / y := by
      have := one_div_le_one_div zero_lt_one hy0 |>.mpr (by linarith : y ≤ 1)
      simpa using this
    linarith

/-- **The paper's kernel value** `max(0, 1 − n/X)` (`Goldbach.txt:3670`), with `y = X/n`. -/
lemma kernelValue_eq_max (X n : ℝ) (hX : 0 < X) :
    (if n ≤ X then (1 : ℝ) - n / X else 0) = max 0 (1 - n / X) := by
  by_cases h : n ≤ X
  · rw [if_pos h, max_eq_right]
    have h1 : n / X ≤ (1 : ℝ) := (div_le_one hX).mpr h
    linarith
  · rw [if_neg h, max_eq_left]
    have h1 : (1 : ℝ) ≤ n / X := (one_le_div hX).mpr (by linarith)
    linarith

/-!
### §2abv — the size of the two ends of the Appendix B.2 shifted contour

§2abu produced the *identity*
`perronWeightedVert y c T − 2πi(1 − 1/y) = perronWeightedVert y a T + perronWeightedHoriz y T a c −
perronWeightedHoriz y (−T) a c`, i.e. the weighted Perron integral on the line `Re s = c` equals the
two-pole residue plus what is left over.  The paper (Appendix B.2/B.3) then declares the leftovers
"small" and lets `a → −∞`, `T → ∞`.  No file here bounded them for the weighted kernel, so the
identity could not be turned into an estimate.  This section supplies the estimates, at finite `T`,
as norms.

Delivered here, unconditionally and without any new axiom:

* `perronNum_norm_eq_rpow` — `‖perronNum y s‖ = y ^ (s.re)` for `y > 0`: the oscillation in `Im s`
  is norm-free (the same computation as `norm_perronNum_eq_rpow` in `PerronTypeIReduction`, restated
  here because that file cannot be imported from this one);
* `norm_perronWeightedKernel_eq` — exact modulus off the two poles;
* `norm_perronWeightedKernel_left_le` / `norm_perronWeightedVert_left_le` — on `Re s = a < −1` the
  kernel is `≤ y^a/((-a)(-a-1))`, so the whole left segment is `≤ 2T·y^a/((-a)(-a-1))`: **quadratic**
  decay in `|a|`, this is the `a → −∞` closing-to-the-left cost the paper only asserts;
* `norm_perronWeightedKernel_horiz_le` / `norm_perronWeightedHoriz_le` — on `Im s = T ≠ 0` the kernel
  is `≤ y^x/T²`, so a horizontal segment is `≤ (b − a)·max(y^a, y^b)/T²`;
* `perronWeightedHoriz_tendsto_zero` — hence the horizontal segments really do tend to `0` as
  `T → ∞`: the first genuine limit theorem of the Perron-contour chain here that does not rest on a
  truncation axiom;
* `rpow_le_max_endpoints` — the endpoint-maximum bookkeeping for `y^x` (increasing if `1 ≤ y`,
  decreasing otherwise), needed because `y = X/n` straddles `1` as `n` crosses `X`;
* `norm_perronWeightedVert_shift_le` — the single displayed error bound
  `‖perronWeightedVert y c T − 2πi(1 − 1/y)‖ ≤ 2T·y^a/((-a)(-a-1)) + 2(c−a)·max(y^a,y^c)/T²`.

Not done here: the left segment bound still carries a factor `T`, so it vanishes as `a → −∞` but not
as `T → ∞`, and the two limits are therefore not packaged into one statement; and no Dirichlet series
`Σ a_n n^{−s}` is summed against these bounds — that interchange is where a real hypothesis (absolute
convergence on the line, or a finite sum) has to enter.  The axioms are untouched. -/

/-- The imaginary part of `s` contributes nothing to the modulus of the Perron numerator: for
`y > 0`, `‖perronNum y s‖ = y ^ (s.re)` (a real power). -/
lemma perronNum_norm_eq_rpow (y : ℝ) (hy0 : 0 < y) (s : ℂ) : ‖perronNum y s‖ = y ^ s.re := by
  unfold perronNum
  rw [Complex.norm_exp]
  have he : (s * (Real.log y : ℂ)).re = s.re * Real.log y := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [he, mul_comm, ← Real.rpow_def_of_pos hy0]

/-- Exact modulus of the weighted kernel off its two poles. -/
lemma norm_perronWeightedKernel_eq (y : ℝ) (hy0 : 0 < y) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ -1) :
    ‖perronWeightedKernel y s‖ = y ^ s.re / (‖s‖ * ‖s + 1‖) := by
  have h1 : (s : ℂ) + 1 ≠ 0 := fun h => hs1 (eq_neg_of_add_eq_zero_left h)
  have h2 : (s : ℂ) * (s + 1) ≠ 0 := mul_ne_zero hs0 h1
  unfold perronWeightedKernel
  rw [norm_div, norm_mul, perronNum_norm_eq_rpow y hy0 s]

/-- `y^x` on a segment is at most the larger of its endpoint values (increasing if `1 ≤ y`,
decreasing otherwise). -/
lemma rpow_le_max_endpoints {y a b x : ℝ} (hy0 : 0 < y) (hx : x ∈ Set.Icc a b) :
    y ^ x ≤ max (y ^ a) (y ^ b) := by
  rcases le_total 1 y with h1 | h1
  · exact (Real.rpow_le_rpow_of_exponent_le h1 hx.2).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_exponent_ge hy0 h1 hx.1).trans (le_max_left _ _)

/-- **Left-line decay, the `a → -∞` cost of Appendix B.2.** On `Re s = a < -1` the two poles `0` and
`-1` sit at horizontal distance `-a` and `-a - 1`, so the weighted kernel is bounded by
`y ^ a / ((-a)·(-a-1))`: quadratic decay in `|a|`, times the factor `y^a` which itself decays when
`y > 1`. -/
lemma norm_perronWeightedKernel_left_le (y : ℝ) (hy0 : 0 < y) {a : ℝ} (ha : a < -1) (t : ℝ) :
    ‖perronWeightedKernel y (a + t * I)‖ ≤ y ^ a / ((-a) * (-a - 1)) := by
  have ha0 : a < 0 := by linarith
  have ha1 : a + 1 < 0 := by linarith
  have hn0 : (a : ℂ) + t * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hn1 : (a : ℂ) + t * I ≠ -1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs1 : ((a : ℂ) + t * I) + 1 ≠ 0 := fun h => hn1 (eq_neg_of_add_eq_zero_left h)
  have hr : ((a : ℂ) + t * I).re = a := by
    simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re]
  have hre : ((a : ℂ) + t * I + 1).re = a + 1 := by
    simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re]
  have h1 : (-a : ℝ) ≤ ‖(a : ℂ) + t * I‖ := by
    have := Complex.abs_re_le_norm ((a : ℂ) + t * I)
    rw [hr, abs_of_neg ha0] at this
    exact this
  have h2 : (-a - 1 : ℝ) ≤ ‖(a : ℂ) + t * I + 1‖ := by
    have := Complex.abs_re_le_norm ((a : ℂ) + t * I + 1)
    rw [hre, abs_of_neg ha1] at this
    linarith
  have hden : (0 : ℝ) < (-a) * (-a - 1) := mul_pos (by linarith) (by linarith)
  rw [norm_perronWeightedKernel_eq y hy0 hn0 hn1, hr]
  refine div_le_div_of_nonneg_left (Real.rpow_nonneg (le_of_lt hy0) a) hden ?_
  exact mul_le_mul h1 h2 (by linarith) (norm_nonneg _)

/-- **Horizontal-line decay.** On `Im s = T ≠ 0` both poles are at distance at least `|T|`, so
`‖perronWeightedKernel y (x + iT)‖ ≤ y ^ x / T²` — the `O(1/T²)` decay that makes the two joining
horizontal segments of the shifted contour vanish as `T → ∞`. -/
lemma norm_perronWeightedKernel_horiz_le (y : ℝ) (hy0 : 0 < y) {T : ℝ} (hT : T ≠ 0) (x : ℝ) :
    ‖perronWeightedKernel y (x + T * I)‖ ≤ y ^ x / (T * T) := by
  have hn0 : (x : ℂ) + T * I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; exact hT this
  have hn1 : (x : ℂ) + T * I ≠ -1 := by
    intro h; have := congrArg Complex.im h; simp at this; exact hT this
  have he : ((x : ℂ) + T * I).im = T := by
    simp [Complex.add_im, Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_im]
  have he1 : ((x : ℂ) + T * I + 1).im = T := by
    rw [add_comm ((x : ℂ) + T * I) 1]
    simp [Complex.add_im, Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_im]
  have him : |(T : ℝ)| ≤ ‖(x : ℂ) + T * I‖ := by
    have h := Complex.abs_im_le_norm ((x : ℂ) + T * I)
    rwa [he] at h
  have him1 : |(T : ℝ)| ≤ ‖(x : ℂ) + T * I + 1‖ := by
    have h := Complex.abs_im_le_norm ((x : ℂ) + T * I + 1)
    rwa [he1] at h
  have hr : ((x : ℂ) + T * I).re = x := by
    simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re]
  have hT2 : (0 : ℝ) < T * T := mul_self_pos.mpr hT
  rw [norm_perronWeightedKernel_eq y hy0 hn0 hn1, hr]
  refine div_le_div_of_nonneg_left (Real.rpow_nonneg (le_of_lt hy0) x) hT2 ?_
  calc (T : ℝ) * T = |T| * |T| := by rw [abs_mul_abs_self]
    _ ≤ ‖(x : ℂ) + T * I‖ * ‖(x : ℂ) + T * I + 1‖ :=
      mul_le_mul him him1 (abs_nonneg T) (norm_nonneg _)

/-- **Horizontal segment bound for the weighted kernel**: `‖∫_a^b y^{x+iT}/((x+iT)(x+1+iT)) dx‖ ≤
(b - a) · max (y^a) (y^b) / T²`. -/
theorem norm_perronWeightedHoriz_le (y : ℝ) (hy0 : 0 < y) {T a b : ℝ} (hT : T ≠ 0)
    (hab : a ≤ b) :
    ‖perronWeightedHoriz y T a b‖ ≤ (b - a) * max (y ^ a) (y ^ b) / (T * T) := by
  have hT2 : (0 : ℝ) < T * T := mul_self_pos.mpr hT
  have hg : IntervalIntegrable (fun _ : ℝ => max (y ^ a) (y ^ b) / (T * T)) volume a b :=
    (continuous_const : Continuous (fun _ : ℝ => max (y ^ a) (y ^ b) / (T * T))).intervalIntegrable a b
  simp only [perronWeightedHoriz]
  calc _ ≤ ∫ x : ℝ in a..b, max (y ^ a) (y ^ b) / (T * T) :=
      intervalIntegral.norm_integral_le_of_norm_le hab
        (Eventually.of_forall (fun x hx => by
          refine (norm_perronWeightedKernel_horiz_le y hy0 hT x).trans ?_
          gcongr
          exact rpow_le_max_endpoints hy0 (Set.Ioc_subset_Icc_self hx))) hg
    _ = (b - a) * max (y ^ a) (y ^ b) / (T * T) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

/-- **The weighted horizontal segments vanish as `T → ∞`** (Appendix B.3 truncation, weighted case):
the `1/T²` decay of the double pole gives a genuine limit, with no hypothesis on `y` beyond `y > 0`
and no hypothesis relating `y` to the segment. -/
theorem perronWeightedHoriz_tendsto_zero (y : ℝ) (hy0 : 0 < y) {a b : ℝ} (hab : a ≤ b) :
    Filter.Tendsto (fun T : ℝ => perronWeightedHoriz y T a b) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq : Filter.Tendsto (fun T : ℝ => T * T) Filter.atTop Filter.atTop := by
    refine tendsto_atTop_atTop.mpr (fun b => ⟨max 1 (b + 1), fun x hx => ?_⟩)
    have h1 : (1 : ℝ) ≤ x := le_trans (le_max_left 1 (b + 1)) hx
    have hxb : (b : ℝ) + 1 ≤ x := le_trans (le_max_right 1 (b + 1)) hx
    have hpos : (0 : ℝ) ≤ x := le_trans (le_of_lt zero_lt_one) h1
    have hxx : (x : ℝ) ≤ x * x := by simpa using mul_le_mul_of_nonneg_right h1 hpos
    linarith
  have hC : Filter.Tendsto
      (fun T : ℝ => ((b - a) * max (y ^ a) (y ^ b) : ℝ) / (T * T)) Filter.atTop (nhds 0) :=
    hsq.const_div_atTop _
  refine squeeze_zero' (eventually_atTop.mpr ⟨0, fun _ _ => norm_nonneg _⟩) ?_ hC
  exact eventually_atTop.mpr ⟨1, fun T hT =>
    norm_perronWeightedHoriz_le y hy0 (by positivity : (T : ℝ) ≠ 0) hab⟩

/-- **Left vertical segment bound**: `‖perronWeightedVert y a T‖ ≤ 2T·y^a/((-a)(-a-1))` for `a < -1`,
`T > 0` — the cost of sliding the line of integration to the left at finite truncation height. -/
theorem norm_perronWeightedVert_left_le (y : ℝ) (hy0 : 0 < y) {a T : ℝ} (ha : a < -1) (hT : 0 < T) :
    ‖perronWeightedVert y a T‖ ≤ (2 * T) * y ^ a / ((-a) * (-a - 1)) := by
  have hle : -T ≤ T := by linarith
  have hg : IntervalIntegrable (fun _ : ℝ => y ^ a / ((-a) * (-a - 1))) volume (-T) T :=
    (continuous_const : Continuous (fun _ : ℝ => y ^ a / ((-a) * (-a - 1)))).intervalIntegrable (-T) T
  simp only [perronWeightedVert, smul_eq_mul]
  calc _ = ‖∫ t : ℝ in (-T)..T, perronWeightedKernel y (↑a + t * I)‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ ∫ t : ℝ in (-T)..T, y ^ a / ((-a) * (-a - 1)) :=
        intervalIntegral.norm_integral_le_of_norm_le hle
          (Eventually.of_forall (fun t _ => norm_perronWeightedKernel_left_le y hy0 ha t)) hg
    _ = ((T : ℝ) - -T) * (y ^ a / ((-a) * (-a - 1))) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
    _ = (2 * T) * y ^ a / ((-a) * (-a - 1)) := by ring

/-- **Weighted truncated Perron error** (Appendix B.2 and B.3 combined): for `y > 0`, `a < -1 < 0 < c`,
`T > 0`, the weighted vertical Perron integral at `c` differs from the two-pole residue
`2πi·(1 - 1/y)` by at most the left vertical segment plus the two horizontal segments,
`≤ 2T·y^a/((-a)(-a-1)) + 2(c-a)·max(y^a,y^c)/T²`. Both error terms are explicit, and the second one
tends to `0` as `T → ∞`. -/
theorem norm_perronWeightedVert_shift_le (y : ℝ) (hy0 : 0 < y) {a c : ℝ} (ha : a < -1) (hc : 0 < c)
    (T : ℝ) (hT : 0 < T) :
    ‖perronWeightedVert y c T - (2 * π * I : ℂ) * ((1 : ℂ) - (↑y : ℂ)⁻¹)‖ ≤
      (2 * T) * y ^ a / ((-a) * (-a - 1)) + 2 * ((c - a) * max (y ^ a) (y ^ c) / (T * T)) := by
  have hac : a ≤ c := by linarith
  have h1 := norm_perronWeightedVert_left_le y hy0 ha hT
  have h2 := norm_perronWeightedHoriz_le y hy0 hT.ne' hac
  have h3 := norm_perronWeightedHoriz_le y hy0 (neg_ne_zero.mpr hT.ne') hac
  rw [neg_mul_neg] at h3
  rw [perronWeightedVert_shift_across_poles y hy0 ha hc T hT]
  calc _ ≤ ‖perronWeightedVert y a T‖ + ‖perronWeightedHoriz y T a c‖ +
          ‖perronWeightedHoriz y (-T) a c‖ := by
        have A := norm_add_le (perronWeightedVert y a T + perronWeightedHoriz y T a c)
          (-perronWeightedHoriz y (-T) a c)
        have B := norm_add_le (perronWeightedVert y a T) (perronWeightedHoriz y T a c)
        have C := norm_neg (perronWeightedHoriz y (-T) a c)
        show ‖(perronWeightedVert y a T + perronWeightedHoriz y T a c) +
            -perronWeightedHoriz y (-T) a c‖ ≤ _
        linarith
    _ ≤ ((2 * T) * y ^ a / ((-a) * (-a - 1)) +
          (c - a) * max (y ^ a) (y ^ c) / (T * T)) +
        (c - a) * max (y ^ a) (y ^ c) / (T * T) :=
      add_le_add (add_le_add h1 h2) h3
    _ = (2 * T) * y ^ a / ((-a) * (-a - 1)) +
        2 * ((c - a) * max (y ^ a) (y ^ c) / (T * T)) := by ring

/-!
### §2abw — the summed (Dirichlet-polynomial) Appendix B.1/B.2 kernel

Paper target (`Goldbach.txt:3663–3672`, Appendix B.1 + B.2): for a finitely supported sequence
`a : ℕ → ℂ`, `X > 0` and `D(s) = Σ_{n ≤ N} a_n n^{−s}`,

    Σ_{n ≤ N} a_n · max(0, 1 − n/X) = 1/(2πi) ∫_{(c)} X^s D(s) / (s(s+1)) ds.

Delivered here:
* `perronNum_mul_of_pos` / `perronNum_div` / `perronNum_one_of_pos`: the exponential laws
  `(y z)^s = y^s z^s`, `(y/z)^s = y^s z^{−s}`, `y^1 = y` for `y, z > 0` — the step that replaces
  `(X/n)^s` by `X^s · n^{−s}`, which is what makes a Dirichlet polynomial appear at all.
* `perronDirichlet`, its exact values at `s = 0` and `s = −1`, and whole-ness
  (`differentiable_perronDirichlet`, `continuous_perronDirichlet`).
* `perronWeightedDirichletKernel` = `X^s D(s)/(s(s+1))`, with partial fractions
  (`perronWeightedDirichletKernel_eq_sub`) and `perronWeightedDirichletKernel_eq_sum`: the summed
  kernel is the `a_n`-weighted sum of the §2abu single-term kernels.  The sum is finite, so no
  convergence hypothesis on `a` is needed — and none is claimed.
* `intervalIntegrable_rectEdges_div_id` / `intervalIntegrable_rectEdges_div_add_one`: reusable
  eight-edge integrability bundles for a continuous numerator.
* `rectBoundary_perronWeightedDirichletKernel_eq`: the two-pole rectangle pickup
  `∮ X^s D(s)/(s(s+1)) ds = 2πi · (Σ a_n − X^{−1} Σ n a_n) = 2πi · Σ a_n (1 − n/X)`.
* `perronWeightedDirichletVert` / `perronWeightedDirichletHoriz`, the boundary decomposition
  `rectBoundary_perronWeightedDirichletKernel_decomp`, and the finite contour shift
  `perronWeightedDirichletVert_shift_across_poles`.

Not done here: the sum of the four edge *integrals* is not yet identified with the integral of the
`a_n`-sum (that needs `intervalIntegral.integral_finsetSum` plus per-edge integrability, i.e.
`Σ A n • perronWeightedVert (X/n) c T = perronWeightedDirichletVert X N A c T`); no `T → ∞` limit
and no `a → −∞` limit is taken for the summed kernel; no size bound for the summed left vertical is
proved (it grows like `Σ |a_n| (X/n)^a`).  The paper states no hypothesis on `a_n` anywhere in
Appendix B, so none is assumed here either — that silence is recorded in
`AUDIT_ASSUMPTIONS.md` rather than filled in by invention.  `Vmin_31_perron_axiom` (and every other
retained axiom) is untouched.
-/

/-- `perronNum` turns multiplication into addition of exponents: `(y z) ^ s = y ^ s · z ^ s`. -/
lemma perronNum_mul_of_pos (y z : ℝ) (hy : 0 < y) (hz : 0 < z) (s : ℂ) :
    perronNum (y * z) s = perronNum y s * perronNum z s := by
  unfold perronNum
  rw [Real.log_mul (ne_of_gt hy) (ne_of_gt hz), Complex.ofReal_add, mul_add,
    Complex.exp_add]

/-- `(X/n)^s = X^s · n^{−s}`: the step that turns the paper's `A(s) X^s` into a Dirichlet
polynomial (Appendix B.1). -/
lemma perronNum_div (y z : ℝ) (hy : 0 < y) (hz : 0 < z) (s : ℂ) :
    perronNum (y / z) s = perronNum y s * perronNum z (-s) := by
  unfold perronNum
  have hneg : (-s) * (Real.log z : ℂ) = -(s * (Real.log z : ℂ)) := by ring
  rw [Real.log_div (ne_of_gt hy) (ne_of_gt hz), Complex.ofReal_sub, mul_sub, Complex.exp_sub,
    div_eq_mul_inv, ← Complex.exp_neg, hneg]

/-- `y ^ 1 = y` in the `perronNum` encoding, for `y > 0` — the value the second residue reads off. -/
lemma perronNum_one_of_pos (y : ℝ) (hy : 0 < y) : perronNum y 1 = (y : ℂ) := by
  unfold perronNum
  rw [one_mul, Complex.ofReal_log (le_of_lt hy), Complex.exp_log (by exact_mod_cast hy.ne')]

/-- The Dirichlet polynomial of a finitely supported sequence, in the `perronNum` encoding:
`D(s) = Σ_{1 ≤ n ≤ N} a_n n^{−s}`. -/
def perronDirichlet (N : ℕ) (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, a n * perronNum (n : ℝ) (-s)

lemma perronDirichlet_zero (N : ℕ) (a : ℕ → ℂ) :
    perronDirichlet N a 0 = ∑ n ∈ Finset.Icc 1 N, a n := by
  unfold perronDirichlet
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [neg_zero, perronNum_zero, mul_one]

lemma perronDirichlet_negOne (N : ℕ) (a : ℕ → ℂ) :
    perronDirichlet N a (-1) = ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) := by
  unfold perronDirichlet
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hn1 : (0 : ℕ) < n := (Finset.mem_Icc.mp hn).1
  rw [neg_neg, perronNum_one_of_pos (n : ℝ) (Nat.cast_pos.mpr hn1)]
  simp

lemma differentiable_perronDirichlet (N : ℕ) (a : ℕ → ℂ) :
    Differentiable ℂ (perronDirichlet N a) := by
  classical
  have h : (∑ n ∈ Finset.Icc 1 N, fun s : ℂ => a n * perronNum (n : ℝ) (-s))
      = perronDirichlet N a := by
    funext s
    simp [perronDirichlet]
  rw [← h]
  refine Differentiable.sum (fun n _ => ?_)
  exact (differentiable_perronNum (n : ℝ)).comp differentiable_neg |>.const_mul _

lemma continuous_perronDirichlet (N : ℕ) (a : ℕ → ℂ) : Continuous (perronDirichlet N a) :=
  (differentiable_perronDirichlet N a).continuous

/-- The numerator `s ↦ X^s D(s)` of the Appendix B.1 integrand. -/
def perronDirichletNumerator (X : ℝ) (N : ℕ) (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  perronNum X s * perronDirichlet N a s

lemma perronDirichletNumerator_apply (X : ℝ) (N : ℕ) (a : ℕ → ℂ) (s : ℂ) :
    perronDirichletNumerator X N a s = perronNum X s * perronDirichlet N a s := rfl

lemma differentiable_perronDirichletNumerator (X : ℝ) (N : ℕ) (a : ℕ → ℂ) :
    Differentiable ℂ (perronDirichletNumerator X N a) :=
  (differentiable_perronNum X).mul (differentiable_perronDirichlet N a)

/-- The Appendix B.1/B.2 integrand for a finitely supported sequence: `X^s D(s) /(s(s+1))`. -/
def perronWeightedDirichletKernel (X : ℝ) (N : ℕ) (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  perronDirichletNumerator X N a s / (s * (s + 1))

/-- Partial fractions for the summed kernel. -/
lemma perronWeightedDirichletKernel_eq_sub (X : ℝ) (N : ℕ) (a : ℕ → ℂ) {s : ℂ}
    (hs0 : s ≠ 0) (hs1 : s ≠ -1) :
    perronWeightedDirichletKernel X N a s
      = perronDirichletNumerator X N a s / s - perronDirichletNumerator X N a s / (s + 1) := by
  have h1 : s + 1 ≠ 0 := fun h => hs1 (eq_neg_of_add_eq_zero_left h)
  have h2 : s * (s + 1) ≠ 0 := mul_ne_zero hs0 h1
  unfold perronWeightedDirichletKernel perronDirichletNumerator
  field_simp [hs0, h1, h2]
  ring

/-- **Kernel sum identity.** Summing the single-term weighted kernels of §2abu against `a_n`
produces the Dirichlet-polynomial kernel, pointwise off the two poles — the algebraic half of
Appendix B.1, with no convergence hypothesis because the sum is finite. -/
lemma perronWeightedDirichletKernel_eq_sum (X : ℝ) (hX : 0 < X) (N : ℕ) (a : ℕ → ℂ) (s : ℂ) :
    ∑ n ∈ Finset.Icc 1 N, a n * perronWeightedKernel (X / (n : ℝ)) s
      = perronWeightedDirichletKernel X N a s := by
  have key (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      a n * perronWeightedKernel (X / (n : ℝ)) s
        = perronNum X s * (a n * perronNum (n : ℝ) (-s)) / (s * (s + 1)) := by
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((Finset.mem_Icc.mp hn).1)
    unfold perronWeightedKernel
    rw [perronNum_div X (n : ℝ) hX hn0]
    simp only [div_eq_mul_inv, mul_assoc, mul_left_comm]
  rw [Finset.sum_congr rfl (fun n hn => key n hn)]
  unfold perronWeightedDirichletKernel perronDirichletNumerator perronDirichlet
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]

/-- **Edge integrability for `s ↦ f s / s`.** -/
lemma intervalIntegrable_rectEdges_div_id {f : ℂ → ℂ} {a b T : ℝ} (hf : Continuous f)
    (hb0 : ∀ x : ℝ, ((x : ℂ) + (-T) * I) ≠ 0) (ht0 : ∀ x : ℝ, ((x : ℂ) + T * I) ≠ 0)
    (hr0 : ∀ t : ℝ, ((b : ℂ) + t * I) ≠ 0) (hl0 : ∀ t : ℝ, ((a : ℂ) + t * I) ≠ 0) :
    IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (-T) * I) / ((x : ℂ) + (-T) * I)) volume a b ∧
      IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + T * I) / ((x : ℂ) + T * I)) volume a b ∧
      IntervalIntegrable (fun t : ℝ => f ((b : ℂ) + t * I) / ((b : ℂ) + t * I)) volume (-T) T ∧
      IntervalIntegrable (fun t : ℝ => f ((a : ℂ) + t * I) / ((a : ℂ) + t * I)) volume (-T) T := by
  have e1 : Continuous fun x : ℝ => (x : ℂ) + (-T) * I := by fun_prop
  have e2 : Continuous fun x : ℝ => (x : ℂ) + T * I := by fun_prop
  have e3 : Continuous fun t : ℝ => (b : ℂ) + t * I := by fun_prop
  have e4 : Continuous fun t : ℝ => (a : ℂ) + t * I := by fun_prop
  exact intervalIntegrable_rectEdges (f := fun s => f s / s) (hf.comp e1 |>.div e1 hb0)
    (hf.comp e2 |>.div e2 ht0) (hf.comp e3 |>.div e3 hr0) (hf.comp e4 |>.div e4 hl0)

/-- **Edge integrability for `s ↦ f s / (s + 1)`.** -/
lemma intervalIntegrable_rectEdges_div_add_one {f : ℂ → ℂ} {a b T : ℝ} (hf : Continuous f)
    (hb1 : ∀ x : ℝ, ((x : ℂ) + (-T) * I) + 1 ≠ 0) (ht1 : ∀ x : ℝ, ((x : ℂ) + T * I) + 1 ≠ 0)
    (hr1 : ∀ t : ℝ, ((b : ℂ) + t * I) + 1 ≠ 0) (hl1 : ∀ t : ℝ, ((a : ℂ) + t * I) + 1 ≠ 0) :
    IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (-T) * I) / ((x : ℂ) + (-T) * I + 1)) volume a b ∧
      IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + T * I) / ((x : ℂ) + T * I + 1)) volume a b ∧
      IntervalIntegrable (fun t : ℝ => f ((b : ℂ) + t * I) / ((b : ℂ) + t * I + 1)) volume (-T) T ∧
      IntervalIntegrable (fun t : ℝ => f ((a : ℂ) + t * I) / ((a : ℂ) + t * I + 1)) volume (-T) T := by
  have e1 : Continuous fun x : ℝ => (x : ℂ) + (-T) * I := by fun_prop
  have e2 : Continuous fun x : ℝ => (x : ℂ) + T * I := by fun_prop
  have e3 : Continuous fun t : ℝ => (b : ℂ) + t * I := by fun_prop
  have e4 : Continuous fun t : ℝ => (a : ℂ) + t * I := by fun_prop
  have d1 : Continuous fun x : ℝ => (x : ℂ) + (-T) * I + 1 := by fun_prop
  have d2 : Continuous fun x : ℝ => (x : ℂ) + T * I + 1 := by fun_prop
  have d3 : Continuous fun t : ℝ => (b : ℂ) + t * I + 1 := by fun_prop
  have d4 : Continuous fun t : ℝ => (a : ℂ) + t * I + 1 := by fun_prop
  exact intervalIntegrable_rectEdges (f := fun s => f s / (s + 1)) (hf.comp e1 |>.div d1 hb1)
    (hf.comp e2 |>.div d2 ht1) (hf.comp e3 |>.div d3 hr1) (hf.comp e4 |>.div d4 hl1)

/-- **Rectangle residue pickup for the summed Appendix B.1/B.2 kernel.** With both poles inside the
rectangle (`a < −1`, `0 < b`, `T > 0`),
`∮ X^s D(s)/(s(s+1)) ds = 2πi · (Σ_{n≤N} a_n − X^{−1} Σ_{n≤N} n a_n)`, i.e.
`2πi · Σ_n a_n (1 − n/X)` — the residue side of the central identity of
`Goldbach.txt:3663–3672`, for a finitely supported sequence. -/
theorem rectBoundary_perronWeightedDirichletKernel_eq (X : ℝ) (hX : 0 < X) (N : ℕ) (A : ℕ → ℂ)
    {a b T : ℝ} (ha : a < -1) (hb : 0 < b) (hT : 0 < T) :
    rectBoundary (perronWeightedDirichletKernel X N A) a b T
      = (2 * π * I : ℂ) * ((∑ n ∈ Finset.Icc 1 N, A n)
          - (X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, A n * (n : ℂ)) := by
  have hcont : Continuous (perronDirichletNumerator X N A) :=
    (differentiable_perronDirichletNumerator X N A).continuous
  have hF : Differentiable ℂ (perronDirichletNumerator X N A) :=
    differentiable_perronDirichletNumerator X N A
  -- the four edges avoid both poles
  have hn_bot : ∀ x : ℝ, ((x : ℂ) + (-T) * I) ≠ 0 := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hn_top : ∀ x : ℝ, ((x : ℂ) + T * I) ≠ 0 := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hn_right : ∀ t : ℝ, ((b : ℂ) + t * I) ≠ 0 := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hn_left : ∀ t : ℝ, ((a : ℂ) + t * I) ≠ 0 := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hs_bot : ∀ x : ℝ, ((x : ℂ) + (-T) * I) ≠ -1 := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hs_top : ∀ x : ℝ, ((x : ℂ) + T * I) ≠ -1 := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hs_right : ∀ t : ℝ, ((b : ℂ) + t * I) ≠ -1 := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hs_left : ∀ t : ℝ, ((a : ℂ) + t * I) ≠ -1 := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hd_bot : ∀ x : ℝ, ((x : ℂ) + (-T) * I) + 1 ≠ 0 := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hd_top : ∀ x : ℝ, ((x : ℂ) + T * I) + 1 ≠ 0 := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hd_right : ∀ t : ℝ, ((b : ℂ) + t * I) + 1 ≠ 0 := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hd_left : ∀ t : ℝ, ((a : ℂ) + t * I) + 1 ≠ 0 := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  -- partial fractions on the boundary
  have hcong : rectBoundary (perronWeightedDirichletKernel X N A) a b T
      = rectBoundary (fun s => perronDirichletNumerator X N A s / s
          - perronDirichletNumerator X N A s / (s + 1)) a b T :=
    rectBoundary_congr (perronWeightedDirichletKernel X N A)
      (fun s => perronDirichletNumerator X N A s / s
        - perronDirichletNumerator X N A s / (s + 1)) a b T
      (fun x _ => perronWeightedDirichletKernel_eq_sub X N A (hn_bot x) (hs_bot x))
      (fun x _ => perronWeightedDirichletKernel_eq_sub X N A (hn_top x) (hs_top x))
      (fun t _ => perronWeightedDirichletKernel_eq_sub X N A (hn_right t) (hs_right t))
      (fun t _ => perronWeightedDirichletKernel_eq_sub X N A (hn_left t) (hs_left t))
  -- the eight edge integrals
  have i1 := intervalIntegrable_rectEdges_div_id hcont hn_bot hn_top hn_right hn_left
  have i2 := intervalIntegrable_rectEdges_div_add_one hcont hd_bot hd_top hd_right hd_left
  -- the two residues, from the rectangle Cauchy integral formula
  have ha0 : a < (0 : ℂ).re := by simp; linarith
  have hb0 : (0 : ℂ).re < b := by simp; linarith
  have hT1 : -T < (0 : ℂ).im := by simp; linarith
  have hT2 : (0 : ℂ).im < T := by simp; linarith
  have ha_1 : a < (-1 : ℂ).re := by simp; linarith
  have hb_1 : (-1 : ℂ).re < b := by simp; linarith
  have hT1' : -T < (-1 : ℂ).im := by simp; linarith
  have hT2' : (-1 : ℂ).im < T := by simp; linarith
  have hA : rectBoundary (fun s : ℂ => perronDirichletNumerator X N A s / s) a b T
      = (2 * π * I : ℂ) * perronDirichletNumerator X N A 0 := by
    have hf : (fun s : ℂ => perronDirichletNumerator X N A s / (s - 0))
        = (fun s : ℂ => perronDirichletNumerator X N A s / s) := by
      funext s; rw [sub_zero]
    rw [← hf]
    exact rectBoundary_div_sub_eq_two_pi_I_mul (perronDirichletNumerator X N A) (0 : ℂ)
      ha0 hb0 hT1 hT2 hF
  have hB : rectBoundary (fun s : ℂ => perronDirichletNumerator X N A s / (s + 1)) a b T
      = (2 * π * I : ℂ) * perronDirichletNumerator X N A (-1) := by
    have hf : (fun s : ℂ => perronDirichletNumerator X N A s / (s - (-1)))
        = (fun s : ℂ => perronDirichletNumerator X N A s / (s + 1)) := by
      funext s; rw [sub_neg_eq_add]
    rw [← hf]
    exact rectBoundary_div_sub_eq_two_pi_I_mul (perronDirichletNumerator X N A) (-1 : ℂ)
      ha_1 hb_1 hT1' hT2' hF
  have hF0 : perronDirichletNumerator X N A 0 = ∑ n ∈ Finset.Icc 1 N, A n := by
    rw [perronDirichletNumerator_apply, perronNum_zero, one_mul, perronDirichlet_zero]
  have hFm1 : perronDirichletNumerator X N A (-1)
      = (X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, A n * (n : ℂ) := by
    rw [perronDirichletNumerator_apply, perronNum_negOne hX, perronDirichlet_negOne]
  have hsub : (fun s : ℂ => perronDirichletNumerator X N A s / s
      - perronDirichletNumerator X N A s / (s + 1))
      = (fun s : ℂ => perronDirichletNumerator X N A s / s)
        - (fun s : ℂ => perronDirichletNumerator X N A s / (s + 1)) := rfl
  rw [hcong, hsub,
    rectBoundary_sub (fun s : ℂ => perronDirichletNumerator X N A s / s)
      (fun s : ℂ => perronDirichletNumerator X N A s / (s + 1)) a b T
      i1.1 i1.2.1 i1.2.2.1 i1.2.2.2 i2.1 i2.2.1 i2.2.2.1 i2.2.2.2, hA, hB, hF0, hFm1]
  rw [mul_sub]

/-- Vertical and horizontal pieces of the summed kernel. -/
def perronWeightedDirichletVert (X : ℝ) (N : ℕ) (a : ℕ → ℂ) (c T : ℝ) : ℂ :=
  I • ∫ t : ℝ in (-T)..T, perronWeightedDirichletKernel X N a (c + t * I)

def perronWeightedDirichletHoriz (X : ℝ) (N : ℕ) (a : ℕ → ℂ) (h A B : ℝ) : ℂ :=
  ∫ x : ℝ in A..B, perronWeightedDirichletKernel X N a (x + h * I)

/-- The rectangle boundary integral of the summed kernel as bottom − top + right − left. -/
theorem rectBoundary_perronWeightedDirichletKernel_decomp (X : ℝ) (N : ℕ) (a : ℕ → ℂ)
    {A B T : ℝ} :
    rectBoundary (perronWeightedDirichletKernel X N a) A B T
      = perronWeightedDirichletHoriz X N a (-T) A B - perronWeightedDirichletHoriz X N a T A B
        + perronWeightedDirichletVert X N a B T - perronWeightedDirichletVert X N a A T := by
  simp only [rectBoundary, perronWeightedDirichletVert, perronWeightedDirichletHoriz,
    Complex.ofReal_neg, smul_eq_mul]

/-- **Contour shift for the summed weighted Perron integral** (Appendix B.1 + B.2 combined).  For
`a < −1 < 0 < c` and `T > 0`, the vertical integral of `X^s D(s)/(s(s+1))` at abscissa `c` equals the
residue block `2πi · (Σ a_n − X^{−1} Σ n a_n)` plus the left vertical integral at `a` and the two
horizontal segments.  This is the finite form of the paper's weighted Perron formula; the passage
`T → ∞`, `a → −∞` is the remaining step. -/
theorem perronWeightedDirichletVert_shift_across_poles (X : ℝ) (hX : 0 < X) (N : ℕ) (A : ℕ → ℂ)
    {a c : ℝ} (ha : a < -1) (hc : 0 < c) (T : ℝ) (hT : 0 < T) :
    perronWeightedDirichletVert X N A c T
      - (2 * π * I : ℂ) * ((∑ n ∈ Finset.Icc 1 N, A n)
          - (X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, A n * (n : ℂ))
      = perronWeightedDirichletVert X N A a T + perronWeightedDirichletHoriz X N A T a c
        - perronWeightedDirichletHoriz X N A (-T) a c := by
  have h : rectBoundary (perronWeightedDirichletKernel X N A) a c T
      = (2 * π * I : ℂ) * ((∑ n ∈ Finset.Icc 1 N, A n)
          - (X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, A n * (n : ℂ)) :=
    rectBoundary_perronWeightedDirichletKernel_eq X hX N A ha hc hT
  have hrect : rectBoundary (perronWeightedDirichletKernel X N A) a c T =
      perronWeightedDirichletHoriz X N A (-T) a c - perronWeightedDirichletHoriz X N A T a c
        + perronWeightedDirichletVert X N A c T - perronWeightedDirichletVert X N A a T := by
    simp only [rectBoundary, perronWeightedDirichletVert, perronWeightedDirichletHoriz,
      Complex.ofReal_neg, smul_eq_mul]
  rw [hrect] at h
  linear_combination h

/-! ### §2abx — interchanging the finite `a_n`-sum with the vertical integral, and naming the
remaining contour gap (Appendix B.1 + B.2, `Goldbach.txt:2472–2516`)

Delivered here: `perronWeightedDirichletVert_eq_sum` (linearity of the Bochner integral carries the
`a_n`-weighted sum of §2abu single-term vertical integrals into the §2abw summed-kernel vertical
integral, for `c > 0` so the kernel is continuous along the line), `residueBlock_eq_sum_one_sub`
(the §2abw residue block rewritten as `Σ_{n ≤ N} a_n (1 − n/X)`), the named gap
`perronWeightedDirichletFormula` as a `def … : Prop` (never asserted), and the reduction
`perronWeightedFormula_of_gap`.

Not done here: the `T → ∞` limit itself, the left-edge shift to `a → −∞`, and the right-edge `b → +∞`
shift that would turn the signed factor `1 − n/X` into the truncated `max(0, 1 − n/X)`.  See
`AUDIT_ASSUMPTIONS.md` §2abx. -/


/-- **Sum / integral interchange for the weighted vertical line** (`c > 0`).  The `a_n`-weighted sum
of the §2abu single-term vertical integrals is exactly the vertical integral of the §2abw summed
kernel.  No convergence hypothesis on `a` is used: the sum is finite, so this is linearity of the
Bochner integral, not a limiting argument. -/
theorem perronWeightedDirichletVert_eq_sum (X : ℝ) (hX : 0 < X) (N : ℕ) (A : ℕ → ℂ)
    {c : ℝ} (hc : 0 < c) (T : ℝ) :
    ∑ n ∈ Finset.Icc 1 N, A n • perronWeightedVert (X / (n : ℝ)) c T
      = perronWeightedDirichletVert X N A c T := by
  have hc0 : ∀ t : ℝ, ((c : ℂ) + t * I) ≠ 0 := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hc1 : ∀ t : ℝ, ((c : ℂ) + t * I) ≠ -1 := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have ec : Continuous fun t : ℝ => (c : ℂ) + t * I := by fun_prop
  have ed : Continuous fun t : ℝ => ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) := by fun_prop
  have hd : ∀ t : ℝ, ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) ≠ 0 := by
    intro t
    refine mul_ne_zero (hc0 t) (fun h => hc1 t ?_)
    exact eq_neg_of_add_eq_zero_left h
  have cont_k (n : ℕ) : Continuous fun t : ℝ =>
      perronWeightedKernel (X / (n : ℝ)) ((c : ℂ) + t * I) := by
    unfold perronWeightedKernel
    exact (continuous_perronNum (X / (n : ℝ))).comp ec |>.div ed hd
  have integ_k (n : ℕ) : IntervalIntegrable
      (fun t : ℝ => A n • perronWeightedKernel (X / (n : ℝ)) ((c : ℂ) + t * I)) volume (-T) T := by
    have hc' : Continuous fun t : ℝ =>
        A n • perronWeightedKernel (X / (n : ℝ)) ((c : ℂ) + t * I) := (cont_k n).const_smul (A n)
    exact hc'.intervalIntegrable (-T) T
  have heg : ∀ t : ℝ, ∑ n ∈ Finset.Icc 1 N, A n • perronWeightedKernel (X / (n : ℝ)) ((c : ℂ) + t * I)
      = perronWeightedDirichletKernel X N A ((c : ℂ) + t * I) := by
    intro t
    simp only [smul_eq_mul]
    exact perronWeightedDirichletKernel_eq_sum X hX N A _
  have hswap (n : ℕ) : A n • (I • ∫ t : ℝ in (-T)..T,
      perronWeightedKernel (X / (n : ℝ)) ((c : ℂ) + t * I))
      = I • (A n • ∫ t : ℝ in (-T)..T, perronWeightedKernel (X / (n : ℝ)) ((c : ℂ) + t * I)) := by
    rw [smul_smul, smul_smul, mul_comm (A n) I]
  have hsmul (n : ℕ) : A n • ∫ t : ℝ in (-T)..T,
      perronWeightedKernel (X / (n : ℝ)) ((c : ℂ) + t * I)
      = ∫ t : ℝ in (-T)..T, A n • perronWeightedKernel (X / (n : ℝ)) ((c : ℂ) + t * I) :=
    (intervalIntegral.integral_smul (A n) (fun t => perronWeightedKernel (X / (n : ℝ)) ((c : ℂ) + t * I))).symm
  have hsum : (∑ n ∈ Finset.Icc 1 N,
        ∫ t : ℝ in (-T)..T, A n • perronWeightedKernel (X / (n : ℝ)) ((c : ℂ) + t * I))
      = ∫ t : ℝ in (-T)..T, ∑ n ∈ Finset.Icc 1 N,
        A n • perronWeightedKernel (X / (n : ℝ)) ((c : ℂ) + t * I) :=
    (integral_finsetSum (fun n _ => integ_k n)).symm
  unfold perronWeightedDirichletVert perronWeightedVert
  rw [Finset.sum_congr rfl (fun n _ => hswap n), ← Finset.smul_sum,
    Finset.sum_congr rfl (fun n _ => hsmul n), hsum,
    integral_congr (fun t _ => (heg t).symm)]

/-- The residue block of §2abw is the paper's weighted sum `Σ_n a_n (1 − n/X)` (before truncation). -/
lemma residueBlock_eq_sum_one_sub (X : ℝ) (N : ℕ) (A : ℕ → ℂ) :
    ((∑ n ∈ Finset.Icc 1 N, A n) - (X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, A n * (n : ℂ))
      = ∑ n ∈ Finset.Icc 1 N, A n * (1 - (n : ℂ) / X) := by
  have h2 : (X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, A n * (n : ℂ)
      = ∑ n ∈ Finset.Icc 1 N, A n * ((n : ℂ) / X) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp only [div_eq_mul_inv, mul_comm, mul_left_comm]
  rw [h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [mul_sub, mul_one]

/-- **Named gap — the summed weighted Perron formula as a contour limit.**  This is exactly the
missing contour machinery of Appendix B.1 + B.2 (the same shape of claim as `Vmin_31_perron_axiom`,
but for the weighted kernel): the `c`-vertical integral of `X^s D(s)/(s(s+1))`, normalised by
`1/(2πi)`, tends to the residue block of §2abw.  It is stated as a `def … : Prop` so that it can be
hypothesised, never asserted. -/
def perronWeightedDirichletFormula (X : ℝ) (N : ℕ) (A : ℕ → ℂ) (c : ℝ) : Prop :=
  Filter.Tendsto (fun T : ℝ => (1 / (2 * π * I : ℂ)) * perronWeightedDirichletVert X N A c T)
    Filter.atTop
    (nhds ((∑ n ∈ Finset.Icc 1 N, A n) - (X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, A n * (n : ℂ)))

/-- **Reduction.** The named gap implies the weighted Perron formula in the paper's own shape — the
`a_n`-weighted sum of the single-term truncated Perron integrals — with the residue block written as
`Σ_n a_n (1 − n/X)`.  So everything the paper's Appendix B.2 asks for is contained in
`perronWeightedDirichletFormula`; nothing is proved here beyond the reduction.  Note the honest
weakening recorded in `AUDIT_ASSUMPTIONS.md`: the sum runs over all `n ≤ N` with the *signed* factor
`1 − n/X`, not over `n ≤ X` with `max(0, 1 − n/X)`; obtaining the truncation needs a right-edge shift
that is not available in this repository. -/
theorem perronWeightedFormula_of_gap (X : ℝ) (hX : 0 < X) (N : ℕ) (A : ℕ → ℂ) {c : ℝ} (hc : 0 < c)
    (hgap : perronWeightedDirichletFormula X N A c) :
    Filter.Tendsto (fun T : ℝ => (1 / (2 * π * I : ℂ)) *
        ∑ n ∈ Finset.Icc 1 N, A n • perronWeightedVert (X / (n : ℝ)) c T)
      Filter.atTop
      (nhds (∑ n ∈ Finset.Icc 1 N, A n * (1 - (n : ℂ) / X))) := by
  unfold perronWeightedDirichletFormula at hgap
  have heq : (fun T : ℝ => (1 / (2 * π * I : ℂ)) *
        ∑ n ∈ Finset.Icc 1 N, A n • perronWeightedVert (X / (n : ℝ)) c T)
      = (fun T : ℝ => (1 / (2 * π * I : ℂ)) * perronWeightedDirichletVert X N A c T) := by
    funext T
    rw [perronWeightedDirichletVert_eq_sum X hX N A hc T]
  have hres : ((∑ n ∈ Finset.Icc 1 N, A n) - (X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, A n * (n : ℂ))
      = ∑ n ∈ Finset.Icc 1 N, A n * (1 - (n : ℂ) / X) :=
    residueBlock_eq_sum_one_sub X N A
  rw [← heq, hres] at hgap
  exact hgap

/-! ### §2aby — the pole-free right rectangle and the unconditional single-term weighted Perron limit

`Goldbach.txt` Appendix B.2 asserts, without proof, that the truncated weighted Perron integral of a
single term tends to `max(0, 1 − 1/y)`.  This section proves that statement outright: nothing about
`a_n`, no `L`-function bound, no PNT input and no axiom is used.

Delivered:
* `differentiableAt_perronWeightedKernel` — `y^s /(s(s+1))` is holomorphic off its two poles
  `s = 0` and `s = −1`.
* `norm_perronWeightedKernel_right_le`, `norm_perronWeightedVert_right_le` — the mirror image of
  §2abv's left-edge estimates: on `Re s = b > 0` the poles sit at horizontal distance `b`, `b + 1`,
  so `‖perronWeightedVert y b T‖ ≤ 2T·y^b/(b(b+1))`.
* `continuousOn_perronWeightedKernel_rightRect`, `rectBoundary_perronWeightedKernel_eq_zero` — for
  `0 < a ≤ b` both poles lie strictly to the left of `[a,b] × [-T,T]`, so Cauchy–Goursat
  (`rectBoundary_eq_zero_off_countable` with `s = ∅`) kills the boundary integral.
* `perronWeightedVert_poleFree_shift` — the line of integration may be moved to the **right** for free.
* `perronWeightedVert_tendsto_zero_of_le_one` (`y ≤ 1`: close right with `b := T`, cost `O(1/T)`) and
  `perronWeightedVert_tendsto_residue_of_gt_one` (`y > 1`: close left with `a := −T` through the pole at
  `0`, picking up `2πi(1 − 1/y)` with error `O(1/T)`), combined in
  `perronWeightedVert_tendsto_max : (1/2πi)·perronWeightedVert y c T → max(0, 1 − 1/y)`.

Not done here: no summation over `n` (that is §2abz), and no arithmetic bridge from
`VminComp (majorArcs N) N 3 1` to a Perron integral — `Vmin_31_perron_axiom` is untouched. -/
lemma ne_zero_two_pi_I : (2 * (π : ℂ) * I) ≠ 0 := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact mul_ne_zero (mul_ne_zero h2 hpi) Complex.I_ne_zero

lemma one_div_two_pi_I_mul_left (z : ℂ) : (1 / (2 * (π : ℂ) * I)) * (2 * π * I * z) = z :=
  ((mul_assoc _ _ _).symm.trans
    (congrArg (fun w => w * z) (div_mul_cancel₀ (1 : ℂ) ne_zero_two_pi_I))).trans (one_mul z)

/-- Holomorphy of the weighted kernel off its two poles `0`, `-1`. -/
lemma differentiableAt_perronWeightedKernel (y : ℝ) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ -1) :
    DifferentiableAt ℂ (perronWeightedKernel y) s := by
  unfold perronWeightedKernel
  exact (differentiableAt_perronNum y s).div
    (differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const (1 : ℂ))))
    (mul_ne_zero hs0 (fun h => hs1 (eq_neg_of_add_eq_zero_left h)))

/-- The weight decays exponentially along the **right** edge, exactly as along the left edge
(§2abv): on `Re s = b > 0` the poles `0`, `-1` sit at horizontal distance `b`, `b + 1`. -/
lemma norm_perronWeightedKernel_right_le (y : ℝ) (hy0 : 0 < y) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    ‖perronWeightedKernel y (b + t * I)‖ ≤ y ^ b / (b * (b + 1)) := by
  have hn0 : (b : ℂ) + t * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hn1 : (b : ℂ) + t * I ≠ -1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hr : ((b : ℂ) + t * I).re = b := by
    simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re]
  have hre : ((b : ℂ) + t * I + 1).re = b + 1 := by
    simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re]
  have h1 : (b : ℝ) ≤ ‖(b : ℂ) + t * I‖ := by
    have := Complex.abs_re_le_norm ((b : ℂ) + t * I)
    rwa [hr, abs_of_nonneg hb.le] at this
  have h2 : (b + 1 : ℝ) ≤ ‖(b : ℂ) + t * I + 1‖ := by
    have := Complex.abs_re_le_norm ((b : ℂ) + t * I + 1)
    rwa [hre, abs_of_nonneg (by linarith : (0 : ℝ) ≤ b + 1)] at this
  have hden : (0 : ℝ) < b * (b + 1) := mul_pos hb (by linarith)
  rw [norm_perronWeightedKernel_eq y hy0 hn0 hn1, hr]
  refine div_le_div_of_nonneg_left (Real.rpow_nonneg (le_of_lt hy0) b) hden ?_
  exact mul_le_mul h1 h2 (by linarith) (norm_nonneg _)

theorem norm_perronWeightedVert_right_le (y : ℝ) (hy0 : 0 < y) {b : ℝ} (hb : 0 < b) (T : ℝ)
    (hT : 0 ≤ T) :
    ‖perronWeightedVert y b T‖ ≤ (2 * T) * y ^ b / (b * (b + 1)) := by
  have hle : -T ≤ T := by linarith
  have hg : IntervalIntegrable (fun _ : ℝ => y ^ b / (b * (b + 1))) volume (-T) T :=
    (continuous_const : Continuous (fun _ : ℝ => y ^ b / (b * (b + 1)))).intervalIntegrable (-T) T
  simp only [perronWeightedVert, smul_eq_mul]
  calc _ = ‖∫ t : ℝ in (-T)..T, perronWeightedKernel y (↑b + t * I)‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ ∫ t : ℝ in (-T)..T, y ^ b / (b * (b + 1)) :=
        intervalIntegral.norm_integral_le_of_norm_le hle
          (Eventually.of_forall (fun t _ => norm_perronWeightedKernel_right_le y hy0 hb t)) hg
    _ = ((T : ℝ) - -T) * (y ^ b / (b * (b + 1))) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
    _ = (2 * T) * y ^ b / (b * (b + 1)) := by ring

/-- On the closed right half-rectangle `{a ≤ Re s ≤ b} × {|Im s| ≤ T}` with `0 < a` the weighted
kernel has no pole, so it is continuous there. -/
lemma continuousOn_perronWeightedKernel_rightRect (y : ℝ) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (T : ℝ) :
    ContinuousOn (perronWeightedKernel y) ([[a, b]] ×ℂ [[-T, T]]) := by
  refine (((continuous_perronNum y).comp continuous_id).continuousOn).div
    (continuousOn_id.mul (continuousOn_id.add continuousOn_const)) ?_
  intro z hz
  have har : (0 : ℝ) < z.re := by
    rcases Set.mem_uIcc.mp hz.1 with ⟨h, _⟩ | ⟨h, _⟩
    · exact lt_of_lt_of_le ha h
    · exact lt_of_lt_of_le (lt_of_lt_of_le ha hab) h
  refine mul_ne_zero (by intro h; have := congrArg Complex.re h; simp at this; linarith) ?_
  intro h; have := congrArg Complex.re h; simp at this; linarith

/-- **Pole-free rectangle.** For `0 < a ≤ b` the weighted kernel `y^s/(s(s+1))` is holomorphic on a
neighbourhood of `[a, b] × [-T, T]` (both poles `0`, `-1` lie strictly to its left), so its boundary
integral vanishes.  This is the fact that makes the paper's `n > X` terms disappear. -/
theorem rectBoundary_perronWeightedKernel_eq_zero (y : ℝ) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (T : ℝ) :
    rectBoundary (perronWeightedKernel y) a b T = 0 := by
  refine rectBoundary_eq_zero_off_countable (perronWeightedKernel y) a b T ∅ Set.countable_empty
    (continuousOn_perronWeightedKernel_rightRect y ha hab T) ?_
  intro x hx
  have hre := hx.1.1
  rw [min_eq_left hab, max_eq_right hab] at hre
  have har : (0 : ℝ) < x.re := lt_trans ha hre.1
  refine differentiableAt_perronWeightedKernel y ?_ ?_
  · intro h
    have h0 : x.re = (0 : ℝ) := by rw [h]; simp
    linarith
  · intro h
    have hm1 : x.re = (-1 : ℝ) := by rw [h]; simp
    linarith

/-- Shifting the weighted line of integration to the **right**, across no poles. -/
theorem perronWeightedVert_poleFree_shift (y : ℝ) {c b : ℝ} (hc : 0 < c)
    (hcb : c ≤ b) (T : ℝ) :
    perronWeightedVert y c T = perronWeightedVert y b T
      + perronWeightedHoriz y (-T) c b - perronWeightedHoriz y T c b := by
  have h := rectBoundary_perronWeightedKernel_eq_zero y hc hcb T
  rw [rectBoundary_perronWeightedKernel_decomp y] at h
  linear_combination -h

/-- **Weighted Perron truncation, `y ≤ 1`.** Closing the contour to the right with the right edge at
`b = T` gives `perronWeightedVert y c T → 0`: `y^T ≤ 1` costs `O(1/T)` and the two horizontal segments
cost `O((T - c)/T²)`.  This is the mechanism behind the paper's `max(0, 1 − n/X) = 0` for `n > X`, and
it is unconditional — no `L`-function input, no axiom. -/
theorem perronWeightedVert_tendsto_zero_of_le_one (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ => perronWeightedVert y c T) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : ∀ᶠ T : ℝ in Filter.atTop,
      ‖perronWeightedVert y c T‖ ≤ ((2 : ℝ) + 2 * y ^ c) / T := by
    refine eventually_atTop.mpr ⟨max 1 c, fun T hT => ?_⟩
    have h1 : (1 : ℝ) ≤ T := le_trans (le_max_left 1 c) hT
    have h2 : c ≤ T := le_trans (le_max_right 1 c) hT
    have hT0 : (0 : ℝ) < T := by linarith
    have hyT : y ^ T ≤ 1 := Real.rpow_le_one hy0.le hy1 (by linarith)
    have hmax : max (y ^ c) (y ^ T) = y ^ c :=
      max_eq_left (Real.rpow_le_rpow_of_exponent_ge hy0 hy1 h2)
    have hshift := perronWeightedVert_poleFree_shift y hc h2 T
    have hA : (2 * T) * y ^ T / (T * (T + 1)) ≤ (2 : ℝ) / T := by
      calc (2 * T) * y ^ T / (T * (T + 1)) ≤ (2 * T) * 1 / (T * (T + 1)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hyT (by linarith))
              (by positivity)
        _ = (2 : ℝ) / (T + 1) := by field_simp [hT0.ne']
        _ ≤ (2 : ℝ) / T := div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    have hB : (T - c) * y ^ c / (T * T) ≤ y ^ c / T := by
      calc (T - c) * y ^ c / (T * T) ≤ T * y ^ c / (T * T) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
        _ = y ^ c / T := by field_simp [hT0.ne']
    have hneg : ((-T) * -T : ℝ) = T * T := by ring
    calc ‖perronWeightedVert y c T‖
        ≤ ‖perronWeightedVert y T T‖ + ‖perronWeightedHoriz y T c T‖
            + ‖perronWeightedHoriz y (-T) c T‖ := by
          rw [hshift]
          have A := norm_add_le (perronWeightedVert y T T + perronWeightedHoriz y (-T) c T)
            (-perronWeightedHoriz y T c T)
          have B := norm_add_le (perronWeightedVert y T T) (perronWeightedHoriz y (-T) c T)
          have C := norm_neg (perronWeightedHoriz y T c T)
          show ‖(perronWeightedVert y T T + perronWeightedHoriz y (-T) c T) +
            -perronWeightedHoriz y T c T‖ ≤ _
          linarith
    _ ≤ (2 * T) * y ^ T / (T * (T + 1)) + (T - c) * max (y ^ c) (y ^ T) / (T * T)
            + (T - c) * max (y ^ c) (y ^ T) / ((-T) * -T) := by
          refine add_le_add
            (add_le_add (norm_perronWeightedVert_right_le y hy0 hT0 T (by linarith))
              (norm_perronWeightedHoriz_le y hy0 hT0.ne' h2))
            (norm_perronWeightedHoriz_le y hy0 (neg_ne_zero.mpr hT0.ne') h2)
    _ ≤ (2 : ℝ) / T + y ^ c / T + y ^ c / T := by
          rw [hneg, hmax]
          exact add_le_add (add_le_add hA hB) hB
    _ = ((2 : ℝ) + 2 * y ^ c) / T := by
          rw [add_assoc, ← add_div, ← add_div, ← two_mul]
  have hto : Tendsto (fun T : ℝ => ((2 : ℝ) + 2 * y ^ c) / T) Filter.atTop (nhds 0) := by
    have hid : Tendsto (fun T : ℝ => T) Filter.atTop Filter.atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun x hx => by linarith⟩
    exact hid.const_div_atTop _
  exact squeeze_zero' (eventually_atTop.mpr ⟨0, fun T _ => norm_nonneg _⟩) hbound hto

/-- **Weighted Perron truncation, `y > 1`.** Closing to the left with the left edge at `a = -T`
(§2abv's shift) gives `(1/(2πi)) · perronWeightedVert y c T → 1 − 1/y`: the residue pickup is
`T`-independent, the left vertical costs `O(y^{-T}/T)` which vanishes exponentially, and the
horizontal segments cost `O((c + T)/T²)`.  Also unconditional. -/
theorem perronWeightedVert_tendsto_residue_of_gt_one (y : ℝ) (hy : 1 < y) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ => (1 / (2 * π * I : ℂ)) * perronWeightedVert y c T) Filter.atTop
      (nhds ((1 : ℂ) - (y : ℂ)⁻¹)) := by
  have hy0 : (0 : ℝ) < y := by linarith
  have hbound : ∀ᶠ T : ℝ in Filter.atTop,
      ‖perronWeightedVert y c T - (2 * π * I : ℂ) * ((1 : ℂ) - (y : ℂ)⁻¹)‖
        ≤ ((4 : ℝ) + 4 * y ^ c) / T := by
    refine eventually_atTop.mpr ⟨max 2 c, fun T hT => ?_⟩
    have h2 : (2 : ℝ) ≤ T := le_trans (le_max_left 2 c) hT
    have hcT : c ≤ T := le_trans (le_max_right 2 c) hT
    have hT0 : (0 : ℝ) < T := by linarith
    have hT1 : (0 : ℝ) < T - 1 := by linarith
    have hyT : y ^ (-T) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hmax : max (y ^ (-T)) (y ^ c) = y ^ c :=
      max_eq_right (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have h5 : (2 : ℝ) / (T - 1) ≤ (4 : ℝ) / T := by
      have h51 : (1 : ℝ) / (T - 1) ≤ 1 / (T / 2) :=
        one_div_le_one_div (by linarith) (by linarith) |>.mpr (by linarith)
      calc (2 : ℝ) / (T - 1) = 2 * (1 / (T - 1)) := by field_simp
        _ ≤ 2 * (1 / (T / 2)) := mul_le_mul_of_nonneg_left h51 (by linarith)
        _ = (4 : ℝ) / T := by field_simp; norm_num
    have hA : (2 * T) * y ^ (-T) / (T * (T - 1)) ≤ (4 : ℝ) / T := by
      calc (2 * T) * y ^ (-T) / (T * (T - 1)) ≤ (2 * T) * 1 / (T * (T - 1)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hyT (by linarith))
              (by nlinarith)
        _ = (2 : ℝ) / (T - 1) := by field_simp [hT0.ne', hT1.ne']
        _ ≤ (4 : ℝ) / T := h5
    have hB : (2 : ℝ) * ((c + T) * y ^ c / (T * T)) ≤ (4 : ℝ) * y ^ c / T := by
      calc (2 : ℝ) * ((c + T) * y ^ c / (T * T)) ≤ 2 * ((2 * T) * y ^ c / (T * T)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity))
              (by linarith)
        _ = (4 : ℝ) * y ^ c / T := by field_simp [hT0.ne']; ring
    have hshift := norm_perronWeightedVert_shift_le y hy0 (a := -T) (by linarith) hc T (by linarith)
    calc ‖perronWeightedVert y c T - (2 * π * I : ℂ) * ((1 : ℂ) - (y : ℂ)⁻¹)‖
        ≤ (2 * T) * y ^ (-T) / ((- -T) * (- -T - 1))
            + 2 * ((c - -T) * max (y ^ (-T)) (y ^ c) / (T * T)) := hshift
    _ = (2 * T) * y ^ (-T) / (T * (T - 1)) + 2 * ((c + T) * max (y ^ (-T)) (y ^ c) / (T * T)) := by
        ring_nf
    _ ≤ (4 : ℝ) / T + (4 : ℝ) * y ^ c / T := by
        rw [hmax]
        exact add_le_add hA hB
    _ = ((4 : ℝ) + 4 * y ^ c) / T := by rw [← add_div]
  have hto : Tendsto (fun T : ℝ => ((4 : ℝ) + 4 * y ^ c) / T) Filter.atTop (nhds 0) := by
    have hid : Tendsto (fun T : ℝ => T) Filter.atTop Filter.atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun x hx => by linarith⟩
    exact hid.const_div_atTop _
  have h0 : Tendsto (fun T : ℝ =>
      perronWeightedVert y c T - (2 * π * I : ℂ) * ((1 : ℂ) - (y : ℂ)⁻¹)) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (eventually_atTop.mpr ⟨0, fun T _ => norm_nonneg _⟩) hbound hto
  have h1 := (h0.add tendsto_const_nhds).congr (fun T => sub_add_cancel _ _)
  rw [zero_add] at h1
  rw [← one_div_two_pi_I_mul_left ((1 : ℂ) - (y : ℂ)⁻¹)]
  exact h1.const_mul (1 / (2 * (π : ℂ) * I))

/-- **The Appendix B.2 / §19.8 kernel limit, proved.** For every `y > 0` and every `c > 0`,
`(1/(2πi)) ∫_{(c)} y^s /(s(s+1)) ds` over the truncated line tends to `max(0, 1 − 1/y)`.  No
hypothesis on `a_n`, no `L`-function bound and no axiom enters here. -/
theorem perronWeightedVert_tendsto_max (y : ℝ) (hy0 : 0 < y) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ => (1 / (2 * π * I : ℂ)) * perronWeightedVert y c T) Filter.atTop
      (nhds ((max 0 (1 - 1 / y) : ℝ) : ℂ)) := by
  have hz : (1 / (2 * (π : ℂ) * I)) * (0 : ℂ) = (0 : ℂ) := mul_zero _
  rcases lt_trichotomy y 1 with hy | rfl | hy
  · have hm : max 0 ((1 : ℝ) - 1 / y) = 0 := by
      refine max_eq_left ?_
      have h : (1 : ℝ) / 1 ≤ 1 / y := (one_div_le_one_div zero_lt_one hy0).mpr (by linarith)
      rw [div_one] at h; linarith
    have h2 : ((max 0 (1 - 1 / y) : ℝ) : ℂ) = (0 : ℂ) := by rw [hm]; simp
    rw [h2, ← hz]
    exact (perronWeightedVert_tendsto_zero_of_le_one y hy0 (by linarith) hc).const_mul _
  · have h2 : ((max 0 (1 - 1 / (1 : ℝ)) : ℝ) : ℂ) = (0 : ℂ) := by norm_num
    rw [h2, ← hz]
    exact (perronWeightedVert_tendsto_zero_of_le_one (1 : ℝ) zero_lt_one (by linarith) hc).const_mul _
  · have hm : max 0 ((1 : ℝ) - 1 / y) = 1 - 1 / y := by
      refine max_eq_right ?_
      have h : (1 : ℝ) / y ≤ 1 / 1 := (one_div_le_one_div hy0 zero_lt_one).mpr (by linarith)
      rw [div_one] at h; linarith
    have h2 : ((max 0 (1 - 1 / y) : ℝ) : ℂ) = (1 : ℂ) - (y : ℂ)⁻¹ := by
      rw [hm]
      norm_cast
      rw [one_div]
    rw [h2]
    exact perronWeightedVert_tendsto_residue_of_gt_one y hy hc

/-! ### §2abz — Appendix B.2 proved for the summed kernel, and §2abx's signed block corrected

`Goldbach.txt:3663–3667` states the weighted (Perron) formula
`Σ_{n≤X} a_n (1 − n/X) = (1/2πi) ∫ A(s) X^s /(s(s+1)) ds`, justified by the single-term kernel
identity `(1/2πi) ∫ (X/n)^s /(s(s+1)) ds = max(0, 1 − n/X)`.  §2aby proved that kernel identity
unconditionally and §2abx proved the finite sum/integral interchange, so the two together turn
Appendix B.2 itself into a theorem — for a Dirichlet polynomial, with no growth hypothesis on `a_n`,
no `L`-function bound and no axiom.

Delivered:
* `perronWeightedDirichletVert_tendsto_max` — `(1/2πi) · perronWeightedDirichletVert X N A c T →
  Σ_{n≤N} A n · max(0, 1 − n/X)`: the **truncated** block, i.e. B.2's right-hand side.
* `perronWeightedSumFormula_paper` — the same limit in the paper's shape, as the `a_n`-weighted sum of
  the single-term truncated Perron integrals `perronWeightedVert (X/n) c T`.
* `perronWeightedDirichletFormula_of_N_le_X` — when `N ≤ X` the truncation is inert, so the §2abx
  named hypothesis `perronWeightedDirichletFormula` is a theorem (this is the gap of §2abx, discharged
  in the regime where its signed statement is true).
* `not_perronWeightedDirichletFormula_one_two` — for `N > X` that named hypothesis is **false**
  (`X = 1`, `N = 2`, `A = 1`: the signed block is `−1` while the true contour limit is `0`).
  This is a correction to §2abx, which recorded `perronWeightedDirichletFormula` as an open gap of the
  paper; the paper's own claim is the truncated one, and the signed one is simply wrong.

Not done here: the arithmetic bridge from `VminComp (majorArcs N) N 3 1` to a Dirichlet-polynomial
Perron integral, and every `L`-function input — `Vmin_31_perron_axiom`
(`Chapter19_ZeroResidual.lean:644`) is untouched and still an axiom. -/
/-- **Appendix B.2, proved for the summed kernel.**  The `c`-vertical integral of the summed
weighted kernel `X^s D(s)/(s(s+1))`, normalised by `1/(2πi)`, tends to the **truncated** weight
`Σ_{n ≤ N} a_n · max(0, 1 − n/X)`.  This is the fact that §2abx had to leave as a named gap; it now
follows from §2aby's unconditional single-term limit plus the finite interchange of §2abx.  No
hypothesis on `A`, no `L`-function bound and no axiom is used. -/
theorem perronWeightedDirichletVert_tendsto_max (X : ℝ) (hX : 0 < X) (N : ℕ) (A : ℕ → ℂ)
    {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun T : ℝ => (1 / (2 * π * I : ℂ)) * perronWeightedDirichletVert X N A c T)
      Filter.atTop
      (nhds (∑ n ∈ Finset.Icc 1 N, A n * ((max 0 (1 - (n : ℝ) / X) : ℝ) : ℂ))) := by
  have hmand : ∀ n ∈ Finset.Icc (1 : ℕ) N,
      Filter.Tendsto
        (fun T : ℝ => A n * ((1 / (2 * π * I : ℂ)) * perronWeightedVert (X / (n : ℝ)) c T))
        Filter.atTop (nhds (A n * ((max 0 (1 - (n : ℝ) / X) : ℝ) : ℂ))) := by
    intro n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by
      have hnn : (1 : ℕ) ≤ n := (Finset.mem_Icc.mp hn).1
      exact_mod_cast (by omega : (0 : ℕ) < n)
    have hy0 : (0 : ℝ) < X / (n : ℝ) := div_pos hX hn0
    have hrecip : (1 : ℝ) / (X / (n : ℝ)) = (n : ℝ) / X := by field_simp [hX.ne', hn0.ne']
    have h := perronWeightedVert_tendsto_max (X / (n : ℝ)) hy0 hc
    rw [hrecip] at h
    exact h.const_mul (A n)
  have hsum : Filter.Tendsto
      (fun T : ℝ => ∑ n ∈ Finset.Icc (1 : ℕ) N,
        A n * ((1 / (2 * π * I : ℂ)) * perronWeightedVert (X / (n : ℝ)) c T))
      Filter.atTop (nhds (∑ n ∈ Finset.Icc (1 : ℕ) N,
        A n * ((max 0 (1 - (n : ℝ) / X) : ℝ) : ℂ))) :=
    tendsto_finsetSum (Finset.Icc 1 N) hmand
  have heq : (fun T : ℝ => (1 / (2 * π * I : ℂ)) * perronWeightedDirichletVert X N A c T)
      = fun T : ℝ => ∑ n ∈ Finset.Icc (1 : ℕ) N,
        A n * ((1 / (2 * π * I : ℂ)) * perronWeightedVert (X / (n : ℝ)) c T) := by
    funext T
    rw [← perronWeightedDirichletVert_eq_sum X hX N A hc, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [smul_eq_mul]
    simp only [mul_comm, mul_assoc]
  rw [← heq] at hsum
  exact hsum

/-- **Paper shape (Appendix B.2 verbatim).**  The same limit written as the `a_n`-weighted sum of the
single-term truncated Perron integrals, i.e. exactly what `Goldbach.txt` asks for — with the honest
`max(0, 1 − n/X)` truncation. -/
theorem perronWeightedSumFormula_paper (X : ℝ) (hX : 0 < X) (N : ℕ) (A : ℕ → ℂ)
    {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto
      (fun T : ℝ => (1 / (2 * π * I : ℂ)) *
        ∑ n ∈ Finset.Icc 1 N, A n • perronWeightedVert (X / (n : ℝ)) c T)
      Filter.atTop
      (nhds (∑ n ∈ Finset.Icc 1 N, A n * ((max 0 (1 - (n : ℝ) / X) : ℝ) : ℂ))) := by
  have h := perronWeightedDirichletVert_tendsto_max X hX N A hc
  refine h.congr (fun T => ?_)
  rw [perronWeightedDirichletVert_eq_sum X hX N A hc]

/-- **The §2abx gap, discharged in the truncation regime.**  If `N ≤ X` then every `n ≤ N` satisfies
`max(0, 1 − n/X) = 1 − n/X`, so the signed residue block of §2abx *is* the limit: the named
hypothesis `perronWeightedDirichletFormula` becomes a theorem there. -/
theorem perronWeightedDirichletFormula_of_N_le_X (X : ℝ) (hX : 0 < X) (N : ℕ) (A : ℕ → ℂ)
    {c : ℝ} (hc : 0 < c) (hN : (N : ℝ) ≤ X) : perronWeightedDirichletFormula X N A c := by
  have h := perronWeightedDirichletVert_tendsto_max X hX N A hc
  unfold perronWeightedDirichletFormula
  have hmax : (∑ n ∈ Finset.Icc (1 : ℕ) N, A n * ((max 0 (1 - (n : ℝ) / X) : ℝ) : ℂ))
      = ∑ n ∈ Finset.Icc (1 : ℕ) N, A n * (1 - (n : ℂ) / X) := by
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hnX : (n : ℝ) ≤ X :=
      le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2) hN
    have hnonneg : (0 : ℝ) ≤ 1 - (n : ℝ) / X := by
      have hle : (n : ℝ) / X ≤ (1 : ℝ) := (div_le_one hX).mpr hnX
      linarith
    have hcz : ((1 - (n : ℝ) / X : ℝ) : ℂ) = (1 : ℂ) - (n : ℂ) / (X : ℂ) := by norm_cast
    show A n * ((max 0 (1 - (n : ℝ) / X) : ℝ) : ℂ) = A n * (1 - (n : ℂ) / X)
    rw [max_eq_right hnonneg, hcz]
  rw [hmax, ← residueBlock_eq_sum_one_sub X N A] at h
  exact h

/-- **Honest correction of §2abx.**  For `N > X` the statement `perronWeightedDirichletFormula X N A c`
— the contour limit equal to the *signed* block `Σ a_n − X⁻¹ Σ a_n n` — is **false**: the true limit is
the truncated block with `max(0, 1 − n/X)`.  Concrete counterexample `X = 1`, `N = 2`, `A = 1`:
signed block `= 2 − 3 = −1`, true limit `= 0`. -/
theorem not_perronWeightedDirichletFormula_one_two :
    ¬ perronWeightedDirichletFormula (1 : ℝ) 2 (fun _ => (1 : ℂ)) 1 := by
  intro hgap
  unfold perronWeightedDirichletFormula at hgap
  have hmax1 : ∀ n ∈ Finset.Icc (1 : ℕ) 2, (max 0 ((1 : ℝ) - (n : ℝ) / 1) : ℝ) = 0 := by
    intro n hn
    have hn2 : n ≤ 2 := (Finset.mem_Icc.mp hn).2
    have hc1 : (1 : ℕ) ≤ n := (Finset.mem_Icc.mp hn).1
    have hcase : n = 1 ∨ n = 2 := by omega
    rcases hcase with rfl | rfl <;> norm_num
  have hsum0 : (∑ n ∈ Finset.Icc (1 : ℕ) 2,
      ((1 : ℂ)) * ((max 0 (1 - (n : ℝ) / 1) : ℝ) : ℂ)) = (0 : ℂ) := by
    refine Finset.sum_eq_zero (fun n hn => ?_)
    rw [hmax1 n hn]
    simp
  have h := perronWeightedDirichletVert_tendsto_max (1 : ℝ) zero_lt_one 2 (fun _ => (1 : ℂ))
    zero_lt_one
  rw [hsum0] at h
  have hset : Finset.Icc (1 : ℕ) 2 = ({1, 2} : Finset ℕ) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      omega
    · intro h
      rcases h with rfl | rfl <;> norm_num
  have h1 : (∑ n ∈ Finset.Icc (1 : ℕ) 2, (fun _ => (1 : ℂ)) n) = (2 : ℂ) := by
    rw [hset, Finset.sum_pair (show (1 : ℕ) ≠ 2 by norm_num)]
    norm_num
  have h2 : (∑ n ∈ Finset.Icc (1 : ℕ) 2, (fun _ => (1 : ℂ)) n * (n : ℂ)) = (3 : ℂ) := by
    rw [hset, Finset.sum_pair (show (1 : ℕ) ≠ 2 by norm_num)]
    norm_num
  have hsigned : ((∑ n ∈ Finset.Icc (1 : ℕ) 2, (fun _ => (1 : ℂ)) n) - ((1 : ℝ) : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc (1 : ℕ) 2, (fun _ => (1 : ℂ)) n * (n : ℂ)) = (-1 : ℂ) := by
    rw [h1, h2]
    norm_num
  rw [hsigned] at hgap
  have hu := tendsto_nhds_unique hgap h
  exact absurd hu (by norm_num)
/-! ### §2ca — Appendix B.1 verbatim for Dirichlet polynomials: the endpoint half-value

`Goldbach.txt:3657–3661` states, for `A(s) = Σ_n a_n n^{-s}` and `A(x) = Σ_{n ≤ x} a_n`, that
`(1/2πi) ∫_{(c)} A(s) x^s/s ds = A(x)` for `x ∉ ℤ`, `c > 1`, "because" the single kernel
`(1/2πi) ∫ (x/n)^s ds/s` is `0` for `n > x`, `1` for `n < x`, and the endpoint `n = x` is carried by
the **half-value convention** — with the paper's own `x = M ∈ ℤ` case deferred to Appendix B.3.

For a finite Dirichlet polynomial (`N` terms, so no convergence hypothesis and no `c > 1`, only
`c > 0`) that whole paragraph is a theorem:

* `perronDirichletPoly` / `perronDirichletVert` — the two objects B.1 writes as integrals;
* `perronDirichletVert_eq_sum` — the termwise interchange is *finite*, hence an identity, not a
  hypothesis (the §2abx mechanism applied to the unweighted kernel `1/s`);
* `perronDirichletVert_tendsto_endpoint` — the limit is `Σ_{n ≤ N} a_n · w(x/n)` with
  `w = 1, 1/2, 0` (`perronEndpointWeight`);
* `perronDirichletVert_tendsto_paper` — the same limit in the paper's split form
  `Σ_{n < x} a_n + ½ · Σ_{n = x} a_n`;
* `perronDirichletVert_tendsto_sum_lt` — B.1's advertised conclusion when no index equals `x`.

No axiom and no `L`-function input is used; §2aby/§2abz handle the weighted kernel `1/(s(s+1))`. -/

/-- The finite Dirichlet polynomial `A(s) = Σ_{n≤N} a_n (X/n)^s` of Appendix B.1. -/
def perronDirichletPoly (X : ℝ) (N : ℕ) (A : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, A n * perronNum (X / (n : ℝ)) s

/-- The Appendix B.1 vertical Perron integral `I • ∫_{-T}^{T} A(c+it)/(c+it) dt`. -/
def perronDirichletVert (X : ℝ) (N : ℕ) (A : ℕ → ℂ) (c T : ℝ) : ℂ :=
  I • ∫ t : ℝ in (-T)..T, perronDirichletPoly X N A ((c : ℂ) + t * I) / ((c : ℂ) + t * I)

theorem perronDirichletVert_eq_sum (X : ℝ) (N : ℕ) (A : ℕ → ℂ) {c : ℝ} (hc : c ≠ 0) (T : ℝ) :
    perronDirichletVert X N A c T = ∑ n ∈ Finset.Icc 1 N, A n * perronVert (X / (n : ℝ)) c T := by
  unfold perronDirichletVert perronDirichletPoly
  rw [perronVert_sum (Finset.Icc 1 N) A (fun n => X / (n : ℝ)) hc T]

lemma perron_pos_div (X : ℝ) (hX : 0 < X) (N : ℕ) {n : ℕ} (hn : n ∈ Finset.Icc (1 : ℕ) N) :
    (0 : ℝ) < X / (n : ℝ) := by
  refine div_pos hX ?_
  have h1 : (1 : ℕ) ≤ n := (Finset.mem_Icc.mp hn).1
  exact_mod_cast (by omega : (0 : ℕ) < n)

/-- **Appendix B.1 for Dirichlet polynomials, proved.** `(1/(2πi))` times the truncated `c`-vertical
integral of `A(s) X^s / s` tends to the endpoint-weighted sum `Σ_{n≤N} a_n · w(X/n)`, with
`w = 1, 1/2, 0` according as the ratio is `> 1`, `= 1`, `< 1`.  Unconditional. -/
theorem perronDirichletVert_tendsto_endpoint (X : ℝ) (hX : 0 < X) (N : ℕ) (A : ℕ → ℂ)
    {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun T : ℝ => (1 / (2 * π * I : ℂ)) * perronDirichletVert X N A c T) Filter.atTop
      (nhds (∑ n ∈ Finset.Icc 1 N, A n * perronEndpointWeight (X / (n : ℝ)))) := by
  have hy : ∀ i ∈ Finset.Icc (1 : ℕ) N, (0 : ℝ) < X / (i : ℝ) :=
    fun i hi => perron_pos_div X hX N hi
  have h := perronVert_sum_tendsto_endpoint (Finset.Icc 1 N) A (fun i => X / (i : ℝ)) hy hc
  have h2 : (fun T : ℝ => (1 / (2 * π * I : ℂ)) * perronDirichletVert X N A c T)
      = fun T : ℝ => (1 / (2 * π * I : ℂ)) *
        ∑ i ∈ Finset.Icc 1 N, A i * perronVert (X / (i : ℝ)) c T := by
    funext T
    rw [perronDirichletVert_eq_sum X N A hc.ne' T]
  have h3 := h.const_mul (1 / (2 * π * I : ℂ))
  rw [one_div_two_pi_I_mul_left
    (∑ i ∈ Finset.Icc 1 N, A i * perronEndpointWeight (X / (i : ℝ)))] at h3
  rw [← h2] at h3
  exact h3

lemma perron_filter_lt (X : ℝ) (N : ℕ) :
    (Finset.Icc 1 N).filter (fun (n : ℕ) => 1 < X / (n : ℝ))
      = (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) < X) := by
  apply Finset.ext
  intro n
  constructor
  · intro h
    have hmem := (Finset.mem_filter.mp h).1
    have hn0 : (0 : ℝ) < (n : ℝ) := by
      have h1 : (1 : ℕ) ≤ n := (Finset.mem_Icc.mp hmem).1
      exact_mod_cast (by omega : (0 : ℕ) < n)
    exact Finset.mem_filter.mpr ⟨hmem, (one_lt_div hn0).mp (Finset.mem_filter.mp h).2⟩
  · intro h
    have hmem := (Finset.mem_filter.mp h).1
    have hn0 : (0 : ℝ) < (n : ℝ) := by
      have h1 : (1 : ℕ) ≤ n := (Finset.mem_Icc.mp hmem).1
      exact_mod_cast (by omega : (0 : ℕ) < n)
    exact Finset.mem_filter.mpr ⟨hmem, (one_lt_div hn0).mpr (Finset.mem_filter.mp h).2⟩

lemma perron_filter_eq (X : ℝ) (hX : 0 < X) (N : ℕ) :
    (Finset.Icc 1 N).filter (fun (n : ℕ) => X / (n : ℝ) = 1)
      = (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) = X) := by
  apply Finset.ext
  intro n
  constructor
  · intro h
    have hmem := (Finset.mem_filter.mp h).1
    have hn0 : (0 : ℝ) < (n : ℝ) := by
      have h1 : (1 : ℕ) ≤ n := (Finset.mem_Icc.mp hmem).1
      exact_mod_cast (by omega : (0 : ℕ) < n)
    refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
    have hx : X / (n : ℝ) = 1 := (Finset.mem_filter.mp h).2
    field_simp [hn0.ne'] at hx
    linarith
  · intro h
    have hmem := (Finset.mem_filter.mp h).1
    refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
    have h2 : (n : ℝ) = X := (Finset.mem_filter.mp h).2
    rw [h2]
    exact div_self (ne_of_gt hX)

/-- **The paper's B.1/B.3 reading**: full weight below the endpoint, half weight at it. -/
theorem perronDirichletVert_tendsto_paper (X : ℝ) (hX : 0 < X) (N : ℕ) (A : ℕ → ℂ)
    {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun T : ℝ => (1 / (2 * π * I : ℂ)) * perronDirichletVert X N A c T) Filter.atTop
      (nhds ((∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) < X), A n)
        + (1 / 2 : ℂ) * ∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) = X), A n)) := by
  have h := perronDirichletVert_tendsto_endpoint X hX N A hc
  have hw := perron_endpointWeight_sum (Finset.Icc 1 N) A (fun i => X / (i : ℝ))
  have h1 : (∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => 1 < X / (n : ℝ)), A n)
      = ∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) < X), A n := by
    rw [perron_filter_lt X N]
  have h2 : (∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => X / (n : ℝ) = 1), A n)
      = ∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) = X), A n := by
    rw [perron_filter_eq X hX N]
  rw [hw, h1, h2] at h
  exact h

/-- **Appendix B.1 verbatim** (`Goldbach.txt:3657–3661`): if no index equals `X` the truncated
integral tends to `Σ_{n < X} a_n`, and the terms `n > X` contribute nothing. -/
theorem perronDirichletVert_tendsto_sum_lt (X : ℝ) (hX : 0 < X) (N : ℕ) (A : ℕ → ℂ)
    {c : ℝ} (hc : 0 < c) (hXn : ∀ n ∈ Finset.Icc (1 : ℕ) N, (n : ℝ) ≠ X) :
    Filter.Tendsto (fun T : ℝ => (1 / (2 * π * I : ℂ)) * perronDirichletVert X N A c T) Filter.atTop
      (nhds (∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) < X), A n)) := by
  have h := perronDirichletVert_tendsto_paper X hX N A hc
  have hsum : (∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) = X), A n) = (0 : ℂ) := by
    refine Finset.sum_eq_zero (fun n hn => ?_)
    exact absurd (Finset.mem_filter.mp hn).2 (hXn n (Finset.mem_filter.mp hn).1)
  rw [hsum, mul_zero, add_zero] at h
  exact h
/-! ### §2cb — Appendix B.3 with its explicit truncated error, for Dirichlet polynomials

`Goldbach.txt:3669–3673` (Appendix B.3) states, with `c = 2 + ε'`, `T = N^{1+ε}`, `1 ≤ M ≤ 2N`:

`Σ_{n≤M} a_n = (1/2πi) ∫_{c-iT}^{c+iT} A(s) M^s/s ds + ½ a_M + O(M^c Σ_n |a_n| n^{-c} min(1, 1/(T|log(n/M)|)))`.

For a finite Dirichlet polynomial this stage delivers that statement with the error term in the shape
the contour argument actually produces:

* `perronDirichletVert_B3_error` and `perronDirichletVert_B3_normalized` — the defect of the truncated
  integral from the endpoint-weighted main term `Σ_{n<M} a_n + ½ Σ_{n=M} a_n` is at most
  `(1/2π) Σ_{n≤N} ‖a_n‖ · perronEndpointError c T (M/n)`, where `perronEndpointError` is the *exact*
  single-term quantity (`2·arctan(c/T)` at the endpoint, `2(M/n)^c/(|log(M/n)|·T)` away from it);
  `perronEndpointError_nonneg` and `perronEndpointError_ne_one` (which rewrites it via `rpow`) are the
  bookkeeping;
* `perronEndpointErrorMin` and `perronEndpointError_le_min` — B.3's `min(1, 1/(T|log|))` **shape**, with
  the endpoint carved out and saturated by the absolute constant `π`.  The carve-out is not cosmetic:
  with real division `1 / (T * |Real.log 1|) = 1 / 0 = 0`, so the paper's literal `min(1, ·)` evaluates
  to `0` at `n = M` — the opposite of the saturation its text describes;
* `perronDirichletVert_B3_error_far` and `perronDirichletVert_B3_error_rpow` — the same bound in the
  `min`-shape and then with the paper's `M^c n^{-c}` weight (`perron_rpow_div`,
  `perronEndpointErrorMin_eq_rpow`), under the explicit hypothesis that each index is either at the
  endpoint or at log-distance `≥ 1/T` from it;
* `norm_two_pi_mul_I` and `norm_one_div_two_pi_I_le` — the normalisation arithmetic.  `‖2πi‖ = 2π`
  also exists at `PerronTypeIReduction.lean:6778` as `norm_two_pi_I`; it is restated because
  `PerronContour.lean` deliberately imports only Mathlib.

Not delivered: the near-endpoint regime `0 < T·|log(M/n)| < 1` with `n ≠ M`.  There the
`1/(T|log|)` bound is *larger* than B.3's saturated term, so obtaining `≪ M^c n^{-c}` uniformly needs a
separate single-term estimate (comparing `∫_{-T}^{T} y^{it}/(c+it) dt` with the `y = 1` value instead of
with the residue).  Nothing is hidden: `hfar` is precisely the hypothesis a future stage must discharge,
and the unconditional B.3 bound is the `perronEndpointError` one. -/

lemma norm_two_pi_mul_I : ‖(2 * π * I : ℂ)‖ = 2 * π := by
  have h2 : ‖((2 : ℝ) : ℂ)‖ = (2 : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  have hpi : ‖((π : ℝ) : ℂ)‖ = π := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_of_lt Real.pi_pos)]
  rw [show (2 * π * I : ℂ) = ((2 : ℝ) : ℂ) * ((π : ℝ) : ℂ) * I from rfl, norm_mul, norm_mul, h2,
    hpi, Complex.norm_I]
  ring

lemma norm_one_div_two_pi_I_le : ‖(1 / (2 * π * I : ℂ))‖ ≤ 1 / (2 * π) := by
  rw [norm_div, norm_one, norm_two_pi_mul_I]

theorem perronEndpointError_ne_one {c T y : ℝ} (hy : 0 < y) (hy1 : y ≠ 1) :
    perronEndpointError c T y = 2 * (y ^ c / (|Real.log y| * T)) := by
  rw [perronEndpointError, if_neg hy1]
  have hrpow : Real.exp (c * Real.log y) = y ^ c := by
    rw [mul_comm, Real.rpow_def_of_pos hy]
  rw [hrpow, div_div]

theorem perronEndpointError_one_le_pi (c T : ℝ) : perronEndpointError c T 1 ≤ π := by
  rw [perronEndpointError, if_pos rfl]
  have h := Real.arctan_lt_pi_div_two (c / T)
  linarith

/-- Appendix B.3's error *shape*: `π` at the endpoint (the saturation the paper describes as "the
`min` saturates at 1, namely the endpoint term `a_M/2`") and `2 y^c · min(1, 1/(T|log y|))` away from
it.  Note the endpoint has to be carved out: `1 / (T * |Real.log 1|) = 1 / 0 = 0` in `ℝ`, so the
paper's `min(1, 1/(T|log(n/M)|))` written literally with real division gives `0`, not `1`, at `n = M`.
-/
def perronEndpointErrorMin (c T y : ℝ) : ℝ :=
  if y = 1 then π else 2 * (y ^ c * min 1 (1 / (T * |Real.log y|)))

theorem perronEndpointError_le_min {c T y : ℝ} (hT : 0 < T) (hy : 0 < y)
    (hfar : y = 1 ∨ 1 ≤ T * |Real.log y|) :
    perronEndpointError c T y ≤ perronEndpointErrorMin c T y := by
  rcases hfar with rfl | hfar
  · rw [perronEndpointErrorMin, if_pos rfl]
    exact perronEndpointError_one_le_pi c T
  · have hy1 : y ≠ 1 := by
      intro h
      rw [h] at hfar
      have : T * |Real.log (1 : ℝ)| = (0 : ℝ) := by simp
      linarith
    rw [perronEndpointErrorMin, if_neg hy1, perronEndpointError_ne_one hy hy1]
    have hlog : |Real.log y| ≠ 0 :=
      abs_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hy hy1)
    have hle : 1 / (T * |Real.log y|) ≤ 1 := by
      refine (div_le_one (mul_pos hT (abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hy hy1)))).mpr ?_
      exact hfar
    have hmin : min 1 (1 / (T * |Real.log y|)) = 1 / (T * |Real.log y|) := min_eq_right hle
    have hEq : (y ^ c / (|Real.log y| * T) : ℝ) = y ^ c * (1 / (T * |Real.log y|)) := by
      field_simp [hlog, ne_of_gt hT]
    rw [hEq, hmin]

theorem perron_rpow_div (M : ℝ) (hM : 0 < M) {n : ℕ} (hn0 : (0 : ℝ) < (n : ℝ)) (c : ℝ) :
    (M / (n : ℝ)) ^ c = M ^ c * (n : ℝ) ^ (-c) := by
  rw [Real.div_rpow (le_of_lt hM) hn0.le, Real.rpow_neg hn0.le, div_eq_mul_inv]

theorem perronEndpointErrorMin_eq_rpow (M : ℝ) (hM : 0 < M) {n : ℕ} (hn0 : (0 : ℝ) < (n : ℝ))
    (hnM : (n : ℝ) ≠ M) (c T : ℝ) :
    perronEndpointErrorMin c T (M / (n : ℝ))
      = 2 * (M ^ c * (n : ℝ) ^ (-c) * min 1 (1 / (T * |Real.log (M / (n : ℝ))|))) := by
  have hne : (M : ℝ) / (n : ℝ) ≠ 1 := by
    intro h
    exact hnM ((div_eq_one_iff_eq (ne_of_gt hn0)).mp h).symm
  rw [perronEndpointErrorMin, if_neg hne, perron_rpow_div M hM hn0 c]

/-- **Appendix B.3, delivered.**  For a Dirichlet polynomial, the truncated `c`-vertical Perron
integral differs from `2πi` times the endpoint-weighted sum (`<` part with weight `1`, `=` part with
weight `1/2`) by at most the explicit term-by-term error `Σ ‖a_n‖ · perronEndpointError c T (M/n)`.
No axiom, no `L`-function bound, no hypothesis on `A`. -/
theorem perronDirichletVert_B3_error (M : ℝ) (hM : 0 < M) (N : ℕ) (A : ℕ → ℂ)
    {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ‖perronDirichletVert M N A c T
        - (2 * π * I : ℂ) * ((∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) < M), A n)
          + (1 / 2 : ℂ) *
            ∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) = M), A n)‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖A n‖ * perronEndpointError c T (M / (n : ℝ)) := by
  have hy : ∀ i ∈ Finset.Icc (1 : ℕ) N, (0 : ℝ) < M / (i : ℝ) :=
    fun i hi => perron_pos_div M hM N hi
  have hW : ∑ n ∈ Finset.Icc 1 N, A n * perronEndpointWeight (M / (n : ℝ))
      = (∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) < M), A n)
        + (1 / 2 : ℂ) * ∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) = M), A n := by
    rw [perron_endpointWeight_sum, perron_filter_lt M N, perron_filter_eq M hM N]
  have hsum :=
    perronVert_sum_truncation_endpoint (Finset.Icc 1 N) A (fun n => M / (n : ℝ)) hy hc hT
  rw [perronDirichletVert_eq_sum M N A hc.ne' T, ← hW]
  exact hsum

/-- The same bound in Appendix B.3's advertised shape: the endpoint index is saturated by the
absolute constant `π`, the others carry the `min(1, 1/(T|log(M/n)|))` factor and the paper's
`M^c n^{-c}` weight.  Valid whenever every index is either at the endpoint or far enough from it
that `T |log(M/n)| ≥ 1`; the remaining near-endpoint regime is exactly what B.3's derivation does not
justify from the `1/(T|log|)` estimate. -/
theorem perronDirichletVert_B3_error_far (M : ℝ) (hM : 0 < M) (N : ℕ) (A : ℕ → ℂ)
    {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    (hfar : ∀ n ∈ Finset.Icc (1 : ℕ) N, (n : ℝ) = M ∨ 1 ≤ T * |Real.log (M / (n : ℝ))|) :
    ‖perronDirichletVert M N A c T
        - (2 * π * I : ℂ) * ((∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) < M), A n)
          + (1 / 2 : ℂ) *
            ∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) = M), A n)‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖A n‖ * perronEndpointErrorMin c T (M / (n : ℝ)) := by
  have h := perronDirichletVert_B3_error M hM N A hc hT
  have hconv : ∀ n ∈ Finset.Icc (1 : ℕ) N,
      M / (n : ℝ) = 1 ∨ 1 ≤ T * |Real.log (M / (n : ℝ))| := by
    intro n hn
    rcases hfar n hn with h | h
    · have h1 : (1 : ℕ) ≤ n := (Finset.mem_Icc.mp hn).1
      refine Or.inl ((div_eq_one_iff_eq (ne_of_gt ?_)).mpr ?_)
      · exact_mod_cast (by omega : (0 : ℕ) < n)
      · exact h.symm
    · exact Or.inr h
  refine le_trans h (Finset.sum_le_sum (fun n hn => ?_))
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact perronEndpointError_le_min hT (perron_pos_div M hM N hn) (hconv n hn)

/-- **The B.3 error as the paper writes it**, for indices away from the endpoint: the term
`‖a_n‖ · perronEndpointErrorMin` becomes `2 · M^c n^{-c} ‖a_n‖ · min(1, 1/(T|log(M/n)|))`. -/
theorem perronDirichletVert_B3_error_rpow (M : ℝ) (hM : 0 < M) (N : ℕ) (A : ℕ → ℂ)
    {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    (hfar : ∀ n ∈ Finset.Icc (1 : ℕ) N, (n : ℝ) = M ∨ 1 ≤ T * |Real.log (M / (n : ℝ))|)
    (hnoeq : ∀ n ∈ Finset.Icc (1 : ℕ) N, (n : ℝ) ≠ M) :
    ‖perronDirichletVert M N A c T
        - (2 * π * I : ℂ) *
          ∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) < M), A n‖
      ≤ ∑ n ∈ Finset.Icc 1 N,
        ‖A n‖ * (2 * (M ^ c * (n : ℝ) ^ (-c)
          * min 1 (1 / (T * |Real.log (M / (n : ℝ))|)))) := by
  have h := perronDirichletVert_B3_error_far M hM N A hc hT hfar
  have hW : (∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) = M), A n) = (0 : ℂ) := by
    refine Finset.sum_eq_zero (fun n hn => ?_)
    exact absurd (Finset.mem_filter.mp hn).2 (hnoeq n (Finset.mem_filter.mp hn).1)
  have hmin : ∀ n ∈ Finset.Icc (1 : ℕ) N,
      perronEndpointErrorMin c T (M / (n : ℝ))
        = 2 * (M ^ c * (n : ℝ) ^ (-c) * min 1 (1 / (T * |Real.log (M / (n : ℝ))|))) := by
    intro n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by
      have h1 : (1 : ℕ) ≤ n := (Finset.mem_Icc.mp hn).1
      exact_mod_cast (by omega : (0 : ℕ) < n)
    exact perronEndpointErrorMin_eq_rpow M hM hn0 (hnoeq n hn) c T
  have hsub : (∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) < M), A n)
      + (1 / 2 : ℂ) * ∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) = M), A n
      = ∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) < M), A n := by
    rw [hW, mul_zero, add_zero]
  rw [hsub] at h
  refine le_trans h (Finset.sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left (hmin n hn).le
    (norm_nonneg _)))

lemma perronEndpointError_nonneg {c T y : ℝ} (hc : 0 < c) (hT : 0 < T) :
    0 ≤ perronEndpointError c T y := by
  rw [perronEndpointError]
  split
  · have hcT : 0 ≤ c / T := div_nonneg hc.le (le_of_lt hT)
    have ha := Real.arctan_nonneg.mpr hcT
    linarith
  · refine mul_nonneg zero_le_two ?_
    refine div_nonneg (div_nonneg (le_of_lt (Real.exp_pos _)) (abs_nonneg _)) (le_of_lt hT)

/-- **Appendix B.3 as the paper states it**: the *normalised* truncated integral, the endpoint-weighted
main term, and the explicit error `≲ (1/2π) Σ ‖a_n‖ · perronEndpointError c T (M/n)`. -/
theorem perronDirichletVert_B3_normalized (M : ℝ) (hM : 0 < M) (N : ℕ) (A : ℕ → ℂ)
    {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ‖(1 / (2 * π * I : ℂ)) * perronDirichletVert M N A c T
        - ((∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) < M), A n)
          + (1 / 2 : ℂ) *
            ∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) = M), A n)‖
      ≤ (1 / (2 * π)) * ∑ n ∈ Finset.Icc 1 N, ‖A n‖ * perronEndpointError c T (M / (n : ℝ)) := by
  set W := (∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) < M), A n)
    + (1 / 2 : ℂ) * ∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) = M), A n with hW
  have h := perronDirichletVert_B3_error M hM N A hc hT
  have hEq : (1 / (2 * π * I : ℂ)) * perronDirichletVert M N A c T - W
      = (1 / (2 * π * I : ℂ)) * (perronDirichletVert M N A c T - (2 * π * I : ℂ) * W) := by
    rw [mul_sub, one_div_two_pi_I_mul_left W]
  have hsum : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖A n‖ * perronEndpointError c T (M / (n : ℝ)) :=
    Finset.sum_nonneg (fun n _ => mul_nonneg (norm_nonneg _) (perronEndpointError_nonneg hc hT))
  calc ‖(1 / (2 * π * I : ℂ)) * perronDirichletVert M N A c T - W‖
      = ‖(1 / (2 * π * I : ℂ)) * (perronDirichletVert M N A c T - (2 * π * I : ℂ) * W)‖ :=
        congrArg norm hEq
    _ ≤ ‖(1 / (2 * π * I : ℂ))‖ * ‖perronDirichletVert M N A c T - (2 * π * I : ℂ) * W‖ :=
        norm_mul_le _ _
    _ ≤ ‖(1 / (2 * π * I : ℂ))‖ *
        ∑ n ∈ Finset.Icc 1 N, ‖A n‖ * perronEndpointError c T (M / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ ≤ (1 / (2 * π)) *
        ∑ n ∈ Finset.Icc 1 N, ‖A n‖ * perronEndpointError c T (M / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right norm_one_div_two_pi_I_le hsum
/-! ### §2cc: the near-endpoint regime, so Appendix B.3's `min(1, 1/(T|log y|))` shape is unconditional

§2cb delivered B.3 (`Goldbach.txt:3669–3673`) with its explicit error `2 y^c/(T|log y|)`, and its
`min`-shape needed the side condition `y = 1 ∨ 1 ≤ T|log y|` because in the regime
`0 < T|log y| < 1` the paper's `min` saturates at `1`, i.e. claims a bound *not* blowing up like
`1/|log y|`.  That regime is what this section proves.

The mechanism is the kernel *difference*: the pole at `s = 0` cancels between `perronKernel y s` and
`perronKernel 1 s`, so `‖(y^s − 1)/s‖ ≤ 2|log y|·exp(|log y|·‖s‖)` has no pole at all, and integrating
over `[-T,T]` gives `4T|log y|·exp(|log y|(c+T))` — a bound with the crucial factor `T|log y|`.  For
`T|log y| ≤ 1` and `T ≥ 1` this is `≤ 4e^{c+1}`, uniformly in `T` and in `y`.  Adding the exact
endpoint error `2 arctan(c/T) ≤ π` (`perronVert_one_error`) and the gap `‖πi − 2πi·w(y)‖ = π` for
`y ≠ 1`, then converting `1 ≤ e^c·y^c` (which needs `|log y| ≤ 1`), gives `perronVert_truncation_near`.

`perronMinConst c := max 1 (perronNearConst c / 2)` then dominates *both* regimes, and
`perronVert_truncation_minC` / `perronDirichletVert_B3_min` / `perronDirichletVert_B3_min_normalized`
state B.3 in the paper's shape with **no** near-endpoint hypothesis — only `c > 0`, `T ≥ 1`, and (as
in the paper) `M > 0`.  The constant is explicit and depends on `c`; the paper's `O`/`≲` hides
exactly that dependence, which is why the statement here is a theorem rather than an asymptotic claim.
Also new: `perronVert_sum_truncation_endpoint_le`, the same summation engine with an arbitrary
term-wise bound, so future sharper single-term estimates can be plugged in without redoing the
triangle-inequality bookkeeping. -/
lemma norm_exp_sub_one_le_two_mul (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ * Real.exp ‖z‖ := by
  have hexp : (1 : ℝ) ≤ Real.exp ‖z‖ := by
    have hz := norm_nonneg z
    have hh := Real.add_one_le_exp ‖z‖
    linarith
  rcases le_total ‖z‖ 1 with h | h
  · calc ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := Complex.norm_exp_sub_one_le h
      _ ≤ 2 * ‖z‖ * Real.exp ‖z‖ :=
        le_mul_of_one_le_right (mul_nonneg zero_le_two (norm_nonneg _)) hexp
  · have h2 : (2 : ℝ) ≤ 2 * ‖z‖ := by linarith
    have htri : ‖Complex.exp z - 1‖ ≤ ‖Complex.exp z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    rw [norm_one] at htri
    calc ‖Complex.exp z - 1‖ ≤ ‖Complex.exp z‖ + 1 := htri
      _ ≤ Real.exp ‖z‖ + 1 := add_le_add (Complex.norm_exp_le_exp_norm z) (le_refl 1)
      _ ≤ Real.exp ‖z‖ + Real.exp ‖z‖ := add_le_add (le_refl (Real.exp ‖z‖)) hexp
      _ = 2 * Real.exp ‖z‖ := by ring
      _ ≤ 2 * ‖z‖ * Real.exp ‖z‖ :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)

lemma norm_c_add_tI_le (c t : ℝ) : ‖(c : ℂ) + t * I‖ ≤ |c| + |t| := by
  have hn : ‖(t : ℝ) * I‖ = |t| := by
    rw [show (t : ℝ) * I = ((t : ℝ) : ℂ) * I from rfl, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  calc ‖(c : ℂ) + t * I‖ ≤ ‖(c : ℂ)‖ + ‖(t : ℝ) * I‖ := norm_add_le _ _
    _ = |c| + |t| := by rw [Complex.norm_real, Real.norm_eq_abs, hn]

lemma norm_add_three {α : Type*} [SeminormedAddCommGroup α] (x y z : α) :
    ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
  calc ‖x + y + z‖ ≤ ‖x + y‖ + ‖z‖ := norm_add_le _ _
    _ ≤ (‖x‖ + ‖y‖) + ‖z‖ := add_le_add (norm_add_le x y) (le_refl ‖z‖)

lemma norm_pi_I_eq_pi : ‖(π : ℂ) * I‖ = π := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le,
    Complex.norm_I, mul_one]

@[simp] lemma perronKernel_one (s : ℂ) : perronKernel 1 s = (1 : ℂ) / s := by
  simp only [perronKernel, perronNum, Real.log_one, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero]

/-- **Pointwise kernel-difference bound.**  The pole cancels in the difference with the endpoint
kernel, which is what makes the near-endpoint regime bounded uniformly in `T`:
`‖perronKernel y (c+it) − perronKernel 1 (c+it)‖ ≤ 2|log y|·exp(|log y|(|c|+|t|))`. -/
lemma perronKernel_diff_norm_le (y : ℝ) {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    ‖perronKernel y (c + t * I) - perronKernel 1 (c + t * I)‖
      ≤ 2 * |Real.log y| * Real.exp (|Real.log y| * (|c| + |t|)) := by
  have hre : |c| ≤ ‖(c : ℂ) + t * I‖ := by
    have := Complex.abs_re_le_norm ((c : ℂ) + t * I)
    simpa using this
  have hpos : 0 < ‖(c : ℂ) + t * I‖ := lt_of_lt_of_le (abs_pos.mpr hc) hre
  have hEq : perronKernel y (c + t * I) - perronKernel 1 (c + t * I)
      = (Complex.exp ((c + t * I) * (Real.log y : ℂ)) - 1) / (c + t * I) := by
    rw [perronKernel, perronKernel_one, ← sub_div, perronNum]
  have hz : ‖(c + t * I) * (Real.log y : ℂ)‖ = ‖(c : ℂ) + t * I‖ * |Real.log y| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := norm_exp_sub_one_le_two_mul ((c + t * I) * (Real.log y : ℂ))
  rw [hz] at h1
  have hinv : (0 : ℝ) ≤ ‖(c : ℂ) + t * I‖⁻¹ := inv_nonneg.mpr hpos.le
  calc ‖perronKernel y (c + t * I) - perronKernel 1 (c + t * I)‖
      = ‖(Complex.exp ((c + t * I) * (Real.log y : ℂ)) - 1) / (c + t * I)‖ :=
        congrArg norm hEq
    _ = ‖Complex.exp ((c + t * I) * (Real.log y : ℂ)) - 1‖ * ‖(c : ℂ) + t * I‖⁻¹ := by
        rw [← div_eq_mul_inv, norm_div]
    _ ≤ (2 * (‖(c : ℂ) + t * I‖ * |Real.log y|)
          * Real.exp (‖(c : ℂ) + t * I‖ * |Real.log y|)) * ‖(c : ℂ) + t * I‖⁻¹ :=
        mul_le_mul_of_nonneg_right h1 hinv
    _ = 2 * |Real.log y| * Real.exp (‖(c : ℂ) + t * I‖ * |Real.log y|) := by
        field_simp [ne_of_gt hpos]
    _ ≤ 2 * |Real.log y| * Real.exp (|Real.log y| * (|c| + |t|)) := by
        have hm : ‖(c : ℂ) + t * I‖ * |Real.log y| ≤ |Real.log y| * (|c| + |t|) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (norm_c_add_tI_le c t) (abs_nonneg (Real.log y))
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hm)
          (mul_nonneg zero_le_two (abs_nonneg (Real.log y)))

lemma continuous_perronKernel_vert (y : ℝ) {c : ℝ} (hc : 0 < c) :
    Continuous (fun t : ℝ => perronKernel y (c + t * I)) := by
  have hne : ∀ t : ℝ, (c : ℂ) + t * I ≠ 0 := by
    intro t h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, mul_one, add_zero, Complex.zero_re] at this
    rw [this] at hc
    linarith
  refine ((continuous_perronNum y).comp (by fun_prop :
    Continuous (fun t : ℝ => (c : ℂ) + t * I))).div (by fun_prop) (fun t => hne t)

/-- **Kernel-difference vertical bound**: the truncated Perron integral at `y` and at the endpoint
`1` differ by at most `4T|log y|·exp(|log y|(c+T))`.  The factor `T|log y|` is what makes the
near-endpoint regime `T|log y| ≤ 1` bounded *independently of `T`*. -/
theorem perronVert_sub_one_norm_le (y : ℝ) {c : ℝ} (hc : 0 < c) {T : ℝ} (hT : 0 ≤ T) :
    ‖perronVert y c T - perronVert 1 c T‖
      ≤ 4 * T * |Real.log y| * Real.exp (|Real.log y| * (c + T)) := by
  have hf : IntervalIntegrable (fun t : ℝ => perronKernel y (c + t * I)) volume (-T) T :=
    (continuous_perronKernel_vert y hc).intervalIntegrable (-T) T
  have hg : IntervalIntegrable (fun t : ℝ => perronKernel 1 (c + t * I)) volume (-T) T :=
    (continuous_perronKernel_vert (1 : ℝ) hc).intervalIntegrable (-T) T
  have hle : -T ≤ T := by linarith
  have hsub : perronVert y c T - perronVert 1 c T
      = I * ∫ t : ℝ in (-T)..T, (perronKernel y (c + t * I) - perronKernel 1 (c + t * I)) := by
    rw [perronVert, perronVert, ← smul_sub, ← intervalIntegral.integral_sub hf hg, smul_eq_mul]
  rw [hsub, norm_mul, Complex.norm_I, one_mul]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := T)
    (C := 2 * |Real.log y| * Real.exp (|Real.log y| * (c + T))) ?_).trans ?_
  · intro t ht
    have ht' : t ∈ Set.uIoc (-T) T := ht
    rw [Set.uIoc_of_le hle] at ht'
    have habstub : |t| ≤ T := abs_le.mpr ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    have hct : |c| + |t| ≤ c + T := by
      rw [abs_of_nonneg hc.le]
      linarith
    refine (perronKernel_diff_norm_le y hc.ne' t).trans
      (mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two (abs_nonneg (Real.log y))))
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hct (abs_nonneg (Real.log y)))
  · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ T - -T)]
    nlinarith [Real.exp_nonneg (|Real.log y| * (c + T))]

/-- Near-endpoint specialization: if `T ≥ 1` and `T·|log y| ≤ 1` then
`‖perronVert y c T − perronVert 1 c T‖ ≤ 4·exp(c+1)`, with no `T` and no `|log y|` on the right. -/
theorem perronVert_sub_one_norm_le_near (y : ℝ) {c : ℝ} (hc : 0 < c) {T : ℝ} (hT : 1 ≤ T)
    (hnear : T * |Real.log y| ≤ 1) :
    ‖perronVert y c T - perronVert 1 c T‖ ≤ 4 * Real.exp (c + 1) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hLle : |Real.log y| ≤ 1 := by
    by_contra h
    rw [not_le] at h
    have hgt : (1 : ℝ) < T * |Real.log y| := by nlinarith
    linarith
  have hLT : |Real.log y| * T ≤ 1 := by
    rw [mul_comm]
    exact hnear
  have hexp : |Real.log y| * (c + T) ≤ c + 1 := by
    have h1 : |Real.log y| * c ≤ 1 * c := mul_le_mul_of_nonneg_right hLle hc.le
    calc |Real.log y| * (c + T) = |Real.log y| * c + |Real.log y| * T := by ring
      _ ≤ 1 * c + 1 := add_le_add h1 hLT
      _ = c + 1 := by ring
  have hB : 4 * T * |Real.log y| * Real.exp (|Real.log y| * (c + T))
      ≤ 4 * T * |Real.log y| * Real.exp (c + 1) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hT0.le) (abs_nonneg (Real.log y)))
  have hC : 4 * T * |Real.log y| * Real.exp (c + 1) ≤ 4 * Real.exp (c + 1) := by
    nlinarith [hnear, Real.exp_nonneg (c + 1)]
  exact le_trans (perronVert_sub_one_norm_le y hc hT0.le) (le_trans hB hC)

/-- The constant absorbing the near-endpoint regime of Appendix B.3. -/
def perronNearConst (c : ℝ) : ℝ := (4 * Real.exp (c + 1) + 2 * π) * Real.exp c

/-- **Appendix B.3 near the endpoint, delivered.**  For `T ≥ 1` and `T·|log y| ≤ 1`, the truncated
vertical integral is within `perronNearConst c · y^c` of `2πi·w(y)` — no `1/|log y|` blow-up.  This is
exactly the regime the `1/(T|log y|)` estimate of B.3 cannot reach, and it is what makes the paper's
`min(1, 1/(T|log y|))` shape unconditional. -/
theorem perronVert_truncation_near (y : ℝ) (hy : 0 < y) (hy1 : y ≠ 1) {c : ℝ} (hc : 0 < c)
    {T : ℝ} (hT : 1 ≤ T) (hnear : T * |Real.log y| ≤ 1) :
    ‖perronVert y c T - (2 * π * I : ℂ) * perronEndpointWeight y‖
      ≤ perronNearConst c * y ^ c := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hLle : |Real.log y| ≤ 1 := by
    by_contra h
    rw [not_le] at h
    have hgt : (1 : ℝ) < T * |Real.log y| := by nlinarith
    linarith
  have hnear' := perronVert_sub_one_norm_le_near y hc hT hnear
  have hare : 2 * Real.arctan (c / T) ≤ π := by
    have := Real.arctan_lt_pi_div_two (c / T)
    linarith
  have hend : ‖perronVert 1 c T - (π : ℂ) * I‖ ≤ π := by
    rw [perronVert_one_error hc hT0]
    exact hare
  have hlog : -(c : ℝ) ≤ c * Real.log y := by
    have h := abs_le.mp hLle
    nlinarith
  have hrpow : Real.exp (-(c : ℝ)) ≤ y ^ c := by
    have h : Real.exp (-(c : ℝ)) ≤ Real.exp (c * Real.log y) := Real.exp_le_exp.mpr hlog
    rw [← mul_comm, ← Real.rpow_def_of_pos hy] at h
    exact h
  have hyc : (1 : ℝ) ≤ Real.exp c * y ^ c := by
    have hsum : (-(c : ℝ)) + c = 0 := by ring
    have h1 : Real.exp (-(c : ℝ)) * Real.exp c = 1 := by
      rw [← Real.exp_add, hsum, Real.exp_zero]
    have h2 : Real.exp (-(c : ℝ)) * Real.exp c ≤ y ^ c * Real.exp c :=
      mul_le_mul_of_nonneg_right hrpow (Real.exp_nonneg _)
    nlinarith [Real.exp_nonneg c]
  have hwv : perronEndpointWeight y = (0 : ℂ) ∨ perronEndpointWeight y = (1 : ℂ) := by
    rcases lt_or_gt_of_ne hy1 with h | h
    · exact Or.inl (by
        rw [perronEndpointWeight, if_neg (by linarith : ¬((1 : ℝ) < y)), if_neg hy1])
    · exact Or.inr (by rw [perronEndpointWeight, if_pos h])
  have hgap : ∀ (w : ℂ), w = 0 ∨ w = 1 → ‖(π : ℂ) * I - (2 * π * I : ℂ) * w‖ = π := by
    intro w hw
    rcases hw with rfl | rfl
    · rw [mul_zero, sub_zero, norm_pi_I_eq_pi]
    · rw [mul_one]
      have h : (π : ℂ) * I - 2 * π * I = -((π : ℂ) * I) := by ring
      rw [h, norm_neg, norm_pi_I_eq_pi]
  have hA : (0 : ℝ) ≤ 4 * Real.exp (c + 1) + 2 * π := by
    nlinarith [Real.exp_nonneg (c + 1), Real.pi_pos.le]
  obtain hwr | hwr := hwv
  · rw [hwr]
    have hg := hgap (0 : ℂ) (Or.inl rfl)
    have hsum : perronVert y c T - (2 * π * I : ℂ) * (0 : ℂ)
        = (perronVert y c T - perronVert 1 c T) + (perronVert 1 c T - (π : ℂ) * I)
          + ((π : ℂ) * I - (2 * π * I : ℂ) * (0 : ℂ)) := by ring
    refine (calc ‖perronVert y c T - (2 * π * I : ℂ) * (0 : ℂ)‖
          = ‖(perronVert y c T - perronVert 1 c T) + (perronVert 1 c T - (π : ℂ) * I)
              + ((π : ℂ) * I - (2 * π * I : ℂ) * (0 : ℂ))‖ := by rw [hsum]
        _ ≤ ‖perronVert y c T - perronVert 1 c T‖ + ‖perronVert 1 c T - (π : ℂ) * I‖
              + ‖(π : ℂ) * I - (2 * π * I : ℂ) * (0 : ℂ)‖ := norm_add_three _ _ _
        _ ≤ 4 * Real.exp (c + 1) + π + π := by
            rw [hg]
            linarith [hnear', hend]
        _ = 4 * Real.exp (c + 1) + 2 * π := by ring
        _ ≤ perronNearConst c * y ^ c := by
            rw [perronNearConst, mul_assoc]
            exact le_mul_of_one_le_right hA hyc)
  · rw [hwr]
    have hg := hgap (1 : ℂ) (Or.inr rfl)
    have hsum : perronVert y c T - (2 * π * I : ℂ) * (1 : ℂ)
        = (perronVert y c T - perronVert 1 c T) + (perronVert 1 c T - (π : ℂ) * I)
          + ((π : ℂ) * I - (2 * π * I : ℂ) * (1 : ℂ)) := by ring
    refine (calc ‖perronVert y c T - (2 * π * I : ℂ) * (1 : ℂ)‖
          = ‖(perronVert y c T - perronVert 1 c T) + (perronVert 1 c T - (π : ℂ) * I)
              + ((π : ℂ) * I - (2 * π * I : ℂ) * (1 : ℂ))‖ := by rw [hsum]
        _ ≤ ‖perronVert y c T - perronVert 1 c T‖ + ‖perronVert 1 c T - (π : ℂ) * I‖
              + ‖(π : ℂ) * I - (2 * π * I : ℂ) * (1 : ℂ)‖ := norm_add_three _ _ _
        _ ≤ 4 * Real.exp (c + 1) + π + π := by
            rw [hg]
            linarith [hnear', hend]
        _ = 4 * Real.exp (c + 1) + 2 * π := by ring
        _ ≤ perronNearConst c * y ^ c := by
            rw [perronNearConst, mul_assoc]
            exact le_mul_of_one_le_right hA hyc)

/-- The explicit constant behind Appendix B.3's `≲`: it dominates the `1` of the far regime and the
`perronNearConst c / 2` of the near regime, which is what the paper hides inside `O`. -/
def perronMinConst (c : ℝ) : ℝ := max 1 (perronNearConst c / 2)

/-- Appendix B.3's advertised error shape, with the `y = 1` endpoint saturated by `π` and every other
index carrying `min(1, 1/(T|log y|))` — now with a *proved* constant, so no side condition on how
close `y` is to the endpoint is needed. -/
def perronEndpointErrorMinC (c T y : ℝ) : ℝ :=
  if y = 1 then π else perronMinConst c * (2 * (y ^ c * min 1 (1 / (T * |Real.log y|))))

lemma perronEndpointErrorMinC_nonneg (c : ℝ) {T : ℝ} (hT : 0 ≤ T) (y : ℝ) (hy : 0 < y) :
    0 ≤ perronEndpointErrorMinC c T y := by
  rw [perronEndpointErrorMinC]
  split
  · exact le_of_lt Real.pi_pos
  · have hposC : 0 ≤ perronMinConst c := by
      rw [perronMinConst]
      exact le_trans (le_of_lt one_pos) (le_max_left 1 _)
    refine mul_nonneg hposC
      (mul_nonneg zero_le_two (mul_nonneg (Real.rpow_nonneg hy.le c) ?_))
    exact le_min (le_of_lt one_pos)
      (div_nonneg zero_le_one (mul_nonneg hT (abs_nonneg (Real.log y))))

/-- **Single-term B.3 in the paper's shape, unconditional.**  §2cb needed the hypothesis
`y = 1 ∨ 1 ≤ T|log y|`; the missing near-endpoint regime `T|log y| ≤ 1` is now covered by
`perronVert_truncation_near`, so the only remaining hypothesis is `T ≥ 1`. -/
theorem perronVert_truncation_minC (y : ℝ) (hy : 0 < y) {c : ℝ} (hc : 0 < c) {T : ℝ}
    (hT : 1 ≤ T) :
    ‖perronVert y c T - (2 * π * I : ℂ) * perronEndpointWeight y‖
      ≤ perronEndpointErrorMinC c T y := by
  have hT0 : (0 : ℝ) < T := by linarith
  rcases eq_or_ne y 1 with rfl | hy1
  · rw [perronEndpointErrorMinC, if_pos rfl]
    exact le_trans (perronVert_truncation_endpoint (1 : ℝ) zero_lt_one hc hT0)
      (perronEndpointError_one_le_pi c T)
  · rw [perronEndpointErrorMinC, if_neg hy1]
    have hLne : Real.log y ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hy hy1
    have hTLpos : 0 < T * |Real.log y| := mul_pos hT0 (abs_pos.mpr hLne)
    rcases le_total (T * |Real.log y|) 1 with hnear | hfar
    · have hmin : min 1 (1 / (T * |Real.log y|)) = 1 :=
        min_eq_left ((one_le_div hTLpos).mpr hnear)
      have h2 : perronNearConst c ≤ 2 * perronMinConst c := by
        rw [perronMinConst]
        have hle := le_max_right 1 (perronNearConst c / 2)
        linarith
      have hn := perronVert_truncation_near y hy hy1 hc hT hnear
      refine le_trans hn ?_
      rw [hmin, mul_one]
      have hgoal : perronMinConst c * (2 * y ^ c) = (2 * perronMinConst c) * y ^ c := by ring
      rw [hgoal]
      exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hy.le c)
    · have hmin : min 1 (1 / (T * |Real.log y|)) = 1 / (T * |Real.log y|) :=
        min_eq_right ((div_le_one hTLpos).mpr hfar)
      have hEq : perronEndpointError c T y = 2 * (y ^ c * (1 / (T * |Real.log y|))) := by
        rw [perronEndpointError_ne_one hy hy1]
        field_simp [hLne, ne_of_gt hT0]
      have hA : 0 ≤ 2 * (y ^ c * (1 / (T * |Real.log y|))) := by
        refine mul_nonneg zero_le_two
          (mul_nonneg (Real.rpow_nonneg hy.le c) (div_nonneg zero_le_one hTLpos.le))
      have hone : (1 : ℝ) ≤ perronMinConst c := by
        rw [perronMinConst]
        exact le_max_left 1 _
      refine le_trans (perronVert_truncation_endpoint y hy hc hT0) ?_
      rw [hEq, hmin]
      exact le_mul_of_one_le_left hA hone

/-- Summation form of the endpoint-aware truncation bound with an *arbitrary* term-wise bound, so a
sharper single-term estimate can be plugged in without redoing the triangle-inequality bookkeeping. -/
theorem perronVert_sum_truncation_endpoint_le {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (y : ι → ℝ) {c T : ℝ} (E : ι → ℝ)
    (hE : ∀ i ∈ s,
      ‖perronVert (y i) c T - (2 * π * I : ℂ) * perronEndpointWeight (y i)‖ ≤ E i) :
    ‖∑ i ∈ s, a i * perronVert (y i) c T
        - (2 * π * I : ℂ) * ∑ i ∈ s, a i * perronEndpointWeight (y i)‖
      ≤ ∑ i ∈ s, ‖a i‖ * E i := by
  have hterm : ∑ i ∈ s, a i * ((2 * π * I : ℂ) * perronEndpointWeight (y i))
      = (2 * π * I : ℂ) * ∑ i ∈ s, a i * perronEndpointWeight (y i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hdecomp : ∑ i ∈ s, a i * perronVert (y i) c T
      - (2 * π * I : ℂ) * ∑ i ∈ s, a i * perronEndpointWeight (y i)
      = ∑ i ∈ s, a i * (perronVert (y i) c T
          - (2 * π * I : ℂ) * perronEndpointWeight (y i)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, hterm]
  rw [hdecomp]
  calc ‖∑ i ∈ s, a i * (perronVert (y i) c T
        - (2 * π * I : ℂ) * perronEndpointWeight (y i))‖
      ≤ ∑ i ∈ s, ‖a i * (perronVert (y i) c T
          - (2 * π * I : ℂ) * perronEndpointWeight (y i))‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, ‖a i‖ * ‖perronVert (y i) c T
        - (2 * π * I : ℂ) * perronEndpointWeight (y i)‖ := by
        apply Finset.sum_congr rfl; intro i _; rw [norm_mul]
    _ ≤ ∑ i ∈ s, ‖a i‖ * E i := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (hE i hi) (norm_nonneg _)

/-- **Appendix B.3 delivered without a near-endpoint hypothesis.**  For a Dirichlet polynomial the
truncated `c`-vertical integral differs from the endpoint-weighted sum by at most
`Σ ‖A n‖ · perronEndpointErrorMinC c T (M/n)`, i.e. the paper's
`M^c n^{-c} min(1, 1/(T|log(n/M)|))` shape with the constant made explicit.  Only `c > 0` and `T ≥ 1`
are used. -/
theorem perronDirichletVert_B3_min (M : ℝ) (hM : 0 < M) (N : ℕ) (A : ℕ → ℂ)
    {c T : ℝ} (hc : 0 < c) (hT : 1 ≤ T) :
    ‖perronDirichletVert M N A c T
        - (2 * π * I : ℂ) * ((∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) < M), A n)
          + (1 / 2 : ℂ) *
            ∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) = M), A n)‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖A n‖ * perronEndpointErrorMinC c T (M / (n : ℝ)) := by
  have hy : ∀ i ∈ Finset.Icc (1 : ℕ) N, (0 : ℝ) < M / (i : ℝ) :=
    fun i hi => perron_pos_div M hM N hi
  have hW : ∑ n ∈ Finset.Icc 1 N, A n * perronEndpointWeight (M / (n : ℝ))
      = (∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) < M), A n)
        + (1 / 2 : ℂ) * ∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) = M), A n := by
    rw [perron_endpointWeight_sum, perron_filter_lt M N, perron_filter_eq M hM N]
  have h := perronVert_sum_truncation_endpoint_le (Finset.Icc 1 N) A (fun n => M / (n : ℝ))
    (fun n => perronEndpointErrorMinC c T (M / (n : ℝ)))
    (fun n hn => perronVert_truncation_minC (M / (n : ℝ)) (hy n hn) hc hT)
  rw [perronDirichletVert_eq_sum M N A hc.ne' T, ← hW]
  exact h

/-- The normalised form of the unconditional B.3 bound: `1/(2πi)` in front of the integral, matching
the way the paper writes the error term `≲ (1/2π) Σ ‖a_n‖ · (…)`. -/
theorem perronDirichletVert_B3_min_normalized (M : ℝ) (hM : 0 < M) (N : ℕ) (A : ℕ → ℂ)
    {c T : ℝ} (hc : 0 < c) (hT : 1 ≤ T) :
    ‖(1 / (2 * π * I : ℂ)) * perronDirichletVert M N A c T
        - ((∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) < M), A n)
          + (1 / 2 : ℂ) *
            ∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) = M), A n)‖
      ≤ (1 / (2 * π)) *
        ∑ n ∈ Finset.Icc 1 N, ‖A n‖ * perronEndpointErrorMinC c T (M / (n : ℝ)) := by
  have hT0 : (0 : ℝ) ≤ T := by linarith
  set W := (∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) < M), A n)
    + (1 / 2 : ℂ) * ∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ℝ) = M), A n with hW
  have h := perronDirichletVert_B3_min M hM N A hc hT
  have hEq : (1 / (2 * π * I : ℂ)) * perronDirichletVert M N A c T - W
      = (1 / (2 * π * I : ℂ)) * (perronDirichletVert M N A c T - (2 * π * I : ℂ) * W) := by
    rw [mul_sub, one_div_two_pi_I_mul_left W]
  have hE : ∀ n ∈ Finset.Icc (1 : ℕ) N, 0 ≤ perronEndpointErrorMinC c T (M / (n : ℝ)) :=
    fun n hn => perronEndpointErrorMinC_nonneg c hT0 (M / (n : ℝ))
      (perron_pos_div M hM N hn)
  have hsum : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖A n‖ * perronEndpointErrorMinC c T (M / (n : ℝ)) :=
    Finset.sum_nonneg (fun n hn => mul_nonneg (norm_nonneg _) (hE n hn))
  calc ‖(1 / (2 * π * I : ℂ)) * perronDirichletVert M N A c T - W‖
      = ‖(1 / (2 * π * I : ℂ)) * (perronDirichletVert M N A c T - (2 * π * I : ℂ) * W)‖ :=
        congrArg norm hEq
    _ ≤ ‖(1 / (2 * π * I : ℂ))‖ * ‖perronDirichletVert M N A c T - (2 * π * I : ℂ) * W‖ :=
        norm_mul_le _ _
    _ ≤ ‖(1 / (2 * π * I : ℂ))‖ *
        ∑ n ∈ Finset.Icc 1 N, ‖A n‖ * perronEndpointErrorMinC c T (M / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ ≤ (1 / (2 * π)) *
        ∑ n ∈ Finset.Icc 1 N, ‖A n‖ * perronEndpointErrorMinC c T (M / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right norm_one_div_two_pi_I_le hsum
/-! ### §2dd: the horizontal sides of the shift rectangle, summed (Appendix B.3's other half)

§2cb/§2cc bounded the "vertical remainder + endpoint correction" half of B.3's derivation
(`Goldbach.txt:3673`).  This section bounds the other half, the contour movement itself: how much
`perronDirichletVert M N A c T` can change when the abscissa `c` is moved, at truncation height `T`.
The downstream Perron gap `centeredPaperHoriz_o` (`PerronTypeIReduction.lean:8245`) asks for the same
quantity but with a different integrand (`horizSeg (fun s => D31 N s * centeredResiduePhiExt N s)`),
so §2dd does **not** discharge it; what §2dd supplies is the estimate for the Perron kernel itself,
plus an integrand-agnostic wrapper that the downstream rectangle can be run through.  Scope: only the
*pole-free* move `0 < a ≤ b` is treated here; crossing the pole (`a < 0 < c`) stays with
`perronVert_shift_across_pole` / §2ca's summed limit.

Two points of substance:

1. The estimate is **pole-free**: `perronHoriz_norm_le_max` needs neither `y ≠ 1` nor a `|log y|` in
   the denominator (contrast `perronHoriz_norm_le_explicit`).  That is what allows the summed version
   to keep the `n = M` index, which is precisely where B.3's `min` saturates; and when every index
   satisfies `n ≤ M` the endpoint maximum collapses to the right abscissa, giving the paper's
   `M^σ n^{-σ}` weight (`perronDirichletHoriz_norm_le_rpow`).
2. `norm_intervalIntegral_le_of_forall_uIoc` / `_Icc` isolate the `Ι a b` versus `Set.Icc a b`
   membership step that §2cc had to inline.  They are integrand-agnostic, so the downstream
   `horizSeg (fun s => D31 N s * centeredResiduePhiExt N s)` gap can be attacked through them without
   re-deriving an estimate.

Reading correction, recorded rather than silently patched: the first sentence of B.3's derivation says
"on the horizontal segments `s = c ± it` (`t ≥ T`) we have `|M^s/s| ≪ M^c/t`, contributing
`≪ M^c/T Σ |a_n| n^{-c}`".  The set `{c ± it : t ≥ T}` is not a horizontal segment — it is the pair of
**vertical tails** of the line `Re s = c` beyond height `T` — and the displayed bound cannot be
integrable there: `∫_T^∞ M^c/t dt = ∞`, and for a finite Dirichlet polynomial `A` the factor
`|A(c + it)|` has no decay in `t` to rescue it (already `|A(c)| = |Σ a_n n^{-c}|` recurs along the
line).  So that sentence is not formalisable as an absolute-convergence argument, and B.3's
`min(1, 1/(T|log(n/M)|))` must instead come from the finite-rectangle route: the horizontal sides at
fixed height (this section) combined with the kernel-difference estimate (§2cc).  This is a remark
about the paper's prose, not a Lean statement, and it is not formalised here. -/

theorem norm_intervalIntegral_le_of_forall_uIoc (f : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b) {C : ℝ}
    (hC : ∀ x ∈ Set.uIoc a b, ‖f x‖ ≤ C) :
    ‖∫ x in a..b, f x‖ ≤ C * (b - a) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := C) hC
  rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at h

theorem norm_intervalIntegral_le_of_forall_Icc (f : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b) {C : ℝ}
    (hC : ∀ x ∈ Set.Icc a b, ‖f x‖ ≤ C) :
    ‖∫ x in a..b, f x‖ ≤ C * (b - a) :=
  norm_intervalIntegral_le_of_forall_uIoc f hab (fun x hx => by
    rw [Set.uIoc_of_le hab] at hx
    exact hC x ⟨hx.1.le, hx.2⟩)

/-- **Horizontal segment bound, pole-free form.**  Unlike `perronHoriz_norm_le_explicit` there is no
`y ≠ 1` hypothesis and no `|log y|` in the denominator: the segment of length `b − a` at height
`h ≠ 0` carries at most `(b − a)/|h| · max (y^a) (y^b)`.  This is the form that survives the
`y → 1` (i.e. `n → M`) limit, which is exactly where Appendix B.3's `min` saturates. -/
theorem perronHoriz_norm_le_max (y : ℝ) (hy : 0 < y) {h : ℝ} (hh : h ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    ‖perronHoriz y h a b‖ ≤ (b - a) / |h| * max (y ^ a) (y ^ b) := by
  have hpoint : ∀ x ∈ Set.Icc a b,
      ‖perronKernel y (x + h * I)‖ ≤ max (y ^ a) (y ^ b) / |h| := by
    intro x hx
    have h1 := perronKernel_horiz_norm_le y hh x
    have hrw : Real.exp (x * Real.log y) = y ^ x := by
      rw [mul_comm, Real.rpow_def_of_pos hy]
    rw [hrw] at h1
    refine le_trans h1 (div_le_div_of_nonneg_right
      (rpow_le_max_endpoints hy hx) (abs_nonneg h))
  simp only [perronHoriz]
  calc ‖∫ x : ℝ in a..b, perronKernel y (x + h * I)‖
      ≤ (max (y ^ a) (y ^ b) / |h|) * (b - a) :=
        norm_intervalIntegral_le_of_forall_Icc _ hab hpoint
    _ = (b - a) / |h| * max (y ^ a) (y ^ b) := by
        show (max (y ^ a) (y ^ b)) * |h|⁻¹ * (b - a)
            = (b - a) * |h|⁻¹ * max (y ^ a) (y ^ b)
        ring

/-- The two horizontal sides of the Appendix B rectangle, for a Dirichlet polynomial. -/
def perronDirichletHoriz (M : ℝ) (N : ℕ) (A : ℕ → ℂ) (h a b : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, A n * perronHoriz (M / (n : ℝ)) h a b

@[simp] lemma perronDirichletHoriz_zero (M : ℝ) (A : ℕ → ℂ) (h a b : ℝ) :
    perronDirichletHoriz M 0 A h a b = 0 := by
  rw [perronDirichletHoriz, Finset.Icc_eq_empty (by omega : ¬(1 : ℕ) ≤ 0), Finset.sum_empty]

/-- **Summed horizontal bound.**  Both horizontal sides of the shift rectangle, weighted by `A n`:
`‖·‖ ≤ (b − a)/|h| · Σ ‖A n‖ · max ((M/n)^a) ((M/n)^b)`. -/
theorem perronDirichletHoriz_norm_le_max (M : ℝ) (hM : 0 < M) (N : ℕ) (A : ℕ → ℂ)
    {h : ℝ} (hh : h ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    ‖perronDirichletHoriz M N A h a b‖
      ≤ (b - a) / |h| * ∑ n ∈ Finset.Icc 1 N,
        ‖A n‖ * max ((M / (n : ℝ)) ^ a) ((M / (n : ℝ)) ^ b) := by
  have hpos : ∀ n ∈ Finset.Icc (1 : ℕ) N, (0 : ℝ) < M / (n : ℝ) :=
    fun n hn => perron_pos_div M hM N hn
  unfold perronDirichletHoriz
  calc ‖∑ n ∈ Finset.Icc 1 N, A n * perronHoriz (M / (n : ℝ)) h a b‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖A n * perronHoriz (M / (n : ℝ)) h a b‖ := norm_sum_le _ _
    _ = ∑ n ∈ Finset.Icc 1 N, ‖A n‖ * ‖perronHoriz (M / (n : ℝ)) h a b‖ := by
        apply Finset.sum_congr rfl
        intro n _
        rw [norm_mul]
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖A n‖ *
          ((b - a) / |h| * max ((M / (n : ℝ)) ^ a) ((M / (n : ℝ)) ^ b)) := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        exact mul_le_mul_of_nonneg_left
          (perronHoriz_norm_le_max _ (hpos n hn) hh hab) (norm_nonneg _)
    _ = (b - a) / |h| * ∑ n ∈ Finset.Icc 1 N,
        ‖A n‖ * max ((M / (n : ℝ)) ^ a) ((M / (n : ℝ)) ^ b) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        ring

/-- **Contour movement, summed.**  Pulling the `A n`-sum through the pole-free rectangle identity
`perronKernel_shift`: shifting the Perron line from abscissa `a` to `a ≤ b` (both positive) changes
the truncated Dirichlet integral by exactly the difference of the two horizontal sides. -/
theorem perronDirichletVert_shift_horiz_sum (M : ℝ) (N : ℕ) (A : ℕ → ℂ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (T : ℝ) :
    perronDirichletVert M N A b T - perronDirichletVert M N A a T
      = perronDirichletHoriz M N A T a b - perronDirichletHoriz M N A (-T) a b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hpointwise : ∀ n : ℕ, A n * perronVert (M / (n : ℝ)) b T - A n * perronVert (M / (n : ℝ)) a T
      = A n * perronHoriz (M / (n : ℝ)) T a b - A n * perronHoriz (M / (n : ℝ)) (-T) a b := by
    intro n
    rw [← mul_sub, perronKernel_shift (M / (n : ℝ)) ha hab T, mul_sub]
  rw [perronDirichletVert_eq_sum M N A hb.ne' T,
    perronDirichletVert_eq_sum M N A ha.ne' T]
  rw [← Finset.sum_sub_distrib,
    Finset.sum_congr rfl (fun n _ => hpointwise n), Finset.sum_sub_distrib]
  simp only [perronDirichletHoriz]

/-- **The contour-movement gap is bounded** (Appendix B.3, first half of the derivation): for a
Dirichlet polynomial, moving the Perron line between two positive abscissae `a ≤ b` at height `±T`
costs at most `2(b − a)/T · Σ ‖A n‖ max((M/n)^a) ((M/n)^b)`.  No `|log y|` and no `n ≠ M` hypothesis. -/
theorem perronDirichletVert_shift_norm_le (M : ℝ) (hM : 0 < M) (N : ℕ) (A : ℕ → ℂ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {T : ℝ} (hT : 0 < T) :
    ‖perronDirichletVert M N A b T - perronDirichletVert M N A a T‖
      ≤ 2 * ((b - a) / T * ∑ n ∈ Finset.Icc 1 N,
        ‖A n‖ * max ((M / (n : ℝ)) ^ a) ((M / (n : ℝ)) ^ b)) := by
  have hTz : T ≠ 0 := ne_of_gt hT
  have hsum := perronDirichletVert_shift_horiz_sum M N A ha hab T
  have h1 : ‖perronDirichletHoriz M N A T a b‖
      ≤ (b - a) / T * ∑ n ∈ Finset.Icc 1 N,
        ‖A n‖ * max ((M / (n : ℝ)) ^ a) ((M / (n : ℝ)) ^ b) := by
    have h := perronDirichletHoriz_norm_le_max M hM N A hTz hab
    rw [abs_of_nonneg hT.le] at h
    exact h
  have h2 : ‖perronDirichletHoriz M N A (-T) a b‖
      ≤ (b - a) / T * ∑ n ∈ Finset.Icc 1 N,
        ‖A n‖ * max ((M / (n : ℝ)) ^ a) ((M / (n : ℝ)) ^ b) := by
    have h := perronDirichletHoriz_norm_le_max M hM N A (neg_ne_zero.mpr hTz) hab
    rw [abs_neg, abs_of_nonneg hT.le] at h
    exact h
  calc ‖perronDirichletVert M N A b T - perronDirichletVert M N A a T‖
      = ‖perronDirichletHoriz M N A T a b - perronDirichletHoriz M N A (-T) a b‖ :=
        congrArg norm hsum
    _ ≤ ‖perronDirichletHoriz M N A T a b‖ + ‖perronDirichletHoriz M N A (-T) a b‖ :=
        norm_sub_le _ _
    _ ≤ 2 * ((b - a) / T * ∑ n ∈ Finset.Icc 1 N,
        ‖A n‖ * max ((M / (n : ℝ)) ^ a) ((M / (n : ℝ)) ^ b)) := by
        nlinarith

/-- **The paper's weight, right endpoint.**  When every index satisfies `n ≤ M`, all the bases
`M/n` are `≥ 1`, so the endpoint maximum collapses to the right one and the horizontal bound reads
`(b − a)/|h| · Σ ‖A n‖ · (M/n)^b` — Appendix B.3's `M^σ n^{-σ}` weight at the abscissa `σ = b`. -/
theorem perronDirichletHoriz_norm_le_rpow (M : ℝ) (hM : 0 < M) (N : ℕ) (A : ℕ → ℂ)
    (hN : (N : ℝ) ≤ M) {h : ℝ} (hh : h ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    ‖perronDirichletHoriz M N A h a b‖
      ≤ (b - a) / |h| * ∑ n ∈ Finset.Icc 1 N, ‖A n‖ * (M / (n : ℝ)) ^ b := by
  have hmax : ∀ n ∈ Finset.Icc (1 : ℕ) N,
      max ((M / (n : ℝ)) ^ a) ((M / (n : ℝ)) ^ b) = (M / (n : ℝ)) ^ b := by
    intro n hn
    have hn1 : (1 : ℕ) ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : (n : ℕ) ≤ N := (Finset.mem_Icc.mp hn).2
    have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hone : (1 : ℝ) ≤ M / (n : ℝ) :=
      (one_le_div hpos).mpr (le_trans (Nat.cast_le.mpr hnN) hN)
    refine max_eq_right (Real.rpow_le_rpow_of_exponent_le hone hab)
  calc ‖perronDirichletHoriz M N A h a b‖
      ≤ (b - a) / |h| * ∑ n ∈ Finset.Icc 1 N,
          ‖A n‖ * max ((M / (n : ℝ)) ^ a) ((M / (n : ℝ)) ^ b) :=
        perronDirichletHoriz_norm_le_max M hM N A hh hab
    _ = (b - a) / |h| * ∑ n ∈ Finset.Icc 1 N, ‖A n‖ * (M / (n : ℝ)) ^ b := by
        congr 1
        exact Finset.sum_congr rfl (fun n hn => by rw [hmax n hn])

/-- Same, for the whole contour movement: shifting the Perron line between `0 < a ≤ b ≤ M`-valid
abscissae costs `2(b − a)/T · Σ ‖A n‖ (M/n)^b`. -/
theorem perronDirichletVert_shift_norm_le_rpow (M : ℝ) (hM : 0 < M) (N : ℕ) (A : ℕ → ℂ)
    (hN : (N : ℝ) ≤ M) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {T : ℝ} (hT : 0 < T) :
    ‖perronDirichletVert M N A b T - perronDirichletVert M N A a T‖
      ≤ 2 * ((b - a) / T * ∑ n ∈ Finset.Icc 1 N, ‖A n‖ * (M / (n : ℝ)) ^ b) := by
  have hsum := perronDirichletVert_shift_horiz_sum M N A ha hab T
  have h1 : ‖perronDirichletHoriz M N A T a b‖
      ≤ (b - a) / T * ∑ n ∈ Finset.Icc 1 N, ‖A n‖ * (M / (n : ℝ)) ^ b := by
    have h := perronDirichletHoriz_norm_le_rpow M hM N A hN (ne_of_gt hT) hab
    rw [abs_of_nonneg hT.le] at h
    exact h
  have h2 : ‖perronDirichletHoriz M N A (-T) a b‖
      ≤ (b - a) / T * ∑ n ∈ Finset.Icc 1 N, ‖A n‖ * (M / (n : ℝ)) ^ b := by
    have h := perronDirichletHoriz_norm_le_rpow M hM N A hN (neg_ne_zero.mpr (ne_of_gt hT)) hab
    rw [abs_neg, abs_of_nonneg hT.le] at h
    exact h
  calc ‖perronDirichletVert M N A b T - perronDirichletVert M N A a T‖
      = ‖perronDirichletHoriz M N A T a b - perronDirichletHoriz M N A (-T) a b‖ :=
        congrArg norm hsum
    _ ≤ ‖perronDirichletHoriz M N A T a b‖ + ‖perronDirichletHoriz M N A (-T) a b‖ :=
        norm_sub_le _ _
    _ ≤ 2 * ((b - a) / T * ∑ n ∈ Finset.Icc 1 N, ‖A n‖ * (M / (n : ℝ)) ^ b) := by
        nlinarith
/-! ### §2ff: the horizontal sides vanish at infinite height, so the Perron line integral forgets its
abscissa (Appendix B.1's structural fact, derived from B.3's rectangle)

B.1 states the Perron integral over the whole line `Re s = c` and asserts the value is independent of
the chosen `c > 1`; B.3 replaces it by a truncated integral at height `T` with an explicit error.  The
bridge between the two is exactly the vanishing of the rectangle's horizontal sides, which §2dd bounded
by `(b − a)/|h| · max (y^a) (y^b)` — an estimate that goes to `0` with `|h|` and needs no hypothesis on
`y` beyond `y > 0` (in particular no `y ≠ 1`, so the endpoint index `n = M` is covered).  Squeezing that
bound gives:

* `tendsto_perronHoriz` / `tendsto_perronHoriz_neg` — each side `→ 0` as the height `→ ∞`;
* `perronVert_shift_tendsto_zero` — `perronVert y b T − perronVert y a T → 0` for `0 < a ≤ b`, i.e. the
  principal-value line integral does not remember its abscissa;
* `tendsto_perronDirichletHoriz` and `perronDirichletVert_shift_tendsto_zero` — the same two facts
  summed against weights `A n`, which is the form the Dirichlet polynomial `D_{3,1}` needs.

The limit statements are `Tendsto … (nhds 0)`, not existence of an infinite integral: the Perron kernel
`y^s / s` is only conditionally convergent along the line (`|y^s/s| ~ y^c / |t|`), so B.1's integral is a
principal value and is formalised here through the symmetric truncation that B.3 already uses.  Nothing
here discharges an axiom: `Vmin_31_perron_axiom` is untouched. -/

/-- Constant numerator over a height tending to infinity. -/
lemma tendsto_const_div_atTop_zero (K : ℝ) : Tendsto (fun h : ℝ => K / h) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

/-- The §2dd bound rewritten without the absolute value, valid eventually along `atTop`. -/
lemma perronHoriz_norm_le_div (y : ℝ) (hy : 0 < y) {a b : ℝ} (hab : a ≤ b) :
    ∀ᶠ h : ℝ in atTop, ‖perronHoriz y h a b‖ ≤ (b - a) / h * max (y ^ a) (y ^ b) := by
  filter_upwards [eventually_ge_atTop 1] with h hh
  have hle := perronHoriz_norm_le_max y hy (by linarith : h ≠ 0) hab
  rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ h)] at hle

/-- The same for the side at height `-h`. -/
lemma perronHoriz_neg_norm_le_div (y : ℝ) (hy : 0 < y) {a b : ℝ} (hab : a ≤ b) :
    ∀ᶠ h : ℝ in atTop, ‖perronHoriz y (-h) a b‖ ≤ (b - a) / h * max (y ^ a) (y ^ b) := by
  filter_upwards [eventually_ge_atTop 1] with h hh
  have hle := perronHoriz_norm_le_max y hy (by linarith : -h ≠ 0) hab
  rwa [abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ h)] at hle

lemma tendsto_perronHoriz_norm_aux (y : ℝ) (hy : 0 < y) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun h : ℝ => ‖perronHoriz y h a b‖) atTop (nhds 0) := by
  have hK := tendsto_const_div_atTop_zero ((b - a) * max (y ^ a) (y ^ b))
  have hrew : (fun h : ℝ => (b - a) / h * max (y ^ a) (y ^ b)) =
      (fun h : ℝ => ((b - a) * max (y ^ a) (y ^ b)) / h) := funext fun h => by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hrew ▸ hK)
    (eventually_atTop.mpr ⟨0, fun h _ => norm_nonneg _⟩) ?_
  filter_upwards [perronHoriz_norm_le_div y hy hab] with h hh
  exact hh

lemma tendsto_perronHoriz_neg_norm_aux (y : ℝ) (hy : 0 < y) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun h : ℝ => ‖perronHoriz y (-h) a b‖) atTop (nhds 0) := by
  have hK := tendsto_const_div_atTop_zero ((b - a) * max (y ^ a) (y ^ b))
  have hrew : (fun h : ℝ => (b - a) / h * max (y ^ a) (y ^ b)) =
      (fun h : ℝ => ((b - a) * max (y ^ a) (y ^ b)) / h) := funext fun h => by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hrew ▸ hK)
    (eventually_atTop.mpr ⟨0, fun h _ => norm_nonneg _⟩) ?_
  filter_upwards [perronHoriz_neg_norm_le_div y hy hab] with h hh
  exact hh

/-- **The horizontal side of the Perron rectangle vanishes as its height tends to infinity** — the
step that turns Appendix B.3's truncated rectangle into B.1's infinite line integral. -/
theorem tendsto_perronHoriz (y : ℝ) (hy : 0 < y) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun h : ℝ => perronHoriz y h a b) atTop (nhds 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_perronHoriz_norm_aux y hy hab)

/-- Same for the side at height `-h`. -/
theorem tendsto_perronHoriz_neg (y : ℝ) (hy : 0 < y) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun h : ℝ => perronHoriz y (-h) a b) atTop (nhds 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_perronHoriz_neg_norm_aux y hy hab)

/-- **Abscissa-independence of the principal-value Perron integral.**  For `0 < a ≤ b` the difference of
the truncated integrals `T ↦ ∫_{-T}^{T} y^s / s ds` tends to `0` as `T → ∞`: the two vertical sides of
the rectangle agree at infinite height because both horizontal sides vanish.  This is Appendix B.1's
"the value does not depend on the abscissa `c`", derived from B.3's finite rectangle. -/
theorem perronVert_shift_tendsto_zero (y : ℝ) (hy : 0 < y) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun T : ℝ => perronVert y b T - perronVert y a T) atTop (nhds 0) := by
  have heq : ∀ᶠ T : ℝ in atTop, perronHoriz y T a b - perronHoriz y (-T) a b
      = perronVert y b T - perronVert y a T :=
    eventually_atTop.mpr ⟨0, fun T _ => (perronKernel_shift y ha hab T).symm⟩
  simpa using (tendsto_perronHoriz y hy hab).sub (tendsto_perronHoriz_neg y hy hab) |>.congr' heq

/-- **Summed horizontal vanishing** for a Dirichlet polynomial. -/
theorem tendsto_perronDirichletHoriz (M : ℝ) (hM : 0 < M) (N : ℕ) (A : ℕ → ℂ) {a b : ℝ}
    (hab : a ≤ b) : Tendsto (fun h : ℝ => perronDirichletHoriz M N A h a b) atTop (nhds 0) := by
  set K := (b - a) * ∑ n ∈ Finset.Icc 1 N,
    ‖A n‖ * max ((M / (n : ℝ)) ^ a) ((M / (n : ℝ)) ^ b) with hKdef
  have hK := tendsto_const_div_atTop_zero K
  have hrew : (fun h : ℝ => (b - a) / h *
      ∑ n ∈ Finset.Icc 1 N, ‖A n‖ * max ((M / (n : ℝ)) ^ a) ((M / (n : ℝ)) ^ b)) =
      (fun h : ℝ => K / h) := funext fun h => by rw [hKdef]; ring
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hrew ▸ hK)
      (eventually_atTop.mpr ⟨0, fun h _ => norm_nonneg _⟩) ?_)
  filter_upwards [eventually_ge_atTop 1] with h hh
  have hle := perronDirichletHoriz_norm_le_max M hM N A (by linarith : h ≠ 0) hab
  rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ h)] at hle

/-- **Summed abscissa-independence**: for a Dirichlet polynomial and `0 < a ≤ b`,
`perronDirichletVert M N A b T - perronDirichletVert M N A a T → 0` as `T → ∞`. -/
theorem perronDirichletVert_shift_tendsto_zero (M : ℝ) (hM : 0 < M) (N : ℕ) (A : ℕ → ℂ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun T : ℝ => perronDirichletVert M N A b T - perronDirichletVert M N A a T)
      atTop (nhds 0) := by
  have h2 : Tendsto (fun T : ℝ => perronDirichletHoriz M N A (-T) a b) atTop (nhds 0) := by
    set K := (b - a) * ∑ n ∈ Finset.Icc 1 N,
      ‖A n‖ * max ((M / (n : ℝ)) ^ a) ((M / (n : ℝ)) ^ b) with hKdef
    have hK := tendsto_const_div_atTop_zero K
    have hrew : (fun T : ℝ => (b - a) / T *
        ∑ n ∈ Finset.Icc 1 N, ‖A n‖ * max ((M / (n : ℝ)) ^ a) ((M / (n : ℝ)) ^ b)) =
        (fun T : ℝ => K / T) := funext fun T => by rw [hKdef]; ring
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hrew ▸ hK)
        (eventually_atTop.mpr ⟨0, fun T _ => norm_nonneg _⟩) ?_)
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hle := perronDirichletHoriz_norm_le_max M hM N A (by linarith : -T ≠ 0) hab
    rwa [abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ T)] at hle
  have heq : ∀ᶠ T : ℝ in atTop,
      perronDirichletHoriz M N A T a b - perronDirichletHoriz M N A (-T) a b
        = perronDirichletVert M N A b T - perronDirichletVert M N A a T :=
    eventually_atTop.mpr ⟨0, fun T _ => (perronDirichletVert_shift_horiz_sum M N A ha hab T).symm⟩
  simpa using (tendsto_perronDirichletHoriz M hM N A hab).sub h2 |>.congr' heq
end
