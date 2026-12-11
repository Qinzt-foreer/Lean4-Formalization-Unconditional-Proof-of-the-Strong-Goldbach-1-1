import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.Contractible
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Dirichlet
import Goldbach.ZetaRichert
import Goldbach.ZetaZeros

/-!
# Vinogradov–Korobov Zero-Free Region for `riemannZeta` (0 axioms)

This file proves `Goldbach.ZetaVK.zeta_zero_VK_region_proved : ZetaZeroVKRegion`
(Paper Theorem 3.1 / Titchmarsh Thm 6.19) with zero custom axioms, combining:
1. `Goldbach.ZetaRichert.norm_riemannZeta_richert` (Richert's bound via Karatsuba's VMVT),
2. Landau's lemma at the center of a disk via Blaschke factorization + `Complex.borelCaratheodory`,
3. The 3–4–1 trigonometric inequality via `ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div`,
4. Compactness on bounded heights using `riemannZeta_ne_zero_of_one_le_re`.
-/

namespace Goldbach.ZetaVK

open Complex Metric Set Filter Topology Real

/-!
## Section 1: Holomorphic Logarithm on a Ball and Borel–Carathéodory Derivative at Center
-/

/-- On any open ball `ball s₀ r`, a nonvanishing holomorphic function `g` with `g s₀ = 1`
admits a holomorphic logarithm `L` with `L s₀ = 0`, `exp (L z) = g z`, and
`HasDerivAt L (deriv g z / g z) z` for all `z ∈ ball s₀ r`. -/
lemma exists_holomorphic_log_on_ball {s₀ : ℂ} {r : ℝ} (hr : 0 < r)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball s₀ r))
    (hg0 : ∀ z ∈ ball s₀ r, g z ≠ 0) (hgs₀ : g s₀ = 1) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball s₀ r) ∧ L s₀ = 0 ∧
      (∀ z ∈ ball s₀ r, Complex.exp (L z) = g z) ∧
      (∀ z ∈ ball s₀ r, HasDerivAt L (deriv g z / g z) z) := by
  haveI : ContractibleSpace (ball s₀ r) :=
    (convex_ball s₀ r).contractibleSpace ⟨s₀, mem_ball_self hr⟩
  have hsc : IsSimplyConnected (ball s₀ r) := SimplyConnectedSpace.ofContractible (ball s₀ r)
  have h0 : (0 : ℂ) ∉ g '' ball s₀ r := by
    rintro ⟨z, hz, hgz⟩; exact hg0 z hz hgz
  obtain ⟨f, hfc, hfexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_ball hg.continuousOn h0
  let L : ℂ → ℂ := fun z => f z - f s₀
  have hLcont : ContinuousOn L (ball s₀ r) := hfc.sub continuousOn_const
  have hLs₀ : L s₀ = 0 := sub_self _
  have hLexp : ∀ z ∈ ball s₀ r, Complex.exp (L z) = g z := by
    intro z hz
    simp only [L, Complex.exp_sub]
    have h1 : Complex.exp (f z) = g z := hfexp hz
    have h2 : Complex.exp (f s₀) = 1 := by rw [← hgs₀]; exact hfexp (mem_ball_self hr)
    rw [h1, h2, div_one]
  have hLderiv : ∀ z ∈ ball s₀ r, HasDerivAt L (deriv g z / g z) z := by
    intro z hz
    have hgd : HasDerivAt g (deriv g z) z :=
      (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hgz0 : g z ≠ 0 := hg0 z hz
    -- Local branch `w ↦ L z + Complex.log (g w / g z)` agrees with `L` near `z`
    let φ : ℂ → ℂ := fun w => L z + Complex.log (g w / g z)
    have hφ_deriv : HasDerivAt φ (deriv g z / g z) z := by
      have hdiv : HasDerivAt (fun w => g w / g z) (deriv g z / g z) z := hgd.div_const (g z)
      have hslit : g z / g z ∈ Complex.slitPlane := by
        rw [div_self hgz0]; left; norm_num
      have hlog : HasDerivAt (fun w => Complex.log (g w / g z)) ((deriv g z / g z) / (g z / g z)) z :=
        hdiv.clog hslit
      rw [div_self hgz0, div_one] at hlog
      simpa [φ] using hlog.const_add (L z)
    have hev_eq : L =ᶠ[nhds z] φ := by
      have hLcont_z : ContinuousAt L z := hLcont.continuousAt (isOpen_ball.mem_nhds hz)
      have hφcont_z : ContinuousAt φ z := hφ_deriv.continuousAt
      have hdiff_cont : ContinuousAt (fun w => L w - φ w) z := hLcont_z.sub hφcont_z
      have hdiff_z : L z - φ z = 0 := by simp [φ, div_self hgz0]
      have hsmall : ∀ᶠ w in nhds z, ‖L w - φ w‖ < 2 * Real.pi := by
        have hlt : ‖L z - φ z‖ < 2 * Real.pi := by rw [hdiff_z, norm_zero]; positivity
        exact hdiff_cont.norm.eventually (gt_mem_nhds hlt)
      have hball_ev : ∀ᶠ w in nhds z, w ∈ ball s₀ r := isOpen_ball.mem_nhds hz
      have hne0_ev : ∀ᶠ w in nhds z, g w / g z ≠ 0 :=
        (hgd.continuousAt.div_const (g z)).eventually_ne (by rw [div_self hgz0]; exact one_ne_zero)
      filter_upwards [hsmall, hball_ev, hne0_ev] with w hw_norm hw_ball hw_ne
      have hexp1 : Complex.exp (L w - φ w) = 1 := by
        rw [Complex.exp_sub, hLexp w hw_ball]
        simp only [φ, Complex.exp_add, hLexp z hz, Complex.exp_log hw_ne]
        have hgw0 : g w ≠ 0 := hg0 w hw_ball
        field_simp [hgz0, hgw0]
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp1
      have hn0 : n = 0 := by
        by_contra hne
        have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        have hnorm_ge : 2 * Real.pi ≤ ‖L w - φ w‖ := by
          rw [hn, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
          nlinarith [Real.pi_pos]
        linarith
      rw [hn0, Int.cast_zero, zero_mul] at hn
      exact sub_eq_zero.mp hn
    exact hφ_deriv.congr_of_eventuallyEq hev_eq
  refine ⟨L, fun z hz => (hLderiv z hz).differentiableAt.differentiableWithinAt, hLs₀, hLexp, hLderiv⟩

/-- **Borel–Carathéodory derivative bound at the center**:
if `L` is holomorphic on `ball s₀ r` with `L s₀ = 0` and `(L z).re ≤ M` (with `M > 0`),
then `‖deriv L s₀‖ ≤ 2 * M / r`. -/
lemma norm_deriv_le_of_re_le_ball {s₀ : ℂ} {r M : ℝ} (hr : 0 < r) (hM : 0 < M)
    {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L (ball s₀ r)) (hLs₀ : L s₀ = 0)
    (hLre : ∀ z ∈ ball s₀ r, (L z).re ≤ M) :
    ‖deriv L s₀‖ ≤ 2 * M / r := by
  let f : ℂ → ℂ := fun w => L (s₀ + w)
  have hf_diff : DifferentiableOn ℂ f (ball 0 r) := by
    refine hL.comp (differentiableOn_const s₀ |>.add differentiableOn_id) ?_
    intro w hw; simp only [mem_ball, dist_eq_norm, add_sub_cancel_left] at hw ⊢; simpa using hw
  have hf0 : f 0 = 0 := by simp [f, hLs₀]
  have hf_re : Set.MapsTo f (ball 0 r) {z | z.re ≤ M} := by
    intro w hw
    exact hLre (s₀ + w) (by simpa [mem_ball, dist_eq_norm] using hw)
  have hbc : ∀ w ∈ ball (0 : ℂ) r, ‖f w‖ ≤ 2 * M * ‖w‖ / (r - ‖w‖) := by
    intro w hw
    have h := Complex.borelCaratheodory hM hf_diff hf_re hr hw
    rw [hf0, norm_zero, zero_mul, zero_div, add_zero] at h
    exact h
  have hf_hasDeriv : HasDerivAt f (deriv L s₀) 0 := by
    have h1 : HasDerivAt L (deriv L s₀) (s₀ + 0) := by
      simpa using (hL.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => s₀ + w) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add s₀
    simpa [f, Function.comp_def, mul_one] using h1.comp 0 h2
  -- Take the limit as `t → 0⁺` along the positive real axis `w = (t : ℂ)`
  have htend_lhs : Tendsto (fun t : ℝ => ‖f (t : ℂ)‖ / t) (nhdsWithin 0 (Ioi 0)) (nhds ‖deriv L s₀‖) := by
    have hslope : Tendsto (fun w : ℂ => (f w - f 0) / w) (nhdsWithin 0 {0}ᶜ) (nhds (deriv L s₀)) := by
      simpa [hasDerivAt_iff_tendsto_slope_zero, smul_eq_mul, div_eq_inv_mul] using hf_hasDeriv
    have hcomp : Tendsto (fun t : ℝ => (f (t : ℂ) - f 0) / (t : ℂ)) (nhdsWithin 0 (Ioi 0)) (nhds (deriv L s₀)) := by
      refine hslope.comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero]
      exact ne_of_gt ht
    have hnorm := hcomp.norm
    refine hnorm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [hf0, sub_zero, norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht)]
  have htend_rhs : Tendsto (fun t : ℝ => 2 * M / (r - t)) (nhdsWithin 0 (Ioi 0)) (nhds (2 * M / r)) := by
    have hcont : ContinuousAt (fun t : ℝ => 2 * M / (r - t)) 0 := by
      refine ContinuousAt.div continuousAt_const (continuousAt_const.sub continuousAt_id) (by linarith)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hle_ev : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), ‖f (t : ℂ)‖ / t ≤ 2 * M / (r - t) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hr)] with t ht0 htr
    have hmem : (t : ℂ) ∈ ball (0 : ℂ) r := by
      simp [mem_ball, dist_eq_norm, Complex.norm_real, Real.norm_of_nonneg ht0.le, htr]
    have h1 := hbc (t : ℂ) hmem
    simp only [Complex.norm_real, Real.norm_of_nonneg ht0.le] at h1
    rw [div_le_iff₀ ht0]
    calc ‖f (t : ℂ)‖ ≤ 2 * M * t / (r - t) := h1
      _ = 2 * M / (r - t) * t := by ring
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs hle_ev

/-!
## Section 2: Blaschke Factorization and Landau's Lemma at the Center
-/

/-- The Blaschke factor `B_{s₀, R', ρ}(z) = R' (z - ρ) / (R'^2 - conj(ρ - s₀) (z - s₀))`. -/
private noncomputable def blaschke (s₀ : ℂ) (R' : ℝ) (ρ z : ℂ) : ℂ :=
  (R' : ℂ) * (z - ρ) / ((R' : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))

private lemma blaschke_den_ne_zero {s₀ ρ z : ℂ} {R' : ℝ} (hR' : 0 < R')
    (hρ : ‖ρ - s₀‖ < R') (hz : ‖z - s₀‖ ≤ R') :
    (R' : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀) ≠ 0 := by
  intro heq
  have h1 : (R' : ℂ) ^ 2 = starRingEnd ℂ (ρ - s₀) * (z - s₀) := sub_eq_zero.mp heq
  have h2 : ‖(R' : ℂ) ^ 2‖ = ‖starRingEnd ℂ (ρ - s₀) * (z - s₀)‖ := congrArg norm h1
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR'.le, norm_mul, RCLike.norm_conj] at h2
  have h3 : ‖ρ - s₀‖ * ‖z - s₀‖ < R' * R' := by
    calc ‖ρ - s₀‖ * ‖z - s₀‖ ≤ ‖ρ - s₀‖ * R' := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
      _ < R' * R' := mul_lt_mul_of_pos_right hρ hR'
  nlinarith

/-- On the boundary sphere `‖z - s₀‖ = R'`, the Blaschke factor has modulus `1`. -/
private lemma norm_blaschke_eq_one_on_sphere {s₀ ρ z : ℂ} {R' : ℝ} (hR' : 0 < R')
    (hρ : ‖ρ - s₀‖ < R') (hz : ‖z - s₀‖ = R') :
    ‖blaschke s₀ R' ρ z‖ = 1 := by
  have hden := blaschke_den_ne_zero hR' hρ hz.le
  set w : ℂ := z - s₀
  set a : ℂ := ρ - s₀
  have hw_norm : ‖w‖ = R' := hz
  have hww : starRingEnd ℂ w * w = (R' : ℂ) ^ 2 := by
    rw [Complex.conj_mul', hw_norm]
  have hnum_eq : (R' : ℂ) ^ 2 - starRingEnd ℂ a * w = w * starRingEnd ℂ (w - a) := by
    conv_rhs => rw [map_sub, mul_sub, mul_comm w (starRingEnd ℂ w), hww, mul_comm w (starRingEnd ℂ a)]
  have hza : z - ρ = w - a := by simp only [w, a]; ring
  rw [blaschke, hza, show (R' : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀) = w * starRingEnd ℂ (w - a) from hnum_eq,
    norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR'.le, RCLike.norm_conj, hw_norm]
  have hwa : ‖w - a‖ ≠ 0 := by
    intro h0; have : w = a := sub_eq_zero.mp (norm_eq_zero.mp h0)
    rw [this] at hw_norm; linarith
  exact div_self (mul_ne_zero hR'.ne' hwa)

/-- Value of `‖blaschke s₀ R' ρ s₀‖ = ‖ρ - s₀‖ / R' < 1`. -/
private lemma norm_blaschke_center_le_one {s₀ ρ : ℂ} {R' : ℝ} (hR' : 0 < R')
    (hρ : ‖ρ - s₀‖ < R') :
    ‖blaschke s₀ R' ρ s₀‖ ≤ 1 := by
  simp only [blaschke, sub_self, mul_zero, sub_zero, norm_div, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hR'.le]
  rw [norm_sub_rev, div_le_one (sq_pos_of_pos hR')]
  nlinarith

/-- Real part of the logarithmic derivative of `blaschke s₀ R' ρ` at the center `s₀`:
`Re(B'(s₀)/B(s₀)) = (s₀.re - ρ.re) * (1 / ‖s₀ - ρ‖^2 - 1 / R'^2)`. -/
private lemma blaschke_logDeriv_at_center {s₀ ρ : ℂ} {R' : ℝ} (hR' : 0 < R')
    (_hρ : ‖ρ - s₀‖ < R') (hρne : ρ ≠ s₀) :
    HasDerivAt (blaschke s₀ R' ρ)
      (blaschke s₀ R' ρ s₀ * (1 / (s₀ - ρ) + starRingEnd ℂ (ρ - s₀) / (R' : ℂ) ^ 2)) s₀ := by
  have hR'c : (R' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR'.ne'
  have hsρ : s₀ - ρ ≠ 0 := sub_ne_zero.mpr hρne.symm
  have hnum : HasDerivAt (fun z => (R' : ℂ) * (z - ρ)) (R' : ℂ) s₀ := by
    simpa using ((hasDerivAt_id s₀).sub_const ρ).const_mul (R' : ℂ)
  have hden : HasDerivAt (fun z => (R' : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))
      (-starRingEnd ℂ (ρ - s₀)) s₀ := by
    have h1 := ((hasDerivAt_id s₀).sub_const s₀).const_mul (starRingEnd ℂ (ρ - s₀))
    simpa using h1.const_sub ((R' : ℂ) ^ 2)
  have hdiv : HasDerivAt (blaschke s₀ R' ρ) _ s₀ := hnum.div hden (by simp [hR'c])
  refine hdiv.congr_deriv ?_
  simp only [blaschke, sub_self, mul_zero, sub_zero]
  field_simp [hR'c, hsρ]
  ring

private lemma re_blaschke_logDeriv_center_eq {s₀ ρ : ℂ} {R' : ℝ} :
    (1 / (s₀ - ρ) + starRingEnd ℂ (ρ - s₀) / (R' : ℂ) ^ 2).re =
      (s₀.re - ρ.re) * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R' ^ 2) := by
  have h1 : (1 / (s₀ - ρ)).re = (s₀.re - ρ.re) / ‖s₀ - ρ‖ ^ 2 := by
    rw [one_div, Complex.inv_re, Complex.sub_re, Complex.normSq_eq_norm_sq]
  have h2 : (starRingEnd ℂ (ρ - s₀) / (R' : ℂ) ^ 2).re = -(s₀.re - ρ.re) / R' ^ 2 := by
    rw [show (R' : ℂ) ^ 2 = ((R' ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re,
      Complex.conj_re, Complex.sub_re]
    ring
  rw [Complex.add_re, h1, h2]
  ring

/-- **Landau's Lemma at the center of a disk** (0 axioms):
Suppose `f` is holomorphic on `ball s₀ R` (`R > 0`), `f s₀ ≠ 0`, `M > 0`, and
`∀ z ∈ ball s₀ R, ‖f z‖ ≤ ‖f s₀‖ * exp M`.
Suppose further that every zero `ρ` of `f` in `closedBall s₀ ((2/3) * R)` satisfies `ρ.re ≤ s₀.re`.
Then:
1. `(-deriv f s₀ / f s₀).re ≤ 3 * M / R`.
2. If moreover `ρ₀ ∈ closedBall s₀ ((2/3) * R)` satisfies `f ρ₀ = 0`, `ρ₀.im = s₀.im`, and `ρ₀.re < s₀.re`,
   then `(-deriv f s₀ / f s₀).re ≤ 3 * M / R - 1 / (s₀.re - ρ₀.re) + (s₀.re - ρ₀.re) / ((3 / 4) * R) ^ 2`. -/
private lemma landau_center_logDeriv_bound {s₀ : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball s₀ R)) (hfs₀ : f s₀ ≠ 0)
    (hbound : ∀ z ∈ ball s₀ R, ‖f z‖ ≤ ‖f s₀‖ * Real.exp M)
    (hzeros_le : ∀ ρ ∈ closedBall s₀ ((2 / 3) * R), f ρ = 0 → ρ.re ≤ s₀.re) :
    (-deriv f s₀ / f s₀).re ≤ 3 * M / R ∧
      ∀ ρ₀ ∈ closedBall s₀ ((2 / 3) * R), f ρ₀ = 0 → ρ₀.im = s₀.im → ρ₀.re < s₀.re →
        (-deriv f s₀ / f s₀).re ≤
          3 * M / R - 1 / (s₀.re - ρ₀.re) + (s₀.re - ρ₀.re) / ((3 / 4) * R) ^ 2 := by
  set r₀ : ℝ := (2 / 3) * R
  set R' : ℝ := (3 / 4) * R
  have hr₀_pos : 0 < r₀ := by positivity
  have hR'_pos : 0 < R' := by positivity
  have hr₀_lt_R' : r₀ < R' := by dsimp [r₀, R']; linarith
  have hR'_lt_R : R' < R := by dsimp [R']; linarith
  have hf_an : AnalyticOnNhd ℂ f (ball s₀ R) := hf.analyticOnNhd isOpen_ball
  -- Step 1: The zero set `Z = {ρ ∈ closedBall s₀ r₀ | f ρ = 0}` is finite
  have hZ_finite : ({ρ ∈ closedBall s₀ r₀ | f ρ = 0}).Finite := by
    by_contra hinf
    have hsub : {ρ ∈ closedBall s₀ r₀ | f ρ = 0} ⊆ closedBall s₀ r₀ := fun _ h => h.1
    obtain ⟨w, hw_mem, hw_acc⟩ :=
      Set.Infinite.exists_accPt_of_subset_isCompact hinf (isCompact_closedBall s₀ r₀) hsub
    have hw_ball : w ∈ ball s₀ R := closedBall_subset_ball (by linarith : r₀ < R) hw_mem
    have hf_zero_ball : EqOn f 0 (ball s₀ R) := by
      refine hf_an.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball s₀ R).isPreconnected hw_ball ?_
      rw [frequently_nhdsWithin_iff]
      rw [accPt_iff_frequently] at hw_acc
      exact hw_acc.mono fun z ⟨hne, hz⟩ => ⟨hz.2, hne⟩
    exact hfs₀ (hf_zero_ball (mem_ball_self hR))
  -- Step 2: Blaschke product `P` over `Z` with analytic orders `m ρ = analyticOrderNatAt f ρ`
  let Z : Finset ℂ := hZ_finite.toFinset
  have hZ_mem : ∀ ρ, ρ ∈ Z ↔ ρ ∈ closedBall s₀ r₀ ∧ f ρ = 0 := by
    intro ρ; simp [Z]
  have hZ_ne_s₀ : ∀ ρ ∈ Z, ρ ≠ s₀ := by
    intro ρ hρ heq; subst heq; exact hfs₀ (hZ_mem ρ |>.mp hρ).2
  have hZ_norm : ∀ ρ ∈ Z, ‖ρ - s₀‖ ≤ r₀ := by
    intro ρ hρ; simpa [mem_closedBall, dist_eq_norm] using (hZ_mem ρ |>.mp hρ).1
  let m : ℂ → ℕ := fun ρ => analyticOrderNatAt f ρ
  have hm_ne_top : ∀ ρ ∈ Z, analyticOrderAt f ρ ≠ ⊤ := by
    intro ρ hρ htop
    have hρ_ball : ρ ∈ ball s₀ R :=
      closedBall_subset_ball (by linarith : r₀ < R) (hZ_mem ρ |>.mp hρ).1
    have hf_zero_ball : EqOn f 0 (ball s₀ R) :=
      hf_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball s₀ R).isPreconnected hρ_ball
        (analyticOrderAt_eq_top.mp htop)
    exact hfs₀ (hf_zero_ball (mem_ball_self hR))
  have hm_pos : ∀ ρ ∈ Z, 1 ≤ m ρ := by
    intro ρ hρ
    have hρ_ball : ρ ∈ ball s₀ R :=
      closedBall_subset_ball (by linarith : r₀ < R) (hZ_mem ρ |>.mp hρ).1
    have hne0 : analyticOrderAt f ρ ≠ 0 := by
      rw [AnalyticAt.analyticOrderAt_ne_zero (hf_an ρ hρ_ball)]
      exact (hZ_mem ρ |>.mp hρ).2
    have hfin := hm_ne_top ρ hρ
    have hcast : (m ρ : ℕ∞) = analyticOrderAt f ρ := ENat.natCast_toNat hfin
    by_contra h0
    have hm0 : m ρ = 0 := by omega
    rw [hm0, Nat.cast_zero] at hcast
    exact hne0 hcast.symm
  let P : ℂ → ℂ := fun z => ∏ ρ ∈ Z, (blaschke s₀ R' ρ z) ^ (m ρ)
  set R'' : ℝ := (4 / 5) * R
  have hR'_lt_R'' : R' < R'' := by dsimp [R', R'']; linarith
  have hR''_lt_R : R'' < R := by dsimp [R'']; linarith
  -- Denominator of every Blaschke factor is nonzero on `ball s₀ R''`
  have hden_ne : ∀ ρ ∈ Z, ∀ z ∈ ball s₀ R'',
      (R' : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀) ≠ 0 := by
    intro ρ hρ z hz heq
    have h1 : (R' : ℂ) ^ 2 = starRingEnd ℂ (ρ - s₀) * (z - s₀) := sub_eq_zero.mp heq
    have h2 : ‖(R' : ℂ) ^ 2‖ = ‖starRingEnd ℂ (ρ - s₀) * (z - s₀)‖ := congrArg norm h1
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR'_pos.le, norm_mul, RCLike.norm_conj] at h2
    have hρn : ‖ρ - s₀‖ ≤ r₀ := hZ_norm ρ hρ
    have hzn : ‖z - s₀‖ < R'' := by simpa [mem_ball, dist_eq_norm] using hz
    have hprod : ‖ρ - s₀‖ * ‖z - s₀‖ < R' ^ 2 := by
      calc ‖ρ - s₀‖ * ‖z - s₀‖ ≤ r₀ * ‖z - s₀‖ := mul_le_mul_of_nonneg_right hρn (norm_nonneg _)
        _ ≤ r₀ * R'' := mul_le_mul_of_nonneg_left hzn.le hr₀_pos.le
        _ < R' ^ 2 := by dsimp [r₀, R', R'']; nlinarith
    linarith
  -- Step 3: Define the quotient `h` with removable singularities filled in at `Z`
  let h : ℂ → ℂ := fun z =>
    if z ∈ Z then (nhdsWithin z {z}ᶜ).limUnder (fun w => f w / P w) else f z / P z
  have hP_diff_on : DifferentiableOn ℂ P (ball s₀ R'') := by
    have hP_eq : P = ∏ ρ ∈ Z, (fun z => (blaschke s₀ R' ρ z) ^ (m ρ)) := by ext z; simp [P]
    rw [hP_eq]
    refine DifferentiableOn.finsetProd fun ρ hρ => DifferentiableOn.pow ?_ (m ρ)
    refine DifferentiableOn.div (differentiableOn_const _ |>.mul (differentiableOn_id.sub (differentiableOn_const ρ)))
      (differentiableOn_const _ |>.sub (differentiableOn_const _ |>.mul (differentiableOn_id.sub (differentiableOn_const s₀))))
      fun z hz => hden_ne ρ hρ z hz
  have hP_ne_zero : ∀ z ∈ ball s₀ R'', z ∉ Z → P z ≠ 0 := by
    intro z hz hzZ
    refine Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ ?_
    refine div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hR'_pos.ne') (sub_ne_zero.mpr ?_))
      (hden_ne ρ hρ z hz)
    intro heq; subst heq; exact hzZ hρ
  have hh_diff : DifferentiableOn ℂ h (ball s₀ R'') := by
    intro z hz
    by_cases hzZ : z ∈ Z
    · -- At `z ∈ Z`, cancel `(w - z) ^ m z` analytically
      have hz_ball : z ∈ ball s₀ R := ball_subset_ball hR''_lt_R.le hz
      obtain ⟨g, hg_an, hgz0, hfg⟩ := (hf_an z hz_ball).analyticOrderAt_ne_top.mp (hm_ne_top z hzZ)
      let Q : ℂ → ℂ := fun w =>
        ((R' : ℂ) / ((R' : ℂ) ^ 2 - starRingEnd ℂ (z - s₀) * (w - s₀))) ^ (m z) *
          ∏ ρ' ∈ Z.erase z, (blaschke s₀ R' ρ' w) ^ (m ρ')
      have hQ_diff : DifferentiableOn ℂ Q (ball s₀ R'') := by
        refine DifferentiableOn.mul (DifferentiableOn.pow (DifferentiableOn.div (differentiableOn_const _)
          (differentiableOn_const _ |>.sub (differentiableOn_const _ |>.mul (differentiableOn_id.sub (differentiableOn_const s₀))))
          fun w hw => hden_ne z hzZ w hw) (m z)) ?_
        have hpeq : (fun w => ∏ ρ' ∈ Z.erase z, (blaschke s₀ R' ρ' w) ^ (m ρ')) =
            ∏ ρ' ∈ Z.erase z, (fun w => (blaschke s₀ R' ρ' w) ^ (m ρ')) := by ext w; simp
        rw [hpeq]
        refine DifferentiableOn.finsetProd fun ρ' hρ' => DifferentiableOn.pow ?_ (m ρ')
        refine DifferentiableOn.div (differentiableOn_const _ |>.mul (differentiableOn_id.sub (differentiableOn_const ρ')))
          (differentiableOn_const _ |>.sub (differentiableOn_const _ |>.mul (differentiableOn_id.sub (differentiableOn_const s₀))))
          fun w hw => hden_ne ρ' (Finset.mem_of_mem_erase hρ') w hw
      have hQ_at : DifferentiableAt ℂ Q z := hQ_diff.differentiableAt (isOpen_ball.mem_nhds hz)
      have hQz0 : Q z ≠ 0 := by
        refine mul_ne_zero (pow_ne_zero _ (div_ne_zero (Complex.ofReal_ne_zero.mpr hR'_pos.ne') (hden_ne z hzZ z hz))) ?_
        refine Finset.prod_ne_zero_iff.mpr fun ρ' hρ' => pow_ne_zero _ ?_
        refine div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hR'_pos.ne')
          (sub_ne_zero.mpr (Finset.ne_of_mem_erase hρ').symm))
          (hden_ne ρ' (Finset.mem_of_mem_erase hρ') z hz)
      have hP_eq_Q : ∀ w, P w = (w - z) ^ (m z) * Q w := by
        intro w
        have hmul : P w = (blaschke s₀ R' z w) ^ (m z) * ∏ ρ' ∈ Z.erase z, (blaschke s₀ R' ρ' w) ^ (m ρ') :=
          (Finset.mul_prod_erase Z (fun ρ => (blaschke s₀ R' ρ w) ^ (m ρ)) hzZ).symm
        rw [hmul]; dsimp only [Q, blaschke]
        rw [mul_comm (R' : ℂ) (w - z), mul_div_assoc, mul_pow, mul_assoc]
      have hratio_ev : (fun w => f w / P w) =ᶠ[nhdsWithin z {z}ᶜ] (fun w => g w / Q w) := by
        filter_upwards [nhdsWithin_le_nhds hfg, self_mem_nhdsWithin] with w hfw hne
        simp only [mem_compl_iff, mem_singleton_iff] at hne
        have hpow_ne : (w - z) ^ (m z) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hne)
        rw [hfw, smul_eq_mul, hP_eq_Q w, mul_div_mul_left _ _ hpow_ne]
      have hlim : (nhdsWithin z {z}ᶜ).limUnder (fun w => f w / P w) = g z / Q z := by
        have htend : Tendsto (fun w => g w / Q w) (nhdsWithin z {z}ᶜ) (nhds (g z / Q z)) :=
          ((hg_an.continuousAt.div hQ_at.continuousAt hQz0).tendsto).mono_left nhdsWithin_le_nhds
        exact (htend.congr' hratio_ev.symm).limUnder_eq
      have hh_ev : h =ᶠ[nhds z] (fun w => g w / Q w) := by
        have hopen_notZ : (↑(Z.erase z) : Set ℂ)ᶜ ∈ nhds z :=
          (Z.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
        filter_upwards [hfg, hopen_notZ] with w hfw hw_not_erase
        by_cases hwz : w = z
        · subst hwz; simp only [h, if_pos hzZ, hlim]
        · have hwZ : w ∉ Z := fun hw => hw_not_erase (by simp [Finset.mem_erase, hwz, hw])
          have hpow_ne : (w - z) ^ (m z) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hwz)
          simp only [h, if_neg hwZ]
          rw [hfw, smul_eq_mul, hP_eq_Q w, mul_div_mul_left _ _ hpow_ne]
      have hdiv_diff : DifferentiableAt ℂ (fun w => g w / Q w) z :=
        hg_an.differentiableAt.div hQ_at hQz0
      exact (hdiv_diff.congr_of_eventuallyEq hh_ev).differentiableWithinAt
    · -- At `z ∉ Z`, `h =ᶠ[nhds z] f / P`
      have hopen_notZ : (↑Z : Set ℂ)ᶜ ∈ nhds z :=
        Z.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simpa using hzZ)
      have hh_ev : h =ᶠ[nhds z] (fun w => f w / P w) := by
        filter_upwards [hopen_notZ] with w hw
        have hwZ : w ∉ Z := by simpa using hw
        simp only [h, if_neg hwZ]
      have hf_at : DifferentiableAt ℂ f z := hf.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hR''_lt_R.le hz))
      have hP_at : DifferentiableAt ℂ P z := hP_diff_on.differentiableAt (isOpen_ball.mem_nhds hz)
      exact ((hf_at.div hP_at (hP_ne_zero z hz hzZ)).congr_of_eventuallyEq hh_ev).differentiableWithinAt
  -- `h` is nonvanishing on `ball s₀ r₀`
  have hh_ne_zero : ∀ z ∈ ball s₀ r₀, h z ≠ 0 := by
    intro z hz
    have hz_R'' : z ∈ ball s₀ R'' := ball_subset_ball (by linarith) hz
    by_cases hzZ : z ∈ Z
    · have hz_ball : z ∈ ball s₀ R := ball_subset_ball hR''_lt_R.le hz_R''
      obtain ⟨g, hg_an, hgz0, hfg⟩ := (hf_an z hz_ball).analyticOrderAt_ne_top.mp (hm_ne_top z hzZ)
      let Q : ℂ → ℂ := fun w =>
        ((R' : ℂ) / ((R' : ℂ) ^ 2 - starRingEnd ℂ (z - s₀) * (w - s₀))) ^ (m z) *
          ∏ ρ' ∈ Z.erase z, (blaschke s₀ R' ρ' w) ^ (m ρ')
      have hQ_diff : DifferentiableOn ℂ Q (ball s₀ R'') := by
        refine DifferentiableOn.mul (DifferentiableOn.pow (DifferentiableOn.div (differentiableOn_const _)
          (differentiableOn_const _ |>.sub (differentiableOn_const _ |>.mul (differentiableOn_id.sub (differentiableOn_const s₀))))
          fun w hw => hden_ne z hzZ w hw) (m z)) ?_
        have hpeq : (fun w => ∏ ρ' ∈ Z.erase z, (blaschke s₀ R' ρ' w) ^ (m ρ')) =
            ∏ ρ' ∈ Z.erase z, (fun w => (blaschke s₀ R' ρ' w) ^ (m ρ')) := by ext w; simp
        rw [hpeq]
        refine DifferentiableOn.finsetProd fun ρ' hρ' => DifferentiableOn.pow ?_ (m ρ')
        refine DifferentiableOn.div (differentiableOn_const _ |>.mul (differentiableOn_id.sub (differentiableOn_const ρ')))
          (differentiableOn_const _ |>.sub (differentiableOn_const _ |>.mul (differentiableOn_id.sub (differentiableOn_const s₀))))
          fun w hw => hden_ne ρ' (Finset.mem_of_mem_erase hρ') w hw
      have hQ_at : DifferentiableAt ℂ Q z := hQ_diff.differentiableAt (isOpen_ball.mem_nhds hz_R'')
      have hQz0 : Q z ≠ 0 := by
        refine mul_ne_zero (pow_ne_zero _ (div_ne_zero (Complex.ofReal_ne_zero.mpr hR'_pos.ne') (hden_ne z hzZ z hz_R''))) ?_
        refine Finset.prod_ne_zero_iff.mpr fun ρ' hρ' => pow_ne_zero _ ?_
        refine div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hR'_pos.ne')
          (sub_ne_zero.mpr (Finset.ne_of_mem_erase hρ').symm))
          (hden_ne ρ' (Finset.mem_of_mem_erase hρ') z hz_R'')
      have hP_eq_Q : ∀ w, P w = (w - z) ^ (m z) * Q w := by
        intro w
        have hmul : P w = (blaschke s₀ R' z w) ^ (m z) * ∏ ρ' ∈ Z.erase z, (blaschke s₀ R' ρ' w) ^ (m ρ') :=
          (Finset.mul_prod_erase Z (fun ρ => (blaschke s₀ R' ρ w) ^ (m ρ)) hzZ).symm
        rw [hmul]; dsimp only [Q, blaschke]
        rw [mul_comm (R' : ℂ) (w - z), mul_div_assoc, mul_pow, mul_assoc]
      have hratio_ev : (fun w => f w / P w) =ᶠ[nhdsWithin z {z}ᶜ] (fun w => g w / Q w) := by
        filter_upwards [nhdsWithin_le_nhds hfg, self_mem_nhdsWithin] with w hfw hne
        simp only [mem_compl_iff, mem_singleton_iff] at hne
        have hpow_ne : (w - z) ^ (m z) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hne)
        rw [hfw, smul_eq_mul, hP_eq_Q w, mul_div_mul_left _ _ hpow_ne]
      have hlim : (nhdsWithin z {z}ᶜ).limUnder (fun w => f w / P w) = g z / Q z := by
        have htend : Tendsto (fun w => g w / Q w) (nhdsWithin z {z}ᶜ) (nhds (g z / Q z)) :=
          ((hg_an.continuousAt.div hQ_at.continuousAt hQz0).tendsto).mono_left nhdsWithin_le_nhds
        exact (htend.congr' hratio_ev.symm).limUnder_eq
      simp only [h, if_pos hzZ, hlim]
      exact div_ne_zero hgz0 hQz0
    · have hfz0 : f z ≠ 0 := fun h0 => hzZ ((hZ_mem z).mpr ⟨ball_subset_closedBall hz, h0⟩)
      simp only [h, if_neg hzZ]
      exact div_ne_zero hfz0 (hP_ne_zero z hz_R'' hzZ)
  -- Step 4: Maximum Modulus Principle on `ball s₀ R'`
  have hh_bound : ∀ z ∈ closedBall s₀ R', ‖h z‖ ≤ ‖f s₀‖ * Real.exp M := by
    have hdiff_cl : DiffContOnCl ℂ h (ball s₀ R') :=
      ⟨hh_diff.mono (ball_subset_ball hR'_lt_R''.le),
        hh_diff.continuousOn.mono (by rw [closure_ball s₀ hR'_pos.ne']; exact closedBall_subset_ball hR'_lt_R'')⟩
    have hfront : ∀ z ∈ frontier (ball s₀ R'), ‖h z‖ ≤ ‖f s₀‖ * Real.exp M := by
      intro z hz
      rw [frontier_ball s₀ hR'_pos.ne'] at hz
      have hzn : ‖z - s₀‖ = R' := by simpa [mem_sphere, dist_eq_norm] using hz
      have hzZ : z ∉ Z := fun hmem => by linarith [hZ_norm z hmem]
      have hPz_norm : ‖P z‖ = 1 := by
        simp only [P, norm_prod, norm_pow]
        refine Finset.prod_eq_one fun ρ hρ => ?_
        rw [norm_blaschke_eq_one_on_sphere hR'_pos (lt_of_le_of_lt (hZ_norm ρ hρ) hr₀_lt_R') hzn, one_pow]
      simp only [h, if_neg hzZ, norm_div, hPz_norm, div_one]
      exact hbound z (by simp [mem_ball, dist_eq_norm, hzn, hR'_lt_R])
    intro z hz
    have hcl : z ∈ closure (ball s₀ R') := by rwa [closure_ball s₀ hR'_pos.ne']
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff_cl hfront hcl
  -- Step 5: Apply `exists_holomorphic_log_on_ball` and `norm_deriv_le_of_re_le_ball` to `h / h s₀`
  have hs₀Z : s₀ ∉ Z := fun hmem => hfs₀ ((hZ_mem s₀).mp hmem).2
  have hPs₀_norm_le : ‖P s₀‖ ≤ 1 := by
    simp only [P, norm_prod, norm_pow]
    refine Finset.prod_le_one (fun _ _ => by positivity) fun ρ hρ => ?_
    exact pow_le_one₀ (norm_nonneg _) (norm_blaschke_center_le_one hR'_pos (lt_of_le_of_lt (hZ_norm ρ hρ) hr₀_lt_R'))
  have hPs₀_ne : P s₀ ≠ 0 := hP_ne_zero s₀ (mem_ball_self (by positivity)) hs₀Z
  have hhs₀_ge : ‖f s₀‖ ≤ ‖h s₀‖ := by
    simp only [h, if_neg hs₀Z, norm_div]
    exact (le_div_iff₀ (norm_pos_iff.mpr hPs₀_ne)).mpr (by nlinarith [norm_nonneg (f s₀)])
  have hhs₀_ne : h s₀ ≠ 0 := hh_ne_zero s₀ (mem_ball_self hr₀_pos)
  obtain ⟨L, hL_diff, hLs₀, hLexp, hLderiv⟩ := exists_holomorphic_log_on_ball hr₀_pos
    (g := fun z => h z / h s₀)
    ((hh_diff.mono (ball_subset_ball (by linarith))).div_const (h s₀))
    (fun z hz => div_ne_zero (hh_ne_zero z hz) hhs₀_ne)
    (div_self hhs₀_ne)
  have hLre : ∀ z ∈ ball s₀ r₀, (L z).re ≤ M := by
    intro z hz
    have hexp_le : Real.exp (L z).re ≤ Real.exp M := by
      rw [← Complex.norm_exp, hLexp z hz, norm_div]
      rw [div_le_iff₀ (norm_pos_iff.mpr hhs₀_ne)]
      calc ‖h z‖ ≤ ‖f s₀‖ * Real.exp M := hh_bound z (ball_subset_closedBall (ball_subset_ball hr₀_lt_R'.le hz))
        _ ≤ ‖h s₀‖ * Real.exp M := mul_le_mul_of_nonneg_right hhs₀_ge (Real.exp_pos M).le
        _ = Real.exp M * ‖h s₀‖ := mul_comm _ _
    exact Real.exp_le_exp.mp hexp_le
  have hLderiv_s₀ : deriv L s₀ = deriv h s₀ / h s₀ := by
    have h1 := (hLderiv s₀ (mem_ball_self hr₀_pos)).deriv
    have h2 : deriv (fun z => h z / h s₀) s₀ = deriv h s₀ / h s₀ := deriv_div_const (h s₀)
    rw [h1, h2, div_self hhs₀_ne, div_one]
  have hnorm_logDeriv_h : ‖deriv h s₀ / h s₀‖ ≤ 3 * M / R := by
    calc ‖deriv h s₀ / h s₀‖ = ‖deriv L s₀‖ := by rw [hLderiv_s₀]
      _ ≤ 2 * M / r₀ := norm_deriv_le_of_re_le_ball hr₀_pos hM hL_diff hLs₀ hLre
      _ = 3 * M / R := by dsimp [r₀]; field_simp [hR.ne']
  -- Step 6: Relate `deriv f s₀ / f s₀` to `deriv h s₀ / h s₀` and `deriv P s₀ / P s₀`
  have hf_eq_hP : f =ᶠ[nhds s₀] fun z => h z * P z := by
    have hopen_notZ : (↑Z : Set ℂ)ᶜ ∈ nhds s₀ := Z.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simpa using hs₀Z)
    have hopen_ball : ball s₀ R'' ∈ nhds s₀ := isOpen_ball.mem_nhds (mem_ball_self (by positivity))
    filter_upwards [hopen_notZ, hopen_ball] with z hzZ hz_ball
    have hzZ' : z ∉ Z := by simpa using hzZ
    simp only [h, if_neg hzZ', div_mul_cancel₀ _ (hP_ne_zero z hz_ball hzZ')]
  have hP_deriv_s₀ : HasDerivAt P
      (P s₀ * ∑ ρ ∈ Z, (m ρ : ℂ) * (1 / (s₀ - ρ) + starRingEnd ℂ (ρ - s₀) / (R' : ℂ) ^ 2)) s₀ := by
    have hfactor : ∀ ρ ∈ Z, HasDerivAt (fun z => (blaschke s₀ R' ρ z) ^ (m ρ))
        ((blaschke s₀ R' ρ s₀) ^ (m ρ) * ((m ρ : ℂ) * (1 / (s₀ - ρ) + starRingEnd ℂ (ρ - s₀) / (R' : ℂ) ^ 2))) s₀ := by
      intro ρ hρ
      have hb := blaschke_logDeriv_at_center hR'_pos (lt_of_le_of_lt (hZ_norm ρ hρ) hr₀_lt_R') (hZ_ne_s₀ ρ hρ)
      have hp := hb.pow (m ρ)
      have hm1 : 1 ≤ m ρ := hm_pos ρ hρ
      refine hp.congr_deriv ?_
      have hpow_split : (blaschke s₀ R' ρ s₀) ^ (m ρ) = (blaschke s₀ R' ρ s₀) ^ (m ρ - 1) * blaschke s₀ R' ρ s₀ := by
        rw [← pow_succ, Nat.sub_add_cancel hm1]
      rw [hpow_split]; ring
    have hP_eq : P = ∏ ρ ∈ Z, (fun z => (blaschke s₀ R' ρ z) ^ (m ρ)) := by ext z; simp [P]
    have hprod := HasDerivAt.finsetProd (u := Z) (f := fun ρ z => (blaschke s₀ R' ρ z) ^ (m ρ))
      (f' := fun ρ => (blaschke s₀ R' ρ s₀) ^ (m ρ) * ((m ρ : ℂ) * (1 / (s₀ - ρ) + starRingEnd ℂ (ρ - s₀) / (R' : ℂ) ^ 2)))
      hfactor
    rw [← hP_eq] at hprod
    refine hprod.congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hmul := Finset.mul_prod_erase Z (fun ρ' => (blaschke s₀ R' ρ' s₀) ^ (m ρ')) hρ
    simp only [P, ← hmul]; ring
  have hf_logDeriv_eq : -deriv f s₀ / f s₀ =
      -(deriv h s₀ / h s₀) - ∑ ρ ∈ Z, (m ρ : ℂ) * (1 / (s₀ - ρ) + starRingEnd ℂ (ρ - s₀) / (R' : ℂ) ^ 2) := by
    have hh_at : HasDerivAt h (deriv h s₀) s₀ :=
      (hh_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))).hasDerivAt
    have hmul_deriv : HasDerivAt (fun z => h z * P z)
        (deriv h s₀ * P s₀ + h s₀ * (P s₀ * ∑ ρ ∈ Z, (m ρ : ℂ) * (1 / (s₀ - ρ) + starRingEnd ℂ (ρ - s₀) / (R' : ℂ) ^ 2))) s₀ :=
      hh_at.mul hP_deriv_s₀
    have hf_deriv : deriv f s₀ =
        deriv h s₀ * P s₀ + h s₀ * (P s₀ * ∑ ρ ∈ Z, (m ρ : ℂ) * (1 / (s₀ - ρ) + starRingEnd ℂ (ρ - s₀) / (R' : ℂ) ^ 2)) :=
      (hmul_deriv.congr_of_eventuallyEq hf_eq_hP).deriv
    have hfs₀_eq : f s₀ = h s₀ * P s₀ := hf_eq_hP.eq_of_nhds
    rw [hf_deriv, hfs₀_eq]
    field_simp [hhs₀_ne, hPs₀_ne]; ring
  -- Take real parts
  have hre_eq : (-deriv f s₀ / f s₀).re =
      -(deriv h s₀ / h s₀).re -
        ∑ ρ ∈ Z, (m ρ : ℝ) * ((s₀.re - ρ.re) * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R' ^ 2)) := by
    rw [hf_logDeriv_eq, Complex.sub_re, Complex.neg_re, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      re_blaschke_logDeriv_center_eq]
  have hterm_nn : ∀ ρ ∈ Z, 0 ≤ (m ρ : ℝ) * ((s₀.re - ρ.re) * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R' ^ 2)) := by
    intro ρ hρ
    have hre_nn : 0 ≤ s₀.re - ρ.re := by linarith [hzeros_le ρ (hZ_mem ρ |>.mp hρ).1 (hZ_mem ρ |>.mp hρ).2]
    have hnorm_pos : 0 < ‖s₀ - ρ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hZ_ne_s₀ ρ hρ).symm)
    have hnorm_lt : ‖s₀ - ρ‖ < R' := by
      rw [norm_sub_rev]; exact lt_of_le_of_lt (hZ_norm ρ hρ) hr₀_lt_R'
    have hdiff_nn : 0 ≤ 1 / ‖s₀ - ρ‖ ^ 2 - 1 / R' ^ 2 := by
      have : ‖s₀ - ρ‖ ^ 2 ≤ R' ^ 2 := sq_le_sq' (by linarith) hnorm_lt.le
      have := one_div_le_one_div_of_le (sq_pos_of_pos hnorm_pos) this
      linarith
    positivity
  have hneg_re_le : -(deriv h s₀ / h s₀).re ≤ 3 * M / R := by
    calc -(deriv h s₀ / h s₀).re ≤ |(deriv h s₀ / h s₀).re| := neg_le_abs _
      _ ≤ ‖deriv h s₀ / h s₀‖ := Complex.abs_re_le_norm _
      _ ≤ 3 * M / R := hnorm_logDeriv_h
  constructor
  · have hsum_nn : 0 ≤ ∑ ρ ∈ Z, (m ρ : ℝ) * ((s₀.re - ρ.re) * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R' ^ 2)) :=
      Finset.sum_nonneg hterm_nn
    linarith
  · intro ρ₀ hρ₀_mem hρ₀_zero hρ₀_im hρ₀_re
    have hρ₀Z : ρ₀ ∈ Z := (hZ_mem ρ₀).mpr ⟨hρ₀_mem, hρ₀_zero⟩
    have hsum_ge : (m ρ₀ : ℝ) * ((s₀.re - ρ₀.re) * (1 / ‖s₀ - ρ₀‖ ^ 2 - 1 / R' ^ 2)) ≤
        ∑ ρ ∈ Z, (m ρ : ℝ) * ((s₀.re - ρ.re) * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R' ^ 2)) :=
      Finset.single_le_sum hterm_nn hρ₀Z
    have hnorm_eq : ‖s₀ - ρ₀‖ = s₀.re - ρ₀.re := by
      have hreal : s₀ - ρ₀ = ((s₀.re - ρ₀.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [hρ₀_im]
      rw [hreal, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hm1 : (1 : ℝ) ≤ (m ρ₀ : ℝ) := by exact_mod_cast hm_pos ρ₀ hρ₀Z
    have hsingle_ge : 1 / (s₀.re - ρ₀.re) - (s₀.re - ρ₀.re) / R' ^ 2 ≤
        (m ρ₀ : ℝ) * ((s₀.re - ρ₀.re) * (1 / ‖s₀ - ρ₀‖ ^ 2 - 1 / R' ^ 2)) := by
      have hpos : 0 < s₀.re - ρ₀.re := by linarith
      have heq : (s₀.re - ρ₀.re) * (1 / ‖s₀ - ρ₀‖ ^ 2 - 1 / R' ^ 2) =
          1 / (s₀.re - ρ₀.re) - (s₀.re - ρ₀.re) / R' ^ 2 := by
        rw [hnorm_eq]; field_simp [hpos.ne', hR'_pos.ne']
      rw [heq]
      have hnn : 0 ≤ 1 / (s₀.re - ρ₀.re) - (s₀.re - ρ₀.re) / R' ^ 2 := by
        rw [← heq]
        have hlt : ‖s₀ - ρ₀‖ < R' := by
          rw [norm_sub_rev]; exact lt_of_le_of_lt (hZ_norm ρ₀ hρ₀Z) hr₀_lt_R'
        have := one_div_le_one_div_of_le (sq_pos_of_pos (by rw [hnorm_eq]; exact hpos))
          (sq_le_sq' (by linarith [norm_nonneg (s₀ - ρ₀)]) hlt.le)
        exact mul_nonneg hpos.le (by linarith)
      nlinarith
    linarith

/-!
## Section 3: Elementary Bounds for `ζ(s)` and `-ζ'/ζ(s)` on `Re(s) > 1`
-/

/-- For `1 < s.re`, `‖riemannZeta s‖⁻¹ ≤ 1 + 1 / (s.re - 1)` (via `LSeries` of Möbius `μ`). -/
lemma inv_norm_riemannZeta_le {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖⁻¹ ≤ 1 + 1 / (s.re - 1) := by
  have hmul : riemannZeta s * LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s = 1 := by
    have h1 := LSeries_one_mul_Lseries_moebius hs
    rw [LSeries_one_eq_riemannZeta hs] at h1
    exact h1
  have hinv_eq : ‖riemannZeta s‖⁻¹ = ‖LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s‖ := by
    have hne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
    have hL : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s = (riemannZeta s)⁻¹ :=
      eq_inv_of_mul_eq_one_right hmul
    rw [hL, norm_inv]
  rw [hinv_eq]
  have hsumm : Summable fun n : ℕ => ‖LSeries.term (fun k => (ArithmeticFunction.moebius k : ℂ)) s n‖ := by
    have h := (ArithmeticFunction.LSeriesSummable_moebius_iff (s := s)).mpr hs
    exact h.norm
  have hsumm_r : Summable fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s.re) := by
    have h1 : Summable fun n : ℕ => ((n : ℝ) ^ s.re)⁻¹ := Real.summable_nat_rpow_inv.mpr hs
    refine h1.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
    split_ifs with hn
    · positivity
    · rw [Real.rpow_neg (Nat.cast_nonneg n)]
  have hle_tsum : ‖LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s‖ ≤
      ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s.re)) := by
    calc ‖∑' n : ℕ, LSeries.term (fun k => (ArithmeticFunction.moebius k : ℂ)) s n‖
        ≤ ∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.moebius k : ℂ)) s n‖ :=
          norm_tsum_le_tsum_norm hsumm
      _ ≤ ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s.re)) := by
          refine Summable.tsum_le_tsum (fun n => ?_) hsumm hsumm_r
          by_cases hn : n = 0
          · simp [hn, LSeries.term]
          · simp only [LSeries.term, if_neg hn, norm_div]
            have hμ : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
              rw [Complex.norm_intCast]
              have hle : |ArithmeticFunction.moebius n| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
              exact_mod_cast hle
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
            have hden : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
              rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
            rw [hden, Real.rpow_neg hn_pos.le, ← one_div]
            exact div_le_div_of_nonneg_right hμ (by positivity)
  -- Bound `∑'_{n ≥ 1} n^{-σ} ≤ 1 + 1 / (σ - 1)` via partial sums and integral comparison
  have htsum_le : ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s.re)) ≤ 1 + 1 / (s.re - 1) := by
    refine hsumm_r.tsum_le_of_sum_range_le fun N => ?_
    induction N with
    | zero => simp; positivity
    | succ N ih =>
      -- Direct bound for `∑_{n ∈ range (N+1)}`: split `n = 0, 1` and `2 ≤ n ≤ N`
      have hstep : ∀ k : ℕ, 2 ≤ k → (k : ℝ) ^ (-s.re) ≤
          (((k - 1 : ℕ) : ℝ) ^ (1 - s.re) - (k : ℝ) ^ (1 - s.re)) / (s.re - 1) := by
        intro k hk
        have hk1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
        have hkeq : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : (k - 1) + 1 = k)
        have hanti : ∀ x ∈ Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ), (k : ℝ) ^ (-s.re) ≤ x ^ (-s.re) := by
          intro x hx
          have hx_pos : 0 < x := by linarith [hx.1]
          rw [Real.rpow_neg (by linarith), Real.rpow_neg hx_pos.le]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hx_pos.le hx.2 (by linarith))
        have hint : ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), x ^ (-s.re) =
            (((k : ℝ) ^ (1 - s.re) - ((k - 1 : ℕ) : ℝ) ^ (1 - s.re)) / (1 - s.re)) := by
          have h := integral_rpow (a := ((k - 1 : ℕ) : ℝ)) (b := (k : ℝ)) (r := -s.re)
            (Or.inr ⟨by linarith, by intro h0; rw [Set.uIcc_of_le (by linarith)] at h0; linarith [h0.1]⟩)
          simpa [sub_eq_add_neg, add_comm] using h
        have hcomp : ∫ _x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), (k : ℝ) ^ (-s.re) ≤
            ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), x ^ (-s.re) := by
          refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const ?_ hanti
          exact ContinuousOn.intervalIntegrable (ContinuousOn.rpow_const continuousOn_id fun x hx =>
            Or.inl (by
              have hx' : ((k - 1 : ℕ) : ℝ) ≤ x := by
                rw [Set.uIcc_of_le (by linarith)] at hx; exact hx.1
              linarith))
        rw [intervalIntegral.integral_const, smul_eq_mul, show (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 by linarith,
          one_mul, hint] at hcomp
        have heq : ((k : ℝ) ^ (1 - s.re) - ((k - 1 : ℕ) : ℝ) ^ (1 - s.re)) / (1 - s.re) =
            (((k - 1 : ℕ) : ℝ) ^ (1 - s.re) - (k : ℝ) ^ (1 - s.re)) / (s.re - 1) := by
          have h1 : 1 - s.re ≠ 0 := by linarith
          have h2 : s.re - 1 ≠ 0 := by linarith
          field_simp [h1, h2]; ring
        linarith
      -- Telescope `∑_{k=2}^N`
      have htele : ∀ M : ℕ, ∑ n ∈ Finset.range (M + 1), (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s.re)) ≤
          1 + (1 - ((max 1 M : ℕ) : ℝ) ^ (1 - s.re)) / (s.re - 1) := by
        intro M
        induction M with
        | zero => simp
        | succ M ihM =>
          rw [Finset.sum_range_succ]
          by_cases hM0 : M = 0
          · subst hM0; simp
          · have hM1 : 1 ≤ M := by omega
            have hM2 : 2 ≤ M + 1 := by omega
            have hmax1 : max 1 M = M := Nat.max_eq_right hM1
            have hmax2 : max 1 (M + 1) = M + 1 := Nat.max_eq_right (by omega)
            rw [hmax1] at ihM
            rw [hmax2, if_neg (by omega)]
            have hs := hstep (M + 1) hM2
            simp only [Nat.add_sub_cancel] at hs
            have hadd : (1 - (M : ℝ) ^ (1 - s.re)) / (s.re - 1) +
                ((M : ℝ) ^ (1 - s.re) - ((M + 1 : ℕ) : ℝ) ^ (1 - s.re)) / (s.re - 1) =
                (1 - ((M + 1 : ℕ) : ℝ) ^ (1 - s.re)) / (s.re - 1) := by ring
            linarith
      have hN := htele N
      have hnn : 0 ≤ ((max 1 N : ℕ) : ℝ) ^ (1 - s.re) := by positivity
      have hdiv : (1 - ((max 1 N : ℕ) : ℝ) ^ (1 - s.re)) / (s.re - 1) ≤ 1 / (s.re - 1) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      linarith
  exact hle_tsum.trans htsum_le

/-- Near the simple pole `s = 1`, `(-ζ'/ζ(σ)).re ≤ 1 / (σ - 1) + C₀` uniformly for `1 < σ ≤ 2`. -/
lemma neg_logDeriv_zeta_real_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C₀ := by
  let g : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1
  have hg_diff : Differentiable ℂ g := by
    have hdiff_compl : DifferentiableOn ℂ (fun s => (s - 1) * riemannZeta s) ({1}ᶜ : Set ℂ) := by
      intro s hs
      exact ((differentiableAt_id.sub (differentiableAt_const 1)).mul
        (differentiableAt_riemannZeta hs)).differentiableWithinAt
    have hlim : (nhdsWithin (1 : ℂ) {1}ᶜ).limUnder (fun s => (s - 1) * riemannZeta s) = 1 :=
      riemannZeta_residue_one.limUnder_eq
    have ho : (fun z => (z - 1) * riemannZeta z - ((1 : ℂ) - 1) * riemannZeta 1) =o[nhdsWithin 1 {1}ᶜ]
        fun z => (z - 1)⁻¹ := by
      have htend : Tendsto (fun z => (z - 1) * riemannZeta z * (z - 1)) (nhdsWithin 1 {1}ᶜ) (nhds 0) := by
        have hsub : Tendsto (fun z : ℂ => z - 1) (nhdsWithin 1 {1}ᶜ) (nhds (1 - 1)) :=
          ((continuous_id.sub continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
        simpa [sub_self, mul_zero] using riemannZeta_residue_one.mul hsub
      rw [Asymptotics.isLittleO_iff_tendsto']
      · simpa [sub_self, zero_mul, sub_zero, div_inv_eq_mul] using htend
      · filter_upwards [self_mem_nhdsWithin] with z hz h0
        exfalso; exact inv_ne_zero (sub_ne_zero.mpr hz) h0
    have hdiff_univ : DifferentiableOn ℂ (Function.update (fun s => (s - 1) * riemannZeta s) 1
        ((nhdsWithin (1 : ℂ) {1}ᶜ).limUnder (fun s => (s - 1) * riemannZeta s))) Set.univ :=
      Complex.differentiableOn_update_limUnder_of_isLittleO Filter.univ_mem
        (by rw [Set.sdiff_eq_compl_inter, Set.inter_univ]; exact hdiff_compl) ho
    rw [hlim] at hdiff_univ
    exact differentiableOn_univ.mp hdiff_univ
  have hg_ne : ∀ σ ∈ Set.Icc (1 : ℝ) 2, g (σ : ℂ) ≠ 0 := by
    intro σ hσ
    by_cases h1 : σ = 1
    · subst h1; simp [g]
    · have hne : (σ : ℂ) ≠ 1 := by exact_mod_cast h1
      simp only [g, Function.update_of_ne hne]
      exact mul_ne_zero (sub_ne_zero.mpr hne) (riemannZeta_ne_zero_of_one_le_re (by simp [hσ.1]))
  have hcont : ContinuousOn (fun σ : ℝ => ‖deriv g (σ : ℂ) / g (σ : ℂ)‖) (Set.Icc 1 2) := by
    have hdg : Continuous (deriv g) := (hg_diff.contDiff (n := 2)).continuous_deriv (by decide)
    refine ContinuousOn.norm (ContinuousOn.div
      (hdg.comp Complex.continuous_ofReal).continuousOn
      (hg_diff.continuous.comp Complex.continuous_ofReal).continuousOn hg_ne)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), ?_⟩
  intro σ hσ1 hσ2
  have hne : (σ : ℂ) ≠ 1 := by exact_mod_cast hσ1.ne'
  have hg_ev : g =ᶠ[nhds (σ : ℂ)] fun s => (s - 1) * riemannZeta s := by
    filter_upwards [isOpen_ne.mem_nhds hne] with s hs
    simp [g, Function.update_of_ne hs]
  have hderiv_g : deriv g (σ : ℂ) = riemannZeta (σ : ℂ) + ((σ : ℂ) - 1) * deriv riemannZeta (σ : ℂ) := by
    have h1 : HasDerivAt (fun s => (s - 1) * riemannZeta s)
        (1 * riemannZeta (σ : ℂ) + ((σ : ℂ) - 1) * deriv riemannZeta (σ : ℂ)) (σ : ℂ) :=
      ((hasDerivAt_id (σ : ℂ)).sub_const 1).mul (differentiableAt_riemannZeta hne).hasDerivAt
    simpa [one_mul] using (h1.congr_of_eventuallyEq hg_ev).deriv
  have hζ_ne : riemannZeta (σ : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp [hσ1.le])
  have hg_val : g (σ : ℂ) = ((σ : ℂ) - 1) * riemannZeta (σ : ℂ) := by simp [g, Function.update_of_ne hne]
  have hid : -deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ) =
      1 / ((σ : ℂ) - 1) - deriv g (σ : ℂ) / g (σ : ℂ) := by
    rw [hderiv_g, hg_val]
    have hsub : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hne
    field_simp [hsub, hζ_ne]; ring
  have hre1 : (1 / ((σ : ℂ) - 1)).re = 1 / (σ - 1) := by
    rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; rfl,
      one_div, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  have hbd : ‖deriv g (σ : ℂ) / g (σ : ℂ)‖ ≤ M := by
    have := hM σ ⟨hσ1.le, hσ2⟩
    rwa [Real.norm_of_nonneg (norm_nonneg _)] at this
  rw [hid, Complex.sub_re, hre1]
  have habs : -(deriv g (σ : ℂ) / g (σ : ℂ)).re ≤ M :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hbd)
  linarith [le_max_left M 1]

/-- **The 3–4–1 trigonometric inequality** for `-ζ'/ζ` on `σ > 1` (0 axioms):
`3 Re(-ζ'/ζ(σ)) + 4 Re(-ζ'/ζ(σ + it)) + Re(-ζ'/ζ(σ + 2it)) ≥ 0`. -/
private lemma trig_341_zeta_logDeriv {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re +
        4 * (-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) /
          riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).re +
        (-deriv riemannZeta ((σ : ℂ) + (2 * t : ℂ) * Complex.I) /
          riemannZeta ((σ : ℂ) + (2 * t : ℂ) * Complex.I)).re := by
  let s₀ : ℂ := (σ : ℂ)
  let s₁ : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  let s₂ : ℂ := (σ : ℂ) + (2 * t : ℂ) * Complex.I
  have hs₀ : 1 < s₀.re := by simp [s₀, hσ]
  have hs₁ : 1 < s₁.re := by simp [s₁, hσ]
  have hs₂ : 1 < s₂.re := by simp [s₂, hσ]
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs₀,
    ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs₁,
    ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs₂]
  have hsum₀ : Summable fun n => LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s₀ n :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs₀
  have hsum₁ : Summable fun n => LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s₁ n :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs₁
  have hsum₂ : Summable fun n => LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s₂ n :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs₂
  have hre₀ : (LSeries (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s₀).re =
      ∑' n, (LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s₀ n).re :=
    Complex.re_tsum hsum₀
  have hre₁ : (LSeries (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s₁).re =
      ∑' n, (LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s₁ n).re :=
    Complex.re_tsum hsum₁
  have hre₂ : (LSeries (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s₂).re =
      ∑' n, (LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s₂ n).re :=
    Complex.re_tsum hsum₂
  have hre_sum₀ : Summable fun n => (LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s₀ n).re :=
    Complex.reCLM.summable hsum₀
  have hre_sum₁ : Summable fun n => (LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s₁ n).re :=
    Complex.reCLM.summable hsum₁
  have hre_sum₂ : Summable fun n => (LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s₂ n).re :=
    Complex.reCLM.summable hsum₂
  rw [hre₀, hre₁, hre₂,
    ← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add (hre_sum₀.mul_left 3) (hre_sum₁.mul_left 4),
    ← Summable.tsum_add ((hre_sum₀.mul_left 3).add (hre_sum₁.mul_left 4)) hre_sum₂]
  refine tsum_nonneg fun n => ?_
  by_cases hn : n = 0
  · simp [hn, LSeries.term]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hΛ_nn : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hterm_re : ∀ u : ℝ,
        (LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((σ : ℂ) + (u : ℂ) * Complex.I) n).re =
          ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * Real.cos (u * Real.log (n : ℝ)) := by
      intro u
      simp only [LSeries.term, if_neg hn]
      rw [div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.ofReal_natCast,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne')]
      have hlog : Complex.log ((n : ℝ) : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := (Complex.ofReal_log hn_pos.le).symm
      rw [hlog]
      have hexp : ((Real.log (n : ℝ) : ℝ) : ℂ) * -((σ : ℂ) + (u : ℂ) * Complex.I) =
          ((-σ * Real.log (n : ℝ) : ℝ) : ℂ) + ((-(u * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hexp, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp, ← mul_assoc,
        ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Real.cos_neg,
        Real.rpow_def_of_pos hn_pos]
      ring
    have h0 := hterm_re 0
    have h1 := hterm_re t
    have h2 := hterm_re (2 * t)
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Real.cos_zero, mul_one] at h0
    have hs₂_eq : s₂ = (σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I := by simp [s₂]
    rw [show s₀ = (σ : ℂ) from rfl, h0, show s₁ = (σ : ℂ) + (t : ℂ) * Complex.I from rfl, h1, hs₂_eq, h2]
    have htrig : 0 ≤ 3 + 4 * Real.cos (t * Real.log (n : ℝ)) + Real.cos (2 * t * Real.log (n : ℝ)) := by
      have hcos2 : Real.cos (2 * t * Real.log (n : ℝ)) = 2 * (Real.cos (t * Real.log (n : ℝ))) ^ 2 - 1 := by
        rw [show 2 * t * Real.log (n : ℝ) = 2 * (t * Real.log (n : ℝ)) by ring, Real.cos_two_mul]
      rw [hcos2]
      nlinarith [sq_nonneg (1 + Real.cos (t * Real.log (n : ℝ)))]
    have hfac : 3 * (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) +
        4 * (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log (n : ℝ))) +
        ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * Real.cos (2 * t * Real.log (n : ℝ)) =
        ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) *
          (3 + 4 * Real.cos (t * Real.log (n : ℝ)) + Real.cos (2 * t * Real.log (n : ℝ))) := by ring
    rw [hfac]
    exact mul_nonneg (mul_nonneg hΛ_nn (by positivity)) htrig

/-!
## Section 4: Compactness Bound on Bounded Heights `3 ≤ |ρ.im| ≤ T₀`
-/

/-- On any bounded height strip `3 ≤ |ρ.im| ≤ T₀`, `ζ` has a uniform zero-free gap `1 - ρ.re ≥ δ₀ > 0`. -/
private lemma vk_zero_free_bounded_height (T₀ : ℝ) (hT₀ : 3 ≤ T₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      3 ≤ |ρ.im| → |ρ.im| ≤ T₀ → ρ.re ≤ 1 - c₀ / vkF |ρ.im| := by
  let K : Set ℂ := {s : ℂ | 0 ≤ s.re ∧ s.re ≤ 1 ∧ 3 ≤ |s.im| ∧ |s.im| ≤ T₀}
  have hK_compact : IsCompact K := by
    have hK_eq : K = Complex.equivRealProdCLM.symm '' (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-T₀) (-3) ∪ Set.Icc 3 T₀)) := by
      ext s
      simp only [K, Set.mem_setOf_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc, Set.mem_union]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨(s.re, s.im), ⟨⟨h1, h2⟩, ?_⟩, by apply Complex.ext <;> simp⟩
        rcases le_or_gt 0 s.im with him | him
        · right; rw [abs_of_nonneg him] at h3 h4; exact ⟨h3, h4⟩
        · left; rw [abs_of_neg him] at h3 h4; exact ⟨by linarith, by linarith⟩
      · rintro ⟨⟨x, y⟩, ⟨⟨h1, h2⟩, (⟨h3, h4⟩ | ⟨h3, h4⟩)⟩, rfl⟩
        · refine ⟨h1, h2, ?_, ?_⟩ <;> simp [abs_of_neg (by linarith : y < 0)] <;> linarith
        · refine ⟨h1, h2, ?_, ?_⟩ <;> simp [abs_of_nonneg (by linarith : 0 ≤ y)] <;> linarith
    rw [hK_eq]
    exact ((isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc))).image
      Complex.equivRealProdCLM.symm.continuous
  have hK_ne1 : ∀ s ∈ K, s ≠ 1 := by
    intro s hs h1; subst h1; simp [K] at hs; linarith
  have hζ_cont : ContinuousOn riemannZeta K :=
    fun s hs => (differentiableAt_riemannZeta (hK_ne1 s hs)).continuousAt.continuousWithinAt
  let Z : Set ℂ := {s ∈ K | riemannZeta s = 0}
  have hZ_compact : IsCompact Z :=
    hK_compact.of_isClosed_subset
      (hζ_cont.preimage_isClosed_of_isClosed hK_compact.isClosed isClosed_singleton)
      (fun _ h => h.1)
  by_cases hZ_emp : Z.Nonempty
  · obtain ⟨ρ₁, hρ₁Z, hρ₁_min⟩ :=
      hZ_compact.exists_isMinOn hZ_emp (continuous_const.sub Complex.continuous_re).continuousOn
    have hgap_pos : 0 < 1 - ρ₁.re := by
      have hne1 : ρ₁.re < 1 := by
        by_contra hge
        push_neg at hge
        exact riemannZeta_ne_zero_of_one_le_re hge hρ₁Z.2
      linarith
    have hvk3_pos : 0 < vkF 3 := by
      unfold vkF
      have h1 : 1 < Real.log 3 := by linarith [Real.log_three_gt_d9]
      have h2 : 0 < Real.log (Real.log 3) := Real.log_pos h1
      positivity
    refine ⟨(1 - ρ₁.re) * vkF 3, mul_pos hgap_pos hvk3_pos, ?_⟩
    intro ρ hζ hre0 hre1 him3 himT
    have hρZ : ρ ∈ Z := ⟨⟨hre0.le, hre1.le, him3, himT⟩, hζ⟩
    have hmin : 1 - ρ₁.re ≤ 1 - ρ.re := hρ₁_min hρZ
    have hvk_le : vkF 3 ≤ vkF |ρ.im| := vkF_mono le_rfl him3
    have hdiv : (1 - ρ₁.re) * vkF 3 / vkF |ρ.im| ≤ 1 - ρ₁.re := by
      rw [div_le_iff₀ (lt_of_lt_of_le hvk3_pos hvk_le)]
      exact mul_le_mul_of_nonneg_left hvk_le hgap_pos.le
    linarith
  · refine ⟨1, zero_lt_one, ?_⟩
    intro ρ hζ hre0 hre1 him3 himT
    exfalso; exact hZ_emp ⟨ρ, ⟨⟨hre0.le, hre1.le, him3, himT⟩, hζ⟩⟩

/-!
## Section 5: Main Theorem — Vinogradov–Korobov Zero-Free Region (`ZetaZeroVKRegion`)
-/

set_option maxHeartbeats 800000 in
/-- **Vinogradov–Korobov zero-free region for `riemannZeta`** (Paper Theorem 3.1, 0 axioms):
there exists `c > 0` such that every nontrivial zero `ρ` of `ζ` with `3 ≤ |ρ.im|` satisfies
`ρ.re ≤ 1 - c / ((log |ρ.im|)^{2/3} (log log |ρ.im|)^{1/3})`. -/
theorem zeta_zero_VK_region_proved : ZetaZeroVKRegion := by
  obtain ⟨A, B, hA, hB, hrich⟩ := Goldbach.ZetaRichert.norm_riemannZeta_richert
  obtain ⟨C₀, hC₀, hreal⟩ := neg_logDeriv_zeta_real_le
  -- Choose threshold `T₀` large enough for all asymptotic inequalities
  set cR : ℝ := B ^ (-(2 : ℝ) / 3)
  have hcR_pos : 0 < cR := by positivity
  set D : ℝ := 70 * B ^ ((2 : ℝ) / 3) + 1
  have hD_pos : 0 < D := by positivity
  -- Threshold `L₀` for `log log γ`: we pick `T₀ = exp (exp L₀)` with `L₀` large enough
  set L₀ : ℝ := max 100 (max (4 * cR + 1)
    (max (Real.log (max A 1) + Real.log (max (8 * D) 1) + 20) (6 * C₀ + 1)))
  have hL₀_ge : 100 ≤ L₀ := le_max_left _ _
  have hL₀_cR : 4 * cR + 1 ≤ L₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hL₀_log : Real.log (max A 1) + Real.log (max (8 * D) 1) + 20 ≤ L₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hL₀_C0 : 6 * C₀ + 1 ≤ L₀ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  set T₀ : ℝ := Real.exp (Real.exp L₀)
  have hT₀_ge4 : 4 ≤ T₀ := by
    have h1 : (101 : ℝ) ≤ Real.exp L₀ := by linarith [Real.add_one_le_exp L₀]
    have h2 : (102 : ℝ) ≤ Real.exp (Real.exp L₀) := by linarith [Real.add_one_le_exp (Real.exp L₀)]
    linarith
  have hT₀_ge3 : 3 ≤ T₀ := by linarith
  obtain ⟨c₀, hc₀, hbounded⟩ := vk_zero_free_bounded_height T₀ hT₀_ge3
  set c : ℝ := min c₀ (min (1 / (14 * D)) (cR / 4))
  have hc_pos : 0 < c := lt_min hc₀ (lt_min (by positivity) (by positivity))
  refine ⟨c, hc_pos, ?_⟩
  -- Reduce to `γ = ρ.im > 0` via `riemannZeta_conj`
  have hpos_im : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 3 ≤ ρ.im →
      ρ.re ≤ 1 - c / vkF ρ.im := by
    intro ρ hζ hre0 hre1 hγ3
    by_cases hγ_le : ρ.im ≤ T₀
    · have habs : |ρ.im| = ρ.im := abs_of_pos (by linarith)
      have hbd := hbounded ρ hζ hre0 hre1 (by rwa [habs]) (by rwa [habs])
      rw [habs] at hbd
      have hvk_pos : 0 < vkF ρ.im := by
        unfold vkF
        have h1 : 1 < Real.log ρ.im := by linarith [Real.log_three_gt_d9, Real.log_le_log (by norm_num) hγ3]
        have h2 : 0 < Real.log (Real.log ρ.im) := Real.log_pos h1
        positivity
      have hc_le : c / vkF ρ.im ≤ c₀ / vkF ρ.im := div_le_div_of_nonneg_right (min_le_left _ _) hvk_pos.le
      linarith
    -- Now `T₀ < γ := ρ.im`
    push_neg at hγ_le
    set γ : ℝ := ρ.im
    set β : ℝ := ρ.re
    have hγ_pos : 0 < γ := by linarith
    have hlogγ_ge : Real.exp L₀ < Real.log γ := by
      rw [← Real.log_exp (Real.exp L₀)]; exact Real.log_lt_log (Real.exp_pos _) hγ_le
    have hlogγ_pos : 0 < Real.log γ := lt_trans (Real.exp_pos _) hlogγ_ge
    have hllγ_ge : L₀ < Real.log (Real.log γ) := by
      rw [← Real.log_exp L₀]; exact Real.log_lt_log (Real.exp_pos _) hlogγ_ge
    have hllγ_pos : 0 < Real.log (Real.log γ) := by linarith
    have hvk_pos : 0 < vkF γ := by unfold vkF; positivity
    -- Choose `R = cR * (log log γ / log γ)^(2/3)` and `σ = 1 + 1 / (2 * D * vkF γ)`
    set R : ℝ := cR * (Real.log (Real.log γ) / Real.log γ) ^ ((2 : ℝ) / 3)
    have hR_pos : 0 < R := by positivity
    -- Show `log log γ / log γ` is tiny (`≤ exp(-L₀ / 2)`)
    have hll_div_log_small : Real.log (Real.log γ) / Real.log γ ≤ (Real.log (Real.log γ)) ^ (-2 : ℝ) := by
      -- Since `x = log log γ ≥ 100`, `exp x ≥ x^3`, so `x / exp x ≤ x^(-2)`
      set x : ℝ := Real.log (Real.log γ)
      have hx100 : 100 ≤ x := by linarith
      have hx3_le : x ^ 3 ≤ Real.exp x := by
        have h1 : 1 + x / 3 ≤ Real.exp (x / 3) := by linarith [Real.add_one_le_exp (x / 3)]
        have h2 : (x / 3) ^ 3 ≤ (Real.exp (x / 3)) ^ 3 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 3
        rw [← Real.exp_nat_mul, show (3 : ℕ) * (x / 3) = x by ring] at h2
        -- Need `x^3 ≤ exp x`; use `(x / 4)^4` instead!
        have h4 : (x / 4) ^ 4 ≤ (Real.exp (x / 4)) ^ 4 :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (x / 4)]) 4
        rw [← Real.exp_nat_mul, show (4 : ℕ) * (x / 4) = x by ring] at h4
        -- `(x/4)^4 = x^4 / 256 ≥ x^3 * (100/256)` — use `(x/5)^5`? Even simpler: `x / 10 ≥ 10`, `(x/5)^5 = x^5 / 3125 ≥ x^3 * (10000/3125) ≥ x^3`!
        have h5 : (x / 5) ^ 5 ≤ (Real.exp (x / 5)) ^ 5 :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (x / 5)]) 5
        rw [← Real.exp_nat_mul, show (5 : ℕ) * (x / 5) = x by ring] at h5
        have hx5 : x ^ 3 ≤ (x / 5) ^ 5 := by
          have : (x / 5) ^ 5 = x ^ 3 * (x ^ 2 / 3125) := by ring
          rw [this]
          have : (1 : ℝ) ≤ x ^ 2 / 3125 := by nlinarith
          nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ x) 3]
        exact hx5.trans h5
      have hexp_eq : Real.exp x = Real.log γ := Real.exp_log hlogγ_pos
      rw [hexp_eq] at hx3_le
      rw [Real.rpow_neg hllγ_pos.le, show (x ^ (2 : ℝ))⁻¹ = 1 / x ^ 2 by rw [one_div]; norm_cast]
      rw [div_le_div_iff₀ hlogγ_pos (sq_pos_of_pos hllγ_pos)]
      nlinarith
    have hR_le_quarter : R ≤ 1 / 4 := by
      have h1 : (Real.log (Real.log γ) / Real.log γ) ^ ((2 : ℝ) / 3) ≤ (Real.log (Real.log γ)) ^ (-(4 : ℝ) / 3) := by
        calc (Real.log (Real.log γ) / Real.log γ) ^ ((2 : ℝ) / 3)
            ≤ ((Real.log (Real.log γ)) ^ (-2 : ℝ)) ^ ((2 : ℝ) / 3) :=
              Real.rpow_le_rpow (by positivity) hll_div_log_small (by norm_num)
          _ = (Real.log (Real.log γ)) ^ (-(4 : ℝ) / 3) := by
              rw [← Real.rpow_mul hllγ_pos.le]; congr 1; ring
      have h2 : (Real.log (Real.log γ)) ^ (-(4 : ℝ) / 3) ≤ 1 / Real.log (Real.log γ) := by
        rw [one_div, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hcR_le : cR ≤ Real.log (Real.log γ) / 4 := by linarith
      calc R = cR * (Real.log (Real.log γ) / Real.log γ) ^ ((2 : ℝ) / 3) := rfl
        _ ≤ cR * (1 / Real.log (Real.log γ)) := mul_le_mul_of_nonneg_left (h1.trans h2) hcR_pos.le
        _ ≤ 1 / 4 := by
            rw [mul_one_div, div_le_iff₀ hllγ_pos]; linarith
    -- Case A: `1 - β ≥ R / 4` — trivial since `R / 4 ≥ c / vkF γ`!
    by_cases hfar : R / 4 ≤ 1 - β
    · have hll_ge1 : 1 ≤ Real.log (Real.log γ) := by linarith
      have hR_ge : cR / vkF γ ≤ R := by
        unfold vkF
        dsimp [R]
        rw [Real.div_rpow hllγ_pos.le hlogγ_pos.le, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (Real.log (Real.log γ)) ^ ((2 : ℝ) / 3) * (Real.log (Real.log γ)) ^ ((1 : ℝ) / 3) =
            Real.log (Real.log γ) := by
          rw [← Real.rpow_add hllγ_pos]; norm_num
        nlinarith [mul_le_mul_of_nonneg_left hll_ge1 (show 0 ≤ cR * (Real.log γ) ^ ((2 : ℝ) / 3) by positivity)]
      have hc_le : c ≤ cR / 4 := (min_le_right _ _).trans (min_le_right _ _)
      have hdiv : c / vkF γ ≤ R / 4 := by
        calc c / vkF γ ≤ (cR / 4) / vkF γ := div_le_div_of_nonneg_right hc_le hvk_pos.le
          _ = (cR / vkF γ) / 4 := by ring
          _ ≤ R / 4 := div_le_div_of_nonneg_right hR_ge (by norm_num)
      linarith
    -- Case B: `1 - β < R / 4` — apply Landau's lemma at `s₁ = σ + i γ` and `s₂ = σ + 2 i γ` + 3–4–1!
    push_neg at hfar
    set σ : ℝ := 1 + 1 / (2 * D * vkF γ)
    have hσ1 : 1 < σ := by dsimp [σ]; linarith [show 0 < 1 / (2 * D * vkF γ) by positivity]
    have hσ_sub1 : σ - 1 = 1 / (2 * D * vkF γ) := by dsimp [σ]; ring
    have hσ_sub1_le : σ - 1 ≤ R / 8 := by
      rw [hσ_sub1]
      -- `1 / (2 * D * vkF γ) ≤ cR / (8 * (log γ)^(2/3) / (log log γ)^(2/3))`
      -- i.e. `8 / (2 * D * cR) ≤ log log γ`, which holds since `D ≥ 50 * B^(2/3)` and `cR = B^(-2/3)` so `D * cR ≥ 50`!
      have hDcR : 50 ≤ D * cR := by
        have h1 : B ^ ((2 : ℝ) / 3) * B ^ (-(2 : ℝ) / 3) = 1 := by
          rw [← Real.rpow_add hB]; norm_num
        have h2 : D * cR = 70 * (B ^ ((2 : ℝ) / 3) * B ^ (-(2 : ℝ) / 3)) + cR := by dsimp [D, cR]; ring
        rw [h2, h1]; linarith
      have hR_eq : R * vkF γ = cR * Real.log (Real.log γ) := by
        dsimp [R, vkF]
        rw [Real.div_rpow hllγ_pos.le hlogγ_pos.le]
        have h1 : (Real.log (Real.log γ)) ^ ((2 : ℝ) / 3) * (Real.log (Real.log γ)) ^ ((1 : ℝ) / 3) =
            Real.log (Real.log γ) := by
          rw [← Real.rpow_add hllγ_pos]; norm_num
        have h2 : (Real.log γ) ^ ((2 : ℝ) / 3) ≠ 0 := by positivity
        field_simp [h2]; linarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h8le : 8 ≤ 2 * (D * cR) * Real.log (Real.log γ) := by nlinarith
      calc (1 : ℝ) * 8 = 8 := one_mul 8
        _ ≤ 2 * (D * cR) * Real.log (Real.log γ) := h8le
        _ = 2 * D * (cR * Real.log (Real.log γ)) := by ring
        _ = 2 * D * (R * vkF γ) := by rw [← hR_eq]
        _ = R * (2 * D * vkF γ) := by ring
    have hσ2 : σ ≤ 2 := by linarith
    -- Helper: Richert + Möbius bound for `M` on `ball (σ + i u) R` when `γ ≤ u ≤ 2 * γ`
    set M : ℝ := 4 * Real.log (Real.log γ)
    have hM_pos : 0 < M := by positivity
    have hlandau_bound : ∀ u : ℝ, γ ≤ u → u ≤ 2 * γ →
        ∀ z ∈ ball ((σ : ℂ) + (u : ℂ) * Complex.I) R,
          ‖riemannZeta z‖ ≤ ‖riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)‖ * Real.exp M := by
      intro u hu1 hu2 z hz
      set s₀ : ℂ := (σ : ℂ) + (u : ℂ) * Complex.I
      have hdist : ‖z - s₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hz
      have hre_lo : 1 / 2 ≤ z.re := by
        have : |z.re - σ| ≤ R := by
          calc |z.re - σ| = |(z - s₀).re| := by simp [s₀]
            _ ≤ ‖z - s₀‖ := Complex.abs_re_le_norm _
            _ ≤ R := hdist.le
        linarith [(abs_le.mp this).1]
      have hre_hi : z.re ≤ 2 := by
        have : |z.re - σ| ≤ R := by
          calc |z.re - σ| = |(z - s₀).re| := by simp [s₀]
            _ ≤ ‖z - s₀‖ := Complex.abs_re_le_norm _
            _ ≤ R := hdist.le
        linarith [(abs_le.mp this).2]
      have him_lo : 3 ≤ |z.im| := by
        have : |z.im - u| ≤ R := by
          calc |z.im - u| = |(z - s₀).im| := by simp [s₀]
            _ ≤ ‖z - s₀‖ := Complex.abs_im_le_norm _
            _ ≤ R := hdist.le
        have hzim : 3 ≤ z.im := by linarith [(abs_le.mp this).1]
        rwa [abs_of_pos (by linarith)]
      have him_hi : |z.im| ≤ 3 * γ := by
        have : |z.im - u| ≤ R := by
          calc |z.im - u| = |(z - s₀).im| := by simp [s₀]
            _ ≤ ‖z - s₀‖ := Complex.abs_im_le_norm _
            _ ≤ R := hdist.le
        have hzim_pos : 0 < z.im := by linarith [(abs_le.mp this).1]
        rw [abs_of_pos hzim_pos]; linarith [(abs_le.mp this).2]
      have hmax_le : max (1 - z.re) 0 ≤ R := by
        refine max_le ?_ hR_pos.le
        have : |z.re - σ| ≤ R := by
          calc |z.re - σ| = |(z - s₀).re| := by simp [s₀]
            _ ≤ ‖z - s₀‖ := Complex.abs_re_le_norm _
            _ ≤ R := hdist.le
        linarith [(abs_le.mp this).1]
      have hrich_z := hrich z.re z.im hre_lo hre_hi him_lo
      rw [Complex.re_add_im z] at hrich_z
      have hζs₀_inv : ‖riemannZeta s₀‖⁻¹ ≤ 4 * D * Real.log γ := by
        have h1 := inv_norm_riemannZeta_le (s := s₀) (by simp [s₀, hσ1])
        simp only [s₀, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
          Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] at h1
        rw [hσ_sub1, one_div_one_div] at h1
        have hvk_le_log : vkF γ ≤ Real.log γ := by
          unfold vkF
          have hll_le : Real.log (Real.log γ) ≤ Real.log γ := (Real.log_le_sub_one_of_pos hlogγ_pos).trans (by linarith)
          calc (Real.log γ) ^ ((2 : ℝ) / 3) * (Real.log (Real.log γ)) ^ ((1 : ℝ) / 3)
              ≤ (Real.log γ) ^ ((2 : ℝ) / 3) * (Real.log γ) ^ ((1 : ℝ) / 3) := by gcongr
            _ = Real.log γ := by rw [← Real.rpow_add hlogγ_pos]; norm_num
        have h1_le : 1 ≤ 2 * D * Real.log γ := by
          have hD1 : 1 ≤ D := by dsimp [D]; linarith [show 0 < 70 * B ^ ((2 : ℝ) / 3) by positivity]
          have hlog1 : 1 ≤ Real.log γ := by linarith [Real.add_one_le_exp L₀]
          nlinarith
        linarith [mul_le_mul_of_nonneg_left hvk_le_log (by positivity : 0 ≤ 2 * D)]
      have hBR32 : B * R ^ ((3 : ℝ) / 2) = Real.log (Real.log γ) / Real.log γ := by
        dsimp [R, cR]
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hB.le, ← Real.rpow_mul (by positivity)]
        norm_num
        rw [Real.rpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul]
      have hlog3γ : Real.log (3 * γ) ≤ 1.1 * Real.log γ := by
        rw [Real.log_mul (by norm_num) hγ_pos.ne']
        have hlog3 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        have hlogγ_big : 100 ≤ Real.log γ := by linarith [Real.add_one_le_exp L₀]
        linarith
      -- Now compare logarithms of `‖ζ(z)‖ * ‖ζ(s₀)‖⁻¹ ≤ exp M`
      have hprod_le : ‖riemannZeta z‖ * ‖riemannZeta s₀‖⁻¹ ≤ Real.exp M := by
        have h1 : ‖riemannZeta z‖ ≤ A * (3 * γ) ^ (B * R ^ ((3 : ℝ) / 2)) * (Real.log (3 * γ)) ^ ((2 : ℝ) / 3) := by
          calc ‖riemannZeta z‖
              ≤ A * |z.im| ^ (B * (max (1 - z.re) 0) ^ ((3 : ℝ) / 2)) * (Real.log |z.im|) ^ ((2 : ℝ) / 3) := hrich_z
            _ ≤ A * (3 * γ) ^ (B * R ^ ((3 : ℝ) / 2)) * (Real.log (3 * γ)) ^ ((2 : ℝ) / 3) := by
                have hexp_le : B * (max (1 - z.re) 0) ^ ((3 : ℝ) / 2) ≤ B * R ^ ((3 : ℝ) / 2) := by
                  gcongr
                have hbase_ge1 : 1 ≤ |z.im| := by linarith
                have hpow1 : |z.im| ^ (B * (max (1 - z.re) 0) ^ ((3 : ℝ) / 2)) ≤
                    (3 * γ) ^ (B * R ^ ((3 : ℝ) / 2)) :=
                  (Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le).trans
                    (Real.rpow_le_rpow (by linarith) him_hi (by positivity))
                have hlog1 : (Real.log |z.im|) ^ ((2 : ℝ) / 3) ≤ (Real.log (3 * γ)) ^ ((2 : ℝ) / 3) :=
                  Real.rpow_le_rpow (Real.log_nonneg hbase_ge1) (Real.log_le_log (by linarith) him_hi) (by norm_num)
                exact mul_le_mul (mul_le_mul_of_nonneg_left hpow1 hA.le) hlog1
                  (Real.rpow_nonneg (Real.log_nonneg hbase_ge1) _) (by positivity)
        have h2 : (3 * γ) ^ (B * R ^ ((3 : ℝ) / 2)) ≤ Real.exp (1.1 * Real.log (Real.log γ)) := by
          rw [hBR32, Real.rpow_def_of_pos (by positivity)]
          apply Real.exp_le_exp.mpr
          rw [mul_div_assoc', div_le_iff₀ hlogγ_pos]
          nlinarith
        have h3 : (Real.log (3 * γ)) ^ ((2 : ℝ) / 3) ≤ 2 * (Real.log γ) ^ ((2 : ℝ) / 3) := by
          calc (Real.log (3 * γ)) ^ ((2 : ℝ) / 3)
              ≤ (1.1 * Real.log γ) ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog3γ (by norm_num)
            _ = (1.1 : ℝ) ^ ((2 : ℝ) / 3) * (Real.log γ) ^ ((2 : ℝ) / 3) := Real.mul_rpow (by norm_num) hlogγ_pos.le
            _ ≤ 2 * (Real.log γ) ^ ((2 : ℝ) / 3) := by
                gcongr
                calc (1.1 : ℝ) ^ ((2 : ℝ) / 3) ≤ (1.1 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ = 1.1 := Real.rpow_one _
                  _ ≤ 2 := by norm_num
        have h4 : A * (4 * D * Real.log γ) * (2 * (Real.log γ) ^ ((2 : ℝ) / 3)) ≤
            Real.exp (2.9 * Real.log (Real.log γ)) := by
          have hpos_lhs : 0 < A * (4 * D * Real.log γ) * (2 * (Real.log γ) ^ ((2 : ℝ) / 3)) := by positivity
          rw [← Real.exp_log hpos_lhs]
          apply Real.exp_le_exp.mpr
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul hA.ne' (by positivity),
            Real.log_mul (by positivity : (4 * D) ≠ 0) hlogγ_pos.ne',
            Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity),
            Real.log_rpow hlogγ_pos]
          have hlogA : Real.log A ≤ Real.log (max A 1) := Real.log_le_log hA (le_max_left A 1)
          have hlog4D : Real.log (4 * D) + Real.log 2 ≤ Real.log (max (8 * D) 1) := by
            rw [← Real.log_mul (by positivity) (by norm_num)]
            exact Real.log_le_log (by positivity) (by linarith [le_max_left (8 * D) 1])
          linarith
        calc ‖riemannZeta z‖ * ‖riemannZeta s₀‖⁻¹
            ≤ (A * (3 * γ) ^ (B * R ^ ((3 : ℝ) / 2)) * (Real.log (3 * γ)) ^ ((2 : ℝ) / 3)) * (4 * D * Real.log γ) :=
              mul_le_mul h1 hζs₀_inv (inv_nonneg.mpr (norm_nonneg _))
                (mul_nonneg (mul_nonneg hA.le (Real.rpow_nonneg (by positivity) _))
                  (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _))
          _ ≤ (A * (3 * γ) ^ (B * R ^ ((3 : ℝ) / 2)) * (2 * (Real.log γ) ^ ((2 : ℝ) / 3))) * (4 * D * Real.log γ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h3 (mul_nonneg hA.le (Real.rpow_nonneg (by positivity) _)))
                (by positivity)
          _ = (3 * γ) ^ (B * R ^ ((3 : ℝ) / 2)) * (A * (4 * D * Real.log γ) * (2 * (Real.log γ) ^ ((2 : ℝ) / 3))) := by
              ring
          _ ≤ Real.exp (1.1 * Real.log (Real.log γ)) * Real.exp (2.9 * Real.log (Real.log γ)) := by gcongr
          _ = Real.exp M := by rw [← Real.exp_add]; dsimp [M]; congr 1; ring
      have hζs₀_pos : 0 < ‖riemannZeta s₀‖ :=
        norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_le_re (by simp [s₀, hσ1.le]))
      calc ‖riemannZeta z‖ = (‖riemannZeta z‖ * ‖riemannZeta s₀‖⁻¹) * ‖riemannZeta s₀‖ := by
            rw [mul_assoc, inv_mul_cancel₀ hζs₀_pos.ne', mul_one]
        _ ≤ Real.exp M * ‖riemannZeta s₀‖ := mul_le_mul_of_nonneg_right hprod_le hζs₀_pos.le
        _ = ‖riemannZeta s₀‖ * Real.exp M := mul_comm _ _
    -- Apply Landau's lemma at `s₁ = σ + i γ` and `s₂ = σ + 2 i γ`
    set s₁ : ℂ := (σ : ℂ) + (γ : ℂ) * Complex.I
    set s₂ : ℂ := (σ : ℂ) + (2 * γ : ℂ) * Complex.I
    have hdiff_ball : ∀ u : ℝ, γ ≤ u → DifferentiableOn ℂ riemannZeta (ball ((σ : ℂ) + (u : ℂ) * Complex.I) R) := by
      intro u hu z hz
      refine (differentiableAt_riemannZeta ?_).differentiableWithinAt
      intro h1; subst h1
      have hdist : ‖(1 : ℂ) - ((σ : ℂ) + (u : ℂ) * Complex.I)‖ < R := by simpa [mem_ball, dist_eq_norm] using hz
      have him : u ≤ ‖(1 : ℂ) - ((σ : ℂ) + (u : ℂ) * Complex.I)‖ := by
        calc u = |((1 : ℂ) - ((σ : ℂ) + (u : ℂ) * Complex.I)).im| := by simp [abs_of_pos (by linarith : 0 < u)]
          _ ≤ ‖(1 : ℂ) - ((σ : ℂ) + (u : ℂ) * Complex.I)‖ := Complex.abs_im_le_norm _
      linarith
    have hzeros_le_σ : ∀ u : ℝ, ∀ w ∈ closedBall ((σ : ℂ) + (u : ℂ) * Complex.I) ((2 / 3) * R),
        riemannZeta w = 0 → w.re ≤ ((σ : ℂ) + (u : ℂ) * Complex.I).re := by
      intro u w _ hw
      have hw1 : w.re < 1 := by
        by_contra hge; push_neg at hge; exact riemannZeta_ne_zero_of_one_le_re hge hw
      simp; linarith
    have hL1 := (landau_center_logDeriv_bound hR_pos hM_pos (hdiff_ball γ le_rfl)
      (riemannZeta_ne_zero_of_one_le_re (by simp [s₁, hσ1.le]))
      (hlandau_bound γ le_rfl (by linarith)) (hzeros_le_σ γ)).2 ρ
      (by
        have hnorm : ‖ρ - s₁‖ = σ - β := by
          have heq : ρ - s₁ = ((-(σ - β) : ℝ) : ℂ) := by apply Complex.ext <;> simp [s₁, β, γ]
          rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
        simp only [mem_closedBall, dist_eq_norm, hnorm]
        linarith)
      hζ (by simp [s₁, γ]) (by simp [s₁, β]; linarith)
    have hL2 := (landau_center_logDeriv_bound hR_pos hM_pos (hdiff_ball (2 * γ) (by linarith))
      (riemannZeta_ne_zero_of_one_le_re (by simp [s₂, hσ1.le]))
      (hlandau_bound (2 * γ) (by linarith) le_rfl) (hzeros_le_σ (2 * γ))).1
    -- Combine with 3–4–1 inequality and real pole bound
    have h341 := trig_341_zeta_logDeriv hσ1 γ
    have hreal_σ := hreal σ hσ1 hσ2
    -- Note `s₁.re - ρ.re = σ - β`
    have hs1_sub : s₁.re - ρ.re = σ - β := by simp [s₁, β]
    rw [hs1_sub] at hL1
    -- Check `15 * M / R + 3 * C₀ + 4 * (σ - β) / ((3/4)*R)^2 ≤ D * vkF γ`
    have hMR : M / R = 4 * B ^ ((2 : ℝ) / 3) * vkF γ := by
      unfold vkF
      dsimp [M, R, cR]
      rw [Real.div_rpow hllγ_pos.le hlogγ_pos.le]
      have h1 : B ^ (-(2 : ℝ) / 3) = (B ^ ((2 : ℝ) / 3))⁻¹ := by
        rw [neg_div, Real.rpow_neg hB.le]
      have h2 : (Real.log (Real.log γ)) ^ ((2 : ℝ) / 3) * (Real.log (Real.log γ)) ^ ((1 : ℝ) / 3) =
          Real.log (Real.log γ) := by
        rw [← Real.rpow_add hllγ_pos]; norm_num
      rw [h1]
      have ha : B ^ ((2 : ℝ) / 3) ≠ 0 := by positivity
      have hb : (Real.log (Real.log γ)) ^ ((2 : ℝ) / 3) ≠ 0 := by positivity
      have hc : (Real.log γ) ^ ((2 : ℝ) / 3) ≠ 0 := by positivity
      rw [div_eq_iff (by positivity)]
      calc 4 * Real.log (Real.log γ)
          = 4 * ((Real.log (Real.log γ)) ^ ((2 : ℝ) / 3) * (Real.log (Real.log γ)) ^ ((1 : ℝ) / 3)) := by rw [h2]
        _ = 4 * B ^ ((2 : ℝ) / 3) * ((Real.log γ) ^ (2 / 3 : ℝ) * (Real.log (Real.log γ)) ^ (1 / 3 : ℝ)) *
              ((B ^ ((2 : ℝ) / 3))⁻¹ * ((Real.log (Real.log γ)) ^ ((2 : ℝ) / 3) / (Real.log γ) ^ ((2 : ℝ) / 3))) := by
            field_simp [ha, hc]
    have hrem : 15 * M / R + 3 * C₀ + 4 * ((σ - β) / ((3 / 4) * R) ^ 2) ≤ D * vkF γ := by
      have h3C0 : 3 * C₀ ≤ (1 / 2) * vkF γ := by
        have hll_le_vk : Real.log (Real.log γ) ≤ vkF γ := by
          unfold vkF
          have hll_le_log : Real.log (Real.log γ) ≤ Real.log γ :=
            (Real.log_le_sub_one_of_pos hlogγ_pos).trans (by linarith)
          calc Real.log (Real.log γ)
              = (Real.log (Real.log γ)) ^ ((2 : ℝ) / 3) * (Real.log (Real.log γ)) ^ ((1 : ℝ) / 3) := by
                rw [← Real.rpow_add hllγ_pos]; norm_num
            _ ≤ (Real.log γ) ^ ((2 : ℝ) / 3) * (Real.log (Real.log γ)) ^ ((1 : ℝ) / 3) := by gcongr
        linarith
      have h4R : 4 * ((σ - β) / ((3 / 4) * R) ^ 2) ≤ 4 * B ^ ((2 : ℝ) / 3) * vkF γ := by
        have hσβ_le : σ - β ≤ (3 / 8) * R := by linarith
        calc 4 * ((σ - β) / ((3 / 4) * R) ^ 2)
            ≤ 4 * (((3 / 8) * R) / ((3 / 4) * R) ^ 2) := by gcongr
          _ = (8 / 3) / R := by field_simp [hR_pos.ne']; ring
          _ ≤ M / R := by
              have hM_ge : 8 / 3 ≤ M := by dsimp [M]; linarith
              exact div_le_div_of_nonneg_right hM_ge hR_pos.le
          _ = 4 * B ^ ((2 : ℝ) / 3) * vkF γ := hMR
      have h15MR : 15 * M / R = 60 * B ^ ((2 : ℝ) / 3) * vkF γ := by
        rw [mul_div_assoc, hMR]; ring
      have hBpos : 0 ≤ B ^ ((2 : ℝ) / 3) * vkF γ := by positivity
      dsimp [D]; linarith
    -- From 3–4–1: `4 / (σ - β) ≤ 3 / (σ - 1) + D * vkF γ = 7 * D * vkF γ`
    have hσβ_pos : 0 < σ - β := by linarith
    have h4_le : 4 / (σ - β) ≤ 7 * D * vkF γ := by
      have h3 : 3 / (σ - 1) = 6 * D * vkF γ := by rw [hσ_sub1]; field_simp [hD_pos.ne', hvk_pos.ne']; ring
      have hs₁_eq : (σ : ℂ) + (γ : ℂ) * Complex.I = s₁ := rfl
      have hs₂_eq : (σ : ℂ) + (2 * (γ : ℂ)) * Complex.I = s₂ := by simp [s₂]
      have hL2' : (-deriv riemannZeta s₂ / riemannZeta s₂).re ≤ 3 * M / R := by
        simpa [s₂] using hL2
      rw [hs₁_eq, hs₂_eq] at h341
      have h15 : 4 * (3 * M / R) + 3 * M / R = 15 * M / R := by ring
      have h4f : 4 * (1 / (σ - β)) = 4 / (σ - β) := by ring
      have h3f : 3 * (1 / (σ - 1)) = 3 / (σ - 1) := by ring
      have h0 : 0 ≤ 3 * (1 / (σ - 1) + C₀) +
          4 * (3 * M / R - 1 / (σ - β) + (σ - β) / ((3 / 4) * R) ^ 2) + 3 * M / R := by
        linarith [h341, hreal_σ, hL1, hL2']
      linarith [h0, h15, h4f, h3f, hrem, h3]
    have hσβ_ge : 4 / (7 * D * vkF γ) ≤ σ - β := by
      rw [div_le_iff₀ hσβ_pos] at h4_le
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h1β_ge : 1 / (14 * D * vkF γ) ≤ 1 - β := by
      have : 1 - β = (σ - β) - (σ - 1) := by ring
      rw [this, hσ_sub1]
      have hdiff : 4 / (7 * D * vkF γ) - 1 / (2 * D * vkF γ) = 1 / (14 * D * vkF γ) := by
        field_simp [hD_pos.ne', hvk_pos.ne']; ring
      linarith
    have hc_le : c / vkF γ ≤ 1 / (14 * D * vkF γ) := by
      have h1 : c ≤ 1 / (14 * D) := (min_le_right _ _).trans (min_le_left _ _)
      calc c / vkF γ ≤ (1 / (14 * D)) / vkF γ := div_le_div_of_nonneg_right h1 hvk_pos.le
        _ = 1 / (14 * D * vkF γ) := by rw [div_div]
    linarith
  -- Reduce general `3 ≤ |ρ.im|` to `3 ≤ ρ.im` via `riemannZeta_conj`
  intro ρ hζ hre0 hre1 him
  rcases le_or_gt 0 ρ.im with h0 | h0
  · rw [abs_of_nonneg h0] at him ⊢
    exact hpos_im ρ hζ hre0 hre1 him
  · rw [abs_of_neg h0] at him ⊢
    have hζ_conj : riemannZeta (starRingEnd ℂ ρ) = 0 := by rw [riemannZeta_conj, hζ, map_zero]
    have h := hpos_im (starRingEnd ℂ ρ) hζ_conj (by simpa using hre0) (by simpa using hre1) (by simpa using him)
    simpa using h

end Goldbach.ZetaVK
