import Goldbach.Prop181L3Asymptotics

/-!
# Complex-Ray Extension of Proposition 18.1 (`L3z`) and Gamma Strip Bounds

This file extends `norm_L3t_sub_L3meanConcrete_le` from positive real `t > 0` to complex rays
`z = r * exp (I * φ)` (`0 < r`, `|φ| ≤ π / 2 - δ`, `0 < δ ≤ π / 2`), and provides the exact
lower bound on `‖Γ(5/2 + i y)‖` needed for the complex-ray Mellin inversion in Block 3.
-/

namespace Goldbach

open scoped BigOperators
open Filter MeasureTheory

/-- Exact lower bound on `‖Γ(1/2 + i y)‖` from Euler's reflection formula
`Γ(1/2 + i y) Γ(1/2 - i y) = π / cosh(π y)`. -/
lemma norm_Gamma_half_add_I_mul_ge (y : ℝ) :
    Real.sqrt Real.pi * Real.exp (-(Real.pi / 2) * |y|) ≤
      ‖Complex.Gamma ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)‖ := by
  set z : ℂ := (1 / 2 : ℂ) + (y : ℂ) * Complex.I
  have h1sub : (1 : ℂ) - z = starRingEnd ℂ z := by
    apply Complex.ext <;> simp [z]; norm_num
  have hrefl := Complex.Gamma_mul_Gamma_one_sub z
  rw [h1sub, Complex.Gamma_conj] at hrefl
  have hnorm_sq : ‖Complex.Gamma z‖ ^ 2 = ‖Complex.Gamma z * starRingEnd ℂ (Complex.Gamma z)‖ := by
    rw [norm_mul, Complex.norm_conj, sq]
  have hsin : Complex.sin ((Real.pi : ℂ) * z) = (Real.cosh (Real.pi * y) : ℂ) := by
    have hmul : (Real.pi : ℂ) * z = (Real.pi / 2 : ℂ) + ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
      simp only [z]; push_cast; ring
    rw [hmul, Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two,
      one_mul, zero_mul, add_zero, Complex.cos_mul_I, Complex.ofReal_cosh]
  have hcosh_pos : 0 < Real.cosh (Real.pi * y) := Real.cosh_pos _
  have hsq_eq : ‖Complex.Gamma z‖ ^ 2 = Real.pi / Real.cosh (Real.pi * y) := by
    rw [hnorm_sq, hrefl, hsin, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hcosh_pos.le]
  have hcosh_le : Real.cosh (Real.pi * y) ≤ Real.exp (Real.pi * |y|) := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (Real.pi * y) ≤ Real.exp (Real.pi * |y|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self y) Real.pi_pos.le)
    have h2 : Real.exp (-(Real.pi * y)) ≤ Real.exp (Real.pi * |y|) :=
      Real.exp_le_exp.mpr (by
        have := neg_le_abs y
        nlinarith [Real.pi_pos])
    linarith
  have hge_sq : (Real.sqrt Real.pi * Real.exp (-(Real.pi / 2) * |y|)) ^ 2 ≤ ‖Complex.Gamma z‖ ^ 2 := by
    rw [hsq_eq, mul_pow, Real.sq_sqrt Real.pi_pos.le, ← Real.exp_nat_mul,
      show (2 : ℕ) * (-(Real.pi / 2) * |y|) = -(Real.pi * |y|) by push_cast; ring,
      Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left Real.pi_pos.le hcosh_pos hcosh_le
  nlinarith [norm_nonneg (Complex.Gamma z), Real.sqrt_nonneg Real.pi, Real.exp_pos (-(Real.pi / 2) * |y|)]

/-- Exact lower bound on `‖Γ(5/2 + i y)‖` for all `y : ℝ`:
`‖Γ(5/2 + i y)‖ ≥ √π · (1/4 + y²) · e^{-(π/2)|y|}`. -/
lemma norm_Gamma_five_halves_add_I_mul_ge (y : ℝ) :
    Real.sqrt Real.pi * ((1 / 4 : ℝ) + y ^ 2) * Real.exp (-(Real.pi / 2) * |y|) ≤
      ‖Complex.Gamma ((5 / 2 : ℂ) + (y : ℂ) * Complex.I)‖ := by
  have h1 : (5 / 2 : ℂ) + (y : ℂ) * Complex.I = ((3 / 2 : ℂ) + (y : ℂ) * Complex.I) + 1 := by ring
  have h2 : (3 / 2 : ℂ) + (y : ℂ) * Complex.I = ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) + 1 := by ring
  have hG1 : Complex.Gamma (((3 / 2 : ℂ) + (y : ℂ) * Complex.I) + 1) =
      ((3 / 2 : ℂ) + (y : ℂ) * Complex.I) * Complex.Gamma ((3 / 2 : ℂ) + (y : ℂ) * Complex.I) :=
    Complex.Gamma_add_one _ (by intro h; have := congrArg Complex.re h; simp at this)
  have hG2 : Complex.Gamma (((1 / 2 : ℂ) + (y : ℂ) * Complex.I) + 1) =
      ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) * Complex.Gamma ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) :=
    Complex.Gamma_add_one _ (by intro h; have := congrArg Complex.re h; simp at this)
  rw [h1, hG1, show Complex.Gamma ((3 / 2 : ℂ) + (y : ℂ) * Complex.I) =
      ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) * Complex.Gamma ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) by
      rw [h2, hG2], norm_mul, norm_mul]
  have h32 : Real.sqrt ((1 / 4 : ℝ) + y ^ 2) ≤ ‖(3 / 2 : ℂ) + (y : ℂ) * Complex.I‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]
    refine Real.sqrt_le_sqrt ?_
    simp; nlinarith
  have h12 : Real.sqrt ((1 / 4 : ℝ) + y ^ 2) ≤ ‖(1 / 2 : ℂ) + (y : ℂ) * Complex.I‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]
    refine Real.sqrt_le_sqrt ?_
    simp; nlinarith
  have hprod : (1 / 4 : ℝ) + y ^ 2 ≤
      ‖(3 / 2 : ℂ) + (y : ℂ) * Complex.I‖ * ‖(1 / 2 : ℂ) + (y : ℂ) * Complex.I‖ := by
    calc (1 / 4 : ℝ) + y ^ 2
        = Real.sqrt ((1 / 4 : ℝ) + y ^ 2) * Real.sqrt ((1 / 4 : ℝ) + y ^ 2) :=
          (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ ‖(3 / 2 : ℂ) + (y : ℂ) * Complex.I‖ * ‖(1 / 2 : ℂ) + (y : ℂ) * Complex.I‖ :=
          mul_le_mul h32 h12 (Real.sqrt_nonneg _) (norm_nonneg _)
  have hgam := norm_Gamma_half_add_I_mul_ge y
  calc Real.sqrt Real.pi * ((1 / 4 : ℝ) + y ^ 2) * Real.exp (-(Real.pi / 2) * |y|)
      = ((1 / 4 : ℝ) + y ^ 2) * (Real.sqrt Real.pi * Real.exp (-(Real.pi / 2) * |y|)) := by ring
    _ ≤ (‖(3 / 2 : ℂ) + (y : ℂ) * Complex.I‖ * ‖(1 / 2 : ℂ) + (y : ℂ) * Complex.I‖) *
          ‖Complex.Gamma ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)‖ :=
        mul_le_mul hprod hgam (by positivity) (by positivity)
    _ = ‖(3 / 2 : ℂ) + (y : ℂ) * Complex.I‖ *
          (‖(1 / 2 : ℂ) + (y : ℂ) * Complex.I‖ * ‖Complex.Gamma ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)‖) := by ring

/-- Upper bound on `‖Γ(z)‖` in the vertical strip `1/2 ≤ Re z ≤ 7/2` with arbitrary
exponential decay rate `α ∈ (0, π/2)`, via Phragmén-Lindelöf on `w ↦ Γ(w) cos(α w)`. -/
lemma norm_Gamma_strip_ray_le {z : ℂ} (h1 : (1 / 2 : ℝ) ≤ z.re) (h2 : z.re ≤ (7 / 2 : ℝ))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < Real.pi / 2) (hy : 1 ≤ α * |z.im|) :
    ‖Complex.Gamma z‖ ≤
      8000 * Real.sqrt (2 * Real.pi) * (Real.pi / 2 - α) ^ (-3 : ℝ) * Real.exp (-α * |z.im|) := by
  set β : ℝ := Real.pi / 2 - α with hβ_def
  have hβ0 : 0 < β := by linarith
  have hβ2 : β ≤ 2 := by linarith [Real.pi_lt_four]
  let F : ℂ → ℂ := fun w => Complex.Gamma w * Complex.cos ((α : ℂ) * w)
  let C : ℝ := 2000 * Real.sqrt (2 * Real.pi) * β ^ (-3 : ℝ)
  have hC_pos : 0 < C := by positivity
  have hcos_le : ∀ w : ℂ, ‖Complex.cos ((α : ℂ) * w)‖ ≤ Real.exp (α * |w.im|) := by
    intro w
    rw [Complex.cos]
    have h1 : ‖Complex.exp (((α : ℂ) * w) * Complex.I)‖ = Real.exp (-α * w.im) := by
      rw [Complex.norm_exp]; congr 1; simp
    have h2 : ‖Complex.exp (-((α : ℂ) * w) * Complex.I)‖ = Real.exp (α * w.im) := by
      rw [Complex.norm_exp]; congr 1; simp
    have he1 : Real.exp (-α * w.im) ≤ Real.exp (α * |w.im|) :=
      Real.exp_le_exp.mpr (by have := neg_le_abs w.im; nlinarith)
    have he2 : Real.exp (α * w.im) ≤ Real.exp (α * |w.im|) :=
      Real.exp_le_exp.mpr (by have := le_abs_self w.im; nlinarith)
    calc ‖(Complex.exp (((α : ℂ) * w) * Complex.I) + Complex.exp (-((α : ℂ) * w) * Complex.I)) / 2‖
        ≤ (‖Complex.exp (((α : ℂ) * w) * Complex.I)‖ + ‖Complex.exp (-((α : ℂ) * w) * Complex.I)‖) / 2 := by
          rw [norm_div, Complex.norm_ofNat]; exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
      _ ≤ (Real.exp (α * |w.im|) + Real.exp (α * |w.im|)) / 2 := by rw [h1, h2]; linarith
      _ = Real.exp (α * |w.im|) := by ring
  have hdiff_on : DiffContOnCl ℂ F (Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) (7 / 2 : ℝ)) := by
    have hdiff : DifferentiableOn ℂ F {w : ℂ | 0 < w.re} := by
      intro w hw
      have hne : ∀ n : ℕ, w ≠ -(n : ℂ) := by
        intro n h
        have hre := congrArg Complex.re h
        simp at hre
        have : (0 : ℝ) < w.re := hw
        linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ((Complex.differentiableAt_Gamma w hne).mul
        (Complex.differentiableAt_cos.comp w (differentiableAt_id.const_mul _))).differentiableWithinAt
    refine (hdiff.mono ?_).diffContOnCl
    intro w hw
    have hre : w.re ∈ Set.Icc (1 / 2 : ℝ) (7 / 2 : ℝ) := by
      have hcl : closure (Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) (7 / 2 : ℝ)) ⊆
          Complex.re ⁻¹' Set.Icc (1 / 2 : ℝ) (7 / 2 : ℝ) := by
        refine closure_minimal (fun x hx => Set.Ioo_subset_Icc_self hx) ?_
        exact isClosed_Icc.preimage Complex.continuous_re
      exact hcl hw
    change 0 < w.re; linarith [hre.1]
  have hgrowth : ∃ c < Real.pi / ((7 / 2 : ℝ) - (1 / 2 : ℝ)),
      ∃ B : ℝ, F =O[Filter.comap (abs ∘ Complex.im) Filter.atTop ⊓
        Filter.principal (Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) (7 / 2 : ℝ))]
          fun w => Real.exp (B * Real.exp (c * |w.im|)) := by
    refine ⟨(1 : ℝ), ?_, 1, ?_⟩
    · rw [show (7 / 2 : ℝ) - 1 / 2 = 3 by norm_num, lt_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
      linarith [Real.pi_gt_three]
    · rw [Asymptotics.isBigO_iff]
      refine ⟨Real.Gamma (7 / 2 : ℝ) + Real.Gamma (1 / 2 : ℝ), ?_⟩
      filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with w hw
      have hw_re : (1 / 2 : ℝ) < w.re ∧ w.re < (7 / 2 : ℝ) := hw
      have hgam : ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := norm_Gamma_le_real_Gamma w (by linarith)
      have hgam_bd : Real.Gamma w.re ≤ Real.Gamma (7 / 2 : ℝ) + Real.Gamma (1 / 2 : ℝ) := by
        have hconv := Real.convexOn_Gamma
        set θ : ℝ := (w.re - 1 / 2) / 3
        have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
        have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
        have hcomb : (1 - θ) * (1 / 2 : ℝ) + θ * (7 / 2 : ℝ) = w.re := by dsimp [θ]; ring
        have hc := hconv.2 (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioi 0) (by norm_num : (7 / 2 : ℝ) ∈ Set.Ioi 0)
          (by linarith : 0 ≤ 1 - θ) hθ0 (by ring)
        simp only [smul_eq_mul] at hc
        rw [hcomb] at hc
        have hG1 : 0 ≤ Real.Gamma (1 / 2 : ℝ) := (Real.Gamma_pos_of_pos (by norm_num)).le
        have hG7 : 0 ≤ Real.Gamma (7 / 2 : ℝ) := (Real.Gamma_pos_of_pos (by norm_num)).le
        nlinarith
      have hexp_le : Real.exp (α * |w.im|) ≤ Real.exp (1 * Real.exp ((1 : ℝ) * |w.im|)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [one_mul, one_mul]
        have hu : 0 ≤ |w.im| := abs_nonneg _
        have hsum := Real.sum_le_exp_of_nonneg hu 3
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        have hα2 : α ≤ 2 := by linarith [Real.pi_lt_four]
        nlinarith [sq_nonneg (|w.im| - 1), sq_abs w.im]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      calc ‖F w‖ = ‖Complex.Gamma w‖ * ‖Complex.cos ((α : ℂ) * w)‖ := norm_mul _ _
        _ ≤ (Real.Gamma (7 / 2 : ℝ) + Real.Gamma (1 / 2 : ℝ)) * Real.exp (1 * Real.exp ((1 : ℝ) * |w.im|)) :=
            mul_le_mul (le_trans hgam hgam_bd) (le_trans (hcos_le w) hexp_le) (norm_nonneg _)
              (by positivity)
  have hleft : ∀ y : ℝ, ‖F ((1 / 2 : ℝ) + (y : ℂ) * Complex.I)‖ ≤ C := by
    intro y
    have hgam := norm_Gamma_half_add_I_mul_le y
    have hcos := hcos_le ((1 / 2 : ℝ) + (y : ℂ) * Complex.I)
    have him : (((1 / 2 : ℝ) + (y : ℂ) * Complex.I)).im = y := by simp
    rw [him] at hcos
    have hβ_pow : (1 : ℝ) ≤ 8 * β ^ (-3 : ℝ) := by
      have h1 : β ^ (3 : ℝ) ≤ 8 := by
        calc β ^ (3 : ℝ) = β ^ (3 : ℕ) := by norm_cast
          _ ≤ 2 ^ (3 : ℕ) := pow_le_pow_left₀ hβ0.le hβ2 3
          _ = 8 := by norm_num
      have h2 : (0 : ℝ) < β ^ (3 : ℝ) := Real.rpow_pos_of_pos hβ0 _
      rw [Real.rpow_neg hβ0.le, ← div_eq_mul_inv, one_le_div h2]
      exact h1
    calc ‖F ((1 / 2 : ℝ) + (y : ℂ) * Complex.I)‖
        = ‖Complex.Gamma ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)‖ *
            ‖Complex.cos ((α : ℂ) * ((1 / 2 : ℝ) + (y : ℂ) * Complex.I))‖ := by
          dsimp [F]; rw [norm_mul]; congr 2; push_cast; ring
      _ ≤ (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |y|)) * Real.exp (α * |y|) :=
          mul_le_mul hgam hcos (norm_nonneg _) (by positivity)
      _ = Real.sqrt (2 * Real.pi) * Real.exp (-β * |y|) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; rw [hβ_def]; ring
      _ ≤ Real.sqrt (2 * Real.pi) * 1 := by
          exact mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg y])) (Real.sqrt_nonneg _)
      _ ≤ C := by dsimp [C]; nlinarith [Real.sqrt_nonneg (2 * Real.pi)]
  have hright : ∀ y : ℝ, ‖F ((7 / 2 : ℝ) + (y : ℂ) * Complex.I)‖ ≤ C := by
    intro y
    have h72 : (7 / 2 : ℂ) + (y : ℂ) * Complex.I = ((5 / 2 : ℂ) + (y : ℂ) * Complex.I) + 1 := by ring
    have h52 : (5 / 2 : ℂ) + (y : ℂ) * Complex.I = ((3 / 2 : ℂ) + (y : ℂ) * Complex.I) + 1 := by ring
    have h32 : (3 / 2 : ℂ) + (y : ℂ) * Complex.I = ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) + 1 := by ring
    have hG3 := Complex.Gamma_add_one ((5 / 2 : ℂ) + (y : ℂ) * Complex.I)
      (by intro h; have := congrArg Complex.re h; simp at this)
    have hG2 := Complex.Gamma_add_one ((3 / 2 : ℂ) + (y : ℂ) * Complex.I)
      (by intro h; have := congrArg Complex.re h; simp at this)
    have hG1 := Complex.Gamma_add_one ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)
      (by intro h; have := congrArg Complex.re h; simp at this)
    have hgam72 : Complex.Gamma ((7 / 2 : ℂ) + (y : ℂ) * Complex.I) =
        ((5 / 2 : ℂ) + (y : ℂ) * Complex.I) * ((3 / 2 : ℂ) + (y : ℂ) * Complex.I) *
        ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) * Complex.Gamma ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) := by
      rw [h72, hG3, h52, hG2, h32, hG1]; ring
    have hnorm_fac : ∀ a : ℝ, 0 ≤ a → a ≤ 3 → ‖(a : ℂ) + (y : ℂ) * Complex.I‖ ≤ 3 + |y| := by
      intro a ha0 ha3
      calc ‖(a : ℂ) + (y : ℂ) * Complex.I‖
          ≤ ‖(a : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = a + |y| := by rw [Complex.norm_real, Real.norm_of_nonneg ha0, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 3 + |y| := by linarith
    have hgam := norm_Gamma_half_add_I_mul_le y
    have hcos := hcos_le ((7 / 2 : ℝ) + (y : ℂ) * Complex.I)
    have him : (((7 / 2 : ℝ) + (y : ℂ) * Complex.I)).im = y := by simp
    rw [him] at hcos
    have hpoly_exp : (3 + |y|) ^ 3 * Real.exp (-β * |y|) ≤ 2000 * β ^ (-3 : ℝ) := by
      have h1 : (3 + |y|) ^ 3 ≤ 8 * (27 + |y| ^ 3) := by
        have hy0 : 0 ≤ |y| := abs_nonneg y
        nlinarith [sq_nonneg (|y| - 3)]
      have h2 : |y| ^ 3 * Real.exp (-β * |y|) ≤ 6 * β ^ (-3 : ℝ) := by
        have hu : 0 ≤ β * |y| := mul_nonneg hβ0.le (abs_nonneg y)
        have hsum := Real.sum_le_exp_of_nonneg hu 4
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        have h3 : (β * |y|) ^ 3 / 6 ≤ Real.exp (β * |y|) := by linarith [sq_nonneg (β * |y|)]
        have h4 : |y| ^ 3 * Real.exp (-β * |y|) = |y| ^ 3 / Real.exp (β * |y|) := by
          rw [show -β * |y| = -(β * |y|) by ring, Real.exp_neg, div_eq_mul_inv]
        rw [h4, div_le_iff₀ (Real.exp_pos _)]
        have hβ3 : β ^ (3 : ℝ) * β ^ (-3 : ℝ) = 1 := by
          rw [← Real.rpow_add hβ0, add_neg_cancel, Real.rpow_zero]
        have hβ3' : β ^ (3 : ℕ) * β ^ (-3 : ℝ) = 1 := by simpa using hβ3
        have h5 : (β * |y|) ^ 3 * β ^ (-3 : ℝ) = |y| ^ 3 := by
          rw [mul_pow]; calc β ^ 3 * |y| ^ 3 * β ^ (-3 : ℝ) = (β ^ 3 * β ^ (-3 : ℝ)) * |y| ^ 3 := by ring
            _ = |y| ^ 3 := by rw [hβ3', one_mul]
        nlinarith [Real.rpow_pos_of_pos hβ0 (-3 : ℝ)]
      have hβ_pow : (1 : ℝ) ≤ 8 * β ^ (-3 : ℝ) := by
        have h1' : β ^ (3 : ℝ) ≤ 8 := by
          calc β ^ (3 : ℝ) = β ^ (3 : ℕ) := by norm_cast
            _ ≤ 2 ^ (3 : ℕ) := pow_le_pow_left₀ hβ0.le hβ2 3
            _ = 8 := by norm_num
        rw [Real.rpow_neg hβ0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hβ0 _)]
        exact h1'
      have hexp1 : Real.exp (-β * |y|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg y])
      calc (3 + |y|) ^ 3 * Real.exp (-β * |y|)
          ≤ 8 * (27 + |y| ^ 3) * Real.exp (-β * |y|) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 216 * Real.exp (-β * |y|) + 8 * (|y| ^ 3 * Real.exp (-β * |y|)) := by ring
        _ ≤ 216 * 1 + 8 * (6 * β ^ (-3 : ℝ)) := by linarith
        _ ≤ 216 * (8 * β ^ (-3 : ℝ)) + 48 * β ^ (-3 : ℝ) := by linarith
        _ ≤ 2000 * β ^ (-3 : ℝ) := by nlinarith [Real.rpow_pos_of_pos hβ0 (-3 : ℝ)]
    have hfac3 : ‖((5 / 2 : ℂ) + (y : ℂ) * Complex.I) * ((3 / 2 : ℂ) + (y : ℂ) * Complex.I) *
        ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ (3 + |y|) ^ 3 := by
      rw [norm_mul, norm_mul]
      have ha := hnorm_fac (5 / 2) (by norm_num) (by norm_num)
      have hb := hnorm_fac (3 / 2) (by norm_num) (by norm_num)
      have hc := hnorm_fac (1 / 2) (by norm_num) (by norm_num)
      push_cast at ha hb hc
      have h0 : 0 ≤ 3 + |y| := by positivity
      calc ‖(5 / 2 : ℂ) + (y : ℂ) * Complex.I‖ * ‖(3 / 2 : ℂ) + (y : ℂ) * Complex.I‖ *
            ‖(1 / 2 : ℂ) + (y : ℂ) * Complex.I‖
          ≤ (3 + |y|) * (3 + |y|) * (3 + |y|) := by
            exact mul_le_mul (mul_le_mul ha hb (norm_nonneg _) h0) hc (norm_nonneg _) (mul_nonneg h0 h0)
        _ = (3 + |y|) ^ 3 := by ring
    calc ‖F ((7 / 2 : ℝ) + (y : ℂ) * Complex.I)‖
        = ‖Complex.Gamma ((7 / 2 : ℂ) + (y : ℂ) * Complex.I)‖ *
            ‖Complex.cos ((α : ℂ) * ((7 / 2 : ℝ) + (y : ℂ) * Complex.I))‖ := by
          dsimp [F]; rw [norm_mul]; congr 2; push_cast; ring
      _ = ‖((5 / 2 : ℂ) + (y : ℂ) * Complex.I) * ((3 / 2 : ℂ) + (y : ℂ) * Complex.I) *
            ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)‖ *
          ‖Complex.Gamma ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)‖ *
          ‖Complex.cos ((α : ℂ) * ((7 / 2 : ℝ) + (y : ℂ) * Complex.I))‖ := by
          rw [hgam72, norm_mul]
      _ ≤ (3 + |y|) ^ 3 * (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |y|)) *
            Real.exp (α * |y|) := by
          exact mul_le_mul (mul_le_mul hfac3 hgam (norm_nonneg _) (by positivity)) hcos
            (norm_nonneg _) (by positivity)
      _ = Real.sqrt (2 * Real.pi) * ((3 + |y|) ^ 3 * Real.exp (-β * |y|)) := by
          have : Real.exp (-(Real.pi / 2) * |y|) * Real.exp (α * |y|) = Real.exp (-β * |y|) := by
            rw [← Real.exp_add]; congr 1; rw [hβ_def]; ring
          calc (3 + |y|) ^ 3 * (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |y|)) * Real.exp (α * |y|)
              = Real.sqrt (2 * Real.pi) * ((3 + |y|) ^ 3 * (Real.exp (-(Real.pi / 2) * |y|) * Real.exp (α * |y|))) := by ring
            _ = Real.sqrt (2 * Real.pi) * ((3 + |y|) ^ 3 * Real.exp (-β * |y|)) := by rw [this]
      _ ≤ Real.sqrt (2 * Real.pi) * (2000 * β ^ (-3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpoly_exp (Real.sqrt_nonneg _)
      _ = C := by dsimp [C]; ring
  have hF_bd : ‖F z‖ ≤ C :=
    PhragmenLindelof.vertical_strip hdiff_on hgrowth
      (fun w hw => by
        rw [show w = ((1 / 2 : ℝ) : ℂ) + (w.im : ℂ) * Complex.I by apply Complex.ext <;> simp [hw]]
        exact hleft w.im)
      (fun w hw => by
        rw [show w = ((7 / 2 : ℝ) : ℂ) + (w.im : ℂ) * Complex.I by apply Complex.ext <;> simp [hw]]
        exact hright w.im)
      h1 h2
  have hcos_ge : (1 / 4 : ℝ) * Real.exp (α * |z.im|) ≤ ‖Complex.cos ((α : ℂ) * z)‖ := by
    rw [Complex.cos, norm_div, Complex.norm_ofNat]
    have h1' : ‖Complex.exp (((α : ℂ) * z) * Complex.I)‖ = Real.exp (-α * z.im) := by
      rw [Complex.norm_exp]; congr 1; simp
    have h2' : ‖Complex.exp (-(((α : ℂ) * z) * Complex.I))‖ = Real.exp (α * z.im) := by
      rw [Complex.norm_exp]; congr 1; simp
    have hrev : |Real.exp (α * z.im) - Real.exp (-α * z.im)| ≤
        ‖Complex.exp (((α : ℂ) * z) * Complex.I) + Complex.exp (-(((α : ℂ) * z) * Complex.I))‖ := by
      have := abs_norm_sub_norm_le (Complex.exp (-(((α : ℂ) * z) * Complex.I)))
        (-Complex.exp (((α : ℂ) * z) * Complex.I))
      rw [sub_neg_eq_add, add_comm, norm_neg, h1', h2'] at this
      exact this
    have habs : Real.exp (α * |z.im|) - Real.exp (-(α * |z.im|)) ≤
        |Real.exp (α * z.im) - Real.exp (-α * z.im)| := by
      rcases le_or_gt 0 z.im with hz0 | hz0
      · rw [abs_of_nonneg hz0, show -(α * z.im) = -α * z.im by ring]
        exact le_abs_self _
      · rw [abs_of_neg hz0, show α * -z.im = -α * z.im by ring, show -(-α * z.im) = α * z.im by ring]
        rw [abs_sub_comm]; exact le_abs_self _
    have hlow : (1 / 2 : ℝ) * Real.exp (α * |z.im|) ≤ Real.exp (α * |z.im|) - Real.exp (-(α * |z.im|)) := by
      have h2_le : (2 : ℝ) ≤ Real.exp (2 * (α * |z.im|)) := by
        have := Real.add_one_le_exp (2 * (α * |z.im|))
        linarith
      have hprod : Real.exp (-(α * |z.im|)) * Real.exp (2 * (α * |z.im|)) = Real.exp (α * |z.im|) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith [Real.exp_pos (-(α * |z.im|))]
    rw [← neg_mul] at hrev
    linarith
  have hcos_pos : 0 < ‖Complex.cos ((α : ℂ) * z)‖ := lt_of_lt_of_le (by positivity) hcos_ge
  have hF_eq : ‖F z‖ = ‖Complex.Gamma z‖ * ‖Complex.cos ((α : ℂ) * z)‖ := norm_mul _ _
  rw [hF_eq] at hF_bd
  have hdiv : ‖Complex.Gamma z‖ ≤ C / ((1 / 4 : ℝ) * Real.exp (α * |z.im|)) := by
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_left hcos_ge (norm_nonneg _)) hF_bd
  calc ‖Complex.Gamma z‖
      ≤ C / ((1 / 4 : ℝ) * Real.exp (α * |z.im|)) := hdiv
    _ = 8000 * Real.sqrt (2 * Real.pi) * β ^ (-3 : ℝ) * Real.exp (-α * |z.im|) := by
        dsimp [C]; rw [show -α * |z.im| = -(α * |z.im|) by ring, Real.exp_neg]; field_simp; norm_num

/-- Uniform bound on `‖Γ(w) · (r e^{iφ})^{-w}‖` on the entire strip `1/2 ≤ Re w ≤ 7/2`
for any ray `|φ| ≤ π/2 - δ` (`0 < δ ≤ π/4`) and `r > 0`:
`‖Γ(w) · (r e^{iφ})^{-w}‖ ≤ 64000 √(2π) · δ⁻³ · r^{-Re w} · e^{-(δ/2)|Im w|}`. -/
lemma norm_Gamma_mul_ray_cpow_neg_le {r φ δ : ℝ} (hr : 0 < r) (hδ0 : 0 < δ) (hδ1 : δ ≤ Real.pi / 4)
    (hφ : |φ| ≤ Real.pi / 2 - δ) {w : ℂ} (h1 : (1 / 2 : ℝ) ≤ w.re) (h2 : w.re ≤ (7 / 2 : ℝ)) :
    ‖Complex.Gamma w * ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ^ (-w)‖ ≤
      64000 * Real.sqrt (2 * Real.pi) * δ ^ (-3 : ℝ) * r ^ (-w.re) * Real.exp (-(δ / 2) * |w.im|) := by
  have hφ_lt : |φ| < Real.pi / 2 := by linarith
  rw [norm_mul, norm_ray_cpow_neg hr hφ_lt w]
  have hφy : φ * w.im ≤ (Real.pi / 2 - δ) * |w.im| := by
    calc φ * w.im ≤ |φ * w.im| := le_abs_self _
      _ = |φ| * |w.im| := abs_mul _ _
      _ ≤ (Real.pi / 2 - δ) * |w.im| := mul_le_mul_of_nonneg_right hφ (abs_nonneg _)
  set α : ℝ := Real.pi / 2 - δ / 2 with hα_def
  have hα_ge : Real.pi / 4 ≤ α := by linarith
  have hα0 : 0 < α := by linarith [Real.pi_pos]
  have hα1 : α < Real.pi / 2 := by linarith
  by_cases hy : 1 ≤ α * |w.im|
  · have hG := norm_Gamma_strip_ray_le h1 h2 hα0 hα1 hy
    have hβ : Real.pi / 2 - α = δ / 2 := by linarith [hα_def]
    rw [hβ] at hG
    have hpow : (δ / 2) ^ (-3 : ℝ) = 8 * δ ^ (-3 : ℝ) := by
      rw [div_eq_mul_inv, Real.mul_rpow hδ0.le (by norm_num),
        show (2 : ℝ)⁻¹ ^ (-3 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by
          rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv],
        show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]
      ring
    rw [hpow] at hG
    have hexp_comb : Real.exp (-α * |w.im|) * Real.exp (φ * w.im) ≤ Real.exp (-(δ / 2) * |w.im|) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [hα_def, hφy])
    calc ‖Complex.Gamma w‖ * (r ^ (-w.re) * Real.exp (φ * w.im))
        ≤ (8000 * Real.sqrt (2 * Real.pi) * (8 * δ ^ (-3 : ℝ)) * Real.exp (-α * |w.im|)) *
            (r ^ (-w.re) * Real.exp (φ * w.im)) :=
          mul_le_mul_of_nonneg_right hG (by positivity)
      _ = 64000 * Real.sqrt (2 * Real.pi) * δ ^ (-3 : ℝ) * r ^ (-w.re) *
            (Real.exp (-α * |w.im|) * Real.exp (φ * w.im)) := by ring
      _ ≤ 64000 * Real.sqrt (2 * Real.pi) * δ ^ (-3 : ℝ) * r ^ (-w.re) *
            Real.exp (-(δ / 2) * |w.im|) :=
          mul_le_mul_of_nonneg_left hexp_comb (by positivity)
  · push_neg at hy
    have hG_re : ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := norm_Gamma_le_real_Gamma w (by linarith)
    have hG_bd : Real.Gamma w.re ≤ 4 := by
      have hconv := Real.convexOn_Gamma
      set θ : ℝ := (w.re - 1 / 2) / 3
      have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
      have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
      have hcomb : (1 - θ) * (1 / 2 : ℝ) + θ * (7 / 2 : ℝ) = w.re := by dsimp [θ]; ring
      have hc := hconv.2 (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioi 0) (by norm_num : (7 / 2 : ℝ) ∈ Set.Ioi 0)
        (by linarith : 0 ≤ 1 - θ) hθ0 (by ring)
      simp only [smul_eq_mul] at hc
      rw [hcomb] at hc
      have hG12 : Real.Gamma (1 / 2 : ℝ) ≤ 2 := by
        rw [Real.Gamma_one_half_eq]
        have : Real.sqrt Real.pi ≤ Real.sqrt 4 := Real.sqrt_le_sqrt Real.pi_lt_four.le
        rw [show Real.sqrt 4 = 2 by norm_num] at this; exact this
      have hG72 : Real.Gamma (7 / 2 : ℝ) ≤ 4 := by
        have h1' : Real.Gamma (7 / 2 : ℝ) = (5 / 2 : ℝ) * (3 / 2 : ℝ) * (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
          rw [show (7 / 2 : ℝ) = (5 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
            show (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
            show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
          ring
        rw [h1']; nlinarith
      nlinarith
    have hδ_pow : (1 : ℝ) ≤ δ ^ (-3 : ℝ) := by
      have hδ_le1 : δ ≤ 1 := by linarith [Real.pi_lt_four]
      have h1' : δ ^ (3 : ℝ) ≤ 1 := by
        calc δ ^ (3 : ℝ) = δ ^ (3 : ℕ) := by norm_cast
          _ ≤ 1 ^ (3 : ℕ) := pow_le_pow_left₀ hδ0.le hδ_le1 3
          _ = 1 := by norm_num
      rw [Real.rpow_neg hδ0.le, one_le_inv₀ (Real.rpow_pos_of_pos hδ0 _)]
      exact h1'
    have hexp_ratio : Real.exp (φ * w.im) ≤ Real.exp 2 * Real.exp (-(δ / 2) * |w.im|) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1' : (Real.pi / 2 - δ / 2) * |w.im| < 1 := by simpa [hα_def] using hy
      nlinarith [abs_nonneg w.im]
    have hexp2 : Real.exp 2 ≤ 8 := by
      have := Real.exp_one_lt_d9
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [hsq]; nlinarith [Real.exp_pos 1]
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
    calc ‖Complex.Gamma w‖ * (r ^ (-w.re) * Real.exp (φ * w.im))
        ≤ 4 * (r ^ (-w.re) * (8 * Real.exp (-(δ / 2) * |w.im|))) := by
          exact mul_le_mul (le_trans hG_re hG_bd)
            (mul_le_mul_of_nonneg_left (le_trans hexp_ratio (mul_le_mul_of_nonneg_right hexp2 (Real.exp_pos _).le))
              (Real.rpow_nonneg hr.le _))
            (by positivity) (by norm_num)
      _ = 32 * r ^ (-w.re) * Real.exp (-(δ / 2) * |w.im|) := by ring
      _ ≤ 64000 * Real.sqrt (2 * Real.pi) * δ ^ (-3 : ℝ) * r ^ (-w.re) * Real.exp (-(δ / 2) * |w.im|) := by
          have hcoeff : (32 : ℝ) ≤ 64000 * Real.sqrt (2 * Real.pi) * δ ^ (-3 : ℝ) := by
            have : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) * δ ^ (-3 : ℝ) := by nlinarith
            linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hr.le _))
            (Real.exp_pos _).le

/-! ## Complex-argument `L3zInf`, `L3zTail`, and residue at `w = 1` -/

/-- Infinite complex-argument Laplace series `L3zInf N z = ∑'_{n ≥ 1} Λ₃(n) e^{-n z}` (`Re z > 0`). -/
noncomputable def L3zInf (N : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, if 1 ≤ n then (vaughanLambda3 N n : ℂ) * Complex.exp (-(n : ℂ) * z) else 0

/-- Tail `L3zTail N z = L3zInf N z - L3z N z = ∑'_{n > N} Λ₃(n) e^{-n z}`. -/
noncomputable def L3zTail (N : ℕ) (z : ℂ) : ℂ := L3zInf N z - L3z N z

/-- On the positive real axis, `L3zInf N (t : ℂ) = L3tInf N t`. -/
lemma L3zInf_ofReal (N : ℕ) (t : ℝ) : L3zInf N (t : ℂ) = L3tInf N t := by
  unfold L3zInf L3tInf
  refine tsum_congr fun n => ?_
  by_cases hn : 1 ≤ n
  · simp [hn, mul_comm]
  · have hn0 : n = 0 := by omega
    rw [hn0, if_neg (by omega)]
    have h0 : vaughanLambda3 N 0 = 0 := by
      unfold vaughanLambda3
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      exfalso; have hx0 : x = 0 := by omega
      rw [hx0, Nat.cast_zero] at hx; linarith [vaughanU_pos N, hx.2.2]
    simp [h0]

/-- Tail bound for `L3zTail N z` (`Re z > 0`): identical to `norm_L3tTail_le` with `t = z.re`. -/
theorem norm_L3zTail_le (N : ℕ) {z : ℂ} (hz : 0 < z.re) :
    ‖L3zTail N z‖ ≤
      (4 / z.re) ^ 2 * (Real.exp (-z.re / 2)) ^ (N + 1) / (1 - Real.exp (-z.re / 2)) := by
  -- Summability of `n ↦ ‖if 1 ≤ n then Λ₃(n) e^{-n z} else 0‖`
  let f : ℕ → ℂ := fun n => if 1 ≤ n then (vaughanLambda3 N n : ℂ) * Complex.exp (-(n : ℂ) * z) else 0
  let g : ℕ → ℝ := fun n => if 1 ≤ n then (4 / z.re) ^ 2 * (Real.exp (-z.re / 2)) ^ n else 0
  have hr_lt : Real.exp (-z.re / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_nn : 0 ≤ Real.exp (-z.re / 2) := (Real.exp_pos _).le
  have hg_sum : Summable g := by
    refine Summable.of_nonneg_of_le (fun n => by dsimp [g]; split_ifs <;> positivity)
      (fun n => by dsimp [g]; split_ifs; exact le_rfl; positivity)
      ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left ((4 / z.re) ^ 2))
  have hf_le_g : ∀ n : ℕ, ‖f n‖ ≤ g n := by
    intro n
    dsimp [f, g]
    split_ifs with hn
    · rw [norm_mul, Complex.norm_real, Complex.norm_exp]
      have hre : (-(n : ℂ) * z).re = -(n : ℝ) * z.re := by simp
      rw [hre]
      have hlam : ‖vaughanLambda3 N n‖ ≤ (n : ℝ) ^ 2 := by
        -- Use `abs_vaughanLambda3_le_sq` or `vaughanLambda3_le`
        have h1 := abs_vaughanLambda3_le_sq N n
        simpa [Real.norm_eq_abs] using h1
      have h2 : (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) * z.re) ≤ (4 / z.re) ^ 2 * (Real.exp (-z.re / 2)) ^ n := by
        have hu : 0 ≤ (n : ℝ) * (z.re / 4) := by positivity
        have hexp_ge : (n : ℝ) * (z.re / 4) ≤ Real.exp ((n : ℝ) * (z.re / 4)) := by
          linarith [Real.add_one_le_exp ((n : ℝ) * (z.re / 4))]
        have hsq : ((n : ℝ) * (z.re / 4)) ^ 2 ≤ (Real.exp ((n : ℝ) * (z.re / 4))) ^ 2 :=
          pow_le_pow_left₀ hu hexp_ge 2
        have hexp_split : Real.exp (-(n : ℝ) * z.re) =
            (Real.exp ((n : ℝ) * (z.re / 4)))⁻¹ ^ 2 * (Real.exp (-z.re / 2)) ^ n := by
          rw [← Real.exp_nat_mul, inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
          congr 1; push_cast; ring
        rw [hexp_split]
        have hpos : 0 < (Real.exp ((n : ℝ) * (z.re / 4))) ^ 2 := by positivity
        have hinv : (n : ℝ) ^ 2 * (Real.exp ((n : ℝ) * (z.re / 4)))⁻¹ ^ 2 ≤ (4 / z.re) ^ 2 := by
          rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ hpos]
          have hcoeff : (4 / z.re) ^ 2 * ((n : ℝ) * (z.re / 4)) ^ 2 = (n : ℝ) ^ 2 := by
            field_simp
          nlinarith [sq_nonneg (n : ℝ)]
        calc (n : ℝ) ^ 2 * ((Real.exp ((n : ℝ) * (z.re / 4)))⁻¹ ^ 2 * (Real.exp (-z.re / 2)) ^ n)
            = ((n : ℝ) ^ 2 * (Real.exp ((n : ℝ) * (z.re / 4)))⁻¹ ^ 2) * (Real.exp (-z.re / 2)) ^ n := by ring
          _ ≤ (4 / z.re) ^ 2 * (Real.exp (-z.re / 2)) ^ n :=
              mul_le_mul_of_nonneg_right hinv (pow_nonneg hr_nn n)
      exact le_trans (mul_le_mul_of_nonneg_right hlam (Real.exp_pos _).le) h2
    · simp
  have hf_sum : Summable f := Summable.of_norm_bounded hg_sum hf_le_g
  have htail_eq : L3zTail N z = ∑' k : ℕ, f (k + (N + 1)) := by
    unfold L3zTail L3zInf L3z
    have hfin : ∑ n ∈ Finset.range (N + 1), f n =
        ∑ n ∈ Finset.Icc 1 N, (vaughanLambda3 N n : ℂ) * Complex.exp (-(n : ℂ) * z) := by
      have hsub : Finset.Icc 1 N ⊆ Finset.range (N + 1) := by
        intro n hn; simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega
      have h0 : ∑ n ∈ Finset.range (N + 1), f n = ∑ n ∈ Finset.Icc 1 N, f n := by
        symm
        refine Finset.sum_subset hsub fun n hn hnot => ?_
        simp only [Finset.mem_range, Finset.mem_Icc, not_and_or, not_le] at hn hnot
        have hn0 : n = 0 := by omega
        simp [f, hn0]
      rw [h0]
      refine Finset.sum_congr rfl fun n hn => by
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        simp [f, hn1]
    rw [← hfin]
    have hsplit := hf_sum.sum_add_tsum_nat_add (N + 1)
    exact (eq_sub_of_add_eq' hsplit).symm
  rw [htail_eq]
  have hf_shift : Summable (fun k : ℕ => f (k + (N + 1))) :=
    (summable_nat_add_iff (N + 1)).mpr hf_sum
  have hg_shift : Summable (fun k : ℕ => (4 / z.re) ^ 2 * (Real.exp (-z.re / 2)) ^ (k + (N + 1))) := by
    have h1 := (summable_geometric_of_lt_one hr_nn hr_lt).mul_left ((4 / z.re) ^ 2 * (Real.exp (-z.re / 2)) ^ (N + 1))
    refine h1.congr fun k => by rw [pow_add]; ring
  calc ‖∑' k : ℕ, f (k + (N + 1))‖
      ≤ ∑' k : ℕ, ‖f (k + (N + 1))‖ := norm_tsum_le_tsum_norm hf_shift.norm
    _ ≤ ∑' k : ℕ, (4 / z.re) ^ 2 * (Real.exp (-z.re / 2)) ^ (k + (N + 1)) := by
        refine Summable.tsum_le_tsum (fun k => ?_) hf_shift.norm hg_shift
        have h1 := hf_le_g (k + (N + 1))
        have hge : 1 ≤ k + (N + 1) := by omega
        simpa [g, hge] using h1
    _ = (4 / z.re) ^ 2 * (Real.exp (-z.re / 2)) ^ (N + 1) / (1 - Real.exp (-z.re / 2)) := by
        have hfac : (fun k : ℕ => (4 / z.re) ^ 2 * (Real.exp (-z.re / 2)) ^ (k + (N + 1))) =
            fun k => ((4 / z.re) ^ 2 * (Real.exp (-z.re / 2)) ^ (N + 1)) * (Real.exp (-z.re / 2)) ^ k := by
          ext k; rw [pow_add]; ring
        rw [hfac, tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt, ← div_eq_mul_inv]

/-- Complex-argument principal-part cancellation at `w = 1` for `L3mellinIntegrandZ N z`,
derived in 15 lines from `tendsto_L3mellinIntegrand_sub_principal_at_one N 1 one_pos`. -/
lemma tendsto_L3mellinIntegrandZ_sub_principal_at_one (N : ℕ) {z : ℂ} (hz : 0 < z.re) :
    ∃ L : ℂ, Filter.Tendsto
      (fun w : ℂ =>
        L3mellinIntegrandZ N z w -
          ((-(M1U_val N : ℂ) / z) * ((w - 1) ^ 2)⁻¹ +
            L3meanConcreteZ N z * (w - 1)⁻¹))
      (nhdsWithin 1 ({1}ᶜ)) (nhds L) := by
  have hzne : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  obtain ⟨L₁, hL₁⟩ := tendsto_L3mellinIntegrand_sub_principal_at_one N 1 one_pos
  -- Taylor expansion of `g w = z ^ (-w)` at `w = 1`:
  -- `g 1 = z⁻¹`, `g' 1 = -log z * z⁻¹`, `g'' 1 = (log z)² * z⁻¹`.
  let g : ℂ → ℂ := fun w => z ^ (-w)
  have hg_ana : AnalyticAt ℂ g 1 := by
    have hdiff : DifferentiableOn ℂ g Set.univ := fun w _ =>
      ((differentiableAt_const z).cpow (differentiableAt_id.neg) (Or.inl hz)).differentiableWithinAt
    exact hdiff.analyticAt Filter.univ_mem
  have hg1 : g 1 = z⁻¹ := by simp [g, Complex.cpow_neg_one]
  have hg'1 : deriv g 1 = -Complex.log z * z⁻¹ := by
    have h1 : HasDerivAt g (z ^ (-(1 : ℂ)) * (-Complex.log z)) 1 := by
      have hcpow := (hasDerivAt_id (1 : ℂ)).neg
      have h2 : HasDerivAt (fun w : ℂ => Complex.exp (Complex.log z * (-w)))
          (Complex.exp (Complex.log z * (-(1 : ℂ))) * (Complex.log z * (-1))) 1 :=
        (hcpow.const_mul (Complex.log z)).cexp
      have heq : g = fun w : ℂ => Complex.exp (Complex.log z * (-w)) := by
        ext w; simp [g, Complex.cpow_def_of_ne_zero hzne]
      rw [heq]
      convert h2 using 1
      rw [Complex.cpow_def_of_ne_zero hzne]; ring
    rw [h1.deriv, Complex.cpow_neg_one]; ring
  -- Define `q1 w = (g w - g 1) / (w - 1)` → `deriv g 1`,
  -- and `q2 w = (g w - g 1 - deriv g 1 * (w - 1)) / (w - 1)^2` → `(1/2) * deriv (deriv g) 1`.
  have hq1 : Filter.Tendsto (fun w : ℂ => (g w - z⁻¹) * (w - 1)⁻¹) (nhdsWithin 1 ({1}ᶜ))
      (nhds (-Complex.log z * z⁻¹)) := by
    have hd := hg_ana.differentiableAt.hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope, hg'1] at hd
    exact hd.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun w _ => by
      rw [slope_def_field, hg1, div_eq_mul_inv])
  have hq2 : ∃ L₂ : ℂ, Filter.Tendsto
      (fun w : ℂ => (g w - z⁻¹ - (-Complex.log z * z⁻¹) * (w - 1)) * ((w - 1) ^ 2)⁻¹)
      (nhdsWithin 1 ({1}ᶜ)) (nhds L₂) := by
    have hg_diff : DifferentiableOn ℂ g Set.univ := fun w _ =>
      ((differentiableAt_const z).cpow (differentiableAt_id.neg) (Or.inl hz)).differentiableWithinAt
    have hds1 : DifferentiableOn ℂ (dslope g 1) Set.univ :=
      (Complex.differentiableOn_dslope Filter.univ_mem).mpr hg_diff
    have hds2 : DifferentiableOn ℂ (dslope (dslope g 1) 1) Set.univ :=
      (Complex.differentiableOn_dslope Filter.univ_mem).mpr hds1
    refine ⟨dslope (dslope g 1) 1 1, ?_⟩
    refine ((hds2.differentiableAt Filter.univ_mem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun w hw => ?_)
    have hw1 : w ≠ 1 := Set.mem_compl_singleton_iff.mp hw
    have hwsub : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
    rw [dslope_of_ne _ hw1, slope_def_field, dslope_of_ne _ hw1, slope_def_field,
      dslope_same, hg1, hg'1]
    field_simp [hwsub]
  obtain ⟨L₂, hL₂⟩ := hq2
  -- Combine `hL₁`, `hq1`, `hL₂`:
  -- `L3mellinIntegrand N 1 w = -(M1U_val N) * (w - 1)⁻² + c0N N * (w - 1)⁻¹ + h(w)`
  -- where `h(w) → L₁`.
  have hL3_1 : L3meanConcrete N 1 = (c0N N : ℂ) := by
    unfold L3meanConcrete
    simp [Complex.log_one]
  refine ⟨L₁ * z⁻¹ + (c0N N : ℂ) * (-Complex.log z * z⁻¹) + (-(M1U_val N : ℂ)) * L₂, ?_⟩
  have hcomb : Filter.Tendsto
      (fun w : ℂ =>
        (L3mellinIntegrand N 1 w -
          ((-(M1U_val N : ℂ) / (1 : ℂ)) * ((w - 1) ^ 2)⁻¹ + L3meanConcrete N 1 * (w - 1)⁻¹)) * g w
        + (c0N N : ℂ) * ((g w - z⁻¹) * (w - 1)⁻¹)
        + (-(M1U_val N : ℂ)) * ((g w - z⁻¹ - (-Complex.log z * z⁻¹) * (w - 1)) * ((w - 1) ^ 2)⁻¹))
      (nhdsWithin 1 ({1}ᶜ))
      (nhds (L₁ * z⁻¹ + (c0N N : ℂ) * (-Complex.log z * z⁻¹) + (-(M1U_val N : ℂ)) * L₂)) := by
    have hg_tend : Filter.Tendsto g (nhdsWithin 1 ({1}ᶜ)) (nhds z⁻¹) := by
      rw [← hg1]; exact hg_ana.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact ((hL₁.mul hg_tend).add (hq1.const_mul (c0N N : ℂ))).add (hL₂.const_mul (-(M1U_val N : ℂ)))
  refine hcomb.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun w hw => ?_)
  have hw1 : w ≠ 1 := Set.mem_compl_singleton_iff.mp hw
  have hwsub : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
  have hmul_eq : L3mellinIntegrand N 1 w * g w = L3mellinIntegrandZ N z w := by
    unfold L3mellinIntegrand L3mellinIntegrandZ
    simp [g, Complex.one_cpow]
  rw [hL3_1]
  unfold L3meanConcreteZ
  rw [← hmul_eq]
  field_simp [hwsub, hzne]
  ring

/-- Complex-argument rectangle residue for `L3mellinIntegrandZ N z` on `[a, 7/2] × [-T, T]`:
`rectBoundary (L3mellinIntegrandZ N z) a (7/2) T = (2πi) · L3meanConcreteZ N z`. -/
theorem rectBoundary_L3mellinIntegrandZ_eq (N : ℕ) {z : ℂ} (hz : 0 < z.re)
    {a T : ℝ} (ha_half : (1 / 2 : ℝ) ≤ a) (ha1 : a < 1) (hT : 1 ≤ T)
    (hζ_ne : ∀ w : ℂ, a ≤ w.re → w.re ≤ (7 / 2 : ℝ) → |w.im| ≤ T → w ≠ 1 → riemannZeta w ≠ 0) :
    rectBoundary (L3mellinIntegrandZ N z) a (7 / 2 : ℝ) T =
      (2 * Real.pi * Complex.I) * L3meanConcreteZ N z := by
  obtain ⟨L, hL⟩ := tendsto_L3mellinIntegrandZ_sub_principal_at_one N hz
  set c1 : ℂ := -(M1U_val N : ℂ) / z
  set c2 : ℂ := L3meanConcreteZ N z
  let P1 : ℂ → ℂ := fun w => c1 * ((w - 1) ^ 2)⁻¹
  let P2 : ℂ → ℂ := fun w => c2 * (w - 1)⁻¹
  let P : ℂ → ℂ := fun w => P1 w + P2 w
  let g : ℂ → ℂ := fun w => if w = 1 then L else L3mellinIntegrandZ N z w - P w
  have hP1_cont : ∀ {s : Set ℂ}, (1 : ℂ) ∉ s → ContinuousOn P1 s := by
    intro s hs w hw
    have hne : w - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hs (h ▸ hw))
    exact (continuousAt_const.mul (((continuousAt_id.sub continuousAt_const).pow 2).inv₀ (pow_ne_zero 2 hne))).continuousWithinAt
  have hP2_cont : ∀ {s : Set ℂ}, (1 : ℂ) ∉ s → ContinuousOn P2 s := by
    intro s hs w hw
    have hne : w - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hs (h ▸ hw))
    exact (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀ hne)).continuousWithinAt
  have hP_rect : rectBoundary P a (7 / 2 : ℝ) T = (2 * Real.pi * Complex.I) * c2 := by
    have h1 : rectBoundary (fun w : ℂ => ((w - 1) ^ 2)⁻¹) a (7 / 2 : ℝ) T = 0 := by
      have h := rectBoundary_inv_sub_sq_eq_zero (1 : ℂ) (a := a) (b := (7 / 2 : ℝ)) (T := T)
        (by simp [ha1]) (by simp; norm_num) (by simp; linarith) (by simp; linarith)
      simpa [one_div] using h
    have h2 : rectBoundary (fun w : ℂ => (w - 1)⁻¹) a (7 / 2 : ℝ) T = 2 * Real.pi * Complex.I := by
      have h := rectBoundary_inv_sub_real_eq_two_pi_I (1 : ℝ) (a := a) (b := (7 / 2 : ℝ)) (T := T)
        ha1 (by norm_num) (by linarith)
      simpa [one_div] using h
    have hadd := rectBoundary_add P1 P2 a (7 / 2 : ℝ) T
      ((hP1_cont (s := {w | w.im = -T}) (by simp; linarith)).comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn (fun x _ => by simp)).intervalIntegrable
      ((hP1_cont (s := {w | w.im = T}) (by simp; linarith)).comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn (fun x _ => by simp)).intervalIntegrable
      ((hP1_cont (s := {w | w.re = 7 / 2}) (by simp; norm_num)).comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn (fun y _ => by simp)).intervalIntegrable
      ((hP1_cont (s := {w | w.re = a}) (by simp; linarith)).comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn (fun y _ => by simp)).intervalIntegrable
      ((hP2_cont (s := {w | w.im = -T}) (by simp; linarith)).comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn (fun x _ => by simp)).intervalIntegrable
      ((hP2_cont (s := {w | w.im = T}) (by simp; linarith)).comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn (fun x _ => by simp)).intervalIntegrable
      ((hP2_cont (s := {w | w.re = 7 / 2}) (by simp; norm_num)).comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn (fun y _ => by simp)).intervalIntegrable
      ((hP2_cont (s := {w | w.re = a}) (by simp; linarith)).comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn (fun y _ => by simp)).intervalIntegrable
    have hcmul : ∀ (c : ℂ) (f : ℂ → ℂ),
        rectBoundary (fun w => c * f w) a (7 / 2 : ℝ) T = c * rectBoundary f a (7 / 2 : ℝ) T := by
      intro c f; unfold rectBoundary
      simp only [intervalIntegral.integral_const_mul]; ring
    rw [show P = P1 + P2 from rfl, hadd, hcmul c1 _, hcmul c2 _, h1, h2]
    ring
  -- `g` is differentiable off `{1}` and continuous on `[a, 7/2] × [-T, T]`
  have hg_diff : ∀ w : ℂ, a ≤ w.re → w.re ≤ (7 / 2 : ℝ) → |w.im| ≤ T → w ≠ 1 →
      DifferentiableAt ℂ g w := by
    intro w hre1 hre2 him hw1
    have hζ : riemannZeta w ≠ 0 := hζ_ne w hre1 hre2 him hw1
    have hL3_diff : DifferentiableAt ℂ (L3mellinIntegrandZ N z) w := by
      have hΓ : DifferentiableAt ℂ Complex.Gamma w :=
        Complex.differentiableAt_Gamma w fun n h => by
          have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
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
      have hmero : DifferentiableAt ℂ (L3meromorphic N) w := by
        unfold L3meromorphic
        exact ((((differentiableAt_const 1).div hζ_diff hζ).sub hM).mul
          (((hζ'_diff.div hζ_diff hζ).neg).sub hLV)).mul hζ_diff
      have hz_diff : DifferentiableAt ℂ (fun ξ : ℂ => z ^ (-ξ)) w :=
        DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl (fun h => by rw [h] at hz; simp at hz))
      exact (hΓ.mul hmero).mul hz_diff
    have hP_diff : DifferentiableAt ℂ P w := by
      have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
      have h1 : DifferentiableAt ℂ P1 w :=
        (differentiableAt_const c1).mul (((differentiableAt_id.sub (differentiableAt_const 1)).pow 2).inv (pow_ne_zero 2 hw1'))
      have h2 : DifferentiableAt ℂ P2 w :=
        (differentiableAt_const c2).mul ((differentiableAt_id.sub (differentiableAt_const 1)).inv hw1')
      exact h1.add h2
    have hev : g =ᶠ[nhds w] fun ξ => L3mellinIntegrandZ N z ξ - P ξ := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hw1] with ξ hξ
      dsimp only [g]; rw [if_neg (Set.mem_compl_singleton_iff.mp hξ)]
    exact (hL3_diff.sub hP_diff).congr_of_eventuallyEq hev
  have hg_cont : ContinuousOn g (Set.Icc a (7 / 2 : ℝ) ×ℂ Set.Icc (-T) T) := by
    intro w hw
    rw [Complex.mem_reProdIm] at hw
    by_cases hw1 : w = 1
    · subst hw1
      have htend : Filter.Tendsto g (nhdsWithin 1 ({1}ᶜ)) (nhds (g 1)) := by
        have heq : Set.EqOn g (fun ξ => L3mellinIntegrandZ N z ξ - P ξ) ({1}ᶜ) := by
          intro ξ hξ; simp [g, Set.mem_compl_singleton_iff.mp hξ]
        have h1 : Filter.Tendsto (fun ξ => L3mellinIntegrandZ N z ξ - P ξ) (nhdsWithin 1 ({1}ᶜ)) (nhds (g 1)) := by
          simpa [g, P, P1, P2, c1, c2] using hL
        exact h1.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin heq.symm)
      exact (continuousWithinAt_compl_self.mp htend).continuousWithinAt
    · exact (hg_diff w hw.1.1 hw.1.2 (abs_le.mpr hw.2) hw1).continuousAt.continuousWithinAt
  have hg_rect : rectBoundary g a (7 / 2 : ℝ) T = 0 := by
    refine rectBoundary_eq_zero_off_countable g a (7 / 2 : ℝ) T {1} (Set.countable_singleton 1) ?_ ?_
    · refine hg_cont.mono fun w hw => ?_
      rw [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hw
      exact ⟨hw.1, hw.2⟩
    · intro w hw
      have hne : w ≠ 1 := hw.2
      have hmem := hw.1
      rw [Complex.mem_reProdIm, min_eq_left (by linarith : a ≤ 7 / 2), max_eq_right (by linarith : a ≤ 7 / 2),
        min_eq_left (by linarith : -T ≤ T), max_eq_right (by linarith : -T ≤ T)] at hmem
      exact hg_diff w hmem.1.1.le hmem.1.2.le (abs_le.mpr ⟨hmem.2.1.le, hmem.2.2.le⟩) hne
  have hP_cont : ∀ {s : Set ℂ}, (1 : ℂ) ∉ s → ContinuousOn P s := fun hs =>
    (hP1_cont hs).add (hP2_cont hs)
  have hg_cont' : ContinuousOn g (Set.uIcc a (7 / 2 : ℝ) ×ℂ Set.uIcc (-T) T) := by
    refine hg_cont.mono fun w hw => ?_
    rw [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hw
    exact ⟨hw.1, hw.2⟩
  have hadd_gP := rectBoundary_add g P a (7 / 2 : ℝ) T
    (hg_cont'.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun x hx => by rw [Complex.mem_reProdIm]; exact ⟨by simpa using hx, by simp [Set.left_mem_uIcc]⟩)).intervalIntegrable
    (hg_cont'.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun x hx => by rw [Complex.mem_reProdIm]; exact ⟨by simpa using hx, by simp [Set.right_mem_uIcc]⟩)).intervalIntegrable
    (hg_cont'.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      (fun y hy => by rw [Complex.mem_reProdIm]; exact ⟨by simp [Set.right_mem_uIcc], by simpa using hy⟩)).intervalIntegrable
    (hg_cont'.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      (fun y hy => by rw [Complex.mem_reProdIm]; exact ⟨by simp [Set.left_mem_uIcc], by simpa using hy⟩)).intervalIntegrable
    ((hP_cont (s := {w | w.im = -T}) (by simp; linarith)).comp
      (Complex.continuous_ofReal.add continuous_const).continuousOn (fun x _ => by simp)).intervalIntegrable
    ((hP_cont (s := {w | w.im = T}) (by simp; linarith)).comp
      (Complex.continuous_ofReal.add continuous_const).continuousOn (fun x _ => by simp)).intervalIntegrable
    ((hP_cont (s := {w | w.re = 7 / 2}) (by simp; norm_num)).comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn (fun y _ => by simp)).intervalIntegrable
    ((hP_cont (s := {w | w.re = a}) (by simp; linarith)).comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn (fun y _ => by simp)).intervalIntegrable
  have hcongr : rectBoundary (L3mellinIntegrandZ N z) a (7 / 2 : ℝ) T =
      rectBoundary (fun w => g w + P w) a (7 / 2 : ℝ) T := by
    refine rectBoundary_congr (L3mellinIntegrandZ N z) (fun w => g w + P w) a (7 / 2 : ℝ) T ?_ ?_ ?_ ?_
    · intro x _; have hne : (x : ℂ) + -(T : ℂ) * Complex.I ≠ 1 := by
        intro h; have := congrArg Complex.im h; simp at this; linarith
      dsimp only [g]; rw [if_neg hne]; ring
    · intro x _; have hne : (x : ℂ) + (T : ℂ) * Complex.I ≠ 1 := by
        intro h; have := congrArg Complex.im h; simp at this; linarith
      dsimp only [g]; rw [if_neg hne]; ring
    · intro y _; have hne : ((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp at this; norm_num at this
      dsimp only [g]; rw [if_neg hne]; ring
    · intro y _; have hne : (a : ℂ) + (y : ℂ) * Complex.I ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      dsimp only [g]; rw [if_neg hne]; ring
  rw [hcongr, show (fun w => g w + P w) = g + P from rfl, hadd_gP, hg_rect, zero_add, hP_rect]

end Goldbach
