import Goldbach.Prop181L3Asymptotics

/-!
# Proposition 18.2 (`t`-asymptotics of `E1t`), `N`-dependent setup and Mellin bridge

This module sets up the `N`-dependent version of paper Proposition 18.2:
```
  E1t N t = E1momentPartial N J t + E1mean N t + E1strictRemN N J t
```
for `t ∈ [1/N, 1]`, where:
* `E1momentPartial N J t = ∑_{j=0}^J (-t)^j / j! * E1(-j)` (from `PerronProductDecomposition`);
* `E1mean N t = 1 / (t * log(1/t)) - 1 / (L * t) + c₃` (from `PerronProductDecomposition`);
* `E1strictRemN N J t = E1tailPartial N J t` (no `ζ`-zero terms in `E1t`).

Proved here (no new axioms):
* `E1t_eq_decomp`: algebraic decomposition of `E1t`;
* `segmentMellin_E1poleTerm`: exact Mellin transform of `-1 / (L * t)` on `[1/N, 1]`;
* `segmentMellin_E1constTerm`: exact Mellin transform of `c₃` on `[1/N, 1]`;
* `segmentMellin_E1momentPartial`: exact Mellin transform of `E1momentPartial N J` on `[1/N, 1]`;
* `prop181_182_rem_mul_bound`: combining `prop181N_bound` and `prop182N_bound` gives the
  remainder × remainder (`t^{-2 + 2δ}`) bound entering Class 1 of Proposition 18.4b.

Named analytic input (Prop, **not** an axiom):
* `prop182N_bound`: the strict remainder bound `O(t^{-1 + δ(1/t)} L^{O(1)})` on `t ∈ [1/N, 1]`,
  which requires the Hankel cut inversion and contour shift for `E1t`.
-/

open scoped BigOperators
open Complex Filter MeasureTheory

noncomputable section

namespace Goldbach

open TypeIReduction

/-- The strict remainder of Proposition 18.2 in the `N`-dependent model
(same as `E1tailPartial N J t`, since `E1t` has no `ζ`-zero terms). -/
def E1strictRemN (N J : ℕ) (t : ℝ) : ℂ :=
  E1tailPartial N J t

lemma E1t_eq_decomp (N J : ℕ) (t : ℝ) :
    E1t N t = E1momentPartial N J t + E1mean N t + E1strictRemN N J t := by
  unfold E1strictRemN E1tailPartial E1mainPartial
  ring

/-- Exact segment Mellin transform of the `s = 1` pole term `t ↦ -1 / (L * t)` on `[1/N, 1]`. -/
theorem segmentMellin_E1poleTerm (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : s ≠ 1) :
    segmentMellin N (fun t : ℝ => -(1 / ((logN N : ℂ) * (t : ℂ)))) s
      = -(1 / (logN N : ℂ)) * ((1 - (N : ℂ) ^ (1 - s)) / (s - 1)) := by
  have hcongr : Set.EqOn
      (fun t : ℝ => mellinWeight s t * -(1 / ((logN N : ℂ) * (t : ℂ))))
      (fun t : ℝ => -(1 / (logN N : ℂ)) * (mellinWeight s t * ((t : ℝ) : ℂ) ^ (-(1 : ℂ))))
      (Set.uIcc (1 / (N : ℝ)) 1) := by
    intro t ht
    have htpos : 0 < t := segmentMemPos hN ht
    have htne : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt htpos)
    dsimp only
    rw [Complex.cpow_neg_one]
    field_simp [htne]
  unfold segmentMellin
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have h1 := segmentMellin_cpow_neg_complex N hN (1 : ℂ) hs
  unfold segmentMellin at h1
  rw [h1]

/-- Exact segment Mellin transform of the constant term `t ↦ c₃` on `[1/N, 1]`. -/
theorem segmentMellin_E1constTerm (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : s ≠ 0) :
    segmentMellin N (fun _ : ℝ => (constC3 : ℂ)) s
      = (constC3 : ℂ) * ((1 - (N : ℂ) ^ (-s)) / s) := by
  have hcongr : Set.EqOn
      (fun t : ℝ => mellinWeight s t * (constC3 : ℂ))
      (fun t : ℝ => (constC3 : ℂ) * (mellinWeight s t * ((t : ℝ) : ℂ) ^ (-(0 : ℂ))))
      (Set.uIcc (1 / (N : ℝ)) 1) := by
    intro t _
    dsimp only
    simp [mul_comm]
  unfold segmentMellin
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have h0 := segmentMellin_cpow_neg_complex N hN (0 : ℂ) hs
  unfold segmentMellin at h0
  rw [h0]
  simp

/-- Each moment term `t ↦ t^{s-1} * ((-t)^j / j! * E1(-j))` is interval-integrable on `[1/N, 1]`. -/
lemma intervalIntegrable_mellinWeight_E1momentTerm (N j : ℕ) (hN : 1 ≤ N) (s : ℂ) :
    IntervalIntegrable
      (fun t : ℝ => mellinWeight s t *
        ((-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ)))
      volume (1 / (N : ℝ)) (1 : ℝ) := by
  have h1 : IntervalIntegrable
      (fun t : ℝ =>
        ((-1 : ℂ) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ)) *
          (mellinWeight s t * ((t : ℝ) : ℂ) ^ (j : ℂ)))
      volume (1 / (N : ℝ)) (1 : ℝ) :=
    (intervalIntegrable_mellinWeightCpow N hN s (j : ℂ)).const_mul _
  refine h1.congr ?_
  intro t _
  have hpow : (-(t : ℂ)) ^ j = (-1 : ℂ) ^ j * ((t : ℝ) : ℂ) ^ (j : ℂ) := by
    rw [neg_eq_neg_one_mul, mul_pow, Complex.cpow_natCast]
  dsimp only
  rw [hpow]
  ring

/-- Exact segment Mellin transform of `E1momentPartial N J` on `[1/N, 1]`. -/
theorem segmentMellin_E1momentPartial (N J : ℕ) (hN : 1 ≤ N) {s : ℂ}
    (hs : ∀ j ∈ Finset.range (J + 1), s + (j : ℂ) ≠ 0) :
    segmentMellin N (E1momentPartial N J) s
      = ∑ j ∈ Finset.range (J + 1),
          ((-1 : ℂ) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ)) *
            ((1 - (N : ℂ) ^ (-(s + (j : ℂ)))) / (s + (j : ℂ))) := by
  unfold segmentMellin
  have hcongr : Set.EqOn
      (fun t : ℝ => mellinWeight s t * E1momentPartial N J t)
      (fun t : ℝ => ∑ j ∈ Finset.range (J + 1),
        mellinWeight s t * ((-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ)))
      (Set.uIcc (1 / (N : ℝ)) 1) := by
    intro t _
    dsimp only [E1momentPartial]
    rw [Finset.mul_sum]
  rw [intervalIntegral.integral_congr hcongr]
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    intervalIntegrable_mellinWeight_E1momentTerm N j hN s)]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hne : s ≠ -((j : ℂ)) := by
    intro h
    apply hs j hj
    linear_combination h
  have hpull :
      ∫ t in (1 / (N : ℝ))..(1 : ℝ),
        mellinWeight s t * ((-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ))
      = ((-1 : ℂ) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ)) *
          segmentMellin N (fun t : ℝ => ((t : ℝ) : ℂ) ^ (-(-((j : ℂ))))) s := by
    unfold segmentMellin
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr ?_
    intro t _
    have hpow : (-(t : ℂ)) ^ j = (-1 : ℂ) ^ j * ((t : ℝ) : ℂ) ^ (-(-((j : ℂ)))) := by
      rw [neg_neg, neg_eq_neg_one_mul, mul_pow, Complex.cpow_natCast]
    dsimp only
    rw [hpow]
    ring
  rw [hpull, segmentMellin_cpow_neg_complex N hN (-((j : ℂ))) hne]
  have h1 : -((j : ℂ)) - s = -(s + (j : ℂ)) := by ring
  have h2 : s - -((j : ℂ)) = s + (j : ℂ) := by ring
  rw [h1, h2]

/-- **Named analytic input (Proposition 18.2 strict remainder bound, `N`-dependent).**
Not proved: requires the Hankel cut inversion and contour shift for `E1t`. -/
def prop182N_bound (c : ℝ) (J : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, 1 / (N : ℝ) ≤ t → t ≤ 1 →
    ‖E1strictRemN N J t‖ ≤
      C * (logN N) ^ C * t ^ ((-1 : ℝ) + vkDelta c (1 / t))

/-- Combining `prop181N_bound` and `prop182N_bound` yields the `t^{-2 + 2δ}` bound on the
remainder × remainder product `E1strictRemN * L3strictRemN` (Class 1 of Proposition 18.4b). -/
theorem prop181_182_rem_mul_bound (c : ℝ) (J : ℕ)
    (h1 : prop181N_bound c J) (h2 : prop182N_bound c J) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, 1 / (N : ℝ) ≤ t → t ≤ 1 →
      ‖E1strictRemN N J t * L3strictRemN N J t‖ ≤
        C * (Real.log (1 / t) + 1) ^ C * (logN N) ^ C * t ^ ((-2 : ℝ) + 2 * vkDelta c (1 / t)) := by
  obtain ⟨C1, hC1, hf1⟩ := h1
  obtain ⟨C2, hC2, hf2⟩ := h2
  refine ⟨max (C1 * C2) (max C1 C2), lt_of_lt_of_le (mul_pos hC1 hC2) (le_max_left _ _), ?_⟩
  filter_upwards [hf1, hf2, Filter.eventually_ge_atTop 3] with N hN1 hN2 hN3
  intro t ht1 ht2
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 3) hN3)
  have htpos : 0 < t := lt_of_lt_of_le (one_div_pos.mpr hNpos) ht1
  have hlog1t_nonneg : 0 ≤ Real.log (1 / t) :=
    Real.log_nonneg ((one_le_div htpos).mpr ht2)
  have hlog1t1 : 1 ≤ Real.log (1 / t) + 1 := by linarith
  have hlogN1 : 1 ≤ logN N := by
    unfold logN
    have h3 : Real.exp 1 ≤ (N : ℝ) := by
      have hN3R : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 1) h3
  set C := max (C1 * C2) (max C1 C2)
  have hC1_le : C1 ≤ C := le_trans (le_max_left C1 C2) (le_max_right _ _)
  have hC2_le : C2 ≤ C := le_trans (le_max_right C1 C2) (le_max_right _ _)
  have hC12_le : C1 * C2 ≤ C := le_max_left _ _
  have hb1 := hN1 t ht1 ht2
  have hb2 := hN2 t ht1 ht2
  have hmul : ‖E1strictRemN N J t * L3strictRemN N J t‖ ≤
      (C2 * (logN N) ^ C2 * t ^ ((-1 : ℝ) + vkDelta c (1 / t))) *
      (C1 * (Real.log (1 / t) + 1) ^ C1 * t ^ ((-1 : ℝ) + vkDelta c (1 / t))) := by
    rw [norm_mul]
    exact mul_le_mul hb2 hb1 (norm_nonneg _)
      (by positivity)
  have hrpow : t ^ ((-1 : ℝ) + vkDelta c (1 / t)) * t ^ ((-1 : ℝ) + vkDelta c (1 / t))
      = t ^ ((-2 : ℝ) + 2 * vkDelta c (1 / t)) := by
    rw [← Real.rpow_add htpos]
    congr 1
    ring
  have hp1 : (Real.log (1 / t) + 1) ^ C1 ≤ (Real.log (1 / t) + 1) ^ C :=
    Real.rpow_le_rpow_of_exponent_le hlog1t1 hC1_le
  have hp2 : (logN N) ^ C2 ≤ (logN N) ^ C :=
    Real.rpow_le_rpow_of_exponent_le hlogN1 hC2_le
  calc ‖E1strictRemN N J t * L3strictRemN N J t‖
      ≤ (C1 * C2) * (Real.log (1 / t) + 1) ^ C1 * (logN N) ^ C2
          * (t ^ ((-1 : ℝ) + vkDelta c (1 / t)) * t ^ ((-1 : ℝ) + vkDelta c (1 / t))) := by
        linarith
    _ = (C1 * C2) * (Real.log (1 / t) + 1) ^ C1 * (logN N) ^ C2
          * t ^ ((-2 : ℝ) + 2 * vkDelta c (1 / t)) := by
        rw [hrpow]
    _ ≤ C * (Real.log (1 / t) + 1) ^ C * (logN N) ^ C
          * t ^ ((-2 : ℝ) + 2 * vkDelta c (1 / t)) := by
        have hstep1 : (C1 * C2) * (Real.log (1 / t) + 1) ^ C1 ≤ C * (Real.log (1 / t) + 1) ^ C :=
          mul_le_mul hC12_le hp1 (by positivity) (by positivity)
        have hstep2 : (C1 * C2) * (Real.log (1 / t) + 1) ^ C1 * (logN N) ^ C2
            ≤ C * (Real.log (1 / t) + 1) ^ C * (logN N) ^ C :=
          mul_le_mul hstep1 hp2 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hstep2 (by positivity)

/-! ## Unconditional Mellin inversion for `E1t` -/

/-- Finite Dirichlet polynomial of `E1t N`: `∑_{1 ≤ n ≤ N} ρ_n · n^{-s}`. -/
def E1dirichletFinite (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, rhoWeight N n * (n : ℂ) ^ (-s)

/-- `E1t N` is continuous everywhere on `ℝ` (finite sum of exponentials). -/
lemma continuous_E1t (N : ℕ) : Continuous (E1t N) := by
  unfold E1t
  refine continuous_finsetSum _ ?_
  intro n _
  refine continuous_const.mul ?_
  refine Complex.continuous_exp.comp ?_
  exact (continuous_const.mul Complex.continuous_ofReal).neg

/-- `mellin (E1t N) s = Γ(s) · E1dirichletFinite N s` for `Re s > 1` (`1 < N`). -/
theorem mellin_E1t_eq (N : ℕ) (hN : 1 < N) {s : ℂ} (hs : 1 < s.re) :
    mellin (E1t N) s = Complex.Gamma s * E1dirichletFinite N s := by
  unfold mellin E1dirichletFinite
  have hcongr : Set.EqOn
      (fun t : ℝ => (t : ℂ) ^ (s - 1) • E1t N t)
      (fun t : ℝ => ((t : ℝ) : ℂ) ^ (s - 1) * E1t N t)
      (Set.Ioi (0 : ℝ)) := fun _ _ => rfl
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  exact mellin_E1t N hN s hs

/-- `E1t N` is Mellin-convergent at every `σ > 1` (`1 < N`). -/
lemma mellinConvergent_E1t (N : ℕ) (hN : 1 < N) {σ : ℝ} (hσ : 1 < σ) :
    MellinConvergent (E1t N) (σ : ℂ) := by
  unfold MellinConvergent
  have hσ0 : 0 < (σ : ℂ).re := by simp; linarith
  have hsum : IntegrableOn
      (fun t : ℝ => ∑ n ∈ Finset.Icc 1 N,
        rhoWeight N n * (((t : ℝ) : ℂ) ^ ((σ : ℂ) - 1)
          * Complex.exp (-(((n : ℝ) : ℂ) * ((t : ℝ) : ℂ)))))
      (Set.Ioi (0 : ℝ)) volume := by
    refine integrable_finsetSum _ ?_
    intro n hn
    exact (integrable_laplaceTerm n (Finset.mem_Icc.mp hn).1 (σ : ℂ) hσ0).const_mul _
  refine hsum.congr_fun ?_ measurableSet_Ioi
  intro t _
  simp only [smul_eq_mul, E1t, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro n _
  ring

/-- Unconditional Mellin inversion for `E1t N` along `Re s = 5/2` for every `t > 0` (`1 < N`). -/
theorem mellinInv_E1t_five_halves (N : ℕ) (hN : 1 < N) {t : ℝ} (ht : 0 < t) :
    mellinInv (5 / 2 : ℝ) (fun s : ℂ => Complex.Gamma s * E1dirichletFinite N s) t = E1t N t := by
  have hcont : Continuous (fun y : ℝ =>
      Complex.Gamma (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        E1dirichletFinite N (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    refine Continuous.mul ?_ ?_
    · refine continuous_iff_continuousAt.mpr fun y => ?_
      have hne : ∀ n : ℕ, (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) ≠ -(n : ℂ) := by
        intro n h; have hre := congrArg Complex.re h; simp at hre; linarith
      exact ContinuousAt.comp (g := Complex.Gamma)
        (f := fun y : ℝ => ((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
        (Complex.differentiableAt_Gamma _ hne).continuousAt (by fun_prop)
    · unfold E1dirichletFinite
      refine continuous_finsetSum _ fun n hn => continuous_const.mul ?_
      have hn0 : (0 : ℝ) < ((n : ℂ)).re := by
        simp; exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hn).1)
      refine Continuous.cpow continuous_const
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg) ?_
      intro _; exact Or.inl hn0
  set B : ℝ := ∑ n ∈ Finset.Icc 1 N, ‖rhoWeight N n‖
  have hB : ∀ y : ℝ, ‖E1dirichletFinite N (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B := by
    intro y
    unfold E1dirichletFinite
    calc ‖∑ n ∈ Finset.Icc 1 N, rhoWeight N n *
            (n : ℂ) ^ (-(((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖rhoWeight N n *
            (n : ℂ) ^ (-(((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ := norm_sum_le _ _
      _ ≤ B := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn1]
          have hre : (-(((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re = -(5 / 2 : ℝ) := by simp
          rw [hre]
          have hle1 : (n : ℝ) ^ (-(5 / 2 : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by norm_num)
          calc ‖rhoWeight N n‖ * (n : ℝ) ^ (-(5 / 2 : ℝ))
              ≤ ‖rhoWeight N n‖ * 1 := mul_le_mul_of_nonneg_left hle1 (norm_nonneg _)
            _ = ‖rhoWeight N n‖ := mul_one _
  have hV : VerticalIntegrable (fun s : ℂ => Complex.Gamma s * E1dirichletFinite N s) (5 / 2 : ℝ) := by
    have hdom : Integrable (fun y : ℝ =>
        B * ‖Complex.Gamma (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖) :=
      verticalIntegrable_Gamma_five_halves.norm.const_mul B
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _)
  have hEq : VerticalIntegrable (mellin (E1t N)) (5 / 2 : ℝ) := by
    refine hV.congr ?_
    filter_upwards with y
    have hre : 1 < (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I).re := by simp; norm_num
    exact (mellin_E1t_eq N hN hre).symm
  have hinv := mellinInv_mellin_eq (5 / 2 : ℝ) (E1t N) ht
    (mellinConvergent_E1t N hN (by norm_num)) hEq (continuous_E1t N).continuousAt
  have hcongr : mellinInv (5 / 2 : ℝ) (fun s : ℂ => Complex.Gamma s * E1dirichletFinite N s) t
      = mellinInv (5 / 2 : ℝ) (mellin (E1t N)) t := by
    unfold mellinInv
    congr 1
    refine integral_congr_ae ?_
    filter_upwards with y
    have hre : 1 < (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I).re := by simp; norm_num
    rw [mellin_E1t_eq N hN hre]
  rw [hcongr, hinv]

/-- Evaluating `E1dirichletFinite N` at negative integers `-j` recovers `E1moment N j`. -/
lemma E1dirichletFinite_neg_nat (N j : ℕ) :
    E1dirichletFinite N (-(j : ℂ)) = (E1moment N j : ℂ) := by
  unfold E1dirichletFinite E1moment rhoWeight
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [neg_neg, Complex.cpow_natCast]
  split_ifs <;> push_cast <;> ring

/-! ## Corrected `[1/N, 1]` contour remainder (without small-`t` moment terms) -/

/-- The `[1/N, 1]` contour remainder of `E1t N t` (without `E1momentPartial`, which belongs to the
small-`t` Taylor regime `t ≪ 1/N` and blows up like `N^{J+1} / L²` at `t = 1`). -/
def E1contourRemN (N : ℕ) (t : ℝ) : ℂ :=
  E1t N t - E1mean N t

/-- Mathematically valid `[1/N, 1]` bound for Proposition 18.2 (without `E1momentPartial`). -/
def prop182N_contour_bound (c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, 1 / (N : ℝ) ≤ t → t ≤ 1 →
    ‖E1contourRemN N t‖ ≤ C * (logN N) ^ C * t ^ ((-1 : ℝ) + vkDelta c (1 / t))

/-! ## Contour-shift infrastructure for `E1t` (Proposition 18.2) -/

/-- The Mellin integrand `s ↦ Γ(s) · E1dirichletFinite N s · t^{-s}` of Proposition 18.2. -/
def E1mellinIntegrand (N : ℕ) (t : ℝ) (s : ℂ) : ℂ :=
  Complex.Gamma s * E1dirichletFinite N s * ((t : ℝ) : ℂ) ^ (-s)

/-- Vertical segment integral `i ∫_{-T}^T Γ(σ+iy) E1dirichletFinite N (σ+iy) t^{-(σ+iy)} dy`. -/
def E1vertSeg (N : ℕ) (t σ T : ℝ) : ℂ :=
  Complex.I * ∫ y : ℝ in (-T)..T, E1mellinIntegrand N t ((σ : ℂ) + (y : ℂ) * Complex.I)

/-- Horizontal segment integral `∫_a^b Γ(x+ih) E1dirichletFinite N (x+ih) t^{-(x+ih)} dx`. -/
def E1horizSeg (N : ℕ) (t a b h : ℝ) : ℂ :=
  ∫ x : ℝ in a..b, E1mellinIntegrand N t ((x : ℂ) + (h : ℂ) * Complex.I)

lemma rectBoundary_E1mellinIntegrand_eq_segs (N : ℕ) (t a b T : ℝ) :
    rectBoundary (E1mellinIntegrand N t) a b T =
      E1horizSeg N t a b (-T) - E1horizSeg N t a b T
        + E1vertSeg N t b T - E1vertSeg N t a T := by
  unfold rectBoundary E1horizSeg E1vertSeg
  simp only [smul_eq_mul, Complex.ofReal_neg]

/-- As `T → ∞`, `(2πi)⁻¹ · E1vertSeg N t (5/2) T → E1t N t` for every `t > 0` (`1 < N`). -/
theorem tendsto_E1vertSeg_five_halves (N : ℕ) (hN : 1 < N) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun T : ℝ => (2 * Real.pi * Complex.I)⁻¹ * E1vertSeg N t (5 / 2 : ℝ) T)
      atTop (nhds (E1t N t)) := by
  have hcont_Γ : Continuous (fun y : ℝ =>
      Complex.Gamma (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hne : ∀ n : ℕ, (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) ≠ -(n : ℂ) := by
      intro n h; have hre := congrArg Complex.re h; simp at hre; linarith
    exact ContinuousAt.comp (g := Complex.Gamma)
      (f := fun y : ℝ => ((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
      (Complex.differentiableAt_Gamma _ hne).continuousAt (by fun_prop)
  have hcont_E1 : Continuous (fun y : ℝ =>
      E1dirichletFinite N (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    unfold E1dirichletFinite
    refine continuous_finsetSum _ fun n hn => continuous_const.mul ?_
    have hn0 : (0 : ℝ) < ((n : ℂ)).re := by
      simp; exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hn).1)
    refine Continuous.cpow continuous_const
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg) ?_
    intro _; exact Or.inl hn0
  have hcont_t : Continuous (fun y : ℝ =>
      ((t : ℝ) : ℂ) ^ (-(((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
    refine Continuous.cpow continuous_const
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg) ?_
    intro _; exact Or.inl (by simp [ht])
  set B : ℝ := ∑ n ∈ Finset.Icc 1 N, ‖rhoWeight N n‖
  have hB : ∀ y : ℝ, ‖E1dirichletFinite N (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B := by
    intro y
    unfold E1dirichletFinite
    calc ‖∑ n ∈ Finset.Icc 1 N, rhoWeight N n *
            (n : ℂ) ^ (-(((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖rhoWeight N n *
            (n : ℂ) ^ (-(((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ := norm_sum_le _ _
      _ ≤ B := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn1]
          have hre : (-(((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re = -(5 / 2 : ℝ) := by simp
          rw [hre]
          have hle1 : (n : ℝ) ^ (-(5 / 2 : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by norm_num)
          calc ‖rhoWeight N n‖ * (n : ℝ) ^ (-(5 / 2 : ℝ))
              ≤ ‖rhoWeight N n‖ * 1 := mul_le_mul_of_nonneg_left hle1 (norm_nonneg _)
            _ = ‖rhoWeight N n‖ := mul_one _
  have hint_fn : Integrable (fun y : ℝ =>
      E1mellinIntegrand N t (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) volume := by
    have hdom : Integrable (fun y : ℝ =>
        (B * t ^ (-(5 / 2 : ℝ))) * ‖Complex.Gamma (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖) volume :=
      verticalIntegrable_Gamma_five_halves.norm.const_mul (B * t ^ (-(5 / 2 : ℝ)))
    refine hdom.mono' ((hcont_Γ.mul hcont_E1).mul hcont_t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    unfold E1mellinIntegrand
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
    have hre : (-(((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re = -(5 / 2 : ℝ) := by simp
    rw [hre]
    calc ‖Complex.Gamma (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ *
          ‖E1dirichletFinite N (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ * t ^ (-(5 / 2 : ℝ))
        ≤ ‖Complex.Gamma (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ * B * t ^ (-(5 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hB y) (norm_nonneg _)) (Real.rpow_nonneg ht.le _)
      _ = (B * t ^ (-(5 / 2 : ℝ))) * ‖Complex.Gamma (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ := by
          ring
  have htend := intervalIntegral_tendsto_integral hint_fn tendsto_neg_atTop_atBot tendsto_id
  have hmul := htend.const_mul ((2 * Real.pi : ℂ)⁻¹)
  have heq_lim : (2 * Real.pi : ℂ)⁻¹ *
      (∫ y : ℝ, E1mellinIntegrand N t (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) = E1t N t := by
    rw [← mellinInv_E1t_five_halves N hN ht]
    unfold mellinInv E1mellinIntegrand
    simp only [smul_eq_mul, one_div, Complex.real_smul]
    push_cast
    refine congrArg ((2 * (Real.pi : ℂ))⁻¹ * ·) (integral_congr_ae ?_)
    filter_upwards with y; ring
  rw [heq_lim] at hmul
  refine hmul.congr fun T => ?_
  unfold E1vertSeg
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  simp only [id_eq]
  field_simp [hpi, hI]
  refine intervalIntegral.integral_congr fun y _ => ?_
  congr 1; ring

/-- Exact contour-shift decomposition of `E1contourRemN N t`: whenever `[a, 5/2] × [-T, T]`
captures `E1mean N t`, `E1contourRemN N t` equals the left vertical segment, horizontal segments,
and right-vertical truncation error. -/
theorem E1contourRemN_eq_of_rectBoundary (N : ℕ) {t a T : ℝ}
    (hrect : rectBoundary (E1mellinIntegrand N t) a (5 / 2 : ℝ) T =
      (2 * Real.pi * Complex.I) * E1mean N t) :
    E1contourRemN N t =
      (2 * Real.pi * Complex.I)⁻¹ *
          (E1vertSeg N t a T - E1horizSeg N t a (5 / 2 : ℝ) (-T) + E1horizSeg N t a (5 / 2 : ℝ) T)
        + (E1t N t - (2 * Real.pi * Complex.I)⁻¹ * E1vertSeg N t (5 / 2 : ℝ) T) := by
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hseg := rectBoundary_E1mellinIntegrand_eq_segs N t a (5 / 2 : ℝ) T
  rw [hseg] at hrect
  have hsum : E1mean N t =
      (2 * Real.pi * Complex.I)⁻¹ *
        (E1horizSeg N t a (5 / 2 : ℝ) (-T) - E1horizSeg N t a (5 / 2 : ℝ) T
          + E1vertSeg N t (5 / 2 : ℝ) T - E1vertSeg N t a T) := by
    apply eq_of_sub_eq_zero
    have h := congrArg (fun z => (2 * Real.pi * Complex.I)⁻¹ * z) hrect
    rw [inv_mul_cancel_left₀ h2piI] at h
    rw [h]
    ring
  unfold E1contourRemN
  rw [hsum]
  ring

/-- Uniform bound on `E1dirichletFinite N s` in the right half-plane `Re s ≥ 0`. -/
lemma norm_E1dirichletFinite_le (N : ℕ) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖E1dirichletFinite N s‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖rhoWeight N n‖ := by
  unfold E1dirichletFinite
  calc ‖∑ n ∈ Finset.Icc 1 N, rhoWeight N n * (n : ℂ) ^ (-s)‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖rhoWeight N n * (n : ℂ) ^ (-s)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖rhoWeight N n‖ := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn1]
        have hle : (n : ℝ) ^ (-s).re ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by simp; linarith)
        calc ‖rhoWeight N n‖ * (n : ℝ) ^ (-s).re
            ≤ ‖rhoWeight N n‖ * 1 := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
          _ = ‖rhoWeight N n‖ := mul_one _

/-- Unconditional exponential-in-`|h|` decay of the horizontal contour segment
`E1horizSeg N t a (5/2) h` for `1/2 ≤ a ≤ 5/2` and `1 ≤ |h|` (0 axioms). -/
theorem norm_E1horizSeg_exp_le (N : ℕ) {t a : ℝ} (ht : 0 < t)
    (ha_half : (1 / 2 : ℝ) ≤ a) (ha5 : a ≤ 5 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 1 ≤ |h| →
      ‖E1horizSeg N t a (5 / 2 : ℝ) h‖ ≤
        C * max (t ^ (-a)) (t ^ (-(5 / 2 : ℝ))) * Real.exp (-(Real.pi / 4) * |h|) := by
  set B : ℝ := ∑ n ∈ Finset.Icc 1 N, ‖rhoWeight N n‖
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set KΓ : ℝ := 512 * Real.sqrt (2 * Real.pi)
  have hKΓ_pos : 0 < KΓ := by positivity
  refine ⟨(B + 1) * KΓ * (5 / 2 - a + 1), by positivity, fun h hh => ?_⟩
  unfold E1horizSeg
  have hle_pt : ∀ x ∈ Set.Icc a (5 / 2 : ℝ),
      ‖E1mellinIntegrand N t ((x : ℂ) + (h : ℂ) * Complex.I)‖ ≤
        (B + 1) * KΓ * max (t ^ (-a)) (t ^ (-(5 / 2 : ℝ))) * Real.exp (-(Real.pi / 4) * |h|) := by
    intro x hx
    set w : ℂ := (x : ℂ) + (h : ℂ) * Complex.I
    have hw_re : w.re = x := by simp [w]
    have hw_im : w.im = h := by simp [w]
    have hE1w : ‖E1dirichletFinite N w‖ ≤ B + 1 :=
      le_trans (norm_E1dirichletFinite_le N (by rw [hw_re]; linarith [hx.1])) (by linarith)
    have hΓw : ‖Complex.Gamma w‖ ≤ KΓ * Real.exp (-(Real.pi / 4) * |h|) := by
      simpa [KΓ, hw_im] using norm_Gamma_strip_le (z := w)
        (by rw [hw_re]; linarith [hx.1]) (by rw [hw_re]; linarith [hx.2]) (by rw [hw_im]; exact hh)
    have htw : ‖((t : ℝ) : ℂ) ^ (-w)‖ ≤ max (t ^ (-a)) (t ^ (-(5 / 2 : ℝ))) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]
      have hre : (-w).re = -x := by simp [hw_re]
      rw [hre]
      have hneg : -x ∈ Set.Icc (-(5 / 2 : ℝ)) (-a) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hmax := rpow_le_max_endpoints ht hneg
      rw [max_comm] at hmax
      exact hmax
    unfold E1mellinIntegrand
    rw [norm_mul, norm_mul]
    calc ‖Complex.Gamma w‖ * ‖E1dirichletFinite N w‖ * ‖((t : ℝ) : ℂ) ^ (-w)‖
        ≤ (KΓ * Real.exp (-(Real.pi / 4) * |h|)) * (B + 1) * max (t ^ (-a)) (t ^ (-(5 / 2 : ℝ))) :=
          mul_le_mul (mul_le_mul hΓw hE1w (norm_nonneg _) (by positivity)) htw (norm_nonneg _)
            (by positivity)
      _ = (B + 1) * KΓ * max (t ^ (-a)) (t ^ (-(5 / 2 : ℝ))) * Real.exp (-(Real.pi / 4) * |h|) := by
          ring
  have hmax_nn : 0 ≤ max (t ^ (-a)) (t ^ (-(5 / 2 : ℝ))) :=
    le_trans (Real.rpow_nonneg ht.le _) (le_max_left _ _)
  have hlen : 5 / 2 - a ≤ 5 / 2 - a + 1 := by linarith
  calc ‖∫ x : ℝ in a..(5 / 2 : ℝ), E1mellinIntegrand N t ((x : ℂ) + (h : ℂ) * Complex.I)‖
      ≤ ((B + 1) * KΓ * max (t ^ (-a)) (t ^ (-(5 / 2 : ℝ))) * Real.exp (-(Real.pi / 4) * |h|)) *
          (5 / 2 - a) :=
        norm_intervalIntegral_le_of_forall_Icc _ ha5 hle_pt
    _ ≤ ((B + 1) * KΓ * max (t ^ (-a)) (t ^ (-(5 / 2 : ℝ))) * Real.exp (-(Real.pi / 4) * |h|)) *
          (5 / 2 - a + 1) :=
        mul_le_mul_of_nonneg_left hlen
          (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hKΓ_pos.le) hmax_nn) (Real.exp_pos _).le)
    _ = (B + 1) * KΓ * (5 / 2 - a + 1) * max (t ^ (-a)) (t ^ (-(5 / 2 : ℝ))) *
          Real.exp (-(Real.pi / 4) * |h|) := by ring

/-- Unconditional `T`-uniform bound on the left vertical segment `E1vertSeg N t a T` for
`1/2 ≤ a ≤ 5/2` and `t > 0` (0 axioms). -/
theorem norm_E1vertSeg_uniform_le (N : ℕ) {t a : ℝ} (ht : 0 < t)
    (ha_half : (1 / 2 : ℝ) ≤ a) (ha5 : a ≤ 5 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 ≤ T →
      ‖E1vertSeg N t a T‖ ≤ C * t ^ (-a) := by
  set B : ℝ := ∑ n ∈ Finset.Icc 1 N, ‖rhoWeight N n‖
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set KΓ : ℝ := 512 * Real.sqrt (2 * Real.pi)
  have hKΓ_pos : 0 < KΓ := by positivity
  have ha0 : 0 < a := by linarith
  have hΓa_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha0
  set M : ℝ := (B + 1) * max (Real.Gamma a * 4) KΓ
  have hM_pos : 0 < M := by positivity
  have hint_exp : Integrable (fun y : ℝ => Real.exp (-(Real.pi / 4) * |y|)) volume := by
    have ha' : -(Real.pi / 4) < 0 := by linarith [Real.pi_pos]
    have hpos : IntegrableOn (fun y : ℝ => Real.exp (-(Real.pi / 4) * |y|)) (Set.Ioi 0) volume := by
      refine (integrableOn_exp_mul_Ioi ha' 0).congr_fun ?_ measurableSet_Ioi
      intro y hy; dsimp only; rw [abs_of_pos (Set.mem_Ioi.mp hy)]
    have hneg : IntegrableOn (fun y : ℝ => Real.exp (-(Real.pi / 4) * |y|)) (Set.Iic 0) volume := by
      refine (integrableOn_exp_mul_Iic (a := Real.pi / 4) (by positivity) 0).congr_fun ?_ measurableSet_Iic
      intro y hy; dsimp only; rw [abs_of_nonpos (Set.mem_Iic.mp hy)]; ring_nf
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hneg.union hpos
  have hint_val : ∫ y : ℝ, Real.exp (-(Real.pi / 4) * |y|) = 8 / Real.pi := by
    have hsplit : ∫ y : ℝ, Real.exp (-(Real.pi / 4) * |y|) =
        (∫ y in Set.Iic (0 : ℝ), Real.exp (-(Real.pi / 4) * |y|)) +
        (∫ y in Set.Ioi (0 : ℝ), Real.exp (-(Real.pi / 4) * |y|)) := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_exp.integrableOn hint_exp.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    have hpos : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(Real.pi / 4) * |y|) = 4 / Real.pi := by
      have hcongr : Set.EqOn (fun y : ℝ => Real.exp (-(Real.pi / 4) * |y|))
          (fun y : ℝ => Real.exp (-(Real.pi / 4) * y)) (Set.Ioi 0) := by
        intro y hy; dsimp only; rw [abs_of_pos (Set.mem_Ioi.mp hy)]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
          integral_exp_mul_Ioi (by linarith [Real.pi_pos]) 0]
      simp [Real.exp_zero]
    have hneg : ∫ y in Set.Iic (0 : ℝ), Real.exp (-(Real.pi / 4) * |y|) = 4 / Real.pi := by
      have hcongr : Set.EqOn (fun y : ℝ => Real.exp (-(Real.pi / 4) * |y|))
          (fun y : ℝ => Real.exp ((Real.pi / 4) * y)) (Set.Iic 0) := by
        intro y hy; dsimp only; rw [abs_of_nonpos (Set.mem_Iic.mp hy)]; ring_nf
      rw [setIntegral_congr_fun measurableSet_Iic hcongr,
          integral_exp_mul_Iic (a := Real.pi / 4) (by positivity) 0]
      simp [Real.exp_zero]
    rw [hsplit, hneg, hpos]; ring
  have hcont_fn : Continuous (fun y : ℝ => E1mellinIntegrand N t ((a : ℂ) + (y : ℂ) * Complex.I)) := by
    unfold E1mellinIntegrand
    refine Continuous.mul (Continuous.mul ?_ ?_) ?_
    · refine continuous_iff_continuousAt.mpr fun y => ?_
      have hne : ∀ n : ℕ, ((a : ℂ) + (y : ℂ) * Complex.I) ≠ -(n : ℂ) := by
        intro n h; have hre := congrArg Complex.re h; simp at hre
        linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ContinuousAt.comp (g := Complex.Gamma)
        (f := fun y : ℝ => (a : ℂ) + (y : ℂ) * Complex.I)
        (Complex.differentiableAt_Gamma _ hne).continuousAt (by fun_prop)
    · unfold E1dirichletFinite
      refine continuous_finsetSum _ fun n hn => continuous_const.mul ?_
      have hn0 : (0 : ℝ) < ((n : ℂ)).re := by
        simp; exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hn).1)
      refine Continuous.cpow continuous_const
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg) ?_
      intro _; exact Or.inl hn0
    · refine Continuous.cpow continuous_const
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg) ?_
      intro _; exact Or.inl (by simp [ht])
  have hpt : ∀ y : ℝ,
      ‖E1mellinIntegrand N t ((a : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        M * t ^ (-a) * Real.exp (-(Real.pi / 4) * |y|) := by
    intro y
    set w : ℂ := (a : ℂ) + (y : ℂ) * Complex.I
    have hw_re : w.re = a := by simp [w]
    have hw_im : w.im = y := by simp [w]
    have hE1w : ‖E1dirichletFinite N w‖ ≤ B + 1 :=
      le_trans (norm_E1dirichletFinite_le N (by rw [hw_re]; exact ha0.le)) (by linarith)
    have htw : ‖((t : ℝ) : ℂ) ^ (-w)‖ = t ^ (-a) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp [hw_re]
    have hΓw : ‖Complex.Gamma w‖ ≤ max (Real.Gamma a * 4) KΓ * Real.exp (-(Real.pi / 4) * |y|) := by
      by_cases hy1 : 1 ≤ |y|
      · calc ‖Complex.Gamma w‖ ≤ KΓ * Real.exp (-(Real.pi / 4) * |y|) := by
              simpa [KΓ, hw_im] using norm_Gamma_strip_le (z := w)
                (by rw [hw_re]; exact ha_half) (by rw [hw_re]; linarith) (by rw [hw_im]; exact hy1)
          _ ≤ max (Real.Gamma a * 4) KΓ * Real.exp (-(Real.pi / 4) * |y|) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
      · have hy_lt : |y| < 1 := not_le.mp hy1
        have hΓ1 : ‖Complex.Gamma w‖ ≤ Real.Gamma a := by
          simpa [hw_re] using norm_Gamma_le_real_Gamma (s := w) (by rw [hw_re]; exact ha0)
        have hexp_ge : (1 / 4 : ℝ) ≤ Real.exp (-(Real.pi / 4) * |y|) := by
          have h1 : (Real.pi / 4) * |y| ≤ 1 := by
            have hpi4 : Real.pi < 4 := Real.pi_lt_four
            nlinarith [abs_nonneg y]
          have h2 : Real.exp ((Real.pi / 4) * |y|) ≤ Real.exp 1 := Real.exp_le_exp.mpr h1
          have h3 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have h4 : Real.exp ((Real.pi / 4) * |y|) ≤ 4 := le_trans h2 h3.le
          rw [show -(Real.pi / 4) * |y| = -((Real.pi / 4) * |y|) by ring, Real.exp_neg,
              ← one_div]
          exact one_div_le_one_div_of_le (Real.exp_pos _) h4
        calc ‖Complex.Gamma w‖ ≤ Real.Gamma a := hΓ1
          _ ≤ (Real.Gamma a * 4) * Real.exp (-(Real.pi / 4) * |y|) := by nlinarith
          _ ≤ max (Real.Gamma a * 4) KΓ * Real.exp (-(Real.pi / 4) * |y|) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    unfold E1mellinIntegrand
    rw [norm_mul, norm_mul, htw]
    calc ‖Complex.Gamma w‖ * ‖E1dirichletFinite N w‖ * t ^ (-a)
        ≤ (max (Real.Gamma a * 4) KΓ * Real.exp (-(Real.pi / 4) * |y|)) * (B + 1) * t ^ (-a) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hΓw hE1w (norm_nonneg _) (by positivity)) (Real.rpow_nonneg ht.le _)
      _ = M * t ^ (-a) * Real.exp (-(Real.pi / 4) * |y|) := by dsimp only [M]; ring
  have hint_fn : Integrable (fun y : ℝ => E1mellinIntegrand N t ((a : ℂ) + (y : ℂ) * Complex.I)) volume :=
    (hint_exp.const_mul (M * t ^ (-a))).mono' hcont_fn.aestronglyMeasurable
      (Filter.Eventually.of_forall hpt)
  refine ⟨M * (8 / Real.pi), by positivity, fun T hT => ?_⟩
  unfold E1vertSeg
  rw [norm_mul, Complex.norm_I, one_mul, intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  calc ‖∫ y in Set.Ioc (-T) T, E1mellinIntegrand N t ((a : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ ∫ y in Set.Ioc (-T) T, ‖E1mellinIntegrand N t ((a : ℂ) + (y : ℂ) * Complex.I)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y in Set.Ioc (-T) T, M * t ^ (-a) * Real.exp (-(Real.pi / 4) * |y|) :=
        setIntegral_mono_on hint_fn.norm.integrableOn (hint_exp.const_mul _).integrableOn
          measurableSet_Ioc fun y _ => hpt y
    _ ≤ ∫ y : ℝ, M * t ^ (-a) * Real.exp (-(Real.pi / 4) * |y|) :=
        setIntegral_le_integral (hint_exp.const_mul _) (Filter.Eventually.of_forall fun y =>
          mul_nonneg (mul_nonneg hM_pos.le (Real.rpow_nonneg ht.le _)) (Real.exp_pos _).le)
    _ = M * t ^ (-a) * ∫ y : ℝ, Real.exp (-(Real.pi / 4) * |y|) := integral_const_mul _ _
    _ = (M * (8 / Real.pi)) * t ^ (-a) := by rw [hint_val]; ring

/-! ## Complex-sector asymptotic for `E1z N z` via `pnt_effective` and discrete Abel summation -/

/-- Complex-argument Laplace sum `E1z N z = ∑_{1 ≤ n ≤ N} ρ_n e^{-n z}`, extending `E1t N t`
analytically to the right half-plane `Re z > 0`. -/
def E1z (N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, rhoWeight N n * Complex.exp (-(n : ℂ) * z)

/-- On the real axis, `E1z N (t : ℂ) = E1t N t`. -/
lemma E1z_ofReal (N : ℕ) (t : ℝ) : E1z N (t : ℂ) = E1t N t := by
  unfold E1z E1t
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  simp [mul_comm]

/-- Concrete complex-sector main term of `E1z N z`:
`1 / (z * log(1/z)) - 1 / ((logN N) * z)`. -/
def E1meanConcreteZ (N : ℕ) (z : ℂ) : ℂ :=
  1 / (z * Complex.log (1 / z)) - 1 / ((logN N : ℂ) * z)

/-- Discrete Abel summation on `Finset.Icc 2 N`: for any `A : ℕ → ℂ` with `A 1 = 0` and any
`b : ℕ → ℂ`, `∑_{n=2}^N (A n - A (n-1)) * b n = A N * b N + ∑_{n=2}^{N-1} A n * (b n - b (n+1))`. -/
lemma abel_sum_Icc_two {N : ℕ} (hN : 2 ≤ N) (A b : ℕ → ℂ) (hA1 : A 1 = 0) :
    ∑ n ∈ Finset.Icc 2 N, (A n - A (n - 1)) * b n =
      A N * b N + ∑ n ∈ Finset.Icc 2 (N - 1), A n * (b n - b (n + 1)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp [hA1]
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1), ih]
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    have hIcc : Finset.Icc 2 k = insert k (Finset.Icc 2 (k - 1)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hk_not_mem : k ∉ Finset.Icc 2 (k - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hk_not_mem]
    ring

/-- Splitting `E1z N z` into prime sum `∑_{2 ≤ p ≤ N} e^{-p z}` minus
`(1 / logN N) * ∑_{2 ≤ p ≤ N} (log p) e^{-p z}` for `2 ≤ N`. -/
lemma E1z_eq_prime_sums {N : ℕ} (hN : 2 ≤ N) (z : ℂ) :
    E1z N z =
      (∑ n ∈ Finset.Icc 2 N, (if n.Prime then Complex.exp (-(n : ℂ) * z) else 0)) -
      (1 / (logN N : ℂ)) *
        (∑ n ∈ Finset.Icc 2 N, (if n.Prime then (Real.log (n : ℝ) : ℂ) * Complex.exp (-(n : ℂ) * z) else 0)) := by
  have hN1 : 1 < N := by omega
  have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  unfold E1z
  rw [hIcc, Finset.sum_insert (by simp)]
  have h1 : rhoWeight N 1 = 0 := by simp [rhoWeight, Nat.not_prime_one]
  rw [h1, zero_mul, zero_add, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn_pos : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
  unfold rhoWeight
  by_cases hp : n.Prime
  · simp only [if_pos hp, weight_alt N n hN1 hn_pos, logN]
    push_cast
    ring
  · simp [if_neg hp]

/-- From `pnt_effective`: `|θ(n) - n| ≤ C * n / (log n)^2` for all `n ≥ 2`. -/
lemma chebyshevTheta_sub_self_div_log_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      |chebyshevTheta (n : ℝ) - (n : ℝ)| ≤ C * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
  obtain ⟨c, hc, _, hθ, _⟩ := pnt_effective
  obtain ⟨C₀, x₀, hC₀, hbig⟩ := hθ
  set K : ℕ := max 2 (Nat.ceil x₀)
  set C₁ : ℝ := max (C₀ * (24 / c ^ 4)) 1
  set C₂ : ℝ := (Finset.Icc 2 K).sup' ⟨2, by simp [K]⟩
      (fun n => |chebyshevTheta (n : ℝ) - (n : ℝ)| * (Real.log (n : ℝ)) ^ 2 / (n : ℝ))
  refine ⟨max C₁ (max C₂ 1), lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _)),
    fun n hn2 => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  by_cases hnK : n ≤ K
  · have hmem : n ∈ Finset.Icc 2 K := Finset.mem_Icc.mpr ⟨hn2, hnK⟩
    have hsup : |chebyshevTheta (n : ℝ) - (n : ℝ)| * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤ C₂ :=
      Finset.le_sup' (f := fun m : ℕ => |chebyshevTheta (m : ℝ) - (m : ℝ)| * (Real.log (m : ℝ)) ^ 2 / (m : ℝ)) hmem
    have hC2_le : C₂ ≤ max C₁ (max C₂ 1) := le_trans (le_max_left _ _) (le_max_right _ _)
    have h1 : |chebyshevTheta (n : ℝ) - (n : ℝ)| * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤ max C₁ (max C₂ 1) :=
      hsup.trans hC2_le
    rw [div_le_iff₀ hn_pos] at h1
    rw [le_div_iff₀ (sq_pos_of_pos hlog_pos)]
    linarith
  · push_neg at hnK
    have hx₀ : x₀ ≤ (n : ℝ) := by
      have h1 : Nat.ceil x₀ ≤ n := le_trans (le_max_right 2 _) hnK.le
      exact le_trans (Nat.le_ceil x₀) (by exact_mod_cast h1)
    have hbd := hbig (n : ℝ) hx₀
    have hRHS_nn : 0 ≤ (n : ℝ) * Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) := by positivity
    rw [abs_of_nonneg hRHS_nn] at hbd
    have hu_nn : 0 ≤ c * Real.sqrt (Real.log (n : ℝ)) := mul_nonneg hc.le (Real.sqrt_nonneg _)
    have hexp4 : (c * Real.sqrt (Real.log (n : ℝ))) ^ 4 / (Nat.factorial 4 : ℝ) ≤
        Real.exp (c * Real.sqrt (Real.log (n : ℝ))) :=
      Real.pow_div_factorial_le_exp _ hu_nn 4
    have hpow4 : (c * Real.sqrt (Real.log (n : ℝ))) ^ 4 = c ^ 4 * (Real.log (n : ℝ)) ^ 2 := by
      rw [mul_pow, show (Real.sqrt (Real.log (n : ℝ))) ^ 4 = ((Real.sqrt (Real.log (n : ℝ))) ^ 2) ^ 2 by ring,
        Real.sq_sqrt hlog_pos.le]
    rw [hpow4] at hexp4
    have hfac4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hfac4] at hexp4
    have hexp_inv : Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) ≤
        (24 / c ^ 4) / (Real.log (n : ℝ)) ^ 2 := by
      rw [show -c * Real.sqrt (Real.log (n : ℝ)) = -(c * Real.sqrt (Real.log (n : ℝ))) by ring,
        Real.exp_neg]
      have hpos_lhs : 0 < c ^ 4 * (Real.log (n : ℝ)) ^ 2 / 24 := by positivity
      calc (Real.exp (c * Real.sqrt (Real.log (n : ℝ))))⁻¹
          ≤ (c ^ 4 * (Real.log (n : ℝ)) ^ 2 / 24)⁻¹ := inv_anti₀ hpos_lhs hexp4
        _ = (24 / c ^ 4) / (Real.log (n : ℝ)) ^ 2 := by field_simp [hc.ne', hlog_pos.ne']
    have hC1_le : C₀ * (24 / c ^ 4) ≤ max C₁ (max C₂ 1) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    calc |chebyshevTheta (n : ℝ) - (n : ℝ)|
        ≤ C₀ * ((n : ℝ) * Real.exp (-c * Real.sqrt (Real.log (n : ℝ)))) := hbd
      _ ≤ C₀ * ((n : ℝ) * ((24 / c ^ 4) / (Real.log (n : ℝ)) ^ 2)) := by gcongr
      _ = (C₀ * (24 / c ^ 4)) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by ring
      _ ≤ max C₁ (max C₂ 1) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by gcongr

/-- For `z : ℂ` with `0 ≤ z.re`, `‖1 - Complex.exp (-z)‖ ≤ ‖z‖`. -/
lemma norm_one_sub_exp_neg_le {z : ℂ} (hz : 0 ≤ z.re) :
    ‖1 - Complex.exp (-z)‖ ≤ ‖z‖ := by
  have hftc : ∫ u in (0 : ℝ)..(1 : ℝ), z * Complex.exp (-(u : ℂ) * z) = 1 - Complex.exp (-z) := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => -Complex.exp (-(x : ℂ) * z)) (z * Complex.exp (-(u : ℂ) * z)) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ => -(x : ℂ) * z) (-z) u := by
        have hid : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) u := Complex.ofRealCLM.hasDerivAt
        simpa using (hid.neg.mul_const z)
      have h2 := h1.cexp.neg
      have hval : -(Complex.exp (-(u : ℂ) * z) * (-z)) = z * Complex.exp (-(u : ℂ) * z) := by ring
      rwa [hval] at h2
    have hint : IntervalIntegrable (fun u : ℝ => z * Complex.exp (-(u : ℂ) * z)) volume 0 1 :=
      (continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.neg).mul continuous_const))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [sub_eq_add_neg, add_comm]
  rw [← hftc]
  have hbd : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ‖z * Complex.exp (-(u : ℂ) * z)‖ ≤ ‖z‖ := by
    intro u hu
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(u : ℂ) * z).re = -u * z.re := by simp
    rw [hre]
    have hexp : Real.exp (-u * z.re) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
    simpa using mul_le_mul_of_nonneg_left hexp (norm_nonneg z)
  calc ‖∫ u in (0 : ℝ)..(1 : ℝ), z * Complex.exp (-(u : ℂ) * z)‖
      ≤ ‖z‖ * |(1 : ℝ) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu => by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
        exact hbd u hu)
    _ = ‖z‖ := by norm_num

/-- Elementary geometric bound: for `0 < x ≤ 1`, `∑_{n=1}^N e^{-n x} ≤ 2 / x`. -/
lemma sum_Icc_exp_neg_le (N : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ∑ n ∈ Finset.Icc 1 N, Real.exp (-(n : ℝ) * x) ≤ 2 / x := by
  have h1 : x / 2 ≤ 1 - Real.exp (-x) := by
    have h := Real.add_one_le_exp (-x)
    -- Wait: `1 - e^{-x} ≥ x / 2` for `x ∈ [0, 1]` follows from `e^x ≥ 1 + x` ⇒ `e^{-x} ≤ 1 / (1 + x)` ⇒ `1 - e^{-x} ≥ x / (1 + x) ≥ x / 2`!
    have hpos : 0 < 1 + x := by linarith
    have hexp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hinv : Real.exp (-x) ≤ (1 + x)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ hpos hexp
    have hsub : x / (1 + x) ≤ 1 - Real.exp (-x) := by
      have : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [hpos.ne']; ring
      linarith
    have h2 : x / 2 ≤ x / (1 + x) := div_le_div_of_nonneg_left hx0.le hpos (by linarith)
    exact h2.trans hsub
  have hgeom : ∑ n ∈ Finset.Icc 1 N, Real.exp (-(n : ℝ) * x) ≤ (1 - Real.exp (-x))⁻¹ := by
    have hle : ∑ n ∈ Finset.Icc 1 N, Real.exp (-(n : ℝ) * x) ≤
        ∑ n ∈ Finset.range (N + 1), (Real.exp (-x)) ^ n := by
      calc ∑ n ∈ Finset.Icc 1 N, Real.exp (-(n : ℝ) * x)
          = ∑ n ∈ Finset.Icc 1 N, (Real.exp (-x)) ^ n := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ ∑ n ∈ Finset.range (N + 1), (Real.exp (-x)) ^ n :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => by
              simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega)
              (fun n _ _ => pow_nonneg (Real.exp_pos _).le n)
    have hlt1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hsum : ∑ n ∈ Finset.range (N + 1), (Real.exp (-x)) ^ n =
        (1 - (Real.exp (-x)) ^ (N + 1)) / (1 - Real.exp (-x)) := by
      rw [geom_sum_eq hlt1.ne]
      have hne1 : Real.exp (-x) - 1 ≠ 0 := by linarith
      have hne2 : 1 - Real.exp (-x) ≠ 0 := by linarith
      field_simp [hne1, hne2]; ring
    rw [hsum] at hle
    have hnum : 1 - (Real.exp (-x)) ^ (N + 1) ≤ 1 := by
      have : 0 ≤ (Real.exp (-x)) ^ (N + 1) := pow_nonneg (Real.exp_pos _).le _
      linarith
    calc ∑ n ∈ Finset.Icc 1 N, Real.exp (-(n : ℝ) * x)
        ≤ (1 - (Real.exp (-x)) ^ (N + 1)) / (1 - Real.exp (-x)) := hle
      _ ≤ 1 / (1 - Real.exp (-x)) := div_le_div_of_nonneg_right hnum (sub_pos.mpr hlt1).le
      _ = (1 - Real.exp (-x))⁻¹ := one_div _
  calc ∑ n ∈ Finset.Icc 1 N, Real.exp (-(n : ℝ) * x)
      ≤ (1 - Real.exp (-x))⁻¹ := hgeom
    _ ≤ (x / 2)⁻¹ := inv_anti₀ (by positivity) h1
    _ = 2 / x := by field_simp [hx0.ne']

/-- Elementary weighted geometric bound: for `0 < x ≤ 1`, `∑_{n=1}^N n e^{-n x} ≤ 8 / x^2`. -/
lemma sum_Icc_mul_exp_neg_le (N : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.exp (-(n : ℝ) * x) ≤ 8 / x ^ 2 := by
  have hterm : ∀ n : ℕ, (n : ℝ) * Real.exp (-(n : ℝ) * x) ≤ (2 / x) * Real.exp (-(n : ℝ) * (x / 2)) := by
    intro n
    have h1 : (n : ℝ) * (x / 2) ≤ Real.exp ((n : ℝ) * (x / 2)) := by
      linarith [Real.add_one_le_exp ((n : ℝ) * (x / 2))]
    have h2 : (n : ℝ) * Real.exp (-(n : ℝ) * (x / 2)) ≤ 2 / x := by
      rw [show -(n : ℝ) * (x / 2) = -((n : ℝ) * (x / 2)) by ring, Real.exp_neg]
      have hpos : 0 < Real.exp ((n : ℝ) * (x / 2)) := Real.exp_pos _
      rw [← div_eq_mul_inv, div_le_div_iff₀ hpos hx0]
      nlinarith
    have hexp : Real.exp (-(n : ℝ) * x) = Real.exp (-(n : ℝ) * (x / 2)) * Real.exp (-(n : ℝ) * (x / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  calc ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.exp (-(n : ℝ) * x)
      ≤ ∑ n ∈ Finset.Icc 1 N, (2 / x) * Real.exp (-(n : ℝ) * (x / 2)) :=
        Finset.sum_le_sum fun n _ => hterm n
    _ = (2 / x) * ∑ n ∈ Finset.Icc 1 N, Real.exp (-(n : ℝ) * (x / 2)) := by rw [← Finset.mul_sum]
    _ ≤ (2 / x) * (2 / (x / 2)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_exp_neg_le N (by positivity) (by linarith)) (by positivity)
    _ = 8 / x ^ 2 := by field_simp [hx0.ne']; ring

/-- Elementary weighted log-decay bound: for `0 < x ≤ 1 / 4`,
`∑_{n=2}^N (n / (log n)^2) e^{-n x} ≤ 48 / (x^2 * (log (1 / x))^2)`. -/
lemma sum_Icc_mul_div_log_sq_exp_neg_le (N : ℕ) {x : ℝ} (hx0 : 0 < x) (hx4 : x ≤ 1 / 4) :
    ∑ n ∈ Finset.Icc 2 N, ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * x) ≤
      48 / (x ^ 2 * (Real.log (1 / x)) ^ 2) := by
  have hx1 : x ≤ 1 := by linarith
  have hlogx_pos : 0 < Real.log (1 / x) := Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hx0 |>.mpr (by linarith))
  set M : ℕ := Nat.floor (1 / Real.sqrt x)
  have hsplit : ∑ n ∈ Finset.Icc 2 N, ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * x) =
      (∑ n ∈ (Finset.Icc 2 N).filter (fun n => n ≤ M),
          ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * x)) +
      (∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ n ≤ M),
          ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * x)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlow : ∑ n ∈ (Finset.Icc 2 N).filter (fun n => n ≤ M),
      ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * x) ≤
      16 / (x ^ 2 * (Real.log (1 / x)) ^ 2) := by
    have hcard : ((Finset.Icc 2 N).filter (fun n => n ≤ M)).card ≤ M := by
      calc ((Finset.Icc 2 N).filter (fun n => n ≤ M)).card
          ≤ (Finset.Icc 1 M).card := Finset.card_le_card (fun n hn => by
            simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega)
        _ = M := by simp
    have hterm_le : ∀ n ∈ (Finset.Icc 2 N).filter (fun n => n ≤ M),
        ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * x) ≤ 4 / Real.sqrt x := by
      intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hnM : n ≤ M := (Finset.mem_filter.mp hn).2
      have hlogn : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
        hlog2_ge.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
      have hsq : (1 / 4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      have hn_le : (n : ℝ) ≤ 1 / Real.sqrt x :=
        (by exact_mod_cast hnM : (n : ℝ) ≤ (M : ℝ)).trans (Nat.floor_le (by positivity))
      have hexp1 : Real.exp (-(n : ℝ) * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * x)
          ≤ ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hexp1 (div_nonneg (Nat.cast_nonneg n) (sq_nonneg _))
        _ = (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := mul_one _
        _ ≤ (1 / Real.sqrt x) / (1 / 4 : ℝ) :=
            div_le_div₀ (by positivity) hn_le (by norm_num) hsq
        _ = 4 / Real.sqrt x := by ring
    have hM_le : (M : ℝ) ≤ 1 / Real.sqrt x := Nat.floor_le (by positivity)
    have hxlog : x * (Real.log (1 / x)) ^ 2 ≤ 4 := by
      have hu : 0 ≤ Real.log (1 / x) := hlogx_pos.le
      have h1 : (Real.log (1 / x)) ^ 2 / 2 ≤ Real.exp (Real.log (1 / x)) := by
        have := Real.pow_div_factorial_le_exp (Real.log (1 / x)) hu 2
        simpa [Nat.factorial] using this
      rw [Real.exp_log (by positivity)] at h1
      have : x * ((Real.log (1 / x)) ^ 2 / 2) ≤ x * (1 / x) := mul_le_mul_of_nonneg_left h1 hx0.le
      rw [mul_one_div_cancel hx0.ne'] at this
      linarith
    calc ∑ n ∈ (Finset.Icc 2 N).filter (fun n => n ≤ M),
          ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * x)
        ≤ ∑ _n ∈ (Finset.Icc 2 N).filter (fun n => n ≤ M), (4 / Real.sqrt x) :=
          Finset.sum_le_sum hterm_le
      _ = (((Finset.Icc 2 N).filter (fun n => n ≤ M)).card : ℝ) * (4 / Real.sqrt x) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * (4 / Real.sqrt x) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ (1 / Real.sqrt x) * (4 / Real.sqrt x) :=
          mul_le_mul_of_nonneg_right hM_le (by positivity)
      _ = 4 / x := by
          have : (1 / Real.sqrt x) * (4 / Real.sqrt x) = 4 / (Real.sqrt x * Real.sqrt x) := by ring
          rw [this, Real.mul_self_sqrt hx0.le]
      _ ≤ 16 / (x ^ 2 * (Real.log (1 / x)) ^ 2) := by
          rw [div_le_div_iff₀ hx0 (by positivity)]
          nlinarith
  have hhigh : ∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ n ≤ M),
      ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * x) ≤
      32 / (x ^ 2 * (Real.log (1 / x)) ^ 2) := by
    have hterm_le : ∀ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ n ≤ M),
        ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * x) ≤
        (4 / (Real.log (1 / x)) ^ 2) * ((n : ℝ) * Real.exp (-(n : ℝ) * x)) := by
      intro n hn
      have hnM : M < n := Nat.lt_of_not_le (Finset.mem_filter.mp hn).2
      have hn_ge : 1 / Real.sqrt x ≤ (n : ℝ) :=
        (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hnM)
      have hlog_ge : (1 / 2 : ℝ) * Real.log (1 / x) ≤ Real.log (n : ℝ) := by
        have h1 : Real.log (1 / Real.sqrt x) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by positivity) hn_ge
        have h2 : Real.log (1 / Real.sqrt x) = (1 / 2 : ℝ) * Real.log (1 / x) := by
          simp only [one_div, Real.log_inv, Real.log_sqrt hx0.le]; ring
        linarith
      have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
      have hsq : (1 / 4 : ℝ) * (Real.log (1 / x)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      have hinv : 1 / (Real.log (n : ℝ)) ^ 2 ≤ 4 / (Real.log (1 / x)) ^ 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) (sq_pos_of_pos hlogx_pos)]
        linarith
      calc ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * x)
          = (1 / (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) * Real.exp (-(n : ℝ) * x)) := by ring
        _ ≤ (4 / (Real.log (1 / x)) ^ 2) * ((n : ℝ) * Real.exp (-(n : ℝ) * x)) :=
            mul_le_mul_of_nonneg_right hinv (by positivity)
    calc ∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ n ≤ M),
          ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * x)
        ≤ ∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ n ≤ M),
            (4 / (Real.log (1 / x)) ^ 2) * ((n : ℝ) * Real.exp (-(n : ℝ) * x)) :=
          Finset.sum_le_sum hterm_le
      _ = (4 / (Real.log (1 / x)) ^ 2) *
            ∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ n ≤ M), (n : ℝ) * Real.exp (-(n : ℝ) * x) := by
          rw [← Finset.mul_sum]
      _ ≤ (4 / (Real.log (1 / x)) ^ 2) *
            ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.exp (-(n : ℝ) * x) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_)
            (fun n _ _ => by positivity)) (by positivity)
          simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega
      _ ≤ (4 / (Real.log (1 / x)) ^ 2) * (8 / x ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_Icc_mul_exp_neg_le N hx0 hx1) (by positivity)
      _ = 32 / (x ^ 2 * (Real.log (1 / x)) ^ 2) := by ring
  calc ∑ n ∈ (Finset.Icc 2 N).filter (fun n => n ≤ M),
          ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * x) +
        ∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ n ≤ M),
          ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * x)
      ≤ 16 / (x ^ 2 * (Real.log (1 / x)) ^ 2) + 32 / (x ^ 2 * (Real.log (1 / x)) ^ 2) :=
        add_le_add hlow hhigh
    _ = 48 / (x ^ 2 * (Real.log (1 / x)) ^ 2) := by ring

/-- For `z : ℂ` with `0 < z.re` and `‖z‖ ≤ 1 / 2`, `‖(1 - exp(-z)) - z‖ ≤ ‖z‖^2` and
`‖1 - exp(-z)‖ ≥ ‖z‖ / 2`. -/
lemma norm_one_sub_exp_neg_sub_self_le {z : ℂ} (hz_re : 0 ≤ z.re) :
    ‖(1 - Complex.exp (-z)) - z‖ ≤ ‖z‖ ^ 2 := by
  have hftc : ∫ u in (0 : ℝ)..(1 : ℝ), z * (Complex.exp (-(u : ℂ) * z) - 1) =
      (1 - Complex.exp (-z)) - z := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => -Complex.exp (-(x : ℂ) * z) - (x : ℂ) * z)
          (z * (Complex.exp (-(u : ℂ) * z) - 1)) u := by
      intro u _
      have hid : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) u := Complex.ofRealCLM.hasDerivAt
      have h1 : HasDerivAt (fun x : ℝ => -(x : ℂ) * z) (-z) u := by
        simpa using (hid.neg.mul_const z)
      have h2 := h1.cexp.neg.sub (hid.mul_const z)
      have hval : -(Complex.exp (-(u : ℂ) * z) * -z) - 1 * z =
          z * (Complex.exp (-(u : ℂ) * z) - 1) := by ring
      rwa [hval] at h2
    have hint : IntervalIntegrable (fun u : ℝ => z * (Complex.exp (-(u : ℂ) * z) - 1)) volume 0 1 :=
      (continuous_const.mul ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.neg).mul continuous_const)).sub continuous_const)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp; ring
  rw [← hftc]
  have hbd : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ‖z * (Complex.exp (-(u : ℂ) * z) - 1)‖ ≤ ‖z‖ ^ 2 := by
    intro u hu
    rw [norm_mul, ← norm_neg (Complex.exp (-(u : ℂ) * z) - 1), neg_sub]
    have hre : 0 ≤ ((u : ℂ) * z).re := by simp [mul_nonneg hu.1.le hz_re]
    have h1 := norm_one_sub_exp_neg_le hre
    rw [show -((u : ℂ) * z) = -(u : ℂ) * z by ring] at h1
    have h2 : ‖(u : ℂ) * z‖ ≤ ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
      exact mul_le_of_le_one_left (norm_nonneg z) hu.2
    calc ‖z‖ * ‖1 - Complex.exp (-(u : ℂ) * z)‖
        ≤ ‖z‖ * ‖z‖ := mul_le_mul_of_nonneg_left (h1.trans h2) (norm_nonneg z)
      _ = ‖z‖ ^ 2 := (sq ‖z‖).symm
  calc ‖∫ u in (0 : ℝ)..(1 : ℝ), z * (Complex.exp (-(u : ℂ) * z) - 1)‖
      ≤ ‖z‖ ^ 2 * |(1 : ℝ) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu => by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
        exact hbd u hu)
    _ = ‖z‖ ^ 2 := by norm_num

/-- Complex geometric-exponential sum asymptotic: for `0 < z.re` and `‖z‖ ≤ 1 / 2`,
`‖(∑_{n=1}^N e^{-n z}) - 1 / z‖ ≤ 4 + 2 * e^{-N z.re} / z.re`. -/
lemma norm_geom_exp_sub_inv_le (N : ℕ) {z : ℂ} (hz_re : 0 < z.re) (hz_norm : ‖z‖ ≤ 1 / 2) :
    ‖(∑ n ∈ Finset.Icc 1 N, Complex.exp (-(n : ℂ) * z)) - 1 / z‖ ≤
      4 + 2 * Real.exp (-(N : ℝ) * z.re) / z.re := by
  have hz_ne : z ≠ 0 := by intro h; rw [h] at hz_re; simp at hz_re
  have h1sub_ge : ‖z‖ / 2 ≤ ‖1 - Complex.exp (-z)‖ := by
    have htri := norm_sub_norm_le z (1 - Complex.exp (-z))
    have hsub := norm_one_sub_exp_neg_sub_self_le hz_re.le
    rw [norm_sub_rev z] at htri
    nlinarith [norm_nonneg z]
  have h1sub_ne : 1 - Complex.exp (-z) ≠ 0 := by
    intro h; rw [h, norm_zero] at h1sub_ge
    have : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    linarith
  have hgeom : ∑ n ∈ Finset.Icc 1 N, Complex.exp (-(n : ℂ) * z) =
      (Complex.exp (-z) - Complex.exp (-((N + 1 : ℕ) : ℂ) * z)) / (1 - Complex.exp (-z)) := by
    have h1 : ∑ n ∈ Finset.Icc 1 N, Complex.exp (-(n : ℂ) * z) =
        (∑ n ∈ Finset.range (N + 1), (Complex.exp (-z)) ^ n) - 1 := by
      have hIcc : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert (by simp), pow_zero]
      have hcongr : ∑ n ∈ Finset.Icc 1 N, Complex.exp (-(n : ℂ) * z) =
          ∑ n ∈ Finset.Icc 1 N, (Complex.exp (-z)) ^ n := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← Complex.exp_nat_mul]; congr 1; ring
      rw [hcongr]; ring
    rw [h1, geom_sum_eq (by intro h; apply h1sub_ne; rw [h, sub_self])]
    have hpow : (Complex.exp (-z)) ^ (N + 1) = Complex.exp (-((N + 1 : ℕ) : ℂ) * z) := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    rw [hpow]
    have hne' : Complex.exp (-z) - 1 ≠ 0 := by intro h; apply h1sub_ne; linear_combination -h
    field_simp [hne', h1sub_ne]
    ring
  rw [hgeom]
  have hsplit : (Complex.exp (-z) - Complex.exp (-((N + 1 : ℕ) : ℂ) * z)) / (1 - Complex.exp (-z)) - 1 / z =
      (z * Complex.exp (-z) - (1 - Complex.exp (-z))) / (z * (1 - Complex.exp (-z))) -
      Complex.exp (-((N + 1 : ℕ) : ℂ) * z) / (1 - Complex.exp (-z)) := by
    field_simp [hz_ne, h1sub_ne]; ring
  rw [hsplit]
  have hterm1 : ‖(z * Complex.exp (-z) - (1 - Complex.exp (-z))) / (z * (1 - Complex.exp (-z)))‖ ≤ 4 := by
    rw [norm_div, norm_mul]
    have hnum : ‖z * Complex.exp (-z) - (1 - Complex.exp (-z))‖ ≤ 2 * ‖z‖ ^ 2 := by
      have heq : z * Complex.exp (-z) - (1 - Complex.exp (-z)) =
          -z * (1 - Complex.exp (-z)) - ((1 - Complex.exp (-z)) - z) := by ring
      rw [heq]
      calc ‖-z * (1 - Complex.exp (-z)) - ((1 - Complex.exp (-z)) - z)‖
          ≤ ‖-z * (1 - Complex.exp (-z))‖ + ‖(1 - Complex.exp (-z)) - z‖ := norm_sub_le _ _
        _ ≤ ‖z‖ * ‖z‖ + ‖z‖ ^ 2 := by
            rw [norm_mul, norm_neg]
            exact add_le_add (mul_le_mul_of_nonneg_left (norm_one_sub_exp_neg_le hz_re.le) (norm_nonneg z))
              (norm_one_sub_exp_neg_sub_self_le hz_re.le)
        _ = 2 * ‖z‖ ^ 2 := by ring
    have hden : ‖z‖ ^ 2 / 2 ≤ ‖z‖ * ‖1 - Complex.exp (-z)‖ := by
      calc ‖z‖ ^ 2 / 2 = ‖z‖ * (‖z‖ / 2) := by ring
        _ ≤ ‖z‖ * ‖1 - Complex.exp (-z)‖ := mul_le_mul_of_nonneg_left h1sub_ge (norm_nonneg z)
    have hden_pos : 0 < ‖z‖ ^ 2 / 2 := by have : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne; positivity
    calc ‖z * Complex.exp (-z) - (1 - Complex.exp (-z))‖ / (‖z‖ * ‖1 - Complex.exp (-z)‖)
        ≤ (2 * ‖z‖ ^ 2) / (‖z‖ ^ 2 / 2) := div_le_div₀ (by positivity) hnum hden_pos hden
      _ = 4 := by field_simp [(norm_pos_iff.mpr hz_ne).ne']; ring
  have hterm2 : ‖Complex.exp (-((N + 1 : ℕ) : ℂ) * z) / (1 - Complex.exp (-z))‖ ≤
      2 * Real.exp (-(N : ℝ) * z.re) / z.re := by
    rw [norm_div, Complex.norm_exp]
    have hre : (-((N + 1 : ℕ) : ℂ) * z).re = -((N : ℝ) + 1) * z.re := by push_cast; simp
    rw [hre]
    have hexp_le : Real.exp (-((N : ℝ) + 1) * z.re) ≤ Real.exp (-(N : ℝ) * z.re) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hre_le : z.re / 2 ≤ ‖1 - Complex.exp (-z)‖ := by
      have : z.re ≤ ‖z‖ := (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
      linarith
    calc Real.exp (-((N : ℝ) + 1) * z.re) / ‖1 - Complex.exp (-z)‖
        ≤ Real.exp (-(N : ℝ) * z.re) / (z.re / 2) :=
          div_le_div₀ (Real.exp_pos _).le hexp_le (by positivity) hre_le
      _ = 2 * Real.exp (-(N : ℝ) * z.re) / z.re := by field_simp [hz_re.ne']
  exact (norm_sub_le _ _).trans (add_le_add hterm1 hterm2)

/-- Step identity for `chebyshevTheta` at integers `n ≥ 2`. -/
lemma chebyshevTheta_step_two {n : ℕ} (hn : 2 ≤ n) :
    chebyshevTheta (n : ℝ) - chebyshevTheta (((n - 1 : ℕ) : ℝ)) =
      if n.Prime then Real.log (n : ℝ) else 0 := by
  unfold chebyshevTheta
  rw [Nat.floor_natCast, Nat.floor_natCast]
  have hrange : Finset.range (n + 1) = insert n (Finset.range n) := Finset.range_add_one
  have hsub : n - 1 + 1 = n := by omega
  rw [hrange, hsub, Finset.filter_insert]
  by_cases hp : n.Prime
  · rw [if_pos hp, Finset.sum_insert (by simp), if_pos hp]
    ring
  · rw [if_neg hp, sub_self, if_neg hp]

/-- Complex-sector asymptotic for `S₂(N, z) = ∑_{2 ≤ p ≤ N} (log p) e^{-p z}` from `pnt_effective`:
for `2 ≤ N`, `0 < z.re ≤ 1 / 4`, `‖z‖ ≤ 1 / 2`, and `‖z‖ ≤ M * z.re` (`1 ≤ M`),
`‖S₂(N, z) - 1 / z‖ ≤ C * M * (1 / (z.re * (log (1 / z.re))^2) + N * e^{-N z.re} + e^{-N z.re} / z.re)`. -/
theorem norm_primeLogExpSum_sub_inv_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 2 ≤ N → ∀ {z : ℂ} {M : ℝ},
      0 < z.re → z.re ≤ 1 / 4 → ‖z‖ ≤ 1 / 2 → 1 ≤ M → ‖z‖ ≤ M * z.re →
      ‖(∑ n ∈ Finset.Icc 2 N,
          (if n.Prime then (Real.log (n : ℝ) : ℂ) * Complex.exp (-(n : ℂ) * z) else 0)) - 1 / z‖ ≤
        C * M * (1 / (z.re * (Real.log (1 / z.re)) ^ 2) + (N : ℝ) * Real.exp (-(N : ℝ) * z.re) +
          Real.exp (-(N : ℝ) * z.re) / z.re) := by
  obtain ⟨Cθ, hCθ, hθ_bd⟩ := chebyshevTheta_sub_self_div_log_sq_le
  refine ⟨48 * Cθ + 28, by positivity, fun {N} hN {z} {M} hz_re hz4 hz_norm hM1 hzM => ?_⟩
  let b : ℕ → ℂ := fun n => Complex.exp (-(n : ℂ) * z)
  have hθ1 : (chebyshevTheta ((1 : ℕ) : ℝ) : ℂ) = 0 := by
    unfold chebyshevTheta; norm_num
    have : (Finset.range 2).filter Nat.Prime = ∅ := by decide
    simp [this]
  have habel := abel_sum_Icc_two hN (fun n => (chebyshevTheta (n : ℝ) : ℂ)) b hθ1
  have hLHS : ∑ n ∈ Finset.Icc 2 N,
      (if n.Prime then (Real.log (n : ℝ) : ℂ) * Complex.exp (-(n : ℂ) * z) else 0) =
      ∑ n ∈ Finset.Icc 2 N,
        ((chebyshevTheta (n : ℝ) : ℂ) - (chebyshevTheta ((n - 1 : ℕ) : ℝ) : ℂ)) * b n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [← Complex.ofReal_sub, chebyshevTheta_step_two hn2]
    by_cases hp : n.Prime <;> simp [hp, b]
  rw [hLHS, habel]
  -- Split `θ(n) = (n - 1) + (θ(n) - n + 1)` so main part is `∑_{n=2}^N b n` via `abel_sum_Icc_two`!
  have hmain_abel : ∑ n ∈ Finset.Icc 2 N, b n =
      ((N - 1 : ℕ) : ℂ) * b N + ∑ n ∈ Finset.Icc 2 (N - 1), ((n - 1 : ℕ) : ℂ) * (b n - b (n + 1)) := by
    have h := abel_sum_Icc_two hN (fun n => ((n - 1 : ℕ) : ℂ)) b (by simp)
    rw [← h]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hsub : ((n - 1 : ℕ) : ℂ) - ((n - 1 - 1 : ℕ) : ℂ) = 1 := by
      have : n - 1 = (n - 1 - 1) + 1 := by omega
      rw [this]; push_cast; ring
    rw [hsub, one_mul]
  have hdiff : ((chebyshevTheta (N : ℝ) : ℂ) * b N +
        ∑ n ∈ Finset.Icc 2 (N - 1), (chebyshevTheta (n : ℝ) : ℂ) * (b n - b (n + 1))) - 1 / z =
      ((∑ n ∈ Finset.Icc 1 N, b n) - 1 / z) - b 1 +
      ((chebyshevTheta (N : ℝ) - (N : ℝ) + 1 : ℝ) : ℂ) * b N +
      ∑ n ∈ Finset.Icc 2 (N - 1),
        ((chebyshevTheta (n : ℝ) - (n : ℝ) + 1 : ℝ) : ℂ) * (b n - b (n + 1)) := by
    have hIcc1 : ∑ n ∈ Finset.Icc 1 N, b n = b 1 + ∑ n ∈ Finset.Icc 2 N, b n := by
      have : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, Finset.sum_insert (by simp)]
    rw [hIcc1, hmain_abel]
    have hNcast : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by
      have : (N : ℕ) = (N - 1) + 1 := by omega
      conv_rhs => rw [this]
      push_cast; ring
    have hsum_sub : ∑ n ∈ Finset.Icc 2 (N - 1), (chebyshevTheta (n : ℝ) : ℂ) * (b n - b (n + 1)) -
        ∑ n ∈ Finset.Icc 2 (N - 1), ((n - 1 : ℕ) : ℂ) * (b n - b (n + 1)) =
        ∑ n ∈ Finset.Icc 2 (N - 1),
          ((chebyshevTheta (n : ℝ) - (n : ℝ) + 1 : ℝ) : ℂ) * (b n - b (n + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hncast : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
        have : n = (n - 1) + 1 := by omega
        conv_rhs => rw [this]
        push_cast; ring
      rw [hncast]; push_cast; ring
    rw [← hsum_sub, hNcast]; push_cast; ring
  rw [hdiff]
  -- Bound each of the 4 terms.
  have hlogx_pos : 0 < Real.log (1 / z.re) :=
    Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hz_re).mpr (by linarith))
  have hxlog : z.re * (Real.log (1 / z.re)) ^ 2 ≤ 4 := by
    have h1 : (Real.log (1 / z.re)) ^ 2 / 2 ≤ Real.exp (Real.log (1 / z.re)) := by
      have := Real.pow_div_factorial_le_exp (Real.log (1 / z.re)) hlogx_pos.le 2
      simpa [Nat.factorial] using this
    rw [Real.exp_log (by positivity)] at h1
    have h2 : z.re * ((Real.log (1 / z.re)) ^ 2 / 2) ≤ z.re * (1 / z.re) :=
      mul_le_mul_of_nonneg_left h1 hz_re.le
    rw [mul_one_div_cancel hz_re.ne'] at h2
    linarith
  have hone_le : (1 : ℝ) ≤ 4 / (z.re * (Real.log (1 / z.re)) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h1_bd : ‖(∑ n ∈ Finset.Icc 1 N, b n) - 1 / z‖ ≤ 4 + 2 * Real.exp (-(N : ℝ) * z.re) / z.re :=
    norm_geom_exp_sub_inv_le N hz_re hz_norm
  have h2_bd : ‖b 1‖ ≤ 1 := by
    dsimp [b]; rw [Complex.norm_exp]; simp only [Nat.cast_one, neg_mul, one_mul, Complex.neg_re]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have h3_bd : ‖((chebyshevTheta (N : ℝ) - (N : ℝ) + 1 : ℝ) : ℂ) * b N‖ ≤
      (4 * Cθ + 1) * (N : ℝ) * Real.exp (-(N : ℝ) * z.re) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hbN : ‖b N‖ = Real.exp (-(N : ℝ) * z.re) := by
      dsimp [b]; rw [Complex.norm_exp]; simp
    rw [hbN]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) :=
      (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
        (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
    have hsq : (1 / 4 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
    have hE : |chebyshevTheta (N : ℝ) - (N : ℝ)| ≤ 4 * Cθ * (N : ℝ) := by
      calc |chebyshevTheta (N : ℝ) - (N : ℝ)|
          ≤ Cθ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := hθ_bd N hN
        _ ≤ Cθ * (N : ℝ) / (1 / 4 : ℝ) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hsq
        _ = 4 * Cθ * (N : ℝ) := by ring
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have htri : |chebyshevTheta (N : ℝ) - (N : ℝ) + 1| ≤ (4 * Cθ + 1) * (N : ℝ) := by
      calc |chebyshevTheta (N : ℝ) - (N : ℝ) + 1|
          ≤ |chebyshevTheta (N : ℝ) - (N : ℝ)| + 1 := by simpa using abs_add_le _ (1 : ℝ)
        _ ≤ 4 * Cθ * (N : ℝ) + (N : ℝ) := by linarith
        _ = (4 * Cθ + 1) * (N : ℝ) := by ring
    exact mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
  have h4_bd : ‖∑ n ∈ Finset.Icc 2 (N - 1),
      ((chebyshevTheta (n : ℝ) - (n : ℝ) + 1 : ℝ) : ℂ) * (b n - b (n + 1))‖ ≤
      (48 * Cθ + 8) * M / (z.re * (Real.log (1 / z.re)) ^ 2) := by
    have hstep_bd : ∀ n ∈ Finset.Icc 2 (N - 1),
        ‖((chebyshevTheta (n : ℝ) - (n : ℝ) + 1 : ℝ) : ℂ) * (b n - b (n + 1))‖ ≤
          ‖z‖ * (Cθ * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * z.re) +
            Real.exp (-(n : ℝ) * z.re)) := by
      intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hbn : ‖b n - b (n + 1)‖ ≤ ‖z‖ * Real.exp (-(n : ℝ) * z.re) := by
        have heq : b n - b (n + 1) = b n * (1 - Complex.exp (-z)) := by
          dsimp [b]; rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
        rw [heq, norm_mul]
        have hbn' : ‖b n‖ = Real.exp (-(n : ℝ) * z.re) := by dsimp [b]; rw [Complex.norm_exp]; simp
        rw [hbn', mul_comm]
        exact mul_le_mul_of_nonneg_right (norm_one_sub_exp_neg_le hz_re.le) (Real.exp_pos _).le
      have hE : |chebyshevTheta (n : ℝ) - (n : ℝ) + 1| ≤ Cθ * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) + 1 := by
        calc |chebyshevTheta (n : ℝ) - (n : ℝ) + 1|
            ≤ |chebyshevTheta (n : ℝ) - (n : ℝ)| + 1 := by simpa using abs_add_le _ (1 : ℝ)
          _ ≤ Cθ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 + 1 := by linarith [hθ_bd n hn2]
          _ = Cθ * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) + 1 := by ring
      calc |chebyshevTheta (n : ℝ) - (n : ℝ) + 1| * ‖b n - b (n + 1)‖
          ≤ (Cθ * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) + 1) * (‖z‖ * Real.exp (-(n : ℝ) * z.re)) :=
            mul_le_mul hE hbn (norm_nonneg _) (by positivity)
        _ = ‖z‖ * (Cθ * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * z.re) +
              Real.exp (-(n : ℝ) * z.re)) := by ring
    have hsum1 : ∑ n ∈ Finset.Icc 2 (N - 1),
        ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * z.re) ≤
        48 / (z.re ^ 2 * (Real.log (1 / z.re)) ^ 2) := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun n _ _ => by positivity))
        (sum_Icc_mul_div_log_sq_exp_neg_le N hz_re hz4)
      simp only [Finset.mem_Icc] at hn ⊢; omega
    have hsum2 : ∑ n ∈ Finset.Icc 2 (N - 1), Real.exp (-(n : ℝ) * z.re) ≤ 2 / z.re := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun n _ _ => (Real.exp_pos _).le))
        (sum_Icc_exp_neg_le N hz_re (by linarith))
      simp only [Finset.mem_Icc] at hn ⊢; omega
    have h2_le : 2 / z.re ≤ 8 / (z.re ^ 2 * (Real.log (1 / z.re)) ^ 2) := by
      rw [div_le_div_iff₀ hz_re (by positivity)]
      nlinarith
    calc ‖∑ n ∈ Finset.Icc 2 (N - 1),
            ((chebyshevTheta (n : ℝ) - (n : ℝ) + 1 : ℝ) : ℂ) * (b n - b (n + 1))‖
        ≤ ∑ n ∈ Finset.Icc 2 (N - 1),
            ‖((chebyshevTheta (n : ℝ) - (n : ℝ) + 1 : ℝ) : ℂ) * (b n - b (n + 1))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 2 (N - 1),
            ‖z‖ * (Cθ * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * z.re) +
              Real.exp (-(n : ℝ) * z.re)) := Finset.sum_le_sum hstep_bd
      _ = ‖z‖ * (Cθ * (∑ n ∈ Finset.Icc 2 (N - 1),
              ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * z.re)) +
            ∑ n ∈ Finset.Icc 2 (N - 1), Real.exp (-(n : ℝ) * z.re)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          congr 1; congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => by ring
      _ ≤ (M * z.re) * (Cθ * (48 / (z.re ^ 2 * (Real.log (1 / z.re)) ^ 2)) +
            8 / (z.re ^ 2 * (Real.log (1 / z.re)) ^ 2)) :=
          mul_le_mul hzM (add_le_add (mul_le_mul_of_nonneg_left hsum1 hCθ.le) (hsum2.trans h2_le))
            (by positivity) (by positivity)
      _ = (48 * Cθ + 8) * M / (z.re * (Real.log (1 / z.re)) ^ 2) := by
          field_simp [hz_re.ne', hlogx_pos.ne']
  -- Combine all 4 bounds!
  set A : ℝ := 1 / (z.re * (Real.log (1 / z.re)) ^ 2)
  set B : ℝ := (N : ℝ) * Real.exp (-(N : ℝ) * z.re)
  set D : ℝ := Real.exp (-(N : ℝ) * z.re) / z.re
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hD_nn : 0 ≤ D := by positivity
  have htri : ‖((∑ n ∈ Finset.Icc 1 N, b n) - 1 / z) - b 1 +
        ((chebyshevTheta (N : ℝ) - (N : ℝ) + 1 : ℝ) : ℂ) * b N +
        ∑ n ∈ Finset.Icc 2 (N - 1),
          ((chebyshevTheta (n : ℝ) - (n : ℝ) + 1 : ℝ) : ℂ) * (b n - b (n + 1))‖ ≤
      ‖(∑ n ∈ Finset.Icc 1 N, b n) - 1 / z‖ + ‖b 1‖ +
      ‖((chebyshevTheta (N : ℝ) - (N : ℝ) + 1 : ℝ) : ℂ) * b N‖ +
      ‖∑ n ∈ Finset.Icc 2 (N - 1),
          ((chebyshevTheta (n : ℝ) - (n : ℝ) + 1 : ℝ) : ℂ) * (b n - b (n + 1))‖ := by
    have t1 := norm_add_le (((∑ n ∈ Finset.Icc 1 N, b n) - 1 / z) - b 1 +
        ((chebyshevTheta (N : ℝ) - (N : ℝ) + 1 : ℝ) : ℂ) * b N)
      (∑ n ∈ Finset.Icc 2 (N - 1), ((chebyshevTheta (n : ℝ) - (n : ℝ) + 1 : ℝ) : ℂ) * (b n - b (n + 1)))
    have t2 := norm_add_le (((∑ n ∈ Finset.Icc 1 N, b n) - 1 / z) - b 1)
      (((chebyshevTheta (N : ℝ) - (N : ℝ) + 1 : ℝ) : ℂ) * b N)
    have t3 := norm_sub_le ((∑ n ∈ Finset.Icc 1 N, b n) - 1 / z) (b 1)
    linarith
  have h1_le_4A : (1 : ℝ) ≤ 4 * A := by
    dsimp [A]; rw [mul_one_div]; exact hone_le
  have h1_bd' : ‖(∑ n ∈ Finset.Icc 1 N, b n) - 1 / z‖ ≤ 4 + 2 * D := by
    simpa [D, mul_div_assoc] using h1_bd
  have h3_bd' : ‖((chebyshevTheta (N : ℝ) - (N : ℝ) + 1 : ℝ) : ℂ) * b N‖ ≤ (4 * Cθ + 1) * B := by
    dsimp [B]; linarith
  have h4_bd' : ‖∑ n ∈ Finset.Icc 2 (N - 1),
      ((chebyshevTheta (n : ℝ) - (n : ℝ) + 1 : ℝ) : ℂ) * (b n - b (n + 1))‖ ≤ (48 * Cθ + 8) * M * A := by
    have h4' : (48 * Cθ + 8) * M / (z.re * (Real.log (1 / z.re)) ^ 2) = (48 * Cθ + 8) * M * A := by
      dsimp [A]; ring
    linarith
  calc ‖((∑ n ∈ Finset.Icc 1 N, b n) - 1 / z) - b 1 +
          ((chebyshevTheta (N : ℝ) - (N : ℝ) + 1 : ℝ) : ℂ) * b N +
          ∑ n ∈ Finset.Icc 2 (N - 1),
            ((chebyshevTheta (n : ℝ) - (n : ℝ) + 1 : ℝ) : ℂ) * (b n - b (n + 1))‖
      ≤ (4 + 2 * D) + 1 + (4 * Cθ + 1) * B + (48 * Cθ + 8) * M * A := by linarith
    _ ≤ (20 * A + 2 * D) + (4 * Cθ + 1) * B + (48 * Cθ + 8) * M * A := by linarith
    _ ≤ (48 * Cθ + 28) * M * A + (48 * Cθ + 28) * M * B + (48 * Cθ + 28) * M * D := by
        have hMA : 20 * A ≤ 20 * M * A := by nlinarith
        have hMB : (4 * Cθ + 1) * B ≤ (48 * Cθ + 28) * M * B := by
          have : 4 * Cθ + 1 ≤ (48 * Cθ + 28) * M := by nlinarith
          exact mul_le_mul_of_nonneg_right this hB_nn
        have hMD : 2 * D ≤ (48 * Cθ + 28) * M * D := by
          have : 2 ≤ (48 * Cθ + 28) * M := by nlinarith
          exact mul_le_mul_of_nonneg_right this hD_nn
        linarith
    _ = (48 * Cθ + 28) * M * (A + B + D) := by ring

/-- Elementary bound `|Real.log u| ≤ 2 * (u + 1 / Real.sqrt u)` for `u > 0`. -/
lemma abs_log_le_two_mul_add_inv_sqrt {u : ℝ} (hu : 0 < u) :
    |Real.log u| ≤ 2 * (u + 1 / Real.sqrt u) := by
  by_cases h1 : 1 ≤ u
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    have hlog : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu).trans (by linarith)
    have hnn : 0 ≤ 1 / Real.sqrt u := by positivity
    linarith
  · push_neg at h1
    rw [abs_of_nonpos (Real.log_nonpos hu.le h1.le)]
    have hlog : -Real.log u = 2 * Real.log (1 / Real.sqrt u) := by
      rw [one_div, Real.log_inv, Real.log_sqrt hu.le]; ring
    rw [hlog]
    have h2 : Real.log (1 / Real.sqrt u) ≤ 1 / Real.sqrt u :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    linarith

/-- Elementary bound `∑_{n=1}^N (1 / √n) ≤ 2 √N`. -/
lemma sum_Icc_inv_sqrt_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hstep : 1 / Real.sqrt ((k : ℝ) + 1) ≤ 2 * Real.sqrt ((k : ℝ) + 1) - 2 * Real.sqrt (k : ℝ) := by
      have hsum_pos : 0 < Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ) := by positivity
      have hdiff : (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) = 1 := by
        have hsq1 : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt hk1.le
        have hsq2 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
        nlinarith
      have hle : Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt ((k : ℝ) + 1) := by
        have : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
        linarith
      have h1 : 1 / (2 * Real.sqrt ((k : ℝ) + 1)) ≤ Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have h2 : 1 / Real.sqrt ((k : ℝ) + 1) = 2 * (1 / (2 * Real.sqrt ((k : ℝ) + 1))) := by
        field_simp [(Real.sqrt_pos.mpr hk1).ne']
      linarith
    push_cast
    linarith

/-- Elementary bound `∑_{n=1}^N |log (n * x)| e^{-n x} ≤ 24 / x` for `0 < x ≤ 1`. -/
lemma sum_Icc_abs_log_mul_exp_neg_le (N : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ∑ n ∈ Finset.Icc 1 N, |Real.log ((n : ℝ) * x)| * Real.exp (-(n : ℝ) * x) ≤ 24 / x := by
  have h1 : ∑ n ∈ Finset.Icc 1 N, |Real.log ((n : ℝ) * x)| * Real.exp (-(n : ℝ) * x) ≤
      2 * (x * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.exp (-(n : ℝ) * x)) +
      2 * ∑ n ∈ Finset.Icc 1 N, (1 / Real.sqrt ((n : ℝ) * x)) * Real.exp (-(n : ℝ) * x) := by
    calc ∑ n ∈ Finset.Icc 1 N, |Real.log ((n : ℝ) * x)| * Real.exp (-(n : ℝ) * x)
        ≤ ∑ n ∈ Finset.Icc 1 N,
            (2 * ((n : ℝ) * x + 1 / Real.sqrt ((n : ℝ) * x))) * Real.exp (-(n : ℝ) * x) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          exact mul_le_mul_of_nonneg_right (abs_log_le_two_mul_add_inv_sqrt (mul_pos hn_pos hx0))
            (Real.exp_pos _).le
      _ = 2 * (x * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.exp (-(n : ℝ) * x)) +
          2 * ∑ n ∈ Finset.Icc 1 N, (1 / Real.sqrt ((n : ℝ) * x)) * Real.exp (-(n : ℝ) * x) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ => by ring
  have hpart1 : 2 * (x * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.exp (-(n : ℝ) * x)) ≤ 16 / x := by
    have := sum_Icc_mul_exp_neg_le N hx0 hx1
    have hmul : 2 * (x * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.exp (-(n : ℝ) * x)) ≤ 2 * (x * (8 / x ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this hx0.le) (by norm_num)
    have heq : 2 * (x * (8 / x ^ 2)) = 16 / x := by field_simp [hx0.ne']; ring
    linarith
  have hpart2 : 2 * ∑ n ∈ Finset.Icc 1 N, (1 / Real.sqrt ((n : ℝ) * x)) * Real.exp (-(n : ℝ) * x) ≤ 8 / x := by
    set K : ℕ := Nat.floor (1 / x)
    have hsplit : ∑ n ∈ Finset.Icc 1 N, (1 / Real.sqrt ((n : ℝ) * x)) * Real.exp (-(n : ℝ) * x) =
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≤ K),
            (1 / Real.sqrt ((n : ℝ) * x)) * Real.exp (-(n : ℝ) * x)) +
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n ≤ K),
            (1 / Real.sqrt ((n : ℝ) * x)) * Real.exp (-(n : ℝ) * x)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    have hlow : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≤ K),
        (1 / Real.sqrt ((n : ℝ) * x)) * Real.exp (-(n : ℝ) * x) ≤ 2 / x := by
      calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≤ K),
            (1 / Real.sqrt ((n : ℝ) * x)) * Real.exp (-(n : ℝ) * x)
          ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≤ K), (1 / Real.sqrt x) * (1 / Real.sqrt (n : ℝ)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hexp1 : Real.exp (-(n : ℝ) * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
            rw [Real.sqrt_mul (Nat.cast_nonneg n)]
            calc (1 / (Real.sqrt (n : ℝ) * Real.sqrt x)) * Real.exp (-(n : ℝ) * x)
                ≤ (1 / (Real.sqrt (n : ℝ) * Real.sqrt x)) * 1 :=
                  mul_le_mul_of_nonneg_left hexp1 (by positivity)
              _ = (1 / Real.sqrt x) * (1 / Real.sqrt (n : ℝ)) := by ring
        _ = (1 / Real.sqrt x) * ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≤ K), (1 / Real.sqrt (n : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ (1 / Real.sqrt x) * ∑ n ∈ Finset.Icc 1 K, (1 / Real.sqrt (n : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_)
              (fun n _ _ => by positivity)) (by positivity)
            simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega
        _ ≤ (1 / Real.sqrt x) * (2 * Real.sqrt (K : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_Icc_inv_sqrt_le K) (by positivity)
        _ ≤ (1 / Real.sqrt x) * (2 * Real.sqrt (1 / x)) := by
            gcongr; exact Nat.floor_le (by positivity)
        _ = 2 / x := by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
            have : (1 / Real.sqrt x) * (2 * (1 / Real.sqrt x)) = 2 / (Real.sqrt x * Real.sqrt x) := by ring
            rw [this, Real.mul_self_sqrt hx0.le]
    have hhigh : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n ≤ K),
        (1 / Real.sqrt ((n : ℝ) * x)) * Real.exp (-(n : ℝ) * x) ≤ 2 / x := by
      calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n ≤ K),
            (1 / Real.sqrt ((n : ℝ) * x)) * Real.exp (-(n : ℝ) * x)
          ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n ≤ K), Real.exp (-(n : ℝ) * x) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnK : K < n := Nat.lt_of_not_le (Finset.mem_filter.mp hn).2
            have hn_ge : 1 / x ≤ (n : ℝ) := (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hnK)
            have hnx : 1 ≤ (n : ℝ) * x := by
              have := mul_le_mul_of_nonneg_right hn_ge hx0.le
              rwa [one_div_mul_cancel hx0.ne'] at this
            have hsq : 1 ≤ Real.sqrt ((n : ℝ) * x) := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hnx
            have hinv : 1 / Real.sqrt ((n : ℝ) * x) ≤ 1 := by
              rw [div_le_one (by positivity)]; exact hsq
            simpa using mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
        _ ≤ ∑ n ∈ Finset.Icc 1 N, Real.exp (-(n : ℝ) * x) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => (Real.exp_pos _).le)
        _ ≤ 2 / x := sum_Icc_exp_neg_le N hx0 hx1
    have hsum := add_le_add hlow hhigh
    calc 2 * (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≤ K),
            (1 / Real.sqrt ((n : ℝ) * x)) * Real.exp (-(n : ℝ) * x) +
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n ≤ K),
            (1 / Real.sqrt ((n : ℝ) * x)) * Real.exp (-(n : ℝ) * x))
        ≤ 2 * (2 / x + 2 / x) := mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = 8 / x := by ring
  calc ∑ n ∈ Finset.Icc 1 N, |Real.log ((n : ℝ) * x)| * Real.exp (-(n : ℝ) * x)
      ≤ 2 * (x * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.exp (-(n : ℝ) * x)) +
        2 * ∑ n ∈ Finset.Icc 1 N, (1 / Real.sqrt ((n : ℝ) * x)) * Real.exp (-(n : ℝ) * x) := h1
    _ ≤ 16 / x + 8 / x := add_le_add hpart1 hpart2
    _ = 24 / x := by ring

/-- Complex-sector asymptotic for `∑_{n=2}^N e^{-n z} / log n`:
for `2 ≤ N`, `0 < z.re ≤ 1 / 4`, `‖z‖ ≤ 1 / 4`, `‖z‖ ≤ Real.sqrt z.re`, `1 ≤ M`, `‖z‖ ≤ M * z.re`,
`‖(∑_{n=2}^N e^{-n z} / log n) - 1 / (z * log(1/z))‖ ≤ C * (Real.log M + 1) / (z.re * (log (1 / z.re))^2) + 4 * e^{-N z.re} / z.re`. -/
lemma norm_sum_exp_div_log_sub_inv_log_le {N : ℕ} (hN : 2 ≤ N) {z : ℂ} {M : ℝ}
    (hz_re : 0 < z.re) (hz4 : z.re ≤ 1 / 4) (hz_norm : ‖z‖ ≤ 1 / 4)
    (hz_sqrt : ‖z‖ ≤ Real.sqrt z.re) (hM1 : 1 ≤ M) (hzM : ‖z‖ ≤ M * z.re) :
    ‖(∑ n ∈ Finset.Icc 2 N, Complex.exp (-(n : ℂ) * z) / (Real.log (n : ℝ) : ℂ)) -
        1 / (z * Complex.log (1 / z))‖ ≤
      (320 + 32 * Real.pi + 32 * Real.log M) / (z.re * (Real.log (1 / z.re)) ^ 2) +
        4 * Real.exp (-(N : ℝ) * z.re) / z.re := by
  have hz_ne : z ≠ 0 := by intro h; rw [h] at hz_re; simp at hz_re
  have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hlogx_pos : 0 < Real.log (1 / z.re) :=
    Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hz_re).mpr (by linarith))
  have hlogz_re : (Complex.log (1 / z)).re = Real.log (1 / ‖z‖) := by
    rw [Complex.log_re, norm_div, norm_one]
  have hlogz_ge : (1 / 2 : ℝ) * Real.log (1 / z.re) ≤ Real.log (1 / ‖z‖) := by
    have h1 : 1 / Real.sqrt z.re ≤ 1 / ‖z‖ := one_div_le_one_div_of_le hz_norm_pos hz_sqrt
    have h2 : Real.log (1 / Real.sqrt z.re) ≤ Real.log (1 / ‖z‖) :=
      Real.log_le_log (by positivity) h1
    have h3 : Real.log (1 / Real.sqrt z.re) = (1 / 2 : ℝ) * Real.log (1 / z.re) := by
      simp only [one_div, Real.log_inv, Real.log_sqrt hz_re.le]; ring
    linarith
  have hlogz_ge1 : (1 : ℝ) ≤ Real.log (1 / ‖z‖) := by
    have h4 : (4 : ℝ) ≤ 1 / ‖z‖ := by rw [le_div_iff₀ hz_norm_pos]; linarith
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      have : Real.exp 1 ≤ 4 := (Real.exp_one_lt_d9.trans (by norm_num)).le
      simpa using Real.log_le_log (Real.exp_pos 1) this
    exact hlog4.trans (Real.log_le_log (by norm_num) h4)
  have hlogz_norm_ge : (1 / 2 : ℝ) * Real.log (1 / z.re) ≤ ‖Complex.log (1 / z)‖ :=
    hlogz_ge.trans (by rw [← hlogz_re]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hlogz_ne : Complex.log (1 / z) ≠ 0 := by
    intro h; rw [h, norm_zero] at hlogz_norm_ge; linarith
  -- Split into `(1 / log(1/z)) * ((∑_{n=1}^N e^{-nz}) - 1/z - e^{-z})` + `∑_{n=2}^N (1/log n - 1/log(1/z)) e^{-nz}`.
  have hsplit : (∑ n ∈ Finset.Icc 2 N, Complex.exp (-(n : ℂ) * z) / (Real.log (n : ℝ) : ℂ)) -
        1 / (z * Complex.log (1 / z)) =
      (1 / Complex.log (1 / z)) * (((∑ n ∈ Finset.Icc 1 N, Complex.exp (-(n : ℂ) * z)) - 1 / z) -
        Complex.exp (-z)) +
      ∑ n ∈ Finset.Icc 2 N,
        (1 / (Real.log (n : ℝ) : ℂ) - 1 / Complex.log (1 / z)) * Complex.exp (-(n : ℂ) * z) := by
    have hIcc1 : ∑ n ∈ Finset.Icc 1 N, Complex.exp (-(n : ℂ) * z) =
        Complex.exp (-z) + ∑ n ∈ Finset.Icc 2 N, Complex.exp (-(n : ℂ) * z) := by
      have : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, Finset.sum_insert (by simp)]; simp
    rw [hIcc1, show Complex.exp (-z) + ∑ n ∈ Finset.Icc 2 N, Complex.exp (-(n : ℂ) * z) - 1 / z -
        Complex.exp (-z) = (∑ n ∈ Finset.Icc 2 N, Complex.exp (-(n : ℂ) * z)) - 1 / z by ring,
      mul_sub, Finset.mul_sum]
    have hsum_eq : (∑ n ∈ Finset.Icc 2 N, 1 / Complex.log (1 / z) * Complex.exp (-(n : ℂ) * z)) +
        ∑ n ∈ Finset.Icc 2 N,
          (1 / (Real.log (n : ℝ) : ℂ) - 1 / Complex.log (1 / z)) * Complex.exp (-(n : ℂ) * z) =
        ∑ n ∈ Finset.Icc 2 N, Complex.exp (-(n : ℂ) * z) / (Real.log (n : ℝ) : ℂ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    linear_combination -hsum_eq
  rw [hsplit]
  -- Bound Part 1.
  have hxlog : z.re * (Real.log (1 / z.re)) ^ 2 ≤ 4 := by
    have h1 : (Real.log (1 / z.re)) ^ 2 / 2 ≤ Real.exp (Real.log (1 / z.re)) := by
      have := Real.pow_div_factorial_le_exp (Real.log (1 / z.re)) hlogx_pos.le 2
      simpa [Nat.factorial] using this
    rw [Real.exp_log (by positivity)] at h1
    have h2 : z.re * ((Real.log (1 / z.re)) ^ 2 / 2) ≤ z.re * (1 / z.re) :=
      mul_le_mul_of_nonneg_left h1 hz_re.le
    rw [mul_one_div_cancel hz_re.ne'] at h2; linarith
  have hinv_logz : ‖(1 : ℂ) / Complex.log (1 / z)‖ ≤ 1 := by
    rw [norm_div, norm_one]
    exact div_le_one_of_le₀ (hlogz_ge1.trans (by rw [← hlogz_re]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _)))
      (norm_nonneg _)
  have hpart1 : ‖(1 / Complex.log (1 / z)) *
      (((∑ n ∈ Finset.Icc 1 N, Complex.exp (-(n : ℂ) * z)) - 1 / z) - Complex.exp (-z))‖ ≤
      20 / (z.re * (Real.log (1 / z.re)) ^ 2) + 4 * Real.exp (-(N : ℝ) * z.re) / z.re := by
    rw [norm_mul]
    have hgeom := norm_geom_exp_sub_inv_le N hz_re (by linarith)
    have hexp1 : ‖Complex.exp (-z)‖ ≤ 1 := by
      rw [Complex.norm_exp]; simp only [Complex.neg_re]; exact Real.exp_le_one_iff.mpr (by linarith)
    have h5 : (5 : ℝ) ≤ 20 / (z.re * (Real.log (1 / z.re)) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc ‖1 / Complex.log (1 / z)‖ *
          ‖((∑ n ∈ Finset.Icc 1 N, Complex.exp (-(n : ℂ) * z)) - 1 / z) - Complex.exp (-z)‖
        ≤ 1 * (4 + 2 * Real.exp (-(N : ℝ) * z.re) / z.re + 1) :=
          mul_le_mul hinv_logz ((norm_sub_le _ _).trans (add_le_add hgeom hexp1)) (norm_nonneg _) zero_le_one
      _ ≤ 20 / (z.re * (Real.log (1 / z.re)) ^ 2) + 4 * Real.exp (-(N : ℝ) * z.re) / z.re := by
          have hexp_le : 2 * Real.exp (-(N : ℝ) * z.re) / z.re ≤ 4 * Real.exp (-(N : ℝ) * z.re) / z.re := by
            apply div_le_div_of_nonneg_right _ hz_re.le
            linarith [Real.exp_pos (-(N : ℝ) * z.re)]
          linarith
  -- Bound Part 2: `∑_{n=2}^N ‖1/log n - 1/log(1/z)‖ * e^{-n z.re}`.
  have hpart2 : ‖∑ n ∈ Finset.Icc 2 N,
      (1 / (Real.log (n : ℝ) : ℂ) - 1 / Complex.log (1 / z)) * Complex.exp (-(n : ℂ) * z)‖ ≤
      (300 + 32 * Real.pi + 32 * Real.log M) / (z.re * (Real.log (1 / z.re)) ^ 2) := by
    set K : ℕ := Nat.floor (1 / Real.sqrt z.re)
    have htri : ‖∑ n ∈ Finset.Icc 2 N,
        (1 / (Real.log (n : ℝ) : ℂ) - 1 / Complex.log (1 / z)) * Complex.exp (-(n : ℂ) * z)‖ ≤
        ∑ n ∈ Finset.Icc 2 N,
          ‖1 / (Real.log (n : ℝ) : ℂ) - 1 / Complex.log (1 / z)‖ * Real.exp (-(n : ℝ) * z.re) := by
      calc ‖∑ n ∈ Finset.Icc 2 N, _‖
          ≤ ∑ n ∈ Finset.Icc 2 N, ‖(1 / (Real.log (n : ℝ) : ℂ) - 1 / Complex.log (1 / z)) *
              Complex.exp (-(n : ℂ) * z)‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.Icc 2 N,
              ‖1 / (Real.log (n : ℝ) : ℂ) - 1 / Complex.log (1 / z)‖ * Real.exp (-(n : ℝ) * z.re) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [norm_mul, Complex.norm_exp]; simp
    refine htri.trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 N) (fun n => n ≤ K)]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlow : ∑ n ∈ (Finset.Icc 2 N).filter (fun n => n ≤ K),
        ‖1 / (Real.log (n : ℝ) : ℂ) - 1 / Complex.log (1 / z)‖ * Real.exp (-(n : ℝ) * z.re) ≤
        24 / (z.re * (Real.log (1 / z.re)) ^ 2) := by
      have hcard : ((Finset.Icc 2 N).filter (fun n => n ≤ K)).card ≤ K := by
        calc ((Finset.Icc 2 N).filter (fun n => n ≤ K)).card
            ≤ (Finset.Icc 1 K).card := Finset.card_le_card (fun n hn => by
              simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega)
          _ = K := by simp
      have hterm : ∀ n ∈ (Finset.Icc 2 N).filter (fun n => n ≤ K),
          ‖1 / (Real.log (n : ℝ) : ℂ) - 1 / Complex.log (1 / z)‖ * Real.exp (-(n : ℝ) * z.re) ≤ 3 := by
        intro n hn
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
        have hlogn : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
          hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
        have h1 : ‖(1 : ℂ) / (Real.log (n : ℝ) : ℂ)‖ ≤ 2 := by
          rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          rw [div_le_iff₀ (by linarith)]; linarith
        have hexp1 : Real.exp (-(n : ℝ) * z.re) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        calc ‖1 / (Real.log (n : ℝ) : ℂ) - 1 / Complex.log (1 / z)‖ * Real.exp (-(n : ℝ) * z.re)
            ≤ (2 + 1) * 1 := mul_le_mul ((norm_sub_le _ _).trans (add_le_add h1 hinv_logz)) hexp1
              (Real.exp_pos _).le (by norm_num)
          _ = 3 := by norm_num
      have hK_le : (K : ℝ) ≤ 1 / Real.sqrt z.re := Nat.floor_le (by positivity)
      have hsqrt_log : Real.sqrt z.re * (Real.log (1 / z.re)) ^ 2 ≤ 8 := by
        have h1 : Real.log (1 / z.re) = 2 * Real.log (1 / Real.sqrt z.re) := by
          simp only [one_div, Real.log_inv, Real.log_sqrt hz_re.le]; ring
        have hu_nn : 0 ≤ Real.log (1 / Real.sqrt z.re) := by linarith
        have h2 : (Real.log (1 / Real.sqrt z.re)) ^ 2 / 2 ≤ Real.exp (Real.log (1 / Real.sqrt z.re)) := by
          have := Real.pow_div_factorial_le_exp (Real.log (1 / Real.sqrt z.re)) hu_nn 2
          simpa [Nat.factorial] using this
        rw [Real.exp_log (by positivity)] at h2
        have h3 : Real.sqrt z.re * ((Real.log (1 / Real.sqrt z.re)) ^ 2 / 2) ≤
            Real.sqrt z.re * (1 / Real.sqrt z.re) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
        rw [mul_one_div_cancel (Real.sqrt_pos.mpr hz_re).ne'] at h3
        rw [h1]; nlinarith
      have h3_le : 3 * (1 / Real.sqrt z.re) ≤ 24 / (z.re * (Real.log (1 / z.re)) ^ 2) := by
        rw [mul_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hz_re) (by positivity)]
        have hsq : z.re = Real.sqrt z.re * Real.sqrt z.re := (Real.mul_self_sqrt hz_re.le).symm
        calc 3 * (z.re * (Real.log (1 / z.re)) ^ 2)
            = 3 * ((Real.sqrt z.re * Real.sqrt z.re) * (Real.log (1 / z.re)) ^ 2) := by rw [← hsq]
          _ = 3 * Real.sqrt z.re * (Real.sqrt z.re * (Real.log (1 / z.re)) ^ 2) := by ring
          _ ≤ 3 * Real.sqrt z.re * 8 := mul_le_mul_of_nonneg_left hsqrt_log (by positivity)
          _ = 24 * Real.sqrt z.re := by ring
      calc ∑ n ∈ (Finset.Icc 2 N).filter (fun n => n ≤ K), _
          ≤ ∑ _n ∈ (Finset.Icc 2 N).filter (fun n => n ≤ K), (3 : ℝ) := Finset.sum_le_sum hterm
        _ = (((Finset.Icc 2 N).filter (fun n => n ≤ K)).card : ℝ) * 3 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K : ℝ) * 3 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
        _ ≤ (1 / Real.sqrt z.re) * 3 := mul_le_mul_of_nonneg_right hK_le (by norm_num)
        _ ≤ 24 / (z.re * (Real.log (1 / z.re)) ^ 2) := by linarith
    have hhigh : ∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ n ≤ K),
        ‖1 / (Real.log (n : ℝ) : ℂ) - 1 / Complex.log (1 / z)‖ * Real.exp (-(n : ℝ) * z.re) ≤
        (276 + 32 * Real.pi + 32 * Real.log M) / (z.re * (Real.log (1 / z.re)) ^ 2) := by
      have hterm : ∀ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ n ≤ K),
          ‖1 / (Real.log (n : ℝ) : ℂ) - 1 / Complex.log (1 / z)‖ * Real.exp (-(n : ℝ) * z.re) ≤
          (4 / (Real.log (1 / z.re)) ^ 2) *
            ((|Real.log ((n : ℝ) * z.re)| + Real.log M + Real.pi) * Real.exp (-(n : ℝ) * z.re)) := by
        intro n hn
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
        have hnK : K < n := Nat.lt_of_not_le (Finset.mem_filter.mp hn).2
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hn_ge : 1 / Real.sqrt z.re ≤ (n : ℝ) :=
          (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hnK)
        have hlogn_ge : (1 / 2 : ℝ) * Real.log (1 / z.re) ≤ Real.log (n : ℝ) := by
          have h1 : Real.log (1 / Real.sqrt z.re) ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hn_ge
          have h2 : Real.log (1 / Real.sqrt z.re) = (1 / 2 : ℝ) * Real.log (1 / z.re) := by
            simp only [one_div, Real.log_inv, Real.log_sqrt hz_re.le]; ring
          linarith
        have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
        have hlogn_ne : (Real.log (n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogn_pos.ne'
        have hdiff_eq : (1 : ℂ) / (Real.log (n : ℝ) : ℂ) - 1 / Complex.log (1 / z) =
            (Complex.log (1 / z) - (Real.log (n : ℝ) : ℂ)) / ((Real.log (n : ℝ) : ℂ) * Complex.log (1 / z)) := by
          field_simp [hlogn_ne, hlogz_ne]
        rw [hdiff_eq, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogn_pos.le]
        have hnum : ‖Complex.log (1 / z) - (Real.log (n : ℝ) : ℂ)‖ ≤
            |Real.log ((n : ℝ) * z.re)| + Real.log M + Real.pi := by
          have hre_sub : (Complex.log (1 / z) - (Real.log (n : ℝ) : ℂ)).re =
              -Real.log ((n : ℝ) * ‖z‖) := by
            rw [Complex.sub_re, hlogz_re, Complex.ofReal_re, one_div, Real.log_inv,
              Real.log_mul hn_pos.ne' hz_norm_pos.ne']
            ring
          have him_sub : (Complex.log (1 / z) - (Real.log (n : ℝ) : ℂ)).im = (Complex.log (1 / z)).im := by
            rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
          have hnorm_le : ‖Complex.log (1 / z) - (Real.log (n : ℝ) : ℂ)‖ ≤
              |(Complex.log (1 / z) - (Real.log (n : ℝ) : ℂ)).re| +
              |(Complex.log (1 / z) - (Real.log (n : ℝ) : ℂ)).im| :=
            Complex.norm_le_abs_re_add_abs_im _
          have him_le : |(Complex.log (1 / z)).im| ≤ Real.pi := by
            rw [abs_le]
            exact ⟨(Complex.neg_pi_lt_log_im (1 / z)).le, Complex.log_im_le_pi (1 / z)⟩
          have hre_le : |Real.log ((n : ℝ) * ‖z‖)| ≤ |Real.log ((n : ℝ) * z.re)| + Real.log M := by
            have h1 : Real.log ((n : ℝ) * ‖z‖) = Real.log ((n : ℝ) * z.re) + Real.log (‖z‖ / z.re) := by
              rw [← Real.log_mul (mul_pos hn_pos hz_re).ne' (div_pos hz_norm_pos hz_re).ne']
              congr 1; field_simp [hz_re.ne']
            have h2 : 1 ≤ ‖z‖ / z.re := by
              rw [one_le_div hz_re]; exact (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
            have h3 : ‖z‖ / z.re ≤ M := by rwa [div_le_iff₀ hz_re]
            have h4 : |Real.log (‖z‖ / z.re)| ≤ Real.log M := by
              rw [abs_of_nonneg (Real.log_nonneg h2)]
              exact Real.log_le_log (by positivity) h3
            rw [h1]; linarith [abs_add_le (Real.log ((n : ℝ) * z.re)) (Real.log (‖z‖ / z.re))]
          rw [hre_sub, abs_neg, him_sub] at hnorm_le
          linarith
        have hden : (1 / 4 : ℝ) * (Real.log (1 / z.re)) ^ 2 ≤ Real.log (n : ℝ) * ‖Complex.log (1 / z)‖ := by
          have := mul_le_mul hlogn_ge hlogz_norm_ge (by positivity) hlogn_pos.le
          linarith
        have hM_nn' : 0 ≤ Real.log M := Real.log_nonneg hM1
        have hdiv : ‖Complex.log (1 / z) - (Real.log (n : ℝ) : ℂ)‖ /
              (Real.log (n : ℝ) * ‖Complex.log (1 / z)‖) ≤
            (4 / (Real.log (1 / z.re)) ^ 2) * (|Real.log ((n : ℝ) * z.re)| + Real.log M + Real.pi) := by
          have h1 : ‖Complex.log (1 / z) - (Real.log (n : ℝ) : ℂ)‖ /
                (Real.log (n : ℝ) * ‖Complex.log (1 / z)‖) ≤
              (|Real.log ((n : ℝ) * z.re)| + Real.log M + Real.pi) /
                ((1 / 4 : ℝ) * (Real.log (1 / z.re)) ^ 2) :=
            div_le_div₀ (by linarith [abs_nonneg (Real.log ((n : ℝ) * z.re)), Real.pi_pos]) hnum (by positivity) hden
          have h2 : (|Real.log ((n : ℝ) * z.re)| + Real.log M + Real.pi) /
                ((1 / 4 : ℝ) * (Real.log (1 / z.re)) ^ 2) =
              (4 / (Real.log (1 / z.re)) ^ 2) * (|Real.log ((n : ℝ) * z.re)| + Real.log M + Real.pi) := by ring
          linarith
        calc ‖Complex.log (1 / z) - (Real.log (n : ℝ) : ℂ)‖ /
              (Real.log (n : ℝ) * ‖Complex.log (1 / z)‖) * Real.exp (-(n : ℝ) * z.re)
            ≤ (4 / (Real.log (1 / z.re)) ^ 2) * (|Real.log ((n : ℝ) * z.re)| + Real.log M + Real.pi) *
                Real.exp (-(n : ℝ) * z.re) :=
              mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
          _ = (4 / (Real.log (1 / z.re)) ^ 2) *
                ((|Real.log ((n : ℝ) * z.re)| + Real.log M + Real.pi) * Real.exp (-(n : ℝ) * z.re)) := by ring
      have hsub : (Finset.Icc 2 N).filter (fun n => ¬ n ≤ K) ⊆ Finset.Icc 1 N := by
        intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega
      have hsum_log : ∑ n ∈ Finset.Icc 1 N, |Real.log ((n : ℝ) * z.re)| * Real.exp (-(n : ℝ) * z.re) ≤ 24 / z.re :=
        sum_Icc_abs_log_mul_exp_neg_le N hz_re (by linarith)
      have hsum_exp : ∑ n ∈ Finset.Icc 1 N, Real.exp (-(n : ℝ) * z.re) ≤ 2 / z.re :=
        sum_Icc_exp_neg_le N hz_re (by linarith)
      have hM_nn : 0 ≤ Real.log M := Real.log_nonneg hM1
      calc ∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ n ≤ K), _
          ≤ ∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ n ≤ K),
              (4 / (Real.log (1 / z.re)) ^ 2) *
                ((|Real.log ((n : ℝ) * z.re)| + Real.log M + Real.pi) * Real.exp (-(n : ℝ) * z.re)) :=
            Finset.sum_le_sum hterm
        _ = (4 / (Real.log (1 / z.re)) ^ 2) *
              ∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ n ≤ K),
                ((|Real.log ((n : ℝ) * z.re)| + Real.log M + Real.pi) * Real.exp (-(n : ℝ) * z.re)) := by
            rw [← Finset.mul_sum]
        _ ≤ (4 / (Real.log (1 / z.re)) ^ 2) *
              ∑ n ∈ Finset.Icc 1 N,
                ((|Real.log ((n : ℝ) * z.re)| + Real.log M + Real.pi) * Real.exp (-(n : ℝ) * z.re)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun n _ _ => mul_nonneg (by linarith [abs_nonneg (Real.log ((n : ℝ) * z.re)), Real.pi_pos])
                (Real.exp_pos _).le)) (by positivity)
        _ = (4 / (Real.log (1 / z.re)) ^ 2) *
              ((∑ n ∈ Finset.Icc 1 N, |Real.log ((n : ℝ) * z.re)| * Real.exp (-(n : ℝ) * z.re)) +
                (Real.log M + Real.pi) * ∑ n ∈ Finset.Icc 1 N, Real.exp (-(n : ℝ) * z.re)) := by
            congr 1; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun n _ => by ring
        _ ≤ (4 / (Real.log (1 / z.re)) ^ 2) * (24 / z.re + (Real.log M + Real.pi) * (2 / z.re)) := by
            gcongr
        _ = (96 + 8 * Real.pi + 8 * Real.log M) / (z.re * (Real.log (1 / z.re)) ^ 2) := by ring
        _ ≤ (276 + 32 * Real.pi + 32 * Real.log M) / (z.re * (Real.log (1 / z.re)) ^ 2) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            linarith [Real.pi_pos]
    calc ∑ n ∈ (Finset.Icc 2 N).filter (fun n => n ≤ K), _ +
          ∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ n ≤ K), _
        ≤ 24 / (z.re * (Real.log (1 / z.re)) ^ 2) +
          (276 + 32 * Real.pi + 32 * Real.log M) / (z.re * (Real.log (1 / z.re)) ^ 2) :=
          add_le_add hlow hhigh
      _ = (300 + 32 * Real.pi + 32 * Real.log M) / (z.re * (Real.log (1 / z.re)) ^ 2) := by ring
  calc ‖(1 / Complex.log (1 / z)) * (((∑ n ∈ Finset.Icc 1 N, Complex.exp (-(n : ℂ) * z)) - 1 / z) -
          Complex.exp (-z)) +
        ∑ n ∈ Finset.Icc 2 N,
          (1 / (Real.log (n : ℝ) : ℂ) - 1 / Complex.log (1 / z)) * Complex.exp (-(n : ℂ) * z)‖
      ≤ (20 / (z.re * (Real.log (1 / z.re)) ^ 2) + 4 * Real.exp (-(N : ℝ) * z.re) / z.re) +
        (300 + 32 * Real.pi + 32 * Real.log M) / (z.re * (Real.log (1 / z.re)) ^ 2) :=
        (norm_add_le _ _).trans (add_le_add hpart1 hpart2)
    _ = (320 + 32 * Real.pi + 32 * Real.log M) / (z.re * (Real.log (1 / z.re)) ^ 2) +
        4 * Real.exp (-(N : ℝ) * z.re) / z.re := by ring

/-- Elementary bound `∑_{n=2}^N (1 / (log n)^2) e^{-n x} ≤ 40 / (x * (log (1 / x))^2)` for `0 < x ≤ 1 / 4`. -/
lemma sum_Icc_inv_log_sq_exp_neg_le (N : ℕ) {x : ℝ} (hx0 : 0 < x) (hx4 : x ≤ 1 / 4) :
    ∑ n ∈ Finset.Icc 2 N, (1 / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * x) ≤
      40 / (x * (Real.log (1 / x)) ^ 2) := by
  have hlogx_pos : 0 < Real.log (1 / x) :=
    Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hx0).mpr (by linarith))
  set K : ℕ := Nat.floor (1 / Real.sqrt x)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 N) (fun n => n ≤ K)]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hsqrt_log : Real.sqrt x * (Real.log (1 / x)) ^ 2 ≤ 8 := by
    have h1 : Real.log (1 / x) = 2 * Real.log (1 / Real.sqrt x) := by
      simp only [one_div, Real.log_inv, Real.log_sqrt hx0.le]; ring
    have hu_nn : 0 ≤ Real.log (1 / Real.sqrt x) := by linarith
    have h2 : (Real.log (1 / Real.sqrt x)) ^ 2 / 2 ≤ Real.exp (Real.log (1 / Real.sqrt x)) := by
      have := Real.pow_div_factorial_le_exp (Real.log (1 / Real.sqrt x)) hu_nn 2
      simpa [Nat.factorial] using this
    rw [Real.exp_log (by positivity)] at h2
    have h3 : Real.sqrt x * ((Real.log (1 / Real.sqrt x)) ^ 2 / 2) ≤ Real.sqrt x * (1 / Real.sqrt x) :=
      mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    rw [mul_one_div_cancel (Real.sqrt_pos.mpr hx0).ne'] at h3
    rw [h1]; nlinarith
  have hlow : ∑ n ∈ (Finset.Icc 2 N).filter (fun n => n ≤ K),
      (1 / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * x) ≤
      32 / (x * (Real.log (1 / x)) ^ 2) := by
    have hcard : ((Finset.Icc 2 N).filter (fun n => n ≤ K)).card ≤ K := by
      calc ((Finset.Icc 2 N).filter (fun n => n ≤ K)).card
          ≤ (Finset.Icc 1 K).card := Finset.card_le_card (fun n hn => by
            simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega)
        _ = K := by simp
    have hterm : ∀ n ∈ (Finset.Icc 2 N).filter (fun n => n ≤ K),
        (1 / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * x) ≤ 4 := by
      intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hlogn : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
        hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
      have hsq : (1 / 4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      have h1 : 1 / (Real.log (n : ℝ)) ^ 2 ≤ 4 := by rw [div_le_iff₀ (by positivity)]; linarith
      have hexp1 : Real.exp (-(n : ℝ) * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc (1 / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * x)
          ≤ 4 * 1 := mul_le_mul h1 hexp1 (Real.exp_pos _).le (by norm_num)
        _ = 4 := mul_one _
    have hK_le : (K : ℝ) ≤ 1 / Real.sqrt x := Nat.floor_le (by positivity)
    have h4_le : (1 / Real.sqrt x) * 4 ≤ 32 / (x * (Real.log (1 / x)) ^ 2) := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hx0) (by positivity)]
      have hsq : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx0.le).symm
      calc 4 * (x * (Real.log (1 / x)) ^ 2)
          = 4 * ((Real.sqrt x * Real.sqrt x) * (Real.log (1 / x)) ^ 2) := by rw [← hsq]
        _ = 4 * Real.sqrt x * (Real.sqrt x * (Real.log (1 / x)) ^ 2) := by ring
        _ ≤ 4 * Real.sqrt x * 8 := mul_le_mul_of_nonneg_left hsqrt_log (by positivity)
        _ = 32 * Real.sqrt x := by ring
    calc ∑ n ∈ (Finset.Icc 2 N).filter (fun n => n ≤ K), _
        ≤ ∑ _n ∈ (Finset.Icc 2 N).filter (fun n => n ≤ K), (4 : ℝ) := Finset.sum_le_sum hterm
      _ = (((Finset.Icc 2 N).filter (fun n => n ≤ K)).card : ℝ) * 4 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * 4 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
      _ ≤ (1 / Real.sqrt x) * 4 := mul_le_mul_of_nonneg_right hK_le (by norm_num)
      _ ≤ 32 / (x * (Real.log (1 / x)) ^ 2) := h4_le
  have hhigh : ∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ n ≤ K),
      (1 / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * x) ≤
      8 / (x * (Real.log (1 / x)) ^ 2) := by
    have hterm : ∀ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ n ≤ K),
        (1 / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * x) ≤
        (4 / (Real.log (1 / x)) ^ 2) * Real.exp (-(n : ℝ) * x) := by
      intro n hn
      have hnK : K < n := Nat.lt_of_not_le (Finset.mem_filter.mp hn).2
      have hn_ge : 1 / Real.sqrt x ≤ (n : ℝ) := (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hnK)
      have hlogn_ge : (1 / 2 : ℝ) * Real.log (1 / x) ≤ Real.log (n : ℝ) := by
        have h1 : Real.log (1 / Real.sqrt x) ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hn_ge
        have h2 : Real.log (1 / Real.sqrt x) = (1 / 2 : ℝ) * Real.log (1 / x) := by
          simp only [one_div, Real.log_inv, Real.log_sqrt hx0.le]; ring
        linarith
      have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
      have hsq : (1 / 4 : ℝ) * (Real.log (1 / x)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      have hinv : 1 / (Real.log (n : ℝ)) ^ 2 ≤ 4 / (Real.log (1 / x)) ^ 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) (sq_pos_of_pos hlogx_pos)]; linarith
      exact mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
    calc ∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ n ≤ K), _
        ≤ ∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ n ≤ K),
            (4 / (Real.log (1 / x)) ^ 2) * Real.exp (-(n : ℝ) * x) := Finset.sum_le_sum hterm
      _ = (4 / (Real.log (1 / x)) ^ 2) *
            ∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ n ≤ K), Real.exp (-(n : ℝ) * x) := by rw [← Finset.mul_sum]
      _ ≤ (4 / (Real.log (1 / x)) ^ 2) * ∑ n ∈ Finset.Icc 1 N, Real.exp (-(n : ℝ) * x) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_)
            (fun _ _ _ => (Real.exp_pos _).le)) (by positivity)
          simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega
      _ ≤ (4 / (Real.log (1 / x)) ^ 2) * (2 / x) :=
          mul_le_mul_of_nonneg_left (sum_Icc_exp_neg_le N hx0 (by linarith)) (by positivity)
      _ = 8 / (x * (Real.log (1 / x)) ^ 2) := by ring
  calc ∑ n ∈ (Finset.Icc 2 N).filter (fun n => n ≤ K), _ +
        ∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ n ≤ K), _
      ≤ 32 / (x * (Real.log (1 / x)) ^ 2) + 8 / (x * (Real.log (1 / x)) ^ 2) := add_le_add hlow hhigh
    _ = 40 / (x * (Real.log (1 / x)) ^ 2) := by ring

set_option maxHeartbeats 400000 in
/-- Complex-sector asymptotic for `S₁(N, z) = ∑_{2 ≤ p ≤ N} e^{-p z}` from `pnt_effective`. -/
theorem norm_primeExpSum_sub_inv_log_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 2 ≤ N → ∀ {z : ℂ} {M : ℝ},
      0 < z.re → z.re ≤ 1 / 4 → ‖z‖ ≤ 1 / 4 → ‖z‖ ≤ Real.sqrt z.re → 1 ≤ M → ‖z‖ ≤ M * z.re →
      ‖(∑ n ∈ Finset.Icc 2 N, (if n.Prime then Complex.exp (-(n : ℂ) * z) else 0)) -
          1 / (z * Complex.log (1 / z))‖ ≤
        C * M * (1 / (z.re * (Real.log (1 / z.re)) ^ 2) + (N : ℝ) * Real.exp (-(N : ℝ) * z.re) +
          Real.exp (-(N : ℝ) * z.re) / z.re) := by
  obtain ⟨Cθ, hCθ, hθ_bd⟩ := chebyshevTheta_sub_self_div_log_sq_le
  refine ⟨256 * Cθ + 1100 + 32 * Real.pi, by positivity,
    fun {N} hN {z} {M} hz_re hz4 hz_norm hz_sqrt hM1 hzM => ?_⟩
  let b : ℕ → ℂ := fun n => Complex.exp (-(n : ℂ) * z) / (Real.log (n : ℝ) : ℂ)
  have hθ1 : (chebyshevTheta ((1 : ℕ) : ℝ) : ℂ) = 0 := by
    unfold chebyshevTheta; norm_num
    have : (Finset.range 2).filter Nat.Prime = ∅ := by decide
    simp [this]
  have habel := abel_sum_Icc_two hN (fun n => (chebyshevTheta (n : ℝ) : ℂ)) b hθ1
  have hLHS : ∑ n ∈ Finset.Icc 2 N, (if n.Prime then Complex.exp (-(n : ℂ) * z) else 0) =
      ∑ n ∈ Finset.Icc 2 N,
        ((chebyshevTheta (n : ℝ) : ℂ) - (chebyshevTheta ((n - 1 : ℕ) : ℝ) : ℂ)) * b n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlogn_ne : (Real.log (n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogn_pos.ne'
    rw [← Complex.ofReal_sub, chebyshevTheta_step_two hn2]
    by_cases hp : n.Prime
    · simp only [if_pos hp, b]; field_simp [hlogn_ne]
    · simp [if_neg hp]
  rw [hLHS, habel]
  have hmain_abel : ∑ n ∈ Finset.Icc 2 N, b n =
      ((N - 1 : ℕ) : ℂ) * b N + ∑ n ∈ Finset.Icc 2 (N - 1), ((n - 1 : ℕ) : ℂ) * (b n - b (n + 1)) := by
    have h := abel_sum_Icc_two hN (fun n => ((n - 1 : ℕ) : ℂ)) b (by simp)
    rw [← h]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hsub : ((n - 1 : ℕ) : ℂ) - ((n - 1 - 1 : ℕ) : ℂ) = 1 := by
      have : n - 1 = (n - 1 - 1) + 1 := by omega
      rw [this]; push_cast; ring
    rw [hsub, one_mul]
  have hdiff : ((chebyshevTheta (N : ℝ) : ℂ) * b N +
        ∑ n ∈ Finset.Icc 2 (N - 1), (chebyshevTheta (n : ℝ) : ℂ) * (b n - b (n + 1))) -
        1 / (z * Complex.log (1 / z)) =
      ((∑ n ∈ Finset.Icc 2 N, b n) - 1 / (z * Complex.log (1 / z))) +
      ((chebyshevTheta (N : ℝ) - (N : ℝ) + 1 : ℝ) : ℂ) * b N +
      ∑ n ∈ Finset.Icc 2 (N - 1),
        ((chebyshevTheta (n : ℝ) - (n : ℝ) + 1 : ℝ) : ℂ) * (b n - b (n + 1)) := by
    rw [hmain_abel]
    have hNcast : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by
      have : (N : ℕ) = (N - 1) + 1 := by omega
      conv_rhs => rw [this]
      push_cast; ring
    have hsum_sub : ∑ n ∈ Finset.Icc 2 (N - 1), (chebyshevTheta (n : ℝ) : ℂ) * (b n - b (n + 1)) -
        ∑ n ∈ Finset.Icc 2 (N - 1), ((n - 1 : ℕ) : ℂ) * (b n - b (n + 1)) =
        ∑ n ∈ Finset.Icc 2 (N - 1),
          ((chebyshevTheta (n : ℝ) - (n : ℝ) + 1 : ℝ) : ℂ) * (b n - b (n + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hncast : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
        have : n = (n - 1) + 1 := by omega
        conv_rhs => rw [this]
        push_cast; ring
      rw [hncast]; push_cast; ring
    rw [← hsum_sub, hNcast]; push_cast; ring
  rw [hdiff]
  have hlogx_pos : 0 < Real.log (1 / z.re) :=
    Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hz_re).mpr (by linarith))
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1_bd := norm_sum_exp_div_log_sub_inv_log_le hN hz_re hz4 hz_norm hz_sqrt hM1 hzM
  have h2_bd : ‖((chebyshevTheta (N : ℝ) - (N : ℝ) + 1 : ℝ) : ℂ) * b N‖ ≤
      (8 * Cθ + 2) * (N : ℝ) * Real.exp (-(N : ℝ) * z.re) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hlogN : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) :=
      hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
    have hbN : ‖b N‖ ≤ 2 * Real.exp (-(N : ℝ) * z.re) := by
      dsimp [b]
      rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hre : (-(N : ℂ) * z).re = -(N : ℝ) * z.re := by simp
      rw [hre, div_le_iff₀ (by linarith)]
      nlinarith [Real.exp_pos (-(N : ℝ) * z.re)]
    have hsq : (1 / 4 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
    have hE : |chebyshevTheta (N : ℝ) - (N : ℝ)| ≤ 4 * Cθ * (N : ℝ) := by
      calc |chebyshevTheta (N : ℝ) - (N : ℝ)|
          ≤ Cθ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := hθ_bd N hN
        _ ≤ Cθ * (N : ℝ) / (1 / 4 : ℝ) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hsq
        _ = 4 * Cθ * (N : ℝ) := by ring
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have htri : |chebyshevTheta (N : ℝ) - (N : ℝ) + 1| ≤ (4 * Cθ + 1) * (N : ℝ) := by
      calc |chebyshevTheta (N : ℝ) - (N : ℝ) + 1|
          ≤ |chebyshevTheta (N : ℝ) - (N : ℝ)| + 1 := by simpa using abs_add_le _ (1 : ℝ)
        _ ≤ 4 * Cθ * (N : ℝ) + (N : ℝ) := by linarith
        _ = (4 * Cθ + 1) * (N : ℝ) := by ring
    calc |chebyshevTheta (N : ℝ) - (N : ℝ) + 1| * ‖b N‖
        ≤ ((4 * Cθ + 1) * (N : ℝ)) * (2 * Real.exp (-(N : ℝ) * z.re)) :=
          mul_le_mul htri hbN (norm_nonneg _) (by positivity)
      _ = (8 * Cθ + 2) * (N : ℝ) * Real.exp (-(N : ℝ) * z.re) := by ring
  have h3_bd : ‖∑ n ∈ Finset.Icc 2 (N - 1),
      ((chebyshevTheta (n : ℝ) - (n : ℝ) + 1 : ℝ) : ℂ) * (b n - b (n + 1))‖ ≤
      (256 * Cθ + 656) * M / (z.re * (Real.log (1 / z.re)) ^ 2) := by
    have hstep_bd : ∀ n ∈ Finset.Icc 2 (N - 1),
        ‖((chebyshevTheta (n : ℝ) - (n : ℝ) + 1 : ℝ) : ℂ) * (b n - b (n + 1))‖ ≤
          2 * ‖z‖ * (Cθ * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * z.re) +
            Real.exp (-(n : ℝ) * z.re)) +
          4 * (Cθ * (1 / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * z.re) +
            4 * (1 / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * z.re)) := by
      intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlogn : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
        hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
      have hlogn1 : (1 / 2 : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
        hlogn.trans (Real.log_le_log hn_pos (by exact_mod_cast (by omega : n ≤ n + 1)))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hbn : ‖b n - b (n + 1)‖ ≤ (2 * ‖z‖ + 4 / (n : ℝ)) * Real.exp (-(n : ℝ) * z.re) := by
        have hdecomp : b n - b (n + 1) =
            (Complex.exp (-(n : ℂ) * z) - Complex.exp (-((n + 1 : ℕ) : ℂ) * z)) / (Real.log (n : ℝ) : ℂ) +
            Complex.exp (-((n + 1 : ℕ) : ℂ) * z) *
              (1 / (Real.log (n : ℝ) : ℂ) - 1 / (Real.log ((n + 1 : ℕ) : ℝ) : ℂ)) := by
          dsimp [b]; ring
        rw [hdecomp]
        have hpartA : ‖(Complex.exp (-(n : ℂ) * z) - Complex.exp (-((n + 1 : ℕ) : ℂ) * z)) /
            (Real.log (n : ℝ) : ℂ)‖ ≤ 2 * ‖z‖ * Real.exp (-(n : ℝ) * z.re) := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          have hexp_diff : Complex.exp (-(n : ℂ) * z) - Complex.exp (-((n + 1 : ℕ) : ℂ) * z) =
              Complex.exp (-(n : ℂ) * z) * (1 - Complex.exp (-z)) := by
            rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
          rw [hexp_diff, norm_mul, Complex.norm_exp]
          have hre : (-(n : ℂ) * z).re = -(n : ℝ) * z.re := by simp
          rw [hre, div_le_iff₀ (by linarith)]
          have h1 : Real.exp (-(n : ℝ) * z.re) * ‖1 - Complex.exp (-z)‖ ≤
              Real.exp (-(n : ℝ) * z.re) * ‖z‖ :=
            mul_le_mul_of_nonneg_left (norm_one_sub_exp_neg_le hz_re.le) (Real.exp_pos _).le
          have h2 : Real.exp (-(n : ℝ) * z.re) * ‖z‖ ≤
              2 * ‖z‖ * Real.exp (-(n : ℝ) * z.re) * Real.log (n : ℝ) := by
            have hnn : 0 ≤ Real.exp (-(n : ℝ) * z.re) * ‖z‖ := mul_nonneg (Real.exp_pos _).le (norm_nonneg z)
            have h3 : (1 : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
            calc Real.exp (-(n : ℝ) * z.re) * ‖z‖
                = (Real.exp (-(n : ℝ) * z.re) * ‖z‖) * 1 := (mul_one _).symm
              _ ≤ (Real.exp (-(n : ℝ) * z.re) * ‖z‖) * (2 * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left h3 hnn
              _ = 2 * ‖z‖ * Real.exp (-(n : ℝ) * z.re) * Real.log (n : ℝ) := by ring
          exact h1.trans h2
        have hpartB : ‖Complex.exp (-((n + 1 : ℕ) : ℂ) * z) *
            (1 / (Real.log (n : ℝ) : ℂ) - 1 / (Real.log ((n + 1 : ℕ) : ℝ) : ℂ))‖ ≤
            (4 / (n : ℝ)) * Real.exp (-(n : ℝ) * z.re) := by
          rw [norm_mul, Complex.norm_exp]
          have hre : (-((n + 1 : ℕ) : ℂ) * z).re = -((n : ℝ) + 1) * z.re := by push_cast; simp
          rw [hre]
          have hexp_le : Real.exp (-((n : ℝ) + 1) * z.re) ≤ Real.exp (-(n : ℝ) * z.re) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have hlog_diff : ‖(1 : ℂ) / (Real.log (n : ℝ) : ℂ) - 1 / (Real.log ((n + 1 : ℕ) : ℝ) : ℂ)‖ ≤
              4 / (n : ℝ) := by
            have heq : (1 : ℂ) / (Real.log (n : ℝ) : ℂ) - 1 / (Real.log ((n + 1 : ℕ) : ℝ) : ℂ) =
                ((1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
            rw [heq, Complex.norm_real, Real.norm_eq_abs]
            have hle : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
              Real.log_le_log hn_pos (by exact_mod_cast (by omega : n ≤ n + 1))
            have hsub_nn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) :=
              sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) hle)
            rw [abs_of_nonneg hsub_nn]
            have hlog_step : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
              rw [← Real.log_div (by positivity) hn_pos.ne']
              have h1 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) := by push_cast; field_simp [hn_pos.ne']
              rw [h1]
              exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by ring_nf; rfl)
            have hfrac : 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) =
                (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
                  (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
              field_simp [(by linarith : Real.log (n : ℝ) ≠ 0), (by linarith : Real.log ((n + 1 : ℕ) : ℝ) ≠ 0)]
            rw [hfrac]
            calc (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
                    (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))
                ≤ (1 / (n : ℝ)) / (1 / 4 : ℝ) :=
                  div_le_div₀ (by positivity) hlog_step (by norm_num) (by nlinarith)
              _ = 4 / (n : ℝ) := by ring
          calc Real.exp (-((n : ℝ) + 1) * z.re) *
                ‖(1 : ℂ) / (Real.log (n : ℝ) : ℂ) - 1 / (Real.log ((n + 1 : ℕ) : ℝ) : ℂ)‖
              ≤ Real.exp (-(n : ℝ) * z.re) * (4 / (n : ℝ)) :=
                mul_le_mul hexp_le hlog_diff (norm_nonneg _) (Real.exp_pos _).le
            _ = (4 / (n : ℝ)) * Real.exp (-(n : ℝ) * z.re) := mul_comm _ _
        calc ‖(Complex.exp (-(n : ℂ) * z) - Complex.exp (-((n + 1 : ℕ) : ℂ) * z)) / (Real.log (n : ℝ) : ℂ) +
              Complex.exp (-((n + 1 : ℕ) : ℂ) * z) *
                (1 / (Real.log (n : ℝ) : ℂ) - 1 / (Real.log ((n + 1 : ℕ) : ℝ) : ℂ))‖
            ≤ 2 * ‖z‖ * Real.exp (-(n : ℝ) * z.re) + (4 / (n : ℝ)) * Real.exp (-(n : ℝ) * z.re) :=
              (norm_add_le _ _).trans (add_le_add hpartA hpartB)
          _ = (2 * ‖z‖ + 4 / (n : ℝ)) * Real.exp (-(n : ℝ) * z.re) := by ring
      have hE : |chebyshevTheta (n : ℝ) - (n : ℝ) + 1| ≤ Cθ * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) + 1 := by
        calc |chebyshevTheta (n : ℝ) - (n : ℝ) + 1|
            ≤ |chebyshevTheta (n : ℝ) - (n : ℝ)| + 1 := by simpa using abs_add_le _ (1 : ℝ)
          _ ≤ Cθ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 + 1 := by linarith [hθ_bd n hn2]
          _ = Cθ * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) + 1 := by ring
      have hinv_le : 1 / (n : ℝ) ≤ 4 / (Real.log (n : ℝ)) ^ 2 := by
        have h1 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
          rw [Real.log_sqrt hn_pos.le]; ring
        have h2 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) :=
          (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)).trans (by linarith)
        have h3 : (Real.log (n : ℝ)) ^ 2 ≤ 4 * (n : ℝ) := by
          have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
          have hnn : 0 ≤ Real.log (Real.sqrt (n : ℝ)) :=
            Real.log_nonneg (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n)))
          rw [h1]; nlinarith
        rw [div_le_div_iff₀ hn_pos (by positivity)]; linarith
      calc |chebyshevTheta (n : ℝ) - (n : ℝ) + 1| * ‖b n - b (n + 1)‖
          ≤ (Cθ * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) + 1) * ((2 * ‖z‖ + 4 / (n : ℝ)) * Real.exp (-(n : ℝ) * z.re)) :=
            mul_le_mul hE hbn (norm_nonneg _) (by positivity)
        _ = 2 * ‖z‖ * (Cθ * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * z.re) +
              Real.exp (-(n : ℝ) * z.re)) +
            4 * (Cθ * (1 / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * z.re) +
              (1 / (n : ℝ)) * Real.exp (-(n : ℝ) * z.re)) := by
            field_simp [hn_pos.ne']
        _ ≤ 2 * ‖z‖ * (Cθ * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * z.re) +
              Real.exp (-(n : ℝ) * z.re)) +
            4 * (Cθ * (1 / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * z.re) +
              4 * (1 / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * z.re)) := by
            have : (1 / (n : ℝ)) * Real.exp (-(n : ℝ) * z.re) ≤
                4 * (1 / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * z.re) := by
              have h4 : 4 / (Real.log (n : ℝ)) ^ 2 = 4 * (1 / (Real.log (n : ℝ)) ^ 2) := by ring
              rw [← h4]
              exact mul_le_mul_of_nonneg_right hinv_le (Real.exp_pos _).le
            linarith
    have hxlog : z.re * (Real.log (1 / z.re)) ^ 2 ≤ 4 := by
      have h1 : (Real.log (1 / z.re)) ^ 2 / 2 ≤ Real.exp (Real.log (1 / z.re)) := by
        have := Real.pow_div_factorial_le_exp (Real.log (1 / z.re)) hlogx_pos.le 2
        simpa [Nat.factorial] using this
      rw [Real.exp_log (by positivity)] at h1
      have h2 : z.re * ((Real.log (1 / z.re)) ^ 2 / 2) ≤ z.re * (1 / z.re) :=
        mul_le_mul_of_nonneg_left h1 hz_re.le
      rw [mul_one_div_cancel hz_re.ne'] at h2; linarith
    have hsum1 : ∑ n ∈ Finset.Icc 2 (N - 1), ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * z.re) ≤
        48 / (z.re ^ 2 * (Real.log (1 / z.re)) ^ 2) := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => by positivity))
        (sum_Icc_mul_div_log_sq_exp_neg_le N hz_re hz4)
      simp only [Finset.mem_Icc] at hn ⊢; omega
    have hsum2 : ∑ n ∈ Finset.Icc 2 (N - 1), (1 / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * z.re) ≤
        40 / (z.re * (Real.log (1 / z.re)) ^ 2) := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => by positivity))
        (sum_Icc_inv_log_sq_exp_neg_le N hz_re hz4)
      simp only [Finset.mem_Icc] at hn ⊢; omega
    have hsum3 : ∑ n ∈ Finset.Icc 2 (N - 1), Real.exp (-(n : ℝ) * z.re) ≤ 2 / z.re := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => (Real.exp_pos _).le))
        (sum_Icc_exp_neg_le N hz_re (by linarith))
      simp only [Finset.mem_Icc] at hn ⊢; omega
    have hsum3_le : 2 / z.re ≤ 8 / (z.re ^ 2 * (Real.log (1 / z.re)) ^ 2) := by
      rw [div_le_div_iff₀ hz_re (by positivity)]; nlinarith
    calc ‖∑ n ∈ Finset.Icc 2 (N - 1),
            ((chebyshevTheta (n : ℝ) - (n : ℝ) + 1 : ℝ) : ℂ) * (b n - b (n + 1))‖
        ≤ ∑ n ∈ Finset.Icc 2 (N - 1),
            ‖((chebyshevTheta (n : ℝ) - (n : ℝ) + 1 : ℝ) : ℂ) * (b n - b (n + 1))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 2 (N - 1),
            (2 * ‖z‖ * (Cθ * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * z.re) +
              Real.exp (-(n : ℝ) * z.re)) +
            4 * (Cθ * (1 / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * z.re) +
              4 * (1 / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * z.re))) :=
          Finset.sum_le_sum hstep_bd
      _ = 2 * ‖z‖ * (Cθ * (∑ n ∈ Finset.Icc 2 (N - 1),
              ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * z.re)) +
            ∑ n ∈ Finset.Icc 2 (N - 1), Real.exp (-(n : ℝ) * z.re)) +
          4 * (Cθ + 4) * ∑ n ∈ Finset.Icc 2 (N - 1),
            (1 / (Real.log (n : ℝ)) ^ 2) * Real.exp (-(n : ℝ) * z.re) := by
          rw [Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.mul_sum, Finset.sum_add_distrib]
            congr 1; congr 1
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
      _ ≤ 2 * (M * z.re) * (Cθ * (48 / (z.re ^ 2 * (Real.log (1 / z.re)) ^ 2)) +
            8 / (z.re ^ 2 * (Real.log (1 / z.re)) ^ 2)) +
          4 * (Cθ + 4) * (40 / (z.re * (Real.log (1 / z.re)) ^ 2)) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left hsum2 (by positivity))
          refine mul_le_mul (mul_le_mul_of_nonneg_left hzM (by norm_num))
            (add_le_add (mul_le_mul_of_nonneg_left hsum1 hCθ.le) (hsum3.trans hsum3_le))
            (by positivity) (by positivity)
      _ = ((96 * Cθ + 16) * M + (160 * Cθ + 640)) / (z.re * (Real.log (1 / z.re)) ^ 2) := by
          field_simp [hz_re.ne', hlogx_pos.ne']; ring
      _ ≤ (256 * Cθ + 656) * M / (z.re * (Real.log (1 / z.re)) ^ 2) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith [hM1, hCθ]
  -- Combine `h1_bd`, `h2_bd`, `h3_bd`.
  set A : ℝ := 1 / (z.re * (Real.log (1 / z.re)) ^ 2)
  set B : ℝ := (N : ℝ) * Real.exp (-(N : ℝ) * z.re)
  set D : ℝ := Real.exp (-(N : ℝ) * z.re) / z.re
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hD_nn : 0 ≤ D := by positivity
  have hlogM_le : Real.log M ≤ M := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have htri : ‖((∑ n ∈ Finset.Icc 2 N, b n) - 1 / (z * Complex.log (1 / z))) +
        ((chebyshevTheta (N : ℝ) - (N : ℝ) + 1 : ℝ) : ℂ) * b N +
        ∑ n ∈ Finset.Icc 2 (N - 1),
          ((chebyshevTheta (n : ℝ) - (n : ℝ) + 1 : ℝ) : ℂ) * (b n - b (n + 1))‖ ≤
      ‖(∑ n ∈ Finset.Icc 2 N, b n) - 1 / (z * Complex.log (1 / z))‖ +
      ‖((chebyshevTheta (N : ℝ) - (N : ℝ) + 1 : ℝ) : ℂ) * b N‖ +
      ‖∑ n ∈ Finset.Icc 2 (N - 1),
          ((chebyshevTheta (n : ℝ) - (n : ℝ) + 1 : ℝ) : ℂ) * (b n - b (n + 1))‖ := by
    have t1 := norm_add_le (((∑ n ∈ Finset.Icc 2 N, b n) - 1 / (z * Complex.log (1 / z))) +
        ((chebyshevTheta (N : ℝ) - (N : ℝ) + 1 : ℝ) : ℂ) * b N)
      (∑ n ∈ Finset.Icc 2 (N - 1), ((chebyshevTheta (n : ℝ) - (n : ℝ) + 1 : ℝ) : ℂ) * (b n - b (n + 1)))
    have t2 := norm_add_le ((∑ n ∈ Finset.Icc 2 N, b n) - 1 / (z * Complex.log (1 / z)))
      (((chebyshevTheta (N : ℝ) - (N : ℝ) + 1 : ℝ) : ℂ) * b N)
    linarith
  have h1' : ‖(∑ n ∈ Finset.Icc 2 N, b n) - 1 / (z * Complex.log (1 / z))‖ ≤
      (320 + 32 * Real.pi + 32 * M) * A + 4 * D := by
    have heq : (320 + 32 * Real.pi + 32 * Real.log M) / (z.re * (Real.log (1 / z.re)) ^ 2) +
        4 * Real.exp (-(N : ℝ) * z.re) / z.re =
        (320 + 32 * Real.pi + 32 * Real.log M) * A + 4 * D := by dsimp [A, D]; ring
    rw [heq] at h1_bd
    have hlogM_A : (320 + 32 * Real.pi + 32 * Real.log M) * A ≤ (320 + 32 * Real.pi + 32 * M) * A :=
      mul_le_mul_of_nonneg_right (by linarith) hA_nn
    linarith
  have h2' : ‖((chebyshevTheta (N : ℝ) - (N : ℝ) + 1 : ℝ) : ℂ) * b N‖ ≤ (8 * Cθ + 2) * B := by
    dsimp [B]; linarith
  have h3' : ‖∑ n ∈ Finset.Icc 2 (N - 1),
      ((chebyshevTheta (n : ℝ) - (n : ℝ) + 1 : ℝ) : ℂ) * (b n - b (n + 1))‖ ≤
      (256 * Cθ + 656) * M * A := by
    have heq : (256 * Cθ + 656) * M / (z.re * (Real.log (1 / z.re)) ^ 2) =
        (256 * Cθ + 656) * M * A := by dsimp [A]; ring
    linarith
  calc ‖((∑ n ∈ Finset.Icc 2 N, b n) - 1 / (z * Complex.log (1 / z))) +
          ((chebyshevTheta (N : ℝ) - (N : ℝ) + 1 : ℝ) : ℂ) * b N +
          ∑ n ∈ Finset.Icc 2 (N - 1),
            ((chebyshevTheta (n : ℝ) - (n : ℝ) + 1 : ℝ) : ℂ) * (b n - b (n + 1))‖
      ≤ ((320 + 32 * Real.pi + 32 * M) * A + 4 * D) + (8 * Cθ + 2) * B + (256 * Cθ + 656) * M * A := by
        linarith
    _ ≤ (256 * Cθ + 1100 + 32 * Real.pi) * M * A +
        (256 * Cθ + 1100 + 32 * Real.pi) * M * B +
        (256 * Cθ + 1100 + 32 * Real.pi) * M * D := by
        have hMA : (320 + 32 * Real.pi + 32 * M) * A + (256 * Cθ + 656) * M * A ≤
            (256 * Cθ + 1100 + 32 * Real.pi) * M * A := by
          rw [← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ hA_nn
          nlinarith [hM1, Real.pi_pos, hCθ]
        have hMB : (8 * Cθ + 2) * B ≤ (256 * Cθ + 1100 + 32 * Real.pi) * M * B := by
          refine mul_le_mul_of_nonneg_right ?_ hB_nn
          nlinarith [hM1, Real.pi_pos, hCθ]
        have hMD : 4 * D ≤ (256 * Cθ + 1100 + 32 * Real.pi) * M * D := by
          refine mul_le_mul_of_nonneg_right ?_ hD_nn
          nlinarith [hM1, Real.pi_pos, hCθ]
        linarith
    _ = (256 * Cθ + 1100 + 32 * Real.pi) * M * (A + B + D) := by ring

/-- **Block 2 Master Bound**: complex-sector asymptotic for `E1z N z` from `pnt_effective`.
For `3 ≤ N`, `0 < z.re ≤ 1 / 4`, `‖z‖ ≤ 1 / 4`, `‖z‖ ≤ Real.sqrt z.re`, `1 ≤ M`, `‖z‖ ≤ M * z.re`,
`‖E1z N z - E1meanConcreteZ N z‖ ≤ C * M * (1 / (z.re * (log (1 / z.re))^2) + N e^{-N z.re} + e^{-N z.re} / z.re)`. -/
theorem norm_E1z_sub_E1meanConcreteZ_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 3 ≤ N → ∀ {z : ℂ} {M : ℝ},
      0 < z.re → z.re ≤ 1 / 4 → ‖z‖ ≤ 1 / 4 → ‖z‖ ≤ Real.sqrt z.re → 1 ≤ M → ‖z‖ ≤ M * z.re →
      ‖E1z N z - E1meanConcreteZ N z‖ ≤
        C * M * (1 / (z.re * (Real.log (1 / z.re)) ^ 2) + (N : ℝ) * Real.exp (-(N : ℝ) * z.re) +
          Real.exp (-(N : ℝ) * z.re) / z.re) := by
  obtain ⟨C1, hC1, hS1⟩ := norm_primeExpSum_sub_inv_log_le
  obtain ⟨C2, hC2, hS2⟩ := norm_primeLogExpSum_sub_inv_le
  refine ⟨C1 + C2, by positivity, fun {N} hN3 {z} {M} hz_re hz4 hz_norm hz_sqrt hM1 hzM => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hL : (1 : ℝ) ≤ logN N := by
    have h3 : Real.exp 1 ≤ (N : ℝ) :=
      le_trans (le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num : (2.7182818286 : ℝ) ≤ (3 : ℝ)))
        (by exact_mod_cast hN3)
    simpa [logN] using Real.log_le_log (Real.exp_pos 1) h3
  have hL_ne : (logN N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  rw [E1z_eq_prime_sums hN2 z]
  unfold E1meanConcreteZ
  have hrew :
      ((∑ n ∈ Finset.Icc 2 N, (if n.Prime then Complex.exp (-(n : ℂ) * z) else 0)) -
        1 / (logN N : ℂ) * ∑ n ∈ Finset.Icc 2 N,
          (if n.Prime then (Real.log (n : ℝ) : ℂ) * Complex.exp (-(n : ℂ) * z) else 0)) -
      (1 / (z * Complex.log (1 / z)) - 1 / ((logN N : ℂ) * z)) =
      ((∑ n ∈ Finset.Icc 2 N, (if n.Prime then Complex.exp (-(n : ℂ) * z) else 0)) -
        1 / (z * Complex.log (1 / z))) -
      (1 / (logN N : ℂ)) *
        ((∑ n ∈ Finset.Icc 2 N,
          (if n.Prime then (Real.log (n : ℝ) : ℂ) * Complex.exp (-(n : ℂ) * z) else 0)) - 1 / z) := by
    ring
  rw [hrew]
  have h1 := hS1 hN2 hz_re hz4 hz_norm hz_sqrt hM1 hzM
  have h2 := hS2 hN2 hz_re hz4 (by linarith) hM1 hzM
  have hinvL : ‖(1 : ℂ) / (logN N : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact div_le_one_of_le₀ hL (by linarith)
  calc ‖((∑ n ∈ Finset.Icc 2 N, (if n.Prime then Complex.exp (-(n : ℂ) * z) else 0)) -
          1 / (z * Complex.log (1 / z))) -
        (1 / (logN N : ℂ)) *
          ((∑ n ∈ Finset.Icc 2 N,
            (if n.Prime then (Real.log (n : ℝ) : ℂ) * Complex.exp (-(n : ℂ) * z) else 0)) - 1 / z)‖
      ≤ ‖(∑ n ∈ Finset.Icc 2 N, (if n.Prime then Complex.exp (-(n : ℂ) * z) else 0)) -
          1 / (z * Complex.log (1 / z))‖ +
        ‖1 / (logN N : ℂ)‖ *
          ‖(∑ n ∈ Finset.Icc 2 N,
            (if n.Prime then (Real.log (n : ℝ) : ℂ) * Complex.exp (-(n : ℂ) * z) else 0)) - 1 / z‖ := by
        rw [← norm_mul]; exact norm_sub_le _ _
    _ ≤ C1 * M * (1 / (z.re * (Real.log (1 / z.re)) ^ 2) + (N : ℝ) * Real.exp (-(N : ℝ) * z.re) +
          Real.exp (-(N : ℝ) * z.re) / z.re) +
        1 * (C2 * M * (1 / (z.re * (Real.log (1 / z.re)) ^ 2) + (N : ℝ) * Real.exp (-(N : ℝ) * z.re) +
          Real.exp (-(N : ℝ) * z.re) / z.re)) :=
        add_le_add h1 (mul_le_mul hinvL h2 (norm_nonneg _) zero_le_one)
    _ = (C1 + C2) * M * (1 / (z.re * (Real.log (1 / z.re)) ^ 2) + (N : ℝ) * Real.exp (-(N : ℝ) * z.re) +
          Real.exp (-(N : ℝ) * z.re) / z.re) := by ring

end Goldbach
