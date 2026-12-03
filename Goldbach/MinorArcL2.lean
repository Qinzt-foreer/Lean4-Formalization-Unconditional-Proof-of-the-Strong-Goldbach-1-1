import Goldbach.Definitions
import Goldbach.Chapter5_WeightedSubstitution
import Goldbach.Chapter7_MajorArcs
import Goldbach.Chapter14_Vaughan
import Goldbach.Chapter15_TypeIEstimate
import Goldbach.Chapter17_Ramanujan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Minor-Arc L² Square-Integral Engine and Type I Bounds

This module proves an unconditional L² bound on minor arcs for reciprocal-distance
sums `∑_{1 ≤ t ≤ Y} ‖t α‖⁻¹` (`Y ≤ P`), and deduces:

- `Vmin_11_target_proof` (`V_m^{(1,1)} = o(N / L)`)
- `Vmin_21_target_proof` (`V_m^{(2,1)} = o(N / L)`)
- `C11_classical_count_proof` (`C_m^{(1,1)} = o(N)`)
- `C13_bound_proof` (`C_m^{(1,3)} = o(N)`)
- plus the remaining `F₁`-involving minor-arc components `C_m^{(1,2)}`, `C_m^{(2,1)}`, `C_m^{(3,1)}`.

The $V$-bounds use the Chapter 5 estimate on the weighted prime sum. The $C$-bounds
use only Lean's standard axioms.
-/

open scoped BigOperators Topology
open Complex Classical Filter MeasureTheory

noncomputable section

namespace Goldbach.MinorArcL2

/-! ## Section 1: Geometric exponential sum and discrete Abel summation -/

lemma e_mul_nat (θ : ℝ) (m : ℕ) : e (θ * (m : ℝ)) = (e θ) ^ m := by
  induction m with
  | zero => simp [e]
  | succ m ih =>
    rw [pow_succ, ← ih]
    unfold e
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

lemma e_ne_one_of_distToInteger_pos {θ : ℝ} (hθ : 0 < distToInteger θ) : e θ ≠ 1 := by
  intro h
  unfold e at h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨n, hn⟩
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero hp) Complex.I_ne_zero
  have hθn : (θ : ℂ) = (n : ℂ) := by
    apply mul_left_cancel₀ hpi
    calc (2 * Real.pi * Complex.I : ℂ) * (θ : ℂ)
        = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
      _ = (2 * Real.pi * Complex.I : ℂ) * (n : ℂ) := by ring
  have hθr : θ = (n : ℝ) := by exact_mod_cast hθn
  rw [hθr, distToInteger_intCast] at hθ
  exact lt_irrefl 0 hθ

lemma norm_e_sub_one (θ : ℝ) : ‖e θ - 1‖ = 2 * |Real.sin (Real.pi * θ)| :=
  (norm_sub_rev _ _).trans (abs_one_sub_e θ)

lemma norm_geom_sum_Icc_e_le (K : ℕ) {θ : ℝ} (hθ : 0 < distToInteger θ) :
    ‖∑ m ∈ Finset.Icc 1 K, e (θ * (m : ℝ))‖ ≤ 1 / (2 * distToInteger θ) := by
  have hsum : (∑ m ∈ Finset.Icc 1 K, e (θ * (m : ℝ))) =
      e θ * ∑ j ∈ Finset.range K, (e θ) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_range]
      omega
    · intro m₁ hm₁ m₂ hm₂ h
      rw [Finset.mem_Icc] at hm₁ hm₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      rw [Finset.mem_Icc] at hm
      have hms : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hms, e_mul_nat, pow_succ']
  rw [hsum, geom_sum_eq (e_ne_one_of_distToInteger_pos hθ)]
  rw [norm_mul, e_norm, one_mul, norm_div]
  have hnum : ‖(e θ) ^ K - 1‖ ≤ 2 := by
    calc ‖(e θ) ^ K - 1‖
        ≤ ‖(e θ) ^ K‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_pow, e_norm, one_pow, norm_one]
      _ = 2 := by norm_num
  have hden : 4 * distToInteger θ ≤ ‖e θ - 1‖ := by
    rw [norm_e_sub_one]
    have hs := abs_sin_ge_two_mul_distToInteger θ
    linarith
  have hdenpos : 0 < 4 * distToInteger θ := by linarith
  calc ‖(e θ) ^ K - 1‖ / ‖e θ - 1‖
      ≤ 2 / (4 * distToInteger θ) := div_le_div₀ (by norm_num) hnum hdenpos hden
    _ = 1 / (2 * distToInteger θ) := by ring

lemma abel_sum_Icc (M : ℕ) (hM : 1 ≤ M) (a : ℕ → ℝ) (z : ℕ → ℂ) :
    (∑ m ∈ Finset.Icc 1 M, (a m : ℂ) * z m) =
      (a M : ℂ) * (∑ j ∈ Finset.Icc 1 M, z j) -
      ∑ m ∈ Finset.Icc 1 (M - 1), ((a (m + 1) - a m : ℝ) : ℂ) * (∑ j ∈ Finset.Icc 1 m, z j) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem1 : k + 1 ∉ Finset.Icc 1 k := by simp
    have hIcc2 : Finset.Icc 1 (k + 1 - 1) = Finset.Icc 1 k := by simp
    have hIcc3 : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem3 : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
    have hS_succ : (∑ j ∈ Finset.Icc 1 (k + 1), z j) = z (k + 1) + ∑ j ∈ Finset.Icc 1 k, z j := by
      rw [hIcc1, Finset.sum_insert hnotmem1]
    have hR_split : (∑ m ∈ Finset.Icc 1 k, ((a (m + 1) - a m : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 m, z j) =
        ((a (k + 1) - a k : ℝ) : ℂ) * (∑ j ∈ Finset.Icc 1 k, z j) +
        ∑ m ∈ Finset.Icc 1 (k - 1), ((a (m + 1) - a m : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 m, z j := by
      conv_lhs => rw [hIcc3]
      exact Finset.sum_insert hnotmem3
    rw [hIcc2, hR_split, hS_succ]
    conv_lhs => rw [hIcc1, Finset.sum_insert hnotmem1, ih]
    push_cast
    ring

lemma norm_log_exp_sum_Icc_le (M : ℕ) {θ : ℝ} (hθ : 0 < distToInteger θ) :
    ‖∑ m ∈ Finset.Icc 1 M, (Real.log (m : ℝ) : ℂ) * e (θ * (m : ℝ))‖ ≤
      Real.log ((M + 1 : ℕ) : ℝ) / distToInteger θ := by
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · simp
  have habel := abel_sum_Icc M hMpos (fun m => Real.log (m : ℝ)) (fun m => e (θ * (m : ℝ)))
  rw [habel]
  set B : ℝ := 1 / (2 * distToInteger θ) with hBdef
  have hBnn : 0 ≤ B := by positivity
  have hS : ∀ k : ℕ, ‖∑ j ∈ Finset.Icc 1 k, e (θ * (j : ℝ))‖ ≤ B :=
    fun k => norm_geom_sum_Icc_e_le k hθ
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hMpos)
  have hdiff_nn : ∀ m ∈ Finset.Icc 1 (M - 1), 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    exact sub_nonneg.mpr (Real.log_le_log hmpos (by exact_mod_cast (by omega : m ≤ m + 1)))
  have htelesc : (∑ m ∈ Finset.Icc 1 (M - 1), (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))) =
      Real.log (M : ℝ) := by
    have haux : ∀ k : ℕ, 1 ≤ k →
        (∑ m ∈ Finset.Icc 1 (k - 1), (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))) =
          Real.log (k : ℝ) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ k hk ihk =>
        have h1 : Finset.Icc 1 (k + 1 - 1) = insert k (Finset.Icc 1 (k - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
        rw [h1, Finset.sum_insert hnm, ihk]
        ring
    exact haux M hMpos
  have h1 : ‖(Real.log (M : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 M, e (θ * (j : ℝ))‖ ≤
      Real.log (M : ℝ) * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogM_nn]
    exact mul_le_mul_of_nonneg_left (hS M) hlogM_nn
  have h2 : ‖∑ m ∈ Finset.Icc 1 (M - 1),
      ((Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) *
        ∑ j ∈ Finset.Icc 1 m, e (θ * (j : ℝ))‖ ≤ Real.log (M : ℝ) * B := by
    calc ‖∑ m ∈ Finset.Icc 1 (M - 1),
          ((Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) *
            ∑ j ∈ Finset.Icc 1 m, e (θ * (j : ℝ))‖
        ≤ ∑ m ∈ Finset.Icc 1 (M - 1),
            ‖((Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 m, e (θ * (j : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 (M - 1),
            (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) * B := by
          apply Finset.sum_le_sum
          intro m hm
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hdiff_nn m hm)]
          exact mul_le_mul_of_nonneg_left (hS m) (hdiff_nn m hm)
      _ = (∑ m ∈ Finset.Icc 1 (M - 1), (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))) * B := by
          rw [Finset.sum_mul]
      _ = Real.log (M : ℝ) * B := by rw [htelesc]
  have hlog_mono : Real.log (M : ℝ) ≤ Real.log ((M + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hMpos) (by exact_mod_cast (Nat.le_succ M))
  calc ‖(Real.log (M : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 M, e (θ * (j : ℝ)) -
          ∑ m ∈ Finset.Icc 1 (M - 1),
            ((Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 m, e (θ * (j : ℝ))‖
      ≤ ‖(Real.log (M : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 M, e (θ * (j : ℝ))‖ +
        ‖∑ m ∈ Finset.Icc 1 (M - 1),
            ((Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 m, e (θ * (j : ℝ))‖ := norm_sub_le _ _
    _ ≤ Real.log (M : ℝ) * B + Real.log (M : ℝ) * B := add_le_add h1 h2
    _ = Real.log (M : ℝ) / distToInteger θ := by
        rw [hBdef]; field_simp [ne_of_gt hθ]; ring
    _ ≤ Real.log ((M + 1 : ℕ) : ℝ) / distToInteger θ :=
        div_le_div_of_nonneg_right hlog_mono hθ.le

/-! ## Section 2: Double-sum rewritings and pointwise bounds for `F1` and `F2` -/

lemma F1_eq_sum_d (N : ℕ) (α : ℝ) :
    F1 N α =
      ∑ d ∈ Finset.Icc 1 ⌊vaughanU N⌋₊,
        (moebius d : ℂ) *
          ∑ m ∈ Finset.Icc 1 (N / d),
            (Real.log (m : ℝ) : ℂ) * e ((d : ℝ) * α * (m : ℝ)) := by
  unfold F1 vaughanLambda1
  have h1 : (∑ n ∈ Finset.range (N + 1),
      ((∑ d ∈ (Finset.range (n + 1)).filter (fun d : ℕ => d ∣ n ∧ (d : ℝ) ≤ vaughanU N),
        moebius d * Real.log ((n / d : ℕ) : ℝ) : ℝ) : ℂ) * e (α * (n : ℝ))) =
      ∑ n ∈ Finset.Icc 1 N,
        ∑ d ∈ (Finset.range (n + 1)).filter (fun d : ℕ => d ∣ n ∧ (d : ℝ) ≤ vaughanU N),
          (moebius d : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ) * e (α * (n : ℝ)) := by
    have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hz : ((∑ d ∈ (Finset.range (0 + 1)).filter (fun d : ℕ => d ∣ 0 ∧ (d : ℝ) ≤ vaughanU N),
        moebius d * Real.log ((0 / d : ℕ) : ℝ) : ℝ) : ℂ) * e (α * ((0 : ℕ) : ℝ)) = 0 := by
      have : (∑ d ∈ (Finset.range (0 + 1)).filter (fun d : ℕ => d ∣ 0 ∧ (d : ℝ) ≤ vaughanU N),
          moebius d * Real.log ((0 / d : ℕ) : ℝ)) = 0 := by
        apply Finset.sum_eq_zero; intro d _; simp
      rw [this]; simp
    rw [hz, zero_add]
    apply Finset.sum_congr rfl
    intro n _
    rw [Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    push_cast
    ring
  rw [h1]
  have h1' : (∑ n ∈ Finset.Icc 1 N,
      ∑ d ∈ (Finset.range (n + 1)).filter (fun d : ℕ => d ∣ n ∧ (d : ℝ) ≤ vaughanU N),
        (moebius d : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ) * e (α * (n : ℝ))) =
      ∑ p ∈ (Finset.Icc 1 N).sigma (fun n => (Finset.range (n + 1)).filter (fun d : ℕ => d ∣ n ∧ (d : ℝ) ≤ vaughanU N)),
        (moebius p.2 : ℂ) * (Real.log ((p.1 / p.2 : ℕ) : ℝ) : ℂ) * e (α * (p.1 : ℝ)) :=
    Finset.sum_sigma' _ _ _
  rw [h1']
  have h2 : (∑ d ∈ Finset.Icc 1 ⌊vaughanU N⌋₊,
      (moebius d : ℂ) *
        ∑ m ∈ Finset.Icc 1 (N / d),
          (Real.log (m : ℝ) : ℂ) * e ((d : ℝ) * α * (m : ℝ))) =
      ∑ p ∈ (Finset.Icc 1 ⌊vaughanU N⌋₊).sigma (fun d => Finset.Icc 1 (N / d)),
        (moebius p.1 : ℂ) * (Real.log (p.2 : ℝ) : ℂ) * e ((p.1 : ℝ) * α * (p.2 : ℝ)) := by
    refine Eq.trans ?_ (Finset.sum_sigma' _ _ (fun (d m : ℕ) =>
      (moebius d : ℂ) * (Real.log (m : ℝ) : ℂ) * e ((d : ℝ) * α * (m : ℝ))))
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [h2]
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hp ⊢
    obtain ⟨⟨hn1, hnN⟩, ⟨hdn, hdvd, hdU⟩⟩ := hp
    have hdpos : 0 < p.2 := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hdfl : p.2 ≤ ⌊vaughanU N⌋₊ := Nat.le_floor hdU
    have hm1 : 1 ≤ p.1 / p.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hdpos
    have hmN : p.1 / p.2 ≤ N / p.2 := Nat.div_le_div_right hnN
    exact ⟨⟨hdpos, hdfl⟩, ⟨hm1, hmN⟩⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
    have h2eq : p₁.2 = p₂.2 := congrArg Sigma.fst heq
    have hqeq : p₁.1 / p₁.2 = p₂.1 / p₂.2 := by
      have := congrArg Sigma.snd heq
      simpa using this
    have h1eq : p₁.1 = p₂.1 := by
      calc p₁.1 = p₁.2 * (p₁.1 / p₁.2) := (Nat.mul_div_cancel' hp₁.2.2.1).symm
        _ = p₂.2 * (p₂.1 / p₂.2) := by rw [hqeq, h2eq]
        _ = p₂.1 := Nat.mul_div_cancel' hp₂.2.2.1
    cases p₁; cases p₂
    simp only at h1eq h2eq
    subst h1eq; subst h2eq; rfl
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
    obtain ⟨⟨hd1, hdU⟩, ⟨hm1, hmN⟩⟩ := hq
    have hdm_le : q.1 * q.2 ≤ N := by
      calc q.1 * q.2 ≤ q.1 * (N / q.1) := Nat.mul_le_mul_left q.1 hmN
        _ ≤ N := Nat.mul_div_le N q.1
    have hdm1 : 1 ≤ q.1 * q.2 := Nat.mul_pos hd1 hm1
    have hdU' : (q.1 : ℝ) ≤ vaughanU N := (Nat.le_floor_iff (vaughanU_nonneg N)).mp hdU
    refine ⟨⟨q.1 * q.2, q.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨hdm1, hdm_le⟩, ⟨?_, dvd_mul_right q.1 q.2, hdU'⟩⟩
      have : q.1 ≤ q.1 * q.2 := Nat.le_mul_of_pos_right q.1 hm1
      omega
    · simp only [Nat.mul_div_right _ hd1]
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hp
    congr 1
    have hmul : p.2 * (p.1 / p.2) = p.1 := Nat.mul_div_cancel' hp.2.2.1
    congr 1
    have hcast : (p.2 : ℝ) * ((p.1 / p.2 : ℕ) : ℝ) = (p.1 : ℝ) := by exact_mod_cast hmul
    calc α * (p.1 : ℝ) = α * ((p.2 : ℝ) * ((p.1 / p.2 : ℕ) : ℝ)) := by rw [hcast]
      _ = (p.2 : ℝ) * α * ((p.1 / p.2 : ℕ) : ℝ) := by ring

/-- Coefficient `b_t = ∑_{d | t, d ≤ U, t/d ≤ V} μ(d) Λ(t/d)` for `F₂`. -/
def vaughanB2 (N t : ℕ) : ℝ :=
  ∑ d ∈ t.divisors.filter (fun d : ℕ => (d : ℝ) ≤ vaughanU N ∧ ((t / d : ℕ) : ℝ) ≤ vaughanV N),
    moebius d * vonMangoldt (t / d)

lemma abs_vaughanB2_le_log (N t : ℕ) (ht : 1 ≤ t) :
    |vaughanB2 N t| ≤ Real.log (t : ℝ) := by
  unfold vaughanB2
  calc |∑ d ∈ t.divisors.filter (fun d : ℕ => (d : ℝ) ≤ vaughanU N ∧ ((t / d : ℕ) : ℝ) ≤ vaughanV N),
        moebius d * vonMangoldt (t / d)|
      ≤ ∑ d ∈ t.divisors.filter (fun d : ℕ => (d : ℝ) ≤ vaughanU N ∧ ((t / d : ℕ) : ℝ) ≤ vaughanV N),
          |moebius d * vonMangoldt (t / d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ t.divisors.filter (fun d : ℕ => (d : ℝ) ≤ vaughanU N ∧ ((t / d : ℕ) : ℝ) ≤ vaughanV N),
          vonMangoldt (t / d) := by
        apply Finset.sum_le_sum
        intro d _
        rw [abs_mul, abs_of_nonneg (vonMangoldt_nonneg _)]
        calc |moebius d| * vonMangoldt (t / d)
            ≤ 1 * vonMangoldt (t / d) := mul_le_mul_of_nonneg_right (moebius_abs_le_one d) (vonMangoldt_nonneg _)
          _ = vonMangoldt (t / d) := one_mul _
    _ ≤ ∑ d ∈ t.divisors, vonMangoldt (t / d) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro d _ _
        exact vonMangoldt_nonneg _
    _ = ∑ e ∈ t.divisors, vonMangoldt e := by
        refine Finset.sum_bij (fun d _ => t / d) ?_ ?_ ?_ ?_
        · intro d hd
          rw [Nat.mem_divisors] at hd ⊢
          exact ⟨Nat.div_dvd_of_dvd hd.1, hd.2⟩
        · intro d₁ hd₁ d₂ hd₂ h
          rw [Nat.mem_divisors] at hd₁ hd₂
          have h1 : d₁ * (t / d₁) = t := Nat.mul_div_cancel' hd₁.1
          have h2 : d₂ * (t / d₂) = t := Nat.mul_div_cancel' hd₂.1
          have hpos : 0 < t / d₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hd₁.1) (Nat.pos_of_dvd_of_pos hd₁.1 (by omega))
          rw [← h] at h2
          exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)
        · intro e he
          rw [Nat.mem_divisors] at he
          refine ⟨t / e, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd he.1, he.2⟩, ?_⟩
          exact Nat.div_div_self he.1 he.2
        · intro _ _; rfl
    _ = Real.log (t : ℝ) := (log_eq_sum_vonMangoldt t).symm

lemma vaughanLambda2_eq_sum_B2 (N n : ℕ) (hn : 1 ≤ n) :
    vaughanLambda2 N n =
      - ∑ t ∈ (Finset.Icc 1 ⌊paramP N⌋₊).filter (fun t => t ∣ n), vaughanB2 N t := by
  unfold vaughanLambda2 vaughanB2
  congr 1
  have hL : (∑ d ∈ (Finset.range (n + 1)).filter (fun d : ℕ => d ∣ n ∧ (d : ℝ) ≤ vaughanU N),
      moebius d *
        ∑ e ∈ (Finset.range (n / d + 1)).filter (fun e : ℕ => e ∣ n / d ∧ (e : ℝ) ≤ vaughanV N),
          vonMangoldt e) =
      ∑ p ∈ ((Finset.range (n + 1)).filter (fun d : ℕ => d ∣ n ∧ (d : ℝ) ≤ vaughanU N)).sigma
        (fun d => (Finset.range (n / d + 1)).filter (fun e : ℕ => e ∣ n / d ∧ (e : ℝ) ≤ vaughanV N)),
        moebius p.1 * vonMangoldt p.2 := by
    refine Eq.trans ?_ (Finset.sum_sigma' _ _ (fun d e => moebius d * vonMangoldt e))
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum]
  have hR : (∑ t ∈ (Finset.Icc 1 ⌊paramP N⌋₊).filter (fun t : ℕ => t ∣ n),
      ∑ d ∈ t.divisors.filter (fun d : ℕ => (d : ℝ) ≤ vaughanU N ∧ ((t / d : ℕ) : ℝ) ≤ vaughanV N),
        moebius d * vonMangoldt (t / d)) =
      ∑ q ∈ ((Finset.Icc 1 ⌊paramP N⌋₊).filter (fun t : ℕ => t ∣ n)).sigma
        (fun t => t.divisors.filter (fun d : ℕ => (d : ℝ) ≤ vaughanU N ∧ ((t / d : ℕ) : ℝ) ≤ vaughanV N)),
        moebius q.2 * vonMangoldt (q.1 / q.2) :=
    Finset.sum_sigma' _ _ _
  rw [hL, hR]
  have hUV : vaughanU N * vaughanV N = paramP N := by
    unfold vaughanU vaughanV paramP
    exact Real.mul_self_sqrt (le_of_lt (arcCutoff_pos N))
  refine Finset.sum_bij (fun p _ => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨_, hdvd, hdU⟩, ⟨_, hevd, heV⟩⟩ := hp
    have hdpos : 0 < p.1 := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hndpos : 0 < n / p.1 := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hdpos
    have hepos : 0 < p.2 := Nat.pos_of_dvd_of_pos hevd hndpos
    have hde_dvd : p.1 * p.2 ∣ n := by
      rcases hevd with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      calc n = p.1 * (n / p.1) := (Nat.mul_div_cancel' hdvd).symm
        _ = p.1 * (p.2 * m) := by rw [hm]
        _ = (p.1 * p.2) * m := by ring
    have hde_le : ((p.1 * p.2 : ℕ) : ℝ) ≤ paramP N := by
      push_cast
      rw [← hUV]
      exact mul_le_mul hdU heV (by positivity) (vaughanU_nonneg N)
    refine ⟨⟨⟨Nat.mul_pos hdpos hepos, Nat.le_floor hde_le⟩, hde_dvd⟩, ⟨⟨dvd_mul_right _ _, by positivity⟩, hdU, ?_⟩⟩
    rw [Nat.mul_div_right _ hdpos]
    exact heV
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
    have h1 : p₁.1 = p₂.1 := by simpa using congrArg Sigma.snd heq
    have hprod : p₁.1 * p₁.2 = p₂.1 * p₂.2 := congrArg Sigma.fst heq
    have hdpos : 0 < p₁.1 := Nat.pos_of_dvd_of_pos hp₁.1.2.1 (by omega)
    rw [← h1] at hprod
    have h2 : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hdpos hprod
    cases p₁; cases p₂
    simp only at h1 h2; subst h1; subst h2; rfl
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Finset.mem_range] at hq ⊢
    obtain ⟨⟨⟨ht1, _⟩, htn⟩, ⟨⟨hdqt, _⟩, hdU, heV⟩⟩ := hq
    have hdpos : 0 < q.2 := Nat.pos_of_dvd_of_pos hdqt (by omega)
    have hdn : q.2 ∣ n := dvd_trans hdqt htn
    have hqdn : q.1 / q.2 ∣ n / q.2 := by
      rcases htn with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have hmul : q.2 * (q.1 / q.2) = q.1 := Nat.mul_div_cancel' hdqt
      have : q.2 * (n / q.2) = q.2 * ((q.1 / q.2) * m) := by
        calc q.2 * (n / q.2) = n := Nat.mul_div_cancel' hdn
          _ = q.1 * m := hm
          _ = q.2 * (q.1 / q.2) * m := by rw [hmul]
          _ = q.2 * ((q.1 / q.2) * m) := by ring
      exact Nat.eq_of_mul_eq_mul_left hdpos this
    have hdle : q.2 ≤ n := Nat.le_of_dvd (by omega) hdn
    have hndpos : 0 < n / q.2 := Nat.div_pos hdle hdpos
    have hele : q.1 / q.2 ≤ n / q.2 := Nat.le_of_dvd hndpos hqdn
    refine ⟨⟨q.2, q.1 / q.2⟩, ⟨⟨Nat.lt_succ_of_le hdle, hdn, hdU⟩, ⟨Nat.lt_succ_of_le hele, hqdn, heV⟩⟩, ?_⟩
    simp only [Nat.mul_div_cancel' hdqt]
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hp
    have hdpos : 0 < p.1 := Nat.pos_of_dvd_of_pos hp.1.2.1 (by omega)
    simp only [Nat.mul_div_right _ hdpos]

lemma F2_eq_sum_t (N : ℕ) (α : ℝ) :
    F2 N α =
      - ∑ t ∈ Finset.Icc 1 ⌊paramP N⌋₊,
          (vaughanB2 N t : ℂ) * ∑ m ∈ Finset.Icc 1 (N / t), e ((t : ℝ) * α * (m : ℝ)) := by
  unfold F2
  have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hz : (vaughanLambda2 N 0 : ℂ) * e (α * ((0 : ℕ) : ℝ)) = 0 := by
    have : vaughanLambda2 N 0 = 0 := by
      unfold vaughanLambda2
      have : (∑ d ∈ (Finset.range 1).filter (fun d : ℕ => d ∣ 0 ∧ (d : ℝ) ≤ vaughanU N),
          moebius d * ∑ e ∈ (Finset.range (0 / d + 1)).filter (fun e => e ∣ 0 / d ∧ (e : ℝ) ≤ vaughanV N),
            vonMangoldt e) = 0 := by
        apply Finset.sum_eq_zero; intro d hd
        have hd0 : d = 0 := by
          rw [Finset.mem_filter, Finset.mem_range] at hd; omega
        rw [hd0, moebius_zero, zero_mul]
      rw [this, neg_zero]
    rw [this]; simp
  rw [hz, zero_add]
  have hrew : (∑ n ∈ Finset.Icc 1 N, (vaughanLambda2 N n : ℂ) * e (α * (n : ℝ))) =
      - ∑ n ∈ Finset.Icc 1 N,
          ∑ t ∈ (Finset.Icc 1 ⌊paramP N⌋₊).filter (fun t => t ∣ n),
            (vaughanB2 N t : ℂ) * e (α * (n : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [vaughanLambda2_eq_sum_B2 N n hn.1, Complex.ofReal_neg, neg_mul, Complex.ofReal_sum, Finset.sum_mul]
  rw [hrew]
  congr 1
  have hL : (∑ n ∈ Finset.Icc 1 N,
      ∑ t ∈ (Finset.Icc 1 ⌊paramP N⌋₊).filter (fun t => t ∣ n),
        (vaughanB2 N t : ℂ) * e (α * (n : ℝ))) =
      ∑ p ∈ (Finset.Icc 1 N).sigma (fun n => (Finset.Icc 1 ⌊paramP N⌋₊).filter (fun t => t ∣ n)),
        (vaughanB2 N p.2 : ℂ) * e (α * (p.1 : ℝ)) :=
    Finset.sum_sigma' _ _ _
  rw [hL]
  have hR : (∑ t ∈ Finset.Icc 1 ⌊paramP N⌋₊,
      (vaughanB2 N t : ℂ) * ∑ m ∈ Finset.Icc 1 (N / t), e ((t : ℝ) * α * (m : ℝ))) =
      ∑ q ∈ (Finset.Icc 1 ⌊paramP N⌋₊).sigma (fun t => Finset.Icc 1 (N / t)),
        (vaughanB2 N q.1 : ℂ) * e ((q.1 : ℝ) * α * (q.2 : ℝ)) := by
    refine Eq.trans ?_ (Finset.sum_sigma' _ _ (fun (t m : ℕ) =>
      (vaughanB2 N t : ℂ) * e ((t : ℝ) * α * (m : ℝ))))
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.mul_sum]
  rw [hR]
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hp ⊢
    obtain ⟨⟨hn1, hnN⟩, ⟨⟨ht1, htP⟩, htn⟩⟩ := hp
    exact ⟨⟨ht1, htP⟩, ⟨Nat.div_pos (Nat.le_of_dvd (by omega) htn) ht1, Nat.div_le_div_right hnN⟩⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hp₁ hp₂
    have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
    have hq : p₁.1 / p₁.2 = p₂.1 / p₂.2 := by simpa using congrArg Sigma.snd heq
    have h1 : p₁.1 = p₂.1 := by
      calc p₁.1 = p₁.2 * (p₁.1 / p₁.2) := (Nat.mul_div_cancel' hp₁.2.2).symm
        _ = p₂.2 * (p₂.1 / p₂.2) := by rw [hq, h2]
        _ = p₂.1 := Nat.mul_div_cancel' hp₂.2.2
    cases p₁; cases p₂; simp only at h1 h2; subst h1; subst h2; rfl
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hq ⊢
    obtain ⟨⟨ht1, htP⟩, ⟨hm1, hmN⟩⟩ := hq
    have htm_le : q.1 * q.2 ≤ N := le_trans (Nat.mul_le_mul_left q.1 hmN) (Nat.mul_div_le N q.1)
    refine ⟨⟨q.1 * q.2, q.1⟩, ⟨⟨Nat.mul_pos ht1 hm1, htm_le⟩, ⟨⟨ht1, htP⟩, dvd_mul_right _ _⟩⟩, ?_⟩
    simp only [Nat.mul_div_right _ ht1]
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hp
    congr 1
    have hmul : (p.2 : ℝ) * ((p.1 / p.2 : ℕ) : ℝ) = (p.1 : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hp.2.2
    congr 1
    calc α * (p.1 : ℝ) = α * ((p.2 : ℝ) * ((p.1 / p.2 : ℕ) : ℝ)) := by rw [hmul]
      _ = (p.2 : ℝ) * α * ((p.1 / p.2 : ℕ) : ℝ) := by ring

/-! ## Section 3: Farey centers and the minor-arc L² square-integral lemma -/

/-- Reduced Farey fractions `(a, q)` with `1 ≤ q ≤ Y`, `0 ≤ a < q`, `gcd(a, q) = 1`. -/
def farey (Y : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range Y) ×ˢ (Finset.Icc 1 Y)).filter (fun p => p.1 < p.2 ∧ Nat.Coprime p.1 p.2)

lemma zero_one_mem_farey {Y : ℕ} (hY : 1 ≤ Y) : (0, 1) ∈ farey Y := by
  simp [farey]; omega

lemma measurable_distToInteger : Measurable distToInteger := by
  unfold distToInteger
  have hf : Measurable (fun x : ℝ => (Int.floor x : ℝ)) :=
    measurable_from_top.comp Int.measurable_floor
  have hc : Measurable (fun x : ℝ => (Int.ceil x : ℝ)) :=
    measurable_from_top.comp Int.measurable_ceil
  exact (measurable_id.sub hf).min (hc.sub measurable_id)

lemma farey_nonempty {Y : ℕ} (hY : 1 ≤ Y) : (farey Y).Nonempty :=
  ⟨(0, 1), zero_one_mem_farey hY⟩

/-- For any `x : ℝ`, there exists `r : ℤ` with `|x - r| = distToInteger x ≤ 1/2`. -/
lemma exists_int_distToInteger (x : ℝ) :
    ∃ r : ℤ, |x - (r : ℝ)| = distToInteger x ∧ distToInteger x ≤ 1 / 2 := by
  have hfl : (Int.floor x : ℝ) ≤ x := Int.floor_le x
  have hcl : x ≤ (Int.ceil x : ℝ) := Int.le_ceil x
  have hdiff : (Int.ceil x : ℝ) - (Int.floor x : ℝ) ≤ 1 := by
    have h1 : Int.ceil x ≤ Int.floor x + 1 := by
      have : x < (Int.floor x : ℝ) + 1 := Int.lt_floor_add_one x
      exact Int.ceil_le.mpr (by push_cast; linarith)
    have h2 : (Int.ceil x : ℝ) ≤ (Int.floor x : ℝ) + 1 := by exact_mod_cast h1
    linarith
  unfold distToInteger
  by_cases h : x - (Int.floor x : ℝ) ≤ (Int.ceil x : ℝ) - x
  · refine ⟨Int.floor x, ?_, ?_⟩
    · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr hfl)]
    · rw [min_eq_left h]; linarith
  · push Not at h
    refine ⟨Int.ceil x, ?_, ?_⟩
    · rw [min_eq_right h.le, abs_of_nonpos (sub_nonpos.mpr hcl)]; ring
    · rw [min_eq_right h.le]; linarith

/-- Every `t ∈ [1, Y]` reduces to a Farey center `(a, q) ∈ farey Y` with `q ∣ t` and
`distToInteger (t * α) = t * distToInteger (α - a / q)`. -/
lemma exists_farey_of_mul {Y t : ℕ} (ht1 : 1 ≤ t) (htY : t ≤ Y) (α : ℝ) :
    ∃ c ∈ farey Y, c.2 ∣ t ∧
      distToInteger ((t : ℝ) * α) = (t : ℝ) * distToInteger (α - (c.1 : ℝ) / (c.2 : ℝ)) := by
  obtain ⟨r, hr_eq, hr_half⟩ := exists_int_distToInteger ((t : ℝ) * α)
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  let m : ℕ := (r % (t : ℤ)).toNat
  have hm_nonneg : (0 : ℤ) ≤ r % (t : ℤ) := Int.emod_nonneg r (by exact_mod_cast (by omega : t ≠ 0))
  have hm_lt_int : r % (t : ℤ) < (t : ℤ) := Int.emod_lt_of_pos r (by exact_mod_cast ht1)
  have hm_cast : (m : ℤ) = r % (t : ℤ) := Int.toNat_of_nonneg hm_nonneg
  have hm_lt : m < t := by omega
  let k : ℤ := r / (t : ℤ)
  have hr_decomp : r = (m : ℤ) + (t : ℤ) * k := by
    have := Int.emod_add_mul_ediv r (t : ℤ)
    linarith [hm_cast]
  let g : ℕ := Nat.gcd m t
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right m ht1
  let a : ℕ := m / g
  let q : ℕ := t / g
  have hgdvd_m : g ∣ m := Nat.gcd_dvd_left m t
  have hgdvd_t : g ∣ t := Nat.gcd_dvd_right m t
  have hqpos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd ht1 hgdvd_t) hgpos
  have hq_dvd : q ∣ t := Nat.div_dvd_of_dvd hgdvd_t
  have hq_le_t : q ≤ t := Nat.div_le_self t g
  have ha_lt_q : a < q := by
    have : g * a < g * q := by
      rw [Nat.mul_div_cancel' hgdvd_m, Nat.mul_div_cancel' hgdvd_t]
      exact hm_lt
    exact Nat.lt_of_mul_lt_mul_left this
  have hcop : Nat.Coprime a q := Nat.coprime_div_gcd_div_gcd hgpos
  have hmem : (a, q) ∈ farey Y := by
    simp only [farey, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    exact ⟨⟨by omega, ⟨hqpos, by omega⟩⟩, ha_lt_q, hcop⟩
  refine ⟨(a, q), hmem, hq_dvd, ?_⟩
  have haq_eq : (a : ℝ) / (q : ℝ) = (m : ℝ) / (t : ℝ) := by
    have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have htne : (t : ℝ) ≠ 0 := ne_of_gt htpos
    rw [div_eq_div_iff hqne htne]
    have hm1 : g * a = m := Nat.mul_div_cancel' hgdvd_m
    have ht1' : g * q = t := Nat.mul_div_cancel' hgdvd_t
    have : (g : ℝ) * ((a : ℝ) * (t : ℝ)) = (g : ℝ) * ((m : ℝ) * (q : ℝ)) := by
      calc (g : ℝ) * ((a : ℝ) * (t : ℝ))
          = ((g * a : ℕ) : ℝ) * (t : ℝ) := by push_cast; ring
        _ = (m : ℝ) * ((g * q : ℕ) : ℝ) := by rw [hm1, ht1']
        _ = (g : ℝ) * ((m : ℝ) * (q : ℝ)) := by push_cast; ring
    exact mul_left_cancel₀ (by exact_mod_cast (ne_of_gt hgpos)) this
  have hshift : α - (a : ℝ) / (q : ℝ) = (α - (r : ℝ) / (t : ℝ)) + (k : ℝ) := by
    rw [haq_eq]
    have hrc : (r : ℝ) = (m : ℝ) + (t : ℝ) * (k : ℝ) := by exact_mod_cast hr_decomp
    rw [hrc]
    field_simp [ne_of_gt htpos]
    ring
  rw [hshift, distToInteger_add_int]
  have habs_le : |α - (r : ℝ) / (t : ℝ)| ≤ 1 / 2 := by
    have heq : α - (r : ℝ) / (t : ℝ) = ((t : ℝ) * α - (r : ℝ)) / (t : ℝ) := by
      field_simp [ne_of_gt htpos]
    rw [heq, abs_div, abs_of_pos htpos, hr_eq]
    have htge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    calc distToInteger ((t : ℝ) * α) / (t : ℝ)
        ≤ (1 / 2) / 1 := div_le_div₀ (by norm_num) hr_half zero_lt_one htge1
      _ = 1 / 2 := by ring
  have hd_eq : distToInteger (α - (r : ℝ) / (t : ℝ)) = |α - (r : ℝ) / (t : ℝ)| := by
    by_cases hnn : 0 ≤ α - (r : ℝ) / (t : ℝ)
    · rw [abs_of_nonneg hnn] at habs_le ⊢
      exact distToInteger_eq_self _ hnn habs_le
    · push Not at hnn
      rw [abs_of_neg hnn] at habs_le ⊢
      rw [← distToInteger_neg]
      exact distToInteger_eq_self _ (by linarith) habs_le
  rw [hd_eq]
  have heq : α - (r : ℝ) / (t : ℝ) = ((t : ℝ) * α - (r : ℝ)) / (t : ℝ) := by
    field_simp [ne_of_gt htpos]
  rw [heq, abs_div, abs_of_pos htpos, hr_eq]
  field_simp [ne_of_gt htpos]

/-- On minor arcs, every Farey center with `q ≤ P` has distance strictly greater than `Δ_q`. -/
lemma minorArc_dist_gt {N Y : ℕ} (hYP : (Y : ℝ) ≤ paramP N) {α : ℝ} (hα : α ∈ minorArcs N)
    {c : ℕ × ℕ} (hc : c ∈ farey Y) :
    arcHalfWidth N c.2 < distToInteger (α - (c.1 : ℝ) / (c.2 : ℝ)) := by
  by_contra hle
  push Not at hle
  simp only [farey, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hc
  obtain ⟨⟨_, ⟨hq1, hqY⟩⟩, haq, hcop⟩ := hc
  have hqP : (c.2 : ℝ) ≤ arcCutoff N := by
    calc (c.2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hqY
      _ ≤ paramP N := hYP
  exact hα.2 ⟨hα.1.1, hα.1.2, c.2, hq1, hqP, c.1, haq, hcop, hle⟩

lemma minorArc_mul_dist_pos {N Y t : ℕ} (hN : 0 < N) (hYP : (Y : ℝ) ≤ paramP N)
    (ht1 : 1 ≤ t) (htY : t ≤ Y) {α : ℝ} (hα : α ∈ minorArcs N) :
    0 < distToInteger ((t : ℝ) * α) := by
  obtain ⟨c, hc, _, hEq⟩ := exists_farey_of_mul ht1 htY α
  rw [hEq]
  have hgt := minorArc_dist_gt hYP hα hc
  have hw_pos : 0 < arcHalfWidth N c.2 := by
    simp only [farey, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hc
    unfold arcHalfWidth
    have hqpos : (0 : ℝ) < (c.2 : ℝ) := by exact_mod_cast hc.1.2.1
    have hQpos : 0 < arcScale N := arcScale_pos N hN
    positivity
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  exact mul_pos htpos (lt_trans hw_pos hgt)

/-- Two distinct Farey fractions of order `Y` are separated by at least `1 / Y²` on `ℝ / ℤ`. -/
lemma farey_dist_ge {Y : ℕ} {c₁ c₂ : ℕ × ℕ} (h1 : c₁ ∈ farey Y) (h2 : c₂ ∈ farey Y)
    (hne : c₁ ≠ c₂) :
    1 / ((Y : ℝ) ^ 2) ≤ distToInteger ((c₁.1 : ℝ) / (c₁.2 : ℝ) - (c₂.1 : ℝ) / (c₂.2 : ℝ)) := by
  simp only [farey, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at h1 h2
  obtain ⟨⟨_, ⟨hq1, hq1Y⟩⟩, ha1, hcop1⟩ := h1
  obtain ⟨⟨_, ⟨hq2, hq2Y⟩⟩, ha2, hcop2⟩ := h2
  obtain ⟨m, hm_eq, _⟩ := exists_int_distToInteger ((c₁.1 : ℝ) / (c₁.2 : ℝ) - (c₂.1 : ℝ) / (c₂.2 : ℝ))
  rw [← hm_eq]
  have hq1pos : (0 : ℝ) < (c₁.2 : ℝ) := by exact_mod_cast hq1
  have hq2pos : (0 : ℝ) < (c₂.2 : ℝ) := by exact_mod_cast hq2
  let num : ℤ := (c₁.1 : ℤ) * (c₂.2 : ℤ) - (c₂.1 : ℤ) * (c₁.2 : ℤ) - m * (c₁.2 : ℤ) * (c₂.2 : ℤ)
  have hnum_ne : num ≠ 0 := by
    intro h0
    have h0' : (c₁.1 : ℤ) * (c₂.2 : ℤ) - (c₂.1 : ℤ) * (c₁.2 : ℤ) - m * (c₁.2 : ℤ) * (c₂.2 : ℤ) = 0 := h0
    have hreal : (c₁.1 : ℝ) / (c₁.2 : ℝ) - (c₂.1 : ℝ) / (c₂.2 : ℝ) = (m : ℝ) := by
      have h0r : (c₁.1 : ℝ) * (c₂.2 : ℝ) - (c₂.1 : ℝ) * (c₁.2 : ℝ) - (m : ℝ) * (c₁.2 : ℝ) * (c₂.2 : ℝ) = 0 := by
        exact_mod_cast h0'
      field_simp [ne_of_gt hq1pos, ne_of_gt hq2pos]
      linarith
    have hf1_nn : (0 : ℝ) ≤ (c₁.1 : ℝ) / (c₁.2 : ℝ) := by positivity
    have hf1_lt : (c₁.1 : ℝ) / (c₁.2 : ℝ) < 1 := (div_lt_one hq1pos).mpr (by exact_mod_cast ha1)
    have hf2_nn : (0 : ℝ) ≤ (c₂.1 : ℝ) / (c₂.2 : ℝ) := by positivity
    have hf2_lt : (c₂.1 : ℝ) / (c₂.2 : ℝ) < 1 := (div_lt_one hq2pos).mpr (by exact_mod_cast ha2)
    have hm0 : m = 0 := by
      have hlt1 : (m : ℝ) < 1 := by linarith
      have hgt1 : (-1 : ℝ) < (m : ℝ) := by linarith
      have h1' : m < 1 := by exact_mod_cast hlt1
      have h2' : -1 < m := by exact_mod_cast hgt1
      omega
    rw [hm0] at h0'
    have hmul : c₁.1 * c₂.2 = c₂.1 * c₁.2 := by omega
    have hq1_dvd : c₁.2 ∣ c₂.2 := by
      have : c₁.2 ∣ c₁.1 * c₂.2 := ⟨c₂.1, by linarith⟩
      exact hcop1.symm.dvd_of_dvd_mul_left this
    have hq2_dvd : c₂.2 ∣ c₁.2 := by
      have : c₂.2 ∣ c₂.1 * c₁.2 := ⟨c₁.1, by linarith⟩
      exact hcop2.symm.dvd_of_dvd_mul_left this
    have hqeq : c₁.2 = c₂.2 := Nat.dvd_antisymm hq1_dvd hq2_dvd
    rw [hqeq] at hmul
    have haeq : c₁.1 = c₂.1 := Nat.eq_of_mul_eq_mul_right hq2 hmul
    exact hne (Prod.ext haeq hqeq)
  have hnum_ge : (1 : ℝ) ≤ |(num : ℝ)| := by
    have : (1 : ℤ) ≤ |num| := Int.one_le_abs hnum_ne
    exact_mod_cast this
  have hfrac : (c₁.1 : ℝ) / (c₁.2 : ℝ) - (c₂.1 : ℝ) / (c₂.2 : ℝ) - (m : ℝ) =
      (num : ℝ) / ((c₁.2 : ℝ) * (c₂.2 : ℝ)) := by
    have hnr : (num : ℝ) = (c₁.1 : ℝ) * (c₂.2 : ℝ) - (c₂.1 : ℝ) * (c₁.2 : ℝ) - (m : ℝ) * (c₁.2 : ℝ) * (c₂.2 : ℝ) := by
      simp [num]
    rw [hnr]
    field_simp [ne_of_gt hq1pos, ne_of_gt hq2pos]
  rw [hfrac, abs_div, abs_of_pos (mul_pos hq1pos hq2pos)]
  have hprod_le : (c₁.2 : ℝ) * (c₂.2 : ℝ) ≤ (Y : ℝ) ^ 2 := by
    have h1' : (c₁.2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hq1Y
    have h2' : (c₂.2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hq2Y
    nlinarith
  exact div_le_div₀ (by norm_num) hnum_ge (mul_pos hq1pos hq2pos) hprod_le

/-- Harmonic sum over `Icc 1 K`: `∑_{k=1}^K 1/k ≤ 1 + log K` (`K ≥ 1`). -/
lemma sum_Icc_inv_le (K : ℕ) (hK : 1 ≤ K) :
    (∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹) ≤ 1 + Real.log (K : ℝ) := by
  have hrew : (∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹) =
      ∑ j ∈ Finset.range ((K - 1) + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [one_div]
      congr 2; omega
  rw [hrew]
  have h := harmonic_le (K - 1)
  have hKeq : K - 1 + 1 = K := by omega
  simpa [hKeq] using h

/-- Elementary sum bound: `∑_{q=1}^Y (1 + log(Y/q))² ≤ 32 * Y`. -/
lemma sum_one_add_log_div_sq_le (Y : ℕ) (hY : 1 ≤ Y) :
    (∑ q ∈ Finset.Icc 1 Y, (1 + Real.log ((Y : ℝ) / (q : ℝ))) ^ 2) ≤ 32 * (Y : ℝ) := by
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hpt : ∀ q ∈ Finset.Icc 1 Y,
      (1 + Real.log ((Y : ℝ) / (q : ℝ))) ^ 2 ≤ 16 * Real.sqrt (Y : ℝ) * (Real.sqrt (q : ℝ))⁻¹ := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.1
    set x : ℝ := (Y : ℝ) / (q : ℝ) with hxdef
    have hx1 : 1 ≤ x := (one_le_div hqpos).mpr (by exact_mod_cast hq.2)
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hlog_le : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos _)
    rw [Real.log_rpow hxpos] at hlog_le
    have hlin : 1 + Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by linarith
    have hnn : 0 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx1]
    have hsq : (1 + Real.log x) ^ 2 ≤ (4 * x ^ (1 / 4 : ℝ)) ^ 2 := by
      nlinarith [mul_le_mul hlin hlin hnn (by positivity)]
    have hrpow : (x ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le, Real.sqrt_eq_rpow]
      norm_num
    have hsqrt_div : Real.sqrt x = Real.sqrt (Y : ℝ) * (Real.sqrt (q : ℝ))⁻¹ := by
      rw [hxdef, Real.sqrt_div hYpos.le, div_eq_mul_inv]
    calc (1 + Real.log x) ^ 2
        ≤ (4 * x ^ (1 / 4 : ℝ)) ^ 2 := hsq
      _ = 16 * (x ^ (1 / 4 : ℝ)) ^ 2 := by ring
      _ = 16 * Real.sqrt x := by rw [hrpow]
      _ = 16 * Real.sqrt (Y : ℝ) * (Real.sqrt (q : ℝ))⁻¹ := by rw [hsqrt_div]; ring
  have hsum_inv_sqrt : ∀ n : ℕ, (∑ q ∈ Finset.Icc 1 n, (Real.sqrt (q : ℝ))⁻¹) ≤ 2 * Real.sqrt (n : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep : (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ ≤
          2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
        have hs1 : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have hs0 : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
        have hle : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
        have hdiff_sq : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
            (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
          have h1 := Real.mul_self_sqrt (show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by positivity)
          have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ (k : ℝ) by positivity)
          have h3 : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
          nlinarith
        have hsum_le : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤
            2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by linarith
        have hmul : 1 ≤ 2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
            Real.sqrt ((k + 1 : ℕ) : ℝ) := by
          nlinarith [mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr hle)]
        rw [inv_eq_one_div, div_le_iff₀ hs1]
        linarith
      linarith
  calc (∑ q ∈ Finset.Icc 1 Y, (1 + Real.log ((Y : ℝ) / (q : ℝ))) ^ 2)
      ≤ ∑ q ∈ Finset.Icc 1 Y, 16 * Real.sqrt (Y : ℝ) * (Real.sqrt (q : ℝ))⁻¹ :=
        Finset.sum_le_sum hpt
    _ = 16 * Real.sqrt (Y : ℝ) * ∑ q ∈ Finset.Icc 1 Y, (Real.sqrt (q : ℝ))⁻¹ := by
        rw [← Finset.mul_sum]
    _ ≤ 16 * Real.sqrt (Y : ℝ) * (2 * Real.sqrt (Y : ℝ)) :=
        mul_le_mul_of_nonneg_left (hsum_inv_sqrt Y) (by positivity)
    _ = 32 * (Real.sqrt (Y : ℝ) * Real.sqrt (Y : ℝ)) := by ring
    _ = 32 * (Y : ℝ) := by rw [Real.mul_self_sqrt hYpos.le]

/-- Single-center truncated inverse-square integral:
`∫_{[0,1]} (if δ < dist(α - a₀) then dist(α - a₀)⁻² else 0) dα ≤ 2 / δ`. -/
lemma integral_truncated_inv_dist_sq_le (a₀ δ : ℝ) (hδ : 0 < δ) :
    ∫ α in Set.Icc (0 : ℝ) 1,
      (if δ < distToInteger (α - a₀) then ((distToInteger (α - a₀))⁻¹) ^ 2 else 0)
    ≤ 2 / δ := by
  let h : ℝ → ℝ := fun α =>
    if δ < distToInteger (α - a₀) then ((distToInteger (α - a₀))⁻¹) ^ 2 else 0
  have hper : Function.Periodic h 1 := by
    intro α
    simp only [h]
    have h1 : α + 1 - a₀ = (α - a₀) + (1 : ℤ) := by push_cast; ring
    rw [h1, distToInteger_add_int]
  have hshift_eq : ∫ α in Set.Icc (0 : ℝ) 1, h α = ∫ β in (0 : ℝ)..1, h (β + a₀) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hp := hper.intervalIntegral_add_eq a₀ 0
    rw [zero_add] at hp
    rw [← hp]
    simpa [add_comm] using
      (intervalIntegral.integral_comp_add_right (f := h) (a := 0) (b := 1) a₀).symm
  rw [hshift_eq]
  -- Simplify h (β + a₀) = if δ < distToInteger β then distToInteger β ⁻² else 0
  have hsimp : ∀ β : ℝ, h (β + a₀) =
      if δ < distToInteger β then ((distToInteger β)⁻¹) ^ 2 else 0 := by
    intro β; simp [h]
  simp_rw [hsimp]
  by_cases hδhalf : 1 / 2 ≤ δ
  · have hzero : ∀ β ∈ Set.uIcc (0 : ℝ) 1,
        (if δ < distToInteger β then ((distToInteger β)⁻¹) ^ 2 else 0) = 0 := by
      intro β _
      obtain ⟨_, _, hhalf⟩ := exists_int_distToInteger β
      rw [if_neg (by linarith)]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
    positivity
  · push Not at hδhalf
    let f : ℝ → ℝ := fun β => if δ < distToInteger β then ((distToInteger β)⁻¹) ^ 2 else 0
    have hf_meas : Measurable f := by
      exact Measurable.ite (measurableSet_lt measurable_const measurable_distToInteger)
        ((measurable_distToInteger.inv).pow_const 2) measurable_const
    have hf_bdd : ∀ β, ‖f β‖ ≤ (δ⁻¹) ^ 2 := by
      intro β
      simp only [f, Real.norm_eq_abs]
      split_ifs with hlt
      · rw [abs_of_nonneg (sq_nonneg _)]
        have hinv : (distToInteger β)⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hlt.le
        exact pow_le_pow_left₀ (inv_nonneg.mpr (lt_trans hδ hlt).le) hinv 2
      · rw [abs_zero]; exact sq_nonneg _
    have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b := by
      intro a b
      rw [intervalIntegrable_iff]
      exact IntegrableOn.of_bound (by simp [Real.volume_uIoc])
        hf_meas.aestronglyMeasurable ((δ⁻¹) ^ 2) (ae_of_all _ hf_bdd)
    -- Split [0, 1] into [0, δ], [δ, 1/2], [1/2, 1-δ], [1-δ, 1]
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals (hf_int 0 δ) (hf_int δ (1 / 2))).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals (hf_int (1 / 2) (1 - δ)) (hf_int (1 - δ) 1)).symm
    have hsplit3 := (intervalIntegral.integral_add_adjacent_intervals (hf_int 0 (1 / 2)) (hf_int (1 / 2) 1)).symm
    change ∫ β in (0 : ℝ)..1, f β ≤ 2 / δ
    rw [hsplit3, hsplit1, hsplit2]
    -- Piece 1: [0, δ] is 0
    have hp1 : ∫ β in (0 : ℝ)..δ, f β = 0 := by
      trans (∫ _β in (0 : ℝ)..δ, (0 : ℝ))
      · apply intervalIntegral.integral_congr
        intro β hβ
        rw [Set.uIcc_of_le hδ.le] at hβ
        have hd : distToInteger β = β := distToInteger_eq_self β hβ.1 (by linarith [hβ.2])
        simp [f, hd, not_lt.mpr hβ.2]
      · exact intervalIntegral.integral_zero
    -- Piece 4: [1-δ, 1] is 0
    have hp4 : ∫ β in (1 - δ)..1, f β = 0 := by
      trans (∫ _β in (1 - δ)..1, (0 : ℝ))
      · apply intervalIntegral.integral_congr
        intro β hβ
        rw [Set.uIcc_of_le (by linarith : 1 - δ ≤ 1)] at hβ
        have hd : distToInteger β = 1 - β := by
          rw [distToInteger_eq_min_sub β (by linarith [hβ.1]) hβ.2, min_eq_right (by linarith [hβ.1])]
        simp [f, hd, show ¬ δ < 1 - β by linarith [hβ.1]]
      · exact intervalIntegral.integral_zero
    -- Piece 2: [δ, 1/2] ≤ ∫_δ^{1/2} β⁻² = 1/δ - 2 ≤ 1/δ
    have hp2 : ∫ β in δ..(1 / 2), f β ≤ 1 / δ := by
      have hinv2 : ∫ β in δ..(1 / 2), (β ^ 2)⁻¹ = δ⁻¹ - (1 / 2 : ℝ)⁻¹ := by
        have hderiv : ∀ x ∈ Set.uIcc δ (1 / 2), HasDerivAt (fun y : ℝ => -y⁻¹) (x ^ 2)⁻¹ x := by
          intro x hx
          rw [Set.uIcc_of_le hδhalf.le] at hx
          have hxne : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hδ hx.1)
          change HasDerivAt (-(fun y : ℝ => y⁻¹)) (x ^ 2)⁻¹ x
          simpa using (hasDerivAt_inv hxne).neg
        have hint : IntervalIntegrable (fun x : ℝ => (x ^ 2)⁻¹) volume δ (1 / 2) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hδhalf.le]
          refine ContinuousOn.inv₀ (continuous_id.pow 2).continuousOn ?_
          intro x hx
          exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hδ hx.1))
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
        linarith
      have hle2 : ∫ β in δ..(1 / 2), f β ≤ ∫ β in δ..(1 / 2), (β ^ 2)⁻¹ := by
        apply intervalIntegral.integral_mono_on hδhalf.le (hf_int δ (1 / 2))
        · refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hδhalf.le]
          refine ContinuousOn.inv₀ (continuous_id.pow 2).continuousOn ?_
          intro x hx; exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hδ hx.1))
        · intro β hβ
          have hd : distToInteger β = β := distToInteger_eq_self β (le_trans hδ.le hβ.1) hβ.2
          simp only [f, hd]
          split_ifs
          · rw [inv_pow]
          · positivity
      rw [hinv2] at hle2
      have hhalf2 : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
      have hsub : δ⁻¹ - (1 / 2 : ℝ)⁻¹ ≤ δ⁻¹ := by linarith
      simpa only [one_div] using hle2.trans hsub
    -- Piece 3: [1/2, 1-δ] by reflection β ↦ 1 - β equals Piece 2
    have hp3 : ∫ β in (1 / 2)..(1 - δ), f β = ∫ β in δ..(1 / 2), f β := by
      have href : ∀ β : ℝ, f (1 - β) = f β := by
        intro β
        simp only [f]
        have h1 : (1 : ℝ) - β = -β + (1 : ℤ) := by push_cast; ring
        rw [h1, distToInteger_add_int, distToInteger_neg]
      have hcomp := intervalIntegral.integral_comp_sub_left (f := f) (a := (1 / 2 : ℝ)) (b := 1 - δ) (1 : ℝ)
      simp only [show (1 : ℝ) - (1 - δ) = δ by ring, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] at hcomp
      rw [← hcomp]
      apply intervalIntegral.integral_congr
      intro β _
      exact (href β).symm
    rw [hp1, hp4, hp3]
    have h2div : 2 / δ = 1 / δ + 1 / δ := by ring
    linarith [hp2, h2div]

/-- Core Minor-Arc L² Square-Integral Lemma:
For `1 ≤ Y ≤ P` and `N ≥ 1`,
`∫_{𝔪} (∑_{1 ≤ t ≤ Y} ‖t α‖⁻¹)² dα ≤ 128 * Y * Q + 8 * Y⁶`. -/
theorem integral_minorArcs_sum_inv_dist_sq (N Y : ℕ) (hN : 0 < N) (hY1 : 1 ≤ Y)
    (hYP : (Y : ℝ) ≤ paramP N) :
    ∫ α in minorArcs N, (∑ t ∈ Finset.Icc 1 Y, (distToInteger ((t : ℝ) * α))⁻¹) ^ 2
      ≤ 128 * (Y : ℝ) * paramQ N + 8 * (Y : ℝ) ^ 6 := by
  let G : ℝ → ℝ := fun α => ∑ t ∈ Finset.Icc 1 Y, (distToInteger ((t : ℝ) * α))⁻¹
  let h : (ℕ × ℕ) → ℝ → ℝ := fun c α =>
    if arcHalfWidth N c.2 < distToInteger (α - (c.1 : ℝ) / (c.2 : ℝ)) then
      ((1 + Real.log ((Y : ℝ) / (c.2 : ℝ))) / ((c.2 : ℝ) * distToInteger (α - (c.1 : ℝ) / (c.2 : ℝ)))) ^ 2
    else 0
  have hQpos : 0 < paramQ N := arcScale_pos N hN
  -- Step 1: Pointwise bound on minorArcs N:
  -- G(α)² ≤ 2 * ∑_{c ∈ farey Y} h c α + 8 * Y⁶
  have hpt : ∀ α ∈ minorArcs N,
      (G α) ^ 2 ≤ 2 * (∑ c ∈ farey Y, h c α) + 8 * (Y : ℝ) ^ 6 := by
    intro α hα
    -- Choose nearest Farey center c₀
    obtain ⟨c₀, hc₀_mem, hc₀_min⟩ :=
      Finset.exists_min_image (farey Y) (fun c => distToInteger (α - (c.1 : ℝ) / (c.2 : ℝ)))
        (farey_nonempty hY1)
    -- For each t ∈ Icc 1 Y, pick its reduced Farey center
    have hpick : ∀ t ∈ Finset.Icc 1 Y,
        ∃ c ∈ farey Y, c.2 ∣ t ∧
          distToInteger ((t : ℝ) * α) = (t : ℝ) * distToInteger (α - (c.1 : ℝ) / (c.2 : ℝ)) :=
      fun t ht => exists_farey_of_mul (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2 α
    let Snear : Finset ℕ := (Finset.Icc 1 Y).filter (fun t =>
      c₀.2 ∣ t ∧ distToInteger ((t : ℝ) * α) = (t : ℝ) * distToInteger (α - (c₀.1 : ℝ) / (c₀.2 : ℝ)))
    let Sfar : Finset ℕ := (Finset.Icc 1 Y).filter (fun t =>
      ¬ (c₀.2 ∣ t ∧ distToInteger ((t : ℝ) * α) = (t : ℝ) * distToInteger (α - (c₀.1 : ℝ) / (c₀.2 : ℝ))))
    have hG_split : G α =
        (∑ t ∈ Snear, (distToInteger ((t : ℝ) * α))⁻¹) +
        (∑ t ∈ Sfar, (distToInteger ((t : ℝ) * α))⁻¹) := by
      unfold G
      exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 Y) _ _).symm
    -- Bound near sum
    have hnear_le : (∑ t ∈ Snear, (distToInteger ((t : ℝ) * α))⁻¹) ≤
        (1 + Real.log ((Y : ℝ) / (c₀.2 : ℝ))) /
          ((c₀.2 : ℝ) * distToInteger (α - (c₀.1 : ℝ) / (c₀.2 : ℝ))) := by
      have hc₀_info := hc₀_mem
      simp only [farey, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hc₀_info
      have hq0_pos : 1 ≤ c₀.2 := hc₀_info.1.2.1
      have hq0_Y : c₀.2 ≤ Y := hc₀_info.1.2.2
      have hd0_gt : arcHalfWidth N c₀.2 < distToInteger (α - (c₀.1 : ℝ) / (c₀.2 : ℝ)) :=
        minorArc_dist_gt hYP hα hc₀_mem
      have hd0_pos : 0 < distToInteger (α - (c₀.1 : ℝ) / (c₀.2 : ℝ)) := by
        have hw : 0 < arcHalfWidth N c₀.2 := by
          unfold arcHalfWidth
          have : (0 : ℝ) < (c₀.2 : ℝ) := by exact_mod_cast hq0_pos
          positivity
        linarith
      have hq0_rpos : (0 : ℝ) < (c₀.2 : ℝ) := by exact_mod_cast hq0_pos
      have hsub : Snear.image (fun t => t / c₀.2) ⊆ Finset.Icc 1 (Y / c₀.2) := by
        intro k hk
        rw [Finset.mem_image] at hk
        rcases hk with ⟨t, ht, rfl⟩
        rw [Finset.mem_filter, Finset.mem_Icc] at ht
        rw [Finset.mem_Icc]
        exact ⟨Nat.div_pos (Nat.le_of_dvd ht.1.1 ht.2.1) hq0_pos, Nat.div_le_div_right ht.1.2⟩
      have hsum_eq : (∑ t ∈ Snear, (distToInteger ((t : ℝ) * α))⁻¹) =
          (∑ t ∈ Snear, (((t / c₀.2 : ℕ) : ℝ)⁻¹)) /
            ((c₀.2 : ℝ) * distToInteger (α - (c₀.1 : ℝ) / (c₀.2 : ℝ))) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro t ht
        rw [Finset.mem_filter] at ht
        rw [ht.2.2]
        have htmul : (t : ℝ) = (c₀.2 : ℝ) * ((t / c₀.2 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' ht.2.1).symm
        rw [htmul]
        have hkpos : (0 : ℝ) < ((t / c₀.2 : ℕ) : ℝ) := by
          rw [Finset.mem_Icc] at ht
          exact_mod_cast Nat.div_pos (Nat.le_of_dvd ht.1.1 ht.2.1) hq0_pos
        field_simp [ne_of_gt hq0_rpos, ne_of_gt hkpos, ne_of_gt hd0_pos]
      rw [hsum_eq]
      have hsum_le : (∑ t ∈ Snear, (((t / c₀.2 : ℕ) : ℝ)⁻¹)) ≤
          ∑ k ∈ Finset.Icc 1 (Y / c₀.2), (k : ℝ)⁻¹ := by
        have hinj : Set.InjOn (fun t => t / c₀.2) (Snear : Set ℕ) := by
          intro t₁ ht₁ t₂ ht₂ hEq
          dsimp only at hEq
          rw [Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
          calc t₁ = c₀.2 * (t₁ / c₀.2) := (Nat.mul_div_cancel' ht₁.2.1).symm
            _ = c₀.2 * (t₂ / c₀.2) := by rw [hEq]
            _ = t₂ := Nat.mul_div_cancel' ht₂.2.1
        have himg : (∑ k ∈ Snear.image (fun t => t / c₀.2), (k : ℝ)⁻¹) =
            ∑ t ∈ Snear, (((t / c₀.2 : ℕ) : ℝ)⁻¹) :=
          Finset.sum_image (f := fun k : ℕ => (k : ℝ)⁻¹) hinj
        rw [← himg]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)
      have hK1 : 1 ≤ Y / c₀.2 := Nat.div_pos hq0_Y hq0_pos
      have hharm : (∑ k ∈ Finset.Icc 1 (Y / c₀.2), (k : ℝ)⁻¹) ≤ 1 + Real.log ((Y : ℝ) / (c₀.2 : ℝ)) := by
        calc (∑ k ∈ Finset.Icc 1 (Y / c₀.2), (k : ℝ)⁻¹)
            ≤ 1 + Real.log ((Y / c₀.2 : ℕ) : ℝ) := sum_Icc_inv_le (Y / c₀.2) hK1
          _ ≤ 1 + Real.log ((Y : ℝ) / (c₀.2 : ℝ)) := by
              have hdiv_le : ((Y / c₀.2 : ℕ) : ℝ) ≤ (Y : ℝ) / (c₀.2 : ℝ) :=
                Nat.cast_div_le
              linarith [Real.log_le_log (by exact_mod_cast hK1) hdiv_le]
      exact div_le_div_of_nonneg_right (le_trans hsum_le hharm) (by positivity)
    -- Bound far sum
    have hfar_le : (∑ t ∈ Sfar, (distToInteger ((t : ℝ) * α))⁻¹) ≤ 2 * (Y : ℝ) ^ 3 := by
      have hterm : ∀ t ∈ Sfar, (distToInteger ((t : ℝ) * α))⁻¹ ≤ 2 * (Y : ℝ) ^ 2 := by
        intro t ht
        rw [Finset.mem_filter] at ht
        obtain ⟨c, hc_mem, hc_dvd, hc_eq⟩ := hpick t ht.1
        have hc_ne : c ≠ c₀ := by
          intro hEq
          subst hEq
          exact ht.2 ⟨hc_dvd, hc_eq⟩
        have hsep : 1 / ((Y : ℝ) ^ 2) ≤
            distToInteger ((c.1 : ℝ) / (c.2 : ℝ) - (c₀.1 : ℝ) / (c₀.2 : ℝ)) :=
          farey_dist_ge hc_mem hc₀_mem hc_ne
        have htri : distToInteger ((c.1 : ℝ) / (c.2 : ℝ) - (c₀.1 : ℝ) / (c₀.2 : ℝ)) ≤
            distToInteger (α - (c.1 : ℝ) / (c.2 : ℝ)) + distToInteger (α - (c₀.1 : ℝ) / (c₀.2 : ℝ)) := by
          have hadd : (c.1 : ℝ) / (c.2 : ℝ) - (c₀.1 : ℝ) / (c₀.2 : ℝ) =
              -(α - (c.1 : ℝ) / (c.2 : ℝ)) + (α - (c₀.1 : ℝ) / (c₀.2 : ℝ)) := by ring
          rw [hadd]
          calc distToInteger (-(α - (c.1 : ℝ) / (c.2 : ℝ)) + (α - (c₀.1 : ℝ) / (c₀.2 : ℝ)))
              ≤ distToInteger (-(α - (c.1 : ℝ) / (c.2 : ℝ))) + distToInteger (α - (c₀.1 : ℝ) / (c₀.2 : ℝ)) :=
                distToInteger_add_le _ _
            _ = distToInteger (α - (c.1 : ℝ) / (c.2 : ℝ)) + distToInteger (α - (c₀.1 : ℝ) / (c₀.2 : ℝ)) := by
                rw [distToInteger_neg]
        have hmin : distToInteger (α - (c₀.1 : ℝ) / (c₀.2 : ℝ)) ≤
            distToInteger (α - (c.1 : ℝ) / (c.2 : ℝ)) := hc₀_min c hc_mem
        have hd_ge : 1 / (2 * (Y : ℝ) ^ 2) ≤ distToInteger (α - (c.1 : ℝ) / (c.2 : ℝ)) := by
          linarith [show 1 / ((Y : ℝ) ^ 2) = 2 * (1 / (2 * (Y : ℝ) ^ 2)) by ring]
        have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht.1).1
        have htd_ge : 1 / (2 * (Y : ℝ) ^ 2) ≤ distToInteger ((t : ℝ) * α) := by
          rw [hc_eq]
          calc 1 / (2 * (Y : ℝ) ^ 2) = 1 * (1 / (2 * (Y : ℝ) ^ 2)) := (one_mul _).symm
            _ ≤ (t : ℝ) * distToInteger (α - (c.1 : ℝ) / (c.2 : ℝ)) :=
                mul_le_mul ht1 hd_ge (by positivity) (by positivity)
        have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 1 / (2 * (Y : ℝ) ^ 2)) htd_ge
        simpa [one_div] using hinv
      calc (∑ t ∈ Sfar, (distToInteger ((t : ℝ) * α))⁻¹)
          ≤ ∑ _t ∈ Sfar, 2 * (Y : ℝ) ^ 2 := Finset.sum_le_sum hterm
        _ = (Sfar.card : ℝ) * (2 * (Y : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Y : ℝ) * (2 * (Y : ℝ) ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hcard : Sfar.card ≤ Y := by
              calc Sfar.card ≤ (Finset.Icc 1 Y).card := Finset.card_le_card (Finset.filter_subset _ _)
                _ = Y := by simp
            exact_mod_cast hcard
        _ = 2 * (Y : ℝ) ^ 3 := by ring
    -- Combine via (A + B)² ≤ 2 A² + 2 B²
    set A : ℝ := (1 + Real.log ((Y : ℝ) / (c₀.2 : ℝ))) /
        ((c₀.2 : ℝ) * distToInteger (α - (c₀.1 : ℝ) / (c₀.2 : ℝ)))
    have hG_nn : 0 ≤ G α := Finset.sum_nonneg (fun t _ => inv_nonneg.mpr (distToInteger_nonneg _))
    have hG_le : G α ≤ A + 2 * (Y : ℝ) ^ 3 := by linarith
    have hA_sq_eq : A ^ 2 = h c₀ α := by
      simp only [h, if_pos (minorArc_dist_gt hYP hα hc₀_mem), A]
    have hA_le_sum : h c₀ α ≤ ∑ c ∈ farey Y, h c α := by
      refine Finset.single_le_sum (f := fun c => h c α) (fun c _ => ?_) hc₀_mem
      simp only [h]; split_ifs <;> positivity
    nlinarith [sq_nonneg (A - 2 * (Y : ℝ) ^ 3), hG_nn, hG_le, hA_sq_eq, hA_le_sum]
  -- Step 2: Measurability and integrability of G² and h c
  have hmeas_m : MeasurableSet (minorArcs N) := measurableSet_Icc.diff (majorArcs_measurable N)
  have hh_int : ∀ c ∈ farey Y, IntegrableOn (h c) (Set.Icc (0 : ℝ) 1) := by
    intro c hc
    simp only [farey, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hc
    have hqpos : (0 : ℝ) < (c.2 : ℝ) := by exact_mod_cast hc.1.2.1
    have hwpos : 0 < arcHalfWidth N c.2 := by unfold arcHalfWidth; positivity
    have hmeas_c : Measurable (h c) := by
      have hd_shift : Measurable (fun α : ℝ => distToInteger (α - (c.1 : ℝ) / (c.2 : ℝ))) :=
        measurable_distToInteger.comp (measurable_id.sub measurable_const)
      exact Measurable.ite (measurableSet_lt measurable_const hd_shift)
        ((measurable_const.div (measurable_const.mul hd_shift)).pow_const 2) measurable_const
    let M : ℝ := ((1 + |Real.log ((Y : ℝ) / (c.2 : ℝ))|) / ((c.2 : ℝ) * arcHalfWidth N c.2)) ^ 2
    refine IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      hmeas_c.aestronglyMeasurable M (ae_of_all _ fun α => ?_)
    simp only [h, Real.norm_eq_abs]
    split_ifs with hlt
    · rw [abs_of_nonneg (sq_nonneg _)]
      have hnum_nn : 0 ≤ 1 + Real.log ((Y : ℝ) / (c.2 : ℝ)) := by
        have : 1 ≤ (Y : ℝ) / (c.2 : ℝ) := (one_le_div hqpos).mpr (by exact_mod_cast hc.1.2.2)
        linarith [Real.log_nonneg this]
      have hfrac : (1 + Real.log ((Y : ℝ) / (c.2 : ℝ))) / ((c.2 : ℝ) * distToInteger (α - (c.1 : ℝ) / (c.2 : ℝ))) ≤
          (1 + |Real.log ((Y : ℝ) / (c.2 : ℝ))|) / ((c.2 : ℝ) * arcHalfWidth N c.2) := by
        apply div_le_div₀ (by positivity)
        · linarith [le_abs_self (Real.log ((Y : ℝ) / (c.2 : ℝ)))]
        · positivity
        · exact mul_le_mul_of_nonneg_left hlt.le hqpos.le
      exact pow_le_pow_left₀ (div_nonneg hnum_nn (mul_nonneg hqpos.le (lt_trans hwpos hlt).le)) hfrac 2
    · rw [abs_zero]; exact sq_nonneg _
  have hRHS_int_Icc : IntegrableOn (fun α => 2 * (∑ c ∈ farey Y, h c α) + 8 * (Y : ℝ) ^ 6) (Set.Icc (0 : ℝ) 1) := by
    have hsum : IntegrableOn (fun α => ∑ c ∈ farey Y, h c α) (Set.Icc (0 : ℝ) 1) :=
      integrable_finsetSum _ (fun c hc => hh_int c hc)
    exact (hsum.const_mul 2).add (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
  have hG_meas : Measurable (fun α => (G α) ^ 2) := by
    have h1 : Measurable G := Finset.measurable_sum _ (fun t _ =>
      (measurable_distToInteger.comp (measurable_const.mul measurable_id)).inv)
    exact h1.pow_const 2
  have hG_int_m : IntegrableOn (fun α => (G α) ^ 2) (minorArcs N) := by
    have hRHS_m := hRHS_int_Icc.mono_set (Set.sdiff_subset : minorArcs N ⊆ Set.Icc (0 : ℝ) 1)
    refine hRHS_m.mono' hG_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hmeas_m] with α hα
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt α hα
  -- Step 3: Integrate the pointwise inequality
  have hint_le : (∫ α in minorArcs N, (G α) ^ 2) ≤
      2 * (∑ c ∈ farey Y, ∫ α in Set.Icc (0 : ℝ) 1, h c α) + 8 * (Y : ℝ) ^ 6 := by
    calc (∫ α in minorArcs N, (G α) ^ 2)
        ≤ ∫ α in minorArcs N, (2 * (∑ c ∈ farey Y, h c α) + 8 * (Y : ℝ) ^ 6) := by
          apply MeasureTheory.setIntegral_mono_on hG_int_m
            (hRHS_int_Icc.mono_set Set.sdiff_subset) hmeas_m hpt
      _ ≤ ∫ α in Set.Icc (0 : ℝ) 1, (2 * (∑ c ∈ farey Y, h c α) + 8 * (Y : ℝ) ^ 6) := by
          apply MeasureTheory.setIntegral_mono_set hRHS_int_Icc
          · refine ae_of_all _ fun α => ?_
            have hnn : 0 ≤ ∑ c ∈ farey Y, h c α :=
              Finset.sum_nonneg (fun c _ => by simp only [h]; split_ifs <;> positivity)
            positivity
          · exact ae_of_all _ (fun _ hα => hα.1)
      _ = (∫ α in Set.Icc (0 : ℝ) 1, 2 * (∑ c ∈ farey Y, h c α)) +
          (∫ _α in Set.Icc (0 : ℝ) 1, 8 * (Y : ℝ) ^ 6) := by
          exact MeasureTheory.integral_add
            ((integrable_finsetSum _ (fun c hc => hh_int c hc)).const_mul 2)
            (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
      _ = 2 * (∑ c ∈ farey Y, ∫ α in Set.Icc (0 : ℝ) 1, h c α) + 8 * (Y : ℝ) ^ 6 := by
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ hh_int,
            MeasureTheory.setIntegral_const, Measure.real, Real.volume_Icc]
          simp
  -- Step 4: Bound each center integral and sum over farey Y
  have hcenter : ∀ c ∈ farey Y,
      (∫ α in Set.Icc (0 : ℝ) 1, h c α) ≤
        2 * paramQ N * (1 + Real.log ((Y : ℝ) / (c.2 : ℝ))) ^ 2 / (c.2 : ℝ) := by
    intro c hc
    simp only [farey, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hc
    have hqpos : (0 : ℝ) < (c.2 : ℝ) := by exact_mod_cast hc.1.2.1
    have hwpos : 0 < arcHalfWidth N c.2 := by unfold arcHalfWidth; positivity
    have hfact : ∀ α, h c α =
        ((1 + Real.log ((Y : ℝ) / (c.2 : ℝ))) / (c.2 : ℝ)) ^ 2 *
          (if arcHalfWidth N c.2 < distToInteger (α - (c.1 : ℝ) / (c.2 : ℝ)) then
            ((distToInteger (α - (c.1 : ℝ) / (c.2 : ℝ)))⁻¹) ^ 2 else 0) := by
      intro α; simp only [h]; split_ifs <;> ring
    simp_rw [hfact]
    rw [MeasureTheory.integral_const_mul]
    have h1 := integral_truncated_inv_dist_sq_le ((c.1 : ℝ) / (c.2 : ℝ)) (arcHalfWidth N c.2) hwpos
    have h2 : 2 / arcHalfWidth N c.2 = 2 * (c.2 : ℝ) * paramQ N := by
      unfold arcHalfWidth paramQ
      field_simp [ne_of_gt hqpos, ne_of_gt hQpos]
    rw [h2] at h1
    calc ((1 + Real.log ((Y : ℝ) / (c.2 : ℝ))) / (c.2 : ℝ)) ^ 2 *
          ∫ α in Set.Icc (0 : ℝ) 1,
            (if arcHalfWidth N c.2 < distToInteger (α - (c.1 : ℝ) / (c.2 : ℝ)) then
              ((distToInteger (α - (c.1 : ℝ) / (c.2 : ℝ)))⁻¹) ^ 2 else 0)
        ≤ ((1 + Real.log ((Y : ℝ) / (c.2 : ℝ))) / (c.2 : ℝ)) ^ 2 * (2 * (c.2 : ℝ) * paramQ N) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = 2 * paramQ N * (1 + Real.log ((Y : ℝ) / (c.2 : ℝ))) ^ 2 / (c.2 : ℝ) := by
          field_simp [ne_of_gt hqpos]
  have hsum_farey : (∑ c ∈ farey Y, ∫ α in Set.Icc (0 : ℝ) 1, h c α) ≤ 64 * (Y : ℝ) * paramQ N := by
    calc (∑ c ∈ farey Y, ∫ α in Set.Icc (0 : ℝ) 1, h c α)
        ≤ ∑ c ∈ farey Y, 2 * paramQ N * (1 + Real.log ((Y : ℝ) / (c.2 : ℝ))) ^ 2 / (c.2 : ℝ) :=
          Finset.sum_le_sum hcenter
      _ ≤ ∑ q ∈ Finset.Icc 1 Y,
            ∑ _a ∈ Finset.range q, 2 * paramQ N * (1 + Real.log ((Y : ℝ) / (q : ℝ))) ^ 2 / (q : ℝ) := by
          have hsig : (∑ q ∈ Finset.Icc 1 Y,
              ∑ _a ∈ Finset.range q, 2 * paramQ N * (1 + Real.log ((Y : ℝ) / (q : ℝ))) ^ 2 / (q : ℝ)) =
              ∑ p ∈ (Finset.Icc 1 Y).sigma (fun q => Finset.range q),
                2 * paramQ N * (1 + Real.log ((Y : ℝ) / (p.1 : ℝ))) ^ 2 / (p.1 : ℝ) :=
            Finset.sum_sigma' _ _ _
          rw [hsig]
          let img : Finset (ℕ × ℕ) :=
            ((Finset.Icc 1 Y).sigma (fun q => Finset.range q)).image (fun p : (q : ℕ) × ℕ => (p.2, p.1))
          have hsub : farey Y ⊆ img := by
            intro c hc
            simp only [farey, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hc
            rw [Finset.mem_image]
            exact ⟨⟨c.2, c.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr hc.1.2, Finset.mem_range.mpr hc.2.1⟩, rfl⟩
          have hinj : Set.InjOn (fun p : (q : ℕ) × ℕ => (p.2, p.1))
              (((Finset.Icc 1 Y).sigma (fun q => Finset.range q)) : Set _) := by
            intro p₁ _ p₂ _ hEq
            have h1 : p₁.1 = p₂.1 := congrArg Prod.snd hEq
            have h2 : p₁.2 = p₂.2 := congrArg Prod.fst hEq
            cases p₁; cases p₂; simp only at h1 h2; subst h1; subst h2; rfl
          calc (∑ c ∈ farey Y, 2 * paramQ N * (1 + Real.log ((Y : ℝ) / (c.2 : ℝ))) ^ 2 / (c.2 : ℝ))
              ≤ ∑ c ∈ img,
                  2 * paramQ N * (1 + Real.log ((Y : ℝ) / (c.2 : ℝ))) ^ 2 / (c.2 : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
            _ = ∑ p ∈ (Finset.Icc 1 Y).sigma (fun q => Finset.range q),
                  2 * paramQ N * (1 + Real.log ((Y : ℝ) / (p.1 : ℝ))) ^ 2 / (p.1 : ℝ) :=
                Finset.sum_image (f := fun c : ℕ × ℕ => 2 * paramQ N * (1 + Real.log ((Y : ℝ) / (c.2 : ℝ))) ^ 2 / (c.2 : ℝ)) hinj
      _ = 2 * paramQ N * ∑ q ∈ Finset.Icc 1 Y, (1 + Real.log ((Y : ℝ) / (q : ℝ))) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q hq
          rw [Finset.mem_Icc] at hq
          have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hqne]
      _ ≤ 2 * paramQ N * (32 * (Y : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_one_add_log_div_sq_le Y hY1) (by positivity)
      _ = 64 * (Y : ℝ) * paramQ N := by ring
  linarith

/-! ## Section 4: Minor-arc Cauchy-Schwarz and L² bounds for `F1`, `F2` -/

lemma cauchy_schwarz_minorArcs (N : ℕ) (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g) :
    ∫ α in minorArcs N, ‖f α‖ * ‖g α‖ ≤
      Real.sqrt (∫ α in minorArcs N, ‖f α‖ ^ 2) * Real.sqrt (L2normSq g) := by
  have hmeas : MeasurableSet (minorArcs N) := measurableSet_Icc.diff (majorArcs_measurable N)
  have hpq : (2 : ℝ).HolderConjugate 2 := by constructor <;> norm_num
  have hmem_f : MemLp (fun x => ‖f x‖) (ENNReal.ofReal 2) (volume.restrict (minorArcs N)) :=
    ((memLp_two_of_continuous_Icc f hf).mono_measure (Measure.restrict_mono Set.sdiff_subset le_rfl)).norm
  have hmem_g : MemLp (fun x => ‖g x‖) (ENNReal.ofReal 2) (volume.restrict (minorArcs N)) :=
    ((memLp_two_of_continuous_Icc g hg).mono_measure (Measure.restrict_mono Set.sdiff_subset le_rfl)).norm
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := volume.restrict (minorArcs N)) hpq
    (ae_of_all _ fun x => norm_nonneg (f x))
    (ae_of_all _ fun x => norm_nonneg (g x))
    hmem_f hmem_g
  have hcs' : ∫ α in minorArcs N, ‖f α‖ * ‖g α‖ ≤
      Real.sqrt (∫ α in minorArcs N, ‖f α‖ ^ 2) * Real.sqrt (∫ α in minorArcs N, ‖g α‖ ^ 2) := by
    simpa [Real.sqrt_eq_rpow] using hcs
  have hg_le : ∫ α in minorArcs N, ‖g α‖ ^ 2 ≤ L2normSq g := by
    rw [L2normSq_eq_setIntegral_Icc]
    exact MeasureTheory.setIntegral_mono_set
      ((hg.norm.pow 2).continuousOn.integrableOn_Icc)
      (ae_of_all _ fun x => sq_nonneg _)
      (ae_of_all _ fun _ hx => hx.1)
  calc ∫ α in minorArcs N, ‖f α‖ * ‖g α‖
      ≤ Real.sqrt (∫ α in minorArcs N, ‖f α‖ ^ 2) * Real.sqrt (∫ α in minorArcs N, ‖g α‖ ^ 2) := hcs'
    _ ≤ Real.sqrt (∫ α in minorArcs N, ‖f α‖ ^ 2) * Real.sqrt (L2normSq g) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg_le) (Real.sqrt_nonneg _)

lemma integral_minorArcs_F1_sq_le (N : ℕ) (hN : 2 ≤ N) :
    ∫ α in minorArcs N, ‖F1 N α‖ ^ 2 ≤
      (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 *
        (128 * (⌊vaughanU N⌋₊ : ℝ) * paramQ N + 8 * (⌊vaughanU N⌋₊ : ℝ) ^ 6) := by
  have hUge1 : 1 ≤ vaughanU N := by
    unfold vaughanU arcCutoff
    have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hexp : 1 ≤ Real.exp ((Real.log (N : ℝ)) ^ ((1 : ℝ) / 4)) :=
      Real.one_le_exp (Real.rpow_nonneg hL _)
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (Real.exp ((Real.log (N : ℝ)) ^ ((1 : ℝ) / 4))) := Real.sqrt_le_sqrt hexp
  have hY1 : 1 ≤ ⌊vaughanU N⌋₊ := Nat.le_floor (by norm_num; exact hUge1)
  have hUP : vaughanU N ≤ paramP N := by
    unfold vaughanU paramP
    have h1 : 1 ≤ arcCutoff N := by
      unfold arcCutoff
      exact Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) _)
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hYP : (⌊vaughanU N⌋₊ : ℝ) ≤ paramP N := le_trans (Nat.floor_le (vaughanU_nonneg N)) hUP
  let G : ℝ → ℝ := fun α => ∑ t ∈ Finset.Icc 1 ⌊vaughanU N⌋₊, (distToInteger ((t : ℝ) * α))⁻¹
  have hpt : ∀ α ∈ minorArcs N, ‖F1 N α‖ ^ 2 ≤ (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 * (G α) ^ 2 := by
    intro α hα
    have hF1_le : ‖F1 N α‖ ≤ Real.log ((N + 1 : ℕ) : ℝ) * G α := by
      rw [F1_eq_sum_d]
      calc ‖∑ d ∈ Finset.Icc 1 ⌊vaughanU N⌋₊,
            (moebius d : ℂ) * ∑ m ∈ Finset.Icc 1 (N / d),
              (Real.log (m : ℝ) : ℂ) * e ((d : ℝ) * α * (m : ℝ))‖
          ≤ ∑ d ∈ Finset.Icc 1 ⌊vaughanU N⌋₊,
              ‖(moebius d : ℂ) * ∑ m ∈ Finset.Icc 1 (N / d),
                (Real.log (m : ℝ) : ℂ) * e ((d : ℝ) * α * (m : ℝ))‖ := norm_sum_le _ _
        _ ≤ ∑ d ∈ Finset.Icc 1 ⌊vaughanU N⌋₊,
              Real.log ((N + 1 : ℕ) : ℝ) * (distToInteger ((d : ℝ) * α))⁻¹ := by
            apply Finset.sum_le_sum
            intro d hd
            rw [Finset.mem_Icc] at hd
            have hdpos : 0 < distToInteger ((d : ℝ) * α) :=
              minorArc_mul_dist_pos (by omega) hYP hd.1 hd.2 hα
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hinner := norm_log_exp_sum_Icc_le (N / d) hdpos
            have hlog_le : Real.log ((N / d + 1 : ℕ) : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
              Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_succ (Nat.div_le_self N d))
            calc |moebius d| * ‖∑ m ∈ Finset.Icc 1 (N / d), (Real.log (m : ℝ) : ℂ) * e ((d : ℝ) * α * (m : ℝ))‖
                ≤ 1 * (Real.log ((N / d + 1 : ℕ) : ℝ) / distToInteger ((d : ℝ) * α)) :=
                  mul_le_mul (moebius_abs_le_one d) hinner (norm_nonneg _) zero_le_one
              _ = Real.log ((N / d + 1 : ℕ) : ℝ) / distToInteger ((d : ℝ) * α) := one_mul _
              _ ≤ Real.log ((N + 1 : ℕ) : ℝ) / distToInteger ((d : ℝ) * α) :=
                  div_le_div_of_nonneg_right hlog_le hdpos.le
              _ = Real.log ((N + 1 : ℕ) : ℝ) * (distToInteger ((d : ℝ) * α))⁻¹ := div_eq_mul_inv _ _
        _ = Real.log ((N + 1 : ℕ) : ℝ) * G α := by rw [← Finset.mul_sum]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hF1_le 2
    simpa [mul_pow] using hsq
  -- Need IntegrableOn for (G α)² on minorArcs N: prove via integral_minorArcs_sum_inv_dist_sq
  have hmeas_m : MeasurableSet (minorArcs N) := measurableSet_Icc.diff (majorArcs_measurable N)
  have hF1_int : IntegrableOn (fun α => ‖F1 N α‖ ^ 2) (minorArcs N) :=
    ((continuous_F1 N).norm.pow 2).continuousOn.integrableOn_Icc.mono_set Set.sdiff_subset
  have hG_int : IntegrableOn (fun α => (G α) ^ 2) (minorArcs N) := by
    have hG_meas : Measurable (fun α => (G α) ^ 2) :=
      (Finset.measurable_sum _ (fun t _ => (measurable_distToInteger.comp (measurable_const.mul measurable_id)).inv)).pow_const 2
    have hQpos : 0 < paramQ N := arcScale_pos N (by omega)
    have hsub_Icc : minorArcs N ⊆ Set.Icc (0 : ℝ) 1 := Set.sdiff_subset
    refine IntegrableOn.of_bound
      (lt_of_le_of_lt (measure_mono hsub_Icc) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
      hG_meas.aestronglyMeasurable (((⌊vaughanU N⌋₊ : ℝ) * paramQ N) ^ 2) ?_
    filter_upwards [ae_restrict_mem hmeas_m] with α hα
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hGle : G α ≤ (⌊vaughanU N⌋₊ : ℝ) * paramQ N := by
      calc G α
          ≤ ∑ _t ∈ Finset.Icc 1 ⌊vaughanU N⌋₊, paramQ N := by
            apply Finset.sum_le_sum
            intro t ht
            rw [Finset.mem_Icc] at ht
            obtain ⟨c, hc, hcdvd, hEq⟩ := exists_farey_of_mul ht.1 ht.2 α
            have hgt := minorArc_dist_gt hYP hα hc
            have hqle : (c.2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.le_of_dvd ht.1 hcdvd
            have hqpos : (0 : ℝ) < (c.2 : ℝ) := by
              simp only [farey, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hc
              exact_mod_cast hc.1.2.1
            have h1Q : (paramQ N)⁻¹ ≤ distToInteger ((t : ℝ) * α) := by
              rw [hEq]
              have hw : (paramQ N)⁻¹ = (c.2 : ℝ) * arcHalfWidth N c.2 := by
                unfold arcHalfWidth paramQ; field_simp [ne_of_gt hqpos, ne_of_gt hQpos]
              rw [hw]
              exact mul_le_mul hqle hgt.le (by unfold arcHalfWidth; positivity) (by positivity)
            have := inv_anti₀ (inv_pos.mpr hQpos) h1Q
            rwa [inv_inv] at this
        _ = (⌊vaughanU N⌋₊ : ℝ) * paramQ N := by rw [Finset.sum_const, nsmul_eq_mul]; simp
    exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => inv_nonneg.mpr (distToInteger_nonneg _))) hGle 2
  calc ∫ α in minorArcs N, ‖F1 N α‖ ^ 2
      ≤ ∫ α in minorArcs N, (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 * (G α) ^ 2 :=
        MeasureTheory.setIntegral_mono_on hF1_int (hG_int.const_mul _) hmeas_m hpt
    _ = (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 * ∫ α in minorArcs N, (G α) ^ 2 :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 *
          (128 * (⌊vaughanU N⌋₊ : ℝ) * paramQ N + 8 * (⌊vaughanU N⌋₊ : ℝ) ^ 6) :=
        mul_le_mul_of_nonneg_left (integral_minorArcs_sum_inv_dist_sq N ⌊vaughanU N⌋₊ (by omega) hY1 hYP)
          (sq_nonneg _)

lemma integral_minorArcs_F2_sq_le (N : ℕ) (hN : 2 ≤ N) :
    ∫ α in minorArcs N, ‖F2 N α‖ ^ 2 ≤
      (Real.log (paramP N)) ^ 2 *
        (128 * (⌊paramP N⌋₊ : ℝ) * paramQ N + 8 * (⌊paramP N⌋₊ : ℝ) ^ 6) := by
  have hP1 : 1 ≤ paramP N := by
    unfold paramP arcCutoff
    exact Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) _)
  have hY1 : 1 ≤ ⌊paramP N⌋₊ := Nat.le_floor (by norm_num; exact hP1)
  have hYP : (⌊paramP N⌋₊ : ℝ) ≤ paramP N := Nat.floor_le (by linarith)
  let G : ℝ → ℝ := fun α => ∑ t ∈ Finset.Icc 1 ⌊paramP N⌋₊, (distToInteger ((t : ℝ) * α))⁻¹
  have hlogP_nn : 0 ≤ Real.log (paramP N) := Real.log_nonneg hP1
  have hpt : ∀ α ∈ minorArcs N, ‖F2 N α‖ ^ 2 ≤ (Real.log (paramP N)) ^ 2 * (G α) ^ 2 := by
    intro α hα
    have hF2_le : ‖F2 N α‖ ≤ Real.log (paramP N) * G α := by
      rw [F2_eq_sum_t, norm_neg]
      calc ‖∑ t ∈ Finset.Icc 1 ⌊paramP N⌋₊,
            (vaughanB2 N t : ℂ) * ∑ m ∈ Finset.Icc 1 (N / t), e ((t : ℝ) * α * (m : ℝ))‖
          ≤ ∑ t ∈ Finset.Icc 1 ⌊paramP N⌋₊,
              ‖(vaughanB2 N t : ℂ) * ∑ m ∈ Finset.Icc 1 (N / t), e ((t : ℝ) * α * (m : ℝ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ t ∈ Finset.Icc 1 ⌊paramP N⌋₊,
              Real.log (paramP N) * (distToInteger ((t : ℝ) * α))⁻¹ := by
            apply Finset.sum_le_sum
            intro t ht
            rw [Finset.mem_Icc] at ht
            have hdpos : 0 < distToInteger ((t : ℝ) * α) :=
              minorArc_mul_dist_pos (by omega) hYP ht.1 ht.2 hα
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hB : |vaughanB2 N t| ≤ Real.log (paramP N) := by
              calc |vaughanB2 N t| ≤ Real.log (t : ℝ) := abs_vaughanB2_le_log N t ht.1
                _ ≤ Real.log (paramP N) :=
                    Real.log_le_log (by exact_mod_cast ht.1)
                      (le_trans (by exact_mod_cast ht.2) hYP)
            have hgeom : ‖∑ m ∈ Finset.Icc 1 (N / t), e ((t : ℝ) * α * (m : ℝ))‖ ≤
                (distToInteger ((t : ℝ) * α))⁻¹ := by
              calc ‖∑ m ∈ Finset.Icc 1 (N / t), e ((t : ℝ) * α * (m : ℝ))‖
                  ≤ 1 / (2 * distToInteger ((t : ℝ) * α)) := norm_geom_sum_Icc_e_le (N / t) hdpos
                _ ≤ (distToInteger ((t : ℝ) * α))⁻¹ := by
                    rw [one_div, inv_le_inv₀ (by linarith) hdpos]; linarith
            exact mul_le_mul hB hgeom (norm_nonneg _) hlogP_nn
        _ = Real.log (paramP N) * G α := by rw [← Finset.mul_sum]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hF2_le 2
    simpa [mul_pow] using hsq
  have hmeas_m : MeasurableSet (minorArcs N) := measurableSet_Icc.diff (majorArcs_measurable N)
  have hF2_int : IntegrableOn (fun α => ‖F2 N α‖ ^ 2) (minorArcs N) :=
    ((continuous_F2 N).norm.pow 2).continuousOn.integrableOn_Icc.mono_set Set.sdiff_subset
  have hG_int : IntegrableOn (fun α => (G α) ^ 2) (minorArcs N) := by
    have hG_meas : Measurable (fun α => (G α) ^ 2) :=
      (Finset.measurable_sum _ (fun t _ => (measurable_distToInteger.comp (measurable_const.mul measurable_id)).inv)).pow_const 2
    have hQpos : 0 < paramQ N := arcScale_pos N (by omega)
    have hsub_Icc : minorArcs N ⊆ Set.Icc (0 : ℝ) 1 := Set.sdiff_subset
    refine IntegrableOn.of_bound
      (lt_of_le_of_lt (measure_mono hsub_Icc) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
      hG_meas.aestronglyMeasurable (((⌊paramP N⌋₊ : ℝ) * paramQ N) ^ 2) ?_
    filter_upwards [ae_restrict_mem hmeas_m] with α hα
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hGle : G α ≤ (⌊paramP N⌋₊ : ℝ) * paramQ N := by
      calc G α
          ≤ ∑ _t ∈ Finset.Icc 1 ⌊paramP N⌋₊, paramQ N := by
            apply Finset.sum_le_sum
            intro t ht
            rw [Finset.mem_Icc] at ht
            obtain ⟨c, hc, hcdvd, hEq⟩ := exists_farey_of_mul ht.1 ht.2 α
            have hgt := minorArc_dist_gt hYP hα hc
            have hqle : (c.2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.le_of_dvd ht.1 hcdvd
            have hqpos : (0 : ℝ) < (c.2 : ℝ) := by
              simp only [farey, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hc
              exact_mod_cast hc.1.2.1
            have h1Q : (paramQ N)⁻¹ ≤ distToInteger ((t : ℝ) * α) := by
              rw [hEq]
              have hw : (paramQ N)⁻¹ = (c.2 : ℝ) * arcHalfWidth N c.2 := by
                unfold arcHalfWidth paramQ; field_simp [ne_of_gt hqpos, ne_of_gt hQpos]
              rw [hw]
              exact mul_le_mul hqle hgt.le (by unfold arcHalfWidth; positivity) (by positivity)
            have := inv_anti₀ (inv_pos.mpr hQpos) h1Q
            rwa [inv_inv] at this
        _ = (⌊paramP N⌋₊ : ℝ) * paramQ N := by rw [Finset.sum_const, nsmul_eq_mul]; simp
    exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => inv_nonneg.mpr (distToInteger_nonneg _))) hGle 2
  calc ∫ α in minorArcs N, ‖F2 N α‖ ^ 2
      ≤ ∫ α in minorArcs N, (Real.log (paramP N)) ^ 2 * (G α) ^ 2 :=
        MeasureTheory.setIntegral_mono_on hF2_int (hG_int.const_mul _) hmeas_m hpt
    _ = (Real.log (paramP N)) ^ 2 * ∫ α in minorArcs N, (G α) ^ 2 :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ (Real.log (paramP N)) ^ 2 *
          (128 * (⌊paramP N⌋₊ : ℝ) * paramQ N + 8 * (⌊paramP N⌋₊ : ℝ) ^ 6) :=
        mul_le_mul_of_nonneg_left (integral_minorArcs_sum_inv_dist_sq N ⌊paramP N⌋₊ (by omega) hY1 hYP)
          (sq_nonneg _)

/-! ## Section 5: Asymptotic helpers and the four main minor-arc target proofs -/

lemma paramP_pow_le_N_eventually (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, (paramP N) ^ k ≤ (N : ℝ) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsub : Tendsto (fun x : ℝ => (k : ℝ) * x ^ (1 / 4 : ℝ) / x) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (-(3 / 4 : ℝ))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)
    have h2 := h1.const_mul (k : ℝ)
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [mul_div_assoc, ← Real.rpow_sub_one hx.ne']
    norm_num
  have hev := (hsub.comp hlog).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hev, eventually_ge_atTop 3] with N hlt hN
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have h1 : (k : ℝ) * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) ≤ Real.log (N : ℝ) := by
    have := (div_lt_one hL).mp hlt
    linarith
  have hexp : Real.exp ((k : ℝ) * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) ≤ (N : ℝ) := by
    calc Real.exp ((k : ℝ) * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ))
        ≤ Real.exp (Real.log (N : ℝ)) := Real.exp_le_exp.mpr h1
      _ = (N : ℝ) := Real.exp_log (by exact_mod_cast (by omega : 0 < N))
  unfold paramP arcCutoff
  rw [← Real.exp_nat_mul]
  exact hexp

lemma log_pow_div_vaughanU_tendsto_zero (k : ℕ) :
    Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ k / vaughanU N) atTop (nhds 0) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hy : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 2) atTop atTop := by
    have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hlog
    exact Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) h
  have hexp : Tendsto (fun y : ℝ => y ^ (4 * k) / Real.exp y) atTop (nhds 0) :=
    (Real.isLittleO_pow_exp_atTop (n := 4 * k)).tendsto_div_nhds_zero
  have hscaled : Tendsto (fun N : ℕ => ((2 : ℝ) ^ (4 * k)) *
      (((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 2) ^ (4 * k) /
        Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 2))) atTop (nhds 0) := by
    simpa using (hexp.comp hy).const_mul ((2 : ℝ) ^ (4 * k))
  refine hscaled.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hU : vaughanU N = Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 2) := by
    unfold vaughanU arcCutoff
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1; ring
  rw [hU, div_pow]
  have hrp : ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) ^ (4 * k) = (Real.log (N : ℝ)) ^ k := by
    rw [← Real.rpow_natCast ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) (4 * k),
      ← Real.rpow_mul hL.le]
    have hpow : (1 / 4 : ℝ) * ((4 * k : ℕ) : ℝ) = (k : ℝ) := by push_cast; ring
    rw [hpow, Real.rpow_natCast]
  rw [hrp]
  field_simp

lemma E1_L2_le_eventually :
    ∀ᶠ N : ℕ in atTop, L2normSq (E1 N) ≤ 3 * (N : ℝ) / (logN N) ^ 3 := by
  rcases E1_norm_bound_nat with ⟨C₁, x₁, hC₁, h1⟩
  have hlog : Tendsto (fun N : ℕ => logN N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop x₁,
    hlog.eventually_ge_atTop C₁, eventually_ge_atTop 3] with N hNx1 hLC hN3
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := logN_pos N (by omega)
  have hb := h1 (N : ℝ) hNx1
  simp only [Nat.floor_natCast] at hb
  rw [abs_abs, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) / (logN N) ^ 4)] at hb
  have hle : L2normSq (E1 N) - 2 * (N : ℝ) / (logN N) ^ 3 ≤ C₁ * ((N : ℝ) / (logN N) ^ 4) :=
    (abs_le.mp hb).2
  have hC1_le : C₁ * ((N : ℝ) / (logN N) ^ 4) ≤ (N : ℝ) / (logN N) ^ 3 := by
    have hpow : C₁ * ((N : ℝ) / (logN N) ^ 4) = (C₁ / logN N) * ((N : ℝ) / (logN N) ^ 3) := by
      field_simp
    rw [hpow]
    have hdiv : C₁ / logN N ≤ 1 := (div_le_one hLpos).mpr hLC
    nlinarith [mul_le_mul_of_nonneg_right hdiv (show 0 ≤ (N : ℝ) / (logN N) ^ 3 by positivity)]
  have h3 : 2 * (N : ℝ) / (logN N) ^ 3 + (N : ℝ) / (logN N) ^ 3 = 3 * (N : ℝ) / (logN N) ^ 3 := by ring
  linarith

lemma F1_minorArc_L2_eventually :
    ∀ᶠ N : ℕ in atTop,
      ∫ α in minorArcs N, ‖F1 N α‖ ^ 2 ≤
        600 * (Real.log (N : ℝ)) ^ 2 * ((N : ℝ) / vaughanU N) := by
  filter_upwards [paramP_pow_le_N_eventually 4, eventually_ge_atTop 3] with N hP4 hN3
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hUpos : 0 < vaughanU N := vaughanU_pos N
  have hPpos : 0 < paramP N := arcCutoff_pos N
  have hUU : vaughanU N * vaughanU N = paramP N := Real.mul_self_sqrt hPpos.le
  have hfl_le : (⌊vaughanU N⌋₊ : ℝ) ≤ vaughanU N := Nat.floor_le hUpos.le
  have hlog_le : Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have h1 : ((N + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      push_cast; nlinarith
    calc Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log (by positivity) h1
      _ = 2 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num
  have hUQ : (⌊vaughanU N⌋₊ : ℝ) * paramQ N ≤ (N : ℝ) / vaughanU N := by
    calc (⌊vaughanU N⌋₊ : ℝ) * paramQ N
        ≤ vaughanU N * ((N : ℝ) / paramP N) :=
          mul_le_mul_of_nonneg_right hfl_le (by unfold paramQ arcScale; positivity)
      _ = (N : ℝ) / vaughanU N := by
          rw [← hUU]; field_simp [ne_of_gt hUpos]
  have hU6 : (⌊vaughanU N⌋₊ : ℝ) ^ 6 ≤ (N : ℝ) / vaughanU N := by
    have h1 : (⌊vaughanU N⌋₊ : ℝ) ^ 6 ≤ (vaughanU N) ^ 6 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hfl_le 6
    have h2 : (vaughanU N) ^ 7 ≤ (paramP N) ^ 4 := by
      have hUge1 : 1 ≤ vaughanU N := by
        unfold vaughanU arcCutoff
        exact Real.one_le_sqrt.mpr (Real.one_le_exp (Real.rpow_nonneg hLpos.le _))
      have hU8 : (vaughanU N) ^ 8 = (paramP N) ^ 4 := by
        calc (vaughanU N) ^ 8 = (vaughanU N * vaughanU N) ^ 4 := by ring
          _ = (paramP N) ^ 4 := by rw [hUU]
      have h78 : (vaughanU N) ^ 7 ≤ (vaughanU N) ^ 8 := by
        calc (vaughanU N) ^ 7 = (vaughanU N) ^ 7 * 1 := (mul_one _).symm
          _ ≤ (vaughanU N) ^ 7 * vaughanU N := mul_le_mul_of_nonneg_left hUge1 (by positivity)
          _ = (vaughanU N) ^ 8 := by ring
      linarith
    have h3 : (vaughanU N) ^ 6 ≤ (N : ℝ) / vaughanU N := by
      rw [le_div_iff₀ hUpos]
      calc (vaughanU N) ^ 6 * vaughanU N = (vaughanU N) ^ 7 := by ring
        _ ≤ (paramP N) ^ 4 := h2
        _ ≤ (N : ℝ) := hP4
    exact le_trans h1 h3
  have hbase := integral_minorArcs_F1_sq_le N (by omega)
  have hlog_sq : (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ 4 * (Real.log (N : ℝ)) ^ 2 := by
    have hnn : 0 ≤ Real.log ((N + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 1))
    nlinarith [pow_le_pow_left₀ hnn hlog_le 2]
  have hbr : 128 * (⌊vaughanU N⌋₊ : ℝ) * paramQ N + 8 * (⌊vaughanU N⌋₊ : ℝ) ^ 6 ≤
      136 * ((N : ℝ) / vaughanU N) := by linarith
  have hQnn : 0 ≤ paramQ N := (arcScale_pos N (by omega)).le
  calc ∫ α in minorArcs N, ‖F1 N α‖ ^ 2
      ≤ (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 *
          (128 * (⌊vaughanU N⌋₊ : ℝ) * paramQ N + 8 * (⌊vaughanU N⌋₊ : ℝ) ^ 6) := hbase
    _ ≤ (4 * (Real.log (N : ℝ)) ^ 2) * (136 * ((N : ℝ) / vaughanU N)) :=
        mul_le_mul hlog_sq hbr (by positivity) (by positivity)
    _ ≤ 600 * (Real.log (N : ℝ)) ^ 2 * ((N : ℝ) / vaughanU N) := by
        have hnn : 0 ≤ (Real.log (N : ℝ)) ^ 2 * ((N : ℝ) / vaughanU N) := by positivity
        linarith

lemma F2_minorArc_L2_eventually :
    ∀ᶠ N : ℕ in atTop,
      ∫ α in minorArcs N, ‖F2 N α‖ ^ 2 ≤
        136 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) * (N : ℝ) := by
  filter_upwards [paramP_pow_le_N_eventually 6, eventually_ge_atTop 3] with N hP6 hN3
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hPpos : 0 < paramP N := arcCutoff_pos N
  have hfl_le : (⌊paramP N⌋₊ : ℝ) ≤ paramP N := Nat.floor_le hPpos.le
  have hPQ : (⌊paramP N⌋₊ : ℝ) * paramQ N ≤ (N : ℝ) := by
    calc (⌊paramP N⌋₊ : ℝ) * paramQ N
        ≤ paramP N * ((N : ℝ) / paramP N) :=
          mul_le_mul_of_nonneg_right hfl_le (by unfold paramQ arcScale; positivity)
      _ = (N : ℝ) := by field_simp [ne_of_gt hPpos]
  have hP6' : (⌊paramP N⌋₊ : ℝ) ^ 6 ≤ (N : ℝ) :=
    le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hfl_le 6) hP6
  have hlogP : (Real.log (paramP N)) ^ 2 = (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by
    unfold paramP arcCutoff
    rw [Real.log_exp, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    norm_num
  have hbase := integral_minorArcs_F2_sq_le N (by omega)
  rw [hlogP] at hbase
  calc ∫ α in minorArcs N, ‖F2 N α‖ ^ 2
      ≤ (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) *
          (128 * (⌊paramP N⌋₊ : ℝ) * paramQ N + 8 * (⌊paramP N⌋₊ : ℝ) ^ 6) := hbase
    _ ≤ (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) * (136 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hLpos.le _)
    _ = 136 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) * (N : ℝ) := by ring

lemma minorArcIntegral_prod_norm_le (N : ℕ) (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g) :
    ‖minorArcIntegral (majorArcs N) (fun α => f α * g α * e (-(N : ℝ) * α))‖ ≤
      Real.sqrt (∫ α in minorArcs N, ‖f α‖ ^ 2) * Real.sqrt (L2normSq g) := by
  unfold minorArcIntegral
  calc ‖∫ α in Set.Icc (0 : ℝ) 1 \ majorArcs N, f α * g α * e (-(N : ℝ) * α)‖
      ≤ ∫ α in Set.Icc (0 : ℝ) 1 \ majorArcs N, ‖f α * g α * e (-(N : ℝ) * α)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ α in minorArcs N, ‖f α‖ * ‖g α‖ := by
        apply MeasureTheory.setIntegral_congr_fun (measurableSet_Icc.diff (majorArcs_measurable N))
        intro α _
        dsimp only
        rw [norm_mul, norm_mul, e_norm, mul_one]
    _ ≤ Real.sqrt (∫ α in minorArcs N, ‖f α‖ ^ 2) * Real.sqrt (L2normSq g) :=
        cauchy_schwarz_minorArcs N f g hf hg

/-- **Theorem 15.7**: `V_m^{(1,1)} = o(N / L)`. -/
theorem Vmin_11_target_proof :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 1 1‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hlim : Tendsto (fun N : ℕ => Real.sqrt (1800 * ((Real.log (N : ℝ)) ^ 1 / vaughanU N))) atTop (nhds 0) := by
    have h1 := (log_pow_div_vaughanU_tendsto_zero 1).const_mul (1800 : ℝ)
    rw [mul_zero] at h1
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h1
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop 3] with N hN
    have hL : 0 < logN N := logN_pos N (by omega)
    positivity
  · filter_upwards [F1_minorArc_L2_eventually, E1_L2_le_eventually, eventually_ge_atTop 3]
      with N hF1 hE1 hN3
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hUpos : 0 < vaughanU N := vaughanU_pos N
    have hcs : ‖VminComp (majorArcs N) N 1 1‖ ≤
        Real.sqrt (∫ α in minorArcs N, ‖F1 N α‖ ^ 2) * Real.sqrt (L2normSq (E1 N)) := by
      unfold VminComp vaughanF_component vaughanE_component
      simp only [if_true]
      exact minorArcIntegral_prod_norm_le N (F1 N) (E1 N) (continuous_F1 N) (continuous_E1' N)
    have hprod : Real.sqrt (∫ α in minorArcs N, ‖F1 N α‖ ^ 2) * Real.sqrt (L2normSq (E1 N)) ≤
        Real.sqrt (1800 * ((Real.log (N : ℝ)) ^ 1 / vaughanU N)) * ((N : ℝ) / logN N) := by
      calc Real.sqrt (∫ α in minorArcs N, ‖F1 N α‖ ^ 2) * Real.sqrt (L2normSq (E1 N))
          ≤ Real.sqrt (600 * (Real.log (N : ℝ)) ^ 2 * ((N : ℝ) / vaughanU N)) *
            Real.sqrt (3 * (N : ℝ) / (logN N) ^ 3) :=
            mul_le_mul (Real.sqrt_le_sqrt hF1) (Real.sqrt_le_sqrt hE1) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt ((600 * (Real.log (N : ℝ)) ^ 2 * ((N : ℝ) / vaughanU N)) *
              (3 * (N : ℝ) / (logN N) ^ 3)) := (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt ((1800 * ((Real.log (N : ℝ)) ^ 1 / vaughanU N)) * ((N : ℝ) / logN N) ^ 2) := by
            congr 1; unfold logN; field_simp [ne_of_gt hLpos, ne_of_gt hUpos]; ring
        _ = Real.sqrt (1800 * ((Real.log (N : ℝ)) ^ 1 / vaughanU N)) * ((N : ℝ) / logN N) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [div_le_iff₀ (div_pos hNpos hLpos)]
    exact le_trans hcs hprod

/-- **Theorem 15.9**: `V_m^{(2,1)} = o(N / L)` (rate `O(N / L^{5/4})`). -/
theorem Vmin_21_target_proof :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 2 1‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ => Real.sqrt (408 * (Real.log (N : ℝ)) ^ (-(1 / 2 : ℝ)))) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    have h2 := (h1.comp hlog).const_mul (408 : ℝ)
    rw [mul_zero] at h2
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h2
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop 3] with N hN
    have hL : 0 < logN N := logN_pos N (by omega)
    positivity
  · filter_upwards [F2_minorArc_L2_eventually, E1_L2_le_eventually, eventually_ge_atTop 3]
      with N hF2 hE1 hN3
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hcs : ‖VminComp (majorArcs N) N 2 1‖ ≤
        Real.sqrt (∫ α in minorArcs N, ‖F2 N α‖ ^ 2) * Real.sqrt (L2normSq (E1 N)) := by
      unfold VminComp vaughanF_component vaughanE_component
      simp only [show (2 : ℕ) ≠ 1 by omega, if_false, if_true]
      exact minorArcIntegral_prod_norm_le N (F2 N) (E1 N) (continuous_F2 N) (continuous_E1' N)
    have hprod : Real.sqrt (∫ α in minorArcs N, ‖F2 N α‖ ^ 2) * Real.sqrt (L2normSq (E1 N)) ≤
        Real.sqrt (408 * (Real.log (N : ℝ)) ^ (-(1 / 2 : ℝ))) * ((N : ℝ) / logN N) := by
      calc Real.sqrt (∫ α in minorArcs N, ‖F2 N α‖ ^ 2) * Real.sqrt (L2normSq (E1 N))
          ≤ Real.sqrt (136 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) * (N : ℝ)) *
            Real.sqrt (3 * (N : ℝ) / (logN N) ^ 3) :=
            mul_le_mul (Real.sqrt_le_sqrt hF2) (Real.sqrt_le_sqrt hE1) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt ((136 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) * (N : ℝ)) *
              (3 * (N : ℝ) / (logN N) ^ 3)) := (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt ((408 * (Real.log (N : ℝ)) ^ (-(1 / 2 : ℝ))) * ((N : ℝ) / logN N) ^ 2) := by
            congr 1
            have hLpow : (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) / (Real.log (N : ℝ)) =
                (Real.log (N : ℝ)) ^ (-(1 / 2 : ℝ)) := by
              have hLrpos : 0 < Real.log (N : ℝ) := hLpos
              rw [← Real.rpow_sub_one hLrpos.ne']; norm_num
            unfold logN
            have hEq : (136 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) * (N : ℝ)) * (3 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3) =
                (408 * ((Real.log (N : ℝ)) ^ (1 / 2 : ℝ) / Real.log (N : ℝ))) * ((N : ℝ) / Real.log (N : ℝ)) ^ 2 := by
              field_simp [ne_of_gt hLpos]; ring
            rw [hEq, hLpow]
        _ = Real.sqrt (408 * (Real.log (N : ℝ)) ^ (-(1 / 2 : ℝ))) * ((N : ℝ) / logN N) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [div_le_iff₀ (div_pos hNpos hLpos)]
    exact le_trans hcs hprod

/-- **Lemma 16.2a**: `C_m^{(1,1)} = o(N)`. -/
theorem C11_classical_count_proof :
    Tendsto (fun N : ℕ => ‖CminComp (majorArcs N) N 1 1‖ / (N : ℝ)) atTop (nhds 0) := by
  have hlim : Tendsto (fun N : ℕ => 600 * ((Real.log (N : ℝ)) ^ 2 / vaughanU N)) atTop (nhds 0) := by
    simpa using (log_pow_div_vaughanU_tendsto_zero 2).const_mul (600 : ℝ)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop 3] with N hN; positivity
  · filter_upwards [F1_minorArc_L2_eventually, eventually_ge_atTop 3] with N hF1 hN3
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hnorm : ‖CminComp (majorArcs N) N 1 1‖ ≤ ∫ α in minorArcs N, ‖F1 N α‖ ^ 2 := by
      unfold CminComp vaughanF_component minorArcIntegral
      simp only [if_true]
      calc ‖∫ α in Set.Icc (0 : ℝ) 1 \ majorArcs N, F1 N α * F1 N α * e (-(N : ℝ) * α)‖
          ≤ ∫ α in Set.Icc (0 : ℝ) 1 \ majorArcs N, ‖F1 N α * F1 N α * e (-(N : ℝ) * α)‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ = ∫ α in minorArcs N, ‖F1 N α‖ ^ 2 := by
            apply MeasureTheory.setIntegral_congr_fun (measurableSet_Icc.diff (majorArcs_measurable N))
            intro α _
            dsimp only
            rw [norm_mul, norm_mul, e_norm, mul_one, sq]
    rw [div_le_iff₀ hNpos]
    calc ‖CminComp (majorArcs N) N 1 1‖
        ≤ ∫ α in minorArcs N, ‖F1 N α‖ ^ 2 := hnorm
      _ ≤ 600 * (Real.log (N : ℝ)) ^ 2 * ((N : ℝ) / vaughanU N) := hF1
      _ = 600 * ((Real.log (N : ℝ)) ^ 2 / vaughanU N) * (N : ℝ) := by ring

/-- Generic minor-arc bound for `C_m^{(1, j)} = o(N)` (`j = 1, 2, 3`). -/
theorem C1j_bound_proof (j : ℕ) :
    Tendsto (fun N : ℕ => ‖CminComp (majorArcs N) N 1 j‖ / (N : ℝ)) atTop (nhds 0) := by
  have hlim : Tendsto (fun N : ℕ => Real.sqrt (600 * 108 * ((Real.log (N : ℝ)) ^ 7 / vaughanU N))) atTop (nhds 0) := by
    have h1 := (log_pow_div_vaughanU_tendsto_zero 7).const_mul (600 * 108 : ℝ)
    rw [mul_zero] at h1
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h1
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop 3] with N hN; positivity
  · filter_upwards [F1_minorArc_L2_eventually, eventually_ge_atTop 3] with N hF1 hN3
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hL1 : 1 ≤ Real.log (N : ℝ) := by
      have h3 : Real.exp 1 ≤ (N : ℝ) := le_trans Real.exp_one_lt_three.le (by exact_mod_cast hN3)
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h3
    have hlog_le : Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have h1 : ((N + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
        have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
        push_cast; nlinarith
      calc Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log (by positivity) h1
        _ = 2 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num
    have h1L : 1 + Real.log ((N + 1 : ℕ) : ℝ) ≤ 3 * Real.log (N : ℝ) := by linarith
    have hFj : L2normSq (vaughanF_component j N) ≤ 108 * (N : ℝ) * (Real.log (N : ℝ)) ^ 5 := by
      have hbase := L2normSq_vaughanF_component_le_N j N
      have h3p : (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 3 ≤ (3 * Real.log (N : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1L 3
      have h2p : (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ (2 * Real.log (N : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 1))) hlog_le 2
      have hprod_le : (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 3 * (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤
          108 * (Real.log (N : ℝ)) ^ 5 := by
        have := mul_le_mul h3p h2p (sq_nonneg _) (by positivity)
        linarith [show (3 * Real.log (N : ℝ)) ^ 3 * (2 * Real.log (N : ℝ)) ^ 2 =
          108 * (Real.log (N : ℝ)) ^ 5 by ring]
      calc L2normSq (vaughanF_component j N)
          ≤ (N : ℝ) * ((1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 3 * (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
            linarith [hbase]
        _ ≤ (N : ℝ) * (108 * (Real.log (N : ℝ)) ^ 5) :=
            mul_le_mul_of_nonneg_left hprod_le hNpos.le
        _ = 108 * (N : ℝ) * (Real.log (N : ℝ)) ^ 5 := by ring
    have hcs : ‖CminComp (majorArcs N) N 1 j‖ ≤
        Real.sqrt (∫ α in minorArcs N, ‖F1 N α‖ ^ 2) * Real.sqrt (L2normSq (vaughanF_component j N)) := by
      unfold CminComp
      have hF1eq : vaughanF_component 1 N = F1 N := rfl
      rw [hF1eq]
      exact minorArcIntegral_prod_norm_le N (F1 N) (vaughanF_component j N)
        (continuous_F1 N) (continuous_vaughanF_component j N)
    have hUpos : 0 < vaughanU N := vaughanU_pos N
    rw [div_le_iff₀ hNpos]
    calc ‖CminComp (majorArcs N) N 1 j‖
        ≤ Real.sqrt (600 * (Real.log (N : ℝ)) ^ 2 * ((N : ℝ) / vaughanU N)) *
          Real.sqrt (108 * (N : ℝ) * (Real.log (N : ℝ)) ^ 5) :=
          le_trans hcs (mul_le_mul (Real.sqrt_le_sqrt hF1) (Real.sqrt_le_sqrt hFj)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = Real.sqrt ((600 * (Real.log (N : ℝ)) ^ 2 * ((N : ℝ) / vaughanU N)) *
            (108 * (N : ℝ) * (Real.log (N : ℝ)) ^ 5)) := (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt ((600 * 108 * ((Real.log (N : ℝ)) ^ 7 / vaughanU N)) * (N : ℝ) ^ 2) := by
          congr 1; ring
      _ = Real.sqrt (600 * 108 * ((Real.log (N : ℝ)) ^ 7 / vaughanU N)) * (N : ℝ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hNpos.le]

/-- Symmetry of `CminComp`: `C_m^{(j, 1)} = C_m^{(1, j)}`. -/
lemma CminComp_comm (𝔐 : Set ℝ) (N i j : ℕ) :
    CminComp 𝔐 N i j = CminComp 𝔐 N j i := by
  unfold CminComp minorArcIntegral
  congr 1; funext α; ring

/-- **Proposition 21.6**: `C_m^{(1,3)} = o(N)`. -/
theorem C13_bound_proof :
    Tendsto (fun N : ℕ => ‖CminComp (majorArcs N) N 1 3‖ / (N : ℝ)) atTop (nhds 0) :=
  C1j_bound_proof 3

theorem C12_bound_proof :
    Tendsto (fun N : ℕ => ‖CminComp (majorArcs N) N 1 2‖ / (N : ℝ)) atTop (nhds 0) :=
  C1j_bound_proof 2

theorem C21_bound_proof :
    Tendsto (fun N : ℕ => ‖CminComp (majorArcs N) N 2 1‖ / (N : ℝ)) atTop (nhds 0) := by
  simpa only [CminComp_comm] using C12_bound_proof

theorem C31_bound_proof :
    Tendsto (fun N : ℕ => ‖CminComp (majorArcs N) N 3 1‖ / (N : ℝ)) atTop (nhds 0) := by
  simpa only [CminComp_comm] using C13_bound_proof

end Goldbach.MinorArcL2
