import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Int.Order.Basic
import Goldbach.VMVT
import Goldbach.ZetaRvM

/-!
# Richert's Bound for `riemannZeta` via Karatsuba's VMVT (0 axioms)

This file derives Richert's Vinogradov–Korobov bound
```
‖riemannZeta (σ + t * I)‖ ≤ A * |t| ^ (B * (max (1 - σ) 0) ^ (3/2)) * (Real.log |t|) ^ (2/3)
```
for `1/2 ≤ σ ≤ 2` and `3 ≤ |t|`, completely axiom-free from `Goldbach.VMVT.vmvt_karatsuba` and
the general-cutoff Euler–Maclaurin formula `Goldbach.norm_riemannZeta_sub_partial_le`.
-/

noncomputable section

namespace Goldbach.ZetaRichert

open Real Complex Finset BigOperators

/-! ### Section 1: Elementary exponential sum bounds and Abel summation -/

/-- The additive character `e(u) = exp(2π i u)`. -/
def eExp (u : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))

lemma norm_eExp (u : ℝ) : ‖eExp u‖ = 1 := by
  unfold eExp
  have h : (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) = ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma eExp_zero : eExp 0 = 1 := by simp [eExp]

lemma eExp_add (u v : ℝ) : eExp (u + v) = eExp u * eExp v := by
  unfold eExp
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma eExp_neg (u : ℝ) : eExp (-u) = starRingEnd ℂ (eExp u) := by
  unfold eExp
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

lemma eExp_int (n : ℤ) : eExp (n : ℝ) = 1 := by
  unfold eExp
  have h : (2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) : ℂ)) = (n : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma eExp_sub_int (u : ℝ) (n : ℤ) : eExp (u - n) = eExp u := by
  rw [sub_eq_add_neg, eExp_add, show -(n : ℝ) = ((-n : ℤ) : ℝ) by push_cast; ring,
    eExp_int, mul_one]

/-- Distance from `x : ℝ` to the nearest integer, `‖x‖_{ℝ/ℤ} = |x - round x|`. -/
def distInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

lemma norm_eExp_sub_one_ge (u : ℝ) : 4 * distInt u ≤ ‖eExp u - 1‖ := by
  set δ : ℝ := u - (round u : ℝ)
  have hδ : |δ| ≤ 1 / 2 := abs_sub_round u
  have heq : eExp u - 1 = eExp δ - 1 := by rw [eExp_sub_int]
  rw [heq]
  have hnorm : ‖eExp δ - 1‖ = 2 * |Real.sin (Real.pi * δ)| := by
    have hfactor : eExp δ - 1 = eExp (δ / 2) * (eExp (δ / 2) - eExp (-(δ / 2))) := by
      rw [mul_sub, ← eExp_add, ← eExp_add]
      have h1 : δ / 2 + δ / 2 = δ := by ring
      have h2 : δ / 2 + -(δ / 2) = 0 := by ring
      rw [h1, h2, eExp_zero]
    rw [hfactor, norm_mul, norm_eExp, one_mul]
    have hsin : eExp (δ / 2) - eExp (-(δ / 2)) = 2 * Complex.I * (Real.sin (Real.pi * δ) : ℂ) := by
      unfold eExp
      have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((δ / 2 : ℝ) : ℂ) =
          ((Real.pi * δ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-(δ / 2) : ℝ) : ℂ) =
          (-((Real.pi * δ : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      simp only [Complex.ofReal_sin]
      ring
    rw [hsin, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  rw [hnorm]
  have hsin_ge : 2 * |δ| ≤ |Real.sin (Real.pi * δ)| := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have harg_le : Real.pi * |δ| ≤ Real.pi / 2 := by nlinarith
    have harg_nn : 0 ≤ Real.pi * |δ| := mul_nonneg hpi.le (abs_nonneg _)
    have h1 : (2 / Real.pi) * (Real.pi * |δ|) ≤ Real.sin (Real.pi * |δ|) :=
      Real.mul_le_sin harg_nn harg_le
    have h2 : (2 / Real.pi) * (Real.pi * |δ|) = 2 * |δ| := by field_simp
    have h3 : |Real.sin (Real.pi * δ)| = Real.sin (Real.pi * |δ|) := by
      have hsn : 0 ≤ Real.sin (Real.pi * |δ|) :=
        Real.sin_nonneg_of_nonneg_of_le_pi harg_nn (by linarith)
      rcases le_or_gt 0 δ with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (by rwa [abs_of_nonneg h] at hsn)]
      · have hneg : -(Real.pi * δ) = Real.pi * |δ| := by rw [abs_of_neg h]; ring
        rw [← abs_neg, ← Real.sin_neg, hneg, abs_of_nonneg hsn]
    rw [h3]; linarith
  unfold distInt; linarith

/-- Safe geometric-sum upper bound `min(2H + 1, 1 / (2 ‖α‖))` (avoiding division by zero). -/
def geomBound (H : ℕ) (α : ℝ) : ℝ :=
  if distInt α = 0 then (2 * H + 1 : ℝ) else min (2 * H + 1 : ℝ) (1 / (2 * distInt α))

lemma geomBound_nonneg (H : ℕ) (α : ℝ) : 0 ≤ geomBound H α := by
  unfold geomBound
  split_ifs with h
  · positivity
  · exact le_min (by positivity) (by have := distInt_nonneg α; positivity)

lemma geomBound_le_triv (H : ℕ) (α : ℝ) : geomBound H α ≤ 2 * (H : ℝ) + 1 := by
  unfold geomBound
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma geomBound_le_inv (H : ℕ) {α : ℝ} (hα : 0 < distInt α) :
    geomBound H α ≤ 1 / (2 * distInt α) := by
  unfold geomBound
  rw [if_neg hα.ne']
  exact min_le_right _ _

/-- Symmetric geometric sum bound: `‖∑_{h=-H}^H e(α h)‖ ≤ geomBound H α`. -/
lemma norm_sum_Icc_eExp_le (H : ℕ) (α : ℝ) :
    ‖∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), eExp (α * (h : ℝ))‖ ≤ geomBound H α := by
  have htriv : ‖∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), eExp (α * (h : ℝ))‖ ≤ 2 * (H : ℝ) + 1 := by
    calc ‖∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), eExp (α * (h : ℝ))‖
        ≤ ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), ‖eExp (α * (h : ℝ))‖ := norm_sum_le _ _
      _ = ((Finset.Icc (-(H : ℤ)) (H : ℤ)).card : ℝ) := by simp [norm_eExp]
      _ = 2 * (H : ℝ) + 1 := by
          have hc : (Finset.Icc (-(H : ℤ)) (H : ℤ)).card = 2 * H + 1 := by
            rw [Int.card_Icc]; omega
          rw [hc]; push_cast; ring
  unfold geomBound
  split_ifs with h0
  · exact htriv
  · refine le_min htriv ?_
    have hpos : 0 < distInt α := lt_of_le_of_ne (distInt_nonneg α) (Ne.symm h0)
    have htele : (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), eExp (α * (h : ℝ))) * (eExp α - 1) =
        eExp (α * ((H : ℝ) + 1)) - eExp (α * (-(H : ℝ))) := by
      have hshift : (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), eExp (α * (h : ℝ))) * eExp α =
          ∑ h ∈ Finset.Icc (-(H : ℤ) + 1) ((H : ℤ) + 1), eExp (α * (h : ℝ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_bij (fun h _ => h + 1) ?_ ?_ ?_ ?_
        · intro h hh; simp only [Finset.mem_Icc] at hh ⊢; omega
        · intro a _ b _ hab; omega
        · intro b hb; refine ⟨b - 1, ?_, by omega⟩
          simp only [Finset.mem_Icc] at hb ⊢; omega
        · intro h _
          rw [← eExp_add]; congr 1; push_cast; ring
      rw [mul_sub, mul_one, hshift]
      have hsplit1 : Finset.Icc (-(H : ℤ) + 1) ((H : ℤ) + 1) =
          insert ((H : ℤ) + 1) (Finset.Icc (-(H : ℤ) + 1) (H : ℤ)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsplit2 : Finset.Icc (-(H : ℤ)) (H : ℤ) =
          insert (-(H : ℤ)) (Finset.Icc (-(H : ℤ) + 1) (H : ℤ)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : ((H : ℤ) + 1) ∉ Finset.Icc (-(H : ℤ) + 1) (H : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      have hnot2 : (-(H : ℤ)) ∉ Finset.Icc (-(H : ℤ) + 1) (H : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit1, hsplit2, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
      push_cast; ring
    have hnorm_rhs : ‖eExp (α * ((H : ℝ) + 1)) - eExp (α * (-(H : ℝ)))‖ ≤ 2 := by
      calc ‖eExp (α * ((H : ℝ) + 1)) - eExp (α * (-(H : ℝ)))‖
          ≤ ‖eExp (α * ((H : ℝ) + 1))‖ + ‖eExp (α * (-(H : ℝ)))‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_eExp, norm_eExp]; norm_num
    have h4 : 4 * distInt α ≤ ‖eExp α - 1‖ := norm_eExp_sub_one_ge α
    have hprod : ‖∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), eExp (α * (h : ℝ))‖ * (4 * distInt α) ≤ 2 := by
      calc ‖∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), eExp (α * (h : ℝ))‖ * (4 * distInt α)
          ≤ ‖∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), eExp (α * (h : ℝ))‖ * ‖eExp α - 1‖ :=
            mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
        _ = ‖(∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), eExp (α * (h : ℝ))) * (eExp α - 1)‖ :=
            (norm_mul _ _).symm
        _ = ‖eExp (α * ((H : ℝ) + 1)) - eExp (α * (-(H : ℝ)))‖ := by rw [htele]
        _ ≤ 2 := hnorm_rhs
    rw [le_div_iff₀ (by positivity)]
    linarith

/-- Harmonic sum bound: for any finite set `T ⊆ ℕ` of positive integers with `T.card ≤ L`,
`∑ t ∈ T, (1 : ℝ) / t ≤ 1 + Real.log L` (for `L ≥ 1`). -/
private lemma sum_inv_finset_pos_le {T : Finset ℕ} {L : ℕ} (hL : 1 ≤ L)
    (hpos : ∀ t ∈ T, 1 ≤ t) (hcard : T.card ≤ L) :
    ∑ t ∈ T, (1 : ℝ) / (t : ℝ) ≤ 1 + Real.log (L : ℝ) := by
  have hle_Icc : ∑ t ∈ T, (1 : ℝ) / (t : ℝ) ≤ ∑ r ∈ Finset.Icc 1 L, (1 : ℝ) / (r : ℝ) := by
    set A := T ∩ Finset.Icc 1 L
    set B := T \ Finset.Icc 1 L
    set C := Finset.Icc 1 L \ T
    have hAB : T = A ∪ B := by
      ext x; simp only [A, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hAC : Finset.Icc 1 L = A ∪ C := by
      ext x; simp only [A, C, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hdAB : Disjoint A B := by
      rw [Finset.disjoint_left]; intro x hxA hxB
      exact (Finset.mem_sdiff.mp hxB).2 (Finset.mem_inter.mp hxA).2
    have hdAC : Disjoint A C := by
      rw [Finset.disjoint_left]; intro x hxA hxC
      exact (Finset.mem_sdiff.mp hxC).2 (Finset.mem_inter.mp hxA).1
    have hB_le_C : B.card ≤ C.card := by
      have h1 : A.card + B.card = T.card := by rw [← Finset.card_union_of_disjoint hdAB, ← hAB]
      have h2 : A.card + C.card = L := by
        rw [← Finset.card_union_of_disjoint hdAC, ← hAC, Nat.card_Icc]; omega
      omega
    have hB_sum : ∑ t ∈ B, (1 : ℝ) / (t : ℝ) ≤ (B.card : ℝ) / (L : ℝ) := by
      calc ∑ t ∈ B, (1 : ℝ) / (t : ℝ)
          ≤ ∑ _t ∈ B, (1 : ℝ) / (L : ℝ) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have htT : t ∈ T := (Finset.mem_sdiff.mp ht).1
            have htnot : t ∉ Finset.Icc 1 L := (Finset.mem_sdiff.mp ht).2
            have ht_gt : L < t := by
              simp only [Finset.mem_Icc] at htnot
              have := hpos t htT; omega
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast ht_gt.le)
        _ = (B.card : ℝ) / (L : ℝ) := by simp [div_eq_mul_inv]
    have hC_sum : (C.card : ℝ) / (L : ℝ) ≤ ∑ r ∈ C, (1 : ℝ) / (r : ℝ) := by
      calc (C.card : ℝ) / (L : ℝ)
          = ∑ _r ∈ C, (1 : ℝ) / (L : ℝ) := by simp [div_eq_mul_inv]
        _ ≤ ∑ r ∈ C, (1 : ℝ) / (r : ℝ) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hrI : r ∈ Finset.Icc 1 L := (Finset.mem_sdiff.mp hr).1
            simp only [Finset.mem_Icc] at hrI
            exact one_div_le_one_div_of_le (by exact_mod_cast hrI.1) (by exact_mod_cast hrI.2)
    rw [hAB, Finset.sum_union hdAB, hAC, Finset.sum_union hdAC]
    have hBC : (B.card : ℝ) / (L : ℝ) ≤ (C.card : ℝ) / (L : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hB_le_C) (by positivity)
    linarith
  have hharm : ∑ r ∈ Finset.Icc 1 L, (1 : ℝ) / (r : ℝ) ≤ 1 + Real.log (L : ℝ) := by
    clear hcard hle_Icc hpos T
    induction L with
    | zero => omega
    | succ n ih =>
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hn1 : 1 ≤ n := by omega
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
        have hih := ih hn1
        have hlog_step : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
            Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
          have h1 : (1 : ℝ) - (n : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 / ((n + 1 : ℕ) : ℝ) := by
            push_cast; field_simp; ring
          have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hn1_pos hn_pos)
          rw [inv_div, h1] at h2
          exact h2
        calc (∑ r ∈ Finset.Icc 1 n, (1 : ℝ) / (r : ℝ)) + 1 / ((n + 1 : ℕ) : ℝ)
            ≤ (1 + Real.log (n : ℝ)) + (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) :=
              add_le_add hih hlog_step
          _ = 1 + Real.log ((n + 1 : ℕ) : ℝ) := by ring
  exact hle_Icc.trans hharm

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ s₁ ∪ s₂, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ ∑ x ∈ s₁, f x + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hinter : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x :=
    Finset.sum_nonneg fun x hx => hf x (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)
  linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] {s : Finset α}
    {t : α → Finset β} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg (fun x _ => hf x)).trans (add_le_add le_rfl ih)

/-- Direct spacing bound on `∑_{|m| ≤ H} geomBound H (α * m)` for `0 < |α| ≤ 1/2` and `H ≥ 1`.
No Dirichlet approximation needed: since `|α| ≤ 1/2`, consecutive values `α * m` in each block of
length `L = ⌊1/(2|α|)⌋` are spaced by `|α|` within an interval of length `< 1/2`. -/
lemma sum_geomBound_le {H : ℕ} (hH : 1 ≤ H) {α : ℝ} (hα0 : 0 < |α|) (hα1 : |α| ≤ 1 / 2) :
    ∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), geomBound H (α * (m : ℝ)) ≤
      200 * ((H : ℝ) ^ 2 * |α| + (H : ℝ) * (1 + Real.log (1 / |α|)) +
        (1 + Real.log (1 / |α|)) / |α|) := by
  have hα_ne : α ≠ 0 := abs_pos.mp hα0
  set L : ℕ := ⌊1 / (2 * |α|)⌋₊
  have hL_ge1 : 1 ≤ L := by
    refine Nat.le_floor ?_
    push_cast; rw [one_le_div (by positivity)]; linarith
  have hL_le : (L : ℝ) ≤ 1 / (2 * |α|) := Nat.floor_le (by positivity)
  have hL_ge : 1 / (4 * |α|) ≤ (L : ℝ) := by
    have hlt : 1 / (2 * |α|) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge1
    have h2 : 1 / (2 * |α|) ≤ 2 * (L : ℝ) := by linarith
    have h3 : 1 / (4 * |α|) = (1 / (2 * |α|)) / 2 := by ring
    linarith
  have hlogL_le : Real.log (L : ℝ) ≤ Real.log (1 / |α|) := by
    refine Real.log_le_log (by positivity) ?_
    calc (L : ℝ) ≤ 1 / (2 * |α|) := hL_le
      _ ≤ 1 / |α| := div_le_div_of_nonneg_left (by norm_num) hα0 (by linarith)
  -- Bound on a single block `[a, a + L)` of length `L`
  have hblock : ∀ a : ℤ, ∑ j ∈ Finset.range L, geomBound H (α * ((a + (j : ℤ) : ℤ) : ℝ)) ≤
      3 * (2 * (H : ℝ) + 1) + 12 * (1 + Real.log (L : ℝ)) / |α| := by
    intro a
    set u0 : ℝ := α * (a : ℝ)
    set n0 : ℤ := round u0
    have hround_mem : ∀ j ∈ Finset.range L,
        round (α * ((a + (j : ℤ) : ℤ) : ℝ)) ∈ ({n0 - 1, n0, n0 + 1} : Finset ℤ) := by
      intro j hj
      have hj_lt : (j : ℝ) < (L : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
      have hdiff : |α * ((a + (j : ℤ) : ℤ) : ℝ) - u0| < 1 / 2 := by
        have : α * ((a + (j : ℤ) : ℤ) : ℝ) - u0 = α * (j : ℝ) := by push_cast [u0]; ring
        rw [this, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)]
        calc |α| * (j : ℝ) < |α| * (L : ℝ) := mul_lt_mul_of_pos_left hj_lt hα0
          _ ≤ |α| * (1 / (2 * |α|)) := mul_le_mul_of_nonneg_left hL_le hα0.le
          _ = 1 / 2 := by field_simp
      have h1 : |(round (α * ((a + (j : ℤ) : ℤ) : ℝ)) : ℝ) - (n0 : ℝ)| < 3 / 2 := by
        have hr1 : |α * ((a + (j : ℤ) : ℤ) : ℝ) - (round (α * ((a + (j : ℤ) : ℤ) : ℝ)) : ℝ)| ≤ 1 / 2 :=
          abs_sub_round _
        have hr0 : |u0 - (n0 : ℝ)| ≤ 1 / 2 := abs_sub_round _
        have htri := abs_sub_le (round (α * ((a + (j : ℤ) : ℤ) : ℝ)) : ℝ)
          (α * ((a + (j : ℤ) : ℤ) : ℝ)) (n0 : ℝ)
        have htri2 := abs_sub_le (α * ((a + (j : ℤ) : ℤ) : ℝ)) u0 (n0 : ℝ)
        have hsym : |(round (α * ((a + (j : ℤ) : ℤ) : ℝ)) : ℝ) - α * ((a + (j : ℤ) : ℤ) : ℝ)| =
            |α * ((a + (j : ℤ) : ℤ) : ℝ) - (round (α * ((a + (j : ℤ) : ℤ) : ℝ)) : ℝ)| := abs_sub_comm _ _
        linarith
      have hint : |round (α * ((a + (j : ℤ) : ℤ) : ℝ)) - n0| ≤ 1 := by
        have h2 : ((|round (α * ((a + (j : ℤ) : ℤ) : ℝ)) - n0| : ℤ) : ℝ) < 3 / 2 := by
          rw [Int.cast_abs, Int.cast_sub]; exact h1
        have h3 : |round (α * ((a + (j : ℤ) : ℤ) : ℝ)) - n0| < 2 := by
          by_contra hge; push Not at hge
          have : (2 : ℝ) ≤ ((|round (α * ((a + (j : ℤ) : ℤ) : ℝ)) - n0| : ℤ) : ℝ) := by
            exact_mod_cast hge
          linarith
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have := abs_le.mp hint
      omega
    -- Bound contribution of a fixed nearest integer `n`
    have hfixed_n : ∀ n : ℤ,
        ∑ j ∈ (Finset.range L).filter (fun j : ℕ => round (α * ((a + (j : ℤ) : ℤ) : ℝ)) = n),
          geomBound H (α * ((a + (j : ℤ) : ℤ) : ℝ)) ≤
        (2 * (H : ℝ) + 1) + 4 * (1 + Real.log (L : ℝ)) / |α| := by
      intro n
      set S : Finset ℕ := (Finset.range L).filter (fun j : ℕ => round (α * ((a + (j : ℤ) : ℤ) : ℝ)) = n)
      set jstar : ℤ := round (((n : ℝ) - u0) / α)
      set S_eq : Finset ℕ := S.filter (fun j : ℕ => (j : ℤ) = jstar)
      set S_gt : Finset ℕ := S.filter (fun j : ℕ => jstar < (j : ℤ))
      set S_lt : Finset ℕ := S.filter (fun j : ℕ => (j : ℤ) < jstar)
      have hpart : S ⊆ S_eq ∪ (S_gt ∪ S_lt) := by
        intro j hj
        simp only [S_eq, S_gt, S_lt, Finset.mem_union, Finset.mem_filter]
        rcases lt_trichotomy (j : ℤ) jstar with h | h | h
        · exact Or.inr (Or.inr ⟨hj, h⟩)
        · exact Or.inl ⟨hj, h⟩
        · exact Or.inr (Or.inl ⟨hj, h⟩)
      have hS_le : ∑ j ∈ S, geomBound H (α * ((a + (j : ℤ) : ℤ) : ℝ)) ≤
          (∑ j ∈ S_eq, geomBound H (α * ((a + (j : ℤ) : ℤ) : ℝ))) +
          (∑ j ∈ S_gt, geomBound H (α * ((a + (j : ℤ) : ℤ) : ℝ))) +
          (∑ j ∈ S_lt, geomBound H (α * ((a + (j : ℤ) : ℤ) : ℝ))) := by
        calc ∑ j ∈ S, geomBound H (α * ((a + (j : ℤ) : ℤ) : ℝ))
            ≤ ∑ j ∈ S_eq ∪ (S_gt ∪ S_lt), geomBound H (α * ((a + (j : ℤ) : ℤ) : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hpart (fun _ _ _ => geomBound_nonneg _ _)
          _ ≤ (∑ j ∈ S_eq, geomBound H (α * ((a + (j : ℤ) : ℤ) : ℝ))) +
              ∑ j ∈ S_gt ∪ S_lt, geomBound H (α * ((a + (j : ℤ) : ℤ) : ℝ)) :=
              sum_union_le_of_nonneg (fun _ _ => geomBound_nonneg _ _)
          _ ≤ _ := by
              have := sum_union_le_of_nonneg (s₁ := S_gt) (s₂ := S_lt)
                (f := fun j : ℕ => geomBound H (α * ((a + (j : ℤ) : ℤ) : ℝ)))
                (fun _ _ => geomBound_nonneg _ _)
              linarith
      -- `S_eq` has at most 1 element
      have hSeq : ∑ j ∈ S_eq, geomBound H (α * ((a + (j : ℤ) : ℤ) : ℝ)) ≤ 2 * (H : ℝ) + 1 := by
        have hcard1 : S_eq.card ≤ 1 := Finset.card_le_one.mpr fun j1 hj1 j2 hj2 => by
          have h1 := (Finset.mem_filter.mp hj1).2
          have h2 := (Finset.mem_filter.mp hj2).2
          omega
        calc ∑ j ∈ S_eq, geomBound H (α * ((a + (j : ℤ) : ℤ) : ℝ))
            ≤ ∑ _j ∈ S_eq, (2 * (H : ℝ) + 1) :=
              Finset.sum_le_sum fun j _ => geomBound_le_triv H _
          _ = (S_eq.card : ℝ) * (2 * (H : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 * (2 * (H : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard1) (by positivity)
          _ = 2 * (H : ℝ) + 1 := one_mul _
      -- Helper: for `j ∈ S` with `(j : ℤ) ≠ jstar`, `geomBound ≤ 1 / (|α| * |(j : ℤ) - jstar|)`
      have hfar : ∀ j ∈ S, (j : ℤ) ≠ jstar →
          geomBound H (α * ((a + (j : ℤ) : ℤ) : ℝ)) ≤
            1 / (|α| * (((j : ℤ) - jstar).natAbs : ℝ)) := by
        intro j hj hne
        have hrn : round (α * ((a + (j : ℤ) : ℤ) : ℝ)) = n := (Finset.mem_filter.mp hj).2
        have hd_eq : distInt (α * ((a + (j : ℤ) : ℤ) : ℝ)) =
            |α| * |(j : ℝ) - ((n : ℝ) - u0) / α| := by
          unfold distInt
          rw [hrn]
          have : α * ((a + (j : ℤ) : ℤ) : ℝ) - (n : ℝ) = α * ((j : ℝ) - ((n : ℝ) - u0) / α) := by
            push_cast [u0]; field_simp; ring
          rw [this, abs_mul]
        have hdist_j : (1 / 2 : ℝ) * (((j : ℤ) - jstar).natAbs : ℝ) ≤
            |(j : ℝ) - ((n : ℝ) - u0) / α| := by
          have h1 : |((n : ℝ) - u0) / α - (jstar : ℝ)| ≤ 1 / 2 := abs_sub_round _
          have h2 : (((j : ℤ) - jstar).natAbs : ℝ) = |(j : ℝ) - (jstar : ℝ)| := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast]
          have h3 : (1 : ℝ) ≤ |(j : ℝ) - (jstar : ℝ)| := by
            rw [← h2]; exact_mod_cast (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne))
          have htri := abs_sub_le (j : ℝ) (((n : ℝ) - u0) / α) (jstar : ℝ)
          rw [h2]; linarith
        have hpos_nat : 0 < (((j : ℤ) - jstar).natAbs : ℝ) := by
          exact_mod_cast (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne))
        have hdist_pos : 0 < distInt (α * ((a + (j : ℤ) : ℤ) : ℝ)) := by
          rw [hd_eq]; exact mul_pos hα0 (lt_of_lt_of_le (by positivity) hdist_j)
        calc geomBound H (α * ((a + (j : ℤ) : ℤ) : ℝ))
            ≤ 1 / (2 * distInt (α * ((a + (j : ℤ) : ℤ) : ℝ))) := geomBound_le_inv H hdist_pos
          _ ≤ 1 / (|α| * (((j : ℤ) - jstar).natAbs : ℝ)) := by
              refine one_div_le_one_div_of_le (by positivity) ?_
              rw [hd_eq]
              nlinarith
      -- Bound `S_gt` and `S_lt` via `sum_inv_finset_pos_le`
      have hSgt : ∑ j ∈ S_gt, geomBound H (α * ((a + (j : ℤ) : ℤ) : ℝ)) ≤
          2 * (1 + Real.log (L : ℝ)) / |α| := by
        have h1 : ∑ j ∈ S_gt, geomBound H (α * ((a + (j : ℤ) : ℤ) : ℝ)) ≤
            (1 / |α|) * ∑ j ∈ S_gt, (1 : ℝ) / (((j : ℤ) - jstar).natAbs : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj => ?_
          have hjS := (Finset.mem_filter.mp hj).1
          have hjgt := (Finset.mem_filter.mp hj).2
          have := hfar j hjS (ne_of_gt hjgt)
          linarith [show (1 / |α|) * (1 / (((j : ℤ) - jstar).natAbs : ℝ)) =
            1 / (|α| * (((j : ℤ) - jstar).natAbs : ℝ)) by ring]
        have hinj : Set.InjOn (fun j : ℕ => ((j : ℤ) - jstar).natAbs) (S_gt : Set ℕ) := by
          intro j1 hj1 j2 hj2 heq
          have h1 := (Finset.mem_filter.mp hj1).2
          have h2 := (Finset.mem_filter.mp hj2).2
          have hpos1 : (0 : ℤ) ≤ (j1 : ℤ) - jstar := by omega
          have hpos2 : (0 : ℤ) ≤ (j2 : ℤ) - jstar := by omega
          have hz : (((j1 : ℤ) - jstar).natAbs : ℤ) = (((j2 : ℤ) - jstar).natAbs : ℤ) := by exact_mod_cast heq
          rw [Int.natAbs_of_nonneg hpos1, Int.natAbs_of_nonneg hpos2] at hz
          omega
        have hsum_img : ∑ j ∈ S_gt, (1 : ℝ) / (((j : ℤ) - jstar).natAbs : ℝ) =
            ∑ t ∈ S_gt.image (fun j : ℕ => ((j : ℤ) - jstar).natAbs), (1 : ℝ) / (t : ℝ) :=
          (Finset.sum_image (f := fun t : ℕ => (1 : ℝ) / (t : ℝ))
            (g := fun j : ℕ => ((j : ℤ) - jstar).natAbs) (fun a ha b hb h => hinj ha hb h)).symm
        have hcard_le : (S_gt.image (fun j : ℕ => ((j : ℤ) - jstar).natAbs)).card ≤ L := by
          calc (S_gt.image _).card ≤ S_gt.card := Finset.card_image_le
            _ ≤ S.card := Finset.card_filter_le _ _
            _ ≤ (Finset.range L).card := Finset.card_filter_le _ _
            _ = L := Finset.card_range L
        have hpos_img : ∀ t ∈ S_gt.image (fun j : ℕ => ((j : ℤ) - jstar).natAbs), 1 ≤ t := by
          intro t ht
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
          have := (Finset.mem_filter.mp hj).2
          omega
        have h2 := sum_inv_finset_pos_le hL_ge1 hpos_img hcard_le
        rw [hsum_img] at h1
        have h3 : (1 / |α|) * (1 + Real.log (L : ℝ)) ≤ 2 * (1 + Real.log (L : ℝ)) / |α| := by
          have hlog_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL_ge1)
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right (by linarith) hα0.le
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans h3)
      have hSlt : ∑ j ∈ S_lt, geomBound H (α * ((a + (j : ℤ) : ℤ) : ℝ)) ≤
          2 * (1 + Real.log (L : ℝ)) / |α| := by
        have h1 : ∑ j ∈ S_lt, geomBound H (α * ((a + (j : ℤ) : ℤ) : ℝ)) ≤
            (1 / |α|) * ∑ j ∈ S_lt, (1 : ℝ) / (((j : ℤ) - jstar).natAbs : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj => ?_
          have hjS := (Finset.mem_filter.mp hj).1
          have hjlt := (Finset.mem_filter.mp hj).2
          have := hfar j hjS (ne_of_lt hjlt)
          linarith [show (1 / |α|) * (1 / (((j : ℤ) - jstar).natAbs : ℝ)) =
            1 / (|α| * (((j : ℤ) - jstar).natAbs : ℝ)) by ring]
        have hinj : Set.InjOn (fun j : ℕ => ((j : ℤ) - jstar).natAbs) (S_lt : Set ℕ) := by
          intro j1 hj1 j2 hj2 heq
          have h1 := (Finset.mem_filter.mp hj1).2
          have h2 := (Finset.mem_filter.mp hj2).2
          have hneg1 : (0 : ℤ) ≤ jstar - (j1 : ℤ) := by omega
          have hneg2 : (0 : ℤ) ≤ jstar - (j2 : ℤ) := by omega
          have hz : ((jstar - (j1 : ℤ)).natAbs : ℤ) = ((jstar - (j2 : ℤ)).natAbs : ℤ) := by
            rw [show jstar - (j1 : ℤ) = -((j1 : ℤ) - jstar) by ring,
              show jstar - (j2 : ℤ) = -((j2 : ℤ) - jstar) by ring,
              Int.natAbs_neg, Int.natAbs_neg]
            exact_mod_cast heq
          rw [Int.natAbs_of_nonneg hneg1, Int.natAbs_of_nonneg hneg2] at hz
          omega
        have hsum_img : ∑ j ∈ S_lt, (1 : ℝ) / (((j : ℤ) - jstar).natAbs : ℝ) =
            ∑ t ∈ S_lt.image (fun j : ℕ => ((j : ℤ) - jstar).natAbs), (1 : ℝ) / (t : ℝ) :=
          (Finset.sum_image (f := fun t : ℕ => (1 : ℝ) / (t : ℝ))
            (g := fun j : ℕ => ((j : ℤ) - jstar).natAbs) (fun a ha b hb h => hinj ha hb h)).symm
        have hcard_le : (S_lt.image (fun j : ℕ => ((j : ℤ) - jstar).natAbs)).card ≤ L := by
          calc (S_lt.image _).card ≤ S_lt.card := Finset.card_image_le
            _ ≤ S.card := Finset.card_filter_le _ _
            _ ≤ (Finset.range L).card := Finset.card_filter_le _ _
            _ = L := Finset.card_range L
        have hpos_img : ∀ t ∈ S_lt.image (fun j : ℕ => ((j : ℤ) - jstar).natAbs), 1 ≤ t := by
          intro t ht
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
          have := (Finset.mem_filter.mp hj).2
          omega
        have h2 := sum_inv_finset_pos_le hL_ge1 hpos_img hcard_le
        rw [hsum_img] at h1
        have h3 : (1 / |α|) * (1 + Real.log (L : ℝ)) ≤ 2 * (1 + Real.log (L : ℝ)) / |α| := by
          have hlog_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL_ge1)
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right (by linarith) hα0.le
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans h3)
      have h2plus2 : 2 * (1 + Real.log (L : ℝ)) / |α| + 2 * (1 + Real.log (L : ℝ)) / |α| =
          4 * (1 + Real.log (L : ℝ)) / |α| := by ring
      linarith [hS_le, hSeq, hSgt, hSlt, h2plus2]
    -- Sum `hfixed_n` over the 3 possible nearest integers `n0 - 1, n0, n0 + 1`
    have hcov : Finset.range L =
        ({n0 - 1, n0, n0 + 1} : Finset ℤ).biUnion
          (fun n => (Finset.range L).filter (fun j : ℕ => round (α * ((a + (j : ℤ) : ℤ) : ℝ)) = n)) := by
      ext j; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hj; exact ⟨round (α * ((a + (j : ℤ) : ℤ) : ℝ)), hround_mem j hj, hj, rfl⟩
      · rintro ⟨_, _, hj, _⟩; exact hj
    rw [hcov]
    calc ∑ j ∈ ({n0 - 1, n0, n0 + 1} : Finset ℤ).biUnion
            (fun n => (Finset.range L).filter (fun j : ℕ => round (α * ((a + (j : ℤ) : ℤ) : ℝ)) = n)),
            geomBound H (α * ((a + (j : ℤ) : ℤ) : ℝ))
        ≤ ∑ n ∈ ({n0 - 1, n0, n0 + 1} : Finset ℤ),
            ∑ j ∈ (Finset.range L).filter (fun j : ℕ => round (α * ((a + (j : ℤ) : ℤ) : ℝ)) = n),
              geomBound H (α * ((a + (j : ℤ) : ℤ) : ℝ)) :=
          sum_biUnion_le_of_nonneg (fun _ => geomBound_nonneg _ _)
      _ ≤ ∑ _n ∈ ({n0 - 1, n0, n0 + 1} : Finset ℤ),
            ((2 * (H : ℝ) + 1) + 4 * (1 + Real.log (L : ℝ)) / |α|) :=
          Finset.sum_le_sum fun n _ => hfixed_n n
      _ ≤ 3 * ((2 * (H : ℝ) + 1) + 4 * (1 + Real.log (L : ℝ)) / |α|) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard3 : ({n0 - 1, n0, n0 + 1} : Finset ℤ).card ≤ 3 := by
            calc ({n0 - 1, n0, n0 + 1} : Finset ℤ).card
                ≤ ({n0, n0 + 1} : Finset ℤ).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({n0 + 1} : Finset ℤ).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
              _ = 3 := by simp
          have hlog_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL_ge1)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard3) (by positivity)
      _ = 3 * (2 * (H : ℝ) + 1) + 12 * (1 + Real.log (L : ℝ)) / |α| := by ring
  -- Cover `Icc (-H) H` by `K = (2*H + 1) / L + 1` blocks of length `L`
  set K : ℕ := (2 * H + 1) / L + 1
  have hcov_Icc : Finset.Icc (-(H : ℤ)) (H : ℤ) ⊆
      (Finset.range K).biUnion (fun b =>
        (Finset.range L).image (fun j : ℕ => -(H : ℤ) + (b : ℤ) * (L : ℤ) + (j : ℤ))) := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    set d : ℕ := (m + (H : ℤ)).toNat
    have hd_lt : d < 2 * H + 1 := by omega
    have hm_eq : m = -(H : ℤ) + (d : ℤ) := by omega
    refine Finset.mem_biUnion.mpr ⟨d / L, Finset.mem_range.mpr ?_,
      Finset.mem_image.mpr ⟨d % L, Finset.mem_range.mpr (Nat.mod_lt d (by omega)), ?_⟩⟩
    · have : d / L ≤ (2 * H + 1) / L := Nat.div_le_div_right hd_lt.le
      omega
    · have hdiv := Nat.div_add_mod d L
      have hdivz : (L : ℤ) * ((d / L : ℕ) : ℤ) + ((d % L : ℕ) : ℤ) = (d : ℤ) := by exact_mod_cast hdiv
      linarith
  have hsum_K : ∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), geomBound H (α * (m : ℝ)) ≤
      (K : ℝ) * (3 * (2 * (H : ℝ) + 1) + 12 * (1 + Real.log (L : ℝ)) / |α|) := by
    calc ∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), geomBound H (α * (m : ℝ))
        ≤ ∑ m ∈ (Finset.range K).biUnion (fun b =>
            (Finset.range L).image (fun j : ℕ => -(H : ℤ) + (b : ℤ) * (L : ℤ) + (j : ℤ))),
            geomBound H (α * (m : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov_Icc (fun _ _ _ => geomBound_nonneg _ _)
      _ ≤ ∑ b ∈ Finset.range K,
            ∑ m ∈ (Finset.range L).image (fun j : ℕ => -(H : ℤ) + (b : ℤ) * (L : ℤ) + (j : ℤ)),
              geomBound H (α * (m : ℝ)) :=
          sum_biUnion_le_of_nonneg (fun _ => geomBound_nonneg _ _)
      _ ≤ ∑ b ∈ Finset.range K,
            ∑ j ∈ Finset.range L,
              geomBound H (α * ((-(H : ℤ) + (b : ℤ) * (L : ℤ) + (j : ℤ) : ℤ) : ℝ)) := by
          refine Finset.sum_le_sum fun b _ =>
            Finset.sum_image_le_of_nonneg (s := Finset.range L)
              (f := fun m : ℤ => geomBound H (α * (m : ℝ)))
              (g := fun j : ℕ => -(H : ℤ) + (b : ℤ) * (L : ℤ) + (j : ℤ))
              (fun _ _ => geomBound_nonneg _ _)
      _ ≤ ∑ _b ∈ Finset.range K,
            (3 * (2 * (H : ℝ) + 1) + 12 * (1 + Real.log (L : ℝ)) / |α|) :=
          Finset.sum_le_sum fun b _ => hblock (-(H : ℤ) + (b : ℤ) * (L : ℤ))
      _ = (K : ℝ) * (3 * (2 * (H : ℝ) + 1) + 12 * (1 + Real.log (L : ℝ)) / |α|) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hK_le : (K : ℝ) ≤ 12 * (H : ℝ) * |α| + 1 := by
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have hdiv : (((2 * H + 1) / L : ℕ) : ℝ) ≤ (2 * (H : ℝ) + 1) / (L : ℝ) := by
      exact_mod_cast Nat.cast_div_le (m := 2 * H + 1) (n := L)
    have h1 : (2 * (H : ℝ) + 1) / (L : ℝ) ≤ 12 * (H : ℝ) * |α| := by
      calc (2 * (H : ℝ) + 1) / (L : ℝ)
          ≤ (3 * (H : ℝ)) / (1 / (4 * |α|)) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) hL_ge
        _ = 12 * (H : ℝ) * |α| := by field_simp; ring
    have hK_cast : (K : ℝ) = (((2 * H + 1) / L : ℕ) : ℝ) + 1 := by simp [K]
    linarith
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hlog_nn : 0 ≤ Real.log (1 / |α|) :=
    Real.log_nonneg (by rw [one_le_div hα0]; linarith)
  have hinner : 3 * (2 * (H : ℝ) + 1) + 12 * (1 + Real.log (L : ℝ)) / |α| ≤
      9 * (H : ℝ) + 12 * (1 + Real.log (1 / |α|)) / |α| := by
    have := div_le_div_of_nonneg_right (by linarith : 12 * (1 + Real.log (L : ℝ)) ≤
      12 * (1 + Real.log (1 / |α|))) hα0.le
    linarith
  calc ∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), geomBound H (α * (m : ℝ))
      ≤ (K : ℝ) * (3 * (2 * (H : ℝ) + 1) + 12 * (1 + Real.log (L : ℝ)) / |α|) := hsum_K
    _ ≤ (12 * (H : ℝ) * |α| + 1) * (9 * (H : ℝ) + 12 * (1 + Real.log (1 / |α|)) / |α|) :=
        mul_le_mul hK_le hinner (by have := Real.log_nonneg (by exact_mod_cast hL_ge1 : (1 : ℝ) ≤ L); positivity)
          (by positivity)
    _ = 108 * (H : ℝ) ^ 2 * |α| + 9 * (H : ℝ) +
        144 * (H : ℝ) * (1 + Real.log (1 / |α|)) +
        12 * (1 + Real.log (1 / |α|)) / |α| := by
        field_simp; ring
    _ ≤ 200 * ((H : ℝ) ^ 2 * |α| + (H : ℝ) * (1 + Real.log (1 / |α|)) +
        (1 + Real.log (1 / |α|)) / |α|) := by
        have hA : 0 ≤ (H : ℝ) ^ 2 * |α| := by positivity
        have hB : 0 ≤ (H : ℝ) * (1 + Real.log (1 / |α|)) := by positivity
        have hC : 0 ≤ (1 + Real.log (1 / |α|)) / |α| := by positivity
        have hD : (H : ℝ) ≤ (H : ℝ) * (1 + Real.log (1 / |α|)) := by nlinarith
        have hE : 12 * (1 + Real.log (1 / |α|)) / |α| = 12 * ((1 + Real.log (1 / |α|)) / |α|) := by ring
        linarith

/-- Abel summation (summation by parts) for `∑_{n ∈ Ioc M M'} n^{-σ - it}` with `σ ≥ 0`:
if `‖∑_{n ∈ Ioc M k} n^{-it}‖ ≤ B` for every `k ∈ Ioc M M'`, then
`‖∑_{n ∈ Ioc M M'} n^{-σ - it}‖ ≤ 2 * (M : ℝ) ^ (-σ) * B`. -/
lemma abel_summation_Ioc {M M' : ℕ} (hM : 1 ≤ M) (hMM' : M ≤ M') {σ t B : ℝ}
    (hσ : 0 ≤ σ) (hB : 0 ≤ B)
    (hpart : ∀ k ∈ Finset.Ioc M M',
      ‖∑ n ∈ Finset.Ioc M k, (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤ B) :
    ‖∑ n ∈ Finset.Ioc M M', (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      2 * (M : ℝ) ^ (-σ) * B := by
  set a : ℕ → ℂ := fun n => (n : ℂ) ^ (-(t : ℂ) * Complex.I)
  set w : ℕ → ℝ := fun n => (n : ℝ) ^ (-σ)
  set S : ℕ → ℂ := fun k => ∑ n ∈ Finset.Ioc M k, a n
  have hterm : ∀ n ∈ Finset.Ioc M M',
      (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) = (w n : ℂ) * a n := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      positivity
    have h1 : (w n : ℂ) = (n : ℂ) ^ (-(σ : ℂ)) := by
      simp only [w]
      rw [Complex.ofReal_cpow hn_pos.le]
      simp
    rw [h1, ← Complex.cpow_add _ _ (by exact_mod_cast hn_pos.ne')]
    congr 1; ring
  have hsum_eq : ∑ n ∈ Finset.Ioc M M', (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) =
      ∑ n ∈ Finset.Ioc M M', (w n : ℂ) * a n :=
    Finset.sum_congr rfl hterm
  rw [hsum_eq]
  rcases eq_or_lt_of_le hMM' with rfl | hlt
  · simp; positivity
  -- Summation by parts identity by induction on `M'`
  have hsbp : ∀ K : ℕ, M < K →
      ∑ n ∈ Finset.Ioc M K, (w n : ℂ) * a n =
        (w K : ℂ) * S K + ∑ k ∈ Finset.Ioo M K, ((w k - w (k + 1) : ℝ) : ℂ) * S k := by
    intro K hMK
    induction K with
    | zero => omega
    | succ K ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hMK) with rfl | hltK
      · have h1 : Finset.Ioc M (M + 1) = {M + 1} := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; constructor <;> omega
        have h2 : Finset.Ioo M (M + 1) = ∅ := by
          ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false, not_and]; omega
        rw [h1, h2]; simp [S]
      · have hIoc : Finset.Ioc M (K + 1) = insert (K + 1) (Finset.Ioc M K) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hIoo : Finset.Ioo M (K + 1) = insert K (Finset.Ioo M K) := by
          ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
        have hnot1 : K + 1 ∉ Finset.Ioc M K := by simp
        have hnot2 : K ∉ Finset.Ioo M K := by simp
        have hS_step : S (K + 1) = S K + a (K + 1) := by
          simp only [S, hIoc, Finset.sum_insert hnot1]; ring
        rw [hIoc, Finset.sum_insert hnot1, ih hltK, hIoo, Finset.sum_insert hnot2, hS_step]
        push_cast; ring
  rw [hsbp M' hlt]
  have hw_anti : ∀ k ∈ Finset.Ioo M M', 0 ≤ w k - w (k + 1) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : 1 ≤ k := by have := (Finset.mem_Ioo.mp hk).1; omega
      positivity
    have hle : ((k + 1 : ℕ) : ℝ) ^ (-σ) ≤ (k : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos hk_pos (by push_cast; linarith) (by linarith)
    simp only [w]; linarith
  have htele : ∑ k ∈ Finset.Ioo M M', (w k - w (k + 1)) = w (M + 1) - w M' := by
    have : ∀ K : ℕ, M < K → ∑ k ∈ Finset.Ioo M K, (w k - w (k + 1)) = w (M + 1) - w K := by
      intro K hMK
      induction K with
      | zero => omega
      | succ K ih =>
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hMK) with rfl | hltK
        · have : Finset.Ioo M (M + 1) = ∅ := by
            ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false, not_and]; omega
          rw [this]; simp
        · have hIoo : Finset.Ioo M (K + 1) = insert K (Finset.Ioo M K) := by
            ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
          rw [hIoo, Finset.sum_insert (by simp), ih hltK]; ring
    exact this M' hlt
  have hwM1_le : w (M + 1) ≤ (M : ℝ) ^ (-σ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
  have hwM'_nn : 0 ≤ w M' := Real.rpow_nonneg (by positivity) _
  have hwM'_le : w M' ≤ (M : ℝ) ^ (-σ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hlt.le) (by linarith)
  calc ‖(w M' : ℂ) * S M' + ∑ k ∈ Finset.Ioo M M', ((w k - w (k + 1) : ℝ) : ℂ) * S k‖
      ≤ ‖(w M' : ℂ) * S M'‖ + ‖∑ k ∈ Finset.Ioo M M', ((w k - w (k + 1) : ℝ) : ℂ) * S k‖ :=
        norm_add_le _ _
    _ ≤ w M' * B + ∑ k ∈ Finset.Ioo M M', (w k - w (k + 1)) * B := by
        gcongr
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hwM'_nn]
          exact mul_le_mul_of_nonneg_left (hpart M' (Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩)) hwM'_nn
        · calc ‖∑ k ∈ Finset.Ioo M M', ((w k - w (k + 1) : ℝ) : ℂ) * S k‖
              ≤ ∑ k ∈ Finset.Ioo M M', ‖((w k - w (k + 1) : ℝ) : ℂ) * S k‖ := norm_sum_le _ _
            _ ≤ ∑ k ∈ Finset.Ioo M M', (w k - w (k + 1)) * B := by
                refine Finset.sum_le_sum fun k hk => ?_
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_anti k hk)]
                have hkIoc : k ∈ Finset.Ioc M M' :=
                  Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioo.mp hk).1, (Finset.mem_Ioo.mp hk).2.le⟩
                exact mul_le_mul_of_nonneg_left (hpart k hkIoc) (hw_anti k hk)
    _ = w M' * B + (w (M + 1) - w M') * B := by rw [← Finset.sum_mul, htele]
    _ = w (M + 1) * B := by ring
    _ ≤ (M : ℝ) ^ (-σ) * B := mul_le_mul_of_nonneg_right hwM1_le hB
    _ ≤ 2 * (M : ℝ) ^ (-σ) * B := by
        have : 0 ≤ (M : ℝ) ^ (-σ) * B := mul_nonneg (Real.rpow_nonneg (by positivity) _) hB
        linarith

/-- Kusmin–Landau bound for the tail `M ≥ t`:
for `t ≥ 3`, `t ≤ M`, and `M ≤ M' ≤ 2 * M`, `‖∑_{n ∈ Ioc M M'} n^{-it}‖ ≤ 16 * π * M / t`. -/
lemma kusmin_landau_tail {M M' : ℕ} {t : ℝ} (ht : 3 ≤ t) (hMt : t ≤ (M : ℝ))
    (hMM' : M ≤ M') (hM'2 : M' ≤ 2 * M) :
    ‖∑ n ∈ Finset.Ioc M M', (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤ 20 * Real.pi * (M : ℝ) / t := by
  rcases eq_or_lt_of_le hMM' with rfl | hlt
  · simp; positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  -- Rewrite `n^{-it} = eExp (-(t / (2π)) * log n)`
  set f : ℕ → ℂ := fun n => (n : ℂ) ^ (-(t : ℂ) * Complex.I)
  have hf_norm : ∀ n : ℕ, 1 ≤ n → ‖f n‖ = 1 := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    simp only [f]
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
    simp
  have hf_ratio : ∀ n : ℕ, M < n →
      f (n + 1) / f n = eExp (-(t / (2 * Real.pi)) * Real.log (1 + 1 / (n : ℝ))) := by
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    simp only [f, eExp]
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn1_pos.ne'),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne'),
      ← Complex.exp_sub]
    congr 1
    have hlog1 : Complex.log ((n + 1 : ℕ) : ℂ) = (Real.log ((n + 1 : ℕ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log hn1_pos.le]
    have hlog2 : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
    have hlog : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) = Real.log (1 + 1 / (n : ℝ)) := by
      rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
      congr 1; push_cast; field_simp [hn_pos.ne']
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hlogc : (Real.log (1 + 1 / (n : ℝ)) : ℂ) =
        (Real.log ((n + 1 : ℕ) : ℝ) : ℂ) - (Real.log (n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub, hlog]
    rw [hlog1, hlog2]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [hlogc]
    field_simp [hpi]
    ring
  -- Let `d n = f (n + 1) / f n - 1 = eExp (-θ n) - 1` where `θ n = (t / (2π)) * log(1 + 1/n)`
  set θ : ℕ → ℝ := fun n => (t / (2 * Real.pi)) * Real.log (1 + 1 / (n : ℝ))
  set d : ℕ → ℂ := fun n => eExp (-θ n) - 1
  have hθ_bounds : ∀ n ∈ Finset.Ioc M M',
      t / (8 * Real.pi * (M : ℝ)) ≤ θ n ∧ θ n ≤ 1 / (2 * Real.pi) := by
    intro n hn
    have hn_gt : M < n := (Finset.mem_Ioc.mp hn).1
    have hn_le : n ≤ 2 * M := (Finset.mem_Ioc.mp hn).2.trans hM'2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [show (M : ℝ) < (n : ℝ) by exact_mod_cast hn_gt]
    have hlog_le : Real.log (1 + 1 / (n : ℝ)) ≤ 1 / (n : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (n : ℝ))
      linarith
    have hlog_ge : 1 / (2 * (n : ℝ)) ≤ Real.log (1 + 1 / (n : ℝ)) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 1 + 1 / (n : ℝ))
      have h2 : 1 - (1 + 1 / (n : ℝ))⁻¹ = 1 / ((n : ℝ) + 1) := by field_simp; ring
      have h3 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by linarith [show (M : ℝ) < (n : ℝ) by exact_mod_cast hn_gt]
        linarith
      have h4 : 1 / (2 * (n : ℝ)) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) h3
      linarith
    constructor
    · calc t / (8 * Real.pi * (M : ℝ))
          = (t / (2 * Real.pi)) * (1 / (4 * (M : ℝ))) := by ring
        _ ≤ (t / (2 * Real.pi)) * (1 / (2 * (n : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) ?_) (by positivity)
            have : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hn_le
            linarith
        _ ≤ (t / (2 * Real.pi)) * Real.log (1 + 1 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    · calc (t / (2 * Real.pi)) * Real.log (1 + 1 / (n : ℝ))
          ≤ (t / (2 * Real.pi)) * (1 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ ≤ (t / (2 * Real.pi)) * (1 / t) := by
            refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) ?_) (by positivity)
            have : (M : ℝ) < (n : ℝ) := by exact_mod_cast hn_gt
            linarith
        _ = 1 / (2 * Real.pi) := by field_simp
  have hd_ge : ∀ n ∈ Finset.Ioc M M', t / (2 * Real.pi * (M : ℝ)) ≤ ‖d n‖ := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := hθ_bounds n hn
    have hθ_pos : 0 < θ n := lt_of_lt_of_le (by positivity) hlo
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hhi_half : θ n ≤ 1 / 2 := by
      calc θ n ≤ 1 / (2 * Real.pi) := hhi
        _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hdist : distInt (-θ n) = θ n := by
      unfold distInt
      have hround : round (-θ n) = 0 := by
        rw [round_eq]
        have h1 : -θ n + 1 / 2 ≥ 0 := by linarith
        have h2 : -θ n + 1 / 2 < 1 := by linarith
        exact Int.floor_eq_zero_iff.mpr ⟨h1, h2⟩
      rw [hround, Int.cast_zero, sub_zero, abs_neg, abs_of_nonneg hθ_pos.le]
    have h4 := norm_eExp_sub_one_ge (-θ n)
    rw [hdist] at h4
    have h4lo : 4 * (t / (8 * Real.pi * (M : ℝ))) = t / (2 * Real.pi * (M : ℝ)) := by ring
    linarith
  have hd_ne : ∀ n ∈ Finset.Ioc M M', d n ≠ 0 := fun n hn h0 => by
    have := hd_ge n hn; rw [h0, norm_zero] at this
    have : (0 : ℝ) < t / (2 * Real.pi * (M : ℝ)) := by positivity
    linarith
  -- Write `f n = (f (n + 1) - f n) / d n` and sum by parts!
  have hf_eq : ∀ n ∈ Finset.Ioc M M', f n = (f (n + 1) - f n) / d n := by
    intro n hn
    have hn_gt : M < n := (Finset.mem_Ioc.mp hn).1
    have hfn_ne : f n ≠ 0 := by
      intro h0; have := hf_norm n (by omega); rw [h0, norm_zero] at this; norm_num at this
    have hr := hf_ratio n hn_gt
    have hneg : -(t / (2 * Real.pi)) * Real.log (1 + 1 / (n : ℝ)) = -θ n := by simp [θ]
    rw [hneg] at hr
    have h1 : f (n + 1) - f n = f n * d n := by
      simp only [d]
      rw [← hr, mul_sub, mul_one, mul_div_cancel₀ _ hfn_ne]
    rw [h1, mul_div_cancel_right₀ _ (hd_ne n hn)]
  -- Summation by parts on `∑_{n ∈ Ioc M M'} (f (n+1) - f n) * (1 / d n)`
  have hsum_sbp : ∑ n ∈ Finset.Ioc M M', f n =
      f (M' + 1) / d M' - f (M + 1) / d (M + 1) +
        ∑ n ∈ Finset.Ioo M M', f (n + 1) * (1 / d n - 1 / d (n + 1)) := by
    have h1 : ∑ n ∈ Finset.Ioc M M', f n = ∑ n ∈ Finset.Ioc M M', (f (n + 1) - f n) / d n :=
      Finset.sum_congr rfl hf_eq
    rw [h1]
    have haux : ∀ K : ℕ, M < K →
        ∑ n ∈ Finset.Ioc M K, (f (n + 1) - f n) / d n =
          f (K + 1) / d K - f (M + 1) / d (M + 1) +
            ∑ n ∈ Finset.Ioo M K, f (n + 1) * (1 / d n - 1 / d (n + 1)) := by
      intro K hMK
      induction K with
      | zero => omega
      | succ K ih =>
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hMK) with rfl | hltK
        · have h1 : Finset.Ioc M (M + 1) = {M + 1} := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; constructor <;> omega
          have h2 : Finset.Ioo M (M + 1) = ∅ := by
            ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false, not_and]; omega
          rw [h1, h2]; simp [sub_div]
        · have hIoc : Finset.Ioc M (K + 1) = insert (K + 1) (Finset.Ioc M K) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hIoo : Finset.Ioo M (K + 1) = insert K (Finset.Ioo M K) := by
            ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
          rw [hIoc, Finset.sum_insert (by simp), ih hltK, hIoo, Finset.sum_insert (by simp)]
          ring
    exact haux M' hlt
  -- Bound `‖1 / d n - 1 / d (n + 1)‖ = ‖d (n + 1) - d n‖ / (‖d n‖ * ‖d (n + 1)‖)`
  have hdiff_d : ∀ n ∈ Finset.Ioo M M',
      ‖1 / d n - 1 / d (n + 1)‖ ≤ 2 * Real.pi * (θ n - θ (n + 1)) / (t / (2 * Real.pi * (M : ℝ))) ^ 2 := by
    intro n hn
    have hn1 : n ∈ Finset.Ioc M M' :=
      Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioo.mp hn).1, (Finset.mem_Ioo.mp hn).2.le⟩
    have hn2 : n + 1 ∈ Finset.Ioc M M' :=
      Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ioo.mp hn).1; omega, (Finset.mem_Ioo.mp hn).2⟩
    have hθ_decr : θ (n + 1) ≤ θ n := by
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by positivity)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 1 ≤ n := by have := (Finset.mem_Ioo.mp hn).1; omega
        positivity
      have := one_div_le_one_div_of_le hn_pos (by push_cast; linarith : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
      linarith
    have hsub : 1 / d n - 1 / d (n + 1) = (d (n + 1) - d n) / (d n * d (n + 1)) := by
      field_simp [hd_ne n hn1, hd_ne (n + 1) hn2]
    rw [hsub, norm_div, norm_mul]
    have hnum : ‖d (n + 1) - d n‖ ≤ 2 * Real.pi * (θ n - θ (n + 1)) := by
      have h1 : d (n + 1) - d n = eExp (-θ (n + 1)) - eExp (-θ n) := by simp [d]
      rw [h1]
      have h2 : eExp (-θ (n + 1)) - eExp (-θ n) = eExp (-θ n) * (eExp (θ n - θ (n + 1)) - 1) := by
        rw [mul_sub, mul_one, ← eExp_add]; congr 2; ring
      rw [h2, norm_mul, norm_eExp, one_mul]
      have h3 : ‖eExp (θ n - θ (n + 1)) - 1‖ = 2 * |Real.sin (Real.pi * (θ n - θ (n + 1)))| := by
        set δ := θ n - θ (n + 1)
        have hfactor : eExp δ - 1 = eExp (δ / 2) * (eExp (δ / 2) - eExp (-(δ / 2))) := by
          rw [mul_sub, ← eExp_add, ← eExp_add]
          have ha : δ / 2 + δ / 2 = δ := by ring
          have hb : δ / 2 + -(δ / 2) = 0 := by ring
          rw [ha, hb, eExp_zero]
        rw [hfactor, norm_mul, norm_eExp, one_mul]
        have hsin : eExp (δ / 2) - eExp (-(δ / 2)) = 2 * Complex.I * (Real.sin (Real.pi * δ) : ℂ) := by
          unfold eExp
          have ha : 2 * (Real.pi : ℂ) * Complex.I * ((δ / 2 : ℝ) : ℂ) =
              ((Real.pi * δ : ℝ) : ℂ) * Complex.I := by push_cast; ring
          have hb : 2 * (Real.pi : ℂ) * Complex.I * ((-(δ / 2) : ℝ) : ℂ) =
              (-((Real.pi * δ : ℝ) : ℂ)) * Complex.I := by push_cast; ring
          rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
          simp only [Complex.ofReal_sin]
          ring
        rw [hsin, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
      rw [h3]
      have hsin_le : |Real.sin (Real.pi * (θ n - θ (n + 1)))| ≤ Real.pi * (θ n - θ (n + 1)) := by
        calc |Real.sin (Real.pi * (θ n - θ (n + 1)))|
            ≤ |Real.pi * (θ n - θ (n + 1))| := Real.abs_sin_le_abs
          _ = Real.pi * (θ n - θ (n + 1)) :=
              abs_of_nonneg (mul_nonneg Real.pi_pos.le (by linarith))
      linarith
    have hden : (t / (2 * Real.pi * (M : ℝ))) ^ 2 ≤ ‖d n‖ * ‖d (n + 1)‖ := by
      rw [sq]
      exact mul_le_mul (hd_ge n hn1) (hd_ge (n + 1) hn2) (by positivity) (norm_nonneg _)
    exact div_le_div₀ (by positivity) hnum (by positivity) hden
  -- Telescope `∑_{n ∈ Ioo M M'} (θ n - θ (n + 1)) = θ (M + 1) - θ M' ≤ θ (M + 1) ≤ t / (2π M)`
  have htele_θ : ∑ n ∈ Finset.Ioo M M', (θ n - θ (n + 1)) = θ (M + 1) - θ M' := by
    have : ∀ K : ℕ, M < K → ∑ n ∈ Finset.Ioo M K, (θ n - θ (n + 1)) = θ (M + 1) - θ K := by
      intro K hMK
      induction K with
      | zero => omega
      | succ K ih =>
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hMK) with rfl | hltK
        · have : Finset.Ioo M (M + 1) = ∅ := by
            ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false, not_and]; omega
          rw [this]; simp
        · have hIoo : Finset.Ioo M (K + 1) = insert K (Finset.Ioo M K) := by
            ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
          rw [hIoo, Finset.sum_insert (by simp), ih hltK]; ring
    exact this M' hlt
  have hθM1_le : θ (M + 1) ≤ t / (2 * Real.pi * (M : ℝ)) := by
    simp only [θ]
    have hlog_le : Real.log (1 + 1 / ((M + 1 : ℕ) : ℝ)) ≤ 1 / (M : ℝ) := by
      calc Real.log (1 + 1 / ((M + 1 : ℕ) : ℝ))
          ≤ 1 / ((M + 1 : ℕ) : ℝ) := by
            have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / ((M + 1 : ℕ) : ℝ))
            linarith
        _ ≤ 1 / (M : ℝ) := one_div_le_one_div_of_le hM_pos (by push_cast; linarith)
    calc (t / (2 * Real.pi)) * Real.log (1 + 1 / ((M + 1 : ℕ) : ℝ))
        ≤ (t / (2 * Real.pi)) * (1 / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = t / (2 * Real.pi * (M : ℝ)) := by ring
  have hθM'_nn : 0 ≤ θ M' := by
    simp only [θ]
    have hM'_pos : (0 : ℝ) < (M' : ℝ) := by
      have hM'1 : 1 ≤ M' := by omega
      positivity
    have hinv_pos : (0 : ℝ) < 1 / (M' : ℝ) := by positivity
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  -- Combine all three terms
  rw [hsum_sbp]
  have hM'_in : M' ∈ Finset.Ioc M M' := Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩
  have hM1_in : M + 1 ∈ Finset.Ioc M M' := Finset.mem_Ioc.mpr ⟨by omega, hlt⟩
  have hT1 : ‖f (M' + 1) / d M'‖ ≤ 2 * Real.pi * (M : ℝ) / t := by
    rw [norm_div, hf_norm (M' + 1) (by omega), one_div]
    rw [inv_le_comm₀ (norm_pos_iff.mpr (hd_ne M' hM'_in)) (by positivity)]
    have : (2 * Real.pi * (M : ℝ) / t)⁻¹ = t / (2 * Real.pi * (M : ℝ)) := by field_simp
    rw [this]; exact hd_ge M' hM'_in
  have hT2 : ‖f (M + 1) / d (M + 1)‖ ≤ 2 * Real.pi * (M : ℝ) / t := by
    rw [norm_div, hf_norm (M + 1) (by omega), one_div]
    rw [inv_le_comm₀ (norm_pos_iff.mpr (hd_ne (M + 1) hM1_in)) (by positivity)]
    have : (2 * Real.pi * (M : ℝ) / t)⁻¹ = t / (2 * Real.pi * (M : ℝ)) := by field_simp
    rw [this]; exact hd_ge (M + 1) hM1_in
  have hT3 : ‖∑ n ∈ Finset.Ioo M M', f (n + 1) * (1 / d n - 1 / d (n + 1))‖ ≤
      4 * Real.pi ^ 2 * (M : ℝ) / t := by
    calc ‖∑ n ∈ Finset.Ioo M M', f (n + 1) * (1 / d n - 1 / d (n + 1))‖
        ≤ ∑ n ∈ Finset.Ioo M M', ‖f (n + 1) * (1 / d n - 1 / d (n + 1))‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ioo M M',
            2 * Real.pi * (θ n - θ (n + 1)) / (t / (2 * Real.pi * (M : ℝ))) ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [norm_mul, hf_norm (n + 1) (by omega), one_mul]
          exact hdiff_d n hn
      _ = (2 * Real.pi / (t / (2 * Real.pi * (M : ℝ))) ^ 2) *
            ∑ n ∈ Finset.Ioo M M', (θ n - θ (n + 1)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
      _ = (2 * Real.pi / (t / (2 * Real.pi * (M : ℝ))) ^ 2) * (θ (M + 1) - θ M') := by
          rw [htele_θ]
      _ ≤ (2 * Real.pi / (t / (2 * Real.pi * (M : ℝ))) ^ 2) * (t / (2 * Real.pi * (M : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4 * Real.pi ^ 2 * (M : ℝ) / t := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          have ht0 : t ≠ 0 := by linarith
          have hM0 : (M : ℝ) ≠ 0 := hM_pos.ne'
          field_simp [hpi, ht0, hM0]; ring
  have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
  have h4pi2 : 4 * Real.pi ^ 2 * (M : ℝ) / t ≤ 16 * Real.pi * (M : ℝ) / t := by
    have h1 : 4 * Real.pi ^ 2 ≤ 16 * Real.pi := by nlinarith [Real.pi_pos]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hM_pos.le) (by positivity)
  calc ‖f (M' + 1) / d M' - f (M + 1) / d (M + 1) +
        ∑ n ∈ Finset.Ioo M M', f (n + 1) * (1 / d n - 1 / d (n + 1))‖
      ≤ ‖f (M' + 1) / d M' - f (M + 1) / d (M + 1)‖ +
        ‖∑ n ∈ Finset.Ioo M M', f (n + 1) * (1 / d n - 1 / d (n + 1))‖ := norm_add_le _ _
    _ ≤ (‖f (M' + 1) / d M'‖ + ‖f (M + 1) / d (M + 1)‖) +
        ‖∑ n ∈ Finset.Ioo M M', f (n + 1) * (1 / d n - 1 / d (n + 1))‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (2 * Real.pi * (M : ℝ) / t + 2 * Real.pi * (M : ℝ) / t) + 4 * Real.pi ^ 2 * (M : ℝ) / t := by
        gcongr
    _ ≤ 20 * Real.pi * (M : ℝ) / t := by
        have hsum20 : (2 * Real.pi * (M : ℝ) / t + 2 * Real.pi * (M : ℝ) / t) +
            16 * Real.pi * (M : ℝ) / t = 20 * Real.pi * (M : ℝ) / t := by ring
        linarith [h4pi2, hsum20]

/-! ### Section 2: Bilinear exponential sum bound from Karatsuba's VMVT -/

private lemma prod_sum_piFinset {ι α R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (t : ι → Finset α) (f : ι → α → R) :
    ∏ i : ι, ∑ a ∈ t i, f i a = ∑ g ∈ Fintype.piFinset t, ∏ i : ι, f i (g i) := by
  rw [Finset.prod_sum]
  refine Finset.sum_bij (fun p _ i => p i (Finset.mem_univ i)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Fintype.mem_piFinset]; intro i
    exact (Finset.mem_pi.mp hp) i (Finset.mem_univ i)
  · intro p1 _ p2 _ heq
    funext i hi
    exact congr_fun heq i
  · intro g hg
    refine ⟨fun i _ => g i, Finset.mem_pi.mpr fun i _ => (Fintype.mem_piFinset.mp hg) i, rfl⟩
  · intro p _
    exact Finset.prod_attach Finset.univ (fun i => f i (p i (Finset.mem_univ i)))

/-- The bilinear exponential sum
`W(P, α) = ∑_{x=0}^{P-1} ∑_{y=0}^{P-1} e(∑_{j=0}^{k-1} α_j * x^{j+1} * y^{j+1})`. -/
def bilinearExpSum (k P : ℕ) (α : Fin k → ℝ) : ℂ :=
  ∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
    eExp (∑ j : Fin k, α j * ((x : ℝ) ^ ((j : ℕ) + 1) * (y : ℝ) ^ ((j : ℕ) + 1)))

/-- **Vinogradov bilinear exponential sum bound** via `Goldbach.VMVT.vmvtJ`:
for any `s ≥ 1`, `k ≥ 1`, `P ≥ 1`, and `α : Fin k → ℝ`,
`‖W(P, α)‖^(4 * s^2) ≤ P^(8 * s^2 - 4 * s) * (vmvtJ s k P)^2 * ∏_j ∑_{|m| ≤ s P^{j+1}} geomBound (s P^{j+1}) (α_j * m)`. -/
theorem vinogradov_bilinear_bound {s k P : ℕ} (hs : 1 ≤ s) (hP : 1 ≤ P) (α : Fin k → ℝ) :
    ‖bilinearExpSum k P α‖ ^ (4 * s ^ 2) ≤
      (P : ℝ) ^ (8 * s ^ 2 - 4 * s) * ((Goldbach.VMVT.vmvtJ s k P : ℝ) ^ 2) *
        ∏ j : Fin k, ∑ m ∈ Finset.Icc (-((s * P ^ ((j : ℕ) + 1) : ℕ) : ℤ))
          ((s * P ^ ((j : ℕ) + 1) : ℕ) : ℤ),
          geomBound (s * P ^ ((j : ℕ) + 1)) (α j * (m : ℝ)) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  -- Define `B = ∏_j Icc (-H_j) H_j` where `H_j = s * P^{j+1}`
  let H : Fin k → ℕ := fun j => s * P ^ ((j : ℕ) + 1)
  let B : Finset (Fin k → ℤ) := Fintype.piFinset (fun j : Fin k => Finset.Icc (-(H j : ℤ)) (H j : ℤ))
  -- Difference-of-power-sums multiplicity `r(h) = #{(u, v) ∈ box^2 : S(u) - S(v) = h}`
  let box := Goldbach.VMVT.boxTuples s P
  let r : (Fin k → ℤ) → ℕ := fun h =>
    ((box ×ˢ box).filter (fun uv =>
      ∀ j : Fin k, Goldbach.VMVT.powerSums k uv.1 j - Goldbach.VMVT.powerSums k uv.2 j = h j)).card
  -- Every `(u, v) ∈ box^2` has `S(u) - S(v) ∈ B`
  have hdiff_mem : ∀ u ∈ box, ∀ v ∈ box,
      (fun j => Goldbach.VMVT.powerSums k u j - Goldbach.VMVT.powerSums k v j) ∈ B := by
    intro u hu v hv
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    have hbound : ∀ x ∈ box, 0 ≤ Goldbach.VMVT.powerSums k x j ∧
        Goldbach.VMVT.powerSums k x j ≤ (H j : ℤ) := by
      intro x hx
      dsimp only [box, Goldbach.VMVT.boxTuples] at hx
      rw [Fintype.mem_piFinset] at hx
      constructor
      · exact Finset.sum_nonneg fun i _ => pow_nonneg (Finset.mem_Ico.mp (hx i)).1 _
      · calc Goldbach.VMVT.powerSums k x j
            = ∑ i : Fin s, (x i) ^ ((j : ℕ) + 1) := rfl
          _ ≤ ∑ _i : Fin s, (P : ℤ) ^ ((j : ℕ) + 1) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hi := Finset.mem_Ico.mp (hx i)
              exact pow_le_pow_left₀ hi.1 hi.2.le _
          _ = (H j : ℤ) := by simp [H]
    obtain ⟨hu0, huH⟩ := hbound u hu
    obtain ⟨hv0, hvH⟩ := hbound v hv
    constructor <;> linarith
  -- `∑_{h ∈ B} r(h) = P^(2*s)`
  have hsum_r : (∑ h ∈ B, (r h : ℝ)) = (P : ℝ) ^ (2 * s) := by
    have hnat : ∑ h ∈ B, r h = (box ×ˢ box).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := box ×ˢ box) (t := B)
        (f := fun uv => fun j => Goldbach.VMVT.powerSums k uv.1 j - Goldbach.VMVT.powerSums k uv.2 j)
        (fun uv huv => hdiff_mem uv.1 (Finset.mem_product.mp huv).1 uv.2 (Finset.mem_product.mp huv).2)
      rw [hfib]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp only [r]; congr 1; ext uv; simp [funext_iff]
    have hbox_card : box.card = P ^ s := by
      simp [box, Goldbach.VMVT.boxTuples, Fintype.card_piFinset, Int.card_Ico]
    have hcast : (∑ h ∈ B, (r h : ℝ)) = ((∑ h ∈ B, r h : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast, hnat, Finset.card_product, hbox_card]
    push_cast; rw [← pow_add, show s + s = 2 * s by ring]
  -- `r(h) ≤ vmvtJ s k P` for every `h` (by Cauchy–Schwarz on fibers!)
  have hr_le : ∀ h : Fin k → ℤ, (r h : ℝ) ≤ (Goldbach.VMVT.vmvtJ s k P : ℝ) := by
    intro h
    exact_mod_cast Goldbach.VMVT.countSol_shifted_le k box h
  -- Define `T(h) = ∑_{x=0}^{P-1} e(∑_j α_j h_j x^{j+1})`
  let T : (Fin k → ℤ) → ℂ := fun h =>
    ∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), eExp (∑ j : Fin k, α j * (h j : ℝ) * (x : ℝ) ^ ((j : ℕ) + 1))
  -- Step 1: `‖W‖^(2*s) ≤ P^(2*s - 1) * ∑_{h ∈ B} r(h) * ‖T(h)‖`
  have hstep1 : ‖bilinearExpSum k P α‖ ^ (2 * s) ≤
      (P : ℝ) ^ (2 * s - 1) * ∑ h ∈ B, (r h : ℝ) * ‖T h‖ := by
    have hpow := Real.pow_arith_mean_le_arith_mean_pow (s := Finset.Ico (0 : ℤ) (P : ℤ))
      (w := fun _ => (1 : ℝ) / (P : ℝ))
      (z := fun x => ‖∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
        eExp (∑ j : Fin k, α j * ((x : ℝ) ^ ((j : ℕ) + 1) * (y : ℝ) ^ ((j : ℕ) + 1)))‖)
      (fun _ _ => by positivity)
      (by
        have hc : (Finset.Ico (0 : ℤ) (P : ℤ)).card = P := by simp
        rw [Finset.sum_const, hc, nsmul_eq_mul]; field_simp [hP_pos.ne'])
      (fun _ _ => norm_nonneg _)
      (2 * s)
    have hW_le : ‖bilinearExpSum k P α‖ ≤
        ∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ‖∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
          eExp (∑ j : Fin k, α j * ((x : ℝ) ^ ((j : ℕ) + 1) * (y : ℝ) ^ ((j : ℕ) + 1)))‖ :=
      norm_sum_le _ _
    have h1 : ‖bilinearExpSum k P α‖ ^ (2 * s) ≤
        (P : ℝ) ^ (2 * s - 1) * ∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ),
          ‖∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
            eExp (∑ j : Fin k, α j * ((x : ℝ) ^ ((j : ℕ) + 1) * (y : ℝ) ^ ((j : ℕ) + 1)))‖ ^ (2 * s) := by
      have hmul := mul_le_mul_of_nonneg_left hpow (pow_nonneg hP_pos.le (2 * s))
      rw [← mul_pow] at hmul
      have hL : (P : ℝ) * ∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), (1 / (P : ℝ)) *
          ‖∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
            eExp (∑ j : Fin k, α j * ((x : ℝ) ^ ((j : ℕ) + 1) * (y : ℝ) ^ ((j : ℕ) + 1)))‖ =
          ∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ‖∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
            eExp (∑ j : Fin k, α j * ((x : ℝ) ^ ((j : ℕ) + 1) * (y : ℝ) ^ ((j : ℕ) + 1)))‖ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by field_simp
      have hR : (P : ℝ) ^ (2 * s) * ∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), (1 / (P : ℝ)) *
          ‖∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
            eExp (∑ j : Fin k, α j * ((x : ℝ) ^ ((j : ℕ) + 1) * (y : ℝ) ^ ((j : ℕ) + 1)))‖ ^ (2 * s) =
          (P : ℝ) ^ (2 * s - 1) * ∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ),
            ‖∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
              eExp (∑ j : Fin k, α j * ((x : ℝ) ^ ((j : ℕ) + 1) * (y : ℝ) ^ ((j : ℕ) + 1)))‖ ^ (2 * s) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have : (P : ℝ) ^ (2 * s) * (1 / (P : ℝ)) = (P : ℝ) ^ (2 * s - 1) := by
          nth_rw 1 [show 2 * s = (2 * s - 1) + 1 by omega]
          rw [pow_succ, mul_one_div, mul_div_cancel_right₀ _ hP_pos.ne']
        rw [← mul_assoc, this]
      rw [hL, hR] at hmul
      exact (pow_le_pow_left₀ (norm_nonneg _) hW_le _).trans hmul
    -- Expand `∑_x ‖∑_y ...‖^(2*s)` as `∑_{h ∈ B} r(h) * T(h)` (real-valued!)
    have hexpand : ((∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ),
        ‖∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
          eExp (∑ j : Fin k, α j * ((x : ℝ) ^ ((j : ℕ) + 1) * (y : ℝ) ^ ((j : ℕ) + 1)))‖ ^ (2 * s) : ℝ) : ℂ) =
        ∑ h ∈ B, (r h : ℂ) * T h := by
      rw [Complex.ofReal_sum]
      have hinner : ∀ x : ℤ,
          ((‖∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
            eExp (∑ j : Fin k, α j * ((x : ℝ) ^ ((j : ℕ) + 1) * (y : ℝ) ^ ((j : ℕ) + 1)))‖ ^ (2 * s) : ℝ) : ℂ) =
          ∑ uv ∈ box ×ˢ box,
            eExp (∑ j : Fin k, α j *
              ((Goldbach.VMVT.powerSums k uv.1 j - Goldbach.VMVT.powerSums k uv.2 j : ℤ) : ℝ) *
              (x : ℝ) ^ ((j : ℕ) + 1)) := by
        intro x
        set Sx : ℂ := ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
          eExp (∑ j : Fin k, α j * ((x : ℝ) ^ ((j : ℕ) + 1) * (y : ℝ) ^ ((j : ℕ) + 1)))
        have hnorm2 : ((‖Sx‖ ^ (2 * s) : ℝ) : ℂ) = Sx ^ s * (starRingEnd ℂ Sx) ^ s := by
          rw [pow_mul, ← mul_pow, Complex.ofReal_pow, Complex.mul_conj']
          push_cast; rfl
        rw [hnorm2]
        have hpow_s : Sx ^ s = ∑ u ∈ box,
            eExp (∑ j : Fin k, α j * ((Goldbach.VMVT.powerSums k u j : ℤ) : ℝ) * (x : ℝ) ^ ((j : ℕ) + 1)) := by
          simp only [Sx, box, Goldbach.VMVT.boxTuples]
          nth_rw 1 [← Fintype.card_fin s]
          rw [← Finset.card_univ, ← Finset.prod_const, prod_sum_piFinset]
          refine Finset.sum_congr rfl fun u _ => ?_
          -- `∏ i : Fin s, eExp (∑_j α_j x^{j+1} (u i)^{j+1}) = eExp (∑_j α_j (∑_i (u i)^{j+1}) x^{j+1})`
          have hprod_e : ∀ (I : Finset (Fin s)) (g : Fin s → ℝ),
              ∏ i ∈ I, eExp (g i) = eExp (∑ i ∈ I, g i) := by
            intro I g
            induction I using Finset.cons_induction with
            | empty => simp [eExp_zero]
            | cons a I ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, eExp_add]
          rw [hprod_e, Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Goldbach.VMVT.powerSums, Int.cast_sum, Int.cast_pow, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
        have hconj_s : (starRingEnd ℂ Sx) ^ s = ∑ v ∈ box,
            eExp (-(∑ j : Fin k, α j * ((Goldbach.VMVT.powerSums k v j : ℤ) : ℝ) * (x : ℝ) ^ ((j : ℕ) + 1))) := by
          rw [← map_pow, hpow_s, map_sum]
          refine Finset.sum_congr rfl fun v _ => (eExp_neg _).symm
        rw [hpow_s, hconj_s, Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_congr rfl fun uv _ => ?_
        rw [← eExp_add]; congr 1
        rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by push_cast; ring
      simp_rw [hinner]
      rw [Finset.sum_comm]
      have hgroup : ∑ uv ∈ box ×ˢ box, ∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ),
          eExp (∑ j : Fin k, α j *
            ((Goldbach.VMVT.powerSums k uv.1 j - Goldbach.VMVT.powerSums k uv.2 j : ℤ) : ℝ) *
            (x : ℝ) ^ ((j : ℕ) + 1)) =
          ∑ h ∈ B, ∑ uv ∈ (box ×ˢ box).filter (fun uv =>
            (fun j => Goldbach.VMVT.powerSums k uv.1 j - Goldbach.VMVT.powerSums k uv.2 j) = h),
            T h := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun uv =>
            fun j => Goldbach.VMVT.powerSums k uv.1 j - Goldbach.VMVT.powerSums k uv.2 j)
          (fun uv huv => hdiff_mem uv.1 (Finset.mem_product.mp huv).1 uv.2 (Finset.mem_product.mp huv).2)]
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun uv huv => ?_
        have heq := (Finset.mem_filter.mp huv).2
        simp only [T]
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        rw [← heq]
      rw [hgroup]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      congr 1; rw [Nat.cast_inj]; dsimp only [r]; congr 1; ext uv
      rw [Finset.mem_filter, Finset.mem_filter, funext_iff]
    have hsum_le : ∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ),
        ‖∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
          eExp (∑ j : Fin k, α j * ((x : ℝ) ^ ((j : ℕ) + 1) * (y : ℝ) ^ ((j : ℕ) + 1)))‖ ^ (2 * s) ≤
        ∑ h ∈ B, (r h : ℝ) * ‖T h‖ := by
      have hnn : 0 ≤ ∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ),
          ‖∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
            eExp (∑ j : Fin k, α j * ((x : ℝ) ^ ((j : ℕ) + 1) * (y : ℝ) ^ ((j : ℕ) + 1)))‖ ^ (2 * s) :=
        Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _
      calc ∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ),
            ‖∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
              eExp (∑ j : Fin k, α j * ((x : ℝ) ^ ((j : ℕ) + 1) * (y : ℝ) ^ ((j : ℕ) + 1)))‖ ^ (2 * s)
          = ‖((∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ),
              ‖∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
                eExp (∑ j : Fin k, α j * ((x : ℝ) ^ ((j : ℕ) + 1) * (y : ℝ) ^ ((j : ℕ) + 1)))‖ ^ (2 * s) : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg hnn]
        _ = ‖∑ h ∈ B, (r h : ℂ) * T h‖ := by rw [hexpand]
        _ ≤ ∑ h ∈ B, ‖(r h : ℂ) * T h‖ := norm_sum_le _ _
        _ = ∑ h ∈ B, (r h : ℝ) * ‖T h‖ := by
            refine Finset.sum_congr rfl fun h _ => by rw [norm_mul, Complex.norm_natCast]
    exact h1.trans (mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hP_pos.le _))
  -- Step 2: Weighted power-mean inequality in `h ∈ B` with exponent `2*s`
  have hstep2 : (∑ h ∈ B, (r h : ℝ) * ‖T h‖) ^ (2 * s) ≤
      (P : ℝ) ^ (2 * s * (2 * s - 1)) * (Goldbach.VMVT.vmvtJ s k P : ℝ) *
        ∑ h ∈ B, ‖T h‖ ^ (2 * s) := by
    have hpow := Real.pow_arith_mean_le_arith_mean_pow (s := B)
      (w := fun h => (r h : ℝ) / (P : ℝ) ^ (2 * s))
      (z := fun h => ‖T h‖)
      (fun h _ => by positivity)
      (by rw [← Finset.sum_div, hsum_r, div_self (pow_pos hP_pos _).ne'])
      (fun _ _ => norm_nonneg _)
      (2 * s)
    have hmul := mul_le_mul_of_nonneg_left hpow (pow_nonneg (pow_nonneg hP_pos.le (2 * s)) (2 * s))
    rw [← mul_pow] at hmul
    have hL : (P : ℝ) ^ (2 * s) * ∑ h ∈ B, (r h : ℝ) / (P : ℝ) ^ (2 * s) * ‖T h‖ =
        ∑ h ∈ B, (r h : ℝ) * ‖T h‖ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => by field_simp
    have hR : ((P : ℝ) ^ (2 * s)) ^ (2 * s) * ∑ h ∈ B, (r h : ℝ) / (P : ℝ) ^ (2 * s) * ‖T h‖ ^ (2 * s) =
        (P : ℝ) ^ (2 * s * (2 * s - 1)) * ∑ h ∈ B, (r h : ℝ) * ‖T h‖ ^ (2 * s) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      have : ((P : ℝ) ^ (2 * s)) ^ (2 * s) / (P : ℝ) ^ (2 * s) = (P : ℝ) ^ (2 * s * (2 * s - 1)) := by
        rw [← pow_mul, show 2 * s * (2 * s) = 2 * s * (2 * s - 1) + 2 * s by
          have : 1 ≤ 2 * s := by omega
          zify [this]; ring, pow_add]
        field_simp
      calc ((P : ℝ) ^ (2 * s)) ^ (2 * s) * ((r h : ℝ) / (P : ℝ) ^ (2 * s) * ‖T h‖ ^ (2 * s))
          = (((P : ℝ) ^ (2 * s)) ^ (2 * s) / (P : ℝ) ^ (2 * s)) * ((r h : ℝ) * ‖T h‖ ^ (2 * s)) := by ring
        _ = (P : ℝ) ^ (2 * s * (2 * s - 1)) * ((r h : ℝ) * ‖T h‖ ^ (2 * s)) := by rw [this]
    rw [hL, hR] at hmul
    have hJ : ∑ h ∈ B, (r h : ℝ) * ‖T h‖ ^ (2 * s) ≤
        (Goldbach.VMVT.vmvtJ s k P : ℝ) * ∑ h ∈ B, ‖T h‖ ^ (2 * s) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right (hr_le h) (pow_nonneg (norm_nonneg _) _)
    calc (∑ h ∈ B, (r h : ℝ) * ‖T h‖) ^ (2 * s)
        ≤ (P : ℝ) ^ (2 * s * (2 * s - 1)) * ∑ h ∈ B, (r h : ℝ) * ‖T h‖ ^ (2 * s) := hmul
      _ ≤ (P : ℝ) ^ (2 * s * (2 * s - 1)) * ((Goldbach.VMVT.vmvtJ s k P : ℝ) * ∑ h ∈ B, ‖T h‖ ^ (2 * s)) :=
          mul_le_mul_of_nonneg_left hJ (pow_nonneg hP_pos.le _)
      _ = (P : ℝ) ^ (2 * s * (2 * s - 1)) * (Goldbach.VMVT.vmvtJ s k P : ℝ) * ∑ h ∈ B, ‖T h‖ ^ (2 * s) := by
          ring
  -- Step 3: Expand `∑_{h ∈ B} ‖T(h)‖^(2*s)` into a product of 1D geometric sums
  have hstep3 : ∑ h ∈ B, ‖T h‖ ^ (2 * s) ≤
      (Goldbach.VMVT.vmvtJ s k P : ℝ) *
        ∏ j : Fin k, ∑ m ∈ Finset.Icc (-(H j : ℤ)) (H j : ℤ), geomBound (H j) (α j * (m : ℝ)) := by
    have hexpT : ((∑ h ∈ B, ‖T h‖ ^ (2 * s) : ℝ) : ℂ) =
        ∑ m ∈ B, (r m : ℂ) * ∏ j : Fin k,
          ∑ hj ∈ Finset.Icc (-(H j : ℤ)) (H j : ℤ), eExp (α j * (m j : ℝ) * (hj : ℝ)) := by
      rw [Complex.ofReal_sum]
      have hTh : ∀ h : Fin k → ℤ, ((‖T h‖ ^ (2 * s) : ℝ) : ℂ) =
          ∑ uv ∈ box ×ˢ box, ∏ j : Fin k,
            eExp (α j * ((Goldbach.VMVT.powerSums k uv.1 j - Goldbach.VMVT.powerSums k uv.2 j : ℤ) : ℝ) *
              (h j : ℝ)) := by
        intro h
        have hnorm2 : ((‖T h‖ ^ (2 * s) : ℝ) : ℂ) = (T h) ^ s * (starRingEnd ℂ (T h)) ^ s := by
          rw [pow_mul, ← mul_pow, Complex.ofReal_pow, Complex.mul_conj']
          push_cast; rfl
        rw [hnorm2]
        have hpow_s : (T h) ^ s = ∑ u ∈ box,
            eExp (∑ j : Fin k, α j * (h j : ℝ) * ((Goldbach.VMVT.powerSums k u j : ℤ) : ℝ)) := by
          simp only [T, box, Goldbach.VMVT.boxTuples]
          nth_rw 1 [← Fintype.card_fin s]
          rw [← Finset.card_univ, ← Finset.prod_const, prod_sum_piFinset]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hprod_e : ∀ (I : Finset (Fin s)) (g : Fin s → ℝ),
              ∏ i ∈ I, eExp (g i) = eExp (∑ i ∈ I, g i) := by
            intro I g
            induction I using Finset.cons_induction with
            | empty => simp [eExp_zero]
            | cons a I ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, eExp_add]
          rw [hprod_e, Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Goldbach.VMVT.powerSums, Int.cast_sum, Int.cast_pow, Finset.mul_sum]
        have hconj_s : (starRingEnd ℂ (T h)) ^ s = ∑ v ∈ box,
            eExp (-(∑ j : Fin k, α j * (h j : ℝ) * ((Goldbach.VMVT.powerSums k v j : ℤ) : ℝ))) := by
          rw [← map_pow, hpow_s, map_sum]
          refine Finset.sum_congr rfl fun v _ => (eExp_neg _).symm
        rw [hpow_s, hconj_s, Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_congr rfl fun uv _ => ?_
        have hprod_e : ∀ (I : Finset (Fin k)) (g : Fin k → ℝ),
            ∏ j ∈ I, eExp (g j) = eExp (∑ j ∈ I, g j) := by
          intro I g
          induction I using Finset.cons_induction with
          | empty => simp [eExp_zero]
          | cons a I ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, eExp_add]
        rw [hprod_e, ← eExp_add]; congr 1
        rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by push_cast; ring
      simp_rw [hTh]
      rw [Finset.sum_comm]
      have hfactor : ∀ uv ∈ box ×ˢ box,
          ∑ h ∈ B, ∏ j : Fin k,
            eExp (α j * ((Goldbach.VMVT.powerSums k uv.1 j - Goldbach.VMVT.powerSums k uv.2 j : ℤ) : ℝ) *
              (h j : ℝ)) =
          ∏ j : Fin k, ∑ hj ∈ Finset.Icc (-(H j : ℤ)) (H j : ℤ),
            eExp (α j * ((Goldbach.VMVT.powerSums k uv.1 j - Goldbach.VMVT.powerSums k uv.2 j : ℤ) : ℝ) *
              (hj : ℝ)) := by
        intro uv _
        exact (prod_sum_piFinset (fun j : Fin k => Finset.Icc (-(H j : ℤ)) (H j : ℤ))
          (fun j hj => eExp (α j * ((Goldbach.VMVT.powerSums k uv.1 j - Goldbach.VMVT.powerSums k uv.2 j : ℤ) : ℝ) *
            (hj : ℝ)))).symm
      rw [Finset.sum_congr rfl hfactor]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun uv =>
          fun j => Goldbach.VMVT.powerSums k uv.1 j - Goldbach.VMVT.powerSums k uv.2 j)
        (fun uv huv => hdiff_mem uv.1 (Finset.mem_product.mp huv).1 uv.2 (Finset.mem_product.mp huv).2)]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hconst : ∑ uv ∈ (box ×ˢ box).filter (fun uv =>
            (fun j => Goldbach.VMVT.powerSums k uv.1 j - Goldbach.VMVT.powerSums k uv.2 j) = m),
            ∏ j : Fin k, ∑ hj ∈ Finset.Icc (-(H j : ℤ)) (H j : ℤ),
              eExp (α j * ((Goldbach.VMVT.powerSums k uv.1 j - Goldbach.VMVT.powerSums k uv.2 j : ℤ) : ℝ) *
                (hj : ℝ)) =
          ∑ _uv ∈ (box ×ˢ box).filter (fun uv =>
            (fun j => Goldbach.VMVT.powerSums k uv.1 j - Goldbach.VMVT.powerSums k uv.2 j) = m),
            ∏ j : Fin k, ∑ hj ∈ Finset.Icc (-(H j : ℤ)) (H j : ℤ),
              eExp (α j * (m j : ℝ) * (hj : ℝ)) := by
        refine Finset.sum_congr rfl fun uv huv => ?_
        have heq := (Finset.mem_filter.mp huv).2
        refine Finset.prod_congr rfl fun j _ => Finset.sum_congr rfl fun hj _ => ?_
        rw [← heq]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
      congr 1; rw [Nat.cast_inj]; dsimp only [r]; congr 1; ext uv
      rw [Finset.mem_filter, Finset.mem_filter, funext_iff]
    have hnn : 0 ≤ ∑ h ∈ B, ‖T h‖ ^ (2 * s) := Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _
    calc ∑ h ∈ B, ‖T h‖ ^ (2 * s)
        = ‖((∑ h ∈ B, ‖T h‖ ^ (2 * s) : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = ‖∑ m ∈ B, (r m : ℂ) * ∏ j : Fin k,
            ∑ hj ∈ Finset.Icc (-(H j : ℤ)) (H j : ℤ), eExp (α j * (m j : ℝ) * (hj : ℝ))‖ := by
          rw [hexpT]
      _ ≤ ∑ m ∈ B, ‖(r m : ℂ) * ∏ j : Fin k,
            ∑ hj ∈ Finset.Icc (-(H j : ℤ)) (H j : ℤ), eExp (α j * (m j : ℝ) * (hj : ℝ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m ∈ B, (Goldbach.VMVT.vmvtJ s k P : ℝ) * ∏ j : Fin k, geomBound (H j) (α j * (m j : ℝ)) := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [norm_mul, Complex.norm_natCast, norm_prod]
          refine mul_le_mul (hr_le m) ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
          exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => norm_sum_Icc_eExp_le (H j) (α j * (m j : ℝ))
      _ = (Goldbach.VMVT.vmvtJ s k P : ℝ) *
            ∑ m ∈ B, ∏ j : Fin k, geomBound (H j) (α j * (m j : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ = (Goldbach.VMVT.vmvtJ s k P : ℝ) *
            ∏ j : Fin k, ∑ m ∈ Finset.Icc (-(H j : ℤ)) (H j : ℤ), geomBound (H j) (α j * (m : ℝ)) := by
          congr 1
          exact (prod_sum_piFinset (fun j : Fin k => Finset.Icc (-(H j : ℤ)) (H j : ℤ))
            (fun j m => geomBound (H j) (α j * (m : ℝ)))).symm
  -- Combine Steps 1, 2, 3
  have hexp_eq : (2 * s - 1) * (2 * s) + 2 * s * (2 * s - 1) = 8 * s ^ 2 - 4 * s := by
    have : 1 ≤ 2 * s := by omega
    zify [this, show 4 * s ≤ 8 * s ^ 2 by nlinarith]
    ring
  calc ‖bilinearExpSum k P α‖ ^ (4 * s ^ 2)
      = (‖bilinearExpSum k P α‖ ^ (2 * s)) ^ (2 * s) := by
        rw [← pow_mul, show 2 * s * (2 * s) = 4 * s ^ 2 by ring]
    _ ≤ ((P : ℝ) ^ (2 * s - 1) * ∑ h ∈ B, (r h : ℝ) * ‖T h‖) ^ (2 * s) :=
        pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hstep1 _
    _ = (P : ℝ) ^ ((2 * s - 1) * (2 * s)) * (∑ h ∈ B, (r h : ℝ) * ‖T h‖) ^ (2 * s) := by
        rw [mul_pow, ← pow_mul]
    _ ≤ (P : ℝ) ^ ((2 * s - 1) * (2 * s)) *
        ((P : ℝ) ^ (2 * s * (2 * s - 1)) * (Goldbach.VMVT.vmvtJ s k P : ℝ) *
          ∑ h ∈ B, ‖T h‖ ^ (2 * s)) :=
        mul_le_mul_of_nonneg_left hstep2 (pow_nonneg hP_pos.le _)
    _ = (P : ℝ) ^ (8 * s ^ 2 - 4 * s) * (Goldbach.VMVT.vmvtJ s k P : ℝ) *
        ∑ h ∈ B, ‖T h‖ ^ (2 * s) := by
        rw [← mul_assoc, ← mul_assoc, ← pow_add, hexp_eq]
    _ ≤ (P : ℝ) ^ (8 * s ^ 2 - 4 * s) * (Goldbach.VMVT.vmvtJ s k P : ℝ) *
        ((Goldbach.VMVT.vmvtJ s k P : ℝ) *
          ∏ j : Fin k, ∑ m ∈ Finset.Icc (-(H j : ℤ)) (H j : ℤ), geomBound (H j) (α j * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hstep3 (by positivity)
    _ = (P : ℝ) ^ (8 * s ^ 2 - 4 * s) * ((Goldbach.VMVT.vmvtJ s k P : ℝ) ^ 2) *
        ∏ j : Fin k, ∑ m ∈ Finset.Icc (-(H j : ℤ)) (H j : ℤ), geomBound (H j) (α j * (m : ℝ)) := by
        ring

/-! ### Section 3: Vinogradov's dyadic exponential sum bound -/

/-- Taylor remainder for `log (1 + u)` on `[0, 1/2]`:
`|log (1 + u) - ∑_{j=0}^{k-1} (-1)^j / (j+1) * u^(j+1)| ≤ u^(k+1) / (k+1)`. -/
private lemma log_one_add_taylor_remainder (k : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    |Real.log (1 + u) - ∑ j : Fin k, (-1 : ℝ) ^ (j : ℕ) / ((j : ℕ) + 1 : ℝ) * u ^ ((j : ℕ) + 1)| ≤
      u ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  set f : ℝ → ℝ := fun x =>
    Real.log (1 + x) - ∑ j : Fin k, (-1 : ℝ) ^ (j : ℕ) / ((j : ℕ) + 1 : ℝ) * x ^ ((j : ℕ) + 1)
  have hf_deriv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt f ((-1 : ℝ) ^ k * x ^ k / (1 + x)) x := by
    intro x hx
    have hx1 : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
    have hlog : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + x)) x := by
      have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
      simpa [one_div] using h1.log hx1
    have hsum : HasDerivAt (fun t => ∑ j : Fin k, (-1 : ℝ) ^ (j : ℕ) / ((j : ℕ) + 1 : ℝ) * t ^ ((j : ℕ) + 1))
        (∑ j : Fin k, (-1 : ℝ) ^ (j : ℕ) * x ^ (j : ℕ)) x := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hp : HasDerivAt (fun t : ℝ => t ^ ((j : ℕ) + 1)) ((((j : ℕ) + 1 : ℕ) : ℝ) * x ^ (j : ℕ)) x := by
        simpa using hasDerivAt_pow ((j : ℕ) + 1) x
      have hcm := hp.const_mul ((-1 : ℝ) ^ (j : ℕ) / ((j : ℕ) + 1 : ℝ))
      have heq : (-1 : ℝ) ^ (j : ℕ) / ((j : ℕ) + 1 : ℝ) * ((((j : ℕ) + 1 : ℕ) : ℝ) * x ^ (j : ℕ)) =
          (-1 : ℝ) ^ (j : ℕ) * x ^ (j : ℕ) := by
        have hne : ((j : ℕ) + 1 : ℝ) ≠ 0 := by positivity
        push_cast; rw [← mul_assoc, div_mul_cancel₀ _ hne]
      rw [heq] at hcm; exact hcm
    have hgeom : 1 / (1 + x) - ∑ j : Fin k, (-1 : ℝ) ^ (j : ℕ) * x ^ (j : ℕ) =
        (-1 : ℝ) ^ k * x ^ k / (1 + x) := by
      have hfin : ∑ j : Fin k, (-1 : ℝ) ^ (j : ℕ) * x ^ (j : ℕ) =
          ∑ j ∈ Finset.range k, (-x) ^ j := by
        rw [Fin.sum_univ_eq_sum_range (fun j => (-1 : ℝ) ^ j * x ^ j)]
        refine Finset.sum_congr rfl fun j _ => by rw [← mul_pow]; ring_nf
      rw [hfin]
      have hgs := geom_sum_mul (-x) k
      have h1x : (-x) - 1 = -(1 + x) := by ring
      rw [h1x] at hgs
      have hsum_val : (∑ j ∈ Finset.range k, (-x) ^ j) * (1 + x) = 1 - (-x) ^ k := by linarith
      rw [eq_div_iff hx1, sub_mul, div_mul_cancel₀ _ hx1, hsum_val]
      have hneg : (-x) ^ k = (-1 : ℝ) ^ k * x ^ k := by rw [← mul_pow]; ring_nf
      rw [hneg]; ring
    have hsub := hlog.sub hsum
    rw [hgeom] at hsub
    exact hsub
  have hf0 : f 0 = 0 := by
    simp only [f, add_zero, Real.log_one, zero_pow (Nat.succ_ne_zero _), mul_zero,
      Finset.sum_const_zero, sub_zero]
  set g_hi : ℝ → ℝ := fun x => x ^ (k + 1) / ((k + 1 : ℕ) : ℝ) - f x
  set g_lo : ℝ → ℝ := fun x => x ^ (k + 1) / ((k + 1 : ℕ) : ℝ) + f x
  have hpow_d : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (x ^ k) x := by
    intro x
    have hp : HasDerivAt (fun t : ℝ => t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x := by
      simpa using hasDerivAt_pow (k + 1) x
    have hdiv := hp.div_const ((k + 1 : ℕ) : ℝ)
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel_left₀ _ hne] at hdiv
    exact hdiv
  have hhi_mono : MonotoneOn g_hi (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact fun x hx => ((hpow_d x).sub (hf_deriv x hx)).continuousAt.continuousWithinAt
    · exact fun x hx => ((hpow_d x).sub (hf_deriv x (interior_subset hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxI : x ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset hx
      have hd : deriv g_hi x = x ^ k - (-1 : ℝ) ^ k * x ^ k / (1 + x) :=
        ((hpow_d x).sub (hf_deriv x hxI)).deriv
      rw [hd]
      have hx_nn : 0 ≤ x ^ k := pow_nonneg hxI.1 k
      have h1x : 1 ≤ 1 + x := by linarith [hxI.1]
      have hle : |(-1 : ℝ) ^ k * x ^ k / (1 + x)| ≤ x ^ k := by
        rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg hx_nn, abs_of_nonneg (by linarith)]
        exact div_le_self hx_nn h1x
      linarith [(abs_le.mp hle).2]
  have hlo_mono : MonotoneOn g_lo (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact fun x hx => ((hpow_d x).add (hf_deriv x hx)).continuousAt.continuousWithinAt
    · exact fun x hx => ((hpow_d x).add (hf_deriv x (interior_subset hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxI : x ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset hx
      have hd : deriv g_lo x = x ^ k + (-1 : ℝ) ^ k * x ^ k / (1 + x) :=
        ((hpow_d x).add (hf_deriv x hxI)).deriv
      rw [hd]
      have hx_nn : 0 ≤ x ^ k := pow_nonneg hxI.1 k
      have h1x : 1 ≤ 1 + x := by linarith [hxI.1]
      have hle : |(-1 : ℝ) ^ k * x ^ k / (1 + x)| ≤ x ^ k := by
        rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg hx_nn, abs_of_nonneg (by linarith)]
        exact div_le_self hx_nn h1x
      linarith [(abs_le.mp hle).1]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have hu_mem : u ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hu0, hu1⟩
  have h1 : 0 ≤ g_hi u := by
    have := hhi_mono h0_mem hu_mem hu0
    simp only [g_hi, zero_pow (Nat.succ_ne_zero _), zero_div, hf0, sub_zero] at this
    exact this
  have h2 : 0 ≤ g_lo u := by
    have := hlo_mono h0_mem hu_mem hu0
    simp only [g_lo, zero_pow (Nat.succ_ne_zero _), zero_div, hf0, add_zero] at this
    exact this
  exact abs_le.mpr ⟨by dsimp [g_lo] at h2; linarith, by dsimp [g_hi] at h1; linarith⟩

/-- Exponential approximation `‖exp(i a) - exp(i b)‖ ≤ |a - b|` for real `a, b`. -/
private lemma norm_exp_I_sub_exp_I_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have h1 : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set δ : ℝ := a - b
  have h2 : Complex.exp ((δ : ℂ) * Complex.I) - 1 =
      Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) - Complex.exp (((-(δ / 2) : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · have : (((δ / 2 : ℝ) : ℂ) * Complex.I + ((-(δ / 2) : ℝ) : ℂ) * Complex.I) = 0 := by push_cast; ring
      rw [this, Complex.exp_zero]
  rw [h2, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h3 : Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((-(δ / 2) : ℝ) : ℂ) * Complex.I) =
      2 * Complex.I * (Real.sin (δ / 2) : ℂ) := by
    rw [Complex.exp_mul_I, show (((-(δ / 2) : ℝ) : ℂ)) = -((δ / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    simp only [Complex.ofReal_sin]; ring
  rw [h3, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  calc 2 * |Real.sin (δ / 2)| ≤ 2 * |δ / 2| := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs) (by norm_num)
    _ = |δ| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

set_option maxHeartbeats 2400000 in
/-- Uniform bilinear bound for the zeta phase `α_j = (-1)^(j+1) * t / (2π (j+1) n^(j+1))`
when `(log M)^3 / (log t)^2 ≥ 10^6`, `3 ≤ t`, `M ≤ t`, and `n ∈ (M, 2M]`. -/
private lemma bilinear_zeta_phase_bound {M n : ℕ} {t : ℝ}
    (ht : 3 ≤ t) (hM : 1 ≤ M) (hMt : (M : ℝ) ≤ t)
    (hregime : (10 ^ 6 : ℝ) ≤ (Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)
    (hn1 : M < n) (hn2 : n ≤ 2 * M) :
    let r : ℕ := max 2 ⌈Real.log t / Real.log (M : ℝ)⌉₊
    let k : ℕ := 6 * r
    let P : ℕ := ⌊(M : ℝ) ^ ((2 : ℝ) / 5)⌋₊
    let α : Fin k → ℝ := fun j =>
      (-1 : ℝ) ^ ((j : ℕ) + 1) * t / (2 * Real.pi * ((j : ℕ) + 1 : ℝ) * (n : ℝ) ^ ((j : ℕ) + 1))
    ‖bilinearExpSum k P α‖ ≤
      Real.exp 20 * (P : ℝ) ^ 2 *
        Real.exp (-(1 : ℝ) / 10 ^ 9 * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)) := by
  intro r k P α
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hlogM_pos : 0 < Real.log (M : ℝ) := by
    by_contra hle; push Not at hle
    have h1 : (Real.log (M : ℝ)) ^ 3 ≤ 0 := by
      have hsq : 0 ≤ (Real.log (M : ℝ)) ^ 2 := sq_nonneg _
      nlinarith
    have h2 : (Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg _)
    linarith
  have hlogM_le_logt : Real.log (M : ℝ) ≤ Real.log t :=
    Real.log_le_log (by positivity) hMt
  -- Basic parameter bounds
  have hr_ge2 : 2 ≤ r := le_max_left _ _
  have hr_ge_ratio : Real.log t / Real.log (M : ℝ) ≤ (r : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
  have hr_le_ratio : (r : ℝ) ≤ 2 * (Real.log t / Real.log (M : ℝ)) := by
    have hratio_ge1 : (1 : ℝ) ≤ Real.log t / Real.log (M : ℝ) :=
      (one_le_div hlogM_pos).mpr hlogM_le_logt
    have hceil_le : (⌈Real.log t / Real.log (M : ℝ)⌉₊ : ℝ) ≤ Real.log t / Real.log (M : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have : (r : ℝ) = max (2 : ℝ) (⌈Real.log t / Real.log (M : ℝ)⌉₊ : ℝ) := by
      simp [r, Nat.cast_max]
    rw [this]; exact max_le (by linarith) (by linarith)
  have hlogM_ge_r2 : (2 * 10 ^ 5 : ℝ) * (r : ℝ) ^ 2 ≤ Real.log (M : ℝ) := by
    have h1 : (10 ^ 6 : ℝ) * (Real.log t / Real.log (M : ℝ)) ^ 2 ≤ Real.log (M : ℝ) := by
      rw [div_pow]
      have h2 : (10 ^ 6 : ℝ) * (Real.log t) ^ 2 ≤ (Real.log (M : ℝ)) ^ 3 :=
        (le_div_iff₀ (sq_pos_of_pos hlogt_pos)).mp hregime
      rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hlogM_pos)]
      nlinarith
    have h2 : (r : ℝ) ^ 2 ≤ 4 * (Real.log t / Real.log (M : ℝ)) ^ 2 := by nlinarith
    nlinarith
  have hlogM_ge : (8 * 10 ^ 5 : ℝ) ≤ Real.log (M : ℝ) := by
    have hr2 : (4 : ℝ) ≤ (r : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge2
      nlinarith
    nlinarith
  have hM_ge_exp : Real.exp (8 * 10 ^ 5) ≤ (M : ℝ) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (M : ℝ))]
    exact Real.exp_le_exp.mpr hlogM_ge
  -- `M^(r-1) ≤ t ≤ M^r` (with `M^1 ≤ t` if `r = 2` and `t < M` impossible since `M ≤ t`)
  have ht_le_Mr : t ≤ (M : ℝ) ^ r := by
    rw [← Real.exp_log (by linarith : 0 < t), ← Real.rpow_natCast,
      Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.mpr
    have := (div_le_iff₀ hlogM_pos).mp hr_ge_ratio
    linarith
  have hMr1_le_t : (M : ℝ) ^ (r - 1) ≤ t := by
    rcases le_or_gt (⌈Real.log t / Real.log (M : ℝ)⌉₊) 2 with hce | hce
    · have hr2 : r = 2 := by omega
      rw [hr2]; simp [hMt]
    · have hr_eq : r = ⌈Real.log t / Real.log (M : ℝ)⌉₊ := max_eq_right hce.le
      have hlt : ((r - 1 : ℕ) : ℝ) < Real.log t / Real.log (M : ℝ) := by
        rw [hr_eq]
        by_contra hge; push Not at hge
        have h1 : ⌈Real.log t / Real.log (M : ℝ)⌉₊ ≤ ⌈Real.log t / Real.log (M : ℝ)⌉₊ - 1 :=
          Nat.ceil_le.mpr hge
        omega
      rw [← Real.exp_log (by linarith : 0 < t), ← Real.rpow_natCast,
        Real.rpow_def_of_pos (by positivity)]
      apply Real.exp_le_exp.mpr
      have := (lt_div_iff₀ hlogM_pos).mp hlt
      linarith
  -- Bounds on `P = ⌊M^(2/5)⌋`
  have hM25_ge : (100 : ℝ) ≤ (M : ℝ) ^ ((2 : ℝ) / 5) := by
    rw [Real.rpow_def_of_pos (by positivity)]
    have h1 : Real.log 100 ≤ Real.log (M : ℝ) * (2 / 5) := by
      have : Real.log 100 ≤ 100 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      linarith
    calc (100 : ℝ) = Real.exp (Real.log 100) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log (M : ℝ) * (2 / 5)) := Real.exp_le_exp.mpr h1
  have hP_ge1 : 1 ≤ P := Nat.le_floor (by push_cast; linarith)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hP_le : (P : ℝ) ≤ (M : ℝ) ^ ((2 : ℝ) / 5) := Nat.floor_le (by positivity)
  have hP_ge_half : (1 / 2 : ℝ) * (M : ℝ) ^ ((2 : ℝ) / 5) ≤ (P : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((M : ℝ) ^ ((2 : ℝ) / 5))
    linarith
  -- VMVT parameters: `ℓ = 8 * k`, `s = k^2 + k * ℓ = 9 * k^2`
  set ℓ : ℕ := 8 * k
  set s : ℕ := k ^ 2 + k * ℓ
  have hs_eq : s = 9 * k ^ 2 := by dsimp [s, ℓ]; ring
  have hk_ge2 : 2 ≤ k := by dsimp [k]; omega
  have hs_ge1 : 1 ≤ s := by rw [hs_eq]; nlinarith
  -- Apply `vinogradov_bilinear_bound` and `vmvt_karatsuba`
  have hbilin := vinogradov_bilinear_bound hs_ge1 hP_ge1 α
  have hvmvt := Goldbach.VMVT.vmvt_karatsuba k ℓ hk_ge2 le_rfl P hP_ge1
  set H : Fin k → ℕ := fun j => s * P ^ ((j : ℕ) + 1)
  set K_r : ℝ := (k : ℝ) * ((k : ℝ) + 1) / 2
  set δ : ℝ := Goldbach.VMVT.vmvtDelta k ℓ
  -- Bound `2 * δ ≤ (1 / 20) * r^2`
  have hδ_le : 2 * δ ≤ (1 / 20 : ℝ) * (r : ℝ) ^ 2 := by
    have h1 : (1 - 1 / (k : ℝ)) ≤ Real.exp (-(1 / (k : ℝ))) := by
      have := Real.add_one_le_exp (-(1 / (k : ℝ)))
      linarith
    have h1_nn : 0 ≤ 1 - 1 / (k : ℝ) := by
      have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ k)) (by positivity)
      linarith
    have hpow_le : (1 - 1 / (k : ℝ)) ^ ℓ ≤ Real.exp (-8) := by
      calc (1 - 1 / (k : ℝ)) ^ ℓ
          ≤ (Real.exp (-(1 / (k : ℝ)))) ^ ℓ := pow_le_pow_left₀ h1_nn h1 ℓ
        _ = Real.exp ((ℓ : ℝ) * (-(1 / (k : ℝ)))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-8) := by
            congr 1; dsimp [ℓ]; push_cast
            have hk0 : (k : ℝ) ≠ 0 := by positivity
            field_simp [hk0]
    have hexp8 : Real.exp (-8) ≤ 1 / 1000 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 8) (by norm_num)]
      have h2 : (1 + (1 : ℝ) / 4) ^ 32 ≤ Real.exp 8 := by
        calc (1 + (1 : ℝ) / 4) ^ 32 ≤ (Real.exp (1 / 4)) ^ 32 :=
              pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp ((1 : ℝ) / 4)]) 32
          _ = Real.exp (32 * (1 / 4)) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp 8 := by norm_num
      have h3 : (1000 : ℝ) ≤ (1 + (1 : ℝ) / 4) ^ 32 := by norm_num
      linarith
    have hK_le : K_r ≤ 21 * (r : ℝ) ^ 2 := by
      have hk_r : (k : ℝ) = 6 * (r : ℝ) := by dsimp [k]; push_cast; ring
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge2
      dsimp [K_r]; rw [hk_r]; nlinarith
    have hK_nn : 0 ≤ K_r := by dsimp [K_r]; positivity
    have hδ_def : δ = K_r * (1 - 1 / (k : ℝ)) ^ ℓ := rfl
    rw [hδ_def]
    calc 2 * (K_r * (1 - 1 / (k : ℝ)) ^ ℓ)
        ≤ 2 * (K_r * (1 / 1000)) := by gcongr; exact hpow_le.trans hexp8
      _ ≤ 2 * (21 * (r : ℝ) ^ 2 * (1 / 1000)) := by gcongr
      _ ≤ (1 / 20 : ℝ) * (r : ℝ) ^ 2 := by nlinarith
  -- Bound the product over `j : Fin k` by splitting into good indices `G = {j | (3r+1)/2 ≤ j+1 ≤ 2r}`
  let G : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => (3 * r + 1) / 2 ≤ (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ 2 * r)
  have hG_card : r ≤ 2 * G.card := by
    let f : ℕ → Fin k := fun m => if hm : m < k then ⟨m, hm⟩ else ⟨0, by dsimp [k]; omega⟩
    have hinj : (Finset.Icc ((3 * r + 1) / 2 - 1) (2 * r - 1)).card ≤ G.card := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm
        have hmk : m < k := by dsimp [k]; omega
        simp only [Finset.mem_coe, G, Finset.mem_filter, Finset.mem_univ, true_and, f, dif_pos hmk]
        omega
      · intro m1 hm1 m2 hm2 heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm1 hm2
        have h1 : m1 < k := by dsimp [k]; omega
        have h2 : m2 < k := by dsimp [k]; omega
        simp only [f, dif_pos h1, dif_pos h2, Fin.mk.injEq] at heq
        exact heq
    have hIcc_card : r ≤ 2 * (Finset.Icc ((3 * r + 1) / 2 - 1) (2 * r - 1)).card := by
      rw [Nat.card_Icc]; omega
    omega
  -- Trivial bound for ALL `j : Fin k`: `∑_{|m| ≤ H_j} geomBound (H_j) (α_j m) ≤ 9 * (H_j)^2`
  have htriv_j : ∀ j : Fin k,
      ∑ m ∈ Finset.Icc (-(H j : ℤ)) (H j : ℤ), geomBound (H j) (α j * (m : ℝ)) ≤
        9 * (H j : ℝ) ^ 2 := by
    intro j
    have hHj1 : (1 : ℝ) ≤ (H j : ℝ) := by
      have : 1 ≤ H j := Nat.mul_pos hs_ge1 (pow_pos hP_ge1 _)
      exact_mod_cast this
    calc ∑ m ∈ Finset.Icc (-(H j : ℤ)) (H j : ℤ), geomBound (H j) (α j * (m : ℝ))
        ≤ ∑ _m ∈ Finset.Icc (-(H j : ℤ)) (H j : ℤ), (2 * (H j : ℝ) + 1) :=
          Finset.sum_le_sum fun m _ => geomBound_le_triv _ _
      _ = (2 * (H j : ℝ) + 1) ^ 2 := by
          have hc : (Finset.Icc (-(H j : ℤ)) (H j : ℤ)).card = 2 * H j + 1 := by
            rw [Int.card_Icc]; omega
          rw [Finset.sum_const, hc, nsmul_eq_mul]; push_cast; ring
      _ ≤ 9 * (H j : ℝ) ^ 2 := by nlinarith
  -- Helper: `Real.log x ≤ x / 100` for `x ≥ 10^4`
  have hlog_div100 : ∀ x : ℝ, 10 ^ 4 ≤ x → Real.log x ≤ x / 100 := by
    intro x hx
    have h1 : Real.log (x / 1000) ≤ x / 1000 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have h2 : Real.log x = Real.log (x / 1000) + Real.log 1000 := by
      rw [← Real.log_mul (by linarith) (by norm_num)]; congr 1; ring
    have h3 : Real.log 1000 ≤ 10 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      calc (1000 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
        _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 10
        _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  -- Good bound for `j ∈ G`: saves a factor of `(M : ℝ) ^ (-(r : ℝ) / 16)` relative to `(H j)^2`!
  have hgood_j : ∀ j ∈ G,
      ∑ m ∈ Finset.Icc (-(H j : ℤ)) (H j : ℤ), geomBound (H j) (α j * (m : ℝ)) ≤
        (H j : ℝ) ^ 2 * (M : ℝ) ^ (-(r : ℝ) / 16) := by
    intro j hj
    obtain ⟨hj_lo, hj_hi⟩ := (Finset.mem_filter.mp hj).2
    set d : ℕ := (j : ℕ) + 1
    have hd_ge_r : r < d := by omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hα_abs : |α j| = t / (2 * Real.pi * (d : ℝ) * (n : ℝ) ^ d) := by
      simp only [α]
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by linarith : 0 < t), abs_of_pos (by positivity)]
      simp only [d, Nat.cast_add, Nat.cast_one]
    have hα_pos : 0 < |α j| := by rw [hα_abs]; positivity
    have hα_le_Mr : |α j| ≤ (M : ℝ) ^ (-((d - r : ℕ) : ℝ)) := by
      rw [hα_abs]
      have hnM : (M : ℝ) ^ d ≤ (n : ℝ) ^ d := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn1.le) d
      have hden : (M : ℝ) ^ d ≤ 2 * Real.pi * (d : ℝ) * (n : ℝ) ^ d := by
        have h1 : (1 : ℝ) ≤ 2 * Real.pi * (d : ℝ) := by
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
          nlinarith [Real.two_le_pi]
        nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (M : ℝ)) d]
      calc t / (2 * Real.pi * (d : ℝ) * (n : ℝ) ^ d)
          ≤ (M : ℝ) ^ r / (M : ℝ) ^ d := div_le_div₀ (by positivity) ht_le_Mr (by positivity) hden
        _ = (M : ℝ) ^ (-((d - r : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub (by positivity)]
            congr 1; rw [Nat.cast_sub hd_ge_r.le]; ring
    have hα_le_half : |α j| ≤ 1 / 2 := by
      calc |α j| ≤ (M : ℝ) ^ (-((d - r : ℕ) : ℝ)) := hα_le_Mr
        _ ≤ (M : ℝ) ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM) (by
              have : (1 : ℝ) ≤ ((d - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - r)
              linarith)
        _ = 1 / (M : ℝ) := by rw [Real.rpow_neg_one, one_div]
        _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by
            have : (2 : ℝ) ≤ Real.exp (8 * 10 ^ 5) := by
              have := Real.add_one_le_exp (8 * 10 ^ 5 : ℝ); linarith
            linarith)
    have hH_ge1 : 1 ≤ H j := Nat.mul_pos hs_ge1 (pow_pos hP_ge1 _)
    have hsg := sum_geomBound_le hH_ge1 hα_pos hα_le_half
    have hα_ge : (M : ℝ) ^ (r - 1) / (2 * Real.pi * (d : ℝ) * (2 * (M : ℝ)) ^ d) ≤ |α j| := by
      rw [hα_abs]
      refine div_le_div₀ (by positivity) hMr1_le_t (by positivity) ?_
      have hn_le : (n : ℝ) ^ d ≤ (2 * (M : ℝ)) ^ d :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn2) d
      gcongr
    -- Bound `1 + log(1/|α j|) ≤ 4 * r * log M`
    have hlog_inv_α : 1 + Real.log (1 / |α j|) ≤ 4 * (r : ℝ) * Real.log (M : ℝ) := by
      have h1_div : 1 / |α j| ≤ 2 * Real.pi * (d : ℝ) * (2 : ℝ) ^ d * (M : ℝ) ^ d := by
        rw [div_le_iff₀ hα_pos]
        have hMr1 : (1 : ℝ) ≤ (M : ℝ) ^ (r - 1) := one_le_pow₀ (by exact_mod_cast hM)
        have h1 : (2 * Real.pi * (d : ℝ) * (2 * (M : ℝ)) ^ d) ≠ 0 := by positivity
        calc (1 : ℝ) ≤ (M : ℝ) ^ (r - 1) := hMr1
          _ = (2 * Real.pi * (d : ℝ) * (2 * (M : ℝ)) ^ d) *
              ((M : ℝ) ^ (r - 1) / (2 * Real.pi * (d : ℝ) * (2 * (M : ℝ)) ^ d)) := by
              field_simp [h1]
          _ ≤ (2 * Real.pi * (d : ℝ) * (2 * (M : ℝ)) ^ d) * |α j| :=
              mul_le_mul_of_nonneg_left hα_ge (by positivity)
          _ = (2 * Real.pi * (d : ℝ) * (2 : ℝ) ^ d * (M : ℝ) ^ d) * |α j| := by
              rw [mul_pow]; ring
      have hlog_le : Real.log (1 / |α j|) ≤ Real.log (2 * Real.pi * (d : ℝ) * (2 : ℝ) ^ d) + (d : ℝ) * Real.log (M : ℝ) := by
        calc Real.log (1 / |α j|)
            ≤ Real.log (2 * Real.pi * (d : ℝ) * (2 : ℝ) ^ d * (M : ℝ) ^ d) := Real.log_le_log (by positivity) h1_div
          _ = Real.log (2 * Real.pi * (d : ℝ) * (2 : ℝ) ^ d) + Real.log ((M : ℝ) ^ d) :=
              Real.log_mul (by positivity) (by positivity)
          _ = Real.log (2 * Real.pi * (d : ℝ) * (2 : ℝ) ^ d) + (d : ℝ) * Real.log (M : ℝ) := by rw [Real.log_pow]
      have hlog_pre : Real.log (2 * Real.pi * (d : ℝ) * (2 : ℝ) ^ d) ≤ 10 * (r : ℝ) := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        have hd_le : (d : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hj_hi
        have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
        have h2d : (2 : ℝ) ^ d ≤ Real.exp (d : ℝ) := by
          calc (2 : ℝ) ^ d ≤ (Real.exp 1) ^ d := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) d
            _ = Real.exp (d : ℝ) := by rw [← Real.exp_nat_mul]; simp
        have h8d : 2 * Real.pi * (d : ℝ) ≤ Real.exp (4 * (r : ℝ)) := by
          have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge2
          calc 2 * Real.pi * (d : ℝ) ≤ 16 * (r : ℝ) := by nlinarith
            _ ≤ (1 + (r : ℝ)) ^ 4 := by nlinarith
            _ ≤ (Real.exp (r : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (r : ℝ)]) 4
            _ = Real.exp (4 * (r : ℝ)) := by rw [← Real.exp_nat_mul]; push_cast; rfl
        calc 2 * Real.pi * (d : ℝ) * (2 : ℝ) ^ d
            ≤ Real.exp (4 * (r : ℝ)) * Real.exp (d : ℝ) := mul_le_mul h8d h2d (by positivity) (by positivity)
          _ = Real.exp (4 * (r : ℝ) + (d : ℝ)) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (10 * (r : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      have hd_le : (d : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hj_hi
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge2
      nlinarith
    -- Now bound each of the 3 terms in `hsg` by `(1 / 600) * (H j)^2 * M^(-r/16)`
    have hH_ge_P : (1 / 2 : ℝ) ^ d * (M : ℝ) ^ ((2 : ℝ) / 5 * (d : ℝ)) ≤ (H j : ℝ) := by
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge1
      have hPd : (1 / 2 : ℝ) ^ d * (M : ℝ) ^ ((2 : ℝ) / 5 * (d : ℝ)) ≤ (P : ℝ) ^ d := by
        calc (1 / 2 : ℝ) ^ d * (M : ℝ) ^ ((2 : ℝ) / 5 * (d : ℝ))
            = ((1 / 2 : ℝ) * (M : ℝ) ^ ((2 : ℝ) / 5)) ^ d := by
              rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul (by positivity)]
          _ ≤ (P : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hP_ge_half d
      have hH_cast : (H j : ℝ) = (s : ℝ) * (P : ℝ) ^ d := by simp [H, d]
      rw [hH_cast]
      calc (1 / 2 : ℝ) ^ d * (M : ℝ) ^ ((2 : ℝ) / 5 * (d : ℝ))
          = 1 * ((1 / 2 : ℝ) ^ d * (M : ℝ) ^ ((2 : ℝ) / 5 * (d : ℝ))) := (one_mul _).symm
        _ ≤ (s : ℝ) * (P : ℝ) ^ d := mul_le_mul hs1 hPd (by positivity) (by positivity)
    have hT1 : |α j| ≤ (1 / 600 : ℝ) * (M : ℝ) ^ (-(r : ℝ) / 16) := by
      have hdr : (r : ℝ) / 2 ≤ ((d - r : ℕ) : ℝ) := by
        have : r ≤ 2 * (d - r) := by omega
        have : (r : ℝ) ≤ 2 * ((d - r : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have h600 : (600 : ℝ) ≤ (M : ℝ) ^ (7 * (r : ℝ) / 16) := by
        rw [Real.rpow_def_of_pos (by positivity)]
        have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge2
        have : (600 : ℝ) ≤ Real.exp (Real.log (M : ℝ) * (7 * (r : ℝ) / 16)) := by
          have := Real.add_one_le_exp (Real.log (M : ℝ) * (7 * (r : ℝ) / 16))
          nlinarith
        exact this
      calc |α j| ≤ (M : ℝ) ^ (-((d - r : ℕ) : ℝ)) := hα_le_Mr
        _ ≤ (M : ℝ) ^ (-(r : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM) (by linarith)
        _ = (M : ℝ) ^ (-(7 * (r : ℝ) / 16)) * (M : ℝ) ^ (-(r : ℝ) / 16) := by
            rw [← Real.rpow_add (by positivity)]; congr 1; ring
        _ ≤ (1 / 600 : ℝ) * (M : ℝ) ^ (-(r : ℝ) / 16) := by
            gcongr
            rw [Real.rpow_neg (by positivity), one_div]
            exact inv_anti₀ (by norm_num) h600
    have hT2 : (1 + Real.log (1 / |α j|)) / (H j : ℝ) ≤ (1 / 600 : ℝ) * (M : ℝ) ^ (-(r : ℝ) / 16) := by
      have hd_lo : (3 : ℝ) * (r : ℝ) / 2 ≤ (d : ℝ) := by
        have : 3 * r ≤ 2 * d := by omega
        have : 3 * (r : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast this
        linarith
      have hd_hi : (d : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hj_hi
      have hH_pos : (0 : ℝ) < (H j : ℝ) := by positivity
      rw [div_le_iff₀ hH_pos]
      have hpref : 600 * (4 * (r : ℝ) * Real.log (M : ℝ)) * (2 : ℝ) ^ d ≤ (M : ℝ) ^ ((r : ℝ) / 2) := by
        rw [Real.rpow_def_of_pos (by positivity)]
        have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge2
        have hlog_lhs : Real.log (600 * (4 * (r : ℝ) * Real.log (M : ℝ)) * (2 : ℝ) ^ d) ≤
            Real.log (M : ℝ) * ((r : ℝ) / 2) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
            Real.log_mul (by positivity) hlogM_pos.ne', Real.log_pow]
          have h1 : Real.log 600 ≤ 600 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
          have h2 : Real.log (4 * (r : ℝ)) ≤ 4 * (r : ℝ) :=
            (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
          have h3 : Real.log (Real.log (M : ℝ)) ≤ Real.log (M : ℝ) / 100 := hlog_div100 _ (by linarith)
          have h4 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
          have hd_log2 : (d : ℝ) * Real.log 2 ≤ 2 * (r : ℝ) := by
            calc (d : ℝ) * Real.log 2 ≤ (d : ℝ) * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
              _ ≤ 2 * (r : ℝ) := by linarith
          have hr_logM : 2 * Real.log (M : ℝ) ≤ Real.log (M : ℝ) * (r : ℝ) := by
            calc 2 * Real.log (M : ℝ) = Real.log (M : ℝ) * 2 := by ring
              _ ≤ Real.log (M : ℝ) * (r : ℝ) := mul_le_mul_of_nonneg_left hr2 hlogM_pos.le
          have hr_le_logM : 1000 * (r : ℝ) ≤ Real.log (M : ℝ) := by
            have hr_sq : (r : ℝ) ≤ (r : ℝ) ^ 2 := by
              calc (r : ℝ) = (r : ℝ) * 1 := (mul_one _).symm
                _ ≤ (r : ℝ) * (r : ℝ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                _ = (r : ℝ) ^ 2 := (sq _).symm
            linarith [hlogM_ge_r2]
          linarith
        calc 600 * (4 * (r : ℝ) * Real.log (M : ℝ)) * (2 : ℝ) ^ d
            = Real.exp (Real.log (600 * (4 * (r : ℝ) * Real.log (M : ℝ)) * (2 : ℝ) ^ d)) :=
              (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp (Real.log (M : ℝ) * ((r : ℝ) / 2)) := Real.exp_le_exp.mpr hlog_lhs
      have h2d_eq : (1 / 2 : ℝ) ^ d * (2 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
      calc 1 + Real.log (1 / |α j|)
          ≤ 4 * (r : ℝ) * Real.log (M : ℝ) := hlog_inv_α
        _ = (1 / 600 : ℝ) * (600 * (4 * (r : ℝ) * Real.log (M : ℝ)) * (2 : ℝ) ^ d) * (1 / 2 : ℝ) ^ d := by
            have h2pos : (2 : ℝ) ^ d ≠ 0 := by positivity
            calc 4 * (r : ℝ) * Real.log (M : ℝ)
                = 4 * (r : ℝ) * Real.log (M : ℝ) * ((1 / 2 : ℝ) ^ d * (2 : ℝ) ^ d) := by rw [h2d_eq, mul_one]
              _ = (1 / 600 : ℝ) * (600 * (4 * (r : ℝ) * Real.log (M : ℝ)) * (2 : ℝ) ^ d) * (1 / 2 : ℝ) ^ d := by ring
        _ ≤ (1 / 600 : ℝ) * (M : ℝ) ^ ((r : ℝ) / 2) * (1 / 2 : ℝ) ^ d := by gcongr
        _ ≤ (1 / 600 : ℝ) * (M : ℝ) ^ (-(r : ℝ) / 16) * ((1 / 2 : ℝ) ^ d * (M : ℝ) ^ ((2 : ℝ) / 5 * (d : ℝ))) := by
            have hexp : (r : ℝ) / 2 ≤ -(r : ℝ) / 16 + (2 : ℝ) / 5 * (d : ℝ) := by linarith
            have hmp : (M : ℝ) ^ ((r : ℝ) / 2) ≤ (M : ℝ) ^ (-(r : ℝ) / 16) * (M : ℝ) ^ ((2 : ℝ) / 5 * (d : ℝ)) := by
              rw [← Real.rpow_add (by positivity)]
              exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM) hexp
            calc (1 / 600 : ℝ) * (M : ℝ) ^ ((r : ℝ) / 2) * (1 / 2 : ℝ) ^ d
                ≤ (1 / 600 : ℝ) * ((M : ℝ) ^ (-(r : ℝ) / 16) * (M : ℝ) ^ ((2 : ℝ) / 5 * (d : ℝ))) * (1 / 2 : ℝ) ^ d := by
                  gcongr
              _ = (1 / 600 : ℝ) * (M : ℝ) ^ (-(r : ℝ) / 16) * ((1 / 2 : ℝ) ^ d * (M : ℝ) ^ ((2 : ℝ) / 5 * (d : ℝ))) := by
                  ring
        _ ≤ (1 / 600 : ℝ) * (M : ℝ) ^ (-(r : ℝ) / 16) * (H j : ℝ) := by gcongr
    have hT3 : (1 + Real.log (1 / |α j|)) / ((H j : ℝ) ^ 2 * |α j|) ≤
        (1 / 600 : ℝ) * (M : ℝ) ^ (-(r : ℝ) / 16) := by
      have hd_hi : (d : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hj_hi
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge2
      have hH_pos : (0 : ℝ) < (H j : ℝ) := by positivity
      rw [div_le_iff₀ (by positivity)]
      -- Lower bound `(H j)^2 * |α j| ≥ (1/4)^d * M^(4d/5) * M^(r-1) / (2π d 2^d M^d) = M^(r - 1 - d/5) / (2π d 8^d)`
      have hden_ge : (M : ℝ) ^ ((r : ℝ) - 1 - (d : ℝ) / 5) / (2 * Real.pi * (d : ℝ) * (8 : ℝ) ^ d) ≤
          (H j : ℝ) ^ 2 * |α j| := by
        have hH2 : (1 / 4 : ℝ) ^ d * (M : ℝ) ^ ((4 : ℝ) / 5 * (d : ℝ)) ≤ (H j : ℝ) ^ 2 := by
          calc (1 / 4 : ℝ) ^ d * (M : ℝ) ^ ((4 : ℝ) / 5 * (d : ℝ))
              = ((1 / 2 : ℝ) ^ d * (M : ℝ) ^ ((2 : ℝ) / 5 * (d : ℝ))) ^ 2 := by
                rw [mul_pow, ← pow_mul, mul_comm d 2, pow_mul, show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num,
                  ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul (by positivity)]
                congr 2; push_cast; ring
            _ ≤ (H j : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hH_ge_P 2
        calc (M : ℝ) ^ ((r : ℝ) - 1 - (d : ℝ) / 5) / (2 * Real.pi * (d : ℝ) * (8 : ℝ) ^ d)
            = ((1 / 4 : ℝ) ^ d * (M : ℝ) ^ ((4 : ℝ) / 5 * (d : ℝ))) *
              ((M : ℝ) ^ (r - 1) / (2 * Real.pi * (d : ℝ) * (2 * (M : ℝ)) ^ d)) := by
              rw [mul_pow, ← Real.rpow_natCast (M : ℝ) (r - 1), ← Real.rpow_natCast (M : ℝ) d,
                Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
              have h48 : (1 / 4 : ℝ) ^ d / (2 : ℝ) ^ d = 1 / (8 : ℝ) ^ d := by
                rw [div_pow, one_pow, div_div, ← mul_pow]; norm_num
              have hM_exp : (M : ℝ) ^ ((4 : ℝ) / 5 * (d : ℝ)) * (M : ℝ) ^ ((r : ℝ) - 1) / (M : ℝ) ^ (d : ℝ) =
                  (M : ℝ) ^ ((r : ℝ) - 1 - (d : ℝ) / 5) := by
                rw [← Real.rpow_add (by positivity), ← Real.rpow_sub (by positivity)]
                congr 1; ring
              calc (M : ℝ) ^ ((r : ℝ) - 1 - (d : ℝ) / 5) / (2 * Real.pi * (d : ℝ) * (8 : ℝ) ^ d)
                  = ((M : ℝ) ^ ((4 : ℝ) / 5 * (d : ℝ)) * (M : ℝ) ^ ((r : ℝ) - 1) / (M : ℝ) ^ (d : ℝ)) *
                    (1 / (8 : ℝ) ^ d) / (2 * Real.pi * (d : ℝ)) := by rw [hM_exp]; ring
                _ = ((M : ℝ) ^ ((4 : ℝ) / 5 * (d : ℝ)) * (M : ℝ) ^ ((r : ℝ) - 1) / (M : ℝ) ^ (d : ℝ)) *
                    ((1 / 4 : ℝ) ^ d / (2 : ℝ) ^ d) / (2 * Real.pi * (d : ℝ)) := by rw [h48]
                _ = ((1 / 4 : ℝ) ^ d * (M : ℝ) ^ ((4 : ℝ) / 5 * (d : ℝ))) *
                    ((M : ℝ) ^ ((r : ℝ) - 1) / (2 * Real.pi * (d : ℝ) * ((2 : ℝ) ^ d * (M : ℝ) ^ (d : ℝ)))) := by ring
          _ ≤ (H j : ℝ) ^ 2 * |α j| := mul_le_mul hH2 hα_ge (by positivity) (by positivity)
      -- Prefactor bound: `600 * (4 r log M) * (2π d 8^d) ≤ M^(3r/80)`
      have hpref3 : 600 * (4 * (r : ℝ) * Real.log (M : ℝ)) * (2 * Real.pi * (d : ℝ) * (8 : ℝ) ^ d) ≤
          (M : ℝ) ^ (3 * (r : ℝ) / 80) := by
        rw [Real.rpow_def_of_pos (by positivity)]
        have hlog_lhs : Real.log (600 * (4 * (r : ℝ) * Real.log (M : ℝ)) *
            (2 * Real.pi * (d : ℝ) * (8 : ℝ) ^ d)) ≤ Real.log (M : ℝ) * (3 * (r : ℝ) / 80) := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by norm_num) (by positivity),
            Real.log_mul (by positivity) hlogM_pos.ne']
          rw [Real.log_mul (by positivity : (2 * Real.pi * (d : ℝ)) ≠ 0) (by positivity), Real.log_pow]
          have h1 : Real.log 600 ≤ 600 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
          have h2 : Real.log (4 * (r : ℝ)) ≤ 4 * (r : ℝ) :=
            (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
          have h3 : Real.log (Real.log (M : ℝ)) ≤ Real.log (M : ℝ) / 100 := hlog_div100 _ (by linarith)
          have h4 : Real.log (2 * Real.pi * (d : ℝ)) ≤ 2 * Real.pi * (d : ℝ) :=
            (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
          have h5 : Real.log 8 ≤ 8 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
          have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
          have hd_log8 : (d : ℝ) * Real.log 8 ≤ 16 * (r : ℝ) := by
            calc (d : ℝ) * Real.log 8 ≤ (2 * (r : ℝ)) * 8 := mul_le_mul hd_hi h5 (by positivity) (by positivity)
              _ = 16 * (r : ℝ) := by ring
          have h2pid : 2 * Real.pi * (d : ℝ) ≤ 16 * (r : ℝ) := by
            calc 2 * Real.pi * (d : ℝ) ≤ 2 * 4 * (2 * (r : ℝ)) := by
                  gcongr
              _ = 16 * (r : ℝ) := by ring
          have hr_logM : 2 * Real.log (M : ℝ) ≤ Real.log (M : ℝ) * (r : ℝ) := by
            calc 2 * Real.log (M : ℝ) = Real.log (M : ℝ) * 2 := by ring
              _ ≤ Real.log (M : ℝ) * (r : ℝ) := mul_le_mul_of_nonneg_left hr2 hlogM_pos.le
          have hr_le_logM : 1000 * (r : ℝ) ≤ Real.log (M : ℝ) := by
            have hr_sq : (r : ℝ) ≤ (r : ℝ) ^ 2 := by
              calc (r : ℝ) = (r : ℝ) * 1 := (mul_one _).symm
                _ ≤ (r : ℝ) * (r : ℝ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                _ = (r : ℝ) ^ 2 := (sq _).symm
            linarith [hlogM_ge_r2]
          linarith
        calc 600 * (4 * (r : ℝ) * Real.log (M : ℝ)) * (2 * Real.pi * (d : ℝ) * (8 : ℝ) ^ d)
            = Real.exp (Real.log (600 * (4 * (r : ℝ) * Real.log (M : ℝ)) *
                (2 * Real.pi * (d : ℝ) * (8 : ℝ) ^ d))) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp (Real.log (M : ℝ) * (3 * (r : ℝ) / 80)) := Real.exp_le_exp.mpr hlog_lhs
      have hexp3 : 3 * (r : ℝ) / 80 ≤ -(r : ℝ) / 16 + ((r : ℝ) - 1 - (d : ℝ) / 5) := by linarith
      have hmp3 := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM : (1 : ℝ) ≤ (M : ℝ)) hexp3
      rw [Real.rpow_add (by positivity)] at hmp3
      calc 1 + Real.log (1 / |α j|)
          ≤ 4 * (r : ℝ) * Real.log (M : ℝ) := hlog_inv_α
        _ = (1 / 600 : ℝ) * (600 * (4 * (r : ℝ) * Real.log (M : ℝ)) *
              (2 * Real.pi * (d : ℝ) * (8 : ℝ) ^ d)) / (2 * Real.pi * (d : ℝ) * (8 : ℝ) ^ d) := by
            have hne : (2 * Real.pi * (d : ℝ) * (8 : ℝ) ^ d) ≠ 0 := by positivity
            field_simp [hne]
        _ ≤ (1 / 600 : ℝ) * (M : ℝ) ^ (3 * (r : ℝ) / 80) / (2 * Real.pi * (d : ℝ) * (8 : ℝ) ^ d) := by gcongr
        _ ≤ (1 / 600 : ℝ) * ((M : ℝ) ^ (-(r : ℝ) / 16) * (M : ℝ) ^ ((r : ℝ) - 1 - (d : ℝ) / 5)) /
              (2 * Real.pi * (d : ℝ) * (8 : ℝ) ^ d) := by gcongr
        _ = (1 / 600 : ℝ) * (M : ℝ) ^ (-(r : ℝ) / 16) *
              ((M : ℝ) ^ ((r : ℝ) - 1 - (d : ℝ) / 5) / (2 * Real.pi * (d : ℝ) * (8 : ℝ) ^ d)) := by ring
        _ ≤ (1 / 600 : ℝ) * (M : ℝ) ^ (-(r : ℝ) / 16) * ((H j : ℝ) ^ 2 * |α j|) := by gcongr
    -- Combine `hT1, hT2, hT3` into `hsg`
    have hH_pos : (0 : ℝ) < (H j : ℝ) := by positivity
    calc ∑ m ∈ Finset.Icc (-(H j : ℤ)) (H j : ℤ), geomBound (H j) (α j * (m : ℝ))
        ≤ 200 * ((H j : ℝ) ^ 2 * |α j| + (H j : ℝ) * (1 + Real.log (1 / |α j|)) +
            (1 + Real.log (1 / |α j|)) / |α j|) := hsg
      _ = (H j : ℝ) ^ 2 * (200 * (|α j| + (1 + Real.log (1 / |α j|)) / (H j : ℝ) +
            (1 + Real.log (1 / |α j|)) / ((H j : ℝ) ^ 2 * |α j|))) := by
          have hHne : (H j : ℝ) ≠ 0 := hH_pos.ne'
          have hαne : |α j| ≠ 0 := hα_pos.ne'
          have hA : (H j : ℝ) ^ 2 * ((1 + Real.log (1 / |α j|)) / (H j : ℝ)) =
              (H j : ℝ) * (1 + Real.log (1 / |α j|)) := by
            field_simp [hHne]
          have hB : (H j : ℝ) ^ 2 * ((1 + Real.log (1 / |α j|)) / ((H j : ℝ) ^ 2 * |α j|)) =
              (1 + Real.log (1 / |α j|)) / |α j| := by
            field_simp [hHne, hαne]
          linarith
      _ ≤ (H j : ℝ) ^ 2 * (200 * ((1 / 600 : ℝ) * (M : ℝ) ^ (-(r : ℝ) / 16) +
            (1 / 600 : ℝ) * (M : ℝ) ^ (-(r : ℝ) / 16) +
            (1 / 600 : ℝ) * (M : ℝ) ^ (-(r : ℝ) / 16))) := by gcongr
      _ = (H j : ℝ) ^ 2 * (M : ℝ) ^ (-(r : ℝ) / 16) := by ring
  -- Combine product over `j : Fin k`
  have hprod_bound : ∏ j : Fin k, ∑ m ∈ Finset.Icc (-(H j : ℤ)) (H j : ℤ), geomBound (H j) (α j * (m : ℝ)) ≤
      (9 : ℝ) ^ k * (s : ℝ) ^ (2 * k) * (P : ℝ) ^ (k * (k + 1)) * (M : ℝ) ^ (-((r : ℝ) ^ 2) / 32) := by
    have hsplit : ∏ j : Fin k, ∑ m ∈ Finset.Icc (-(H j : ℤ)) (H j : ℤ), geomBound (H j) (α j * (m : ℝ)) =
        (∏ j ∈ G, ∑ m ∈ Finset.Icc (-(H j : ℤ)) (H j : ℤ), geomBound (H j) (α j * (m : ℝ))) *
        (∏ j ∈ Finset.univ \ G, ∑ m ∈ Finset.Icc (-(H j : ℤ)) (H j : ℤ), geomBound (H j) (α j * (m : ℝ))) :=
      (Finset.prod_mul_prod_compl G _).symm
    have hG_prod : ∏ j ∈ G, ∑ m ∈ Finset.Icc (-(H j : ℤ)) (H j : ℤ), geomBound (H j) (α j * (m : ℝ)) ≤
        (∏ j ∈ G, (9 * (H j : ℝ) ^ 2)) * (M : ℝ) ^ (-((G.card : ℝ) * (r : ℝ) / 16)) := by
      calc ∏ j ∈ G, ∑ m ∈ Finset.Icc (-(H j : ℤ)) (H j : ℤ), geomBound (H j) (α j * (m : ℝ))
          ≤ ∏ j ∈ G, ((H j : ℝ) ^ 2 * (M : ℝ) ^ (-(r : ℝ) / 16)) :=
            Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => geomBound_nonneg _ _) hgood_j
        _ = (∏ j ∈ G, (H j : ℝ) ^ 2) * ((M : ℝ) ^ (-(r : ℝ) / 16)) ^ G.card := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
        _ ≤ (∏ j ∈ G, (9 * (H j : ℝ) ^ 2)) * ((M : ℝ) ^ (-(r : ℝ) / 16)) ^ G.card :=
            mul_le_mul_of_nonneg_right
              (Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => by nlinarith [sq_nonneg (H j : ℝ)])
              (by positivity)
        _ = (∏ j ∈ G, (9 * (H j : ℝ) ^ 2)) * (M : ℝ) ^ (-((G.card : ℝ) * (r : ℝ) / 16)) := by
            congr 1; rw [← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul (by positivity)]
            congr 1; ring
    have hGc_prod : ∏ j ∈ Finset.univ \ G, ∑ m ∈ Finset.Icc (-(H j : ℤ)) (H j : ℤ), geomBound (H j) (α j * (m : ℝ)) ≤
        ∏ j ∈ Finset.univ \ G, (9 * (H j : ℝ) ^ 2) :=
      Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => geomBound_nonneg _ _) fun j _ => htriv_j j
    have hH2_prod : ∏ j : Fin k, (9 * (H j : ℝ) ^ 2) = (9 : ℝ) ^ k * (s : ℝ) ^ (2 * k) * (P : ℝ) ^ (k * (k + 1)) := by
      have hterm : ∀ j : Fin k, 9 * (H j : ℝ) ^ 2 = (9 * (s : ℝ) ^ 2) * (P : ℝ) ^ (2 * ((j : ℕ) + 1)) := by
        intro j; simp only [H]; push_cast; rw [mul_pow, ← pow_mul, mul_comm ((j : ℕ) + 1) 2]; ring
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum]
      have hsum_exp : ∑ j : Fin k, 2 * ((j : ℕ) + 1) = k * (k + 1) := by
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => j + 1)]
        have : ∀ n : ℕ, 2 * ∑ j ∈ Finset.range n, (j + 1) = n * (n + 1) := by
          intro n; induction n with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
        exact this k
      rw [hsum_exp, mul_pow, ← pow_mul]
    have hG_exp : -((G.card : ℝ) * (r : ℝ) / 16) ≤ -((r : ℝ) ^ 2) / 32 := by
      have h1 : (r : ℝ) / 2 ≤ (G.card : ℝ) := by
        have : (r : ℝ) ≤ 2 * (G.card : ℝ) := by exact_mod_cast hG_card
        linarith
      nlinarith
    calc ∏ j : Fin k, ∑ m ∈ Finset.Icc (-(H j : ℤ)) (H j : ℤ), geomBound (H j) (α j * (m : ℝ))
        = (∏ j ∈ G, _) * (∏ j ∈ Finset.univ \ G, _) := hsplit
      _ ≤ ((∏ j ∈ G, (9 * (H j : ℝ) ^ 2)) * (M : ℝ) ^ (-((G.card : ℝ) * (r : ℝ) / 16))) *
            (∏ j ∈ Finset.univ \ G, (9 * (H j : ℝ) ^ 2)) :=
          mul_le_mul hG_prod hGc_prod (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => geomBound_nonneg _ _)
            (by positivity)
      _ = (∏ j : Fin k, (9 * (H j : ℝ) ^ 2)) * (M : ℝ) ^ (-((G.card : ℝ) * (r : ℝ) / 16)) := by
          have hGc : Finset.univ \ G = Gᶜ := by ext x; simp
          rw [mul_right_comm, hGc, Finset.prod_mul_prod_compl G (fun j : Fin k => 9 * (H j : ℝ) ^ 2)]
      _ ≤ (9 : ℝ) ^ k * (s : ℝ) ^ (2 * k) * (P : ℝ) ^ (k * (k + 1)) * (M : ℝ) ^ (-((r : ℝ) ^ 2) / 32) := by
          rw [hH2_prod]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM) hG_exp) (by positivity)
  -- Combine `hbilin`, `hvmvt`, `hprod_bound` to bound `‖W‖^(4*s^2)`
  have hW_pow : ‖bilinearExpSum k P α‖ ^ (4 * s ^ 2) ≤
      ((Goldbach.VMVT.vmvtD k ℓ) ^ 2 * (9 : ℝ) ^ k * (s : ℝ) ^ (2 * k)) *
        (P : ℝ) ^ (8 * s ^ 2) * (M : ℝ) ^ (-((r : ℝ) ^ 2) / 100) := by
    have hvmvt2 : (Goldbach.VMVT.vmvtJ s k P : ℝ) ^ 2 ≤
        (Goldbach.VMVT.vmvtD k ℓ) ^ 2 * (P : ℝ) ^ ((4 * (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1) + 2 * δ)) := by
      have hD_nn : 0 ≤ Goldbach.VMVT.vmvtD k ℓ := by unfold Goldbach.VMVT.vmvtD; positivity
      calc (Goldbach.VMVT.vmvtJ s k P : ℝ) ^ 2
          ≤ (Goldbach.VMVT.vmvtD k ℓ * (P : ℝ) ^ ((2 * (k ^ 2 + k * ℓ) : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 + δ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hvmvt 2
        _ = (Goldbach.VMVT.vmvtD k ℓ) ^ 2 *
              ((P : ℝ) ^ ((2 * (k ^ 2 + k * ℓ) : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 + δ)) ^ 2 := mul_pow _ _ _
        _ = (Goldbach.VMVT.vmvtD k ℓ) ^ 2 * (P : ℝ) ^ (4 * (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1) + 2 * δ) := by
            congr 1
            rw [← Real.rpow_natCast ((P : ℝ) ^ _), ← Real.rpow_mul hP_pos.le]
            congr 1; dsimp [s]; push_cast; ring
    have hP_comb : (P : ℝ) ^ (8 * s ^ 2 - 4 * s) *
        (P : ℝ) ^ (4 * (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1) + 2 * δ) *
        (P : ℝ) ^ (k * (k + 1)) = (P : ℝ) ^ (8 * s ^ 2) * (P : ℝ) ^ (2 * δ) := by
      rw [← Real.rpow_natCast (P : ℝ) (8 * s ^ 2 - 4 * s),
        ← Real.rpow_natCast (P : ℝ) (k * (k + 1)),
        ← Real.rpow_natCast (P : ℝ) (8 * s ^ 2),
        ← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]
      congr 1
      have h4s_le : 4 * s ≤ 8 * s ^ 2 := by nlinarith
      rw [Nat.cast_sub h4s_le]; push_cast; ring
    have hPδ_le_M : (P : ℝ) ^ (2 * δ) * (M : ℝ) ^ (-((r : ℝ) ^ 2) / 32) ≤ (M : ℝ) ^ (-((r : ℝ) ^ 2) / 100) := by
      have hδ_nn : 0 ≤ 2 * δ := by
        have : 0 ≤ 1 - 1 / (k : ℝ) := by
          have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ k)) (by positivity)
          linarith
        dsimp [δ, Goldbach.VMVT.vmvtDelta]; positivity
      calc (P : ℝ) ^ (2 * δ) * (M : ℝ) ^ (-((r : ℝ) ^ 2) / 32)
          ≤ ((M : ℝ) ^ ((2 : ℝ) / 5)) ^ (2 * δ) * (M : ℝ) ^ (-((r : ℝ) ^ 2) / 32) := by gcongr
        _ = (M : ℝ) ^ ((2 : ℝ) / 5 * (2 * δ) + -((r : ℝ) ^ 2) / 32) := by
            rw [← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
        _ ≤ (M : ℝ) ^ (-((r : ℝ) ^ 2) / 100) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM) (by linarith)
    have hD_nn : 0 ≤ Goldbach.VMVT.vmvtD k ℓ := by unfold Goldbach.VMVT.vmvtD; positivity
    calc ‖bilinearExpSum k P α‖ ^ (4 * s ^ 2)
        ≤ (P : ℝ) ^ (8 * s ^ 2 - 4 * s) * (Goldbach.VMVT.vmvtJ s k P : ℝ) ^ 2 *
            ∏ j : Fin k, ∑ m ∈ Finset.Icc (-(H j : ℤ)) (H j : ℤ), geomBound (H j) (α j * (m : ℝ)) := hbilin
      _ ≤ (P : ℝ) ^ (8 * s ^ 2 - 4 * s) *
            ((Goldbach.VMVT.vmvtD k ℓ) ^ 2 * (P : ℝ) ^ (4 * (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1) + 2 * δ)) *
            ((9 : ℝ) ^ k * (s : ℝ) ^ (2 * k) * (P : ℝ) ^ (k * (k + 1)) * (M : ℝ) ^ (-((r : ℝ) ^ 2) / 32)) := by
          gcongr
          exact Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => geomBound_nonneg _ _
      _ = ((Goldbach.VMVT.vmvtD k ℓ) ^ 2 * (9 : ℝ) ^ k * (s : ℝ) ^ (2 * k)) *
            ((P : ℝ) ^ (8 * s ^ 2 - 4 * s) * (P : ℝ) ^ (4 * (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1) + 2 * δ) *
              (P : ℝ) ^ (k * (k + 1))) * (M : ℝ) ^ (-((r : ℝ) ^ 2) / 32) := by ring
      _ = ((Goldbach.VMVT.vmvtD k ℓ) ^ 2 * (9 : ℝ) ^ k * (s : ℝ) ^ (2 * k)) *
            (P : ℝ) ^ (8 * s ^ 2) * ((P : ℝ) ^ (2 * δ) * (M : ℝ) ^ (-((r : ℝ) ^ 2) / 32)) := by
          rw [hP_comb]; ring
      _ ≤ ((Goldbach.VMVT.vmvtD k ℓ) ^ 2 * (9 : ℝ) ^ k * (s : ℝ) ^ (2 * k)) *
            (P : ℝ) ^ (8 * s ^ 2) * (M : ℝ) ^ (-((r : ℝ) ^ 2) / 100) := by
          have hD_nn : 0 ≤ Goldbach.VMVT.vmvtD k ℓ := by unfold Goldbach.VMVT.vmvtD; positivity
          gcongr
  -- Take the `(4 * s^2)`-th root by comparing `4 * s^2`-th powers!
  have hconst_pow : (Goldbach.VMVT.vmvtD k ℓ) ^ 2 * (9 : ℝ) ^ k * (s : ℝ) ^ (2 * k) ≤
      (Real.exp 20) ^ (4 * s ^ 2) := by
    have hD_pos : 0 < Goldbach.VMVT.vmvtD k ℓ := by unfold Goldbach.VMVT.vmvtD; positivity
    rw [← Real.exp_nat_mul, ← Real.exp_log (by positivity :
      0 < (Goldbach.VMVT.vmvtD k ℓ) ^ 2 * (9 : ℝ) ^ k * (s : ℝ) ^ (2 * k))]
    apply Real.exp_le_exp.mpr
    have hD_eq : Goldbach.VMVT.vmvtD k ℓ = (16 * (k : ℝ)) ^ (180 * k ^ 3) := by
      unfold Goldbach.VMVT.vmvtD
      rw [← pow_mul, ← pow_add]
      congr 1; dsimp [ℓ]; ring
    rw [hD_eq, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    have hk_r : (12 : ℝ) ≤ (k : ℝ) := by
      have : 12 ≤ k := by dsimp [k]; omega
      exact_mod_cast this
    have h4s2 : ((4 * s ^ 2 : ℕ) : ℝ) = 324 * (k : ℝ) ^ 4 := by
      rw [hs_eq]; push_cast; ring
    rw [h4s2]
    have hlog16k : Real.log (16 * (k : ℝ)) ≤ 16 * (k : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hlog9 : Real.log 9 ≤ 9 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hlogs : Real.log (s : ℝ) ≤ (s : ℝ) := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hs_r : (s : ℝ) = 9 * (k : ℝ) ^ 2 := by rw [hs_eq]; push_cast; ring
    -- Note `2 * 180 * k^3 * log(16k) ≤ 360 * k^3 * (16 k) = 5760 * k^4`, and `324 * k^4 * 20 = 6480 * k^4`!
    push_cast
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by linarith
    have hk3_nn : (0 : ℝ) ≤ (k : ℝ) ^ 3 := pow_nonneg hk_nn 3
    have hA1 : 2 * (180 * (k : ℝ) ^ 3 * Real.log (16 * (k : ℝ))) ≤ 5760 * (k : ℝ) ^ 4 := by
      calc 2 * (180 * (k : ℝ) ^ 3 * Real.log (16 * (k : ℝ)))
          ≤ 2 * (180 * (k : ℝ) ^ 3 * (16 * (k : ℝ))) := by gcongr
        _ = 5760 * (k : ℝ) ^ 4 := by ring
    have hA2 : (k : ℝ) * Real.log 9 ≤ 9 * (k : ℝ) ^ 4 := by
      have hk14 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith [pow_nonneg hk_nn 2]
      calc (k : ℝ) * Real.log 9 ≤ (k : ℝ) * 9 := by gcongr
        _ ≤ 9 * (k : ℝ) ^ 4 := by linarith
    have hA3 : 2 * (k : ℝ) * Real.log (s : ℝ) ≤ 18 * (k : ℝ) ^ 4 := by
      have hk34 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by nlinarith [pow_nonneg hk_nn 2]
      have hlogs' : Real.log (s : ℝ) ≤ 9 * (k : ℝ) ^ 2 := by rw [← hs_r]; exact hlogs
      calc 2 * (k : ℝ) * Real.log (s : ℝ) ≤ 2 * (k : ℝ) * (9 * (k : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hlogs' (by positivity)
        _ = 18 * (k : ℝ) ^ 3 := by ring
        _ ≤ 18 * (k : ℝ) ^ 4 := by linarith
    linarith
  have hsave_pow : (M : ℝ) ^ (-((r : ℝ) ^ 2) / 100) ≤
      (Real.exp (-(1 : ℝ) / 10 ^ 9 * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2))) ^ (4 * s ^ 2) := by
    rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h4s2_le : ((4 * s ^ 2 : ℕ) : ℝ) ≤ 5 * 10 ^ 5 * (r : ℝ) ^ 4 := by
      have : 4 * s ^ 2 = 419904 * r ^ 4 := by rw [hs_eq]; dsimp [k]; ring
      rw [this]; push_cast; nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (r : ℝ)) 4]
    have hratio_le : (Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2 ≤ 4 * Real.log (M : ℝ) / (r : ℝ) ^ 2 := by
      have h1 : (r : ℝ) ^ 2 ≤ 4 * (Real.log t / Real.log (M : ℝ)) ^ 2 := by nlinarith
      rw [div_pow, ← mul_div_assoc] at h1
      have h2 : (r : ℝ) ^ 2 * (Real.log (M : ℝ)) ^ 2 ≤ 4 * (Real.log t) ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hlogM_pos)).mp h1
      rw [div_le_div_iff₀ (sq_pos_of_pos hlogt_pos) (sq_pos_of_pos (by positivity : (0 : ℝ) < (r : ℝ)))]
      have hcube : (Real.log (M : ℝ)) ^ 3 * (r : ℝ) ^ 2 = Real.log (M : ℝ) * ((r : ℝ) ^ 2 * (Real.log (M : ℝ)) ^ 2) := by ring
      nlinarith [hlogM_pos]
    have hprod_le : ((4 * s ^ 2 : ℕ) : ℝ) * (1 / 10 ^ 9 * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)) ≤
        Real.log (M : ℝ) * ((r : ℝ) ^ 2 / 100) := by
      calc ((4 * s ^ 2 : ℕ) : ℝ) * (1 / 10 ^ 9 * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2))
          ≤ (5 * 10 ^ 5 * (r : ℝ) ^ 4) * (1 / 10 ^ 9 * (4 * Real.log (M : ℝ) / (r : ℝ) ^ 2)) := by gcongr
        _ = (2 / 1000 : ℝ) * Real.log (M : ℝ) * (r : ℝ) ^ 2 := by
            have hr0 : (r : ℝ) ≠ 0 := by positivity
            field_simp [hr0]; ring
        _ ≤ Real.log (M : ℝ) * ((r : ℝ) ^ 2 / 100) := by nlinarith [sq_nonneg (r : ℝ)]
    linarith
  have hRHS_pow : ‖bilinearExpSum k P α‖ ^ (4 * s ^ 2) ≤
      (Real.exp 20 * (P : ℝ) ^ 2 *
        Real.exp (-(1 : ℝ) / 10 ^ 9 * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2))) ^ (4 * s ^ 2) := by
    rw [mul_pow, mul_pow, ← pow_mul, show 2 * (4 * s ^ 2) = 8 * s ^ 2 by ring]
    calc ‖bilinearExpSum k P α‖ ^ (4 * s ^ 2)
        ≤ ((Goldbach.VMVT.vmvtD k ℓ) ^ 2 * (9 : ℝ) ^ k * (s : ℝ) ^ (2 * k)) *
            (P : ℝ) ^ (8 * s ^ 2) * (M : ℝ) ^ (-((r : ℝ) ^ 2) / 100) := hW_pow
      _ ≤ (Real.exp 20) ^ (4 * s ^ 2) * (P : ℝ) ^ (8 * s ^ 2) *
            (Real.exp (-(1 : ℝ) / 10 ^ 9 * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2))) ^ (4 * s ^ 2) := by
          gcongr
  exact le_of_pow_le_pow_left₀ (by positivity : 4 * s ^ 2 ≠ 0) (by positivity) hRHS_pow

/-- **Vinogradov's dyadic exponential sum bound** (0 axioms):
there exist absolute constants `C₁ > 0` and `c₁ > 0` such that for all `t ≥ 3`, `1 ≤ M ≤ t`,
and `M ≤ M' ≤ 2 * M`,
`‖∑_{n ∈ Ioc M M'} n^{-it}‖ ≤ C₁ * M * exp (-c₁ * (log M)^3 / (log t)^2)`. -/
theorem vinogradov_dyadic_sum_bound :
    ∃ C₁ c₁ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧
      ∀ (M M' : ℕ) (t : ℝ), 3 ≤ t → 1 ≤ M → (M : ℝ) ≤ t → M ≤ M' → M' ≤ 2 * M →
        ‖∑ n ∈ Finset.Ioc M M', (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤
          C₁ * (M : ℝ) * Real.exp (-c₁ * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)) := by
  refine ⟨Real.exp 21, 1 / 10 ^ 9, Real.exp_pos _, by norm_num, ?_⟩
  intro M M' t ht hM hMt hMM' hM'2
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have htriv : ‖∑ n ∈ Finset.Ioc M M', (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤ (M : ℝ) := by
    calc ‖∑ n ∈ Finset.Ioc M M', (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖
        ≤ ∑ n ∈ Finset.Ioc M M', ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ := norm_sum_le _ _
      _ = ((Finset.Ioc M M').card : ℝ) := by
          have : ∀ n ∈ Finset.Ioc M M', ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
            intro n hn
            have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
            have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
            rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (M : ℝ) := by rw [Nat.card_Ioc]; exact_mod_cast (by omega : M' - M ≤ M)
  -- Case 1: `(log M)^3 / (log t)^2 < 10^6` — trivial bound suffices since `exp(-10^6 / 10^9) ≥ exp(-1)`!
  by_cases hregime : (10 ^ 6 : ℝ) ≤ (Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2
  swap
  · have hregime' : (Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2 < (10 ^ 6 : ℝ) := lt_of_not_ge hregime
    have hexp_ge : Real.exp (-1) ≤ Real.exp (-(1 / 10 ^ 9 : ℝ) * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h21 : (1 : ℝ) ≤ Real.exp 21 * Real.exp (-1) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by norm_num)
    calc ‖∑ n ∈ Finset.Ioc M M', (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖
        ≤ (M : ℝ) := htriv
      _ ≤ Real.exp 21 * Real.exp (-1) * (M : ℝ) := by nlinarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
      _ ≤ Real.exp 21 * (M : ℝ) *
            Real.exp (-(1 / 10 ^ 9 : ℝ) * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)) := by
          have : Real.exp 21 * (M : ℝ) * Real.exp (-1) = Real.exp 21 * Real.exp (-1) * (M : ℝ) := by ring
          nlinarith [mul_nonneg (Real.exp_pos 21).le (by positivity : (0 : ℝ) ≤ (M : ℝ))]
  -- Case 2: `(log M)^3 / (log t)^2 ≥ 10^6` — shift by `x * y` and apply `bilinear_zeta_phase_bound`!
  set r : ℕ := max 2 ⌈Real.log t / Real.log (M : ℝ)⌉₊
  set k : ℕ := 6 * r
  set P : ℕ := ⌊(M : ℝ) ^ ((2 : ℝ) / 5)⌋₊
  have hlogM_pos : 0 < Real.log (M : ℝ) := by
    by_contra hle; push Not at hle
    have h1 : (Real.log (M : ℝ)) ^ 3 ≤ 0 := by nlinarith [sq_nonneg (Real.log (M : ℝ))]
    have h2 : (Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg _)
    linarith
  have hlogM_le_logt : Real.log (M : ℝ) ≤ Real.log t := Real.log_le_log (by positivity) hMt
  have hlogM_ge : (8 * 10 ^ 5 : ℝ) ≤ Real.log (M : ℝ) := by
    have h1 : (10 ^ 6 : ℝ) ≤ Real.log (M : ℝ) := by
      have : (Real.log (M : ℝ)) ^ 2 ≤ (Real.log t) ^ 2 := by nlinarith
      have : (Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2 ≤ Real.log (M : ℝ) := by
        rw [div_le_iff₀ (sq_pos_of_pos hlogt_pos)]; nlinarith
      linarith
    linarith
  have hP_le : (P : ℝ) ≤ (M : ℝ) ^ ((2 : ℝ) / 5) := Nat.floor_le (by positivity)
  have hP_ge1 : 1 ≤ P := by
    refine Nat.le_floor ?_
    push_cast
    exact Real.one_le_rpow (by exact_mod_cast hM) (by norm_num)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hP2_le_halfM : (P : ℝ) ^ 2 ≤ (M : ℝ) / 2 := by
    have h1 : (P : ℝ) ^ 2 ≤ (M : ℝ) ^ ((4 : ℝ) / 5) := by
      calc (P : ℝ) ^ 2 ≤ ((M : ℝ) ^ ((2 : ℝ) / 5)) ^ 2 := pow_le_pow_left₀ hP_pos.le hP_le 2
        _ = (M : ℝ) ^ ((4 : ℝ) / 5) := by
            rw [← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul (by positivity)]; norm_num
    have h2 : (2 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 5) := by
      rw [Real.rpow_def_of_pos (by positivity)]
      have := Real.add_one_le_exp (Real.log (M : ℝ) * (1 / 5))
      linarith
    have h3 : (M : ℝ) ^ ((4 : ℝ) / 5) * (M : ℝ) ^ ((1 : ℝ) / 5) = (M : ℝ) := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (M : ℝ)) ((4 : ℝ) / 5)]
  -- Shift error: for every `x, y ∈ [0, P)`, `‖S - ∑_{n ∈ Ioc M M'} (n + x*y)^{-it}‖ ≤ 2 * P^2`
  have hshift : ∀ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∀ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
      ‖(∑ n ∈ Finset.Ioc M M', (n : ℂ) ^ (-(t : ℂ) * Complex.I)) -
        (∑ n ∈ Finset.Ioc M M', (((n : ℤ) + x * y : ℤ) : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ≤ 2 * (P : ℝ) ^ 2 := by
    intro x hx y hy
    set d : ℕ := (x * y).toNat
    have hd_eq : (d : ℤ) = x * y := Int.toNat_of_nonneg (mul_nonneg (Finset.mem_Ico.mp hx).1 (Finset.mem_Ico.mp hy).1)
    have hd_lt : d ≤ P ^ 2 := by
      have hx_le : x ≤ (P : ℤ) := (Finset.mem_Ico.mp hx).2.le
      have hy_le : y ≤ (P : ℤ) := (Finset.mem_Ico.mp hy).2.le
      have : (d : ℤ) ≤ (P : ℤ) ^ 2 := by rw [hd_eq, sq]; exact mul_le_mul hx_le hy_le (Finset.mem_Ico.mp hy).1 (by positivity)
      exact_mod_cast this
    have hrew : ∑ n ∈ Finset.Ioc M M', (((n : ℤ) + x * y : ℤ) : ℂ) ^ (-(t : ℂ) * Complex.I) =
        ∑ m ∈ Finset.Ioc (M + d) (M' + d), (m : ℂ) ^ (-(t : ℂ) * Complex.I) := by
      refine Finset.sum_bij (fun n _ => n + d) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Ioc] at hn ⊢; omega
      · intro a _ b _ hab; omega
      · intro m hm; simp only [Finset.mem_Ioc] at hm
        exact ⟨m - d, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n _; congr 1; push_cast [← hd_eq]; ring
    rw [hrew]
    set A := Finset.Ioc M M'
    set B := Finset.Ioc (M + d) (M' + d)
    have hdiff : (∑ n ∈ A, (n : ℂ) ^ (-(t : ℂ) * Complex.I)) - (∑ n ∈ B, (n : ℂ) ^ (-(t : ℂ) * Complex.I)) =
        (∑ n ∈ A \ B, (n : ℂ) ^ (-(t : ℂ) * Complex.I)) - (∑ n ∈ B \ A, (n : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
      have hA : ∑ n ∈ A, (n : ℂ) ^ (-(t : ℂ) * Complex.I) =
          (∑ n ∈ A \ B, (n : ℂ) ^ (-(t : ℂ) * Complex.I)) + (∑ n ∈ A ∩ B, (n : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B)]
        congr 1; ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
      have hB : ∑ n ∈ B, (n : ℂ) ^ (-(t : ℂ) * Complex.I) =
          (∑ n ∈ B \ A, (n : ℂ) ^ (-(t : ℂ) * Complex.I)) + (∑ n ∈ B ∩ A, (n : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter B A)]
        congr 1; ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
      rw [hA, hB, Finset.inter_comm B A]; ring
    rw [hdiff]
    have hcard_AB : (A \ B).card ≤ d := by
      have hsub : A \ B ⊆ Finset.Ioc M (M + d) := by
        intro n hn; simp only [A, B, Finset.mem_sdiff, Finset.mem_Ioc] at hn ⊢; omega
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ioc]; omega)
    have hcard_BA : (B \ A).card ≤ d := by
      have hsub : B \ A ⊆ Finset.Ioc M' (M' + d) := by
        intro n hn; simp only [A, B, Finset.mem_sdiff, Finset.mem_Ioc] at hn ⊢; omega
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ioc]; omega)
    have hnorm1 : ∀ S : Finset ℕ, (∀ n ∈ S, 1 ≤ n) →
        ‖∑ n ∈ S, (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤ (S.card : ℝ) := by
      intro S hS
      calc ‖∑ n ∈ S, (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖
          ≤ ∑ n ∈ S, ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ := norm_sum_le _ _
        _ = (S.card : ℝ) := by
            have : ∀ n ∈ S, ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
              intro n hn
              have hn1 : 1 ≤ n := hS n hn
              have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
              rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
            rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    calc ‖(∑ n ∈ A \ B, (n : ℂ) ^ (-(t : ℂ) * Complex.I)) - (∑ n ∈ B \ A, (n : ℂ) ^ (-(t : ℂ) * Complex.I))‖
        ≤ ‖∑ n ∈ A \ B, (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ + ‖∑ n ∈ B \ A, (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ :=
          norm_sub_le _ _
      _ ≤ ((A \ B).card : ℝ) + ((B \ A).card : ℝ) := add_le_add
          (hnorm1 _ fun n hn => by have := (Finset.mem_Ioc.mp (Finset.mem_sdiff.mp hn).1).1; omega)
          (hnorm1 _ fun n hn => by have := (Finset.mem_Ioc.mp (Finset.mem_sdiff.mp hn).1).1; omega)
      _ ≤ (d : ℝ) + (d : ℝ) := add_le_add (by exact_mod_cast hcard_AB) (by exact_mod_cast hcard_BA)
      _ ≤ 2 * (P : ℝ) ^ 2 := by
          have hd_le : (d : ℝ) ≤ (P : ℝ) ^ 2 := by exact_mod_cast hd_lt
          linarith
  -- Average over `(x, y) ∈ [0, P)^2` and apply Taylor + `bilinear_zeta_phase_bound` for each `n ∈ Ioc M M'`
  have havg : ‖∑ n ∈ Finset.Ioc M M', (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤
      2 * (P : ℝ) ^ 2 + (1 / (P : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M M',
        ‖∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
          (((n : ℤ) + x * y : ℤ) : ℂ) ^ (-(t : ℂ) * Complex.I)‖ := by
    set S : ℂ := ∑ n ∈ Finset.Ioc M M', (n : ℂ) ^ (-(t : ℂ) * Complex.I)
    have hP2_ne : ((P : ℝ) ^ 2 : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hP_pos 2).ne'
    have hcardP : (Finset.Ico (0 : ℤ) (P : ℤ)).card = P := by simp
    have hdecomp : ((P : ℝ) ^ 2 : ℂ) * S =
        (∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
          (S - ∑ n ∈ Finset.Ioc M M', (((n : ℤ) + x * y : ℤ) : ℂ) ^ (-(t : ℂ) * Complex.I))) +
        (∑ n ∈ Finset.Ioc M M', ∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
          (((n : ℤ) + x * y : ℤ) : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
      simp_rw [Finset.sum_sub_distrib]
      have h1 : ∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ _y ∈ Finset.Ico (0 : ℤ) (P : ℤ), S = ((P : ℝ) ^ 2 : ℂ) * S := by
        simp [hcardP, sq]; ring
      have h2 : ∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
            ∑ n ∈ Finset.Ioc M M', (((n : ℤ) + x * y : ℤ) : ℂ) ^ (-(t : ℂ) * Complex.I) =
          ∑ n ∈ Finset.Ioc M M', ∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
            (((n : ℤ) + x * y : ℤ) : ℂ) ^ (-(t : ℂ) * Complex.I) := by
        have hstep1 : ∀ x : ℤ, ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
              ∑ n ∈ Finset.Ioc M M', (((n : ℤ) + x * y : ℤ) : ℂ) ^ (-(t : ℂ) * Complex.I) =
            ∑ n ∈ Finset.Ioc M M', ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
              (((n : ℤ) + x * y : ℤ) : ℂ) ^ (-(t : ℂ) * Complex.I) := fun _ => Finset.sum_comm
        simp_rw [hstep1]
        exact Finset.sum_comm
      rw [h1, h2]; ring
    have hnorm_P2S : (P : ℝ) ^ 2 * ‖S‖ ≤
        (P : ℝ) ^ 2 * (2 * (P : ℝ) ^ 2) + ∑ n ∈ Finset.Ioc M M',
          ‖∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
            (((n : ℤ) + x * y : ℤ) : ℂ) ^ (-(t : ℂ) * Complex.I)‖ := by
      have hL : (P : ℝ) ^ 2 * ‖S‖ = ‖((P : ℝ) ^ 2 : ℂ) * S‖ := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg P)]
      rw [hL, hdecomp]
      calc ‖(∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
              (S - ∑ n ∈ Finset.Ioc M M', (((n : ℤ) + x * y : ℤ) : ℂ) ^ (-(t : ℂ) * Complex.I))) +
            (∑ n ∈ Finset.Ioc M M', ∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
              (((n : ℤ) + x * y : ℤ) : ℂ) ^ (-(t : ℂ) * Complex.I))‖
          ≤ ‖∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
              (S - ∑ n ∈ Finset.Ioc M M', (((n : ℤ) + x * y : ℤ) : ℂ) ^ (-(t : ℂ) * Complex.I))‖ +
            ‖∑ n ∈ Finset.Ioc M M', ∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
              (((n : ℤ) + x * y : ℤ) : ℂ) ^ (-(t : ℂ) * Complex.I)‖ := norm_add_le _ _
        _ ≤ (P : ℝ) ^ 2 * (2 * (P : ℝ) ^ 2) + ∑ n ∈ Finset.Ioc M M',
              ‖∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
                (((n : ℤ) + x * y : ℤ) : ℂ) ^ (-(t : ℂ) * Complex.I)‖ := by
            gcongr
            · calc ‖∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
                      (S - ∑ n ∈ Finset.Ioc M M', (((n : ℤ) + x * y : ℤ) : ℂ) ^ (-(t : ℂ) * Complex.I))‖
                  ≤ ∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
                      ‖S - ∑ n ∈ Finset.Ioc M M', (((n : ℤ) + x * y : ℤ) : ℂ) ^ (-(t : ℂ) * Complex.I)‖ :=
                    (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => norm_sum_le _ _)
                _ ≤ ∑ _x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ _y ∈ Finset.Ico (0 : ℤ) (P : ℤ), (2 * (P : ℝ) ^ 2) :=
                    Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hshift x hx y hy
                _ = (P : ℝ) ^ 2 * (2 * (P : ℝ) ^ 2) := by
                    simp [hcardP, sq, mul_assoc]
            · exact norm_sum_le _ _
    have := div_le_div_of_nonneg_right hnorm_P2S (pow_nonneg hP_pos.le 2)
    have hP2_pos : (0 : ℝ) < (P : ℝ) ^ 2 := pow_pos hP_pos 2
    rw [mul_div_cancel_left₀ _ hP2_pos.ne', add_div, mul_div_cancel_left₀ _ hP2_pos.ne'] at this
    rw [one_div_mul_eq_div]
    exact this
  -- Bound each inner double sum for `n ∈ Ioc M M'` using Taylor + `bilinear_zeta_phase_bound`
  have hinner_n : ∀ n ∈ Finset.Ioc M M',
      ‖∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
        (((n : ℤ) + x * y : ℤ) : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤
      (Real.exp 20 + 1) * (P : ℝ) ^ 2 *
        Real.exp (-(1 : ℝ) / 10 ^ 9 * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)) := by
    intro n hn
    have hn1 : M < n := (Finset.mem_Ioc.mp hn).1
    have hn2 : n ≤ 2 * M := (Finset.mem_Ioc.mp hn).2.trans hM'2
    have hn_ge1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    let α : Fin k → ℝ := fun j =>
      (-1 : ℝ) ^ ((j : ℕ) + 1) * t / (2 * Real.pi * ((j : ℕ) + 1 : ℝ) * (n : ℝ) ^ ((j : ℕ) + 1))
    -- Factor out `n^{-it}` (which has norm 1)
    have hfactor : ∀ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∀ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
        (((n : ℤ) + x * y : ℤ) : ℂ) ^ (-(t : ℂ) * Complex.I) =
        (n : ℂ) ^ (-(t : ℂ) * Complex.I) *
          Complex.exp (((-t * Real.log (1 + (x : ℝ) * (y : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      intro x hx y hy
      have hxy_nn : (0 : ℝ) ≤ (x : ℝ) * (y : ℝ) :=
        mul_nonneg (by exact_mod_cast (Finset.mem_Ico.mp hx).1) (by exact_mod_cast (Finset.mem_Ico.mp hy).1)
      have hnxy_pos : (0 : ℝ) < (n : ℝ) + (x : ℝ) * (y : ℝ) := by linarith
      have h1u_pos : (0 : ℝ) < 1 + (x : ℝ) * (y : ℝ) / (n : ℝ) := by positivity
      have hcast : (((n : ℤ) + x * y : ℤ) : ℂ) = (((n : ℝ) + (x : ℝ) * (y : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.cpow_def_of_ne_zero (by exact_mod_cast hnxy_pos.ne'),
        Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne'), ← Complex.exp_add]
      congr 1
      rw [← Complex.ofReal_log hnxy_pos.le, ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
      have hlog : Real.log ((n : ℝ) + (x : ℝ) * (y : ℝ)) =
          Real.log (n : ℝ) + Real.log (1 + (x : ℝ) * (y : ℝ) / (n : ℝ)) := by
        rw [← Real.log_mul hn_pos.ne' h1u_pos.ne']; congr 1; field_simp
      rw [hlog]; push_cast; ring
    have hpull : ‖∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
          (((n : ℤ) + x * y : ℤ) : ℂ) ^ (-(t : ℂ) * Complex.I)‖ =
        ‖∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
          Complex.exp (((-t * Real.log (1 + (x : ℝ) * (y : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I)‖ := by
      have heq : ∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
            (((n : ℤ) + x * y : ℤ) : ℂ) ^ (-(t : ℂ) * Complex.I) =
          (n : ℂ) ^ (-(t : ℂ) * Complex.I) *
            ∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
              Complex.exp (((-t * Real.log (1 + (x : ℝ) * (y : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y hy => hfactor x hx y hy
      rw [heq, norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      simp
    rw [hpull]
    -- Compare each term with `eExp (∑_j α_j x^{j+1} y^{j+1})` via `log_one_add_taylor_remainder`
    have hterm_err : ∀ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∀ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
        ‖Complex.exp (((-t * Real.log (1 + (x : ℝ) * (y : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I) -
          eExp (∑ j : Fin k, α j * ((x : ℝ) ^ ((j : ℕ) + 1) * (y : ℝ) ^ ((j : ℕ) + 1)))‖ ≤
        t * ((P : ℝ) ^ 2 / (M : ℝ)) ^ (k + 1) := by
      intro x hx y hy
      set u : ℝ := (x : ℝ) * (y : ℝ) / (n : ℝ)
      have hu0 : 0 ≤ u := by
        have hx0 : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hx).1
        have hy0 : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hy).1
        positivity
      have hu_le_P2M : u ≤ (P : ℝ) ^ 2 / (M : ℝ) := by
        have hxP : (x : ℝ) ≤ (P : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hx).2.le
        have hyP : (y : ℝ) ≤ (P : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hy).2.le
        have hx0 : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hx).1
        have hy0 : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hy).1
        calc (x : ℝ) * (y : ℝ) / (n : ℝ)
            ≤ (P : ℝ) * (P : ℝ) / (M : ℝ) :=
              div_le_div₀ (by positivity) (mul_le_mul hxP hyP hy0 hP_pos.le) (by positivity) (by exact_mod_cast hn1.le)
          _ = (P : ℝ) ^ 2 / (M : ℝ) := by rw [sq]
      have hu1 : u ≤ 1 / 2 := hu_le_P2M.trans (by rw [div_le_iff₀ (by positivity)]; linarith)
      have heExp_eq : eExp (∑ j : Fin k, α j * ((x : ℝ) ^ ((j : ℕ) + 1) * (y : ℝ) ^ ((j : ℕ) + 1))) =
          Complex.exp (((-t * ∑ j : Fin k, (-1 : ℝ) ^ (j : ℕ) / ((j : ℕ) + 1 : ℝ) * u ^ ((j : ℕ) + 1) : ℝ) : ℂ) * Complex.I) := by
        unfold eExp; congr 1
        have hphase : 2 * Real.pi * ∑ j : Fin k, α j * ((x : ℝ) ^ ((j : ℕ) + 1) * (y : ℝ) ^ ((j : ℕ) + 1)) =
            -t * ∑ j : Fin k, (-1 : ℝ) ^ (j : ℕ) / ((j : ℕ) + 1 : ℝ) * u ^ ((j : ℕ) + 1) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [α, u, div_pow, mul_pow, pow_succ]
          have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
          have hj0 : ((j : ℕ) + 1 : ℝ) ≠ 0 := by positivity
          have hn0 : (n : ℝ) ^ ((j : ℕ) + 1) ≠ 0 := by positivity
          field_simp [hpi0, hj0, hn0]
        have : 2 * (Real.pi : ℂ) * Complex.I *
            ((∑ j : Fin k, α j * ((x : ℝ) ^ ((j : ℕ) + 1) * (y : ℝ) ^ ((j : ℕ) + 1)) : ℝ) : ℂ) =
            (((2 * Real.pi * ∑ j : Fin k, α j * ((x : ℝ) ^ ((j : ℕ) + 1) * (y : ℝ) ^ ((j : ℕ) + 1)) : ℝ) : ℂ)) * Complex.I := by
          push_cast; ring
        rw [this, hphase]
      rw [heExp_eq]
      calc ‖Complex.exp (((-t * Real.log (1 + u) : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((-t * ∑ j : Fin k, (-1 : ℝ) ^ (j : ℕ) / ((j : ℕ) + 1 : ℝ) * u ^ ((j : ℕ) + 1) : ℝ) : ℂ) * Complex.I)‖
          ≤ |-t * Real.log (1 + u) - (-t * ∑ j : Fin k, (-1 : ℝ) ^ (j : ℕ) / ((j : ℕ) + 1 : ℝ) * u ^ ((j : ℕ) + 1))| :=
            norm_exp_I_sub_exp_I_le _ _
        _ = t * |Real.log (1 + u) - ∑ j : Fin k, (-1 : ℝ) ^ (j : ℕ) / ((j : ℕ) + 1 : ℝ) * u ^ ((j : ℕ) + 1)| := by
            rw [← mul_sub, abs_mul, abs_neg, abs_of_pos (by linarith)]
        _ ≤ t * (u ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (log_one_add_taylor_remainder k hu0 hu1) (by linarith)
        _ ≤ t * u ^ (k + 1) := by
            gcongr; exact div_le_self (pow_nonneg hu0 _) (by exact_mod_cast (by omega : 1 ≤ k + 1))
        _ ≤ t * ((P : ℝ) ^ 2 / (M : ℝ)) ^ (k + 1) := by
            gcongr
    -- Bound the Taylor error `t * (P^2 / M)^(k+1) ≤ exp(-(1/10^9) * (log M)^3 / (log t)^2)`
    have htaylor_le : t * ((P : ℝ) ^ 2 / (M : ℝ)) ^ (k + 1) ≤
        Real.exp (-(1 : ℝ) / 10 ^ 9 * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)) := by
      have hP2M : (P : ℝ) ^ 2 / (M : ℝ) ≤ (M : ℝ) ^ (-(1 : ℝ) / 5) := by
        have h1 : (P : ℝ) ^ 2 ≤ (M : ℝ) ^ ((4 : ℝ) / 5) := by
          calc (P : ℝ) ^ 2 ≤ ((M : ℝ) ^ ((2 : ℝ) / 5)) ^ 2 := pow_le_pow_left₀ hP_pos.le hP_le 2
            _ = (M : ℝ) ^ ((4 : ℝ) / 5) := by
                rw [← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul (by positivity)]; norm_num
        calc (P : ℝ) ^ 2 / (M : ℝ) ≤ (M : ℝ) ^ ((4 : ℝ) / 5) / (M : ℝ) ^ (1 : ℝ) := by
              rw [Real.rpow_one]; exact div_le_div_of_nonneg_right h1 (by positivity)
          _ = (M : ℝ) ^ (-(1 : ℝ) / 5) := by rw [← Real.rpow_sub (by positivity)]; norm_num
      have ht_le_Mr : t ≤ (M : ℝ) ^ r := by
        rw [← Real.exp_log (by linarith : 0 < t), ← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
        apply Real.exp_le_exp.mpr
        have hr_ge : Real.log t / Real.log (M : ℝ) ≤ (r : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
        have := (div_le_iff₀ hlogM_pos).mp hr_ge
        linarith
      calc t * ((P : ℝ) ^ 2 / (M : ℝ)) ^ (k + 1)
          ≤ (M : ℝ) ^ r * ((M : ℝ) ^ (-(1 : ℝ) / 5)) ^ (k + 1) :=
            mul_le_mul ht_le_Mr (pow_le_pow_left₀ (by positivity) hP2M _) (by positivity) (by positivity)
        _ = (M : ℝ) ^ ((r : ℝ) - ((k + 1 : ℕ) : ℝ) / 5) := by
            rw [← Real.rpow_natCast (M : ℝ) r, ← Real.rpow_natCast ((M : ℝ) ^ _),
              ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
            congr 1; ring
        _ ≤ (M : ℝ) ^ (-(1 : ℝ) / 5) := by
            apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM)
            have hk_r : (k : ℝ) = 6 * (r : ℝ) := by dsimp [k]; push_cast; ring
            have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (le_max_left 2 ⌈Real.log t / Real.log (M : ℝ)⌉₊)
            push_cast; linarith
        _ = Real.exp (-(1 : ℝ) / 5 * Real.log (M : ℝ)) := by
            rw [Real.rpow_def_of_pos (by positivity)]; congr 1; ring
        _ ≤ Real.exp (-(1 : ℝ) / 10 ^ 9 * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)) := by
            apply Real.exp_le_exp.mpr
            have hle : (Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2 ≤ Real.log (M : ℝ) := by
              rw [div_le_iff₀ (sq_pos_of_pos hlogt_pos)]
              have hsq : (Real.log (M : ℝ)) ^ 2 ≤ (Real.log t) ^ 2 := by nlinarith
              calc (Real.log (M : ℝ)) ^ 3 = Real.log (M : ℝ) * (Real.log (M : ℝ)) ^ 2 := by ring
                _ ≤ Real.log (M : ℝ) * (Real.log t) ^ 2 := mul_le_mul_of_nonneg_left hsq hlogM_pos.le
            linarith
    have hbil := bilinear_zeta_phase_bound ht hM hMt hregime hn1 hn2
    have hcardP : (Finset.Ico (0 : ℤ) (P : ℤ)).card = P := by simp
    have htri : ‖∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
          Complex.exp (((-t * Real.log (1 + (x : ℝ) * (y : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I)‖ ≤
        ‖bilinearExpSum k P α‖ + (P : ℝ) ^ 2 * (t * ((P : ℝ) ^ 2 / (M : ℝ)) ^ (k + 1)) := by
      have hdiff : (∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
            Complex.exp (((-t * Real.log (1 + (x : ℝ) * (y : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I)) -
          bilinearExpSum k P α =
          ∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
            (Complex.exp (((-t * Real.log (1 + (x : ℝ) * (y : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I) -
              eExp (∑ j : Fin k, α j * ((x : ℝ) ^ ((j : ℕ) + 1) * (y : ℝ) ^ ((j : ℕ) + 1)))) := by
        unfold bilinearExpSum; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_sub_distrib]
      have hsub_le : ‖(∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
            Complex.exp (((-t * Real.log (1 + (x : ℝ) * (y : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I)) -
          bilinearExpSum k P α‖ ≤ (P : ℝ) ^ 2 * (t * ((P : ℝ) ^ 2 / (M : ℝ)) ^ (k + 1)) := by
        rw [hdiff]
        calc ‖∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ), _‖
            ≤ ∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
                ‖Complex.exp (((-t * Real.log (1 + (x : ℝ) * (y : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I) -
                  eExp (∑ j : Fin k, α j * ((x : ℝ) ^ ((j : ℕ) + 1) * (y : ℝ) ^ ((j : ℕ) + 1)))‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => norm_sum_le _ _)
          _ ≤ ∑ _x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ _y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
                (t * ((P : ℝ) ^ 2 / (M : ℝ)) ^ (k + 1)) :=
              Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hterm_err x hx y hy
          _ = (P : ℝ) ^ 2 * (t * ((P : ℝ) ^ 2 / (M : ℝ)) ^ (k + 1)) := by simp [hcardP, sq, mul_assoc]
      have := norm_le_norm_sub_add
        (∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
          Complex.exp (((-t * Real.log (1 + (x : ℝ) * (y : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I))
        (bilinearExpSum k P α)
      linarith
    have hbil' : ‖bilinearExpSum k P α‖ ≤
        Real.exp 20 * (P : ℝ) ^ 2 *
          Real.exp (-(1 : ℝ) / 10 ^ 9 * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)) := hbil
    calc ‖∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
            Complex.exp (((-t * Real.log (1 + (x : ℝ) * (y : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I)‖
        ≤ ‖bilinearExpSum k P α‖ + (P : ℝ) ^ 2 * (t * ((P : ℝ) ^ 2 / (M : ℝ)) ^ (k + 1)) := htri
      _ ≤ Real.exp 20 * (P : ℝ) ^ 2 *
            Real.exp (-(1 : ℝ) / 10 ^ 9 * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)) +
          (P : ℝ) ^ 2 * Real.exp (-(1 : ℝ) / 10 ^ 9 * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)) := by
          gcongr
      _ = (Real.exp 20 + 1) * (P : ℝ) ^ 2 *
            Real.exp (-(1 : ℝ) / 10 ^ 9 * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)) := by ring
  -- Combine `havg`, `hinner_n`, and `2 * P^2 ≤ 2 * M^(4/5) ≤ 2 * M * exp(-(1/5) * log M)`
  have h2P2 : 2 * (P : ℝ) ^ 2 ≤ 2 * (M : ℝ) *
      Real.exp (-(1 : ℝ) / 10 ^ 9 * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)) := by
    have h1 : (P : ℝ) ^ 2 ≤ (M : ℝ) * Real.exp (-(1 : ℝ) / 5 * Real.log (M : ℝ)) := by
      calc (P : ℝ) ^ 2 ≤ ((M : ℝ) ^ ((2 : ℝ) / 5)) ^ 2 := pow_le_pow_left₀ hP_pos.le hP_le 2
        _ = (M : ℝ) ^ ((4 : ℝ) / 5) := by
            rw [← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul (by positivity)]; norm_num
        _ = (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 5) := by
            conv_rhs => lhs; rw [← Real.rpow_one (M : ℝ)]
            rw [← Real.rpow_add (by positivity)]; norm_num
        _ = (M : ℝ) * Real.exp (-(1 : ℝ) / 5 * Real.log (M : ℝ)) := by
            rw [Real.rpow_def_of_pos (by positivity)]; congr 2; ring
    have h2 : Real.exp (-(1 : ℝ) / 5 * Real.log (M : ℝ)) ≤
        Real.exp (-(1 : ℝ) / 10 ^ 9 * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)) := by
      apply Real.exp_le_exp.mpr
      have hlogM_le : Real.log (M : ℝ) ≤ Real.log t := Real.log_le_log (by positivity) hMt
      have hsq_le : (Real.log (M : ℝ)) ^ 2 ≤ (Real.log t) ^ 2 := by nlinarith [hlogM_pos]
      have hle : (Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2 ≤ Real.log (M : ℝ) := by
        rw [div_le_iff₀ (sq_pos_of_pos hlogt_pos)]
        have : (Real.log (M : ℝ)) ^ 3 = Real.log (M : ℝ) * (Real.log (M : ℝ)) ^ 2 := by ring
        nlinarith [hlogM_pos]
      linarith
    nlinarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
  have hcard_Ioc : ((Finset.Ioc M M').card : ℝ) ≤ (M : ℝ) := by
    rw [Nat.card_Ioc]; exact_mod_cast (by omega : M' - M ≤ M)
  have hconst21 : 2 + (Real.exp 20 + 1) ≤ Real.exp 21 := by
    have h1 : Real.exp 21 = Real.exp 20 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3 : (3 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
    nlinarith
  calc ‖∑ n ∈ Finset.Ioc M M', (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖
      ≤ 2 * (P : ℝ) ^ 2 + (1 / (P : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M M',
          ‖∑ x ∈ Finset.Ico (0 : ℤ) (P : ℤ), ∑ y ∈ Finset.Ico (0 : ℤ) (P : ℤ),
            (((n : ℤ) + x * y : ℤ) : ℂ) ^ (-(t : ℂ) * Complex.I)‖ := havg
    _ ≤ 2 * (M : ℝ) * Real.exp (-(1 : ℝ) / 10 ^ 9 * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)) +
        (1 / (P : ℝ) ^ 2) * (((Finset.Ioc M M').card : ℝ) *
          ((Real.exp 20 + 1) * (P : ℝ) ^ 2 *
            Real.exp (-(1 : ℝ) / 10 ^ 9 * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)))) := by
        gcongr
        calc ∑ n ∈ Finset.Ioc M M', ‖_‖
            ≤ ∑ _n ∈ Finset.Ioc M M', ((Real.exp 20 + 1) * (P : ℝ) ^ 2 *
                Real.exp (-(1 : ℝ) / 10 ^ 9 * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2))) :=
              Finset.sum_le_sum hinner_n
          _ = ((Finset.Ioc M M').card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = 2 * (M : ℝ) * Real.exp (-(1 : ℝ) / 10 ^ 9 * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)) +
        ((Finset.Ioc M M').card : ℝ) * (Real.exp 20 + 1) *
          Real.exp (-(1 : ℝ) / 10 ^ 9 * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)) := by
        have hP2_ne : (P : ℝ) ^ 2 ≠ 0 := by positivity
        field_simp [hP2_ne]
    _ ≤ 2 * (M : ℝ) * Real.exp (-(1 : ℝ) / 10 ^ 9 * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)) +
        (M : ℝ) * (Real.exp 20 + 1) *
          Real.exp (-(1 : ℝ) / 10 ^ 9 * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)) := by gcongr
    _ = (2 + (Real.exp 20 + 1)) * (M : ℝ) *
          Real.exp (-(1 : ℝ) / 10 ^ 9 * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)) := by ring
    _ ≤ Real.exp 21 * (M : ℝ) *
          Real.exp (-(1 : ℝ) / 10 ^ 9 * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)) := by gcongr
    _ = Real.exp 21 * (M : ℝ) *
          Real.exp (-(1 / 10 ^ 9 : ℝ) * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)) := by
        congr 2; ring

/-!
## Section 4: Richert's Bound for `riemannZeta`
-/

/-- Elementary bound for the cubic exponential sum `∑_{m < N} exp(-α m^3) ≤ 2 α^(-1/3) + 5`. -/
private lemma sum_exp_neg_cube_le (α : ℝ) (hα : 0 < α) (N : ℕ) :
    ∑ m ∈ Finset.range N, Real.exp (-α * (m : ℝ) ^ 3) ≤
      2 * α ^ (-(1 : ℝ) / 3) + 5 := by
  set L : ℕ := ⌈α ^ (-(1 : ℝ) / 3)⌉₊ + 1
  have hL_ge1 : 1 ≤ L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL_ge : α ^ (-(1 : ℝ) / 3) ≤ (L : ℝ) := by
    calc α ^ (-(1 : ℝ) / 3) ≤ (⌈α ^ (-(1 : ℝ) / 3)⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (L : ℝ) := by exact_mod_cast (by omega : ⌈α ^ (-(1 : ℝ) / 3)⌉₊ ≤ L)
  have hL_le : (L : ℝ) ≤ α ^ (-(1 : ℝ) / 3) + 2 := by
    have hlt : (⌈α ^ (-(1 : ℝ) / 3)⌉₊ : ℝ) < α ^ (-(1 : ℝ) / 3) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have : (L : ℝ) = (⌈α ^ (-(1 : ℝ) / 3)⌉₊ : ℝ) + 1 := by simp only [L, Nat.cast_add, Nat.cast_one]
    linarith
  have hαL3 : 1 ≤ α * (L : ℝ) ^ 3 := by
    have h1 : (α ^ (-(1 : ℝ) / 3)) ^ 3 ≤ (L : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hL_ge 3
    have h2 : (α ^ (-(1 : ℝ) / 3)) ^ 3 = α⁻¹ := by
      rw [← Real.rpow_natCast (α ^ _), ← Real.rpow_mul hα.le]
      norm_num; exact Real.rpow_neg_one α
    rw [h2] at h1
    calc (1 : ℝ) = α * α⁻¹ := (mul_inv_cancel₀ hα.ne').symm
      _ ≤ α * (L : ℝ) ^ 3 := mul_le_mul_of_nonneg_left h1 hα.le
  -- Split `Finset.range N` into `m < L` and `m ≥ L`
  have hsplit : ∑ m ∈ Finset.range N, Real.exp (-α * (m : ℝ) ^ 3) =
      (∑ m ∈ (Finset.range N).filter (fun m => m < L), Real.exp (-α * (m : ℝ) ^ 3)) +
      (∑ m ∈ (Finset.range N).filter (fun m => ¬ m < L), Real.exp (-α * (m : ℝ) ^ 3)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hpart1 : ∑ m ∈ (Finset.range N).filter (fun m => m < L), Real.exp (-α * (m : ℝ) ^ 3) ≤ (L : ℝ) := by
    calc ∑ m ∈ (Finset.range N).filter (fun m => m < L), Real.exp (-α * (m : ℝ) ^ 3)
        ≤ ∑ _m ∈ (Finset.range N).filter (fun m => m < L), (1 : ℝ) := by
          refine Finset.sum_le_sum fun m _ => Real.exp_le_one_iff.mpr (by nlinarith [pow_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) 3])
      _ = (((Finset.range N).filter (fun m => m < L)).card : ℝ) := by simp
      _ ≤ ((Finset.range L).card : ℝ) := by
          exact_mod_cast Finset.card_le_card fun m hm => Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
      _ = (L : ℝ) := by simp
  set r : ℝ := Real.exp (-1 / (L : ℝ))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_lt_zero.mpr (by positivity))
  have h1_sub_r : 1 / ((L : ℝ) + 1) ≤ 1 - r := by
    have hexp_ge : 1 + 1 / (L : ℝ) ≤ Real.exp (1 / (L : ℝ)) := by linarith [Real.add_one_le_exp (1 / (L : ℝ))]
    have hr_inv : r = (Real.exp (1 / (L : ℝ)))⁻¹ := by
      simp only [r, ← Real.exp_neg, neg_div]
    have hr_le : r ≤ 1 / (1 + 1 / (L : ℝ)) := by
      rw [hr_inv, one_div (1 + 1 / (L : ℝ))]
      exact inv_anti₀ (by positivity) hexp_ge
    have hsimp : 1 - 1 / (1 + 1 / (L : ℝ)) = 1 / ((L : ℝ) + 1) := by
      have hL0 : (L : ℝ) ≠ 0 := hL_pos.ne'
      have hL1 : (L : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hL0, hL1]; ring
    linarith
  have hpart2 : ∑ m ∈ (Finset.range N).filter (fun m => ¬ m < L), Real.exp (-α * (m : ℝ) ^ 3) ≤ (L : ℝ) + 1 := by
    have hterm : ∀ m ∈ (Finset.range N).filter (fun m => ¬ m < L),
        Real.exp (-α * (m : ℝ) ^ 3) ≤ r ^ m := by
      intro m hm
      have hmL : (L : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by have := (Finset.mem_filter.mp hm).2; omega : L ≤ m)
      have hrm : r ^ m = Real.exp (-(m : ℝ) / (L : ℝ)) := by
        simp only [r, ← Real.exp_nat_mul]; congr 1; ring
      rw [hrm]
      apply Real.exp_le_exp.mpr
      have h1 : (m : ℝ) / (L : ℝ) ≤ α * (m : ℝ) ^ 3 := by
        rw [div_le_iff₀ hL_pos]
        have hmL2 : (L : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith
        have h3 : (m : ℝ) * (α * (L : ℝ) ^ 3) ≤ α * (m : ℝ) ^ 3 * (L : ℝ) := by
          have : (L : ℝ) ^ 2 * (m : ℝ) * (L : ℝ) ≤ (m : ℝ) ^ 2 * (m : ℝ) * (L : ℝ) := by
            have : (0 : ℝ) ≤ (m : ℝ) * (L : ℝ) := by positivity
            nlinarith
          nlinarith [hα]
        nlinarith [hαL3]
      rw [neg_div]; linarith
    calc ∑ m ∈ (Finset.range N).filter (fun m => ¬ m < L), Real.exp (-α * (m : ℝ) ^ 3)
        ≤ ∑ m ∈ (Finset.range N).filter (fun m => ¬ m < L), r ^ m := Finset.sum_le_sum hterm
      _ ≤ ∑ m ∈ Finset.range N, r ^ m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => pow_nonneg hr_pos.le _
      _ = (r ^ N - 1) / (r - 1) := geom_sum_eq hr_lt1.ne N
      _ = (1 - r ^ N) / (1 - r) := by
          have : r - 1 ≠ 0 := by linarith
          have : 1 - r ≠ 0 := by linarith
          field_simp; ring
      _ ≤ 1 / (1 - r) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le N]) (by linarith)
      _ ≤ 1 / (1 / ((L : ℝ) + 1)) := one_div_le_one_div_of_le (by positivity) h1_sub_r
      _ = (L : ℝ) + 1 := by rw [one_div_one_div]
  linarith

set_option maxHeartbeats 800000 in
/-- **Richert's Vinogradov–Korobov bound for `riemannZeta`** (0 axioms):
there exist absolute constants `A > 0` and `B > 0` such that for all `1/2 ≤ σ ≤ 2` and `3 ≤ |t|`,
`‖ζ(σ + it)‖ ≤ A * |t| ^ (B * max(1 - σ, 0)^(3/2)) * (log |t|)^(2/3)`. -/
theorem norm_riemannZeta_richert :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (σ t : ℝ), 1 / 2 ≤ σ → σ ≤ 2 → 3 ≤ |t| →
        ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          A * |t| ^ (B * (max (1 - σ) 0) ^ ((3 : ℝ) / 2)) * (Real.log |t|) ^ ((2 : ℝ) / 3) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hdyad⟩ := vinogradov_dyadic_sum_bound
  set B : ℝ := 2 / (3 ^ ((3 : ℝ) / 2) * (c₁ / 2) ^ ((1 : ℝ) / 2))
  have hB_pos : 0 < B := by positivity
  set α₀ : ℝ := (c₁ / 2) * (Real.log 2) ^ 3
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα₀_pos : 0 < α₀ := by positivity
  set A : ℝ := 2 * C₁ * (2 * α₀ ^ (-(1 : ℝ) / 3) + 5) + (8 + 240 * Real.pi)
  have hA_pos : 0 < A := by positivity
  refine ⟨A, B, hA_pos, hB_pos, ?_⟩
  -- First prove for `3 ≤ t` (then reduce `t ≤ -3` via `riemannZeta_conj`)
  have hpos : ∀ (σ t : ℝ), 1 / 2 ≤ σ → σ ≤ 2 → 3 ≤ t →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        A * t ^ (B * (max (1 - σ) 0) ^ ((3 : ℝ) / 2)) * (Real.log t) ^ ((2 : ℝ) / 3) := by
    intro σ t hσ1 hσ2 ht
    set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have hs_re : s.re = σ := by simp [s]
    have hs_im : s.im = t := by simp [s]
    have ht_pos : 0 < t := by linarith
    have hlogt_ge1 : 1 ≤ Real.log t := by
      rw [Real.le_log_iff_exp_le ht_pos]
      linarith [Real.exp_one_lt_d9]
    have hlogt_pos : 0 < Real.log t := by linarith
    set η : ℝ := max (1 - σ) 0
    have hη_nn : 0 ≤ η := le_max_right _ _
    have h1_sub_σ_le_η : 1 - σ ≤ η := le_max_left _ _
    set N : ℕ := ⌊t ^ 2⌋₊
    have hN_ge9 : 9 ≤ N := by
      rw [Nat.le_floor_iff (by positivity)]
      push_cast; nlinarith
    have hN_le : (N : ℝ) ≤ t ^ 2 := Nat.floor_le (by positivity)
    have hN1_gt : t ^ 2 < (N : ℝ) + 1 := Nat.lt_floor_add_one (t ^ 2)
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    -- Step 1: Euler–Maclaurin tail `‖ζ(s) - ∑_{n=1}^N n^{-s}‖ ≤ 7`
    have htail : ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤ 7 := by
      have hem := Goldbach.norm_riemannZeta_sub_partial_le N (by rw [hs_re]; linarith) (by rw [hs_im]; linarith)
      rw [hs_re, hs_im, abs_of_pos ht_pos] at hem
      have hN1_neg_σ : ((N : ℝ) + 1) ^ (-σ) ≤ 1 / t := by
        calc ((N : ℝ) + 1) ^ (-σ)
            ≤ ((N : ℝ) + 1) ^ (-(1 : ℝ) / 2) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ ≤ (t ^ 2) ^ (-(1 : ℝ) / 2) := by
              rw [neg_div, Real.rpow_neg hN1_pos.le, Real.rpow_neg (by positivity)]
              exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hN1_gt.le (by norm_num))
          _ = 1 / t := by
              rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht_pos.le,
                show ((2 : ℕ) : ℝ) * (-(1 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one, one_div]
      have hterm1 : ((N : ℝ) + 1) ^ (-σ) ≤ 1 := hN1_neg_σ.trans (by rw [div_le_one ht_pos]; linarith)
      have hterm2 : ((N : ℝ) + 1) ^ (1 - σ) / t ≤ 2 := by
        have hN1_le_2t2 : (N : ℝ) + 1 ≤ 2 * t ^ 2 := by nlinarith
        have hnum : ((N : ℝ) + 1) ^ (1 - σ) ≤ 2 * t := by
          calc ((N : ℝ) + 1) ^ (1 - σ)
              ≤ ((N : ℝ) + 1) ^ ((1 : ℝ) / 2) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            _ ≤ (2 * t ^ 2) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow hN1_pos.le hN1_le_2t2 (by norm_num)
            _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * (t ^ 2) ^ ((1 : ℝ) / 2) := Real.mul_rpow (by norm_num) (by positivity)
            _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * t := by
                congr 1; rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht_pos.le]; norm_num
            _ ≤ 2 * t := by
                gcongr
                calc (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ = 2 := Real.rpow_one 2
        exact (div_le_iff₀ ht_pos).mpr (by linarith)
      have hterm3 : ‖s‖ / σ * ((N : ℝ) + 1) ^ (-σ) ≤ 4 := by
        have hs_norm : ‖s‖ ≤ 2 * t := by
          calc ‖s‖ ≤ ‖(σ : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |σ| + |t| := by simp [Complex.norm_real]
            _ = σ + t := by rw [abs_of_pos (by linarith), abs_of_pos ht_pos]
            _ ≤ 2 * t := by linarith
        calc ‖s‖ / σ * ((N : ℝ) + 1) ^ (-σ)
            ≤ (2 * t) / (1 / 2) * (1 / t) := by gcongr
          _ = 4 := by field_simp [ht_pos.ne']; ring
      linarith
    -- Step 2: Dyadic decomposition of `∑_{n ∈ Icc 1 N} n^{-s}`
    set K : ℕ := Nat.log 2 N + 1
    have hN_lt_2K : N < 2 ^ K := Nat.lt_pow_succ_log_self (by norm_num) N
    have hdyad_split : ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) =
        (1 : ℂ) + ∑ m ∈ Finset.range K,
          ∑ n ∈ Finset.Ioc (2 ^ m) (min (2 ^ (m + 1)) N), (n : ℂ) ^ (-s) := by
      have hbiUnion : Finset.Icc 1 N =
          insert 1 ((Finset.range K).biUnion (fun m => Finset.Ioc (2 ^ m) (min (2 ^ (m + 1)) N))) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ioc]
        constructor
        · rintro ⟨hn1, hnN⟩
          by_cases h1 : n = 1
          · exact Or.inl h1
          · right
            have hn2 : 2 ≤ n := by omega
            set m := Nat.log 2 (n - 1)
            refine ⟨m, ?_, ?_, ?_⟩
            · have hml : m ≤ Nat.log 2 N := Nat.log_mono_right (by omega)
              omega
            · have : 2 ^ m ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
              omega
            · exact le_min (by have hlt : n - 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n - 1); omega) hnN
        · rintro (rfl | ⟨m, _, hlo, hhi⟩)
          · exact ⟨le_rfl, by omega⟩
          · have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
            exact ⟨by omega, (le_min_iff.mp hhi).2⟩
      have hdisj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ)
          (fun m => Finset.Ioc (2 ^ m) (min (2 ^ (m + 1)) N)) := by
        intro m1 _ m2 _ hne
        exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
          simp only [Finset.mem_Ioc] at hx1 hx2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : 2 ^ (m1 + 1) ≤ 2 ^ m2 := Nat.pow_le_pow_right (by norm_num) (by omega)
            have := (le_min_iff.mp hx1.2).1
            omega
          · have : 2 ^ (m2 + 1) ≤ 2 ^ m1 := Nat.pow_le_pow_right (by norm_num) (by omega)
            have := (le_min_iff.mp hx2.2).1
            omega
      have h1_not_in : (1 : ℕ) ∉ (Finset.range K).biUnion (fun m => Finset.Ioc (2 ^ m) (min (2 ^ (m + 1)) N)) := by
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ioc, not_exists, not_and]
        intro m _ hgt
        have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
        omega
      rw [hbiUnion, Finset.sum_insert h1_not_in, Finset.sum_biUnion hdisj]
      simp
    -- Step 3: Bound each dyadic block `m ∈ range K`, split into `2^m ≤ t` and `t < 2^m`
    have hblock_small : ∀ m ∈ (Finset.range K).filter (fun m => ((2 ^ m : ℕ) : ℝ) ≤ t),
        ‖∑ n ∈ Finset.Ioc (2 ^ m) (min (2 ^ (m + 1)) N), (n : ℂ) ^ (-s)‖ ≤
          2 * C₁ * t ^ (B * η ^ ((3 : ℝ) / 2)) * Real.exp (-(α₀ / (Real.log t) ^ 2) * (m : ℝ) ^ 3) := by
      intro m hm
      have hMt : ((2 ^ m : ℕ) : ℝ) ≤ t := (Finset.mem_filter.mp hm).2
      set M : ℕ := 2 ^ m
      set M' : ℕ := min (2 ^ (m + 1)) N
      by_cases hMN : M ≤ M'
      swap
      · have hemp : Finset.Ioc M M' = ∅ := Finset.Ioc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty, norm_zero]; positivity
      have hM1 : 1 ≤ M := Nat.one_le_pow m 2 (by norm_num)
      have hM'2 : M' ≤ 2 * M := by
        calc M' ≤ 2 ^ (m + 1) := min_le_left _ _
          _ = 2 * M := by simp only [M, pow_succ]; ring
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have habel := abel_summation_Ioc hM1 hMN (σ := σ) (t := t)
        (B := C₁ * (M : ℝ) * Real.exp (-c₁ * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)))
        (by linarith) (by positivity)
        (fun K' hK' => by
          have ⟨hMK', hK'M'⟩ := Finset.mem_Ioc.mp hK'
          exact hdyad M K' t ht hM1 hMt hMK'.le (hK'M'.trans hM'2))
      -- Cubic AM–GM: `η * log M ≤ (c₁ / 2) * (log M)^3 / (log t)^2 + B * η^(3/2) * log t`
      have hamgm : η * Real.log (M : ℝ) ≤
          (c₁ / 2) * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2) + B * η ^ ((3 : ℝ) / 2) * Real.log t := by
        set x : ℝ := (c₁ / 2) ^ ((1 : ℝ) / 3) * Real.log (M : ℝ) / (Real.log t) ^ ((2 : ℝ) / 3)
        set y : ℝ := (η / (3 * (c₁ / 2) ^ ((1 : ℝ) / 3))) ^ ((1 : ℝ) / 2) * (Real.log t) ^ ((1 : ℝ) / 3)
        have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
        have hx_nn : 0 ≤ x := by positivity
        have hy_nn : 0 ≤ y := by positivity
        have h3xy2 : 3 * x * y ^ 2 ≤ x ^ 3 + 2 * y ^ 3 := by
          have : x ^ 3 + 2 * y ^ 3 - 3 * x * y ^ 2 = (x - y) ^ 2 * (x + 2 * y) := by ring
          nlinarith [sq_nonneg (x - y)]
        have hlhs_eq : 3 * x * y ^ 2 = η * Real.log (M : ℝ) := by
          have hy2 : y ^ 2 = (η / (3 * (c₁ / 2) ^ ((1 : ℝ) / 3))) * (Real.log t) ^ ((2 : ℝ) / 3) := by
            simp only [y, mul_pow]
            rw [← Real.rpow_natCast (_ ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul (by positivity),
              ← Real.rpow_natCast ((Real.log t) ^ _) 2, ← Real.rpow_mul hlogt_pos.le]
            norm_num
          rw [hy2]
          have h1 : (c₁ / 2) ^ ((1 : ℝ) / 3) ≠ 0 := by positivity
          have h2 : (Real.log t) ^ ((2 : ℝ) / 3) ≠ 0 := by positivity
          dsimp [x]; field_simp [h1, h2]
        have hx3_eq : x ^ 3 = (c₁ / 2) * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2) := by
          simp only [x, div_pow, mul_pow]
          rw [← Real.rpow_natCast ((c₁ / 2) ^ _) 3, ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast ((Real.log t) ^ _) 3, ← Real.rpow_mul hlogt_pos.le]
          norm_num; ring
        have h2y3_eq : 2 * y ^ 3 = B * η ^ ((3 : ℝ) / 2) * Real.log t := by
          simp only [y, mul_pow]
          rw [← Real.rpow_natCast (_ ^ ((1 : ℝ) / 2)) 3, ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast ((Real.log t) ^ _) 3, ← Real.rpow_mul hlogt_pos.le]
          norm_num
          rw [Real.div_rpow hη_nn (by positivity), Real.mul_rpow (by norm_num) (by positivity),
            ← Real.rpow_mul (by positivity)]
          norm_num
          dsimp [B]; ring
        linarith
      have hlogM_eq : Real.log (M : ℝ) = (m : ℝ) * Real.log 2 := by
        simp only [M, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      have hexp_comb : (M : ℝ) ^ (-σ) * ((M : ℝ) * Real.exp (-c₁ * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2))) ≤
          t ^ (B * η ^ ((3 : ℝ) / 2)) * Real.exp (-(α₀ / (Real.log t) ^ 2) * (m : ℝ) ^ 3) := by
        have hM1s : (M : ℝ) ^ (-σ) * (M : ℝ) = (M : ℝ) ^ (1 - σ) := by
          conv_lhs => rhs; rw [← Real.rpow_one (M : ℝ)]
          rw [← Real.rpow_add hM_pos]; congr 1; ring
        have hMη : (M : ℝ) ^ (1 - σ) ≤ Real.exp (η * Real.log (M : ℝ)) := by
          calc (M : ℝ) ^ (1 - σ) ≤ (M : ℝ) ^ η := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM1) h1_sub_σ_le_η
            _ = Real.exp (η * Real.log (M : ℝ)) := by rw [Real.rpow_def_of_pos hM_pos]; ring_nf
        rw [← mul_assoc, hM1s]
        calc (M : ℝ) ^ (1 - σ) * Real.exp (-c₁ * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2))
            ≤ Real.exp (η * Real.log (M : ℝ)) * Real.exp (-c₁ * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)) := by gcongr
          _ = Real.exp (η * Real.log (M : ℝ) + -c₁ * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (B * η ^ ((3 : ℝ) / 2) * Real.log t + -(c₁ / 2) * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp (B * η ^ ((3 : ℝ) / 2) * Real.log t) *
                Real.exp (-(c₁ / 2) * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)) := Real.exp_add _ _
          _ = t ^ (B * η ^ ((3 : ℝ) / 2)) * Real.exp (-(α₀ / (Real.log t) ^ 2) * (m : ℝ) ^ 3) := by
              congr 1
              · rw [Real.rpow_def_of_pos ht_pos]; congr 1; ring
              · rw [hlogM_eq, mul_pow]; dsimp [α₀]; congr 1; ring
      have hsum_eq : ∑ n ∈ Finset.Ioc M M', (n : ℂ) ^ (-s) =
          ∑ n ∈ Finset.Ioc M M', (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) := rfl
      rw [hsum_eq]
      calc ‖∑ n ∈ Finset.Ioc M M', (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖
          ≤ 2 * (M : ℝ) ^ (-σ) * (C₁ * (M : ℝ) * Real.exp (-c₁ * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2))) := habel
        _ = 2 * C₁ * ((M : ℝ) ^ (-σ) * ((M : ℝ) * Real.exp (-c₁ * ((Real.log (M : ℝ)) ^ 3 / (Real.log t) ^ 2)))) := by ring
        _ ≤ 2 * C₁ * (t ^ (B * η ^ ((3 : ℝ) / 2)) * Real.exp (-(α₀ / (Real.log t) ^ 2) * (m : ℝ) ^ 3)) := by gcongr
        _ = 2 * C₁ * t ^ (B * η ^ ((3 : ℝ) / 2)) * Real.exp (-(α₀ / (Real.log t) ^ 2) * (m : ℝ) ^ 3) := by ring
    have hsum_small : ∑ m ∈ (Finset.range K).filter (fun m => ((2 ^ m : ℕ) : ℝ) ≤ t),
        ‖∑ n ∈ Finset.Ioc (2 ^ m) (min (2 ^ (m + 1)) N), (n : ℂ) ^ (-s)‖ ≤
        2 * C₁ * (2 * α₀ ^ (-(1 : ℝ) / 3) + 5) * t ^ (B * η ^ ((3 : ℝ) / 2)) * (Real.log t) ^ ((2 : ℝ) / 3) := by
      set α : ℝ := α₀ / (Real.log t) ^ 2
      have hα_pos : 0 < α := by positivity
      have hα_rpow : α ^ (-(1 : ℝ) / 3) = α₀ ^ (-(1 : ℝ) / 3) * (Real.log t) ^ ((2 : ℝ) / 3) := by
        simp only [α]
        rw [Real.div_rpow hα₀_pos.le (sq_nonneg _), ← Real.rpow_natCast (Real.log t) 2,
          ← Real.rpow_mul hlogt_pos.le, div_eq_mul_inv, ← Real.rpow_neg hlogt_pos.le]
        congr 2; ring
      have hlogt_23 : 1 ≤ (Real.log t) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hlogt_ge1 (by norm_num)
      calc ∑ m ∈ (Finset.range K).filter (fun m => ((2 ^ m : ℕ) : ℝ) ≤ t),
              ‖∑ n ∈ Finset.Ioc (2 ^ m) (min (2 ^ (m + 1)) N), (n : ℂ) ^ (-s)‖
          ≤ ∑ m ∈ (Finset.range K).filter (fun m => ((2 ^ m : ℕ) : ℝ) ≤ t),
              (2 * C₁ * t ^ (B * η ^ ((3 : ℝ) / 2)) * Real.exp (-α * (m : ℝ) ^ 3)) := Finset.sum_le_sum hblock_small
        _ ≤ ∑ m ∈ Finset.range K,
              (2 * C₁ * t ^ (B * η ^ ((3 : ℝ) / 2)) * Real.exp (-α * (m : ℝ) ^ 3)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ = 2 * C₁ * t ^ (B * η ^ ((3 : ℝ) / 2)) * ∑ m ∈ Finset.range K, Real.exp (-α * (m : ℝ) ^ 3) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * C₁ * t ^ (B * η ^ ((3 : ℝ) / 2)) * (2 * α ^ (-(1 : ℝ) / 3) + 5) := by
            gcongr; exact sum_exp_neg_cube_le α hα_pos K
        _ = 2 * C₁ * t ^ (B * η ^ ((3 : ℝ) / 2)) * (2 * α₀ ^ (-(1 : ℝ) / 3) * (Real.log t) ^ ((2 : ℝ) / 3) + 5) := by
            rw [hα_rpow]; ring
        _ ≤ 2 * C₁ * t ^ (B * η ^ ((3 : ℝ) / 2)) * ((2 * α₀ ^ (-(1 : ℝ) / 3) + 5) * (Real.log t) ^ ((2 : ℝ) / 3)) := by
            gcongr; nlinarith
        _ = 2 * C₁ * (2 * α₀ ^ (-(1 : ℝ) / 3) + 5) * t ^ (B * η ^ ((3 : ℝ) / 2)) * (Real.log t) ^ ((2 : ℝ) / 3) := by
            ring
    have hblock_large : ∀ m ∈ (Finset.range K).filter (fun m => ¬ ((2 ^ m : ℕ) : ℝ) ≤ t),
        ‖∑ n ∈ Finset.Ioc (2 ^ m) (min (2 ^ (m + 1)) N), (n : ℂ) ^ (-s)‖ ≤
          (40 * Real.pi / t) * ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ m := by
      intro m hm
      have htM : t ≤ ((2 ^ m : ℕ) : ℝ) := le_of_not_ge (Finset.mem_filter.mp hm).2
      set M : ℕ := 2 ^ m
      set M' : ℕ := min (2 ^ (m + 1)) N
      by_cases hMN : M ≤ M'
      swap
      · have hemp : Finset.Ioc M M' = ∅ := Finset.Ioc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty, norm_zero]; positivity
      have hM1 : 1 ≤ M := Nat.one_le_pow m 2 (by norm_num)
      have hM'2 : M' ≤ 2 * M := by
        calc M' ≤ 2 ^ (m + 1) := min_le_left _ _
          _ = 2 * M := by simp only [M, pow_succ]; ring
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have habel := abel_summation_Ioc hM1 hMN (σ := σ) (t := t)
        (B := 20 * Real.pi * (M : ℝ) / t) (by linarith) (by positivity)
        (fun K' hK' => by
          have ⟨hMK', hK'M'⟩ := Finset.mem_Ioc.mp hK'
          exact kusmin_landau_tail ht htM hMK'.le (hK'M'.trans hM'2))
      have hM1s : (M : ℝ) ^ (-σ) * (M : ℝ) ≤ ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ m := by
        have h1 : (M : ℝ) ^ (-σ) * (M : ℝ) = (M : ℝ) ^ (1 - σ) := by
          conv_lhs => rhs; rw [← Real.rpow_one (M : ℝ)]
          rw [← Real.rpow_add hM_pos]; congr 1; ring
        rw [h1]
        calc (M : ℝ) ^ (1 - σ) ≤ (M : ℝ) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM1) (by linarith)
          _ = ((2 : ℝ) ^ m) ^ ((1 : ℝ) / 2) := by simp only [M, Nat.cast_pow, Nat.cast_ofNat]
          _ = ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ m := by
              rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast ((2 : ℝ) ^ _) m, ← Real.rpow_mul (by norm_num), mul_comm]
      have hsum_eq : ∑ n ∈ Finset.Ioc M M', (n : ℂ) ^ (-s) =
          ∑ n ∈ Finset.Ioc M M', (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) := rfl
      rw [hsum_eq]
      calc ‖∑ n ∈ Finset.Ioc M M', (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖
          ≤ 2 * (M : ℝ) ^ (-σ) * (20 * Real.pi * (M : ℝ) / t) := habel
        _ = (40 * Real.pi / t) * ((M : ℝ) ^ (-σ) * (M : ℝ)) := by ring
        _ ≤ (40 * Real.pi / t) * ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ m := by gcongr
    have hsum_large : ∑ m ∈ (Finset.range K).filter (fun m => ¬ ((2 ^ m : ℕ) : ℝ) ≤ t),
        ‖∑ n ∈ Finset.Ioc (2 ^ m) (min (2 ^ (m + 1)) N), (n : ℂ) ^ (-s)‖ ≤ 240 * Real.pi := by
      set q : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 2)
      have hq_gt1 : 1 < q := Real.one_lt_rpow (by norm_num) (by norm_num)
      have hq_ge : 4 / 3 ≤ q := by
        have h1 : ((4 / 3 : ℝ) ^ 2) ≤ (q ^ 2) := by
          have : q ^ 2 = 2 := by
            dsimp only [q]
            rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num)]; norm_num
          rw [this]; norm_num
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((1 : ℝ) / 2)]
      have hqK_le : q ^ K ≤ 2 * t := by
        have h2K_le : ((2 ^ K : ℕ) : ℝ) ≤ 2 * t ^ 2 := by
          have h1 : 2 ^ (Nat.log 2 N) ≤ N := Nat.pow_log_le_self 2 (by omega)
          have h2 : 2 ^ K = 2 * 2 ^ (Nat.log 2 N) := by simp only [K, pow_succ]; ring
          have h3 : (2 ^ K : ℕ) ≤ 2 * N := by omega
          have h4 : ((2 ^ K : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast h3
          linarith
        have hqK_eq : q ^ K = ((2 ^ K : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
          simp only [q, Nat.cast_pow, Nat.cast_ofNat]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _) K, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_mul (by norm_num), mul_comm]
        rw [hqK_eq]
        calc ((2 ^ K : ℕ) : ℝ) ^ ((1 : ℝ) / 2)
            ≤ (2 * t ^ 2) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) h2K_le (by norm_num)
          _ = q * (t ^ 2) ^ ((1 : ℝ) / 2) := Real.mul_rpow (by norm_num) (by positivity)
          _ = q * t := by congr 1; rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht_pos.le]; norm_num
          _ ≤ 2 * t := by
              have hq2 : q ≤ 2 := by
                calc q ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ = 2 := Real.rpow_one 2
              nlinarith
      calc ∑ m ∈ (Finset.range K).filter (fun m => ¬ ((2 ^ m : ℕ) : ℝ) ≤ t),
              ‖∑ n ∈ Finset.Ioc (2 ^ m) (min (2 ^ (m + 1)) N), (n : ℂ) ^ (-s)‖
          ≤ ∑ m ∈ (Finset.range K).filter (fun m => ¬ ((2 ^ m : ℕ) : ℝ) ≤ t),
              ((40 * Real.pi / t) * q ^ m) := Finset.sum_le_sum hblock_large
        _ ≤ ∑ m ∈ Finset.range K, ((40 * Real.pi / t) * q ^ m) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ = (40 * Real.pi / t) * ∑ m ∈ Finset.range K, q ^ m := (Finset.mul_sum _ _ _).symm
        _ = (40 * Real.pi / t) * ((q ^ K - 1) / (q - 1)) := by rw [geom_sum_eq hq_gt1.ne' K]
        _ ≤ (40 * Real.pi / t) * (q ^ K / (1 / 3)) := by
            gcongr
            · linarith
            · linarith
        _ ≤ (40 * Real.pi / t) * ((2 * t) / (1 / 3)) := by gcongr
        _ = 240 * Real.pi := by field_simp [ht_pos.ne']; ring
    -- Step 4: Combine everything
    have hpartial : ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤
        1 + 2 * C₁ * (2 * α₀ ^ (-(1 : ℝ) / 3) + 5) * t ^ (B * η ^ ((3 : ℝ) / 2)) * (Real.log t) ^ ((2 : ℝ) / 3) +
          240 * Real.pi := by
      rw [hdyad_split]
      have htri1 : ‖(1 : ℂ) + ∑ m ∈ Finset.range K,
            ∑ n ∈ Finset.Ioc (2 ^ m) (min (2 ^ (m + 1)) N), (n : ℂ) ^ (-s)‖ ≤
          1 + ∑ m ∈ Finset.range K, ‖∑ n ∈ Finset.Ioc (2 ^ m) (min (2 ^ (m + 1)) N), (n : ℂ) ^ (-s)‖ := by
        calc ‖(1 : ℂ) + _‖ ≤ ‖(1 : ℂ)‖ + ‖∑ m ∈ Finset.range K, _‖ := norm_add_le _ _
          _ ≤ 1 + ∑ m ∈ Finset.range K, ‖_‖ := by rw [norm_one]; gcongr; exact norm_sum_le _ _
      have hsplit_K : ∑ m ∈ Finset.range K, ‖∑ n ∈ Finset.Ioc (2 ^ m) (min (2 ^ (m + 1)) N), (n : ℂ) ^ (-s)‖ =
          (∑ m ∈ (Finset.range K).filter (fun m => ((2 ^ m : ℕ) : ℝ) ≤ t),
            ‖∑ n ∈ Finset.Ioc (2 ^ m) (min (2 ^ (m + 1)) N), (n : ℂ) ^ (-s)‖) +
          (∑ m ∈ (Finset.range K).filter (fun m => ¬ ((2 ^ m : ℕ) : ℝ) ≤ t),
            ‖∑ n ∈ Finset.Ioc (2 ^ m) (min (2 ^ (m + 1)) N), (n : ℂ) ^ (-s)‖) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      linarith
    have hzeta_le : ‖riemannZeta s‖ ≤
        8 + 240 * Real.pi +
          2 * C₁ * (2 * α₀ ^ (-(1 : ℝ) / 3) + 5) * t ^ (B * η ^ ((3 : ℝ) / 2)) * (Real.log t) ^ ((2 : ℝ) / 3) := by
      have := norm_le_norm_sub_add (riemannZeta s) (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s))
      linarith
    have hfac_ge1 : 1 ≤ t ^ (B * η ^ ((3 : ℝ) / 2)) * (Real.log t) ^ ((2 : ℝ) / 3) := by
      have h1 : 1 ≤ t ^ (B * η ^ ((3 : ℝ) / 2)) := Real.one_le_rpow (by linarith) (by positivity)
      have h2 : 1 ≤ (Real.log t) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hlogt_ge1 (by norm_num)
      nlinarith
    have hconst_nn : 0 ≤ 8 + 240 * Real.pi := by positivity
    calc ‖riemannZeta s‖
        ≤ (8 + 240 * Real.pi) * 1 +
            2 * C₁ * (2 * α₀ ^ (-(1 : ℝ) / 3) + 5) * t ^ (B * η ^ ((3 : ℝ) / 2)) * (Real.log t) ^ ((2 : ℝ) / 3) := by
          linarith
      _ ≤ (8 + 240 * Real.pi) * (t ^ (B * η ^ ((3 : ℝ) / 2)) * (Real.log t) ^ ((2 : ℝ) / 3)) +
            2 * C₁ * (2 * α₀ ^ (-(1 : ℝ) / 3) + 5) * t ^ (B * η ^ ((3 : ℝ) / 2)) * (Real.log t) ^ ((2 : ℝ) / 3) := by
          gcongr
      _ = A * t ^ (B * η ^ ((3 : ℝ) / 2)) * (Real.log t) ^ ((2 : ℝ) / 3) := by dsimp [A]; ring
  -- Reduce general `3 ≤ |t|` to `3 ≤ t` via `riemannZeta_conj`
  intro σ t hσ1 hσ2 ht
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at ht ⊢
    exact hpos σ t hσ1 hσ2 ht
  · rw [abs_of_neg ht0] at ht ⊢
    have hconj : starRingEnd ℂ ((σ : ℂ) + (t : ℂ) * Complex.I) = (σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
      simp [Complex.conj_ofReal]
    have hnorm_eq : ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ =
        ‖riemannZeta ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)‖ := by
      rw [← hconj, riemannZeta_conj, RCLike.norm_conj]
    rw [hnorm_eq]
    exact hpos σ (-t) hσ1 hσ2 ht

end Goldbach.ZetaRichert

