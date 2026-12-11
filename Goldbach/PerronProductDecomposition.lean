import Goldbach.Chapter18_PoleCancellation
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open scoped BigOperators
open Complex MeasureTheory

noncomputable section

def mellinWeight (s : ℂ) (t : ℝ) : ℂ := (t : ℂ) ^ (s - 1)

def segmentMellin (N : ℕ) (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t in (1 / (N : ℝ))..(1 : ℝ), mellinWeight s t * f t

def Eprod (N : ℕ) (t : ℝ) : ℂ := E1t N t * L3t N t

def E1mean (N : ℕ) (t : ℝ) : ℂ :=
  1 / ((t : ℂ) * Complex.log (1 / (t : ℂ))) - 1 / ((logN N : ℂ) * (t : ℂ)) +
    (constC3 : ℂ)

def L3mean (N : ℕ) (t : ℝ) : ℂ :=
  (-(M1U (paramP N : ℝ) : ℂ) * Complex.log (1 / (t : ℂ)) + (constC0 : ℂ)) / (t : ℂ)

def E1momentPartial (N J : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (J + 1),
    (-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ)

def L3momentPartial (N J : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (J + 1),
    (-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (L3moment N j : ℂ)

def E1mainPartial (N J : ℕ) (t : ℝ) : ℂ :=
  E1mean N t + E1momentPartial N J t

def L3mainPartial (N J : ℕ) (t : ℝ) : ℂ :=
  L3mean N t + L3momentPartial N J t

def E1tailPartial (N J : ℕ) (t : ℝ) : ℂ :=
  E1t N t - E1mainPartial N J t

def L3tailPartial (N J : ℕ) (t : ℝ) : ℂ :=
  L3t N t - L3mainPartial N J t

def EprodFirstClass (N J : ℕ) (t : ℝ) : ℂ :=
  E1tailPartial N J t * L3t N t + E1mainPartial N J t * L3tailPartial N J t

def EprodSecondClass (N J : ℕ) (t : ℝ) : ℂ :=
  E1momentPartial N J t * L3mean N t + E1mean N t * L3momentPartial N J t

def EprodThirdClass (N J : ℕ) (t : ℝ) : ℂ :=
  E1momentPartial N J t * L3momentPartial N J t

lemma product_error_three_classes
    (e l me ml momE momL tailE tailL : ℂ)
    (he : e = me + momE + tailE) (hl : l = ml + momL + tailL) :
    e * l - me * ml =
      ((e - me - momE) * (ml + momL + tailL) +
        (me + momE) * (l - ml - momL)) +
      (momE * ml + me * momL) + momE * momL := by
  rw [he, hl]
  ring

lemma Eprod_eq_mean_add_three_classes (N J : ℕ) (t : ℝ) :
    Eprod N t - E1mean N t * L3mean N t =
      EprodFirstClass N J t + EprodSecondClass N J t + EprodThirdClass N J t := by
  unfold Eprod EprodFirstClass EprodSecondClass EprodThirdClass
    E1tailPartial L3tailPartial E1mainPartial L3mainPartial
  have he : E1t N t = E1mean N t + E1momentPartial N J t +
      (E1t N t - (E1mean N t + E1momentPartial N J t)) := by ring
  have hl : L3t N t = L3mean N t + L3momentPartial N J t +
      (L3t N t - (L3mean N t + L3momentPartial N J t)) := by ring
  rw [he, hl]
  ring

lemma Eprod_eq_main_add_first (N J : ℕ) (t : ℝ) :
    Eprod N t - E1mainPartial N J t * L3mainPartial N J t =
      EprodFirstClass N J t := by
  unfold Eprod EprodFirstClass E1tailPartial L3tailPartial E1mainPartial L3mainPartial
  ring

lemma EprodSecondClass_eq_cross (N J : ℕ) (t : ℝ) :
    EprodSecondClass N J t =
      E1mainPartial N J t * L3mainPartial N J t -
        E1mean N t * L3mean N t - E1momentPartial N J t * L3momentPartial N J t := by
  unfold EprodSecondClass E1mainPartial L3mainPartial
  ring

lemma EprodThirdClass_eq (N J : ℕ) (t : ℝ) :
    EprodThirdClass N J t =
      Eprod N t - E1mean N t * L3mean N t -
        EprodFirstClass N J t - EprodSecondClass N J t := by
  unfold EprodThirdClass Eprod EprodFirstClass EprodSecondClass
    E1tailPartial L3tailPartial E1mainPartial L3mainPartial
  ring

lemma Eprod_eq_sum_pairs (N : ℕ) (t : ℝ) :
    Eprod N t =
      ∑ p ∈ (Finset.Icc 1 N).product (Finset.Icc 1 N),
        (vaughanLambda3 N p.1 : ℂ) * rhoWeight N p.2 *
          Complex.exp (-(((p.1 + p.2 : ℕ) : ℝ) * t)) := by
  unfold Eprod E1t L3t
  rw [Finset.sum_mul_sum]
  calc
    (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        rhoWeight N n * Complex.exp (-((n : ℝ) * t)) *
          ((vaughanLambda3 N m : ℂ) * Complex.exp (-((m : ℝ) * t)))) =
      (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (vaughanLambda3 N m : ℂ) * rhoWeight N n *
          Complex.exp (-(((m + n : ℕ) : ℝ) * t))) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro m hm
          apply Finset.sum_congr rfl
          intro n hn
          calc
            rhoWeight N n * Complex.exp (-((n : ℝ) * t)) *
                ((vaughanLambda3 N m : ℂ) * Complex.exp (-((m : ℝ) * t))) =
              (vaughanLambda3 N m : ℂ) * rhoWeight N n *
                (Complex.exp (-((n : ℝ) * t)) * Complex.exp (-((m : ℝ) * t))) := by ring
            _ = (vaughanLambda3 N m : ℂ) * rhoWeight N n *
                Complex.exp (-(((m + n : ℕ) : ℝ) * t)) := by
              rw [← Complex.exp_add]
              congr 2
              push_cast
              ring
    _ = (∑ p ∈ (Finset.Icc 1 N).product (Finset.Icc 1 N),
        (vaughanLambda3 N p.1 : ℂ) * rhoWeight N p.2 *
          Complex.exp (-(((p.1 + p.2 : ℕ) : ℝ) * t))) := by
          exact (Finset.sum_product' (Finset.Icc 1 N) (Finset.Icc 1 N)
            (fun m n => (vaughanLambda3 N m : ℂ) * rhoWeight N n *
              Complex.exp (-(((m + n : ℕ) : ℝ) * t)))).symm

lemma segmentMellin_Eprod_sub_mean (N J : ℕ) (s : ℂ)
    (hE : IntervalIntegrable (fun t => mellinWeight s t * Eprod N t) volume
      (1 / (N : ℝ)) 1)
    (hM : IntervalIntegrable
      (fun t => mellinWeight s t * (E1mean N t * L3mean N t)) volume
      (1 / (N : ℝ)) 1)
    (h1 : IntervalIntegrable (fun t => mellinWeight s t * EprodFirstClass N J t) volume
      (1 / (N : ℝ)) 1)
    (h2 : IntervalIntegrable (fun t => mellinWeight s t * EprodSecondClass N J t) volume
      (1 / (N : ℝ)) 1)
    (h3 : IntervalIntegrable (fun t => mellinWeight s t * EprodThirdClass N J t) volume
      (1 / (N : ℝ)) 1) :
    segmentMellin N (Eprod N) s -
        segmentMellin N (fun t => E1mean N t * L3mean N t) s =
      segmentMellin N (EprodFirstClass N J) s +
        segmentMellin N (EprodSecondClass N J) s +
        segmentMellin N (EprodThirdClass N J) s := by
  have hcongr : (fun t => mellinWeight s t * (Eprod N t - E1mean N t * L3mean N t)) =
      fun t => mellinWeight s t *
        (EprodFirstClass N J t + EprodSecondClass N J t + EprodThirdClass N J t) := by
    funext t
    rw [Eprod_eq_mean_add_three_classes]
  unfold segmentMellin
  calc
    (∫ t in (1 / (N : ℝ))..(1 : ℝ), mellinWeight s t * Eprod N t) -
        ∫ t in (1 / (N : ℝ))..(1 : ℝ),
          mellinWeight s t * (E1mean N t * L3mean N t) =
      ∫ t in (1 / (N : ℝ))..(1 : ℝ),
        mellinWeight s t * (Eprod N t - E1mean N t * L3mean N t) :=
          by simpa only [mul_sub] using (intervalIntegral.integral_sub hE hM).symm
    _ = ∫ t in (1 / (N : ℝ))..(1 : ℝ), mellinWeight s t *
        (EprodFirstClass N J t + EprodSecondClass N J t + EprodThirdClass N J t) := by
          rw [hcongr]
    _ = (∫ t in (1 / (N : ℝ))..(1 : ℝ),
          mellinWeight s t * EprodFirstClass N J t) +
        (∫ t in (1 / (N : ℝ))..(1 : ℝ),
          mellinWeight s t * EprodSecondClass N J t) +
        (∫ t in (1 / (N : ℝ))..(1 : ℝ),
          mellinWeight s t * EprodThirdClass N J t) := by
          simp_rw [mul_add]
          rw [intervalIntegral.integral_add (h1.add h2) h3,
            intervalIntegral.integral_add h1 h2]

lemma segmentMellin_Eprod_sub_main (N J : ℕ) (s : ℂ)
    (hE : IntervalIntegrable (fun t => mellinWeight s t * Eprod N t) volume
      (1 / (N : ℝ)) 1)
    (hM : IntervalIntegrable
      (fun t => mellinWeight s t * (E1mainPartial N J t * L3mainPartial N J t)) volume
      (1 / (N : ℝ)) 1) :
    segmentMellin N (Eprod N) s -
        segmentMellin N (fun t => E1mainPartial N J t * L3mainPartial N J t) s =
      segmentMellin N (EprodFirstClass N J) s := by
  have hcongr : (fun t => mellinWeight s t *
      (Eprod N t - E1mainPartial N J t * L3mainPartial N J t)) =
      fun t => mellinWeight s t * EprodFirstClass N J t := by
    funext t
    rw [Eprod_eq_main_add_first]
  unfold segmentMellin
  calc
    (∫ t in (1 / (N : ℝ))..(1 : ℝ), mellinWeight s t * Eprod N t) -
        ∫ t in (1 / (N : ℝ))..(1 : ℝ), mellinWeight s t *
          (E1mainPartial N J t * L3mainPartial N J t) =
      ∫ t in (1 / (N : ℝ))..(1 : ℝ), mellinWeight s t *
        (Eprod N t - E1mainPartial N J t * L3mainPartial N J t) :=
          by simpa only [mul_sub] using (intervalIntegral.integral_sub hE hM).symm
    _ = ∫ t in (1 / (N : ℝ))..(1 : ℝ), mellinWeight s t * EprodFirstClass N J t := by
          rw [hcongr]

/-!
**§2abo — the paper's `t`-domain inverse-transform dictionary** (`Goldbach.txt:2472–2516`).

Each declaration below formalizes one row of the dictionary that converts the segment Mellin
transforms of the three classes of `Eprod` into Dirichlet series, i.e. into the coefficients that
the Perron-side main term has to reproduce:

* first class (`Goldbach.txt:2481`, `2483`): `integral_cpow_segment`, `segmentMellin_cpow_neg`,
  `norm_segmentMellin_cpow_neg_le`, `dirichlet_series_firstClass`, `firstClass_zeta_pole`,
  `firstClass_pole_residue`;
* second class (`Goldbach.txt:2499`, `2501`): `segmentMellin_secondClass_deriv` and
  `tendsto_one_sub_cpow_neg_div` — the formal pole `1/(s+j-1)` is *removable*, and the remnant is
  `log N`, which is exactly why the second class contributes a logarithm rather than a residue;
* the truncation that makes every one of these computations rigorous: `segmentZeroNotMem`
  (`0 ∉ [[1/N, 1]]`).

Delivered, unconditionally: the fifteen declarations of this section.  Nothing here appeals to
`Vmin_31_perron_axiom`, `pnt_effective`, `siegel_walfisz` or `vinogradov_korobov_L_bound`.

Not done here: the third/fourth/fifth-class rows (the `1/Γ` zeroing of the trivial zeros and the
`N^{-s}` tail), and the removal of the `IntervalIntegrable` hypotheses of
`segmentMellin_Eprod_sub_mean` / `segmentMellin_Eprod_sub_main` — those need the `t = 1`
behaviour of `E1mean` / `L3mean`, where `1/log(1/t)` has its singularity.  Above all,
`prop184b_smoothLayer_paper` remains the only missing input of the paper-shaped bound.
-/

open Filter intervalIntegral


/-- `0 < 1 / (N : ℝ)` for `1 ≤ N`. -/
lemma segmentInvPos {N : ℕ} (hN : 1 ≤ N) : (0 : ℝ) < 1 / (N : ℝ) :=
  div_pos zero_lt_one (Nat.cast_pos.mpr (by omega))

/-- `1 / (N : ℝ) ≤ 1` for `1 ≤ N`. -/
lemma segmentInvLeOne {N : ℕ} (hN : 1 ≤ N) : (1 : ℝ) / (N : ℝ) ≤ 1 := by
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega : 0 < N)
  rw [div_le_iff₀ hN0]
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

/-- Powers of a positive real base add in the exponent. -/
lemma segmentCpowAdd (t : ℝ) (ht : 0 < t) (p q : ℂ) :
    (t : ℂ) ^ (p + q) = (t : ℂ) ^ p * (t : ℂ) ^ q :=
  Complex.cpow_add p q (by exact_mod_cast ht.ne')

/-- The product of two powers of a positive real base is the power of the difference. -/
lemma segmentCpowSub (t : ℝ) (ht : 0 < t) (u v : ℂ) :
    (t : ℂ) ^ u * (t : ℂ) ^ (-v) = (t : ℂ) ^ (u - v) :=
  (segmentCpowAdd t ht u (-v)).symm

/-- Every point of the paper's segment `[[1/N, 1]]` (`N ≥ 1`) is strictly positive. -/
lemma segmentMemPos {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Set.uIcc (1 / (N : ℝ)) 1) :
    (0 : ℝ) < t := by
  rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨h2, _⟩
  · linarith [segmentInvPos hN]
  · linarith [segmentInvPos hN]

/-- `0 ∉ [[1/N, 1]]` for `N ≥ 1`: the truncation that makes the paper's segment computations rigorous. -/
lemma segmentZeroNotMem {N : ℕ} (hN : 1 ≤ N) :
    (0 : ℝ) ∉ Set.uIcc (1 / (N : ℝ)) (1 : ℝ) := by
  intro h
  exact lt_irrefl (0 : ℝ) (segmentMemPos hN h)

/-- **The elementary row of the paper's inverse-transform dictionary**
(`Goldbach.txt:2481`, `∫_{1/N}^1 t^{s-1} t^{-a} dt = (1 - N^{a-s})/(s-a)`), stated for a general
exponent so that the first class (`a = 2 - δ`) and the second class (after differentiation,
`a = 1 - s - j`) are both instances.  The engine is `integral_cpow`
(`Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean:116`); the *second* disjunct of its
hypothesis is the one that applies, because `[[1/N, 1]]` stays away from `0`. -/
theorem integral_cpow_segment (N : ℕ) (hN : 1 ≤ N) {p : ℂ} (hp : p ≠ -1) :
    ∫ t in (1 / (N : ℝ))..(1 : ℝ), (t : ℂ) ^ p =
      (1 - (N : ℂ) ^ (-(p + 1))) / (p + 1) := by
  classical
  have hbase : ((1 / (N : ℝ) : ℝ) : ℂ) ^ (p + 1) = (N : ℂ) ^ (-(p + 1)) := by
    rw [← inv_eq_one_div, Complex.ofReal_inv,
      Complex.inv_cpow_ofReal_nonneg (Nat.cast_nonneg N) (p + 1), ← Complex.cpow_neg,
      Complex.ofReal_natCast]
  rw [integral_cpow (Or.inr ⟨hp, segmentZeroNotMem hN⟩), hbase]
  simp only [Complex.ofReal_one, Complex.one_cpow]

/-- The same computation in this repository's own `segmentMellin` notation
(`PerronProductDecomposition.lean:10`): the first-class row of the dictionary, i.e. the Mellin
transform on `[1/N, 1]` of the power `t^{-a}`. -/
theorem segmentMellin_cpow_neg (N : ℕ) (hN : 1 ≤ N) (a : ℝ) {s : ℂ} (hs : s ≠ (a : ℂ)) :
    segmentMellin N (fun t => (t : ℂ) ^ (-(a : ℂ))) s =
      (1 - (N : ℂ) ^ ((a : ℂ) - s)) / (s - (a : ℂ)) := by
  classical
  have hne : (s - 1 - (a : ℂ)) ≠ -1 := by
    intro h
    apply hs
    rw [← sub_eq_zero]
    have h2 : (s - 1 - (a : ℂ)) + 1 = (-1 : ℂ) + 1 := by rw [h]
    have h3 : s - (a : ℂ) = (s - 1 - (a : ℂ)) + 1 := by abel
    rw [h3, h2]
    norm_num
  unfold segmentMellin mellinWeight
  have hpoint : ∀ t : ℝ, 0 < t →
      (t : ℂ) ^ (s - 1) * (t : ℂ) ^ (-(a : ℂ)) = (t : ℂ) ^ (s - 1 - (a : ℂ)) := by
    intro t ht
    exact segmentCpowSub t ht (s - 1) (a : ℂ)
  have hint : (∫ t in (1 / (N : ℝ))..(1 : ℝ), (t : ℂ) ^ (s - 1) * (t : ℂ) ^ (-(a : ℂ))) =
      ∫ t in (1 / (N : ℝ))..(1 : ℝ), (t : ℂ) ^ (s - 1 - (a : ℂ)) := by
    refine integral_congr (fun t ht => ?_)
    rw [hpoint t (segmentMemPos hN ht)]
  rw [hint, integral_cpow_segment N hN hne]
  have hden : (s - 1 - (a : ℂ)) + 1 = s - (a : ℂ) := by abel
  have hexp : -(s - (a : ℂ)) = (a : ℂ) - s := by abel
  rw [hden, hexp]

/-- **The boundary term of the first class is harmless** (`Goldbach.txt:2483`: `N^{a-s}`
"contributes a single-point coefficient `N^a` only at `M = N`, absorbed into `L^{O(1)}`").  To the
right of the abscissa `ℜ s = a` it has modulus `≤ 1`, so the pole part alone controls the segment
integral. -/
theorem norm_segmentMellin_cpow_neg_le (N : ℕ) (hN : 1 ≤ N) (a : ℝ) {s : ℂ}
    (hs : s ≠ (a : ℂ)) (hsa : (a : ℝ) ≤ s.re) :
    ‖segmentMellin N (fun t => (t : ℂ) ^ (-(a : ℂ))) s‖ ≤ 2 / ‖s - (a : ℂ)‖ := by
  classical
  have hN0 : (0 : ℝ) < (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hnorm : ‖((N : ℂ) ^ ((a : ℂ) - s))‖ = (N : ℝ) ^ (a - s.re) :=
    Complex.norm_cpow_eq_rpow_re_of_pos hN0 _
  have hrpow : (N : ℝ) ^ (a - s.re) ≤ 1 := by
    rw [← Real.rpow_zero (N : ℝ)]
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) ?_
    linarith
  have hnum : ‖(1 : ℂ) - (N : ℂ) ^ ((a : ℂ) - s)‖ ≤ 2 := by
    calc ‖(1 : ℂ) - (N : ℂ) ^ ((a : ℂ) - s)‖ ≤ ‖(1 : ℂ)‖ + ‖(N : ℂ) ^ ((a : ℂ) - s)‖ :=
        norm_sub_le _ _
      _ = (N : ℝ) ^ (a - s.re) + 1 := by rw [hnorm, norm_one, add_comm]
      _ ≤ 2 := by linarith
  have hden : (0 : ℝ) < ‖s - (a : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs)
  rw [segmentMellin_cpow_neg N hN a hs, norm_div, div_eq_mul_inv]
  refine le_trans (mul_le_mul_of_nonneg_right hnum ?_) ?_
  · exact inv_nonneg.mpr hden.le
  · rw [← div_eq_mul_inv]

/-- The per-term form of the dictionary row: `1 / M^{s-a+1} = M^{a-1-s}`, including `M = 0`
(both sides vanish there because the exponents are nonzero under `a < ℜ s`). -/
lemma natCast_cpow_one_div_eq (a : ℝ) {s : ℂ} (hs : (a : ℝ) < s.re) (M : ℕ) :
    (1 : ℂ) / (M : ℂ) ^ (s - (a : ℂ) + 1) = (M : ℂ) ^ (((a : ℂ) - 1) - s) := by
  classical
  have hw : (s - (a : ℂ) + 1 : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re] at this
    linarith
  have he : (((a : ℂ) - 1) - s : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [Complex.sub_re, Complex.ofReal_re, Complex.one_re] at this
    linarith
  by_cases hM0 : M = 0
  · subst hM0
    rw [Nat.cast_zero, Complex.zero_cpow hw, Complex.zero_cpow he]
    simp
  · rw [one_div, show ((a : ℂ) - 1 - s : ℂ) = -(s - (a : ℂ) + 1) from by abel,
      Complex.cpow_neg]

/-- **The paper's "standard dictionary" row** (`Goldbach.txt:2483`):
`Σ_M M^{a-1} M^{-s} = ζ(s - a + 1)`, valid exactly to the right of the pole abscissa `ℜ s = a`.
This is the identity that turns the pole part `1/(s-a)` of the first-class Mellin transform into
the coefficient `M^{1-δ}` of `Goldbach.txt:2485`. -/
theorem dirichlet_series_firstClass (a : ℝ) {s : ℂ} (hs : (a : ℝ) < s.re) :
    ∑' M : ℕ, (M : ℂ) ^ (((a : ℂ) - 1) - s) = riemannZeta (s - (a : ℂ) + 1) := by
  classical
  have hs1 : (1 : ℝ) < (s - (a : ℂ) + 1).re := by
    simp [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re]
    linarith
  rw [zeta_eq_tsum_one_div_nat_cpow hs1, ← tsum_congr (natCast_cpow_one_div_eq a hs)]

/-- **The residue half of the dictionary, zeta form**: the first-class Dirichlet series has a
*simple* pole at its own abscissa `s = a`, with residue `1`. -/
theorem firstClass_zeta_pole (a : ℝ) :
    Tendsto (fun s : ℂ => (s - (a : ℂ)) * riemannZeta (s - (a : ℂ) + 1))
      (nhdsWithin (a : ℂ) {s : ℂ | (a : ℝ) < s.re}) (nhds 1) := by
  classical
  have hmap : Tendsto (fun s : ℂ => s - (a : ℂ) + 1)
      (nhdsWithin (a : ℂ) {s : ℂ | (a : ℝ) < s.re})
      (nhdsWithin (1 : ℂ) {w : ℂ | w ≠ 1}) := by
    show Tendsto (fun s : ℂ => s - (a : ℂ) + 1)
        (nhdsWithin (a : ℂ) {s : ℂ | (a : ℝ) < s.re})
        (nhds (1 : ℂ) ⊓ Filter.principal {w : ℂ | w ≠ 1})
    have hsrc : Tendsto (fun s : ℂ => s - (a : ℂ) + 1) (nhds (a : ℂ))
        (nhds ((a : ℂ) - (a : ℂ) + 1)) :=
      (((continuous_id.sub continuous_const).add continuous_const).continuousAt.tendsto)
    have hone : Tendsto (fun s : ℂ => s - (a : ℂ) + 1) (nhds (a : ℂ)) (nhds (1 : ℂ)) := by
      simpa [sub_self] using hsrc
    refine tendsto_inf.2 ⟨hone.mono_left nhdsWithin_le_nhds, tendsto_principal.2 ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    show (s - (a : ℂ) + 1) ≠ 1
    intro he
    have hre := congrArg Complex.re he
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re] at hre
    have hs' : (a : ℝ) < s.re := hs
    linarith
  have hres := riemannZeta_residue_one.comp hmap
  refine hres.congr' (Filter.Eventually.of_forall (fun s => by
    show ((s - (a : ℂ) + 1) - 1) * riemannZeta (s - (a : ℂ) + 1) =
        (s - (a : ℂ)) * riemannZeta (s - (a : ℂ) + 1)
    rw [show (s - (a : ℂ) + 1 : ℂ) - 1 = s - (a : ℂ) from by abel]))

/-- **The residue half of the dictionary, Dirichlet-series form** (`Goldbach.txt:2483`): the
coefficient produced by the pole `1/(s-a)` is `M^{a-1}` *because* the residue is `1`.  Engine:
`riemannZeta_residue_one` (`Mathlib/NumberTheory/LSeries/RiemannZeta.lean:243`). -/
theorem firstClass_pole_residue (a : ℝ) :
    Tendsto (fun s : ℂ => (s - (a : ℂ)) * ∑' M : ℕ, (M : ℂ) ^ (((a : ℂ) - 1) - s))
      (nhdsWithin (a : ℂ) {s : ℂ | (a : ℝ) < s.re}) (nhds 1) := by
  classical
  refine (firstClass_zeta_pole a).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  rw [← dirichlet_series_firstClass a hs]

/-- **The second-class derivative identity** (`Goldbach.txt:2499`):
`F_j'(s) = ∫_{1/N}^1 t^{s+j-2} dt = (1 - N^{1-s-j})/(s+j-1)`, the dictionary's elementary row at the
exponent `p = s + j - 2`. -/
theorem segmentMellin_secondClass_deriv (N : ℕ) (hN : 1 ≤ N) (j : ℕ) {s : ℂ}
    (hs : s + (j : ℂ) ≠ 1) :
    ∫ t in (1 / (N : ℝ))..(1 : ℝ), (t : ℂ) ^ (s + (j : ℂ) - 2) =
      (1 - (N : ℂ) ^ (1 - s - (j : ℂ))) / (s + (j : ℂ) - 1) := by
  classical
  have hne : (s + (j : ℂ) - 2 : ℂ) ≠ -1 := by
    intro h
    apply hs
    rw [← sub_eq_zero]
    have h2 : (s + (j : ℂ) - 2) + 1 = (-1 : ℂ) + 1 := by rw [h]
    have h3 : s + (j : ℂ) - 1 = (s + (j : ℂ) - 2) + 1 := by ring
    rw [h3, h2]
    norm_num
  rw [integral_cpow_segment N hN hne]
  have hc : (s + (j : ℂ) - 2) + 1 = s + (j : ℂ) - 1 := by ring
  have hn : -(s + (j : ℂ) - 1) = 1 - s - (j : ℂ) := by abel
  rw [hc, hn]

/-- **The second class has no pole** (`Goldbach.txt:2501`): the formal pole `1/(s+j-1)` of `F_j'`
is cancelled by the boundary term `N^{1-s-j}`, because `(1 - N^{-z})/z → log N`.  This is why the
second class contributes a *logarithm* — the factor
`|M₁(U)| L log(1 + N/M)/log² M` of `prop184b_smoothLayer_paper` — instead of a pole residue. -/
theorem tendsto_one_sub_cpow_neg_div (N : ℕ) (hN : 1 ≤ N) :
    Tendsto (fun z : ℂ => (1 - (N : ℂ) ^ (-z)) / z)
      (nhdsWithin (0 : ℂ) {z : ℂ | z ≠ 0}) (nhds (Complex.log (N : ℂ))) := by
  classical
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : N ≠ 0)
  have hneg : HasDerivAt (fun z : ℂ => -z) (-1 : ℂ) 0 := (hasDerivAt_id (0 : ℂ)).neg
  have h2 : HasDerivAt (fun z : ℂ => (N : ℂ) ^ (-z))
      ((N : ℂ) ^ (-(0 : ℂ)) * Complex.log (N : ℂ) * (-1 : ℂ)) 0 := hneg.const_cpow (Or.inl hN0)
  have hcomp : HasDerivAt (fun z : ℂ => (N : ℂ) ^ (-z)) (Complex.log (N : ℂ) * (-1 : ℂ)) 0 := by
    simpa [neg_zero, Complex.cpow_zero, one_mul] using h2
  have hsl : Tendsto (slope (fun z : ℂ => (N : ℂ) ^ (-z)) 0)
      (nhdsWithin (0 : ℂ) {z : ℂ | z ≠ 0}) (nhds (Complex.log (N : ℂ) * (-1 : ℂ))) :=
    hasDerivAt_iff_tendsto_slope.mp hcomp
  have hsl2 := hsl.neg
  have hlim : -((Complex.log (N : ℂ)) * (-1 : ℂ)) = Complex.log (N : ℂ) := by ring
  rw [hlim] at hsl2
  refine hsl2.congr' (Filter.Eventually.of_forall (fun z => by
    show -(slope (fun z : ℂ => (N : ℂ) ^ (-z)) 0 z) = (1 - (N : ℂ) ^ (-z)) / z
    rw [slope_def_field, neg_zero, Complex.cpow_zero, sub_zero, ← neg_div, neg_sub]))


/-! **§2abp — which `IntervalIntegrable` hypotheses are theorems and which are open problems**

The dictionary of §2abo is applied inside `segmentMellin_Eprod_sub_mean` and
`segmentMellin_Eprod_sub_main` (above), which carry five and two `IntervalIntegrable` hypotheses.
This section decides, hypothesis by hypothesis, which of them are genuine obstructions.

Delivered, unconditionally:
* every *genuine* object built from the Laplace sums is a finite sum, hence continuous
  (`continuous_E1t_segment`, `continuous_L3t_segment`, `continuous_Eprod_segment`,
  `continuous_EprodThirdClass`); consequently the Mellin weight paired with them is
  interval-integrable (`intervalIntegrable_segmentMellinWeight`,
  `intervalIntegrable_mellinWeightCpow`, `intervalIntegrable_mellinWeight_Eprod`,
  `intervalIntegrable_mellinWeight_EprodThirdClass`), and the two structural lemmas lose two and one
  hypothesis (`segmentMellin_Eprod_sub_mean_threeHyps`: 5 → 3;
  `segmentMellin_Eprod_sub_main_oneHyp`: 2 → 1);
* the *model* factors have a non-removable endpoint singularity at `t = 1`:
  `one_div_one_sub_le_segmentInvLog` is the comparison `1/(1-t) ≤ 1/(t·log(1/t))`, and
  `not_intervalIntegrable_segmentInvLog` (with `not_intervalIntegrable_segmentInvLog_of_le` on every
  segment with `2 ≤ N`) proves that `t ↦ 1/(t·log(1/t))` is **not** interval-integrable.  This is the
  formal content of the paper's `∫_0^L du/u` at `Goldbach.txt:2497`: the integral it writes for
  `F_j(s)` does not converge.

Not done here:
* the surviving hypotheses `hM`, `h1`, `h2` are not technicalities.  Each contains `E1mean` or
  `L3mean`, hence a term `constC0 / (t²·log(1/t))`; since `constC0` is `opaque`
  (`Chapter18_PoleCancellation.lean:56`), interval-integrability of the product is equivalent to
  `constC0 = 0`, and only the *model* function itself is settled above.  The transfer from the real
  model to the `Complex.log`-valued `E1mean`, and the asymptotic comparison between
  `1/(t²·log(1/t))` and the whole product, remain open here.
* `EprodSecondClass N J` is defined through `E1mean`/`L3mean`, so `h2` is out of reach for the same
  reason; §2abo therefore formalized only the derivative identity
  (`segmentMellin_secondClass_deriv`), never `F_j` itself. -/

/-- The model power `t ↦ (t : ℂ) ^ p` is continuous on the paper's segment `[[1/N, 1]]`, because
that segment stays away from `0` (`segmentZeroNotMem`). -/
lemma continuousOn_segmentCpow {N : ℕ} (hN : 1 ≤ N) (p : ℂ) :
    ContinuousOn (fun t : ℝ => (t : ℂ) ^ p) (Set.uIcc (1 / (N : ℝ)) (1 : ℝ)) :=
  (Complex.continuous_ofReal.continuousOn).cpow continuousOn_const
    fun _t ht => Or.inl (segmentMemPos hN ht)

/-- The Mellin weight alone is interval-integrable on `[[1/N, 1]]`. -/
lemma intervalIntegrable_segmentMellinWeight (N : ℕ) (hN : 1 ≤ N) (s : ℂ) :
    IntervalIntegrable (fun t => mellinWeight s t) volume (1 / (N : ℝ)) (1 : ℝ) := by
  unfold mellinWeight
  exact (continuousOn_segmentCpow hN (s - 1)).intervalIntegrable

/-- Every dictionary row's integrand is interval-integrable: the weight times a model power. -/
lemma intervalIntegrable_mellinWeightCpow (N : ℕ) (hN : 1 ≤ N) (s p : ℂ) :
    IntervalIntegrable (fun t => mellinWeight s t * (t : ℂ) ^ p) volume
      (1 / (N : ℝ)) (1 : ℝ) := by
  unfold mellinWeight
  refine ((continuousOn_segmentCpow hN (s - 1)).mul
    (continuousOn_segmentCpow hN p)).intervalIntegrable

/-- The Laplace sum `E1t N` is continuous: a finite sum of exponentials (Definition 16.4). -/
lemma continuous_E1t_segment (N : ℕ) : Continuous (fun t : ℝ => E1t N t) := by
  unfold E1t
  refine continuous_finsetSum _ (fun n hn => ?_)
  have h1 : Continuous (fun t : ℝ => ((n : ℝ) : ℂ) * ((t : ℝ) : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp continuous_id)
  exact continuous_const.mul (Complex.continuous_exp.comp h1.neg)

/-- The Laplace sum `L3t N` is continuous (Definition 16.4). -/
lemma continuous_L3t_segment (N : ℕ) : Continuous (fun t : ℝ => L3t N t) := by
  unfold L3t
  refine continuous_finsetSum _ (fun n hn => ?_)
  have h1 : Continuous (fun t : ℝ => ((n : ℝ) : ℂ) * ((t : ℝ) : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp continuous_id)
  exact continuous_const.mul (Complex.continuous_exp.comp h1.neg)

/-- **The genuine `Eprod` is continuous.**  Contrast this with the *model* factors `E1mean`,
`L3mean` of `PerronProductDecomposition.lean:15,19`, which blow up like `1/log(1/t)` at `t = 1`:
the singularity is an artefact of the asymptotic model, not of the object being approximated. -/
lemma continuous_Eprod_segment (N : ℕ) : Continuous (fun t : ℝ => Eprod N t) :=
  (continuous_E1t_segment N).mul (continuous_L3t_segment N)

/-- ★ The `hE` hypothesis of `segmentMellin_Eprod_sub_mean` and of `segmentMellin_Eprod_sub_main`
holds unconditionally. -/
theorem intervalIntegrable_mellinWeight_Eprod (N : ℕ) (hN : 1 ≤ N) (s : ℂ) :
    IntervalIntegrable (fun t => mellinWeight s t * Eprod N t) volume
      (1 / (N : ℝ)) (1 : ℝ) := by
  unfold mellinWeight
  refine ((continuousOn_segmentCpow hN (s - 1)).mul
    (continuous_Eprod_segment N).continuousOn).intervalIntegrable

/-- The moment polynomials `E1momentPartial N J` and `L3momentPartial N J` are continuous. -/
lemma continuous_EprodThirdClass (N J : ℕ) :
    Continuous (fun t : ℝ => EprodThirdClass N J t) := by
  unfold EprodThirdClass E1momentPartial L3momentPartial
  refine Continuous.mul (continuous_finsetSum _ (fun j hj => ?_))
    (continuous_finsetSum _ (fun j hj => ?_))
  · exact by fun_prop
  · exact by fun_prop

/-- ★ The `h3` hypothesis of `segmentMellin_Eprod_sub_mean` holds unconditionally: the third class
is a polynomial, so it has no endpoint problem at all. -/
theorem intervalIntegrable_mellinWeight_EprodThirdClass (N J : ℕ) (hN : 1 ≤ N) (s : ℂ) :
    IntervalIntegrable (fun t => mellinWeight s t * EprodThirdClass N J t) volume
      (1 / (N : ℝ)) (1 : ℝ) := by
  unfold mellinWeight
  refine ((continuousOn_segmentCpow hN (s - 1)).mul
    (continuous_EprodThirdClass N J).continuousOn).intervalIntegrable

/-- ★★ **Five hypotheses become three.**  `segmentMellin_Eprod_sub_mean` carries five
`IntervalIntegrable` assumptions; two of them (`hE`, `h3`) are theorems.  What remains are exactly
the three whose integrands contain the model factors `E1mean`/`L3mean`, i.e. the ones with the
`1/log(1/t)` singularity at `t = 1`. -/
theorem segmentMellin_Eprod_sub_mean_threeHyps (N J : ℕ) (hN : 1 ≤ N) (s : ℂ)
    (hM : IntervalIntegrable
      (fun t => mellinWeight s t * (E1mean N t * L3mean N t)) volume (1 / (N : ℝ)) (1 : ℝ))
    (h1 : IntervalIntegrable (fun t => mellinWeight s t * EprodFirstClass N J t) volume
      (1 / (N : ℝ)) (1 : ℝ))
    (h2 : IntervalIntegrable (fun t => mellinWeight s t * EprodSecondClass N J t) volume
      (1 / (N : ℝ)) (1 : ℝ)) :
    segmentMellin N (Eprod N) s -
        segmentMellin N (fun t => E1mean N t * L3mean N t) s =
      segmentMellin N (EprodFirstClass N J) s +
        segmentMellin N (EprodSecondClass N J) s +
        segmentMellin N (EprodThirdClass N J) s :=
  segmentMellin_Eprod_sub_mean N J s
    (intervalIntegrable_mellinWeight_Eprod N hN s) hM h1 h2
    (intervalIntegrable_mellinWeight_EprodThirdClass N J hN s)

/-- ★★ **Two hypotheses become one.**  The decomposition that feeds the first-class dictionary row
(`segmentMellin N Eprod − segmentMellin N main = segmentMellin N EprodFirstClass`) needs only the
integrability of the model main term. -/
theorem segmentMellin_Eprod_sub_main_oneHyp (N J : ℕ) (hN : 1 ≤ N) (s : ℂ)
    (hM : IntervalIntegrable
      (fun t => mellinWeight s t * (E1mainPartial N J t * L3mainPartial N J t)) volume
      (1 / (N : ℝ)) (1 : ℝ)) :
    segmentMellin N (Eprod N) s -
        segmentMellin N (fun t => E1mainPartial N J t * L3mainPartial N J t) s =
      segmentMellin N (EprodFirstClass N J) s :=
  segmentMellin_Eprod_sub_main N J s
    (intervalIntegrable_mellinWeight_Eprod N hN s) hM

/-- **The endpoint mechanism** behind `Goldbach.txt:2497`: `log(1/t) ≤ (1-t)/t` is
`Real.log_le_sub_one_of_pos` at `x = 1/t`.  It says the model weight is bounded below by
`1/(1-t)`, i.e. that the paper's `∫_0^L du/u` diverges at `u = 0`. -/
lemma segmentLog_le_div {t : ℝ} (ht0 : 0 < t) :
    Real.log (1 / t) ≤ (1 - t) / t := by
  have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / t)
  have h2 : (1 / t : ℝ) - 1 = (1 - t) / t := by field_simp
  rw [← h2]
  exact h

/-- The model weight dominates `1/(1-t)` on `(0,1)`: `1/(t·log(1/t)) ≥ 1/(1-t)`. -/
lemma one_div_one_sub_le_segmentInvLog {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (1 : ℝ) / (1 - t) ≤ 1 / (t * Real.log (1 / t)) := by
  have h1 : (1 : ℝ) < 1 / t := (one_lt_div ht0).mpr ht1
  have hL : 0 < Real.log (1 / t) := Real.log_pos h1
  have h2 : t * ((1 - t) / t) = 1 - t := by field_simp
  have hmul : t * Real.log (1 / t) ≤ 1 - t := by
    rw [← h2]
    exact mul_le_mul_of_nonneg_left (segmentLog_le_div ht0) ht0.le
  rw [one_div, one_div]
  exact (inv_le_inv₀ (by linarith) (mul_pos ht0 hL)).mpr hmul

/-- The two-sided endpoint bound behind the divergence of the paper's second class: for `t` close
to `1`, `‖(t-1)⁻¹‖ ≤ 2‖1/(t·log(1/t))‖`.  Left of `1` this is `one_div_one_sub_le_segmentInvLog`;
right of `1` it is `t·log t ≤ 2(t-1)`, again `Real.log_le_sub_one_of_pos`. -/
lemma norm_sub_inv_le_two_norm_segmentInvLog {t : ℝ} (h12 : (1 / 2 : ℝ) < t) (ht2 : t < 2) :
    ‖((t : ℝ) - 1)⁻¹‖ ≤ (2 : ℝ) * ‖(1 : ℝ) / (t * Real.log (1 / t))‖ := by
  rcases lt_trichotomy t 1 with hlt | heq | hgt
  · have ht0 : (0 : ℝ) < t := by linarith
    have h1 : (1 : ℝ) < 1 / t := (one_lt_div ht0).mpr hlt
    have hL : (0 : ℝ) < Real.log (1 / t) := Real.log_pos h1
    have hpos : (0 : ℝ) < t * Real.log (1 / t) := mul_pos ht0 hL
    have he1 : ‖((t : ℝ) - 1)⁻¹‖ = 1 / (1 - t) := by
      rw [norm_inv, Real.norm_eq_abs, abs_of_neg (by linarith : (t : ℝ) - 1 < 0), neg_sub,
        inv_eq_one_div]
    have he2 : ‖(1 : ℝ) / (t * Real.log (1 / t))‖ = 1 / (t * Real.log (1 / t)) := by
      rw [Real.norm_eq_abs, abs_of_nonneg ((one_div_nonneg).mpr hpos.le)]
    have hb : (1 : ℝ) / (1 - t) ≤ 1 / (t * Real.log (1 / t)) :=
      one_div_one_sub_le_segmentInvLog ht0 hlt
    have hy : (0 : ℝ) ≤ 1 / (t * Real.log (1 / t)) := (one_div_nonneg).mpr hpos.le
    linarith
  · subst heq
    simp
  · have ht0 : (0 : ℝ) < t := by linarith
    have hlogt : (0 : ℝ) < Real.log t := Real.log_pos (by linarith)
    have hlg : Real.log (1 / t) = -Real.log t := by rw [← inv_eq_one_div, Real.log_inv]
    have he1 : ‖((t : ℝ) - 1)⁻¹‖ = 1 / (t - 1) := by
      rw [norm_inv, Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < t - 1), inv_eq_one_div]
    have he2 : ‖(1 : ℝ) / (t * Real.log (1 / t))‖ = 1 / (t * Real.log t) := by
      rw [hlg, mul_neg, norm_div, norm_one, norm_neg, norm_mul, Real.norm_eq_abs, abs_of_pos ht0,
        Real.norm_eq_abs, abs_of_pos hlogt]
    have key : t * Real.log t ≤ (2 : ℝ) * (t - 1) := by
      have hl : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht0
      have h1 : t * Real.log t ≤ t * (t - 1) := mul_le_mul_of_nonneg_left hl ht0.le
      have h2 : t * (t - 1) ≤ (2 : ℝ) * (t - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith : (0 : ℝ) ≤ t - 1)
      linarith
    have hb : (1 : ℝ) / (t - 1) ≤ (2 : ℝ) / (t * Real.log t) :=
      (div_le_div_iff₀ (by linarith) (mul_pos ht0 hlogt)).mpr (by rw [one_mul]; exact key)
    have hmul2 : (2 : ℝ) / (t * Real.log t) = (2 : ℝ) * (1 / (t * Real.log t)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, one_mul]
    linarith [he1, he2, hb, hmul2]

/-- ★★ **The paper's second-class Mellin integral does not converge.**
`Goldbach.txt:2497` writes `F_j(s) = ∫_{1/N}^1 t^{s+j-2}/log(1/t) dt = ∫_0^L e^{-(s+j-1)u} du/u`;
the right-hand side diverges at `u = 0` and the left-hand side diverges at `t = 1`.  Formalized for
the weight itself: `t ↦ 1/(t·log(1/t))` is not interval-integrable on `[1/2, 1]`.  Engine:
`not_intervalIntegrable_of_sub_inv_isBigO_punctured`
(`Mathlib/Analysis/SpecialFunctions/NonIntegrable.lean:173`). -/
theorem not_intervalIntegrable_segmentInvLog :
    ¬ IntervalIntegrable (fun t : ℝ => 1 / (t * Real.log (1 / t))) volume (1 / 2) (1 : ℝ) := by
  have huv : ∀ᶠ (t : ℝ) in nhds (1 : ℝ), t ∈ Set.Ioo (1 / 2 : ℝ) (2 : ℝ) := by
    apply IsOpen.mem_nhds isOpen_Ioo
    norm_num
  refine not_intervalIntegrable_of_sub_inv_isBigO_punctured
    (Asymptotics.IsBigO.of_bound 2
      ((huv.filter_mono nhdsWithin_le_nhds).mono fun t ht =>
        norm_sub_inv_le_two_norm_segmentInvLog ht.1 ht.2))
    (by norm_num) Set.right_mem_uIcc


/-- ★ The same divergence on every paper segment with `2 ≤ N`: integrability on `[[1/N, 1]]` would
restrict to the subinterval `[1/2, 1]`. -/
theorem not_intervalIntegrable_segmentInvLog_of_le {N : ℕ} (hN : 2 ≤ N) :
    ¬ IntervalIntegrable (fun t : ℝ => 1 / (t * Real.log (1 / t))) volume (1 / (N : ℝ)) (1 : ℝ) := by
  intro h
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega : 0 < N)
  have hinv : (1 : ℝ) / (N : ℝ) ≤ 1 / 2 := by
    refine (div_le_div_iff₀ hN0 (by norm_num : (0 : ℝ) < (2 : ℝ))).mpr ?_
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith :
      (1 : ℝ) / (N : ℝ) ≤ (1 : ℝ))] at h
  exact not_intervalIntegrable_segmentInvLog
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num :
      (1 / 2 : ℝ) ≤ (1 : ℝ))).mpr
      (h.mono_set (Set.Ioc_subset_Ioc hinv (le_refl _))))



/-! **§2abq — the `E1mean`/`L3mean` endpoint obstruction, now in `ℂ`**

§2abp proved the *real* model function `t ↦ 1/(t·log(1/t))` non-integrable.  `E1mean` and `L3mean`
are however `ℂ`-valued and use `Complex.log`, so this section closes that gap and identifies which
constant is responsible.

Delivered, unconditionally:
* the two bridges `complexLog_ofReal` (`Complex.log = Real.log` on positive reals, via
  `Complex.log_re`/`Complex.log_im`/`Complex.arg_ofReal_of_nonneg`) and `complexModel_eq_ofReal`
  (`norm_complexModel_eq`, `complexModel_re`): the complex model factor of `E1mean` *is* the real
  model function of §2abp;
* `not_intervalIntegrable_complexModel` (N ≥ 2) — transported through `Integrable.re`, so no
  ℝ↔ℂ integrability transfer is needed;
* ★★ `not_intervalIntegrable_E1mean` (N ≥ 2): the paper's own `E1mean` is not interval-integrable on
  `[1/N, 1]`, because it differs from the model factor by the integrable
  `1/((logN N)·t) - constC3` (`intervalIntegrable_segmentE1meanCorr`);
* `continuousAt_segmentLogInv`, `continuousAt_segmentL3mean`, `continuousOn_segmentL3mean`,
  `intervalIntegrable_segmentL3mean`, `L3mean_one`, `tendsto_L3mean_one`,
  `eventually_norm_L3mean_gt_half`: `L3mean` is continuous on the segment and tends to `constC0` at
  `t = 1`, so the whole obstruction sits in `E1mean`;
* ★★★ `not_intervalIntegrable_segmentModelProd`: for `N ≥ 2` and `constC0 ≠ 0` the model product
  `(1/((t:ℂ)·Complex.log(1/(t:ℂ)))) · L3mean N t` is not interval-integrable, quantitatively
  dominating `‖(t-1)⁻¹‖·‖constC0‖/4` near `t = 1`.  This turns the `hM` hypothesis of
  `segmentMellin_Eprod_sub_mean` / `segmentMellin_Eprod_sub_main_oneHyp` into the *condition*
  `constC0 = 0` on the `opaque` constant of `Chapter18_PoleCancellation.lean:59`.

Not done here: the converse direction (`constC0 = 0 ⇒` the model product *is* integrable) — the
equality after cancelling `log(1/t)` holds only for `t ≠ 1`, so it needs an a.e. transfer
(`Integrable.congr` with `volume {1} = 0`) rather than `IntervalIntegrable.congr`; the `h1`, `h2`
hypotheses of `segmentMellin_Eprod_sub_mean` (which mix `E1mean` with the moment polynomials) are
settled by `not_intervalIntegrable_E1mean` only after the same `constC0`-free split; and of course
`Vmin_31_perron_axiom`, `pnt_effective`, `siegel_walfisz`, `vinogradov_korobov_L_bound` are
untouched.
-/



/-- Casting commutes with the reciprocal. -/
lemma coe_one_div_coe {t : ℝ} : (1 : ℂ) / (t : ℂ) = ((1 / t : ℝ) : ℂ) :=
  (map_div₀ (algebraMap ℝ ℂ) (1 : ℝ) t).symm

/-- **Bridge 1.**  On a positive real, the complex logarithm is the coerced real logarithm.  Engine:
`Complex.ext` with `Complex.log_re` (where `‖(x:ℂ)‖ = |x|`) and `Complex.log_im` (`arg = 0`). -/
lemma complexLog_ofReal {x : ℝ} (hx : 0 < x) : Complex.log (x : ℂ) = (Real.log x : ℂ) := by
  refine Complex.ext_iff.mpr ⟨?_, ?_⟩
  · rw [Complex.log_re, norm_real, Real.norm_eq_abs, abs_of_nonneg hx.le, Complex.ofReal_re]
  · rw [Complex.log_im, Complex.arg_ofReal_of_nonneg hx.le, Complex.ofReal_im]

/-- **Bridge 2.**  The complex model factor of `E1mean` (`PerronProductDecomposition.lean:17`) is
literally the real function `t ↦ 1/(t·log(1/t))` whose non-integrability was proved in §2abp. -/
lemma complexModel_eq_ofReal {t : ℝ} (ht : 0 < t) :
    1 / ((t : ℂ) * Complex.log (1 / (t : ℂ))) = ((1 : ℝ) / (t * Real.log (1 / t)) : ℂ) := by
  rw [coe_one_div_coe, complexLog_ofReal ((one_div_pos).mpr ht), ← Complex.ofReal_mul,
    ← Complex.ofReal_one, ← Complex.ofReal_div]

/-- The real part of the complex model factor is the real model function of §2abp. -/
lemma complexModel_re {t : ℝ} (ht : 0 < t) :
    (1 / ((t : ℂ) * Complex.log (1 / (t : ℂ)))).re = (1 : ℝ) / (t * Real.log (1 / t)) := by
  rw [complexModel_eq_ofReal ht]
  simp

/-- ★★ **The complex model factor is not interval-integrable** on every paper segment with `2 ≤ N`.
This is §2abp's `not_intervalIntegrable_segmentInvLog_of_le` transported to `ℂ` through
`complexModel_eq_ofReal`: the real part of the complex integrand *is* the real model function, and
`Integrable.re` preserves interval-integrability, so a convergent complex integral would give a
convergent real one.  (The complex model is genuinely complex off `t > 0`: there `Complex.log` picks
up the branch value `π i` — irrelevant here because the segment is positive by `segmentMemPos`.) -/
theorem not_intervalIntegrable_complexModel {N : ℕ} (hN2 : 2 ≤ N) :
    ¬ IntervalIntegrable (fun t : ℝ => 1 / ((t : ℂ) * Complex.log (1 / (t : ℂ)))) volume
      (1 / (N : ℝ)) (1 : ℝ) := by
  intro h
  have hN : (1 : ℕ) ≤ N := by omega
  have hle : (1 : ℝ) / (N : ℝ) ≤ (1 : ℝ) := by
    rw [div_le_one (Nat.cast_pos.mpr (by omega : 0 < N))]
    exact_mod_cast (by omega : 1 ≤ N)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle] at h
  have hre : IntervalIntegrable
      (fun t : ℝ => (1 / ((t : ℂ) * Complex.log (1 / (t : ℂ)))).re) volume (1 / (N : ℝ)) (1 : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact h.re
  have hreal : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (t * Real.log (1 / t))) volume
      (1 / (N : ℝ)) (1 : ℝ) :=
    hre.congr fun t ht => by
      have ht0 : (0 : ℝ) < t := by
        rcases Set.mem_uIoc.mp ht with h | h <;> linarith [show (0 : ℝ) < 1 / (N : ℝ) from
          one_div_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < N))]
      exact complexModel_re ht0
  exact not_intervalIntegrable_segmentInvLog_of_le hN2 hreal

/-- The bounded correction `1/((logN N)·t)` of `E1mean` is interval-integrable: the segment avoids
`t = 0` (`segmentMemPos`) and `logN N ≠ 0` for `N ≥ 2`. -/
lemma intervalIntegrable_segmentE1meanCorr (N : ℕ) (hN : 1 ≤ N) (hN2 : 2 ≤ N) :
    IntervalIntegrable (fun t : ℝ => (1 : ℂ) / ((logN N : ℂ) * (t : ℂ))) volume
      (1 / (N : ℝ)) (1 : ℝ) := by
  have hLr : (logN N : ℝ) ≠ 0 := by
    rw [logN]
    refine Real.log_ne_zero_of_pos_of_ne_one (Nat.cast_pos.mpr (by omega : 0 < N)) ?_
    intro he
    exact absurd he (by exact_mod_cast (by omega : (N : ℕ) ≠ 1))
  have hL : (logN N : ℂ) ≠ 0 := fun he => hLr (by rw [Complex.ofReal_eq_zero] at he; exact he)
  have hd : ContinuousOn (fun t : ℝ => (logN N : ℂ) * (t : ℂ))
      (Set.uIcc (1 / (N : ℝ)) (1 : ℝ)) :=
    continuousOn_const.mul Complex.continuous_ofReal.continuousOn
  have hn : ∀ t ∈ Set.uIcc (1 / (N : ℝ)) (1 : ℝ), (logN N : ℂ) * (t : ℂ) ≠ 0 := fun t ht =>
    mul_ne_zero hL (by exact_mod_cast (segmentMemPos hN ht).ne')
  exact ((continuousOn_const (s := Set.uIcc (1 / (N : ℝ)) (1 : ℝ))).div hd hn).intervalIntegrable

/-- ★★ **The paper's `E1mean` is not interval-integrable** on `[1/N, 1]` for `N ≥ 2`.  It differs
from the non-integrable model factor only by the integrable correction
`1/((logN N)·t) - constC3` (`PerronProductDecomposition.lean:17-18`), and `IntervalIntegrable` is
closed under addition.  Thus the hypotheses of `segmentMellin_Eprod_sub_mean` that mention `E1mean`
are *false*, not merely unproved. -/
theorem not_intervalIntegrable_E1mean {N : ℕ} (hN2 : 2 ≤ N) :
    ¬ IntervalIntegrable (fun t : ℝ => E1mean N t) volume (1 / (N : ℝ)) (1 : ℝ) := by
  intro h
  have hN : (1 : ℕ) ≤ N := by omega
  have hB : IntervalIntegrable (fun t : ℝ => (1 : ℂ) / ((logN N : ℂ) * (t : ℂ))) volume
    (1 / (N : ℝ)) (1 : ℝ) := intervalIntegrable_segmentE1meanCorr N hN hN2
  have hC : IntervalIntegrable (fun _t : ℝ => (constC3 : ℂ)) volume (1 / (N : ℝ)) (1 : ℝ) :=
    continuousOn_const.intervalIntegrable
  have heq : (fun t : ℝ => 1 / ((t : ℂ) * Complex.log (1 / (t : ℂ)))) =
      (fun t : ℝ => E1mean N t + 1 / ((logN N : ℂ) * (t : ℂ)) - (constC3 : ℂ)) := by
    funext t
    unfold E1mean
    abel
  refine not_intervalIntegrable_complexModel hN2 ?_
  rw [heq]
  exact (h.add hB).sub hC

/-- `Complex.log (1/(t:ℂ))` is continuous at every positive real `t`.  The branch cut of
`Complex.log` is the non-positive real axis, which the image `1/(t:ℂ)`, `t > 0`, avoids; the proof
routes through Bridge 1 and the real logarithm. -/
lemma continuousAt_segmentLogInv {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun t : ℝ => Complex.log (1 / (t : ℂ))) x := by
  have hev : ∀ᶠ (t : ℝ) in nhds x, 0 < t := by
    apply IsOpen.mem_nhds isOpen_Ioi
    exact hx
  have h1 : ContinuousAt (fun t : ℝ => (1 : ℝ) / t) x :=
    continuousAt_const.div continuousAt_id (ne_of_gt hx)
  have hc : ContinuousAt (fun t : ℝ => ((Real.log (1 / t) : ℝ) : ℂ)) x :=
    Complex.continuous_ofReal.continuousAt.comp
      ((Real.continuousAt_log (ne_of_gt ((one_div_pos).mpr hx))).comp h1)
  have haeq : (fun t : ℝ => Complex.log (1 / (t : ℂ))) =ᶠ[nhds x]
      (fun t : ℝ => ((Real.log (1 / t) : ℝ) : ℂ)) := by
    filter_upwards [hev] with t ht
    rw [coe_one_div_coe]
    rw [← complexLog_ofReal ((one_div_pos).mpr ht)]
  exact hc.congr_of_eventuallyEq haeq

/-- The second model factor `L3mean` (`PerronProductDecomposition.lean:21`) is continuous at every
positive real: the endpoint `t = 1` is *not* a singularity of `L3mean`. -/
lemma continuousAt_segmentL3mean {N : ℕ} {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun t : ℝ => L3mean N t) x := by
  unfold L3mean
  exact ((continuousAt_const.mul (continuousAt_segmentLogInv hx)).add continuousAt_const).div
    Complex.continuous_ofReal.continuousAt (by exact_mod_cast hx.ne')

/-- The second model factor is continuous on every paper segment. -/
theorem continuousOn_segmentL3mean (N : ℕ) (hN : 1 ≤ N) :
    ContinuousOn (fun t : ℝ => L3mean N t) (Set.uIcc (1 / (N : ℝ)) (1 : ℝ)) :=
  fun _t ht => (continuousAt_segmentL3mean (segmentMemPos hN ht)).continuousWithinAt

/-- ★ Hence the endpoint obstruction of the paper's `E1mean · L3mean` main term sits **entirely** in
`E1mean` (`not_intervalIntegrable_E1mean`), not in `L3mean`. -/
theorem intervalIntegrable_segmentL3mean (N : ℕ) (hN : 1 ≤ N) :
    IntervalIntegrable (fun t : ℝ => L3mean N t) volume (1 / (N : ℝ)) (1 : ℝ) :=
  (continuousOn_segmentL3mean N hN).intervalIntegrable

/-- `L3mean N 1 = constC0`: the endpoint value of the second model factor, i.e. the coefficient of
the `1/log(1/t)` singularity in the product `E1mean · L3mean`. -/
lemma L3mean_one (N : ℕ) : L3mean N 1 = (constC0 : ℂ) := by
  unfold L3mean
  simp



/-- **Bridge 3.**  The complex model factor and the real model function of §2abp have the same norm.
The right-hand side of `complexModel_eq_ofReal` elaborates with the coercion pushed to the leaves, so
`norm_real` needs the casts recollected first. -/
lemma norm_complexModel_eq {t : ℝ} (ht : 0 < t) :
    ‖(1 : ℂ) / ((t : ℂ) * Complex.log (1 / (t : ℂ)))‖ = ‖(1 : ℝ) / (t * Real.log (1 / t))‖ := by
  rw [complexModel_eq_ofReal ht, ← Complex.ofReal_mul, ← Complex.ofReal_div, norm_real]

/-- `L3mean N` tends to its endpoint value `constC0` as `t → 1` (`L3mean_one`). -/
lemma tendsto_L3mean_one (N : ℕ) :
    Tendsto (fun t : ℝ => L3mean N t) (nhds (1 : ℝ)) (nhds (constC0 : ℂ)) := by
  have hc : ContinuousAt (fun t : ℝ => L3mean N t) (1 : ℝ) :=
    continuousAt_segmentL3mean (by norm_num : (0 : ℝ) < 1)
  have h2 : Tendsto (fun t : ℝ => L3mean N t) (nhds (1 : ℝ)) (nhds (L3mean N 1)) := hc.tendsto
  rw [L3mean_one N] at h2
  exact h2

/-- Near `t = 1` the second model factor stays away from `0`, so it cannot cancel the
`1/log(1/t)` singularity of the first one. -/
lemma eventually_norm_L3mean_gt_half {N : ℕ} (hC0 : (constC0 : ℂ) ≠ 0) :
    ∀ᶠ (t : ℝ) in nhds (1 : ℝ), ‖L3mean N t‖ > ‖(constC0 : ℂ)‖ / 2 := by
  have hb0 : ∀ᶠ (y : ℂ) in nhds (constC0 : ℂ),
      y ∈ Metric.ball (constC0 : ℂ) (‖(constC0 : ℂ)‖ / 2) :=
    Metric.ball_mem_nhds (constC0 : ℂ) (by positivity : (0 : ℝ) < ‖(constC0 : ℂ)‖ / 2)
  have hb : ∀ᶠ (y : ℂ) in nhds (constC0 : ℂ), ‖y‖ > ‖(constC0 : ℂ)‖ / 2 :=
    hb0.mono fun y hy => by
      have hd : ‖y - (constC0 : ℂ)‖ < ‖(constC0 : ℂ)‖ / 2 := by
        rw [← dist_eq_norm]
        exact Metric.mem_ball.mp hy
      have h2 : ‖(constC0 : ℂ)‖ ≤ ‖(constC0 : ℂ) - y‖ + ‖y‖ := by
        have := dist_triangle (constC0 : ℂ) y (0 : ℂ)
        simpa [dist_eq_norm] using this
      linarith [norm_sub_rev (constC0 : ℂ) y]
  exact (tendsto_L3mean_one N).eventually hb

/-- ★★★ **The decisive dichotomy.**  For `N ≥ 2` the model main term `E1mean · L3mean` of the paper's
decomposition (`Goldbach.txt:2472-2516`; this repository
`PerronProductDecomposition.lean:17-22`) is interval-integrable on `[1/N, 1]` **only if**
`constC0 = 0`.  Quantitatively its norm dominates `‖(t-1)⁻¹‖ · ‖constC0‖ / 4` near `t = 1`.  Combined
with `segmentMellin_Eprod_sub_main_oneHyp` this shows that the hypothesis `hM` there is not an
incidental regularity assumption but a condition on the (here `opaque`) constant `constC0`. -/
theorem not_intervalIntegrable_segmentModelProd {N : ℕ} (hN2 : 2 ≤ N)
    (hC0 : (constC0 : ℂ) ≠ 0) :
    ¬ IntervalIntegrable
      (fun t : ℝ => (1 / ((t : ℂ) * Complex.log (1 / (t : ℂ)))) * L3mean N t) volume
      (1 / (N : ℝ)) (1 : ℝ) := by
  intro h
  have hC0n : (0 : ℝ) < ‖(constC0 : ℂ)‖ := norm_pos_iff.mpr hC0
  have hne : (1 / (N : ℝ) : ℝ) ≠ (1 : ℝ) := by
    intro he
    rw [div_eq_iff (Nat.cast_ne_zero.mpr (by omega : (N : ℕ) ≠ 0))] at he
    norm_num at he
    linarith [show (2 : ℝ) ≤ (N : ℝ) from by exact_mod_cast hN2]
  have hI : ∀ᶠ (t : ℝ) in nhds (1 : ℝ), t ∈ Set.Ioo (1 / 2 : ℝ) (2 : ℝ) := by
    apply IsOpen.mem_nhds isOpen_Ioo
    norm_num
  have huv : ∀ᶠ (t : ℝ) in nhds (1 : ℝ),
      t ∈ Set.Ioo (1 / 2 : ℝ) (2 : ℝ) ∧ ‖L3mean N t‖ > ‖(constC0 : ℂ)‖ / 2 :=
    Filter.Eventually.and hI (eventually_norm_L3mean_gt_half hC0)
  have hbig : (fun x : ℝ => (x - (1 : ℝ))⁻¹) =O[nhdsWithin (1 : ℝ) ({1} : Set ℝ)ᶜ]
      (fun t : ℝ => (1 / ((t : ℂ) * Complex.log (1 / (t : ℂ)))) * L3mean N t) :=
    Asymptotics.IsBigO.of_bound ((4 : ℝ) / ‖(constC0 : ℂ)‖)
      ((huv.filter_mono nhdsWithin_le_nhds).mono fun t ht => by
        have ht0 : (0 : ℝ) < t := by linarith [ht.1.1]
        have h2 : ‖(1 : ℝ) / (t * Real.log (1 / t))‖ =
            ‖(1 : ℂ) / ((t : ℂ) * Complex.log (1 / (t : ℂ)))‖ := (norm_complexModel_eq ht0).symm
        have h3 : ‖(1 / ((t : ℂ) * Complex.log (1 / (t : ℂ)))) * L3mean N t‖ =
            ‖(1 : ℂ) / ((t : ℂ) * Complex.log (1 / (t : ℂ)))‖ * ‖L3mean N t‖ := norm_mul _ _
        have hL : (1 : ℝ) ≤ (2 : ℝ) / ‖(constC0 : ℂ)‖ * ‖L3mean N t‖ := by
          have hp : (0 : ℝ) < (2 : ℝ) / ‖(constC0 : ℂ)‖ := div_pos (by norm_num) hC0n
          have h9 : (2 : ℝ) / ‖(constC0 : ℂ)‖ * (‖(constC0 : ℂ)‖ / 2) = 1 := by
            field_simp
          have := mul_lt_mul_of_pos_left ht.2 hp
          linarith
        have hn : (0 : ℝ) ≤ ‖(1 : ℂ) / ((t : ℂ) * Complex.log (1 / (t : ℂ)))‖ := norm_nonneg _
        have h7 : (2 : ℝ) / ‖(constC0 : ℂ)‖ *
            (‖(1 : ℂ) / ((t : ℂ) * Complex.log (1 / (t : ℂ)))‖ * ‖L3mean N t‖)
            = ‖(1 : ℂ) / ((t : ℂ) * Complex.log (1 / (t : ℂ)))‖ *
              ((2 : ℝ) / ‖(constC0 : ℂ)‖ * ‖L3mean N t‖) := by rw [mul_left_comm]
        have h8 : ‖(1 : ℂ) / ((t : ℂ) * Complex.log (1 / (t : ℂ)))‖ * 1 ≤
            ‖(1 : ℂ) / ((t : ℂ) * Complex.log (1 / (t : ℂ)))‖ *
              ((2 : ℝ) / ‖(constC0 : ℂ)‖ * ‖L3mean N t‖) :=
          mul_le_mul_of_nonneg_left hL hn
        rw [mul_one] at h8
        have hE : ‖(1 : ℝ) / (t * Real.log (1 / t))‖ ≤
            (2 : ℝ) / ‖(constC0 : ℂ)‖ *
              ‖(1 / ((t : ℂ) * Complex.log (1 / (t : ℂ)))) * L3mean N t‖ := by
          rw [h2, h3, h7]
          exact h8
        have hF : ∀ x : ℝ, (4 : ℝ) / ‖(constC0 : ℂ)‖ * x =
            (2 : ℝ) * ((2 : ℝ) / ‖(constC0 : ℂ)‖ * x) := by
          intro x
          field_simp
          ring
        refine le_trans (norm_sub_inv_le_two_norm_segmentInvLog ht.1.1 ht.1.2) ?_
        rw [hF]
        exact mul_le_mul_of_nonneg_left hE (by norm_num : (0 : ℝ) ≤ 2))
  exact not_intervalIntegrable_of_sub_inv_isBigO_punctured hbig hne Set.right_mem_uIcc h

/-!
### §2abr — the `constC0` dichotomy closes (⟸ direction)

§2abq proved, for `N ≥ 2`,
`¬ IntervalIntegrable (fun t => 1 / (t * log (1/t)) * L3mean N t) volume (1/N) 1` under the
hypothesis `(constC0 : ℂ) ≠ 0` (the "⟹" half of the paper's discriminant test `hM`).  This section
delivers the missing "⟸" half and hence the full dichotomy.

Delivered, unconditionally:
* `complexLog_inv_ne_zero` : `0 < t → t ≠ 1 → Complex.log (1/t) ≠ 0`.  The branch value `π·I` never
  occurs because `1/t` is a positive real, so the log vanishes only at `t = 1`.
* `modelProd_cancel` : if `(constC0 : ℂ) = 0` then for `0 < t`, `t ≠ 1` the two `log(1/t)` factors
  cancel and the model product is exactly `-(M1U (paramP N)) / t²`.
* `intervalIntegrable_segmentCanc` : `t ↦ c / t²` is continuous (hence interval-integrable) on the
  whole segment `[[1/N, 1]]`.
* `intervalIntegrable_segmentModelProd_of_constC0` : `constC0 = 0 →` integrability.  The cancellation
  is only pointwise-on-`t ≠ 1`, i.e. it fails at the single endpoint `t = 1` (where the product is `0`
  but the cancelled form is `-(M1U (paramP N))`), so the upgrade goes through measure theory:
  `Integrable.congr` on `volume.restrict (Ioc (1/N) 1 \ {1})`, where the identity holds everywhere,
  then `Measure.restrict_congr_set` with `Real.volume_singleton` to put the endpoint back.
* `intervalIntegrable_segmentModelProd_iff` : for `N ≥ 2` the model product is interval-integrable on
  the segment **iff** `constC0 = 0`.  This is the paper's `hM`-hypothesis rewritten as an algebraic
  condition on the constant term.

Not done here: nothing about `constC0` itself is proved.  Whether `constC0 = 0` is the content of the
`Chapter18` `opaque constC0 : ℝ`, i.e. of the constant-term bookkeeping in the pole-cancellation
argument; the dichotomy above is exactly the reduction of that question to integrability.  The
integral *value* (not just integrability) of the model product is also not computed here.
-/

/-- The complex log factor `Complex.log (1/(t:ℂ))` vanishes only at `t = 1`. -/
lemma complexLog_inv_ne_zero {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    Complex.log (1 / (t : ℂ)) ≠ 0 := by
  have hinv1 : (1 : ℝ) / t ≠ 1 := by
    intro he
    have h2 : (1 : ℝ) = t := by
      have h3 : (1 / t : ℝ) * t = 1 * t := congr_arg (fun x : ℝ => x * t) he
      field_simp at h3
      exact h3
    exact ht1 h2.symm
  rw [coe_one_div_coe, complexLog_ofReal ((one_div_pos).mpr ht)]
  exact_mod_cast (Real.log_ne_zero_of_pos_of_ne_one ((one_div_pos).mpr ht) hinv1)

/-- **Cancellation.** When `constC0 = 0` the model product collapses to `c / t²` off `t = 1`. -/
lemma modelProd_cancel {N : ℕ} (h0 : (constC0 : ℂ) = 0) {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    (1 / ((t : ℂ) * Complex.log (1 / (t : ℂ)))) * L3mean N t =
      (-(M1U (paramP N : ℝ) : ℂ)) / ((t : ℂ) * (t : ℂ)) := by
  have hℓ : Complex.log (1 / (t : ℂ)) ≠ 0 := complexLog_inv_ne_zero ht ht1
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  unfold L3mean
  rw [h0, add_zero]
  field_simp [hℓ, ht0]

/-- The cancelled model `t ↦ c / t²` is integrable on the whole segment. -/
lemma intervalIntegrable_segmentCanc (N : ℕ) (hN : 1 ≤ N) (c : ℂ) :
    IntervalIntegrable (fun t : ℝ => c / ((t : ℂ) * (t : ℂ))) volume (1 / (N : ℝ)) (1 : ℝ) := by
  have hd : ContinuousOn (fun t : ℝ => (t : ℂ) * (t : ℂ))
      (Set.uIcc (1 / (N : ℝ)) (1 : ℝ)) :=
    Complex.continuous_ofReal.continuousOn.mul Complex.continuous_ofReal.continuousOn
  have hn : ∀ t ∈ Set.uIcc (1 / (N : ℝ)) (1 : ℝ), (t : ℂ) * (t : ℂ) ≠ 0 := fun t ht =>
    mul_ne_zero (by exact_mod_cast (segmentMemPos hN ht).ne')
      (by exact_mod_cast (segmentMemPos hN ht).ne')
  exact ((continuousOn_const (s := Set.uIcc (1 / (N : ℝ)) (1 : ℝ))).div hd hn).intervalIntegrable

/-- **§2abr main (⟸).** `constC0 = 0` makes the model product integrable: the only bad point
`t = 1` is a null set, so the pointwise cancellation upgrades to an a.e. identity. -/
theorem intervalIntegrable_segmentModelProd_of_constC0 {N : ℕ} (hN : 1 ≤ N)
    (h0 : (constC0 : ℂ) = 0) :
    IntervalIntegrable (fun t : ℝ => (1 / ((t : ℂ) * Complex.log (1 / (t : ℂ)))) * L3mean N t)
      volume (1 / (N : ℝ)) (1 : ℝ) := by
  have hle : (1 : ℝ) / (N : ℝ) ≤ (1 : ℝ) := by
    rw [div_le_one (Nat.cast_pos.mpr (by omega : 0 < N))]
    exact_mod_cast (by omega : 1 ≤ N)
  have h0N : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < N))
  set c := (-(M1U (paramP N : ℝ) : ℂ)) with hc
  set s := Set.Ioc (1 / (N : ℝ)) (1 : ℝ) \ ({1} : Set ℝ) with hs
  have hbase : Integrable (fun t : ℝ => c / ((t : ℂ) * (t : ℂ)))
      (volume.restrict (Set.Ioc (1 / (N : ℝ)) (1 : ℝ))) := by
    show IntegrableOn (fun t : ℝ => c / ((t : ℂ) * (t : ℂ))) (Set.Ioc (1 / (N : ℝ)) (1 : ℝ)) volume
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp
      (intervalIntegrable_segmentCanc N hN c)
  have hsub : s ⊆ Set.Ioc (1 / (N : ℝ)) (1 : ℝ) := by
    intro x hx
    exact ((Set.mem_sdiff x).mp hx).1
  have hmono : Integrable (fun t : ℝ => c / ((t : ℂ) * (t : ℂ))) (volume.restrict s) :=
    hbase.mono_measure (Measure.restrict_mono_set volume hsub)
  have hsMeas : MeasurableSet s := by
    rw [hs]
    exact measurableSet_Ioc.diff (measurableSet_singleton (1 : ℝ))
  have hae : ∀ᵐ (t : ℝ) ∂volume.restrict s,
      (fun x : ℝ => c / ((x : ℂ) * (x : ℂ))) t =
        (fun x : ℝ => (1 / ((x : ℂ) * Complex.log (1 / (x : ℂ)))) * L3mean N x) t := by
    rw [ae_restrict_iff' hsMeas]
    refine ae_of_all volume fun t ht => ?_
    rw [hs] at ht
    rcases (Set.mem_sdiff t).mp ht with ⟨h1o, hnot⟩
    rw [Set.mem_Ioc] at h1o
    have hpos : (0 : ℝ) < t := lt_trans h0N h1o.1
    have ht1 : t ≠ (1 : ℝ) := by simpa using hnot
    show c / ((t : ℂ) * (t : ℂ)) =
      (1 / ((t : ℂ) * Complex.log (1 / (t : ℂ)))) * L3mean N t
    rw [hc]
    exact (modelProd_cancel h0 hpos ht1).symm
  have hcan : Integrable
      (fun t : ℝ => (1 / ((t : ℂ) * Complex.log (1 / (t : ℂ)))) * L3mean N t) (volume.restrict s) :=
    Integrable.congr hmono hae
  have hmeas : volume.restrict (Set.Ioc (1 / (N : ℝ)) (1 : ℝ)) = volume.restrict s := by
    rw [hs]
    exact Measure.restrict_congr_set (sdiff_null_ae_eq_self Real.volume_singleton).symm
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
  show Integrable
    (fun t : ℝ => (1 / ((t : ℂ) * Complex.log (1 / (t : ℂ)))) * L3mean N t)
    (volume.restrict (Set.Ioc (1 / (N : ℝ)) (1 : ℝ)))
  rw [hmeas]
  exact hcan

/-- **§2abr dichotomy.** For `N ≥ 2` the model product is integrable exactly when `constC0 = 0`. -/
theorem intervalIntegrable_segmentModelProd_iff {N : ℕ} (hN2 : 2 ≤ N) :
    IntervalIntegrable (fun t : ℝ => (1 / ((t : ℂ) * Complex.log (1 / (t : ℂ)))) * L3mean N t)
      volume (1 / (N : ℝ)) (1 : ℝ) ↔ (constC0 : ℂ) = 0 := by
  constructor
  · intro h
    by_contra hn
    exact not_intervalIntegrable_segmentModelProd hN2 hn h
  · intro h0
    exact intervalIntegrable_segmentModelProd_of_constC0 (by omega : 1 ≤ N) h0
/-!
### §2abs — cut-off segments `t0 < 1`: integrability and the closed form, with no `constC0` hypothesis

§2abr ended with the dichotomy "the model product is interval-integrable on the *full* segment
`[[1/N, 1]]` iff `constC0 = 0`".  Re-reading the paper shows that this hypothesis is **not** available,
so the full segment is the wrong object.  `Goldbach.txt:450` declares `c_0` to be one of the "effective
absolute constants" whose "values may differ from place to place"; `Goldbach.txt:455` specialises it for
(18.1) as "the absolute constant of the asymptotic formula for `L_3(t)`"; and the display at
`Goldbach.txt:2402` keeps the term `+ c_0 / t` — nothing in the paper sets `c_0 = 0`.  Meanwhile the
model `E_1` term of `Goldbach.txt:2420` is `+1/(t·log(1/t))`, which diverges at the *right* endpoint
`t = 1` (the paper's own range statement at `:2400` and `:2418` is the closed interval `1/N ≤ t ≤ 1`, and
`Goldbach.txt:2432` remarks only on the left endpoint: "(not applicable as `t → 0`) … so (18.2) is used
only on `t ∈ [1/N, 1]`").  Hence the product model carries `c_0/(t²·log(1/t)) ~ c_0/(1-t)` at `t = 1`
and is not integrable there unless the segment is **cut off**: the paper's segment representations must be
read as limits `t0 → 1⁻`.  This section delivers exactly that, unconditionally: integrability and the
closed form on `[[1/N, t0]]` for every `t0 < 1`, with no hypothesis on `constC0`.

Delivered, unconditionally:
* `segmentMemSub` : every point of `[[1/N, t0]]` with `1 ≤ N`, `1/N ≤ t0 < 1` satisfies `0 < t < 1`.
* `continuousAt_segmentComplexModel`, `continuousAt_segmentModelProd` : the model factor
  `t ↦ 1/(t · log(1/t))` and the product with `L3mean N` are continuous at each `0 < t ≠ 1`
  (`complexLog_inv_ne_zero` from §2abr kills the denominator).
* `continuousOn_segmentModelProd_sub`, `intervalIntegrable_segmentModelProd_sub` : hence the model
  product is continuous and interval-integrable on the cut-off segment — **no** `constC0` hypothesis.
* `modelProd_decomp` : pointwise on `0 < t ≠ 1`,
  `1/(t·log(1/t)) · L3mean N t = -(M1U (paramP N))/t² + constC0/(t² · log(1/t))`, i.e. the offending
  `constC0` term is isolated exactly, and it is the only place where `constC0` occurs.
* `continuousAt_segmentModelProdBad`, `continuousOn_segmentModelProdBad_sub`,
  `intervalIntegrable_segmentModelProdBad_sub` : the isolated `constC0` term is itself continuous and
  interval-integrable on every cut-off segment (its norm blows up as `t0 → 1⁻`, which is why the cut
  is necessary, not cosmetic).
* `intervalIntegrable_segmentCanc_sub` : `t ↦ c / t²` is interval-integrable on every positive segment.
* `integral_segmentModelProd_eq_sub` : the cut-off integral splits into the two terms.
* `integral_segmentCanc_eq` : `∫_{1/N}^{t0} c/t² = -c/t0 + c·N`, from
  `intervalIntegral.integral_eq_sub_of_hasDerivAt` with the antiderivative `y ↦ -(c/y)`.
* `integral_segmentModelProd_closed` : combine the last two —
  `∫_{1/N}^{t0} model = M1U (paramP N)·(1/t0 − N) + ∫_{1/N}^{t0} constC0/(t²·log(1/t))`.

Not done here: no bound on the `constC0` term as a function of `t0` (needed before any `t0 → 1⁻`
limit can be taken; expected to be `‖constC0‖/(t0² · log(1/t0))`-type and therefore divergent), and no
statement about the uncut segment beyond §2abq/§2abr.  Consequence to carry forward: `hM` in
`prop184b_smoothLayer_paper` and any downstream use of `segmentMellin … (1 : ℝ)` must be re-read as a
cut-off limit, or the paper's `constC0` must be shown to vanish.  See the §2abs entry in
`AUDIT_ASSUMPTIONS.md`.
-/

/-- Every point of a cut-off segment `[[1/N, t0]]` with `t0 < 1` is a positivity/applicability point. -/
lemma segmentMemSub {N : ℕ} {t0 : ℝ} (hN : 1 ≤ N) (hle : (1 : ℝ) / (N : ℝ) ≤ t0)
    (ht0 : t0 < 1) {t : ℝ} (ht : t ∈ Set.uIcc (1 / (N : ℝ)) t0) : 0 < t ∧ t < 1 := by
  have h1o : t ∈ Set.Icc ((1 : ℝ) / (N : ℝ)) t0 := by
    rw [← Set.uIcc_of_le hle]
    exact ht
  refine ⟨lt_of_lt_of_le ?_ h1o.1, lt_of_le_of_lt h1o.2 ht0⟩
  exact one_div_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < N))

/-- The pure model factor `t ↦ 1/(t · log(1/t))` is continuous at every `0 < t ≠ 1`. -/
lemma continuousAt_segmentComplexModel {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    ContinuousAt (fun t : ℝ => (1 : ℂ) / ((t : ℂ) * Complex.log (1 / (t : ℂ)))) t := by
  have hd : ContinuousAt (fun t : ℝ => (t : ℂ) * Complex.log (1 / (t : ℂ))) t :=
    Complex.continuous_ofReal.continuousAt.mul (continuousAt_segmentLogInv ht)
  exact continuousAt_const.div hd
    (mul_ne_zero (by exact_mod_cast ht.ne') (complexLog_inv_ne_zero ht ht1))

/-- The model product is continuous at every `0 < t ≠ 1`. -/
lemma continuousAt_segmentModelProd {N : ℕ} {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    ContinuousAt (fun t : ℝ => (1 / ((t : ℂ) * Complex.log (1 / (t : ℂ)))) * L3mean N t) t :=
  (continuousAt_segmentComplexModel ht ht1).mul (continuousAt_segmentL3mean ht)

theorem continuousOn_segmentModelProd_sub {N : ℕ} {t0 : ℝ} (hN : 1 ≤ N)
    (hle : (1 : ℝ) / (N : ℝ) ≤ t0) (ht0 : t0 < 1) :
    ContinuousOn (fun t : ℝ => (1 / ((t : ℂ) * Complex.log (1 / (t : ℂ)))) * L3mean N t)
      (Set.uIcc (1 / (N : ℝ)) t0) := by
  intro t ht
  obtain ⟨hpos, hlt⟩ := segmentMemSub hN hle ht0 ht
  exact (continuousAt_segmentModelProd hpos (ne_of_lt hlt)).continuousWithinAt

/-- **Cut-off integrability, with no hypothesis on `constC0`.** -/
theorem intervalIntegrable_segmentModelProd_sub {N : ℕ} {t0 : ℝ} (hN : 1 ≤ N)
    (hle : (1 : ℝ) / (N : ℝ) ≤ t0) (ht0 : t0 < 1) :
    IntervalIntegrable (fun t : ℝ => (1 / ((t : ℂ) * Complex.log (1 / (t : ℂ)))) * L3mean N t)
      volume (1 / (N : ℝ)) t0 :=
  (continuousOn_segmentModelProd_sub hN hle ht0).intervalIntegrable

/-- **The offending term, isolated.** Pointwise on `0 < t ≠ 1` the model product splits into the
cancelled part plus the part that carries `constC0`. -/
lemma modelProd_decomp {N : ℕ} {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    (1 / ((t : ℂ) * Complex.log (1 / (t : ℂ)))) * L3mean N t =
      (-(M1U (paramP N : ℝ) : ℂ)) / ((t : ℂ) * (t : ℂ))
        + (constC0 : ℂ) / ((t : ℂ) * (t : ℂ) * Complex.log (1 / (t : ℂ))) := by
  have hℓ : Complex.log (1 / (t : ℂ)) ≠ 0 := complexLog_inv_ne_zero ht ht1
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  unfold L3mean
  rw [add_comm]
  field_simp [hℓ, ht0]
  ring

/-- The `constC0`-carrying term is continuous at every `0 < t ≠ 1`. -/
lemma continuousAt_segmentModelProdBad {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    ContinuousAt
      (fun t : ℝ => (constC0 : ℂ) / ((t : ℂ) * (t : ℂ) * Complex.log (1 / (t : ℂ)))) t := by
  have hd : ContinuousAt
      (fun t : ℝ => (t : ℂ) * (t : ℂ) * Complex.log (1 / (t : ℂ))) t :=
    (Complex.continuous_ofReal.continuousAt.mul Complex.continuous_ofReal.continuousAt).mul
      (continuousAt_segmentLogInv ht)
  refine continuousAt_const.div hd
    (mul_ne_zero (mul_ne_zero (by exact_mod_cast ht.ne') (by exact_mod_cast ht.ne'))
      (complexLog_inv_ne_zero ht ht1))

theorem continuousOn_segmentModelProdBad_sub {N : ℕ} {t0 : ℝ} (hN : 1 ≤ N)
    (hle : (1 : ℝ) / (N : ℝ) ≤ t0) (ht0 : t0 < 1) :
    ContinuousOn
      (fun t : ℝ => (constC0 : ℂ) / ((t : ℂ) * (t : ℂ) * Complex.log (1 / (t : ℂ))))
      (Set.uIcc (1 / (N : ℝ)) t0) := by
  intro t ht
  obtain ⟨hpos, hlt⟩ := segmentMemSub hN hle ht0 ht
  exact (continuousAt_segmentModelProdBad hpos (ne_of_lt hlt)).continuousWithinAt

theorem intervalIntegrable_segmentModelProdBad_sub {N : ℕ} {t0 : ℝ} (hN : 1 ≤ N)
    (hle : (1 : ℝ) / (N : ℝ) ≤ t0) (ht0 : t0 < 1) :
    IntervalIntegrable
      (fun t : ℝ => (constC0 : ℂ) / ((t : ℂ) * (t : ℂ) * Complex.log (1 / (t : ℂ)))) volume
      (1 / (N : ℝ)) t0 :=
  (continuousOn_segmentModelProdBad_sub hN hle ht0).intervalIntegrable

/-- `t ↦ c / t²` is interval-integrable on every segment that stays positive. -/
lemma intervalIntegrable_segmentCanc_sub {N : ℕ} {t0 : ℝ} (hN : 1 ≤ N)
    (hle : (1 : ℝ) / (N : ℝ) ≤ t0) (c : ℂ) :
    IntervalIntegrable (fun t : ℝ => c / ((t : ℂ) * (t : ℂ))) volume (1 / (N : ℝ)) t0 := by
  have hd : ContinuousOn (fun t : ℝ => (t : ℂ) * (t : ℂ)) (Set.uIcc (1 / (N : ℝ)) t0) :=
    Complex.continuous_ofReal.continuousOn.mul Complex.continuous_ofReal.continuousOn
  have hn : ∀ t ∈ Set.uIcc (1 / (N : ℝ)) t0, (t : ℂ) * (t : ℂ) ≠ 0 := by
    intro t ht
    have h1o : t ∈ Set.Icc ((1 : ℝ) / (N : ℝ)) t0 := by
      rw [← Set.uIcc_of_le hle]
      exact ht
    have hpos : (0 : ℝ) < t :=
      lt_of_lt_of_le (one_div_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < N))) h1o.1
    exact mul_ne_zero (by exact_mod_cast hpos.ne') (by exact_mod_cast hpos.ne')
  exact ((continuousOn_const (s := Set.uIcc (1 / (N : ℝ)) t0)).div hd hn).intervalIntegrable

/-- **The cut-off integral splits.** The pole-carrying part is the explicit `1/t²` integral; the
`constC0` part is a separate term that has no limit as `t0 → 1⁻`. -/
theorem integral_segmentModelProd_eq_sub {N : ℕ} {t0 : ℝ} (hN : 1 ≤ N)
    (hle : (1 : ℝ) / (N : ℝ) ≤ t0) (ht0 : t0 < 1) :
    ∫ t in (1 / (N : ℝ))..t0,
      (1 / ((t : ℂ) * Complex.log (1 / (t : ℂ)))) * L3mean N t
      = (∫ t in (1 / (N : ℝ))..t0, (-(M1U (paramP N : ℝ) : ℂ)) / ((t : ℂ) * (t : ℂ)))
        + ∫ t in (1 / (N : ℝ))..t0,
          (constC0 : ℂ) / ((t : ℂ) * (t : ℂ) * Complex.log (1 / (t : ℂ))) := by
  have hsplit : (∫ t in (1 / (N : ℝ))..t0,
      (1 / ((t : ℂ) * Complex.log (1 / (t : ℂ)))) * L3mean N t)
      = ∫ t in (1 / (N : ℝ))..t0, ((-(M1U (paramP N : ℝ) : ℂ)) / ((t : ℂ) * (t : ℂ))
        + (constC0 : ℂ) / ((t : ℂ) * (t : ℂ) * Complex.log (1 / (t : ℂ)))) :=
    integral_congr fun t ht => by
      obtain ⟨hpos, hlt⟩ := segmentMemSub hN hle ht0 ht
      exact modelProd_decomp hpos (ne_of_lt hlt)
  rw [hsplit, integral_add (intervalIntegrable_segmentCanc_sub hN hle _)
    (intervalIntegrable_segmentModelProdBad_sub hN hle ht0)]

/-- **Closed form of the cancelled part.** `∫_{1/N}^{t0} c/t² = c·N − c/t0`. -/
theorem integral_segmentCanc_eq {N : ℕ} {t0 : ℝ} (hN : 1 ≤ N) (hle : (1 : ℝ) / (N : ℝ) ≤ t0)
    (c : ℂ) :
    ∫ t in (1 / (N : ℝ))..t0, c / ((t : ℂ) * (t : ℂ))
      = -(c : ℂ) * (t0 : ℂ)⁻¹ + (c : ℂ) * (N : ℂ) := by
  have hpos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < N))
  have hderiv : ∀ x ∈ Set.uIcc (1 / (N : ℝ)) t0,
      HasDerivAt (fun y : ℝ => -(c * (y : ℂ)⁻¹)) (c / ((x : ℂ) * (x : ℂ))) x := by
    intro x hx
    have h1o : x ∈ Set.Icc ((1 : ℝ) / (N : ℝ)) t0 := by
      rw [← Set.uIcc_of_le hle]
      exact hx
    have hx0 : (0 : ℝ) < x := lt_of_lt_of_le hpos h1o.1
    have hx0c : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
    have hz : HasDerivAt (fun z : ℂ => z⁻¹) (-((x : ℂ) ^ 2)⁻¹) (x : ℂ) := hasDerivAt_inv hx0c
    have h2 : HasDerivAt (fun y : ℝ => (y : ℂ)⁻¹) (-((x : ℂ) ^ 2)⁻¹ * (1 : ℂ)) x := hz.comp x h1
    rw [mul_one] at h2
    have h4 : -((c : ℂ) * -((x : ℂ) ^ 2)⁻¹) = c / ((x : ℂ) * (x : ℂ)) := by
      field_simp [pow_two]
    rw [← h4]
    exact (h2.const_mul c).neg
  have hint : IntervalIntegrable (fun t : ℝ => c / ((t : ℂ) * (t : ℂ))) volume (1 / (N : ℝ)) t0 :=
    intervalIntegrable_segmentCanc_sub hN hle c
  have hFTC := integral_eq_sub_of_hasDerivAt hderiv hint
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : (N : ℕ) ≠ 0)
  rw [hFTC]
  field_simp [hN0]
  simp

/-- **Cut-off segment integral in closed form.** On `[[1/N, t0]]` with `t0 < 1` the model
product's integral equals the explicit two-endpoint pole term `M1U · (1/t0 − N)` plus the separate
`constC0` term. No hypothesis on `constC0` is needed. -/
theorem integral_segmentModelProd_closed {N : ℕ} {t0 : ℝ} (hN : 1 ≤ N)
    (hle : (1 : ℝ) / (N : ℝ) ≤ t0) (ht0 : t0 < 1) :
    ∫ t in (1 / (N : ℝ))..t0,
      (1 / ((t : ℂ) * Complex.log (1 / (t : ℂ)))) * L3mean N t
      = ((M1U (paramP N : ℝ) : ℂ) * (t0 : ℂ)⁻¹ - (M1U (paramP N : ℝ) : ℂ) * (N : ℂ)
          + ∫ t in (1 / (N : ℝ))..t0,
            (constC0 : ℂ) / ((t : ℂ) * (t : ℂ) * Complex.log (1 / (t : ℂ)))) := by
  rw [integral_segmentModelProd_eq_sub hN hle ht0,
      integral_segmentCanc_eq hN hle (-(M1U (paramP N : ℝ) : ℂ))]
  simp only [neg_neg, neg_mul, sub_eq_add_neg]
/-!
### §2abt — how big is the cut-off tail, and what survives when `constC0 = 0`

§2abs split the cut-off segment integral into an explicit pole term plus the `constC0` term but left
the size of that second term open.  Here it is quantified: pointwise on `[[1/N, t0]]` the `constC0`
term is `≤ ‖constC0‖/(t²·log(1/t0))`, hence `≤ ‖constC0‖·N²/log(1/t0)`, and the integral over the
segment is `≤ ‖constC0‖·N²·(t0 − 1/N)/log(1/t0)`.  The only singularity as `t0 → 1⁻` is therefore
`log(1/t0)⁻¹ ~ (1 − t0)⁻¹`: the cut-off does **not** make the tail converge, it only moves the
divergence into a visible factor.  Consequently the limit statement one can actually use is
conditional: if `(constC0 : ℂ) = 0` the bad term vanishes identically (`integral_segmentBad_eq_zero_of_constC0`,
no segment hypothesis) and the cut-off integral tends to `M1U (paramP N)·(1 − N)`.  Together with
§2abr's `intervalIntegrable_segmentModelProd_iff` this pins the paper's `O(1)`-on-`[1/N,1]` claim
(`Goldbach.txt:2400`, `:2418`) to exactly one missing input: the vanishing of `c_0`, which the paper
never supplies.

Delivered, unconditionally: `norm_segmentBad_le_of_mem`, `norm_segmentBad_le_C`,
`norm_integral_segmentBad_le`, `tendsto_segmentCanc`, `integral_segmentBad_eq_zero_of_constC0`,
`tendsto_segmentModelProd_of_constC0`.

Not done here: no rate for `t0 → 1⁻` of the bad term beyond the bound above, and nothing is proved
about `segmentMellin`/`prop184b_smoothLayer_paper` (still uncut-off at `t = 1`).  All axioms are
untouched. -/

/-- Pointwise on a cut-off segment the `constC0` term is dominated by `‖constC0‖/(t²·log(1/t0))`:
among `t ∈ [[1/N, t0]]` the factor `log(1/t)` is smallest at the right endpoint `t0`. -/
lemma norm_segmentBad_le_of_mem {N : ℕ} {t0 t : ℝ} (hN : 1 ≤ N)
    (hle : (1 : ℝ) / (N : ℝ) ≤ t0) (ht0 : t0 < 1) (ht : t ∈ Set.uIcc (1 / (N : ℝ)) t0) :
    ‖(constC0 : ℂ) / ((t : ℂ) * (t : ℂ) * Complex.log (1 / (t : ℂ)))‖
      ≤ ‖(constC0 : ℂ)‖ / ((t : ℝ) * (t : ℝ) * Real.log (1 / t0)) := by
  have h1o : t ∈ Set.Icc ((1 : ℝ) / (N : ℝ)) t0 := by
    rw [← Set.uIcc_of_le hle]
    exact ht
  obtain ⟨hpos, _⟩ := segmentMemSub hN hle ht0 ht
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega : 0 < N)
  have ht0pos : (0 : ℝ) < t0 := lt_of_lt_of_le (one_div_pos.mpr hNpos) hle
  have hlt1 : t < 1 := lt_of_le_of_lt h1o.2 ht0
  have hL : 0 < Real.log (1 / t) := Real.log_pos (one_lt_one_div hpos hlt1)
  have hL0 : 0 < Real.log (1 / t0) := Real.log_pos (one_lt_one_div ht0pos ht0)
  have hmono : Real.log (1 / t0) ≤ Real.log (1 / t) :=
    Real.log_le_log (one_div_pos.mpr ht0pos) ((one_div_le_one_div ht0pos hpos).mpr h1o.2)
  have hn : ‖(constC0 : ℂ) / ((t : ℂ) * (t : ℂ) * Complex.log (1 / (t : ℂ)))‖
      = ‖(constC0 : ℂ)‖ / ((t : ℝ) * (t : ℝ) * Real.log (1 / t)) := by
    have h1 : ‖((t : ℂ) * (t : ℂ) * Complex.log (1 / (t : ℂ)))‖
        = (t : ℝ) * t * Real.log (1 / t) := by
      rw [norm_mul, norm_mul, coe_one_div_coe, complexLog_ofReal (one_div_pos.mpr hpos),
        norm_ofReal_abs, norm_ofReal_abs, abs_of_pos hpos, abs_of_pos hL]
    rw [norm_div, h1]
  rw [hn]
  have hd1 : (0 : ℝ) < t * t * Real.log (1 / t) := by positivity
  have hd2 : (0 : ℝ) < t * t * Real.log (1 / t0) := by positivity
  have hden : t * t * Real.log (1 / t0) ≤ t * t * Real.log (1 / t) :=
    mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ t * t)
  exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ hd1 hd2).mpr hden) (norm_nonneg _)

/-- The same bound with `1/t² ≤ N²` and `log(1/t) ≥ log(1/t0)`, i.e. a constant depending only on
`N` and the cut-off `t0`. -/
lemma norm_segmentBad_le_C {N : ℕ} {t0 t : ℝ} (hN : 1 ≤ N) (hle : (1 : ℝ) / (N : ℝ) ≤ t0)
    (ht0 : t0 < 1) (ht : t ∈ Set.uIcc (1 / (N : ℝ)) t0) :
    ‖(constC0 : ℂ) / ((t : ℂ) * (t : ℂ) * Complex.log (1 / (t : ℂ)))‖
      ≤ ‖(constC0 : ℂ)‖ * (N : ℝ) * (N : ℝ) / Real.log (1 / t0) := by
  refine (norm_segmentBad_le_of_mem hN hle ht0 ht).trans ?_
  have h1o : t ∈ Set.Icc ((1 : ℝ) / (N : ℝ)) t0 := by
    rw [← Set.uIcc_of_le hle]
    exact ht
  obtain ⟨hpos, _⟩ := segmentMemSub hN hle ht0 ht
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega : 0 < N)
  have ht0pos : (0 : ℝ) < t0 := lt_of_lt_of_le (one_div_pos.mpr hNpos) hle
  have hL0 : 0 < Real.log (1 / t0) := Real.log_pos (one_lt_one_div ht0pos ht0)
  have hinv : (1 : ℝ) / t ≤ (N : ℝ) := calc
    (1 : ℝ) / t ≤ 1 / (1 / (N : ℝ)) :=
      (one_div_le_one_div hpos (one_div_pos.mpr hNpos)).mpr h1o.1
    _ = (N : ℝ) := by field_simp [hNpos.ne']
  have h2 : (1 : ℝ) / (t * t) ≤ (N : ℝ) * (N : ℝ) := by
    rw [show (1 : ℝ) / (t * t) = (1 / t) * (1 / t) by field_simp [hpos.ne']]
    exact mul_le_mul hinv hinv (by positivity) (by positivity)
  have h4 : ‖(constC0 : ℂ)‖ / ((t : ℝ) * (t : ℝ) * Real.log (1 / t0))
      = (‖(constC0 : ℂ)‖ / Real.log (1 / t0)) * (1 / (t * t)) := by
    field_simp [hL0.ne', hpos.ne']
  have h6 : (‖(constC0 : ℂ)‖ / Real.log (1 / t0)) * ((N : ℝ) * (N : ℝ))
      = ‖(constC0 : ℂ)‖ * (N : ℝ) * (N : ℝ) / Real.log (1 / t0) := by
    field_simp [hL0.ne']
  rw [h4, ← h6]
  exact mul_le_mul_of_nonneg_left h2 (div_nonneg (norm_nonneg _) (le_of_lt hL0))

/-- **Quantified cut-off cost.** The `constC0` part of the model product is bounded on the segment
by a quantity that blows up exactly through `Real.log (1/t0)⁻¹`, i.e. as `t0 → 1⁻`. The bound is
`O(N² / log(1/t0))`, so the cut-off is *not* a convergent device: the tail genuinely diverges
unless `constC0 = 0`. -/
theorem norm_integral_segmentBad_le {N : ℕ} {t0 : ℝ} (hN : 1 ≤ N)
    (hle : (1 : ℝ) / (N : ℝ) ≤ t0) (ht0 : t0 < 1) :
    ‖∫ t in (1 / (N : ℝ))..t0,
      (constC0 : ℂ) / ((t : ℂ) * (t : ℂ) * Complex.log (1 / (t : ℂ)))‖
      ≤ (‖(constC0 : ℂ)‖ * (N : ℝ) * (N : ℝ) / Real.log (1 / t0)) * (t0 - 1 / (N : ℝ)) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun t (ht : t ∈ Set.uIoc ((1 : ℝ) / (N : ℝ)) t0) => norm_segmentBad_le_C hN hle ht0 (by
      rw [Set.uIoc_of_le hle] at ht
      rw [Set.uIcc_of_le hle]
      exact Set.Ioc_subset_Icc_self ht))
  rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h
  exact h

/-- The `1/t²` pole term has a genuine two-sided limit at `t0 = 1`: its value is
`M1U(paramP N) · (1 − N)` (with the sign as in the closed form of §2abs). -/
theorem tendsto_segmentCanc {N : ℕ} (hN : 1 ≤ N) {c : ℂ} :
    Filter.Tendsto (fun t0 : ℝ => ∫ t in (1 / (N : ℝ))..t0, (c : ℂ) / ((t : ℂ) * (t : ℂ)))
      (nhdsWithin (1 : ℝ) (Set.Ioo (1 / (N : ℝ)) 1)) (nhds ((c : ℂ) * ((N : ℂ) - 1))) := by
  have hcont : ContinuousAt (fun t0 : ℝ => -(c : ℂ) * (t0 : ℂ)⁻¹ + (c : ℂ) * (N : ℂ)) (1 : ℝ) := by
    refine ContinuousAt.add (continuousAt_const.mul ?_) (continuousAt_const.mul continuousAt_const)
    exact (Complex.continuous_ofReal.continuousAt).inv₀ (by norm_num : ((1 : ℝ) : ℂ) ≠ 0)
  have h2 : Filter.Tendsto (fun t0 : ℝ => -(c : ℂ) * (t0 : ℂ)⁻¹ + (c : ℂ) * (N : ℂ))
      (nhds (1 : ℝ)) (nhds (-(c : ℂ) + (c : ℂ) * (N : ℂ))) := by
    simpa using hcont.tendsto
  have h3 : (-(c : ℂ) + (c : ℂ) * (N : ℂ)) = (c : ℂ) * ((N : ℂ) - 1) := by ring
  rw [h3] at h2
  refine Tendsto.congr' ?_ (h2.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with t0 ht0
  exact (integral_segmentCanc_eq hN (le_of_lt ht0.1) c).symm

/-- **Unconditional.** Under `constC0 = 0` the pole-carrying term is identically zero as a function
of `t`, hence its integral vanishes — with no hypothesis on the segment. -/
lemma integral_segmentBad_eq_zero_of_constC0 {N : ℕ} {t0 : ℝ} (h0 : (constC0 : ℂ) = 0) :
    ∫ t in (1 / (N : ℝ))..t0,
      (constC0 : ℂ) / ((t : ℂ) * (t : ℂ) * Complex.log (1 / (t : ℂ))) = 0 := by
  have hf : (fun t : ℝ => (constC0 : ℂ) / ((t : ℂ) * (t : ℂ) * Complex.log (1 / (t : ℂ))))
      = fun _ : ℝ => (0 : ℂ) := by
    funext t
    rw [h0, zero_div]
  rw [hf]
  simp

/-- Under `constC0 = 0` the cut-off segment integral of the model product has a limit as `t0 → 1⁻`,
namely `M1U(paramP N) · (1 − N)`. This is the precise sense of the `O(1)` bound on the segment:
the divergent tail is exactly the `constC0` term removed in §2abs. -/
theorem tendsto_segmentModelProd_of_constC0 {N : ℕ} (hN : 1 ≤ N) (h0 : (constC0 : ℂ) = 0) :
    Filter.Tendsto (fun t0 : ℝ => ∫ t in (1 / (N : ℝ))..t0,
        (1 / ((t : ℂ) * Complex.log (1 / (t : ℂ)))) * L3mean N t)
      (nhdsWithin (1 : ℝ) (Set.Ioo (1 / (N : ℝ)) 1))
      (nhds ((M1U (paramP N : ℝ) : ℂ) * ((1 : ℂ) - (N : ℂ)))) := by
  have hinv1 : ContinuousAt (fun t0 : ℝ => (t0 : ℂ)⁻¹) (1 : ℝ) :=
    (Complex.continuous_ofReal.continuousAt).inv₀ (by norm_num : ((1 : ℝ) : ℂ) ≠ 0)
  have h1 : ContinuousAt (fun t0 : ℝ => (M1U (paramP N : ℝ) : ℂ) * (t0 : ℂ)⁻¹) (1 : ℝ) :=
    continuousAt_const.mul hinv1
  have h2c : ContinuousAt (fun _ : ℝ => (M1U (paramP N : ℝ) : ℂ) * (N : ℂ)) (1 : ℝ) :=
    continuousAt_const.mul (continuousAt_const : ContinuousAt (fun _ : ℝ => (N : ℂ)) (1 : ℝ))
  have hcont : ContinuousAt (fun t0 : ℝ => (M1U (paramP N : ℝ) : ℂ) * (t0 : ℂ)⁻¹
      - (M1U (paramP N : ℝ) : ℂ) * (N : ℂ)) (1 : ℝ) := h1.sub h2c
  have h2 : Filter.Tendsto (fun t0 : ℝ => (M1U (paramP N : ℝ) : ℂ) * (t0 : ℂ)⁻¹
      - (M1U (paramP N : ℝ) : ℂ) * (N : ℂ))
      (nhds (1 : ℝ))
      (nhds ((M1U (paramP N : ℝ) : ℂ) - (M1U (paramP N : ℝ) : ℂ) * (N : ℂ))) := by
    simpa using hcont.tendsto
  have h3 : ((M1U (paramP N : ℝ) : ℂ) - (M1U (paramP N : ℝ) : ℂ) * (N : ℂ))
      = (M1U (paramP N : ℝ) : ℂ) * ((1 : ℂ) - (N : ℂ)) := by ring
  rw [h3] at h2
  refine Tendsto.congr' ?_ (h2.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with t0 ht0
  have hkey : ∫ t in (1 / (N : ℝ))..t0,
      (1 / ((t : ℂ) * Complex.log (1 / (t : ℂ)))) * L3mean N t
      = (M1U (paramP N : ℝ) : ℂ) * (t0 : ℂ)⁻¹ - (M1U (paramP N : ℝ) : ℂ) * (N : ℂ) := by
    rw [integral_segmentModelProd_closed hN (le_of_lt ht0.1) ht0.2,
        integral_segmentBad_eq_zero_of_constC0 h0, add_zero]
  exact hkey.symm

end
