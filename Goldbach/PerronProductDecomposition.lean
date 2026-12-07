import Goldbach.Chapter18_PoleCancellation
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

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

end
