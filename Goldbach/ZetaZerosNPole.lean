import Goldbach.ZetaZerosNResidual
import Goldbach.Chapter19c_V31Difference

/-!
# Step 2 (slice, pole layer): the `N`-dependent pole layer and its reduction

Paper (18.4b): `V^{3,1} − R₁ = Σ_j κ(j)·ε^{pole}_{N+j} + Σ_j κ(j)·ε^{smooth}_{N+j}`.
This module builds the `N`-dependent versions (zero sums over `zetaZerosN N`):

* `epsilonMPoleN N M`: the pole-layer coefficient with the truncated zero set;
* `sum_kappa_epsilonMPoleN_eq`: its `κ`-sum is `T1+T2+T3+T4 + R1N − c₃·Σ_ρ m_ρ Φ(ρ)`;
* `T1..T4` and `R1N` are `o(N/L)` **unconditionally** (`R1N_target`);
* the remaining zero term `poleT6N = −c₃·Σ_{ρ∈zetaZerosN N} m_ρ Φ(ρ)` is isolated as the Prop
  `poleT6N_o`.  **It is now proved** in `Goldbach/ZetaZerosNZeroTerm.lean` (`poleT6N_o_proved`), with no
  signed cancellation needed: the pointwise bound `‖Φ(ρ)‖ ≤ N^{Re ρ−1}·C(N)` (from
  `|κ(k)| ≤ 2(P+1)/Q` for `k ≠ 0`) and the VK-uniform gap give `|poleT6N|·L/N → 0`, because the
  `N^{Re ρ−1}` decay beats the zero mass `Σ m_ρ ≍ T(N) log T(N)`.  (An earlier version of this note
  claimed absolute bounds diverge; that was wrong, since it dropped the `N^{β−1}` decay.)
* `smoothLayerN_o`: the `N`-dependent strict-remainder layer (paper Prop. 18.4b dictionary), a named gap.
  With `poleT6N_o` proved, `Vmin_31_perron_axiom`'s statement is equivalent to `smoothLayerN_o`
  (`Vmin_31_stmt_iff_smoothLayerN_o` in `ZetaZerosNZeroTerm.lean`).

Reductions proved here: `poleT6N_o ⇒ poleLayerN_o`, and
`poleLayerN_o ∧ smoothLayerN_o ⇒ V31 − R1N = o(N/L)`.  No axiom is changed.
-/

noncomputable section

open Filter Topology

namespace Goldbach

noncomputable def epsilonMPoleN (N M : ℕ) : ℂ :=
    -((M1U (paramP N) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * (M : ℂ)
    + ((M1U (paramP N) : ℂ) / (logN N : ℂ)) * (M : ℂ) * Complex.log (M : ℂ)
    - (constC3 : ℂ) * (M1U (paramP N) : ℂ) * Complex.log (M : ℂ)
    + (g0 : ℂ)
    + ∑ ρ ∈ zetaZerosN N, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (M : ℂ) ^ ρ
    - ∑ ρ ∈ zetaZerosN N, (constC3 : ℂ) * (zetaZeroMult ρ : ℂ) * (M : ℂ) ^ (ρ - 1)


/-- `N`-dependent pole-layer `κ`-sum: `Σ_j κ(j)·ε^{pole,N}_{N+j}`. -/
noncomputable def poleLayerSumN (N : ℕ) : ℂ :=
  ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
    (kappa N j : ℂ) * epsilonMPoleN N (((N : ℤ) + j).toNat)

/-- The zero term of the pole layer: `−c₃ Σ_{ρ∈zetaZerosN N} m_ρ Φ(ρ)`. -/
noncomputable def poleT6N (N : ℕ) : ℂ :=
  -((constC3 : ℂ) * ∑ ρ ∈ zetaZerosN N, (zetaZeroMult ρ : ℂ) * residuePhi N ρ)

theorem sum_kappa_epsilonMPoleN_eq (N : ℕ) :
    (∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        (kappa N j : ℂ) * epsilonMPoleN N (((N : ℤ) + j).toNat))
      = -((M1U (paramP N) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * residuePhi N 2
        + ((M1U (paramP N) : ℂ) / (logN N : ℂ)) * residuePhiDeriv N 2
        - (constC3 : ℂ) * (M1U (paramP N) : ℂ) * residuePhiDeriv N 1
        + (g0 : ℂ) * residuePhi N 1
        + R1N N
        - (constC3 : ℂ) * ∑ ρ ∈ zetaZerosN N, (zetaZeroMult ρ : ℂ) * residuePhi N ρ := by
  let s : Finset ℤ := Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)
  let A : ℂ := (M1U (paramP N) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)
  let B : ℂ := (M1U (paramP N) : ℂ) / (logN N : ℂ)
  let C : ℂ := (constC3 : ℂ) * (M1U (paramP N) : ℂ)
  let f1 : ℤ → ℂ := fun j => -A * ((kappa N j : ℂ) * ((N : ℂ) + (j : ℂ)))
  let f2 : ℤ → ℂ := fun j => B * ((kappa N j : ℂ) * ((N : ℂ) + (j : ℂ)) * Complex.log ((N : ℂ) + (j : ℂ)))
  let f3 : ℤ → ℂ := fun j => -C * ((kappa N j : ℂ) * Complex.log ((N : ℂ) + (j : ℂ)))
  let f4 : ℤ → ℂ := fun j => (g0 : ℂ) * (kappa N j : ℂ)
  let f5 : ℤ → ℂ := fun j => (kappa N j : ℂ) * ∑ ρ ∈ zetaZerosN N,
      ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * ((N : ℂ) + (j : ℂ)) ^ ρ
  let f6 : ℤ → ℂ := fun j => -((kappa N j : ℂ) * ∑ ρ ∈ zetaZerosN N,
      (constC3 : ℂ) * (zetaZeroMult ρ : ℂ) * ((N : ℂ) + (j : ℂ)) ^ (ρ - 1))
  have hcast : ∀ j ∈ s, ((((N : ℤ) + j).toNat : ℕ) : ℂ) = (N : ℂ) + (j : ℂ) := by
    intro j hj
    rw [show s = Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ) from rfl] at hj
    rw [Finset.mem_Icc] at hj
    exact cast_toNat_add N j (by omega)
  have hpt : ∀ j ∈ s, (kappa N j : ℂ) * epsilonMPoleN N (((N : ℤ) + j).toNat)
      = f1 j + f2 j + f3 j + f4 j + f5 j + f6 j := by
    intro j hj
    have hc := hcast j hj
    simp only [f1, f2, f3, f4, f5, f6, A, B, C]
    unfold epsilonMPoleN
    rw [hc]
    ring
  have p1 : (∑ j ∈ s, f1 j) = -A * residuePhi N 2 := by
    simp only [f1]
    rw [residuePhi_two_eq_kappa_sum, ← Finset.mul_sum]
  have p2 : (∑ j ∈ s, f2 j) = B * residuePhiDeriv N 2 := by
    simp only [f2]
    rw [← Finset.mul_sum]
    congr 1
    unfold residuePhiDeriv
    rw [show (2 : ℂ) - 1 = 1 by ring]
    simp only [Complex.cpow_one]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have p3 : (∑ j ∈ s, f3 j) = -C * residuePhiDeriv N 1 := by
    simp only [f3]
    rw [show s = Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ) from rfl]
    unfold residuePhiDeriv
    rw [show (1 : ℂ) - 1 = 0 by ring]
    simp only [Complex.cpow_zero, mul_one]
    rw [← Finset.mul_sum]
  have p4 : (∑ j ∈ s, f4 j) = (g0 : ℂ) * residuePhi N 1 := by
    simp only [f4]
    rw [residuePhi_one_eq_kappa_sum, ← Finset.mul_sum]
  have p5 : (∑ j ∈ s, f5 j) = R1N N := by
    simp only [f5]
    rw [R1N_eq_kappa_swapped]
  have p6' : (∑ j ∈ s, (kappa N j : ℂ) * ∑ ρ ∈ zetaZerosN N,
        (constC3 : ℂ) * (zetaZeroMult ρ : ℂ) * ((N : ℂ) + (j : ℂ)) ^ (ρ - 1))
      = (constC3 : ℂ) * ∑ ρ ∈ zetaZerosN N, (zetaZeroMult ρ : ℂ) * residuePhi N ρ := by
    rw [show (∑ j ∈ s, (kappa N j : ℂ) * ∑ ρ ∈ zetaZerosN N,
          (constC3 : ℂ) * (zetaZeroMult ρ : ℂ) * ((N : ℂ) + (j : ℂ)) ^ (ρ - 1))
        = ∑ ρ ∈ zetaZerosN N, ∑ j ∈ s, (kappa N j : ℂ)
            * ((constC3 : ℂ) * (zetaZeroMult ρ : ℂ) * ((N : ℂ) + (j : ℂ)) ^ (ρ - 1)) from by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ρ hρ
    have inner : (∑ j ∈ s, (kappa N j : ℂ)
          * ((constC3 : ℂ) * (zetaZeroMult ρ : ℂ) * ((N : ℂ) + (j : ℂ)) ^ (ρ - 1)))
        = (constC3 : ℂ) * (zetaZeroMult ρ : ℂ) * residuePhi N ρ := by
      rw [show s = Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ) from rfl]
      have hcongr : (∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ)
            * ((constC3 : ℂ) * (zetaZeroMult ρ : ℂ) * ((N : ℂ) + (j : ℂ)) ^ (ρ - 1)))
          = ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
              ((constC3 : ℂ) * (zetaZeroMult ρ : ℂ))
                * ((kappa N j : ℂ) * ((N : ℂ) + (j : ℂ)) ^ (ρ - 1)) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      rw [hcongr, ← Finset.mul_sum]
      rw [show residuePhi N ρ
          = ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
              (kappa N j : ℂ) * ((N : ℂ) + (j : ℂ)) ^ (ρ - 1) from rfl]
    rw [inner]
    ring
  have p6 : (∑ j ∈ s, f6 j) = -((constC3 : ℂ) * ∑ ρ ∈ zetaZerosN N,
      (zetaZeroMult ρ : ℂ) * residuePhi N ρ) := by
    simp only [f6]
    rw [Finset.sum_neg_distrib, p6']
  rw [Finset.sum_congr rfl hpt]
  simp only [Finset.sum_add_distrib]
  rw [p1, p2, p3, p4, p5, p6]
  simp only [A, B, C]
  ring

theorem poleLayerSumN_eq_six (N : ℕ) :
    poleLayerSumN N = poleT1 N + poleT2 N + poleT3 N + poleT4 N + R1N N + poleT6N N := by
  rw [poleLayerSumN, sum_kappa_epsilonMPoleN_eq N]
  unfold poleT1 poleT2 poleT3 poleT4 poleT6N
  ring

/-- `Σ_j κ(j)·(smooth layer)` for the `N`-dependent model: `ε^{smooth,N} := convDiag − Z_N − ε^{pole,N}`. -/
noncomputable def smoothDiffCoeffN (N M : ℕ) : ℂ :=
  convDiag N M - zeroResidueCoeffN N M - epsilonMPoleN N M

/-- N-dependent zero term of the pole layer is `o(N/L)`; **proved** as `poleT6N_o_proved` in
`Goldbach/ZetaZerosNZeroTerm.lean` (see the module docstring). -/
noncomputable def poleT6N_o : Prop :=
  Tendsto (fun N : ℕ => ‖poleT6N N‖ / ((N : ℝ) / logN N)) atTop (nhds 0)

/-- Pole layer, `N`-dependent (`κ`-weighted sum of the pole coefficients is `o(N/L)`). -/
noncomputable def poleLayerN_o : Prop :=
  Tendsto (fun N : ℕ => ‖poleLayerSumN N‖ / ((N : ℝ) / logN N)) atTop (nhds 0)

/-- Smooth layer, `N`-dependent (paper Prop. 18.4b dictionary; named gap). -/
noncomputable def smoothLayerN_o : Prop :=
  Tendsto (fun N : ℕ => ‖∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
      (kappa N j : ℂ) * smoothDiffCoeffN N (((N : ℤ) + j).toNat)‖ / ((N : ℝ) / logN N))
    atTop (nhds 0)

/-- The zero-free part `T1..T4` of the `N`-dependent pole layer is `o(N/L)`, and so is `R1N`
(`R1N_target`).  Hence only `poleT6N` remains. -/
lemma poleT1_o : Tendsto (fun N : ℕ => ‖poleT1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  squeeze_zero' (Eventually.of_forall fun N => div_nonneg (norm_nonneg _) (zetaRes_den_nonneg N))
    poleRatio_le_one tendsto_poleE1

lemma poleT2_o : Tendsto (fun N : ℕ => ‖poleT2 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  squeeze_zero' (Eventually.of_forall fun N => div_nonneg (norm_nonneg _) (zetaRes_den_nonneg N))
    poleRatio_le_two tendsto_poleE2

lemma poleT3_o : Tendsto (fun N : ℕ => ‖poleT3 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  squeeze_zero' (Eventually.of_forall fun N => div_nonneg (norm_nonneg _) (zetaRes_den_nonneg N))
    poleRatio_le_three tendsto_poleE3

lemma poleT4_o : Tendsto (fun N : ℕ => ‖poleT4 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  squeeze_zero' (Eventually.of_forall fun N => div_nonneg (norm_nonneg _) (zetaRes_den_nonneg N))
    (poleRatio_eq_four.mono fun _ h => h.le) tendsto_poleE4

/-- **Pole layer reduction**: `poleT6N_o` (the zero term) implies the `N`-dependent pole layer. -/
theorem poleLayerN_o_of_T6N (hVK_ax : ZetaZeroVKRegion)
    (h6 : poleT6N_o) : poleLayerN_o := by
  have hg : Tendsto (fun N : ℕ => ‖poleT1 N‖ / ((N : ℝ) / logN N)
      + ‖poleT2 N‖ / ((N : ℝ) / logN N) + ‖poleT3 N‖ / ((N : ℝ) / logN N)
      + ‖poleT4 N‖ / ((N : ℝ) / logN N) + ‖R1N N‖ / ((N : ℝ) / logN N)
      + ‖poleT6N N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    have h := (((((poleT1_o.add poleT2_o).add poleT3_o).add poleT4_o).add
      (R1N_target hVK_ax)).add h6)
    rw [show (0 : ℝ) + 0 + 0 + 0 + 0 + 0 = 0 by norm_num] at h
    exact h
  refine squeeze_zero' (Eventually.of_forall fun N => div_nonneg (norm_nonneg _) (zetaRes_den_nonneg N))
    ?_ hg
  filter_upwards with N
  rw [poleLayerSumN_eq_six N]
  have hsplit : ‖poleT1 N + poleT2 N + poleT3 N + poleT4 N + R1N N + poleT6N N‖
      ≤ ‖poleT1 N‖ + ‖poleT2 N‖ + ‖poleT3 N‖ + ‖poleT4 N‖ + ‖R1N N‖ + ‖poleT6N N‖ := by
    have ha := norm_add_le (poleT1 N) (poleT2 N)
    have hb := norm_add_le (poleT1 N + poleT2 N) (poleT3 N)
    have hc := norm_add_le (poleT1 N + poleT2 N + poleT3 N) (poleT4 N)
    have hd := norm_add_le (poleT1 N + poleT2 N + poleT3 N + poleT4 N) (R1N N)
    have he := norm_add_le (poleT1 N + poleT2 N + poleT3 N + poleT4 N + R1N N) (poleT6N N)
    linarith
  rw [← add_div, ← add_div, ← add_div, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right hsplit (zetaRes_den_nonneg N)

/-- **`V31 − R1^{(N)}` splits into the pole and smooth layers** (paper (18.4b) bookkeeping). -/
theorem V31_sub_R1N_eq_pole_add_smoothN (N : ℕ) (hN : 2 ≤ N) :
    V31 N - R1N N
      = (∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
          (kappa N j : ℂ) * epsilonMPoleN N (((N : ℤ) + j).toNat))
        + (∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
          (kappa N j : ℂ) * smoothDiffCoeffN N (((N : ℤ) + j).toNat)) := by
  rw [V31_sub_R1N_eq_sum_zeroResidueCoeffN N hN, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold smoothDiffCoeffN
  ring

/-- **`V31 − R1^{(N)} = o(N/L)` from the pole and smooth layers (`N`-dependent).** -/
theorem V31_sub_R1N_o_of_pole_and_smoothN (hpole : poleLayerN_o) (hs : smoothLayerN_o) :
    Tendsto (fun N : ℕ => ‖V31 N - R1N N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hg : Tendsto (fun N : ℕ => ‖poleLayerSumN N‖ / ((N : ℝ) / logN N)
      + ‖∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
          (kappa N j : ℂ) * smoothDiffCoeffN N (((N : ℤ) + j).toNat)‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
    have h := Tendsto.add hpole hs
    rw [add_zero] at h
    exact h
  refine squeeze_zero' (Eventually.of_forall fun N => div_nonneg (norm_nonneg _) (zetaRes_den_nonneg N))
    ?_ hg
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  rw [V31_sub_R1N_eq_pole_add_smoothN N hN]
  have hpl : poleLayerSumN N = ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
      (kappa N j : ℂ) * epsilonMPoleN N (((N : ℤ) + j).toNat) := rfl
  rw [← hpl, ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (zetaRes_den_nonneg N)

/-- **Reduction of the `N`-dependent `(3,1)` interface to two named gaps.**
If the zero term `poleT6N_o` and the smooth layer `smoothLayerN_o` hold, then
`V^{3,1} − R₁^{(N)} = o(N/L)`. -/
theorem V31_sub_R1N_o_of_T6N_and_smoothN (hVK_ax : ZetaZeroVKRegion)
    (h6 : poleT6N_o) (hs : smoothLayerN_o) :
    Tendsto (fun N : ℕ => ‖V31 N - R1N N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  V31_sub_R1N_o_of_pole_and_smoothN (poleLayerN_o_of_T6N hVK_ax h6) hs

/-- **Equivalence (`N`-dependent)**: given the zero term `poleT6N_o`, the smooth layer `smoothLayerN_o`
is *equivalent* to the `N`-dependent `(3,1)` target `V31 − R1N = o(N/L)`.  So `smoothLayerN_o` is not a
sub-lemma of the target that can be discharged separately: it is the target itself, up to the pole split. -/
theorem smoothLayerN_o_iff_V31_sub_R1N_o (hVK_ax : ZetaZeroVKRegion)
    (h6 : poleT6N_o) :
    smoothLayerN_o ↔
      Tendsto (fun N : ℕ => ‖V31 N - R1N N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hpole := poleLayerN_o_of_T6N hVK_ax h6
  unfold smoothLayerN_o
  constructor
  · intro hs
    have hg := hpole.add hs
    rw [add_zero] at hg
    refine squeeze_zero' (Eventually.of_forall fun N => div_nonneg (norm_nonneg _) (zetaRes_den_nonneg N))
      ?_ hg
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    rw [V31_sub_R1N_eq_pole_add_smoothN N hN]
    have hpl : poleLayerSumN N = ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        (kappa N j : ℂ) * epsilonMPoleN N (((N : ℤ) + j).toNat) := rfl
    rw [← hpl, ← add_div]
    exact div_le_div_of_nonneg_right (norm_add_le _ _) (zetaRes_den_nonneg N)
  · intro hD
    have hg := hD.add hpole
    rw [add_zero] at hg
    refine squeeze_zero' (Eventually.of_forall fun N => div_nonneg (norm_nonneg _) (zetaRes_den_nonneg N))
      ?_ hg
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    have hpl : poleLayerSumN N = ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        (kappa N j : ℂ) * epsilonMPoleN N (((N : ℤ) + j).toNat) := rfl
    have hid := V31_sub_R1N_eq_pole_add_smoothN N hN
    have hS : ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
          (kappa N j : ℂ) * smoothDiffCoeffN N (((N : ℤ) + j).toNat)
        = (V31 N - R1N N) - poleLayerSumN N := by
      rw [hid, hpl]
      ring
    rw [hS, ← add_div]
    exact div_le_div_of_nonneg_right (norm_sub_le _ _) (zetaRes_den_nonneg N)

end Goldbach
