import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.Bertrand
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Vinogradov's Mean Value Theorem (Karatsuba's `p`-adic proof, 0 axioms)

Proves Karatsuba's bound for Vinogradov's mean value `vmvtJ s k P`:
the number of `(x, y) ∈ [0, P)^s × [0, P)^s` with `∑ i, (x i)^j = ∑ i, (y i)^j`
for all `1 ≤ j ≤ k`.

For `k ≥ 2`, `ℓ : ℕ`, `s = k^2 + k * ℓ`, and `P ≥ 1`:
`(vmvtJ s k P : ℝ) ≤ D(k, ℓ) * (P : ℝ) ^ (2 * s - k * (k + 1) / 2 + δ(k, ℓ))`
with `δ(k, ℓ) = (k * (k + 1) / 2 : ℝ) * (1 - 1 / (k : ℝ)) ^ ℓ` and an explicit
constant `D(k, ℓ)` satisfying `D(k, 8 * k) ^ (1 / (s : ℝ)^2) = O(1)`.

Uses zero measure theory (finite Fourier orthogonality on `Fin M`), zero axioms,
and only Mathlib's `Matrix.det_vandermonde_ne_zero_iff`, `MvPolynomial.mul_esymm_eq_sum`,
`Nat.exists_prime_lt_and_le_two_mul`, and `Real.pow_arith_mean_le_arith_mean_pow`.
-/

open scoped BigOperators Matrix
open Finset

namespace Goldbach.VMVT

noncomputable section

/-! ### 1. Combinatorial definitions and shift invariance -/

/-- The `k`-tuple of power sums `(∑ i, (x i)^1, …, ∑ i, (x i)^k)`. -/
def powerSums (k : ℕ) {s : ℕ} (x : Fin s → ℤ) : Fin k → ℤ :=
  fun j => ∑ i : Fin s, (x i) ^ ((j : ℕ) + 1)

/-- Number of pairs `(x, y) ∈ A ×ˢ A` with equal power sums up to degree `k`. -/
def countSol (k : ℕ) {s : ℕ} (A : Finset (Fin s → ℤ)) : ℕ :=
  ((A ×ˢ A).filter (fun xy => powerSums k xy.1 = powerSums k xy.2)).card

/-- The integer box `[0, P)^s` inside `Fin s → ℤ`. -/
def boxTuples (s P : ℕ) : Finset (Fin s → ℤ) :=
  Fintype.piFinset (fun _ : Fin s => Finset.Ico (0 : ℤ) (P : ℤ))

/-- Vinogradov's mean value `J_{s,k}(P)` over `[0, P)^s`. -/
def vmvtJ (s k P : ℕ) : ℕ := countSol k (boxTuples s P)

/-- Shift invariance of power-sum equality: `∑ (x_i + a)^j = ∑ (y_i + a)^j` for `1 ≤ j ≤ k`
holds iff `∑ x_i^j = ∑ y_i^j` for `1 ≤ j ≤ k`. -/
lemma powerSums_shift_eq_iff (k : ℕ) {s : ℕ} (x y : Fin s → ℤ) (a : ℤ) :
    powerSums k (fun i => x i + a) = powerSums k (fun i => y i + a) ↔
      powerSums k x = powerSums k y := by
  have forward : ∀ (u v : Fin s → ℤ) (c : ℤ),
      powerSums k u = powerSums k v →
      powerSums k (fun i => u i + c) = powerSums k (fun i => v i + c) := by
    intro u v c h
    funext j
    simp only [powerSums]
    have hpow : ∀ z : ℤ, (z + c) ^ ((j : ℕ) + 1) =
        ∑ m ∈ Finset.range ((j : ℕ) + 2),
          z ^ m * c ^ ((j : ℕ) + 1 - m) * (((j : ℕ) + 1).choose m : ℤ) :=
      fun z => add_pow z c ((j : ℕ) + 1)
    simp_rw [hpow]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp_rw [← Finset.sum_mul]
    rcases m with _ | m'
    · simp
    · have hm'lt : m' < k := by
        have h1 : m' + 1 < (j : ℕ) + 2 := Finset.mem_range.mp hm
        omega
      have hEq : ∑ i : Fin s, u i ^ (m' + 1) = ∑ i : Fin s, v i ^ (m' + 1) :=
        congr_fun h ⟨m', hm'lt⟩
      rw [hEq]
  constructor
  · intro h
    have h2 := forward _ _ (-a) h
    simpa [add_neg_cancel_right] using h2
  · exact forward x y a

/-- Scaling invariance of power-sum equality for nonzero `p : ℤ`. -/
lemma powerSums_scale_eq_iff (k : ℕ) {s : ℕ} (x y : Fin s → ℤ) {p : ℤ} (hp : p ≠ 0) :
    powerSums k (fun i => p * x i) = powerSums k (fun i => p * y i) ↔
      powerSums k x = powerSums k y := by
  constructor
  · intro h
    funext j
    have hj := congr_fun h j
    simp only [powerSums, mul_pow, ← Finset.mul_sum] at hj
    exact mul_left_cancel₀ (pow_ne_zero _ hp) hj
  · intro h
    funext j
    have hj := congr_fun h j
    simp only [powerSums, mul_pow, ← Finset.mul_sum] at hj ⊢
    rw [hj]

/-- Subset monotonicity of `countSol`. -/
lemma countSol_mono (k : ℕ) {s : ℕ} {A B : Finset (Fin s → ℤ)} (hAB : A ⊆ B) :
    countSol k A ≤ countSol k B := by
  unfold countSol
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hAB hAB))

/-- Shifted-difference count is bounded by `countSol k A` (by Cauchy–Schwarz on fibers). -/
lemma countSol_shifted_le (k : ℕ) {s : ℕ} (A : Finset (Fin s → ℤ)) (lam : Fin k → ℤ) :
    ((A ×ˢ A).filter (fun xy => ∀ j : Fin k, powerSums k xy.1 j - powerSums k xy.2 j = lam j)).card
      ≤ countSol k A := by
  classical
  let imgs : Finset (Fin k → ℤ) := A.image (powerSums k)
  let r : (Fin k → ℤ) → ℕ := fun b => (A.filter (fun x => powerSums k x = b)).card
  have hcount_eq : countSol k A = ∑ b ∈ imgs, r b * r b := by
    unfold countSol
    have hbij : ((A ×ˢ A).filter (fun xy => powerSums k xy.1 = powerSums k xy.2)).card =
        ∑ b ∈ imgs, ((A.filter (fun x => powerSums k x = b)) ×ˢ
          (A.filter (fun y => powerSums k y = b))).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, imgs, Finset.mem_image]
        constructor
        · rintro ⟨⟨hx, hy⟩, hxy⟩
          exact ⟨powerSums k x, ⟨x, hx, rfl⟩, ⟨hx, rfl⟩, ⟨hy, hxy.symm⟩⟩
        · rintro ⟨b, _, ⟨hx, hxb⟩, ⟨hy, hyb⟩⟩
          exact ⟨⟨hx, hy⟩, hxb.trans hyb.symm⟩
      · intro b₁ _ b₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        rintro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
        exact hne (h1.1.2.symm.trans h2.1.2)
    rw [hbij]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.card_product]
  have hshift_eq : ((A ×ˢ A).filter (fun xy => ∀ j : Fin k,
      powerSums k xy.1 j - powerSums k xy.2 j = lam j)).card =
      ∑ b ∈ imgs, r (fun j => b j + lam j) * r b := by
    have hbij : ((A ×ˢ A).filter (fun xy => ∀ j : Fin k,
        powerSums k xy.1 j - powerSums k xy.2 j = lam j)).card =
        ∑ b ∈ imgs, ((A.filter (fun x => powerSums k x = fun j => b j + lam j)) ×ˢ
          (A.filter (fun y => powerSums k y = b))).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, imgs, Finset.mem_image]
        constructor
        · rintro ⟨⟨hx, hy⟩, hxy⟩
          refine ⟨powerSums k y, ⟨y, hy, rfl⟩, ⟨hx, ?_⟩, ⟨hy, rfl⟩⟩
          funext j; linarith [hxy j]
        · rintro ⟨b, _, ⟨hx, hxb⟩, ⟨hy, hyb⟩⟩
          refine ⟨⟨hx, hy⟩, fun j => ?_⟩
          have h1 := congr_fun hxb j
          have h2 := congr_fun hyb j
          linarith
      · intro b₁ _ b₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        rintro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
        exact hne (h1.2.2.symm.trans h2.2.2)
    rw [hbij]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.card_product]
  rw [hshift_eq, hcount_eq]
  have hcs : (∑ b ∈ imgs, (r (fun j => b j + lam j) : ℝ) * (r b : ℝ)) ^ 2 ≤
      (∑ b ∈ imgs, (r (fun j => b j + lam j) : ℝ) ^ 2) * (∑ b ∈ imgs, (r b : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq imgs _ _
  have hshift_sum : ∑ b ∈ imgs, (r (fun j => b j + lam j) : ℝ) ^ 2 ≤
      ∑ b ∈ imgs, (r b : ℝ) ^ 2 := by
    have h1 : ∑ b ∈ imgs, (r (fun j => b j + lam j) : ℝ) ^ 2 =
        ∑ c ∈ imgs.image (fun b j => b j + lam j), (r c : ℝ) ^ 2 := by
      rw [Finset.sum_image (f := fun c => (r c : ℝ) ^ 2)]
      intro b₁ _ b₂ _ h
      funext j
      have hj := congr_fun h j
      linarith
    rw [h1]
    have hsub : (imgs.image (fun b j => b j + lam j)).filter (fun c => c ∈ imgs) ⊆ imgs :=
      fun _ hc => (Finset.mem_filter.mp hc).2
    have hzero : ∀ c ∈ imgs.image (fun b j => b j + lam j), c ∉ imgs → (r c : ℝ) ^ 2 = 0 := by
      intro c _ hc
      have hrc : r c = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx hxc
        exact hc (Finset.mem_image.mpr ⟨x, hx, hxc⟩)
      simp [hrc]
    calc ∑ c ∈ imgs.image (fun b j => b j + lam j), (r c : ℝ) ^ 2
        = ∑ c ∈ (imgs.image (fun b j => b j + lam j)).filter (fun c => c ∈ imgs), (r c : ℝ) ^ 2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun c hc => ?_
          split_ifs with hci
          · rfl
          · exact hzero c hc hci
      _ ≤ ∑ c ∈ imgs, (r c : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  have hsq : (∑ b ∈ imgs, (r (fun j => b j + lam j) : ℝ) * (r b : ℝ)) ^ 2 ≤
      (∑ b ∈ imgs, (r b : ℝ) ^ 2) ^ 2 := by
    calc (∑ b ∈ imgs, (r (fun j => b j + lam j) : ℝ) * (r b : ℝ)) ^ 2
        ≤ (∑ b ∈ imgs, (r (fun j => b j + lam j) : ℝ) ^ 2) * (∑ b ∈ imgs, (r b : ℝ) ^ 2) := hcs
      _ ≤ (∑ b ∈ imgs, (r b : ℝ) ^ 2) * (∑ b ∈ imgs, (r b : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hshift_sum (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (∑ b ∈ imgs, (r b : ℝ) ^ 2) ^ 2 := (sq _).symm
  have hle_real : ∑ b ∈ imgs, (r (fun j => b j + lam j) : ℝ) * (r b : ℝ) ≤
      ∑ b ∈ imgs, (r b : ℝ) * (r b : ℝ) := by
    have hnonneg1 : 0 ≤ ∑ b ∈ imgs, (r (fun j => b j + lam j) : ℝ) * (r b : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hnonneg2 : 0 ≤ ∑ b ∈ imgs, (r b : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hlin := (sq_le_sq₀ hnonneg1 hnonneg2).mp hsq
    simpa [sq] using hlin
  exact_mod_cast hle_real

/-! ### 2. Finite Fourier orthogonality on `Fin M` (no measure theory) -/

/-- Additive character `e(n / M) = exp(2π i n / M)`. -/
noncomputable def eMod (M : ℕ) (n : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (M : ℂ))

lemma eMod_add (M : ℕ) (a b : ℤ) : eMod M (a + b) = eMod M a * eMod M b := by
  unfold eMod
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma eMod_neg (M : ℕ) (a : ℤ) : eMod M (-a) = starRingEnd ℂ (eMod M a) := by
  unfold eMod
  rw [← Complex.exp_conj]
  congr 1
  simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]

lemma eMod_zero (M : ℕ) : eMod M 0 = 1 := by simp [eMod]

lemma eMod_mul_self (M : ℕ) (q : ℤ) (hM : 0 < M) : eMod M ((M : ℤ) * q) = 1 := by
  unfold eMod
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [show 2 * ↑Real.pi * Complex.I * ↑((M : ℤ) * q) / ↑M = (q : ℂ) * (2 * ↑Real.pi * Complex.I) by
    push_cast; field_simp [hM0]]
  exact Complex.exp_int_mul_two_pi_mul_I q

lemma eMod_eq_one_iff {M : ℕ} (hM : 0 < M) (d : ℤ) :
    eMod M d = 1 ↔ (M : ℤ) ∣ d := by
  constructor
  · intro h
    unfold eMod at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hd : (d : ℂ) = (n : ℂ) * (M : ℂ) := by
      have h1 : 2 * ↑Real.pi * Complex.I * (d : ℂ) = (n : ℂ) * (2 * ↑Real.pi * Complex.I) * (M : ℂ) := by
        calc 2 * ↑Real.pi * Complex.I * (d : ℂ)
            = (2 * ↑Real.pi * Complex.I * (d : ℂ) / (M : ℂ)) * (M : ℂ) := by field_simp [hM0]
          _ = (n : ℂ) * (2 * ↑Real.pi * Complex.I) * (M : ℂ) := by rw [hn]
      apply mul_left_cancel₀ hpi
      linear_combination h1
    have hdz : d = (M : ℤ) * n := by
      have hre := congr_arg Complex.re hd
      simp at hre
      exact_mod_cast (by linarith : (d : ℝ) = (M : ℝ) * (n : ℝ))
    exact ⟨n, hdz⟩
  · rintro ⟨q, rfl⟩
    exact eMod_mul_self M q hM

/-- Orthogonality of `eMod M` over `t : Fin M`. -/
lemma sum_eMod_orthog {M : ℕ} (hM : 0 < M) (d : ℤ) :
    ∑ t : Fin M, eMod M ((t : ℤ) * d) = if (M : ℤ) ∣ d then (M : ℂ) else 0 := by
  split_ifs with hd
  · have h1 : ∀ t : Fin M, eMod M ((t : ℤ) * d) = 1 := by
      intro t
      rw [eMod_eq_one_iff hM]
      exact dvd_mul_of_dvd_right hd _
    simp [h1]
  · set ω : ℂ := eMod M d
    have hω_ne : ω ≠ 1 := by
      intro h; exact hd ((eMod_eq_one_iff hM d).mp h)
    have hpow : ∀ t : Fin M, eMod M ((t : ℤ) * d) = ω ^ (t : ℕ) := by
      intro t
      unfold ω eMod
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    simp_rw [hpow]
    rw [Fin.sum_univ_eq_sum_range (fun n => ω ^ n), geom_sum_eq hω_ne]
    have hωM : ω ^ M = 1 := by
      unfold ω eMod
      rw [← Complex.exp_nat_mul]
      have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      rw [show (M : ℂ) * (2 * ↑Real.pi * Complex.I * (d : ℂ) / (M : ℂ)) =
          (d : ℂ) * (2 * ↑Real.pi * Complex.I) by field_simp [hM0]]
      exact Complex.exp_int_mul_two_pi_mul_I d
    rw [hωM, sub_self, zero_div]

/-- Finite Fourier representation of `countSol k A`. -/
lemma countSol_eq_fourier_avg (k : ℕ) {s : ℕ} (A : Finset (Fin s → ℤ)) {M : ℕ} (hM : 0 < M)
    (hbound : ∀ x ∈ A, ∀ y ∈ A, ∀ j : Fin k, |powerSums k x j - powerSums k y j| < (M : ℤ)) :
    (countSol k A : ℝ) = ((M : ℝ) ^ k)⁻¹ *
      ∑ t : Fin k → Fin M,
        ‖∑ x ∈ A, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j)‖ ^ 2 := by
  have hC : ((countSol k A : ℕ) : ℂ) * ((M : ℂ) ^ k) =
      ∑ t : Fin k → Fin M,
        ((‖∑ x ∈ A, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j)‖ ^ 2 : ℝ) : ℂ) := by
    have hterm : ∀ t : Fin k → Fin M,
        ((‖∑ x ∈ A, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j)‖ ^ 2 : ℝ) : ℂ) =
        ∑ xy ∈ A ×ˢ A, ∏ j : Fin k,
          eMod M ((t j : ℤ) * (powerSums k xy.1 j - powerSums k xy.2 j)) := by
      intro t
      push_cast
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← eMod_neg, ← eMod_add]
      congr 1; ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hprod_orthog : ∀ xy ∈ A ×ˢ A,
        ∑ t : Fin k → Fin M, ∏ j : Fin k,
          eMod M ((t j : ℤ) * (powerSums k xy.1 j - powerSums k xy.2 j)) =
        if powerSums k xy.1 = powerSums k xy.2 then (M : ℂ) ^ k else 0 := by
      intro ⟨x, y⟩ hxy
      rw [Finset.mem_product] at hxy
      change ∑ t : Fin k → Fin M, ∏ j : Fin k,
          eMod M ((t j : ℤ) * (powerSums k x j - powerSums k y j)) = _
      rw [← Fintype.prod_sum (fun j (tj : Fin M) =>
          eMod M ((tj : ℤ) * (powerSums k x j - powerSums k y j)))]
      simp_rw [sum_eMod_orthog hM]
      have hdvd_iff : ∀ j : Fin k, (M : ℤ) ∣ (powerSums k x j - powerSums k y j) ↔
          powerSums k x j = powerSums k y j := by
        intro j
        constructor
        · intro hdvd
          have hlt := hbound x hxy.1 y hxy.2 j
          rcases hdvd with ⟨q, hq⟩
          have hq0 : q = 0 := by
            by_contra hqne
            have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hqne
            have h2 : (M : ℤ) ≤ |(M : ℤ) * q| := by
              rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr hM)]
              nlinarith
            rw [← hq] at h2
            omega
          rw [hq0, mul_zero] at hq
          omega
        · intro h; rw [h, sub_self]; exact dvd_zero _
      simp_rw [hdvd_iff]
      split_ifs with heq
      · have h1 : ∀ j : Fin k, (if powerSums k x j = powerSums k y j then (M : ℂ) else 0) = (M : ℂ) := by
          intro j; simp [congr_fun heq j]
        simp [h1]
      · have hex : ∃ j : Fin k, powerSums k x j ≠ powerSums k y j := by
          by_contra hall
          push Not at hall
          exact heq (funext hall)
        obtain ⟨j₀, hj₀⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
    rw [Finset.sum_congr rfl hprod_orthog, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
    rfl
  have hR := congr_arg Complex.re hC
  simp only [Complex.mul_re, Complex.re_sum, Complex.ofReal_re, ← Complex.ofReal_natCast,
    ← Complex.ofReal_pow, Complex.ofReal_im, mul_zero, sub_zero] at hR
  have hMk : (M : ℝ) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hM.ne')
  rw [eq_inv_mul_iff_mul_eq₀ hMk, mul_comm, hR]

/-- Union bound via finite Fourier orthogonality: `countSol k (B ∪ C) ≤ 2 * countSol k B + 2 * countSol k C`. -/
lemma countSol_union_le (k : ℕ) {s : ℕ} (B C : Finset (Fin s → ℤ)) :
    (countSol k (B ∪ C) : ℝ) ≤ 2 * (countSol k B : ℝ) + 2 * (countSol k C : ℝ) := by
  classical
  let BC := B ∪ C
  let M : ℕ := 1 + ∑ x ∈ BC, ∑ j : Fin k, (|powerSums k x j|).toNat +
    ∑ y ∈ BC, ∑ j : Fin k, (|powerSums k y j|).toNat
  have hM : 0 < M := by omega
  have hbound : ∀ x ∈ BC, ∀ y ∈ BC, ∀ j : Fin k, |powerSums k x j - powerSums k y j| < (M : ℤ) := by
    intro x hx y hy j
    have hx1 : |powerSums k x j| ≤ ∑ x' ∈ BC, ∑ j' : Fin k, |powerSums k x' j'| := by
      calc |powerSums k x j|
          ≤ ∑ j' : Fin k, |powerSums k x j'| :=
            Finset.single_le_sum (f := fun j' => |powerSums k x j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
        _ ≤ ∑ x' ∈ BC, ∑ j' : Fin k, |powerSums k x' j'| :=
            Finset.single_le_sum (f := fun x' => ∑ j' : Fin k, |powerSums k x' j'|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hx
    have hy1 : |powerSums k y j| ≤ ∑ y' ∈ BC, ∑ j' : Fin k, |powerSums k y' j'| := by
      calc |powerSums k y j|
          ≤ ∑ j' : Fin k, |powerSums k y j'| :=
            Finset.single_le_sum (f := fun j' => |powerSums k y j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
        _ ≤ ∑ y' ∈ BC, ∑ j' : Fin k, |powerSums k y' j'| :=
            Finset.single_le_sum (f := fun y' => ∑ j' : Fin k, |powerSums k y' j'|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hy
    have hMcast : (M : ℤ) = 1 + (∑ x' ∈ BC, ∑ j' : Fin k, |powerSums k x' j'|) +
        (∑ y' ∈ BC, ∑ j' : Fin k, |powerSums k y' j'|) := by
      dsimp [M]
      push_cast
      simp [Int.toNat_of_nonneg (abs_nonneg _)]
    have htri : |powerSums k x j - powerSums k y j| ≤ |powerSums k x j| + |powerSums k y j| :=
      abs_sub _ _
    linarith
  have hBC := countSol_eq_fourier_avg k BC hM hbound
  have hB := countSol_eq_fourier_avg k B hM
    (fun x hx y hy j => hbound x (Finset.mem_union_left C hx) y (Finset.mem_union_left C hy) j)
  have hC := countSol_eq_fourier_avg k C hM
    (fun x hx y hy j => hbound x (Finset.mem_union_right B hx) y (Finset.mem_union_right B hy) j)
  -- Split `B ∪ C` as disjoint `B ∪ (C \ B)` and use `countSol (C \ B) ≤ countSol C`
  have hC' := countSol_eq_fourier_avg k (C \ B) hM
    (fun x hx y hy j => hbound x (Finset.mem_union_right B (Finset.mem_sdiff.mp hx).1)
      y (Finset.mem_union_right B (Finset.mem_sdiff.mp hy).1) j)
  have hC'_le : (countSol k (C \ B) : ℝ) ≤ (countSol k C : ℝ) := by
    exact_mod_cast countSol_mono k Finset.sdiff_subset
  rw [hBC]
  have hsum_le : ∑ t : Fin k → Fin M,
      ‖∑ x ∈ BC, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j)‖ ^ 2 ≤
      2 * (∑ t : Fin k → Fin M,
        ‖∑ x ∈ B, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j)‖ ^ 2) +
      2 * (∑ t : Fin k → Fin M,
        ‖∑ x ∈ C \ B, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j)‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    have hsplit : ∑ x ∈ BC, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j) =
        (∑ x ∈ B, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j)) +
        (∑ x ∈ C \ B, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j)) := by
      have hunion : BC = B ∪ (C \ B) := by ext x; simp [BC]
      rw [hunion, Finset.sum_union Finset.disjoint_sdiff]
    rw [hsplit]
    set u := ∑ x ∈ B, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j)
    set v := ∑ x ∈ C \ B, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j)
    have htri : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
    nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg u, norm_nonneg v, norm_nonneg (u + v)]
  have hMk_pos : (0 : ℝ) ≤ ((M : ℝ) ^ k)⁻¹ := by positivity
  calc ((M : ℝ) ^ k)⁻¹ * ∑ t : Fin k → Fin M,
        ‖∑ x ∈ BC, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j)‖ ^ 2
      ≤ ((M : ℝ) ^ k)⁻¹ * (2 * (∑ t : Fin k → Fin M,
          ‖∑ x ∈ B, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j)‖ ^ 2) +
        2 * (∑ t : Fin k → Fin M,
          ‖∑ x ∈ C \ B, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_le hMk_pos
    _ = 2 * (countSol k B : ℝ) + 2 * (countSol k (C \ B) : ℝ) := by
        rw [hB, hC']; ring
    _ ≤ 2 * (countSol k B : ℝ) + 2 * (countSol k C : ℝ) := by linarith

/-! ### 3. Newton's identities + Linnik's Vandermonde lifting lemma -/

/-- Over `ZMod p` (`p` prime, `k < p`), the number of injective `a : Fin k → ZMod p` with
prescribed power sums `∑ i, (a i)^(j+1) = lam j` (`j : Fin k`) is at most `k!`. -/
lemma card_zmod_powerSums_eq_le {k p : ℕ} [Fact p.Prime] (hkp : k < p)
    (lam : Fin k → ZMod p) :
    ((Finset.univ : Finset (Fin k → ZMod p)).filter
      (fun a => Function.Injective a ∧ ∀ j : Fin k, ∑ i : Fin k, (a i) ^ ((j : ℕ) + 1) = lam j)).card
      ≤ Nat.factorial k := by
  classical
  set S := (Finset.univ : Finset (Fin k → ZMod p)).filter
    (fun a => Function.Injective a ∧ ∀ j : Fin k, ∑ i : Fin k, (a i) ^ ((j : ℕ) + 1) = lam j)
  rcases S.eq_empty_or_nonempty with hEmpty | ⟨a₀, ha₀⟩
  · rw [hEmpty, Finset.card_empty]; exact Nat.zero_le _
  have ha₀_inj : Function.Injective a₀ := (Finset.mem_filter.mp ha₀).2.1
  have ha₀_eq : ∀ j : Fin k, ∑ i : Fin k, (a₀ i) ^ ((j : ℕ) + 1) = lam j :=
    (Finset.mem_filter.mp ha₀).2.2
  -- Show any `a ∈ S` has the same elementary symmetric polynomials as `a₀`
  have hesymm_eq : ∀ a ∈ S, ∀ r : ℕ, r ≤ k →
      MvPolynomial.aeval a (MvPolynomial.esymm (Fin k) (ZMod p) r) =
      MvPolynomial.aeval a₀ (MvPolynomial.esymm (Fin k) (ZMod p) r) := by
    intro a ha r hr
    have ha_eq : ∀ j : Fin k, ∑ i : Fin k, (a i) ^ ((j : ℕ) + 1) = lam j :=
      (Finset.mem_filter.mp ha).2.2
    induction r using Nat.strong_induction_on with
    | h r ih =>
      rcases r with _ | r'
      · simp [MvPolynomial.esymm_zero]
      · have hchar : ((r' + 1 : ℕ) : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro hdvd
          have := Nat.le_of_dvd (Nat.succ_pos r') hdvd
          omega
        have hnewton := fun (u : Fin k → ZMod p) =>
          congr_arg (MvPolynomial.aeval u)
            (MvPolynomial.mul_esymm_eq_sum (σ := Fin k) (R := ZMod p) (r' + 1))
        have hN_a := hnewton a
        have hN_a0 := hnewton a₀
        simp only [map_mul, map_natCast, map_sum, map_pow, map_neg, map_one] at hN_a hN_a0
        have hsum_eq :
            ∑ x ∈ Finset.antidiagonal (r' + 1) with x.1 < r' + 1,
              (-1) ^ x.1 *
                (MvPolynomial.aeval a) (MvPolynomial.esymm (Fin k) (ZMod p) x.1) *
                (MvPolynomial.aeval a) (MvPolynomial.psum (Fin k) (ZMod p) x.2) =
            ∑ x ∈ Finset.antidiagonal (r' + 1) with x.1 < r' + 1,
              (-1) ^ x.1 *
                (MvPolynomial.aeval a₀) (MvPolynomial.esymm (Fin k) (ZMod p) x.1) *
                (MvPolynomial.aeval a₀) (MvPolynomial.psum (Fin k) (ZMod p) x.2) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx
          have hx1 : x.1 < r' + 1 := hx.2
          have he := ih x.1 hx1 (by omega)
          have hp : (MvPolynomial.aeval a) (MvPolynomial.psum (Fin k) (ZMod p) x.2) =
              (MvPolynomial.aeval a₀) (MvPolynomial.psum (Fin k) (ZMod p) x.2) := by
            simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
            have h1 := ha_eq ⟨x.2 - 1, by omega⟩
            have h2 := ha₀_eq ⟨x.2 - 1, by omega⟩
            have hx2eq : x.2 - 1 + 1 = x.2 := by omega
            rw [hx2eq] at h1 h2
            rw [h1, h2]
          rw [he, hp]
        have hmul : ((r' + 1 : ℕ) : ZMod p) *
            (MvPolynomial.aeval a) (MvPolynomial.esymm (Fin k) (ZMod p) (r' + 1)) =
            ((r' + 1 : ℕ) : ZMod p) *
            (MvPolynomial.aeval a₀) (MvPolynomial.esymm (Fin k) (ZMod p) (r' + 1)) := by
          rw [hN_a, hN_a0, hsum_eq]
        exact mul_left_cancel₀ hchar hmul
  -- Equal elementary symmetric polynomials imply equal monic polynomials `∏ (X - a i)`
  have hpoly_eq : ∀ a ∈ S,
      (∏ i : Fin k, (Polynomial.X - Polynomial.C (a i))) =
      (∏ i : Fin k, (Polynomial.X - Polynomial.C (a₀ i))) := by
    intro a ha
    ext n
    by_cases hn : n ≤ k
    · have hprod_ms : ∀ u : Fin k → ZMod p,
          (∏ i : Fin k, (Polynomial.X - Polynomial.C (u i))) =
          ((Finset.univ.val.map u).map (fun r => Polynomial.X - Polynomial.C r)).prod := by
        intro u
        rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
      rw [hprod_ms a, hprod_ms a₀,
        Multiset.prod_X_sub_C_coeff _ (by simpa using hn),
        Multiset.prod_X_sub_C_coeff _ (by simpa using hn)]
      simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
      congr 1
      have h1 := MvPolynomial.aeval_esymm_eq_multiset_esymm (σ := Fin k) (R := ZMod p) (S := ZMod p)
        (k - n) a
      have h2 := MvPolynomial.aeval_esymm_eq_multiset_esymm (σ := Fin k) (R := ZMod p) (S := ZMod p)
        (k - n) a₀
      have he := hesymm_eq a ha (k - n) (Nat.sub_le k n)
      rw [← h1, ← h2]
      exact he
    · have hdeg : ∀ u : Fin k → ZMod p,
          (∏ i : Fin k, (Polynomial.X - Polynomial.C (u i))).natDegree = k := by
        intro u
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
        simp
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega)]
  -- Equal `∏ (X - a i)` with injective `a, a₀` implies `a = a₀ ∘ σ` for some `σ : Equiv.Perm (Fin k)`
  have hperm : ∀ a ∈ S, ∃ σ : Equiv.Perm (Fin k), a = a₀ ∘ σ := by
    intro a ha
    have ha_inj : Function.Injective a := (Finset.mem_filter.mp ha).2.1
    have hmem : ∀ i : Fin k, ∃ j : Fin k, a i = a₀ j := by
      intro i
      have hroot : Polynomial.eval (a i) (∏ j : Fin k, (Polynomial.X - Polynomial.C (a₀ j))) = 0 := by
        rw [← hpoly_eq a ha, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot
      obtain ⟨j, _, hj⟩ := hroot
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
      exact ⟨j, hj⟩
    let f : Fin k → Fin k := fun i => Classical.choose (hmem i)
    have hf : ∀ i, a i = a₀ (f i) := fun i => Classical.choose_spec (hmem i)
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ h
      apply ha_inj
      rw [hf i₁, hf i₂, h]
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), funext hf⟩
  have hsub : S ⊆ (Finset.univ : Finset (Equiv.Perm (Fin k))).image
      (fun σ : Equiv.Perm (Fin k) => a₀ ∘ (σ : Fin k → Fin k)) := by
    intro a ha
    obtain ⟨σ, rfl⟩ := hperm a ha
    exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, rfl⟩
  calc S.card
      ≤ ((Finset.univ : Finset (Equiv.Perm (Fin k))).image
          (fun σ : Equiv.Perm (Fin k) => a₀ ∘ (σ : Fin k → Fin k))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin k))).card := Finset.card_image_le
    _ = Nat.factorial k := by simp [Fintype.card_perm]

/-- Binomial congruence mod `p^(m+1)` for `m ≥ 1`:
`(u + p^m * t)^n ≡ u^n + n * u^(n-1) * p^m * t [ZMOD p^(m+1)]`. -/
private lemma add_mul_pow_zmod_succ {p m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (u t : ℤ) :
    (p : ℤ) ^ (m + 1) ∣
      ((u + (p : ℤ) ^ m * t) ^ n - (u ^ n + (n : ℤ) * u ^ (n - 1) * ((p : ℤ) ^ m * t))) := by
  rw [add_pow]
  have h01 : ∑ r ∈ Finset.range (n + 1),
      u ^ r * ((p : ℤ) ^ m * t) ^ (n - r) * (n.choose r : ℤ) =
      u ^ n + (n : ℤ) * u ^ (n - 1) * ((p : ℤ) ^ m * t) +
      ∑ r ∈ Finset.range (n - 1),
        u ^ r * ((p : ℤ) ^ m * t) ^ (n - r) * (n.choose r : ℤ) := by
    have hn1 : n + 1 = (n - 1) + 2 := by omega
    rw [hn1, Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : n - 1 + 1 = n := by omega
    have h2 : n - (n - 1) = 1 := by omega
    rw [h1, h2, Nat.sub_self, pow_zero, pow_one, Nat.choose_self,
      ← Nat.choose_symm (Nat.sub_le n 1), h2, Nat.choose_one_right]
    push_cast; ring
  rw [h01, add_sub_cancel_left]
  refine Finset.dvd_sum fun r hr => ?_
  have hrlt : r < n - 1 := Finset.mem_range.mp hr
  have h2 : 2 ≤ n - r := by omega
  have hmul : m + 1 ≤ m * (n - r) := by nlinarith
  have hdvd : (p : ℤ) ^ (m + 1) ∣ ((p : ℤ) ^ m * t) ^ (n - r) := by
    rw [mul_pow, ← pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hmul) _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd _) _

/-- Inductive lifting step for Linnik's congruence lemma: for fixed injective `a : Fin k → ZMod p`,
the number of lifts `x : Fin k → Fin (p^m)` satisfying `∑ (x i)^(j+1) ≡ lam j (mod p^(min (j+1) m))`
is at most `p ^ (m * (m - 1) / 2)`. -/
private lemma linnik_lift_card_le {k p : ℕ} [Fact p.Prime] (hkp : k < p)
    (lam : Fin k → ℤ) (a : Fin k → ZMod p) (ha : Function.Injective a) :
    ∀ m : ℕ, 1 ≤ m → m ≤ k →
      ((Finset.univ : Finset (Fin k → Fin (p ^ m))).filter (fun x =>
        (∀ i : Fin k, ((x i : ℕ) : ZMod p) = a i) ∧
        (∀ j : Fin k, (p : ℤ) ^ (min ((j : ℕ) + 1) m) ∣
          (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ ((j : ℕ) + 1)) - lam j))).card
      ≤ p ^ (m * (m - 1) / 2) := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  intro m hm hmk
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m'
    · -- Base case `m + 1 = 1`: `x i` is uniquely determined by `((x i : ℕ) : ZMod p) = a i`
      have h1 : p ^ (1 * (1 - 1) / 2) = 1 := by simp
      rw [h1]
      refine Finset.card_le_one.mpr ?_
      intro x hx y hy
      have hx1 := (Finset.mem_filter.mp hx).2.1
      have hy1 := (Finset.mem_filter.mp hy).2.1
      funext i
      apply Fin.ext
      have h1 : ((x i : ℕ) : ZMod p) = ((y i : ℕ) : ZMod p) := (hx1 i).trans (hy1 i).symm
      have hlt_x : (x i : ℕ) < p := by simpa using (x i).isLt
      have hlt_y : (y i : ℕ) < p := by simpa using (y i).isLt
      have hval := congr_arg ZMod.val h1
      rw [ZMod.val_natCast_of_lt hlt_x, ZMod.val_natCast_of_lt hlt_y] at hval
      exact hval
    · -- Inductive step `m₀ = m' + 1 → m₀ + 1`
      set m₀ : ℕ := m' + 1
      have hm₀_pos : 1 ≤ m₀ := Nat.succ_pos m'
      have hm₀_le : m₀ ≤ k := by omega
      set S_next := (Finset.univ : Finset (Fin k → Fin (p ^ (m₀ + 1)))).filter (fun x =>
        (∀ i : Fin k, ((x i : ℕ) : ZMod p) = a i) ∧
        (∀ j : Fin k, (p : ℤ) ^ (min ((j : ℕ) + 1) (m₀ + 1)) ∣
          (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ ((j : ℕ) + 1)) - lam j))
      set S_prev := (Finset.univ : Finset (Fin k → Fin (p ^ m₀))).filter (fun x =>
        (∀ i : Fin k, ((x i : ℕ) : ZMod p) = a i) ∧
        (∀ j : Fin k, (p : ℤ) ^ (min ((j : ℕ) + 1) m₀) ∣
          (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ ((j : ℕ) + 1)) - lam j))
      let proj : (Fin k → Fin (p ^ (m₀ + 1))) → (Fin k → Fin (p ^ m₀)) :=
        fun x i => ⟨(x i : ℕ) % p ^ m₀, Nat.mod_lt _ (pow_pos hp_pos m₀)⟩
      have hmaps : ∀ x ∈ S_next, proj x ∈ S_prev := by
        intro x hx
        obtain ⟨_, hxa, hxdvd⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro i
          have hmod : ((x i : ℕ) % p ^ m₀) % p = (x i : ℕ) % p :=
            Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))
          have hcast : (((x i : ℕ) % p ^ m₀ : ℕ) : ZMod p) = ((x i : ℕ) : ZMod p) := by
            rw [← ZMod.natCast_mod, hmod, ZMod.natCast_mod]
          exact hcast.trans (hxa i)
        · intro j
          have h1 := hxdvd j
          have hd1 : (p : ℤ) ^ (min ((j : ℕ) + 1) m₀) ∣
              (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ ((j : ℕ) + 1)) - lam j :=
            dvd_trans (pow_dvd_pow (p : ℤ) (min_le_min_left _ (Nat.le_succ m₀))) h1
          have hdiff : (p : ℤ) ^ m₀ ∣
              (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ ((j : ℕ) + 1)) -
              (∑ i : Fin k, (((x i : ℕ) % p ^ m₀ : ℕ) : ℤ) ^ ((j : ℕ) + 1)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.dvd_sum fun i _ => ?_
            have hdiv : (p : ℤ) ^ m₀ ∣ ((x i : ℕ) : ℤ) - (((x i : ℕ) % p ^ m₀ : ℕ) : ℤ) := by
              refine ⟨((x i : ℕ) / p ^ m₀ : ℕ), ?_⟩
              have hq := Nat.div_add_mod (x i : ℕ) (p ^ m₀)
              have hqz : ((p ^ m₀ * ((x i : ℕ) / p ^ m₀) + (x i : ℕ) % p ^ m₀ : ℕ) : ℤ) =
                  ((x i : ℕ) : ℤ) := by exact_mod_cast hq
              rw [← hqz]; push_cast; ring
            exact dvd_trans hdiv (sub_dvd_pow_sub_pow _ _ _)
          have hd2 : (p : ℤ) ^ (min ((j : ℕ) + 1) m₀) ∣
              (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ ((j : ℕ) + 1)) -
              (∑ i : Fin k, (((x i : ℕ) % p ^ m₀ : ℕ) : ℤ) ^ ((j : ℕ) + 1)) :=
            dvd_trans (pow_dvd_pow (p : ℤ) (Nat.min_le_right _ _)) hdiff
          have hsub := dvd_sub hd1 hd2
          have heq : (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ ((j : ℕ) + 1)) - lam j -
              ((∑ i : Fin k, ((x i : ℕ) : ℤ) ^ ((j : ℕ) + 1)) -
                ∑ i : Fin k, (((x i : ℕ) % p ^ m₀ : ℕ) : ℤ) ^ ((j : ℕ) + 1)) =
              (∑ i : Fin k, (((proj x i : ℕ) : ℤ)) ^ ((j : ℕ) + 1)) - lam j := by
            simp only [proj]; ring
          rwa [heq] at hsub
      -- Matrix `M_{j, i} = (j + 1) * (a i)^j` over `ZMod p` is invertible
      let M : Matrix (Fin k) (Fin k) (ZMod p) :=
        Matrix.of fun j i => (((j : ℕ) + 1 : ℕ) : ZMod p) * (a i) ^ (j : ℕ)
      have hM_det : M.det ≠ 0 := by
        have hM_eq : M = Matrix.diagonal (fun j : Fin k => (((j : ℕ) + 1 : ℕ) : ZMod p)) *
            (Matrix.vandermonde a)ᵀ := by
          ext j i
          simp [M, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vandermonde_apply]
        rw [hM_eq, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
        refine mul_ne_zero ?_ ?_
        · rw [Finset.prod_ne_zero_iff]
          intro j _
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro hdvd
          have := Nat.le_of_dvd (Nat.succ_pos j.1) hdvd
          omega
        · exact Matrix.det_vandermonde_ne_zero_iff.mpr ha
      have hM_inj : Function.Injective M.mulVec := by
        intro u v huv
        have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det
        have h1 := congr_arg (M⁻¹.mulVec) huv
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec, Matrix.one_mulVec] at h1
        exact h1
      -- Each fiber of `proj` over `x₀ ∈ S_prev` has cardinality `≤ p ^ m₀`
      have hfiber_le : ∀ x₀ ∈ S_prev, (S_next.filter (fun x => proj x = x₀)).card ≤ p ^ m₀ := by
        intro x₀ hx₀
        let coord : (Fin k → Fin (p ^ (m₀ + 1))) → (Fin m₀ → ZMod p) :=
          fun x j => M.mulVec (fun i => (((x i : ℕ) / p ^ m₀ : ℕ) : ZMod p)) ⟨j.1, by omega⟩
        have hinj : Set.InjOn coord (S_next.filter (fun x => proj x = x₀) : Set _) := by
          intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_filter] at hx hy
          obtain ⟨hxS, hx0⟩ := hx
          obtain ⟨hyS, hy0⟩ := hy
          have hxdvd := (Finset.mem_filter.mp hxS).2.2
          have hydvd := (Finset.mem_filter.mp hyS).2.2
          have hx0a := (Finset.mem_filter.mp hx₀).2.1
          -- Show `M.mulVec (t_x) = M.mulVec (t_y)` for all `j : Fin k`
          let tx : Fin k → ZMod p := fun i => (((x i : ℕ) / p ^ m₀ : ℕ) : ZMod p)
          let ty : Fin k → ZMod p := fun i => (((y i : ℕ) / p ^ m₀ : ℕ) : ZMod p)
          have hmv : M.mulVec tx = M.mulVec ty := by
            funext j
            by_cases hj : (j : ℕ) < m₀
            · exact congr_fun hxy ⟨j.1, hj⟩
            · -- For `m₀ ≤ j`, both `x` and `y` satisfy the `p^(m₀ + 1)` congruence
              have hmin : min ((j : ℕ) + 1) (m₀ + 1) = m₀ + 1 := by omega
              have hdx := hxdvd j; rw [hmin] at hdx
              have hdy := hydvd j; rw [hmin] at hdy
              have hdiff_xy : (p : ℤ) ^ (m₀ + 1) ∣
                  (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ ((j : ℕ) + 1)) -
                  (∑ i : Fin k, ((y i : ℕ) : ℤ) ^ ((j : ℕ) + 1)) := by
                simpa [sub_sub_sub_cancel_right] using dvd_sub hdx hdy
              -- Expand `x i = x₀ i + p^m₀ * (x i / p^m₀)` and `y i = x₀ i + p^m₀ * (y i / p^m₀)`
              have hexp : ∀ z : Fin k → Fin (p ^ (m₀ + 1)), proj z = x₀ →
                  (p : ℤ) ^ (m₀ + 1) ∣
                    (∑ i : Fin k, ((z i : ℕ) : ℤ) ^ ((j : ℕ) + 1)) -
                    ((∑ i : Fin k, ((x₀ i : ℕ) : ℤ) ^ ((j : ℕ) + 1)) +
                     (p : ℤ) ^ m₀ * ∑ i : Fin k,
                       (((j : ℕ) + 1 : ℕ) : ℤ) * ((x₀ i : ℕ) : ℤ) ^ (j : ℕ) *
                       (((z i : ℕ) / p ^ m₀ : ℕ) : ℤ)) := by
                intro z hz0
                rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
                refine Finset.dvd_sum fun i _ => ?_
                have hzi : ((z i : ℕ) : ℤ) = ((x₀ i : ℕ) : ℤ) +
                    (p : ℤ) ^ m₀ * (((z i : ℕ) / p ^ m₀ : ℕ) : ℤ) := by
                  have h0 : (x₀ i : ℕ) = (z i : ℕ) % p ^ m₀ := by
                    have := congr_fun hz0 i
                    exact (congr_arg Fin.val this).symm
                  rw [h0]
                  have hdm := Nat.div_add_mod (z i : ℕ) (p ^ m₀)
                  have hdmz : ((p ^ m₀ * ((z i : ℕ) / p ^ m₀) + (z i : ℕ) % p ^ m₀ : ℕ) : ℤ) =
                      ((z i : ℕ) : ℤ) := by exact_mod_cast hdm
                  rw [← hdmz]; push_cast; ring
                rw [hzi]
                have hbin := add_mul_pow_zmod_succ (p := p) (m := m₀) (n := (j : ℕ) + 1)
                  hm₀_pos (Nat.succ_pos j.1)
                  ((x₀ i : ℕ) : ℤ) (((z i : ℕ) / p ^ m₀ : ℕ) : ℤ)
                have hsub1 : (j : ℕ) + 1 - 1 = (j : ℕ) := Nat.add_sub_cancel _ _
                rw [hsub1] at hbin
                have heq : ((x₀ i : ℕ) : ℤ) ^ ((j : ℕ) + 1) +
                    (((j : ℕ) + 1 : ℕ) : ℤ) * ((x₀ i : ℕ) : ℤ) ^ (j : ℕ) *
                      ((p : ℤ) ^ m₀ * (((z i : ℕ) / p ^ m₀ : ℕ) : ℤ)) =
                    ((x₀ i : ℕ) : ℤ) ^ ((j : ℕ) + 1) +
                    (p : ℤ) ^ m₀ * ((((j : ℕ) + 1 : ℕ) : ℤ) * ((x₀ i : ℕ) : ℤ) ^ (j : ℕ) *
                      (((z i : ℕ) / p ^ m₀ : ℕ) : ℤ)) := by ring
                rwa [heq] at hbin
              have hex := hexp x hx0
              have hey := hexp y hy0
              have hlin : (p : ℤ) ^ (m₀ + 1) ∣
                  (p : ℤ) ^ m₀ * ((∑ i : Fin k, (((j : ℕ) + 1 : ℕ) : ℤ) *
                    ((x₀ i : ℕ) : ℤ) ^ (j : ℕ) * (((x i : ℕ) / p ^ m₀ : ℕ) : ℤ)) -
                  (∑ i : Fin k, (((j : ℕ) + 1 : ℕ) : ℤ) *
                    ((x₀ i : ℕ) : ℤ) ^ (j : ℕ) * (((y i : ℕ) / p ^ m₀ : ℕ) : ℤ))) := by
                have h1 := dvd_add (dvd_sub hdiff_xy hex) hey
                have heq : (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ ((j : ℕ) + 1)) -
                    (∑ i : Fin k, ((y i : ℕ) : ℤ) ^ ((j : ℕ) + 1)) -
                    ((∑ i : Fin k, ((x i : ℕ) : ℤ) ^ ((j : ℕ) + 1)) -
                      ((∑ i : Fin k, ((x₀ i : ℕ) : ℤ) ^ ((j : ℕ) + 1)) +
                        (p : ℤ) ^ m₀ * ∑ i : Fin k, (((j : ℕ) + 1 : ℕ) : ℤ) *
                          ((x₀ i : ℕ) : ℤ) ^ (j : ℕ) * (((x i : ℕ) / p ^ m₀ : ℕ) : ℤ))) +
                    ((∑ i : Fin k, ((y i : ℕ) : ℤ) ^ ((j : ℕ) + 1)) -
                      ((∑ i : Fin k, ((x₀ i : ℕ) : ℤ) ^ ((j : ℕ) + 1)) +
                        (p : ℤ) ^ m₀ * ∑ i : Fin k, (((j : ℕ) + 1 : ℕ) : ℤ) *
                          ((x₀ i : ℕ) : ℤ) ^ (j : ℕ) * (((y i : ℕ) / p ^ m₀ : ℕ) : ℤ))) =
                    (p : ℤ) ^ m₀ * ((∑ i : Fin k, (((j : ℕ) + 1 : ℕ) : ℤ) *
                      ((x₀ i : ℕ) : ℤ) ^ (j : ℕ) * (((x i : ℕ) / p ^ m₀ : ℕ) : ℤ)) -
                    (∑ i : Fin k, (((j : ℕ) + 1 : ℕ) : ℤ) *
                      ((x₀ i : ℕ) : ℤ) ^ (j : ℕ) * (((y i : ℕ) / p ^ m₀ : ℕ) : ℤ))) := by ring
                rwa [heq] at h1
              rw [pow_succ] at hlin
              have hlin_p : (p : ℤ) ∣
                  (∑ i : Fin k, (((j : ℕ) + 1 : ℕ) : ℤ) *
                    ((x₀ i : ℕ) : ℤ) ^ (j : ℕ) * (((x i : ℕ) / p ^ m₀ : ℕ) : ℤ)) -
                  (∑ i : Fin k, (((j : ℕ) + 1 : ℕ) : ℤ) *
                    ((x₀ i : ℕ) : ℤ) ^ (j : ℕ) * (((y i : ℕ) / p ^ m₀ : ℕ) : ℤ)) :=
                (mul_dvd_mul_iff_left (pow_ne_zero m₀ (by exact_mod_cast hp_pos.ne'))).mp hlin
              have h0z : (((∑ i : Fin k, (((j : ℕ) + 1 : ℕ) : ℤ) *
                    ((x₀ i : ℕ) : ℤ) ^ (j : ℕ) * (((x i : ℕ) / p ^ m₀ : ℕ) : ℤ)) -
                  (∑ i : Fin k, (((j : ℕ) + 1 : ℕ) : ℤ) *
                    ((x₀ i : ℕ) : ℤ) ^ (j : ℕ) * (((y i : ℕ) / p ^ m₀ : ℕ) : ℤ)) : ℤ) : ZMod p) = 0 :=
                (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hlin_p
              rw [Int.cast_sub, sub_eq_zero] at h0z
              simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_pow, hx0a] at h0z
              simpa [Matrix.mulVec, dotProduct, M, tx, ty] using h0z
          have ht_eq : tx = ty := hM_inj hmv
          funext i
          apply Fin.ext
          have hmod_eq : (x i : ℕ) % p ^ m₀ = (y i : ℕ) % p ^ m₀ := by
            have h1 := congr_arg Fin.val (congr_fun hx0 i)
            have h2 := congr_arg Fin.val (congr_fun hy0 i)
            exact h1.trans h2.symm
          have hdiv_lt_x : (x i : ℕ) / p ^ m₀ < p := by
            rw [Nat.div_lt_iff_lt_mul (pow_pos hp_pos m₀), ← pow_succ']
            exact (x i).isLt
          have hdiv_lt_y : (y i : ℕ) / p ^ m₀ < p := by
            rw [Nat.div_lt_iff_lt_mul (pow_pos hp_pos m₀), ← pow_succ']
            exact (y i).isLt
          have hdiv_eq : (x i : ℕ) / p ^ m₀ = (y i : ℕ) / p ^ m₀ := by
            have hval := congr_arg ZMod.val (congr_fun ht_eq i)
            dsimp [tx, ty] at hval
            rw [ZMod.val_natCast_of_lt hdiv_lt_x, ZMod.val_natCast_of_lt hdiv_lt_y] at hval
            exact hval
          rw [← Nat.div_add_mod (x i : ℕ) (p ^ m₀), ← Nat.div_add_mod (y i : ℕ) (p ^ m₀),
            hdiv_eq, hmod_eq]
        calc (S_next.filter (fun x => proj x = x₀)).card
            = ((S_next.filter (fun x => proj x = x₀)).image coord).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ : Finset (Fin m₀ → ZMod p)).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = p ^ m₀ := by simp [ZMod.card]
      -- Sum fiber sizes over `S_prev`
      have hcard_eq : S_next.card = ∑ x₀ ∈ S_prev, (S_next.filter (fun x => proj x = x₀)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
      have hih : S_prev.card ≤ p ^ (m₀ * (m₀ - 1) / 2) := ih hm₀_pos hm₀_le
      calc S_next.card
          = ∑ x₀ ∈ S_prev, (S_next.filter (fun x => proj x = x₀)).card := hcard_eq
        _ ≤ ∑ _x₀ ∈ S_prev, p ^ m₀ := Finset.sum_le_sum hfiber_le
        _ = S_prev.card * p ^ m₀ := by simp
        _ ≤ p ^ (m₀ * (m₀ - 1) / 2) * p ^ m₀ := Nat.mul_le_mul_right _ hih
        _ = p ^ (m₀ * (m₀ - 1) / 2 + m₀) := (pow_add p _ _).symm
        _ = p ^ ((m₀ + 1) * m₀ / 2) := by
            congr 1
            have h : m₀ * (m₀ - 1) + 2 * m₀ = (m₀ + 1) * m₀ := by
              cases m₀ with | zero => omega | succ n => simp only [Nat.add_sub_cancel]; ring
            rw [← h, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

/-- **Linnik's congruence lemma**: for a prime `p > k ≥ 1` and any `lam : Fin k → ℤ`, the number of
`x : Fin k → Fin (p^k)` with `x i` pairwise distinct mod `p` and
`∑ i, (x i)^(j+1) ≡ lam j (mod p^(j+1))` for all `j : Fin k` is at most `k! * p^(k*(k-1)/2)`. -/
lemma linnik_congruence_card_le {k p : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hkp : k < p)
    (lam : Fin k → ℤ) :
    ((Finset.univ : Finset (Fin k → Fin (p ^ k))).filter (fun x =>
      Function.Injective (fun i => ((x i : ℕ) : ZMod p)) ∧
      ∀ j : Fin k, (p : ℤ) ^ ((j : ℕ) + 1) ∣
        (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ ((j : ℕ) + 1)) - lam j)).card
    ≤ Nat.factorial k * p ^ (k * (k - 1) / 2) := by
  classical
  set S := (Finset.univ : Finset (Fin k → Fin (p ^ k))).filter (fun x =>
    Function.Injective (fun i => ((x i : ℕ) : ZMod p)) ∧
    ∀ j : Fin k, (p : ℤ) ^ ((j : ℕ) + 1) ∣
      (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ ((j : ℕ) + 1)) - lam j)
  set A := (Finset.univ : Finset (Fin k → ZMod p)).filter (fun a =>
    Function.Injective a ∧ ∀ j : Fin k, ∑ i : Fin k, (a i) ^ ((j : ℕ) + 1) = (lam j : ZMod p))
  let red : (Fin k → Fin (p ^ k)) → (Fin k → ZMod p) := fun x i => ((x i : ℕ) : ZMod p)
  have hmaps : ∀ x ∈ S, red x ∈ A := by
    intro x hx
    obtain ⟨_, hinj, hdvd⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, fun j => ?_⟩
    have hp1 : (p : ℤ) ∣ (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ ((j : ℕ) + 1)) - lam j :=
      dvd_trans (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero j.1)) (hdvd j)
    have h0 : (((∑ i : Fin k, ((x i : ℕ) : ℤ) ^ ((j : ℕ) + 1)) - lam j : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hp1
    rw [Int.cast_sub, sub_eq_zero] at h0
    simpa [red] using h0
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc ∑ a ∈ A, (S.filter (fun x => red x = a)).card
      ≤ ∑ _a ∈ A, p ^ (k * (k - 1) / 2) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have ha_inj := (Finset.mem_filter.mp ha).2.1
        have hsub : S.filter (fun x => red x = a) ⊆
            (Finset.univ : Finset (Fin k → Fin (p ^ k))).filter (fun x =>
              (∀ i : Fin k, ((x i : ℕ) : ZMod p) = a i) ∧
              (∀ j : Fin k, (p : ℤ) ^ (min ((j : ℕ) + 1) k) ∣
                (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ ((j : ℕ) + 1)) - lam j)) := by
          intro x hx
          obtain ⟨hxS, hxred⟩ := Finset.mem_filter.mp hx
          have hdvd := (Finset.mem_filter.mp hxS).2.2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => congr_fun hxred i, fun j => ?_⟩
          have hmin : min ((j : ℕ) + 1) k = (j : ℕ) + 1 := Nat.min_eq_left (Nat.succ_le_of_lt j.2)
          rw [hmin]; exact hdvd j
        exact (Finset.card_le_card hsub).trans (linnik_lift_card_le hkp lam a ha_inj k hk le_rfl)
    _ = A.card * p ^ (k * (k - 1) / 2) := by simp
    _ ≤ Nat.factorial k * p ^ (k * (k - 1) / 2) :=
        Nat.mul_le_mul_right _ (card_zmod_powerSums_eq_le hkp (fun j => (lam j : ZMod p)))

/-! ### 4. Karatsuba's `p`-adic recursion and `vmvt_karatsuba` -/

/-- Power-mean inequality for a finite complex sum:
`‖∑ a ∈ S, f a‖ ^ n ≤ S.card ^ (n - 1) * ∑ a ∈ S, ‖f a‖ ^ n` for `n ≥ 1`. -/
lemma norm_sum_pow_le {α : Type*} (S : Finset α) (f : α → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ‖∑ a ∈ S, f a‖ ^ n ≤ (S.card : ℝ) ^ (n - 1) * ∑ a ∈ S, ‖f a‖ ^ n := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [zero_pow (by omega : n ≠ 0)]
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hpm := Real.pow_arith_mean_le_arith_mean_pow S
    (fun _ => ((S.card : ℝ)⁻¹)) (fun a => ‖f a‖)
    (fun _ _ => by positivity)
    (by simp [hcard_pos.ne'])
    (fun _ _ => norm_nonneg _) n
  have htri : ‖∑ a ∈ S, f a‖ ≤ ∑ a ∈ S, ‖f a‖ := norm_sum_le S f
  have hpow : ‖∑ a ∈ S, f a‖ ^ n ≤ (∑ a ∈ S, ‖f a‖) ^ n :=
    pow_le_pow_left₀ (norm_nonneg _) htri n
  have h1 : (∑ a ∈ S, (S.card : ℝ)⁻¹ * ‖f a‖) ^ n =
      ((S.card : ℝ)⁻¹) ^ n * (∑ a ∈ S, ‖f a‖) ^ n := by
    rw [← Finset.mul_sum, mul_pow]
  have h2 : ∑ a ∈ S, (S.card : ℝ)⁻¹ * ‖f a‖ ^ n =
      (S.card : ℝ)⁻¹ * ∑ a ∈ S, ‖f a‖ ^ n := by
    rw [← Finset.mul_sum]
  rw [h1, h2] at hpm
  have hmul := mul_le_mul_of_nonneg_left hpm (pow_nonneg hcard_pos.le n)
  have hL : (S.card : ℝ) ^ n * (((S.card : ℝ)⁻¹) ^ n * (∑ a ∈ S, ‖f a‖) ^ n) =
      (∑ a ∈ S, ‖f a‖) ^ n := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hcard_pos.ne', one_pow, one_mul]
  have hR : (S.card : ℝ) ^ n * ((S.card : ℝ)⁻¹ * ∑ a ∈ S, ‖f a‖ ^ n) =
      (S.card : ℝ) ^ (n - 1) * ∑ a ∈ S, ‖f a‖ ^ n := by
    rw [← mul_assoc]
    congr 1
    cases n with
    | zero => omega
    | succ m => rw [pow_succ, mul_assoc, mul_inv_cancel₀ hcard_pos.ne', mul_one, Nat.add_sub_cancel]
  rw [hL, hR] at hmul
  exact hpow.trans hmul

/-- Finite union bound for `countSol`: if `A ⊆ B.biUnion F`, then
`(countSol k A : ℝ) ≤ (B.card : ℝ) * ∑ b ∈ B, (countSol k (F b) : ℝ)`. -/
lemma countSol_biUnion_le {ι : Type*} [DecidableEq ι] (k : ℕ) {s : ℕ}
    (A : Finset (Fin s → ℤ)) (B : Finset ι) (F : ι → Finset (Fin s → ℤ))
    (hcov : A ⊆ B.biUnion F) :
    (countSol k A : ℝ) ≤ (B.card : ℝ) * ∑ b ∈ B, (countSol k (F b) : ℝ) := by
  classical
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · have hA : A = ∅ := Finset.subset_empty.mp (by simpa using hcov)
    simp [hA, countSol]
  -- Assign each `x ∈ A` to a single `b ∈ B` with `x ∈ F b`
  have hex : ∀ x ∈ A, ∃ b ∈ B, x ∈ F b := fun x hx => Finset.mem_biUnion.mp (hcov hx)
  let chooseB : (Fin s → ℤ) → Option ι := fun x =>
    if hx : x ∈ A then some (Classical.choose (hex x hx)) else none
  let G : ι → Finset (Fin s → ℤ) := fun b => A.filter (fun x => chooseB x = some b)
  have hG_sub : ∀ b ∈ B, G b ⊆ F b := by
    intro b _ x hx
    obtain ⟨hxA, hch⟩ := Finset.mem_filter.mp hx
    simp only [chooseB, dif_pos hxA, Option.some.injEq] at hch
    rw [← hch]
    exact (Classical.choose_spec (hex x hxA)).2
  have hA_eq : A = B.biUnion G := by
    ext x
    simp only [Finset.mem_biUnion, G, Finset.mem_filter]
    constructor
    · intro hxA
      refine ⟨Classical.choose (hex x hxA), (Classical.choose_spec (hex x hxA)).1, hxA, ?_⟩
      simp [chooseB, dif_pos hxA]
    · rintro ⟨_, _, hxA, _⟩; exact hxA
  have hdisj : Set.PairwiseDisjoint (B : Set ι) G := by
    intro b₁ _ b₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    exact hne (Option.some.inj (e1.symm.trans e2))
  let M : ℕ := 1 + ∑ x ∈ A, ∑ j : Fin k, (|powerSums k x j|).toNat +
    ∑ y ∈ A, ∑ j : Fin k, (|powerSums k y j|).toNat
  have hM : 0 < M := by omega
  have hbound : ∀ x ∈ A, ∀ y ∈ A, ∀ j : Fin k, |powerSums k x j - powerSums k y j| < (M : ℤ) := by
    intro x hx y hy j
    have hx1 : |powerSums k x j| ≤ ∑ x' ∈ A, ∑ j' : Fin k, |powerSums k x' j'| :=
      (Finset.single_le_sum (f := fun j' => |powerSums k x j'|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun x' => ∑ j' : Fin k, |powerSums k x' j'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hx)
    have hy1 : |powerSums k y j| ≤ ∑ y' ∈ A, ∑ j' : Fin k, |powerSums k y' j'| :=
      (Finset.single_le_sum (f := fun j' => |powerSums k y j'|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun y' => ∑ j' : Fin k, |powerSums k y' j'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hy)
    have hMcast : (M : ℤ) = 1 + (∑ x' ∈ A, ∑ j' : Fin k, |powerSums k x' j'|) +
        (∑ y' ∈ A, ∑ j' : Fin k, |powerSums k y' j'|) := by
      dsimp [M]; push_cast; simp [Int.toNat_of_nonneg (abs_nonneg _)]
    linarith [abs_sub (powerSums k x j) (powerSums k y j)]
  have hA_f := countSol_eq_fourier_avg k A hM hbound
  have hG_f : ∀ b ∈ B, (countSol k (G b) : ℝ) = ((M : ℝ) ^ k)⁻¹ *
      ∑ t : Fin k → Fin M,
        ‖∑ x ∈ G b, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j)‖ ^ 2 := by
    intro b _
    exact countSol_eq_fourier_avg k (G b) hM
      (fun x hx y hy j => hbound x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 j)
  rw [hA_f]
  have hsum_le : ∑ t : Fin k → Fin M,
      ‖∑ x ∈ A, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j)‖ ^ 2 ≤
      (B.card : ℝ) * ∑ b ∈ B, ∑ t : Fin k → Fin M,
        ‖∑ x ∈ G b, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j)‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    have hsp : ∑ x ∈ A, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j) =
        ∑ b ∈ B, ∑ x ∈ G b, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j) := by
      conv_lhs => rw [hA_eq]
      exact Finset.sum_biUnion hdisj
    rw [hsp]
    have hpm := norm_sum_pow_le B
      (fun b => ∑ x ∈ G b, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j)) (n := 2) (by omega)
    rw [show 2 - 1 = 1 from rfl, pow_one] at hpm
    exact hpm
  have hMk_pos : (0 : ℝ) ≤ ((M : ℝ) ^ k)⁻¹ := by positivity
  calc ((M : ℝ) ^ k)⁻¹ * ∑ t : Fin k → Fin M,
        ‖∑ x ∈ A, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j)‖ ^ 2
      ≤ ((M : ℝ) ^ k)⁻¹ * ((B.card : ℝ) * ∑ b ∈ B, ∑ t : Fin k → Fin M,
          ‖∑ x ∈ G b, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le hMk_pos
    _ = (B.card : ℝ) * ∑ b ∈ B, ((M : ℝ) ^ k)⁻¹ * ∑ t : Fin k → Fin M,
          ‖∑ x ∈ G b, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j)‖ ^ 2 := by
        rw [← Finset.mul_sum]; ring
    _ = (B.card : ℝ) * ∑ b ∈ B, (countSol k (G b) : ℝ) := by
        congr 1; exact Finset.sum_congr rfl fun b hb => (hG_f b hb).symm
    _ ≤ (B.card : ℝ) * ∑ b ∈ B, (countSol k (F b) : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun b hb => by exact_mod_cast countSol_mono k (hG_sub b hb))
          (Nat.cast_nonneg _)

/-- The residue-class slice `{x ∈ [0, P) | x % p = a}`. -/
def resSlice (P p : ℕ) (a : ℤ) : Finset ℤ :=
  (Finset.Ico (0 : ℤ) (P : ℤ)).filter (fun x => x % (p : ℤ) = a)

/-- `countSol` on a single residue class `x_i ≡ a (mod p)` is bounded by `vmvtJ s k (P / p + 1)`. -/
lemma countSol_resSlice_le (s k P p : ℕ) (hp : 0 < p) (a : ℤ) :
    countSol k (Fintype.piFinset (fun _ : Fin s => resSlice P p a)) ≤ vmvtJ s k (P / p + 1) := by
  classical
  set A := Fintype.piFinset (fun _ : Fin s => resSlice P p a)
  set B := boxTuples s (P / p + 1)
  let φ : (Fin s → ℤ) → (Fin s → ℤ) := fun x i => (x i - a) / (p : ℤ)
  have hmaps : ∀ x ∈ A, φ x ∈ B := by
    intro x hx
    rw [Fintype.mem_piFinset] at hx
    unfold B boxTuples
    rw [Fintype.mem_piFinset]
    intro i
    have hxi := Finset.mem_filter.mp (hx i)
    obtain ⟨h0, hP⟩ := Finset.mem_Ico.mp hxi.1
    have hmod : x i % (p : ℤ) = a := hxi.2
    have hdiv_eq : (x i - a) / (p : ℤ) = x i / (p : ℤ) := by
      have h1 := Int.emod_add_mul_ediv (x i) (p : ℤ)
      rw [hmod] at h1
      have h2 : x i - a = (p : ℤ) * (x i / (p : ℤ)) := by linarith
      rw [h2, Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne')]
    rw [Finset.mem_Ico]
    dsimp [φ]; rw [hdiv_eq]
    constructor
    · exact Int.ediv_nonneg h0 (by positivity)
    · have hlt : x i < (p : ℤ) * ((P / p + 1 : ℕ) : ℤ) := by
        have hdm := Nat.div_add_mod P p
        have hmlt := Nat.mod_lt P hp
        have hP_le : P < p * (P / p + 1) := by nlinarith
        have hPz : (P : ℤ) < (p : ℤ) * ((P / p + 1 : ℕ) : ℤ) := by exact_mod_cast hP_le
        linarith
      exact Int.ediv_lt_of_lt_mul (by positivity) (by rw [mul_comm]; exact hlt)
  have hinj : Set.InjOn φ (A : Set (Fin s → ℤ)) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Fintype.mem_piFinset] at hx hy
    funext i
    have hxm : x i % (p : ℤ) = a := (Finset.mem_filter.mp (hx i)).2
    have hym : y i % (p : ℤ) = a := (Finset.mem_filter.mp (hy i)).2
    have h1 := Int.emod_add_mul_ediv (x i) (p : ℤ)
    have h2 := Int.emod_add_mul_ediv (y i) (p : ℤ)
    have hq : (x i - a) / (p : ℤ) = (y i - a) / (p : ℤ) := congr_fun hxy i
    have hqx : x i - a = (p : ℤ) * (x i / (p : ℤ)) := by linarith
    have hqy : y i - a = (p : ℤ) * (y i / (p : ℤ)) := by linarith
    rw [hqx, hqy, Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne'),
      Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne')] at hq
    rw [hq] at hqx
    linarith
  have hps : ∀ x ∈ A, ∀ y ∈ A, powerSums k x = powerSums k y → powerSums k (φ x) = powerSums k (φ y) := by
    intro x hx y hy hxy
    have hshift := (powerSums_shift_eq_iff k x y (-a)).mpr hxy
    have hscale : ∀ z ∈ A, (fun i => z i + (-a)) = fun i => (p : ℤ) * φ z i := by
      intro z hz
      rw [Fintype.mem_piFinset] at hz
      funext i
      have hzm : z i % (p : ℤ) = a := (Finset.mem_filter.mp (hz i)).2
      have h1 := Int.emod_add_mul_ediv (z i) (p : ℤ)
      have hqz : z i - a = (p : ℤ) * (z i / (p : ℤ)) := by linarith
      dsimp [φ]
      rw [hqz, Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne')]
      linarith
    rw [hscale x hx, hscale y hy] at hshift
    exact (powerSums_scale_eq_iff k (φ x) (φ y) (by exact_mod_cast hp.ne')).mp hshift
  -- Injection from filtered `A ×ˢ A` into filtered `B ×ˢ B`
  let ψ : (Fin s → ℤ) × (Fin s → ℤ) → (Fin s → ℤ) × (Fin s → ℤ) := fun xy => (φ xy.1, φ xy.2)
  have hψ_inj : Set.InjOn ψ (((A ×ˢ A).filter (fun xy => powerSums k xy.1 = powerSums k xy.2)) : Set _) := by
    intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h1 h2
    have e1 : φ x₁ = φ x₂ := congr_arg Prod.fst heq
    have e2 : φ y₁ = φ y₂ := congr_arg Prod.snd heq
    exact Prod.ext (hinj h1.1.1 h2.1.1 e1) (hinj h1.1.2 h2.1.2 e2)
  have hψ_maps : ((A ×ˢ A).filter (fun xy => powerSums k xy.1 = powerSums k xy.2)).image ψ ⊆
      (B ×ˢ B).filter (fun xy => powerSums k xy.1 = powerSums k xy.2) := by
    intro uv huv
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp huv
    obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp hxy
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hmem
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmaps x hx, hmaps y hy⟩, hps x hx y hy heq⟩
  unfold vmvtJ countSol
  calc ((A ×ˢ A).filter (fun xy => powerSums k xy.1 = powerSums k xy.2)).card
      = (((A ×ˢ A).filter (fun xy => powerSums k xy.1 = powerSums k xy.2)).image ψ).card :=
        (Finset.card_image_of_injOn hψ_inj).symm
    _ ≤ ((B ×ˢ B).filter (fun xy => powerSums k xy.1 = powerSums k xy.2)).card :=
        Finset.card_le_card hψ_maps

/-- Factoring the Fourier sum of a product set `Fintype.piFinset (fun _ => U)`. -/
private lemma fourier_sum_piFinset (s k M : ℕ) (U : Finset ℤ) (t : Fin k → Fin M) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin s => U),
      ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j) =
    (∑ u ∈ U, ∏ j : Fin k, eMod M ((t j : ℤ) * u ^ ((j : ℕ) + 1))) ^ s := by
  have hprod : ∀ x : Fin s → ℤ,
      ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j) =
      ∏ i : Fin s, ∏ j : Fin k, eMod M ((t j : ℤ) * (x i) ^ ((j : ℕ) + 1)) := by
    intro x
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [powerSums, Finset.mul_sum]
    have hsum : ∀ (S : Finset (Fin s)) (g : Fin s → ℤ),
        eMod M (∑ i ∈ S, g i) = ∏ i ∈ S, eMod M (g i) := by
      intro S g
      induction S using Finset.induction_on with
      | empty => simp [eMod_zero]
      | insert a s' ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, eMod_add, ih]
    exact hsum Finset.univ _
  simp_rw [hprod]
  have hpi : ∑ x ∈ Fintype.piFinset (fun _ : Fin s => U),
      ∏ i : Fin s, ∏ j : Fin k, eMod M ((t j : ℤ) * (x i) ^ ((j : ℕ) + 1)) =
      ∏ _i : Fin s, ∑ u ∈ U, ∏ j : Fin k, eMod M ((t j : ℤ) * u ^ ((j : ℕ) + 1)) :=
    (Finset.prod_univ_sum (t := fun _ : Fin s => U)
      (f := fun _ u => ∏ j : Fin k, eMod M ((t j : ℤ) * u ^ ((j : ℕ) + 1)))).symm
  rw [hpi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Bound on bad tuples (at most `k - 1` distinct residue classes mod `p`). -/
lemma countSol_bad_le (s k P p : ℕ) (hs : 1 ≤ s) (hk : 2 ≤ k) (hkp : k < p) :
    (countSol k ((boxTuples s P).filter (fun x =>
      (Finset.univ.image (fun i : Fin s => x i % (p : ℤ))).card < k)) : ℝ) ≤
    (p : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * s) * (vmvtJ s k (P / p + 1) : ℝ) := by
  classical
  have hp_pos : 0 < p := by omega
  set A_bad := (boxTuples s P).filter (fun x =>
    (Finset.univ.image (fun i : Fin s => x i % (p : ℤ))).card < k)
  set B := (Finset.Ico (0 : ℤ) (p : ℤ)).powersetCard (k - 1)
  let F : Finset ℤ → Finset (Fin s → ℤ) := fun S =>
    Fintype.piFinset (fun _ : Fin s => (Finset.Ico (0 : ℤ) (P : ℤ)).filter (fun u => u % (p : ℤ) ∈ S))
  have hcov : A_bad ⊆ B.biUnion F := by
    intro x hx
    obtain ⟨hxbox, hcard⟩ := Finset.mem_filter.mp hx
    set img := Finset.univ.image (fun i : Fin s => x i % (p : ℤ))
    have himg_sub : img ⊆ Finset.Ico (0 : ℤ) (p : ℤ) := by
      intro r hr
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (by exact_mod_cast hp_pos.ne'),
        Int.emod_lt_of_pos _ (by exact_mod_cast hp_pos)⟩
    have himg_le : img.card ≤ k - 1 := by omega
    have hIco_card : (Finset.Ico (0 : ℤ) (p : ℤ)).card = p := by simp
    have hsdiff_card : ((Finset.Ico (0 : ℤ) (p : ℤ)) \ img).card = p - img.card := by
      rw [Finset.card_sdiff_of_subset himg_sub, hIco_card]
    obtain ⟨T, hT_sub, hT_card⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.Ico (0 : ℤ) (p : ℤ)) \ img)
        (n := k - 1 - img.card) (by omega)
    set S := img ∪ T
    have hdisj_T : Disjoint img T :=
      Finset.disjoint_of_subset_right hT_sub Finset.disjoint_sdiff
    have hS_card : S.card = k - 1 := by
      rw [Finset.card_union_of_disjoint hdisj_T, hT_card]; omega
    have hS_sub_Ico : S ⊆ Finset.Ico (0 : ℤ) (p : ℤ) :=
      Finset.union_subset himg_sub (hT_sub.trans Finset.sdiff_subset)
    rw [Finset.mem_biUnion]
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨hS_sub_Ico, hS_card⟩, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_filter]
    exact ⟨(Fintype.mem_piFinset.mp hxbox) i,
      Finset.mem_union_left T (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)⟩
  -- For each `S ∈ B`, bound `countSol k (F S)` via Fourier + Hölder
  have hFS_le : ∀ S ∈ B, (countSol k (F S) : ℝ) ≤ (k : ℝ) ^ (2 * s) * (vmvtJ s k (P / p + 1) : ℝ) := by
    intro S hS
    obtain ⟨hS_sub, hS_card⟩ := Finset.mem_powersetCard.mp hS
    let M : ℕ := 1 + 2 * s * (P + 1) ^ k
    have hM : 0 < M := by positivity
    have hbound_box : ∀ x ∈ boxTuples s P, ∀ y ∈ boxTuples s P, ∀ j : Fin k,
        |powerSums k x j - powerSums k y j| < (M : ℤ) := by
      intro x hx y hy j
      have hle : ∀ z ∈ boxTuples s P, |powerSums k z j| ≤ (s : ℤ) * ((P + 1 : ℕ) : ℤ) ^ k := by
        intro z hz
        unfold boxTuples at hz
        rw [Fintype.mem_piFinset] at hz
        calc |∑ i : Fin s, (z i) ^ ((j : ℕ) + 1)|
            ≤ ∑ i : Fin s, |(z i) ^ ((j : ℕ) + 1)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin s, ((P + 1 : ℕ) : ℤ) ^ k := by
              refine Finset.sum_le_sum fun i _ => ?_
              obtain ⟨h0, hP⟩ := Finset.mem_Ico.mp (hz i)
              rw [abs_pow, abs_of_nonneg h0]
              have h1 : z i ≤ ((P + 1 : ℕ) : ℤ) := by omega
              have h2 : (z i) ^ ((j : ℕ) + 1) ≤ ((P + 1 : ℕ) : ℤ) ^ ((j : ℕ) + 1) :=
                pow_le_pow_left₀ h0 h1 _
              exact h2.trans (pow_le_pow_right₀ (by omega) (Nat.succ_le_of_lt j.2))
          _ = (s : ℤ) * ((P + 1 : ℕ) : ℤ) ^ k := by simp
      have h1 := hle x hx
      have h2 := hle y hy
      have htri := abs_sub (powerSums k x j) (powerSums k y j)
      have hMcast : (M : ℤ) = 1 + 2 * (s : ℤ) * ((P + 1 : ℕ) : ℤ) ^ k := by dsimp [M]
      linarith
    have hFS_sub_box : F S ⊆ boxTuples s P := by
      intro x hx
      rw [Fintype.mem_piFinset] at hx
      unfold boxTuples; rw [Fintype.mem_piFinset]
      intro i; exact (Finset.mem_filter.mp (hx i)).1
    have hF_eq := countSol_eq_fourier_avg k (F S) hM
      (fun x hx y hy j => hbound_box x (hFS_sub_box hx) y (hFS_sub_box hy) j)
    have hR_eq : ∀ a ∈ S,
        (countSol k (Fintype.piFinset (fun _ : Fin s => resSlice P p a)) : ℝ) =
        ((M : ℝ) ^ k)⁻¹ * ∑ t : Fin k → Fin M,
          ‖∑ u ∈ resSlice P p a, ∏ j : Fin k, eMod M ((t j : ℤ) * u ^ ((j : ℕ) + 1))‖ ^ (2 * s) := by
      intro a _
      have hsub : Fintype.piFinset (fun _ : Fin s => resSlice P p a) ⊆ boxTuples s P := by
        intro x hx; rw [Fintype.mem_piFinset] at hx
        unfold boxTuples; rw [Fintype.mem_piFinset]
        intro i; exact (Finset.mem_filter.mp (hx i)).1
      rw [countSol_eq_fourier_avg k _ hM (fun x hx y hy j => hbound_box x (hsub hx) y (hsub hy) j)]
      congr 1; refine Finset.sum_congr rfl fun t _ => ?_
      rw [fourier_sum_piFinset, norm_pow, ← pow_mul, mul_comm s 2]
    rw [hF_eq]
    have hsum_le : ∑ t : Fin k → Fin M,
        ‖∑ x ∈ F S, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j)‖ ^ 2 ≤
        ((k - 1 : ℕ) : ℝ) ^ (2 * s - 1) * ∑ a ∈ S, ∑ t : Fin k → Fin M,
          ‖∑ u ∈ resSlice P p a, ∏ j : Fin k, eMod M ((t j : ℤ) * u ^ ((j : ℕ) + 1))‖ ^ (2 * s) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [fourier_sum_piFinset, norm_pow, ← pow_mul, mul_comm s 2]
      have hU_eq : (Finset.Ico (0 : ℤ) (P : ℤ)).filter (fun u => u % (p : ℤ) ∈ S) =
          S.biUnion (fun a => resSlice P p a) := by
        ext u; simp [resSlice]; tauto
      have hU_disj : Set.PairwiseDisjoint (S : Set ℤ) (fun a => resSlice P p a) := by
        intro a₁ _ a₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro u h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hU_eq, Finset.sum_biUnion hU_disj]
      have hpm := norm_sum_pow_le S
        (fun a => ∑ u ∈ resSlice P p a, ∏ j : Fin k, eMod M ((t j : ℤ) * u ^ ((j : ℕ) + 1)))
        (n := 2 * s) (by omega)
      rwa [hS_card] at hpm
    have hMk_pos : (0 : ℝ) ≤ ((M : ℝ) ^ k)⁻¹ := by positivity
    calc ((M : ℝ) ^ k)⁻¹ * ∑ t : Fin k → Fin M,
          ‖∑ x ∈ F S, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j)‖ ^ 2
        ≤ ((M : ℝ) ^ k)⁻¹ * (((k - 1 : ℕ) : ℝ) ^ (2 * s - 1) * ∑ a ∈ S, ∑ t : Fin k → Fin M,
            ‖∑ u ∈ resSlice P p a, ∏ j : Fin k, eMod M ((t j : ℤ) * u ^ ((j : ℕ) + 1))‖ ^ (2 * s)) :=
          mul_le_mul_of_nonneg_left hsum_le hMk_pos
      _ = ((k - 1 : ℕ) : ℝ) ^ (2 * s - 1) * ∑ a ∈ S,
            (countSol k (Fintype.piFinset (fun _ : Fin s => resSlice P p a)) : ℝ) := by
          have h1 : ∑ a ∈ S, (countSol k (Fintype.piFinset (fun _ : Fin s => resSlice P p a)) : ℝ) =
              ((M : ℝ) ^ k)⁻¹ * ∑ a ∈ S, ∑ t : Fin k → Fin M,
                ‖∑ u ∈ resSlice P p a, ∏ j : Fin k, eMod M ((t j : ℤ) * u ^ ((j : ℕ) + 1))‖ ^ (2 * s) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a ha => hR_eq a ha
          rw [h1]; ring
      _ ≤ ((k - 1 : ℕ) : ℝ) ^ (2 * s - 1) * ∑ _a ∈ S, (vmvtJ s k (P / p + 1) : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun a _ => by exact_mod_cast countSol_resSlice_le s k P p hp_pos a)
            (by positivity)
      _ = ((k - 1 : ℕ) : ℝ) ^ (2 * s) * (vmvtJ s k (P / p + 1) : ℝ) := by
          rw [Finset.sum_const, hS_card, nsmul_eq_mul, ← mul_assoc]
          congr 1
          rw [← pow_succ, show 2 * s - 1 + 1 = 2 * s by omega]
      _ ≤ (k : ℝ) ^ (2 * s) * (vmvtJ s k (P / p + 1) : ℝ) := by
          gcongr
          exact_mod_cast Nat.sub_le k 1
  have hB_card : (B.card : ℝ) ≤ (p : ℝ) ^ (k - 1) := by
    have h1 : B.card = Nat.choose p (k - 1) := by simp [B]
    rw [h1]
    have h2 : (Nat.choose p (k - 1) : ℝ) ≤ (p : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ) :=
      Nat.choose_le_pow_div (k - 1) p
    have hfac : (1 : ℝ) ≤ ((k - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k - 1)
    exact h2.trans (div_le_self (by positivity) hfac)
  calc (countSol k A_bad : ℝ)
      ≤ (B.card : ℝ) * ∑ S ∈ B, (countSol k (F S) : ℝ) := countSol_biUnion_le k A_bad B F hcov
    _ ≤ (B.card : ℝ) * ∑ _S ∈ B, ((k : ℝ) ^ (2 * s) * (vmvtJ s k (P / p + 1) : ℝ)) := by
        gcongr with S hS; exact hFS_le S hS
    _ = (B.card : ℝ) ^ 2 * ((k : ℝ) ^ (2 * s) * (vmvtJ s k (P / p + 1) : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ((p : ℝ) ^ (k - 1)) ^ 2 * ((k : ℝ) ^ (2 * s) * (vmvtJ s k (P / p + 1) : ℝ)) := by
        gcongr
    _ = (p : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * s) * (vmvtJ s k (P / p + 1) : ℝ) := by
        rw [← pow_mul, mul_comm (k - 1) 2, mul_assoc]

/-- Concatenation of `Fin k → ℤ` and `Fin r → ℤ` into `Fin (k + r) → ℤ`. -/
def concatFin {k r : ℕ} (u : Fin k → ℤ) (v : Fin r → ℤ) : Fin (k + r) → ℤ :=
  Fin.append u v

private lemma powerSums_concat {k r : ℕ} (u : Fin k → ℤ) (v : Fin r → ℤ) (j : Fin k) :
    powerSums k (concatFin u v) j = powerSums k u j + powerSums k v j := by
  simp only [powerSums, concatFin, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- Bound on `countSol` of good tuples where the first `k` coordinates are distinct mod `p`
and the remaining `r` coordinates lie in a single residue class `a mod p`. -/
private lemma countSol_good_slice_le {k r P p : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) (hkp : k < p) (hP : P ≤ p ^ k) (a : ℤ) (_ha0 : 0 ≤ a) (_hap : a < (p : ℤ)) :
    let GoodK := (boxTuples k P).filter (fun x => Function.Injective (fun i : Fin k => x i % (p : ℤ)))
    let SliceR := Fintype.piFinset (fun _ : Fin r => resSlice P p a)
    countSol k ((GoodK ×ˢ SliceR).image (fun uv => concatFin uv.1 uv.2)) ≤
      P ^ k * Nat.factorial k * p ^ (k * (k - 1) / 2) * vmvtJ r k (P / p + 1) := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hpk_pos : (0 : ℤ) < (p : ℤ) ^ k := pow_pos (by exact_mod_cast hp_pos) k
  set GoodK := (boxTuples k P).filter (fun x => Function.Injective (fun i : Fin k => x i % (p : ℤ)))
  set SliceR := Fintype.piFinset (fun _ : Fin r => resSlice P p a)
  set A := (GoodK ×ˢ SliceR).image (fun uv => concatFin uv.1 uv.2)
  -- Injection from `A ×ˢ A` solutions into `(y₁, x₁, z', w')`
  let splitL : (Fin (k + r) → ℤ) → (Fin k → ℤ) := fun x i => x (Fin.castAdd r i)
  let splitR : (Fin (k + r) → ℤ) → (Fin r → ℤ) := fun x i => x (Fin.natAdd k i)
  have hconcat_inj : ∀ u₁ u₂ : Fin k → ℤ, ∀ v₁ v₂ : Fin r → ℤ,
      concatFin u₁ v₁ = concatFin u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ u₂ v₁ v₂ h
    constructor
    · funext i; have := congr_fun h (Fin.castAdd r i); simpa [concatFin] using this
    · funext i; have := congr_fun h (Fin.natAdd k i); simpa [concatFin] using this
  -- Count solutions by fibering over `y₁ = splitL y ∈ GoodK` and `x₁ = splitL x ∈ GoodK`
  set Sols := (A ×ˢ A).filter (fun xy => powerSums k xy.1 = powerSums k xy.2)
  have hmaps_y : ∀ xy ∈ Sols, splitL xy.2 ∈ GoodK := by
    intro ⟨x, y⟩ hxy
    have hy : y ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp hxy).1).2
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hy
    have hu : u ∈ GoodK := (Finset.mem_product.mp huv).1
    have heq : splitL (concatFin u v) = u := by funext i; simp [splitL, concatFin]
    rwa [heq]
  have hmaps_x : ∀ xy ∈ Sols, splitL xy.1 ∈ GoodK := by
    intro ⟨x, y⟩ hxy
    have hx : x ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp hxy).1).1
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hx
    have hu : u ∈ GoodK := (Finset.mem_product.mp huv).1
    have heq : splitL (concatFin u v) = u := by funext i; simp [splitL, concatFin]
    rwa [heq]
  -- For fixed `(x₁, y₁)`, the `(z, w)` fiber has card `≤ vmvtJ r k (P / p + 1)`
  have hzw_fiber_le : ∀ x₁ ∈ GoodK, ∀ y₁ ∈ GoodK,
      (Sols.filter (fun xy => splitL xy.1 = x₁ ∧ splitL xy.2 = y₁)).card ≤ vmvtJ r k (P / p + 1) := by
    intro x₁ _ y₁ _
    set Fxy := Sols.filter (fun xy => splitL xy.1 = x₁ ∧ splitL xy.2 = y₁)
    let φ : (Fin r → ℤ) → (Fin r → ℤ) := fun z i => (z i - a) / (p : ℤ)
    let ψ : (Fin (k + r) → ℤ) × (Fin (k + r) → ℤ) → (Fin r → ℤ) × (Fin r → ℤ) :=
      fun xy => (φ (splitR xy.1), φ (splitR xy.2))
    have hψ_inj : Set.InjOn ψ (Fxy : Set _) := by
      intro ⟨x, y⟩ hx ⟨x', y'⟩ hy hEq
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      have hxA : x ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp hx.1).1).1
      have hyA : y ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp hx.1).1).2
      have hx'A : x' ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp hy.1).1).1
      have hy'A : y' ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp hy.1).1).2
      have hslice : ∀ w ∈ A, splitR w ∈ SliceR := by
        intro w hw
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hw
        have hv : v ∈ SliceR := (Finset.mem_product.mp huv).2
        have heq : splitR (concatFin u v) = v := by funext i; simp [splitR, concatFin]
        rwa [heq]
      have hφ_inj : ∀ u ∈ SliceR, ∀ v ∈ SliceR, φ u = φ v → u = v := by
        intro u hu v hv huv
        rw [Fintype.mem_piFinset] at hu hv
        funext i
        have hum : u i % (p : ℤ) = a := (Finset.mem_filter.mp (hu i)).2
        have hvm : v i % (p : ℤ) = a := (Finset.mem_filter.mp (hv i)).2
        have h1 := Int.emod_add_mul_ediv (u i) (p : ℤ)
        have h2 := Int.emod_add_mul_ediv (v i) (p : ℤ)
        have hq : (u i - a) / (p : ℤ) = (v i - a) / (p : ℤ) := congr_fun huv i
        have hqu : u i - a = (p : ℤ) * (u i / (p : ℤ)) := by linarith
        have hqv : v i - a = (p : ℤ) * (v i / (p : ℤ)) := by linarith
        rw [hqu, hqv, Int.mul_ediv_cancel_left _ (by exact_mod_cast hp_pos.ne'),
          Int.mul_ediv_cancel_left _ (by exact_mod_cast hp_pos.ne')] at hq
        rw [hq] at hqu; linarith
      have hR1 : splitR x = splitR x' :=
        hφ_inj _ (hslice x hxA) _ (hslice x' hx'A) (congr_arg Prod.fst hEq)
      have hR2 : splitR y = splitR y' :=
        hφ_inj _ (hslice y hyA) _ (hslice y' hy'A) (congr_arg Prod.snd hEq)
      have hL1 : splitL x = splitL x' := hx.2.1.trans hy.2.1.symm
      have hL2 : splitL y = splitL y' := hx.2.2.trans hy.2.2.symm
      have hrec : ∀ w₁ w₂ : Fin (k + r) → ℤ, splitL w₁ = splitL w₂ → splitR w₁ = splitR w₂ → w₁ = w₂ := by
        intro w₁ w₂ hL hR
        funext i
        by_cases hi : (i : ℕ) < k
        · have := congr_fun hL ⟨i.1, hi⟩
          simpa [splitL] using this
        · have := congr_fun hR ⟨i.1 - k, by omega⟩
          have heq : Fin.natAdd k ⟨i.1 - k, by omega⟩ = i := by apply Fin.ext; simp; omega
          simpa [splitR, heq] using this
      exact Prod.ext (hrec x x' hL1 hR1) (hrec y y' hL2 hR2)
    -- Every `xy ∈ Fxy` maps to a shifted-difference solution in `boxTuples r (P / p + 1)`
    let lam : Fin k → ℤ := fun j =>
      (powerSums k (fun i => y₁ i - a) j - powerSums k (fun i => x₁ i - a) j) / (p : ℤ) ^ ((j : ℕ) + 1)
    have hψ_maps : Fxy.image ψ ⊆
        ((boxTuples r (P / p + 1) ×ˢ boxTuples r (P / p + 1)).filter
          (fun zw => ∀ j : Fin k, powerSums k zw.1 j - powerSums k zw.2 j = lam j)) := by
      intro zw hzw
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hzw
      obtain ⟨hxyS, hxL, hyL⟩ := Finset.mem_filter.mp hxy
      obtain ⟨hxyP, hps⟩ := Finset.mem_filter.mp hxyS
      obtain ⟨hxA, hyA⟩ := Finset.mem_product.mp hxyP
      have hslice_mem : ∀ w ∈ A, φ (splitR w) ∈ boxTuples r (P / p + 1) := by
        intro w hw
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hw
        have hv : v ∈ SliceR := (Finset.mem_product.mp huv).2
        have hsr : splitR (concatFin u v) = v := by funext i; simp [splitR, concatFin]
        rw [hsr]
        rw [Fintype.mem_piFinset] at hv
        unfold boxTuples; rw [Fintype.mem_piFinset]
        intro i
        have hvi := Finset.mem_filter.mp (hv i)
        obtain ⟨h0, hP'⟩ := Finset.mem_Ico.mp hvi.1
        have hmod : v i % (p : ℤ) = a := hvi.2
        have h1 := Int.emod_add_mul_ediv (v i) (p : ℤ)
        have h2 : v i - a = (p : ℤ) * (v i / (p : ℤ)) := by linarith
        dsimp [φ]; rw [h2, Int.mul_ediv_cancel_left _ (by exact_mod_cast hp_pos.ne')]
        rw [Finset.mem_Ico]
        refine ⟨Int.ediv_nonneg h0 (by positivity), ?_⟩
        have hP_le : P < p * (P / p + 1) := by
          have := Nat.div_add_mod P p; have := Nat.mod_lt P hp_pos; nlinarith
        have hPz : (P : ℤ) < (p : ℤ) * ((P / p + 1 : ℕ) : ℤ) := by exact_mod_cast hP_le
        exact Int.ediv_lt_of_lt_mul (by positivity) (by rw [mul_comm]; linarith)
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hslice_mem x hxA, hslice_mem y hyA⟩, ?_⟩
      -- Shift `x` and `y` by `-a`
      have hshift := (powerSums_shift_eq_iff k x y (-a)).mpr hps
      have hdecomp : ∀ w ∈ A, ∀ j : Fin k,
          powerSums k (fun i => w i + (-a)) j =
            powerSums k (fun i => splitL w i - a) j +
            (p : ℤ) ^ ((j : ℕ) + 1) * powerSums k (φ (splitR w)) j := by
        intro w hw j
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hw
        have hv : v ∈ SliceR := (Finset.mem_product.mp huv).2
        have hsl : splitL (concatFin u v) = u := by funext i; simp [splitL, concatFin]
        have hsr : splitR (concatFin u v) = v := by funext i; simp [splitR, concatFin]
        rw [hsl, hsr]
        have hfun : (fun i => concatFin u v i + (-a)) =
            concatFin (fun i => u i - a) (fun i => (p : ℤ) * φ v i) := by
          funext i
          rw [Fintype.mem_piFinset] at hv
          by_cases hi : (i : ℕ) < k
          · have h1 : i = Fin.castAdd r ⟨i.1, hi⟩ := Fin.ext rfl
            rw [h1]; simp only [concatFin, Fin.append_left]; ring
          · have h1 : i = Fin.natAdd k ⟨i.1 - k, by omega⟩ := by apply Fin.ext; simp; omega
            rw [h1]; simp only [concatFin, Fin.append_right]
            set i' : Fin r := ⟨i.1 - k, by omega⟩
            have hmod : v i' % (p : ℤ) = a := (Finset.mem_filter.mp (hv i')).2
            have hdm := Int.emod_add_mul_ediv (v i') (p : ℤ)
            have h2 : v i' - a = (p : ℤ) * (v i' / (p : ℤ)) := by linarith
            dsimp [φ]; rw [h2, Int.mul_ediv_cancel_left _ (by exact_mod_cast hp_pos.ne')]
            linarith
        rw [hfun, powerSums_concat]
        congr 1
        simp only [powerSums, mul_pow, ← Finset.mul_sum]
      intro j
      have hj := congr_fun hshift j
      rw [hdecomp x hxA j, hdecomp y hyA j, hxL, hyL] at hj
      have hmul : (p : ℤ) ^ ((j : ℕ) + 1) *
          (powerSums k (φ (splitR x)) j - powerSums k (φ (splitR y)) j) =
          powerSums k (fun i => y₁ i - a) j - powerSums k (fun i => x₁ i - a) j := by linarith
      dsimp [lam]
      rw [← hmul, Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by exact_mod_cast hp_pos.ne'))]
    calc Fxy.card
        = (Fxy.image ψ).card := (Finset.card_image_of_injOn hψ_inj).symm
      _ ≤ ((boxTuples r (P / p + 1) ×ˢ boxTuples r (P / p + 1)).filter
            (fun zw => ∀ j : Fin k, powerSums k zw.1 j - powerSums k zw.2 j = lam j)).card :=
          Finset.card_le_card hψ_maps
      _ ≤ vmvtJ r k (P / p + 1) := countSol_shifted_le k (boxTuples r (P / p + 1)) lam
  -- For fixed `y₁ ∈ GoodK`, how many `x₁ ∈ GoodK` have a nonempty fiber in `Sols`?
  have hx_count_le : ∀ y₁ ∈ GoodK,
      (GoodK.filter (fun x₁ => ∃ xy ∈ Sols, splitL xy.1 = x₁ ∧ splitL xy.2 = y₁)).card
        ≤ Nat.factorial k * p ^ (k * (k - 1) / 2) := by
    intro y₁ _
    set GoodX := GoodK.filter (fun x₁ => ∃ xy ∈ Sols, splitL xy.1 = x₁ ∧ splitL xy.2 = y₁)
    let lam : Fin k → ℤ := fun j => powerSums k (fun i => y₁ i - a) j
    let red : (Fin k → ℤ) → (Fin k → Fin (p ^ k)) := fun x₁ i =>
      ⟨((x₁ i - a) % (p : ℤ) ^ k).toNat, by
        have hlt := Int.emod_lt_of_pos (x₁ i - a) hpk_pos
        have hnn := Int.emod_nonneg (x₁ i - a) hpk_pos.ne'
        exact (Int.toNat_lt hnn).mpr (by exact_mod_cast hlt)⟩
    have hred_inj : Set.InjOn red (GoodX : Set _) := by
      intro x₁ hx₁ x₂ hx₂ hEq
      rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
      have hx₁b := (Finset.mem_filter.mp hx₁.1).1
      have hx₂b := (Finset.mem_filter.mp hx₂.1).1
      unfold boxTuples at hx₁b hx₂b
      rw [Fintype.mem_piFinset] at hx₁b hx₂b
      funext i
      obtain ⟨h10, h1P⟩ := Finset.mem_Ico.mp (hx₁b i)
      obtain ⟨h20, h2P⟩ := Finset.mem_Ico.mp (hx₂b i)
      have hm := congr_arg Fin.val (congr_fun hEq i)
      dsimp [red] at hm
      have hnn1 := Int.emod_nonneg (x₁ i - a) hpk_pos.ne'
      have hnn2 := Int.emod_nonneg (x₂ i - a) hpk_pos.ne'
      have hmod_eq : (x₁ i - a) % (p : ℤ) ^ k = (x₂ i - a) % (p : ℤ) ^ k := by omega
      have hdvd : (p : ℤ) ^ k ∣ (x₁ i - a) - (x₂ i - a) := by
        have h := Int.modEq_iff_dvd.mp (show (x₁ i - a) ≡ (x₂ i - a) [ZMOD (p : ℤ) ^ k] from hmod_eq)
        simpa [neg_sub] using dvd_neg.mpr h
      -- Wait: `|(x₁ i - a) - (x₂ i - a)| = |x₁ i - x₂ i| < P ≤ p^k`, so `x₁ i = x₂ i`!
      have hsub : (x₁ i - a) - (x₂ i - a) = x₁ i - x₂ i := by ring
      rw [hsub] at hdvd
      rcases hdvd with ⟨q, hq⟩
      have hPpk : (P : ℤ) ≤ (p : ℤ) ^ k := by exact_mod_cast hP
      have hq0 : q = 0 := by
        by_contra hqne
        have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hqne
        have h2 : (p : ℤ) ^ k ≤ |(p : ℤ) ^ k * q| := by
          rw [abs_mul, abs_of_pos hpk_pos]; nlinarith
        rw [← hq] at h2
        have h3 : |x₁ i - x₂ i| < (P : ℤ) := by rw [abs_lt]; omega
        omega
      rw [hq0, mul_zero] at hq; omega
    have hred_maps : GoodX.image red ⊆
        (Finset.univ : Finset (Fin k → Fin (p ^ k))).filter (fun x =>
          Function.Injective (fun i => ((x i : ℕ) : ZMod p)) ∧
          ∀ j : Fin k, (p : ℤ) ^ ((j : ℕ) + 1) ∣
            (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ ((j : ℕ) + 1)) - lam j) := by
      intro x hx
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hx₁G, ⟨⟨x', y'⟩, hxyS, hxL, hyL⟩⟩ := Finset.mem_filter.mp hx₁
      have hx₁_inj : Function.Injective (fun i : Fin k => x₁ i % (p : ℤ)) :=
        (Finset.mem_filter.mp hx₁G).2
      have hval_mod : ∀ i : Fin k, (((red x₁ i : ℕ) : ℤ)) = (x₁ i - a) % (p : ℤ) ^ k := by
        intro i; dsimp [red]
        exact Int.toNat_of_nonneg (Int.emod_nonneg _ hpk_pos.ne')
      have hval_dvd : ∀ i : Fin k, (p : ℤ) ^ k ∣ (((red x₁ i : ℕ) : ℤ)) - (x₁ i - a) := by
        intro i; rw [hval_mod i]
        have h1 := Int.emod_add_mul_ediv (x₁ i - a) ((p : ℤ) ^ k)
        exact ⟨-((x₁ i - a) / (p : ℤ) ^ k), by linarith⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro i₁ i₂ hEq
        have h1 : (p : ℤ) ∣ (((red x₁ i₁ : ℕ) : ℤ)) - (((red x₁ i₂ : ℕ) : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
          simpa using hEq
        have hd1 : (p : ℤ) ∣ (((red x₁ i₁ : ℕ) : ℤ)) - (x₁ i₁ - a) :=
          dvd_trans (dvd_pow_self (p : ℤ) (by omega)) (hval_dvd i₁)
        have hd2 : (p : ℤ) ∣ (((red x₁ i₂ : ℕ) : ℤ)) - (x₁ i₂ - a) :=
          dvd_trans (dvd_pow_self (p : ℤ) (by omega)) (hval_dvd i₂)
        have hd12 : (p : ℤ) ∣ x₁ i₁ - x₁ i₂ := by
          have h := dvd_add (dvd_sub h1 hd1) hd2
          have heq : (((red x₁ i₁ : ℕ) : ℤ) - ((red x₁ i₂ : ℕ) : ℤ)) -
              (((red x₁ i₁ : ℕ) : ℤ) - (x₁ i₁ - a)) +
              (((red x₁ i₂ : ℕ) : ℤ) - (x₁ i₂ - a)) = x₁ i₁ - x₁ i₂ := by ring
          rwa [heq] at h
        have hmod : x₁ i₁ % (p : ℤ) = x₁ i₂ % (p : ℤ) :=
          Int.ModEq.eq (Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr hd12))
        exact hx₁_inj hmod
      · intro j
        obtain ⟨hxyP, hps⟩ := Finset.mem_filter.mp hxyS
        obtain ⟨hx'A, hy'A⟩ := Finset.mem_product.mp hxyP
        have hshift := congr_fun ((powerSums_shift_eq_iff k x' y' (-a)).mpr hps) j
        -- From `x', y' ∈ A`, the right `r` coordinates are `≡ a (mod p)`, so their shifted `j+1` power sums are `0 mod p^(j+1)`
        have hdiv_r : ∀ w ∈ A, (p : ℤ) ^ ((j : ℕ) + 1) ∣
            powerSums k (fun i => w i + (-a)) j - powerSums k (fun i => splitL w i - a) j := by
          intro w hw
          obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hw
          have hv : v ∈ SliceR := (Finset.mem_product.mp huv).2
          have hsl : splitL (concatFin u v) = u := by funext i; simp [splitL, concatFin]
          rw [hsl]
          have hfun : (fun i => concatFin u v i + (-a)) =
              concatFin (fun i => u i - a) (fun i => v i - a) := by
            funext i
            by_cases hi : (i : ℕ) < k
            · have h1 : i = Fin.castAdd r ⟨i.1, hi⟩ := Fin.ext rfl
              rw [h1]; simp only [concatFin, Fin.append_left]; ring
            · have h1 : i = Fin.natAdd k ⟨i.1 - k, by omega⟩ := by apply Fin.ext; simp; omega
              rw [h1]; simp only [concatFin, Fin.append_right]; ring
          rw [hfun, powerSums_concat, add_sub_cancel_left]
          refine Finset.dvd_sum fun i _ => ?_
          rw [Fintype.mem_piFinset] at hv
          have hmod : v i % (p : ℤ) = a := (Finset.mem_filter.mp (hv i)).2
          have hdm := Int.emod_add_mul_ediv (v i) (p : ℤ)
          have hd : (p : ℤ) ∣ v i - a := ⟨v i / (p : ℤ), by linarith⟩
          exact pow_dvd_pow_of_dvd hd ((j : ℕ) + 1)
        have hdx' := hdiv_r x' hx'A
        have hdy' := hdiv_r y' hy'A
        rw [hxL] at hdx'; rw [hyL] at hdy'
        have hxy_dvd : (p : ℤ) ^ ((j : ℕ) + 1) ∣
            powerSums k (fun i => x₁ i - a) j - lam j := by
          have h := dvd_sub hdy' hdx'
          rw [hshift] at h
          have heq : powerSums k (fun i => y' i + (-a)) j - powerSums k (fun i => y₁ i - a) j -
              (powerSums k (fun i => y' i + (-a)) j - powerSums k (fun i => x₁ i - a) j) =
              powerSums k (fun i => x₁ i - a) j - lam j := by dsimp [lam]; ring
          rwa [heq] at h
        have hred_dvd : (p : ℤ) ^ ((j : ℕ) + 1) ∣
            (∑ i : Fin k, ((red x₁ i : ℕ) : ℤ) ^ ((j : ℕ) + 1)) -
            powerSums k (fun i => x₁ i - a) j := by
          simp only [powerSums, ← Finset.sum_sub_distrib]
          refine Finset.dvd_sum fun i _ => ?_
          have hd1 : (p : ℤ) ^ ((j : ℕ) + 1) ∣ ((red x₁ i : ℕ) : ℤ) - (x₁ i - a) :=
            dvd_trans (pow_dvd_pow (p : ℤ) (Nat.succ_le_of_lt j.2)) (hval_dvd i)
          exact dvd_trans hd1 (sub_dvd_pow_sub_pow _ _ _)
        have htot := dvd_add hred_dvd hxy_dvd
        simpa [sub_add_sub_cancel] using htot
    calc GoodX.card
        = (GoodX.image red).card := (Finset.card_image_of_injOn hred_inj).symm
      _ ≤ _ := Finset.card_le_card hred_maps
      _ ≤ Nat.factorial k * p ^ (k * (k - 1) / 2) := linnik_congruence_card_le hk hkp lam
  -- Combine fiber bounds: `Sols.card = ∑ y₁ ∈ GoodK, ∑ x₁ ∈ GoodX y₁, (fiber x₁ y₁).card`
  have hGoodK_card : GoodK.card ≤ P ^ k := by
    calc GoodK.card
        ≤ (boxTuples k P).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = P ^ k := by simp [boxTuples, Fintype.card_piFinset]
  change Sols.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise hmaps_y]
  calc ∑ y₁ ∈ GoodK, (Sols.filter (fun xy => splitL xy.2 = y₁)).card
      ≤ ∑ y₁ ∈ GoodK, (Nat.factorial k * p ^ (k * (k - 1) / 2) * vmvtJ r k (P / p + 1)) := by
        refine Finset.sum_le_sum fun y₁ hy₁ => ?_
        set Sy := Sols.filter (fun xy => splitL xy.2 = y₁)
        set GoodX := GoodK.filter (fun x₁ => ∃ xy ∈ Sols, splitL xy.1 = x₁ ∧ splitL xy.2 = y₁)
        have hmaps_xy : ∀ xy ∈ Sy, splitL xy.1 ∈ GoodX := by
          intro xy hxy
          obtain ⟨hxyS, hy1⟩ := Finset.mem_filter.mp hxy
          exact Finset.mem_filter.mpr ⟨hmaps_x xy hxyS, ⟨xy, hxyS, rfl, hy1⟩⟩
        rw [Finset.card_eq_sum_card_fiberwise hmaps_xy]
        calc ∑ x₁ ∈ GoodX, (Sy.filter (fun xy => splitL xy.1 = x₁)).card
            ≤ ∑ _x₁ ∈ GoodX, vmvtJ r k (P / p + 1) := by
              refine Finset.sum_le_sum fun x₁ hx₁ => ?_
              have hsub : Sy.filter (fun xy => splitL xy.1 = x₁) ⊆
                  Sols.filter (fun xy => splitL xy.1 = x₁ ∧ splitL xy.2 = y₁) := by
                intro xy hxy
                obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hxy
                obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
                exact Finset.mem_filter.mpr ⟨h3, h2, h4⟩
              exact (Finset.card_le_card hsub).trans
                (hzw_fiber_le x₁ (Finset.mem_filter.mp hx₁).1 y₁ hy₁)
          _ = GoodX.card * vmvtJ r k (P / p + 1) := by simp
          _ ≤ (Nat.factorial k * p ^ (k * (k - 1) / 2)) * vmvtJ r k (P / p + 1) :=
              Nat.mul_le_mul_right _ (hx_count_le y₁ hy₁)
    _ = GoodK.card * (Nat.factorial k * p ^ (k * (k - 1) / 2) * vmvtJ r k (P / p + 1)) := by simp
    _ ≤ P ^ k * (Nat.factorial k * p ^ (k * (k - 1) / 2) * vmvtJ r k (P / p + 1)) :=
        Nat.mul_le_mul_right _ hGoodK_card
    _ = P ^ k * Nat.factorial k * p ^ (k * (k - 1) / 2) * vmvtJ r k (P / p + 1) := by ring

/-- Bound on good tuples (at least `k` distinct residue classes mod `p`). -/
lemma countSol_good_le {s k P p : ℕ} [Fact p.Prime]
    (hk : 2 ≤ k) (hkp : k < p) (hks : k + 1 ≤ s) (hP : P ≤ p ^ k) :
    (countSol k ((boxTuples s P).filter (fun x =>
      k ≤ (Finset.univ.image (fun i : Fin s => x i % (p : ℤ))).card)) : ℝ) ≤
    (Nat.choose s k : ℝ) ^ 2 * (Nat.factorial k : ℝ) *
      (p : ℝ) ^ (2 * (s - k) + k * (k - 1) / 2) * (P : ℝ) ^ k *
      (vmvtJ (s - k) k (P / p + 1) : ℝ) := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  set r : ℕ := s - k
  have hkr : k + r = s := by omega
  have hr_pos : 1 ≤ r := by omega
  set A_good := (boxTuples s P).filter (fun x =>
    k ≤ (Finset.univ.image (fun i : Fin s => x i % (p : ℤ))).card)
  set B := (Finset.univ : Finset (Fin s)).powersetCard k
  let F : Finset (Fin s) → Finset (Fin s → ℤ) := fun I =>
    (boxTuples s P).filter (fun x => Set.InjOn (fun i => x i % (p : ℤ)) (I : Set (Fin s)))
  have hcov : A_good ⊆ B.biUnion F := by
    intro x hx
    obtain ⟨hxbox, hcard⟩ := Finset.mem_filter.mp hx
    obtain ⟨R, hR_sub, hR_card⟩ :=
      Finset.exists_subset_card_eq (s := Finset.univ.image (fun i : Fin s => x i % (p : ℤ))) hcard
    have hpre : ∀ y ∈ R, ∃ i : Fin s, x i % (p : ℤ) = y := fun y hy =>
      let ⟨i, _, hi⟩ := Finset.mem_image.mp (hR_sub hy); ⟨i, hi⟩
    let pick : ℤ → Fin s := fun y => if hy : y ∈ R then Classical.choose (hpre y hy) else ⟨0, by omega⟩
    let I : Finset (Fin s) := R.image pick
    have hpick_inj : Set.InjOn pick (R : Set ℤ) := by
      intro y₁ hy₁ y₂ hy₂ hEq
      have hy₁' : y₁ ∈ R := Finset.mem_coe.mp hy₁
      have hy₂' : y₂ ∈ R := Finset.mem_coe.mp hy₂
      have h1 : x (pick y₁) % (p : ℤ) = y₁ := by
        simp only [pick, dif_pos hy₁']; exact Classical.choose_spec (hpre y₁ hy₁')
      have h2 : x (pick y₂) % (p : ℤ) = y₂ := by
        simp only [pick, dif_pos hy₂']; exact Classical.choose_spec (hpre y₂ hy₂')
      rw [← h1, ← h2, hEq]
    have hI_card : I.card = k := by
      rw [Finset.card_image_of_injOn hpick_inj, hR_card]
    rw [Finset.mem_biUnion]
    refine ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI_card⟩,
      Finset.mem_filter.mpr ⟨hxbox, ?_⟩⟩
    intro i₁ hi₁ i₂ hi₂ hEq
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hi₁)
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hi₂)
    have h1 : x (pick y₁) % (p : ℤ) = y₁ := by
      simp only [pick, dif_pos hy₁]; exact Classical.choose_spec (hpre y₁ hy₁)
    have h2 : x (pick y₂) % (p : ℤ) = y₂ := by
      simp only [pick, dif_pos hy₂]; exact Classical.choose_spec (hpre y₂ hy₂)
    have hy : y₁ = y₂ := by rw [← h1, ← h2]; exact hEq
    exact congr_arg pick hy
  -- Standard first-`k` subset `I₀` of `Fin (k + r)` and equivalence `Fin (k + r) ≃ Fin s`
  set GoodK := (boxTuples k P).filter (fun x => Function.Injective (fun i : Fin k => x i % (p : ℤ)))
  set A₀ := (GoodK ×ˢ boxTuples r P).image (fun uv => concatFin uv.1 uv.2)
  -- Every `F I` (`I ∈ B`) has `countSol k (F I) = countSol k A₀` via a bijection `Fin (k + r) ≃ Fin s`
  have hFI_eq : ∀ I ∈ B, countSol k (F I) = countSol k A₀ := by
    intro I hI
    have hI_card : I.card = k := (Finset.mem_powersetCard.mp hI).2
    have hIc_card : (Finset.univ \ I).card = r := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin, hI_card]
    obtain ⟨eI⟩ := Fintype.truncEquivFinOfCardEq (α := {i : Fin s // i ∈ I})
      (by rw [Fintype.card_coe, hI_card])
    obtain ⟨eIc⟩ := Fintype.truncEquivFinOfCardEq (α := {i : Fin s // i ∈ Finset.univ \ I})
      (by rw [Fintype.card_coe, hIc_card])
    let σ : Fin (k + r) ≃ Fin s :=
      (finSumFinEquiv.symm.trans (Equiv.sumCongr eI.symm eIc.symm)).trans
        (Equiv.ofBijective
          (Sum.elim (fun x => (x : Fin s)) (fun x => (x : Fin s)))
          ⟨by
            rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) h
            · simp at h; subst h; rfl
            · simp at h; subst h; exact absurd ha (Finset.mem_sdiff.mp hb).2
            · simp at h; subst h; exact absurd hb (Finset.mem_sdiff.mp ha).2
            · simp at h; subst h; rfl,
           fun i => by
            by_cases hi : i ∈ I
            · exact ⟨Sum.inl ⟨i, hi⟩, rfl⟩
            · exact ⟨Sum.inr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩, rfl⟩⟩)
    let perm : (Fin s → ℤ) ≃ (Fin (k + r) → ℤ) := Equiv.arrowCongr σ.symm (Equiv.refl ℤ)
    have hperm_ps : ∀ x : Fin s → ℤ, powerSums k (perm x) = powerSums k x := by
      intro x; funext j
      simp only [powerSums, perm, Equiv.arrowCongr_apply]
      exact Equiv.sum_comp σ (fun i => (x i) ^ ((j : ℕ) + 1))
    have hperm_mem : ∀ x : Fin s → ℤ, x ∈ F I ↔ perm x ∈ A₀ := by
      intro x
      constructor
      · intro hx
        obtain ⟨hxbox, hinj⟩ := Finset.mem_filter.mp hx
        unfold boxTuples at hxbox; rw [Fintype.mem_piFinset] at hxbox
        let u : Fin k → ℤ := fun i => perm x (Fin.castAdd r i)
        let v : Fin r → ℤ := fun i => perm x (Fin.natAdd k i)
        have hconcat : concatFin u v = perm x := by
          funext i
          by_cases hi : (i : ℕ) < k
          · have h1 : i = Fin.castAdd r ⟨i.1, hi⟩ := Fin.ext rfl
            rw [h1]; simp only [concatFin, Fin.append_left, u]
          · have h1 : i = Fin.natAdd k ⟨i.1 - k, by omega⟩ := by apply Fin.ext; simp; omega
            rw [h1]; simp only [concatFin, Fin.append_right, v]
        rw [← hconcat]
        refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
        · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · unfold boxTuples; rw [Fintype.mem_piFinset]
            intro i; exact hxbox _
          · intro i₁ i₂ hEq
            have hσL : ∀ j : Fin k, σ (Fin.castAdd r j) = (eI.symm j : Fin s) := fun j => by
              change (Sum.elim (fun x : {i : Fin s // i ∈ I} => (x : Fin s))
                (fun x : {i : Fin s // i ∈ Finset.univ \ I} => (x : Fin s)))
                ((Equiv.sumCongr eI.symm eIc.symm) (finSumFinEquiv.symm (Fin.castAdd r j))) = _
              rw [finSumFinEquiv_symm_apply_castAdd]; rfl
            have hmem1 : σ (Fin.castAdd r i₁) ∈ I := by rw [hσL]; exact (eI.symm i₁).2
            have hmem2 : σ (Fin.castAdd r i₂) ∈ I := by rw [hσL]; exact (eI.symm i₂).2
            have h1 := hinj hmem1 hmem2 (by simpa [u, perm] using hEq)
            exact Fin.castAdd_injective k r (σ.injective h1)
        · unfold boxTuples; rw [Fintype.mem_piFinset]
          intro i; exact hxbox _
      · intro hx
        obtain ⟨⟨u, v⟩, huv, hEq⟩ := Finset.mem_image.mp hx
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
        obtain ⟨hubox, huinj⟩ := Finset.mem_filter.mp hu
        unfold boxTuples at hubox hv; rw [Fintype.mem_piFinset] at hubox hv
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · unfold boxTuples; rw [Fintype.mem_piFinset]
          intro i
          have hi : x i = concatFin u v (σ.symm i) := by
            have := congr_fun hEq (σ.symm i)
            simpa [perm] using this.symm
          rw [hi]
          by_cases hlt : (σ.symm i : ℕ) < k
          · have h1 : σ.symm i = Fin.castAdd r ⟨(σ.symm i).1, hlt⟩ := Fin.ext rfl
            rw [h1]; simp only [concatFin, Fin.append_left]; exact hubox _
          · have h1 : σ.symm i = Fin.natAdd k ⟨(σ.symm i).1 - k, by omega⟩ := by
              apply Fin.ext; simp; omega
            rw [h1]; simp only [concatFin, Fin.append_right]; exact hv _
        · intro i₁ hi₁ i₂ hi₂ hmod
          have hpre : ∀ i ∈ I, ∃ j : Fin k, σ (Fin.castAdd r j) = i := by
            intro i hi
            refine ⟨eI ⟨i, hi⟩, ?_⟩
            change (Sum.elim (fun x : {i : Fin s // i ∈ I} => (x : Fin s))
              (fun x : {i : Fin s // i ∈ Finset.univ \ I} => (x : Fin s)))
              ((Equiv.sumCongr eI.symm eIc.symm) (finSumFinEquiv.symm (Fin.castAdd r (eI ⟨i, hi⟩)))) = i
            rw [finSumFinEquiv_symm_apply_castAdd]; simp
          obtain ⟨j₁, hj₁⟩ := hpre i₁ hi₁
          obtain ⟨j₂, hj₂⟩ := hpre i₂ hi₂
          have hu1 : u j₁ = x i₁ := by
            have := congr_fun hEq (Fin.castAdd r j₁)
            simpa [concatFin, Fin.append_left, perm, hj₁] using this
          have hu2 : u j₂ = x i₂ := by
            have := congr_fun hEq (Fin.castAdd r j₂)
            simpa [concatFin, Fin.append_left, perm, hj₂] using this
          have hj : j₁ = j₂ := huinj (by dsimp only; rw [hu1, hu2]; exact hmod)
          exact hj₁.symm.trans (by rw [hj]; exact hj₂)
    unfold countSol
    refine Finset.card_bij (fun xy _ => (perm xy.1, perm xy.2)) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hxy
      obtain ⟨hmem, hps⟩ := Finset.mem_filter.mp hxy
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hmem
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hperm_mem x).mp hx, (hperm_mem y).mp hy⟩, ?_⟩
      rw [hperm_ps x, hperm_ps y, hps]
    · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
      exact Prod.ext (perm.injective (congr_arg Prod.fst h)) (perm.injective (congr_arg Prod.snd h))
    · rintro ⟨u, v⟩ huv
      obtain ⟨hmem, hps⟩ := Finset.mem_filter.mp huv
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp hmem
      refine ⟨(perm.symm u, perm.symm v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(hperm_mem _).mpr (by simpa using hu), (hperm_mem _).mpr (by simpa using hv)⟩, ?_⟩, by simp⟩
      have h1 := hperm_ps (perm.symm u); simp at h1
      have h2 := hperm_ps (perm.symm v); simp at h2
      rw [← h1, ← h2, hps]
  -- Bound `countSol k A₀` via Fourier + Hölder over `a ∈ Ico 0 p` + `countSol_good_slice_le`
  have hA₀_le : (countSol k A₀ : ℝ) ≤
      (Nat.factorial k : ℝ) * (p : ℝ) ^ (2 * r + k * (k - 1) / 2) * (P : ℝ) ^ k *
        (vmvtJ r k (P / p + 1) : ℝ) := by
    let M : ℕ := 1 + 2 * (k + r) * (P + 1) ^ k
    have hM : 0 < M := by positivity
    have hbound_box : ∀ x ∈ boxTuples (k + r) P, ∀ y ∈ boxTuples (k + r) P, ∀ j : Fin k,
        |powerSums k x j - powerSums k y j| < (M : ℤ) := by
      intro x hx y hy j
      have hle : ∀ z ∈ boxTuples (k + r) P, |powerSums k z j| ≤ ((k + r : ℕ) : ℤ) * ((P + 1 : ℕ) : ℤ) ^ k := by
        intro z hz
        unfold boxTuples at hz; rw [Fintype.mem_piFinset] at hz
        calc |∑ i : Fin (k + r), (z i) ^ ((j : ℕ) + 1)|
            ≤ ∑ i : Fin (k + r), |(z i) ^ ((j : ℕ) + 1)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin (k + r), ((P + 1 : ℕ) : ℤ) ^ k := by
              refine Finset.sum_le_sum fun i _ => ?_
              obtain ⟨h0, hP'⟩ := Finset.mem_Ico.mp (hz i)
              rw [abs_pow, abs_of_nonneg h0]
              exact (pow_le_pow_left₀ h0 (by omega) _).trans
                (pow_le_pow_right₀ (by omega) (Nat.succ_le_of_lt j.2))
          _ = ((k + r : ℕ) : ℤ) * ((P + 1 : ℕ) : ℤ) ^ k := by simp
      have h1 := hle x hx; have h2 := hle y hy
      have hMcast : (M : ℤ) = 1 + 2 * ((k + r : ℕ) : ℤ) * ((P + 1 : ℕ) : ℤ) ^ k := by dsimp [M]
      linarith [abs_sub (powerSums k x j) (powerSums k y j)]
    have hconcat_sub : ∀ (U : Finset (Fin k → ℤ)) (V : Finset (Fin r → ℤ)),
        U ⊆ boxTuples k P → V ⊆ boxTuples r P →
        (U ×ˢ V).image (fun uv => concatFin uv.1 uv.2) ⊆ boxTuples (k + r) P := by
      intro U V hU hV x hx
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
      have hu' := hU hu; have hv' := hV hv
      unfold boxTuples at hu' hv' ⊢; rw [Fintype.mem_piFinset] at hu' hv' ⊢
      intro i
      by_cases hi : (i : ℕ) < k
      · have h1 : i = Fin.castAdd r ⟨i.1, hi⟩ := Fin.ext rfl
        rw [h1]; simp only [concatFin, Fin.append_left]; exact hu' _
      · have h1 : i = Fin.natAdd k ⟨i.1 - k, by omega⟩ := by apply Fin.ext; simp; omega
        rw [h1]; simp only [concatFin, Fin.append_right]; exact hv' _
    have hfourier_concat : ∀ (U : Finset (Fin k → ℤ)) (V : Finset (Fin r → ℤ)) (t : Fin k → Fin M),
        ∑ x ∈ (U ×ˢ V).image (fun uv => concatFin uv.1 uv.2),
          ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j) =
        (∑ u ∈ U, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k u j)) *
        (∑ v ∈ V, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k v j)) := by
      intro U V t
      rw [Finset.sum_image]
      · rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [powerSums_concat, mul_add, eMod_add]
      · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
        have h1 : u₁ = u₂ := funext fun i => by
          have := congr_fun h (Fin.castAdd r i); simpa [concatFin] using this
        have h2 : v₁ = v₂ := funext fun i => by
          have := congr_fun h (Fin.natAdd k i); simpa [concatFin] using this
        exact Prod.ext h1 h2
    have hGoodK_sub : GoodK ⊆ boxTuples k P := Finset.filter_subset _ _
    have hA₀_sub : A₀ ⊆ boxTuples (k + r) P := hconcat_sub GoodK (boxTuples r P) hGoodK_sub Subset.rfl
    have hA₀_eq := countSol_eq_fourier_avg k A₀ hM
      (fun x hx y hy j => hbound_box x (hA₀_sub hx) y (hA₀_sub hy) j)
    let SliceSet : ℤ → Finset (Fin (k + r) → ℤ) := fun a =>
      (GoodK ×ˢ Fintype.piFinset (fun _ : Fin r => resSlice P p a)).image (fun uv => concatFin uv.1 uv.2)
    have hSlice_eq : ∀ a ∈ Finset.Ico (0 : ℤ) (p : ℤ),
        (countSol k (SliceSet a) : ℝ) = ((M : ℝ) ^ k)⁻¹ * ∑ t : Fin k → Fin M,
          ‖∑ u ∈ GoodK, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k u j)‖ ^ 2 *
          ‖∑ w ∈ resSlice P p a, ∏ j : Fin k, eMod M ((t j : ℤ) * w ^ ((j : ℕ) + 1))‖ ^ (2 * r) := by
      intro a _
      have hsub : SliceSet a ⊆ boxTuples (k + r) P := by
        refine hconcat_sub GoodK _ hGoodK_sub fun v hv => ?_
        rw [Fintype.mem_piFinset] at hv; unfold boxTuples; rw [Fintype.mem_piFinset]
        intro i; exact (Finset.mem_filter.mp (hv i)).1
      rw [countSol_eq_fourier_avg k _ hM (fun x hx y hy j => hbound_box x (hsub hx) y (hsub hy) j)]
      congr 1; refine Finset.sum_congr rfl fun t _ => ?_
      rw [hfourier_concat, fourier_sum_piFinset, norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm r 2]
    rw [hA₀_eq]
    have hsum_le : ∑ t : Fin k → Fin M,
        ‖∑ x ∈ A₀, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j)‖ ^ 2 ≤
        (p : ℝ) ^ (2 * r - 1) * ∑ a ∈ Finset.Ico (0 : ℤ) (p : ℤ), ∑ t : Fin k → Fin M,
          ‖∑ u ∈ GoodK, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k u j)‖ ^ 2 *
          ‖∑ w ∈ resSlice P p a, ∏ j : Fin k, eMod M ((t j : ℤ) * w ^ ((j : ℕ) + 1))‖ ^ (2 * r) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [hfourier_concat]
      unfold boxTuples
      rw [fourier_sum_piFinset, norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm r 2]
      have hIco_eq : Finset.Ico (0 : ℤ) (P : ℤ) =
          (Finset.Ico (0 : ℤ) (p : ℤ)).biUnion (fun a => resSlice P p a) := by
        ext w
        simp only [Finset.mem_biUnion, resSlice, Finset.mem_filter, Finset.mem_Ico]
        constructor
        · intro hw
          exact ⟨w % (p : ℤ), ⟨Int.emod_nonneg _ (by exact_mod_cast hp_pos.ne'),
            Int.emod_lt_of_pos _ (by exact_mod_cast hp_pos)⟩, hw, rfl⟩
        · rintro ⟨_, _, hw, _⟩; exact hw
      have hdisj : Set.PairwiseDisjoint (Finset.Ico (0 : ℤ) (p : ℤ) : Set ℤ) (fun a => resSlice P p a) := by
        intro a₁ _ a₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro w h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hIco_eq, Finset.sum_biUnion hdisj]
      have hpm := norm_sum_pow_le (Finset.Ico (0 : ℤ) (p : ℤ))
        (fun a => ∑ w ∈ resSlice P p a, ∏ j : Fin k, eMod M ((t j : ℤ) * w ^ ((j : ℕ) + 1)))
        (n := 2 * r) (by omega)
      have hcard_p : ((Finset.Ico (0 : ℤ) (p : ℤ)).card : ℝ) = (p : ℝ) := by simp
      rw [hcard_p] at hpm
      rw [← Finset.mul_sum]
      calc ‖∑ u ∈ GoodK, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k u j)‖ ^ 2 *
            ‖∑ a ∈ Finset.Ico (0 : ℤ) (p : ℤ), ∑ w ∈ resSlice P p a,
              ∏ j : Fin k, eMod M ((t j : ℤ) * w ^ ((j : ℕ) + 1))‖ ^ (2 * r)
          ≤ ‖∑ u ∈ GoodK, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k u j)‖ ^ 2 *
            ((p : ℝ) ^ (2 * r - 1) * ∑ a ∈ Finset.Ico (0 : ℤ) (p : ℤ),
              ‖∑ w ∈ resSlice P p a, ∏ j : Fin k, eMod M ((t j : ℤ) * w ^ ((j : ℕ) + 1))‖ ^ (2 * r)) :=
            mul_le_mul_of_nonneg_left hpm (sq_nonneg _)
        _ = (p : ℝ) ^ (2 * r - 1) * (‖∑ u ∈ GoodK, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k u j)‖ ^ 2 *
              ∑ a ∈ Finset.Ico (0 : ℤ) (p : ℤ),
                ‖∑ w ∈ resSlice P p a, ∏ j : Fin k, eMod M ((t j : ℤ) * w ^ ((j : ℕ) + 1))‖ ^ (2 * r)) := by
            ring
    have hMk_pos : (0 : ℝ) ≤ ((M : ℝ) ^ k)⁻¹ := by positivity
    calc ((M : ℝ) ^ k)⁻¹ * ∑ t : Fin k → Fin M,
          ‖∑ x ∈ A₀, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k x j)‖ ^ 2
        ≤ ((M : ℝ) ^ k)⁻¹ * ((p : ℝ) ^ (2 * r - 1) * ∑ a ∈ Finset.Ico (0 : ℤ) (p : ℤ),
            ∑ t : Fin k → Fin M,
              ‖∑ u ∈ GoodK, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k u j)‖ ^ 2 *
              ‖∑ w ∈ resSlice P p a, ∏ j : Fin k, eMod M ((t j : ℤ) * w ^ ((j : ℕ) + 1))‖ ^ (2 * r)) :=
          mul_le_mul_of_nonneg_left hsum_le hMk_pos
      _ = (p : ℝ) ^ (2 * r - 1) * ∑ a ∈ Finset.Ico (0 : ℤ) (p : ℤ), (countSol k (SliceSet a) : ℝ) := by
          have h1 : ∑ a ∈ Finset.Ico (0 : ℤ) (p : ℤ), (countSol k (SliceSet a) : ℝ) =
              ((M : ℝ) ^ k)⁻¹ * ∑ a ∈ Finset.Ico (0 : ℤ) (p : ℤ), ∑ t : Fin k → Fin M,
                ‖∑ u ∈ GoodK, ∏ j : Fin k, eMod M ((t j : ℤ) * powerSums k u j)‖ ^ 2 *
                ‖∑ w ∈ resSlice P p a, ∏ j : Fin k, eMod M ((t j : ℤ) * w ^ ((j : ℕ) + 1))‖ ^ (2 * r) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a ha => hSlice_eq a ha
          rw [h1]; ring
      _ ≤ (p : ℝ) ^ (2 * r - 1) * ∑ _a ∈ Finset.Ico (0 : ℤ) (p : ℤ),
            ((P : ℝ) ^ k * (Nat.factorial k : ℝ) * (p : ℝ) ^ (k * (k - 1) / 2) *
              (vmvtJ r k (P / p + 1) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha => ?_) (by positivity)
          obtain ⟨ha0, hap⟩ := Finset.mem_Ico.mp ha
          exact_mod_cast countSol_good_slice_le (r := r) (by omega) hkp hP a ha0 hap
      _ = (Nat.factorial k : ℝ) * (p : ℝ) ^ (2 * r + k * (k - 1) / 2) * (P : ℝ) ^ k *
            (vmvtJ r k (P / p + 1) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard_p : ((Finset.Ico (0 : ℤ) (p : ℤ)).card : ℝ) = (p : ℝ) := by simp
          rw [hcard_p]
          have hpow : (p : ℝ) ^ (2 * r - 1) * (p : ℝ) * (p : ℝ) ^ (k * (k - 1) / 2) =
              (p : ℝ) ^ (2 * r + k * (k - 1) / 2) := by
            rw [← pow_succ, ← pow_add, show 2 * r - 1 + 1 = 2 * r by omega]
          linear_combination ((Nat.factorial k : ℝ) * (P : ℝ) ^ k * (vmvtJ r k (P / p + 1) : ℝ)) * hpow
  have hB_card : (B.card : ℝ) = (Nat.choose s k : ℝ) := by simp [B]
  calc (countSol k A_good : ℝ)
      ≤ (B.card : ℝ) * ∑ I ∈ B, (countSol k (F I) : ℝ) := countSol_biUnion_le k A_good B F hcov
    _ = (B.card : ℝ) * ∑ _I ∈ B, (countSol k A₀ : ℝ) := by
        congr 1; exact Finset.sum_congr rfl fun I hI => by exact_mod_cast hFI_eq I hI
    _ = (Nat.choose s k : ℝ) ^ 2 * (countSol k A₀ : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, hB_card]; ring
    _ ≤ (Nat.choose s k : ℝ) ^ 2 * ((Nat.factorial k : ℝ) * (p : ℝ) ^ (2 * r + k * (k - 1) / 2) *
          (P : ℝ) ^ k * (vmvtJ r k (P / p + 1) : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hA₀_le (sq_nonneg _)
    _ = (Nat.choose s k : ℝ) ^ 2 * (Nat.factorial k : ℝ) *
          (p : ℝ) ^ (2 * (s - k) + k * (k - 1) / 2) * (P : ℝ) ^ k *
          (vmvtJ (s - k) k (P / p + 1) : ℝ) := by ring

/-- Explicit exponent loss `δ(k, ℓ) = (k*(k+1)/2) * (1 - 1/k)^ℓ`. -/
def vmvtDelta (k ℓ : ℕ) : ℝ :=
  ((k : ℝ) * ((k : ℝ) + 1) / 2) * (1 - 1 / (k : ℝ)) ^ ℓ

/-- Explicit constant `D(k, ℓ) = (16 * k)^(20 * k^3) * ((16 * k)^(20 * k^2))^ℓ`. -/
def vmvtD (k ℓ : ℕ) : ℝ :=
  ((16 * (k : ℝ)) ^ (20 * k ^ 3)) * ((16 * (k : ℝ)) ^ (20 * k ^ 2)) ^ ℓ

/-- Trivial upper bound `vmvtJ s k P ≤ P^(2*s)`. -/
lemma vmvtJ_le_pow (s k P : ℕ) : (vmvtJ s k P : ℝ) ≤ (P : ℝ) ^ (2 * s) := by
  have hcard : vmvtJ s k P ≤ P ^ (2 * s) := by
    unfold vmvtJ countSol
    calc ((boxTuples s P ×ˢ boxTuples s P).filter _).card
        ≤ (boxTuples s P ×ˢ boxTuples s P).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = (boxTuples s P).card * (boxTuples s P).card := Finset.card_product _ _
      _ = P ^ s * P ^ s := by simp [boxTuples, Fintype.card_piFinset]
      _ = P ^ (2 * s) := by rw [← pow_add, two_mul]
  exact_mod_cast hcard

set_option maxHeartbeats 800000 in
/-- **Karatsuba's Vinogradov Mean Value Theorem** (0 axioms):
For `k ≥ 2`, `ℓ ≤ 8 * k`, `s = k^2 + k * ℓ`, and `P ≥ 1`:
`(vmvtJ s k P : ℝ) ≤ vmvtD k ℓ * (P : ℝ) ^ (2 * s - k * (k + 1) / 2 + vmvtDelta k ℓ)`. -/
theorem vmvt_karatsuba (k ℓ : ℕ) (hk : 2 ≤ k) (hℓ : ℓ ≤ 8 * k) :
    ∀ P : ℕ, 1 ≤ P →
      (vmvtJ (k ^ 2 + k * ℓ) k P : ℝ) ≤
        vmvtD k ℓ * (P : ℝ) ^
          ((2 * (k ^ 2 + k * ℓ) : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 + vmvtDelta k ℓ) := by
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h16k : (32 : ℝ) ≤ 16 * (k : ℝ) := by linarith
  have h16k_pos : (0 : ℝ) < 16 * (k : ℝ) := by linarith
  have hK_le : (k : ℝ) * ((k : ℝ) + 1) / 2 ≤ (k : ℝ) ^ 2 := by nlinarith
  have h1_sub_nn : (0 : ℝ) ≤ 1 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    linarith
  have h1_sub_le : 1 - 1 / (k : ℝ) ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
    linarith
  induction ℓ with
  | zero =>
    intro P hP
    have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
    have hD1 : (1 : ℝ) ≤ vmvtD k 0 := by
      unfold vmvtD
      rw [pow_zero, mul_one]
      exact one_le_pow₀ (by linarith)
    have hexp : (2 * ((k : ℝ) ^ 2 + (k : ℝ) * (0 : ℕ)) : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 + vmvtDelta k 0 =
        ((2 * (k ^ 2 + k * 0) : ℕ) : ℝ) := by
      unfold vmvtDelta; rw [pow_zero, mul_one]; push_cast; ring
    rw [hexp, Real.rpow_natCast]
    calc (vmvtJ (k ^ 2 + k * 0) k P : ℝ)
        ≤ (P : ℝ) ^ (2 * (k ^ 2 + k * 0)) := vmvtJ_le_pow _ _ _
      _ = 1 * (P : ℝ) ^ (2 * (k ^ 2 + k * 0)) := (one_mul _).symm
      _ ≤ vmvtD k 0 * (P : ℝ) ^ (2 * (k ^ 2 + k * 0)) :=
          mul_le_mul_of_nonneg_right hD1 (by positivity)
  | succ ℓ ih_ℓ =>
    have hℓ_prev : ℓ ≤ 8 * k := by omega
    have ih_prev := ih_ℓ hℓ_prev
    set s : ℕ := k ^ 2 + k * (ℓ + 1)
    have hs_sub : s - k = k ^ 2 + k * ℓ := by dsimp [s]; rw [mul_add, mul_one]; omega
    have hs_le : s ≤ 9 * k ^ 2 := by
      have : k * (ℓ + 1) ≤ k * (8 * k) := Nat.mul_le_mul_left k hℓ
      dsimp [s]; nlinarith
    have hs_ge : k ^ 2 + k ≤ s := by dsimp [s]; nlinarith
    set K : ℝ := (k : ℝ) * ((k : ℝ) + 1) / 2
    set δ : ℝ := vmvtDelta k (ℓ + 1)
    set δ_prev : ℝ := vmvtDelta k ℓ
    have hδ_nn : 0 ≤ δ := by unfold δ vmvtDelta; positivity
    have hδ_le_K : δ ≤ K := by
      unfold δ vmvtDelta K
      have hpow : (1 - 1 / (k : ℝ)) ^ (ℓ + 1) ≤ 1 := pow_le_one₀ h1_sub_nn h1_sub_le
      nlinarith
    have hδ_prev_le_K : δ_prev ≤ K := by
      unfold δ_prev vmvtDelta K
      have hpow : (1 - 1 / (k : ℝ)) ^ ℓ ≤ 1 := pow_le_one₀ h1_sub_nn h1_sub_le
      nlinarith
    have hδ_rec : δ = (1 - 1 / (k : ℝ)) * δ_prev := by
      unfold δ δ_prev vmvtDelta; rw [pow_succ]; ring
    set E : ℝ := (2 * (s : ℝ)) - K + δ
    set E_prev : ℝ := (2 * ((k ^ 2 + k * ℓ : ℕ) : ℝ)) - K + δ_prev
    have hE_eq : (2 * ((k : ℝ) ^ 2 + (k : ℝ) * ((ℓ + 1 : ℕ) : ℝ))) - K + δ = E := by
      dsimp [E, s]; push_cast; ring
    rw [hE_eq]
    -- Strong induction on `P`
    intro P
    induction P using Nat.strong_induction_on with
    | h P ih_P =>
      intro hP
      have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
      have hP_ge1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
      have hD_step : vmvtD k (ℓ + 1) = vmvtD k ℓ * (16 * (k : ℝ)) ^ (20 * k ^ 2) := by
        unfold vmvtD; rw [pow_succ]; ring
      have hD_pos : 0 < vmvtD k (ℓ + 1) := by unfold vmvtD; positivity
      have hD_prev_pos : 0 < vmvtD k ℓ := by unfold vmvtD; positivity
      by_cases hP_small : P ≤ (16 * k) ^ (20 * k)
      · -- Base case: `P ≤ (16 * k) ^ (20 * k)`
        have hP_K : (P : ℝ) ^ (K - δ) ≤ vmvtD k (ℓ + 1) := by
          calc (P : ℝ) ^ (K - δ)
              ≤ (P : ℝ) ^ ((k ^ 2 : ℕ) : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hP_ge1 (by push_cast; linarith)
            _ = (P : ℝ) ^ (k ^ 2) := Real.rpow_natCast _ _
            _ ≤ (((16 * k) ^ (20 * k) : ℕ) : ℝ) ^ (k ^ 2) :=
                pow_le_pow_left₀ hP_pos.le (by exact_mod_cast hP_small) _
            _ = (16 * (k : ℝ)) ^ (20 * k ^ 3) := by
                push_cast; rw [← pow_mul]; congr 1; ring
            _ ≤ vmvtD k (ℓ + 1) := by
                unfold vmvtD
                have h1 : (1 : ℝ) ≤ ((16 * (k : ℝ)) ^ (20 * k ^ 2)) ^ (ℓ + 1) :=
                  one_le_pow₀ (one_le_pow₀ (by linarith))
                nlinarith [pow_nonneg h16k_pos.le (20 * k ^ 3)]
        calc (vmvtJ s k P : ℝ)
            ≤ (P : ℝ) ^ (2 * s) := vmvtJ_le_pow s k P
          _ = (P : ℝ) ^ (((2 * s : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
          _ = (P : ℝ) ^ (K - δ) * (P : ℝ) ^ E := by
              rw [← Real.rpow_add hP_pos]; congr 1; dsimp [E]; push_cast; ring
          _ ≤ vmvtD k (ℓ + 1) * (P : ℝ) ^ E :=
              mul_le_mul_of_nonneg_right hP_K (Real.rpow_nonneg hP_pos.le _)
      · -- Inductive step: `P > (16 * k) ^ (20 * k)`
        push Not at hP_small
        set Q : ℕ := Nat.floor ((P : ℝ) ^ (1 / (k : ℝ)))
        have hP_rpow_gt : (16 * (k : ℝ)) ^ 20 < (P : ℝ) ^ (1 / (k : ℝ)) := by
          have h1 : ((16 * (k : ℝ)) ^ 20) ^ (k : ℝ) < (P : ℝ) := by
            rw [← Real.rpow_natCast (16 * (k : ℝ)) 20, ← Real.rpow_mul h16k_pos.le,
              ← Nat.cast_mul, Real.rpow_natCast]
            exact_mod_cast hP_small
          calc (16 * (k : ℝ)) ^ 20
              = (((16 * (k : ℝ)) ^ 20) ^ (k : ℝ)) ^ (1 / (k : ℝ)) := by
                rw [← Real.rpow_mul (pow_nonneg h16k_pos.le 20), mul_one_div_cancel (by linarith),
                  Real.rpow_one]
            _ < (P : ℝ) ^ (1 / (k : ℝ)) :=
                Real.rpow_lt_rpow (by positivity) h1 (by positivity)
        have hQ_ge : (16 * k) ^ 20 ≤ Q := by
          exact Nat.le_floor (by exact_mod_cast hP_rpow_gt.le)
        have hQ_pos : Q ≠ 0 := by
          have : 1 ≤ (16 * k) ^ 20 := Nat.one_le_pow _ _ (by omega)
          omega
        obtain ⟨p, hp_prime, hQp, hp2Q⟩ := Nat.exists_prime_lt_and_le_two_mul Q hQ_pos
        have : Fact p.Prime := ⟨hp_prime⟩
        have hp_ge : (16 * k) ^ 20 < p := lt_of_le_of_lt hQ_ge hQp
        have hkp : k < p := by
          have h1 : k < (16 * k) ^ 20 :=
            lt_of_lt_of_le (by omega : k < 16 * k) (Nat.le_self_pow (by omega) (16 * k))
          omega
        have hp_gt_rpow : (P : ℝ) ^ (1 / (k : ℝ)) < (p : ℝ) := by
          have h1 : (P : ℝ) ^ (1 / (k : ℝ)) < (Q : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2 : (Q : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hQp
          linarith
        have hP_le_pk : P ≤ p ^ k := by
          have h1 : (P : ℝ) < (p : ℝ) ^ k := by
            calc (P : ℝ)
                = ((P : ℝ) ^ (1 / (k : ℝ))) ^ (k : ℝ) := by
                  rw [← Real.rpow_mul hP_pos.le, one_div_mul_cancel (by linarith), Real.rpow_one]
              _ < (p : ℝ) ^ (k : ℝ) := Real.rpow_lt_rpow (by positivity) hp_gt_rpow (by linarith)
              _ = (p : ℝ) ^ k := Real.rpow_natCast _ _
          exact le_of_lt (by exact_mod_cast h1)
        have hp_le_rpow : (p : ℝ) ≤ 2 * (P : ℝ) ^ (1 / (k : ℝ)) := by
          have h1 : (Q : ℝ) ≤ (P : ℝ) ^ (1 / (k : ℝ)) := Nat.floor_le (by positivity)
          have h2 : (p : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast hp2Q
          linarith
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
        set P₁ : ℕ := P / p + 1
        have hP₁_pos : 1 ≤ P₁ := Nat.succ_pos _
        have hP₁_lt : P₁ < P := by
          have h2 : 2 ≤ p := hp_prime.two_le
          have hP_ge4 : 4 ≤ P := by
            have : 4 ≤ (16 * k) ^ (20 * k) :=
              le_trans (by omega : 4 ≤ 16 * k) (Nat.le_self_pow (by omega) (16 * k))
            omega
          have hdiv : P / p ≤ P / 2 := Nat.div_le_div_left h2 (by norm_num)
          omega
        have hP₁_le : (P₁ : ℝ) ≤ 2 * (P : ℝ) / (p : ℝ) := by
          have hp_sq_le : 2 * (p : ℝ) ≤ (P : ℝ) := by
            have h1 : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ k :=
              pow_le_pow_right₀ (by exact_mod_cast hp_prime.one_le) hk
            -- Even simpler: `p ≤ 2 * P^(1/k) ≤ 2 * P^(1/2)` and `P ≥ 32^40`, so `2 * p ≤ P`
            have hP_rpow_le : (P : ℝ) ^ (1 / (k : ℝ)) ≤ (P : ℝ) ^ ((1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hP_ge1
                (one_div_le_one_div_of_le (by norm_num) hk_r)
            have h4 : (4 : ℝ) ≤ (P : ℝ) ^ ((1 / 2 : ℝ)) := by
              have h16 : (16 : ℝ) ≤ (P : ℝ) := by
                have : 16 ≤ (16 * k) ^ (20 * k) :=
                  le_trans (by omega : 16 ≤ 16 * k) (Nat.le_self_pow (by omega) (16 * k))
                exact_mod_cast le_of_lt (lt_of_le_of_lt this hP_small)
              calc (4 : ℝ) = (16 : ℝ) ^ ((1 / 2 : ℝ)) := by
                    rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
                    norm_num
                _ ≤ (P : ℝ) ^ ((1 / 2 : ℝ)) := Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
            have hsq : (P : ℝ) ^ ((1 / 2 : ℝ)) * (P : ℝ) ^ ((1 / 2 : ℝ)) = (P : ℝ) := by
              rw [← Real.rpow_add hP_pos]; norm_num
            nlinarith
          have hdiv_le : ((P / p : ℕ) : ℝ) ≤ (P : ℝ) / (p : ℝ) := Nat.cast_div_le
          have h1_le : (1 : ℝ) ≤ (P : ℝ) / (p : ℝ) := (one_le_div hp_pos).mpr (by linarith)
          have hP₁_cast : (P₁ : ℝ) = ((P / p : ℕ) : ℝ) + 1 := by simp [P₁]
          rw [mul_div_assoc]; linarith
        -- Split `boxTuples s P` into bad and good tuples
        set A_bad := (boxTuples s P).filter (fun x =>
          (Finset.univ.image (fun i : Fin s => x i % (p : ℤ))).card < k)
        set A_good := (boxTuples s P).filter (fun x =>
          k ≤ (Finset.univ.image (fun i : Fin s => x i % (p : ℤ))).card)
        have hunion : boxTuples s P = A_bad ∪ A_good := by
          ext x; simp only [A_bad, A_good, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hx; rcases lt_or_ge (Finset.univ.image (fun i : Fin s => x i % (p : ℤ))).card k with h | h
            · exact Or.inl ⟨hx, h⟩
            · exact Or.inr ⟨hx, h⟩
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        have hsplit : (vmvtJ s k P : ℝ) ≤ 2 * (countSol k A_bad : ℝ) + 2 * (countSol k A_good : ℝ) := by
          unfold vmvtJ; rw [hunion]; exact countSol_union_le k A_bad A_good
        -- Bound 1: Bad term `≤ (1/2) * vmvtD k (ℓ + 1) * P ^ E`
        have hE_ge : (k : ℝ) ^ 2 + 2 * ((k - 1 : ℕ) : ℝ) ≤ E := by
          have hs_r : (k : ℝ) ^ 2 + (k : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge
          have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          dsimp [E, K]; rw [hk1]; nlinarith
        have hE_pos : 0 < E := by nlinarith
        have hE_le : E ≤ (2 * s : ℝ) := by dsimp [E]; linarith
        have hbad : 2 * (countSol k A_bad : ℝ) ≤ (1 / 2) * (vmvtD k (ℓ + 1) * (P : ℝ) ^ E) := by
          have h1 := countSol_bad_le s k P p (by omega) hk hkp
          have h2 := ih_P P₁ hP₁_lt hP₁_pos
          have hP₁_E : (P₁ : ℝ) ^ E ≤ (2 : ℝ) ^ (2 * s) * (P : ℝ) ^ E * (p : ℝ) ^ (-E) := by
            calc (P₁ : ℝ) ^ E
                ≤ (2 * (P : ℝ) / (p : ℝ)) ^ E :=
                  Real.rpow_le_rpow (by positivity) hP₁_le hE_pos.le
              _ = (2 : ℝ) ^ E * (P : ℝ) ^ E * (p : ℝ) ^ (-E) := by
                  rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
                    Real.mul_rpow (by norm_num) hP_pos.le, Real.inv_rpow hp_pos.le,
                    Real.rpow_neg hp_pos.le]
              _ ≤ (2 : ℝ) ^ ((2 * s : ℕ) : ℝ) * (P : ℝ) ^ E * (p : ℝ) ^ (-E) := by
                  have h2le : (2 : ℝ) ^ E ≤ (2 : ℝ) ^ ((2 * s : ℕ) : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact hE_le)
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hP_pos.le _))
                    (Real.rpow_nonneg hp_pos.le _)
              _ = (2 : ℝ) ^ (2 * s) * (P : ℝ) ^ E * (p : ℝ) ^ (-E) := by rw [Real.rpow_natCast]
          have hcoeff : 2 * (p : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * s) * (2 : ℝ) ^ (2 * s) *
              (p : ℝ) ^ (-E) ≤ 1 / 2 := by
            have hp_comb : (p : ℝ) ^ (2 * (k - 1)) * (p : ℝ) ^ (-E) ≤ (16 * (k : ℝ)) ^ (-(20 * k ^ 2 : ℝ)) := by
              rw [← Real.rpow_natCast (p : ℝ) (2 * (k - 1)), ← Real.rpow_add hp_pos]
              have hexp_le : ((2 * (k - 1) : ℕ) : ℝ) + -E ≤ -((k : ℝ) ^ 2) := by
                push_cast; linarith
              calc (p : ℝ) ^ (((2 * (k - 1) : ℕ) : ℝ) + -E)
                  ≤ (p : ℝ) ^ (-((k : ℝ) ^ 2)) :=
                    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp_prime.one_le) hexp_le
                _ ≤ (((16 * k) ^ 20 : ℕ) : ℝ) ^ (-((k : ℝ) ^ 2)) := by
                    rw [Real.rpow_neg hp_pos.le, Real.rpow_neg (by positivity)]
                    exact inv_anti₀ (by positivity)
                      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hp_ge.le) (by positivity))
                _ = (16 * (k : ℝ)) ^ (-(20 * k ^ 2 : ℝ)) := by
                    push_cast
                    rw [← Real.rpow_natCast (16 * (k : ℝ)) 20, ← Real.rpow_mul h16k_pos.le]
                    congr 1; ring
            have h2k_pow : (k : ℝ) ^ (2 * s) * (2 : ℝ) ^ (2 * s) ≤ (2 * (k : ℝ)) ^ (18 * k ^ 2) := by
              rw [← mul_pow, mul_comm (k : ℝ) 2]
              exact pow_le_pow_right₀ (by linarith) (by omega)
            have h8_pow : 4 * (2 * (k : ℝ)) ^ (18 * k ^ 2) ≤ (16 * (k : ℝ)) ^ (20 * k ^ 2) := by
              calc 4 * (2 * (k : ℝ)) ^ (18 * k ^ 2)
                  ≤ (16 * (k : ℝ)) ^ (2 * k ^ 2) * (16 * (k : ℝ)) ^ (18 * k ^ 2) := by
                    refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
                    calc (4 : ℝ) ≤ 16 * (k : ℝ) := by linarith
                      _ ≤ (16 * (k : ℝ)) ^ (2 * k ^ 2) :=
                          le_self_pow₀ (by linarith) (by positivity)
                _ = (16 * (k : ℝ)) ^ (20 * k ^ 2) := by rw [← pow_add]; congr 1; ring
            have hprod : (p : ℝ) ^ (2 * (k - 1)) * (p : ℝ) ^ (-E) * ((k : ℝ) ^ (2 * s) * (2 : ℝ) ^ (2 * s)) ≤ 1 / 4 := by
              calc (p : ℝ) ^ (2 * (k - 1)) * (p : ℝ) ^ (-E) * ((k : ℝ) ^ (2 * s) * (2 : ℝ) ^ (2 * s))
                  ≤ (16 * (k : ℝ)) ^ (-(20 * k ^ 2 : ℝ)) * (2 * (k : ℝ)) ^ (18 * k ^ 2) :=
                    mul_le_mul hp_comb h2k_pow (by positivity) (by positivity)
                _ = ((16 * (k : ℝ)) ^ (20 * k ^ 2))⁻¹ * (2 * (k : ℝ)) ^ (18 * k ^ 2) := by
                    rw [Real.rpow_neg h16k_pos.le, show (20 * (k : ℝ) ^ 2) = ((20 * k ^ 2 : ℕ) : ℝ) by push_cast; ring,
                      Real.rpow_natCast]
                _ ≤ 1 / 4 := by
                    rw [inv_mul_le_iff₀ (pow_pos h16k_pos _)]
                    linarith
            linarith
          calc 2 * (countSol k A_bad : ℝ)
              ≤ 2 * ((p : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * s) * (vmvtJ s k P₁ : ℝ)) := by linarith
            _ ≤ 2 * ((p : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * s) * (vmvtD k (ℓ + 1) * (P₁ : ℝ) ^ E)) := by
                gcongr
            _ ≤ 2 * ((p : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * s) *
                  (vmvtD k (ℓ + 1) * ((2 : ℝ) ^ (2 * s) * (P : ℝ) ^ E * (p : ℝ) ^ (-E)))) := by
                gcongr
            _ = (2 * (p : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * s) * (2 : ℝ) ^ (2 * s) * (p : ℝ) ^ (-E)) *
                  (vmvtD k (ℓ + 1) * (P : ℝ) ^ E) := by ring
            _ ≤ (1 / 2) * (vmvtD k (ℓ + 1) * (P : ℝ) ^ E) :=
                mul_le_mul_of_nonneg_right hcoeff (by positivity)
        -- Bound 2: Good term `≤ (1/2) * vmvtD k (ℓ + 1) * P ^ E`
        have hE_prev_nn : 0 ≤ E_prev := by
          dsimp [E_prev, K]; push_cast
          have : 0 ≤ δ_prev := by unfold δ_prev vmvtDelta; positivity
          nlinarith
        have hE_prev_le : E_prev ≤ (2 * s : ℝ) := by
          dsimp [E_prev]; push_cast
          have h1 : (k ^ 2 + k * ℓ : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show k ^ 2 + k * ℓ ≤ s by omega)
          linarith
        have hgood : 2 * (countSol k A_good : ℝ) ≤ (1 / 2) * (vmvtD k (ℓ + 1) * (P : ℝ) ^ E) := by
          have h1 := countSol_good_le (s := s) (k := k) (P := P) (p := p) hk hkp (by omega) hP_le_pk
          rw [hs_sub] at h1
          have h2 := ih_prev P₁ hP₁_pos
          have hP₁_Ep : (P₁ : ℝ) ^ E_prev ≤ (2 : ℝ) ^ (2 * s) * (P : ℝ) ^ E_prev * (p : ℝ) ^ (-E_prev) := by
            calc (P₁ : ℝ) ^ E_prev
                ≤ (2 * (P : ℝ) / (p : ℝ)) ^ E_prev :=
                  Real.rpow_le_rpow (by positivity) hP₁_le hE_prev_nn
              _ = (2 : ℝ) ^ E_prev * (P : ℝ) ^ E_prev * (p : ℝ) ^ (-E_prev) := by
                  rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
                    Real.mul_rpow (by norm_num) hP_pos.le, Real.inv_rpow hp_pos.le,
                    Real.rpow_neg hp_pos.le]
              _ ≤ (2 : ℝ) ^ ((2 * s : ℕ) : ℝ) * (P : ℝ) ^ E_prev * (p : ℝ) ^ (-E_prev) := by
                  have h2e : (2 : ℝ) ^ E_prev ≤ (2 : ℝ) ^ ((2 * s : ℕ) : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact hE_prev_le)
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right h2e (Real.rpow_nonneg hP_pos.le _))
                    (Real.rpow_nonneg hp_pos.le _)
              _ = (2 : ℝ) ^ (2 * s) * (P : ℝ) ^ E_prev * (p : ℝ) ^ (-E_prev) := by rw [Real.rpow_natCast]
          -- Combine `p^(2*(s-k) + k*(k-1)/2) * p^(-E_prev) = p^(k^2 - δ_prev)` and use `p ≤ 2 * P^(1/k)`
          have hp_exp_eq : ((2 * (k ^ 2 + k * ℓ) + k * (k - 1) / 2 : ℕ) : ℝ) + -E_prev =
              (k : ℝ) ^ 2 - δ_prev := by
            have hdiv2 : ((k * (k - 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
              have heven : 2 ∣ k * (k - 1) := by
                rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
                · exact ⟨r * (k - 1), by rw [hr]; ring⟩
                · refine ⟨k * r, ?_⟩
                  have hkm : k - 1 = 2 * r := by omega
                  rw [hkm]; ring
              rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
              norm_num
            rw [Nat.cast_add, hdiv2]
            dsimp [E_prev, K]; push_cast; ring
          have hk2_sub_nn : 0 ≤ (k : ℝ) ^ 2 - δ_prev := by linarith
          have hp_to_P : (p : ℝ) ^ (2 * (k ^ 2 + k * ℓ) + k * (k - 1) / 2) * (p : ℝ) ^ (-E_prev) *
              ((P : ℝ) ^ k * (P : ℝ) ^ E_prev) ≤ (2 : ℝ) ^ (k ^ 2) * (P : ℝ) ^ E := by
            have hp_pow : (p : ℝ) ^ (2 * (k ^ 2 + k * ℓ) + k * (k - 1) / 2) * (p : ℝ) ^ (-E_prev) ≤
                (2 : ℝ) ^ (k ^ 2) * (P : ℝ) ^ ((k : ℝ) - δ_prev / (k : ℝ)) := by
              rw [← Real.rpow_natCast (p : ℝ), ← Real.rpow_add hp_pos, hp_exp_eq]
              calc (p : ℝ) ^ ((k : ℝ) ^ 2 - δ_prev)
                  ≤ (2 * (P : ℝ) ^ (1 / (k : ℝ))) ^ ((k : ℝ) ^ 2 - δ_prev) :=
                    Real.rpow_le_rpow hp_pos.le hp_le_rpow hk2_sub_nn
                _ = (2 : ℝ) ^ ((k : ℝ) ^ 2 - δ_prev) *
                      ((P : ℝ) ^ (1 / (k : ℝ))) ^ ((k : ℝ) ^ 2 - δ_prev) :=
                    Real.mul_rpow (by norm_num) (by positivity)
                _ ≤ (2 : ℝ) ^ ((k ^ 2 : ℕ) : ℝ) * (P : ℝ) ^ ((k : ℝ) - δ_prev / (k : ℝ)) := by
                    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
                    · exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
                        (by push_cast; linarith [show 0 ≤ δ_prev by unfold δ_prev vmvtDelta; positivity])
                    · rw [← Real.rpow_mul hP_pos.le]
                      apply le_of_eq; congr 1
                      field_simp [show (k : ℝ) ≠ 0 by linarith]
                _ = (2 : ℝ) ^ (k ^ 2) * (P : ℝ) ^ ((k : ℝ) - δ_prev / (k : ℝ)) := by
                    rw [Real.rpow_natCast]
            calc (p : ℝ) ^ (2 * (k ^ 2 + k * ℓ) + k * (k - 1) / 2) * (p : ℝ) ^ (-E_prev) *
                  ((P : ℝ) ^ k * (P : ℝ) ^ E_prev)
                ≤ ((2 : ℝ) ^ (k ^ 2) * (P : ℝ) ^ ((k : ℝ) - δ_prev / (k : ℝ))) *
                  ((P : ℝ) ^ k * (P : ℝ) ^ E_prev) :=
                  mul_le_mul_of_nonneg_right hp_pow (by positivity)
              _ = (2 : ℝ) ^ (k ^ 2) * ((P : ℝ) ^ ((k : ℝ) - δ_prev / (k : ℝ)) *
                    (P : ℝ) ^ (k : ℝ) * (P : ℝ) ^ E_prev) := by
                  rw [Real.rpow_natCast]; ring
              _ = (2 : ℝ) ^ (k ^ 2) * (P : ℝ) ^ E := by
                  rw [← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]
                  congr 2
                  have h1 : (k : ℝ) - δ_prev / (k : ℝ) + (k : ℝ) + E_prev =
                      2 * (k : ℝ) + 2 * ((k ^ 2 + k * ℓ : ℕ) : ℝ) - K + (1 - 1 / (k : ℝ)) * δ_prev := by
                    dsimp [E_prev]; ring
                  rw [h1, ← hδ_rec]
                  dsimp [E, s]; push_cast; ring
          -- Bound the constant factor: `2 * (choose s k)^2 * k! * 2^(2*s) * 2^(k^2) ≤ (1/2) * (16 * k)^(20 * k^2)`
          have hconst_good : 2 * (Nat.choose s k : ℝ) ^ 2 * (Nat.factorial k : ℝ) *
              (2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (k ^ 2) ≤ (1 / 2) * (16 * (k : ℝ)) ^ (20 * k ^ 2) := by
            have hch : (Nat.choose s k : ℝ) ≤ (9 * (k : ℝ) ^ 2) ^ k := by
              have h1 : (Nat.choose s k : ℝ) ≤ (s : ℝ) ^ k / (Nat.factorial k : ℝ) :=
                Nat.choose_le_pow_div k s
              have hfac : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
              have hs_r : (s : ℝ) ≤ 9 * (k : ℝ) ^ 2 := by exact_mod_cast hs_le
              exact (h1.trans (div_le_self (by positivity) hfac)).trans
                (pow_le_pow_left₀ (by positivity) hs_r k)
            have hfac_le : (Nat.factorial k : ℝ) ≤ (k : ℝ) ^ k := by
              exact_mod_cast Nat.factorial_le_pow k
            have hpart1 : (Nat.choose s k : ℝ) ^ 2 * (Nat.factorial k : ℝ) ≤
                (16 * (k : ℝ)) ^ (5 * k) := by
              calc (Nat.choose s k : ℝ) ^ 2 * (Nat.factorial k : ℝ)
                  ≤ ((9 * (k : ℝ) ^ 2) ^ k) ^ 2 * (k : ℝ) ^ k :=
                    mul_le_mul (pow_le_pow_left₀ (by positivity) hch 2) hfac_le (by positivity) (by positivity)
                _ = (81 : ℝ) ^ k * (k : ℝ) ^ (5 * k) := by
                    rw [← pow_mul, mul_pow, ← pow_mul]
                    have h9 : (9 : ℝ) ^ (k * 2) = (81 : ℝ) ^ k := by
                      rw [mul_comm k 2, pow_mul]; norm_num
                    rw [h9]; ring
                _ ≤ (16 : ℝ) ^ (5 * k) * (k : ℝ) ^ (5 * k) := by
                    gcongr
                    have h81 : (81 : ℝ) ≤ (16 : ℝ) ^ 5 := by norm_num
                    rw [pow_mul]
                    exact pow_le_pow_left₀ (by norm_num) h81 k
                _ = (16 * (k : ℝ)) ^ (5 * k) := (mul_pow _ _ _).symm
            have hpart2 : 4 * (2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (k ^ 2) ≤
                (16 * (k : ℝ)) ^ (15 * k ^ 2) := by
              calc 4 * (2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (k ^ 2)
                  = (2 : ℝ) ^ (2 + 2 * s + k ^ 2) := by
                    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
                _ ≤ (2 : ℝ) ^ (20 * k ^ 2) :=
                    pow_le_pow_right₀ (by norm_num) (by nlinarith)
                _ ≤ (16 * (k : ℝ)) ^ (15 * k ^ 2) := by
                    have h2_20 : ((2 : ℝ) ^ 20) ≤ (32 : ℝ) ^ 15 := by norm_num
                    calc (2 : ℝ) ^ (20 * k ^ 2)
                        = ((2 : ℝ) ^ 20) ^ (k ^ 2) := pow_mul _ _ _
                      _ ≤ ((32 : ℝ) ^ 15) ^ (k ^ 2) := pow_le_pow_left₀ (by norm_num) h2_20 _
                      _ ≤ ((16 * (k : ℝ)) ^ 15) ^ (k ^ 2) :=
                          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h16k 15) _
                      _ = (16 * (k : ℝ)) ^ (15 * k ^ 2) := (pow_mul _ _ _).symm
            have h5k : 5 * k + 15 * k ^ 2 ≤ 20 * k ^ 2 := by nlinarith
            have h4 : 4 * ((Nat.choose s k : ℝ) ^ 2 * (Nat.factorial k : ℝ) *
                (2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (k ^ 2)) ≤ (16 * (k : ℝ)) ^ (20 * k ^ 2) := by
              calc 4 * ((Nat.choose s k : ℝ) ^ 2 * (Nat.factorial k : ℝ) *
                    (2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (k ^ 2))
                  = ((Nat.choose s k : ℝ) ^ 2 * (Nat.factorial k : ℝ)) *
                    (4 * (2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (k ^ 2)) := by ring
                _ ≤ (16 * (k : ℝ)) ^ (5 * k) * (16 * (k : ℝ)) ^ (15 * k ^ 2) :=
                    mul_le_mul hpart1 hpart2 (by positivity) (by positivity)
                _ = (16 * (k : ℝ)) ^ (5 * k + 15 * k ^ 2) := (pow_add _ _ _).symm
                _ ≤ (16 * (k : ℝ)) ^ (20 * k ^ 2) := pow_le_pow_right₀ (by linarith) h5k
            linarith
          calc 2 * (countSol k A_good : ℝ)
              ≤ 2 * ((Nat.choose s k : ℝ) ^ 2 * (Nat.factorial k : ℝ) *
                  (p : ℝ) ^ (2 * (k ^ 2 + k * ℓ) + k * (k - 1) / 2) * (P : ℝ) ^ k *
                  (vmvtJ (k ^ 2 + k * ℓ) k P₁ : ℝ)) := by linarith
            _ ≤ 2 * ((Nat.choose s k : ℝ) ^ 2 * (Nat.factorial k : ℝ) *
                  (p : ℝ) ^ (2 * (k ^ 2 + k * ℓ) + k * (k - 1) / 2) * (P : ℝ) ^ k *
                  (vmvtD k ℓ * (P₁ : ℝ) ^ E_prev)) := by
                gcongr
                simpa [E_prev] using h2
            _ ≤ 2 * ((Nat.choose s k : ℝ) ^ 2 * (Nat.factorial k : ℝ) *
                  (p : ℝ) ^ (2 * (k ^ 2 + k * ℓ) + k * (k - 1) / 2) * (P : ℝ) ^ k *
                  (vmvtD k ℓ * ((2 : ℝ) ^ (2 * s) * (P : ℝ) ^ E_prev * (p : ℝ) ^ (-E_prev)))) := by
                gcongr
            _ = (2 * (Nat.choose s k : ℝ) ^ 2 * (Nat.factorial k : ℝ) * (2 : ℝ) ^ (2 * s) * vmvtD k ℓ) *
                  ((p : ℝ) ^ (2 * (k ^ 2 + k * ℓ) + k * (k - 1) / 2) * (p : ℝ) ^ (-E_prev) *
                    ((P : ℝ) ^ k * (P : ℝ) ^ E_prev)) := by ring
            _ ≤ (2 * (Nat.choose s k : ℝ) ^ 2 * (Nat.factorial k : ℝ) * (2 : ℝ) ^ (2 * s) * vmvtD k ℓ) *
                  ((2 : ℝ) ^ (k ^ 2) * (P : ℝ) ^ E) :=
                mul_le_mul_of_nonneg_left hp_to_P (by positivity)
            _ = (2 * (Nat.choose s k : ℝ) ^ 2 * (Nat.factorial k : ℝ) * (2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (k ^ 2)) *
                  (vmvtD k ℓ * (P : ℝ) ^ E) := by ring
            _ ≤ ((1 / 2) * (16 * (k : ℝ)) ^ (20 * k ^ 2)) * (vmvtD k ℓ * (P : ℝ) ^ E) :=
                mul_le_mul_of_nonneg_right hconst_good (by positivity)
            _ = (1 / 2) * (vmvtD k (ℓ + 1) * (P : ℝ) ^ E) := by rw [hD_step]; ring
        linarith

end

end Goldbach.VMVT
