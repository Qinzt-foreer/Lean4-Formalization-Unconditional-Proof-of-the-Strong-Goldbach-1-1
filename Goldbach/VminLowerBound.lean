import Goldbach.Chapter13_CoefficientCancellation

/-!
# Unconditional lower bound on `Re(2 * Vmin (majorArcs N) N / logN N)`

This module proves `Vmin_majorArcs_re_lower_bound`: for all sufficiently large even `N`,
`-(1 / 8) * (singularSeries N * N / (logN N)^2) ≤ (2 * Vmin (majorArcs N) N / logN N).re`,
without using `Vmin_31_perron_axiom`, `Vmin_11_o_of_NL`, or `Vmin_21_o_of_NL`.

Proof:
1. By `mainI_eq_Imin_add`, `C_eq_Cmin_add`, and `two_representations`,
   `Vmin (majorArcs N) N = (mainI N - C N / logN N) - (Imin (minorArcs N) N - Cmin (minorArcs N) N / logN N)`.
2. For the full-circle difference `(mainI N - C N / logN N).re`:
   - Every prime term `n` contributes `vonMangoldt (N - n) * (1 - log n / log N) ≥ 0`.
   - Every non-prime term `n` with `vonMangoldt n ≠ 0` is a prime power `p^k` (`k ≥ 2`, `p ≤ √N`,
     `k ≤ log₂ N`), contributing at most `logN N` each, for a total negative contribution
     `≤ (√N + 1) * (log₂ N + 1) * logN N = o(N / logN N)`.
3. For the major-arc difference `Imin (minorArcs N) N - Cmin (minorArcs N) N / logN N`:
   `Imin_rel_bound_eventually` and `Cmin_even_o` (already proved in `Chapter12_MajorArcEstimate`)
   directly give `‖Imin (minorArcs N) N - Cmin (minorArcs N) N / logN N‖ ≤ (1/32) * 𝔖(N) * N / logN N`.
-/

open scoped BigOperators
open Complex Classical Filter

noncomputable section

namespace Goldbach.VminLowerBound

/-- Elementary bound `0 ≤ vonMangoldt n`. -/
private lemma vonMangoldt_nonneg' (n : ℕ) : 0 ≤ vonMangoldt n := by
  unfold vonMangoldt
  by_cases h1 : n ≤ 1
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (Nat.minFac_pos n))
    · exact le_rfl

/-- Elementary bound `vonMangoldt n ≤ logN N` for `n ≤ N` (`1 ≤ N`). -/
private lemma vonMangoldt_le_logN {N n : ℕ} (hN : 1 ≤ N) (hn : n ≤ N) :
    vonMangoldt n ≤ logN N := by
  unfold vonMangoldt logN
  by_cases h1 : n ≤ 1
  · simp only [h1, ↓reduceIte]
    exact Real.log_nonneg (by exact_mod_cast hN)
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact Real.log_le_log (by exact_mod_cast Nat.minFac_pos n)
        (by exact_mod_cast le_trans (Nat.minFac_le (by omega)) hn)
    · exact Real.log_nonneg (by exact_mod_cast hN)

/-- If `¬ IsPrimePow n`, then `vonMangoldt n = 0`. -/
private lemma vonMangoldt_eq_zero_of_not_isPrimePow {n : ℕ} (h : ¬ IsPrimePow n) :
    vonMangoldt n = 0 := by
  unfold vonMangoldt
  by_cases h1 : n ≤ 1
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    split_ifs with h2
    · exfalso
      obtain ⟨k, hk, hpk⟩ := h2
      have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
      exact h ((isPrimePow_nat_iff n).mpr ⟨n.minFac, k, hp, hk, hpk⟩)
    · rfl

/-- Upper bound on the count of non-prime proper prime powers `n ≤ N`:
`#{n ≤ N | IsPrimePow n ∧ ¬ n.Prime} ≤ (Nat.sqrt N + 1) * (Nat.log 2 N + 1)`. -/
private lemma card_proper_primePow_le (N : ℕ) :
    ((Finset.range (N + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card ≤
      (Nat.sqrt N + 1) * (Nat.log 2 N + 1) := by
  let S := (Finset.range (N + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
  let B := Finset.range (Nat.sqrt N + 1) ×ˢ Finset.range (Nat.log 2 N + 1)
  have hsub : S ⊆ B.image (fun pk => pk.1 ^ pk.2) := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnN, hpp, hnotp⟩ := hn
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hk_pos, hpk⟩ := hpp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      simp only [pow_one] at hpk
      exact hnotp (hpk ▸ hp)
    have hp_le : p ≤ Nat.sqrt N := by
      rw [Nat.le_sqrt]
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        _ = n := hpk
        _ ≤ N := by omega
    have hk_le : k ≤ Nat.log 2 N := by
      have h2k : 2 ^ k ≤ N := calc
        2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        _ = n := hpk
        _ ≤ N := by omega
      exact Nat.le_log_of_pow_le (by norm_num) h2k
    exact Finset.mem_image.mpr ⟨(p, k),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
      hpk⟩
  calc S.card ≤ (B.image (fun pk => pk.1 ^ pk.2)).card := Finset.card_le_card hsub
    _ ≤ B.card := Finset.card_image_le
    _ = (Nat.sqrt N + 1) * (Nat.log 2 N + 1) := by simp [B]

/-- Lower bound on the full-circle difference `(mainI N - C N / logN N).re`. -/
lemma mainI_sub_C_div_logN_re_ge (N : ℕ) (hN : 3 ≤ N) :
    -((Nat.sqrt N + 1 : ℝ) * (Nat.log 2 N + 1 : ℝ) * logN N) ≤
      (mainI N - C N / (logN N : ℂ)).re := by
  have hLpos : 0 < logN N := logN_pos N (by omega)
  have hmain_re : (mainI N).re =
      ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        (if m + n = N then vonMangoldt m * (if n.Prime then (1 : ℝ) else 0) else 0) := by
    rw [mainI_eq N, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  have hC_re : (C N / (logN N : ℂ)).re =
      ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        (if m + n = N then vonMangoldt m * (vonMangoldt n / logN N) else 0) := by
    rw [C_eq_convolution N, Finset.sum_div, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_div, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs
    · have : ((vonMangoldt m : ℂ) * (vonMangoldt n : ℂ) / (logN N : ℂ)) =
          ((vonMangoldt m * (vonMangoldt n / logN N) : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.ofReal_re]
    · simp
  have hdiff_re : (mainI N - C N / (logN N : ℂ)).re =
      ∑ n ∈ Finset.range (N + 1),
        vonMangoldt (N - n) * ((if n.Prime then (1 : ℝ) else 0) - vonMangoldt n / logN N) := by
    rw [Complex.sub_re, hmain_re, hC_re, ← Finset.sum_sub_distrib]
    trans ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
        (if m + n = N then vonMangoldt m * ((if n.Prime then (1 : ℝ) else 0) - vonMangoldt n / logN N) else 0)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> ring
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      rw [Finset.sum_eq_single (N - n)]
      · simp [Nat.sub_add_cancel hnN]
      · intro m _ hm
        have : m + n ≠ N := by omega
        simp [this]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hdiff_re]
  -- Split into prime powers (non-prime) and everything else (which is ≥ 0).
  let S := (Finset.range (N + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
  have hterm_ge : ∀ n ∈ Finset.range (N + 1),
      (if n ∈ S then -logN N else 0) ≤
        vonMangoldt (N - n) * ((if n.Prime then (1 : ℝ) else 0) - vonMangoldt n / logN N) := by
    intro n hn
    have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hvm_nn : 0 ≤ vonMangoldt (N - n) := vonMangoldt_nonneg' (N - n)
    by_cases hp : n.Prime
    · have hnotS : n ∉ S := by simp [S, hp]
      rw [if_neg hnotS, if_pos hp]
      have hle : vonMangoldt n / logN N ≤ 1 :=
        (div_le_one hLpos).mpr (vonMangoldt_le_logN (by omega) hnN)
      exact mul_nonneg hvm_nn (by linarith)
    · rw [if_neg hp, zero_sub]
      by_cases hpp : IsPrimePow n
      · have hinS : n ∈ S := Finset.mem_filter.mpr ⟨hn, hpp, hp⟩
        rw [if_pos hinS]
        have h1 : vonMangoldt (N - n) ≤ logN N := vonMangoldt_le_logN (by omega) (Nat.sub_le N n)
        have h2 : vonMangoldt n / logN N ≤ 1 :=
          (div_le_one hLpos).mpr (vonMangoldt_le_logN (by omega) hnN)
        have h3 : vonMangoldt (N - n) * (vonMangoldt n / logN N) ≤ logN N * 1 :=
          mul_le_mul h1 h2 (div_nonneg (vonMangoldt_nonneg' n) hLpos.le) hLpos.le
        linarith
      · have hnotS : n ∉ S := by simp [S, hpp]
        rw [if_neg hnotS]
        have h0 : vonMangoldt n = 0 := vonMangoldt_eq_zero_of_not_isPrimePow hpp
        simp [h0]
  have hsum_ge := Finset.sum_le_sum hterm_ge
  have hlhs_eq : ∑ n ∈ Finset.range (N + 1), (if n ∈ S then -logN N else 0) =
      -(S.card : ℝ) * logN N := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (N + 1)).filter (fun n => n ∈ S) = S := by
      ext n; simp [S]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hlhs_eq] at hsum_ge
  have hcard : (S.card : ℝ) ≤ (Nat.sqrt N + 1 : ℝ) * (Nat.log 2 N + 1 : ℝ) := by
    exact_mod_cast card_proper_primePow_le N
  have hmul : (S.card : ℝ) * logN N ≤ (Nat.sqrt N + 1 : ℝ) * (Nat.log 2 N + 1 : ℝ) * logN N :=
    mul_le_mul_of_nonneg_right hcard hLpos.le
  linarith

/-- `(√N + 1) * (log₂ N + 1) * (log N)^2 / N → 0` as `N → ∞`. -/
private lemma sqrt_mul_log_cubed_div_tendsto :
    Tendsto (fun N : ℕ => ((Nat.sqrt N + 1 : ℝ) * (Nat.log 2 N + 1 : ℝ) * logN N) / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  -- Use `Real.tendsto_pow_log_div_rpow_atTop` or elementary `log x ≤ 4 * x^(1/8)`!
  have htop : Tendsto (fun N : ℕ => (4096 : ℝ) * ((N : ℝ) ^ (-(1 / 8 : ℝ)))) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (-(1 / 8 : ℝ))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    simpa using (h1.comp tendsto_natCast_atTop_atTop).const_mul (4096 : ℝ)
  refine squeeze_zero_norm' ?_ htop
  filter_upwards [Filter.eventually_ge_atTop 16] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hLpos : 0 < logN N := logN_pos N (by omega)
  rw [Real.norm_of_nonneg (by positivity), div_div_eq_mul_div]
  have hsqrt : (Nat.sqrt N : ℝ) + 1 ≤ 2 * (N : ℝ) ^ ((1 / 2 : ℝ)) := by
    have h1 : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) hNpos.le, sq]
      exact_mod_cast Nat.sqrt_le N
    have h2 : Real.sqrt (N : ℝ) = (N : ℝ) ^ ((1 / 2 : ℝ)) := Real.sqrt_eq_rpow (N : ℝ)
    have h3 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 / 2 : ℝ)) := Real.one_le_rpow hN1 (by norm_num)
    linarith
  have hlog_le : logN N ≤ 8 * (N : ℝ) ^ ((1 / 8 : ℝ)) := by
    have h1 : Real.log ((N : ℝ) ^ ((1 / 8 : ℝ))) ≤ (N : ℝ) ^ ((1 / 8 : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos _)
    rw [Real.log_rpow hNpos] at h1
    unfold logN; linarith
  have hlog2_le : (Nat.log 2 N : ℝ) + 1 ≤ 4 * logN N := by
    have h2pow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have hlog2 : (Nat.log 2 N : ℝ) * Real.log 2 ≤ logN N := by
      have := Real.log_le_log (by positivity) h2pow
      rwa [Real.log_pow] at this
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
      have : (2 : ℝ) > Real.exp (1 / 2) := by
        have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        nlinarith [Real.exp_pos (1 / 2)]
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) this
    have hL_ge1 : 1 ≤ logN N := by
      have he16 : Real.exp 1 ≤ (16 : ℝ) := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
      have h16N : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      simpa [logN, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (le_trans he16 h16N)
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  have hnum : (Nat.sqrt N + 1 : ℝ) * (Nat.log 2 N + 1 : ℝ) * logN N * logN N ≤
      4096 * (N : ℝ) ^ ((7 / 8 : ℝ)) := by
    have h1 : (Nat.log 2 N + 1 : ℝ) * logN N * logN N ≤ 4 * (logN N) ^ 3 := by
      have hnn : 0 ≤ logN N * logN N := by positivity
      nlinarith
    have h2 : (logN N) ^ 3 ≤ 512 * (N : ℝ) ^ ((3 / 8 : ℝ)) := by
      have hpow : (logN N) ^ 3 ≤ (8 * (N : ℝ) ^ ((1 / 8 : ℝ))) ^ 3 :=
        pow_le_pow_left₀ hLpos.le hlog_le 3
      have h3 : (8 * (N : ℝ) ^ ((1 / 8 : ℝ))) ^ 3 = 512 * (N : ℝ) ^ ((3 / 8 : ℝ)) := by
        rw [mul_pow]
        have h4 : ((N : ℝ) ^ ((1 / 8 : ℝ))) ^ (3 : ℕ) = (N : ℝ) ^ ((3 / 8 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
        rw [h4]; norm_num
      linarith
    have hprod : (Nat.sqrt N + 1 : ℝ) * ((Nat.log 2 N + 1 : ℝ) * logN N * logN N) ≤
        (2 * (N : ℝ) ^ ((1 / 2 : ℝ))) * (2048 * (N : ℝ) ^ ((3 / 8 : ℝ))) :=
      mul_le_mul hsqrt (by linarith) (by positivity) (by positivity)
    have hrpow : (N : ℝ) ^ ((1 / 2 : ℝ)) * (N : ℝ) ^ ((3 / 8 : ℝ)) = (N : ℝ) ^ ((7 / 8 : ℝ)) := by
      rw [← Real.rpow_add hNpos]; norm_num
    nlinarith
  rw [div_le_iff₀ hNpos]
  have hrpow2 : (N : ℝ) ^ (-(1 / 8 : ℝ)) * (N : ℝ) = (N : ℝ) ^ ((7 / 8 : ℝ)) := by
    conv_lhs => arg 2; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hNpos]; norm_num
  linarith

/-- Unconditional lower bound on `Re(2 * Vmin (majorArcs N) N / logN N)` for sufficiently large
even `N`, without using `Vmin_31_perron_axiom`, `Vmin_11_o_of_NL`, or `Vmin_21_o_of_NL`. -/
theorem Vmin_majorArcs_re_lower_bound :
    ∀ᶠ N : ℕ in (Filter.atTop ⊓ Filter.principal {N : ℕ | Even N}),
      -(1 / 8 : ℝ) * (singularSeries N * (N : ℝ) / (logN N) ^ 2) ≤
        (2 * Vmin (majorArcs N) N / (logN N : ℂ)).re := by
  have hTPC : (0 : ℝ) < twinPrimeConst := twin_prime_constant_pos
  have hI : ∀ᶠ N : ℕ in (Filter.atTop ⊓ Filter.principal {N : ℕ | Even N}),
      ‖Imin (minorArcs N) N - ((singularSeries N * (N : ℝ) / logN N : ℝ) : ℂ)‖ ≤
        (1 / 64 : ℝ) * (singularSeries N * (N : ℝ) / logN N) :=
    Goldbach.MainTermSharp.Imin_rel_bound_eventually (1 / 64) (by norm_num)
  have hC : ∀ᶠ N : ℕ in (Filter.atTop ⊓ Filter.principal {N : ℕ | Even N}),
      ‖Cmin (minorArcs N) N - ((N : ℝ) * singularSeries N : ℝ)‖ / (N : ℝ) ≤
        (1 / 64 : ℝ) * (2 * twinPrimeConst) := by
    have hC0 : ∀ᶠ n : ℕ in Filter.atTop,
        ‖Cmin (minorArcs (2 * n)) (2 * n) - (((2 * n : ℕ) : ℝ) * singularSeries (2 * n) : ℂ)‖ /
          ((2 * n : ℕ) : ℝ) ≤ (1 / 64 : ℝ) * (2 * twinPrimeConst) :=
      Goldbach.MainTermSharp.Goldbach.MainTermSharp.Cmin_even_o.eventually
        (eventually_le_nhds (by positivity))
    rw [Filter.eventually_inf_principal]
    rw [Filter.eventually_atTop] at hC0 ⊢
    obtain ⟨M, hM⟩ := hC0
    refine ⟨2 * M, fun N hN hEven => ?_⟩
    obtain ⟨k, hk⟩ := hEven
    have hk2 : N = 2 * k := by omega
    rw [hk2]
    have hEq : (↑(↑(2 * k) * singularSeries (2 * k)) : ℂ) =
        (↑↑(2 * k) * ↑(singularSeries (2 * k))) := by push_cast; ring
    rw [hEq]
    exact hM k (by omega)
  have hTail : ∀ᶠ N : ℕ in Filter.atTop,
      ((Nat.sqrt N + 1 : ℝ) * (Nat.log 2 N + 1 : ℝ) * logN N) / ((N : ℝ) / logN N) ≤
        (1 / 64 : ℝ) * (2 * twinPrimeConst) :=
    sqrt_mul_log_cubed_div_tendsto.eventually (eventually_le_nhds (by positivity))
  have hTail' : ∀ᶠ N : ℕ in (Filter.atTop ⊓ Filter.principal {N : ℕ | Even N}),
      ((Nat.sqrt N + 1 : ℝ) * (Nat.log 2 N + 1 : ℝ) * logN N) / ((N : ℝ) / logN N) ≤
        (1 / 64 : ℝ) * (2 * twinPrimeConst) :=
    Filter.Eventually.filter_mono inf_le_left hTail
  have hbase : ∀ᶠ N : ℕ in (Filter.atTop ⊓ Filter.principal {N : ℕ | Even N}),
      3 ≤ N ∧ Even N := by
    rw [Filter.eventually_inf_principal]
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN hEv
    exact ⟨hN, hEv⟩
  filter_upwards [hI, hC, hTail', hbase] with N hIN hCN hTN ⟨hN3, hEv⟩
  have hN1 : 1 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := logN_pos N (by omega)
  have hLne : (logN N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLpos.ne'
  have hS : 2 * twinPrimeConst ≤ singularSeries N := singularSeries_ge_two_C2' N hEv
  -- Express Vmin (majorArcs N) N as (mainI - C/L) - (I_𝔐 - C_𝔐/L).
  have hV_eq : Vmin (majorArcs N) N =
      (mainI N - C N / (logN N : ℂ)) -
      (Imin (minorArcs N) N - Cmin (minorArcs N) N / (logN N : ℂ)) := by
    have h1 := mainI_eq_Imin_add N
    have h2 := C_eq_Cmin_add N
    have h3 := two_representations (majorArcs N) N hN1
    rw [h1, h2, h3]
    ring
  -- Bound ‖I_𝔐 - C_𝔐 / L‖ ≤ (1 / 32) * 𝔖(N) * N / L.
  have hV_maj : ‖Imin (minorArcs N) N - Cmin (minorArcs N) N / (logN N : ℂ)‖ ≤
      (1 / 32 : ℝ) * (singularSeries N * (N : ℝ) / logN N) := by
    have hdecomp : Imin (minorArcs N) N - Cmin (minorArcs N) N / (logN N : ℂ) =
        (Imin (minorArcs N) N - ((singularSeries N * (N : ℝ) / logN N : ℝ) : ℂ)) -
        (Cmin (minorArcs N) N - ((N : ℝ) * singularSeries N : ℝ)) / (logN N : ℂ) := by
      push_cast; field_simp [hLne]; ring
    rw [hdecomp]
    have hC_bd : ‖Cmin (minorArcs N) N - ((N : ℝ) * singularSeries N : ℝ)‖ ≤
        (1 / 64 : ℝ) * singularSeries N * (N : ℝ) := by
      have h1 : ‖Cmin (minorArcs N) N - ((N : ℝ) * singularSeries N : ℝ)‖ ≤
          (1 / 64 : ℝ) * (2 * twinPrimeConst) * (N : ℝ) := (div_le_iff₀ hNpos).mp hCN
      nlinarith
    have hC_div : ‖(Cmin (minorArcs N) N - ((N : ℝ) * singularSeries N : ℝ)) / (logN N : ℂ)‖ ≤
        (1 / 64 : ℝ) * (singularSeries N * (N : ℝ) / logN N) := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hLpos.le]
      calc ‖Cmin (minorArcs N) N - ((N : ℝ) * singularSeries N : ℝ)‖ / logN N
          ≤ ((1 / 64 : ℝ) * singularSeries N * (N : ℝ)) / logN N :=
            div_le_div_of_nonneg_right hC_bd hLpos.le
        _ = (1 / 64 : ℝ) * (singularSeries N * (N : ℝ) / logN N) := by ring
    calc ‖(Imin (minorArcs N) N - ((singularSeries N * (N : ℝ) / logN N : ℝ) : ℂ)) -
            (Cmin (minorArcs N) N - ((N : ℝ) * singularSeries N : ℝ)) / (logN N : ℂ)‖
        ≤ ‖Imin (minorArcs N) N - ((singularSeries N * (N : ℝ) / logN N : ℝ) : ℂ)‖ +
          ‖(Cmin (minorArcs N) N - ((N : ℝ) * singularSeries N : ℝ)) / (logN N : ℂ)‖ := norm_sub_le _ _
      _ ≤ (1 / 64 : ℝ) * (singularSeries N * (N : ℝ) / logN N) +
          (1 / 64 : ℝ) * (singularSeries N * (N : ℝ) / logN N) := add_le_add hIN hC_div
      _ = (1 / 32 : ℝ) * (singularSeries N * (N : ℝ) / logN N) := by ring
  -- Bound the full-circle prime-power error by (1 / 64) * 𝔖(N) * N / L.
  have hTail_bd : (Nat.sqrt N + 1 : ℝ) * (Nat.log 2 N + 1 : ℝ) * logN N ≤
      (1 / 64 : ℝ) * (singularSeries N * (N : ℝ) / logN N) := by
    have hNL : 0 < (N : ℝ) / logN N := div_pos hNpos hLpos
    have h1 := (div_le_iff₀ hNL).mp hTN
    have h2 : (1 / 64 : ℝ) * (2 * twinPrimeConst) * ((N : ℝ) / logN N) ≤
        (1 / 64 : ℝ) * singularSeries N * ((N : ℝ) / logN N) :=
      mul_le_mul_of_nonneg_right (by linarith) hNL.le
    calc (Nat.sqrt N + 1 : ℝ) * (Nat.log 2 N + 1 : ℝ) * logN N
        ≤ (1 / 64 : ℝ) * (2 * twinPrimeConst) * ((N : ℝ) / logN N) := h1
      _ ≤ (1 / 64 : ℝ) * singularSeries N * ((N : ℝ) / logN N) := h2
      _ = (1 / 64 : ℝ) * (singularSeries N * (N : ℝ) / logN N) := by ring
  -- Combine into Re(Vmin (majorArcs N) N) ≥ -(3 / 64) * 𝔖(N) * N / L ≥ -(1 / 16) * 𝔖(N) * N / L.
  have hV_re : -(1 / 16 : ℝ) * (singularSeries N * (N : ℝ) / logN N) ≤
      (Vmin (majorArcs N) N).re := by
    rw [hV_eq, Complex.sub_re]
    have h1 := mainI_sub_C_div_logN_re_ge N hN3
    have h2 : (Imin (minorArcs N) N - Cmin (minorArcs N) N / (logN N : ℂ)).re ≤
        ‖Imin (minorArcs N) N - Cmin (minorArcs N) N / (logN N : ℂ)‖ := Complex.re_le_norm _
    have hSpos : 0 ≤ singularSeries N := by linarith
    have hSnn : 0 ≤ singularSeries N * (N : ℝ) / logN N := by positivity
    linarith
  -- Multiply by 2 / logN N.
  have hmul_re : (2 * Vmin (majorArcs N) N / (logN N : ℂ)).re =
      2 * (Vmin (majorArcs N) N).re / logN N := by
    have : 2 * Vmin (majorArcs N) N / (logN N : ℂ) =
        ((2 / logN N : ℝ) : ℂ) * Vmin (majorArcs N) N := by push_cast; ring
    rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [hmul_re]
  calc -(1 / 8 : ℝ) * (singularSeries N * (N : ℝ) / (logN N) ^ 2)
      = 2 * (-(1 / 16 : ℝ) * (singularSeries N * (N : ℝ) / logN N)) / logN N := by
        field_simp [hLpos.ne']; ring
    _ ≤ 2 * (Vmin (majorArcs N) N).re / logN N :=
        div_le_div_of_nonneg_right (by linarith) hLpos.le

end Goldbach.VminLowerBound
