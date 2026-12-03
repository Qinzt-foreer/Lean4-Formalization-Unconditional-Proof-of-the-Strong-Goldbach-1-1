import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# Upper bound for the Mertens Euler product

The logarithm-weighted sum of reciprocal primes is bounded using prime powers
dividing a factorial and the Chebyshev upper bound. Discrete partial summation
gives the bound on the sum of reciprocal primes. Taking logs then controls the
Euler product.
-/

open scoped BigOperators

noncomputable section

private lemma prod_prime_pow_dvd_of_forall {s : Finset ℕ} {f : ℕ → ℕ} {K : ℕ}
    (hp : ∀ p ∈ s, Nat.Prime p) (hdvd : ∀ p ∈ s, p ^ f p ∣ K) :
    (∏ p ∈ s, p ^ f p) ∣ K := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime : Nat.Prime a := hp a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, Nat.Prime p := fun p hp' => hp p (Finset.mem_insert_of_mem hp')
    have hs_dvd : ∀ p ∈ s, p ^ f p ∣ K := fun p hp' => hdvd p (Finset.mem_insert_of_mem hp')
    have hcop : Nat.Coprime (a ^ f a) (∏ p ∈ s, p ^ f p) := by
      refine Nat.Coprime.prod_right (fun p hp' => ?_)
      have hne : a ≠ p := fun h => ha (h ▸ hp')
      have hcop_ap : Nat.Coprime a p := (Nat.coprime_primes ha_prime (hs_prime p hp')).mpr hne
      exact (hcop_ap.pow_left (f a)).pow_right (f p)
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s)) (ih hs_prime hs_dvd)

private lemma chebyshev_theta_le (n : ℕ) :
    (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ)) ≤
      (n : ℝ) * Real.log 4 := by
  have heq : (Finset.range (n + 1)).filter Nat.Prime = Nat.primesLE n := by
    ext p
    simp [Nat.mem_primesLE]
  rw [heq, ← Chebyshev.theta_eq_sum_primesLE_log, mul_comm]
  exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)

private lemma prime_pow_div_dvd_factorial (p n : ℕ) :
    p ^ (n / p) ∣ n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.succ_div]
    split_ifs with hdvd
    · rw [pow_add, pow_one, mul_comm (p ^ (k / p)) p]
      exact Nat.mul_dvd_mul hdvd ih
    · rw [add_zero]
      exact dvd_mul_of_dvd_right ih (k + 1)

/-- Mertens' first theorem (upper bound): `∑_{p ≤ n} (log p) / p ≤ log n + log 4`. -/
private def mertensS (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

private lemma mertensS_le (n : ℕ) (hn : 1 ≤ n) :
    mertensS n ≤ Real.log (n : ℝ) + Real.log 4 := by
  have hprod_dvd : (∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p ^ (n / p)) ∣ n.factorial :=
    prod_prime_pow_dvd_of_forall
      (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun p hp => prime_pow_div_dvd_factorial p n)
  have hprod_le : (∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p ^ (n / p)) ≤ n ^ n :=
    le_trans (Nat.le_of_dvd (Nat.factorial_pos n) hprod_dvd) (Nat.factorial_le_pow n)
  have hprod_pos : (0 : ℝ) <
      ((∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p ^ (n / p) : ℕ) : ℝ) := by
    have : 0 < ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p ^ (n / p) :=
      Finset.prod_pos (fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _)
    exact_mod_cast this
  have hlog_le : (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
      ((n / p : ℕ) : ℝ) * Real.log (p : ℝ)) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    have hlog_eq : (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
        ((n / p : ℕ) : ℝ) * Real.log (p : ℝ)) =
        Real.log ((∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p ^ (n / p) : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      · refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [Nat.cast_pow, Real.log_pow]
      · intro p hp
        exact_mod_cast (pow_ne_zero (n / p) (Finset.mem_filter.mp hp).2.ne_zero)
    rw [hlog_eq]
    calc Real.log ((∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p ^ (n / p) : ℕ) : ℝ)
        ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log hprod_pos (by exact_mod_cast hprod_le)
      _ = (n : ℝ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) n
  have hlow : (n : ℝ) * mertensS n -
      (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ)) ≤
      ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    unfold mertensS
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun p hp => ?_)
    have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
    have hdiv_ge : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
      have hlt : n < (n / p + 1) * p := by
        have := Nat.div_add_mod n p
        have := Nat.mod_lt n hp_prime.pos
        nlinarith
      have hcast : (n : ℝ) ≤ (((n / p : ℕ) : ℝ) + 1) * (p : ℝ) := by
        exact_mod_cast (le_of_lt hlt)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hdiv_ge hlogp_nn
    have heq : ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) =
        (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) := by ring
    linarith
  have htheta := chebyshev_theta_le n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcomb : (n : ℝ) * mertensS n ≤ (n : ℝ) * (Real.log (n : ℝ) + Real.log 4) := by linarith
  exact (mul_le_mul_iff_right₀ hn_pos).mp hcomb

private lemma mertensS_diff (k : ℕ) (hk : 2 ≤ k) :
    mertensS k - mertensS (k - 1) =
      if Nat.Prime k then Real.log (k : ℝ) / (k : ℝ) else 0 := by
  unfold mertensS
  have hr : Finset.range (k + 1) = insert k (Finset.range k) := Finset.range_add_one
  have hk1 : k - 1 + 1 = k := by omega
  rw [hk1, hr, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.sum_insert (by simp)]
    ring
  · ring

private lemma abel_sum_inv_primes (n : ℕ) (hn : 2 ≤ n) :
    (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      mertensS n / Real.log (n : ℝ) +
      ∑ k ∈ Finset.Icc 2 (n - 1), mertensS k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
  -- First express LHS as `∑_{k=2}^n (S(k) - S(k-1)) / log k`
  have hstep : (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      ∑ k ∈ Finset.Icc 2 n, (mertensS k - mertensS (k - 1)) / Real.log (k : ℝ) := by
    have hfilt : (Finset.range (n + 1)).filter Nat.Prime = (Finset.Icc 2 n).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.two_le, by omega⟩, hp⟩
      · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨by omega, hp⟩
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [mertensS_diff k hk2]
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
    split_ifs with hp
    · field_simp [hlog_pos.ne']
    · simp
  rw [hstep]
  clear hstep
  -- Now prove the Abel summation identity by induction on `n ≥ 2`
  induction n, hn using Nat.le_induction with
  | base =>
    have hS1 : mertensS 1 = 0 := by
      unfold mertensS
      have : (Finset.range 2).filter Nat.Prime = ∅ := by decide
      rw [this, Finset.sum_empty]
    simp [hS1]
  | succ m hm ih =>
    have hIcc1 : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext x; simp [Finset.mem_Icc]; omega
    rw [hIcc1, Finset.sum_insert (by simp [Finset.mem_Icc]), ih]
    have hsub1 : m + 1 - 1 = m := by omega
    rw [hsub1]
    have hIcc2 : Finset.Icc 2 m = insert m (Finset.Icc 2 (m - 1)) := by
      ext x; simp [Finset.mem_Icc]; omega
    rw [hIcc2, Finset.sum_insert (by simp [Finset.mem_Icc]; omega)]
    have hsub2 : m - 1 + 1 = m := by omega
    ring

private lemma sum_Icc_telescope (f : ℕ → ℝ) (n : ℕ) (hn : 2 ≤ n) :
    (∑ k ∈ Finset.Icc 2 (n - 1), (f (k + 1) - f k)) = f n - f 2 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    have hIcc : Finset.Icc 2 m = insert m (Finset.Icc 2 (m - 1)) := by
      ext x; simp [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc]; omega), ih]
    ring

/-- Mertens' second theorem (upper bound): `∑_{p ≤ n} 1/p ≤ log(log n) + (3 - log(log 2))`. -/
private lemma sum_inv_primes_le (n : ℕ) (hn : 2 ≤ n) :
    (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      Real.log (Real.log (n : ℝ)) + (3 - Real.log (Real.log 2)) := by
  rw [abel_sum_inv_primes n hn]
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfirst : mertensS n / Real.log (n : ℝ) ≤ 1 + Real.log 4 / Real.log (n : ℝ) := by
    have hSn := mertensS_le n (by omega)
    calc mertensS n / Real.log (n : ℝ)
        ≤ (Real.log (n : ℝ) + Real.log 4) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right hSn hlogn_pos.le
      _ = 1 + Real.log 4 / Real.log (n : ℝ) := by field_simp [hlogn_pos.ne']
  have hsum_le : (∑ k ∈ Finset.Icc 2 (n - 1),
        mertensS k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) ≤
      (Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2)) +
      Real.log 4 * (1 / Real.log 2 - 1 / Real.log (n : ℝ)) := by
    have hterm : ∀ k ∈ Finset.Icc 2 (n - 1),
        mertensS k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
        (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
        Real.log 4 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
      have hlogk1 : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < k + 1 by omega))
      have hlog_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k)
      have hdiff_nn : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
        have := one_div_le_one_div_of_le hlogk hlog_le
        linarith
      have hSk := mertensS_le k (by omega)
      have h1 := mul_le_mul_of_nonneg_right hSk hdiff_nn
      have hratio_pos : 0 < Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := div_pos hlogk hlogk1
      have hlog_ineq := Real.log_le_sub_one_of_pos hratio_pos
      rw [Real.log_div hlogk.ne' hlogk1.ne'] at hlog_ineq
      have halg : Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
          1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := by
        field_simp [hlogk.ne', hlogk1.ne']
      linarith
    calc ∑ k ∈ Finset.Icc 2 (n - 1),
          mertensS k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))
        ≤ ∑ k ∈ Finset.Icc 2 (n - 1),
          ((Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
          Real.log 4 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) :=
            Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.Icc 2 (n - 1),
            (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)))) +
          Real.log 4 * (∑ k ∈ Finset.Icc 2 (n - 1),
            (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2)) +
          Real.log 4 * (1 / Real.log 2 - 1 / Real.log (n : ℝ)) := by
            have ht1 := sum_Icc_telescope (fun k => Real.log (Real.log (k : ℝ))) n hn
            have ht2 := sum_Icc_telescope (fun k => -(1 / Real.log (k : ℝ))) n hn
            have ht2' : (∑ k ∈ Finset.Icc 2 (n - 1),
                (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) =
                1 / Real.log 2 - 1 / Real.log (n : ℝ) := by
              have hcongr : (∑ k ∈ Finset.Icc 2 (n - 1),
                  (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) =
                  ∑ k ∈ Finset.Icc 2 (n - 1),
                  (-(1 / Real.log ((k + 1 : ℕ) : ℝ)) - -(1 / Real.log (k : ℝ))) :=
                Finset.sum_congr rfl (fun _ _ => by ring)
              rw [hcongr, ht2]
              norm_num; ring
            have ht1' : (∑ k ∈ Finset.Icc 2 (n - 1),
                (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)))) =
                Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2) := by
              simpa using ht1
            rw [ht1', ht2']
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hcancel : Real.log 4 * (1 / Real.log 2 - 1 / Real.log (n : ℝ)) +
      Real.log 4 / Real.log (n : ℝ) = 2 := by
    rw [hlog4_eq]
    field_simp [hlog2_pos.ne', hlogn_pos.ne']
    ring
  linarith

/-- The upper-bound form of Mertens' third theorem for the prime Euler product. -/
theorem mertens_third_theorem :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹) ≤
        C * Real.log (n : ℝ) := by
  let B : ℝ := ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 2
  have hsummable : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  refine ⟨Real.exp ((3 - Real.log (Real.log 2)) + 2 * B), Real.exp_pos _, fun n hn => ?_⟩
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hfac_pos : ∀ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
      0 < (1 - 1 / (p : ℝ))⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have hdiv : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    exact inv_pos.mpr (by linarith)
  have hprod_pos : 0 < ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹ :=
    Finset.prod_pos hfac_pos
  have hlog_bound : Real.log (∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹) ≤
      ((3 - Real.log (Real.log 2)) + 2 * B) + Real.log (Real.log (n : ℝ)) := by
    rw [Real.log_prod (fun p hp => (hfac_pos p hp).ne')]
    have hterm : ∀ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
        Real.log ((1 - 1 / (p : ℝ))⁻¹) ≤ 1 / (p : ℝ) + 2 * (1 / (p : ℝ) ^ 2) := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have hdiv : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      have h1p : (1 : ℝ) / 2 ≤ 1 - 1 / (p : ℝ) := by linarith
      have h1 := Real.log_le_sub_one_of_pos (hfac_pos p hp)
      have heq : (1 - 1 / (p : ℝ))⁻¹ - 1 =
          1 / (p : ℝ) + (1 / (p : ℝ) ^ 2) / (1 - 1 / (p : ℝ)) := by
        have hne1 : 1 - 1 / (p : ℝ) ≠ 0 := by linarith
        have hnep : (p : ℝ) ≠ 0 := by linarith
        have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hne1, hnep, hp1]
        ring
      have h2 : (1 / (p : ℝ) ^ 2) / (1 - 1 / (p : ℝ)) ≤ (1 / (p : ℝ) ^ 2) / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) h1p
      linarith
    have hsq_sum : (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) ^ 2) ≤ B :=
      hsummable.sum_le_tsum _ (fun _ _ => by positivity)
    have hinv_sum := sum_inv_primes_le n hn
    calc ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log ((1 - 1 / (p : ℝ))⁻¹)
        ≤ ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 / (p : ℝ) + 2 * (1 / (p : ℝ) ^ 2)) :=
          Finset.sum_le_sum hterm
      _ = (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
          2 * (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (Real.log (Real.log (n : ℝ)) + (3 - Real.log (Real.log 2))) + 2 * B := by linarith
      _ = ((3 - Real.log (Real.log 2)) + 2 * B) + Real.log (Real.log (n : ℝ)) := by ring
  calc ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹
      = Real.exp (Real.log (∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹)) :=
        (Real.exp_log hprod_pos).symm
    _ ≤ Real.exp (((3 - Real.log (Real.log 2)) + 2 * B) + Real.log (Real.log (n : ℝ))) :=
        Real.exp_le_exp.mpr hlog_bound
    _ = Real.exp ((3 - Real.log (Real.log 2)) + 2 * B) * Real.exp (Real.log (Real.log (n : ℝ))) :=
        Real.exp_add _ _
    _ = Real.exp ((3 - Real.log (Real.log 2)) + 2 * B) * Real.log (n : ℝ) := by
        rw [Real.exp_log hlogn_pos]
