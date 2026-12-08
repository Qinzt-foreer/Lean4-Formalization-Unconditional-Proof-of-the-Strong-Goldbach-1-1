import Goldbach.PerronTypeIReduction

/-!
# §2gg19e — 论文 Prop 18.4b 的**两格**包络与 `smoothCoeff_o` 的完全对接

`§2gg19c` 把论文 Prop 18.4b 的显式包络
`prop184bEnvelope c C A B N = C · (L^A · N^{1−δ_c(N)} + L^B · |M₁(U)|)`（`L = logN N`）
接进了 `smoothCoeff_o` 链，但它只处理**单格**形式：`zeroResidueCoeff` 那一格在 §2gg19c 里是靠
一个额外的假设 `hzt` 直接塞进包络的 `L^B` 项的。本节消掉这个多余假设。

链（全部为已证定理，无新 `axiom`、无新 hypothesis）：

1. `exists_zeroResidue_le_envelope`：§2q 的 `zeroResidue_paperShape_unconditional`（无条件，
   常数是 `log 2`）给出 `‖zeroResidueCoeff N‖ ≤ prop184bEnvelope c 1 1 1 N`——即留数那一格
   **本身**就有 18.4b 形状，指数为 `(A,B) = (1,1)`，常数 `C₀ = log 2 ≤ 1`。
2. `envelope_mono_A/B/C` + `envelope_add`：包络对 `(C,A,B)` 单调，且两格可加。
3. `prop184bPointwise_of_paperEpsilonSmoothEnvelope`：ε-光滑层的 18.4b 点态界（只含 `paperEpsilonSmooth`
   一格）与第 1 步合成，得到 `smoothDiffCoeff = paperEpsilonSmooth + zeroResidueCoeff` 的**两格**
   18.4b 点态界，常数 `C₀ + C₁`、指数 `(max A₁ A₀, max B₁ 1)`。
4. `paperEpsilonSmoothEnvelope_of_prop184bPointwise`：第 3 步经 §2gg19c 的
   `smoothCoeff_o_of_prop184bPointwise` 落到 `prop184bPointwiseEnvelope`——这就是 §2gg19c 当年
   额外要求 `hzt` 的那条点态界，现在它是**推论**。
5. `Vmin_31_perron_stmt_of_paperEpsilonSmoothEnvelope`：因此 `Vmin_31_perron_axiom` 的语句只依赖
   **一条**假设——论文 Prop 18.4b 对 ε-光滑层本身的点态界。

未消去的公理：`Vmin_11_o_of_NL`、`Vmin_21_o_of_NL`、`pnt_effective` 等照旧；本节不引入任何新公理，
也不声称 `paperEpsilonSmooth` 的 18.4b 界已被证明（那是论文 Prop 18.4b 的内容，仍是假设）。
-/

open scoped BigOperators Topology
open Complex Filter Classical MeasureTheory

noncomputable section

namespace Goldbach.TypeIReduction.T31e

/-- envelope 的括号内基项非负（`positivity` 认不出 `Real.rpow` 的那一格）。 -/
private lemma env_base_nonneg (c : ℝ) (A B : ℕ) (N : ℕ) :
    0 ≤ (logN N) ^ A * (N : ℝ) ^ (1 - vkDeltaN c N)
      + (logN N) ^ B * |M1U (paramP N)| :=
  add_nonneg
    (mul_nonneg (pow_nonneg (log_nat_nonneg N) A)
      (Real.rpow_nonneg (Nat.cast_nonneg N) _))
    (mul_nonneg (pow_nonneg (log_nat_nonneg N) B) (abs_nonneg _))

/-- `prop184bEnvelope`（§2gg19c）对第一格指数 `A` 单调（需要 `L = logN N ≥ 1`、`C ≥ 0`）。 -/
private lemma envelope_mono_A (c : ℝ) (C : ℝ) (hC : 0 ≤ C) (A B : ℕ) {A' : ℕ} (hAA' : A ≤ A')
    {N : ℕ} (hL : (1 : ℝ) ≤ logN N) :
    prop184bEnvelope c C A B N ≤ prop184bEnvelope c C A' B N := by
  have hX : 0 ≤ (N : ℝ) ^ (1 - vkDeltaN c N) :=
    Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hpow : (logN N) ^ A ≤ (logN N) ^ A' := pow_le_pow_right₀ hL hAA'
  have h1 : (logN N) ^ A * (N : ℝ) ^ (1 - vkDeltaN c N)
      ≤ (logN N) ^ A' * (N : ℝ) ^ (1 - vkDeltaN c N) :=
    mul_le_mul_of_nonneg_right hpow hX
  have h2 : (logN N) ^ A * (N : ℝ) ^ (1 - vkDeltaN c N)
      + (logN N) ^ B * |M1U (paramP N)|
      ≤ (logN N) ^ A' * (N : ℝ) ^ (1 - vkDeltaN c N)
      + (logN N) ^ B * |M1U (paramP N)| := add_le_add_left h1 _
  unfold prop184bEnvelope
  exact mul_le_mul_of_nonneg_left h2 hC

/-- `prop184bEnvelope` 对第二格指数 `B` 单调。 -/
private lemma envelope_mono_B (c : ℝ) (C : ℝ) (hC : 0 ≤ C) (A B : ℕ) {B' : ℕ} (hBB' : B ≤ B')
    {N : ℕ} (hL : (1 : ℝ) ≤ logN N) :
    prop184bEnvelope c C A B N ≤ prop184bEnvelope c C A B' N := by
  have hpow : (logN N) ^ B ≤ (logN N) ^ B' := pow_le_pow_right₀ hL hBB'
  have h1 : (logN N) ^ B * |M1U (paramP N)|
      ≤ (logN N) ^ B' * |M1U (paramP N)| :=
    mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
  have h2 : (logN N) ^ A * (N : ℝ) ^ (1 - vkDeltaN c N)
      + (logN N) ^ B * |M1U (paramP N)|
      ≤ (logN N) ^ A * (N : ℝ) ^ (1 - vkDeltaN c N)
      + (logN N) ^ B' * |M1U (paramP N)| := add_le_add_right h1 _
  unfold prop184bEnvelope
  exact mul_le_mul_of_nonneg_left h2 hC

/-- `prop184bEnvelope` 对常数 `C` 单调。 -/
private lemma envelope_mono_C (c : ℝ) (C C' : ℝ) (hC : 0 ≤ C) (hCC' : C ≤ C') (A B : ℕ)
    {N : ℕ} :
    prop184bEnvelope c C A B N ≤ prop184bEnvelope c C' A B N := by
  unfold prop184bEnvelope
  exact mul_le_mul_of_nonneg_right hCC' (env_base_nonneg c A B N)

/-- `y ≤ x + y`（本快照里 `le_add_of_nonneg_right` 只给 `y ≤ y + x`）。 -/
private lemma le_add_self_left (x y : ℝ) (hx : 0 ≤ x) : y ≤ x + y := by
  have h : y ≤ y + x := le_add_of_nonneg_right hx
  linarith

/-- 两个 envelope 相加等于 envelope 的和常数。 -/
private lemma envelope_add (c : ℝ) (C D : ℝ) (A B : ℕ) (N : ℕ) :
    prop184bEnvelope c C A B N + prop184bEnvelope c D A B N
      = prop184bEnvelope c (C + D) A B N := by
  unfold prop184bEnvelope
  ring

/-- **零点层的 envelope 形式（§2gg19e 关键引理）**：无条件定理
    `zeroResidue_paperShape_unconditional` 给出的
    `C·L^C·N·e^{−c·deltaFac L}` 与 `prop184bEnvelope` 的**第一格逐字相同**，
    因为 `N·e^{−c·deltaFac (logN N)} = N^{1−vkDeltaN c N}`
    （§2gg19c 的 `rpow_one_sub_vkDeltaN_eq` + `vkCore_eq_deltaFac_logN`）。
    所以零点层不需要作为缺口被假设。 -/
theorem exists_zeroResidue_le_envelope (c : ℝ) (hc : 0 < c) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ A₀ : ℕ, ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ 2 * (N : ℝ) →
      ‖zeroResidueCoeff N M‖ ≤ prop184bEnvelope c C₀ A₀ 0 N := by
  obtain ⟨C₀, hC₀, hz⟩ := zeroResidue_paperShape_unconditional c
  refine ⟨C₀, hC₀, Nat.ceil C₀, ?_⟩
  filter_upwards [hz, eventually_logN_ge 1, eventually_ge_atTop 1] with N hz hL hN
  intro M hM2 hMle
  have hceil : (C₀ : ℝ) ≤ (Nat.ceil C₀ : ℝ) := Nat.le_ceil C₀
  have hR : (logN N : ℝ) ^ C₀ ≤ (logN N : ℝ) ^ (Nat.ceil C₀ : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL hceil
  rw [Real.rpow_natCast] at hR
  have hX0 : 0 ≤ (N : ℝ) * Real.exp (-(c * deltaFac (logN N))) := by positivity
  have hkey : (N : ℝ) * Real.exp (-(c * deltaFac (logN N)))
      = (N : ℝ) ^ (1 - vkDeltaN c N) := by
    rw [← vkCore_eq_deltaFac_logN N, ← rpow_one_sub_vkDeltaN_eq c hN]
  refine le_trans (hz M hM2 hMle) ?_
  calc C₀ * (logN N) ^ C₀ * ((N : ℝ) * Real.exp (-(c * deltaFac (logN N))))
      ≤ C₀ * ((logN N) ^ (Nat.ceil C₀)
          * ((N : ℝ) * Real.exp (-(c * deltaFac (logN N))))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hR hX0) hC₀.le
    _ ≤ C₀ * ((logN N) ^ (Nat.ceil C₀) * (N : ℝ) ^ (1 - vkDeltaN c N)
          + (logN N) ^ 0 * |M1U (paramP N)|) := by
          refine mul_le_mul_of_nonneg_left ?_ hC₀.le
          rw [hkey]
          exact le_add_of_nonneg_right (by positivity)
    _ = prop184bEnvelope c C₀ (Nat.ceil C₀) 0 N := by
          unfold prop184bEnvelope
          rfl

/-- 区间 `j ∈ Icc (2 − N) N` 对应的 `M = ((N:ℤ)+j).toNat` 落在零点层定理允许的 `[2, 2N]` 里。 -/
private lemma toNat_range {N : ℕ} (hN : 2 ≤ N) {j : ℤ}
    (hj : j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)) :
    (2 : ℕ) ≤ (((N : ℤ) + j).toNat)
      ∧ ((((N : ℤ) + j).toNat : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
  classical
  have hlo : (2 : ℤ) ≤ (N : ℤ) + j := by
    have := (Finset.mem_Icc.mp hj).1
    linarith
  have hhi : (N : ℤ) + j ≤ 2 * (N : ℤ) := by
    have := (Finset.mem_Icc.mp hj).2
    linarith
  have h0 : (0 : ℤ) ≤ (N : ℤ) + j := by linarith
  have he : (((N : ℤ) + j).toNat : ℤ) = (N : ℤ) + j := Int.toNat_of_nonneg h0
  constructor
  · refine (Nat.cast_le (α := ℤ)).mp ?_
    rw [he]
    exact hlo
  · have h2 : (((N : ℤ) + j).toNat : ℤ) ≤ 2 * (N : ℤ) := by
      rw [he]
      exact hhi
    exact_mod_cast h2

/-- **正方向（§2gg19e）**：论文光滑层 `paperEpsilonSmooth` 的 envelope 点态界
    加上**无条件**的零点层界 ⟹ 仓库光滑余项 `smoothDiffCoeff` 的 envelope 点态界
    （即 `prop184bPointwise`）。相消用的是 `PTI:10409`
    `smoothDiffCoeff = paperEpsilonSmooth − zeroResidueCoeff`。 -/
theorem prop184bPointwise_of_paperEpsilonSmoothEnvelope (c : ℝ) (hc : 0 < c) (C₁ : ℝ)
    (hC₁ : 0 ≤ C₁) (A₁ B₁ : ℕ)
    (h : ∀ᶠ N : ℕ in atTop, ∀ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        ‖paperEpsilonSmooth N (((N : ℤ) + j).toNat)‖ ≤ prop184bEnvelope c C₁ A₁ B₁ N) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∃ A₂ B₂ : ℕ, prop184bPointwise c C₂ A₂ B₂ := by
  obtain ⟨C₀, hC₀, A₀, hz⟩ := exists_zeroResidue_le_envelope c hc
  refine ⟨C₀ + C₁, by positivity, max A₁ A₀, max B₁ 1, ?_⟩
  show ∀ᶠ N : ℕ in atTop, ∀ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
      ‖smoothDiffCoeff N (((N : ℤ) + j).toNat)‖
        ≤ prop184bEnvelope c (C₀ + C₁) (max A₁ A₀) (max B₁ 1) N
  filter_upwards [h, hz, eventually_logN_ge 1, eventually_ge_atTop 2] with N h1 hz hL hN
  intro j hj
  obtain ⟨hM2, hMle⟩ := toNat_range hN hj
  have hA₁ : A₁ ≤ max A₁ A₀ := le_max_left _ _
  have hA₀ : A₀ ≤ max A₁ A₀ := le_max_right _ _
  have hB₁ : B₁ ≤ max B₁ 1 := le_max_left _ _
  have hB₀ : (1 : ℕ) ≤ max B₁ 1 := le_max_right _ _
  have q1a : prop184bEnvelope c C₁ A₁ B₁ N
      ≤ prop184bEnvelope c C₁ (max A₁ A₀) B₁ N :=
    envelope_mono_A c C₁ hC₁ A₁ B₁ hA₁ hL
  have q1b : prop184bEnvelope c C₁ (max A₁ A₀) B₁ N
      ≤ prop184bEnvelope c C₁ (max A₁ A₀) (max B₁ 1) N :=
    envelope_mono_B c C₁ hC₁ (max A₁ A₀) B₁ hB₁ hL
  have p1 : prop184bEnvelope c C₁ A₁ B₁ N
      ≤ prop184bEnvelope c C₁ (max A₁ A₀) (max B₁ 1) N := le_trans q1a q1b
  have q0a : prop184bEnvelope c C₀ A₀ 0 N
      ≤ prop184bEnvelope c C₀ (max A₁ A₀) 0 N :=
    envelope_mono_A c C₀ (le_of_lt hC₀) A₀ 0 hA₀ hL
  have q0b : prop184bEnvelope c C₀ (max A₁ A₀) 0 N
      ≤ prop184bEnvelope c C₀ (max A₁ A₀) (max B₁ 1) N :=
    envelope_mono_B c C₀ (le_of_lt hC₀) (max A₁ A₀) 0 (Nat.zero_le _) hL
  have p0 : prop184bEnvelope c C₀ A₀ 0 N
      ≤ prop184bEnvelope c C₀ (max A₁ A₀) (max B₁ 1) N := le_trans q0a q0b
  have hsum : prop184bEnvelope c C₁ (max A₁ A₀) (max B₁ 1) N
      + prop184bEnvelope c C₀ (max A₁ A₀) (max B₁ 1) N
      ≤ prop184bEnvelope c (C₀ + C₁) (max A₁ A₀) (max B₁ 1) N := by
    rw [add_comm]
    exact (envelope_add c C₀ C₁ (max A₁ A₀) (max B₁ 1) N).le
  rw [smoothDiffCoeff_eq_paperEpsilonSmooth_sub_zeroResidueCoeff]
  refine le_trans (norm_sub_le _ _)
    (add_le_add (h1 j hj) (hz _ hM2 hMle) |>.trans (add_le_add p1 p0 |>.trans hsum))

/-- **逆方向**：仓库的 `prop184bPointwise`（对 `smoothDiffCoeff`）加上无条件零点层界
    ⟹ 论文光滑层 `paperEpsilonSmooth` 的 envelope 点态界。
    合起来说明 §2abn 记录的"两个光滑层相差一个 `zeroResidueCoeff`"
    在 18.4b envelope 尺度上不影响缺口本身。 -/
theorem paperEpsilonSmoothEnvelope_of_prop184bPointwise (c : ℝ) (hc : 0 < c) (C : ℝ) (hC : 0 ≤ C)
    (A B : ℕ) (h : prop184bPointwise c C A B) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∃ A₂ B₂ : ℕ, ∀ᶠ N : ℕ in atTop,
        ∀ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
          ‖paperEpsilonSmooth N (((N : ℤ) + j).toNat)‖ ≤ prop184bEnvelope c C₂ A₂ B₂ N := by
  obtain ⟨C₀, hC₀, A₀, hz⟩ := exists_zeroResidue_le_envelope c hc
  refine ⟨C₀ + C, (by positivity), max A A₀, max B 1, ?_⟩
  have hp : ∀ᶠ N : ℕ in atTop, ∀ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
      ‖smoothDiffCoeff N (((N : ℤ) + j).toNat)‖ ≤ prop184bEnvelope c C A B N := h
  filter_upwards [hp, hz, eventually_logN_ge 1, eventually_ge_atTop 2] with N h1 hz hL hN
  intro j hj
  obtain ⟨hM2, hMle⟩ := toNat_range hN hj
  have hA₁ : A ≤ max A A₀ := le_max_left _ _
  have hA₀ : A₀ ≤ max A A₀ := le_max_right _ _
  have hB₁ : B ≤ max B 1 := le_max_left _ _
  have hB₀ : (1 : ℕ) ≤ max B 1 := le_max_right _ _
  have q1a : prop184bEnvelope c C A B N
      ≤ prop184bEnvelope c C (max A A₀) B N :=
    envelope_mono_A c C hC A B hA₁ hL
  have q1b : prop184bEnvelope c C (max A A₀) B N
      ≤ prop184bEnvelope c C (max A A₀) (max B 1) N :=
    envelope_mono_B c C hC (max A A₀) B hB₁ hL
  have p1 : prop184bEnvelope c C A B N
      ≤ prop184bEnvelope c C (max A A₀) (max B 1) N := le_trans q1a q1b
  have q0a : prop184bEnvelope c C₀ A₀ 0 N
      ≤ prop184bEnvelope c C₀ (max A A₀) 0 N :=
    envelope_mono_A c C₀ (le_of_lt hC₀) A₀ 0 hA₀ hL
  have q0b : prop184bEnvelope c C₀ (max A A₀) 0 N
      ≤ prop184bEnvelope c C₀ (max A A₀) (max B 1) N :=
    envelope_mono_B c C₀ (le_of_lt hC₀) (max A A₀) 0 (Nat.zero_le _) hL
  have p0 : prop184bEnvelope c C₀ A₀ 0 N
      ≤ prop184bEnvelope c C₀ (max A A₀) (max B 1) N := le_trans q0a q0b
  have hsum : prop184bEnvelope c C (max A A₀) (max B 1) N
      + prop184bEnvelope c C₀ (max A A₀) (max B 1) N
      ≤ prop184bEnvelope c (C₀ + C) (max A A₀) (max B 1) N := by
    rw [add_comm]
    exact (envelope_add c C₀ C (max A A₀) (max B 1) N).le
  rw [paperEpsilonSmooth_eq_smoothDiffCoeff_add_zeroResidueCoeff]
  refine le_trans (norm_add_le _ _)
    (add_le_add (h1 j hj) (hz _ hM2 hMle) |>.trans (add_le_add p1 p0 |>.trans hsum))

/-- **落点**：只要论文的 ε-光滑层满足 18.4b envelope 点态界，
    `Vmin_31_perron_axiom` 的**语句**（归一化 `o(N/logN)`）就成立。
    全程只用已证的 `zeroResidue_paperShape_unconditional` 与 §2gg19c 的归约链，
    不引入新假设，也不消去任何公理。 -/
theorem Vmin_31_perron_stmt_of_paperEpsilonSmoothEnvelope (c : ℝ) (hc : 0 < c) (C₁ : ℝ)
    (hC₁ : 0 ≤ C₁) (A₁ B₁ : ℕ)
    (h : ∀ᶠ N : ℕ in atTop, ∀ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        ‖paperEpsilonSmooth N (((N : ℤ) + j).toNat)‖ ≤ prop184bEnvelope c C₁ A₁ B₁ N) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  obtain ⟨C₂, hC₂, A₂, B₂, hp⟩ :=
    prop184bPointwise_of_paperEpsilonSmoothEnvelope c hc C₁ hC₁ A₁ B₁ h
  exact Vmin_31_perron_stmt_of_prop184bEnvelope c hc C₂ hC₂ A₂ B₂ hp

end Goldbach.TypeIReduction.T31e
