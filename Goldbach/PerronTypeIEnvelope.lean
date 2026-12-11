import Goldbach.PerronTypeIReduction

/-!
# §2gg19e + §2gg19f + §2gg20a + §2gg20b — 18.4b envelope 尺度上，仓库对象 `smoothDiffCoeff` 与论文对象
# `paperEpsilonSmooth` 的**双向**桥（零点层那一格无条件），并接上论文显示式

`§2gg19c` 定义了归一化包络
`prop184bEnvelope c C A B N = C · (L^A · N^{1−δ_c(N)} + L^B · |M₁(U)|)`（`L = logN N`），
并把点态缺口 `prop184bPointwise`（PTI:14563，针对 `smoothDiffCoeff`）接进 `smoothCoeff_o` 链。
但论文的 Prop 18.4b 说的是**另一个对象**：`paperEpsilonSmooth`（PTI:10390，
`convDiag − epsilonMPole`）。§2abn 当时明确记录"两者之间的蕴含关系未被声称"
（PTI:10377-10378），并把 `smoothDiffCoeff = paperEpsilonSmooth − zeroResidueCoeff`
（PTI:10409）造成的那一格留成独立缺口 `zeroResidue_paperShape`（PTI:10441），
于是 `hpt_of_prop184b_paper`（PTI:10532）一类定理都要多吃一条 `hz`。

本节在 **envelope 尺度**上把这件事做完（全部为已证定理，无新 `axiom`、无新 hypothesis）：

1. `exists_zeroResidue_le_envelope`（:131）：§2abl 记录的无条件定理
   `zeroResidue_paperShape_unconditional`（PTI:11082，靠 `zetaZeros_exists_zeroFreeStrip`）
   的右端 `C·L^C·N·e^{−c·deltaFac L}` 与 `prop184bEnvelope` 的**第一格逐字相同**
   （`rpow_one_sub_vkDeltaN_eq` + `vkCore_eq_deltaFac_logN`），取指数 `(⌈C⌉, 0)` 即可。
   所以那一格不需要作为缺口被假设——它在 envelope 尺度上自动成立。
2. `envelope_mono_A/B/C`、`envelope_add`（:66-:123）：包络对 `(C,A,B)` 单调、两格可加。
3. `prop184bPointwise_of_paperEpsilonSmoothEnvelope`（:189）：
   `paperEpsilonSmooth` 的 envelope 点态界 ⟹ `prop184bPointwise`（常数相加 `C₀+C₁`，
   指数取 `(max A₁ ⌈C₀⌉, max B₁ 1)`）。
4. `paperEpsilonSmoothEnvelope_of_prop184bPointwise`（:235）：反方向。
   3+4 合起来就是 §2abn 记录为"未声称"的那条桥——现在是定理，且**不吃 `hz`**。
5. `Vmin_31_perron_stmt_of_paperEpsilonSmoothEnvelope`（:280）：因此
   `Vmin_31_perron_axiom` 的语句由"`paperEpsilonSmooth` 满足 18.4b envelope 点态界"
   这**一条**假设得出。

6. `paperEpsilonSmoothEnvelope_of_prop184b_smoothLayer_paper`（:302，§2gg19f）：上面第 3–5 步的
   假设**不是**新假设——论文 Prop 18.4b 的忠实形式 `prop184b_smoothLayer_paper`（PTI:10422，
   以 `M` 为尺度、含 `log(1+N/M)/log M²` 的显示式）经 §2abn 的 `hpt_paper`（PTI:10447）
   ⟹ 它。于是整条形如
   `prop184b_smoothLayer_paper ⟹ envelope ⟺ prop184bPointwise ⟹ smoothCoeff_o ⟹ … ⟹
   Vmin_31_perron_axiom 的语句`，见 `prop184bPointwise_of_prop184b_smoothLayer_paper`（:345）与
   `Vmin_31_perron_stmt_of_prop184b_smoothLayer_paper`（:357）。

如实记录限度：第 5、6 步**没有**推进目标。既有链
`Vmin_31_perron_of_prop184b_paper`（PTI:10632）＋已证的 `zeroResidue_paperShape_unconditional`
早已能从论文忠实形式单假设得到同一落点；本节的差别只在假设的**形状**。
第 6 步把"两个形状谁更强"这个问题**只证了一个方向**：
`prop184b_smoothLayer_paper ⟹ envelope`（因为 `eventually_rpow_one_sub_vkDelta_le_paperShape`
PTI:10042 已经把 `M^{1−δ_c(M)}` 压成 `2N·e^{−c₀·deltaFac L}`，代价是衰减常数换成
`c₀ = min(c/2, 1/2) ≤ 1/2`，且**指数 `s` 与常数 `C₁` 都是 `hpt_paper` 给的、不可控**）。
反方向（envelope ⟹ 论文显示式）**不成立也从未声称**：envelope 用 `N^{1−δ_c(N)}`，
论文显示式用 `M^{1−δ_c(M)}` 并多出 `log(1+N/M)/log M²` 那一项，两者不可比。
真正新增的是第 1、3、4 步，以及第 6 步这条单向桥（它把 §2abn 在 PTI:10377-10378
写明"未声称"的方向变成了定理）。

未消去的公理：`Vmin_31_perron_axiom`（Chapter19_ZeroResidual.lean:644）、
`Vmin_11_o_of_NL`、`Vmin_21_o_of_NL`、`pnt_effective`、`siegel_walfisz` 等照旧（合计 28 条
`axiom`/`opaque`，与提交前一致）；本节也不声称 `paperEpsilonSmooth` 的 18.4b 界已被证明。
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
    PTI:11082 `zeroResidue_paperShape_unconditional` 给出的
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

/-! ## §2gg19f 的桥（见模块头注释第 6 步）：论文忠实形式 `prop184b_smoothLayer_paper`
   ⟹ 本模块的 envelope 点态形式。 -/
namespace Goldbach.TypeIReduction.T31f

open Goldbach.TypeIReduction.T31e

/-- **§2gg19f 第一步**：把 §2abn 的 `hpt_paper`（PTI:10447，论文显示式 ⟹ paperShape）
    的右端认成 `prop184bEnvelope` 的第一格。需要的换元只有两条：
    `L^s ≤ L^{⌈s⌉}`（`L ≥ 1`）与 `N·e^{−c₀·deltaFac L} = N^{1−vkDeltaN c₀ N}`
    （`rpow_one_sub_vkDeltaN_eq` + `vkCore_eq_deltaFac_logN`）。 -/
theorem paperEpsilonSmoothEnvelope_of_prop184b_smoothLayer_paper (c : ℝ) (hc : 0 < c)
    (h : prop184b_smoothLayer_paper c) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ A₁ B₁ : ℕ,
      ∀ᶠ N : ℕ in atTop, ∀ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        ‖paperEpsilonSmooth N (((N : ℤ) + j).toNat)‖ ≤ prop184bEnvelope c₁ C₁ A₁ B₁ N := by
  obtain ⟨s, c₀, C₁, hc₀, hC₁, hpt⟩ := hpt_paper c hc h
  refine ⟨c₀, hc₀, C₁, hC₁.le, Nat.ceil s, 0, ?_⟩
  filter_upwards [hpt, eventually_logN_ge 1, eventually_ge_atTop 1] with N hpt hL hN
  intro j hj
  have hceil : (s : ℝ) ≤ (Nat.ceil s : ℝ) := Nat.le_ceil s
  have hrpow : (logN N : ℝ) ^ s ≤ (logN N : ℝ) ^ (Nat.ceil s : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL hceil
  rw [Real.rpow_natCast] at hrpow
  have hX0 : 0 ≤ (N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N))) := by positivity
  have hkey : (N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))
      = (N : ℝ) ^ (1 - vkDeltaN c₀ N) := by
    rw [← vkCore_eq_deltaFac_logN N, ← rpow_one_sub_vkDeltaN_eq c₀ hN]
  have h2 : (logN N) ^ s * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N))))
      ≤ (logN N) ^ (Nat.ceil s) * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))) :=
    mul_le_mul_of_nonneg_right hrpow hX0
  have h3 : (logN N) ^ (Nat.ceil s) * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N))))
      ≤ (logN N) ^ (Nat.ceil s) * (N : ℝ) ^ (1 - vkDeltaN c₀ N) := by rw [hkey]
  have h4 : (logN N) ^ (Nat.ceil s) * (N : ℝ) ^ (1 - vkDeltaN c₀ N)
      ≤ (logN N) ^ (Nat.ceil s) * (N : ℝ) ^ (1 - vkDeltaN c₀ N)
          + (logN N) ^ 0 * |M1U (paramP N)| :=
    le_add_of_nonneg_right (by positivity)
  have hstep : (logN N) ^ s * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N))))
      ≤ (logN N) ^ (Nat.ceil s) * (N : ℝ) ^ (1 - vkDeltaN c₀ N)
          + (logN N) ^ 0 * |M1U (paramP N)| := (le_trans h2 h3).trans h4
  have heq : C₁ * (logN N) ^ s * (N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))
      = C₁ * ((logN N) ^ s * ((N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N))))) := by ring
  have h5 : C₁ * (logN N) ^ s * (N : ℝ) * Real.exp (-(c₀ * deltaFac (logN N)))
      ≤ prop184bEnvelope c₀ C₁ (Nat.ceil s) 0 N := by
    rw [heq]
    exact mul_le_mul_of_nonneg_left hstep hC₁.le
  exact (hpt j hj).trans h5

/-- **§2gg19f 落点**：论文 Prop 18.4b 的**忠实形式** `prop184b_smoothLayer_paper`
    （PTI:10422，以 `M` 为尺度、含 `log(1+N/M)/log M²` 的那条显示式）
    ⟹ §2gg19c 的点态缺口 `prop184bPointwise`（PTI:14563，以 `N` 为尺度的归一化包络）。
    这是 §2abn 记录为"未声称"的那条方向（PTI:10377-10378）：现在它是定理，
    且不需要 `zeroResidue_paperShape` 作为 side 假设（那一格由 §2gg19e 的
    `exists_zeroResidue_le_envelope` 无条件提供）。 -/
theorem prop184bPointwise_of_prop184b_smoothLayer_paper (c : ℝ) (hc : 0 < c)
    (h : prop184b_smoothLayer_paper c) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∃ A₂ B₂ : ℕ, prop184bPointwise c₁ C₂ A₂ B₂ := by
  obtain ⟨c₁, hc₁, C₁, hC₁, A₁, B₁, henv⟩ :=
    paperEpsilonSmoothEnvelope_of_prop184b_smoothLayer_paper c hc h
  obtain ⟨C₂, hC₂, A₂, B₂, hp⟩ :=
    prop184bPointwise_of_paperEpsilonSmoothEnvelope c₁ hc₁ C₁ hC₁ A₁ B₁ henv
  exact ⟨c₁, hc₁, C₂, hC₂, A₂, B₂, hp⟩

/-- **§2gg19f 的最终落点**：`Vmin_31_perron_axiom` 的语句由论文 Prop 18.4b 的
    **原话**（`prop184b_smoothLayer_paper`）单独得出，全程只有一条假设，
    没有 `zeroResidue_paperShape`、没有 `prop184bPointwise` 这类仓库内部形状。 -/
theorem Vmin_31_perron_stmt_of_prop184b_smoothLayer_paper (c : ℝ) (hc : 0 < c)
    (h : prop184b_smoothLayer_paper c) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, A₁, B₁, henv⟩ :=
    paperEpsilonSmoothEnvelope_of_prop184b_smoothLayer_paper c hc h
  exact Vmin_31_perron_stmt_of_paperEpsilonSmoothEnvelope c₁ hc₁ C₁ hC₁ A₁ B₁ henv

end Goldbach.TypeIReduction.T31f

namespace Goldbach.TypeIReduction.T31g
open Goldbach TypeIReduction

--! §2gg20a  *The §2aaj fixed-abscissa route is vacuous; a sequence of abscissas repairs it*.
--! `perronC N = 2 + log(logN N)/logN N` (PerronD31.lean:6487) tends to `2`, so
--! `not_eventually_le_perronC` shows no fixed `c > 2` ever satisfies `c ≤ perronC N` eventually: every
--! statement of §2aaj (PTI:5719-5797) is stuck under contradictory hypotheses, and its named gap
--! `perronHSegL1_o c` could be proved and still never be consumed.  The repair is to let the abscissa
--! depend on `N`: `perronChalf N = 2 + log(logN N)/(2 logN N)` is admissible for all `N ≥ 3`
--! (`perronChalf_admissible`), and `perronHSegL1_seq_o`/`vertSegAsym_model_line_o_of_perronHSegL1_seq_o`
--! re-run the whole `L¹` sandwich on such a sequence.  Still no axiom is used.
--! **§2gg20b** turns the remaining horizontal-segment `L¹` gap into a *pointwise* gap:
--! `intervalIntegral.norm_integral_le_of_norm_le_const` needs only `∀ x ∈ Ι a b, ‖f x‖ ≤ C` — no
--! measurability or integrability side condition — so `intervalIntegral_nonneg_le_width` bounds the
--! strip integral by (width)·(pointwise bound), and `perronHSegL1_seq_o_of_pointwise_bound` deduces
--! `perronHSegL1_seq_o perronChalf` from `‖tildeD31 N s‖·‖residuePhi N s‖ ≤ B N` on the two levels
--! plus `B N · log L/(2L) = o(N/L)`.  (The earlier claim that a missing integrability fact blocked
--! this reduction was wrong and has been removed.)
/-- `log x / x → 0`（`x → ∞`）：由 `log =o[atTop] x ↦ x¹`。 -/
private lemma tendsto_log_div_id_atTop :
    Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
  simpa using (Real.isLittleO_log_id_atTop : (Real.log : ℝ → ℝ) =o[atTop] id).tendsto_div_nhds_zero

/-- `log L / L → 0`（`L = logN N → ∞`）。 -/
private lemma tendsto_logL_div_L :
    Tendsto (fun N : ℕ => Real.log (logN N) / logN N) atTop (nhds 0) :=
  tendsto_log_div_id_atTop.comp tendsto_logN_atTop

/-- **仓库的 Perron 截断横坐标趋于 2**：`perronC N = 2 + log(logN N)/logN N`
    （`PerronD31.lean:6487`）。 -/
theorem perronC_tendsto_two : Tendsto perronC atTop (nhds (2 : ℝ)) := by
  have h : perronC = (fun N : ℕ => (2 : ℝ) + Real.log (logN N) / logN N) := rfl
  rw [h]
  have hc : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (nhds (2 : ℝ)) := tendsto_const_nhds
  simpa using hc.add tendsto_logL_div_L

/-- **§2aaj 的固定横坐标不可用**：任意 `c > 2` 都**不**满足 `∀ᶠ N, c ≤ perronC N`。
    于是 `norm_vertSegAsym_model_line_le`（PTI:5719）、`norm_perronHSeg_pair_sub_le_L1`（PTI:5737）、
    `norm_vertSegAsym_model_line_le_L1`（PTI:5748）、`vertSegAsym_model_line_o_of_perronHSegL1_o`
    （PTI:5764）这一整条链对任何**固定** `c > 2` 都无法取用——它的具名缺口 `perronHSegL1_o c`
    （PTI:5757）即便被证明也喂不进去（假设自相矛盾：`2 < c ≤ perronC N → c ≤ 2`）。 -/
theorem not_eventually_le_perronC {c : ℝ} (hc : (2 : ℝ) < c) :
    ¬ ∀ᶠ N : ℕ in atTop, c ≤ perronC N := by
  intro h
  have hr : (0 : ℝ) < (c - 2) / 2 := by linarith
  have h2 : ∀ᶠ N : ℕ in atTop, perronC N ∈ Metric.ball (2 : ℝ) ((c - 2) / 2) :=
    perronC_tendsto_two (Metric.ball_mem_nhds (2 : ℝ) hr)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp h2
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp h
  have hw := hN0 (max N0 N1) (by omega)
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hw
  have hc' := hN1 (max N0 N1) (by omega)
  linarith

/-- `1 < log 3`（`e < 3`）。 -/
private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have h : Real.log (Real.exp 1) < Real.log (3 : ℝ) :=
    Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
  rwa [Real.log_exp] at h

/-- `1 < logN N` 对 `N ≥ 3`。 -/
private lemma one_lt_logN {N : ℕ} (hN : 3 ≤ N) : (1 : ℝ) < logN N :=
  lt_of_lt_of_le one_lt_log_three
    (Real.log_le_log (by norm_num : (0 : ℝ) < (3 : ℝ)) (by exact_mod_cast hN))

/-- **可用的替代：随 `N` 变化的横坐标** `2 + log L/(2L)`，对 `N ≥ 3` 严格大于 2
    且落在 `perronC N` 左侧（于是 strip 非空、§2aaj 的假设可满足）。 -/
noncomputable def perronChalf (N : ℕ) : ℝ :=
  2 + Real.log (logN N) / (2 * logN N)

theorem perronChalf_admissible (N : ℕ) (hN : 3 ≤ N) :
    (2 : ℝ) < perronChalf N ∧ perronChalf N ≤ perronC N := by
  have h1 : (1 : ℝ) < logN N := one_lt_logN hN
  have hden : (0 : ℝ) < logN N := by linarith
  have hA : (0 : ℝ) < Real.log (logN N) := Real.log_pos h1
  constructor
  · show (2 : ℝ) < 2 + Real.log (logN N) / (2 * logN N)
    exact lt_add_of_pos_right _ (div_pos hA (by positivity))
  · have hA0 : (0 : ℝ) ≤ Real.log (logN N) := hA.le
    have hdiv : (0 : ℝ) ≤ Real.log (logN N) / logN N := div_nonneg hA0 hden.le
    have he : Real.log (logN N) / (2 * logN N)
        = (1 / 2 : ℝ) * (Real.log (logN N) / logN N) := by
      field_simp
    have hle : Real.log (logN N) / (2 * logN N) ≤ Real.log (logN N) / logN N := by
      rw [he]
      have h2 : (1 / 2 : ℝ) * (Real.log (logN N) / logN N)
          ≤ 1 * (Real.log (logN N) / logN N) :=
        mul_le_mul_of_nonneg_right (by norm_num) hdiv
      rw [one_mul] at h2
      exact h2
    show (2 : ℝ) + Real.log (logN N) / (2 * logN N) ≤ 2 + Real.log (logN N) / logN N
    linarith

/-! ## 序列横坐标版的 §2aaj -/

/-- **序列版具名缺口**：两条水平段（高度 `± N·logN N`）在 strip `[c N, perronC N]` 上的
    `L¹` 质量是 `o(N / logN N)`。与 `perronHSegL1_o`（PTI:5757）的差别只在横坐标取序列，
    而这正是让 §2aaj 的假设**有可能**被满足的唯一改法（见 `not_eventually_le_perronC`）。 -/
noncomputable def perronHSegL1_seq_o (c : ℕ → ℝ) : Prop :=
  Tendsto (fun N : ℕ =>
      (∫ x : ℝ in c N..perronC N,
          ‖tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)‖
            * ‖residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖) / ((N : ℝ) / logN N)
        + (∫ x : ℝ in c N..perronC N,
            ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖
              * ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖) / ((N : ℝ) / logN N))
      atTop (nhds 0)

/-- 逐 N 实例化 `norm_vertSegAsym_model_line_le_L1`（PTI:5748）到序列横坐标。 -/
theorem norm_vertSegAsym_model_line_le_L1_seq (c : ℕ → ℝ) {N : ℕ} (hc : (2 : ℝ) < c N)
    (hcb : c N ≤ perronC N) :
    ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (c N)
        (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖
      ≤ ‖perronConvRight N‖ * (2 * Real.pi)
        + (∫ x : ℝ in c N..perronC N,
            ‖tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)‖
              * ‖residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖)
        + (∫ x : ℝ in c N..perronC N,
            ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖
              * ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖) :=
  norm_vertSegAsym_model_line_le_L1 N hc hcb

/-- **§2gg20a 主定理**：序列横坐标版的 §2aaj 落点。对任何**最终**满足 `2 < c N ≤ perronC N` 的
    序列（例如 `perronChalf`，见 `perronChalf_admissible`），水平段 `L¹` 缺口
    ⟹ 模型竖线 `o(N / logN N)`。与 PTI:5764 那条固定 `c` 的版本相比，这次的假设**非空**。 -/
theorem vertSegAsym_model_line_o_of_perronHSegL1_seq_o {c : ℕ → ℝ}
    (hc : ∀ᶠ N : ℕ in atTop, (2 : ℝ) < c N)
    (hcb : ∀ᶠ N : ℕ in atTop, c N ≤ perronC N) (h : perronHSegL1_seq_o c) :
    Tendsto (fun N : ℕ =>
        ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (c N)
            (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  classical
  refine squeeze_zero_norm'
      (f := fun N : ℕ => ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (c N)
          (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖ / ((N : ℝ) / logN N))
      (a := fun N : ℕ =>
          ‖perronConvRight N‖ * (2 * Real.pi) / ((N : ℝ) / logN N)
            + ((∫ x : ℝ in c N..perronC N,
                    ‖tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)‖
                      * ‖residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖) / ((N : ℝ) / logN N)
              + (∫ x : ℝ in c N..perronC N,
                  ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖
                    * ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖) / ((N : ℝ) / logN N))) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hc, hcb] with N hN hcN hcN'
    have hden : (0 : ℝ) ≤ (N : ℝ) / logN N :=
      div_nonneg (Nat.cast_nonneg N)
        (Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ N)))
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden)]
    have h1 : ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (c N)
          (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖ / ((N : ℝ) / logN N)
        ≤ (‖perronConvRight N‖ * (2 * Real.pi)
            + (∫ x : ℝ in c N..perronC N,
                ‖tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)‖
                  * ‖residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖)
            + (∫ x : ℝ in c N..perronC N,
                ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖
                  * ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖)) / ((N : ℝ) / logN N) :=
      div_le_div_of_nonneg_right (norm_vertSegAsym_model_line_le_L1_seq c hcN hcN') hden
    have h2 : (‖perronConvRight N‖ * (2 * Real.pi)
            + (∫ x : ℝ in c N..perronC N,
                ‖tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)‖
                  * ‖residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖)
            + (∫ x : ℝ in c N..perronC N,
                ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖
                  * ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖)) / ((N : ℝ) / logN N)
        = ‖perronConvRight N‖ * (2 * Real.pi) / ((N : ℝ) / logN N)
          + ((∫ x : ℝ in c N..perronC N,
                  ‖tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)‖
                    * ‖residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖) / ((N : ℝ) / logN N)
            + (∫ x : ℝ in c N..perronC N,
                ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖
                  * ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖) / ((N : ℝ) / logN N)) := by
      rw [add_div, add_div]
      ring
    linarith
  · have hp : Tendsto (fun N : ℕ =>
        ‖perronConvRight N‖ * (2 * Real.pi) / ((N : ℝ) / logN N)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        perronConvRight_o.const_mul (2 * Real.pi)
    simpa using hp.add h

/-- **可直接取用的形式**：`perronChalf` 的最终可容许性由 `perronChalf_admissible` 给出，
    于是 `perronHSegL1_seq_o perronChalf` 是一句**假设非空**的具体缺口。 -/
theorem vertSegAsym_model_line_perronChalf_o
    (h : perronHSegL1_seq_o perronChalf) :
    Tendsto (fun N : ℕ =>
        ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (perronChalf N)
            (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  classical
  refine vertSegAsym_model_line_o_of_perronHSegL1_seq_o
    (Filter.eventually_atTop.mpr ⟨3, fun N hN => (perronChalf_admissible N hN).1⟩)
    (Filter.eventually_atTop.mpr ⟨3, fun N hN => (perronChalf_admissible N hN).2⟩) h

/-- `x/(2y) = 2⁻¹·(x/y)` 对**一切** `x y`（含 `y = 0`，因 `0⁻¹ = 0`）。 -/
private lemma div_two_mul (x y : ℝ) : x / (2 * y) = (2 : ℝ)⁻¹ * (x / y) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
  ring

/-- `log L/(2L) → 0`。 -/
theorem tendsto_logL_div_twoL :
    Tendsto (fun N : ℕ => Real.log (logN N) / (2 * logN N)) atTop (nhds 0) := by
  have h : (fun N : ℕ => Real.log (logN N) / (2 * logN N))
      = (fun N : ℕ => (2 : ℝ)⁻¹ * (Real.log (logN N) / logN N)) := by
    funext N; exact div_two_mul _ _
  rw [h]
  have hc : Tendsto (fun _ : ℕ => (2 : ℝ)⁻¹) atTop (nhds ((2 : ℝ)⁻¹)) := tendsto_const_nhds
  simpa using hc.mul tendsto_logL_div_L

/-- 替代横坐标同样趋于 2：`perronChalf N → 2`。 -/
theorem perronChalf_tendsto_two : Tendsto perronChalf atTop (nhds (2 : ℝ)) := by
  have h : perronChalf = (fun N : ℕ => (2 : ℝ) + Real.log (logN N) / (2 * logN N)) := rfl
  rw [h]
  have hc : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (nhds (2 : ℝ)) := tendsto_const_nhds
  simpa using hc.add tendsto_logL_div_twoL

/-- **条宽恒等式**：可容许 strip `[perronChalf N, perronC N]` 的宽度恰是 `log L/(2L)`。 -/
theorem perronChalf_width (N : ℕ) :
    perronC N - perronChalf N = Real.log (logN N) / (2 * logN N) := by
  have h1 := div_two_mul (Real.log (logN N)) (logN N)
  show ((2 : ℝ) + Real.log (logN N) / logN N)
      - (2 + Real.log (logN N) / (2 * logN N)) = Real.log (logN N) / (2 * logN N)
  rw [h1]
  ring

/-- 宽度趋于 `0`：围道移动发生在**离极点线 `Re s = 2` 任意近**的地方。 -/
theorem perronChalf_width_tendsto_zero :
    Tendsto (fun N : ℕ => perronC N - perronChalf N) atTop (nhds 0) :=
  tendsto_logL_div_twoL.congr (fun N => (perronChalf_width N).symm)

/-- 但条宽对 `N ≥ 3` **严格为正**：§2aaj 的 strip 非退化（与 `not_eventually_le_perronC`
    里固定横坐标的空转形成对照）。 -/
theorem perronChalf_width_pos {N : ℕ} (hN : 3 ≤ N) : (0 : ℝ) < perronC N - perronChalf N := by
  have h1 : (1 : ℝ) < logN N := one_lt_logN hN
  rw [perronChalf_width]
  exact div_pos (Real.log_pos h1) (by linarith)

--! **§2gg20b**：薄条的定量含义——条宽 `= log L/(2L)`，所以若水平段上逐点
--! `‖tildeD31 N s‖·‖residuePhi N s‖ ≤ B N`，`L¹` 质量至多 `B N · log L/(2L)`，即
--! `perronHSegL1_seq_o perronChalf` 只需 `B N · log L/(2L) = o(N/L)`。
/-- 非负函数在 strip 上的区间积分 ≤ 条宽 × 逐点上界。**不需要**连续性或可积性：
    `intervalIntegral.norm_integral_le_of_norm_le_const`（Mathlib
    `MeasureTheory/Integral/IntervalIntegral/Basic.lean:769`）只需要
    `∀ x ∈ Ι a b, ‖f x‖ ≤ C`，不可测时积分为 `0` 也自洽。 -/
private lemma intervalIntegral_nonneg_le_width {g : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hg : ∀ x ∈ Set.Icc a b, 0 ≤ g x) (hge : ∀ x ∈ Set.Icc a b, g x ≤ C) :
    ∫ x in a..b, g x ≤ C * (b - a) := by
  have hnorm : ∀ x ∈ Set.Icc a b, ‖(g x : ℝ)‖ ≤ C := by
    intro x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hg x hx)]
    exact hge x hx
  have hconv : ∀ x ∈ Set.uIoc a b, x ∈ Set.Icc a b := by
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    exact Set.Ioc_subset_Icc_self hx
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := b) (C := C) (fun x hx => hnorm x (hconv x hx))
  have hab2 : |b - a| = b - a := abs_of_nonneg (by linarith)
  rw [hab2] at h
  have h2 : ∫ x in a..b, g x ≤ ‖∫ x in a..b, g x‖ := by
    rw [Real.norm_eq_abs]; exact le_abs_self _
  linarith

/-- **§2gg20b 主定理（围道移动链的可用形式）**：把 `perronHSegL1_seq_o perronChalf`
    这条 `L¹` 缺口**降为逐点缺口**。只要存在 `B : ℕ → ℝ` 使得在 strip
    `[perronChalf N, perronC N]` 内、高度 `±N·logN N` 的两条水平段上逐点
    `‖tildeD31 N s‖ · ‖residuePhi N s‖ ≤ B N`，并且
    `B N · log L/(2L) = o(N/L)`（条宽带来的 `log L/(2L)` 节省已显式出现在假设里），
    则缺口成立。 -/
theorem perronHSegL1_seq_o_of_pointwise_bound {B : ℕ → ℝ}
    (hT : Tendsto (fun N : ℕ =>
        B N * (Real.log (logN N) / (2 * logN N)) / ((N : ℝ) / logN N)) atTop (nhds 0))
    (h1 : ∀ (N : ℕ) (x : ℝ), x ∈ Set.Icc (perronChalf N) (perronC N) →
        ‖tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)‖
          * ‖residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖ ≤ B N)
    (h2 : ∀ (N : ℕ) (x : ℝ), x ∈ Set.Icc (perronChalf N) (perronC N) →
        ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖
          * ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖ ≤ B N) :
    perronHSegL1_seq_o perronChalf := by
  classical
  set q : ℕ → ℝ := fun N : ℕ =>
    B N * (Real.log (logN N) / (2 * logN N)) / ((N : ℝ) / logN N) with hq_def
  have hq : Tendsto q atTop (nhds 0) := by
    simpa [q, hq_def] using hT
  have hq2 : Tendsto (fun N : ℕ => q N + q N) atTop (nhds 0) := by simpa using hq.add hq
  refine squeeze_zero_norm'
      (f := fun N : ℕ =>
          (∫ x : ℝ in perronChalf N..perronC N,
              ‖tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)‖
                * ‖residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖) / ((N : ℝ) / logN N)
            + (∫ x : ℝ in perronChalf N..perronC N,
                ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖
                  * ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖) / ((N : ℝ) / logN N))
      (a := fun N : ℕ => q N + q N) ?_ hq2
  filter_upwards [eventually_ge_atTop 3] with N hN
  have hab : perronChalf N ≤ perronC N := (perronChalf_admissible N hN).2
  have hL : (1 : ℝ) < logN N := one_lt_logN hN
  have hden : (0 : ℝ) < (N : ℝ) / logN N :=
    div_pos (by exact_mod_cast (by omega : (0 : ℕ) < N)) (by linarith)
  have hw_eq : perronC N - perronChalf N = Real.log (logN N) / (2 * logN N) :=
    perronChalf_width N
  have hI1 : ∫ x : ℝ in perronChalf N..perronC N,
        ‖tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)‖
          * ‖residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖
      ≤ B N * (Real.log (logN N) / (2 * logN N)) := by
    refine le_trans (intervalIntegral_nonneg_le_width hab
        (fun x hx => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (h1 N)) ?_
    rw [← hw_eq]
  have hI2 : ∫ x : ℝ in perronChalf N..perronC N,
        ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖
          * ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖
      ≤ B N * (Real.log (logN N) / (2 * logN N)) := by
    refine le_trans (intervalIntegral_nonneg_le_width hab
        (fun x hx => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (h2 N)) ?_
    rw [← hw_eq]
  have h01 : (0 : ℝ) ≤ ∫ x : ℝ in perronChalf N..perronC N,
      ‖tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)‖
        * ‖residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖ :=
    intervalIntegral.integral_nonneg hab (fun x hx => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have h02 : (0 : ℝ) ≤ ∫ x : ℝ in perronChalf N..perronC N,
      ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖
        * ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖ :=
    intervalIntegral.integral_nonneg hab (fun x hx => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hd1 : (∫ x : ℝ in perronChalf N..perronC N,
          ‖tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)‖
            * ‖residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖) / ((N : ℝ) / logN N)
      ≤ q N := div_le_div_of_nonneg_right hI1 hden.le
  have hd2 : (∫ x : ℝ in perronChalf N..perronC N,
          ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖
            * ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖) / ((N : ℝ) / logN N)
      ≤ q N := div_le_div_of_nonneg_right hI2 hden.le
  rw [Real.norm_eq_abs]
  rw [abs_of_nonneg (add_nonneg (div_nonneg h01 hden.le) (div_nonneg h02 hden.le))]
  exact add_le_add hd1 hd2

/-- **§2hh2（§2gg20b 主定理的"最终"形式）**：逐点界只需对充分大的 `N` 成立就能推出
    `perronHSegL1_seq_o perronChalf`——把同一条证明里的 `filter_upwards` 假设列表换成
    `∀ᶠ` 即可，小 `N` 的截面根本不进入极限。这条加强是必要的：§2hh 的水平段衰减
    `1/(|T| − 26)` 只在 `|T| ≥ 27` 才有意义（仓库零点模型的盒子 `|Im| ≤ 24` 之内无衰减），
    而 `T = N·logN N` 恰好只对充分大的 `N` 越过 27。 -/
theorem perronHSegL1_seq_o_of_eventually_pointwise_bound {B : ℕ → ℝ}
    (hT : Tendsto (fun N : ℕ =>
        B N * (Real.log (logN N) / (2 * logN N)) / ((N : ℝ) / logN N)) atTop (nhds 0))
    (h1 : ∀ᶠ N : ℕ in atTop, ∀ x ∈ Set.Icc (perronChalf N) (perronC N),
        ‖tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)‖
          * ‖residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖ ≤ B N)
    (h2 : ∀ᶠ N : ℕ in atTop, ∀ x ∈ Set.Icc (perronChalf N) (perronC N),
        ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖
          * ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖ ≤ B N) :
    perronHSegL1_seq_o perronChalf := by
  classical
  set q : ℕ → ℝ := fun N : ℕ =>
    B N * (Real.log (logN N) / (2 * logN N)) / ((N : ℝ) / logN N) with hq_def
  have hq : Tendsto q atTop (nhds 0) := by
    simpa [q, hq_def] using hT
  have hq2 : Tendsto (fun N : ℕ => q N + q N) atTop (nhds 0) := by simpa using hq.add hq
  refine squeeze_zero_norm'
      (f := fun N : ℕ =>
          (∫ x : ℝ in perronChalf N..perronC N,
              ‖tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)‖
                * ‖residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖) / ((N : ℝ) / logN N)
            + (∫ x : ℝ in perronChalf N..perronC N,
                ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖
                  * ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖) / ((N : ℝ) / logN N))
      (a := fun N : ℕ => q N + q N) ?_ hq2
  filter_upwards [eventually_ge_atTop 3, h1, h2] with N hN h1N h2N
  have hab : perronChalf N ≤ perronC N := (perronChalf_admissible N hN).2
  have hL : (1 : ℝ) < logN N := one_lt_logN hN
  have hden : (0 : ℝ) < (N : ℝ) / logN N :=
    div_pos (by exact_mod_cast (by omega : (0 : ℕ) < N)) (by linarith)
  have hw_eq : perronC N - perronChalf N = Real.log (logN N) / (2 * logN N) :=
    perronChalf_width N
  have hI1 : ∫ x : ℝ in perronChalf N..perronC N,
        ‖tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)‖
          * ‖residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖
      ≤ B N * (Real.log (logN N) / (2 * logN N)) := by
    refine le_trans (intervalIntegral_nonneg_le_width hab
        (fun x hx => mul_nonneg (norm_nonneg _) (norm_nonneg _)) h1N) ?_
    rw [← hw_eq]
  have hI2 : ∫ x : ℝ in perronChalf N..perronC N,
        ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖
          * ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖
      ≤ B N * (Real.log (logN N) / (2 * logN N)) := by
    refine le_trans (intervalIntegral_nonneg_le_width hab
        (fun x hx => mul_nonneg (norm_nonneg _) (norm_nonneg _)) h2N) ?_
    rw [← hw_eq]
  have h01 : (0 : ℝ) ≤ ∫ x : ℝ in perronChalf N..perronC N,
      ‖tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)‖
        * ‖residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖ :=
    intervalIntegral.integral_nonneg hab (fun x hx => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have h02 : (0 : ℝ) ≤ ∫ x : ℝ in perronChalf N..perronC N,
      ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖
        * ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖ :=
    intervalIntegral.integral_nonneg hab (fun x hx => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hd1 : (∫ x : ℝ in perronChalf N..perronC N,
          ‖tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)‖
            * ‖residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖) / ((N : ℝ) / logN N)
      ≤ q N := div_le_div_of_nonneg_right hI1 hden.le
  have hd2 : (∫ x : ℝ in perronChalf N..perronC N,
          ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖
            * ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖) / ((N : ℝ) / logN N)
      ≤ q N := div_le_div_of_nonneg_right hI2 hden.le
  rw [Real.norm_eq_abs]
  rw [abs_of_nonneg (add_nonneg (div_nonneg h01 hden.le) (div_nonneg h02 hden.le))]
  exact add_le_add hd1 hd2


end Goldbach.TypeIReduction.T31g
