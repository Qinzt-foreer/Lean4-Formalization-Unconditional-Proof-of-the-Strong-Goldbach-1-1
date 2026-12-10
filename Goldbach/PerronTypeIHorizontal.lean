/-
Copyright 2026 QIN Zhi Tao. Released under the Apache License 2.0.
(https://www.apache.org/licenses/LICENSE-2.0) -/
import Goldbach.PerronTypeIEnvelope
import Goldbach.PerronCenteredR1
import Goldbach.Chapter14c_Lambda3Prefix
import Goldbach.AxerM1U
import Goldbach.Chapter14d_MertensAbel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! §2hh — 水平段界：`tildeD31 N s` 的六项分解在水平线段 `s = x + I·T` 上的显式界
（论文 Appendix B / Prop 18.4 路线的独立构造，无新公理、无 `sorry`）

`PerronTypeIEnvelope.lean` 的 §2gg20a/§2gg20b 把缺口精确到**水平段的逐点界**：矩形框
`tildeD31BoxBound` 用 `‖s - a‖ ≥ |s.im - a.im|` 之外还借了 `|s - a| ≥ 1` 之类的
竖向信息，在水平段上是松弛的。本模块按论文 Appendix B 的做法独立重做这件事：

* `norm_sub_ge_sub`：水平线上的距离只由**虚部之差**控制，`|a.im| ≤ R`
  ⟹ `|T| - R ≤ ‖(x + I·T) - a‖`，与 `x` 和 `T` 的符号都无关（上下两条水平段通用）；
* 仓库的零点模型 `zetaZeros` 中每个零点 `|ρ.im| ≤ 26`（由 `zetaZeros_norm_le`），
  于是两个零点和的分母在 `T ≥ 27` 上由 `T - 27`、`T - 26` 一致下界；
* `norm_add_le_six_sub`（六项版三角不等式）把 `tildeD31` 拆成六项，逐项得到
  `horiz_term1 … horiz_term6`，合成为 `tildeD31HorizBound N T`；
* `tildeD31_norm_le_box_div_horiz`：`‖tildeD31 N (x + T·I)‖ ≤ tildeD31BoxBound N / (|T| − 26)`。
  对比 §2gg10 的盒界（**无** `|T|` 衰减），这是围道移到水平段后真正的节省。

§2hh2 把这条衰减真正用到两条水平段上：`horizSegProdBound N` 是
`‖tildeD31 N s‖·‖residuePhi N s‖` 在 `T = ±N·logN N` 上的显式上界（`x` 无关、上下对称），
配合 §2gg20b 的"逐点界 ⟹ `L¹` 缺口"桥，缺口被压缩成**一条实数列渐近**。
§2hh3 证明这条渐近成立（关键单项控制 `rpow_perronC_le`、`kappa_factor_le`，
收尾用 `CrossTerm.tendsto_P_pow_mul_poly_div_N`）：

* `perronHSegL1_seq_o perronChalf`（围道移动的水平段 `L¹` 缺口）**无条件成立**。

§2yy 把本模块的解析成果与仓库里**已证**的 centered 留数桥对接，得到
`Vmin_31_perron_axiom` 的**等价定位**
（`perronRectInversion_iff_Vmin_31_perron`）：公理的复分析部分（围道移动 + 留数定理 +
围道截断）已经是定理，剩余的唯一内容是截断 Perron 反转 `typeI_perronRectInversion_o`；
该归约既不用 `Vmin_31_perron_axiom`，也不用 RH 型假设 `zeta_zeros_critical_strip`。

§2zz 把仓库里**已证**的 Perron 截断定理 `D31_phi_perron_truncation_endpoint_rpow`
（PerronD31.lean:7234，无公理）在纸面高度 `T = N^(4 + perronEps N)`、实部 `c = perronC N`
处定量化：其右端是 `o(N / logN N)`（`d31_perronTrunc_endpoint_bound_o`），从而
纸面竖线 Perron 积分 `d31PerronTruncVert` 与 Perron 端点留数和 `d31PerronEndpoint`
之差满足 `D31_phi_perron_truncation_endpoint_o`——**真正的**（非模型被积函数）截断
Perron 表示第一次成为定理，且 `#print axioms` 只有 `[propext, choice, Quot.sound]`。
这一步补的是附录 B.2 的 Perron 截断一侧；`VminComp` 与该竖线之间的比较
（即 `typeI_Vmin_eq_paperPerron_o` / `typeI_perronRectInversion_o`）仍未证。

§2zA 再削掉公理里的**留数项**：仓库已证 `R1_target_unconditional`（Chapter19:695）给出
`R₁ = o(N/logN N)`，于是 `Vmin_31_perron_axiom` 的陈述**等价于**
`‖VminComp (majorArcs N) N 3 1‖ = o(N/logN N)`（`Vmin_31_perron_iff_Vmin_o`），
并且结合 §2zz 得到新的、更贴近算术的缺口定位
`typeI_Vmin_eq_d31PerronVert_o`（`VminComp` 与真实 Perron 竖线之差）：
`typeI_Vmin_eq_d31PerronVert_o ∧ d31PerronEndpoint_o ⟹ Vmin_31_perron_axiom 的陈述`
（`Vmin_31_perron_of_Vmin_eq_d31PerronVert`，不用 `pnt_effective`、不用 RH 假设）。

§2zB 开始处理**横坐标（围道位置）本身**：把 §2zz 的纸面竖线 `d31PerronTruncVert`
参数化为任意横坐标的 `d31PerronTruncVertAt N c`（`c = perronC N` 时完全相等，
`d31PerronTruncVert_at`），并用 Perron 核唯一的极点 `s = 0` 在**无极点矩形**
`[a, b] × [±paperImHeight N]` 上的 Cauchy–Goursat（`perronKernel_shift`）得到
**恒等式**（不是估计）`d31PerronTruncVertAt_shift`：竖线之差 = 上下两条水平段之差。
配合逐点水平段核估计 `kernel_horiz_le`
（`2 ≤ x ≤ 3` 时 `‖perronKernel y (x + T·I)‖ ≤ 8 N³ / (d² · N^(4+perronEps N))`，
保留 `1/d²` 的算术衰减），横坐标迁移的**求和**估计化为
`∑|κ| · ∑(‖D31Coeff‖/d²) ≤ 2(1 + P(1+log)²) · 64 log⁴N`（§2zz 已证的两个 ℓ¹ 界），
因此 `‖d31PerronTruncVertAt N b − d31PerronTruncVertAt N a‖ = o(N / logN N)`：
这一步是**围道移动**一侧的实质内容，`#print axioms` 仍只有
`[propext, choice, Quot.sound]`，且不使用 `Vmin_31_perron_axiom`。

`Vmin_31_perron_axiom` 仍是公理（本模块只补解析一侧，且只把缺口**改名/定位**，
不删公理、不弱化陈述），算术一侧（§2m/§2n 的 `Λ₃` 质量/第二矩）不受影响。 -/

noncomputable section
open scoped BigOperators Topology
open Complex Filter Classical MeasureTheory
open Goldbach TypeIReduction

namespace Goldbach.TypeIReduction.T31h

/-- `|T| - R ≤ |T - y|`（`|y| ≤ R`）：与 `T` 的符号无关。 -/
private lemma abs_sub_im_ge {T y R : ℝ} (hy : |y| ≤ R) : |T| - R ≤ |T - y| :=
  le_trans (sub_le_sub_left hy |T|) (abs_sub_abs_le_abs_sub (a := T) (b := y))

/-- 水平线上到固定点的距离由**虚部之差**控制：`|a.im| ≤ R` ⟹
    `|T| - R ≤ ‖(x + T·I) - a‖`（与 `x` 和 `T` 的符号都无关——这正是水平段衰减的来源）。 -/
private lemma norm_sub_ge_sub {a : ℂ} {x T R : ℝ} (hR : |a.im| ≤ R) :
    |T| - R ≤ ‖(↑x + ↑T * I) - a‖ := by
  have him : ((↑x + ↑T * I) - a).im = T - a.im := by
    simp [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_im, Complex.ofReal_im]
  have h1 : |T - a.im| ≤ ‖(↑x + ↑T * I) - a‖ := by
    rw [← him]
    exact Complex.abs_im_le_norm _
  exact le_trans (abs_sub_im_ge hR) h1

/-- 仓库的零点模型 `zetaZeros` 里每个零点虚部 `≤ 24`（由 `zetaZeros_norm_le`）。 -/
theorem zetaZeros_imabs_le {ρ : ℂ} (hρ : ρ ∈ zetaZeros) : |ρ.im| ≤ (26 : ℝ) :=
  le_trans (Complex.abs_im_le_norm ρ) (le_trans (zetaZeros_norm_le hρ) (by norm_num))

/-- `tildeD31` 的四族极点（`2`、`1`、`1 + ρ`、`ρ`）虚部一致 `≤ 24`。 -/
theorem pole_imabs_le_two : |(2 : ℂ).im| ≤ (26 : ℝ) := by
  refine le_trans (Complex.abs_im_le_norm (2 : ℂ)) ?_
  have : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  linarith

theorem pole_imabs_le_one : |(1 : ℂ).im| ≤ (26 : ℝ) := by
  refine le_trans (Complex.abs_im_le_norm (1 : ℂ)) ?_
  have : ‖(1 : ℂ)‖ = (1 : ℝ) := by norm_num
  linarith

theorem pole_imabs_le_add {ρ : ℂ} (hρ : ρ ∈ zetaZeros) : |(1 + ρ).im| ≤ (26 : ℝ) := by
  refine le_trans (Complex.abs_im_le_norm (1 + ρ)) ?_
  refine le_trans (norm_add_le (1 : ℂ) ρ) ?_
  have h2 : ‖(1 : ℂ)‖ = (1 : ℝ) := by norm_num
  have := zetaZeros_norm_le hρ
  linarith

/-- **一阶衰减**：`‖n / z‖ ≤ A / d` 若 `‖n‖ ≤ A`、`0 < d ≤ ‖z‖`。 -/
private lemma norm_div_le_of_norm_le {n z : ℂ} {A d : ℝ} (hn : ‖n‖ ≤ A) (hA : 0 ≤ A)
    (hd : 0 < d) (hzd : d ≤ ‖z‖) : ‖n / z‖ ≤ A / d := by
  rw [norm_div, div_eq_mul_inv, div_eq_mul_inv]
  have hinv : ‖z‖⁻¹ ≤ d⁻¹ := (inv_le_inv₀ (by linarith [hzd]) hd).mpr hzd
  exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans
    (mul_le_mul_of_nonneg_left hinv hA)

/-- **二阶衰减**（带 `L` 因子）：`1 ≤ d ≤ ‖z‖` 时 `‖n / (L·z²)‖ ≤ A / (L·d)`。 -/
private lemma norm_div_mul_sq_le {n z : ℂ} {A L d : ℝ} (hn : ‖n‖ ≤ A) (hA : 0 ≤ A)
    (hL : 0 < L) (hd : (1 : ℝ) ≤ d) (hzd : d ≤ ‖z‖) : ‖n / (↑L * z ^ 2)‖ ≤ A / (L * d) := by
  have hz : 0 < ‖z‖ := by linarith [hzd]
  have hsq : d ≤ ‖z‖ ^ 2 := by
    calc d ≤ d * d := by nlinarith
      _ ≤ ‖z‖ * ‖z‖ := mul_le_mul hzd hzd (by linarith) (by linarith)
      _ = ‖z‖ ^ 2 := by rw [pow_two]
  have hLz : L * d ≤ L * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hL.le
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have hinv : (L * ‖z‖ ^ 2)⁻¹ ≤ (L * d)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr hLz
  exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans
    (mul_le_mul_of_nonneg_left hinv hA)

/-- 二阶衰减的 `L = 1` 形式。 -/
private lemma norm_div_sq_le {n z : ℂ} {A d : ℝ} (hn : ‖n‖ ≤ A) (hA : 0 ≤ A)
    (hd : (1 : ℝ) ≤ d) (hzd : d ≤ ‖z‖) : ‖n / z ^ 2‖ ≤ A / d := by
  have h := norm_div_mul_sq_le (L := (1 : ℝ)) hn hA (by norm_num) hd hzd
  simpa using h

private lemma logN_norm (N : ℕ) (hL : 0 < logN N) : ‖(logN N : ℂ)‖ = logN N := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]

/-- 水平段上第一项的衰减。 -/
private lemma horiz_term1 {N : ℕ} {x T d : ℝ} (hd : 0 < d) (hL : 0 < logN N)
    (hz : d ≤ ‖(↑x + ↑T * I) - (2 : ℂ)‖) :
    ‖-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))
        / ((↑x + ↑T * I) - 2)‖
      ≤ (‖(M1U (paramP N : ℝ) : ℂ)‖ + ‖(constC0 : ℂ)‖ / logN N) / d := by
  have hLnorm := logN_norm N hL
  have hnum : ‖-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))‖
      ≤ ‖(M1U (paramP N : ℝ) : ℂ)‖ + ‖(constC0 : ℂ)‖ / logN N := by
    rw [norm_neg]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_div, hLnorm]
  exact norm_div_le_of_norm_le hnum (by positivity) hd hz

/-- 水平段上第二项（二阶极点）的衰减。 -/
private lemma horiz_term2 {N : ℕ} {x T d : ℝ} (hd : (1 : ℝ) ≤ d) (hL : 0 < logN N)
    (hz : d ≤ ‖(↑x + ↑T * I) - (2 : ℂ)‖) :
    ‖(M1U (paramP N : ℝ) : ℂ)
        / ((logN N : ℂ) * ((↑x + ↑T * I) - 2) ^ 2)‖
      ≤ ‖(M1U (paramP N : ℝ) : ℂ)‖ / logN N / d := by
  have h := norm_div_mul_sq_le (n := (M1U (paramP N : ℝ) : ℂ))
      (z := (↑x + ↑T * I) - (2 : ℂ)) (A := ‖(M1U (paramP N : ℝ) : ℂ)‖)
      (L := logN N) (d := d) (le_refl _) (norm_nonneg _) hL hd hz
  exact h.trans (le_of_eq ((div_div _ _ _).symm))

/-- 第三项。 -/
private lemma horiz_term3 {x T d : ℝ} (hd : 0 < d)
    (hz : d ≤ ‖(↑x + ↑T * I) - (1 : ℂ)‖) :
    ‖(g0 : ℂ) / ((↑x + ↑T * I) - 1)‖ ≤ ‖(g0 : ℂ)‖ / d :=
  norm_div_le_of_norm_le (le_refl _) (norm_nonneg _) hd hz

/-- 第四项（二阶极点）。 -/
private lemma horiz_term4 {N : ℕ} {x T d : ℝ} (hd : (1 : ℝ) ≤ d)
    (hz : d ≤ ‖(↑x + ↑T * I) - (1 : ℂ)‖) :
    ‖((constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) / ((↑x + ↑T * I) - 1) ^ 2‖
      ≤ ‖(constC3 : ℂ)‖ * ‖(M1U (paramP N : ℝ) : ℂ)‖ / d :=
  norm_div_sq_le (n := (constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ))
    (z := (↑x + ↑T * I) - (1 : ℂ))
    (A := ‖(constC3 : ℂ)‖ * ‖(M1U (paramP N : ℝ) : ℂ)‖)
    (by rw [norm_mul]) (by positivity) hd hz

/-- 第五项（零点层，一阶极点 `s = 1 + ρ`）。 -/
private lemma horiz_term5 {N : ℕ} {x T d : ℝ} (hd : 0 < d) (hL : 0 < logN N)
    (hz : ∀ ρ ∈ zetaZeros, d ≤ ‖(↑x + ↑T * I) - (1 + ρ)‖) :
    ‖∑ ρ ∈ zetaZeros,
        ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))
          / ((↑x + ↑T * I) - 1 - ρ)‖
      ≤ (∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖)) / d := by
  classical
  have hLnorm := logN_norm N hL
  have hpt : ∀ ρ ∈ zetaZeros,
      ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) / ((↑x + ↑T * I) - 1 - ρ)‖
      ≤ (‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖)) / d := by
    intro ρ hρ
    have heq : (↑x + ↑T * I) - 1 - ρ = (↑x + ↑T * I) - (1 + ρ) := by ring
    rw [heq]
    have hnum : ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)‖
        ≤ ‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖) := by
      rw [norm_div, norm_mul, hLnorm]
    exact norm_div_le_of_norm_le hnum (by positivity) hd (hz ρ hρ)
  have hsum : ∑ ρ ∈ zetaZeros,
        ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))
          / ((↑x + ↑T * I) - 1 - ρ)‖
      ≤ ∑ ρ ∈ zetaZeros, (‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖)) / d :=
    Finset.sum_le_sum hpt
  have hfac : ∑ ρ ∈ zetaZeros, (‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖)) / d
      = (∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖)) / d := by
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul]
  exact le_trans (norm_sum_le _ _) (hsum.trans (le_of_eq hfac))

/-- 第六项（零点层，一阶极点 `s = ρ`）。 -/
private lemma horiz_term6 {x T d : ℝ} (hd : 0 < d)
    (hz : ∀ ρ ∈ zetaZeros, d ≤ ‖(↑x + ↑T * I) - ρ‖) :
    ‖∑ ρ ∈ zetaZeros,
        (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) / ((↑x + ↑T * I) - ρ)‖
      ≤ (∑ ρ ∈ zetaZeros, ‖(constC3 : ℂ)‖ * ‖(zetaZeroMult ρ : ℂ)‖) / d := by
  classical
  have hpt : ∀ ρ ∈ zetaZeros,
      ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) / ((↑x + ↑T * I) - ρ)‖
      ≤ (‖(constC3 : ℂ)‖ * ‖(zetaZeroMult ρ : ℂ)‖) / d := by
    intro ρ hρ
    have hnum : ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖
      ≤ ‖(constC3 : ℂ)‖ * ‖(zetaZeroMult ρ : ℂ)‖ := by rw [norm_mul, norm_neg]
    exact norm_div_le_of_norm_le hnum (by positivity) hd (hz ρ hρ)
  have hsum : ∑ ρ ∈ zetaZeros,
        ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) / ((↑x + ↑T * I) - ρ)‖
      ≤ ∑ ρ ∈ zetaZeros, (‖(constC3 : ℂ)‖ * ‖(zetaZeroMult ρ : ℂ)‖) / d :=
    Finset.sum_le_sum hpt
  have hfac : ∑ ρ ∈ zetaZeros, (‖(constC3 : ℂ)‖ * ‖(zetaZeroMult ρ : ℂ)‖) / d
      = (∑ ρ ∈ zetaZeros, ‖(constC3 : ℂ)‖ * ‖(zetaZeroMult ρ : ℂ)‖) / d := by
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul]
  exact le_trans (norm_sum_le _ _) (hsum.trans (le_of_eq hfac))

/-- 六项逐点上界的**和**：即 `tildeD31BoxBound N` 的每一格各除一个 `T − 26`。
    单独定义它是为了让主定理的证明里**没有**任何环式归一化（否则 `ring` 在
    含六个复数范数的目标上会超时）。 -/
noncomputable def tildeD31HorizBound (N : ℕ) (T : ℝ) : ℝ :=
  (‖(M1U (paramP N : ℝ) : ℂ)‖ + ‖(constC0 : ℂ)‖ / logN N) / (T - 26)
    + ‖(M1U (paramP N : ℝ) : ℂ)‖ / logN N / (T - 26)
    + ‖(g0 : ℂ)‖ / (T - 26)
    + ‖(constC3 : ℂ)‖ * ‖(M1U (paramP N : ℝ) : ℂ)‖ / (T - 26)
    + (∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖)) / (T - 26)
    + (∑ ρ ∈ zetaZeros, ‖(constC3 : ℂ)‖ * ‖(zetaZeroMult ρ : ℂ)‖) / (T - 26)

/-- `tildeD31` 的全部极点虚部 `≤ 26`，于是水平线上有**真正的** `1/|Im s|` 衰减：
    `‖tildeD31 N (x + T·I)‖ ≤ tildeD31HorizBound N T`（`T ≥ 27`）。 -/
theorem tildeD31_norm_le_horiz_bound {N : ℕ} {x T : ℝ} (hN : 1 < N)
    (hT : (27 : ℝ) ≤ |T|) :
    ‖tildeD31 N (↑x + ↑T * I)‖ ≤ tildeD31HorizBound N |T| := by
  classical
  have hL : (0 : ℝ) < logN N := logN_pos N hN
  have hpos : (0 : ℝ) < |T| - 26 := by
    have := hT; linarith [abs_nonneg T]
  have hge1 : (1 : ℝ) ≤ |T| - 26 := by linarith
  have h2 : |T| - 26 ≤ ‖(↑x + ↑T * I) - (2 : ℂ)‖ :=
    norm_sub_ge_sub (a := (2 : ℂ)) (x := x) (T := T) (R := 26) pole_imabs_le_two
  have h1 : |T| - 26 ≤ ‖(↑x + ↑T * I) - (1 : ℂ)‖ :=
    norm_sub_ge_sub (a := (1 : ℂ)) (x := x) (T := T) (R := 26) pole_imabs_le_one
  have hRho : ∀ ρ ∈ zetaZeros, |T| - 26 ≤ ‖(↑x + ↑T * I) - ρ‖ := fun ρ hρ =>
    norm_sub_ge_sub (a := ρ) (x := x) (T := T) (R := 26) (zetaZeros_imabs_le hρ)
  have hRho1 : ∀ ρ ∈ zetaZeros, |T| - 26 ≤ ‖(↑x + ↑T * I) - (1 + ρ)‖ := fun ρ hρ =>
    norm_sub_ge_sub (a := 1 + ρ) (x := x) (T := T) (R := 26) (pole_imabs_le_add hρ)
  have hT1 := horiz_term1 (N := N) (d := |T| - 26) hpos hL h2
  have hT2 := horiz_term2 (N := N) (d := |T| - 26) hge1 hL h2
  have hT3 := horiz_term3 (d := |T| - 26) hpos h1
  have hT4 := horiz_term4 (N := N) (d := |T| - 26) hge1 h1
  have hT5 := horiz_term5 (N := N) (d := |T| - 26) hpos hL hRho1
  have hT6 := horiz_term6 (d := |T| - 26) hpos hRho
  have h6 := norm_add_le_six_sub
    (a := -((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) / ((↑x + ↑T * I) - 2))
    (b := (M1U (paramP N : ℝ) : ℂ) / ((logN N : ℂ) * ((↑x + ↑T * I) - 2) ^ 2))
    (c := (g0 : ℂ) / ((↑x + ↑T * I) - 1))
    (d := (constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ) / ((↑x + ↑T * I) - 1) ^ 2)
    (e := ∑ ρ ∈ zetaZeros,
        ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) / ((↑x + ↑T * I) - 1 - ρ))
    (f := ∑ ρ ∈ zetaZeros,
        (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) / ((↑x + ↑T * I) - ρ))
  unfold tildeD31 tildeD31HorizBound
  exact h6.trans (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add hT1 hT2) hT3) hT4) hT5) hT6)

/-- 上界与既有粗盒界的关系：`tildeD31HorizBound N T = tildeD31BoxBound N / (T − 26)`。 -/
theorem tildeD31HorizBound_eq_box_div (N : ℕ) (T : ℝ) :
    tildeD31HorizBound N T = tildeD31BoxBound N / (T - 26) := by
  classical
  unfold tildeD31HorizBound tildeD31BoxBound
  rw [Finset.sum_add_distrib]
  ring

/-- **§2gg21 落点**：`‖tildeD31 N (x + T·I)‖ ≤ tildeD31BoxBound N / (T − 26)`。 -/
theorem tildeD31_norm_le_box_div_horiz {N : ℕ} {x T : ℝ} (hN : 1 < N)
    (hT : (27 : ℝ) ≤ |T|) :
    ‖tildeD31 N (↑x + ↑T * I)‖ ≤ tildeD31BoxBound N / (|T| - 26) := by
  classical
  exact (tildeD31_norm_le_horiz_bound hN hT).trans
    (le_of_eq (tildeD31HorizBound_eq_box_div N |T|))

/-! ### §2hh2 —— §2gg20b 的逐点假设由 §2hh 满足

`B N := horizSegProdBound N` 是 §2hh 的 `1/(N·logN N − 26)` 衰减与 Lemma 19.1 的
`P·L²` 形式（`residuePhi_norm_le_P`）之乘积。上、下两条水平段的逐点界在 `N` 充分大时
无条件成立（需要 `27 ≤ N·logN N` 与 `2P² ≤ N`，两者都是 `∀ᶠ`），于是 §2gg20b 的缺口
只剩一条显式实数列渐近。 -/

/-- `B N`：水平段上乘积 `‖tildeD31 N s‖·‖residuePhi N s‖` 的逐点上界。 -/
noncomputable def horizSegProdBound (N : ℕ) : ℝ :=
  tildeD31BoxBound N / ((N : ℝ) * logN N - 26)
    * ((2 * (N : ℝ)) ^ (perronC N - 1)
        * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))

private lemma paramP_nonneg (N : ℕ) : (0 : ℝ) ≤ paramP N := by
  have := paramP_ge_one N
  linarith

/-- `Tendsto (N ↦ N · logN N) = atTop`，于是任意常数最终都被它超过。 -/
private lemma tendsto_mul_logN_atTop : Tendsto (fun N : ℕ => (N : ℝ) * logN N) atTop atTop := by
  refine Filter.tendsto_atTop.mpr fun B => ?_
  have h1 : ∀ᶠ (N : ℕ) in atTop, max B (3 : ℝ) ≤ (N : ℝ) :=
    (Filter.tendsto_atTop.mp tendsto_natCast_atTop_atTop) (max B 3)
  filter_upwards [h1] with N hN
  have hB3 : (3 : ℝ) ≤ (N : ℝ) := le_trans (le_max_right B 3) hN
  have hN3 : 3 ≤ N := by exact_mod_cast hB3
  have hL : (1 : ℝ) ≤ logN N := (one_lt_logN_of_three_le N hN3).le
  have h2 : (B : ℝ) ≤ (N : ℝ) := le_trans (le_max_left B 3) hN
  have h3 : (N : ℝ) ≤ (N : ℝ) * logN N := by
    calc (N : ℝ) = (N : ℝ) * 1 := by ring
      _ ≤ (N : ℝ) * logN N := mul_le_mul_of_nonneg_left hL (by positivity)
  exact le_trans h2 h3

private lemma eventually_27_le_mul_logN :
    ∀ᶠ (N : ℕ) in atTop, (27 : ℝ) ≤ (N : ℝ) * logN N :=
  tendsto_atTop.mp tendsto_mul_logN_atTop 27

private lemma eventually_52_le_mul_logN :
    ∀ᶠ (N : ℕ) in atTop, (52 : ℝ) ≤ (N : ℝ) * logN N :=
  tendsto_atTop.mp tendsto_mul_logN_atTop 52

/-- strip `[perronChalf N, perronC N]` 内的实部满足 `1 ≤ x ≤ perronC N`（`N ≥ 3`）。 -/
private lemma strip_re_bounds {N : ℕ} (hN : 3 ≤ N) {x : ℝ}
    (hx : x ∈ Set.Icc (T31g.perronChalf N) (perronC N)) :
    (1 : ℝ) ≤ x ∧ x ≤ perronC N := by
  have hL1 : (1 : ℝ) < logN N := one_lt_logN_of_three_le N hN
  have hcf : (2 : ℝ) ≤ T31g.perronChalf N := by
    show (2 : ℝ) ≤ 2 + Real.log (logN N) / (2 * logN N)
    refine le_add_of_nonneg_right ?_
    exact div_nonneg (Real.log_nonneg hL1.le) (by positivity)
  have h1cf : (1 : ℝ) ≤ T31g.perronChalf N := le_trans (by norm_num) hcf
  exact ⟨le_trans h1cf hx.1, hx.2⟩

/-- `Real.log (2N) ≤ 2 · logN N`（`N ≥ 3`）。 -/
private lemma log_two_mul_le (N : ℕ) (hN : 3 ≤ N) :
    Real.log (2 * (N : ℝ)) ≤ 2 * logN N := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
  have h2 : (0 : ℝ) < (2 : ℝ) := by norm_num
  have hlog : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log (N : ℝ) :=
    Real.log_mul (by positivity) (by positivity)
  have h2lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hL0 : (0 : ℝ) ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  have hlogN : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN2
  rw [hlog, logN]
  linarith [Real.log_two_lt_d9]

/-- 水平段上 `Φ` 的 Lemma 19.1 界（strip 内 `Re s ≤ perronC N`，`2P² ≤ N`）。 -/
private lemma norm_residuePhi_le_horiz {N : ℕ} (hN : 3 ≤ N)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) {x T : ℝ}
    (hx : x ∈ Set.Icc (T31g.perronChalf N) (perronC N)) :
    ‖residuePhi N (x + (T : ℂ) * I)‖
      ≤ (2 * (N : ℝ)) ^ (perronC N - 1)
        * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
  classical
  obtain ⟨hx1, hx2⟩ := strip_re_bounds hN hx
  have hre : (x + (T : ℂ) * I).re = x := by
    simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
  have hbase : (1 : ℝ) ≤ 2 * (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    linarith
  have h1 := residuePhi_norm_le_P N (x + (T : ℂ) * I) (by rw [hre]; exact hx1) hP
  have hrpow : (2 * (N : ℝ)) ^ (x - 1) ≤ (2 * (N : ℝ)) ^ (perronC N - 1) :=
    Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
  rw [hre] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hrpow
    (add_nonneg zero_le_one
      (mul_nonneg (mul_nonneg (paramP_nonneg N) (by positivity)) (pow_two_nonneg _))))

/-- **上水平段逐点界**。 -/
theorem tildeD31_mul_residuePhi_norm_le_horiz_upper {N : ℕ} (hN : 3 ≤ N)
    (hT : (27 : ℝ) ≤ (N : ℝ) * logN N)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) {x : ℝ}
    (hx : x ∈ Set.Icc (T31g.perronChalf N) (perronC N)) :
    ‖tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)‖
      * ‖residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖ ≤ horizSegProdBound N := by
  classical
  have hL : (0 : ℝ) < logN N := logN_pos N (by omega : 1 < N)
  have hpos : (0 : ℝ) ≤ (N : ℝ) * logN N := by positivity
  have hd : (0 : ℝ) < (N : ℝ) * logN N - 26 := by linarith
  have hD : ‖tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)‖
      ≤ tildeD31BoxBound N / ((N : ℝ) * logN N - 26) := by
    have := tildeD31_norm_le_box_div_horiz (N := N) (x := x)
      (T := (N : ℝ) * logN N) (hN := by omega) (hT := by
        rw [abs_of_nonneg hpos]; exact hT)
    simpa [abs_of_nonneg hL.le] using this
  have hΦ : ‖residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖
      ≤ (2 * (N : ℝ)) ^ (perronC N - 1)
        * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
    simpa using norm_residuePhi_le_horiz hN hP (T := (N : ℝ) * logN N) hx
  refine mul_le_mul hD hΦ (norm_nonneg _)
    (div_nonneg (tildeD31BoxBound_nonneg N hL) hd.le)

/-- **下水平段逐点界**。 -/
theorem tildeD31_mul_residuePhi_norm_le_horiz_lower {N : ℕ} (hN : 3 ≤ N)
    (hT : (27 : ℝ) ≤ (N : ℝ) * logN N)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) {x : ℝ}
    (hx : x ∈ Set.Icc (T31g.perronChalf N) (perronC N)) :
    ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖
      * ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖ ≤ horizSegProdBound N := by
  classical
  have hL : (0 : ℝ) < logN N := logN_pos N (by omega : 1 < N)
  have hpos : (0 : ℝ) ≤ (N : ℝ) * logN N := by positivity
  have hd : (0 : ℝ) < (N : ℝ) * logN N - 26 := by linarith
  have hD : ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖
      ≤ tildeD31BoxBound N / ((N : ℝ) * logN N - 26) := by
    have h := tildeD31_norm_le_box_div_horiz (N := N) (x := x)
      (T := -((N : ℝ) * logN N)) (hN := by omega)
      (hT := by rw [abs_neg, abs_of_nonneg hpos]; exact hT)
    have hden : |-((N : ℝ) * logN N)| - 26 = (N : ℝ) * logN N - 26 := by
      rw [abs_neg, abs_of_nonneg hpos]
    rw [hden] at h
    simpa using h
  have hΦ : ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖
      ≤ (2 * (N : ℝ)) ^ (perronC N - 1)
        * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
    simpa using norm_residuePhi_le_horiz hN hP (T := -((N : ℝ) * logN N)) hx
  refine mul_le_mul hD hΦ (norm_nonneg _)
    (div_nonneg (tildeD31BoxBound_nonneg N hL) hd.le)

/-- **§2hh2 落点**：逐点一侧已无条件证明，缺口只剩 `horizSegProdBound` 的渐近。 -/
theorem perronHSegL1_seq_o_of_horizSegProdBound_o
    (hB : Tendsto (fun N : ℕ => horizSegProdBound N * (Real.log (logN N) / (2 * logN N))
        / ((N : ℝ) / logN N)) atTop (nhds 0)) : T31g.perronHSegL1_seq_o T31g.perronChalf := by
  have hf : ∀ᶠ (N : ℕ) in atTop, (27 : ℝ) ≤ (N : ℝ) * logN N
      ∧ 2 * paramP N * paramP N ≤ (N : ℝ) ∧ 3 ≤ N := by
    filter_upwards [eventually_27_le_mul_logN, CrossTerm.eventually_two_paramP_sq_le_N,
        eventually_ge_atTop (3 : ℕ)] with N h1 h2 h3
    exact ⟨h1, h2, h3⟩
  refine T31g.perronHSegL1_seq_o_of_eventually_pointwise_bound hB ?_ ?_
  · exact hf.mono fun N hN => fun x hx =>
      tildeD31_mul_residuePhi_norm_le_horiz_upper hN.2.2 hN.1 hN.2.1 hx
  · exact hf.mono fun N hN => fun x hx =>
      tildeD31_mul_residuePhi_norm_le_horiz_lower hN.2.2 hN.1 hN.2.1 hx

/-! ### §2hh3 —— 那条实数列渐近成立

`horizSegProdBound N = O(P·L·(1 + P·L²))`，故乘上条宽 `logL/(2L)` 再除 `N/L` 之后是
`O((P·L² + P²·L⁴)/N) → 0`（`tendsto_P_pow_mul_poly_div_N`）。于是围道移动的
水平段 `L¹` 缺口 `perronHSegL1_seq_o perronChalf` **无条件闭合**。 -/

/-- 绝对常数非负（后面所有不等式都要用）。 -/
private lemma tildeD31BoxConst_nonneg : (0 : ℝ) ≤ tildeD31BoxConst := by
  unfold tildeD31BoxConst
  positivity

/-- `(2N)^{perronC N − 1} ≤ 2N·(logN N)²`（`N ≥ 3`）：条宽 `logL/L` 只带来 `L²` 的开销。 -/
private lemma rpow_perronC_le (N : ℕ) (hN : 3 ≤ N) :
    (2 * (N : ℝ)) ^ (perronC N - 1) ≤ 2 * (N : ℝ) * (logN N) ^ 2 := by
  have hL : (1 : ℝ) < logN N := one_lt_logN_of_three_le N hN
  have hLp : (0 : ℝ) < logN N := by linarith
  have hpos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hpe : perronC N - 1 = 1 + Real.log (logN N) / logN N := by
    show (2 + Real.log (logN N) / logN N) - 1 = 1 + Real.log (logN N) / logN N
    ring
  have hkey : (Real.log (logN N) / logN N) * Real.log (2 * (N : ℝ))
      ≤ 2 * Real.log (logN N) := by
    have hkd : (0 : ℝ) ≤ Real.log (logN N) / logN N :=
      div_nonneg (Real.log_nonneg hL.le) hLp.le
    have h := mul_le_mul_of_nonneg_left (log_two_mul_le N hN) hkd
    have h2 : (Real.log (logN N) / logN N) * (2 * logN N) = 2 * Real.log (logN N) := by
      field_simp [ne_of_gt hLp]
    linarith
  have heq : (2 * (N : ℝ)) ^ (Real.log (logN N) / logN N)
      = Real.exp ((Real.log (logN N) / logN N) * Real.log (2 * (N : ℝ))) := by
    rw [Real.rpow_def_of_pos hpos, mul_comm]
  have hsqr : Real.exp (2 * Real.log (logN N)) = (logN N) ^ 2 := by
    rw [show (2 : ℝ) * Real.log (logN N) = Real.log (logN N) + Real.log (logN N) by ring,
      Real.exp_add, Real.exp_log hLp]
    exact (pow_two _).symm
  rw [hpe, Real.rpow_add hpos, Real.rpow_one, heq]
  refine mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hkey).trans (le_of_eq hsqr))
    (le_of_lt hpos)

/-- `1 + P·(2/π)·(1 + log(N+1))² ≤ 1 + 9·P·(logN N)²`（`N ≥ 3`）。 -/
private lemma kappa_factor_le (N : ℕ) (hN : 3 ≤ N) :
    1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
      ≤ 1 + 9 * paramP N * (logN N) ^ 2 := by
  have hL : (1 : ℝ) < logN N := one_lt_logN_of_three_le N hN
  have hP0 : (0 : ℝ) ≤ paramP N := paramP_nonneg N
  have h2pi : (2 : ℝ) / Real.pi ≤ 1 := (div_le_one (by positivity)).mpr (by
    linarith [Real.pi_gt_three])
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hle : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    push_cast
    linarith
  have hlog : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
    Real.log_le_log (by positivity) hle
  have hL2 : Real.log (2 * (N : ℝ)) ≤ 2 * logN N := log_two_mul_le N hN
  have h1 : (1 : ℝ) + Real.log ((N + 1 : ℕ) : ℝ) ≤ 1 + 2 * logN N := by linarith [hlog, hL2]
  have hq0 : (0 : ℝ) ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by
    refine add_nonneg zero_le_one (Real.log_nonneg ?_)
    have : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact this
  have hsq : (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ (1 + 2 * logN N) ^ 2 :=
    pow_le_pow_left₀ hq0 h1 2
  have h10 : (0 : ℝ) ≤ 1 + 2 * logN N := by linarith [hL]
  have hsq2 : (1 + 2 * logN N) ^ 2 ≤ 9 * (logN N) ^ 2 := by
    have h : (1 : ℝ) + 2 * logN N ≤ 3 * logN N := by linarith
    calc (1 + 2 * logN N) ^ 2 ≤ (3 * logN N) ^ 2 := pow_le_pow_left₀ h10 h 2
      _ = 9 * (logN N) ^ 2 := by ring
  have h20 : (0 : ℝ) ≤ (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by positivity
  have hP1 : (0 : ℝ) ≤ paramP N * 1 := mul_nonneg hP0 zero_le_one
  have h3 : paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
      ≤ paramP N * 1 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2pi hP0) h20
  have h4 : paramP N * 1 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
      ≤ paramP N * 1 * (9 * (logN N) ^ 2) :=
    mul_le_mul_of_nonneg_left (hsq.trans hsq2) hP1
  have hmain : paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
      ≤ 9 * paramP N * (logN N) ^ 2 :=
    (le_trans h3 h4).trans (le_of_eq (by ring))
  linarith

/-- `⌈paramP N⌉₊ + 1 ≤ 3 · paramP N`。 -/
private lemma ceil_paramP_add_le (N : ℕ) : (⌈paramP N⌉₊ : ℝ) + 1 ≤ 3 * paramP N := by
  have hP1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
  have hc := Nat.ceil_lt_add_one (le_of_lt (by linarith : (0 : ℝ) < paramP N))
  linarith

/-- 最终的单项控制：`horizSegProdBound N ≤ 12·C·P·L·(1 + 9·P·L²)`（`N` 充分大），
    其中 `C = tildeD31BoxConst`、`P = paramP N`、`L = logN N`。 -/
private lemma eventually_horizSegProdBound_le : ∀ᶠ (N : ℕ) in atTop,
    horizSegProdBound N
      ≤ 12 * tildeD31BoxConst * paramP N * logN N * (1 + 9 * paramP N * (logN N) ^ 2) := by
  filter_upwards [eventually_52_le_mul_logN, eventually_ge_atTop 3] with N hN52 hN3
  have hL : (0 : ℝ) < logN N := logN_pos N (by omega : 1 < N)
  have hL1 : (1 : ℝ) ≤ logN N := (one_lt_logN_of_three_le N hN3).le
  have hNL : (0 : ℝ) < (N : ℝ) * logN N := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    linarith [hL]
  have hd : (0 : ℝ) < (N : ℝ) * logN N - 26 := by linarith
  have hC : (0 : ℝ) ≤ tildeD31BoxConst := tildeD31BoxConst_nonneg
  have hP0 : (0 : ℝ) ≤ paramP N := paramP_nonneg N
  have hnonneg : 0 ≤ (2 * (N : ℝ)) ^ (perronC N - 1) := by positivity
  have hbox2 : tildeD31BoxBound N ≤ 3 * tildeD31BoxConst * paramP N :=
    (tildeD31BoxBound_le N hL1).trans
      ((mul_le_mul_of_nonneg_left (ceil_paramP_add_le N) hC).trans
        (le_of_eq (by ring : tildeD31BoxConst * (3 * paramP N) = 3 * tildeD31BoxConst * paramP N)))
  have hinv : ((N : ℝ) * logN N - 26)⁻¹ ≤ 2 / ((N : ℝ) * logN N) := by
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have h2 : (2 : ℝ) / ((N : ℝ) * logN N) = ((N : ℝ) * logN N / 2)⁻¹ := by field_simp
    rw [h2, inv_le_inv₀ hd (div_pos hNL zero_lt_two)]
    linarith
  have hrpow := rpow_perronC_le N hN3
  have hfac := kappa_factor_le N hN3
  have hpos2 : (0 : ℝ) < 2 * (N : ℝ) := by
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    linarith
  have hq0 : (0 : ℝ) ≤ 1 + paramP N * (2 / Real.pi)
      * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
    refine add_nonneg zero_le_one
      (mul_nonneg (mul_nonneg (paramP_nonneg N) (by positivity)) (by positivity))
  have hL20 : (0 : ℝ) ≤ (logN N) ^ 2 := pow_two_nonneg _
  have hR2 : (0 : ℝ) ≤ 1 + 9 * paramP N * (logN N) ^ 2 :=
    add_nonneg zero_le_one
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) hP0) hL20)
  have hRD : (2 * (N : ℝ)) ^ (perronC N - 1) * (1 + paramP N * (2 / Real.pi)
      * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
      ≤ (2 * (N : ℝ) * (logN N) ^ 2) * (1 + 9 * paramP N * (logN N) ^ 2) :=
    mul_le_mul hrpow hfac hq0 (mul_nonneg (le_of_lt hpos2) hL20)
  have hC0 : (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (perronC N - 1) *
      (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) :=
    mul_nonneg hnonneg hq0
  have hAD : tildeD31BoxBound N * ((N : ℝ) * logN N - 26)⁻¹
      ≤ (3 * tildeD31BoxConst * paramP N) * (2 / ((N : ℝ) * logN N)) :=
    mul_le_mul hbox2 hinv (inv_nonneg.mpr hd.le)
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hC) hP0)
  have hA0 : (0 : ℝ) ≤ tildeD31BoxBound N * ((N : ℝ) * logN N - 26)⁻¹ :=
    mul_nonneg (tildeD31BoxBound_nonneg N hL) (inv_nonneg.mpr hd.le)
  have hD2 : (0 : ℝ) ≤ (3 * tildeD31BoxConst * paramP N) * (2 / ((N : ℝ) * logN N)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hC) hP0)
      (div_nonneg zero_le_two hNL.le)
  have h1 : horizSegProdBound N
      = tildeD31BoxBound N * ((N : ℝ) * logN N - 26)⁻¹
        * ((2 * (N : ℝ)) ^ (perronC N - 1) * (1 + paramP N * (2 / Real.pi)
          * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) := by
    unfold horizSegProdBound
    rw [div_eq_mul_inv]
  have h2 : (3 * tildeD31BoxConst * paramP N) * (2 / ((N : ℝ) * logN N))
      * ((2 * (N : ℝ) * (logN N) ^ 2) * (1 + 9 * paramP N * (logN N) ^ 2))
      = 12 * tildeD31BoxConst * paramP N * logN N
        * (1 + 9 * paramP N * (logN N) ^ 2) := by
    field_simp
    ring
  rw [h1]
  exact (mul_le_mul hAD hRD hC0 hD2).trans (le_of_eq h2)

/-- **§2hh3 (1)**：唯一剩下的实数列渐近 `horizSegProdBound N · logL/(2L) = o(N/L)` 成立。 -/
private lemma horizSegProdBound_o : Tendsto (fun N : ℕ => horizSegProdBound N
    * (Real.log (logN N) / (2 * logN N)) / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hC : (0 : ℝ) ≤ tildeD31BoxConst := tildeD31BoxConst_nonneg
  have heq : (fun N : ℕ => horizSegProdBound N * (Real.log (logN N) / (2 * logN N))
      / ((N : ℝ) / logN N)) =ᶠ[atTop]
      (fun N : ℕ => horizSegProdBound N * Real.log (logN N) / (2 * (N : ℝ))) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hL : (0 : ℝ) < logN N := logN_pos N (by omega : 1 < N)
    have hN0 : (0 : ℝ) < (N : ℝ) := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    field_simp
  have hlogL : ∀ᶠ (N : ℕ) in atTop, Real.log (logN N) ≤ logN N := by
    filter_upwards [eventually_ge_atTop 3] with N hN
    have hL : (0 : ℝ) < logN N := logN_pos N (by omega : 1 < N)
    exact (Real.log_le_sub_one_of_pos hL).trans (by linarith)
  have hmain : ∀ᶠ (N : ℕ) in atTop, horizSegProdBound N * Real.log (logN N) / (2 * (N : ℝ))
      ≤ 6 * tildeD31BoxConst * (paramP N * (logN N) ^ 2
        + 9 * (paramP N) ^ 2 * (logN N) ^ 4) / (N : ℝ) := by
    filter_upwards [eventually_horizSegProdBound_le, hlogL, eventually_ge_atTop 3]
        with N hB hlg hN3
    have hL : (0 : ℝ) < logN N := logN_pos N (by omega : 1 < N)
    have hL1 : (1 : ℝ) ≤ logN N := (one_lt_logN_of_three_le N hN3).le
    have hN0 : (0 : ℝ) < (N : ℝ) := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      linarith
    have hP0 : (0 : ℝ) ≤ paramP N := paramP_nonneg N
    have hstep : horizSegProdBound N * Real.log (logN N)
        ≤ 12 * tildeD31BoxConst * (paramP N * (logN N) ^ 2
          + 9 * (paramP N) ^ 2 * (logN N) ^ 4) := by
      have h1 : horizSegProdBound N * Real.log (logN N)
          ≤ (12 * tildeD31BoxConst * paramP N * logN N
            * (1 + 9 * paramP N * (logN N) ^ 2)) * Real.log (logN N) :=
        mul_le_mul_of_nonneg_right hB (Real.log_nonneg hL1)
      have h2 : (12 * tildeD31BoxConst * paramP N * logN N
          * (1 + 9 * paramP N * (logN N) ^ 2)) * Real.log (logN N)
          ≤ (12 * tildeD31BoxConst * paramP N * logN N
            * (1 + 9 * paramP N * (logN N) ^ 2)) * logN N :=
        mul_le_mul_of_nonneg_left hlg (by positivity)
      have h3 : (12 * tildeD31BoxConst * paramP N * logN N
          * (1 + 9 * paramP N * (logN N) ^ 2)) * logN N
          = 12 * tildeD31BoxConst * (paramP N * (logN N) ^ 2
            + 9 * (paramP N) ^ 2 * (logN N) ^ 4) := by ring
      linarith
    have hdiv : horizSegProdBound N * Real.log (logN N) / (2 * (N : ℝ))
        ≤ 12 * tildeD31BoxConst * (paramP N * (logN N) ^ 2
          + 9 * (paramP N) ^ 2 * (logN N) ^ 4) / (2 * (N : ℝ)) :=
      div_le_div_of_nonneg_right hstep (by positivity)
    have h6 : 12 * tildeD31BoxConst * (paramP N * (logN N) ^ 2
        + 9 * (paramP N) ^ 2 * (logN N) ^ 4) / (2 * (N : ℝ))
        = 6 * tildeD31BoxConst * (paramP N * (logN N) ^ 2
          + 9 * (paramP N) ^ 2 * (logN N) ^ 4) / (N : ℝ) := by
      field_simp
      ring
    linarith
  have hnonneg : ∀ᶠ (N : ℕ) in atTop,
      0 ≤ horizSegProdBound N * Real.log (logN N) / (2 * (N : ℝ)) := by
    filter_upwards [eventually_52_le_mul_logN, eventually_ge_atTop 3] with N hN52 hN3
    have hL : (0 : ℝ) < logN N := logN_pos N (by omega : 1 < N)
    have hN0 : (0 : ℝ) < (N : ℝ) := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      linarith
    refine div_nonneg (mul_nonneg ?_ (Real.log_nonneg (one_lt_logN_of_three_le N hN3).le))
      (by positivity)
    refine mul_nonneg (div_nonneg (tildeD31BoxBound_nonneg N hL) (by linarith))
      (mul_nonneg (le_of_lt (by positivity))
        (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (paramP_nonneg N)
          (by positivity)) (pow_two_nonneg _))))
  have ht1 : Tendsto (fun N : ℕ => paramP N * (logN N) ^ 2 / (N : ℝ)) atTop (nhds 0) := by
    have := CrossTerm.tendsto_P_pow_mul_poly_div_N (1 : ℝ) (2 : ℝ) (by norm_num) (by norm_num)
    convert this using 1
    funext N
    simp only [logN, Real.rpow_one, ← Real.rpow_two]
  have ht2 : Tendsto (fun N : ℕ => (paramP N) ^ 2 * (logN N) ^ 4 / (N : ℝ)) atTop (nhds 0) := by
    have := CrossTerm.tendsto_P_pow_mul_poly_div_N (2 : ℝ) (4 : ℝ) (by norm_num) (by norm_num)
    convert this using 1
    funext N
    simp only [logN, ← Real.rpow_natCast, Nat.cast_ofNat]
  have hg : Tendsto (fun N : ℕ => 6 * tildeD31BoxConst * (paramP N * (logN N) ^ 2
      + 9 * (paramP N) ^ 2 * (logN N) ^ 4) / (N : ℝ)) atTop (nhds 0) := by
    have h1 : (fun N : ℕ => 6 * tildeD31BoxConst * (paramP N * (logN N) ^ 2
        + 9 * (paramP N) ^ 2 * (logN N) ^ 4) / (N : ℝ))
        = (fun N : ℕ => (6 * tildeD31BoxConst) * (paramP N * (logN N) ^ 2 / (N : ℝ))
          + (6 * tildeD31BoxConst * 9) * ((paramP N) ^ 2 * (logN N) ^ 4 / (N : ℝ))) := by
      funext N
      by_cases hz : (N : ℝ) = 0
      · simp [hz]
      · field_simp
    rw [h1]
    have hlim := Tendsto.add (Tendsto.const_mul (6 * tildeD31BoxConst) ht1)
      (Tendsto.const_mul (6 * tildeD31BoxConst * 9) ht2)
    rw [show (6 * tildeD31BoxConst) * (0 : ℝ) + (6 * tildeD31BoxConst * 9) * (0 : ℝ) = (0 : ℝ)
      by norm_num] at hlim
    exact hlim
  have hz : Tendsto (fun N : ℕ => horizSegProdBound N * Real.log (logN N) / (2 * (N : ℝ)))
      atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [hnonneg, hmain] with N h0 hB
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact hB
  exact Tendsto.congr' heq.symm hz

/-- **§2hh3 主定理**：围道移动的水平段 `L¹` 缺口 `perronHSegL1_seq_o perronChalf`
    **无条件闭合**（`Vmin_31_perron_axiom` 仍未被触碰，仍是仓库的公理）。 -/
theorem perronHSegL1_seq_o_perronChalf : T31g.perronHSegL1_seq_o T31g.perronChalf :=
  perronHSegL1_seq_o_of_horizSegProdBound_o horizSegProdBound_o

/-- **§2hh4**：§2gg20a 的唯一非平凡假设 `perronHSegL1_seq_o perronChalf` 已被 §2hh3 证明，
    于是**模型竖线**（横坐标 `perronChalf N`、高度 `± N·logN N` 的竖直段减去留点项）
    的贡献是 `o(N / logN N)`——本定理剩下的非常规输入只有 `perronConvRight_o`
    继承的文献输入 `pnt_effective`（见 `#print axioms`）。 -/
theorem vertSegAsym_model_line_perronChalf_o_uncond :
    Tendsto (fun N : ℕ =>
        ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (T31g.perronChalf N)
            (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  T31g.vertSegAsym_model_line_perronChalf_o perronHSegL1_seq_o_perronChalf

/-- **§2hh5（模型侧移动围道的总预算）**：§2hh3 的两条水平段 + §2hh4 的模型竖线合成一句——
    把矩形围道的左边界从 `perronC N` 移到 `perronChalf N` 之后，**模型被积函数**
    `tildeD31 N s · residuePhi N s` 在新围道三条边（上水平、下水平、模型竖线）上的
    质量之和是 `o(N / logN N)`。这是论文 Appendix B 里"围道移动不产生额外质量"这一步的
    模型侧完整形式。

    真实被积函数一侧的对应陈述（`genuineHSegL1_o` PTI:6995、`vlineL1Gap_o` PTI:6979、
    `modelLineReplace_o` PTI:6737）还需要真实 `d31PerronIntegrand` 的零点无关区域型
    `L^∞`/`L¹` 输入，Mathlib 与本仓库都没有——所以 `Vmin_31_perron_axiom` 仍保留为公理。 -/
theorem modelMovedContourL1_o :
    Tendsto (fun N : ℕ =>
        ‖vertSegAsym (fun s => tildeD31 N s * residuePhi N s) (T31g.perronChalf N)
            (-((N : ℝ) * logN N)) ((N : ℝ) * logN N)‖ / ((N : ℝ) / logN N)
        + ((∫ x : ℝ in T31g.perronChalf N..perronC N,
                ‖tildeD31 N (x + (((N : ℝ) * logN N) : ℂ) * I)‖
                  * ‖residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖) / ((N : ℝ) / logN N)
            + (∫ x : ℝ in T31g.perronChalf N..perronC N,
                ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖
                  * ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖) / ((N : ℝ) / logN N)))
      atTop (nhds 0) := by
  classical
  simpa using Tendsto.add vertSegAsym_model_line_perronChalf_o_uncond
    (perronHSegL1_seq_o_perronChalf : T31g.perronHSegL1_seq_o T31g.perronChalf)

/-! §2yy — `Vmin_31_perron_axiom` 的定位：围道/留数那一半在仓库里**已经是定理**。

`Chapter19_ZeroResidual.lean:644` 的公理把自己写成"截断 Perron 公式 + 留数定理 + 围道截断误差"
三件事的合体。本模块 §2hh–§2hh5 独立重做了围道移动所需的解析估计；把它和仓库里
**已证**的两条 centered 桥引理对接后可以发现：合体里的后两件事
（留数定理、把矩形边界积分认成 `R₁ + o(N/L)`）不需要任何新公理，
也不需要 RH 型假设 `zeta_zeros_critical_strip`：

* `centeredTildeD31_phi_contour_sub_R1_o_of_NL`（`PerronCenteredContour.lean:542`）：
  `rectBoundary (tildeD31·Φ) a b T / (2πi) = centeredR1 + o(N/L)`；
* `centeredR1_sub_R1_o_of_NL`（`PerronCenteredR1.lean:1253`）：`centeredR1 = R₁ + o(N/L)`；
* 同文件的 `centeredTildeD31_sub_D31_phi_vertSeg_shift` 已经给出**显式的围道移动恒等式**
  （`b` 侧竖段 = `a` 侧竖段 + 上下两条水平段 + `2πi·`留数和），正是论文 Appendix B.2 的形状。

于是 `Vmin_31_perron_axiom` 尚未被证明的部分只剩一件事：把主弧上的
`V^{(3,1)}` 认成这个矩形边界积分（论文 Appendix B.1+B.3 的截断 Perron 反转）。
下面把它写成具名缺口 `typeI_perronRectInversion_o`，并证明归约定理。 -/

/-- **§2yy 具名缺口**（截断 Perron 反转，矩形边界版）：

`V^{(3,1)}(N) - rectBoundary(tildeD31·Φ; a,b,T)/(2πi) = o(N/log N)`。

这是本模块认定的、`Vmin_31_perron_axiom` 中唯一尚未在仓库里证明的内容。 -/
noncomputable def typeI_perronRectInversion_o (a b T : ℝ) : Prop :=
  Tendsto (fun N : ℕ =>
      ‖VminComp (majorArcs N) N 3 1
        - rectBoundary (fun s => tildeD31 N s * centeredResiduePhiExt N s) a b T
          / (2 * (Real.pi : ℂ) * Complex.I)‖ / ((N : ℝ) / logN N))
    atTop (nhds 0)

/-- **§2yy：`Vmin_31_perron_axiom` 的结论 ⟸ 只剩 Perron 反转缺口。**

与 §2x 的 `Vmin_31_perron_of_d31_perronInversion`（额外需要 RH 型假设 `hZ`）相比，
本归约**不需要** `hZ`：留数一侧完全由 `PerronCenteredContour`/`PerronCenteredR1`
中已证的引理承担，它们只吃 `pnt_effective`。 -/
theorem Vmin_31_perron_of_perronRectInversion {a b T : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T)
    (hρ : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T)
    (h1ρ : ∀ ρ ∈ zetaZeros,
      a < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T)
    (hgap : typeI_perronRectInversion_o a b T) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  set C : ℕ → ℂ := fun N =>
    rectBoundary (fun s => tildeD31 N s * centeredResiduePhiExt N s) a b T
      / (2 * (Real.pi : ℂ) * Complex.I)
  have hc : Tendsto (fun N : ℕ => ‖C N - centeredR1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
    centeredTildeD31_phi_contour_sub_R1_o_of_NL h2 h1 hρ h1ρ
  have hcr := centeredR1_sub_R1_o_of_NL
  have hsum : Tendsto (fun N : ℕ =>
      (‖VminComp (majorArcs N) N 3 1 - C N‖ + ‖C N - centeredR1 N‖
        + ‖centeredR1 N - R1 N‖) / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    convert hgap.add hc |>.add hcr using 1
    · funext N
      rw [add_div, add_div]
    · simp
  have hden : ∀ᶠ N : ℕ in atTop, 0 ≤ (N : ℝ) / logN N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    refine div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg ?_)
    exact_mod_cast (by omega : (1 : ℕ) ≤ N)
  refine squeeze_zero_norm'
    (f := fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [hden] with N hden
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden)]
  refine div_le_div_of_nonneg_right ?_ hden
  have h3 : VminComp (majorArcs N) N 3 1 - R1 N
      = (VminComp (majorArcs N) N 3 1 - C N) + (C N - centeredR1 N)
        + (centeredR1 N - R1 N) := by
    unfold C
    ring
  rw [h3]
  exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)

/-- **§2yy 收尾：缺口 ⟹ 论文 Theorem 19.6 的目标。**
`Vmin_31_perron_axiom` 被完全绕开；剩下的公理输入只有
`zeta_zeros_critical_strip`（用于 `R₁ = o(N/L)`）与 `pnt_effective`。 -/
theorem Vmin_31_target_of_perronRectInversion
    (hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1) {a b T : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T)
    (hρ : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T)
    (h1ρ : ∀ ρ ∈ zetaZeros,
      a < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T)
    (hgap : typeI_perronRectInversion_o a b T) :
    Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 3 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_target hZ (Vmin_31_perron_of_perronRectInversion h2 h1 hρ h1ρ hgap)

/-- **§2yy 逆方向**：公理结论（连同两条已证的 centered 桥）⟹ 具名缺口。
与 `Vmin_31_perron_of_perronRectInversion` 合起来给出下面的等价性。 -/
theorem perronRectInversion_of_Vmin_31_perron {a b T : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T)
    (hρ : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T)
    (h1ρ : ∀ ρ ∈ zetaZeros,
      a < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T)
    (h : Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0)) :
    typeI_perronRectInversion_o a b T := by
  set C : ℕ → ℂ := fun N =>
    rectBoundary (fun s => tildeD31 N s * centeredResiduePhiExt N s) a b T
      / (2 * (Real.pi : ℂ) * Complex.I)
  have hc : Tendsto (fun N : ℕ => ‖C N - centeredR1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
    centeredTildeD31_phi_contour_sub_R1_o_of_NL h2 h1 hρ h1ρ
  have hcr := centeredR1_sub_R1_o_of_NL
  have hsum : Tendsto (fun N : ℕ =>
      (‖VminComp (majorArcs N) N 3 1 - R1 N‖ + ‖R1 N - centeredR1 N‖
        + ‖centeredR1 N - C N‖) / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    have h1' : Tendsto (fun N : ℕ => ‖R1 N - centeredR1 N‖ / ((N : ℝ) / logN N))
        atTop (nhds 0) := by
      convert hcr using 1
      funext N
      rw [norm_sub_rev]
    have h2' : Tendsto (fun N : ℕ => ‖centeredR1 N - C N‖ / ((N : ℝ) / logN N))
        atTop (nhds 0) := by
      convert hc using 1
      funext N
      rw [norm_sub_rev]
    convert h.add (h1'.add h2') using 1
    · funext N
      rw [add_div, add_div, add_assoc]
    · simp
  have hden : ∀ᶠ N : ℕ in atTop, 0 ≤ (N : ℝ) / logN N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    refine div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg ?_)
    exact_mod_cast (by omega : (1 : ℕ) ≤ N)
  refine squeeze_zero_norm' (f := fun N : ℕ =>
      ‖VminComp (majorArcs N) N 3 1 - C N‖ / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [hden] with N hden
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden)]
  refine div_le_div_of_nonneg_right ?_ hden
  have h3 : VminComp (majorArcs N) N 3 1 - C N
      = (VminComp (majorArcs N) N 3 1 - R1 N) + (R1 N - centeredR1 N)
        + (centeredR1 N - C N) := by
    unfold C
    ring
  rw [h3]
  exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)

/-- **§2yy 等价性**：在两条已证 centered 桥之下，`Vmin_31_perron_axiom` 的陈述与
"截断 Perron 反转"缺口 `typeI_perronRectInversion_o` **逻辑等价**。
也就是说：公理里属于复分析（围道移动 + 留数定理 + 围道截断）的部分已经是定理，
它的**全部**剩余内容就是把 `V^{(3,1)}` 认成矩形边界积分。
两侧都不使用 `Vmin_31_perron_axiom`，也不使用 `zeta_zeros_critical_strip`。 -/
theorem perronRectInversion_iff_Vmin_31_perron {a b T : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T)
    (hρ : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T)
    (h1ρ : ∀ ρ ∈ zetaZeros,
      a < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T) :
    typeI_perronRectInversion_o a b T ↔
      Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
        atTop (nhds 0) :=
  ⟨fun h => Vmin_31_perron_of_perronRectInversion h2 h1 hρ h1ρ h,
    fun h => perronRectInversion_of_Vmin_31_perron h2 h1 hρ h1ρ h⟩

/-! §2yy2 — 同一定位的**无侧条件**版本。

§2yy 的等价性带四条矩形侧条件（`2, 1, ρ, 1+ρ` 都要落在 `(a,b) × (-T,T)` 里）。
仓库的 §2abc 已经把模型侧纸面矩形算完：
`centeredPerronTildePaper_R1_o`
（`PerronTypeIReduction.lean:8548`）＝"纸面竖线 `Re s = 2 + perronEps N / 2` 上的
 Perron 积分 = `R₁ + o(N/logN N)`"，其输入全是既有定理
（`centeredTildeD31_phi_vertSeg_shift`、左右截断、两条水平段、留数清单）。
与它缝合可以把公理归约到**一条无侧条件**的具名缺口。 -/

/-- **§2yy2 具名缺口**：主弧上的 `V^{(3,1)}` 与纸面竖线 Perron 积分之差为 `o(N/logN N)`。
这就是论文 Appendix B.1（截断 Perron 公式）在仓库里尚未证明的那一步。 -/
noncomputable def typeI_Vmin_eq_paperPerron_o : Prop :=
  Tendsto (fun N : ℕ =>
      ‖VminComp (majorArcs N) N 3 1 - centeredPerronTildePaper N‖ / ((N : ℝ) / logN N))
    atTop (nhds 0)

/-- **§2yy2**：`typeI_Vmin_eq_paperPerron_o` ⟹ `Vmin_31_perron_axiom` 的陈述。
无矩形侧条件、无 RH 假设。 -/
theorem Vmin_31_perron_of_Vmin_eq_paperPerron (h : typeI_Vmin_eq_paperPerron_o) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  have hp := centeredPerronTildePaper_R1_o
  have hsum : Tendsto (fun N : ℕ =>
      (‖VminComp (majorArcs N) N 3 1 - centeredPerronTildePaper N‖
        + ‖centeredPerronTildePaper N - R1 N‖) / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
    convert h.add hp using 1
    · funext N
      rw [add_div]
    · rw [add_zero]
  have hden : ∀ᶠ N : ℕ in atTop, 0 ≤ (N : ℝ) / logN N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    refine div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg ?_)
    exact_mod_cast (by omega : (1 : ℕ) ≤ N)
  refine squeeze_zero_norm'
    (f := fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [hden] with N hden
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden)]
  refine div_le_div_of_nonneg_right ?_ hden
  have h2 : VminComp (majorArcs N) N 3 1 - R1 N
      = (VminComp (majorArcs N) N 3 1 - centeredPerronTildePaper N)
        + (centeredPerronTildePaper N - R1 N) := by
    ring
  rw [h2]
  exact norm_add_le _ _

/-- 逆方向：公理结论 ⟹ §2yy2 缺口（同样只用已证的 `centeredPerronTildePaper_R1_o`）。 -/
theorem vminEqPaperPerron_of_Vmin_31_perron
    (h : Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0)) :
    typeI_Vmin_eq_paperPerron_o := by
  have hp := centeredPerronTildePaper_R1_o
  have hsum : Tendsto (fun N : ℕ =>
      (‖VminComp (majorArcs N) N 3 1 - R1 N‖ + ‖R1 N - centeredPerronTildePaper N‖)
        / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    have hp' : Tendsto (fun N : ℕ =>
        ‖R1 N - centeredPerronTildePaper N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
      convert hp using 1
      funext N
      rw [norm_sub_rev]
    convert h.add hp' using 1
    · funext N
      rw [add_div]
    · rw [add_zero]
  have hden : ∀ᶠ N : ℕ in atTop, 0 ≤ (N : ℝ) / logN N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    refine div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg ?_)
    exact_mod_cast (by omega : (1 : ℕ) ≤ N)
  refine squeeze_zero_norm' (f := fun N : ℕ =>
      ‖VminComp (majorArcs N) N 3 1 - centeredPerronTildePaper N‖ / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [hden] with N hden
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden)]
  refine div_le_div_of_nonneg_right ?_ hden
  have h2 : VminComp (majorArcs N) N 3 1 - centeredPerronTildePaper N
      = (VminComp (majorArcs N) N 3 1 - R1 N) + (R1 N - centeredPerronTildePaper N) := by
    ring
  rw [h2]
  exact norm_add_le _ _

/-- **§2yy2 等价性（最简形式）**：`Vmin_31_perron_axiom` 的陈述 ⟺ 一条无侧条件的
截断 Perron 反转缺口。两侧都不用 `Vmin_31_perron_axiom`，都不用
`zeta_zeros_critical_strip`；`#print axioms` 只有
`[pnt_effective, propext, choice, Quot.sound]`。 -/
theorem typeI_Vmin_eq_paperPerron_iff :
    typeI_Vmin_eq_paperPerron_o ↔
      Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
        atTop (nhds 0) :=
  ⟨Vmin_31_perron_of_Vmin_eq_paperPerron, vminEqPaperPerron_of_Vmin_31_perron⟩

/-- **§2yy3(1)**：把 §2yy2 的缺口接到论文 Theorem 19.6 的目标
（`Vmin_31_target` 只额外吃 `zeta_zeros_critical_strip`，用于 `R₁ = o(N/L)`；
围道机制完全不参与）。 -/
theorem Vmin_31_target_of_Vmin_eq_paperPerron
    (hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1)
    (hgap : typeI_Vmin_eq_paperPerron_o) :
    Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 3 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_target hZ (Vmin_31_perron_of_Vmin_eq_paperPerron hgap)

/-- **§2yy3(2)**：§2yy 与 §2yy2 的两个具名缺口互相等价——
所定位的缺口与"选哪个围道代表元"（矩形边界 vs. 纸面竖线）无关。
这是把公理**替换**成 Perron 反转陈述的可靠性检验。 -/
theorem typeI_perronRectInversion_o_iff {a b T : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T)
    (hρ : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T)
    (h1ρ : ∀ ρ ∈ zetaZeros,
      a < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T) :
    typeI_perronRectInversion_o a b T ↔ typeI_Vmin_eq_paperPerron_o := by
  refine ⟨fun hh => ?_, fun hh => perronRectInversion_of_Vmin_31_perron h2 h1 hρ h1ρ
    (Vmin_31_perron_of_Vmin_eq_paperPerron hh)⟩
  exact vminEqPaperPerron_of_Vmin_31_perron
    (Vmin_31_perron_of_perronRectInversion h2 h1 hρ h1ρ hh)

#print axioms Vmin_31_target_of_Vmin_eq_paperPerron
#print axioms typeI_perronRectInversion_o_iff


/-- §2zz 的纸面围道高度（与 §2abc 的 `centeredPerronTildePaper` 一致）。 -/
noncomputable def paperImHeight (N : ℕ) : ℝ := (N : ℝ) ^ (4 + perronEps N)

theorem logN_pos (N : ℕ) (hN : (1 : ℕ) < N) : (0 : ℝ) < logN N :=
  Real.log_pos (by exact_mod_cast hN)

theorem logN_ge_one (N : ℕ) (hN : (9 : ℕ) ≤ N) : (1 : ℝ) ≤ logN N := by
  have h9 : (Real.exp 1 : ℝ) ≤ 9 := by linarith [Real.exp_one_lt_d9]
  have hN9 : (Real.exp 1 : ℝ) ≤ (N : ℝ) := le_trans h9 (by exact_mod_cast hN)
  have h1 : Real.log (Real.exp 1) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (Real.exp_pos 1) hN9
  rw [Real.log_exp] at h1
  simpa only [show logN N = Real.log (N : ℝ) from rfl] using h1

/-- **§2zz(0)**：已证定理 `D31_phi_perron_truncation_endpoint_rpow`（PerronD31.lean:7234）的右端
在纸面围道高度 `T = N^(4 + perronEps N)` 处是 `o(N / logN N)`。 -/
theorem d31_perronTrunc_endpoint_bound_o :
    Tendsto (fun N : ℕ =>
        (4096 * (N : ℝ) ^ (perronC N) / paperImHeight N
          * (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
          * (Real.log (N : ℝ)) ^ 4) / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  have hgm : Tendsto (fun N : ℕ =>
      (paramP N) ^ (1 : ℝ) * (Real.log (N : ℝ)) ^ (7 : ℝ) / (N : ℝ))
      atTop (nhds 0) := CrossTerm.tendsto_P_pow_mul_poly_div_N 1 7 (by norm_num) (by norm_num)
  have hg : Tendsto (fun N : ℕ =>
      (40960 : ℝ) * (paramP N * (Real.log (N : ℝ)) ^ 7 / (N : ℝ))) atTop (nhds 0) := by
    simpa [Real.rpow_one, Real.rpow_natCast] using hgm.const_mul (40960 : ℝ)
  refine squeeze_zero' ?_ ?_ hg
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hP : (0 : ℝ) ≤ paramP N := by
      have := paramP_ge_one N; linarith
    have hA : (0 : ℝ) ≤ (N : ℝ) ^ (perronC N) := Real.rpow_nonneg (by positivity) _
    have hB : (0 : ℝ) ≤ paperImHeight N := by
      unfold paperImHeight; exact Real.rpow_nonneg (by positivity) _
    have hC : (0 : ℝ) ≤ 1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 :=
      add_nonneg (by norm_num) (mul_nonneg hP (sq_nonneg _))
    have hn1 : (0 : ℝ) ≤ (4096 : ℝ) * (N : ℝ) ^ (perronC N) :=
      mul_nonneg (by norm_num) hA
    have hn2 : (0 : ℝ) ≤ (4096 : ℝ) * (N : ℝ) ^ (perronC N) / paperImHeight N :=
      div_nonneg hn1 hB
    have hn3 : (0 : ℝ) ≤ (4096 : ℝ) * (N : ℝ) ^ (perronC N) / paperImHeight N
        * (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := mul_nonneg hn2 hC
    have hn4 : (0 : ℝ) ≤ (4096 : ℝ) * (N : ℝ) ^ (perronC N) / paperImHeight N
        * (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
        * (Real.log (N : ℝ)) ^ 4 := mul_nonneg hn3 (by positivity)
    refine div_nonneg hn4 ?_
    exact div_nonneg (by positivity) (Real.log_nonneg hN1)
  · filter_upwards [eventually_ge_atTop 9, eventually_perronEps_pos] with N hN heps
    have hN9 : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
    have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
    have hL : (1 : ℝ) ≤ logN N := logN_ge_one N hN
    have hLa : (1 : ℝ) ≤ Real.log (N : ℝ) := hL
    have hLp : (0 : ℝ) < logN N := logN_pos N (by omega)
    -- perronC N ∈ [2, 3]
    have hsub : Real.log (logN N) ≤ logN N - 1 := Real.log_le_sub_one_of_pos hLp
    have hc3 : perronC N ≤ 3 := by
      unfold perronC
      have : Real.log (logN N) / logN N ≤ 1 := by
        rw [div_le_one hLp]; linarith
      linarith
    have hc2 : (2 : ℝ) ≤ perronC N := by
      unfold perronC
      have : (0 : ℝ) ≤ Real.log (logN N) / logN N :=
        div_nonneg (Real.log_nonneg hL) (le_of_lt hLp)
      linarith
    -- log (N+1) ≤ 2 log N
    have hLp2 : Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have hp : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hle : ((N + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
        have h : (N : ℕ) + 1 ≤ N * N := by nlinarith
        push_cast
        rw [pow_two]
        exact_mod_cast h
      have h1 := Real.log_le_log hp hle
      have h2 : Real.log ((N : ℝ) ^ 2) = 2 * Real.log (N : ℝ) := by
        rw [Real.log_pow] <;> norm_num
      linarith
    -- 分子估计： N^c / T ≤ 1 / N
    have hA : (N : ℝ) ^ (perronC N) / paperImHeight N ≤ 1 / (N : ℝ) := by
      unfold paperImHeight
      have hT : (0 : ℝ) < (N : ℝ) ^ ((4 : ℝ) + perronEps N) :=
        Real.rpow_pos_of_pos hN0 _
      refine (div_le_div_iff₀ hT hN0).mpr ?_
      have h1 : (N : ℝ) ^ (perronC N) * (N : ℝ) ≤ (N : ℝ) ^ (3 : ℝ) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hN1 hc3) (le_of_lt hN0)
      have h2 : (N : ℝ) ^ (4 : ℝ) ≤ (N : ℝ) ^ ((4 : ℝ) + perronEps N) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have h4 : (N : ℝ) ^ (3 : ℝ) * (N : ℝ) = (N : ℝ) ^ (4 : ℝ) := by
        have hh : (N : ℝ) ^ (4 : ℝ) = (N : ℝ) ^ ((3 : ℝ) + (1 : ℝ)) := by
          congr 1
          norm_num
        rw [hh, Real.rpow_add hN0, Real.rpow_one]
      rw [one_mul]
      refine le_trans ?_ h2
      rw [← h4]
      exact h1
    -- 括号估计： 1 + P (1 + log (N+1))² ≤ 10 P (log N)²
    have hB : (1 : ℝ) + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
        ≤ 10 * paramP N * (Real.log (N : ℝ)) ^ 2 := by
      have hP1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
      have hP0 : (0 : ℝ) ≤ paramP N := by linarith
      have h1 : (1 : ℝ) + Real.log ((N + 1 : ℕ) : ℝ) ≤ 3 * Real.log (N : ℝ) := by
        nlinarith [hLp2, hLa]
      have hs : (0 : ℝ) ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) :=
        add_nonneg zero_le_one (Real.log_nonneg (by
          push_cast; norm_cast; omega))
      have hb : (0 : ℝ) ≤ 3 * Real.log (N : ℝ) := by nlinarith
      have h2 : (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ (3 * Real.log (N : ℝ)) ^ 2 := by
        rw [pow_two, pow_two]
        exact mul_le_mul h1 h1 hs hb
      have hLsq : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
      have hleft : (1 : ℝ) ≤ paramP N * (Real.log (N : ℝ)) ^ 2 := by
        simpa using (mul_le_mul hP1 hLsq (by norm_num) (by positivity) :
          (1 : ℝ) * 1 ≤ paramP N * (Real.log (N : ℝ)) ^ 2)
      have hmul : paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
          ≤ paramP N * (3 * Real.log (N : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 hP0
      nlinarith [hmul, hleft]
    have hmain : (4096 * (N : ℝ) ^ (perronC N) / paperImHeight N
        * (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
        * (Real.log (N : ℝ)) ^ 4) / ((N : ℝ) / logN N)
        ≤ 40960 * (paramP N * (Real.log (N : ℝ)) ^ 7 / (N : ℝ)) := by
      have hC0 : (0 : ℝ) ≤ 1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 :=
        add_nonneg (by norm_num)
          (mul_nonneg (by have := paramP_ge_one N; linarith) (sq_nonneg _))
      calc
        (4096 * (N : ℝ) ^ (perronC N) / paperImHeight N
            * (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
            * (Real.log (N : ℝ)) ^ 4) / ((N : ℝ) / logN N)
            = (4096 * ((N : ℝ) ^ (perronC N) / paperImHeight N)
              * (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
              * (Real.log (N : ℝ)) ^ 4) * (logN N / (N : ℝ)) := by
          field_simp [hN0.ne', hLp.ne']
        _ ≤ (4096 * (1 / (N : ℝ)) * (10 * paramP N * (Real.log (N : ℝ)) ^ 2)
              * (Real.log (N : ℝ)) ^ 4) * (Real.log (N : ℝ) / (N : ℝ)) := by
          have h4096 : (4096 : ℝ) * ((N : ℝ) ^ (perronC N) / paperImHeight N)
              ≤ 4096 * (1 / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ (4096 : ℝ))
          have hAC : (4096 : ℝ) * ((N : ℝ) ^ (perronC N) / paperImHeight N)
              * (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
              ≤ 4096 * (1 / (N : ℝ)) * (10 * paramP N * (Real.log (N : ℝ)) ^ 2) := by
            refine le_trans (mul_le_mul_of_nonneg_right h4096 hC0) ?_
            refine mul_le_mul_of_nonneg_left hB ?_
            exact mul_nonneg (by norm_num)
              (div_nonneg zero_le_one (le_of_lt hN0))
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hAC (by positivity
              : (0 : ℝ) ≤ (Real.log (N : ℝ)) ^ 4))
            (div_nonneg (le_of_lt hLp) (le_of_lt hN0))
        _ ≤ 40960 * (paramP N * (Real.log (N : ℝ)) ^ 7 / (N : ℝ)) := by
          have hL7 : (0 : ℝ) ≤ paramP N * (Real.log (N : ℝ)) ^ 7 := by
            refine mul_nonneg ?_ (by positivity)
            have := paramP_ge_one N; linarith
          have hcalc : (4096 * (1 / (N : ℝ)) * (10 * paramP N * (Real.log (N : ℝ)) ^ 2)
              * (Real.log (N : ℝ)) ^ 4) * (Real.log (N : ℝ) / (N : ℝ))
              = (40960 : ℝ) * (paramP N * (Real.log (N : ℝ)) ^ 7 / ((N : ℝ) * (N : ℝ))) := by
            field_simp [hN0.ne']
            ring_nf
          rw [hcalc]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ (40960 : ℝ))
          refine (div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) * (N : ℝ))).mpr ?_
          have h1 : (paramP N * (Real.log (N : ℝ)) ^ 7 / (N : ℝ)) * ((N : ℝ) * (N : ℝ))
              = paramP N * (Real.log (N : ℝ)) ^ 7 * (N : ℝ) := by
            field_simp [hN0.ne']
          rw [h1]
          nlinarith [hL7, hN1]
    exact hmain

#print axioms d31_perronTrunc_endpoint_bound_o

/-- §2zz(1)：纸面竖线（高度 `T = N^(4 + perronEps N)`、实部 `perronC N`）上的截断 Perron
积分与 Perron 端点留数和之差是 `o(N / logN N)`。这是**真正**（非模型）的截断 Perron 表示。 -/
noncomputable def d31PerronTruncVert (N : ℕ) : ℂ :=
  ∑ kp ∈ (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N),
      ((kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2) *
      perronVert (((N : ℝ) + (kp.1 : ℝ)) / (kp.2.1 + kp.2.2 : ℕ)) (perronC N)
        (paperImHeight N)

noncomputable def d31PerronEndpoint (N : ℕ) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ) * Complex.I) *
    ∑ kp ∈ (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N),
      ((kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2) *
      perronEndpointWeight (((N : ℝ) + (kp.1 : ℝ)) / (kp.2.1 + kp.2.2 : ℕ))

theorem hc2_perronC_eventually : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ perronC N := by
  filter_upwards [eventually_ge_atTop 9] with N hN
  have hL : (1 : ℝ) ≤ logN N := logN_ge_one N hN
  have hLp : (0 : ℝ) < logN N := logN_pos N (by omega)
  unfold perronC
  have : (0 : ℝ) ≤ Real.log (logN N) / logN N :=
    div_nonneg (Real.log_nonneg hL) (le_of_lt hLp)
  linarith

theorem hc3_perronC_eventually : ∀ᶠ N : ℕ in atTop, perronC N ≤ 3 := by
  filter_upwards [eventually_ge_atTop 9] with N hN
  have hLp : (0 : ℝ) < logN N := logN_pos N (by omega)
  have hsub : Real.log (logN N) ≤ logN N - 1 := Real.log_le_sub_one_of_pos hLp
  unfold perronC
  have : Real.log (logN N) / logN N ≤ 1 := by
    rw [div_le_one hLp]; linarith
  linarith

theorem D31_phi_perron_truncation_endpoint_o :
    Tendsto (fun N : ℕ => ‖d31PerronTruncVert N - d31PerronEndpoint N‖ /
      ((N : ℝ) / logN N)) atTop (nhds 0) := by
  refine squeeze_zero' ?_ ?_ d31_perronTrunc_endpoint_bound_o
  · filter_upwards [eventually_ge_atTop 1] with N hN
    refine div_nonneg (norm_nonneg _) ?_
    exact div_nonneg (by exact_mod_cast Nat.zero_le N)
      (Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ N)))
  · filter_upwards [eventually_ge_atTop 9, CrossTerm.eventually_two_paramP_sq_le_N,
      hc2_perronC_eventually, hc3_perronC_eventually] with N hN hP hc2 hc3
    have hN0 : (0 : ℝ) < (N : ℝ) := by
      exact_mod_cast (by omega)
    have hLp : (0 : ℝ) < logN N := logN_pos N (by omega)
    have hT : (0 : ℝ) < paperImHeight N := by
      unfold paperImHeight; exact Real.rpow_pos_of_pos hN0 _
    have hden : (0 : ℝ) ≤ (N : ℝ) / logN N :=
      div_nonneg (le_of_lt hN0) (le_of_lt hLp)
    have hbound :=
      D31_phi_perron_truncation_endpoint_rpow N (by omega : 2 < N)
        (c := perronC N) (hc := hc2) (hc3 := hc3) (T := paperImHeight N)
        (hT := hT) hP
    refine div_le_div_of_nonneg_right ?_ hden
    exact hbound

#print axioms D31_phi_perron_truncation_endpoint_o



/-- `R₁ = o(N/logN N)`：仓库已证定理 `R1_target_unconditional` 的引用形式。 -/
theorem R1_o_div_NL : Tendsto (fun N : ℕ => ‖R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  R1_target_unconditional

private theorem hden_eventually : ∀ᶠ N : ℕ in atTop, 0 ≤ (N : ℝ) / logN N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  refine div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg ?_)
  exact_mod_cast (by omega : (1 : ℕ) ≤ N)

/-- **§2zA(1)**：公理里的留数项 `R₁` 已经被 `R1_target_unconditional` 消掉——
`Vmin_31_perron_axiom` 等价于 `‖VminComp‖ = o(N/logN N)` 本身。 -/
theorem Vmin_o_of_Vmin_31_perron (h :
    Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0)) :
    Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hsum : Tendsto (fun N : ℕ =>
      (‖VminComp (majorArcs N) N 3 1 - R1 N‖ + ‖R1 N‖) / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
    convert h.add R1_o_div_NL using 1
    · funext N
      rw [add_div]
    · rw [add_zero]
  refine squeeze_zero_norm'
    (f := fun N : ℕ => ‖VminComp (majorArcs N) N 3 1‖ / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [hden_eventually] with N hden
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden)]
  refine div_le_div_of_nonneg_right ?_ hden
  have hle : ‖(VminComp (majorArcs N) N 3 1 - R1 N) + R1 N‖
      ≤ ‖VminComp (majorArcs N) N 3 1 - R1 N‖ + ‖R1 N‖ := norm_add_le _ _
  have h2 : (VminComp (majorArcs N) N 3 1 - R1 N) + R1 N = VminComp (majorArcs N) N 3 1 := by ring
  rw [h2] at hle
  exact hle

theorem Vmin_31_perron_of_Vmin_o (h :
    Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1‖ / ((N : ℝ) / logN N)) atTop (nhds 0)) :
    Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hsum : Tendsto (fun N : ℕ =>
      (‖VminComp (majorArcs N) N 3 1‖ + ‖R1 N‖) / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
    convert h.add R1_o_div_NL using 1
    · funext N
      rw [add_div]
    · rw [add_zero]
  refine squeeze_zero_norm'
    (f := fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [hden_eventually] with N hden
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden)]
  refine div_le_div_of_nonneg_right ?_ hden
  exact norm_sub_le _ _

theorem Vmin_31_perron_iff_Vmin_o :
    (Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0)) ↔
    (Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1‖ / ((N : ℝ) / logN N)) atTop (nhds 0)) :=
  ⟨Vmin_o_of_Vmin_31_perron, Vmin_31_perron_of_Vmin_o⟩

/-- **§2zA 的新缺口**：`VminComp` 与 §2zz 的纸面竖线截断 Perron 积分之差。 -/
noncomputable def typeI_Vmin_eq_d31PerronVert_o : Prop :=
  Tendsto (fun N : ℕ =>
      ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N‖ / ((N : ℝ) / logN N))
    atTop (nhds 0)

/-- Perron 端点（`y = 1` 断点）留数和的可忽略性。 -/
noncomputable def d31PerronEndpoint_o : Prop :=
  Tendsto (fun N : ℕ => ‖d31PerronEndpoint N‖ / ((N : ℝ) / logN N)) atTop (nhds 0)

/-- **§2zA(2)**：三段三角不等式 + §2zz 的截断 Perron 定理。 -/
theorem Vmin_o_of_perronVert (h : typeI_Vmin_eq_d31PerronVert_o) (hE : d31PerronEndpoint_o) :
    Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hsum : Tendsto (fun N : ℕ =>
      (‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N‖
        + ‖d31PerronTruncVert N - d31PerronEndpoint N‖
        + ‖d31PerronEndpoint N‖) / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    convert (h.add D31_phi_perron_truncation_endpoint_o).add hE using 1
    · funext N
      rw [add_div, add_div, add_assoc]
    all_goals simp
  refine squeeze_zero_norm'
    (f := fun N : ℕ => ‖VminComp (majorArcs N) N 3 1‖ / ((N : ℝ) / logN N)) ?_ hsum
  filter_upwards [hden_eventually] with N hden
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden)]
  refine div_le_div_of_nonneg_right ?_ hden
  have h4 : ‖((VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N)
      + (d31PerronTruncVert N - d31PerronEndpoint N)) + d31PerronEndpoint N‖
      ≤ ‖(VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N)
        + (d31PerronTruncVert N - d31PerronEndpoint N)‖ + ‖d31PerronEndpoint N‖ :=
    norm_add_le _ _
  have h5 : ‖(VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N)
      + (d31PerronTruncVert N - d31PerronEndpoint N)‖
      ≤ ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N‖
        + ‖d31PerronTruncVert N - d31PerronEndpoint N‖ := norm_add_le _ _
  have hle : ‖((VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N)
      + (d31PerronTruncVert N - d31PerronEndpoint N)) + d31PerronEndpoint N‖
      ≤ ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N‖
        + ‖d31PerronTruncVert N - d31PerronEndpoint N‖ + ‖d31PerronEndpoint N‖ := by
    linarith
  have h6 : ((VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N)
      + (d31PerronTruncVert N - d31PerronEndpoint N)) + d31PerronEndpoint N
      = VminComp (majorArcs N) N 3 1 := by ring
  rw [h6] at hle
  exact hle

/-- **§2zA(3)**：新缺口 + 端点可忽略 ⟹ `Vmin_31_perron_axiom` 的陈述（无 RH、无 `pnt_effective`）。 -/
theorem Vmin_31_perron_of_Vmin_eq_d31PerronVert (h : typeI_Vmin_eq_d31PerronVert_o)
    (hE : d31PerronEndpoint_o) :
    Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  Vmin_31_perron_of_Vmin_o (Vmin_o_of_perronVert h hE)

#print axioms Vmin_31_perron_iff_Vmin_o
#print axioms Vmin_31_perron_of_Vmin_eq_d31PerronVert

/-- §2zB：§2zz 的真实截断 Perron 竖线积分，把横坐标参数化。 -/
noncomputable def d31PerronTruncVertAt (N : ℕ) (c : ℝ) : ℂ :=
  ∑ kp ∈ (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N),
      ((kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2) *
      perronVert (((N : ℝ) + (kp.1 : ℝ)) / (kp.2.1 + kp.2.2 : ℕ)) c
        (paperImHeight N)

theorem d31PerronTruncVert_at (N : ℕ) :
    d31PerronTruncVert N = d31PerronTruncVertAt N (perronC N) := rfl

private theorem paperImHeight_pos (N : ℕ) (hN : (0 : ℕ) < N) : (0 : ℝ) < paperImHeight N := by
  unfold paperImHeight
  refine Real.rpow_pos_of_pos ?_ _
  exact_mod_cast hN

/-- **§2zB(1) 围道移动恒等式（真实、非模型）** -/
theorem d31PerronTruncVertAt_shift (N : ℕ) {a b : ℝ} (ha : (0 : ℝ) < a) (hab : a ≤ b) :
    d31PerronTruncVertAt N b - d31PerronTruncVertAt N a
      = ∑ kp ∈ (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N),
          ((kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2) *
          (perronHoriz (((N : ℝ) + (kp.1 : ℝ)) / (kp.2.1 + kp.2.2 : ℕ))
              (paperImHeight N) a b
            - perronHoriz (((N : ℝ) + (kp.1 : ℝ)) / (kp.2.1 + kp.2.2 : ℕ))
              (-(paperImHeight N)) a b) := by
  rw [d31PerronTruncVertAt, d31PerronTruncVertAt, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  rintro kp _
  rw [← mul_sub, perronKernel_shift _ ha hab (paperImHeight N), mul_sub]

/-- 水平线上 Perron 核逐点模长：`2 ≤ x ≤ 3` 时 `‖perronKernel ((N+k)/d) (x + T·I)‖
≤ 8 N³ / (d² · paperImHeight N)`，其中 `|T| = paperImHeight N`。 -/
private theorem kernel_horiz_le {N : ℕ} {k : ℤ} {p : ℕ × ℕ}
    (hk : k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)) (hp : p ∈ D31Idx N)
    {T : ℝ} (hT : |T| = paperImHeight N) {x : ℝ} (hx2 : (2 : ℝ) ≤ x) (hx3 : x ≤ 3) :
    ‖perronKernel (((N : ℝ) + (k : ℝ)) / ((p.1 + p.2 : ℕ) : ℝ)) (x + T * Complex.I)‖
      ≤ 8 * (N : ℝ) ^ (3 : ℝ) / (((p.1 + p.2 : ℕ) : ℝ) ^ 2 * paperImHeight N) := by
  obtain ⟨hm, hn⟩ := Finset.mem_product.mp hp
  have hNpos : (0 : ℕ) < N := by
    have hmi := Finset.mem_Icc.mp hm
    omega
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hM : (0 : ℝ) < (N : ℝ) + (k : ℝ) := phi_base_pos N k hk
  have hM2 : (N : ℝ) + (k : ℝ) ≤ 2 * (N : ℝ) := by
    have hk' := (Finset.mem_Icc.mp hk).2
    exact_mod_cast (show (N : ℤ) + k ≤ 2 * (N : ℤ) by omega)
  have hd : (0 : ℝ) < ((p.1 + p.2 : ℕ) : ℝ) :=
    by exact_mod_cast (Nat.cast_pos.mp (D31_index_pos N p hp))
  have hd1 : (1 : ℝ) ≤ ((p.1 + p.2 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.cast_pos.mp (D31_index_pos N p hp)))
  have hy0 : (0 : ℝ) < ((N : ℝ) + (k : ℝ)) / ((p.1 + p.2 : ℕ) : ℝ) := div_pos hM hd
  have hH : (0 : ℝ) < paperImHeight N := paperImHeight_pos N hNpos
  have hTx : T ≠ 0 := by
    intro h
    rw [h, abs_zero] at hT
    linarith
  have hexp : Real.exp (x * Real.log (((N : ℝ) + (k : ℝ)) / ((p.1 + p.2 : ℕ) : ℝ)))
      = (((N : ℝ) + (k : ℝ)) / ((p.1 + p.2 : ℕ) : ℝ)) ^ x := by
    rw [Real.rpow_def_of_pos hy0 x]
    ring_nf
  have hdivx : (((N : ℝ) + (k : ℝ)) / ((p.1 + p.2 : ℕ) : ℝ)) ^ x
      = ((N : ℝ) + (k : ℝ)) ^ x / ((p.1 + p.2 : ℕ) : ℝ) ^ x :=
    Real.div_rpow hM.le hd.le x
  have hdx : ((p.1 + p.2 : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((p.1 + p.2 : ℕ) : ℝ) ^ x :=
    Real.rpow_le_rpow_of_exponent_le hd1 hx2
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : (1 : ℕ) ≤ N)
  have h23 : ((2 : ℝ) * (N : ℝ)) ^ (3 : ℝ) = 8 * (N : ℝ) ^ (3 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hN0.le,
      show ((2 : ℝ) ^ (3 : ℝ) = (8 : ℝ)) by norm_num]
  have hnum : ((N : ℝ) + (k : ℝ)) ^ x ≤ 8 * (N : ℝ) ^ (3 : ℝ) := by
    refine le_trans (Real.rpow_le_rpow hM.le hM2 (by linarith)) ?_
    refine le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hx3) ?_
    rw [h23]
  have hdx0 : (0 : ℝ) < ((p.1 + p.2 : ℕ) : ℝ) ^ x := Real.rpow_pos_of_pos hd x
  have hA : ((N : ℝ) + (k : ℝ)) ^ x / ((p.1 + p.2 : ℕ) : ℝ) ^ x
      ≤ 8 * (N : ℝ) ^ (3 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ) ^ x :=
    (div_le_div_iff₀ hdx0 hdx0).mpr (mul_le_mul_of_nonneg_right hnum hdx0.le)
  have hB : 8 * (N : ℝ) ^ (3 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ) ^ x
      ≤ 8 * (N : ℝ) ^ (3 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ) ^ (2 : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hdx
  have hstep : ((N : ℝ) + (k : ℝ)) ^ x / ((p.1 + p.2 : ℕ) : ℝ) ^ x
      ≤ 8 * (N : ℝ) ^ (3 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ) ^ (2 : ℝ) := le_trans hA hB
  have hC : ((N : ℝ) + (k : ℝ)) ^ x / ((p.1 + p.2 : ℕ) : ℝ) ^ x / paperImHeight N
      ≤ (8 * (N : ℝ) ^ (3 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ) ^ (2 : ℝ)) / paperImHeight N :=
    div_le_div_of_nonneg_right hstep (le_of_lt hH)
  have hcast : ((p.1 + p.2 : ℕ) : ℝ) ^ (2 : ℝ) = ((p.1 + p.2 : ℕ) : ℝ) ^ 2 :=
    Real.rpow_natCast _ _
  have hD : (8 * (N : ℝ) ^ (3 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ) ^ (2 : ℝ)) / paperImHeight N
      = 8 * (N : ℝ) ^ (3 : ℝ) / (((p.1 + p.2 : ℕ) : ℝ) ^ 2 * paperImHeight N) := by
    rw [hcast]
    field_simp
  have h1 := perronKernel_horiz_norm_le
    (((N : ℝ) + (k : ℝ)) / ((p.1 + p.2 : ℕ) : ℝ)) hTx x
  have h2 : Real.exp (x * Real.log (((N : ℝ) + (k : ℝ)) / ((p.1 + p.2 : ℕ) : ℝ))) / |T|
      = ((N : ℝ) + (k : ℝ)) ^ x / ((p.1 + p.2 : ℕ) : ℝ) ^ x / paperImHeight N := by
    rw [hT, hexp, hdivx]
  rw [← hD]
  exact le_trans (le_trans h1 (le_of_eq h2)) hC

-- §2zB 的围道移动恒等式与水平段逐点估计只用到 `[propext, choice, Quot.sound]`。
#print axioms d31PerronTruncVertAt_shift
#print axioms kernel_horiz_le

/-- 泛型水平段积分估计：若逐点 `‖perronKernel y (x + T·I)‖ ≤ C` 在 `uIoc a b` 上成立，
则 `‖perronHoriz y T a b‖ ≤ C * (b - a)`。写成泛型形式（`y T a b C` 全为变量）是为了避开
在具体 `(N, k, p)` 参数下实例化 `intervalIntegral.norm_integral_le_of_norm_le_const`
时触发的 Lean heartbeat 上限。 -/
private theorem norm_perronHoriz_le_of_pt_bound {y T a b C : ℝ} (hab : a ≤ b)
    (hK : ∀ x ∈ Set.uIoc a b, ‖perronKernel y (x + T * Complex.I)‖ ≤ C) :
    ‖perronHoriz y T a b‖ ≤ C * (b - a) := by
  have heq : perronHoriz y T a b = ∫ x : ℝ in a..b, perronKernel y (x + T * Complex.I) := rfl
  rw [heq]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hK
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h
  exact h

/-- 单个 `(k, p)` 项在上下两条水平段上的积分模长之和。 -/
private theorem horiz_pair_bound {N : ℕ} {k : ℤ} {p : ℕ × ℕ}
    (hk : k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)) (hp : p ∈ D31Idx N)
    {a b : ℝ} (ha2 : (2 : ℝ) ≤ a) (hab : a ≤ b) (hb3 : b ≤ 3) :
    ‖perronHoriz (((N : ℝ) + (k : ℝ)) / ((p.1 + p.2 : ℕ) : ℝ)) (paperImHeight N) a b‖
      + ‖perronHoriz (((N : ℝ) + (k : ℝ)) / ((p.1 + p.2 : ℕ) : ℝ))
        (-(paperImHeight N)) a b‖
      ≤ 16 * (b - a) * (N : ℝ) ^ (3 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ) ^ 2
        / paperImHeight N := by
  obtain ⟨hm, _⟩ := Finset.mem_product.mp hp
  have hNpos : (0 : ℕ) < N := by
    have hmi := Finset.mem_Icc.mp hm
    omega
  have hH : (0 : ℝ) < paperImHeight N := paperImHeight_pos N hNpos
  have hax : ∀ x ∈ Set.uIoc a b, (2 : ℝ) ≤ x := by
    intro x hx
    rw [Set.mem_uIoc] at hx
    rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hbx : ∀ x ∈ Set.uIoc a b, x ≤ 3 := by
    intro x hx
    rw [Set.mem_uIoc] at hx
    rcases hx with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
  have h1 := norm_perronHoriz_le_of_pt_bound hab
    (fun x hx => kernel_horiz_le hk hp (abs_of_pos hH) (hax x hx) (hbx x hx))
  have h2 := norm_perronHoriz_le_of_pt_bound hab
    (fun x hx => kernel_horiz_le hk hp (by rw [abs_neg, abs_of_pos hH]) (hax x hx) (hbx x hx))
  have hcomb :
      (8 * (N : ℝ) ^ (3 : ℝ) / (((p.1 + p.2 : ℕ) : ℝ) ^ 2 * paperImHeight N)) * (b - a)
        + (8 * (N : ℝ) ^ (3 : ℝ) / (((p.1 + p.2 : ℕ) : ℝ) ^ 2 * paperImHeight N)) * (b - a)
      = 16 * (b - a) * (N : ℝ) ^ (3 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ) ^ 2 / paperImHeight N := by
    have hd0 : ((p.1 + p.2 : ℕ) : ℝ) ≠ 0 := ne_of_gt (D31_index_pos N p hp)
    field_simp
    try ring
  have hsum := add_le_add h1 h2
  rw [hcomb] at hsum
  exact hsum

/-- 把 `(|κ|·‖D31Coeff‖) · 16(b−a)N³/d²/T` 重排成 `(16(b−a)N³/T)·|κ|·(‖D31Coeff‖·d⁻²)`，
使 `κ` 与 `D31Coeff` 的求和可以分离（`PerronD31.lean:7234` 的同一手法）。 -/
private theorem horiz_term_alg (N : ℕ) (k : ℤ) (p : ℕ × ℕ) (a b : ℝ)
    (hd0 : (((p.1 + p.2 : ℕ) : ℝ)) ≠ 0) (hH0 : paperImHeight N ≠ 0) :
    (|kappa N k| * ‖D31Coeff N p‖)
      * (16 * (b - a) * (N : ℝ) ^ (3 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ) ^ 2 / paperImHeight N)
      = (16 * (b - a) * (N : ℝ) ^ (3 : ℝ) / paperImHeight N) * |kappa N k|
        * (‖D31Coeff N p‖ * (1 / (((p.1 + p.2 : ℕ) : ℝ) ^ 2))) := by
  field_simp
  try ring

/-- **§2zB(2) 水平段求和估计**：真实截断 Perron 竖线在实部 `a → b`（`2 ≤ a ≤ b ≤ 3`）
移动时的增量，由 §2zz 用到的两个已证 ℓ¹ 界控制：
`∑_{k} |κ N k| ≤ 2(1 + P(1+log(N+1))²)`（`PerronD31.lean:548`）、
`∑_{p} ‖D31Coeff N p‖·d⁻² ≤ 64 log⁴N`（`PerronD31.lean:50`）。于是
`‖d31PerronTruncVertAt N b − d31PerronTruncVertAt N a‖
 ≤ 2048 (b−a) N³/T · (1 + P(1+log(N+1))²) · log⁴N`（`T = paperImHeight N`）。 -/
theorem d31PerronTruncVertAt_shift_bound (N : ℕ) (hN : (2 : ℕ) < N) {a b : ℝ}
    (ha2 : (2 : ℝ) ≤ a) (hab : a ≤ b) (hb3 : b ≤ 3)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖d31PerronTruncVertAt N b - d31PerronTruncVertAt N a‖
      ≤ 2048 * (b - a) * (N : ℝ) ^ (3 : ℝ) / paperImHeight N
        * (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
        * (Real.log (N : ℝ)) ^ 4 := by
  have hNpos : (0 : ℕ) < N := by omega
  have hH : (0 : ℝ) < paperImHeight N := paperImHeight_pos N hNpos
  have hK : (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|)
      ≤ 2 * (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
    have h := sum_kappa_Icc_le_P N hP
    have hpi : (2 : ℝ) / Real.pi ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Real.pi_gt_three]
    have hP0 : 0 ≤ paramP N := (paramP_pos N).le
    calc
      _ ≤ 1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := h
      _ ≤ 1 + paramP N * 1 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by gcongr
      _ ≤ 2 * (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
        nlinarith [mul_nonneg hP0 (sq_nonneg (1 + Real.log ((N + 1 : ℕ) : ℝ)))]
  have hD' : (∑ p ∈ D31Idx N, ‖D31Coeff N p‖ * (1 / (((p.1 + p.2 : ℕ) : ℝ) ^ 2)))
      ≤ 64 * (Real.log (N : ℝ)) ^ 4 := by
    convert D31_coeff_norm_sum_inv_sq_le N hN using 1
    apply Finset.sum_congr rfl
    intro p hp
    have hpos : (0 : ℝ) < ((p.1 + p.2 : ℕ) : ℝ) := D31_index_pos N p hp
    rw [Real.rpow_neg hpos.le, Real.rpow_two]
    simp only [one_div]
  have hC0 : (0 : ℝ) ≤ 16 * (b - a) * (N : ℝ) ^ (3 : ℝ) / paperImHeight N := by positivity
  have hterm : ∀ kp ∈ (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N),
      ‖((kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2)
        * (perronHoriz (((N : ℝ) + (kp.1 : ℝ)) / (kp.2.1 + kp.2.2 : ℕ)) (paperImHeight N) a b
          - perronHoriz (((N : ℝ) + (kp.1 : ℝ)) / (kp.2.1 + kp.2.2 : ℕ))
            (-(paperImHeight N)) a b)‖
        ≤ (16 * (b - a) * (N : ℝ) ^ (3 : ℝ) / paperImHeight N) * |kappa N kp.1|
          * (‖D31Coeff N kp.2‖ * (1 / ((kp.2.1 + kp.2.2 : ℕ) : ℝ) ^ 2)) := by
    rintro ⟨k, p⟩ hkp
    obtain ⟨hk, hp⟩ := Finset.mem_product.mp hkp
    dsimp only at hk hp ⊢
    have hM : (0 : ℝ) < (N : ℝ) + (k : ℝ) := phi_base_pos N k hk
    have hbase : ‖((N : ℂ) + (k : ℂ))‖ = (N : ℝ) + (k : ℝ) := by
      rw [phi_base_cast N k]
      simpa only [Complex.ofReal_add] using Complex.norm_of_nonneg hM.le
    have hM1 : (1 : ℝ) ≤ (N : ℝ) + (k : ℝ) := by
      have hk' := (Finset.mem_Icc.mp hk).1
      have h2 : (2 : ℝ) ≤ (N : ℝ) + (k : ℝ) := by
        exact_mod_cast (show (2 : ℤ) ≤ (N : ℤ) + k by omega)
      linarith
    have hw : ‖((kappa N k : ℂ) / ((N : ℂ) + (k : ℂ)) * D31Coeff N p)‖
        ≤ |kappa N k| * ‖D31Coeff N p‖ := by
      rw [norm_mul, norm_div, hbase, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact (div_le_iff₀ (by linarith)).mpr
        (le_mul_of_one_le_right (abs_nonneg (kappa N k)) hM1)
    have hd0 : (((p.1 + p.2 : ℕ) : ℝ)) ≠ 0 := ne_of_gt (D31_index_pos N p hp)
    calc ‖((kappa N k : ℂ) / ((N : ℂ) + (k : ℂ)) * D31Coeff N p)
          * (perronHoriz (((N : ℝ) + (k : ℝ)) / ((p.1 + p.2 : ℕ) : ℝ)) (paperImHeight N) a b
            - perronHoriz (((N : ℝ) + (k : ℝ)) / ((p.1 + p.2 : ℕ) : ℝ))
              (-(paperImHeight N)) a b)‖
        = ‖((kappa N k : ℂ) / ((N : ℂ) + (k : ℂ)) * D31Coeff N p)‖
          * ‖perronHoriz (((N : ℝ) + (k : ℝ)) / ((p.1 + p.2 : ℕ) : ℝ)) (paperImHeight N) a b
            - perronHoriz (((N : ℝ) + (k : ℝ)) / ((p.1 + p.2 : ℕ) : ℝ))
              (-(paperImHeight N)) a b‖ := norm_mul _ _
      _ ≤ ‖((kappa N k : ℂ) / ((N : ℂ) + (k : ℂ)) * D31Coeff N p)‖
          * (‖perronHoriz (((N : ℝ) + (k : ℝ)) / ((p.1 + p.2 : ℕ) : ℝ))
              (paperImHeight N) a b‖
            + ‖perronHoriz (((N : ℝ) + (k : ℝ)) / ((p.1 + p.2 : ℕ) : ℝ))
              (-(paperImHeight N)) a b‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ ‖((kappa N k : ℂ) / ((N : ℂ) + (k : ℂ)) * D31Coeff N p)‖
          * (16 * (b - a) * (N : ℝ) ^ (3 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ) ^ 2 / paperImHeight N) :=
          mul_le_mul_of_nonneg_left (horiz_pair_bound hk hp ha2 hab hb3) (norm_nonneg _)
      _ ≤ (|kappa N k| * ‖D31Coeff N p‖)
          * (16 * (b - a) * (N : ℝ) ^ (3 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ) ^ 2 / paperImHeight N) :=
          mul_le_mul_of_nonneg_right hw (by positivity)
      _ = (16 * (b - a) * (N : ℝ) ^ (3 : ℝ) / paperImHeight N) * |kappa N k|
          * (‖D31Coeff N p‖ * (1 / ((p.1 + p.2 : ℕ) : ℝ) ^ 2)) :=
          horiz_term_alg N k p a b hd0 (ne_of_gt hH)
  have hfactor : (∑ kp ∈ (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N),
      (16 * (b - a) * (N : ℝ) ^ (3 : ℝ) / paperImHeight N) * |kappa N kp.1|
        * (‖D31Coeff N kp.2‖ * (1 / ((kp.2.1 + kp.2.2 : ℕ) : ℝ) ^ 2)))
      = (16 * (b - a) * (N : ℝ) ^ (3 : ℝ) / paperImHeight N)
        * (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|)
        * (∑ p ∈ D31Idx N, ‖D31Coeff N p‖ * (1 / ((p.1 + p.2 : ℕ) : ℝ) ^ 2)) := by
    rw [Finset.product_eq_sprod, Finset.sum_product]
    calc
      _ = ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
          (16 * (b - a) * (N : ℝ) ^ (3 : ℝ) / paperImHeight N) * |kappa N k|
            * (∑ p ∈ D31Idx N, ‖D31Coeff N p‖ * (1 / ((p.1 + p.2 : ℕ) : ℝ) ^ 2)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
      _ = (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
            (16 * (b - a) * (N : ℝ) ^ (3 : ℝ) / paperImHeight N) * |kappa N k|)
          * (∑ p ∈ D31Idx N, ‖D31Coeff N p‖ * (1 / ((p.1 + p.2 : ℕ) : ℝ) ^ 2)) :=
          (Finset.sum_mul _ _ _).symm
      _ = _ := by rw [← Finset.mul_sum]
  have hsum_bound : (∑ kp ∈ (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N),
      (16 * (b - a) * (N : ℝ) ^ (3 : ℝ) / paperImHeight N) * |kappa N kp.1|
        * (‖D31Coeff N kp.2‖ * (1 / ((kp.2.1 + kp.2.2 : ℕ) : ℝ) ^ 2)))
      ≤ (16 * (b - a) * (N : ℝ) ^ (3 : ℝ) / paperImHeight N)
        * (2 * (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))
        * (64 * (Real.log (N : ℝ)) ^ 4) := by
    rw [hfactor]
    have ha2 : (0 : ℝ) ≤ ∑ p ∈ D31Idx N,
        ‖D31Coeff N p‖ * (1 / ((p.1 + p.2 : ℕ) : ℝ) ^ 2) :=
      Finset.sum_nonneg (fun p _ => mul_nonneg (norm_nonneg _) (by positivity))
    have hb1 : (0 : ℝ) ≤ 2 * (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
      nlinarith [(paramP_pos N).le, sq_nonneg (1 + Real.log ((N + 1 : ℕ) : ℝ))]
    refine le_trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK hC0) ha2) ?_
    exact mul_le_mul_of_nonneg_left hD' (mul_nonneg hC0 hb1)
  have hgoal : (16 * (b - a) * (N : ℝ) ^ (3 : ℝ) / paperImHeight N)
      * (2 * (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))
      * (64 * (Real.log (N : ℝ)) ^ 4)
      = 2048 * (b - a) * (N : ℝ) ^ (3 : ℝ) / paperImHeight N
        * (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
        * (Real.log (N : ℝ)) ^ 4 := by
    ring_nf
  have hshift_norm : ‖d31PerronTruncVertAt N b - d31PerronTruncVertAt N a‖
      ≤ ∑ kp ∈ (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N),
          ‖((kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2)
            * (perronHoriz (((N : ℝ) + (kp.1 : ℝ)) / (kp.2.1 + kp.2.2 : ℕ))
                (paperImHeight N) a b
              - perronHoriz (((N : ℝ) + (kp.1 : ℝ)) / (kp.2.1 + kp.2.2 : ℕ))
                (-(paperImHeight N)) a b)‖ := by
    rw [d31PerronTruncVertAt_shift N (by linarith) hab]
    exact norm_sum_le _ _
  calc ‖d31PerronTruncVertAt N b - d31PerronTruncVertAt N a‖
      ≤ ∑ kp ∈ (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N),
          ‖((kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2)
            * (perronHoriz (((N : ℝ) + (kp.1 : ℝ)) / (kp.2.1 + kp.2.2 : ℕ))
                (paperImHeight N) a b
              - perronHoriz (((N : ℝ) + (kp.1 : ℝ)) / (kp.2.1 + kp.2.2 : ℕ))
                (-(paperImHeight N)) a b)‖ := hshift_norm
    _ ≤ (16 * (b - a) * (N : ℝ) ^ (3 : ℝ) / paperImHeight N)
        * (2 * (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))
        * (64 * (Real.log (N : ℝ)) ^ 4) :=
        le_trans (Finset.sum_le_sum hterm) hsum_bound
    _ = 2048 * (b - a) * (N : ℝ) ^ (3 : ℝ) / paperImHeight N
        * (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
        * (Real.log (N : ℝ)) ^ 4 := hgoal

#print axioms d31PerronTruncVertAt_shift_bound

/-- 三个非负因子分别放大：`a ≤ b → c ≤ d → e ≤ f → a * c * e ≤ b * d * f`。 -/
private theorem prod_bound {a b c d e f : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f) : a * c * e ≤ b * d * f := by
  have hb : 0 ≤ b := le_trans ha hab
  have hd : 0 ≤ d := le_trans hc hcd
  have h1 : a * c ≤ b * d :=
    le_trans (mul_le_mul_of_nonneg_right hab hc) (mul_le_mul_of_nonneg_left hcd hb)
  refine le_trans (mul_le_mul_of_nonneg_right h1 he) ?_
  exact mul_le_mul_of_nonneg_left hef (mul_nonneg hb hd)

/-- 横坐标在 `[2,3]` 内移动时的**对称**形式（含 `|b − a|` 因子，
并把 `N ^ (3 : ℝ) / paperImHeight N` 写成单个因子）。 -/
private theorem shift_norm_le_of_interval (N : ℕ) (hN : (2 : ℕ) < N) {a b : ℝ}
    (ha : a ∈ Set.Icc (2 : ℝ) 3) (hb : b ∈ Set.Icc (2 : ℝ) 3)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖d31PerronTruncVertAt N b - d31PerronTruncVertAt N a‖
      ≤ 2048 * |b - a| * ((N : ℝ) ^ (3 : ℝ) / paperImHeight N)
        * (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
        * (Real.log (N : ℝ)) ^ 4 := by
  obtain ⟨ha2, ha3⟩ := ha
  obtain ⟨hb2, hb3⟩ := hb
  have hshape (t : ℝ) : 2048 * t * (N : ℝ) ^ (3 : ℝ) / paperImHeight N
      * (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) * (Real.log (N : ℝ)) ^ 4
      = 2048 * t * ((N : ℝ) ^ (3 : ℝ) / paperImHeight N)
        * (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) * (Real.log (N : ℝ)) ^ 4 := by
    simp only [div_eq_mul_inv, mul_assoc]
  rcases le_total a b with hab | hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    have h := d31PerronTruncVertAt_shift_bound N hN ha2 hab hb3 hP
    rw [hshape (b - a)] at h
    exact h
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    have h := d31PerronTruncVertAt_shift_bound N hN hb2 hab ha3 hP
    rw [hshape (a - b)] at h
    exact le_trans (le_of_eq (norm_sub_rev _ _)) h

/-- **§2zB(3) 横坐标可迁移**：对任意固定 `c ∈ [2, 3]`，
`‖d31PerronTruncVert N − d31PerronTruncVertAt N c‖ = O(paramP N · log⁶N / N)`，
因而是 `o(N / logN N)`。即截断 Perron 竖线的**位置**（围道实部）在 `Vmin` 尺度上无关。 -/
theorem d31PerronTruncVertAt_sub_d31PerronTruncVert_o (c : ℝ)
    (hc2 : (2 : ℝ) ≤ c) (hc3 : c ≤ 3) :
    Tendsto (fun N : ℕ =>
        ‖d31PerronTruncVert N - d31PerronTruncVertAt N c‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  have hlim : Tendsto (fun N : ℕ =>
      (20480 : ℝ) * (paramP N * (Real.log (N : ℝ)) ^ 6 / (N : ℝ))) atTop (nhds 0) := by
    have h := CrossTerm.tendsto_P_pow_mul_poly_div_N (1 : ℝ) (6 : ℝ)
      (by norm_num) (by norm_num)
    convert tendsto_const_nhds.mul h using 1
    · ext N
      rw [Real.rpow_one,
        show (Real.log (N : ℝ)) ^ (6 : ℝ) = (Real.log (N : ℝ)) ^ 6 from
          Real.rpow_natCast _ _]
    · norm_num
  refine squeeze_zero'
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN
      exact div_nonneg (norm_nonneg _)
        (div_nonneg (Nat.cast_nonneg N)
          (Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ N))))) ?_ hlim
  filter_upwards [CrossTerm.eventually_two_paramP_sq_le_N, eventually_ge_atTop 9,
    hc2_perronC_eventually, hc3_perronC_eventually] with N hPN hN9 hcN2 hcN3
  have hNpos : (0 : ℕ) < N := by omega
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : (1 : ℕ) ≤ N)
  have hL : (1 : ℝ) ≤ Real.log (N : ℝ) := logN_ge_one N hN9
  have hL0 : (0 : ℝ) ≤ Real.log (N : ℝ) := by linarith
  have hL2 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hL hL0
    rw [mul_one, ← pow_two] at h
    exact le_trans hL h
  have hLp : (0 : ℝ) < logN N := logN_pos N (by omega)
  have hEps : (0 : ℝ) ≤ perronEps N := by
    unfold perronEps
    refine div_nonneg (Real.log_nonneg hL) ?_
    exact Real.rpow_nonneg (by linarith) _
  have hT : (0 : ℝ) < paperImHeight N := paperImHeight_pos N hNpos
  have hT4 : (N : ℝ) ^ (4 : ℝ) ≤ paperImHeight N := by
    unfold paperImHeight
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hEps])
  have h3T : (N : ℝ) ^ (3 : ℝ) / paperImHeight N ≤ 1 / (N : ℝ) := by
    have h4 : (N : ℝ) ^ (3 : ℝ) * (N : ℝ) = (N : ℝ) ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = (3 : ℝ) + (1 : ℝ) by norm_num, Real.rpow_add hN0, Real.rpow_one]
    refine (div_le_div_iff₀ hT hN0).mpr ?_
    calc (N : ℝ) ^ (3 : ℝ) * (N : ℝ) = (N : ℝ) ^ (4 : ℝ) := h4
      _ ≤ paperImHeight N := hT4
      _ = 1 * paperImHeight N := by ring
  have hLp2 : Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hp : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hle : ((N + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
      have h : (N : ℕ) + 1 ≤ N * N := by nlinarith
      push_cast
      rw [pow_two]
      exact_mod_cast h
    have h1 := Real.log_le_log hp hle
    have h2 : Real.log ((N : ℝ) ^ 2) = 2 * Real.log (N : ℝ) := by
      rw [Real.log_pow] <;> norm_num
    linarith
  have hP0 : (0 : ℝ) ≤ paramP N := (paramP_pos N).le
  have hPl : (1 : ℝ) ≤ paramP N := paramP_ge_one N
  have hB : (1 : ℝ) + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
      ≤ 10 * paramP N * (Real.log (N : ℝ)) ^ 2 := by
    have h13 : (1 : ℝ) + Real.log ((N + 1 : ℕ) : ℝ) ≤ 3 * Real.log (N : ℝ) := by linarith
    have hpos : (0 : ℝ) ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by
      have h := Real.log_nonneg
        (by exact_mod_cast (by omega : (1 : ℕ) ≤ N + 1) : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ))
      linarith
    have h3L : (0 : ℝ) ≤ 3 * Real.log (N : ℝ) := by linarith
    have hs : (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ (3 * Real.log (N : ℝ)) ^ 2 :=
      by nlinarith [h13, hpos, h3L]
    have h9 : (3 * Real.log (N : ℝ)) ^ 2 = 9 * (Real.log (N : ℝ)) ^ 2 := by ring
    have hsq : (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ 9 * (Real.log (N : ℝ)) ^ 2 :=
      hs.trans (le_of_eq h9)
    have hle : paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
        ≤ paramP N * (9 * (Real.log (N : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left hsq hP0
    have h1P : (1 : ℝ) ≤ paramP N * (Real.log (N : ℝ)) ^ 2 := by nlinarith
    nlinarith
  have hlen : |c - perronC N| ≤ (1 : ℝ) := by
    rw [abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩
  have hX : (0 : ℝ) ≤ (N : ℝ) ^ (3 : ℝ) / paperImHeight N := div_nonneg
    (le_of_lt (Real.rpow_pos_of_pos hN0 _)) (le_of_lt hT)
  have hA0 : (0 : ℝ) ≤ 1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
    nlinarith [hP0, sq_nonneg (1 + Real.log ((N + 1 : ℕ) : ℝ))]
  have hL4 : (0 : ℝ) ≤ (Real.log (N : ℝ)) ^ 4 := pow_nonneg hL0 4
  have hshift : ‖d31PerronTruncVert N - d31PerronTruncVertAt N c‖
      ≤ 20480 * (paramP N * (Real.log (N : ℝ)) ^ 6 / (N : ℝ)) := by
    rw [d31PerronTruncVert_at N]
    have h := shift_norm_le_of_interval N (by omega) ⟨hcN2, hcN3⟩ ⟨hc2, hc3⟩ hPN
    have hlen' : 2048 * |c - perronC N| ≤ 2048 * 1 :=
      mul_le_mul_of_nonneg_left hlen (by norm_num : (0 : ℝ) ≤ (2048 : ℝ))
    have h3 : (2048 * |c - perronC N|) * ((N : ℝ) ^ (3 : ℝ) / paperImHeight N)
        * (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
        ≤ (2048 * 1) * (1 / (N : ℝ)) * (10 * paramP N * (Real.log (N : ℝ)) ^ 2) :=
      prod_bound (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2048) (abs_nonneg _)) hX hA0
        hlen' h3T hB
    have hnum : (2048 * 1) * (1 / (N : ℝ)) * (10 * paramP N * (Real.log (N : ℝ)) ^ 2)
        * (Real.log (N : ℝ)) ^ 4 = 20480 * (paramP N * (Real.log (N : ℝ)) ^ 6 / (N : ℝ)) := by
      field_simp
      ring
    refine le_trans (le_of_eq (norm_sub_rev _ _)) (le_trans h ?_)
    exact le_trans (mul_le_mul_of_nonneg_right h3 hL4) (le_of_eq hnum)
  have hden1 : (1 : ℝ) ≤ (N : ℝ) / logN N := by
    have h : Real.log (N : ℝ) ≤ (N : ℝ) := by
      have := Real.log_le_sub_one_of_pos hN0
      linarith
    have h2 : logN N ≤ (N : ℝ) := show Real.log (N : ℝ) ≤ (N : ℝ) from h
    refine (le_div_iff₀ hLp).mpr ?_
    rw [one_mul]
    exact h2
  calc ‖d31PerronTruncVert N - d31PerronTruncVertAt N c‖ / ((N : ℝ) / logN N)
      ≤ ‖d31PerronTruncVert N - d31PerronTruncVertAt N c‖ / 1 :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hden1
    _ ≤ 20480 * (paramP N * (Real.log (N : ℝ)) ^ 6 / (N : ℝ)) := by
        rw [div_one]
        exact hshift

/-- **§2zB(4)**：`Vmin` 缺口与围道横坐标无关。对任意固定 `c ∈ [2,3]`，把 §2zA 中的
`d31PerronTruncVert`（横坐标 `perronC N`）替换为 `d31PerronTruncVertAt N c` 后所得的
`o(N / logN N)` 断言 **等价于** `typeI_Vmin_eq_d31PerronVert_o`。 -/
theorem typeI_Vmin_eq_d31PerronVert_at (c : ℝ) (hc2 : (2 : ℝ) ≤ c) (hc3 : c ≤ 3) :
    (Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVertAt N c‖ / ((N : ℝ) / logN N))
      atTop (nhds 0)) ↔ typeI_Vmin_eq_d31PerronVert_o := by
  have ho := d31PerronTruncVertAt_sub_d31PerronTruncVert_o c hc2 hc3
  have hnn : ∀ᶠ N : ℕ in atTop, (0 : ℝ) ≤ (N : ℝ) / logN N := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact div_nonneg (Nat.cast_nonneg N)
      (Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ N)))
  have htri1 : ∀ᶠ N : ℕ in atTop,
      ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N‖ / ((N : ℝ) / logN N)
      ≤ ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVertAt N c‖ / ((N : ℝ) / logN N)
        + ‖d31PerronTruncVert N - d31PerronTruncVertAt N c‖ / ((N : ℝ) / logN N) := by
    filter_upwards [hnn] with N hN
    have htr : VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N
        = (VminComp (majorArcs N) N 3 1 - d31PerronTruncVertAt N c)
        - (d31PerronTruncVert N - d31PerronTruncVertAt N c) := by abel
    have hle : ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N‖
        ≤ ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVertAt N c‖
          + ‖d31PerronTruncVert N - d31PerronTruncVertAt N c‖ := by
      rw [htr]
      exact norm_sub_le _ _
    calc ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N‖ / ((N : ℝ) / logN N)
        ≤ (‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVertAt N c‖
            + ‖d31PerronTruncVert N - d31PerronTruncVertAt N c‖)
          / ((N : ℝ) / logN N) := div_le_div_of_nonneg_right hle hN
        _ = ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVertAt N c‖ / ((N : ℝ) / logN N)
          + ‖d31PerronTruncVert N - d31PerronTruncVertAt N c‖ / ((N : ℝ) / logN N) := by
          simp only [div_eq_mul_inv, add_mul]
  have htri2 : ∀ᶠ N : ℕ in atTop,
      ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVertAt N c‖ / ((N : ℝ) / logN N)
      ≤ ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N‖ / ((N : ℝ) / logN N)
        + ‖d31PerronTruncVert N - d31PerronTruncVertAt N c‖ / ((N : ℝ) / logN N) := by
    filter_upwards [hnn] with N hN
    have htr : VminComp (majorArcs N) N 3 1 - d31PerronTruncVertAt N c
        = (VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N)
        + (d31PerronTruncVert N - d31PerronTruncVertAt N c) := by abel
    have hle : ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVertAt N c‖
        ≤ ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N‖
          + ‖d31PerronTruncVert N - d31PerronTruncVertAt N c‖ := by
      rw [htr]
      exact norm_add_le _ _
    calc ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVertAt N c‖ / ((N : ℝ) / logN N)
        ≤ (‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N‖
            + ‖d31PerronTruncVert N - d31PerronTruncVertAt N c‖)
          / ((N : ℝ) / logN N) := div_le_div_of_nonneg_right hle hN
        _ = ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N‖ / ((N : ℝ) / logN N)
          + ‖d31PerronTruncVert N - d31PerronTruncVertAt N c‖ / ((N : ℝ) / logN N) := by
          simp only [div_eq_mul_inv, add_mul]
  constructor
  · intro h
    refine squeeze_zero'
      (by
        filter_upwards [hnn] with N hN
        exact div_nonneg (norm_nonneg _) hN) htri1 ?_
    convert Tendsto.add h ho using 1
    all_goals first | rfl | norm_num
  · intro h
    refine squeeze_zero'
      (by
        filter_upwards [hnn] with N hN
        exact div_nonneg (norm_nonneg _) hN) htri2 ?_
    convert Tendsto.add h ho using 1
    all_goals first | rfl | norm_num

#print axioms d31PerronTruncVertAt_shift_bound
#print axioms d31PerronTruncVertAt_sub_d31PerronTruncVert_o
#print axioms typeI_Vmin_eq_d31PerronVert_at

/-- **§2zC(1)**：把 §2zB 的横坐标参数化再叠上**截断高度** `T` 的参数化。 -/
noncomputable def d31PerronTruncVertAtH (N : ℕ) (c T : ℝ) : ℂ :=
  ∑ kp ∈ (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N),
      ((kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2) *
      perronVert (((N : ℝ) + (kp.1 : ℝ)) / (kp.2.1 + kp.2.2 : ℕ)) c T

theorem d31PerronTruncVertAtH_at (N : ℕ) (c : ℝ) :
    d31PerronTruncVertAt N c = d31PerronTruncVertAtH N c (paperImHeight N) := rfl

private theorem d31PerronEndpoint_unfold (N : ℕ) :
    d31PerronEndpoint N = (2 * (Real.pi : ℂ) * I : ℂ) *
      ∑ kp ∈ (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N),
        ((kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2) *
        perronEndpointWeight (((N : ℝ) + (kp.1 : ℝ)) / ((kp.2.1 + kp.2.2 : ℕ) : ℝ)) := by
  unfold d31PerronEndpoint
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- 指标集上 Perron 基 `y = (N+k)/(p₁+p₂)` 恒为正（`k ≥ 2 − N`、`p₁+p₂ ≥ 1`）。 -/
private theorem d31PerronBase_pos (N : ℕ) (kp : ℤ × (ℕ × ℕ))
    (h : kp ∈ (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N)) :
    (0 : ℝ) < ((N : ℝ) + (kp.1 : ℝ)) / ((kp.2.1 + kp.2.2 : ℕ) : ℝ) := by
  obtain ⟨hk, hp⟩ := Finset.mem_product.mp h
  rw [Finset.mem_Icc] at hk
  have hnum : (2 : ℝ) ≤ (N : ℝ) + (kp.1 : ℝ) := by
    exact_mod_cast (by omega : (2 : ℤ) ≤ (N : ℤ) + kp.1)
  refine div_pos (by linarith) ?_
  exact D31_index_pos N kp.2 hp

/-- **§2zC(2)**：对**任意**横坐标 `c > 0`，真实 d31 截断竖线在高度 `T → ∞` 时收敛到
Perron 端点留数和 `d31PerronEndpoint N`。端点主项同时与围道横坐标、截断高度无关。 -/
theorem d31PerronTruncVertAtH_tendsto_endpoint (N : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ => d31PerronTruncVertAtH N c T) atTop
      (𝓝 (d31PerronEndpoint N)) := by
  have h := perronVert_sum_tendsto_endpoint
    (s := (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N))
    (a := fun (kp : ℤ × (ℕ × ℕ)) =>
      ((kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2))
    (y := fun (kp : ℤ × (ℕ × ℕ)) =>
      ((N : ℝ) + (kp.1 : ℝ)) / ((kp.2.1 + kp.2.2 : ℕ) : ℝ))
    (fun kp h => d31PerronBase_pos N kp h) hc
  rw [d31PerronEndpoint_unfold N]
  convert h using 1
  · rfl

/-- **§2zC(3)**：显式截断误差界。对 `c > 0`、`T ≥ 1`，真实 d31 截断竖线与端点主项之差被
逐指标和 `∑ ‖a‖ · perronEndpointErrorMinC c T y` 控制（Appendix B.3 的形状，含端点附近的
`min` 截断；不使用 RH 型假设，也不使用 `pnt_effective`）。 -/
theorem d31PerronTruncVertAtH_endpoint_le (N : ℕ) {c T : ℝ} (hc : 0 < c) (hT : 1 ≤ T) :
    ‖d31PerronTruncVertAtH N c T - d31PerronEndpoint N‖
      ≤ ∑ kp ∈ (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N),
          ‖((kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2)‖
            * perronEndpointErrorMinC c T
                (((N : ℝ) + (kp.1 : ℝ)) / ((kp.2.1 + kp.2.2 : ℕ) : ℝ)) := by
  rw [d31PerronEndpoint_unfold N]
  unfold d31PerronTruncVertAtH
  refine perronVert_sum_truncation_endpoint_le
    (s := (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N))
    (a := fun (kp : ℤ × (ℕ × ℕ)) =>
      ((kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2))
    (y := fun (kp : ℤ × (ℕ × ℕ)) =>
      ((N : ℝ) + (kp.1 : ℝ)) / ((kp.2.1 + kp.2.2 : ℕ) : ℝ))
    (E := fun (kp : ℤ × (ℕ × ℕ)) => perronEndpointErrorMinC c T
      (((N : ℝ) + (kp.1 : ℝ)) / ((kp.2.1 + kp.2.2 : ℕ) : ℝ))) ?_
  intro kp h
  exact perronVert_truncation_minC (((N : ℝ) + (kp.1 : ℝ)) / ((kp.2.1 + kp.2.2 : ℕ) : ℝ))
    (d31PerronBase_pos N kp h) hc hT

#print axioms d31PerronTruncVertAtH_tendsto_endpoint
#print axioms d31PerronTruncVertAtH_endpoint_le


/-- **§2zD(1)**：Appendix B.3 的**有限算术主项** —— Perron 端点权重 `1 / 1⁄2 / 0` 分解后
  在 `d31` 指标集上的显式和（`y > 1` 全记、`y = 1` 半记、`y < 1` 不记）。 -/
noncomputable def d31ArithMainTerm (N : ℕ) : ℂ :=
  Finset.sum
    (Finset.filter (fun (kp : ℤ × (ℕ × ℕ)) =>
        (1 : ℝ) < ((N : ℝ) + (kp.1 : ℝ)) / ((kp.2.1 + kp.2.2 : ℕ) : ℝ))
      ((Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N)))
    (fun kp => (kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2)
    + (1 / 2 : ℂ)
      * Finset.sum
        (Finset.filter (fun (kp : ℤ × (ℕ × ℕ)) =>
            ((N : ℝ) + (kp.1 : ℝ)) / ((kp.2.1 + kp.2.2 : ℕ) : ℝ) = 1)
          ((Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N)))
        (fun kp => (kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2)

/-- 端点留数和**恰好**等于该有限算术主项。这是残数定理那一步在 `d31` 层级的精确内容，
  只用 `PerronContour` 的 `perron_endpointWeight_sum`（无附加假设、无公理）。 -/
theorem d31PerronEndpoint_eq_arith (N : ℕ) :
    d31PerronEndpoint N = (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N := by
  rw [d31PerronEndpoint_unfold N, d31ArithMainTerm]
  refine congr_arg (fun w : ℂ => (2 * (Real.pi : ℂ) * I : ℂ) * w) ?_
  exact perron_endpointWeight_sum
    (s := (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N))
    (a := fun (kp : ℤ × (ℕ × ℕ)) =>
      (kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2)
    (y := fun (kp : ℤ × (ℕ × ℕ)) =>
      ((N : ℝ) + (kp.1 : ℝ)) / ((kp.2.1 + kp.2.2 : ℕ) : ℝ))

/-- 固定 `N`、`0 < c` 时，高度族 `T ↦ d31PerronTruncVertAtH N c T` 收敛到算术主项。 -/
theorem d31PerronTruncVertAtH_tendsto_arith (N : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ => d31PerronTruncVertAtH N c T) atTop
      (𝓝 ((2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N)) := by
  have h := d31PerronTruncVertAtH_tendsto_endpoint N hc
  rw [d31PerronEndpoint_eq_arith N] at h
  exact h

/-- **§2zD(2)**：真实（非模型）的截断 Perron 表示 + 显式误差项。在论文的取参
  `c = perronC N`、`T = paperImHeight N` 处，
  `‖d31PerronTruncVert N − (2πi)·d31ArithMainTerm N‖` 被逐指标截断误差和所控制。 -/
theorem d31PerronTruncVert_arith_error_le (N : ℕ) (hN : (9 : ℕ) ≤ N) :
    ‖d31PerronTruncVert N - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖
      ≤ ∑ kp ∈ (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N),
          ‖((kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2)‖
            * perronEndpointErrorMinC (perronC N) (paperImHeight N)
                (((N : ℝ) + (kp.1 : ℝ)) / ((kp.2.1 + kp.2.2 : ℕ) : ℝ)) := by
  have hc0 : (0 : ℝ) < perronC N := by
    have hL : (1 : ℝ) ≤ logN N := logN_ge_one N hN
    have hLp : (0 : ℝ) < logN N := logN_pos N (by omega)
    unfold perronC
    have : (0 : ℝ) ≤ Real.log (logN N) / logN N :=
      div_nonneg (Real.log_nonneg hL) (le_of_lt hLp)
    linarith
  have hEps : (0 : ℝ) ≤ perronEps N := by
    have hL : (1 : ℝ) ≤ Real.log (N : ℝ) := logN_ge_one N hN
    have hLp : (0 : ℝ) < Real.log (N : ℝ) := by linarith
    unfold perronEps
    refine div_nonneg (Real.log_nonneg hL) (Real.rpow_nonneg (le_of_lt hLp) _)
  have hT1 : (1 : ℝ) ≤ paperImHeight N := by
    unfold paperImHeight
    refine Real.one_le_rpow (by exact_mod_cast (by omega : (1 : ℕ) ≤ N)) ?_
    exact add_nonneg (by norm_num : (0 : ℝ) ≤ (4 : ℝ)) hEps
  have h := d31PerronTruncVertAtH_endpoint_le N hc0 hT1
  rw [← d31PerronTruncVertAtH_at N (perronC N), ← d31PerronTruncVert_at N,
      d31PerronEndpoint_eq_arith N] at h
  exact h

#print axioms d31PerronEndpoint_eq_arith
#print axioms d31PerronTruncVertAtH_tendsto_arith
#print axioms d31PerronTruncVert_arith_error_le


/-- **§2zE(1)**：论文取参（`c = perronC N`、`T = paperImHeight N`）下的逐指标截断误差和。 -/
noncomputable def d31TruncErrSum (N : ℕ) : ℝ :=
  ∑ kp ∈ (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N),
    ‖((kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2)‖
      * perronEndpointErrorMinC (perronC N) (paperImHeight N)
          (((N : ℝ) + (kp.1 : ℝ)) / ((kp.2.1 + kp.2.2 : ℕ) : ℝ))

theorem d31PerronTruncVert_arith_error_le_sum (N : ℕ) (hN : (9 : ℕ) ≤ N) :
    ‖d31PerronTruncVert N - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖
      ≤ d31TruncErrSum N := by
  unfold d31TruncErrSum
  exact d31PerronTruncVert_arith_error_le N hN

/-- **§2zE(2) 公理归约**：`Vmin_31_perron_axiom` 中「截断 Perron 表示」那一段的内容，
  在此被完全归约为两个**显式**、可在仓库内检验的分析断言：

  * `h1`：`VminComp (majorArcs N) N 3 1` 与 §2zD 的**有限算术主项**
    `(2πi)·d31ArithMainTerm N` 之差是 `o(N / logN N)`；
  * `h2`：截断误差和 `d31TruncErrSum N` 也是 `o(N / logN N)`。

  由此 `typeI_Vmin_eq_d31PerronVert_o` 成立。**本定理不引入任何新公理，也不弱化
  `Vmin_31_perron_axiom`**；它只是把剩余的公理内容改写为可攻击的形式。 -/
theorem typeI_Vmin_eq_d31PerronVert_of_arith_o
    (h1 : Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖
          / ((N : ℝ) / logN N)) atTop (nhds 0))
    (h2 : Tendsto (fun N : ℕ => d31TruncErrSum N / ((N : ℝ) / logN N)) atTop (nhds 0)) :
    typeI_Vmin_eq_d31PerronVert_o := by
  have hnn : ∀ᶠ N : ℕ in atTop, (0 : ℝ) ≤ (N : ℝ) / logN N := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact div_nonneg (Nat.cast_nonneg N)
      (Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ N)))
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N‖ / ((N : ℝ) / logN N)
        ≤ ‖VminComp (majorArcs N) N 3 1 - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖
            / ((N : ℝ) / logN N)
          + d31TruncErrSum N / ((N : ℝ) / logN N) := by
    filter_upwards [eventually_ge_atTop 9, hnn] with N hN hden
    have key : ‖d31PerronTruncVert N - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖
        ≤ d31TruncErrSum N := d31PerronTruncVert_arith_error_le_sum N hN
    have hdecomp : VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N
        = (VminComp (majorArcs N) N 3 1 - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N)
          + ((2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N - d31PerronTruncVert N) := by
      abel
    have h2nd : ‖(2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N
        - d31PerronTruncVert N‖ ≤ d31TruncErrSum N := by
      refine le_trans (le_of_eq (norm_sub_rev _ _)) key
    have hnum : ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N‖
        ≤ ‖VminComp (majorArcs N) N 3 1 - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖
          + d31TruncErrSum N := by
      rw [hdecomp]
      exact le_trans (norm_add_le _ _) (add_le_add_right h2nd _)
    have hdiv : (‖VminComp (majorArcs N) N 3 1
          - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖ + d31TruncErrSum N)
          / ((N : ℝ) / logN N)
        = ‖VminComp (majorArcs N) N 3 1 - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖
            / ((N : ℝ) / logN N) + d31TruncErrSum N / ((N : ℝ) / logN N) := by
      simp only [div_eq_mul_inv, add_mul]
    exact le_trans (div_le_div_of_nonneg_right hnum hden) (le_of_eq hdiv)
  unfold typeI_Vmin_eq_d31PerronVert_o
  refine squeeze_zero'
    (by
      filter_upwards [hnn] with N hN
      exact div_nonneg (norm_nonneg _) hN) hbound ?_
  convert Tendsto.add h1 h2 using 1
  all_goals first | rfl | norm_num

#print axioms d31PerronTruncVert_arith_error_le_sum
#print axioms typeI_Vmin_eq_d31PerronVert_of_arith_o


/-- `d31PerronEndpoint_o` 与「算术主项可忽略」是**同一个**命题（纯有限和陈述，无复分析）。 -/
theorem d31PerronEndpoint_o_iff_arith : d31PerronEndpoint_o ↔
    Tendsto (fun N : ℕ =>
        ‖(2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  have heq : (fun N : ℕ => ‖d31PerronEndpoint N‖ / ((N : ℝ) / logN N))
      = (fun N : ℕ =>
          ‖(2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖ / ((N : ℝ) / logN N)) := by
    funext N
    rw [d31PerronEndpoint_eq_arith N]
  unfold d31PerronEndpoint_o
  rw [heq]

/-- **§2zE(4)**：`Vmin_31_perron_axiom` 的**陈述**由三个纯算术 / 显式估计的断言推出
  （不使用该公理，也不依赖 `pnt_effective` 或 RH）：
  `h1` = `VminComp` 与算术主项之差可忽略；`h2` = 截断误差和可忽略；
  `hE` = 算术主项本身可忽略（等价于 `d31PerronEndpoint_o`）。 -/
theorem Vmin_31_perron_of_arith_o
    (h1 : Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖
          / ((N : ℝ) / logN N)) atTop (nhds 0))
    (h2 : Tendsto (fun N : ℕ => d31TruncErrSum N / ((N : ℝ) / logN N)) atTop (nhds 0))
    (hE : d31PerronEndpoint_o) :
    Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  Vmin_31_perron_of_Vmin_eq_d31PerronVert
    (typeI_Vmin_eq_d31PerronVert_of_arith_o h1 h2) hE

#print axioms d31PerronEndpoint_o_iff_arith
#print axioms Vmin_31_perron_of_arith_o


/-- **§2zF**：把 §2zz 已证的截断误差 `o()`（`D31_phi_perron_truncation_endpoint_o`，无公理）
  与 §2zD 的 `d31PerronEndpoint_eq_arith` 合并，得到 §2zA 缺口的**纯算术**改写：
  `VminComp` 与有限算术主项 `(2πi)·d31ArithMainTerm N` 之差为 `o(N / logN N)`。 -/
noncomputable def typeI_Vmin_eq_arith_o : Prop :=
  Tendsto (fun N : ℕ =>
      ‖VminComp (majorArcs N) N 3 1 - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖
        / ((N : ℝ) / logN N)) atTop (nhds 0)

theorem d31PerronTruncVert_sub_arith_o :
    Tendsto (fun N : ℕ => ‖d31PerronTruncVert N
        - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  convert D31_phi_perron_truncation_endpoint_o using 1
  · funext N
    rw [d31PerronEndpoint_eq_arith N]

set_option maxHeartbeats 4000000 in
/-- **§2zF(2)**：`typeI_Vmin_eq_d31PerronVert_o` 与纯算术断言 `typeI_Vmin_eq_arith_o`
  **等价**（双向 `squeeze_zero'` + 三角不等式；不用 `Vmin_31_perron_axiom`）。 -/
theorem typeI_Vmin_eq_d31PerronVert_iff_arith :
    typeI_Vmin_eq_d31PerronVert_o ↔ typeI_Vmin_eq_arith_o := by
  have ho := d31PerronTruncVert_sub_arith_o
  unfold typeI_Vmin_eq_arith_o
  have hnn : ∀ᶠ N : ℕ in atTop, (0 : ℝ) ≤ (N : ℝ) / logN N := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact div_nonneg (Nat.cast_nonneg N)
      (Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ N)))
  have htri1 : ∀ᶠ N : ℕ in atTop,
      ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N‖ / ((N : ℝ) / logN N)
      ≤ ‖VminComp (majorArcs N) N 3 1 - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖
          / ((N : ℝ) / logN N)
        + ‖d31PerronTruncVert N - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖
          / ((N : ℝ) / logN N) := by
    filter_upwards [hnn] with N hN
    have htr : VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N
        = (VminComp (majorArcs N) N 3 1
            - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N)
          - (d31PerronTruncVert N - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N) := by
      abel
    have hle : ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N‖
        ≤ ‖VminComp (majorArcs N) N 3 1 - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖
          + ‖d31PerronTruncVert N - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖ := by
      rw [htr]
      exact norm_sub_le _ _
    calc ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N‖ / ((N : ℝ) / logN N)
        ≤ (‖VminComp (majorArcs N) N 3 1 - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖
            + ‖d31PerronTruncVert N - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖)
          / ((N : ℝ) / logN N) := div_le_div_of_nonneg_right hle hN
        _ = ‖VminComp (majorArcs N) N 3 1 - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖
            / ((N : ℝ) / logN N)
          + ‖d31PerronTruncVert N - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖
            / ((N : ℝ) / logN N) := by simp only [div_eq_mul_inv, add_mul]
  have htri2 : ∀ᶠ N : ℕ in atTop,
      ‖VminComp (majorArcs N) N 3 1 - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖
        / ((N : ℝ) / logN N)
      ≤ ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N‖ / ((N : ℝ) / logN N)
        + ‖d31PerronTruncVert N - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖
          / ((N : ℝ) / logN N) := by
    filter_upwards [hnn] with N hN
    have htr : VminComp (majorArcs N) N 3 1
        - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N
        = (VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N)
          + (d31PerronTruncVert N - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N) := by
      abel
    have hle : ‖VminComp (majorArcs N) N 3 1 - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖
        ≤ ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N‖
          + ‖d31PerronTruncVert N - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖ := by
      rw [htr]
      exact norm_add_le _ _
    calc ‖VminComp (majorArcs N) N 3 1 - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖
          / ((N : ℝ) / logN N)
        ≤ (‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N‖
            + ‖d31PerronTruncVert N - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖)
          / ((N : ℝ) / logN N) := div_le_div_of_nonneg_right hle hN
        _ = ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N‖ / ((N : ℝ) / logN N)
          + ‖d31PerronTruncVert N - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖
            / ((N : ℝ) / logN N) := by simp only [div_eq_mul_inv, add_mul]
  constructor
  · intro h
    refine squeeze_zero'
      (by
        filter_upwards [hnn] with N hN
        exact div_nonneg (norm_nonneg _) hN) htri2 ?_
    simpa using Tendsto.add h ho
  · intro h
    refine squeeze_zero'
      (by
        filter_upwards [hnn] with N hN
        exact div_nonneg (norm_nonneg _) hN) htri1 ?_
    simpa using Tendsto.add h ho

/-- **§2zF(3)**：`Vmin_31_perron_axiom` 的**陈述**现在只由两个**纯算术**假设推出 ——
  `h`（`VminComp` 与 `(2πi)·d31ArithMainTerm` 之差可忽略）与
  `hE`（该算术主项本身可忽略）。截断 Perron 表示、围道移动、残数定理这些解析内容
  已全部是定理，不再作为假设出现。本定理不使用 `Vmin_31_perron_axiom`、
  不使用 `pnt_effective`、不使用 RH 型假设。 -/
theorem Vmin_31_perron_of_arith_only
    (h : typeI_Vmin_eq_arith_o)
    (hE : Tendsto (fun N : ℕ =>
        ‖(2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0)) :
    Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  Vmin_31_perron_of_Vmin_eq_d31PerronVert
    (typeI_Vmin_eq_d31PerronVert_iff_arith.mpr h)
    (d31PerronEndpoint_o_iff_arith.mpr hE)

#print axioms d31PerronTruncVert_sub_arith_o
#print axioms typeI_Vmin_eq_d31PerronVert_iff_arith
#print axioms Vmin_31_perron_of_arith_only


/-- **§2zG**：把 `d31ArithMainTerm` 的筛选条件写成**不含除法**的比较。
  `1 < (N+k)/d ⟺ d < N+k`、`(N+k)/d = 1 ⟺ N+k = d`（`d = p₁+p₂ ≥ 2 > 0`）。 -/
private theorem d31_d_pos (N : ℕ) (kp : ℤ × (ℕ × ℕ))
    (h : kp ∈ (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N)) :
    (0 : ℝ) < ((kp.2.1 + kp.2.2 : ℕ) : ℝ) := by
  obtain ⟨_, hp⟩ := Finset.mem_product.mp h
  exact D31_index_pos N kp.2 hp

theorem d31ArithMainTerm_filters (N : ℕ) :
    d31ArithMainTerm N =
      Finset.sum
        (Finset.filter (fun (kp : ℤ × (ℕ × ℕ)) =>
            ((kp.2.1 + kp.2.2 : ℕ) : ℝ) < (N : ℝ) + (kp.1 : ℝ))
          ((Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N)))
        (fun kp => (kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2)
        + (1 / 2 : ℂ)
          * Finset.sum
            (Finset.filter (fun (kp : ℤ × (ℕ × ℕ)) =>
                (N : ℝ) + (kp.1 : ℝ) = ((kp.2.1 + kp.2.2 : ℕ) : ℝ))
              ((Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N)))
            (fun kp => (kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2) := by
  unfold d31ArithMainTerm
  have hg : Finset.filter (fun (kp : ℤ × (ℕ × ℕ)) =>
        (1 : ℝ) < ((N : ℝ) + (kp.1 : ℝ)) / ((kp.2.1 + kp.2.2 : ℕ) : ℝ))
      ((Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N))
      = Finset.filter (fun (kp : ℤ × (ℕ × ℕ)) =>
        ((kp.2.1 + kp.2.2 : ℕ) : ℝ) < (N : ℝ) + (kp.1 : ℝ))
      ((Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N)) := by
    refine Finset.filter_congr ?_
    intro kp hk
    have hpos := d31_d_pos N kp hk
    rw [lt_div_iff₀ hpos, one_mul]
  have he : Finset.filter (fun (kp : ℤ × (ℕ × ℕ)) =>
        ((N : ℝ) + (kp.1 : ℝ)) / ((kp.2.1 + kp.2.2 : ℕ) : ℝ) = 1)
      ((Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N))
      = Finset.filter (fun (kp : ℤ × (ℕ × ℕ)) =>
        ((N : ℝ) + (kp.1 : ℝ)) = ((kp.2.1 + kp.2.2 : ℕ) : ℝ))
      ((Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N)) := by
    refine Finset.filter_congr ?_
    intro kp hk
    have hpos := d31_d_pos N kp hk
    rw [div_eq_one_iff_eq (ne_of_gt hpos)]
  rw [hg, he]
  try rfl

#print axioms d31ArithMainTerm_filters


/-- **§2zH**：常数因子可脱掉：`‖(2πi)·d31ArithMainTerm N‖ = o(N / logN N)`
  **等价于** `‖d31ArithMainTerm N‖ = o(N / logN N)`。 -/
theorem norm_twoPiI_mul_arith_o_iff :
    (Tendsto (fun N : ℕ =>
        ‖(2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0)) ↔
      Tendsto (fun N : ℕ => ‖d31ArithMainTerm N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  set k : ℂ := 2 * (Real.pi : ℂ) * I with hkdef
  have hk : (k : ℂ) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
        (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos))) Complex.I_ne_zero
  have hpos : (0 : ℝ) < ‖k‖ := norm_pos_iff.mpr hk
  have hnn : ∀ᶠ N : ℕ in atTop, (0 : ℝ) ≤ (N : ℝ) / logN N := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact div_nonneg (Nat.cast_nonneg N)
      (Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ N)))
  constructor
  · intro h
    have hle : ∀ N : ℕ, ‖d31ArithMainTerm N‖ ≤ ‖k‖⁻¹ * ‖k * d31ArithMainTerm N‖ := by
      intro N
      have h1 : ‖k * d31ArithMainTerm N‖ = ‖k‖ * ‖d31ArithMainTerm N‖ := norm_mul k _
      have h2 : ‖k‖⁻¹ * (‖k‖ * ‖d31ArithMainTerm N‖) = ‖d31ArithMainTerm N‖ := by
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul]
      rw [h1, h2]
    have hb : Tendsto (fun N : ℕ =>
        ‖k * d31ArithMainTerm N‖ / ((N : ℝ) / logN N) * ‖k‖⁻¹) atTop (nhds 0) := by
      simpa using h.mul tendsto_const_nhds
    refine squeeze_zero'
      (g := fun N : ℕ => ‖k * d31ArithMainTerm N‖ / ((N : ℝ) / logN N) * ‖k‖⁻¹)
      (by
        filter_upwards [hnn] with N hN
        exact div_nonneg (norm_nonneg _) hN) ?_ hb
    filter_upwards [hnn] with N hN
    refine le_trans (div_le_div_of_nonneg_right (hle N) hN) (le_of_eq ?_)
    simp only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  · intro h
    have heq : (fun N : ℕ => ‖k * d31ArithMainTerm N‖ / ((N : ℝ) / logN N))
        = (fun N : ℕ => ‖k‖ * (‖d31ArithMainTerm N‖ / ((N : ℝ) / logN N))) := by
      funext N
      rw [norm_mul]
      simp only [div_eq_mul_inv, mul_assoc]
    rw [heq]
    simpa using tendsto_const_nhds.mul h

/-- **§2zH(2)**：`Vmin_31_perron_axiom` 的陈述由两个**最简形式的纯算术命题**推出 ——
  `typeI_Vmin_eq_arith_o`（`Vmin` 与算术主项之差可忽略）与
  `‖d31ArithMainTerm N‖ = o(N / logN N)`（算术主项本身可忽略）。 -/
theorem Vmin_31_perron_of_arith_min
    (h : typeI_Vmin_eq_arith_o)
    (hE : Tendsto (fun N : ℕ => ‖d31ArithMainTerm N‖ / ((N : ℝ) / logN N)) atTop (nhds 0)) :
    Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  Vmin_31_perron_of_arith_only h (norm_twoPiI_mul_arith_o_iff.mpr hE)

#print axioms norm_twoPiI_mul_arith_o_iff
#print axioms Vmin_31_perron_of_arith_min


/-- **§2zI(0)**：`D31Coeff` 的第二指标带有素数截断（`rhoWeight`），非素数处为 `0`。 -/
theorem d31Coeff_notPrime {N : ℕ} {p : ℕ × ℕ} (hp : ¬ p.2.Prime) :
    D31Coeff N p = 0 := by
  unfold D31Coeff
  rw [rhoWeight, if_neg hp]
  exact mul_zero _

/-- **§2zI**：在算术主项的两个筛选和中，加上“第二指标为素数”这一条件不改变和值。 -/
private theorem d31_sum_filter_eq_prime (N : ℕ)
    (f : ℤ × (ℕ × ℕ) → ℂ)
    (hf : ∀ kp, f kp = (kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2)
    (E : ℤ × (ℕ × ℕ) → Prop) [DecidablePred E] (s : Finset (ℤ × (ℕ × ℕ))) :
    ∑ kp ∈ s.filter E, f kp
      = ∑ kp ∈ s.filter (fun kp => E kp ∧ kp.2.2.Prime), f kp := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun kp hk => ?_)
  by_cases hE : E kp
  · by_cases hpr : kp.2.2.Prime
    · simp only [if_pos hE, if_pos (⟨hE, hpr⟩ : E kp ∧ kp.2.2.Prime)]
    · rw [if_pos hE, if_neg (fun h : E kp ∧ kp.2.2.Prime => hpr h.2)]
      have hcz : D31Coeff N kp.2 = 0 := d31Coeff_notPrime hpr
      rw [hf kp, hcz, mul_zero]
  · rw [if_neg hE, if_neg (fun h : E kp ∧ kp.2.2.Prime => hE h.1)]

/-- **§2zI(2)**：算术主项只由 `(m, p)`（`p` 为素数）与整数位移 `k` 组成的项贡献：
  `d31ArithMainTerm N` 是 `Λ₃(m) · ρ_p` 在筛选条件
  `p₁ + p₂ ≶ N + k`（`p₂` 取遍素数）下的加权和。 -/
theorem d31ArithMainTerm_prime (N : ℕ) :
    d31ArithMainTerm N =
      ∑ kp ∈ Finset.filter
          (fun (kp : ℤ × (ℕ × ℕ)) =>
            ((kp.2.1 + kp.2.2 : ℕ) : ℝ) < (N : ℝ) + (kp.1 : ℝ) ∧ kp.2.2.Prime)
          ((Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N)),
        (fun kp => (kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2) kp
        + (1 / 2 : ℂ)
          * ∑ kp ∈ Finset.filter
              (fun (kp : ℤ × (ℕ × ℕ)) =>
                (N : ℝ) + (kp.1 : ℝ) = ((kp.2.1 + kp.2.2 : ℕ) : ℝ) ∧ kp.2.2.Prime)
              ((Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N)),
            (fun kp => (kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2) kp := by
  classical
  rw [d31ArithMainTerm_filters N,
    d31_sum_filter_eq_prime N
      (fun kp => (kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2)
      (fun _ => rfl) (fun kp => ((kp.2.1 + kp.2.2 : ℕ) : ℝ) < (N : ℝ) + (kp.1 : ℝ))
      ((Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N)),
    d31_sum_filter_eq_prime N
      (fun kp => (kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2)
      (fun _ => rfl) (fun kp => (N : ℝ) + (kp.1 : ℝ) = ((kp.2.1 + kp.2.2 : ℕ) : ℝ))
      ((Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N))]
  try rfl

#print axioms d31_sum_filter_eq_prime
#print axioms d31ArithMainTerm_prime


/-- **§2zJ(1)**：公理的陈述加上 Perron 表示精度 `typeI_Vmin_eq_arith_o`
  ⟹ 算术主项本身可忽略。与 §2zH(2) 合起来，说明在解析精度假设之下，
  `Vmin_31_perron_axiom` 的内容**恰好等于** `‖d31ArithMainTerm N‖ = o(N / logN N)`。 -/
theorem arith_o_of_Vmin_31_perron
    (hax : Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0))
    (h1 : typeI_Vmin_eq_arith_o) :
    Tendsto (fun N : ℕ => ‖d31ArithMainTerm N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  refine norm_twoPiI_mul_arith_o_iff.mp ?_
  have htri : ∀ᶠ N : ℕ in atTop,
      ‖(2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖ / ((N : ℝ) / logN N)
        ≤ ‖VminComp (majorArcs N) N 3 1 - (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N‖
            / ((N : ℝ) / logN N)
          + ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)
          + ‖R1 N‖ / ((N : ℝ) / logN N) := by
    filter_upwards [hden_eventually] with N hN
    set X : ℂ := (2 * (Real.pi : ℂ) * I : ℂ) * d31ArithMainTerm N
    set Y : ℂ := VminComp (majorArcs N) N 3 1
    set Z : ℂ := R1 N
    have ht : X = (X - Y) + (Y - Z) + Z := by abel
    have htri' : ‖(X - Y) + (Y - Z) + Z‖ ≤ ‖X - Y‖ + ‖Y - Z‖ + ‖Z‖ := by
      refine le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) (le_refl _))
    have hsum : ‖X‖ ≤ ‖X - Y‖ + ‖Y - Z‖ + ‖Z‖ := by
      refine (le_of_eq (congrArg norm ht)).trans htri'
    have hrev : ‖X - Y‖ = ‖Y - X‖ := norm_sub_rev X Y
    rw [hrev] at hsum
    refine le_trans (div_le_div_of_nonneg_right hsum hN) (le_of_eq ?_)
    simp only [div_eq_mul_inv, add_mul]
  refine squeeze_zero'
    (by
      filter_upwards [hden_eventually] with N hN
      exact div_nonneg (norm_nonneg _) hN) htri ?_
  simpa using Tendsto.add (Tendsto.add h1 hax) R1_o_div_NL

/-- **§2zJ(2)**：在解析精度假设 `typeI_Vmin_eq_arith_o` 之下，
  `Vmin_31_perron_axiom` 的陈述**等价于**纯算术命题
  `‖d31ArithMainTerm N‖ = o(N / logN N)`。 -/
theorem arith_o_iff_Vmin_31_perron (h1 : typeI_Vmin_eq_arith_o) :
    (Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0)) ↔
      Tendsto (fun N : ℕ => ‖d31ArithMainTerm N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  constructor
  · exact fun h => arith_o_of_Vmin_31_perron h h1
  · exact fun h => Vmin_31_perron_of_arith_min h1 h

#print axioms arith_o_of_Vmin_31_perron
#print axioms arith_o_iff_Vmin_31_perron


/-- **§2zK(1)**：算术主项的无条件三角不等式上界 —— 它被同一批项的 ℓ¹ 和控制。 -/
theorem d31ArithMainTerm_norm_le_sum (N : ℕ) :
    ‖d31ArithMainTerm N‖
      ≤ (2 : ℝ) * ∑ kp ∈ ((Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N)),
        ‖(fun kp => (kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2) kp‖ := by
  have hhalf : ‖((1 / 2 : ℂ))‖ ≤ (1 : ℝ) := by
    have hcast : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hcast, norm_ofReal_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)]
    norm_num
  rw [d31ArithMainTerm_filters N]
  refine (norm_add_le _ _).trans ?_
  refine le_trans (add_le_add ?_ ?_) (le_of_eq (two_mul _).symm)
  · refine le_trans (norm_sum_le _ _)
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hi => (Finset.mem_filter.mp hi).1) (fun i _ _ => norm_nonneg _))
  · refine le_trans (norm_mul_le _ _)
      (le_trans (mul_le_of_le_one_left (norm_nonneg _) hhalf) ?_)
    refine le_trans (norm_sum_le _ _)
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hi => (Finset.mem_filter.mp hi).1) (fun i _ _ => norm_nonneg _))

/-- **§2zK(2)**：算术小性 (2) 的 **ℓ¹ 充分条件**。若
  `Σ_{k,p} ‖κ N k /(N+k) · D31Coeff N p‖ = o(N / logN N)`，则
  `‖d31ArithMainTerm N‖ = o(N / logN N)`。这里必须出现小弧 Ramanujan 和
  `κ N k` 的抵消与素数系数 `D31Coeff` 的矩估计 —— 即论文 Appendix B 的算术核心。 -/
theorem arith_o_of_arithAbsSum_o
    (h : Tendsto (fun N : ℕ =>
        ((2 : ℝ) * ∑ kp ∈ ((Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N)),
            ‖(fun kp => (kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2) kp‖)
          / ((N : ℝ) / logN N))
      atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ‖d31ArithMainTerm N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  refine squeeze_zero'
    (g := fun N : ℕ =>
      ((2 : ℝ) * ∑ kp ∈ ((Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N)),
          ‖(fun kp => (kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2) kp‖)
        / ((N : ℝ) / logN N))
    (by
      filter_upwards [hden_eventually] with N hN
      exact div_nonneg (norm_nonneg _) hN)
    (by
      filter_upwards [hden_eventually] with N hN
      exact div_le_div_of_nonneg_right (d31ArithMainTerm_norm_le_sum N) hN)
    h

/-- **§2zK(3)**：最终形式 —— 解析缺口 `typeI_Vmin_eq_arith_o` 加上 **一条** ℓ¹ 小性
  就推出 `Vmin_31_perron_axiom` 的陈述。 -/
theorem Vmin_31_perron_of_arithAbs_o (h1 : typeI_Vmin_eq_arith_o)
    (h : Tendsto (fun N : ℕ =>
        ((2 : ℝ) * ∑ kp ∈ ((Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N)),
            ‖(fun kp => (kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2) kp‖)
          / ((N : ℝ) / logN N))
      atTop (nhds 0)) :
    Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  Vmin_31_perron_of_arith_min h1 (arith_o_of_arithAbsSum_o h)

#print axioms d31ArithMainTerm_norm_le_sum
#print axioms arith_o_of_arithAbsSum_o
#print axioms Vmin_31_perron_of_arithAbs_o

/-! ### §2zL：迁移到**纸面横坐标** `2 + perronEps N / 2`（N 相关的围道移动）

§2zB(3)(4) 的横坐标迁移只对**固定** `c ∈ [2,3]` 成立；论文 Appendix B 的中心化围道用的
是 N 相关实部 `2 + perronEps N / 2`（见 `PerronCenteredHorizontal.lean`）。本节把定量迁移界
与等价性推广到该 N 相关横坐标：这是连接 `typeI_Vmin_eq_d31PerronVert_o` 与纸面围道的
最后一类**纯围道几何**引理（中心化残差因子 `Φ = centeredResiduePhiExt N` 仍另需估计）。 -/

theorem eventually_paperLine_ge_two :
    ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ 2 + perronEps N / 2 := by
  filter_upwards [eventually_perronEps_pos] with N h
  linarith

theorem eventually_paperLine_le_three :
    ∀ᶠ N : ℕ in atTop, 2 + perronEps N / 2 ≤ (3 : ℝ) := by
  filter_upwards [eventually_perronEps_lt_one] with N h
  linarith

private theorem div_logN_ge_one_eventually :
    ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ (N : ℝ) / logN N := by
  filter_upwards [eventually_ge_atTop 9] with N hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : (0 : ℕ) < N)
  have hLp : (0 : ℝ) < logN N := logN_pos N (by omega)
  have h2 : logN N ≤ (N : ℝ) := by
    show Real.log (N : ℝ) ≤ (N : ℝ)
    have := Real.log_le_sub_one_of_pos hN0
    linarith
  refine (le_div_iff₀ hLp).mpr ?_
  rw [one_mul]
  exact h2

/-- **§2zL(2)** 定量迁移界：`perronC N → 2 + perronEps N / 2` 的竖线差为
`O(paramP N · log⁶N / N)`（与 §2zB(3) 的固定横坐标同阶）。 -/
private theorem paperLine_shift_norm_le (N : ℕ) (hN9 : (9 : ℕ) ≤ N)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hcN : (2 : ℝ) ≤ perronC N ∧ perronC N ≤ (3 : ℝ))
    (hb : (2 : ℝ) ≤ 2 + perronEps N / 2 ∧ 2 + perronEps N / 2 ≤ (3 : ℝ)) :
    ‖d31PerronTruncVert N - d31PerronTruncVertAt N (2 + perronEps N / 2)‖
      ≤ 20480 * (paramP N * (Real.log (N : ℝ)) ^ 6 / (N : ℝ)) := by
  obtain ⟨hcN2, hcN3⟩ := hcN
  obtain ⟨hb2, hb3⟩ := hb
  have hNpos : (0 : ℕ) < N := by omega
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : (1 : ℕ) ≤ N)
  have hL : (1 : ℝ) ≤ Real.log (N : ℝ) := logN_ge_one N hN9
  have hL0 : (0 : ℝ) ≤ Real.log (N : ℝ) := by linarith
  have hEps : (0 : ℝ) ≤ perronEps N := by
    unfold perronEps
    refine div_nonneg (Real.log_nonneg hL) ?_
    exact Real.rpow_nonneg (by linarith) _
  have hT : (0 : ℝ) < paperImHeight N := paperImHeight_pos N hNpos
  have hT4 : (N : ℝ) ^ (4 : ℝ) ≤ paperImHeight N := by
    unfold paperImHeight
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hEps])
  have h3T : (N : ℝ) ^ (3 : ℝ) / paperImHeight N ≤ 1 / (N : ℝ) := by
    have h4 : (N : ℝ) ^ (3 : ℝ) * (N : ℝ) = (N : ℝ) ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = (3 : ℝ) + (1 : ℝ) by norm_num, Real.rpow_add hN0, Real.rpow_one]
    refine (div_le_div_iff₀ hT hN0).mpr ?_
    calc (N : ℝ) ^ (3 : ℝ) * (N : ℝ) = (N : ℝ) ^ (4 : ℝ) := h4
      _ ≤ paperImHeight N := hT4
      _ = 1 * paperImHeight N := by ring
  have hLp2 : Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hp : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hle : ((N + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
      have h : (N : ℕ) + 1 ≤ N * N := by nlinarith
      push_cast
      rw [pow_two]
      exact_mod_cast h
    have h1 := Real.log_le_log hp hle
    have h2 : Real.log ((N : ℝ) ^ 2) = 2 * Real.log (N : ℝ) := by
      rw [Real.log_pow] <;> norm_num
    linarith
  have hP0 : (0 : ℝ) ≤ paramP N := (paramP_pos N).le
  have hB : (1 : ℝ) + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
      ≤ 10 * paramP N * (Real.log (N : ℝ)) ^ 2 := by
    have hPl : (1 : ℝ) ≤ paramP N := paramP_ge_one N
    have h13 : (1 : ℝ) + Real.log ((N + 1 : ℕ) : ℝ) ≤ 3 * Real.log (N : ℝ) := by linarith
    have hpos : (0 : ℝ) ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by
      have h := Real.log_nonneg
        (by exact_mod_cast (by omega : (1 : ℕ) ≤ N + 1) : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ))
      linarith
    have h3L : (0 : ℝ) ≤ 3 * Real.log (N : ℝ) := by linarith
    have hs : (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ (3 * Real.log (N : ℝ)) ^ 2 :=
      by nlinarith [h13, hpos, h3L]
    have h9 : (3 * Real.log (N : ℝ)) ^ 2 = 9 * (Real.log (N : ℝ)) ^ 2 := by ring
    have hsq : (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ 9 * (Real.log (N : ℝ)) ^ 2 :=
      hs.trans (le_of_eq h9)
    have hle : paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
        ≤ paramP N * (9 * (Real.log (N : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left hsq hP0
    have h1P : (1 : ℝ) ≤ paramP N * (Real.log (N : ℝ)) ^ 2 := by nlinarith
    nlinarith
  have hlen : |(2 + perronEps N / 2) - perronC N| ≤ (1 : ℝ) := by
    rw [abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩
  have hlen' : (2048 * |(2 + perronEps N / 2) - perronC N|) ≤ 2048 * 1 :=
    mul_le_mul_of_nonneg_left hlen (by norm_num : (0 : ℝ) ≤ (2048 : ℝ))
  have hX : (0 : ℝ) ≤ (N : ℝ) ^ (3 : ℝ) / paperImHeight N := div_nonneg
    (le_of_lt (Real.rpow_pos_of_pos hN0 _)) (le_of_lt hT)
  have hA0 : (0 : ℝ) ≤ 1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
    nlinarith [hP0, sq_nonneg (1 + Real.log ((N + 1 : ℕ) : ℝ))]
  have hL4 : (0 : ℝ) ≤ (Real.log (N : ℝ)) ^ 4 := pow_nonneg hL0 4
  have h3 : (2048 * |(2 + perronEps N / 2) - perronC N|)
      * ((N : ℝ) ^ (3 : ℝ) / paperImHeight N)
      * (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
      ≤ (2048 * 1) * (1 / (N : ℝ)) * (10 * paramP N * (Real.log (N : ℝ)) ^ 2) :=
    prod_bound (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2048) (abs_nonneg _)) hX hA0
      hlen' h3T hB
  have hnum : (2048 * 1) * (1 / (N : ℝ)) * (10 * paramP N * (Real.log (N : ℝ)) ^ 2)
      * (Real.log (N : ℝ)) ^ 4 = 20480 * (paramP N * (Real.log (N : ℝ)) ^ 6 / (N : ℝ)) := by
    field_simp
    ring
  rw [d31PerronTruncVert_at N]
  have h := shift_norm_le_of_interval N (by omega) ⟨hcN2, hcN3⟩ ⟨hb2, hb3⟩ hP
  refine le_trans (le_of_eq (norm_sub_rev _ _)) (le_trans h ?_)
  exact le_trans (mul_le_mul_of_nonneg_right h3 hL4) (le_of_eq hnum)

/-- **§2zL(3)**：`‖d31PerronTruncVert N − d31PerronTruncVertAt N (2 + perronEps N / 2)‖
= o(N / logN N)` —— 横坐标迁移到纸面竖线在 `Vmin` 尺度上无代价。 -/
theorem d31PerronTruncVert_sub_paperLine_o :
    Tendsto (fun N : ℕ =>
        ‖d31PerronTruncVert N - d31PerronTruncVertAt N (2 + perronEps N / 2)‖
          / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hlim : Tendsto (fun N : ℕ =>
      (20480 : ℝ) * (paramP N * (Real.log (N : ℝ)) ^ 6 / (N : ℝ))) atTop (nhds 0) := by
    have h := CrossTerm.tendsto_P_pow_mul_poly_div_N (1 : ℝ) (6 : ℝ)
      (by norm_num) (by norm_num)
    convert tendsto_const_nhds.mul h using 1
    · ext N
      rw [Real.rpow_one,
        show (Real.log (N : ℝ)) ^ (6 : ℝ) = (Real.log (N : ℝ)) ^ 6 from
          Real.rpow_natCast _ _]
    · norm_num
  refine squeeze_zero'
    (by
      filter_upwards [hden_eventually] with N hN
      exact div_nonneg (norm_nonneg _) hN) ?_ hlim
  filter_upwards [CrossTerm.eventually_two_paramP_sq_le_N, eventually_ge_atTop 9,
    hc2_perronC_eventually, hc3_perronC_eventually, eventually_paperLine_ge_two,
    eventually_paperLine_le_three, div_logN_ge_one_eventually] with
      N hPN hN9 hcN2 hcN3 hb2 hb3 hden1
  refine le_trans (div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hden1) ?_
  rw [div_one]
  exact paperLine_shift_norm_le N hN9 hPN ⟨hcN2, hcN3⟩ ⟨hb2, hb3⟩

/-- **§2zL(4)**：把 `typeI_Vmin_eq_d31PerronVert_o` 中的竖线换成**纸面竖线**
`Re s = 2 + perronEps N / 2` 后，`o(N / logN N)` 断言不变（等价）。 -/
theorem typeI_Vmin_eq_d31PerronVert_paperLine :
    (Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1
          - d31PerronTruncVertAt N (2 + perronEps N / 2)‖ / ((N : ℝ) / logN N))
      atTop (nhds 0)) ↔ typeI_Vmin_eq_d31PerronVert_o := by
  have ho := d31PerronTruncVert_sub_paperLine_o
  have hnn : ∀ᶠ N : ℕ in atTop, (0 : ℝ) ≤ (N : ℝ) / logN N := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact div_nonneg (Nat.cast_nonneg N)
      (Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ N)))
  have htri1 : ∀ᶠ N : ℕ in atTop,
      ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N‖ / ((N : ℝ) / logN N)
      ≤ ‖VminComp (majorArcs N) N 3 1
          - d31PerronTruncVertAt N (2 + perronEps N / 2)‖ / ((N : ℝ) / logN N)
        + ‖d31PerronTruncVert N - d31PerronTruncVertAt N (2 + perronEps N / 2)‖
          / ((N : ℝ) / logN N) := by
    filter_upwards [hnn] with N hN
    have htr : VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N
        = (VminComp (majorArcs N) N 3 1 - d31PerronTruncVertAt N (2 + perronEps N / 2))
        + (d31PerronTruncVertAt N (2 + perronEps N / 2) - d31PerronTruncVert N) := by abel
    have hle : ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N‖
        ≤ ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVertAt N (2 + perronEps N / 2)‖
          + ‖d31PerronTruncVert N - d31PerronTruncVertAt N (2 + perronEps N / 2)‖ := by
      rw [htr]
      refine le_trans (norm_add_le _ _) (add_le_add_right ?_ _)
      exact le_of_eq (norm_sub_rev _ _)
    calc ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N‖ / ((N : ℝ) / logN N)
        ≤ (‖VminComp (majorArcs N) N 3 1
              - d31PerronTruncVertAt N (2 + perronEps N / 2)‖
            + ‖d31PerronTruncVert N - d31PerronTruncVertAt N (2 + perronEps N / 2)‖)
          / ((N : ℝ) / logN N) := div_le_div_of_nonneg_right hle hN
        _ = ‖VminComp (majorArcs N) N 3 1
              - d31PerronTruncVertAt N (2 + perronEps N / 2)‖ / ((N : ℝ) / logN N)
          + ‖d31PerronTruncVert N - d31PerronTruncVertAt N (2 + perronEps N / 2)‖
            / ((N : ℝ) / logN N) := by simp only [div_eq_mul_inv, add_mul]
  have htri2 : ∀ᶠ N : ℕ in atTop,
      ‖VminComp (majorArcs N) N 3 1
        - d31PerronTruncVertAt N (2 + perronEps N / 2)‖ / ((N : ℝ) / logN N)
      ≤ ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N‖ / ((N : ℝ) / logN N)
        + ‖d31PerronTruncVert N - d31PerronTruncVertAt N (2 + perronEps N / 2)‖
          / ((N : ℝ) / logN N) := by
    filter_upwards [hnn] with N hN
    have htr : VminComp (majorArcs N) N 3 1 - d31PerronTruncVertAt N (2 + perronEps N / 2)
        = (VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N)
        + (d31PerronTruncVert N - d31PerronTruncVertAt N (2 + perronEps N / 2)) := by abel
    have hle : ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVertAt N (2 + perronEps N / 2)‖
        ≤ ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N‖
          + ‖d31PerronTruncVert N - d31PerronTruncVertAt N (2 + perronEps N / 2)‖ := by
      rw [htr]
      exact norm_add_le _ _
    calc ‖VminComp (majorArcs N) N 3 1
          - d31PerronTruncVertAt N (2 + perronEps N / 2)‖ / ((N : ℝ) / logN N)
        ≤ (‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N‖
            + ‖d31PerronTruncVert N - d31PerronTruncVertAt N (2 + perronEps N / 2)‖)
          / ((N : ℝ) / logN N) := div_le_div_of_nonneg_right hle hN
        _ = ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N‖ / ((N : ℝ) / logN N)
          + ‖d31PerronTruncVert N - d31PerronTruncVertAt N (2 + perronEps N / 2)‖
            / ((N : ℝ) / logN N) := by simp only [div_eq_mul_inv, add_mul]
  constructor
  · intro h
    refine squeeze_zero'
      (by
        filter_upwards [hnn] with N hN
        exact div_nonneg (norm_nonneg _) hN) htri1 ?_
    convert Tendsto.add h ho using 1
    all_goals first | rfl | norm_num
  · intro h
    refine squeeze_zero'
      (by
        filter_upwards [hnn] with N hN
        exact div_nonneg (norm_nonneg _) hN) htri2 ?_
    convert Tendsto.add h ho using 1
    all_goals first | rfl | norm_num

#print axioms eventually_paperLine_le_three
#print axioms d31PerronTruncVert_sub_paperLine_o
#print axioms typeI_Vmin_eq_d31PerronVert_paperLine


/-! ### §2zM：Φ-中心化缺口具名 + Appendix B 路线的完整装配

§2zL 已把**横坐标**差异吸收掉，因此 `centeredPerronTildePaper`（Φ-加权的纸面竖线积分）
与 `d31PerronTruncVertAt N (2 + perronEps N / 2)` 之间的差，就是 Appendix B 路线里
唯一剩下的复分析内容：中心化残差因子 `Φ = centeredResiduePhiExt N` 的 `‖Φ − 1‖` 估计。
本节把它具名，并把「Appendix B.1 的截断 Perron 公式 + Φ 缺口 + 算术小性」装配成公理陈述。 -/

/-- **§2zM(1) 具名 Φ-中心化缺口**：纸面竖线（`Re s = 2 + perronEps N / 2`）上
中心化 Perron 积分 `centeredPerronTildePaper N` 与未中心化的 D31 截断 Perron 积分之差为
`o(N / logN N)`。等价的其它说法：`‖centeredResiduePhiExt N s − 1‖` 在该竖线上的积分贡献可忽略。 -/
noncomputable def typeI_paperPerron_eq_d31VertPaperLine_o : Prop :=
  Tendsto (fun N : ℕ =>
      ‖centeredPerronTildePaper N - d31PerronTruncVertAt N (2 + perronEps N / 2)‖
        / ((N : ℝ) / logN N)) atTop (nhds 0)

/-- **§2zM(2)**：Appendix B.1 缺口 + Φ 缺口 ⟹ `VminComp` 与**纸面竖线** D31 截断积分之差为
`o(N / logN N)`（纯三角不等式；横坐标已由 §2zL 对齐）。 -/
theorem d31VertPaperLine_o_of_paperPerron_and_phiGap
    (h1 : typeI_Vmin_eq_paperPerron_o) (h2 : typeI_paperPerron_eq_d31VertPaperLine_o) :
    Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1
          - d31PerronTruncVertAt N (2 + perronEps N / 2)‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  have e1 : Tendsto (fun N : ℕ =>
      ‖VminComp (majorArcs N) N 3 1 - centeredPerronTildePaper N‖
        / ((N : ℝ) / logN N)) atTop (nhds 0) := h1
  have e2 : Tendsto (fun N : ℕ =>
      ‖centeredPerronTildePaper N - d31PerronTruncVertAt N (2 + perronEps N / 2)‖
        / ((N : ℝ) / logN N)) atTop (nhds 0) := h2
  have htri : ∀ᶠ N : ℕ in atTop,
      ‖VminComp (majorArcs N) N 3 1
        - d31PerronTruncVertAt N (2 + perronEps N / 2)‖ / ((N : ℝ) / logN N)
      ≤ ‖VminComp (majorArcs N) N 3 1 - centeredPerronTildePaper N‖ / ((N : ℝ) / logN N)
        + ‖centeredPerronTildePaper N - d31PerronTruncVertAt N (2 + perronEps N / 2)‖
          / ((N : ℝ) / logN N) := by
    filter_upwards [hden_eventually] with N hN
    have htr : VminComp (majorArcs N) N 3 1 - d31PerronTruncVertAt N (2 + perronEps N / 2)
        = (VminComp (majorArcs N) N 3 1 - centeredPerronTildePaper N)
        + (centeredPerronTildePaper N - d31PerronTruncVertAt N (2 + perronEps N / 2)) := by abel
    have hle : ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVertAt N (2 + perronEps N / 2)‖
        ≤ ‖VminComp (majorArcs N) N 3 1 - centeredPerronTildePaper N‖
          + ‖centeredPerronTildePaper N - d31PerronTruncVertAt N (2 + perronEps N / 2)‖ := by
      rw [htr]
      exact norm_add_le _ _
    refine le_trans (div_le_div_of_nonneg_right hle hN) (le_of_eq ?_)
    simp only [div_eq_mul_inv, add_mul]
  refine squeeze_zero'
    (by
      filter_upwards [hden_eventually] with N hN
      exact div_nonneg (norm_nonneg _) hN) htri ?_
  simpa using Tendsto.add e1 e2

/-- **§2zM(3)**：Appendix B.1 缺口 + Φ 缺口 ⟹ 纯算术断言 `typeI_Vmin_eq_arith_o`。
即：在纸面围道上，公理的**解析半边**恰好分解为「截断 Perron 公式」与「Φ 中心化」两项。 -/
theorem arith_o_of_paperPerron_and_phiGap
    (h1 : typeI_Vmin_eq_paperPerron_o) (h2 : typeI_paperPerron_eq_d31VertPaperLine_o) :
    typeI_Vmin_eq_arith_o :=
  typeI_Vmin_eq_d31PerronVert_iff_arith.1
    (typeI_Vmin_eq_d31PerronVert_paperLine.mp
      (d31VertPaperLine_o_of_paperPerron_and_phiGap h1 h2))

/-- **§2zM(4) Appendix B 路线的装配定理**：
(A) Appendix B.1 的截断 Perron 公式（`typeI_Vmin_eq_paperPerron_o`）、
(B) Φ-中心化缺口（`typeI_paperPerron_eq_d31VertPaperLine_o`）、
(C) 算术小性 `‖d31ArithMainTerm N‖ = o(N / logN N)`（其 ℓ¹ 充分条件见 §2zK
`Vmin_31_perron_of_arithAbs_o`）⟹ `Vmin_31_perron_axiom` 的陈述。
三条假设中 (A) 是论文正文的解析内容，(B) 是本次审计识别出的**唯一剩余围道引理**，
(C) 是纯算术（奇异级数 / 有效 PNT）内容。 -/
theorem Vmin_31_perron_of_paperRoute
    (h1 : typeI_Vmin_eq_paperPerron_o)
    (h2 : typeI_paperPerron_eq_d31VertPaperLine_o)
    (hE : Tendsto (fun N : ℕ => ‖d31ArithMainTerm N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0)) :
    Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  Vmin_31_perron_of_arith_min (arith_o_of_paperPerron_and_phiGap h1 h2) hE

#print axioms typeI_paperPerron_eq_d31VertPaperLine_o
#print axioms d31VertPaperLine_o_of_paperPerron_and_phiGap
#print axioms arith_o_of_paperPerron_and_phiGap
#print axioms Vmin_31_perron_of_paperRoute


/-! ### §2zN：Φ 缺口的**平行线不变性**，以及两条具名解析缺口在 Φ 缺口下的等价

仓库里有两条平行的"解析缺口"：§2yy2 的 `typeI_Vmin_eq_paperPerron_o`
（`VminComp` vs **中心化**纸面 Perron 积分）与 §2zA 的 `typeI_Vmin_eq_d31PerronVert_o`
（`VminComp` vs **未中心化** D31 截断竖线积分）。本节证明：两者相差**恰好**是
Φ-中心化缺口 (B)，即 `Vmin` 缺口 = (A) ∧ (B) 的分解是无损的。 -/

private theorem div_norm_triangle (A B C : ℕ → ℂ)
    (h : ∀ᶠ N : ℕ in atTop, (0 : ℝ) ≤ (N : ℝ) / logN N) :
    ∀ᶠ N : ℕ in atTop,
      ‖A N - C N‖ / ((N : ℝ) / logN N)
        ≤ ‖A N - B N‖ / ((N : ℝ) / logN N)
          + ‖B N - C N‖ / ((N : ℝ) / logN N) := by
  filter_upwards [h] with N hN
  have htr : A N - C N = (A N - B N) + (B N - C N) := by abel
  have hle : ‖A N - C N‖ ≤ ‖A N - B N‖ + ‖B N - C N‖ := by
    rw [htr]
    exact norm_add_le _ _
  refine le_trans (div_le_div_of_nonneg_right hle hN) (le_of_eq ?_)
  simp only [div_eq_mul_inv, add_mul]

private theorem o_norm_sub_rev {f g : ℕ → ℂ}
    (h : Tendsto (fun N : ℕ => ‖f N - g N‖ / ((N : ℝ) / logN N)) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ‖g N - f N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  refine squeeze_zero'
    (g := fun N : ℕ => ‖f N - g N‖ / ((N : ℝ) / logN N))
    (by
      filter_upwards [hden_eventually] with N hN
      exact div_nonneg (norm_nonneg _) hN)
    (by
      filter_upwards [hden_eventually] with N hN
      exact div_le_div_of_nonneg_right (le_of_eq (norm_sub_rev _ _)) hN)
    h

/-- **§2zN(1)**：Φ 缺口在**未中心化**竖线 `d31PerronTruncVert`（横坐标 `perronC N`）上的形式。 -/
noncomputable def typeI_paperPerron_eq_d31Vert_o : Prop :=
  Tendsto (fun N : ℕ =>
      ‖centeredPerronTildePaper N - d31PerronTruncVert N‖ / ((N : ℝ) / logN N)) atTop (nhds 0)

/-- **§2zN(2)**：Φ 缺口与所选的**平行竖线无关**（纸面横坐标 `2 + perronEps N/2` ↔
`perronC N`）——由 §2zL(3) 的横坐标迁移界直接得到。 -/
theorem phiGap_line_iff :
    typeI_paperPerron_eq_d31VertPaperLine_o ↔ typeI_paperPerron_eq_d31Vert_o := by
  have ho := d31PerronTruncVert_sub_paperLine_o
  have hor := o_norm_sub_rev ho
  constructor
  · intro h
    have hA : Tendsto (fun N : ℕ =>
        ‖centeredPerronTildePaper N - d31PerronTruncVertAt N (2 + perronEps N / 2)‖
          / ((N : ℝ) / logN N)) atTop (nhds 0) := h
    have ht := div_norm_triangle (fun N => centeredPerronTildePaper N)
      (fun N => d31PerronTruncVertAt N (2 + perronEps N / 2)) (fun N => d31PerronTruncVert N)
      hden_eventually
    refine squeeze_zero'
      (by
        filter_upwards [hden_eventually] with N hN
        exact div_nonneg (norm_nonneg _) hN) ht ?_
    simpa using Tendsto.add hA hor
  · intro h
    have hA : Tendsto (fun N : ℕ =>
        ‖centeredPerronTildePaper N - d31PerronTruncVert N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := h
    have ht := div_norm_triangle (fun N => centeredPerronTildePaper N)
      (fun N => d31PerronTruncVert N)
      (fun N => d31PerronTruncVertAt N (2 + perronEps N / 2)) hden_eventually
    refine squeeze_zero'
      (by
        filter_upwards [hden_eventually] with N hN
        exact div_nonneg (norm_nonneg _) hN) ht ?_
    simpa using Tendsto.add hA ho

/-- **§2zN(3)**：在 Φ 缺口下，§2yy2 的缺口与 §2zA 的缺口**互相推出**。 -/
theorem d31PerronVert_o_of_paperPerron_and_phiGap
    (h1 : typeI_Vmin_eq_paperPerron_o) (h2 : typeI_paperPerron_eq_d31Vert_o) :
    typeI_Vmin_eq_d31PerronVert_o := by
  have e1 : Tendsto (fun N : ℕ =>
      ‖VminComp (majorArcs N) N 3 1 - centeredPerronTildePaper N‖
        / ((N : ℝ) / logN N)) atTop (nhds 0) := h1
  have e2 : Tendsto (fun N : ℕ =>
      ‖centeredPerronTildePaper N - d31PerronTruncVert N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := h2
  have ht := div_norm_triangle (fun N => VminComp (majorArcs N) N 3 1)
    (fun N => centeredPerronTildePaper N) (fun N => d31PerronTruncVert N) hden_eventually
  refine squeeze_zero'
    (by
      filter_upwards [hden_eventually] with N hN
      exact div_nonneg (norm_nonneg _) hN) ht ?_
  simpa using Tendsto.add e1 e2

theorem paperPerron_o_of_d31Vert_and_phiGap
    (h : typeI_Vmin_eq_d31PerronVert_o) (h2 : typeI_paperPerron_eq_d31Vert_o) :
    typeI_Vmin_eq_paperPerron_o := by
  have e1 : Tendsto (fun N : ℕ =>
      ‖VminComp (majorArcs N) N 3 1 - d31PerronTruncVert N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := h
  have e2 : Tendsto (fun N : ℕ =>
      ‖d31PerronTruncVert N - centeredPerronTildePaper N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := o_norm_sub_rev h2
  have ht := div_norm_triangle (fun N => VminComp (majorArcs N) N 3 1)
    (fun N => d31PerronTruncVert N) (fun N => centeredPerronTildePaper N) hden_eventually
  refine squeeze_zero'
    (by
      filter_upwards [hden_eventually] with N hN
      exact div_nonneg (norm_nonneg _) hN) ht ?_
  simpa using Tendsto.add e1 e2

/-- **§2zN(4)**：Φ 缺口把两条具名解析缺口**等价**起来。 -/
theorem paperPerron_iff_d31Vert_of_phiGap (h2 : typeI_paperPerron_eq_d31Vert_o) :
    typeI_Vmin_eq_paperPerron_o ↔ typeI_Vmin_eq_d31PerronVert_o :=
  ⟨fun h1 => d31PerronVert_o_of_paperPerron_and_phiGap h1 h2,
    fun h => paperPerron_o_of_d31Vert_and_phiGap h h2⟩

#print axioms div_norm_triangle
#print axioms phiGap_line_iff
#print axioms d31PerronVert_o_of_paperPerron_and_phiGap
#print axioms paperPerron_iff_d31Vert_of_phiGap


/-! ### §2zO：中心化因子 Φ 的**逐点**界（纸面竖线上）+ 竖线段积分的一致界工具

修正 §2zL/§2zM/§2zN 的措辞：`centeredPerronTildePaper N` 是**围道积分**
`(1/(2πi)) · vertSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) (2 + perronEps N/2) N^(4+perronEps N)`
（`Goldbach/PerronTypeIReduction.lean:8538`），而 `d31PerronTruncVert` 是**离散 Perron 和**。
故 §2zM(1) 的缺口 (B) 同时包含 (B1) 中心化偏差 `Φ − residuePhi` 的估计与 (B2) 积分↔和的转换；
**不是**「`‖Φ − 1‖` 很小」。本节给出 (B1) 所需的逐点界（此前只在
`PerronCenteredEstimate.lean` 里以一般 `s` 的形式存在，尚未特化到纸面竖线），
以及 (B2) 需要的竖线段一致界工具。 -/

/-- **§2zO(1)** 中心化偏差的逐点界（`PerronCenteredEstimate.lean:182` 的
`centeredResiduePhiExt` 版本：`Φ_ext = Φ` 在 `s ≠ 0` 处成立）。 -/
theorem phiExt_sub_residuePhi_norm_le (N : ℕ) (s : ℂ) (hs : (1 : ℝ) ≤ s.re) (hs0 : s ≠ 0) :
    ‖centeredResiduePhiExt N s - residuePhi N s‖
      ≤ 2 * (4 * (N : ℝ)) ^ (s.re - 1)
          * ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k| := by
  rw [centeredResiduePhiExt_eq N hs0]
  exact centeredResiduePhi_sub_norm_le_of_one_le_re N s hs

/-- **§2zO(2)** 把 `κ` 求和换成 `paramP` 显式界。 -/
theorem phiExt_sub_residuePhi_norm_le_P (N : ℕ) (s : ℂ) (hs : (1 : ℝ) ≤ s.re) (hs0 : s ≠ 0)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖centeredResiduePhiExt N s - residuePhi N s‖
      ≤ 2 * (4 * (N : ℝ)) ^ (s.re - 1)
          * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
  refine le_trans (phiExt_sub_residuePhi_norm_le N s hs hs0) ?_
  refine mul_le_mul_of_nonneg_left (sum_kappa_Icc_le_P N hP) ?_
  exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)

/-- **§2zO(3)** Φ 本身的逐点界（同上，系数 3）。 -/
theorem phiExt_norm_le_P (N : ℕ) (s : ℂ) (hs : (1 : ℝ) ≤ s.re) (hs0 : s ≠ 0)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖centeredResiduePhiExt N s‖
      ≤ 3 * (4 * (N : ℝ)) ^ (s.re - 1)
          * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
  rw [centeredResiduePhiExt_eq N hs0]
  refine le_trans (centeredResiduePhi_norm_le N s hs) ?_
  refine mul_le_mul_of_nonneg_left (sum_kappa_Icc_le_P N hP) ?_
  exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)

private theorem paperLine_re (N : ℕ) (t : ℝ) :
    ((2 + perronEps N / 2 : ℝ) + t * I : ℂ).re = (2 : ℝ) + perronEps N / 2 := by
  simp

private theorem perronEps_nonneg_ofNine (N : ℕ) (hN9 : (9 : ℕ) ≤ N) :
    (0 : ℝ) ≤ perronEps N := by
  have hL : (1 : ℝ) ≤ Real.log (N : ℝ) := logN_ge_one N hN9
  unfold perronEps
  refine div_nonneg (Real.log_nonneg hL) (Real.rpow_nonneg (by linarith) _)

/-- **§2zO(4)** 纸面竖线上的**均匀中心化偏差界**：对任意高度 `t`，
`‖Φ_ext N (2 + perronEps N/2 + it) − residuePhi N (… ‖ ≤ 2·(4N)^(1+perronEps N/2)·(1 + P·(2/π)(1+log(N+1))²)`。
这是攻击缺口 (B1) 的逐点输入。 -/
theorem phiExt_sub_residuePhi_norm_le_paperLine (N : ℕ) (hN9 : (9 : ℕ) ≤ N) (t : ℝ)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖centeredResiduePhiExt N ((2 + perronEps N / 2 : ℝ) + t * I)
        - residuePhi N ((2 + perronEps N / 2 : ℝ) + t * I)‖
      ≤ 2 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2)
          * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
  have hEps := perronEps_nonneg_ofNine N hN9
  have hre := paperLine_re N t
  have hs : (1 : ℝ) ≤ ((2 + perronEps N / 2 : ℝ) + t * I : ℂ).re := by
    rw [hre]; linarith
  have hs0 : ((2 + perronEps N / 2 : ℝ) + t * I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [hre, Complex.zero_re] at this
    linarith
  have h := phiExt_sub_residuePhi_norm_le_P N _ hs hs0 hP
  rw [hre] at h
  rw [show (2 : ℝ) + perronEps N / 2 - 1 = 1 + perronEps N / 2 by ring] at h
  exact h

/-- **§2zO(5)** 纸面竖线上 Φ 的均匀大小界。 -/
theorem phiExt_norm_le_paperLine (N : ℕ) (hN9 : (9 : ℕ) ≤ N) (t : ℝ)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖centeredResiduePhiExt N ((2 + perronEps N / 2 : ℝ) + t * I)‖
      ≤ 3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2)
          * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
  have hEps := perronEps_nonneg_ofNine N hN9
  have hre := paperLine_re N t
  have hs : (1 : ℝ) ≤ ((2 + perronEps N / 2 : ℝ) + t * I : ℂ).re := by
    rw [hre]; linarith
  have hs0 : ((2 + perronEps N / 2 : ℝ) + t * I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [hre, Complex.zero_re] at this
    linarith
  have h := phiExt_norm_le_P N _ hs hs0 hP
  rw [hre] at h
  rw [show (2 : ℝ) + perronEps N / 2 - 1 = 1 + perronEps N / 2 by ring] at h
  exact h

/-- **§2zO(6)** 竖线段积分的一致界（围道移动 / 积分↔和转换都要用的标准工具）：
`‖vertSeg f c T‖ ≤ 2T · sup_{|t|≤T} ‖f (c + it)‖`。 -/
theorem norm_vertSeg_le_twoT_csup {f : ℂ → ℂ} {c T : ℝ} (hT : (0 : ℝ) ≤ T)
    (M : ℝ) (hM : ∀ t ∈ Set.Icc (-T) T, ‖f (c + t * I)‖ ≤ M) :
    ‖vertSeg f c T‖ ≤ (2 : ℝ) * T * M := by
  have h := norm_intervalIntegral_le_of_forall_Icc (fun t => f (c + t * I))
    (by linarith : (-T : ℝ) ≤ T) hM
  have hv : vertSeg f c T = (I : ℂ) • ∫ t : ℝ in (-T)..T, f (c + t * I) := rfl
  rw [hv]
  refine le_trans (norm_smul_le _ _) ?_
  rw [Complex.norm_I, one_mul]
  refine le_trans h ?_
  exact le_of_eq (by ring)

#print axioms phiExt_sub_residuePhi_norm_le
#print axioms phiExt_sub_residuePhi_norm_le_paperLine
#print axioms phiExt_norm_le_paperLine
#print axioms norm_vertSeg_le_twoT_csup


/-! ### §2zP：公理剩余内容**恰好**是缺口 (A)（双向等价），(B)/(C) 随之退化

关键既有事实（`Goldbach/PerronTypeIReduction.lean:8548`）：
`centeredPerronTildePaper_R1_o : ‖centeredPerronTildePaper N - R1 N‖ = o(N/logN N)`
是**定理**，其公理依赖只有 `pnt_effective`（有效素数定理），
**不依赖** `Vmin_31_perron_axiom`（见文件末尾 `#print axioms centeredPerronTildePaper_R1_o`）。
§2yy2 已证 (A) ⟹ 公理陈述；本节证反向缝合，于是

    公理的陈述 ⟺ `typeI_Vmin_eq_paperPerron_o`

即 **`Vmin_31_perron_axiom` 的全部剩余内容就是缺口 (A)**（把真主弧量
`VminComp (majorArcs N) N 3 1` 换成模型 Perron 积分 `tildeD31`），
而 §2zM/§2zN 的 (B) `Φ`-中心化缺口与 (C) 算术小性都是 (A) 的**推论路径**，不增加内容。 -/

/-- **§2zP(1)** 反向缝合：公理的陈述 ⟹ 缺口 (A)。 -/
theorem paperPerron_of_Vmin_31_perron
    (h : Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0)) :
    typeI_Vmin_eq_paperPerron_o := by
  show Tendsto (fun N : ℕ =>
      ‖VminComp (majorArcs N) N 3 1 - centeredPerronTildePaper N‖ / ((N : ℝ) / logN N))
    atTop (nhds 0)
  have hor : Tendsto (fun N : ℕ =>
      ‖R1 N - centeredPerronTildePaper N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
    o_norm_sub_rev centeredPerronTildePaper_R1_o
  have htri : ∀ᶠ N : ℕ in atTop,
      ‖VminComp (majorArcs N) N 3 1 - centeredPerronTildePaper N‖ / ((N : ℝ) / logN N)
        ≤ ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)
          + ‖R1 N - centeredPerronTildePaper N‖ / ((N : ℝ) / logN N) :=
    div_norm_triangle (fun N => VminComp (majorArcs N) N 3 1) R1
      centeredPerronTildePaper hden_eventually
  refine squeeze_zero'
    (by
      filter_upwards [hden_eventually] with N hN
      exact div_nonneg (norm_nonneg _) hN) htri ?_
  simpa using h.add hor

/-- **§2zP(2)** 等价刻画：`Vmin_31_perron_axiom` 的陈述 ⟺ 缺口 (A)。 -/
theorem Vmin_31_perron_iff_paperPerron :
    (Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0)) ↔
      typeI_Vmin_eq_paperPerron_o :=
  ⟨paperPerron_of_Vmin_31_perron, Vmin_31_perron_of_Vmin_eq_paperPerron⟩

/-- **§2zP(3)** 在缺口 (B) 之下，公理的陈述亦与 §2zA 的具名缺口
`typeI_Vmin_eq_d31PerronVert_o` 等价（把 §2zP(2) 与 §2zN(7) 串起来）。 -/
theorem Vmin_31_perron_iff_d31Vert_o_of_phiGap
    (h2 : typeI_paperPerron_eq_d31Vert_o) :
    (Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0)) ↔
      typeI_Vmin_eq_d31PerronVert_o :=
  Iff.trans Vmin_31_perron_iff_paperPerron (paperPerron_iff_d31Vert_of_phiGap h2)


/-! ### §2zQ：缺口 (A) 与 k-域平滑层缺口是**同一个**义务（等价格补全）

§2abe/§2abf（`Goldbach/PerronTypeIReduction.lean:8826`、`:8925`）已把
「公理陈述 ⟺ 平滑层缺口 `smoothLayer_o`」以及两条围道形式
`centeredErrorPaperVert_o` / `centeredErrorPaperVertSingle_o` 的互等等价证明完毕，
其依赖集不含 `Vmin_31_perron_axiom`。结合 §2zP(2) 的
「公理陈述 ⟺ 缺口 (A)」，本节把 **Appendix B 的 Perron 表示缺口 (A)**
并入同一个等价类：

    (A) ⟺ smoothLayer_o ⟺ smoothLayerSum_o
        ⟺ centeredErrorPaperVert_o ⟺ centeredErrorPaperVertSingle_o
        ⟺ 「`Vmin_31_perron_axiom` 的陈述」

即论文 Appendix B 的表示/围道内容**不携带任何额外义务**：唯一待证的解析命题是
`smoothDiffCoeff`（＝ `D31 − tildeD31` 的 k-域系数差）的界，仓库中任何直线上都没有
`D31 − tildeD31` 的逐点估计。 -/

/-- **§2zQ(1)** 缺口 (A) ⟺ 平滑层缺口。 -/
theorem paperPerron_iff_smoothLayer : typeI_Vmin_eq_paperPerron_o ↔ smoothLayer_o :=
  Iff.trans (Iff.symm Vmin_31_perron_iff_paperPerron) Vmin_31_perron_stmt_iff_smoothLayer_o

/-- **§2zQ(2)** 缺口 (A) ⟺ `κ`-加权平滑层和 `smoothLayerSum_o`。 -/
theorem paperPerron_iff_smoothLayerSum : typeI_Vmin_eq_paperPerron_o ↔ smoothLayerSum_o :=
  Iff.trans paperPerron_iff_smoothLayer smoothLayerSum_o_iff_smoothLayer_o.symm

/-- **§2zQ(3)** 缺口 (A) ⟺ 纸面竖线围道缺口 `centeredErrorPaperVert_o`。 -/
theorem paperPerron_iff_errorPaperVert :
    typeI_Vmin_eq_paperPerron_o ↔ centeredErrorPaperVert_o :=
  Iff.trans paperPerron_iff_smoothLayer centeredErrorPaperVert_o_iff_smoothLayer_o.symm

/-- **§2zQ(4)** 缺口 (A) ⟺ 论文的单一积分形式 `centeredErrorPaperVertSingle_o`。 -/
theorem paperPerron_iff_errorPaperVertSingle :
    typeI_Vmin_eq_paperPerron_o ↔ centeredErrorPaperVertSingle_o :=
  Iff.trans paperPerron_iff_errorPaperVert centeredErrorPaperVert_o_iff_errorPaperVertSingle

/-- **§2zQ(5)** 由缺口 (A)（＝公理陈述）单独推出定理 19.6 的形态：
`‖VminComp (majorArcs N) N 3 1‖ = o(N / logN N)`。 -/
theorem Vmin_31_target_of_paperPerron (h : typeI_Vmin_eq_paperPerron_o) :
    Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 3 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_target_of_smooth (paperPerron_iff_smoothLayerSum.mp h)


/-! ### §2zR：把缺口 (A) 的**充分条件**量化成纸面线上 `D31 − tildeD31` 的 sup 界

§2zQ 说明唯一待证的解析内容是 `D31 − tildeD31`（等价地 `smoothDiffCoeff`）。
本节给出它需要的**显式速率**：论文的单一积分义务
`centeredPerronErrorPaperSingle N = (1/(2πi)) · vertSeg ((D31 N − tildeD31 N) · Φ N)
 (2 + perronEps N/2) N^(4+perronEps N)`（`PerronTypeIReduction.lean:8754`）
由 §2zO(6)（竖线段一致界）+ §2zO(5)（纸面线上 `‖Φ‖ ≤ 3(4N)^{1+eps/2}(1+P(2/π)(1+log(N+1)²)`）
直接放大，于是

    `‖D31 N (c + it) − tildeD31 N (c + it)‖ ≤ δ N`（对**一切** `|t| ≤ N^{4+eps}`）且
    `2 · N^{4+eps} · δ N · 3(4N)^{1+eps/2} · (1 + P(2/π)(1+log(N+1))²) = o(N/logN N)`
    ⟹ `centeredErrorPaperVertSingle_o` ⟹ 公理的陈述（§2abd 的
    `Vmin_31_perron_of_errorPaperVert_single`）。

所需幂次：`δ N = o(N^{-(5+3eps/2)} · log^{-2}N · P^{-1})` —— 这比 `o(1)` 强得多，
说明「朴素 sup 界」路线需要 `D31 − tildeD31` 的**多项式级**衰减，
仓库目前对 `D31 − tildeD31` 无任何逐点估计（§2abf 普查）。 -/

/-- **§2zR(1)** 论文单一积分的显式放大（纸面竖线 + `Φ` 的均匀界）。 -/
theorem norm_centeredPerronErrorPaperSingle_le (N : ℕ) (hN9 : (9 : ℕ) ≤ N)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) (δ : ℕ → ℝ)
    (hd : ∀ t : ℝ, ‖D31 N ((2 + perronEps N / 2 : ℝ) + t * I)
        - tildeD31 N ((2 + perronEps N / 2 : ℝ) + t * I)‖ ≤ δ N) :
    ‖centeredPerronErrorPaperSingle N‖
      ≤ 2 * (N : ℝ) ^ (4 + perronEps N)
          * (δ N * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2)
              * (1 + paramP N * (2 / Real.pi)
                  * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) := by
  have hδ0 : (0 : ℝ) ≤ δ N := le_trans (norm_nonneg _) (hd 0)
  have hT0 : (0 : ℝ) ≤ (N : ℝ) ^ (4 + perronEps N) :=
    Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hpint : ∀ t ∈ Set.Icc (-((N : ℝ) ^ (4 + perronEps N))) ((N : ℝ) ^ (4 + perronEps N)),
      ‖(fun s => (D31 N s - tildeD31 N s) * centeredResiduePhiExt N s)
          ((2 + perronEps N / 2 : ℝ) + t * I)‖
        ≤ δ N * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2)
            * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) := by
    intro t _
    refine le_trans (norm_mul_le _ _) ?_
    refine le_trans (mul_le_mul_of_nonneg_right (hd t) (norm_nonneg _)) ?_
    exact mul_le_mul_of_nonneg_left (phiExt_norm_le_paperLine N hN9 t hP) hδ0
  have hseg := norm_vertSeg_le_twoT_csup (f := fun s =>
      (D31 N s - tildeD31 N s) * centeredResiduePhiExt N s)
      (c := (2 + perronEps N / 2 : ℝ)) (T := (N : ℝ) ^ (4 + perronEps N))
      (M := δ N * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2)
        * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)))
      hT0 hpint
  have hnorm := norm_mul_one_div_two_pi_I_le (vertSeg (fun s =>
      (D31 N s - tildeD31 N s) * centeredResiduePhiExt N s)
      (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N)))
  show ‖(1 / (2 * Real.pi * Complex.I : ℂ))
      * vertSeg (fun s => (D31 N s - tildeD31 N s) * centeredResiduePhiExt N s)
        (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N))‖ ≤ _
  exact le_trans hnorm hseg

/-- **§2zR(2)** 量化充分条件 ⟹ 论文的单一积分义务。 -/
theorem errorPaperVertSingle_of_paperLineD31Diff (δ : ℕ → ℝ)
    (hd : ∀ᶠ N : ℕ in atTop, ∀ t : ℝ,
        ‖D31 N ((2 + perronEps N / 2 : ℝ) + t * I)
          - tildeD31 N ((2 + perronEps N / 2 : ℝ) + t * I)‖ ≤ δ N)
    (hrate : Tendsto (fun N : ℕ =>
        (2 * (N : ℝ) ^ (4 + perronEps N)
            * (δ N * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2)
                * (1 + paramP N * (2 / Real.pi)
                    * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)))) / ((N : ℝ) / logN N))
        atTop (nhds 0)) :
    centeredErrorPaperVertSingle_o := by
  refine squeeze_zero'
    (by
      filter_upwards [hden_eventually] with N hN
      exact div_nonneg (norm_nonneg _) hN) ?_ hrate
  filter_upwards [hd, CrossTerm.eventually_two_paramP_sq_le_N,
    eventually_ge_atTop 9, hden_eventually] with N hdt hPN hN9 hden
  refine div_le_div_of_nonneg_right
    (norm_centeredPerronErrorPaperSingle_le N hN9 hPN δ hdt) hden

/-- **§2zR(3)** 因此：纸面线上 `D31 − tildeD31` 的 sup 界 + 该显式速率 ⟹ 公理的陈述。 -/
theorem Vmin_31_perron_of_paperLineD31Diff (δ : ℕ → ℝ)
    (hd : ∀ᶠ N : ℕ in atTop, ∀ t : ℝ,
        ‖D31 N ((2 + perronEps N / 2 : ℝ) + t * I)
          - tildeD31 N ((2 + perronEps N / 2 : ℝ) + t * I)‖ ≤ δ N)
    (hrate : Tendsto (fun N : ℕ =>
        (2 * (N : ℝ) ^ (4 + perronEps N)
            * (δ N * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2)
                * (1 + paramP N * (2 / Real.pi)
                    * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)))) / ((N : ℝ) / logN N))
        atTop (nhds 0)) :
    Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  Vmin_31_perron_of_errorPaperVert_single
    (errorPaperVertSingle_of_paperLineD31Diff δ hd hrate)


/-! ### §2zT：把 §2zR 的门槛实例化成一条**具名可核对**的假设

`smoothDiffCoeff` / `D31 − tildeD31` 在仓库里没有任何界（§2abf）。本节把 §2zR(3) 的
抽象速率条件写成一个**具体的幂次假设**，使得未来的工作只需要面对一条陈述：
纸面竖线上 `‖D31 N s − tildeD31 N s‖ ≤ N^(-6)`。 -/

/-- **§2zT(1)** 纸面竖线上的 `N^(-6)` sup 假设（具体、可直接引用）。 -/
noncomputable def paperLineD31DiffPow6 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ t : ℝ,
      ‖D31 N ((2 + perronEps N / 2 : ℝ) + t * I)
        - tildeD31 N ((2 + perronEps N / 2 : ℝ) + t * I)‖ ≤ (N : ℝ) ^ (-6 : ℝ)

/-- **§2zT(2)** 具名幂次假设 + 该幂次产生的速率 ⟹ 公理的陈述。 -/
theorem Vmin_31_perron_of_pow6 (h : paperLineD31DiffPow6)
    (hrate : Tendsto (fun N : ℕ =>
        (2 * (N : ℝ) ^ (4 + perronEps N)
            * ((N : ℝ) ^ (-6 : ℝ) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2)
                * (1 + paramP N * (2 / Real.pi)
                    * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)))) / ((N : ℝ) / logN N))
        atTop (nhds 0)) :
    Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  Vmin_31_perron_of_paperLineD31Diff (fun N => (N : ℝ) ^ (-6 : ℝ)) h hrate

/-- **§2zT(3)** 同一个具名假设直接推出**缺口 (A)**（不必经过公理名字）：
`paperLineD31DiffPow6` + 速率 ⟹ `typeI_Vmin_eq_paperPerron_o`。 -/
theorem pow6_suffices (h : paperLineD31DiffPow6)
    (hrate : Tendsto (fun N : ℕ =>
        (2 * (N : ℝ) ^ (4 + perronEps N)
            * ((N : ℝ) ^ (-6 : ℝ) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2)
                * (1 + paramP N * (2 / Real.pi)
                    * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)))) / ((N : ℝ) / logN N))
        atTop (nhds 0)) :
    typeI_Vmin_eq_paperPerron_o :=
  paperPerron_of_Vmin_31_perron (Vmin_31_perron_of_pow6 h hrate)


/-! ### §2zU：把 §2zT 的线估计改写回**系数语言**（`D31Coeff` 的加权 ℓ¹ + `tildeD31` 的显式值）

§2zT 把义务写成竖线上的 `‖D31 N s − tildeD31 N s‖ ≤ N^(-6)`。本节说明这个线量本身可以
被**完全有限地**放大：`D31 N s = Σ_{p ∈ D31Idx N} D31Coeff N p · perronNum (1/(m+n)) s`
（`D31_eq_perron_series`），而在 `re s ≥ 2` 上
`‖perronNum (1/M) s‖ = exp(re s · log(1/M)) ≤ 1/M²`（`M ≥ 1`），于是

    `‖D31 N s − tildeD31 N s‖ ≤ (Σ_p ‖D31Coeff N p‖ / (m+n)²) + ‖tildeD31 N s‖`

右侧第一项是仓库自己的 ℓ¹ 词汇（`convDiagL1_o` / `diagConvL1_o` 一族），
第二项 `tildeD31` 是**显式亚纯函数**（`Chapter18_PoleCancellation.lean:68`：有限个
有理极点 + 有限 `zetaZeros` 求和），可以逐点算。这样 §2zT 的具名假设就等价地变成
「系数加权 ℓ¹ + 显式模型值」的有限不等式。 -/

/-- **§2zU(1)** `perronNum` 在 `re s ≥ 2`、底数 `1/M`（`M ≥ 1`）上的衰减。 -/
theorem norm_perronNum_inv_le (M : ℕ) (hM : (1 : ℕ) ≤ M) {s : ℂ} (hs : (2 : ℝ) ≤ s.re) :
    ‖perronNum (1 / ((M : ℕ) : ℝ)) s‖ ≤ 1 / ((M : ℝ) ^ 2) := by
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : (0 : ℕ) < M)
  have hx0 : (0 : ℝ) < (1 : ℝ) / (M : ℝ) := by positivity
  have hx1 : (1 : ℝ) / (M : ℝ) ≤ (1 : ℝ) := (div_le_one hM0).mpr (by exact_mod_cast hM)
  have h1 : ‖perronNum (1 / ((M : ℕ) : ℝ)) s‖ = ((1 : ℝ) / (M : ℝ)) ^ s.re :=
    norm_perronNum_eq_rpow _ hx0 s
  have h2 : ((1 : ℝ) / (M : ℝ)) ^ s.re ≤ ((1 : ℝ) / (M : ℝ)) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hs
  have h3 : ((1 : ℝ) / (M : ℝ)) ^ (2 : ℝ) = 1 / (M : ℝ) ^ 2 := by
    rw [Real.rpow_two]
    field_simp
  rw [h1, ← h3]
  exact h2

/-- **§2zU(2)** `D31` 的加权 ℓ¹ 上界（`re s ≥ 2`）。 -/
theorem norm_D31_le_sum_coeff_div_sq (N : ℕ) {s : ℂ} (hs : (2 : ℝ) ≤ s.re) :
    ‖D31 N s‖ ≤ ∑ p ∈ D31Idx N,
      ‖D31Coeff N p‖ * (1 / ((p.1 + p.2 : ℕ) : ℝ) ^ 2) := by
  classical
  rw [D31_eq_perron_series]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun p hp => ?_))
  have hM : (1 : ℕ) ≤ p.1 + p.2 := by
    have hbox : p ∈ (Finset.Icc 1 N).product (Finset.Icc 1 N) := by simpa [D31Idx] using hp
    obtain ⟨h1, _⟩ := Finset.mem_product.mp hbox
    obtain ⟨hl, _⟩ := Finset.mem_Icc.mp h1
    omega
  refine le_trans (norm_mul_le _ _) ?_
  exact mul_le_mul_of_nonneg_left (norm_perronNum_inv_le _ hM hs) (norm_nonneg _)

/-- **§2zU(3)** 线估计 ⟸ 系数加权 ℓ¹ + 显式模型值（纯三角不等式，无条件）。 -/
theorem norm_D31_sub_tildeD31_le (N : ℕ) {s : ℂ} (hs : (2 : ℝ) ≤ s.re) :
    ‖D31 N s - tildeD31 N s‖
      ≤ (∑ p ∈ D31Idx N, ‖D31Coeff N p‖ * (1 / ((p.1 + p.2 : ℕ) : ℝ) ^ 2))
        + ‖tildeD31 N s‖ := by
  refine le_trans (norm_sub_le _ _) ?_
  exact add_le_add (norm_D31_le_sum_coeff_div_sq N hs) (le_refl _)

/-- **§2zU(4)** §2zT 的具名假设由**系数侧**的有限不等式推出。 -/
theorem pow6_of_coeffBound
    (hcoeff : ∀ᶠ N : ℕ in atTop, ∀ t : ℝ,
        (∑ p ∈ D31Idx N, ‖D31Coeff N p‖ * (1 / ((p.1 + p.2 : ℕ) : ℝ) ^ 2))
          + ‖tildeD31 N ((2 + perronEps N / 2 : ℝ) + t * I)‖ ≤ (N : ℝ) ^ (-6 : ℝ)) :
    paperLineD31DiffPow6 := by
  unfold paperLineD31DiffPow6
  filter_upwards [hcoeff, eventually_ge_atTop 9] with N hN hN9 t
  refine le_trans (norm_D31_sub_tildeD31_le N ?_) (hN t)
  rw [paperLine_re]
  linarith [perronEps_nonneg_ofNine N hN9]

/-! ### §2zV：§2zR/§2zT 的**速率前提**在 `δ N = N^(-6)` 下无条件成立

§2zT 的具名假设 `paperLineD31DiffPow6` 当时还配了一个「该幂次产生的速率」前提。本节证明
这个前提**不需要任何解析新输入**：只用到 `perronEps N → 0`（`PerronD31.lean:7404`）、
`2 · paramP N ^ 2 ≤ N`（`CrossTerm.eventually_two_paramP_sq_le_N`）、`logN N ≥ 1`
（`logN_ge_one`）与 Mathlib 的 `isLittleO_log_rpow_rpow_atTop`（多项式对数 ≪ 任意正幂）。
逐点放大（`N ≥ 9`，记 `ε := perronEps N ≤ 1/3`、`L := Real.log N ≥ 1`、
`B := 1 + paramP N · (2/π)(1+log(N+1))²`）：

* `N^(4+ε) ≤ N^(13/3)`、`(4N)^(1+ε/2) ≤ (4N)^(7/6) ≤ 16·N^(7/6)`，故分子
  `≤ 96 · N^(-1/2) · B`（指数和 `13/3 − 6 + 7/6 = −1/2`）；
* `paramP N ≤ N`（由 `2P² ≤ N`、`P ≥ 0`）与 `log(N+1) ≤ 2L` 给出 `B ≤ 1 + 9NL² ≤ 18NL²`；
* 除以 `N/L` 即乘 `L/N`：`≤ 96·N^(-3/2)·18N·L³ = 1728·N^(-1/2)L³ → 0`。

于是「消除 `Vmin_31_perron_axiom`」只剩下**一条**具名假设（纸面线上的 `D31 − tildeD31`）。 -/

private lemma tendsto_log_pow_div_rpow (n : ℕ) (s : ℝ) (hs : (0 : ℝ) < s) :
    Tendsto (fun x : ℝ => (Real.log x) ^ n / x ^ s) atTop (𝓝 0) := by
  refine Tendsto.congr' ?_ ((isLittleO_log_rpow_rpow_atTop (n : ℝ) hs).tendsto_div_nhds_zero)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [Real.rpow_natCast (Real.log x) n]

private lemma rpow_mul_aux (x : ℝ) (hx : 0 < x) (a : ℝ) : x ^ a * x = x ^ (a + 1) := by
  rw [Real.rpow_add hx, Real.rpow_one]

private lemma rpow_div_aux (x : ℝ) (hx : 0 < x) (a : ℝ) : x ^ a / x = x ^ (a - 1) := by
  have h : x ^ a * x⁻¹ = x ^ (a - 1) := by
    rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg_one]
  rw [div_eq_mul_inv, h]

private lemma rpow_half_inv (x : ℝ) (hx : 0 < x) :
    x ^ (-1 / 2 : ℝ) = (x ^ ((1 : ℝ) / 2))⁻¹ := by
  rw [show ((-1 / 2 : ℝ) = -((1 : ℝ) / 2)) from by norm_num,
    Real.rpow_neg (le_of_lt hx) ((1 : ℝ) / 2)]

private lemma mul3_le {a b c d e f : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (he : 0 ≤ e) : a * c * e ≤ b * d * f := by
  have hb : 0 ≤ b := le_trans ha hab
  have hd : 0 ≤ d := le_trans hc hcd
  have h2 : b * c ≤ b * d := mul_le_mul_of_nonneg_left hcd hb
  calc a * c * e = a * (c * e) := mul_assoc _ _ _
    _ ≤ b * (c * e) := mul_le_mul_of_nonneg_right hab (mul_nonneg hc he)
    _ = (b * c) * e := (mul_assoc _ _ _).symm
    _ ≤ (b * d) * e := mul_le_mul_of_nonneg_right h2 he
    _ ≤ b * d * f := mul_le_mul_of_nonneg_left hef (mul_nonneg hb hd)

/-- **§2zV(1)** `δ N = N^(-6)` 时 §2zR(2)/§2zT 的速率前提成立（无条件、不依赖公理）。 -/
theorem pow6_rate_tendsto :
    Tendsto (fun N : ℕ => 2 * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-6 : ℝ) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hten :
      Tendsto (fun N : ℕ => (1728 : ℝ) * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (1 / 2 : ℝ)))
        atTop (𝓝 0) := by
    have hcz : Tendsto (fun _ : ℕ => (1728 : ℝ)) atTop (𝓝 1728) := tendsto_const_nhds
    have := Tendsto.mul hcz
      ((tendsto_log_pow_div_rpow 3 (1 / 2 : ℝ)
        (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)).comp tendsto_natCast_atTop_atTop)
    simpa using this
  have hmain : ∀ᶠ N : ℕ in atTop, 2 * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-6 : ℝ) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) / ((N : ℝ) / logN N) ≤ (1728 : ℝ) * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (1 / 2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 9,
        perronEps_tendsto_zero.eventually
          (Iio_mem_nhds (by norm_num : (0 : ℝ) < (1 : ℝ) / 3)),
        CrossTerm.eventually_two_paramP_sq_le_N] with N hN9 he hP2
    have hN0 : (0 : ℝ) < (N : ℝ) := by
      have : (0 : ℕ) < N := by omega
      exact_mod_cast this
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : (1 : ℕ) ≤ N := by omega
      exact_mod_cast this
    have h40 : (0 : ℝ) ≤ (4 : ℝ) * (N : ℝ) := by positivity
    have hL : (1 : ℝ) ≤ Real.log (N : ℝ) := logN_ge_one N hN9
    have hL0 : (0 : ℝ) < Real.log (N : ℝ) := by linarith
    have hP0 : (0 : ℝ) ≤ paramP N := (paramP_pos N).le
    have hP1 : paramP N * paramP N ≤ (N : ℝ) := by linarith
    have hPN : paramP N ≤ (N : ℝ) := by
      by_cases h : paramP N ≤ (1 : ℝ)
      · linarith
      · exact le_trans (le_mul_of_one_le_right hP0 (by linarith)) hP1
    have hpi : (2 : ℝ) / Real.pi ≤ (1 : ℝ) :=
      (div_le_one Real.pi_pos).mpr (by linarith [Real.two_le_pi])
    have hLp : (0 : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ N + 1))
    have hs0 : (0 : ℝ) ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by linarith [hLp]
    have hE0 : (0 : ℝ) ≤ (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
      refine add_nonneg zero_le_one
        (mul_nonneg (mul_nonneg hP0 (div_nonneg zero_le_two Real.pi_pos.le)) (pow_nonneg hs0 2))
    have hG0 : (0 : ℝ) ≤ (N : ℝ) ^ (-6 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hF0 : (0 : ℝ) ≤ (4 * (N : ℝ)) ^ (1 + perronEps N / 2) := Real.rpow_nonneg h40 _
    have hH0 : (0 : ℝ) ≤ (N : ℝ) ^ (7 / 6 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hL20 : (0 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := pow_nonneg (le_of_lt hL0) 2
    have hlogN1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ (2 : ℝ) * Real.log (N : ℝ) := by
      rw [show ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 by simp]
      refine le_trans (Real.log_le_log (by nlinarith)
        (by nlinarith : (N : ℝ) + 1 ≤ (2 : ℝ) * (N : ℝ))) ?_
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (N : ℝ) ≠ 0)]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ))]
    have hsq : (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ (9 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      have h1 : (1 : ℝ) + Real.log ((N + 1 : ℕ) : ℝ) ≤ (3 : ℝ) * Real.log (N : ℝ) := by linarith
      have h30 : (0 : ℝ) ≤ (3 : ℝ) * Real.log (N : ℝ) :=
        mul_nonneg (by norm_num) (le_of_lt hL0)
      calc (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
          = (1 + Real.log ((N + 1 : ℕ) : ℝ)) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by rw [pow_two]
        _ ≤ (3 * Real.log (N : ℝ)) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 hs0
        _ ≤ (3 * Real.log (N : ℝ)) * (3 * Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 h30
        _ = (9 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
    have hB : (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) ≤ (18 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      have h9 : (1 : ℝ) ≤ (9 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by nlinarith
      have hX : paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hpi hP0).trans_eq (mul_one _)) (pow_nonneg hs0 2)
      have hY : paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ paramP N * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hP0
      have hY2 : paramP N * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2) ≤ (N : ℝ) * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hPN (mul_nonneg (by norm_num) hL20)
      have hZ : (N : ℝ) * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2) = (9 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
      calc (1 : ℝ) + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 :=
          add_le_add (le_refl (1 : ℝ)) hX
        _ ≤ 1 + (paramP N * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2)) := add_le_add (le_refl (1 : ℝ)) hY
        _ ≤ 1 + ((N : ℝ) * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2)) := add_le_add (le_refl (1 : ℝ)) hY2
        _ = 1 + (9 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by rw [hZ]
        _ ≤ (9 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 + (9 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 :=
            add_le_add h9 (le_refl ((9 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2))
        _ = (18 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
    have hA : (2 : ℝ) * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-6 : ℝ) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) ≤ (96 : ℝ) * (N : ℝ) ^ (-1 / 2 : ℝ) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
      have h1 : (N : ℝ) ^ (4 + perronEps N) ≤ (N : ℝ) ^ (13 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have h4N : (1 : ℝ) ≤ (4 : ℝ) * (N : ℝ) := by nlinarith
      have h2 : (4 * (N : ℝ)) ^ (1 + perronEps N / 2) ≤ (4 * (N : ℝ)) ^ (7 / 6 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h4N (by linarith)
      have h3 : (4 * (N : ℝ)) ^ (7 / 6 : ℝ) ≤ (16 : ℝ) * (N : ℝ) ^ (7 / 6 : ℝ) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ (4 : ℝ)) (Nat.cast_nonneg N)]
        refine mul_le_mul_of_nonneg_right ?_ hH0
        calc (4 : ℝ) ^ (7 / 6 : ℝ) ≤ (4 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ (4 : ℝ))
              (by norm_num : (7 / 6 : ℝ) ≤ (2 : ℝ))
          _ = (16 : ℝ) := by rw [Real.rpow_two]; norm_num
      have hAp0 : (0 : ℝ) ≤ (N : ℝ) ^ (13 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
      have hmer : (N : ℝ) ^ (13 / 3 : ℝ) * (N : ℝ) ^ (-6 : ℝ) * (N : ℝ) ^ (7 / 6 : ℝ) = (N : ℝ) ^ (-1 / 2 : ℝ) := by
        rw [← Real.rpow_add hN0 ((13 : ℝ) / 3) (-6),
          ← Real.rpow_add hN0 (((13 : ℝ) / 3) + (-6 : ℝ)) ((7 : ℝ) / 6)]
        congr 1
        norm_num
      have h23 : (4 * (N : ℝ)) ^ (1 + perronEps N / 2) ≤ (16 : ℝ) * (N : ℝ) ^ (7 / 6 : ℝ) :=
        le_trans h2 h3
      have hFE : (3 : ℝ) * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
          ≤ (3 : ℝ) * ((16 : ℝ) * (N : ℝ) ^ (7 / 6 : ℝ)) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h23
          (by norm_num : (0 : ℝ) ≤ (3 : ℝ))) hE0
      have hhe : (0 : ℝ) ≤ (3 : ℝ) * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) :=
        mul_nonneg (mul_nonneg (by norm_num) hF0) hE0
      calc (2 : ℝ) * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-6 : ℝ) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)))
          = (2 * (N : ℝ) ^ (4 + perronEps N)) * (N : ℝ) ^ (-6 : ℝ) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) := by ring
        _ ≤ (2 * (N : ℝ) ^ (13 / 3 : ℝ)) * (N : ℝ) ^ (-6 : ℝ) * (3 * ((16 : ℝ) * (N : ℝ) ^ (7 / 6 : ℝ)) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) :=
            mul3_le (mul_le_mul_of_nonneg_left h1 zero_le_two) (le_refl _) hFE
              (mul_nonneg zero_le_two (Real.rpow_nonneg (Nat.cast_nonneg N) _)) hG0 hhe
        _ = (96 : ℝ) * ((N : ℝ) ^ (13 / 3 : ℝ) * (N : ℝ) ^ (-6 : ℝ) * (N : ℝ) ^ (7 / 6 : ℝ)) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by ring
        _ = (96 : ℝ) * (N : ℝ) ^ (-1 / 2 : ℝ) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by rw [hmer]
    have hdv : (N : ℝ) ^ (-1 / 2 : ℝ) / (N : ℝ) = (N : ℝ) ^ (-3 / 2 : ℝ) := by
      rw [rpow_div_aux (N : ℝ) hN0 (-1 / 2 : ℝ)]
      congr 1
      norm_num
    have hp1 : (N : ℝ) ^ (-3 / 2 : ℝ) * (N : ℝ) = (N : ℝ) ^ (-1 / 2 : ℝ) := by
      rw [rpow_mul_aux (N : ℝ) hN0 (-3 / 2 : ℝ)]
      congr 1
      norm_num
    have hp2 : (Real.log (N : ℝ)) ^ 2 * Real.log (N : ℝ) = (Real.log (N : ℝ)) ^ 3 :=
      (pow_succ (Real.log (N : ℝ)) 2).symm
    have hnp : (0 : ℝ) ≤ (96 : ℝ) * (N : ℝ) ^ (-3 / 2 : ℝ) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    have hle : ((N : ℝ) / logN N) = ((N : ℝ) / Real.log (N : ℝ)) := by simp [logN]
    calc 2 * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-6 : ℝ) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) / ((N : ℝ) / logN N)
        = 2 * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-6 : ℝ) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) / ((N : ℝ) / Real.log (N : ℝ)) := by rw [hle]
      _ = 2 * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-6 : ℝ) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) * Real.log (N : ℝ) / (N : ℝ) := by rw [div_div_eq_mul_div]
      _ ≤ (96 : ℝ) * (N : ℝ) ^ (-1 / 2 : ℝ) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) * Real.log (N : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hA (le_of_lt hL0)) (Nat.cast_nonneg N)
      _ = (96 : ℝ) * ((N : ℝ) ^ (-1 / 2 : ℝ) / (N : ℝ)) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) * Real.log (N : ℝ) := by ring
      _ = (96 : ℝ) * (N : ℝ) ^ (-3 / 2 : ℝ) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) * Real.log (N : ℝ) := by rw [hdv]
      _ ≤ (96 : ℝ) * (N : ℝ) ^ (-3 / 2 : ℝ) * ((18 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hnp) (le_of_lt hL0)
      _ = (96 : ℝ) * (18 : ℝ) * ((N : ℝ) ^ (-3 / 2 : ℝ) * (N : ℝ)) * ((Real.log (N : ℝ)) ^ 2 * Real.log (N : ℝ)) := by ring
      _ = (1728 : ℝ) * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (1 / 2 : ℝ)) := by
        rw [hp1, hp2]
        have hpc : (96 : ℝ) * (18 : ℝ) * (N : ℝ) ^ (-1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 3
            = (1728 : ℝ) * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [rpow_half_inv (N : ℝ) hN0, div_eq_mul_inv]
          ring
        exact hpc
  have hnonneg : ∀ᶠ N : ℕ in atTop, (0 : ℝ) ≤ 2 * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-6 : ℝ) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) / ((N : ℝ) / logN N) := by
    filter_upwards [eventually_ge_atTop 9] with N hN9
    have hP0 : (0 : ℝ) ≤ paramP N := (paramP_pos N).le
    have hL : (1 : ℝ) ≤ Real.log (N : ℝ) := logN_ge_one N hN9
    have hN0 : (0 : ℝ) < (N : ℝ) := by
      have : (0 : ℕ) < N := by omega
      exact_mod_cast this
    have hLp : (0 : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ N + 1))
    have hs0 : (0 : ℝ) ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by linarith [hLp]
    have h40 : (0 : ℝ) ≤ (4 : ℝ) * (N : ℝ) := by positivity
    have h1 : (0 : ℝ) ≤ (2 : ℝ) * (N : ℝ) ^ (4 + perronEps N) :=
      mul_nonneg zero_le_two (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    have h2 : (0 : ℝ) ≤ (N : ℝ) ^ (-6 : ℝ) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)
        (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg h40 _))
          (add_nonneg zero_le_one
            (mul_nonneg (mul_nonneg hP0 (div_nonneg zero_le_two Real.pi_pos.le))
              (pow_nonneg hs0 2))))
    refine div_nonneg (mul_nonneg h1 h2)
      (div_nonneg (Nat.cast_nonneg N)
        (le_of_lt (show (0 : ℝ) < logN N from
          lt_of_lt_of_le zero_lt_one (by simpa [logN] using hL))))
  refine squeeze_zero' hnonneg hmain hten

/-- **§2zV(2)** 只剩**一条**具名假设：纸面竖线上的 `N^(-6)` sup 界 ⟹ 公理的陈述。 -/
theorem Vmin_31_perron_of_pow6_only (h : paperLineD31DiffPow6) :
    Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  Vmin_31_perron_of_pow6 h pow6_rate_tendsto

/-- **§2zV(3)** 同一条具名假设 ⟹ 缺口 (A) `typeI_Vmin_eq_paperPerron_o`。 -/
theorem pow6_suffices_only (h : paperLineD31DiffPow6) : typeI_Vmin_eq_paperPerron_o :=
  paperPerron_of_Vmin_31_perron (Vmin_31_perron_of_pow6_only h)

/-- **§2zV(4)** §2zU 的**系数侧**有限不等式（同样只剩一条假设）⟹ 公理的陈述。 -/
theorem Vmin_31_perron_of_coeffBound
    (hcoeff : ∀ᶠ N : ℕ in atTop, ∀ t : ℝ,
        (∑ p ∈ D31Idx N, ‖D31Coeff N p‖ * (1 / ((p.1 + p.2 : ℕ) : ℝ) ^ 2))
          + ‖tildeD31 N ((2 + perronEps N / 2 : ℝ) + t * I)‖ ≤ (N : ℝ) ^ (-6 : ℝ)) :
    Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  Vmin_31_perron_of_pow6_only (pow6_of_coeffBound hcoeff)

/-! ### §2zW：把只剩的那条具名假设再放宽——任意 `A > 11/2` 的幂节约即可

§2zV 说明 `δ N = N^(-6)` 时速率前提无条件成立。本节把它做成**带参数的版本**：任何
`δ N = N^(-A)`（`A > 11/2 = 5.5`）都满足速率前提。这既是 §2zV 的推广（`A = 6` 是特例），
也把「需要多强的纸面线 sup 界」这条门槛从 `N^(-6)` **降低到 `N^(-5.5-η)`**。

指数账目（同 §2zV）：`N^(4+ε)·N^(-A)·(4N)^(1+ε/2) ≤ 48·N^(11/2-A)`（用 `ε ≤ 1/3`），
再除以 `N/logN N` 并代入 `B_N ≤ 18N(logN N)²` 得 `≤ 1728·(logN N)³/N^(A-11/2)`；
`A > 11/2` 正是让右端趋零的条件。 -/

private lemma rpow_neg_div (x : ℝ) (hx : 0 < x) (y : ℝ) : x ^ (-y) = (x ^ y)⁻¹ :=
  Real.rpow_neg (le_of_lt hx) y

theorem pow_rate_tendsto {A : ℝ} (hrate : (11 / 2 : ℝ) < A) :
    Tendsto (fun N : ℕ => 2 * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-A) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hten :
      Tendsto (fun N : ℕ => (1728 : ℝ) * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (A - (11 : ℝ) / 2)))
        atTop (𝓝 0) := by
    have hcz : Tendsto (fun _ : ℕ => (1728 : ℝ)) atTop (𝓝 1728) := tendsto_const_nhds
    have := Tendsto.mul hcz
      ((tendsto_log_pow_div_rpow 3 (A - (11 : ℝ) / 2)
        (by linarith : (0 : ℝ) < A - (11 : ℝ) / 2)).comp tendsto_natCast_atTop_atTop)
    simpa using this
  have hmain : ∀ᶠ N : ℕ in atTop, 2 * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-A) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) / ((N : ℝ) / logN N) ≤ (1728 : ℝ) * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (A - (11 : ℝ) / 2)) := by
    filter_upwards [eventually_ge_atTop 9,
        perronEps_tendsto_zero.eventually
          (Iio_mem_nhds (by norm_num : (0 : ℝ) < (1 : ℝ) / 3)),
        CrossTerm.eventually_two_paramP_sq_le_N] with N hN9 he hP2
    have hN0 : (0 : ℝ) < (N : ℝ) := by
      have : (0 : ℕ) < N := by omega
      exact_mod_cast this
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : (1 : ℕ) ≤ N := by omega
      exact_mod_cast this
    have h40 : (0 : ℝ) ≤ (4 : ℝ) * (N : ℝ) := by positivity
    have hL : (1 : ℝ) ≤ Real.log (N : ℝ) := logN_ge_one N hN9
    have hL0 : (0 : ℝ) < Real.log (N : ℝ) := by linarith
    have hP0 : (0 : ℝ) ≤ paramP N := (paramP_pos N).le
    have hP1 : paramP N * paramP N ≤ (N : ℝ) := by linarith
    have hPN : paramP N ≤ (N : ℝ) := by
      by_cases h : paramP N ≤ (1 : ℝ)
      · linarith
      · exact le_trans (le_mul_of_one_le_right hP0 (by linarith)) hP1
    have hpi : (2 : ℝ) / Real.pi ≤ (1 : ℝ) :=
      (div_le_one Real.pi_pos).mpr (by linarith [Real.two_le_pi])
    have hLp : (0 : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ N + 1))
    have hs0 : (0 : ℝ) ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by linarith [hLp]
    have hE0 : (0 : ℝ) ≤ (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
      refine add_nonneg zero_le_one
        (mul_nonneg (mul_nonneg hP0 (div_nonneg zero_le_two Real.pi_pos.le)) (pow_nonneg hs0 2))
    have hG0 : (0 : ℝ) ≤ (N : ℝ) ^ (-A) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hF0 : (0 : ℝ) ≤ (4 * (N : ℝ)) ^ (1 + perronEps N / 2) := Real.rpow_nonneg h40 _
    have hH0 : (0 : ℝ) ≤ (N : ℝ) ^ (7 / 6 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hL20 : (0 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := pow_nonneg (le_of_lt hL0) 2
    have hlogN1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ (2 : ℝ) * Real.log (N : ℝ) := by
      rw [show ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 by simp]
      refine le_trans (Real.log_le_log (by nlinarith)
        (by nlinarith : (N : ℝ) + 1 ≤ (2 : ℝ) * (N : ℝ))) ?_
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (N : ℝ) ≠ 0)]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ))]
    have hsq : (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ (9 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      have h1 : (1 : ℝ) + Real.log ((N + 1 : ℕ) : ℝ) ≤ (3 : ℝ) * Real.log (N : ℝ) := by linarith
      have h30 : (0 : ℝ) ≤ (3 : ℝ) * Real.log (N : ℝ) :=
        mul_nonneg (by norm_num) (le_of_lt hL0)
      calc (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
          = (1 + Real.log ((N + 1 : ℕ) : ℝ)) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by rw [pow_two]
        _ ≤ (3 * Real.log (N : ℝ)) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 hs0
        _ ≤ (3 * Real.log (N : ℝ)) * (3 * Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 h30
        _ = (9 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
    have hB : (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) ≤ (18 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      have h9 : (1 : ℝ) ≤ (9 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by nlinarith
      have hX : paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hpi hP0).trans_eq (mul_one _)) (pow_nonneg hs0 2)
      have hY : paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ paramP N * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hP0
      have hY2 : paramP N * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2) ≤ (N : ℝ) * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hPN (mul_nonneg (by norm_num) hL20)
      have hZ : (N : ℝ) * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2) = (9 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
      calc (1 : ℝ) + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 :=
          add_le_add (le_refl (1 : ℝ)) hX
        _ ≤ 1 + (paramP N * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2)) := add_le_add (le_refl (1 : ℝ)) hY
        _ ≤ 1 + ((N : ℝ) * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2)) := add_le_add (le_refl (1 : ℝ)) hY2
        _ = 1 + (9 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by rw [hZ]
        _ ≤ (9 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 + (9 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 :=
            add_le_add h9 (le_refl ((9 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2))
        _ = (18 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
    have hA : (2 : ℝ) * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-A) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) ≤ (96 : ℝ) * (N : ℝ) ^ ((11 : ℝ) / 2 - A) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
      have h1 : (N : ℝ) ^ (4 + perronEps N) ≤ (N : ℝ) ^ (13 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have h4N : (1 : ℝ) ≤ (4 : ℝ) * (N : ℝ) := by nlinarith
      have h2 : (4 * (N : ℝ)) ^ (1 + perronEps N / 2) ≤ (4 * (N : ℝ)) ^ (7 / 6 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h4N (by linarith)
      have h3 : (4 * (N : ℝ)) ^ (7 / 6 : ℝ) ≤ (16 : ℝ) * (N : ℝ) ^ (7 / 6 : ℝ) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ (4 : ℝ)) (Nat.cast_nonneg N)]
        refine mul_le_mul_of_nonneg_right ?_ hH0
        calc (4 : ℝ) ^ (7 / 6 : ℝ) ≤ (4 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ (4 : ℝ))
              (by norm_num : (7 / 6 : ℝ) ≤ (2 : ℝ))
          _ = (16 : ℝ) := by rw [Real.rpow_two]; norm_num
      have hAp0 : (0 : ℝ) ≤ (N : ℝ) ^ (13 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
      have hmer : (N : ℝ) ^ (13 / 3 : ℝ) * (N : ℝ) ^ (-A) * (N : ℝ) ^ (7 / 6 : ℝ) = (N : ℝ) ^ ((11 : ℝ) / 2 - A) := by
        rw [← Real.rpow_add hN0 ((13 : ℝ) / 3) (-A),
          ← Real.rpow_add hN0 (((13 : ℝ) / 3) + (-A : ℝ)) ((7 : ℝ) / 6)]
        congr 1
        ring
      have h23 : (4 * (N : ℝ)) ^ (1 + perronEps N / 2) ≤ (16 : ℝ) * (N : ℝ) ^ (7 / 6 : ℝ) :=
        le_trans h2 h3
      have hFE : (3 : ℝ) * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
          ≤ (3 : ℝ) * ((16 : ℝ) * (N : ℝ) ^ (7 / 6 : ℝ)) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h23
          (by norm_num : (0 : ℝ) ≤ (3 : ℝ))) hE0
      have hhe : (0 : ℝ) ≤ (3 : ℝ) * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) :=
        mul_nonneg (mul_nonneg (by norm_num) hF0) hE0
      calc (2 : ℝ) * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-A) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)))
          = (2 * (N : ℝ) ^ (4 + perronEps N)) * (N : ℝ) ^ (-A) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) := by ring
        _ ≤ (2 * (N : ℝ) ^ (13 / 3 : ℝ)) * (N : ℝ) ^ (-A) * (3 * ((16 : ℝ) * (N : ℝ) ^ (7 / 6 : ℝ)) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) :=
            mul3_le (mul_le_mul_of_nonneg_left h1 zero_le_two) (le_refl _) hFE
              (mul_nonneg zero_le_two (Real.rpow_nonneg (Nat.cast_nonneg N) _)) hG0 hhe
        _ = (96 : ℝ) * ((N : ℝ) ^ (13 / 3 : ℝ) * (N : ℝ) ^ (-A) * (N : ℝ) ^ (7 / 6 : ℝ)) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by ring
        _ = (96 : ℝ) * (N : ℝ) ^ ((11 : ℝ) / 2 - A) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by rw [hmer]
    have hdv : (N : ℝ) ^ ((11 : ℝ) / 2 - A) / (N : ℝ) = (N : ℝ) ^ ((9 : ℝ) / 2 - A) := by
      rw [rpow_div_aux (N : ℝ) hN0 ((11 : ℝ) / 2 - A)]
      congr 1
      ring
    have hp1 : (N : ℝ) ^ ((9 : ℝ) / 2 - A) * (N : ℝ) = (N : ℝ) ^ ((11 : ℝ) / 2 - A) := by
      rw [rpow_mul_aux (N : ℝ) hN0 ((9 : ℝ) / 2 - A)]
      congr 1
      ring
    have hp2 : (Real.log (N : ℝ)) ^ 2 * Real.log (N : ℝ) = (Real.log (N : ℝ)) ^ 3 :=
      (pow_succ (Real.log (N : ℝ)) 2).symm
    have hnp : (0 : ℝ) ≤ (96 : ℝ) * (N : ℝ) ^ ((9 : ℝ) / 2 - A) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    have hle : ((N : ℝ) / logN N) = ((N : ℝ) / Real.log (N : ℝ)) := by simp [logN]
    calc 2 * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-A) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) / ((N : ℝ) / logN N)
        = 2 * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-A) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) / ((N : ℝ) / Real.log (N : ℝ)) := by rw [hle]
      _ = 2 * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-A) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) * Real.log (N : ℝ) / (N : ℝ) := by rw [div_div_eq_mul_div]
      _ ≤ (96 : ℝ) * (N : ℝ) ^ ((11 : ℝ) / 2 - A) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) * Real.log (N : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hA (le_of_lt hL0)) (Nat.cast_nonneg N)
      _ = (96 : ℝ) * ((N : ℝ) ^ ((11 : ℝ) / 2 - A) / (N : ℝ)) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) * Real.log (N : ℝ) := by ring
      _ = (96 : ℝ) * (N : ℝ) ^ ((9 : ℝ) / 2 - A) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) * Real.log (N : ℝ) := by rw [hdv]
      _ ≤ (96 : ℝ) * (N : ℝ) ^ ((9 : ℝ) / 2 - A) * ((18 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hnp) (le_of_lt hL0)
      _ = (96 : ℝ) * (18 : ℝ) * ((N : ℝ) ^ ((9 : ℝ) / 2 - A) * (N : ℝ)) * ((Real.log (N : ℝ)) ^ 2 * Real.log (N : ℝ)) := by ring
      _ = (1728 : ℝ) * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (A - (11 : ℝ) / 2)) := by
        rw [hp1, hp2]
        have hpc : (96 : ℝ) * (18 : ℝ) * (N : ℝ) ^ ((11 : ℝ) / 2 - A) * (Real.log (N : ℝ)) ^ 3
            = (1728 : ℝ) * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (A - (11 : ℝ) / 2)) := by
          rw [show ((11 : ℝ) / 2 - A = -(A - (11 : ℝ) / 2)) from by ring,
            rpow_neg_div (N : ℝ) hN0 (A - (11 : ℝ) / 2), div_eq_mul_inv]
          ring
        exact hpc
  have hnonneg : ∀ᶠ N : ℕ in atTop, (0 : ℝ) ≤ 2 * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-A) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) / ((N : ℝ) / logN N) := by
    filter_upwards [eventually_ge_atTop 9] with N hN9
    have hP0 : (0 : ℝ) ≤ paramP N := (paramP_pos N).le
    have hL : (1 : ℝ) ≤ Real.log (N : ℝ) := logN_ge_one N hN9
    have hN0 : (0 : ℝ) < (N : ℝ) := by
      have : (0 : ℕ) < N := by omega
      exact_mod_cast this
    have hLp : (0 : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ N + 1))
    have hs0 : (0 : ℝ) ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by linarith [hLp]
    have h40 : (0 : ℝ) ≤ (4 : ℝ) * (N : ℝ) := by positivity
    have h1 : (0 : ℝ) ≤ (2 : ℝ) * (N : ℝ) ^ (4 + perronEps N) :=
      mul_nonneg zero_le_two (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    have h2 : (0 : ℝ) ≤ (N : ℝ) ^ (-A) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)
        (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg h40 _))
          (add_nonneg zero_le_one
            (mul_nonneg (mul_nonneg hP0 (div_nonneg zero_le_two Real.pi_pos.le))
              (pow_nonneg hs0 2))))
    refine div_nonneg (mul_nonneg h1 h2)
      (div_nonneg (Nat.cast_nonneg N)
        (le_of_lt (show (0 : ℝ) < logN N from
          lt_of_lt_of_le zero_lt_one (by simpa [logN] using hL))))
  refine squeeze_zero' hnonneg hmain hten

/-- **§2zW(2)** 任意 `A > 11/2` 的纸面线幂节约束（把 `paperLineD31DiffPow6` 参数化）。 -/
noncomputable def paperLineD31DiffPow (A : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ t : ℝ,
      ‖D31 N ((2 + perronEps N / 2 : ℝ) + t * I)
        - tildeD31 N ((2 + perronEps N / 2 : ℝ) + t * I)‖ ≤ (N : ℝ) ^ (-A)

/-- `A = 6` 时与 §2zT 的具名假设一致。 -/
theorem paperLineD31DiffPow6_le (h : paperLineD31DiffPow6) : paperLineD31DiffPow 6 := h

/-- **§2zW(3)** 门槛降低：`A > 11/2` 的 sup 界已足够推出公理的陈述。 -/
theorem Vmin_31_perron_of_pow_rate {A : ℝ} (hA : (11 / 2 : ℝ) < A)
    (h : paperLineD31DiffPow A) :
    Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  Vmin_31_perron_of_paperLineD31Diff (fun N => (N : ℝ) ^ (-A)) h (pow_rate_tendsto hA)

/-- **§2zW(4)** 同样直接给出 §2zP 的等价式一侧（缺口 (A)）。 -/
theorem pow_rate_suffices {A : ℝ} (hA : (11 / 2 : ℝ) < A) (h : paperLineD31DiffPow A) :
    typeI_Vmin_eq_paperPerron_o :=
  paperPerron_of_Vmin_31_perron (Vmin_31_perron_of_pow_rate hA h)


/-! ### §2zX：系数侧（ℓ¹）充分条件参数化 + 更紧的 `rpow` 指数

§2zU(4) 给的系数侧充分条件写死了 `1/(m+n)²`，并且 §2zW 说明真正需要的只是
**任意** `A > 11/2` 的幂次。本节把两侧同时改好：

* 用 `‖perronNum (1/M) s‖ = (1/M)^(re s)` 的**等式**（仓库已有的
  `norm_perronNum_eq_rpow`）替代 §2zU(1) 的 `≤ 1/M²` 粗界——在纸面线
  `re s = 2 + perronEps N / 2 > 2` 上右端严格更小；
* 把系数假设写成带参数 `A` 的 `coeffRpowBoundPow A`，并证明它 ⟹
  `paperLineD31DiffPow A`，再接 §2zW 的速率链。

于是整条阶梯变成：

```
coeffRpowBoundPow A   (A > 11/2)
  ⟹ paperLineD31DiffPow A          (§2zX)
  ⟹ Tendsto ‖VminComp (majorArcs N) N 3 1 − R1 N‖ / (N/logN N) = 0   (§2zR + §2zW)
  ⟹ Vmin_31_perron_axiom 的陈述
  ⟹ typeI_Vmin_eq_paperPerron_o ↔ smoothLayer(Sum)_o                 (§2zP/§2zQ)
```

诚实性说明：本节同样只提供**充分**条件（三角不等式看不见 `D31` 与 `tildeD31` 之间的
相消），且没有证明 `coeffRpowBoundPow A`；公理 `Vmin_31_perron_axiom` 原样保留。 -/

/-- **§2zX(1)** 纸面线指数下的逐点 `rpow` 上界（比 §2zU(1) 的 `÷(m+n)²` 更紧）。 -/
theorem norm_D31_le_sum_coeff_rpow (N : ℕ) {s : ℂ} (hs : (2 : ℝ) ≤ s.re) :
    ‖D31 N s‖ ≤ ∑ p ∈ D31Idx N,
      ‖D31Coeff N p‖ * ((1 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ)) ^ s.re := by
  classical
  rw [D31_eq_perron_series]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun p hp => ?_))
  have hM : (1 : ℕ) ≤ p.1 + p.2 := by
    have hbox : p ∈ (Finset.Icc 1 N).product (Finset.Icc 1 N) := by simpa [D31Idx] using hp
    obtain ⟨h1, _⟩ := Finset.mem_product.mp hbox
    obtain ⟨hl, _⟩ := Finset.mem_Icc.mp h1
    omega
  have hx0 : (0 : ℝ) < (1 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ) := by positivity
  refine le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact le_of_eq (norm_perronNum_eq_rpow _ hx0 s)

/-- **§2zX(2)** 由此得到 `D31 − tildeD31` 的系数侧上界。 -/
theorem norm_D31_sub_tildeD31_le_rpow (N : ℕ) {s : ℂ} (hs : (2 : ℝ) ≤ s.re) :
    ‖D31 N s - tildeD31 N s‖
      ≤ (∑ p ∈ D31Idx N, ‖D31Coeff N p‖ * ((1 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ)) ^ s.re)
        + ‖tildeD31 N s‖ := by
  refine le_trans (norm_sub_le _ _) ?_
  exact add_le_add (norm_D31_le_sum_coeff_rpow N hs) (le_refl _)

/-- **§2zX(3)** 带参数的系数侧（ℓ¹ 型）充分假设。 -/
noncomputable def coeffRpowBoundPow (A : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ t : ℝ,
      (∑ p ∈ D31Idx N, ‖D31Coeff N p‖
          * ((1 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ)) ^ (2 + perronEps N / 2))
        + ‖tildeD31 N ((2 + perronEps N / 2 : ℝ) + t * I)‖ ≤ (N : ℝ) ^ (-A)

/-- **§2zX(4)** 系数假设 ⟹ 纸面线 sup 假设。 -/
theorem paperLineD31DiffPow_of_coeffRpowBound {A : ℝ} (h : coeffRpowBoundPow A) :
    paperLineD31DiffPow A := by
  have h' : ∀ᶠ N : ℕ in atTop, ∀ t : ℝ,
      (∑ p ∈ D31Idx N, ‖D31Coeff N p‖
          * ((1 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ)) ^ (2 + perronEps N / 2))
        + ‖tildeD31 N ((2 + perronEps N / 2 : ℝ) + t * I)‖ ≤ (N : ℝ) ^ (-A) := h
  unfold paperLineD31DiffPow
  filter_upwards [h', eventually_ge_atTop 9] with N hN hN9 t
  refine le_trans (norm_D31_sub_tildeD31_le_rpow N ?_) ?_
  · rw [paperLine_re]
    linarith [perronEps_nonneg_ofNine N hN9]
  · rw [paperLine_re]
    exact hN t

/-- **§2zX(5)** 串起来：系数侧幂节约束（`A > 11/2`）已足够推出公理的陈述。 -/
theorem Vmin_31_perron_of_coeffRpowBound {A : ℝ} (hA : (11 / 2 : ℝ) < A)
    (h : coeffRpowBoundPow A) :
    Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  Vmin_31_perron_of_pow_rate hA (paperLineD31DiffPow_of_coeffRpowBound h)

/-- **§2zX(6)** 同样直接给出缺口 (A)。 -/
theorem coeffRpowBound_suffices {A : ℝ} (hA : (11 / 2 : ℝ) < A)
    (h : coeffRpowBoundPow A) : typeI_Vmin_eq_paperPerron_o :=
  paperPerron_of_Vmin_31_perron (Vmin_31_perron_of_coeffRpowBound hA h)



/-! ### §2zY：`tildeD31` 的**一般极点距离**上界（去掉 §2gg21 的 `|T| ≥ 27` 限制）

§2gg21 的 `tildeD31_norm_le_box_div_horiz` 只能用在 `|Im s| ≥ 27` 的水平段上，因为它用
`‖s − a‖ ≥ |Im s| − 26` 来同时估计四族极点。纸面线 `re s = 2 + perronEps N / 2` 上
`Im s` 可以任意小，所以那条引理**在纸面线上毫无用处**——这正是 §2zU/§2zX 的 ℓ¹ 型
充分条件难以检验的原因。

本节把同一段六项估计改写成**只依赖到各族极点的距离 `d`** 的形式，并且正确处理
`s = 2`、`s = 1` 处的**二阶极点**（付 `1/d²` 而不是 `1/d` 的代价）：

```
d ≤ ‖s−2‖, d ≤ ‖s−1‖, d ≤ ‖s−ρ‖, d ≤ ‖s−(1+ρ)‖  ⟹  ‖tildeD31 N s‖ ≤ tildeD31PaperBound N d
```

于是纸面线（`d = perronEps N / 2`）变成可检验的形式；前三个距离无条件成立（用实部与
仓库已有的 `|Re ρ| < 3`），只有 `‖s − (1 + ρ)‖ ≥ d` 需要临界带输入 `ρ.re ≤ 1`
（仓库里 `zetaZeros_rect_mem` 只给 `|Re| < 3`，故此处把它写成显式假设——与
`Chapter18_PoleCancellation.lean` 中已有的 `hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ 1` 用法一致）。

诚实性说明：本节给出的是模型函数 `tildeD31` 的上界，**不是** `D31 − tildeD31` 的上界；
它同时说明纸面线上 `‖tildeD31‖` 至多按 `1/d² ~ 1/perronEps N ²`（多对数级）增长，
即 `paperLineD31DiffPow A` 的右端 `N^(-A)` **不可能**由 `D31`、`tildeD31` 各自单独满足
的 ℓ¹ 型界得到，必须靠二者相消。公理 `Vmin_31_perron_axiom` 原样保留。 -/

/-- **§2zY(1)** 距离版二阶衰减：`0 < d ≤ ‖z‖` 时 `‖n / (L·z²)‖ ≤ A / (L·d²)`
    （对比 `norm_div_mul_sq_le`，那里靠 `1 ≤ d` 把 `d²` 换成 `d`）。 -/
private lemma norm_div_mul_sq2_le {n z : ℂ} {A L d : ℝ} (hn : ‖n‖ ≤ A) (hA : 0 ≤ A)
    (hL : 0 < L) (hd : 0 < d) (hzd : d ≤ ‖z‖) : ‖n / (↑L * z ^ 2)‖ ≤ A / (L * d ^ 2) := by
  have hz0 : 0 < ‖z‖ := by linarith [hzd]
  have hsq : d ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [pow_two, pow_two]
    nlinarith
  have hLz : L * d ^ 2 ≤ L * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hL.le
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have hinv : (L * ‖z‖ ^ 2)⁻¹ ≤ (L * d ^ 2)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr hLz
  exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans
    (mul_le_mul_of_nonneg_left hinv hA)

/-- **§2zY(2)** `L = 1` 形式。 -/
private lemma norm_div_sq2_le {n z : ℂ} {A d : ℝ} (hn : ‖n‖ ≤ A) (hA : 0 ≤ A)
    (hd : 0 < d) (hzd : d ≤ ‖z‖) : ‖n / z ^ 2‖ ≤ A / d ^ 2 := by
  have h := norm_div_mul_sq2_le (L := (1 : ℝ)) hn hA (by norm_num) hd hzd
  simpa using h

/-- 六项逐点界之和，其中一阶极点各付 `1/d`、二阶极点（`s = 2`、`s = 1`）付 `1/d²`。 -/
noncomputable def tildeD31PaperBound (N : ℕ) (d : ℝ) : ℝ :=
  (‖(M1U (paramP N : ℝ) : ℂ)‖ + ‖(constC0 : ℂ)‖ / logN N) / d
    + ‖(M1U (paramP N : ℝ) : ℂ)‖ / logN N / d ^ 2
    + ‖(g0 : ℂ)‖ / d
    + ‖(constC3 : ℂ)‖ * ‖(M1U (paramP N : ℝ) : ℂ)‖ / d ^ 2
    + (∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖)) / d
    + (∑ ρ ∈ zetaZeros, ‖(constC3 : ℂ)‖ * ‖(zetaZeroMult ρ : ℂ)‖) / d

private lemma paper_term2 {N : ℕ} {x T d : ℝ} (hd : 0 < d) (hL : 0 < logN N)
    (hz : d ≤ ‖(↑x + ↑T * I) - (2 : ℂ)‖) :
    ‖(M1U (paramP N : ℝ) : ℂ) / ((logN N : ℂ) * ((↑x + ↑T * I) - 2) ^ 2)‖
      ≤ ‖(M1U (paramP N : ℝ) : ℂ)‖ / logN N / d ^ 2 := by
  have h := norm_div_mul_sq2_le (n := (M1U (paramP N : ℝ) : ℂ))
      (z := (↑x + ↑T * I) - (2 : ℂ)) (A := ‖(M1U (paramP N : ℝ) : ℂ)‖)
      (L := logN N) (d := d) (le_refl _) (norm_nonneg _) hL hd hz
  exact h.trans (le_of_eq ((div_div _ _ _).symm))

private lemma paper_term4 {N : ℕ} {x T d : ℝ} (hd : 0 < d)
    (hz : d ≤ ‖(↑x + ↑T * I) - (1 : ℂ)‖) :
    ‖((constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) / ((↑x + ↑T * I) - 1) ^ 2‖
      ≤ ‖(constC3 : ℂ)‖ * ‖(M1U (paramP N : ℝ) : ℂ)‖ / d ^ 2 :=
  norm_div_sq2_le (n := (constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ))
    (z := (↑x + ↑T * I) - (1 : ℂ))
    (A := ‖(constC3 : ℂ)‖ * ‖(M1U (paramP N : ℝ) : ℂ)‖)
    (by rw [norm_mul]) (by positivity) hd hz

/-- **§2zY(3)** 一般点版（无 `|Im s| ≥ 27` 限制）：只要 `d` 不超过到四族极点的距离，
    模型函数就被 `tildeD31PaperBound N d` 控制。 -/
theorem norm_tildeD31_le_paperBound {N : ℕ} {x T d : ℝ} (hN : 1 < N) (hd : 0 < d)
    (h2 : d ≤ ‖(↑x + ↑T * I) - (2 : ℂ)‖)
    (h1 : d ≤ ‖(↑x + ↑T * I) - (1 : ℂ)‖)
    (hRho : ∀ ρ ∈ zetaZeros, d ≤ ‖(↑x + ↑T * I) - ρ‖)
    (hRho1 : ∀ ρ ∈ zetaZeros, d ≤ ‖(↑x + ↑T * I) - (1 + ρ)‖) :
    ‖tildeD31 N (↑x + ↑T * I)‖ ≤ tildeD31PaperBound N d := by
  classical
  have hL : (0 : ℝ) < logN N := logN_pos N hN
  have hT1 := horiz_term1 (N := N) (d := d) hd hL h2
  have hT2 := paper_term2 (N := N) (d := d) hd hL h2
  have hT3 := horiz_term3 (d := d) hd h1
  have hT4 := paper_term4 (N := N) (d := d) hd h1
  have hT5 := horiz_term5 (N := N) (d := d) hd hL hRho1
  have hT6 := horiz_term6 (d := d) hd hRho
  have h6 := norm_add_le_six_sub
    (a := -((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) / ((↑x + ↑T * I) - 2))
    (b := (M1U (paramP N : ℝ) : ℂ) / ((logN N : ℂ) * ((↑x + ↑T * I) - 2) ^ 2))
    (c := (g0 : ℂ) / ((↑x + ↑T * I) - 1))
    (d := (constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ) / ((↑x + ↑T * I) - 1) ^ 2)
    (e := ∑ ρ ∈ zetaZeros,
        ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) / ((↑x + ↑T * I) - 1 - ρ))
    (f := ∑ ρ ∈ zetaZeros,
        (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) / ((↑x + ↑T * I) - ρ))
  unfold tildeD31 tildeD31PaperBound
  exact h6.trans (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add hT1 hT2) hT3) hT4) hT5) hT6)

/-- **§2zY(4)** 纸面线上的模型函数上界（`d = perronEps N / 2`，即 `1/d²` 代价）。
    右端随 `N` **增长**（多对数量级），所以 `paperLineD31DiffPow A` 的 `N^(-A)` 只能靠
    `D31` 与 `tildeD31` 相消得到，不可能由两者各自的 ℓ¹ 界拼出。 -/
theorem norm_tildeD31_paperLine_le {N : ℕ} {t : ℝ} (hN : 1 < N)
    (hε : (0 : ℝ) < perronEps N)
    (hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ)) :
    ‖tildeD31 N ((2 + perronEps N / 2 : ℝ) + t * I)‖
      ≤ tildeD31PaperBound N (perronEps N / 2) := by
  classical
  have h2 : perronEps N / 2 ≤ ‖((2 + perronEps N / 2 : ℝ) + t * I : ℂ) - (2 : ℂ)‖ := by
    have e : |(((2 + perronEps N / 2 : ℝ) + t * I : ℂ) - (2 : ℂ)).re| = perronEps N / 2 := by
      rw [show (((2 + perronEps N / 2 : ℝ) + t * I : ℂ) - (2 : ℂ)).re = perronEps N / 2
          from by simp,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ perronEps N / 2)]
    exact (le_of_eq e.symm).trans (Complex.abs_re_le_norm _)
  have h1 : perronEps N / 2 ≤ ‖((2 + perronEps N / 2 : ℝ) + t * I : ℂ) - (1 : ℂ)‖ := by
    have e : |(((2 + perronEps N / 2 : ℝ) + t * I : ℂ) - (1 : ℂ)).re|
        = (2 : ℝ) + perronEps N / 2 - 1 := by
      rw [show (((2 + perronEps N / 2 : ℝ) + t * I : ℂ) - (1 : ℂ)).re
          = (2 : ℝ) + perronEps N / 2 - 1 from by simp,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ (2 : ℝ) + perronEps N / 2 - 1)]
    exact le_trans (by linarith) ((le_of_eq e.symm).trans (Complex.abs_re_le_norm _))
  have hRho : ∀ ρ ∈ zetaZeros,
      perronEps N / 2 ≤ ‖((2 + perronEps N / 2 : ℝ) + t * I : ℂ) - ρ‖ := by
    intro ρ hρ
    have hb : ρ.re ≤ (1 : ℝ) := hZ ρ hρ
    have e : |(((2 + perronEps N / 2 : ℝ) + t * I : ℂ) - ρ).re|
        = (2 : ℝ) + perronEps N / 2 - ρ.re := by
      rw [show (((2 + perronEps N / 2 : ℝ) + t * I : ℂ) - ρ).re
          = (2 : ℝ) + perronEps N / 2 - ρ.re from by simp,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ (2 : ℝ) + perronEps N / 2 - ρ.re)]
    exact le_trans (by linarith) ((le_of_eq e.symm).trans (Complex.abs_re_le_norm _))
  have hRho1 : ∀ ρ ∈ zetaZeros,
      perronEps N / 2 ≤ ‖((2 + perronEps N / 2 : ℝ) + t * I : ℂ) - (1 + ρ)‖ := by
    intro ρ hρ
    have hb : ρ.re ≤ (1 : ℝ) := hZ ρ hρ
    have e : |(((2 + perronEps N / 2 : ℝ) + t * I : ℂ) - (1 + ρ)).re|
        = (2 : ℝ) + perronEps N / 2 - (1 + ρ.re) := by
      rw [show (((2 + perronEps N / 2 : ℝ) + t * I : ℂ) - (1 + ρ)).re
          = (2 : ℝ) + perronEps N / 2 - (1 + ρ.re) from by simp,
        abs_of_nonneg (by linarith :
          (0 : ℝ) ≤ (2 : ℝ) + perronEps N / 2 - (1 + ρ.re))]
    exact le_trans (by linarith) ((le_of_eq e.symm).trans (Complex.abs_re_le_norm _))
  exact norm_tildeD31_le_paperBound hN (by linarith) h2 h1 hRho hRho1



/-- **§2zY(5)** 单常数形式：`0 < d ≤ 1` 时 `tildeD31PaperBound N d ≤ tildeD31BoxBound N / d²`
    （把六项分子合并成仓库既有的 `tildeD31BoxBound`，代价从 `1/d` 统一放大到 `1/d²`）。 -/
theorem tildeD31PaperBound_le_box_div_sq {N : ℕ} (hN1 : (1 : ℕ) ≤ N) {d : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) :
    tildeD31PaperBound N d ≤ tildeD31BoxBound N / d ^ 2 := by
  classical
  have hL0 : (0 : ℝ) ≤ logN N := by
    simpa [logN] using Real.log_nonneg (by exact_mod_cast hN1)
  have hpos2 : (0 : ℝ) < d ^ 2 := by positivity
  have hinv : d⁻¹ ≤ (d ^ 2)⁻¹ := by
    refine (inv_le_inv₀ hd hpos2).mpr ?_
    rw [pow_two]
    nlinarith
  have mono {a : ℝ} (ha : 0 ≤ a) : a / d ≤ a / d ^ 2 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv ha
  have hn1 : (0 : ℝ) ≤ ‖(M1U (paramP N : ℝ) : ℂ)‖ + ‖(constC0 : ℂ)‖ / logN N :=
    add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) hL0)
  have hn4 : (0 : ℝ) ≤ ‖(constC3 : ℂ)‖ * ‖(M1U (paramP N : ℝ) : ℂ)‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hn5 : (0 : ℝ) ≤ ∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖) :=
    Finset.sum_nonneg (fun ρ _ =>
      div_nonneg (norm_nonneg _) (mul_nonneg hL0 (norm_nonneg _)))
  have hn6 : (0 : ℝ) ≤ ∑ ρ ∈ zetaZeros, ‖(constC3 : ℂ)‖ * ‖(zetaZeroMult ρ : ℂ)‖ :=
    Finset.sum_nonneg (fun ρ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  unfold tildeD31PaperBound tildeD31BoxBound
  refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add (mono hn1) (le_refl _)) (mono (norm_nonneg _))) (le_refl _))
      (mono hn5)) (mono hn6)) ?_
  rw [Finset.sum_add_distrib]
  refine le_of_eq ?_
  field_simp
  ring

/-- **§2zY(6)** 纸面线上模型函数的单常数上界（`∀ᶠ N`，除临界带输入外无条件）：
    `‖tildeD31 N s_paper‖ ≤ tildeD31BoxBound N / (perronEps N / 2)²`，
    右端即 `4·tildeD31BoxBound N / (perronEps N)²`，其中
    `1/(perronEps N)² = (log N)^{3/2} / (log log N)²` 是**多对数增长**。 -/
theorem norm_tildeD31_paperLine_le_box
    (hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℝ,
        ‖tildeD31 N ((2 + perronEps N / 2 : ℝ) + t * I)‖
          ≤ tildeD31BoxBound N / (perronEps N / 2) ^ 2 := by
  filter_upwards [eventually_perronEps_pos, eventually_perronEps_lt_one,
    eventually_ge_atTop 2] with N hε hε1 hN t
  refine le_trans (norm_tildeD31_paperLine_le (by linarith) hε hZ) ?_
  exact tildeD31PaperBound_le_box_div_sq (by omega) (by linarith) (by linarith)



/-! ### §2zZ：纸面线上 `D31 − tildeD31` 是全纯的（围道移动/最大模原理的适用前提）

`paperLineD31DiffPow A` 断言的是差 `D31 N s − tildeD31 N s` 在纸面线上的 sup 界。要用
围道移动（例如已证的 `PerronCenteredContour.lean:1798`
`centeredD31_sub_tildeD31_residue`）或最大模原理去证它，**前提是这个差在纸面线的邻域里
全纯**——`tildeD31` 有四族极点 `2, 1, ρ, 1 + ρ`，`D31 N` 是有限 Dirichlet 多项式（整函数），
所以该前提是「纸面线严格位于四族极点之右」。本节把这件事证成定理：

```
D31 N            处处全纯                                   (§2zZ(1))
tildeD31 N       在避开四族极点处全纯                        (§2zZ(2))
D31 N − tildeD31 在纸面线每点全纯（需临界带输入 ρ.re ≤ 1）    (§2zZ(3))
```

诚实性说明：本节不给出任何**数值**上界，只给出适用性前提；`paperLineD31DiffPow A` 仍未证明，
`Vmin_31_perron_axiom` 原样保留。 -/

/-- **§2zZ(1)** `D31 N` 是有限 Perron 和（Dirichlet 多项式），故在每一点全纯。 -/
theorem differentiableAt_D31 (N : ℕ) (x : ℂ) : DifferentiableAt ℂ (fun s => D31 N s) x := by
  classical
  have hEq : (fun s : ℂ => D31 N s) = (fun s : ℂ => ∑ p ∈ D31Idx N,
      D31Coeff N p * Complex.exp (s * (Real.log ((1 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ)) : ℂ))) := by
    funext s
    rw [D31_eq_perron_series]
    simp only [perronNum]
  rw [hEq]
  fun_prop

/-- 有限和的逐点全纯性（`fun_prop` 在求和号内无法使用逐点假设，故自建）。 -/
private lemma differentiableAt_sum {β : Type} (s : Finset β) (f : β → ℂ → ℂ) (x : ℂ)
    (h : ∀ b ∈ s, DifferentiableAt ℂ (f b) x) :
    DifferentiableAt ℂ (fun z => ∑ b ∈ s, f b z) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hsum : (fun z : ℂ => ∑ b ∈ (∅ : Finset β), f b z) = (fun _z : ℂ => (0 : ℂ)) := by
        ext z
        simp
      rw [hsum]
      exact differentiableAt_const (0 : ℂ)
  | @insert a s has ih =>
      have hsum : (fun z : ℂ => ∑ b ∈ insert a s, f b z)
          = (fun z : ℂ => f a z + ∑ b ∈ s, f b z) := by
        ext z
        rw [Finset.sum_insert has]
      rw [hsum]
      exact DifferentiableAt.add (h a (Finset.mem_insert_self a s))
        (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))

/-- **§2zZ(2)** 模型函数 `tildeD31 N` 在避开四族极点 `2, 1, ρ, 1+ρ` 处全纯
    （`N > 1` 给出 `log N ≠ 0`，这正是二阶极点项的分母所需的）。 -/
theorem differentiableAt_tildeD31 {N : ℕ} (hN : 1 < N) {s : ℂ}
    (hs2 : s ≠ (2 : ℂ)) (hs1 : s ≠ (1 : ℂ))
    (hsRho : ∀ ρ ∈ zetaZeros, s ≠ ρ)
    (hsRho1 : ∀ ρ ∈ zetaZeros, s ≠ (1 + ρ)) :
    DifferentiableAt ℂ (tildeD31 N) s := by
  classical
  have hL : (0 : ℝ) < logN N := logN_pos N hN
  have hLc : ((logN N : ℂ)) ≠ 0 := by
    simpa [Complex.ofReal_eq_zero] using ne_of_gt hL
  have h2 : s - (2 : ℂ) ≠ 0 := sub_ne_zero.mpr hs2
  have h1 : s - (1 : ℂ) ≠ 0 := sub_ne_zero.mpr hs1
  have h2sq : ((s - 2) ^ 2) ≠ 0 := pow_ne_zero 2 h2
  have h1sq : ((s - 1) ^ 2) ≠ 0 := pow_ne_zero 2 h1
  have h2L : ((logN N : ℂ) * (s - 2) ^ 2) ≠ 0 := mul_ne_zero hLc h2sq
  have t1 : DifferentiableAt ℂ (fun z : ℂ =>
      -((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) / (z - 2)) s := by fun_prop
  have t2 : DifferentiableAt ℂ (fun z : ℂ =>
      (M1U (paramP N : ℝ) : ℂ) / ((logN N : ℂ) * (z - 2) ^ 2)) s := by fun_prop
  have t3 : DifferentiableAt ℂ (fun z : ℂ => (g0 : ℂ) / (z - 1)) s := by fun_prop
  have t4 : DifferentiableAt ℂ (fun z : ℂ =>
      (constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ) / (z - 1) ^ 2) s := by fun_prop
  have t5 : DifferentiableAt ℂ (fun z : ℂ => ∑ ρ ∈ zetaZeros,
      ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) / (z - 1 - ρ)) s :=
    differentiableAt_sum zetaZeros (fun ρ z =>
      ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) / (z - 1 - ρ)) s (fun ρ hρ => by
        have hd : s - 1 - ρ ≠ 0 := by
          rw [sub_sub]
          exact sub_ne_zero.mpr (hsRho1 ρ hρ)
        fun_prop)
  have t6 : DifferentiableAt ℂ (fun z : ℂ => ∑ ρ ∈ zetaZeros,
      (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) / (z - ρ)) s :=
    differentiableAt_sum zetaZeros (fun ρ z =>
      (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) / (z - ρ)) s (fun ρ hρ => by
        have hd : s - ρ ≠ 0 := sub_ne_zero.mpr (hsRho ρ hρ)
        fun_prop)
  unfold tildeD31
  exact DifferentiableAt.add (DifferentiableAt.add
      (DifferentiableAt.sub (DifferentiableAt.add (DifferentiableAt.add t1 t2) t3) t4) t5) t6

/-- **§2zZ(3)** 纸面线 `Re s = 2 + perronEps N / 2` 与 `tildeD31 N` 的四族极点不相交：
    `2, 1, ρ, 1+ρ` 的实部都严格小于 `2 + perronEps N / 2`
    （最后两家用到临界带输入 `ρ.re ≤ 1`，作为假设而非公理引入）。 -/
theorem paperLine_ne_poles {N : ℕ} {t : ℝ} (hε : (0 : ℝ) < perronEps N)
    (hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ)) :
    ((2 + perronEps N / 2 : ℝ) + t * I : ℂ) ≠ (2 : ℂ)
      ∧ ((2 + perronEps N / 2 : ℝ) + t * I : ℂ) ≠ (1 : ℂ)
      ∧ (∀ ρ ∈ zetaZeros, ((2 + perronEps N / 2 : ℝ) + t * I : ℂ) ≠ ρ)
      ∧ (∀ ρ ∈ zetaZeros, ((2 + perronEps N / 2 : ℝ) + t * I : ℂ) ≠ (1 + ρ)) := by
  classical
  have hre : ((2 + perronEps N / 2 : ℝ) + t * I : ℂ).re = (2 : ℝ) + perronEps N / 2 :=
    paperLine_re N t
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hr := congrArg Complex.re h
    rw [hre, show (2 : ℂ).re = (2 : ℝ) from by simp] at hr
    linarith [hε]
  · intro h
    have hr := congrArg Complex.re h
    rw [hre, show (1 : ℂ).re = (1 : ℝ) from by simp] at hr
    linarith [hε]
  · intro ρ hρ h
    have hr := congrArg Complex.re h
    rw [hre] at hr
    linarith [hZ ρ hρ, hε]
  · intro ρ hρ h
    have hr := congrArg Complex.re h
    rw [hre, show (1 + ρ).re = (1 : ℝ) + ρ.re from by simp] at hr
    linarith [hZ ρ hρ, hε]

/-- **§2zZ(4)** 纸面线上每一点，差 `D31 N − tildeD31 N` 都全纯。
    这是把 §2zY 的极点距离估计用于围道移动 / 最大模原理时所缺的适用性前提：
    `D31` 是整函数（§2zZ(1)），`tildeD31` 只在四族极点处不全纯（§2zZ(2)），
    而纸面线避开它们（§2zZ(3)）。 -/
theorem differentiableAt_D31_sub_tildeD31_paperLine {N : ℕ} {t : ℝ} (hN : 1 < N)
    (hε : (0 : ℝ) < perronEps N)
    (hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ)) :
    DifferentiableAt ℂ (fun z => D31 N z - tildeD31 N z)
      ((2 + perronEps N / 2 : ℝ) + t * I) := by
  classical
  obtain ⟨h2, h1, hRho, hRho1⟩ := paperLine_ne_poles hε hZ
  refine DifferentiableAt.sub ?_ ?_
  · exact differentiableAt_D31 N _
  · exact differentiableAt_tildeD31 hN h2 h1 hRho hRho1



/-- 实部严格较小 ⟹ 两复数不相等。 -/
private lemma ne_of_re_lt {z w : ℂ} (h : w.re < z.re) : z ≠ w := by
  intro heq
  have hre := congrArg Complex.re heq
  rw [hre] at h
  linarith

/-- **§2zZA(1)** 在临界带输入 `ρ.re ≤ 1` 下，`tildeD31 N` 在半平面 `{Re s > 2}` 内的
    每一点全纯：四族极点 `2, 1, ρ, 1+ρ` 的实部都不超过 `2`。
    纸面线 `Re s = 2 + perronEps N / 2` 只是该半平面内的一条竖线。 -/
theorem differentiableAt_tildeD31_of_re_gt_two {N : ℕ} (hN : 1 < N)
    (hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ)) {s : ℂ} (hs : (2 : ℝ) < s.re) :
    DifferentiableAt ℂ (tildeD31 N) s := by
  classical
  have h2 : (2 : ℂ).re < s.re := by
    rw [show (2 : ℂ).re = (2 : ℝ) from by simp]
    exact hs
  have h1 : (1 : ℂ).re < s.re := by
    rw [show (1 : ℂ).re = (1 : ℝ) from by simp]
    linarith
  refine differentiableAt_tildeD31 hN (ne_of_re_lt h2) (ne_of_re_lt h1)
    (fun ρ hρ => ne_of_re_lt (show (ρ : ℂ).re < s.re from by linarith [hZ ρ hρ, hs]))
    (fun ρ hρ => ne_of_re_lt (show (1 + ρ).re < s.re from by
      rw [show (1 + ρ).re = (1 : ℝ) + ρ.re from by simp]
      linarith [hZ ρ hρ, hs]))

/-- **§2zZA(2)** 差 `D31 N − tildeD31 N` 在整个半平面 `{Re s > 2}` 内处处全纯，
    因此围道可以在 `{Re > 2}` 内自由水平平移而不跨过任何极点：这正是 Appendix B 中
    「把 Perron 积分线在 `Re > 2` 一侧平移 / 用最大模原理搬移估计」所需的适用域陈述。
    `D31` 侧不需要任何假设（有限 Perron 和是整函数），`ρ.re ≤ 1` 仍是显式假设。 -/
theorem differentiableAt_D31_sub_tildeD31_of_re_gt_two {N : ℕ} (hN : 1 < N)
    (hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ)) {s : ℂ} (hs : (2 : ℝ) < s.re) :
    DifferentiableAt ℂ (fun z => D31 N z - tildeD31 N z) s := by
  classical
  refine DifferentiableAt.sub (differentiableAt_D31 N s)
    (differentiableAt_tildeD31_of_re_gt_two hN hZ hs)

/-- **§2zZB(1)** §2zZA 的 `DifferentiableOn` 形式：Mathlib 的围道积分 /
    Cauchy 表示引理消费的是这个形状（`DifferentiableOn` 在本版本展开为
    `DifferentiableWithinAt`，故由逐点全纯直接得到）。 -/
theorem differentiableOn_D31_sub_tildeD31_halfPlane {N : ℕ} (hN : 1 < N)
    (hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ)) :
    DifferentiableOn ℂ (fun s => D31 N s - tildeD31 N s) {s : ℂ | (2 : ℝ) < s.re} := by
  classical
  intro s hs
  exact (differentiableAt_D31_sub_tildeD31_of_re_gt_two hN hZ hs).differentiableWithinAt

/-- **§2zZB(2)** 差在半平面 `{Re > 2}` 上连续（围道引理的连续性前提）。 -/
theorem continuousOn_D31_sub_tildeD31_halfPlane {N : ℕ} (hN : 1 < N)
    (hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ)) :
    ContinuousOn (fun s => D31 N s - tildeD31 N s) {s : ℂ | (2 : ℝ) < s.re} := by
  classical
  intro s hs
  exact (differentiableAt_D31_sub_tildeD31_of_re_gt_two hN hZ hs).continuousAt.continuousWithinAt

/-- **§2zZB(3)** 围道移动所需全部适用性数据的 `eventually` 汇总：在临界带输入 `ρ.re ≤ 1` 下，
    对充分大的 `N`，(i) 差 `D31 N − tildeD31 N` 在纸面线每一点全纯，
    (ii) `‖tildeD31 N‖` 在纸面线上被单常数盒界 `tildeD31BoxBound N / (perronEps N / 2)²` 控制。
    这不是估计本身：`paperLineD31DiffPow A` 仍需在 (i)(ii) 之上证明差在竖线上衰减，
    本节的价值在于保证任何围道 / 残差论证不会在前提处失效。 -/
theorem contourMoveData_eventually (hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      (∀ t : ℝ, DifferentiableAt ℂ (fun z => D31 N z - tildeD31 N z)
          ((2 + perronEps N / 2 : ℝ) + t * I))
        ∧ (∀ t : ℝ, ‖tildeD31 N ((2 + perronEps N / 2 : ℝ) + t * I)‖
              ≤ tildeD31BoxBound N / (perronEps N / 2) ^ 2) := by
  classical
  filter_upwards [eventually_ge_atTop 2, eventually_perronEps_pos,
    norm_tildeD31_paperLine_le_box hZ] with N hN2 hε hbox
  refine ⟨fun t => differentiableAt_D31_sub_tildeD31_of_re_gt_two (by omega) hZ ?_, hbox⟩
  rw [paperLine_re]
  linarith

/-- **§2zZC** §2zZ/§2zZA/§2zZB 用的输入 `∀ ρ ∈ zetaZeros, ρ.re ≤ 1` 不比
    `Vmin_31_target` / `Vmin_31_perron_axiom` 已有的临界带假设
    `∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1` 更强：后者只取右半部分再放宽为 `≤` 即得。
    也就是说，围道移动的全部适用性数据没有引入任何公理之外的新假设。 -/
theorem rhoRe_le_one_of_strip (h : ∀ ρ ∈ zetaZeros, (0 : ℝ) < ρ.re ∧ ρ.re < (1 : ℝ)) :
    ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ) := fun ρ hρ => (h ρ hρ).2.le

theorem differentiableOn_D31_sub_tildeD31_halfPlane_of_strip {N : ℕ} (hN : 1 < N)
    (h : ∀ ρ ∈ zetaZeros, (0 : ℝ) < ρ.re ∧ ρ.re < (1 : ℝ)) :
    DifferentiableOn ℂ (fun s => D31 N s - tildeD31 N s) {s : ℂ | (2 : ℝ) < s.re} :=
  differentiableOn_D31_sub_tildeD31_halfPlane hN (rhoRe_le_one_of_strip h)

theorem contourMoveData_eventually_of_strip
    (h : ∀ ρ ∈ zetaZeros, (0 : ℝ) < ρ.re ∧ ρ.re < (1 : ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      (∀ t : ℝ, DifferentiableAt ℂ (fun z => D31 N z - tildeD31 N z)
          ((2 + perronEps N / 2 : ℝ) + t * I))
        ∧ (∀ t : ℝ, ‖tildeD31 N ((2 + perronEps N / 2 : ℝ) + t * I)‖
              ≤ tildeD31BoxBound N / (perronEps N / 2) ^ 2) :=
  contourMoveData_eventually (rhoRe_le_one_of_strip h)

/-- **§2zZD** Cauchy 表示：若闭圆盘 `\`overline{B}(c,R)` 整体落在极点半平面之外
    （即 `2 < c.re − R`），则差 `D31 N − tildeD31 N` 在圆周上满足 Cauchy 积分公式，
    且右端**不含任何极点残差项**——这正是 Appendix B 中「在 `Re > 2` 一侧平移积分线
    不产生残差」一步的精确形式（与 `centeredD31_sub_tildeD31_residue` 里
    跨越极点时必须补残差的情形互补）。 -/
theorem circleIntegral_D31_sub_tildeD31 {N : ℕ} (hN : 1 < N)
    (hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ)) {c : ℂ} {R : ℝ} (hR : (0 : ℝ) < R)
    (hc : (2 : ℝ) < c.re - R) :
    ∮ z in C(c, R), (z - c)⁻¹ • (D31 N z - tildeD31 N z)
      = (2 * (Real.pi : ℂ) * I : ℂ) • (D31 N c - tildeD31 N c) := by
  classical
  have hre : ∀ w : ℂ, w ∈ Metric.ball c R → (2 : ℝ) < w.re := by
    intro w hw
    have hb : ‖w - c‖ < R := by
      have := Metric.mem_ball.mp hw
      rwa [dist_eq_norm] at this
    have hnr : |(w - c).re| ≤ ‖w - c‖ := Complex.abs_re_le_norm (w - c)
    have hsplit := abs_le.mp hnr
    rw [show (w - c).re = w.re - c.re from by simp] at hsplit
    linarith [hc, hsplit.1, hsplit.2, hb]
  refine Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable
    (E := ℂ) hR Set.countable_empty ?_ ?_
  · refine ContinuousOn.mono (continuousOn_D31_sub_tildeD31_halfPlane hN hZ) ?_
    intro w hw
    have hk : (2 : ℝ) < w.re := by
      have h1 : ‖w - c‖ ≤ R := by
        have := Metric.mem_closedBall.mp hw
        rwa [dist_eq_norm] at this
      have hnr : |(w - c).re| ≤ ‖w - c‖ := Complex.abs_re_le_norm (w - c)
      have hsplit := abs_le.mp hnr
      rw [show (w - c).re = w.re - c.re from by simp] at hsplit
      linarith [hc, hsplit.1, hsplit.2, h1]
    exact hk
  · intro w hw
    exact differentiableAt_D31_sub_tildeD31_of_re_gt_two hN hZ (hre w hw.1)

#print axioms Goldbach.TypeIReduction.T31h.circleIntegral_D31_sub_tildeD31
#print axioms Goldbach.TypeIReduction.T31h.rhoRe_le_one_of_strip
#print axioms Goldbach.TypeIReduction.T31h.differentiableOn_D31_sub_tildeD31_halfPlane_of_strip
#print axioms Goldbach.TypeIReduction.T31h.contourMoveData_eventually_of_strip
#print axioms Goldbach.TypeIReduction.T31h.differentiableOn_D31_sub_tildeD31_halfPlane
#print axioms Goldbach.TypeIReduction.T31h.continuousOn_D31_sub_tildeD31_halfPlane
#print axioms Goldbach.TypeIReduction.T31h.contourMoveData_eventually
#print axioms Goldbach.TypeIReduction.T31h.differentiableAt_tildeD31_of_re_gt_two
#print axioms Goldbach.TypeIReduction.T31h.differentiableAt_D31_sub_tildeD31_of_re_gt_two
#print axioms Goldbach.TypeIReduction.T31h.differentiableAt_D31
#print axioms Goldbach.TypeIReduction.T31h.differentiableAt_tildeD31
#print axioms Goldbach.TypeIReduction.T31h.paperLine_ne_poles
#print axioms Goldbach.TypeIReduction.T31h.differentiableAt_D31_sub_tildeD31_paperLine

/-! ### §2zZE：围道移动后的 ML 估计与「圆周界 ⇒ 圆心界」转移

§2zZD 给出 `D31 N − tildeD31 N` 在半平面内圆盘上的 Cauchy 表示。本节把它变成可用的模估计：
先对圆周参数化 `circleMap c R θ = c + (R : ℂ) * exp (θ * I)` 做 ML 估计
（用本仓库已在别处使用的 `intervalIntegral.norm_integral_le_of_norm_le_const`），
再证明「若差在圆周 `C(c,R)` 上 ≤ B，则在圆心 `c` 处也 ≤ B」——`R` 在核 `‖(z−c)⁻¹‖ = R⁻¹`
与弧长因子 `‖deriv (circleMap c R) θ‖ = R` 之间精确相消，所以界不被 `R` 放大。
这是 Appendix B 围道移动论证中真正承担「把边界估计传进区域内部」的机制。 -/

/-- 圆周参数化的导数模：`‖deriv (circleMap c R) θ‖ = ‖(R : ℂ)‖`（因 `‖exp (θ*I)‖ = exp 0 = 1`，
`‖I‖ = 1`）。 -/
private lemma norm_deriv_circleMap (c : ℂ) (R θ : ℝ) :
    ‖deriv (circleMap c R) θ‖ = ‖(R : ℂ)‖ := by
  rw [deriv_circleMap, Complex.norm_mul, norm_I, mul_one]
  show ‖(0 : ℂ) + (R : ℂ) * cexp (↑θ * I)‖ = ‖(R : ℂ)‖
  rw [zero_add, Complex.norm_mul, norm_exp, show ((θ : ℂ) * I).re = (0 : ℝ) by simp,
    Real.exp_zero, mul_one]

/-- 圆周上的点到圆心的距离：`‖circleMap c R θ − c‖ = ‖(R : ℂ)‖`。 -/
private lemma norm_circleMap_sub_center (c : ℂ) (R θ : ℝ) :
    ‖circleMap c R θ - c‖ = ‖(R : ℂ)‖ := by
  show ‖(c + (R : ℂ) * cexp (↑θ * I)) - c‖ = ‖(R : ℂ)‖
  rw [add_sub_cancel_left, Complex.norm_mul, norm_exp,
    show ((θ : ℂ) * I).re = (0 : ℝ) by simp, Real.exp_zero, mul_one]

/-- 实数提升的模 `‖(R : ℂ)‖ = R`（`0 ≤ R`）。本 Mathlib 没有 `Complex.norm_ofReal`，
故经 `‖z‖ = (normSq z).sqrt` 的定义直接算。 -/
private lemma norm_coe_real_nonneg {R : ℝ} (hR : 0 ≤ R) : ‖(R : ℂ)‖ = R := by
  classical
  show (normSq (R : ℂ)).sqrt = R
  rw [Complex.normSq_apply]
  rw [show (R : ℂ).re = R by simp, show (R : ℂ).im = (0 : ℝ) by simp]
  rw [show R * R + 0 * 0 = R ^ 2 by ring]
  exact Real.sqrt_sq hR

/-- Cauchy 公式里标量的模：`‖(2 * (π : ℂ) * I : ℂ)‖ = 2 * π`。 -/
private lemma norm_two_pi_I : ‖((2 * (Real.pi : ℂ) * I : ℂ))‖ = (2 : ℝ) * Real.pi := by
  classical
  show (normSq (2 * (Real.pi : ℂ) * I)).sqrt = 2 * Real.pi
  rw [Complex.normSq_apply]
  rw [show (2 * (Real.pi : ℂ) * I).re = (0 : ℝ) by simp,
    show (2 * (Real.pi : ℂ) * I).im = 2 * Real.pi by simp]
  rw [show (0 : ℝ) * 0 + 2 * Real.pi * (2 * Real.pi) = (2 * Real.pi) ^ 2 by ring]
  exact Real.sqrt_sq (le_of_lt Real.two_pi_pos)

/-- **§2zZE(1) ML 估计**：圆周参数化上 `‖f‖ ≤ B` 蕴示
`‖∮ z in C(c,R), f z‖ ≤ B * ‖(R : ℂ)‖ * 2π`。 -/
theorem norm_circleIntegral_le (f : ℂ → ℂ) (c : ℂ) (R : ℝ) (B : ℝ)
    (hB : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi), ‖f (circleMap c R θ)‖ ≤ B) :
    ‖∮ (z : ℂ) in C(c, R), f z‖ ≤ B * ‖(R : ℂ)‖ * (2 * Real.pi) := by
  have h1 : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
      ‖deriv (circleMap c R) θ • f (circleMap c R θ)‖ ≤ B * ‖(R : ℂ)‖ := by
    intro θ hθ
    calc ‖deriv (circleMap c R) θ • f (circleMap c R θ)‖
        ≤ ‖deriv (circleMap c R) θ‖ * ‖f (circleMap c R θ)‖ := norm_smul_le _ _
      _ = ‖(R : ℂ)‖ * ‖f (circleMap c R θ)‖ := by
          rw [norm_deriv_circleMap c R θ]
      _ ≤ ‖(R : ℂ)‖ * B := mul_le_mul_of_nonneg_left (hB θ hθ) (norm_nonneg _)
      _ = B * ‖(R : ℂ)‖ := mul_comm _ _
  have hEq : (∮ (z : ℂ) in C(c, R), f z)
      = ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (circleMap c R) θ • f (circleMap c R θ) := rfl
  rw [hEq]
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
  rw [sub_zero, abs_of_nonneg (le_of_lt Real.two_pi_pos)] at h2
  exact h2

/-- **§2zZE(2) 圆周界 ⇒ 圆心界**：若 `f` 满足 Cauchy 表示
`∮ z in C(c,R), (z − c)⁻¹ • f z = (2πi) • f c`（§2zZD 对 `D31 N − tildeD31 N` 提供了它），
且圆周上 `‖f‖ ≤ B`，则 `‖f c‖ ≤ B`。`R` 与 `R⁻¹` 相消，故界不含 `R`。 -/
theorem norm_le_of_bound_circle {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : (0 : ℝ) < R) (B : ℝ)
    (hB : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi), ‖f (circleMap c R θ)‖ ≤ B)
    (hcauchy : ∮ (z : ℂ) in C(c, R), (z - c)⁻¹ • f z
      = (2 * (Real.pi : ℂ) * I : ℂ) • f c) :
    ‖f c‖ ≤ B := by
  classical
  have hRc : ‖(R : ℂ)‖ = R := norm_coe_real_nonneg hR.le
  have hsup : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
      ‖(circleMap c R θ - c)⁻¹ • f (circleMap c R θ)‖ ≤ ‖(R : ℂ)‖⁻¹ * B := by
    intro θ hθ
    calc ‖(circleMap c R θ - c)⁻¹ • f (circleMap c R θ)‖
        ≤ ‖(circleMap c R θ - c)⁻¹‖ * ‖f (circleMap c R θ)‖ := norm_smul_le _ _
      _ = ‖circleMap c R θ - c‖⁻¹ * ‖f (circleMap c R θ)‖ := by rw [norm_inv]
      _ = ‖(R : ℂ)‖⁻¹ * ‖f (circleMap c R θ)‖ := by
          rw [norm_circleMap_sub_center c R θ]
      _ ≤ ‖(R : ℂ)‖⁻¹ * B :=
          mul_le_mul_of_nonneg_left (hB θ hθ) (inv_nonneg.mpr (norm_nonneg _))
  have hml : ‖∮ (z : ℂ) in C(c, R), (z - c)⁻¹ • f z‖ ≤ (2 * Real.pi) * B := by
    have hthis := norm_circleIntegral_le (fun z => (z - c)⁻¹ • f z) c R _ hsup
    rw [hRc] at hthis
    have key : (R⁻¹ * B) * R * (2 * Real.pi) = (2 * Real.pi) * B := by
      calc (R⁻¹ * B) * R * (2 * Real.pi)
          = (R⁻¹ * R) * B * (2 * Real.pi) := by ring
        _ = 1 * B * (2 * Real.pi) := by field_simp [ne_of_gt hR]
        _ = (2 * Real.pi) * B := by ring
    rwa [key] at hthis
  have h2 : (2 * Real.pi) * ‖f c‖ ≤ (2 * Real.pi) * B :=
    calc (2 * Real.pi) * ‖f c‖ = ‖((2 * (Real.pi : ℂ) * I : ℂ))‖ * ‖f c‖ := by
          rw [norm_two_pi_I]
      _ = ‖((2 * (Real.pi : ℂ) * I : ℂ)) • f c‖ := (norm_smul _ _).symm
      _ = ‖∮ (z : ℂ) in C(c, R), (z - c)⁻¹ • f z‖ := congrArg norm hcauchy.symm
      _ ≤ (2 * Real.pi) * B := hml
  have hn : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := inv_nonneg.mpr (le_of_lt Real.two_pi_pos)
  have hle := mul_le_mul_of_nonneg_left h2 hn
  have hc1 : (2 * Real.pi)⁻¹ * ((2 * Real.pi) * ‖f c‖) = ‖f c‖ := by
    field_simp [ne_of_gt Real.two_pi_pos]
  have hc2 : (2 * Real.pi)⁻¹ * ((2 * Real.pi) * B) = B := by
    field_simp [ne_of_gt Real.two_pi_pos]
  rw [← hc1, ← hc2]
  exact hle

/-- **§2zZE(3)** 应用于 `D31 N − tildeD31 N`：只要差在圆盘 `closedBall c R ⊂ {Re > 2}`
的边界圆周上 ≤ B，圆心处也 ≤ B。这把 §2zY 的盒界往区域内部转移。 -/
theorem norm_D31_sub_tildeD31_le_of_bound_circle {N : ℕ} (hN : 1 < N)
    (hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ)) {c : ℂ} {R : ℝ} (hR : (0 : ℝ) < R)
    (hc : (2 : ℝ) < c.re - R) (B : ℝ)
    (hB : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
      ‖D31 N (circleMap c R θ) - tildeD31 N (circleMap c R θ)‖ ≤ B) :
    ‖D31 N c - tildeD31 N c‖ ≤ B :=
  norm_le_of_bound_circle (f := fun z => D31 N z - tildeD31 N z) hR B hB
    (circleIntegral_D31_sub_tildeD31 hN hZ hR hc)

#print axioms norm_deriv_circleMap
#print axioms norm_circleMap_sub_center
#print axioms norm_coe_real_nonneg
#print axioms norm_two_pi_I
#print axioms norm_circleIntegral_le
#print axioms norm_le_of_bound_circle
#print axioms norm_D31_sub_tildeD31_le_of_bound_circle

/-! ### §2zZF：`D31 N` 在半平面 `{Re s ≥ 2}` 内的指数衰减

围道右移时，右侧竖边上的贡献由 Perron 和本身的衰减控制。`D31 N` 是 Dirichlet 型有限和
`∑ p ∈ D31Idx N, D31Coeff N p * (1/(p.1+p.2)) ^ s`，而 `D31Idx N ⊆ Icc 1 _ × Icc 1 _`，
故每个底数 `1/(p.1+p.2) ≤ 1/2 < 1`，于是 `‖(1/(p.1+p.2))^s‖ = exp (s.re · log(1/(p.1+p.2)))`
关于 `s.re` **指数衰减**。本节把这件事严格化，得到只依赖系数 ℓ¹ 范数的界；
它是后续把 §2zZE 的转移原理用于「右移后的围道」时的必要输入。 -/

/-- **§2zZF(1)** Perron 单项的模（无条件）：`‖perronNum y s‖ = exp (s.re · log y)`。
关键点是指数 `s · (log y : ℂ)` 的实部等于 `s.re · log y`，因为 `(log y : ℂ)` 是实数。 -/
theorem perronNum_norm_eq (y : ℝ) (s : ℂ) :
    ‖perronNum y s‖ = Real.exp (s.re * Real.log y) := by
  have h : perronNum y s = Complex.exp (s * (Real.log y : ℂ)) := rfl
  rw [h, norm_exp, Complex.mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]

/-- `D31Idx N` 的下标满足 `2 ≤ p.1 + p.2`（两个坐标各自 ≥ 1）。 -/
private lemma D31Idx_add_ge_two (N : ℕ) (p : ℕ × ℕ) (hp : p ∈ D31Idx N) :
    (2 : ℕ) ≤ p.1 + p.2 := by
  have hp' := Finset.mem_product.mp hp
  have h1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hp'.1).1
  have h2 : 1 ≤ p.2 := (Finset.mem_Icc.mp hp'.2).1
  omega

/-- **§2zZF(2)** 每个 Perron 单项在半平面 `{Re s ≥ 2}` 内被 `exp (s.re · log (1/2))` 控制。 -/
private lemma norm_perronNum_halfPlane {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ D31Idx N) {s : ℂ}
    (hs : (0 : ℝ) ≤ s.re) :
    ‖perronNum (1 / ((p.1 + p.2 : ℕ) : ℝ)) s‖ ≤ Real.exp (s.re * Real.log ((1 : ℝ) / 2)) := by
  classical
  have hpos : (0 : ℝ) < (p.1 + p.2 : ℕ) := D31_index_pos N p hp
  have hy : (0 : ℝ) < 1 / ((p.1 + p.2 : ℕ) : ℝ) := by positivity
  have hy2 : (1 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ) ≤ (1 : ℝ) / 2 := by
    rw [one_div, one_div]
    gcongr
    exact_mod_cast D31Idx_add_ge_two N p hp
  rw [perronNum_norm_eq]
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hs)
  exact Real.log_le_log hy hy2

/-- **§2zZF(3)** `D31 N` 在半平面 `{Re s ≥ 2}` 内的衰减界：
`‖D31 N s‖ ≤ exp (s.re · log (1/2)) · ∑ p, ‖D31Coeff N p‖`。右边关于 `s.re` 指数衰减，
与 `N` 的依赖只通过系数的 ℓ¹ 范数进来。 -/
theorem norm_D31_le_exp_decay_mul_sum_coeff (N : ℕ) (s : ℂ) (hs : (2 : ℝ) ≤ s.re) :
    ‖D31 N s‖ ≤ Real.exp (s.re * Real.log ((1 : ℝ) / 2))
      * ∑ p ∈ D31Idx N, ‖D31Coeff N p‖ := by
  classical
  have hs0 : (0 : ℝ) ≤ s.re := by linarith
  rw [D31_eq_perron_series]
  have h1 : ‖∑ p ∈ D31Idx N,
      D31Coeff N p * perronNum (1 / ((p.1 + p.2 : ℕ) : ℝ)) s‖
      ≤ ∑ p ∈ D31Idx N,
        ‖D31Coeff N p * perronNum (1 / ((p.1 + p.2 : ℕ) : ℝ)) s‖ :=
    norm_sum_le _ _
  have h2 : (∑ p ∈ D31Idx N,
      ‖D31Coeff N p * perronNum (1 / ((p.1 + p.2 : ℕ) : ℝ)) s‖)
      ≤ ∑ p ∈ D31Idx N,
        ‖D31Coeff N p‖ * Real.exp (s.re * Real.log ((1 : ℝ) / 2)) :=
    Finset.sum_le_sum fun p hp =>
      (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (norm_perronNum_halfPlane hp hs0) (norm_nonneg _))
  have h3 : (∑ p ∈ D31Idx N,
      ‖D31Coeff N p‖ * Real.exp (s.re * Real.log ((1 : ℝ) / 2)))
      = (∑ p ∈ D31Idx N, ‖D31Coeff N p‖) * Real.exp (s.re * Real.log ((1 : ℝ) / 2)) :=
    (Finset.sum_mul _ _ _).symm
  rw [h3, mul_comm] at h2
  exact le_trans h1 h2

/-- **§2zZF(4)** 具体化：在 `{Re s ≥ 2}` 内 `exp (s.re · log (1/2)) ≤ 1/4`，故
`‖D31 N s‖ ≤ (1/4) · ∑ p, ‖D31Coeff N p‖`。 -/
theorem norm_D31_le_quarter_mul_sum_coeff (N : ℕ) (s : ℂ) (hs : (2 : ℝ) ≤ s.re) :
    ‖D31 N s‖ ≤ ((1 : ℝ) / 4) * ∑ p ∈ D31Idx N, ‖D31Coeff N p‖ := by
  classical
  refine (norm_D31_le_exp_decay_mul_sum_coeff N s hs).trans ?_
  have hsum : (0 : ℝ) ≤ ∑ p ∈ D31Idx N, ‖D31Coeff N p‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine mul_le_mul_of_nonneg_right ?_ hsum
  have hlog : Real.log ((1 : ℝ) / 4) = 2 * Real.log ((1 : ℝ) / 2) := by
    rw [show ((1 : ℝ) / 4) = ((1 : ℝ) / 2) * ((1 : ℝ) / 2) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), ← two_mul]
  have hneg : Real.log ((1 : ℝ) / 2) ≤ 0 :=
    Real.log_nonpos (by norm_num) (by norm_num)
  have h1 : Real.exp (s.re * Real.log ((1 : ℝ) / 2))
      ≤ Real.exp (2 * Real.log ((1 : ℝ) / 2)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hs hneg)
  have h2 : Real.exp (2 * Real.log ((1 : ℝ) / 2)) = (1 : ℝ) / 4 := by
    rw [← hlog, Real.exp_log (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)]
  rw [← h2]
  exact h1

#print axioms perronNum_norm_eq
#print axioms D31Idx_add_ge_two
#print axioms norm_perronNum_halfPlane
#print axioms norm_D31_le_exp_decay_mul_sum_coeff
#print axioms norm_D31_le_quarter_mul_sum_coeff

/-! ### §2zZG：围道半径无关性与「边界界 ⇒ 内部界」的传播

§2zZD 的 Cauchy 表示对**任何**满足 `closedBall c R ⊂ {Re > 2}` 的圆都成立，因此右边界面上
的估计可以沿半径自由搬动（不产生留数项）；配合 §2zZE 的转移原理，得到「圆周界 ⟹ 圆心界」
在**整个半平面**内的版本。这正是围道移动论证的形状：把竖线上的盒界推进到区域内部。 -/

/-- **§2zZG(1) 围道半径无关性**：只要两个圆盘都落在极点自由半平面 `{Re > 2}` 内，
差的 Cauchy 围道积分与半径无关（两者都等于 `(2πi) • (D31 N c − tildeD31 N c)`）。 -/
theorem circleIntegral_D31_sub_tildeD31_independent_of_radius {N : ℕ} (hN : 1 < N)
    (hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ)) {c : ℂ} {R₁ R₂ : ℝ}
    (hR₁ : (0 : ℝ) < R₁) (hR₂ : (0 : ℝ) < R₂)
    (hc₁ : (2 : ℝ) < c.re - R₁) (hc₂ : (2 : ℝ) < c.re - R₂) :
    ∮ (z : ℂ) in C(c, R₁), (z - c)⁻¹ • (D31 N z - tildeD31 N z)
      = ∮ (z : ℂ) in C(c, R₂), (z - c)⁻¹ • (D31 N z - tildeD31 N z) := by
  rw [circleIntegral_D31_sub_tildeD31 hN hZ hR₁ hc₁,
    circleIntegral_D31_sub_tildeD31 hN hZ hR₂ hc₂]

/-- **§2zZG(2) 半平面内的传播**：若差在每个「与边界 `{Re = 2}` 相切」的圆周上 ≤ B
（半径取 `(c.re − 2)/2`），则差在整个半平面 `{Re > 2}` 内 ≤ B。 -/
theorem norm_D31_sub_tildeD31_le_of_bound_circles_of_re_gt_two {N : ℕ} (hN : 1 < N)
    (hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ)) (B : ℝ)
    (hB : ∀ (c : ℂ) (hc : (2 : ℝ) < c.re) (θ : ℝ), θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi) →
        ‖D31 N (circleMap c ((c.re - (2 : ℝ)) / 2) θ)
          - tildeD31 N (circleMap c ((c.re - (2 : ℝ)) / 2) θ)‖ ≤ B)
    {s : ℂ} (hs : (2 : ℝ) < s.re) :
    ‖D31 N s - tildeD31 N s‖ ≤ B := by
  classical
  have hR : (0 : ℝ) < (s.re - (2 : ℝ)) / 2 := by linarith
  have hc : (2 : ℝ) < s.re - (s.re - (2 : ℝ)) / 2 := by
    have h : s.re - (s.re - (2 : ℝ)) / 2 = (s.re + (2 : ℝ)) / 2 := by ring
    rw [h]; linarith
  refine norm_D31_sub_tildeD31_le_of_bound_circle hN hZ hR hc B ?_
  exact hB s hs

/-- **§2zZG(3) 纸面竖线版本**：中心在纸面线 `2 + perronEps N / 2 + t·I`、半径
`perronEps N / 4` 的圆周界 ⟹ 纸面线点上的界。这是 §2zY 的盒界要接上的目标形状。 -/
theorem norm_D31_sub_tildeD31_paperLine_le_of_circle_bound {N : ℕ} (hN : 1 < N)
    (hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ)) (hε : (0 : ℝ) < perronEps N) (B : ℝ)
    (hB : ∀ (t θ : ℝ), θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi) →
        ‖D31 N (circleMap ((2 + perronEps N / 2 : ℝ) + t * I) (perronEps N / 4) θ)
          - tildeD31 N (circleMap ((2 + perronEps N / 2 : ℝ) + t * I) (perronEps N / 4) θ)‖ ≤ B)
    (t : ℝ) :
    ‖D31 N ((2 + perronEps N / 2 : ℝ) + t * I)
      - tildeD31 N ((2 + perronEps N / 2 : ℝ) + t * I)‖ ≤ B := by
  classical
  refine norm_D31_sub_tildeD31_le_of_bound_circle hN hZ (by linarith [hε]) ?_ B
    (fun θ hθ => hB t θ hθ)
  have h : ((2 + perronEps N / 2 : ℝ) + t * I : ℂ).re - perronEps N / 4
      = (2 : ℝ) + perronEps N / 4 := by
    rw [paperLine_re]; ring
  rw [h]; linarith [hε]

#print axioms circleIntegral_D31_sub_tildeD31_independent_of_radius
#print axioms norm_D31_sub_tildeD31_le_of_bound_circles_of_re_gt_two
#print axioms norm_D31_sub_tildeD31_paperLine_le_of_circle_bound

/-! ### §2zZH：把公理替换成「圆周形式的幂次估计」

§2zX/§2zW 已把 `Vmin_31_perron_axiom` 的结论归约到纸面竖线上的点态幂次界
`paperLineD31DiffPow A`（`A > 11/2`）。本节用 §2zZG(3) 把它进一步归约到**圆周形式**的估计
`circleD31DiffPow A`——即围道移动论证真正会产出的形状（移动后的围道上得到界）。
于是：临界带假设（公理本身也需要的 `hZ`）+ 圆周幂次界 ⟹ 公理的结论，
`Vmin_31_perron_axiom` 在此不再被引用。 -/

/-- **§2zZH(1)** 圆周形式的幂次假设：纸面线点为中心、半径 `perronEps N / 4` 的整个圆周上，
差 `D31 N − tildeD31 N` 一致 ≤ `N^(-A)`。 -/
noncomputable def circleD31DiffPow (A : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ (t θ : ℝ), θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi) →
      ‖D31 N (circleMap ((2 + perronEps N / 2 : ℝ) + t * I) (perronEps N / 4) θ)
        - tildeD31 N (circleMap ((2 + perronEps N / 2 : ℝ) + t * I) (perronEps N / 4) θ)‖
        ≤ (N : ℝ) ^ (-A)

/-- **§2zZH(2)** 圆周幂次界（`A > 11/2`）+ 临界带假设 ⟹ 公理的结论。
证明完全不引用 `Vmin_31_perron_axiom`：先用 §2zZG(3) 把圆周界转到纸面线上，
再交给 §2zW(3)。 -/
theorem Vmin_31_perron_of_circleD31DiffPow (hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ))
    {A : ℝ} (hA : (11 / 2 : ℝ) < A) (h : circleD31DiffPow A) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  classical
  refine Vmin_31_perron_of_pow_rate hA ?_
  unfold paperLineD31DiffPow
  filter_upwards [h, eventually_perronEps_pos, eventually_ge_atTop 2] with N hC hε hN2 t
  exact norm_D31_sub_tildeD31_paperLine_le_of_circle_bound (by omega) hZ hε _ hC t

#print axioms circleD31DiffPow
#print axioms Vmin_31_perron_of_circleD31DiffPow

/-! ### §2zZI：Cauchy 定理（圆盘版）与「移动围道不改变积分」

§2zZG(1) 只能对**同一圆心**改变半径。本节给出真正的围道移动不变性：差
`D31 N − tildeD31 N` 在半平面 `{Re > 2}` 内全纯，故它在**任意**落在该半平面内的圆盘边界上的
围道积分都是 **0**；于是两个不同圆心、不同半径的围道积分也相等。
这是 Appendix B 中「把围道从一条竖线推到另一条竖线，途中不产生新的留数项」的形式化对应物。

证明不需要新的分析：把 `f` 写成 `(z − c)⁻¹ • ((z − c) • f z)`，对 `g := (z − c) • f z`
用 §2zZD 同款 Cauchy 表示；`g c = 0`，所以积分为 0。圆周上 `z ≠ c`（`‖z − c‖ = R > 0`）
保证 `(z − c)⁻¹ • ((z − c) • f z) = f z`。 -/

/-- **§2zZI(1)** 通用 Cauchy 表示（圆盘内在极点外全纯、闭球上连续）。 -/
theorem circleIntegral_sub_center_inv_smul_eq (f : ℂ → ℂ) (c : ℂ) {R : ℝ}
    (hR : (0 : ℝ) < R)
    (hf : ∀ z ∈ Metric.ball c R, DifferentiableAt ℂ f z)
    (hfc : ContinuousOn f (Metric.closedBall c R)) :
    ∮ (z : ℂ) in C(c, R), (z - c)⁻¹ • f z = (2 * (Real.pi : ℂ) * I : ℂ) • f c :=
  Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable
    (E := ℂ) hR (Set.countable_empty : Set.Countable (∅ : Set ℂ)) hfc
    (fun z hz => hf z hz.1)

/-- 几何：`2 < c.re − R` 蕴示闭球 `closedBall c R` 整块落在半平面 `{Re > 2}` 内。 -/
private lemma re_gt_two_of_closedBall (c : ℂ) {R : ℝ} (_hR : (0 : ℝ) ≤ R)
    (hc : (2 : ℝ) < c.re - R) {w : ℂ} (hw : w ∈ Metric.closedBall c R) :
    (2 : ℝ) < w.re := by
  have h1 : ‖w - c‖ ≤ R := by
    have := Metric.mem_closedBall.mp hw
    rwa [dist_eq_norm] at this
  have hnr : |(w - c).re| ≤ ‖w - c‖ := Complex.abs_re_le_norm (w - c)
  have hsplit := abs_le.mp (hnr.trans h1)
  rw [show (w - c).re = w.re - c.re from by simp] at hsplit
  linarith [hc, hsplit.1, hsplit.2]

/-- **§2zZI(2) Cauchy 定理（圆盘版）**：`f` 在开球内全纯、闭球上连续 ⟹
`∮ z in C(c,R), f z = 0`。 -/
theorem circleIntegral_eq_zero_of_holomorphic_on_ball (f : ℂ → ℂ) (c : ℂ) {R : ℝ}
    (hR : (0 : ℝ) < R)
    (hf : ∀ z ∈ Metric.ball c R, DifferentiableAt ℂ f z)
    (hfc : ContinuousOn f (Metric.closedBall c R)) :
    ∮ (z : ℂ) in C(c, R), f z = 0 := by
  classical
  have hRc : ‖(R : ℂ)‖ = R := norm_coe_real_nonneg hR.le
  have hne : ∀ θ : ℝ, circleMap c R θ - c ≠ 0 := by
    intro θ hh
    rw [← norm_eq_zero] at hh
    rw [norm_circleMap_sub_center, hRc] at hh
    exact ne_of_gt hR hh
  have hpt : ∀ θ : ℝ,
      deriv (circleMap c R) θ • ((circleMap c R θ - c)⁻¹ • ((circleMap c R θ - c) • f (circleMap c R θ)))
        = deriv (circleMap c R) θ • f (circleMap c R θ) := by
    intro θ
    rw [inv_smul_smul₀ (hne θ)]
  have hgc : ContinuousOn (fun z => (z - c) • f z) (Metric.closedBall c R) := by
    have heq : (fun z : ℂ => (z - c) • f z) = (fun z : ℂ => (z - c) * f z) := by
      funext z
      rw [smul_eq_mul]
    rw [heq]
    exact (continuousOn_id.sub continuousOn_const).mul hfc
  have hgd : ∀ z ∈ Metric.ball c R, DifferentiableAt ℂ (fun z => (z - c) • f z) z := by
    intro z hz
    have heq : (fun w : ℂ => (w - c) • f w) = (fun w : ℂ => (w - c) * f w) := by
      funext w
      rw [smul_eq_mul]
    rw [heq]
    exact DifferentiableAt.mul (DifferentiableAt.sub differentiableAt_id (differentiableAt_const c))
      (hf z hz)
  have h1 := circleIntegral_sub_center_inv_smul_eq (fun w => (w - c) • f w) c hR hgd hgc
  have h2 : ∮ (z : ℂ) in C(c, R), (z - c)⁻¹ • ((z - c) • f z) = ∮ (z : ℂ) in C(c, R), f z := by
    show ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap c R) θ •
          ((circleMap c R θ - c)⁻¹ • ((circleMap c R θ - c) • f (circleMap c R θ)))
      = ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (circleMap c R) θ • f (circleMap c R θ)
    refine intervalIntegral.integral_congr ?_
    exact fun θ _ => hpt θ
  rw [h2] at h1
  have h3 : (2 * (Real.pi : ℂ) * I : ℂ) • ((fun w : ℂ => (w - c) • f w) c) = 0 := by
    show (2 * (Real.pi : ℂ) * I : ℂ) • ((c - c) • f c) = 0
    rw [sub_self, zero_smul, smul_zero]
  exact h1.trans h3

/-- **§2zZI(3)** 差 `D31 N − tildeD31 N` 在极点自由半平面内任一圆盘边界上的围道积分为 0。 -/
theorem circleIntegral_D31_sub_tildeD31_eq_zero {N : ℕ} (hN : 1 < N)
    (hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ)) {c : ℂ} {R : ℝ} (hR : (0 : ℝ) < R)
    (hc : (2 : ℝ) < c.re - R) :
    ∮ (z : ℂ) in C(c, R), (D31 N z - tildeD31 N z) = 0 := by
  classical
  refine circleIntegral_eq_zero_of_holomorphic_on_ball (fun z => D31 N z - tildeD31 N z) c hR ?_ ?_
  · intro z hz
    exact differentiableAt_D31_sub_tildeD31_of_re_gt_two hN hZ
      (re_gt_two_of_closedBall c hR.le hc (Metric.ball_subset_closedBall hz))
  · refine ContinuousOn.mono (continuousOn_D31_sub_tildeD31_halfPlane hN hZ) ?_
    intro w hw
    exact re_gt_two_of_closedBall c hR.le hc hw

/-- **§2zZI(4) 围道移动不变性**：两个圆盘（可不同圆心、不同半径）只要都落在
`{Re > 2}` 内，差的围道积分相等（都等于 0）。 -/
theorem circleIntegral_D31_sub_tildeD31_congr {N : ℕ} (hN : 1 < N)
    (hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ)) {c₁ c₂ : ℂ} {R₁ R₂ : ℝ}
    (hR₁ : (0 : ℝ) < R₁) (hR₂ : (0 : ℝ) < R₂)
    (hc₁ : (2 : ℝ) < c₁.re - R₁) (hc₂ : (2 : ℝ) < c₂.re - R₂) :
    ∮ (z : ℂ) in C(c₁, R₁), (D31 N z - tildeD31 N z)
      = ∮ (z : ℂ) in C(c₂, R₂), (D31 N z - tildeD31 N z) := by
  rw [circleIntegral_D31_sub_tildeD31_eq_zero hN hZ hR₁ hc₁,
    circleIntegral_D31_sub_tildeD31_eq_zero hN hZ hR₂ hc₂]

#print axioms circleIntegral_sub_center_inv_smul_eq
#print axioms re_gt_two_of_closedBall
#print axioms circleIntegral_eq_zero_of_holomorphic_on_ball
#print axioms circleIntegral_D31_sub_tildeD31_eq_zero
#print axioms circleIntegral_D31_sub_tildeD31_congr

/-! ### §2zZJ：速率记账与「把缺口拆成两条可分别陈述的估计」

§2zZH 说明：只要 `circleD31DiffPow A`（`A > 11/2`）成立，公理的陈述就可在**不使用公理**的
前提下被证出。本节把这条假设做成可用的接口：

* (1)(2) 圆盘上的实部下界与 `D31` 的圆周版本衰减（§2zZF 的圆周化）；
* (3) 速率单调性：`A ≤ A'` 时 `circleD31DiffPow A' → circleD31DiffPow A`；
* (4) 抽象误差函数接口 `circleD31DiffPow_of_bound`：给出 `E N` 并同时控制「圆周 sup ≤ E N」
  与「E N ≤ N^{-A}」即可；
* (5) **拆分**：把 `E N` 的具体来源写成两条独立的估计——`D31` 侧（由 §2zZF 化为系数 ℓ¹ 范数）
  与 `tildeD31` 侧（留数侧），各自 ≤ `F N`，再由 `2 * F N ≤ N^{-A}` 合成；
* (6) 主接口 `Vmin_31_perron_of_circle_bound`：(5) + §2zZH ⟹ 公理陈述，全程不引用公理。

诚实性说明：本节不证 (5) 里的任何一条估计。`D31` 侧化为 `∑ ‖D31Coeff N p‖` 的增长控制，
`tildeD31` 侧化为留数侧本身的幂次衰减；论文的硬分析内容正在这里。
`Vmin_31_perron_axiom` 原样保留。 -/

/-- 圆盘上的点实部不小于 `c.re − R`。 -/
private lemma re_circleMap_ge_sub (c : ℂ) {R : ℝ} (hR : (0 : ℝ) ≤ R) (θ : ℝ) :
    c.re - R ≤ (circleMap c R θ).re := by
  have h1 : ‖circleMap 0 R θ‖ = R := by
    have h := norm_circleMap_sub_center (0 : ℂ) R θ
    rw [sub_zero, norm_coe_real_nonneg hR] at h
    exact h
  have h2 : circleMap c R θ = c + circleMap 0 R θ := by
    show c + (R : ℂ) * cexp (↑θ * I) = c + (0 + (R : ℂ) * cexp (↑θ * I))
    rw [zero_add]
  rw [h2, Complex.add_re]
  have h3 := abs_le.mp ((Complex.abs_re_le_norm (circleMap 0 R θ)).trans (le_of_eq h1))
  linarith

/-- **§2zZJ(2)** §2zZF 的圆周版本：只要闭球落在 `{Re ≥ 2}` 内，`D31 N` 在圆周上就有
`(1/4) · ‖D31Coeff N‖₁` 的一致上界。 -/
theorem norm_D31_circle_le_quarter_mul_sum_coeff (N : ℕ) {c : ℂ} {R : ℝ}
    (hR : (0 : ℝ) ≤ R) (hc : (2 : ℝ) ≤ c.re - R) (θ : ℝ) :
    ‖D31 N (circleMap c R θ)‖ ≤ ((1 : ℝ) / 4) * ∑ p ∈ D31Idx N, ‖D31Coeff N p‖ :=
  norm_D31_le_quarter_mul_sum_coeff N (circleMap c R θ)
    (le_trans hc (re_circleMap_ge_sub c hR θ))

/-- **§2zZJ(3)** 速率单调性。 -/
theorem circleD31DiffPow.mono {A A' : ℝ} (h : A ≤ A') (hd : circleD31DiffPow A') :
    circleD31DiffPow A := by
  classical
  unfold circleD31DiffPow
  filter_upwards [hd, eventually_ge_atTop 1] with N hN hN1 t θ hθ
  refine le_trans (hN t θ hθ) ?_
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (neg_le_neg h)

/-- **§2zZJ(4)** 抽象误差函数接口。 -/
theorem circleD31DiffPow_of_bound {A : ℝ} (E : ℕ → ℝ)
    (hE : ∀ᶠ N : ℕ in atTop, ∀ (t θ : ℝ), θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi) →
        ‖D31 N (circleMap ((2 + perronEps N / 2 : ℝ) + t * I) (perronEps N / 4) θ)
          - tildeD31 N (circleMap ((2 + perronEps N / 2 : ℝ) + t * I) (perronEps N / 4) θ)‖
          ≤ E N)
    (hA : ∀ᶠ N : ℕ in atTop, E N ≤ (N : ℝ) ^ (-A)) : circleD31DiffPow A := by
  classical
  unfold circleD31DiffPow
  filter_upwards [hE, hA] with N h1 h2 t θ hθ
  exact (h1 t θ hθ).trans h2

/-- **§2zZJ(5)** 拆分：`D31` 侧与 `tildeD31` 侧各被 `F N` 控制，且 `2 * F N ≤ N^{-A}`。 -/
theorem circleD31DiffPow_of_coeff_sum_and_tilde_le {A : ℝ} (F : ℕ → ℝ)
    (hF : ∀ᶠ N : ℕ in atTop, (2 : ℝ) * F N ≤ (N : ℝ) ^ (-A))
    (hD : ∀ᶠ N : ℕ in atTop,
        ((1 : ℝ) / 4) * ∑ p ∈ D31Idx N, ‖D31Coeff N p‖ ≤ F N)
    (hT : ∀ᶠ N : ℕ in atTop, ∀ (t θ : ℝ), θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi) →
        ‖tildeD31 N (circleMap ((2 + perronEps N / 2 : ℝ) + t * I) (perronEps N / 4) θ)‖ ≤ F N) :
    circleD31DiffPow A := by
  classical
  unfold circleD31DiffPow
  filter_upwards [hF, hD, hT, eventually_perronEps_pos] with N h1 h2 h3 hε t θ hθ
  have hd : ‖D31 N (circleMap ((2 + perronEps N / 2 : ℝ) + t * I) (perronEps N / 4) θ)‖ ≤ F N :=
    (norm_D31_circle_le_quarter_mul_sum_coeff N (by linarith [hε])
      (by rw [paperLine_re N t]; linarith [hε]) θ).trans h2
  have ht := h3 t θ hθ
  refine le_trans (norm_sub_le _ _) ?_
  refine le_trans (add_le_add hd ht) ?_
  linarith [h1]

/-- **§2zZJ(6) 主接口**：圆周上的幂次估计（经由 (5) 的两条分量估计）直接给出公理的陈述，
全程不使用 `Vmin_31_perron_axiom`。 -/
theorem Vmin_31_perron_of_circle_bound {A : ℝ} (hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ))
    (hA : (11 / 2 : ℝ) < A) {F : ℕ → ℝ}
    (hF : ∀ᶠ N : ℕ in atTop, (2 : ℝ) * F N ≤ (N : ℝ) ^ (-A))
    (hD : ∀ᶠ N : ℕ in atTop,
        ((1 : ℝ) / 4) * ∑ p ∈ D31Idx N, ‖D31Coeff N p‖ ≤ F N)
    (hT : ∀ᶠ N : ℕ in atTop, ∀ (t θ : ℝ), θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi) →
        ‖tildeD31 N (circleMap ((2 + perronEps N / 2 : ℝ) + t * I) (perronEps N / 4) θ)‖ ≤ F N) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_of_circleD31DiffPow hZ hA
    (circleD31DiffPow_of_coeff_sum_and_tilde_le F hF hD hT)

#print axioms re_circleMap_ge_sub
#print axioms norm_D31_circle_le_quarter_mul_sum_coeff
#print axioms Goldbach.TypeIReduction.T31h.circleD31DiffPow.mono
#print axioms circleD31DiffPow_of_bound
#print axioms circleD31DiffPow_of_coeff_sum_and_tilde_le
#print axioms Vmin_31_perron_of_circle_bound

/-! ### §2zZK：把目标从「圆周 sup」放宽到「竖带逐点」，并把消除目标压成一个存在性命题

§2zZJ(6) 的接口要求圆周上的 sup。圆周只是 `{Re > 2}` 内的一维集合，所以更强的假设
——**整条竖带** `{2 ≤ Re ≤ 2 + perronEps N}` 上的逐点估计——自然就够了。本节把它写成
`circleD31DiffPow_of_strip_le`，于是「消除公理」被压缩成一条存在性命题
`∃ A > 11/2, circleD31DiffPow A`（或它的竖带版本），这就是 §2zZH/§2zZJ/§2zZK 三步共同指向的
靶心；`Vmin_31_perron_of_exists_circleD31DiffPow` 说明：一旦该存在性命题被证出，
`Vmin_31_perron_axiom` 的陈述就在不使用它的情况下成立。

诚实性说明：本节不证该存在性命题，它等价于论文的硬分析内容；公理继续保留。 -/

/-- 圆周上的点实部落在 `[c.re − R, c.re + R]` 内。 -/
private lemma abs_re_circleMap_sub_le (c : ℂ) {R : ℝ} (hR : (0 : ℝ) ≤ R) (θ : ℝ) :
    |(circleMap c R θ).re - c.re| ≤ R := by
  have h1 : ‖circleMap 0 R θ‖ = R := by
    have h := norm_circleMap_sub_center (0 : ℂ) R θ
    rw [sub_zero, norm_coe_real_nonneg hR] at h
    exact h
  have h2 : circleMap c R θ = c + circleMap 0 R θ := by
    show c + (R : ℂ) * cexp (↑θ * I) = c + (0 + (R : ℂ) * cexp (↑θ * I))
    rw [zero_add]
  rw [h2, Complex.add_re, add_sub_cancel_left]
  exact (Complex.abs_re_le_norm _).trans (le_of_eq h1)

private lemma re_circleMap_mem_Icc (c : ℂ) {R : ℝ} (hR : (0 : ℝ) ≤ R) (θ : ℝ) :
    (circleMap c R θ).re ∈ Set.Icc (c.re - R) (c.re + R) := by
  obtain ⟨h1, h2⟩ := abs_le.mp (abs_re_circleMap_sub_le c hR θ)
  exact ⟨by linarith, by linarith⟩

/-- **§2zZK(1)** 竖带逐点估计 ⟹ 圆周幂次估计。 -/
theorem circleD31DiffPow_of_strip_le {A : ℝ}
    (h : ∀ᶠ N : ℕ in atTop, ∀ s : ℂ, (2 : ℝ) ≤ s.re →
        s.re ≤ (2 : ℝ) + perronEps N →
        ‖D31 N s - tildeD31 N s‖ ≤ (N : ℝ) ^ (-A)) : circleD31DiffPow A := by
  classical
  unfold circleD31DiffPow
  filter_upwards [h, eventually_perronEps_pos] with N hN hε t θ _
  have hc : (((2 + perronEps N / 2 : ℝ) + t * I : ℂ)).re = (2 : ℝ) + perronEps N / 2 :=
    paperLine_re N t
  have hre := re_circleMap_mem_Icc ((2 + perronEps N / 2 : ℝ) + t * I)
    (R := perronEps N / 4) (by linarith [hε]) θ
  rw [hc] at hre
  refine hN _ ?_ ?_
  · linarith [hre.1, hε]
  · linarith [hre.2, hε]

/-- **§2zZK(2)** 竖带版本直接给出公理的陈述（不使用公理）。 -/
theorem Vmin_31_perron_of_strip_le {A : ℝ} (hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ))
    (hA : (11 / 2 : ℝ) < A)
    (h : ∀ᶠ N : ℕ in atTop, ∀ s : ℂ, (2 : ℝ) ≤ s.re →
        s.re ≤ (2 : ℝ) + perronEps N →
        ‖D31 N s - tildeD31 N s‖ ≤ (N : ℝ) ^ (-A)) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_of_circleD31DiffPow hZ hA (circleD31DiffPow_of_strip_le h)

/-- **§2zZK(3) 消除靶心**：只要存在某个 `A > 11/2` 使 `circleD31DiffPow A` 成立，
`Vmin_31_perron_axiom` 的陈述就不再需要该公理。这是 §2zZE–§2zZK 全部构造汇聚成的单一目标。 -/
theorem Vmin_31_perron_of_exists_circleD31DiffPow (hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ))
    (h : ∃ A : ℝ, (11 / 2 : ℝ) < A ∧ circleD31DiffPow A) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  classical
  obtain ⟨A, hA, hD⟩ := h
  exact Vmin_31_perron_of_circleD31DiffPow hZ hA hD

#print axioms abs_re_circleMap_sub_le
#print axioms re_circleMap_mem_Icc
#print axioms circleD31DiffPow_of_strip_le
#print axioms Vmin_31_perron_of_strip_le
#print axioms Vmin_31_perron_of_exists_circleD31DiffPow

/-! ### §2zZL：极点位置假设其实**是定理**——把 §2zZE–§2zZK 全链条的 `hZ` 参数消掉

§2zZD 起，本文件每一条围道引理都带着一个形如
`hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ)` 的参数，看起来像「需要 RH 级别输入」。
**它不是假设。** `zetaZeros` 在 `Chapter18_PoleCancellation.lean:50` 被定义为
方框 `{−1 ≤ Re ≤ 2, |Im| ≤ zetaTruncRadius}` 内的 ζ 零点集，而 `ZetaZeros.lean` 已经证明
`zetaZerosUpTo_subset_strip : ∀ ρ ∈ zetaZerosUpTo T, 0 < ρ.re ∧ ρ.re < 1`：
框内没有平凡零点（平凡零点是 `−2, −4, …`，全在 `Re ≤ −2`，落在框外），
且 `Re ≤ 0`、`Re = 1`、`Re > 1` 三处由经典无零点区排除。
于是本节的 `_hc` 版本把 `hZ` 变成内部证明，整条阶梯只剩**一条**外部假设。

结果形式（`Vmin_31_perron_of_exists_circleD31DiffPow_hc`）：

```
(∃ A : ℝ, (11/2 : ℝ) < A ∧ circleD31DiffPow A)
  ⟹ Tendsto (fun N => ‖VminComp (majorArcs N) N 3 1 − R1 N‖ / (N / logN N)) atTop (nhds 0)
```

右端与 `Chapter19_ZeroResidual.lean:644` 的 `Vmin_31_perron_axiom` 类型逐字相同，
而证明里不出现该公理。换言之：**要消除公理，只剩证出左端的存在性命题**，
不再需要任何额外的解析数论输入（极点位置已经内建为定理）。

诚实性说明：本节不改变「左端未证」这一事实，也不删改公理；它只是把公理的依赖面
从「极点位置 + 围道估计」压缩到「围道估计」一条。 -/

/-- **§2zZL(1)** `hZ` 是定理：截断零点集落在开临界带内。 -/
theorem hZ_zetaZeros : ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ) := fun ρ hρ =>
  (Goldbach.zetaZerosUpTo_subset_strip zetaTruncRadius ρ hρ).2.le

/-- §2zZD 的无 `hZ` 版本。 -/
theorem circleIntegral_D31_sub_tildeD31_hc {N : ℕ} (hN : 1 < N) {c : ℂ} {R : ℝ}
    (hR : (0 : ℝ) < R) (hc : (2 : ℝ) < c.re - R) :
    ∮ (z : ℂ) in C(c, R), (z - c)⁻¹ • (D31 N z - tildeD31 N z)
      = (2 * (Real.pi : ℂ) * I : ℂ) • (D31 N c - tildeD31 N c) :=
  circleIntegral_D31_sub_tildeD31 hN hZ_zetaZeros hR hc

/-- §2zZI(3) 的无 `hZ` 版本。 -/
theorem circleIntegral_D31_sub_tildeD31_eq_zero_hc {N : ℕ} (hN : 1 < N) {c : ℂ} {R : ℝ}
    (hR : (0 : ℝ) < R) (hc : (2 : ℝ) < c.re - R) :
    ∮ (z : ℂ) in C(c, R), (D31 N z - tildeD31 N z) = 0 :=
  circleIntegral_D31_sub_tildeD31_eq_zero hN hZ_zetaZeros hR hc

/-- §2zZI(4) 的无 `hZ` 版本：围道移动不变性不需要任何极点假设。 -/
theorem circleIntegral_D31_sub_tildeD31_congr_hc {N : ℕ} (hN : 1 < N) {c₁ c₂ : ℂ} {R₁ R₂ : ℝ}
    (hR₁ : (0 : ℝ) < R₁) (hR₂ : (0 : ℝ) < R₂)
    (hc₁ : (2 : ℝ) < c₁.re - R₁) (hc₂ : (2 : ℝ) < c₂.re - R₂) :
    ∮ (z : ℂ) in C(c₁, R₁), (D31 N z - tildeD31 N z)
      = ∮ (z : ℂ) in C(c₂, R₂), (D31 N z - tildeD31 N z) :=
  circleIntegral_D31_sub_tildeD31_congr hN hZ_zetaZeros hR₁ hR₂ hc₁ hc₂

/-- §2zZE(3) 的无 `hZ` 版本。 -/
theorem norm_D31_sub_tildeD31_le_of_bound_circle_hc {N : ℕ} (hN : 1 < N) {c : ℂ} {R : ℝ}
    (hR : (0 : ℝ) < R) (hc : (2 : ℝ) < c.re - R) (B : ℝ)
    (hB : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
      ‖D31 N (circleMap c R θ) - tildeD31 N (circleMap c R θ)‖ ≤ B) :
    ‖D31 N c - tildeD31 N c‖ ≤ B :=
  norm_D31_sub_tildeD31_le_of_bound_circle hN hZ_zetaZeros hR hc B hB

/-- §2zZG(2) 的无 `hZ` 版本。 -/
theorem norm_D31_sub_tildeD31_le_of_bound_circles_of_re_gt_two_hc {N : ℕ} (hN : 1 < N) (B : ℝ)
    (hB : ∀ (c : ℂ) (hc : (2 : ℝ) < c.re) (θ : ℝ), θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi) →
        ‖D31 N (circleMap c ((c.re - (2 : ℝ)) / 2) θ)
          - tildeD31 N (circleMap c ((c.re - (2 : ℝ)) / 2) θ)‖ ≤ B)
    {s : ℂ} (hs : (2 : ℝ) < s.re) : ‖D31 N s - tildeD31 N s‖ ≤ B :=
  norm_D31_sub_tildeD31_le_of_bound_circles_of_re_gt_two hN hZ_zetaZeros B hB hs

/-- §2zZG(3) 的无 `hZ` 版本。 -/
theorem norm_D31_sub_tildeD31_paperLine_le_of_circle_bound_hc {N : ℕ} (hN : 1 < N)
    (hε : (0 : ℝ) < perronEps N) (B : ℝ)
    (hB : ∀ (t θ : ℝ), θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi) →
        ‖D31 N (circleMap ((2 + perronEps N / 2 : ℝ) + t * I) (perronEps N / 4) θ)
          - tildeD31 N (circleMap ((2 + perronEps N / 2 : ℝ) + t * I) (perronEps N / 4) θ)‖ ≤ B)
    (t : ℝ) :
    ‖D31 N ((2 + perronEps N / 2 : ℝ) + t * I)
      - tildeD31 N ((2 + perronEps N / 2 : ℝ) + t * I)‖ ≤ B :=
  norm_D31_sub_tildeD31_paperLine_le_of_circle_bound hN hZ_zetaZeros hε B hB t

/-- §2zZH 的无 `hZ` 版本。 -/
theorem Vmin_31_perron_of_circleD31DiffPow_hc {A : ℝ} (hA : (11 / 2 : ℝ) < A)
    (h : circleD31DiffPow A) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_of_circleD31DiffPow hZ_zetaZeros hA h

/-- §2zZJ(6) 的无 `hZ` 版本。 -/
theorem Vmin_31_perron_of_circle_bound_hc {A : ℝ} (hA : (11 / 2 : ℝ) < A) {F : ℕ → ℝ}
    (hF : ∀ᶠ N : ℕ in atTop, (2 : ℝ) * F N ≤ (N : ℝ) ^ (-A))
    (hD : ∀ᶠ N : ℕ in atTop,
        ((1 : ℝ) / 4) * ∑ p ∈ D31Idx N, ‖D31Coeff N p‖ ≤ F N)
    (hT : ∀ᶠ N : ℕ in atTop, ∀ (t θ : ℝ), θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi) →
        ‖tildeD31 N (circleMap ((2 + perronEps N / 2 : ℝ) + t * I) (perronEps N / 4) θ)‖ ≤ F N) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_of_circle_bound hZ_zetaZeros hA hF hD hT

/-- §2zZK(2) 的无 `hZ` 版本。 -/
theorem Vmin_31_perron_of_strip_le_hc {A : ℝ} (hA : (11 / 2 : ℝ) < A)
    (h : ∀ᶠ N : ℕ in atTop, ∀ s : ℂ, (2 : ℝ) ≤ s.re →
        s.re ≤ (2 : ℝ) + perronEps N →
        ‖D31 N s - tildeD31 N s‖ ≤ (N : ℝ) ^ (-A)) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_of_strip_le hZ_zetaZeros hA h

/-- **§2zZL(2) 靶心（最终形态）**：只剩一条假设——存在 `A > 11/2` 的圆周幂次估计。
结论的类型与 `Chapter19_ZeroResidual.lean:644` 的 `Vmin_31_perron_axiom` 逐字相同。 -/
theorem Vmin_31_perron_of_exists_circleD31DiffPow_hc
    (h : ∃ A : ℝ, (11 / 2 : ℝ) < A ∧ circleD31DiffPow A) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  classical
  obtain ⟨A, hA, hD⟩ := h
  exact Vmin_31_perron_of_circleD31DiffPow_hc hA hD

#print axioms hZ_zetaZeros
#print axioms circleIntegral_D31_sub_tildeD31_hc
#print axioms circleIntegral_D31_sub_tildeD31_congr_hc
#print axioms norm_D31_sub_tildeD31_paperLine_le_of_circle_bound_hc
#print axioms Vmin_31_perron_of_circleD31DiffPow_hc
#print axioms Vmin_31_perron_of_strip_le_hc
#print axioms Vmin_31_perron_of_exists_circleD31DiffPow_hc

/-! ### §2zZM：单一假设直通通向定理 19.6（全程不用公理），以及必要条件的一侧估计

§2zQ 已经证明 `typeI_Vmin_eq_paperPerron_o`（缺口 (A)）与公理的陈述**双向等价**，
且 `Vmin_31_target_of_paperPerron` 只靠缺口 (A) 就给出定理 19.6 的形态
（`‖VminComp (majorArcs N) N 3 1‖ = o(N / logN N)`）。本节把 §2zZL 的靶心接上去：
一条存在性假设 ⟹ 缺口 (A) ⟹ 定理 19.6，中间**不出现** `Vmin_31_perron_axiom`。

另外给出反方向的**必要条件**：圆周上的幂次估计会自动压低留数侧 `tildeD31`，
其代价正是系数 ℓ¹ 质量 `∑ ‖D31Coeff N p‖`——这说明「相消」不可能被绕过。 -/

/-- **§2zZM(1)** 靶心 ⟹ 缺口 (A)（= 公理的陈述的等价形式），不使用公理。 -/
theorem paperPerron_o_of_exists_circleD31DiffPow_hc
    (h : ∃ A : ℝ, (11 / 2 : ℝ) < A ∧ circleD31DiffPow A) : typeI_Vmin_eq_paperPerron_o :=
  paperPerron_of_Vmin_31_perron (Vmin_31_perron_of_exists_circleD31DiffPow_hc h)

/-- **§2zZM(2) 定理 19.6（无公理形式）**：只要存在 `A > 11/2` 的圆周幂次估计，
`‖VminComp (majorArcs N) N 3 1‖ = o(N / logN N)` 就成立，证明里不用
`Vmin_31_perron_axiom`。 -/
theorem Vmin_31_target_of_exists_circleD31DiffPow_hc
    (h : ∃ A : ℝ, (11 / 2 : ℝ) < A ∧ circleD31DiffPow A) :
    Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 3 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_target_of_paperPerron (paperPerron_o_of_exists_circleD31DiffPow_hc h)

/-- **§2zZM(3) 必要条件（一般形式）**：点 `z` 上的幂次估计迫使留数侧满足
`‖tildeD31 N z‖ ≤ N^{-A} + (1/4) · ‖D31Coeff N‖₁`——系数 ℓ¹ 质量 unavoidable 地出现在右边，
这正是「三角不等式看不见相消」的形式化表述。 -/
theorem norm_tildeD31_le_of_diff_le {N : ℕ} {A : ℝ} {z : ℂ} (hz : (2 : ℝ) ≤ z.re)
    (h : ‖D31 N z - tildeD31 N z‖ ≤ (N : ℝ) ^ (-A)) :
    ‖tildeD31 N z‖ ≤ (N : ℝ) ^ (-A) + ((1 : ℝ) / 4) * ∑ p ∈ D31Idx N, ‖D31Coeff N p‖ := by
  classical
  have h2 : ‖D31 N z‖ ≤ ((1 : ℝ) / 4) * ∑ p ∈ D31Idx N, ‖D31Coeff N p‖ :=
    norm_D31_le_quarter_mul_sum_coeff N z hz
  have key : D31 N z - (D31 N z - tildeD31 N z) = tildeD31 N z := by abel
  have h3 : ‖tildeD31 N z‖ ≤ ‖D31 N z‖ + ‖D31 N z - tildeD31 N z‖ := by
    have h := norm_sub_le (D31 N z) (D31 N z - tildeD31 N z)
    rwa [key] at h
  linarith [h3, h2, h]

/-- **§2zZM(4)** 把必要条件写成 `circleD31DiffPow` 的 `eventually` 推论。 -/
theorem eventually_norm_tildeD31_paperCircle_le_of_circleD31DiffPow {A : ℝ}
    (h : circleD31DiffPow A) :
    ∀ᶠ N : ℕ in atTop, ∀ (t θ : ℝ), θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi) →
        ‖tildeD31 N (circleMap ((2 + perronEps N / 2 : ℝ) + t * I) (perronEps N / 4) θ)‖
          ≤ (N : ℝ) ^ (-A) + ((1 : ℝ) / 4) * ∑ p ∈ D31Idx N, ‖D31Coeff N p‖ := by
  classical
  unfold circleD31DiffPow at h
  filter_upwards [h, eventually_perronEps_pos, eventually_ge_atTop 2] with N hN hε _ t θ hθ
  have hre : (2 : ℝ)
      ≤ (circleMap ((2 + perronEps N / 2 : ℝ) + t * I) (perronEps N / 4) θ).re := by
    refine le_trans ?_ (re_circleMap_ge_sub ((2 + perronEps N / 2 : ℝ) + t * I)
      (R := perronEps N / 4) (by positivity) θ)
    rw [paperLine_re N t]
    linarith [hε]
  exact norm_tildeD31_le_of_diff_le hre (hN t θ hθ)

#print axioms paperPerron_o_of_exists_circleD31DiffPow_hc
#print axioms Vmin_31_target_of_exists_circleD31DiffPow_hc
#print axioms norm_tildeD31_le_of_diff_le
#print axioms eventually_norm_tildeD31_paperCircle_le_of_circleD31DiffPow

/-- **§2zZN(1)** 公理陈述的具名 Prop：逐字复制 `Chapter19_ZeroResidual.lean:644`
中 `Vmin_31_perron_axiom` 的类型，作为对照锚点。 -/
abbrev axiomPerronStmt : Prop :=
  Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
    atTop (nhds 0)

/-- **§2zZN(2)** 公理陈述 ⟺ 缺口 (A)。以具名 Prop 重述 §2zP(1)(2)，
使「公理不携带额外内容」这一事实成为可 `#print` 的命题。 -/
theorem axiomPerronStmt_iff_paperPerron : axiomPerronStmt ↔ typeI_Vmin_eq_paperPerron_o :=
  ⟨paperPerron_of_Vmin_31_perron, Vmin_31_perron_of_Vmin_eq_paperPerron⟩

/-- **§2zZN(3) 形式对照（机器可核实）**：左端的具名 Prop 与右端——
`Chapter19_ZeroResidual.lean:644` 中 `Vmin_31_perron_axiom` 类型的逐字副本——是同一命题，
故证明由 `Iff.rfl` 完成。（Lean 不允许把公理常量本身写进类型位置，
文件末尾的 `#check @Vmin_31_perron_axiom` 给出可直接比对的原始类型。） -/
theorem axiomPerronStmt_iff_axiomType :
    Iff axiomPerronStmt
      (Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
        atTop (nhds 0)) :=
  Iff.rfl

/-- **§2zZN(4) 消除定理（圆周版，靶心）**：唯一剩余的解析假设
`∃ A > 11/2, circleD31DiffPow A` 蕴含公理的类型；证明不引用该公理
（见文件末尾 `#print axioms`）。一旦该假设被证明，`axiom` 行可原样改写为
`theorem`，类型一字不改。 -/
theorem axiomPerronStmt_of_exists_circleD31DiffPow
    (h : ∃ A : ℝ, (11 / 2 : ℝ) < A ∧ circleD31DiffPow A) : axiomPerronStmt :=
  Vmin_31_perron_of_exists_circleD31DiffPow_hc h

/-- **§2zZN(5) 消除定理（竖带版，§2zZK(2)）**。 -/
theorem axiomPerronStmt_of_strip_le {A : ℝ} (hA : (11 / 2 : ℝ) < A)
    (h : ∀ᶠ N : ℕ in atTop, ∀ s : ℂ, (2 : ℝ) ≤ s.re →
        s.re ≤ (2 : ℝ) + perronEps N →
        ‖D31 N s - tildeD31 N s‖ ≤ (N : ℝ) ^ (-A)) : axiomPerronStmt :=
  Vmin_31_perron_of_strip_le_hc hA h

/-- **§2zZN(6) 消除定理（纸面竖线版，§2zW(3)）**：论文自身陈述形态的幂次界。 -/
theorem axiomPerronStmt_of_pow_rate {A : ℝ} (hA : (11 / 2 : ℝ) < A)
    (h : paperLineD31DiffPow A) : axiomPerronStmt :=
  Vmin_31_perron_of_pow_rate hA h

/-- **§2zZN(7) 最弱充分条件**：圆周界（比竖带界弱，见 §2zZK(1) 的单调链）
已经足以推出公理陈述。 -/
theorem axiomPerronStmt_of_circleD31DiffPow {A : ℝ} (hA : (11 / 2 : ℝ) < A)
    (h : circleD31DiffPow A) : axiomPerronStmt :=
  Vmin_31_perron_of_circleD31DiffPow_hc hA h

/-- **§2zZN(8)** 反向缝合：公理陈述 ⟹ 缺口 (A)（§2zP(1) 的具名 Prop 版本）。
结合 §2zZN(2)(4) 得到完整闭环：
`∃ A > 11/2, circleD31DiffPow A` ⟹ 公理陈述 ⟺ 缺口 (A) ⟹ 定理 19.6。 -/
theorem paperPerron_of_axiomPerronStmt : axiomPerronStmt → typeI_Vmin_eq_paperPerron_o :=
  paperPerron_of_Vmin_31_perron

/-!
### §2zZO：把仓库中**全部**公理消除路线汇聚到同一个锚点 `axiomPerronStmt`

本文件（§2zZ*）沿论文 Appendix B 建的 s-域围道路线，与仓库原有的 k-域（系数侧）路线，
在 Lean 里是互不相识的平行链。本节把它们钉到同一个具名命题 `axiomPerronStmt` 上，
使「公理还剩多少义务」成为单一可查询的问题：**三条路线任一闭合即可**，
且每条路线的假设都是独立未证的（本文件不声称任何一条已被证明）。

```
路线 I  （本文件，s-域围道）   ∃ A > 11/2, circleD31DiffPow A
路线 II （§2bb，k-域光滑层）   smoothLayer_o
路线 III（§2mm，围道移动+主弧） contourShift_o ∧ v31MajorArc_o
                              ↓ 任一
                         axiomPerronStmt  =（同一命题）= Vmin_31_perron_axiom 的类型
```
-/

/-- **§2zZO(1) 路线 II**：k-域光滑层缺口 ⟹ 公理陈述。
复用 `PerronTypeIReduction.lean:1935`（其证明只依赖 `pnt_effective`），
结论换成本文件的锚点 Prop。 -/
theorem axiomPerronStmt_of_smoothLayer_o (h : smoothLayer_o) : axiomPerronStmt :=
  Vmin_31_perron_stmt_of_smoothLayer h

/-- **§2zZO(2) 路线 III**：围道移动缺口 + 主弧缺口 ⟹ 公理陈述。
复用 `PerronTypeIReduction.lean:2990`。注意这里的 `contourShift_o` 是
`convDiag N N − perronConvRight N` 的系数侧缺口，与 §2zZI 的围道无关，
故路线 III 与本文件的围道构造互为**独立**充分条件。 -/
theorem axiomPerronStmt_of_named_gaps (hshift : contourShift_o) (hmajor : v31MajorArc_o) :
    axiomPerronStmt :=
  Vmin_31_perron_stmt_of_named_gaps hshift hmajor

/-- **§2zZO(3) 极点层缺口的具名 Prop**：逐字取
`Chapter19c_V31Difference.lean:74-78` 的第一个假设（`κ`-加权 `epsilonMPole` 和）。 -/
noncomputable def poleLayer_o : Prop :=
  Tendsto (fun N : ℕ => ‖∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
      (kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat)‖ / ((N : ℝ) / logN N))
    atTop (nhds 0)

/-- **§2zZO(4) 极点层 + 光滑层 ⟹ `V31 − R1 = o(N/logN N)`**（论文 (18.4b) 记账）。
结论对象是 `V31`（整条实轴上的 Type-II 量），不是 `VminComp (majorArcs N)`；
把它升格到 `axiomPerronStmt` 还需要路线 III 的 `contourShift_o`/`v31MajorArc_o`
或本文件的围道输入——这正是 §2zQ 指出「(A) ⟹ (B)(C) 不增加内容」的地方。 -/
theorem V31_sub_R1_o_of_pole_and_smooth (hpole : poleLayer_o) (h : smoothLayer_o) :
    Tendsto (fun N : ℕ => ‖V31 N - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  Vmin_31_of_pole_and_smooth hpole h

/-- **§2zZO(5) 三线合一（审查用）**：三条路线的**析取**已足以消除公理。
这把「消除 `Vmin_31_perron_axiom`」从单一硬命题放松为三个可分别攻关的方向，
而本阶段没有证明其中任何一个。 -/
theorem axiomPerronStmt_of_any_route
    (h : smoothLayer_o ∨ ((∃ A : ℝ, (11 / 2 : ℝ) < A ∧ circleD31DiffPow A) ∨
        (contourShift_o ∧ v31MajorArc_o))) : axiomPerronStmt := by
  classical
  rcases h with hs | hr
  · exact axiomPerronStmt_of_smoothLayer_o hs
  rcases hr with hc | ⟨hshift, hmajor⟩
  · exact axiomPerronStmt_of_exists_circleD31DiffPow hc
  exact axiomPerronStmt_of_named_gaps hshift hmajor

/-!
### §2zZP：留数定理的内核（可跨越极点线的围道计算）

§2zZI 的消失定理只在「整张圆盘位于 `Re > 2`」时成立，因此**不能**跨越 `s = 2`。
本节改用 Mathlib 的绕数内核（`circleIntegral.integral_sub_inv_of_mem_ball`、
`integral_sub_zpow_of_ne`）与 §2zZI 的消失定理，得到不依赖 `Re` 位置的留数计算：
一阶极点贡献 `2πI·b`，二阶极点贡献 `0`，被积函数若在圆盘内全纯则积分消失。
这正是论文 Appendix B「truncated Perron formula + residue theorem」中留数定理那一半的内核，
且第一次对 `D31` 本身（整函数）在任何圆上给出消失性。
-/

/-- **§2zZP(1) 二阶极点不贡献留数**（任意圆心、任意半径，无需先排除奇点）：
`∮ (z − a)^(−2) dz = 0`。对应 `tildeD31` 的 `M1U/((logN N)(s−2)²)` 与
`−constC3·M1U/(s−1)²` 两项：二阶极点项在**留数**（`1/(s−a)` 的系数）中不出现。 -/
theorem circleIntegral_sub_zpow_neg_two_eq_zero {a c : ℂ} {R : ℝ} :
    ∮ (z : ℂ) in C(c, R), (z - a) ^ (-2 : ℤ) = 0 :=
  circleIntegral.integral_sub_zpow_of_ne (by decide : (-2 : ℤ) ≠ (-1 : ℤ)) c a R

/-- **§2zZP(2) 一阶极点的绕数内核**：`a` 严格在圆内 ⟹ `∮ (z − a)⁻¹ dz = 2πI`。
这是「圆对内部点绕数为 1」的留数内容，不需要 `a` 是圆心。 -/
theorem circleIntegral_sub_inv_eq_two_pi_I {a c : ℂ} {R : ℝ} (ha : a ∈ Metric.ball c R) :
    ∮ (z : ℂ) in C(c, R), (z - a)⁻¹ = (2 * (Real.pi : ℂ) * I : ℂ) :=
  circleIntegral.integral_sub_inv_of_mem_ball ha

/-- **§2zZP(3) 极点在闭圆盘之外 ⟹ 积分消失**（圆心任意，分子为常数）：
`∮ b·(z − a)⁻¹ dz = 0`。与 §2zZI 的消失定理相比，这里**不要求**圆盘位于 `Re > 2`，
只要求该圆盘不含奇点 `a`。 -/
theorem circleIntegral_mul_sub_inv_eq_zero {b a c : ℂ} {R : ℝ} (hR : (0 : ℝ) < R)
    (ha : a ∉ Metric.closedBall c R) :
    ∮ (z : ℂ) in C(c, R), b * (z - a)⁻¹ = 0 := by
  classical
  have hne : ∮ (z : ℂ) in C(c, R), (z - a)⁻¹ = 0 :=
    circleIntegral_eq_zero_of_holomorphic_on_ball (fun z => (z - a)⁻¹) c hR
      (fun z hz => DifferentiableAt.inv (differentiableAt_id.sub (differentiableAt_const a))
        (sub_ne_zero.mpr (fun h : z = a =>
          ha (Metric.mem_closedBall.mpr (le_of_lt (by rw [← h]; exact Metric.mem_ball.mp hz))))))
      ((continuousOn_id.sub continuousOn_const).inv₀
        (fun z hz => sub_ne_zero.mpr (fun (h : z = a) => ha (h ▸ hz))))
  rw [circleIntegral.integral_const_mul, hne, mul_zero]

/-- **§2zZP(4) 一阶极点的留数（带常数分子）**：`a` 在圆内 ⟹
`∮ b·(z − a)⁻¹ dz = (2πI)·b`，即 `Res( b/(s−a); a ) = b` 的围道形式。 -/
theorem circleIntegral_mul_sub_inv_eq_two_pi_I_mul {b a c : ℂ} {R : ℝ}
    (ha : a ∈ Metric.ball c R) :
    ∮ (z : ℂ) in C(c, R), b * (z - a)⁻¹ = (2 * (Real.pi : ℂ) * I : ℂ) * b := by
  classical
  rw [circleIntegral.integral_const_mul, circleIntegral_sub_inv_eq_two_pi_I ha]
  exact mul_comm _ _

/-- **§2zZP(5) `D31` 在任何圆上消失**：`D31 N` 是有限 Dirichlet 多项式，故为整函数
（`differentiable_D31`），于是**任意**圆心、任意半径的围道积分都是 `0`。
这把 §2zZI 的「`Re > 2` 圆盘」限制彻底去掉，是跨越 `s = 2` 的前提。 -/
theorem circleIntegral_D31_eq_zero {N : ℕ} {c : ℂ} {R : ℝ} (hR : (0 : ℝ) < R) :
    ∮ (z : ℂ) in C(c, R), D31 N z = 0 :=
  circleIntegral_eq_zero_of_holomorphic_on_ball (D31 N) c hR
    (fun z _ => (differentiable_D31 N).differentiableAt)
    ((differentiable_D31 N).continuous.continuousOn)

/-- **§2zZP(6) 跨越极点的围道计算（留数定理的最小可用形式）**：设 `a` 在圆内，
`D31 N − b·(s − a)⁻¹` 是「把 `a` 处留数减掉」后的函数，则
`∮ (D31 N z − b·(z − a)⁻¹) dz = −(2πI)·b`。
左端只依赖被积函数，右端是纯代数留数——这就是论文 §18.4 中
`V^{(3,1)} = R₁ + （消失的围道）` 的机制内核，也是本文件第一次真正把围道**推过极点**。 -/
theorem circleIntegral_D31_sub_mul_sub_inv_eq {N : ℕ} {b a c : ℂ} {R : ℝ} (hR : (0 : ℝ) < R)
    (ha : a ∈ Metric.ball c R) :
    ∮ (z : ℂ) in C(c, R), (D31 N z - b * (z - a)⁻¹) = -((2 * (Real.pi : ℂ) * I : ℂ) * b) := by
  classical
  have h1 : ∮ (z : ℂ) in C(c, R), D31 N z = 0 := circleIntegral_D31_eq_zero hR
  have h2 : ∮ (z : ℂ) in C(c, R), b * (z - a)⁻¹ = (2 * (Real.pi : ℂ) * I : ℂ) * b :=
    circleIntegral_mul_sub_inv_eq_two_pi_I_mul ha
  have hi : CircleIntegrable (D31 N) c R :=
    (differentiable_D31 N).continuous.continuousOn.circleIntegrable hR.le
  have hj : CircleIntegrable (fun z : ℂ => b * (z - a)⁻¹) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine ContinuousOn.mul continuousOn_const ?_
    exact (continuousOn_id.sub continuousOn_const).inv₀
      (fun z hz => sub_ne_zero.mpr (fun h : z = a => by
        have h1 : dist a c = R := Metric.mem_sphere.mp (by rw [← h]; exact hz)
        have h2 : dist a c < R := Metric.mem_ball.mp ha
        linarith))
  show ∮ (z : ℂ) in C(c, R), ((fun w : ℂ => D31 N w) z - (fun w : ℂ => b * (w - a)⁻¹) z) = _
  rw [circleIntegral.integral_sub hi hj, h1, h2]
  simp

/-- **§2zZP(7) 留数的定量障碍**：若 `a` 在圆内，且 `D31 N − b·(s − a)⁻¹` 在该圆周上一致 `≤ B`，
则 `‖(2πI)·b‖ ≤ 2π·R·B`，即 **`‖b‖ ≤ R·B`**。
因此「`D31` 与模型之差在**包围奇点**的圆上一致 `≤ N^(−A)`」这类假设会强制该奇点留数
`≤ R·N^(−A)`；半径可任取（只要不碰到别的极点），故该类假设等价于「留数为零」。
这解释了路线 I 的圆周为何**必须避开极点**：逐点界只能在极点之外被有意义地提出，
`circleD31DiffPow` 的圆（心在 `Re = 2 + perronEps N`、半径 `perronEps N / 4`）正是不含极点的圆。 -/
theorem norm_two_pi_I_mul_le_of_pole_circle_bound {N : ℕ} {b a c : ℂ} {R B : ℝ}
    (hR : (0 : ℝ) < R) (ha : a ∈ Metric.ball c R)
    (hB : ∀ z ∈ Metric.sphere c R, ‖D31 N z - b * (z - a)⁻¹‖ ≤ B) :
    ‖(2 * (Real.pi : ℂ) * I : ℂ) * b‖ ≤ 2 * Real.pi * R * B := by
  classical
  have h : ‖∮ (z : ℂ) in C(c, R), (D31 N z - b * (z - a)⁻¹)‖ ≤ 2 * Real.pi * R * B :=
    circleIntegral.norm_integral_le_of_norm_le_const hR.le hB
  rw [circleIntegral_D31_sub_mul_sub_inv_eq hR ha] at h
  rwa [norm_neg] at h

/-!
### §2zZQ：把 §2zZP 的留数内核作用到仓库自己的模型函数 `tildeD31` 上

§2zZP 给出的是抽象留数工具；本节把它作用到 `Chapter18_PoleCancellation.lean:68` 的模型函数
`tildeD31`，第一次在 Lean 里**算出**该模型在 `s = 2` 处的留数
`res31Two N = M₁(U(P N)) + c₀/logN N`（论文 Lemma 18.4a 中 `D̃_{3,1}` 的一阶极点系数），
并给出对应的模约束。这正是 `Vmin_31_perron_axiom` 文档注释所说「residue theorem」那一半的具体化。
-/

/-- **§2zZQ(0)** 形状引理：把 `b /(ℓ·(s−a)²)` 写成 `b·ℓ⁻¹·(s−a)^(−2)`，
以便套用 §2zZP(1)（`circleIntegral` 的那组引理只认 `zpow` 形状）。 -/
theorem div_mul_sub_pow_two_eq_mul_zpow_neg_two (b l a s : ℂ) :
    b / (l * (s - a) ^ 2) = b * l⁻¹ * (s - a) ^ (-2 : ℤ) := by
  classical
  rw [div_eq_mul_inv, mul_inv_rev, ← zpow_negSucc (a := s - a) (n := 1),
    show (Int.negSucc 1 : ℤ) = (-2 : ℤ) from by decide, mul_comm _ l⁻¹, ← mul_assoc]

/-- **§2zZQ(0')** 圆上的点不等于圆内的点（`R > 0` 时），用于极点项的圆周连续性。 -/
theorem sub_ne_zero_of_mem_ball_of_mem_sphere {a c : ℂ} {R : ℝ} (hR : (0 : ℝ) < R)
    (ha : a ∈ Metric.ball c R) {z : ℂ} (hz : z ∈ Metric.sphere c R) : z - a ≠ 0 := by
  refine sub_ne_zero.mpr fun h => ?_
  rw [h] at hz
  linarith [Metric.mem_ball.mp ha, Metric.mem_sphere.mp hz]

/-- **§2zZQ(1) 一般化的一阶极点跨越引理**：`f` 在圆盘内全纯、`a` 在圆内，则
`∮ (f z − b·(z − a)⁻¹) dz = −(2πI)·b`（全纯部分由 §2zZI 消失，极点部分由 §2zZP(4) 给出）。
`§2zZP(6)` 是 `f = D31 N` 的特例。 -/
theorem circleIntegral_sub_mul_sub_inv_eq_of_holo {f : ℂ → ℂ} {b a c : ℂ} {R : ℝ}
    (hR : (0 : ℝ) < R) (ha : a ∈ Metric.ball c R)
    (hf : ∀ z ∈ Metric.ball c R, DifferentiableAt ℂ f z)
    (hfc : ContinuousOn f (Metric.closedBall c R)) :
    ∮ (z : ℂ) in C(c, R), (f z - b * (z - a)⁻¹) = -((2 * (Real.pi : ℂ) * I : ℂ) * b) := by
  classical
  have hfs : ContinuousOn f (Metric.sphere c R) :=
    hfc.mono (fun z hz => Metric.mem_closedBall.mpr (le_of_eq (Metric.mem_sphere.mp hz)))
  have hi : CircleIntegrable f c R := hfs.circleIntegrable hR.le
  have hj : CircleIntegrable (fun z : ℂ => b * (z - a)⁻¹) c R :=
    ContinuousOn.circleIntegrable hR.le (ContinuousOn.mul continuousOn_const
      ((continuousOn_id.sub continuousOn_const).inv₀
        (fun z hz => sub_ne_zero_of_mem_ball_of_mem_sphere hR ha hz)))
  rw [circleIntegral.integral_sub hi hj,
    circleIntegral_eq_zero_of_holomorphic_on_ball f c hR hf hfc,
    circleIntegral_mul_sub_inv_eq_two_pi_I_mul ha]
  simp

/-- **§2zZP(1) 的带分子版本**：`∮ b·(z − a)^(−2) dz = 0`，任意圆、任意圆心。 -/
theorem circleIntegral_const_mul_sub_zpow_neg_two_eq_zero {b a c : ℂ} {R : ℝ} :
    ∮ (z : ℂ) in C(c, R), b * (z - a) ^ (-2 : ℤ) = 0 := by
  classical
  rw [circleIntegral.integral_const_mul, circleIntegral_sub_zpow_neg_two_eq_zero, mul_zero]

/-- **§2zZQ(2)** 模型 `D̃_{3,1}` 在 `s = 2` 的留数（论文 Lemma 18.4a 的第一个极点系数）。 -/
noncomputable def res31Two (N : ℕ) : ℂ :=
  (M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)

/-- **§2zZQ(3)** `D̃_{3,1}` 去掉 `s = 2` 处**两个**极点项之后的剩余部分（在 `s = 2` 全纯）。 -/
noncomputable def tildeD31Hol2 (N : ℕ) (s : ℂ) : ℂ :=
  tildeD31 N s + res31Two N / (s - 2)
    - (M1U (paramP N : ℝ) : ℂ) / ((logN N : ℂ) * (s - 2) ^ 2)

/-- **§2zZQ(4) 逐点分解**：`D̃_{3,1} = 剩余 − 留数·(s−2)⁻¹ + 二阶项·(s−2)^(−2)`。 -/
theorem tildeD31_eq_tildeD31Hol2_sub (N : ℕ) (s : ℂ) :
    tildeD31 N s
      = tildeD31Hol2 N s - res31Two N * (s - (2 : ℂ))⁻¹
        + ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * (s - (2 : ℂ)) ^ (-2 : ℤ) := by
  classical
  rw [show ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * (s - (2 : ℂ)) ^ (-2 : ℤ)
        = (M1U (paramP N : ℝ) : ℂ) / ((logN N : ℂ) * (s - 2) ^ 2) from
      (div_mul_sub_pow_two_eq_mul_zpow_neg_two _ _ _ _).symm]
  simp only [tildeD31Hol2, div_eq_mul_inv]
  abel

/-- **§2zZQ(5) 模型函数在 `s = 2` 的留数定理**：若剩余部分 `tildeD31Hol2 N` 在圆盘内全纯
（等价于该圆盘不含 `1`、`ρ`、`1 + ρ` 这几族极点）且 `2` 在圆内，则
`∮ D̃_{3,1}(z) dz = −(2πI)·res31Two N`。
二阶极点项按 §2zQ(2) 不贡献留数，一阶极点项按 §2zZP(4) 贡献 `−(2πI)·res31Two N`。
**诚实说明**：「其余极点不在圆内」在本定理里是抽象假设 `hhd`/`hhc`；
按 `tildeD31` 的六项定义逐点验证它需要一长串 `fun_prop` 式拆解，本轮未做。
这里没有 `sorry`，只是结论的前提较强。 -/
theorem circleIntegral_tildeD31_eq_neg_two_pi_I_mul_res31Two {N : ℕ} {c : ℂ} {R : ℝ}
    (hR : (0 : ℝ) < R) (h2 : (2 : ℂ) ∈ Metric.ball c R)
    (hhd : ∀ z ∈ Metric.ball c R, DifferentiableAt ℂ (tildeD31Hol2 N) z)
    (hhc : ContinuousOn (tildeD31Hol2 N) (Metric.closedBall c R)) :
    ∮ (z : ℂ) in C(c, R), tildeD31 N z = -((2 * (Real.pi : ℂ) * I : ℂ) * res31Two N) := by
  classical
  have hpt : (fun z : ℂ => tildeD31 N z) = (fun z : ℂ =>
      tildeD31Hol2 N z - res31Two N * (z - (2 : ℂ))⁻¹
        + ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * (z - (2 : ℂ)) ^ (-2 : ℤ)) := by
    funext z; exact tildeD31_eq_tildeD31Hol2_sub N z
  have hfs : ContinuousOn (tildeD31Hol2 N) (Metric.sphere c R) :=
    hhc.mono (fun z hz => Metric.mem_closedBall.mpr (le_of_eq (Metric.mem_sphere.mp hz)))
  have hI : CircleIntegrable (tildeD31Hol2 N) c R := hfs.circleIntegrable hR.le
  have hp : CircleIntegrable (fun z : ℂ => res31Two N * (z - (2 : ℂ))⁻¹) c R :=
    ContinuousOn.circleIntegrable hR.le (ContinuousOn.mul continuousOn_const
      ((continuousOn_id.sub continuousOn_const).inv₀
        (fun z hz => sub_ne_zero_of_mem_ball_of_mem_sphere hR h2 hz)))
  have hIf : CircleIntegrable
      (fun z : ℂ => tildeD31Hol2 N z - res31Two N * (z - (2 : ℂ))⁻¹) c R := hI.sub hp
  have hd : CircleIntegrable
      (fun z : ℂ => ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * (z - (2 : ℂ)) ^ (-2 : ℤ)) c R :=
    ContinuousOn.circleIntegrable hR.le (ContinuousOn.mul continuousOn_const
      ((continuousOn_id.sub continuousOn_const).zpow₀ (-2)
        (fun z hz => Or.inl (sub_ne_zero_of_mem_ball_of_mem_sphere hR h2 hz))))
  have hA : ∮ (z : ℂ) in C(c, R), (tildeD31Hol2 N z - res31Two N * (z - (2 : ℂ))⁻¹)
      = -((2 * (Real.pi : ℂ) * I : ℂ) * res31Two N) :=
    circleIntegral_sub_mul_sub_inv_eq_of_holo hR h2 hhd hhc
  have hd0 : ∮ (z : ℂ) in C(c, R),
      ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * (z - (2 : ℂ)) ^ (-2 : ℤ) = 0 :=
    circleIntegral_const_mul_sub_zpow_neg_two_eq_zero
  calc ∮ (z : ℂ) in C(c, R), tildeD31 N z
      _ = ∮ (z : ℂ) in C(c, R),
            (tildeD31Hol2 N z - res31Two N * (z - (2 : ℂ))⁻¹
              + ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * (z - (2 : ℂ)) ^ (-2 : ℤ)) :=
        congrArg (fun F : ℂ → ℂ => ∮ (z : ℂ) in C(c, R), F z) hpt
      _ = (∮ (z : ℂ) in C(c, R), (tildeD31Hol2 N z - res31Two N * (z - (2 : ℂ))⁻¹))
          + ∮ (z : ℂ) in C(c, R),
            ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * (z - (2 : ℂ)) ^ (-2 : ℤ) :=
        circleIntegral.integral_add hIf hd
      _ = -((2 * (Real.pi : ℂ) * I : ℂ) * res31Two N) + 0 := by rw [hA, hd0]
      _ = -((2 * (Real.pi : ℂ) * I : ℂ) * res31Two N) := add_zero _


/-!
### §2zZR：消掉 §2zZQ(5) 的抽象前提——`tildeD31Hol2` 的全纯性由极点排除给出

§2zZQ(5) 把「剩余部分在圆盘内全纯」当作假设。本节按 `tildeD31` 的六项定义把它**证明**出来：
先用 Laurent 相消把 `tildeD31Hol2` 改写成不含 `s = 2` 项的「其余四项」，
再逐项 `fun_prop`。于是留数定理变成只含**显式几何极点排除**的定理。
-/

/-- **§2zZR(1) Laurent 相消**：`tildeD31Hol2` 等于 `tildeD31` 去掉 `s = 2` 两阶极点后的四项。
（一阶项 `−res31Two/(s−2)` 与定义里加的 `+res31Two/(s−2)` 相消；
二阶项 `+M₁/(logN·(s−2)²)` 与 `−M₁/(logN·(s−2)²)` 相消。） -/
theorem tildeD31Hol2_eq_rest (N : ℕ) (s : ℂ) :
    tildeD31Hol2 N s
      = (g0 : ℂ) / (s - 1) - (constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ) / (s - 1) ^ 2
        + ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) / (s - 1 - ρ)
        + ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) / (s - ρ) := by
  classical
  unfold tildeD31Hol2 tildeD31 res31Two
  ring

/-- **§2zZR(2) 剩余部分的全纯性**：只要避开 `s = 1` 与 `ρ`、`1 + ρ` 两族极点，
`tildeD31Hol2 N` 就在该点全纯（**允许 `z = 2`**，因为 `s = 2` 的极点已被 §2zZR(1) 消去）。 -/
theorem differentiableAt_tildeD31Hol2 {N : ℕ} {z : ℂ}
    (h1 : z ≠ (1 : ℂ))
    (hρ : ∀ ρ ∈ zetaZeros, z ≠ ρ ∧ z ≠ (1 : ℂ) + ρ) :
    DifferentiableAt ℂ (tildeD31Hol2 N) z := by
  classical
  have hne : (z - (1 : ℂ)) ≠ 0 ∧ (z - (1 : ℂ)) ^ 2 ≠ 0
      ∧ ∀ ρ ∈ zetaZeros, (z - ρ) ≠ 0 ∧ (z - 1 - ρ) ≠ 0 := by
    refine ⟨sub_ne_zero.mpr h1, pow_ne_zero 2 (sub_ne_zero.mpr h1), ?_⟩
    intro ρ hρz
    refine ⟨sub_ne_zero.mpr (hρ ρ hρz).1, sub_ne_zero.mpr ?_⟩
    intro h
    have h1 : z = z - 1 + 1 := (sub_add_cancel z (1 : ℂ)).symm
    have h2 : z - 1 + 1 = ρ + 1 := congrArg (fun t : ℂ => t + 1) h
    have h3 : ρ + 1 = 1 + ρ := add_comm ρ (1 : ℂ)
    exact (hρ ρ hρz).2 (h1.trans (h2.trans h3))
  rw [show (tildeD31Hol2 N : ℂ → ℂ) = (fun w : ℂ =>
        (g0 : ℂ) / (w - 1) - (constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ) / (w - 1) ^ 2
          + ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) / (w - 1 - ρ)
          + ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) / (w - ρ))
      by funext w; exact tildeD31Hol2_eq_rest N w]
  fun_prop (disch := first
    | exact hne.1
    | exact hne.2.1
    | (apply (hne.2.2 _ _).1; assumption)
    | (apply (hne.2.2 _ _).2; assumption))

/-- **§2zZR(3a)** 剩余部分在避开 `1`、`ρ`、`1 + ρ` 的闭圆盘上连续。 -/
theorem continuousOn_tildeD31Hol2 {N : ℕ} {c : ℂ} {R : ℝ}
    (h1 : (1 : ℂ) ∉ Metric.closedBall c R)
    (hρ : ∀ ρ ∈ zetaZeros, ρ ∉ Metric.closedBall c R ∧ (1 : ℂ) + ρ ∉ Metric.closedBall c R) :
    ContinuousOn (tildeD31Hol2 N) (Metric.closedBall c R) := by
  classical
  refine fun z hz => (DifferentiableAt.continuousAt
    (differentiableAt_tildeD31Hol2 (fun h => h1 (h ▸ hz))
      (fun ρ hρz => ⟨fun h => (hρ ρ hρz).1 (h ▸ hz), fun h => (hρ ρ hρz).2 (h ▸ hz)⟩)
      : DifferentiableAt ℂ (tildeD31Hol2 N) z)).continuousWithinAt

/-- **§2zZR(3b)** 剩余部分在 such 圆的内部可积。 -/
theorem circleIntegrable_tildeD31Hol2 {N : ℕ} {c : ℂ} {R : ℝ} (hR : (0 : ℝ) ≤ R)
    (h1 : (1 : ℂ) ∉ Metric.closedBall c R)
    (hρ : ∀ ρ ∈ zetaZeros, ρ ∉ Metric.closedBall c R ∧ (1 : ℂ) + ρ ∉ Metric.closedBall c R) :
    CircleIntegrable (tildeD31Hol2 N) c R := by
  classical
  have hcs : ContinuousOn (tildeD31Hol2 N) (Metric.sphere c R) :=
    (continuousOn_tildeD31Hol2 h1 hρ).mono
      (fun z hz => Metric.mem_closedBall.mpr (le_of_eq (Metric.mem_sphere.mp hz)))
  exact hcs.circleIntegrable hR

/-- **§2zZR(3c)** 两个 `s = 2` 极点项在圆上可积（只要 `2` 严格在圆内，圆上就不碰极点）。 -/
theorem circleIntegrable_res31Two_mul_sub_inv {N : ℕ} {c : ℂ} {R : ℝ} (hR : (0 : ℝ) < R)
    (h2 : (2 : ℂ) ∈ Metric.ball c R) :
    CircleIntegrable (fun z : ℂ => res31Two N * (z - (2 : ℂ))⁻¹) c R :=
  ContinuousOn.circleIntegrable hR.le (ContinuousOn.mul continuousOn_const
    ((continuousOn_id.sub continuousOn_const).inv₀
      (fun z hz => sub_ne_zero_of_mem_ball_of_mem_sphere hR h2 hz)))

theorem circleIntegrable_tildeD31Hol2_dbl {N : ℕ} {c : ℂ} {R : ℝ} (hR : (0 : ℝ) < R)
    (h2 : (2 : ℂ) ∈ Metric.ball c R) :
    CircleIntegrable (fun z : ℂ => ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ))
      * (z - (2 : ℂ)) ^ (-2 : ℤ)) c R :=
  ContinuousOn.circleIntegrable hR.le (ContinuousOn.mul continuousOn_const
    ((continuousOn_id.sub continuousOn_const).zpow₀ (-2)
      (fun z hz => Or.inl (sub_ne_zero_of_mem_ball_of_mem_sphere hR h2 hz))))

/-- **§2zZR(3d)** 模型 `D̃_{3,1}` 本身在圆上可积（极点排除 + `2` 在圆内）。 -/
theorem circleIntegrable_tildeD31_of_poles_outside {N : ℕ} {c : ℂ} {R : ℝ} (hR : (0 : ℝ) < R)
    (h2 : (2 : ℂ) ∈ Metric.ball c R)
    (h1 : (1 : ℂ) ∉ Metric.closedBall c R)
    (hρ : ∀ ρ ∈ zetaZeros, ρ ∉ Metric.closedBall c R ∧ (1 : ℂ) + ρ ∉ Metric.closedBall c R) :
    CircleIntegrable (tildeD31 N) c R := by
  classical
  have hkey : (tildeD31 N) = (fun z : ℂ => tildeD31Hol2 N z - res31Two N * (z - (2 : ℂ))⁻¹
      + ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * (z - (2 : ℂ)) ^ (-2 : ℤ)) := by
    funext z; exact tildeD31_eq_tildeD31Hol2_sub N z
  rw [hkey]
  refine CircleIntegrable.add ?_ (circleIntegrable_tildeD31Hol2_dbl hR h2)
  refine CircleIntegrable.sub (circleIntegrable_tildeD31Hol2 (N := N) hR.le h1 hρ) ?_
  exact circleIntegrable_res31Two_mul_sub_inv hR h2

/-- **§2zZR(3) 显式几何版模型留数定理**：设 `R > 0`，圆心 `c` 满足
`2` 在圆**内**，而 `1` 与所有 `ρ`、`1 + ρ`（`ρ ∈ zetaZeros`）都在闭圆盘**外**，则
`∮_{C(c,R)} D̃_{3,1}(N,z) dz = −(2πI)·res31Two N`。
这把 §2zZQ(5) 的抽象全纯假设换成了可检查的几何条件——
即论文 Appendix B 里「围道推过 `s = 2`、但把 `s = 1` 与平凡/非平凡零点留在右侧」这一步。 -/
theorem circleIntegral_tildeD31_eq_neg_two_pi_I_mul_res31Two_of_poles_outside
    {N : ℕ} {c : ℂ} {R : ℝ} (hR : (0 : ℝ) < R) (h2 : (2 : ℂ) ∈ Metric.ball c R)
    (h1 : (1 : ℂ) ∉ Metric.closedBall c R)
    (hρ : ∀ ρ ∈ zetaZeros, ρ ∉ Metric.closedBall c R
      ∧ (1 : ℂ) + ρ ∉ Metric.closedBall c R) :
    ∮ (z : ℂ) in C(c, R), tildeD31 N z = -((2 * (Real.pi : ℂ) * I : ℂ) * res31Two N) := by
  classical
  refine circleIntegral_tildeD31_eq_neg_two_pi_I_mul_res31Two hR h2 ?_ ?_
  · intro z hz
    refine differentiableAt_tildeD31Hol2 (fun h => h1
      (Metric.mem_closedBall.mpr (le_of_lt (h ▸ hz)))) ?_
    intro ρ hρz
    exact ⟨fun h => (hρ ρ hρz).1 (Metric.mem_closedBall.mpr (le_of_lt (h ▸ hz))),
      fun h => (hρ ρ hρz).2 (Metric.mem_closedBall.mpr (le_of_lt (h ▸ hz)))⟩
  · exact continuousOn_tildeD31Hol2 h1 hρ

/-- **§2zZR(4) 定量约束**：设 `R > 0`、`2` 在圆内、`1` 与所有 `ρ`、`1 + ρ` 在闭圆盘外，
且在该圆上 `‖D31 N − D̃_{3,1} N‖ ≤ B`。则
`‖res31Two N‖ ≤ R · B`，即 **`‖M₁(U(P N)) + c₀/logN N‖ ≤ R · B`**。
换言之：把路线 I 的「圆周逐点衰减」假设搬到跨越极点线的圆上，
会额外强制论文里那两个未给值的常数满足一个非平凡恒等式；
这正是论文坚持「围道只走 `Re > 2`、极点全部留在左侧」的定量原因。 -/
theorem norm_res31Two_le_of_pole_circle_bound {N : ℕ} {c : ℂ} {R B : ℝ} (hR : (0 : ℝ) < R)
    (h2 : (2 : ℂ) ∈ Metric.ball c R)
    (h1 : (1 : ℂ) ∉ Metric.closedBall c R)
    (hρ : ∀ ρ ∈ zetaZeros, ρ ∉ Metric.closedBall c R ∧ (1 : ℂ) + ρ ∉ Metric.closedBall c R)
    (hB : ∀ z ∈ Metric.sphere c R, ‖D31 N z - tildeD31 N z‖ ≤ B) :
    ‖res31Two N‖ ≤ R * B := by
  classical
  have hT : ∮ (z : ℂ) in C(c, R), tildeD31 N z = -((2 * (Real.pi : ℂ) * I : ℂ) * res31Two N) :=
    circleIntegral_tildeD31_eq_neg_two_pi_I_mul_res31Two_of_poles_outside hR h2 h1 hρ
  have hD : ∮ (z : ℂ) in C(c, R), D31 N z = 0 := circleIntegral_D31_eq_zero hR
  have hTint : CircleIntegrable (tildeD31 N) c R :=
    circleIntegrable_tildeD31_of_poles_outside hR h2 h1 hρ
  have hDint : CircleIntegrable (D31 N) c R :=
    (differentiable_D31 N).continuous.continuousOn.circleIntegrable hR.le
  have hsub : ∮ (z : ℂ) in C(c, R), (D31 N z - tildeD31 N z)
      = (2 * (Real.pi : ℂ) * I : ℂ) * res31Two N := by
    rw [circleIntegral.integral_sub hDint hTint, hD, hT]
    simp
  have hle : ‖∮ (z : ℂ) in C(c, R), (D31 N z - tildeD31 N z)‖ ≤ 2 * Real.pi * R * B :=
    circleIntegral.norm_integral_le_of_norm_le_const hR.le hB
  rw [hsub] at hle
  have hc : ‖(2 * (Real.pi : ℂ) * I : ℂ)‖ = 2 * Real.pi := by
    classical
    rw [show (2 * (Real.pi : ℂ) * I : ℂ) = (↑(2 * Real.pi) : ℂ) * I by
        push_cast; ring, norm_mul, norm_I, mul_one]
    exact (RCLike.norm_ofReal (2 * Real.pi)).trans
      (abs_of_nonneg (show (0 : ℝ) ≤ 2 * Real.pi from by positivity))
  have hnorm : ‖(2 * (Real.pi : ℂ) * I : ℂ) * res31Two N‖ = 2 * Real.pi * ‖res31Two N‖ :=
    (norm_mul _ _).trans (congrArg (fun t : ℝ => t * ‖res31Two N‖) hc)
  rw [hnorm] at hle
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 * Real.pi from by positivity)
  rw [← mul_assoc]
  exact hle

/-!
### §2zZS：模型 `D̃_{3,1}` 的完整有限极点留数簿记（四族极点全部计入）

§2zZR 只算出「圆内有 `s = 2`、圆外没有其他极点」这一种几何。本节把一般工具建起来：
有限个一阶极点项的积分等于留数和（`circleIntegral_finset_sum_mul_sub_inv`），
有限个二阶极点项的积分为零，然后把 `tildeD31 N` 分解成
「四个一阶主部 + 两个二阶主部」，得到**包住全部极点**的圆上的留数公式
`∮_{C(c,R)} D̃_{3,1}(N,z) dz = (2πI)·resSumTilde31 N`。
右边的 `resSumTilde31 N` 里出现 `(m_ρ/(Lρ))`——这正是论文 `R₁ = Σ_ρ (m_ρ/(Lρ))·Φ(1+ρ)`
的求和系数（见 `R1_eq_sum_resCoef31_phi`）。
-/

/-- **§2zZS(1)** 一阶极点项 `b·(z − a)⁻¹` 在圆上可积（`a` 严格在圆内 ⟹ 圆上不碰极点）。 -/
theorem circleIntegrable_mul_sub_inv {b a : ℂ} {c : ℂ} {R : ℝ} (hR : (0 : ℝ) < R)
    (ha : a ∈ Metric.ball c R) :
    CircleIntegrable (fun z : ℂ => b * (z - a)⁻¹) c R :=
  ContinuousOn.circleIntegrable hR.le (ContinuousOn.mul continuousOn_const
    ((continuousOn_id.sub continuousOn_const).inv₀
      (fun _z hz => sub_ne_zero_of_mem_ball_of_mem_sphere hR ha hz)))

/-- **§2zZS(1b)** 二阶极点项 `b·(z − a)^(−2)` 在圆上可积。 -/
theorem circleIntegrable_mul_sub_zpow_neg_two {b a : ℂ} {c : ℂ} {R : ℝ} (hR : (0 : ℝ) < R)
    (ha : a ∈ Metric.ball c R) :
    CircleIntegrable (fun z : ℂ => b * (z - a) ^ (-2 : ℤ)) c R :=
  ContinuousOn.circleIntegrable hR.le (ContinuousOn.mul continuousOn_const
    ((continuousOn_id.sub continuousOn_const).zpow₀ (-2)
      (fun _z hz => Or.inl (sub_ne_zero_of_mem_ball_of_mem_sphere hR ha hz))))

/-- **§2zZS(2) 留数和公式**：有限个一阶极点项沿圆的积分等于 `2πI` 乘留数之和。
这是「绕数 = 1」的可求和推广，也是围道跨过一族极点时要记账的量。 -/
theorem circleIntegral_finset_sum_mul_sub_inv {ι : Type*} {S : Finset ι} {a b : ι → ℂ}
    {c : ℂ} {R : ℝ} (hR : (0 : ℝ) < R) (hb : ∀ i ∈ S, b i ∈ Metric.ball c R) :
    ∮ (z : ℂ) in C(c, R), ∑ i ∈ S, a i * (z - b i)⁻¹
      = (2 * (Real.pi : ℂ) * I : ℂ) * ∑ i ∈ S, a i := by
  classical
  have hint : ∀ i ∈ S, CircleIntegrable (fun z : ℂ => a i * (z - b i)⁻¹) c R :=
    fun i hi => circleIntegrable_mul_sub_inv hR (hb i hi)
  calc ∮ (z : ℂ) in C(c, R), ∑ i ∈ S, a i * (z - b i)⁻¹
      = ∑ i ∈ S, ∮ (z : ℂ) in C(c, R), a i * (z - b i)⁻¹ :=
          circleIntegral.integral_fun_sum hint
    _ = ∑ i ∈ S, (2 * (Real.pi : ℂ) * I : ℂ) * a i :=
          Finset.sum_congr rfl (fun i hi => circleIntegral_mul_sub_inv_eq_two_pi_I_mul (hb i hi))
    _ = (2 * (Real.pi : ℂ) * I : ℂ) * ∑ i ∈ S, a i := (Finset.mul_sum _ _ _).symm

/-- **§2zZS(3)** 有限个二阶极点项的沿圆积分为零（二阶极点没有留数）。 -/
theorem circleIntegral_finset_sum_mul_sub_zpow_neg_two_eq_zero {ι : Type*} {S : Finset ι}
    {a b : ι → ℂ} {c : ℂ} {R : ℝ} (hR : (0 : ℝ) < R) (hb : ∀ i ∈ S, b i ∈ Metric.ball c R) :
    ∮ (z : ℂ) in C(c, R), ∑ i ∈ S, a i * (z - b i) ^ (-2 : ℤ) = 0 := by
  classical
  have hint : ∀ i ∈ S, CircleIntegrable (fun z : ℂ => a i * (z - b i) ^ (-2 : ℤ)) c R :=
    fun i hi => circleIntegrable_mul_sub_zpow_neg_two hR (hb i hi)
  rw [circleIntegral.integral_fun_sum hint]
  exact Finset.sum_eq_zero (fun _ _ => circleIntegral_const_mul_sub_zpow_neg_two_eq_zero)

/-- **§2zZS(4)** `x / y²` 写成 Laurent 形式 `x·y^(−2)`。 -/
theorem div_pow_two_eq_mul_zpow_neg_two (b s a : ℂ) :
    b / (s - a) ^ 2 = b * (s - a) ^ (-2 : ℤ) := by
  classical
  simpa using div_mul_sub_pow_two_eq_mul_zpow_neg_two b (1 : ℂ) a s

/-- **§2zZS(5) 模型 `D̃_{3,1}` 的主部分解**：四个一阶极点族与两个二阶极点族。 -/
noncomputable def princTwo31 (N : ℕ) (z : ℂ) : ℂ := (-(res31Two N)) * (z - (2 : ℂ))⁻¹
noncomputable def princOne31 (N : ℕ) (z : ℂ) : ℂ := (g0 : ℂ) * (z - (1 : ℂ))⁻¹
noncomputable def princRho31 (N : ℕ) (z : ℂ) : ℂ :=
  ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (z - ((1 : ℂ) + ρ))⁻¹
noncomputable def princRho031 (N : ℕ) (z : ℂ) : ℂ :=
  ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * (z - ρ)⁻¹
noncomputable def princDbl31 (N : ℕ) (z : ℂ) : ℂ :=
  (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * (z - (1 : ℂ)) ^ (-2 : ℤ)
    + ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * (z - (2 : ℂ)) ^ (-2 : ℤ)

/-- **§2zZS(5b)** 恒等式 `D̃_{3,1}(N,z) = 一阶主部 + 二阶主部`（逐点成立，无需极点假设）。 -/
theorem tildeD31_eq_princ_parts (N : ℕ) (z : ℂ) :
    tildeD31 N z
      = princTwo31 N z + (princOne31 N z + (princRho31 N z + (princRho031 N z + princDbl31 N z))) := by
  classical
  unfold princTwo31 princOne31 princRho31 princRho031 princDbl31
  rw [tildeD31_eq_tildeD31Hol2_sub, tildeD31Hol2_eq_rest,
    div_pow_two_eq_mul_zpow_neg_two ((constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ))]
  simp only [div_eq_mul_inv, sub_sub, neg_mul]
  ring

/-- **§2zZS(6)** 五项沿圆积分的可加性（`rw` 会被 Pi 形式与平坦形式的差别挡住，故用 `calc`）。 -/
theorem circleIntegral_sum_five {f g h i j : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : CircleIntegrable f c R) (hg : CircleIntegrable g c R) (hh : CircleIntegrable h c R)
    (hi : CircleIntegrable i c R) (hj : CircleIntegrable j c R) :
    ∮ (z : ℂ) in C(c, R), (f z + (g z + (h z + (i z + j z))))
      = (∮ (z : ℂ) in C(c, R), f z)
          + ((∮ (z : ℂ) in C(c, R), g z) + ((∮ (z : ℂ) in C(c, R), h z)
              + ((∮ (z : ℂ) in C(c, R), i z) + ∮ (z : ℂ) in C(c, R), j z))) := by
  classical
  have h2345 : CircleIntegrable (fun z => g z + (h z + (i z + j z))) c R :=
    hg.add (hh.add (hi.add hj))
  have h345 : CircleIntegrable (fun z => h z + (i z + j z)) c R := hh.add (hi.add hj)
  have h45 : CircleIntegrable (fun z => i z + j z) c R := hi.add hj
  calc ∮ (z : ℂ) in C(c, R), (f z + (g z + (h z + (i z + j z))))
      = (∮ (z : ℂ) in C(c, R), f z) + ∮ (z : ℂ) in C(c, R), (g z + (h z + (i z + j z))) :=
          circleIntegral.integral_add hf h2345
    _ = (∮ (z : ℂ) in C(c, R), f z)
          + ((∮ (z : ℂ) in C(c, R), g z) + ∮ (z : ℂ) in C(c, R), (h z + (i z + j z))) :=
          congrArg (fun t : ℂ => (∮ (z : ℂ) in C(c, R), f z) + t)
            (circleIntegral.integral_add hg h345)
    _ = (∮ (z : ℂ) in C(c, R), f z)
          + ((∮ (z : ℂ) in C(c, R), g z)
              + ((∮ (z : ℂ) in C(c, R), h z) + ∮ (z : ℂ) in C(c, R), (i z + j z))) :=
          congrArg (fun t : ℂ => (∮ (z : ℂ) in C(c, R), f z)
              + ((∮ (z : ℂ) in C(c, R), g z) + t))
            (circleIntegral.integral_add hh h45)
    _ = (∮ (z : ℂ) in C(c, R), f z)
          + ((∮ (z : ℂ) in C(c, R), g z)
              + ((∮ (z : ℂ) in C(c, R), h z)
                  + ((∮ (z : ℂ) in C(c, R), i z) + ∮ (z : ℂ) in C(c, R), j z))) :=
          congrArg
            (fun t : ℂ => (∮ (z : ℂ) in C(c, R), f z)
              + ((∮ (z : ℂ) in C(c, R), g z) + ((∮ (z : ℂ) in C(c, R), h z) + t)))
            (circleIntegral.integral_add hi hj)

/-- **§2zZS(6b/6c)** 两族 `ρ`-主部在圆上可积（只需极点不在圆上，这里由「在圆内」给出）。 -/
theorem circleIntegrable_princRho31 {N : ℕ} {c : ℂ} {R : ℝ} (hR : (0 : ℝ) < R)
    (hS : ∀ ρ ∈ zetaZeros, (1 : ℂ) + ρ ∈ Metric.ball c R) :
    CircleIntegrable (princRho31 N) c R := by
  classical
  convert CircleIntegrable.sum zetaZeros
    (f := fun ρ => fun w : ℂ =>
      ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (w - ((1 : ℂ) + ρ))⁻¹)
    (fun ρ hρ => circleIntegrable_mul_sub_inv hR (hS ρ hρ)) using 1
  funext z
  simp only [princRho31, Finset.sum_apply]

theorem circleIntegrable_princRho031 {N : ℕ} {c : ℂ} {R : ℝ} (hR : (0 : ℝ) < R)
    (hS : ∀ ρ ∈ zetaZeros, ρ ∈ Metric.ball c R) :
    CircleIntegrable (princRho031 N) c R := by
  classical
  convert CircleIntegrable.sum zetaZeros
    (f := fun ρ => fun w : ℂ =>
      (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * (w - ρ)⁻¹)
    (fun ρ hρ => circleIntegrable_mul_sub_inv hR (hS ρ hρ)) using 1
  funext z
  simp only [princRho031, Finset.sum_apply]

/-- **§2zZS(7)** 二阶主部的沿圆积分为零。 -/
theorem circleIntegral_princDbl31_eq_zero {N : ℕ} {c : ℂ} {R : ℝ} (hR : (0 : ℝ) < R)
    (h2 : (2 : ℂ) ∈ Metric.ball c R) (h1 : (1 : ℂ) ∈ Metric.ball c R) :
    ∮ (z : ℂ) in C(c, R), princDbl31 N z = 0 := by
  classical
  unfold princDbl31
  rw [circleIntegral.integral_add (circleIntegrable_mul_sub_zpow_neg_two hR h1)
    (circleIntegrable_mul_sub_zpow_neg_two hR h2),
    circleIntegral_const_mul_sub_zpow_neg_two_eq_zero,
    circleIntegral_const_mul_sub_zpow_neg_two_eq_zero, add_zero]

/-- **§2zZS(8)** 模型 `D̃_{3,1}` 的全部一阶留数之和：
`s = 2` 处 `−res31Two N`、`s = 1` 处 `g₀`、`s = 1 + ρ` 处 `m_ρ/(Lρ)`、`s = ρ` 处 `−c₃·m_ρ`。 -/
noncomputable def resSumTilde31 (N : ℕ) : ℂ :=
  -(res31Two N) + (g0 : ℂ)
    + ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)
        + (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)))

/-- **§2zZS(9) 包住全部极点的模型留数定理**：若 `2`、`1` 以及所有 `ρ`、`1 + ρ`
都在圆 `C(c,R)` 内，则 `∮_{C(c,R)} D̃_{3,1}(N,z) dz = (2πI)·resSumTilde31 N`。
二阶极点不贡献。这是 §2zZR(3)（只含 `s = 2`）的对偶情形：围道把整条极点线吞掉。 -/
theorem circleIntegral_tildeD31_eq_two_pi_I_mul_resSumTilde31 {N : ℕ} {c : ℂ} {R : ℝ}
    (hR : (0 : ℝ) < R) (h2 : (2 : ℂ) ∈ Metric.ball c R) (h1 : (1 : ℂ) ∈ Metric.ball c R)
    (hS : ∀ ρ ∈ zetaZeros, ρ ∈ Metric.ball c R ∧ (1 : ℂ) + ρ ∈ Metric.ball c R) :
    ∮ (z : ℂ) in C(c, R), tildeD31 N z = (2 * (Real.pi : ℂ) * I : ℂ) * resSumTilde31 N := by
  classical
  have hkey : (tildeD31 N : ℂ → ℂ)
      = (fun z : ℂ => princTwo31 N z + (princOne31 N z + (princRho31 N z
          + (princRho031 N z + princDbl31 N z)))) := by
    funext z; exact tildeD31_eq_princ_parts N z
  have hI2 : CircleIntegrable (princTwo31 N) c R := circleIntegrable_mul_sub_inv hR h2
  have hI1 : CircleIntegrable (princOne31 N) c R := circleIntegrable_mul_sub_inv hR h1
  have hIR : CircleIntegrable (princRho31 N) c R :=
    circleIntegrable_princRho31 hR (fun ρ hρ => (hS ρ hρ).2)
  have hIR0 : CircleIntegrable (princRho031 N) c R :=
    circleIntegrable_princRho031 hR (fun ρ hρ => (hS ρ hρ).1)
  have hID : CircleIntegrable (princDbl31 N) c R :=
    (circleIntegrable_mul_sub_zpow_neg_two hR h1).add
      (circleIntegrable_mul_sub_zpow_neg_two hR h2)
  calc ∮ (z : ℂ) in C(c, R), tildeD31 N z
      = ∮ (z : ℂ) in C(c, R),
          (princTwo31 N z + (princOne31 N z + (princRho31 N z + (princRho031 N z
            + princDbl31 N z)))) :=
        congrArg (fun F : ℂ → ℂ => ∮ (z : ℂ) in C(c, R), F z) hkey
    _ = (∮ (z : ℂ) in C(c, R), princTwo31 N z)
          + ((∮ (z : ℂ) in C(c, R), princOne31 N z)
              + ((∮ (z : ℂ) in C(c, R), princRho31 N z)
                  + ((∮ (z : ℂ) in C(c, R), princRho031 N z)
                      + ∮ (z : ℂ) in C(c, R), princDbl31 N z))) :=
        circleIntegral_sum_five hI2 hI1 hIR hIR0 hID
    _ = (2 * (Real.pi : ℂ) * I : ℂ) * (-(res31Two N))
          + ((2 * (Real.pi : ℂ) * I : ℂ) * (g0 : ℂ)
              + ((2 * (Real.pi : ℂ) * I : ℂ)
                    * ∑ ρ ∈ zetaZeros, (zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)
                  + ((2 * (Real.pi : ℂ) * I : ℂ)
                      * ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) + 0))) := by
      simp only [princTwo31, princOne31, princRho31, princRho031]
      rw [circleIntegral_mul_sub_inv_eq_two_pi_I_mul h2,
        circleIntegral_mul_sub_inv_eq_two_pi_I_mul h1,
        circleIntegral_finset_sum_mul_sub_inv hR (fun ρ hρ => (hS ρ hρ).2),
        circleIntegral_finset_sum_mul_sub_inv hR (fun ρ hρ => (hS ρ hρ).1),
        circleIntegral_princDbl31_eq_zero hR h2 h1]
    _ = (2 * (Real.pi : ℂ) * I : ℂ) * resSumTilde31 N := by
      unfold resSumTilde31
      rw [Finset.sum_add_distrib]
      ring

/-- **§2zZS(10)** 归一化常数 `2πI` 的模（把 `2·π·I` 打包成一次实数嵌入才好化简）。 -/
theorem norm_two_pi_I_eq : ‖(2 * (Real.pi : ℂ) * I : ℂ)‖ = 2 * Real.pi := by
  classical
  rw [show (2 * (Real.pi : ℂ) * I : ℂ) = (↑(2 * Real.pi) : ℂ) * I by push_cast; ring,
    norm_mul, norm_I, mul_one]
  exact (RCLike.norm_ofReal (2 * Real.pi)).trans
    (abs_of_nonneg (show (0 : ℝ) ≤ 2 * Real.pi from by positivity))

/-- **§2zZS(11)** 包住全部极点时 `D̃_{3,1}` 在圆上可积。 -/
theorem circleIntegrable_tildeD31_of_poles_inside {N : ℕ} {c : ℂ} {R : ℝ} (hR : (0 : ℝ) < R)
    (h2 : (2 : ℂ) ∈ Metric.ball c R) (h1 : (1 : ℂ) ∈ Metric.ball c R)
    (hS : ∀ ρ ∈ zetaZeros, ρ ∈ Metric.ball c R ∧ (1 : ℂ) + ρ ∈ Metric.ball c R) :
    CircleIntegrable (tildeD31 N) c R := by
  classical
  have hkey : (tildeD31 N : ℂ → ℂ)
      = (fun z : ℂ => princTwo31 N z + (princOne31 N z + (princRho31 N z
          + (princRho031 N z + princDbl31 N z)))) := by
    funext z; exact tildeD31_eq_princ_parts N z
  have hID : CircleIntegrable (princDbl31 N) c R :=
    (circleIntegrable_mul_sub_zpow_neg_two hR h1).add
      (circleIntegrable_mul_sub_zpow_neg_two hR h2)
  rw [hkey]
  exact (circleIntegrable_mul_sub_inv hR h2).add
    ((circleIntegrable_mul_sub_inv hR h1).add
      ((circleIntegrable_princRho31 hR (fun ρ hρ => (hS ρ hρ).2)).add
        ((circleIntegrable_princRho031 hR (fun ρ hρ => (hS ρ hρ).1)).add hID)))

/-- **§2zZS(12) 吞掉极点线的代价**：设圆 `C(c,R)` 包住 `2`、`1` 与所有 `ρ`、`1 + ρ`，
且 `‖D31 N z − tildeD31 N z‖ ≤ B` 在该圆上成立，则 `‖resSumTilde31 N‖ ≤ R·B`。 -/
theorem norm_resSumTilde31_le_of_pole_circle_bound {N : ℕ} {c : ℂ} {R B : ℝ}
    (hR : (0 : ℝ) < R) (h2 : (2 : ℂ) ∈ Metric.ball c R) (h1 : (1 : ℂ) ∈ Metric.ball c R)
    (hS : ∀ ρ ∈ zetaZeros, ρ ∈ Metric.ball c R ∧ (1 : ℂ) + ρ ∈ Metric.ball c R)
    (hB : ∀ z ∈ Metric.sphere c R, ‖D31 N z - tildeD31 N z‖ ≤ B) :
    ‖resSumTilde31 N‖ ≤ R * B := by
  classical
  have hT := circleIntegral_tildeD31_eq_two_pi_I_mul_resSumTilde31 (N := N) hR h2 h1 hS
  have hD : ∮ (z : ℂ) in C(c, R), D31 N z = 0 := circleIntegral_D31_eq_zero hR
  have hTint : CircleIntegrable (tildeD31 N) c R :=
    circleIntegrable_tildeD31_of_poles_inside hR h2 h1 hS
  have hDint : CircleIntegrable (D31 N) c R :=
    (differentiable_D31 N).continuous.continuousOn.circleIntegrable hR.le
  have hsub : ∮ (z : ℂ) in C(c, R), (D31 N z - tildeD31 N z)
      = (-(2 * (Real.pi : ℂ) * I : ℂ)) * resSumTilde31 N := by
    rw [circleIntegral.integral_sub hDint hTint, hD, hT]
    simp
  have hle : ‖∮ (z : ℂ) in C(c, R), (D31 N z - tildeD31 N z)‖ ≤ 2 * Real.pi * R * B :=
    circleIntegral.norm_integral_le_of_norm_le_const hR.le hB
  rw [hsub] at hle
  have hc : ‖(-(2 * (Real.pi : ℂ) * I : ℂ))‖ = 2 * Real.pi :=
    (norm_neg _).trans norm_two_pi_I_eq
  have hnorm : ‖(-(2 * (Real.pi : ℂ) * I : ℂ)) * resSumTilde31 N‖
      = 2 * Real.pi * ‖resSumTilde31 N‖ :=
    (norm_mul _ _).trans (congrArg (fun t : ℝ => t * ‖resSumTilde31 N‖) hc)
  rw [hnorm] at hle
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 * Real.pi from by positivity)
  rw [← mul_assoc]
  exact hle

/-- **§2zZS(13)** `R₁` 的求和系数 `m_ρ/(Lρ)` **正是**模型 `D̃_{3,1}` 在 `s = 1 + ρ` 的留数系数。 -/
noncomputable def resCoef31 (N : ℕ) (ρ : ℂ) : ℂ := (zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)

theorem princRho31_eq_sum_resCoef31 (N : ℕ) (z : ℂ) :
    princRho31 N z
      = ∑ ρ ∈ zetaZeros, resCoef31 N ρ * (z - ((1 : ℂ) + ρ))⁻¹ := rfl

theorem R1_eq_sum_resCoef31_phi (N : ℕ) :
    R1 N = ∑ ρ ∈ zetaZeros, resCoef31 N ρ * residuePhi N ((1 : ℂ) + ρ) := rfl

/-- **§2zZT(1) 围道外推不变性**：把圆放大，只要仍然包住全部极点，
模型积分不变——这就是围道移动在模型侧的内容。 -/
theorem circleIntegral_tildeD31_independent_of_radius {N : ℕ} {c : ℂ} {R R' : ℝ}
    (hR : (0 : ℝ) < R) (hRR' : R ≤ R')
    (h2 : (2 : ℂ) ∈ Metric.ball c R) (h1 : (1 : ℂ) ∈ Metric.ball c R)
    (hS : ∀ ρ ∈ zetaZeros, ρ ∈ Metric.ball c R ∧ (1 : ℂ) + ρ ∈ Metric.ball c R) :
    ∮ (z : ℂ) in C(c, R), tildeD31 N z = ∮ (z : ℂ) in C(c, R'), tildeD31 N z := by
  classical
  have hsub : (Metric.ball c R) ⊆ Metric.ball c R' := Metric.ball_subset_ball hRR'
  rw [circleIntegral_tildeD31_eq_two_pi_I_mul_resSumTilde31 (N := N) hR h2 h1 hS,
    circleIntegral_tildeD31_eq_two_pi_I_mul_resSumTilde31 (N := N)
      (lt_of_lt_of_le hR hRR') (hsub h2) (hsub h1)
      (fun ρ hρ => ⟨hsub (hS ρ hρ).1, hsub (hS ρ hρ).2⟩)]

/-- **§2zZT(2) 衰减 ⟹ 模型留数和为零**：若 `D31` 与大圆上 `D̃_{3,1}` 的误差 `E(R)`
满足 `R·E(R) → 0`，则 `resSumTilde31 N = 0`。这是围道移动闭合所需的极限论证。 -/
theorem resSumTilde31_eq_zero_of_decaying_circle_error {N : ℕ} {c : ℂ} {R : ℝ}
    (hR : (0 : ℝ) < R) (h2 : (2 : ℂ) ∈ Metric.ball c R) (h1 : (1 : ℂ) ∈ Metric.ball c R)
    (hS : ∀ ρ ∈ zetaZeros, ρ ∈ Metric.ball c R ∧ (1 : ℂ) + ρ ∈ Metric.ball c R) (E : ℝ → ℝ)
    (hE : ∀ R' : ℝ, R ≤ R' → ∀ z ∈ Metric.sphere c R', ‖D31 N z - tildeD31 N z‖ ≤ E R')
    (hsub : Filter.Tendsto (fun R' : ℝ => R' * E R') atTop (nhds 0)) :
    resSumTilde31 N = 0 := by
  classical
  have hbound : ∀ R' : ℝ, R ≤ R' → ‖resSumTilde31 N‖ ≤ R' * E R' := by
    intro R' hR'
    have hs : Metric.ball c R ⊆ Metric.ball c R' := Metric.ball_subset_ball hR'
    refine norm_resSumTilde31_le_of_pole_circle_bound (N := N) (lt_of_lt_of_le hR hR')
      (hs h2) (hs h1) (fun ρ hρ => ⟨hs (hS ρ hρ).1, hs (hS ρ hρ).2⟩) (hE R' hR')
  have hle : ‖resSumTilde31 N‖ ≤ (0 : ℝ) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hsub
      (eventually_atTop.mpr ⟨R, fun R' hR' => hbound R' hR'⟩)
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- **§2zZT(3) 被强制的代数关系**：`resSumTilde31 N = 0` 等价地给出
五个 `opaque` 常数之间的一个线性关系。 -/
theorem g0_eq_of_resSumTilde31_eq_zero {N : ℕ} (h : resSumTilde31 N = 0) :
    (g0 : ℂ) = (res31Two N) - ∑ ρ ∈ zetaZeros,
      ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ) + (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))) := by
  classical
  unfold resSumTilde31 at h
  have h1 : (-(res31Two N)) + ((g0 : ℂ) + ∑ ρ ∈ zetaZeros,
      ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ) +
        (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)))) = 0 := by
    rw [← add_assoc]; exact h
  have h2 : (res31Two N) = (g0 : ℂ) + ∑ ρ ∈ zetaZeros,
      ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ) +
        (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))) := neg_add_eq_zero.mp h1
  exact (eq_sub_iff_add_eq).mpr h2.symm

/-- **§2zZT(4) 模型侧积分为零**：留数和消失时，模型在任何包住极点的圆上积分为零，
于是与 `∮ D31 = 0` 一致——围道移动在此闭合。 -/
theorem circleIntegral_tildeD31_eq_zero_of_resSum_eq_zero {N : ℕ} {c : ℂ} {R : ℝ}
    (hR : (0 : ℝ) < R) (h2 : (2 : ℂ) ∈ Metric.ball c R) (h1 : (1 : ℂ) ∈ Metric.ball c R)
    (hS : ∀ ρ ∈ zetaZeros, ρ ∈ Metric.ball c R ∧ (1 : ℂ) + ρ ∈ Metric.ball c R)
    (h : resSumTilde31 N = 0) : ∮ (z : ℂ) in C(c, R), tildeD31 N z = 0 := by
  classical
  rw [circleIntegral_tildeD31_eq_two_pi_I_mul_resSumTilde31 (N := N) hR h2 h1 hS, h, mul_zero]

/-- **§2zZT(5) 二次衰减 ⟹ 模型留数和为零**。 -/
theorem resSumTilde31_eq_zero_of_quad_decay {N : ℕ} {c : ℂ} {R : ℝ}
    (hR : (0 : ℝ) < R) (h2 : (2 : ℂ) ∈ Metric.ball c R) (h1 : (1 : ℂ) ∈ Metric.ball c R)
    (hS : ∀ ρ ∈ zetaZeros, ρ ∈ Metric.ball c R ∧ (1 : ℂ) + ρ ∈ Metric.ball c R) (C : ℝ)
    (hE : ∀ R' : ℝ, R ≤ R' → ∀ z ∈ Metric.sphere c R',
      ‖D31 N z - tildeD31 N z‖ ≤ C / R' ^ (2 : ℕ)) :
    resSumTilde31 N = 0 := by
  classical
  have hlim : Filter.Tendsto (fun R' : ℝ => R' * (C / R' ^ (2 : ℕ))) atTop (nhds 0) := by
    have heq : (fun R' : ℝ => R' * (C / R' ^ (2 : ℕ))) = (fun R' : ℝ => C / R') := by
      funext R'
      rw [pow_two]
      field_simp
    rw [heq]
    exact tendsto_const_nhds.div_atTop tendsto_id
  refine resSumTilde31_eq_zero_of_decaying_circle_error (N := N) hR h2 h1 hS
    (fun R' => C / R' ^ (2 : ℕ)) ?_ hlim
  intro R' hR' z hz
  exact hE R' hR' z hz

/-! ## §2zZU 矩形几何上的留数提取
把 §2zZS 的「圆版模型留数定理」搬到论文自己的矩形 `□_{a,b,T}` 上：
先建立单极点核沿四条边的可积性与边界积分可加性，再证明
一阶极点贡献 `(2πi)·c`、二阶极点贡献 `0`。 -/ 

/-- **§2zZU(1)** 矩形 `□_{a,b,T} = [a,b] × [-T,T]` 四条边上的可积性打包。 -/
def rectEdgesIntegrable (f : ℂ → ℂ) (a b T : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + (-T) * I)) volume a b ∧
  IntervalIntegrable (fun x : ℝ => f (x + T * I)) volume a b ∧
  IntervalIntegrable (fun t : ℝ => f (b + t * I)) volume (-T) T ∧
  IntervalIntegrable (fun t : ℝ => f (a + t * I)) volume (-T) T

theorem rectEdgesIntegrable.add {f g : ℂ → ℂ} {a b T : ℝ}
    (hf : rectEdgesIntegrable f a b T) (hg : rectEdgesIntegrable g a b T) :
    rectEdgesIntegrable (f + g) a b T :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, hf.2.2.1.add hg.2.2.1, hf.2.2.2.add hg.2.2.2⟩

theorem rectEdgesIntegrable.sum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ) {a b T : ℝ}
    (hf : ∀ i ∈ S, rectEdgesIntegrable (f i) a b T) :
    rectEdgesIntegrable (fun s => ∑ i ∈ S, f i s) a b T := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (fun x : ℝ => ∑ i ∈ S, (fun s : ℂ => f i s) (x + (-T) * I))
      = (∑ i ∈ S, fun x : ℝ => (fun s : ℂ => f i s) (x + (-T) * I)) := by
      funext x; rw [Finset.sum_apply]
    rw [h1]
    exact IntervalIntegrable.sum S (fun i hi => (hf i hi).1)
  · have h1 : (fun x : ℝ => ∑ i ∈ S, (fun s : ℂ => f i s) (x + T * I))
      = (∑ i ∈ S, fun x : ℝ => (fun s : ℂ => f i s) (x + T * I)) := by
      funext x; rw [Finset.sum_apply]
    rw [h1]
    exact IntervalIntegrable.sum S (fun i hi => (hf i hi).2.1)
  · have h1 : (fun t : ℝ => ∑ i ∈ S, (fun s : ℂ => f i s) (b + t * I))
      = (∑ i ∈ S, fun t : ℝ => (fun s : ℂ => f i s) (b + t * I)) := by
      funext t; rw [Finset.sum_apply]
    rw [h1]
    exact IntervalIntegrable.sum S (fun i hi => (hf i hi).2.2.1)
  · have h1 : (fun t : ℝ => ∑ i ∈ S, (fun s : ℂ => f i s) (a + t * I))
      = (∑ i ∈ S, fun t : ℝ => (fun s : ℂ => f i s) (a + t * I)) := by
      funext t; rw [Finset.sum_apply]
    rw [h1]
    exact IntervalIntegrable.sum S (fun i hi => (hf i hi).2.2.2)

/-- **§2zZU(2)** 用打包形式写出的矩形边界积分可加性。 -/
theorem rectBoundary_add' {f g : ℂ → ℂ} {a b T : ℝ}
    (hf : rectEdgesIntegrable f a b T) (hg : rectEdgesIntegrable g a b T) :
    rectBoundary (f + g) a b T = rectBoundary f a b T + rectBoundary g a b T :=
  rectBoundary_add f g a b T hf.1 hf.2.1 hf.2.2.1 hf.2.2.2 hg.1 hg.2.1 hg.2.2.1 hg.2.2.2

theorem rectBoundary_sum_five {f g h i j : ℂ → ℂ} {a b T : ℝ}
    (hf : rectEdgesIntegrable f a b T) (hg : rectEdgesIntegrable g a b T)
    (hh : rectEdgesIntegrable h a b T) (hi : rectEdgesIntegrable i a b T)
    (hj : rectEdgesIntegrable j a b T) :
    rectBoundary (f + (g + (h + (i + j)))) a b T
      = rectBoundary f a b T
        + (rectBoundary g a b T + (rectBoundary h a b T
          + (rectBoundary i a b T + rectBoundary j a b T))) := by
  classical
  rw [rectBoundary_add' (f := f) (g := g + (h + (i + j))) (a := a) (b := b) (T := T)
    hf (hg.add (hh.add (hi.add hj)))]
  rw [rectBoundary_add' (f := g) (g := h + (i + j)) (a := a) (b := b) (T := T)
    hg (hh.add (hi.add hj))]
  rw [rectBoundary_add' (f := h) (g := i + j) (a := a) (b := b) (T := T) hh (hi.add hj)]
  rw [rectBoundary_add' (f := i) (g := j) (a := a) (b := b) (T := T) hi hj]

/-- **§2zZU(3)** 路径参数化的边可积性。把「沿哪条边走」抽象成一个连续映射 `g : ℝ → ℂ`，
好处是下游使用时 `g` 由目标项直接反向匹配得到，不必重新 Elaborate 出 `x + (-T) * I`
这种具体形状：`(↑(-T) : ℂ) = ⟨-T, 0⟩` 与 `-↑T = ⟨-T, -0⟩` 因为实数取负不定义性地归零
（`-0 ≠ (0 : ℝ)`，实数是 Cauchy 序列的商）而**不是**可定义相等的；只要让 Lean 从
`t : ℝ` 反解 `t := -T`，就会撞上这个形状冲突。 -/
theorem intervalIntegrable_mul_inv_sub_comp {c w : ℂ} {g : ℝ → ℂ}
    (hg : Continuous g) (hne : ∀ x, g x ≠ w) (a b : ℝ) :
    IntervalIntegrable (fun x => c * (g x - w)⁻¹) volume a b := by
  have hcont : Continuous (fun x : ℝ => c * (g x - w)⁻¹) :=
    continuous_const.mul ((hg.sub continuous_const).inv₀ (fun x => sub_ne_zero.mpr (hne x)))
  exact hcont.intervalIntegrable a b

/-- **§2zZU(3b)** 二阶极点核的版本：先把 `y ^ (−2)` 写成 `y⁻¹ · y⁻¹`，
再走连续性——`zpow` 在一般拓扑空间里没有直接的连续性引理。 -/
theorem intervalIntegrable_mul_inv_sub_comp_two {c w : ℂ} {g : ℝ → ℂ}
    (hg : Continuous g) (hne : ∀ x, g x ≠ w) (a b : ℝ) :
    IntervalIntegrable (fun x => c * (g x - w) ^ (-2 : ℤ)) volume a b := by
  classical
  have heq : (fun x : ℝ => c * (g x - w) ^ (-2 : ℤ))
      = (fun x : ℝ => c * ((g x - w) ⁻¹ * (g x - w)⁻¹)) := by
    funext x
    rw [zpow_neg, zpow_ofNat, ← inv_pow, pow_two]
  rw [heq]
  have hinv : Continuous (fun x : ℝ => (g x - w)⁻¹) :=
    (hg.sub continuous_const).inv₀ (fun x => sub_ne_zero.mpr (hne x))
  have hcont : Continuous (fun x : ℝ => c * ((g x - w)⁻¹ * (g x - w)⁻¹)) :=
    continuous_const.mul (hinv.mul hinv)
  exact hcont.intervalIntegrable a b

/-- **§2zZU(4) 矩形上的留数提取**：极点严格在矩形内部时 `c/(s-w)` 的边界积分是
`(2πi)·c`；二阶极点项为零。这是 §2zZS 圆版留数定理在论文矩形几何 `□_{ε,T}` 中的对应物。 -/
theorem rectBoundary_mul_inv_sub_eq_two_pi_I {c w : ℂ} {a b T : ℝ}
    (ha : a < w.re) (hb : w.re < b) (hT1 : -T < w.im) (hT2 : w.im < T) :
    rectBoundary (fun s => c * (s - w)⁻¹) a b T = (2 * (Real.pi : ℂ) * I : ℂ) * c := by
  classical
  have hbase : rectBoundary (fun s : ℂ => (s - w)⁻¹) a b T = (2 * (Real.pi : ℂ) * I : ℂ) := by
    rw [show (fun s : ℂ => (s - w)⁻¹) = (fun s : ℂ => 1 / (s - w)) from by
      funext s
      rw [one_div]]
    convert rectBoundary_inv_sub_complex_eq_two_pi_I w ha hb hT1 hT2 using 1
  have hsmul : rectBoundary (fun s : ℂ => c * (s - w)⁻¹) a b T
      = c * rectBoundary (fun s : ℂ => (s - w)⁻¹) a b T := by
    rw [show (fun s : ℂ => c * (s - w)⁻¹) = (fun s : ℂ => c • (s - w)⁻¹) from rfl]
    rw [rectBoundary_smul, smul_eq_mul]
  rw [hsmul, hbase, mul_comm]

theorem rectBoundary_mul_inv_sub_zpow_neg_two_eq_zero {c w : ℂ} {a b T : ℝ}
    (ha : a < w.re) (hb : w.re < b) (hT1 : -T < w.im) (hT2 : w.im < T) :
    rectBoundary (fun s => c * (s - w) ^ (-2 : ℤ)) a b T = 0 := by
  classical
  have hbase : rectBoundary (fun s : ℂ => (s - w) ^ (-2 : ℤ)) a b T = 0 := by
    rw [show (fun s : ℂ => (s - w) ^ (-2 : ℤ)) = (fun s : ℂ => 1 / (s - w) ^ 2) from by
      funext s
      rw [zpow_neg, zpow_ofNat, ← one_div]]
    exact rectBoundary_inv_sub_sq_eq_zero w ha hb hT1 hT2
  have hsmul : rectBoundary (fun s : ℂ => c * (s - w) ^ (-2 : ℤ)) a b T
      = c * rectBoundary (fun s : ℂ => (s - w) ^ (-2 : ℤ)) a b T := by
    rw [show (fun s : ℂ => c * (s - w) ^ (-2 : ℤ)) = (fun s : ℂ => c • (s - w) ^ (-2 : ℤ)) from rfl]
    rw [rectBoundary_smul, smul_eq_mul]
  rw [hsmul, hbase, mul_zero]

/-- **§2zZU(6)** 矩形严格包住 §2zZS 的全部一阶极点集
`{2, 1} ∪ {ρ, 1+ρ | ρ ∈ zetaZeros}`。 -/
def rectStrictsPoles31 (a b T : ℝ) : Prop :=
  (a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    ∧ (a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T)
    ∧ (∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T)
    ∧ (∀ ρ ∈ zetaZeros, a < ((1 : ℂ) + ρ).re ∧ ((1 : ℂ) + ρ).re < b
      ∧ -T < ((1 : ℂ) + ρ).im ∧ ((1 : ℂ) + ρ).im < T)

theorem rectBoundary_princTwo31_eq {N : ℕ} {a b T : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T) :
    rectBoundary (princTwo31 N) a b T
      = (2 * (Real.pi : ℂ) * I : ℂ) * (-(res31Two N)) := by
  classical
  rw [show (princTwo31 N : ℂ → ℂ) = (fun s : ℂ => (-(res31Two N)) * (s - (2 : ℂ))⁻¹) from rfl]
  exact rectBoundary_mul_inv_sub_eq_two_pi_I h2.1 h2.2.1 h2.2.2.1 h2.2.2.2

theorem rectBoundary_princOne31_eq {N : ℕ} {a b T : ℝ}
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T) :
    rectBoundary (princOne31 N) a b T = (2 * (Real.pi : ℂ) * I : ℂ) * (g0 : ℂ) := by
  classical
  rw [show (princOne31 N : ℂ → ℂ) = (fun s : ℂ => (g0 : ℂ) * (s - (1 : ℂ))⁻¹) from rfl]
  exact rectBoundary_mul_inv_sub_eq_two_pi_I h1.1 h1.2.1 h1.2.2.1 h1.2.2.2

/-- **§2zZU(7)** 五项主部留数之和的代数展开。 -/
theorem two_pi_I_mul_resSumTilde31_eq (N : ℕ) :
    (2 * (Real.pi : ℂ) * I : ℂ) * resSumTilde31 N
      = (2 * (Real.pi : ℂ) * I : ℂ) * (-(res31Two N))
        + ((2 * (Real.pi : ℂ) * I : ℂ) * (g0 : ℂ)
          + ((2 * (Real.pi : ℂ) * I : ℂ) * ∑ ρ ∈ zetaZeros,
              (zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)
            + (2 * (Real.pi : ℂ) * I : ℂ) * ∑ ρ ∈ zetaZeros,
                (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)))) := by
  classical
  unfold resSumTilde31
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  try ring


/-! ## §2zZV 矩形围道上的装配与围道移动

把 §2zZU 的单极点留数提取装配到模型 `D̃_{3,1}` 上：先证明「所有极点严格在矩形内」
这一几何假设 `rectStrictsPoles31` 足以给出
`rectBoundary (fun s => D̃_{3,1}(N,s)) a b T = (2πi)·resSumTilde31 N`，
再推出论文 Appendix B 围道移动所需的「同一极点集的两个矩形边界积分相等」。
 -/

/-- **§2zZV(1)** 单极点核 `c/(s-w)` 沿矩形四边可积（极点严格在矩形内部）。 -/
theorem rectEdgesIntegrable_mul_inv_sub {c w : ℂ} {a b T : ℝ}
    (ha : a < w.re) (hb : w.re < b) (hT1 : -T < w.im) (hT2 : w.im < T) :
    rectEdgesIntegrable (fun s => c * (s - w)⁻¹) a b T := by
  classical
  refine ⟨intervalIntegrable_mul_inv_sub_comp ?_ ?_ a b,
    intervalIntegrable_mul_inv_sub_comp ?_ ?_ a b,
    intervalIntegrable_mul_inv_sub_comp ?_ ?_ (-T) T,
    intervalIntegrable_mul_inv_sub_comp ?_ ?_ (-T) T⟩
  · continuity
  · intro x h
    have := congrArg Complex.im h
    simp at this
    linarith
  · continuity
  · intro x h
    have := congrArg Complex.im h
    simp at this
    linarith
  · continuity
  · intro t h
    have := congrArg Complex.re h
    simp at this
    linarith
  · continuity
  · intro t h
    have := congrArg Complex.re h
    simp at this
    linarith

/-- **§2zZV(1b)** 二阶极点核沿矩形四边可积。 -/
theorem rectEdgesIntegrable_mul_inv_sub_two {c w : ℂ} {a b T : ℝ}
    (ha : a < w.re) (hb : w.re < b) (hT1 : -T < w.im) (hT2 : w.im < T) :
    rectEdgesIntegrable (fun s => c * (s - w) ^ (-2 : ℤ)) a b T := by
  classical
  refine ⟨intervalIntegrable_mul_inv_sub_comp_two ?_ ?_ a b,
    intervalIntegrable_mul_inv_sub_comp_two ?_ ?_ a b,
    intervalIntegrable_mul_inv_sub_comp_two ?_ ?_ (-T) T,
    intervalIntegrable_mul_inv_sub_comp_two ?_ ?_ (-T) T⟩
  · continuity
  · intro x h
    have := congrArg Complex.im h
    simp at this
    linarith
  · continuity
  · intro x h
    have := congrArg Complex.im h
    simp at this
    linarith
  · continuity
  · intro t h
    have := congrArg Complex.re h
    simp at this
    linarith
  · continuity
  · intro t h
    have := congrArg Complex.re h
    simp at this
    linarith

/-- **§2zZV(2)** 有限个一阶极点的一般矩形留数定理：所有极点严格在矩形内时
边界积分等于 `(2πi) · (留数系数和)`。这是 §2zZS(2) 圆版命题的矩形对应物，
也是把整族 `ρ`-主部一次性积分起来的唯一入口。 -/
theorem rectBoundary_finset_sum_mul_inv {ι : Type*} (S : Finset ι) (a b : ι → ℂ) {A B T : ℝ}
    (h : ∀ i ∈ S, A < (b i).re ∧ (b i).re < B ∧ -T < (b i).im ∧ (b i).im < T) :
    rectBoundary (fun s => ∑ i ∈ S, a i * (s - b i)⁻¹) A B T
      = (2 * (Real.pi : ℂ) * I : ℂ) * ∑ i ∈ S, a i := by
  classical
  have hb : ∀ i ∈ S, IntervalIntegrable
      (fun x : ℝ => a i * ((x + (-T) * I) - b i)⁻¹) volume A B := by
    intro i hi
    refine intervalIntegrable_mul_inv_sub_comp ?_ ?_ A B
    · continuity
    · intro x hx
      have := congrArg Complex.im hx
      simp at this
      linarith [h i hi]
  have ht : ∀ i ∈ S, IntervalIntegrable
      (fun x : ℝ => a i * ((x + T * I) - b i)⁻¹) volume A B := by
    intro i hi
    refine intervalIntegrable_mul_inv_sub_comp ?_ ?_ A B
    · continuity
    · intro x hx
      have := congrArg Complex.im hx
      simp at this
      linarith [h i hi]
  have hr : ∀ i ∈ S, IntervalIntegrable
      (fun t : ℝ => a i * ((B + t * I) - b i)⁻¹) volume (-T) T := by
    intro i hi
    refine intervalIntegrable_mul_inv_sub_comp ?_ ?_ (-T) T
    · continuity
    · intro t ht'
      have := congrArg Complex.re ht'
      simp at this
      linarith [h i hi]
  have hl : ∀ i ∈ S, IntervalIntegrable
      (fun t : ℝ => a i * ((A + t * I) - b i)⁻¹) volume (-T) T := by
    intro i hi
    refine intervalIntegrable_mul_inv_sub_comp ?_ ?_ (-T) T
    · continuity
    · intro t ht'
      have := congrArg Complex.re ht'
      simp at this
      linarith [h i hi]
  refine Eq.trans (rectBoundary_finset_sum S (fun i s => a i * (s - b i)⁻¹) A B T hb ht hr hl) ?_
  rw [Finset.sum_congr rfl (fun i hi =>
    rectBoundary_mul_inv_sub_eq_two_pi_I (h i hi).1 (h i hi).2.1 (h i hi).2.2.1 (h i hi).2.2.2)]
  exact (Finset.mul_sum _ _ _).symm

/-- **§2zZV(3)** `s = 1 + ρ` 那一族极点在主部 `princRho31 N` 上的矩形留数。 -/
theorem rectBoundary_princRho31_eq {N : ℕ} {a b T : ℝ}
    (h : ∀ ρ ∈ zetaZeros, a < ((1 : ℂ) + ρ).re ∧ ((1 : ℂ) + ρ).re < b
      ∧ -T < ((1 : ℂ) + ρ).im ∧ ((1 : ℂ) + ρ).im < T) :
    rectBoundary (princRho31 N) a b T
      = (2 * (Real.pi : ℂ) * I : ℂ) * ∑ ρ ∈ zetaZeros,
          (zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ) := by
  classical
  rw [show (princRho31 N : ℂ → ℂ)
      = (fun s : ℂ => ∑ ρ ∈ zetaZeros,
          ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (s - ((1 : ℂ) + ρ))⁻¹) from rfl]
  rw [rectBoundary_finset_sum_mul_inv zetaZeros
    (fun ρ => (zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) (fun ρ => (1 : ℂ) + ρ) h]

/-- **§2zZV(4)** `s = ρ` 那一族极点在主部 `princRho031 N` 上的矩形留数。 -/
theorem rectBoundary_princRho031_eq {N : ℕ} {a b T : ℝ}
    (h : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T) :
    rectBoundary (princRho031 N) a b T
      = (2 * (Real.pi : ℂ) * I : ℂ) * ∑ ρ ∈ zetaZeros,
          (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) := by
  classical
  rw [show (princRho031 N : ℂ → ℂ)
      = (fun s : ℂ => ∑ ρ ∈ zetaZeros,
          (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * (s - ρ)⁻¹) from rfl]
  rw [rectBoundary_finset_sum_mul_inv zetaZeros
    (fun ρ => (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))) (fun ρ => ρ) h]

/-- **§2zZV(5)** 二阶主部首项之和沿矩形边界的积分为零（二阶极点没有留数）。 -/
theorem rectBoundary_princDbl31_eq_zero {N : ℕ} {a b T : ℝ}
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T)
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T) :
    rectBoundary (princDbl31 N) a b T = 0 := by
  classical
  have hb1 : rectEdgesIntegrable
      (fun s : ℂ => (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * (s - (1 : ℂ)) ^ (-2 : ℤ))
      a b T :=
    rectEdgesIntegrable_mul_inv_sub_two h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
  have hb2 : rectEdgesIntegrable
      (fun s : ℂ => ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * (s - (2 : ℂ)) ^ (-2 : ℤ))
      a b T :=
    rectEdgesIntegrable_mul_inv_sub_two h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
  have hdef : (princDbl31 N : ℂ → ℂ)
      = (fun s : ℂ => (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * (s - (1 : ℂ)) ^ (-2 : ℤ))
        + (fun s : ℂ => ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ))
          * (s - (2 : ℂ)) ^ (-2 : ℤ)) := rfl
  rw [hdef]
  rw [rectBoundary_add' (a := a) (b := b) (T := T) hb1 hb2]
  rw [rectBoundary_mul_inv_sub_zpow_neg_two_eq_zero h1.1 h1.2.1 h1.2.2.1 h1.2.2.2,
    rectBoundary_mul_inv_sub_zpow_neg_two_eq_zero h2.1 h2.2.1 h2.2.2.1 h2.2.2.2]
  exact add_zero _

/-- **§2zZV(6) 矩形版模型留数定理**：矩形严格包住 `{2, 1} ∪ {ρ, 1+ρ}` 时
`rectBoundary (fun s => D̃_{3,1}(N,s)) a b T = (2πi)·resSumTilde31 N`。
这是 §2zZS(9) 圆版定理在论文 `□_{ε,T}` 几何上的对应物，也是围道移动的代数核心：
只要两个矩形都包住同一极点集，模型侧的边界积分就相同。 -/
theorem rectBoundary_tildeD31_eq_two_pi_I_mul_resSumTilde31 {N : ℕ} {a b T : ℝ}
    (h : rectStrictsPoles31 a b T) :
    rectBoundary (fun s : ℂ => tildeD31 N s) a b T
      = (2 * (Real.pi : ℂ) * I : ℂ) * resSumTilde31 N := by
  classical
  have h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T := h.1
  have h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T := h.2.1
  have hρ : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T := h.2.2.1
  have h1ρ : ∀ ρ ∈ zetaZeros, a < ((1 : ℂ) + ρ).re ∧ ((1 : ℂ) + ρ).re < b
      ∧ -T < ((1 : ℂ) + ρ).im ∧ ((1 : ℂ) + ρ).im < T := h.2.2.2
  have hb2 : rectEdgesIntegrable (princTwo31 N) a b T := by
    rw [show (princTwo31 N : ℂ → ℂ) = (fun s : ℂ => (-(res31Two N)) * (s - (2 : ℂ))⁻¹) from rfl]
    exact rectEdgesIntegrable_mul_inv_sub h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
  have hb1 : rectEdgesIntegrable (princOne31 N) a b T := by
    rw [show (princOne31 N : ℂ → ℂ) = (fun s : ℂ => (g0 : ℂ) * (s - (1 : ℂ))⁻¹) from rfl]
    exact rectEdgesIntegrable_mul_inv_sub h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
  have hbR : rectEdgesIntegrable (princRho31 N) a b T := by
    rw [show (princRho31 N : ℂ → ℂ)
        = (fun s : ℂ => ∑ ρ ∈ zetaZeros,
            ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (s - ((1 : ℂ) + ρ))⁻¹) from rfl]
    refine rectEdgesIntegrable.sum zetaZeros
      (fun ρ s => ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (s - ((1 : ℂ) + ρ))⁻¹) ?_
    exact fun ρ hrho => rectEdgesIntegrable_mul_inv_sub (h1ρ ρ hrho).1 (h1ρ ρ hrho).2.1
      (h1ρ ρ hrho).2.2.1 (h1ρ ρ hrho).2.2.2
  have hbR0 : rectEdgesIntegrable (princRho031 N) a b T := by
    rw [show (princRho031 N : ℂ → ℂ)
        = (fun s : ℂ => ∑ ρ ∈ zetaZeros,
            (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * (s - ρ)⁻¹) from rfl]
    refine rectEdgesIntegrable.sum zetaZeros
      (fun ρ s => (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * (s - ρ)⁻¹) ?_
    exact fun ρ hrho => rectEdgesIntegrable_mul_inv_sub (hρ ρ hrho).1 (hρ ρ hrho).2.1
      (hρ ρ hrho).2.2.1 (hρ ρ hrho).2.2.2
  have hbD : rectEdgesIntegrable (princDbl31 N) a b T := by
    rw [show (princDbl31 N : ℂ → ℂ)
        = (fun s : ℂ => (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ))
          * (s - (1 : ℂ)) ^ (-2 : ℤ))
          + (fun s : ℂ => ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ))
            * (s - (2 : ℂ)) ^ (-2 : ℤ)) from rfl]
    exact (rectEdgesIntegrable_mul_inv_sub_two h1.1 h1.2.1 h1.2.2.1 h1.2.2.2).add
      (rectEdgesIntegrable_mul_inv_sub_two h2.1 h2.2.1 h2.2.2.1 h2.2.2.2)
  rw [two_pi_I_mul_resSumTilde31_eq N]
  rw [show (fun s : ℂ => tildeD31 N s)
      = princTwo31 N + (princOne31 N + (princRho31 N + (princRho031 N + princDbl31 N))) from
      funext (fun s => tildeD31_eq_princ_parts N s)]
  rw [rectBoundary_sum_five (a := a) (b := b) (T := T) hb2 hb1 hbR hbR0 hbD]
  rw [rectBoundary_princTwo31_eq h2, rectBoundary_princOne31_eq h1,
    rectBoundary_princRho31_eq h1ρ, rectBoundary_princRho031_eq hρ,
    rectBoundary_princDbl31_eq_zero h1 h2]
  rw [add_zero]

/-- **§2zZV(7) 围道移动引理**：两个矩形都严格包住同一极点集时，模型
`D̃_{3,1}(N,·)` 沿它们边界的积分相等——把竖线围道换成论文横线矩形时
模型侧真正需要的那一步（`Φ` 权重侧的可积性另计）。 -/
theorem rectBoundary_tildeD31_independent_of_rect {N : ℕ} {a b T a' b' T' : ℝ}
    (h : rectStrictsPoles31 a b T) (h' : rectStrictsPoles31 a' b' T') :
    rectBoundary (fun s : ℂ => tildeD31 N s) a b T
      = rectBoundary (fun s : ℂ => tildeD31 N s) a' b' T' := by
  rw [rectBoundary_tildeD31_eq_two_pi_I_mul_resSumTilde31 h,
    rectBoundary_tildeD31_eq_two_pi_I_mul_resSumTilde31 h']

/-- **§2zZV(8)** 围道移动的差值形式：两次矩形边界积分之差为零。 -/
theorem rectBoundary_tildeD31_sub_eq_zero_of_two_rects {N : ℕ} {a b T a' b' T' : ℝ}
    (h : rectStrictsPoles31 a b T) (h' : rectStrictsPoles31 a' b' T') :
    rectBoundary (fun s : ℂ => tildeD31 N s) a b T
      - rectBoundary (fun s : ℂ => tildeD31 N s) a' b' T' = 0 := by
  rw [sub_eq_zero, rectBoundary_tildeD31_independent_of_rect h h']

/-! ## §2zZW 带 Φ 权的围道移动

§2zZV 的留数提取是不带 `Φ` 权的模型版；本节把同一几何假设
`rectStrictsPoles31` 用在真实缺口被积函数 `tildeD31 N · Φ N` 上，
得到围道移动引理，并推出缺口 `typeI_perronRectInversion_o` 的围道无关性。
 -/

/-- **§2zZW(1)** 把 §2zZU(6) 的四组合取假设打包成 `rectStrictsPoles31` 形式，
便于与 `centeredTildeD31_full_residue` 对接。 -/
theorem rectStrictsPoles31.elim {a b T : ℝ} (h : rectStrictsPoles31 a b T) :
    (a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
      ∧ (a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T)
      ∧ (∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T)
      ∧ (∀ ρ ∈ zetaZeros, a < (1 + ρ).re ∧ (1 + ρ).re < b
        ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T) := h

/-- **§2zZW(2) 带 `Φ` 权的矩形留数定理**（`Φ` = `centeredResiduePhiExt N`，全纯核）。
右端只依赖 `N`，与矩形 `(a,b,T)` 无关——这是围道移动的关键结构。 -/
theorem rectBoundary_tildeD31_mulPhi_eq_two_pi_I {N : ℕ} {a b T : ℝ}
    (h : rectStrictsPoles31 a b T) :
    rectBoundary (fun s => tildeD31 N s * centeredResiduePhiExt N s) a b T
      = (2 * Real.pi * Complex.I : ℂ)
        * (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N) :=
  centeredTildeD31_full_residue N h.1 h.2.1 h.2.2.1 (h.2.2.2)

/-- **§2zZW(3) 围道移动（带 `Φ` 权的真实 Perron 被积函数）**：
两个矩形都严格包住同一极点集时，
`rectBoundary (tildeD31 N · Φ N)` 相同。这正是缺口
`typeI_perronRectInversion_o` 里出现的被积函数，而不只是 §2zZV(6) 的裸模型。 -/
theorem rectBoundary_tildeD31_mulPhi_independent_of_rect {N : ℕ} {a b T a' b' T' : ℝ}
    (h : rectStrictsPoles31 a b T) (h' : rectStrictsPoles31 a' b' T') :
    rectBoundary (fun s => tildeD31 N s * centeredResiduePhiExt N s) a b T
      = rectBoundary (fun s => tildeD31 N s * centeredResiduePhiExt N s) a' b' T' := by
  rw [rectBoundary_tildeD31_mulPhi_eq_two_pi_I h,
    rectBoundary_tildeD31_mulPhi_eq_two_pi_I h']

/-- **§2zZW(4)** 围道移动的差值形式（带 `Φ` 权）。 -/
theorem rectBoundary_tildeD31_mulPhi_sub_eq_zero_of_two_rects {N : ℕ}
    {a b T a' b' T' : ℝ} (h : rectStrictsPoles31 a b T) (h' : rectStrictsPoles31 a' b' T') :
    rectBoundary (fun s => tildeD31 N s * centeredResiduePhiExt N s) a b T
      - rectBoundary (fun s => tildeD31 N s * centeredResiduePhiExt N s) a' b' T' = 0 := by
  rw [sub_eq_zero, rectBoundary_tildeD31_mulPhi_independent_of_rect h h']

/-- **§2zZW(5) 缺口的围道无关性**：截断 Perron 反转缺口
`typeI_perronRectInversion_o` 只对**矩形类**说话——若两个矩形都严格包住极点集，
则缺口在两者上等价的。于是 `Vmin_31_perron_axiom` 剩下的那一条解析输入
不再依赖论文里选哪条横线、哪对竖边。 -/
theorem typeI_perronRectInversion_o_independent_of_rect {a b T a' b' T' : ℝ}
    (h : rectStrictsPoles31 a b T) (h' : rectStrictsPoles31 a' b' T') :
    typeI_perronRectInversion_o a b T ↔ typeI_perronRectInversion_o a' b' T' := by
  classical
  have hfun : (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1
        - rectBoundary (fun s => tildeD31 N s * centeredResiduePhiExt N s) a b T
          / (2 * (Real.pi : ℂ) * Complex.I)‖ / ((N : ℝ) / logN N))
      = (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1
        - rectBoundary (fun s => tildeD31 N s * centeredResiduePhiExt N s) a' b' T'
          / (2 * (Real.pi : ℂ) * Complex.I)‖ / ((N : ℝ) / logN N)) := by
    funext N
    rw [rectBoundary_tildeD31_mulPhi_independent_of_rect (N := N) h h']
  constructor
  · intro hg
    unfold typeI_perronRectInversion_o at hg ⊢
    rw [← hfun]
    exact hg
  · intro hg
    unfold typeI_perronRectInversion_o at hg ⊢
    rw [hfun]
    exact hg

/-! ## §2zZX 把围道从缺口里彻底消掉

§2zZW(2) 给出（在几何假设 `rectStrictsPoles31` 下的）**精确**等式
`rectBoundary(tildeD31·Φ; a,b,T)/(2πi) = centeredExplicitResidue + centeredR1 + centeredRhoResidue`，
与 `N` 的渐近无关。把它代入 §2yy 的具名缺口，就得到一个不含任何围道积分的等价陈述：
缺口只是「主弧上的 `V^{(3,1)}` 与三个留数和之差是 `o(N/log N)`」。
于是 `Vmin_31_perron_axiom` 里剩余的解析内容全部落在**指数和的均值**上，
不再落在围道/留数上。本节不引入新假设、不使用公理本身。 -/

/-- **§2zZX(1) 缺口的去围道等价式**：在 `rectStrictsPoles31` 下，截断 Perron 反转缺口
`typeI_perronRectInversion_o` 等价于一个**完全不含围道积分**的算术断言——
`V^{(3,1)}` 与三个留数和之差的 `o(N/log N)`。 -/
theorem typeI_perronRectInversion_o_eq_residueForm {a b T : ℝ}
    (h : rectStrictsPoles31 a b T) :
    typeI_perronRectInversion_o a b T ↔
      Tendsto (fun N : ℕ =>
          ‖VminComp (majorArcs N) N 3 1
            - (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N)‖
          / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  classical
  -- §2zZW(2) 逐点（对每个 N）成立，故可直接在范数内部替换被积式的值。
  have hres : ∀ N : ℕ, rectBoundary
        (fun s => tildeD31 N s * centeredResiduePhiExt N s) a b T
        / (2 * (Real.pi : ℂ) * Complex.I)
      = centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N := by
    intro N
    rw [rectBoundary_tildeD31_mulPhi_eq_two_pi_I (N := N) h]
    exact mul_div_cancel_left₀ _ Goldbach.TypeIReduction.two_pi_I_ne_zero
  have hfun : (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1
        - rectBoundary (fun s => tildeD31 N s * centeredResiduePhiExt N s) a b T
          / (2 * (Real.pi : ℂ) * Complex.I)‖ / ((N : ℝ) / logN N))
      = (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1
          - (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N)‖
        / ((N : ℝ) / logN N)) := by
    funext N
    rw [hres N]
  constructor
  · intro hg
    unfold typeI_perronRectInversion_o at hg
    rw [hfun] at hg
    exact hg
  · intro hg
    unfold typeI_perronRectInversion_o
    rw [hfun]
    exact hg

/-- **§2zZX(2)** 把 §2yy 的归约改写成「只需算术缺口」的形式：
若 `V^{(3,1)}` 减三个留数和是 `o(N/log N)`，则 `Vmin_31_perron_axiom` 的结论成立。
这是目前把公理内容压到最小的陈述——其中既没有围道积分，也没有 Perron 积分。
公理本身不出现；只继承 §2yy 归约链本来就需要的 `pnt_effective`。 -/
theorem Vmin_31_perron_of_residueFormGap {a b T : ℝ} (h : rectStrictsPoles31 a b T)
    (hg : Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1
          - (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N)‖
        / ((N : ℝ) / logN N)) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_of_perronRectInversion h.1 h.2.1 h.2.2.1 h.2.2.2
    ((typeI_perronRectInversion_o_eq_residueForm h).mpr hg)

/-- **§2zZX(3)** 直通 Theorem 19.6 的目标：算术缺口 + 零点落在临界带内（`hZ`，
在仓库里已是定理 `zeta_zeros_critical_strip`，故 §2zZY(7) 把它消掉）⟹
`V^{(3,1)}(N) = o(N/log N)`。全程不使用 `Vmin_31_perron_axiom`，也不出现围道。 -/
theorem Vmin_31_target_of_residueFormGap {a b T : ℝ} (h : rectStrictsPoles31 a b T)
    (hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1)
    (hg : Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1
          - (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N)‖
        / ((N : ℝ) / logN N)) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 3 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_target hZ (Vmin_31_perron_of_residueFormGap h hg)

/-! ## §2zZY 几何假设的落地：一个具体的可用矩形

§2zZU 到 §2zZX 的每一条围道结论都挂在 `rectStrictsPoles31 a b T` 上，而这个假设此前
在仓库里**没有任何具体实例**（`zetaZeros` 是 `noncomputable`，不能 `decide`）。
本节指出它其实可以直接证明：`zetaZeros` 按定义就是
`zetaZerosUpTo zetaTruncRadius`，`zetaTruncRadius = 20`（`Chapter18_PoleCancellation.lean:46,50`），
于是每个零点都满足 `|ρ.im| ≤ 20`；又 `zeta_zeros_critical_strip`
（`Chapter19_ZeroResidual.lean:582`，注记里写明 "formerly an axiom"，现已是定理）
给出 `0 < ρ.re ∧ ρ.re < 1`。取 `(a,b,T) = (-1,3,21)` 即严格包住
`{2,1} ∪ {ρ,1+ρ | ρ ∈ zetaZeros}`。
于是前面所有条件式陈述在本节变成无条件陈述，公理剩余内容被压成
一条不含围道、不含几何假设、不含 RH 型侧条件的算术缺口。 -/

/-- **§2zZY(1)** 零点的截断高度界：`ρ ∈ zetaZeros → -20 ≤ ρ.im ∧ ρ.im ≤ 20`。
来自 `zetaZeros = zetaZerosUpTo zetaTruncRadius` 与 `zetaTruncRadius = 20`
（`Chapter18_PoleCancellation.lean:46,50`），因此是**定义级别**的事实，
不需要任何未证假设。 -/
theorem im_zetaZeros_bounded (ρ : ℂ) (hρ : ρ ∈ zetaZeros) :
    (-20 : ℝ) ≤ ρ.im ∧ ρ.im ≤ (20 : ℝ) := by
  have h := (Goldbach.mem_zetaZerosUpTo.mp hρ).2.2
  rw [zetaTruncRadius] at h
  exact h

/-- **§2zZY(2) 具体矩形**：`rectStrictsPoles31` 不是空假设——`(a,b,T) = (-1,3,21)`
严格包住 `{2,1} ∪ {ρ,1+ρ | ρ ∈ zetaZeros}`。用已证的
`zeta_zeros_critical_strip`（`Chapter19_ZeroResidual.lean:582`，"formerly an axiom"）
与 §2zZY(1) 的截断高度界，几何假设被**彻底 discharge**。 -/
theorem rectStrictsPoles31_witness : rectStrictsPoles31 (-1) 3 21 := by
  classical
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro ρ hρ
    have hstrip := zeta_zeros_critical_strip ρ hρ
    have hheight := im_zetaZeros_bounded ρ hρ
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro ρ hρ
    have hstrip := zeta_zeros_critical_strip ρ hρ
    have hheight := im_zetaZeros_bounded ρ hρ
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Complex.add_re, Complex.one_re]
      linarith
    · simp only [Complex.add_re, Complex.one_re]
      linarith
    · simpa only [Complex.add_im, Complex.one_im, zero_add] using
        (show (-21 : ℝ) < ρ.im by linarith)
    · simpa only [Complex.add_im, Complex.one_im, zero_add] using
        (show ρ.im < (21 : ℝ) by linarith)

/-- **§2zZY(3)** 具体矩形上的带权留数等式（无条件）。 -/
theorem rectBoundary_tildeD31_mulPhi_eq_two_pi_I_witness (N : ℕ) :
    rectBoundary (fun s => tildeD31 N s * centeredResiduePhiExt N s) (-1) 3 21
      = (2 * Real.pi * Complex.I : ℂ)
        * (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N) :=
  rectBoundary_tildeD31_mulPhi_eq_two_pi_I (N := N) rectStrictsPoles31_witness

/-- **§2zZY(4)** 具体矩形上的围道移动（无条件）。 -/
theorem rectBoundary_tildeD31_mulPhi_independent_of_rect_witness {N : ℕ} {a' b' T' : ℝ}
    (h' : rectStrictsPoles31 a' b' T') :
    rectBoundary (fun s => tildeD31 N s * centeredResiduePhiExt N s) (-1) 3 21
      = rectBoundary (fun s => tildeD31 N s * centeredResiduePhiExt N s) a' b' T' :=
  rectBoundary_tildeD31_mulPhi_independent_of_rect rectStrictsPoles31_witness h'

/-- **§2zZY(5)** 缺口的去围道等价式（**无条件**版本）。 -/
theorem typeI_perronRectInversion_o_eq_residueForm_witness :
    typeI_perronRectInversion_o (-1) 3 21 ↔
      Tendsto (fun N : ℕ =>
          ‖VminComp (majorArcs N) N 3 1
            - (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N)‖
          / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  typeI_perronRectInversion_o_eq_residueForm rectStrictsPoles31_witness

/-- **§2zZY(6)** 无几何假设的归约：纯算术缺口 ⟹ `Vmin_31_perron_axiom` 的结论。 -/
theorem Vmin_31_perron_of_residueFormGap_witness
    (hg : Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1
          - (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N)‖
        / ((N : ℝ) / logN N)) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_of_residueFormGap rectStrictsPoles31_witness hg

/-- **§2zZY(7)** 终点形态：只剩一条**不含围道、不含几何假设、不含 RH 型侧条件**的
算术缺口 ⟹ Theorem 19.6 的目标 `V^{(3,1)}(N) = o(N/log N)`。
`zeta_zeros_critical_strip` 在仓库里已是定理，故 `hZ` 不需要作为假设出现。 -/
theorem Vmin_31_target_of_residueFormGap_witness
    (hg : Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1
          - (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N)‖
        / ((N : ℝ) / logN N)) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 3 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_target_of_residueFormGap rectStrictsPoles31_witness
    zeta_zeros_critical_strip hg


/-- **§2zZY(8)** 具体矩形上的**不带权**模型留数等式（无条件）：
§2zZV 的装配在 `(a,b,T) = (-1,3,21)` 上直接可用。 -/
theorem rectBoundary_tildeD31_eq_two_pi_I_mul_resSumTilde31_witness (N : ℕ) :
    rectBoundary (fun s : ℂ => tildeD31 N s) (-1) 3 21
      = (2 * (Real.pi : ℂ) * I : ℂ) * resSumTilde31 N :=
  rectBoundary_tildeD31_eq_two_pi_I_mul_resSumTilde31 rectStrictsPoles31_witness

/-- **§2zZY(9)** §2yy3(2) 的两个具名缺口在具体矩形上的等价式（无条件）：
"矩形边界版 Perron 反转" ⟺ "纸面竖线版 Perron 反转"。 -/
theorem typeI_perronRectInversion_o_iff_paperPerron_witness :
    typeI_perronRectInversion_o (-1) 3 21 ↔ typeI_Vmin_eq_paperPerron_o :=
  typeI_perronRectInversion_o_iff rectStrictsPoles31_witness.1
    rectStrictsPoles31_witness.2.1 rectStrictsPoles31_witness.2.2.1
    rectStrictsPoles31_witness.2.2.2

/-! ## §2zZZ 公理陈述的等价替换（可逆）

§2zZX/§2zZY 说明无围道算术缺口 ⟹ `Vmin_31_perron_axiom` 的结论。本节补上反方向
（用 §2yy 的逆定理 `perronRectInversion_of_Vmin_31_perron`，它吃的是公理的**结论**
而非公理本身），于是得到一个**等价式**：公理要断言的那条渐近关系，与
"主弧上的 `V^{(3,1)}` 减去三个留数和是 `o(N/log N)`" 是同一条陈述。
顺带与论文正文的纸面竖线缺口三方等价。 -/

/-- **§2zZZ(1) 公理结论 ⟺ 无围道算术缺口**。
§2zZX(2) 给了 ⟸；⟹ 由 §2yy 的逆方向
`perronRectInversion_of_Vmin_31_perron`（它吃的是公理的**结论**，不是公理本身）
加上 §2zZX(1) 得到。于是 `Vmin_31_perron_axiom` 的整个陈述可以被替换成
一条只有四个算术量的渐近断言，且这个替换是**可逆**的。 -/
theorem typeI_residueGap_iff_Vmin_31_perron_o {a b T : ℝ} (h : rectStrictsPoles31 a b T) :
    (Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1
          - (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N)‖
        / ((N : ℝ) / logN N)) atTop (nhds 0))
      ↔ (Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖
        / ((N : ℝ) / logN N)) atTop (nhds 0)) := by
  classical
  constructor
  · intro hg
    exact Vmin_31_perron_of_residueFormGap h hg
  · intro hh
    refine (typeI_perronRectInversion_o_eq_residueForm h).mp ?_
    exact perronRectInversion_of_Vmin_31_perron h.1 h.2.1 h.2.2.1 h.2.2.2 hh

/-- **§2zZZ(2)** 具体矩形上的无条件等价式。 -/
theorem typeI_residueGap_iff_Vmin_31_perron_o_witness :
    (Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1
          - (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N)‖
        / ((N : ℝ) / logN N)) atTop (nhds 0))
      ↔ (Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖
        / ((N : ℝ) / logN N)) atTop (nhds 0)) :=
  typeI_residueGap_iff_Vmin_31_perron_o rectStrictsPoles31_witness

/-- **§2zZZ(3)** 也与论文正文的"纸面竖线 Perron 反转"缺口等价
（`typeI_Vmin_eq_paperPerron_iff`，§2yy2）。三个代表元
（留数和、`R₁`、纸面竖线 Perron 积分）给出同一条渐近断言。 -/
theorem typeI_residueGap_iff_paperPerron_o :
    (Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1
          - (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N)‖
        / ((N : ℝ) / logN N)) atTop (nhds 0))
      ↔ typeI_Vmin_eq_paperPerron_o :=
  (typeI_residueGap_iff_Vmin_31_perron_o rectStrictsPoles31_witness).trans
    typeI_Vmin_eq_paperPerron_iff.symm









/-! ## §2zZBB 单一具名剩余缺口 `typeI_majorArcResidueGap_o`

（编号说明：本模块 4282–4318 处已有一批早期小节占用 `§2zZB/§2zZC/§2zZA` 等两位编号，
本阶段续编为 `§2zZBB`，与审计文档 §2zZBB 一节一一对应。）

§2zZX–§2zZY 已经把 `Vmin_31_perron_axiom` 换成"无围道、无常数参数"的残量形式，但那条等价式
仍然带 `a b T` 与 `rectStrictsPoles31` 假设散落在七个 `_witness` 引理里。本节把它们收成一个
**无参命题** `typeI_majorArcResidueGap_o`，并给出三个方向：缺口 ⟹ 公理结论、缺口 ⟹ Theorem 19.6
目标、公理结论 ⟹ 缺口（保证这次改名既没加强也没削弱）。另外 (6) 用已证的
`VminComp31_eq_spectral` 把圆法侧换成显式有限和，说明剩余陈述里**一个积分都不剩**。 -/

/-- **§2zZBB(1) 唯一剩余的具名算术缺口**。
把 §2zZX 的去围道等价式、§2zZY 的矩形 witness、§2zZZ 的可逆替换三者合成
**一条**无参数陈述：主弧上的 `V^{(3,1)}(N)` 与三个留数和之差是 `o(N/log N)`。
这条陈述里没有围道、没有积分、没有几何假设、没有 RH 型侧条件、
也不含 `Vmin_31_perron_axiom`——它就是本仓库目前认定的、公理剩下的全部内容。 -/
def typeI_majorArcResidueGap_o : Prop :=
  Tendsto (fun N : ℕ =>
      ‖VminComp (majorArcs N) N 3 1
        - (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N)‖
      / ((N : ℝ) / logN N)) atTop (nhds 0)

/-- **§2zZBB(2)** 与公理结论的等价性（无条件）。右端就是
`Vmin_31_perron_axiom` 被声明成的那条 `Prop`（`Chapter19_ZeroResidual.lean:644`）
的展开形式；这里只是把它写开，不引入它作为假设，因此替换可逆。 -/
theorem typeI_majorArcResidueGap_o_iff_Vmin_31_perron_conclusion :
    typeI_majorArcResidueGap_o ↔
      (Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
        atTop (nhds 0)) :=
  typeI_residueGap_iff_Vmin_31_perron_o_witness

/-- **§2zZBB(3)** 具名缺口 ⟹ `Vmin_31_perron_axiom` 的结论。 -/
theorem Vmin_31_perron_of_majorArcResidueGap (h : typeI_majorArcResidueGap_o) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_of_residueFormGap_witness h

/-- **§2zZBB(4)** 具名缺口 ⟹ Theorem 19.6 的目标 `V^{(3,1)}(N) = o(N/log N)`。
这是整条链的最终形态：一个命题假设，零条围道。 -/
theorem Vmin_31_target_of_majorArcResidueGap (h : typeI_majorArcResidueGap_o) :
    Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 3 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_target_of_residueFormGap_witness h

/-- **§2zZBB(5)** 反向：公理的结论也给出具名缺口（说明替换没有偷加强化或削弱）。 -/
theorem majorArcResidueGap_of_Vmin_31_perron
    (h : Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0)) : typeI_majorArcResidueGap_o :=
  (typeI_residueGap_iff_Vmin_31_perron_o_witness).mpr h


/-- §2zZBB(6)：把 name gap 的圆法侧换成 `VminComp31_eq_spectral` 的显式有限和，
得到一条**完全不含积分**的等价陈述。WHY：这说明余量里唯一的解析内容都在三个残量项里，
`VminComp` 一侧只是次弧示性函数的 Fourier 系数 κ 的有限组合。 -/
theorem typeI_majorArcResidueGap_o_eq_spectralForm :
    typeI_majorArcResidueGap_o ↔
      Tendsto (fun N : ℕ =>
          ‖(∑ q ∈ convBox N, (vaughanLambda3 N q.2 : ℂ) * e1Coeff N (q.1 - q.2)
              * kappaComplex N ((q.1 : ℤ) - (N : ℤ)))
            - (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N)‖
          / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  classical
  have hf : (fun N : ℕ =>
        ‖(∑ q ∈ convBox N, (vaughanLambda3 N q.2 : ℂ) * e1Coeff N (q.1 - q.2)
            * kappaComplex N ((q.1 : ℤ) - (N : ℤ)))
          - (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N)‖
        / ((N : ℝ) / logN N))
      = (fun N : ℕ =>
          ‖VminComp (majorArcs N) N 3 1
            - (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N)‖
          / ((N : ℝ) / logN N)) := by
    funext N
    rw [VminComp31_eq_spectral N]
  unfold typeI_majorArcResidueGap_o
  rw [hf]

/-! ## §2zZBC 具名缺口的两种等价展开：有限对角卷积 ↔ 谱和

§2zZBB 把缺口收成 `typeI_majorArcResidueGap_o` 之后，还剩一件有用的事：把它的圆法侧
沿**两条已证的精确等式**分别展开。`VminComp_eq_D31Conv_sub_major`（PerronD31.lean:3135，
经 `Goldbach/PerronCenteredR1.lean` 的 import 在本模块可见）给出「Λ₃·ρ 的对角有限卷积和
减去大弧积分」，`VminComp31_eq_spectral`（PerronTypeIReduction.lean:690）给出次弧示性函数
Fourier 系数的显式有限和。两者一旦并列，就得到一条不经过 `VminComp` 的新恒等式 (3)。 -/

/-- §2zZBC(1)：§2zZBB 的具名缺口换成 PerronD31 的 "Bridge 3c" 形式——
`VminComp` 被 `VminComp_eq_D31Conv_sub_major` 展开成
「Λ₃·ρ 的有限对角卷积和 − 大弧积分」。
WHY：这条等价式把缺口里**唯一的算术对象**（`if m + n = N` 的对角有限和）
与**唯一的解析对象**（大弧上的 `F₃E₁e(-Nα)` 积分）分离开来，
说明公理的剩余内容既不在围道、也不在有限和，而完全在大弧渐近。 -/
theorem typeI_majorArcResidueGap_o_eq_convForm :
    typeI_majorArcResidueGap_o ↔
      Tendsto (fun N : ℕ =>
          ‖(∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
              (if m + n = N then D31Coeff N (m, n) else 0))
            - (∫ α in majorArcs N, F3 N α * E1 N α * e (-(N : ℝ) * α))
            - (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N)‖
          / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  classical
  have hf : (fun N : ℕ =>
        ‖(∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
            (if m + n = N then D31Coeff N (m, n) else 0))
          - (∫ α in majorArcs N, F3 N α * E1 N α * e (-(N : ℝ) * α))
          - (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N)‖
        / ((N : ℝ) / logN N))
      = (fun N : ℕ =>
          ‖VminComp (majorArcs N) N 3 1
            - (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N)‖
          / ((N : ℝ) / logN N)) := by
    funext N
    rw [VminComp_eq_D31Conv_sub_major N]
  unfold typeI_majorArcResidueGap_o
  rw [hf]

/-- §2zZBC(2)：有限对角卷积形式 ⟹ Theorem 19.6 的目标。 -/
theorem Vmin_31_target_of_convGapForm
    (h : Tendsto (fun N : ℕ =>
          ‖(∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
              (if m + n = N then D31Coeff N (m, n) else 0))
            - (∫ α in majorArcs N, F3 N α * E1 N α * e (-(N : ℝ) * α))
            - (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N)‖
          / ((N : ℝ) / logN N)) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 3 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_target_of_majorArcResidueGap
    (typeI_majorArcResidueGap_o_eq_convForm.mpr h)

/-- §2zZBC(3)：卷积和形式与谱形式直接等价（不再经过 `VminComp`）。
这是 PerronD31 的 Bridge 3c 与 PerronTypeIReduction 的谱展开之间的一条新恒等式：
两者对残量三元组的 `o(N/log N)` 偏差是同一件事。 -/
theorem typeI_convForm_iff_spectralForm :
    (Tendsto (fun N : ℕ =>
          ‖(∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
              (if m + n = N then D31Coeff N (m, n) else 0))
            - (∫ α in majorArcs N, F3 N α * E1 N α * e (-(N : ℝ) * α))
            - (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N)‖
          / ((N : ℝ) / logN N)) atTop (nhds 0))
      ↔
      (Tendsto (fun N : ℕ =>
          ‖(∑ q ∈ convBox N, (vaughanLambda3 N q.2 : ℂ) * e1Coeff N (q.1 - q.2)
              * kappaComplex N ((q.1 : ℤ) - (N : ℤ)))
            - (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N)‖
          / ((N : ℝ) / logN N)) atTop (nhds 0)) :=
  typeI_majorArcResidueGap_o_eq_convForm.symm
    |>.trans typeI_majorArcResidueGap_o_eq_spectralForm

/-! ## §2zZBD 可用矩形的一族，而不是一点

§2zZY 的 `rectStrictsPoles31_witness` 只给出 `(-1, 3, 21)` 这一对。要做 §2abz 那类
`T → ∞` 论证（有限矩形留数和 → 经典显式公式）需要任意高度的可用矩形，
本节把几何前提换成参数族条件 `a < 0`、`2 < b`、`20 < T`，并补一条向外单调性，
使"先把围道收缩到小矩形算留数、再扩张到目标高度"不需要重新检查极点位置。 -/

/-- §2zZBD(1)：`rectStrictsPoles31` 的**参数族**充分条件——只要
`a < 0`、`2 < b`、`20 < T`，矩形就包住 `s = 2, 1` 与 `zetaZeros ∪ (1 + zetaZeros)` 的全体极点。
WHY：§2zZY 只造了一对具体的 `(-1, 3, 21)`；将来做 `T → ∞`（把有限矩形留数和推到经典显式公式）
需要"任意高的可用矩形"，而 §2abz 的加权留数和只对 `T` 满足边界条件时才可用。
把可用矩形写成关于 `T` 的**一族**而不是一点，是那条极限论证的前提。 -/
theorem rectStrictsPoles31_of {a b T : ℝ} (ha : a < (0 : ℝ)) (hb : (2 : ℝ) < b)
    (hT : (20 : ℝ) < T) : rectStrictsPoles31 a b T := by
  classical
  have h2re : (2 : ℂ).re = (2 : ℝ) := by norm_num
  have h2im : (2 : ℂ).im = (0 : ℝ) := by norm_num
  have h1re : (1 : ℂ).re = (1 : ℝ) := by norm_num
  have h1im : (1 : ℂ).im = (0 : ℝ) := by norm_num
  unfold rectStrictsPoles31
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [h2re]; linarith
  · rw [h2re]; linarith
  · rw [h2im]; linarith
  · rw [h2im]; linarith
  · rw [h1re]; linarith
  · rw [h1re]; linarith
  · rw [h1im]; linarith
  · rw [h1im]; linarith
  · intro ρ hρ
    have hstrip := zeta_zeros_critical_strip ρ hρ
    have hheight := im_zetaZeros_bounded ρ hρ
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro ρ hρ
    have hstrip := zeta_zeros_critical_strip ρ hρ
    have hheight := im_zetaZeros_bounded ρ hρ
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Complex.add_re, Complex.one_re]
      linarith
    · simp only [Complex.add_re, Complex.one_re]
      linarith
    · simpa only [Complex.add_im, Complex.one_im, zero_add] using
        (show (-T : ℝ) < ρ.im by linarith)
    · simpa only [Complex.add_im, Complex.one_im, zero_add] using
        (show ρ.im < T by linarith)

/-- §2zZBD(2)：可用矩形向外单调扩张。
WHY：围道移动的标准做法是"先在小矩形上算留数，再把矩形推到能套用截断 Perron 公式的高度"；
这条单调性让那一步不需要重新检查极点位置。 -/
theorem rectStrictsPoles31_mono {a b T : ℝ} (h : rectStrictsPoles31 a b T)
    {a' b' T' : ℝ} (ha' : a' ≤ a) (hb' : b ≤ b') (hT' : T ≤ T') :
    rectStrictsPoles31 a' b' T' := by
  classical
  obtain ⟨h2, h1, hz, hz1⟩ := h
  refine ⟨⟨ha'.trans_lt h2.1, h2.2.1.trans_le hb', ?_, h2.2.2.2.trans_le hT'⟩,
    ⟨ha'.trans_lt h1.1, h1.2.1.trans_le hb', ?_, h1.2.2.2.trans_le hT'⟩, ?_, ?_⟩
  · exact (neg_le_neg hT').trans_lt h2.2.2.1
  · exact (neg_le_neg hT').trans_lt h1.2.2.1
  · intro ρ hρ
    obtain ⟨hr, hb0, hi, hi2⟩ := hz ρ hρ
    exact ⟨ha'.trans_lt hr, hb0.trans_le hb', (neg_le_neg hT').trans_lt hi, hi2.trans_le hT'⟩
  · intro ρ hρ
    obtain ⟨hr, hb0, hi, hi2⟩ := hz1 ρ hρ
    exact ⟨ha'.trans_lt hr, hb0.trans_le hb', (neg_le_neg hT').trans_lt hi, hi2.trans_le hT'⟩

/-- §2zZBD(3)：一族可用矩形 ⟹ 缺口陈述与矩形无关地成立（把 §2zZX 的主定理重新特化到任意 `T`）。 -/
theorem Vmin_31_perron_of_majorArcResidueGap_of {a b T : ℝ} (h : rectStrictsPoles31 a b T)
    (hg : typeI_majorArcResidueGap_o) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) :=
  Vmin_31_perron_of_residueFormGap h hg

/-! ## §2zZBE 具名缺口之间的序关系：主缺口 ⟹ 其余全部缺口

§2zZBB–§2zZBC 把剩余内容收成 `typeI_majorArcResidueGap_o` 并给了两种有限展开，
但仓库里另外还有四个历史具名缺口（`typeI_perronRectInversion_o`、`typeI_Vmin_eq_paperPerron_o`、
`typeI_Vmin_eq_arith_o`、公理结论本身）。它们此前只与公理结论有零散的蕴含关系。
本节把这些边**穿过主缺口**重新走一遍，使"证出主缺口 ⟹ 全部具名缺口同时成立"成为机器可查的事实，
而不是靠读者手工串联。 -/

/-- §2zZBE(1)：主缺口 ⟹ 围道版 Perron 反转缺口（任意可用矩形）。
WHY：这是第一次把仓库里散落的四个具名缺口与 §2zZBB 的单一名字连成机器可查的**序关系**：
`typeI_majorArcResidueGap_o` 位于最上方，证出它就自动证出其余全部具名缺口。 -/
theorem perronRectInversion_of_majorArcResidueGap {a b T : ℝ}
    (h : rectStrictsPoles31 a b T) (hg : typeI_majorArcResidueGap_o) :
    typeI_perronRectInversion_o a b T :=
  perronRectInversion_of_Vmin_31_perron h.1 h.2.1 h.2.2.1 h.2.2.2
    (Vmin_31_perron_of_majorArcResidueGap hg)

/-- §2zZBE(2)：主缺口 ⟹ 纸面 Perron 版缺口 `typeI_Vmin_eq_paperPerron_o`。 -/
theorem paperPerron_of_majorArcResidueGap (hg : typeI_majorArcResidueGap_o) :
    typeI_Vmin_eq_paperPerron_o :=
  paperPerron_of_Vmin_31_perron (Vmin_31_perron_of_majorArcResidueGap hg)

/-- §2zZBE(3)：主缺口 + 仓库里已有的算术缺口 ⟹ 算术主项 `d31ArithMainTerm` 的衰减。
WHY：给出"剩余内容"的第三种语言（既非围道也非圆法，而是显式主项），
并说明它需要两条假设——主缺口本身**不**蕴含它，序关系在这里是严格的（至少以现有定理而言）。 -/
theorem d31ArithMainTerm_o_of_majorArcResidueGap (hg : typeI_majorArcResidueGap_o)
    (h1 : typeI_Vmin_eq_arith_o) :
    Tendsto (fun N : ℕ => ‖d31ArithMainTerm N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  arith_o_of_Vmin_31_perron (Vmin_31_perron_of_majorArcResidueGap hg) h1

/-! ## §2zZBF 反向边：主缺口并不比其他具名缺口更强

§2zZBE 把主缺口画成蕴含图的顶点，容易被读成"主缺口是最难的目标"。
本节补上反向的边：主缺口与 `typeI_Vmin_eq_paperPerron_o` **等价**，
围道版缺口（任意可用矩形）与算术侧三条假设各自都能**推出**主缺口。 -/

/-- §2zZBF(1)：主缺口 ⟺ 纸面 Perron 缺口（双向）。
WHY：§2zZBE 只写了"主缺口 ⟹ 其余缺口"，那条记录给人的印象是主缺口更强、更难证。
本条与 (2)(3) 一起说明这个印象**不成立**：至少对 `typeI_Vmin_eq_paperPerron_o`，
两者是同一个命题（经由 §2yy2 的 `typeI_Vmin_eq_paperPerron_iff`）。 -/
theorem typeI_majorArcResidueGap_o_iff_paperPerron_o :
    typeI_majorArcResidueGap_o ↔ typeI_Vmin_eq_paperPerron_o :=
  Iff.trans typeI_majorArcResidueGap_o_iff_Vmin_31_perron_conclusion
    typeI_Vmin_eq_paperPerron_iff.symm

/-- §2zZBF(2)：围道版缺口（任意可用矩形）⟹ 主缺口。 -/
theorem majorArcResidueGap_of_rectInversion {a b T : ℝ} (h : rectStrictsPoles31 a b T)
    (hg : typeI_perronRectInversion_o a b T) : typeI_majorArcResidueGap_o :=
  majorArcResidueGap_of_Vmin_31_perron
    (Vmin_31_perron_of_perronRectInversion h.1 h.2.1 h.2.2.1 h.2.2.2 hg)

/-- §2zZBF(3)：算术侧的三条假设一起 ⟹ 主缺口。
WHY 记录一个反面事实：`typeI_Vmin_eq_arith_o` **单独并不能**给出公理结论，
仓库里的 `Vmin_31_perron_of_arith_o`（:2160）还额外要 `d31TruncErrSum = o(N/log N)` 与
`d31PerronEndpoint_o` 两条。所以"算术缺口 ⟹ 主缺口"这类反向边只在**带上这两条**时成立，
§2zBE(3) 需要多条假设的现象是这些缺口本身的性质，不是主缺口偏强的造成的。 -/
theorem majorArcResidueGap_of_arith_o (h : typeI_Vmin_eq_arith_o)
    (hE : Tendsto (fun N : ℕ => d31TruncErrSum N / ((N : ℝ) / logN N)) atTop (nhds 0))
    (hT : d31PerronEndpoint_o) : typeI_majorArcResidueGap_o :=
  majorArcResidueGap_of_Vmin_31_perron (Vmin_31_perron_of_arith_o h hE hT)

/-! ## §2zZBG 幂次界靶心 ⟹ 主缺口

§2zZE–§2zZL 那条线把公理归约到"存在 `A > 11/2` 使圆周幂次界成立"，
§2zZBB–§2zZBF 那条线把公理归约到具名主缺口。两条线此前互不引用，
本节补上它们之间的一条边，使整个仓库的剩余内容只有**一个**上游靶心。 -/

/-- §2zZBG(1)：把 §2zZL(2) 的靶心（唯一未证解析输入：存在 `A > 11/2` 使圆周幂次界成立）
接到今天新命名的主缺口上。
WHY：§2zZL(2) 当时只知道它⟹公理结论与⟹`typeI_Vmin_eq_paperPerron_o`；
本条说明它同样⟹主缺口 `typeI_majorArcResidueGap_o`，
于是 §2zZBB–§2zZBF 的具名缺口族与 §2zZE–§2zZL 的幂次界靶心被连成一张图：
靶心在主缺口之下，主缺口与纸面 Perron 缺口等价。 -/
theorem majorArcResidueGap_of_exists_circleD31DiffPow
    (h : ∃ A : ℝ, (11 / 2 : ℝ) < A ∧ circleD31DiffPow A) : typeI_majorArcResidueGap_o :=
  majorArcResidueGap_of_Vmin_31_perron (Vmin_31_perron_of_exists_circleD31DiffPow_hc h)

/-! ## §2zZBH — 主缺口 ⟺ Theorem 19.6 目标：留数清单无条件为 `o(N/log N)`

Appendix B 路线的第 §2zZBH 步。前三步（§2zZBB–§2zZBG）把余量缺口参数化、
并画出了它与其他具名缺口之间的蕴含图；但那张图缺了最关键的一条边：
**缺口与"待证目标"本身**之间没有双向定理。本步补齐它。

关键观察（仓库里此前没有明确写出）：`centeredNonR1_residue_o_of_NL`
（PerronCenteredContour.lean:178）、`centeredR1_sub_R1_o_of_NL` /
`centeredTotalResidue_o_of_NL`（PerronCenteredR1.lean:1253/1333）三条都是**无条件**定理，
所以整份留数清单 `explicit + centeredR1 + rho` 以及经典项 `R1` 本身都已经是 `o(N/log N)`。
于是"把 `VminComp` 换成留数清单"这一步**不改变阶**：
主缺口 ⟺ `‖VminComp (majorArcs N) N 3 1‖ = o(N/log N)`，即论文 Theorem 19.6 的目标。

诚实说明：本步**没有**证明 `Vmin_31_perron_axiom`，也没有削弱它；它证明的是
"公理的结论 ⟺ 要证的目标"，因此公理并不包含目标之外的额外内容——
它的消除必须靠目标本身的独立证明（目前仍是 `∃ A > 11/2, circleD31DiffPow A` 那一条靶心）。

编号说明：`§2zZBH` 紧接 §2zZBG；`§2zZB`–`§2zZZ` 等短标签在模块正文中已被占用。 -/

/-- §2zZBH(0a) 搬运引理：逐点范数被 `b` 控制 + `b/(N/log N) → 0` ⟹ `‖f‖/(N/log N) → 0`。
WHY：仓库里十几条 `*_o_of_NL` 各自重复这套 `squeeze_zero_norm'` + 分母非负 + `add_div`
的写法；本模块下面四条定理共用一次，避免再抄四遍。 -/
lemma o_div_of_norm_le {f : ℕ → ℂ} {b : ℕ → ℝ}
    (hb : ∀ N, ‖f N‖ ≤ b N)
    (h : Tendsto (fun N : ℕ => b N / ((N : ℝ) / logN N)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ‖f N‖ / ((N : ℝ) / logN N)) atTop (𝓝 0) := by
  classical
  have hden : ∀ᶠ N : ℕ in atTop, 0 ≤ (N : ℝ) / logN N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    refine div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg ?_)
    exact_mod_cast (by omega : (1 : ℕ) ≤ N)
  refine squeeze_zero_norm' (f := fun N : ℕ => ‖f N‖ / ((N : ℝ) / logN N)) ?_ h
  filter_upwards [hden] with N hden
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden)]
  exact div_le_div_of_nonneg_right (hb N) hden

/-- §2zZBH(0b) 低阶类的加法封闭性（`o(N/log N) ⊕ o(N/log N) ⊆ o(N/log N)`）。 -/
lemma o_div_add {f g : ℕ → ℂ}
    (hf : Tendsto (fun N : ℕ => ‖f N‖ / ((N : ℝ) / logN N)) atTop (𝓝 0))
    (hg : Tendsto (fun N : ℕ => ‖g N‖ / ((N : ℝ) / logN N)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ‖f N + g N‖ / ((N : ℝ) / logN N)) atTop (𝓝 0) := by
  classical
  have hsum : Tendsto (fun N : ℕ =>
      (‖f N‖ + ‖g N‖) / ((N : ℝ) / logN N)) atTop (𝓝 0) := by
    convert hf.add hg using 1
    · funext N; rw [add_div]
    · rw [add_zero]
  exact o_div_of_norm_le (fun N => norm_add_le _ _) hsum

/-- §2zZBH(0c) 低阶类的减法封闭性。 -/
lemma o_div_sub {f g : ℕ → ℂ}
    (hf : Tendsto (fun N : ℕ => ‖f N‖ / ((N : ℝ) / logN N)) atTop (𝓝 0))
    (hg : Tendsto (fun N : ℕ => ‖g N‖ / ((N : ℝ) / logN N)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ‖f N - g N‖ / ((N : ℝ) / logN N)) atTop (𝓝 0) := by
  classical
  have hsum : Tendsto (fun N : ℕ =>
      (‖f N‖ + ‖g N‖) / ((N : ℝ) / logN N)) atTop (𝓝 0) := by
    convert hf.add hg using 1
    · funext N; rw [add_div]
    · rw [add_zero]
  exact o_div_of_norm_le (fun N => norm_sub_le _ _) hsum

/-- §2zZBH(1)：留数清单与经典奇异级数项 `R₁` 的差是 `o(N/log N)`，**无条件**。
拼装两条已有的 `*_o_of_NL` 定理：`centeredNonR1_residue_o_of_NL`
（PerronCenteredContour.lean:178，显式留数 + ρ 留数 = o）、
`centeredR1_sub_R1_o_of_NL`（PerronCenteredR1.lean:1253，centered 版与原始 `R₁` 之差 = o）。
WHY：仓库此前只在**带 `VminComp` 的**语句里用过这两条（§2yy/§2zZX），
从未把整份留数清单与 `R₁` 的关系单独写成定理；而下面 (4) 的全部信息量就在这条。 -/
theorem residueTriple_sub_R1_o :
    Tendsto (fun N : ℕ =>
        ‖(centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N) - R1 N‖
          / ((N : ℝ) / logN N)) atTop (𝓝 0) := by
  classical
  convert o_div_add centeredNonR1_residue_o_of_NL centeredR1_sub_R1_o_of_NL using 1
  funext N
  have he : (centeredExplicitResidue N + centeredRhoResidue N)
      + (centeredR1 N - R1 N)
      = (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N) - R1 N := by abel
  rw [he]

/-- §2zZBH(2)：整份 centered 留数清单本身是 `o(N/log N)`，**无条件**。
即 `centeredTotalResidue_o_of_NL`（PerronCenteredR1.lean:1333）换成 §2zZBB 缺口陈述里的
加法顺序。WHY：缺口陈述写的是 `explicit + centeredR1 + rho`，仓库定理写的是
`explicit + rho + centeredR1`；这个顺序差正是下面 (4) 无法直接 `exact` 的原因。 -/
theorem residueTriple_o_of_NL :
    Tendsto (fun N : ℕ =>
        ‖centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N‖
          / ((N : ℝ) / logN N)) atTop (𝓝 0) := by
  classical
  convert centeredTotalResidue_o_of_NL using 1
  funext N
  abel

/-- §2zZBH(3)：经典奇异级数残量项 `R₁(N)` 本身是 `o(N/log N)`，**无条件**。
由 (1)(2) 的三角不等式即得（`R₁ = 清单 - (清单 - R₁)`）。
WHY：这是一条仓库里从未单独写过的结论，而它是 (4) 之所以成立的实质原因——
`R₁` 根本不是"待控"的量，它已经是低阶项。 -/
theorem R1_o_of_NL :
    Tendsto (fun N : ℕ => ‖R1 N‖ / ((N : ℝ) / logN N)) atTop (𝓝 0) := by
  classical
  convert o_div_sub residueTriple_o_of_NL residueTriple_sub_R1_o using 1
  funext N
  have he : (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N)
      - ((centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N) - R1 N)
      = R1 N := by abel
  rw [he]

/-- §2zZBH(4) **主缺口 ⟺ Theorem 19.6 的目标**（无条件，不用围道、不用 `rectStrictsPoles31`、
不用公理）。本轮最重要的一条：因为留数清单本身是 `o(N/log N)`，
"把 `VminComp` 换成留数清单后之差 = o"与"`VminComp` 本身 = o"是**同一个命题**。
WHY：§2zZBE 的蕴含图会让人误以为主缺口比目标更难；本条证明它不比目标难，
也不可能靠改写缺口陈述绕开——它**就是**待证定理本身。 -/
theorem typeI_majorArcResidueGap_o_iff_Vmin_31_target :
    typeI_majorArcResidueGap_o ↔
      Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 3 1‖ : ℝ) / ((N : ℝ) / logN N))
        atTop (𝓝 0) := by
  classical
  have hT := residueTriple_o_of_NL
  constructor
  · intro hg
    convert o_div_add hg hT using 1
    funext N
    have he : (VminComp (majorArcs N) N 3 1
        - (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N))
        + (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N)
        = VminComp (majorArcs N) N 3 1 := by abel
    rw [he]
  · intro ht
    exact o_div_sub ht hT

/-- §2zZBH(5)：Theorem 19.6 的目标 ⟹ `Vmin_31_perron_axiom` 的结论，**不经过公理**。
这条是"公理可消除性证书"：只要目标由任何独立路线证出，`Vmin_31_perron_axiom`
就不再是额外的假设。
注意它**没有**证明公理（目标本身仍未证），只是把"公理 ⟹ 目标"这个单向关系补成了等价：
公理的陈述与论文 Theorem 19.6 要证的东西**同强度**。 -/
theorem Vmin_31_conclusion_of_target
    (ht : Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 3 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (𝓝 0) :=
  Vmin_31_perron_of_majorArcResidueGap
    (typeI_majorArcResidueGap_o_iff_Vmin_31_target.mpr ht)

/-! ### §2zZBI — 把消公理所需的幂次门槛从 `A > 11/2` 降到 `A > 5`

`pow_rate_tendsto`（:3636）是整条链上**唯一**消费 `11/2` 的地方，而 `11/2` 在证明里
只是 `13/3 + 7/6` 的和——即 `perronEps N < 1/3` 这条粗界留下的松弛量
（`N^(4+ε)` 用 `N^(13/3)` 控、`(4N)^(1+ε/2)` 用 `(4N)^(7/6)` 控）。
但 `perronEps N = log log N / (log N)^(3/4) → 0`（PerronD31.lean:7401/7404），
所以任意 `δ > 0` 都有 `perronEps N < δ` 最终成立；把粗界里的 `1/3` 换成参数 `δ` 后，
指数账变成 `(4+δ) + (1+δ/2) = 5 + 3δ/2`，于是**任意 `A > 5`** 都够用。
本节的 (1) 就是这个 δ-参数化版本，(3)(5) 是它两个直接推论。

诚实说明：本节没有证明 `circleD31DiffPow A` 对任何 `A` 成立（那是唯一的解析靶心），
也没有触及 `Vmin_31_perron_axiom` 本身；它做的是**把靶心所需的指数门槛降到最低**，
即把"要多强的圆周衰减"这个前提削弱了 `0.5`（`5.5 → 5 + η`），
这是 Appendix B 路线上"围道移动产出的界够不够强"这一问题的实质进展。 -/

theorem pow_rate_tendsto_of_delta {A δ : ℝ} (hδ0 : (0 : ℝ) < δ) (hδ1 : δ ≤ (2 : ℝ))
    (hrate : (5 : ℝ) + 3 * δ / 2 < A) :
    Tendsto (fun N : ℕ => 2 * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-A) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hten :
      Tendsto (fun N : ℕ => (1728 : ℝ) * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (A - ((5 : ℝ) + 3 * δ / 2))))
        atTop (𝓝 0) := by
    have hcz : Tendsto (fun _ : ℕ => (1728 : ℝ)) atTop (𝓝 1728) := tendsto_const_nhds
    have := Tendsto.mul hcz
      ((tendsto_log_pow_div_rpow 3 (A - ((5 : ℝ) + 3 * δ / 2))
        (by linarith : (0 : ℝ) < A - ((5 : ℝ) + 3 * δ / 2))).comp tendsto_natCast_atTop_atTop)
    simpa using this
  have hmain : ∀ᶠ N : ℕ in atTop, 2 * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-A) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) / ((N : ℝ) / logN N) ≤ (1728 : ℝ) * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (A - ((5 : ℝ) + 3 * δ / 2))) := by
    filter_upwards [eventually_ge_atTop 9,
        perronEps_tendsto_zero.eventually (Iio_mem_nhds hδ0),
        CrossTerm.eventually_two_paramP_sq_le_N] with N hN9 he hP2
    have hN0 : (0 : ℝ) < (N : ℝ) := by
      have : (0 : ℕ) < N := by omega
      exact_mod_cast this
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : (1 : ℕ) ≤ N := by omega
      exact_mod_cast this
    have h40 : (0 : ℝ) ≤ (4 : ℝ) * (N : ℝ) := by positivity
    have hL : (1 : ℝ) ≤ Real.log (N : ℝ) := logN_ge_one N hN9
    have hL0 : (0 : ℝ) < Real.log (N : ℝ) := by linarith
    have hP0 : (0 : ℝ) ≤ paramP N := (paramP_pos N).le
    have hP1 : paramP N * paramP N ≤ (N : ℝ) := by linarith
    have hPN : paramP N ≤ (N : ℝ) := by
      by_cases h : paramP N ≤ (1 : ℝ)
      · linarith
      · exact le_trans (le_mul_of_one_le_right hP0 (by linarith)) hP1
    have hpi : (2 : ℝ) / Real.pi ≤ (1 : ℝ) :=
      (div_le_one Real.pi_pos).mpr (by linarith [Real.two_le_pi])
    have hLp : (0 : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ N + 1))
    have hs0 : (0 : ℝ) ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by linarith [hLp]
    have hE0 : (0 : ℝ) ≤ (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
      refine add_nonneg zero_le_one
        (mul_nonneg (mul_nonneg hP0 (div_nonneg zero_le_two Real.pi_pos.le)) (pow_nonneg hs0 2))
    have hG0 : (0 : ℝ) ≤ (N : ℝ) ^ (-A) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hF0 : (0 : ℝ) ≤ (4 * (N : ℝ)) ^ (1 + perronEps N / 2) := Real.rpow_nonneg h40 _
    have hH0 : (0 : ℝ) ≤ (N : ℝ) ^ (1 + δ / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hL20 : (0 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := pow_nonneg (le_of_lt hL0) 2
    have hlogN1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ (2 : ℝ) * Real.log (N : ℝ) := by
      rw [show ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 by simp]
      refine le_trans (Real.log_le_log (by nlinarith)
        (by nlinarith : (N : ℝ) + 1 ≤ (2 : ℝ) * (N : ℝ))) ?_
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (N : ℝ) ≠ 0)]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ))]
    have hsq : (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ (9 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      have h1 : (1 : ℝ) + Real.log ((N + 1 : ℕ) : ℝ) ≤ (3 : ℝ) * Real.log (N : ℝ) := by linarith
      have h30 : (0 : ℝ) ≤ (3 : ℝ) * Real.log (N : ℝ) :=
        mul_nonneg (by norm_num) (le_of_lt hL0)
      calc (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
          = (1 + Real.log ((N + 1 : ℕ) : ℝ)) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by rw [pow_two]
        _ ≤ (3 * Real.log (N : ℝ)) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 hs0
        _ ≤ (3 * Real.log (N : ℝ)) * (3 * Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 h30
        _ = (9 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
    have hB : (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) ≤ (18 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      have h9 : (1 : ℝ) ≤ (9 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by nlinarith
      have hX : paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hpi hP0).trans_eq (mul_one _)) (pow_nonneg hs0 2)
      have hY : paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ paramP N * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hP0
      have hY2 : paramP N * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2) ≤ (N : ℝ) * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hPN (mul_nonneg (by norm_num) hL20)
      have hZ : (N : ℝ) * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2) = (9 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
      calc (1 : ℝ) + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 :=
          add_le_add (le_refl (1 : ℝ)) hX
        _ ≤ 1 + (paramP N * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2)) := add_le_add (le_refl (1 : ℝ)) hY
        _ ≤ 1 + ((N : ℝ) * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2)) := add_le_add (le_refl (1 : ℝ)) hY2
        _ = 1 + (9 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by rw [hZ]
        _ ≤ (9 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 + (9 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 :=
            add_le_add h9 (le_refl ((9 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2))
        _ = (18 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
    have hA : (2 : ℝ) * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-A) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) ≤ (96 : ℝ) * (N : ℝ) ^ ((5 : ℝ) + 3 * δ / 2 - A) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
      have h1 : (N : ℝ) ^ (4 + perronEps N) ≤ (N : ℝ) ^ (4 + δ : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have h4N : (1 : ℝ) ≤ (4 : ℝ) * (N : ℝ) := by nlinarith
      have h2 : (4 * (N : ℝ)) ^ (1 + perronEps N / 2) ≤ (4 * (N : ℝ)) ^ (1 + δ / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h4N (by linarith)
      have h3 : (4 * (N : ℝ)) ^ (1 + δ / 2 : ℝ) ≤ (16 : ℝ) * (N : ℝ) ^ (1 + δ / 2 : ℝ) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ (4 : ℝ)) (Nat.cast_nonneg N)]
        refine mul_le_mul_of_nonneg_right ?_ hH0
        calc (4 : ℝ) ^ (1 + δ / 2 : ℝ) ≤ (4 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ (4 : ℝ))
              (by linarith : (1 : ℝ) + δ / 2 ≤ (2 : ℝ))
          _ = (16 : ℝ) := by rw [Real.rpow_two]; norm_num
      have hAp0 : (0 : ℝ) ≤ (N : ℝ) ^ (4 + δ : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
      have hmer : (N : ℝ) ^ (4 + δ : ℝ) * (N : ℝ) ^ (-A) * (N : ℝ) ^ (1 + δ / 2 : ℝ) = (N : ℝ) ^ ((5 : ℝ) + 3 * δ / 2 - A) := by
        rw [← Real.rpow_add hN0 ((4 + δ) : ℝ) (-A),
          ← Real.rpow_add hN0 (((4 + δ) : ℝ) + (-A : ℝ)) ((1 + δ / 2) : ℝ)]
        congr 1
        ring
      have h23 : (4 * (N : ℝ)) ^ (1 + perronEps N / 2) ≤ (16 : ℝ) * (N : ℝ) ^ (1 + δ / 2 : ℝ) :=
        le_trans h2 h3
      have hFE : (3 : ℝ) * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
          ≤ (3 : ℝ) * ((16 : ℝ) * (N : ℝ) ^ (1 + δ / 2 : ℝ)) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h23
          (by norm_num : (0 : ℝ) ≤ (3 : ℝ))) hE0
      have hhe : (0 : ℝ) ≤ (3 : ℝ) * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) :=
        mul_nonneg (mul_nonneg (by norm_num) hF0) hE0
      calc (2 : ℝ) * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-A) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)))
          = (2 * (N : ℝ) ^ (4 + perronEps N)) * (N : ℝ) ^ (-A) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) := by ring
        _ ≤ (2 * (N : ℝ) ^ (4 + δ : ℝ)) * (N : ℝ) ^ (-A) * (3 * ((16 : ℝ) * (N : ℝ) ^ (1 + δ / 2 : ℝ)) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) :=
            mul3_le (mul_le_mul_of_nonneg_left h1 zero_le_two) (le_refl _) hFE
              (mul_nonneg zero_le_two (Real.rpow_nonneg (Nat.cast_nonneg N) _)) hG0 hhe
        _ = (96 : ℝ) * ((N : ℝ) ^ (4 + δ : ℝ) * (N : ℝ) ^ (-A) * (N : ℝ) ^ (1 + δ / 2 : ℝ)) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by ring
        _ = (96 : ℝ) * (N : ℝ) ^ ((5 : ℝ) + 3 * δ / 2 - A) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by rw [hmer]
    have hdv : (N : ℝ) ^ ((5 : ℝ) + 3 * δ / 2 - A) / (N : ℝ) = (N : ℝ) ^ ((4 : ℝ) + 3 * δ / 2 - A) := by
      rw [rpow_div_aux (N : ℝ) hN0 ((5 : ℝ) + 3 * δ / 2 - A)]
      congr 1
      ring
    have hp1 : (N : ℝ) ^ ((4 : ℝ) + 3 * δ / 2 - A) * (N : ℝ) = (N : ℝ) ^ ((5 : ℝ) + 3 * δ / 2 - A) := by
      rw [rpow_mul_aux (N : ℝ) hN0 ((4 : ℝ) + 3 * δ / 2 - A)]
      congr 1
      ring
    have hp2 : (Real.log (N : ℝ)) ^ 2 * Real.log (N : ℝ) = (Real.log (N : ℝ)) ^ 3 :=
      (pow_succ (Real.log (N : ℝ)) 2).symm
    have hnp : (0 : ℝ) ≤ (96 : ℝ) * (N : ℝ) ^ ((4 : ℝ) + 3 * δ / 2 - A) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    have hle : ((N : ℝ) / logN N) = ((N : ℝ) / Real.log (N : ℝ)) := by simp [logN]
    calc 2 * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-A) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) / ((N : ℝ) / logN N)
        = 2 * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-A) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) / ((N : ℝ) / Real.log (N : ℝ)) := by rw [hle]
      _ = 2 * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-A) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) * Real.log (N : ℝ) / (N : ℝ) := by rw [div_div_eq_mul_div]
      _ ≤ (96 : ℝ) * (N : ℝ) ^ ((5 : ℝ) + 3 * δ / 2 - A) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) * Real.log (N : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hA (le_of_lt hL0)) (Nat.cast_nonneg N)
      _ = (96 : ℝ) * ((N : ℝ) ^ ((5 : ℝ) + 3 * δ / 2 - A) / (N : ℝ)) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) * Real.log (N : ℝ) := by ring
      _ = (96 : ℝ) * (N : ℝ) ^ ((4 : ℝ) + 3 * δ / 2 - A) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) * Real.log (N : ℝ) := by rw [hdv]
      _ ≤ (96 : ℝ) * (N : ℝ) ^ ((4 : ℝ) + 3 * δ / 2 - A) * ((18 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hnp) (le_of_lt hL0)
      _ = (96 : ℝ) * (18 : ℝ) * ((N : ℝ) ^ ((4 : ℝ) + 3 * δ / 2 - A) * (N : ℝ)) * ((Real.log (N : ℝ)) ^ 2 * Real.log (N : ℝ)) := by ring
      _ = (1728 : ℝ) * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (A - ((5 : ℝ) + 3 * δ / 2))) := by
        rw [hp1, hp2]
        have hpc : (96 : ℝ) * (18 : ℝ) * (N : ℝ) ^ ((5 : ℝ) + 3 * δ / 2 - A) * (Real.log (N : ℝ)) ^ 3
            = (1728 : ℝ) * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (A - ((5 : ℝ) + 3 * δ / 2))) := by
          rw [show (((5 : ℝ) + 3 * δ / 2 - A) = -(A - ((5 : ℝ) + 3 * δ / 2))) from by ring,
            rpow_neg_div (N : ℝ) hN0 (A - ((5 : ℝ) + 3 * δ / 2)), div_eq_mul_inv]
          ring
        exact hpc
  have hnonneg : ∀ᶠ N : ℕ in atTop, (0 : ℝ) ≤ 2 * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-A) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) / ((N : ℝ) / logN N) := by
    filter_upwards [eventually_ge_atTop 9] with N hN9
    have hP0 : (0 : ℝ) ≤ paramP N := (paramP_pos N).le
    have hL : (1 : ℝ) ≤ Real.log (N : ℝ) := logN_ge_one N hN9
    have hN0 : (0 : ℝ) < (N : ℝ) := by
      have : (0 : ℕ) < N := by omega
      exact_mod_cast this
    have hLp : (0 : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ N + 1))
    have hs0 : (0 : ℝ) ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by linarith [hLp]
    have h40 : (0 : ℝ) ≤ (4 : ℝ) * (N : ℝ) := by positivity
    have h1 : (0 : ℝ) ≤ (2 : ℝ) * (N : ℝ) ^ (4 + perronEps N) :=
      mul_nonneg zero_le_two (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    have h2 : (0 : ℝ) ≤ (N : ℝ) ^ (-A) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)
        (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg h40 _))
          (add_nonneg zero_le_one
            (mul_nonneg (mul_nonneg hP0 (div_nonneg zero_le_two Real.pi_pos.le))
              (pow_nonneg hs0 2))))
    refine div_nonneg (mul_nonneg h1 h2)
      (div_nonneg (Nat.cast_nonneg N)
        (le_of_lt (show (0 : ℝ) < logN N from
          lt_of_lt_of_le zero_lt_one (by simpa [logN] using hL))))
  refine squeeze_zero' hnonneg hmain hten
/-- §2zZBI(2) 门槛降低（纸面线形式）：只要 sup 界的指数 `A > 5 + 3δ/2`（`δ ≤ 2`），
就能推出公理的结论。 -/
theorem Vmin_31_perron_of_pow_rate_of_delta {A δ : ℝ} (hδ0 : (0 : ℝ) < δ) (hδ1 : δ ≤ (2 : ℝ))
    (hrate : (5 : ℝ) + 3 * δ / 2 < A) (h : paperLineD31DiffPow A) :
    Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  Vmin_31_perron_of_paperLineD31Diff (fun N => (N : ℝ) ^ (-A)) h
    (pow_rate_tendsto_of_delta hδ0 hδ1 hrate)
/-- §2zZBI(3) **把消公理所需的解析门槛从 `A > 11/2` 降到 `A > 5`**（纸面线版本）。
取 `δ = min ((A-5)/3) 1` 即可。 -/
theorem Vmin_31_perron_of_paperLineD31DiffPow_gt5 {A : ℝ} (hA : (5 : ℝ) < A)
    (h : paperLineD31DiffPow A) :
    Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  classical
  set δ := min ((A - 5) / 3) (1 : ℝ) with hδdef
  have hδ0 : (0 : ℝ) < δ := lt_min (by linarith) zero_lt_one
  have hδb : δ ≤ (A - 5) / 3 ∧ δ ≤ (1 : ℝ) := by
    rw [hδdef]; exact ⟨min_le_left _ _, min_le_right _ _⟩
  have hδ1 : δ ≤ (2 : ℝ) := hδb.2.trans (by norm_num : (1 : ℝ) ≤ (2 : ℝ))
  have hrate : (5 : ℝ) + 3 * δ / 2 < A := by
    have hle : (3 : ℝ) * δ / 2 ≤ (A - 5) / 2 := by
      have := mul_le_mul_of_nonneg_right hδb.1 (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 2)
      linarith
    linarith
  exact Vmin_31_perron_of_pow_rate_of_delta hδ0 hδ1 hrate h
/-- §2zZBI(4) 圆周版本（带 δ 松弛量）。 -/
theorem Vmin_31_perron_of_circleD31DiffPow_of_delta
    (hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ)) {A δ : ℝ}
    (hδ0 : (0 : ℝ) < δ) (hδ1 : δ ≤ (2 : ℝ)) (hA : (5 : ℝ) + 3 * δ / 2 < A)
    (h : circleD31DiffPow A) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  classical
  refine Vmin_31_perron_of_pow_rate_of_delta hδ0 hδ1 hA ?_
  unfold paperLineD31DiffPow
  filter_upwards [h, eventually_perronEps_pos, eventually_ge_atTop 2] with N hC hε hN2 t
  exact norm_D31_sub_tildeD31_paperLine_le_of_circle_bound (by omega) hZ hε _ hC t
/-- §2zZBI(5) **靶心门槛从 `A > 11/2` 降到 `A > 5`**，无 `hZ`（用 `zeta_zeros_critical_strip`）。 -/
theorem Vmin_31_perron_of_exists_circleD31DiffPow_gt5
    (h : ∃ A : ℝ, (5 : ℝ) < A ∧ circleD31DiffPow A) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  classical
  obtain ⟨A, hA, hc⟩ := h
  set δ := min ((A - 5) / 3) (1 : ℝ) with hδdef
  have hδ0 : (0 : ℝ) < δ := lt_min (by linarith) zero_lt_one
  have hδb : δ ≤ (A - 5) / 3 ∧ δ ≤ (1 : ℝ) := by
    rw [hδdef]; exact ⟨min_le_left _ _, min_le_right _ _⟩
  have hδ1 : δ ≤ (2 : ℝ) := hδb.2.trans (by norm_num)
  have hrate : (5 : ℝ) + 3 * δ / 2 < A := by
    have hle : (3 : ℝ) * δ / 2 ≤ (A - 5) / 2 := by
      have := mul_le_mul_of_nonneg_right hδb.1 (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 2)
      linarith
    linarith
  have hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ) := fun ρ hρ =>
    (zeta_zeros_critical_strip ρ hρ).2.le
  exact Vmin_31_perron_of_circleD31DiffPow_of_delta hZ hδ0 hδ1 hrate hc

/-! ## §2zZBJ 主弧截断是 sub-power 的：把解析门槛从 `A > 5` 降到 `A > 4`

§2zZBI 的速率算术里，`paramP N` 只被 `paramP N ≤ N`（来自 `2P² ≤ N`）约束，于是
`B_N = 1 + paramP N·(2/π)·(1+log(N+1))² ≤ 18·N·log²N` 白吃了 **一个完整的 `N` 幂次**。
但 Def 7.1 取的是 `P = arcCutoff N = exp((log N)^{1/4})`，它比 **任何** `N` 的幂都可忽略：
`∀ δ > 0, ∀ᶠ N, paramP N ≤ N^δ`（论文 §7.1/§18.2 把 `P` 归进 `L^{O(1)}` slack 正是用这一条）。
代回去：`B_N ≤ 18·N^δ·log²N`，速率上界变成 `1728·log³N / N^{A − (4 + 5δ/2)}`，
令 `δ → 0` 即得门槛 **`A > 4`**。

这里的 `4` 就是围道高度指数（`T = N^{4+perronEps N}`），没有别的来源；
要再往下降必须动 §2zZBI 末尾说的结构上限（压低高度 / 改用 `L²` 放大）。
**仍然没有证明** `circleD31DiffPow A` 本身——公理照旧保留。 -/

/-- §2zZBJ(0) **`paramP` 是 sub-power 的**：对任意 `δ > 0`，`paramP N ≤ (N:ℝ)^δ` 最终成立。
证明只用 `paramP N = exp((log N)^{1/4})`（`Definitions.arcCutoff`）与
`(log N)^{1/4} = (log N)/(log N)^{3/4} ≤ δ·log N`。
规范证明在 `Goldbach/PerronD31.lean` 末尾（§2zZBK(0)），此处只做别名以免重复劳动。 -/
theorem eventually_paramP_le_rpow {δ : ℝ} (hδ : (0 : ℝ) < δ) :
    ∀ᶠ (N : ℕ) in atTop, paramP N ≤ (N : ℝ) ^ δ := _root_.eventually_paramP_le_rpow hδ

/-- §2zZBJ(1) 把 §2zZBI 的 `paramP N ≤ N` 换成 §2zZBJ(0) 的 `paramP N ≤ N^δ`：
`B_N ≤ 18·N^δ·log²N`，于是同一条速率链给出
`2·N^{4+ε}·(N^{−A}·3·(4N)^{1+ε/2}·B_N)/(N/logN) ≤ 1728·log³N/N^{A − (4 + 5δ/2)}`。 -/
theorem pow_rate_tendsto_of_delta_pow {A δ : ℝ} (hδ0 : (0 : ℝ) < δ) (hδ1 : δ ≤ (1 : ℝ))
    (hrate : (4 : ℝ) + 5 * δ / 2 < A) :
    Tendsto (fun N : ℕ =>
      2 * (N : ℝ) ^ (4 + perronEps N) *
        ((N : ℝ) ^ (-A) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) *
          (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) /
        ((N : ℝ) / logN N)) atTop (𝓝 0) := by
  classical
  have hten : Tendsto (fun N : ℕ =>
      (1728 : ℝ) * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (A - ((4 : ℝ) + 5 * δ / 2))))
      atTop (𝓝 0) := by
    have hcz : Tendsto (fun _ : ℕ => (1728 : ℝ)) atTop (𝓝 1728) := tendsto_const_nhds
    have := Tendsto.mul hcz
      ((tendsto_log_pow_div_rpow 3 (A - ((4 : ℝ) + 5 * δ / 2))
        (by linarith : (0 : ℝ) < A - ((4 : ℝ) + 5 * δ / 2))).comp tendsto_natCast_atTop_atTop)
    simpa using this
  have hmain : ∀ᶠ N : ℕ in atTop,
      2 * (N : ℝ) ^ (4 + perronEps N) *
        ((N : ℝ) ^ (-A) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) *
          (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) /
        ((N : ℝ) / logN N) ≤
        (1728 : ℝ) * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (A - ((4 : ℝ) + 5 * δ / 2))) := by
    filter_upwards [eventually_ge_atTop 9, perronEps_tendsto_zero.eventually (Iio_mem_nhds hδ0),
        eventually_paramP_le_rpow hδ0] with N hN9 he hPN
    have hN0 : (0 : ℝ) < (N : ℝ) := by
      have : (0 : ℕ) < N := by omega
      exact_mod_cast this
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : (1 : ℕ) ≤ N := by omega
      exact_mod_cast this
    have h40 : (0 : ℝ) ≤ (4 : ℝ) * (N : ℝ) := by positivity
    have hL : (1 : ℝ) ≤ Real.log (N : ℝ) := logN_ge_one N hN9
    have hL0 : (0 : ℝ) < Real.log (N : ℝ) := by linarith
    have hP0 : (0 : ℝ) ≤ paramP N := (paramP_pos N).le
    have hNd0 : (0 : ℝ) ≤ (N : ℝ) ^ δ := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hpi : (2 : ℝ) / Real.pi ≤ (1 : ℝ) :=
      (div_le_one Real.pi_pos).mpr (by linarith [Real.two_le_pi])
    have hLp : (0 : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ N + 1))
    have hs0 : (0 : ℝ) ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by linarith [hLp]
    have hE0 : (0 : ℝ) ≤ (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
      refine add_nonneg zero_le_one
        (mul_nonneg (mul_nonneg hP0 (div_nonneg zero_le_two Real.pi_pos.le)) (pow_nonneg hs0 2))
    have hG0 : (0 : ℝ) ≤ (N : ℝ) ^ (-A) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hF0 : (0 : ℝ) ≤ (4 * (N : ℝ)) ^ (1 + perronEps N / 2) := Real.rpow_nonneg h40 _
    have hH0 : (0 : ℝ) ≤ (N : ℝ) ^ (1 + δ / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hL20 : (0 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := pow_nonneg (le_of_lt hL0) 2
    have hlogN1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ (2 : ℝ) * Real.log (N : ℝ) := by
      rw [show ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 by simp]
      refine le_trans (Real.log_le_log (by nlinarith)
        (by nlinarith : (N : ℝ) + 1 ≤ (2 : ℝ) * (N : ℝ))) ?_
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (N : ℝ) ≠ 0)]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ))]
    have hsq : (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ (9 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      have h1 : (1 : ℝ) + Real.log ((N + 1 : ℕ) : ℝ) ≤ (3 : ℝ) * Real.log (N : ℝ) := by linarith
      have h30 : (0 : ℝ) ≤ (3 : ℝ) * Real.log (N : ℝ) :=
        mul_nonneg (by norm_num) (le_of_lt hL0)
      calc (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
          = (1 + Real.log ((N + 1 : ℕ) : ℝ)) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by rw [pow_two]
        _ ≤ (3 * Real.log (N : ℝ)) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 hs0
        _ ≤ (3 * Real.log (N : ℝ)) * (3 * Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 h30
        _ = (9 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
    have hBd : (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
        ≤ (18 : ℝ) * (N : ℝ) ^ δ * (Real.log (N : ℝ)) ^ 2 := by
      have h9 : (1 : ℝ) ≤ (9 : ℝ) * (N : ℝ) ^ δ * (Real.log (N : ℝ)) ^ 2 := by
        have hNd1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow hN1 (by linarith)
        have hlg : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by
          nlinarith [hL]
        nlinarith
      have hX : paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
          ≤ paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hpi hP0).trans_eq (mul_one _)) (pow_nonneg hs0 2)
      have hY : paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
          ≤ paramP N * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hP0
      have hY2 : paramP N * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2)
          ≤ (N : ℝ) ^ δ * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hPN (mul_nonneg (by norm_num) hL20)
      have hZ : (N : ℝ) ^ δ * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2)
          = (9 : ℝ) * (N : ℝ) ^ δ * (Real.log (N : ℝ)) ^ 2 := by ring
      calc (1 : ℝ) + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
          ≤ 1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 :=
            add_le_add (le_refl (1 : ℝ)) hX
        _ ≤ 1 + (paramP N * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2)) := add_le_add (le_refl 1) hY
        _ ≤ 1 + ((N : ℝ) ^ δ * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2)) := add_le_add (le_refl 1) hY2
        _ = 1 + (9 : ℝ) * (N : ℝ) ^ δ * (Real.log (N : ℝ)) ^ 2 := by rw [hZ]
        _ ≤ (9 : ℝ) * (N : ℝ) ^ δ * (Real.log (N : ℝ)) ^ 2
            + (9 : ℝ) * (N : ℝ) ^ δ * (Real.log (N : ℝ)) ^ 2 :=
            add_le_add h9 (le_refl _)
        _ = (18 : ℝ) * (N : ℝ) ^ δ * (Real.log (N : ℝ)) ^ 2 := by ring
    have hA : (2 : ℝ) * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-A) *
        (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) *
          (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)))
        ≤ (96 : ℝ) * (N : ℝ) ^ ((5 : ℝ) + 3 * δ / 2 - A) *
          (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
      have h1 : (N : ℝ) ^ (4 + perronEps N) ≤ (N : ℝ) ^ (4 + δ : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have h4N : (1 : ℝ) ≤ (4 : ℝ) * (N : ℝ) := by nlinarith
      have h2 : (4 * (N : ℝ)) ^ (1 + perronEps N / 2) ≤ (4 * (N : ℝ)) ^ (1 + δ / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h4N (by linarith)
      have h3 : (4 * (N : ℝ)) ^ (1 + δ / 2 : ℝ) ≤ (16 : ℝ) * (N : ℝ) ^ (1 + δ / 2 : ℝ) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ (4 : ℝ)) (Nat.cast_nonneg N)]
        refine mul_le_mul_of_nonneg_right ?_ hH0
        calc (4 : ℝ) ^ (1 + δ / 2 : ℝ) ≤ (4 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ (4 : ℝ))
              (by linarith : (1 : ℝ) + δ / 2 ≤ (2 : ℝ))
          _ = (16 : ℝ) := by rw [Real.rpow_two]; norm_num
      have h23 : (4 * (N : ℝ)) ^ (1 + perronEps N / 2) ≤ (16 : ℝ) * (N : ℝ) ^ (1 + δ / 2 : ℝ) :=
        le_trans h2 h3
      have hFE : (3 : ℝ) * (4 * (N : ℝ)) ^ (1 + perronEps N / 2)
          * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
          ≤ (3 : ℝ) * ((16 : ℝ) * (N : ℝ) ^ (1 + δ / 2 : ℝ))
            * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h23
          (by norm_num : (0 : ℝ) ≤ (3 : ℝ))) hE0
      have hhe : (0 : ℝ) ≤ (3 : ℝ) * (4 * (N : ℝ)) ^ (1 + perronEps N / 2)
          * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) :=
        mul_nonneg (mul_nonneg (by norm_num) hF0) hE0
      calc (2 : ℝ) * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-A) *
          (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) *
            (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)))
          = (2 * (N : ℝ) ^ (4 + perronEps N)) * (N : ℝ) ^ (-A)
            * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2)
              * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) := by ring
        _ ≤ (2 * (N : ℝ) ^ (4 + δ : ℝ)) * (N : ℝ) ^ (-A)
            * (3 * ((16 : ℝ) * (N : ℝ) ^ (1 + δ / 2 : ℝ))
              * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) :=
            mul3_le (mul_le_mul_of_nonneg_left h1 zero_le_two) (le_refl _) hFE
              (mul_nonneg zero_le_two (Real.rpow_nonneg (Nat.cast_nonneg N) _)) hG0 hhe
        _ = (96 : ℝ) * ((N : ℝ) ^ (4 + δ : ℝ) * (N : ℝ) ^ (-A) * (N : ℝ) ^ (1 + δ / 2 : ℝ))
          * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by ring
        _ = (96 : ℝ) * (N : ℝ) ^ ((5 : ℝ) + 3 * δ / 2 - A)
          * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
          rw [← Real.rpow_add hN0 ((4 + δ) : ℝ) (-A),
            ← Real.rpow_add hN0 (((4 + δ) : ℝ) + (-A : ℝ)) ((1 + δ / 2) : ℝ)]
          congr 1
          ring
    have hdv : (N : ℝ) ^ ((5 : ℝ) + 3 * δ / 2 - A) / (N : ℝ)
        = (N : ℝ) ^ ((4 : ℝ) + 3 * δ / 2 - A) := by
      rw [rpow_div_aux (N : ℝ) hN0 ((5 : ℝ) + 3 * δ / 2 - A)]
      congr 1
      ring
    have hp1 : (N : ℝ) ^ ((4 : ℝ) + 3 * δ / 2 - A) * (N : ℝ) ^ δ
        = (N : ℝ) ^ ((4 : ℝ) + 5 * δ / 2 - A) := by
      rw [← Real.rpow_add hN0 ((4 : ℝ) + 3 * δ / 2 - A) δ]
      congr 1
      ring
    have hp2 : (Real.log (N : ℝ)) ^ 2 * Real.log (N : ℝ) = (Real.log (N : ℝ)) ^ 3 :=
      (pow_succ (Real.log (N : ℝ)) 2).symm
    have hnp : (0 : ℝ) ≤ (96 : ℝ) * (N : ℝ) ^ ((4 : ℝ) + 3 * δ / 2 - A) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    have hle : ((N : ℝ) / logN N) = ((N : ℝ) / Real.log (N : ℝ)) := by simp [logN]
    calc 2 * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-A) *
        (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) *
          (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) / ((N : ℝ) / logN N)
        = 2 * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-A) *
          (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) *
            (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) /
          ((N : ℝ) / Real.log (N : ℝ)) := by rw [hle]
      _ = 2 * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-A) *
          (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) *
            (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) *
          Real.log (N : ℝ) / (N : ℝ) := by rw [div_div_eq_mul_div]
      _ ≤ (96 : ℝ) * (N : ℝ) ^ ((5 : ℝ) + 3 * δ / 2 - A)
          * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
          Real.log (N : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hA (le_of_lt hL0)) (Nat.cast_nonneg N)
      _ = (96 : ℝ) * ((N : ℝ) ^ ((5 : ℝ) + 3 * δ / 2 - A) / (N : ℝ))
          * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
          Real.log (N : ℝ) := by ring
      _ = (96 : ℝ) * (N : ℝ) ^ ((4 : ℝ) + 3 * δ / 2 - A)
          * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
          Real.log (N : ℝ) := by rw [hdv]
      _ ≤ (96 : ℝ) * (N : ℝ) ^ ((4 : ℝ) + 3 * δ / 2 - A)
          * ((18 : ℝ) * (N : ℝ) ^ δ * (Real.log (N : ℝ)) ^ 2) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBd hnp) (le_of_lt hL0)
      _ = (96 : ℝ) * (18 : ℝ) * ((N : ℝ) ^ ((4 : ℝ) + 3 * δ / 2 - A) * (N : ℝ) ^ δ)
          * ((Real.log (N : ℝ)) ^ 2 * Real.log (N : ℝ)) := by ring
      _ = (1728 : ℝ) * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (A - ((4 : ℝ) + 5 * δ / 2))) := by
        rw [hp1, hp2]
        have hpc : (96 : ℝ) * (18 : ℝ) * (N : ℝ) ^ ((4 : ℝ) + 5 * δ / 2 - A)
            * (Real.log (N : ℝ)) ^ 3
            = (1728 : ℝ) * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (A - ((4 : ℝ) + 5 * δ / 2))) := by
          rw [show ((4 : ℝ) + 5 * δ / 2 - A) = -(A - ((4 : ℝ) + 5 * δ / 2)) from by ring,
            rpow_neg_div (N : ℝ) hN0 (A - ((4 : ℝ) + 5 * δ / 2)), div_eq_mul_inv]
          ring
        exact hpc
  have hnonneg : ∀ᶠ N : ℕ in atTop,
      (0 : ℝ) ≤ 2 * (N : ℝ) ^ (4 + perronEps N) * ((N : ℝ) ^ (-A) *
        (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) *
          (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) /
        ((N : ℝ) / logN N) := by
    filter_upwards [eventually_ge_atTop 9] with N hN9
    have hP0 : (0 : ℝ) ≤ paramP N := (paramP_pos N).le
    have hL : (1 : ℝ) ≤ Real.log (N : ℝ) := logN_ge_one N hN9
    have hN0 : (0 : ℝ) < (N : ℝ) := by
      have : (0 : ℕ) < N := by omega
      exact_mod_cast this
    have hLp : (0 : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ N + 1))
    have hs0 : (0 : ℝ) ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by linarith [hLp]
    have h40 : (0 : ℝ) ≤ (4 : ℝ) * (N : ℝ) := by positivity
    have h1 : (0 : ℝ) ≤ (2 : ℝ) * (N : ℝ) ^ (4 + perronEps N) :=
      mul_nonneg zero_le_two (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    have h2 : (0 : ℝ) ≤ (N : ℝ) ^ (-A) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) *
        (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)
        (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg h40 _))
          (add_nonneg zero_le_one
            (mul_nonneg (mul_nonneg hP0 (div_nonneg zero_le_two Real.pi_pos.le))
              (pow_nonneg hs0 2))))
    refine div_nonneg (mul_nonneg h1 h2)
      (div_nonneg (Nat.cast_nonneg N)
        (le_of_lt (show (0 : ℝ) < logN N from
          lt_of_lt_of_le zero_lt_one (by simpa [logN] using hL))))
  refine squeeze_zero' hnonneg hmain hten

/-- §2zZBJ(2) 门槛降低（纸面线形式，带 δ 松弛量）：`A > 4 + 5δ/2`（`0 < δ ≤ 1`）。 -/
theorem Vmin_31_perron_of_pow_rate_of_delta_pow {A δ : ℝ} (hδ0 : (0 : ℝ) < δ)
    (hδ1 : δ ≤ (1 : ℝ)) (hrate : (4 : ℝ) + 5 * δ / 2 < A) (h : paperLineD31DiffPow A) :
    Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  Vmin_31_perron_of_paperLineD31Diff (fun N => (N : ℝ) ^ (-A)) h
    (pow_rate_tendsto_of_delta_pow hδ0 hδ1 hrate)

/-- §2zZBJ(3) **解析门槛 `A > 5` → `A > 4`**（纸面线版本）：取 `δ = min ((A−4)/3) 1`。 -/
theorem Vmin_31_perron_of_paperLineD31DiffPow_gt4 {A : ℝ} (hA : (4 : ℝ) < A)
    (h : paperLineD31DiffPow A) :
    Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  classical
  set δ := min ((A - 4) / 3) (1 : ℝ) with hδdef
  have hδ0 : (0 : ℝ) < δ := lt_min (by linarith) zero_lt_one
  have hδb : δ ≤ (A - 4) / 3 ∧ δ ≤ (1 : ℝ) := by
    rw [hδdef]; exact ⟨min_le_left _ _, min_le_right _ _⟩
  have hrate : (4 : ℝ) + 5 * δ / 2 < A := by
    have hle : (5 : ℝ) * δ / 2 ≤ (5 : ℝ) * (A - 4) / 6 := by
      have := mul_le_mul_of_nonneg_right hδb.1 (by norm_num : (0 : ℝ) ≤ (5 : ℝ) / 2)
      linarith
    have : (5 : ℝ) * (A - 4) / 6 < A - 4 := by linarith
    linarith
  exact Vmin_31_perron_of_pow_rate_of_delta_pow hδ0 hδb.2 hrate h

/-- §2zZBJ(4) 圆周版本（带 δ 松弛量，门槛 `4 + 5δ/2`）。 -/
theorem Vmin_31_perron_of_circleD31DiffPow_of_delta_pow
    (hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ)) {A δ : ℝ}
    (hδ0 : (0 : ℝ) < δ) (hδ1 : δ ≤ (1 : ℝ)) (hA : (4 : ℝ) + 5 * δ / 2 < A)
    (h : circleD31DiffPow A) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  classical
  refine Vmin_31_perron_of_pow_rate_of_delta_pow hδ0 hδ1 hA ?_
  unfold paperLineD31DiffPow
  filter_upwards [h, eventually_perronEps_pos, eventually_ge_atTop 2] with N hC hε hN2 t
  exact norm_D31_sub_tildeD31_paperLine_le_of_circle_bound (by omega) hZ hε _ hC t

/-- §2zZBJ(5) **靶心门槛从 `A > 5` 降到 `A > 4`**，无 `hZ`（用 `zeta_zeros_critical_strip`）。
这是 §2zZBI(5) 的严格加强：`circleD31DiffPow A` 的形式完全不变，只要求更小的指数。 -/
theorem Vmin_31_perron_of_exists_circleD31DiffPow_gt4
    (h : ∃ A : ℝ, (4 : ℝ) < A ∧ circleD31DiffPow A) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  classical
  obtain ⟨A, hA, hc⟩ := h
  set δ := min ((A - 4) / 3) (1 : ℝ) with hδdef
  have hδ0 : (0 : ℝ) < δ := lt_min (by linarith) zero_lt_one
  have hδb : δ ≤ (A - 4) / 3 ∧ δ ≤ (1 : ℝ) := by
    rw [hδdef]; exact ⟨min_le_left _ _, min_le_right _ _⟩
  have hrate : (4 : ℝ) + 5 * δ / 2 < A := by
    have hle : (5 : ℝ) * δ / 2 ≤ (5 : ℝ) * (A - 4) / 6 := by
      have := mul_le_mul_of_nonneg_right hδb.1 (by norm_num : (0 : ℝ) ≤ (5 : ℝ) / 2)
      linarith
    have : (5 : ℝ) * (A - 4) / 6 < A - 4 := by linarith
    linarith
  have hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ) := fun ρ hρ =>
    (zeta_zeros_critical_strip ρ hρ).2.le
  exact Vmin_31_perron_of_circleD31DiffPow_of_delta_pow hZ hδ0 hδb.2 hrate hc

/-- §2zZBJ(6) 具名 Prop 版（对照 §2zZN(4) :5191）：第二条路线的门槛 `11/2` → `4`。 -/
theorem axiomPerronStmt_of_exists_circleD31DiffPow_gt4
    (h : ∃ A : ℝ, (4 : ℝ) < A ∧ circleD31DiffPow A) : axiomPerronStmt :=
  Vmin_31_perron_of_exists_circleD31DiffPow_gt4 h

/-- §2zZBJ(7) **三线合一（更新版）**：把 §2zZO(5)（:5268）第二条分支的圆周门槛
从 `A > 11/2` 换成 `A > 4`。其余两条分支逐字不变。
同样**没有证明**三个分支中的任何一个。 -/
theorem axiomPerronStmt_of_any_route_gt4
    (h : smoothLayer_o ∨ ((∃ A : ℝ, (4 : ℝ) < A ∧ circleD31DiffPow A) ∨
        (contourShift_o ∧ v31MajorArc_o))) : axiomPerronStmt := by
  classical
  rcases h with hs | hr
  · exact axiomPerronStmt_of_smoothLayer_o hs
  rcases hr with hc | ⟨hshift, hmajor⟩
  · exact axiomPerronStmt_of_exists_circleD31DiffPow_gt4 hc
  exact axiomPerronStmt_of_named_gaps hshift hmajor

/-- §2zZBJ(8) **§2zZO(5) 的旧门槛是新门槛的特例**（只用 `4 ≤ 5`，不动
`circleD31DiffPow` 内部）：把「放松」这件事写成机器可检验的蕴含。 -/
theorem axiomPerronStmt_of_any_route_gt4_of_any_route
    (h : smoothLayer_o ∨ ((∃ A : ℝ, (5 : ℝ) < A ∧ circleD31DiffPow A) ∨
        (contourShift_o ∧ v31MajorArc_o))) : axiomPerronStmt := by
  classical
  rcases h with hs | hr
  · exact axiomPerronStmt_of_any_route_gt4 (Or.inl hs)
  rcases hr with ⟨A, hA, hc⟩ | ⟨hshift, hmajor⟩
  · exact axiomPerronStmt_of_any_route_gt4
      (Or.inr (Or.inl ⟨A, lt_of_lt_of_le (by norm_num : (4 : ℝ) < (5 : ℝ)) (le_of_lt hA), hc⟩))
  exact axiomPerronStmt_of_any_route_gt4 (Or.inr (Or.inr ⟨hshift, hmajor⟩))


/-! ## §2zZBL(0) 速率算术本身没有 `4`：把 §2zZBJ(1) 的高度写成参数

§2zZBJ 的门槛 `A > 4` 里那个 `4` **只**来自速率假设里被写死的
`2 · (N : ℝ) ^ (4 + perronEps N)`（即围道截断高度 `T = N^{4+ε}`），
而不是来自任何不等式技巧：`(4N)^{1+ε/2}` 里的 `4` 是 `4N`，`16/96/18/1728`
都是与高度无关的常数。把同一个证明里的高度 `4` 换成参数 `h`，
账目就变成 `h + 3ε/2 + δ − A`，条件是 **`h + 5δ/2 < A`**，对 `h` **没有任何下界要求**
（`N^{h+ε} ≤ N^{h+δ}` 只用 `1 ≤ N`）。

于是「门槛是 `4`」这件事被精确定位成一个**表示层**的事实：
要把 `A > 4` 降到 `A > 2 + η`，需要的是把 §2zR 那条
`Vmin_31_perron_of_paperLineD31Diff`（:3273）的速率假设在**高度 `h` 的围道上**重新得到，
而不是改进任何解析估计。这一节只做速率侧的参数化；围道侧见 §2zZBL(1) 以后。 -/

theorem pow_rate_tendsto_of_delta_pow_of_height {A δ h : ℝ} (hδ0 : (0 : ℝ) < δ) (hδ1 : δ ≤ (1 : ℝ))
    (hrate : h + 5 * δ / 2 < A) :
    Tendsto (fun N : ℕ =>
      2 * (N : ℝ) ^ (h + perronEps N) *
        ((N : ℝ) ^ (-A) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) *
          (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) /
        ((N : ℝ) / logN N)) atTop (𝓝 0) := by
  classical
  have hten : Tendsto (fun N : ℕ =>
      (1728 : ℝ) * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (A - (h + 5 * δ / 2))))
      atTop (𝓝 0) := by
    have hcz : Tendsto (fun _ : ℕ => (1728 : ℝ)) atTop (𝓝 1728) := tendsto_const_nhds
    have := Tendsto.mul hcz
      ((tendsto_log_pow_div_rpow 3 (A - (h + 5 * δ / 2))
        (by linarith : (0 : ℝ) < A - (h + 5 * δ / 2))).comp tendsto_natCast_atTop_atTop)
    simpa using this
  have hmain : ∀ᶠ N : ℕ in atTop,
      2 * (N : ℝ) ^ (h + perronEps N) *
        ((N : ℝ) ^ (-A) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) *
          (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) /
        ((N : ℝ) / logN N) ≤
        (1728 : ℝ) * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (A - (h + 5 * δ / 2))) := by
    filter_upwards [eventually_ge_atTop 9, perronEps_tendsto_zero.eventually (Iio_mem_nhds hδ0),
        eventually_paramP_le_rpow hδ0] with N hN9 he hPN
    have hN0 : (0 : ℝ) < (N : ℝ) := by
      have : (0 : ℕ) < N := by omega
      exact_mod_cast this
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : (1 : ℕ) ≤ N := by omega
      exact_mod_cast this
    have h40 : (0 : ℝ) ≤ (4 : ℝ) * (N : ℝ) := by positivity
    have hL : (1 : ℝ) ≤ Real.log (N : ℝ) := logN_ge_one N hN9
    have hL0 : (0 : ℝ) < Real.log (N : ℝ) := by linarith
    have hP0 : (0 : ℝ) ≤ paramP N := (paramP_pos N).le
    have hNd0 : (0 : ℝ) ≤ (N : ℝ) ^ δ := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hpi : (2 : ℝ) / Real.pi ≤ (1 : ℝ) :=
      (div_le_one Real.pi_pos).mpr (by linarith [Real.two_le_pi])
    have hLp : (0 : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ N + 1))
    have hs0 : (0 : ℝ) ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by linarith [hLp]
    have hE0 : (0 : ℝ) ≤ (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
      refine add_nonneg zero_le_one
        (mul_nonneg (mul_nonneg hP0 (div_nonneg zero_le_two Real.pi_pos.le)) (pow_nonneg hs0 2))
    have hG0 : (0 : ℝ) ≤ (N : ℝ) ^ (-A) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hF0 : (0 : ℝ) ≤ (4 * (N : ℝ)) ^ (1 + perronEps N / 2) := Real.rpow_nonneg h40 _
    have hH0 : (0 : ℝ) ≤ (N : ℝ) ^ (1 + δ / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hL20 : (0 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := pow_nonneg (le_of_lt hL0) 2
    have hlogN1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ (2 : ℝ) * Real.log (N : ℝ) := by
      rw [show ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 by simp]
      refine le_trans (Real.log_le_log (by nlinarith)
        (by nlinarith : (N : ℝ) + 1 ≤ (2 : ℝ) * (N : ℝ))) ?_
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (N : ℝ) ≠ 0)]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ))]
    have hsq : (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ (9 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      have h1 : (1 : ℝ) + Real.log ((N + 1 : ℕ) : ℝ) ≤ (3 : ℝ) * Real.log (N : ℝ) := by linarith
      have h30 : (0 : ℝ) ≤ (3 : ℝ) * Real.log (N : ℝ) :=
        mul_nonneg (by norm_num) (le_of_lt hL0)
      calc (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
          = (1 + Real.log ((N + 1 : ℕ) : ℝ)) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by rw [pow_two]
        _ ≤ (3 * Real.log (N : ℝ)) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 hs0
        _ ≤ (3 * Real.log (N : ℝ)) * (3 * Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 h30
        _ = (9 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
    have hBd : (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
        ≤ (18 : ℝ) * (N : ℝ) ^ δ * (Real.log (N : ℝ)) ^ 2 := by
      have h9 : (1 : ℝ) ≤ (9 : ℝ) * (N : ℝ) ^ δ * (Real.log (N : ℝ)) ^ 2 := by
        have hNd1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow hN1 (by linarith)
        have hlg : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by
          nlinarith [hL]
        nlinarith
      have hX : paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
          ≤ paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hpi hP0).trans_eq (mul_one _)) (pow_nonneg hs0 2)
      have hY : paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
          ≤ paramP N * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hP0
      have hY2 : paramP N * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2)
          ≤ (N : ℝ) ^ δ * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hPN (mul_nonneg (by norm_num) hL20)
      have hZ : (N : ℝ) ^ δ * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2)
          = (9 : ℝ) * (N : ℝ) ^ δ * (Real.log (N : ℝ)) ^ 2 := by ring
      calc (1 : ℝ) + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
          ≤ 1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 :=
            add_le_add (le_refl (1 : ℝ)) hX
        _ ≤ 1 + (paramP N * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2)) := add_le_add (le_refl 1) hY
        _ ≤ 1 + ((N : ℝ) ^ δ * ((9 : ℝ) * (Real.log (N : ℝ)) ^ 2)) := add_le_add (le_refl 1) hY2
        _ = 1 + (9 : ℝ) * (N : ℝ) ^ δ * (Real.log (N : ℝ)) ^ 2 := by rw [hZ]
        _ ≤ (9 : ℝ) * (N : ℝ) ^ δ * (Real.log (N : ℝ)) ^ 2
            + (9 : ℝ) * (N : ℝ) ^ δ * (Real.log (N : ℝ)) ^ 2 :=
            add_le_add h9 (le_refl _)
        _ = (18 : ℝ) * (N : ℝ) ^ δ * (Real.log (N : ℝ)) ^ 2 := by ring
    have hA : (2 : ℝ) * (N : ℝ) ^ (h + perronEps N) * ((N : ℝ) ^ (-A) *
        (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) *
          (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)))
        ≤ (96 : ℝ) * (N : ℝ) ^ ((h + (1 : ℝ)) + 3 * δ / 2 - A) *
          (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
      have h1 : (N : ℝ) ^ (h + perronEps N) ≤ (N : ℝ) ^ (h + δ : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have h4N : (1 : ℝ) ≤ (4 : ℝ) * (N : ℝ) := by nlinarith
      have h2 : (4 * (N : ℝ)) ^ (1 + perronEps N / 2) ≤ (4 * (N : ℝ)) ^ (1 + δ / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h4N (by linarith)
      have h3 : (4 * (N : ℝ)) ^ (1 + δ / 2 : ℝ) ≤ (16 : ℝ) * (N : ℝ) ^ (1 + δ / 2 : ℝ) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ (4 : ℝ)) (Nat.cast_nonneg N)]
        refine mul_le_mul_of_nonneg_right ?_ hH0
        calc (4 : ℝ) ^ (1 + δ / 2 : ℝ) ≤ (4 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ (4 : ℝ))
              (by linarith : (1 : ℝ) + δ / 2 ≤ (2 : ℝ))
          _ = (16 : ℝ) := by rw [Real.rpow_two]; norm_num
      have h23 : (4 * (N : ℝ)) ^ (1 + perronEps N / 2) ≤ (16 : ℝ) * (N : ℝ) ^ (1 + δ / 2 : ℝ) :=
        le_trans h2 h3
      have hFE : (3 : ℝ) * (4 * (N : ℝ)) ^ (1 + perronEps N / 2)
          * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
          ≤ (3 : ℝ) * ((16 : ℝ) * (N : ℝ) ^ (1 + δ / 2 : ℝ))
            * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h23
          (by norm_num : (0 : ℝ) ≤ (3 : ℝ))) hE0
      have hhe : (0 : ℝ) ≤ (3 : ℝ) * (4 * (N : ℝ)) ^ (1 + perronEps N / 2)
          * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) :=
        mul_nonneg (mul_nonneg (by norm_num) hF0) hE0
      calc (2 : ℝ) * (N : ℝ) ^ (h + perronEps N) * ((N : ℝ) ^ (-A) *
          (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) *
            (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)))
          = (2 * (N : ℝ) ^ (h + perronEps N)) * (N : ℝ) ^ (-A)
            * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2)
              * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) := by ring
        _ ≤ (2 * (N : ℝ) ^ (h + δ : ℝ)) * (N : ℝ) ^ (-A)
            * (3 * ((16 : ℝ) * (N : ℝ) ^ (1 + δ / 2 : ℝ))
              * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) :=
            mul3_le (mul_le_mul_of_nonneg_left h1 zero_le_two) (le_refl _) hFE
              (mul_nonneg zero_le_two (Real.rpow_nonneg (Nat.cast_nonneg N) _)) hG0 hhe
        _ = (96 : ℝ) * ((N : ℝ) ^ (h + δ : ℝ) * (N : ℝ) ^ (-A) * (N : ℝ) ^ (1 + δ / 2 : ℝ))
          * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by ring
        _ = (96 : ℝ) * (N : ℝ) ^ ((h + (1 : ℝ)) + 3 * δ / 2 - A)
          * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
          rw [← Real.rpow_add hN0 ((h + δ) : ℝ) (-A),
            ← Real.rpow_add hN0 (((h + δ) : ℝ) + (-A : ℝ)) ((1 + δ / 2) : ℝ)]
          congr 1
          ring
    have hdv : (N : ℝ) ^ ((h + (1 : ℝ)) + 3 * δ / 2 - A) / (N : ℝ)
        = (N : ℝ) ^ (h + 3 * δ / 2 - A) := by
      rw [rpow_div_aux (N : ℝ) hN0 ((h + (1 : ℝ)) + 3 * δ / 2 - A)]
      congr 1
      ring
    have hp1 : (N : ℝ) ^ (h + 3 * δ / 2 - A) * (N : ℝ) ^ δ
        = (N : ℝ) ^ (h + 5 * δ / 2 - A) := by
      rw [← Real.rpow_add hN0 (h + 3 * δ / 2 - A) δ]
      congr 1
      ring
    have hp2 : (Real.log (N : ℝ)) ^ 2 * Real.log (N : ℝ) = (Real.log (N : ℝ)) ^ 3 :=
      (pow_succ (Real.log (N : ℝ)) 2).symm
    have hnp : (0 : ℝ) ≤ (96 : ℝ) * (N : ℝ) ^ (h + 3 * δ / 2 - A) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    have hle : ((N : ℝ) / logN N) = ((N : ℝ) / Real.log (N : ℝ)) := by simp [logN]
    calc 2 * (N : ℝ) ^ (h + perronEps N) * ((N : ℝ) ^ (-A) *
        (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) *
          (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) / ((N : ℝ) / logN N)
        = 2 * (N : ℝ) ^ (h + perronEps N) * ((N : ℝ) ^ (-A) *
          (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) *
            (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) /
          ((N : ℝ) / Real.log (N : ℝ)) := by rw [hle]
      _ = 2 * (N : ℝ) ^ (h + perronEps N) * ((N : ℝ) ^ (-A) *
          (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) *
            (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) *
          Real.log (N : ℝ) / (N : ℝ) := by rw [div_div_eq_mul_div]
      _ ≤ (96 : ℝ) * (N : ℝ) ^ ((h + (1 : ℝ)) + 3 * δ / 2 - A)
          * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
          Real.log (N : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hA (le_of_lt hL0)) (Nat.cast_nonneg N)
      _ = (96 : ℝ) * ((N : ℝ) ^ ((h + (1 : ℝ)) + 3 * δ / 2 - A) / (N : ℝ))
          * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
          Real.log (N : ℝ) := by ring
      _ = (96 : ℝ) * (N : ℝ) ^ (h + 3 * δ / 2 - A)
          * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
          Real.log (N : ℝ) := by rw [hdv]
      _ ≤ (96 : ℝ) * (N : ℝ) ^ (h + 3 * δ / 2 - A)
          * ((18 : ℝ) * (N : ℝ) ^ δ * (Real.log (N : ℝ)) ^ 2) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBd hnp) (le_of_lt hL0)
      _ = (96 : ℝ) * (18 : ℝ) * ((N : ℝ) ^ (h + 3 * δ / 2 - A) * (N : ℝ) ^ δ)
          * ((Real.log (N : ℝ)) ^ 2 * Real.log (N : ℝ)) := by ring
      _ = (1728 : ℝ) * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (A - (h + 5 * δ / 2))) := by
        rw [hp1, hp2]
        have hpc : (96 : ℝ) * (18 : ℝ) * (N : ℝ) ^ (h + 5 * δ / 2 - A)
            * (Real.log (N : ℝ)) ^ 3
            = (1728 : ℝ) * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (A - (h + 5 * δ / 2))) := by
          rw [show (h + 5 * δ / 2 - A) = -(A - (h + 5 * δ / 2)) from by ring,
            rpow_neg_div (N : ℝ) hN0 (A - (h + 5 * δ / 2)), div_eq_mul_inv]
          ring
        exact hpc
  have hnonneg : ∀ᶠ N : ℕ in atTop,
      (0 : ℝ) ≤ 2 * (N : ℝ) ^ (h + perronEps N) * ((N : ℝ) ^ (-A) *
        (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) *
          (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) /
        ((N : ℝ) / logN N) := by
    filter_upwards [eventually_ge_atTop 9] with N hN9
    have hP0 : (0 : ℝ) ≤ paramP N := (paramP_pos N).le
    have hL : (1 : ℝ) ≤ Real.log (N : ℝ) := logN_ge_one N hN9
    have hN0 : (0 : ℝ) < (N : ℝ) := by
      have : (0 : ℕ) < N := by omega
      exact_mod_cast this
    have hLp : (0 : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ N + 1))
    have hs0 : (0 : ℝ) ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by linarith [hLp]
    have h40 : (0 : ℝ) ≤ (4 : ℝ) * (N : ℝ) := by positivity
    have h1 : (0 : ℝ) ≤ (2 : ℝ) * (N : ℝ) ^ (h + perronEps N) :=
      mul_nonneg zero_le_two (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    have h2 : (0 : ℝ) ≤ (N : ℝ) ^ (-A) * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2) *
        (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)
        (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg h40 _))
          (add_nonneg zero_le_one
            (mul_nonneg (mul_nonneg hP0 (div_nonneg zero_le_two Real.pi_pos.le))
              (pow_nonneg hs0 2))))
    refine div_nonneg (mul_nonneg h1 h2)
      (div_nonneg (Nat.cast_nonneg N)
        (le_of_lt (show (0 : ℝ) < logN N from
          lt_of_lt_of_le zero_lt_one (by simpa [logN] using hL))))
  refine squeeze_zero' hnonneg hmain hten

/-! ## §2zZBL(4) 解析门槛 `A > 4` → `A > 2`（围道高度可以选在 `(2, A)` 内）

§2zZBL(0)–(3) 之后，主链里已经**没有任何一处**把围道截断高度钉死为 `4`：

| 侧 | 需要的条件 | 来源 |
|---|---|---|
| 速率侧 | `h + 5δ/2 < A` | §2zZBL(0) `pow_rate_tendsto_of_delta_pow_of_height` |
| 左竖边截断 | `2 < h < 5` | §2zZBL(1)(b) `centeredVertical_left_truncation_tendsto_div_NL_of_height` |
| 上下横边 | `2 ≤ h` | §2zZBL(2) 的八个 `…_of_height` |
| 模型侧 `Φ` | `2 < h < 5` | §2zZBL(3) `centeredPerronTildePaperAt_R1_o` |
| Perron 截断端点 | `h > 2` | §2zZBK(2) `centeredPerronPhi_truncation_endpoint_div_NL_tendsto_of_height` |

`4` 之所以曾经是门槛，只是因为 §2zR 那条链把高度**写成**了 `N^{4+ε}`。
现在高度是参数，于是只要 `A > 2`：取 `h := min ((2+A)/2) 3`（满足
`2 < h ≤ 3 < 5` 且 `h < A`）与 `δ := min ((A−h)/3) 1`（满足 `h + 5δ/2 < A`）即可闭合。

**诚实说明**：本节仍然**没有**证明 `circleD31DiffPow A` 或 `paperLineD31DiffPow A`
在任何 `A` 上成立；`A > 2` 只是将**假设的强度**下降（`A > 4` 的每条实例都仍是特例）。
`Vmin_31_perron_axiom` 原样保留，未被本节使用。 -/

/-- **§2zZBL(4)(a)** §2zR(1) 的高度参数化：纸面单一积分的显式放大，
把 `N^{4+ε}` 换成 `N^{h+ε}`（证明逐字相同，只换高度）。 -/
theorem norm_centeredPerronErrorPaperSingle_le_of_height {h : ℝ} (N : ℕ) (hN9 : (9 : ℕ) ≤ N)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) (δ : ℕ → ℝ)
    (hd : ∀ t : ℝ, ‖D31 N ((2 + perronEps N / 2 : ℝ) + t * I)
        - tildeD31 N ((2 + perronEps N / 2 : ℝ) + t * I)‖ ≤ δ N) :
    ‖centeredPerronErrorPaperSingleAt N h‖
      ≤ 2 * (N : ℝ) ^ (h + perronEps N)
          * (δ N * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2)
              * (1 + paramP N * (2 / Real.pi)
                  * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) := by
  have hδ0 : (0 : ℝ) ≤ δ N := le_trans (norm_nonneg _) (hd 0)
  have hT0 : (0 : ℝ) ≤ (N : ℝ) ^ (h + perronEps N) :=
    Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hpint : ∀ t ∈ Set.Icc (-((N : ℝ) ^ (h + perronEps N))) ((N : ℝ) ^ (h + perronEps N)),
      ‖(fun s => (D31 N s - tildeD31 N s) * centeredResiduePhiExt N s)
          ((2 + perronEps N / 2 : ℝ) + t * I)‖
        ≤ δ N * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2)
            * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) := by
    intro t _
    refine le_trans (norm_mul_le _ _) ?_
    refine le_trans (mul_le_mul_of_nonneg_right (hd t) (norm_nonneg _)) ?_
    exact mul_le_mul_of_nonneg_left (phiExt_norm_le_paperLine N hN9 t hP) hδ0
  have hseg := norm_vertSeg_le_twoT_csup (f := fun s =>
      (D31 N s - tildeD31 N s) * centeredResiduePhiExt N s)
      (c := (2 + perronEps N / 2 : ℝ)) (T := (N : ℝ) ^ (h + perronEps N))
      (M := δ N * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2)
        * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)))
      hT0 hpint
  have hnorm := norm_mul_one_div_two_pi_I_le (vertSeg (fun s =>
      (D31 N s - tildeD31 N s) * centeredResiduePhiExt N s)
      (2 + perronEps N / 2) ((N : ℝ) ^ (h + perronEps N)))
  show ‖(1 / (2 * Real.pi * Complex.I : ℂ))
      * vertSeg (fun s => (D31 N s - tildeD31 N s) * centeredResiduePhiExt N s)
        (2 + perronEps N / 2) ((N : ℝ) ^ (h + perronEps N))‖ ≤ _
  exact le_trans hnorm hseg

/-- **§2zZBL(4)(b)** §2zR(2) 的高度参数化：量化充分条件 ⟹ `centeredErrorPaperVertSingle_o_at h`。 -/
theorem errorPaperVertSingleAt_of_paperLineD31Diff_of_height {h : ℝ} (δ : ℕ → ℝ)
    (hd : ∀ᶠ N : ℕ in atTop, ∀ t : ℝ,
        ‖D31 N ((2 + perronEps N / 2 : ℝ) + t * I)
          - tildeD31 N ((2 + perronEps N / 2 : ℝ) + t * I)‖ ≤ δ N)
    (hrate : Tendsto (fun N : ℕ =>
        (2 * (N : ℝ) ^ (h + perronEps N)
            * (δ N * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2)
                * (1 + paramP N * (2 / Real.pi)
                    * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)))) / ((N : ℝ) / logN N))
        atTop (nhds 0)) :
    centeredErrorPaperVertSingle_o_at h := by
  refine squeeze_zero'
    (by
      filter_upwards [hden_eventually] with N hN
      exact div_nonneg (norm_nonneg _) hN) ?_ hrate
  filter_upwards [hd, CrossTerm.eventually_two_paramP_sq_le_N,
    eventually_ge_atTop 9, hden_eventually] with N hdt hPN hN9 hden
  refine div_le_div_of_nonneg_right
    (norm_centeredPerronErrorPaperSingle_le_of_height N hN9 hPN δ hdt) hden

/-- **§2zZBL(4)(c)** §2zR(3) 的高度参数化：纸面线 sup 界 + 高度 `h` 的速率 ⟹ 公理的结论。
对照 :3273（那里高度写死为 `4`，且经由 §2abc 的旧围道链）。 -/
theorem Vmin_31_perron_of_paperLineD31Diff_of_height {h : ℝ} (hh2 : (2 : ℝ) < h)
    (hh5 : h < (5 : ℝ)) (δ : ℕ → ℝ)
    (hd : ∀ᶠ N : ℕ in atTop, ∀ t : ℝ,
        ‖D31 N ((2 + perronEps N / 2 : ℝ) + t * I)
          - tildeD31 N ((2 + perronEps N / 2 : ℝ) + t * I)‖ ≤ δ N)
    (hrate : Tendsto (fun N : ℕ =>
        (2 * (N : ℝ) ^ (h + perronEps N)
            * (δ N * (3 * (4 * (N : ℝ)) ^ (1 + perronEps N / 2)
                * (1 + paramP N * (2 / Real.pi)
                    * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)))) / ((N : ℝ) / logN N))
        atTop (nhds 0)) :
    Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  Vmin_31_perron_of_errorPaperVertSingle_at hh2 hh5
    (errorPaperVertSingleAt_of_paperLineD31Diff_of_height δ hd hrate)

/-- **§2zZBL(4)(d)** 幂次假设 + 任意高度 `h ∈ (2, 5)` 的速率账目（对照 §2zZBJ(2) :7652）。 -/
theorem Vmin_31_perron_of_pow_rate_of_delta_pow_of_height {A δ h : ℝ} (hδ0 : (0 : ℝ) < δ)
    (hδ1 : δ ≤ (1 : ℝ)) (hh2 : (2 : ℝ) < h) (hh5 : h < (5 : ℝ))
    (hrate : h + 5 * δ / 2 < A) (hb : paperLineD31DiffPow A) :
    Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  Vmin_31_perron_of_paperLineD31Diff_of_height hh2 hh5 (fun N => (N : ℝ) ^ (-A)) hb
    (pow_rate_tendsto_of_delta_pow_of_height hδ0 hδ1 hrate)

/-- **§2zZBL(4)(e)** 圆周版本（对照 §2zZBJ(4) :7678，把 `4` 换成参数 `h`）。 -/
theorem Vmin_31_perron_of_circleD31DiffPow_of_delta_pow_of_height
    (hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ)) {A δ h : ℝ}
    (hδ0 : (0 : ℝ) < δ) (hδ1 : δ ≤ (1 : ℝ)) (hh2 : (2 : ℝ) < h) (hh5 : h < (5 : ℝ))
    (hA : h + 5 * δ / 2 < A) (hb : circleD31DiffPow A) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  classical
  refine Vmin_31_perron_of_pow_rate_of_delta_pow_of_height hδ0 hδ1 hh2 hh5 hA ?_
  unfold paperLineD31DiffPow
  filter_upwards [hb, eventually_perronEps_pos, eventually_ge_atTop 2] with N hC hε hN2 t
  exact norm_D31_sub_tildeD31_paperLine_le_of_circle_bound (by omega) hZ hε _ hC t

/-- **§2zZBL(4)(f)** 纸面线形式的门槛下降：`A > 4` ⟶ **`A > 2`**。
取 `h = min ((2+A)/2) 3`，`δ = min ((A−h)/3) 1`。 -/
theorem Vmin_31_perron_of_paperLineD31DiffPow_gt2 {A : ℝ} (hA : (2 : ℝ) < A)
    (hb : paperLineD31DiffPow A) :
    Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  classical
  set hgt := min ((2 + A) / 2) (3 : ℝ) with hgtdef
  have hgt2 : (2 : ℝ) < hgt := by
    rw [hgtdef]; exact lt_min (by linarith) (by norm_num)
  have hgtA : hgt < A := by
    rw [hgtdef]
    rcases lt_or_ge ((2 + A) / 2) (3 : ℝ) with hc | hc
    · rw [min_eq_left hc.le]
      linarith
    · rw [min_eq_right hc]
      linarith
  have hgt5 : hgt < (5 : ℝ) := by
    rw [hgtdef]
    have hle := min_le_right ((2 + A) / 2) (3 : ℝ)
    linarith
  set δ := min ((A - hgt) / 3) (1 : ℝ) with hδdef
  have hδ0 : (0 : ℝ) < δ := by
    rw [hδdef]; exact lt_min (by linarith [hgtA]) zero_lt_one
  have hδb : δ ≤ (A - hgt) / 3 ∧ δ ≤ (1 : ℝ) := by
    rw [hδdef]; exact ⟨min_le_left _ _, min_le_right _ _⟩
  have hrate : hgt + 5 * δ / 2 < A := by
    have hle : (5 : ℝ) * δ / 2 ≤ (5 : ℝ) * (A - hgt) / 6 := by
      have := mul_le_mul_of_nonneg_right hδb.1 (by norm_num : (0 : ℝ) ≤ (5 : ℝ) / 2)
      linarith
    have : (5 : ℝ) * (A - hgt) / 6 < A - hgt := by linarith
    linarith
  exact Vmin_31_perron_of_pow_rate_of_delta_pow_of_height hδ0 hδb.2 hgt2 hgt5 hrate hb

/-- **§2zZBL(4)(g) 靶心**：**`A > 5` → `A > 4` → `A > 2`** 的第三步。
`∃ A, 2 < A ∧ circleD31DiffPow A` ⟹ 公理的结论（无额外零点假设，
用 `zeta_zeros_critical_strip`，它本身是定理）。 -/
theorem Vmin_31_perron_of_exists_circleD31DiffPow_gt2
    (hb : ∃ A : ℝ, (2 : ℝ) < A ∧ circleD31DiffPow A) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  classical
  obtain ⟨A, hA, hc⟩ := hb
  set hgt := min ((2 + A) / 2) (3 : ℝ) with hgtdef
  have hgt2 : (2 : ℝ) < hgt := by
    rw [hgtdef]; exact lt_min (by linarith) (by norm_num)
  have hgtA : hgt < A := by
    rw [hgtdef]
    rcases lt_or_ge ((2 + A) / 2) (3 : ℝ) with hc' | hc'
    · rw [min_eq_left hc'.le]
      linarith
    · rw [min_eq_right hc']
      linarith
  have hgt5 : hgt < (5 : ℝ) := by
    rw [hgtdef]
    have hle := min_le_right ((2 + A) / 2) (3 : ℝ)
    linarith
  set δ := min ((A - hgt) / 3) (1 : ℝ) with hδdef
  have hδ0 : (0 : ℝ) < δ := by
    rw [hδdef]; exact lt_min (by linarith [hgtA]) zero_lt_one
  have hδb : δ ≤ (A - hgt) / 3 ∧ δ ≤ (1 : ℝ) := by
    rw [hδdef]; exact ⟨min_le_left _ _, min_le_right _ _⟩
  have hrate : hgt + 5 * δ / 2 < A := by
    have hle : (5 : ℝ) * δ / 2 ≤ (5 : ℝ) * (A - hgt) / 6 := by
      have := mul_le_mul_of_nonneg_right hδb.1 (by norm_num : (0 : ℝ) ≤ (5 : ℝ) / 2)
      linarith
    have : (5 : ℝ) * (A - hgt) / 6 < A - hgt := by linarith
    linarith
  have hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ (1 : ℝ) := fun ρ hρ =>
    (zeta_zeros_critical_strip ρ hρ).2.le
  exact Vmin_31_perron_of_circleD31DiffPow_of_delta_pow_of_height hZ hδ0 hδb.2 hgt2 hgt5 hrate hc

/-- **§2zZBL(4)(h)** 具名 Prop 层（对照 §2zZBJ(6) :7713）：第二条路线门槛 `4` → `2`。 -/
theorem axiomPerronStmt_of_exists_circleD31DiffPow_gt2
    (hb : ∃ A : ℝ, (2 : ℝ) < A ∧ circleD31DiffPow A) : axiomPerronStmt :=
  Vmin_31_perron_of_exists_circleD31DiffPow_gt2 hb

/-- **§2zZBL(4)(i)** 三线合一（门槛 `2` 版，对照 §2zZBJ(7) :7720）。
同样**没有证明**三个分支中的任何一个。 -/
theorem axiomPerronStmt_of_any_route_gt2
    (hb : smoothLayer_o ∨ ((∃ A : ℝ, (2 : ℝ) < A ∧ circleD31DiffPow A) ∨
        (contourShift_o ∧ v31MajorArc_o))) : axiomPerronStmt := by
  classical
  rcases hb with hs | hr
  · exact axiomPerronStmt_of_smoothLayer_o hs
  rcases hr with hc | ⟨hshift, hmajor⟩
  · exact axiomPerronStmt_of_exists_circleD31DiffPow_gt2 hc
  exact axiomPerronStmt_of_named_gaps hshift hmajor

/-- **§2zZBL(4)(j)** §2zZBJ(7) 的 `A > 4` 是新门槛的**特例**（只用 `2 ≤ 4`）：
把「放松」写成机器可检验的蕴含。 -/
theorem axiomPerronStmt_of_any_route_gt2_of_any_route_gt4
    (hb : smoothLayer_o ∨ ((∃ A : ℝ, (4 : ℝ) < A ∧ circleD31DiffPow A) ∨
        (contourShift_o ∧ v31MajorArc_o))) : axiomPerronStmt := by
  classical
  rcases hb with hs | hr
  · exact axiomPerronStmt_of_any_route_gt2 (Or.inl hs)
  rcases hr with ⟨A, hA, hc⟩ | ⟨hshift, hmajor⟩
  · exact axiomPerronStmt_of_any_route_gt2
      (Or.inr (Or.inl ⟨A, lt_of_lt_of_le (by norm_num : (2 : ℝ) < (4 : ℝ)) (le_of_lt hA), hc⟩))
  exact axiomPerronStmt_of_any_route_gt2 (Or.inr (Or.inr ⟨hshift, hmajor⟩))


/-! ## §2zZBM —— 攻 `D31` 本身：缺口左端的结构与它的竖线衰减

前 22 个 §2zZ… 阶段一直在削弱「需要什么假设」，本节开始把
`paperLineD31DiffPow` / `circleD31DiffPow` 这两条缺口**自身**拆开研究：
`D31 N` 是有限 Dirichlet 多项式（基为 `m+n ∈ [2,2N]`，系数为对角纤维 `convDiag`），
而模型项 `tildeD31 N` 沿**任意**竖线趋于 `0`。于是缺口成立 ⟹ `D31` 自己沿线必须衰减。

### §2zZBM(1) 结构分解与必要条件（无条件、纯定义层）
-/
private lemma tendsto_sub_atTop' (b : ℝ) : Tendsto (fun t : ℝ => t - b) atTop atTop :=
  tendsto_atTop_atTop.mpr fun c => ⟨c + b + 1, fun a ha => show c ≤ a - b from by linarith⟩

/-- **§2zZBM(1)(a′)** `D31 N s` 的定义性展开：它是以 `M = m + n ∈ [2, 2N]` 为基的**有限** Dirichlet
    多项式，系数 `D31Coeff N (m,n) = Λ₃(m)·ρ_n`；按 `M` 分组的版本是下面的 (a)。 -/
theorem D31_apply_eq (N : ℕ) (s : ℂ) :
    D31 N s = ∑ p ∈ D31Idx N, D31Coeff N p * ((p.1 + p.2 : ℕ) : ℂ) ^ (-s) := rfl

/-- **§2zZBM(1)(b)** 模型项沿**任意**竖线趋于 `0`：`‖tildeD31 N (x + t·I)‖ → 0`（`t → +∞`，任意实部 `x`）。
    定量来源是已有的 `tildeD31_norm_le_box_div_horiz`（`T31h:299`，界 `≤ C_N/(|t|−26)`，唯一输入是
    「六个极点虚部 `≤ 26`」）；此前该界只用于水平段的积分估计，**从未**被写成沿线的极限。
    这是「`D31 − tildeD31 = O(N^{-A})` 之所以难」的一半原因：缺口左边在这一线上**必然**趋于 `0`。 -/
theorem norm_tildeD31_tendsto_atImTop (N : ℕ) (hN : 1 < N) (x : ℝ) :
    Tendsto (fun t : ℝ => ‖tildeD31 N (↑x + ↑t * I)‖) atTop (𝓝 0) := by
  have heq : ∀ᶠ t : ℝ in atTop, tildeD31BoxBound N / (t - 26) = tildeD31BoxBound N / (|t| - 26) :=
    eventually_atTop.mpr ⟨0, fun t ht => by rw [abs_of_nonneg ht]⟩
  have hB : Tendsto (fun t : ℝ => tildeD31BoxBound N / (|t| - 26)) atTop (𝓝 0) :=
    ((tendsto_sub_atTop' (26 : ℝ)).const_div_atTop (tildeD31BoxBound N)).congr' heq
  refine squeeze_zero' (eventually_atTop.mpr ⟨0, fun _ _ => norm_nonneg _⟩) ?_ hB
  filter_upwards [eventually_ge_atTop (27 : ℝ)] with t ht
  have ht0 : (0 : ℝ) ≤ t := le_trans (by norm_num : (0 : ℝ) ≤ 27) ht
  exact tildeD31_norm_le_box_div_horiz hN (ht.trans_eq (abs_of_nonneg ht0).symm)

/-- **§2zZBM(1)(c)** 缺口在竖线方向的**必要条件**：假设纸面线缺口成立，则**有限 Dirichlet 多项式**
    `t ↦ D31 N (2 + ε/2 + it)` 在 `t → ∞` 时不超过 `N^{-A} + ε`。
    即：`paperLineD31DiffPow A` 蕴含 `D31` 自己沿纸面线衰减（到 `N^{-A}` 量级）。
    这是新信息：以前各阶段只用缺口的「积分」形式，从未提取它的逐点极限后果。 -/
theorem norm_D31_paperLine_le_pow_add_eps_atImTop (N : ℕ) (hN : 1 < N) (A : ℝ)
    (hd : ∀ t : ℝ, ‖D31 N ((2 + perronEps N / 2 : ℝ) + t * I)
      - tildeD31 N ((2 + perronEps N / 2 : ℝ) + t * I)‖ ≤ (N : ℝ) ^ (-A))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop,
      ‖D31 N ((2 + perronEps N / 2 : ℝ) + t * I)‖ ≤ (N : ℝ) ^ (-A) + ε := by
  classical
  have hlim : Tendsto (fun t : ℝ => ‖tildeD31 N ((2 + perronEps N / 2 : ℝ) + t * I)‖)
      atTop (𝓝 0) := norm_tildeD31_tendsto_atImTop N hN _
  obtain ⟨T0, hT0⟩ := Metric.tendsto_atTop.1 hlim ε hε
  refine eventually_atTop.mpr ⟨T0, fun t ht => ?_⟩
  have h1 : ‖tildeD31 N ((2 + perronEps N / 2 : ℝ) + t * I)‖ < ε := by
    simpa using hT0 t ht
  have h2 : ‖D31 N ((2 + perronEps N / 2 : ℝ) + t * I)‖
      ≤ ‖D31 N ((2 + perronEps N / 2 : ℝ) + t * I)
          - tildeD31 N ((2 + perronEps N / 2 : ℝ) + t * I)‖ + ‖tildeD31 N ((2 + perronEps N / 2 : ℝ) + t * I)‖ := by
    have := norm_add_le (D31 N ((2 + perronEps N / 2 : ℝ) + t * I)
        - tildeD31 N ((2 + perronEps N / 2 : ℝ) + t * I)) (tildeD31 N ((2 + perronEps N / 2 : ℝ) + t * I))
    rwa [sub_add_cancel] at this
  exact h2.trans (add_le_add (hd t) h1.le)

/-- **§2zZBM(1)(d)** 用缺口 Prop 陈述的同一结论（`∀ᶠ N` 展开）。 -/
theorem eventually_norm_D31_paperLine_le_pow_of_paperLine (A : ℝ) (hb : paperLineD31DiffPow A)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ t : ℝ in atTop,
      ‖D31 N ((2 + perronEps N / 2 : ℝ) + t * I)‖ ≤ (N : ℝ) ^ (-A) + ε := by
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (by simpa only [paperLineD31DiffPow] using hb)
  refine Filter.eventually_atTop.mpr ⟨max N0 2, fun N hN => ?_⟩
  exact norm_D31_paperLine_le_pow_add_eps_atImTop N (by omega) A
    (fun t => hN0 N (le_trans (le_max_left _ _) hN) t) ε hε

/-- **§2zZBM(1)(a)** 按 `M = m+n` 分组：`D31 N s = ∑_{2 ≤ M ≤ 2N} convDiag N M · M^{-s}`。
    归档此前只有 `V31 = ∑ κ·convDiag`（`Chapter19b_V31Major.lean:514`），**没有** `D31` 本身的
    Dirichlet-多项式形式；这条把解析缺口 `D31 − tildeD31` 直接翻译成**有限多个整数纤维
    `convDiag N M`** 的陈述。 -/
theorem D31_eq_sum_convDiag (N : ℕ) (s : ℂ) :
    D31 N s = ∑ M ∈ Finset.Icc (2 : ℕ) (2 * N), convDiag N M * ((M : ℕ) : ℂ) ^ (-s) := by
  classical
  have hbound : ∀ p ∈ D31Idx N, 2 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 2 * N := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hp).1
    obtain ⟨h3, h4⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
    exact ⟨by omega, by omega⟩
  have hmaps : Set.MapsTo (fun p : ℕ × ℕ => p.1 + p.2) (↑(D31Idx N))
      (↑(Finset.Icc (2 : ℕ) (2 * N))) := fun p hp => Finset.mem_Icc.mpr (hbound p hp)
  refine (Finset.sum_fiberwise_of_maps_to hmaps _).symm.trans ?_
  apply Finset.sum_congr rfl
  intro M _
  rw [convDiag, ← Finset.sum_filter]
  conv_rhs => rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← (Finset.mem_filter.mp hp).2]

/-! ### §2zZBM(2)(a)(b) Bohr 均值提取的核：非零频率在 `[−T,T]` 上的均值衰减

这是把 §2zZBM(1) 的必要条件继续压到 `convDiag` 系数上的**唯一**缺失机器：
仓库此前只有 `[0,1]` 上的正交性（`Definitions.lean:460`），没有 `T → ∞` 的均值估计。
-/

private lemma integral_exp_mul (z : ℂ) (hz : z ≠ 0) (a b : ℝ) :
    ∫ t in a..b, Complex.exp (z * (t : ℂ))
      = z⁻¹ * Complex.exp (z * (b : ℂ)) - z⁻¹ * Complex.exp (z * (a : ℂ)) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => z⁻¹ * Complex.exp (z * (t : ℂ)))
    (f' := fun t : ℝ => Complex.exp (z * (t : ℂ))) (fun t _ => ?_) ?_
  · have hlin : HasDerivAt (fun s : ℝ => z * (s : ℂ)) (z * 1) t :=
      (Complex.ofRealCLM.hasDerivAt).const_mul z
    have hF : HasDerivAt (fun s : ℝ => z⁻¹ * Complex.exp (z * (s : ℂ)))
        (z⁻¹ * (Complex.exp (z * (t : ℂ)) * (z * 1))) t := hlin.cexp.const_mul z⁻¹
    refine hF.congr_deriv ?_
    calc z⁻¹ * (Complex.exp (z * (t : ℂ)) * (z * 1))
        = Complex.exp (z * (t : ℂ)) * (z⁻¹ * z) * 1 := by ring
      _ = Complex.exp (z * (t : ℂ)) := by rw [inv_mul_cancel₀ hz]; ring
  · exact (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable a b

/-- **§2zZBM(2)(a)** 非零频率的区间均值衰减（Bohr 提取的核）：
    `‖(1/2T)∫_{-T}^{T} e^{iωt} dt‖ ≤ 1/(T·|ω|)`（`ω ≠ 0`, `T > 0`）。
    仓库此前只有 `[0,1]` 上的正交性（`Definitions.lean:460`），没有 `[−T,T]` 上的均值估计。 -/
theorem norm_mean_exp_le (ω : ℝ) (hω : ω ≠ 0) (T : ℝ) (hT : 0 < T) :
    ‖(1 / (2 * (T : ℂ))) * ∫ t in (-T)..T, Complex.exp (↑ω * I * ↑t)‖ ≤ 1 / (T * |ω|) := by
  have hz : (ω : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) Complex.I_ne_zero
  have hint : ∫ t in (-T)..T, Complex.exp (↑ω * I * ↑t)
      = ((ω : ℂ) * I)⁻¹ * Complex.exp (↑ω * I * ↑T)
        - ((ω : ℂ) * I)⁻¹ * Complex.exp (↑ω * I * ↑(-T)) := by
    simpa [mul_assoc] using integral_exp_mul ((ω : ℂ) * I) hz (-T) T
  rw [hint]
  have hT1 : ‖Complex.exp (↑ω * I * ↑T)‖ = 1 := by
    have : (↑ω * I * ↑T : ℂ) = ↑(ω * T) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hT2 : ‖Complex.exp (↑ω * I * ↑(-T))‖ = 1 := by
    have : (↑ω * I * ↑(-T) : ℂ) = ↑(ω * (-T)) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hzinv : ‖((ω : ℂ) * I)⁻¹‖ = 1 / |ω| := by
    rw [norm_inv, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    ring
  have hdiff : ‖((ω : ℂ) * I)⁻¹ * Complex.exp (↑ω * I * ↑T)
        - ((ω : ℂ) * I)⁻¹ * Complex.exp (↑ω * I * ↑(-T))‖ ≤ 2 / |ω| := by
    calc ‖((ω : ℂ) * I)⁻¹ * Complex.exp (↑ω * I * ↑T)
          - ((ω : ℂ) * I)⁻¹ * Complex.exp (↑ω * I * ↑(-T))‖
        ≤ ‖((ω : ℂ) * I)⁻¹ * Complex.exp (↑ω * I * ↑T)‖
          + ‖((ω : ℂ) * I)⁻¹ * Complex.exp (↑ω * I * ↑(-T))‖ := norm_sub_le _ _
      _ = ‖((ω : ℂ) * I)⁻¹‖ * ‖Complex.exp (↑ω * I * ↑T)‖
          + ‖((ω : ℂ) * I)⁻¹‖ * ‖Complex.exp (↑ω * I * ↑(-T))‖ := by rw [norm_mul, norm_mul]
      _ = 1 / |ω| + 1 / |ω| := by rw [hT1, hT2, hzinv]; ring
      _ = 2 / |ω| := by ring
  have hmean : ‖(1 / (2 * (T : ℂ))) * (((ω : ℂ) * I)⁻¹ * Complex.exp (↑ω * I * ↑T)
        - ((ω : ℂ) * I)⁻¹ * Complex.exp (↑ω * I * ↑(-T)))‖
      ≤ (1 / (2 * T)) * (2 / |ω|) := by
    rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hT]
    exact mul_le_mul_of_nonneg_left hdiff (by positivity)
  refine hmean.trans_eq ?_
  have hT0 : (T : ℝ) ≠ 0 := ne_of_gt hT
  have hw0 : |ω| ≠ 0 := ne_of_gt (abs_pos.mpr hω)
  field_simp [hT0, hw0]

/-- **§2zZBM(2)(b)** 于是非零频率的区间均值随 `T → ∞` 趋于 `0`。 -/
theorem tendsto_mean_exp_zero (ω : ℝ) (hω : ω ≠ 0) :
    Tendsto (fun T : ℝ => (1 / (2 * (T : ℂ))) * ∫ t in (-T)..T, Complex.exp (↑ω * I * ↑t))
      atTop (𝓝 0) := by
  have h0 : Tendsto (fun T : ℝ => 1 / (T * |ω|)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Filter.Tendsto.atTop_mul_const (abs_pos.mpr hω) tendsto_id)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T0, hT0⟩ := Metric.tendsto_atTop.1 h0 ε hε
  refine ⟨max T0 1, fun T hT => ?_⟩
  have hT1 : (0 : ℝ) < T := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hT)
  have hb := norm_mean_exp_le ω hω T hT1
  have hlt : 1 / (T * |ω|) < ε := by
    have h := hT0 T (le_trans (le_max_left _ _) hT)
    rwa [dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)] at h
  rw [dist_zero_right]
  exact lt_of_le_of_lt hb hlt

/-! ## §2zZBN —— 论文剩余义务的**无 `opaque`** 刻画：κ-加权的对角系数和

§2zQ 已证「公理陈述 ⟺ `smoothLayer_o`」。但 `smoothLayer_o` 的陈述里含 `epsilonMPole`，
而 `epsilonMPole` 由 `constC0`、`constC3`、`g0`、`zetaZeroMult` 四个 **未指定**的 `opaque`
常数组成（`Chapter18_PoleCancellation.lean:53-62`，注释明写"the paper does not specify its
value"）。仓库里没有任何假设规定它们的值，因此
`‖convDiag N M − epsilonMPole N M − zeroResidueCoeff N M‖ ≤ …`（论文 Prop 18.4b 的逐点形状
`prop184b_smoothLayer_paper`）**不是**一个可以按论文逐项证明的命题：它对这些常数的取值敏感，
而它们的取值在形式化里是自由的。

本节给出论文剩余义务的等价刻画，它**完全不含 `opaque` 常数**：

    kSumConvDiag N := Σ_{2−N ≤ j ≤ N} κ(N,j) · convDiag N (N+j)

并证明

1. `Vmin_31_perron_iff_kSumConvDiag_o`：`Vmin_31_perron_axiom` 的陈述 ⟺ `kSumConvDiag_o`；
2. `kSumConvDiag_eq_pole_add_smooth_add_R1`：恒等式
   `kSumConvDiag N = poleLayerSum N + Σ_j κ·smoothDiffCoeff N(N+j) + R1 N`，
   其中 `poleLayerSum = o(N/L)`（`hpole`，Chapter19c）与 `R1 = o(N/L)`（`R1_o_div_NL`）
   都是已证定理——于是四个 `opaque` 常数**只出现在已被无条件消掉的那一层**；
3. `smoothLayer_o_iff_kSumConvDiag_o`：仓库的论文形状缺口 ⟺ 同一个无 `opaque` 命题；
4. `kSumConvDiag_o_of_prop184b_smoothLayer_paper`：论文 Prop 18.4b 的忠实形式 ⟹ `kSumConvDiag_o`。

如实记录：本节**没有**消除 `Vmin_31_perron_axiom`，也没有引入任何更弱的假设。它做的是把论文
路线剩下的**唯一**解析义务从「含四个未指定常数的陈述」换成「不含任何未指定常数的有限和陈述」，
并证明两者与公理陈述互相等价——这是**刻画**（把不可证明的形状换成可证明的形状），不是削弱。
-/

/-- **κ-加权的对角系数和**（论文 §18.4b 的 k-域对象）。它只含 `kappa` 与 `convDiag`
（进而 `vaughanLambda3`、`rhoWeight`），**不含** `epsilonMPole`、`zeroResidueCoeff`、`R1`，
因而不含 `constC0`、`constC3`、`g0`、`zetaZeroMult`。 -/
noncomputable def kSumConvDiag (N : ℕ) : ℂ :=
  ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
    (kappa N j : ℂ) * convDiag N (((N : ℤ) + j).toNat)

/-- κ-加权的 `smoothDiffCoeff` 和，即 `smoothLayer_o` 的被积对象。 -/
private noncomputable def kSumSmooth (N : ℕ) : ℂ :=
  ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
    (kappa N j : ℂ) * smoothDiffCoeff N (((N : ℤ) + j).toNat)

/-- **论文剩余义务的无 `opaque` 形式**：`Σ_j κ(N,j)·convDiag N (N+j) = o(N / logN N)`。 -/
noncomputable def kSumConvDiag_o : Prop :=
  Tendsto (fun N : ℕ => ‖kSumConvDiag N‖ / ((N : ℝ) / logN N)) atTop (nhds 0)

/-- 归一化范数在最终相等的两个函数之间传递极限。 -/
private lemma tendsto_norm_div_congr {f g : ℕ → ℂ} (h : ∀ᶠ N : ℕ in atTop, f N = g N) :
    Tendsto (fun N : ℕ => ‖f N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) →
      Tendsto (fun N : ℕ => ‖g N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
  fun hf => hf.congr' (h.mono fun N hN => by rw [hN])

/-- `V31 N` 定义上就是 `VminComp (majorArcs N) N 3 1`（`Chapter16_LaplaceMellin.lean:26`），
而 `V31_eq_sum_convDiag` 把 `V31` 写成 κ-加权的 `convDiag` 和。 -/
theorem eventually_VminComp_eq_kSumConvDiag :
    ∀ᶠ N : ℕ in atTop, VminComp (majorArcs N) N 3 1 = kSumConvDiag N := by
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact V31_eq_sum_convDiag N hN

/-- **§2zZBN(1)**：`Vmin_31_perron_axiom` 的陈述 ⟺ 无 `opaque` 的 `kSumConvDiag_o`。
（`R₁ = o(N/L)` 由 `R1_o_div_NL` 给出，故公理陈述与 `‖VminComp‖ = o(N/L)` 等价，
再由 `V31_eq_sum_convDiag` 换成 `convDiag` 的 κ-加权和。） -/
theorem Vmin_31_perron_iff_kSumConvDiag_o :
    (Tendsto (fun N : ℕ =>
        ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0)) ↔
      kSumConvDiag_o := by
  constructor
  · intro h
    exact tendsto_norm_div_congr eventually_VminComp_eq_kSumConvDiag
      (Vmin_o_of_Vmin_31_perron h)
  · intro h
    exact Vmin_31_perron_of_Vmin_o
      (tendsto_norm_div_congr
        (eventually_VminComp_eq_kSumConvDiag.mono fun N hN => hN.symm) h)

/-- **§2zZBN(2)**：分解恒等式。四个 `opaque` 常数只通过 `poleLayerSum` 出现，
而那一层由 `hpole` 无条件地 `o(N/L)`。 -/
theorem kSumConvDiag_eq_pole_add_smooth_add_R1 (N : ℕ) (hN : 2 ≤ N) :
    kSumConvDiag N = poleLayerSum N + kSumSmooth N + R1 N := by
  have h := V31_sub_R1_eq_pole_add_smooth N hN
  have hV : V31 N = kSumConvDiag N := V31_eq_sum_convDiag N hN
  rw [hV] at h
  have h2 : kSumConvDiag N - R1 N = poleLayerSum N + kSumSmooth N := h
  linear_combination h2

/-- **§2zZBN(3) 正方向**：论文形状缺口 ⟹ 无 `opaque` 命题。 -/
theorem kSumConvDiag_o_of_smoothLayer_o (h : smoothLayer_o) : kSumConvDiag_o := by
  have hS : Tendsto (fun N : ℕ => ‖kSumSmooth N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := h
  have hsum : Tendsto (fun N : ℕ =>
      (‖poleLayerSum N‖ / ((N : ℝ) / logN N) + ‖kSumSmooth N‖ / ((N : ℝ) / logN N))
        + ‖R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    simpa using (hpole.add hS).add R1_o_div_NL
  show Tendsto (fun N : ℕ => ‖kSumConvDiag N‖ / ((N : ℝ) / logN N)) atTop (nhds 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [hden_eventually] with N hN
    exact div_nonneg (norm_nonneg _) hN
  · filter_upwards [eventually_ge_atTop 2, hden_eventually] with N hN hden
    have hid : kSumConvDiag N = (poleLayerSum N + kSumSmooth N) + R1 N :=
      kSumConvDiag_eq_pole_add_smooth_add_R1 N hN
    have hnorm : ‖kSumConvDiag N‖ ≤ ‖poleLayerSum N‖ + ‖kSumSmooth N‖ + ‖R1 N‖ := by
      rw [hid]
      have h1 := norm_add_le (poleLayerSum N + kSumSmooth N) (R1 N)
      have h2 := norm_add_le (poleLayerSum N) (kSumSmooth N)
      linarith
    calc ‖kSumConvDiag N‖ / ((N : ℝ) / logN N)
        ≤ (‖poleLayerSum N‖ + ‖kSumSmooth N‖ + ‖R1 N‖) / ((N : ℝ) / logN N) :=
          div_le_div_of_nonneg_right hnorm hden
      _ = (‖poleLayerSum N‖ / ((N : ℝ) / logN N) + ‖kSumSmooth N‖ / ((N : ℝ) / logN N))
            + ‖R1 N‖ / ((N : ℝ) / logN N) := by rw [add_div, add_div]

/-- **§2zZBN(3) 反方向**：无 `opaque` 命题 ⟹ 论文形状缺口。 -/
theorem smoothLayer_o_of_kSumConvDiag_o (h : kSumConvDiag_o) : smoothLayer_o := by
  have hsum : Tendsto (fun N : ℕ =>
      (‖kSumConvDiag N‖ / ((N : ℝ) / logN N) + ‖poleLayerSum N‖ / ((N : ℝ) / logN N))
        + ‖R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    simpa using (h.add hpole).add R1_o_div_NL
  show Tendsto (fun N : ℕ => ‖kSumSmooth N‖ / ((N : ℝ) / logN N)) atTop (nhds 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [hden_eventually] with N hN
    exact div_nonneg (norm_nonneg _) hN
  · filter_upwards [eventually_ge_atTop 2, hden_eventually] with N hN hden
    have hid := kSumConvDiag_eq_pole_add_smooth_add_R1 N hN
    have hrew : kSumSmooth N = (kSumConvDiag N - poleLayerSum N) - R1 N := by
      linear_combination -hid
    have hnorm : ‖kSumSmooth N‖ ≤ ‖kSumConvDiag N‖ + ‖poleLayerSum N‖ + ‖R1 N‖ := by
      rw [hrew]
      have h1 := norm_sub_le (kSumConvDiag N - poleLayerSum N) (R1 N)
      have h2 := norm_sub_le (kSumConvDiag N) (poleLayerSum N)
      linarith
    calc ‖kSumSmooth N‖ / ((N : ℝ) / logN N)
        ≤ (‖kSumConvDiag N‖ + ‖poleLayerSum N‖ + ‖R1 N‖) / ((N : ℝ) / logN N) :=
          div_le_div_of_nonneg_right hnorm hden
      _ = (‖kSumConvDiag N‖ / ((N : ℝ) / logN N) + ‖poleLayerSum N‖ / ((N : ℝ) / logN N))
            + ‖R1 N‖ / ((N : ℝ) / logN N) := by rw [add_div, add_div]

/-- **§2zZBN(3)**：仓库的论文形状缺口 ⟺ 无 `opaque` 命题。 -/
theorem smoothLayer_o_iff_kSumConvDiag_o : smoothLayer_o ↔ kSumConvDiag_o :=
  ⟨kSumConvDiag_o_of_smoothLayer_o, smoothLayer_o_of_kSumConvDiag_o⟩

/-- **§2zZBN(4)**：论文 Prop 18.4b 的忠实形式 `prop184b_smoothLayer_paper`
（`PerronTypeIReduction.lean:10422`）⟹ 无 `opaque` 命题 `kSumConvDiag_o`。
即：论文那条含 `c₀, c₃, g₀` 的显示式，在本仓库里唯一需要的后果就是这条不含它们的有限和估计。 -/
theorem kSumConvDiag_o_of_prop184b_smoothLayer_paper (c : ℝ) (hc : 0 < c)
    (h : prop184b_smoothLayer_paper c) : kSumConvDiag_o :=
  Vmin_31_perron_iff_kSumConvDiag_o.mp
    (Goldbach.TypeIReduction.T31f.Vmin_31_perron_stmt_of_prop184b_smoothLayer_paper c hc h)

/-! ## §2zZBO —— 论文 Lemma 14.10 的骨架作用在**系数**上：`convDiag` 的 `(d,e)`-展开

§2zZBN 把公理陈述等价改写成无 `opaque` 的 `kSumConvDiag_o`，即
`Σ_{2−N≤j≤N} κ(N,j)·convDiag N (N+j) = o(N/log N)`。要真正证明它，必须先知道
`convDiag N M` 的**主项结构**。论文的 Lemma 14.10（`Chapter14c_Lambda3Prefix.lean:172`
的 `sum_Lambda3_eq`）给出前缀和的骨架 `Σ_{n≤X} Λ₃(n) = Σ_{d>U} Σ_{e>V} μ(d)Λ(e)⌊X/(de)⌋`；
本节把同一个骨架搬到系数 `convDiag N M = Σ_{m+n=M} Λ₃(m)ρ(n)` 上，得到

`convDiag N M = Σ_{d>U} μ(d) Σ_{e>V} Λ(e) · Σ_{n ∈ [max 1 (M−N), min N (M−1)], de ∣ M−n} ρ(n)`。

这条恒等式**不含任何 `opaque`**、不含围道、不含复分析，是纯有限和代数；
它把「`convDiag N N = o(N/L)`」（`convDiag_o`，仓库 §2ggg/§2ak 已证它加 `v31MajorArc_o`
就推出公理陈述）变成一个关于**算术级数中的素数加权和**的显式命题。

### 本节不做什么（诚实说明）

* `Vmin_31_perron_axiom` **没有**被消除；`convDiag_o` 与 `kSumConvDiag_o` 都没有被证明。
* 本节**没有**引入更弱的假设：`(d,e)`-展开与 `convDiag N M` 是**恒等式**，不是不等式。
  它的作用是把剩余义务的形状定死（`μ(d)Λ(e)` 加权的素数级数和），这是论文
  Lemma 14.10 → Prop 18.1 → Prop 18.4b 这条链上的第一步。
* 要从展开式推出 `convDiag_o`，还需要 `Σ_{d>U} μ(d)/d = −M₁(U)`（已证：`AxerM1U.lean`）
  与素数在算术级数中的分布（`siegel_walfisz` 是仓库里的独立公理）。-/

/-- **§2zZBO(0)**：`d ∣ x ∧ e ∣ x / d ↔ d * e ∣ x`（`d > 0`）。 -/
private lemma dvd_and_dvd_div_iff (d e x : ℕ) (hd : 0 < d) :
    d ∣ x ∧ e ∣ x / d ↔ d * e ∣ x := by
  constructor
  · rintro ⟨hd1, he1⟩
    obtain ⟨k, hk⟩ := hd1
    have hk' : x / d = k := by rw [hk, Nat.mul_div_right k hd]
    rw [hk'] at he1
    obtain ⟨j, hj⟩ := he1
    exact ⟨j, by rw [hk, hj]; ring⟩
  · intro h
    obtain ⟨k, hk⟩ := h
    have hdvd : d ∣ x := ⟨e * k, by rw [hk]; ring⟩
    have hdiv : x / d = e * k := by
      rw [hk, show d * e * k = d * (e * k) by ring, Nat.mul_div_right (e * k) hd]
    exact ⟨hdvd, by rw [hdiv]; exact ⟨k, rfl⟩⟩

/-- **§2zZBO(1) 辅助**：纤维上的指示和只剩一项。 -/
private lemma sum_Icc_ite_add_eq (N M n : ℕ) (f : ℕ → ℂ) :
    (∑ m ∈ Finset.Icc 1 N, (if m + n = M then f m else 0))
      = if M - n ∈ Finset.Icc 1 N then f (M - n) else 0 := by
  by_cases h : M - n ∈ Finset.Icc 1 N
  · rw [if_pos h]
    have h1 : 1 ≤ M - n := (Finset.mem_Icc.mp h).1
    have h2 : M - n ≤ N := (Finset.mem_Icc.mp h).2
    rw [Finset.sum_eq_single (M - n)]
    · rw [if_pos (by omega)]
    · intro m _ hne
      rw [if_neg (by omega)]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro m hm
    rw [if_neg]
    intro hmn
    apply h
    rw [Finset.mem_Icc]
    have := Finset.mem_Icc.mp hm
    omega

/-- **§2zZBO(1) 辅助**：把 `n`-指标集从 `Icc 1 N` 换成 `Icc (max 1 (M−N)) (min N (M−1))`。 -/
private lemma sum_Icc_ite_mem_eq (N M : ℕ) (g : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 N, (if M - n ∈ Finset.Icc 1 N then g n else 0))
      = ∑ n ∈ Finset.Icc (max 1 (M - N)) (min N (M - 1)), g n := by
  rw [← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

/-- **§2zZBO(1)**：`convDiag N M` 写成 `n`-纤维上的单和
`Σ_{n} Λ₃(M−n)·ρ(n)`，其中 `n` 跑遍 `Icc (max 1 (M−N)) (min N (M−1))`。 -/
theorem convDiag_eq_sum_fiber (N M : ℕ) :
    convDiag N M = ∑ n ∈ Finset.Icc (max 1 (M - N)) (min N (M - 1)),
      (vaughanLambda3 N (M - n) : ℂ) * rhoWeight N n := by
  unfold convDiag
  change (∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
      if p.1 + p.2 = M then D31Coeff N p else 0) = _
  rw [Finset.sum_product, Finset.sum_comm]
  have hinner : ∀ n ∈ Finset.Icc 1 N,
      (∑ m ∈ Finset.Icc 1 N, (if m + n = M then D31Coeff N (m, n) else 0))
        = if M - n ∈ Finset.Icc 1 N then (vaughanLambda3 N (M - n) : ℂ) * rhoWeight N n else 0 := by
    intro n _
    exact sum_Icc_ite_add_eq N M n (fun m => (vaughanLambda3 N m : ℂ) * rhoWeight N n)
  rw [Finset.sum_congr rfl hinner, sum_Icc_ite_mem_eq]

/-- **§2zZBO(2)**：`convDiag N M` 的 `(d,e)`-展开（论文 Lemma 14.10 的骨架作用在系数上）。 -/
theorem convDiag_eq_sum_de (N M : ℕ) :
    convDiag N M
      = ∑ d ∈ (Finset.range (M + 1)).filter (fun d : ℕ => vaughanU N < (d : ℝ)),
          (moebius d : ℂ) *
            ∑ e ∈ (Finset.range (M + 1)).filter (fun e : ℕ => vaughanV N < (e : ℝ)),
              (vonMangoldt e : ℂ) *
                ∑ n ∈ Finset.Icc (max 1 (M - N)) (min N (M - 1)),
                  (if d * e ∣ M - n then rhoWeight N n else 0) := by
  set S : Finset ℕ := Finset.Icc (max 1 (M - N)) (min N (M - 1))
  -- pointwise `(d,e)`-expansion of `Λ₃(M−n)·ρ(n)`
  have hexp : ∀ n ∈ S,
      (vaughanLambda3 N (M - n) : ℂ) * rhoWeight N n
        = ∑ d ∈ Finset.range (M + 1), ∑ e ∈ Finset.range (M + 1),
            (if d ∣ (M - n) ∧ vaughanU N < (d : ℝ) ∧ e ∣ (M - n) / d ∧ vaughanV N < (e : ℝ)
              then (moebius d : ℂ) * (vonMangoldt e : ℂ) * rhoWeight N n else 0) := by
    intro n hn
    have hn1 : 1 ≤ M - n := by have := Finset.mem_Icc.mp hn; omega
    rw [vaughanLambda3_eq_double_sum N M (M - n) hn1 (Nat.sub_le M n)]
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : d ∣ (M - n) ∧ vaughanU N < (d : ℝ) ∧ e ∣ (M - n) / d ∧ vaughanV N < (e : ℝ)
    · rw [if_pos h, if_pos h, Complex.ofReal_mul]
    · rw [if_neg h, if_neg h, Complex.ofReal_zero]; ring
  -- the `(d,e)`-fixed inner `n`-sum
  have hterm : ∀ d e : ℕ,
      (∑ n ∈ S, (if d ∣ (M - n) ∧ vaughanU N < (d : ℝ) ∧ e ∣ (M - n) / d ∧ vaughanV N < (e : ℝ)
          then (moebius d : ℂ) * (vonMangoldt e : ℂ) * rhoWeight N n else 0))
        = (if vaughanU N < (d : ℝ) ∧ vaughanV N < (e : ℝ) then
            (moebius d : ℂ) * (vonMangoldt e : ℂ) *
              ∑ n ∈ S, (if d * e ∣ M - n then rhoWeight N n else 0) else 0) := by
    intro d e
    by_cases hU : vaughanU N < (d : ℝ)
    · by_cases hV : vaughanV N < (e : ℝ)
      · have hdpos : 0 < d := by
          have h1 : (0 : ℝ) < (d : ℝ) := by linarith [vaughanU_nonneg N]
          exact_mod_cast h1
        rw [if_pos ⟨hU, hV⟩]
        have hkey : ∀ n : ℕ,
            (if d ∣ (M - n) ∧ vaughanU N < (d : ℝ) ∧ e ∣ (M - n) / d ∧ vaughanV N < (e : ℝ)
              then (moebius d : ℂ) * (vonMangoldt e : ℂ) * rhoWeight N n else 0)
              = (if d * e ∣ M - n then
                  (moebius d : ℂ) * (vonMangoldt e : ℂ) * rhoWeight N n else 0) := by
          intro n
          by_cases hde : d * e ∣ M - n
          · have h' := (dvd_and_dvd_div_iff d e (M - n) hdpos).mpr hde
            rw [if_pos ⟨h'.1, hU, h'.2, hV⟩, if_pos hde]
          · rw [if_neg (fun h => hde ((dvd_and_dvd_div_iff d e (M - n) hdpos).mp ⟨h.1, h.2.2.1⟩)),
              if_neg hde]
        have hfact : ∀ n : ℕ,
            (if d * e ∣ M - n then (moebius d : ℂ) * (vonMangoldt e : ℂ) * rhoWeight N n else 0)
              = (moebius d : ℂ) * (vonMangoldt e : ℂ) *
                  (if d * e ∣ M - n then rhoWeight N n else 0) := by
          intro n
          by_cases h : d * e ∣ M - n <;> simp [h]
        rw [Finset.sum_congr rfl (fun n _ => hkey n),
          Finset.sum_congr rfl (fun n _ => hfact n), ← Finset.mul_sum]
      · rw [if_neg (fun h => hV h.2)]
        apply Finset.sum_eq_zero
        intro n _
        rw [if_neg]
        tauto
    · rw [if_neg (fun h => hU h.1)]
      apply Finset.sum_eq_zero
      intro n _
      rw [if_neg]
      tauto
  rw [convDiag_eq_sum_fiber]
  change (∑ n ∈ S, (vaughanLambda3 N (M - n) : ℂ) * rhoWeight N n) = _
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  rw [Finset.sum_filter (s := Finset.range (M + 1))
    (p := fun d : ℕ => vaughanU N < (d : ℝ))]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hU : vaughanU N < (d : ℝ)
  · rw [if_pos hU, Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun e _ => hterm d e)]
    have hcond : ∀ e : ℕ,
        (if vaughanU N < (d : ℝ) ∧ vaughanV N < (e : ℝ) then
          (moebius d : ℂ) * (vonMangoldt e : ℂ) *
            ∑ n ∈ S, (if d * e ∣ M - n then rhoWeight N n else 0) else 0)
          = (if vaughanV N < (e : ℝ) then
              (moebius d : ℂ) * (vonMangoldt e : ℂ) *
                ∑ n ∈ S, (if d * e ∣ M - n then rhoWeight N n else 0) else 0) := by
      intro e
      by_cases hV : vaughanV N < (e : ℝ) <;> simp [hU, hV]
    rw [Finset.sum_congr rfl (fun e _ => hcond e)]
    rw [← Finset.sum_filter (s := Finset.range (M + 1))
      (p := fun e : ℕ => vaughanV N < (e : ℝ)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  · rw [if_neg hU, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro e _
    rw [hterm d e, if_neg (fun h => hU h.1)]

/-- **§2zZBO(3)**：`M = N` 的特化（对角纤维 `n ∈ Icc 1 (N−1)`）。 -/
theorem convDiag_N_eq_sum_de (N : ℕ) :
    convDiag N N
      = ∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => vaughanU N < (d : ℝ)),
          (moebius d : ℂ) *
            ∑ e ∈ (Finset.range (N + 1)).filter (fun e : ℕ => vaughanV N < (e : ℝ)),
              (vonMangoldt e : ℂ) *
                ∑ n ∈ Finset.Icc 1 (N - 1),
                  (if d * e ∣ N - n then rhoWeight N n else 0) := by
  rw [convDiag_eq_sum_de]
  have hS : max 1 (N - N) = 1 := by simp
  have hT : min N (N - 1) = N - 1 := Nat.min_eq_right (Nat.sub_le N 1)
  rw [hS, hT]

/-- **§2zZBO(4)**：把 §2zZBN 的剩余义务 `kSumConvDiag N` 用 `(d,e)`-展开式写出来。
于是 `kSumConvDiag_o`（= 公理陈述）变成：`μ(d)Λ(e)` 加权的、`κ` 加权的素数级数和是 `o(N/log N)`。 -/
theorem kSumConvDiag_eq_sum_de (N : ℕ) :
    kSumConvDiag N
      = ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
          (kappa N j : ℂ) *
            ∑ d ∈ (Finset.range (((N : ℤ) + j).toNat + 1)).filter
                (fun d : ℕ => vaughanU N < (d : ℝ)),
              (moebius d : ℂ) *
                ∑ e ∈ (Finset.range (((N : ℤ) + j).toNat + 1)).filter
                    (fun e : ℕ => vaughanV N < (e : ℝ)),
                  (vonMangoldt e : ℂ) *
                    ∑ n ∈ Finset.Icc (max 1 (((N : ℤ) + j).toNat - N))
                        (min N (((N : ℤ) + j).toNat - 1)),
                      (if d * e ∣ ((N : ℤ) + j).toNat - n then rhoWeight N n else 0) := by
  unfold kSumConvDiag
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [convDiag_eq_sum_de]

/-! ## §2zZBP —— 论文 (14.13) 的卷积形式作用在系数上：对角只剩一个 `μ`-加权和

§2zZBO 把 `convDiag N M` 展开成 `Σ_{d>U} μ(d) Σ_{e>V} Λ(e) Σ_{n, de∣M−n} ρ(n)`（二层 `d,e` 和）。
论文 Lemma 14.10 的**真正**入口是 (14.13) 的卷积形式
`Λ₃ = μ_{>U} * Λ_{>V}^{(Λ)} * 1`（仓库已有：`muGtU_mul_LambdaGtV_mul_zeta_apply`，
`Chapter14_Vaughan.lean:632`）。把它作用在系数上，`e`-层被吸收进
`(Λ_{>V}^{(Λ)} * 1)(m) = Σ_{e ∣ m, e > V} Λ(e)`，于是对角只剩**一个** `μ`-加权和：

`convDiag N N = Σ_{d>U} μ(d) · Σ_{m ≤ (N−1)/d} (Λ_{>V}^{(Λ)} * 1)(m) · ρ(N − d·m)`

这正是 Axer 型引理（`AxerM1U.lean` 的 `moebius_mul_sum_bound` / `M1U_exp_decay`）能直接作用的
形状：外层是 `μ(d)` 乘以「只依赖 `d` 的一个和」。内层可用 Mertens 第二定理
`Σ_{e≤Y} Λ(e)/e = log Y + O(1)` 与论文的 `Σ_{n≤X} Λ₃(n) = −M₁(U)·X·log X + O(X)`
（`Chapter14c_Lambda3Prefix.lean:353` 已有其精确骨架 `sum_Lambda3_eq_factorial`）。

本节**不做**什么（诚实说明）：
* `Vmin_31_perron_axiom` 没有被消除，原样保留；
* 本节全是**恒等式**，不是不等式，因此没有任何门槛下降：`convDiag` 的 `o(N/L)` 仍然未证；
* 与 §2zZBO 相比，这里只是把 `e`-层折叠进 Dirichlet 卷积因子，**没有**新增任何解析输入。
  它的价值仅在于：把「需要什么样的解析输入」精确定位到单个 `μ`-加权和的 Abel 化。 -/

/-- `muGtU` 的定义展开（作为 `ArithmeticFunction ℝ` 的取值），便于把 `d > U` 的条件搬到
Finset 的 `filter` 上。 -/
private lemma coe_muGtU (N d : ℕ) :
    (muGtU N) d
      = if vaughanU N < (d : ℝ) then (moebius d : ℝ) else 0 := rfl

/-- **§2zZBP(0) 重标引理**：`n ↦ (N − n)/d` 把 `{n ∈ Icc 1 (N−1) : d ∣ N − n}` 双射到
`Icc 1 ((N−1)/d)`，且逆变像是 `m ↦ N − d·m`。 -/
private lemma sum_Icc_dvd_sub_reindex (d N : ℕ) (hd : 0 < d) (F : ℕ → ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 (N - 1), (if d ∣ N - n then F ((N - n) / d) n else 0))
      = ∑ m ∈ Finset.Icc 1 ((N - 1) / d), F m (N - d * m) := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun n _ => (N - n) / d) ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hn2⟩, hdvd⟩ := hn
    have hN1 : 1 ≤ N - n := by omega
    have h_eq : (N - n) / d * d = N - n := Nat.div_mul_cancel hdvd
    have hpos : (N - n) / d ≠ 0 := by
      intro h0
      rw [h0, Nat.zero_mul] at h_eq
      omega
    rw [Finset.mem_Icc]
    exact ⟨Nat.pos_of_ne_zero hpos, Nat.div_le_div_right (by omega)⟩
  · intro a ha b hb hab
    rw [Finset.mem_filter, Finset.mem_Icc] at ha hb
    obtain ⟨⟨ha1, ha2⟩, haD⟩ := ha
    obtain ⟨⟨hb1, hb2⟩, hbD⟩ := hb
    have h : N - a = N - b := by
      rw [← Nat.mul_div_cancel' haD, ← Nat.mul_div_cancel' hbD, hab]
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    have hdm : m * d ≤ N - 1 := (Nat.le_div_iff_mul_le hd).mp hm.2
    have hdmm : d * m ≤ N - 1 := by rw [Nat.mul_comm]; exact hdm
    have hdmN : d * m ≤ N := Nat.le_trans hdmm (Nat.sub_le N 1)
    have h1dm : 0 < d * m := Nat.mul_pos hd hm.1
    refine ⟨N - d * m, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, ⟨m, Nat.sub_sub_self hdmN⟩⟩
    · rw [Nat.sub_sub_self hdmN]
      exact Nat.mul_div_right m hd
  · intro n hn
    rw [Finset.mem_filter] at hn
    have hle : n ≤ N := by
      have := Finset.mem_Icc.mp hn.1
      omega
    have hmul : d * ((N - n) / d) = N - n := Nat.mul_div_cancel' hn.2
    rw [hmul, Nat.sub_sub_self hle]

/-- **§2zZBP(1)** 论文 (14.13)：`Λ₃ = μ_{>U} * Λ_{>V}^{(Λ)} * 1` 作用在 `M − n` 上，除子和写成
`range (M+1)` 上的指示和（准备交换 `n` 与 `d`）。 -/
private lemma lambda3_eq_sum_range_muGtU (N M n : ℕ) (hn1 : 1 ≤ M - n) :
    vaughanLambda3 N (M - n)
      = ∑ d ∈ Finset.range (M + 1),
          (if d ∣ M - n
            then (muGtU N) d * ((vaughanLambdaGtV N * ArithmeticFunction.zeta) ((M - n) / d))
            else 0) := by
  have hnn : M - n ≠ 0 := by omega
  rw [← muGtU_mul_LambdaGtV_mul_zeta_apply N (M - n) hnn]
  rw [mul_assoc, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun d m =>
      (muGtU N) d * (vaughanLambdaGtV N * ArithmeticFunction.zeta) m)]
  rw [← Nat.filter_dvd_eq_divisors hnn, Finset.sum_filter]
  refine Finset.sum_subset ?_ ?_
  · intro d hd
    rw [Finset.mem_range] at hd ⊢
    omega
  · intro d hd hnot
    rw [Finset.mem_range] at hnot
    rw [if_neg]
    intro hdvd
    have : d ≤ M - n := Nat.le_of_dvd hn1 hdvd
    omega

private lemma lambda3Cast_eq_sum_range_muGtU (N M n : ℕ) (hn1 : 1 ≤ M - n) (c : ℂ) :
    (vaughanLambda3 N (M - n) : ℂ) * c
      = ∑ d ∈ Finset.range (M + 1),
          (if d ∣ M - n
            then ((muGtU N) d : ℂ)
              * ((vaughanLambdaGtV N * ArithmeticFunction.zeta) ((M - n) / d) : ℂ) * c
            else 0) := by
  classical
  rw [lambda3_eq_sum_range_muGtU N M n hn1, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases h : d ∣ M - n
  · rw [if_pos h, if_pos h, ← Complex.ofReal_mul]
  · rw [if_neg h, if_neg h, Complex.ofReal_zero, zero_mul]

/-- **§2zZBP(2)** 对角 `convDiag N N` 只剩一个 `μ`-加权和（论文 (14.13) 的系数版）：

`convDiag N N = Σ_{d>U} μ(d) · Σ_{m ≤ (N−1)/d} (Λ_{>V}^{(Λ)} * 1)(m) · ρ(N − d·m)`

其中 `Λ_{>V}^{(Λ)} = vaughanLambdaGtV N`，`1 = ArithmeticFunction.zeta`。 -/
theorem convDiag_N_eq_sum_mu_lambdaGtV (N : ℕ) :
    convDiag N N
      = ∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => vaughanU N < (d : ℝ)),
          (moebius d : ℂ) *
            ∑ m ∈ Finset.Icc 1 ((N - 1) / d),
              ((vaughanLambdaGtV N * ArithmeticFunction.zeta) m : ℂ)
                * rhoWeight N (N - d * m) := by
  classical
  have hS : max 1 (N - N) = 1 := by simp
  have hT : min N (N - 1) = N - 1 := Nat.min_eq_right (Nat.sub_le N 1)
  rw [convDiag_eq_sum_fiber, hS, hT]
  have hexp : ∀ n ∈ Finset.Icc 1 (N - 1),
      (vaughanLambda3 N (N - n) : ℂ) * rhoWeight N n
        = ∑ d ∈ Finset.range (N + 1),
            (if d ∣ N - n
              then ((muGtU N) d : ℂ)
                * ((vaughanLambdaGtV N * ArithmeticFunction.zeta) ((N - n) / d) : ℂ)
                * rhoWeight N n else 0) := by
    intro n hn
    have hn1 : 1 ≤ N - n := by
      have := Finset.mem_Icc.mp hn
      omega
    rw [lambda3Cast_eq_sum_range_muGtU N N n hn1 (rhoWeight N n)]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  rw [Finset.sum_filter (s := Finset.range (N + 1))
    (p := fun d : ℕ => vaughanU N < (d : ℝ))
    (f := fun d => (moebius d : ℂ)
      * ∑ m ∈ Finset.Icc 1 ((N - 1) / d),
          ((vaughanLambdaGtV N * ArithmeticFunction.zeta) m : ℂ) * rhoWeight N (N - d * m))]
  refine Finset.sum_congr rfl fun d hd => ?_
  by_cases hU : vaughanU N < (d : ℝ)
  · rw [if_pos hU]
    have hdpos : 0 < d := by
      have h1 : (0 : ℝ) < (d : ℝ) := by linarith [vaughanU_nonneg N]
      exact_mod_cast h1
    have hmu : ((muGtU N) d : ℂ) = (moebius d : ℂ) := by
      rw [coe_muGtU, if_pos hU]
    have hfactor : ∀ n ∈ Finset.Icc 1 (N - 1),
        (if d ∣ N - n
          then ((muGtU N) d : ℂ)
            * ((vaughanLambdaGtV N * ArithmeticFunction.zeta) ((N - n) / d) : ℂ)
            * rhoWeight N n else 0)
          = (moebius d : ℂ) * (if d ∣ N - n
            then ((vaughanLambdaGtV N * ArithmeticFunction.zeta) ((N - n) / d) : ℂ)
              * rhoWeight N n else 0) := by
      intro n _
      by_cases h : d ∣ N - n
      · rw [if_pos h, if_pos h, hmu]
        ring
      · rw [if_neg h, if_neg h]
        ring
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
    refine congr_arg (fun x => (moebius d : ℂ) * x) ?_
    rw [sum_Icc_dvd_sub_reindex d N hdpos (fun m k =>
      ((vaughanLambdaGtV N * ArithmeticFunction.zeta) m : ℂ) * rhoWeight N k)]
  · rw [if_neg hU]
    have hmu : (muGtU N) d = 0 := by
      rw [coe_muGtU, if_neg hU]
    refine Finset.sum_eq_zero ?_
    intro n _
    by_cases h : d ∣ N - n
    · rw [if_pos h, hmu]
      push_cast
      ring
    · rw [if_neg h]

/-! ## §2zBQ —— 论文 Remark 14.10a 的机制：`μ`-尾地板和的**显式不等式**

§2zZBP 把对角精确定位成单个 `μ`-加权和 `Σ_{d>U} μ(d)·G_N(d)`，并指出剩下的障碍之一是
「`G_N(d)` 不单调，Abel 求和不能直接用」。论文对 `μ`-尾的处理其实有两条独立的路：
* **Abel/部分求和**（需要单调或有界变差）——`AxerM1U.lean` 的 `axer_tail_abel_Ioc`；
* **Remark 14.10a 的零均值机制**：`μ` 的地板和恰好等于 `1`（Möbius 反演），
  于是「尾」可以被**头**（即 `M₁(U)`）加上一个**只由 `U` 控制**的余项表出。

本节走第二条路，因为它**不需要**任何单调性。论文的关键输入是
`Σ_{d≤Y} μ(d)⌊Y/d⌋ = 1`（仓库：`axer_sum_moebius_floor_eq_one`，`AxerM1U.lean:91`），
配合 `⌊Y/d⌋ = Y/d − {Y/d}` 与 `Y·M₁(U) = Σ_{d≤U} μ(d)·Y/d`，得到

`Σ_{U<d≤Y} μ(d)⌊Y/d⌋ = 1 − Y·M₁(U) + Σ_{d≤U} μ(d)·{Y/d}`， hence
`|Σ_{U<d≤Y} μ(d)⌊Y/d⌋| ≤ 1 + Y·|M₁(U)| + U`。

余项只由 `U` 控制（不是 `Y`），这正是 Remark 14.10a 说「`μ` 零均值 ⟺ PNT」的原因：
把 `U = ⌈vaughanU N⌉ = ⌈√P⌉ = ⌈e^{L^{1/4}/2}⌉`、`Y = N = e^L` 代入后，
右端被 `1 + N·|M₁(U)| + U` 控制，而 `M1U_exp_decay`（`AxerM1U.lean:1110`，
唯一解析输入是 `pnt_effective`）给出 `|M₁(U)| ≪ e^{−c√log U} = e^{−c'L^{1/8}}`。

本节**不做**什么（诚实说明）：
* `Vmin_31_perron_axiom` **没有被消除**，原样保留；`convDiag_o`、`v31MajorArc_o`、
  `contourShift_o` 三个缺口 Prop 也原样保留；
* 本节给出的是 `μ`-尾地板和自身的界，**不是** `convDiag N N` 的界：
  §2zZBP 的 `G_N(d)` 与 `⌊N/d⌋` 之间的关系（`ρ(N−dm)` 换成 `1`）仍未建立；
* 将 `1 + N|M₁(U)| + U` 推到 `o(N/L)` 的**纯实分析速率比较**
  （`L·e^{−cL^{1/8}} → 0` 与 `L·⌈√P⌉/N → 0`）本节**没有**做，留作 §2zBR。 -/

/-- `μ`-尾地板和 `Σ_{U<d≤Y} μ(d)⌊Y/d⌋`，取 `U = ⌈vaughanU N⌉`、`Y = N`
（论文 Remark 14.10a 的零均值机制的作用对象）。 -/
noncomputable def muFloorTail (N : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc (Nat.ceil (vaughanU N) + 1) N,
    (moebius d : ℝ) * ((N / d : ℕ) : ℝ)

/-- `Y · M₁(U) = Σ_{d≤U} μ(d)·(Y/d)`：把 `M₁` 的定义乘上 `Y` 后逐项通分。 -/
private lemma mu_floor_head_mul (U Y : ℕ) :
    (Y : ℝ) * M1U (U : ℝ)
      = ∑ d ∈ Finset.Icc 1 U, (moebius d : ℝ) * ((Y : ℝ) / (d : ℝ)) := by
  rw [axer_M1U_natCast]
  have hunfold : axerInvSum U
      = ∑ d ∈ Finset.Icc 1 U, (moebius d : ℝ) / (d : ℝ) := by
    unfold axerInvSum
    rw [axer_filter_pos_eq_Icc]
  rw [hunfold, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hd0 : (d : ℝ) ≠ 0 := by
    have := Finset.mem_Icc.mp hd
    exact_mod_cast (by omega)
  field_simp [hd0]

/-- `⌊Y/d⌋ − Y/d = −{Y/d}`（`axerFrac_eq` 的移项形式）。 -/
private lemma floor_sub_div_eq_neg_frac (Y d : ℕ) :
    ((Y / d : ℕ) : ℝ) - (Y : ℝ) / (d : ℝ) = - axerFrac Y d := by
  linarith [axerFrac_eq Y d]

/-- **§2zBQ(1)** 尾地板和的精确形式（论文 Remark 14.10a）：
`Σ_{U<d≤Y} μ(d)⌊Y/d⌋ = 1 − Y·M₁(U) + Σ_{d≤U} μ(d)·{Y/d}`。 -/
theorem mu_floor_tail_eq (U Y : ℕ) (hU : 1 ≤ U) (hUY : U ≤ Y) :
    ∑ d ∈ Finset.Icc (U + 1) Y, (moebius d : ℝ) * ((Y / d : ℕ) : ℝ)
      = 1 - (Y : ℝ) * M1U (U : ℝ)
          + ∑ d ∈ Finset.Icc 1 U, (moebius d : ℝ) * axerFrac Y d := by
  classical
  have hY : 1 ≤ Y := le_trans hU hUY
  have htot : ∑ d ∈ Finset.Icc 1 Y, (moebius d : ℝ) * ((Y / d : ℕ) : ℝ) = 1 := by
    rw [← axer_filter_pos_eq_Icc, ← axer_sum_moebius_floor_eq_one Y hY]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    rw [Nat.floor_div_eq_div (K := ℝ)]
  have hsplit : Finset.Icc 1 Y = Finset.Icc 1 U ∪ Finset.Icc (U + 1) Y :=
    axer_Icc_split 1 U Y hU hUY
  have hdisj : Disjoint (Finset.Icc 1 U) (Finset.Icc (U + 1) Y) := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    rw [Finset.mem_Icc] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj] at htot
  have hhead : ∑ d ∈ Finset.Icc 1 U, (moebius d : ℝ) * ((Y / d : ℕ) : ℝ)
      = (Y : ℝ) * M1U (U : ℝ)
          - ∑ d ∈ Finset.Icc 1 U, (moebius d : ℝ) * axerFrac Y d := by
    have hsum : ∑ d ∈ Finset.Icc 1 U, (moebius d : ℝ) * ((Y / d : ℕ) : ℝ)
        = ∑ d ∈ Finset.Icc 1 U, ((moebius d : ℝ) * ((Y : ℝ) / (d : ℝ))
            - (moebius d : ℝ) * axerFrac Y d) := by
      refine Finset.sum_congr rfl (fun d _ => ?_)
      have h2 : ((Y / d : ℕ) : ℝ) = (Y : ℝ) / (d : ℝ) - axerFrac Y d := by
        linarith [floor_sub_div_eq_neg_frac Y d]
      rw [h2, mul_sub]
    rw [hsum, Finset.sum_sub_distrib, mu_floor_head_mul U Y]
  linarith

/-- **§2zBQ(2)** 尾地板和的显式上界（**不等式**）：
`|Σ_{U<d≤Y} μ(d)⌊Y/d⌋| ≤ 1 + Y·|M₁(U)| + U`。
余项 `U` 与 `Y` 无关，这是 Remark 14.10a 能给出非平凡渐近的原因。 -/
theorem mu_floor_tail_bound (U Y : ℕ) (hU : 1 ≤ U) (hUY : U ≤ Y) :
    |∑ d ∈ Finset.Icc (U + 1) Y, (moebius d : ℝ) * ((Y / d : ℕ) : ℝ)|
      ≤ 1 + (Y : ℝ) * |M1U (U : ℝ)| + (U : ℝ) := by
  classical
  have hterm : ∀ d ∈ Finset.Icc 1 U, |(moebius d : ℝ) * axerFrac Y d| ≤ (1 : ℝ) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hm : |(moebius d : ℝ)| ≤ 1 := by
      show |(ArithmeticFunction.moebius d : ℝ)| ≤ 1
      exact mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    have hf : |axerFrac Y d| ≤ 1 := axer_abs_frac_le_one Y d (by omega)
    calc |(moebius d : ℝ) * axerFrac Y d|
        = |(moebius d : ℝ)| * |axerFrac Y d| := abs_mul _ _
      _ ≤ 1 * 1 := mul_le_mul hm hf (abs_nonneg (axerFrac Y d)) zero_le_one
      _ ≤ 1 := by norm_num
  have hfrac : |∑ d ∈ Finset.Icc 1 U, (moebius d : ℝ) * axerFrac Y d| ≤ (U : ℝ) := by
    calc |∑ d ∈ Finset.Icc 1 U, (moebius d : ℝ) * axerFrac Y d|
        ≤ ∑ d ∈ Finset.Icc 1 U, |(moebius d : ℝ) * axerFrac Y d| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) := Finset.sum_le_sum hterm
      _ = (U : ℝ) := by
          rw [← axer_filter_pos_eq_Icc, Finset.sum_const, card_range_filter_pos,
            nsmul_eq_mul, mul_one]
  have h1 : |(1 : ℝ) - (Y : ℝ) * M1U (U : ℝ)|
      ≤ 1 + (Y : ℝ) * |M1U (U : ℝ)| := by
    have hy : 0 ≤ (Y : ℝ) := by exact_mod_cast Nat.zero_le Y
    calc |(1 : ℝ) - (Y : ℝ) * M1U (U : ℝ)|
        ≤ |(1 : ℝ)| + |(Y : ℝ) * M1U (U : ℝ)| := by
            simpa using abs_sub_le (1 : ℝ) (0 : ℝ) ((Y : ℝ) * M1U (U : ℝ))
      _ = 1 + (Y : ℝ) * |M1U (U : ℝ)| := by
            rw [abs_one, abs_mul, abs_of_nonneg hy]
  rw [mu_floor_tail_eq U Y hU hUY]
  calc |(1 : ℝ) - (Y : ℝ) * M1U (U : ℝ)
        + ∑ d ∈ Finset.Icc 1 U, (moebius d : ℝ) * axerFrac Y d|
      ≤ |(1 : ℝ) - (Y : ℝ) * M1U (U : ℝ)|
          + |∑ d ∈ Finset.Icc 1 U, (moebius d : ℝ) * axerFrac Y d| := abs_add_le _ _
    _ ≤ (1 + (Y : ℝ) * |M1U (U : ℝ)|) + (U : ℝ) := add_le_add h1 hfrac

/-- **§2zBQ(3)** 实例化：`U = ⌈vaughanU N⌉ = ⌈√P⌉`、`Y = N`。
条件 `⌈√P⌉ ≤ N` 在 `N → ∞` 上最终成立（`√P = e^{L^{1/4}/2} ≤ e^L = N`）。 -/
theorem muFloorTail_bound (N : ℕ) (hNU : Nat.ceil (vaughanU N) ≤ N) :
    |muFloorTail N|
      ≤ 1 + (N : ℝ) * |M1U (Nat.ceil (vaughanU N) : ℝ)|
          + (Nat.ceil (vaughanU N) : ℝ) := by
  have hU : 1 ≤ Nat.ceil (vaughanU N) := by
    have h := Nat.ceil_pos.mpr (vaughanU_pos N)
    omega
  show |∑ d ∈ Finset.Icc (Nat.ceil (vaughanU N) + 1) N,
      (moebius d : ℝ) * ((N / d : ℕ) : ℝ)| ≤ _
  exact mu_floor_tail_bound (Nat.ceil (vaughanU N)) N hU hNU

/-! §2zBR — 把 §2zBQ 的显式不等式升级为**渐近**（论文 Corollary 14.11 的速率机制）

`§2zBQ` 得到（对 `U ≤ Y`）
```
|∑_{U<d≤Y} μ(d)⌊Y/d⌋| ≤ 1 + Y·|M₁(U)| + U .
```
本节取 `U = ⌈vaughanU N⌉ = ⌈√P⌉`、`Y = N` 并把右端除以 `N/logN N`，证明三个因子都趋于 `0`：

* `logN N / N → 0`（`L·e^{−L} → 0` 的初等形式）；
* `logN N · |M₁(⌈√P⌉)| → 0`：论文 Cor 14.11 的 `M₁(U) ≪ e^{−c√log U}`
  在 `U = √P = e^{L^{1/4}/2}` 处给出 `e^{−(c/√2)L^{1/8}}`，而
  `x·e^{−a x^{1/8}} → 0`（`t = x^{1/8}` 时代入 `t^8 e^{−a t} → 0`）；
* `logN N · ⌈√P⌉ / N → 0`：`⌈√P⌉ ≤ 2e^{L/2}` 而 `N = e^L`。

于是 `muFloorTail N = o(N/logN N)` —— 这正是缺口 `convDiag_o` 所要求的**量级**，
但对象是 `muFloorTail`（纯 μ-尾地板和），**不是** `convDiag N N`：
从 `muFloorTail` 到 `convDiag` 还差 `Λ`-权重桥（论文 (14.12) 的 Mertens 第二定理部分），
仓库里没有该定理，`Vmin_31_perron_axiom` 依旧原样保留。
唯一新增的解析输入是**既有独立公理** `pnt_effective`（经 `M1U_exp_decay`）；
本节不引入任何新公理，也不删除/弱化任何公理。 -/

/-- `Real.exp (logN N) = (N : ℝ)`（`0 < N`）。 -/
private lemma zbr_exp_logN (N : ℕ) (hN : 0 < N) : Real.exp (logN N) = (N : ℝ) := by
  rw [show logN N = Real.log (N : ℝ) from rfl, Real.exp_log]
  exact_mod_cast hN

/-- `arcCutoff N = exp((logN N)^{1/4})`（把 `Real.log ↑N` 收拢成 `logN`）。 -/
private lemma zbr_arcCutoff_logN (N : ℕ) :
    arcCutoff N = Real.exp ((logN N) ^ (1 / 4 : ℝ)) := by
  rw [arcCutoff, show (logN N) ^ (1 / 4 : ℝ) = (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) from rfl]

/-- `vaughanU N = exp((logN N)^{1/4} / 2)`（`√(e^a) = e^{a/2}`）。 -/
private lemma zbr_vaughanU_exp (N : ℕ) :
    vaughanU N = Real.exp ((logN N) ^ (1 / 4 : ℝ) / 2) := by
  show Real.sqrt (arcCutoff N) = _
  rw [zbr_arcCutoff_logN, ← Real.exp_half]

/-- `logN N → ∞`。 -/
private lemma zbr_tendsto_logN_atTop : Tendsto (fun N : ℕ => logN N) atTop atTop := by
  convert Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop using 1
  funext N
  rfl

/-- `3 ≤ N → (1 : ℝ) ≤ logN N`（仓库惯用法，见 `Chapter19c_V31Difference.lean:402`）。 -/
private lemma zbr_one_le_logN_of (N : ℕ) (hN : 3 ≤ N) : (1 : ℝ) ≤ logN N := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hN3
  rw [show logN N = Real.log (N : ℝ) from rfl]
  linarith [Real.log_three_gt_d9]

/-- `(logN N)^{1/4} ≤ logN N`（`3 ≤ N`，即指数 `1/4 ≤ 1` 在底 `≥ 1` 时可用）。 -/
private lemma zbr_rpow_le_self (N : ℕ) (hN : 3 ≤ N) :
    (logN N) ^ (1 / 4 : ℝ) ≤ logN N := by
  have h1 : (1 : ℝ) ≤ logN N := zbr_one_le_logN_of N hN
  convert Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 / 4 : ℝ) ≤ 1) using 1
  rw [Real.rpow_one]

/-- 解析核心：`x · exp(−c·x^{1/8}) → 0`（`c > 0`）。
代 `t = x^{1/8}`，用 `tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero`（任意实指数的
`x^s e^{−b x} → 0`）与 `(x^{1/8})^8 = x`（`x ≥ 0`）。 -/
private lemma zbr_tendsto_mul_exp_neg_rpow8 (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => x * Real.exp (-c * x ^ (1 / 8 : ℝ))) atTop (𝓝 0) := by
  have h8 : Tendsto (fun t : ℝ => t ^ (8 : ℝ) * Real.exp (-c * t)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (8 : ℝ) c hc
  have hg : Tendsto (fun x : ℝ => x ^ (1 / 8 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 8)
  have hcomp : Tendsto (fun x : ℝ => (x ^ (1 / 8 : ℝ)) ^ (8 : ℝ)
      * Real.exp (-c * x ^ (1 / 8 : ℝ))) atTop (𝓝 0) := h8.comp hg
  have hEq : (fun x : ℝ => (x ^ (1 / 8 : ℝ)) ^ (8 : ℝ) * Real.exp (-c * x ^ (1 / 8 : ℝ)))
      =ᶠ[atTop] (fun x : ℝ => x * Real.exp (-c * x ^ (1 / 8 : ℝ))) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_mul hx, show (1 / 8 : ℝ) * (8 : ℝ) = (1 : ℝ) by norm_num, Real.rpow_one]
  exact hcomp.congr' hEq

/-- `√(log ⌈vaughanU N⌉ₙ) ≥ (logN N)^{1/8} / √2`（`1 ≤ N`）：
`log ⌈√P⌉ ≥ log √P = L^{1/4}/2`，开方后 `√(L^{1/4}/2) = L^{1/8}/√2`。 -/
private lemma zbr_sqrt_log_ceil_vaughanU_ge (N : ℕ) (hN : 1 ≤ N) :
    (logN N) ^ (1 / 8 : ℝ) / Real.sqrt 2
      ≤ Real.sqrt (Real.log (Nat.ceil (vaughanU N) : ℝ)) := by
  have hL0 : 0 ≤ logN N := by
    rw [show logN N = Real.log (N : ℝ) from rfl]
    exact Real.log_nonneg (by exact_mod_cast hN)
  have hceil : (vaughanU N : ℝ) ≤ Nat.ceil (vaughanU N) := Nat.le_ceil _
  have hlog_mono : Real.log (vaughanU N) ≤ Real.log (Nat.ceil (vaughanU N) : ℝ) :=
    Real.log_le_log (vaughanU_pos N) hceil
  have hlog_vu : Real.log (vaughanU N) = (logN N) ^ (1 / 4 : ℝ) / 2 := by
    rw [zbr_vaughanU_exp, Real.log_exp]
  have hsqrt : Real.sqrt ((logN N) ^ (1 / 4 : ℝ) / 2)
      = (logN N) ^ (1 / 8 : ℝ) / Real.sqrt 2 := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul hL0]
    rw [show (1 / 4 : ℝ) * (1 / 2 : ℝ) = (1 / 8 : ℝ) by norm_num]
  rw [← hsqrt, ← hlog_vu]
  exact Real.sqrt_le_sqrt hlog_mono

private lemma zbr_tendsto_vaughanU_atTop :
    Tendsto (fun N : ℕ => vaughanU N) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp arcCutoff_tendsto_atTop

private lemma zbr_tendsto_ceil_vaughanU_atTop :
    Tendsto (fun N : ℕ => (Nat.ceil (vaughanU N) : ℝ)) atTop atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun B => ?_
  obtain ⟨A, hA⟩ := Filter.tendsto_atTop_atTop.mp zbr_tendsto_vaughanU_atTop (max B 0)
  exact ⟨A, fun N hN => le_trans (le_max_left _ _)
    (le_trans (hA N (by exact_mod_cast hN)) (Nat.le_ceil _))⟩

/-- **§2zBR(0)** `∀ᶠ N, ⌈vaughanU N⌉ₙ ≤ N`：`√P = e^{L^{1/4}/2} ≤ e^{L/2} ≤ e^L = N`。
这是 §2zBQ(3) 的条件 `⌈√P⌉ ≤ N` 的「最终成立」版本。 -/
theorem eventually_ceil_vaughanU_le_N : ∀ᶠ N : ℕ in atTop, Nat.ceil (vaughanU N) ≤ N := by
  filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with N hN
  have hq : (logN N) ^ (1 / 4 : ℝ) ≤ logN N := zbr_rpow_le_self N hN
  refine Nat.ceil_le.mpr ?_
  have hA0 : (0 : ℝ) ≤ (logN N) ^ (1 / 4 : ℝ) :=
    Real.rpow_nonneg (by linarith [zbr_one_le_logN_of N hN]) _
  have hexp : Real.exp ((logN N) ^ (1 / 4 : ℝ) / 2) ≤ Real.exp (logN N) :=
    Real.exp_le_exp.mpr (by linarith)
  have hN0 : (0 : ℕ) < N := by omega
  rw [zbr_vaughanU_exp, ← zbr_exp_logN N hN0]
  exact hexp

/-- **§2zBR(1)** 论文 Corollary 14.11 的仓库形式：`logN N · |M₁(⌈√P⌉)| → 0`。
解析输入只有 `M1U_exp_decay`（其自身依赖既有公理 `pnt_effective`）。 -/
theorem tendsto_logN_mul_M1U :
    Tendsto (fun N : ℕ => logN N * |M1U (Nat.ceil (vaughanU N) : ℝ)|)
      atTop (𝓝 0) := by
  obtain ⟨c, C, x₀, hc, hC, hx₀, hb⟩ := M1U_exp_decay
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
  have hc2 : 0 < c / Real.sqrt 2 := div_pos hc hs2
  have hmain : Tendsto (fun N : ℕ =>
      C * (logN N * Real.exp (-(c / Real.sqrt 2) * (logN N) ^ (1 / 8 : ℝ))))
      atTop (𝓝 0) := by
    have hrp8 := zbr_tendsto_mul_exp_neg_rpow8 (c / Real.sqrt 2) hc2
    have hzbr2 := hrp8.comp zbr_tendsto_logN_atTop
    simpa [mul_zero] using hzbr2.const_mul C
  have hrew : ∀ (L : ℝ), -c * (L ^ (1 / 8 : ℝ) / Real.sqrt 2)
      = -(c / Real.sqrt 2) * L ^ (1 / 8 : ℝ) := by
    intro L
    field_simp [ne_of_gt hs2]
  have hexp_le : ∀ᶠ N : ℕ in atTop,
      Real.exp (-c * Real.sqrt (Real.log (Nat.ceil (vaughanU N) : ℝ)))
        ≤ Real.exp (-(c / Real.sqrt 2) * (logN N) ^ (1 / 8 : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
    have hmul : -c * Real.sqrt (Real.log (Nat.ceil (vaughanU N) : ℝ))
        ≤ -(c / Real.sqrt 2) * (logN N) ^ (1 / 8 : ℝ) := by
      have h := mul_le_mul_of_nonpos_left (zbr_sqrt_log_ceil_vaughanU_ge N hN)
        (le_of_lt (neg_lt_zero.mpr hc))
      rwa [hrew] at h
    exact Real.exp_le_exp.mpr hmul
  have hbound : ∀ᶠ N : ℕ in atTop,
      logN N * |M1U (Nat.ceil (vaughanU N) : ℝ)|
        ≤ C * (logN N * Real.exp (-(c / Real.sqrt 2) * (logN N) ^ (1 / 8 : ℝ))) := by
    filter_upwards [hexp_le, zbr_tendsto_ceil_vaughanU_atTop.eventually
      (Filter.eventually_ge_atTop x₀), Filter.eventually_ge_atTop (1 : ℕ)] with N hle hxN hN1
    have hM := hb _ hxN
    have hL0 : 0 ≤ logN N := by
      rw [show logN N = Real.log (N : ℝ) from rfl]
      exact Real.log_nonneg (by exact_mod_cast hN1)
    calc logN N * |M1U (Nat.ceil (vaughanU N) : ℝ)|
        ≤ logN N * (C * Real.exp (-c * Real.sqrt (Real.log (Nat.ceil (vaughanU N) : ℝ)))) :=
          mul_le_mul_of_nonneg_left hM hL0
      _ ≤ logN N * (C * Real.exp (-(c / Real.sqrt 2) * (logN N) ^ (1 / 8 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hC.le) hL0
      _ = C * (logN N * Real.exp (-(c / Real.sqrt 2) * (logN N) ^ (1 / 8 : ℝ))) := by ring
  refine squeeze_zero' ?_ hbound hmain
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
  refine mul_nonneg (by
    rw [show logN N = Real.log (N : ℝ) from rfl]
    exact Real.log_nonneg (by exact_mod_cast hN)) (abs_nonneg _)

/-- **§2zBR(2)** `logN N · ⌈vaughanU N⌉ₙ / N → 0`：`⌈√P⌉ ≤ 2e^{L/2}` 而 `N = e^L`，
于是被 `2L·e^{−L/2} → 0` 夹住。无任何公理依赖。 -/
theorem tendsto_logN_mul_ceil_div_N :
    Tendsto (fun N : ℕ => logN N * (Nat.ceil (vaughanU N) : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hhalf : Tendsto (fun x : ℝ => x * Real.exp (-(1 / 2 : ℝ) * x)) atTop (𝓝 0) := by
    refine tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) (1 / 2 : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 2) |>.congr' ?_
    filter_upwards with x
    rw [Real.rpow_one]
  have hseq : Tendsto (fun N : ℕ =>
      (2 : ℝ) * (logN N * Real.exp (-(1 / 2 : ℝ) * logN N))) atTop (𝓝 0) := by
    simpa [mul_zero] using (hhalf.comp zbr_tendsto_logN_atTop).const_mul (2 : ℝ)
  have hbound : ∀ᶠ N : ℕ in atTop,
      logN N * (Nat.ceil (vaughanU N) : ℝ) / (N : ℝ)
        ≤ (2 : ℝ) * (logN N * Real.exp (-(1 / 2 : ℝ) * logN N)) := by
    filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with N hN
    have hL1 : (1 : ℝ) ≤ logN N := zbr_one_le_logN_of N hN
    have hN0 : (0 : ℕ) < N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
    have hq : (logN N) ^ (1 / 4 : ℝ) ≤ logN N := zbr_rpow_le_self N hN
    have hceil : (Nat.ceil (vaughanU N) : ℝ) < vaughanU N + 1 :=
      Nat.ceil_lt_add_one (vaughanU_pos N).le
    have hge1 : (1 : ℝ) ≤ vaughanU N := by
      rw [zbr_vaughanU_exp]
      exact Real.one_le_exp (by positivity)
    have hUexp : vaughanU N ≤ Real.exp (logN N / 2) := by
      rw [zbr_vaughanU_exp]
      exact Real.exp_le_exp.mpr (by linarith)
    have hle : (Nat.ceil (vaughanU N) : ℝ) ≤ (2 : ℝ) * Real.exp (logN N / 2) := by
      linarith
    have hL0 : (0 : ℝ) ≤ logN N := by linarith
    calc logN N * (Nat.ceil (vaughanU N) : ℝ) / (N : ℝ)
        ≤ logN N * ((2 : ℝ) * Real.exp (logN N / 2)) / Real.exp (logN N) := by
          gcongr
          rw [← zbr_exp_logN N hN0]
      _ = (2 : ℝ) * (logN N * (Real.exp (logN N / 2) / Real.exp (logN N))) := by ring
      _ = (2 : ℝ) * (logN N * Real.exp (-(1 / 2 : ℝ) * logN N)) := by
          congr 1
          rw [← Real.exp_sub]
          ring_nf
  refine squeeze_zero' ?_ hbound hseq
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
  refine div_nonneg (mul_nonneg (by
    rw [show logN N = Real.log (N : ℝ) from rfl]
    exact Real.log_nonneg (by exact_mod_cast hN)) (Nat.cast_nonneg _)) (le_of_lt (by positivity))

/-- **§2zBR(3)** 主结果：`muFloorTail N = o(N / logN N)`，即论文 (14.13) 右侧
μ-尾那一块的**同量级**结论。依赖：`§2zBQ` 的显式不等式 + §2zBR(1)(2)；
公理面 = `pnt_effective`（经 `M1U_exp_decay`）+ 三个基础公理。 -/
theorem muFloorTail_o_div_NL :
    Tendsto (fun N : ℕ => muFloorTail N / ((N : ℝ) / logN N)) atTop (𝓝 0) := by
  have hlogN_div : Tendsto (fun N : ℕ => logN N / (N : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
      refine tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) (1 : ℝ)
        zero_lt_one |>.congr' ?_
      filter_upwards with x
      rw [Real.rpow_one]
      simp only [neg_mul, one_mul]
    have h2 := h1.comp Real.tendsto_log_atTop
    have hEq : (fun x : ℝ => Real.log x * Real.exp (-Real.log x))
        =ᶠ[atTop] (fun x : ℝ => Real.log x / x) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.exp_neg, Real.exp_log hx]
      field_simp [ne_of_gt hx]
    exact (h2.congr' hEq).comp tendsto_natCast_atTop_atTop
  have hsum : Tendsto (fun N : ℕ =>
      logN N / (N : ℝ) + logN N * |M1U (Nat.ceil (vaughanU N) : ℝ)|
        + logN N * (Nat.ceil (vaughanU N) : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    simpa using (hlogN_div.add tendsto_logN_mul_M1U).add tendsto_logN_mul_ceil_div_N
  have habs : Tendsto (fun N : ℕ => |muFloorTail N / ((N : ℝ) / logN N)|) atTop (𝓝 0) := by
    have hbound : ∀ᶠ N : ℕ in atTop,
        |muFloorTail N / ((N : ℝ) / logN N)|
          ≤ logN N / (N : ℝ) + logN N * |M1U (Nat.ceil (vaughanU N) : ℝ)|
            + logN N * (Nat.ceil (vaughanU N) : ℝ) / (N : ℝ) := by
      filter_upwards [eventually_ceil_vaughanU_le_N,
        Filter.eventually_ge_atTop (3 : ℕ)] with N hNU hN
      have hL1 : (1 : ℝ) ≤ logN N := zbr_one_le_logN_of N hN
      have hN0 : (0 : ℕ) < N := by omega
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
      have hLpos : (0 : ℝ) < logN N := by linarith
      have hb := muFloorTail_bound N hNU
      have hmon : (0 : ℝ) ≤ logN N / (N : ℝ) :=
        div_nonneg (by linarith) (le_of_lt hNpos)
      calc |muFloorTail N / ((N : ℝ) / logN N)|
          = |muFloorTail N * (logN N / (N : ℝ))| := by
              field_simp [div_ne_zero (ne_of_gt hNpos) (ne_of_gt hLpos)]
        _ = |muFloorTail N| * (logN N / (N : ℝ)) := by
            rw [abs_mul, abs_of_nonneg hmon]
        _ ≤ (1 + (N : ℝ) * |M1U (Nat.ceil (vaughanU N) : ℝ)|
            + (Nat.ceil (vaughanU N) : ℝ)) * (logN N / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hb hmon
        _ = logN N / (N : ℝ) + logN N * |M1U (Nat.ceil (vaughanU N) : ℝ)|
            + logN N * (Nat.ceil (vaughanU N) : ℝ) / (N : ℝ) := by
            field_simp [hNpos.ne']
    refine squeeze_zero' ?_ hbound hsum
    filter_upwards with N
    exact abs_nonneg _
  refine (tendsto_zero_iff_abs_tendsto_zero
    (fun N : ℕ => muFloorTail N / ((N : ℝ) / logN N))).mpr ?_
  convert habs using 1
  funext N
  rfl

/-! ## §2zBT(B) — `G_N` fibre and the `muFloorTail → convDiag` bridge skeleton

Paper path after Remark 14.10a / Cor 14.11: write
`convDiag N N = Σ_{d>U} μ(d)·G_N(d)` with
`G_N(d) = Σ_{m≤(N−1)/d} (Λ_{>V}*1)(m)·ρ(N−d·m)`,
then compare `G_N(d)` to a multiple of `⌊N/d⌋` and feed `muFloorTail_o_div_NL`.

This block only installs the fibre definition and the exact rewriting already present as
`convDiag_N_eq_sum_mu_lambdaGtV`. The approximation `G_N(d) ≈ c·⌊N/d⌋` (needs Lemma 14.10 /
`AVsum` / mean of `Λ_{>V}*1`) is **not** proved here; without it the axiom stays.
-/

/-- The Type II fibre `G_N(d)` from §2zZBP:
`Σ_{m ≤ (N−1)/d} (Λ_{>V}^{(Λ)} * 1)(m) · ρ(N − d·m)`. -/
noncomputable def gNFiber (N d : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 ((N - 1) / d),
    ((vaughanLambdaGtV N * ArithmeticFunction.zeta) m : ℂ) * rhoWeight N (N - d * m)

/-- Rephrase of `convDiag_N_eq_sum_mu_lambdaGtV` in fibre notation. -/
theorem convDiag_N_eq_sum_mu_gNFiber (N : ℕ) :
    convDiag N N
      = ∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => vaughanU N < (d : ℝ)),
          (moebius d : ℂ) * gNFiber N d := by
  simpa [gNFiber] using convDiag_N_eq_sum_mu_lambdaGtV N

/-- Floor comparison fibre used by the Remark 14.10a bridge (real-valued). -/
noncomputable def gNFloor (N d : ℕ) : ℝ := ((N / d : ℕ) : ℝ)

/-- Exact splitting relative to a scalar mean `c`: the diagonal equals
`c · Σ μ⌊N/d⌋` plus the fibre error (same `d`-range as `convDiag`). -/
theorem convDiag_N_eq_c_mul_muFloor_add_err (N : ℕ) (c : ℂ) :
    convDiag N N
      = c * ∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => vaughanU N < (d : ℝ)),
            (moebius d : ℂ) * (gNFloor N d : ℂ)
        + ∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => vaughanU N < (d : ℝ)),
            (moebius d : ℂ) * (gNFiber N d - c * (gNFloor N d : ℂ)) := by
  classical
  rw [convDiag_N_eq_sum_mu_gNFiber]
  set S := (Finset.range (N + 1)).filter (fun d : ℕ => vaughanU N < (d : ℝ))
  have hterm : ∀ d ∈ S,
      (moebius d : ℂ) * gNFiber N d
        = c * ((moebius d : ℂ) * (gNFloor N d : ℂ))
          + (moebius d : ℂ) * (gNFiber N d - c * (gNFloor N d : ℂ)) := by
    intro d _
    -- `(μ · G) = c·(μ·⌊N/d⌋) + μ·(G − c·⌊N/d⌋)`
    calc (moebius d : ℂ) * gNFiber N d
        = (moebius d : ℂ) * (c * (gNFloor N d : ℂ)
            + (gNFiber N d - c * (gNFloor N d : ℂ))) := by
              congr 1
              simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      _ = (moebius d : ℂ) * (c * (gNFloor N d : ℂ))
          + (moebius d : ℂ) * (gNFiber N d - c * (gNFloor N d : ℂ)) := by
              rw [mul_add]
      _ = c * ((moebius d : ℂ) * (gNFloor N d : ℂ))
          + (moebius d : ℂ) * (gNFiber N d - c * (gNFloor N d : ℂ)) := by
              rw [mul_left_comm (moebius d : ℂ) c]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.mul_sum]

/-- Triangle form of the splitting: controlling `convDiag` reduces to the weighted floor sum
plus the fibre-error sum (same `d`-support). -/
theorem norm_convDiag_N_le_c_mul_muFloor_add_err (N : ℕ) (c : ℂ) :
    ‖convDiag N N‖
      ≤ ‖c‖ * ‖∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => vaughanU N < (d : ℝ)),
            (moebius d : ℂ) * (gNFloor N d : ℂ)‖
        + ∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => vaughanU N < (d : ℝ)),
            ‖(moebius d : ℂ) * (gNFiber N d - c * (gNFloor N d : ℂ))‖ := by
  rw [convDiag_N_eq_c_mul_muFloor_add_err N c]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ?_ (norm_sum_le _ _)
  rw [norm_mul]

/-- Absolute fibre-error sum. This is **not** the paper's estimate: Lemma 14.10 keeps the
signed sum inside `M₁(U)`, and the pole layer of §18.4b is summed against `κ` with signs
(manuscript L2452: "without taking absolute values"). Absolute values appear only for the
smooth remainder `ε_M`, after that main term has been subtracted. -/
noncomputable def gNFiberErr_o (c : ℕ → ℂ) : Prop :=
  Tendsto (fun N : ℕ =>
    (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => vaughanU N < (d : ℝ)),
        ‖(moebius d : ℂ) * (gNFiber N d - c N * (gNFloor N d : ℂ))‖)
      / ((N : ℝ) / logN N)) atTop (nhds 0)

/-! ### §2zBT(A') — (14.12) at the Vaughan scale: `ΣΛ₃ + M₁(U)·N·log N = O(N)`

Specialise `abs_sum_Lambda3_add_M1U_X_log_le` at `X = N`, `U = V = e^{L^{1/4}/2}`:
every term is `O(N)` because `U⁴ ≤ N`, `L ≤ U`, `L·|M₁(U)| ≤ 1` and `ψ(N) = O(N)`. -/

private lemma zbt_one_le_vaughanU (N : ℕ) : 1 ≤ vaughanU N := by
  rw [zbr_vaughanU_exp]
  apply Real.one_le_exp
  have hL0 : 0 ≤ logN N := Real.log_natCast_nonneg N
  exact div_nonneg (Real.rpow_nonneg hL0 _) (by norm_num)

private lemma zbt_eventually_vaughanU_pow4_le :
    ∀ᶠ N : ℕ in atTop, vaughanU N ^ 4 ≤ (N : ℝ) := by
  filter_upwards [zbr_tendsto_logN_atTop.eventually_ge_atTop (16 : ℝ),
    Filter.eventually_ge_atTop (1 : ℕ)] with N hL hN
  have hL0 : 0 ≤ logN N := by linarith
  have ha0 : 0 ≤ (logN N) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hL0 _
  have ha4 : ((logN N) ^ (1 / 4 : ℝ)) ^ 4 = logN N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num
  have ha2 : 2 ≤ (logN N) ^ (1 / 4 : ℝ) := by
    by_contra h
    push_neg at h
    have : ((logN N) ^ (1 / 4 : ℝ)) ^ 4 < 2 ^ 4 := pow_lt_pow_left₀ h ha0 (by norm_num)
    linarith
  have h3 : (2 : ℝ) ^ 3 ≤ ((logN N) ^ (1 / 4 : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) ha2 3
  have hkey : 2 * (logN N) ^ (1 / 4 : ℝ) ≤ logN N := by
    nlinarith [mul_le_mul_of_nonneg_left h3 ha0]
  have hpow : vaughanU N ^ 4 = Real.exp (2 * (logN N) ^ (1 / 4 : ℝ)) := by
    rw [zbr_vaughanU_exp, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hpow, ← zbr_exp_logN N (by omega)]
  exact Real.exp_le_exp.mpr hkey

private lemma zbt_eventually_logN_le_vaughanU :
    ∀ᶠ N : ℕ in atTop, logN N ≤ vaughanU N := by
  have hcore := (zbr_tendsto_mul_exp_neg_rpow8 (1 / 2 : ℝ) (by norm_num)).comp
    zbr_tendsto_logN_atTop
  filter_upwards [hcore.eventually (Iio_mem_nhds zero_lt_one),
    Filter.eventually_ge_atTop (3 : ℕ)] with N hlt hN
  have hlt : logN N * Real.exp (-(1 / 2 : ℝ) * (logN N) ^ (1 / 8 : ℝ)) < 1 := hlt
  have hL1 : (1 : ℝ) ≤ logN N := zbr_one_le_logN_of N hN
  have hL0 : 0 ≤ logN N := by linarith
  have h84 : (logN N) ^ (1 / 8 : ℝ) ≤ (logN N) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hexp : Real.exp (-((logN N) ^ (1 / 4 : ℝ) / 2))
      ≤ Real.exp (-(1 / 2 : ℝ) * (logN N) ^ (1 / 8 : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hlt' : logN N * Real.exp (-((logN N) ^ (1 / 4 : ℝ) / 2)) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hexp hL0) hlt
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)] at hlt'
  rw [zbr_vaughanU_exp]
  exact hlt'.le

private lemma zbt_eventually_logN_mul_M1U_le_one :
    ∀ᶠ N : ℕ in atTop, logN N * |M1U (vaughanU N)| ≤ 1 := by
  filter_upwards [tendsto_logN_mul_M1U.eventually (Iio_mem_nhds zero_lt_one)] with N hN
  have hceil : M1U (Nat.ceil (vaughanU N) : ℝ) = M1U (vaughanU N) := by
    simp only [M1U, Nat.ceil_natCast]
  have hN' : logN N * |M1U (Nat.ceil (vaughanU N) : ℝ)| < 1 := hN
  rw [hceil] at hN'
  exact hN'.le

/-- **§2zBT(A')** Paper (14.12) at `X = N` under the Vaughan scaling:
`|Σ_{n≤N} Λ₃(n) + M₁(U)·N·log N| ≤ C·N` eventually. -/
theorem eventually_sum_Lambda3_add_M1U_N_log_O_N :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      |(∑ n ∈ Finset.range (N + 1), vaughanLambda3 N n)
          + M1U (vaughanU N) * (N : ℝ) * Real.log (N : ℝ)| ≤ C * (N : ℝ) := by
  obtain ⟨C₁, K, hC₁, hK, hmain⟩ := abs_sum_Lambda3_add_M1U_X_log_le
  obtain ⟨c, Cψ, x₀, hc, hCψ, hψ⟩ := exists_chebyshevPsi_error_bound
  obtain ⟨CAV, hCAV0, hCAV⟩ := exists_AVsum_sub_log_bound
  refine ⟨(1 + Cψ) + 4 + 3 + (K + 3) + (4 * (1 + CAV) + 4) + (4 * C₁ + 2 + 8),
    by positivity, ?_⟩
  have hx₀ : ∀ᶠ N : ℕ in atTop, x₀ ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop x₀
  filter_upwards [zbt_eventually_vaughanU_pow4_le, zbt_eventually_logN_le_vaughanU,
    zbt_eventually_logN_mul_M1U_le_one, hx₀, Filter.eventually_ge_atTop (3 : ℕ)]
    with N hU4 hLU hLM hNx hN3
  have hu1 : 1 ≤ vaughanU N := zbt_one_le_vaughanU N
  have hl1 : 1 ≤ logN N := zbr_one_le_logN_of N hN3
  have hn1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hVU : vaughanV N = vaughanU N := rfl
  -- powers of `u`
  have hu0 : 0 ≤ vaughanU N := by linarith
  have hu2 : vaughanU N ^ 2 ≤ (N : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hu1 : 1 ≤ vaughanU N ^ 2)
      (by positivity : 0 ≤ vaughanU N ^ 2)
    have he : vaughanU N ^ 2 * vaughanU N ^ 2 = vaughanU N ^ 4 := by ring
    linarith
  have hu3 : vaughanU N ^ 3 ≤ (N : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hu1 (by positivity : 0 ≤ vaughanU N ^ 3)
    have he : vaughanU N ^ 3 * vaughanU N = vaughanU N ^ 4 := by ring
    linarith
  have huN : vaughanU N ≤ (N : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hu1 hu0
    have he : vaughanU N * vaughanU N = vaughanU N ^ 2 := by ring
    linarith
  have hb := hmain N N hu1 huN (by omega)
  rw [show Real.log (N : ℝ) = logN N from rfl] at hb ⊢
  -- the individual inputs
  have hs : |chebyshevPsi (N : ℝ)| ≤ (1 + Cψ) * (N : ℝ) := by
    have h := hψ (N : ℝ) hNx
    have hexp : Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have := mul_nonneg hc.le (Real.sqrt_nonneg (Real.log (N : ℝ))); linarith)
    have h2 : Cψ * ((N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))))
        ≤ Cψ * (N : ℝ) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by linarith) hexp) hCψ.le
    have h3 := abs_sub_abs_le_abs_sub (chebyshevPsi (N : ℝ)) (N : ℝ)
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (N : ℝ))] at h3
    linarith
  have hfl : ((⌊vaughanU N⌋₊ : ℕ) : ℝ) ≤ vaughanU N := Nat.floor_le hu0
  have hfl1 : 1 ≤ ⌊vaughanU N⌋₊ := Nat.le_floor (by exact_mod_cast hu1)
  have hfu : (((⌊vaughanU N⌋₊ + 1 : ℕ)) : ℝ) ≤ vaughanU N + 1 := by
    push_cast; linarith
  have hp : |psiTrunc N N| ≤ (vaughanU N + 1) ^ 2 := by
    have h := abs_psiTrunc_le N N
    rw [hVU] at h
    exact h.trans (pow_le_pow_left₀ (by positivity) hfu 2)
  have hp0 : 0 ≤ |psiTrunc N N| := abs_nonneg _
  have hlogu : |Real.log (vaughanU N)| ≤ logN N := by
    rw [abs_of_nonneg (Real.log_nonneg hu1)]
    exact Real.log_le_log (by linarith) huN
  have hA : |1 + AVsum N N| ≤ 1 + CAV + logN N := by
    have h := hCAV N N (by rw [hVU]; exact huN) (by rw [hVU]; exact hfl1)
    rw [hVU] at h
    have hlg0 : 0 ≤ Real.log (⌊vaughanU N⌋₊ : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hfl1)
    have hlgN : Real.log (⌊vaughanU N⌋₊ : ℝ) ≤ logN N :=
      Real.log_le_log (by exact_mod_cast hfl1) (hfl.trans huN)
    have h1 := abs_add_le (1 : ℝ) (AVsum N N)
    have h2 := abs_sub_abs_le_abs_sub (AVsum N N) (Real.log (⌊vaughanU N⌋₊ : ℝ))
    rw [abs_of_nonneg hlg0] at h2
    rw [abs_one] at h1
    linarith
  have hA0 : 0 ≤ |1 + AVsum N N| := abs_nonneg _
  have hm0 : 0 ≤ |M1U (vaughanU N)| := abs_nonneg _
  have hm : |M1U (vaughanU N)| ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hl1 hm0
    linarith
  -- `q = N/u`
  have hq0 : 0 ≤ (N : ℝ) / vaughanU N := by positivity
  have hqN : (N : ℝ) / vaughanU N ≤ (N : ℝ) := div_le_self (by linarith) hu1
  have hlq : logN N * ((N : ℝ) / vaughanU N) ≤ (N : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hLU hq0
    rwa [mul_div_cancel₀ _ (by linarith : vaughanU N ≠ 0)] at h
  have hu1N : vaughanU N + 1 ≤ 2 * (N : ℝ) := by linarith
  have hlu1 : logN N * (vaughanU N + 1) ≤ 2 * (N : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hLU (by linarith : 0 ≤ vaughanU N + 1)
    have he : vaughanU N * (vaughanU N + 1) = vaughanU N ^ 2 + vaughanU N := by ring
    linarith
  have hu13 : (vaughanU N + 1) ^ 3 ≤ 8 * (N : ℝ) := by
    have h : (vaughanU N + 1) ^ 3 ≤ (2 * vaughanU N) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have he : (2 * vaughanU N) ^ 3 = 8 * vaughanU N ^ 3 := by ring
    linarith
  -- term-by-term
  have hT2 : |psiTrunc N N| ≤ 4 * (N : ℝ) := by
    have he : (vaughanU N + 1) ^ 2 = vaughanU N ^ 2 + 2 * vaughanU N + 1 := by ring
    linarith
  have hT3 : |logN N| * ((N : ℝ) / vaughanU N + (vaughanU N + 1)) ≤ 3 * (N : ℝ) := by
    rw [abs_of_nonneg (by linarith)]
    have he : logN N * ((N : ℝ) / vaughanU N + (vaughanU N + 1))
        = logN N * ((N : ℝ) / vaughanU N) + logN N * (vaughanU N + 1) := by ring
    linarith
  have hT4 : (N : ℝ) * K + (N : ℝ) + (vaughanU N + 1) * |Real.log (vaughanU N)|
      ≤ (K + 3) * (N : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlogu (by linarith : 0 ≤ vaughanU N + 1)
    have he : (vaughanU N + 1) * logN N = logN N * (vaughanU N + 1) := by ring
    have he2 : (K + 3) * (N : ℝ) = (N : ℝ) * K + 3 * (N : ℝ) := by ring
    linarith
  have hT5 : |1 + AVsum N N|
        * ((N : ℝ) * |M1U (vaughanU N)| + (N : ℝ) / vaughanU N + (vaughanU N + 1))
      ≤ (4 * (1 + CAV) + 4) * (N : ℝ) := by
    have hX0 : 0 ≤ (N : ℝ) * |M1U (vaughanU N)| + (N : ℝ) / vaughanU N + (vaughanU N + 1) := by
      positivity
    have h1 := mul_le_mul_of_nonneg_right hA hX0
    have hNm : (N : ℝ) * |M1U (vaughanU N)| ≤ (N : ℝ) :=
      mul_le_of_le_one_right (by linarith) hm
    have hlNm : logN N * ((N : ℝ) * |M1U (vaughanU N)|) ≤ (N : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hLM (by linarith : (0 : ℝ) ≤ (N : ℝ))
      have he : logN N * ((N : ℝ) * |M1U (vaughanU N)|)
          = (N : ℝ) * (logN N * |M1U (vaughanU N)|) := by ring
      linarith
    have hX4 : (N : ℝ) * |M1U (vaughanU N)| + (N : ℝ) / vaughanU N + (vaughanU N + 1)
        ≤ 4 * (N : ℝ) := by linarith
    have h2 := mul_le_mul_of_nonneg_left hX4 (by linarith : 0 ≤ 1 + CAV)
    have h3 : logN N
        * ((N : ℝ) * |M1U (vaughanU N)| + (N : ℝ) / vaughanU N + (vaughanU N + 1))
        ≤ 4 * (N : ℝ) := by
      have hexp : logN N
          * ((N : ℝ) * |M1U (vaughanU N)| + (N : ℝ) / vaughanU N + (vaughanU N + 1))
          = logN N * ((N : ℝ) * |M1U (vaughanU N)|) + logN N * ((N : ℝ) / vaughanU N)
            + logN N * (vaughanU N + 1) := by ring
      linarith
    have he : (1 + CAV + logN N)
          * ((N : ℝ) * |M1U (vaughanU N)| + (N : ℝ) / vaughanU N + (vaughanU N + 1))
        = (1 + CAV)
          * ((N : ℝ) * |M1U (vaughanU N)| + (N : ℝ) / vaughanU N + (vaughanU N + 1))
          + logN N
          * ((N : ℝ) * |M1U (vaughanU N)| + (N : ℝ) / vaughanU N + (vaughanU N + 1)) := by
      ring
    have he2 : (4 * (1 + CAV) + 4) * (N : ℝ) = (1 + CAV) * (4 * (N : ℝ)) + 4 * (N : ℝ) := by
      ring
    linarith
  have hT6 : (((⌊vaughanU N⌋₊ + 1 : ℕ)) : ℝ)
        * (C₁ * (1 + logN N) + 1 + |psiTrunc N N|)
      ≤ (4 * C₁ + 2 + 8) * (N : ℝ) := by
    have hin : C₁ * (1 + logN N) + 1 + |psiTrunc N N|
        ≤ C₁ * (1 + logN N) + 1 + (vaughanU N + 1) ^ 2 := by linarith
    have h1 := mul_le_mul hfu hin (by positivity) (by linarith)
    have hl2 : (vaughanU N + 1) * (1 + logN N) ≤ 4 * (N : ℝ) := by
      have he : (vaughanU N + 1) * (1 + logN N)
          = (vaughanU N + 1) + logN N * (vaughanU N + 1) := by ring
      linarith
    have hC : C₁ * ((vaughanU N + 1) * (1 + logN N)) ≤ C₁ * (4 * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hl2 hC₁.le
    have hexp : (vaughanU N + 1) * (C₁ * (1 + logN N) + 1 + (vaughanU N + 1) ^ 2)
        = C₁ * ((vaughanU N + 1) * (1 + logN N)) + (vaughanU N + 1)
          + (vaughanU N + 1) ^ 3 := by ring
    have he2 : (4 * C₁ + 2 + 8) * (N : ℝ) = C₁ * (4 * (N : ℝ)) + 2 * (N : ℝ) + 8 * (N : ℝ) := by
      ring
    linarith
  refine hb.trans ?_
  linarith

/-- **§2zBT(A'')** Paper (14.12), signed, on the range the Laplace transform uses.
For every `X` with `U⁴ ≤ X ≤ N`,
`|Σ_{n≤X} Λ₃(n) + M₁(U)·X·log X| ≤ C·X`.
The Möbius cancellation stays inside `M₁(U)`; nothing here is estimated by `|μ(d)|`. -/
theorem eventually_sum_Lambda3_add_M1U_X_log_O_X :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ X : ℕ,
      vaughanU N ^ 4 ≤ (X : ℝ) → X ≤ N →
      |(∑ n ∈ Finset.range (X + 1), vaughanLambda3 N n)
          + M1U (vaughanU N) * (X : ℝ) * Real.log (X : ℝ)| ≤ C * (X : ℝ) := by
  obtain ⟨C₁, K, hC₁, hK, hmain⟩ := abs_sum_Lambda3_add_M1U_X_log_le
  obtain ⟨c, Cψ, x₀, hc, hCψ, hψ⟩ := exists_chebyshevPsi_error_bound
  obtain ⟨CAV, hCAV0, hCAV⟩ := exists_AVsum_sub_log_bound
  refine ⟨(1 + Cψ) + 4 + 3 + (K + 3) + (4 * (1 + CAV) + 4) + (4 * C₁ + 2 + 8),
    by positivity, ?_⟩
  have hu_big : ∀ᶠ N : ℕ in atTop, max x₀ 2 ≤ vaughanU N :=
    zbr_tendsto_vaughanU_atTop.eventually_ge_atTop (max x₀ 2)
  filter_upwards [zbt_eventually_vaughanU_pow4_le, zbt_eventually_logN_le_vaughanU,
    zbt_eventually_logN_mul_M1U_le_one, hu_big, Filter.eventually_ge_atTop (3 : ℕ)]
    with N hU4N hLU hLM hu hN3
  intro X hXu hXN
  have hu1 : 1 ≤ vaughanU N := zbt_one_le_vaughanU N
  have hu2 : (2 : ℝ) ≤ vaughanU N := le_trans (le_max_right _ _) hu
  have hl1 : 1 ≤ logN N := zbr_one_le_logN_of N hN3
  have hVU : vaughanV N = vaughanU N := rfl
  have hu0 : 0 ≤ vaughanU N := by linarith
  have hx1 : (1 : ℝ) ≤ (X : ℝ) := by
    have : (1 : ℝ) ≤ vaughanU N ^ 4 := one_le_pow₀ hu1
    linarith
  have hX1 : 1 ≤ X := by exact_mod_cast hx1
  have hxN : (X : ℝ) ≤ (N : ℝ) := by exact_mod_cast hXN
  have hu4 : vaughanU N ≤ vaughanU N ^ 4 := by
    have h := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 3) hu1) hu0
    have he : vaughanU N * vaughanU N ^ 3 = vaughanU N ^ 4 := by ring
    linarith
  have huX : vaughanU N ≤ (X : ℝ) := le_trans hu4 hXu
  have hu2_4 : vaughanU N ^ 2 ≤ vaughanU N ^ 4 := by
    have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hu1 : 1 ≤ vaughanU N ^ 2)
      (by positivity : 0 ≤ vaughanU N ^ 2)
    have he : vaughanU N ^ 2 * vaughanU N ^ 2 = vaughanU N ^ 4 := by ring
    linarith
  have hu2X : vaughanU N ^ 2 ≤ (X : ℝ) := le_trans hu2_4 hXu
  have hu3_4 : vaughanU N ^ 3 ≤ vaughanU N ^ 4 := by
    have h := mul_le_mul_of_nonneg_left hu1 (by positivity : 0 ≤ vaughanU N ^ 3)
    have he : vaughanU N ^ 3 * vaughanU N = vaughanU N ^ 4 := by ring
    linarith
  have hu3X : vaughanU N ^ 3 ≤ (X : ℝ) := le_trans hu3_4 hXu
  have hu1sq : vaughanU N ≤ vaughanU N ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hu1 hu0
    have he : vaughanU N * vaughanU N = vaughanU N ^ 2 := by ring
    linarith
  have hone_sq : (1 : ℝ) ≤ vaughanU N ^ 2 := one_le_pow₀ hu1
  have hup1_2 : (vaughanU N + 1) ^ 2 ≤ 4 * vaughanU N ^ 2 := by
    have he : (vaughanU N + 1) ^ 2 = vaughanU N ^ 2 + 2 * vaughanU N + 1 := by ring
    linarith
  have hup1_3 : (vaughanU N + 1) ^ 3 ≤ 8 * vaughanU N ^ 3 := by
    have h : (vaughanU N + 1) ^ 3 ≤ (2 * vaughanU N) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have he : (2 * vaughanU N) ^ 3 = 8 * vaughanU N ^ 3 := by ring
    linarith
  have hup1 : vaughanU N + 1 ≤ 2 * vaughanU N := by linarith
  have hlup : logN N * (vaughanU N + 1) ≤ 2 * vaughanU N ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hLU (by linarith : 0 ≤ vaughanU N + 1)
    have he : vaughanU N * (vaughanU N + 1) = vaughanU N ^ 2 + vaughanU N := by ring
    linarith
  have hlogX : Real.log (X : ℝ) ≤ logN N := by
    rw [show logN N = Real.log (N : ℝ) from rfl]
    exact Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero (by omega : X ≠ 0))) hxN
  have hlogX0 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hx1
  have hb := hmain N X hu1 huX hX1
  -- inputs
  have hs : |chebyshevPsi (X : ℝ)| ≤ (1 + Cψ) * (X : ℝ) := by
    have hx₀ : x₀ ≤ (X : ℝ) := le_trans (le_trans (le_max_left _ _) hu) (le_trans hu4 hXu)
    have h := hψ (X : ℝ) hx₀
    have hexp : Real.exp (-c * Real.sqrt (Real.log (X : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have := mul_nonneg hc.le (Real.sqrt_nonneg (Real.log (X : ℝ))); linarith)
    have h2 : Cψ * ((X : ℝ) * Real.exp (-c * Real.sqrt (Real.log (X : ℝ))))
        ≤ Cψ * (X : ℝ) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by linarith) hexp) hCψ.le
    have h3 := abs_sub_abs_le_abs_sub (chebyshevPsi (X : ℝ)) (X : ℝ)
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (X : ℝ))] at h3
    linarith
  have hfl : ((⌊vaughanU N⌋₊ : ℕ) : ℝ) ≤ vaughanU N := Nat.floor_le hu0
  have hfl1 : 1 ≤ ⌊vaughanU N⌋₊ := Nat.le_floor (by exact_mod_cast hu1)
  have hfu : (((⌊vaughanU N⌋₊ + 1 : ℕ)) : ℝ) ≤ vaughanU N + 1 := by
    push_cast; linarith
  have hp : |psiTrunc N X| ≤ (vaughanU N + 1) ^ 2 := by
    have h := abs_psiTrunc_le N X
    rw [hVU] at h
    exact h.trans (pow_le_pow_left₀ (by positivity) hfu 2)
  have hp0 : 0 ≤ |psiTrunc N X| := abs_nonneg _
  have hlogu : |Real.log (vaughanU N)| ≤ logN N := by
    rw [abs_of_nonneg (Real.log_nonneg hu1)]
    exact Real.log_le_log (by linarith) (le_trans hu4 hU4N)
  have hA : |1 + AVsum N X| ≤ 1 + CAV + logN N := by
    have h := hCAV N X (by rw [hVU]; exact huX) (by rw [hVU]; exact hfl1)
    rw [hVU] at h
    have hlg0 : 0 ≤ Real.log (⌊vaughanU N⌋₊ : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hfl1)
    have hlgN : Real.log (⌊vaughanU N⌋₊ : ℝ) ≤ logN N :=
      Real.log_le_log (by exact_mod_cast hfl1) ((hfl.trans hu4).trans hU4N)
    have h1 := abs_add_le (1 : ℝ) (AVsum N X)
    have h2 := abs_sub_abs_le_abs_sub (AVsum N X) (Real.log (⌊vaughanU N⌋₊ : ℝ))
    rw [abs_of_nonneg hlg0] at h2
    rw [abs_one] at h1
    linarith
  have hm0 : 0 ≤ |M1U (vaughanU N)| := abs_nonneg _
  have hm : |M1U (vaughanU N)| ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hl1 hm0
    linarith
  have hq0 : 0 ≤ (X : ℝ) / vaughanU N := by positivity
  have hlq : Real.log (X : ℝ) * ((X : ℝ) / vaughanU N) ≤ (X : ℝ) := by
    have h := mul_le_mul_of_nonneg_right (hlogX.trans hLU) hq0
    rwa [mul_div_cancel₀ _ (by linarith : vaughanU N ≠ 0)] at h
  have hlu1 : Real.log (X : ℝ) * (vaughanU N + 1) ≤ 2 * (X : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hlogX (by linarith : 0 ≤ vaughanU N + 1)
    linarith
  have hT2 : |psiTrunc N X| ≤ 4 * (X : ℝ) := by
    have he : (vaughanU N + 1) ^ 2 ≤ 4 * (X : ℝ) := by linarith
    linarith
  have hT3 : |Real.log (X : ℝ)| * ((X : ℝ) / vaughanU N + (vaughanU N + 1))
      ≤ 3 * (X : ℝ) := by
    rw [abs_of_nonneg hlogX0]
    have he : Real.log (X : ℝ) * ((X : ℝ) / vaughanU N + (vaughanU N + 1))
        = Real.log (X : ℝ) * ((X : ℝ) / vaughanU N)
          + Real.log (X : ℝ) * (vaughanU N + 1) := by ring
    linarith
  have hT4 : (X : ℝ) * K + (X : ℝ) + (vaughanU N + 1) * |Real.log (vaughanU N)|
      ≤ (K + 3) * (X : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlogu (by linarith : 0 ≤ vaughanU N + 1)
    have he : (vaughanU N + 1) * logN N = logN N * (vaughanU N + 1) := by ring
    have he2 : (K + 3) * (X : ℝ) = (X : ℝ) * K + 3 * (X : ℝ) := by ring
    linarith
  have hT5 : |1 + AVsum N X|
        * ((X : ℝ) * |M1U (vaughanU N)| + (X : ℝ) / vaughanU N + (vaughanU N + 1))
      ≤ (4 * (1 + CAV) + 4) * (X : ℝ) := by
    have hX0 : 0 ≤ (X : ℝ) * |M1U (vaughanU N)| + (X : ℝ) / vaughanU N + (vaughanU N + 1) := by
      positivity
    have h1 := mul_le_mul_of_nonneg_right hA hX0
    have hNm : (X : ℝ) * |M1U (vaughanU N)| ≤ (X : ℝ) :=
      mul_le_of_le_one_right (by linarith) hm
    have hlNm : logN N * ((X : ℝ) * |M1U (vaughanU N)|) ≤ (X : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hLM (by linarith : (0 : ℝ) ≤ (X : ℝ))
      have he : logN N * ((X : ℝ) * |M1U (vaughanU N)|)
          = (X : ℝ) * (logN N * |M1U (vaughanU N)|) := by ring
      linarith
    have hX4 : (X : ℝ) * |M1U (vaughanU N)| + (X : ℝ) / vaughanU N + (vaughanU N + 1)
        ≤ 4 * (X : ℝ) := by
      have hq : (X : ℝ) / vaughanU N ≤ (X : ℝ) := div_le_self (by linarith) hu1
      linarith
    have h2 := mul_le_mul_of_nonneg_left hX4 (by linarith : 0 ≤ 1 + CAV)
    have h3 : logN N
        * ((X : ℝ) * |M1U (vaughanU N)| + (X : ℝ) / vaughanU N + (vaughanU N + 1))
        ≤ 4 * (X : ℝ) := by
      have hexp : logN N
          * ((X : ℝ) * |M1U (vaughanU N)| + (X : ℝ) / vaughanU N + (vaughanU N + 1))
          = logN N * ((X : ℝ) * |M1U (vaughanU N)|) + logN N * ((X : ℝ) / vaughanU N)
            + logN N * (vaughanU N + 1) := by ring
      have hlqN : logN N * ((X : ℝ) / vaughanU N) ≤ (X : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hLU hq0
        rwa [mul_div_cancel₀ _ (by linarith : vaughanU N ≠ 0)] at h
      have hluN : logN N * (vaughanU N + 1) ≤ 2 * (X : ℝ) := by linarith
      linarith
    have he : (1 + CAV + logN N)
          * ((X : ℝ) * |M1U (vaughanU N)| + (X : ℝ) / vaughanU N + (vaughanU N + 1))
        = (1 + CAV)
          * ((X : ℝ) * |M1U (vaughanU N)| + (X : ℝ) / vaughanU N + (vaughanU N + 1))
          + logN N
          * ((X : ℝ) * |M1U (vaughanU N)| + (X : ℝ) / vaughanU N + (vaughanU N + 1)) := by
      ring
    have he2 : (4 * (1 + CAV) + 4) * (X : ℝ) = (1 + CAV) * (4 * (X : ℝ)) + 4 * (X : ℝ) := by
      ring
    linarith
  have hT6 : (((⌊vaughanU N⌋₊ + 1 : ℕ)) : ℝ)
        * (C₁ * (1 + Real.log (X : ℝ)) + 1 + |psiTrunc N X|)
      ≤ (4 * C₁ + 2 + 8) * (X : ℝ) := by
    have hin : C₁ * (1 + Real.log (X : ℝ)) + 1 + |psiTrunc N X|
        ≤ C₁ * (1 + logN N) + 1 + (vaughanU N + 1) ^ 2 := by
      have hlogle : C₁ * (1 + Real.log (X : ℝ)) ≤ C₁ * (1 + logN N) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hlogX 1) hC₁.le
      have hsum := add_le_add hlogle (le_refl (1 : ℝ))
      exact add_le_add hsum hp
    have h1 := mul_le_mul hfu hin (by positivity) (by linarith)
    have hl2 : (vaughanU N + 1) * (1 + logN N) ≤ 4 * (X : ℝ) := by
      have he : (vaughanU N + 1) * (1 + logN N)
          = (vaughanU N + 1) + logN N * (vaughanU N + 1) := by ring
      have hu1X : vaughanU N + 1 ≤ 2 * (X : ℝ) := by linarith
      linarith
    have hC : C₁ * ((vaughanU N + 1) * (1 + logN N)) ≤ C₁ * (4 * (X : ℝ)) :=
      mul_le_mul_of_nonneg_left hl2 hC₁.le
    have hexp : (vaughanU N + 1) * (C₁ * (1 + logN N) + 1 + (vaughanU N + 1) ^ 2)
        = C₁ * ((vaughanU N + 1) * (1 + logN N)) + (vaughanU N + 1)
          + (vaughanU N + 1) ^ 3 := by ring
    have he2 : (4 * C₁ + 2 + 8) * (X : ℝ) = C₁ * (4 * (X : ℝ)) + 2 * (X : ℝ) + 8 * (X : ℝ) := by
      ring
    have hu1X : vaughanU N + 1 ≤ 2 * (X : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hu1sq (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have hu3X8 : (vaughanU N + 1) ^ 3 ≤ 8 * (X : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hu3X (by norm_num : (0 : ℝ) ≤ 8)
      linarith
    linarith
  refine hb.trans ?_
  have hsum := add_le_add
    (add_le_add (add_le_add (add_le_add (add_le_add hs hT2) hT3) hT4) hT5) hT6
  have he : (1 + Cψ) * (X : ℝ) + 4 * (X : ℝ) + 3 * (X : ℝ) + (K + 3) * (X : ℝ)
        + (4 * (1 + CAV) + 4) * (X : ℝ) + (4 * C₁ + 2 + 8) * (X : ℝ)
      = ((1 + Cψ) + 4 + 3 + (K + 3) + (4 * (1 + CAV) + 4) + (4 * C₁ + 2 + 8)) * (X : ℝ) := by
    ring
  rw [he] at hsum
  exact hsum

/-! ### §2zBT(D) — Signed Abel summation for `L₃(t)` and `‖L₃(t)‖ = O(1/t)`

Using the signed prefix-sum bound `eventually_sum_Lambda3_add_M1U_X_log_O_X` (paper (14.12)),
discrete Abel summation transfers the `O(X)` prefix-sum control directly to the Laplace sum
`L3t N t = Σ_{n=1}^N Λ₃(n) e^{-nt}`, giving `‖L3t N t‖ ≤ C / t` on `0 < t ≤ U⁻¹⁶`. -/

private lemma zbt_abel_sum_exp (a : ℕ → ℝ) (ha0 : a 0 = 0) (N : ℕ) (hN : 1 ≤ N) (t : ℝ) :
    (∑ n ∈ Finset.Icc 1 N, (a n : ℂ) * Complex.exp (-((n : ℝ) * t)))
      = ((∑ k ∈ Finset.range (N + 1), a k : ℝ) : ℂ) * Complex.exp (-((N : ℝ) * t))
        + (1 - Complex.exp (-(t : ℂ)))
            * ∑ n ∈ Finset.Icc 1 (N - 1),
                ((∑ k ∈ Finset.range (n + 1), a k : ℝ) : ℂ) * Complex.exp (-((n : ℝ) * t)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp [Finset.sum_range_succ, ha0]
  | succ m hm ih =>
    have hIcc1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : m + 1 ∉ Finset.Icc 1 m := by simp
    have hIcc2 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot2 : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
    rw [hIcc1, Finset.sum_insert hnot1, ih]
    simp only [Nat.add_sub_cancel]
    rw [hIcc2, Finset.sum_insert hnot2]
    have hSm : (∑ k ∈ Finset.range (m + 2), a k : ℝ)
        = (∑ k ∈ Finset.range (m + 1), a k : ℝ) + a (m + 1) := Finset.sum_range_succ a (m + 1)
    have hexp : Complex.exp (-(((m + 1 : ℕ) : ℝ) * t))
        = Complex.exp (-((m : ℝ) * t)) * Complex.exp (-(t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hSm, Complex.ofReal_add, hexp]
    ring

/-- **§2zBT(D0)** Exact discrete Abel summation identity for `L3t N t`. -/
theorem L3t_eq_abel_sum (N : ℕ) (hN : 1 ≤ N) (t : ℝ) :
    L3t N t
      = ((∑ k ∈ Finset.range (N + 1), vaughanLambda3 N k : ℝ) : ℂ) * Complex.exp (-((N : ℝ) * t))
        + (1 - Complex.exp (-(t : ℂ)))
            * ∑ n ∈ Finset.Icc 1 (N - 1),
                ((∑ k ∈ Finset.range (n + 1), vaughanLambda3 N k : ℝ) : ℂ)
                  * Complex.exp (-((n : ℝ) * t)) := by
  have h0 : vaughanLambda3 N 0 = 0 := by
    apply vaughanLambda3_eq_zero_of_le
    simpa using vaughanV_nonneg N
  exact zbt_abel_sum_exp (vaughanLambda3 N) h0 N hN t

private lemma zbt_one_sub_mul_sum_n_pow_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    (1 - r) * (∑ n ∈ Finset.Icc 1 M, (n : ℝ) * r ^ n) ≤ r / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have htel_geom : ∀ m : ℕ, (1 - r) * (∑ n ∈ Finset.Icc 1 (m + 1), r ^ n) = r - r ^ (m + 2) := by
    intro m
    induction m with
    | zero => simp; ring
    | succ k ihk =>
      have hI : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hni : k + 2 ∉ Finset.Icc 1 (k + 1) := by simp
      rw [hI, Finset.sum_insert hni, mul_add, ihk]
      ring
  have htel_lin : ∀ m : ℕ, (1 - r) * (∑ n ∈ Finset.Icc 1 (m + 1), (n : ℝ) * r ^ n)
      = (∑ n ∈ Finset.Icc 1 (m + 1), r ^ n) - ((m + 1 : ℕ) : ℝ) * r ^ (m + 2) := by
    intro m
    induction m with
    | zero => simp; ring
    | succ k ihk =>
      have hI : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hni : k + 2 ∉ Finset.Icc 1 (k + 1) := by simp
      rw [hI, Finset.sum_insert hni, Finset.sum_insert hni, mul_add, ihk]
      push_cast
      ring
  have hgeom : (1 - r) * (∑ n ∈ Finset.Icc 1 M, r ^ n) ≤ r := by
    cases M with
    | zero => simp; linarith
    | succ m =>
      rw [htel_geom m]
      have : 0 ≤ r ^ (m + 2) := pow_nonneg hr0 _
      linarith
  have hlin : (1 - r) * (∑ n ∈ Finset.Icc 1 M, (n : ℝ) * r ^ n)
      ≤ ∑ n ∈ Finset.Icc 1 M, r ^ n := by
    cases M with
    | zero => simp
    | succ m =>
      rw [htel_lin m]
      have : 0 ≤ ((m + 1 : ℕ) : ℝ) * r ^ (m + 2) := by positivity
      linarith
  have hmul : (1 - r) * ((1 - r) * (∑ n ∈ Finset.Icc 1 M, (n : ℝ) * r ^ n)) ≤ r :=
    (mul_le_mul_of_nonneg_left hlin h1r.le).trans hgeom
  exact (le_div_iff₀ h1r).mpr (by linarith)

private lemma zbt_sum_Lambda3_crude (N X : ℕ) :
    |∑ k ∈ Finset.range (X + 1), vaughanLambda3 N k| ≤ ((X : ℝ) + 1) ^ 3 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range (X + 1), |vaughanLambda3 N k| ≤ ((X : ℝ) + 1) ^ 2 := by
    intro k hk
    have hkX : (k : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hb := vaughanLambda3_bound N k
    have hd : (k.divisors.card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Nat.card_divisors_le_self k
    have hlog : Real.log ((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))
      push_cast at h1 ⊢
      linarith
    have hlog0 : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) := by
      apply Real.log_nonneg; push_cast; linarith
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc |vaughanLambda3 N k|
        ≤ (k.divisors.card : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) := hb
      _ ≤ (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hd hlog0
      _ ≤ (k : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_left hlog hk0
      _ ≤ ((X : ℝ) + 1) * ((X : ℝ) + 1) := by nlinarith
      _ = ((X : ℝ) + 1) ^ 2 := by ring
  calc ∑ k ∈ Finset.range (X + 1), |vaughanLambda3 N k|
      ≤ ∑ _k ∈ Finset.range (X + 1), ((X : ℝ) + 1) ^ 2 := Finset.sum_le_sum hterm
    _ = ((X + 1 : ℕ) : ℝ) * ((X : ℝ) + 1) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ((X : ℝ) + 1) ^ 3 := by push_cast; ring

/-- **§2zBT(D1)** Signed Abel summation gives `‖L₃(t)‖ = O(1/t)` on `0 < t ≤ U⁻¹⁶`
(the asymptotic regime `t → 0` of Proposition 18.1). -/
theorem eventually_norm_L3t_le_div_t :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ t : ℝ,
      0 < t → t ≤ 1 / vaughanU N ^ 16 → ‖L3t N t‖ ≤ C / t := by
  obtain ⟨C₀, hC₀, hS⟩ := eventually_sum_Lambda3_add_M1U_X_log_O_X
  refine ⟨2 * (1 + C₀) + 8, by positivity, ?_⟩
  filter_upwards [hS, zbt_eventually_vaughanU_pow4_le, zbt_eventually_logN_mul_M1U_le_one,
    Filter.eventually_ge_atTop (3 : ℕ)] with N hSN hU4N hLM hN3
  intro t ht htU
  have hu1 : 1 ≤ vaughanU N := zbt_one_le_vaughanU N
  have hN1 : 1 ≤ N := by omega
  have ht1 : t ≤ 1 := by
    have h16 : (1 : ℝ) ≤ vaughanU N ^ 16 := one_le_pow₀ hu1
    exact htU.trans (div_le_one_of_le₀ h16 (by positivity))
  -- Signed prefix-sum bound on `U⁴ ≤ X ≤ N`
  have hSbound : ∀ X : ℕ, vaughanU N ^ 4 ≤ (X : ℝ) → X ≤ N →
      |∑ k ∈ Finset.range (X + 1), vaughanLambda3 N k| ≤ (1 + C₀) * (X : ℝ) := by
    intro X hXu hXN
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := le_trans (one_le_pow₀ hu1) hXu
    have hlog0 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
    have hlogN : Real.log (X : ℝ) ≤ logN N := by
      rw [show logN N = Real.log (N : ℝ) from rfl]
      exact Real.log_le_log (by linarith) (by exact_mod_cast hXN)
    have hmX : |M1U (vaughanU N) * (X : ℝ) * Real.log (X : ℝ)| ≤ (X : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (X : ℝ)),
          abs_of_nonneg hlog0]
      have h1 : |M1U (vaughanU N)| * Real.log (X : ℝ) ≤ 1 := by
        have h2 := mul_le_mul_of_nonneg_left hlogN (abs_nonneg (M1U (vaughanU N)))
        linarith
      nlinarith
    have htri := abs_sub_abs_le_abs_sub
      (∑ k ∈ Finset.range (X + 1), vaughanLambda3 N k)
      (-(M1U (vaughanU N) * (X : ℝ) * Real.log (X : ℝ)))
    rw [sub_neg_eq_add, abs_neg] at htri
    have h := hSN X hXu hXN
    linarith
  rw [L3t_eq_abel_sum N hN1 t]
  refine (norm_add_le _ _).trans ?_
  -- 1. Boundary term: `|S(N)| * e^{-Nt} ≤ (1 + C₀) / t`
  have hbdry : ‖((∑ k ∈ Finset.range (N + 1), vaughanLambda3 N k : ℝ) : ℂ)
        * Complex.exp (-((N : ℝ) * t))‖ ≤ (1 + C₀) / t := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-((N : ℝ) * t) : ℂ).re = -((N : ℝ) * t) := by simp
    rw [hre]
    have hSN' := hSbound N hU4N le_rfl
    have hNt : (N : ℝ) * Real.exp (-((N : ℝ) * t)) ≤ 1 / t := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) ht]
      have hexp := Real.add_one_le_exp ((N : ℝ) * t)
      linarith
    calc |∑ k ∈ Finset.range (N + 1), vaughanLambda3 N k| * Real.exp (-((N : ℝ) * t))
        ≤ ((1 + C₀) * (N : ℝ)) * Real.exp (-((N : ℝ) * t)) :=
          mul_le_mul_of_nonneg_right hSN' (Real.exp_pos _).le
      _ = (1 + C₀) * ((N : ℝ) * Real.exp (-((N : ℝ) * t))) := by ring
      _ ≤ (1 + C₀) * (1 / t) := mul_le_mul_of_nonneg_left hNt (by positivity)
      _ = (1 + C₀) / t := by ring
  -- 2. Factor `‖1 - e^{-t}‖ = 1 - e^{-t}`
  have h1sub : ‖1 - Complex.exp (-(t : ℂ))‖ = 1 - Real.exp (-t) := by
    have heq : (1 : ℂ) - Complex.exp (-(t : ℂ)) = ((1 - Real.exp (-t) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp]; simp
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have h1sub_nn : 0 ≤ 1 - Real.exp (-t) := by
    have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  -- 3. Inner sum split at `U⁴`
  have hinner : ‖(1 - Complex.exp (-(t : ℂ)))
        * ∑ n ∈ Finset.Icc 1 (N - 1),
            ((∑ k ∈ Finset.range (n + 1), vaughanLambda3 N k : ℝ) : ℂ)
              * Complex.exp (-((n : ℝ) * t))‖
      ≤ (1 + C₀ + 8) / t := by
    rw [norm_mul, h1sub]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) h1sub_nn).trans ?_
    have hnorm_term : ∀ n ∈ Finset.Icc 1 (N - 1),
        ‖((∑ k ∈ Finset.range (n + 1), vaughanLambda3 N k : ℝ) : ℂ)
            * Complex.exp (-((n : ℝ) * t))‖
          = |∑ k ∈ Finset.range (n + 1), vaughanLambda3 N k| * (Real.exp (-t)) ^ n := by
      intro n _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hre : (-((n : ℝ) * t) : ℂ).re = -((n : ℝ) * t) := by simp
      rw [hre, ← Real.exp_nat_mul]
      congr 2; ring
    rw [Finset.sum_congr rfl hnorm_term]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (N - 1))
          (fun n : ℕ => vaughanU N ^ 4 ≤ (n : ℝ)), mul_add]
    -- 3a. Main range `U⁴ ≤ n < N`
    have hmain_part : (1 - Real.exp (-t))
          * ∑ n ∈ (Finset.Icc 1 (N - 1)).filter (fun n : ℕ => vaughanU N ^ 4 ≤ (n : ℝ)),
              |∑ k ∈ Finset.range (n + 1), vaughanLambda3 N k| * (Real.exp (-t)) ^ n
        ≤ (1 + C₀) / t := by
      have hle1 : ∑ n ∈ (Finset.Icc 1 (N - 1)).filter (fun n : ℕ => vaughanU N ^ 4 ≤ (n : ℝ)),
            |∑ k ∈ Finset.range (n + 1), vaughanLambda3 N k| * (Real.exp (-t)) ^ n
          ≤ ∑ n ∈ Finset.Icc 1 (N - 1), ((1 + C₀) * (n : ℝ)) * (Real.exp (-t)) ^ n := by
        refine (Finset.sum_le_sum fun n hn => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity))
        rw [Finset.mem_filter, Finset.mem_Icc] at hn
        exact mul_le_mul_of_nonneg_right (hSbound n hn.2 (by omega)) (by positivity)
      have hle2 : (1 - Real.exp (-t))
            * ∑ n ∈ Finset.Icc 1 (N - 1), ((1 + C₀) * (n : ℝ)) * (Real.exp (-t)) ^ n
          = (1 + C₀) * ((1 - Real.exp (-t))
              * ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) * (Real.exp (-t)) ^ n) := by
        have hfact : ∑ n ∈ Finset.Icc 1 (N - 1), ((1 + C₀) * (n : ℝ)) * (Real.exp (-t)) ^ n
            = (1 + C₀) * ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) * (Real.exp (-t)) ^ n := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
        rw [hfact]; ring
      have hr1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hgeom := zbt_one_sub_mul_sum_n_pow_le (Real.exp (-t)) (Real.exp_pos _).le hr1 (N - 1)
      have hdiv : Real.exp (-t) / (1 - Real.exp (-t)) ≤ 1 / t := by
        rw [div_le_div_iff₀ (by linarith) ht]
        have h1 : t * Real.exp (-t) ≤ 1 - Real.exp (-t) := by
          have hexp := Real.add_one_le_exp t
          have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-t)).le
          have hcan : Real.exp t * Real.exp (-t) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          linarith
        linarith
      calc (1 - Real.exp (-t))
            * ∑ n ∈ (Finset.Icc 1 (N - 1)).filter (fun n : ℕ => vaughanU N ^ 4 ≤ (n : ℝ)),
                |∑ k ∈ Finset.range (n + 1), vaughanLambda3 N k| * (Real.exp (-t)) ^ n
          ≤ (1 - Real.exp (-t))
              * ∑ n ∈ Finset.Icc 1 (N - 1), ((1 + C₀) * (n : ℝ)) * (Real.exp (-t)) ^ n :=
            mul_le_mul_of_nonneg_left hle1 h1sub_nn
        _ = (1 + C₀) * ((1 - Real.exp (-t))
              * ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) * (Real.exp (-t)) ^ n) := hle2
        _ ≤ (1 + C₀) * (Real.exp (-t) / (1 - Real.exp (-t))) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ ≤ (1 + C₀) * (1 / t) := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = (1 + C₀) / t := by ring
    -- 3b. Small range `1 ≤ n < U⁴`
    have hsmall_part : (1 - Real.exp (-t))
          * ∑ n ∈ (Finset.Icc 1 (N - 1)).filter (fun n : ℕ => ¬ vaughanU N ^ 4 ≤ (n : ℝ)),
              |∑ k ∈ Finset.range (n + 1), vaughanLambda3 N k| * (Real.exp (-t)) ^ n
        ≤ 8 / t := by
      have h1sub_t : 1 - Real.exp (-t) ≤ t := by
        have := Real.add_one_le_exp (-t); linarith
      have hcard : (((Finset.Icc 1 (N - 1)).filter
            (fun n : ℕ => ¬ vaughanU N ^ 4 ≤ (n : ℝ))).card : ℝ) ≤ vaughanU N ^ 4 := by
        have hsub : (Finset.Icc 1 (N - 1)).filter (fun n : ℕ => ¬ vaughanU N ^ 4 ≤ (n : ℝ))
            ⊆ Finset.Icc 1 ⌊vaughanU N ^ 4⌋₊ := by
          intro n hn
          rw [Finset.mem_filter, Finset.mem_Icc] at hn
          rw [Finset.mem_Icc]
          refine ⟨hn.1.1, Nat.le_floor ?_⟩
          linarith [hn.2]
        have hc := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hc
        have hc' : (((Finset.Icc 1 (N - 1)).filter
              (fun n : ℕ => ¬ vaughanU N ^ 4 ≤ (n : ℝ))).card : ℝ)
            ≤ (⌊vaughanU N ^ 4⌋₊ : ℝ) := by
          exact_mod_cast (hc.trans (by omega : ⌊vaughanU N ^ 4⌋₊ + 1 - 1 ≤ ⌊vaughanU N ^ 4⌋₊))
        exact hc'.trans (Nat.floor_le (by positivity))
      have hterm_small : ∀ n ∈ (Finset.Icc 1 (N - 1)).filter
            (fun n : ℕ => ¬ vaughanU N ^ 4 ≤ (n : ℝ)),
          |∑ k ∈ Finset.range (n + 1), vaughanLambda3 N k| * (Real.exp (-t)) ^ n
            ≤ 8 * vaughanU N ^ 12 := by
        intro n hn
        rw [Finset.mem_filter] at hn
        have hnU : (n : ℝ) < vaughanU N ^ 4 := not_le.mp hn.2
        have hcr := zbt_sum_Lambda3_crude N n
        have hu4 : (1 : ℝ) ≤ vaughanU N ^ 4 := one_le_pow₀ hu1
        have h3 : ((n : ℝ) + 1) ^ 3 ≤ (2 * vaughanU N ^ 4) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 3
        have h3' : (2 * vaughanU N ^ 4) ^ 3 = 8 * vaughanU N ^ 12 := by ring
        have hexp1 : (Real.exp (-t)) ^ n ≤ 1 :=
          pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
        calc |∑ k ∈ Finset.range (n + 1), vaughanLambda3 N k| * (Real.exp (-t)) ^ n
            ≤ |∑ k ∈ Finset.range (n + 1), vaughanLambda3 N k| * 1 :=
              mul_le_mul_of_nonneg_left hexp1 (abs_nonneg _)
          _ ≤ 8 * vaughanU N ^ 12 := by linarith
      have hsum_small : ∑ n ∈ (Finset.Icc 1 (N - 1)).filter
            (fun n : ℕ => ¬ vaughanU N ^ 4 ≤ (n : ℝ)),
            |∑ k ∈ Finset.range (n + 1), vaughanLambda3 N k| * (Real.exp (-t)) ^ n
          ≤ 8 * vaughanU N ^ 16 := by
        calc ∑ n ∈ (Finset.Icc 1 (N - 1)).filter
                (fun n : ℕ => ¬ vaughanU N ^ 4 ≤ (n : ℝ)),
                |∑ k ∈ Finset.range (n + 1), vaughanLambda3 N k| * (Real.exp (-t)) ^ n
            ≤ ∑ _n ∈ (Finset.Icc 1 (N - 1)).filter
                (fun n : ℕ => ¬ vaughanU N ^ 4 ≤ (n : ℝ)), (8 * vaughanU N ^ 12) :=
              Finset.sum_le_sum hterm_small
          _ = (((Finset.Icc 1 (N - 1)).filter
                (fun n : ℕ => ¬ vaughanU N ^ 4 ≤ (n : ℝ))).card : ℝ) * (8 * vaughanU N ^ 12) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ vaughanU N ^ 4 * (8 * vaughanU N ^ 12) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 8 * vaughanU N ^ 16 := by ring
      have htU16 : t * vaughanU N ^ 16 ≤ 1 := by
        exact (le_div_iff₀ (by positivity : (0 : ℝ) < vaughanU N ^ 16)).mp htU
      have h8 : (8 : ℝ) ≤ 8 / t := by
        rw [le_div_iff₀ ht]; linarith
      calc (1 - Real.exp (-t))
            * ∑ n ∈ (Finset.Icc 1 (N - 1)).filter (fun n : ℕ => ¬ vaughanU N ^ 4 ≤ (n : ℝ)),
                |∑ k ∈ Finset.range (n + 1), vaughanLambda3 N k| * (Real.exp (-t)) ^ n
          ≤ t * (8 * vaughanU N ^ 16) :=
            mul_le_mul h1sub_t hsum_small (Finset.sum_nonneg fun _ _ => by positivity) ht.le
        _ = 8 * (t * vaughanU N ^ 16) := by ring
        _ ≤ 8 * 1 := mul_le_mul_of_nonneg_left htU16 (by norm_num)
        _ ≤ 8 / t := by linarith
    have hadd := add_le_add hmain_part hsmall_part
    have hrew : (1 + C₀) / t + 8 / t = (1 + C₀ + 8) / t := by ring
    linarith
  have htot := add_le_add hbdry hinner
  have hrew : (1 + C₀) / t + (1 + C₀ + 8) / t = (2 * (1 + C₀) + 8) / t := by ring
  linarith

/-! ### §2zBT(E) — Support of `Λ₃`, `‖E₁(t)‖ ≤ 1/t`, and `‖E₁(t) L₃(t)‖ = O(1/t²)`

Three direct consequences used on the `[1/N, 1]` Laplace–Mellin segment of §18.1:
1. `vaughanLambda3_eq_zero_of_le_sq`: `Λ₃(n) = 0` whenever `n ≤ U²` (since `d > U` and `e > V = U`).
2. `norm_E1t_le_div_t`: `‖E1t N t‖ ≤ 1 / t` for all `N ≥ 2` and `t > 0` (from `‖ρ_p‖ ≤ 1`).
3. `eventually_norm_E1t_mul_L3t_le_div_t_sq`: `‖E1t N t * L3t N t‖ ≤ C / t²` on `0 < t ≤ U⁻¹⁶`. -/

/-- **§2zBT(E0)** `Λ₃(n) = 0` whenever `n ≤ U²` (since `d > U`, `e > V = U`, `de ∣ n`). -/
theorem vaughanLambda3_eq_zero_of_le_sq (N n : ℕ) (hn : (n : ℝ) ≤ vaughanU N ^ 2) :
    vaughanLambda3 N n = 0 := by
  unfold vaughanLambda3
  apply Finset.sum_eq_zero
  intro d hd
  rw [Finset.mem_filter] at hd
  obtain ⟨_, hdvd, hdU⟩ := hd
  have hinner :
      (∑ e ∈ (Finset.range ((n / d) + 1)).filter (fun e => e ∣ (n / d) ∧ vaughanV N < (e : ℝ)),
        vonMangoldt e) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    rw [Finset.mem_filter, Finset.mem_range] at he
    obtain ⟨he_range, hedvd, heV⟩ := he
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      have he0 : e = 0 := Nat.lt_one_iff.mp (by simpa using he_range)
      subst he0
      simp at heV
      linarith [vaughanV_nonneg N]
    · have hdpos : 0 < d := by
        rcases Nat.eq_zero_or_pos d with hd0 | hdp
        · subst hd0; simp at hdvd; omega
        · exact hdp
      have hndpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hnpos hdvd) hdpos
      have he_le_nd : e ≤ n / d := Nat.le_of_dvd hndpos hedvd
      have hde_le : d * e ≤ n := by
        calc d * e ≤ d * (n / d) := Nat.mul_le_mul_left d he_le_nd
          _ = n := Nat.mul_div_cancel' hdvd
      have hde_leR : (d : ℝ) * (e : ℝ) ≤ (n : ℝ) := by exact_mod_cast hde_le
      have hVU : vaughanV N = vaughanU N := rfl
      rw [hVU] at heV
      have hu0 : 0 ≤ vaughanU N := (vaughanU_pos N).le
      have hprod : vaughanU N ^ 2 < (d : ℝ) * (e : ℝ) := by
        rw [sq]
        exact mul_lt_mul'' hdU heV hu0 hu0
      linarith
  rw [hinner, mul_zero]

/-- **§2zBT(E1)** `‖E₁(t)‖ ≤ 1 / t` for all `N ≥ 2` and `t > 0`. -/
theorem norm_E1t_le_div_t (N : ℕ) (hN : 2 ≤ N) (t : ℝ) (ht : 0 < t) :
    ‖E1t N t‖ ≤ 1 / t := by
  unfold E1t
  refine (norm_sum_le _ _).trans ?_
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      ‖rhoWeight N n * Complex.exp (-((n : ℝ) * t))‖ ≤ (Real.exp (-t)) ^ n := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [norm_mul, Complex.norm_exp]
    have hre : (-((n : ℝ) * t) : ℂ).re = -((n : ℝ) * t) := by simp
    rw [hre, ← Real.exp_nat_mul]
    have hrho : ‖rhoWeight N n‖ ≤ 1 := by
      unfold rhoWeight
      split_ifs with hp
      · rw [Complex.norm_real, Real.norm_eq_abs]
        unfold weight
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
        have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn.2
        have hdiv1 : 1 ≤ (N : ℝ) / (n : ℝ) := (one_le_div (by linarith)).mpr hnN
        have hdivN : (N : ℝ) / (n : ℝ) ≤ (N : ℝ) := div_le_self (by linarith) hn1
        have h0 : 0 ≤ Real.log ((N : ℝ) / (n : ℝ)) := Real.log_nonneg hdiv1
        have h1 : Real.log ((N : ℝ) / (n : ℝ)) ≤ Real.log (N : ℝ) :=
          Real.log_le_log (by positivity) hdivN
        rw [abs_of_nonneg (div_nonneg h0 hlogN.le)]
        exact (div_le_one hlogN).mpr h1
      · simp
    calc ‖rhoWeight N n‖ * Real.exp (-((n : ℝ) * t))
        ≤ 1 * Real.exp (-((n : ℝ) * t)) :=
          mul_le_mul_of_nonneg_right hrho (Real.exp_pos _).le
      _ = Real.exp ((n : ℝ) * (-t)) := by ring_nf
  have hsum : ∑ n ∈ Finset.Icc 1 N, ‖rhoWeight N n * Complex.exp (-((n : ℝ) * t))‖
      ≤ ∑ n ∈ Finset.Icc 1 N, (Real.exp (-t)) ^ n := Finset.sum_le_sum hterm
  have h1r : 0 < 1 - Real.exp (-t) := by
    have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hgeom : (1 - Real.exp (-t)) * ∑ n ∈ Finset.Icc 1 N, (Real.exp (-t)) ^ n
      ≤ Real.exp (-t) := by
    have htel : ∀ m : ℕ, (1 - Real.exp (-t)) * ∑ n ∈ Finset.Icc 1 (m + 1), (Real.exp (-t)) ^ n
        = Real.exp (-t) - (Real.exp (-t)) ^ (m + 2) := by
      intro m
      induction m with
      | zero => simp; ring
      | succ k ihk =>
        have hI : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hni : k + 2 ∉ Finset.Icc 1 (k + 1) := by simp
        rw [hI, Finset.sum_insert hni, mul_add, ihk]
        ring
    cases N with
    | zero => omega
    | succ m =>
      rw [htel m]
      have : 0 ≤ (Real.exp (-t)) ^ (m + 2) := pow_nonneg (Real.exp_pos _).le _
      linarith
  have hdiv : Real.exp (-t) / (1 - Real.exp (-t)) ≤ 1 / t := by
    rw [div_le_div_iff₀ h1r ht]
    have hexp := Real.add_one_le_exp t
    have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-t)).le
    have hcan : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  exact hsum.trans (((le_div_iff₀' h1r).mpr hgeom).trans hdiv)

/-- **§2zBT(E2)** Product bound on the Laplace–Mellin segment `0 < t ≤ U⁻¹⁶`:
`‖E₁(t) · L₃(t)‖ = O(1 / t²)`. -/
theorem eventually_norm_E1t_mul_L3t_le_div_t_sq :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ t : ℝ,
      0 < t → t ≤ 1 / vaughanU N ^ 16 → ‖E1t N t * L3t N t‖ ≤ C / t ^ 2 := by
  obtain ⟨C, hC, hL3⟩ := eventually_norm_L3t_le_div_t
  refine ⟨C, hC, ?_⟩
  filter_upwards [hL3, Filter.eventually_ge_atTop (2 : ℕ)] with N hN hN2
  intro t ht htU
  rw [norm_mul]
  calc ‖E1t N t‖ * ‖L3t N t‖
      ≤ (1 / t) * (C / t) :=
        mul_le_mul (norm_E1t_le_div_t N hN2 t ht) (hN t ht htU) (norm_nonneg _) (by positivity)
    _ = C / t ^ 2 := by ring

/-! ### §2zBT(F) — Fourth class (`t ≥ 1`): exponential decay `‖E₁(t) L₃(t)‖ ≤ C · e^{-t/2}`

Paper §18.4b, Fourth class (manuscript L2498): for `t ≥ 1`, `‖L₃(t)‖` and `‖E₁(t) L₃(t)‖` decay
exponentially in `t`. Using `vaughanLambda3_eq_zero_of_le_sq`, every nonzero term has `n > U² ≥ 48`,
so `n² ≤ (n/2)³/6 ≤ e^{n/2}` and `n² e^{-nt} ≤ e^{-nt/2}`. -/

/-- **§2zBT(F0)** Exponential decay of `L₃(t)` on `[1, ∞)`: `‖L3t N t‖ ≤ 3 · e^{-t/2}` eventually. -/
theorem eventually_norm_L3t_le_exp_of_ge_one :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, 1 ≤ t → ‖L3t N t‖ ≤ 3 * Real.exp (-t / 2) := by
  filter_upwards [zbr_tendsto_vaughanU_atTop.eventually_ge_atTop (7 : ℝ)] with N hU7
  intro t ht
  unfold L3t
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      ‖(vaughanLambda3 N n : ℂ) * Complex.exp (-((n : ℝ) * t))‖ ≤ (Real.exp (-t / 2)) ^ n := by
    intro n _
    by_cases hnU : (n : ℝ) ≤ vaughanU N ^ 2
    · rw [vaughanLambda3_eq_zero_of_le_sq N n hnU]
      simp only [Complex.ofReal_zero, zero_mul, norm_zero]
      positivity
    · push_neg at hnU
      have hn48 : (48 : ℝ) ≤ (n : ℝ) := by nlinarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hre : (-((n : ℝ) * t) : ℂ).re = -((n : ℝ) * t) := by simp
      rw [hre, ← Real.exp_nat_mul]
      have hLam : |vaughanLambda3 N n| ≤ (n : ℝ) ^ 2 := by
        have hb := vaughanLambda3_bound N n
        have hd : (n.divisors.card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.card_divisors_le_self n
        have hlog : Real.log ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))
          push_cast at h1 ⊢; linarith
        have hlog0 : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
          apply Real.log_nonneg; push_cast; linarith
        calc |vaughanLambda3 N n|
            ≤ (n.divisors.card : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := hb
          _ ≤ (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hd hlog0
          _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)
          _ = (n : ℝ) ^ 2 := by ring
      have hn2_exp : (n : ℝ) ^ 2 ≤ Real.exp ((n : ℝ) / 2) := by
        have h3 := Real.pow_div_factorial_le_exp ((n : ℝ) / 2) (by positivity) 3
        have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
        rw [hfac] at h3
        have hcube : ((n : ℝ) / 2) ^ 3 / 6 = (n : ℝ) ^ 3 / 48 := by ring
        rw [hcube] at h3
        have hge : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 / 48 := by nlinarith
        exact hge.trans h3
      calc |vaughanLambda3 N n| * Real.exp (-((n : ℝ) * t))
          ≤ Real.exp ((n : ℝ) / 2) * Real.exp (-((n : ℝ) * t)) :=
            mul_le_mul_of_nonneg_right (hLam.trans hn2_exp) (Real.exp_pos _).le
        _ = Real.exp ((n : ℝ) / 2 + -((n : ℝ) * t)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((n : ℝ) * (-t / 2)) := by
            apply Real.exp_le_exp.mpr
            nlinarith
  have hsum : ∑ n ∈ Finset.Icc 1 N, ‖(vaughanLambda3 N n : ℂ) * Complex.exp (-((n : ℝ) * t))‖
      ≤ ∑ n ∈ Finset.Icc 1 N, (Real.exp (-t / 2)) ^ n := Finset.sum_le_sum hterm
  set r : ℝ := Real.exp (-t / 2)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1r : 0 < 1 - r := by linarith
  have hgeom : (1 - r) * ∑ n ∈ Finset.Icc 1 N, r ^ n ≤ r := by
    have htel : ∀ m : ℕ, (1 - r) * ∑ n ∈ Finset.Icc 1 (m + 1), r ^ n = r - r ^ (m + 2) := by
      intro m
      induction m with
      | zero => simp; ring
      | succ k ihk =>
        have hI : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hni : k + 2 ∉ Finset.Icc 1 (k + 1) := by simp
        rw [hI, Finset.sum_insert hni, mul_add, ihk]
        ring
    cases N with
    | zero => simp; linarith
    | succ m =>
      rw [htel m]
      have : 0 ≤ r ^ (m + 2) := pow_nonneg hr0 _
      linarith
  have h1r_ge : (1 / 3 : ℝ) ≤ 1 - r := by
    have hr_le : r ≤ Real.exp (-(1 / 2 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    have hexp_ge : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
    have hinv : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
      have hmul := mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos (-(1 / 2 : ℝ))).le
      have hcan : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith
    linarith
  have hdiv : r / (1 - r) ≤ 3 * r := by
    rw [div_le_iff₀ h1r]
    nlinarith
  exact hsum.trans (((le_div_iff₀' h1r).mpr hgeom).trans hdiv)

/-- **§2zBT(F1)** Fourth class (`t ≥ 1`) for the product `E₁(t) · L₃(t)`:
`‖E1t N t * L3t N t‖ ≤ 3 · e^{-t/2}` eventually. -/
theorem eventually_norm_E1t_mul_L3t_le_exp_of_ge_one :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, 1 ≤ t → ‖E1t N t * L3t N t‖ ≤ 3 * Real.exp (-t / 2) := by
  filter_upwards [eventually_norm_L3t_le_exp_of_ge_one, Filter.eventually_ge_atTop (2 : ℕ)]
    with N hL3 hN2
  intro t ht
  rw [norm_mul]
  have hE1 : ‖E1t N t‖ ≤ 1 :=
    (norm_E1t_le_div_t N hN2 t (by linarith)).trans (div_le_one_of_le₀ ht (by linarith))
  calc ‖E1t N t‖ * ‖L3t N t‖
      ≤ 1 * (3 * Real.exp (-t / 2)) :=
        mul_le_mul hE1 (hL3 t ht) (norm_nonneg _) zero_le_one
    _ = 3 * Real.exp (-t / 2) := one_mul _


end Goldbach.TypeIReduction.T31h
#print axioms Goldbach.TypeIReduction.T31h.tildeD31PaperBound_le_box_div_sq
#print axioms Goldbach.TypeIReduction.T31h.norm_tildeD31_paperLine_le_box
#print axioms Goldbach.TypeIReduction.T31h.norm_tildeD31_le_paperBound
#print axioms Goldbach.TypeIReduction.T31h.norm_tildeD31_paperLine_le
#print axioms Goldbach.TypeIReduction.T31h.norm_D31_le_sum_coeff_rpow
#print axioms Goldbach.TypeIReduction.T31h.paperLineD31DiffPow_of_coeffRpowBound
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_perron_of_coeffRpowBound
#print axioms Goldbach.TypeIReduction.T31h.coeffRpowBound_suffices
#print axioms Goldbach.TypeIReduction.T31h.pow_rate_tendsto
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_perron_of_pow_rate
#print axioms Goldbach.TypeIReduction.T31h.pow_rate_suffices
#print axioms Goldbach.TypeIReduction.T31h.tendsto_log_pow_div_rpow
#print axioms Goldbach.TypeIReduction.T31h.pow6_rate_tendsto
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_perron_of_pow6_only
#print axioms Goldbach.TypeIReduction.T31h.pow6_suffices_only
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_perron_of_coeffBound

#print axioms Goldbach.TypeIReduction.T31h.norm_perronNum_inv_le
#print axioms Goldbach.TypeIReduction.T31h.norm_D31_le_sum_coeff_div_sq
#print axioms Goldbach.TypeIReduction.T31h.norm_D31_sub_tildeD31_le
#print axioms Goldbach.TypeIReduction.T31h.pow6_of_coeffBound
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_perron_of_pow6
#print axioms Goldbach.TypeIReduction.T31h.pow6_suffices

#print axioms Goldbach.TypeIReduction.T31h.norm_centeredPerronErrorPaperSingle_le
#print axioms Goldbach.TypeIReduction.T31h.errorPaperVertSingle_of_paperLineD31Diff
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_perron_of_paperLineD31Diff
#print axioms centeredPerronTildePaper_R1_o
#print axioms Goldbach.TypeIReduction.T31h.paperPerron_of_Vmin_31_perron
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_perron_iff_paperPerron
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_perron_iff_d31Vert_o_of_phiGap
#print axioms Goldbach.TypeIReduction.T31h.paperPerron_iff_smoothLayerSum
#print axioms Goldbach.TypeIReduction.T31h.paperPerron_iff_errorPaperVertSingle
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_target_of_paperPerron


#print axioms Goldbach.TypeIReduction.T31h.axiomPerronStmt_iff_paperPerron
-- (`Vmin_31_perron_axiom` removed; no longer checked here.)
#print axioms Goldbach.TypeIReduction.T31h.axiomPerronStmt_iff_axiomType
#print axioms Goldbach.TypeIReduction.T31h.axiomPerronStmt_of_exists_circleD31DiffPow
#print axioms Goldbach.TypeIReduction.T31h.axiomPerronStmt_of_strip_le
#print axioms Goldbach.TypeIReduction.T31h.axiomPerronStmt_of_pow_rate
#print axioms Goldbach.TypeIReduction.T31h.axiomPerronStmt_of_circleD31DiffPow
#print axioms Goldbach.TypeIReduction.T31h.paperPerron_of_axiomPerronStmt
-- (`Vmin_31_perron_axiom` removed.)
#print axioms Goldbach.TypeIReduction.T31h.axiomPerronStmt_of_smoothLayer_o
#print axioms Goldbach.TypeIReduction.T31h.axiomPerronStmt_of_named_gaps
#print axioms Goldbach.TypeIReduction.T31h.V31_sub_R1_o_of_pole_and_smooth
#print axioms Goldbach.TypeIReduction.T31h.axiomPerronStmt_of_any_route
#print axioms Goldbach.TypeIReduction.T31h.circleIntegral_sub_zpow_neg_two_eq_zero
#print axioms Goldbach.TypeIReduction.T31h.circleIntegral_sub_inv_eq_two_pi_I
#print axioms Goldbach.TypeIReduction.T31h.circleIntegral_mul_sub_inv_eq_zero
#print axioms Goldbach.TypeIReduction.T31h.circleIntegral_D31_eq_zero
#print axioms Goldbach.TypeIReduction.T31h.circleIntegral_D31_sub_mul_sub_inv_eq
#print axioms Goldbach.TypeIReduction.T31h.norm_two_pi_I_mul_le_of_pole_circle_bound
#print axioms Goldbach.TypeIReduction.T31h.circleIntegral_sub_mul_sub_inv_eq_of_holo
#print axioms Goldbach.TypeIReduction.T31h.circleIntegral_const_mul_sub_zpow_neg_two_eq_zero
#print axioms Goldbach.TypeIReduction.T31h.circleIntegral_tildeD31_eq_neg_two_pi_I_mul_res31Two
#print axioms Goldbach.TypeIReduction.T31h.div_mul_sub_pow_two_eq_mul_zpow_neg_two
#print axioms Goldbach.TypeIReduction.T31h.sub_ne_zero_of_mem_ball_of_mem_sphere
#print axioms Goldbach.TypeIReduction.T31h.res31Two
#print axioms Goldbach.TypeIReduction.T31h.tildeD31Hol2
#print axioms Goldbach.TypeIReduction.T31h.tildeD31_eq_tildeD31Hol2_sub
#print axioms Goldbach.TypeIReduction.T31h.tildeD31Hol2_eq_rest
#print axioms Goldbach.TypeIReduction.T31h.differentiableAt_tildeD31Hol2
#print axioms Goldbach.TypeIReduction.T31h.circleIntegral_tildeD31_eq_neg_two_pi_I_mul_res31Two_of_poles_outside
#print axioms Goldbach.TypeIReduction.T31h.continuousOn_tildeD31Hol2
#print axioms Goldbach.TypeIReduction.T31h.circleIntegrable_tildeD31_of_poles_outside
#print axioms Goldbach.TypeIReduction.T31h.circleIntegrable_tildeD31Hol2
#print axioms Goldbach.TypeIReduction.T31h.circleIntegrable_res31Two_mul_sub_inv
#print axioms Goldbach.TypeIReduction.T31h.circleIntegrable_tildeD31Hol2_dbl
#print axioms Goldbach.TypeIReduction.T31h.norm_res31Two_le_of_pole_circle_bound
#print axioms Goldbach.TypeIReduction.T31h.circleIntegrable_mul_sub_inv
#print axioms Goldbach.TypeIReduction.T31h.circleIntegrable_mul_sub_zpow_neg_two
#print axioms Goldbach.TypeIReduction.T31h.circleIntegral_finset_sum_mul_sub_inv
#print axioms Goldbach.TypeIReduction.T31h.circleIntegral_finset_sum_mul_sub_zpow_neg_two_eq_zero
#print axioms Goldbach.TypeIReduction.T31h.div_pow_two_eq_mul_zpow_neg_two
#print axioms Goldbach.TypeIReduction.T31h.princTwo31
#print axioms Goldbach.TypeIReduction.T31h.princOne31
#print axioms Goldbach.TypeIReduction.T31h.princRho31
#print axioms Goldbach.TypeIReduction.T31h.princRho031
#print axioms Goldbach.TypeIReduction.T31h.princDbl31
#print axioms Goldbach.TypeIReduction.T31h.tildeD31_eq_princ_parts
#print axioms Goldbach.TypeIReduction.T31h.circleIntegral_sum_five
#print axioms Goldbach.TypeIReduction.T31h.circleIntegrable_princRho31
#print axioms Goldbach.TypeIReduction.T31h.circleIntegrable_princRho031
#print axioms Goldbach.TypeIReduction.T31h.circleIntegral_princDbl31_eq_zero
#print axioms Goldbach.TypeIReduction.T31h.resSumTilde31
#print axioms Goldbach.TypeIReduction.T31h.circleIntegral_tildeD31_eq_two_pi_I_mul_resSumTilde31
#print axioms Goldbach.TypeIReduction.T31h.norm_two_pi_I_eq
#print axioms Goldbach.TypeIReduction.T31h.circleIntegrable_tildeD31_of_poles_inside
#print axioms Goldbach.TypeIReduction.T31h.norm_resSumTilde31_le_of_pole_circle_bound
#print axioms Goldbach.TypeIReduction.T31h.resCoef31
#print axioms Goldbach.TypeIReduction.T31h.princRho31_eq_sum_resCoef31
#print axioms Goldbach.TypeIReduction.T31h.R1_eq_sum_resCoef31_phi
#print axioms Goldbach.TypeIReduction.T31h.circleIntegral_tildeD31_independent_of_radius
#print axioms Goldbach.TypeIReduction.T31h.resSumTilde31_eq_zero_of_decaying_circle_error
#print axioms Goldbach.TypeIReduction.T31h.g0_eq_of_resSumTilde31_eq_zero
#print axioms Goldbach.TypeIReduction.T31h.circleIntegral_tildeD31_eq_zero_of_resSum_eq_zero
#print axioms Goldbach.TypeIReduction.T31h.resSumTilde31_eq_zero_of_quad_decay
-- §2zZU
#print axioms Goldbach.TypeIReduction.T31h.rectEdgesIntegrable.add
#print axioms Goldbach.TypeIReduction.T31h.rectEdgesIntegrable.sum
#print axioms Goldbach.TypeIReduction.T31h.rectBoundary_add'
#print axioms Goldbach.TypeIReduction.T31h.rectBoundary_sum_five
#print axioms Goldbach.TypeIReduction.T31h.rectBoundary_mul_inv_sub_eq_two_pi_I
#print axioms Goldbach.TypeIReduction.T31h.rectBoundary_mul_inv_sub_zpow_neg_two_eq_zero
#print axioms Goldbach.TypeIReduction.T31h.rectBoundary_princTwo31_eq
#print axioms Goldbach.TypeIReduction.T31h.rectBoundary_princOne31_eq
#print axioms Goldbach.TypeIReduction.T31h.two_pi_I_mul_resSumTilde31_eq


#print axioms Goldbach.TypeIReduction.T31h.intervalIntegrable_mul_inv_sub_comp
#print axioms Goldbach.TypeIReduction.T31h.intervalIntegrable_mul_inv_sub_comp_two
#print axioms Goldbach.TypeIReduction.T31h.rectEdgesIntegrable_mul_inv_sub
#print axioms Goldbach.TypeIReduction.T31h.rectEdgesIntegrable_mul_inv_sub_two
#print axioms Goldbach.TypeIReduction.T31h.rectBoundary_finset_sum_mul_inv
#print axioms Goldbach.TypeIReduction.T31h.rectBoundary_princRho31_eq
#print axioms Goldbach.TypeIReduction.T31h.rectBoundary_princRho031_eq
#print axioms Goldbach.TypeIReduction.T31h.rectBoundary_princDbl31_eq_zero
#print axioms Goldbach.TypeIReduction.T31h.rectBoundary_tildeD31_eq_two_pi_I_mul_resSumTilde31
#print axioms Goldbach.TypeIReduction.T31h.rectBoundary_tildeD31_independent_of_rect
#print axioms Goldbach.TypeIReduction.T31h.rectBoundary_tildeD31_sub_eq_zero_of_two_rects
#print axioms Goldbach.TypeIReduction.T31h.rectStrictsPoles31.elim
#print axioms Goldbach.TypeIReduction.T31h.rectBoundary_tildeD31_mulPhi_eq_two_pi_I
#print axioms Goldbach.TypeIReduction.T31h.rectBoundary_tildeD31_mulPhi_independent_of_rect
#print axioms Goldbach.TypeIReduction.T31h.rectBoundary_tildeD31_mulPhi_sub_eq_zero_of_two_rects
#print axioms Goldbach.TypeIReduction.T31h.typeI_perronRectInversion_o_independent_of_rect
#print axioms Goldbach.TypeIReduction.T31h.typeI_perronRectInversion_o_eq_residueForm
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_perron_of_residueFormGap
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_target_of_residueFormGap
#print axioms Goldbach.TypeIReduction.T31h.im_zetaZeros_bounded
#print axioms Goldbach.TypeIReduction.T31h.rectStrictsPoles31_witness
#print axioms Goldbach.TypeIReduction.T31h.rectBoundary_tildeD31_mulPhi_eq_two_pi_I_witness
#print axioms Goldbach.TypeIReduction.T31h.rectBoundary_tildeD31_mulPhi_independent_of_rect_witness
#print axioms Goldbach.TypeIReduction.T31h.typeI_perronRectInversion_o_eq_residueForm_witness
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_perron_of_residueFormGap_witness
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_target_of_residueFormGap_witness
#print axioms Goldbach.TypeIReduction.T31h.rectBoundary_tildeD31_eq_two_pi_I_mul_resSumTilde31_witness
#print axioms Goldbach.TypeIReduction.T31h.typeI_perronRectInversion_o_iff_paperPerron_witness
#print axioms Goldbach.TypeIReduction.T31h.typeI_residueGap_iff_Vmin_31_perron_o
#print axioms Goldbach.TypeIReduction.T31h.typeI_residueGap_iff_Vmin_31_perron_o_witness
#print axioms Goldbach.TypeIReduction.T31h.typeI_residueGap_iff_paperPerron_o
#print axioms Goldbach.TypeIReduction.T31h.typeI_majorArcResidueGap_o
#print axioms Goldbach.TypeIReduction.T31h.typeI_majorArcResidueGap_o_iff_Vmin_31_perron_conclusion
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_perron_of_majorArcResidueGap
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_target_of_majorArcResidueGap
#print axioms Goldbach.TypeIReduction.T31h.majorArcResidueGap_of_Vmin_31_perron
#print axioms Goldbach.TypeIReduction.T31h.typeI_majorArcResidueGap_o_eq_spectralForm
#print axioms Goldbach.TypeIReduction.T31h.typeI_majorArcResidueGap_o_eq_convForm
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_target_of_convGapForm
#print axioms Goldbach.TypeIReduction.T31h.typeI_convForm_iff_spectralForm
#print axioms Goldbach.TypeIReduction.T31h.rectStrictsPoles31_of
#print axioms Goldbach.TypeIReduction.T31h.rectStrictsPoles31_mono
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_perron_of_majorArcResidueGap_of
#print axioms Goldbach.TypeIReduction.T31h.perronRectInversion_of_majorArcResidueGap
#print axioms Goldbach.TypeIReduction.T31h.paperPerron_of_majorArcResidueGap
#print axioms Goldbach.TypeIReduction.T31h.d31ArithMainTerm_o_of_majorArcResidueGap
#print axioms Goldbach.TypeIReduction.T31h.typeI_majorArcResidueGap_o_iff_paperPerron_o
#print axioms Goldbach.TypeIReduction.T31h.majorArcResidueGap_of_rectInversion
#print axioms Goldbach.TypeIReduction.T31h.majorArcResidueGap_of_arith_o
#print axioms Goldbach.TypeIReduction.T31h.majorArcResidueGap_of_exists_circleD31DiffPow
#print axioms Goldbach.TypeIReduction.T31h.o_div_of_norm_le
#print axioms Goldbach.TypeIReduction.T31h.o_div_add
#print axioms Goldbach.TypeIReduction.T31h.o_div_sub
#print axioms Goldbach.TypeIReduction.T31h.residueTriple_sub_R1_o
#print axioms Goldbach.TypeIReduction.T31h.residueTriple_o_of_NL
#print axioms Goldbach.TypeIReduction.T31h.R1_o_of_NL
#print axioms Goldbach.TypeIReduction.T31h.typeI_majorArcResidueGap_o_iff_Vmin_31_target
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_conclusion_of_target
#print axioms Goldbach.TypeIReduction.T31h.pow_rate_tendsto_of_delta
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_perron_of_pow_rate_of_delta
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_perron_of_paperLineD31DiffPow_gt5
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_perron_of_circleD31DiffPow_of_delta
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_perron_of_exists_circleD31DiffPow_gt5
#print axioms Goldbach.TypeIReduction.T31h.eventually_paramP_le_rpow
#print axioms Goldbach.TypeIReduction.T31h.pow_rate_tendsto_of_delta_pow
#print axioms Goldbach.TypeIReduction.T31h.pow_rate_tendsto_of_delta_pow_of_height
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_perron_of_pow_rate_of_delta_pow
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_perron_of_paperLineD31DiffPow_gt4
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_perron_of_circleD31DiffPow_of_delta_pow
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_perron_of_exists_circleD31DiffPow_gt4
#print axioms Goldbach.TypeIReduction.T31h.axiomPerronStmt_of_exists_circleD31DiffPow_gt4
#print axioms Goldbach.TypeIReduction.T31h.axiomPerronStmt_of_any_route_gt4
#print axioms Goldbach.TypeIReduction.T31h.axiomPerronStmt_of_any_route_gt4_of_any_route
#print axioms Goldbach.TypeIReduction.T31h.norm_centeredPerronErrorPaperSingle_le_of_height
#print axioms Goldbach.TypeIReduction.T31h.errorPaperVertSingleAt_of_paperLineD31Diff_of_height
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_perron_of_paperLineD31Diff_of_height
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_perron_of_pow_rate_of_delta_pow_of_height
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_perron_of_circleD31DiffPow_of_delta_pow_of_height
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_perron_of_paperLineD31DiffPow_gt2
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_perron_of_exists_circleD31DiffPow_gt2
#print axioms Goldbach.TypeIReduction.T31h.axiomPerronStmt_of_exists_circleD31DiffPow_gt2
#print axioms Goldbach.TypeIReduction.T31h.axiomPerronStmt_of_any_route_gt2
#print axioms Goldbach.TypeIReduction.T31h.axiomPerronStmt_of_any_route_gt2_of_any_route_gt4

#print axioms Goldbach.TypeIReduction.T31h.D31_eq_sum_convDiag
#print axioms Goldbach.TypeIReduction.T31h.D31_apply_eq
#print axioms Goldbach.TypeIReduction.T31h.norm_tildeD31_tendsto_atImTop
#print axioms Goldbach.TypeIReduction.T31h.norm_D31_paperLine_le_pow_add_eps_atImTop
#print axioms Goldbach.TypeIReduction.T31h.eventually_norm_D31_paperLine_le_pow_of_paperLine
#print axioms Goldbach.TypeIReduction.T31h.norm_mean_exp_le
#print axioms Goldbach.TypeIReduction.T31h.tendsto_mean_exp_zero

#print axioms Goldbach.TypeIReduction.T31h.eventually_VminComp_eq_kSumConvDiag
#print axioms Goldbach.TypeIReduction.T31h.Vmin_31_perron_iff_kSumConvDiag_o
#print axioms Goldbach.TypeIReduction.T31h.kSumConvDiag_eq_pole_add_smooth_add_R1
#print axioms Goldbach.TypeIReduction.T31h.kSumConvDiag_o_of_smoothLayer_o
#print axioms Goldbach.TypeIReduction.T31h.smoothLayer_o_of_kSumConvDiag_o
#print axioms Goldbach.TypeIReduction.T31h.smoothLayer_o_iff_kSumConvDiag_o
#print axioms Goldbach.TypeIReduction.T31h.kSumConvDiag_o_of_prop184b_smoothLayer_paper

#print axioms Goldbach.TypeIReduction.T31h.convDiag_eq_sum_fiber
#print axioms Goldbach.TypeIReduction.T31h.convDiag_eq_sum_de
#print axioms Goldbach.TypeIReduction.T31h.convDiag_N_eq_sum_de
#print axioms Goldbach.TypeIReduction.T31h.kSumConvDiag_eq_sum_de

#print axioms Goldbach.TypeIReduction.T31h.convDiag_N_eq_sum_mu_lambdaGtV

#print axioms Goldbach.TypeIReduction.T31h.mu_floor_tail_eq
#print axioms Goldbach.TypeIReduction.T31h.mu_floor_tail_bound
#print axioms Goldbach.TypeIReduction.T31h.muFloorTail_bound

#print axioms Goldbach.TypeIReduction.T31h.eventually_ceil_vaughanU_le_N
#print axioms Goldbach.TypeIReduction.T31h.tendsto_logN_mul_M1U
#print axioms Goldbach.TypeIReduction.T31h.tendsto_logN_mul_ceil_div_N
#print axioms Goldbach.TypeIReduction.T31h.muFloorTail_o_div_NL

#print axioms Goldbach.TypeIReduction.T31h.convDiag_N_eq_sum_mu_gNFiber
#print axioms Goldbach.TypeIReduction.T31h.convDiag_N_eq_c_mul_muFloor_add_err
#print axioms Goldbach.TypeIReduction.T31h.norm_convDiag_N_le_c_mul_muFloor_add_err
#print axioms Goldbach.TypeIReduction.T31h.gNFiberErr_o
#print axioms Goldbach.TypeIReduction.T31h.eventually_sum_Lambda3_add_M1U_N_log_O_N
#print axioms Goldbach.TypeIReduction.T31h.eventually_sum_Lambda3_add_M1U_X_log_O_X
#print axioms Goldbach.TypeIReduction.T31h.L3t_eq_abel_sum
#print axioms Goldbach.TypeIReduction.T31h.eventually_norm_L3t_le_div_t
#print axioms Goldbach.TypeIReduction.T31h.vaughanLambda3_eq_zero_of_le_sq
#print axioms Goldbach.TypeIReduction.T31h.norm_E1t_le_div_t
#print axioms Goldbach.TypeIReduction.T31h.eventually_norm_E1t_mul_L3t_le_div_t_sq
#print axioms Goldbach.TypeIReduction.T31h.eventually_norm_L3t_le_exp_of_ge_one
#print axioms Goldbach.TypeIReduction.T31h.eventually_norm_E1t_mul_L3t_le_exp_of_ge_one
