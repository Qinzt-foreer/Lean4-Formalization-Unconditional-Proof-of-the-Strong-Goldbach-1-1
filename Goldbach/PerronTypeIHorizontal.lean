/-
Copyright 2026 QIN Zhi Tao. Released under the Apache License 2.0.
(https://www.apache.org/licenses/LICENSE-2.0) -/
import Goldbach.PerronTypeIEnvelope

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

`Vmin_31_perron_axiom` 仍是公理：本模块只补上"围道移动"里的解析一侧，
算术一侧（§2m/§2n 的 `Λ₃` 质量/第二矩）不受影响。 -/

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

把 §2hh 的 `1/(|T| − 26)` 与 Lemma 19.1 的 `‖Φ(s)‖ ≤ (2N)^{Re s − 1} Σ|κ|` 相乘，得到
§2gg20b 所需的逐点界 `B N`（`horizSegProdBound`）。于是围道移动的水平段 `L¹` 缺口
只剩**一条显式的实数列渐近** `horizSegProdBound N · logL/(2L) = o(N/L)`。 -/

/-- `B N`：水平段上乘积 `‖tildeD31 N s‖·‖residuePhi N s‖` 的逐点上界。 -/
noncomputable def horizSegProdBound (N : ℕ) : ℝ :=
  tildeD31BoxBound N / ((N : ℝ) * logN N - 26)
    * ((2 * (N : ℝ)) ^ (perronC N - 1) * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)

/-- `x ↦ x · log x` 递增且 `16 · log 16 > 27`，故 `N ≥ 16` 时 `27 ≤ N · logN N`
    （§2hh 的衰减需要 `|T| ≥ 27`，而这里 `T = N · logN N`）。 -/
private lemma eventually_27_le_mul_logN :
    ∀ᶠ (N : ℕ) in atTop, (27 : ℝ) ≤ (N : ℝ) * logN N := by
  have hlog16 : Real.log (16 : ℝ) = 4 * Real.log (2 : ℝ) := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow] <;> norm_num
  have h16 : (27 : ℝ) ≤ (16 : ℝ) * Real.log (16 : ℝ) := by
    have := Real.log_two_gt_d9
    linarith [hlog16]
  filter_upwards [eventually_ge_atTop 16] with N hN
  have hNle : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog : Real.log (16 : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by linarith) hNle
  have hL1 : (0 : ℝ) ≤ Real.log (16 : ℝ) := by
    rw [hlog16]; linarith [Real.log_two_gt_d9]
  have hmon : (16 : ℝ) * Real.log (16 : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) :=
    mul_le_mul hNle hlog hL1 (by positivity)
  simpa [logN] using le_trans h16 hmon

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

/-- 水平段上 `Φ` 的 Lemma 19.1 界（strip 内 `Re s ≤ perronC N`）。 -/
private lemma norm_residuePhi_le_horiz {N : ℕ} (hN : 3 ≤ N) {x T : ℝ}
    (hx : x ∈ Set.Icc (T31g.perronChalf N) (perronC N)) :
    ‖residuePhi N (x + (T : ℂ) * I)‖
      ≤ (2 * (N : ℝ)) ^ (perronC N - 1) * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| := by
  classical
  obtain ⟨hx1, hx2⟩ := strip_re_bounds hN hx
  have hre : (x + (T : ℂ) * I).re = x := by
    simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
  have hsum : 0 ≤ ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| :=
    Finset.sum_nonneg fun k _ => abs_nonneg _
  have hbase : (1 : ℝ) ≤ 2 * (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    linarith
  have hrpow : (2 * (N : ℝ)) ^ (x - 1) ≤ (2 * (N : ℝ)) ^ (perronC N - 1) :=
    Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
  have h1 := residuePhi_norm_le N (x + (T : ℂ) * I) (by rw [hre]; exact hx1)
  rw [hre] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hrpow hsum)

/-- **上水平段逐点界**：`‖tildeD31 N (x + (N·logN N)·I)‖ · ‖residuePhi N …‖ ≤ B N`。 -/
theorem tildeD31_mul_residuePhi_norm_le_horiz_upper {N : ℕ} (hN : 3 ≤ N)
    (hT : (27 : ℝ) ≤ (N : ℝ) * logN N) {x : ℝ}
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
    simpa [abs_of_nonneg (le_of_lt hL)] using this
  have hΦ : ‖residuePhi N (x + (((N : ℝ) * logN N) : ℂ) * I)‖
      ≤ (2 * (N : ℝ)) ^ (perronC N - 1) * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| := by
    simpa using norm_residuePhi_le_horiz hN (T := (N : ℝ) * logN N) hx
  refine mul_le_mul hD hΦ (norm_nonneg _)
    (div_nonneg (tildeD31BoxBound_nonneg N hL) hd.le)

/-- **下水平段逐点界**：高度 `−(N·logN N)`。§2hh 的界只依赖 `|T|`，故逐字镜像。 -/
theorem tildeD31_mul_residuePhi_norm_le_horiz_lower {N : ℕ} (hN : 3 ≤ N)
    (hT : (27 : ℝ) ≤ (N : ℝ) * logN N) {x : ℝ}
    (hx : x ∈ Set.Icc (T31g.perronChalf N) (perronC N)) :
    ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖
      * ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖ ≤ horizSegProdBound N := by
  classical
  have hL : (0 : ℝ) < logN N := logN_pos N (by omega : 1 < N)
  have hpos : (0 : ℝ) ≤ (N : ℝ) * logN N := by positivity
  have hd : (0 : ℝ) < (N : ℝ) * logN N - 26 := by linarith
  have hD : ‖tildeD31 N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖
      ≤ tildeD31BoxBound N / ((N : ℝ) * logN N - 26) := by
    have h := tildeD31_norm_le_box_div_horiz (N := N) (hN := by omega)
      (x := x) (T := -((N : ℝ) * logN N))
      (hT := by rw [abs_neg, abs_of_nonneg hpos]; exact hT)
    have hden : |-((N : ℝ) * logN N)| - 26 = (N : ℝ) * logN N - 26 := by
      rw [abs_neg, abs_of_nonneg hpos]
    rw [hden] at h
    simpa using h
  have hΦ : ‖residuePhi N (x + (-((N : ℝ) * logN N) : ℂ) * I)‖
      ≤ (2 * (N : ℝ)) ^ (perronC N - 1) * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| := by
    simpa using norm_residuePhi_le_horiz hN (T := -((N : ℝ) * logN N)) hx
  refine mul_le_mul hD hΦ (norm_nonneg _)
    (div_nonneg (tildeD31BoxBound_nonneg N hL) hd.le)

/-- **§2hh2 落点**：§2gg20b 的两条逐点假设已由 §2hh + Lemma 19.1 无条件满足，故围道移动的
    水平段 `L¹` 缺口等价于**一条显式实数列渐近** `horizSegProdBound N · logL/(2L) = o(N/L)`。
    这是把解析一侧的不确定性压缩到最后一步：该式只含 `paramP`、`logN`、`M1U`、`kappa`、
    `zetaZeroMult`、以及仓库的三个 `opaque` 常数，没有任何 `Prop` 侧假设。 -/
theorem perronHSegL1_seq_o_of_horizSegProdBound_o
    (hB : Tendsto (fun N : ℕ => horizSegProdBound N
        * (Real.log (logN N) / (2 * logN N)) / ((N : ℝ) / logN N)) atTop (nhds 0)) :
    T31g.perronHSegL1_seq_o T31g.perronChalf :=
  T31g.perronHSegL1_seq_o_of_eventually_pointwise_bound hB
    ((eventually_27_le_mul_logN.and (eventually_ge_atTop 16)).mono fun N hN =>
      fun x hx => tildeD31_mul_residuePhi_norm_le_horiz_upper
        (by omega : 3 ≤ N) hN.1 hx)
    ((eventually_27_le_mul_logN.and (eventually_ge_atTop 16)).mono fun N hN =>
      fun x hx => tildeD31_mul_residuePhi_norm_le_horiz_lower
        (by omega : 3 ≤ N) hN.1 hx)

end Goldbach.TypeIReduction.T31h
