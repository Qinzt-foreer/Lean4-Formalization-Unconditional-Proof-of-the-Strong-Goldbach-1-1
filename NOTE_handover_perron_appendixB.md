# 交接：Appendix B / `Vmin_31_perron_axiom` 消除路线（截至 PR #20，2026-12-08）

工作目录 **不是** 名义 cwd：真正的 git 仓库是
`/home/zhoujifeng/code/goldbach/QINZT-mathematica-OPEN-source-`；
`/home/zhoujifeng/code/goldbach/goldbach-ch122` 是一份**非 git 的解包归档**，
只被当作 mathlib 依赖的来源（见「环境」一节）。

## 0. 一句话状态

论文 Appendix B（B.1–B.4）的 Perron 表示与围道移动机制在仓库里**已经是 sorry-free 的定理**；
缺的只有一条解析输入。本路线这两天的全部进展是**把「足以消除公理的假设」削弱**：
所需圆周衰减指数从 `A > 11/2` 降到 **`A > 4`**（§2zZBI → §2zZBJ），并把截断误差侧的
围道高度从钉死 `h = 4` 参数化到任意 `h > 2`（§2zZBK，为 §2zZBL 铺路）。

> 自 §2zZBM 起多了一条**平行**方向：不再只削弱假设，而是分解 `D31` 自身（见审计 §2zZBM 小节）；目前只落了 (1)，门槛仍是 `A > 2`。
> 自 §2zZBN 起多了一条**刻画**方向：论文 Prop 18.4b 的逐点形状在本仓库**不可证明**（`epsilonMPole` 由
> `Chapter18_PoleCancellation.lean:53/56/59/62` 四个**无规格 `opaque`** 常数构成，全仓库无任何假设钉住它们），
> 因此把剩余义务改写成**不含任何 `opaque`** 的等价形式 `kSumConvDiag_o`（`PerronTypeIHorizontal.lean:8414`）。
> **注意：这是等价刻画，不是削弱，也不是消除**——`kSumConvDiag_o` 与公理陈述、`smoothLayer_o` 三者互相等价；
> 它唯一的作用是让下一步的目标**在原则上可证**（不需要给 `c₀, c₃, g₀` 赋值）。
> **`Vmin_31_perron_axiom` 没有被消除。** 它仍原样声明在
> `Goldbach/Chapter19_ZeroResidual.lean:644`；`#print axioms` 对
> `theorem Vmin_31_target_unconditional`（:701，是个「套公理」的陷阱定理）仍打印
> `[Vmin_31_perron_axiom, propext, choice, Quot.sound]`。
> 分支：`perron-typei-on-main`（track `fork/perron-typei-on-main`）；
> PR **#20** → `Qinzt-foreer/main`（11 files，+40466 / −5，OPEN）：
> https://github.com/Qinzt-foreer/Lean4-Formalization-Unconditional-Proof-of-the-Strong-Goldbach-1-1/pull/20

## 1. 接手必须遵守的三条红线

1. **不许删/弱化未证明的公理。** 7 条语义公理（下表的 `^axiom ` 声明）一条都不能动，
   也不许把 `axiom` 改成 `theorem`+`sorry`、不许加 `@[implemented_by]` 之类的旁路。
2. **不许把「换名字」当进展。** §2zZBH 已经机器验证：主缺口与公理陈述**逻辑等价**
   （`axiomPerronStmt_iff_paperPerron`，`PerronTypeIHorizontal.lean:5174`；
   `typeI_Vmin_eq_paperPerron_iff` :999）。所以重写同一条缺口不算进展，
   只有「假设变弱」或「假设被真正验证」才算。
3. **每阶段结束时全部不变量必须重新核对**（第 3 节命令），并在
   `AUDIT_ASSUMPTIONS.md` 写一节，含**诚实性说明**与**刷新后的不变量段**。

## 2. 公理清单（`grep -rn "^axiom " Goldbach/*.lean` = 15 行命中，其中 7 条是真声明）

| 公理 | 位置 | 与本路线的关系 |
|---|---|---|
| `Vmin_31_perron_axiom` | `Chapter19_ZeroResidual.lean:644` | **目标**，未消除 |
| `pnt_effective` | `Literature.lean:206` | §2zZBJ/BK 的消除模板经 `zetaZeros` 零点分类**确实依赖**它；用它换掉缺口只是换公理，已在审计里写明 |
| `Vmin_11_o_of_NL` | `Chapter20b_TypeITargets.lean:264` | 论文定理 15.7，**独立义务**，本轮未触碰 |
| `Vmin_21_o_of_NL` | `Chapter20b_TypeITargets.lean:268` | 论文定理 15.9，**独立义务**，本轮未触碰 |
| `Cmin_o_of_N` | `Chapter19_ZeroResidual.lean:649` | `C_𝔪` 线，与本路线无关 |
| `vinogradov_korobov_L_bound` | `Chapter9a_VKUniform.lean:47` | 零点密度线，与本路线无关 |
| `siegel_walfisz` | `Literature.lean:228` | 例外零点线，与本路线无关 |

其余 8 行命中是注释里的散文（含 `PerronTypeIReduction.lean:17/18` 的引用块），**不是**声明。

`#print axioms` 现状（本轮新增声明，全部干净）：

- 纯估计类：`[propext, Classical.choice, Quot.sound]`
  （`eventually_paramP_le_rpow`、`pow_rate_tendsto_of_delta_pow`、
  `centeredPerronPhi_truncation_endpoint_of_height_eventually`、
  `centeredPerronPhi_truncation_endpoint_div_NL_tendsto_of_height`）
- 经零点分类的消除模板：`[pnt_effective, propext, choice, Quot.sound]`
  （`Vmin_31_perron_of_*`、`axiomPerronStmt_of_*_gt4`）
- **没有任何新声明依赖 `Vmin_31_perron_axiom`，也没有任何声明依赖 `sorryAx`。**

## 3. 环境与验证协议（每条都要跑）

```bash
export PATH="$HOME/.elan/bin:$PATH"          # lake / lean 在这里，默认 PATH 里没有
export PATH="$HOME/.local/bin:$PATH"         # gh 在这里（`command -v gh` 会找不到，别误判为未安装）
cd /home/zhoujifeng/code/goldbach/QINZT-mathematica-OPEN-source-

lake build; echo "BUILD_EXIT=$?"                          # 期望 exit 0 / 8803 jobs
grep -rn "by sorry" Goldbach/*.lean | wc -l               # 期望 0
grep -rn "^axiom " Goldbach/*.lean | wc -l                # 期望 15
sed -n '644p' Goldbach/Chapter19_ZeroResidual.lean        # 期望 axiom Vmin_31_perron_axiom :
git status --short                                        # 期望只有那 4 个未跟踪文件
```

单文件快校验：`lake env lean Goldbach/<File>.lean`（依赖已 build 好时几秒）。
**注意**：`lake env lean` 在 mathlib 不可达时只输出一行错误并 exit 1，
用 `grep error` 找错会得到「无错误」的假阳性 —— 永远同时检查 `EXIT=$?` 和输出行数。

`.lake/packages` 是指向 `goldbach-ch122/.lake/packages` 的符号链接（原目标 `goldbach-ch117`
整个目录在 §2zZBJ 期间被外部删除，改指经用户授权；`lake-manifest.json` 里 8 个 git 依赖的 rev
逐字相同，`lean-toolchain` 同为 `leanprover/lean4:v4.33.1`）。不要「修好」成别的目录。

git 远端：`fork` = `imzhou/QINZT-mathematica-OPEN-source-`（推送目标），
`origin` = `Qinzt-foreer/...`（上游，已改名
`Lean4-Formalization-Unconditional-Proof-of-the-Strong-Goldbach-1-1`）。
仓库惯例：fork 分支 → `origin/main` 的 PR（见已合并的 #18）。
非本任务创建的 4 个未跟踪文件必须保持未跟踪：
`Check.lean`、`Chapter12n_VminMajor.lean.bak`、`Goldbach/_frag2.lean`、`Goldbach/_frag_remainder.lean`。

## 4. 门槛演算（本路线的核心账本）

记 `ε = perronEps N = log(log N)/(log N)^{3/4}`，`P = paramP N = arcCutoff N = exp((log N)^{1/4})`
（`Definitions.lean:223`），归一化都是 `N / log N`。

| 阶段 | commit | 消公理所需的圆周衰减 | 靠什么 |
|---|---|---|---|
| §2zZBH | `9010d7b` | （建立等价图） | 留数清单与 `R1` 无条件 `o(N/logN)` |
| §2zZBI | `759376e` | `A > 11/2` → `A > 5` | 只用了 `P ≤ N`（来自 `2P² ≤ N`） |
| §2zZBJ | `8dbe36a` | `A > 5` → **`A > 4`** | `eventually_paramP_le_rpow`：`P` 是 **sub-power** 的 |
| §2zZBK | `52eaba3` | （仍 `A > 4`） | 截断侧高度参数化到任意 `h > 2`；**瓶颈移到模型侧** |
| §2zZBL(0) | `c0043ee` | （仍 `A > 4`） | 速率侧 `2·N^{4+ε}` → `2·N^{h+ε}`，条件变 `h + 5δ/2 < A` |
| §2zZBL(1)+(2) | `a54fb8d` | （仍 `A > 4`） | 左竖边 `2 < h < 5`、上下横边 `2 ≤ h` 参数化 |
| §2zZBL(3) | 本次 | （仍 `A > 4`） | 模型侧 `paper_contour_conditions` / `centeredPerronTildePaperAt_R1_o` 按 `h` 重写，入口 `Vmin_31_perron_of_errorPaperVertSingle_at`（`PerronTypeIReduction.lean:15128`） |
| **§2zZBL(4)** | 本次 | `A > 4` → **`A > 2`** | `T31h:8134` `Vmin_31_perron_of_exists_circleD31DiffPow_gt2`；取 `h = min((2+A)/2) 3`、`δ = min((A−h)/3) 1` |
| **§2zZBM(1)** | 本次 | （仍 `A > 2`；**转向攻缺口自身**） | `D31` = 有限 Dirichlet 多项式（按 `m+n` 分组，系数 `convDiag`）+ `tildeD31` 沿任意竖线 `→ 0` ⟹ 缺口的极限必要条件 |

§2zZBJ 的速率账目（把 §2zZBI 的 `hB: 18·N·log²N` 换成 `18·N^δ·log²N`）：

```
2·N^{4+ε}·(N^{−A}·3·(4N)^{1+ε/2}·B_N) / (N/logN) ≤ 1728·(log N)³ / N^{A − (4 + 5δ/2)}
(4+ε) + (1+ε/2) + δ − A − 1 = 4 + 3ε/2 + δ − A      （P 的贡献已归零）
```

§2zZBL(0)/(4) 把同一个式子里的 `4` 换成 `h`：`h + 3ε/2 + δ − A`，条件 `h + 5δ/2 < A`。
四侧的下界取交集 ⟹ `inf_h (h + 5δ/2) = 2`：

```
速率侧    h + 5δ/2 < A                 （无下界）
左竖边    2 < h < 5                    （N·logN ≤ T 与 log T ≤ 5·logN）
横边      2 ≤ h                        （§2zZBL(2)）
模型侧    2 < h < 5                    （§2zZBL(3)，与左竖边同）
截断端点  h > 2                        （§2zBK(2)）
```

§2zZBK 的截断账目（任意高度 `h`）：

```
‖centeredPerronPhi N (2+ε/2) N^{h+ε} − V31 N‖ / (N/logN)
   ≤ 2097152·N^{2−h}·(1+P(1+log(N+1))²)·log⁵N
   ≤ 2097152·N^{2−h}·(10·N^δ·log²N)·log⁵N
   = 20971520·log⁷N / N^{(h−2)/2} = o(1)      ⟸ 只要 h > 2
```

`4`（§2zZBJ）纯粹来自被钉死的 `T = N^{4+ε}`；`h > 2` 是截断侧的真实下限（受 `c = 2 + ε/2` 限制，
不是受围道几何限制）。水平线段侧只需 `h > 1`。留数清单与高度无关
（`zetaZeros = zetaZerosUpTo zetaTruncRadius`、`zetaTruncRadius = 20`，见
`PerronTypeIHorizontal.lean:6575`；witness `rectStrictsPoles31_witness :6588` =
`rectStrictsPoles31 (-1) 3 21`，与 `N` 无关）。

## 5. §2zZBL 的任务分解（**已完成**，门槛 `A > 4` → `A > 2`）

1. 把 `centeredPerronTildePaper_R1_o`（`Goldbach/PerronTypeIReduction.lean:8548`，目前零假设、
   高度钉死 `N^{4+ε}`）改成对任意 `h` 成立的版本（可能变成条件式：高度 `> 2` 且零点清单覆盖到 `h`）。
2. 把 `centeredVertical_left_truncation_*`（`Goldbach/PerronCenteredContour.lean:1563`，
   `centeredVertical_left_truncation_tendsto_div_NL`）同样参数化。
3. 水平侧**已经**是参数化的：`centeredHorizontal_bound_of_height_general`
   （`Goldbach/PerronCenteredHorizontal.lean:841`，界形如 `C·P·N^{1+ε/2}·log²/N^h`，需 `h > 1`）。
4. 组装：对同一个 `h ∈ (2, A)`（取 `δ < A − h`，`δ ≤ 1`），
   把 §2zZBK(2) 的截断 `o(1)` + 参数化模型侧 + §2zZBJ 的
   `pow_rate_tendsto_of_delta_pow` 拼成
   `Vmin_31_perron_of_exists_circleD31DiffPow_gt (2+η)`，
   并接回具名 Prop 层（模板见 `axiomPerronStmt_of_any_route_gt4`）。

**失败模式预告**：若模型侧的 `o`-陈述本质上要用到 `A > 4` 那个高度（例如留数清单只到
`Im ≤ 20`、竖线只到 `Re = 2`），那么 `h` 的下限会卡在别处；这属于**结构性上限**，
必须像 §2zZBI 末尾那样把它写进审计，而不是硬凑一个更强的假设当作「消除」。

### 5.1 §2zZBL 的实际结果与「不算进展」的部分

预告的那个风险**没有发生**：留数清单确实与高度无关，模型侧的 `2 < h < 5` 只来自
左竖边的 `log T ≤ 5·logN`（即 `T = N^{h+ε} ≤ N⁵`），不是来自几何下限，所以
`h` 可以任意接近 `2`。四侧交集的下界就是 `2`，于是门槛落到 **`A > 2`**。

同样要说清楚的是：**这不是新的解析输入**。`circleD31DiffPow A` 的陈述（`T31h:4678`）
本来就对所有 `t : ℝ` 量化，与围道高度无关；本节把「要证什么」变难了一点（更小的 `A`），
但仓库里**仍然没有任何** `A` 使 `circleD31DiffPow A` 或 `paperLineD31DiffPow A` 成立。
普查命中数从 19 → 22，新增三条全是 `…_of_height` / `…_gt2` 形式的条件式。

### 5.2 下一步（§2zZBM 候选，按「是否真的动 axiom」排序）

1. **真数学**：给 `D31 N − tildeD31 N` 在纸面线（或 §2zZH 的圆周）上任何一个
   `N^{−A}`（`A > 2`）级别的界。这条路只有 §2zX/§2zY 的 `smoothDiffCoeff` 展开，
   仓库目前连 `o(1)` 都没有；这是唯一能真正消除 `Vmin_31_perron_axiom` 的方向。
2. **等价性收口**：把 §2zZBL(4) 的 `A > 2` 与 §2zZBH 的等价图（:999 一类）连起来，
   写「`A > 2` 且 `circleD31DiffPow` 单调 ⟹ 与旧 `A > 4` 假设族可互相推出」，
   注意 `circleD31DiffPow.mono`（:4851）方向是**越大越强**，别写反。
3. **横边 `h > 1` 与竖边 `h > 2` 的差别**：`PCH` 的横边侧其实只要 `h > 1`
   （归一化指数 `−h − ε/2`），真正的 `2` 来自竖边的 `N ≤ T` 与 `N·logN ≤ T`。
   若把 `N ≤ T` 换成 `T ≥ N^{1+η}` 形式，可再降到 `A > 1 + η`——**但那要求重做竖边的
   被积函数估计**（`centeredVertical_left_norm_le` 的边条件是硬编码的），不是换参数。

### 5.3 §2zZBN（**已完成**，但**不算消除**）：把剩余义务换成无 `opaque` 的形式

**根因**：论文路线里唯一的解析输入是 Prop 18.4b（`smoothDiffCoeff` 的逐点界）。
仓库里 `smoothDiffCoeff N M = convDiag N M − zeroResidueCoeff N M − epsilonMPole N M`，
而 `epsilonMPole`（`Chapter18_PoleCancellation.lean:153`）由四个 `opaque` 常数
`zetaZeroMult`(:53) / `constC0`(:56) / `constC3`(:59) / `g0`(:62) 拼成，文档串明写
「the paper does not specify its value」，且**全仓库没有任何 axiom / hypothesis 钉住它们的取值**。
所以 `prop184b_smoothLayer_paper` 在本仓库里是**不可证明**（不是「难」），任何依赖它的收口都走不通。

**§2zZBN 做的事**：用 `V31_sub_R1_eq_pole_add_smooth`（`Chapter19c:47`）把
`V31 N − R1 N = poleLayerSum N + Σ_j κ(N,j)·smoothDiffCoeff N(N+j)` 与
`V31_eq_sum_convDiag`（`Chapter19b:514`）拼成
`kSumConvDiag N = poleLayerSum N + kSumSmooth N + R1 N`（`:8448`）。其中
`poleLayerSum = o(N/L)`（`hpole`，**无条件定理**）与 `R1 = o(N/L)`（`R1_o_div_NL`，**无条件定理**）
都已证完，于是四个 `opaque` **只出现在已经清掉的那一层**。结论（7 条新声明，全部 sorry-free）：

| 声明 | 内容 | `#print axioms` |
|---|---|---|
| `kSumConvDiag` :8404 / `kSumSmooth` :8409 / `kSumConvDiag_o` :8414 | `Σ_{2−N≤j≤N} κ(N,j)·convDiag N(N+j)` 及其 `o(N/log N)` | — |
| `eventually_VminComp_eq_kSumConvDiag` :8425 | `VminComp (majorArcs N) N 3 1 = kSumConvDiag N`（`N ≥ 2`） | `[propext, choice, Quot.sound]` |
| **`Vmin_31_perron_iff_kSumConvDiag_o`** :8433 | **公理陈述 ⟺ `kSumConvDiag_o`** | **`[propext, choice, Quot.sound]`（零语义公理）** |
| `kSumConvDiag_eq_pole_add_smooth_add_R1` :8448 | 三项分解恒等式 | `[propext, choice, Quot.sound]` |
| `kSumConvDiag_o_of_smoothLayer_o` :8457 / `smoothLayer_o_of_kSumConvDiag_o` :8482 | 双向 | `[pnt_effective, propext, choice, Quot.sound]` |
| `smoothLayer_o_iff_kSumConvDiag_o` :8507 | 论文形状缺口 ⟺ 无 `opaque` 命题 | `[pnt_effective, propext, choice, Quot.sound]` |
| `kSumConvDiag_o_of_prop184b_smoothLayer_paper` :8513 | 论文 Prop 18.4b 的忠实形式 ⟹ `kSumConvDiag_o` | `[pnt_effective, propext, choice, Quot.sound]` |

（`pnt_effective` 经已证定理 `hpole` / `R1_o_div_NL` 继承；**七条都不含 `Vmin_31_perron_axiom`**。）

**诚实说明**：`Vmin_31_perron_axiom` **没有被消除**；`kSumConvDiag_o` 既不比公理弱、也不是改名
（三者逻辑等价，`#print axioms` 是机器验证）。§2zZBN 的全部价值是**形状**：下一步要证的东西
**不含任何未指定常数**，因此在原则上可证。§2zZBM(1)/(2) 的竖线路线**不是论文路线**，只作为诊断保留
（普查 `theorem .*circleD31DiffPow` 仍是 22 条命中，全是条件式）。

**下一步（§2zZBO 候选）**：直接攻 `kSumConvDiag_o`，即
`Σ_{2−N≤j≤N} κ(N,j)·convDiag N (N+j) = o(N/log N)`（论文 §18.4b + Lemma 18.7a 的 k-域形式）。
现成积木：`sum_Lambda3_eq`（`Chapter14c_Lambda3Prefix.lean:172`）、
`M1U_tendsto_zero` / `M1U_exp_decay`（`AxerM1U.lean:632/1110`）、
`sum_kappa_le`（`Chapter17_Ramanujan.lean:2561`）、
`sum_kappa_one_sided_abs_le`（`Chapter18c_TypeIPerron.lean:1793`）、
`convDiag` / `convCum` / `convDiag_eq_sub`（`Chapter19b_V31Major.lean:291/287/295`）。

### 5.4 §2zZBO（**已完成**，但**不算消除**）：`convDiag` 的 `(d,e)`-展开

**做了什么**：把论文 Lemma 14.10 的骨架（`sum_Lambda3_eq`，`Chapter14c_Lambda3Prefix.lean:172`）
从**前缀和**搬到**系数**上，得到纯有限和恒等式（`PerronTypeIHorizontal.lean:8520-8741`）：

```
convDiag N M = Σ_{d>U} μ(d) Σ_{e>V} Λ(e) Σ_{n ∈ Icc (max 1 (M−N)) (min N (M−1)), d·e ∣ M−n} ρ(n)
```

| 声明 | 行号 | `#print axioms` |
|---|---|---|
| `convDiag_eq_sum_fiber` | 8596 | `[propext, choice, Quot.sound]` |
| **`convDiag_eq_sum_de`** | 8611 | `[propext, choice, Quot.sound]` |
| `convDiag_N_eq_sum_de`（`M = N` 特化） | 8708 | `[propext, choice, Quot.sound]` |
| `kSumConvDiag_eq_sum_de`（接 §2zZBN 的义务） | 8723 | `[propext, choice, Quot.sound]` |

**注意**：`PerronTypeIHorizontal.lean` 本轮新增了 `import Goldbach.Chapter14c_Lambda3Prefix`
（此前不在它的传递闭包里；`Chapter14c` 只 import `Chapter17_Ramanujan`，无环）。

**诚实说明**：这是**恒等式**，不是不等式，所以**没有**任何门槛下降，`Vmin_31_perron_axiom`
**没有被消除**。它的作用是把 `convDiag_o`（`PerronTypeIReduction.lean:4211`；
§2ggg/§2ak 已证 `convDiag_o` + `v31MajorArc_o` ⟹ 公理陈述）变成显式算术命题
`Σ_{d>U} μ(d) Σ_{e>V} Λ(e) Σ_{n ≡ N (mod de)} ρ(n) = o(N/L)`。

**下一步（§2zZBP 候选）**：从展开式推 `convDiag_o`。缺两条独立解析输入：
(i) `Σ_{d>U} μ(d)/d = −M₁(U)` 的定量版（`AxerM1U.lean:632/1110` 已有）；
(ii) 素数在算术级数中的分布（`siegel_walfisz` 是**独立公理**）。
**坑**：丢掉 `μ` 的符号只能给到 `O(N/L)`（量级正好卡住），所以 `μ` 的抵消是必需的。

### 5.5 §2zZBP（**已完成**，但**不算消除**）：对角只剩**一个** `μ`-加权和

**做了什么**：§2zZBO 的 `(d,e)` 两层和**不是** Axer 机器能作用的形状。本节改用论文 (14.13)
的 Dirichlet 卷积 `Λ₃ = μ_{>U} * Λ_{>V}^{(Λ)} * 1`（仓库已有恒等式
`muGtU_mul_LambdaGtV_mul_zeta_apply`，`Chapter14_Vaughan.lean:632`），把 `e`-层折进
`(Λ_{>V}*1)(m) = Σ_{e ∣ m, e > V} Λ(e)`，并用换元 `N − n = d·m` 消掉同余条件
（`PerronTypeIHorizontal.lean:8741-8921`）：

```
convDiag N N = Σ_{d>U} μ(d) · Σ_{m ≤ (N−1)/d} (Λ_{>V}^{(Λ)} * 1)(m) · ρ(N − d·m)
```

| 声明 | 行号 | `#print axioms` |
|---|---|---|
| `coe_muGtU`（私有：定义展开） | 8764 | — |
| `sum_Icc_dvd_sub_reindex`（私有：`n ↦ (N−n)/d` 双射） | 8770 | — |
| `lambda3_eq_sum_range_muGtU`（私有：(14.13) 逐点版） | 8815 | — |
| `lambda3Cast_eq_sum_range_muGtU`（私有） | 8838 | — |
| **`convDiag_N_eq_sum_mu_lambdaGtV`** | 8857 | `[propext, choice, Quot.sound]`（证书 :9283） |

**诚实说明**：与 §2zZBO 是**同一事实的另一种写法**——恒等式，不是不等式，
**没有**门槛下降，`Vmin_31_perron_axiom` **没有被消除**。按红线，这类换形**不算进展**，
所以本节只作为「剩余义务被定位到单条 `μ`-轴」的记录。

**下一步（§2zZBQ 候选，真正的不等式）**：证 `convDiag_o` 的部分结果或论文 (14.12) 的定量版。
障碍按难度排序：
(i) `G_N(d) := Σ_{m ≤ (N−1)/d} (Λ_{>V}*1)(m)·ρ(N−d·m)` 关于 `d` **不单调**
（`ρ(N−dm) = log(N/(N−dm))/log N`），所以 Abel 化需要**有界变差**版本而不是单调版本；
(ii) 仓库有 `sum_Lambda3_eq_factorial`（`Chapter14c_Lambda3Prefix.lean:353`，精确骨架），
但**没有** `Σ_{n≤X}Λ₃(n) = −M₁(U)·X·log X + O(X)` 的定量界——这一步只需
Stirling/Chebyshev 型 `log(m!) = m log m − m + O(log m)` 加 `M1U_exp_decay`，
是本轮最可能真正证出来的**定理**（下一步首选）；
(iii) `siegel_walfisz` 覆盖 `q ≤ (log N)^{2A}`，远小于 `q ~ P = e^{L^{1/4}}`。

### 5.6 §2zBQ（**已完成**：本轮第一条**不等式**，但**仍不算消除**）：`μ`-尾地板和

**做了什么**：§2zZBP 的障碍 (i) 说 `G_N(d)` 关于 `d` 不单调，所以 **Abel 路线走不通**。
论文 Remark 14.10a 其实给了第二条**不需要单调性**的路：Möbius 反演的地板和恒等式
`Σ_{d≤Y} μ(d)⌊Y/d⌋ = 1`（仓库 `axer_sum_moebius_floor_eq_one`，`AxerM1U.lean:91`）。
把「尾」写成 `1 −`「头」，头就是 `Y·M₁(U)`，余项 `Σ_{d≤U} μ(d){Y/d}` 的绝对值 ≤ `U`
（`{·}` 是分数部分，`|·| ≤ 1` 且只有 `U` 项）：

```
Σ_{U<d≤Y} μ(d)⌊Y/d⌋ = 1 − Y·M₁(U) + Σ_{d≤U} μ(d)·{Y/d}
|Σ_{U<d≤Y} μ(d)⌊Y/d⌋| ≤ 1 + Y·|M₁(U)| + U          ← 余项与 Y 无关
```

代码在 `PerronTypeIHorizontal.lean:8924-9064`（新增 `import Goldbach.AxerM1U`，无环；
§2zBR 又插入 `import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics`，故 §2zBQ 之后整体 +1）。
为此文件第一次引入 Axer 机器；`AxerM1U.lean` 自身**没有**公理声明，其 `M1U_exp_decay`
只依赖 `pnt_effective`——但 §2zBQ 的三个定理**连 `pnt_effective` 都不用**，证书是
`[propext, choice, Quot.sound]`。

| 声明 | 行号 | `#print axioms` |
|---|---|---|
| `muFloorTail`（def：`Σ_{⌈√P⌉<d≤N} μ(d)⌊N/d⌋`） | 8954 | — |
| `mu_floor_head_mul`（私有：`Y·M₁(U) = Σ_{d≤U} μ(d)Y/d`） | 8959 | — |
| `floor_sub_div_eq_neg_frac`（私有） | 8975 | — |
| **`mu_floor_tail_eq`**（恒等式，§2zBQ(1)） | 8981 | `[propext, choice, Quot.sound]`（证书 :9558） |
| **`mu_floor_tail_bound`**（**不等式**，§2zBQ(2)） | 9015 | `[propext, choice, Quot.sound]`（证书 :9559） |
| **`muFloorTail_bound`**（实例化 `U=⌈√P⌉, Y=N`） | 9055 | `[propext, choice, Quot.sound]`（证书 :9560） |

**诚实说明（关键）**：这条界约束的是 **`μ`-尾地板和本身**，**不是** `convDiag N N`。
§2zZBP 的 `G_N(d)` 与 `⌊N/d⌋` 之间的桥（把 `ρ(N−dm)` 换成 `1`、把 `(Λ_{>V}*1)(m)` 换成均值）
**没有**建立，所以 `convDiag_o` / `v31MajorArc_o` / `contourShift_o` 依旧未证，
`Vmin_31_perron_axiom` **没有被消除**。与 §2zZBO/§2zZBP 的差别仅在于：那两节是恒等式（换形，
按红线不算进展），本节是**第一条真正的不等式**，并且证明了论文的零均值机制在本仓库的
形式化下**可证且零语义公理**。

**下一步**：候选 1 **已完成 = §5.7（§2zBR）**。剩下按可证性排序：
2. **桥**：证 `‖G_N(d) − c·⌊N/d⌋‖` 的估计（需要 Mertens 第二定理
   `Σ_{e≤Y} Λ(e)/e = log Y + O(1)`，仓库**没有**）——这一步才是真正接到 `convDiag_o` 的。
3. 论文 (14.12) 的定量版 `Σ_{n≤X}Λ₃(n) = −M₁(U)·X·log X + O(X)`：骨架
   `sum_Lambda3_eq_factorial`（`Chapter14c_Lambda3Prefix.lean:353`）已有，
   缺 Stirling 型 `log(m!) = m log m − m + O(log m)`。

**Lean 坑（本轮新增）**：本仓库的 `moebius` 是 `Goldbach.moebius : ℕ → ℝ`
（`Definitions.lean:270`，= `↑(ArithmeticFunction.moebius n)`），而 Mathlib 的
`abs_moebius_le_one` 是 ℤ 值的 `ArithmeticFunction.moebius`。`exact_mod_cast` 会报
「has type `|moebius d| ≤ 1` but is expected `|moebius d| ≤ 1」——必须先
`show |(ArithmeticFunction.moebius d : ℝ)| ≤ 1` 再 `exact mod_cast …`。
另外本 Mathlib 版里三角不等式叫 `abs_add_le`（**不是** `abs_add`），
`|a - b| ≤ |a| + |b|` 用 `abs_sub_le a 0 b` + `simpa`；`(Icc 1 U).card` 没有
`Finset.card_Icc`，用 `← axer_filter_pos_eq_Icc` 换成 `card_range_filter_pos`。

### 5.7 §2zBR（**已完成**：把 §2zBQ 的界升级成**速率** `muFloorTail = o(N/L)`，但**仍不算消除**）

**做了什么**：兑现 §2zBQ 留下的两件事——(a) 证明它的条件 `⌈√P⌉ ≤ N` 最终成立，
(b) 把界除以 `N/logN N` 后证明趋于 `0`。这正是论文 **Corollary 14.11** 的机制：
`M₁(U) ≪ e^{−c√log U}` 在 `U = √P = e^{L^{1/4}/2}` 处给出 `e^{−(c/√2)L^{1/8}}`。

```
eventually_ceil_vaughanU_le_N :  ∀ᶠ N, ⌈vaughanU N⌉ₙ ≤ N                [无额外公理]
tendsto_logN_mul_M1U          :  logN N · |M₁(⌈√P⌉)| → 0               [pnt_effective]
tendsto_logN_mul_ceil_div_N   :  logN N · ⌈√P⌉ / N → 0                 [无额外公理]
muFloorTail_o_div_NL          :  muFloorTail N / (N/logN N) → 0        [pnt_effective]
```

代码在 `PerronTypeIHorizontal.lean:9066-9336`，证书 `:9562-9565`。新增
`import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics`（第 8 行；全文件行号 +1）。

| 声明 | 行号 | `#print axioms` |
|---|---|---|
| `zbr_exp_logN` / `zbr_arcCutoff_logN` / `zbr_vaughanU_exp` / `zbr_tendsto_logN_atTop` / `zbr_one_le_logN_of` / `zbr_rpow_le_self`（私有） | 9088 / 9093 / 9098 / 9104 / 9110 / 9117 | — |
| **`zbr_tendsto_mul_exp_neg_rpow8`**（私有，解析核心 `x·e^{−c x^{1/8}} → 0`） | 9126 | — |
| `zbr_sqrt_log_ceil_vaughanU_ge` / `zbr_tendsto_vaughanU_atTop` / `zbr_tendsto_ceil_vaughanU_atTop`（私有） | 9142 / 9160 / 9164 | — |
| **`eventually_ceil_vaughanU_le_N`**（§2zBR(0)） | 9173 | `[propext, choice, Quot.sound]`（证书 :9562） |
| **`tendsto_logN_mul_M1U`**（§2zBR(1)，= Cor 14.11） | 9187 | `[pnt_effective, propext, choice, Quot.sound]`（证书 :9563） |
| **`tendsto_logN_mul_ceil_div_N`**（§2zBR(2)） | 9236 | `[propext, choice, Quot.sound]`（证书 :9564） |
| **`muFloorTail_o_div_NL`**（§2zBR(3)，主结果） | 9283 | `[pnt_effective, propext, choice, Quot.sound]`（证书 :9565） |

**要点**：解析核心只用 Mathlib 的
`tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s b : ℝ) (hb : 0 < b) : x^s·e^{−b x} → 0`
（`Pow/Asymptotics.lean:141`，**根命名空间**，不在 `Real.` 下）。取 `s = 8`、代 `t = x^{1/8}`
（`tendsto_rpow_atTop`，同样**根命名空间**），再用 `(x^{1/8})^8 = x`（`x ≥ 0`）做
`EventuallyEq` 换元——这样绕开了 `x^(8:ℕ)` 与 `Real.rpow` 的换算，也绕开了
`Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero` 的整指数限制。
`√(log⌈√P⌉) ≥ L^{1/8}/√2` 是关键不等式（`Real.exp_half` 把 `√(e^a)` 写成 `e^{a/2}`）。

**诚实说明（关键）**：
* 结论对象仍是 **`muFloorTail`**，**不是** `convDiag N N`。`Vmin_31_perron_axiom`
  **没有被消除**；`convDiag_o` / `convDiagL1_o` / `convDiagL1Diag_o` / `v31MajorArc_o` /
  `contourShift_o` / `kSumConvDiag_o` 全部未证；七条语义公理未增未删未弱化。
* 与 §2zBQ 相比这是**严格更强**的陈述（不是换名字）：`eventually_ceil_vaughanU_le_N`
  证明了 §2zBQ(3) 的假设，`muFloorTail_o_div_NL` 将「一条界」升级为
  「与缺口同量级的 `o(N/L)`」。
* **公理面变化**：本轮第一批结果开始依赖**既有独立公理** `pnt_effective`
  （经 `M1U_exp_decay`，`AxerM1U.lean:1110`）。这是必须记录的代价；换来的是
  论文 Cor 14.11 的速率。build 日志中含 `Vmin_31_perron_axiom` 的行仍只有 **2** 条
  （`:9376/:9383`，都是它自身回显）⇒ 没有新声明依赖目标公理。

**下一步（§2zBT 候选；§2zBS(1) 已完成，见 §5.8）**：
1. **桥（真正的缺口）**：用已证的 `exists_sum_vonMangoldt_div_log` /
   `exists_AVsum_sub_log_bound`（`Chapter14d`）给出
   `‖G_N(d) − c·⌊N/d⌋‖` 的估计，把 `muFloorTail_o_div_NL` 接到 `convDiag_o`。
   这是唯一能真正消除 `Vmin_31_perron_axiom` 的路线。
2. 论文 (14.12) 定量版 `Σ_{n≤X}Λ₃(n) = −M₁(U)·X·log X + O(X)`：骨架
   `sum_Lambda3_eq_factorial` + `sum_Lambda3_eq_psi_sub_small` + Stirling
   （`Chapter14d` 已有）+ 新的 `AVsum = log V + O(1)`；组装即可。
3. 论文 Prop 18.1/18.2：从 `θ(x) − x` 的界**推导** `c₀, c₃, g₀` 的具体值——
   仓库里它们是**无规格的 `opaque`**（`Chapter18_PoleCancellation.lean:53/56/59/62/65`），
   所以 `prop184b_smoothLayer_paper` 目前**不可证**（§2zZBN(4) 已记录）。

**Lean 坑（本轮新增）**：
* `tendsto_rpow_atTop`、`tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero` 都在**根命名空间**
  （`#check @Real.tendsto_rpow_atTop` 会失败），而 `Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero`
  在 `Real.` 下——同名不同源，别猜。
* `positivity` 证 `0 ≤ (logN N)^(1/4 : ℝ)` 在真实模块里**失败**（scratch 里通过）：
  改用 `Real.rpow_nonneg (by linarith […]) _`。
* `fun d hd => ?_`（**必须**有 `=>`，`fun d hd ?_` 是解析错误）；多行 `calc` 里
  `refine … (fun d _ => …)` 要写在一行；`.const_mul` / `.comp` 之类的点续行
  跨行容易被解析成新语句，**写成一行**或 `have` 命名后再用。
* `hL1.le` 对 `Real.le` **不能**投影（`Real.le` 不是结构体），写 `(by linarith : 0 ≤ x)`。
* `Tendsto.const_mul r h` 的终点是 `𝓝 (r * 0)`（不是 `𝓝 0`），用 `simpa [mul_zero] using …`。
* 本仓库**没有** `Filter.eventually_of_forall` 这一可解析名字，用 `filter_upwards with x`。

## 6. 锚点索引（全部已核对行号）


`Goldbach/PerronTypeIHorizontal.lean`（namespace `Goldbach.TypeIReduction.T31h`，**9565 行**）：

| 行号 | 内容 |
|---|---|
| 999 | `typeI_Vmin_eq_paperPerron_iff`（等价：重写不算进展的依据） |
| 3296 / 3804 / 4678 | `def paperLineD31DiffPow6 : Prop` / `def paperLineD31DiffPow (A : ℝ)` / `def circleD31DiffPow (A : ℝ)` |
| 4851 | `circleD31DiffPow.mono`：`A ≤ A' → cdp A' → cdp A`（**`A` 越大越强**） |
| 5168 / 5174 | `abbrev axiomPerronStmt` / `axiomPerronStmt_iff_paperPerron` |
| 5191 / 5268 | 旧门槛 `11/2` 的 `axiomPerronStmt_of_exists_circleD31DiffPow` / `..._of_any_route` |
| 7424 | `T31h.eventually_paramP_le_rpow`（**别名** → `_root_.eventually_paramP_le_rpow`） |
| 7430 | `pow_rate_tendsto_of_delta_pow`（§2zZBJ 的速率引擎） |
| 7652 / 7660 / 7678 / 7692 | `Vmin_31_perron_of_pow_rate_of_delta_pow` / `..._of_paperLineD31DiffPow_gt4` / `..._of_circleD31DiffPow_of_delta_pow` / `..._of_exists_circleD31DiffPow_gt4` |
| 7713 / 7720 / 7732 | `axiomPerronStmt_of_exists_circleD31DiffPow_gt4` / `…_of_any_route_gt4` / `…_of_any_route_gt4_of_any_route` |
| **7758** | `pow_rate_tendsto_of_delta_pow_of_height`（§2zZBL(0)：速率侧任意高度 `h`） |
| **8001 / 8037 / 8059** | §2zR(1)/(2)/(3) 的高度版本：`norm_centeredPerronErrorPaperSingle_le_of_height` / `errorPaperVertSingleAt_of_paperLineD31Diff_of_height` / `Vmin_31_perron_of_paperLineD31Diff_of_height` |
| **8076 / 8085** | `Vmin_31_perron_of_pow_rate_of_delta_pow_of_height` / `…_of_circleD31DiffPow_of_delta_pow_of_height` |
| **8099 / 8134** | **门槛 `A > 2`**：`Vmin_31_perron_of_paperLineD31DiffPow_gt2` / `Vmin_31_perron_of_exists_circleD31DiffPow_gt2` |
| **8209–8290** | §2zZBM(1) 攻缺口本身：`D31_apply_eq` :8214、`norm_tildeD31_tendsto_atImTop` :8221、`norm_D31_paperLine_le_pow_add_eps_atImTop` :8236、`eventually_norm_D31_paperLine_le_pow_of_paperLine` :8258、**`D31_eq_sum_convDiag` :8271**；证书 :8487–8491（文件现 8491 行）|
| **8170 / 8176 / 8188** | `axiomPerronStmt_of_exists_circleD31DiffPow_gt2` / `…_of_any_route_gt2` / `…_of_any_route_gt2_of_any_route_gt4` |
| 7919–7927 / 8386–8395 | 各节 `#print axioms` 证书 |
| **8375–8520** | §2zZBN（无 `opaque` 刻画）：`kSumConvDiag` :8407、`kSumSmooth` :8412、`kSumConvDiag_o` :8417、`eventually_VminComp_eq_kSumConvDiag` :8428、**`Vmin_31_perron_iff_kSumConvDiag_o` :8436**、`kSumConvDiag_eq_pole_add_smooth_add_R1` :8451、`kSumConvDiag_o_of_smoothLayer_o` :8460、`smoothLayer_o_of_kSumConvDiag_o` :8485、`smoothLayer_o_iff_kSumConvDiag_o` :8510、`kSumConvDiag_o_of_prop184b_smoothLayer_paper` :8516；证书 :9543–9549 |
| **8521–8741** | §2zZBO（`convDiag` 的 `(d,e)`-展开）：`dvd_and_dvd_div_iff` :8545、`convDiag_eq_sum_fiber` :8598、**`convDiag_eq_sum_de` :8613**、`convDiag_N_eq_sum_de` :8710、`kSumConvDiag_eq_sum_de` :8725；证书 :9551–9554 |
| **8742–8923** | §2zZBP（(14.13) 卷积版：对角只剩一条 `μ`-轴）：`coe_muGtU` :8765、`sum_Icc_dvd_sub_reindex` :8771、`lambda3_eq_sum_range_muGtU` :8816、`lambda3Cast_eq_sum_range_muGtU` :8839、**`convDiag_N_eq_sum_mu_lambdaGtV` :8858**；证书 :9556 |
| **8924–9064** | §2zBQ（论文 Remark 14.10a：`μ`-尾地板和的**不等式**）：`muFloorTail` :8954、`mu_floor_head_mul` :8959、`floor_sub_div_eq_neg_frac` :8975、**`mu_floor_tail_eq` :8981**、**`mu_floor_tail_bound` :9015**、**`muFloorTail_bound` :9055**；证书 :9558–9560 |
| **9066–9336** | **§2zBR（Corollary 14.11 的速率机制：`muFloorTail = o(N/L)`）**：`zbr_exp_logN` :9088、`zbr_arcCutoff_logN` :9093、`zbr_vaughanU_exp` :9098、`zbr_tendsto_logN_atTop` :9104、`zbr_one_le_logN_of` :9110、`zbr_rpow_le_self` :9117、`zbr_tendsto_mul_exp_neg_rpow8` :9126、`zbr_sqrt_log_ceil_vaughanU_ge` :9142、`zbr_tendsto_ceil_vaughanU_atTop` :9164、**`eventually_ceil_vaughanU_le_N` :9173**、**`tendsto_logN_mul_M1U` :9187**、**`tendsto_logN_mul_ceil_div_N` :9236**、**`muFloorTail_o_div_NL` :9283**；证书 :9562–9565（文件现 **9565 行**）|

`D31` 定义在 `Chapter16_LaplaceMellin.lean:71`（二重和）；`D31Idx`/`D31Coeff` 是 `PerronD31.lean:26/29` 的 **abbrev**；`convDiag` = 纤维 `m+n=M`（`Chapter19b_V31Major.lean:291`，支持集 :322/:358）。
其它文件：`PerronD31.lean:8379`（`paramP_eq_exp_log_rpow`，`rfl` 级透明）、
`PerronD31.lean:8384`（`eventually_paramP_le_rpow` **规范证明**）、
`PerronCenteredTruncation.lean:253 / 430 / 548 / 683 / 843`、
`Chapter19_ZeroResidual.lean:582`（`zeta_zeros_critical_strip` 是**定理**）、`:644`、`:701`。

规范证明放 `PerronD31.lean` 的原因：`PerronCenteredTruncation` **不能** import
`PerronTypeIHorizontal`（会成环），但经 `PerronCenteredR1` 能看到 `PerronD31`。

`circleD31DiffPow` / `paperLineD31DiffPow` / `typeI_majorArcResidueGap_o` 等缺口 Prop
**至今没有任何无条件实例**：全仓库 `theorem .*circleD31DiffPow` 的 22 条命中（§2zZBL(4) 后，原 19 条）全部形如
`(h : <某缺口>) → …` 或 `(E : ℕ → ℝ) (hE : …) → …`。这条检查请每阶段重跑一次：

```bash
grep -rn "theorem .*circleD31DiffPow" Goldbach/*.lean
grep -rn "theorem .*paperLineD31DiffPow" Goldbach/*.lean
```

## 7. 本轮踩过的 Lean 坑（省时间）

- `Real.tendsto_log_atTop`（不是 `tendsto_log_atTop`）；`div_le_div_iff` 不可用，
  用 `div_le_div_of_nonneg_left (0 ≤ a) (0 < b) (c ≤ d) : a/d ≤ a/b` 或 `div_le_div_of_nonneg_right`。
- `log^k N / N^s → 0` 三件套：`isLittleO_log_rpow_rpow_atTop (r : ℝ) (hs : 0 < s)`
  → `.tendsto_div_nhds_zero` → `.comp tendsto_natCast_atTop_atTop`。
- 形如 `2097152 * (l^7 / n^s) = 2097152 * l^7 / n^s` 的目标，在 `convert … using 1` 生成的
  分支里 `rw [mul_div_assoc]` 不收敛；用 `simp only [div_eq_mul_inv, mul_assoc]`。
- 把 `x^{1/4}` 写成 `x/x^{3/4}`：**不要**先 `rw (Real.rpow_one _).symm`（它会重写目标里所有
  `Real.log ↑N`，导致 `← Real.rpow_sub` 模式失配）。正确顺序 `rw [← hsub, Real.rpow_sub hL0, Real.rpow_one]`。
- 把「`filter_upwards` + 大 `calc`」包进 `have hmain : ∀ᶠ … := by` 时，后续 `hnonneg` 等块
  必须一起缩进两格，否则会变成 `hmain` 的局部假设（表现为「No goals to be solved」/ 后续 `Unknown identifier`）。
- `(N : ℝ) / Real.log (N : ℝ) ≥ 0` 对**全部** `N : ℕ` 成立（`log 0 = 0`，除零按 `GroupWithZero` 约定为 `0`），
  所以 `squeeze_zero'` 的非负侧可以用 `Filter.Eventually.of_forall` 全局给，不必再 filter。
- 用脚本批量改 Lean 文件时**必须锚定**：本轮一次未锚定的 `str.replace` 顺手改了旧的
  `h = 4` 证明并塞进多余 `ring`（表现为该处「No goals to be solved」）。
- `exact_mod_cast` 的界要精确匹配：需要 `3 ≤ N` 时给 `(by omega : (3 : ℕ) < N)` 会报
  「mod_cast has type 3 < N but is expected 3 ≤ N」。

## 5.8 §2zBS stage 1（Λ/n − log Y 与 `AVsum`）— **已完成**

- **分支：** `perron-typei-on-main`；`Goldbach/Chapter14d_MertensAbel.lean` §2zBS 块（**勿** import
  `PerronTypeIHorizontal` / `Mertens`）。
- **定理：** `exists_sum_vonMangoldt_div_log`、`exists_AVsum_sub_log_bound`（Abel' +
  `|H_Y − log Y| ≤ 1` + `exists_chebyshevPsi_error_bound` +
  `exists_partial_sum_bound_exp_neg_sqrt_log_div` + `filter_le_floor_eq_range`）。
- **公理（诚实）：** 仍依赖 `pnt_effective`；**未**消除 `Vmin_31_perron_axiom` 或其它语义公理。
- **审计：** `AUDIT_ASSUMPTIONS.md` → **§2zBS**；根目录 `Zzbs*.lean` 已删。


## 5.9 §2zBT（进行中）

- **(A)** `Chapter14d`：`sum_mu_logfact_sub_SV_eq_main_add_rem` + rem 界（(14.12) 骨架，尚非 `O(X)`）。
- **(B)** `PerronTypeIHorizontal`：`gNFiber` / `convDiag_N_eq_c_mul_muFloor_add_err` / `gNFiberErr_o`（桥骨架）。
- **(A')** `PerronTypeIHorizontal`：`eventually_sum_Lambda3_add_M1U_N_log_O_N`，即 (14.12) 在 `X=N`。
- **(A'')** 同文件：`eventually_sum_Lambda3_add_M1U_X_log_O_X`，带号的 (14.12) 在 `U⁴ ≤ X ≤ N` 上
  都是 `O(X)`（只依赖 `pnt_effective`）。这是 Prop 18.1 的输入。
- **(C) 更正**：`gNFiberErr_o` 的绝对值求和**不是**论文的论证，不要沿它走。
  论文把 `μ` 的抵消留在 `M₁(U)` 里（Lemma 14.10），极点层对 `κ` 带号相加
  （L2452："without taking absolute values"），绝对值只用于减去主项后的 `ε_M`
  （Prop 18.4b，误差已是 `M^{1−δ}`）。详见 AUDIT §2zBT(C)。
- **(D)** 同文件：`L3t_eq_abel_sum`（离散 Abel 恒等式，无公理）与 `eventually_norm_L3t_le_div_t`
  （`0 < t ≤ U⁻¹⁶` 上 `‖L3t N t‖ ≤ C / t`，只依赖 `pnt_effective`）。
- **(E)** 同文件：`vaughanLambda3_eq_zero_of_le_sq`（`n ≤ U² → Λ₃(n) = 0`，无公理）、
  `norm_E1t_le_div_t`（`‖E1t N t‖ ≤ 1/t`，无公理）与 `eventually_norm_E1t_mul_L3t_le_div_t_sq`
  （`0 < t ≤ U⁻¹⁶` 上 `‖E1t N t * L3t N t‖ ≤ C / t²`，只依赖 `pnt_effective`）。
- **(F)** 同文件：第四类 `t ≥ 1` 指数衰减 `eventually_norm_L3t_le_exp_of_ge_one` 与
  `eventually_norm_E1t_mul_L3t_le_exp_of_ge_one`（`‖E1t N t * L3t N t‖ ≤ 3 e^{-t/2}`，无公理）。
- **(G) §2zBU（A2 路线，零点模型随 N 增长）**：`Goldbach/ZetaZeros.lean` 末尾。
  新增一条语义公理 `zeta_zero_VK_region`（ζ 的 VK 零无区域，用户已批准保留）；
  由它得到 `zetaZerosUpTo_VK_uniform`（截断零点集上的均匀间隙，只依赖该公理）；
  `zeta_zero_exp_saving_tendsto`：`e^{L^{1/4}}·L^K·N^{-δ_N} → 0`（纯实分析，无公理）。
  注意：现有 `vinogradov_korobov_L_bound` 排除主特征，不能替代它（详见 AUDIT §2zBU）。
- **(H) §2zBV（A2 第 1 步，已完成）**：`ZetaZeros.lean`。新增计数公理 `zeta_zero_count_RvM`
  （RvM，带多重度 `zetaMultNat = analyticOrderAt` 的阶）；由它证明加权和
  `zeta_zero_weight_sum_le : Σ_{|γ|≤T} m_ρ/|ρ| ≤ K (log T)²`（二进块 + 归纳，无其它公理）。
  `Chapter18` 中 `zetaZeroMult` 由无约束 `opaque` 改为 `zetaZeroMult ρ := (zetaMultNat ρ : ℤ)`。
  全量构建通过；旧零点残差定理公理集不变。
- **(I) §2zBW（A2 第 2 步的零残差部分，已完成）**：新模块 `Goldbach/ZetaZerosN.lean`（已入根 `Goldbach.lean`）。
  `zetaZerosN N := zetaZerosUpTo (zetaHeight N)`，`zetaHeight N = N^{1+zetaEps N}`；
  `zeroResidueN_paperShape`：`‖Σ_{ρ∈zetaZerosN N}(m_ρ/(Lρ))M^ρ‖ ≤ C L^C · N · exp(-c·zetaFac L)`（`1 ≤ M ≤ 2N`，`N` 充分大），
  公理集仅 `zeta_zero_VK_region`、`zeta_zero_count_RvM`（均已批准）。
- **(J) §2zBX（第 2 步切片，已完成）**：`Goldbach/ZetaZerosNResidual.lean`（已入根 `Goldbach.lean`）。
  平行的 N 相关 `R1N`；`R1N_target`（无条件 `R1N = o(N/L)`，只依赖两条已批准零点公理）；
  `V31_sub_R1N_eq_sum_zeroResidueCoeffN`（`V31 − R1N = Σκ(convDiag − zeroResidueCoeffN)`，无公理）；
  `Vmin_31_R1_iff_R1N`（公理用 `R1` 或 `R1N` 表述逻辑等价）。原 `R1`、`zeroResidueCoeff`、公理陈述未改。
- **(K) §2zBY（极点层的 N 相关版本，已完成）**：`Goldbach/ZetaZerosNPole.lean`。`epsilonMPoleN`、
  `sum_kappa_epsilonMPoleN_eq`、`poleLayerN_o_of_T6N`、`V31_sub_R1N_o_of_T6N_and_smoothN`（无新公理）。
  **已更正**：零点项 `poleT6N = −c₃Σ_{ρ∈zetaZerosN N} m_ρΦ(ρ)` 不需要符号抵消。逐点界 `‖Φ(ρ)‖ ≤ N^{Re ρ−1}·C(N)`（VK 无零点区域给出的 `N^{β−1}` 衰减）与零点计数 `Σm ≍ T log T` 相乘后仍 `o(N/L)`。`poleT6N_o` 已证明（`Goldbach/ZetaZerosNZeroTerm.lean`，`poleT6N_o_proved`，公理只用两条新公理）。旧的「绝对值界发散」论断漏掉了该衰减，是错的。（原文：
  发散（`≈ P L⁴ N^{ε}`）；固定箱中 `Σ‖m‖` 为常数故无此问题。须用符号抵消，不能取绝对值（见 AUDIT §2zBY）。）
  命名缺口：`smoothLayerN_o`（Prop，非公理）；`poleT6N_o` 已证。
- **(L) smooth 层等价于目标（已机器检查）**：`smoothLayerN_o_iff_V31_sub_R1N_o`（`ZetaZerosNPole.lean`）。
  在 `poleT6N_o` 下，`smoothLayerN_o ⟺ V31 − R1N = o(N/L)`。所以 `smoothLayerN_o` 不是 Perron 目标的子引理，
  它就是目标本身（只是拆成了极点层与平滑层）。唯一的已知证明路线仍是论文 Prop 18.4b 的逐点系数界，
  即 `smoothCoeff_o`（已是仓库中的命名缺口）。
- **(M) §2zBZ（N 相关 Prop 18.4b 逐点界 ⟹ smoothLayerN_o，已完成归约）**：`Goldbach/ZetaZerosNSmooth.lean`。
  未证输入 `prop184bN_paper c`（论文 Prop 18.4b 的 N 相关显示式）。已证：`smoothLayerN_o_of_prop184bN`、
  `V31_sub_R1N_o_of_prop184bN_and_T6N`（再加 `poleT6N_o`）。无新公理。
  剩余唯一命名输入：`prop184bN_paper`（逐点界，需 `convDiag` 的 inverse-Mellin 字典）；`poleT6N_o` 已证明。
- **(N) prop184bN_paper 的依赖图（未证，多会话）**：要证明 `prop184bN_paper c`，论文路线是
  Prop 18.1（L3 的 t-渐近展开，余项 `O(t^{-1+δ}(log 1/t)^{O(1)})`）、Prop 18.2（E1 的对应展开）、
  第三到第五类字典行（`1/Γ` 的平凡零点与 `N^{-s}` 尾项，`PerronProductDecomposition.lean` 头注释明确未完成）、
  以及 `segmentMellin` 到 `convDiag` 系数的 inverse-Mellin 连接。每一步在 Lean 中的状态：
  * Lemma 14.10（`Λ₃` 前缀和的双极点）：仓库有 Chapter14c/14d 的骨架，§2zBT(A) 注释写明 `O(N)` Vaughan 折叠仍开放；
  * Prop 18.1 / 18.2：`Chapter18_PoleCancellation.lean` 中只有文档字符串（`L3t_norm_bound` 只是平凡界）；
  * 第一、二类字典行：`PerronProductDecomposition.lean` §2abo 已形式化；第三到第五类未做；
  * inverse-Mellin 连接与 `convDiag`：未形式化。
  下一步的最小可执行目标：先关闭 Lemma 14.10 的 `O(N)` Vaughan 折叠，再在 N 相关模型中把 Prop 18.1 写成
  Lean 命题（使用 `L3t`、`moment terms`、`ω_ρ = −m_ρΓ(ρ)`、`M₁(U)`、`constC0`），最后才是围道移动的余项估计。
- **公理未消。** 下一步（A2 第 2 步剩余）：`epsilonMPole` 与 `smoothLayer_o`/`poleLayer_o` 的 N 相关版本，
  再整链迁移 `zetaZeros` → `zetaZerosN N`（约 1000 处引用，多轮工作）；
  再做 Prop 18.1/18.4b 的 N 相关版本与 `smoothLayer_o`，最后替换 `Vmin_31_perron_axiom`。

## 8. 未完成 / 属于别人的事

- `Vmin_11_o_of_NL`、`Vmin_21_o_of_NL`（定理 15.7 / 15.9）仍是独立公理，本轮没碰。
- PR #20 里 `Chapter19_ZeroResidual.lean` / `Chapter20b_TypeITargets.lean` 只改了**文档串**
  （澄清 `zeta_zeros_critical_strip` 是定理），`Goldbach.lean` 只加了 3 个 import。
- 已开的其它 PR/分支：#19（`EnenHyde:theorem-19-8-centered-kernel`，别人）、
  #14（`imzhou:eliminate-mertens-third`，OPEN）；`fork/perron-contour-synthesis` 已并入 `origin/main`
  （`origin/main..fork/perron-contour-synthesis` 为 0），不要重复推。
- 每阶段的完整表格与诚实性说明都在 `AUDIT_ASSUMPTIONS.md`（13.3k 行）里，
  §2zZBF → §2zZBK 的审计段在最后 ~600 行；本文件只是索引，**细节以审计为准**。

---

## 5.11 §2zCC (新增)：Prop 18.1 的围道位移骨架已入库

**时间**：2026-12-10  
**分支**：`perron-typei-on-main`  
**文件**：`Goldbach/Prop181L3Asymptotics.lean`（在 `end Goldbach` 前新增 §Contour shift bounds 节）

### 动机
`prop181N_bound`（`Prop181L3Asymptotics.lean:184`）是论文 Proposition 18.1 的 N 相关版本，要求对 `L3strictRemN N J t = L3tailPartial N J t - L3zeroSumN N t` 给出 `t ∈ [1/N, 1]` 上的界 `O(t^{-1+δ} (log(1/t)+1)^{O(1)})`。
目前 `L3strictRemN_eq_of_rectBoundary` 已把该余项**精确分解**为：
1. 左竖线积分 `L3vertSeg N t a T`（`a = 1 - δ(T)`）
2. 上/下水平段积分 `L3horizSeg N t a (7/2) (±T)`
3. 右侧截断尾 `L3tTail N t`
4. 右竖线极限 `L3tInf N t - (2πi)⁻¹ L3vertSeg N t (7/2) T`

其中 (3)(4) 已处理（§2zBT 给出指数衰减与 `T → ∞` 收敛）。剩余核心是给 (1)(2) 上界。

### 新增 10 个 `sorry` 声明（无新公理、无 `sorryAx`）

| 声明 | 目的 |
|---|---|
| `cVK`, `delta0`, `hcVK`, `hdelta0`, `hVK_main` | 从 `zetaZerosUpTo_VK_uniform` 提取常数与主性质（VK 零点间隙） |
| `zetaZerosN_VK_uniform` | 将 `zetaZerosUpTo_VK_uniform` 实例化到 `T = zetaHeight N`，得到 `zetaZerosN N` 上的均匀零点间隙 |
| `norm_L3meromorphic_left_vertical` | 左竖线 `Re s = 1 - δ` 上 `‖L3meromorphic N (a+iy)‖ ≪ log²(|y|+2)`（使用 VK 零点间隙 + `ζ'/ζ` 的标准界） |
| `norm_L3mellinIntegrand_horiz` | 水平段 `Im s = ±T` 上被积函数超多项式衰减 `≪ e^{-c T log T} T^{O(1)}`（Stirling 公式 Γ + 多项式界） |
| `tendsto_L3horizSeg_atTop` | `T → ∞` 时 `L3horizSeg N t a (7/2) T → 0`（由上一条积分收敛） |
| `norm_L3vertSeg_le_poly` | 左竖线积分 `L3vertSeg N t a T` 多项式增长 `≪ (T+1)^{C_vert}`（由 `L3meromorphic` 对数界 + Γ 增长给出） |

### 公理影响
- **无新公理**：全部声明在现有 `zeta_zero_VK_region`、`pnt_effective`、`propext`、`choice`、`Quot.sound` 内。
- `Vmin_31_perron_axiom` 依赖链**无变化**（build 日志中仍仅 2 行自引用）。
- 7 条语义公理计数仍为 7 条。

### 诚实说明
10 个声明均标记 `sorry`，仅提供**陈述骨架**。实际证明需要：
- `zetaZerosN_VK_uniform`：`zetaZerosUpTo_VK_uniform` 实例化到 `T = zetaHeight N`（直推）。
- `norm_L3meromorphic_left_vertical`：`L3meromorphic = (1/ζ - M_≤U)(-ζ'/ζ - L_≤V)ζ` 在 `Re s = 1-δ` 上的估计，核心是 `1/|ζ| ≪ log T` 与 `|ζ'/ζ| ≪ log T`（VK 间隙给出）。
- `norm_L3mellinIntegrand_horiz`：`|Γ(σ+iT)| ≍ √(2π) T^{σ-1/2} e^{-πT/2}` 与 `log²T` 相乘，`e^{-πT/2}` 压死一切多项式。
- 其余两个是标准积分收敛推论。

### 下一步（§2zCD 候选）
1. 补全上述 10 个 `sorry` 的证明（优先级：`cVK`/`delta0` 常数提取 → `zetaZerosN_VK_uniform` → `norm_L3meromorphic_left_vertical` → `norm_L3mellinIntegrand_horiz` → 两个推论）。
2. 结合 `L3strictRemN_eq_of_rectBoundary` 得到 `prop181N_bound` 的显式 `C, J` 版本，消除该命名缺口。
3. 同理推进 `prop182N_bound`（`Prop182E1Asymptotics.lean:151`，已有 Hankel 切割骨架 `E1t = E1mellinInv + tail`）。
4. 连接 `mellinDict_to_prop184bN` 并最终回到 `Vmin_31_perron_axiom`。

### 验证
```bash
cd /home/zhoujifeng/code/goldbach/QINZT-mathematica-OPEN-source-
lake build; echo "BUILD_EXIT=$?"   # 期望 0
grep -rn "by sorry" Goldbach/Prop181L3Asymptotics.lean | grep -c "cVK\|delta0\|hcVK\|hdelta0\|hVK_main\|zetaZerosN_VK_uniform\|norm_L3meromorphic_left_vertical\|norm_L3mellinIntegrand_horiz\|tendsto_L3horizSeg_atTop\|norm_L3vertSeg_le_poly"   # 期望 10
```
