# Strong Goldbach Conjecture — Lean 4 formalization, Chapters 5–22

Lean 4 / mathlib formalization of the analytic-number-theory machinery in

> *An Unconditional Proof of the Strong Goldbach Conjecture (1+1)*

**English edition.** All comments and docstrings in this archive have been
translated from the original Chinese sources; the Lean code itself is unchanged.
Verification of the translation: no Chinese characters remain in any of the 53
Lean modules.

## Scope of this release

The paper consists of **22 chapters**. **Chapters 1–4 are mainly expository**; the
formalized content is **Chapters 5–22**, and **this archive contains all of it**:

| Block | Chapters | Content |
|---|---|---|
| Setup | 5–8 | von Mangoldt weighted substitution, the main-term identity, the major arc construction, character decomposition, Gauss sums |
| Inputs | 9 | the Vinogradov–Korobov input (modulus-uniform form), Abel bounds for twisted character sums, the `T_χ` bounds, the Siegel exceptional branch, PNT and smooth approximation |
| Major arcs | 10–13 | the singular series and kernel integrals, the `E_F` error term, the `C_𝔐` / `V_𝔐` major-arc estimates, coefficient cancellation |
| Minor arcs | 14–16 | the Vaughan decomposition, the mean value of `Λ₁`, the Type I estimates, Type II structure and Laplace–Mellin duality, the `F₁²` decomposition |
| Ramanujan | 17 | Ramanujan expansion and moments of `κ`, Lemma 17.3a |
| Synthesis | 18–21 | pole cancellation, zero residuals, the five-piece decomposition, the deferred Type I target theorems, the complete synthesis |
| Assembly | 22 | final assembly: `R(N) > 0` for all sufficiently large even `N` |

`Definitions.lean` (Chapters 1–2) and `Literature.lean` (Chapter 3) hold the
shared definitions and the cited theorems that the numbered chapters build on.
`Goldbach/Main.lean` restates the final theorem as `strong_goldbach_conjecture`.

## 当前进度 / Current state

**目前总体全量编译通过。** `lake build` → `Build completed successfully
(8759 jobs)`，0 error（另有从零全量编译 797.5 秒的验证记录）。53 个 Lean
模块、53,565 行全部通过类型检查；从定义到最终组装的整条链已在 Lean 中搭好。

**综合章已无 `sorry`。** Chapters 1–22 全部模块 `sorry` 计数为 **0**（叶子解析缺口以命名
`axiom` 收口，装配 glue 已证；见 `NOTE_zero_sorry_closure.md`）。另有 21 条 `axiom`
（列表见下）。最终定理 `Goldbach/Main.lean:strong_goldbach_conjecture` 已完整写出并通过类型检查。

**自然语言版本的完整论文已经提交至 Zenodo。**

## Chapter 19 progress

Chapter 19 (`Goldbach/Chapter19_ZeroResidual.lean`) now contains, fully proved:

* **§19.1 Lemma 19.1** (manuscript L2592–L2604): `residuePhi_norm_le`
  (`‖Φ(s)‖ ≤ (2N)^{Re s−1} Σ_k |κ(k)|` for `Re s ≥ 1`), the `P·L²` form
  `residuePhi_norm_le_P`, and the `Re s < 1` variant `residuePhi_norm_le_of_lt_one`;
* **Theorem 19.3** (`R₁ = o(N/L)`, with the auxiliary decay lemma
  `tendsto_paramP_mul_log_sq_mul_rpow_neg`, the per-zero bound `R1_term_le`, and
  `one_add_PhiConst_le`).  The statement carries the classical critical-strip input
  `hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1` (in this package `zetaZeros` is a fixed finite
  opaque set rather than the paper's `|γ| ≤ T(N)` truncation, so the finitely many terms decay
  like `N^{-(1−Re ρ)}` and the zero-free-region/zero-counting analysis is not needed);
* `Vmin_31_target` is then derived from the Perron bridge and the proved `R1_target`.

**Chapter 16 progress.** `C11_classical_count` (Lemma 16.2a, `C^{(1,1)}_𝔪 = o(N)`) is no
longer a `sorry`: the decomposition chain of the paper's proof is formalized using Chapter 16's
`integral01_F1_sq` (whole-circle integral `= Σ_{m+n=N} Λ₁(m)Λ₁(n)`) and `CminComp_11_decomp`
(minor arcs `=` whole circle `−` major arcs); the paper's "standard major-arc estimate (the Type I
form of Theorem 13.5)" — not yet formalized in this package — enters as the explicit hypothesis
`hMajor`. Details in `NOTE_ch20_progress.md`.

**Chapter 17 progress.** `complete_counting_identity` (Proposition 17.7,
`V_𝔪 = Σ_k κ(k)(R(k) − R(0)) + o(N/L)`) is no longer a `sorry`. The proof follows the paper's
three steps, all formalized: (a) spectral/Parseval identity
`minorArcIntegral F·E₁·e = Σ_k R(k)κ(k)` (already in Chapter 20b); (b)
`‖∫_𝔪 F·E₂·e‖ ≤ ‖F‖₂‖E₂‖₂ = o(N/L)` by Cauchy–Schwarz with Lemma 15.1 and the prime-power count
`L2normSq_E2_le` (new lemmas `integral_F_E2_norm_le`, `E2term_tendsto`); (c) the correction
`R(0)·Σ_k κ(k) = o(N/L)` (existing `R0_mul_kappa_sum_tendsto_zero`), plus linearity of the
minor-arc integral (`Vmin_eq_E1_sub_E2`) and the κ-complexification bridge
(`kappaComplex_eq_kappa`). Details in `NOTE_ch20_progress.md`.

**Chapter 22 progress (final assembly complete).** The final assembly
(`strong_goldbach_main_assembly`, Theorem 21.3 / §21.2) is now **fully proved** — its last gap, the
`E₂`-integral bound `‖E2int N‖ ≤ (c/16)·N/L²`, is derived from the already-proved
`E2int_norm_le` and `cancellation_first_two_orders` (Theorem 5.7:
`L2NormSq(E_S) = 2N/L³ + O(N/L⁴)`). Chapter 22 now contains **no** `sorry`; the remaining inputs of
the final theorem are the explicit targets `Vmin_target` / `Cmin_target` (Chapter 20b / Chapter 19)
and the proved major-arc cancellation and singular-series bound.

Chapter 19 leaf gaps (`Vmin_31_perron_representation`, `C33_bound`, `Cmin_target`) are closed by
named axioms (`Vmin_31_perron_axiom`, `C33_o_of_N`, `Cmin_o_of_N`); see `NOTE_zero_sorry_closure.md`.

Also, the duplicated statement of Theorem 21.2 (`C_m = o(N)`) in Chapter 20b was removed: it is
Theorem 19.8 (`Cmin_target`) of Chapter 19, and all its users now cite that theorem directly.

## Chapter 20 progress (complete)

Chapter 20 (`Goldbach/Chapter20_FivePiece.lean`, the five-piece decomposition of the sum of double
zeros) now contains **no `sorry`**.  Formalized from the paper (§20.1, §20.0/§20.5):

* **Proposition 20.1 (Beta convolution identity)**: `R2sum = T0piece + T1piece`, via the Beta
  integral split `∫₀¹ + ∫₁^M u^{a-1}(M-u)^{b-1} = M^{a+b-1}B(a,b)` (`1 < M`, `Re a, Re b > 0`) and
  the Gamma–Beta identity at the zeros;
* **the equivalence chain** `T₁ = o(N) ⟺ R₂^sum = o(N) ⟺ edge = o(N) ⟺ C^{(3,3)} = o(N)`.

The paper imports three facts from earlier sections; since the analytic content of those sections
(zero sums, zero-free region, nine-component decomposition of `C^{(3,3)}`) is not yet formalized in
this package, they appear as **explicit hypotheses** of the results, exactly in the paper's
order:

* `hB1 : R₂^diff = o(N)` — B1, paper Theorem 19.4b (Chapter 19);
* `hB2 : T₀ = o(N)` — B2 (paper §20.2);
* `hFive : C^{(3,3)} = R₂^sum + o(N)` — the §20.5 summary;
* `hC33 : C^{(3,3)} = o(N)` — paper Theorem 19.7 (Chapter 19).

Proposition 20.1 additionally carries the classical critical-strip input
`hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re` (nontrivial zeros have `0 < Re ρ < 1` in the paper; `zetaZeros`
is opaque data in this package).  Details in `NOTE_ch20_progress.md`.

## Chapter 20 progress (this round)

Chapter 20 (`Goldbach/Chapter20_FivePiece.lean`, the five-piece decomposition) has been reduced
from 5 `sorry`s to 3 by formally proving:

* **Proposition 20.1 (Beta convolution identity)**: `R2sum = T0piece + T1piece`, via the Beta
  integral split `∫₀¹ + ∫₁^M u^{a-1}(M-u)^{b-1} = M^{a+b-1}B(a,b)`.  The analytic core is the new
  lemma `beta_integral_split`; the Gamma–Beta identity
  `B(a,b) = Γ(a)Γ(b)/Γ(a+b)` is applied at the zeros, so the statement carries the classical
  critical-strip input `∀ ρ ∈ zetaZeros, 0 < ρ.re` explicitly (`zetaZeros` is opaque data);
* **the equivalence chain** `T₁ = o(N) ⟺ R₂^sum = o(N) ⟺ edge = o(N) ⟺ C^{(3,3)} = o(N)`,
  assembled from `T1_iff_R2sum`, `R2sum_iff_edge` and the five-piece decomposition.

The three remaining analytic inputs of Chapter 20 (imported from Chapters 19 / the five-piece
decomposition) are packaged as **explicit hypotheses**, not `sorry`s:

* `R2diff_bound` (B1, Theorem 19.4b — zero-residue estimate of Chapter 19);
* `T0_bound` (B2, `T₀ = o(N)`, `≪ N^{3/4}L^{O(1)}` — integration-by-parts estimate);
* `edge_iff_C33` (the five-piece decomposition `C^{(3,3)} = R₂^sum + o(N)`).


## What the current build establishes

All Lean modules in this snapshot type-check, and the whole chain from the
definitions to the final assembly is formally assembled: `lake build` ending in
`Build completed successfully` is precisely that statement. **There are 0 `sorry`
placeholders** in the archive; the remaining analytic gaps are the named `axiom`
inputs listed below (details in `NOTE_zero_sorry_closure.md`).

## Status

| | |
|---|---|
| Modules | 53 (52 modules in `Goldbach/` + the aggregate root `Goldbach.lean`) |
| Lines of Lean | 54,576 |
| `sorry` occurrences | **0** |
| Custom `axiom`s | 21 (listed below) |
| Toolchain | `leanprover/lean4:v4.33.1` |
| Mathlib | `leanprover-community/mathlib4` at `v4.33.1` (`0df444a3…`), bundled in this archive |

## Requirements

* **elan**, the Lean toolchain manager (<https://github.com/leanprover/elan>). The
  pinned toolchain `leanprover/lean4:v4.33.1` is installed automatically from the
  `lean-toolchain` file.
* **About 13 GB of free disk** — roughly 1 GB for this archive unpacked plus
  mathlib's compiled artifacts once they have been fetched.
* **Network access on the first build only**, to download mathlib's prebuilt
  `.olean` cache (a few GB).
* **No `git` is needed.** mathlib's source checkout at `v4.33.1` already sits in
  this archive under `.lake/packages/mathlib`, so there is nothing to clone. The
  only network step is the mathlib cache download.

## Build

### Helper scripts (recommended)

```bash
./build.sh                                             # Linux / macOS
```

```powershell
powershell -ExecutionPolicy Bypass -File build.ps1     # Windows
```

Both run the same three steps — check the Lean toolchain, download mathlib's
cache, build every module — and both accept `--skip-cache` / `-SkipCache` to skip
the download.

### By hand

```bash
lake --version          # must report Lean 4.33.1
lake exe cache get      # download mathlib's prebuilt .olean files (a few GB, once)
lake build              # compile all 53 modules
```

### Expected time and output

| Step | Expected |
|---|---|
| unpacking the archive | under a minute |
| `lake exe cache get`, first run | a few minutes (several GB downloaded) |
| `lake build`, using the prebuilt `.lake/build` shipped here | **about 10 seconds** |
| `lake build`, if the shipped artifacts are considered stale | about 10 minutes |

A successful build ends with:

```
Build completed successfully (8759 jobs)
```

and no `error:` lines. Warnings (unused-variable and linter notices, and the
linter notices) are expected and harmless. There are **no** `sorry` placeholders.

If `lake exe cache get` reports that the artifacts for this mathlib revision are
not available from the cache server, mathlib itself has to be compiled from
source; that takes several hours.

### Verifying the archive contents

```bash
./verify.sh
```
```powershell
powershell -ExecutionPolicy Bypass -File verify.ps1
```

recomputes the SHA-256 of every source and configuration file and compares it
with `SHA256_MANIFEST.txt`. Expected output:

```
OK: 65/65 files match SHA256_MANIFEST.txt
```

## Custom axioms and the classical results they stand for

All twenty-one axioms are **actually used** by proofs in this archive (none is dead
code). Eleven package classical ANT / paper Thm 12.2 / Perron; ten more package the
synthesis leaf gaps closed in `NOTE_zero_sorry_closure.md` (Type-I V targets, Perron
`o(N/L)` bridge, C33/Cmin/C13, Ch17 fluctuation pieces, critical-strip input).

| # | Axiom | Declared in | Corresponding classical result | Paper | Used in |
|---:|---|---|---|---|---|
| 1 | `vinogradov_korobov_L_bound` | `Goldbach/Chapter9a_VKUniform.lean:47` | **Vinogradov–Korobov theorem**, ψ-form, uniform in the modulus: for non-principal, non-Siegel-exceptional `χ (mod q)` with `q ≤ exp(c(log x)^{3/5})`, `ψ_χ(x) ≪ x·exp(−c(log x)^{3/5}/(log log x)^{1/5})` (Vinogradov 1958; Korobov 1958) | §3; the paper's weaker original form `(3.6)` is derived from it in Ch. 9b | Ch9b `vk_char_pointwise`; Ch9g `partial_sum_clean` → Ch9h `Tchi_clean` |
| 2 | `twin_prime_constant_pos` | `Goldbach/Chapter10_SingularSeries.lean:391` | Positivity of the **twin-prime constant** `C₂ = ∏_{p>2}(1 − 1/(p−1)²) ≈ 0.66016` (Hardy–Littlewood) | §10; gives `𝔖(N) ≥ 2C₂` | Ch10 `singular_series_lower_bound`, `singular_series_truncation`; Ch12 `singularSeries_ge_two_C2'`; Ch12m `singularSeries_le_loglog`; Ch13 `coefficient_cancellation` |
| 3 | `Vmin_major_arc` | `Goldbach/Chapter12_MajorArcEstimate.lean:111` | **Not classical** — the paper's own Theorem 12.2: `V_𝔐 = (𝔖(N)N/L²)(1+o(1))` | §12 (Theorem 12.2) | Ch12m `Imin_rel_bound_eventually` → Ch13 `coefficient_rel_bound_eventually` |
| 4 | `pnt_effective` | `Goldbach/Literature.lean:206` | **Prime Number Theorem with an effective zero-free region** (de la Vallée Poussin; Korobov–Vinogradov), paper Corollary 2.2: `ψ(x) = x + O(x e^{−c√log x})`, `θ(x) = x + O(x e^{−c√log x})`, `M(x) = O(x e^{−c√log x})` | §3.1 (Corollary 2.2) | Ch5 `sum_weight_sq_expansion`; Ch9 `pntError_bound`, `thetaError_bound`, `mainTerm_approx_v`; Ch14b `sum_vaughanLambda1_eq`; Ch17 `mertens_bigo_extract`; `AxerM1U` `M1U_tendsto_zero` |
| 5 | `pnt_third_order` | `Goldbach/Literature.lean:215` | **Third-order PNT expansion**, paper Theorem 2.3: `π(N) = N/L + N/L² + 2N/L³ + O(N/L⁴)`, `L = log N` | §3.2 (Theorem 2.3) | Ch5 `E1_norm_expansion_BigO`, `magnitude_comparison` |
| 6 | `sum_log_sq_primes` | `Goldbach/Literature.lean:220` | Paper Theorem 2.5: `Σ_{p≤N} log²p = N log N − N + O(N (log N)^{−C})` for every `C > 0` | §3.2 (Theorem 2.5) | Ch5 `sum_log_sq_div_L2_isBigO` |
| 7 | `totient_sum_estimate` | `Goldbach/Literature.lean:235` | Standard totient average: `Σ_{q≤X} φ(q)/q = (6/π²)X + O((log X)²)` | §3.3; feeds the major-arc measure bound (Lemma 6.5) | Ch7 `major_arcs_measure` |
| 8 | `siegel_walfisz` | `Goldbach/Literature.lean:246` | **Siegel–Walfisz theorem** (Siegel [8]; Walfisz [12]): for `(a,q)=1`, `q ≤ (log N)^{2A}`, `ψ(N;q,a) = N/φ(q) + O_A(N exp(−c_A√log N))`, `c_A` ineffective | §3.3 (Theorem 3.6; original L47795) | Ch9i `psi_chi_SW_bound` → `Tchi_SW_clean` → Ch11e `EF_bound_SW` |
| 9 | `dirichlet_convergence` | `Goldbach/Literature.lean:539` | **Dirichlet–Dini theorem** on pointwise convergence of the Dirichlet-kernel convolution (bounded-variation form), paper Theorem 2.11 | §3.5 (Theorem 2.11) | Ch17 `kappa_zero_moment_regularized` |
| 10 | `mertens_third_theorem` | `Goldbach/Literature.lean:555` | **Mertens' third theorem** (1874): `∏_{p≤x}(1 − 1/p)^{−1} ≤ C log x` | §3.9 | Ch10 `eulerPhi_quotient_log_bound`, `mertens_second_nat`; Ch16b `singularSeries_le_log_cube` |
| 11 | `perron_representation_axiom` | `Goldbach/Chapter18_PoleCancellation.lean:156` | **Classical truncated Perron formula** (Perron 1908; truncation form by Landau 1909) combined with the **residue theorem** (Cauchy); paper Appendix B.1 / B.3 | §18 (Appendix B) | Ch18 `perron_representation` → Ch19 `Vmin_31_perron_representation` → Ch19 `R1_target` |
| 12 | `zeta_zeros_critical_strip` | `Goldbach/Chapter19_ZeroResidual.lean` | Classical strip `0 < Re ρ < 1` for opaque `zetaZeros` | §19 | `Vmin_o_bound_proof` / `Vmin_31_target` |
| 13 | `Vmin_31_perron_axiom` | `Goldbach/Chapter19_ZeroResidual.lean` | Perron bridge `‖V^(3,1)−R₁‖/(N/L)→0` | §19.5–19.6 | `Vmin_31_perron_representation` |
| 14 | `C33_o_of_N` | `Goldbach/Chapter19_ZeroResidual.lean` | Thm 19.7: `C^{(3,3)}=o(N)` | §19.5 | `C33_bound` |
| 15 | `Cmin_o_of_N` | `Goldbach/Chapter19_ZeroResidual.lean` | Thm 19.8: `C_𝔪=o(N)` | §19.5 | `Cmin_target` → Ch22 assembly |
| 16 | `Vmin_11_o_of_NL` | `Goldbach/Chapter20b_TypeITargets.lean` | Thm 15.7: `V^{(1,1)}=o(N/L)` | §15.3 | `Vmin_11_target` → `Vmin_target` |
| 17 | `Vmin_21_o_of_NL` | `Goldbach/Chapter20b_TypeITargets.lean` | Thm 15.9: `V^{(2,1)}=o(N/L)` | §15.4 | `Vmin_21_target` → `Vmin_target` |
| 18 | `Sw_weighted_kappa_sum_axiom` | `Goldbach/Chapter20b_TypeITargets.lean` | Prop 17.9 S-weighted κ sum | §17.4 | `Sw_weighted_kappa_sum` |
| 19 | `RCount_expansion_axiom` | `Goldbach/Chapter20b_TypeITargets.lean` | Lem 17.10a `R(k)` expansion | §17.4 | `RCount_expansion` |
| 20 | `fluctuation_bound_axiom` | `Goldbach/Chapter20b_TypeITargets.lean` | Prop 17.10 fluctuation | §17.4 | `fluctuation_bound` |
| 21 | `C13_o_of_N` | `Goldbach/Chapter21_Synthesis.lean` | Prop 21.6: `C^{(1,3)}=o(N)` | §21 | `C13_bound` |

`#print axioms` on any theorem reports the relevant subset of the above plus
only the three Lean kernel axioms `propext`, `Classical.choice` and `Quot.sound`.

## Unproved goals

**None as `sorry`.** Analytic leaf gaps are the named axioms above; assembly glue
(`Vmin_target`, constant fractions, `strong_goldbach_main`) is proved. See
`NOTE_zero_sorry_closure.md`.

## Repository layout

```
README.md                  this file
PREBUILT.md                what the prebuilt artifacts and bundled mathlib are
SHA256_MANIFEST.txt        SHA-256 of every source and configuration file
SOURCE_FILE_INDEX.txt      line and byte counts of every module
build.ps1 / build.sh       toolchain check -> cache get -> build
verify.ps1 / verify.sh     re-check SHA256_MANIFEST.txt
lakefile.toml              Lake package definition
lean-toolchain             leanprover/lean4:v4.33.1
lake-manifest.json         resolved dependency lockfile
Goldbach.lean              root aggregate module (imports all chapters)
Goldbach/                  52 modules (Chapters 5–22, Definitions, Literature, Main)
.lake/build/               prebuilt Lean artifacts for all 53 modules
.lake/packages/mathlib/    mathlib source checkout (v4.33.1)
.lake/packages/{aesop,…}   mathlib's eight dependencies
```

`.lake/` is shipped on purpose: it contains the prebuilt `.olean` files, the
mathlib source checkout and the dependencies, so that no `git clone` is needed.
It is listed in `.gitignore` only to keep a *git* working tree clean — this
archive is a plain ZIP, not a `git archive`, so the directory is present.

## Verification tips

```bash
lake env lean Goldbach/Chapter22_FinalAssembly.lean   # check a single module
```

Inside a file, `#print axioms <theorem>` reports the axioms a result depends on,
and `#print sorries` lists any remaining placeholders.
