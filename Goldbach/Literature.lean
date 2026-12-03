import Goldbach.Definitions
import Goldbach.Chapter8_CharacterDecomposition
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Chapter 3: Theorems Cited in This Paper

Literature layer (paper §3.1–3.9). These are the *external* results the paper
cites rather than proves. Deep analytic results (zero-free region, Siegel–Walfisz,
effective Mertens) are stated as axioms (genuine external assumptions); the
elementary identities (Möbius convolution, Ramanujan sum, Parseval, Dirichlet
kernel, character orthogonality, Gauss sums) are provable and left as
`theorem` placeholders to be filled from Mathlib.
-/

open scoped BigOperators
open Classical

noncomputable section

/-- `f = O(g)` (as `x → ∞`): there exist `C > 0` and `x₀` with `|f x| ≤ C·|g x|` for all `x ≥ x₀`. -/
def BigO (f g : ℝ → ℝ) : Prop :=
  ∃ C x₀ : ℝ, 0 < C ∧ ∀ x : ℝ, x₀ ≤ x → |f x| ≤ C * |g x|

/-- `f = O(g)` for `ℕ`-valued asymptotics (as `N → ∞`): `∃ C > 0, ∀ᶠ N, |f N| ≤ C·g N`. -/
def natBigO (f g : ℕ → ℝ) : Prop :=
  BigO (fun x : ℝ => f (Nat.floor x)) (fun x : ℝ => g (Nat.floor x))

lemma BigO_add {f1 f2 g : ℝ → ℝ} (h1 : BigO f1 g) (h2 : BigO f2 g) :
    BigO (fun x => f1 x + f2 x) g := by
  rcases h1 with ⟨C1, x1, hC1, h1⟩
  rcases h2 with ⟨C2, x2, hC2, h2⟩
  refine ⟨C1 + C2, max x1 x2, by positivity, ?_⟩
  intro x hx
  have hx1 : x1 ≤ x := le_of_max_le_left hx
  have hx2 : x2 ≤ x := le_of_max_le_right hx
  calc
    |f1 x + f2 x| ≤ |f1 x| + |f2 x| := abs_add_le _ _
    _ ≤ C1 * |g x| + C2 * |g x| := add_le_add (h1 x hx1) (h2 x hx2)
    _ = (C1 + C2) * |g x| := by ring

lemma BigO_sub {f1 f2 g : ℝ → ℝ} (h1 : BigO f1 g) (h2 : BigO f2 g) :
    BigO (fun x => f1 x - f2 x) g := by
  rcases h1 with ⟨C1, x1, hC1, h1⟩
  rcases h2 with ⟨C2, x2, hC2, h2⟩
  refine ⟨C1 + C2, max x1 x2, by positivity, ?_⟩
  intro x hx
  have hx1 : x1 ≤ x := le_of_max_le_left hx
  have hx2 : x2 ≤ x := le_of_max_le_right hx
  calc
    |f1 x - f2 x| ≤ |f1 x| + |f2 x| := by
      simpa [sub_eq_add_neg, abs_neg] using (abs_add_le (f1 x) (-f2 x))
    _ ≤ C1 * |g x| + C2 * |g x| := add_le_add (h1 x hx1) (h2 x hx2)
    _ = (C1 + C2) * |g x| := by ring

lemma BigO_const_mul_left (c : ℝ) {f g : ℝ → ℝ} (h : BigO f g) :
    BigO (fun x => c * f x) g := by
  rcases h with ⟨C, x₀, hC, h⟩
  refine ⟨|c| * C + 1, x₀, by positivity, ?_⟩
  intro x hx
  calc
    |c * f x| = |c| * |f x| := abs_mul _ _
    _ ≤ |c| * (C * |g x|) := mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg c)
    _ ≤ (|c| * C + 1) * |g x| := by
      nlinarith [abs_nonneg (g x)]

lemma BigO_trans {f g h : ℝ → ℝ} (hfg : BigO f g) (hgh : BigO (fun x => |g x|) h) :
    BigO f h := by
  rcases hfg with ⟨C1, x1, hC1, hfg⟩
  rcases hgh with ⟨C2, x2, hC2, hgh⟩
  refine ⟨C1 * C2, max x1 x2, by positivity, ?_⟩
  intro x hx
  have hx1 : x1 ≤ x := le_of_max_le_left hx
  have hx2 : x2 ≤ x := le_of_max_le_right hx
  have hghx : |g x| ≤ C2 * |h x| := by simpa [abs_abs] using (hgh x hx2)
  calc
    |f x| ≤ C1 * |g x| := hfg x hx1
    _ ≤ C1 * (C2 * |h x|) := mul_le_mul_of_nonneg_left hghx (le_of_lt hC1)
    _ = (C1 * C2) * |h x| := by ring

/-- Standard estimate (Appendix F): `e^{-√log x} = O((log x)^{-4})`
    (exponential decay dominates the polynomial `(log x)⁻⁴`). Proved via
    `Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8` + substitution `u = √log x`. -/
theorem exp_neg_sqrt_log_isBigO :
    BigO (fun x => Real.exp (-Real.sqrt (Real.log x))) (fun x => (Real.log x) ^ (-4 : ℝ)) := by
  have hev : ∀ᶠ u in Filter.atTop, u^8 * Real.exp (-u) < 1 := by
    have hten : Filter.Tendsto (fun u : ℝ => u^8 * Real.exp (-u)) Filter.atTop (nhds 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8
    have h : ∀ᶠ u in Filter.atTop, |u^8 * Real.exp (-u)| < 1 := by
      simpa [Filter.eventually_atTop, dist_eq_norm, sub_zero] using
        ((Metric.tendsto_atTop.mp hten) 1 (by norm_num))
    exact h.mono (fun u hu => lt_of_le_of_lt (le_abs_self _) hu)
  have hsqrt : Filter.Tendsto (fun x : ℝ => Real.sqrt (Real.log x)) Filter.atTop Filter.atTop := by
    change Filter.Tendsto ((fun x : ℝ => √x) ∘ Real.log) Filter.atTop Filter.atTop
    exact Filter.Tendsto.comp Real.tendsto_sqrt_atTop Real.tendsto_log_atTop
  have hx : ∀ᶠ x in Filter.atTop, (Real.sqrt (Real.log x))^8 * Real.exp (-Real.sqrt (Real.log x)) < 1 :=
    hsqrt.eventually hev
  rcases (Filter.eventually_atTop.mp hx) with ⟨a, ha⟩
  refine ⟨1, max (Real.exp 8) a, by norm_num, ?_⟩
  intro x hx₀
  have hx_a : a ≤ x := le_of_max_le_right hx₀
  have hx_exp : Real.exp 8 ≤ x := le_of_max_le_left hx₀
  have hxpos : 0 < x := by linarith [Real.exp_pos 8, hx_exp]
  have hlog : 8 ≤ Real.log x := by
    rw [← Real.exp_log hxpos] at hx_exp
    exact Real.exp_le_exp.mp hx_exp
  have hlogpos : 0 < Real.log x := by linarith [hlog]
  have hsq : (Real.sqrt (Real.log x))^8 = (Real.log x)^4 := by
    rw [show (Real.sqrt (Real.log x))^8 = ((Real.sqrt (Real.log x))^2)^4 from by ring_nf]
    simp [Real.sq_sqrt hlogpos.le]
  have hlt : (Real.log x)^4 * Real.exp (-Real.sqrt (Real.log x)) < 1 := by
    rw [← hsq]
    exact ha x hx_a
  have hmain : Real.exp (-Real.sqrt (Real.log x)) ≤ (Real.log x) ^ (-4 : ℝ) := by
    rw [Real.rpow_neg hlogpos.le]
    rw [inv_eq_one_div]
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogpos 4)]
    simpa [mul_comm] using (le_of_lt hlt)
  simpa [one_mul] using (calc
    |Real.exp (-Real.sqrt (Real.log x))| = Real.exp (-Real.sqrt (Real.log x)) := abs_of_pos (Real.exp_pos _)
    _ ≤ (Real.log x) ^ (-4 : ℝ) := hmain
    _ = |(Real.log x) ^ (-4 : ℝ)| := by rw [abs_of_pos (Real.rpow_pos_of_pos hlogpos (-4 : ℝ))])

/-- Standard estimate (Appendix F), general `c > 0`: `e^{-c√log x} = O((log x)^{-4})`. -/
theorem exp_neg_c_sqrt_log_isBigO (c : ℝ) (hc : 0 < c) :
    BigO (fun x => Real.exp (-c * Real.sqrt (Real.log x))) (fun x => (Real.log x) ^ (-4 : ℝ)) := by
  have hc8 : 0 < c^8 := pow_pos hc 8
  have hev : ∀ᶠ u in Filter.atTop, u^8 * Real.exp (-u) < c^8 := by
    have hten : Filter.Tendsto (fun u : ℝ => u^8 * Real.exp (-u)) Filter.atTop (nhds 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8
    have h : ∀ᶠ u in Filter.atTop, |u^8 * Real.exp (-u)| < c^8 := by
      simpa [Filter.eventually_atTop, dist_eq_norm, sub_zero] using
        ((Metric.tendsto_atTop.mp hten) (c^8) hc8)
    exact h.mono (fun u hu => lt_of_le_of_lt (le_abs_self _) hu)
  have hsqrt : Filter.Tendsto (fun x : ℝ => Real.sqrt (Real.log x)) Filter.atTop Filter.atTop := by
    change Filter.Tendsto ((fun x : ℝ => √x) ∘ Real.log) Filter.atTop Filter.atTop
    exact Filter.Tendsto.comp Real.tendsto_sqrt_atTop Real.tendsto_log_atTop
  have hscaled : Filter.Tendsto (fun x : ℝ => c * Real.sqrt (Real.log x)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc hsqrt
  have hx : ∀ᶠ x in Filter.atTop, (c * Real.sqrt (Real.log x))^8 * Real.exp (-(c * Real.sqrt (Real.log x))) < c^8 :=
    hscaled.eventually hev
  rcases (Filter.eventually_atTop.mp hx) with ⟨a, ha⟩
  refine ⟨1, max (Real.exp 8) a, by norm_num, ?_⟩
  intro x hx₀
  have hx_a : a ≤ x := le_of_max_le_right hx₀
  have hx_exp : Real.exp 8 ≤ x := le_of_max_le_left hx₀
  have hxpos : 0 < x := by linarith [Real.exp_pos 8, hx_exp]
  have hlog : 8 ≤ Real.log x := by
    rw [← Real.exp_log hxpos] at hx_exp
    exact Real.exp_le_exp.mp hx_exp
  have hlogpos : 0 < Real.log x := by linarith [hlog]
  have hsq : (Real.sqrt (Real.log x))^8 = (Real.log x)^4 := by
    rw [show (Real.sqrt (Real.log x))^8 = ((Real.sqrt (Real.log x))^2)^4 from by ring_nf]
    simp [Real.sq_sqrt hlogpos.le]
  have hlt : (Real.log x)^4 * Real.exp (-c * Real.sqrt (Real.log x)) < 1 := by
    have hlt0 : (c * Real.sqrt (Real.log x))^8 * Real.exp (-(c * Real.sqrt (Real.log x))) < c^8 := ha x hx_a
    have hlt1 : c^8 * ((Real.sqrt (Real.log x))^8 * Real.exp (-c * Real.sqrt (Real.log x))) < c^8 := by
      rw [mul_pow] at hlt0
      rw [mul_assoc] at hlt0
      simpa [neg_mul] using hlt0
    have hlt2 : (Real.sqrt (Real.log x))^8 * Real.exp (-c * Real.sqrt (Real.log x)) < 1 := by
      nlinarith [hlt1, hc8]
    have hlt3 : (Real.log x)^4 * Real.exp (-c * Real.sqrt (Real.log x)) < 1 := by
      simpa [hsq] using hlt2
    exact hlt3
  have hmain : Real.exp (-c * Real.sqrt (Real.log x)) ≤ (Real.log x) ^ (-4 : ℝ) := by
    rw [Real.rpow_neg hlogpos.le]
    rw [inv_eq_one_div]
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogpos 4)]
    simpa [mul_comm] using (le_of_lt hlt)
  simpa [one_mul] using (calc
    |Real.exp (-c * Real.sqrt (Real.log x))| = Real.exp (-c * Real.sqrt (Real.log x)) := abs_of_pos (Real.exp_pos _)
    _ ≤ (Real.log x) ^ (-4 : ℝ) := hmain
    _ = |(Real.log x) ^ (-4 : ℝ)| := by rw [abs_of_pos (Real.rpow_pos_of_pos hlogpos (-4 : ℝ))])

/-- `BigO f g → BigO (h·f) (h·g)` (pointwise multiplication by the same function `h`). -/
lemma BigO_mul_left {f g h : ℝ → ℝ} (hf : BigO f g) :
    BigO (fun x => h x * f x) (fun x => h x * g x) := by
  rcases hf with ⟨C, x₀, hC, hf⟩
  refine ⟨C, x₀, hC, ?_⟩
  intro x hx
  calc
    |h x * f x| = |h x| * |f x| := abs_mul _ _
    _ ≤ |h x| * (C * |g x|) := mul_le_mul_of_nonneg_left (hf x hx) (abs_nonneg (h x))
    _ = C * |h x * g x| := by rw [abs_mul]; ring

/-- The prime counting function `π(x)`. -/
def primeCount (x : ℝ) : ℝ :=
  ((Finset.range (⌊x⌋₊ + 1)).filter (fun n => Nat.Prime n ∧ (n : ℝ) ≤ x)).card

/-- Chebyshev `θ(x) = ∑_{p ≤ x} log p`. -/
def chebyshevTheta (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime), Real.log (p : ℝ)

/-- Chebyshev `ψ(x) = ∑_{n ≤ x} Λ(n)`. -/
def chebyshevPsi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1), vonMangoldt n

/-- Mertens `M(x) = ∑_{n ≤ x} μ(n)`. -/
def mertensM (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1), moebius n

/-! ## §3.1 Prime number theorem (effective zero-free region) -/

/-- Corollary 2.2 (prime number theorem): `ψ(x) = x + O(x e^{-c√log x})` etc. External. -/
axiom pnt_effective :
    ∃ c : ℝ, 0 < c ∧
      BigO (fun x => chebyshevPsi x - x) (fun x => x * Real.exp (-c * Real.sqrt (Real.log x))) ∧
      BigO (fun x => chebyshevTheta x - x) (fun x => x * Real.exp (-c * Real.sqrt (Real.log x))) ∧
      BigO (fun x => mertensM x) (fun x => x * Real.exp (-c * Real.sqrt (Real.log x)))

/-! The results of §3.2 are derived from the effective Chebyshev estimate below. -/

/-! ## §3.3 Siegel–Walfisz -/

/-- Chebyshev ψ in an arithmetic progression: ψ(x;q,a) = Σ_{n≤x, n≡a (mod q)} Λ(n). -/
def chebyshevPsiAP (x : ℝ) (q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun n => n % q = a % q), vonMangoldt n

/-- Standard totient sum estimate: Σ_{q≤X} φ(q)/q = (6/π²)X + O(log² X). External
    (used for the major-arc measure Lemma 6.5). -/
axiom totient_sum_estimate :
    BigO (fun X : ℝ => (∑ q ∈ (Finset.range (⌈X⌉₊ + 1)).filter (fun q => 0 < q),
      (Nat.totient q : ℝ) / (q : ℝ)) - 6 / Real.pi ^ 2 * X)
      (fun X : ℝ => (Real.log X) ^ 2)

/-- Theorem 3.6 (Siegel–Walfisz; original L47795): for any `A > 0`, `q ≤ (log N)^{2A}`, `(a,q)=1`,
`ψ(N;q,a) = N/φ(q) + O_A(N exp(−c_A√log N))`, where `c_A > 0` depends on `A` and is **ineffective**.
Classical unconditional theorem (Siegel [8], Walfisz [12]); external axiom (approved by the user).

**Note**: since `q` varies with `N` in `q ≤ (log N)^{2A}`, the `BigO` form cannot express this,
so we use the **explicit inequality** form (constant `C`; the threshold is guaranteed jointly by `N ≥ 2` and `q ≤ (log N)^{2A}`). -/
axiom siegel_walfisz :
    ∀ A : ℝ, 0 < A →
      ∃ cA : ℝ, 0 < cA ∧ ∃ C : ℝ, 0 < C ∧
        ∀ q a : ℕ, Nat.Coprime a q → 2 ≤ q →
          ∀ N : ℕ, 2 ≤ N → (q : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 * A) →
            |chebyshevPsiAP (N : ℝ) q a - (N : ℝ) / (Nat.totient q : ℝ)|
              ≤ C * (N : ℝ) * Real.exp (-cA * Real.sqrt (Real.log (N : ℝ)))

/-- Dirichlet-character twisted von Mangoldt sum: Σ_{n≤x} χ(n)Λ(n). -/
def dirichletCharLSum (χ : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1), χ n * (vonMangoldt n : ℂ)

/-! ## §3.3 VK pointwise bound (for the faithful form see `Chapter9a_VKUniform`)

The old axiom (an over-broad form for arbitrary `χ : ℕ → ℂ`, false for the principal character) has been deleted;
the faithful version (original Theorem 3.7: `q ≤ P`, `χ ≠ χ₀`, at most one Siegel exception)
is defined in `Goldbach/VK.vinogradov_korobov_L_bound` (`Chapter9a_VKUniform.lean`).
-/

/-! ## §3.4 Parseval -/

/-- The n-th Fourier coefficient `aₙ = ∫₀¹ f(x)e(−nx)dx` (placeholder, deferred). -/
def unitFourierCoeff (f : ℝ → ℂ) (n : ℤ) : ℂ := realIntegral (fun x => f x * e (-(n : ℝ) * x))



/-! ## §3.5 Dirichlet kernel and Dirichlet's theorem -/

/-- The Dirichlet kernel `D_J(α) = ∑_{|k|≤J} e(kα) = ∑_{k=-J}^{J} e(kα)` (Theorem 2.10). -/
def dirichletKernel (J : ℕ) (α : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (2 * J + 1), e (((k : ℤ) - (J : ℤ) : ℝ) * α)
/-- (e x).re = cos(2πx) (Euler formula, real part). -/
lemma e_re (x : ℝ) : (e x).re = Real.cos (2 * Real.pi * x) := by
  rw [e]
  rw [show 2 * Real.pi * Complex.I * x = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I from by
    push_cast
    ring]
  rw [Complex.exp_ofReal_mul_I_re]

lemma dirichletKernel_re (J : ℕ) (α : ℝ) :
    (dirichletKernel J α).re = ∑ k ∈ Finset.range (2 * J + 1), Real.cos (2 * Real.pi * (((k : ℤ) - (J : ℤ) : ℝ) * α)) := by
  unfold dirichletKernel
  simp [e_re, Complex.add_re]



/-- (e x).im = sin(2πx) (Euler formula, imaginary part). -/
lemma e_im (x : ℝ) : (e x).im = Real.sin (2 * Real.pi * x) := by
  rw [e]
  rw [show 2 * Real.pi * Complex.I * x = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I from by
    push_cast
    ring]
  rw [Complex.exp_ofReal_mul_I_im]

/-- e(x/2)² = e(x) (half-angle, Fourier kernel square). -/
lemma e_half_sq (x : ℝ) : e (x / 2) ^ 2 = e x := by
  rw [pow_two]
  rw [e_add]
  congr 1
  ring

/-- (e(−x)).re = (e x).re (real part even symmetry). -/
lemma e_re_neg (x : ℝ) : (e (-x)).re = (e x).re := by
  rw [e_re, e_re]
  rw [← Real.cos_neg]
  congr 1
  ring

/-- (e(−x)).im = −(e x).im (imaginary part odd symmetry). -/
lemma e_im_neg (x : ℝ) : (e (-x)).im = -(e x).im := by
  rw [e_im, e_im]
  rw [← Real.sin_neg]
  congr 1
  ring

/-- e(x+1) = e(x) (periodicity, key for Fourier analysis). -/
lemma e_add_one (x : ℝ) : e (x + 1) = e x := by
  rw [e, e]
  push_cast
  ring_nf
  rw [Complex.exp_add]
  have h1 : Complex.exp (Real.pi * Complex.I * 2) = 1 := by
    rw [show (Real.pi * Complex.I * 2) = (2 * Real.pi * Complex.I) from by ring]
    simpa using (Complex.exp_int_mul_two_pi_mul_I 1)
  rw [h1]
  ring

/-- The norm of e(x) is always 1. -/
lemma e_norm (x : ℝ) : ‖e x‖ = 1 := by
  rw [e]
  simp [Complex.norm_exp]

/-- The normSq of e(x) is always 1. -/
lemma e_normSq (x : ℝ) : Complex.normSq (e x) = 1 := by
  rw [Complex.normSq_eq_norm_sq]
  rw [e_norm x]
  norm_num

/-- e(x)·e(−x) = 1 (unit modulus). -/
lemma e_mul_e_neg (x : ℝ) : e x * e (-x) = 1 := by
  rw [e_add]
  simp [e]

/-- e(−(x·y)) = e((−x)·y) (neg_mul alignment). -/
lemma e_neg_mul (x y : ℝ) : e (-(x * y)) = e ((-x) * y) := by
  congr 1
  ring

/-- e(−x) = (e x)⁻¹ (complex exponential reciprocal). -/
lemma e_inv (x : ℝ) : e (-x) = (e x)⁻¹ := by
  exact eq_inv_of_mul_eq_one_right (e_mul_e_neg x)

/-- e(x−y) = e(x)/e(y) (complex exponential difference). -/
lemma e_sub (x y : ℝ) : e (x - y) = e x / e y := by
  rw [sub_eq_add_neg, ← e_add, e_inv y]
  rfl

/-- e(x)−1 = e(x/2)·(e(x/2)−e(−x/2)) (sine decomposition, key for kernel integrals/bounds). -/
lemma e_sub_one_factor (x : ℝ) : e x - 1 = e (x / 2) * (e (x / 2) - e (-(x / 2))) := by
  rw [mul_sub]
  rw [e_add]
  rw [e_mul_e_neg (x / 2)]
  ring_nf

/-- ‖(x : ℂ)‖ = |x| (complex norm of a real). -/
lemma norm_ofReal_eq_abs (x : ℝ) : ‖(x : ℂ)‖ = |x| := by
  rw [Complex.norm_def, Complex.normSq_ofReal]
  rw [← pow_two]
  exact Real.sqrt_sq_eq_abs x



/-- e(x)^n = e(n·x) (power homomorphism). -/
lemma e_pow (x : ℝ) (n : ℕ) : e x ^ n = e ((n : ℝ) * x) := by
  rw [e, e]
  push_cast
  rw [← Complex.exp_nat_mul (2 * Real.pi * Complex.I * x) n]
  congr 1
  ring



/-- e(x) ≠ 0 (complex exponential nonzero). -/
lemma e_ne_zero (x : ℝ) : e x ≠ 0 := by
  rw [e]
  exact Complex.exp_ne_zero _

/-- e(x+n) = e(x) (ℕ periodicity). -/
lemma e_add_nat (x : ℝ) (n : ℕ) : e (x + (n : ℝ)) = e x := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      rw [e_add_one (x + (n : ℝ))]
      exact ih

/-- e(x+n) = e(x) (ℤ periodicity). -/
lemma e_add_int (x : ℝ) (n : ℤ) : e (x + (n : ℝ)) = e x := by
  rw [← e_add]
  have hn : e ((n : ℤ) : ℝ) = 1 := by
    rw [e]
    rw [show (2 * Real.pi * Complex.I * ((n : ℤ) : ℝ)) = ((n : ℤ) * (2 * Real.pi * Complex.I)) from by
      push_cast
      ring
    ]
    exact Complex.exp_int_mul_two_pi_mul_I n
  rw [hn]
  ring

/-- Dirichlet kernel at J=0: D_0(α) = e(0) = 1. -/
lemma dirichletKernel_zero (α : ℝ) : dirichletKernel 0 α = (1 : ℂ) := by
  unfold dirichletKernel
  simp [e]
/-- The geometric-series form of the Dirichlet kernel (for `e α ≠ 1`). -/
lemma dirichletKernel_geom (J : ℕ) (α : ℝ) (hα : e α ≠ 1) :
    dirichletKernel J α = e (-(J : ℝ) * α) * (e (((2 * J + 1 : ℕ) : ℝ) * α) - 1) / (e α - 1) := by
  unfold dirichletKernel
  rw [Finset.sum_congr rfl (fun k hk => by
    show e (((k : ℤ) - (J : ℤ) : ℝ) * α) = e ((k : ℝ) * α) * e (-(J : ℝ) * α)
    rw [show e (((k : ℤ) - (J : ℤ) : ℝ) * α) = e ((k : ℝ) * α + (-(J : ℝ) * α)) from by congr 1; push_cast; ring]
    rw [e_add]
  )]
  rw [← Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun k hk => e_nat_mul k α)]
  rw [geom_sum_eq hα (2 * J + 1)]
  rw [← e_nat_mul (2 * J + 1) α]
  ring_nf

/-- `e(x) - e(-x) = 2i·sin(2πx)` (sin bridge, `Complex.sin` form). -/
lemma e_sub_e_neg_sin (x : ℝ) : e x - e (-x) = (2 * Complex.I) * Complex.sin (2 * Real.pi * x) := by
  unfold e
  rw [Complex.sin]
  ring_nf
  rw [Complex.I_sq]
  have h : Complex.exp (↑Real.pi * Complex.I * ↑(-x) * 2) = Complex.exp (-(↑Real.pi * Complex.I * ↑x * 2)) := by
    congr 1
    push_cast
    ring
  rw [h]
  ring_nf



/-- `e(x) - e(-x) = 2i·sin(2πx)` (sin bridge, `Real.sin` form). -/
lemma e_sub_e_neg (x : ℝ) : e x - e (-x) = (2 * Complex.I) * (Real.sin (2 * Real.pi * x) : ℂ) := by
  rw [e_sub_e_neg_sin]
  congr 1
  simp [Complex.sin]
/-- ‖e(x)−1‖ ≤ 2π|x| (key bound for |v(β)| ≤ N). -/
lemma e_sub_one_norm_le (x : ℝ) : ‖e x - 1‖ ≤ 2 * Real.pi * |x| := by
  rw [e_sub_one_factor x]
  rw [norm_mul, e_norm (x / 2)]
  rw [e_sub_e_neg (x / 2)]
  rw [norm_mul, norm_mul]
  rw [norm_ofReal_eq_abs]
  norm_num [Complex.norm_I]
  rw [show 2 * Real.pi * (x / 2) = Real.pi * x from by ring]
  have hs : |Real.sin (Real.pi * x)| ≤ |Real.pi * x| := Real.abs_sin_le_abs
  nlinarith [hs, show |Real.pi * x| = Real.pi * |x| from by rw [abs_mul, abs_of_pos Real.pi_pos]]
/-- ‖e x − e y‖ ≤ 2π|x−y| (Lipschitz continuity, continuity modulus of the major-arc estimate). -/
lemma e_lipschitz (x y : ℝ) : ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
  rw [show e x - e y = e y * (e (x - y) - 1) from by
    rw [e_sub x y]
    field_simp [show e y ≠ 0 from by rw [e]; exact Complex.exp_ne_zero _]
  ]
  rw [norm_mul, e_norm y]
  simpa using e_sub_one_norm_le (x - y)




/-- Theorem 2.10 (Dirichlet kernel closed form): `D_J(α) = sin(π(2J+1)α)/sin(πα)`. -/
theorem dirichlet_kernel_closed_form (J : ℕ) (α : ℝ) (hα : e α ≠ 1) :
    dirichletKernel J α = (Real.sin (Real.pi * ((2 * J + 1 : ℕ) : ℝ) * α) / Real.sin (Real.pi * α) : ℂ) := by
  rw [dirichletKernel_geom J α hα]
  have hnum : e (-(J : ℝ) * α) * (e (((2 * J + 1 : ℕ) : ℝ) * α) - 1) = e (((J + 1 : ℕ) : ℝ) * α) - e (-(J : ℝ) * α) := by
    rw [mul_sub, mul_one]
    congr 1
    rw [e_add]
    congr 1
    push_cast
    ring
  rw [hnum]
  have hJ1 : e (((J + 1 : ℕ) : ℝ) * α) = e (α / 2) * e (((2 * J + 1 : ℕ) : ℝ) / 2 * α) := by
    rw [e_add]
    congr 1
    push_cast
    ring
  have hJ2 : e (-(J : ℝ) * α) = e (α / 2) * e (-(((2 * J + 1 : ℕ) : ℝ) / 2 * α)) := by
    rw [e_add]
    congr 1
    push_cast
    ring
  rw [hJ1, hJ2]
  rw [← mul_sub]
  rw [e_sub_e_neg]
  rw [show Real.sin (2 * Real.pi * (((2 * J + 1 : ℕ) : ℝ) / 2 * α)) = Real.sin (Real.pi * ((2 * J + 1 : ℕ) : ℝ) * α) from by
    congr 1
    push_cast
    ring
  ]
  have hden : e α - 1 = e (α / 2) * (2 * Complex.I * (Real.sin (Real.pi * α) : ℂ)) := by
    have h1 : e α = e (α / 2) * e (α / 2) := by
      rw [e_add]
      congr 1
      ring
    have h1neg : (1 : ℂ) = e (α / 2) * e (-(α / 2)) := by
      rw [e_add]
      simp [e]
    rw [h1, h1neg]
    rw [← mul_sub]
    rw [e_sub_e_neg]
    congr 1
    ring
  rw [hden]
  field_simp [show e (α / 2) ≠ 0 from by rw [e]; exact Complex.exp_ne_zero _,
    show (2 * Complex.I : ℂ) ≠ 0 from by norm_num [Complex.I_ne_zero],
    show (Real.sin (Real.pi * α) : ℂ) ≠ 0 from by
      intro hsin
      have hsin0 : Real.sin (Real.pi * α) = 0 := by exact_mod_cast (congrArg Complex.re hsin)
      rcases (Real.sin_eq_zero_iff.mp hsin0) with ⟨n, hn⟩
      have hαn : α = (n : ℝ) := by
        nlinarith [hn, Real.pi_pos]
      have he : e α = 1 := by
        rw [hαn, e]
        rw [show 2 * Real.pi * Complex.I * (n : ℝ) = (n : ℤ) * (2 * Real.pi * Complex.I) from by
          push_cast
          ring
        ]
        exact Complex.exp_int_mul_two_pi_mul_I (n : ℤ)
      exact hα he
  ]
/-- Theorem 2.11 (Dirichlet, BV form): if g has bounded variation on [0,1] and is continuous at 0, then the Dirichlet-kernel convolution converges to g(0). Classical unconditional result (Dirichlet–Dini), taken as an external assumption. -/
axiom dirichlet_convergence (g : ℝ → ℂ) (hg : eVariationOn g (Set.Icc (0 : ℝ) 1) < ⊤) (hcont : ContinuousAt g (0 : ℝ)) :
    Filter.Tendsto (fun J : ℕ => realIntegral (fun α => dirichletKernel J α * g α)) Filter.atTop (nhds (g 0))

/-! ## §3.6 Möbius convolution -/

/-! ## §3.7 Ramanujan sums -/

/-! ## §3.7 Ramanujan sums — declared in Chapter 10 (Definition 3.13 / Lemma 3.14). -/

/-! ## §3.8 Dirichlet characters and Gauss sums -/

/-! ## §3.8 Dirichlet characters and Gauss sums — declared in Chapter 8 (Theorems 3.15–3.17). -/

/-! ## §3.9 Mertens function and M₁(U) -/

/-- Mertens' third theorem (1874): `∏_{p≤x}(1−1/p)⁻¹ ≪ log x`. External (original form, unconditional, user-approved). -/
axiom mertens_third_theorem :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (∏ p ∈ (Finset.range (n+1)).filter Nat.Prime, (1 - 1/(p:ℝ))⁻¹) ≤ C * Real.log (n : ℝ)

/-! ## §3.2 Prime counting and log-weighted prime sums

The effective estimate for Chebyshev's `θ` controls the error in the
partial-summation formulas. The main terms come from the corresponding
integrals of logarithmic weights.
-/

/-! ## §1. Discrete Chebyshev `θ` and Abel summation -/

private def thetaNat (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (n + 1)).filter (fun p => p.Prime), Real.log (p : ℝ)

private lemma chebyshevTheta_nat (n : ℕ) : chebyshevTheta (n : ℝ) = thetaNat n := by
  unfold chebyshevTheta thetaNat
  rw [Nat.floor_natCast]

private lemma thetaNat_succ (k : ℕ) :
    thetaNat (k + 1) - thetaNat k =
      if (k + 1).Prime then Real.log ((k + 1 : ℕ) : ℝ) else 0 := by
  unfold thetaNat
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.sum_insert]
    · ring
    · simp
  · ring

/-- Discrete Abel summation over primes `p ≤ M` (for `M ≥ 2`). -/
private lemma abel_summation_primes (f : ℕ → ℝ) (M : ℕ) (hM : 2 ≤ M) :
    ∑ p ∈ (Finset.range (M + 1)).filter (fun p => p.Prime), f p * Real.log (p : ℝ) =
      thetaNat M * f M - ∑ k ∈ Finset.Ico 2 M, thetaNat k * (f (k + 1) - f k) := by
  induction M, hM using Nat.le_induction with
  | base =>
    have hset : (Finset.range 3).filter (fun p => p.Prime) = {2} := by decide
    simp [thetaNat, hset, mul_comm]
  | succ m hm ih =>
    have hsum_lhs :
        ∑ p ∈ (Finset.range (m + 1 + 1)).filter (fun p => p.Prime), f p * Real.log (p : ℝ) =
          (∑ p ∈ (Finset.range (m + 1)).filter (fun p => p.Prime), f p * Real.log (p : ℝ)) +
            (if (m + 1).Prime then f (m + 1) * Real.log ((m + 1 : ℕ) : ℝ) else 0) := by
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with hp
      · rw [Finset.sum_insert (by simp)]
        ring
      · ring
    have hsum_rhs :
        ∑ k ∈ Finset.Ico 2 (m + 1), thetaNat k * (f (k + 1) - f k) =
          (∑ k ∈ Finset.Ico 2 m, thetaNat k * (f (k + 1) - f k)) +
            thetaNat m * (f (m + 1) - f m) :=
      Finset.sum_Ico_succ_top hm (fun k => thetaNat k * (f (k + 1) - f k))
    have hstep :
        (if (m + 1).Prime then f (m + 1) * Real.log ((m + 1 : ℕ) : ℝ) else 0) =
          (thetaNat (m + 1) - thetaNat m) * f (m + 1) := by
      rw [thetaNat_succ]
      split_ifs <;> ring
    rw [hsum_lhs, ih, hsum_rhs, hstep]
    ring

/-- Helper telescoping identity for `Finset.Ico 2 M`. -/
private lemma sum_Ico_sub_telescope (g : ℕ → ℝ) (M : ℕ) (hM : 2 ≤ M) :
    ∑ k ∈ Finset.Ico 2 M, (g (k + 1) - g k) = g M - g 2 := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    ring

/-! ## §2. Uniform effective PNT error bound and decay estimates -/

private lemma exists_theta_err_bound :
    ∃ c C₁ : ℝ, 0 < c ∧ 0 < C₁ ∧
      ∀ k : ℕ, 2 ≤ k →
        |thetaNat k - (k : ℝ)| ≤ C₁ * (k : ℝ) * Real.exp (-c * Real.sqrt (Real.log (k : ℝ))) := by
  rcases pnt_effective with ⟨c, hc, _, htheta, _⟩
  rcases htheta with ⟨C₀, x₀, hC₀, hbound⟩
  let K₀ : ℕ := ⌈max x₀ 2⌉₊
  let d : ℕ → ℝ := fun k => (k : ℝ) * Real.exp (-c * Real.sqrt (Real.log (k : ℝ)))
  have hd_pos : ∀ k : ℕ, 2 ≤ k → 0 < d k := by
    intro k hk
    dsimp [d]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    exact mul_pos hk_pos (Real.exp_pos _)
  let C₁ : ℝ := C₀ + ∑ j ∈ Finset.Icc 2 K₀, |thetaNat j - (j : ℝ)| / d j
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.Icc 2 K₀, |thetaNat j - (j : ℝ)| / d j := by
    apply Finset.sum_nonneg
    intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    exact div_nonneg (abs_nonneg _) (le_of_lt (hd_pos j hj2))
  refine ⟨c, C₁, hc, by linarith, ?_⟩
  intro k hk
  by_cases hle : k ≤ K₀
  · have hmem : k ∈ Finset.Icc 2 K₀ := Finset.mem_Icc.mpr ⟨hk, hle⟩
    have hsingle :
        |thetaNat k - (k : ℝ)| / d k ≤
          ∑ j ∈ Finset.Icc 2 K₀, |thetaNat j - (j : ℝ)| / d j :=
      Finset.single_le_sum (f := fun j => |thetaNat j - (j : ℝ)| / d j)
        (fun j hj => div_nonneg (abs_nonneg _) (le_of_lt (hd_pos j (Finset.mem_Icc.mp hj).1))) hmem
    have hdiv : |thetaNat k - (k : ℝ)| / d k ≤ C₁ := by linarith
    have hmul := (div_le_iff₀ (hd_pos k hk)).mp hdiv
    simpa [d, mul_assoc] using hmul
  · have hk_gt : K₀ < k := Nat.lt_of_not_ge hle
    have hx₀_le : x₀ ≤ (k : ℝ) := by
      have h1 : x₀ ≤ max x₀ 2 := le_max_left _ _
      have h2 : max x₀ 2 ≤ (K₀ : ℝ) := Nat.le_ceil _
      have h3 : (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_of_lt hk_gt)
      linarith
    have hb := hbound (k : ℝ) hx₀_le
    dsimp only at hb
    rw [chebyshevTheta_nat] at hb
    have hdk : |d k| = d k := abs_of_pos (hd_pos k hk)
    rw [show |(k : ℝ) * Real.exp (-c * Real.sqrt (Real.log (k : ℝ)))| = d k from hdk] at hb
    have hC0_le : C₀ ≤ C₁ := by linarith
    have hmul : C₀ * d k ≤ C₁ * d k := mul_le_mul_of_nonneg_right hC0_le (le_of_lt (hd_pos k hk))
    simpa [d, mul_assoc] using le_trans hb hmul

/-- General super-polynomial decay: `e^{-c √(log x)} = O((log x)^{-A})` for all `c > 0`, `A : ℝ`. -/
private lemma exp_neg_c_sqrt_log_isBigO_rpow (c A : ℝ) (hc : 0 < c) :
    BigO (fun x => Real.exp (-c * Real.sqrt (Real.log x))) (fun x => (Real.log x) ^ (-A)) := by
  let n : ℕ := ⌈max A 0⌉₊
  have hAn : A ≤ (n : ℝ) := le_trans (le_max_left A 0) (Nat.le_ceil _)
  have hc2n : 0 < c ^ (2 * n) := pow_pos hc (2 * n)
  have hev : ∀ᶠ u in Filter.atTop, u ^ (2 * n) * Real.exp (-u) < c ^ (2 * n) := by
    have hten : Filter.Tendsto (fun u : ℝ => u ^ (2 * n) * Real.exp (-u)) Filter.atTop (nhds 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * n)
    have h : ∀ᶠ u in Filter.atTop, |u ^ (2 * n) * Real.exp (-u)| < c ^ (2 * n) := by
      simpa [Filter.eventually_atTop, dist_eq_norm, sub_zero] using
        ((Metric.tendsto_atTop.mp hten) (c ^ (2 * n)) hc2n)
    exact h.mono (fun u hu => lt_of_le_of_lt (le_abs_self _) hu)
  have hsqrt : Filter.Tendsto (fun x : ℝ => Real.sqrt (Real.log x)) Filter.atTop Filter.atTop := by
    change Filter.Tendsto ((fun x : ℝ => Real.sqrt x) ∘ Real.log) Filter.atTop Filter.atTop
    exact Filter.Tendsto.comp Real.tendsto_sqrt_atTop Real.tendsto_log_atTop
  have hscaled : Filter.Tendsto (fun x : ℝ => c * Real.sqrt (Real.log x)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc hsqrt
  have hx :
      ∀ᶠ x in Filter.atTop,
        (c * Real.sqrt (Real.log x)) ^ (2 * n) * Real.exp (-(c * Real.sqrt (Real.log x))) <
          c ^ (2 * n) :=
    hscaled.eventually hev
  rcases Filter.eventually_atTop.mp hx with ⟨a, ha⟩
  refine ⟨1, max (Real.exp 1) a, by norm_num, ?_⟩
  intro x hx₀
  have hx_a : a ≤ x := le_of_max_le_right hx₀
  have hx_exp : Real.exp 1 ≤ x := le_of_max_le_left hx₀
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx_exp
  have hlog1 : 1 ≤ Real.log x := by
    rw [← Real.exp_log hxpos] at hx_exp
    exact Real.exp_le_exp.mp hx_exp
  have hlogpos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hlog1
  have hsq : (Real.sqrt (Real.log x)) ^ (2 * n) = (Real.log x) ^ n := by
    rw [pow_mul, Real.sq_sqrt hlogpos.le]
  have hlt0 := ha x hx_a
  have hlt1 :
      c ^ (2 * n) * ((Real.sqrt (Real.log x)) ^ (2 * n) * Real.exp (-c * Real.sqrt (Real.log x))) <
        c ^ (2 * n) := by
    rw [mul_pow, mul_assoc] at hlt0
    simpa [neg_mul] using hlt0
  have hlt2 : (Real.log x) ^ n * Real.exp (-c * Real.sqrt (Real.log x)) < 1 := by
    rw [← hsq]
    nlinarith [hlt1, hc2n]
  have hrpow_le : (Real.log x) ^ A ≤ (Real.log x) ^ n := by
    rw [← Real.rpow_natCast (Real.log x) n]
    exact Real.rpow_le_rpow_of_exponent_le hlog1 hAn
  have hlt3 : (Real.log x) ^ A * Real.exp (-c * Real.sqrt (Real.log x)) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hrpow_le
      (le_of_lt (Real.exp_pos (-c * Real.sqrt (Real.log x))))
    exact le_trans h1 (le_of_lt hlt2)
  have hmain : Real.exp (-c * Real.sqrt (Real.log x)) ≤ (Real.log x) ^ (-A) := by
    rw [Real.rpow_neg hlogpos.le, inv_eq_one_div, le_div_iff₀ (Real.rpow_pos_of_pos hlogpos A)]
    simpa [mul_comm] using hlt3
  simpa [one_mul] using (calc
    |Real.exp (-c * Real.sqrt (Real.log x))| = Real.exp (-c * Real.sqrt (Real.log x)) :=
      abs_of_pos (Real.exp_pos _)
    _ ≤ (Real.log x) ^ (-A) := hmain
    _ = |(Real.log x) ^ (-A)| := by rw [abs_of_pos (Real.rpow_pos_of_pos hlogpos (-A))])

/-- `√x = O(x (log x)^{-A})` for every `A : ℝ`. -/
private lemma sqrt_isBigO_mul_log_rpow (A : ℝ) :
    BigO (fun x => Real.sqrt x) (fun x => x * (Real.log x) ^ (-A)) := by
  have hdec := exp_neg_c_sqrt_log_isBigO_rpow (1 / 2) A (by norm_num)
  rcases hdec with ⟨C, x₀, hC, hdec⟩
  refine ⟨C, max (Real.exp 1) x₀, hC, ?_⟩
  intro x hx
  have hx1 : Real.exp 1 ≤ x := le_of_max_le_left hx
  have hx2 : x₀ ≤ x := le_of_max_le_right hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx1
  have hlog1 : 1 ≤ Real.log x := by
    rw [← Real.exp_log hxpos] at hx1
    exact Real.exp_le_exp.mp hx1
  have hlogpos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hlog1
  have hsqrt_le : Real.sqrt (Real.log x) ≤ Real.log x := by
    have h1 : Real.sqrt (Real.log x) ≤ Real.sqrt ((Real.log x) ^ 2) := by
      apply Real.sqrt_le_sqrt
      nlinarith
    rwa [Real.sqrt_sq hlogpos.le] at h1
  have hsqrt_eq : Real.sqrt x = x * Real.exp (-(1 / 2 : ℝ) * Real.log x) := by
    have hsq : Real.sqrt x = Real.exp ((1 / 2 : ℝ) * Real.log x) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hxpos]
      ring_nf
    calc
      Real.sqrt x = Real.exp ((1 / 2 : ℝ) * Real.log x) := hsq
      _ = Real.exp (Real.log x + -(1 / 2 : ℝ) * Real.log x) := by congr 1; ring
      _ = Real.exp (Real.log x) * Real.exp (-(1 / 2 : ℝ) * Real.log x) := Real.exp_add _ _
      _ = x * Real.exp (-(1 / 2 : ℝ) * Real.log x) := by rw [Real.exp_log hxpos]
  have hexp_le :
      Real.exp (-(1 / 2 : ℝ) * Real.log x) ≤ Real.exp (-(1 / 2 : ℝ) * Real.sqrt (Real.log x)) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hb := hdec x hx2
  dsimp only at hb
  rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos hlogpos (-A))] at hb
  calc
    |Real.sqrt x| = Real.sqrt x := abs_of_nonneg (Real.sqrt_nonneg _)
    _ = x * Real.exp (-(1 / 2 : ℝ) * Real.log x) := hsqrt_eq
    _ ≤ x * Real.exp (-(1 / 2 : ℝ) * Real.sqrt (Real.log x)) :=
      mul_le_mul_of_nonneg_left hexp_le hxpos.le
    _ ≤ x * (C * (Real.log x) ^ (-A)) := mul_le_mul_of_nonneg_left hb hxpos.le
    _ = C * (x * (Real.log x) ^ (-A)) := by ring
    _ = C * |x * (Real.log x) ^ (-A)| := by
      rw [abs_of_pos (mul_pos hxpos (Real.rpow_pos_of_pos hlogpos (-A)))]

/-- Elementary bound `log x ≤ 2 √x` for all `x > 0`. -/
private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsq : x = (Real.sqrt x) ^ 2 := (Real.sq_sqrt hx.le).symm
  have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [hsq]
    rw [Real.log_pow]
    norm_num
  have h2 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  linarith

/-- Elementary log-difference bounds for `k ≥ 1`:
    `1 / (k + 1) ≤ log (k + 1) - log k ≤ 1 / k`. -/
private lemma log_succ_sub_log_bounds {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) / ((k : ℝ) + 1) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ∧
      Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ (1 : ℝ) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
  rw [hcast]
  constructor
  · have hdiv : Real.log ((k : ℝ) / ((k : ℝ) + 1)) ≤ (k : ℝ) / ((k : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hdiv
    have hEq : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by
      field_simp
      ring
    linarith
  · have hdiv : Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ ((k : ℝ) + 1) / (k : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
    rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hdiv
    have hEq : ((k : ℝ) + 1) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
      field_simp
      ring
    linarith

/-- Shared bound on `∑_{2 ≤ k < M} exp(-c √(log k))` by splitting at `Nat.sqrt M`. -/
private lemma sum_exp_neg_c_sqrt_log_le {c : ℝ} (hc : 0 < c) (M : ℕ) (hM : 2 ≤ M) :
    ∑ k ∈ Finset.Ico 2 M, Real.exp (-c * Real.sqrt (Real.log (k : ℝ))) ≤
      Real.sqrt (M : ℝ) + (M : ℝ) * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log (M : ℝ))) := by
  let S := Finset.Ico 2 M
  have hsplit :
      ∑ k ∈ S, Real.exp (-c * Real.sqrt (Real.log (k : ℝ))) =
        (∑ k ∈ S.filter (fun k => k ≤ Nat.sqrt M), Real.exp (-c * Real.sqrt (Real.log (k : ℝ)))) +
          (∑ k ∈ S.filter (fun k => ¬ k ≤ Nat.sqrt M), Real.exp (-c * Real.sqrt (Real.log (k : ℝ)))) :=
    (Finset.sum_filter_add_sum_filter_not S (fun k => k ≤ Nat.sqrt M) _).symm
  rw [hsplit]
  have hlo :
      ∑ k ∈ S.filter (fun k => k ≤ Nat.sqrt M), Real.exp (-c * Real.sqrt (Real.log (k : ℝ))) ≤
        Real.sqrt (M : ℝ) := by
    have hterm :
        ∀ k ∈ S.filter (fun k => k ≤ Nat.sqrt M),
          Real.exp (-c * Real.sqrt (Real.log (k : ℝ))) ≤ 1 := by
      intro k _
      apply Real.exp_le_one_iff.mpr
      have hsq : 0 ≤ Real.sqrt (Real.log (k : ℝ)) := Real.sqrt_nonneg _
      nlinarith
    have h1 := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have hsub : S.filter (fun k => k ≤ Nat.sqrt M) ⊆ Finset.Icc 1 (Nat.sqrt M) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, S] at hk ⊢
      omega
    have hcard : (S.filter (fun k => k ≤ Nat.sqrt M)).card ≤ Nat.sqrt M := by
      have hc1 := Finset.card_le_card hsub
      simpa using hc1
    have hcard_real : ((S.filter (fun k => k ≤ Nat.sqrt M)).card : ℝ) ≤ (Nat.sqrt M : ℝ) := by
      exact_mod_cast hcard
    have hsqrt_le : (Nat.sqrt M : ℝ) ≤ Real.sqrt (M : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      have hsq : Nat.sqrt M * Nat.sqrt M ≤ M := Nat.sqrt_le M
      have hsq' : (Nat.sqrt M : ℝ) ^ 2 ≤ (M : ℝ) := by
        rw [sq]
        exact_mod_cast hsq
      exact hsq'
    linarith
  have hhi :
      ∑ k ∈ S.filter (fun k => ¬ k ≤ Nat.sqrt M), Real.exp (-c * Real.sqrt (Real.log (k : ℝ))) ≤
        (M : ℝ) * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log (M : ℝ))) := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hlogM_nonneg : 0 ≤ Real.log (M : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
    have hterm :
        ∀ k ∈ S.filter (fun k => ¬ k ≤ Nat.sqrt M),
          Real.exp (-c * Real.sqrt (Real.log (k : ℝ))) ≤
            Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log (M : ℝ))) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico, S] at hk
      have hk_gt : Nat.sqrt M + 1 ≤ k := by omega
      have hM_lt : M < (Nat.sqrt M + 1) * (Nat.sqrt M + 1) := Nat.lt_succ_sqrt M
      have hM_lt_k2 : (M : ℝ) < (k : ℝ) ^ 2 := by
        have h1 : (M : ℝ) < ((Nat.sqrt M + 1 : ℕ) : ℝ) ^ 2 := by
          rw [sq]
          exact_mod_cast hM_lt
        have h2 : ((Nat.sqrt M + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_gt
        have h3 : ((Nat.sqrt M + 1 : ℕ) : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
        linarith
      have hsqrtM_le_k : Real.sqrt (M : ℝ) ≤ (k : ℝ) := by
        rw [Real.sqrt_le_iff]
        exact ⟨Nat.cast_nonneg _, le_of_lt hM_lt_k2⟩
      have hlog_le : (1 / 2 : ℝ) * Real.log (M : ℝ) ≤ Real.log (k : ℝ) := by
        have h1 : Real.log (Real.sqrt (M : ℝ)) ≤ Real.log (k : ℝ) :=
          Real.log_le_log (Real.sqrt_pos.mpr hM_pos) hsqrtM_le_k
        rw [Real.log_sqrt hM_pos.le] at h1
        linarith
      have hsqrt_log :
          Real.sqrt (Real.log (M : ℝ)) / Real.sqrt 2 ≤ Real.sqrt (Real.log (k : ℝ)) := by
        have h1 : Real.sqrt ((1 / 2 : ℝ) * Real.log (M : ℝ)) ≤ Real.sqrt (Real.log (k : ℝ)) :=
          Real.sqrt_le_sqrt hlog_le
        have h2 :
            Real.sqrt ((1 / 2 : ℝ) * Real.log (M : ℝ)) =
              Real.sqrt (Real.log (M : ℝ)) / Real.sqrt 2 := by
          rw [show (1 / 2 : ℝ) * Real.log (M : ℝ) = Real.log (M : ℝ) / 2 by ring]
          exact Real.sqrt_div hlogM_nonneg 2
        linarith
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left hsqrt_log hc.le
      have hEq : c * (Real.sqrt (Real.log (M : ℝ)) / Real.sqrt 2) =
          (c / Real.sqrt 2) * Real.sqrt (Real.log (M : ℝ)) := by ring
      linarith
    have h1 := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hsub : S.filter (fun k => ¬ k ≤ Nat.sqrt M) ⊆ Finset.range M := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range, S] at hk ⊢
      exact hk.1.2
    have hcard : ((S.filter (fun k => ¬ k ≤ Nat.sqrt M)).card : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (le_trans (Finset.card_le_card hsub) (by simp))
    exact le_trans h1 (mul_le_mul_of_nonneg_right hcard (le_of_lt (Real.exp_pos _)))
  linarith

/-! ## §3. Theorem 1: `sum_log_sq_primes_proved` -/

/-- Main theorem 1: `∑_{p ≤ ⌈N⌉} (log p)² = N log N - N + O(N (log N)^{-C})`. -/
theorem sum_log_sq_primes :
    ∀ C : ℝ, 0 < C →
      BigO (fun N : ℝ =>
        (∑ p ∈ (Finset.range (⌈N⌉₊ + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ)) ^ 2)
          - (N * Real.log N - N))
        (fun N => N * (Real.log N) ^ (-C)) := by
  intro C hC
  rcases exists_theta_err_bound with ⟨c, C₁, hc, hC₁, hE⟩
  -- Decay bounds for each asymptotic error term against `N * (log N)^{-C}`.
  have hdec1 : BigO (fun N => N * Real.log N * Real.exp (-c * Real.sqrt (Real.log N)))
      (fun N => N * (Real.log N) ^ (-C)) := by
    have h0 := exp_neg_c_sqrt_log_isBigO_rpow c (C + 1) hc
    rcases h0 with ⟨K, x₀, hK, h0⟩
    refine ⟨K, max (Real.exp 1) x₀, hK, ?_⟩
    intro N hN
    have hN1 : Real.exp 1 ≤ N := le_of_max_le_left hN
    have hN2 : x₀ ≤ N := le_of_max_le_right hN
    have hNpos : 0 < N := lt_of_lt_of_le (Real.exp_pos 1) hN1
    have hlog1 : 1 ≤ Real.log N := by
      rw [← Real.exp_log hNpos] at hN1
      exact Real.exp_le_exp.mp hN1
    have hlogpos : 0 < Real.log N := lt_of_lt_of_le zero_lt_one hlog1
    have hb := h0 N hN2
    dsimp only at hb
    rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos hlogpos (-(C + 1)))] at hb
    have hpow : Real.log N * (Real.log N) ^ (-(C + 1)) = (Real.log N) ^ (-C) := by
      calc
        Real.log N * (Real.log N) ^ (-(C + 1))
            = (Real.log N) ^ (1 : ℝ) * (Real.log N) ^ (-(C + 1)) := by rw [Real.rpow_one]
        _ = (Real.log N) ^ (1 + -(C + 1)) := (Real.rpow_add hlogpos 1 (-(C + 1))).symm
        _ = (Real.log N) ^ (-C) := by congr 1; ring
    dsimp only
    calc
      |N * Real.log N * Real.exp (-c * Real.sqrt (Real.log N))|
          = N * Real.log N * Real.exp (-c * Real.sqrt (Real.log N)) :=
            abs_of_pos (mul_pos (mul_pos hNpos hlogpos) (Real.exp_pos _))
      _ ≤ N * Real.log N * (K * (Real.log N) ^ (-(C + 1))) :=
            mul_le_mul_of_nonneg_left hb (mul_pos hNpos hlogpos).le
      _ = K * (N * (Real.log N * (Real.log N) ^ (-(C + 1)))) := by ring
      _ = K * (N * (Real.log N) ^ (-C)) := by rw [hpow]
      _ = K * |N * (Real.log N) ^ (-C)| := by
            rw [abs_of_pos (mul_pos hNpos (Real.rpow_pos_of_pos hlogpos (-C)))]
  have hdec2 :
      BigO (fun N => N * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log N)))
        (fun N => N * (Real.log N) ^ (-C)) := by
    have hc' : 0 < c / Real.sqrt 2 := div_pos hc (Real.sqrt_pos.mpr (by norm_num))
    exact BigO_mul_left (exp_neg_c_sqrt_log_isBigO_rpow (c / Real.sqrt 2) C hc')
  have hdec3 : BigO (fun N => Real.sqrt N) (fun N => N * (Real.log N) ^ (-C)) :=
    sqrt_isBigO_mul_log_rpow C
  rcases hdec1 with ⟨K1, x1, hK1, hdec1⟩
  rcases hdec2 with ⟨K2, x2, hK2, hdec2⟩
  rcases hdec3 with ⟨K3, x3, hK3, hdec3⟩
  let K : ℝ := 4 * C₁ * K1 + 2 * C₁ * K2 + (12 + C₁ * Real.sqrt 2) * K3
  have hK : 0 < K := by positivity
  refine ⟨K, max (max (Real.exp 1) 4) (max x1 (max x2 x3)), hK, ?_⟩
  intro N hN
  have hN_e : Real.exp 1 ≤ N := le_trans (le_max_left _ _) (le_of_max_le_left hN)
  have hN4 : (4 : ℝ) ≤ N := le_trans (le_max_right _ _) (le_of_max_le_left hN)
  have hNx1 : x1 ≤ N := le_trans (le_max_left _ _) (le_of_max_le_right hN)
  have hNx2 : x2 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_of_max_le_right hN))
  have hNx3 : x3 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_of_max_le_right hN))
  have hNpos : 0 < N := by linarith
  have hlog1 : 1 ≤ Real.log N := by
    rw [← Real.exp_log hNpos] at hN_e
    exact Real.exp_le_exp.mp hN_e
  have hlogpos : 0 < Real.log N := lt_of_lt_of_le zero_lt_one hlog1
  let M : ℕ := ⌈N⌉₊
  have hNM : N ≤ (M : ℝ) := Nat.le_ceil N
  have hMlt : (M : ℝ) < N + 1 := Nat.ceil_lt_add_one hNpos.le
  have hM_le_2N : (M : ℝ) ≤ 2 * N := by linarith
  have hM2 : 2 ≤ M := by
    have : (2 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast this
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hlogN_le_logM : Real.log N ≤ Real.log (M : ℝ) := Real.log_le_log hNpos hNM
  have hlogM_le_2logN : Real.log (M : ℝ) ≤ 2 * Real.log N := by
    have h1 : Real.log (M : ℝ) ≤ Real.log (2 * N) := Real.log_le_log hMpos hM_le_2N
    rw [Real.log_mul (by norm_num) hNpos.ne'] at h1
    have hlog2_le : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by linarith)
    linarith
  -- Step 1: Abel summation on `∑_{p ≤ M} (log p)²`.
  have habel :
      ∑ p ∈ (Finset.range (M + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ)) ^ 2 =
        thetaNat M * Real.log (M : ℝ) -
          ∑ k ∈ Finset.Ico 2 M,
            thetaNat k * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := by
    have hcongr :
        ∑ p ∈ (Finset.range (M + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ)) ^ 2 =
          ∑ p ∈ (Finset.range (M + 1)).filter (fun p => p.Prime),
            Real.log (p : ℝ) * Real.log (p : ℝ) :=
      Finset.sum_congr rfl (fun p _ => by ring)
    rw [hcongr]
    exact abel_summation_primes (fun k => Real.log (k : ℝ)) M hM2
  -- Step 2: Decompose into main term + boundary error + sum error + ceiling shift.
  let E : ℕ → ℝ := fun k => thetaNat k - (k : ℝ)
  have hdecomp :
      (∑ p ∈ (Finset.range (M + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ)) ^ 2) -
        (N * Real.log N - N) =
      ((M : ℝ) - ∑ k ∈ Finset.Ico 2 M,
          (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) +
      (((M : ℝ) * Real.log (M : ℝ) - (M : ℝ)) - (N * Real.log N - N)) +
      E M * Real.log (M : ℝ) -
      ∑ k ∈ Finset.Ico 2 M,
        E k * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := by
    rw [habel]
    have hsplit_sum :
        ∑ k ∈ Finset.Ico 2 M,
            thetaNat k * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) =
          (∑ k ∈ Finset.Ico 2 M,
            (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) +
          (∑ k ∈ Finset.Ico 2 M,
            E k * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro k _
      dsimp [E]
      ring
    rw [hsplit_sum]
    dsimp [E]
    ring
  -- Piece A: `|M - ∑_{2 ≤ k < M} k (log(k+1) - log k)| ≤ 2 + log M`.
  have hA :
      |(M : ℝ) - ∑ k ∈ Finset.Ico 2 M,
          (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))| ≤
        2 + Real.log (M : ℝ) := by
    have hcard : ∑ _k ∈ Finset.Ico 2 M, (1 : ℝ) = (M : ℝ) - 2 := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hM2]
      norm_num
    have hdiff_eq :
        (M : ℝ) - ∑ k ∈ Finset.Ico 2 M,
            (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) =
          2 + ∑ k ∈ Finset.Ico 2 M,
            (1 - (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) := by
      rw [Finset.sum_sub_distrib, hcard]
      ring
    have hterm_nonneg :
        ∀ k ∈ Finset.Ico 2 M,
          0 ≤ 1 - (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := by
      intro k hk
      have hk1 : 1 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hub := (log_succ_sub_log_bounds hk1).2
      have hmul := mul_le_mul_of_nonneg_left hub hk_pos.le
      rw [mul_one_div_cancel hk_pos.ne'] at hmul
      linarith
    have hterm_le :
        ∀ k ∈ Finset.Ico 2 M,
          1 - (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤
            Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      intro k hk
      have hk1 : 1 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      have hlb := (log_succ_sub_log_bounds hk1).1
      have hmul := mul_le_mul_of_nonneg_left hlb hk_pos.le
      have hEq : 1 - (k : ℝ) * (1 / ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
        field_simp
        ring
      linarith
    have hsum_nonneg :
        0 ≤ ∑ k ∈ Finset.Ico 2 M,
          (1 - (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) :=
      Finset.sum_nonneg hterm_nonneg
    have hsum_le :
        ∑ k ∈ Finset.Ico 2 M,
            (1 - (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) ≤
          Real.log (M : ℝ) := by
      have h1 := Finset.sum_le_sum hterm_le
      rw [sum_Ico_sub_telescope (fun k => Real.log (k : ℝ)) M hM2] at h1
      have hlog2_pos : 0 ≤ Real.log ((2 : ℕ) : ℝ) := by
        norm_num
        exact Real.log_nonneg (by norm_num)
      linarith
    rw [hdiff_eq, abs_of_nonneg (by linarith)]
    linarith
  -- Piece B: `|(M log M - M) - (N log N - N)| ≤ 2 + log M`.
  have hB : |((M : ℝ) * Real.log (M : ℝ) - (M : ℝ)) - (N * Real.log N - N)| ≤ 2 + Real.log (M : ℝ) := by
    have hEq :
        ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ)) - (N * Real.log N - N) =
          ((M : ℝ) - N) * (Real.log (M : ℝ) - 1) + N * (Real.log (M : ℝ) - Real.log N) := by
      ring
    rw [hEq]
    have hlogM_pos : 0 ≤ Real.log (M : ℝ) := by linarith
    have h1 : |((M : ℝ) - N) * (Real.log (M : ℝ) - 1)| ≤ Real.log (M : ℝ) + 1 := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ (M : ℝ) - N)]
      have h2 : |Real.log (M : ℝ) - 1| ≤ Real.log (M : ℝ) + 1 := by
        rw [abs_le]
        constructor <;> linarith
      nlinarith
    have h2 : |N * (Real.log (M : ℝ) - Real.log N)| ≤ 1 := by
      have hnonneg : 0 ≤ Real.log (M : ℝ) - Real.log N := by linarith
      rw [abs_of_nonneg (mul_nonneg hNpos.le hnonneg)]
      have hdiv : Real.log ((M : ℝ) / N) ≤ (M : ℝ) / N - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hMpos hNpos)
      rw [Real.log_div hMpos.ne' hNpos.ne'] at hdiv
      have hmul := mul_le_mul_of_nonneg_left hdiv hNpos.le
      have hEq2 : N * ((M : ℝ) / N - 1) = (M : ℝ) - N := by field_simp
      linarith
    linarith [abs_add_le (((M : ℝ) - N) * (Real.log (M : ℝ) - 1)) (N * (Real.log (M : ℝ) - Real.log N))]
  -- Piece C: `|E M * log M| ≤ 4 * C₁ * N * log N * exp(-c √(log N))`.
  have hC_term :
      |E M * Real.log (M : ℝ)| ≤
        4 * C₁ * (N * Real.log N * Real.exp (-c * Real.sqrt (Real.log N))) := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.log (M : ℝ))]
    have hEM := hE M hM2
    have hexp_le :
        Real.exp (-c * Real.sqrt (Real.log (M : ℝ))) ≤
          Real.exp (-c * Real.sqrt (Real.log N)) := by
      apply Real.exp_le_exp.mpr
      have hsq : Real.sqrt (Real.log N) ≤ Real.sqrt (Real.log (M : ℝ)) :=
        Real.sqrt_le_sqrt hlogN_le_logM
      nlinarith
    have hEM' : |E M| ≤ 2 * C₁ * N * Real.exp (-c * Real.sqrt (Real.log N)) := by
      calc
        |E M| ≤ C₁ * (M : ℝ) * Real.exp (-c * Real.sqrt (Real.log (M : ℝ))) := hEM
        _ ≤ C₁ * (2 * N) * Real.exp (-c * Real.sqrt (Real.log N)) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left hM_le_2N hC₁.le
            · exact hexp_le
            · exact (Real.exp_pos _).le
            · positivity
        _ = 2 * C₁ * N * Real.exp (-c * Real.sqrt (Real.log N)) := by ring
    calc
      |E M| * Real.log (M : ℝ)
          ≤ (2 * C₁ * N * Real.exp (-c * Real.sqrt (Real.log N))) * (2 * Real.log N) := by
            apply mul_le_mul hEM' hlogM_le_2logN (by linarith) (by positivity)
      _ = 4 * C₁ * (N * Real.log N * Real.exp (-c * Real.sqrt (Real.log N))) := by ring
  -- Piece D: `|∑_{2 ≤ k < M} E k (log(k+1) - log k)| ≤ C₁ (√2 √N + 2 N exp(-(c/√2) √(log N)))`.
  have hD_term :
      |∑ k ∈ Finset.Ico 2 M, E k * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))| ≤
        C₁ * Real.sqrt 2 * Real.sqrt N +
          2 * C₁ * (N * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log N))) := by
    have htri := Finset.abs_sum_le_sum_abs
      (fun k => E k * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) (Finset.Ico 2 M)
    have hterm :
        ∀ k ∈ Finset.Ico 2 M,
          |E k * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))| ≤
            C₁ * Real.exp (-c * Real.sqrt (Real.log (k : ℝ))) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      have hk1 : 1 ≤ k := by omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hbounds := log_succ_sub_log_bounds hk1
      have hdiff_nonneg : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith [hbounds.1]
      rw [abs_mul, abs_of_nonneg hdiff_nonneg]
      calc
        |E k| * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))
            ≤ (C₁ * (k : ℝ) * Real.exp (-c * Real.sqrt (Real.log (k : ℝ)))) * (1 / (k : ℝ)) := by
              apply mul_le_mul (hE k hk2) hbounds.2 hdiff_nonneg (by positivity)
        _ = C₁ * Real.exp (-c * Real.sqrt (Real.log (k : ℝ))) := by
              field_simp [hk_pos.ne']
    have hsum1 := le_trans htri (Finset.sum_le_sum hterm)
    rw [← Finset.mul_sum] at hsum1
    have hsum2 := sum_exp_neg_c_sqrt_log_le hc M hM2
    have hsqrtM : Real.sqrt (M : ℝ) ≤ Real.sqrt 2 * Real.sqrt N := by
      calc
        Real.sqrt (M : ℝ) ≤ Real.sqrt (2 * N) := Real.sqrt_le_sqrt hM_le_2N
        _ = Real.sqrt 2 * Real.sqrt N := Real.sqrt_mul (by norm_num) N
    have hexp_le :
        Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log (M : ℝ))) ≤
          Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log N)) := by
      apply Real.exp_le_exp.mpr
      have hsq : Real.sqrt (Real.log N) ≤ Real.sqrt (Real.log (M : ℝ)) :=
        Real.sqrt_le_sqrt hlogN_le_logM
      have hc' : 0 < c / Real.sqrt 2 := div_pos hc (Real.sqrt_pos.mpr (by norm_num))
      nlinarith
    have hMexp :
        (M : ℝ) * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log (M : ℝ))) ≤
          2 * N * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log N)) := by
      apply mul_le_mul hM_le_2N hexp_le (Real.exp_pos _).le (by positivity)
    have hcomb := le_trans hsum1 (mul_le_mul_of_nonneg_left hsum2 hC₁.le)
    have hcomb2 :
        C₁ * (Real.sqrt (M : ℝ) + (M : ℝ) * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log (M : ℝ)))) ≤
          C₁ * (Real.sqrt 2 * Real.sqrt N + 2 * N * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log N))) :=
      mul_le_mul_of_nonneg_left (add_le_add hsqrtM hMexp) hC₁.le
    calc
      |∑ k ∈ Finset.Ico 2 M, E k * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))|
          ≤ C₁ * (Real.sqrt 2 * Real.sqrt N + 2 * N * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log N))) :=
            le_trans hcomb hcomb2
      _ = C₁ * Real.sqrt 2 * Real.sqrt N +
            2 * C₁ * (N * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log N))) := by ring
  -- Combine all four pieces and apply the three BigO bounds.
  have hlogN_le_2sqrtN : Real.log N ≤ 2 * Real.sqrt N := log_le_two_sqrt hNpos
  have h1_le_sqrtN : (1 : ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) hNpos.le]
    linarith
  have hAB : (2 + Real.log (M : ℝ)) + (2 + Real.log (M : ℝ)) ≤ 12 * Real.sqrt N := by
    linarith
  have hb1 := hdec1 N hNx1
  have hb2 := hdec2 N hNx2
  have hb3 := hdec3 N hNx3
  dsimp only at hb1 hb2 hb3 ⊢
  have hgpos : 0 < N * (Real.log N) ^ (-C) :=
    mul_pos hNpos (Real.rpow_pos_of_pos hlogpos (-C))
  rw [abs_of_pos (mul_pos (mul_pos hNpos hlogpos) (Real.exp_pos _)), abs_of_pos hgpos] at hb1
  rw [abs_of_pos (mul_pos hNpos (Real.exp_pos _)), abs_of_pos hgpos] at hb2
  rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hgpos] at hb3
  change |(∑ p ∈ (Finset.range (M + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ)) ^ 2) -
      (N * Real.log N - N)| ≤ K * |N * (Real.log N) ^ (-C)|
  rw [hdecomp, abs_of_pos hgpos]
  have htri1 :
      |((M : ℝ) - ∑ k ∈ Finset.Ico 2 M,
          (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) +
        (((M : ℝ) * Real.log (M : ℝ) - (M : ℝ)) - (N * Real.log N - N)) +
        E M * Real.log (M : ℝ) -
        ∑ k ∈ Finset.Ico 2 M,
          E k * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))| ≤
      |(M : ℝ) - ∑ k ∈ Finset.Ico 2 M,
          (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))| +
      |((M : ℝ) * Real.log (M : ℝ) - (M : ℝ)) - (N * Real.log N - N)| +
      |E M * Real.log (M : ℝ)| +
      |∑ k ∈ Finset.Ico 2 M,
          E k * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))| := by
    have t1 := abs_sub
      (((M : ℝ) - ∑ k ∈ Finset.Ico 2 M,
          (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) +
        (((M : ℝ) * Real.log (M : ℝ) - (M : ℝ)) - (N * Real.log N - N)) +
        E M * Real.log (M : ℝ))
      (∑ k ∈ Finset.Ico 2 M,
          E k * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)))
    have t2 := abs_add_le
      (((M : ℝ) - ∑ k ∈ Finset.Ico 2 M,
          (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) +
        (((M : ℝ) * Real.log (M : ℝ) - (M : ℝ)) - (N * Real.log N - N)))
      (E M * Real.log (M : ℝ))
    have t3 := abs_add_le
      ((M : ℝ) - ∑ k ∈ Finset.Ico 2 M,
          (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)))
      (((M : ℝ) * Real.log (M : ℝ) - (M : ℝ)) - (N * Real.log N - N))
    linarith
  have hm1 := mul_le_mul_of_nonneg_left hb1 (by positivity : 0 ≤ 4 * C₁)
  have hm2 := mul_le_mul_of_nonneg_left hb2 (by positivity : 0 ≤ 2 * C₁)
  have hm3 := mul_le_mul_of_nonneg_left hb3 (by positivity : 0 ≤ 12 + C₁ * Real.sqrt 2)
  have hfinal_sum :
      |(M : ℝ) - ∑ k ∈ Finset.Ico 2 M,
          (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))| +
      |((M : ℝ) * Real.log (M : ℝ) - (M : ℝ)) - (N * Real.log N - N)| +
      |E M * Real.log (M : ℝ)| +
      |∑ k ∈ Finset.Ico 2 M,
          E k * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))| ≤
      K * (N * (Real.log N) ^ (-C)) := by
    calc
      _ ≤ (2 + Real.log (M : ℝ)) + (2 + Real.log (M : ℝ)) +
            4 * C₁ * (N * Real.log N * Real.exp (-c * Real.sqrt (Real.log N))) +
            (C₁ * Real.sqrt 2 * Real.sqrt N +
              2 * C₁ * (N * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log N)))) := by
          linarith [hA, hB, hC_term, hD_term]
      _ ≤ 4 * C₁ * (N * Real.log N * Real.exp (-c * Real.sqrt (Real.log N))) +
            2 * C₁ * (N * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log N))) +
            (12 + C₁ * Real.sqrt 2) * Real.sqrt N := by
          linarith [hAB]
      _ ≤ 4 * C₁ * (K1 * (N * (Real.log N) ^ (-C))) +
            2 * C₁ * (K2 * (N * (Real.log N) ^ (-C))) +
            (12 + C₁ * Real.sqrt 2) * (K3 * (N * (Real.log N) ^ (-C))) := by
          linarith [hm1, hm2, hm3]
      _ = K * (N * (Real.log N) ^ (-C)) := by dsimp [K]; ring
  exact le_trans htri1 hfinal_sum

/-! ## §4. Derivatives and Mean Value Estimates for Theorem 2 -/

private def pntMainF (t : ℝ) : ℝ :=
  t / Real.log t + t / (Real.log t) ^ 2 + 2 * t / (Real.log t) ^ 3

private def pntMainG (t : ℝ) : ℝ :=
  t / (Real.log t) ^ 2 + 2 * t / (Real.log t) ^ 3

private lemma hasDerivAt_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x => 1 / Real.log x) (-(1 / (t * (Real.log t) ^ 2))) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have h1 : HasDerivAt (fun x => Real.log x) (1 / t) t := by
    simpa [one_div] using Real.hasDerivAt_log ht0
  have h2 : HasDerivAt (fun x => (Real.log x)⁻¹) (-(1 / t) / (Real.log t) ^ 2) t :=
    h1.inv hlog
  have hfun : (fun x => (Real.log x)⁻¹) = (fun x => 1 / Real.log x) := by
    ext x
    simp [one_div]
  have hval : -(1 / t) / (Real.log t) ^ 2 = -(1 / (t * (Real.log t) ^ 2)) := by
    field_simp [ht0, hlog]
  rw [hfun, hval] at h2
  exact h2

private lemma hasDerivAt_div_log_pow {t : ℝ} (ht : 1 < t) (n : ℕ) :
    HasDerivAt (fun x => x / (Real.log x) ^ n)
      (1 / (Real.log t) ^ n - (n : ℝ) / (Real.log t) ^ (n + 1)) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hlog_pow : (Real.log t) ^ n ≠ 0 := pow_ne_zero n hlog
  have hd_log : HasDerivAt (fun x => Real.log x) (1 / t) t := by
    simpa [one_div] using Real.hasDerivAt_log ht0
  have hd_pow : HasDerivAt (fun x => (Real.log x) ^ n)
      ((n : ℝ) * (Real.log t) ^ (n - 1) * (1 / t)) t :=
    (hasDerivAt_pow n (Real.log t)).comp t hd_log
  have hd_div :
      HasDerivAt (fun x => x / (Real.log x) ^ n)
        ((1 * (Real.log t) ^ n - t * ((n : ℝ) * (Real.log t) ^ (n - 1) * (1 / t))) /
          ((Real.log t) ^ n) ^ 2) t :=
    (hasDerivAt_id' t).div hd_pow hlog_pow
  have hval :
      (1 * (Real.log t) ^ n - t * ((n : ℝ) * (Real.log t) ^ (n - 1) * (1 / t))) /
          ((Real.log t) ^ n) ^ 2 =
        1 / (Real.log t) ^ n - (n : ℝ) / (Real.log t) ^ (n + 1) := by
    cases n with
    | zero =>
      simp
    | succ m =>
      have hm_sub : m + 1 - 1 = m := by omega
      rw [hm_sub]
      field_simp [ht0, hlog]
      ring
  rwa [hval] at hd_div

private lemma hasDerivAt_pntMainG {t : ℝ} (ht : 1 < t) :
    HasDerivAt pntMainG (1 / (Real.log t) ^ 2 - 6 / (Real.log t) ^ 4) t := by
  have h2 := hasDerivAt_div_log_pow ht 2
  have h3 := (hasDerivAt_div_log_pow ht 3).const_mul 2
  have hadd :
      HasDerivAt (fun x => x / (Real.log x) ^ 2 + 2 * (x / (Real.log x) ^ 3))
        ((1 / (Real.log t) ^ 2 - (2 : ℝ) / (Real.log t) ^ (2 + 1)) +
          2 * (1 / (Real.log t) ^ 3 - (3 : ℝ) / (Real.log t) ^ (3 + 1))) t :=
    h2.add h3
  have hfun : (fun x => x / (Real.log x) ^ 2 + 2 * (x / (Real.log x) ^ 3)) = pntMainG := by
    ext x
    unfold pntMainG
    ring
  have hval :
      (1 / (Real.log t) ^ 2 - (2 : ℝ) / (Real.log t) ^ (2 + 1)) +
          2 * (1 / (Real.log t) ^ 3 - (3 : ℝ) / (Real.log t) ^ (3 + 1)) =
        1 / (Real.log t) ^ 2 - 6 / (Real.log t) ^ 4 := by
    norm_num
    ring
  rw [hfun, hval] at hadd
  exact hadd

private lemma hasDerivAt_pntMainF {t : ℝ} (ht : 1 < t) :
    HasDerivAt pntMainF (1 / Real.log t - 6 / (Real.log t) ^ 4) t := by
  have h1 := hasDerivAt_div_log_pow ht 1
  have hG := hasDerivAt_pntMainG ht
  have hadd := h1.add hG
  have hfun : ((fun x => x / (Real.log x) ^ 1) + pntMainG) = pntMainF := by
    ext x
    simp only [Pi.add_apply, pntMainF, pntMainG, pow_one]
    ring
  have hval :
      (1 / (Real.log t) ^ 1 - ((1 : ℕ) : ℝ) / (Real.log t) ^ (1 + 1)) +
          (1 / (Real.log t) ^ 2 - 6 / (Real.log t) ^ 4) =
        1 / Real.log t - 6 / (Real.log t) ^ 4 := by
    norm_num
  rw [hfun, hval] at hadd
  exact hadd

/-- Pointwise comparison between the Abel-summation step `k (1/log k - 1/log(k+1))`
    and the discrete difference `G(k+1) - G(k)` for `k ≥ 2`. -/
private lemma step_mainG_bound {k : ℕ} (hk : 2 ≤ k) :
    |(k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) -
        (pntMainG ((k + 1 : ℕ) : ℝ) - pntMainG (k : ℝ))| ≤
      (2 / (Real.log 2) ^ 2) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) +
        (1 / (Real.log (k : ℝ)) ^ 2 - 1 / (Real.log ((k + 1 : ℕ) : ℝ)) ^ 2) +
        6 / (Real.log (k : ℝ)) ^ 4 := by
  have hk_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
  have hk_lt : (k : ℝ) < (k : ℝ) + 1 := by linarith
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hcont_f : ContinuousOn (fun x => 1 / Real.log x) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
    intro x hx
    exact (hasDerivAt_inv_log (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hdiff_f :
      ∀ x ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1),
        HasDerivAt (fun x => 1 / Real.log x) (-(1 / (x * (Real.log x) ^ 2))) x := by
    intro x hx
    exact hasDerivAt_inv_log (by linarith [hx.1])
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun x => 1 / Real.log x)
    (fun x => -(1 / (x * (Real.log x) ^ 2))) hk_lt hcont_f hdiff_f
  have hcont_G : ContinuousOn pntMainG (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
    intro x hx
    exact (hasDerivAt_pntMainG (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hdiff_G :
      ∀ x ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1),
        HasDerivAt pntMainG (1 / (Real.log x) ^ 2 - 6 / (Real.log x) ^ 4) x := by
    intro x hx
    exact hasDerivAt_pntMainG (by linarith [hx.1])
  obtain ⟨η, hη, hη_eq⟩ := exists_hasDerivAt_eq_slope pntMainG
    (fun x => 1 / (Real.log x) ^ 2 - 6 / (Real.log x) ^ 4) hk_lt hcont_G hdiff_G
  have hdenom : (k : ℝ) + 1 - (k : ℝ) = 1 := by ring
  rw [hdenom, div_one] at hξ_eq hη_eq
  rw [hk_cast]
  have hstep1 :
      (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1)) =
        (k : ℝ) / (ξ * (Real.log ξ) ^ 2) := by
    have h1 : 1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1) =
        1 / (ξ * (Real.log ξ) ^ 2) := by linarith
    rw [h1]
    ring
  rw [hstep1, ← hη_eq]
  have hξ_pos : 0 < ξ := by linarith [hξ.1]
  have hη_pos : 0 < η := by linarith [hη.1]
  have hlogξ_ge : Real.log (k : ℝ) ≤ Real.log ξ := Real.log_le_log hk_pos hξ.1.le
  have hlogξ_le : Real.log ξ ≤ Real.log ((k : ℝ) + 1) := Real.log_le_log hξ_pos hξ.2.le
  have hlogη_ge : Real.log (k : ℝ) ≤ Real.log η := Real.log_le_log hk_pos hη.1.le
  have hlogη_le : Real.log η ≤ Real.log ((k : ℝ) + 1) := Real.log_le_log hη_pos hη.2.le
  have hlog2_le_logk : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hk_ge2
  have hlogξ_pos : 0 < Real.log ξ := lt_of_lt_of_le hlogk_pos hlogξ_ge
  have hlogη_pos : 0 < Real.log η := lt_of_lt_of_le hlogk_pos hlogη_ge
  have hsplit :
      (k : ℝ) / (ξ * (Real.log ξ) ^ 2) - (1 / (Real.log η) ^ 2 - 6 / (Real.log η) ^ 4) =
        ((k : ℝ) / (ξ * (Real.log ξ) ^ 2) - 1 / (Real.log ξ) ^ 2) +
          (1 / (Real.log ξ) ^ 2 - 1 / (Real.log η) ^ 2) +
          6 / (Real.log η) ^ 4 := by ring
  rw [hsplit]
  have hp1 :
      |(k : ℝ) / (ξ * (Real.log ξ) ^ 2) - 1 / (Real.log ξ) ^ 2| ≤
        (2 / (Real.log 2) ^ 2) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) := by
    have hEq :
        (k : ℝ) / (ξ * (Real.log ξ) ^ 2) - 1 / (Real.log ξ) ^ 2 =
          -((ξ - (k : ℝ)) / (ξ * (Real.log ξ) ^ 2)) := by
      field_simp [hξ_pos.ne', hlogξ_pos.ne']
      ring
    rw [hEq, abs_neg, abs_of_nonneg (div_nonneg (by linarith [hξ.1]) (by positivity))]
    have hnum : ξ - (k : ℝ) ≤ 1 := by linarith [hξ.2]
    have hden1 : (k : ℝ) * (Real.log 2) ^ 2 ≤ ξ * (Real.log ξ) ^ 2 := by
      apply mul_le_mul hξ.1.le
      · exact pow_le_pow_left₀ hlog2_pos.le (le_trans hlog2_le_logk hlogξ_ge) 2
      · positivity
      · linarith
    have h1 : (ξ - (k : ℝ)) / (ξ * (Real.log ξ) ^ 2) ≤ 1 / ((k : ℝ) * (Real.log 2) ^ 2) :=
      div_le_div₀ (by norm_num) hnum (by positivity) hden1
    have h2 : (1 : ℝ) / (k : ℝ) ≤ 2 * (1 / ((k : ℝ) + 1)) := by
      rw [mul_one_div, div_le_div_iff₀ hk_pos (by linarith)]
      linarith
    have hlb : 1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
      simpa [hk_cast] using (log_succ_sub_log_bounds (by omega : 1 ≤ k)).1
    calc
      (ξ - (k : ℝ)) / (ξ * (Real.log ξ) ^ 2)
          ≤ 1 / ((k : ℝ) * (Real.log 2) ^ 2) := h1
      _ = (1 / (Real.log 2) ^ 2) * (1 / (k : ℝ)) := by ring
      _ ≤ (1 / (Real.log 2) ^ 2) * (2 * (1 / ((k : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ (1 / (Real.log 2) ^ 2) * (2 * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 / (Real.log 2) ^ 2) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) := by ring
  have hp2 :
      |1 / (Real.log ξ) ^ 2 - 1 / (Real.log η) ^ 2| ≤
        1 / (Real.log (k : ℝ)) ^ 2 - 1 / (Real.log ((k : ℝ) + 1)) ^ 2 := by
    have hξ_hi : 1 / (Real.log ξ) ^ 2 ≤ 1 / (Real.log (k : ℝ)) ^ 2 :=
      one_div_le_one_div_of_le (pow_pos hlogk_pos 2) (pow_le_pow_left₀ hlogk_pos.le hlogξ_ge 2)
    have hξ_lo : 1 / (Real.log ((k : ℝ) + 1)) ^ 2 ≤ 1 / (Real.log ξ) ^ 2 :=
      one_div_le_one_div_of_le (pow_pos hlogξ_pos 2) (pow_le_pow_left₀ hlogξ_pos.le hlogξ_le 2)
    have hη_hi : 1 / (Real.log η) ^ 2 ≤ 1 / (Real.log (k : ℝ)) ^ 2 :=
      one_div_le_one_div_of_le (pow_pos hlogk_pos 2) (pow_le_pow_left₀ hlogk_pos.le hlogη_ge 2)
    have hη_lo : 1 / (Real.log ((k : ℝ) + 1)) ^ 2 ≤ 1 / (Real.log η) ^ 2 :=
      one_div_le_one_div_of_le (pow_pos hlogη_pos 2) (pow_le_pow_left₀ hlogη_pos.le hlogη_le 2)
    rw [abs_le]
    constructor <;> linarith
  have hp3 : |6 / (Real.log η) ^ 4| ≤ 6 / (Real.log (k : ℝ)) ^ 4 := by
    rw [abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hlogk_pos 4)
      (pow_le_pow_left₀ hlogk_pos.le hlogη_ge 4)
  have htri1 := abs_add_le
    (((k : ℝ) / (ξ * (Real.log ξ) ^ 2) - 1 / (Real.log ξ) ^ 2) +
      (1 / (Real.log ξ) ^ 2 - 1 / (Real.log η) ^ 2))
    (6 / (Real.log η) ^ 4)
  have htri2 := abs_add_le
    ((k : ℝ) / (ξ * (Real.log ξ) ^ 2) - 1 / (Real.log ξ) ^ 2)
    (1 / (Real.log ξ) ^ 2 - 1 / (Real.log η) ^ 2)
  linarith

/-- Split bound for `∑_{2 ≤ k < M} 6 / (log k)^4`. -/
private lemma sum_six_div_log_pow4_le {N : ℝ} {M : ℕ}
    (hlogpos : 0 < Real.log N) (hM2 : 2 ≤ M)
    (hMN : (M : ℝ) ≤ N) (hlogM_ge : (1 / 2 : ℝ) * Real.log N ≤ Real.log (M : ℝ)) :
    ∑ k ∈ Finset.Ico 2 M, (6 : ℝ) / (Real.log (k : ℝ)) ^ 4 ≤
      (6 / (Real.log 2) ^ 4) * Real.sqrt N + 1536 * (N / (Real.log N) ^ 4) := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let S := Finset.Ico 2 M
  have hsplit :
      ∑ k ∈ S, (6 : ℝ) / (Real.log (k : ℝ)) ^ 4 =
        (∑ k ∈ S.filter (fun k => k ≤ Nat.sqrt M), (6 : ℝ) / (Real.log (k : ℝ)) ^ 4) +
          (∑ k ∈ S.filter (fun k => ¬ k ≤ Nat.sqrt M), (6 : ℝ) / (Real.log (k : ℝ)) ^ 4) :=
    (Finset.sum_filter_add_sum_filter_not S (fun k => k ≤ Nat.sqrt M) _).symm
  rw [hsplit]
  have hlo :
      ∑ k ∈ S.filter (fun k => k ≤ Nat.sqrt M), (6 : ℝ) / (Real.log (k : ℝ)) ^ 4 ≤
        (6 / (Real.log 2) ^ 4) * Real.sqrt N := by
    have hterm :
        ∀ k ∈ S.filter (fun k => k ≤ Nat.sqrt M),
          (6 : ℝ) / (Real.log (k : ℝ)) ^ 4 ≤ 6 / (Real.log 2) ^ 4 := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).1
      have hlogk_ge : Real.log 2 ≤ Real.log (k : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hk2)
      exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hlog2_pos 4)
        (pow_le_pow_left₀ hlog2_pos.le hlogk_ge 4)
    have h1 := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hsub : S.filter (fun k => k ≤ Nat.sqrt M) ⊆ Finset.Icc 1 (Nat.sqrt M) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, S] at hk ⊢
      omega
    have hcard : ((S.filter (fun k => k ≤ Nat.sqrt M)).card : ℝ) ≤ Real.sqrt N := by
      have hc1 : (S.filter (fun k => k ≤ Nat.sqrt M)).card ≤ Nat.sqrt M := by
        simpa using Finset.card_le_card hsub
      have hc2 : (Nat.sqrt M : ℝ) ≤ Real.sqrt (M : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
        exact_mod_cast Nat.sqrt_le M
      exact le_trans (by exact_mod_cast hc1) (le_trans hc2 (Real.sqrt_le_sqrt hMN))
    calc
      ∑ k ∈ S.filter (fun k => k ≤ Nat.sqrt M), (6 : ℝ) / (Real.log (k : ℝ)) ^ 4
          ≤ ((S.filter (fun k => k ≤ Nat.sqrt M)).card : ℝ) * (6 / (Real.log 2) ^ 4) := h1
      _ ≤ Real.sqrt N * (6 / (Real.log 2) ^ 4) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (6 / (Real.log 2) ^ 4) * Real.sqrt N := by ring
  have hhi :
      ∑ k ∈ S.filter (fun k => ¬ k ≤ Nat.sqrt M), (6 : ℝ) / (Real.log (k : ℝ)) ^ 4 ≤
        1536 * (N / (Real.log N) ^ 4) := by
    have hterm :
        ∀ k ∈ S.filter (fun k => ¬ k ≤ Nat.sqrt M),
          (6 : ℝ) / (Real.log (k : ℝ)) ^ 4 ≤ 1536 / (Real.log N) ^ 4 := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico, S] at hk
      have hk_gt : Nat.sqrt M + 1 ≤ k := by omega
      have hM_lt : M < (Nat.sqrt M + 1) * (Nat.sqrt M + 1) := Nat.lt_succ_sqrt M
      have hM_lt_k2 : (M : ℝ) < (k : ℝ) ^ 2 := by
        have h1 : (M : ℝ) < ((Nat.sqrt M + 1 : ℕ) : ℝ) ^ 2 := by
          rw [sq]; exact_mod_cast hM_lt
        have h2 : ((Nat.sqrt M + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_gt
        have h3 : ((Nat.sqrt M + 1 : ℕ) : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
        linarith
      have hsqrtM_le_k : Real.sqrt (M : ℝ) ≤ (k : ℝ) := by
        rw [Real.sqrt_le_iff]
        exact ⟨Nat.cast_nonneg _, le_of_lt hM_lt_k2⟩
      have hlogk_ge : (1 / 4 : ℝ) * Real.log N ≤ Real.log (k : ℝ) := by
        have h1 : Real.log (Real.sqrt (M : ℝ)) ≤ Real.log (k : ℝ) :=
          Real.log_le_log (Real.sqrt_pos.mpr hMpos) hsqrtM_le_k
        rw [Real.log_sqrt hMpos.le] at h1
        linarith
      have hpow4 : (1 / 256 : ℝ) * (Real.log N) ^ 4 ≤ (Real.log (k : ℝ)) ^ 4 := by
        have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ (1 / 4 : ℝ) * Real.log N) hlogk_ge 4
        calc
          (1 / 256 : ℝ) * (Real.log N) ^ 4 = ((1 / 4 : ℝ) * Real.log N) ^ 4 := by ring
          _ ≤ (Real.log (k : ℝ)) ^ 4 := h1
      have hdiv :
          (6 : ℝ) / (Real.log (k : ℝ)) ^ 4 ≤ 6 / ((1 / 256 : ℝ) * (Real.log N) ^ 4) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow4
      have hEq : (6 : ℝ) / ((1 / 256 : ℝ) * (Real.log N) ^ 4) = 1536 / (Real.log N) ^ 4 := by
        ring
      linarith
    have h1 := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hsub : S.filter (fun k => ¬ k ≤ Nat.sqrt M) ⊆ Finset.range M := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range, S] at hk ⊢
      exact hk.1.2
    have hcard : ((S.filter (fun k => ¬ k ≤ Nat.sqrt M)).card : ℝ) ≤ N := by
      have hc1 : ((S.filter (fun k => ¬ k ≤ Nat.sqrt M)).card : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (le_trans (Finset.card_le_card hsub) (by simp))
      exact le_trans hc1 hMN
    calc
      ∑ k ∈ S.filter (fun k => ¬ k ≤ Nat.sqrt M), (6 : ℝ) / (Real.log (k : ℝ)) ^ 4
          ≤ ((S.filter (fun k => ¬ k ≤ Nat.sqrt M)).card : ℝ) * (1536 / (Real.log N) ^ 4) := h1
      _ ≤ N * (1536 / (Real.log N) ^ 4) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1536 * (N / (Real.log N) ^ 4) := by ring
  exact add_le_add hlo hhi

/-- MVT shift bound `|pntMainF M - pntMainF N| ≤ 7` for `4 ≤ M ≤ N < M + 1`. -/
private lemma pntMainF_shift_le {N : ℝ} {M : ℕ}
    (hM4 : (4 : ℝ) ≤ (M : ℝ)) (hMN : (M : ℝ) ≤ N) (hNlt : N < (M : ℝ) + 1) :
    |pntMainF (M : ℝ) - pntMainF N| ≤ 7 := by
  by_cases heq : (M : ℝ) = N
  · simp [heq]
  · have hlt : (M : ℝ) < N := lt_of_le_of_ne hMN heq
    have hcont : ContinuousOn pntMainF (Set.Icc (M : ℝ) N) := by
      intro x hx
      exact (hasDerivAt_pntMainF (by linarith [hx.1])).continuousAt.continuousWithinAt
    have hdiff :
        ∀ x ∈ Set.Ioo (M : ℝ) N,
          HasDerivAt pntMainF (1 / Real.log x - 6 / (Real.log x) ^ 4) x := by
      intro x hx
      exact hasDerivAt_pntMainF (by linarith [hx.1])
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope pntMainF
      (fun x => 1 / Real.log x - 6 / (Real.log x) ^ 4) hlt hcont hdiff
    have hsub : pntMainF N - pntMainF (M : ℝ) =
        (1 / Real.log ξ - 6 / (Real.log ξ) ^ 4) * (N - (M : ℝ)) := by
      have hne : N - (M : ℝ) ≠ 0 := by linarith
      exact ((eq_div_iff hne).mp hξ_eq).symm
    have hlogξ_ge1 : 1 ≤ Real.log ξ := by
      have hexp1_lt4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      have hξ_ge : Real.exp 1 ≤ ξ := by linarith [hξ.1]
      have hξ_pos : 0 < ξ := by linarith [hξ.1]
      rw [← Real.exp_log hξ_pos] at hξ_ge
      exact Real.exp_le_exp.mp hξ_ge
    have hlogξ_pos : 0 < Real.log ξ := lt_of_lt_of_le zero_lt_one hlogξ_ge1
    have hd1 : 1 / Real.log ξ ≤ 1 := by
      rw [div_le_one hlogξ_pos]; exact hlogξ_ge1
    have hd2 : 6 / (Real.log ξ) ^ 4 ≤ 6 := by
      have hpow1 : 1 ≤ (Real.log ξ) ^ 4 := one_le_pow₀ hlogξ_ge1
      rw [div_le_iff₀ (pow_pos hlogξ_pos 4)]
      linarith
    have hderiv_abs : |1 / Real.log ξ - 6 / (Real.log ξ) ^ 4| ≤ 7 := by
      have h1 : 0 ≤ 1 / Real.log ξ := by positivity
      have h2 : 0 ≤ 6 / (Real.log ξ) ^ 4 := by positivity
      rw [abs_le]
      constructor <;> linarith
    rw [abs_sub_comm, hsub, abs_mul, abs_of_pos (by linarith : 0 < N - (M : ℝ))]
    nlinarith [hNlt, hderiv_abs]

/-! ## §5. Theorem 2: `pnt_third_order_proved` -/

/-- `N / (log N)^4 = N * (log N)^(-4)` for `log N > 0`, transferring BigO bounds. -/
private lemma BigO_rpow_neg4_to_div_pow4 {f : ℝ → ℝ}
    (hf : BigO f (fun N => N * (Real.log N) ^ (-4 : ℝ))) :
    BigO f (fun N => N / (Real.log N) ^ 4) := by
  rcases hf with ⟨C, x₀, hC, hf⟩
  refine ⟨C, max (Real.exp 1) x₀, hC, ?_⟩
  intro N hN
  have hN1 : Real.exp 1 ≤ N := le_of_max_le_left hN
  have hN2 : x₀ ≤ N := le_of_max_le_right hN
  have hNpos : 0 < N := lt_of_lt_of_le (Real.exp_pos 1) hN1
  have hlogpos : 0 < Real.log N := by
    rw [← Real.exp_log hNpos] at hN1
    linarith [Real.exp_le_exp.mp hN1]
  have hEq : N * (Real.log N) ^ (-4 : ℝ) = N / (Real.log N) ^ 4 := by
    rw [Real.rpow_neg hlogpos.le]
    have h4 : (Real.log N) ^ (4 : ℝ) = (Real.log N) ^ (4 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (Real.log N) 4
    rw [h4, div_eq_mul_inv]
  have hb := hf N hN2
  dsimp only at hb ⊢
  rwa [hEq] at hb

/-- Main theorem 2: `π(N) = N/log N + N/(log N)² + 2 N/(log N)³ + O(N/(log N)⁴)`. -/
theorem pnt_third_order :
    BigO (fun N : ℝ =>
      primeCount N - (N / Real.log N + N / (Real.log N) ^ 2 + 2 * N / (Real.log N) ^ 3))
      (fun N => N / (Real.log N) ^ 4) := by
  rcases exists_theta_err_bound with ⟨c, C₁, hc, hC₁, hE⟩
  have hdec_exp :
      BigO (fun N => N * Real.exp (-(c / 2) * Real.sqrt (Real.log N)))
        (fun N => N / (Real.log N) ^ 4) :=
    BigO_rpow_neg4_to_div_pow4
      (BigO_mul_left (exp_neg_c_sqrt_log_isBigO_rpow (c / 2) 4 (by linarith)))
  have hdec_sqrt :
      BigO (fun N => Real.sqrt N) (fun N => N / (Real.log N) ^ 4) :=
    BigO_rpow_neg4_to_div_pow4 (sqrt_isBigO_mul_log_rpow 4)
  rcases hdec_exp with ⟨K1, x1, hK1, hdec_exp⟩
  rcases hdec_sqrt with ⟨K2, x2, hK2, hdec_sqrt⟩
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let Cconst : ℝ :=
    7 + |pntMainG 2| + 1 / (Real.log 2) ^ 2 + 4 / (Real.log 2) ^ 2 +
      C₁ / (Real.log 2) ^ 2 + 6 / (Real.log 2) ^ 4
  let Cexp : ℝ := C₁ / Real.log 2 + C₁ / (Real.log 2) ^ 2
  let K : ℝ := Cexp * K1 + Cconst * K2 + 1536
  have hK : 0 < K := by positivity
  refine ⟨K, max (max (Real.exp 1) 4) (max x1 x2), hK, ?_⟩
  intro N hN
  have hN_e : Real.exp 1 ≤ N := le_trans (le_max_left _ _) (le_of_max_le_left hN)
  have hN4 : (4 : ℝ) ≤ N := le_trans (le_max_right _ _) (le_of_max_le_left hN)
  have hNx1 : x1 ≤ N := le_trans (le_max_left _ _) (le_of_max_le_right hN)
  have hNx2 : x2 ≤ N := le_trans (le_max_right _ _) (le_of_max_le_right hN)
  have hNpos : 0 < N := by linarith
  have hlog1 : 1 ≤ Real.log N := by
    rw [← Real.exp_log hNpos] at hN_e
    exact Real.exp_le_exp.mp hN_e
  have hlogpos : 0 < Real.log N := lt_of_lt_of_le zero_lt_one hlog1
  let M : ℕ := ⌊N⌋₊
  have hMN : (M : ℝ) ≤ N := Nat.floor_le hNpos.le
  have hNlt : N < (M : ℝ) + 1 := Nat.lt_floor_add_one N
  have hM4_real : (4 : ℝ) ≤ (M : ℝ) := by
    have : 4 ≤ M := Nat.le_floor hN4
    exact_mod_cast this
  have hM2 : 2 ≤ M := by
    have : 4 ≤ M := Nat.le_floor hN4
    omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hsqrtN_le_M : Real.sqrt N ≤ (M : ℝ) := by
    have hhalf : Real.sqrt N ≤ N / 2 := by
      rw [Real.sqrt_le_iff]
      constructor
      · linarith
      · nlinarith
    have hhalf_le_M : N / 2 ≤ (M : ℝ) := by linarith
    linarith
  have hlogM_ge : (1 / 2 : ℝ) * Real.log N ≤ Real.log (M : ℝ) := by
    have h1 : Real.log (Real.sqrt N) ≤ Real.log (M : ℝ) :=
      Real.log_le_log (Real.sqrt_pos.mpr hNpos) hsqrtN_le_M
    rw [Real.log_sqrt hNpos.le] at h1
    linarith
  have hlogM_le : Real.log (M : ℝ) ≤ Real.log N := Real.log_le_log hMpos hMN
  have hlogM_ge_log2 : Real.log 2 ≤ Real.log (M : ℝ) := Real.log_le_log (by norm_num) (by linarith)
  have hlogM_pos : 0 < Real.log (M : ℝ) := lt_of_lt_of_le hlog2_pos hlogM_ge_log2
  have hsqrt_logM :
      Real.sqrt (Real.log N) / Real.sqrt 2 ≤ Real.sqrt (Real.log (M : ℝ)) := by
    have h1 : Real.sqrt ((1 / 2 : ℝ) * Real.log N) ≤ Real.sqrt (Real.log (M : ℝ)) :=
      Real.sqrt_le_sqrt hlogM_ge
    have h2 :
        Real.sqrt ((1 / 2 : ℝ) * Real.log N) = Real.sqrt (Real.log N) / Real.sqrt 2 := by
      rw [show (1 / 2 : ℝ) * Real.log N = Real.log N / 2 by ring]
      exact Real.sqrt_div hlogpos.le 2
    linarith
  -- Step 1: Express `primeCount N` via Abel summation.
  have hpi :
      primeCount N =
        thetaNat M / Real.log (M : ℝ) +
          ∑ k ∈ Finset.Ico 2 M,
            thetaNat k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    have hfilter :
        (Finset.range (M + 1)).filter (fun n => Nat.Prime n ∧ (n : ℝ) ≤ N) =
          (Finset.range (M + 1)).filter (fun n => Nat.Prime n) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
      intro hn
      have hnM : n ≤ M := Nat.lt_succ_iff.mp hn
      have hnN : (n : ℝ) ≤ N := le_trans (by exact_mod_cast hnM) hMN
      simp [hnN]
    have hcard_sum :
        primeCount N =
          ∑ p ∈ (Finset.range (M + 1)).filter (fun p => p.Prime),
            (1 / Real.log (p : ℝ)) * Real.log (p : ℝ) := by
      unfold primeCount
      change (((Finset.range (M + 1)).filter (fun n => Nat.Prime n ∧ (n : ℝ) ≤ N)).card : ℝ) = _
      rw [hfilter, Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl ?_
      intro p hp
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have hlogp_pos : 0 < Real.log (p : ℝ) :=
        Real.log_pos (by exact_mod_cast hp_prime.one_lt)
      rw [Nat.cast_one, one_div_mul_cancel hlogp_pos.ne']
    rw [hcard_sum, abel_summation_primes (fun k => 1 / Real.log (k : ℝ)) M hM2]
    have hneg :
        -(∑ k ∈ Finset.Ico 2 M,
            thetaNat k * (1 / Real.log ((k + 1 : ℕ) : ℝ) - 1 / Real.log (k : ℝ))) =
          ∑ k ∈ Finset.Ico 2 M,
            thetaNat k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro k _
      ring
    rw [sub_eq_add_neg, hneg]
    ring
  -- Step 2: Shift bound `|pntMainF M - pntMainF N| ≤ 7`.
  have hF_shift : |pntMainF (M : ℝ) - pntMainF N| ≤ 7 :=
    pntMainF_shift_le hM4_real hMN hNlt
  -- Step 3: Decompose `primeCount N - pntMainF N`.
  let E : ℕ → ℝ := fun k => thetaNat k - (k : ℝ)
  have hdecomp :
      primeCount N - pntMainF N =
        (∑ k ∈ Finset.Ico 2 M,
            ((k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) -
              (pntMainG ((k + 1 : ℕ) : ℝ) - pntMainG (k : ℝ)))) -
          pntMainG 2 +
          E M / Real.log (M : ℝ) +
          (∑ k ∈ Finset.Ico 2 M,
            E k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) +
          (pntMainF (M : ℝ) - pntMainF N) := by
    rw [hpi]
    have hsplit_sum :
        ∑ k ∈ Finset.Ico 2 M,
            thetaNat k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
          (∑ k ∈ Finset.Ico 2 M,
            (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) +
          (∑ k ∈ Finset.Ico 2 M,
            E k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro k _
      dsimp [E]
      ring
    have htel :
        ∑ k ∈ Finset.Ico 2 M, (pntMainG ((k + 1 : ℕ) : ℝ) - pntMainG (k : ℝ)) =
          pntMainG (M : ℝ) - pntMainG 2 := by
      simpa using sum_Ico_sub_telescope (fun k => pntMainG (k : ℝ)) M hM2
    rw [hsplit_sum, Finset.sum_sub_distrib, htel]
    have hFM : pntMainF (M : ℝ) = (M : ℝ) / Real.log (M : ℝ) + pntMainG (M : ℝ) := by
      unfold pntMainF pntMainG
      ring
    rw [hFM]
    dsimp [E]
    ring
  -- Piece 1: Boundary error `|E M / log M|`.
  have hEM_bound :
      |E M / Real.log (M : ℝ)| ≤
        (C₁ / Real.log 2) * (N * Real.exp (-(c / 2) * Real.sqrt (Real.log N))) := by
    rw [abs_div, abs_of_pos hlogM_pos]
    have hexp_le :
        Real.exp (-c * Real.sqrt (Real.log (M : ℝ))) ≤
          Real.exp (-(c / 2) * Real.sqrt (Real.log N)) := by
      apply Real.exp_le_exp.mpr
      have hsq2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_iff]
        norm_num
      have hinv : (1 / 2 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by
        rw [one_div]
        exact inv_anti₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)) hsq2
      have h1 : (1 / 2 : ℝ) * Real.sqrt (Real.log N) ≤ Real.sqrt (Real.log N) / Real.sqrt 2 := by
        calc
          (1 / 2 : ℝ) * Real.sqrt (Real.log N)
              = Real.sqrt (Real.log N) * (1 / 2) := by ring
          _ ≤ Real.sqrt (Real.log N) * (Real.sqrt 2)⁻¹ :=
              mul_le_mul_of_nonneg_left hinv (Real.sqrt_nonneg _)
          _ = Real.sqrt (Real.log N) / Real.sqrt 2 := (div_eq_mul_inv _ _).symm
      have h2 := mul_le_mul_of_nonneg_left (le_trans h1 hsqrt_logM) hc.le
      linarith
    calc
      |E M| / Real.log (M : ℝ)
          ≤ (C₁ * (M : ℝ) * Real.exp (-c * Real.sqrt (Real.log (M : ℝ)))) / Real.log 2 := by
            apply div_le_div₀ (by positivity) (hE M hM2) hlog2_pos hlogM_ge_log2
      _ ≤ (C₁ * N * Real.exp (-(c / 2) * Real.sqrt (Real.log N))) / Real.log 2 := by
            apply div_le_div_of_nonneg_right _ hlog2_pos.le
            apply mul_le_mul (mul_le_mul_of_nonneg_left hMN hC₁.le) hexp_le (Real.exp_pos _).le (by positivity)
      _ = (C₁ / Real.log 2) * (N * Real.exp (-(c / 2) * Real.sqrt (Real.log N))) := by ring
  -- Piece 2: Sum error `|∑_{2 ≤ k < M} E k (1/log k - 1/log(k+1))|`.
  have hEsum_bound :
      |∑ k ∈ Finset.Ico 2 M,
          E k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))| ≤
        (C₁ / (Real.log 2) ^ 2) * Real.sqrt N +
          (C₁ / (Real.log 2) ^ 2) * (N * Real.exp (-(c / 2) * Real.sqrt (Real.log N))) := by
    have htri := Finset.abs_sum_le_sum_abs
      (fun k => E k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) (Finset.Ico 2 M)
    have hterm :
        ∀ k ∈ Finset.Ico 2 M,
          |E k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))| ≤
            (C₁ / (Real.log 2) ^ 2) * Real.exp (-c * Real.sqrt (Real.log (k : ℝ))) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hlogk_ge : Real.log 2 ≤ Real.log (k : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hk2)
      have hlogk_pos : 0 < Real.log (k : ℝ) := lt_of_lt_of_le hlog2_pos hlogk_ge
      have hlogk1_ge : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log hk_pos (by exact_mod_cast (Nat.le_succ k))
      have hlogk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) := lt_of_lt_of_le hlogk_pos hlogk1_ge
      have hdiff_eq :
          1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) =
            (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) /
              (Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) := by
        field_simp [hlogk_pos.ne', hlogk1_pos.ne']
      have hdiff_nonneg : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
        rw [hdiff_eq]
        exact div_nonneg (by linarith) (mul_pos hlogk_pos hlogk1_pos).le
      have hdiff_le :
          1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) ≤
            (1 / (k : ℝ)) / (Real.log 2) ^ 2 := by
        rw [hdiff_eq]
        have hnum := (log_succ_sub_log_bounds (by omega : 1 ≤ k)).2
        have hden : (Real.log 2) ^ 2 ≤ Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) := by
          rw [sq]
          exact mul_le_mul hlogk_ge (le_trans hlogk_ge hlogk1_ge) hlog2_pos.le hlogk_pos.le
        exact div_le_div₀ (by positivity) hnum (pow_pos hlog2_pos 2) hden
      rw [abs_mul, abs_of_nonneg hdiff_nonneg]
      calc
        |E k| * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))
            ≤ (C₁ * (k : ℝ) * Real.exp (-c * Real.sqrt (Real.log (k : ℝ)))) *
                ((1 / (k : ℝ)) / (Real.log 2) ^ 2) := by
              apply mul_le_mul (hE k hk2) hdiff_le hdiff_nonneg (by positivity)
        _ = (C₁ / (Real.log 2) ^ 2) * Real.exp (-c * Real.sqrt (Real.log (k : ℝ))) := by
              field_simp [hk_pos.ne']
    have hsum1 := le_trans htri (Finset.sum_le_sum hterm)
    rw [← Finset.mul_sum] at hsum1
    have hsum2 := sum_exp_neg_c_sqrt_log_le hc M hM2
    have hsqrtM : Real.sqrt (M : ℝ) ≤ Real.sqrt N := Real.sqrt_le_sqrt hMN
    have hexp_le :
        Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log (M : ℝ))) ≤
          Real.exp (-(c / 2) * Real.sqrt (Real.log N)) := by
      apply Real.exp_le_exp.mpr
      have h1 :
          (c / Real.sqrt 2) * (Real.sqrt (Real.log N) / Real.sqrt 2) =
            (c / 2) * Real.sqrt (Real.log N) := by
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        field_simp
        rw [hsq2]
      have h2 := mul_le_mul_of_nonneg_left hsqrt_logM
        (div_pos hc (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))).le
      linarith
    have hMexp :
        (M : ℝ) * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log (M : ℝ))) ≤
          N * Real.exp (-(c / 2) * Real.sqrt (Real.log N)) :=
      mul_le_mul hMN hexp_le (Real.exp_pos _).le hNpos.le
    have hcoeff_nn : 0 ≤ C₁ / (Real.log 2) ^ 2 := by positivity
    calc
      |∑ k ∈ Finset.Ico 2 M,
          E k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))|
          ≤ (C₁ / (Real.log 2) ^ 2) *
              (Real.sqrt (M : ℝ) + (M : ℝ) * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log (M : ℝ)))) :=
            le_trans hsum1 (mul_le_mul_of_nonneg_left hsum2 hcoeff_nn)
      _ ≤ (C₁ / (Real.log 2) ^ 2) *
              (Real.sqrt N + N * Real.exp (-(c / 2) * Real.sqrt (Real.log N))) :=
            mul_le_mul_of_nonneg_left (add_le_add hsqrtM hMexp) hcoeff_nn
      _ = (C₁ / (Real.log 2) ^ 2) * Real.sqrt N +
            (C₁ / (Real.log 2) ^ 2) * (N * Real.exp (-(c / 2) * Real.sqrt (Real.log N))) := by ring
  -- Piece 3: Main discrete-vs-G sum error.
  have hMain_bound :
      |∑ k ∈ Finset.Ico 2 M,
          ((k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) -
            (pntMainG ((k + 1 : ℕ) : ℝ) - pntMainG (k : ℝ)))| ≤
        (2 / (Real.log 2) ^ 2) * Real.log N +
          1 / (Real.log 2) ^ 2 +
          (6 / (Real.log 2) ^ 4) * Real.sqrt N +
          1536 * (N / (Real.log N) ^ 4) := by
    have htri := Finset.abs_sum_le_sum_abs
      (fun k : ℕ => (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) -
        (pntMainG ((k + 1 : ℕ) : ℝ) - pntMainG (k : ℝ))) (Finset.Ico 2 M)
    have hstep_sum := Finset.sum_le_sum (s := Finset.Ico 2 M)
      (fun k hk => step_mainG_bound (Finset.mem_Ico.mp hk).1)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hstep_sum
    have h3a :
        (2 / (Real.log 2) ^ 2) *
            (∑ k ∈ Finset.Ico 2 M, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) ≤
          (2 / (Real.log 2) ^ 2) * Real.log N := by
      rw [sum_Ico_sub_telescope (fun k => Real.log (k : ℝ)) M hM2]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hlog2_cast : 0 ≤ Real.log ((2 : ℕ) : ℝ) := by
        norm_num; exact Real.log_nonneg (by norm_num)
      linarith
    have h3b :
        ∑ k ∈ Finset.Ico 2 M,
            (1 / (Real.log (k : ℝ)) ^ 2 - 1 / (Real.log ((k + 1 : ℕ) : ℝ)) ^ 2) ≤
          1 / (Real.log 2) ^ 2 := by
      have htel := sum_Ico_sub_telescope (fun k => -(1 / (Real.log (k : ℝ)) ^ 2)) M hM2
      have hEq :
          ∑ k ∈ Finset.Ico 2 M,
              (1 / (Real.log (k : ℝ)) ^ 2 - 1 / (Real.log ((k + 1 : ℕ) : ℝ)) ^ 2) =
            ∑ k ∈ Finset.Ico 2 M,
              (-(1 / (Real.log ((k + 1 : ℕ) : ℝ)) ^ 2) - -(1 / (Real.log (k : ℝ)) ^ 2)) := by
        refine Finset.sum_congr rfl ?_
        intro k _; ring
      rw [hEq, htel]
      norm_num
      positivity
    have h3c := sum_six_div_log_pow4_le hlogpos hM2 hMN hlogM_ge
    linarith
  -- Combine all pieces and apply the two BigO bounds.
  have hlogN_le_2sqrtN : Real.log N ≤ 2 * Real.sqrt N := log_le_two_sqrt hNpos
  have h1_le_sqrtN : (1 : ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) hNpos.le]
    linarith
  have hgpos : 0 < N / (Real.log N) ^ 4 := div_pos hNpos (pow_pos hlogpos 4)
  have hb1 := hdec_exp N hNx1
  have hb2 := hdec_sqrt N hNx2
  dsimp only at hb1 hb2 ⊢
  rw [abs_of_pos (mul_pos hNpos (Real.exp_pos _)), abs_of_pos hgpos] at hb1
  rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hgpos] at hb2
  have hgoal_eq :
      primeCount N - (N / Real.log N + N / (Real.log N) ^ 2 + 2 * N / (Real.log N) ^ 3) =
        primeCount N - pntMainF N := by
    unfold pntMainF
    ring
  rw [hgoal_eq, hdecomp, abs_of_pos hgpos]
  have htri :
      |(∑ k ∈ Finset.Ico 2 M,
            ((k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) -
              (pntMainG ((k + 1 : ℕ) : ℝ) - pntMainG (k : ℝ)))) -
          pntMainG 2 +
          E M / Real.log (M : ℝ) +
          (∑ k ∈ Finset.Ico 2 M,
            E k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) +
          (pntMainF (M : ℝ) - pntMainF N)| ≤
        |∑ k ∈ Finset.Ico 2 M,
            ((k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) -
              (pntMainG ((k + 1 : ℕ) : ℝ) - pntMainG (k : ℝ)))| +
          |pntMainG 2| +
          |E M / Real.log (M : ℝ)| +
          |∑ k ∈ Finset.Ico 2 M,
            E k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))| +
          |pntMainF (M : ℝ) - pntMainF N| := by
    have t1 := abs_add_le
      ((∑ k ∈ Finset.Ico 2 M,
            ((k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) -
              (pntMainG ((k + 1 : ℕ) : ℝ) - pntMainG (k : ℝ)))) -
          pntMainG 2 +
          E M / Real.log (M : ℝ) +
          (∑ k ∈ Finset.Ico 2 M,
            E k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))))
      (pntMainF (M : ℝ) - pntMainF N)
    have t2 := abs_add_le
      ((∑ k ∈ Finset.Ico 2 M,
            ((k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) -
              (pntMainG ((k + 1 : ℕ) : ℝ) - pntMainG (k : ℝ)))) -
          pntMainG 2 +
          E M / Real.log (M : ℝ))
      (∑ k ∈ Finset.Ico 2 M,
            E k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)))
    have t3 := abs_add_le
      ((∑ k ∈ Finset.Ico 2 M,
            ((k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) -
              (pntMainG ((k + 1 : ℕ) : ℝ) - pntMainG (k : ℝ)))) -
          pntMainG 2)
      (E M / Real.log (M : ℝ))
    have t4 := abs_sub
      (∑ k ∈ Finset.Ico 2 M,
            ((k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) -
              (pntMainG ((k + 1 : ℕ) : ℝ) - pntMainG (k : ℝ))))
      (pntMainG 2)
    linarith
  have hCconst_nonneg : 0 ≤ Cconst := by positivity
  have hCexp_nonneg : 0 ≤ Cexp := by positivity
  have hterm_comb :
      |∑ k ∈ Finset.Ico 2 M,
            ((k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) -
              (pntMainG ((k + 1 : ℕ) : ℝ) - pntMainG (k : ℝ)))| +
        |pntMainG 2| +
        |E M / Real.log (M : ℝ)| +
        |∑ k ∈ Finset.Ico 2 M,
            E k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))| +
        |pntMainF (M : ℝ) - pntMainF N| ≤
      Cexp * (N * Real.exp (-(c / 2) * Real.sqrt (Real.log N))) +
        Cconst * Real.sqrt N +
        1536 * (N / (Real.log N) ^ 4) := by
    have hconst_le :
        (7 + |pntMainG 2| + 1 / (Real.log 2) ^ 2) * 1 ≤
          (7 + |pntMainG 2| + 1 / (Real.log 2) ^ 2) * Real.sqrt N :=
      mul_le_mul_of_nonneg_left h1_le_sqrtN (by positivity)
    have hlog_le :
        (2 / (Real.log 2) ^ 2) * Real.log N ≤ (4 / (Real.log 2) ^ 2) * Real.sqrt N := by
      calc
        (2 / (Real.log 2) ^ 2) * Real.log N
            ≤ (2 / (Real.log 2) ^ 2) * (2 * Real.sqrt N) :=
              mul_le_mul_of_nonneg_left hlogN_le_2sqrtN (by positivity)
        _ = (4 / (Real.log 2) ^ 2) * Real.sqrt N := by ring
    dsimp [Cconst, Cexp]
    linarith [hMain_bound, hEM_bound, hEsum_bound, hF_shift, hconst_le, hlog_le]
  have hm1 := mul_le_mul_of_nonneg_left hb1 hCexp_nonneg
  have hm2 := mul_le_mul_of_nonneg_left hb2 hCconst_nonneg
  have hfinal :
      Cexp * (N * Real.exp (-(c / 2) * Real.sqrt (Real.log N))) +
        Cconst * Real.sqrt N +
        1536 * (N / (Real.log N) ^ 4) ≤
      K * (N / (Real.log N) ^ 4) := by
    calc
      Cexp * (N * Real.exp (-(c / 2) * Real.sqrt (Real.log N))) +
          Cconst * Real.sqrt N +
          1536 * (N / (Real.log N) ^ 4)
          ≤ Cexp * (K1 * (N / (Real.log N) ^ 4)) +
              Cconst * (K2 * (N / (Real.log N) ^ 4)) +
              1536 * (N / (Real.log N) ^ 4) := by
            linarith [hm1, hm2]
      _ = K * (N / (Real.log N) ^ 4) := by dsimp [K]; ring
  exact le_trans htri (le_trans hterm_comb hfinal)

end
