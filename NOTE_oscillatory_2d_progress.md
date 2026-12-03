# Two-dimensional oscillatory integral (§20.6.4.8) — progress note

Scope: Lemma 20.6.4.8a (phase derivatives) and the §20.6.4.8 size bound for
`∬_{[1,T]²} ω e^{iΦ₂d}`, the paper’s tool for the entropy `k=0` term and the
β-layer (§20.6.4.6).

Module: `Goldbach/Chapter20c_OscillatoryIntegral.lean`.

## Status

| Piece | Status |
|---|---|
| `Phi2d` / `Phi2d_manuscript` rewrite | **proved** |
| `hasDerivAt_Phi2d_x` / `hasDerivAt_Phi2d_y` | **proved** (`∂ = log(2N·/(x+y))`) |
| `lemma_20_6_4_8a` | **proved** (sharp form `≥ log N`) |
| `oscillatoryIntegral2d` / `A0ent` | **defined** (continuous model) |
| `axiom oscillatory_integral_2d_bound` | **documented external axiom** (`o(N)`) |
| `A0ent_o_of_N` | **proved** (= the axiom) |
| Partition of unity / 2D IBP / discretization | **out of scope** |
| Closing `T1piece = o(N)` | **untouched** (needs β-layer + “1”-part too) |

## Paper content

* Lemma 20.6.4.8a: phase `Φ₂d` has
  `∂ₓ = log(2Nx/(x+y))`, `∂ᵧ = log(2Ny/(x+y))`, and
  `max(|∂ₓ|,|∂ᵧ|) ≥ L − O(1)` on `[1,T]²` (proved here as `≥ log N`).
* §20.6.4.8: under `|ω| ≪ (log x)²(log y)²/√(x+y)` and suitable `T`,
  `|∬ ω e^{iΦ}| = N^{1/2+ε/2+o(1)} = o(N)`. The IBP that produces the sharp
  power is packaged as `oscillatory_integral_2d_bound` (same honesty convention
  as `perron_representation_axiom`).
