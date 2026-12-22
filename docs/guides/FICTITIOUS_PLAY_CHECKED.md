# Quantitative, Stochastic, and Mirror-Map Smooth Fictitious Play (`11.02`–`11.04`)

This guide documents the Lean 4 upgrades completing Section 11 entries `11.02`, `11.03`, and
`11.04` to `Checked` status on top of `QuantitativeFictitiousPlay.lean`,
`PotentialFictitiousPlay.lean`, and `GeneralFTRL.lean`.

## 1. Quantitative Discrete Zero-Sum Fictitious Play (`11.02`)

[`OptimizationDynamics/Convergence/Game/QuantitativeFictitiousPlayRate.lean`](../../OptimizationDynamics/Convergence/Game/QuantitativeFictitiousPlayRate.lean)
establishes both upper and lower bounds for actual simultaneous discrete fictitious play
`IsMatrixFictitiousPlay M a b` with arbitrary tie-breaking on finite matrix games
`M : Matrix I J ℝ` (`|M i j| ≤ B`):

* **`robinson_full_support_duality_gap_le`** (`[robinson1951]`): if every row and column pure
  action is played at least once on `[s, T]`, then `dualityGap (x_T, y_T) ≤ 4 B (T - s) / T`.
* **`robinson_shapiro_duality_gap_rate`** (`[shapiro1958]`): self-contained strong induction on
  `k = |I| + |J| - 2` proving the explicit finite-time bound
  `dualityGap (x_T, y_T) ≤ 2 B (4 (|I| + |J|) - 10) T^{-1/(|I| + |J| - 2)}` for all `T ≥ 1`.
* **`daskalakis_pan_identity_lower_bound`** (`[daskalakis2014]`): explicit adversarial
  tie-breaking `IsMatrixFictitiousPlay` trajectory on `1 : Matrix (Fin 2) (Fin 2) ℝ` with
  `1 / (2 √T) ≤ dualityGap (x_T, y_T)` for every `T ≥ 1`.

## 2. Multiplayer Potential Stochastic Fictitious Play (`11.03`)

[`OptimizationDynamics/Convergence/Game/PotentialStochasticFP.lean`](../../OptimizationDynamics/Convergence/Game/PotentialStochasticFP.lean)
extends `11.03` beyond zero-sum matrix games to arbitrary finite non-zero-sum exact-potential
games `(normalForm ℓ).IsPotential P` on filtered probability spaces `(Ω, ℱ, μ)` with centered `L²`
martingale-difference noise and arbitrary mixed/pure best-response tie-breaking:

* **`stochasticPotentialFP_almost_sure_convergence`** (`[monderer1996a]`, `[benaim1999]`): proves
  almost-sure convergence of the expected potential `Φ(x_n)`, summability `∑ η_n e_n < ∞` of
  weighted best-response improvement gaps, `e_n → 0`, Nash optimality of every cluster point, and
  `x_n → {p | (mixedExtension ℓ).IsNashEquilibrium p}` via `MeasureTheory.robbinsSiegmund` and
  `L²` martingale convergence.
* **`stochasticPotentialFP_expected_best_gap_le`** (`[monderer1996a]`, `[benaim1999]`): finite-time
  expected weighted gap bound `∑_{k < T} η_k E[e_k] ≤ E[Φ(x₀) - Φ_min] + L ∑_{k < T} η_k² (B² + σ_k²)`.

## 3. General Mirror-Map Smooth Fictitious Play (`11.04`)

[`OptimizationDynamics/Convergence/Game/MirrorSmoothFictitiousPlay.lean`](../../OptimizationDynamics/Convergence/Game/MirrorSmoothFictitiousPlay.lean)
generalizes smooth (logit) fictitious play from finite simplices to arbitrary real normed spaces
`E` and arbitrary `c`-quadratic Fenchel-coupling mirror maps `M : MirrorMapOn E K`:

* **`isMirrorQRE_approx_nash`** (`[fudenberg1998]`): every mirror QRE is a `τ D_i`-approximate
  Nash equilibrium whenever regularizer variation is bounded by `D_i` on `K_i`.
* **`dampedMirrorSmoothFP_converges_to_qre`** (`[fudenberg1998]`): on complete real normed spaces,
  strict contraction at rate `ρ = L_G / (2 c τ) < 1` yields a unique mirror QRE `x*` and explicit
  damped convergence `‖x_n - x*‖ ≤ (∏_{k<n} (1 - (1 - ρ) η_k)) ‖x₀ - x*‖`.
* **`mirrorSmoothFP_vanishing_temp_hannan_consistent`** (`[fudenberg1998]`): explicit
  `τ D + T G² / (4 c τ)` regret bound (optimal `O(G √(D T / c))` Hannan consistency).
* **`mirrorSmoothFP_continuous_reg_gap_decay`** (`[hofbauer2002]`): proves Danskin's envelope
  theorem (`hasDerivAt_mirrorConjugate_comp`) directly from `IsQuadraticFenchelCoupling` and
  derives exact `O(e^{-t})` exponential decay of the regularized Fenchel duality gap on arbitrary
  real normed spaces `E₁ × E₂`.
