# Multidimensional Nonquadratic Langevin Diffusions, Gibbs Invariance, and ULA Bias (`23.18`, `23.19`)

This guide documents the Lean 4 formalization upgrading roadmap entries **`23.18`** (Langevin
invariant measures) and **`23.19`** (Langevin discretization bias) from `Partial` to **`Checked`**
for arbitrary Euclidean dimension `d : ℕ` and arbitrary `C¹` `m`-strongly convex, `L`-smooth
(nonquadratic) potentials `U : EuclideanSpace ℝ (Fin d) → ℝ`.

## Modules

1. **`OptimizationDynamics/Transport/MultidimWiener.lean`**
   - Product canonical Wiener probability `multidimWienerMeasure d` on
     `WienerPath d := Fin d → C(ℝ≥0, ℝ)`.
   - Standard `d`-dimensional Brownian motion `stdBrownian d`, weak Markov shift
     `mdimPathShift d t₀`, and clamped past path `mdimPathClamp d t₀`.
   - Exact joint law `multidimWienerMeasure_map_shift_clamp` and past-shift independence
     `multidimWienerMeasure_map_past_shift`.
   - Exact Gaussian increment law `stdBrownian_increment_map_eq` (`stdNormalVec d`) and second
     moment `integral_norm_sq_stdBrownian` (`d * t`).

2. **`OptimizationDynamics/Transport/MultidimLangevinSDE.lean`** (`23.18`)
   - Step-by-step Picard–Banach contraction on `C([0, δ], ℝ^d)` (`δ = 1 / (2 max L 0 + 1)`)
     constructing the globally defined continuous pathwise solution `globalLangevinSol` of
     `X_t = x₀ - ∫₀ᵗ ∇U(X_u) du + w(t)` for every continuous driving path `w : C(ℝ≥0, ℝ^d)` and
     all `t ≥ 0`.
   - `globalLangevinSol_integral_eq`, `globalLangevinSol_unique` (Gronwall uniqueness),
     `continuous_globalLangevinSol_pair`, `globalLangevinSol_add` (flow property), and
     `globalLangevinSol_eq_of_eq_on_Iic` (adaptedness).

3. **`OptimizationDynamics/Transport/MultidimLangevinDiffusion.lean`** (`23.18`)
   - `multidimLangevin_sde_and_unique` (`@[main_result]`, `[brownian2026]`): pathwise continuity,
     almost-sure SDE satisfaction, and pathwise uniqueness among all continuous solutions over
     `WienerPath d`.
   - `multidimLangevin_synchronous_contraction`: pathwise Bakry–Émery contraction
     `‖X_t^{x₀}(ω) - X_t^{y₀}(ω)‖ ≤ exp(-m t) ‖x₀ - y₀‖`.
   - `multidimLangevinKernel_comp` (`@[main_result]`, `[brownian2026]`): exact Chapman–Kolmogorov
     semigroup `P_{t₂} ∘ₖ P_{t₁} = P_{t₁ + t₂}`.
   - `multidimLangevin_wasserstein_two_contraction` (`@[main_result]`, `[durmusmoulines2019]`):
     `W₂(P_t μ, P_t ν) ≤ exp(-m t) W₂(μ, ν)` on `P₂(ℝ^d)` (with `L²` finiteness via Gronwall and
     Tonelli).

4. **`OptimizationDynamics/Transport/MultidimLangevinBias.lean`** (`23.19`)
   - Synchronously coupled Euler–Maruyama recursion `eulerPath` and continuous interpolation
     `eulerInterp` driven by the same canonical Brownian path `stdBrownian d`.
   - `eulerPath_hasLaw_ulaIterate`: exact marginal law `ulaIterate hU hh0 hhL μ₀ k` for all `k`.
   - `eulerPath_second_moment_le`: uniform-in-`k` second-moment bound `E[‖X̄_k - x_*‖²] ≤ M₀ + 2d/m`.
   - `multidim_ula_vs_langevin_wasserstein_two_le` (`@[main_result]`, `[durmusmoulines2019]`):
     time-uniform `O(√(d h))` `W₂` discretization error
     `W₂(ulaIterate μ₀ k, P_{k h} μ₀) ≤ (L / m) √(2 d h + L² (M₀ + 2 d / m) h²)`.

5. **`OptimizationDynamics/Transport/MultidimLangevinInvariance.lean`** (`23.18`, `23.19`)
   - `multidimLangevin_gibbs_invariant` (`@[main_result]`, `[durmusmoulines2019]`): exact
     invariance `P_t (gibbsMeasure U hU) = gibbsMeasure U hU` for all `t ≥ 0`, proved via the
     Euler–Maruyama discretization limit `h_k = t / (k + 1) → 0⁺` through
     `nonasymptotic_ula_gibbs_wassersteinTwo_le`.
   - `multidimLangevin_exists_unique_invariant_gibbs` (`@[main_result]`, `[durmusmoulines2019]`):
     global uniqueness in `P₂(ℝ^d)` for every `t > 0` and exponential `W₂` convergence to Gibbs.
   - `multidim_ula_vs_langevin_from_gibbs_le` (`@[main_result]`, `[durmusmoulines2019]`):
     uniform-in-horizon `W₂(ulaIterate π k, P_{k h} π) ≤ 8 (L / m) √(d h)`.
   - `multidim_ula_gibbs_bias_tendsto_zero` (`@[main_result]`, `[durmusmoulines2019]`):
     `W₂(ulaInvariant h, gibbsMeasure U hU) → 0` as `h → 0⁺`.
   - `multidim_gaussian_ula_bias_lower_bound` (`@[main_result]`, `[dalalyan2017]`):
     explicit sharp `√(d m) h / 4` lower bound proving `ulaInvariant h ≠ gibbsMeasure U hU` for
     isotropic `d`-dimensional Gaussians (`d ≥ 1`, `0 < h < 1 / m`).

## Regression Tests

- **`OptimizationDynamicsTest/Transport/MultidimLangevinChecked.lean`**:
  - Genuinely nonquadratic 2D potential `U(x) = ‖x‖² + (1/4) (sin x₀ + cos x₁)` (`m = 7/4`,
    `L = 9/4`) exercising continuous-time Gibbs invariance, exponential `W₂` convergence, and
    vanishing ULA stationary bias.
  - Isotropic 3D Gaussian (`d = 3, m = 2, h = 1/4`) exercising the sharp `√(d m) h / 4` bias
    lower bound and strict Gibbs non-invariance.
