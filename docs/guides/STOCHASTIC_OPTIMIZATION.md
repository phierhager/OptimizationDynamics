# Stochastic optimization convergence theory

```lean
import OptimizationDynamics.Convergence.StochasticOptimization.Basic
import OptimizationDynamics.Convergence.StochasticOptimization.ExpectedSGD
import OptimizationDynamics.Convergence.StochasticOptimization.BiasedSGD
import OptimizationDynamics.Convergence.StochasticOptimization.IterateBoundedness
import OptimizationDynamics.Convergence.StochasticOptimization.PolyakRuppert
import OptimizationDynamics.Convergence.StochasticOptimization.HighProbabilitySGD
```

This module family formalizes five core stochastic optimization entries from Section 8 of the [research program](../RESEARCH_PROGRAM.md) for the shared `robbinsMonro F η ξ (fun _ ↦ x₀)` recursion on a real inner-product space `E` equipped with a filtered probability space `(Ω, ℱ, μ)`.

## Architecture and shared scaffolding

- [`Basic.lean`](../../OptimizationDynamics/Convergence/StochasticOptimization/Basic.lean) packages the one-step recursion measurability, `L²` integrability, smooth descent, and centered conditional-noise identities in `SGDFacts` and `CenteredNoiseFacts`, together with constructors `mkSGDFacts` and `mkCenteredNoiseFacts`.

## Formalized Section 8 entries

### `8.01` — Expected SGD convergence ([`ExpectedSGD.lean`](../../OptimizationDynamics/Convergence/StochasticOptimization/ExpectedSGD.lean))

1. **Nonconvex smooth SGD under ABC expected-smoothness / bounded variance**:
   - `sgd_nonconvex_expected_gradient_sq_abc_le`: general time-varying stepsize bound under conditional second-moment growth `μ[‖ξ n‖² | ℱ n] ≤ 2 A (f(x n) - fmin) + B ‖F(x n)‖² + C`.
   - `sgd_nonconvex_const_step_expected_gradient_sq_le` and `sgd_nonconvex_inv_sqrt_expected_gradient_sq_le`: constant-step and `O(1/√T)` expected average squared gradient-norm bounds.
2. **Polyak–Łojasiewicz (PL) objectives**:
   - `sgd_polyak_lojasiewicz_const_step_expected_objective_gap_le`: geometric decay to a constant-step variance floor under `IsPolyakLojasiewicz`.
   - `sgd_polyak_lojasiewicz_diminishing_expected_objective_gap_le`: `O(1/T)` expected objective gap with diminishing stepsizes `η k = γ / (k + k₀)`.
3. **Smooth convex objectives**:
   - `sgd_convex_ergodic_expected_objective_gap_le`: ergodic expected objective gap for general nonnegative stepsizes.
   - `sgd_convex_const_step_inv_sqrt_expected_objective_gap_le`: `O(1/√T)` ergodic expected objective gap with `η ~ 1/√T`.
4. **Smooth strongly convex objectives**:
   - `sgd_strongly_convex_const_step_mean_square_le`: geometric mean-square contraction to an `O(η σ² / μs)` neighborhood.
   - `sgd_strongly_convex_diminishing_mean_square_le` and `sgd_strongly_convex_diminishing_objective_gap_le`: `O(1/T)` mean-square distance and objective-gap bounds.

### `8.02` — Biased stochastic gradient estimators ([`BiasedSGD.lean`](../../OptimizationDynamics/Convergence/StochasticOptimization/BiasedSGD.lean))

Models biased updates `robbinsMonro F η (fun k ω ↦ b k ω + ξ k ω) (fun _ ↦ x₀)` with `ℱ k`-adapted bias `b k` and centered `ℱ (k + 1)`-adapted noise `ξ k`:

- `biasedSgd_nonconvex_expected_gradient_sq_le`: nonconvex expected average squared gradient norm with additive/relative bias floor `(ζ² + A · ‖b‖^2)` and variance floor.
- `biasedSgd_polyak_lojasiewicz_const_step_expected_objective_gap_le`: geometric PL contraction to a combined bias (`ζ²/μpl²`) and variance floor.
- `biasedSgd_strongly_coercive_const_step_mean_square_le`: mean-square contraction for strongly coercive drifts with additive bias bound `‖b n‖ ≤ ζ` a.e.
- `biasedSgd_convex_ergodic_expected_objective_gap_le`: smooth convex ergodic expected objective gap under bounded bias and bounded iterate diameter `R`.

### `8.06` — Iterate boundedness criteria ([`IterateBoundedness.lean`](../../OptimizationDynamics/Convergence/StochasticOptimization/IterateBoundedness.lean))

Applies the repository's Robbins–Siegmund almost-supermartingale convergence theorem to prove almost-sure trajectory convergence and boundedness (`BddAbove (Set.range fun n ↦ ‖x n ω‖)`):

- `sgd_almost_sure_bounded_of_lyapunov_supermartingale`: general non-negative Lyapunov process criterion under summable drift perturbations.
- `sgd_almost_sure_bounded_of_monotone_drift`: monotone drift criterion around `xStar` with square-summable stepsizes `∑ η n ^ 2 < ∞` and `A ‖x n - xStar‖² + B` conditional variance growth.
- `sgd_convex_almost_sure_bounded`: specialization to smooth convex objectives with a minimizer `xStar`.
- `sgd_nonconvex_almost_sure_bounded_of_coercive`: nonconvex coercive objective criterion (`a ‖x‖² - b ≤ f x`) via `f(x n) - fmin`.

### `8.07` — Polyak–Ruppert averaging ([`PolyakRuppert.lean`](../../OptimizationDynamics/Convergence/StochasticOptimization/PolyakRuppert.lean))

- `polyak_ruppert_convex_diminishing_uniform_le` and `polyak_ruppert_convex_inv_sqrt_rate`: uniform-weight `Finset.centerMass` objective gap bounds via Abel summation for diminishing stepsizes `η k ~ 1/√(k + 1)`, yielding anytime `O((log T + 1)/√T)` rates.
- `polyak_ruppert_strongly_convex_weighted_inv_linear_rate`: `O(1/T)` objective-gap rate for strongly convex SGD using linear weights `w k = k + γ - 1` (`Lacoste-Julien et al.`).
- `polyak_ruppert_linear_uniform_inv_linear_rate`: `O(1/T)` mean-square rate for uniform Polyak–Ruppert averaging of linear stochastic approximation `F v = A (v - xStar)` with `η k = (√(k + γ))⁻¹` (`Polyak–Juditsky`).

### `8.09` — Finite-time high-probability bounds ([`HighProbabilitySGD.lean`](../../OptimizationDynamics/Convergence/StochasticOptimization/HighProbabilitySGD.lean))

Constructs explicit martingale difference sequences via the repository's `MartingaleDifferenceFacts`, `freedman_tail_bound`, and `freedman_anytime_tail_bound` ([`MartingaleBernstein.lean`](../../OptimizationDynamics/Probability/MartingaleBernstein.lean), [`MartingaleFreedman.lean`](../../OptimizationDynamics/Probability/MartingaleFreedman.lean)):

- `sgd_convex_high_probability_bernstein`: fixed-horizon Bernstein/Freedman tail bound for uniform/stepsize-weighted convex ergodic averages.
- `sgd_convex_time_uniform_freedman`: anytime `∀ N` maximal tail bound for convex SGD.
- `sgd_nonconvex_high_probability_bernstein` and `sgd_nonconvex_time_uniform_freedman`: fixed-horizon and anytime high-probability gradient-norm bounds for nonconvex smooth SGD.

## Regression suite

[`OptimizationDynamicsTest/Optimization/StochasticOptimization.lean`](../../OptimizationDynamicsTest/Optimization/StochasticOptimization.lean) instantiates all five themes (`8.01`, `8.02`, `8.06`, `8.07`, `8.09`) on `f(x) = x² / 2` over a `Bool` Bernoulli coin-flip measure with genuinely nonzero centered `±1` noise (`coinNoise 0 true = 1`, `coinNoise 0 false = -1`) and verifies concrete numerical bounds for expected SGD, biased SGD, almost-sure boundedness, Polyak–Ruppert weighted and linear uniform averaging, convex Bernstein concentration, and nonconvex time-uniform Freedman concentration.

## Batch 2: Markovian, Asynchronous, Two-Timescale, CLT, Adaptive, and Momentum (`8.03`–`8.05`, `8.08`, `8.13`–`8.16`)

Batch 2 extends the Stochastic Optimization suite with 7 new Lean modules under `OptimizationDynamics/Convergence/StochasticOptimization/` containing 25 `@[main_result]` theorems:

### 1. Markovian Stochastic Approximation (`8.03`)
Module: [`MarkovianSA.lean`](../../OptimizationDynamics/Convergence/StochasticOptimization/MarkovianSA.lean) (`[srikant2019]`)
- `markovian_sa_poisson_const_step_mean_square_le`: finite-time constant-step geometric decay + noise/bias floor via the Markov kernel Poisson equation `b(v, s) - (Kb)(v, s) = g(v, s) - F(v)` on an arbitrary complete inner-product space `E` and Markov kernel `K` on `S`.
- `markovian_sa_poisson_diminishing_mean_square_le`: `O(1/n)` diminishing-step mean-square convergence via Poisson-equation decomposition.
- `markovian_sa_finite_doeblin_const_step_mean_square_le`: finite-chain specialization constructing the canonical bounded Lipschitz Poisson solution directly from Doeblin-mixing / finite-state contraction.

### 2. Asynchronous & Delayed Stochastic Approximation (`8.04`)
Module: [`AsynchronousSA.lean`](../../OptimizationDynamics/Convergence/StochasticOptimization/AsynchronousSA.lean) (`[tsitsiklis1994]`, `[bottou2018]`)
- `async_sa_weighted_max_norm_convergence`: almost-sure convergence of deterministic/stochastic asynchronous block updates under Tsitsiklis weighted max-norm pseudo-contraction on `Fin m → Eᵢ`.
- `async_sgd_delayed_smooth_nonconvex_le`: smooth nonconvex expected gradient-norm bound `O(1/(η₀ T) + (L η₀ + L² D² η₀²) σ²)` for delayed SGD with bounded staleness `n - τ(n) ≤ D` on an arbitrary Hilbert space `E`.
- `async_sa_random_activation_strongly_monotone_le`: expected mean-square rate for random-activation block asynchronous strongly monotone SA on `∀ i, Eᵢ` Hilbert blocks.

### 3. Two-Timescale Stochastic Approximation (`8.05`)
Module: [`TwoTimescaleSA.lean`](../../OptimizationDynamics/Convergence/StochasticOptimization/TwoTimescaleSA.lean) (`[kaledin2020]`, `[borkar1997]`)
- `two_timescale_const_step_mean_square_le` & `two_timescale_diminishing_mean_square_le`: finite-time constant-step geometric decay and `O(1/n)` diminishing-step rates in arbitrary real Hilbert spaces `E₁ × E₂`.
- `two_timescale_almost_sure_convergence`: coupled almost-sure convergence under diminishing step sizes `∑ α_n = ∞, ∑ β_n = ∞, ∑ (α_n² + β_n²) < ∞, α_n / β_n → 0` in arbitrary real Hilbert spaces `E₁ × E₂`.

### 4. Asymptotic Normality & Polyak–Ruppert CLT (`8.08`)
Module: [`AsymptoticNormality.lean`](../../OptimizationDynamics/Convergence/StochasticOptimization/AsymptoticNormality.lean) (`[robbins1951]`, `[polyak1992]`)
- `robbins_monro_asymptotic_normality`: `√n (x_n - x*) ⇒ N(0, (1/a)² v)` for scalar 1D diminishing-step Robbins–Monro SA.
- `polyak_ruppert_linear_asymptotic_normality` & `polyak_ruppert_nonlinear_asymptotic_normality`: `√n (x̄_n - x*) ⇒ N(0, (1/a)² v)` for averaged linear and nonlinear SA with step `η_k ~ c / (k + γ)^α`, `1/2 < α < 1`.
- `polyak_ruppert_hilbert_directional_clt`: arbitrary Hilbert space directional CLT `√n ⟪w, x̄_n - x*⟫ ⇒ N(0, v_w)` for averaged strongly monotone Hilbert SA (`⟪A(x - x*), w⟫` / self-adjoint `A` or arbitrary directional test vector `w : E`).

### 5. AdaGrad & RMSProp (`8.13`, `8.14`)
Module: [`AdaGradRMSProp.lean`](../../OptimizationDynamics/Convergence/StochasticOptimization/AdaGradRMSProp.lean) (`[duchi2011]`, `[ward2019]`, `[zaheer2018]`, `[reddi2018]`)
- `adagrad_diagonal_online_regret_le`: `O(√T)` online convex box-constrained regret bound for coordinate-wise diagonal AdaGrad (`Fin d → ℝ`).
- `adagrad_norm_smooth_nonconvex_expected_le`: `O(√log T / √T)` adaptive nonconvex stationarity rate for scalar-norm AdaGrad-Norm in an arbitrary Hilbert space `E`.
- `rmsprop_smooth_nonconvex_stationarity_le`: nonconvex stationarity bound for coordinate-wise RMSProp (`Fin d → ℝ`).
- `rmsprop_fixed_beta_nonconvergence_counterexample`: Reddi–Kale–Kumar counterexample showing fixed `β₂` RMSProp fails to attain sublinear regret on a 1D online convex sequence.

### 6. Adam & AMSGrad (`8.15`)
Module: [`Adam.lean`](../../OptimizationDynamics/Convergence/StochasticOptimization/Adam.lean) (`[reddi2018]`, `[defossez2022]`)
- `adam_online_convex_nonconvergence_counterexample` & `adam_stochastic_nonconvergence_counterexample`: 1D online and i.i.d. stochastic convex counterexamples (`Fin T → Fin M`) proving linear regret / persistent drift for fixed-hyperparameter Adam (`β₁² < β₂`).
- `amsgrad_convex_regret_le`: `O(√T)` online convex box-constrained regret bound for coordinate-wise AMSGrad (`Fin d → ℝ`).
- `adam_smooth_nonconvex_stationarity_le`: smooth nonconvex stationarity bound for coordinate-wise Adam under bounded stochastic gradients (`Fin d → ℝ`).

### 7. Stochastic Momentum & Acceleration (`8.16`)
Module: [`StochasticMomentum.lean`](../../OptimizationDynamics/Convergence/StochasticOptimization/StochasticMomentum.lean) (`[yan2018]`, `[polyak1964]`, `[lan2012]`)
- `stochastic_heavy_ball_nonconvex_expected_gradient_sq_le`: `O((1 - β)/(η T) + η σ² / (1 - β)²)` smooth nonconvex stationarity rate in arbitrary Hilbert spaces `E`.
- `stochastic_heavy_ball_convex_ergodic_expected_objective_gap_le`: `O((1 - β)/(η T) + β / ((1 - β) T) + η σ² / (1 - β))` convex ergodic objective gap rate in arbitrary Hilbert spaces `E`.
- `stochastic_heavy_ball_strongly_convex_const_step_mean_square_le`: geometric mean-square contraction `(1 - ρ)^T` to a `O(η σ² / ((1 - β) μ_s))` variance floor on `μ_s`-strongly monotone `L`-Lipschitz operators in arbitrary Hilbert spaces `E`.
- `stochastic_nesterov_convex_expected_objective_gap_le`: Lan's stochastic AC-SA last-iterate objective gap `‖x₀ - x*‖² / (η T (T + 1)) + ((2T + 1)/3) η σ²` (`O(L / T² + σ / √T)` upon optimal tuning) in arbitrary Hilbert spaces `E`.

## Generality & Mathematical Boundaries

In accordance with the repository's maximal-generality principle, every Batch 2 theorem is stated over arbitrary real Hilbert / complete inner-product spaces `[NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]` and arbitrary probability spaces `(Ω, mΩ, μ)` with filtrations `ℱ` wherever mathematically valid (`8.03`, `8.04`, `8.05`, `polyak_ruppert_hilbert_directional_clt` in `8.08`, `adagrad_norm_smooth_nonconvex_expected_le` in `8.13`, and all four theorems in `8.16`).
Finite coordinates appear strictly where the algorithm or theorem itself is inherently coordinate-wise or scalar:
- **Coordinate-wise diagonal preconditioning (`Fin d → ℝ`)**: `adagrad_diagonal_online_regret_le`, `rmsprop_smooth_nonconvex_stationarity_le`, `amsgrad_convex_regret_le`, and `adam_smooth_nonconvex_stationarity_le` maintain per-coordinate second-moment accumulators `v_{t,i}`, whereas scalar-norm `AdaGrad-Norm` (`adagrad_norm_smooth_nonconvex_expected_le`) is proved in arbitrary `E`.
- **Block asynchronous structure (`Fin m → Eᵢ`)**: `async_sa_weighted_max_norm_convergence` and `async_sa_random_activation_strongly_monotone_le` model multi-agent/block updates over `m` Hilbert/normed components, while delayed single-thread `async_sgd_delayed_smooth_nonconvex_le` holds over arbitrary `E`.
- **1D scalar / counterexample theorems**: `robbins_monro_asymptotic_normality`, `polyak_ruppert_linear_asymptotic_normality`, and `polyak_ruppert_nonlinear_asymptotic_normality` formalize scalar 1D `TendstoInDistribution` to `gaussianReal` (paired with `polyak_ruppert_hilbert_directional_clt` for arbitrary `E` projections), and the Reddi–Kale–Kumar RMSProp/Adam nonconvergence counterexamples (`rmsprop_fixed_beta_nonconvergence_counterexample`, `adam_online_convex_nonconvergence_counterexample`, `adam_stochastic_nonconvergence_counterexample`) construct explicit 1D worst-case sequences.

## Batch 2 Regression Suite

[`OptimizationDynamicsTest/Optimization/StochasticOptimizationAdv.lean`](../../OptimizationDynamicsTest/Optimization/StochasticOptimizationAdv.lean) exercises all eight Batch 2 roadmap entries (`8.03`–`8.05`, `8.08`, `8.13`–`8.16`) on concrete Markovian `Bool`-chain, delayed SGD, coupled linear two-timescale, Robbins–Monro CLT, AdaGrad/RMSProp (`1 - cos` smooth nonconvex + counterexample), Adam/AMSGrad (`1 - cos` smooth nonconvex + stochastic counterexample), and quadratic Heavy-Ball / Nesterov AC-SA examples.
