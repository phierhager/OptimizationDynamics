# Nonasymptotic Sampling, Propagation of Chaos, and General Polish Mean-Field Games

This guide documents the Lean 4 formalization of roadmap items **`23.20`**, **`23.21`**, **`20.04`**,
**`20.18`**, and **`20.19`** at full `Checked` generality (beyond 1D Gaussian or finite-state models).

## Modules and Coverage

### 1. Nonasymptotic Langevin Sampling & MALA Invariance (`23.20`)
- **`OptimizationDynamics/Transport/HilbertSampling.lean`**
  - `IsStronglyConvexSmooth U gradU m L` on an arbitrary separable complete Hilbert space `H`.
  - `hilbert_contractive_sampler_convergence` (`@[main_result, cite durmusmoulines2019]`): any Markov kernel `K` on `H` admitting a `W₂`-contractive coupling (`r < 1`) with quadratic growth has a unique `π_* ∈ P₂(H)` and converges geometrically at rate `r^n`.
  - `hilbert_ula_contractive_convergence` (`@[main_result, cite dalalyan2017]`): unadjusted Langevin recursion with `0 < h ≤ 1/L` and square-integrable Hilbert noise converges at rate `(1 - m h)^n`.
- **`OptimizationDynamics/Transport/EuclideanGibbs.lean`**: `C¹` `m`-strongly convex `L`-smooth Gibbs target measure `gibbsMeasure U hU` on `EuclideanSpace ℝ (Fin d)` with quadratic moment & KL-to-`W₂` stability (`gibbsMeasure_dist_sq_le`).
- **`OptimizationDynamics/Transport/GaussianSmoothing.lean`**: Gaussian convolution `smoothU U ε` preserving `m`-strong convexity and `L`-smoothness while giving explicit Hessian Lipschitz regularity `L / √ε`.
- **`OptimizationDynamics/Transport/MalaInvariance.lean`**: Metropolis-adjusted Langevin kernel `malaKernel U gradU η` satisfying detailed balance (`mala_detailed_balance`) and exact Gibbs invariance (`malaKernel_invariant_gibbsMeasure`).
- **`OptimizationDynamics/Transport/NonasymptoticLangevin.lean`**
  - `gibbsMeasure_ula_bias_le` (`@[main_result, cite durmusmoulines2019]`): `W₂(π_h, π) ≤ 4 (L/m) √(d h)` proved for arbitrary `C¹` potentials without Hessian Lipschitz regularity via dyadic step-halving and Gaussian smoothing.
  - `nonasymptotic_ula_gibbs_wassersteinTwo_le` (`@[main_result, cite durmusmoulines2019]`): `W₂(μ_k, π) ≤ (1 - m h)^k W₂(μ₀, π) + 8 (L/m) √(d h)`.

### 2. Empirical `W₂` Convergence & McKean–Vlasov Propagation of Chaos (`23.21`, `20.04`)
- **`OptimizationDynamics/Transport/EmpiricalWasserstein.lean`**
  - `empirical_wassersteinTwo_sq_convergence` (`@[main_result, cite sznitman1991]`): Glivenko–Cantelli `E[W₂(μ̂_n, μ)²] → 0` on arbitrary second-countable Borel metric spaces via Borel ball quantization.
- **`OptimizationDynamics/Transport/PropagationOfChaos.lean`**
  - `discrete_mckeanVlasov_propagation_of_chaos` (`@[main_result, cite sznitman1991]`): synchronous coupling convergence of discrete-time `N`-particle systems to i.i.d. McKean–Vlasov trajectories on separable Hilbert spaces.
  - `discrete_mckeanVlasov_uniform_chaos` (`@[main_result, cite sznitman1991]`): time-uniform `L²` chaos bound under `Lx + Lμ < 1`.
- **`OptimizationDynamics/Transport/ContinuousPropagationOfChaos.lean`**
  - `continuous_mckeanVlasov_pathSpace_chaos` (`@[main_result, cite sznitman1991]`): continuous-time path-space (`sup_{t ∈ [0, T]}`) propagation of chaos via synchronous coupling and Grönwall's inequality.

### 3. General Polish Empirical Cost Convergence & Approximate Nash Equilibria (`20.18`, `20.19`)
- **`OptimizationDynamics/Game/MeanField/GeneralEmpiricalConvergence.lean`**
  - `general_polish_empirical_law_and_cost_convergence` (`@[main_result, cite carmonadelarue2018]`): `W₂`, `W₁`, and Lipschitz empirical mean-field cost convergence on general Polish metric spaces.
- **`OptimizationDynamics/Game/MeanField/GeneralApproxNash.lean`**
  - `mfe_exists_of_contraction` (`@[main_result, cite carmonadelarue2018]`): Banach fixed-point existence, uniqueness, and Picard convergence for multi-stage Polish mean-field equilibria.
  - `DynamicHilbertMFG.hilbert_mfg_approx_nash` (`@[main_result, cite carmonadelarue2018]`): finite-horizon dynamic `N`-player Hilbert MFG approximate Nash property (`ε_N → 0`).

### 4. Tests & Axiom Audit
- **`OptimizationDynamicsTest/Probability/NonasymptoticSamplingChaos.lean`**: concrete quadratic/law-dependent instantiations and `#print axioms` checks (`[propext, Classical.choice, Quot.sound]`).
