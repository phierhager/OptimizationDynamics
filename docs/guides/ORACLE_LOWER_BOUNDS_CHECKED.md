# Oracle Lower Bounds (`9.13`, `9.14`, `9.15`)

This note documents the formalization of Section 9 roadmap items **`9.13`**, **`9.14`**, and **`9.15`** (`Unassessed` -> `Checked`), covering unrestricted deterministic first-order lower bounds, randomized nonconvex zero-chain lower bounds, and stochastic first-order oracle lower bounds.

## Modules and Main Results

### `9.13` — Unrestricted deterministic first-order lower bounds (`[nesterov2018]`)

- [`UnrestrictedFirstOrder.lean`](../../OptimizationDynamics/LowerBound/UnrestrictedFirstOrder.lean)
  - `DeterministicFirstOrderAlg H T`: arbitrary deterministic `T`-query first-order algorithm with no linear-span, continuity, or measurability assumption.
  - `exists_resisting_orthonormal_transcript`: adaptive orthonormal resisting-basis construction on any real inner product space `H` with `2 * T + 2 ≤ Module.finrank ℝ H ∨ ¬ FiniteDimensional ℝ H`.
  - `unrestricted_smooth_convex_lower_bound`: exact `L R² / (8 (T + 1)²)` suboptimality lower bound for convex `L`-smooth objectives with minimizer `‖p‖ = R` against arbitrary deterministic `T`-query algorithms.
- [`UnrestrictedStronglyConvex.lean`](../../OptimizationDynamics/LowerBound/UnrestrictedStronglyConvex.lean)
  - `unrestricted_strongly_convex_lower_bound`: exact `(μ R² / 2) (1 - q²) q^(2 T)` lower bound (`q = (√(L/μ) - 1) / (√(L/μ) + 1)`) for `μ`-strongly convex, `L`-smooth objectives with minimizer `‖p‖ = R` against arbitrary deterministic `T`-query algorithms.

### `9.14` — Randomized oracle lower bounds (`[carmon2020]`)

- [`RandomizedOracle.lean`](../../OptimizationDynamics/LowerBound/RandomizedOracle.lean)
  - `yao_minimax_principle`: measure-theoretic Yao minimax principle on arbitrary measurable spaces `(Ω, P)` and `(ℐ, ν)` via Tonelli's theorem.
  - `yao_minimax_exists_hard_instance`: finite hard-instance corollary extracting a single instance attaining the average deterministic lower bound.
  - `randomized_nonconvex_zero_chain_lower_bound`: Carmon–Duchi–Hinder–Sidford randomized `Ω(Δ L ε⁻²)` first-order lower bound on `EuclideanSpace ℝ (Fin d)` against arbitrary randomized `T`-query norm-bounded algorithms (no linear-span assumption), using uniform random coordinate embeddings `Fin T ↪ Fin d`, prefix-truncation invariance, and an exact Markov/counting union bound.

### `9.15` — Stochastic oracle complexity (`[nemirovski1983]`, `[agarwal2012]`)

- [`StochasticOracle.lean`](../../OptimizationDynamics/LowerBound/StochasticOracle.lean)
  - `pinsker_tv_le_sqrt_two_kl`: sharp Pinsker inequality in the repository's `L¹` total variation normalization (`tvDist μ ν = ∫⁻ |p - q|`), giving `(tvDist μ ν).toReal ≤ √(2 * (klDiv μ ν).toReal)`.
  - `le_cam_two_point_lower_bound`: two-point Le Cam minimax lower bound in both `tvDist` and `klDiv` forms on arbitrary measurable spaces.
  - `klDiv_gaussianReal_same_var`: exact KL divergence `(μ₀ - μ₁)² / (2 v)` between equal-variance real Gaussians.
  - `klDiv_adaptive_oracle_le`: adaptive sequential `T`-round transcript KL chain rule `klDiv(P₀, P₁) ≤ T * η` for arbitrary measurable adaptive query rules and Markov oracle kernels on `[StandardBorelSpace Y]`.
  - `stochastic_convex_lipschitz_lower_bound`: minimax `(R / 4) * min L₀ (σ / (2 √T))` lower bound for `L₀`-Lipschitz convex objectives on `[-R, R]` under Gaussian gradient noise `N(g(x), σ²)`.
  - `stochastic_strongly_convex_lower_bound`: minimax `σ² / (16 μ T)` lower bound for `μ`-strongly convex objectives under Gaussian gradient noise `N(g(x), σ²)`.

## Verification Summary

- Test suite: [`OracleLowerBoundsCheckedTest.lean`](../../OptimizationDynamicsTest/Complexity/OracleLowerBoundsCheckedTest.lean) instantiates concrete non-vacuous witnesses for each theorem family and checks `#print axioms` on every `@[main_result]` declaration.
