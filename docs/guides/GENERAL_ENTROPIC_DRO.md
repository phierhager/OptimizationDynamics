# General-Space Entropic Optimal Transport, Sinkhorn Scaling, Schrödinger Bridges, and Wasserstein DRO

This document summarizes the **Checked** measure-theoretic upgrades for Section 23 (`23.06`, `23.07`, `23.22`, and `23.23`) under `OptimizationDynamics.Transport.*`, upgrading earlier finite-domain baselines to arbitrary measurable probability spaces and Polish metric Borel probability spaces.

## Overview of Modules and Roadmap Items

| Roadmap ID | Topic | Module | Baseline Replaced / Extended | Mathematical Generality |
| :--- | :--- | :--- | :--- | :--- |
| `23.07` | Sinkhorn scaling & Hilbert contraction | [`OptimizationDynamics.Transport.GeneralSinkhorn`](../../OptimizationDynamics/Transport/GeneralSinkhorn.lean) | Finite matrix scaling (`23.07` `Partial`) | Arbitrary measurable probability spaces `(α, μ)`, `(β, ν)` with uniformly bounded positive kernel `0 < kMin ≤ K ≤ kMax` |
| `23.06` | Entropic optimal transport | [`OptimizationDynamics.Transport.GeneralEntropicOT`](../../OptimizationDynamics/Transport/GeneralEntropicOT.lean) | Finite simplex EOT (`23.06` `Partial`) | General measurable spaces for fixed-`ε` duality/existence; Polish metric Borel spaces for `ε → 0⁺` convergence |
| `23.22` | Static, dynamic & Markov Schrödinger bridges | [`OptimizationDynamics.Transport.GeneralSchrodingerBridge`](../../OptimizationDynamics/Transport/GeneralSchrodingerBridge.lean) | Finite discrete Markov bridge (`23.22` `Partial`) | General measurable spaces (static); Standard Borel spaces with regular conditional disintegration & Doob `h`-transform (dynamic / Markov) |
| `23.23` | Wasserstein distributionally robust optimization | [`OptimizationDynamics.Transport.GeneralWassersteinDRO`](../../OptimizationDynamics/Transport/GeneralWassersteinDRO.lean) | Finite discrete Wasserstein DRO (`23.23` `Partial`) | Arbitrary metric Borel spaces (weak duality); separable/Polish metric Borel spaces without compactness or moment bounds (strong duality); compact attainment & `W₁` specialization |

## Detailed Summary of Exported Results

### 1. General-Space Sinkhorn Scaling (`23.07`)
Module: [`OptimizationDynamics/Transport/GeneralSinkhorn.lean`](../../OptimizationDynamics/Transport/GeneralSinkhorn.lean)

For arbitrary measurable spaces `α, β`, probability measures `μ, ν`, and measurable kernels `K : α × β → ℝ` satisfying `0 < kMin ≤ K(x, y) ≤ kMax`:
- `rowScale_relSpread` (`birkhoff1957` Theorem 1): Sinkhorn row scaling contracts the Hilbert projective oscillation seminorm uniformly by factor `1 - kMin / kMax < 1`.
- `sinkhornLimitCol_log_dist_le`, `sinkhornLimit_fixedPoint`, `sinkhorn_fixedPoint_unique` (`sinkhorn1964` Theorem 1): Geometric Cauchy convergence in log-oscillation seminorm (`L^∞`), existence of bounded positive fixed-point potentials `(u*, v*)`, and uniqueness up to multiplicative constant scaling.
- `sinkhornPlan_snd_tv_kl_le`, `sinkhornPlan_tv_kl_le` (`peyre2019` Proposition 4.3): Alternating Sinkhorn plans satisfy geometric total-variation and KL marginal bounds controlled explicitly by the Hilbert oscillation seminorm.
- `gibbs_schrodinger_potentials_exist` (`peyre2019` Proposition 4.2): For any bounded measurable cost `|c| ≤ M` and regularization `ε > 0`, bounded positive Schrödinger potentials exist for the Gibbs kernel `exp(-c(x, y) / ε)`.

### 2. General Measure-Space & Polish-Space Entropic OT (`23.06`)
Module: [`OptimizationDynamics/Transport/GeneralEntropicOT.lean`](../../OptimizationDynamics/Transport/GeneralEntropicOT.lean)

- `entropic_ot_pythagorean_identity` (`peyre2019` Proposition 4.2): On general probability spaces `(α, μ)`, `(β, ν)`, the KL divergence decomposes additively as `klDiv(π ‖ exp(-c/ε) μ⊗ν) = klDiv(π ‖ π*_ε) + klDiv(π*_ε ‖ ...)`, certifying `π*_ε` via nonnegativity of KL.
- `entropic_ot_exists_unique` (`cuturi2013` Lemma 2): Existence and `(μ ⊗ ν)`-a.e. uniqueness of the entropic optimal coupling for bounded measurable costs `|c| ≤ M` and `ε > 0`.
- `entropic_ot_weak_and_strong_duality` (`peyre2019` Proposition 4.4): Exact Fenchel–Rockafellar primal–dual identity with bounded measurable Kantorovich–Schrödinger potentials.
- `entropic_ot_zero_regularization_limit` (`peyre2019` Proposition 4.1): On Polish metric Borel probability spaces `(X, μ)`, `(Y, ν)` with bounded continuous cost `c`, the entropic transport cost `∫ c dπ*_ε` converges to the Kantorovich optimal transport cost as `ε → 0⁺`.
- `entropic_ot_cluster_point_optimal` (`carlier2017` Theorem 2.7): Every weak (narrow) cluster point of `(π*_ε)` as `ε → 0⁺` is an optimal Kantorovich coupling (`IsCoupling π μ ν` and `∫ c dπ = inf`).

### 3. General-Space Static, Dynamic, and Markov Schrödinger Bridges (`23.22`)
Module: [`OptimizationDynamics/Transport/GeneralSchrodingerBridge.lean`](../../OptimizationDynamics/Transport/GeneralSchrodingerBridge.lean)

- **Static Bridge**: `schrodinger_static_pythagorean`, `schrodinger_static_exists_unique`, and `schrodinger_static_markov_kernel` (`leonard2014` Theorem 2.12, `nutz2021` Theorem 2.1, `follmer1988` Section 2) establish the KL Pythagorean identity, existence/uniqueness, and explicit tilted Markov transition kernel factorization `κ_B` from a uniformly positive bounded reference density `r₀`.
- **Dynamic Bridge (Standard Borel)**: `schrodinger_dynamic_pythagorean`, `schrodinger_dynamic_exists_unique`, and `schrodinger_dynamic_condKernel_invariant` (`leonard2014` Theorem 2.4 / Proposition 2.3, `follmer1988` Section 3) construct the dynamic path-space Schrödinger bridge on `X × Ω × Y` via Mathlib regular conditional probability kernels (`Measure.condKernel`), proving that conditioning on endpoints `(x, y)` leaves the reference path bridge invariant (`(P*.condKernel) =ᵐ R.condKernel`).
- **Multi-Step Markov Doob `h`-Transform**: `schrodinger_markov_doob_htransform` (`follmer1988` Section 4) derives backward harmonic functions `doobHarmonicStep1`, `doobHarmonicStep0` and twisted Markov transition kernels `doobTwistedKernel1`, `doobTwistedKernel2` for a two-step reference Markov chain `(μ, K₁, K₂)` with uniformly positive bounded densities, proving exact marginal matching (`ν`) and time-inhomogeneous Markov factorization.

### 4. General Metric & Polish-Space Wasserstein DRO (`23.23`)
Module: [`OptimizationDynamics/Transport/GeneralWassersteinDRO.lean`](../../OptimizationDynamics/Transport/GeneralWassersteinDRO.lean)

- `wasserstein_dro_weak_duality` (`blanchetmurthy2019` Proposition 1): Holds in full metric Borel generality (`[MetricSpace X] [MeasurableSpace X] [BorelSpace X]`, without `SecondCountableTopology` or finite moments) for all `p > 0`, `ε ≥ 0`, and bounded measurable loss `|ℓ| ≤ M`.
- `wasserstein_dro_strong_duality` (`gaokleywegt2023` Theorem 1): Holds on arbitrary separable/Polish metric Borel probability spaces for `p > 0`, `ε ≥ 0`, and bounded continuous loss `|ℓ| ≤ M`, without compactness or finite `p`-th moment hypotheses (established by clamping dual multipliers onto positive compact intervals `[δ₀, L_max]` over finite dense-net approximations and constructing explicit two-selector convex mixtures).
- `wasserstein_dro_compact_attained` (`blanchetmurthy2019` Theorem 1): Under `CompactSpace X`, proves weak compactness of `wassersteinBall p ε P` and existence of an attaining worst-case law `QStar ∈ wassersteinBall p ε P`.
- `wasserstein_one_dro_lipschitz_bound` (`gaokleywegt2023` Corollary 2): Exact `W₁` Kantorovich–Lipschitz dual evaluation `droDualObj 1 ℓ P ε L = ∫ ℓ dP + L * ε` and primal upper bound `≤ ∫ ℓ dP + L * ε`.

## Exact Mathematical Boundaries

1. **Sinkhorn Uniform Positivity (`23.07` / `23.06` / `23.22`)**: Uniform geometric Birkhoff/Hilbert contraction (`1 - kMin / kMax`) uses bounded positive kernels `0 < kMin ≤ K ≤ kMax` (for Gibbs kernels `exp(-c/ε)`, bounded measurable costs `|c| ≤ M`). Unbounded costs or kernels vanishing on sets of positive measure require integrability / Lyapunov weight assumptions not modeled here.
2. **DRO Moment-Free Strong Duality vs. Compact Attainment (`23.23`)**: Strong duality (`droPrimalSup = droDualInf`) and `δ`-optimal adversarial measures `Q_δ` hold without compactness or finite `p`-th moments on non-compact Polish spaces, whereas exact attainment (`∃ QStar ∈ ball, ∫ ℓ dQStar = droDualInf`) requires weak compactness (`CompactSpace X`), since on non-compact spaces maximizing mass can escape to infinity.
3. **Validation Tests**: Concrete measure-space and metric-space instantiations are verified in [`OptimizationDynamicsTest/Transport/GeneralEntropicSinkhorn.lean`](../../OptimizationDynamicsTest/Transport/GeneralEntropicSinkhorn.lean) and [`OptimizationDynamicsTest/OptimalControl/GeneralSchrodingerDRO.lean`](../../OptimizationDynamicsTest/OptimalControl/GeneralSchrodingerDRO.lean).
