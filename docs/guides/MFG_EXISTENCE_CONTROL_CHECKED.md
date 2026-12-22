# Continuous-State MFG Existence, Potential Games and Control (`20.05`–`20.08`, `20.13`, `20.14`)

This guide documents the Lean 4 / Mathlib formalization upgrading the Section 20
representative-agent, consistency, Nash, existence, potential-game and mean-field-control entries
from finite state/action spaces to arbitrary compact Polish state-action spaces with
population-dependent costs and transition kernels.

## Modules and Coverage

1. **`OptimizationDynamics/Foundations/Analysis/Convex/FanGlicksberg.lean` (fixed-point engine)**
   - `kakutani_fan_glicksberg` (`[fan1952]`): every closed-graph correspondence with nonempty
     convex values on a nonempty compact convex subset `K` of an arbitrary real locally convex
     Hausdorff topological vector space has a fixed point. The proof reduces to the
     finite-dimensional `kakutani_fixedPoint` on standard simplices, using closed absolutely convex
     neighbourhoods of `0` and a finite-intersection argument.
   - `exists_fixed_point_probabilityMeasure` (`[glicksberg1952]`): for any nonempty compact
     Hausdorff Borel space `Z` with `HasOuterApproxClosed Z` (e.g. every compact metrizable space),
     closed-graph correspondences on `ProbabilityMeasure Z` with nonempty values closed under
     finite mixtures (`probCombo`) have a fixed point; the weak topology is embedded into
     `WeakDual ℝ C(Z, ℝ)` by `probToWeakDual`.

2. **`OptimizationDynamics/Game/MeanField/ContinuousStateMFG.lean` (`20.05`)**
   - `ContinuousStateMFG X A`: nonempty compact Polish `X`, `A`; initial law `μ₀`; discount
     `γ ∈ [0, 1)`; jointly continuous cost `c : X × A × P(X) → ℝ`; jointly weakly continuous
     transition kernel `P : X × A × P(X) → P(X)`.
   - Bellman operator on `C(X, ℝ)` with contraction constant `γ` (`bellmanOp_contracting`), the
     representative value `V_μ` and its Bellman equation.
   - `continuous_representativeValue`: `μ ↦ V_μ` is continuous from the weak topology to the
     uniform topology.
   - `exists_measurable_optimal_policy`: a Borel-measurable stationary policy attaining the Bellman
     minimum at every state (measurable selection of minimizers over a compact action space).
   - `bellman_verification_history`: for every measurable history-dependent policy
     `σ : HistoryPolicy X A` (with Ionescu-Tulcea path laws `historyPathLaw`), the discounted
     return is at least `(1 - γ) ∫ V_μ dμ₀`. The stationary Bellman policy attains this bound
     (`historyReturn_stationary_optimal_eq`).

3. **`OptimizationDynamics/Game/MeanField/ContinuousStateMFGEquilibrium.lean`
   (`20.06`, `20.07`, `20.08`)**
   - Discounted occupancy measures `ν ∈ P(X × A)` (`IsDiscountedOccupancy`), the occupancy of a
     measurable policy (`policyOccupancy`), and the lower bound
     `occupancy_cost_ge_representativeValue`.
   - `occupancy_closedGraph` (`20.06`): the consistency relation `(μ, ν)` is weakly closed;
     occupancy sets are compact and mixture-convex.
   - `continuous_mfg_equilibrium_iff_bellman` (`20.07`): `(μ, ν)` is an equilibrium iff
     `marginalX ν = μ`, `ν` is a `μ`-occupancy, and its cost attains `(1 - γ) ∫ V_μ dμ₀`.
     `IsContinuousMFGEquilibrium.historyReturn_le` upgrades this to optimality against every
     measurable history-dependent deviation.
   - `exists_continuous_mfg_equilibrium` (`20.08`, `[huang2006]`): existence of an equilibrium
     together with a measurable stationary Bellman-optimal policy, obtained from
     `exists_fixed_point_probabilityMeasure`.

4. **`OptimizationDynamics/Game/MeanField/ContinuousPotentialControl.lean` (`20.13`, `20.14`)**
   - `IsContinuousPotentialMFG G c₀ Φ F` (`20.13`): population-independent transitions, cost
     `c₀(x, a) + F(μ)(x)`, and `F` a mixture derivative of `Φ`. Then
     `equilibrium_of_isMinOn` (`[lasry2007]`): occupancy-potential minimizers are equilibria (no
     convexity needed); `equilibrium_iff_isMinOn`: the converse under Lasry–Lions monotonicity;
     `exists_equilibrium`: existence by weak compactness when `Φ` is continuous.
   - `exists_social_optimal_control` (`20.14`, `[carmona2018]`): the social cost
     `ν ↦ ∫ c(·, ·, marginalX ν) dν` attains its minimum on population-consistent occupancies, for
     general population-dependent transitions.
   - `IsSeparableSocialMFG G c₀ f e`: separable interaction `f(μ)(x)` with externality `e` (the
     mixture derivative of `μ ↦ ∫ f(μ) dμ` is `f + e`). Then
     `marginal_equilibrium_of_socialCost_isMinOn`: social optima are equilibria of the
     externality-corrected game `marginalCostMFG`, and
     `socialCost_isMinOn_iff_marginal_equilibrium`: equivalence under monotonicity.
   - `hilbert_mckean_vlasov_hasFDerivAt` and `hilbert_mckean_vlasov_pontryagin`
     (`[carmona2018]`): for a Fréchet-differentiable state map `α ↦ X(α) ∈ L²(Ω, P; H)` (any real
     inner-product space `H`, any real normed control space `U`), a law cost `Ψ` with a Hilbert
     Lions derivative `g` and a differentiable running cost `J`, the chain rule for
     `α ↦ Ψ(law X(α)) + J(α)` with gradient realized by `g(X(α₀))` in `L²`, and the Pontryagin
     variational inequality `0 ≤ ⟪g(X(α₀)), D(α - α₀)⟫ + J'(α - α₀)` at minimizers over any convex
     admissible set.

The regression test `OptimizationDynamicsTest/OptimalControl/ContinuousMFGAndControl.lean` instantiates every
layer on `X = A = [0, 1]` (quadratic tracking cost with interaction `x · mean(μ)`), verifies the
monotone potential and doubled-externality social structure, applies the Hilbert results on
`L²(Ω, P; ℝ²)` with a variance cost, and prints the axioms of all 16 headline results
(`propext`, `Classical.choice`, `Quot.sound`).

## Generality and Mathematical Boundaries

- **State and action spaces**: arbitrary nonempty compact Polish spaces. Compactness gives the
  Prokhorov compactness of `P(X)`, `P(X × A)` and the measurable minimizer selection; non-compact
  spaces would require tightness/Lyapunov hypotheses and are not covered.
- **Policies**: optimality is proved against all measurable history-dependent policies; the
  equilibria constructed use stationary deterministic Borel policies. Disintegration of a general
  occupancy into a randomized stationary policy is not formalized (equilibria are formulated
  through occupancy measures instead).
- **Population-dependent dynamics**: the existence (`20.08`), consistency (`20.06`), Nash
  (`20.07`) and social-optimum existence (`20.14`) results allow transitions depending
  continuously on the population. The potential-game characterization (`20.13`) and the
  externality-corrected social equivalence assume population-independent transitions, as in the
  classical variational theory.
- **Discrete time, discounted horizon**: continuous-time diffusive MFG systems (HJB–Fokker–Planck)
  are covered elsewhere (`VariationalMFG.lean`); this layer gives the measurable Markov-decision
  formulation.
- **Hilbert McKean–Vlasov control**: the Pontryagin statement is a first-order necessary
  condition; sufficiency and existence of optimal controls in `L²` are not asserted.
- **Existing files preserved**: all previously landed `Game/MeanField/` modules are untouched.
