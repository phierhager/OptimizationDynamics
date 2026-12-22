# Viability, Forward Invariance, and Nonmonotone Projected Dynamical Systems (`3.09`, `3.10`, `3.11`)

This note summarizes the Lean 4 formalizations upgrading roadmap items `3.09`, `3.10`, and `3.11` from `Partial` to `Checked` at maximal generality.

## `3.09` — Projected Dynamical Systems (Nonmonotone, Hypomonotone, Pseudomonotone)

New modules under `OptimizationDynamics/Dynamics/ProjectedFlow/`:

- **`Nonmonotone.lean`** (`OptimizationDynamics.Dynamics.ProjectedFlow.Nonmonotone`):
  - `IsForcedProjectedSolutionOn`, `metricProjection_of_forced_minty_integral_ineq`, `forced_projected_l1_stability`.
  - `exists_forced_projected_solution_lipschitz` (`[brezis1973]`): constructs forced monotone-shifted projected solutions `u' + N_C(u) + G(u) ∋ g` on `[0, T]` in **arbitrary real Hilbert spaces** (no separability, compactness, properness, or boundedness assumption on `G`), with exact Brezis knot-shift Lipschitz bound `‖G p - g 0‖ + Lg * T` and `L¹` stability.
- **`Hypomonotone.lean`** (`OptimizationDynamics.Dynamics.ProjectedFlow.Hypomonotone`):
  - `IsHypomonotoneOn`, `isProjectedSolution_const_of_vi`.
  - `projected_hypomonotone_stability` (`[brezis1973]`): exponential Grönwall stability `dist (γ₁ t) (γ₂ t) ≤ dist (γ₁ 0) (γ₂ 0) * exp (ρ * t)` and uniqueness using hypomonotonicity **only on `C`**.
  - `exists_hilbert_hypomonotone_projected_solution` (`[brezis1973]`): global existence, uniqueness, feasibility, native local absolute continuity, exact metric-projection derivative a.e., exponential stability, and VI equilibrium stationarity for **arbitrary continuous `ρ`-hypomonotone fields on arbitrary real Hilbert spaces**, via Banach fixed point on a Lipschitz ball with uniform step `τ = 1 / (2 * (ρ + 1))` and concatenation.
  - `exists_hilbert_lipschitz_projected_solution` and `exists_hilbert_lipschitzOn_projected_solution` (`[brezis1973]`): global corollaries for `L`-Lipschitz fields and fields `L`-Lipschitz on `C` (extended via `F ∘ metricProjection C`) with the sharper stability rate `ρ` on `C`.
- **`Continuous.lean`** (`OptimizationDynamics.Dynamics.ProjectedFlow.Continuous`):
  - `IsFieldPseudomonotoneOn`.
  - `exists_continuous_projected_dynamical_solution_on` and `exists_continuous_projected_dynamical_solution` (`[dupuis1993]`): finite-horizon and global existence, feasibility, native local AC, and metric-projection derivative a.e. for **continuous nonmonotone / pseudomonotone linear-growth fields** on nonempty closed convex sets in finite-dimensional real inner product spaces (`[ProperSpace H]`), via piecewise-constant `G = 0` projected Euler steps, discrete Grönwall, Arzelà–Ascoli, and Minty integral-inequality limits.
  - `pseudomonotone_projected_dist_antitone` (`[dupuis1993]`): Fejér / Lyapunov distance descent `t ↦ dist (γ t) xstar` toward any VI equilibrium `xstar ∈ C` along any projected solution of a pseudomonotone field on an arbitrary real Hilbert space.

## `3.10` — Nagumo Viability Theorem (Banach ODEs & Marchaud Differential Inclusions)

New modules under `OptimizationDynamics/Foundations/Analysis/ODE/`:

- **`BanachNagumo.lean`** (`OptimizationDynamics.Foundations.Analysis.ODE.BanachNagumo`):
  - `ViableApprox` and `exists_viable_approx`: unified Zorn-lemma `ε`-approximate viable-curve engine in **arbitrary real Banach spaces**.
  - `exists_local_viable_ode_of_lipschitz` (`[martin1973]`): Martin's Nagumo viability theorem for locally Lipschitz ODEs on arbitrary closed sets in arbitrary real Banach spaces.
  - `globalLipschitzFlow_nagumo_iff_banach` (`[martin1973]`): upgrades `ODE.globalLipschitzFlow_nagumo_iff` from `[ProperSpace E]` to arbitrary `[CompleteSpace E]`, plus boundary-only `globalLipschitzFlow_nagumo_frontier_iff_banach`.
- **`InclusionViability.lean`** (`OptimizationDynamics.Foundations.Analysis.ODE.InclusionViability`):
  - `nonempty_inter_posTangentConeAt_of_viable_curve` (`[aubin1984]`): necessity of `F(x) ∩ T_K(x) ≠ ∅` for upper-hemicontinuous convex-compact-valued inclusions in arbitrary real Banach spaces.
  - `IsMarchaudMap.exists_global_viable_solution` (`[aubin1984]`): global Aubin–Cellina / Haddad viability for Marchaud differential inclusions on arbitrary closed sets in finite-dimensional real normed spaces, via `exists_viable_approx`, Arzelà–Ascoli, Mazur/thickening upper-hemicontinuity limit, and unit-step concatenation.
  - `IsMarchaudMap.nagumo_viability_iff` (`[aubin1984]`): exact iff characterization.

## `3.11` — Nonsmooth & Nonautonomous Forward Invariance Criteria

New module under `OptimizationDynamics/Foundations/Analysis/ODE/`:

- **`ForwardInvariance.lean`** (`OptimizationDynamics.Foundations.Analysis.ODE.ForwardInvariance`):
  - `le_of_absolutelyContinuousOnInterval_ae_deriv_le_mul_above` (`[clarke1998]`): one-sided integral Grönwall inequality above zero for AC curves.
  - `sublevel_invariant_of_clarke_barrier` and `IsLocallyCaratheodoryLipschitz.evolution_mapsTo_sublevel_of_clarke_barrier` (`[clarke1998]`): sublevel invariance under nonsmooth Clarke generalized directional-derivative barriers for nonautonomous Carathéodory ODEs.
  - `exists_ekeland_min` and `proximalNormalCone`: self-contained complete-metric Ekeland variational principle and proximal normal cone calculus.
  - `mem_closed_of_ac_ae_tangent_lipschitz_hilbert`, `IsLocallyCaratheodoryLipschitz.evolution_mapsTo_closed_of_tangent`, `evolution_mapsTo_closed_of_frontier_tangent`, and `evolution_mapsTo_closed_of_clarke_tangent` (`[clarke1998]`): closed-set invariance for nonautonomous Carathéodory ODEs on **arbitrary real Hilbert spaces** (no convexity, properness, or finite dimension) via the Ekeland `p_{s²}` trick.
  - `IsLocallyCaratheodoryLipschitz.evolution_mapsTo_closed_of_bony_brezis` (`[clarke1998]`): Bony–Brezis proximal normal forward invariance criterion on arbitrary real Hilbert spaces.
  - `closed_invariant_of_lipschitz_inclusion_tangent`: invariance for Lipschitz differential inclusions under contingent-cone tangency on arbitrary real Hilbert spaces.

## Verification

Tests and `#print axioms` checks for all 19 `@[main_result]` declarations live in `OptimizationDynamicsTest/Dynamics/ViabilityInvarianceTest.lean`.
