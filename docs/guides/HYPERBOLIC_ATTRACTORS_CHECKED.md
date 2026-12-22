# Hyperbolic Dynamics, Invariant Manifolds, and Global Attractors (`3.17`–`3.19`) — Checked

This note summarizes the formalization bringing Section 3 entries **`3.17`**, **`3.18`**, and
**`3.19`** to `Checked` in full Banach-space / metric-space generality, without modifying any
pre-existing Lean file or shared index/taxonomy file.

## Modules

1. **`OptimizationDynamics/Dynamics/HartmanGrobman.lean`** (`3.17`, `[pugh1969]`):
   - Defines `HyperbolicLinearMap E` on an arbitrary real Banach space `E` (`A : E ≃L[ℝ] E`,
     commuting projection `P : E →L[ℝ] E`, contraction factors `0 ≤ rs, ru < 1`),
     `HyperbolicLinearMap.perturbedHomeomorph`, and the norm-based Lipschitz radial cutoff
     `radialCutoff`.
   - Proves `hartman_grobman_global_banach` (unique bounded-displacement topological conjugacy
     `H : E ≃ₜ E` between `A + g` and `A` on `(E →ᵇ E_s) × (E →ᵇ E_u)`) and
     `hartman_grobman_local_banach` (local conjugacy on `closedBall 0 r` for any strictly
     differentiable `F` fixing `0` with hyperbolic derivative `A`, without norm smoothness).

2. **`OptimizationDynamics/Dynamics/InvariantManifolds.lean`** (`3.18`, `[hirsch1977]`):
   - Constructs the exact rescaled Lyapunov–Perron contraction operator `lyapPerronOp` on the
     Banach path space `ℕ →ᵇ E` (`x n = γ ^ n • y n`) for any `γ` with `rs < γ` and `γ * ru < 1`
     (no `γ ≤ 1` restriction).
   - Proves `stable_manifold_graph_banach` (Lipschitz invariant graph `φ_s : E_s → E_u`, `φ_s 0 = 0`,
     explicit decay rate `γ ^ n`, exact `O(γ ^ n)` forward-orbit characterization),
     `unstable_manifold_graph_banach` (direct symmetry corollary via `S.symm` and `F.symm`), and
     `stable_manifold_tangent_banach` (`HasFDerivAt φ_s 0 0` when `HasFDerivAt g 0 0`).

3. **`OptimizationDynamics/Dynamics/GlobalAttractors.lean`** (`3.19`, `[temam1997]`):
   - Defines `Semiflow T X` for arbitrary canonically ordered commutative monoid time indices `T`
     (covering both discrete `ℕ` and continuous `ℝ≥0` semiflows) on arbitrary metric spaces `(X, d)`,
     together with `setOmegaLimit`, `IsAbsorbingSet`, `SetAttracts`, `IsGlobalAttractor`, and
     `basinOfAttraction`.
   - Proves `global_attractor_exists_unique` (existence, uniqueness, strict invariance, uniform
     attraction of bounded sets, and maximality among bounded invariant sets),
     `global_attractor_of_compact_absorbing_discrete` (connecting to `discreteOmegaLimit`),
     `global_attractor_connected`, and `basin_of_attraction_open_invariant`.

## Verification

- `OptimizationDynamicsTest/Dynamics/HyperbolicAttractorsCheckedTest.lean` instantiates `3.17`–`3.19` on
  the 2D hyperbolic saddle `saddle2D` and the contraction `x ↦ x / 2` on `ℝ`, and audits
  `#print axioms` on all 9 `@[main_result]` declarations.
- Verification runs `lake build --wfail`, per-module `lake lint --`, and `lake shake` with zero
  errors or warnings.
