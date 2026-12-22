# Section 26 Cross-Field Bridges (`26.01`, `26.10`, `26.11`)

This guide documents the three new bridge modules upgrading Section 26 roadmap entries **`26.01`**
(Optimization ↔ subdifferential inclusions), **`26.10`** (Bellman equations ↔ fixed-point problems),
and **`26.11`** (MDP optimality ↔ occupancy measure optimization) from `Partial` to `Checked` on
branch `work/p0-sec26-bridges-checked` (base `ebf8376`).

## New Modules

1. **`OptimizationDynamics/Prox/NonconvexInclusionBridge.lean`** (`26.01`, 4 `@[main_result]`)
   - `nonconvex_constrained_fermat_inclusions` (`[mordukhovich2006]`): constrained nonconvex
     Fermat inclusions `0 ∈ ∂̂(φ + δ_S)(x₀) ⊆ ∂(φ + δ_S)(x₀) ⊆ ∂_w*(φ + δ_S)(x₀)` on arbitrary real
     normed spaces, with exact global iff for convex-epigraph `φ` over convex `S`.
   - `nonconvex_constrained_inclusion_hilbert` (`[mordukhovich2006]`): on separable complete real
     Hilbert spaces `H`, local minimizers of locally Lipschitz `f` on closed (possibly nonconvex)
     `S` satisfy both `0 ∈ ∂_w* f(x₀) + N_w*(S; x₀)` and `0 ∈ ∂_C f(x₀) + N_C(S; x₀)`.
   - `nonconvex_clarke_kkt_inclusion_bridge` (`[clarke1990]`): finite-family locally Lipschitz
     inequality constraints over arbitrary nonconvex/nonclosed `Ω` under MFCQ yield exact Clarke
     KKT inclusions with complementary slackness; for convex `Ω`, all four normal cones coincide.
   - `convex_subdifferential_all_inclusions_iff` (`[clarke1990]`): on arbitrary real Hilbert spaces
     `H` (no completeness), `subdifferentialOn f univ x` agrees via `innerSL ℝ` with regular,
     norm-limiting, weak-star limiting, and Clarke subdifferentials, with global-min iff.

2. **`OptimizationDynamics/DecisionProcess/General/BellmanFixedPointBridge.lean`** (`26.10`,
   4 `@[main_result]`)
   - `policy_eval_banach_fixed_point_bridge` (`[puterman1994]`): equivalence between
     `v = M.policyValueBM κ`, `IsFixedPt (M.policyOperatorBM κ) v`, and Ionescu–Tulcea expected
     return from every state `s`, with geometric rate and a posteriori residual certificate.
   - `bellman_optimality_fixed_point_bridge` (`[puterman1994]`): four-way equivalence on
     `GeneralMDP S A` (Carathéodory / setwise-continuous regime) plus monotone order-interval
     sandwich bracketing `T^[k] v_lo ↑ v* ↓ T^[k] v_hi`.
   - `bellman_feller_fixed_point_bridge` (`[maitra1968]`): Feller `S →ᵇ ℝ` fixed-point
     characterization, geometric rate, and embedding into `BoundedMeasurable S`.
   - `bellman_weighted_fixed_point_bridge` (`[puterman1994]`): unbounded-cost `WeightedMDP S A`
     fixed-point equivalence and monotone order-interval bracketing in weighted norm.

3. **`OptimizationDynamics/DecisionProcess/General/OccupancyOptimalityBridge.lean`** (`26.11`,
   3 `@[main_result]`)
   - `mdp_value_eq_occupancy_lp_inf_eq_dual_sup` (`[puterman1994]`): exact three-way equality and
     attainment between optimal Ionescu–Tulcea discounted return, primal occupancy LP infimum, and
     dual Bellman-subsolution LP supremum on arbitrary measurable state spaces.
   - `occupancy_measure_optimal_iff_policy_optimal` (`[puterman1994]`): full three-way iff for any
     admissible full-history randomized policy between occupancy LP optimality, global MDP
     optimality, and `ν`-a.e. vanishing Bellman advantage.
   - `occupancy_lagrangian_saddle_point_iff_optimal` (`[hernandezlerma1996]`): exact
     infinite-dimensional Lagrangian saddle-point characterization over finite admissible measures
     (with flow balance dualized) and bounded measurable dual multipliers.

4. **`OptimizationDynamicsTest/Unification/Section26BridgesChecked.lean`**
   - Concrete witnesses on `ℝ` (`|x|`, nonconvex `-(x^2)` on `[-1, 1]`) and `ℕ × Bool`
     measurable-state MDP, plus `#print axioms` on all 11 `@[main_result]` declarations.

All cited keys (`clarke1990`, `hernandezlerma1996`, `maitra1968`, `mordukhovich2006`,
`puterman1994`) reuse existing canonical entries in `docs/references.bib`.
