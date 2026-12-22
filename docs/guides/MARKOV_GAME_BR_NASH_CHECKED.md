# Best-Response Operators, Induced MDPs, and Policy-Space Nash (`17.10`–`17.12`)

This document summarizes the `Checked` upgrades for roadmap entries `17.10`, `17.11`, and `17.12`.

## Module: `OptimizationDynamics/Game/Stochastic/BestResponseNash.lean`

Extends `OptimizationDynamics.Game.Stochastic.GeneralMarkovGame` (without modifying it) to
arbitrary measurable state spaces `S` (no topology assumed), finite player sets `ι`,
state-dependent compact metric Borel admissible action spaces `A i`, and individual player
discounts `discount i < 1`:

1. **General Markov best-response operators and correspondences (`17.10`):**
   - `GeneralMarkovGame.admissibleProb`: weak-* compact set of Borel probability measures supported
     on `G.admissible i s` (Prokhorov compactness + Portmanteau theorem).
   - `GeneralMarkovGame.brValueOperator` and `markov_best_response_operator_contracting`: strict
     `(G.discount i)`-contraction on `BoundedMeasurable S` with unique optimal-value fixed point.
   - `GeneralMarkovGame.stageBestResponse` and `stage_best_response_compact_convex_nonempty`:
     nonempty weak-* compact best-response correspondence whose `Game.probToWeakDual` image is
     nonempty, compact, and convex (`[berge1963]`, `[maitra1996]`).
   - `stage_best_response_closed_graph_uhc`: closed graph and Berge upper hemicontinuity in the
     weak convergence topology (`[berge1963]`, `[fink1964]`).
   - `exists_effros_measurable_best_response_kernels`: Effros-measurable optimal pure-action
     correspondence and Borel-measurable deterministic optimal kernel selection via Measurable Berge
     (`[maitra1996]`).

2. **Best response as an induced measurable MDP (`17.11`):**
   - `best_response_mdp_action_value_eq`: exact Bellman operator and stationary expected discounted
     return agreement between unilateral deviations in `G` and `G.bestResponseMDP κ i` for every
     initial probability measure `μ₀` (`[maitra1996]`, `[puterman1994]`).
   - `best_response_mdp_value_eq_history_deviation_inf`: for every initial probability measure
     `μ₀`, the expected optimal value of `G.bestResponseMDP κ i` equals the exact (attained) infimum
     over all admissible full-history behavioral unilateral deviations (`[maitra1996]`,
     `[puterman1994]`).

3. **General policy-space Nash equilibria (`17.12`):**
   - `IsStationaryPolicySpaceNash` and `IsFullHistoryPolicySpaceNash`.
   - `is_policy_space_nash_iff_induced_mdp_optimal`: full-history policy-space Nash, stationary
     policy-space Nash, `μ₀`-integrated induced-MDP optimality, and `μ₀`-a.e. statewise optimality
     are all equivalent (`[maitra1996]`, `[shapley1953]`).
   - `markov_perfect_implies_policy_space_nash`: coupled Bellman optimality implies full-history
     policy-space Nash for every initial probability measure `μ₀`, and policy-space Nash for all
     Dirac laws implies Markov perfection (`[maitra1996]`, `[shapley1953]`).
   - `absorbingTwoStateGame` and `policy_space_nash_not_markov_perfect`: explicit 2-state
     absorbing counterexample where a full-history policy-space Nash equilibrium strictly fails
     Markov perfection at an unreachable state (`[maitra1996]`).

## Tests

- `OptimizationDynamicsTest/Game/BestResponseNashChecked.lean` instantiates all theorems on a
  continuous-state (`ℝ`), compact-metric continuous-action (`Icc (-1 : ℝ) 1`) 2-player game with
  distinct discounts (`1/2`, `3/4`), and checks the `absorbingTwoStateGame` counterexample.
