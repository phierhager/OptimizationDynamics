# General stochastic game policies, correlated equilibria, transitions, and values (`17.05`–`17.08`)

This note summarizes the formalization upgrading roadmap entries **`17.05`**, **`17.06`**,
**`17.07`**, and **`17.08`** from `Partial` to **`Checked`** directly on top of
`OptimizationDynamics.Game.Stochastic.GeneralMarkovGame` (arbitrary measurable state spaces `S`,
finite player sets `ι`, state-dependent compact metric Borel admissible action spaces `A i`, and
individual player discounts `discount i < 1`).

## Modules

1. **`OptimizationDynamics/Game/Stochastic/GeneralPoliciesAndCorrelated.lean`** (`17.05`–`17.06`):
   - **`17.05` (Independent randomized policies):**
     - `probMix`, `integral_probMix`, `measure_pi_update_eq_map_prod`.
     - `independent_mixed_payoff_multilinear_and_convex` (`[maitra1996]`): Fubini unilateral
       factorization in player `i`'s mixed strategy, exact affine linearity under `probMix`, and
       joint weak-topology continuity on `∀ j, ProbabilityMeasure (A j)`.
     - `independent_history_marginal_disintegration` (`[maitra1996]`): exact Ionescu–Tulcea
       product conditional law, initial-stage iterated integral, and stationary stage-`n`
       disintegration.
   - **`17.06` (Correlated joint policies & dynamic correlated equilibria):**
     - `CorrelatedStationaryPolicy`, `CorrelatedHistoryPolicy`, `correlatedPlayerEvalOperator`,
       `correlatedStationaryValue`, `correlatedPlayerReturn`, `IsMarkovCorrelatedEquilibrium`,
       `IsMarkovCoarseCorrelatedEquilibrium`, `OneStageCE`.
     - `correlated_stationary_eval_eq_return` (`[aumann1974]`): correlated stationary policy
       evaluation equals `∫ s, G.correlatedStationaryValue γ i s ∂μ₀`.
     - `markov_correlated_eq_implies_coarse_correlated_eq` (`[aumann1974]`): every admissible
       Markov correlated equilibrium is a Markov coarse-correlated equilibrium and blocks all
       admissible randomized unconditional stationary deviations.
     - `markov_perfect_embed_correlated_eq` (`[aumann1974]`): every admissible stationary Markov
       perfect equilibrium embeds into a Markov correlated equilibrium (hence also a Markov
       coarse-correlated equilibrium) with identical player values and returns.
     - `one_stage_correlated_eq_convex_compact` (`[aumann1974]`): convexity under `probMix` and
       Prokhorov weak compactness of the one-stage correlated equilibrium set at every state `s`.

2. **`OptimizationDynamics/Game/Stochastic/GeneralTransitionsAndValues.lean`** (`17.07`–`17.08`):
   - **`17.07` (Policy-induced state transitions & Chapman–Kolmogorov kernels):**
     - `inducedStepKernel`, `inducedNStepKernel`, `inducedNonstationaryKernel`.
     - `chapman_kolmogorov_stationary` (`[puterman1994]`): semigroup law `P_γ^{m+n} = P_γ^n ∘ₖ P_γ^m`,
       pointwise integral form, and exact trajectory state-marginal propagation.
     - `chapman_kolmogorov_nonstationary` (`[puterman1994]`): inhomogeneous Chapman–Kolmogorov law
       for arbitrary sequences of correlated Markov policies.
     - `induced_transition_tv_nonexpansive` (`[hernandezlerma1996]`): total-variation
       nonexpansiveness of `n`-step homogeneous and inhomogeneous kernels plus the linear `n * ε`
       multi-step policy-perturbation TV bound.
   - **`17.08` (Individual full-history value functions & occupation measures):**
     - `player_return_occupation_integral` (`[hernandezlerma1996]`): unnormalized and normalized
       discounted occupation-measure integral representation and stationary disintegration, directly
       reusing `GeneralMDP.unnormalizedOccupationMeasure`.
     - `player_return_horizon_unfolding` (`[puterman1994]`): finite-horizon truncation tail bound
       `γ_i^T C_i / (1 - γ_i)` and exact one-step Bellman unfolding.
     - `player_return_initial_law_decomposition` (`[hernandezlerma1996]`): uniform boundedness,
       initial-law `tvDist` Lipschitz bound, and convex linearity in `μ₀`.
     - `stationary_value_lipschitz_in_policy_tv` (`[hernandezlerma1996]`): uniform sup-norm
       policy-perturbation bound `‖v₁ - v₂‖ ≤ (C_i / (1 - γ_i)²) * ε`.

3. **`OptimizationDynamicsTest/Game/GeneralPoliciesCorrelatedChecked.lean`**:
   - Continuous-state (`ℝ`), compact-metric continuous-action (`Icc (-1 : ℝ) 1`) two-player game
     with distinct discounts (`1/2`, `3/4`) and `#print axioms` on all 13 `@[main_result]`
     declarations.
