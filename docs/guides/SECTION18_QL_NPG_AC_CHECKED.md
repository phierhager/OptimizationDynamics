# Section 18 Checked Formalization: Multi-Agent Q-Learning, NPG, and Actor–Critic

Covers taxonomy items **`18.01`, `18.02`, `18.03`, `18.04`, `18.06`, `18.07`** (`Unassessed` →
`Checked`), reusing `FiniteActionMarkovGame`, `GeneralZeroSumMarkovGame`, `Game.matrixValue`,
`GeneralMAPGConvergence`, `FiniteTimeQLearning`, `NaturalPolicyGradient`, and `ActorCritic`.

## Modules and Main Results

### 1. `18.01–18.04` — Multi-agent Q-learning
**Module:** `OptimizationDynamics/Game/Stochastic/MultiAgentQLearning.lean`
- `OptimizationDynamics.MARL.independent_q_learning_best_response_contraction` (`18.01`,
  `[tan1993]`): frozen-opponent `γ`-contraction plus exact nonstationarity shift bound
  `‖v₁ - v₂‖ ≤ (1 - γ)⁻¹ ‖T₁ v₂ - T₂ v₂‖` on arbitrary measurable state spaces `S`.
- `OptimizationDynamics.MARL.independent_q_learning_nonconvergence_witness` (`18.01`,
  `[tan1993]`): explicit period-4 Matching Pennies cycle with constant Nash gap `2`.
- `OptimizationDynamics.MARL.minimax_q_operator_contraction` (`18.02`, `[littman1994]`):
  sup-norm `γ`-contraction of `minimaxBellmanQ` using `Game.matrixValue` on arbitrary measurable
  state spaces `S`.
- `OptimizationDynamics.MARL.minimax_q_learning_finite_time_bound` (`18.02`, `[littman1994]`):
  sharp `ℓ_p` negative drift (`p = max 2 (4 log |S × A × B| / (1 - γ))`) and probability-space
  one-step expectation recursion for synchronous Minimax-Q.
- `OptimizationDynamics.MARL.nash_q_learning_contraction_of_unique_nash` (`18.03`, `[hu2003]`):
  Condition-A contraction, `ℓ_p` expectation recursion, and unconditional verification of the
  global-minimum selector for common-payoff team games.
- `OptimizationDynamics.MARL.correlated_q_learning_operator_contraction` (`18.04`,
  `[greenwald2003]`): convexity and compactness of the exact correlated-equilibrium polytope
  `cePolytope Qstage`, `γ`-contraction of the Correlated-Q Bellman operator, and smooth `ℓ_p`
  negative drift.

### 2. `18.06` — Multi-agent natural policy gradient
**Module:** `OptimizationDynamics/Game/Stochastic/MultiAgentNPG.lean`
- `OptimizationDynamics.MARL.ma_npg_independent_fisher_block_diagonal` (`[ding2022]`): exact
  vanishing of off-diagonal Fisher cross-blocks `F_{i, j} = 0` (`i ≠ j`) and additive
  quadratic-form decoupling for independent product policies on arbitrary `(ι, S, A)`.
- `OptimizationDynamics.MARL.ma_npg_zero_sum_entropy_linear_rate` (`[cen2021]`): combines
  measurable-state soft Shapley contraction with stage-game entropy-regularized zero-sum
  geometric KL convergence.
- `OptimizationDynamics.MARL.ma_npg_potential_global_rate` (`[ding2022]`, `[leonardos2022]`):
  global `O(1/T)` potential-gap convergence in Markov potential games paired with exact
  Fisher-Rao replicator tangent velocity.
- `OptimizationDynamics.MARL.ma_npg_min_nash_gap_with_approx_error` (`[ding2022]`): finite-time
  total Nash-gap bound `O(1/T + ε_stat / (1 - γ))` for approximate independent NPG.

### 3. `18.07` — Multi-agent networked actor–critic
**Module:** `OptimizationDynamics/Game/Stochastic/MultiAgentActorCritic.lean`
- `OptimizationDynamics.MARL.ma_ac_consensus_contraction_rate` (`[zhang2018]`): exact average
  preservation and geometric disagreement contraction on arbitrary real inner-product spaces `E`.
- `OptimizationDynamics.MARL.ma_ac_networked_critic_tracking_error` (`[zhang2018]`): MSE
  decomposition into average-tracking error plus consensus disagreement and constant-step
  consensus ball bound `ρ^(2T) D_0 + β² B_c / (1 - ρ²)`.
- `OptimizationDynamics.MARL.ma_ac_decentralized_gradient_bias_le` (`[zhang2018]`): Cauchy–Schwarz
  team-average Lipschitz bias bound on arbitrary real inner-product spaces `E`.
- `OptimizationDynamics.MARL.ma_ac_finite_time_stationarity_rate` (`[zhang2018]`, `[wu2020]`):
  finite-time stationarity rate separating optimization, variance, critic error, and consensus
  disagreement on arbitrary real inner-product spaces `E`.

## Verification Test Suite

- `OptimizationDynamicsTest/Game/Section18QLNPGACChecked.lean`: concrete non-vacuous witnesses for
  `18.01`, `18.04`, `18.06`, and `18.07`, plus `#print axioms` checks confirming all 14
  `@[main_result]` theorems depend only on `[propext, Classical.choice, Quot.sound]`.
