# Section 18.19–18.24: Multi-Agent Exploration, Opponents, Sample Complexity, and Selection

This guide summarizes the formalization of roadmap items **18.19**–**18.24** in namespace
`OptimizationDynamics.MARL`.

## Modules

1. **`OptimizationDynamics/Game/Stochastic/MultiAgentExplorationAndOpponent.lean`**
   (`18.19`–`18.21`):
   - **`18.19` (Multi-agent exploration, `[jaksch2010]`, `[wei2021]`, `[cen2021]`,
     `[cesabianchi2006]`):**
     - `multi_agent_optimistic_nash_bonus_regret`: optimistic/pessimistic value sandwiching and
       cumulative duality-gap regret bound `O(H √(|S| |A| |B| H K log(...)))`.
     - `multi_agent_epsilon_greedy_coverage_bound`: uniform product coverage floor, telescoping
       product `L¹` drift bound `≤ 2 ∑ i, ε i`, and stagewise expected cost perturbation bound.
     - `multi_agent_entropy_exploration_min_prob`: explicit Boltzmann floor
       `exp(-2 M i / τ) / |A i|`, joint product floor, and unregularized QRE Nash gap.
   - **`18.20` (Nonstationary opponent models, `[fudenberg1998]`, `[cesabianchi2006]`):**
     - `nonstationary_opponent_value_drift_bound`: Banach-contraction uniform drift bound on
       arbitrary `GeneralMarkovGame` induced best-response values.
     - `nonstationary_opponent_sliding_window_tracking`: exact telescoping sliding-window tracking
       bound `∑_{t=W}^{T-1} ‖q̂_t - q_t‖ ≤ W * V_T` + noise term on real normed spaces.
     - `nonstationary_opponent_ewma_tracking_bound`: exact pointwise forgetting and cumulative EWMA
       tracking bounds on real normed spaces.
   - **`18.21` (Two-timescale opponent learning, `[borkar1997]`, `[konda2003]`):**
     - `two_timescale_opponent_game_const_step_rate`: concrete infinite-dimensional
       quadratic-regularized zero-sum game on complete real Hilbert spaces `(E₁, E₂)` with saddle
       existence via `ContractingWith` and geometric convergence to an `O(α₀ + β₀)` floor.
     - `two_timescale_opponent_game_almost_sure`: almost-sure convergence to `(θ*, φ*(θ*))` under
       Robbins–Monro step sizes with `α_n / β_n → 0`.

2. **`OptimizationDynamics/Game/Stochastic/MultiAgentSampleComplexityAndSelection.lean`**
   (`18.22`–`18.24`):
   - **`18.22` (Multi-agent sample complexity, `[lattimore2020]`, `[auer2002]`, `[jaksch2010]`):**
     - `multi_agent_joint_action_sample_complexity_lb`: `Ω((∏ i, |A i|) log(1/(4δ)) / ε²)`
       curse-of-multi-agents lower bound via pigeonhole and `bretagnolle_huber_le`.
     - `zero_sum_markov_game_sample_complexity_lb`: `Ω(H √((|A| + |B|) K))` two-player zero-sum
       episodic minimax lower bound.
     - `multi_agent_pac_nash_sample_complexity_upper`: `O(|S||A||B| H³ L / ε²)` PAC-Nash bound.
   - **`18.23` (Multi-agent learning counterexamples, `[bailey2018]`, `[daskalakis2018]`,
     `[fudenberg1998]`):**
     - `mwu_zero_sum_kl_monotone_increase`: exact Jensen KL monotonicity for finite zero-sum games
       and strict KL repulsion on Matching Pennies for all interior `(x, y) ≠ (1/2, 1/2)`.
     - `matching_pennies_gda_diverges`: exact `(1 + 4 η²)^t ‖z₀‖² → +∞` divergence for GDA.
     - `matching_pennies_br_cycle_and_replicator_invariant`: exact period-4 best-response cycle
       with constant Nash gap `2` and continuous-time replicator Hamiltonian conservation.
   - **`18.24` (Equilibrium selection under regularization, `[mckelvey1995]`, `[cen2021]`,
     `[selten1975]`):**
     - `qre_limit_is_exact_nash`: zero-temperature QRE limits are exact full-history Nash
       equilibria on arbitrary `GeneralMarkovGame`s.
     - `gibbs_potential_equilibrium_selection`: exponential concentration onto global potential
       minimizers `X*` and convergence to the max-entropy uniform distribution `1 / |X*|`.
     - `qre_trembling_hand_and_risk_dominance`: strictly positive perturbation weights,
       exponential suboptimal suppression, and exact `2 × 2` risk-dominance selection.

3. **`OptimizationDynamicsTest/Game/MARLExplOppSCSelectChecked.lean`**:
   - Concrete witnesses for `18.19`, `18.23`, and `18.24`, plus `#print axioms` on all 17
     `@[main_result]` declarations.
