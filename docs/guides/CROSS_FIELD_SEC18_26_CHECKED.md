# Section 18.25 and 26.02–26.07: Continuous-Time Limits and Cross-Field Equilibrium Bridges

This guide summarizes the formalization of roadmap items **18.25** and **26.02**–**26.07** in
namespace `OptimizationDynamics.CrossField` (closing Section 18!).

## Modules

1. **`OptimizationDynamics/Game/Stochastic/PolicyLearningCTAndStaticBridges.lean`**
   (`18.25`, `26.05`–`26.07`):
   - **`18.25` (Continuous-time limits of policy learning, `[benaim1999]`, `[fudenberg1998]`):**
     - `policy_learning_apt_tracks_mean_ode`: composes `asymptotic_flow_tracking` with Lyapunov
       descent along the limiting mean policy ODE on arbitrary real normed spaces `E`.
     - `softmax_pg_converges_to_replicator_ode`: exact `HasDerivAt` logit-to-replicator ODE
       identity and discrete-to-continuous Euler limit as `η → 0⁺` on arbitrary finite action sets.
   - **`26.05` (Static games ↔ single-stage stochastic games, `[shapley1953]`, `[fudenberg1991]`):**
     - `static_game_iff_single_stage_stochastic_game`: exact `(1 - γ_i)⁻¹` return scaling and
       exact `iff` between static mixed Nash equilibria and dynamic full-history Nash equilibria on
       arbitrary compact metric Borel action spaces.
   - **`26.06` (MDPs ↔ single-agent Markov games, `[puterman1994]`, `[shapley1953]`):**
     - `mdp_iff_single_agent_markov_game`: exact induced optimal-value identity, return equality,
       and exact `iff` between full-history Nash equilibrium and MDP optimality on arbitrary
       measurable state spaces.
   - **`26.07` (Cooperative Markov games ↔ centralized MDPs, `[monderer1996]`, `[puterman1994]`):**
     - `cooperative_mg_iff_centralized_mdp`: exact correlated return equality, centralized lower
       bound, and global-optimum upgrade to MPE, full-history Nash (`nashGap = 0`), and dynamic CE.

2. **`OptimizationDynamics/Game/CrossFieldEquilibriumBridges.lean`** (`26.02`–`26.04`):
   - **`26.02` (Nash equilibrium ↔ variational inequalities, `[facchinei2004]`, `[rosen1965]`):**
     - `nash_iff_vi_and_gap_bound_banach`: 3-way Banach equivalence (`IsNashEquilibrium` ↔
       `IsVISolution` ↔ normal-cone inclusion), Auslender–Nikaidô dual gap equivalence, and
       strong-monotonicity error bound & uniqueness.
   - **`26.03` (Generalized Nash ↔ quasi-variational inequalities, `[facchinei2007]`,
     `[harker1991]`):**
     - `gne_iff_qvi_and_vi_reduction_banach`: 3-way Banach GNE–QVI–normal-cone equivalence, exact
       constant-constraint reduction to standard `Game`/`VI`, and shared-constraint `VE ⊆ GNE`.
   - **`26.04` (Potential games ↔ scalar optimization, `[monderer1996]`, `[facchinei2004]`):**
     - `potential_game_iff_scalar_opt_and_vi_bridge`: 4-way Banach equivalence (Nash ↔ scalar
       minimization ↔ gradient VI ↔ normal-cone inclusion), monotone-VI bridge, strict-convexity
       uniqueness, and dynamic `GeneralMarkovGame` exact-potential bridge.

3. **`OptimizationDynamicsTest/Unification/CrossFieldSec18And26Checked.lean`**:
   - Concrete witnesses for `18.25`, `26.02`, and `26.04`, plus `#print axioms` on all 8
     `@[main_result]` declarations.
