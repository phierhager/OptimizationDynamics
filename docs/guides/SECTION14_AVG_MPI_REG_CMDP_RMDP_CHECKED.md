# Section 14: Average-Reward, MPI, Entropy-Regularized, Constrained, and Robust MDPs (`14.11, 14.23, 14.31, 14.32, 14.33`)

Formalizes five core extensions of discounted Markov decision processes on general measurable state
spaces `S` (and Polish Borel action spaces `A`, or arbitrary measurable action spaces `A` for
KL-regularized MDPs):

| Entry | Module | Main results |
| :--- | :--- | :--- |
| `14.11` | `OptimizationDynamics/DecisionProcess/General/AverageRewardMDP.lean` | `average_reward_verification_le`, `average_reward_stationary_optimal`, `span_contraction_of_minorization`, `exists_acoe_solution_of_minorization`, `vanishing_discount_gain_convergence` |
| `14.23` | `OptimizationDynamics/DecisionProcess/General/ModifiedPolicyIteration.lean` | `mpi_monotone_and_sandwiched`, `mpi_geometric_convergence`, `mpi_one_step_error_and_residual_le`, `mpi_recovers_vi_and_pi` |
| `14.31` | `OptimizationDynamics/DecisionProcess/General/EntropyRegularizedMDP.lean` | `gibbs_variational_identity`, `kl_soft_bellman_contracting`, `kl_soft_policy_optimality`, `kl_soft_policy_iteration_linear_rate`, `entropy_reg_vanishing_temperature_convergence` |
| `14.32` | `OptimizationDynamics/DecisionProcess/General/ConstrainedMDP.lean` | `cmdp_weak_duality`, `cmdp_strong_duality_slater`, `cmdp_complementary_slackness`, `cmdp_randomization_strictly_better_witness` |
| `14.33` | `OptimizationDynamics/DecisionProcess/General/RobustMDP.lean` | `robust_bellman_contracting`, `robust_policy_optimality`, `robust_zero_ambiguity_eq`, `huber_contamination_robust_bellman_eq`, `tv_ball_robust_expectation_dual` |

## Highlights

- **`14.11` (`AverageRewardMDP.lean`):** Undiscounted `AverageRewardMDP` interface with Ionescu–Tulcea
  long-run average cost (`avgCostLimInf` / `avgCostLimSup`), ACOE verification against all
  admissible full-history randomized policies, measurable Berge optimal stationary selector,
  uniform Doeblin minorization span-seminorm contraction, Cauchy-completeness existence of ACOE
  solutions with unique gain, and uniform vanishing-discount Abelian convergence
  `|(1 - γ) V_γ(s) - g| ≤ 2 (1 - γ) ‖h‖`.
- **`14.23` (`ModifiedPolicyIteration.lean`):** Puterman–Shin MPI with arbitrary varying sweep
  schedules `ms : ℕ → ℕ` (`∀ k, 1 ≤ ms k`), monotonicity and Bellman sandwiching
  `v* ≤ v_{k+1} ≤ T v_k ≤ v_k`, exact `γ^k` geometric convergence, a posteriori residual error
  bound, and exact recovery of value iteration (`m = 1`) and Howard policy iteration (`m → ∞`).
- **`14.31` (`EntropyRegularizedMDP.lean`):** General measurable-state and measurable-action
  KL-regularized MDPs against an arbitrary reference Markov kernel `ν₀` (including a measurable
  `boltzmannKernel` on arbitrary `S` with no countability cap), exact Donsker–Varadhan/Gibbs
  variational identity, soft-Bellman contraction, Boltzmann optimality, linear soft policy
  iteration, and finite-action vanishing-temperature convergence reusing
  `GlobalPolicyOptimization.softOptimalValueBM`.
- **`14.32` (`ConstrainedMDP.lean`):** Multi-constraint discounted CMDPs reusing
  `isDiscountedFlow_convex` and `exists_stationary_of_isDiscountedFlow`: weak duality across all
  full-history policies, Slater strong duality with explicit `ℓ¹` multiplier bound via
  finite-dimensional Hahn–Banach separation on `ℝ × (Fin m → ℝ)`, complementary slackness, and a
  1-state 2-action witness showing randomized policies strictly beat deterministic ones.
- **`14.33` (`RobustMDP.lean`):** `(s, a)`-rectangular ambiguity sets on arbitrary measurable `S`
  and Polish Borel `A`: robust Bellman contraction, measurable Berge stationary optimality and
  minimax saddle bound against full-history randomized policies, zero-ambiguity reduction, exact
  closed-form Huber-contamination dual, and TV-ball layer-cake dual inequality.

## Citations

- `[altman1999]` E. Altman, *Constrained Markov Decision Processes*, Chapman & Hall/CRC, 1999.
- `[cen2022]` S. Cen, C. Cheng, Y. Chen, Y. Wei, Y. Chi, *Fast Global Convergence of Natural Policy
  Gradient Methods with Entropy Regularization*, Operations Research, 2022.
- `[geist2019]` M. Geist, B. Scherrer, O. Pietquin, *A Theory of Regularized Markov Decision
  Processes*, ICML / PMLR 97:2160–2169, 2019.
- `[iyengar2005]` G. N. Iyengar, *Robust Dynamic Programming*, Math. Oper. Res. 30(2):257–280,
  2005.
- `[nachum2017]` O. Nachum, M. Norouzi, K. Xu, D. Schuurmans, *Bridging the Gap Between Value and
  Policy Based Reinforcement Learning*, NeurIPS 30:2775–2785, 2017.
- `[nilim2005]` A. Nilim, L. El Ghaoui, *Robust Control of Markov Decision Processes with Uncertain
  Transition Matrices*, Oper. Res. 53(5):780–798, 2005.
- `[puterman1994]` M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic
  Programming*, Wiley, 1994.

## Verification

Tested in `OptimizationDynamicsTest/DecisionProcess/Section14AvgMPIRegCMDPRMDPChecked.lean` with concrete
witnesses and `#print axioms` on all 23 `@[main_result]` declarations.
