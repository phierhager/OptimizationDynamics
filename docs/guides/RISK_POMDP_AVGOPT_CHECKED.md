# Risk-Sensitive MDPs, POMDPs, Belief Dynamics, and Average-Reward Optimality (`14.34`–`14.37`)

This document summarizes the Lean 4 formalization upgrading roadmap entries **`14.34`**, **`14.35`**, **`14.36`**, and **`14.37`** from `Unassessed` to `Checked` (closing Section 14).

## Modules

| Roadmap ID | Module | Scope |
| --- | --- | --- |
| `14.34` | `OptimizationDynamics/DecisionProcess/General/RiskSensitive.lean` | Entropic risk operator `ρ_β(ν, f) = β⁻¹ log ∫ exp(β f) dν` on `BoundedMeasurable S` over arbitrary measurable spaces `S` and Polish Borel action spaces `A`: 1-Lipschitz sensitivity, Jensen risk aversion, parameter monotonicity, `γ`-contraction, optimal deterministic stationary policy existence, and exponential certainty-equivalent multiplicative dynamic programming recursion. |
| `14.35` | `OptimizationDynamics/DecisionProcess/General/POMDP.lean` | Smallwood–Sondik piecewise-linear concavity (`min_{α ∈ Γ} ⟨α, b⟩` backup preservation), belief-MDP Bellman `γ`-contraction, infinite-horizon concavity on `BeliefState S`, finite-horizon belief dynamic programming optimality, and standard-Borel value-of-information sandwich reusing `GeneralMDP.pomdp_return_ge_fullyObserved_optimal`. |
| `14.36` | `OptimizationDynamics/DecisionProcess/General/BeliefDynamics.lean` | Exact simplex-preserving recursive Bayesian belief update `beliefUpdate`, unconditional joint Bayes factorization, Doob belief martingale identity, two-step sequential sufficiency / Markov composition, Dobrushin `ℓ¹` prediction contraction, expected post-observation `ℓ¹` filter stability, and exact consistency with `ControlledObservationProcess.bayes_belief_update_disintegration`. |
| `14.37` | `OptimizationDynamics/DecisionProcess/General/AverageRewardOptimality.lean` | Span seminorm, canonical ACOE verification with explicit `2 ‖h‖ / N` bounds against all admissible full-history randomized policies on arbitrary measurable spaces `S`, gain uniqueness, `(1 - α)` span contraction and bias uniqueness under uniform Doeblin minorization, exact ACOE existence, optimal stationary policy extraction, and geometric `O((1 - α)^n)` Relative Value Iteration convergence. |
| Tests | `OptimizationDynamicsTest/DecisionProcess/RiskPOMDPAvgOptChecked.lean` | Concrete non-vacuous witnesses for `14.34`–`14.37` and `#print axioms` checks on all 21 `@[main_result]` declarations. |

## References

- Existing entries: `[bertsekas1978]`, `[hernandezlerma1996]`, `[puterman1994]`.
- Added canonical entries in `docs/references.bib`: `[bauerle2014]`, `[dobrushin1956]`, `[howard1972]`, `[smallwood1973]`.
