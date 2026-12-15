# Decision processes, control, and stochastic games

These additions use cost minimization and the repository's existing probability simplex.
They are opt-in and use the pinned Lean and mathlib v4.34.1 without additional dependencies.

## Imports and mathematical scope

| Import after `OptimizationDynamics.` | What is proved |
| --- | --- |
| `Probability.FiniteControlledProcess` | State-dependent finite actions, randomized stationary policies, transition mixtures, and preservation of probability |
| `Probability.ControlledProcess` | Measurable state-action kernels, randomized policies on state histories, Ionescu–Tulcea state-trajectory laws, and the conditional next-state identity |
| `Probability.FiniteKernel` | Simplex vectors as mathlib PMFs, finite transitions as measurable Markov kernels, and equality of finite expectations with integrals |
| `DecisionProcess.Finite.Basic` | Discounted Bellman policy and optimality contractions; constructed fixed points and uniqueness |
| `DecisionProcess.Finite.Optimality` | Deterministic optimal stationary policies, policy improvement, and Bellman residual bounds |
| `DecisionProcess.Finite.Occupancy` | Convergent discounted visitation series, flow constraints, total mass, performance differences, and an attained occupancy LP optimum |
| `Convergence.DecisionProcess.ValueIteration` | Policy-evaluation convergence; geometric value-iteration error and a posteriori bounds |
| `Convergence.DecisionProcess.PolicyIteration` | Exact policy-iteration value convergence with arbitrary greedy tie-breaking |
| `Game.Stochastic.Basic` | General-sum finite Markov games, induced best-response MDPs, stationary best-response existence, and Markov perfection as coupled Bellman equations |
| `Game.Stochastic.ZeroSum` | Mixed Shapley contraction, a constructed value, and attained stationary randomized minimax strategies |
| `Convergence.Game.Shapley` | Shapley iteration convergence and residual error bounds |
| `OptimalControl.FiniteHorizon` | Nonautonomous discrete-time backward induction and an attained globally optimal feedback policy |
| `Game.MeanField.FiniteOccupancy` | Finite discounted population coupling, optimal responses to frozen populations, and population uniqueness under strict Lasry–Lions monotonicity |

The MDP optimality comparison quantifies over stationary randomized policies. The Markov-game
perfection and zero-sum minimax comparisons also quantify over stationary randomized deviations
at every initial state. The measurable trajectory API permits policies based on past states,
but it does not yet extend these optimality theorems to all history-dependent policies, nor
record sampled actions or observations in the trajectory.

The finite-horizon control theorem permits an infinite state space, finite nonempty
state-dependent action types, and time-dependent dynamics and costs. Its policies receive
environment time and remaining horizon. It is a discrete-time result; continuous-time
existence, Pontryagin, and HJB theorems require further developments.

The mean-field theorem concerns a finite discounted occupancy model with population-independent
transitions and additive state coupling. It proves uniqueness of the population marginal
conditional on equilibrium, and constructs responses to each frozen population. It does not
prove consistency fixed-point existence, uniqueness of policies, or any PDE statement.

## Conventions and constructions

For `M : FiniteMDP S A`, the action type `A s` encodes admissibility at state `s`.
`M.discount : NNReal` comes with `discount < 1`. Zero discount is allowed.

The one-step action value and the Bellman operator are

\[
Q_v(s,a)=c(s,a)+\gamma\sum_t P(t\mid s,a)v(t),\qquad
Tv(s)=\min_{a\in A(s)}Q_v(s,a).
\]

`policyValue` and `optimalValue` are constructed by the Banach fixed-point theorem on `S → ℝ`
with the supremum norm. The action minima are attained because each admissible action type
is finite and nonempty. Existence is not a field of an MDP or an assumed certificate.

State occupancies and state-action occupancies are **unnormalized**:

\[
d^\pi_\mu(s)=\sum_{n\ge0}\gamma^n\Pr_\mu^\pi(s_n=s),\qquad
x^\pi_\mu(s,a)=d^\pi_\mu(s)\pi(a\mid s).
\]

Their series are proved summable, and their total mass is `1/(1-discount)` when the initial
distribution has mass one. Flow conservation gives

\[
\sum_a x(s,a)=\mu(s)+\gamma\sum_{t,a}x(t,a)P(s\mid t,a).
\]

The LP theorem constructs a feasible optimal occupancy from the optimal policy and proves
every feasible occupancy has cost at least the initial expectation of `optimalValue`.
The performance-difference identity uses this same unnormalized convention, so its right
side has no extra factor `1/(1-discount)`.

For zero-sum games the row player minimizes and the column player maximizes. Each Shapley
update solves an attained **mixed** matrix saddle problem using the existing finite minimax
theorem. The fixed point yields stationary strategies that guarantee opposite inequalities
against all stationary randomized opponents at every state.

## Checked examples and further work

[DecisionProcesses.lean](../OptimizationDynamicsTest/DecisionProcesses.lean) checks a two-state
MDP with action-dependent transitions, the cost of a strictly worse policy, the occupancy LP
optimum and mass, the finite-to-measurable integral bridge, the zero-discount boundary,
matching pennies with no pure saddle, and a delayed terminal reward in finite-horizon control.
Headline statements are also pinned in `OptimizationDynamicsTest/pinned.txt`, and the ordinary
axiom audit covers every imported library declaration.

[The research ledger](RESEARCH_PROGRAM.md) retains all 635 requested P0/P1/P2 entries and links
the implemented and restricted parts to their actual definitions and theorems. In particular,
these additions do not claim stochastic Q-learning convergence, Fink equilibrium existence,
continuous-time control, stochastic calculus, differential games, or PDE-constrained optimization.

[The upstream audit](UPSTREAM_COMPATIBILITY.md) records the inspected external toolchain pins.
Porting or adopting those projects needs a separate compatibility and mathematical statement
review; none is silently added as a dependency.
