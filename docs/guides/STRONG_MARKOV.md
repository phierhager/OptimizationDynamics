# Strong Markov property of constructed discrete chains

[StrongMarkov](../../OptimizationDynamics/Probability/StrongMarkov.lean) constructs
the actual chain probability from an original Markov kernel `K : Kernel S S`
and initial probability `μ`. It reuses the native Ionescu–Tulcea trajectory
measure, with the kernel evaluated at the last state of each sampled history.
Its initial marginal is exactly `μ`.

The state space is an arbitrary nonempty standard Borel space. The filtration
is the native `Filtration.piLE`, containing the complete sampled history through
each deterministic time. The stopping time `τ : (ℕ → S) → WithTop ℕ` is a
native stopping time for this filtration and is finite almost surely. No
deterministic bound on `τ` is required.

`markov_chain_strong_markov` proves, for every bounded measurable real test
function `g` and every natural horizon `k`,

`E[g(X_(τ+k)) | F_τ] = (P_K^k g)(X_τ)` almost surely,

where `P_K g(x) = ∫ g(y) dK(x)` and `F_τ` is the native stopped sigma-algebra.
The statement uses native `stoppedValue` and conditional expectation. Its
arbitrary convention on paths where `τ = ∞` has no effect on the a.e. result.

The deterministic next-step identity is derived from the original kernel's
regular conditional law under the constructed trajectory probability. The
native tower property gives every finite future horizon. The shared
[stopped conditional-expectation theorem](../../OptimizationDynamics/Foundations/Probability/Process/StoppingCondexp.lean)
then transfers these identities through the countable level sets of `τ`.
On each level set, the native stopped sigma-algebra agrees with the deterministic
filtration. Boundedness and measurability derive all required integrability,
including that of the actual stopped future variable. Neither a random-time
identity nor a supplied trajectory law is an input.

The existing controlled-process interface is connected directly. A stationary
randomized policy becomes a history policy by evaluating it at the last sampled
state. Its already constructed controlled trajectory probability equals the
Markov-chain probability of `P.policyTransition π`.
`ControlledMarkovProcess.stationary_policy_strong_markov` therefore proves the
same random-time identity for actual stationary controlled trajectories. Arbitrary
history-dependent policies need not make the state alone Markov.

The [regressions](../../OptimizationDynamicsTest/Probability/StrongMarkov.lean) use a two-state
kernel whose next-true probabilities are `3/4` and `1/4`. A nonconstant stopping
rule depends on the initial sample. The actual one-step conditional probabilities
at that time are `3/4` and `1/4`, and the two-step probabilities are `5/8` and
`3/8`. A controlled model samples its next state through a genuinely randomized
state-dependent action policy and obtains the same probabilities. A separate
proof shows that looking at the next sample to decide whether to stop now fails
the stopping-time requirement.

This proves the discrete-time, bounded-test strong Markov identity at arbitrary
a.s. finite stopping times. Continuous-time strong Markov theory and broader
integrability classes remain further scope.
