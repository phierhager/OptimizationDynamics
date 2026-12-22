# Invariant probabilities from original kernel drift

[FosterLyapunov](../../OptimizationDynamics/Probability/FosterLyapunov.lean) constructs
an actual invariant probability from an original Markov kernel `K : Kernel S S`.
The state space is a separable metric Borel space; completeness and local
compactness are not required.

The assumptions are weak continuity of the original probability rows `K x`, a
continuous function `V : S → ℝ≥0` with compact sublevel sets, and the original
drift inequality

`∫ V(y) K(x,dy) ≤ a V(x) + b`, with `0 ≤ a < 1` and finite `b ≥ 0`.

`Kernel.foster_lyapunov_invariant_probability` constructs a native
`ProbabilityMeasure S` satisfying native `Kernel.Invariant`. Starting from any
state `x₀`, the selected probability has moment at most
`V(x₀) + b / (1 - a)`, hence a finite `V` moment. No tightness, convergent
subsequence, invariant probability, or bounded region containing the chain is an
input.

The shared [Feller kernel foundation](../../OptimizationDynamics/Foundations/Probability/Kernel/Feller.lean)
uses native measure–kernel composition for the probability action. Weak row
continuity makes that action continuous in the native topology of weak
convergence. Its actual Cesàro laws average the first `n + 1` original marginal
laws. For each bounded continuous test, the transition defect telescopes to the
difference of two endpoint expectations divided by `n + 1`, and therefore tends
to zero. `Kernel.krylov_bogoliubov_invariant_probability` combines this estimate
with native Prokhorov compactness to construct an invariant probability and a
weakly convergent subsequence of these same averages. The compact-state
`Kernel.compact_feller_invariant_probability` needs only original weak row
continuity and an initial state.

The drift theorem derives a uniform moment bound for actual marginal laws and
their averages. Markov's inequality and compact sublevels derive tightness.
Native Portmanteau passes the moment bound to the constructed weak limit even
when `V` is unbounded. All measure, topology, integration, compactness and
invariance notions are the existing mathlib notions.

The [regressions](../../OptimizationDynamicsTest/Dynamics/FosterLyapunov.lean) use the
noncompact state space `ℝ`. For `x ↦ x/2 + 1`, the theorem constructs a finite
first-moment invariant law, and contraction around `2` identifies that selected
law as `δ₂`. For the genuinely stochastic constant kernel with standard Gaussian
rows and unbounded support, native Gaussian integrability verifies the raw drift
and the selected invariant law is exactly the Gaussian. Translation `x ↦ x + 1`
has no integrable invariant probability, testing the strict threshold `a < 1`.

This gives invariant-probability existence under a continuous inf-compact
geometric drift condition. General Harris recurrence, non-Feller drift criteria,
irreducibility-based uniqueness, and mixing rates remain further scope.
