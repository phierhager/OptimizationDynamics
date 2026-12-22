# General native probability variational inequalities

Import `OptimizationDynamics.Game.Transport.MeasureFieldVI`. Let `X` be a
nonempty compact metric space with its Borel measurable structure. The original
data are a field

\[
F:\mathcal P(X)\longrightarrow C(X,\mathbb R)
\]

continuous from native weak probabilities to the uniform topology of continuous
state costs. The construction proves

\[
\exists\mu\in\mathcal P(X),\quad
\int F_\mu\,d\mu\leq\int F_\mu\,d\nu
\quad\text{for every original native probability }\nu.
\]

`IsFieldSolution F μ` is exactly this original native VI. All native competing
probabilities remain in the quantifier, and the state space can be infinite.
No finite-feature, potential or monotonicity hypothesis is used for existence.
Continuous state costs on compact states have derived native integrability.
Frozen-field optimality is the stated VI; a global energy representation requires
separate assumptions.

The proof maps every original law to all its actual continuous test-function
integrals in `ℝ ^ C(X,ℝ)` with the product topology. Native weak continuity,
integral extensionality and native probability compactness give a homeomorphism
onto the original image. Actual native probability mixtures prove image
convexity. The existing topological Ky Fan VI theorem then constructs a point
in that image. The original native integrals identify every resulting pairing.
Recovering a law from these coordinates is proved continuous on the image;
neither a solution law, compact convex image certificate nor VI certificate is
supplied as input.

| Declaration | Proved scope |
| --- | --- |
| `exists_field_solution` | An actual native probability solves the original VI for every original weak-to-uniform continuous field. |
| `kernelField`, `kernelField_apply` | The actual field is the original continuous potential plus the original native interaction integral. |
| `continuous_kernelField` | Original continuous kernel and potential data derive weak-to-uniform field continuity through native parametric integration and continuous currying. |
| `exists_kernel_solution` | Original continuous data construct a solution against every native probability, with no symmetry, monotonicity or potential representation supplied. |
| `isFieldSolution_iff_pointwise` | The VI is equivalent to `Fμ(x) ≥ ∫Fμ dμ` for every original state, using native Dirac competitors. |
| `field_solution_ae_eq`, `field_solution_minimum_level` | The minimum level is attained at an actual state and almost everywhere under the solution law. The witness and zero-integral identity are derived. |
| `field_solution_unique`, `existsUnique_field_solution` | Strict monotonicity of the actual native measure pairing gives existence and uniqueness of the full original probability law. |

The raw interaction interface constructs

\[
F_\mu(x)=V(x)+\int k(x,y)\,d\mu(y)
\]

from original `V : C(X,ℝ)` and `k : C(X×X,ℝ)`. Both costs may be signed.
For full-law uniqueness the structural condition is

\[
\mu\ne\nu\implies
\int(F_\mu-F_\nu)\,d\mu-\int(F_\mu-F_\nu)\,d\nu>0.
\]

The [independent regressions](../../OptimizationDynamicsTest/Probability/MeasureFieldVI.lean)
use the entire interval `[-1,1]` with original polynomial interaction
`k(x,y)=xy²+2x²y`. Reciprocal costs are `1` and `-1`; an actual native monotonicity
pairing is negative. Both the zero Dirac and left-endpoint Dirac solve the native
VI, and their probability laws are proved distinct. Thus existence covers
nonsymmetric, nonmonotone interactions and uniqueness needs further structure.
The original continuous-kernel constructor also supplies an actual solution
and a state attaining its frozen minimum level for these data.

A second interval field is `-x` when the actual native mean is nonpositive and
`x` otherwise. Every state-cost profile is continuous, but direct comparisons
with original endpoint Diracs prove that no native probability solves the VI.
Its required population continuity therefore fails.

For an original two-state diagonal interaction, exact native integration gives
the actual singleton masses as the field. The native measure pairing is the
squared difference of these original atom weights. Atomic reconstruction proves
strict monotonicity for every two different native probabilities. The actual
unique-solution constructor is forced to return the independently calculated
uniform law, with singleton masses `1/2` and `1/2`.

These nine public proofs formalize classical compact measure VI and strict
monotonicity arguments, reusing the existing topological VI and native measure
foundations. Folklore provenance and scoped formalization assessments are retained;
no mathematical originality, priority, first-formalization or external
novelty-survey claim is made. IDs follow the [result registry](../RESULT_REGISTRY.md).

Entry 23.11 is Checked at this compact metric continuous-field scope. Noncompact
state spaces with coercivity or moment constraints, further feasible measure
constraints, weaker field regularity and quantitative algorithms remain separate
scope. The [moment-energy VI guide](MEASURE_VARIATIONAL_INEQUALITIES.md) retains
the existing potential special case and its exact energy-gap results.
