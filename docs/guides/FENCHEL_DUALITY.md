# Fenchel dual attainment and subdifferential calculus

An objective is represented by real values `f` on its effective domain `s` and value `+∞`
elsewhere. The new conjugate takes values in `EReal`, so unbounded affine minorants are not
silently replaced by a real supremum.

| Targeted module under `OptimizationDynamics` | Result and assumptions |
| --- | --- |
| `Prox.FenchelConjugate` | Extended-real conjugates on the continuous dual, the Fenchel–Young bound, and Fenchel equality exactly when the existing global subgradient inequality holds. These require neither convexity nor continuity of the objective. |
| `Prox.AffineSandwich` | A real lower bound on a convex composite sum constructs two continuous affine minorants, from geometric Hahn–Banach separation. The spaces may be arbitrary real normed spaces. |
| `Prox.FenchelRockafellar` | Actual dual attainment and equality of the primal infimum and dual supremum for convex `f + g ∘ A`, under the local finite-upper-bound qualification below. No primal minimizer, completeness, lower semicontinuity, or finite-dimensionality is assumed. |
| `Prox.FenchelRockafellar` | A feasible point minimizes the composite sum exactly when one constructed continuous dual multiplier supplies both subgradient inequalities. |
| `Prox.SubdifferentialCalculus` | Qualified nonsmooth sum and chain rules in the existing Hilbert-space subdifferential graph API, including different effective domains and a continuous linear map. |
| `Prox.Convex` | Global Fermat rule: zero in the existing subdifferential graph is exactly a feasible global minimum, without convexity or regularity assumptions. |

For `f : E → ℝ`, `g : K → ℝ`, domains `s`, `t`, and `A : E →L[ℝ] K`, the definitions are

* `fenchelConjugateOn f s u = sup_{x ∈ s} (u x - f x)`;
* `fenchelPrimalValue f s g t A = inf_{x ∈ s, A x ∈ t} (f x + g (A x))`;
* `fenchelDualValue f s g t A u = -(f*(-u ∘ A) + g*(u))`.

All three values are extended real. The qualification provides `x₀ ∈ s` and a finite `M`
such that, eventually for **all points** `z` in a neighborhood of `A x₀`,
`z ∈ t` and `g z ≤ M`. This implies feasibility of `x₀`. The public continuity wrapper
derives the qualification from `A x₀ ∈ interior t` and `ContinuousAt g (A x₀)`.
Continuity only within `t` at a boundary point does not supply the required neighborhood.
Weaker relative-interior and strong-relative-interior qualifications are not included.

The main theorem `exists_fenchelDualValue_eq_primal` constructs `u`; no dual solution is an
input. When the primal infimum is finite, affine sandwich separation supplies finite upper
bounds on both conjugates, and weak duality forces equality. When the primal infimum is
`-∞`, weak duality makes every dual value `-∞`, including the constructed zero multiplier.
An empty primal feasible domain has value `+∞`; it cannot satisfy the main qualification.

At a feasible minimizer `x`, the multiplier inequalities are

`f x - u (A (y - x)) ≤ f y` for `y ∈ s`, and
`g (A x) + u (z - A x) ≤ g z` for `z ∈ t`.

On real Hilbert spaces, Riesz representation gives
`w ∈ subdifferentialOn g t (A x)` and
`-(A.adjoint w) ∈ subdifferentialOn f s x`.
Subtracting a linear objective proves the full qualified composite rule

`v ∈ ∂(f + g ∘ A)(x) ↔ ∃ w ∈ ∂g(A x), v - A†w ∈ ∂f(x)`.

The effective domain on the left is `s ∩ A ⁻¹' t`. The plain sum rule is an equality with
the existing `SetValuedOperator.add`, on domain `s ∩ t`. The chain rule constructs an outer
subgradient whose adjoint image is the requested composite subgradient. Neither summand
needs to be differentiable, and neither effective domain needs to be closed. The Hilbert
graph formulations assume completeness of both spaces; the continuous-dual formulations
do not.

[Checked examples](../../OptimizationDynamicsTest/Convex/FenchelDuality.lean) include arbitrary normed
spaces without completeness, the reciprocal objective on the open domain `(0,∞)` with
attained dual value zero but no primal optimizer, an unbounded-below primal with value `-∞`,
and an infeasible primal with value `+∞`. A convex boundary example uses `f = 0` on `{0}`
and `g(x) = -sqrt(x)` on `[0,∞)`: its primal value is zero, every finite dual multiplier
has strictly negative dual value, and the local-domain qualification is proved unavailable.
The graph sum example constructs a subgradient decomposition of `|x| + |x - 1|`, with both
summands nonsmooth.

The geometric separation and separation-to-duality arguments adapt selected proofs from
[math-convex-analysis](https://github.com/haraldschilly/math-convex-analysis/tree/2b5509fe205cf49a95efe7923a92336dd9cae091/ConvexAnalysis).
The port retains Apache-2.0 notices, authors, exact revisions, and modification notes.
It uses the existing local effective-domain subdifferential representation, and replaces
Riesz vectors by continuous dual functionals for the normed-space theorem. No external
dependency or separate subdifferential definition is added. Citations of Rockafellar's
convex calculus identify the adapted statement without claiming an unverified numerical
theorem locator.
