# Maximal monotone sums

`OptimizationDynamics.Operator.MaximalSum` proves Rockafellar's sum theorem for two arbitrary
maximal monotone graphs on a real Hilbert space. Fibers may be empty or multivalued. No
single-valuedness, full-domain assumption, global Lipschitz bound, or supplied sum resolvent
is imposed by the main theorem.
The `OptimizationDynamics.Monotone` topic import also re-exports the sum, Yosida, and
graph-closedness interfaces.

Let `D = dom A - dom B`, where `dom A = {x | (A x).Nonempty}`. The main theorem
`IsMaximallyMonotone.add_of_submodule` takes a closed real subspace `V` such that

* `D ⊆ V`;
* for every `z ∈ V`, there is `t > 0` with `t • z ∈ D`.

This states the closed-subspace cone qualification directly: the positive radial cone of
the domain difference is exactly `V`. The subspace may be proper and infinite-dimensional;
neither domain needs to be open. The condition at `z = 0` supplies an actual common domain
point. Separate generalized-interior definitions are not needed to use the theorem.

| Interface under `SetValuedOperator.IsMaximallyMonotone` | Sufficient domain qualification |
| --- | --- |
| `add_of_submodule` | The domain difference generates a closed linear subspace as above. |
| `add_of_ray_domain` | Every positive ray in the whole Hilbert space meets the domain difference. |
| `add_of_zero_mem_interior` | Zero is interior to the domain difference. |
| `add_of_mem_interior` | A point of the first graph's domain is interior to the second graph's domain. |
| `add_of_forall_nonempty` | The second maximal graph has nonempty values everywhere; it may be multivalued. |
| `add_of_hemicontinuous` | The second graph is an everywhere-defined monotone hemicontinuous field. No global Lipschitz bound is required. |
| `add_of_continuous` | The second graph is an everywhere-defined continuous monotone field. |
| `add_normalCone` | The first domain meets the interior of a closed convex constraint set. |

The proof uses the existing canonical resolvent of `B` to define its Yosida fields at
`γₙ = 1/(n+1)`. The existing Lipschitz-perturbation theorem constructs solutions of
`y - xₙ ∈ A xₙ + B_{γₙ} xₙ`. Monotonicity bounds `xₙ`. The domain qualification puts
`B_{γₙ} xₙ` in `V`, and Banach–Steinhaus on this complete subspace bounds those values.
A comparison of two regularized problems gives a Cauchy estimate for `xₙ`. A weakly
convergent subsequence of the Yosida values and strong–weak graph closedness then produce
an actual point in `(Id + A + B)⁻¹ y`. Minty's characterization proves maximality.

`Operator.Yosida` supplies cocoercivity, monotonicity, the global Lipschitz constant `1/γ`,
and the bound `‖B_γ x‖ ≤ ‖u‖` for every `u ∈ B x`. `Operator.GraphClosedness` proves strong–weak
sequential graph closedness using the existing weak-space calculus. That graph-limit lemma
does not require completeness; completeness enters the sum theorem through the constructed
resolvents, uniform boundedness on `V`, and convergence of the Cauchy sequence.

After importing `OptimizationDynamics.Operator.Minty`, every resulting maximal graph has
its constructed `IsMaximallyMonotone.resolventMap` at every positive parameter. Existence
of a zero of `A + B` requires further assumptions; maximality and totality of its resolvent
do not impose such a zero-existence conclusion.

[Checked general-sum regressions](../../OptimizationDynamicsTest/Operator/MaximalSums.lean) construct
resolvents for sums of closed-subspace normal cones on arbitrary real Hilbert spaces.
The bottom-subspace example has the constant zero resolvent and is proved to fail the
full-space ray condition, so it uses the proper-subspace theorem. A constrained cubic field
gives a nonnegative resolvent, zero for negative loads, and satisfies `J(z)^3 + J(z) = z`
for nonnegative loads. Adding the full-domain, multivalued subdifferential of `|x|` to the
half-line normal cone constructs `J(z) = max 0 (z - 1)`. Two disjoint vertical graphs are
both maximal while their empty sum is proved nonmaximal.

The narrower `Operator.Perturbation.IsMaximallyMonotone.add_of_lipschitz` remains available.
It constructs the base resolvent and the short step `γ = (L+1)⁻¹` internally, then applies
Banach's fixed-point theorem to `x ↦ J_A(z - γ F x)`. The lower-level
`isMaximallyMonotone_add_ofFunction` still accepts an explicitly supplied base resolvent
and step certificate for algorithms that already have them.
[Its earlier regressions](../../OptimizationDynamicsTest/VI/MonotoneSums.lean) cover a nonlinear
clipped field and a zero-Lipschitz constant perturbation of a graph with empty fibers.

The general regularization argument adapts selected proofs from
[math-convex-analysis](https://github.com/haraldschilly/math-convex-analysis/blob/2b5509fe205cf49a95efe7923a92336dd9cae091/ConvexAnalysis/MonotoneSum.lean).
The port preserves its Apache-2.0 notices, authors, exact source revision, and modification
notes. The full newer project is not a dependency or a claimed compatible build.
The [nonlinear inverse guide](NONLINEAR_INVERSES.md) describes the hemicontinuity interface,
and the [Fenchel guide](FENCHEL_DUALITY.md) covers the related subdifferential sum and chain
rules on effective domains.
