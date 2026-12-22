# Measure coupling gluing and Wasserstein-1 triangles

[Gluing](../../OptimizationDynamics/Foundations/Probability/Wasserstein/Gluing.lean)
uses the original measure-valued `ProbabilityTheory.IsCoupling` and
`wassersteinOneEDist`. It constructs a genuine joint measure from finite
couplings `π` of `p,q` and `ρ` of `q,r`. No coupling predicate, measure or
Wasserstein cost is replaced.

## The constructed joint law

When the final space `γ` is nonempty and standard Borel, `gluingMeasure π ρ`
extends `π` by `ρ.condKernel`, pulled back along the middle coordinate. The proof
uses the pinned mathlib's existing conditional-kernel disintegration,
`Measure.disintegrate`, `Measure.lintegral_compProd`, and kernel section
measurability. Both pair marginals are proved exactly:

- The push-forward under `((a,b),c) ↦ (a,b)` is `π`.
- The push-forward under `((a,b),c) ↦ (b,c)` is `ρ`.

Only `γ` needs a standard Borel structure; the first two spaces can be arbitrary
measurable spaces. Both prescribed pair measures are finite. No joint law or
conditional kernel is supplied as input. The public existence theorem also
handles empty `γ`: compatibility then forces both pair measures to be zero,
and the zero joint measure has the required marginals. Zero masses and null
intermediate fibers require no pointwise density or normalization assumption.

The endpoint marginal under `((a,b),c) ↦ (a,c)` is a coupling of `p,r`. For
measurable costs `C,D,E` valued in `ℝ≥0∞`, a pointwise bound

`E(a,c) ≤ C(a,b) + D(b,c)`

constructs an endpoint coupling whose integrated cost is at most the sum of
the two leg costs. The costs and their integrals may be infinite.

## Extended and real W1 triangles

On a second-countable pseudo-extended metric space with measurable opens and
standard Borel measurable structure, the existing extended W1 cost satisfies

`wassersteinOneEDist p r ≤ wassersteinOneEDist p q + wassersteinOneEDist q r`.

Only the first two marginals need to be finite. This includes probability
measures, zero measures, empty spaces and different masses. The proof derives
finiteness of each candidate coupling, constructs its endpoint coupling, and
takes the actual existing infima. No attained optimal plan or finite-cost
certificate is assumed. Infeasible leg problems retain extended cost infinity.

For `wassersteinOneDist`, the real triangle explicitly requires both extended
leg costs to be finite. This is necessary because the original real definition
maps infinity to zero. First-moment hypotheses can discharge these conditions
through the existing `wassersteinOneEDist_lt_top` theorem.

## Independent checks and provenance

[MeasureGluing](../../OptimizationDynamicsTest/Transport/MeasureGluing.lean) calculates the
actual constructed joint for Dirac pairs. For uniform Lebesgue measure on
`[0,1]`, the prescribed pair laws are `(X,X)` and `(X,2X)`. The actual joint is
proved to have mass one and to retain both deterministic relations almost
everywhere. This tests a continuous law and excludes a vacuous zero joint.

Other checks cover zero and empty cases and a real Dirac triangle. A separate
counterexample uses a zero middle marginal between `δ₀` and `δ₃`: both leg
problems are infeasible and have extended value infinity. The extended triangle
holds, while the unconditional real triangle would assert `3 ≤ 0` and is false.

The four headline results are standard gluing and W1 facts, tagged `@[folklore]`
and indexed with reviewed names. They and five supporting construction contracts
are pinned. Native disintegration comes from the existing mathlib dependency at
`d13f23b723b8a846827a245b89c10fc7d3f11612`; no new dependency or source locator
is introduced. Roadmap 23.02 is Checked at the explicit finite standard-Borel
scope, which includes the usual probability/Polish setting.

## Remaining transport scope

[W1 separation and a genuine finite-first-moment metric](WASSERSTEIN_ONE.md) are
now proved. [Extended W2 geometry and its actual second-moment metric](WASSERSTEIN_TWO.md)
are also proved, as is [general probability/Polish optimal-plan attainment](POLISH_TRANSPORT.md)
for extended nonnegative lower-semicontinuous costs. Completeness, convergence
criteria, strong Kantorovich duality and σ-finite/infinite gluing extensions are not proved
here. These results also do not construct general JKO minima or identify PDE
limits. The general metric and optimization entries remain Partial or Open in
the [P2 dependency plan](P2_FORMALIZATION.md).

## Countable adjacent couplings

[Countable probability gluing](COUNTABLE_COUPLING_GLUING.md) constructs one
native probability on ℕ→X retaining every original time law and adjacent pair
coupling on a fixed standard Borel state space. Original conditional kernels
and the trajectory law are derived. Its exact scope, nonstationary Gaussian
regression and remaining limit-law gaps are recorded separately.
