# Poincaré recurrence from invariant-measure data

```lean
import OptimizationDynamics.Dynamics.Recurrence
```

The pinned mathlib already proves measurable and topological Poincaré recurrence.
Its proofs are reused. For a self-map `f`, a finite measure `μ`, and
`hp : MeasurePreserving f μ μ`, the call
`hp.conservative.ae_mem_imp_frequently_image_mem hs` proves that almost every
point of the null-measurable set `s` returns to `s` infinitely many times.
The map need not be invertible or continuous, and the measure need not be
normalized. The native API also gives positive-measure returns at arbitrarily
large iteration indices and recurrence after any first visit to a set.

On a second-countable topological state space with measurable open sets,
`hp.conservative.ae_frequently_mem_of_mem_nhds` gives one full-measure set of
points that return to every neighborhood infinitely many times. These are
simultaneous neighborhood statements. The null-measurable-set theorem requires
no topology on the state space. General native conservative-system versions
are also available directly.

The [flow bridge](../../OptimizationDynamics/Dynamics/Recurrence.lean) uses the
existing `Flow` type. Its iteration law identifies `(φ h)^[n] x` with
`φ (n • h) x`. Thus one time map preserving a finite measure gives sampled
set recurrence and simultaneous sampled neighborhood recurrence.

For `Flow ℝ X`, `φ.poincare_set_recurrence hh hp` gives almost-everywhere
set returns at arbitrarily large real times when `hh : 0 < h` and `hp`
preserves the finite measure at time `h`. `φ.poincare_recurrence hh hp`
gives simultaneous neighborhood returns on second-countable state spaces
with measurable open sets. `φ.poincare_recurrence_nnreal` gives the corresponding
result for `Flow NNReal X`, the standard nonnegative-time semiflow type.
The sampling times tend to infinity because the step is positive.

If the finite measure is nonzero, `φ.exists_poincare_recurrent_point hh hp`
proves existence of a recurrent point from the original invariant-measure data.
`φ.poincareRecurrentPoint hh hp` selects from that public existence theorem;
its specification gives returns to every neighborhood at unbounded real times.
No recurrent point or recurrence certificate is an input.

The [regressions](../../OptimizationDynamicsTest/Dynamics/Recurrence.lean) use the actual
constructed ODE flow `x(t) = exp(-t)*x₀`. The invariant Dirac measure at zero
instantiates both flow and semiflow recurrence, as does a finite measure of
total mass two. The selected recurrent point is proved to be zero using the
actual flow's limit. The orbit from one is not recurrent, recording the
almost-everywhere qualification. Time-zero preservation of the Dirac measure
at one also fails to imply real-time recurrence. Finally, actual translation
preserves infinite Lebesgue measure while every orbit escapes its initial
neighborhood; the tests prove that almost-everywhere recurrence fails there.

The [audit](../UPSTREAM_COMPATIBILITY.md) records the exact native source and proof
scope. No parallel recurrence predicate, dependency or toolchain change is used.
