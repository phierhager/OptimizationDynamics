# Finite Kantorovich dual attainment

[The duality module](../../OptimizationDynamics/Game/Transport/Duality.lean) proves
strong duality for the original finite real-array transport problem. Both index
types may be empty. Marginals `p` and `q` are nonnegative and have the same finite
total mass; they need not be probabilities or strictly positive. Every cost
entry is an arbitrary real number, with either sign.

A pair of potentials `u` and `v` is `IsDualFeasible c u v` when
`u(a) + v(b) ≤ c(a,b)` for every original row and column. Its objective is

`dualTransportValue p q u v = ∑ a, p(a)u(a) + ∑ b, q(b)v(b)`.

`exists_kantorovich_potentials` constructs a feasible pair whose objective equals
the existing `optimalTransportCost p q c`. The existing compact-coupling theorem
constructs the primal optimum; neither a primal optimizer nor any dual potential
is an input to this new theorem. Weak duality bounds every feasible potential
pair by every original coupling cost and by the actual optimal value.
`isGreatest_dualTransportValue` records that this value belongs to the dual image
and bounds the entire image from above, so dual attainment is explicit.

The original real infimum has a junk value on infeasible marginal data.
The new value statements retain feasibility hypotheses and do not infer duality
for negative marginals or unequal masses. No coupling or transport-cost
definition is replaced.

For every original feasible plan, the module proves the exact identity

`transportCost c π - dualTransportValue p q u v = ∑ a, ∑ b, π(a,b)(c(a,b)-u(a)-v(b))`.

For a feasible potential pair, equality of primal and dual values is equivalent
to every weighted slack being zero, including zero plan entries. The second
headline, `isMinOn_transportCost_iff_exists_dual`, characterizes an actual global
transport minimum by existence of feasible complementary potentials. Necessity
constructs the potentials from the original problem; sufficiency follows from
weak duality. There is no assumption of a positive optimal plan.

The proof reuses the repository's existing
`ConvexDuality.isMinOn_add_comp_iff_exists_dual`. A normalized positive product
plan discharges its local qualification for strictly positive marginals. The
resulting continuous-dual normal functional is nonpositive on coordinate cells
and vanishes on the selected plan. Cost plus normal annihilates every zero-row,
zero-column perturbation. Four-cell cycles then derive its additive row/column
representation and the actual feasible Kantorovich potentials.

For positive total mass with zero marginal entries, the proof applies this
construction on the positive supports. A checked zero extension preserves the
original coupling constraints and exact cost. Finite sums of absolute potential
and cost values derive a common bound for extending the potentials to every
inactive original row and column. All original cost inequalities are enforced,
including those on zero-mass coordinates. The zero-total-mass case constructs a
feasible pair separately and proves the original optimal value is zero. This
also handles empty index types, without nonempty instances in the public API.

[The regressions](../../OptimizationDynamicsTest/Game/FiniteKantorovich.lean) use a
rectangular three-by-two signed cost with nonuniform marginals. A zero row has
much cheaper costs than the active rows. Independent primal and dual arrays
attain value `-1`, while another feasible plan has exact gap `2/3` and is proved
nonoptimal. Further cases check a zero column, zero total mass, an empty source
type, and a negative constant cost with unnormalized mass two. The actual
existence theorem supplies potentials attaining the independently known values.

Both headlines are recorded as folklore, and all nine public contracts are
statement-pinned. The existing convex-duality engine retains its recorded
provenance; no general linear-programming or separation engine is duplicated.

Roadmap entry 23.04 remains Partial. General measure-space Kantorovich and
Kantorovich–Rubinstein strong duality, optimal maps, further support-dependent
entropic potential necessity and general measure Sinkhorn convergence remain in
the [P2 plan](P2_FORMALIZATION.md). [The positive finite scaling extension](SINKHORN.md)
now derives original optimizer positivity, log potentials and actual alternating
Sinkhorn convergence under its stated full-support hypotheses.
