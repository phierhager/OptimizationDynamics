# Actual finite Sinkhorn scaling and convergence

[Scaling](../../OptimizationDynamics/Game/Transport/Scaling.lean),
[the dynamics](../../OptimizationDynamics/Dynamics/OptimalTransport/Sinkhorn.lean)
and [convergence](../../OptimizationDynamics/Convergence/OptimalTransport/Sinkhorn.lean)
construct actual alternating scalings and identify their limit with the existing
finite entropic optimizer. The index types are finite and nonempty. The original
left and right marginals are strictly positive and have equal finite total mass;
they need not be probabilities. The cost is any finite real matrix and `ε > 0`.

## Scaling factors from original data

For a strictly positive original kernel `K`, the actual updates are

`a(b)_i = p_i / Σ_j K_ij b_j`,

`T(b)_j = q_j / Σ_i K_ij a(b)_i`.

All denominators are derived positive from the original kernel and marginal
data. Native Brouwer is applied to `T(b)/Σ_j T(b)_j` on the original closed
simplex. The map is proved continuous there, including its boundary, and its
output has positive coordinates. At its fixed point, the original marginal
mass equality forces the normalization eigenvalue to be one. This constructs
positive factors `b*`, `a(b*)` and a matrix `π*=diag(a(b*)) K diag(b*)` with
both original prescribed marginals. A scaling solution or contraction is not
an input to the existence theorem.

For the original Gibbs kernel `K_ij=exp(-C_ij/ε)`, these constructed factors
satisfy

`C_ij + ε log(π*_ij) = ε log(a(b*)_i) + ε log(b*_j)`.

The existing exact entropy-gap and Gibbs-inequality theorem gives minimality
against every original feasible matrix. Existing strict convexity identifies
this matrix with the original `entropicCoupling`. Thus positivity and additive
log potentials of that actual optimizer are proved for positive marginals.

## Actual updates and quantitative convergence

Starting from **any** strictly positive original column vector `b₀`, define
`b_(n+1)=T(b_n)`. The actual intermediate matrices are

`rowPlan_n = diag(a(b_n)) K diag(b_n)` and

`columnPlan_n = diag(a(b_n)) K diag(b_(n+1))`.

Every row plan has exactly the original left marginal; every column plan has
exactly the original right marginal. Intermediate matrices generally do not
satisfy both marginal equations simultaneously.

The proof forms the actual ratios `r_n(j)=b_n(j)/b*(j)`. The original kernel
gives positive probability weights in each row at `b*`. A common positive
weight in one column is derived by a finite minimum. The relative full update
is a weighted harmonic mean of row averages. Consequently, the minimum ratio
does not decrease, the maximum does not increase, and their difference contracts
by a derived factor `θ ∈ [0,1)`. This factor is derived from the constructed
scaling, rather than supplied as a contraction certificate; no sharp kernel-only
rate formula is claimed.

Let `m₀=min_j r₀(j)>0` and `D₀=max_j r₀(j)-m₀`. Both actual plan sequences obey,
at every entry and every iteration,

`|plan_n(i,j)-π*(i,j)| ≤ π*(i,j) (D₀/m₀) θ^n`.

The rate is common to all positive starts, while the displayed prefactor
retains the original initial vector. Native geometric convergence and finite
product topology prove convergence of both full matrix sequences to the existing
entropic optimizer. No plan, scaling, limit or optimizer certificate is supplied
to the original Gibbs-kernel convergence theorem.

## Independent regression and provenance

[The regression](../../OptimizationDynamicsTest/Transport/Sinkhorn.lean) uses the original
kernel with diagonal two and off-diagonal one, uniform marginals, and column
start `(1,2)`. Exact arithmetic gives first row entry `1/4`, first column entry
`5/14` and next row entry `13/40`. The initial row plan's first column mass is
`7/20`; the following column plan's first row mass is `50/91`. Their respective
prescribed marginals nevertheless hold at every iteration.

An independently checked fixed scaling identifies the original entropic limit
with diagonal `1/3` and off-diagonal `1/6`, and an original common weight gives
the all-iteration bound `|rowPlan_n(false,false)-1/3| ≤ (1/3)(5/6)^n`.
The actual Gibbs-kernel convergence theorem applies to this nonstationary start.
A zero start stays zero and fails the prescribed positive rows, demonstrating
why the initial positivity hypothesis matters.

The four headlines and the supporting common-weight bound are folklore. The proof reuses the audited repository
Brouwer interface, native finite simplex geometry, native finite minima and
geometric limits, and the original entropic objective, Gibbs gap and strict
convexity. It introduces no separate primal optimizer or coupling predicate.
The original data, actual updates, marginal contracts, rate and convergence are
pinned, and the complete quality gates run before committing the milestone.
The toolchain and mathlib revision are unchanged.

## Exact remaining scope

Entry 23.07 advances Open→Partial; 23.06 gains constructed positive scaling
and actual optimizer log-potential evidence. Zero marginal coordinates, sparse
or zero kernels, general measure kernels, extended costs and measure entropy,
log-domain numerical stabilization, inexact updates and sharper rate constants
remain in the [P2 dependency plan](P2_FORMALIZATION.md). The earlier entropic
existence theorem still covers zero marginals and empty or zero-mass cases;
this scaling theorem does not claim iteration convergence there. Schrödinger
path-space bridges remain a separate objective.
