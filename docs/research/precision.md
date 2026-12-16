# Geometry-aware precision budgets for fixed optimization dynamics

This note records a proved precision obstruction and a certifiable algorithmic
prototype. The ingredients of support functions, weak Lagrange duality, and
separable integer minimization are established. The exact obstruction and this
synthesis were derived during the project; their literature novelty remains
unestablished. The source investigation does not imply a new arithmetic or
absolute-shtuka theorem.

## Model and its optimization realization

Consider a prescribed finite linear error dynamics

\[
 e_{t+1}=A_t e_t+B_t z_t,\qquad |z_t|\le 2^{-b_t},\quad b_t\in\mathbb N.
\]

Propagating to a fixed horizon gives `e_T = r + Σ_i g_i z_i`, with known
offset `r` and generator columns `g_i`. Multiple scalar channels per iteration
are allowed. Minimize `C(b)=Σ_i c_i b_i`, with positive integer costs, subject to

\[
 R(b):=\max_{|z_i|\le2^{-b_i}}\left\|r+\sum_i g_i z_i\right\|_2\le\varepsilon.
\]

These are absolute oracle error bits. This is not yet a floating-point model or
a physical communication cost model. Choosing `c` selects a weighted objective;
it does not enumerate every unsupported point of a discrete multi-resource
Pareto frontier. The optimizer, horizon, offset, and generators are fixed.

A solution-relative offset is generally unknown in an actual optimization
problem. The first two quadratic cases supply it as model information. A
separate residual-bound case below removes that assumption. In either case,
constructing generators and discovering a schedule costs work; the weighted
bit objective does not charge that precomputation or fixed initial information.

For the gradient examples,

\[
 f(x)=\tfrac12(x-x^*)^\top\operatorname{diag}(1/4,3/4)(x-x^*),\qquad
 x^*=(1,-1),\quad x_0=0,
\]

with unit step size, `A=diag(3/4,1/4)`, and six scalar errors. The generator is
`g_t=A^(5-t) B_t` and `r=A^6(-x*)`. Both alternating coordinate directions and
alternating oblique directions are tested. Every one of the 64 noisy terminal
trajectories is also computed directly with rational arithmetic and checked
against the propagated representation. A terminal distance bound `ε` implies
objective gap at most `(3/8) ε²` on this objective.

For `gradient_residual_bound`, the scheduler instead receives the initial
gradient `(-1/4,3/4)`, strong-convexity constant `μ=1/4`, and contraction
factor `q=3/4`. It computes the valid radius bound
`||x0-x*||≤||grad f(x0)||/μ≤||grad f(x0)||_1/μ=4`, without the solution.
For a total distance target `3/4`, reserve `4 q^6` for the transient and
optimize the remaining **noise** budget `39/1024` with offset zero. The scalar
contraction estimate and the geometric noise bound together guarantee the
total target. A matching certificate proves the minimum cost for this
prescribed noise budget, not the minimum for all ways to certify the total
target. The solution is used only for direct validation of trajectories.

## Directional representation and a complexity obstruction

Successively maximizing a convex norm over each interval shows that `R(b)` is
the maximum over the `2^n` sign vertices. Equivalently, by the Euclidean support
formula,

\[
 R(b)=\max_{\|v\|\le1}\left(\langle v,r\rangle+
          \sum_i |\langle v,g_i\rangle|2^{-b_i}\right).
\]

With `g_0=r` and Gram entries `K_ij=<g_i,g_j>`, the same squared error is

\[
 \max_{\sigma\in\{-1,1\}^n}\left(K_{00}
 +2\sum_i K_{0i}\sigma_i2^{-b_i}
 +\sum_{i,j}K_{ij}\sigma_i\sigma_j2^{-(b_i+b_j)}\right).
\]

This gives an explicit extension of a finite Gram-based performance model
with precision variables and their cross interactions. It is not a claim
that the resulting problem is an efficiently solvable classical PEP.

The current verifier uses vertex enumeration. A useful scalable alternative
needs additional structure or a valid upper relaxation. General exact
evaluation is NP-hard: for a graph, let `G` be an oriented edge–vertex incidence
matrix, put `r=0`, and set every `b_i=0`. For any vertex-sign vector `σ`,
`||Gσ||²=Σ_(u,v)(σ_u-σ_v)²=4 cut(σ)`. Thus an exact error evaluator computes
MAX-CUT. This is a standard reduction, not a new hardness claim.

## An exact integer budget certificate

Take rational directions `v_j` with norm at most one, and rational multipliers
`λ_j≥0`. Define

\[
 h_i=\sum_j\lambda_j|\langle v_j,g_i\rangle|,\quad
 d_i=\min_{k\in\mathbb N}(c_i k+h_i2^{-k}),\quad
 D=\sum_i d_i-\sum_j\lambda_j(\varepsilon-\langle v_j,r\rangle).
\]

**P-01. Every feasible integer schedule has `C(b)≥D`, hence `C(b)≥ceil(D)`.**
Each directional constraint gives `Σ_i |<v_j,g_i>|2^-b_i ≤ ε-<v_j,r>`.
Multiply by the nonnegative `λ_j` and sum. The inequalities defining the
`d_i` then give the claimed bound after cancellation.

The scalar minimum is exact over all integers: its successive difference at
`k` is `c_i-h_i2^(-k-1)`, an increasing function of `k`. Stop at the first
nonnegative difference. Ties give two adjacent minimizers. Lean verifies this
criterion as `precision_coordinate_minimum`, and verifies the budget argument
as `precision_cost_lower_bound`. The directional lemma follows by choosing the
scalar error signs to agree with the corresponding inner products.

The program proposes directions from exact worst vertices and discovers
multipliers with a numerical LP over finitely many levels. It rationalizes the
result and **recomputes every scalar minimum over all nonnegative integers**.
Truncation and floating-point optimizer status therefore cannot make the final
lower bound unsound. A separate program imports neither the optimizer nor
SciPy, and rechecks the rational witness and all sign vertices. Matching cost
and rounded lower bound proves global optimality for the specified model.

An optional integer search uses the same separable bound on partial schedules.
It explores every schedule cheaper than its incumbent unless its node limit
is reached. A limit leaves an unresolved gap; it never certifies optimality.
The saved ten cases close by dual certificates with zero search nodes.

## A counterexample to completeness and a stronger certificate

The preceding successes do not imply that directional duals always close.
Take `r=0`, `g_1=(1,0)`, `g_2=(0,1)`, unit costs, and `ε=27/25`. A schedule
with at most one bit has squared error at least `5/4>ε²`, whereas `(1,1)`
has squared error `1/2<ε²`. The exact optimum is two bits.

**P-06. Every finite linear-direction certificate of P-01 has value at most
one on this instance.** For its coefficients `h_i`, the local minimum satisfies
`d_i≤h_i` and `d_i≤1+h_i/2`. Averaging gives `d_i≤1/2+3h_i/4`. For every
unit-ball direction, `(3/4)(|v_1|+|v_2|)≤sqrt(9/8)<27/25`. Multiplying by the
nonnegative weights and summing gives `D≤1`. Thus no choice or number of
linear directions can certify the two-bit optimum. Equivalently, averaging
the radius vectors of the two infeasible one-bit schedules gives `(3/4,3/4)`,
which satisfies every directional constraint at average cost one. This is
an integer relaxation obstruction, not a failure of the LP's numerical search.
Lean proves the universal bound in `two_channel_linear_certificate_le_one`.

For orthogonal generators and an offset orthogonal to them, square the error
before separating coordinates:

\[
 R(b)^2=\|r\|^2+\sum_i\|g_i\|^2 4^{-b_i},\qquad
 D_2(\lambda)=\sum_i\min_{k\ge0}(c_i k+\lambda\|g_i\|^2 4^{-k})
       -\lambda(\varepsilon^2-\|r\|^2).
\]

For `λ≥0` this is another valid lower bound. On the example, `λ=4/3` gives
`D_2=2084/1875>1`, so its ceiling proves the exact optimum. The local minima
are `4/3` at both zero and one bits. Lean verifies the resulting two-bit
lower bound in `two_channel_squared_certificate_cost_lower_bound`.
`orthogonal_lower_bound` computes this alternative with rational arithmetic
and rejects nonorthogonal inputs. The general solver/JSON certificate format
still uses the linear tests; its regression case deliberately checks that
the fallback integer search handles this gap. Automatic discovery and export
of structured quadratic certificates are future work.

This example and strengthening were derived here; priority relative to the
robust optimization and integer relaxation literature is unestablished.

## An unbounded loss from scalarizing the transient

**P-02.** For any integer `k≥0`, put `s=2^(-2k)`, `r=(1-s,0)`, use one
generator `g=(0,1)`, and set `ε=1`. The exact squared worst error is

\[
 R(b)^2=(1-s)^2+2^{-2b}.
\]

The least feasible precision is exactly `b=k`. At `b=k` the square is
`1-s+s²≤1`. At any `b<k`, `2^(-2b)≥4s`, so the square is at least
`1+2s+s²>1`. The scalar triangle bound requires `1-s+2^-b≤1`, whose least
feasible precision is `b=2k`. Thus its additive precision loss is unbounded
in fixed dimension with one scalar error channel. Lean proves the two exact
frontiers in `scalarization_precision_gap`, including the `k=0` endpoint.

This family can be realized by one inexact gradient step on
`f(x)=||x||²/4`, with step size one, starting point `(2(1-s),0)`, and error in
the second coordinate. The exact contraction factor is `1/2` and the objective
has condition number one. The phenomenon is the angle between a known
transient and an error, not ill-conditioning. It is a lower bound for a scalar
certificate of this prescribed update, not for arbitrary optimization methods.

## Reproducible small frontiers

All inputs and certificates are in
[`small_frontiers.json`](../../research/precision/results/small_frontiers.json).
Uniform bits are tuned with the exact geometric error, while the triangle
allocator distributes bits using its separable bound. The latter is optimal
for that bound at unit costs; its heterogeneous-cost version is a heuristic.

| Instance | Certified minimum | Best uniform schedule | Triangle allocator |
| --- | ---: | ---: | ---: |
| Aligned control | 11 | 12 | 11 |
| Two orthogonal modes | 3 | 4 | 4 |
| Four orthogonal modes | 8 | 8 | 12 |
| Oblique, heterogeneous costs | 17 | 21 | 19 |
| Six-step gradient, alternating channels | 19 | 30 | 24 |
| Six-step gradient, oblique channels | 28 | 30 | 29 |
| Six-step gradient, residual-only inputs | 26 | 36 | 29 |
| Orthogonal transient, `k=4` | 4 | 4 | 8 |
| Orthogonal transient, `k=8` | 8 | 8 | 16 |
| Orthogonal transient, `k=16` | 16 | 16 | 32 |

These are weighted bit units, with the same objective and accuracy target
within each row. No general statistical conclusion follows from ten designed
instances. Discovery and exact checking incur substantial overhead relative to
these tiny gradient recurrences. There is no comparison yet with state-of-the-art
mixed-precision implementations and no measured runtime or energy improvement.

The Lean development checks the mathematical certificate and obstruction, not
the Python interpreter, SciPy, the JSON parser, or a full floating-point
implementation. Python tests separately check random small optima against
enumeration, malformed and tampered witnesses, missing dual discovery, node
limits, zero generators, MAX-CUT embedding, and direct gradient trajectories.
