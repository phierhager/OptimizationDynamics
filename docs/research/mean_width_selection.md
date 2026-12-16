# Certified discrete selection under a planar tensor price

16 December 2026, cycle 16. Candidate composite result; external priority is
unresolved. Mean width, polygonal norm approximation, maximum closure,
threshold chains and max-flow weak duality are established ingredients.
The contribution investigated here is their explicit rational composition,
resource bounds, finite certificates and measured implementation for a
tractable tensor-price class.

## Model and primary-source connection

Fix a mandatory anchor a in the plane, optional rational sites x_1,...,x_n,
nonnegative rational rewards r_i, and a nonnegative rational multiplier λ.
Choose a subset S to minimize

\[
 F(S)=\lambda W(\{a\}\cup\{x_i:i\in S\})-\sum_{i\in S}r_i.
\]

EG Theorems 1.1 and 5.3 identify W exactly with the price of a shared binary
label at these sites; in the plane it is half the convex-hull perimeter.
This diagonal tensor has a succinct common-label description. An explicit
dense tensor array would have exponentially many coordinates. The formula
is forced for this class, so the general price-oracle issue of Theorem 6.1
does not enter this finite problem. Degenerate hulls are allowed: a singleton
has price zero and a segment has its length.
Coincident receiver sites are allowed: adding a local copy of the same label
does not change the price.

This optimizes a spectral price, with user-specified rewards. Attaining the
same physical communication cost requires an additional construction.
No such communication or industrial implementation is inferred here.

## An entirely rational second-order approximation

For integer N>=1, take the N points

\[
 v_i=\left(\frac{N^2-i^2}{N^2+i^2},\frac{2Ni}{N^2+i^2}\right),
 \quad i=0,...,N-1,
\]

and their rotations through the other three quadrants. They form an ordered,
centrally symmetric 4N-gon P_N on the unit circle. Set

\[
 c_N=\frac{2N^2}{2N^2+1},\qquad
 g_j=(v_{j+1}-v_j)/2,\quad j=0,...,2N-1.
\]

The polygon is the zonotope sum_j[-g_j,g_j]. Indeed the Minkowski sum has
the same ordered edges, and both centers are zero. Adjacent quarter-circle
vertices have facet distance squared

\[
 1-\frac{N^2}{(N^2+i^2)(N^2+(i+1)^2)}
 \ \ge\ \frac{N^2}{N^2+1}\ \ge\ c_N^2.
\]

The last comparison follows on clearing positive denominators; the difference
in the numerators is N^2. Consequently c_N B_2 is contained in P_N, which
is contained in B_2. No trigonometric approximation is used.

Define the rational directional price

\[
 w_N(A)=\sum_j\left(\max_{x\in A}g_j\cdot x-\min_{x\in A}g_j\cdot x\right).
\]

For a polygonal hull with edges e, its projection length in a direction g
is half the sum of |g dot e|. Thus

\[
 w_N(A)=\tfrac12\sum_e h_{P_N}(e),\qquad
 c_N W(A)\le w_N(A)\le W(A).
\]

The identity also holds for a segment counted twice. The exact reciprocal
excess is 1/c_N-1=1/(2N^2). This deterministic, uniform relative approximation
applies simultaneously to every subset of the input sites.

## Compact threshold chains

For each signed generator, list the positive projections relative to the
anchor in descending order h_1>=...>=h_k>0. Put h_(k+1)=0. Its contribution
is the maximum selected positive projection. Introduce threshold variables
y_j equal to the OR of the first j selection variables. The maximum is
sum_j(h_j-h_(j+1))y_j.

The ordinary membership representation imposes x_i=>y_j for every j>=i,
using k(k+1)/2 directed implication arcs. The chain representation instead
uses x_i=>y_i and y_j=>y_(j+1), using 2k-1 arcs. They represent exactly the
same function, including projection ties. This is classical nested-closure
compression, rather than a new max-flow algorithm.

Use a source-to-point arc of capacity r_i and threshold-to-sink arcs of
capacity λ(h_j-h_(j+1)). Every implication has capacity M=1+sum_i r_i.
For a selected set, its canonical source side has cut value
sum_i r_i+λw_N(S)-sum_(i in S)r_i. Any cut violating an implication costs
more than the empty cut, so an optimal cut obeys the implications.

Each point appears in at most one signed group per generator. If L is the
total number of positive projection levels, L<=2Nn. Both graphs have n+L+2
vertices and n+L finite penalty/reward arcs before removing zero thresholds.
The unpruned compact representation has at most n+3L arcs. The membership baseline
can have Theta(Nn^2) arcs. Both use the same max-flow backend.

## Two exact error budgets

Floor every capacity to a multiple of 2^-p and compute an integer max flow.
Both implementations eliminate thresholds whose rounded penalty is zero,
including exact projection ties. For each retained threshold, the membership
baseline connects its entire prefix. The chain version connects each point
to its first retained containing threshold and links consecutive retained
thresholds. This common pruning preserves the same rounded set function.
Because floor(M 2^p)>sum_i floor(r_i 2^p), an optimal rounded cut still
obeys all implications. Let f be the rounded flow value divided by 2^p,
let B=sum_i r_i, and let S be its source-reachable point set.

The flow remains feasible for the retained exact rational capacities.
Their canonical cut omits some nonnegative penalties, so its value is at
most B+F_N(S), where F_N uses the full directional price. Classical weak
duality therefore gives the lower bound ell=f-B for every discrete selection.
For the returned set, use the rational upper bound

\[
 u=\lambda w_N(S)/c_N-\sum_{i\in S}r_i.
\]

Its width splits exactly into

\[
 u-\ell=\underbrace{\lambda w_N(S)-\sum_{i\in S}r_i-\ell}_{\text{capacity rounding/dual gap}}
 +\underbrace{\lambda w_N(S)/(2N^2)}_{\text{geometric gap}}.
\]

An independently checked feasible flow suffices for this certificate.
The checker does not trust native max-flow optimality. If u-ell<=epsilon,
then the returned set is epsilon-optimal for the true Euclidean price,
and [ell,u] also encloses its globally optimal objective value.

For a maximum rounded flow the first gap is at most (n+L)2^-p: compare its
cut with the exact canonical cut for the same selected set, and charge
less than one quantum for each finite cut arc. If every site lies in the
anchor-centered square [-R,R]^2, monotonicity and the square perimeter give
W<=4R. The geometric gap is therefore at most 2λR/N^2. Sufficient choices are

\[
 N^2\ge4\lambda R/\epsilon,\qquad
 2^p\ge2(n+L)/\epsilon.
\]

The final compact graph has O(n max(1,sqrt(λR/epsilon))) arcs, with capacity
precision O(log(nN/epsilon)) plus the magnitude/input-bit costs. These are
graph size and precision bounds, not a linear-time max-flow claim. Rational
construction and summation also have bit costs; expanded denominators can
grow with N. No unit-cost arbitrary-precision runtime is assumed.

The adaptive implementation starts at N=1,p=8. If its exact interval is too
wide, it adds four capacity bits when the dual gap is larger, otherwise it
doubles N. Once either gap is <=epsilon/2 and the total is still too large,
the other gap is larger, so the algorithm refines the other resource. The
above sufficient budgets imply termination in the abstract unbounded model.
All attempts are charged in the benchmark. The implementation exposes finite
limits N<=256, p<=128 and at most 4096 sites.

Within positive directional sums chosen uniformly for all planar inputs,
the resolution order cannot be improved: a zonotope with m generators has
at most 2m vertices. Some gap between adjacent vertex directions is at least
π/m. At its angular midpoint every vertex has projection at most cos(π/(2m))
when the circumradius is at most one, bounding the inradius by the same value.
Thus uniform relative distortion requires m=Omega(delta^-1/2), matching
this construction's order. This is classical circle-approximation geometry.
It is not a lower bound for input-dependent directions or all selection
algorithms; a finite input can admit a more economical special representation.

### A matching capacity-precision obstruction

The n+L rounding budget also has the correct order within this certificate
representation. Put m=2N and a_j=-(g_j)_x. These m positive rationals are
less than one and sum to one. Let D be a common positive denominator, so
D a_j are positive integers and D>=m. With quantum Q=2^-p, put the n sites
at x_i=(i(D-1)Q,0), i=1,...,n, and give every site reward (D-m+1)Q.

All sites lie on one ray, so the true and directional prices of a prefix
are both k(D-1)Q. Its rounded directional penalty is instead k(D-m)Q,
because floor((D-1)a_j)=D a_j-1. Thus the rounded objective uniquely selects
all n points, while the true objective is minimized by the empty set when
N>=2. Its returned true error is n(m-2)Q; its exact dual gap is n(m-1)Q.
The latter is n(2N-1)2^-p, compared with the upper budget n(2N+1)2^-p.
This attains the cut-arc rounding order even though directional geometry
is exact on the collinear instance. N=1 still attains the stated dual gap.

Consequently a uniform width guarantee for this floored-capacity scheme
needs p>=log_2(n(2N-1)/epsilon) on this family. The construction's coordinate
and reward bit heights include log D and p; they are part of the input cost.
This is not a precision lower bound for exact rational flows, alternative
rounding rules, or all optimization algorithms.

## Important model distinctions and counterexamples

Unanchored W is not submodular with W(empty)=0: two singleton prices vanish
but their union can have positive price. The mandatory anchor makes every
directional contribution a maximum over positive projections, repairing this
issue. EG Proposition 5.2 explicitly states intersecting-set submodularity.

The primary Atanassov–Morin–Wuhrer manuscript *Removing Outliers to Minimize
Area and Perimeter* studies exact fixed-cardinality removal and supplies
algorithms for that model. The present reward objective does not replace it.
Take a=(0,0), x_1=(1,0), x_2=(7/25,24/25), and unit rewards. Both singleton
prices are one; their joint price is 8/5. For every real λ,

\[
 \min(0,(8/5)\lambda-2)<\lambda-1.
\]

No multiplier selects cardinality one. Solving this reward-penalized problem
does not solve all fixed-cardinality problems by scalarization.
The three price/receiver-count pairs (0,0), (1,1), (8/5,2) are all Pareto
efficient when price is minimized and receiver count is maximized. The middle
point is unsupported by every weighted scalarization above. Recovering a full
discrete accuracy–resource frontier therefore requires additional constrained
methods, even in this two-site example.

SciPy 1.17's native flow source casts capacities to ITYPE=np.int32. Supplying
an int64 array does not establish a 64-bit flow computation: a two-node
capacity 2^35 returned zero in the local probe. The implementation checks
capacity, total source flow and index ranges, and uses an exact integer
Edmonds–Karp fallback outside the native range. This records a representation
limit and validates a guard; it is not a claim that max-flow is new or that
the library's native integer representation has been changed.

## Verification and comparison contract

The standard-library checker imports no producer or optimizer. It checks unit
circle equations, global angular order, central symmetry and every facet's
rational inradius. It reconstructs projection groups, checks sparse flow
capacity/conservation, evaluates the returned set independently, and checks
the exact error decomposition and requested tolerance. Small-subset exhaustive
tests use an independently implemented convex hull and directed square-root
bounds for the actual Euclidean perimeter.

Lean checks finite flow/cut weak duality, the rational factor arithmetic,
the exact common-denominator partition rounding identity, the scalar
selection-certificate composition and the unsupported-cardinality
inequality. The polygon-to-zonotope identity, full graph encoding, resource
bound and Python programs have the written proofs and exact tests above;
they are not thereby entirely Lean formalized.

The predeclared benchmark has two synthetic cluster/outlier families at
n=48,192,512 and epsilon=1/32, with both graph representations and three
rotated fresh-process repetitions. Both methods must match selected sets,
objective bounds and refinement schedules. Both use the same zero-threshold
pruning and native flow kernel. Native imports, every adaptive
graph query, independent audit and certificate output are included in process
wall time. Dependency installation and Lean setup are separate. No comparison
with the exact fixed-cardinality literature, physical communication system or
state-of-the-art geometric selection implementation is claimed.

All 36 matched jobs passed. Median complete worker-query results are:

| Sites | Family | Chain seconds | Membership seconds | Chain / membership VmHWM bytes |
| ---: | --- | ---: | ---: | ---: |
| 48 | One cluster | 0.577210 | 0.624079 | 51,306,496 / 51,159,040 |
| 48 | Two clusters | 0.627225 | 0.649728 | 51,916,800 / 52,912,128 |
| 192 | One cluster | 0.732993 | 0.771555 | 51,580,928 / 57,974,784 |
| 192 | Two clusters | 0.731109 | 1.167195 | 54,108,160 / 76,660,736 |
| 512 | One cluster | 0.812127 | 1.271391 | 53,886,976 / 80,527,360 |
| 512 | Two clusters | 1.205405 | 2.812850 | 58,462,208 / 160,477,184 |

The largest case has 16,309 versus 504,429 final arcs, with the same 4,337
nodes. Its observed query speed ratio is 2.333531 and sampled peak RSS is
63.57 percent lower. Its complete proof payload grows from 123,763 to
146,844 bytes, an 18.65 percent increase. Every compact proof is larger,
and the first small case also has slightly higher sampled memory. Proof
payloads include inputs, polygon, flow and audit. No uniform resource
dominance follows. Three shared-host repetitions, no cache flush and no
confidence intervals limit the interpretation of the small timing gaps.
