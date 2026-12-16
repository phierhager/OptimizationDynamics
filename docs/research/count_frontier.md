# All receiver quotas under a planar tensor price

16 December 2026, cycle 17. Candidate certified composition; external priority
is open. Convex-polygon dynamic programming, Pareto label dominance,
mean-width stability and directed rounding are established tools. The
contribution investigated here is a count-preserving, precision-budgeted
composition with an independently checkable certificate for **every quota**.
It includes the unsupported cardinalities missed by cycle 16's multipliers.

## Contract and relevance

For a mandatory rational anchor a and n optional rational planar sites, let

\[
 V_k=\min_{|S|\ge k} W(\{a\}\cup\{x_i:i\in S\}),\quad k=0,\ldots,n.
\]

Here W is half the Euclidean convex-hull perimeter, including the segment
and singleton conventions. EG Theorems 1.1/5.3 identify it with the shared
binary-label tensor price. This is the same structured price class as in
[cycle 16](mean_width_selection.md), rather than a general tensor oracle or
an attained physical communication cost. Monotonicity of the true W implies
that V_k also equals the exact-k optimum, even with repeated sites.

The algorithm returns simultaneous rational intervals [l_k,u_k] containing
V_k, of width at most epsilon, and a compact policy returning exactly k
receiver indices with true price at most u_k. A polygon may serve several
quotas. It does not return all optimal receiver sets.

For anchor zero and sites (1,0),(7/25,24/25), the true prices at quotas
0,1,2 are 0,1,8/5. The middle point is Pareto optimal but no price multiplier
exposes it (F-43). The new routine certifies that middle value directly.
Unsupported points and the use of constrained labels to recover them are
classical multiobjective principles, not new phenomena.

## A count-preserving coordinate budget

Translate by the anchor and round each coordinate to its nearest multiple
of h=2^-b, with a fixed upward tie rule. Write q_i for a rounded site,
e_i=x_i-a-q_i for its error, and include e_0=0. Define

\[
 \delta=(\max_i e_{i,x}-\min_i e_{i,x})+
         (\max_i e_{i,y}-\min_i e_{i,y})\le 2h.
\]

**Uniform stability.** For every subset S, the absolute difference between
the original and rounded anchored prices is at most delta.

Proof: with E=conv{e_i}, the original hull is contained in the rounded hull
plus E, and the rounded hull is contained in the original hull plus -E.
Mean width is monotone, Minkowski additive and invariant under reflection.
Thus the difference in either direction is at most W(E). Enclosing E in
its axis-parallel bounding rectangle gives W(E)<=delta. This is also an
application of EG's established placement seminorm. The same error set
works for every subset and quota; no union bound or n multiplier appears.

Merge equal rounded sites, retain their **integer receiver multiplicities**
and original-index map, and keep the anchor cell even if its optional mass
is zero. Let m be the resulting number of cells including that cell. It is
incorrect to discard multiplicities when solving a receiver-count problem.

The constant 2h in this uniform displacement bound is sharp. Put four
sites at (+/-(h/2-eta),+/-(h/2-eta)), with 0<eta<h/2, around anchor zero.
All round to zero. At quota four the original square has price
2h-4eta=delta and the rounded price is zero. Letting eta decrease proves
sharpness. This is a limit of this rounding representation, not a lower
bound for all optimization algorithms or for schemes retaining more data.

## Convex-path recurrence for all counts

Sort grid sites lexicographically. Every nondegenerate convex hull has a
unique lexicographic root p no later than the anchor cell, even when the
anchor is strictly interior. Sites after p lie in a right half-plane and
have an exact angular order about p; equal directions are ordered by radius.

For a fixed p, a state is its last two hull vertices (u,v). A path starts
with a triangle p,u,v of positive orientation. It can append a later w
exactly when both orientations (p,v,w) and (u,v,w) are strictly positive.
Angular order makes the closed chain simple. These strict turns and the
positive first/last turns at p give a strictly convex polygon. Conversely,
the canonical counterclockwise hull of every noncollinear subset satisfies
these tests. This is a classical convex-polygon dynamic program; singleton
and segment hulls are enumerated separately.

A label is (c,t,d): enclosed optional count c, anchor membership bit t and
open-path lower-unit edge sum d. Initially count the closed segment [p,u].
Adding v counts the half-open triangle

\[
 [p,u,v]^*=\{z:\det(u-p,z-p)>0,\ \det(v-u,z-u)\ge0,
                          \ \det(p-v,z-v)\ge0\}.
\]

Successive fan shells are disjoint: the old radial boundary is excluded
and the new boundary is included. Together with the first segment they
cover the polygon, including all input sites on its boundary. Their counts
therefore add exactly, including cell multiplicities. The anchor bit is
updated by OR. Closing the path adds the last edge to p.

At one geometric state, label (c',t',d') can replace (c,t,d) when c'>=c,
t'>=t and d'<=d. Every legal continuation has the same disjoint shell,
anchor update and edge cost for both labels. These updates preserve the
three dominance inequalities. Terminal eligibility for every threshold
k is preserved as well. An all-count-label implementation and a Pareto
implementation use this identical recurrence; only this pruning differs.

The producer precomputes strict/closed half-plane bit masks. Binary planes
of the cell weights allow exact weighted counts using integer popcounts.
These are ordinary bit-parallel techniques. The independent checker uses
direct orientation predicates and cached triangle counts instead.

## Edge precision and certificate theorem

Choose p>=b. If two integer grid vertices have squared distance D, store

\[
 L_{uv}=\left\lfloor\sqrt{D\,2^{2(p-b)}}\right\rfloor.
\]

The checker verifies L^2<=D 2^{2(p-b)}<(L+1)^2 using integer squares. Thus
L 2^-p is a lower length with error less than 2^-p, without trusting a
floating-point norm or the producer's square-root routine. A canonical
polygon has at most m edges, counting a segment twice. Its half perimeter
exceeds its lower-unit value by at most gamma=m 2^-p/2.

Let G_k be the smallest lower-unit perimeter among all canonical grid hulls
containing the anchor and at least k receiver mass, divided by 2^(p+1).
The dynamic program computes all G_k together. Each distinct terminal
count/cost breakpoint stores a polygon witness. Then

\[
 \boxed{\max(0,G_k-\delta)\ \le V_k\ \le G_k+\gamma+\delta.}
\]

For the lower inequality take any original feasible set. Its rounded hull
is enumerated, its true rounded W is at least its floored edge sum, and
coordinate stability costs at most delta. For the upper inequality use the
witness polygon, choose any k original receivers whose cells lie inside
it, and use monotonicity of the **true rounded mean width** followed by
the edge margin and coordinate stability. The returned indices need not
include all polygon vertices. Their rounded hull is contained in it.

Therefore 2delta+gamma<=epsilon proves all intervals and every returned
quota policy epsilon optimal simultaneously. The implementation takes the
first b with 4delta<=epsilon and the first p>=b with gamma<=epsilon-2delta.
Thus coordinate error uses at most half of the total width budget, leaving
at least half for edge error. In the uncapped mathematical algorithm,
b<=max(0,ceil(log2(8/epsilon))) and
p<=max(b,ceil(log2(m/epsilon))).
Termination follows by dyadic refinement. For example, h<=epsilon/8 and
gamma<=epsilon/2 always suffice (with b>=0). Fractional coordinate/edge
bits are O(log_+(1/epsilon)) and O(log_+(m/epsilon)), respectively, in
addition to coordinate magnitude and rational input-bit costs.

**Precision cancellation (F-45).** The initial first-acceptable-grid rule
only required 2delta<epsilon. At epsilon=1/16, take anchor zero and sites
(1/32-2^-K,0),(1,0), K>=7. At b=0, delta=1/32-2^-K and m=2. The remaining
edge budget is 2^(1-K), so gamma=2^-p requires p>=K-1. The initial prototype
therefore rejects K=140 at its 128-bit cap. The balanced rule first accepts
b=5, where delta=2^-K and m=3, then accepts p=5 since gamma=3/64. This is
an unbounded edge-precision separation within these two planning rules at
fixed accuracy and two receivers. Reading/retaining the rational input and
exact displacement endpoints still incurs K-scale bits. It is not a bound
on total numerical precision for all algorithms. Both rules' accepted
certificates are valid; the failure is unnecessary internal edge precision.

**Precision pitfall (F-44).** Floored lengths need not be a metric. At
unit edge precision, points (0,0),(2,3),(10,10) give edge lower lengths
3,10,14, so 14>3+10. The outer triangle has lower-unit perimeter 27 while
the contained endpoint segment has perimeter 28. Consequently the argument
does not assume monotonicity under hull inclusion for the floored price,
or infer exact-k equivalence for it. All thresholds are solved with the
at-least-k contract. The true-price monotonicity used above is unaffected.

## Independent lower certificates

Every root/state records its retained (count,anchor,cost) labels. A checker
does not rerun the optimization or require these labels to be attainable:

1. Every initial triangle label must be dominated by a recorded label at
   that state.
2. Every legal successor of every recorded label must be dominated by a
   label at the successor state.
3. The lower envelope of all eligible recorded terminals and the explicitly
   checked singleton/segments must equal the reported terminal frontier.
4. Each reported upper polygon must independently be a canonical convex
   hull containing the anchor and sufficient receiver mass, with floored
   perimeter at most its reported cost.

Induction along the finite angular DAG gives a dominating recorded label
for every actual convex path. Dominance preserves terminal acceptance and
decreases cost, proving the lower bound. Spurious labels could weaken this
bound, but cannot invalidate it; actual polygons separately establish upper
bounds. Both parts and the precision margins are necessary. Missing roots,
states or transitions cannot be hidden by plausible upper witnesses.

`Complexity/Certificates/Dominance.lean` proves this generic reachable-cover
induction, its terminal lower-bound corollary, and monotonicity of the
count/anchor/cost update, reusing Mathlib's `Relation.ReflTransGen`.
`Geometry/MeanWidth/CoordinateBudget.lean` proves generic additive
certificate composition and interval width. These are classical generic
lemmas, without original-convergence classification. The planar recurrence,
mean-width stability and Python checker are **not entirely Lean formalized**.

## Resource bounds and actual scope

There are O(m^3) root/last-pair states, at most 2(n+1) exact count/anchor
labels per state, and O(m) successors. Hence O(m^4 n) label relaxations
and O(m^3 n) retained certificate triples suffice without any helpful
dominance. Label pruning adds sorting costs O(m^3 n log(n+1)). These count
arithmetic operations, not constant-cost arbitrary-precision computation.
The current Python implementation copies vertex tuples when updating path
witnesses; its conservative bound includes another factor m for that work.
No O(m^4 n) bit-time claim is made for this implementation.

There is also a precision-dependent bound for the Pareto variant. Let B be
the sum of the x/y spans of the entire rounded cloud in original units,
and let C=2B 2^p, an integer because p>=b. Every represented open convex
path has nonnegative lower-unit cost at most C: close it to its convex
hull, use true-perimeter monotonicity in the bounding rectangle, then
drop the nonnegative closing edge. For each anchor bit, retained costs
are distinct integers in [0,C], by the strict-cost Pareto scan. Hence with
L=min(n+1,C+1) there are at most 2L retained labels per state, O(m^3 L)
certificate triples, O(m^4 L) successor relaxations and at most L terminal
breakpoints. This is classical bounded-integer-cost counting, applied to
the explicit precision budget, rather than a new multiobjective principle.

Unpruned pending tables can collect labels from up to m predecessors, so
set K'=min(2(n+1),1+2mL). Their sorting costs O(m^3 K' log(K'+1)); pending
path tuples can occupy O(m^3 K') words. It would be incorrect to infer the
smaller retained-certificate bound for the entire Python working memory.
For epsilon<=1 the balanced rule gives 2^p=O(m/epsilon), yielding
L=O(min(n+1,1+B m/epsilon)). Input storage and arithmetic on receiver-count
and rational-coordinate bits remain charged separately.

Precomputing orientation masks takes O(m^3) exact geometric predicates.
Weighted mask counts use O(log(n+1)) popcounts on m-bit words. The direct
independent checker may take O(m^4) geometric work, plus transition-cover
queries in O(m^4 n log(n+1)). Stored all-root certificates and path tuples
give an O(m^3 n) word-memory bound, rather than an O(m^2 n) claim. Coordinate
and cost bit lengths, Python object costs and the input/index map are extra.

For sites in an anchor-centered square [-R,R]^2, uniform h rounding yields
m<=min(n+1,(2R/h+3)^2). On tightly grouped inputs this can reduce the geometric
state space while preserving counts. No measured comparison with an
uncoarsened solver or unrestricted coreset lower bound is claimed. In the
worst case there are n+1 distinct quota values even on a ray, so a full
frontier output need not have constant size.

The finite prototype caps n at 4096, m at 64, b at 32 and p at 128, and
rejects inputs beyond them explicitly. These caps are not mathematical
complexity theorems. `query.select` recovers exactly k original indices
from an audited polygon policy; the benchmark includes construction/output
of that policy, not evaluating every subsequent user query.

## Literature and measurement boundary

The primary AMW author TeX describes exact fixed-cardinality outlier removal
and quotes earlier minimum-perimeter k-cluster algorithms of Dobkin,
Drysdale and Guibas, and Aggarwal, Imai, Katoh and Suri. Selected recursive
and combining-subproblem sections were additionally read in this cycle.
Those works predate this project. Their full original algorithms have not
been ported or independently benchmarked here; their publication metadata
and sharper running times cannot be replaced by a claim of a new polygon DP.
Martins' multicriteria label-setting work is a further classical precedent;
only pinned secondary teaching/bibliographic material was retrieved.

The saved experiment compares our two implementations on identical rounded
instances, precision and simultaneous intervals. It measures the cost of
dominance within this certified implementation, rather than beating the
published state of the art. All sparse-cloud regressions are retained.
The [validation record](VALIDATION_CYCLE17.md) provides the complete ledger,
source bindings, proof scope and compatibility pin. Energy, physical network
communication and industrial application performance were not measured.
