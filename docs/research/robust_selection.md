# True-cost onefold covers for planar quota optimization

The [twofold study](selection_precision.md) retains competitors to obtain a
global rounded runner-up lower bound. A different certificate checks the
true cost of every local pruning step. It propagates one path per retained
state/count rather than a pair, and can prove an optimum without proving
uniqueness. Classical dynamic programming, interval arithmetic and common-term
cancellation are the ingredients; mathematical priority of this specialized
all-quota composition remains unassessed.

## Certificate and guarantee

Fix the integer normalized sites, their projection order and p. For each
positive squared length q let w_q=floor(2^p sqrt(q)), and let e_q be zero
when the root is exact and one otherwise. Every directed edge lies between
w_q and w_q+e_q in these units. A path has a literal canonical vertex
sequence, receiver mass, anchor eligibility and an attained rounded cost.

For every incoming path a at a geometric state, the checker requires either
literal retention or a retained path b with no smaller receiver mass,
preserved anchor eligibility and trueCost(b)<=trueCost(a). The cheap test
uses the lower rounded cost of a and the rounded cost plus edge count of b.
When that fails, form the difference of their squared-length multisets.
After cancelling equal terms, write the remaining integer coefficients c_q.
The integer lower bound is

\[
 L=\sum_{c_q\ge0}c_q w_q+
   \sum_{c_q<0}c_q(w_q+e_q).
\]

Then 2^p(trueCost(a)-trueCost(b))>=L. Thus L>=0 certifies domination,
including equality when all terms cancel. This is ordinary signed interval
evaluation; it does not solve unrestricted algebraic comparison.

If the marginal bound is inconclusive, the filter also checks proportional
roots without factoring. A positive integer identity q*r=k² proves
r*sqrt(q)=k*sqrt(r). Terms assigned to the same representative r therefore
have a shared denominator; their integer numerators can cancel exactly.
No approximate equality test is used. The producer tests whether q*r is
a square. The independent checker computes a gcd and verifies two reduced
square identities instead.

The existing dominating-label simulation applies to this true-cost order:
extensions add an identical edge and preserve the relation. The checker
also verifies every retained path's geometric attainment, count, anchor
flag and rounded cost. After local covers succeed, it checks that the
chosen quota witness has no greater true cost than every eligible retained
terminal. Composition therefore certifies an optimal witness for each
successful quota. Distinct equal-cost optima are allowed.

The independent checker imports no producer module. It uses the existing
independent geometry and compact-cost reconstruction, reconstructs all
incoming chains, and evaluates its own signed bounds. The producer uses
the producer's geometry and a separate screening implementation to choose
when to refine. Both computations are part of complete execution.
The reusable Lean dominance theorem supplies the order-theoretic step;
the complete planar enumeration and Python program are not Lean verified.

The permanent formal interfaces are:

| Guarantee | Permanent ID | Assessment |
| --- | --- | --- |
| Signed finite-sum lower bound | ODR-698a349c4f4f543e846b5f10c923c6f8 | Classical; originality not claimed |
| Nonnegative true difference from a signed certificate | ODR-f70b271bfc945ce28214b155597be28b | Classical; originality not claimed |
| Strict finite fractional-part endpoint | ODR-af65f1e42e635d8481c140c5d60b8505 | Classical; originality not claimed |
| First half-open dyadic gap for the two irrational runners | ODR-10f956d6559a5734a48eb9beaf8112f8 | Exact scoped characterization; priority unassessed, confidence low |
| Proportional roots from checked square products | ODR-635afc836530538dab403195059ee7d0 | Classical; originality not claimed |

## Accuracy fallback and limits

The producer begins at zero bits, eight bits, or the existing intrinsic
60-bit DP cost allocation, then doubles precision on failure. It stops
at the same absolute-accuracy cap as the uniform normalized control.
At that cap the original rounded certificate remains valid even if
true-cost domination is unresolved. Selection error, numerical evaluation
and the ordinary dyadic output grid retain their separate budgets.
Every solve, screening pass, root and signature cache remains charged.
The executable retains the previous limits of 64 distinct sites, 4,096
receivers and 16,384 fractional bits; requests beyond them are rejected.

Only an exact-edge witness or independently successful true-cost covers
receive an exact-selection status. A failed cover cannot be promoted by
its coarse cost, a timing result or a matched output on another input.
The local certificate is conservative: a failed pruning comparison can
block exact certification even for quotas that do not need that comparison.

Exact cancellation handles both identical signatures and checked proportional
roots such as sqrt(8)=2sqrt(2). A root class is used only after its integer
identity has been verified. Distinct values can still require substantial
comparison precision; the accuracy fallback remains essential. A general
worst-case algebraic separation bound and resource-optimal exact-stopping
theory are not established here. Root magnitudes, input processing and
numerical output still depend on their complete integer sizes.

With M encountered positive radicands, each new radicand tests at most the
previous representatives. Thus a screening attempt uses at most M(M-1)/2
class-pair tests, one extra producer root and two independent-checker roots
per pair, plus the checker's gcd. For maximal squared norm N, product-root
arguments have at most twice N's bit length, and signed class numerators
have magnitude at most 2mN. Caches currently restart on refinement;
all repeated work and its precision bounds remain charged.

The half-open twofold control uses the stronger C_1+I_1<=C_2 test when
I_1>0. Its first true cost is strictly below C_1+I_1. This bypasses the
Pell closed-endpoint obstruction and prevents attributing that elementary
boundary improvement to onefold propagation. The stricter earlier policy
and all its historical measurements remain unchanged.

## Falsifiable tests and prospective comparison

Independent exhaustive subsets check rational clouds, duplicates and
collinear inputs. Other tests retain failed local comparisons at p=8,
successful p=12 covers on the unscaled 32-site fixture, exact square ties
by cancellation, Pell selection at zero bits, inaccurate exactness claims
at the fallback cap, proportional-root certificates and forged paths/counters. No performance conclusion
follows from these feasibility checks.

A proportional-root control uses receivers (1,1), (3,-1), (2,-2), three
copies of (3,3), and (101,0), with mandatory anchor zero. At quota three,
avoiding the last two locations forces the rectangle with perimeter
2sqrt(2)+2sqrt(8)=6sqrt(2). Any hull containing (3,3) has perimeter at
least 2sqrt(18)=6sqrt(2), attained by its segment. Any hull containing
(101,0) costs at least 202 in full-perimeter units. Thus both displayed
hulls are optimal. The content is one because the anchored squared norms
2 and 10201 are coprime; a common Gaussian factor cannot remove this tie.
Identical-signature cancellation alone certifies only seven of eight
quotas at the accuracy cap. Checked proportionality resolves the missing
quota. The original filter and its limitation remain in Git history;
the test checks both the marginal-bound failure and the stronger certificate.

A stronger near-tie control has anchor zero and sites (x,1),(x,2), x=2^H.
For p<H their two floor roots are both x*2^p, so even half-open independent
edge intervals overlap. At p=H their floor roots become x² and x²+1.
The first half-open endpoint gap therefore occurs at H bits. The triangle
is included in the executable quota check. This is a limitation of the
independent root-interval certificate: squared-norm comparison orders
the singleton distances immediately. No unrestricted precision lower
bound is asserted.

The planned comparison retains the direct physical matrix-reuse control,
uniform onefold precision, strict and half-open twofold word allocation,
and three robust onefold initializations on ten inputs. Sources and cohort must be
committed before complete-worker measurement. Retained labels, screening
comparisons, all replay passes, signed-sum bit bounds, proof bytes,
numerical output and sampled executable memory are separate resources.
Published geometric and filtered-arithmetic baselines remain needed before
a state-of-the-art claim.

    python -m unittest discover -s research/spectral_precision -p 'test_robust_precision.py' -v
