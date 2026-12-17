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

Cancellation recognizes identical squared-length signatures. It does not
automatically prove identities such as sqrt(8)=2sqrt(2). Different signatures
can therefore keep a true tie unresolved indefinitely; the accuracy fallback
is essential. A positive final optimality gap alone does not exclude such
internal ties and does not establish an exact-stopping bound for this policy.
Root magnitudes, input processing and numerical output still depend on
their complete integer sizes.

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
at the fallback cap, and forged paths/counters. No performance conclusion
follows from these feasibility checks.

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
and three robust onefold initializations. Sources and cohort must be
committed before complete-worker measurement. Retained labels, screening
comparisons, all replay passes, signed-sum bit bounds, proof bytes,
numerical output and sampled executable memory are separate resources.
Published geometric and filtered-arithmetic baselines remain needed before
a state-of-the-art claim.

    python -m unittest discover -s research/spectral_precision -p 'test_robust_precision.py' -v
