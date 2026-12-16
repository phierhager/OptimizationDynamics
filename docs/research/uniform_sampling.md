# Exact uniform perturbations: accuracy, arithmetic and random bits

16 December 2026, cycle 10. Uniform smoothing, FTRL, cumulative quadratic
scores, isotonic regression and interval sampling are **established tools**.
The contribution here is a written general-grid composition, an exact
implementation and independent accuracy/resource audits. No priority claim
for those tools, unrestricted complexity improvement or tensor theorem is
made. The new finite causal lower-bound formalization is described in
[refresh bounds](perturbation_refresh.md).

## A different cumulative regularizer

Let ordered sites be x_0 < ... < x_(n-1), with positive gaps d_i, span S,
and prefix probabilities P_i = sum_(j<=i) p_j. Define

\[
 \Phi_U(p)=R\sum_{i=0}^{n-2} d_i(P_i^2-P_i),\qquad R>0.
\]

This is negative cumulative Gini dispersion:

\[
 -\Phi_U(p)/R=\sum_i d_iP_i(1-P_i)
                   ={1\over2}\mathbb E|X-X'|,
\]

for independent site-valued X,X' with law p. It is the entropy associated
with the classical continuous ranked probability score (CRPS), with the
negative-score convention. See SCORINGRULES-CRPS and GNEITING-RAFTERY in
[the bibliography](BIBLIOGRAPHY.md). The pinned library documentation states
both the integrated-CDF and energy forms; the original paper has not yet
been read. This identification precludes claiming a new entropy functional.

The conjugate on the simplex is

\[
 F_U(t)=\Phi_U^*(t)=
       \mathbb E_{U\sim{\rm Uniform}[-R,R]}\max_i(t_i+x_i U).       \tag{1}
\]

**Proof.** For any measurable action a(U) with distribution p,
x_(a(U)) = x_(n-1) - sum_i d_i 1_(a(U)<=i). Among events of probability
P_i, the lower interval of length 2 R P_i minimizes the integral of U.
Its expectation is -R P_i(1-P_i). Therefore
E[t_(a(U))+x_(a(U)) U] <= t.p - Phi_U(p). Conversely, the ordered
partition with cumulative interval lengths P_i realizes all these lower
events simultaneously, giving equality for that p. Maximizing over p, and
using the pointwise maximizing action for the other inequality, proves (1).
All integrands are bounded, there are finitely many actions, and ties
between distinct affine functions have measure zero.

The prox can equivalently be computed by weighted isotonic quadratic
regression: put r_i=(t_i-t_(i+1))/d_i, pool r_i to a nondecreasing sequence,
and clip (pooled_r_i+R)/(2R) to [0,1]. This is classical weighted PAVA;
the sampled implementation below instead maximizes integer affine scores.

The ATG collinear law in the earlier bridge is logistic and has cumulative
paired Shannon entropy. Equation (1) changes both the smoothing law and
the regularizer. No compatibility with arithmetic tensor prices or general
ATG certificate is inferred from this alternative optimization policy.

## General-grid spatial-energy bound

For any increment h, the constrained quadratic optimality condition gives

\[
 F_U(t+h)-F_U(t)-\nabla F_U(t)\cdot h
       \le \sum_i{(h_i-h_{i+1})^2\over4R d_i}.                    \tag{2}
\]

Indeed, write p and q for the two maximizing simplex points, and P,Q for
their prefixes. Quadratic expansion and first-order optimality imply
Phi_U(q) >= Phi_U(p)+t.(q-p)+R sum d_i(Q_i-P_i)^2, including boundary
optima. The conjugate gap is thus at most
sum (h_i-h_(i+1))(Q_i-P_i)-R sum d_i(Q_i-P_i)^2.
Complete each square and drop the feasible-set constraint to obtain (2).
The unique maximizing prefix vector and the continuous perturbation also
give the displayed gradient as the expected action distribution.

F_U(0)=RS/4 and F_U(t)>=max_i t_i: each vertex has Phi_U=0.
Apply (2) to t=-eta times the cumulative loss and h=-eta g_t. The usual
potential telescope proves

\[
 \mathbb E R_T\le {RS\over4\eta}
                 +{\eta\over4R}\sum_t
                    \mathcal E_x(g_t),\quad
 \mathcal E_x(g)=\sum_i{(g_{i+1}-g_i)^2\over d_i}.                 \tag{3}
\]

For oblivious losses, per-round marginals suffice, so both fresh and
one-time perturbations have this expected regret. For nonanticipating
adaptive losses the same argument needs independent current draws and
conditional expectations over the actual history. One-time reuse does not
satisfy that premise. No sum of block comparators occurs.

## Exact finite policy and its guarantee

For M=2^b use the uniform midpoint sites
z_j = R(2j+1-M)/M, j=0,...,M-1. Their CDF differs from the continuous
uniform CDF by at most 1/(2M), including atoms and endpoints. Classical
summation by parts transfers expected loss with additive error at most
V(g)/(2M), where V(g)=sum_i |g_(i+1)-g_i|. Thus

\[
 \mathbb E R_T\le {RS\over4\eta}
        +{\eta\over4R}\sum_t\mathcal E_x(g_t)
        +{1\over2M}\sum_t V(g_t).                               \tag{4}
\]

The benchmark uses R=S=1, equally spaced sites and unit-Lipschitz losses
g_(t,i)=integer_row_(t,i)/(scale*(n-1)). Then
E_x(g_t)<=1, V(g_t)<=1, so eta=1/sqrt(T) gives
sqrt(T)/2+T/(2M). The public executable rate is the next smaller dyadic
rate: eta=1/2^ceil(log_4 T). It needs O(log T) bits, depends only on T,
and gives at most 3 sqrt(T)/4+T/(2M). The actual data-dependent bound
in (4) is checked with rational arithmetic on each saved input.

For R=1 the exact CDF atom count at rational r is

\[
 K(r)=\min\{M,\max\{0,\lfloor(Mr+M+1)/2\rfloor\}\}.              \tag{5}
\]

The independent checker certifies this count by its adjacent midpoint
atoms; the implementation does not evaluate logarithms, exponentials or
an M-entry table. Scores are computed by clearing the rational rate and
dyadic-coordinate denominators. A global bound certifies every NumPy
int64 score; otherwise the actor uses Python integers. The verifier
uses separate exact all-action comparisons and checks the smallest-index
tie rule. Its general-grid expected-regret calculation uses an independently
checked lower hull and integrates all M atoms implicitly via (5).

Equations (1)–(4) are paper proofs, not new Lean theorems. Existing formal
CDF transfer is a scalar component, not a proof of this full program.

## Sampling only enough bits for a decision

The eager policy requests b bits every round. A one-time policy requests
one b-bit word and caches its integer score coefficients. The cell policy
reads an MSB-first fair-bit stream, starting at depth zero, and stops at
the first prefix whose two extreme finite quantiles have the same winning
action. Winners of affine scores with ordered slopes are monotone in the
scalar; these endpoints therefore certify every completion in the prefix.
At full depth there is one quantile. The checker also verifies that the
parent prefix was impure, so a valid but late certificate is rejected.

For a fixed state let K_1,...,K_s be the internal CDF counts separating
positive-probability action cells. At depth l, with width w=2^(b-l), the
number of ambiguous prefixes is

\[
 A_l=\#\{\lfloor K_i/w\rfloor:0<K_i<M,\ K_i\bmod w\ne0\}.
\]

Consequently, exact expected requested depth is

\[
 \mathbb E N=\sum_{l=0}^{b-1} {A_l\over2^l}.                    \tag{6}
\]

This is the tail-sum identity, not a new random-variate generation result.
It is the least possible stopping depth *for this fixed MSB interval
representation*: an impure prefix cannot yet determine the prescribed
finite policy. It does not assert entropy optimality among all sampling
trees, arithmetic samplers or randomness-recycling algorithms.

For two actions there is one cutoff K. Test whether the prefix lies
entirely below or above K using integers, without evaluating any score
vector. For 0<K<M let d=b-v_2(K). Equation (6) reduces to
E N = 2-2^(1-d)<2. If K is 0 or M it is zero. The binary and cell
implementations have identical paths on the same bit stream, while eager
draws need not. No saved action sequence is used to infer equality of
expected policies. The sub-2-bit guarantee concerns ideal fair bits;
the seeded PRNG generates 64-bit words and retains unused bits, with
at most 63 padding bits per trace.

## Benchmark contract

The saved artifact is produced by benchmark_uniform.py and audited by
verify_uniform.py using only the Python standard library. Six methods
run on the unchanged sixteen cycle-7 inputs, logistic rates and action
seeds: fresh eager/lazy MPFR logistic, one-time MPFR logistic, and uniform
eager/cell/one-time. Four extra binary cases add direct-count sampling.
The uniform rate uses the public horizon rule above. Logistic and uniform
are distinct policies and have separate expected-regret audits.

The binary fixtures have horizon 256, two action seeds, and either fixed
alternation or an independently seeded 16-level integer loss sequence.
Their logistic rate is twice the uniform horizon rate. Neither rate is
selected from measured runtime or test regret. These are synthetic inputs,
not independent application datasets.

Each method/case retains three rotated warm executions, three warm
actor-plus-trace-audit executions, and three complete fresh-process jobs.
The latter include staging, interpreter/imports, loss decoding, the actor,
independent trace and policy/resource verification, canonical proof JSON
serialization and hashing. The policy audit is method-specific; uniform
and logistic can have substantially different verification costs. Memory
is current-executable VmHWM after proof serialization, including native
allocations; inherited lifetime rusage is recorded separately.

Expected regret is exact for uniform and rationally enclosed for the
canonical logistic law. A no-worse-accuracy claim requires the uniform
value to be no larger than the **lower** logistic endpoint. Complete
process time and expected accuracy must both improve for a measured
two-resource Pareto improvement. Realized single-seed regret is additional
evidence, not a substitute for that comparison. Shared methods retain
their restricted oblivious expected-regret contract.

The host is virtualized without CPU isolation or confidence intervals.
Action packet sizes are identical at a fixed input; complete proof JSON
bytes are not network timing. RSS, computation, random bits and proof
representation are reported separately. No energy or industrial effect
is measured, and published librvg/randomness-recycling samplers and
state-of-the-art application learners remain comparison targets.

## Saved measurements

The artifact contains 20 inputs, 124 independently checked traces, 17,920
decisions and 372 complete fresh-process jobs. The source-case SHA-256 is
d46265c8cba4268aa57daa40d500f4df40cac21a5bce4b06128962d92a74683f;
seven implementation digests and raw repetitions are stored in the artifact.
The final timing run had no concurrent local proof builds or audits.

On the original sixteen cases, the uniform policy has **certified lower
expected regret on 13/16**. It is worse on one rough-Lipschitz input
(0.469575 versus 0.469066) and both tiny-amplitude quadratic inputs
(differences about 4.4e-10). These three remain in every timing summary.

The following are medians, over the sixteen inputs, of the ratio of
each baseline's three-run median to the corresponding uniform median.
Ratios above one favor uniform. They are paired observational ratios,
not confidence bounds.

| baseline / uniform variant | warm actor | actor + trace audit | complete job | complete-job wins | lower regret and complete-job time |
| --- | ---: | ---: | ---: | ---: | ---: |
| logistic eager / uniform eager | 23.27 | 12.81 | 3.60 | 16/16 | 13/16 |
| logistic lazy / uniform cell | 14.60 | 3.29 | 2.78 | 16/16 | 13/16 |
| logistic one-time / uniform one-time | 1.83 | 0.74 | 2.42 | 15/16 | 12/16 |

These are **two-resource** improvements where both inequalities hold,
not dominance of the full computation/communication/precision/memory/energy
frontier. One-time uniform's warm verified pipeline loses 15/16 comparisons,
despite its faster complete jobs. The median cold policy-audit phase falls
from about 0.60 s for one-time logistic to 0.073 s for one-time uniform;
that different verification burden is included, not attributed entirely
to online execution. The median ratio of complete proof JSON sizes is
1.84 for that pair. Native process RSS has a median ratio of 1.08 and
includes whole interpreters and libraries; it is not kernel-only memory.
Action packet lengths are unchanged and energy is not measured.

Within the uniform family, first-pure-prefix sampling reduces requested
bits from 1,536–6,144 to 93–1,553 on these traces, but **loses all sixteen
warm actor comparisons** with eager integer sampling. Its median actor
cost is about 4.49 times eager and its warm verified cost about 1.33
times eager. The complete-job median ratio is 1.014, with eight wins
and eight losses. Arithmetic savings therefore reverse the earlier
motivation for paying extra score work to avoid full quantile evaluation.

The binary count variant has exactly the same traces/actions as uniform
cell sampling and requests 390/379 bits on alternation and 506/489 bits
on the random grid. Their expected totals are exactly 376 and
130087/256 (about 508.15), respectively; every trace uses at most nine
bits for any round. Against cell sampling it improves warm actor and
verified-pipeline time on all four cases, with median factors 1.67 and
1.42, but complete jobs split two wins/two losses. Against eager uniform
it has no consistent timing advantage. Uniform expected regret is higher
than logistic on all four binary cases (4 versus 3.99480; 3.00500 versus
2.90428), so their cheaper arithmetic is not an accuracy-preserving
Pareto improvement over the logistic policy at these fixed rates.

The fixed 24-bit cap is inherited from the earlier canonical-policy
experiment, not optimized for the uniform law. In particular, if the
binary loss denominator is a and eta=1/q with a and q powers of two,
all reachable continuous-uniform action probabilities have denominator
dividing 2qa. Midpoint capacities M divisible by 2qa realize them exactly:
equation (5) rounds an integer plus 1/2 down to that integer. Thus a
smaller full-word baseline can have identical binary transition
probabilities, and first-pure-prefix sampling stops by log2(2qa).
The saved comparison retains the common cap; it does not establish that
24-bit eager uniform is a resource-optimal binary implementation.
An effective-cap sweep and an external exact Bernoulli sampler remain
required before making that stronger comparison.
