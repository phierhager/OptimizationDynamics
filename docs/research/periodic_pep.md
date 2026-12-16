# Parity limits for one fixed scalar: periodic probing and geometric noise

16 December 2026, cycles 12–14. **Locally derived candidate results, external
priority unresolved.** The lower bound now has a complete actual-path Lean
proof for every real scalar and positive constant rate. The upper bound and
parity limits still have written proofs in their full measure-level form.
Cycle 14 [sharpens and verifies the operational finite-law upper](geometric_pep.md)
by a complete Bellman argument; this note's original entropy/potential proof
remains written mathematics. Finite certificates here use the existing
generic rational verifier. Bellman induction, geometric memorylessness,
potential arguments and exact geometric sampling are established tools.

## The restricted game and the result

Use the scalar endpoint game of causal_pep.md. Normalize the positive
constant rate. A fixed private integer cell K determines the action:
left exactly when K<=s, where s is the cumulative right loss minus left
loss. Any real scalar has this integer cell, including upper-endpoint ties.
Each adversarial prediction is chosen before observing the current action;
its chosen action receives unit loss. The actual global comparator is
(T-|s_T|)/2. Let V_T be minimax expected external regret over scalar laws.

Write p=T mod 2, C_0=5/6, C_1=2/3, and

\[
       h_T=\max\{0,\lceil(T-4)/3\rceil\}
           =\max\{0,\lfloor(T-2)/3\rfloor\}.
\]

**Theorem.** For every integer T>=1,

\[
       T/2-C_p\ \le V_T\ \le T/2-C_p+2^{-h_T}.             \tag{1}
\]

In particular the even-horizon gap T/2-V_T tends to 5/6 and the odd-horizon
gap tends to 2/3. This resolves CPEP-C1 **at written-proof level**, with an
explicit exponentially converging sandwich. It does not give the exact
finite-horizon minimax value. The earlier entropy-capacity argument already
implied the coefficient 1/2; the new statements identify the constant gaps.

### Formal scope after cycle 13

Dynamics/OnlineLearning/PeriodicScalar.lean implements the public controller
without private scalar arguments. It proves exact executed trajectory forms,
the actual global-comparator identity and the affine reflection K -> 1-K.
A relative four-round phase and two known setup rounds after a first mistake
implement the absolute schedule below; phase_alignment proves their modular
equivalence. Terminal switch overshoots are part of the normal form.

LowerBound/OnlineLearning/PeriodicPerturbation.lean proves the weighted
inequality for every integer cell and horizon, then uses ceil(z/eta) to
cover every real z and positive eta, including atoms at ties. Its theorem
regret_lower_bound averages the four separately executed causal paths, each
with its own global comparator. finite_law_regret_lower_bound averages this
pointwise theorem over any finite simplex law. Neither theorem assumes a
trajectory formula or desired regret bound as a premise. The minimax
operator, arbitrary-law measure integration, geometric upper bound and
limiting sandwich are not thereby fully formalized.

The saved Lean execution export is independently replayed using the original
absolute clock and public lower/upper observations: 3,072 executions, 188,608
decisions, 20 horizons through 128. This also checks the original Python
policy's schedule without importing its actor. These finite checks supplement
the quantified Lean proof; they do not prove the entire Python program.

## Four public periodic policies give the lower bound

Draw a first prediction fairly. Independently draw mode m in {0,1}, with
probability 2/3 for m=p and 1/3 for the other mode. Observe the first action
only after charging the first prediction. Let c be the indicator that this
first prediction was wrong, and let side be the first observed action.

Before the first change from side, predict the opposite action precisely
on rounds t congruent to m+1+2c modulo four, with t=0 already handled.
Predict side on all other rounds. A first observed action change identifies
the integer cell, as in ScalarTracking. Then charge the actual action
predicted from that cell on every subsequent round. No prediction queries
the private scalar, cell or CDF. Each of the four policies has fixed mode
and initial prediction; all its later transitions use only public history.

The mixing probabilities matter jointly over time. An earlier mixture
with the same probe marginals but an always-flip branch fails at finite
horizons. It is not interchangeable with these balanced periodic policies.

### Complete trajectory normal form

Reflect the right-initial-action case so that the initial action is left.
Write the private cell K=-r, r>=0. In the reflected right case K=1+r.
Put w=r mod 2. Until the first action change, all observed actions are side.
The r-th new outward probe, starting with probe zero, changes the action.
Its round number is

\[
        \tau=2r+1+2c+(1-2m)w.                            \tag{2}
\]

To check (2), after a correct first prediction, mode zero probes depths
2j and 2j+1 at rounds 4j+1 and 4j+4; mode one uses 4j+1 and 4j+2.
A wrong first prediction adds two known-action rounds. Every other
pre-change observation is at an already known threshold. This proves the
normal form directly from the four-round prediction schedule.

If the change has not been observed by the horizon, the mistake count and
regret are

\[
 e_0=c+\lfloor(T+2-m-2c)/4\rfloor,\qquad
 R_T=\max\{T-2e_0,0\}\quad(T\le\tau).                   \tag{3}
\]

Once the switch has occurred, the total mistake count is

\[
 e_\infty=c+\lfloor(r+1-m)/2\rfloor+\mathbf1_{w\ne m}.
\]

The last term charges a switch predicted incorrectly. Define

\[
 H_0(r)=(r+w)/2,\qquad H_1(r)=(r-w+1)/2.
\]

These are half the absolute value of the cell endpoint with final parity p.
Greedy correct predictions remain on the cell's two endpoints. A wrong
switch prediction overshoots by one step, returning after the next round.
Consequently, exactly for T>tau,

\[
 R_T=T/2-e_\infty+H_p(r)
       +\mathbf1_{T=\tau+1,\ w\ne m}.                   \tag{4}
\]

The extra term accounts for the actual terminal comparator at a last-round
overshoot. Omitting it is an incorrect boundary calculation.

### Uniform weighted inequality, including every boundary

Weight each c by 1/2 and each mode as above. Write T=4q+v and r=2u+w.
If q-u>=2 all four paths have settled, and averaging (4) gives exactly
T/2-C_p. If q-u<=-1 all are before the switch. In the remaining two cases
substitute (2)-(4). The table gives the weighted regret minus (T/2-C_p),
using the lower value T-2e_0 in (3) when its maximum is needed.

| v | q-u<=-1, either w | q-u=0, w=0 | q-u=0, w=1 | q-u=1, w=0 | q-u=1, w=1 | q-u>=2 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 1/6 | 1/6 | 1/6 | 1/6 | 1/3 | 0 |
| 1 | 1/6 | 1/6 | 1/6 | 0 | 1/3 | 0 |
| 2 | 1/6 | 1/3 | 1/6 | 0 | 1/3 | 0 |
| 3 | 1/6 | 1/3 | 1/2 | 0 | 1/6 | 0 |

All entries are nonnegative, independent of q and u. They cover every
T>=1 and r>=0; the maximum in (3) can only increase the stated value.
Reflection covers the other initial side. Thus the four-policy average
has actual regret at least T/2-C_p **pointwise in K**, proving the lower
bound for every private law. Each execution uses its own comparator.

## One geometric law gives the upper bound

Use the horizon-independent law

\[
       \Pr(K=-r)=\Pr(K=1+r)=2^{-r-2},\qquad r\ge0.       \tag{5}
\]

This is also the integer comparison-cell law of a classical centered
Laplace variable Z with scale 1/log(2): its CDF at integer s is
2^(s-1) for s<=0 and 1-2^(-s-1) for s>=0. Subtracting consecutive CDF
values gives (5) for K=ceil(Z). Thus the integer implementation preserves
every action transcript of that continuous law in this unit-threshold
game. It does not assert equivalence for fractional threshold queries or
introduce a new distribution or general smoothing principle.

Let R=|K-1/2|-1/2 be the nonnegative integer depth. Then
Pr(R>=j)=2^-j. Before the first action change, the posterior is a geometric
tail. Each new outward unit-threshold query is a fair comparison, by
memorylessness. Queries at previously covered thresholds are determined
by the public history. After the first change, every comparison is known.
The first comparison is also fair. These facts hold for every deterministic
causal adversary; averaging then covers arbitrary independent adversary coins.

Let U count mistakes on comparisons not determined by the previous public
history, Q count mistakes on determined comparisons, and A indicate that
the cell is still unidentified after all T observations. At each new query,
expected mistake is 1/2 and the expected remaining identification budget
decreases by 1/2. Initially that budget is 3/2: half a first mistake and
one expected further mistake. Thus the exact finite-horizon identity is

\[
                         \mathbb E U+\Pr(A)=3/2.        \tag{6}
\]

No optional-stopping limit is used: induction over the finite T rounds
proves (6), including histories on which probing stops.

### The budget as classical Shannon information

This is an application of ordinary discrete entropy and its chain rule,
not a new entropy theorem or the cumulative paired entropy of ATG B.1.
For T>=1 let Y_T be the complete observed action history and N_T the number
of comparisons not determined by the previous public history. Fix the
adversary's independent coins C first. Losses and thresholds are functions
of these coins and earlier labels, so adding them reveals no further
information about K. Here the private variable is the discrete cell K.
The geometric mass and first moment sums give, in bits,

\[
 H(K)=\sum_{r\ge0}2^{-r-1}(r+2)=3,\qquad
 H(G)=\sum_{g\ge0}2^{-g-1}(g+1)=2,
\]

where G is the one-sided geometric tail with parameter 1/2.

On a history with no observed action change, the remaining depth is a
translated geometric variable with parameter 1/2 and entropy two bits.
Once an action changes, adjacent integer thresholds identify K exactly,
and the posterior entropy is zero. Consequently, with conditional entropy
averaged over histories and independent coins,

\[
 H(K\mid Y_T,C)=2\Pr(A),\qquad
 I(K;Y_T\mid C)=H(Y_T\mid C)=3-2\Pr(A)=\mathbb E N_T. \tag{6a}
\]

To obtain the last equality directly, each undetermined comparison is a
fair binary label; every other conditional label has entropy zero. Apply
the finite T-round entropy chain rule. Since predictions precede those
fair labels, E U=E N_T/2, recovering (6). T=0 is excluded: before the first
comparison the posterior still has entropy three, rather than two.

The trace auditor evaluates all observable histories exactly under the
capped comparison masses for 80 fixed periodic policies/horizons. It checks
dyadic leaf probabilities, H(Y_T)=E N_T and E N_T+2 Pr(A)=3, including
T=1 and horizons up to 128. The general causal statement above has a
written proof, not a Lean entropy formalization. N_T counts information
bearing observations. The current driver still queries every round; no
physical communication or runtime reduction follows from E N_T<=3.

**A latent-entropy counterexample (F-39).** The depth cap T-1 preserves
all T-round comparison histories, but changes the entropy of the private
seed to 3-2^(2-T). At T=1 the capped seed is uniform on {0,1}; the first
label identifies it, leaving zero posterior entropy. The infinite seed
has the same fair first label, but two bits of posterior entropy remain.
Thus finite comparison equivalence preserves observable information, not
private-seed or posterior entropy. In general their average posterior
entropies differ by 2^(2-T), since their history entropies agree. Applying
the infinite-law posterior formula directly to the capped latent variable
would be incorrect. This is a classical coarse-graining issue, and supplies
no arithmetic-height or shtuka lower bound.

Let a_p(K) be the cell endpoint in {K-1,K} having parity p, and put
H=|a_p(K)|/2. From the geometric parity probabilities 2/3 and 1/3,

\[
                  \mathbb E H=\begin{cases}2/3,&p=0,\\5/6,&p=1.\end{cases}
\]

Given the terminal public history define

\[
 D=|s_T|/2-\mathbb E[H\mid\text{history}]+\mathbf1_A.
\]

Since R_T-T/2=-(U+Q)+|s_T|/2, equation (6) gives

\[
             \mathbb E R_T-T/2=-C_p+\mathbb E(D-Q).      \tag{7}
\]

It remains to bound a concrete terminal residual, rather than to assume
that the adversary always charges a known action.

### Terminal residual bound

**Unidentified case.** Reflect so all observed actions are left. Write
the minimum observed threshold as -r. The conditional depth is r+G,
where G is geometric with mean one. Therefore the conditional mean of H
is r/2+c_p(r), with c_p(r) either 2/3 or 5/6. Let U+Q be the actual
mistake count. Then s_T=2(U+Q)-T, U<=r+1, r<=T-1, and s_T>=-r-1.

If s_T<=0, then D<=3/2-c_p(r)<=5/6. Positivity of D-Q forces Q=0,
and the position identity implies T<=3r+3. If s_T>=0, then

\[
 D-Q=U-T/2-r/2+1-c_p(r)
       \le(r-T)/2+2-c_p(r)\le5/6.
\]

Positivity in this case forces r>T-8/3, hence r>=(T-4)/3 for T>=1.
Thus in either case D-Q<=1, and positivity requires private depth
R>=r>=(T-4)/3.

**Identified case.** For one known K, greedy charged-action evolution is
F(s)=s+1 when s<K and F(s)=s-1 otherwise. On integers of a fixed parity,
F is nonexpansive: for x<=y, a crossing of K reduces their distance by
two; otherwise it preserves their distance. Each deliberately wrong known
prediction can move a path at most two further units from its greedy
counterpart. Hence it increases |s_T|/2 by at most one.

After the first switch the greedy path is in its cell immediately, or
after one additional round if the switch prediction was wrong. Let Q_b
and Q_a count known-comparison mistakes before and after identification.
Unless the switch is on the last round, D<=Q_a, so D-Q<=0. At a last-round
switch D<=1; positivity of D-Q forces Q_b=0. If the private depth is r,
the switching query is at signed distance r+1. Before it there are at most
r+1 unknown mistakes. The walk identity therefore gives switch time
tau<=3r+3, hence T<=3r+4. Positivity again requires R=r>=(T-4)/3.

Combining both cases,

\[
             D-Q\le\mathbf1_{R\ge h_T}.
\]

Its expectation is at most 2^-h_T by (5). Substitution into (7) proves
the upper bound in (1). This argument charges deliberate known mistakes
and includes last-round overshoots; neither can be discarded silently.

## Why reweighting these four policies cannot give exact finite values

For T>=8, both central private depths r=0 and r=1 have settled in every
policy. Reflection lets any mixture over the four policies be symmetrized
without decreasing its worst private-cell payoff. Thus let x be the
probability of mode zero, with a fair first prediction. The central-depth
payoffs, directly from (4), are

\[
\begin{array}{c|cc}
 &r=0&r=1\\\hline
 T\text{ even}&T/2-3/2+x&T/2+1/2-2x\\
 T\text{ odd}&T/2-1+x&T/2-2x.
\end{array}
\]

Balancing the two affine constraints gives x=2/3 or 1/3 and maximum
worst-cell payoff T/2-C_p. The uniform lower proof shows that this upper
limit for the family is attained over **all** private cells. Changing only
these mixture weights therefore cannot improve its lower certificate.
At T=8 the full game has exact value 13/4>19/6, proving a strict gap for
this four-policy family. This is a restriction on these particular policies,
not on every adversary supported on four deterministic policies.

## Resources, certificates and scope

The lower controller uses a four-round phase, one initial action and the
identified integer cell, with O(log T) bits of public mutable state and
O(T log T) elementary integer bit work. Exact sampling of its initial
mode and fair prediction uses a constant expected number of bits, with
unbounded stopping depth. The finite distribution over policies has weights
1/3,1/3,1/6,1/6. No fixed bit cap is asserted.

The law (5) has a classical exact sampler: a fair side bit and a geometric
run of fair bits, with three expected bits in total. For a finite horizon,
capping the depth at T-1 gives the identical comparison-cell law with 2T
atoms, expected bits 3-2^(2-T), worst-case T bits and O(log T) integer
storage. These are source/model bounds, not a new geometric sampler or
measured energy result. They do not prove minimum entropy among all
near-minimax laws.

periodic_pep.py constructs the four deterministic causal trees, merges
their reach into generic dual flow, and uses the geometric cell law as
the primal proposal. It performs no LP solve. Generic Bellman evaluation
still checks the upper value exactly. The unchanged standard-library
verify_causal_pep.py checks causal flow and each private-cell payoff,
recomputes the actual-comparator upper bound, and verifies all dimensions.
Its generic LP-size fields describe an interoperable formulation; the
constructor does not allocate that matrix.

The output is an interval containing V_T, generally of positive width.
Any timing comparison with an exact LP must state the requested interval
accuracy and retain that the LP often provides the stronger exact value.

This theorem concerns one unchanged scalar over the whole horizon. Its
proof uses the actual global comparator's terminal imbalance. Its regret
bound cannot be summed over refresh blocks; it does not replace the
learner-loss bounds used for the earlier announced-block profile. Changing
rates, hidden refreshes, general tensor reductions and implicit exponential
expert sets remain outside these statements.

## Measured interval-computation tradeoff

The saved 27 fresh-process jobs all pass the generic mathematical verifier
and their predeclared interval-width contracts. Each setting has three
rotated repetitions, with imports, construction, independent audit,
serialization and parent capture included. The two LP configurations are
the successful strong baselines retained from cycle 11.

| T | requested width | explicit periodic | direct LP, 1e-9 | cumulative LP, 1e-7 |
| --- | ---: | ---: | ---: | ---: |
| 16 | 1/16 | 0.786 s | 1.120 s | 1.149 s |
| 24 | 1/128 | 0.961 s | 2.474 s | 3.434 s |
| 32 | 1/1024 | 1.270 s | 9.329 s | 14.391 s |

The explicit interval widths are 7/192,13/3072,5/6144 respectively. Both
LPs return exact values, of width zero; the explicit construction does
not replace their exact finite-horizon results. At T=32 it is 7.34 times
faster than the faster LP on the requested approximate-interval contract.

| T | explicit median VmHWM bytes | direct LP bytes | cumulative LP bytes |
| --- | ---: | ---: | ---: |
| 16 | 61599744 | 72556544 | 71172096 |
| 24 | 64987136 | 100724736 | 90263552 |
| 32 | 70242304 | 165986304 | 132472832 |

At T=32 the explicit constructor uses 57.7% less measured peak RSS than
the faster LP and 47.0% less than the smaller-memory LP. VmHWM is sampled
after proof serialization and includes native imported libraries. The
largest proof payloads are 32,687 versus 58,562 and 57,451 JSON bytes.

The new method has other costs: its T=32 certificate uses 33-bit maximum
rational denominators versus 21 and 22 bits, and 64 positive noise-cell
masses versus 22. These are certificate resources, not learner numerical
precision or maximum source bits. A nonzero interval is also a weaker
output. Thus this is a measured computation/memory gain at the stated
accuracy, not dominance across every resource or a general SOTA claim.
All six measured implementation hashes match the final sources. The
run uses a shared virtual host without isolation or confidence intervals;
no local proof builds or audits run concurrently with the timing jobs.
