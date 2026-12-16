# Scalar perturbations, finite randomness, and an online workload

Cycle 4, 16 December 2026. This is the first application test of the
[collinear tensor-spectrum connection](ordered_prox.md). Its useful outcome
is a certified finite-randomness learner and a clearly scoped comparison;
it does not establish a general optimization or state-of-the-art improvement.

The application requests **one action per round**, not an entire probability
distribution. Sending the earlier rational CDF packet is therefore unnecessary.
All compared methods send the same size action transcript. This rejects a
communication-improvement claim for the earlier codec in this application.

## The scalar policy and its regret

Let `x_1<...<x_n`, with span `S`, and observe full loss vectors `g_t` after
choosing each action. Losses need not be convex in `x`. Define

\[
 E(g)=\sum_{i<n}\frac{(g_{i+1}-g_i)^2}{x_{i+1}-x_i},\qquad
 V(g)=\sum_{i<n}|g_{i+1}-g_i|.
\]

The exact CPE-FTRL distribution is also the law of

\[
 A_t=\operatorname{argmax}_i
 \left[-\eta\sum_{s<t}g_s(i)+x_i Z_t\right],
 \qquad \Pr(Z_t\le z)=\sigma(z).
\]

Use the lowest index on ties. The expected-max identity from ATG Appendix B
identifies this law with the gradient of the cumulative-entropy conjugate;
continuous logistic noise gives zero probability to a score crossing.
Only **one common scalar perturbation** is used. It is not independent
Gaussian or Gumbel noise on the actions.

The standard FTRL argument in the earlier note gives

\[
 \operatorname{Regret}^{\rm ideal}_T
 \le S\log 2/\eta+\eta\sum_tE(g_t)/8.
\]

Now replace logistic noise by a score-independent finite law `Q` whose CDF
and left limits differ from the logistic CDF by at most `D`.

**Policy transport proposition.** For every score vector and every loss `g`,
the expected loss of the finite policy differs from the ideal policy by at
most `D V(g)`.

**Proof.** The selected site is nondecreasing in the scalar perturbation.
Thus each cumulative action probability is a perturbation CDF at one of the
upper-envelope crossings, with the appropriate tie convention. Its error is
at most `D`, including either side of an atom. If `P_i,Q_i` are the action
CDFs, summation by parts gives

\[
 \sum_i g_i(p_i-q_i)
 =\sum_{i<n}(g_i-g_{i+1})(P_i-Q_i).
\]

The variation bound follows by the triangle inequality. Consequently

\[
 \boxed{\mathbb E\operatorname{Regret}_T
 \le S\log 2/\eta+\eta\sum_tE(g_t)/8+D\sum_t V(g_t).}
\]

For `L`-Lipschitz losses, `E(g_t)≤L²S` and `V(g_t)≤LS`. With
`η=sqrt(8 log 2)/(L sqrt T)`, this is
`LS sqrt(T log(2)/2)+LS T D`. Choosing `b=ceil(log₂(T)/2)+2` random bits per
round and the table below preserves `sqrt(T)` order independently of grid
size. The general bound is for nonanticipating losses and independent uniform
draws; if losses adapt to past actions, take expectations of its data-dependent
right side. The saved workloads are oblivious, allowing exact expectation
audits rather than Monte Carlo estimates.

These are written proofs. This cycle does **not** add a Lean formalization
of FTRL or the policy-transport proposition. Classical FPL, FTRL, one-dimensional
discrepancy, and chaining are established ingredients. Priority of this exact
spectral specialization and finite implementation remains unaudited.

## Nearly matching randomness and policy-error bounds

With `b` fair bits, a score-independent deterministic table has at most
`M=2^b` atoms. Every such law has an atom of mass at least `1/M`. A continuous
target CDF cannot be within less than half that jump on both sides, so

\[
 D\ge 1/(2M).
\]

This elementary discrepancy lower bound is sharp for exact midpoint quantiles.
For two actions at distance `S`, any threshold can be realized by a score
difference. Losses zero and `LS` then turn the CDF discrepancy into expected
loss error `LS D` in the supremum. Thus the bound also limits uniform policy
approximation by a **fixed perturbation law**. It is not a lower bound against
all online algorithms, history-dependent randomization, or arbitrary encodings.
An additional [adversarial regret theorem](finite_perturbation_lower_bound.md)
now strengthens this component argument: any fixed `M`-atom scalar-FPL law
has an oblivious loss sequence with expected regret at least `T/[4(M+2)]`.
Together with the upper bound, it matches the `T/M` dependence up to constants
within that class. Its proof is written, with exact adversarial replay;
Lean formalization and the external novelty audit remain pending.

The implementation takes midpoint probabilities `(j+1/2)/M`, encloses their
log odds using a rational atanh series, and rounds each perturbation to a
dyadic number. An independent exponential-series checker verifies the final
CDF directly, rather than trusting that logarithm implementation. It certifies

\[
 D\le\frac{129}{256M}
 =\frac{129}{128}\,\frac1{2M}.
\]

The guarantee is within **0.78125%** of the unavoidable discrepancy for this
class. For an ordered table `z_j`, it suffices to check
`σ(z_j)-j/M≤D` and `(j+1)/M-σ(z_j)≤D` for every atom. Monotonicity then bounds
the CDF everywhere, including tails and left limits. Rational sigmoid
enclosures from the earlier independent checker certify these inequalities.

The table generator uses
`log a=k log 2+2 atanh((a/2^k-1)/(a/2^k+1))`, with the reduced argument in
`[1,2)`. The positive atanh series has remainder at most
`2 y^(2N+1)/((2N+1)(1-y²))` for `0≤y≤1/3`. Setup cost and verification are
measured separately. The table is reusable across action grids and episodes
with the same bit budget; amortization is an assumption, not a free resource.

## Exact integer decisions and independent trajectory verification

The implementation uses the uniform grid `x_i=i/(n-1)` and losses in units
`1/(q(n-1))`, where `q=16` in the cohort. Let cumulative integer losses be
`C_i`, `η=a/2^d`, and the selected perturbation be `k/2^p`. With
`K=max(d,p)`, the actor maximizes the integer expression

\[
 -a2^{K-d} C_i + kq2^{K-p}i.
\]

The common positive denominator cancels. A checked bound prevents int64
overflow for **all** table entries, not only the drawn entry. There is no
exponential, sigmoid, PAVA, or rational arithmetic in the online action loop.
The loop reads the new full loss vector only after selecting the current action.

The independent standard-library verifier uses a different method: it builds
and checks the lower convex hull of cumulative integer losses, then walks its
exact rational crossing thresholds against all ordered perturbations. Chord
inequalities verify the envelope against every input action. This costs linear
work in actions plus atoms per round and verifies the entire finite policy,
including perturbations not drawn in the recorded transcript.
This is an arithmetic-operation count; growing integer and rational bit costs
remain separate resources. The checker verifies endpoint coverage, strict hull
slope order, and all chord inequalities explicitly.

For each oblivious input, the verifier computes expected cumulative loss over
**every** random state exactly. It also checks the realized choices, input
digest, 1-Lipschitz bounds, machine-integer safety, packet bytes, randomness
accounting, and the observed rational regret inequality using `log 2<7/10`.
It imports neither NumPy nor the actor. Verifying a trajectory inequality is
instance evidence; it does not replace the written general regret proof.
The Python program and its series routines are not formally verified.

The PRNG seed makes the single realized transcript reproducible. The
mathematical expectation assumes uniform independent draws; it is computed
from the full finite policy and is not estimated from that seeded transcript.

## Comparison protocol

The held-out cohort has 15 inputs: five loss families, each with 64, 256, and
1,024 actions, and horizon 256. Families are two phases of alternating linear
loss, a moving absolute loss, nonconvex two-well losses, and rough Lipschitz
random walks. Full integer loss bytes and hashes are retained. The second
alternating phase prevents a favorable initial FTL tie from hiding its
well-known linear-regret failure.

Compare the scalar learner with fine-grid Hedge, coarse-grid Hedge, balanced
hierarchical Hedge, and deterministic FTL. The coarse baseline keeps only its
coarse cumulative state. The tree baseline samples down a path and aggregates
child algorithm losses; rates scale inversely with node diameter. It has a
classical dimension-independent guarantee, so a `log n` Hedge comparison alone
cannot establish a new minimax order.

For completeness, each local two-expert tree regret is at most
`L diameter(node) sqrt(T log(2)/2)` at its theoretical rate. Along a comparator's
path, these regrets telescope. Uniform balanced-grid diameters sum to less
than `2S`, yielding `LS sqrt(2T log 2)` for ideal hierarchical Hedge. This is
ordinary hierarchical expert aggregation, not a new lower-bound or chaining
principle. Coarse Hedge also pays its spatial covering error. Neither baseline
is claimed to exhaust the state of the art.

Every stochastic implementation uses the same six-bit midpoint-uniform draws.
Three rate factors (`1/2,1,2`) are evaluated on a separate training seed;
the selected rate is fixed before the held-out input. Candidate scores,
selected factors, training time and training-input hashes are retained.
Baseline arithmetic is float64; its finite sampling policy is enumerated for
the reported expected loss, but its complete arithmetic is not certified.
The scalar actor and policy audit use integers/rationals.

There is a numerical pitfall: hierarchical path sampling and forming a flat
CDF need not agree at a finite midpoint. A regression example uses 256 leaves,
all node probabilities `1/2` except the root one ulp above `1/2`, and midpoint
`56.5/64`. The path returns action 226; flattening and cumulatively summing
returns 225. The baseline audit therefore enumerates its actual path arithmetic.
Replacing the executed sampler by an algebraically equivalent float routine
would have audited a different policy.

## Measurements, including failures to improve

All 15 scalar trajectories pass independent exact replay. Representative
held-out expected regrets are:

| Input | Scalar finite FPL | Fine Hedge | Coarse Hedge | Hierarchical Hedge | FTL |
| --- | ---: | ---: | ---: | ---: | ---: |
| Nonconvex wells, 256 actions | 2.3633 | 5.6996 | 5.5595 | 2.9071 | 0.6944 |
| Nonconvex wells, 1,024 actions | 1.7059 | 4.9151 | 4.1362 | 1.6881 | 0.8807 |
| Moving absolute, 1,024 actions | 2.9685 | 2.8121 | 3.8280 | 2.6926 | 0.8182 |
| Rough Lipschitz, 1,024 actions | 0.5979 | 0.5366 | 0.5421 | 0.5650 | 0.1789 |
| Reversed alternating, 1,024 actions | 2.0000 | 2.4125 | 1.8749 | 1.1572 | 128.0000 |

The scalar learner improves some measured accuracy/runtime points against
the chosen Hedge implementations. It does not consistently improve regret;
hierarchical Hedge is often better, and FTL is strong on benign inputs.
FTL's reversed-alternating regret is 128, illustrating its missing worst-case
guarantee rather than making it an eligible universally safe replacement.

The scalar online loop can be faster after table reuse. Its cold setup includes
table generation **and** independent verification and can erase that benefit.
The data also report first-job compute including rate training, peak traced
Python allocations, and logical array bytes. These local medians do not
establish a hardware-throughput, energy, or industrial improvement.

All methods use the identical action-transcript format: a 12-byte header
describing the uniform unit grid and horizon, two bytes per streamed action,
and a 32-byte checksum. At horizon 256 that is **4,448 bits** for every method.
Stochastic methods use 1,536 online random bits; FTL uses none. The complete
feedback input is another `2 n T` bytes, available locally in this simulation;
if feedback must cross a network its transport must also be charged. Training
has a separate full input of the same size. Application framing is outside
the transcript format. There is no arbitrary shared-site setup array here:
the uniform-grid formula is part of the schema and its count is in the header.

The earlier CDF codec is appropriate only when the application needs a
distribution. This workload demonstrates why resource accounting must start
from the required output. The achieved frontier is still scoped to the stated
policy-approximation model and compared implementations, with source/novelty
review, broader workloads, and full Lean proofs outstanding.
