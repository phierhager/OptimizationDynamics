# An adversarial regret lower bound for finite scalar perturbations

Cycle 4, 16 December 2026. This argument was derived while testing the
[finite-randomness learner](ordered_learning.md). It is a candidate original
result relative to this project; external priority has not been established.
It has a written mathematical proof and independently checked adversarial
instances. Cycle 5 adds a [Lean proof of the complete two-action construction
and resource corollaries](formal_finite_perturbation.md); priority is still pending.

## Model and statement

There are two actions at positions zero and one. Before observing loss
`g_t∈[0,1]²`, the learner independently draws `Z_t` from a fixed,
score-independent law `Q` supported on at most `M≥1` points, then chooses

\[
 A_t=\operatorname{argmax}_{i=0,1}
       \left[-\eta\sum_{s<t}g_s(i)+i Z_t\right],\qquad \eta>0.
\]

Ties choose action zero. The distribution and constant learning rate may
depend on the known horizon; the adversary knows them. The law is fixed
across rounds. Scores or history cannot select a different perturbation law.

**Theorem.** For every horizon `T=4k`, `k≥1`, there is an oblivious deterministic
loss sequence in `[0,1]²` for which

\[
 \boxed{\mathbb E\left[\sum_{t=1}^Tg_t(A_t)
       -\min_i\sum_{t=1}^Tg_t(i)\right]
       \ge \frac{T}{4(M+2)}.}
\]

Linearly interpolating the endpoint losses gives 1-Lipschitz losses on
`[0,1]`. Thus the obstruction applies on any larger ordered grid containing
both endpoints as well: cumulative scores plus a linear perturbation are
affine on that grid, so an endpoint is selected, with the same tie rule.

## Proof

Write `C_i` for cumulative losses and
`r=η(C_1-C_0)`. The probability of action zero is `F_Q(r)`.
Put `θ=2/(M+2)` and split the perturbation law at `±kη`.

**Tail case.** If `Q(|Z|>kη)≥θ`, one of the two tails has mass at least
`θ/2=1/(M+2)`. For a positive tail, use loss `(0,1)` for the first `k` rounds
and zero thereafter. Before those rounds, `r` ranges from zero to
`(k-1)η`, so every positive-tail draw chooses action one and loses one.
The other action loses zero throughout. Expected regret is at least
`k/(M+2)`. For the negative tail, use `(1,0)` instead. Strict tail inequalities
avoid endpoint/tie ambiguities.

**Central case.** Otherwise the interval `[-kη,kη]` has mass greater than
`1-θ=M/(M+2)`. Some atom `z` in that interval has mass
`w≥1/(M+2)`, since there are at most `M` atoms in the whole law.
Set `r_-=z-η/2` and `r_+=z+η/2`.

Warm up to threshold `r_-` using losses on just one endpoint. If `r_-≥0`,
charge action one; if `r_-<0`, charge action zero. Use unit charges and at
most one final fractional charge. This takes

\[
 N=\lceil |r_-|/\eta\rceil\le k+1
\]

rounds, because `|z|≤kη`. One fixed action has zero warm-up loss. The
learner's expected warm-up loss is nonnegative.

Now repeat `(0,1)` followed by `(1,0)` for
`K=floor((T-N)/2)` cycles, and fill any remaining rounds with zero losses.
Since `T-N≥3k-1≥2k`, `K≥k`. Each cycle starts at `r_-`, visits `r_+`, and
returns to `r_-`. Its expected loss is

\[
 1-F_Q(r_-)+F_Q(r_+)
 =1+F_Q(r_+)-F_Q(r_-)\ge1+w.
\]

The atom lies strictly between the two thresholds, so its entire mass is
included in the jump. Each fixed action loses exactly one per cycle; the
action uncharged in the warm-up has total loss exactly `K`. Consequently
expected regret is at least `K w≥k/(M+2)`. Both cases give the stated
`T/[4(M+2)]` bound. All losses are in `[0,1]`, and the entire sequence is
chosen from `Q,η,T` before any realized random draw.

When atoms and `η` are rational, the warm-up losses are rational. This is not
a lower bound restricted to the benchmark's fixed `u16` loss grid: the last
warm-up charge can need a different rational denominator. That representation
cost must not be hidden when transferring the bound to a stricter input model.

## Matching dependence on the random-bit budget

A deterministic table driven by `b` fair bits has at most `M=2^b` atoms.
Therefore this scalar-FPL class has worst-case expected regret at least

\[
 \frac{T}{4(2^b+2)}=\Omega(T2^{-b}).
\]

The earlier logistic-table upper bound is `O(sqrt(T)+T2^-b)` on the same
unit-span Lipschitz model. Combining the classical two-action `Omega(sqrt(T))`
minimax lower bound with this fixed-law obstruction matches that dependence
up to constants. Attaining `O(sqrt(T))` regret within this class requires
`b≥0.5 log₂ T-O(1)`, and that leading bit rate suffices. For average regret
at most `ε`, the finite-law bound alone requires
`2^b≥1/(4ε)-2`.

This is a restricted representational/randomness lower bound. It does not
apply to all learning algorithms, time-varying laws, score-dependent sampling,
adaptive bit use, or a method that uses fresh continuous randomness outside
the declared table. Nor does it establish a new unrestricted minimax order:
the `sqrt(T)` lower bound is classical. Novelty of the quantified finite-law
obstruction still needs a primary-literature audit.

## Exact adversarial checks

`finite_lower.py` implements the two-case construction. The independent
`verify_finite_lower.py` imports neither the generator nor the learner. It
replays the original two endpoint scores for every atom on every retained
loss vector, computes expected regret exactly, and checks the lower bound.

Eight saved cases include logistic tables with 1, 2, 4, 8, 16 and 64 atoms,
a distant-tail law, and a nonuniform weighted law. The test suite also checks
180 constructed instances across 60 finite weighted laws, learning rates,
and short horizons. These instances test the construction and arithmetic;
the universal theorem rests on the proof above, not on enumeration.
Four logistic-table adversaries are also rescaled to exact uint16 losses and
replayed through the actual integer actor and the separate convex-hull audit.
For these instances the required loss scale fits uint16, even though it differs
from the main workload's fixed scale of 16.
