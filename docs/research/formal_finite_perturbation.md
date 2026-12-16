# Formal finite-law regret and its resource boundary

Cycle 5, 16 December 2026. The universal
[finite-law lower bound](finite_perturbation_lower_bound.md) now has a Lean 4
proof. The mathematical priority of the quantified result remains open.

## The checked model

`Dynamics/OnlineLearning/ScalarPerturbation.lean` uses the library's existing
simplex for the weights of an arbitrary finite law. Sites and weights need
not be distinct or strictly positive. Its finite weighted CDF includes an
atom at the threshold, matching the lowest-index tie rule.

A signed loss `d` denotes the actual endpoint losses
`(max(-d,0), max(d,0))`. Lean proves that `|d|≤1` puts both in `[0,1]` and
that the cumulative right loss minus cumulative left loss equals the sum of
signed losses. One-round loss is the explicit finite weighted expectation of
the original endpoint score comparison. Expected cumulative loss is evaluated
recursively from that signed state, and external regret subtracts the smaller
of the two actual endpoint totals.

This is a finite weighted expectation on an oblivious loss list. No abstract
probability-measure construction, Monte Carlo estimate, or unchecked numerical
routine is part of the theorem. A measure-theoretic interoperability theorem
for independently drawn paths is not claimed. For the declared oblivious model,
the recursive weighted expression has exactly the usual finite-law semantics.

## Universal construction and exact resource constraints

`LowerBound/OnlineLearning/FinitePerturbation.lean` proves
`finite_law_expectedRegret_lower_bound`: for every simplex-weighted law indexed
by a finite type of cardinality `M`, every constant `η>0`, and every `k≥1`,
there exists a list of exactly `4k` bounded signed losses with

\[
 \operatorname{expectedRegret}\ge k/(M+2)
 =T/[4(M+2)],\qquad T=4k.
\]

The theorem takes no heavy-atom, tail, warm-up, or regret premise. Its proof
constructs the witness after proving a finite-law trichotomy. Either
`1-F(ηk)≥1/(M+2)`, `F(-ηk)≥1/(M+2)`, or an atom between those thresholds
has at least that weight. A finite sum argument proves the trichotomy.

In the central branch, the formal witness simplifies the original construction:
use `k+1` identical signed losses

\[
 d=\frac{z-\eta/2}{\eta(k+1)},
\]

followed by `k` copies of `[1,-1]` and `k-1` zero losses. Lean checks the
length, the bound `|d|≤1`, the exact warm-up state, the atom's contribution
in every cycle, and the best fixed comparator. A tail branch uses `k` unit
losses followed by `3k` zeros. This removes all floor/ceiling arithmetic.

The earlier Python constructor uses unit warm-up charges plus one fractional
charge and may run more cycles. It is another valid witness. The formal theorem
does not claim to verify that Python program or to use an identical witness.

The checked consequences are:

- `finite_bit_expectedRegret_lower_bound`: a table on `Fin(2^b)` obeys the
  corresponding `T/[4(2^b+2)]` lower bound. Equal weights model fair-bit table
  lookup; the theorem also allows arbitrary simplex weights.
- `support_constraint_of_average_regret`: a uniform average-regret guarantee
  `ε` over these bounded lists implies `1≤4ε(M+2)`.
- `support_size_lower_bound`: for `ε>0`, necessarily `M≥1/(4ε)-2`.

The existing written `O(sqrt(T)+T2^-b)` upper bound and its FTRL/spectral
identification are **not** newly Lean formalized by this cycle. The complete
two-action lower-bound construction and these exact resource corollaries are.
The affine extension to a larger ordered action grid remains a written argument.

Regression examples check actual rational expected regrets `5/4` and `7/4`,
an arbitrary-positive-rate one-atom instance, and the impossibility of a
one-atom average-regret guarantee of `1/16` at horizon four. The
[validation record](VALIDATION_CYCLE5.md) states the completed kernel and
repository checks.

## Prior-art audit and limits of its result

The available GitHub search was used for exact FPL phrases, discrete
perturbations, finite support, densities, and the Kalai–Vempala title. Much
of its output was unrelated or secondary. Empty code-search results do not
establish mathematical novelty; this was not a comprehensive paper search.
Primary access to Ulam and Scholze remains unresolved, and the general
web/PDF connector is not confirmed connected.

A pinned external formal source was inspected: Meta's Atlas
[`FollowTheLeader.lean`](https://github.com/facebookresearch/atlas-lean/blob/98736bd094d6b97ef8b3d7e4c94eb8291f1710df/CSLibExt/MachineLearning/FollowTheLeader.lean),
in particular its model, bibliography and `IsFTL.adversarialLoss_regret_ge`.
It records the established warm-up/alternation FTL counterexample with linear
regret and arbitrary tie-breaking. Thus neither the one-atom failure nor the
warm-up/cycle principle is claimed as new. This source is not an audit of
the arbitrary finite-law `M` dependence. No source code was copied or ported,
and the external archive was not kernel-replayed.

Atlas's pinned
[`DDGTree.lean`](https://github.com/facebookresearch/atlas-lean/blob/98736bd094d6b97ef8b3d7e4c94eb8291f1710df/CSLibExt/Algorithms/Lean/Random/DDGTree.lean)
was also inspected for its model of bit streams, stopping time, nontermination
and per-flip costs. It cites Knuth–Yao and Cover–Thomas. Its documentation
explicitly excludes an optimal-tree construction; reading that model does
not verify an optimal-sampling theorem for this project.

## Why expected bits are a different resource

The theorem is about a fixed finite perturbation law used at a constant rate.
It does not prove that every no-regret learner needs half a logarithm of
fresh random bits in expectation per round.

A classical counterpoint is exact Bernoulli sampling by refining a uniform
binary prefix until its interval lies on one side of a known probability `p`.
With an exact comparison oracle, at depth `n` at most one length-`2^-n` cell
straddles `p`. Therefore `Pr(N>n)≤2^-n` and `E N≤2`. The stopping time has
no uniform finite bound in general. For `p=1/3`, an elementary implementation
returns false on first bit zero, true on bits `10`, and restarts on `11`;
its success probability is `1/3` and expected bit count is exactly two.

This is established variable-length sampling, not a discovery here. For a
learning policy with `p=σ(r)`, evaluating/certifying the comparisons is another
computational and numerical-precision cost. The simple bit-count argument
does not make it free. It identifies the next falsifiable algorithm question:
can a certified variable-depth sampler remove the table's setup/memory burden
while preserving the spectral regret bound, with measured average and tail
costs? No such end-to-end algorithm or improvement is claimed in this cycle.
