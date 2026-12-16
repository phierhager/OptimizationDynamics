# Tensor geometry: verified interfaces and research boundaries

## Sources and reading scope

The named PDFs were absent from the workspace. The two OpenAI papers were
retrieved from the official `openai/math` archive at commit
`d8a83e95f2784780115951f4e26343f0de305676`. The
[source manifest](sources.json) records URLs, SHA-256 digests, edition details,
and the sections read. This cycle reconstructs selected interfaces; it does not
claim a complete audit of either long paper.

The Ulam primary URL was identified as
[Shtukas over Spec Z](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf), but
an actual HTTPS request was denied by the environment's destination policy.
The attempted host-grant confirmation did not complete and changed no setting.
The [pinned secondary height note](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/b7a8103a0985a4290571d5ad05059b3da0ba1f63/research/intrinsic-comparison/ulam-heights.md)
was read with its attribution intact. It is not the primary PDF. Scholze's
*Gestalten* and the Alpöge–Anonymous–Claude formal development have not yet
been read or replayed. Their mathematical interfaces remain research leads.

## What the tensor results actually supply

In *Euclidean geometry in the asymptotic spectrum of tensors*, Theorem 1.1,
a compatible logarithmic spectral price has these properties:

- Local linear tensor restrictions cannot increase the price.
- Tensor products add prices. Direct sums add the underlying spectral values,
  before taking logarithms.
- A shared index of dimension `d` at sites `I` costs `W(I) log₂ d`, where
  `W(I)=sqrt(2π) E max_(x∈I) <g,x>` for a standard Gaussian vector in the
  affine span. A segment costs its length and a planar triangle half its
  perimeter. The singleton price is zero.

For `m` alternative constructions on sites `S`, the resulting sum has price
at most the largest alternative's price plus `W(S) log₂ m`. This uniform
sum rule is important for resource lower bounds. Integrating flattening log
ranks does **not** give that rule on arbitrary tensors; which summand has the
larger cut rank can vary with the cut. The paper's square example and ATG
Section 2 explicitly diagnose this failure.

*Arithmetic tensor geometry*, Theorem 1.1, extends the obstruction to
simultaneous errors. For its specified planar target `Y`, approximation `Z`,
and decomposition `Y=Z+G+L`, the entries of `Z` have denominator at most `2^B`
and `G` is entrywise divisible by `2^Q`, with `B≥0`, `Q≥1` integers. Let

\[
 \alpha=\log_2(1+3\|L\|_F/\|Y\|_F),\qquad
 \beta=\frac{B}{B+Q}.
\]

In the regime `α+β<1`, writing `P` for the specified whole-plane supremum,

\[
 (1-\alpha-\beta)P(Y)-P(Z)
 \le(\alpha+\beta)\operatorname{diam}(S)\log_2 D_Y+W(S)\log_2 3.
\]

`D_Y` counts **all entries**, including zeros. The approximation is not an
arbitrary black-box numerical computation. Coefficient uniformity, local
maps, direct-sum branching, denominator bits, and modular divisibility all
matter. Corollary 1.2 takes tensor powers and subexponentially many alternatives
to obtain the asymptotic wire obstruction.

## A conditional finite resource exclusion

This is a rearrangement of the source theorem, not an original tensor result.
Fix a target of price `w>0`, put `d=log₂ D_Y`, and take `n` copies. Suppose a
nonzero approximant is a sum of `m≥1` local restrictions of wire products,
each of cost at most `C`. Set `W=W(S)`, `D=diam(S)`. Uniformity of the sum rule
gives `P(Z)≤C+W log₂ m`. Consequently, whenever `α+β<1`,

\[
 nw-C-W\log_2(3m)
 \le n(w+Dd)\left(\alpha+\frac{B}{B+Q}\right).
\]

Thus a resource tuple is excluded if it violates this inequality. With

\[
 \delta=\frac{nw-C-W\log_2(3m)}{n(w+Dd)},
\]

one necessarily has `α+B/(B+Q)≥δ`. If `δ>β`, the relative Frobenius error is
at least `(2^(δ-β)-1)/3`. If `0<δ-α<1`, the denominator budget must satisfy
`B≥Q(δ-α)/(1-δ+α)`. These are necessary conditions only. The tensor denominator
`B` is not automatically an oracle error bit count `b_i` from the precision
prototype.

A resource-aware PEP could combine these exclusions with finite interpolation
constraints, but first needs a theorem mapping the particular optimization
computation into this tensor model. No such reduction is currently proved.
In particular, unrestricted distributed messages and nonlinear updates are
not automatically local linear tensor maps.

## Filtrations, entropy, and combinatorial selection

ATG Appendix A, Theorem A.1, gives an exact Gaussian cut formula for **abelian
subgroup code tensors**. Across `I | J\I`, the rank is
`|π_I C| |π_(J\I) C| / |C|`. This identifies a meaningful structured class for
distributed coded linear data. It does not repair the cut integral for every
tensor. A candidate experiment is joint coded-gradient communication with
certificates that retain the code structure; a valid optimization reduction
and a comparison with existing coded/distributed optimization are prerequisites.

Appendix B, Theorem B.1, turns scored exterior-power sectors into an expected
maximum-weight column-basis problem, with finite error at most
`s W(S) ln(n+1)`. It uses **one common rotationally invariant random vector
whose one-dimensional projections have logistic tails**, not independent
Gaussian scores at the columns. The basis optimization is classical matroid
greedy optimization. A proposed optimization application must improve a
resource guarantee beyond that baseline or provide a useful finite-sector
certificate; calling the greedy algorithm a discovery would be incorrect.

The secondary Ulam height note expresses a filtered rank integral as a support
optimization over feasible measures, derives subgradients as column masses,
and optimizes an entropy allowance over compatible transports. It explicitly
credits the finite submodular greedy principle to Bach. This suggests an
information-aware proximal or resource-selection model. Whether the full
arithmetic axioms instantiate a useful optimization oracle is unresolved.
No assertion of existence of an absolute coefficient object is used here.

## Formal verification scope

The official [family 379 scope note](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/379.md)
reports Euclidean price construction in finite dimension and states that the
paper's infinite-dimensional Hilbert extension remains unformalized. The
[family 382 scope note](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/382.md)
explicitly says the Comparator statements do not cover the papers' general
tensor bounds or general adelic Hodge comparison. Reading those scope notes
is not an independent kernel replay or a verification of every prose claim.

The local precision theorems use only ordinary Euclidean geometry and weak
duality. They make no assumption that these external formalizations have
been ported into OptimizationDynamics.
