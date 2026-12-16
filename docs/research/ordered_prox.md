# An ordered spectral prox and its precision frontier

Cycle 2, 16 December 2026. This is a concrete connection to ATG Appendix B,
not an application of an unconstructed absolute shtuka. Cumulative paired
entropy and PAVA are established objects. The spectral identification,
precision composition, and sharp geometry below were derived for this project;
their priority relative to the literature is not established.

## From the source theorem to a finite optimization problem

Specialize ATG Theorem B.1 to rank one, nonzero columns, and collinear sites
`x_1<...<x_n`. All logarithms are natural. Its limiting spectral value is

\[
 F_x(t)=\mathbb E\max_i(t_i+x_i Z),\qquad
 \Pr(Z\le z)=\sigma(z)=(1+e^{-z})^{-1}.
\]

This is one common logistic shock. Independent Gaussian or Gumbel shocks are
different models. Write `d_i=x_(i+1)-x_i>0`, `S=x_n-x_1`, and let
`P_i=Σ_(j≤i) p_j` be the cumulative probabilities of a simplex vector. Define

\[
 R_x(p)=-\sum_{i<n}d_i H(P_i),\qquad
 H(u)=-u\log u-(1-u)\log(1-u).
\]

The endpoint values use `0 log 0=0`. This is the negative of the established
cumulative paired Shannon entropy of the discrete law on the ordered sites.
The useful optimization identity is

\[
 \boxed{F_x(t)=\max_{p\in\Delta_n}\{t\cdot p-R_x(p)\}.}
\]

For `n=1`, the value is `t_1` and the optimizer is the point mass. For `n≥2`,
put `a_i=t_i-t_(i+1)` and pool the raw logits `a_i/d_i` into nondecreasing
weighted means using PAVA with weights `d_i`. For each resulting block `B`, put
`D_B=Σ_(i∈B)d_i` and `r_B=Σ_(i∈B)a_i/D_B`. Then

\[
 F_x(t)=t_n+\sum_B D_B\log(1+e^{r_B}),\qquad
 P_i^*=\sigma(r_B)\ (i\in B),\qquad p_i^*=P_i^*-P_{i-1}^*.
\]

Use `P_0=0`, `P_n=1`. Interior labels in a pooled block have **exactly zero**
probability. This is not a full-support Shannon softmax. The optimizer is unique:
binary entropy is strictly concave in each cumulative coordinate, and the
change from simplex probabilities to cumulative coordinates is invertible.

**Proof and certificate.** The exact pooling certificate consists of increasing
block means, zero total residual on each block, and nonnegative within-block
prefix residuals `Σ(a_i-d_i r_B)≥0`. Summation by parts gives
`Σ(a_i-d_i r_B)P_i≤0` for every nondecreasing cumulative vector, with equality
when it is constant on the certified blocks. The binary Gibbs inequality
`r u+H(u)≤log(1+exp r)`, with equality at `u=σ(r)`, proves the variational
maximum and its formula.

For the expectation formula, the same prefix certificate says that every
discarded point `(x_i,t_i)` lies below its block-endpoint chord. Such a point
never exceeds both endpoint affine functions. The increasing block means are
the crossing thresholds of the retained lines. Pointwise their maximum is

\[
 t_n+x_n Z+\sum_B D_B(r_B-Z)_+.
\]

Since `E Z=0` and `E(r-Z)_+=log(1+exp r)` for a logistic variable, the expectation
has exactly the same value. Thus the bridge itself needs no numerical
quadrature and no assertion about arithmetic-object existence.

PAVA takes linear arithmetic operations and linear memory. Reading arbitrary
scores already takes linear input work. This matches the input-order lower
bound for this formulation; it is **not a new complexity bound for PAVA**.
Rational arithmetic has additional bit cost, and site order is assumed given.
Duplicate positions must be coalesced before using this implementation.

## Repaired mixed precision

After exact pooling, round `r_B` to a dyadic number `y_B` with `b_B` fractional
bits. Nearest rounding guarantees `|y_B-r_B|≤2^(-b_B-1)`. Independently chosen
precisions can invert adjacent logits. Project `y` onto the nondecreasing cone
in the weighted Euclidean metric with weights `D_B`, obtaining `q`. A second
PAVA performs this classical projection. Because `r` is feasible,

\[
 \sum_BD_B(q_B-r_B)^2\le\sum_BD_B(y_B-r_B)^2.
\]

Use cumulative probabilities `σ(q_B)`, constant on each **original** block.
Further pooling is allowed. The original residual certificate cancels the
linear terms within each block, so the exact loss of variational objective is

\[
 \sum_B D_B\,\mathrm{KL}(\mathrm{Ber}(\sigma(q_B))\Vert
                         \mathrm{Ber}(\sigma(r_B))).
\]

For `A(z)=log(1+exp z)`, this divergence is
`A(r)-A(q)-σ(q)(r-q)`. The standard bound `0≤A''≤1/4` gives

\[
 \boxed{\operatorname{Gap}\le\tfrac18\sum_BD_B(q_B-r_B)^2
 \le\frac1{32}\sum_BD_B4^{-b_B}.}
\]

The bound needs no logit-separation or bounded-score assumption. Since
`Σ D_B=S`, uniform precision has gap at most `S 4^-b/32`, independent of the
number of sites at fixed span. Lean checks the scalar smoothness constant and
the rounding/repair composition in `orderedProx_logit_error_le`. It takes the
repair inequality explicitly. The independent rational verifier checks that
inequality on the actual encoded output, as well as order, pooling residuals,
and rounding radii. It imports no optimizer or transcendental implementation.

This is a guarantee for the mathematical probabilities `σ(q_B)`. Rounding a
library's final sigmoid evaluations is **not** included. The code reports
float64 probabilities for convenience, while its certificates retain exact
rational logits. A complete production guarantee still needs to charge and
bound the final transcendental evaluation and output representation.
Cycle 3 supplies an alternative [finite rational codec](rational_codec.md)
with a different conservative bound and complete packet accounting. The
earlier float64/logit certificate retains its original, narrower meaning.

### A matching bit-budget certificate for the envelope

At unit cost per fractional bit, minimize `Σ b_B` subject to
`E(b)=Σ D_B4^-b_B/32≤ε`. The classical discrete-convex rule takes the largest
remaining reduction at each step. A bit at level `b` reduces its coordinate
error by `3 D_B4^-b/128`; reductions within a coordinate decrease geometrically.

The verifier does not rerun this algorithm. For the proposed allocation, let
`e_B=D_B4^-b_B/32` and, when some bit is used, set

\[
 \tau=\min_{B:b_B>0}3e_B.
\]

It checks `max_B(3e_B/4)≤τ`, `E≤ε`, and `E+τ>ε`. The first condition means
each scalar function `D_B4^-k/32+τ k` is minimized at the selected level.
Summing those scalar inequalities shows that every allocation using at least
one fewer bit has error at least `E+τ>ε`. Thus the budget is globally optimal
**for this worst-case envelope**. Zero-bit feasible allocations are immediate.
This is a standard discrete-convex certificate, not a discovery of a new
greedy principle. It does not claim optimality for actual rounding errors,
which can vanish on aligned inputs, or for total encoded bytes including a plan.

ATG also gives `0≤F_x(t)-M_k/k≤n S log(k+1)/k` for the finite-color maximum.
Both `M_k/k` and the approximate variational value lie below `F_x(t)`.
Consequently their difference is at most
`max(ε, n S log(k+1)/k)` in absolute value. This is a conditional corollary of
the paper's finite-color theorem; it does not construct an optimal tensor sector.

## Sharp conditioning and an online-learning consequence

The spectral geometry is not uniformly favorable in every optimization norm.
The following sharp constant was derived here; prior-art review and Lean
formalization of this subsection remain pending.

**Claim (`n≥2`).** On the simplex, the best strong-convexity constant of `R_x` for the
`l1` norm is `μ=(Σ_(i<n)1/d_i)^-1`. Here the convention is Bregman lower bound
`D_R(p,q)≥(μ/2)||p-q||_1²` at differentiable reference points, extended to the
closed domain by the strong-convexity inequality.

**Proof.** Binary negative entropy has curvature at least four, so
`D_R≥2 Σ d_i(P_i-Q_i)²`. Write `v_i=P_i-Q_i` and adjoin zero endpoints. Then
`||p-q||_1=Σ|v_i-v_(i-1)|≤2Σ|v_i|`. Weighted Cauchy–Schwarz bounds the latter
square by `4(Σ1/d_i)(Σd_i v_i²)`, giving the stated constant. For sharpness,
take cumulative reference probabilities strictly increasing and arbitrarily
close to `1/2`, and perturb in the direction `v_i=(-1)^i/d_i`. Take the
perturbation sufficiently small to preserve both orders. The total-variation
and Cauchy–Schwarz bounds become equalities, and the entropy Hessian tends to
four. No larger constant can hold.

On a uniform grid of span `S`, this constant is `S/(n-1)²`. Thus the fast prox
does not give a dimension-independent `l1` optimization guarantee. Its natural
geometry instead uses `||P-Q||_d²=Σd_i(P_i-Q_i)²` and the dual loss energy

\[
 E(g)=\sum_{i<n}\frac{(g_{i+1}-g_i)^2}{d_i}.
\]

The standard full-information FTRL proof, with this regularizer, gives

\[
 \operatorname{Regret}_T\le S\log 2/\eta+\eta\sum_t E(g_t)/8.
\]

Indeed `R` is four-strongly convex in cumulative coordinates, its range is
`S log 2`, and its conjugate has the corresponding smoothness constant `1/4`.
If the losses are spatially `L`-Lipschitz, `E(g_t)≤L² S`, yielding
`LS sqrt(T log(2)/2)` after choosing the learning rate. The order `LS sqrt(T)`
is already the classical minimax order: independent random linear slopes on
the two endpoints give the usual random-walk lower bound.

With repaired logit rounding at uniform precision `b`, sigmoid's `1/4`
Lipschitz bound and weighted Cauchy–Schwarz give additional cumulative loss
at most `LS T 2^-b/8`. Thus `b≥ceil(log₂(T)/2)` preserves the `sqrt(T)` order,
independently of grid size, before final sigmoid/output rounding. This is a
composed theoretical consequence, not a new minimax lower bound, a completed
Lean formalization of FTRL, or a benchmarked online implementation.

## Measurements and limits

The eight saved instances include 16 to 1,024 sites. Their pooling, order
repair, gap envelopes, and optimal envelope bit counts pass independent exact
verification. Quadrature checks the logistic expectation on small cases;
70-digit decimal checks validate the measured objective gaps separately.

| Case | Original pools | Mixed fractional bits | Uniform fractional bits |
| --- | ---: | ---: | ---: |
| Sparse random, 64 sites | 6 | 55 | 60 |
| Sparse random, 1,024 sites | 10 | 84 | 100 |
| Dense uneven, 64 sites | 63 | 452 | 630 |
| Dense uneven, 1,024 sites | 1,023 | 7,238 | 10,230 |

All use `ε=2^-24`. The last row saves about 29.25% of fractional logit bits
for the proved envelope. Integer/sign bits, plan metadata, final probability
encoding, and the cost of constructing the plan are separate resources.

The standard SciPy C PAVA baseline is explicitly retained: it is much faster
than rational pooling and certificate work. On the recorded 64-site dense
case, rational pooling plus float64 value evaluation took about 0.00058 s,
standard SciPy PAVA about 0.000056 s, and generic SLSQP about 0.127 s.
Planning/serialization and rational verification took a further 0.0072 s.
Specialized timings are medians of three calls; SLSQP is one observation and
is only run through 64 sites. All statuses and errors, not just successful
timings, are retained. The generic comparison illustrates the reduction to
an established specialized method; it is not a state-of-the-art PAVA speedup.

The implementation and certificates do not address general matroid rank,
noncollinear placements, the existence of absolute arithmetic objects, or
end-to-end AI, hardware-energy, or distributed-system improvements.
See [the reproducibility instructions](../../research/ordered_prox/README.md).
