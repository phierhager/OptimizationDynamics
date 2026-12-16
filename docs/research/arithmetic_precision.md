# Arithmetic precision for simultaneous planar quotas

Use the anchored half-perimeter price contract in [count_frontier.md](count_frontier.md).
The optimization kernel and its count-cover checker are reused unchanged.
The new question is whether their uniform edge margin can be replaced by the
actual arithmetic defect of the returned witnesses. The finite-sum and chord
identities below are standard mathematics. Their certified optimization
composition is a research candidate; external priority remains unresolved.

## A selective error certificate

After translating and normalizing coordinates, write the integer sites as
q_i and the physical sites as q_i/S, with S a positive integer. A dyadic
coordinate approximation may additionally have the simultaneous price-error
bound delta from the preceding note. For extra edge precision p>=0, put

\[
 L_{uv}=\lfloor 2^p\sqrt{D_{uv}}\rfloor,\qquad
 D_{uv}=\|q_u-q_v\|_2^2\in\mathbb N.
\]

An edge is exact precisely when L_uv^2=D_uv 2^(2p). The checker already
verifies the surrounding integer-square inequalities. An exact edge has
zero loss; every other edge has loss strictly below one unit. For a polygon
P, let j(P) count its nonexact edges, counting a segment's edge twice and
a singleton zero times. Then

\[
 0\le W(P/S)-\frac{\sum_{uv\in P}L_{uv}}{2S2^p}
 \le\frac{j(P)}{2S2^p}.
\]

This follows by summing fractional parts; it does not require floored
lengths to be a metric. `Precision.SelectiveRounding.half_sum_floor_error_le`
proves this finite-sum bound in Lean, taking exactness outside an exceptional
set as an explicit hypothesis.

Let G_k be the certified optimum of the lower-unit problem divided by
2S2^p, and P_k its feasible polygon witness. The same lower-cover argument as before and this
sharper upper estimate give, simultaneously for every original quota,

\[
 \boxed{\max(0,G_k-\delta)\le V_k
       \le G_k+\frac{j(P_k)}{2S2^p}+\delta.}
\]

The upper witness may enclose more than k receivers. Choosing any k of
them uses monotonicity of the **true** perimeter, never monotonicity of
the floored objective. The bound certifies both the optimum and a feasible
exact-quota selection. The generic Lean inequality does not formalize the
convex-path enumeration, the complete Python program or that geometric
monotonicity argument.

## Precision policy and its limits

Both compared policies use the same normalization. When clearing rational
denominators gives at most 64 sites and integral pairwise distances, retain
those exact coordinates. Otherwise use the first dyadic grid with
4delta<=epsilon, with its original receiver multiplicities. At epsilon=0,
the prototype retains exact rational coordinates if there are at most
64 distinct sites and rejects an uncertified zero-width result.

The uniform policy selects the first p with
m/(2S2^p)<=epsilon-2delta, apart from the singleton convention. The witness
policy starts at p=0, checks every returned interval, and stops only when
all widths are at most epsilon. After a failed query it increases p by at
least one and uses the largest observed j(P_k) to propose the next p.
Every attempted solve and its entire certificate is retained and charged.

For positive residual tolerance, let p_U be the uniform policy's precision.
Every polygon has at most m edges, so at p_U every returned interval is
valid at the requested width. After a failure at p<p_U, the next proposal
is at most p_U because its observed count is at most m. Thus the witness
policy terminates with p<=p_U after at most p_U+1 queries in the uncapped
model. This is a precision guarantee, not a faster worst-case algorithm:
additional optimization, verification and serialization can cost more.
The prototype caps extra precision at 128 bits, coordinate grid precision
at 32 bits, occupied/anchor cells at 64 and receivers at 4096.

Coordinate height, S and rational input bits remain resources. In particular
p=0 means no **additional fractional edge bits**. Clearing denominators can
make S large; it gives no optimal total-bit representation theorem. The
same quota engine is used at every attempted precision, without reusing
its earlier dynamic-program states.

## Exact witnesses despite unused irrational edges

At epsilon=0 a successful certificate has delta=0 and exact witness edges.
Lower and upper bounds then coincide, so every quota optimum is exact.
It is unnecessary for every available pairwise distance to be rational.
For anchor (0,0) and receivers (1,0),(3,0),(0,4), the exact prices are
0,1,3,6. Segment and 3-4-5 triangle witnesses certify them at p=0, although
the unused edge from (1,0) to (0,4) has length sqrt(17). Consequently a
positive worst-case count over all possible hulls does not force positive
precision for the actual optimum certificates. This is a counterexample
to that proposed necessity, not a universal optimization lower bound.

## A classical integral-distance family

If z=(a,b) and w=(c,d) have the same squared norm, their Gaussian squares
satisfy

\[
 \|z^2-w^2\|_2^2=4(ad-bc)^2,
 \qquad \|z^2-w^2\|_2=2|ad-bc|.
\]

The local identity and exact floor at every integer scale are proved in
`MeanWidth.IntegralPlacements.integer_chord_floor`. For integer roots all
chords are integral. Products of selected conjugate Gaussian factors give
equal-norm roots; their squared points and negatives give the declared
16-, 32- and 64-site circle examples. This is a classical integral-point
construction, not a new number-theoretic result. The finite implementation
checks distinctness rather than claiming a formal unique-factorization
proof of the entire generator. All these witnesses certify p=0 independently
of positive epsilon, and also support epsilon=0.

## Sharpness of the nonexact-edge margin

The uniform margin is still sharp for this edge-floor estimator, even on
strictly convex integer polygons. Let s>=0 and r=2s. Take the Gaussian
integer vectors
(1+i)(2+i)^j(2-i)^(r-j), j=0,...,r, and their four unit rotations.
There are H=8s+4 distinct directions, all of length 5^s sqrt(2), and their
sum is zero. Distinctness follows because (2+i)/(2-i) is not a root of
unity in Q(i). Ordering directions by angle and accumulating edges gives
a strictly convex integer polygon; unit rotations keep angular gaps at
most pi/2. These are classical Gaussian-integer facts.

Choose a positive Pell solution X^2-2Y^2=1 by iterating
(X,Y)<-(3X+4Y,2X+3Y) from (1,0). For fixed p and 0<eta<1, put
kappa=5^s 2^p and continue until X>kappa/eta. Then

\[
 \kappa Y\sqrt2=\kappa X-
       \frac{\kappa}{X+Y\sqrt2},\quad
 0<\frac{\kappa}{X+Y\sqrt2}<\eta<1.
\]

Scaling the polygon by Y makes every edge lose more than 1-eta lower
units. Its half-perimeter rounding loss therefore exceeds
(1-eta)H/(2*2^p). This proves sharpness of the coefficient j(P)/2 for this
estimator. X grows by a factor between 3 and 7 at each positive step, so
the first accepted X is at most 7 max(1,kappa/eta). The coordinate bit
height is O(s+p+log(1/eta)); that growing input cost is not omitted.
The general polygon/Pell sharpness argument is written mathematics,
supplemented by exact finite tests, and is not newly Lean formalized here.
At the all-receiver quota selection is forced, so this is not a lower
bound on selection error or on arbitrary optimization algorithms.

## Reproduction and interpretation

`research/spectral_precision` contains the producer, a checker importing
no producer code, declared workloads and a fresh-process benchmark.
The checker reuses only the existing independent count checker and verifies
normalization, every edge defect, each refinement step, final interval
widths and totals over all attempted solves. Subset enumeration independently
checks small rational inputs. Forged intervals, square bounds, query
histories, normalizations and resource totals are rejected.

The benchmark compares equal input and tolerance contracts with the same
kernel and normalization. Some final intervals may differ. It charges
imports, input construction, every failed/successful query, independent
audit and output. Sampled VmHWM is read after proof serialization and before
worker output; it is not unique physical memory or a full-system energy
measurement. Parent re-audits and later gzip archiving are outside job clocks.
Three alternating repetitions on a shared virtual host do not establish
statistical confidence or superiority over published geometric software.

## Saved measurements

All 36 jobs pass the resource auditor, covering 918 quota certificates.
The source snapshot is `635dacbab656778196df0b2d0af12aa0e45bdc8c`.
The archive is `research/spectral_precision/results/arithmetic_resources.json.gz`,
4,215,848 bytes, SHA-256
`d5ff6985ca270a107fecf8b91be4f34f1d42af37748d82dac1c14a9e48d1106e`.
Its uncompressed 70,890,111 bytes have SHA-256
`7699fd090baaf0cb3363cf4d7c64dadbd23e12bf8951230bebb76b41b633c688`.
Every run, failed query and source hash is retained; timings from other
source versions are not pooled.

| Placement | Extra bits uniform / witness | Witness queries | Complete seconds uniform / witness | Proof bytes uniform / witness |
| --- | --- | --- | --- | --- |
| Integral circle, 16 sites | 83 / 0 | 1 | 0.082712 / 0.113963 | 36214 / 15034 |
| Integral circle, 32 sites | 84 / 0 | 1 | 0.185642 / 0.191364 | 246711 / 93843 |
| Integral circle, 64 sites | 85 / 0 | 1 | 1.452856 / 1.366235 | 1906757 / 720435 |
| Mixed 3-4-5 placement | 81 / 0 | 1 | 0.071243 / 0.073593 | 2650 / 2030 |
| Pell polygon, 20 sites | 10 / 10 | 2 | 0.097214 / 0.122180 | 37250 / 67835 |
| Integer cloud, 16 receivers | 10 / 8 | 2 | 0.086454 / 0.094938 | 15333 / 25543 |

Times are paired three-run medians. Only the 64-site circle is faster in
this record, by about 6.3 percent. There the proof payload shrinks by
62.22 percent and sampled VmHWM falls from 31,207,424 to 28,061,696 bytes.
Both policies give exact intervals on the integral and mixed placements.
The cloud's largest width increases from 3/1024 to 3/256, both below its
1/64 tolerance; the Pell width is 5/512 in both configurations. These are
comparisons under a common accuracy constraint, not identical intervals
on every workload. The Pell and cloud runs retain all extra work, larger
proofs and higher sampled memory.

The deterministic bit and payload reductions are stronger evidence than
the small timing change. Startup overhead, exactness recognition and
additional oracle calls remain material. No measured hardware-energy,
physical-network, published-baseline or industrial gain follows.
