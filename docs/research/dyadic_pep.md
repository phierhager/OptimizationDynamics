# Minimum precision for ordinary PEP intervals

16 December 2026, cycle 15. Candidate model-specific refinement; external
priority remains unresolved. Floor/ceiling enclosure, bit-length arguments,
and directed rounding are classical. This note gives a complete written
proof of the specialized selection rule. Lean checks the generic containment,
minimum-grid and sparse-comparison lemmas; the Python selection program is
independently audited, rather than formally extracted from Lean.

## The output contract

Retain the fixed-scalar endpoint game and the two bounds from
[geometric_pep.md](geometric_pep.md). For T=3q+3+j, j in {0,1,2}, write

\[
 L_T=T/2-C_{T\bmod2},\qquad
 U_T=L_T+\frac{a_j}{3\,2^{e_j}},
 \quad (a_j,e_j)=(13,q+3),(7,q+2),(5,q+2).
\]

The unknown minimax value is between these bounds, with the measure-level
interpretation discussed in the earlier notes. The finite-law operational
upper and the actual periodic lower are Lean checked. U_T is the geometric
law's bound, rather than the exact minimax value.

Request an ordinary interval [l/2^p,u/2^p] containing **both** L_T and U_T,
with width at most 2^-k. The integer endpoints and denominator are expanded;
no symbolic large power occurs in these returned endpoints. The theorem
capsule separately retains its earlier symbolic formula and hypotheses.

This contract is feasible precisely for integer k>=0 with

\[
 k\le q\quad(j=0,1),\qquad k\le q+1\quad(j=2).
\]

These are limitations of this pair of bounds. A different certificate for
the true minimax value might permit a narrower interval.

## Exact minimum-grid theorem

**Theorem.** For every feasible request, the minimum common grid precision is
p=k or p=k+1. For k>=1, the extra bit is needed precisely when

\[
 (j=1\ \text{and}\ k=q)\quad\text{or}\quad
 (j=2\ \text{and}\ k=q+1).
\]

For k=0, the extra bit is needed precisely at T in {3,5,7}.
In each case the tight bracket has width exactly 2^-k.

**Proof.** Let f be the fractional part of 2^k L_T and
g=2^k(U_T-L_T)>0. A one-cell bracket at precision k exists if and only if
f+g<=1. Since L_T has fractional part 1/6 at even T and 5/6 at odd T,
for k>=1 its scaled fractional part is

\[
 f=2/3\ \text{if }T\equiv k\pmod2,\qquad f=1/3\ \text{otherwise}.
\]

For j=0 and q=k, the parities differ and g=13/24<2/3. For q>=k+1,
g<=13/48<1/3. Thus this residue always fits one cell.

For j=1 and q=k, the parities agree and g=7/12>1/3, so precision k fails.
At precision k+1, the fractional part is 1/3 and the scaled gap is 7/6;
their sum is 3/2, so the tight bracket uses two cells. If q>=k+1,
g<=7/24<1/3 and precision k works.

For j=2 and q=k-1, the parities agree and g=5/6>1/3. At precision k+1
the fractional part is 1/3 and the scaled gap is 5/3; their sum is exactly
two. This is also the exact upper bound's denominator precision. If q=k,
the parities differ and g=5/12<2/3. If q>=k+1, g<=5/24<1/3.
These latter cases fit one cell at k.

For k=0 all even horizons fit: their slack is 5/6 and the largest gap is
7/12. At odd horizons the slack is 1/6. In residue j=0, q is even;
q=0 fails, while q>=2 gives gap<=13/96<1/6. In j=1, q is odd;
q=1 fails, while q>=3 gives gap<=7/96<1/6. In j=2, q is even;
q=0 fails, while q>=2 gives gap<=5/48<1/6. These three failures are
T=3,7,5. Their half-grid tight brackets are respectively [1/2,3/2],
[5/2,7/2], and [3/2,5/2], each of width one.

Finally, no p<k can work. The input gap is positive, so any enclosing
bracket needs distinct integer endpoints and width at least 2^-p>2^-k.
When precision k fails, the exhibited two-cell bracket at k+1 is therefore
globally minimal. This also proves the stated exact width. QED.

For example, T=32 at k=9 returns [7765/512,7766/512]. At k=10 the
coarser grid fails, and the minimum bracket is [31061/2048,31063/2048].
The upper endpoint of the second bracket equals the exact geometric bound.

## Algorithm and independently checkable proof

The constructor selects p by the theorem and returns

\[
 D=2^p,\quad l=\lfloor(3T-c)D/6\rfloor,\quad
 u=l+2^{p-k},\qquad c=5\ (T\text{ even}),\ 4\ (T\text{ odd}).
\]

It uses a constant number of integer operations on O(log T+k)-bit operands.
Binary shifts, addition and division by these fixed small constants take
O(log T+k) bit work, including binary output. Decimal JSON conversion has
its own implementation cost; no linear-time JSON claim follows from this.
The implementation limits explicit accuracy to 4096 bits and horizons to
1023 decimal digits. This leaves room for the center and 2T fields within
the retained capsule's 1024-digit-per-field limit.

The independent checker imports no actor or precision-selection rule.
It verifies the existing analytic capsule, the exact floor and ceiling,
the width and the rejection of the coarser grid when p=k+1. The check

\[
 U_T\le b/2^p\quad\Longleftrightarrow\quad
 2a_j2^p\le\{6b-(3T-c)2^p\}\,2^{e_j}
\]

avoids expanding the large geometric power. A nonpositive right coefficient
fails; otherwise compare bit lengths first. Equal lengths bound the
remaining shift by the explicit operands' lengths. Strictness of the
previous grid point establishes the exact ceiling. The generic mathematical
equivalence and the global minimum-grid argument are Lean checked.

The endpoint integers and the denominator require Theta(log T+k) binary
bits in this ordinary format: endpoint magnitude supplies the log T term,
and distinct endpoints at width 2^-k force p>=k. This is an encoding-specific
bound. It does not apply to a centered symbolic representation, a floating
exponent, or relative error. The earlier exact expanded denominator has
Theta(T) bits. It supplies **no** Theta(T) lower bound for this approximate
output. When k itself is Theta(T), the approximate output can again be large.

## Evidence and cost scope

Tests compare exact rational floors/ceilings and every coarser grid on small
horizons, retain the three zero-bit exceptions, and reject forged containment,
nonminimal precision and integer encodings. Large-horizon certificates through
10^1000 use up to 4096 requested bits without expanding the geometric power.

The matched benchmark compares this constructor with computing the full exact
geometric upper as an ordinary rational and then rounding. Both return
byte-identical proof payloads and use the same independent checker. The
predeclared horizons are 10,003; 1,000,003; 100,000,003; and 1,000,000,000,
all at k=64, with three rotated fresh-process repetitions. Whole-process
wall time includes imports and output; phase clocks start after imports.
Linux VmHWM records the current executable's peak resident memory.

| Horizon | Direct median seconds | Expand/round median seconds | Direct / expanded median VmHWM bytes |
| --- | ---: | ---: | ---: |
| 10,003 | 0.061042 | 0.053720 | 13,209,600 / 13,213,696 |
| 1,000,003 | 0.114572 | 0.052461 | 13,209,600 / 13,209,600 |
| 100,000,003 | 0.096746 | 0.215424 | 13,209,600 / 39,616,512 |
| 1,000,000,000 | 0.073432 | 1.929427 | 13,209,600 / 235,368,448 |

At the largest horizon this is a 26.27-fold observed query speedup and
94.39 percent lower sampled executable VmHWM. Both methods return the same
1,362-byte proof payload there. Direct rounding loses complete-job time at
the two smaller horizons, despite cheaper construction. Three repetitions
on a shared host do not establish confidence intervals. The initial benchmark
was superseded after tightening the input-digit boundary; the final artifact
binds the revised timed sources, and the two versions are not pooled.

Both methods reuse the same fixed optimization theorems. Compilation,
kernel replay and dependency installation are excluded from these query
times. The earlier setup ledger remains a separate cost, and the generic
rounding proof is validated separately. No cold setup, energy, application,
or state-of-the-art optimizer dominance is claimed. This comparison concerns
an explicitly expanding baseline; a well-designed arbitrary sparse-number
library could also avoid that expansion. Resource measurements cannot settle
external priority.
