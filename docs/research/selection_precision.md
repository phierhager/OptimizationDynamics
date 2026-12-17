# Selection precision and numerical output precision

The exact common-radical route removes irrational objective comparisons. This
study addresses general rational planar inputs whose normalized edge lengths
remain irrational. Gaussian normalization supplies exact integer geometry;
all policies use the same normalized frame and independent projection order.
The algorithmic question is how often high numerical precision must enter
the path dynamic program, rather than just the final output.

## Distinct twofold covers

For a set R of represented paths, a twofold cover retains a path literally
or supplies two distinct paths in R with the same geometric state, no less
receiver mass, preserved anchor eligibility and no greater rounded cost.
Every retained label must be an actual strict convex chain. Distinctness
concerns canonical hull paths, not two copies of a label or a scalar cost.

`Complexity/Certificates/TwoCover` proves composition, preservation under an
injective common extension, and transfer of a runner-up lower bound. If a
candidate differs from a fixed incumbent, at least one of its two distinct
dominators differs from that incumbent too. Ordinary one-cover dominance
does not suffice. The executable checker validates attainment and every
initial/transition cover independently. Geometry and full program correctness
remain outside the generic Lean theorem.

This is classical multiplicity-preserving simulation and k-best dynamic
programming. Interval gap tests and adaptive arithmetic are established
ideas. Mathematical priority of their specialized all-quota resource
composition has not been determined; no new general k-shortest-path or
filtered-predicate theorem is claimed.

## A decision certificate

After normalization let integer q_e be the squared edge lengths and c the
common squared-distance content. Physical lengths are sqrt(c q_e)/S. At
scale 2^p the coarse weight is floor(2^p sqrt(q_e)). Let C_1 and C_2 be the
two least rounded perimeters of distinct admissible hulls for a quota, and
let I_1 count nonexact directed edges of the first hull. Then

\[
 C_1+I_1<C_2
\]

certifies that the first hull is the unique true optimum. A sole feasible
hull is also exact; I_1=0 certifies an optimum without uniqueness. These
certificates are invariant under multiplication of the original offsets
by a common nonzero Gaussian integer. The expensive output roots are then
computed only for edges occurring in the selected quota witnesses.

For a fixed finite instance with unique normalized perimeters and minimum
positive gap gamma, the conservative condition 2m*2^-p<gamma suffices for
every quota's strict separation. Coarse edge error per hull is less than
m*2^-p. Thus sufficiently fine rounding identifies the true winner and puts
its upper endpoint below every competitor's lower endpoint. The decision
precision bound depends on this intrinsic gap and geometry, independently
of a common complex scale. Large input, preprocessing and numerical output
bits remain necessary. This is a written resource argument, not a new
unrestricted optimization lower bound.

If separation fails, refinement stops at a budget guaranteeing the requested
absolute accuracy. For a selected hull with I nonexact edges, its physical
excess is at most I*ceil(sqrt(c))/(2S*2^p). Subtract this quantity from the
selected hull's independently evaluated lower endpoint; its upper endpoint
bounds the optimum from above. Selection error and root evaluation each
receive one quarter of the interval budget. The remaining half permits
directed rounding onto the final ordinary dyadic output grid. This reuses
the established directed-rounding certificate calculus and avoids expanded
output denominators from conservative slack subtraction. Every attempted
solve and every large intermediate remain charged.

## Exact near-tie obstruction

For any integers x>=2 and t>=1, the Lean theorem
`Precision.RunnerIsolation.ceil_sqrt_strict_gap_iff` proves

\[
 \lfloor t\sqrt{x^2-1}\rfloor+1<tx
 \quad\Longleftrightarrow\quad t\ge2x.
\]

A Pell solution x²-2y²=1 realizes these competing distances with anchor zero
and sites (y,y),(x,0). The normalized content is one. On their singleton
quota, the directed gap test needs exactly the smallest p with 2^p>=2x.
Decision precision therefore cannot have a universal constant bound even
with only two receivers. This is a sharp threshold for this certificate;
other exact comparisons can use the algebraic inequality x²-1<x² directly.

Equal irrational-cost optima give a separate obstruction: retaining two
best distinct hulls does not identify an entire exact cost class. Such
quotas may require the accuracy fallback even after a large common scaling.
No gap guarantee is asserted in the presence of a zero optimality gap.

## Controls and prospective experiment

The fixed comparison includes a direct physical-edge control: compute all
rounded physical edges once, run the same one-best geometry, and reuse the
matrix for output. It needs one root-error budget and the final output-grid
guard, without a separate numerical evaluation phase. This avoids assigning an advantage to redundant output-root
work in a weaker baseline. Normalized one-best and two-best uniform controls
and two adaptive two-best policies are compared separately. One starts with
eight fractional decision bits and doubles on failure. The other spends
the remaining capacity of a fixed 60-bit DP cost-word budget, computed from
the intrinsic maximum edge length and vertex count, then doubles on failure.
The budget is independent of a common complex scale. It is an initial
arithmetic allocation rule, not a universal cap when intrinsic geometry or
small gaps need more bits. Both policies stop at the absolute-accuracy
fallback budget.

The cohort contains two irregular integer polygons, three coprime complex
scalings of the larger polygon, an irrational tie control and a Pell near-tie
control. Inputs, policies, source hashes and repeated complete-worker jobs
must be fixed before timing. Runtime, proof bytes, all attempted solves,
DP cost-word bounds and final root/output sizes are separate resources.
All policies use a compact path-certificate format: scalar edge weights and
path costs are reconstructed by the independent checker instead of being
serialized redundantly. Prefix-cost caches avoid repeated sum evaluation.
Reconstruction and all high-precision square roots remain part of complete
verification time. Proof-size changes must therefore be assessed after this
stronger encoding control.
Equal squared lengths share a cached root, including reverse edges. The
same reconstruction rule applies to selected output roots, so numerical
root witnesses receive the same compact treatment as DP edge weights.

The permanent proof identities are `ODR-a1a7afec96575ceeaf59f27ecb91c482`
for runner-up lower bounds and `ODR-a9fc2606ba6654a4a6bc63142b33c0de` for
the exact integer-root threshold. Their mathematical sources are committed
at `2bdba0b2f07ac568e51f7079a2da6fd39da24dbc`. The generic covers are recorded
as classical formalizations. The specialized threshold's mathematical
priority remains unresolved; its arithmetic ingredients are classical.
