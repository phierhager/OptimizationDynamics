# Independent projection order and signed-Gram geometry

The coordinate/root-count bound in [the bit-budget study](height_budget_frames.md)
applies to coordinate-realized lexicographic ordering. A classical support
direction supplies a stronger control: retain the integer coordinates and
order their indices by a separate projection. This distinction matters when
interpreting a representational bound as a computational limitation.

## Ordering without rewriting stored coordinates

For a strict convex-hull vertex at the mandatory anchor, sum the two adjacent
inward edge normals and divide the resulting integer direction v by the gcd
of its components. Every other point has positive dot product with v.
Ordering by (dot(v,z),det(v,z)) makes the anchor first, so the existing path
recurrence has one root. The recurrence's geometric predicates still use
the original coordinates. Interior and collinear cases retain a checked
axis-order control instead of assuming strict separation.

The independent checker transports the certificate through
T(x,y)=(v_x x+v_y y,v_x y-v_y x), whose determinant and squared-length scale
are N(v)>0, then invokes the existing weighted-path checker. This reuses its
dominating-label proof without changing the old engine or checker sources.
The transport is temporary checker work, not a rewritten producer frame.

Stored-coordinate height, sort-key height and checker-coordinate height are
separate counters. In particular, one root with unchanged 10- or 15-bit
Gaussian coordinates does not imply unchanged intermediate or verification
precision. This projection control bypasses the earlier coordinate-realized
domain; it does not contradict the theorem proved for that domain.

## Integral signed-Gram frames

Clear rational offsets by S, denote them z_i in the Gaussian integers, and
let c be the gcd of their squared distances, including the anchor. The
norm-content theorem gives a Gaussian gcd g with N(g)=c. Since every
z_i=g q_i, the Hermitian product z_i conjugate(z_j) is c times a Gaussian
integer. Thus c divides both its real and imaginary parts. The new lemma
`GaussianInt.pointContent_dvd_mul_star` formalizes this divisibility.

Choose a nonzero reference z_r of smallest norm, breaking ties by receiver
index. Without computing g, form the integer coordinates

\[
 R_i=\bigl(\operatorname{dot}(z_i,z_r)/c,
            \det(z_r,z_i)/c\bigr).
\]

Write n_r=N(z_r)/c. Norm multiplicativity gives

\[
 N(R_i-R_j)=n_r\,N(z_i-z_j)/c.
\]

The existing integer cost d_ij=sqrt(N(z_i-z_j)/c) therefore has the checked
metric factor n_r in this new geometry. All selected physical prices retain
the single scalar sqrt(c)/(2S) times integer perimeter. The construction
uses ordinary integer arithmetic and a reference product per point, without
a Gaussian gcd. The implementation also removes the ordinary coordinate
gcd d from R and checks that d² divides n_r, leaving metric factor n_r/d².
Indeed the Gaussian gcd of the raw R_i has norm n_r, so a common real
divisor has its square dividing n_r. An ordinary real-coordinate-gcd frame
of the original offsets is retained as a cheaper competing normalization.

`GaussianInt.pointContent_image_mul` proves c(aP)=N(a)c(P). Consequently
R_i is invariant under multiplication of every offset by a common nonzero
Gaussian integer a: its numerator and denominator acquire the same factor
N(a), and the chosen reference index is unchanged. This removes arbitrarily
large common complex factors from subsequent geometric predicates. Input
processing, content calculation, metric verification and large numerical
outputs still depend on the original bit height.

The two new lemmas are classical algebraic consequences of the norm-content
identity, norm multiplicativity and finite-gcd calculus. No originality is
claimed for that normalization calculus or for support-direction ordering.
These controls are used to test algorithmic interpretations of the earlier
arithmetic connection.

Their permanent identities are `ODR-499c0878fe335960831096236b63f6fb`
(`pointContent_dvd_mul_star`) and `ODR-91834193de6b590882592ae6b1f4f119`
(`pointContent_image_mul`). Both proofs are committed at
`7e857a7c3db118991941a2b1e552965b0538029c`; the registry classifies them as
literature formalizations with originality not claimed. Previous theorem
identities, proof revisions and publication records are retained.

## A dimension-three obstruction

The full-content divisibility is specific to the integer plane. In three
dimensions take z=(1,1,0) and w=(1,0,1). Their two squared norms and squared
difference are all two, while dot(z,w)=1. Dividing their Gram matrix by c=2
produces an off-diagonal half-integer. `GaussianGram.lean` checks the complete
numerical counterexample. No integral-frame conclusion in higher-dimensional
spectral spaces follows from the planar result.

## Controlled experiment

The fixed comparison uses six policies: the previous oriented distance and
joint Gaussian controls, and independently projected original, real-gcd,
Gaussian and signed-Gram frames. Four common-radical examples retain both
anchor conventions. Three additional 32-site cases multiply the reselected
anchor instance by

\[
 a_L=(2^L+1)+i(3\,2^L-1),\qquad L=128,512,2048.
\]

The two components are coprime: their combination 3 Re(a_L)-Im(a_L)=4 and
Re(a_L) is odd. Ordinary coordinate gcd cannot remove this growing common
complex factor. Gaussian and signed-Gram controls both remove it from their
geometric coordinates. Pell and generic-cloud recognition failures remain
negative controls with their complete uniform fallback work.

All methods use the same frozen path recurrence. A certificate digest
expressed in original receiver identifiers compares normalized edge costs,
retained labels and quota profiles. Matching digests control for the actual
path work instead of treating the number of roots as a sufficient proxy.

Every run includes generation, preprocessing, projection, the oracle,
independent checking and proof serialization. Numerical output magnitude is
charged through numerator, denominator and root-unit bit heights; a constant
fractional root budget must not conceal growing integer output size. All
negative observations and complete certificates must be retained. Published
geometric alternatives and applications remain separate validation gaps.
