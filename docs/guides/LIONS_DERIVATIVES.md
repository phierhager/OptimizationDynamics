# Actual real law lifts and Lions derivatives

[Lions](../../OptimizationDynamics/Game/MeanField/Lions.lean) works on the existing
native `WassersteinTwoProbability (0 : ℝ)` domain. An admissible law is any real
probability with finite second moment. Square-integrable random variables use
native `Lp ℝ 2 P` under an original native probability `P`.

## Original laws and native L² geometry

`law P X` is the actual push-forward `P.map X`. Native L² integrability derives
its finite second moment. The joint sampled law of `(X,Y)` has exactly those
two original marginals. Its quadratic displacement bounds the existing
transport infimum, proving

`dist (law P X) (law P Y) ≤ ‖X-Y‖`.

Thus the law map is one-Lipschitz into the already constructed W2 metric.
The original probability, coupling infimum and metric are preserved.

For every original P2 law `μ`, its original finite moment proves that the
identity is in native L² under `μ`. `identityVariable μ` is the constructed
identity class; its law is exactly `μ`. First- and second-moment integrability
are derived from the same original hypothesis. These facts cover arbitrary
real P2 laws, including nonatomic laws and laws without bounded support.

## Coherent native law derivatives

`HasLiftDerivativeAt P U X G` is the actual native Fréchet derivative of
`Y ↦ U (law P Y)` at `X`, represented by the native bounded inner-product
functional `H ↦ ⟪G,H⟫`. `HasLionsDerivativeAt U μ g` requires that every L²
realization `X` of `μ` has such a derivative with `G = g ∘ X` almost everywhere.
Its field `lift` quantifies over sample spaces in Lean's `Type`, including
atomic spaces. The law-map lemmas themselves are universe polymorphic.

The canonical identity realization makes the contract nonvacuous for every
original law. It also derives native `MemLp g 2 μ` and proves uniqueness of
`g` almost everywhere under `μ`, using native Fréchet derivative uniqueness and
inner-product separation. Values away from the law's support are not asserted
unique. Equivalence with a definition on one fixed atomless reference space is
further scope.

The original integral functionals have computed derivatives:

| Original law functional | Actual native L² lift | Lions derivative at `μ` |
| --- | --- | --- |
| `mean μ = ∫ x dμ` | Native bounded L² mean | `g(x)=1` |
| `secondMoment μ = ∫ x² dμ` | `‖X‖²` | `g(x)=2x` |
| `variance μ = ∫ x² dμ - (∫ x dμ)²` | `‖X‖² - mean(X)²` | `g(x)=2(x-mean μ)` |

Native integration and squared-norm differentiation prove these identities and
construct the actual L² gradients. The probability mean bound also proves that
variance is nonnegative on the entire original P2 domain. The sum rule adds
coherent gradients. For a scalar `φ` with actual derivative `a` at `U μ`, the
chain rule gives gradient `a*g` for `φ ∘ U`.

## Actual transport perturbations

For any native `V ∈ L²(μ)` and any real `t`, `transportPath μ V t` is a constructed
P2 law with exact original measure

`μ.map (fun x ↦ x + t*V(x))`.

Native L² closure derives its finite moment, and the original W2 bound is

`dist (transportPath μ V t) μ ≤ |t| ‖V‖₂`.

Any coherent derivative gives the actual scalar directional formula

`d/dt U(transportPath μ V t)|_(t=0) = ∫ g(x)V(x) dμ`.

This permits arbitrary native square-integrable displacements, with their
measurability and integrability intrinsic to the native L² type. The proof uses
the constructed canonical realization, the original gradient representative,
and native derivative composition along its actual affine L² path.

## Independent regressions

[The regression](../../OptimizationDynamicsTest/Game/Lions.lean) starts from the original
equal-weight law at `1` and `3`. Its actual mean, second moment and variance are
`2`, `5` and `1`. All real dilation paths have exactly the atoms `1+t` and
`3+3t`; their variance and second-moment polynomials are `(1+t)²` and
`5(1+t)²`. The actual transport-direction theorems yield derivatives `2` and
`10` at zero.

Translations have exactly the atoms `1+t` and `3+t`, constant variance `1`, and
second moment `5+4t+t²`. Their actual variance derivative is zero and their W2
displacement is bounded by `|t|`. Sum and nonlinear scalar-chain instances are
checked. Every Dirac law has zero actual variance. Almost-everywhere uniqueness
rejects the probability-weight first variation `x²-2 mean(μ)x` as a Lions spatial
derivative: at a positive-mass atom it differs from `2(x-mean μ)`.

## Provenance and remaining scope

All nine headlines are labelled folklore. The proofs reuse native Lp quotient
functions, native inner products, finite-moment integrability, actual mapped
measures, the existing coupling infimum and W2 metric, and standard native
Fréchet/one-dimensional calculus. The gradients and canonical realization are
constructed from original data. No new axiom or admission is introduced.

Entries 20.20 and 20.21 advance Open→Partial; P2 becomes 2 Checked, 39 Partial,
23 Open. This is scalar real-state calculus with the stated all-realizations
contract. Vector/Hilbert-state Lions calculus, higher derivatives, a fixed
atomless-reference equivalence, general intrinsic Wasserstein tangent calculus
and expansions, derivatives of nonlinear law evolutions, and master/common-noise
PDE systems remain. No PDE or finite-particle conclusion is credited here.
