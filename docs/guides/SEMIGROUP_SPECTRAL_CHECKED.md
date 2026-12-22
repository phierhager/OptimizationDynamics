# Semigroup, Spectral Stability, Indirect Lyapunov, and Crandall–Liggett Formalization

This note documents the Lean 4 formalizations completing roadmap entries `3.15` (spectral-radius
and continuous-time spectral stability), `3.16` (discrete and continuous-time indirect Lyapunov
stability and instability), and `3.25` (general Banach-space Crandall–Liggett exponential
generation) at Banach- and Hilbert-space generality.

## Modules

- [`OptimizationDynamics/Operator/Accretive.lean`](../../OptimizationDynamics/Operator/Accretive.lean):
  Accretive, `ω`-accretive, m-accretive, and `ω`-m-accretive multivalued operators on arbitrary
  real normed and Banach spaces, duality map characterization, Yosida approximations, resolvent
  identities, and the monotone-to-accretive bridge.
- [`OptimizationDynamics/Dynamics/CrandallLiggett.lean`](../../OptimizationDynamics/Dynamics/CrandallLiggett.lean):
  Full Banach-space Crandall–Liggett exponential generation theorem for arbitrary `ω`-m-accretive
  multivalued operators on arbitrary real Banach spaces (no Hilbert inner product or domain
  convexity assumptions), uniform convergence on `[0, T]`, sharp `exp (ω * t)` semigroup bound,
  joint continuity, and `Flow NNReal (closure A.opDomain)` packaging.
- [`OptimizationDynamics/Dynamics/SpectralStability.lean`](../../OptimizationDynamics/Dynamics/SpectralStability.lean):
  Real Banach space complexification with exact Taylor norm (`‖T_ℂ‖ = ‖T‖`), real discrete
  spectral-radius stability, bicommutant spectral mapping `spectrum ℂ (exp a) = exp '' spectrum ℂ a`,
  bounded-generator Hurwitz equivalence on complex and real Banach spaces, `C₀`-semigroups with
  automatic exponential growth bounds, vector-valued Plancherel `L²` inequality (via Gaussian
  regularization and Fatou's lemma, valid on non-separable Hilbert spaces), and the
  Gearhart–Prüss–Huang exponential stability theorem.
- [`OptimizationDynamics/Dynamics/IndirectLyapunov.lean`](../../OptimizationDynamics/Dynamics/IndirectLyapunov.lean):
  Real Banach discrete linearization stability, abstract discrete and continuous-time Chetaev
  instability theorems, Banach-space spectral-splitting instability (no renorming) for discrete
  iterations and continuous-time ODEs `x' = A x + g(x)`, Duhamel's formula and continuous-time
  indirect Lyapunov exponential stability on complex and real Banach spaces, infinite-dimensional
  Hilbert-space Lyapunov quadratic instability, and finite-dimensional discrete and continuous
  indirect Lyapunov instability without spectral-gap assumptions.

## Tests

- [`OptimizationDynamicsTest/Dynamics/CrandallLiggettTest.lean`](../../OptimizationDynamicsTest/Dynamics/CrandallLiggettTest.lean):
  Verifies `mildEvolution` for `A(x) = {-ω • x}` (arbitrary `ω : ℝ`) on arbitrary real Banach
  spaces and for a diagonal `0`-m-accretive operator on non-Hilbert `(Fin 2 → ℝ, ‖·‖_∞)`.
- [`OptimizationDynamicsTest/Dynamics/SpectralStabilityTest.lean`](../../OptimizationDynamicsTest/Dynamics/SpectralStabilityTest.lean):
  Verifies exact Taylor-norm isometry on a nonnormal operator, real damped rotation conjugate
  symmetry of `spectrum ℂ (complexifyCLM A)`, and Hurwitz stability on infinite-dimensional
  `ℓ²(ℕ; ℝ)`.
- [`OptimizationDynamicsTest/Dynamics/IndirectLyapunovTest.lean`](../../OptimizationDynamicsTest/Dynamics/IndirectLyapunovTest.lean):
  Verifies nonlinear continuous-time exponential stability for damped rotation, infinite-dimensional
  Hilbert quadratic instability on `ℓ²(ℕ; ℝ)`, and finite-dimensional discrete spectral instability
  with a center eigenvalue (`1`) and an unstable eigenvalue (`2`).

## Main Results

### `3.25` — Accretive Operators and Crandall–Liggett Generation

| Lean declaration | Result |
| --- | --- |
| `SetValuedOperator.IsAccretive.isMAccretive_of_surjective` | Single-step range surjectivity implies m-accretivity on real Banach spaces |
| `SetValuedOperator.isOmegaMAccretive_iff_shift` | Shift equivalence between `ω`-m-accretivity and `0`-m-accretivity |
| `SetValuedOperator.IsOmegaAccretive.crandallLiggett_mesh_comparison` | Discrete Crandall–Liggett mesh comparison inequality |
| `SetValuedOperator.IsOmegaMAccretive.euler_time_error` | Implicit Euler time-discretization error bound |
| `SetValuedOperator.IsOmegaMAccretive.crandall_liggett_uniform_euler_convergence` | Uniform convergence of `(I + (t/n) A)⁻ⁿ x` on `[0, T]` |
| `SetValuedOperator.IsOmegaMAccretive.crandall_liggett_exponential_formula` | Crandall–Liggett exponential formula on `cl(D(A))` |
| `SetValuedOperator.IsOmegaMAccretive.mildEvolution_norm_sub_le` | Sharp `exp (ω * t)` Lipschitz bound for all `ω : ℝ` |
| `SetValuedOperator.IsOmegaMAccretive.mildEvolution_add` | Semigroup law `S(s + t) x = S(s) (S(t) x)` on `cl(D(A))` |

### `3.15` — Real Complexification, Hurwitz, and Gearhart–Prüss Stability

| Lean declaration | Result |
| --- | --- |
| `OptimizationDynamics.real_linear_spectral_stability` | Real Banach `r(T_ℂ) < 1 ↔` uniform geometric stability |
| `OptimizationDynamics.spectrum_exp_eq` | Spectral mapping `σ(exp a) = exp(σ(a))` in complex Banach algebras |
| `OptimizationDynamics.complex_bounded_hurwitz_iff` | Complex Banach `Re(σ(A)) < 0 ↔ ‖exp (t A)‖ ≤ M e^{-α t}` |
| `OptimizationDynamics.real_bounded_hurwitz_iff` | Real Banach `Re(σ(A_ℂ)) < 0 ↔ ‖exp (t A)‖ ≤ M e^{-α t}` |
| `OptimizationDynamics.gearhart_pruss_exp_stable` | Gearhart–Prüss–Huang exponential stability on complex Hilbert spaces |

### `3.16` — Discrete and Continuous-Time Indirect Lyapunov Methods

| Lean declaration | Result |
| --- | --- |
| `OptimizationDynamics.nonlinear_real_spectral_stability` | Real Banach discrete nonlinear geometric stability from `r(T_ℂ) < 1` |
| `OptimizationDynamics.discrete_chetaev_instability` | Discrete-time Chetaev instability on arbitrary real normed spaces |
| `OptimizationDynamics.continuous_chetaev_instability` | Continuous-time Chetaev instability on arbitrary real normed spaces |
| `OptimizationDynamics.discrete_splitting_instability` | Discrete Banach instability under exponential spectral dichotomy |
| `OptimizationDynamics.continuous_splitting_instability` | Continuous Banach instability under exponential spectral dichotomy |
| `OptimizationDynamics.real_continuous_linearization_exp_stability` | Real Banach continuous-time indirect Lyapunov exponential stability |
| `OptimizationDynamics.complex_continuous_linearization_exp_stability` | Complex Banach continuous-time indirect Lyapunov exponential stability |
| `OptimizationDynamics.hilbert_lyapunov_quadratic_instability` | Infinite-dimensional Hilbert quadratic Lyapunov instability |
| `OptimizationDynamics.finiteDim_discrete_spectral_instability` | Finite-dimensional discrete instability without spectral-gap assumption |
| `OptimizationDynamics.finiteDim_continuous_spectral_instability` | Finite-dimensional continuous instability without spectral-gap assumption |

## Scope Boundaries

- `3.15`: Covers discrete spectral-radius stability on complex and real Banach spaces, exact
  spectral mapping and Hurwitz equivalence for bounded generators on complex and real Banach
  spaces, automatic exponential growth bounds for general `C₀`-semigroups, and the
  Gearhart–Prüss–Huang theorem on arbitrary (including non-separable) complex Hilbert spaces from
  a uniformly bounded resolvent family on `{z : ℂ | 0 ≤ z.re}`.
- `3.16`: Covers discrete and continuous-time stability on arbitrary real and complex Banach
  spaces, abstract Chetaev instability, Banach-space spectral-splitting instability (without
  renorming), infinite-dimensional Hilbert quadratic instability, and finite-dimensional spectral
  instability with no spectral-gap assumption (allowing arbitrary Jordan blocks, complex conjugate
  pairs, and center eigenvalues).
- `3.25`: Covers arbitrary `ω`-m-accretive multivalued operators (`ω : ℝ`) on arbitrary real
  Banach spaces with no inner-product, reflexivity, or domain-convexity assumptions.

## References

- [barbu2010]
- [chetaev1961]
- [crandall1971]
- [daleckii1974]
- [engel2000]
- [gearhart1978]
- [huang1985]
- [khalil2002]
- [pazy1983]
- [pruss1984]
