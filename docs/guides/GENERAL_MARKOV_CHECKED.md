# General-state Markov chains: invariant distributions, irreducibility, periods, and Poisson equations

This note records the general measurable state-space Markov kernel formalization upgrading
Section 4 entries `4.07`, `4.08`, and `4.14` to arbitrary measurable spaces `(S, 𝒮)` with no
topology, Feller continuity, compactness, separability, or countably generated σ-algebra
assumed (nor even `MeasurableSingletonClass S`).

## Modules

- [`GeneralIrreducibility.lean`](../../OptimizationDynamics/Probability/GeneralIrreducibility.lean) (`4.08`):
  - `Kernel.IsPosIrreducible`, positive-time and standard geometric resolvent characterizations
    (`Kernel.isIrreducible_iff_resolvent_pos`, `Kernel.isPosIrreducible_iff_posResolvent_pos`).
  - `Kernel.maximalIrreducibilityMeasure φ K` following [meyntweedie2009], Proposition 4.2.2:
    probability normalization, `φ ≪ ψ`, `ψ`-irreducibility, maximality (`μ ≪ ψ` for every
    irreducibility measure `μ`), and `ψ ≪ π` for every nonzero invariant measure `π`.
  - Absorbing sets (`Kernel.IsAbsorbing`), power invariance, and `φ`-nullity of complements.
  - Small and petite sets (`Kernel.IsSmallSet`, `Kernel.IsPetiteSet`), inclusion into petite
    sets, pullback closure, self-minorization additive closure, and induced irreducibility.
  - Strict `d`-cycles (`Kernel.IsDCycle`), power cycling, divisor reduction (`IsDCycle.of_dvd`),
    and elimination of nontrivial cycles by a `(1, α, ν)`-small set with `ν C > 0`.
  - `Kernel.setGcd`, Schur's lemma for positive additive subsemigroups of `ℕ`, and the exact
    aperiodicity equivalence `Kernel.smallSetPeriod_eq_one_tfae`.
- [`FinitePeriod.lean`](../../OptimizationDynamics/Probability/FinitePeriod.lean) (`4.08`):
  - Finite state return-time sets `stateReturnSet K s` and periods `statePeriod K s`, proved
    identically equal to `Kernel.returnTimeSet (toKernel hK) {s} (Measure.dirac s)` and
    `Kernel.smallSetPeriod (toKernel hK) {s} (Measure.dirac s)`.
  - Period class property for irreducible finite chains (`statePeriod_eq_of_irreducible`).
  - Exact `d`-cycle partition (`exists_exact_dCycle_of_irreducible`) and full five-way
    aperiodicity equivalence (`irreducible_aperiodic_tfae`): `statePeriod = 1`,
    `Matrix.IsPrimitive`, eventual strict positivity of all matrix powers, consecutive return
    times, and absence of nontrivial strict `d`-cycles partitioning `S`.
- [`GeneralInvariant.lean`](../../OptimizationDynamics/Probability/GeneralInvariant.lean) (`4.07`):
  - Weighted Hairer–Mattingly test functions (`Kernel.IsHMTest`) and metric
    (`Kernel.hairerMattinglyDist`) with shift-bound extraction, moment upper bound, and
    setwise total-variation dominance ([hairer2011], Theorem 1.3).
  - Explicit parameter construction (`Kernel.exists_hmParams`) covering both `B > 0` and
    `B = 0`, and exact one-step/iterated contraction (`hairerMattinglyDist_comp_le`,
    `hairerMattinglyDist_pow_le`).
  - Total-variation completeness of probability measures on arbitrary measurable spaces via
    `L¹(λ)` completeness against `λ = ∑' n, 2^{-(n+1)} μ n`.
  - `Kernel.exists_unique_invariant_of_drift_minorization`: invariant probability existence,
    explicit finite `V`-moment bound `∫⁻ V dπ ≤ B / (1 - γ)`, **global uniqueness** among all
    invariant probability measures (with no moment assumption on competitors), and explicit
    geometric convergence rate in `hairerMattinglyDist`.
  - Corollaries for indicator-form Foster–Lyapunov drift `P V ≤ γ V + b 1_C`, uniform Doeblin
    minorization (`exists_unique_invariant_of_doeblin`), and `m`-step (possibly periodic)
    minorization (`exists_unique_invariant_of_drift_pow_minorization`).
- [`GeneralPoisson.lean`](../../OptimizationDynamics/Probability/GeneralPoisson.lean) (`4.14`):
  - `Kernel.generalPoissonBias` (centered Green series) and geometric `V`-weighted decay
    (`abs_pow_integral_sub_invariant_le`).
  - `Kernel.exists_unique_poisson_of_drift_minorization` ([meyntweedie2009], Theorem 17.4.2):
    measurability, `V`-norm regularity `|g x| ≤ C * c * (1 + V x)`, centering `∫ g dπ = 0`,
    exact pointwise Poisson equation `g x - ∫ g d(K x) = f x - ∫ f dπ`, and uniqueness up to
    additive constants among all measurable `V`-bounded solutions.
  - Expected occupation-sum telescoping (`general_poisson_expected_sum_identity`), bounded
    Doeblin specialization (`exists_unique_poisson_of_doeblin`), and `m`-step (possibly
    periodic) minorization solver via a finite orbit of the powered Green series
    (`exists_unique_poisson_of_drift_pow_minorization`).

## Regression tests

- [`OptimizationDynamicsTest/Probability/GeneralIrreducibility.lean`](../../OptimizationDynamicsTest/Probability/GeneralIrreducibility.lean):
  deterministic 3-cycle (`statePeriod = 3`, `smallSetPeriod = 3`, non-primitive), zero-diagonal
  3-state chain with return times `{2, 3}` (`statePeriod = 1`, primitive), constant kernel on
  `ℝ`, and `setGcd` on `{2, 3}` and `{4, 6}`.
- [`OptimizationDynamicsTest/Probability/GeneralInvariantPoisson.lean`](../../OptimizationDynamicsTest/Probability/GeneralInvariantPoisson.lean):
  genuinely discontinuous non-Feller kernel on `ℝ` (`x ↦ 0` on `|x| ≤ 2`, `x ↦ x / 2` outside)
  recovering the unique invariant law `δ₀` and unbounded `V`-norm Poisson solution for
  `f(x) = |x|`, plus Doeblin Poisson existence on `ℝ`.
