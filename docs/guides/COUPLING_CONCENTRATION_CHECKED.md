# Maximal Couplings, Nonproper/Harris Wasserstein Mixing, and Harris Concentration (`4.11`, `4.13`, `4.18`)

This note summarizes the Lean 4 formalization upgrading Section 4 roadmap entries **`4.11`**
(Wasserstein mixing bounds), **`4.13`** (coupling methods), and **`4.18`** (concentration under
Markovian sampling) from `Partial` to `Checked` on branch
`work/p0-sec4-coupling-concentration-checked`.

## Modules Added

### Entry `4.13` — Maximal Couplings and Measurable Coupling Selection
1. `OptimizationDynamics/Foundations/Probability/Kernel/MaximalCoupling.lean`
   - Defines `tvEDist`, `measureOverlap`, `maximalCoupling`, `kernelOverlap`, `kernelResL`,
     `kernelResR`, `maximalCouplingKernel`, and `maximalPairCouplingKernel`.
   - Proves exact Dobrushin/Thorisson maximal coupling on arbitrary measurable spaces (and for
     Markov kernels under `[MeasurableSpace.CountableOrCountablyGenerated α γ]`):
     - `tvEDist_le_coupling_offdiag` (`[thorisson2000]`)
     - `maximalCoupling_offdiag_eq_tvEDist` (`[thorisson2000]`)
     - `dobrushin_tvEDist_comp_le` (`[thorisson2000]`)
     - `exists_measurable_optimal_coupling_kernel` (`[thorisson2000]`): measurable optimal
       Wasserstein-1 coupling selection on compact metric spaces via `exists_measurable_minimizer`.

### Entry `4.11` — Nonproper and Noncontractive Harris Wasserstein Mixing
2. `OptimizationDynamics/Convergence/MarkovChain/HarrisWasserstein.lean`
   - `randomMap_nonproper_invariant_wasserstein_mixing` (`[diaconis1999]`): Letac / Diaconis–
     Freedman backward iteration on `Measure.infinitePi` constructs the unique finite-first-moment
     invariant law and proves geometric `W₁` mixing and weak convergence on **nonproper** complete
     separable metric Borel spaces (covering infinite-dimensional Hilbert/Banach spaces).
   - `harris_wasserstein_mixing` (`[hairer2011]`): Hairer–Mattingly weighted transport distance
     `hmWassersteinEDist V β` contraction via `maximalPairCouplingKernel` on any nonempty
     countably generated measurable space with measurable diagonal (no topology, Feller continuity,
     or contractivity assumed).
   - Corollaries `harris_bounded_metric_wasserstein_mixing` (noncontractive ordinary `W₁` mixing)
     and `harris_trajectory_wasserstein_mixing` (mixing for `markovMarginal` path laws).

### Entry `4.18` — General Harris-Chain and Unbounded Markovian Concentration
3. `OptimizationDynamics/Convergence/MarkovChain/HarrisConcentration.lean`
   - Composes `GeneralPoisson` (`4.14`), `GeneralInvariant` (`4.07`), `SharpFreedman` (`4.16`),
     `SubexpBernstein` (`4.16`), `SelfNormalizedSubGaussian` (`4.17`), and `VectorSelfNormalized`
     (`4.17`):
     - `markovChain_doeblin_hoeffding_concentration` (`[meyntweedie2009]`): arbitrary standard-Borel
       Doeblin Hoeffding bound removing `[Finite S]`.
     - `markovChain_doeblin_freedman_sharp` (`[freedman1975]`): sharp two-sided time-uniform
       Freedman bound with exact constant `1/3` for Doeblin chains.
     - `markovChain_harris_subexp_concentration` (`[meyntweedie2009]`): finite-sample empirical
       average tail bound for **unbounded** `V`-norm observables `|f x| ≤ c (1 + V x)` on general
       Harris chains via `conditional_subexp_freedman_two_sided` and a Lyapunov endpoint Markov
       bound from `markovChain_trajectory_drift_le`.
     - `markovChain_harris_self_normalized_bound` (`[abbasiyadkori2011]`): time-uniform
       self-normalized concentration for unbounded `V`-norm observables.
     - `markovChain_harris_vector_self_normalized_bound` (`[abbasiyadkori2011]`): time-uniform
       `d`-dimensional vector Abbasi–Yadkori bound for Harris Poisson innovations.

## Regression Tests
- `OptimizationDynamicsTest/Probability/CouplingMixingChecked.lean`: tests maximal coupling attainment,
  Dobrushin contraction, measurable optimal coupling selection, nonproper `lp` contraction, and
  non-Feller Harris weighted Wasserstein mixing + `#print axioms`.
- `OptimizationDynamicsTest/Probability/HarrisConcentrationChecked.lean`: tests all 5 `@[main_result]`
  concentration bounds on concrete standard-Borel chains + `#print axioms`.
