# Strong Markov Property and Multidimensional Stochastic Differential Inclusions (`4.06`, `4.22`)

This note summarizes the Lean 4 formalization completing Section 4 roadmap entries **`4.06`**
(strong Markov property) and **`4.22`** (stochastic differential inclusions) at full
multidimensional generality on branch `work/p0-sec4-markov-sdi-checked`.

## Modules Added

### Entry `4.22` — Multidimensional Stochastic Differential Inclusions
1. `OptimizationDynamics/Probability/Multidim/SteinerSelection.lean`
   - Defines `stdGaussianPi`, `supportFun`, and the `d`-dimensional Gaussian Steiner point
     `gaussianSteinerPoint`.
   - Proves Lipschitz stability in Hausdorff distance (`norm_gaussianSteinerPoint_sub_le`,
     `lipschitzWith_gaussianSteinerSelection`), Gaussian integration by parts
     (`gaussianReal_ibp_of_hasDerivRight`), and membership inside nonempty compact convex sets
     (`gaussianSteinerPoint_mem`).
2. `OptimizationDynamics/Probability/Multidim/StochasticInclusion.lean`
   - Defines `IsMultiSDISolution`, `IsGlobalMultiSDISolution`, and `NonautonomousMultiSDIData`.
   - Main results (`@[main_result]`):
     - `exists_multi_lipschitz_sdi` (`[cite aubin1984]`): finite-horizon strong existence for
       `m`-noise nonautonomous Hausdorff-Lipschitz SDIs on `MultiState d`.
     - `exists_global_multi_lipschitz_sdi` (`[cite kisielewicz2013]`): global `[0, ∞)` strong
       existence for multidimensional Hausdorff-Lipschitz SDIs.
     - `exists_predictable_control_of_multi_sdi` (`[cite aubin1984]`): multidimensional Filippov
       implicit measurable selection yielding an `ℱ.predictable`-measurable control realizing both
       drift and all `m` diffusion columns simultaneously.
     - `exists_multi_marchaud_euler_sdi` (`[cite kisielewicz2013]`): Euler–Maruyama
       approximations from closed-graph measurable selections with uniform `L²` bounds without
       Lipschitz continuity.
     - `exists_multi_marchaud_additive_sdi` (`[cite aubin1984]`): pathwise Marchaud differential
       inclusion existence with additive multidimensional Itô noise.

### Entry `4.06` — Strong Markov Property
3. `OptimizationDynamics/Probability/Multidim/StrongMarkov.lean`
   - `markov_chain_strong_markov_integrable` (`[cite kallenberg2021]`): discrete-time `L¹` strong
     Markov property on arbitrary nonempty standard Borel spaces for any a.s.-finite stopping time
     and any integrable observable (via truncation `min (g x) r` and `g⁺ - g⁻` decomposition).
   - `multiWiener_strong_markov_shift` (`[cite karatzasshreve1991]`): strong Markov shift theorem
     for canonical `m`-dimensional Brownian motion (`multiWienerShift τ` is independent of
     `hτ.measurableSpace` with law `multiWienerMeasure m`).
4. `OptimizationDynamics/Probability/Multidim/ShiftIto.lean`
   - Deterministic time-shift invariance for the canonical `m`-dimensional Wiener space and
     filtered `L²` Itô integral: `shiftFiltration`, `shiftBrownian`,
     `isOrthogonalFilteredBrownian_multiWiener_shift`, `timeShiftMap`, `shiftPredictableL2`,
     `itoProcessCLM_shift`, `itoContinuousMod_shift_ae`, and
     `IsGlobalMultiSDESolution.shift_multiWiener`.
5. `OptimizationDynamics/Probability/Multidim/SDEStrongMarkov.lean`
   - `multiAutoSol`, `multiSDESemigroup`, `multiSDESemigroup_lipschitz` (Feller continuity),
     `multiSDEKernel` (measurable Markov kernel), `multiEulerMap`, `multi_sde_markov_det_lip`
     (deterministic-time Markov property via Euler–Maruyama convergence).
   - `multi_sde_strong_markov` (`[cite karatzasshreve1991]`): continuous-time strong Markov
     property for autonomous globally Lipschitz multidimensional SDEs at any a.s.-finite stopping
     time and any strongly measurable observable with integrable `f(X_{τ+t})`.

## Regression Tests
- `OptimizationDynamicsTest/Dynamics/MultidimStochasticInclusion.lean`: 2D shifted closed-ball SDI tests
  covering all 5 `@[main_result]` theorems in `StochasticInclusion.lean` plus `#print axioms`.
- `OptimizationDynamicsTest/Probability/StrongMarkovMultidim.lean`: discrete `L¹` Markov chain test, 2D
  canonical Wiener shift test, and 2D Ornstein–Uhlenbeck SDE strong Markov test covering all 3
  `@[main_result]` theorems in `StrongMarkov.lean` and `SDEStrongMarkov.lean` plus `#print axioms`.
