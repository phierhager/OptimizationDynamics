# Cross-Field Equivalences, `ForMathlib` Staging, and Regression (`26.20–26.22`, `27.04`, `27.21`)

Covers final-wave roadmap entries **`26.20`**, **`26.21`**, **`26.22`**, **`27.04`**, and
**`27.21`** (`Unassessed` → `Checked`), reusing existing `MultidimLangevinInvariance`,
`HilbertSampling`, `WassersteinDifferentiability`, `ContinuousPotentialControl`, `VariationalMFG`,
`AlgorithmIQCCertificates`, and `CircleCriterionIQC` with zero edits to `docs/references.bib` or
shared index files.

## 1. `26.20` — Langevin dynamics ↔ Wasserstein-2 gradient flows
**Module:** `OptimizationDynamics/Transport/LangevinWassersteinBridge.lean`
- `OptimizationDynamics.Transport.langevin_gibbs_invariant_eq_free_energy_minimizer`
  (`[jordan1998]`): exact Boltzmann–Gibbs free-energy identity equating
  `∫ U dμ + ∫ (llr μ π + log (gibbsDensity U)) dμ = KL(μ ‖ π) - log Z_U`, and `iff` linking
  continuous-time Langevin invariance (`multidimLangevin_exists_unique_invariant_gibbs`) to
  `KL(μ ‖ π) = 0`.
- `OptimizationDynamics.Transport.langevin_ula_w2_gradient_flow_contraction`
  (`[durmusmoulines2019]`): couples arbitrary separable-Hilbert ULA geometric `W₂` contraction
  (`hilbert_ula_contractive_convergence`) with finite-dimensional `8 (L / m) √(d h)` discretization
  tracking (`multidim_ula_vs_langevin_from_gibbs_le`).
- `OptimizationDynamics.Transport.jko_step_euler_lagrange_and_energy_dissipation`
  (`[ambrosio2008]`): unconditional energy monotonicity, telescoping discrete action bound
  `(2 τ)⁻¹ ∑ W₂(ρ_{k+1}, ρ_k)² ≤ F(ρ_0) - Fmin`, and optimal-coupling `W₂` Taylor bound
  (`potential_energy_wasserstein_taylor`) on arbitrary separable real inner product spaces `H`.
- `OptimizationDynamics.Transport.fokker_planck_potential_energy_dissipation` (`[villani2009]`):
  exact H-theorem energy-dissipation identity `F(0) - F(T) = ∫_0^T ∫ ‖v_t‖² dρ_t` on arbitrary
  measurable state spaces `E` and normed velocity spaces `H`.

## 2. `26.21` — Mean-field control ↔ measure-space optimization
**Module:** `OptimizationDynamics/Game/MeanField/MFCMeasureOptBridge.lean`
- `OptimizationDynamics.MFCBridge.mfc_social_opt_iff_potential_measure_min_and_vi`
  (`[carmona2018]`): equivalence among MFC social-cost minimization, measure-space potential
  minimization, marginal-cost equilibrium, and `IsMeasureMFGVI` on compact Polish `(X, A)`.
- `OptimizationDynamics.MFCBridge.mfc_measure_space_vi_uniqueness` (`[lasry2007]`): strict
  Lasry–Lions monotonicity uniqueness of measure-space VI solutions on arbitrary measurable `Y`.
- `OptimizationDynamics.MFCBridge.mfc_exists_social_optimal_measure_minimizer` (`[carmona2018]`):
  existence of population-consistent global social optima and simultaneous potential minimizers.
- `OptimizationDynamics.MFCBridge.mfc_hilbert_pontryagin_iff_wasserstein_stationarity`
  (`[carmona2018]`): Hilbert-space McKean–Vlasov Fréchet derivative and Pontryagin variational
  inequality via the lifted Wasserstein-2 Lions derivative (`hilbert_mckean_vlasov_hasFDerivAt`).

## 3. `26.22` — Algorithm convergence ↔ feedback stability
**Module:** `OptimizationDynamics/Systems/AlgConvergenceFeedbackBridge.lean`
- `OptimizationDynamics.Systems.gd_linear_convergence_iff_lure_circle_stability`
  (`[lessard2016]`): exact `IsSectorGrad ↔ InSector` equivalence, sharp LMI contraction
  `ρ = max |1 - α m| |1 - α L|`, and converse quadratic objective-gap decay from closed-loop
  exponential stability on arbitrary real inner product spaces `H`.
- `OptimizationDynamics.Systems.heavy_ball_convergence_iff_lure_iqc_stability` (`[lessard2016]`):
  bridges Polyak's heavy-ball iteration to the 2-state `WithLp 2 (H × H)` Lur'e feedback loop.
- `OptimizationDynamics.Systems.nesterov_convergence_iff_lure_iqc_stability` (`[lessard2016]`):
  bridges Nesterov's accelerated method to the 2-state `WithLp 2 (H × H)` Lur'e feedback loop with
  strict speedup `1 - 1 / √κ < ((κ - 1) / (κ + 1))²` for all `κ ≥ 16`.
- `OptimizationDynamics.Systems.contractive_operator_iff_small_gain_feedback_stability`
  (`[megretski1997]`): bidirectional equivalence between `γ`-contraction and small-gain error
  feedback stability on arbitrary normed additive commutative groups `E`, yielding linear decay
  and finite-gain `ℓ²` bound `∑_{k < N} ‖e_k‖² ≤ (1 - γ²)⁻¹ ‖e_0‖²`.

## 4. `27.04` — `ForMathlib` upstream staging audit
- `scripts/audit_formathlib_upstream.py` + `scripts/tests/test_audit_formathlib_upstream.py` +
  `docs/FORMATHLIB_UPSTREAM_STAGING.md`: exact scan of all 299 `ForMathlib/` modules (157 pure
  mathlib-ready, 138 metadata-only, 4 mathematical upward blockers, 0 missing SPDX, 0 missing
  `module`, 0 forbidden code tokens).

## 5. `27.21` — Cross-field equivalence regression suite
- `OptimizationDynamicsTest/Unification/CrossFieldEquivalencesRegression.lean`: concrete non-vacuous witnesses
  for `26.20`, `26.21`, and `26.22`, plus `#print axioms` verification for all 12 new
  `@[main_result]` theorems (strictly `[propext, Classical.choice, Quot.sound]`).
