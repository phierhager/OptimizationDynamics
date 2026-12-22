# Extragradient, Stochastic, Feedback, Automated Lyapunov, and Physical Systems (`25.17`–`25.21`)

Formalizes the final five roadmap entries of Section 25 (`25.17`–`25.21`, closing Section 25)
on arbitrary complete real Hilbert spaces `H, H₁, H₂, U` and measure spaces `(Ω, mΩ, μp)`:

## Modules

- **`OptimizationDynamics/Systems/ExtragradientAndStochasticCerts.lean`** (`25.17`–`25.18`,
  6 `@[main_result]`):
  - `extragradient_strongly_monotone_linear_rate` (`[korpelevich1976]`): exact Korpelevich
    identity yielding linear convergence for `0 < α < 1 / L` on arbitrary real inner product spaces.
  - `extragradient_monotone_ergodic_and_fejer` (`[korpelevich1976]`): Fejér monotonicity, summable
    step energy, and `O(1 / N)` best-iterate step residual for monotone `L`-Lipschitz operators.
  - `extragradient_iqc_lmi_certificate` (`[mokhtari2020]`): `WithLp 2 (H × H)` state-space
    IQC/LMI certificate for optimistic gradient algorithms.
  - `stochastic_gd_mean_square_constant_step` (`[robbins1951]`): mean-square linear convergence
    to the `α σ² / (2 μ - α L²)` noise ball on arbitrary measure spaces.
  - `stochastic_gd_robbins_monro_supermartingale` (`[robbins1951]`): Robbins–Siegmund expectation
    telescoping, uniform `L¹` Lyapunov bound, and weighted descent summability.
  - `stochastic_algorithm_iss_mean_square_cert` (`[polyak1992]`): pointwise and Cesàro
    mean-square ISS envelopes for contractive stochastic iterations.
- **`OptimizationDynamics/Systems/FeedbackOptAndAutoLyap.lean`** (`25.19`–`25.21`,
  8 `@[main_result]`):
  - `opt_algorithm_cascade_small_gain_stability` (`[lessard2016]`): small-gain coupling condition
    `‖B₁‖ * ‖B₂‖ < (1 - γ₁) * (1 - γ₂)` yielding explicit weight `w > 0` and rate `ρ < 1`.
  - `primal_dual_saddle_feedback_dissipation` (`[khalil2002]`): passive negative feedback
    energy dissipation and uniform exponential decay for continuous-time primal-dual flows.
  - `opt_algorithm_dissipative_loop_stability` (`[khalil2002]`): discrete-time additive storage
    stability for dissipative algorithm blocks coupled with passive oracles.
  - `auto_lyapunov_discrete_certificate_check` (`[boyd2004]`): soundness of residual-tolerant
    discrete-time Lyapunov certificates (`ρ² + δ / c < 1`).
  - `auto_lyapunov_continuous_perturbation_cert` (`[rantzer1996]`): soundness of perturbed
    continuous-time Lyapunov certificates under operator errors `‖A - Â‖ ≤ Δ_A`, `‖P - P̂‖ ≤ Δ_P`.
  - `auto_lyapunov_symmetric_diag_dom_cert` (`[boyd2004]`): Gershgorin / strict diagonal
    dominance positive-definiteness and spectral-bound checker for finite symmetric matrices.
  - `feedback_opt_plant_controller_exponential_stability` (`[khalil2002]`): singular-perturbation
    composite Lyapunov stability for online feedback optimization of physical plants.
  - `feedback_opt_steady_state_tracking_bound` (`[khalil2002]`): explicit `exp(-α t)` tracking
    envelope and `O(D²)` invariant ball under bounded exogenous drift.
- **`OptimizationDynamicsTest/Systems/SystemsEGStochFBLyapPhysChecked.lean`**: concrete witnesses for all
  five entries `25.17`–`25.21` plus `#print axioms` checks for all 14 `@[main_result]` theorems.

## Bibliography

Reuses existing verified entries from `docs/references.bib`: `boyd2004`, `khalil2002`,
`korpelevich1976`, `lessard2016`, `mokhtari2020`, `polyak1992`, `rantzer1996`, and `robbins1951`
(no `docs/references.bib` edits).
