# General LTI Systems, Stability, Lyapunov Equations, and Dissipativity (`25.01`–`25.05`)

This guide documents the Lean 4 formalization of Section 25 entries **`25.01`–`25.05`** on
arbitrary complete real Hilbert spaces `H`, `U`, `Y` (zero finite-dimensionality restrictions).

## Modules

- **`25.01`–`25.02` — [`LTIStateSpace.lean`](../../OptimizationDynamics/Systems/LTIStateSpace.lean)**
  Reuses `ltiTrajectory` from `OptimizationDynamics.OptimalControl.LinearSystems`:
  - `lti_state_output_solution`: continuous-time existence, uniqueness, semigroup property, and
    impulse-response output convolution `[khalil2002]`.
  - `lti_discrete_state_convolution`: discrete-time state/output Markov-parameter convolution.
  - `lti_similarity_invariance`: invariance under arbitrary boundedly invertible state
    equivalences `T : H ≃L[ℝ] H'`.
  - `lti_transfer_function_laplace`: Laplace transform convergence and exact identity with the
    operator-valued resolvent transfer function `C ∘ (s I - A)⁻¹ ∘ B + D` `[zhou1996]`.
  - `lti_discrete_transfer_function_z`: z-transform Neumann series convergence and resolvent
    transfer-function identity `[zhou1996]`.
  - `lti_transfer_function_series_interconnect`: exact block-triangular resolvent and series
    interconnection product law `G_{series} = G₂ ∘ G₁` `[zhou1996]`.

- **`25.03`–`25.04` — [`SchurHurwitzLyapunov.lean`](../../OptimizationDynamics/Systems/SchurHurwitzLyapunov.lean)**
  Reuses `IsHurwitz`, `exp_decay_of_lyapunov_inequality`, and `lyapunov_stability_iff` from
  `OptimizationDynamics.OptimalControl.Controllability`:
  - `is_schur_adjoint_iff`: adjoint invariance of discrete-time Schur stability.
  - `schur_lyapunov_stability_iff`: exact Hilbert-space discrete Lyapunov equivalence
    `IsSchur A ↔ ∃ P > 0, A† P A - P = -1` via the Gramian series `∑' k, (A†)^k A^k`.
  - `discrete_lyapunov_unique_solution` & `continuous_lyapunov_unique_solution`: unique
    bounded solutions to `A† P A - P = -Q` and `A† P + P A = -Q`, preserving self-adjointness
    and PSDness `[zhou1996]`.
  - `hurwitz_iff_cayley_schur`: infinite-dimensional Cayley (bilinear) transform equivalence
    between Hurwitz and Schur stability `[khalil2002]`.
  - `hurwitz_schur_eigenvalue_and_sampling`: real eigenvalue bounds (`Re λ < 0`, `|λ| < 1`) and
    exact sampled-data equivalence `IsHurwitz A ↔ IsSchur (exp (h • A))` for all `h > 0`.

- **`25.05` — [`Dissipativity.lean`](../../OptimizationDynamics/Systems/Dissipativity.lean)**
  - `dissipative_iff_differential_inequality`: integral vs infinitesimal Willems dissipation
    inequality for `C¹` storage functions `[willems1972]`.
  - `dissipative_iff_lmi_quadratic`: exact operator LMI / KYP-form equivalence for quadratic
    storage functions and general quadratic supply rates `[willems1972]`.
  - `willems_available_storage_iff_dissipative`: finiteness of the available storage `V_a`
    characterizes dissipativity and establishes minimality `0 ≤ V_a ≤ V` `[willems1972]`.
  - `willems_required_supply_maximal`: required supply `V_r` establishes the Willems storage
    sandwich `V_a ≤ V ≤ V_r` `[willems1972]`.
  - `dissipative_feedback_interconnection`: additive storage `V₁ + V₂` under neutral/negative
    supply coupling `[willems1972]`.
  - `discrete_dissipative_quadratic_lmi`: discrete-time quadratic storage LMI and telescoping
    energy bound `[willems1972]`.

## Regression Tests

[`SystemsLTILyapDissChecked.lean`](../../OptimizationDynamicsTest/Systems/SystemsLTILyapDissChecked.lean)
provides concrete witnesses on `ℝ` for the Laplace transfer function, Schur stability, and
passivity/dissipativity, plus `#print axioms` checks for all 18 `@[main_result]` declarations.

## References

- `[khalil2002]` Khalil (2002), *Nonlinear Systems*, 3rd ed., Prentice Hall.
- `[willems1972]` Willems (1972), *Arch. Rational Mech. Anal.* 45:321–351.
- `[zhou1996]` Zhou, Doyle & Glover (1996), *Robust and Optimal Control*, Prentice Hall.
