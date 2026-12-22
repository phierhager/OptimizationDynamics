# SDP Dual Certificates, Verified Rational Certificates, and Sharp Gradient Descent Rates (`9.04`–`9.06`)

This guide documents the Lean 4 formalization of Section 9 entries **`9.04`**, **`9.05`**, and
**`9.06`** on arbitrary real inner product spaces `H` (zero finite-dimensionality restrictions).

## Modules

- **`9.04` — [`DualCertificates.lean`](../../OptimizationDynamics/Complexity/PEP/DualCertificates.lean)**
  - `gramQuadForm` and `gram_quad_form_eq_trace_mul` connect Hilbert-space quadratic forms to
    `Matrix.gram ℝ z` (reusing `OptimizationDynamics.Complexity.Interpolation.Gram`).
  - `gram_quad_form_nonneg_of_factor` and `gram_quad_form_nonneg_of_pos_semidef` lift real
    factorizations `Bᵀ B` and arbitrary PSD matrices (via Mathlib's real spectral theorem) to
    nonnegative quadratic forms on arbitrary real inner product spaces `[drori2014]`, `[taylor2017]`.
  - `SmoothPEPDualCert`, `pep_sdp_weak_duality_bound`, and `pep_sdp_dual_smooth_convex_bound`
    turn nonnegative pairwise Lagrange multipliers and a PSD slack matrix into unconditional
    worst-case bounds for smooth convex functions.
  - `pep_sdp_dual_cocoercive_bound` covers `L⁻¹`-cocoercive operator PEPs, and
    `pep_sdp_dual_tightness_eq` certifies exact zero duality gap via complementary slackness.

- **`9.05` — [`VerifiedCertificates.lean`](../../OptimizationDynamics/Complexity/PEP/VerifiedCertificates.lean)**
  - `rat_ldlt_psd_hilbert_nonneg`, `rat_gram_factor_psd_hilbert_nonneg`, and
    `rat_diagonally_dominant_psd_hilbert_nonneg` verify PSDness and Hilbert quadratic-form
    nonnegativity purely in exact rational arithmetic (`ℚ`), with zero floating-point trust.
  - `RatPEPCert` and `rat_pep_certificate_soundness` lift decidable rational multiplier and
    `LDLᵀ` balance checks directly to arbitrary smooth convex functions on any real inner
    product space `H`.
  - `rat_pep_one_step_gd_certificate` (`L R² / 6`) and `rat_pep_two_step_gd_certificate`
    (`L R² / 10`) instantiate verified rational `LDLᵀ` certificates for 1- and 2-step gradient
    descent at normalized step size `γ = 1`.

- **`9.06` — [`SharpRates.lean`](../../OptimizationDynamics/Convergence/GradientDescent/SharpRates.lean)**
  Extends `OptimizationDynamics.Convergence.GradientDescent.Performance` (unit normalized step
  `γ = 1 / L`) to arbitrary step sizes:
  - `sharp_gd_objective_gap_general_step_le`: exact bound `L R² / (4 n L γ + 2)` for all
    `0 < γ ≤ 1 / L` `[teboulle2023]`.
  - `sharp_gd_exact_worst_case_general_step`: matching 1D piecewise linear-quadratic witness
    attaining exact equality for every `n`, `R ≥ 0`, `L > 0`, and `γ > 0` `[taylor2017]`.
  - `sharp_gd_grad_norm_general_step_le` and `sharp_gd_grad_norm_exact_worst_case`: exact
    last-iterate gradient-norm bound `L R / (n L γ + 1)` and matching 1D witness for all
    `0 < γ ≤ 1 / L` `[teboulle2023]`.
  - `sharp_gd_extended_step_rates`: non-asymptotic `O(1 / (n h (2 - h)))` squared gradient-norm
    and objective-gap bounds for all extended step sizes `0 < γ < 2 / L` (`h = L γ`).
  - `sharp_gd_unified_lower_bound`: unified 1D worst-case witness attaining
    `(L / 2) max((2 n h + 1)⁻¹, (1 - h)^(2n)) R²` across all `0 < γ < 2 / L` `[taylor2017]`.

## Regression Tests

[`PEPSdpSharpGDChecked.lean`](../../OptimizationDynamicsTest/Complexity/PEPSdpSharpGDChecked.lean) provides
concrete witnesses for factor PSD, rational diagonal dominance, 1- and 2-step rational `LDLᵀ`
certificates, general-step (`γ = 1 / 2`) and extended-step (`γ = 3 / 2`) GD rates, and
`#print axioms` checks for all 18 `@[main_result]` declarations.

## References

- `[drori2014]` Drori & Teboulle (2014), *Mathematical Programming* 145(1–2):451–482.
- `[taylor2017]` Taylor, Hendrickx & Glineur (2017), *Mathematical Programming* 161:307–345.
- `[teboulle2023]` Teboulle & Vaisbourd (2023), *Mathematical Programming* 201(1–2):63–96.
