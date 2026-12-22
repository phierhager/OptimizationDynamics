# LMIs, Robust Stability, and Algorithm IQC Certificates (`25.12`–`25.16`)

Formalizes roadmap entries `25.12`–`25.16` on arbitrary complete real Hilbert spaces
`H, H', U, Y` (zero finite-dimensionality caps), layering directly on
`OptimizationDynamics.Systems.{PassivitySmallGain, CircleCriterionIQC, KYPLemma}`:

## Modules

- **`OptimizationDynamics/Systems/LMIAndRobustStability.lean`** (`25.12`–`25.13`, 6 `@[main_result]`):
  - `lmi_schur_complement_iff`: exact PSD and NSD operator Schur complement equivalences (`[boyd2004]`).
  - `lmi_feasible_set_convex_and_congruence`: convexity of affine operator-LMI feasible sets over
    arbitrary real vector spaces and congruence invariance (`[boyd2004]`).
  - `lmi_s_procedure_lossless`: exact Dines–Yakubovich S-lemma via elementary half-angle Dines
    cone convexity in `ℝ × ℝ` and `sInf` slope separation (`[boyd2004]`).
  - `polytopic_lmi_simultaneous_stability`: common quadratic Lyapunov stability for polytopic
    continuous- and discrete-time LTI families (`[boyd2004]`).
  - `norm_bounded_uncertainty_robust_stability`: Schur-complement equivalence between the scaled
    LMI and Riccati inequality, plus uniform exponential stability under `A + B Δ C`, `‖Δ‖ ≤ ρ`
    (`[zhou1996]`).
  - `structured_d_scaling_robust_stability`: multi-block diagonal `D`-scaled `L²` robust stability
    on arbitrary product normed spaces (`[megretski1997]`).
- **`OptimizationDynamics/Systems/AlgorithmIQCCertificates.lean`** (`25.14`–`25.16`, 7 `@[main_result]`):
  - `IsSectorGrad` bridging directly to `InSector` from `CircleCriterionIQC.lean`.
  - `gd_sector_iqc_lmi_certificate` and `gd_optimal_step_and_circle_criterion` (`[lessard2016]`).
  - `heavy_ball_quadratic_chebyshev_rate` (`[polyak1964]`, exact sharp `ρ* = (√L - √m)/(√L + √m)`
    via elementary Chebyshev operator energy invariant), `heavy_ball_iqc_lmi_certificate`, and
    `heavy_ball_sector_global_linear_rate` (`[lessard2016]`).
  - `nesterov_iqc_lmi_certificate` (`[lessard2016]`) and `nesterov_accelerated_linear_rate`
    (`[nesterov2018]`, exact `1 - √(m / L)` estimate-sequence contraction and strict speedup over
    GD for `κ ≥ 16`).
- **`OptimizationDynamicsTest/Systems/SystemsLMIRobAlgIQCChecked.lean`**: concrete witnesses on `ℝ` plus
  `#print axioms` checks for all 13 `@[main_result]` theorems.

## Bibliography

Reuses existing verified entries from `docs/references.bib`: `boyd2004`, `lessard2016`,
`megretski1997`, `nesterov2018`, `polyak1964`, and `zhou1996` (no `docs/references.bib` edits).
