# Passivity, Small-Gain, Circle Criterion, IQC, and KYP Lemma (`25.06`–`25.11`)

Formalizes roadmap entries `25.06`–`25.11` on arbitrary complete real Hilbert spaces
`H, H', Hψ, U, U', Y, Z` (zero finite-dimensionality caps), layering directly on
`OptimizationDynamics.Systems.{LTIStateSpace, SchurHurwitzLyapunov, Dissipativity}`:

## Modules

- **`OptimizationDynamics/Systems/PassivitySmallGain.lean`** (`25.06`–`25.07`, 6 `@[main_result]`):
  - `IsPassive`, `IsInputStrictlyPassive`, `IsOutputStrictlyPassive`, `IsVeryStrictlyPassive`.
  - `passive_feedback_interconnection`, `passive_zero_input_lyapunov_stability`,
    `passive_parallel_interconnection` (`[khalil2002]`).
  - `small_gain_continuous_bound`, `small_gain_discrete_bound` (`[zames1966]`), and
    `small_gain_lti_operator_invertibility` (`[zhou1996]`).
- **`OptimizationDynamics/Systems/CircleCriterionIQC.lean`** (`25.08`–`25.10`, 9 `@[main_result]`):
  - `InSector`, `sector_loop_transform_iff` (`[khalil2002]`),
    `circle_criterion_exponential_stability` (`[khalil2002]`),
    `circle_criterion_discrete_exponential_stability` (`[khalil2002]`).
  - `SatisfiesHardIQC`, `iqc_sector_gain_passivity_examples`,
    `iqc_stability_dissipative`, `iqc_homotopy_robust_stability` (`[megretski1997]`).
  - `DynamicIQCMultiplier`, `LTISystem.augmentFilter`, `SatisfiesDynamicHardIQC`,
    `dynamic_iqc_state_space_lmi_iff`, `dynamic_iqc_hard_robust_stability`,
    `dynamic_iqc_filter_composition` (`[megretski1997]`).
- **`OptimizationDynamics/Systems/KYPLemma.lean`** (`25.11`, 6 `@[main_result]`):
  - `kyp_positive_real_lmi_iff_passive` (`[rantzer1996]`, including exact `D = 0` condition
    `A† P + P A ≤ 0 ∧ P ∘ B = C†`).
  - `kyp_bounded_real_lmi_iff` (`[zhou1996]`).
  - `kyp_implies_frequency_positive_real` (`[rantzer1996]`) and
    `kyp_implies_frequency_bounded_real` (`[zhou1996]`) on real-pair complexifications `H × H`.
  - `kyp_discrete_positive_and_bounded_real_iff` (`[rantzer1996]`) and
    `kyp_unit_circle_bounded_real` (`[zhou1996]`).
- **`OptimizationDynamicsTest/Systems/SystemsPassSGCircleIQCKYPChecked.lean`**: concrete witnesses on `ℝ`
  plus `#print axioms` checks for all 21 `@[main_result]` theorems.

## Bibliography

Reuses `khalil2002`, `willems1972`, and `zhou1996`. Adds canonical sorted entries:
- `megretski1997`: Megretski & Rantzer, *IEEE Trans. Automat. Control* 42(6):819–830 (1997),
  DOI `10.1109/9.587335`.
- `rantzer1996`: Rantzer, *Systems & Control Letters* 28(1):7–10 (1996),
  DOI `10.1016/0167-6911(95)00063-1`.
- `zames1966`: Zames, *IEEE Trans. Automat. Control* 11(2):228–238 (1966),
  DOI `10.1109/TAC.1966.1098316`.
