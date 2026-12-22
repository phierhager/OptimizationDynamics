# Section 16.01–16.03 Checked Foundations

This guide documents the Lean 4 formalization completing roadmap entries **`16.01`**, **`16.02`**,
and **`16.03`** (general partial-observation, càdlàg/compensated Poisson–Lévy processes,
stopping-time concatenation and arbitrary-`Lᵖ`/locally integrable controls, and optional /
predictable / progressive σ-algebra theory) without assuming filtration completeness or
right-continuity.

## Modules

| Roadmap | Module | Key definitions & results |
| :--- | :--- | :--- |
| `16.01` | `OptimizationDynamics.OptimalControl.Stochastic.PartialObsAndJump` | `PartialObsControlledProcess`, `pomdpFullFiltration`, `pomdpObsFiltration`, `ofDiscretePOMDP`, `ofDiscretePOMDP_measurable`, `CadlagControlledProcess`, `finite_largeJumps_on_Iic`, `CompensatedPoissonDriver`, `CompensatedPoissonControlProcess`, `poissonSimpleIntegral`, `integral_poissonSimpleIntegral_eq_zero`, `poissonSimpleIntegral_isometry` |
| `16.02` | `OptimizationDynamics.OptimalControl.Stochastic.StoppingControls` | `isStronglyPredictable_piecewise_stoppingTime`, `isStronglyProgressive_piecewise_stoppingTime`, `isStronglyProgressive_piecewise_stoppingTime_lt`, `AdmissibleControl.concatStoppingTime`, `AdmissibleControl.switchList`, `PredictableLpControl`, `PredictableLpControl.concatStoppingTime_admissible`, `LocallyLpControl`, `WienerAdmissibleControl.concatStoppingTime` |
| `16.03` | `OptimizationDynamics.OptimalControl.Stochastic.MeasurabilityTheory` | `optionalSigma`, `progressiveSigma`, `IsStronglyOptional`, `predictable_eq_generateFrom_leftContinuous`, `predictable_eq_generateFrom_continuous`, `predictable_le_optional`, `optional_le_progressive`, `progressive_le_prod`, stochastic interval measurability (`⟦0, τ⟧`, `⟧τ, ∞⟦`, `⟦τ, ∞⟦`, `⟦σ, τ⟦`, `⟦τ⟧`), `predictable_eq_generateFrom_stopping_Ioi`, `exists_predictable_indistinguishable_of_ae_leftContinuous`, `exists_rightCont_progressive_indistinguishable_of_ae_rightContinuous` |

## Tests

- `OptimizationDynamicsTest/OptimalControl/Section16FoundationsChecked.lean`: concrete instantiations of the
  σ-algebra hierarchy on a real filtered space, stopping-time concatenation of `L³` predictable
  controls, zero-intensity compensated Poisson simple integral zero-mean and isometry checks, and
  `#print axioms` on all 12 `@[main_result]` declarations.

## Key References

- `[dellacherie1978]`: C. Dellacherie and P.-A. Meyer, *Probabilities and Potential* (Vol. A),
  North-Holland, 1978.
- `[kallenberg2021]`: O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021.
- `[yongzhou1999]`: J. Yong and X. Y. Zhou, *Stochastic Controls*, Springer, 1999.
