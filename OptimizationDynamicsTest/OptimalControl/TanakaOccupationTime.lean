/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.TanakaOccupationTime

/-! # Tests for Tanaka Occupation-Time & Meyer–Tanaka Formulas

Instantiates `tanaka_moll_occupation_tendsto` on `g(x) = cos x` and `g(x) = max 0 (1 - |x|)`,
plus `tanaka_posPart_exact` and `meyer_tanaka_piecewise_linear`.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory
open OptimizationDynamics.OptimalControl.Stochastic.TanakaLocalTime
open OptimizationDynamics.OptimalControl.Stochastic.TanakaOccupationTime

open scoped NNReal

namespace OptimizationDynamicsTest.OptimalControl.TanakaOccupationTime

/-- Mollified occupation-time convergence for `g(x) = cos x` along any continuous path `w`. -/
theorem occupation_cos_tendsto {w : ℝ → ℝ} (hwc : Continuous w) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto
      (fun ε : ℝ ↦ ∫ a : ℝ,
        Real.cos a * ((1 / 2 : ℝ) * ∫ s in Set.Ioc 0 t, tanakaMollSecond a ε (w s)))
      (𝓝[>] 0) (𝓝 (∫ s in Set.Ioc 0 t, Real.cos (w s))) :=
  tanaka_moll_occupation_tendsto zero_le_one hwc Real.continuous_cos Real.abs_cos_le_one ht

/-- Mollified occupation-time convergence for the non-smooth tent `g(x) = max 0 (1 - |x|)`. -/
theorem occupation_tent_tendsto {w : ℝ → ℝ} (hwc : Continuous w) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto
      (fun ε : ℝ ↦ ∫ a : ℝ,
        max 0 (1 - |a|) * ((1 / 2 : ℝ) * ∫ s in Set.Ioc 0 t, tanakaMollSecond a ε (w s)))
      (𝓝[>] 0) (𝓝 (∫ s in Set.Ioc 0 t, max 0 (1 - |w s|))) :=
  tanaka_moll_occupation_tendsto zero_le_one hwc (by fun_prop)
    (fun x ↦ by
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (by linarith [abs_nonneg x])) ht

/-- Exact positive-part Tanaka check and 2-kink Meyer–Tanaka check. -/
theorem posPart_and_two_kink_check (w0 wt i0 i1 : ℝ) :
    max wt 0 = max w0 0 + (1 / 2) * ((wt - w0) + i0) + tanakaLocalTime 0 w0 wt i0 ∧
    (|wt| + |wt - 1|) - (|w0| + |w0 - 1|) =
      (i0 + i1) + 2 * (tanakaLocalTime 0 w0 wt i0 + tanakaLocalTime 1 w0 wt i1) := by
  refine ⟨by simpa using tanaka_posPart_exact 0 w0 wt i0, ?_⟩
  have h := meyer_tanaka_piecewise_linear (Finset.univ : Finset (Fin 2)) 0 0 w0 wt
    (fun _ ↦ 1) (fun i ↦ (i : ℝ)) (fun i ↦ if i = 0 then i0 else i1)
  simpa [Fin.sum_univ_two] using h

/-- Exact Brownian occupation-density identity on `wienerMeasure` for any `g ∈ C_c(ℝ)`. -/
theorem brownian_occupation_density_check {T t : ℝ≥0} (htT : t ≤ T)
    {g : ℝ → ℝ} (hgc : Continuous g) (hsupp : HasCompactSupport g) :
    2 * ∫ a : ℝ, g a * (∫ ω : C(ℝ≥0, ℝ), brownianLocalTime T a t ω ∂wienerMeasure) =
      ∫ ω : C(ℝ≥0, ℝ),
        (∫ s in Set.Ioc (0 : ℝ) (t : ℝ), g (ω (Real.toNNReal s))) ∂wienerMeasure :=
  brownian_occupation_density_expectation htT hgc hsupp

end OptimizationDynamicsTest.OptimalControl.TanakaOccupationTime
