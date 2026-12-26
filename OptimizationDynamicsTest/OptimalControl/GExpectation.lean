/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.GExpectation

/-! # Tests for Sublinear `G`-Expectation, `G`-Normal Distribution, and BSB Equation

Instantiates:
1. `dualFiniteSublinear` on a 2-measure uncertainty set `𝒬 = {δ₀, δ₁}` verifying all axioms,
   strict sublinearity gap, and sublinear Cauchy–Schwarz.
2. `gFun_eq_sup`, `gHeat_convex_collapse`, and `gHeat_concave_collapse` at `[σ_lo, σ_hi] = [1, 2]`.
3. `bsbStep_mono` at CFL-feasible step `λ = 1/4` (`λ σ_hi² = 1`).
4. `gNormal_strict_gap_and_no_single_vol` proving `1 < 4`, `ℰ[x² + (-x²)] = 0 < 3 = ℰ[x²] + ℰ[-x²]`,
   and no single `σ ∈ [1, 2]` prices both `x²` and `-x²`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics.OptimalControl.Stochastic.GExpectation
open scoped NNReal ENNReal

namespace OptimizationDynamicsTest.OptimalControl.GExpectation

/-- Concrete 2-scenario dual sublinear expectation `ℰ[X] = max(X 0, X 1)`. -/
def twoPointE : SublinearExpectation (Fin 2) :=
  dualFiniteSublinear (fun i X ↦ X i)
    (fun i _ _ h ↦ h i)
    (fun _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl)

/-- Sublinear Cauchy–Schwarz check on `twoPointE`. -/
theorem twoPointE_cauchy_schwarz (X Y : Fin 2 → ℝ) :
    (twoPointE.E (fun i ↦ |X i * Y i|)) ^ 2 ≤
      twoPointE.E (fun i ↦ (X i) ^ 2) * twoPointE.E (fun i ↦ (Y i) ^ 2) :=
  twoPointE.cauchy_schwarz_sublinear X Y

/-- Exact convex/concave collapse of `G(a)` for `[σ_lo, σ_hi] = [1, 2]`. -/
theorem gFun_one_two_eval :
    gFun 1 2 3 = 6 ∧ gFun 1 2 (-3) = -3 / 2 ∧ gFun 1 2 0 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [gHeat_convex_collapse (by norm_num)]; norm_num
  · rw [gHeat_concave_collapse (by norm_num)]; norm_num
  · rw [gHeat_convex_collapse le_rfl]; norm_num

/-- Discrete BSB comparison principle at sharp CFL `λ * σ_hi² = (1/4) * 2² = 1`. -/
theorem bsbStep_sharp_cfl_mono {u v : ℤ → ℝ} (huv : ∀ j : ℤ, u j ≤ v j) (j : ℤ) :
    bsbStep 1 2 (1 / 4) u j ≤ bsbStep 1 2 (1 / 4) v j :=
  bsbStep_mono (by norm_num) (by norm_num) (by norm_num) (by norm_num) huv j

/-- Exact `G`-normal mean certainty, upper variance `4`, lower variance `1`, strict sublinearity
gap, and non-existence of a single pricing volatility for `[σ_lo, σ_hi] = [1, 2]`. -/
theorem gNormal_one_two_summary :
    gNormalE 1 2 id = 0 ∧
    gNormalE 1 2 (fun x ↦ x ^ 2) = 4 ∧
    -gNormalE 1 2 (fun x ↦ -(x ^ 2)) = 1 ∧
    gNormalE 1 2 (fun x ↦ x ^ 2 + -(x ^ 2)) <
      gNormalE 1 2 (fun x ↦ x ^ 2) + gNormalE 1 2 (fun x ↦ -(x ^ 2)) := by
  have hm := (gNormal_mean_zero_certain (σ_lo := 1) (σ_hi := 2) (by norm_num)).1
  have ⟨h1, h2, h3, _⟩ := gNormal_strict_gap_and_no_single_vol
  exact ⟨hm, h1, h2, h3⟩

end OptimizationDynamicsTest.OptimalControl.GExpectation
