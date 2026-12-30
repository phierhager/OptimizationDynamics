/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.StateConstrainedTorusMeasure

/-!
# Tests for Borel Radon Multiplier Measure on `𝕋^d`

1. **`torus_2d_inactive_constraint_zero_measure`**: for `y_d = 0` and strictly positive obstacle
   `ψ ≡ 1` on `𝕋²`, the optimal control is `uBar = 0` with `S uBar = 0 < 1 = ψ` everywhere, so the
   unique Radon multiplier measure satisfies `μ = 0` and `‖Λ‖ = 0`.
2. **`torus_2d_active_constraint_supported_on_contact`**: for any `y_d` and constant obstacle
   `ψ ≡ -1` on `𝕋²` with `y_d = 0`, the Radon multiplier measure `μ` satisfies `μ {S uBar < ψ} = 0`,
   `∀ᵐ x ∂μ, S uBar x = ψ x`, and exact total mass `(μ univ).toReal = ‖Λ‖`.
3. **`torus_3d_borel_measure_witness`**: concrete `d = 3` instantiation verifying existence of the
   unique regular finite nonnegative Borel multiplier measure `μ : Measure (TorusD 3)` supported on
   the active set `{x | S uBar x = ψ x}`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace OptimizationDynamics.Test.OptimalControl.StateConstrainedTorusMeasure

open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.OptimalControl.SemilinearTorusSSC
open OptimizationDynamics.OptimalControl.StateConstrainedElliptic
open OptimizationDynamics.OptimalControl.StateConstrainedTorus
open OptimizationDynamics.OptimalControl.StateConstrainedTorusMeasure

/-- **Strictly inactive constraint on `𝕋²` yields `μ = 0`**:
for `y_d = 0` and constant obstacle `ψ ≡ 1`, `uBar = 0` uniquely minimizes the tracking objective
over all feasible controls, so `S uBar = 0 < 1 = ψ` everywhere and the Radon multiplier vanishes. -/
theorem torus_2d_inactive_constraint_zero_measure :
    ∃ (e : TorusHs 2 2 ≃L[ℝ] TorusHs 2 0),
      let S : TorusHs 2 0 →L[ℝ] C(TorusD 2, ℝ) :=
        (torusH2ToCont 2 (by norm_num)).comp (e.symm : TorusHs 2 0 →L[ℝ] TorusHs 2 2)
      ∃ (uBar : TorusHs 2 0) (Λ : StrongDual ℝ C(TorusD 2, ℝ)) (μ : Measure (TorusD 2)),
        uBar = 0 ∧
        (∀ x : TorusD 2, S uBar x < 1) ∧
        μ = 0 ∧
        ‖Λ‖ = 0 := by
  let ψ : C(TorusD 2, ℝ) := 1
  obtain ⟨e, _, uBar, _, hmin, huniq, Λ, μ, _, _, _, _, hmass, _, _, _, hinact, _⟩ :=
    state_constrained_torus_2d_borel_measure (c₀ := 1) (α := 1)
      zero_lt_one zero_lt_one 0 ψ
  let ι : TorusHs 2 2 →L[ℝ] TorusHs 2 0 := torusEmbed 2 (by norm_num : (0 : ℝ) ≤ 2)
  let S : TorusHs 2 0 →L[ℝ] C(TorusD 2, ℝ) :=
    (torusH2ToCont 2 (by norm_num)).comp (e.symm : TorusHs 2 0 →L[ℝ] TorusHs 2 2)
  let Q : TorusHs 2 0 →L[ℝ] TorusHs 2 0 :=
    ι.comp (e.symm : TorusHs 2 0 →L[ℝ] TorusHs 2 2)
  have h0_feas : (0 : TorusHs 2 0) ∈ stateFeasible S ψ := fun x ↦ by
    change S 0 x ≤ 1; simp
  have h0_eq : stateTrackingObj Q 0 1 0 = 0 := by
    simp [stateTrackingObj]
  have h0_le : 0 ≤ stateTrackingObj Q 0 1 uBar := by
    dsimp [stateTrackingObj]; positivity
  have huBar0 : uBar = 0 :=
    huniq 0 h0_feas (le_antisymm (by rw [h0_eq]; exact h0_le) (hmin 0 h0_feas)) |>.symm
  have hstrict : ∀ x : TorusD 2, S uBar x < 1 := fun x ↦ by
    rw [huBar0]; simp
  have hμ0 : μ = 0 := hinact hstrict
  have hΛ0 : ‖Λ‖ = 0 := by rw [← hmass, hμ0]; simp
  exact ⟨e, uBar, Λ, μ, huBar0, hstrict, hμ0, hΛ0⟩

/-- **Active-set support of the Radon multiplier on `𝕋²`**:
for `y_d = 0` and obstacle `ψ ≡ -1`, the unique optimal control is actively constrained, and the
regular finite Borel multiplier measure `μ` satisfies `μ {x | S uBar x < -1} = 0` and
`∀ᵐ x ∂μ, S uBar x = -1` with `(μ univ).toReal = ‖Λ‖`. -/
theorem torus_2d_active_constraint_supported_on_contact :
    ∃ (e : TorusHs 2 2 ≃L[ℝ] TorusHs 2 0),
      let S : TorusHs 2 0 →L[ℝ] C(TorusD 2, ℝ) :=
        (torusH2ToCont 2 (by norm_num)).comp (e.symm : TorusHs 2 0 →L[ℝ] TorusHs 2 2)
      ∃ (uBar : TorusHs 2 0) (Λ : StrongDual ℝ C(TorusD 2, ℝ)) (μ : Measure (TorusD 2)),
        IsFiniteMeasure μ ∧
        μ.Regular ∧
        (μ univ).toReal = ‖Λ‖ ∧
        μ {x : TorusD 2 | S uBar x < -1} = 0 ∧
        (∀ᵐ x ∂μ, S uBar x = -1) ∧
        uBar ≠ 0 := by
  let ψ : C(TorusD 2, ℝ) := -1
  obtain ⟨e, _, uBar, huBar, _, _, Λ, μ, hfin, hreg, _, _, hmass, _, hsupp, hae, _⟩ :=
    state_constrained_torus_2d_borel_measure (c₀ := 1) (α := 1)
      zero_lt_one zero_lt_one 0 ψ
  let S : TorusHs 2 0 →L[ℝ] C(TorusD 2, ℝ) :=
    (torusH2ToCont 2 (by norm_num)).comp (e.symm : TorusHs 2 0 →L[ℝ] TorusHs 2 2)
  have hne0 : uBar ≠ 0 := by
    intro h0
    have hle := huBar (fun _ ↦ 0)
    rw [h0] at hle
    change S 0 (fun _ ↦ 0) ≤ -1 at hle
    simp at hle; linarith
  exact ⟨e, uBar, Λ, μ, hfin, hreg, hmass, hsupp, hae, hne0⟩

/-- **Concrete `d = 3` Borel Radon multiplier measure witness on `𝕋³`**:
verifies existence, regularity, finiteness, and active-set support of `μ : Measure (TorusD 3)`
for `y_d = 0` and any continuous obstacle `ψ : C(TorusD 3, ℝ)`. -/
theorem torus_3d_borel_measure_witness (ψ : C(TorusD 3, ℝ)) :
    ∃ (e : TorusHs 3 2 ≃L[ℝ] TorusHs 3 0),
      let S : TorusHs 3 0 →L[ℝ] C(TorusD 3, ℝ) :=
        (torusH2ToCont 3 (by norm_num)).comp (e.symm : TorusHs 3 0 →L[ℝ] TorusHs 3 2)
      ∃ (uBar : TorusHs 3 0) (μ : Measure (TorusD 3)),
        IsFiniteMeasure μ ∧
        μ.Regular ∧
        μ {x : TorusD 3 | S uBar x < ψ x} = 0 ∧
        (∀ᵐ x ∂μ, S uBar x = ψ x) := by
  obtain ⟨e, _, uBar, _, _, _, _, μ, hfin, hreg, _, _, _, _, hsupp, hae, _⟩ :=
    state_constrained_torus_3d_borel_measure (c₀ := 1) (α := 1)
      zero_lt_one zero_lt_one 0 ψ
  exact ⟨e, uBar, μ, hfin, hreg, hsupp, hae⟩

end OptimizationDynamics.Test.OptimalControl.StateConstrainedTorusMeasure
