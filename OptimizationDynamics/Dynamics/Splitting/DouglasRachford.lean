/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Splitting.Basic

/-!
# Douglas–Rachford fixed-point shadows
-/

public section

open Function Filter Set Topology

namespace OptimizationDynamics.Splitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A B : SetValuedOperator H} {JA JB : H → H} {γ : ℝ} {p : H}

/-- Every zero of the sum has a Douglas–Rachford fixed point with that resolvent shadow. -/
theorem exists_douglasRachford_eq_self_of_mem_zeros (hA : A.IsMonotone)
    (hB : B.IsMonotone) (hJA : A.IsResolvent γ JA) (hJB : B.IsResolvent γ JB)
    (hγ : 0 < γ) (hp : p ∈ (A.add B).zeros) :
    ∃ x, douglasRachfordStep JA JB x = x ∧ JA x = p := by
  obtain ⟨a, ha, b, hb, hab⟩ := hp
  let x := p + γ • a
  have hr (u : H) : γ⁻¹ • (p + γ • u - p) = u := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
  have hax : JA x = p := (hJA.eq_of_residual_mem hA hγ (by
    change γ⁻¹ • (p + γ • a - p) ∈ A p
    rwa [hr])).symm
  have hxb : reflected JA x = p + γ • b := by
    have hb' : b = -a := eq_neg_of_add_eq_zero_right hab
    simp only [reflected, hax, x, hb']
    module
  have hbx : JB (reflected JA x) = p := (hJB.eq_of_residual_mem hB hγ (by
    rwa [hxb, hr])).symm
  exact ⟨x, by simp only [douglasRachfordStep, hax, hbx, add_sub_cancel_right], hax⟩

/-- The first resolvent maps the Douglas–Rachford fixed set onto the zeros of the sum. -/
theorem image_fixedPoints_douglasRachford (hA : A.IsMonotone) (hB : B.IsMonotone)
    (hJA : A.IsResolvent γ JA) (hJB : B.IsResolvent γ JB) (hγ : 0 < γ) :
    JA '' fixedPoints (douglasRachfordStep JA JB) = (A.add B).zeros := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact douglasRachford_shadow_mem_zeros hJA hJB hγ (mem_fixedPoints_iff.mp hx)
  · intro hp
    obtain ⟨x, hx, hxp⟩ := exists_douglasRachford_eq_self_of_mem_zeros hA hB hJA hJB hγ hp
    exact ⟨x, mem_fixedPoints_iff.mpr hx, hxp⟩

end OptimizationDynamics.Splitting

namespace OptimizationDynamics

export Splitting (exists_douglasRachford_eq_self_of_mem_zeros image_fixedPoints_douglasRachford)

end OptimizationDynamics
