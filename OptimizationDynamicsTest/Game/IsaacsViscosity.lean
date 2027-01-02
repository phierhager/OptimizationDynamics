/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Differential.IsaacsViscosity

/-!
Smoke tests for multidimensional Isaacs/HJI viscosity theory:
pursuit–evasion game in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`) with separable velocity
`f(u, w) = u - w`, zero running cost, and ball control constraints `‖u‖ ≤ R₁`, `‖w‖ ≤ R₂`.
-/

open OptimizationDynamics.DifferentialGame OptimizationDynamics.PDE.Viscosity.Multidim
open Set Filter Topology
open scoped InnerProductSpace

section PursuitEvasion

abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- Pursuit–evasion Hamiltonian satisfies the forward Isaacs condition identically and equals
`(R₁ - R₂) * ‖p‖` on `ℝ²`. -/
example {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (p : R2) :
    let uSet : Set R2 := Metric.closedBall 0 R₁
    let wSet : Set R2 := Metric.closedBall 0 R₂
    let f : R2 → R2 → R2 → R2 := fun _ u w ↦ u + (-w)
    let L : R2 → R2 → R2 → ℝ := fun _ _ _ ↦ 0
    SatisfiesForwardIsaacsCondition f L uSet wSet 0 p ∧
    forwardLowerIsaacs f L uSet wSet 0 p = (R₁ - R₂) * ‖p‖ := by
  intro uSet wSet f L
  have hU_ne : uSet.Nonempty := ⟨0, Metric.mem_closedBall_self hR₁⟩
  have hW_ne : wSet.Nonempty := ⟨0, Metric.mem_closedBall_self hR₂⟩
  have hsup : sSup ((fun u : R2 ↦ ⟪p, u⟫_ℝ - 0) '' uSet) = R₁ * ‖p‖ := by
    have hbd : BddAbove ((fun u : R2 ↦ ⟪p, u⟫_ℝ - 0) '' uSet) :=
      ⟨R₁ * ‖p‖, by
        rintro _ ⟨u, hu, rfl⟩
        have h1 : ‖u‖ ≤ R₁ := by simpa [uSet, Metric.mem_closedBall, dist_zero_right] using hu
        have h2 : ⟪p, u⟫_ℝ ≤ ‖p‖ * ‖u‖ := real_inner_le_norm p u
        nlinarith [norm_nonneg p]⟩
    refine le_antisymm (csSup_le (hU_ne.image _) ?_) ?_
    · rintro _ ⟨u, hu, rfl⟩
      have h1 : ‖u‖ ≤ R₁ := by simpa [uSet, Metric.mem_closedBall, dist_zero_right] using hu
      have h2 : ⟪p, u⟫_ℝ ≤ ‖p‖ * ‖u‖ := real_inner_le_norm p u
      nlinarith [norm_nonneg p]
    · by_cases hp : p = 0
      · subst hp
        exact (by simp : R₁ * ‖(0 : R2)‖ = ⟪(0 : R2), 0⟫_ℝ - 0).trans_le
          (le_csSup hbd ⟨0, Metric.mem_closedBall_self hR₁, rfl⟩)
      · have hppos : 0 < ‖p‖ := norm_pos_iff.mpr hp
        let u₀ : R2 := (R₁ / ‖p‖) • p
        have hu₀ : u₀ ∈ uSet := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg hR₁ hppos.le)]
          have : R₁ / ‖p‖ * ‖p‖ = R₁ := div_mul_cancel₀ R₁ hppos.ne'
          linarith
        have hval : ⟪p, u₀⟫_ℝ - 0 = R₁ * ‖p‖ := by
          rw [sub_zero, inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [hppos.ne']
        exact hval.symm.trans_le (le_csSup hbd ⟨u₀, hu₀, rfl⟩)
  have hinf : sInf ((fun w : R2 ↦ ⟪p, -w⟫_ℝ - 0) '' wSet) = -(R₂ * ‖p‖) := by
    have hbd : BddBelow ((fun w : R2 ↦ ⟪p, -w⟫_ℝ - 0) '' wSet) :=
      ⟨-(R₂ * ‖p‖), by
        rintro _ ⟨w, hw, rfl⟩
        have h1 : ‖w‖ ≤ R₂ := by simpa [wSet, Metric.mem_closedBall, dist_zero_right] using hw
        have h2 : |⟪p, w⟫_ℝ| ≤ ‖p‖ * ‖w‖ := abs_real_inner_le_norm p w
        dsimp only
        rw [inner_neg_right, sub_zero]
        nlinarith [norm_nonneg p, (abs_le.mp h2).2]⟩
    refine le_antisymm ?_ (le_csInf (hW_ne.image _) ?_)
    · by_cases hp : p = 0
      · subst hp
        exact (csInf_le hbd ⟨0, Metric.mem_closedBall_self hR₂, rfl⟩).trans (by simp)
      · have hppos : 0 < ‖p‖ := norm_pos_iff.mpr hp
        let w₀ : R2 := (R₂ / ‖p‖) • p
        have hw₀ : w₀ ∈ wSet := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg hR₂ hppos.le)]
          have : R₂ / ‖p‖ * ‖p‖ = R₂ := div_mul_cancel₀ R₂ hppos.ne'
          linarith
        have hval : ⟪p, -w₀⟫_ℝ - 0 = -(R₂ * ‖p‖) := by
          rw [sub_zero, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [hppos.ne']
        exact (csInf_le hbd ⟨w₀, hw₀, rfl⟩).trans hval.le
    · rintro _ ⟨w, hw, rfl⟩
      have h1 : ‖w‖ ≤ R₂ := by simpa [wSet, Metric.mem_closedBall, dist_zero_right] using hw
      have h2 : |⟪p, w⟫_ℝ| ≤ ‖p‖ * ‖w‖ := abs_real_inner_le_norm p w
      dsimp only
      rw [inner_neg_right, sub_zero]
      nlinarith [norm_nonneg p, (abs_le.mp h2).2]
  have h1 : BddAbove ((fun u : R2 ↦ ⟪p, u⟫_ℝ - 0) '' uSet) :=
    ⟨R₁ * ‖p‖, by
      rintro _ ⟨u, hu, rfl⟩
      have hnorm : ‖u‖ ≤ R₁ := by simpa [uSet, Metric.mem_closedBall, dist_zero_right] using hu
      nlinarith [real_inner_le_norm p u, norm_nonneg p]⟩
  have h2 : BddBelow ((fun w : R2 ↦ ⟪p, -w⟫_ℝ - 0) '' wSet) :=
    ⟨-(R₂ * ‖p‖), by
      rintro _ ⟨w, hw, rfl⟩
      have hnorm : ‖w‖ ≤ R₂ := by simpa [wSet, Metric.mem_closedBall, dist_zero_right] using hw
      dsimp only
      rw [inner_neg_right, sub_zero]
      nlinarith [(abs_le.mp (abs_real_inner_le_norm p w)).2, norm_nonneg p]⟩
  have hisaacs : SatisfiesForwardIsaacsCondition f L uSet wSet 0 p := by
    have h := forwardIsaacs_eq_of_separable
      (f₁ := fun _ u ↦ u) (f₂ := fun _ w ↦ -w)
      (L₁ := fun _ _ ↦ (0 : ℝ)) (L₂ := fun _ _ ↦ (0 : ℝ))
      (x := (0 : R2)) (p := p) hU_ne hW_ne h1 h2
    simpa only [add_zero] using h
  refine ⟨hisaacs, ?_⟩
  unfold forwardLowerIsaacs
  have hinner : ∀ w ∈ wSet,
      sSup ((fun u : R2 ↦ isaacsKernel f L 0 p u w) '' uSet) = R₁ * ‖p‖ + ⟪p, -w⟫_ℝ := by
    intro w _
    have hsplit : ∀ u : R2, isaacsKernel f L 0 p u w = (⟪p, u⟫_ℝ - 0) + ⟪p, -w⟫_ℝ := by
      intro u; dsimp [isaacsKernel, f, L]; rw [inner_add_right]; ring
    simp_rw [hsplit]
    refine le_antisymm ?_ ?_
    · refine csSup_le (hU_ne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      linarith [le_csSup h1 ⟨u, hu, rfl⟩, hsup]
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hU_ne.image _)
        (show R₁ * ‖p‖ - ε < sSup ((fun u : R2 ↦ ⟪p, u⟫_ℝ - 0) '' uSet) by linarith)
      have hbd' : BddAbove ((fun u : R2 ↦ (⟪p, u⟫_ℝ - 0) + ⟪p, -w⟫_ℝ) '' uSet) :=
        ⟨R₁ * ‖p‖ + ⟪p, -w⟫_ℝ, by
          rintro _ ⟨v, hv, rfl⟩
          linarith [le_csSup h1 ⟨v, hv, rfl⟩, hsup]⟩
      linarith [le_csSup hbd' ⟨u, hu, rfl⟩]
  have hcongr :
      (fun w : R2 ↦ sSup ((fun u : R2 ↦ isaacsKernel f L 0 p u w) '' uSet)) '' wSet =
        (fun w : R2 ↦ R₁ * ‖p‖ + ⟪p, -w⟫_ℝ) '' wSet :=
    image_congr hinner
  rw [hcongr]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨w, hw, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hW_ne.image _)
      (show sInf ((fun w : R2 ↦ ⟪p, -w⟫_ℝ - 0) '' wSet) < -(R₂ * ‖p‖) + ε by linarith)
    have hbd' : BddBelow ((fun w : R2 ↦ R₁ * ‖p‖ + ⟪p, -w⟫_ℝ) '' wSet) :=
      ⟨R₁ * ‖p‖ - R₂ * ‖p‖, by
        rintro _ ⟨v, hv, rfl⟩
        linarith [csInf_le h2 ⟨v, hv, rfl⟩, hinf]⟩
    linarith [csInf_le hbd' ⟨w, hw, rfl⟩]
  · refine le_csInf (hW_ne.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    linarith [csInf_le h2 ⟨w, hw, rfl⟩, hinf]

/-- Lipschitz inheritance check: pursuit–evasion Hamiltonian is `(R₁ + R₂)`-Lipschitz in `p`. -/
example {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (p q : R2) :
    |forwardLowerIsaacs (fun _ (u w : R2) ↦ u + (-w)) (fun _ _ _ ↦ (0 : ℝ))
        (Metric.closedBall 0 R₁) (Metric.closedBall 0 R₂) 0 p -
      forwardLowerIsaacs (fun _ (u w : R2) ↦ u + (-w)) (fun _ _ _ ↦ (0 : ℝ))
        (Metric.closedBall 0 R₁) (Metric.closedBall 0 R₂) 0 q| ≤
      (R₁ + R₂) * ‖p - q‖ :=
  forwardLowerIsaacs_lipschitz_p (M_f := R₁ + R₂) (M_L := 0)
    ⟨0, Metric.mem_closedBall_self hR₁⟩ ⟨0, Metric.mem_closedBall_self hR₂⟩
    (fun u hu w hw ↦ by
      have h1 : ‖u‖ ≤ R₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      have h2 : ‖w‖ ≤ R₂ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      calc ‖u + (-w)‖ ≤ ‖u‖ + ‖-w‖ := norm_add_le _ _
        _ = ‖u‖ + ‖w‖ := by rw [norm_neg]
        _ ≤ R₁ + R₂ := by linarith)
    (fun _ _ _ _ ↦ by simp)

end PursuitEvasion
