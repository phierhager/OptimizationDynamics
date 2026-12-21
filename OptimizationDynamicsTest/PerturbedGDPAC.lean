/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Nonconvex.PerturbedGDPAC

/-!
# Regression tests for probabilistic PGD escape and high-probability complexity (`6.20`)

Exercises `uniformBallMeasure`, `pgd_epoch_escape_prob`, and `pgd_second_order_complexity_whp`.
-/

open Filter MeasureTheory Set Topology OptimizationDynamics
open scoped InnerProductSpace

section PerturbedGDPACTests

private lemma half_sq_hasFDerivAt (z : ℝ) :
    HasFDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (innerSL ℝ z) z := by
  have hd : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) z z :=
    ((hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  convert hd.hasFDerivAt using 1
  ext; simp [innerSL_apply_apply]

theorem ex_pgd_whp_convexQuad :
    let ℙ : Measure (Fin 1 → ℝ) :=
      Measure.pi (fun _ : Fin 1 ↦ uniformBallMeasure volume (1 / 100))
    let y : ℕ → (Fin 1 → ℝ) → ℝ :=
      pgdEpochIterate (id : ℝ → ℝ) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) 1 (1 / 10000) 0 1 0
    let SOSP : ℝ → Prop := fun z ↦
      ‖id z‖ ≤ 1 / 10000 ∧
        ∀ v : ℝ, -√(0 * (1 / 10000)) * ‖v‖ ^ 2 ≤ ⟪ContinuousLinearMap.id ℝ ℝ v, v⟫_ℝ
    ℙ {ω : Fin 1 → ℝ | ¬ ∃ m : Fin 1, SOSP (y m ω)} ≤ ENNReal.ofReal 400 ∧
      1 - ENNReal.ofReal 400 ≤ ℙ {ω : Fin 1 → ℝ | ∃ m : Fin 1, SOSP (y m ω)} := by
  have hLip : LipschitzWith (Real.toNNReal 1) (id : ℝ → ℝ) := by
    simpa using LipschitzWith.id
  exact pgd_second_order_complexity_whp (E := ℝ) (μ := volume)
    (f := fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) (g := id)
    (B := fun _ ↦ ContinuousLinearMap.id ℝ ℝ) (x₀ := 0)
    (L := 1) (ρ := 0) (η := 1) (ε := 1 / 10000) (fStar := 0)
    (r := 1 / 100) (S := 1 / 4) (δ₀ := 2) (Δ_esc := 1 / 10000) (δ := 400) (T := 1) (M := 1)
    one_pos le_rfl one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl
    half_sq_hasFDerivAt hLip (fun _ ↦ hasFDerivAt_id _)
    (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun z ↦ by positivity)
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by
      have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
      rw [hfin]
      norm_num
      have hle : √2 ≤ 2 := by
        rw [Real.sqrt_le_iff]
        norm_num
      nlinarith)
    (by norm_num)

theorem ex_pgd_epoch_escape_prob_negQuad :
    uniformBallMeasure (volume : Measure ℝ) (1 / 4)
      {ξ : ℝ | (-(1 / 2 : ℝ) * 0 ^ 2 - (1 / 16)) <
        -(1 / 2 : ℝ) * ((fun u : ℝ ↦ u - (1 / 2 : ℝ) • (-u))^[1] (0 + ξ)) ^ 2} ≤
      ENNReal.ofReal (√((Module.finrank ℝ ℝ : ℝ) + 1) * 5 / (1 / 4)) := by
  have hneg : ∀ z : ℝ, HasFDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * x ^ 2) (innerSL ℝ (-z)) z := by
    intro z
    have hd : HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * x ^ 2) (-z) z :=
      ((hasDerivAt_pow 2 z).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
    convert hd.hasFDerivAt using 1
    ext; simp [innerSL_apply_apply]
  have hLip : LipschitzWith (Real.toNNReal 1) (fun z : ℝ ↦ -z) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [Real.coe_toNNReal 1 zero_le_one, one_mul, dist_neg_neg, le_rfl]
  exact pgd_epoch_escape_prob (E := ℝ) (μ := volume)
    (f := fun z : ℝ ↦ -(1 / 2 : ℝ) * z ^ 2) (g := fun z : ℝ ↦ -z)
    (B := fun _ ↦ -ContinuousLinearMap.id ℝ ℝ) (xTilde := 0)
    (L := 1) (ρ := 0) (η := 1 / 2) (ε := 0) (r := 1 / 4) (S := 1)
    (δ₀ := 5) (Δ_esc := 1 / 16) (T := 1)
    one_pos le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    le_rfl hneg hLip
    (fun z ↦ (hasFDerivAt_id z).neg) (fun _ ↦ by simp) (by simp) (by simp)
    ⟨1, by norm_num [RCLike.inner_apply]⟩
    (by norm_num) (by norm_num) (by norm_num)

end PerturbedGDPACTests
