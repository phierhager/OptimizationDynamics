/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Splitting.Basic
import OptimizationDynamics.Meta.Provenance

/-!
# Averagedness and fixed-point shadows of Davis–Yin splitting
-/

public section

open Function Filter Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.Splitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A B : SetValuedOperator H} {JA JB C : H → H} {γ β : ℝ}

private theorem norm_residual_sq_le (hA : A.IsMonotone) (hB : B.IsMonotone)
    (hJA : A.IsResolvent γ JA) (hJB : B.IsResolvent γ JB) (hγ : 0 ≤ γ) (x y : H) :
    let a := fun z ↦ reflected JB z - γ • C (JB z)
    let p := JA (a x) - JA (a y)
    let r := JB x - JB y - p
    ‖r‖ ^ 2 ≤ ⟪r, x - y⟫_ℝ - γ * ⟪p, C (JB x) - C (JB y)⟫_ℝ := by
  let d := x - y
  let q := JB x - JB y
  let e := C (JB x) - C (JB y)
  let a := fun z ↦ reflected JB z - γ • C (JB z)
  let p := JA (a x) - JA (a y)
  have hq : ‖q‖ ^ 2 ≤ ⟪q, d⟫_ℝ := hJB.firmlyNonexpansive hB hγ x y
  have hp := hJA.firmlyNonexpansive hA hγ (a x) (a y)
  have hin : a x - a y = (2 : ℝ) • q - d - γ • e := by dsimp [a, reflected, q, d, e]; module
  rw [hin, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right] at hp
  change ‖p‖ ^ 2 ≤ 2 * ⟪p, q⟫_ℝ - ⟪p, d⟫_ℝ - γ * ⟪p, e⟫_ℝ at hp
  change ‖q - p‖ ^ 2 ≤ ⟪q - p, d⟫_ℝ - γ * ⟪p, e⟫_ℝ
  rw [norm_sub_sq_real, inner_sub_left q p d, real_inner_comm p q]
  linarith

/-- A vanishing difference of Davis–Yin residuals forces a vanishing difference
of the forward evaluations when the auxiliary points stay at bounded distance.
The bound uses the cocoercivity and resolvent estimates of [davis2017]. -/
theorem davisYin_forward_sq_le_residual_mul (hA : A.IsMonotone) (hB : B.IsMonotone)
    (hJA : A.IsResolvent γ JA) (hJB : B.IsResolvent γ JB)
    (hC : IsCocoerciveOn β (fun x ↦ innerSL ℝ (C x)) univ) (hβ : 0 < β) (hγ : 0 < γ)
    (x y : H) :
    ‖C (JB x) - C (JB y)‖ ^ 2 ≤
      ((1 + γ / β) / (γ * β)) *
      (‖(x - davisYinStep γ JA JB C x) - (y - davisYinStep γ JA JB C y)‖ * ‖x - y‖) := by
  let p := JA (reflected JB x - γ • C (JB x)) - JA (reflected JB y - γ • C (JB y))
  let q := JB x - JB y
  let d := x - y
  let e := C (JB x) - C (JB y)
  let r := q - p
  have hr : r = (x - davisYinStep γ JA JB C x) - (y - davisYinStep γ JA JB C y) := by
    dsimp [r, q, p, davisYinStep]
    abel
  have hc : β * ‖e‖ ^ 2 ≤ ⟪e, q⟫_ℝ :=
    isCocoerciveOn_innerSL_iff.mp hC (mem_univ _) (mem_univ _)
  have hq : ‖q‖ ≤ ‖d‖ := (hJB.firmlyNonexpansive hB hγ.le).norm_sub_le x y
  have he : ‖e‖ ≤ ‖d‖ / β := by
    by_cases hz : ‖e‖ = 0
    · rw [hz]; positivity
    have hh := hc.trans (real_inner_le_norm _ _)
    have hm : ‖e‖ * (‖e‖ * β) ≤ ‖e‖ * ‖q‖ := by nlinarith only [hh]
    exact (le_div_iff₀ hβ).mpr
      ((le_of_mul_le_mul_left hm (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).trans hq)
  have hn : ‖r‖ ^ 2 ≤ ⟪r, d⟫_ℝ - γ * ⟪p, e⟫_ℝ := norm_residual_sq_le hA hB hJA hJB hγ.le x y
  have hs : γ * β * ‖e‖ ^ 2 ≤ ‖r‖ * ‖d‖ + γ * (‖r‖ * (‖d‖ / β)) := by
    have hsplit : ⟪e, q⟫_ℝ = ⟪p, e⟫_ℝ + ⟪r, e⟫_ℝ := by
      rw [real_inner_comm q e, show q = p + r by dsimp [r]; abel, inner_add_left]
    have h₁ := real_inner_le_norm r d
    have h₂ := (real_inner_le_norm r e).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
    rw [hsplit] at hc
    nlinarith only [mul_le_mul_of_nonneg_left hc hγ.le, mul_le_mul_of_nonneg_left h₂ hγ.le,
      hn, h₁, sq_nonneg ‖r‖]
  rw [← hr]
  change ‖e‖ ^ 2 ≤ _
  rw [show (1 + γ / β) / (γ * β) * (‖r‖ * ‖d‖) =
    (‖r‖ * ‖d‖ + γ * (‖r‖ * (‖d‖ / β))) / (γ * β) by ring]
  exact (le_div_iff₀' (mul_pos hγ hβ)).mpr hs

/-- **Averagedness of Davis–Yin splitting.** The average coefficient is
`2β / (4β − γ)` for a `β`-cocoercive forward field.
This is the averagedness estimate of [davis2017]. -/
@[main_result, cite davis2017 "Averagedness of the three-operator map" (relation := exact)]
theorem isAveraged_davisYin (hA : A.IsMonotone) (hB : B.IsMonotone)
    (hJA : A.IsResolvent γ JA) (hJB : B.IsResolvent γ JB)
    (hC : IsCocoerciveOn β (fun x ↦ innerSL ℝ (C x)) univ)
    (hγ : 0 < γ) (hstep : γ < 2 * β) :
    IsAveraged (2 * β / (4 * β - γ)) (davisYinStep γ JA JB C) := by
  let T := davisYinStep γ JA JB C
  let c := (4 * β - γ) / (2 * β)
  let R := fun x ↦ x - c • (x - T x)
  have hβ : 0 < β := by linarith
  have hc : 1 < c := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have hα : 0 < c⁻¹ := inv_pos.mpr (zero_lt_one.trans hc)
  have hcoe : c⁻¹ = 2 * β / (4 * β - γ) := inv_div ..
  rw [← hcoe]
  refine ⟨hα, inv_lt_one_of_one_lt₀ hc, R, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    let d := x - y
    let q := JB x - JB y
    let e := C (JB x) - C (JB y)
    let a := fun x ↦ reflected JB x - γ • C (JB x)
    let p := JA (a x) - JA (a y)
    let r := q - p
    have he : β * ‖e‖ ^ 2 ≤ ⟪q, e⟫_ℝ := by
      rw [real_inner_comm e q]
      exact isCocoerciveOn_innerSL_iff.mp hC (mem_univ _) (mem_univ _)
    have hr : ‖r‖ ^ 2 ≤ ⟪r, d⟫_ℝ - γ * ⟪p, e⟫_ℝ :=
      norm_residual_sq_le hA hB hJA hJB hγ.le x y
    have hsq : 0 ≤ β * ‖e - (2 * β)⁻¹ • r‖ ^ 2 := by positivity
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (2 * β)⁻¹), mul_pow] at hsq
    have hb : β * (2 * β)⁻¹ = 1 / 2 := by field_simp
    have hcc : β * ((2 * β)⁻¹) ^ 2 = (4 * β)⁻¹ := by field_simp; ring
    have hbound : c * ‖r‖ ^ 2 ≤ 2 * ⟪r, d⟫_ℝ := by
      have h₁ : 0 ≤ β * ‖e‖ ^ 2 - ⟪r, e⟫_ℝ + (4 * β)⁻¹ * ‖r‖ ^ 2 := by
        have hsq' := hsq
        rw [real_inner_comm r e] at hsq'
        linear_combination hsq' - (2 * ⟪r, e⟫_ℝ) * hb + ‖r‖ ^ 2 * hcc
      have h₂ : ⟪r, e⟫_ℝ = ⟪q, e⟫_ℝ - ⟪p, e⟫_ℝ := inner_sub_left ..
      have hcoef : c = 2 * (1 - γ * (4 * β)⁻¹) := by dsimp [c]; field_simp; ring
      rw [hcoef]
      nlinarith only [hr, mul_le_mul_of_nonneg_left he hγ.le,
        mul_nonneg hγ.le h₁, congrArg (γ * ·) h₂]
    have hR : R x - R y = d - c • r := by
      change x - c • (x - davisYinStep γ JA JB C x) - (y - c • (y - davisYinStep γ JA JB C y)) = _
      change x - c • (x - (x + JA (a x) - JB x)) - (y - c • (y - (y + JA (a y) - JB y))) = _
      dsimp only [d, r, q, p]
      module
    rw [hR]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (zero_le_one.trans hc.le), mul_pow, real_inner_comm r d]
    nlinarith only [mul_le_mul_of_nonneg_left hbound (zero_le_one.trans hc.le)]
  · intro x
    change T x = (1 - c⁻¹) • x + c⁻¹ • (x - c • (x - T x))
    rw [smul_sub, smul_smul, inv_mul_cancel₀ (zero_lt_one.trans hc).ne', one_smul]
    module

/-- Every zero of the sum is the second-resolvent shadow of a Davis–Yin fixed point. -/
theorem exists_davisYin_eq_self_of_mem_zeros (hA : A.IsMonotone)
    (hB : B.IsMonotone) (hJA : A.IsResolvent γ JA) (hJB : B.IsResolvent γ JB)
    (hγ : 0 < γ) {p : H} (hp : p ∈ ((A.add B).add (SetValuedOperator.ofFunction C)).zeros) :
    ∃ x ∈ fixedPoints (davisYinStep γ JA JB C), JB x = p := by
  obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, d, hd, hab⟩ := hp
  change d = C p at hd
  subst d
  let x := p + γ • b
  have hr (u : H) : γ⁻¹ • (p + γ • u - p) = u := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
  have hbx : JB x = p := (hJB.eq_of_residual_mem hB hγ (by
    change γ⁻¹ • (p + γ • b - p) ∈ B p
    rwa [hr])).symm
  have hin : reflected JB x - γ • C (JB x) = p + γ • a := by
    have ha' : a = -(b + C p) := eq_neg_of_add_eq_zero_left (by rwa [← add_assoc])
    rw [reflected, hbx, ha']
    dsimp [x]
    module
  have hax : JA (reflected JB x - γ • C (JB x)) = p :=
    (hJA.eq_of_residual_mem hA hγ (by rwa [hin, hr])).symm
  refine ⟨x, mem_fixedPoints_iff.mpr ?_, hbx⟩
  rw [davisYinStep, hax, hbx, add_sub_cancel_right]

end OptimizationDynamics.Splitting

namespace OptimizationDynamics

export Splitting (davisYin_forward_sq_le_residual_mul isAveraged_davisYin
  exists_davisYin_eq_self_of_mem_zeros)

end OptimizationDynamics
