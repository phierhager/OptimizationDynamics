/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Operator.Resolvent
import OptimizationDynamics.Operator.Minty
import OptimizationDynamics.Meta.Provenance
import Mathlib.Topology.MetricSpace.Contracting
import OptimizationDynamics.Foundations.Analysis.InnerProductSpace.WeakConvergence
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace

/-!
# Maximal monotonicity of a Lipschitz perturbation

A short resolvent step for a sum with a globally Lipschitz monotone field can be
solved by a contraction. This gives the maximality and graph closedness used by
forward–backward–forward splitting. Starting from maximality of the base graph, Minty's theorem
constructs its resolvent; choosing the reciprocal of one plus the Lipschitz bound supplies
the required short step automatically.
-/

public section

open Function Filter Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.SetValuedOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {A : SetValuedOperator H} {F J : H → H} {γ : ℝ} {L : NNReal}

/-- A monotone operator with a total resolvent stays maximal monotone after adding a
globally monotone Lipschitz field, provided that the resolvent step is short enough
for the contraction argument. -/
theorem isMaximallyMonotone_add_ofFunction (hA : A.IsMonotone) (hJ : A.IsResolvent γ J)
    (hF : (ofFunction F).IsMonotone) (hL : LipschitzWith L F)
    (hγ : 0 < γ) (hstep : γ * (L : ℝ) < 1) :
    (A.add (ofFunction F)).IsMaximallyMonotone := by
  have hmono : (A.add (ofFunction F)).IsMonotone := by
    rintro x y u v ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    rw [add_sub_add_comm, inner_add_left]
    exact add_nonneg (hA ha hc) (hF hb hd)
  let k : NNReal := ⟨γ * L, mul_nonneg hγ.le L.coe_nonneg⟩
  have hcon (z : H) : ContractingWith k (fun y ↦ J (z - γ • F y)) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    · exact_mod_cast hstep
    rw [dist_eq_norm, dist_eq_norm]
    refine ((hJ.firmlyNonexpansive hA hγ.le).norm_sub_le _ _).trans ?_
    rw [show z - γ • F x - (z - γ • F y) = -(γ • (F x - F y)) by module,
      norm_neg, norm_smul, Real.norm_of_nonneg hγ.le]
    have hd : ‖F x - F y‖ ≤ L * ‖x - y‖ := by
      simpa only [dist_eq_norm] using hL.dist_le_mul x y
    exact (mul_le_mul_of_nonneg_left hd hγ.le).trans_eq (mul_assoc _ _ _).symm
  refine hmono.isMaximallyMonotone_of_isResolvent hγ
    (J := fun z ↦ (hcon z).fixedPoint) ?_
  intro z
  let p := (hcon z).fixedPoint
  have hp : J (z - γ • F p) = p := (hcon z).fixedPoint_isFixedPt
  have ha := (mem_resolvent_iff hγ.ne').mp (hJ (z - γ • F p))
  rw [hp] at ha
  refine (mem_resolvent_iff hγ.ne').mpr ⟨_, ha, F p, rfl, ?_⟩
  rw [show z - γ • F p - p = (z - p) - γ • F p by abel,
    smul_sub, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul, sub_add_cancel]

/-- A maximal monotone graph remains maximal monotone after adding an everywhere-defined
globally Lipschitz monotone field. This is the Lipschitz perturbation case of the sum theory in
[bauschke2017]. Minty's theorem constructs the total resolvent and a short enough parameter,
so neither a supplied resolvent nor a step-size certificate is required. -/
@[main_result, cite bauschke2017 (relation := specializes)]
theorem IsMaximallyMonotone.add_of_lipschitz (hA : A.IsMaximallyMonotone)
    (hF : (ofFunction F).IsMonotone) (hL : LipschitzWith L F) :
    (A.add (ofFunction F)).IsMaximallyMonotone := by
  let γ : ℝ := ((L : ℝ) + 1)⁻¹
  have hpos : 0 < (L : ℝ) + 1 := by positivity
  have hγ : 0 < γ := inv_pos.mpr hpos
  have hstep : γ * (L : ℝ) < 1 := by
    dsimp [γ]
    rw [inv_mul_eq_div, div_lt_one hpos]
    linarith
  exact isMaximallyMonotone_add_ofFunction hA.isMonotone
    (hA.isResolvent_resolventMap hγ) hF hL hγ hstep

/-- The graph of a maximal monotone operator is sequentially closed for a weakly
converging first component and a strongly vanishing second component. -/
theorem IsMaximallyMonotone.mem_zeros_of_weak_tendsto_of_tendsto_zero
    (hA : A.IsMaximallyMonotone) {y v : ℕ → H} {p : H}
    (hv : ∀ n, v n ∈ A (y n))
    (hy : Tendsto (fun n ↦ toWeakSpace ℝ H (y n)) atTop (𝓝 (toWeakSpace ℝ H p)))
    (hv0 : Tendsto v atTop (𝓝 0)) : p ∈ A.zeros := by
  obtain ⟨C, hC⟩ := (isBounded_range_of_tendsto_toWeakSpace hy).exists_norm_le
  apply hA.mem_of_related
  intro z w hw
  have hsmall : Tendsto (fun n ↦ ⟪v n, y n - z⟫_ℝ) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n ↦ ‖v n‖ * (C + ‖z‖)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [norm_zero, zero_mul] using hv0.norm.mul_const (C + ‖z‖)
    refine squeeze_zero_norm' ?_ hlim
    · filter_upwards with n
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm (v n) (y n - z)).trans
        (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
          (add_le_add (hC _ (mem_range_self n)) le_rfl)) (norm_nonneg _))
  have hweak := tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hy w
  have hlim : Tendsto (fun n ↦ ⟪v n - w, y n - z⟫_ℝ) atTop
      (𝓝 ⟪(0 : H) - w, p - z⟫_ℝ) := by
    simpa only [inner_sub_left, inner_sub_right w, real_inner_comm _ w,
      inner_zero_left, sub_zero] using hsmall.sub (hweak.sub_const ⟪z, w⟫_ℝ)
  exact ge_of_tendsto' hlim fun n ↦ hA.isMonotone (hv n) hw

end OptimizationDynamics.SetValuedOperator
