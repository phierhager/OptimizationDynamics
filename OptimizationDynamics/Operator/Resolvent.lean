/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Operator.SetValued
public import OptimizationDynamics.Operator.Nonexpansive
import OptimizationDynamics.Meta.Provenance

/-!
# Resolvents of set-valued operators

`resolvent A γ` is the inverse relation `(Id + γ A)⁻¹`. A total resolvent map selects a point in
each fiber. For monotone `A` and positive `γ` each such fiber is a singleton if it is nonempty.
The resolvent depends on the whole graph, including where the operator has empty values.

## References

* [rockafellar1976], the resolvent and proximal point iteration.
* [bauschke2017], resolvents and Yosida approximations.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics.SetValuedOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The graph `Id + γ A`. -/
def idAdd (A : SetValuedOperator H) (γ : ℝ) : SetValuedOperator H :=
  fun x ↦ {z | ∃ u ∈ A x, z = x + γ • u}

/-- The inverse relation of `Id + γ A`. -/
def resolvent (A : SetValuedOperator H) (γ : ℝ) : SetValuedOperator H :=
  fun z ↦ {x | z ∈ A.idAdd γ x}

/-- The assertion that `J` is an everywhere-defined choice from the resolvent relation. -/
def IsResolvent (A : SetValuedOperator H) (γ : ℝ) (J : H → H) : Prop :=
  ∀ z, J z ∈ A.resolvent γ z

/-- The graph obtained from a resolvent by the Minty parametrization
`(J z, (z - J z) / γ)`. -/
def ofResolvent (γ : ℝ) (J : H → H) : SetValuedOperator H :=
  fun x ↦ {u | ∃ z, x = J z ∧ u = γ⁻¹ • (z - J z)}

/-- The Yosida approximation associated with the resolvent `J` at parameter `γ`. -/
noncomputable def yosida (γ : ℝ) (J : H → H) (z : H) : H := γ⁻¹ • (z - J z)

variable {A : SetValuedOperator H} {γ μ : ℝ} {J J' : H → H} {z w x y : H}

theorem mem_resolvent_iff (hγ : γ ≠ 0) :
    x ∈ A.resolvent γ z ↔ γ⁻¹ • (z - x) ∈ A x := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    rwa [show x + γ • u - x = γ • u by abel, smul_smul, inv_mul_cancel₀ hγ, one_smul]
  · intro h
    refine ⟨_, h, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ hγ, one_smul]
    abel

theorem IsResolvent.yosida_mem (hJ : A.IsResolvent γ J) (hγ : γ ≠ 0) (z : H) :
    yosida γ J z ∈ A (J z) := (mem_resolvent_iff hγ).mp (hJ z)

/-- Certify a supplied resolvent by checking its pointwise residual inclusion. -/
theorem isResolvent_iff_yosida_mem (hγ : γ ≠ 0) :
    A.IsResolvent γ J ↔ ∀ z, yosida γ J z ∈ A (J z) :=
  forall_congr' fun _ ↦ mem_resolvent_iff hγ

/-- Firm nonexpansiveness on any pair of defined resolvent values. -/
theorem IsMonotone.norm_sub_sq_le_inner_of_mem_resolvent (hA : A.IsMonotone) (hγ : 0 ≤ γ)
    (hx : x ∈ A.resolvent γ z) (hy : y ∈ A.resolvent γ w) :
    ‖x - y‖ ^ 2 ≤ ⟪x - y, z - w⟫_ℝ := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  rw [show x + γ • u - (y + γ • v) = (x - y) + γ • (u - v) by
    simp only [smul_sub]; abel,
    inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (u - v) (x - y)]
  linarith [mul_nonneg hγ (hA hu hv)]

theorem IsMonotone.eq_of_mem_resolvent (hA : A.IsMonotone) (hγ : 0 ≤ γ)
    (hx : x ∈ A.resolvent γ z) (hy : y ∈ A.resolvent γ z) : x = y := by
  have h := hA.norm_sub_sq_le_inner_of_mem_resolvent hγ hx hy
  simp only [sub_self, inner_zero_right] at h
  have hz : ‖x - y‖ ^ 2 = 0 := le_antisymm h (sq_nonneg _)
  rwa [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hz

theorem IsResolvent.unique (hJ : A.IsResolvent γ J) (hJ' : A.IsResolvent γ J')
    (hA : A.IsMonotone) (hγ : 0 ≤ γ) : J = J' :=
  funext fun z ↦ hA.eq_of_mem_resolvent hγ (hJ z) (hJ' z)

/-- A solution of the resolvent inclusion is the value of the resolvent map. -/
theorem IsResolvent.eq_of_residual_mem (hJ : A.IsResolvent γ J) (hA : A.IsMonotone)
    (hγ : 0 < γ) (hx : γ⁻¹ • (z - x) ∈ A x) : x = J z :=
  hA.eq_of_mem_resolvent hγ.le ((mem_resolvent_iff hγ.ne').mpr hx) (hJ z)

/-- A supplied resolvent equals a candidate exactly when the candidate satisfies the inclusion. -/
theorem IsResolvent.apply_eq_iff_residual_mem (hJ : A.IsResolvent γ J) (hA : A.IsMonotone)
    (hγ : 0 < γ) : J z = x ↔ γ⁻¹ • (z - x) ∈ A x := by
  refine ⟨fun h ↦ ?_, fun hx ↦ (hJ.eq_of_residual_mem hA hγ hx).symm⟩
  rw [← h]
  exact hJ.yosida_mem hγ.ne' z

/-- The resolvent of a monotone operator is firmly nonexpansive.
See [bauschke2017] for resolvents of monotone operators. -/
@[main_result, cite bauschke2017 "Resolvents and Yosida approximations" (relation := exact)]
theorem IsResolvent.firmlyNonexpansive (hJ : A.IsResolvent γ J) (hA : A.IsMonotone) (hγ : 0 ≤ γ) :
    FirmlyNonexpansive J :=
  fun z w ↦ hA.norm_sub_sq_le_inner_of_mem_resolvent hγ (hJ z) (hJ w)

/-- Zero points are exactly the fixed points of the resolvent. -/
theorem IsResolvent.apply_eq_self_iff (hJ : A.IsResolvent γ J) (hA : A.IsMonotone) (hγ : 0 < γ) :
    J z = z ↔ z ∈ A.zeros := by
  constructor
  · intro h
    have hm := hJ z
    rw [h, mem_resolvent_iff hγ.ne', sub_self, smul_zero] at hm
    exact hm
  · intro h
    exact hA.eq_of_mem_resolvent hγ.le (hJ z) ⟨0, h, by simp⟩

/-- A monotone graph is maximal if its resolvent is defined everywhere at a positive parameter. -/
theorem IsMonotone.isMaximallyMonotone_of_isResolvent (hA : A.IsMonotone)
    (hγ : 0 < γ) (hJ : A.IsResolvent γ J) : A.IsMaximallyMonotone := by
  refine ⟨hA, fun B hAB hB x v hv ↦ ?_⟩
  let z := x + γ • v
  obtain ⟨u, hu, he⟩ := hJ z
  have h : J z = x := hB.eq_of_mem_resolvent hγ.le
    ⟨u, hAB _ hu, he⟩ ⟨v, hv, rfl⟩
  rw [h] at hu he
  have hvu : γ • v = γ • u := add_left_cancel he
  have hvu' : v = u := by
    simpa only [smul_smul, inv_mul_cancel₀ hγ.ne', one_smul] using congrArg (γ⁻¹ • ·) hvu
  exact hvu'.symm ▸ hu

/-- The Minty parametrization reconstructs the graph from its total resolvent. -/
theorem IsResolvent.ofResolvent_eq (hJ : A.IsResolvent γ J) (hA : A.IsMonotone) (hγ : 0 < γ) :
    ofResolvent γ J = A := by
  ext x u
  constructor
  · rintro ⟨z, rfl, rfl⟩
    exact hJ.yosida_mem hγ.ne' z
  · intro hu
    let z := x + γ • u
    have hx : x ∈ A.resolvent γ z := ⟨u, hu, rfl⟩
    have h := hA.eq_of_mem_resolvent hγ.le (hJ z) hx
    refine ⟨z, h.symm, ?_⟩
    rw [h, show z - x = γ • u by dsimp [z]; abel, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]

/-- Every firmly nonexpansive map is a resolvent of its Minty graph.
See [bauschke2017] for the resolvent parametrization. -/
@[main_result, cite bauschke2017 "Minty's parametrization" (relation := exact)]
theorem isMaximallyMonotone_ofResolvent (hJ : FirmlyNonexpansive J) (hγ : 0 < γ) :
    (ofResolvent γ J).IsMaximallyMonotone ∧ (ofResolvent γ J).IsResolvent γ J := by
  have hres : (ofResolvent γ J).IsResolvent γ J := fun z ↦
    (mem_resolvent_iff hγ.ne').mpr ⟨z, rfl, rfl⟩
  have hmon : (ofResolvent γ J).IsMonotone := by
    rintro _ _ _ _ ⟨z, rfl, rfl⟩ ⟨w, rfl, rfl⟩
    rw [← smul_sub, show z - J z - (w - J w) = (z - w) - (J z - J w) by abel,
      real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_comm (J z - J w) (z - w)]
    exact mul_nonneg (inv_nonneg.mpr hγ.le) (sub_nonneg.mpr (hJ z w))
  exact ⟨hmon.isMaximallyMonotone_of_isResolvent hγ hres, hres⟩

/-- The Yosida approximation is Lipschitz with constant `1/γ` in norm. -/
theorem IsResolvent.norm_yosida_sub_le (hJ : A.IsResolvent γ J) (hA : A.IsMonotone) (hγ : 0 < γ)
    (z w : H) : ‖yosida γ J z - yosida γ J w‖ ≤ γ⁻¹ * ‖z - w‖ := by
  rw [yosida, yosida, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ.le)]
  exact mul_le_mul_of_nonneg_left ((hJ.firmlyNonexpansive hA hγ.le).id_sub.norm_sub_le z w)
    (inv_nonneg.mpr hγ.le)

/-- Strong monotonicity contracts the resolvent by the factor `1 / (1 + γ μ)`.
See [bauschke2017] for resolvents of strongly monotone operators. -/
@[main_result, cite bauschke2017 "Resolvents of strongly monotone operators" (relation := exact)]
theorem IsResolvent.contraction_of_strongMonotonicity (hJ : A.IsResolvent γ J)
    (hA : A.IsStronglyMonotone μ) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (z w : H) :
    ‖J z - J w‖ ≤ (1 + γ * μ)⁻¹ * ‖z - w‖ := by
  obtain ⟨u, hu, hz⟩ := hJ z
  obtain ⟨v, hv, hw⟩ := hJ w
  have h := hA hu hv
  have he : z - w = (J z - J w) + γ • (u - v) := by
    calc
      z - w = (J z + γ • u) - (J w + γ • v) := congrArg₂ (· - ·) hz hw
      _ = _ := by simp only [smul_sub]; abel
  have hi := real_inner_le_norm (J z - J w) (z - w)
  conv at hi => lhs; rw [he, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm (u - v) (J z - J w)]
  have hq : 0 < 1 + γ * μ := by positivity
  have hb : (1 + γ * μ) * ‖J z - J w‖ ^ 2 ≤ ‖J z - J w‖ * ‖z - w‖ := by
    nlinarith [mul_le_mul_of_nonneg_left h hγ]
  by_cases hn : ‖J z - J w‖ = 0
  · rw [hn]; positivity
  rw [le_inv_mul_iff₀ hq]
  apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn))).mp
  nlinarith [hb]

end OptimizationDynamics.SetValuedOperator

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias SetValuedOperator.IsResolvent.norm_sub_le_of_stronglyMonotone :=
  OptimizationDynamics.SetValuedOperator.IsResolvent.contraction_of_strongMonotonicity

alias SetValuedOperator.mintyParametrization :=
  OptimizationDynamics.SetValuedOperator.isMaximallyMonotone_ofResolvent

end OptimizationDynamics
