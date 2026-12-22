/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.MultidimGenerator
public import OptimizationDynamics.OptimalControl.Stochastic.MultidimHJB
public import OptimizationDynamics.OptimalControl.Stochastic.MultidimViscosity

/-!
# Regression Tests for Section 16 Multidimensional HJB and Second-Order Viscosity

Concrete non-vacuous witnesses for `16.10`–`16.12` on `MultiState 2` (`ℝ²`) and `#print axioms`
checks on all 12 `@[main_result]` declarations.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal InnerProductSpace Matrix
open OptimizationDynamics.Probability.Multidim
open OptimizationDynamics.OptimalControl.Stochastic

namespace OptimizationDynamicsTest.Section16HJBChecked

/-! ### `16.10` Compensated Lévy–Itô jump generator witness (zero Lévy measure & Dirac jump) -/

/-- Nonzero witness verifying `levy_jump_generator_integrable` for a unit-mass jump at `z = 1`
on `ℝ²` with `V(x) = x₀`, `∇V = e₀`, and `γ(x, a, z) = z • e₀`. -/
theorem diracJumpWitness :
    Integrable (fun z : ℝ ↦
      ((0 : MultiState 2) + z • basisVec 2 0) 0 - (0 : MultiState 2) 0 -
        (Icc (-1 : ℝ) 1).indicator (fun z ↦ ⟪basisVec 2 0, z • basisVec 2 0⟫_ℝ) z)
      (Measure.dirac (1 : ℝ)) := by
  have he0_norm : ‖basisVec 2 0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [basisVec]
  have he0_inner : ∀ h : MultiState 2, ⟪basisVec 2 0, h⟫_ℝ = h 0 := fun h ↦ by
    simp [EuclideanSpace.inner_eq_star_dotProduct, basisVec, dotProduct]
  refine levy_jump_generator_integrable (Measure.dirac (1 : ℝ)) measurableSet_Icc
    (fun (_ : MultiState 2) (_ : Unit) (z : ℝ) ↦ z • basisVec 2 0)
    (fun x ↦ x 0) (fun _ ↦ basisVec 2 0) 0 () (C₁ := 1) (C₂ := 0)
    (fun h ↦ by simp [he0_inner])
    (fun h ↦ by
      have h0 : |h 0| ≤ ‖h‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h 0
      simpa using h0)
    ?_ ?_ ?_
  · have hm : Measurable (fun z : ℝ ↦
        ((0 : MultiState 2) + z • basisVec 2 0) 0 - (0 : MultiState 2) 0 -
          (Icc (-1 : ℝ) 1).indicator (fun z ↦ ⟪basisVec 2 0, z • basisVec 2 0⟫_ℝ) z) := by
      refine Measurable.sub (Measurable.sub ?_ measurable_const)
        (Measurable.indicator ?_ measurableSet_Icc)
      · exact ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const))).measurable
      · exact (continuous_const.inner (continuous_id.smul continuous_const)).measurable
    exact hm.aestronglyMeasurable
  · exact (integrable_dirac (a := (1 : ℝ))
      (f := fun z : ℝ ↦ ‖z • basisVec 2 0‖ ^ 2) (by simp)).integrableOn
  · exact (integrable_dirac (a := (1 : ℝ))
      (f := fun z : ℝ ↦ ‖z • basisVec 2 0‖) (by simp)).integrableOn

/-! ### `16.11` Degenerate ellipticity of 2D stochastic HJB Hamiltonian -/

example (X₁ X₂ : Matrix (Fin 2) (Fin 2) ℝ) (hpsd : (X₂ - X₁).PosSemidef) :
    multiHJBHamiltonian (U := ℝ) (d := 2) (m := 1)
      (fun _ x a ↦ a • x) (fun _ _ a _ ↦ a • basisVec 2 0) (fun _ _ a ↦ a ^ 2)
      (Icc (-1 : ℝ) 1) 0 0 0 X₁ ≤
    multiHJBHamiltonian (U := ℝ) (d := 2) (m := 1)
      (fun _ x a ↦ a • x) (fun _ _ a _ ↦ a • basisVec 2 0) (fun _ _ a ↦ a ^ 2)
      (Icc (-1 : ℝ) 1) 0 0 0 X₂ :=
  multi_hjb_hamiltonian_degenerate_elliptic isCompact_Icc ⟨0, by norm_num⟩
    (fun _ _ ↦ continuous_id.smul continuous_const)
    (fun _ _ _ ↦ continuous_id.smul continuous_const)
    (fun _ _ ↦ continuous_pow 2)
    0 0 0 hpsd

/-! ### `16.12` Smooth-pair Crandall–Ishii matrix inequality witness on `ℝ²` -/

example :
    IsCrandallIshiiMatrixIneq (d := 2) (1 : ℝ) (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 := by
  have hmq_neg : ∀ x : MultiState 2,
      matQuad (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) x = -‖x‖ ^ 2 := fun x ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [matQuad, Matrix.neg_apply, Matrix.one_apply, Fin.sum_univ_two, sq]
    norm_num
    ring
  refine multi_crandall_ishii_smooth_pair zero_le_one
    (φ := fun x ↦ -(1 / 2 : ℝ) * ‖x‖ ^ 2) (ψ := fun _ ↦ (0 : ℝ))
    (x₀ := 0) (y₀ := 0) (p := 0) (q := 0)
    (fun ε hε ↦ ⟨1, one_pos, fun x _ ↦ by
      simp only [sub_zero, inner_zero_left, add_zero, hmq_neg, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
      have heq : -(1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * -‖x‖ ^ 2 = 0 := by ring
      rw [heq, abs_zero]
      positivity⟩)
    (fun ε hε ↦ ⟨1, one_pos, fun y _ ↦ by
      simp only [sub_zero, inner_zero_left, add_zero, matQuad, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, mul_zero, abs_zero]
      positivity⟩)
    ?_
  exact Filter.Eventually.of_forall fun z ↦ by
    change -(1 / 2 : ℝ) * ‖z.1‖ ^ 2 - 0 - (1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2 ≤
      -(1 / 2 : ℝ) * ‖(0 : MultiState 2)‖ ^ 2 - 0 -
        (1 / 2 : ℝ) * ‖(0 : MultiState 2) - (0 : MultiState 2)‖ ^ 2
    simp only [sub_self, norm_zero, sq, mul_zero, sub_zero]
    nlinarith [mul_self_nonneg ‖z.1‖, mul_self_nonneg ‖z.1 - z.2‖]

/-! ### `16.12` Constant zero function is a 2D second-order viscosity solution -/

example :
    IsMultiSecondOrderSolution (d := 2)
      (fun _ _ _ _ X ↦ Matrix.trace X) (univ : Set (ℝ × MultiState 2))
      (fun _ _ ↦ (0 : ℝ)) := by
  have hEll : IsMultiDegenerateElliptic (d := 2) (fun _ _ _ _ X ↦ Matrix.trace X) := by
    intro _ _ _ _ X₁ X₂ hpsd
    have hnn : 0 ≤ Matrix.trace (X₂ - X₁) := by
      simp only [Matrix.trace, Matrix.diag]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have h := hpsd.dotProduct_mulVec_nonneg (Pi.single i 1)
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h
    rw [Matrix.trace_sub] at hnn
    linarith
  exact multi_classical_is_viscosity_solution hEll isOpen_univ
    (u_t := fun _ _ ↦ 0) (gradU := fun _ _ ↦ 0) (hessU := fun _ _ ↦ 0)
    (fun _ _ ↦ Matrix.isSymm_zero)
    (fun _ _ ε hε ↦ ⟨1, one_pos, fun s y _ ↦ by
      simp only [zero_mul, inner_zero_left, matQuad, Matrix.zero_apply,
        Finset.sum_const_zero, mul_zero, add_zero, sub_self, abs_zero]
      positivity⟩)
    (fun _ _ _ ↦ by simp)

/-! ### Axiom audit on all 12 `@[main_result]` declarations -/

#print axioms controlled_multi_dynkin_trace
#print axioms controlled_multi_dynkin_stopped
#print axioms controlled_multi_martingale_zero
#print axioms levy_jump_generator_integrable
#print axioms multi_hjb_hamiltonian_degenerate_elliptic
#print axioms exists_measurable_multi_hjb_feedback
#print axioms multi_hjb_verification
#print axioms multi_hjb_verification_eq
#print axioms multi_sde_initial_l2_stability
#print axioms multi_hjb_value_lipschitz
#print axioms multi_hjb_value_lipschitz_of_sde
#print axioms multi_crandall_ishii_smooth_pair
#print axioms multi_classical_is_viscosity_solution
#print axioms multi_viscosity_subsolution_sup
#print axioms multi_viscosity_comparison_of_ishii

end OptimizationDynamicsTest.Section16HJBChecked
