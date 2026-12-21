/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.OptimalControl.Stochastic.Multidim.MultiFBSDEContinuation
import OptimizationDynamics.OptimalControl.Stochastic.Multidim.MultiAdjointSMP

/-! # Verification Tests for Multidimensional BSDEs, FBSDEs, and Stochastic Adjoint SMP

Concrete instantiations and axiom audits for Sections `16.15`, `16.16`, and `16.17`:
- `16.15`: `multi_bsde_stability_le`, `existsUnique_multi_bsde_pardoux_peng`
- `16.16`: `multi_fbsde_monotone_apriori_le`, `existsUnique_multi_coupled_fbsde_monotone`,
  `existsUnique_multi_decoupled_fbsde`
- `16.17`: `existsUnique_multi_stochastic_adjoint`, `multi_stochastic_duality_identity`,
  `existsUnique_multi_second_order_adjoint`, `multi_second_order_adjoint_symmetric`,
  `multi_sufficient_smp`
- Supporting Itô product rule: `multiItoProduct_expected_subinterval`
-/

open MeasureTheory ProbabilityTheory
open MathFin.FilteredIto.CommonPredictable
open MathFin.ItoIntegralL2
open OptimizationDynamics.Probability.Multidim
open OptimizationDynamics.OptimalControl.Stochastic.Multidim
open scoped NNReal RealInnerProductSpace BigOperators Matrix

namespace OptimizationDynamicsTest.MultiBSDEFBSDESMPChecked

section AxiomChecks

#print axioms multiItoProduct_expected_subinterval
#print axioms multi_bsde_stability_le
#print axioms existsUnique_multi_bsde_pardoux_peng
#print axioms multi_fbsde_monotone_apriori_le
#print axioms existsUnique_multi_coupled_fbsde_monotone
#print axioms existsUnique_multi_decoupled_fbsde
#print axioms existsUnique_multi_stochastic_adjoint
#print axioms multi_stochastic_duality_identity
#print axioms existsUnique_multi_second_order_adjoint
#print axioms multi_second_order_adjoint_symmetric
#print axioms multi_sufficient_smp

end AxiomChecks

section ConcreteWitnesses

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- Concrete `16.15` witness: a linear `d`-dimensional, `m`-Brownian BSDE `f(t, ω, y, z) = -λ y`
with constant terminal datum `ξ` satisfies Pardoux–Peng global existence and uniqueness on any
finite horizon `T : ℝ≥0`. -/
example (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T lam : ℝ≥0)
    (hmrt : HasMultiMRT (d := d) hW T) (ξ₀ : MultiState d) :
    (∃ Y Z β Y₀,
      IsMultiBSDESolution hW T (fun _ _ y _ ↦ -(lam : ℝ) • y) (fun _ ↦ ξ₀) Y Z β Y₀ ∧
        IsStronglyPredictable ℱ Y) ∧
      ∀ Y₁ Z₁ β₁ Y₁₀ Y₂ Z₂ β₂ Y₂₀,
        IsMultiBSDESolution hW T (fun _ _ y _ ↦ -(lam : ℝ) • y) (fun _ ↦ ξ₀) Y₁ Z₁ β₁ Y₁₀ →
        IsMultiBSDESolution hW T (fun _ _ y _ ↦ -(lam : ℝ) • y) (fun _ ↦ ξ₀) Y₂ Z₂ β₂ Y₂₀ →
        (Y₁₀ =ᵐ[μ] Y₂₀) ∧ (∀ a j, Z₁ a j = Z₂ a j) ∧ (∀ a, β₁ a = β₂ a) ∧
          (∀ᵐ ω ∂μ, ∀ t ≤ T, Y₁ t ω = Y₂ t ω) := by
  refine existsUnique_multi_bsde_pardoux_peng hW (Ly := lam) (Lz := 0) hmrt
    (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ y₁ y₂ _ _ ↦ ?_)
    (fun _ ↦ by simp)
    stronglyMeasurable_const (memLp_const ξ₀)
  rw [show -(lam : ℝ) • y₁ - -(lam : ℝ) • y₂ = -(lam : ℝ) • (y₁ - y₂) by rw [smul_sub],
    norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg lam.coe_nonneg]
  simp

/-- Concrete `16.16` witness: a linear-monotone fully coupled `d`-dimensional FBSDE
`b = -y`, `σ = 0`, `f = x`, `g = x` satisfies the Peng–Wu (1999) monotonicity condition with
`β₁ = 1`, `μ₁ = 1` on any finite horizon `T : ℝ≥0`. -/
example (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (hmrt : HasMultiMRT (d := d) hW T) (x₀ : MultiState d) :
    let D : MultiFBSDEData ℱ μ T d m :=
      { b := fun _ _ _ y _ ↦ -y
        σ := fun _ _ _ _ _ _ _ ↦ 0
        f := fun _ _ x _ _ ↦ x
        g := fun _ x ↦ x
        L := 1
        b_sm := fun _ _ _ ↦ stronglyMeasurable_const
        σ_sm := fun _ _ _ _ _ ↦ stronglyMeasurable_const
        f_sm := fun _ _ _ ↦ stronglyMeasurable_const
        g_sm := fun _ ↦ stronglyMeasurable_const
        b_lip := fun _ _ x₁ x₂ y₁ y₂ z₁ z₂ ↦ by
          simp only [NNReal.coe_one, one_mul, neg_sub_neg, norm_sub_rev]
          linarith [norm_nonneg (x₁ - x₂), Real.sqrt_nonneg (frobNormSq fun a j ↦ z₁ a j - z₂ a j)]
        σ_lip := fun _ _ _ _ _ _ _ _ ↦ by
          simp only [sub_self, frobNormSq_eq_sum_sq, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, Finset.sum_const_zero, Real.sqrt_zero, NNReal.coe_one,
            one_mul]
          positivity
        f_lip := fun _ _ x₁ x₂ y₁ y₂ z₁ z₂ ↦ by
          simp only [NNReal.coe_one, one_mul]
          linarith [norm_nonneg (y₁ - y₂), Real.sqrt_nonneg (frobNormSq fun a j ↦ z₁ a j - z₂ a j)]
        g_lip := fun _ x₁ x₂ ↦ by simp
        b0_mem := fun _ ↦ by simp
        σ0_mem := fun _ _ ↦ by simp
        f0_mem := fun _ ↦ by simp
        g0_mem := by simp }
    (∃ X Y Z bP fP σP Y₀,
      IsMultiCoupledFBSDESolution hW T D.b D.f D.σ D.g (fun _ ↦ x₀) X Y Z bP fP σP Y₀) ∧
      ∀ X₁ Y₁ Z₁ b₁ f₁ σ₁ Y₁₀ X₂ Y₂ Z₂ b₂ f₂ σ₂ Y₂₀,
        IsMultiCoupledFBSDESolution hW T D.b D.f D.σ D.g (fun _ ↦ x₀) X₁ Y₁ Z₁ b₁ f₁ σ₁ Y₁₀ →
        IsMultiCoupledFBSDESolution hW T D.b D.f D.σ D.g (fun _ ↦ x₀) X₂ Y₂ Z₂ b₂ f₂ σ₂ Y₂₀ →
        (∀ a j, Z₁ a j = Z₂ a j) ∧
          (∀ a, b₁ a = b₂ a) ∧ (∀ a, f₁ a = f₂ a) ∧ (∀ a j, σ₁ a j = σ₂ a j) ∧
          (Y₁₀ =ᵐ[μ] Y₂₀) ∧
          (∀ᵐ ω ∂μ, ∀ t ≤ T, X₁ t ω = X₂ t ω) ∧
          (∀ᵐ ω ∂μ, ∀ t ≤ T, Y₁ t ω = Y₂ t ω) := by
  intro D
  have hmono : IsPengWuMonotone D 1 1 := by
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · intro ω x₁ x₂
      simp [D]
    · intro t ω x₁ x₂ y₁ y₂ z₁ z₂
      simp only [D, frobInner, mul_zero, Finset.sum_const_zero, sub_zero, neg_sub_neg, one_mul]
      rw [show y₂ - y₁ = -(y₁ - y₂) by abel, inner_neg_right,
        real_inner_self_eq_norm_sq (x₁ - x₂), real_inner_self_eq_norm_sq (y₁ - y₂)]
      linarith [sq_nonneg ‖y₁ - y₂‖]
  exact existsUnique_multi_coupled_fbsde_monotone hW hmrt D hmono
    stronglyMeasurable_const (memLp_const x₀)

/-- Concrete `16.17` witness: the `2×2` symmetric matrix second-order adjoint BSDE with zero
drift/diffusion Jacobians and symmetric constant Hessians `Hxx = I₂`, `gxx = I₂` has a unique
solution `(P, Q)` that remains symmetric for all `t ≤ T` a.s. -/
example (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (hmrt : HasMultiMRT (d := 2 * 2) hW T) :
    ∃ (P : ℝ≥0 → Ω → Matrix (Fin 2) (Fin 2) ℝ)
      (Q : Fin (2 * 2) → Fin m → PredictableL2 μ ℱ T)
      (β : Fin (2 * 2) → PredictableL2 μ ℱ T)
      (P₀ : Ω → Matrix (Fin 2) (Fin 2) ℝ),
      IsMultiSecondOrderAdjoint hW T
        (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) P Q β P₀ ∧
      (∀ᵐ ω ∂μ, ∀ t ≤ T, (P t ω)ᵀ = P t ω) ∧
      (∀ k j, Q (matTransposePerm 2 k) j = Q k j) := by
  obtain ⟨⟨P, Q, β, P₀, hS, _⟩, _⟩ :=
    existsUnique_multi_second_order_adjoint (d := 2) (m := m) hW hmrt
      (bx := fun _ _ ↦ 0) (σx := fun _ _ _ ↦ 0)
      (Hxx := fun _ _ ↦ 1) (gxx := fun _ ↦ 1) (M := 0)
      (fun _ _ ↦ stronglyMeasurable_const)
      (fun _ _ _ ↦ stronglyMeasurable_const)
      (fun _ _ ↦ stronglyMeasurable_const)
      (fun _ _ ↦ by simp [matFrobSq])
      (fun _ _ _ ↦ by simp [matFrobSq])
      (fun _ _ ↦ memLp_const _)
      (fun _ _ ↦ stronglyMeasurable_const)
      (fun _ _ ↦ memLp_const _)
  have hsym := multi_second_order_adjoint_symmetric (d := 2) (m := m) hW hmrt
    (bx := fun _ _ ↦ 0) (σx := fun _ _ _ ↦ 0)
    (Hxx := fun _ _ ↦ 1) (gxx := fun _ ↦ 1) (M := 0)
    (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ _ ↦ stronglyMeasurable_const)
    (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ ↦ by simp [matFrobSq])
    (fun _ _ _ ↦ by simp [matFrobSq])
    (fun _ _ ↦ memLp_const _)
    (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ ↦ memLp_const _)
    (fun _ _ ↦ Matrix.transpose_one)
    (fun _ ↦ Matrix.transpose_one)
    hS
  exact ⟨P, Q, β, P₀, hS, hsym.1, hsym.2⟩

end ConcreteWitnesses

end OptimizationDynamicsTest.MultiBSDEFBSDESMPChecked
