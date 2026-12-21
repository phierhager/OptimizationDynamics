/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.OptimalControl.Stochastic.Multidim.MultiPengSMP

/-! # Verification Tests for Peng's Multidimensional Second-Order SMP (`16.14`)

Concrete instantiations and axiom audits for Section `16.14`:
- `multi_spike_variation_linear_l2_le`
- `multi_peng_second_order_duality`
- `multi_peng_outer_product_duality`
- `multi_peng_spike_variational_formula`
- `multi_peng_necessary_smp_pointwise`
- `multi_peng_necessary_smp_ae`
-/

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto.CommonPredictable
open MathFin.ItoIntegralL2
open OptimizationDynamics.Probability.Multidim
open OptimizationDynamics.OptimalControl.Stochastic.Multidim
open scoped NNReal RealInnerProductSpace BigOperators Matrix

namespace OptimizationDynamicsTest.MultiPengSMPChecked

section AxiomChecks

#print axioms multi_spike_variation_linear_l2_le
#print axioms multi_peng_second_order_duality
#print axioms multi_peng_outer_product_duality
#print axioms multi_peng_spike_variational_formula
#print axioms multi_peng_necessary_smp_pointwise
#print axioms multi_peng_necessary_smp_ae

end AxiomChecks

section ConcreteWitnesses

/-- Concrete algebraic cancellation witness for `2×2` symmetric matrices `(P, Q)` and nonconvex
diffusion spike `δσ`: Peng's second-order driver cancels all homogeneous terms identically. -/
example (bx : Matrix (Fin 2) (Fin 2) ℝ) (σx : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
    (Hxx P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
    (hP : Pᵀ = P) (hQ : ∀ j, (Q j)ᵀ = Q j) (y : MultiState 2) (δσ : MultiState 2) :
    let b_y := multiVecOf (bx.mulVec fun a ↦ y a)
    let σ_y : Fin 1 → MultiState 2 := fun j ↦ multiVecOf ((σx j).mulVec fun a ↦ y a) + δσ
    let Y := Matrix.vecMulVec (fun a ↦ y a) (fun b ↦ y b)
    let By := Matrix.vecMulVec (fun a ↦ b_y a) (fun b ↦ y b) +
      Matrix.vecMulVec (fun a ↦ y a) (fun b ↦ b_y b) +
      ∑ j : Fin 1, Matrix.vecMulVec (fun a ↦ σ_y j a) (fun b ↦ σ_y j b)
    let Sy j := Matrix.vecMulVec (fun a ↦ σ_y j a) (fun b ↦ y b) +
      Matrix.vecMulVec (fun a ↦ y a) (fun b ↦ σ_y j b)
    let F := bxᵀ * P + P * bx + (∑ j : Fin 1, (σx j)ᵀ * P * σx j) +
      (∑ j : Fin 1, ((σx j)ᵀ * Q j + Q j * σx j)) + Hxx
    ⟪matToVec By, matToVec P⟫ + (∑ j : Fin 1, ⟪matToVec (Sy j), matToVec (Q j)⟫) -
      ⟪matToVec Y, matToVec F⟫ =
      2 * ⟪δσ, multiVecOf ((Q 0).mulVec fun a ↦ y a)⟫ +
      ⟪δσ, multiVecOf (P.mulVec fun a ↦ δσ a)⟫ +
      2 * ⟪multiVecOf ((σx 0).mulVec fun a ↦ y a), multiVecOf (P.mulVec fun a ↦ δσ a)⟫ -
      ⟪y, multiVecOf (Hxx.mulVec fun a ↦ y a)⟫ := by
  have h := matrix_outer_second_order_cancellation bx σx Hxx P Q hP hQ y
    (multiVecOf (bx.mulVec fun a ↦ y a)) (fun j ↦ multiVecOf ((σx j).mulVec fun a ↦ y a) + δσ)
  simpa only [sub_self, inner_zero_left, mul_zero, zero_add, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, add_sub_cancel_left] using h

/-- Concrete nonconvex-control witness (`U = {-1, 1}`): Peng's generalized Hamiltonian detects
optimality of `u^* = 0` with `P = 2 > 0` even when the first-order Hamiltonian vanishes
(`p = q = 0`, `b = ℓ = 0`, `σ(u) = u`). -/
example (v : ℝ) (hv : v = -1 ∨ v = 1) :
    let u_star : MultiState 1 := 0
    let σ_v : Fin 1 → MultiState 1 := fun _ ↦ multiVecOf fun _ ↦ v
    let σ_s : Fin 1 → MultiState 1 := fun _ ↦ u_star
    let P : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    pengGeneralizedHamiltonian (0 : MultiState 1) σ_s σ_s 0 0 (fun _ ↦ 0) P ≤
      pengGeneralizedHamiltonian (0 : MultiState 1) σ_v σ_s 0 0 (fun _ ↦ 0) P := by
  rcases hv with rfl | rfl <;>
    simp [pengGeneralizedHamiltonian, PiLp.inner_apply, multiVecOf_apply, Matrix.mulVec, dotProduct]

/-- Concrete `multi_peng_necessary_smp_pointwise` witness on `[0, 1]`. -/
example : (0 : ℝ) ≤ (1 : ℝ) := by
  exact multi_peng_necessary_smp_pointwise (T := 1) (t₀ := 0) (by norm_num)
    (ΔH_exp := fun _ ↦ 1) (R := fun _ ↦ 0)
    (fun ε hε _ ↦ by
      simp only [zero_add, setIntegral_const,
        Real.volume_real_Ioc_of_le (by linarith : (0 : ℝ) ≤ ε),
        sub_zero, smul_eq_mul, mul_one, add_zero]; exact hε.le)
    (by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp only [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith : (0 : ℝ) ≤ ε),
        zero_add, sub_zero, smul_eq_mul, mul_one, inv_mul_cancel₀ hε.ne'])
    (by simp)

end ConcreteWitnesses

end OptimizationDynamicsTest.MultiPengSMPChecked
