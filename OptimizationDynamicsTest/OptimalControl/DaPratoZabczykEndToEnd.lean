/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.DaPratoZabczykEndToEnd

/-! # Tests for End-to-End Da Prato–Zabczyk (2014) Thm. 7.2

Instantiates `parseval_semigroup_apply` and `diag_mult_heat_hs_bound` on an arbitrary
separable real Hilbert space `H` with geometric multiplicative noise `σ_k = 2^{-k}`
(`∑' k, σ_k² = 4 / 3`).
-/

@[expose] public section

noncomputable section

open OptimizationDynamics
open OptimizationDynamics.Dynamics
open OptimizationDynamics.OptimalControl.Stochastic.DaPratoZabczykEndToEnd
open scoped RealInnerProductSpace NNReal

namespace OptimizationDynamicsTest.OptimalControl.DaPratoZabczykEndToEnd

/-- Geometric noise `σ_k = (1 / 2)^k` satisfies exact `∑' k, σ_k² = 4 / 3` and the
diagonal multiplicative stochastic heat bound on any separable real Hilbert space `H`. -/
theorem geometric_heat_hs_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {M a : ℝ} (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a)
    (e : HilbertBasis ℕ ℝ H) (x y : H) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∑' p : ℕ × ℕ,
      ⟪e p.2, S.op τ (((1 / 2 : ℝ) ^ p.1) • x - ((1 / 2 : ℝ) ^ p.1) • y)⟫ ^ 2 ≤
      M ^ 2 * Real.exp (2 * max a 0 * τ) * (4 / 3) * ‖x - y‖ ^ 2 := by
  have hsq : (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k) ^ 2) = fun k : ℕ ↦ (1 / 4 : ℝ) ^ k := by
    ext k; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hsum : Summable fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k) ^ 2 := by
    rw [hsq]; exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hval : (∑' k : ℕ, ((1 / 2 : ℝ) ^ k) ^ 2) = 4 / 3 := by
    rw [hsq, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have h := diag_mult_heat_hs_bound S hG e hsum x y hτ
  rwa [hval] at h

/-- Exact Parseval identity for the identity `C₀`-semigroup on any separable Hilbert space `H`. -/
theorem parseval_id_semigroup {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (e : HilbertBasis ℕ ℝ H) (v : H) :
    (∑' j : ℕ, ⟪e j, v⟫ ^ 2) = ‖v‖ ^ 2 := by
  let hid : C0Semigroup ℝ H :=
    { op := fun _ ↦ ContinuousLinearMap.id ℝ H
      op_zero := rfl
      op_add := fun _ _ _ _ ↦ by ext; simp
      strong_continuous := fun _ ↦ continuousOn_const }
  have hG : hid.HasGrowthBound 1 0 :=
    ⟨one_pos, fun _ _ ↦ by simpa [hid] using ContinuousLinearMap.norm_id_le⟩
  exact (parseval_semigroup_apply hid hG e le_rfl v).2.1

/-- Unconditional end-to-end instantiation of `diag_mult_heat_spde_existsUnique` with geometric
multiplicative noise `σ_k = 2^{-k}` (`∑' k, σ_k² = 4 / 3`). -/
theorem geometric_heat_spde_existsUnique {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ : MeasureTheory.Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M a : ℝ} (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a)
    (hW : OptimizationDynamics.Dynamics.StochasticConvolution.IsCountableOrthoBrownian W ℱ μ)
    (e : HilbertBasis ℕ ℝ H) (T : ℝ≥0)
    {x₀ : MeasureTheory.Lp H 2 μ}
    (hx₀ : MeasureTheory.AEStronglyMeasurable[ℱ 0] (x₀ : Ω → H) μ) := by
  have hsq : (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k) ^ 2) = fun k : ℕ ↦ (1 / 4 : ℝ) ^ k := by
    ext k; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hσ : Summable fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k) ^ 2 := by
    rw [hsq]; exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact (diag_mult_heat_spde_existsUnique (L_F := 0) S hG hW e hσ T (fun _ _ ↦ 0)
    (fun _ ↦ by simpa using continuousOn_const) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ MeasureTheory.aestronglyMeasurable_zero.congr
      (MeasureTheory.Lp.coeFn_zero H 2 μ).symm) hx₀).1

end OptimizationDynamicsTest.OptimalControl.DaPratoZabczykEndToEnd
