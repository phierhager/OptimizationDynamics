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

open OptimizationDynamics MeasureTheory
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
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M a : ℝ} (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a)
    (hW : OptimizationDynamics.Dynamics.StochasticConvolution.IsCountableOrthoBrownian W ℱ μ)
    (e : HilbertBasis ℕ ℝ H) (T : ℝ≥0)
    {x₀ : Lp H 2 μ}
    (hx₀ : AEStronglyMeasurable[ℱ 0] (x₀ : Ω → H) μ) :
    let σ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
    let hσ : Summable fun k : ℕ ↦ (σ k) ^ 2 := by
      have hsq : (fun k : ℕ ↦ (σ k) ^ 2) = fun k : ℕ ↦ (1 / 4 : ℝ) ^ k := by
        ext k; dsimp [σ]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hsq]; exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
    let L_B : ℝ≥0 := Real.toNNReal (Real.sqrt (∑' k : ℕ, (σ k) ^ 2))
    let B : H → ℕ → H := fun x k ↦ σ k • x
    let hB0 : Summable fun k : ℕ ↦ ‖B 0 k‖ ^ 2 := by simp [B]
    let hB_sum : ∀ x y : H, Summable fun k : ℕ ↦ ‖B x k - B y k‖ ^ 2 := fun x y ↦
      (hσ.mul_right (‖x - y‖ ^ 2)).congr fun k ↦ by
        dsimp [B]; rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    let hB_lip : ∀ x y : H, ∑' k : ℕ, ‖B x k - B y k‖ ^ 2 ≤ (L_B : ℝ) ^ 2 * ‖x - y‖ ^ 2 :=
      fun x y ↦ by
        have hL_sq : (L_B : ℝ) ^ 2 = ∑' k : ℕ, (σ k) ^ 2 := by
          dsimp [L_B]; rw [max_eq_left (Real.sqrt_nonneg _),
            Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]
        have heq : (fun k : ℕ ↦ ‖B x k - B y k‖ ^ 2) = fun k : ℕ ↦ (σ k) ^ 2 * ‖x - y‖ ^ 2 :=
          funext fun k ↦ by dsimp [B]; rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        rw [heq, tsum_mul_right, hL_sq]
    ∃! X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ),
      ∃ hX : OptimizationDynamics.OptimalControl.Stochastic.DaPratoZabczykComplete.IsAdaptedL2Cont
          ℱ T X,
        ∀ t : Set.Icc (0 : ℝ) (T : ℝ),
          X t = (S.op t.1).compLpL 2 μ x₀ +
            (∫ s in (0 : ℝ)..t.1,
              if _hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
                (S.op (t.1 - s)).compLpL 2 μ (0 : Lp H 2 μ)
              else 0) +
            OptimizationDynamics.OptimalControl.Stochastic.DaPratoZabczykComplete.stochConvMult
              S hG hW e B hB0 hB_sum hB_lip T
              (Real.toNNReal t.1) (Real.toNNReal_le_iff_le_coe.mpr t.2.2)
              (OptimizationDynamics.OptimalControl.Stochastic.DaPratoZabczykComplete.predVersion
                T hX) := by
  intro σ hσ L_B B hB0 hB_sum hB_lip
  exact (diag_mult_heat_spde_existsUnique (L_F := 0) S hG hW e hσ T (fun _ _ ↦ 0)
    (fun _ ↦ by simpa using continuousOn_const) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ aestronglyMeasurable_zero.congr
      (Lp.coeFn_zero H 2 μ).symm) hx₀).1

end OptimizationDynamicsTest.OptimalControl.DaPratoZabczykEndToEnd
