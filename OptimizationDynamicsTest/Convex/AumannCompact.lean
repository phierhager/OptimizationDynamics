/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.MeasureTheory.Integral.AumannCompact
import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Raw Aumann compactness and its limits

Closed subspace constraints may vary without a measurable correspondence hypothesis.
Square-integrable radii need no uniform bound. Infinite-dimensional unit balls distinguish
weak and norm compactness, and infinite counting measure violates the finite-measure result.
-/

noncomputable section

open Set Filter Topology MeasureTheory Metric Bornology OptimizationDynamics.Correspondence

namespace OptimizationDynamicsTest.AumannCompact

-- Arbitrarily varying closed subspaces in any Hilbert space: no separability or Effros input.
example {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {μ : Measure Ω} [IsFiniteMeasure μ] (C : Ω → Submodule ℝ H)
    (hc : ∀ ω, IsClosed (C ω : Set H)) :
    IsCompact (toWeakSpace ℝ H ''
      aumannIntegral μ (fun ω ↦ (C ω : Set H) ∩ closedBall 0 1)) ∧
    IsClosed (aumannIntegral μ (fun ω ↦ (C ω : Set H) ∩ closedBall 0 1)) ∧
    (0 : H) ∈ aumannIntegral μ (fun ω ↦ (C ω : Set H) ∩ closedBall 0 1) := by
  have hclosed : ∀ᵐ ω ∂μ, IsClosed ((C ω : Set H) ∩ closedBall 0 1) :=
    Eventually.of_forall fun ω ↦ (hc ω).inter isClosed_closedBall
  have hconv : ∀ᵐ ω ∂μ, Convex ℝ ((C ω : Set H) ∩ closedBall 0 1) :=
    Eventually.of_forall fun ω ↦ (C ω).convex.inter (convex_closedBall (0 : H) 1)
  have hb : ∀ᵐ ω ∂μ, ∀ x ∈ (C ω : Set H) ∩ closedBall 0 1, ‖x‖ ≤ (1 : ℝ) :=
    Eventually.of_forall fun _ _ hx ↦ mem_closedBall_zero_iff.mp hx.2
  refine ⟨isCompact_toWeakSpace_image_aumannIntegral_of_uniform_bound hclosed hconv hb,
    isClosed_aumannIntegral_of_uniform_bound hclosed hconv hb, ?_⟩
  refine ⟨fun _ ↦ 0, ⟨integrable_zero Ω H μ, Eventually.of_forall fun _ ↦ by simp⟩, ?_⟩
  simp

-- A square-integrable random radius can be essentially unbounded while the raw integral is compact.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {b : Ω → ℝ}
    (hbp : MemLp b 2 μ) (hbn : ∀ᵐ ω ∂μ, 0 ≤ b ω)
    (hunbounded : ¬ ∃ R : ℝ, ∀ᵐ ω ∂μ, b ω ≤ R) :
    IsCompact (aumannIntegral μ (fun ω ↦ Icc (0 : ℝ) (b ω))) ∧
    (0 : ℝ) ∈ aumannIntegral μ (fun ω ↦ Icc (0 : ℝ) (b ω)) ∧
    ¬ ∃ R : ℝ, ∀ᵐ ω ∂μ, ∀ x ∈ Icc (0 : ℝ) (b ω), ‖x‖ ≤ R := by
  have hb : ∀ᵐ ω ∂μ, ∀ x ∈ Icc (0 : ℝ) (b ω), ‖x‖ ≤ b ω := by
    apply Eventually.of_forall
    intro ω x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  refine ⟨isCompact_aumannIntegral_of_L2_bound hbp
    (Eventually.of_forall fun _ ↦ isClosed_Icc)
    (Eventually.of_forall fun _ ↦ convex_Icc _ _) hb, ?_, ?_⟩
  · refine ⟨fun _ ↦ 0, ⟨integrable_zero Ω ℝ μ, hbn.mono fun _ hω ↦ ⟨le_rfl, hω⟩⟩, ?_⟩
    simp
  · rintro ⟨R, hR⟩
    apply hunbounded
    refine ⟨R, ?_⟩
    filter_upwards [hbn, hR] with ω hbω hRω
    simpa only [Real.norm_eq_abs, abs_of_nonneg hbω] using hRω (b ω) ⟨hbω, le_rfl⟩

-- Uniform bounds do not give norm compactness in infinite-dimensional Hilbert spaces.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hinf : ¬ FiniteDimensional ℝ H) :
    IsCompact (toWeakSpace ℝ H '' aumannIntegral (Measure.dirac (0 : ℝ))
      (fun _ ↦ closedBall (0 : H) 1)) ∧
    ¬ IsCompact (aumannIntegral (Measure.dirac (0 : ℝ)) (fun _ ↦ closedBall (0 : H) 1)) := by
  refine ⟨isCompact_toWeakSpace_image_aumannIntegral_of_uniform_bound
    (Eventually.of_forall fun _ ↦ isClosed_closedBall)
    (Eventually.of_forall fun _ ↦ convex_closedBall (0 : H) 1)
    (Eventually.of_forall fun _ _ hx ↦ mem_closedBall_zero_iff.mp hx), ?_⟩
  intro hc
  rw [aumannIntegral_dirac] at hc
  exact hinf (FiniteDimensional.of_isCompact_closedBall ℝ (by norm_num) hc)

private theorem nat_mem_count_integral (n : ℕ) :
    (n : ℝ) ∈ aumannIntegral Measure.count (fun _ : ℕ ↦ Icc (0 : ℝ) 1) := by
  let s : Set ℕ := (Finset.range n : Set ℕ)
  let f : ℕ → ℝ := s.indicator (fun _ ↦ 1)
  have hs : MeasurableSet s := (Finset.finite_toSet _).measurableSet
  have hi : Integrable f Measure.count :=
    (integrableOn_const (μ := Measure.count) (s := s) (C := (1 : ℝ))
      (by simp [s])).integrable_indicator hs
  have hmem (k : ℕ) : f k ∈ Icc (0 : ℝ) 1 := by
    by_cases hk : k ∈ s <;> simp [f, hk]
  have hint : (∫ k, f k ∂Measure.count) = (n : ℝ) := by
    change (∫ k, s.indicator (fun _ : ℕ ↦ (1 : ℝ)) k ∂Measure.count) = (n : ℝ)
    rw [integral_indicator_const (1 : ℝ) hs]
    simp only [s, measureReal_def, Measure.count_apply_finset, Finset.card_range,
      ENNReal.toReal_natCast, smul_eq_mul, mul_one]
  exact ⟨f, ⟨hi, Eventually.of_forall hmem⟩, hint⟩

-- Finite source measure is essential: a uniformly bounded closed convex fiber has unbounded
-- actual selection integrals for infinite counting measure.
example : ¬ IsCompact (toWeakSpace ℝ ℝ ''
    aumannIntegral Measure.count (fun _ : ℕ ↦ Icc (0 : ℝ) 1)) := by
  intro hc
  have hb : IsBounded (toWeakSpace ℝ ℝ ⁻¹' (toWeakSpace ℝ ℝ ''
      aumannIntegral Measure.count (fun _ : ℕ ↦ Icc (0 : ℝ) 1))) :=
    hc.isBounded_preimage_toWeakSpace
  rw [(toWeakSpace ℝ ℝ).injective.preimage_image] at hb
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have h := hR (n : ℝ) (nat_mem_count_integral n)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)] at h
  exact (not_le_of_gt hn) h

-- Fiber closedness is needed only almost everywhere; open fibers away from the atom are allowed.
example : IsCompact (aumannIntegral (Measure.dirac (0 : ℝ))
    (fun r : ℝ ↦ if r = 0 then Icc (0 : ℝ) 1 else Ioo 0 1)) := by
  apply isCompact_aumannIntegral_of_uniform_bound
  · simp only [ae_dirac_eq, Filter.eventually_pure, ite_true]
    exact isClosed_Icc
  · simp only [ae_dirac_eq, Filter.eventually_pure, ite_true]
    exact convex_Icc _ _
  · simp only [ae_dirac_eq, Filter.eventually_pure, ite_true]
    intro x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2

end OptimizationDynamicsTest.AumannCompact
