/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.ProximalPoint.HPE
import OptimizationDynamics.Convergence.ProximalPoint.RelativeSplitting
import OptimizationDynamics.Operator.Minty

/-!
# Regression tests for HPE, inexact Davis–Yin, and relative-error forward–backward splitting

Exercises `hpe_weak_convergence`, `hpe_pointwise_best_iterate_rate`, `hpe_ergodic_rate`,
`inexactDavisYin_weak_convergence`, and `relativeErrorForwardBackward_weak_convergence`
on concrete real Hilbert-space operators.
-/

open OptimizationDynamics Filter Set Topology
open scoped InnerProductSpace

section HPEAndRelativeSplittingTests

private def idOpHPE : SetValuedOperator ℝ := SetValuedOperator.ofFunction id

private lemma idOpHPE_mono : idOpHPE.IsMonotone := by
  intro x y u v hu hv
  simp only [idOpHPE, SetValuedOperator.ofFunction, Set.mem_singleton_iff, id_eq] at hu hv
  subst hu hv
  rw [real_inner_self_eq_norm_sq]
  exact sq_nonneg _

private lemma idOpHPE_maxMono : idOpHPE.IsMaximallyMonotone := by
  refine (SetValuedOperator.isMaximallyMonotone_iff_iUnion_idAdd_eq_univ
    idOpHPE_mono zero_lt_one).mpr ?_
  ext y
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  refine ⟨y / 2, y / 2, rfl, ?_⟩
  simp only [smul_eq_mul]; ring

private lemma idOpHPE_zero : (0 : ℝ) ∈ idOpHPE.zeros := by
  simp [idOpHPE, SetValuedOperator.zeros, SetValuedOperator.ofFunction]

/-- Exact proximal point for `id` with `λ = 1`: `x_k = (1/2)^k`, `y_k = v_k = (1/2)^{k+1}` is an
exact HPE sequence with `σ = 0` and `ε = 0`. -/
private lemma exact_hpe_id :
    IsHPESeq idOpHPE 0 (fun _ ↦ 1) (fun _ ↦ 0)
      (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k)
      (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1))
      (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) := by
  refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ le_rfl, ?_, ?_, ?_⟩
  · intro k
    exact idOpHPE_mono.mem_enlargement le_rfl (show (1 / 2 : ℝ) ^ (k + 1) ∈ idOpHPE _ from rfl)
  · intro k
    simp only [one_smul, zero_pow two_ne_zero, mul_zero, add_zero, zero_mul, pow_succ]
    norm_num
    ring_nf
    exact le_rfl
  · intro k
    simp only [one_smul, pow_succ]
    ring

theorem ex_hpe_weak_convergence_scalar :
    ∃ z ∈ idOpHPE.zeros,
      Tendsto (fun k ↦ toWeakSpace ℝ ℝ ((1 / 2 : ℝ) ^ k)) atTop (𝓝 (toWeakSpace ℝ ℝ z)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ ℝ ((1 / 2 : ℝ) ^ (k + 1))) atTop (𝓝 (toWeakSpace ℝ ℝ z)) :=
  (hpe_weak_convergence idOpHPE_maxMono ⟨0, idOpHPE_zero⟩
    (σ := 0) (c := 1) le_rfl zero_lt_one zero_lt_one exact_hpe_id (fun _ ↦ le_rfl)).1

theorem ex_hpe_pointwise_rate_scalar {N : ℕ} (hN : 1 ≤ N) :
    ∃ k < N, (1 / 2 : ℝ) ^ (k + 1) ∈ idOpHPE.enlargement 0 ((1 / 2 : ℝ) ^ (k + 1)) ∧
      ‖(1 / 2 : ℝ) ^ (k + 1)‖ ≤
        ((1 + 0) / (1 * Real.sqrt (1 - 0 ^ 2))) * ‖(1 : ℝ) - 0‖ / Real.sqrt (N : ℝ) := by
  obtain ⟨k, hk, hmem, hv, _⟩ := hpe_pointwise_best_iterate_rate
    (σ := 0) (c := 1) le_rfl zero_lt_one zero_lt_one exact_hpe_id (fun _ ↦ le_rfl) idOpHPE_zero hN
  exact ⟨k, hk, hmem, by simpa using hv⟩

theorem ex_hpe_ergodic_rate_scalar {N : ℕ} (hN : 1 ≤ N) :
    0 < (∑ _k ∈ Finset.range N, (1 : ℝ)) :=
  (hpe_ergodic_rate (σ := 0) le_rfl zero_lt_one exact_hpe_id idOpHPE_zero hN).1

theorem ex_inexactDavisYin_scalar :
    ∃ p ∈ Function.fixedPoints
      (Splitting.davisYinStep 1 (fun x : ℝ ↦ x / 2) id id),
      (id p) ∈ ((idOpHPE.add (SetValuedOperator.ofFunction (fun _ : ℝ ↦ (0 : ℝ)))).add
        (SetValuedOperator.ofFunction id)).zeros := by
  have hzero_mono : (SetValuedOperator.ofFunction (fun _ : ℝ ↦ (0 : ℝ))).IsMonotone := by
    intro x y u v hu hv
    simp only [SetValuedOperator.ofFunction, Set.mem_singleton_iff] at hu hv
    subst hu hv; simp
  have hJ0 : (SetValuedOperator.ofFunction (fun _ : ℝ ↦ (0 : ℝ))).IsResolvent 1 id := by
    intro x; exact ⟨0, rfl, by simp⟩
  have hJid : idOpHPE.IsResolvent 1 (fun x : ℝ ↦ x / 2) := by
    intro x; exact ⟨x / 2, rfl, by simp only [smul_eq_mul]; ring⟩
  have hC : IsCocoerciveOn (1 : ℝ) (fun u : ℝ ↦ innerSL ℝ (id u)) univ := by
    rw [isCocoerciveOn_innerSL_iff]
    intro x _ y _; simp
  have hz : (0 : ℝ) ∈ ((idOpHPE.add (SetValuedOperator.ofFunction (fun _ : ℝ ↦ (0 : ℝ)))).add
      (SetValuedOperator.ofFunction id)).zeros :=
    ⟨0, ⟨0, rfl, 0, rfl, add_zero 0⟩, 0, rfl, add_zero 0⟩
  have hstep : ∀ n : ℕ, ‖(0 : ℝ) - Splitting.davisYinStep 1 (fun x : ℝ ↦ x / 2) id id 0‖ ≤ 0 := by
    intro _; simp [Splitting.davisYinStep, reflected]
  obtain ⟨⟨p, hp, hmem, _⟩, _, _⟩ := inexactDavisYin_weak_convergence idOpHPE_mono hzero_mono
    hJid hJ0 hC zero_lt_one (by norm_num) ⟨0, hz⟩ (x := fun _ ↦ (0 : ℝ)) (ε := fun _ ↦ (0 : ℝ))
    (fun _ ↦ le_rfl) summable_zero hstep
  exact ⟨p, hp, hmem⟩

theorem ex_relativeErrorFB_id_zero :
    ∃ z ∈ (idOpHPE.add (SetValuedOperator.ofFunction (fun _ : ℝ ↦ (0 : ℝ)))).zeros,
      Tendsto (fun k ↦ toWeakSpace ℝ ℝ ((1 / 2 : ℝ) ^ k)) atTop (𝓝 (toWeakSpace ℝ ℝ z)) := by
  have hF : IsCocoerciveOn (1 : ℝ) (fun _ : ℝ ↦ innerSL ℝ (0 : ℝ)) univ := by
    rw [isCocoerciveOn_innerSL_iff]
    intro x _ y _; simp
  have hz : (0 : ℝ) ∈ (idOpHPE.add (SetValuedOperator.ofFunction (fun _ : ℝ ↦ (0 : ℝ)))).zeros :=
    ⟨0, rfl, 0, rfl, add_zero 0⟩
  have hr : IsRelErrorFBSeq idOpHPE (fun _ ↦ (0 : ℝ)) 0 (fun _ ↦ 1) (fun _ ↦ 0)
      (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k)
      (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1))
      (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) := by
    refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ le_rfl, ?_, ?_, ?_⟩
    · intro k; exact idOpHPE_mono.mem_enlargement le_rfl (show _ ∈ idOpHPE _ from rfl)
    · intro k; simp only [add_zero, one_smul, zero_pow two_ne_zero, mul_zero, zero_mul, pow_succ]
      norm_num; ring_nf; exact le_rfl
    · intro k; simp only [add_zero, one_smul, pow_succ]; ring
  obtain ⟨⟨z, hz', hx, _⟩, _, _⟩ := relativeErrorForwardBackward_weak_convergence idOpHPE_maxMono
    hF zero_lt_one (σ := 0) (c := 1) (b := 1) le_rfl zero_lt_one zero_lt_one (by norm_num)
    hr (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) ⟨0, hz⟩
  exact ⟨z, hz', hx⟩

end HPEAndRelativeSplittingTests
