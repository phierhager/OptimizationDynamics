/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Prox.FrechetConvex
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Energy convergence, effective domains, and limiting subgradients

A finite upward jump rejects graph limits with the wrong energy. Nonclosed indicators
separate exterior limiting normals from subgradients, while coordinate axes give a
nonconvex limiting subdifferential. Convex bridges retain exterior emptiness; smooth
quadratic perturbations retain boundary normals. Empty products and a dilation also
exercise the calculus beyond nonempty isometric coordinates.
-/

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace NNReal
open OptimizationDynamics.VariationalAnalysis

namespace OptimizationDynamicsTest.LimitingSubdiff

-- Infinite base values remain empty in the limiting construction.
example {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    limitingSubdiff (fun _ : E ↦ (⊤ : EReal)) x = ∅ ∧
      limitingSubdiff (fun _ : E ↦ (⊥ : EReal)) x = ∅ :=
  ⟨limitingSubdiff_eq_empty_of_eq_top rfl, limitingSubdiff_eq_empty_of_eq_bot rfl⟩

private def jump (x : ℝ) : EReal := if x = 0 then 1 else 0

private lemma frechetSubdiff_jump_zero : frechetSubdiff jump 0 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro ξ hξ
  let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hineq : ∀ᶠ n in atTop, 1 + ξ (u n) - ‖u n‖ ≤ 0 := by
    filter_upwards [hu.eventually (hξ.2.2 1 zero_lt_one)] with n hn
    have hn0 : u n ≠ 0 := by dsimp [u]; positivity
    have hzero : jump 0 = ((1 : ℝ) : EReal) := by norm_num [jump]
    have hun : jump (u n) = ((0 : ℝ) : EReal) := by
      simp only [jump, ite_eq_right hn0, EReal.coe_zero]
    rw [hzero, EReal.toReal_coe, sub_zero, one_mul, hun] at hn
    exact EReal.coe_le_coe_iff.mp hn
  have hl : Tendsto (fun n ↦ 1 + ξ (u n) - ‖u n‖) atTop (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds.add (ξ.continuous.tendsto 0 |>.comp hu)).sub hu.norm
  have hbad := le_of_tendsto hl hineq
  norm_num at hbad

private lemma limitingSubdiff_jump_zero : limitingSubdiff jump 0 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro ξ ⟨_, _, u, η, hmem, _, hval, _⟩
  have hlarge : ∀ᶠ n in atTop, (1 / 2 : ℝ) < (jump (u n)).toReal := by
    apply hval.eventually
    simpa [jump] using (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨n, hn⟩ := hlarge.exists
  have hun : u n = 0 := by
    by_contra hne
    norm_num [jump, hne] at hn
  have hm := hmem n
  rw [hun, frechetSubdiff_jump_zero] at hm
  exact hm

-- Nearby regular gradients converge in point and dual norm, but not in energy.
example :
    (∀ n : ℕ, (0 : ℝ →L[ℝ] ℝ) ∈ frechetSubdiff jump (1 / ((n : ℝ) + 1))) ∧
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) ∧
    limitingSubdiff jump 0 = ∅ := by
  refine ⟨fun n ↦ ?_, tendsto_one_div_add_atTop_nhds_zero_nat, limitingSubdiff_jump_zero⟩
  have hn : 1 / ((n : ℝ) + 1) ≠ 0 := by positivity
  have hjump : jump (1 / ((n : ℝ) + 1)) = 0 := by
    simp only [jump, ite_eq_right hn]
  refine zero_mem_frechetSubdiff_of_isLocalMin (by rw [hjump]; exact EReal.zero_ne_bot)
    (by rw [hjump]; exact EReal.zero_ne_top) (Eventually.of_forall fun y ↦ ?_)
  simp only [jump, hn, ↓reduceIte]
  split_ifs <;> norm_num

-- An infeasible boundary has a limiting normal, but no indicator subgradient.
example : limitingSubdiff ((Ioi (0 : ℝ))ᶜ.indicator (fun _ ↦ (⊤ : EReal))) 0 = ∅ ∧
    (0 : ℝ →L[ℝ] ℝ) ∈ limitingNormalCone (Ioi (0 : ℝ)) 0 := by
  refine ⟨limitingSubdiff_eq_empty_of_eq_top (by simp), ?_⟩
  refine ⟨fun n : ℕ ↦ 1 / ((n : ℝ) + 1), fun _ ↦ 0,
    fun n ↦ zero_mem_frechetNormalCone_iff.mpr ?_,
    tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds⟩
  change 0 < 1 / ((n : ℝ) + 1)
  positivity

-- Limiting subgradients can be nonconvex even for a closed effective domain.
example :
    PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 ∈
      limitingSubdiff (coordAxesSetᶜ.indicator (fun _ ↦ (⊤ : EReal))) 0 ∧
    PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 ∈
      limitingSubdiff (coordAxesSetᶜ.indicator (fun _ ↦ (⊤ : EReal))) 0 ∧
    ((1 / 2 : ℝ) • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 +
      (1 / 2 : ℝ) • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1) ∉
        limitingSubdiff (coordAxesSetᶜ.indicator (fun _ ↦ (⊤ : EReal))) 0 := by
  have hx : (0 : EuclideanSpace ℝ (Fin 2)) ∈ coordAxesSet := by simp [coordAxesSet]
  simp only [mem_limitingSubdiff_indicator_compl_top_iff_mem_limitingNormalCone hx,
    mem_limitingNormalCone_coordAxesSet_zero_iff]
  norm_num

open Classical in
-- The existing convex graph agrees at the boundary and remains empty outside the domain.
example (v : ℝ) :
    (innerSL ℝ v ∈ limitingSubdiff
      (fun y : ℝ ↦ if y ∈ Ici (0 : ℝ) then (0 : EReal) else ⊤) 0 ↔ v ≤ 0) ∧
    limitingSubdiff
      (fun y : ℝ ↦ if y ∈ Ici (0 : ℝ) then (0 : EReal) else ⊤) (-1) = ∅ := by
  refine ⟨?_, limitingSubdiff_eq_empty_of_eq_top (by norm_num)⟩
  have hb := OptimizationDynamics.Prox.mem_subdifferentialOn_iff_mem_limitingSubdiff
    (v := v) (x := (0 : ℝ)) (convexOn_const (0 : ℝ) (convex_Ici (0 : ℝ)))
  simp only [EReal.coe_zero] at hb
  have hgraph : v ∈ OptimizationDynamics.subdifferentialOn (fun _ ↦ (0 : ℝ))
      (Ici (0 : ℝ)) 0 ↔ v ≤ 0 := by
    constructor
    · intro h
      simpa using h.2 1 (by simp)
    · intro hv
      refine ⟨by simp, fun y hy ↦ ?_⟩
      simpa [mul_comm] using mul_nonpos_of_nonpos_of_nonneg hv hy
  convert! hb.symm.trans hgraph using 1

-- A C¹ quadratic does not change the limiting boundary gradients when its derivative is zero.
example : -(ContinuousLinearMap.id ℝ ℝ) ∈ limitingSubdiff
    (fun y : ℝ ↦ (Ici (0 : ℝ))ᶜ.indicator (fun _ ↦ (⊤ : EReal)) y + (y ^ 2 : ℝ)) 0 := by
  rw [mem_limitingSubdiff_add_coe_iff_of_contDiffAt
    (g := fun y : ℝ ↦ y ^ 2) (by fun_prop)]
  have hd : fderiv ℝ (fun y : ℝ ↦ y ^ 2) 0 = 0 := by
    convert! (((hasStrictDerivAt_id (0 : ℝ)).pow 2).hasStrictFDerivAt.hasFDerivAt).fderiv using 1
    simp
  rw [hd, sub_zero,
    mem_limitingSubdiff_indicator_compl_top_iff_mem_limitingNormalCone (by simp)]
  apply frechetNormalCone_subset_limitingNormalCone
  rw [mem_frechetNormalCone_iff_of_convex (convex_Ici 0) (by simp)]
  intro y hy
  simpa using hy

-- The finite product rule includes the empty index type, without a hidden Nonempty assumption.
example : (0 : (Fin 0 → ℝ) →L[ℝ] ℝ) ∈
    limitingSubdiff (fun y : Fin 0 → ℝ ↦ ∑ i, ((y i : ℝ) : EReal)) 0 := by
  convert! mem_limitingSubdiff_sum_pi
    (φ := fun _ : Fin 0 ↦ fun y : ℝ ↦ (y : EReal))
    (x := 0) (ξ := fun _ ↦ (0 : ℝ →L[ℝ] ℝ)) (fun i ↦ Fin.elim0 i) using 1

private def dilateTwo : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) (by norm_num))

-- Linear pullback applies to a dilation, whose norm distortion is not an isometry.
example : ‖dilateTwo 1‖ = 2 ∧
    (ContinuousLinearMap.id ℝ ℝ).comp (dilateTwo : ℝ →L[ℝ] ℝ) ∈
      limitingSubdiff ((fun y : ℝ ↦ (y : EReal)) ∘ dilateTwo) 0 := by
  refine ⟨by norm_num [dilateTwo, ContinuousLinearEquiv.smulLeft], ?_⟩
  apply (mem_limitingSubdiff_comp_continuousLinearEquiv dilateTwo).mpr
  rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt
    (g := fun y : ℝ ↦ y) contDiffAt_id]
  simp

end OptimizationDynamicsTest.LimitingSubdiff
