/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.ProjectedFlow.Continuous
import OptimizationDynamics.Dynamics.ProjectedFlow.Hypomonotone
import OptimizationDynamics.Dynamics.ProjectedFlow.Nonmonotone
import OptimizationDynamics.Foundations.Analysis.Calculus.TangentCone
import OptimizationDynamics.Foundations.Analysis.ODE.BanachNagumo
import OptimizationDynamics.Foundations.Analysis.ODE.ForwardInvariance
import OptimizationDynamics.Foundations.Analysis.ODE.InclusionViability
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Tests and axiom audits for `3.09`, `3.10`, and `3.11`

Instantiates the new nonmonotone/hypomonotone/continuous projected dynamical systems,
Banach-space and Marchaud-inclusion Nagumo viability theorems, and nonsmooth/Hilbert
forward-invariance criteria on concrete (nonmonotone, nonconvex, nonsmooth, and
infinite-dimensional `ℓ²`) examples, and prints axioms for every new `@[main_result]`.
-/

open Filter MeasureTheory Metric Set
open OptimizationDynamics
open OptimizationDynamics.VariationalAnalysis
open scoped NNReal

section ProjectedFlowTests

-- 3.09a: Nonmonotone negative-linear projected system on `[0, 1]` in `ℝ`.
example : ∃ γ : ℝ → ℝ, γ 0 = (1 / 2 : ℝ) ∧
    IsProjectedSolution (Icc (0 : ℝ) 1) (fun x ↦ -x) γ ∧
    ∀ η : ℝ → ℝ, IsProjectedSolution (Icc (0 : ℝ) 1) (fun x ↦ -x) η →
      ∀ t ≥ (0 : ℝ), dist (γ t) (η t) ≤ dist (1 / 2 : ℝ) (η 0) * Real.exp (1 * t) := by
  refine exists_hilbert_lipschitz_projected_solution ⟨0, by norm_num⟩ isClosed_Icc
    (convex_Icc 0 1) (L := 1) ?_ (by norm_num)
  exact LipschitzWith.of_dist_le_mul fun x y ↦ by simp

-- 3.09b: Non-Lipschitz hypomonotone field `F(x) = x³ - x` on `[0, 2]`.
example : ∃ γ : ℝ → ℝ, γ 0 = (1 : ℝ) ∧
    IsProjectedSolution (Icc (0 : ℝ) 2) (fun x ↦ x ^ 3 - x) γ ∧
    ∀ η : ℝ → ℝ, IsProjectedSolution (Icc (0 : ℝ) 2) (fun x ↦ x ^ 3 - x) η →
      ∀ t ≥ (0 : ℝ), dist (γ t) (η t) ≤ dist (1 : ℝ) (η 0) * Real.exp (1 * t) := by
  have hhypo : IsHypomonotoneOn univ 1 (fun x : ℝ ↦ x ^ 3 - x) := by
    intro x _ y _
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]
  have hcont : Continuous (fun x : ℝ ↦ x ^ 3 - x) := (continuous_pow 3).sub continuous_id
  exact exists_hilbert_hypomonotone_projected_solution ⟨0, by norm_num⟩ isClosed_Icc
    (convex_Icc 0 2) zero_le_one hhypo hcont (by norm_num)

-- 3.09c: Infinite-dimensional Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2` hypomonotone flow.
example :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    ∃ γ : ℝ → H, γ 0 = 0 ∧
      IsProjectedSolution (closedBall (0 : H) 1) (fun x ↦ -x) γ ∧
      ∀ η : ℝ → H, IsProjectedSolution (closedBall (0 : H) 1) (fun x ↦ -x) η →
        ∀ t ≥ (0 : ℝ), dist (γ t) (η t) ≤ dist (0 : H) (η 0) * Real.exp (1 * t) := by
  intro H
  exact exists_hilbert_lipschitz_projected_solution ⟨0, mem_closedBall_self zero_le_one⟩
    isClosed_closedBall (convex_closedBall 0 1) (L := 1)
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
        show -x - -y = -(x - y) by abel, norm_neg])
    (mem_closedBall_self zero_le_one)

-- 3.09d: Continuous linear-growth nonmonotone projected system in `ℝ`.
example : ∃ γ : ℝ → ℝ, γ 0 = (0 : ℝ) ∧
    IsProjectedSolution (Icc (-1 : ℝ) 1) (fun x ↦ -Real.sin x) γ := by
  refine exists_continuous_projected_dynamical_solution ⟨0, by norm_num⟩ isClosed_Icc
    (convex_Icc (-1) 1) (Real.continuous_sin.neg.continuousOn) (K := 1) zero_le_one
    (fun x _ ↦ by
      rw [Pi.neg_apply, norm_neg, Real.norm_eq_abs, one_mul, Real.norm_eq_abs]
      exact (Real.abs_sin_le_one x).trans (by linarith [abs_nonneg x]))
    (by norm_num)

end ProjectedFlowTests

section NagumoTests

-- 3.10a: Infinite-dimensional Banach-space Nagumo characterization on `ℓ²`.
example :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    let hf : LipschitzWith 1 (fun x : E ↦ -x) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
          show -x - -y = -(x - y) by abel, norm_neg]
    IsForwardInvariant (ODE.globalLipschitzFlow hf) (closedBall (0 : E) 1) ↔
      ∀ x ∈ closedBall (0 : E) 1, -x ∈ posTangentConeAt (closedBall (0 : E) 1) x := by
  intro E hf
  exact ODE.globalLipschitzFlow_nagumo_iff_banach isClosed_closedBall hf

-- 3.10b: Marchaud viability on a nonconvex disconnected closed set `[-1, 0] ∪ [1, 2]`.
example :
    let K : Set ℝ := Icc (-1) 0 ∪ Icc 1 2
    let F : ℝ → Set ℝ := fun _ ↦ Icc (-1) 1
    ∃ γ : ℝ → ℝ, γ 0 = (1 : ℝ) ∧ (∀ t ≥ (0 : ℝ), γ t ∈ K) ∧
      (∀ T ≥ (0 : ℝ), AbsolutelyContinuousOnInterval γ 0 T) ∧
      (∀ T ≥ (0 : ℝ), ∃ L : NNReal, LipschitzOnWith L γ (Icc 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ∃ v, HasDerivAt γ v t ∧ v ∈ F (γ t) := by
  intro K F
  have hF : ODE.IsMarchaudMap F :=
    { upperHemicontinuous := fun _ U hU ↦ Filter.Eventually.of_forall fun _ ↦ hU
      isCompact := fun _ ↦ isCompact_Icc
      nonempty := fun _ ↦ ⟨0, by constructor <;> norm_num⟩
      convex := fun _ ↦ convex_Icc (-1) 1
      linearGrowth := ⟨1, fun x v hv ↦ by
        rw [NNReal.coe_one, one_mul, Real.norm_eq_abs]
        have hx : 0 ≤ ‖x‖ := norm_nonneg x
        exact (abs_le.mpr hv).trans (by linarith)⟩ }
  have htan : ∀ x ∈ K, (F x ∩ posTangentConeAt K x).Nonempty := fun x hx ↦
    ⟨0, ⟨by norm_num, by norm_num⟩, zero_mem_posTangentConeAt_of_mem hx⟩
  exact hF.exists_global_viable_solution (isClosed_Icc.union isClosed_Icc) htan
    (Or.inr ⟨le_rfl, by norm_num⟩)

end NagumoTests

section ForwardInvarianceTests

-- 3.11a: Nonsmooth Clarke barrier sublevel invariance (`h(x) = |x| - 1`).
example {γ : ℝ → ℝ} (h0 : |γ 0| - 1 ≤ 0)
    (hAC : AbsolutelyContinuousOnInterval γ 0 1)
    (hdir : ∀ᵐ t ∂volume.restrict (Icc 0 1),
      ∃ v : ℝ, HasDerivAt γ v t ∧
        (0 < |γ t| - 1 →
          clarkeDirDeriv (fun x : ℝ ↦ |x| - 1) (γ t) v ≤ ((2 * (|γ t| - 1) : ℝ) : EReal))) :
    ∀ t ∈ Icc (0 : ℝ) 1, |γ t| - 1 ≤ 0 := by
  have hlip : LipschitzWith 1 (fun x : ℝ ↦ |x| - 1) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [Real.dist_eq, NNReal.coe_one, one_mul, sub_sub_sub_cancel_right]
      exact abs_abs_sub_abs_le_abs_sub x y
  exact ODE.sublevel_invariant_of_clarke_barrier zero_le_one hlip.locallyLipschitz hAC
    (m := fun _ ↦ 2) intervalIntegrable_const h0 hdir

-- 3.11b: Bony–Brezis invariance on `closedBall 0 1` for a nonautonomous linear ODE in `ℓ²`.
example :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let f : ℝ → H → H := fun t x ↦ (-Real.cos t ^ 2) • x
    ∀ {k : ℝ → ℝ} (hf : ODE.IsLocallyCaratheodoryLipschitz f k) (s t : ℝ), s ≤ t →
      MapsTo (fun x ↦ hf.evolution s x t) (closedBall (0 : H) 1) (closedBall (0 : H) 1) := by
  intro H f k hf s t hst
  have hprox : ∀ x : H, (closedBall (0 : H) 1).Nonempty →
      ∃ p ∈ closedBall (0 : H) 1, Metric.infDist x (closedBall (0 : H) 1) = dist x p :=
    fun x hne ↦ by
      have hP := isMetricProjection_metricProjection hne isClosed_closedBall.isComplete
        (convex_closedBall 0 1)
      refine ⟨metricProjection (closedBall (0 : H) 1) x, hP.mem x, le_antisymm
        (Metric.infDist_le_dist_of_mem (hP.mem x)) ?_⟩
      refine Metric.le_infDist hne |>.mpr fun y hy ↦ ?_
      simpa only [dist_eq_norm] using hP.norm_sub_apply_le x hy
  refine hf.evolution_mapsTo_closed_of_bony_brezis isClosed_closedBall hprox hst ?_
  refine .of_forall fun r x hx n hn ↦ ?_
  have hcos : 0 ≤ Real.cos r ^ 2 := sq_nonneg _
  by_cases h0 : x = 0
  · subst h0; simp [f]
  · have ⟨σ, hσ, hineq⟩ := hn
    have hinner_nn : 0 ≤ inner ℝ n x := by
      by_contra hneg
      push Not at hneg
      set α : ℝ := min 1 ((-inner ℝ n x) / ((σ + 1) * ‖x‖ ^ 2))
      have hα_pos : 0 < α := lt_min zero_lt_one (div_pos (by linarith) (by
        have : 0 < ‖x‖ := norm_pos_iff.mpr h0
        positivity))
      have hq : (1 - α) • x ∈ closedBall (0 : H) 1 := by
        rw [mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.mpr (min_le_left 1 _))]
        have hx1 : ‖x‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hx
        nlinarith [norm_nonneg x]
      have h1 := hineq ((1 - α) • x) hq
      have hsub : (1 - α) • x - x = (-α) • x := by
        rw [sub_smul, one_smul, neg_smul]; abel
      rw [hsub, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos hα_pos, mul_pow] at h1
      have h2 : -inner ℝ n x ≤ σ * α * ‖x‖ ^ 2 := by nlinarith
      have h3 : σ * α * ‖x‖ ^ 2 < -inner ℝ n x := by
        have hα_le : α ≤ (-inner ℝ n x) / ((σ + 1) * ‖x‖ ^ 2) := min_le_right _ _
        have hpos_d : 0 < (σ + 1) * ‖x‖ ^ 2 := by
          have : 0 < ‖x‖ := norm_pos_iff.mpr h0
          positivity
        have h4 : α * ((σ + 1) * ‖x‖ ^ 2) ≤ -inner ℝ n x := (le_div_iff₀ hpos_d).mp hα_le
        have hxpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h0)
        nlinarith
      linarith
    simp only [f, real_inner_smul_right]
    nlinarith

end ForwardInvarianceTests

-- Axiom audits for all 19 new `@[main_result]` declarations.
#print axioms OptimizationDynamics.exists_forced_projected_solution_lipschitz
#print axioms OptimizationDynamics.projected_hypomonotone_stability
#print axioms OptimizationDynamics.exists_hilbert_hypomonotone_projected_solution
#print axioms OptimizationDynamics.exists_hilbert_lipschitz_projected_solution
#print axioms OptimizationDynamics.exists_hilbert_lipschitzOn_projected_solution
#print axioms OptimizationDynamics.exists_continuous_projected_dynamical_solution_on
#print axioms OptimizationDynamics.exists_continuous_projected_dynamical_solution
#print axioms OptimizationDynamics.pseudomonotone_projected_dist_antitone
#print axioms ODE.exists_local_viable_ode_of_lipschitz
#print axioms ODE.globalLipschitzFlow_nagumo_iff_banach
#print axioms ODE.nonempty_inter_posTangentConeAt_of_viable_curve
#print axioms ODE.IsMarchaudMap.exists_global_viable_solution
#print axioms ODE.IsMarchaudMap.nagumo_viability_iff
#print axioms ODE.le_of_absolutelyContinuousOnInterval_ae_deriv_le_mul_above
#print axioms ODE.sublevel_invariant_of_clarke_barrier
#print axioms ODE.IsLocallyCaratheodoryLipschitz.evolution_mapsTo_sublevel_of_clarke_barrier
#print axioms ODE.mem_closed_of_ac_ae_tangent_lipschitz_hilbert
#print axioms ODE.IsLocallyCaratheodoryLipschitz.evolution_mapsTo_closed_of_tangent
#print axioms ODE.IsLocallyCaratheodoryLipschitz.evolution_mapsTo_closed_of_bony_brezis
