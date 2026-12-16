/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import OptimizationDynamics.VI.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import OptimizationDynamics.ForMathlib.Analysis.Convex.FDeriv
import OptimizationDynamics.VI.StrongMonotone
import OptimizationDynamics.Meta.Provenance

/-!
# Hilbert-space quadratic tracking control

The tracking map is an actual bounded linear operator. Differentiation gives
its adjoint gradient, and an exact quadratic expansion identifies minimizers
with the existing variational inequality. Positive control regularization
constructs a unique minimum on every nonempty closed convex admissible set,
including unbounded sets in infinite-dimensional Hilbert spaces.
-/

@[expose] public section

noncomputable section

open Set

namespace OptimizationDynamics.OptimalControl

variable {U H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (T : U →L[ℝ] H) (d : H) (α : ℝ)

/-- Squared observation error with quadratic control regularization. -/
def trackingObjective (u : U) : ℝ :=
  (1 / 2 : ℝ) * ‖T u - d‖ ^ 2 + α / 2 * ‖u‖ ^ 2

/-- The Riesz gradient of the quadratic tracking objective. -/
def trackingGradient (u : U) : U := T.adjoint (T u - d) + α • u

/-- The derivative is computed from the actual observation map and its adjoint. -/
@[main_result, folklore]
theorem hasFDerivAt_trackingObjective (u : U) :
    HasFDerivAt (trackingObjective T d α) (innerSL ℝ (trackingGradient T d α u)) u := by
  have h := (((T.hasFDerivAt).sub_const d).norm_sq.const_mul (1 / 2 : ℝ)).add
    ((hasFDerivAt_id u).norm_sq.const_mul (α / 2))
  convert! h using 1
  ext v
  simp only [trackingGradient, innerSL_apply_apply, inner_add_left, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, id_eq, smul_eq_mul]
  ring

/-- The exact quadratic remainder controls both observation and control displacement. -/
theorem trackingObjective_expansion (u v : U) :
    trackingObjective T d α v = trackingObjective T d α u +
      inner ℝ (trackingGradient T d α u) (v - u) +
      (1 / 2 : ℝ) * ‖T (v - u)‖ ^ 2 + α / 2 * ‖v - u‖ ^ 2 := by
  have h₁ : T v - d = (T u - d) + T (v - u) := by rw [map_sub]; abel
  have h₂ : v = u + (v - u) := by abel
  simp only [trackingObjective, trackingGradient, inner_add_left, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left]
  rw [h₁, norm_add_sq_real, h₂, norm_add_sq_real]
  rw [show u + (v - u) - u = v - u by abel]
  ring

/-- On a convex admissible set, the quadratic tracking minimum is exactly the
Stampacchia variational inequality for its computed derivative. -/
@[main_result, folklore]
theorem isMinOn_trackingObjective_iff {K : Set U} (hK : Convex ℝ K)
    (hα : 0 ≤ α) {u : U} (hu : u ∈ K) :
    IsMinOn (trackingObjective T d α) K u ↔
      VI.IsVISolution (fun v ↦ innerSL ℝ (trackingGradient T d α v)) K u := by
  constructor
  · intro hm
    exact ⟨hu, fun v hv ↦ hm.fderiv_apply_sub_nonneg hK hu hv
      (hasFDerivAt_trackingObjective T d α u)⟩
  · intro hv v hvK
    have hfirst := hv.2 hvK
    change 0 ≤ inner ℝ (trackingGradient T d α u) (v - u) at hfirst
    change trackingObjective T d α u ≤ trackingObjective T d α v
    rw [trackingObjective_expansion T d α u v]
    have hobs : 0 ≤ (1 / 2 : ℝ) * ‖T (v - u)‖ ^ 2 := by positivity
    have hreg : 0 ≤ α / 2 * ‖v - u‖ ^ 2 := by positivity
    linarith

/-- The tracking gradient has strong-monotonicity modulus at least the control
regularization parameter; the observation map need not be injective. -/
theorem trackingGradient_strongly_monotone :
    IsStronglyMonotoneOn α (fun u ↦ innerSL ℝ (trackingGradient T d α u)) univ := by
  intro u _ v _
  have heq : trackingGradient T d α u - trackingGradient T d α v =
      T.adjoint (T (u - v)) + α • (u - v) := by
    simp only [trackingGradient, map_sub, smul_sub]
    abel
  rw [← map_sub, innerSL_apply_apply, heq, inner_add_left, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Positive regularization constructs a unique optimal control on every
nonempty closed convex admissible set. No optimal-control witness, compactness,
finite dimension, or coercivity of the observation map is assumed. -/
@[main_result, folklore]
theorem existsUnique_tracking_minimizer {K : Set U} (hconv : Convex ℝ K)
    (hclosed : IsClosed K) (hne : K.Nonempty) (hα : 0 < α) :
    ∃! u, u ∈ K ∧ IsMinOn (trackingObjective T d α) K u := by
  have hcont : Continuous (fun u ↦ innerSL ℝ (trackingGradient T d α u)) := by
    unfold trackingGradient
    fun_prop
  obtain ⟨u, hu, huniq⟩ := VI.existsUnique_isVISolution_of_isStronglyMonotoneOn
    hconv hclosed hne hα ((trackingGradient_strongly_monotone T d α).mono (subset_univ K))
    (hcont.continuousOn.isHemicontinuousOn hconv)
  refine ⟨u, ⟨hu.1, (isMinOn_trackingObjective_iff T d α hconv hα.le hu.1).mpr hu⟩,
    fun v hv ↦ huniq v ?_⟩
  exact (isMinOn_trackingObjective_iff T d α hconv hα.le hv.1).mp hv.2

/-- Two quadratic tracking problems on the same convex control set have optimal
controls separated by at most their gradient discrepancy divided by the positive
regularization parameter. This gives an operator-approximation error estimate
without an interior-control assumption. -/
@[main_result, folklore]
theorem tracking_minimizer_perturbation (Q : U →L[ℝ] H) (e : H)
    {K : Set U} (hK : Convex ℝ K) (hα : 0 < α) {u v : U}
    (hu : u ∈ K) (hv : v ∈ K)
    (humin : IsMinOn (trackingObjective T d α) K u)
    (hvmin : IsMinOn (trackingObjective Q e α) K v) :
    ‖u - v‖ ≤ α⁻¹ * ‖trackingGradient T d α v - trackingGradient Q e α v‖ := by
  let F := fun z ↦ innerSL ℝ (trackingGradient T d α z)
  let r := F v - innerSL ℝ (trackingGradient Q e α v)
  have h₁ : VI.IsVISolution (fun z ↦ F z - 0) K u := by
    simpa only [sub_zero] using (isMinOn_trackingObjective_iff T d α hK hα.le hu).mp humin
  have h₂ : VI.IsVISolution (fun z ↦ F z - r) K v := by
    refine ⟨hv, fun w hw ↦ ?_⟩
    have hh := ((isMinOn_trackingObjective_iff Q e α hK hα.le hv).mp hvmin).2 hw
    simpa only [r, sub_sub_cancel] using hh
  have hb := h₁.norm_sub_le_load_difference h₂ hα
    ((trackingGradient_strongly_monotone T d α).mono (subset_univ K))
  simpa only [zero_sub, norm_neg, r, F, ← map_sub, innerSL_apply_norm] using hb

end OptimizationDynamics.OptimalControl
