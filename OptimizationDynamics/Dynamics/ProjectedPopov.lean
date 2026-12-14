/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Popov
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Prox.Projection
import OptimizationDynamics.Dynamics.ProjectedGradient

/-!
# Projected past extragradient

Each state stores the anchor and the previous query point. Both the new query
and the next anchor are projected from the same anchor, using the old and new
field evaluations respectively.
-/

@[expose] public section

open scoped InnerProductSpace

namespace OptimizationDynamics.VI

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The extrapolated query of the projected Popov step. -/
def projectedPopovQuery (η : ℝ) (P F : H → H) (p : H × H) : H :=
  P (p.1 - η • F p.2)

/-- The new anchor and query for projected past extragradient with equal steps.
The method is called OGDA in [wei2021], Equation (2). -/
def projectedPopovStep (η : ℝ) (P F : H → H) (p : H × H) : H × H :=
  let z := projectedPopovQuery η P F p
  (P (p.1 - η • F z), z)

/-- The anchor and query after `n` projected Popov steps from `p`. -/
abbrev projectedPopovIterate (η : ℝ) (P F : H → H) (p : H × H) (n : ℕ) : H × H :=
  (projectedPopovStep η P F)^[n] p

/-- A fixed state consists of a VI solution and its equal query. -/
theorem projectedPopovStep_eq_self_iff {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {s : Set K} {η : ℝ} {P F : K → K} (hP : IsMetricProjection s P) (hη : 0 < η) (p : K × K) :
    projectedPopovStep η P F p = p ↔
      p.1 = p.2 ∧ IsVISolution (fun x ↦ innerSL ℝ (F x)) s p.1 := by
  rcases p with ⟨x, y⟩
  simp only [projectedPopovStep, projectedPopovQuery, Prod.mk.injEq]
  constructor
  · rintro ⟨hx, hy⟩
    rw [hy] at hx
    have hxy : x = y := hx.symm.trans hy
    refine ⟨hxy, (Splitting.projectedGradientStep_eq_self_iff hP hη).mp ?_⟩
    change P (x - η • F x) = x
    rwa [← hxy] at hx
  · rintro ⟨hxy, hx⟩
    subst y
    have hfix : P (x - η • F x) = x :=
      (Splitting.projectedGradientStep_eq_self_iff hP hη).mpr hx
    simp only [hfix, and_self]

/-- The register form of Popov's method represents the identity-projection case. -/
theorem semiconj_projectedPopovStep_id_popovStep (η : ℝ) (F : H → H) :
    Function.Semiconj (fun p : H × H ↦ (p.1, F p.2))
      (projectedPopovStep η id F) (popovStep η η F) := by
  intro p
  rfl

/-- The identity-projection case recovers the unconstrained OGDA trajectory
with its matching anchor initialization. -/
theorem projectedPopovQuery_id_eq_optimistic_iterate (η : ℝ) (F : H → H) (w₀ : H) (n : ℕ) :
    projectedPopovQuery η id F ((projectedPopovStep η id F)^[n] (w₀ + η • F w₀, w₀)) =
      ((optimisticGradientStep η F)^[n] (w₀, w₀)).1 := by
  have h := (semiconj_projectedPopovStep_id_popovStep η F).iterate_right n (w₀ + η • F w₀, w₀)
  let p := (projectedPopovStep η id F)^[n] (w₀ + η • F w₀, w₀)
  have hp : (p.1, F p.2) = (popovStep η η F)^[n] (w₀ + η • F w₀, F w₀) := h
  simpa only [p, projectedPopovQuery, id_eq, ← hp] using
    (popov_query_eq_optimistic_iterate η F w₀ n)

end OptimizationDynamics.VI

namespace OptimizationDynamics.VI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The squared-distance potential for projected past extragradient. -/
noncomputable def projectedPopovEnergy (u : H) (p : H × H) : ℝ :=
  ‖p.1 - u‖ ^ 2 + ‖p.1 - p.2‖ ^ 2 / 8

variable {s : Set H} {η : ℝ} {P F : H → H} {L : NNReal}

/-- The Euclidean OGDA descent calculation from [wei2021], Lemma 1. This differs from
the source by using weight `1/8` in the energy and retaining the
comparator pairing. The geometry is that of a real Hilbert space. -/
@[main_result, cite wei2021 "Equation (2) and Lemma 1, Euclidean OGDA" (relation := adapted)]
theorem projectedPopovEnergy_descent (hP : IsMetricProjection s P)
    (hL : LipschitzOnWith L F s) (hη : 0 ≤ η) (hstep : η * L ≤ 1 / 8)
    {u : H} (hu : u ∈ s) (p : H × H) (hp₂ : p.2 ∈ s) :
    let z := projectedPopovQuery η P F p
    let p' := projectedPopovStep η P F p
    projectedPopovEnergy u p' +
        5 / 8 * (‖p.1 - z‖ ^ 2 + ‖p'.1 - z‖ ^ 2) + 2 * η * ⟪F z, z - u⟫_ℝ ≤
      projectedPopovEnergy u p := by
  dsimp only
  let z := projectedPopovQuery η P F p
  let y := (projectedPopovStep η P F p).1
  have hz : z ∈ s := hP.mem _
  have hy : y ∈ s := hP.mem _
  have h₁ := hP.prox_inequality p.1 (η • F z) hu
  change ⟪η • F z, y - u⟫_ℝ ≤
    (‖u - p.1‖ ^ 2 - ‖u - y‖ ^ 2 - ‖y - p.1‖ ^ 2) / 2 at h₁
  rw [real_inner_smul_left, norm_sub_rev u p.1, norm_sub_rev u y,
    show y - p.1 = (y - z) - (p.1 - z) by abel,
    norm_sub_sq_real (y - z) (p.1 - z),
    show y - u = (y - z) + (z - u) by abel, inner_add_right] at h₁
  rw [show y - z + (z - u) = y - u by abel] at h₁
  have h₂ : ⟪p.1 - η • F p.2 - z, y - z⟫_ℝ ≤ 0 := hP.inner_sub_apply_le_zero _ hy
  rw [show p.1 - η • F p.2 - z = (p.1 - z) - η • F p.2 by abel,
    inner_sub_left, real_inner_smul_left] at h₂
  have hpair := real_inner_le_norm (F p.2 - F z) (y - z)
  rw [inner_sub_left] at hpair
  have hLip : ‖F p.2 - F z‖ ≤ L * ‖p.2 - z‖ := by
    simpa only [dist_eq_norm] using hL.dist_le_mul p.2 hp₂ z hz
  have hdist : ‖p.2 - z‖ ≤ ‖p.1 - z‖ + ‖p.1 - p.2‖ := by
    rw [show p.2 - z = (p.1 - z) - (p.1 - p.2) by abel]
    exact norm_sub_le _ _
  have hcoef := mul_le_mul_of_nonneg_right hstep
    (show 0 ≤ (‖p.1 - z‖ + ‖p.1 - p.2‖) * ‖y - z‖ by positivity)
  have hlip' := mul_le_mul_of_nonneg_left hdist (show 0 ≤ (L : ℝ) by positivity)
  have herr := mul_le_mul_of_nonneg_left
    (hpair.trans (mul_le_mul_of_nonneg_right (hLip.trans hlip') (norm_nonneg _)))
      (show 0 ≤ 2 * η by positivity)
  change (‖y - u‖ ^ 2 + ‖y - z‖ ^ 2 / 8) +
    5 / 8 * (‖p.1 - z‖ ^ 2 + ‖y - z‖ ^ 2) + 2 * η * ⟪F z, z - u⟫_ℝ ≤
      ‖p.1 - u‖ ^ 2 + ‖p.1 - p.2‖ ^ 2 / 8
  rw [real_inner_comm (p.1 - z) (y - z)] at h₁
  nlinarith only [h₁, h₂, herr, hcoef, sq_nonneg (‖p.1 - z‖ - ‖y - z‖),
    sq_nonneg (‖p.1 - p.2‖ - ‖y - z‖), sq_nonneg ‖p.1 - z‖]

end OptimizationDynamics.VI

namespace OptimizationDynamics

export VI (projectedPopovQuery projectedPopovStep semiconj_projectedPopovStep_id_popovStep
  projectedPopovQuery_id_eq_optimistic_iterate projectedPopovEnergy
  projectedPopovEnergy_descent)

alias VI.projectedPastExtragradientQuery := VI.projectedPopovQuery

alias VI.projectedPastExtragradientStep := VI.projectedPopovStep

alias VI.projectedPastExtragradientIterate := VI.projectedPopovIterate

alias VI.projectedPastExtragradientStep_eq_self_iff := VI.projectedPopovStep_eq_self_iff

alias VI.projectedPastExtragradientEnergy := VI.projectedPopovEnergy

alias VI.projectedPastExtragradientEnergy_descent := VI.projectedPopovEnergy_descent

end OptimizationDynamics
