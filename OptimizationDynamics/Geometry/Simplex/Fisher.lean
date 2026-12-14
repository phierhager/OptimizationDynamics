/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.Simplex.Entropy
import OptimizationDynamics.Meta.Provenance

/-!
# Fisher geometry and replicator dynamics on the simplex

On positive categorical distributions the Fisher information metric restricts
the ambient diagonal pairing `∑ uᵢ vᵢ / pᵢ` to the zero-mass tangent space.
The constrained natural gradient of a score covector is the replicator field.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics

variable {I : Type*} [Fintype I]

/-- The tangent space to the simplex, as a submodule of the coordinates. -/
def simplexTangent (I : Type*) [Fintype I] : Submodule ℝ (I → ℝ) where
  carrier := {u | ∑ i, u i = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    change ∑ i, (u i + v i) = 0
    change ∑ i, u i = 0 at hu
    change ∑ i, v i = 0 at hv
    rw [sum_add_distrib, hu, hv, add_zero]
  smul_mem' c u hu := by
    change ∑ i, c * u i = 0
    change ∑ i, u i = 0 at hu
    rw [← mul_sum, hu, mul_zero]

/-- The Fisher (Shahshahani) pairing of two tangent vectors at a positive simplex point. -/
noncomputable def simplexFisher (p u v : I → ℝ) : ℝ :=
  ∑ i, u i * v i / p i

/-- The replicator field for scores `g`, i.e. `pᵢ (gᵢ - ∑ⱼ pⱼ gⱼ)`. -/
def replicator (p g : I → ℝ) : I → ℝ :=
  fun i ↦ p i * (g i - ∑ j, p j * g j)

/-- Replicator velocities have zero total mass on the simplex. -/
theorem replicator_mem_simplexTangent {p : I → ℝ} (hp : p ∈ simplex I) (g : I → ℝ) :
    replicator p g ∈ simplexTangent I := by
  change (∑ i, p i * (g i - ∑ j, p j * g j)) = 0
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp.2, one_mul, sub_self]

/-- **Natural gradient identity.** This differs from [amari1998] by spelling out the Fisher
    gradient equation on the tangent space of the finite categorical model. -/
@[main_result, cite amari1998 "Section 2, natural gradient" (relation := adapted)]
theorem simplexFisher_replicator {p : I → ℝ} (hp : p ∈ positiveSimplex I) (g : I → ℝ)
    {u : I → ℝ} (hu : u ∈ simplexTangent I) :
    simplexFisher p (replicator p g) u = ∑ i, g i * u i := by
  change ∑ i, u i = 0 at hu
  have heq (i : I) : replicator p g i * u i / p i = (g i - ∑ j, p j * g j) * u i := by
    dsimp [replicator]
    field_simp [(hp.1 i).ne']
  simp only [simplexFisher, heq, sub_mul, sum_sub_distrib, ← mul_sum, hu, mul_zero, sub_zero]

/-- The replicator field is the unique Fisher gradient representing the scores on the tangent. -/
theorem eq_replicator_of_simplexFisher {p : I → ℝ} (hp : p ∈ positiveSimplex I) (g : I → ℝ)
    {v : I → ℝ} (hv : v ∈ simplexTangent I)
    (h : ∀ u ∈ simplexTangent I, simplexFisher p v u = ∑ i, g i * u i) :
    v = replicator p g := by
  let w := v - replicator p g
  have hw : w ∈ simplexTangent I :=
    (simplexTangent I).sub_mem hv
      (replicator_mem_simplexTangent (positiveSimplex_subset_simplex hp) g)
  have heq := (h w hw).trans (simplexFisher_replicator hp g hw).symm
  have hzero : (∑ i, w i ^ 2 / p i) = 0 := by
    have hdiff := sub_eq_zero.mpr heq
    simpa only [simplexFisher, ← sum_sub_distrib, ← sub_div, ← sub_mul, w, Pi.sub_apply, pow_two]
      using hdiff
  funext i
  have hi := (sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ univ) ↦ div_nonneg (sq_nonneg (w j)) (hp.1 j).le)).1 hzero i (mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hi).resolve_right (hp.1 i).ne'))

/-- The change of a potential along its replicator field is its score variance. -/
theorem sum_mul_replicator_eq_variance {p : I → ℝ} (hp : p ∈ simplex I) (g : I → ℝ) :
    (∑ i, g i * replicator p g i) = ∑ i, p i * (g i - ∑ j, p j * g j) ^ 2 := by
  let c := ∑ j, p j * g j
  change (∑ i, g i * (p i * (g i - c))) = ∑ i, p i * (g i - c) ^ 2
  have hz : (∑ i, p i * (g i - c)) = 0 := replicator_mem_simplexTangent hp g
  have heq (i : I) : g i * (p i * (g i - c)) =
      p i * (g i - c) ^ 2 + c * (p i * (g i - c)) := by ring
  simp only [heq, sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero]

variable [Nonempty I]

/-- The derivative of softmax within a time set is the replicator field of the score derivative. -/
theorem hasDerivWithinAt_softmax_of_scores {y : ℝ → I → ℝ} {S : Set ℝ} {t : ℝ} {g : I → ℝ}
    (hy : HasDerivWithinAt y g S t) (i : I) :
    HasDerivWithinAt (fun s ↦ softmax (y s) i) (replicator (softmax (y t)) g i) S t := by
  have h := (hasFDerivAt_apply (𝕜 := ℝ) i (y t)).sub (hasFDerivAt_logSumExp (y t))
  have hd := (h.comp_hasDerivWithinAt t hy).exp
  simpa [softmax_eq_exp_sub, replicator, mul_comm, _root_.sum_apply] using hd

/-- **Entropic mirror flow is replicator dynamics.** When the derivative of the score path is
    `g`, its softmax has the replicator velocity. This is the entropy case of the regularized
    reinforcement dynamics in [mertikopoulos2016]. -/
@[main_result, cite mertikopoulos2016 "Entropic regularizer" (relation := specializes)]
theorem softmax_hasReplicatorVelocity {y : ℝ → I → ℝ} {t : ℝ} {g : I → ℝ}
    (hy : HasDerivAt y g t) (i : I) :
    HasDerivAt (fun s ↦ softmax (y s) i) (replicator (softmax (y t)) g i) t := by
  have h := (hasFDerivAt_apply (𝕜 := ℝ) i (y t)).sub (hasFDerivAt_logSumExp (y t))
  have hd := (h.comp_hasDerivAt t hy).exp
  simpa [softmax_eq_exp_sub, replicator, mul_comm, _root_.sum_apply] using hd

alias entropicMirrorFlow_eq_replicator := softmax_hasReplicatorVelocity

alias replicator_isFisherNaturalGradient := simplexFisher_replicator

alias simplexFisherRao := simplexFisher

alias fisherRaoNaturalGradient_eq_replicator := eq_replicator_of_simplexFisher

alias softmax_hasDerivWithinAt_replicator := hasDerivWithinAt_softmax_of_scores

@[deprecated (since := "2026-12-13")]
alias hasDerivAt_softmax_of_scores := OptimizationDynamics.softmax_hasReplicatorVelocity

end OptimizationDynamics
