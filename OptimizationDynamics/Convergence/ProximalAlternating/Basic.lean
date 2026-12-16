/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Splitting.ProximalAlternating
import OptimizationDynamics.Prox.Nonconvex
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Constructed proximal alternating updates and paths

Joint lower semicontinuity and a real lower bound construct both proximal block minima.
Actual updates give sufficient decrease in the existing product max norm. Iteration on
the finite effective domain constructs a whole path without supplied block minimizers.
-/

public section

open Set Filter Topology

namespace OptimizationDynamics

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- **Two-block proximal sufficient decrease.** The two actual slice minima give a
uniform decrease with coefficient `min α⁻¹ β⁻¹ / 2` in the ordinary product max norm.
No convexity, differentiability, or uniqueness is needed.
This differs from [attouch2010] by using existing effective-domain proximal fibers and
the ordinary normed product, retaining infinite objective values in the inequality. -/
@[main_result, cite attouch2010 (relation := adapted),
  convergence (problem := general) (algorithm := proximalAlternating) (mode := lastIterate)
    (rate := "Uniform sufficient decrease from two actual block minima")]
theorem proximalAlternating_energy_le
    {φ : E × F → EReal} {α β : ℝ} {p q : E × F}
    (hα : 0 < α) (hβ : 0 < β) (hbot : ∀ z, φ z ≠ ⊥)
    (hu : Splitting.IsProximalAlternatingUpdate φ α β p q) :
    φ q + ((min α⁻¹ β⁻¹ / 2 * ‖q - p‖ ^ 2 : ℝ) : EReal) ≤ φ p := by
  have h₁ := Prox.apply_add_quadratic_le_of_mem_proximalPoints
    (fun x ↦ hbot (x, p.2)) hu.1
  have h₂ := Prox.apply_add_quadratic_le_of_mem_proximalPoints
    (fun y ↦ hbot (q.1, y)) hu.2
  have hpair : φ q +
      ((α⁻¹ / 2 * ‖q.1 - p.1‖ ^ 2 + β⁻¹ / 2 * ‖q.2 - p.2‖ ^ 2 : ℝ) : EReal) ≤ φ p := by
    calc _ = (φ q + ((β⁻¹ / 2 * ‖q.2 - p.2‖ ^ 2 : ℝ) : EReal)) +
          ((α⁻¹ / 2 * ‖q.1 - p.1‖ ^ 2 : ℝ) : EReal) := by rw [EReal.coe_add]; ac_rfl
      _ ≤ φ (q.1, p.2) + ((α⁻¹ / 2 * ‖q.1 - p.1‖ ^ 2 : ℝ) : EReal) :=
        add_le_add h₂ le_rfl
      _ ≤ φ p := h₁
  have hcoef : min α⁻¹ β⁻¹ / 2 * ‖q - p‖ ^ 2 ≤
      α⁻¹ / 2 * ‖q.1 - p.1‖ ^ 2 + β⁻¹ / 2 * ‖q.2 - p.2‖ ^ 2 := by
    have hA := mul_le_mul_of_nonneg_right (min_le_left α⁻¹ β⁻¹) (sq_nonneg ‖q.1 - p.1‖)
    have hB := mul_le_mul_of_nonneg_right (min_le_right α⁻¹ β⁻¹) (sq_nonneg ‖q.2 - p.2‖)
    have hnA := mul_nonneg (inv_nonneg.mpr hα.le) (sq_nonneg ‖q.1 - p.1‖)
    have hnB := mul_nonneg (inv_nonneg.mpr hβ.le) (sq_nonneg ‖q.2 - p.2‖)
    rw [Prod.norm_def]
    change min α⁻¹ β⁻¹ / 2 * max ‖q.1 - p.1‖ ‖q.2 - p.2‖ ^ 2 ≤ _
    rcases le_total ‖q.1 - p.1‖ ‖q.2 - p.2‖ with hle | hle
    · rw [max_eq_right hle]
      nlinarith only [hB, hnA]
    · rw [max_eq_left hle]
      nlinarith only [hA, hnB]
  exact (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hcoef)).trans hpair

section Existence

variable [ProperSpace E] [ProperSpace F]

/-- **Constructed proximal alternating update.** A proper finite starting pair and a
jointly lower-semicontinuous objective bounded below by a real constant construct both
successive proximal block minimizers.
This differs from [attouch2010] by constructing the block points through the existing
proper-space proximal theorem, without supplied minimizer selections or convexity. -/
@[main_result, cite attouch2010 (relation := adapted),
  convergence (problem := general) (algorithm := proximalAlternating) (mode := lastIterate)
    (rate := "Constructed successive proximal block minima")]
theorem proximalAlternating_update_exists
    {φ : E × F → EReal} {α β : ℝ} (p : E × F)
    (hα : 0 < α) (hβ : 0 < β) (hbot : ∀ z, φ z ≠ ⊥) (hp : φ p ≠ ⊤)
    (hlsc : LowerSemicontinuous φ) (hbdd : ∃ m : ℝ, ∀ z, (m : EReal) ≤ φ z) :
    ∃ q, Splitting.IsProximalAlternatingUpdate φ α β p q := by
  obtain ⟨u, hu⟩ := Prox.nonempty_proximalPoints_toReal_of_lowerSemicontinuous
    hα (fun x ↦ hbot (x, p.2)) ⟨p.1, hp⟩
    (hlsc.comp (by fun_prop : Continuous (fun x : E ↦ (x, p.2))))
    (by obtain ⟨m, hm⟩ := hbdd; exact ⟨m, fun x ↦ hm (x, p.2)⟩) p.1
  obtain ⟨v, hv⟩ := Prox.nonempty_proximalPoints_toReal_of_lowerSemicontinuous
    hβ (fun y ↦ hbot (u, y)) ⟨p.2, hu.1⟩
    (hlsc.comp (by fun_prop : Continuous (fun y : F ↦ (u, y))))
    (by obtain ⟨m, hm⟩ := hbdd; exact ⟨m, fun y ↦ hm (u, y)⟩) p.2
  exact ⟨(u, v), hu, hv⟩

/-- **Constructed infinite proximal alternating path.** Successive actual block minima
produce a path from each finite initial pair, with every new value finite.
This differs from [attouch2010] by constructing the whole sequence on the finite
effective-domain subtype, without assuming a trajectory or any block minimizer choices. -/
@[main_result, cite attouch2010 (relation := adapted),
  convergence (problem := general) (algorithm := proximalAlternating) (mode := lastIterate)
    (rate := "Constructed infinite proximal alternating path")]
theorem proximalAlternating_trajectory_exists
    {φ : E × F → EReal} {α β : ℝ} (p₀ : E × F)
    (hα : 0 < α) (hβ : 0 < β) (hbot : ∀ z, φ z ≠ ⊥) (hp₀ : φ p₀ ≠ ⊤)
    (hlsc : LowerSemicontinuous φ) (hbdd : ∃ m : ℝ, ∀ z, (m : EReal) ≤ φ z) :
    ∃ x : ℕ → E × F, x 0 = p₀ ∧ ∀ n,
      Splitting.IsProximalAlternatingUpdate φ α β (x n) (x (n + 1)) ∧ φ (x n) ≠ ⊤ := by
  classical
  let D := {p : E × F // φ p ≠ ⊤}
  choose next hnext using fun p : D ↦ proximalAlternating_update_exists
    p.val hα hβ hbot p.property hlsc hbdd
  let T : D → D := fun p ↦ ⟨next p, (hnext p).2.1⟩
  let u : ℕ → D := fun n ↦ T^[n] ⟨p₀, hp₀⟩
  refine ⟨fun n ↦ (u n).val, rfl, fun n ↦ ?_⟩
  have hsucc : u (n + 1) = T (u n) := Function.iterate_succ_apply' T n ⟨p₀, hp₀⟩
  change Splitting.IsProximalAlternatingUpdate φ α β (u n).val (u (n + 1)).val ∧ _
  rw [hsucc]
  exact ⟨hnext (u n), (u n).property⟩

end Existence

end OptimizationDynamics
