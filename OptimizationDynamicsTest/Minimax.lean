/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.ForMathlib.Analysis.Convex.KyFan
import OptimizationDynamics.ForMathlib.Analysis.Convex.Minimax
import OptimizationDynamics.VI.Existence
import OptimizationDynamics.VI.TopologicalExistence
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Pi

/-!
# KKM, minimax, and variational-inequality boundary examples

Infinite KKM families, noncompact maximizing domains, and a bifunction outside Sion's
quasiconvexity assumptions exercise the general existence theorems. A segment example
constructs a prescribed dual-coordinate VI solution in an arbitrary normed ambient space.
-/

open Set OptimizationDynamics

namespace OptimizationDynamicsTest.Minimax

-- The index set and its convex hull are unbounded. Compactness of one closed fiber suffices.
example : ∃ x : ℝ, x = 0 ∧ ∀ y : Ici (0 : ℝ), x ∈ Icc 0 (y : ℝ) := by
  have hKKM : KKM.IsKKMMap ((↑) : Ici (0 : ℝ) → ℝ) (fun y ↦ Icc 0 (y : ℝ)) := by
    intro J x hx
    have hx0 : 0 ≤ x :=
      convexHull_min (by rintro _ ⟨y, -, rfl⟩; exact y.property) (convex_Ici 0) hx
    by_contra hn
    have hsub : ((↑) : Ici (0 : ℝ) → ℝ) '' (J : Set (Ici (0 : ℝ))) ⊆ Iio x := by
      rintro _ ⟨y, hy, rfl⟩
      exact lt_of_not_ge fun hxy ↦ hn (mem_iUnion₂.mpr ⟨y, hy, hx0, hxy⟩)
    exact lt_irrefl x (convexHull_min hsub (convex_Iio x) hx)
  obtain ⟨x, hx⟩ := hKKM.iInter_nonempty_of_isCompact (fun _ ↦ isClosed_Icc)
    (i₀ := ⟨0, by norm_num⟩) isCompact_Icc
  have hzero := mem_iInter.mp hx ⟨0, by norm_num⟩
  exact ⟨x, le_antisymm hzero.2 hzero.1, fun y ↦ mem_iInter.mp hx y⟩

-- Relative closedness on a compact domain also handles an infinite family.
example : ∃ x : ℝ, x ∈ Icc 0 1 ∧ ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y := by
  have hKKM : KKM.IsKKMMap ((↑) : Icc (0 : ℝ) 1 → ℝ) (fun y ↦ Iic (y : ℝ)) := by
    intro J x hx
    by_contra hn
    have hsub : ((↑) : Icc (0 : ℝ) 1 → ℝ) '' (J : Set (Icc (0 : ℝ) 1)) ⊆ Iio x := by
      rintro _ ⟨y, hy, rfl⟩
      change (y : ℝ) < x
      exact lt_of_not_ge fun hxy ↦ hn (mem_iUnion₂.mpr ⟨y, hy, hxy⟩)
    exact lt_irrefl x (convexHull_min hsub (convex_Iio x) hx)
  obtain ⟨x, hx, h⟩ := hKKM.exists_mem_forall_mem (fun y ↦ y.property)
    ⟨0, by norm_num⟩ isCompact_Icc (convex_Icc 0 1)
    (fun _ ↦ isClosed_Iic.preimage continuous_subtype_val)
  exact ⟨x, hx, fun y hy ↦ h ⟨y, hy⟩⟩

-- This lower section is not quasiconvex, so Sion's minimax hypotheses do not hold.
example : ¬ QuasiconvexOn ℝ (Icc (-1 : ℝ) 1) (fun x ↦ x * 0 - x ^ 2) := by
  intro h
  have hq := (quasiconvexOn_iff_le_max.mp h).2
  have hmid := hq (x := -1) (by norm_num)
    (y := 1) (by norm_num) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at hmid

-- Ky Fan needs no quasiconvexity in the first argument and still constructs a bounded row.
example : ∃ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, x * y - x ^ 2 ≤ 0 := by
  refine Minimax.kyFan_inequality_of_concaveOn ⟨0, by norm_num⟩ isCompact_Icc
    (convex_Icc (-1) 1) (fun y _ ↦ ContinuousOn.lowerSemicontinuousOn (by fun_prop))
    (fun x _ ↦ ?_) (fun x _ ↦ by nlinarith)
  refine ⟨convex_Icc _ _, fun y _ z _ a b _ _ hab ↦ ?_⟩
  dsimp
  nlinarith [congrArg (fun t : ℝ ↦ t * x ^ 2) hab]

private theorem cross_convex (y : ℝ) :
    ConvexOn ℝ (Icc (-1 : ℝ) 1) (fun x ↦ x * y) := by
  refine ⟨convex_Icc _ _, fun x _ z _ a b _ _ _ ↦ ?_⟩
  exact le_of_eq (by dsimp; ring)

private theorem cross_concave (x : ℝ) : ConcaveOn ℝ (univ : Set ℝ) (fun y ↦ x * y) := by
  refine ⟨convex_univ, fun y _ z _ a b _ _ _ ↦ ?_⟩
  exact le_of_eq (by dsimp; ring)

example : (⨆ y : ℝ, (((1 : ℝ) * y : ℝ) : EReal)) = ⊤ := by
  refine iSup_eq_top.mpr fun b hb ↦ ?_
  obtain ⟨y, hy, -⟩ := EReal.exists_between_coe_real hb
  exact ⟨y, by simpa only [one_mul] using hy⟩

-- The maximizing domain is ℝ, and at x = 1 its row is unbounded above.
example : (⨅ x ∈ Icc (-1 : ℝ) 1, ⨆ y : ℝ, ((x * y : ℝ) : EReal)) =
    ⨆ y : ℝ, ⨅ x ∈ Icc (-1 : ℝ) 1, ((x * y : ℝ) : EReal) := by
  simpa only [iSup_univ] using Minimax.sion_minimax
    (f := fun x y : ℝ ↦ x * y) ⟨0, by norm_num⟩ isCompact_Icc (convex_Icc _ _) convex_univ
    (fun y _ ↦ ContinuousOn.lowerSemicontinuousOn (by fun_prop))
    (fun y _ ↦ (cross_convex y).quasiconvexOn)
    (fun x _ ↦ ContinuousOn.upperSemicontinuousOn (by fun_prop))
    (fun x _ ↦ (cross_concave x).quasiconcaveOn)

-- No finite-dimensionality or completeness of E is available. The theorem supplies a VI
-- point and the endpoint inequalities force its dual coordinate to equal one half.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (v : E) (hv : L v = 1) :
    ∃ x ∈ segment ℝ (0 : E) v, L x = 1 / 2 := by
  obtain ⟨x, hx, h⟩ := VI.exists_isVISolution_of_continuousOn (convex_segment (𝕜 := ℝ) 0 v)
    (by rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop))
    ⟨0, left_mem_segment ℝ 0 v⟩
    (F := fun x ↦ (L x - 1 / 2) • L)
    ((L.continuous.sub continuous_const).smul continuous_const).continuousOn
  have h0 := h (left_mem_segment ℝ (0 : E) v)
  have h1 := h (right_mem_segment ℝ (0 : E) v)
  simp only [smul_apply, smul_eq_mul, map_sub, map_zero, hv] at h0 h1
  refine ⟨x, hx, le_antisymm (le_of_not_gt fun hlt ↦ ?_) (le_of_not_gt fun hlt ↦ ?_)⟩
  · nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hlt) (by linarith : -L x < 0)]
  · nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (by linarith : 0 < 1 - L x)]

-- The countable product has its product topology, with no normed-space instance. Tychonoff
-- compactness of the cube and continuous displacement pairings still give an actual VI point.
example : ∃ x : ℕ → ℝ, (∀ n, x n ∈ Icc 0 1) ∧ x 0 = 1 / 2 := by
  let C : Set (ℕ → ℝ) := Set.pi univ (fun _ ↦ Icc (0 : ℝ) 1)
  let F : (ℕ → ℝ) → Module.Dual ℝ (ℕ → ℝ) :=
    fun x ↦ (x 0 - 1 / 2) • LinearMap.proj 0
  have hl : ∀ y ∈ C, LowerSemicontinuousOn (fun x ↦ F x (x - y)) C := by
    intro y _
    change LowerSemicontinuousOn (fun x : ℕ → ℝ ↦ (x 0 - 1 / 2) * (x 0 - y 0)) C
    exact ContinuousOn.lowerSemicontinuousOn (by fun_prop)
  obtain ⟨x, hx, h⟩ := VI.exists_linearPairing_vi
    (convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) 1)
    (isCompact_univ_pi fun _ : ℕ ↦ isCompact_Icc)
    ⟨0, by intro n _; constructor <;> norm_num⟩ hl
  have h0 := h 0 (by intro n _; constructor <;> norm_num)
  have h1 := h (fun _ ↦ 1) (by intro n _; constructor <;> norm_num)
  change 0 ≤ (x 0 - 1 / 2) * (0 - x 0) at h0
  change 0 ≤ (x 0 - 1 / 2) * (1 - x 0) at h1
  refine ⟨x, fun n ↦ hx n (mem_univ n), ?_⟩
  apply le_antisymm <;> apply le_of_not_gt <;> intro hlt
  · nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hlt) (by linarith : -x 0 < 0)]
  · nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (by linarith : 0 < 1 - x 0)]

end OptimizationDynamicsTest.Minimax
