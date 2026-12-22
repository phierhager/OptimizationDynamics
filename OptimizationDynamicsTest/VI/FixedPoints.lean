/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Topology.FixedPoint.CompactImage
import OptimizationDynamics.Foundations.Topology.FixedPoint.FiniteDimensional
import OptimizationDynamics.Game.NashExistence

/-!
# Fixed-point boundary examples

A genuinely set-valued interval correspondence, an unbounded domain with relatively compact
image, and matching pennies (with no pure equilibrium) exercise the existence interfaces.
The witnesses are obtained from the existence theorems rather than supplied to them.
-/

open Set OptimizationDynamics

namespace OptimizationDynamicsTest.FixedPoints

example : ∃ x : ℝ, x ∈ Icc 0 1 ∧ 1 ≤ 2 * x := by
  have hgraph : IsClosed {p : Icc (0 : ℝ) 1 × ℝ | p.2 ∈ Icc (1 - (p.1 : ℝ)) 1} :=
    (isClosed_le (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
      continuous_snd).inter (isClosed_le continuous_snd continuous_const)
  obtain ⟨x, hx, hFx⟩ := kakutani_fixedPoint (s := Icc (0 : ℝ) 1)
    (F := fun x ↦ Icc (1 - x) 1) (convex_Icc _ _) isCompact_Icc
    ⟨0, by norm_num⟩ hgraph (fun x hx y hy ↦ ⟨by linarith [hx.2, hy.1], hy.2⟩)
    (fun _ _ ↦ convex_Icc _ _) (fun x hx ↦ ⟨1, by constructor <;> linarith [hx.1]⟩)
  exact ⟨x, hx, by linarith [hFx.1]⟩

private noncomputable def clippedReflection (x : ℝ) : ℝ := max 0 (min 1 (1 - x))

private theorem clippedReflection_mem (x : ℝ) : clippedReflection x ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

-- The domain is all of ℝ and the map has Lipschitz constant 1, so compact-domain Brouwer and
-- strict-contraction Banach do not directly apply to this presented domain and map.
example : ∃ x : ℝ, clippedReflection x = x ∧ x = 1 / 2 := by
  have himg : closure (clippedReflection '' univ) ⊆ Icc (0 : ℝ) 1 :=
    closure_minimal (by rintro _ ⟨x, _, rfl⟩; exact clippedReflection_mem x) isClosed_Icc
  obtain ⟨x, _, hx⟩ := schauder_fixedPoint_of_isCompact_closure_image convex_univ
    isClosed_univ univ_nonempty (mapsTo_univ _ _) (by unfold clippedReflection; fun_prop)
    (isCompact_Icc.of_isClosed_subset isClosed_closure himg)
  have hmem : x ∈ Icc (0 : ℝ) 1 := hx ▸ clippedReflection_mem x
  have hform : clippedReflection x = 1 - x := by
    unfold clippedReflection
    rw [min_eq_right (by linarith [hmem.1]), max_eq_right (by linarith [hmem.2])]
  exact ⟨x, hx, by rw [hform] at hx; linarith⟩

private def penniesLoss (i : Bool) (a : Bool → Bool) : ℝ :=
  if i then (if a false = a true then -1 else 1)
  else (if a false = a true then 1 else -1)

private theorem pennies_no_pure (a : Bool → Bool) :
    ¬ (Game.mixedExtension penniesLoss).IsNashEquilibrium (Game.pureStrategy a) := by
  intro h
  have hp := Game.isNashEquilibrium_normalForm_iff.mp
    (Game.isNashEquilibrium_mixedExtension_pureStrategy_iff.mp h)
  have h0 := hp false (!(a false))
  have h1 := hp true (!(a true))
  cases ha : a false <;> cases hb : a true <;>
    solve
    | norm_num [penniesLoss, Game.deviate, ha, hb] at h0
    | norm_num [penniesLoss, Game.deviate, ha, hb] at h1

example : ∃ x, (Game.mixedExtension penniesLoss).IsNashEquilibrium x ∧
    ∀ a : Bool → Bool, x ≠ Game.pureStrategy a := by
  obtain ⟨x, hx⟩ := Game.exists_isNashEquilibrium_mixedExtension penniesLoss
  exact ⟨x, hx, fun a heq ↦ pennies_no_pure a (heq ▸ hx)⟩

end OptimizationDynamicsTest.FixedPoints
