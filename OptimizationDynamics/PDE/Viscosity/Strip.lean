/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Viscosity.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Positivity.Finset

/-!
# One-sided first-order viscosity tests on an interval

At a relative contact point, testing along the time interval to the left
and the spatial interval to the right gives one-sided inequalities on partial
derivatives. These tests are suited to Hamiltonians nonincreasing in slope.
-/

@[expose] public section

namespace OptimizationDynamics.PDE.Viscosity

open Set Filter Topology

/-- Compact time–space strip for a terminal spatial boundary and an initial time. -/
def strip (T a b : ℝ) : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc a b

/-- The strip is compact, including when one of the intervals is empty. -/
theorem isCompact_strip (T a b : ℝ) : IsCompact (strip T a b) :=
  isCompact_Icc.prod isCompact_Icc

/-- First-order subsolution with left-in-time and right-in-space tests on a strip. -/
abbrev IsStripSubsolution (H : ℝ → ℝ → ℝ → ℝ) (T a b : ℝ) (u : ℝ → ℝ → ℝ) :=
  IsSubsolutionOn H (strip T a b) (Ioc 0 T) (Ico a b) u

/-- First-order supersolution with left-in-time and right-in-space tests on a strip. -/
abbrev IsStripSupersolution (H : ℝ → ℝ → ℝ → ℝ) (T a b : ℝ) (u : ℝ → ℝ → ℝ) :=
  IsSupersolutionOn H (strip T a b) (Ioc 0 T) (Ico a b) u

/-- Viscosity solution on a strip for these one-sided tests. -/
abbrev IsStripSolution (H : ℝ → ℝ → ℝ → ℝ) (T a b : ℝ) (u : ℝ → ℝ → ℝ) :=
  IsSolutionOn H (strip T a b) (Ioc 0 T) (Ico a b) u

/-- If a differentiable function attains its maximum over `[a, b]` at the left
endpoint `a`, then its (two-sided) derivative at `a` is nonpositive.

This endpoint sign lemma is absent from mathlib in this pin; it follows from
the positive-tangent-cone Fermat lemma
`IsLocalMaxOn.hasFDerivWithinAt_nonpos` with cone direction `b - a`. -/
theorem deriv_nonpos_of_isMaxOn_Icc_left {f : ℝ → ℝ} {f' a b : ℝ} (hab : a < b)
    (hmax : IsMaxOn f (Icc a b) a) (hf : HasDerivAt f f' a) : f' ≤ 0 := by
  have hcone : b - a ∈ posTangentConeAt (Icc a b) a :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc a b).segment_subset (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le))
  have h := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos
    hf.hasFDerivAt.hasFDerivWithinAt hcone
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h
  nlinarith

/-- If a differentiable function attains its maximum over `[a, b]` at the right
endpoint `b`, then its (two-sided) derivative at `b` is nonnegative.

Mirror of `deriv_nonpos_of_isMaxOn_Icc_left` with cone direction `a - b`. -/
theorem deriv_nonneg_of_isMaxOn_Icc_right {f : ℝ → ℝ} {f' a b : ℝ} (hab : a < b)
    (hmax : IsMaxOn f (Icc a b) b) (hf : HasDerivAt f f' b) : 0 ≤ f' := by
  have hcone : a - b ∈ posTangentConeAt (Icc a b) b :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc a b).segment_subset (right_mem_Icc.2 hab.le) (left_mem_Icc.2 hab.le))
  have h := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos
    hf.hasFDerivAt.hasFDerivWithinAt hcone
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h
  nlinarith

variable {T a b t c d : ℝ} {u φ : ℝ → ℝ → ℝ}

/-- **Time test from above**: at a box maximum of `u − φ`, `φ_t ≤ u_t`. -/
theorem time_le_of_isMaxOn_strip {ut : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (hc : c ∈ Icc a b)
    (hu : HasDerivAt (fun s ↦ u s c) ut t) (hφ : HasDerivAt (fun s ↦ φ s c) d t)
    (hmax : IsMaxOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - φ q.1 q.2) (strip T a b) (t, c)) :
    d ≤ ut := by
  have hmaxt : IsMaxOn (fun s ↦ u s c - φ s c) (Icc 0 t) t := fun s hs ↦
    hmax (show ((s, c) : ℝ × ℝ) ∈ strip T a b from ⟨⟨hs.1, le_trans hs.2 ht.2⟩, hc⟩)
  have h := deriv_nonneg_of_isMaxOn_Icc_right ht.1 hmaxt (hu.sub hφ)
  linarith

/-- **Time test from below**: at a box minimum of `u − φ`, `u_t ≤ φ_t`. -/
theorem le_time_of_isMinOn_strip {ut : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (hc : c ∈ Icc a b)
    (hu : HasDerivAt (fun s ↦ u s c) ut t) (hφ : HasDerivAt (fun s ↦ φ s c) d t)
    (hmin : IsMinOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - φ q.1 q.2) (strip T a b) (t, c)) :
    ut ≤ d := by
  have hmaxt : IsMaxOn (fun s ↦ φ s c - u s c) (Icc 0 t) t := fun s hs ↦ by
    have h : u t c - φ t c ≤ u s c - φ s c :=
      hmin (show ((s, c) : ℝ × ℝ) ∈ strip T a b from ⟨⟨hs.1, le_trans hs.2 ht.2⟩, hc⟩)
    change φ s c - u s c ≤ φ t c - u t c
    linarith
  have h := deriv_nonneg_of_isMaxOn_Icc_right ht.1 hmaxt (hφ.sub hu)
  linarith

/-- **Space test from above**: at a box maximum of `u − φ` with `c < b`, `u_c ≤ φ_c`
(right chords). -/
theorem space_le_of_isMaxOn_strip {uc : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hc : c ∈ Ico a b)
    (hu : HasDerivAt (fun y ↦ u t y) uc c) (hφ : HasDerivAt (fun y ↦ φ t y) d c)
    (hmax : IsMaxOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - φ q.1 q.2) (strip T a b) (t, c)) :
    uc ≤ d := by
  have hmaxc : IsMaxOn (fun y ↦ u t y - φ t y) (Icc c b) c := fun y hy ↦
    hmax (show ((t, y) : ℝ × ℝ) ∈ strip T a b from ⟨ht, ⟨le_trans hc.1 hy.1, hy.2⟩⟩)
  have h := deriv_nonpos_of_isMaxOn_Icc_left hc.2 hmaxc (hu.sub hφ)
  linarith

/-- **Space test from below**: at a box minimum of `u − φ` with `c < b`, `φ_c ≤ u_c`
(right chords). -/
theorem le_space_of_isMinOn_strip {uc : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hc : c ∈ Ico a b)
    (hu : HasDerivAt (fun y ↦ u t y) uc c) (hφ : HasDerivAt (fun y ↦ φ t y) d c)
    (hmin : IsMinOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - φ q.1 q.2) (strip T a b) (t, c)) :
    d ≤ uc := by
  have hmaxc : IsMaxOn (fun y ↦ φ t y - u t y) (Icc c b) c := fun y hy ↦ by
    have h : u t c - φ t c ≤ u t y - φ t y :=
      hmin (show ((t, y) : ℝ × ℝ) ∈ strip T a b from ⟨ht, ⟨le_trans hc.1 hy.1, hy.2⟩⟩)
    change φ t y - u t y ≤ φ t c - u t c
    linarith
  have h := deriv_nonpos_of_isMaxOn_Icc_left hc.2 hmaxc (hφ.sub hu)
  linarith

end OptimizationDynamics.PDE.Viscosity
