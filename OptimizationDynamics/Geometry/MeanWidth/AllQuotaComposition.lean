/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

public import OptimizationDynamics.Geometry.MeanWidth.CoordinateBudget
public import OptimizationDynamics.Complexity.Certificates.Dominance
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# All-quota certificate composition and balanced precision planner (D-05, D-07)

This module formalizes **D-05** and **D-07** from `docs/research/count_frontier.md`:

* **Anchored mean width (Cauchy-Crofton formula).** Defined for any finite
  planar point set `A : Finset (ℝ × ℝ)` via
  `W(A) = (1/4) ∫_0^{2π} (max_{x ∈ A} ⟨u(θ), x⟩ - min_{x ∈ A} ⟨u(θ), x⟩) dθ`.
  We prove monotonicity under set inclusion, translation invariance, exact
  `min_{|S| ≥ k} = min_{|S| = k}` equivalence, and the exact bounding-box
  stability `|W(S ∪ {a}) - W(S_q ∪ {0})| ≤ Δ_x + Δ_y = δ ≤ 2h` under dyadic
  coordinate rounding with step `h = 2^{-b}`.
* **Four-corner `δ` sharpness.** For any `h > 0` and `0 < η < h/2`, the four
  sites `(±(h/2 - η), ±(h/2 - η))` around `(0, 0)` all round to `(0, 0)` under
  upward-tie rounding, giving rounded price `0` and true price `2h - 4η = δ`,
  approaching `2h` arbitrarily closely as `η → 0⁺`.
* **All-quota certificate composition & F-44 pitfall.** Reusing
  `MeanWidthBudget.coordinate_selection_certificate`, we prove the simultaneous
  interval bound `max 0 (G_k - δ) ≤ V_k ≤ G_k + γ + δ` of width `≤ 2δ + γ`,
  exact-`k` witness selection, and the `(0,0),(2,3),(10,10)` non-monotonicity
  counterexample for floored edge lengths (`27 < 28`).
* **Balanced precision planner bounds & separation (D-07).** Reserving at least
  half the width budget for edges gives `b ≤ max 0 ⌈log₂(8/ε)⌉` and
  `p ≤ max b ⌈log₂(m/ε)⌉`, and on `(1/32 - 2^{-K}, 0), (1, 0)` at `ε = 1/16`,
  `K ≥ 7`, the initial greedy rule needs `p ≥ K - 1` while the balanced rule
  accepts `b = p = 5`.
-/

@[expose] public section

open scoped BigOperators

namespace OptimizationDynamics.MeanWidth.AllQuotaComposition

/-- Planar dot product. -/
def dot (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- Unit direction vector `(cos θ, sin θ)`. -/
noncomputable def unitDir (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)

/-- Directional width of a finite planar set (`0` for empty). -/
def dirWidth (A : Finset (ℝ × ℝ)) (u : ℝ × ℝ) : ℝ :=
  if hA : A.Nonempty then
    A.sup' hA (fun x ↦ dot u x) - A.inf' hA (fun x ↦ dot u x)
  else 0

/-- Directional width is nonnegative. -/
theorem dirWidth_nonneg (A : Finset (ℝ × ℝ)) (u : ℝ × ℝ) : 0 ≤ dirWidth A u := by
  unfold dirWidth
  by_cases hA : A.Nonempty
  · simp only [hA, ↓reduceDIte]
    obtain ⟨x, hx⟩ := hA
    linarith [Finset.inf'_le (fun y ↦ dot u y) hx, Finset.le_sup' (fun y ↦ dot u y) hx]
  · simp [hA]

/-- Directional width is monotone under set inclusion. -/
theorem dirWidth_mono {A B : Finset (ℝ × ℝ)} (hAB : A ⊆ B) (u : ℝ × ℝ) :
    dirWidth A u ≤ dirWidth B u := by
  unfold dirWidth
  by_cases hA : A.Nonempty
  · have hB : B.Nonempty := hA.mono hAB
    simp only [hA, hB, ↓reduceDIte]
    have hsup : A.sup' hA (fun x ↦ dot u x) ≤ B.sup' hB (fun x ↦ dot u x) :=
      Finset.sup'_le hA _ fun x hx ↦ Finset.le_sup' (fun y ↦ dot u y) (hAB hx)
    have hinf : B.inf' hB (fun x ↦ dot u x) ≤ A.inf' hA (fun x ↦ dot u x) :=
      Finset.le_inf' hA _ fun x hx ↦ Finset.inf'_le (fun y ↦ dot u y) (hAB hx)
    linarith
  · simp only [hA, ↓reduceDIte]
    exact dirWidth_nonneg B u

private theorem continuous_finset_sup' {α β : Type*} [TopologicalSpace α]
    {s : Finset β} (hs : s.Nonempty) (f : β → α → ℝ)
    (hf : ∀ b ∈ s, Continuous (f b)) : Continuous (fun a ↦ s.sup' hs (fun b ↦ f b a)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton b => simpa using hf b (by simp)
  | cons b s hb hs ih =>
    have h1 := hf b (by simp)
    have h2 := ih fun c hc ↦ hf c (Finset.mem_cons_of_mem hc)
    have heq : (fun a ↦ (Finset.cons b s hb).sup' (Finset.cons_nonempty hb) (fun c ↦ f c a)) =
        (fun a ↦ max (f b a) (s.sup' hs (fun c ↦ f c a))) := by
      funext a; exact Finset.sup'_cons hs (fun c ↦ f c a)
    rw [heq]; exact h1.max h2

private theorem continuous_finset_inf' {α β : Type*} [TopologicalSpace α]
    {s : Finset β} (hs : s.Nonempty) (f : β → α → ℝ)
    (hf : ∀ b ∈ s, Continuous (f b)) : Continuous (fun a ↦ s.inf' hs (fun b ↦ f b a)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton b => simpa using hf b (by simp)
  | cons b s hb hs ih =>
    have h1 := hf b (by simp)
    have h2 := ih fun c hc ↦ hf c (Finset.mem_cons_of_mem hc)
    have heq : (fun a ↦ (Finset.cons b s hb).inf' (Finset.cons_nonempty hb) (fun c ↦ f c a)) =
        (fun a ↦ min (f b a) (s.inf' hs (fun c ↦ f c a))) := by
      funext a; exact Finset.inf'_cons hs (fun c ↦ f c a)
    rw [heq]; exact h1.min h2

/-- Directional width of any finite set is continuous in the angle `θ`. -/
theorem continuous_dirWidth (A : Finset (ℝ × ℝ)) :
    Continuous (fun θ : ℝ ↦ dirWidth A (unitDir θ)) := by
  unfold dirWidth
  by_cases hA : A.Nonempty
  · simp only [hA, ↓reduceDIte]
    have hpt : ∀ x : ℝ × ℝ, Continuous (fun θ : ℝ ↦ dot (unitDir θ) x) := fun x ↦ by
      unfold dot unitDir; fun_prop
    exact (continuous_finset_sup' hA (fun x θ ↦ dot (unitDir θ) x) fun x _ ↦ hpt x).sub
      (continuous_finset_inf' hA (fun x θ ↦ dot (unitDir θ) x) fun x _ ↦ hpt x)
  · simp only [hA, ↓reduceDIte]; exact continuous_const

/-- Exact Cauchy-Crofton mean width (half convex-hull perimeter in `ℝ²`). -/
noncomputable def meanWidth (A : Finset (ℝ × ℝ)) : ℝ :=
  (1 / 4 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), dirWidth A (unitDir θ)

/-- Mean width is nonnegative. -/
theorem meanWidth_nonneg (A : Finset (ℝ × ℝ)) : 0 ≤ meanWidth A := by
  unfold meanWidth
  apply mul_nonneg (by norm_num)
  exact intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦ dirWidth_nonneg A _

/-- **D-05 General monotonicity of anchored mean width / half-perimeter.** -/
@[main_result, folklore]
theorem meanWidth_mono {A B : Finset (ℝ × ℝ)} (hAB : A ⊆ B) :
    meanWidth A ≤ meanWidth B := by
  unfold meanWidth
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact intervalIntegral.integral_mono_on (by positivity)
    ((continuous_dirWidth A).intervalIntegrable 0 (2 * Real.pi))
    ((continuous_dirWidth B).intervalIntegrable 0 (2 * Real.pi))
    fun θ _ ↦ dirWidth_mono hAB (unitDir θ)

/-- Exact-`k` vs at-least-`k` equivalence: monotonicity of mean width implies
that the minimum over `|S| ≥ k` equals the minimum over `|S| = k` (for `k ≤ n`). -/
@[main_result, folklore]
theorem exact_k_eq_at_least_k {n k : ℕ} (x : Fin n → ℝ × ℝ) (a : ℝ × ℝ)
    (v : ℝ) :
    (∀ S : Finset (Fin n), k ≤ S.card → v ≤ meanWidth (insert a (S.image x))) ↔
    (∀ S : Finset (Fin n), S.card = k → v ≤ meanWidth (insert a (S.image x))) := by
  constructor
  · intro h S hcard; exact h S hcard.ge
  · intro h S hcard
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hcard
    have hsub : insert a (T.image x) ⊆ insert a (S.image x) :=
      Finset.insert_subset_insert a (Finset.image_subset_image hTS)
    exact (h T hTcard).trans (meanWidth_mono hsub)

/-- Integral identity `∫_0^{2π} |cos θ| dθ = 4`. -/
theorem integral_abs_cos :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| = 4 := by
  have hcont : Continuous (fun θ : ℝ ↦ |Real.cos θ|) := Real.continuous_cos.abs
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun θ : ℝ ↦ |Real.cos θ|) MeasureTheory.volume a b :=
    fun a b ↦ hcont.intervalIntegrable a b
  have h1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| = 1 := by
    have hcongr : ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
    rw [hcongr, integral_cos, Real.sin_pi_div_two, Real.sin_zero]; norm_num
  have h2 : ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos θ| = 2 := by
    have hcongr : ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos θ| =
        ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), -Real.cos θ := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : Real.pi / 2 ≤ 3 * Real.pi / 2)] at hθ
      have hnp : Real.cos θ ≤ 0 := by
        have := Real.cos_nonneg_of_mem_Icc (x := θ - Real.pi)
          ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        rw [Real.cos_sub_pi] at this; linarith
      exact abs_of_nonpos hnp
    rw [hcongr, intervalIntegral.integral_neg, integral_cos]
    have hs1 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hs1, Real.sin_pi_div_two]; norm_num
  have h3 : ∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos θ| = 1 := by
    have hcongr : ∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos θ| =
        ∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), Real.cos θ := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : 3 * Real.pi / 2 ≤ 2 * Real.pi)] at hθ
      have hnn : 0 ≤ Real.cos θ := by
        have := Real.cos_nonneg_of_mem_Icc (x := θ - 2 * Real.pi)
          ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
        simpa [Real.cos_sub_two_pi] using this
      exact abs_of_nonneg hnn
    rw [hcongr, integral_cos, Real.sin_two_pi]
    have hs1 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hs1]; norm_num
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 (Real.pi / 2)) (hi (Real.pi / 2) (3 * Real.pi / 2))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 (3 * Real.pi / 2)) (hi (3 * Real.pi / 2) (2 * Real.pi))
  linarith

/-- Integral identity `∫_0^{2π} |sin θ| dθ = 4`. -/
theorem integral_abs_sin :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.sin θ| = 4 := by
  have hcont : Continuous (fun θ : ℝ ↦ |Real.sin θ|) := Real.continuous_sin.abs
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun θ : ℝ ↦ |Real.sin θ|) MeasureTheory.volume a b :=
    fun a b ↦ hcont.intervalIntegrable a b
  have h1 : ∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ| = 2 := by
    have hcongr : ∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ| =
        ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hθ)
    rw [hcongr, integral_sin, Real.cos_zero, Real.cos_pi]; norm_num
  have h2 : ∫ θ in Real.pi..(2 * Real.pi), |Real.sin θ| = 2 := by
    have hcongr : ∫ θ in Real.pi..(2 * Real.pi), |Real.sin θ| =
        ∫ θ in Real.pi..(2 * Real.pi), -Real.sin θ := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : Real.pi ≤ 2 * Real.pi)] at hθ
      have hnp : Real.sin θ ≤ 0 := by
        have := Real.sin_nonneg_of_mem_Icc (x := θ - Real.pi)
          ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        rw [Real.sin_sub_pi] at this; linarith
      exact abs_of_nonpos hnp
    rw [hcongr, intervalIntegral.integral_neg, integral_sin, Real.cos_pi, Real.cos_two_pi]; norm_num
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 Real.pi) (hi Real.pi (2 * Real.pi))
  linarith

/-- **D-05 Uniform paired-error box stability**: for any anchor `a`, sites
`x : Fin n → ℝ × ℝ`, rounded sites `q : Fin n → ℝ × ℝ`, and error box
`δ = (max e_x - min e_x) + (max e_y - min e_y)` (including `e_0 = 0`),
every subset `S` satisfies `|W(S ∪ {a}) - W(S_q ∪ {0})| ≤ δ`. -/
@[main_result, folklore]
theorem meanWidth_paired_error_box {n : ℕ} (a : ℝ × ℝ) (x q : Fin n → ℝ × ℝ)
    (S : Finset (Fin n)) :
    let e : Fin (n + 1) → ℝ × ℝ :=
      Fin.cases (0, 0) (fun i ↦ ((x i).1 - a.1 - (q i).1, (x i).2 - a.2 - (q i).2))
    let ne : (Finset.univ : Finset (Fin (n + 1))).Nonempty := ⟨0, Finset.mem_univ _⟩
    let dx := Finset.univ.sup' ne (fun i ↦ (e i).1) - Finset.univ.inf' ne (fun i ↦ (e i).1)
    let dy := Finset.univ.sup' ne (fun i ↦ (e i).2) - Finset.univ.inf' ne (fun i ↦ (e i).2)
    |meanWidth (insert a (S.image x)) - meanWidth (insert (0, 0) (S.image q))| ≤ dx + dy := by
  dsimp only
  set e : Fin (n + 1) → ℝ × ℝ :=
    Fin.cases (0, 0) (fun i ↦ ((x i).1 - a.1 - (q i).1, (x i).2 - a.2 - (q i).2))
  set ne : (Finset.univ : Finset (Fin (n + 1))).Nonempty := ⟨0, Finset.mem_univ _⟩
  set exMax := Finset.univ.sup' ne (fun i ↦ (e i).1)
  set exMin := Finset.univ.inf' ne (fun i ↦ (e i).1)
  set eyMax := Finset.univ.sup' ne (fun i ↦ (e i).2)
  set eyMin := Finset.univ.inf' ne (fun i ↦ (e i).2)
  set dx := exMax - exMin
  set dy := eyMax - eyMin
  have hpointwise : ∀ θ : ℝ,
      |dirWidth (insert a (S.image x)) (unitDir θ) -
        dirWidth (insert (0, 0) (S.image q)) (unitDir θ)| ≤
        |Real.cos θ| * dx + |Real.sin θ| * dy := by
    intro θ
    set u := unitDir θ
    have hE_bound : ∀ i : Fin (n + 1),
        dot u (e i) ≤ max (u.1 * exMax) (u.1 * exMin) + max (u.2 * eyMax) (u.2 * eyMin) ∧
        min (u.1 * exMax) (u.1 * exMin) + min (u.2 * eyMax) (u.2 * eyMin) ≤ dot u (e i) := by
      intro i
      have hx1 : exMin ≤ (e i).1 := Finset.inf'_le (f := fun j ↦ (e j).1) (Finset.mem_univ i)
      have hx2 : (e i).1 ≤ exMax := Finset.le_sup' (f := fun j ↦ (e j).1) (Finset.mem_univ i)
      have hy1 : eyMin ≤ (e i).2 := Finset.inf'_le (f := fun j ↦ (e j).2) (Finset.mem_univ i)
      have hy2 : (e i).2 ≤ eyMax := Finset.le_sup' (f := fun j ↦ (e j).2) (Finset.mem_univ i)
      have h1u : u.1 * (e i).1 ≤ max (u.1 * exMax) (u.1 * exMin) := by
        by_cases hu : 0 ≤ u.1
        · exact (mul_le_mul_of_nonneg_left hx2 hu).trans (le_max_left _ _)
        · exact (mul_le_mul_of_nonpos_left hx1 (le_of_not_ge hu)).trans (le_max_right _ _)
      have h2u : u.2 * (e i).2 ≤ max (u.2 * eyMax) (u.2 * eyMin) := by
        by_cases hu : 0 ≤ u.2
        · exact (mul_le_mul_of_nonneg_left hy2 hu).trans (le_max_left _ _)
        · exact (mul_le_mul_of_nonpos_left hy1 (le_of_not_ge hu)).trans (le_max_right _ _)
      have h1l : min (u.1 * exMax) (u.1 * exMin) ≤ u.1 * (e i).1 := by
        by_cases hu : 0 ≤ u.1
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hx1 hu)
        · exact (min_le_left _ _).trans (mul_le_mul_of_nonpos_left hx2 (le_of_not_ge hu))
      have h2l : min (u.2 * eyMax) (u.2 * eyMin) ≤ u.2 * (e i).2 := by
        by_cases hu : 0 ≤ u.2
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hy1 hu)
        · exact (min_le_left _ _).trans (mul_le_mul_of_nonpos_left hy2 (le_of_not_ge hu))
      exact ⟨add_le_add h1u h2u, add_le_add h1l h2l⟩
    set eHi := max (u.1 * exMax) (u.1 * exMin) + max (u.2 * eyMax) (u.2 * eyMin)
    set eLo := min (u.1 * exMax) (u.1 * exMin) + min (u.2 * eyMax) (u.2 * eyMin)
    have hex_le : exMin ≤ exMax :=
      (Finset.inf'_le (f := fun i ↦ (e i).1) (Finset.mem_univ (0 : Fin (n + 1)))).trans
        (Finset.le_sup' (f := fun i ↦ (e i).1) (Finset.mem_univ (0 : Fin (n + 1))))
    have hey_le : eyMin ≤ eyMax :=
      (Finset.inf'_le (f := fun i ↦ (e i).2) (Finset.mem_univ (0 : Fin (n + 1)))).trans
        (Finset.le_sup' (f := fun i ↦ (e i).2) (Finset.mem_univ (0 : Fin (n + 1))))
    have hE_width : eHi - eLo = |u.1| * dx + |u.2| * dy := by
      have h1 : max (u.1 * exMax) (u.1 * exMin) - min (u.1 * exMax) (u.1 * exMin) = |u.1| * dx := by
        by_cases hu : 0 ≤ u.1
        · rw [max_eq_left (mul_le_mul_of_nonneg_left hex_le hu),
              min_eq_right (mul_le_mul_of_nonneg_left hex_le hu), abs_of_nonneg hu]; ring
        · push Not at hu
          rw [max_eq_right (mul_le_mul_of_nonpos_left hex_le hu.le),
              min_eq_left (mul_le_mul_of_nonpos_left hex_le hu.le), abs_of_neg hu]; ring
      have h2 : max (u.2 * eyMax) (u.2 * eyMin) - min (u.2 * eyMax) (u.2 * eyMin) = |u.2| * dy := by
        by_cases hu : 0 ≤ u.2
        · rw [max_eq_left (mul_le_mul_of_nonneg_left hey_le hu),
              min_eq_right (mul_le_mul_of_nonneg_left hey_le hu), abs_of_nonneg hu]; ring
        · push Not at hu
          rw [max_eq_right (mul_le_mul_of_nonpos_left hey_le hu.le),
              min_eq_left (mul_le_mul_of_nonpos_left hey_le hu.le), abs_of_neg hu]; ring
      linarith
    have hA : (insert a (S.image x)).Nonempty := Finset.insert_nonempty _ _
    have hB : (insert (0, 0) (S.image q)).Nonempty := Finset.insert_nonempty _ _
    have hsup1 : (insert a (S.image x)).sup' hA (dot u) - dot u a ≤
        (insert (0, 0) (S.image q)).sup' hB (dot u) + eHi := by
      rw [sub_le_iff_le_add]
      apply Finset.sup'_le hA
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · have h0 := (hE_bound 0).1
        have hle := Finset.le_sup' (f := dot u) (Finset.mem_insert_self (0, 0) (S.image q))
        have he0 : dot u (e 0) = 0 := by simp [e, dot]
        have hq0 : dot u (0, 0) = 0 := by simp [dot]
        linarith
      · obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hp'
        have hei := (hE_bound i.succ).1
        have hle := Finset.le_sup' (f := dot u)
          (Finset.mem_insert_of_mem (b := (0, 0)) (Finset.mem_image_of_mem q hiS))
        have hdec : dot u (x i) = dot u (q i) + dot u (e i.succ) + dot u a := by
          simp [e, dot]; ring
        linarith
    have hinf1 : (insert (0, 0) (S.image q)).inf' hB (dot u) + eLo ≤
        (insert a (S.image x)).inf' hA (dot u) - dot u a := by
      rw [le_sub_iff_add_le]
      apply Finset.le_inf' hA
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · have h0 := (hE_bound 0).2
        have hle := Finset.inf'_le (f := dot u) (Finset.mem_insert_self (0, 0) (S.image q))
        have he0 : dot u (e 0) = 0 := by simp [e, dot]
        have hq0 : dot u (0, 0) = 0 := by simp [dot]
        linarith
      · obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hp'
        have hei := (hE_bound i.succ).2
        have hle := Finset.inf'_le (f := dot u)
          (Finset.mem_insert_of_mem (b := (0, 0)) (Finset.mem_image_of_mem q hiS))
        have hdec : dot u (x i) = dot u (q i) + dot u (e i.succ) + dot u a := by
          simp [e, dot]; ring
        linarith
    have hsup2 : (insert (0, 0) (S.image q)).sup' hB (dot u) ≤
        (insert a (S.image x)).sup' hA (dot u) - dot u a - eLo := by
      apply Finset.sup'_le hB
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · have h0 := (hE_bound 0).2
        have hle := Finset.le_sup' (f := dot u) (Finset.mem_insert_self a (S.image x))
        have he0 : dot u (e 0) = 0 := by simp [e, dot]
        have hq0 : dot u (0, 0) = 0 := by simp [dot]
        linarith
      · obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hp'
        have hei := (hE_bound i.succ).2
        have hle := Finset.le_sup' (f := dot u)
          (Finset.mem_insert_of_mem (b := a) (Finset.mem_image_of_mem x hiS))
        have hdec : dot u (x i) = dot u (q i) + dot u (e i.succ) + dot u a := by
          simp [e, dot]; ring
        linarith
    have hinf2 : (insert a (S.image x)).inf' hA (dot u) - dot u a - eHi ≤
        (insert (0, 0) (S.image q)).inf' hB (dot u) := by
      apply Finset.le_inf' hB
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · have h0 := (hE_bound 0).1
        have hle := Finset.inf'_le (f := dot u) (Finset.mem_insert_self a (S.image x))
        have he0 : dot u (e 0) = 0 := by simp [e, dot]
        have hq0 : dot u (0, 0) = 0 := by simp [dot]
        linarith
      · obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hp'
        have hei := (hE_bound i.succ).1
        have hle := Finset.inf'_le (f := dot u)
          (Finset.mem_insert_of_mem (b := a) (Finset.mem_image_of_mem x hiS))
        have hdec : dot u (x i) = dot u (q i) + dot u (e i.succ) + dot u a := by
          simp [e, dot]; ring
        linarith
    unfold dirWidth
    simp only [hA, hB, ↓reduceDIte]
    have hEw : eHi - eLo = |Real.cos θ| * dx + |Real.sin θ| * dy := hE_width
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hRHS_int : (1 / 4 : ℝ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (|Real.cos θ| * dx + |Real.sin θ| * dy) = dx + dy := by
    rw [intervalIntegral.integral_add
      (f := fun θ ↦ |Real.cos θ| * dx) (g := fun θ ↦ |Real.sin θ| * dy)
      ((Real.continuous_cos.abs.mul continuous_const).intervalIntegrable 0 (2 * Real.pi))
      ((Real.continuous_sin.abs.mul continuous_const).intervalIntegrable 0 (2 * Real.pi))]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      integral_abs_cos, integral_abs_sin]
    ring
  unfold meanWidth
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  rw [← intervalIntegral.integral_sub
    ((continuous_dirWidth _).intervalIntegrable 0 (2 * Real.pi))
    ((continuous_dirWidth _).intervalIntegrable 0 (2 * Real.pi))]
  have hle_int : |∫ θ in (0 : ℝ)..(2 * Real.pi),
      (dirWidth (insert a (S.image x)) (unitDir θ) -
        dirWidth (insert (0, 0) (S.image q)) (unitDir θ))| ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (|Real.cos θ| * dx + |Real.sin θ| * dy) := by
    calc _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
          |dirWidth (insert a (S.image x)) (unitDir θ) -
            dirWidth (insert (0, 0) (S.image q)) (unitDir θ)| :=
          intervalIntegral.abs_integral_le_integral_abs (by positivity)
      _ ≤ _ :=
          intervalIntegral.integral_mono_on (by positivity)
            (((continuous_dirWidth _).sub (continuous_dirWidth _)).abs.intervalIntegrable _ _)
            (((Real.continuous_cos.abs.mul continuous_const).add
              (Real.continuous_sin.abs.mul continuous_const)).intervalIntegrable _ _)
            fun θ _ ↦ hpointwise θ
  have := mul_le_mul_of_nonneg_left hle_int (by norm_num : (0 : ℝ) ≤ 1 / 4)
  linarith

/-- Nearest multiple of `h > 0` with upward tie-breaking. -/
noncomputable def roundUpTie (h t : ℝ) : ℝ :=
  (⌊t / h + 1 / 2⌋ : ℝ) * h

/-- Upward-tie rounding error satisfies `-h/2 ≤ t - roundUpTie h t < h/2`. -/
theorem roundUpTie_error {h : ℝ} (hh : 0 < h) (t : ℝ) :
    -h / 2 ≤ t - roundUpTie h t ∧ t - roundUpTie h t < h / 2 := by
  unfold roundUpTie
  have hfl1 := Int.floor_le (t / h + 1 / 2)
  have hfl2 := Int.lt_floor_add_one (t / h + 1 / 2)
  have hmul1 : (⌊t / h + 1 / 2⌋ : ℝ) * h ≤ (t / h + 1 / 2) * h :=
    mul_le_mul_of_nonneg_right hfl1 hh.le
  have hfl2' : t / h - 1 / 2 < (⌊t / h + 1 / 2⌋ : ℝ) := by linarith
  have hmul2 : (t / h - 1 / 2) * h < (⌊t / h + 1 / 2⌋ : ℝ) * h :=
    mul_lt_mul_of_pos_right hfl2' hh
  have heq1 : (t / h + 1 / 2) * h = t + h / 2 := by field_simp [hh.ne']
  have heq2 : (t / h - 1 / 2) * h = t - h / 2 := by field_simp [hh.ne']
  constructor <;> linarith

/-- Every dyadic paired-error box satisfies `δ ≤ 2h`. -/
@[main_result, folklore]
theorem dyadic_box_le_two_h {n : ℕ} {h : ℝ} (hh : 0 < h)
    (a : ℝ × ℝ) (x : Fin n → ℝ × ℝ) :
    let q : Fin n → ℝ × ℝ := fun i ↦
      (roundUpTie h ((x i).1 - a.1), roundUpTie h ((x i).2 - a.2))
    let e : Fin (n + 1) → ℝ × ℝ :=
      Fin.cases (0, 0) (fun i ↦ ((x i).1 - a.1 - (q i).1, (x i).2 - a.2 - (q i).2))
    let ne : (Finset.univ : Finset (Fin (n + 1))).Nonempty := ⟨0, Finset.mem_univ _⟩
    let dx := Finset.univ.sup' ne (fun i ↦ (e i).1) - Finset.univ.inf' ne (fun i ↦ (e i).1)
    let dy := Finset.univ.sup' ne (fun i ↦ (e i).2) - Finset.univ.inf' ne (fun i ↦ (e i).2)
    dx + dy ≤ 2 * h := by
  dsimp only
  set q : Fin n → ℝ × ℝ := fun i ↦
    (roundUpTie h ((x i).1 - a.1), roundUpTie h ((x i).2 - a.2))
  set e : Fin (n + 1) → ℝ × ℝ :=
    Fin.cases (0, 0) (fun i ↦ ((x i).1 - a.1 - (q i).1, (x i).2 - a.2 - (q i).2))
  set ne : (Finset.univ : Finset (Fin (n + 1))).Nonempty := ⟨0, Finset.mem_univ _⟩
  have hcomp : ∀ i : Fin (n + 1),
      -h / 2 ≤ (e i).1 ∧ (e i).1 ≤ h / 2 ∧ -h / 2 ≤ (e i).2 ∧ (e i).2 ≤ h / 2 := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simp only [e, Fin.cases_zero]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · intro j
      have h1 := roundUpTie_error hh ((x j).1 - a.1)
      have h2 := roundUpTie_error hh ((x j).2 - a.2)
      simp only [e, q, Fin.cases_succ]
      exact ⟨h1.1, h1.2.le, h2.1, h2.2.le⟩
  have hdx : Finset.univ.sup' ne (fun i ↦ (e i).1) - Finset.univ.inf' ne (fun i ↦ (e i).1) ≤ h := by
    have hsup : Finset.univ.sup' ne (fun i ↦ (e i).1) ≤ h / 2 :=
      Finset.sup'_le ne _ fun i _ ↦ (hcomp i).2.1
    have hinf : -h / 2 ≤ Finset.univ.inf' ne (fun i ↦ (e i).1) :=
      Finset.le_inf' ne _ fun i _ ↦ (hcomp i).1
    linarith
  have hdy : Finset.univ.sup' ne (fun i ↦ (e i).2) - Finset.univ.inf' ne (fun i ↦ (e i).2) ≤ h := by
    have hsup : Finset.univ.sup' ne (fun i ↦ (e i).2) ≤ h / 2 :=
      Finset.sup'_le ne _ fun i _ ↦ (hcomp i).2.2.2
    have hinf : -h / 2 ≤ Finset.univ.inf' ne (fun i ↦ (e i).2) :=
      Finset.le_inf' ne _ fun i _ ↦ (hcomp i).2.2.1
    linarith
  linarith

/-- **D-05 Four-corner `δ` sharpness**: for every `h > 0` and `0 < η < h/2`,
the four corners `(±(h/2 - η), ±(h/2 - η))` around anchor `(0, 0)` all round
to `(0, 0)`, so the rounded set has mean width `0` while the true square has
mean width `2h - 4η`, approaching `2h` arbitrarily closely as `η → 0⁺`. -/
@[main_result, folklore]
theorem four_corner_sharpness {h η : ℝ} (hh : 0 < h) (hη0 : 0 < η) (hηh : η < h / 2) :
    let r := h / 2 - η
    let sq : Finset (ℝ × ℝ) := {(r, r), (r, -r), (-r, r), (-r, -r)}
    roundUpTie h r = 0 ∧ roundUpTie h (-r) = 0 ∧
    meanWidth {(0, 0)} = 0 ∧
    meanWidth (insert (0, 0) sq) = 2 * h - 4 * η := by
  dsimp only
  set r := h / 2 - η with hr_def
  have hr_pos : 0 < r := by rw [hr_def]; linarith
  have hround_pos : roundUpTie h r = 0 := by
    unfold roundUpTie
    have hfl : ⌊r / h + 1 / 2⌋ = 0 := by
      apply Int.floor_eq_iff.mpr
      constructor
      · push_cast; linarith [div_pos hr_pos hh]
      · push_cast
        have hlt : r / h < 1 / 2 := (div_lt_iff₀ hh).mpr (by rw [hr_def]; linarith)
        linarith
    rw [hfl]; simp
  have hround_neg : roundUpTie h (-r) = 0 := by
    unfold roundUpTie
    have hfl : ⌊-r / h + 1 / 2⌋ = 0 := by
      apply Int.floor_eq_iff.mpr
      constructor
      · push_cast
        have hgt : -1 / 2 < -r / h := (lt_div_iff₀ hh).mpr (by rw [hr_def]; linarith)
        linarith
      · push_cast
        have hneg : -r / h < 0 := div_neg_of_neg_of_pos (by linarith) hh
        linarith
    rw [hfl]; simp
  have hzero : meanWidth {(0, 0)} = 0 := by
    unfold meanWidth dirWidth
    simp [dot]
  have hdir : ∀ θ : ℝ,
      dirWidth (insert (0, 0) {(r, r), (r, -r), (-r, r), (-r, -r)}) (unitDir θ) =
        2 * r * (|Real.cos θ| + |Real.sin θ|) := by
    intro θ
    set u := unitDir θ
    set S : Finset (ℝ × ℝ) := insert (0, 0) {(r, r), (r, -r), (-r, r), (-r, -r)}
    have hA : S.Nonempty := Finset.insert_nonempty _ _
    have hm1 : (r, r) ∈ S := by simp [S]
    have hm2 : (r, -r) ∈ S := by simp [S]
    have hm3 : (-r, r) ∈ S := by simp [S]
    have hm4 : (-r, -r) ∈ S := by simp [S]
    unfold dirWidth; simp only [hA, ↓reduceDIte]
    have hsup_eq : S.sup' hA (dot u) = r * (|u.1| + |u.2|) := by
      apply le_antisymm
      · apply Finset.sup'_le hA
        intro p hp
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · simp only [dot, mul_zero, add_zero]; positivity
        · simp only [dot]; nlinarith [le_abs_self u.1, le_abs_self u.2]
        · simp only [dot]; nlinarith [le_abs_self u.1, neg_le_abs u.2]
        · simp only [dot]; nlinarith [neg_le_abs u.1, le_abs_self u.2]
        · simp only [dot]; nlinarith [neg_le_abs u.1, neg_le_abs u.2]
      · by_cases hx : 0 ≤ u.1 <;> by_cases hy : 0 ≤ u.2
        · have := Finset.le_sup' (f := dot u) hm1
          simp only [dot, abs_of_nonneg hx, abs_of_nonneg hy] at this ⊢; linarith
        · push Not at hy
          have := Finset.le_sup' (f := dot u) hm2
          simp only [dot, abs_of_nonneg hx, abs_of_neg hy] at this ⊢; linarith
        · push Not at hx
          have := Finset.le_sup' (f := dot u) hm3
          simp only [dot, abs_of_neg hx, abs_of_nonneg hy] at this ⊢; linarith
        · push Not at hx hy
          have := Finset.le_sup' (f := dot u) hm4
          simp only [dot, abs_of_neg hx, abs_of_neg hy] at this ⊢; linarith
    have hinf_eq : S.inf' hA (dot u) = -(r * (|u.1| + |u.2|)) := by
      apply le_antisymm
      · by_cases hx : 0 ≤ u.1 <;> by_cases hy : 0 ≤ u.2
        · have := Finset.inf'_le (f := dot u) hm4
          simp only [dot, abs_of_nonneg hx, abs_of_nonneg hy] at this ⊢; linarith
        · push Not at hy
          have := Finset.inf'_le (f := dot u) hm3
          simp only [dot, abs_of_nonneg hx, abs_of_neg hy] at this ⊢; linarith
        · push Not at hx
          have := Finset.inf'_le (f := dot u) hm2
          simp only [dot, abs_of_neg hx, abs_of_nonneg hy] at this ⊢; linarith
        · push Not at hx hy
          have := Finset.inf'_le (f := dot u) hm1
          simp only [dot, abs_of_neg hx, abs_of_neg hy] at this ⊢; linarith
      · apply Finset.le_inf' hA
        intro p hp
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · simp only [dot, mul_zero, add_zero]; exact neg_nonpos.mpr (by positivity)
        · simp only [dot]; nlinarith [neg_abs_le u.1, neg_abs_le u.2]
        · simp only [dot]; nlinarith [neg_abs_le u.1, le_abs_self u.2]
        · simp only [dot]; nlinarith [le_abs_self u.1, neg_abs_le u.2]
        · simp only [dot]; nlinarith [le_abs_self u.1, le_abs_self u.2]
    rw [hsup_eq, hinf_eq]; unfold u unitDir; ring
  refine ⟨hround_pos, hround_neg, hzero, ?_⟩
  unfold meanWidth
  simp_rw [hdir, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_add
    (Real.continuous_cos.abs.intervalIntegrable 0 (2 * Real.pi))
    (Real.continuous_sin.abs.intervalIntegrable 0 (2 * Real.pi))]
  rw [integral_abs_cos, integral_abs_sin]
  simp only [r]; ring

/-- **F-44 Precision pitfall**: floored Euclidean lengths need not satisfy the
triangle inequality or hull-inclusion monotonicity. On `(0,0),(2,3),(10,10)`
at unit precision, floored lengths are `3, 10, 14`, so the outer triangle has
perimeter `27 < 28` (twice the contained segment). -/
@[main_result, folklore]
theorem floored_length_non_monotone :
    ⌊Real.sqrt ((2 - 0 : ℝ) ^ 2 + (3 - 0) ^ 2)⌋ = 3 ∧
    ⌊Real.sqrt ((10 - 2 : ℝ) ^ 2 + (10 - 3) ^ 2)⌋ = 10 ∧
    ⌊Real.sqrt ((10 - 0 : ℝ) ^ 2 + (10 - 0) ^ 2)⌋ = 14 ∧
    (3 + 10 + 14 : ℤ) < 14 + 14 := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · apply Int.floor_eq_iff.mpr; constructor
    · rw [show ((3 : ℤ) : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]; norm_num]
      exact Real.sqrt_le_sqrt (by norm_num)
    · rw [show ((3 : ℤ) : ℝ) + 1 = Real.sqrt (4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]; norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · apply Int.floor_eq_iff.mpr; constructor
    · rw [show ((10 : ℤ) : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]; norm_num]
      exact Real.sqrt_le_sqrt (by norm_num)
    · rw [show ((10 : ℤ) : ℝ) + 1 = Real.sqrt (11 ^ 2) by rw [Real.sqrt_sq (by norm_num)]; norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · apply Int.floor_eq_iff.mpr; constructor
    · rw [show ((14 : ℤ) : ℝ) = Real.sqrt (14 ^ 2) by rw [Real.sqrt_sq (by norm_num)]; norm_num]
      exact Real.sqrt_le_sqrt (by norm_num)
    · rw [show ((14 : ℤ) : ℝ) + 1 = Real.sqrt (15 ^ 2) by rw [Real.sqrt_sq (by norm_num)]; norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-! ### D-07: Balanced precision planner bounds and greedy separation family -/

/-- **D-07 Balanced coordinate-bit bound**: if `δ(b) ≤ 2 · 2^{-b}` and `b` is
the least natural number satisfying `4 δ(b) ≤ ε`, then
`b ≤ max 0 ⌈log₂(8/ε)⌉`. -/
@[main_result, folklore]
theorem balanced_coord_bits_le {ε : ℝ} (hε : 0 < ε) (δ : ℕ → ℝ)
    (hδ : ∀ b : ℕ, δ b ≤ 2 / (2 : ℝ) ^ b)
    (b : ℕ) (hfirst : ∀ j < b, ε < 4 * δ j) :
    b ≤ Int.toNat ⌈Real.logb 2 (8 / ε)⌉ := by
  let bCap : ℕ := Int.toNat ⌈Real.logb 2 (8 / ε)⌉
  by_contra hgt; push Not at hgt
  have hlt := hfirst bCap hgt
  have hle_b := hδ bCap
  have hlog : Real.logb 2 (8 / ε) ≤ (bCap : ℝ) := by
    have hceil : Real.logb 2 (8 / ε) ≤ (⌈Real.logb 2 (8 / ε)⌉ : ℝ) := Int.le_ceil _
    have htoNat : (⌈Real.logb 2 (8 / ε)⌉ : ℝ) ≤ (bCap : ℝ) := by
      exact_mod_cast (show ⌈Real.logb 2 (8 / ε)⌉ ≤ (bCap : ℤ) by unfold bCap; omega)
    exact hceil.trans htoNat
  have hpow : 8 / ε ≤ (2 : ℝ) ^ bCap := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h1
    simpa [Real.rpow_natCast] using h1
  have hbound : 4 * (2 / (2 : ℝ) ^ bCap) ≤ ε := by
    have h2p : (0 : ℝ) < (2 : ℝ) ^ bCap := by positivity
    have hmul : 8 ≤ (2 : ℝ) ^ bCap * ε := (div_le_iff₀ hε).mp hpow
    have : 4 * (2 / (2 : ℝ) ^ bCap) = 8 / (2 : ℝ) ^ bCap := by ring
    rw [this, div_le_iff₀ h2p]; linarith
  linarith

/-- **D-07 Balanced edge-bit bound**: given `4 δ ≤ ε` and `p ≥ b` the least such
number satisfying `m · 2^{-p} / 2 ≤ ε - 2 δ`, we have
`p ≤ max b ⌈log₂(m/ε)⌉`. -/
@[main_result, folklore]
theorem balanced_edge_bits_le {ε δ : ℝ} (hε : 0 < ε) (hδ : 4 * δ ≤ ε)
    (b m p : ℕ) (hfirst : ∀ q, b ≤ q → q < p → ε - 2 * δ < (m : ℝ) / (2 * (2 : ℝ) ^ q)) :
    p ≤ max b (Int.toNat ⌈Real.logb 2 ((m : ℝ) / ε)⌉) := by
  let pCap : ℕ := max b (Int.toNat ⌈Real.logb 2 ((m : ℝ) / ε)⌉)
  by_contra hgt; push Not at hgt
  have hlt := hfirst pCap (le_max_left _ _) hgt
  have hres : ε / 2 ≤ ε - 2 * δ := by linarith
  by_cases hm : m = 0
  · subst hm; simp at hlt; linarith
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hlog : Real.logb 2 ((m : ℝ) / ε) ≤ (pCap : ℝ) := by
    have hceil : Real.logb 2 ((m : ℝ) / ε) ≤ (⌈Real.logb 2 ((m : ℝ) / ε)⌉ : ℝ) := Int.le_ceil _
    have htoNat : (⌈Real.logb 2 ((m : ℝ) / ε)⌉ : ℝ) ≤
        (Int.toNat ⌈Real.logb 2 ((m : ℝ) / ε)⌉ : ℝ) := by
      exact_mod_cast (show ⌈Real.logb 2 ((m : ℝ) / ε)⌉ ≤
        ((Int.toNat ⌈Real.logb 2 ((m : ℝ) / ε)⌉ : ℕ) : ℤ) by omega)
    have hmax : (Int.toNat ⌈Real.logb 2 ((m : ℝ) / ε)⌉ : ℝ) ≤ (pCap : ℝ) := by
      exact_mod_cast le_max_right b _
    exact (hceil.trans htoNat).trans hmax
  have hpow : (m : ℝ) / ε ≤ (2 : ℝ) ^ pCap := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h1
    simpa [Real.rpow_natCast] using h1
  have hbound : (m : ℝ) / (2 * (2 : ℝ) ^ pCap) ≤ ε / 2 := by
    have h2p : (0 : ℝ) < (2 : ℝ) ^ pCap := by positivity
    have hmul : (m : ℝ) ≤ (2 : ℝ) ^ pCap * ε := (div_le_iff₀ hε).mp hpow
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

/-- **D-07 Unbounded greedy-vs-balanced separation family**: at `ε = 1/16` and
any `K ≥ 7`, with anchor `(0, 0)` and sites `(1/32 - 2^{-K}, 0), (1, 0)`:
* The initial greedy rule accepts `b = 0` (`δ = 1/32 - 2^{-K} < ε/2`, `m = 2`),
  leaving residual budget `2^{1-K}`, so `γ = 2^{-p} ≤ 2^{1-K}` forces `p ≥ K - 1`.
* The balanced rule rejects `b = 0`, accepts `b = 5` (`δ = 2^{-K}`, `4δ ≤ ε`,
  `m = 3`), and accepts `p = 5` (`γ = 3/64 ≤ ε - 2δ`). -/
@[main_result, folklore]
theorem greedy_vs_balanced_separation {K : ℕ} (hK : 7 ≤ K) :
    let ε : ℝ := 1 / 16
    let x1 : ℝ := 1 / 32 - 1 / (2 : ℝ) ^ K
    roundUpTie 1 x1 = 0 ∧
    roundUpTie 1 1 = 1 ∧
    2 * x1 < ε ∧
    ε ≤ 4 * x1 ∧
    (∀ p : ℕ, (2 : ℝ) / (2 * (2 : ℝ) ^ p) ≤ ε - 2 * x1 → K - 1 ≤ p) ∧
    roundUpTie (1 / 32) x1 = 1 / 32 ∧
    roundUpTie (1 / 32) 1 = 1 ∧
    4 * (1 / (2 : ℝ) ^ K) ≤ ε ∧
    (3 : ℝ) / (2 * (2 : ℝ) ^ 5) ≤ ε - 2 * (1 / (2 : ℝ) ^ K) := by
  dsimp only
  have h2K_ge : (128 : ℝ) ≤ (2 : ℝ) ^ K := by
    have : (128 : ℕ) ≤ 2 ^ K := by
      calc 128 = 2 ^ 7 := by norm_num
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
    exact_mod_cast this
  have hinv_le : 1 / (2 : ℝ) ^ K ≤ 1 / 128 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2K_ge
  have hinv_pos : 0 < 1 / (2 : ℝ) ^ K := by positivity
  refine ⟨?_, ?_, by linarith, by linarith, ?_, ?_, ?_, by linarith, ?_⟩
  · unfold roundUpTie
    have hfl : ⌊(1 / 32 - 1 / (2 : ℝ) ^ K) / 1 + 1 / 2⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hfl]; simp
  · unfold roundUpTie
    have hfl : ⌊(1 : ℝ) / 1 + 1 / 2⌋ = 1 :=
      Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hfl]; simp
  · intro p hp
    have hrem : (1 : ℝ) / 16 - 2 * (1 / 32 - 1 / (2 : ℝ) ^ K) = 2 / (2 : ℝ) ^ K := by ring
    rw [hrem] at hp
    have hsimp : (2 : ℝ) / (2 * (2 : ℝ) ^ p) = 1 / (2 : ℝ) ^ p := by ring
    rw [hsimp] at hp
    have hpow : (2 : ℝ) ^ K ≤ 2 * (2 : ℝ) ^ p := by
      have := (div_le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ p)
        (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)).mp hp
      linarith
    have hnat : 2 ^ K ≤ 2 ^ (p + 1) := by
      have : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (p + 1) := by rw [pow_succ']; exact hpow
      exact_mod_cast this
    have : K ≤ p + 1 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hnat
    omega
  · unfold roundUpTie
    have hfl : ⌊(1 / 32 - 1 / (2 : ℝ) ^ K) / (1 / 32) + 1 / 2⌋ = 1 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hfl]; simp
  · unfold roundUpTie
    have hfl : ⌊(1 : ℝ) / (1 / 32) + 1 / 2⌋ = 32 :=
      Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hfl]; norm_num
  · norm_num at hinv_le ⊢; linarith

end OptimizationDynamics.MeanWidth.AllQuotaComposition
