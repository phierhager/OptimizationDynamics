/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.VI.NormalConeCharacterization
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Metric projections onto convex sets

A map `P : H → H` on a real inner product space is a *metric projection* onto `s` if `P a ∈ s` and
`⟪a - P a, u - P a⟫ ≤ 0` for all `a` and all `u ∈ s`: the variational characterization of the
nearest point of `s` to `a`. Mathlib proves the projection theorem for complete convex sets
(`exists_norm_eq_iInf_of_complete_convex`, `norm_eq_iInf_iff_real_inner_le_zero`) pointwise; this
file packages the projection as a map and develops its theory.

## Main definitions

* `IsMetricProjection s P`: `P` is a metric projection onto `s`, in variational form.
* `metricProjection s`: a choice of the metric projection onto `s`. At a point `a` without a
  nearest point in `s` (in variational form) its value is `a` itself, a junk value; when `s` is
  nonempty, complete and convex every point has one, and `metricProjection s` is a metric
  projection (`isMetricProjection_metricProjection`).
* `closedBallProj r`: the explicit projection `a ↦ a` or `(r / ‖a‖) • a` onto the closed ball
  `closedBall 0 r`.

## Main results

* `exists_isMetricProjection`: every nonempty complete convex set has a metric projection.
* `IsMetricProjection.unique`: it is unique.
* `IsMetricProjection.firmlyNonexpansive`: firm nonexpansiveness
  `‖P a - P b‖² ≤ ⟪P a - P b, a - b⟫`; hence `P` is `1`-Lipschitz (`lipschitzWith_one`).
* `IsMetricProjection.apply_add_of_innerSL_mem_normalCone`: `P (z + n) = z` for normal vectors `n`
  of `s` at `z ∈ s`.
* `isMetricProjection_iff_norm_eq_iInf`: on a convex set the variational and the nearest-point
  characterizations agree; `IsMetricProjection.convex`: only convex sets admit metric projections.
* `IsMetricProjection.prox_inequality`: the three-point inequality of a projected step.

## References

* [bauschke2017], for projections onto closed convex sets in Hilbert spaces and their firm
  nonexpansiveness.
* [kinderlehrer2000], for the variational characterization of the projection.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {s t : Set H} {P Q : H → H}
  {a b p u : H}

/-- `P` is a *metric projection* onto `s`: for every `a`, `P a ∈ s` and
`⟪a - P a, u - P a⟫ ≤ 0` for all `u ∈ s`. This variational form implies that `P a` is a nearest
point of `s` to `a` (`IsMetricProjection.norm_sub_apply_le`) and is equivalent to it for convex `s`
(`isMetricProjection_iff_norm_eq_iInf`); only convex sets admit metric projections
(`IsMetricProjection.convex`). -/
def IsMetricProjection (s : Set H) (P : H → H) : Prop :=
  ∀ a, P a ∈ s ∧ ∀ ⦃u⦄, u ∈ s → ⟪a - P a, u - P a⟫_ℝ ≤ 0

namespace IsMetricProjection

theorem mem (hP : IsMetricProjection s P) (a : H) : P a ∈ s := (hP a).1

theorem inner_sub_apply_le_zero (hP : IsMetricProjection s P) (a : H) (hu : u ∈ s) :
    ⟪a - P a, u - P a⟫_ℝ ≤ 0 :=
  (hP a).2 hu

/-- `a - P a` is a normal vector of `s` at `P a`. -/
theorem innerSL_sub_mem_normalCone (hP : IsMetricProjection s P) (a : H) :
    innerSL ℝ (a - P a) ∈ normalCone s (P a) :=
  innerSL_mem_normalCone_iff.mpr (hP a).2

/-- **Firm nonexpansiveness** of the metric projection: `‖P a - P b‖² ≤ ⟪P a - P b, a - b⟫`. -/
@[main_result, folklore]
theorem firmlyNonexpansive (hP : IsMetricProjection s P) (a b : H) :
    ‖P a - P b‖ ^ 2 ≤ ⟪P a - P b, a - b⟫_ℝ := by
  have h1 := hP.inner_sub_apply_le_zero a (hP.mem b)
  have h2 := hP.inner_sub_apply_le_zero b (hP.mem a)
  have e : ⟪P a - P b, a - b⟫_ℝ - ‖P a - P b‖ ^ 2 =
      -⟪a - P a, P b - P a⟫_ℝ - ⟪b - P b, P a - P b⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_comm]
    ring
  linarith

/-- **Nonexpansiveness** of the metric projection: `‖P a - P b‖ ≤ ‖a - b‖`. -/
theorem norm_sub_le (hP : IsMetricProjection s P) (a b : H) : ‖P a - P b‖ ≤ ‖a - b‖ := by
  have h := hP.firmlyNonexpansive a b
  have hcs := real_inner_le_norm (P a - P b) (a - b)
  nlinarith [norm_nonneg (P a - P b), norm_nonneg (a - b)]

theorem lipschitzWith_one (hP : IsMetricProjection s P) : LipschitzWith 1 P :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    simpa [dist_eq_norm] using hP.norm_sub_le a b

protected theorem continuous (hP : IsMetricProjection s P) : Continuous P :=
  hP.lipschitzWith_one.continuous

/-- A point `p ∈ s` satisfying the variational inequality of the projection of `a` is `P a`. -/
theorem eq_of_inner_le_zero (hP : IsMetricProjection s P) (hp : p ∈ s)
    (h : ∀ ⦃u⦄, u ∈ s → ⟪a - p, u - p⟫_ℝ ≤ 0) : P a = p := by
  have h1 := hP.inner_sub_apply_le_zero a hp
  have h2 := h (hP.mem a)
  have e : ‖P a - p‖ ^ 2 = ⟪a - P a, p - P a⟫_ℝ + ⟪a - p, P a - p⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_comm]
    ring
  have h0 : ‖P a - p‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  rwa [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0

/-- The projection of `a` is characterized by its variational inequality. -/
theorem apply_eq_iff (hP : IsMetricProjection s P) :
    P a = p ↔ p ∈ s ∧ ∀ ⦃u⦄, u ∈ s → ⟪a - p, u - p⟫_ℝ ≤ 0 :=
  ⟨fun h ↦ h ▸ hP a, fun h ↦ hP.eq_of_inner_le_zero h.1 h.2⟩

/-- **Uniqueness** of the metric projection. -/
theorem unique (hP : IsMetricProjection s P) (hQ : IsMetricProjection s Q) : P = Q :=
  funext fun a ↦ hP.eq_of_inner_le_zero (hQ.mem a) (hQ a).2

/-- `P (z + n) = z` whenever `z ∈ s` and `n` is a normal vector of `s` at `z`. -/
theorem apply_add_of_innerSL_mem_normalCone (hP : IsMetricProjection s P) {z n : H} (hz : z ∈ s)
    (hn : innerSL ℝ n ∈ normalCone s z) : P (z + n) = z :=
  hP.eq_of_inner_le_zero hz fun u hu ↦ by
    simpa using innerSL_mem_normalCone_iff.mp hn hu

/-- The metric projection fixes the points of `s`. -/
theorem apply_of_mem (hP : IsMetricProjection s P) (hz : a ∈ s) : P a = a := by
  simpa using hP.apply_add_of_innerSL_mem_normalCone hz (n := 0) (by simp)

theorem apply_apply (hP : IsMetricProjection s P) (a : H) : P (P a) = P a :=
  hP.apply_of_mem (hP.mem a)

/-- The range of the metric projection onto `s` is `s`. -/
theorem range_eq (hP : IsMetricProjection s P) : range P = s :=
  Subset.antisymm (range_subset_iff.mpr hP.mem) fun a ha ↦ ⟨a, hP.apply_of_mem ha⟩

/-- `P a` is a nearest point of `s` to `a`. -/
theorem norm_sub_apply_le (hP : IsMetricProjection s P) (a : H) (hu : u ∈ s) :
    ‖a - P a‖ ≤ ‖a - u‖ := by
  have h := hP.inner_sub_apply_le_zero a hu
  have e : ‖a - u‖ ^ 2 = ‖a - P a‖ ^ 2 + ‖P a - u‖ ^ 2 - 2 * ⟪a - P a, u - P a⟫_ℝ := by
    have : a - u = (a - P a) - (u - P a) := by abel
    rw [this, norm_sub_sq_real, ← norm_neg (P a - u), neg_sub]
    ring
  have hsq : ‖a - P a‖ ^ 2 ≤ ‖a - u‖ ^ 2 := by nlinarith [sq_nonneg ‖P a - u‖]
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.mp hsq

/-- `P a` minimizes the distance to `a` over `s`. -/
theorem norm_sub_apply_eq_iInf (hP : IsMetricProjection s P) (a : H) :
    ‖a - P a‖ = ⨅ w : s, ‖a - w‖ := by
  have : Nonempty s := ⟨⟨P a, hP.mem a⟩⟩
  refine le_antisymm (le_ciInf fun w ↦ hP.norm_sub_apply_le a w.2) ?_
  exact ciInf_le (f := fun w : s ↦ ‖a - w‖) ⟨0, forall_mem_range.2 fun w ↦ norm_nonneg _⟩
    ⟨P a, hP.mem a⟩

/-- Only convex sets admit metric projections (in variational form). -/
protected theorem convex (hP : IsMetricProjection s P) : Convex ℝ s := by
  intro x hx y hy α β hα hβ hαβ
  set w := α • x + β • y
  have h1 := hP.inner_sub_apply_le_zero w hx
  have h2 := hP.inner_sub_apply_le_zero w hy
  have e : ‖w - P w‖ ^ 2 = α * ⟪w - P w, x - P w⟫_ℝ + β * ⟪w - P w, y - P w⟫_ℝ := by
    rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right, ← real_inner_self_eq_norm_sq]
    congr 1
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hαβ, one_smul]
  have h0 : ‖w - P w‖ ^ 2 = 0 :=
    le_antisymm (by rw [e]; nlinarith [mul_nonpos_of_nonneg_of_nonpos hα h1,
      mul_nonpos_of_nonneg_of_nonpos hβ h2]) (sq_nonneg _)
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0
  exact h0 ▸ hP.mem w

/-- Only closed sets admit metric projections: `s` is the fixed-point set of the continuous map
`P`. -/
protected theorem isClosed (hP : IsMetricProjection s P) : IsClosed s := by
  have : s = {a | P a = a} := Subset.antisymm (fun a ha ↦ hP.apply_of_mem ha)
    fun a (ha : P a = a) ↦ ha ▸ hP.mem a
  rw [this]
  exact isClosed_eq hP.continuous continuous_id

/-- Projecting onto `s` does not increase the distance to a subset of `s`. -/
theorem infDist_apply_le (hP : IsMetricProjection s P) (hts : t ⊆ s) (a : H) :
    Metric.infDist (P a) t ≤ Metric.infDist a t := by
  rcases t.eq_empty_or_nonempty with rfl | hne
  · simp
  refine (Metric.le_infDist hne).mpr fun w hw ↦ ?_
  calc Metric.infDist (P a) t ≤ dist (P a) w := Metric.infDist_le_dist_of_mem hw
    _ = ‖P a - P w‖ := by rw [dist_eq_norm, hP.apply_of_mem (hts hw)]
    _ ≤ dist a w := by rw [dist_eq_norm]; exact hP.norm_sub_le a w

/-- **Three-point inequality of a projected step.** For `u ∈ s`,
`⟪v, P (x - v) - u⟫ ≤ (‖u - x‖² - ‖u - P (x - v)‖² - ‖P (x - v) - x‖²) / 2`: the Euclidean case of
`ProxOracle.prox_inequality`. -/
theorem prox_inequality (hP : IsMetricProjection s P) (x v : H) (hu : u ∈ s) :
    ⟪v, P (x - v) - u⟫_ℝ ≤
      (‖u - x‖ ^ 2 - ‖u - P (x - v)‖ ^ 2 - ‖P (x - v) - x‖ ^ 2) / 2 := by
  set y := P (x - v)
  have h := hP.inner_sub_apply_le_zero (x - v) hu
  have e1 : ‖u - x‖ ^ 2 = ‖u - y‖ ^ 2 + ‖y - x‖ ^ 2 + 2 * ⟪u - y, y - x⟫_ℝ := by
    have : u - x = (u - y) + (y - x) := by abel
    rw [this, norm_add_sq_real]
    ring
  have e2 : ⟪x - v - y, u - y⟫_ℝ = -⟪y - x, u - y⟫_ℝ - ⟪v, u - y⟫_ℝ := by
    have : x - v - y = -(y - x) - v := by abel
    rw [this, inner_sub_left, inner_neg_left]
  have e3 : ⟪v, y - u⟫_ℝ = -⟪v, u - y⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  rw [← real_inner_comm (u - y) (y - x)] at e1
  linarith

end IsMetricProjection

/-- On a convex set, the variational characterization of the metric projection agrees with the
nearest-point characterization. -/
theorem isMetricProjection_iff_norm_eq_iInf (hs : Convex ℝ s) :
    IsMetricProjection s P ↔ ∀ a, P a ∈ s ∧ ‖a - P a‖ = ⨅ w : s, ‖a - w‖ := by
  refine forall_congr' fun a ↦ ⟨fun h ↦ ⟨h.1, ?_⟩, fun h ↦ ⟨h.1, ?_⟩⟩
  · exact (norm_eq_iInf_iff_real_inner_le_zero hs h.1).mpr fun w hw ↦ h.2 hw
  · exact fun w hw ↦ (norm_eq_iInf_iff_real_inner_le_zero hs h.1).mp h.2 w hw

/-- `P` is a metric projection if and only if `P a ∈ s` and `a - P a` is a normal vector of `s` at
`P a`, for every `a`. -/
theorem isMetricProjection_iff_innerSL_mem_normalCone :
    IsMetricProjection s P ↔ ∀ a, P a ∈ s ∧ innerSL ℝ (a - P a) ∈ normalCone s (P a) := by
  simp only [innerSL_mem_normalCone_iff, IsMetricProjection]

/-- **Projection theorem.** Every nonempty complete convex subset of a real inner product space
admits a metric projection. -/
@[main_result, folklore]
theorem exists_isMetricProjection (hne : s.Nonempty) (hs : IsComplete s) (hconv : Convex ℝ s) :
    ∃ P : H → H, IsMetricProjection s P := by
  choose P hPs hPmin using exists_norm_eq_iInf_of_complete_convex hne hs hconv
  exact ⟨P, (isMetricProjection_iff_norm_eq_iInf hconv).mpr fun a ↦ ⟨hPs a, hPmin a⟩⟩

/-- The identity is the metric projection onto the whole space. -/
theorem isMetricProjection_univ : IsMetricProjection (univ : Set H) id :=
  fun _ ↦ ⟨mem_univ _, fun _ _ ↦ by simp⟩

/-- The identity is the only metric projection onto the whole space. -/
theorem isMetricProjection_univ_iff : IsMetricProjection (univ : Set H) P ↔ P = id :=
  ⟨fun h ↦ h.unique isMetricProjection_univ, fun h ↦ h ▸ isMetricProjection_univ⟩

/-- The metric projection is equivariant under linear isometric equivalences: if `P` projects onto
`s`, then `e ∘ P ∘ e⁻¹` projects onto `e '' s`. -/
theorem IsMetricProjection.conj {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    (hP : IsMetricProjection s P) (e : H ≃ₗᵢ[ℝ] H') :
    IsMetricProjection (e '' s) (fun a ↦ e (P (e.symm a))) := by
  intro a
  refine ⟨⟨P (e.symm a), hP.mem _, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have := hP.inner_sub_apply_le_zero (e.symm a) hx
  rwa [← e.inner_map_map, map_sub, map_sub, LinearIsometryEquiv.apply_symm_apply] at this

/-! ### A choice of the metric projection -/

open Classical in
/-- The *metric projection* onto `s`: a point `p ∈ s` with `⟪a - p, u - p⟫ ≤ 0` for all `u ∈ s`
if one exists, and `a` otherwise. It is a metric projection when `s` is nonempty, complete and
convex (`isMetricProjection_metricProjection`). -/
noncomputable def metricProjection (s : Set H) (a : H) : H :=
  if h : ∃ p ∈ s, ∀ ⦃u⦄, u ∈ s → ⟪a - p, u - p⟫_ℝ ≤ 0 then h.choose else a

/-- `metricProjection s` is the metric projection onto a nonempty complete convex set `s`. -/
theorem isMetricProjection_metricProjection (hne : s.Nonempty) (hs : IsComplete s)
    (hconv : Convex ℝ s) : IsMetricProjection s (metricProjection s) := by
  obtain ⟨P, hP⟩ := exists_isMetricProjection hne hs hconv
  intro a
  have h : ∃ p ∈ s, ∀ ⦃u⦄, u ∈ s → ⟪a - p, u - p⟫_ℝ ≤ 0 := ⟨P a, hP a⟩
  rw [metricProjection, dite_eq_left h]
  exact h.choose_spec

/-- Any metric projection onto `s` is `metricProjection s`. -/
theorem IsMetricProjection.eq_metricProjection (hP : IsMetricProjection s P) :
    P = metricProjection s := by
  funext a
  have h : ∃ p ∈ s, ∀ ⦃u⦄, u ∈ s → ⟪a - p, u - p⟫_ℝ ≤ 0 := ⟨P a, hP a⟩
  rw [metricProjection, dite_eq_left h]
  exact hP.eq_of_inner_le_zero h.choose_spec.1 h.choose_spec.2

/-! ### Projection onto a closed ball -/

/-- The projection onto the closed ball `closedBall 0 r`: `a` if `‖a‖ ≤ r`, and `(r / ‖a‖) • a`
otherwise. -/
noncomputable def closedBallProj (r : ℝ) (a : H) : H :=
  if ‖a‖ ≤ r then a else (r / ‖a‖) • a

theorem closedBallProj_of_norm_le {r : ℝ} (h : ‖a‖ ≤ r) : closedBallProj r a = a := ite_eq_left h

theorem closedBallProj_of_le_norm {r : ℝ} (h : r ≤ ‖a‖) :
    closedBallProj r a = (r / ‖a‖) • a := by
  unfold closedBallProj
  split_ifs with h'
  · rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rw [← le_antisymm h' h, div_self (norm_ne_zero_iff.mpr ha), one_smul]
  · rfl

/-- `closedBallProj r` is the metric projection onto `closedBall 0 r` for `r ≥ 0`. -/
theorem isMetricProjection_closedBallProj {r : ℝ} (hr : 0 ≤ r) :
    IsMetricProjection (Metric.closedBall (0 : H) r) (closedBallProj r) := by
  intro a
  by_cases h : ‖a‖ ≤ r
  · rw [closedBallProj_of_norm_le h]
    exact ⟨by simpa using h, fun x _ ↦ by simp⟩
  have h' : r < ‖a‖ := lt_of_not_ge h
  have ha : 0 < ‖a‖ := hr.trans_lt h'
  rw [closedBallProj_of_le_norm h'.le]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hr ha.le),
      div_mul_cancel₀ _ ha.ne']
  · rw [mem_closedBall_zero_iff] at hx
    have e1 : a - (r / ‖a‖) • a = (1 - r / ‖a‖) • a := by rw [sub_smul, one_smul]
    rw [e1, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hcs := real_inner_le_norm a x
    have h1 : 0 ≤ 1 - r / ‖a‖ := by
      rw [sub_nonneg, div_le_one ha]
      exact h'.le
    have h2 : r / ‖a‖ * ‖a‖ ^ 2 = r * ‖a‖ := by field_simp
    rw [h2]
    apply mul_nonpos_of_nonneg_of_nonpos h1
    nlinarith [norm_nonneg a, norm_nonneg x]

alias IsMetricProjection.firmNonexpansiveness_inequality := IsMetricProjection.firmlyNonexpansive

@[deprecated (since := "2026-12-13")]
alias IsMetricProjection.norm_sub_sq_le_inner :=
  OptimizationDynamics.IsMetricProjection.firmlyNonexpansive

end OptimizationDynamics
