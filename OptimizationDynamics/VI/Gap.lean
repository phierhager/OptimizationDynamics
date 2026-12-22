/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.VI.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Gap functions of variational inequalities

For an operator `F : E → StrongDual ℝ E`, a *test set* `K ⊆ E` and a point `x`, the
*gap function* and the *Minty (dual) gap function* are

* `gap(x) = sup_{y ∈ K} F x (x - y)`,
* `mintyGap(x) = sup_{y ∈ K} F y (x - y)`.

Taking `K` bounded (a *localized* or *restricted* gap) keeps the gap finite on unbounded feasible
sets, and the Minty gap too when `F` is bounded on `K`. We work with the bounds `gap(x) ≤ r` and
`mintyGap(x) ≤ r` as predicates, which avoids extended-real suprema. On the feasible set itself,
a gap bound `ε` is an `ε`-approximate solution of the variational inequality, and a Minty gap
bound `0` is a Minty solution.

## Main definitions

* `GapLE F K x r`: `F x (x - y) ≤ r` for all `y ∈ K`.
* `MintyGapLE F K x r`: `F y (x - y) ≤ r` for all `y ∈ K`.

## Main results

* `isApproxVISolution_iff_gapLE`, `isMintySolution_iff_mintyGapLE_zero`: the relation to
  (approximate) solutions.
* `GapLE.mintyGapLE`: for monotone operators, gap bounds are Minty gap bounds.
* `MintyGapLE.add_mul_norm_sub`: the Minty gap is Lipschitz in `x` with constant
  `sup_{y ∈ K} ‖F y‖`; in particular it is at most `M ‖x - z‖` at every point `x`, for a Minty
  solution `z` on `s ⊇ K`.
* `MintyGapLE.of_tendsto_toWeakSpace`: Minty gap bounds pass to weak limits.
* `GapLE.of_lipschitzOnWith`: transfer of a gap bound to a nearby point, for `F` Lipschitz on a
  set of bounded diameter.
-/

@[expose] public section

open Filter Topology

namespace OptimizationDynamics.VI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The gap function of `F` over the test set `K` is at most `r` at `x`:
`F x (x - y) ≤ r` for all `y ∈ K`. -/
def GapLE (F : E → StrongDual ℝ E) (K : Set E) (x : E) (r : ℝ) : Prop :=
  ∀ ⦃y⦄, y ∈ K → F x (x - y) ≤ r

/-- The Minty (dual) gap function of `F` over the test set `K` is at most `r` at `x`:
`F y (x - y) ≤ r` for all `y ∈ K`. -/
def MintyGapLE (F : E → StrongDual ℝ E) (K : Set E) (x : E) (r : ℝ) : Prop :=
  ∀ ⦃y⦄, y ∈ K → F y (x - y) ≤ r

variable {F : E → StrongDual ℝ E} {s K K' : Set E} {x z : E} {r r' ε M : ℝ}

/-! ### Monotonicity in the bound and the test set -/

theorem GapLE.mono_bound (h : GapLE F K x r) (hr : r ≤ r') : GapLE F K x r' :=
  fun _ hy ↦ (h hy).trans hr

theorem GapLE.mono_set (h : GapLE F K x r) (hK : K' ⊆ K) : GapLE F K' x r :=
  fun _ hy ↦ h (hK hy)

theorem MintyGapLE.mono_bound (h : MintyGapLE F K x r) (hr : r ≤ r') : MintyGapLE F K x r' :=
  fun _ hy ↦ (h hy).trans hr

theorem MintyGapLE.mono_set (h : MintyGapLE F K x r) (hK : K' ⊆ K) : MintyGapLE F K' x r :=
  fun _ hy ↦ h (hK hy)

/-! ### Relation to solutions -/

theorem gapLE_iff_forall_neg_le : GapLE F K x r ↔ ∀ ⦃y⦄, y ∈ K → -r ≤ F x (y - x) := by
  refine forall₂_congr fun y _ ↦ ?_
  rw [← neg_sub, map_neg, neg_le]

theorem mintyGapLE_iff_forall_neg_le :
    MintyGapLE F K x r ↔ ∀ ⦃y⦄, y ∈ K → -r ≤ F y (y - x) := by
  refine forall₂_congr fun y _ ↦ ?_
  rw [← neg_sub, map_neg, neg_le]

/-- An `ε`-approximate solution of the variational inequality is a feasible point at which the
gap over the feasible set is at most `ε`. -/
theorem isApproxVISolution_iff_gapLE :
    IsApproxVISolution ε F s x ↔ x ∈ s ∧ GapLE F s x ε := by
  rw [gapLE_iff_forall_neg_le]
  rfl

theorem isVISolution_iff_gapLE_zero : IsVISolution F s x ↔ x ∈ s ∧ GapLE F s x 0 := by
  rw [← isApproxVISolution_zero_iff, isApproxVISolution_iff_gapLE]

theorem isMintySolution_iff_mintyGapLE_zero :
    IsMintySolution F s x ↔ x ∈ s ∧ MintyGapLE F s x 0 := by
  rw [mintyGapLE_iff_forall_neg_le, neg_zero]
  rfl

theorem IsMintySolution.mintyGapLE_zero (h : IsMintySolution F s x) : MintyGapLE F s x 0 :=
  (isMintySolution_iff_mintyGapLE_zero.mp h).2

/-- For an operator monotone on `s`, a gap bound at `x ∈ s` over a test set `K ⊆ s` is also a
Minty gap bound. -/
theorem GapLE.mintyGapLE (hF : IsMonotoneOn F s) (hx : x ∈ s) (hK : K ⊆ s) (h : GapLE F K x r) :
    MintyGapLE F K x r := by
  intro y hy
  have hm := hF (hK hy) hx
  have hg := h hy
  rw [← neg_sub x y, map_neg] at hm
  simp only [sub_apply] at hm
  linarith

/-- For an operator monotone on `s`, an `ε`-approximate solution of the variational inequality has
Minty gap at most `ε` over `s`. -/
theorem IsApproxVISolution.mintyGapLE (hF : IsMonotoneOn F s) (h : IsApproxVISolution ε F s x) :
    MintyGapLE F s x ε :=
  (isApproxVISolution_iff_gapLE.mp h).2.mintyGapLE hF h.1 subset_rfl

/-- The Minty gap is Lipschitz in the point, with constant a bound `M` on the dual norm of `F`
over the test set: a Minty gap bound `r` at `z` gives the bound `r + M ‖x - z‖` at `x`. With
`r = 0` and `z` a Minty solution, the Minty gap at `x` is at most `M ‖x - z‖`. -/
theorem MintyGapLE.add_mul_norm_sub (hz : MintyGapLE F K z r) (hM : ∀ y ∈ K, ‖F y‖ ≤ M) (x : E) :
    MintyGapLE F K x (r + M * ‖x - z‖) := by
  intro y hy
  have hsplit : F y (x - y) = F y (x - z) + F y (z - y) := by
    rw [← map_add, sub_add_sub_cancel]
  have hle : F y (x - z) ≤ M * ‖x - z‖ :=
    (le_abs_self _).trans ((F y).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right (hM y hy) (norm_nonneg _)))
  rw [hsplit]
  linarith [hz hy]

/-- Minty gap bounds pass to weak limits: if `MintyGapLE F K (x i) (r i)` eventually, `x i`
converges weakly to `a` and `r i` converges to `r₀`, then `MintyGapLE F K a r₀`. The Minty gap is
a supremum of weakly continuous affine functions of the point. -/
theorem MintyGapLE.of_tendsto_toWeakSpace {ι : Type*} {l : Filter ι} [l.NeBot] {x : ι → E}
    {a : E} {r : ι → ℝ} {r₀ : ℝ} (h : ∀ᶠ i in l, MintyGapLE F K (x i) (r i))
    (hx : Tendsto (fun i ↦ toWeakSpace ℝ E (x i)) l (𝓝 (toWeakSpace ℝ E a)))
    (hr : Tendsto r l (𝓝 r₀)) : MintyGapLE F K a r₀ := by
  intro y hy
  have hlim : Tendsto (fun i ↦ F y (x i - y)) l (𝓝 (F y (a - y))) := by
    simpa only [map_sub] using (tendsto_toWeakSpace_iff.mp hx (F y)).sub_const (F y y)
  exact le_of_tendsto_of_tendsto hlim hr (h.mono fun i hi ↦ hi hy)

open scoped NNReal in
/-- **Transfer of gap bounds to a nearby point.** If `F` is `L`-Lipschitz on `s`, `s` has
diameter at most `R`, `‖F z‖ ≤ M` and the gap over `s` at `z ∈ s` is at most `ε`, then the gap
at `x ∈ s` is at most `ε + (L R + M) ‖z - x‖`. -/
theorem GapLE.of_lipschitzOnWith {F : E → StrongDual ℝ E} {s : Set E}
    {L : ℝ≥0} {M R ε : ℝ} {x z : E} (hz : GapLE F s z ε)
    (hF : LipschitzOnWith L F s) (hdiam : ∀ ⦃u⦄, u ∈ s → ∀ ⦃w⦄, w ∈ s → ‖u - w‖ ≤ R)
    (hM : ‖F z‖ ≤ M) (hxs : x ∈ s) (hzs : z ∈ s) :
    GapLE F s x (ε + (L * R + M) * ‖z - x‖) := by
  intro u hu
  have hsplit : F x (x - u) = F z (z - u) + (F x - F z) (x - u) + F z (x - z) := by
    simp only [sub_apply, map_sub]
    ring
  have h1 : (F x - F z) (x - u) ≤ L * ‖z - x‖ * R := by
    calc (F x - F z) (x - u) ≤ ‖F x - F z‖ * ‖x - u‖ :=
          (le_abs_self _).trans ((F x - F z).le_opNorm _)
      _ ≤ (L * ‖x - z‖) * R := by
          gcongr
          · exact hF.norm_sub_le hxs hzs
          · exact hdiam hxs hu
      _ = L * ‖z - x‖ * R := by rw [norm_sub_rev]
  have h2 : F z (x - z) ≤ M * ‖z - x‖ := by
    calc F z (x - z) ≤ ‖F z‖ * ‖x - z‖ := (le_abs_self _).trans ((F z).le_opNorm _)
      _ ≤ M * ‖z - x‖ := by rw [norm_sub_rev]; gcongr
  rw [hsplit]
  nlinarith [hz hu]

end OptimizationDynamics.VI

namespace OptimizationDynamics

export VI (GapLE MintyGapLE gapLE_iff_forall_neg_le mintyGapLE_iff_forall_neg_le
  isApproxVISolution_iff_gapLE isVISolution_iff_gapLE_zero isMintySolution_iff_mintyGapLE_zero)

namespace GapLE
export VI.GapLE (mono_bound mono_set mintyGapLE of_lipschitzOnWith)
end GapLE

namespace MintyGapLE
export VI.MintyGapLE (mono_bound mono_set add_mul_norm_sub of_tendsto_toWeakSpace)
end MintyGapLE

namespace IsMintySolution
export VI.IsMintySolution (mintyGapLE_zero)
end IsMintySolution

namespace IsApproxVISolution
export VI.IsApproxVISolution (mintyGapLE)
end IsApproxVISolution

end OptimizationDynamics
