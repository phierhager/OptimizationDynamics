/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Prox.Basic
public import Mathlib.Geometry.Convex.Cone.Dual
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.VI.Gap

/-!
# Normal-cone characterizations of variational inequalities

The *normal cone* of a set `s` in a real normed space `E` at a point `x` is the set of continuous
linear functionals that are nonpositive on `s - x`:
`normalCone s x = {f : StrongDual ℝ E | ∀ u ∈ s, f (u - x) ≤ 0}`.
It is the polar cone of `s - x`, equivalently the dual cone (`PointedCone.dual`) of `x - s` for
the evaluation pairing (`normalCone_eq_dual`). In a real inner product space, the normal vectors
`n` are recovered through `innerSL ℝ n` (`innerSL_mem_normalCone_iff`).

## Main definitions

* `normalCone s x`: the normal cone of `s` at `x`, a closed convex cone in `StrongDual ℝ E`.

## Main results

* `isVISolution_iff_neg_mem_normalCone`: `x` solves the variational inequality of `F` on `s` if
  and only if `x ∈ s` and `-F x ∈ normalCone s x`, i.e. `0 ∈ F x + N_s(x)`.
* `normalCone_eq_zero_of_mem_interior`: at interior points the normal cone is `{0}`; in
  particular `normalCone univ x = {0}`.
* `sub_apply_sub_nonneg_of_mem_normalCone`: the normal cone operator is monotone on `s`.
* `isVISolution_univ_iff`, `isVISolution_image_iff`: without constraints VI solutions are zeros;
  VI solutions are invariant under continuous linear changes of coordinates.
* `eq_smul_of_innerSL_mem_normalCone_closedBall`: normal vectors of a centred ball are
  nonnegative multiples of the point.
* `ProxOracle.firstOrderOptimal_iff_neg_mem_normalCone`: the first-order optimality condition of
  a prox step is a normal-cone inclusion.
* `gapLE_of_mem_normalCone`: a normal vector `n` at `y` bounds the gap at `y` by
  `(R / η) ‖η F y + n‖` on a set of diameter `R`.

## Implementation notes

The normal cone is defined at *every* point `x`, without requiring `x ∈ s`: it is the polar cone
of `s - x`, so that it is always a closed convex cone. The convention of convex analysis that
`N_s(x) = ∅` for `x ∉ s` is recovered by adding the hypothesis `x ∈ s` (as in
`isVISolution_iff_neg_mem_normalCone`). Lemmas whose content depends on the convention (such as
monotonicity of the normal cone operator) carry this hypothesis explicitly.

## References

* [kinderlehrer2000], for variational inequalities.
* [bauschke2017], for normal cones in Hilbert spaces.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics.VI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The *normal cone* of `s` at `x`: the continuous linear functionals `f` with `f (u - x) ≤ 0`
for all `u ∈ s`. This is the polar cone of `s - x`; no membership `x ∈ s` is required (see the
implementation notes of this file). -/
def normalCone (s : Set E) (x : E) : Set (StrongDual ℝ E) :=
  {f | ∀ ⦃u⦄, u ∈ s → f (u - x) ≤ 0}

variable {s t : Set E} {x y u : E} {f f' : StrongDual ℝ E}

@[simp]
theorem mem_normalCone : f ∈ normalCone s x ↔ ∀ ⦃u⦄, u ∈ s → f (u - x) ≤ 0 := Iff.rfl

/-- The normal cone of `s` at `x` is the dual cone of `x - s` with respect to the evaluation
pairing between `E` and its continuous dual. -/
theorem normalCone_eq_dual :
    normalCone s x = (PointedCone.dual (topDualPairing ℝ E).flip ((x - ·) '' s) : Set _) := by
  ext f
  simp only [mem_normalCone, SetLike.mem_coe, PointedCone.mem_dual, forall_mem_image,
    LinearMap.flip_apply, topDualPairing_apply]
  refine forall₂_congr fun u _ ↦ ?_
  rw [← neg_sub, map_neg, neg_nonpos]

theorem zero_mem_normalCone : (0 : StrongDual ℝ E) ∈ normalCone s x := fun _ _ ↦ le_rfl

theorem add_mem_normalCone (hf : f ∈ normalCone s x) (hf' : f' ∈ normalCone s x) :
    f + f' ∈ normalCone s x := fun u hu ↦ by
  simpa using add_nonpos (hf hu) (hf' hu)

theorem smul_mem_normalCone (hf : f ∈ normalCone s x) {c : ℝ} (hc : 0 ≤ c) :
    c • f ∈ normalCone s x := fun u hu ↦ by
  simpa using mul_nonpos_of_nonneg_of_nonpos hc (hf hu)

theorem convex_normalCone : Convex ℝ (normalCone s x) := by
  intro f hf f' hf' a b ha hb _
  exact add_mem_normalCone (smul_mem_normalCone hf ha) (smul_mem_normalCone hf' hb)

theorem isClosed_normalCone : IsClosed (normalCone s x) := by
  have : normalCone s x = ⋂ u ∈ s, {f : StrongDual ℝ E | f (u - x) ≤ 0} := by
    ext f
    simp
  rw [this]
  exact isClosed_biInter fun u _ ↦
    isClosed_le ((ContinuousLinearMap.apply ℝ ℝ (u - x)).continuous) continuous_const

/-- The normal cone is antitone in the set. -/
theorem normalCone_anti (hst : s ⊆ t) : normalCone t x ⊆ normalCone s x :=
  fun _ hf _ hu ↦ hf (hst hu)

@[simp]
theorem normalCone_empty : normalCone (∅ : Set E) x = univ := by
  ext f
  simp

/-- At an interior point of `s` the normal cone is `{0}`. -/
theorem normalCone_eq_zero_of_mem_interior (hx : x ∈ interior s) :
    normalCone s x = {0} := by
  refine Subset.antisymm (fun f hf ↦ ?_) (by simp)
  rw [mem_singleton_iff]
  ext v
  rw [zero_apply]
  have hev : ∀ w : E, ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), f (t • w) ≤ 0 := by
    intro w
    have hcont : Filter.Tendsto (fun t : ℝ ↦ x + t • w) (nhds 0) (nhds x) := by
      have h : Continuous fun t : ℝ ↦ x + t • w := by fun_prop
      simpa using h.tendsto 0
    have hmem : ∀ᶠ t : ℝ in nhds 0, x + t • w ∈ s :=
      hcont (mem_interior_iff_mem_nhds.mp hx)
    filter_upwards [nhdsWithin_le_nhds hmem] with t ht
    simpa using hf ht
  have hpos : ∀ w : E, f w ≤ 0 := by
    intro w
    obtain ⟨t, ht, htpos⟩ := ((hev w).and self_mem_nhdsWithin).exists
    rw [map_smul, smul_eq_mul] at ht
    exact nonpos_of_mul_nonpos_right ht htpos
  refine le_antisymm (hpos v) ?_
  simpa using hpos (-v)

@[simp]
theorem normalCone_univ : normalCone (univ : Set E) x = {0} :=
  normalCone_eq_zero_of_mem_interior (by simp)

/-- The normal cone operator is monotone on `s`: if `f ∈ N_s(x)` and `f' ∈ N_s(y)` with
`x y ∈ s`, then `0 ≤ (f - f') (x - y)`. -/
theorem sub_apply_sub_nonneg_of_mem_normalCone (hx : x ∈ s) (hy : y ∈ s)
    (hf : f ∈ normalCone s x) (hf' : f' ∈ normalCone s y) : 0 ≤ (f - f') (x - y) := by
  have h1 := hf hy
  have h2 := hf' hx
  have hxy : f (y - x) = -f (x - y) := by rw [← map_neg, neg_sub]
  rw [sub_apply]
  linarith

/-! ### Variational inequalities as normal-cone inclusions -/

section Solution

variable {F : E → StrongDual ℝ E}

/-- **Variational inequalities are normal-cone inclusions.** `x` solves the variational
inequality of `F` on `s` if and only if `x ∈ s` and `-F x ∈ N_s(x)`, i.e. `0 ∈ F x + N_s(x)`. -/
@[main_result, folklore]
theorem isVISolution_iff_neg_mem_normalCone :
    IsVISolution F s x ↔ x ∈ s ∧ -F x ∈ normalCone s x := by
  simp [IsVISolution, normalCone]

theorem IsVISolution.neg_mem_normalCone (h : IsVISolution F s x) : -F x ∈ normalCone s x :=
  (isVISolution_iff_neg_mem_normalCone.mp h).2

/-- `x` solves the variational inequality of `F` on `s` if and only if `x ∈ s` and `F x + n = 0`
for some `n ∈ N_s(x)`: the zero of the operator `F + N_s` (the source of the name *variational
inclusion*). -/
theorem isVISolution_iff_exists_add_eq_zero :
    IsVISolution F s x ↔ x ∈ s ∧ ∃ n ∈ normalCone s x, F x + n = 0 := by
  rw [isVISolution_iff_neg_mem_normalCone]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨_, h, add_neg_cancel _⟩, ?_⟩
  rintro ⟨n, hn, h⟩
  rwa [← eq_neg_of_add_eq_zero_right h]

/-- Without constraints, the solutions of the variational inequality are the zeros of `F`. -/
theorem isVISolution_univ_iff : IsVISolution F univ x ↔ F x = 0 := by
  simp [isVISolution_iff_neg_mem_normalCone]

/-- **Gap bound from a normal vector.** If `n` is normal to `s` at `y`, `s` has diameter at most
`R` and `η > 0`, then the gap of `F` over `s` at `y` is at most `(R / η) ‖η F y + n‖`. -/
theorem gapLE_of_mem_normalCone {F : E → StrongDual ℝ E} {s : Set E}
    {η R : ℝ} {y : E} {n : StrongDual ℝ E} (hη : 0 < η)
    (hdiam : ∀ ⦃u⦄, u ∈ s → ∀ ⦃w⦄, w ∈ s → ‖u - w‖ ≤ R) (hy : y ∈ s) (hn : n ∈ normalCone s y) :
    GapLE F s y (R / η * ‖η • F y + n‖) := by
  rw [gapLE_iff_forall_neg_le]
  intro u hu
  have hnu := hn hu
  have hev : (η • F y + n) (u - y) ≥ -(‖η • F y + n‖ * R) := by
    have h1 := neg_abs_le ((η • F y + n) (u - y))
    have h2 : |(η • F y + n) (u - y)| ≤ ‖η • F y + n‖ * R :=
      ((η • F y + n).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hdiam hu hy) (norm_nonneg _))
    linarith
  simp only [add_apply, smul_apply, smul_eq_mul] at hev
  rw [div_mul_eq_mul_div, neg_le, le_div_iff₀ hη]
  linarith

end Solution

/-! ### Transport along continuous linear equivalences -/

section Transport

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The normal cone of an image under a continuous linear equivalence `e` is the pullback of the
normal cone: `f ∈ N_{e s}(e x)` if and only if `f ∘ e ∈ N_s(x)`. -/
theorem mem_normalCone_image_iff (e : E ≃L[ℝ] E') {f : StrongDual ℝ E'} :
    f ∈ normalCone (e '' s) (e x) ↔ f.comp (e : E →L[ℝ] E') ∈ normalCone s x := by
  simp [normalCone, ← map_sub]

/-- Variational inequalities are invariant under continuous linear changes of coordinates: `x`
solves the variational inequality of `F` on `s` if and only if `e x` solves that of the
transported operator `y ↦ F (e⁻¹ y) ∘ e⁻¹` on `e '' s`. -/
theorem isVISolution_image_iff (e : E ≃L[ℝ] E') {F : E → StrongDual ℝ E} :
    IsVISolution (fun y ↦ (F (e.symm y)).comp (e.symm : E' →L[ℝ] E)) (e '' s) (e x) ↔
      IsVISolution F s x := by
  simp [IsVISolution, ← map_sub, e.injective.mem_set_image]

end Transport

/-! ### Inner product spaces -/

section InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {s : Set H} {x n : H}

/-- In an inner product space, `n` is a normal vector of `s` at `x` if and only if
`⟪n, u - x⟫ ≤ 0` for all `u ∈ s`. -/
theorem innerSL_mem_normalCone_iff :
    innerSL ℝ n ∈ normalCone s x ↔ ∀ ⦃u⦄, u ∈ s → ⟪n, u - x⟫_ℝ ≤ 0 := by
  simp only [mem_normalCone, innerSL_apply_apply]

/-- The inner-product form of `isVISolution_iff_neg_mem_normalCone`: for `T : H → H`, `x` solves
the variational inequality of `T` on `s` if and only if `x ∈ s` and `-T x` is a normal vector of
`s` at `x`. -/
theorem isVISolution_innerSL_iff_neg_mem_normalCone {T : H → H} :
    IsVISolution (fun z ↦ innerSL ℝ (T z)) s x ↔ x ∈ s ∧ innerSL ℝ (-T x) ∈ normalCone s x := by
  rw [isVISolution_iff_neg_mem_normalCone, map_neg]

/-- The normal cone of a closed ball centred at the origin at a point `z` of the ball consists of
nonnegative multiples of `z`: every normal vector `n` equals `(‖n‖ / r) • z`. -/
theorem eq_smul_of_innerSL_mem_normalCone_closedBall {r : ℝ} (hr : 0 < r)
    (hz : x ∈ Metric.closedBall (0 : H) r)
    (hn : innerSL ℝ n ∈ normalCone (Metric.closedBall (0 : H) r) x) :
    n = (‖n‖ / r) • x := by
  rw [mem_closedBall_zero_iff] at hz
  rcases eq_or_ne n 0 with rfl | h0
  · simp
  have hnpos : 0 < ‖n‖ := norm_pos_iff.2 h0
  have hu : (r / ‖n‖) • n ∈ Metric.closedBall (0 : H) r := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hnpos.ne']
  have h1 := innerSL_mem_normalCone_iff.mp hn hu
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
  have h2 : r * ‖n‖ ≤ ⟪n, x⟫_ℝ := by
    have : r / ‖n‖ * ‖n‖ ^ 2 = r * ‖n‖ := by field_simp
    linarith
  have h3 := real_inner_le_norm n x
  have h4 : ‖n - (‖n‖ / r) • x‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hzz : ‖x‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg x]
    have key : (‖n‖ / r * ‖x‖) ^ 2 ≤ ‖n‖ ^ 2 := by
      rw [mul_pow, div_pow]
      calc ‖n‖ ^ 2 / r ^ 2 * ‖x‖ ^ 2 ≤ ‖n‖ ^ 2 / r ^ 2 * r ^ 2 := by gcongr
        _ = ‖n‖ ^ 2 := by field_simp
    have hinner : ‖n‖ ^ 2 ≤ ‖n‖ / r * ⟪n, x⟫_ℝ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      nlinarith
    nlinarith
  have h5 : ‖n - (‖n‖ / r) • x‖ = 0 := by nlinarith [norm_nonneg (n - (‖n‖ / r) • x)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h5)

end InnerProductSpace

end OptimizationDynamics.VI

namespace OptimizationDynamics

export VI (normalCone mem_normalCone normalCone_eq_dual zero_mem_normalCone add_mem_normalCone
  smul_mem_normalCone convex_normalCone isClosed_normalCone normalCone_anti normalCone_empty
  normalCone_eq_zero_of_mem_interior normalCone_univ sub_apply_sub_nonneg_of_mem_normalCone
  isVISolution_iff_neg_mem_normalCone isVISolution_iff_exists_add_eq_zero isVISolution_univ_iff
  gapLE_of_mem_normalCone mem_normalCone_image_iff isVISolution_image_iff
  innerSL_mem_normalCone_iff isVISolution_innerSL_iff_neg_mem_normalCone
  eq_smul_of_innerSL_mem_normalCone_closedBall)

namespace IsVISolution
export VI.IsVISolution (neg_mem_normalCone)
end IsVISolution

/-! ### Prox steps -/

namespace ProxOracle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : ProxOracle E)

/-- The first-order optimality condition of a prox oracle says that
`-(g + ψ' (prox x g) - ψ' x)` is normal to the feasible set at the prox step `prox x g`. -/
theorem firstOrderOptimal_iff_neg_mem_normalCone :
    P.FirstOrderOptimal ↔ ∀ ⦃x⦄, x ∈ P.feasible → ∀ g : StrongDual ℝ E,
      -(g + P.regularizer.gradient (P.prox x g) - P.regularizer.gradient x) ∈
        normalCone P.feasible (P.prox x g) := by
  simp only [FirstOrderOptimal, mem_normalCone, neg_apply, neg_nonpos]

theorem FirstOrderOptimal.neg_mem_normalCone {P : ProxOracle E} (hP : P.FirstOrderOptimal)
    {x : E} (hx : x ∈ P.feasible) (g : StrongDual ℝ E) :
    -(g + P.regularizer.gradient (P.prox x g) - P.regularizer.gradient x) ∈
      normalCone P.feasible (P.prox x g) :=
  (firstOrderOptimal_iff_neg_mem_normalCone P).mp hP hx g

end ProxOracle

alias stampacchiaVI_iff_normalConeInclusion :=
  VI.isVISolution_iff_neg_mem_normalCone

end OptimizationDynamics
