/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import OptimizationDynamics.VI.NaturalResidual
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Prox.CalmnessAndErrorBounds

/-!
# Error bounds for variational inequalities

This module establishes global, local, Hölder/monotone growth, weak-sharp, and Luo–Tseng
polyhedral error bounds for variational inequalities on real normed and Hilbert spaces:

* **Natural-residual error bounds**:
  - `IsVISolution.norm_sub_le_naturalResidual_of_stronglyMonotone`: for a `μ`-strongly monotone,
    `L`-Lipschitz operator on a real Hilbert space, `‖x - z‖ ≤ (1 + (1 + γ L) / (γ μ)) * r(x)`
    for every `x : H` (including infeasible points).
  - `gapLE_of_naturalResidual`: localized gap bound on `s ∩ closedBall x R` in terms of
    `naturalResidual P T γ x`.
* **Weak / Hölder / monotone growth error bounds (`dist(x, S) ≤ c · r(x)^γ`)**:
  - `HasGapGrowthOn F s S c p`: `c * (infDist x S) ^ p ≤ r` whenever `GapLE F s x r`.
  - `HasGapGrowthOn.infDist_le_rpow`: implies `infDist x S ≤ (r / c) ^ (1 / p)`.
  - `hasGapGrowthOn_of_isStronglyMonotoneOn`: quadratic growth (`p = 2`) under strong
    monotonicity.
  - `hasGapGrowthOn_of_weakSharp`: linear growth (`p = 1`) for weak-sharp monotone VIs.
  - `infDist_le_naturalResidual_rpow_of_hasGapGrowthOn`: Hölder natural-residual error bound
    `infDist (P (x - γ • T x)) S ≤ C * (naturalResidual P T γ x) ^ (1 / p)`.
* **Luo–Tseng polyhedral error bound (`[luo1993]`)**:
  - For `T x = E.adjoint (G (E x)) + q` on a polyhedral set `s = {x | ∀ i : Fin m, ⟪a i, x⟫ ≤ b i}`
    in an arbitrary (possibly infinite-dimensional) real Hilbert space `H`, with
    `E : H →L[ℝ] EuclideanSpace ℝ (Fin k)` and `G` strongly monotone and Lipschitz (so `T` need
    NOT be strongly monotone when `ker E ≠ 0`!):
    - `luoTseng_solutionSet_eq_polyhedron`: `E x` and `T x` are constant on the solution set `S`,
      and `S` is itself a finite polyhedron.
    - `luoTseng_polyhedral_error_bound_local`: local linear error bound
      `infDist (P (x - γ • T x)) S ≤ C * naturalResidual P T γ x` for all `x` with
      `infDist (P (x - γ • T x)) S ≤ R` and `naturalResidual P T γ x ≤ r₀`, proved via
      `ConvexAnalysis.hoffman_linear_inequality_error_bound`.
    - `luoTseng_polyhedral_error_bound_global_of_bounded`: global linear error bound when `s` is
      bounded.

## References

* [luo1993] for error bounds for variational inequalities with composite affine structure.
* [hoffman1952] for error bounds of finite linear inequality systems.
* [facchinei2004] for natural-residual, gap, weak-sharp, and polyhedral VI error bounds.
-/

@[expose] public section

open Filter Metric Set Finset
open scoped InnerProductSpace NNReal

namespace OptimizationDynamics.VI

/-! ### Natural-residual error bound under strong monotonicity -/

section HilbertResidual

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Projection inequality for the natural-residual iterate `x⁺ = P (x - γ • T x)`: for every
`y ∈ s`, `⟪T x, x⁺ - y⟫ ≤ γ⁻¹ * ⟪x - x⁺, x⁺ - y⟫`. -/
theorem inner_le_inv_step_of_naturalResidual {P T : H → H} {s : Set H} {γ : ℝ} {x y : H}
    (hP : IsMetricProjection s P) (hγ : 0 < γ) (hy : y ∈ s) :
    ⟪T x, P (x - γ • T x) - y⟫_ℝ ≤ γ⁻¹ * ⟪x - P (x - γ • T x), P (x - γ • T x) - y⟫_ℝ := by
  set x' : H := P (x - γ • T x)
  have hproj : ⟪(x - γ • T x) - x', y - x'⟫_ℝ ≤ 0 := (hP.apply_eq_iff.mp rfl).2 hy
  have hneg : 0 ≤ ⟪x - γ • T x - x', x' - y⟫_ℝ := by
    rw [← neg_sub y x', inner_neg_right]; linarith
  have hsplit : x - γ • T x - x' = (x - x') - γ • T x := by abel
  rw [hsplit, inner_sub_left, real_inner_smul_left] at hneg
  rw [inv_mul_eq_div, le_div_iff₀ hγ]
  linarith

/-- **Global natural-residual error bound under strong monotonicity** (`[facchinei2004]`): on any
real Hilbert space, if `T` is `μ`-strongly monotone (`μ > 0`) and `L`-Lipschitz, `P` is a metric
projection onto `s`, `γ > 0`, and `z` solves `VI(T, s)`, then for every `x : H`:
- `‖P (x - γ • T x) - z‖ ≤ ((1 + γ * L) / (γ * μ)) * naturalResidual P T γ x`, and
- `‖x - z‖ ≤ (1 + (1 + γ * L) / (γ * μ)) * naturalResidual P T γ x`. -/
@[main_result, cite facchinei2004 "Error bound via natural residual under strong monotonicity"
  (relation := generalizes)]
theorem IsVISolution.norm_sub_le_naturalResidual_of_stronglyMonotone
    {P T : H → H} {s : Set H} {x z : H} {μ γ : ℝ} {L : ℝ≥0}
    (hP : IsMetricProjection s P) (hγ : 0 < γ) (hμ : 0 < μ)
    (hz : IsVISolution (fun u ↦ innerSL ℝ (T u)) s z)
    (hstrong : IsStronglyMonotoneOn μ (fun u ↦ innerSL ℝ (T u)) s)
    (hL : LipschitzWith L T) :
    ‖P (x - γ • T x) - z‖ ≤ ((1 + γ * (L : ℝ)) / (γ * μ)) * naturalResidual P T γ x ∧
    ‖x - z‖ ≤ (1 + (1 + γ * (L : ℝ)) / (γ * μ)) * naturalResidual P T γ x := by
  set x' : H := P (x - γ • T x)
  have hx's : x' ∈ s := hP.mem (x - γ • T x)
  have h1 : ‖x' - z‖ ≤ ((1 + γ * (L : ℝ)) / (γ * μ)) * naturalResidual P T γ x := by
    by_cases heq : x' = z
    · subst z; simp only [sub_self, norm_zero]
      exact mul_nonneg (by positivity) (naturalResidual_nonneg)
    have hd_pos : 0 < ‖x' - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    have hm := hstrong hx's hz.1
    simp only [sub_apply, innerSL_apply_apply] at hm
    have hvi : 0 ≤ ⟪T z, x' - z⟫_ℝ := by simpa only [innerSL_apply_apply] using hz.2 hx's
    have hproj := inner_le_inv_step_of_naturalResidual (T := T) hP hγ hz.1 (x := x)
    have hlip : ⟪T x' - T x, x' - z⟫_ℝ ≤ (L : ℝ) * ‖x' - x‖ * ‖x' - z‖ := by
      calc ⟪T x' - T x, x' - z⟫_ℝ
          ≤ ‖T x' - T x‖ * ‖x' - z‖ := real_inner_le_norm _ _
        _ ≤ ((L : ℝ) * ‖x' - x‖) * ‖x' - z‖ := by
            gcongr; simpa only [dist_eq_norm] using hL.dist_le_mul x' x
    have hpr_bound : γ⁻¹ * ⟪x - x', x' - z⟫_ℝ ≤ γ⁻¹ * ‖x - x'‖ * ‖x' - z‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (inv_pos.mpr hγ).le
    have hsplit : ⟪T x', x' - z⟫_ℝ = ⟪T x' - T x, x' - z⟫_ℝ + ⟪T x, x' - z⟫_ℝ := by
      rw [inner_sub_left]; ring
    have hmul : μ * ‖x' - z‖ ^ 2 ≤ ((L : ℝ) + γ⁻¹) * ‖x - x'‖ * ‖x' - z‖ := by
      rw [norm_sub_rev x' x] at hlip
      linarith
    have hdiv : μ * ‖x' - z‖ ≤ ((L : ℝ) + γ⁻¹) * ‖x - x'‖ := by nlinarith
    calc ‖x' - z‖ ≤ (((L : ℝ) + γ⁻¹) / μ) * ‖x - x'‖ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hμ]; linarith
      _ = ((1 + γ * (L : ℝ)) / (γ * μ)) * naturalResidual P T γ x := by
          dsimp only [naturalResidual, x']
          field_simp [hγ.ne', hμ.ne']
          ring
  refine ⟨h1, ?_⟩
  calc ‖x - z‖ = ‖(x - x') + (x' - z)‖ := by abel_nf
    _ ≤ ‖x - x'‖ + ‖x' - z‖ := norm_add_le _ _
    _ ≤ naturalResidual P T γ x + ((1 + γ * (L : ℝ)) / (γ * μ)) * naturalResidual P T γ x := by
        have hx'eq : ‖x - x'‖ = naturalResidual P T γ x := rfl
        rw [hx'eq]; linarith
    _ = (1 + (1 + γ * (L : ℝ)) / (γ * μ)) * naturalResidual P T γ x := by ring

/-- Localized gap bound at the projected iterate `x⁺ = P (x - γ • T x)` in terms of the natural
residual: for `L`-Lipschitz `T`, `GapLE (innerSL ℝ ∘ T) (s ∩ closedBall x⁺ R) x⁺
(((L : ℝ) + γ⁻¹) * R * naturalResidual P T γ x)`. -/
theorem gapLE_proj_of_naturalResidual {P T : H → H} {s : Set H} {x : H} {γ R : ℝ} {L : ℝ≥0}
    (hP : IsMetricProjection s P) (hγ : 0 < γ) (hL : LipschitzWith L T) :
    GapLE (fun u ↦ innerSL ℝ (T u)) (s ∩ closedBall (P (x - γ • T x)) R)
      (P (x - γ • T x)) (((L : ℝ) + γ⁻¹) * R * naturalResidual P T γ x) := by
  intro y hy
  set x' : H := P (x - γ • T x)
  have hproj := inner_le_inv_step_of_naturalResidual (T := T) hP hγ hy.1 (x := x)
  have hlip : ⟪T x' - T x, x' - y⟫_ℝ ≤ (L : ℝ) * ‖x' - x‖ * ‖x' - y‖ := by
    calc ⟪T x' - T x, x' - y⟫_ℝ
        ≤ ‖T x' - T x‖ * ‖x' - y‖ := real_inner_le_norm _ _
      _ ≤ ((L : ℝ) * ‖x' - x‖) * ‖x' - y‖ := by
          gcongr; simpa only [dist_eq_norm] using hL.dist_le_mul x' x
  have hpr : γ⁻¹ * ⟪x - x', x' - y⟫_ℝ ≤ γ⁻¹ * ‖x - x'‖ * ‖x' - y‖ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (inv_pos.mpr hγ).le
  have hdist : ‖x' - y‖ ≤ R := by
    have := hy.2
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at this
    exact this
  simp only [innerSL_apply_apply]
  have hsplit : ⟪T x', x' - y⟫_ℝ = ⟪T x' - T x, x' - y⟫_ℝ + ⟪T x, x' - y⟫_ℝ := by
    rw [inner_sub_left]; ring
  rw [norm_sub_rev x' x] at hlip
  have hr_nonneg : 0 ≤ ‖x - x'‖ := norm_nonneg _
  have hsum : ⟪T x', x' - y⟫_ℝ ≤ ((L : ℝ) + γ⁻¹) * ‖x - x'‖ * ‖x' - y‖ := by linarith
  calc ⟪T x', x' - y⟫_ℝ
      ≤ ((L : ℝ) + γ⁻¹) * ‖x - x'‖ * ‖x' - y‖ := hsum
    _ ≤ ((L : ℝ) + γ⁻¹) * ‖x - x'‖ * R := by
        exact mul_le_mul_of_nonneg_left hdist (by positivity)
    _ = ((L : ℝ) + γ⁻¹) * R * naturalResidual P T γ x := by
        dsimp only [naturalResidual, x']; ring

end HilbertResidual

/-! ### Weak / Hölder / monotone growth and weak-sharp VI error bounds -/

section GrowthBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Hölder gap growth condition** of exponent `p` with constant `c`:
whenever `x ∈ s` has gap over `s` at most `r`, `c * (infDist x S) ^ p ≤ r`.
Covers weak-sharp linear growth (`p = 1`), quadratic/strongly monotone growth (`p = 2`),
and arbitrary degenerate polynomial growth (`p > 2`). -/
def HasGapGrowthOn (F : E → StrongDual ℝ E) (s S : Set E) (c p : ℝ) : Prop :=
  ∀ ⦃x : E⦄, x ∈ s → ∀ ⦃r : ℝ⦄, GapLE F s x r → c * (infDist x S) ^ p ≤ r

/-- A Hölder gap growth condition implies the error bound `infDist x S ≤ (r / c) ^ (1 / p)`
(`[facchinei2004]`). -/
@[main_result, cite facchinei2004 "Hölder gap error bound" (relation := generalizes)]
theorem HasGapGrowthOn.infDist_le_rpow {F : E → StrongDual ℝ E} {s S : Set E}
    {c p r : ℝ} {x : E} (hg : HasGapGrowthOn F s S c p)
    (hc : 0 < c) (hp : 0 < p) (hx : x ∈ s) (hr : GapLE F s x r) :
    infDist x S ≤ (r / c) ^ p⁻¹ := by
  have h1 : (infDist x S) ^ p ≤ r / c := by
    rw [le_div_iff₀ hc]
    linarith [hg hx hr]
  have hd : 0 ≤ infDist x S := infDist_nonneg
  calc infDist x S = ((infDist x S) ^ p) ^ p⁻¹ := by
        rw [← Real.rpow_mul hd, mul_inv_cancel₀ hp.ne', Real.rpow_one]
    _ ≤ (r / c) ^ p⁻¹ := Real.rpow_le_rpow (Real.rpow_nonneg hd p) h1 (inv_pos.mpr hp).le

/-- Strong monotonicity yields quadratic gap growth (`p = 2`) with constant `μ`. -/
theorem hasGapGrowthOn_of_isStronglyMonotoneOn {F : E → StrongDual ℝ E} {s : Set E}
    {z : E} {μ : ℝ} (hz : IsVISolution F s z) (hF : IsStronglyMonotoneOn μ F s) :
    HasGapGrowthOn F s {z} μ 2 := by
  intro x hx r hr
  rw [infDist_singleton, dist_eq_norm, Real.rpow_two]
  have hm := hF hx hz.1
  have h1 := hr hz.1
  have h2 := hz.2 hx
  simp only [sub_apply] at hm
  linarith

/-- **Weak-sharp VI condition** with sharpness modulus `α`: for every solution `z ∈ S` and every
feasible `x ∈ s`, `α * infDist x S ≤ F z (x - z)`. -/
def IsWeakSharpVI (F : E → StrongDual ℝ E) (s S : Set E) (α : ℝ) : Prop :=
  ∀ ⦃z : E⦄, z ∈ S → ∀ ⦃x : E⦄, x ∈ s → α * infDist x S ≤ F z (x - z)

/-- A weak-sharp monotone VI satisfies linear gap growth (`p = 1`), hence the sharp error bound
`infDist x S ≤ α⁻¹ * r` (`[facchinei2004]`). -/
@[main_result, cite facchinei2004 "Error bound for weak-sharp monotone VIs"
  (relation := generalizes)]
theorem hasGapGrowthOn_of_weakSharp {F : E → StrongDual ℝ E} {s S : Set E} {α : ℝ}
    (hSne : S.Nonempty) (hSsub : S ⊆ s) (hmono : IsMonotoneOn F s)
    (hws : IsWeakSharpVI F s S α) :
    HasGapGrowthOn F s S α 1 := by
  intro x hx r hr
  rw [Real.rpow_one]
  obtain ⟨z, hz⟩ := hSne
  have h1 := hws hz hx
  have hm := hmono hx (hSsub hz)
  have h2 := hr (hSsub hz)
  simp only [sub_apply] at hm
  linarith

/-- **Hölder natural-residual error bound** (`[facchinei2004]`) from gap growth on a bounded set: if
`s` has diameter at most `R`, `T` is `L`-Lipschitz, and `HasGapGrowthOn (innerSL ℝ ∘ T) s S c p`
holds with `c > 0, p > 0`, then
`infDist (P (x - γ • T x)) S ≤ (((L + γ⁻¹) * R) / c) ^ p⁻¹ * (naturalResidual P T γ x) ^ p⁻¹`. -/
@[main_result, cite facchinei2004 "Hölder natural-residual error bound under gap growth"
  (relation := generalizes)]
theorem infDist_le_naturalResidual_rpow_of_hasGapGrowthOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P T : H → H} {s S : Set H} {x : H} {γ R c p : ℝ} {L : ℝ≥0}
    (hP : IsMetricProjection s P) (hγ : 0 < γ) (hL : LipschitzWith L T)
    (hdiam : ∀ u ∈ s, ∀ v ∈ s, ‖u - v‖ ≤ R)
    (hg : HasGapGrowthOn (fun u ↦ innerSL ℝ (T u)) s S c p)
    (hc : 0 < c) (hp : 0 < p) :
    infDist (P (x - γ • T x)) S ≤
      ((((L : ℝ) + γ⁻¹) * R) / c) ^ p⁻¹ * (naturalResidual P T γ x) ^ p⁻¹ := by
  have hgap : GapLE (fun u ↦ innerSL ℝ (T u)) s (P (x - γ • T x))
      (((L : ℝ) + γ⁻¹) * R * naturalResidual P T γ x) := by
    intro y hy
    have hmem : y ∈ s ∩ closedBall (P (x - γ • T x)) R :=
      ⟨hy, by
        rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
        exact hdiam _ (hP.mem _) _ hy⟩
    exact gapLE_proj_of_naturalResidual hP hγ hL hmem
  have hR_nonneg : 0 ≤ R := by
    have := hdiam (P (x - γ • T x)) (hP.mem _) (P (x - γ • T x)) (hP.mem _)
    simpa only [sub_self, norm_zero] using this
  refine (hg.infDist_le_rpow hc hp (hP.mem _) hgap).trans_eq ?_
  rw [mul_div_right_comm, Real.mul_rpow (by positivity) naturalResidual_nonneg]

end GrowthBounds

/-! ### Luo–Tseng polyhedral error bound (`[luo1993]`) -/

section LuoTseng

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The composite operator `T x = E.adjoint (G (E x)) + q` used in the Luo–Tseng theorem. -/
noncomputable def luoTsengOp {k : ℕ} (E : H →L[ℝ] EuclideanSpace ℝ (Fin k))
    (G : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) (q : H) (x : H) : H :=
  E.adjoint (G (E x)) + q

/-- The polyhedral feasible set `s = {x | ∀ i : Fin m, ⟪a i, x⟫ ≤ b i}`. -/
def polyhedronSet {m : ℕ} (a : Fin m → H) (b : Fin m → ℝ) : Set H :=
  {x | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ b i}

omit [CompleteSpace H] in
theorem convex_polyhedronSet {m : ℕ} (a : Fin m → H) (b : Fin m → ℝ) :
    Convex ℝ (polyhedronSet a b) := by
  intro x hx y hy u v hu hv huv i
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hb : b i = u * b i + v * b i := by rw [← add_mul, huv, one_mul]
  rw [hb]
  nlinarith [hx i, hy i]

omit [CompleteSpace H] in
theorem isClosed_polyhedronSet {m : ℕ} (a : Fin m → H) (b : Fin m → ℝ) :
    IsClosed (polyhedronSet a b) := by
  have : polyhedronSet a b = ⋂ i : Fin m, {x : H | ⟪a i, x⟫_ℝ ≤ b i} := by
    ext x; simp [polyhedronSet]
  rw [this]
  exact isClosed_iInter fun i ↦ isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- **Luo–Tseng solution-set invariance and polyhedrality** (`[luo1993]`, Lemma 2.1):
for `T x = E.adjoint (G (E x)) + q` with `G` `μ_g`-strongly monotone (`μ_g > 0`), the values `E z`
and `T z` are constant across all solutions `z ∈ S`, and `S` is a closed convex polyhedron defined
by finitely many continuous linear inequalities:
`S = {x | (∀ i, ⟪a i, x⟫ ≤ b i) ∧ (∀ j, (E x) j ≤ w* j ∧ -(E x) j ≤ -w* j) ∧ ⟪t*, x⟫ ≤ c*}`. -/
@[main_result, cite luo1993 "Lemma 2.1, Invariance of E x on the solution set"]
theorem luoTseng_solutionSet_eq_polyhedron {m k : ℕ}
    (a : Fin m → H) (b : Fin m → ℝ)
    (E : H →L[ℝ] EuclideanSpace ℝ (Fin k))
    (G : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (q : H) {μ_g : ℝ} (hμ_g : 0 < μ_g)
    (hG : IsStronglyMonotoneOn μ_g (fun w ↦ innerSL ℝ (G w)) univ)
    {z₀ : H} (hz₀ : IsVISolution (fun x ↦ innerSL ℝ (luoTsengOp E G q x)) (polyhedronSet a b) z₀) :
    (∀ z, IsVISolution (fun x ↦ innerSL ℝ (luoTsengOp E G q x)) (polyhedronSet a b) z →
      E z = E z₀ ∧ luoTsengOp E G q z = luoTsengOp E G q z₀) ∧
    {x | IsVISolution (fun u ↦ innerSL ℝ (luoTsengOp E G q u)) (polyhedronSet a b) x} =
      {x | (∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ b i) ∧ E x = E z₀ ∧
        ⟪luoTsengOp E G q z₀, x⟫_ℝ ≤ ⟪luoTsengOp E G q z₀, z₀⟫_ℝ} := by
  have hconst : ∀ z, IsVISolution (fun x ↦ innerSL ℝ (luoTsengOp E G q x)) (polyhedronSet a b) z →
      E z = E z₀ ∧ luoTsengOp E G q z = luoTsengOp E G q z₀ := by
    intro z hz
    have h1 := hz.2 hz₀.1
    have h2 := hz₀.2 hz.1
    simp only [innerSL_apply_apply, luoTsengOp] at h1 h2
    have hdiff : ⟪E.adjoint (G (E z) - G (E z₀)), z - z₀⟫_ℝ ≤ 0 := by
      rw [map_sub, inner_sub_left]
      rw [← neg_sub z z₀, inner_neg_right] at h1
      rw [inner_add_left] at h1 h2
      linarith
    rw [ContinuousLinearMap.adjoint_inner_left] at hdiff
    have hm := hG (mem_univ (E z)) (mem_univ (E z₀))
    simp only [sub_apply, innerSL_apply_apply] at hm
    have hle : μ_g * ‖E z - E z₀‖ ^ 2 ≤ 0 := by
      rw [← inner_sub_left] at hm
      rw [map_sub] at hdiff
      exact hm.trans hdiff
    have hzero : ‖E z - E z₀‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hμ_g
    have hEz : E z = E z₀ := sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp (le_antisymm hzero (sq_nonneg _))))
    exact ⟨hEz, by dsimp only [luoTsengOp]; rw [hEz]⟩
  refine ⟨hconst, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨hEx, _⟩ := hconst x hx
    have h1 := hx.2 hz₀.1
    simp only [innerSL_apply_apply] at h1
    rw [(hconst x hx).2, inner_sub_right] at h1
    exact ⟨hx.1, hEx, by linarith⟩
  · rintro ⟨hxs, hEx, htx⟩
    refine ⟨hxs, fun y hy ↦ ?_⟩
    have hTx : luoTsengOp E G q x = luoTsengOp E G q z₀ := by simp [luoTsengOp, hEx]
    simp only [innerSL_apply_apply, hTx]
    have h0 := hz₀.2 hy
    simp only [innerSL_apply_apply, inner_sub_right] at h0
    rw [inner_sub_right]
    linarith

/-- **Luo–Tseng local polyhedral error bound** (`[luo1993]`, Theorem 2.1):
for `T x = E.adjoint (G (E x)) + q` on a polyhedral domain `s = {x | ∀ i : Fin m, ⟪a i, x⟫ ≤ b i}`
in an arbitrary real Hilbert space `H` (no finite-dimensionality of `H` needed!), with
`E : H →L[ℝ] EuclideanSpace ℝ (Fin k)` and `G` `μ_g`-strongly monotone (`μ_g > 0`) and
`L_g`-Lipschitz, there exist `C > 0` and `r₀ > 0` (depending on any fixed distance bound `R ≥ 0`)
such that for every `x : H` with `infDist (P (x - γ • T x)) S ≤ R` and
`naturalResidual P T γ x ≤ r₀`:
`infDist (P (x - γ • T x)) S ≤ C * naturalResidual P T γ x` and
`infDist x S ≤ (1 + C) * naturalResidual P T γ x`. -/
@[main_result, cite luo1993 "Theorem 2.1, Error bound for composite polyhedral VIs"
  (relation := generalizes)]
theorem luoTseng_polyhedral_error_bound_local {m k : ℕ}
    (a : Fin m → H) (b : Fin m → ℝ)
    (E : H →L[ℝ] EuclideanSpace ℝ (Fin k))
    (G : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (q : H) {μ_g γ R : ℝ} {L_g : ℝ≥0}
    (hμ_g : 0 < μ_g) (hγ : 0 < γ) (hR : 0 ≤ R)
    (hG : IsStronglyMonotoneOn μ_g (fun w ↦ innerSL ℝ (G w)) univ)
    (hLG : LipschitzWith L_g G)
    {P : H → H} (hP : IsMetricProjection (polyhedronSet a b) P)
    {z₀ : H}
    (hz₀ : IsVISolution (fun x ↦ innerSL ℝ (luoTsengOp E G q x)) (polyhedronSet a b) z₀) :
    ∃ C > 0, ∃ r₀ > 0, ∀ x : H,
      infDist (P (x - γ • luoTsengOp E G q x))
        {u | IsVISolution (fun v ↦ innerSL ℝ (luoTsengOp E G q v)) (polyhedronSet a b) u} ≤ R →
      naturalResidual P (luoTsengOp E G q) γ x ≤ r₀ →
      infDist (P (x - γ • luoTsengOp E G q x))
        {u | IsVISolution (fun v ↦ innerSL ℝ (luoTsengOp E G q v)) (polyhedronSet a b) u} ≤
        C * naturalResidual P (luoTsengOp E G q) γ x ∧
      infDist x
        {u | IsVISolution (fun v ↦ innerSL ℝ (luoTsengOp E G q v)) (polyhedronSet a b) u} ≤
        (1 + C) * naturalResidual P (luoTsengOp E G q) γ x := by
  set T : H → H := luoTsengOp E G q
  set s : Set H := polyhedronSet a b
  set S : Set H := {u | IsVISolution (fun v ↦ innerSL ℝ (T v)) s u}
  set w₀ : EuclideanSpace ℝ (Fin k) := E z₀
  set t₀ : H := T z₀
  set c₀ : ℝ := ⟪t₀, z₀⟫_ℝ
  have ⟨hconst, hS_eq⟩ := luoTseng_solutionSet_eq_polyhedron a b E G q hμ_g hG hz₀
  -- Finite linear inequality representation of `S` indexed by `Fin m ⊕ Fin k ⊕ Fin k ⊕ Unit`.
  let func_idx : Fin m ⊕ Fin k ⊕ Fin k ⊕ Unit → StrongDual ℝ H
    | .inl i => innerSL ℝ (a i)
    | .inr (.inl j) => (EuclideanSpace.proj j).comp E
    | .inr (.inr (.inl j)) => -((EuclideanSpace.proj j).comp E)
    | .inr (.inr (.inr ())) => innerSL ℝ t₀
  let rhs_idx : Fin m ⊕ Fin k ⊕ Fin k ⊕ Unit → ℝ
    | .inl i => b i
    | .inr (.inl j) => w₀ j
    | .inr (.inr (.inl j)) => -w₀ j
    | .inr (.inr (.inr ())) => c₀
  let eqv := Fintype.equivFin (Fin m ⊕ Fin k ⊕ Fin k ⊕ Unit)
  let af (idx : Fin (Fintype.card (Fin m ⊕ Fin k ⊕ Fin k ⊕ Unit))) : StrongDual ℝ H :=
    func_idx (eqv.symm idx)
  let bf (idx : Fin (Fintype.card (Fin m ⊕ Fin k ⊕ Fin k ⊕ Unit))) : ℝ :=
    rhs_idx (eqv.symm idx)
  have hS_iff : ∀ u : H, u ∈ S ↔ ∀ idx, af idx u ≤ bf idx := by
    intro u
    change u ∈ {x | IsVISolution (fun v ↦ innerSL ℝ (luoTsengOp E G q v)) (polyhedronSet a b) x} ↔ _
    rw [hS_eq]
    constructor
    · rintro ⟨hus, hEu, htu⟩ idx
      dsimp only [af, bf]
      rcases eqv.symm idx with i | j | j | ⟨⟩
      · simpa only [func_idx, rhs_idx, innerSL_apply_apply] using hus i
      · change (E u).ofLp j ≤ (E z₀).ofLp j
        rw [hEu]
      · change -(E u).ofLp j ≤ -(E z₀).ofLp j
        rw [hEu]
      · simpa only [func_idx, rhs_idx, innerSL_apply_apply] using htu
    · intro h
      refine ⟨fun i ↦ ?_, ?_, ?_⟩
      · have := h (eqv (.inl i))
        simpa only [af, bf, Equiv.symm_apply_apply, func_idx, rhs_idx,
          innerSL_apply_apply] using this
      · ext j
        have h1 : (E u).ofLp j ≤ (E z₀).ofLp j := by
          have := h (eqv (.inr (.inl j)))
          simp only [af, bf, Equiv.symm_apply_apply] at this
          exact this
        have h2 : -(E u).ofLp j ≤ -(E z₀).ofLp j := by
          have := h (eqv (.inr (.inr (.inl j))))
          simp only [af, bf, Equiv.symm_apply_apply] at this
          exact this
        linarith
      · have := h (eqv (.inr (.inr (.inr ()))))
        simpa only [af, bf, Equiv.symm_apply_apply, func_idx, rhs_idx,
          innerSL_apply_apply] using this
  have hS_ne : S.Nonempty := ⟨z₀, hz₀⟩
  obtain ⟨κ, hκ_pos, hhoff⟩ := ConvexAnalysis.hoffman_linear_inequality_error_bound af bf
    ⟨z₀, (hS_iff z₀).mp hz₀⟩
  -- Constants
  have hEadj : ‖E.adjoint‖ = ‖E‖ := LinearIsometryEquiv.norm_map _ E
  set L_T : ℝ := ‖E‖ ^ 2 * (L_g : ℝ)
  set A : ℝ := L_T + γ⁻¹
  set B : ℝ := ‖E‖ * (L_g : ℝ)
  set K : ℝ := 2 * (k : ℝ) + 1
  set D : ℝ := 2 * κ * (K + B * R)
  set C_e : ℝ := D * A / μ_g
  set C : ℝ := D * C_e + 1
  have hA_pos : 0 < A := by positivity
  have hD_pos : 0 < D := by positivity
  have hCe_pos : 0 < C_e := by positivity
  have hC_pos : 0 < C := by positivity
  set r₀ : ℝ := 1 / (2 * κ * A)
  have hr₀_pos : 0 < r₀ := by positivity
  -- `S` is nonempty, closed, and convex in the Hilbert space `H`, so distance to `S` is attained.
  have hS_closed : IsClosed S := by
    change IsClosed
      {x | IsVISolution (fun v ↦ innerSL ℝ (luoTsengOp E G q v)) (polyhedronSet a b) x}
    rw [hS_eq]
    have h1 : IsClosed (polyhedronSet a b) := isClosed_polyhedronSet a b
    have h2 : IsClosed {x : H | E x = E z₀} := isClosed_eq E.continuous continuous_const
    have h3 : IsClosed {x : H | ⟪luoTsengOp E G q z₀, x⟫_ℝ ≤ ⟪luoTsengOp E G q z₀, z₀⟫_ℝ} :=
      isClosed_le (continuous_const.inner continuous_id) continuous_const
    exact h1.inter (h2.inter h3)
  have hS_conv : Convex ℝ S := by
    change Convex ℝ
      {x | IsVISolution (fun v ↦ innerSL ℝ (luoTsengOp E G q v)) (polyhedronSet a b) x}
    rw [hS_eq]
    have hS_conv' : Convex ℝ {x : H | E x = w₀ ∧ ⟪t₀, x⟫_ℝ ≤ c₀} := by
      intro x hx y hy u v hu hv huv
      refine ⟨?_, ?_⟩
      · rw [map_add, map_smul, map_smul, hx.1, hy.1, ← add_smul, huv, one_smul]
      · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        have hc : c₀ = u * c₀ + v * c₀ := by rw [← add_mul, huv, one_mul]
        rw [hc]
        nlinarith [hx.2, hy.2]
    exact (convex_polyhedronSet a b).inter hS_conv'
  have hT_lip : ∀ u v : H, ‖T u - T v‖ ≤ L_T * ‖u - v‖ := fun u v ↦ by
    dsimp only [T, luoTsengOp]
    rw [show E.adjoint (G (E u)) + q - (E.adjoint (G (E v)) + q) = E.adjoint (G (E u) - G (E v))
      by rw [map_sub]; abel]
    calc ‖E.adjoint (G (E u) - G (E v))‖
        ≤ ‖E.adjoint‖ * ‖G (E u) - G (E v)‖ := E.adjoint.le_opNorm _
      _ = ‖E‖ * ‖G (E u) - G (E v)‖ := by rw [hEadj]
      _ ≤ ‖E‖ * ((L_g : ℝ) * ‖E u - E v‖) := by
          gcongr; simpa only [dist_eq_norm] using hLG.dist_le_mul (E u) (E v)
      _ ≤ ‖E‖ * ((L_g : ℝ) * (‖E‖ * ‖u - v‖)) := by
          gcongr; rw [← map_sub]; exact E.le_opNorm _
      _ = L_T * ‖u - v‖ := by dsimp only [L_T]; ring
  refine ⟨C, hC_pos, r₀, hr₀_pos, fun x hxR hxr ↦ ?_⟩
  set x' : H := P (x - γ • T x)
  set r : ℝ := naturalResidual P T γ x
  have hx's : x' ∈ s := hP.mem _
  obtain ⟨z, hzS, hz_norm⟩ :=
    exists_norm_eq_iInf_of_complete_convex hS_ne hS_closed.isComplete hS_conv x'
  have hz_dist : ‖x' - z‖ = infDist x' S := by
    rw [← dist_eq_norm, infDist_eq_iInf]
    simpa only [dist_eq_norm] using hz_norm
  set d : ℝ := infDist x' S
  have hd_nonneg : 0 ≤ d := infDist_nonneg
  set e : ℝ := ‖E x' - w₀‖
  have hd_le_R : d ≤ R := hxR
  have hr_le_r0 : r ≤ r₀ := hxr
  have hEz : E z = w₀ := (hconst z hzS).1
  have hTz : T z = t₀ := (hconst z hzS).2
  -- Step 1: `μ_g * e² ≤ A * r * d`
  have he_sq : μ_g * e ^ 2 ≤ A * r * d := by
    have hm := hG (mem_univ (E x')) (mem_univ w₀)
    simp only [sub_apply, innerSL_apply_apply] at hm
    rw [← inner_sub_left, ← hEz] at hm
    have hinner_eq : ⟪G (E x') - G (E z), E x' - E z⟫_ℝ = ⟪T x' - T z, x' - z⟫_ℝ := by
      rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_left, map_sub]
      dsimp only [T, luoTsengOp]
      rw [show E.adjoint (G (E x')) + q - (E.adjoint (G (E z)) + q) =
        E.adjoint (G (E x')) - E.adjoint (G (E z)) by abel]
    have hvi : 0 ≤ ⟪T z, x' - z⟫_ℝ := by simpa only [innerSL_apply_apply] using hzS.2 hx's
    have hproj := inner_le_inv_step_of_naturalResidual (T := T) hP hγ hzS.1 (x := x)
    have hsplit : ⟪T x', x' - z⟫_ℝ = ⟪T x' - T x, x' - z⟫_ℝ + ⟪T x, x' - z⟫_ℝ := by
      rw [inner_sub_left]; ring
    have hlip1 : ⟪T x' - T x, x' - z⟫_ℝ ≤ L_T * r * d := by
      calc ⟪T x' - T x, x' - z⟫_ℝ
          ≤ ‖T x' - T x‖ * ‖x' - z‖ := real_inner_le_norm _ _
        _ ≤ (L_T * ‖x' - x‖) * d := by
            rw [hz_dist]
            exact mul_le_mul_of_nonneg_right (hT_lip x' x) hd_nonneg
        _ = L_T * r * d := by rw [norm_sub_rev x' x]; rfl
    have hpr1 : γ⁻¹ * ⟪x - x', x' - z⟫_ℝ ≤ γ⁻¹ * r * d := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by
        calc ⟪x - x', x' - z⟫_ℝ ≤ ‖x - x'‖ * ‖x' - z‖ := real_inner_le_norm _ _
          _ = r * d := by rw [hz_dist]; rfl) (inv_pos.mpr hγ).le
    have htz_le : ⟪T x' - T z, x' - z⟫_ℝ ≤ ⟪T x', x' - z⟫_ℝ := by
      rw [inner_sub_left]; linarith
    dsimp only [e, A]
    rw [hEz] at hinner_eq hm
    linarith
  -- Step 2: `max 0 (⟪t₀, x'⟫ - c₀) ≤ B * e * d + A * r * d`
  have ht_viol : max 0 (⟪t₀, x'⟫_ℝ - c₀) ≤ B * e * d + A * r * d := by
    refine max_le (add_nonneg (mul_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) hd_nonneg)
      (mul_nonneg (mul_nonneg hA_pos.le naturalResidual_nonneg) hd_nonneg)) ?_
    have hcz : ⟪t₀, z⟫_ℝ = c₀ := by
      have h1 := hzS.2 hz₀.1
      have h2 := hz₀.2 hzS.1
      simp only [innerSL_apply_apply] at h1 h2
      rw [hTz, inner_sub_right] at h1
      rw [inner_sub_right] at h2
      linarith
    have hsplit : ⟪t₀, x'⟫_ℝ - c₀ =
        ⟪t₀ - T x', x' - z⟫_ℝ + ⟪T x' - T x, x' - z⟫_ℝ + ⟪T x, x' - z⟫_ℝ := by
      rw [← hcz, ← inner_sub_right, inner_sub_left, inner_sub_left]; ring
    have h1 : ⟪t₀ - T x', x' - z⟫_ℝ ≤ B * e * d := by
      have hnorm : ‖t₀ - T x'‖ ≤ B * e := by
        dsimp only [t₀, T, luoTsengOp]
        rw [show E.adjoint (G (E z₀)) + q - (E.adjoint (G (E x')) + q) =
          E.adjoint (G w₀ - G (E x')) by rw [map_sub]; abel]
        calc ‖E.adjoint (G w₀ - G (E x'))‖
            ≤ ‖E.adjoint‖ * ‖G w₀ - G (E x')‖ := E.adjoint.le_opNorm _
          _ = ‖E‖ * ‖G w₀ - G (E x')‖ := by rw [hEadj]
          _ ≤ ‖E‖ * ((L_g : ℝ) * ‖w₀ - E x'‖) := by
              gcongr; simpa only [dist_eq_norm] using hLG.dist_le_mul w₀ (E x')
          _ = B * e := by rw [norm_sub_rev w₀ (E x')]; dsimp only [B, e]; ring
      calc ⟪t₀ - T x', x' - z⟫_ℝ ≤ ‖t₀ - T x'‖ * ‖x' - z‖ := real_inner_le_norm _ _
        _ ≤ (B * e) * d := by
            rw [hz_dist]
            exact mul_le_mul_of_nonneg_right hnorm hd_nonneg
        _ = B * e * d := by ring
    have h2 : ⟪T x' - T x, x' - z⟫_ℝ ≤ L_T * r * d := by
      calc ⟪T x' - T x, x' - z⟫_ℝ ≤ ‖T x' - T x‖ * ‖x' - z‖ := real_inner_le_norm _ _
        _ ≤ (L_T * ‖x' - x‖) * d := by
            rw [hz_dist]
            exact mul_le_mul_of_nonneg_right (hT_lip x' x) hd_nonneg
        _ = L_T * r * d := by rw [norm_sub_rev x' x]; rfl
    have hproj := inner_le_inv_step_of_naturalResidual (T := T) hP hγ hzS.1 (x := x)
    have h3 : ⟪T x, x' - z⟫_ℝ ≤ γ⁻¹ * r * d := by
      refine hproj.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by
        calc ⟪x - x', x' - z⟫_ℝ ≤ ‖x - x'‖ * ‖x' - z‖ := real_inner_le_norm _ _
          _ = r * d := by rw [hz_dist]; rfl) (inv_pos.mpr hγ).le
    rw [hsplit]
    dsimp only [A]
    linarith
  -- Step 3: Hoffman bound gives `d ≤ κ * (K * e + B * e * d + A * r * d)`
  have hhoff_d : d ≤ κ * (K * e + B * e * d + A * r * d) := by
    obtain ⟨u, hu_feas, hu_dist⟩ := hhoff x'
    have huS : u ∈ S := (hS_iff u).mpr hu_feas
    have hd_le : d ≤ ‖x' - u‖ := by
      rw [← dist_eq_norm]; exact infDist_le_dist_of_mem huS
    have hsum_eq : ∑ idx, max 0 (af idx x' - bf idx) =
        ∑ i : Fin m, max 0 (⟪a i, x'⟫_ℝ - b i) +
        ∑ j : Fin k, max 0 ((E x').ofLp j - w₀.ofLp j) +
        ∑ j : Fin k, max 0 (w₀.ofLp j - (E x').ofLp j) +
        max 0 (⟪t₀, x'⟫_ℝ - c₀) := by
      rw [← Equiv.sum_comp eqv (fun idx ↦ max 0 (af idx x' - bf idx))]
      simp only [af, bf, Equiv.symm_apply_apply, Fintype.sum_sum_type, Fintype.sum_unique,
        func_idx, rhs_idx, innerSL_apply_apply, ContinuousLinearMap.comp_apply, neg_apply]
      have hpos : ∀ j : Fin k, (EuclideanSpace.proj j) (E x') = (E x').ofLp j := fun _ ↦ rfl
      simp_rw [hpos]
      have hneg : ∀ j : Fin k, -(E x').ofLp j - -w₀.ofLp j = w₀.ofLp j - (E x').ofLp j :=
        fun _ ↦ by ring
      have hsum_neg : ∑ j : Fin k, max 0 (-((E x').ofLp j) - -w₀.ofLp j) =
          ∑ j : Fin k, max 0 (w₀.ofLp j - (E x').ofLp j) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hneg j]
      rw [hsum_neg]
      ring
    have ha_zero : ∑ i : Fin m, max 0 (⟪a i, x'⟫_ℝ - b i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ max_eq_left (sub_nonpos.mpr (hx's i))
    have he_j : ∀ j : Fin k, |(E x').ofLp j - w₀.ofLp j| ≤ e := fun j ↦ by
      have h := PiLp.norm_apply_le (E x' - w₀) j
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using h
    have hpos_sum : ∑ j : Fin k, max 0 ((E x') j - w₀ j) ≤ (k : ℝ) * e := by
      calc ∑ j : Fin k, max 0 ((E x') j - w₀ j)
          ≤ ∑ _j : Fin k, e := Finset.sum_le_sum fun j _ ↦
            max_le (norm_nonneg _) ((le_abs_self _).trans (he_j j))
        _ = (k : ℝ) * e := by simp
    have hneg_sum : ∑ j : Fin k, max 0 (w₀ j - (E x') j) ≤ (k : ℝ) * e := by
      calc ∑ j : Fin k, max 0 (w₀ j - (E x') j)
          ≤ ∑ _j : Fin k, e := Finset.sum_le_sum fun j _ ↦
            max_le (norm_nonneg _) (by
              have : w₀ j - (E x') j = -((E x') j - w₀ j) := by ring
              rw [this]; exact (neg_le_abs _).trans (he_j j))
        _ = (k : ℝ) * e := by simp
    have hsum_le : ∑ idx, max 0 (af idx x' - bf idx) ≤ K * e + B * e * d + A * r * d := by
      rw [hsum_eq, ha_zero, zero_add]
      have : K * e = (k : ℝ) * e + (k : ℝ) * e + e := by dsimp only [K]; ring
      linarith [norm_nonneg (E x' - w₀)]
    exact hd_le.trans (hu_dist.trans (mul_le_mul_of_nonneg_left hsum_le hκ_pos.le))
  -- Step 4: Since `κ * A * r ≤ 1/2` and `d ≤ R`, absorb `d/2` and cancel `e`!
  have hκAr : κ * A * r ≤ 1 / 2 := by
    calc κ * A * r ≤ κ * A * r₀ := by gcongr
      _ = 1 / 2 := by dsimp only [r₀]; field_simp
  have hd_le_De : d ≤ D * e := by
    have h1 : κ * A * r * d ≤ d / 2 := by nlinarith [show 0 ≤ d from infDist_nonneg]
    have h2 : κ * B * e * d ≤ κ * B * R * e := by
      nlinarith [show 0 ≤ κ * B * e by positivity]
    dsimp only [D]
    linarith
  have he_le : e ≤ C_e * r := by
    by_cases he0 : e = 0
    · rw [he0]; exact mul_nonneg hCe_pos.le naturalResidual_nonneg
    have he_pos : 0 < e := lt_of_le_of_ne (norm_nonneg _) (Ne.symm he0)
    have hmul : μ_g * e ^ 2 ≤ A * r * (D * e) :=
      he_sq.trans (mul_le_mul_of_nonneg_left hd_le_De (mul_nonneg hA_pos.le naturalResidual_nonneg))
    have hdiv : μ_g * e ≤ D * A * r := by nlinarith
    dsimp only [C_e]
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ_g]
    linarith
  have hd_final : d ≤ C * r := by
    calc d ≤ D * e := hd_le_De
      _ ≤ D * (C_e * r) := mul_le_mul_of_nonneg_left he_le hD_pos.le
      _ = D * C_e * r := by ring
      _ ≤ C * r := by dsimp only [C]; nlinarith [show 0 ≤ r from naturalResidual_nonneg]
  refine ⟨hd_final, ?_⟩
  have htri : infDist x S ≤ r + infDist x' S := by
    calc infDist x S ≤ dist x z := infDist_le_dist_of_mem hzS
      _ = ‖(x - x') + (x' - z)‖ := by rw [dist_eq_norm]; abel_nf
      _ ≤ ‖x - x'‖ + ‖x' - z‖ := norm_add_le _ _
      _ = r + infDist x' S := by rw [hz_dist]; rfl
  linarith

/-- **Global Luo–Tseng polyhedral error bound on bounded polyhedra** (`[luo1993]`): when the
polyhedral feasible set `s` is bounded, the local error bound upgrades to a global linear bound
`infDist (P (x - γ • T x)) S ≤ C * naturalResidual P T γ x` for all `x : H`. -/
@[main_result, cite luo1993 "Corollary, Global linear error bound on bounded polyhedra"
  (relation := generalizes)]
theorem luoTseng_polyhedral_error_bound_global_of_bounded {m k : ℕ}
    (a : Fin m → H) (b : Fin m → ℝ)
    (E : H →L[ℝ] EuclideanSpace ℝ (Fin k))
    (G : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (q : H) {μ_g γ R : ℝ} {L_g : ℝ≥0}
    (hμ_g : 0 < μ_g) (hγ : 0 < γ) (hR : 0 ≤ R)
    (hbdd : ∀ u ∈ polyhedronSet a b, ∀ v ∈ polyhedronSet a b, ‖u - v‖ ≤ R)
    (hG : IsStronglyMonotoneOn μ_g (fun w ↦ innerSL ℝ (G w)) univ)
    (hLG : LipschitzWith L_g G)
    {P : H → H} (hP : IsMetricProjection (polyhedronSet a b) P)
    {z₀ : H}
    (hz₀ : IsVISolution (fun x ↦ innerSL ℝ (luoTsengOp E G q x)) (polyhedronSet a b) z₀) :
    ∃ C > 0, ∀ x : H,
      infDist (P (x - γ • luoTsengOp E G q x))
        {u | IsVISolution (fun v ↦ innerSL ℝ (luoTsengOp E G q v)) (polyhedronSet a b) u} ≤
        C * naturalResidual P (luoTsengOp E G q) γ x := by
  obtain ⟨C₀, hC₀_pos, r₀, hr₀_pos, hloc⟩ :=
    luoTseng_polyhedral_error_bound_local a b E G q hμ_g hγ hR hG hLG hP hz₀
  refine ⟨max C₀ (R / r₀), lt_of_lt_of_le hC₀_pos (le_max_left _ _), fun x ↦ ?_⟩
  have hdist_le : infDist (P (x - γ • luoTsengOp E G q x))
      {u | IsVISolution (fun v ↦ innerSL ℝ (luoTsengOp E G q v)) (polyhedronSet a b) u} ≤ R :=
    (infDist_le_dist_of_mem (show z₀ ∈ {u | IsVISolution (fun v ↦ innerSL ℝ (luoTsengOp E G q v))
      (polyhedronSet a b) u} from hz₀)).trans
      (by rw [dist_eq_norm]; exact hbdd _ (hP.mem _) _ hz₀.1)
  by_cases hr : naturalResidual P (luoTsengOp E G q) γ x ≤ r₀
  · exact (hloc x hdist_le hr).1.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (naturalResidual_nonneg))
  · push Not at hr
    calc infDist (P (x - γ • luoTsengOp E G q x))
          {u | IsVISolution (fun v ↦ innerSL ℝ (luoTsengOp E G q v)) (polyhedronSet a b) u}
        ≤ R := hdist_le
      _ = (R / r₀) * r₀ := by field_simp [hr₀_pos.ne']
      _ ≤ (R / r₀) * naturalResidual P (luoTsengOp E G q) γ x := by gcongr
      _ ≤ max C₀ (R / r₀) * naturalResidual P (luoTsengOp E G q) γ x := by
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) naturalResidual_nonneg

end LuoTseng

end OptimizationDynamics.VI
