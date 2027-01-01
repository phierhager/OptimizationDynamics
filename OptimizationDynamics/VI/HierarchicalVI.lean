/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.VI.EquilibriumProblem
public import OptimizationDynamics.VI.StrongMonotone
public import OptimizationDynamics.VI.Gap
public import OptimizationDynamics.VI.NaturalResidual
import OptimizationDynamics.Foundations.Analysis.InnerProductSpace.WeakConvergence
import OptimizationDynamics.Foundations.Analysis.Normed.Module.EberleinSmulian
import OptimizationDynamics.Meta.Provenance

/-!
# Fukushima Regularized Gap, Peng D-Gap Functions, and Moudafi Hierarchical VIs

Formalizes merit functions for variational inequalities and hierarchical variational inequalities
on arbitrary complete real Hilbert spaces `H`:

- **Fukushima regularized gap** `fukushimaGap P F α x`: exact closed-form characterization,
  nonnegativity on `K`, exact zero-set equivalence with `VI(F, K)`, and quadratic error bound
  under strong monotonicity ([facchinei2004]).
- **Peng / Yamashita–Taji–Fukushima D-gap function** `dGap P F α β x`: unconstrained merit
  function defined on all of `H`, exact two-sided sandwich bounds in terms of the projected
  residuals `‖x - y_β(x)‖²` and `‖x - y_α(x)‖²`, exact zero-set equivalence
  `dGap P F α β x = 0 ↔ IsVISolution F K x` on all of `H`, global quadratic error bound, and
  coercivity under strong monotonicity and Lipschitz continuity ([facchinei2004]).
- **Moudafi hierarchical variational inequalities** `IsHierarchicalVISolution F G K x`
  (solving `VI(G, Sol(F, K))`): closed convexity of `Sol(F, K)`, unique solvability under
  strong monotonicity of `G`, Tikhonov/viscosity regularization `VI(F + ε • G, K)`, and
  **strong Hilbert-space convergence** `x_ε → x*` as `ε → 0⁺` without assuming compactness
  of `K` or weak continuity of `F` (using the Minty lemma and strong monotonicity of `G`).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.VI

section RegularizedAndDGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Projected forward step `y_α(x) := P_K (x - α⁻¹ • F x)`. -/
noncomputable def viProjStep (P : H → H) (F : H → H) (α : ℝ) (x : H) : H :=
  P (x - α⁻¹ • F x)

/-- Fukushima's regularized gap function
`g_α(x) := ⟪F x, x - y_α(x)⟫_ℝ - (α / 2) * ‖x - y_α(x)‖²`, equal to
`max_{y ∈ K} (⟪F x, x - y⟫_ℝ - (α / 2) * ‖x - y‖²)` ([facchinei2004]). -/
noncomputable def fukushimaGap (P : H → H) (F : H → H) (α : ℝ) (x : H) : ℝ :=
  ⟪F x, x - viProjStep P F α x⟫_ℝ - (α / 2) * ‖x - viProjStep P F α x‖ ^ 2

/-- Peng / Yamashita–Taji–Fukushima unconstrained D-gap function
`g_{αβ}(x) := g_α(x) - g_β(x)` for `0 < α < β` ([facchinei2004]). -/
noncomputable def dGap (P : H → H) (F : H → H) (α β : ℝ) (x : H) : ℝ :=
  fukushimaGap P F α x - fukushimaGap P F β x

/-- Exact optimality inequality for the Fukushima regularized gap maximizer `y_α(x)`. -/
theorem fukushimaGap_ge_of_mem {K : Set H} {P : H → H} {F : H → H} {α : ℝ} {x y : H}
    (hP : IsMetricProjection K P) (hα : 0 < α) (hy : y ∈ K) :
    ⟪F x, x - y⟫_ℝ - (α / 2) * ‖x - y‖ ^ 2 ≤ fukushimaGap P F α x := by
  let p : H := viProjStep P F α x
  have hvi : ⟪x - α⁻¹ • F x - p, y - p⟫_ℝ ≤ 0 := (hP (x - α⁻¹ • F x)).2 hy
  have hmul := mul_le_mul_of_nonneg_left hvi hα.le
  rw [mul_zero] at hmul
  have hexp : α * ⟪x - α⁻¹ • F x - p, y - p⟫_ℝ =
      α * ⟪x - p, y - p⟫_ℝ - ⟪F x, y - p⟫_ℝ := by
    rw [show x - α⁻¹ • F x - p = (x - p) - α⁻¹ • F x by abel,
      inner_sub_left, real_inner_smul_left, mul_sub, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
  rw [hexp] at hmul
  have hsq : ‖x - y‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫_ℝ + ‖y - p‖ ^ 2 := by
    rw [show x - y = (x - p) - (y - p) by abel, norm_sub_sq_real]
  have hlin : ⟪F x, x - y⟫_ℝ = ⟪F x, x - p⟫_ℝ - ⟪F x, y - p⟫_ℝ := by
    rw [show x - y = (x - p) - (y - p) by abel, inner_sub_right]
  dsimp only [fukushimaGap]
  have hnn : 0 ≤ (α / 2) * ‖y - p‖ ^ 2 := by positivity
  rw [hsq, hlin]
  linarith

/-- Nonnegativity of `fukushimaGap` on `K`. -/
theorem fukushimaGap_nonneg {K : Set H} {P : H → H} {F : H → H} {α : ℝ} {x : H}
    (hP : IsMetricProjection K P) (hα : 0 < α) (hx : x ∈ K) :
    0 ≤ fukushimaGap P F α x := by
  have h := fukushimaGap_ge_of_mem (F := F) (x := x) hP hα hx
  simpa using h

/-- Lower bound on `fukushimaGap` by the squared step length `(α / 2) * ‖x - y_α(x)‖²` on `K`. -/
theorem fukushimaGap_ge_half_sq {K : Set H} {P : H → H} {F : H → H} {α : ℝ} {x : H}
    (hP : IsMetricProjection K P) (hα : 0 < α) (hx : x ∈ K) :
    (α / 2) * ‖x - viProjStep P F α x‖ ^ 2 ≤ fukushimaGap P F α x := by
  let p : H := viProjStep P F α x
  have hvi : ⟪x - α⁻¹ • F x - p, x - p⟫_ℝ ≤ 0 := (hP (x - α⁻¹ • F x)).2 hx
  have hmul := mul_le_mul_of_nonneg_left hvi hα.le
  rw [mul_zero, show x - α⁻¹ • F x - p = (x - p) - α⁻¹ • F x by abel,
    inner_sub_left, real_inner_smul_left, mul_sub, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul,
    real_inner_self_eq_norm_sq] at hmul
  dsimp only [fukushimaGap]
  linarith

/-- **Exact zero-set characterization of Fukushima's regularized gap** on `K`:
`g_α(x) = 0 ↔ IsVISolution (fun u ↦ innerSL ℝ (F u)) K x` ([facchinei2004]).
Adapted; differs from [facchinei2004] in formalization scope. -/
@[main_result, cite facchinei2004 "Section 10.2, Fukushima regularized gap function"
  (relation := adapted)]
theorem fukushimaGap_eq_zero_iff {K : Set H} {P : H → H} {F : H → H} {α : ℝ} {x : H}
    (hP : IsMetricProjection K P) (hα : 0 < α) (hx : x ∈ K) :
    fukushimaGap P F α x = 0 ↔ IsVISolution (fun u ↦ innerSL ℝ (F u)) K x := by
  constructor
  · intro h0
    have hsq : (α / 2) * ‖x - viProjStep P F α x‖ ^ 2 ≤ 0 :=
      (fukushimaGap_ge_half_sq hP hα hx).trans_eq h0
    have heq : viProjStep P F α x = x := by
      have h0n : ‖x - viProjStep P F α x‖ ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right hsq (half_pos hα)
      exact (sub_eq_zero.mp (norm_eq_zero.mp
        (sq_eq_zero_iff.mp (le_antisymm h0n (sq_nonneg _))))).symm
    refine ⟨hx, fun y hy ↦ ?_⟩
    have hvi : ⟪x - α⁻¹ • F x - x, y - x⟫_ℝ ≤ 0 := by
      have := (hP (x - α⁻¹ • F x)).2 hy
      change ⟪x - α⁻¹ • F x - viProjStep P F α x, y - viProjStep P F α x⟫_ℝ ≤ 0 at this
      rwa [heq] at this
    have hmul := mul_le_mul_of_nonneg_left hvi hα.le
    rw [mul_zero, show x - α⁻¹ • F x - x = -(α⁻¹ • F x) by abel,
      inner_neg_left, real_inner_smul_left, mul_neg, ← mul_assoc,
      mul_inv_cancel₀ hα.ne', one_mul] at hmul
    simp only [innerSL_apply_apply]
    linarith
  · intro hsol
    refine le_antisymm ?_ (fukushimaGap_nonneg hP hα hx)
    dsimp only [fukushimaGap]
    have hp : viProjStep P F α x ∈ K := (hP _).1
    have hge : 0 ≤ ⟪F x, viProjStep P F α x - x⟫_ℝ := hsol.2 hp
    rw [show x - viProjStep P F α x = -(viProjStep P F α x - x) by abel, inner_neg_right]
    have hnn : 0 ≤ (α / 2) * ‖-(viProjStep P F α x - x)‖ ^ 2 := by positivity
    linarith

/-- Quadratic error bound for `fukushimaGap` under `μ`-strong monotonicity (`0 < α < 2 μ`). -/
theorem fukushimaGap_error_bound_of_stronglyMonotone
    {K : Set H} {P : H → H} {F : H → H} {α μ : ℝ} {x xStar : H}
    (hP : IsMetricProjection K P) (hα : 0 < α) (hx : x ∈ K)
    (hsm : IsStronglyMonotoneOn μ (fun u ↦ innerSL ℝ (F u)) K)
    (hsol : IsVISolution (fun u ↦ innerSL ℝ (F u)) K xStar) :
    (μ - α / 2) * ‖x - xStar‖ ^ 2 ≤ fukushimaGap P F α x := by
  have h1 := fukushimaGap_ge_of_mem (F := F) (x := x) hP hα hsol.1
  have h2 := hsm hx hsol.1
  have h3 : 0 ≤ ⟪F xStar, x - xStar⟫_ℝ := hsol.2 hx
  simp only [sub_apply, innerSL_apply_apply] at h2
  linarith

/-- **Peng / Yamashita–Taji–Fukushima two-sided D-gap sandwich bounds** holding for **every**
`x ∈ H` (even `x ∉ K`) whenever `0 < α < β` ([facchinei2004]).
Adapted; differs from [facchinei2004] in formalization scope. -/
@[main_result, cite facchinei2004 "Theorem 10.3.3, two-sided D-gap bounds"
  (relation := adapted)]
theorem dGap_bounds {K : Set H} {P : H → H} {F : H → H} {α β : ℝ} (x : H)
    (hP : IsMetricProjection K P) (hα : 0 < α) (hαβ : α < β) :
    ((β - α) / 2) * ‖x - viProjStep P F β x‖ ^ 2 ≤ dGap P F α β x ∧
    dGap P F α β x ≤ ((β - α) / 2) * ‖x - viProjStep P F α x‖ ^ 2 := by
  constructor
  · have h1 := fukushimaGap_ge_of_mem (F := F) (x := x) hP hα (hP (x - β⁻¹ • F x)).1
    dsimp only [dGap, fukushimaGap, viProjStep] at h1 ⊢
    linarith
  · have hβ : 0 < β := hα.trans hαβ
    have h2 := fukushimaGap_ge_of_mem (F := F) (x := x) hP hβ (hP (x - α⁻¹ • F x)).1
    dsimp only [dGap, fukushimaGap, viProjStep] at h2 ⊢
    linarith

/-- Nonnegativity of `dGap P F α β x` on all of `H`. -/
theorem dGap_nonneg {K : Set H} {P : H → H} {F : H → H} {α β : ℝ} (x : H)
    (hP : IsMetricProjection K P) (hα : 0 < α) (hαβ : α < β) :
    0 ≤ dGap P F α β x :=
  (mul_nonneg (half_pos (sub_pos.mpr hαβ)).le (sq_nonneg _)).trans (dGap_bounds x hP hα hαβ).1

/-- **Unconstrained exact zero-set equivalence for the D-gap function** on ALL of `H`:
`dGap P F α β x = 0 ↔ IsVISolution (fun u ↦ innerSL ℝ (F u)) K x` ([facchinei2004]).
Adapted; differs from [facchinei2004] in formalization scope. -/
@[main_result, cite facchinei2004 "Theorem 10.3.3, D-gap zero set"
  (relation := adapted)]
theorem dGap_eq_zero_iff {K : Set H} {P : H → H} {F : H → H} {α β : ℝ} {x : H}
    (hP : IsMetricProjection K P) (hα : 0 < α) (hαβ : α < β) :
    dGap P F α β x = 0 ↔ IsVISolution (fun u ↦ innerSL ℝ (F u)) K x := by
  have hβ : 0 < β := hα.trans hαβ
  have hba : 0 < (β - α) / 2 := half_pos (sub_pos.mpr hαβ)
  constructor
  · intro h0
    have hsq : ((β - α) / 2) * ‖x - viProjStep P F β x‖ ^ 2 ≤ 0 :=
      (dGap_bounds x hP hα hαβ).1.trans_eq h0
    have heq : viProjStep P F β x = x := by
      have h0n : ‖x - viProjStep P F β x‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq hba
      exact (sub_eq_zero.mp (norm_eq_zero.mp
        (sq_eq_zero_iff.mp (le_antisymm h0n (sq_nonneg _))))).symm
    have hxK : x ∈ K := heq ▸ (hP (x - β⁻¹ • F x)).1
    refine ⟨hxK, fun y hy ↦ ?_⟩
    have hvi : ⟪x - β⁻¹ • F x - x, y - x⟫_ℝ ≤ 0 := by
      have := (hP (x - β⁻¹ • F x)).2 hy
      change ⟪x - β⁻¹ • F x - viProjStep P F β x, y - viProjStep P F β x⟫_ℝ ≤ 0 at this
      rwa [heq] at this
    have hmul := mul_le_mul_of_nonneg_left hvi hβ.le
    rw [mul_zero, show x - β⁻¹ • F x - x = -(β⁻¹ • F x) by abel,
      inner_neg_left, real_inner_smul_left, mul_neg, ← mul_assoc,
      mul_inv_cancel₀ hβ.ne', one_mul] at hmul
    simp only [innerSL_apply_apply]
    linarith
  · intro hsol
    refine le_antisymm ?_ (dGap_nonneg x hP hα hαβ)
    have h0a : fukushimaGap P F α x = 0 := (fukushimaGap_eq_zero_iff hP hα hsol.1).mpr hsol
    have h0b : fukushimaGap P F β x = 0 := (fukushimaGap_eq_zero_iff hP hβ hsol.1).mpr hsol
    simp [dGap, h0a, h0b]

/-- **Global quadratic error bound for the D-gap function** on ALL of `H` under
`μ`-strong monotonicity and `L`-Lipschitz continuity (reusing `naturalResidual`).
Adapted from [facchinei2004]; differs from the cited statement in formalization scope. -/
@[main_result, cite facchinei2004 "Theorem 10.3.7, global error bound for D-gap"
  (relation := adapted)]
theorem dGap_error_bound_of_stronglyMonotone_lipschitz
    {K : Set H} {P : H → H} {F : H → H} {α β μ L : ℝ} {x xStar : H}
    (hP : IsMetricProjection K P) (hα : 0 < α) (hαβ : α < β) (hμ : 0 < μ) (hL : 0 ≤ L)
    (hsm : IsStronglyMonotoneOn μ (fun u ↦ innerSL ℝ (F u)) K)
    (hlip : ∀ u v : H, ‖F u - F v‖ ≤ L * ‖u - v‖)
    (hsol : IsVISolution (fun u ↦ innerSL ℝ (F u)) K xStar) :
    ((β - α) / 2) * (μ / (μ + L + β)) ^ 2 * ‖x - xStar‖ ^ 2 ≤ dGap P F α β x := by
  have hβ : 0 < β := hα.trans hαβ
  let y : H := viProjStep P F β x
  have hyK : y ∈ K := (hP _).1
  have hvi : ⟪x - β⁻¹ • F x - y, xStar - y⟫_ℝ ≤ 0 := (hP (x - β⁻¹ • F x)).2 hsol.1
  have hmul := mul_le_mul_of_nonneg_left hvi hβ.le
  rw [mul_zero, show x - β⁻¹ • F x - y = (x - y) - β⁻¹ • F x by abel,
    inner_sub_left, real_inner_smul_left, mul_sub, ← mul_assoc,
    mul_inv_cancel₀ hβ.ne', one_mul] at hmul
  have hsm_y := hsm hyK hsol.1
  have hsol_y : 0 ≤ ⟪F xStar, y - xStar⟫_ℝ := hsol.2 hyK
  simp only [sub_apply, innerSL_apply_apply] at hsm_y
  have hFy_xStar : μ * ‖y - xStar‖ ^ 2 ≤ ⟪F y, y - xStar⟫_ℝ := by linarith
  have hdiff : ⟪F y - F x, y - xStar⟫_ℝ ≤ L * ‖x - y‖ * ‖y - xStar‖ := by
    calc ⟪F y - F x, y - xStar⟫_ℝ
        ≤ ‖F y - F x‖ * ‖y - xStar‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ (L * ‖y - x‖) * ‖y - xStar‖ :=
          mul_le_mul_of_nonneg_right (hlip y x) (norm_nonneg _)
      _ = L * ‖x - y‖ * ‖y - xStar‖ := by rw [norm_sub_rev]
  have hbx : β * ⟪x - y, y - xStar⟫_ℝ ≤ β * ‖x - y‖ * ‖y - xStar‖ := by
    have hcs : ⟪x - y, y - xStar⟫_ℝ ≤ ‖x - y‖ * ‖y - xStar‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have := mul_le_mul_of_nonneg_left hcs hβ.le
    linarith
  have hsq_y : μ * ‖y - xStar‖ ^ 2 ≤ (L + β) * ‖x - y‖ * ‖y - xStar‖ := by
    rw [inner_sub_left] at hdiff
    rw [show xStar - y = -(y - xStar) by abel, inner_neg_right, inner_neg_right] at hmul
    linarith
  have hy_le : μ * ‖y - xStar‖ ≤ (L + β) * ‖x - y‖ := by
    by_cases heq : y = xStar
    · rw [heq, sub_self, norm_zero, mul_zero]; positivity
    · have hpos : 0 < ‖y - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
      exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hsq_y) hpos
  have htri : ‖x - xStar‖ ≤ ‖x - y‖ + ‖y - xStar‖ := by
    have : x - xStar = (x - y) + (y - xStar) := by abel
    rw [this]; exact norm_add_le _ _
  have hbound_xy : (μ / (μ + L + β)) * ‖x - xStar‖ ≤ ‖x - y‖ := by
    have hdenom : 0 < μ + L + β := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hdenom]
    nlinarith
  have hsq_xy : (μ / (μ + L + β)) ^ 2 * ‖x - xStar‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have hnn : 0 ≤ (μ / (μ + L + β)) * ‖x - xStar‖ := by positivity
    calc (μ / (μ + L + β)) ^ 2 * ‖x - xStar‖ ^ 2
        = ((μ / (μ + L + β)) * ‖x - xStar‖) ^ 2 := by ring
      _ ≤ ‖x - y‖ ^ 2 := by nlinarith
  calc ((β - α) / 2) * (μ / (μ + L + β)) ^ 2 * ‖x - xStar‖ ^ 2
      = ((β - α) / 2) * ((μ / (μ + L + β)) ^ 2 * ‖x - xStar‖ ^ 2) := by ring
    _ ≤ ((β - α) / 2) * ‖x - y‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_xy (half_pos (sub_pos.mpr hαβ)).le
    _ ≤ dGap P F α β x := (dGap_bounds x hP hα hαβ).1

end RegularizedAndDGap

section HierarchicalVI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- *Moudafi hierarchical variational inequality* `VI(G, Sol(F, K))`: find `x ∈ Sol(F, K)` such
that `G x (y - x) ≥ 0` for all `y ∈ Sol(F, K)`. -/
def IsHierarchicalVISolution (F G : H → StrongDual ℝ H) (K : Set H) (x : H) : Prop :=
  IsVISolution G {y | IsVISolution F K y} x

/-- The solution set of a monotone, hemicontinuous variational inequality on a closed convex
set `K` is closed and convex (reusing `equilibriumSolutionSet_closedConvex`). -/
theorem viSolutionSet_closedConvex {F : H → StrongDual ℝ H} {K : Set H}
    (hK_cl : IsClosed K) (hK_cv : Convex ℝ K)
    (hmono : IsMonotoneOn F K) (hhemi : IsHemicontinuousOn F K) :
    IsClosed {y | IsVISolution F K y} ∧ Convex ℝ {y | IsVISolution F K y} := by
  have heq : {y | IsVISolution F K y} =
      {y | IsEquilibriumSolution (fun u v ↦ F u (v - u)) K y} := rfl
  rw [heq]
  refine equilibriumSolutionSet_closedConvex hK_cl hK_cv
    (fun u _ ↦ by simp)
    ((isPseudomonotoneBifunctionOn_iff_isPseudomonotoneOn).mpr
      (hmono.isPseudomonotoneOn))
    (fun y _ ↦ ⟨hK_cv, fun u _ v _ a b _ _ hab ↦ by
      simp only [smul_eq_mul]
      have haff : (a • u + b • v) - y = a • (u - y) + b • (v - y) := by
        calc a • u + b • v - y = a • u + b • v - (a + b) • y := by rw [hab, one_smul]
          _ = a • (u - y) + b • (v - y) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [haff, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]⟩)
    (fun y _ ↦ (show Continuous (fun x : H ↦ F y (x - y)) by fun_prop).continuousOn
      |>.lowerSemicontinuousOn)
    (fun u hu y hy ↦ by
      have h1 : ContinuousWithinAt (fun t : ℝ ↦ F (u + t • (y - u)) (y - u)) (Ioc 0 1) 0 :=
        hhemi hu hy
      have h2 : ContinuousWithinAt (fun t : ℝ ↦ (1 - t) * F (u + t • (y - u)) (y - u))
          (Ioc 0 1) 0 :=
        (continuous_const.sub continuous_id).continuousWithinAt.mul h1
      refine h2.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun t _ ↦ ?_) (by simp)
      dsimp only
      have hsub : y - (u + t • (y - u)) = (1 - t) • (y - u) := by
        rw [sub_smul, one_smul]; abel
      rw [hsub, map_smul, smul_eq_mul])

/-- Unique solvability of a Moudafi hierarchical VI `VI(G, Sol(F, K))` when `Sol(F, K)` is
nonempty and `G` is strongly monotone and hemicontinuous on `K`. -/
theorem hierarchicalVI_existsUnique_of_stronglyMonotone [CompleteSpace H]
    {F G : H → StrongDual ℝ H} {K : Set H} {μ : ℝ}
    (hK_cl : IsClosed K) (hK_cv : Convex ℝ K)
    (hF_mono : IsMonotoneOn F K) (hF_hemi : IsHemicontinuousOn F K)
    (hS_ne : {y | IsVISolution F K y}.Nonempty)
    (hμ : 0 < μ) (hG_sm : IsStronglyMonotoneOn μ G K) (hG_hemi : IsHemicontinuousOn G K) :
    ∃! x, IsHierarchicalVISolution F G K x := by
  obtain ⟨hS_cl, hS_cv⟩ := viSolutionSet_closedConvex hK_cl hK_cv hF_mono hF_hemi
  have hS_sub : {y | IsVISolution F K y} ⊆ K := fun _ h ↦ h.1
  exact existsUnique_isVISolution_of_isStronglyMonotoneOn hS_cv hS_cl hS_ne hμ
    (hG_sm.mono hS_sub) (fun _ hx _ hy ↦ hG_hemi (hS_sub hx) (hS_sub hy))

/-- **Moudafi's Tikhonov/viscosity regularization convergence theorem** on arbitrary complete
real Hilbert spaces: if `x_ε` solves `VI(F + ε • G, K)` with monotone hemicontinuous `F` and
`μ`-strongly monotone hemicontinuous `G`, and `x*` solves the hierarchical VI
`VI(G, Sol(F, K))`, then **`x_ε → x*` strongly** as `ε → 0⁺` — with NO compactness of `K` and
NO weak continuity of `F` required! -/
@[main_result, folklore]
theorem moudafi_tikhonov_tendsto_hierarchicalVI [CompleteSpace H]
    {F G : H → StrongDual ℝ H} {K : Set H} {μ : ℝ} {xStar : H}
    (hK_cl : IsClosed K) (hK_cv : Convex ℝ K)
    (hF_mono : IsMonotoneOn F K) (hF_hemi : IsHemicontinuousOn F K)
    (hμ : 0 < μ) (hG_sm : IsStronglyMonotoneOn μ G K)
    (hHier : IsHierarchicalVISolution F G K xStar)
    {ε : ℕ → ℝ} {x : ℕ → H}
    (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hx_sol : ∀ n, IsVISolution (fun u ↦ F u + ε n • G u) K (x n)) :
    Tendsto x atTop (𝓝 xStar) := by
  have hxStar_K : xStar ∈ K := hHier.1.1
  -- Step 1: Uniform bound `‖x n - x*‖ ≤ ‖G x*‖ / μ` from testing against `x* ∈ Sol(F, K)`.
  have hkey : ∀ n, μ * ‖x n - xStar‖ ^ 2 ≤ G xStar (xStar - x n) := by
    intro n
    have h1 : 0 ≤ (F (x n) + ε n • G (x n)) (xStar - x n) := (hx_sol n).2 hxStar_K
    have h2 : 0 ≤ F xStar (x n - xStar) := hHier.1.2 (hx_sol n).1
    have h3 : 0 ≤ (F (x n) - F xStar) (x n - xStar) := hF_mono (hx_sol n).1 hxStar_K
    have hFx : F (x n) (xStar - x n) ≤ 0 := by
      simp only [sub_apply] at h3
      rw [show xStar - x n = -(x n - xStar) by abel, map_neg]
      linarith
    simp only [add_apply, smul_apply, smul_eq_mul] at h1
    have hGx : 0 ≤ G (x n) (xStar - x n) :=
      nonneg_of_mul_nonneg_right (by linarith) (hε_pos n)
    have h4 := hG_sm (hx_sol n).1 hxStar_K
    simp only [sub_apply] at h4
    rw [show xStar - x n = -(x n - xStar) by abel, map_neg] at hGx ⊢
    linarith
  have hbdd : ∀ n, ‖x n - xStar‖ ≤ ‖G xStar‖ / μ := by
    intro n
    have h1 := hkey n
    have h2 : G xStar (xStar - x n) ≤ ‖G xStar‖ * ‖x n - xStar‖ := by
      calc G xStar (xStar - x n)
          ≤ ‖G xStar (xStar - x n)‖ := le_abs_self _
        _ ≤ ‖G xStar‖ * ‖xStar - x n‖ := (G xStar).le_opNorm _
        _ = ‖G xStar‖ * ‖x n - xStar‖ := by rw [norm_sub_rev]
    by_cases heq : x n = xStar
    · rw [heq, sub_self, norm_zero]; positivity
    · have hpos : 0 < ‖x n - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
      rw [le_div_iff₀ hμ]
      have hsq : μ * ‖x n - xStar‖ * ‖x n - xStar‖ ≤ ‖G xStar‖ * ‖x n - xStar‖ := by
        have := h1.trans h2; rw [sq, ← mul_assoc] at this; exact this
      have := le_of_mul_le_mul_right hsq hpos
      linarith
  -- Step 2: Every subsequence has a further subsequence converging strongly to `x*`.
  refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
  have hbdd_φ : Bornology.IsBounded (range fun k ↦ x (φ k)) :=
    isBounded_iff_forall_norm_le.mpr ⟨‖G xStar‖ / μ + ‖xStar‖, by
      rintro _ ⟨k, rfl⟩
      have htri := norm_add_le (x (φ k) - xStar) xStar
      rw [sub_add_cancel] at htri
      linarith [hbdd (φ k)]⟩
  obtain ⟨q, ρ, hρ, hq_wlim⟩ :=
    NormedSpace.IsReflexive.boundedSequence_weakly_convergent_subsequence hbdd_φ
  let χ : ℕ → ℕ := φ ∘ ρ
  -- `q ∈ K` because `K` is weakly closed (closed + convex).
  have hq_K : q ∈ K :=
    hK_cv.isClosed_toWeakSpace_image hK_cl |>.mem_of_tendsto hq_wlim
      (Eventually.of_forall fun k ↦ ⟨x (χ k), (hx_sol (χ k)).1, rfl⟩)
      |> fun ⟨u, huK, heq⟩ ↦ (toWeakSpace ℝ H).injective heq ▸ huK
  -- `q ∈ Sol(F, K)` via monotonicity of `F + ε G` + Minty lemma.
  have hq_minty : IsMintySolution F K q := by
    refine ⟨hq_K, fun y hy ↦ ?_⟩
    have h_ev : ∀ k, 0 ≤ F y (y - x (χ k)) + ε (χ k) * G y (y - x (χ k)) := by
      intro k
      have h1 : 0 ≤ (F (x (χ k)) + ε (χ k) • G (x (χ k))) (y - x (χ k)) := (hx_sol (χ k)).2 hy
      have h2 := hF_mono hy (hx_sol (χ k)).1
      have h3 := (hG_sm.isMonotoneOn hμ.le) hy (hx_sol (χ k)).1
      simp only [add_apply, smul_apply, smul_eq_mul, sub_apply] at h1 h2 h3
      nlinarith [hε_pos (χ k)]
    have hF_lim : Tendsto (fun k ↦ F y (y - x (χ k))) atTop (𝓝 (F y (y - q))) := by
      have h0 := (tendsto_toWeakSpace_iff.mp hq_wlim) (F y)
      simpa [χ, Function.comp_def, map_sub] using (tendsto_const_nhds (x := F y y)).sub h0
    have hG_lim : Tendsto (fun k ↦ G y (y - x (χ k))) atTop (𝓝 (G y (y - q))) := by
      have h0 := (tendsto_toWeakSpace_iff.mp hq_wlim) (G y)
      simpa [χ, Function.comp_def, map_sub] using (tendsto_const_nhds (x := G y y)).sub h0
    have hε_sub : Tendsto (fun k ↦ ε (χ k)) atTop (𝓝 0) :=
      hε_lim.comp (hφ.comp hρ.tendsto_atTop)
    have htot : Tendsto (fun k ↦ F y (y - x (χ k)) + ε (χ k) * G y (y - x (χ k)))
        atTop (𝓝 (F y (y - q))) := by
      simpa only [zero_mul, add_zero] using hF_lim.add (hε_sub.mul hG_lim)
    exact ge_of_tendsto htot (Eventually.of_forall h_ev)
  have hq_S : q ∈ {y | IsVISolution F K y} :=
    IsMintySolution.isVISolution hK_cv hF_hemi hq_minty
  -- `G x* (x* - q) ≤ 0` because `x*` solves `VI(G, Sol(F, K))`.
  have hGq_nonpos : G xStar (xStar - q) ≤ 0 := by
    have := hHier.2 hq_S
    rw [show xStar - q = -(q - xStar) by abel, map_neg]
    linarith
  -- From `μ ‖x (χ k) - x*‖² ≤ G x* (x* - x (χ k)) → G x* (x* - q) ≤ 0`, deduce `x (χ k) → x*`!
  have hG_rhs_lim : Tendsto (fun k ↦ G xStar (xStar - x (χ k))) atTop
      (𝓝 (G xStar (xStar - q))) := by
    have h0 := (tendsto_toWeakSpace_iff.mp hq_wlim) (G xStar)
    simpa [χ, Function.comp_def, map_sub] using (tendsto_const_nhds (x := G xStar xStar)).sub h0
  have hstrong : Tendsto (fun k ↦ x (χ k)) atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
    intro δ hδ
    have hlt : G xStar (xStar - q) < μ * δ ^ 2 := hGq_nonpos.trans_lt (by positivity)
    have hev := hG_rhs_lim.eventually (Iio_mem_nhds hlt)
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hsq : μ * ‖x (χ k) - xStar‖ ^ 2 < μ * δ ^ 2 := (hkey (χ k)).trans_lt (hK k hk)
    have hsq' : ‖x (χ k) - xStar‖ ^ 2 < δ ^ 2 := lt_of_mul_lt_mul_left hsq hμ.le
    nlinarith [norm_nonneg (x (χ k) - xStar)]
  exact ⟨ρ, hstrong⟩

/-- Existence of a unique Tikhonov-regularized iterate `x_ε` solving `VI(F + ε • G, K)` for every
`ε > 0` on any complete real Hilbert space `H`. -/
theorem moudafi_tikhonov_existsUnique [CompleteSpace H]
    {F G : H → StrongDual ℝ H} {K : Set H} {μ ε : ℝ}
    (hne : K.Nonempty) (hK_cl : IsClosed K) (hK_cv : Convex ℝ K)
    (hF_mono : IsMonotoneOn F K) (hF_hemi : IsHemicontinuousOn F K)
    (hμ : 0 < μ) (hε : 0 < ε) (hG_sm : IsStronglyMonotoneOn μ G K)
    (hG_hemi : IsHemicontinuousOn G K) :
    ∃! x, IsVISolution (fun u ↦ F u + ε • G u) K x := by
  have hsm : IsStronglyMonotoneOn (ε * μ) (fun u ↦ F u + ε • G u) K := by
    intro x hx y hy
    have h1 := hF_mono hx hy
    have h2 := hG_sm hx hy
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul] at h1 h2 ⊢
    nlinarith
  have hhemi : IsHemicontinuousOn (fun u ↦ F u + ε • G u) K := by
    intro x hx y hy
    exact (hF_hemi hx hy).add ((hG_hemi hx hy).const_smul ε)
  exact existsUnique_isVISolution_of_isStronglyMonotoneOn hK_cv hK_cl hne (mul_pos hε hμ)
    hsm hhemi

end HierarchicalVI

end OptimizationDynamics.VI
