/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Prox.CalmnessAndErrorBounds
public import OptimizationDynamics.Prox.Projection
import Mathlib.Topology.MetricSpace.Contracting
import OptimizationDynamics.Foundations.Analysis.Normed.Module.EberleinSmulian
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace
import OptimizationDynamics.VI.StrongMonotone

/-!
# Perturbation, Mosco convergence, and Robinson strong regularity for VIs

This module develops general operator and feasible-set perturbation theory for variational
inequalities on real normed, reflexive Banach, and Hilbert spaces:

* **Operator and moving-set perturbation bounds**:
  - `IsVISolution.norm_sub_le_operator_perturbation`: pointwise operator residual stability
    `‖x - y‖ ≤ μ⁻¹ * ‖G y - F y‖` on a fixed set (no global Lipschitz hypothesis on `F`).
  - `IsVISolution.norm_sub_le_operator_and_set`: combined operator + moving-set stability
    `‖x - y‖ ≤ μ⁻¹ * ‖G y - F y‖ + √(μ⁻¹ * (‖F x‖ * ‖y' - y‖ + ‖G y‖ * ‖x' - x‖))` for any
    approximations `y' ∈ s`, `x' ∈ t`, yielding the Hölder-`1/2` Hausdorff stability bound
    `IsVISolution.norm_sub_le_hausdorffDist`.
  - `IsVISolution.norm_sub_le_translation`: sharp global Lipschitz translation sensitivity
    `‖x - y‖ ≤ (1 + L / μ) * ‖w‖` for `t = (· + w) '' s`.
  - `IsVISolution.norm_sub_le_projection_perturbation`: sharp Lipschitz projection-perturbation
    sensitivity on real Hilbert spaces when `T` is strongly monotone and Lipschitz.
* **Mosco convergence (`[mosco1969]`)**:
  - `IsMoscoConvergent s s₀`: weak upper limit (`w-limsup s_n ⊆ s₀`) and strong lower limit
    (`s₀ ⊆ s-liminf s_n`).
  - `isMoscoConvergent_of_tendsto_hausdorffDist`: Hausdorff convergence of closed convex sets
    implies Mosco convergence.
  - `mosco_vi_solution_weak_limit`: weak cluster points of solutions of monotone VIs along
    Mosco-converging sets solve the limit VI.
  - `mosco_vi_strong_convergence_of_stronglyMonotone` and
    `mosco_vi_exists_strong_limit_of_stronglyMonotone`: norm convergence of solutions under
    strong monotonicity and Mosco convergence in reflexive real Banach spaces.
* **Robinson strong regularity (`[robinson1980]`) and metric regularity (`[robinson1976]`)**:
  - `IsStronglyRegularVIAt`: Robinson's local single-valued Lipschitz inverse property of the
    linearized VI `p ∈ F x₀ + DF (x - x₀) + N_s(x)` at `(x₀, 0)`.
  - `robinson_strong_regularity_vi`: Banach fixed-point theorem proving local existence,
    uniqueness, and Lipschitz parameter dependence for nonlinear parametric VIs on arbitrary
    closed convex subsets of real Banach spaces.
  - `robinson_vi_metric_regularity_of_convex_graph`: direct bridge to
    `ConvexAnalysis.robinson_generalized_equation_stability` and
    `ConvexAnalysis.hasMetricRegularityAt_iff_hasAubinPropertyAt_inv`.

## References

* [mosco1969] for Mosco convergence and stability of variational inequalities.
* [robinson1980] for strongly regular generalized equations and parametric VIs.
* [robinson1976] for metric regularity of convex-graph generalized equations.
* [facchinei2004] for VI perturbation and sensitivity theory.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

namespace OptimizationDynamics.VI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Operator and moving-set perturbation bounds -/

/-- Pointwise operator perturbation stability for strongly monotone VIs (`[facchinei2004]`): if `x`
solves `VI(F, s)` and `y` solves `VI(G, s)` with `F` `μ`-strongly monotone on `s` (`μ > 0`), then
`‖x - y‖ ≤ μ⁻¹ * ‖G y - F y‖`. No global Lipschitz or uniform bound on `F - G` is needed. -/
@[main_result, cite facchinei2004 "Operator perturbation stability of strongly monotone VIs"
  (relation := generalizes)]
theorem IsVISolution.norm_sub_le_operator_perturbation {F G : E → StrongDual ℝ E} {s : Set E}
    {x y : E} {μ : ℝ} (hx : IsVISolution F s x) (hy : IsVISolution G s y)
    (hμ : 0 < μ) (hF : IsStronglyMonotoneOn μ F s) :
    ‖x - y‖ ≤ μ⁻¹ * ‖G y - F y‖ := by
  by_cases heq : x = y
  · subst y
    simp only [sub_self, norm_zero]
    positivity
  have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  have h1 := hx.2 hy.1
  have h2 := hy.2 hx.1
  rw [← neg_sub x y, map_neg] at h1
  have hm := hF hx.1 hy.1
  simp only [sub_apply] at hm
  have hop : (G y - F y) (x - y) ≤ ‖G y - F y‖ * ‖x - y‖ :=
    (le_abs_self _).trans ((G y - F y).le_opNorm _)
  simp only [sub_apply] at hop
  have hbound : μ * ‖x - y‖ ≤ ‖G y - F y‖ := by nlinarith
  rw [inv_mul_eq_div, le_div_iff₀ hμ]
  nlinarith

/-- Uniform operator perturbation stability: if `‖F z - G z‖ ≤ δ` for all `z ∈ s`, then
`‖x - y‖ ≤ μ⁻¹ * δ`. -/
theorem IsVISolution.norm_sub_le_operator_sup {F G : E → StrongDual ℝ E} {s : Set E}
    {x y : E} {μ δ : ℝ} (hx : IsVISolution F s x) (hy : IsVISolution G s y)
    (hμ : 0 < μ) (hF : IsStronglyMonotoneOn μ F s) (hδ : ∀ z ∈ s, ‖F z - G z‖ ≤ δ) :
    ‖x - y‖ ≤ μ⁻¹ * δ := by
  refine (hx.norm_sub_le_operator_perturbation hy hμ hF).trans ?_
  rw [norm_sub_rev]
  gcongr
  exact hδ y hy.1

/-- Combined operator and dual-load perturbation bound. -/
theorem IsVISolution.norm_sub_le_operator_and_load {F G : E → StrongDual ℝ E}
    {p q : StrongDual ℝ E} {s : Set E} {x y : E} {μ : ℝ}
    (hx : IsVISolution (fun z ↦ F z - p) s x) (hy : IsVISolution (fun z ↦ G z - q) s y)
    (hμ : 0 < μ) (hF : IsStronglyMonotoneOn μ F s) :
    ‖x - y‖ ≤ μ⁻¹ * (‖F y - G y‖ + ‖p - q‖) := by
  have h := hx.norm_sub_le_operator_perturbation hy hμ (hF.sub_const p)
  have heq : (G y - q) - (F y - p) = (G y - F y) + (p - q) := by abel
  rw [heq] at h
  refine h.trans ?_
  gcongr
  calc ‖(G y - F y) + (p - q)‖
      ≤ ‖G y - F y‖ + ‖p - q‖ := norm_add_le _ _
    _ = ‖F y - G y‖ + ‖p - q‖ := by rw [norm_sub_rev]

private lemma quad_bound_le {μ a b r : ℝ} (hμ : 0 < μ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : μ * r ^ 2 ≤ a * r + b) :
    r ≤ μ⁻¹ * a + Real.sqrt (μ⁻¹ * b) := by
  have hsq : (r - a / (2 * μ)) ^ 2 ≤ (a / (2 * μ)) ^ 2 + μ⁻¹ * b := by
    have hmul : r ^ 2 ≤ (a / μ) * r + μ⁻¹ * b := by
      rw [div_eq_inv_mul, mul_assoc, ← mul_add]
      calc r ^ 2 = μ⁻¹ * (μ * r ^ 2) := by field_simp [hμ.ne']
        _ ≤ μ⁻¹ * (a * r + b) := mul_le_mul_of_nonneg_left h (inv_pos.mpr hμ).le
    have hrew : (r - a / (2 * μ)) ^ 2 = r ^ 2 - (a / μ) * r + (a / (2 * μ)) ^ 2 := by
      field_simp [hμ.ne']; ring
    linarith
  have hroot : r - a / (2 * μ) ≤ Real.sqrt ((a / (2 * μ)) ^ 2 + μ⁻¹ * b) :=
    (le_abs_self _).trans (Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using hsq))
  have hsubadd : Real.sqrt ((a / (2 * μ)) ^ 2 + μ⁻¹ * b) ≤ a / (2 * μ) + Real.sqrt (μ⁻¹ * b) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ a / (2 * μ) by positivity) (Real.sqrt_nonneg (μ⁻¹ * b))]
  have hsum : a / (2 * μ) + a / (2 * μ) = μ⁻¹ * a := by ring
  linarith

/-- **Combined operator and moving feasible-set perturbation bound** (`[facchinei2004]`): for `x`
solving `VI(F, s)` and `y` solving `VI(G, t)` with `F` `μ`-strongly monotone on `s ∪ t`, and any
feasible approximations `y' ∈ s` and `x' ∈ t`,
`‖x - y‖ ≤ μ⁻¹ * ‖G y - F y‖ + √(μ⁻¹ * (‖F x‖ * ‖y' - y‖ + ‖G y‖ * ‖x' - x‖))`. -/
@[main_result, cite facchinei2004 "Combined operator and feasible-set perturbation bound"
  (relation := generalizes)]
theorem IsVISolution.norm_sub_le_operator_and_set {F G : E → StrongDual ℝ E} {s t : Set E}
    {x y x' y' : E} {μ : ℝ} (hx : IsVISolution F s x) (hy : IsVISolution G t y)
    (hx' : x' ∈ t) (hy' : y' ∈ s) (hμ : 0 < μ) (hF : IsStronglyMonotoneOn μ F (s ∪ t)) :
    ‖x - y‖ ≤ μ⁻¹ * ‖G y - F y‖ +
      Real.sqrt (μ⁻¹ * (‖F x‖ * ‖y' - y‖ + ‖G y‖ * ‖x' - x‖)) := by
  have hm := hF (Or.inl hx.1) (Or.inr hy.1)
  have h1 := hx.2 hy'
  have h2 := hy.2 hx'
  have hsplit : (F x - F y) (x - y) =
      (G y - F y) (x - y) + F x (x - y') + F x (y' - y) + G y (y - x') + G y (x' - x) := by
    simp only [sub_apply, map_sub]
    ring
  simp only [sub_apply] at hm hsplit
  have hfx_nonpos : F x (x - y') ≤ 0 := by rw [← neg_sub y' x, map_neg]; linarith
  have hgy_nonpos : G y (y - x') ≤ 0 := by rw [← neg_sub x' y, map_neg]; linarith
  have hb1 : (G y - F y) (x - y) ≤ ‖G y - F y‖ * ‖x - y‖ :=
    (le_abs_self _).trans ((G y - F y).le_opNorm _)
  have hb2 : F x (y' - y) ≤ ‖F x‖ * ‖y' - y‖ :=
    (le_abs_self _).trans ((F x).le_opNorm _)
  have hb3 : G y (x' - x) ≤ ‖G y‖ * ‖x' - x‖ :=
    (le_abs_self _).trans ((G y).le_opNorm _)
  exact quad_bound_le hμ (norm_nonneg _) (by positivity)
    (by
      have hsub : (G y - F y) (x - y) = G y (x - y) - F y (x - y) := rfl
      rw [hsub] at hb1
      linarith)

/-- **Hausdorff Hölder-`1/2` stability bound for moving feasible sets** (`[mosco1969]`): if `x`
solves `VI(F, s)` and `y` solves `VI(G, t)` on sets with finite Hausdorff distance, `F` is
`μ`-strongly monotone on `s ∪ t`, and `‖F x‖, ‖G y‖ ≤ M`, then
`‖x - y‖ ≤ μ⁻¹ * ‖G y - F y‖ + √(2 * μ⁻¹ * M * hausdorffDist s t)`. -/
@[main_result, cite mosco1969 "Hölder stability of strongly monotone VIs under set perturbation"
  (relation := generalizes)]
theorem IsVISolution.norm_sub_le_hausdorffDist {F G : E → StrongDual ℝ E} {s t : Set E}
    {x y : E} {μ M : ℝ} (hx : IsVISolution F s x) (hy : IsVISolution G t y)
    (hμ : 0 < μ) (hF : IsStronglyMonotoneOn μ F (s ∪ t))
    (hFx : ‖F x‖ ≤ M) (hGy : ‖G y‖ ≤ M)
    (hH : hausdorffEDist s t ≠ ⊤) :
    ‖x - y‖ ≤ μ⁻¹ * ‖G y - F y‖ + Real.sqrt (2 * μ⁻¹ * M * hausdorffDist s t) := by
  have hM : 0 ≤ M := (norm_nonneg (F x)).trans hFx
  set dH : ℝ := hausdorffDist s t
  have hinf_le : ∀ {ε : ℝ}, 0 < ε →
      ‖x - y‖ ≤ μ⁻¹ * ‖G y - F y‖ + Real.sqrt (2 * μ⁻¹ * M * (dH + ε)) := by
    intro ε hε
    have hx_dist : infDist x t ≤ dH := infDist_le_hausdorffDist_of_mem hx.1 hH
    have hy_dist : infDist y s ≤ dH := by
      dsimp only [dH]; rw [hausdorffDist_comm]
      exact infDist_le_hausdorffDist_of_mem hy.1 (by rwa [hausdorffEDist_comm])
    have ht_ne : t.Nonempty := ⟨y, hy.1⟩
    have hs_ne : s.Nonempty := ⟨x, hx.1⟩
    obtain ⟨x', hx', hxx'⟩ := (Metric.infDist_lt_iff ht_ne).mp
      (lt_of_le_of_lt hx_dist (lt_add_of_pos_right _ hε))
    obtain ⟨y', hy', hyy'⟩ := (Metric.infDist_lt_iff hs_ne).mp
      (lt_of_le_of_lt hy_dist (lt_add_of_pos_right _ hε))
    have hstep := hx.norm_sub_le_operator_and_set hy hx' hy' hμ hF
    refine hstep.trans (add_le_add_right (Real.sqrt_le_sqrt ?_) _)
    have h1 : ‖y' - y‖ ≤ dH + ε := by rw [norm_sub_rev, ← dist_eq_norm]; exact hyy'.le
    have h2 : ‖x' - x‖ ≤ dH + ε := by rw [norm_sub_rev, ← dist_eq_norm]; exact hxx'.le
    calc μ⁻¹ * (‖F x‖ * ‖y' - y‖ + ‖G y‖ * ‖x' - x‖)
        ≤ μ⁻¹ * (M * (dH + ε) + M * (dH + ε)) := by gcongr
      _ = 2 * μ⁻¹ * M * (dH + ε) := by ring
  have htend : Tendsto (fun n : ℕ ↦ μ⁻¹ * ‖G y - F y‖ +
      Real.sqrt (2 * μ⁻¹ * M * (dH + 1 / ((n : ℝ) + 1)))) atTop
      (𝓝 (μ⁻¹ * ‖G y - F y‖ + Real.sqrt (2 * μ⁻¹ * M * dH))) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hinner : Tendsto (fun n : ℕ ↦ 2 * μ⁻¹ * M * (dH + 1 / ((n : ℝ) + 1))) atTop
        (𝓝 (2 * μ⁻¹ * M * dH)) := by
      simpa only [add_zero] using (h0.const_add dH).const_mul (2 * μ⁻¹ * M)
    exact ((Real.continuous_sqrt.tendsto _).comp hinner).const_add _
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n : ℕ ↦
    hinf_le (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)

/-- **Global Lipschitz translation sensitivity** (`[facchinei2004]`): translating the feasible set
by `w` moves the solution of a `μ`-strongly monotone `L`-Lipschitz VI by at most
`(1 + L / μ) * ‖w‖`, in any real normed space. -/
@[main_result, cite facchinei2004 "Translation sensitivity of strongly monotone VIs"
  (relation := generalizes)]
theorem IsVISolution.norm_sub_le_translation {F : E → StrongDual ℝ E} {s : Set E}
    {x y w : E} {μ : ℝ} {L : ℝ≥0}
    (hx : IsVISolution F s x) (hy : IsVISolution F ((· + w) '' s) y)
    (hμ : 0 < μ) (hF : IsStronglyMonotoneOn μ F s) (hL : LipschitzWith L F) :
    ‖x - y‖ ≤ (1 + (L : ℝ) / μ) * ‖w‖ := by
  obtain ⟨z, hz, rfl⟩ := hy.1
  have hz_vi : IsVISolution (fun u ↦ F (u + w)) s z := by
    refine ⟨hz, fun u hu ↦ ?_⟩
    have := hy.2 ⟨u, hu, rfl⟩
    simpa only [add_sub_add_right_eq_sub] using this
  have hxz : ‖x - z‖ ≤ μ⁻¹ * ‖F (z + w) - F z‖ :=
    IsVISolution.norm_sub_le_operator_perturbation (F := F) (G := fun u ↦ F (u + w)) hx hz_vi hμ hF
  have hlip : ‖F (z + w) - F z‖ ≤ (L : ℝ) * ‖w‖ := by
    have := hL.dist_le_mul (z + w) z
    simpa only [dist_eq_norm, add_sub_cancel_left] using this
  calc ‖x - (z + w)‖
      = ‖(x - z) - w‖ := by abel_nf
    _ ≤ ‖x - z‖ + ‖w‖ := norm_sub_le _ _
    _ ≤ μ⁻¹ * ((L : ℝ) * ‖w‖) + ‖w‖ := by
          have h1 : ‖x - z‖ ≤ μ⁻¹ * ((L : ℝ) * ‖w‖) :=
            hxz.trans (mul_le_mul_of_nonneg_left hlip (inv_pos.mpr hμ).le)
          linarith
    _ = (1 + (L : ℝ) / μ) * ‖w‖ := by ring

/-- **Lipschitz projection-perturbation sensitivity** (`[facchinei2004]`) on a real Hilbert space:
if `T` is `μ`-strongly monotone and `L`-Lipschitz on `H` and `0 < γ < 2 * μ / L²`, then solutions
`x, y` on sets with metric projections `P_s, P_t` satisfy
`‖x - y‖ ≤ (1 - √(1 - 2 γ μ + γ² L²))⁻¹ * ‖P_s (y - γ • T y) - P_t (y - γ • T y)‖`. -/
@[main_result, cite facchinei2004 "Projection perturbation sensitivity in Hilbert spaces"
  (relation := generalizes)]
theorem IsVISolution.norm_sub_le_projection_perturbation
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H → H} {s t : Set H} {Ps Pt : H → H} {x y : H} {μ γ : ℝ} {L : ℝ≥0}
    (hPs : IsMetricProjection s Ps) (hPt : IsMetricProjection t Pt)
    (hx : IsVISolution (fun u ↦ innerSL ℝ (T u)) s x)
    (hy : IsVISolution (fun u ↦ innerSL ℝ (T u)) t y)
    (_hμ : 0 < μ) (hγ : 0 < γ)
    (hstrong : IsStronglyMonotoneOn μ (fun u ↦ innerSL ℝ (T u)) univ)
    (hL : LipschitzWith L T) (hstep : γ * (L : ℝ) ^ 2 < 2 * μ) :
    ‖x - y‖ ≤ (1 - Real.sqrt (1 - 2 * γ * μ + γ ^ 2 * (L : ℝ) ^ 2))⁻¹ *
      ‖Ps (y - γ • T y) - Pt (y - γ • T y)‖ := by
  have hfix_x : Ps (x - γ • T x) = x := by
    refine hPs.apply_eq_iff.mpr ⟨hx.1, fun u hu ↦ ?_⟩
    have := hx.2 hu
    simp only [innerSL_apply_apply] at this
    rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left]
    linarith [mul_nonneg hγ.le this]
  have hfix_y : Pt (y - γ • T y) = y := by
    refine hPt.apply_eq_iff.mpr ⟨hy.1, fun u hu ↦ ?_⟩
    have := hy.2 hu
    simp only [innerSL_apply_apply] at this
    rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left]
    linarith [mul_nonneg hγ.le this]
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero]
    have hq_lt : Real.sqrt (1 - 2 * γ * μ + γ ^ 2 * (L : ℝ) ^ 2) < 1 := by
      have : 1 - 2 * γ * μ + γ ^ 2 * (L : ℝ) ^ 2 < 1 := by
        have := mul_pos hγ (show 0 < 2 * μ - γ * (L : ℝ) ^ 2 by linarith); linarith
      exact Real.sqrt_lt' one_pos |>.mpr (by simpa only [one_pow] using this)
    exact mul_nonneg (inv_pos.mpr (by linarith)).le (norm_nonneg _)
  set q : ℝ := Real.sqrt (1 - 2 * γ * μ + γ ^ 2 * (L : ℝ) ^ 2)
  have hdisc_nonneg : 0 ≤ 1 - 2 * γ * μ + γ ^ 2 * (L : ℝ) ^ 2 := by
    have hsm := hstrong (mem_univ x) (mem_univ y)
    simp only [sub_apply, innerSL_apply_apply] at hsm
    have hnorm := hL.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at hnorm
    have hsq : 0 ≤ ‖(x - y) - γ • (T x - T y)‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hγ.le] at hsq
    have hsm' : μ * ‖x - y‖ ^ 2 ≤ ⟪x - y, T x - T y⟫_ℝ := by
      rw [real_inner_comm]
      have : ⟪T x, x - y⟫_ℝ - ⟪T y, x - y⟫_ℝ = ⟪T x - T y, x - y⟫_ℝ := (inner_sub_left ..).symm
      linarith
    have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
    have hTsq : ‖T x - T y‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by
      nlinarith [norm_nonneg (T x - T y), mul_nonneg (NNReal.coe_nonneg L) (norm_nonneg (x - y))]
    have hbound : 0 ≤ (1 - 2 * γ * μ + γ ^ 2 * (L : ℝ) ^ 2) * ‖x - y‖ ^ 2 := by nlinarith
    exact nonneg_of_mul_nonneg_left hbound hpos
  have hq_lt : q < 1 := by
    have hlt1 : 1 - 2 * γ * μ + γ ^ 2 * (L : ℝ) ^ 2 < 1 := by
      have := mul_pos hγ (show 0 < 2 * μ - γ * (L : ℝ) ^ 2 by linarith); linarith
    calc q < Real.sqrt 1 := Real.sqrt_lt_sqrt hdisc_nonneg hlt1
      _ = 1 := Real.sqrt_one
  have hcontr : ‖Ps (x - γ • T x) - Ps (y - γ • T y)‖ ≤ q * ‖x - y‖ := by
    have h1 := hPs.norm_sub_le (x - γ • T x) (y - γ • T y)
    have hsq : ‖(x - γ • T x) - (y - γ • T y)‖ ^ 2 ≤
        (1 - 2 * γ * μ + γ ^ 2 * (L : ℝ) ^ 2) * ‖x - y‖ ^ 2 := by
      have heq : (x - γ • T x) - (y - γ • T y) = (x - y) - γ • (T x - T y) := by
        rw [smul_sub]; abel
      rw [heq, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hγ.le]
      have hsm := hstrong (mem_univ x) (mem_univ y)
      simp only [sub_apply, innerSL_apply_apply] at hsm
      have hsm' : μ * ‖x - y‖ ^ 2 ≤ ⟪x - y, T x - T y⟫_ℝ := by
        rw [real_inner_comm]
        have : ⟪T x, x - y⟫_ℝ - ⟪T y, x - y⟫_ℝ = ⟪T x - T y, x - y⟫_ℝ := (inner_sub_left ..).symm
        linarith
      have hnorm := hL.dist_le_mul x y
      rw [dist_eq_norm, dist_eq_norm] at hnorm
      have hTsq : ‖T x - T y‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by
        nlinarith [norm_nonneg (T x - T y), mul_nonneg (NNReal.coe_nonneg L) (norm_nonneg (x - y))]
      nlinarith
    have hle : ‖(x - γ • T x) - (y - γ • T y)‖ ≤ q * ‖x - y‖ := by
      refine (Real.le_sqrt_of_sq_le hsq).trans_eq ?_
      rw [Real.sqrt_mul hdisc_nonneg, Real.sqrt_sq (norm_nonneg _)]
    exact h1.trans hle
  have htri : ‖x - y‖ ≤ q * ‖x - y‖ + ‖Ps (y - γ • T y) - Pt (y - γ • T y)‖ := by
    calc ‖x - y‖
        = ‖(Ps (x - γ • T x) - Ps (y - γ • T y)) + (Ps (y - γ • T y) - Pt (y - γ • T y))‖ := by
          rw [hfix_x, hfix_y]; abel_nf
      _ ≤ ‖Ps (x - γ • T x) - Ps (y - γ • T y)‖ + ‖Ps (y - γ • T y) - Pt (y - γ • T y)‖ :=
          norm_add_le _ _
      _ ≤ q * ‖x - y‖ + ‖Ps (y - γ • T y) - Pt (y - γ • T y)‖ := by gcongr
  have h1mq : 0 < 1 - q := by linarith
  rw [inv_mul_eq_div, le_div_iff₀ h1mq]
  nlinarith

/-! ### Mosco convergence of feasible sets (`[mosco1969]`) -/

/-- **Mosco convergence** (`[mosco1969]`) of a sequence of sets `s n` to `s₀` in a real normed
space `E`:
1. *Weak upper limit*: every weak limit of a subsequence `x k ∈ s (φ k)` belongs to `s₀`.
2. *Strong lower limit*: every `y ∈ s₀` is the norm limit of a sequence eventually in `s n`. -/
structure IsMoscoConvergent (s : ℕ → Set E) (s₀ : Set E) : Prop where
  /-- Every weak subsequential limit belongs to `s₀`. -/
  mem_of_weak_limit : ∀ ⦃φ : ℕ → ℕ⦄ ⦃x : ℕ → E⦄ ⦃a : E⦄, StrictMono φ →
    (∀ k, x k ∈ s (φ k)) →
    Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) atTop (𝓝 (toWeakSpace ℝ E a)) → a ∈ s₀
  /-- Every point of `s₀` is a norm limit of points eventually in `s n`. -/
  exists_strong_approx : ∀ ⦃y : E⦄, y ∈ s₀ →
    ∃ u : ℕ → E, (∀ᶠ n in atTop, u n ∈ s n) ∧ Tendsto u atTop (𝓝 y)

/-- A constant closed convex sequence Mosco-converges to itself. -/
theorem IsMoscoConvergent.const {s₀ : Set E} (hv : Convex ℝ s₀) (hc : IsClosed s₀) :
    IsMoscoConvergent (fun _ ↦ s₀) s₀ where
  mem_of_weak_limit _ _ _ _ hx hw := hv.mem_of_tendsto_toWeakSpace hc (Eventually.of_forall hx) hw
  exists_strong_approx y hy := ⟨fun _ ↦ y, Eventually.of_forall fun _ ↦ hy, tendsto_const_nhds⟩

/-- Hausdorff convergence of sets to a closed convex set `s₀` implies Mosco convergence
(`[mosco1969]`). -/
@[main_result, cite mosco1969 "Hausdorff convergence implies Mosco convergence"
  (relation := generalizes)]
theorem isMoscoConvergent_of_tendsto_hausdorffDist {s : ℕ → Set E} {s₀ : Set E}
    (hv : Convex ℝ s₀) (hc : IsClosed s₀)
    (hne : ∀ᶠ n in atTop, (s n).Nonempty)
    (hfin : ∀ᶠ n in atTop, hausdorffEDist (s n) s₀ ≠ ⊤)
    (htend : Tendsto (fun n ↦ hausdorffDist (s n) s₀) atTop (𝓝 0)) :
    IsMoscoConvergent s s₀ where
  mem_of_weak_limit φ x a hφ hx hw := by
    have hfin' : ∀ᶠ k in atTop, hausdorffEDist (s (φ k)) s₀ ≠ ⊤ := hφ.tendsto_atTop.eventually hfin
    have htend' : Tendsto (fun k ↦ hausdorffDist (s (φ k)) s₀) atTop (𝓝 0) :=
      htend.comp hφ.tendsto_atTop
    have hs0_ne : s₀.Nonempty := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hfin.and hne)
      obtain ⟨hNf, x₀, hx₀⟩ := hN N le_rfl
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      rw [hemp] at hNf
      exact hNf (top_unique (by
        rw [Metric.hausdorffEDist_def]
        refine le_trans ?_ (le_max_left _ _)
        refine le_iSup₂_of_le x₀ hx₀ ?_
        simp [Metric.infEDist_empty]))
    have hdist :
        ∀ᶠ k in atTop, ∃ z ∈ s₀, ‖x k - z‖ ≤ hausdorffDist (s (φ k)) s₀ + 1 / ((k : ℝ) + 1) :=
      hfin'.mono fun k hk ↦ by
        have hinf : infDist (x k) s₀ ≤ hausdorffDist (s (φ k)) s₀ :=
          infDist_le_hausdorffDist_of_mem (hx k) hk
        have hpos_k : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        obtain ⟨z, hz, hxz⟩ := (Metric.infDist_lt_iff hs0_ne).mp
          (lt_of_le_of_lt hinf (lt_add_of_pos_right _ hpos_k))
        exact ⟨z, hz, by rw [← dist_eq_norm]; exact hxz.le⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp hdist
    let z : ℕ → E := fun k ↦
      if hk : N ≤ k then (hN k hk).choose else hs0_ne.some
    have hz_mem : ∀ k, z k ∈ s₀ := fun k ↦ by
      dsimp only [z]
      split_ifs with hk
      · exact (hN k hk).choose_spec.1
      · exact hs0_ne.some_mem
    have hxz_tend : Tendsto (fun k ↦ x k - z k) atTop (𝓝 0) := by
      refine squeeze_zero_norm'
        (a := fun k : ℕ ↦ hausdorffDist (s (φ k)) s₀ + 1 / ((k : ℝ) + 1)) ?_ ?_
      · filter_upwards [eventually_ge_atTop N] with k hk
        simpa only [z, dite_eq_left hk] using (hN k hk).choose_spec.2
      · simpa only [add_zero] using htend'.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hzw : Tendsto (fun k ↦ toWeakSpace ℝ E (z k)) atTop (𝓝 (toWeakSpace ℝ E a)) := by
      rw [tendsto_toWeakSpace_iff] at hw ⊢
      intro g
      have hsub : (fun k ↦ g (z k)) = fun k ↦ g (x k) - g (x k - z k) := by
        ext k; rw [← map_sub]; congr 1; abel
      rw [hsub]
      have hg0 : Tendsto (fun k ↦ g (x k - z k)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, map_zero] using (g.continuous.tendsto 0).comp hxz_tend
      simpa only [sub_zero] using (hw g).sub hg0
    exact hv.mem_of_tendsto_toWeakSpace hc (Eventually.of_forall hz_mem) hzw
  exists_strong_approx y hy := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hne.and hfin)
    have hex_n :
        ∀ n : ℕ, N ≤ n → ∃ w ∈ s n, dist y w < hausdorffDist (s n) s₀ + 1 / ((n : ℝ) + 1) := by
      intro n hn
      have hinf : infDist y (s n) ≤ hausdorffDist (s n) s₀ := by
        rw [hausdorffDist_comm]
        exact infDist_le_hausdorffDist_of_mem hy (by rw [hausdorffEDist_comm]; exact (hN n hn).2)
      have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact (Metric.infDist_lt_iff (hN n hn).1).mp
        (lt_of_le_of_lt hinf (lt_add_of_pos_right _ hpos_n))
    let u : ℕ → E := fun n ↦ if hn : N ≤ n then (hex_n n hn).choose else y
    refine ⟨u, eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩, ?_⟩
    · dsimp only [u]; rw [dite_eq_left hn]; exact (hex_n n hn).choose_spec.1
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm'
        (a := fun n : ℕ ↦ hausdorffDist (s n) s₀ + 1 / ((n : ℝ) + 1)) ?_ ?_
      · filter_upwards [eventually_ge_atTop N] with n hn
        dsimp only [u]; rw [dite_eq_left hn]
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_sub_rev, ← dist_eq_norm]
        exact (hex_n n hn).choose_spec.2.le
      · simpa only [add_zero] using htend.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- **Mosco weak stability of monotone VIs** (`[mosco1969]`): if `s n` Mosco-converges to a convex
set `s₀`, `F` is monotone and hemicontinuous on `s₀` (and monotone on each `s n`) and continuous at
every point of `s₀`, and `x n` solves `VI(F, s n)` with `x n ⇀ a`, then `a` solves `VI(F, s₀)`. -/
@[main_result, cite mosco1969 "Theorem A, Mosco stability of monotone variational inequalities"
  (relation := generalizes)]
theorem mosco_vi_solution_weak_limit {F : E → StrongDual ℝ E} {s : ℕ → Set E} {s₀ : Set E}
    {x : ℕ → E} {a : E} (hv : Convex ℝ s₀) (hM : IsMoscoConvergent s s₀)
    (hmono : ∀ n, IsMonotoneOn F (s n)) (hhemi : IsHemicontinuousOn F s₀)
    (hcont : ∀ y ∈ s₀, ContinuousAt F y)
    (hx : ∀ n, IsVISolution F (s n) (x n))
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E a))) :
    IsVISolution F s₀ a := by
  have ha : a ∈ s₀ := hM.mem_of_weak_limit strictMono_id (fun n ↦ (hx n).1) hw
  have hminty : IsMintySolution F s₀ a := by
    refine ⟨ha, fun y hy ↦ ?_⟩
    obtain ⟨u, hu_mem, hu_tend⟩ := hM.exists_strong_approx hy
    have hbdd := isBounded_range_of_tendsto_toWeakSpace hw
    obtain ⟨R, hR⟩ := (hbdd.union (isBounded_range_of_tendsto _ hu_tend)).exists_norm_le
    have hF_tend : Tendsto (fun n ↦ F (u n)) atTop (𝓝 (F y)) := (hcont y hy).tendsto.comp hu_tend
    have hdiff : Tendsto (fun n ↦ (F (u n) - F y) (u n - x n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n ↦ ‖F (u n) - F y‖ * (R + R)) (fun n ↦ ?_) ?_
      · calc ‖(F (u n) - F y) (u n - x n)‖
            ≤ ‖F (u n) - F y‖ * ‖u n - x n‖ := (F (u n) - F y).le_opNorm _
          _ ≤ ‖F (u n) - F y‖ * (R + R) := by
              gcongr
              exact (norm_sub_le _ _).trans (add_le_add
                (hR _ (Or.inr (mem_range_self n))) (hR _ (Or.inl (mem_range_self n))))
      · simpa only [sub_self, norm_zero, zero_mul] using
          ((hF_tend.sub_const (F y)).norm).mul_const (R + R)
    have hweak : Tendsto (fun n ↦ F y (u n - x n)) atTop (𝓝 (F y (y - a))) := by
      have hu' : Tendsto (fun n ↦ F y (u n)) atTop (𝓝 (F y y)) :=
        ((F y).continuous.tendsto y).comp hu_tend
      simpa only [map_sub] using hu'.sub (tendsto_toWeakSpace_iff.mp hw (F y))
    have htot : Tendsto (fun n ↦ F (u n) (u n - x n)) atTop (𝓝 (F y (y - a))) := by
      simpa only [sub_apply, sub_add_cancel, zero_add] using hdiff.add hweak
    refine ge_of_tendsto htot (hu_mem.mono fun n hn ↦ ?_)
    have hm := hmono n hn (hx n).1
    have hvi := (hx n).2 hn
    simp only [sub_apply] at hm
    linarith
  exact hminty.isVISolution hv hhemi

/-- **Mosco strong convergence for strongly monotone VIs** (`[mosco1969]`): if `F` is globally
`μ`-strongly monotone (`μ > 0`) and continuous on a reflexive real Banach space `E`, `s n`
Mosco-converges to `s₀`, `x n` solves `VI(F, s n)` and is bounded, and `x₀` solves `VI(F, s₀)`,
then `x n → x₀` in **norm**. -/
@[main_result, cite mosco1969 "Strong convergence of strongly monotone VIs under Mosco convergence"
  (relation := generalizes)]
theorem mosco_vi_strong_convergence_of_stronglyMonotone [NormedSpace.IsReflexive ℝ E]
    {F : E → StrongDual ℝ E} {s : ℕ → Set E} {s₀ : Set E}
    {x : ℕ → E} {x₀ : E} {μ : ℝ} (hv : Convex ℝ s₀) (hM : IsMoscoConvergent s s₀)
    (hμ : 0 < μ) (hF : IsStronglyMonotoneOn μ F univ) (hcont : Continuous F)
    (hx : ∀ n, IsVISolution F (s n) (x n)) (hxb : Bornology.IsBounded (range x))
    (hx₀ : IsVISolution F s₀ x₀) :
    Tendsto x atTop (𝓝 x₀) := by
  have hw : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E x₀)) := by
    refine NormedSpace.IsReflexive.tendsto_toWeakSpace_of_unique hxb fun φ hφ b hb ↦ ?_
    have hMφ : IsMoscoConvergent (s ∘ φ) s₀ :=
      ⟨fun ψ u a hψ hu hwu ↦ hM.mem_of_weak_limit (hφ.comp hψ) hu hwu,
       fun y hy ↦ let ⟨u, hu, hut⟩ := hM.exists_strong_approx hy
         ⟨u ∘ φ, hφ.tendsto_atTop.eventually hu, hut.comp hφ.tendsto_atTop⟩⟩
    have hb_vi : IsVISolution F s₀ b := mosco_vi_solution_weak_limit hv hMφ
      (fun k ↦ (hF.isMonotoneOn hμ.le).mono (subset_univ _))
      (hcont.continuousOn.isHemicontinuousOn hv)
      (fun y _ ↦ hcont.continuousAt)
      (fun k ↦ hx (φ k)) hb
    exact hb_vi.eq_of_isStronglyMonotoneOn hμ (hF.mono (subset_univ _)) hx₀
  obtain ⟨u, hu_mem, hu_tend⟩ := hM.exists_strong_approx hx₀.1
  -- Bound `‖x n - u n‖²` cleanly via `-F (u n) (x n - u n) → 0`.
  have hnu_tend : Tendsto (fun n ↦ ‖x n - u n‖) atTop (𝓝 0) := by
    have hFu_tend : Tendsto (fun n ↦ F (u n)) atTop (𝓝 (F x₀)) :=
      (hcont.tendsto x₀).comp hu_tend
    obtain ⟨R, hR⟩ := (hxb.union (isBounded_range_of_tendsto _ hu_tend)).exists_norm_le
    have hdiff : Tendsto (fun n ↦ (F (u n) - F x₀) (x n - u n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n ↦ ‖F (u n) - F x₀‖ * (R + R)) (fun n ↦ ?_) ?_
      · calc ‖(F (u n) - F x₀) (x n - u n)‖
            ≤ ‖F (u n) - F x₀‖ * ‖x n - u n‖ := (F (u n) - F x₀).le_opNorm _
          _ ≤ ‖F (u n) - F x₀‖ * (R + R) := by
              gcongr
              exact (norm_sub_le _ _).trans (add_le_add
                (hR _ (Or.inl (mem_range_self n))) (hR _ (Or.inr (mem_range_self n))))
      · simpa only [sub_self, norm_zero, zero_mul] using
          ((hFu_tend.sub_const (F x₀)).norm).mul_const (R + R)
    have hweak : Tendsto (fun n ↦ F x₀ (x n - u n)) atTop (𝓝 0) := by
      have hu' : Tendsto (fun n ↦ F x₀ (u n)) atTop (𝓝 (F x₀ x₀)) :=
        ((F x₀).continuous.tendsto x₀).comp hu_tend
      simpa only [map_sub, sub_self] using (tendsto_toWeakSpace_iff.mp hw (F x₀)).sub hu'
    have htot : Tendsto (fun n ↦ -(F (u n) (x n - u n))) atTop (𝓝 0) := by
      simpa only [sub_apply, sub_add_cancel, zero_add, neg_zero] using (hdiff.add hweak).neg
    have hsq : Tendsto (fun n ↦ ‖x n - u n‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
        (by simpa only [mul_zero] using htot.const_mul μ⁻¹)
      filter_upwards [hu_mem] with n hn
      have hm := hF (mem_univ (x n)) (mem_univ (u n))
      have hvi := (hx n).2 hn
      have h1 : F (x n) (x n - u n) ≤ 0 := by rw [← neg_sub (u n) (x n), map_neg]; linarith
      simp only [sub_apply] at hm
      have hmul : μ * ‖x n - u n‖ ^ 2 ≤ -F (u n) (x n - u n) := by linarith
      rw [inv_mul_eq_div, le_div_iff₀ hμ]
      linarith
    have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hrt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n ↦ ‖x n - u n‖ + ‖u n - x₀‖)
    (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
  · calc ‖x n - x₀‖ = ‖(x n - u n) + (u n - x₀)‖ := by abel_nf
      _ ≤ ‖x n - u n‖ + ‖u n - x₀‖ := norm_add_le _ _
  · simpa only [add_zero] using hnu_tend.add (tendsto_iff_norm_sub_tendsto_zero.mp hu_tend)

/-! ### Robinson strong regularity for parametric VIs (`[robinson1980]`) -/

/-- **Robinson strong regularity** (`[robinson1980]`) of a linearized variational inequality
`p ∈ F x₀ + DF (x - x₀) + N_s(x)` at `(x₀, 0)`: there exist radii `r_p, r_x > 0` and modulus
`κ > 0` and a local `κ`-Lipschitz inverse `S : StrongDual ℝ E → E` on `closedBall 0 r_p` such that
`S 0 = x₀` and for every `p ∈ closedBall 0 r_p`, `S p` is the unique solution in `closedBall x₀ r_x`
of `IsVISolution (fun u ↦ F x₀ + DF (u - x₀) - p) s (S p)`. -/
def IsStronglyRegularVIAt (F : E → StrongDual ℝ E) (DF : E →L[ℝ] StrongDual ℝ E)
    (s : Set E) (x₀ : E) (κ : ℝ) : Prop :=
  0 < κ ∧ ∃ r_p > 0, ∃ r_x > 0, ∃ inv : StrongDual ℝ E → E,
    inv 0 = x₀ ∧
    (∀ p ∈ closedBall (0 : StrongDual ℝ E) r_p,
      IsVISolution (fun u ↦ F x₀ + DF (u - x₀) - p) s (inv p)) ∧
    (∀ p ∈ closedBall (0 : StrongDual ℝ E) r_p, inv p ∈ closedBall x₀ r_x) ∧
    (∀ p ∈ closedBall (0 : StrongDual ℝ E) r_p, ∀ u ∈ closedBall x₀ r_x,
      IsVISolution (fun z ↦ F x₀ + DF (z - x₀) - p) s u → u = inv p) ∧
    (∀ p ∈ closedBall (0 : StrongDual ℝ E) r_p,
      ∀ q ∈ closedBall (0 : StrongDual ℝ E) r_p, ‖inv p - inv q‖ ≤ κ * ‖p - q‖)

/-- **Robinson's Strong Regularity Theorem for parametric VIs** (`[robinson1980]`, Theorem 2.1):
on any real Banach space `E` and any parameter space `P`, if the linearized VI
`p ∈ f p₀ x₀ + DF (x - x₀) + N_s(x)` is strongly regular at `(x₀, 0)` with modulus `κ`, `f` is
uniformly `L_p`-Lipschitz in `p` near `(p₀, x₀)`, and the linearization error satisfies
`‖(f p u - f p v) - DF (u - v)‖ ≤ ε * ‖u - v‖` with `κ * ε < 1`, then there exist `δ, ρ > 0` and
a locally unique solution map `x : P → E` on `closedBall p₀ δ` solving `VI(f p, s)` in
`closedBall x₀ ρ` with explicit Lipschitz modulus `(κ / (1 - κ * ε)) * L_p`. -/
@[main_result, cite robinson1980 "Theorem 2.1, Strongly regular generalized equations"
  (relation := generalizes)]
theorem robinson_strong_regularity_vi [CompleteSpace E]
    {P : Type*} [PseudoMetricSpace P]
    {f : P → E → StrongDual ℝ E} {DF : E →L[ℝ] StrongDual ℝ E}
    {s : Set E} {p₀ : P} {x₀ : E} {κ : ℝ}
    (hreg : IsStronglyRegularVIAt (f p₀) DF s x₀ κ)
    {ε L_p r_lin : ℝ} (hε_nonneg : 0 ≤ ε) (hκe : κ * ε < 1)
    (hLp_nonneg : 0 ≤ L_p) (hr_lin_pos : 0 < r_lin)
    (hlin : ∀ p ∈ closedBall p₀ r_lin, ∀ u ∈ closedBall x₀ r_lin, ∀ v ∈ closedBall x₀ r_lin,
      ‖(f p u - f p v) - DF (u - v)‖ ≤ ε * ‖u - v‖)
    (hlip_p : ∀ p ∈ closedBall p₀ r_lin, ∀ q ∈ closedBall p₀ r_lin, ∀ u ∈ closedBall x₀ r_lin,
      ‖f p u - f q u‖ ≤ L_p * dist p q) :
    ∃ δ > 0, ∃ ρ > 0, ∃ x : P → E, x p₀ = x₀ ∧
      (∀ p ∈ closedBall p₀ δ, IsVISolution (f p) s (x p) ∧ x p ∈ closedBall x₀ ρ) ∧
      (∀ p ∈ closedBall p₀ δ, ∀ u ∈ closedBall x₀ ρ, IsVISolution (f p) s u → u = x p) ∧
      (∀ p ∈ closedBall p₀ δ, ∀ q ∈ closedBall p₀ δ,
        ‖x p - x q‖ ≤ (κ / (1 - κ * ε)) * L_p * dist p q) := by
  obtain ⟨hκ_pos, r_p, hr_p_pos, r_x, hr_x_pos, inv, hinv_zero, hinv_solves,
    _hinv_mem, hinv_unique, hinv_lip⟩ := hreg
  let ρ : ℝ := min r_x (min r_lin (r_p / (2 * (ε + 1))))
  have hρ_pos : 0 < ρ := lt_min hr_x_pos (lt_min hr_lin_pos (div_pos hr_p_pos (by positivity)))
  have hρ_rx : ρ ≤ r_x := min_le_left _ _
  have hρ_lin : ρ ≤ r_lin := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_rp : ρ ≤ r_p / (2 * (ε + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  let δ : ℝ := min r_lin (min (r_p / (2 * (L_p + 1))) ((1 - κ * ε) * ρ / (2 * κ * (L_p + 1))))
  have h1κe : 0 < 1 - κ * ε := by linarith
  have hδ_pos : 0 < δ := lt_min hr_lin_pos
    (lt_min (div_pos hr_p_pos (by positivity))
      (div_pos (mul_pos h1κe hρ_pos) (by positivity)))
  have hδ_lin : δ ≤ r_lin := min_le_left _ _
  have hδ_rp : δ ≤ r_p / (2 * (L_p + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_map : δ ≤ (1 - κ * ε) * ρ / (2 * κ * (L_p + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  let res (p : P) (u : E) : StrongDual ℝ E := f p₀ x₀ + DF (u - x₀) - f p u
  have hres_ball : ∀ p ∈ closedBall p₀ δ, ∀ u ∈ closedBall x₀ ρ,
      res p u ∈ closedBall (0 : StrongDual ℝ E) r_p := by
    intro p hp u hu
    rw [mem_closedBall, dist_zero_right]
    have hp_lin : p ∈ closedBall p₀ r_lin := closedBall_subset_closedBall hδ_lin hp
    have hu_lin : u ∈ closedBall x₀ r_lin := closedBall_subset_closedBall hρ_lin hu
    have heq : res p u = -((f p u - f p x₀) - DF (u - x₀)) - (f p x₀ - f p₀ x₀) := by
      dsimp only [res]; abel
    rw [heq]
    have h1 : ‖(f p u - f p x₀) - DF (u - x₀)‖ ≤ ε * ρ := by
      refine (hlin p hp_lin u hu_lin x₀ (mem_closedBall_self hr_lin_pos.le)).trans ?_
      rw [mem_closedBall, dist_eq_norm] at hu
      gcongr
    have h2 : ‖f p x₀ - f p₀ x₀‖ ≤ L_p * δ := by
      refine (hlip_p p hp_lin p₀ (mem_closedBall_self hr_lin_pos.le) x₀
        (mem_closedBall_self hr_lin_pos.le)).trans ?_
      rw [mem_closedBall] at hp
      gcongr
    have hb1 : ε * ρ ≤ r_p / 2 := by
      calc ε * ρ ≤ (ε + 1) * ρ := by gcongr; linarith
        _ ≤ (ε + 1) * (r_p / (2 * (ε + 1))) := by gcongr
        _ = r_p / 2 := by field_simp
    have hb2 : L_p * δ ≤ r_p / 2 := by
      calc L_p * δ ≤ (L_p + 1) * δ := by gcongr; linarith
        _ ≤ (L_p + 1) * (r_p / (2 * (L_p + 1))) := by gcongr
        _ = r_p / 2 := by field_simp
    calc ‖-((f p u - f p x₀) - DF (u - x₀)) - (f p x₀ - f p₀ x₀)‖
        ≤ ‖-((f p u - f p x₀) - DF (u - x₀))‖ + ‖f p x₀ - f p₀ x₀‖ := norm_sub_le _ _
      _ = ‖(f p u - f p x₀) - DF (u - x₀)‖ + ‖f p x₀ - f p₀ x₀‖ := by rw [norm_neg]
      _ ≤ ε * ρ + L_p * δ := add_le_add h1 h2
      _ ≤ r_p := by linarith
  have hres_lip : ∀ p ∈ closedBall p₀ δ, ∀ u ∈ closedBall x₀ ρ, ∀ v ∈ closedBall x₀ ρ,
      ‖res p u - res p v‖ ≤ ε * ‖u - v‖ := by
    intro p hp u hu v hv
    have heq : res p u - res p v = -((f p u - f p v) - DF (u - v)) := by
      dsimp only [res]
      have hDFsub : DF (u - x₀) - DF (v - x₀) = DF (u - v) := by
        rw [← map_sub]; congr 1; abel
      calc (f p₀ x₀ + DF (u - x₀) - f p u) - (f p₀ x₀ + DF (v - x₀) - f p v)
          = (DF (u - x₀) - DF (v - x₀)) - (f p u - f p v) := by abel
        _ = DF (u - v) - (f p u - f p v) := by rw [hDFsub]
        _ = -((f p u - f p v) - DF (u - v)) := by abel
    rw [heq, norm_neg]
    exact hlin p (closedBall_subset_closedBall hδ_lin hp)
      u (closedBall_subset_closedBall hρ_lin hu)
      v (closedBall_subset_closedBall hρ_lin hv)
  have hex : ∀ p ∈ closedBall p₀ δ, ∃! u ∈ closedBall x₀ ρ, IsVISolution (f p) s u := by
    intro p hp
    have hmaps : MapsTo (fun u ↦ inv (res p u)) (closedBall x₀ ρ) (closedBall x₀ ρ) := by
      intro u hu
      rw [mem_closedBall, dist_eq_norm]
      have h1 : ‖inv (res p u) - inv (res p x₀)‖ ≤ κ * ε * ‖u - x₀‖ := by
        calc ‖inv (res p u) - inv (res p x₀)‖
            ≤ κ * ‖res p u - res p x₀‖ := hinv_lip _
              (hres_ball p hp u hu) _ (hres_ball p hp x₀ (mem_closedBall_self hρ_pos.le))
          _ ≤ κ * (ε * ‖u - x₀‖) := by
              gcongr; exact hres_lip p hp u hu x₀ (mem_closedBall_self hρ_pos.le)
          _ = κ * ε * ‖u - x₀‖ := by ring
      have h2 : ‖inv (res p x₀) - x₀‖ ≤ κ * L_p * δ := by
        calc ‖inv (res p x₀) - x₀‖
            = ‖inv (res p x₀) - inv 0‖ := by rw [hinv_zero]
          _ ≤ κ * ‖res p x₀ - 0‖ := hinv_lip _
              (hres_ball p hp x₀ (mem_closedBall_self hρ_pos.le)) _
              (mem_closedBall_self hr_p_pos.le)
          _ = κ * ‖f p x₀ - f p₀ x₀‖ := by
              simp only [sub_zero, res, sub_self, map_zero, add_zero, norm_sub_rev]
          _ ≤ κ * (L_p * dist p p₀) := by
              gcongr
              exact hlip_p p (closedBall_subset_closedBall hδ_lin hp)
                p₀ (mem_closedBall_self hr_lin_pos.le) x₀ (mem_closedBall_self hr_lin_pos.le)
          _ ≤ κ * (L_p * δ) := by gcongr; exact mem_closedBall.mp hp
          _ = κ * L_p * δ := by ring
      have hu_norm : ‖u - x₀‖ ≤ ρ := by simpa only [mem_closedBall, dist_eq_norm] using hu
      have hκLpδ : κ * L_p * δ ≤ (1 - κ * ε) * ρ := by
        calc κ * L_p * δ ≤ κ * (L_p + 1) * δ := by gcongr; linarith
          _ ≤ κ * (L_p + 1) * ((1 - κ * ε) * ρ / (2 * κ * (L_p + 1))) := by gcongr
          _ = (1 - κ * ε) * ρ / 2 := by field_simp
          _ ≤ (1 - κ * ε) * ρ := by linarith [mul_pos h1κe hρ_pos]
      calc ‖inv (res p u) - x₀‖
          = ‖(inv (res p u) - inv (res p x₀)) + (inv (res p x₀) - x₀)‖ := by abel_nf
        _ ≤ ‖inv (res p u) - inv (res p x₀)‖ + ‖inv (res p x₀) - x₀‖ := norm_add_le _ _
        _ ≤ κ * ε * ρ + (1 - κ * ε) * ρ := by
            have h1' : ‖inv (res p u) - inv (res p x₀)‖ ≤ κ * ε * ρ :=
              h1.trans (mul_le_mul_of_nonneg_left hu_norm (mul_nonneg hκ_pos.le hε_nonneg))
            linarith
        _ = ρ := by ring
    let fB : closedBall x₀ ρ → closedBall x₀ ρ := fun u ↦ ⟨inv (res p u.1), hmaps u.2⟩
    have hcontr : ContractingWith (Real.toNNReal (κ * ε)) fB := by
      refine ⟨by rw [Real.toNNReal_lt_one]; exact hκe, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
      rw [Real.coe_toNNReal _ (mul_nonneg hκ_pos.le hε_nonneg), Subtype.dist_eq, Subtype.dist_eq,
        dist_eq_norm, dist_eq_norm]
      calc ‖inv (res p u.1) - inv (res p v.1)‖
          ≤ κ * ‖res p u.1 - res p v.1‖ := hinv_lip _
            (hres_ball p hp u.1 u.2) _ (hres_ball p hp v.1 v.2)
        _ ≤ κ * (ε * ‖u.1 - v.1‖) := by gcongr; exact hres_lip p hp u.1 u.2 v.1 v.2
        _ = κ * ε * ‖u.1 - v.1‖ := by ring
    have : CompleteSpace (closedBall x₀ ρ) := isClosed_closedBall.completeSpace_coe
    have : Nonempty (closedBall x₀ ρ) := ⟨⟨x₀, mem_closedBall_self hρ_pos.le⟩⟩
    let fp : closedBall x₀ ρ := hcontr.fixedPoint fB
    have hfp_eq : inv (res p fp.1) = fp.1 :=
      congrArg Subtype.val (hcontr.fixedPoint_isFixedPt)
    have hfp_vi : IsVISolution (f p) s fp.1 := by
      have hlin_vi := hinv_solves (res p fp.1) (hres_ball p hp fp.1 fp.2)
      rw [hfp_eq] at hlin_vi
      have hsimp : f p₀ x₀ + DF (fp.1 - x₀) - res p fp.1 = f p fp.1 := by
        dsimp only [res]; abel
      exact ⟨hlin_vi.1, fun y hy ↦ by
        have := hlin_vi.2 hy
        dsimp only at this
        rwa [hsimp] at this⟩
    refine ⟨fp.1, ⟨fp.2, hfp_vi⟩, fun u ⟨hu_ball, hu_vi⟩ ↦ ?_⟩
    have hu_lin : IsVISolution (fun z ↦ f p₀ x₀ + DF (z - x₀) - res p u) s u := by
      have hsimp : f p₀ x₀ + DF (u - x₀) - res p u = f p u := by dsimp only [res]; abel
      exact ⟨hu_vi.1, fun y hy ↦ by dsimp only; rw [hsimp]; exact hu_vi.2 hy⟩
    have hu_inv : u = inv (res p u) :=
      hinv_unique (res p u) (hres_ball p hp u hu_ball) u
        (closedBall_subset_closedBall hρ_rx hu_ball) hu_lin
    have hu_fp : Function.IsFixedPt fB ⟨u, hu_ball⟩ := Subtype.ext hu_inv.symm
    exact congrArg Subtype.val (hcontr.fixedPoint_unique hu_fp)
  classical
  let x : P → E := fun p ↦ if hp : p ∈ closedBall p₀ δ then (hex p hp).choose else x₀
  have hx_mem : ∀ p ∈ closedBall p₀ δ, x p ∈ closedBall x₀ ρ ∧ IsVISolution (f p) s (x p) :=
    fun p hp ↦ by simpa only [x, dite_eq_left hp] using (hex p hp).choose_spec.1
  have hx_uniq : ∀ p ∈ closedBall p₀ δ, ∀ u ∈ closedBall x₀ ρ, IsVISolution (f p) s u → u = x p :=
    fun p hp u hu hvi ↦ by
      simpa only [x, dite_eq_left hp] using (hex p hp).choose_spec.2 u ⟨hu, hvi⟩
  have hx_p0 : x p₀ = x₀ := by
    have h0_vi : IsVISolution (f p₀) s x₀ := by
      have h := hinv_solves 0 (mem_closedBall_self hr_p_pos.le)
      rw [hinv_zero] at h
      exact ⟨h.1, fun y hy ↦ by
        have := h.2 hy
        simpa only [sub_self, map_zero, add_zero, sub_zero] using this⟩
    exact (hx_uniq p₀ (mem_closedBall_self hδ_pos.le) x₀ (mem_closedBall_self hρ_pos.le) h0_vi).symm
  refine ⟨δ, hδ_pos, ρ, hρ_pos, x, hx_p0, fun p hp ↦ (hx_mem p hp).symm, hx_uniq,
    fun p hp q hq ↦ ?_⟩
  have hxp_eq : x p = inv (res p (x p)) := by
    have hvi := (hx_mem p hp).2
    have hlin_vi : IsVISolution (fun z ↦ f p₀ x₀ + DF (z - x₀) - res p (x p)) s (x p) := by
      have hsimp : f p₀ x₀ + DF (x p - x₀) - res p (x p) = f p (x p) := by dsimp only [res]; abel
      exact ⟨hvi.1, fun y hy ↦ by dsimp only; rw [hsimp]; exact hvi.2 hy⟩
    exact hinv_unique _ (hres_ball p hp (x p) (hx_mem p hp).1) (x p)
      (closedBall_subset_closedBall hρ_rx (hx_mem p hp).1) hlin_vi
  have hxq_eq : x q = inv (res q (x q)) := by
    have hvi := (hx_mem q hq).2
    have hlin_vi : IsVISolution (fun z ↦ f p₀ x₀ + DF (z - x₀) - res q (x q)) s (x q) := by
      have hsimp : f p₀ x₀ + DF (x q - x₀) - res q (x q) = f q (x q) := by dsimp only [res]; abel
      exact ⟨hvi.1, fun y hy ↦ by dsimp only; rw [hsimp]; exact hvi.2 hy⟩
    exact hinv_unique _ (hres_ball q hq (x q) (hx_mem q hq).1) (x q)
      (closedBall_subset_closedBall hρ_rx (hx_mem q hq).1) hlin_vi
  have hstep : ‖x p - x q‖ ≤ κ * ε * ‖x p - x q‖ + κ * L_p * dist p q := by
    calc ‖x p - x q‖
        = ‖inv (res p (x p)) - inv (res q (x q))‖ := by conv_lhs => rw [hxp_eq, hxq_eq]
      _ ≤ κ * ‖res p (x p) - res q (x q)‖ := hinv_lip _
            (hres_ball p hp (x p) (hx_mem p hp).1) _ (hres_ball q hq (x q) (hx_mem q hq).1)
      _ ≤ κ * (‖res p (x p) - res p (x q)‖ + ‖res p (x q) - res q (x q)‖) := by
            gcongr
            calc ‖res p (x p) - res q (x q)‖
                = ‖(res p (x p) - res p (x q)) + (res p (x q) - res q (x q))‖ := by abel_nf
              _ ≤ ‖res p (x p) - res p (x q)‖ + ‖res p (x q) - res q (x q)‖ := norm_add_le _ _
      _ ≤ κ * (ε * ‖x p - x q‖ + L_p * dist p q) := by
            gcongr
            · exact hres_lip p hp (x p) (hx_mem p hp).1 (x q) (hx_mem q hq).1
            · have heq : res p (x q) - res q (x q) = -(f p (x q) - f q (x q)) := by
                dsimp only [res]; abel
              rw [heq, norm_neg]
              exact hlip_p p (closedBall_subset_closedBall hδ_lin hp)
                q (closedBall_subset_closedBall hδ_lin hq)
                (x q) (closedBall_subset_closedBall hρ_lin (hx_mem q hq).1)
      _ = κ * ε * ‖x p - x q‖ + κ * L_p * dist p q := by ring
  have hmul : (1 - κ * ε) * ‖x p - x q‖ ≤ κ * L_p * dist p q := by linarith
  calc ‖x p - x q‖ ≤ (κ * L_p * dist p q) / (1 - κ * ε) := (le_div_iff₀ h1κe).mpr (by linarith)
    _ = (κ / (1 - κ * ε)) * L_p * dist p q := by ring

/-- **Robinson–Ursescu metric regularity bridge** for convex-graph generalized equations on
arbitrary real Banach spaces (`[robinson1976]`). Applies directly to affine/polyhedral feasibility
perturbations and parametric normal-cone inclusions with closed convex graph. -/
@[main_result, cite robinson1976 "Theorem 2, Metric regularity of nonlinear generalized equations"]
theorem robinson_vi_metric_regularity_of_convex_graph [CompleteSpace E]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : E → Y} {Df : E →L[ℝ] Y} {G : E → Set Y} {x₀ : E}
    (hGclosed : IsClosed {p : E × Y | p.2 ∈ G p.1})
    (hGconv : Convex ℝ {p : E × Y | p.2 ∈ G p.1})
    (h0G : -f x₀ ∈ G x₀)
    (hf : HasStrictFDerivAt f Df x₀)
    (hcore : ConvexAnalysis.IsAlgebraicInterior
      (⋃ x, {y | y - (f x₀ + Df (x - x₀)) ∈ G x}) 0) :
    ∃ κ > 0, ConvexAnalysis.HasMetricRegularityAt (fun x ↦ {y : Y | y - f x ∈ G x}) x₀ 0 κ ∧
      ConvexAnalysis.HasAubinPropertyAt
        (ConvexAnalysis.setInv (fun x ↦ {y : Y | y - f x ∈ G x})) 0 x₀ κ := by
  obtain ⟨κ, hκ, haub⟩ :=
    ConvexAnalysis.robinson_generalized_equation_hasAubinPropertyAt_inv
      hGclosed hGconv h0G hf hcore
  have h0 : (0 : Y) ∈ ({y : Y | y - f x₀ ∈ G x₀} : Set Y) := by
    simpa only [mem_ofPred_eq, zero_sub] using h0G
  exact ⟨κ, hκ,
    (ConvexAnalysis.hasMetricRegularityAt_iff_hasAubinPropertyAt_inv
      (F := fun x ↦ {y : Y | y - f x ∈ G x}) h0 hκ).mpr haub, haub⟩

end OptimizationDynamics.VI
