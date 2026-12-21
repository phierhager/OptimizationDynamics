/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import OptimizationDynamics.Convex.ConicBarriers
public import OptimizationDynamics.Convex.HilbertCones
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# General Conic Primal-Dual Central Paths (`5.07`)

Develops the general theory of primal-dual central paths ([nesterov1994]) for any
`ν`-self-concordant barrier `(F, g, H, D3)` on a convex open domain `dom` in an arbitrary real
Hilbert space `E`, together with exact primal-dual instantiations for SDP (`logDetBarrier`)
and infinite-dimensional Hilbert SOCP (`lorentzBarrier`):

* **Convexity, monotonicity, and uniqueness**: `barrier_firstOrder_le`,
  `centralPath_unique`, `centralPath_cost_antitone`, and `centralPath_barrier_monotone`.
* **Existence on equality-constrained affine slices**: `centralPath_exists` (from compactness of a
  sublevel set on `dom ∩ {x | A x = b}`, returning the unique minimizer and its subspace
  stationarity condition `∀ v, A v = 0 → ⟪t • c + g x*, v⟫_ℝ = 0`).
* **Duality gap, `t → ∞` optimality, and `t → 0⁺` analytic-center convergence**:
  `centralPath_duality_gap_slice`, `centralPath_value_tendsto_opt`, and
  `centralPath_tendsto_analyticCenter` (in the local Dikin metric `localNorm (H x_ac)`).
* **Global Dikin-metric path regularity**: `centralPath_dikin_ratio_le` and
  `centralPath_dikin_lipschitz` (`‖x₂ - x₁‖_{x₁} ≤ 2 √ν |t₂ - t₁| / t₁` for
  `|t₂ - t₁| / t₁ ≤ 1 / (2 √ν)`), valid on arbitrary (even infinite-dimensional) Hilbert spaces.
* **Exact conic primal-dual central paths**: `sdp_primalDual_centralPath`
  (`X * S = (1 / t) I`, gap `|n| / t`) and `socp_primalDual_centralPath`
  (`z ∘ s = (2 / t) e`, gap `2 / t` in any real Hilbert space `H`).
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.ConvexDuality

section GeneralCentralPath

variable {E Y : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private lemma hasDerivAt_mono_Icc {f f' : ℝ → ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' s) s)
    (hnn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ f' s) : MonotoneOn f (Icc 0 1) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs ↦ hnn s (interior_subset hs))

private lemma hasDerivAt_anti_Icc {f f' : ℝ → ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' s) s)
    (hnp : ∀ s ∈ Icc (0 : ℝ) 1, f' s ≤ 0) : AntitoneOn f (Icc 0 1) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs ↦ hnp s (interior_subset hs))

/-- First-order convexity lower bound for a self-concordant function on `dom`. -/
lemma barrier_firstOrder_le {dom : Set E} {F : E → ℝ} {g : E → E}
    {H : E → E →L[ℝ] E} {D3 : E → E → E → E → ℝ}
    (hsc : IsSelfConcordantOn dom F g H D3) {x y : E} (hx : x ∈ dom) (hy : y ∈ dom) :
    F x + ⟪g x, y - x⟫_ℝ ≤ F y := by
  let v := y - x
  have hseg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : x + s • v ∈ dom := by
    have heq : x + s • v = (1 - s) • x + s • y := by dsimp [v]; module
    rw [heq]
    exact hsc.1 hx hy (sub_nonneg.mpr hs.2) hs.1 (by ring)
  let φ : ℝ → ℝ := fun s ↦ F (x + s • v)
  let φ' : ℝ → ℝ := fun s ↦ ⟪g (x + s • v), v⟫_ℝ
  have hφ_d (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt φ (φ' s) s :=
    (hsc.2.2.2.2.1 x hx v s (hseg s hs)).1
  have hφ'_d (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt φ' (⟪H (x + s • v) v, v⟫_ℝ) s := by
    have hf : φ' = fun u ↦ ⟪v, g (x + u • v)⟫_ℝ := funext fun u ↦ real_inner_comm _ _
    have hcomm : ⟪H (x + s • v) v, v⟫_ℝ = ⟪v, H (x + s • v) v⟫_ℝ := real_inner_comm _ _
    rw [hf, hcomm]
    exact (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt s (hsc.2.2.2.2.1 x hx v s (hseg s hs)).2
  have hφ'_mono : MonotoneOn φ' (Icc 0 1) :=
    hasDerivAt_mono_Icc hφ'_d (fun s hs ↦ hsc.2.2.1 _ (hseg s hs) v)
  let ψ : ℝ → ℝ := fun s ↦ φ s - φ' 0 * s
  have hψ_d (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt ψ (φ' s - φ' 0) s := by
    have hl : HasDerivAt (fun u : ℝ ↦ φ' 0 * u) (φ' 0) s := by
      simpa using (hasDerivAt_const s (φ' 0)).fun_mul (hasDerivAt_id s)
    exact (hφ_d s hs).fun_sub hl
  have hψ_mono : MonotoneOn ψ (Icc 0 1) :=
    hasDerivAt_mono_Icc hψ_d fun s hs ↦
      sub_nonneg.mpr (hφ'_mono ⟨le_rfl, zero_le_one⟩ hs hs.1)
  have hle := hψ_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  dsimp [ψ, φ, φ'] at hle
  simp only [zero_smul, add_zero, one_smul, mul_zero, sub_zero, mul_one] at hle
  have hxy : x + v = y := by dsimp [v]; abel
  rw [hxy] at hle
  linarith

/-- Self-concordant monotone gradient lower bound (valid for ALL `r = ‖y - x‖_x ≥ 0`):
`r² / (1 + r) ≤ ⟪g y - g x, y - x⟫_ℝ`. -/
lemma selfConcordant_grad_mono_lb {dom : Set E} {F : E → ℝ} {g : E → E}
    {H : E → E →L[ℝ] E} {D3 : E → E → E → E → ℝ}
    (hsc : IsSelfConcordantOn dom F g H D3) {x y : E} (hx : x ∈ dom) (hy : y ∈ dom) :
    localNormSq (H x) (y - x) / (1 + localNorm (H x) (y - x)) ≤ ⟪g y - g x, y - x⟫_ℝ := by
  set v := y - x
  set r := localNorm (H x) v
  by_cases hv : v = 0
  · rw [show localNormSq (H x) v = 0 by rw [hv, localNormSq, map_zero, inner_zero_left],
      hv, zero_div, inner_zero_right]
  · have hr2_pos : 0 < localNormSq (H x) v := hsc.2.2.2.1 x hx v hv
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
    have hseg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : x + s • v ∈ dom := by
      have heq : x + s • v = (1 - s) • x + s • y := by dsimp [v]; module
      rw [heq]
      exact hsc.1 hx hy (sub_nonneg.mpr hs.2) hs.1 (by ring)
    let φ' : ℝ → ℝ := fun s ↦ ⟪g (x + s • v), v⟫_ℝ
    let φ'' : ℝ → ℝ := fun s ↦ ⟪H (x + s • v) v, v⟫_ℝ
    have hφ'_d (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt φ' (φ'' s) s := by
      have hf : φ' = fun u ↦ ⟪v, g (x + u • v)⟫_ℝ := funext fun u ↦ real_inner_comm _ _
      have hcomm : φ'' s = ⟪v, H (x + s • v) v⟫_ℝ := real_inner_comm _ _
      rw [hf, hcomm]
      exact (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt s (hsc.2.2.2.2.1 x hx v s (hseg s hs)).2
    have hφ''_d (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        HasDerivAt φ'' (D3 (x + s • v) v v v) s :=
      hsc.2.2.2.2.2.1 x hx v v s (hseg s hs)
    have hφ''_pos (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : 0 < φ'' s :=
      hsc.2.2.2.1 _ (hseg s hs) v hv
    let α : ℝ → ℝ := fun s ↦ (Real.sqrt (φ'' s))⁻¹ - s
    have hα_d (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        HasDerivAt α (-(D3 (x + s • v) v v v) / (2 * φ'' s * Real.sqrt (φ'' s)) - 1) s := by
      have hsq_d : HasDerivAt (fun u ↦ Real.sqrt (φ'' u))
          (D3 (x + s • v) v v v / (2 * Real.sqrt (φ'' s))) s :=
        (hφ''_d s hs).sqrt (hφ''_pos s hs).ne'
      have hinv_d : HasDerivAt (fun u ↦ (Real.sqrt (φ'' u))⁻¹)
          (-(D3 (x + s • v) v v v / (2 * Real.sqrt (φ'' s))) / Real.sqrt (φ'' s) ^ 2) s :=
        HasDerivAt.inv hsq_d (Real.sqrt_ne_zero'.mpr (hφ''_pos s hs))
      have hsub := hinv_d.fun_sub (hasDerivAt_id s)
      refine hsub.congr_deriv ?_
      have hsq : Real.sqrt (φ'' s) ^ 2 = φ'' s := Real.sq_sqrt (hφ''_pos s hs).le
      have hrt_ne : Real.sqrt (φ'' s) ≠ 0 := Real.sqrt_ne_zero'.mpr (hφ''_pos s hs)
      rw [hsq]; field_simp [hrt_ne, (hφ''_pos s hs).ne']
    have hα_anti : AntitoneOn α (Icc 0 1) :=
      hasDerivAt_anti_Icc hα_d fun s hs ↦ by
        have hsc_bd := hsc.2.2.2.2.2.2 _ (hseg s hs) v v
        have hbd : -D3 (x + s • v) v v v ≤ 2 * Real.sqrt (φ'' s) * φ'' s := by
          have h1 : |D3 (x + s • v) v v v| ≤ 2 * Real.sqrt (φ'' s) * φ'' s := hsc_bd
          linarith [(abs_le.mp h1).1]
        have hden_pos : 0 < 2 * φ'' s * Real.sqrt (φ'' s) :=
          mul_pos (mul_pos two_pos (hφ''_pos s hs)) (Real.sqrt_pos.mpr (hφ''_pos s hs))
        have hfrac : -D3 (x + s • v) v v v / (2 * φ'' s * Real.sqrt (φ'' s)) ≤ 1 := by
          rw [div_le_one hden_pos]; linarith
        linarith
    have hφ''_lb (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        r ^ 2 / (1 + s * r) ^ 2 ≤ φ'' s := by
      have hle := hα_anti ⟨le_rfl, zero_le_one⟩ hs hs.1
      dsimp only [α] at hle
      have hα0 : (Real.sqrt (φ'' 0))⁻¹ = r⁻¹ := by
        simp [φ'', r, localNorm, localNormSq]
      rw [sub_zero, hα0] at hle
      have hrt_le : (Real.sqrt (φ'' s))⁻¹ ≤ (1 + s * r) / r := by
        have hrew : r⁻¹ + s = (1 + s * r) / r := by field_simp [hr_pos.ne']
        linarith
      have h1sr_pos : 0 < 1 + s * r := by nlinarith [hs.1]
      have hrt_pos : 0 < Real.sqrt (φ'' s) := Real.sqrt_pos.mpr (hφ''_pos s hs)
      have hge : r / (1 + s * r) ≤ Real.sqrt (φ'' s) := by
        have h1 : (Real.sqrt (φ'' s))⁻¹ ≤ (r / (1 + s * r))⁻¹ := by
          simpa [inv_div] using hrt_le
        exact (inv_le_inv₀ hrt_pos (div_pos hr_pos h1sr_pos)).mp h1
      have hsq := pow_le_pow_left₀ (div_nonneg hr_pos.le h1sr_pos.le) hge 2
      rwa [div_pow, Real.sq_sqrt (hφ''_pos s hs).le] at hsq
    let β : ℝ → ℝ := fun s ↦ φ' s - r ^ 2 * s / (1 + s * r)
    have hβ_d (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        HasDerivAt β (φ'' s - r ^ 2 / (1 + s * r) ^ 2) s := by
      have h1sr_ne : 1 + s * r ≠ 0 := by nlinarith [hs.1]
      have hnum : HasDerivAt (fun u : ℝ ↦ r ^ 2 * u) (r ^ 2) s := by
        simpa using (hasDerivAt_const s (r ^ 2)).fun_mul (hasDerivAt_id s)
      have hden : HasDerivAt (fun u : ℝ ↦ 1 + u * r) r s := by
        refine ((hasDerivAt_const s (1 : ℝ)).fun_add
          ((hasDerivAt_id s).fun_mul (hasDerivAt_const s r))).congr_deriv ?_; ring
      have hq : HasDerivAt (fun u : ℝ ↦ r ^ 2 * u / (1 + u * r)) (r ^ 2 / (1 + s * r) ^ 2) s :=
        (hnum.fun_div hden h1sr_ne).congr_deriv (by congr 1; ring)
      exact (hφ'_d s hs).fun_sub hq
    have hβ_mono : MonotoneOn β (Icc 0 1) :=
      hasDerivAt_mono_Icc hβ_d fun s hs ↦ sub_nonneg.mpr (hφ''_lb s hs)
    have hend := hβ_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    dsimp [β, φ'] at hend
    have hxy : x + v = y := by dsimp [v]; abel
    simp only [zero_smul, add_zero, one_smul, hxy, mul_zero, zero_div, sub_zero, mul_one,
      one_mul] at hend
    have hr_sq : r ^ 2 = localNormSq (H x) v := Real.sq_sqrt hr2_pos.le
    rw [← hr_sq]
    rw [inner_sub_left]
    linarith

/-- Self-concordant Hessian strict positivity yields a strictly positive gradient gap for distinct
points in `dom`. -/
lemma selfConcordant_grad_strict_mono {dom : Set E} {F : E → ℝ} {g : E → E}
    {H : E → E →L[ℝ] E} {D3 : E → E → E → E → ℝ}
    (hsc : IsSelfConcordantOn dom F g H D3) {x y : E} (hx : x ∈ dom) (hy : y ∈ dom)
    (hne : x ≠ y) :
    0 < ⟪g y - g x, y - x⟫_ℝ := by
  have hsub_ne : y - x ≠ 0 := sub_ne_zero.mpr hne.symm
  have hpos : 0 < localNormSq (H x) (y - x) := hsc.2.2.2.1 x hx (y - x) hsub_ne
  have hden : 0 < 1 + localNorm (H x) (y - x) := by
    have hnn : 0 ≤ localNorm (H x) (y - x) := Real.sqrt_nonneg _
    linarith
  exact (div_pos hpos hden).trans_le (selfConcordant_grad_mono_lb hsc hx hy)

/-- Predicate stating that `x ∈ dom` is a point on the equality-constrained barrier central path
at parameter `t ≥ 0`: `A x = b` and `t • c + g x` is orthogonal to `ker A`. -/
def IsCentralPathPoint (dom : Set E) (g : E → E) (A : E →L[ℝ] Y) (b : Y) (c : E)
    (t : ℝ) (x : E) : Prop :=
  x ∈ dom ∧ A x = b ∧ ∀ v : E, A v = 0 → ⟪t • c + g x, v⟫_ℝ = 0

/-- **Uniqueness of central-path points (`5.07`, [nesterov1994], Section 3.1).** For any `t ≥ 0`
and any self-concordant barrier on `dom`, the equality-constrained central-path point `x*(t)` is
unique.

This formalization differs from [nesterov1994] Section 3.1 by deriving uniqueness directly from
the explicit `IsSelfConcordantOn` interface on an arbitrary Hilbert space `E` and continuous
linear equality constraint `A x = b` without assuming finite dimension or nondegeneracy. -/
@[main_result, cite nesterov1994
  "Section 3.1, uniqueness of the self-concordant central path" (relation := adapted)]
theorem centralPath_unique {dom : Set E} {F : E → ℝ} {g : E → E}
    {H : E → E →L[ℝ] E} {D3 : E → E → E → E → ℝ}
    (hsc : IsSelfConcordantOn dom F g H D3) (A : E →L[ℝ] Y) (b : Y) (c : E)
    {t : ℝ} (_ht : 0 ≤ t) {x₁ x₂ : E}
    (hx₁ : IsCentralPathPoint dom g A b c t x₁)
    (hx₂ : IsCentralPathPoint dom g A b c t x₂) :
    x₁ = x₂ := by
  by_contra hne
  have hAv : A (x₂ - x₁) = 0 := by rw [map_sub, hx₂.2.1, hx₁.2.1, sub_self]
  have h1 := hx₁.2.2 (x₂ - x₁) hAv
  have h2 := hx₂.2.2 (x₂ - x₁) hAv
  rw [inner_add_left] at h1 h2
  have hdiff : ⟪g x₂ - g x₁, x₂ - x₁⟫_ℝ = 0 := by
    rw [inner_sub_left]; linarith
  have hpos := selfConcordant_grad_strict_mono hsc hx₁.1 hx₂.1 hne
  linarith

/-- **Objective monotonicity along the central path (`5.07`).**
For `0 ≤ t₁ ≤ t₂`, `⟪c, x*(t₂)⟫_ℝ ≤ ⟪c, x*(t₁)⟫_ℝ`. -/
theorem centralPath_cost_antitone {dom : Set E} {F : E → ℝ} {g : E → E}
    {H : E → E →L[ℝ] E} {D3 : E → E → E → E → ℝ}
    (hsc : IsSelfConcordantOn dom F g H D3) (A : E →L[ℝ] Y) (b : Y) (c : E)
    {t₁ t₂ : ℝ} (hlt : t₁ < t₂) {x₁ x₂ : E}
    (hx₁ : IsCentralPathPoint dom g A b c t₁ x₁)
    (hx₂ : IsCentralPathPoint dom g A b c t₂ x₂) :
    ⟪c, x₂⟫_ℝ ≤ ⟪c, x₁⟫_ℝ := by
  have hAv : A (x₂ - x₁) = 0 := by rw [map_sub, hx₂.2.1, hx₁.2.1, sub_self]
  have h1 := hx₁.2.2 (x₂ - x₁) hAv
  have h2 := hx₂.2.2 (x₂ - x₁) hAv
  rw [inner_add_left, real_inner_smul_left] at h1 h2
  have hmono : 0 ≤ ⟪g x₂ - g x₁, x₂ - x₁⟫_ℝ := by
    by_cases heq : x₁ = x₂
    · rw [heq, sub_self, inner_zero_left]
    · exact (selfConcordant_grad_strict_mono hsc hx₁.1 hx₂.1 heq).le
  rw [inner_sub_left] at hmono
  have hmul : 0 ≤ (t₂ - t₁) * ⟪c, x₁ - x₂⟫_ℝ := by
    rw [inner_sub_right]
    have hc_eq : ⟪c, x₂ - x₁⟫_ℝ = ⟪c, x₂⟫_ℝ - ⟪c, x₁⟫_ℝ := inner_sub_right _ _ _
    nlinarith
  have hsub := nonneg_of_mul_nonneg_right hmul (sub_pos.mpr hlt)
  rw [inner_sub_right] at hsub
  linarith

/-- **Barrier monotonicity along the central path (`5.07`).**
For `0 ≤ t₁ ≤ t₂`, `F (x*(t₁)) ≤ F (x*(t₂))`. -/
theorem centralPath_barrier_monotone {dom : Set E} {F : E → ℝ} {g : E → E}
    {H : E → E →L[ℝ] E} {D3 : E → E → E → E → ℝ}
    (hsc : IsSelfConcordantOn dom F g H D3) (A : E →L[ℝ] Y) (b : Y) (c : E)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hlt : t₁ < t₂) {x₁ x₂ : E}
    (hx₁ : IsCentralPathPoint dom g A b c t₁ x₁)
    (hx₂ : IsCentralPathPoint dom g A b c t₂ x₂) :
    F x₁ ≤ F x₂ := by
  have hcost := centralPath_cost_antitone hsc A b c hlt hx₁ hx₂
  have hfo := barrier_firstOrder_le hsc hx₁.1 hx₂.1
  have hAv : A (x₂ - x₁) = 0 := by rw [map_sub, hx₂.2.1, hx₁.2.1, sub_self]
  have h1 := hx₁.2.2 (x₂ - x₁) hAv
  rw [inner_add_left, real_inner_smul_left, inner_sub_right] at h1
  nlinarith

/-- **Optimality of a central-path point for the penalized objective `t ⟪c, x⟫ + F x`.** -/
lemma centralPath_isMin {dom : Set E} {F : E → ℝ} {g : E → E}
    {H : E → E →L[ℝ] E} {D3 : E → E → E → E → ℝ}
    (hsc : IsSelfConcordantOn dom F g H D3) (A : E →L[ℝ] Y) (b : Y) (c : E)
    {t : ℝ} {xStar : E} (hx : IsCentralPathPoint dom g A b c t xStar)
    {x : E} (hx_dom : x ∈ dom) (hx_eq : A x = b) :
    t * ⟪c, xStar⟫_ℝ + F xStar ≤ t * ⟪c, x⟫_ℝ + F x := by
  have hfo := barrier_firstOrder_le hsc hx.1 hx_dom
  have hAv : A (x - xStar) = 0 := by rw [map_sub, hx_eq, hx.2.1, sub_self]
  have hstat := hx.2.2 (x - xStar) hAv
  rw [inner_add_left, real_inner_smul_left, inner_sub_right] at hstat
  linarith

/-- **Existence and uniqueness of general conic central-path points (`5.07`).**
On an open convex domain `dom` in any real Hilbert space `E`, if a sublevel set of
`Φ_t(x) = t ⟪c, x⟫_ℝ + F x` on `{x ∈ dom | A x = b}` is nonempty and compact and `F` is
continuous on `dom`, then `Φ_t` attains a unique global minimizer `x*(t)` satisfying the
subspace central-path stationarity condition `∀ v, A v = 0 → ⟪t • c + g x*(t), v⟫_ℝ = 0`.

This formalization differs from [nesterov1994] Section 3.1 by assuming compactness of a single
sublevel slice directly, allowing arbitrary (possibly infinite-dimensional) real Hilbert spaces
`E` and `Y` without finite dimensionality or surjectivity of `A`. -/
@[main_result, cite nesterov1994
  "Section 3.1, existence and uniqueness of the conic central path" (relation := adapted)]
theorem centralPath_exists {dom : Set E} {F : E → ℝ} {g : E → E}
    {H : E → E →L[ℝ] E} {D3 : E → E → E → E → ℝ}
    (hsc : IsSelfConcordantOn dom F g H D3) (hopen : IsOpen dom)
    (hcont : ContinuousOn F dom) (A : E →L[ℝ] Y) (b : Y) (c : E)
    {t : ℝ} (ht : 0 ≤ t) {x₀ : E} (hx₀_dom : x₀ ∈ dom) (hx₀_eq : A x₀ = b)
    (hsub_compact : IsCompact
      {x ∈ dom | A x = b ∧ t * ⟪c, x⟫_ℝ + F x ≤ t * ⟪c, x₀⟫_ℝ + F x₀}) :
    ∃! xStar : E, IsCentralPathPoint dom g A b c t xStar := by
  let Φ : E → ℝ := fun x ↦ t * ⟪c, x⟫_ℝ + F x
  let S : Set E := {x ∈ dom | A x = b ∧ Φ x ≤ Φ x₀}
  have hS_ne : S.Nonempty := ⟨x₀, hx₀_dom, hx₀_eq, le_rfl⟩
  have hΦ_cont : ContinuousOn Φ S := by
    refine ContinuousOn.add ?_ (hcont.mono fun x hx ↦ hx.1)
    exact continuousOn_const.mul ((continuous_const.inner continuous_id).continuousOn)
  obtain ⟨xStar, hxStar_S, hxStar_min⟩ := hsub_compact.exists_isMinOn hS_ne hΦ_cont
  have hxStar_all (x : E) (hx_dom : x ∈ dom) (hx_eq : A x = b) : Φ xStar ≤ Φ x := by
    by_cases hle : Φ x ≤ Φ x₀
    · exact hxStar_min ⟨hx_dom, hx_eq, hle⟩
    · exact hxStar_S.2.2.trans (le_of_not_ge hle)
  have hxStar_cp : IsCentralPathPoint dom g A b c t xStar := by
    refine ⟨hxStar_S.1, hxStar_S.2.1, fun v hv ↦ ?_⟩
    have hnhds : dom ∈ 𝓝 xStar := hopen.mem_nhds hxStar_S.1
    have hev : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), xStar + s • v ∈ dom := by
      have hc : Continuous (fun s : ℝ ↦ xStar + s • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact hc.continuousAt.eventually (by simpa using hnhds)
    have hloc : IsLocalMin (fun s : ℝ ↦ Φ (xStar + s • v)) 0 := by
      filter_upwards [hev] with s hs
      have hfeas : A (xStar + s • v) = b := by
        rw [map_add, map_smul, hv, smul_zero, add_zero, hxStar_S.2.1]
      simpa using hxStar_all (xStar + s • v) hs hfeas
    have hd : HasDerivAt (fun s : ℝ ↦ Φ (xStar + s • v)) ⟪t • c + g xStar, v⟫_ℝ 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ t * ⟪c, xStar + s • v⟫_ℝ) (t * ⟪c, v⟫_ℝ) 0 := by
        have heq : (fun s : ℝ ↦ t * ⟪c, xStar + s • v⟫_ℝ) =
            fun s : ℝ ↦ t * (⟪c, xStar⟫_ℝ + s * ⟪c, v⟫_ℝ) := funext fun s ↦ by
          rw [inner_add_right, real_inner_smul_right]
        rw [heq]
        exact (((hasDerivAt_const (0 : ℝ) ⟪c, xStar⟫_ℝ).fun_add
          ((hasDerivAt_id (0 : ℝ)).mul_const ⟪c, v⟫_ℝ)).const_mul t).congr_deriv (by ring)
      have hF : HasDerivAt (fun s : ℝ ↦ F (xStar + s • v)) ⟪g xStar, v⟫_ℝ 0 := by
        simpa using (hsc.2.2.2.2.1 xStar hxStar_S.1 v 0 (by simpa using hxStar_S.1)).1
      refine (hlin.fun_add hF).congr_deriv ?_
      rw [inner_add_left, real_inner_smul_left]
    exact hloc.hasDerivAt_eq_zero hd
  exact ⟨xStar, hxStar_cp, fun x' hx' ↦ centralPath_unique hsc A b c ht hx' hxStar_cp⟩

/-- **Subspace-constrained central-path duality gap bound (`5.07`).**
For any `ν`-self-concordant barrier and any feasible `y ∈ dom` with `A y = b`,
`⟪c, x*(t) - y⟫_ℝ ≤ ν / t`.

This formalization differs from [nesterov1994] Proposition 3.1.1 by working directly with
subspace-orthogonal stationarity `∀ v, A v = 0 → ⟪t • c + g x*, v⟫_ℝ = 0` on an arbitrary
(possibly infinite-dimensional) real Hilbert space `E`. -/
@[main_result, cite nesterov1994
  "Proposition 3.1.1, constrained central-path duality gap <= nu/t" (relation := adapted)]
theorem centralPath_duality_gap_slice {ν : ℝ} {dom : Set E} {F : E → ℝ} {g : E → E}
    {H : E → E →L[ℝ] E} {D3 : E → E → E → E → ℝ}
    (hb : IsSelfConcordantBarrier ν dom F g H D3) (A : E →L[ℝ] Y) (b : Y) (c : E)
    {t : ℝ} (ht : 0 < t) {xStar y : E}
    (hx : IsCentralPathPoint dom g A b c t xStar)
    (hy_dom : y ∈ dom) (hy_eq : A y = b) :
    ⟪c, xStar - y⟫_ℝ ≤ ν / t := by
  have hAv : A (y - xStar) = 0 := by rw [map_sub, hy_eq, hx.2.1, sub_self]
  have hstat := hx.2.2 (y - xStar) hAv
  rw [inner_add_left, real_inner_smul_left, inner_sub_right] at hstat
  have hscaled : t * ⟪c, xStar - y⟫_ℝ = ⟪g xStar, y - xStar⟫_ℝ := by
    rw [inner_sub_right]; linarith
  rw [le_div_iff₀ ht, mul_comm, hscaled]
  exact barrier_gradient_bound hb hx.1 hy_dom

/-- **Convergence of central-path objective values to the primal optimum as `t → ∞` (`5.07`).** -/
theorem centralPath_value_tendsto_opt {ν : ℝ} {dom : Set E} {F : E → ℝ} {g : E → E}
    {H : E → E →L[ℝ] E} {D3 : E → E → E → E → ℝ}
    (hb : IsSelfConcordantBarrier ν dom F g H D3) (A : E →L[ℝ] Y) (b : Y) (c : E)
    {x : ℝ → E} (hcp : ∀ t : ℝ, 0 < t → IsCentralPathPoint dom g A b c t (x t))
    {p : ℝ} (hp_lb : ∀ y ∈ dom, A y = b → p ≤ ⟪c, y⟫_ℝ)
    (hp_inf : ∀ ε > 0, ∃ y ∈ dom, A y = b ∧ ⟪c, y⟫_ℝ < p + ε) :
    Tendsto (fun t : ℝ ↦ ⟪c, x t⟫_ℝ) atTop (𝓝 p) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, hy_dom, hy_eq, hy_lt⟩ := hp_inf (ε / 2) (half_pos hε)
  refine ⟨2 * (ν + 1) / ε, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := by
    have : 0 < 2 * (ν + 1) / ε := by
      have hν := hb.1; positivity
    exact this.trans_le ht
  have hlo : p ≤ ⟪c, x t⟫_ℝ := hp_lb (x t) (hcp t ht_pos).1 (hcp t ht_pos).2.1
  have hgap := centralPath_duality_gap_slice hb A b c ht_pos (hcp t ht_pos) hy_dom hy_eq
  rw [inner_sub_right] at hgap
  have hν_div : ν / t < ε / 2 := by
    rw [div_lt_div_iff₀ ht_pos two_pos]
    have hmul : 2 * (ν + 1) ≤ t * ε := (div_le_iff₀ hε).mp ht
    linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

/-- **Analytic-center convergence as `t → 0⁺` in the local Dikin metric (`5.07`).**
If `x_ac` is the unique analytic center (`t = 0`) and the primal objective is bounded below on
the feasible slice (`∀ y ∈ dom, A y = b → p_lb ≤ ⟪c, y⟫_ℝ`), then
`localNorm (H x_ac) (x t - x_ac) → 0` as `t → 0⁺` on any real Hilbert space `E`.

This formalization differs from [nesterov1994] Section 3.1 by proving explicit Dikin-metric
convergence directly from the self-concordant monotone gradient lower bound without requiring
finite dimensionality. -/
@[main_result, cite nesterov1994
  "Section 3.1, central-path convergence to the analytic center" (relation := adapted)]
theorem centralPath_tendsto_analyticCenter {ν : ℝ} {dom : Set E} {F : E → ℝ} {g : E → E}
    {H : E → E →L[ℝ] E} {D3 : E → E → E → E → ℝ}
    (hb : IsSelfConcordantBarrier ν dom F g H D3) (A : E →L[ℝ] Y) (b : Y) (c : E)
    {x : ℝ → E} (hcp : ∀ t : ℝ, 0 < t → IsCentralPathPoint dom g A b c t (x t))
    {x_ac : E} (hac : IsCentralPathPoint dom g A b c 0 x_ac)
    {p_lb : ℝ} (hp_lb : ∀ y ∈ dom, A y = b → p_lb ≤ ⟪c, y⟫_ℝ) :
    Tendsto (fun t : ℝ ↦ localNorm (H x_ac) (x t - x_ac)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  set M : ℝ := ⟪c, x_ac⟫_ℝ - p_lb
  have hM_nn : 0 ≤ M := sub_nonneg.mpr (hp_lb x_ac hac.1 hac.2.1)
  have hbound (t : ℝ) (ht : 0 < t) :
      localNorm (H x_ac) (x t - x_ac) ^ 2 / (1 + localNorm (H x_ac) (x t - x_ac)) ≤ t * M := by
    have hxt := hcp t ht
    set v := x t - x_ac
    have hAv : A v = 0 := by rw [map_sub, hxt.2.1, hac.2.1, sub_self]
    have hstat_t := hxt.2.2 v hAv
    have hstat_0 := hac.2.2 v hAv
    rw [inner_add_left, real_inner_smul_left] at hstat_t
    simp only [zero_smul, zero_add] at hstat_0
    have hmono := selfConcordant_grad_mono_lb hb.2.1 hac.1 hxt.1
    rw [inner_sub_left] at hmono
    have hrew : ⟪c, x_ac - x t⟫_ℝ = -⟪c, v⟫_ℝ := by
      dsimp [v]; rw [← inner_neg_right, neg_sub]
    have hcost_le : ⟪c, x_ac - x t⟫_ℝ ≤ M := by
      rw [inner_sub_right]
      linarith [hp_lb (x t) hxt.1 hxt.2.1]
    have hr_sq : localNorm (H x_ac) v ^ 2 = localNormSq (H x_ac) v :=
      Real.sq_sqrt (hb.2.1.2.2.1 x_ac hac.1 v)
    rw [hr_sq]
    have hle1 : localNormSq (H x_ac) v / (1 + localNorm (H x_ac) v) ≤ t * ⟪c, x_ac - x t⟫_ℝ := by
      rw [hrew]; linarith
    exact hle1.trans (mul_le_mul_of_nonneg_left hcost_le ht.le)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let δ : ℝ := min (ε / (2 * (M + 1))) (ε ^ 2 / (2 * (M + 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ_pos, fun t ht_pos ht_dist ↦ ?_⟩
  have ht0 : 0 < t := ht_pos
  have ht_lt : t < δ := by simpa [Real.dist_eq, abs_of_pos ht0] using ht_dist
  set r := localNorm (H x_ac) (x t - x_ac)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hbd : r ^ 2 / (1 + r) ≤ t * M := hbound t ht0
  have htm_lt1 : t * M < ε / 2 := by
    have h1 : t < ε / (2 * (M + 1)) := ht_lt.trans_le (min_le_left _ _)
    calc t * M ≤ t * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
      _ < (ε / (2 * (M + 1))) * (M + 1) := mul_lt_mul_of_pos_right h1 (by linarith)
      _ = ε / 2 := by field_simp [show M + 1 ≠ 0 by linarith]
  have htm_lt2 : t * M < ε ^ 2 / 2 := by
    have h1 : t < ε ^ 2 / (2 * (M + 1)) := ht_lt.trans_le (min_le_right _ _)
    calc t * M ≤ t * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
      _ < (ε ^ 2 / (2 * (M + 1))) * (M + 1) := mul_lt_mul_of_pos_right h1 (by linarith)
      _ = ε ^ 2 / 2 := by field_simp [show M + 1 ≠ 0 by linarith]
  have hlt : r < ε := by
    by_contra hge
    push Not at hge
    have hr_pos : 0 < r := hε.trans_le hge
    have h1 : r ^ 2 ≤ (t * M) * (1 + r) := (div_le_iff₀ (by linarith : 0 < 1 + r)).mp hbd
    rcases le_total r 1 with hle1 | hge1
    · nlinarith [mul_le_mul_of_nonneg_left hle1 (mul_nonneg ht0.le hM_nn)]
    · have h2 : r / 2 ≤ r ^ 2 / (1 + r) := by
        rw [div_le_div_iff₀ two_pos (by linarith : 0 < 1 + r)]
        nlinarith
      linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hr_nn]
  exact hlt

/-- **Global Dikin-metric Lipschitz regularity of the central path (`5.07`).**
For any two central-path points `x₁ = x*(t₁)` and `x₂ = x*(t₂)` (`t₁, t₂ > 0`), letting
`r = localNorm (H x₁) (x₂ - x₁)`, we have the sharp bound
`r / (1 + r) ≤ √ν * |t₂ - t₁| / t₁`.

This formalization differs from [nesterov1994] Section 3.1 by proving an explicit global
Dikin-metric ratio bound on arbitrary real Hilbert spaces directly from the monotone gradient
lower bound without invoking an implicit function theorem. -/
@[main_result, cite nesterov1994
  "Section 3.1, Dikin-metric regularity of the central path" (relation := adapted)]
theorem centralPath_dikin_ratio_le {ν : ℝ} {dom : Set E} {F : E → ℝ} {g : E → E}
    {H : E → E →L[ℝ] E} {D3 : E → E → E → E → ℝ}
    (hb : IsSelfConcordantBarrier ν dom F g H D3) (A : E →L[ℝ] Y) (b : Y) (c : E)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) {x₁ x₂ : E}
    (hx₁ : IsCentralPathPoint dom g A b c t₁ x₁)
    (hx₂ : IsCentralPathPoint dom g A b c t₂ x₂) :
    localNorm (H x₁) (x₂ - x₁) / (1 + localNorm (H x₁) (x₂ - x₁)) ≤
      Real.sqrt ν * |t₂ - t₁| / t₁ := by
  set v := x₂ - x₁
  set r := localNorm (H x₁) v
  by_cases hr0 : r = 0
  · rw [hr0, zero_div]; positivity
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
    have hAv : A v = 0 := by rw [map_sub, hx₂.2.1, hx₁.2.1, sub_self]
    have hstat₁ := hx₁.2.2 v hAv
    have hstat₂ := hx₂.2.2 v hAv
    rw [inner_add_left, real_inner_smul_left] at hstat₁ hstat₂
    have hmono := selfConcordant_grad_mono_lb hb.2.1 hx₁.1 hx₂.1
    rw [inner_sub_left] at hmono
    have hgd : ⟪g x₂ - g x₁, v⟫_ℝ = ((t₂ - t₁) / t₁) * ⟪g x₁, v⟫_ℝ := by
      rw [inner_sub_left]
      have hcv : ⟪c, v⟫_ℝ = -(⟪g x₁, v⟫_ℝ / t₁) := by
        field_simp [ht₁.ne']; linarith
      have : ⟪g x₂, v⟫_ℝ - ⟪g x₁, v⟫_ℝ = -(t₂ - t₁) * ⟪c, v⟫_ℝ := by linarith
      rw [this, hcv]; field_simp [ht₁.ne']
    have hr_sq : r ^ 2 = localNormSq (H x₁) v :=
      Real.sq_sqrt (hb.2.1.2.2.1 x₁ hx₁.1 v)
    have hgv_le : |⟪g x₁, v⟫_ℝ| ≤ Real.sqrt ν * r := by
      have hbar := hb.2.2 x₁ hx₁.1 v
      have hsq : |⟪g x₁, v⟫_ℝ| ^ 2 ≤ (Real.sqrt ν * r) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt hb.1, hr_sq]
        exact hbar
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq
    have hmono' : r ^ 2 / (1 + r) ≤ ((t₂ - t₁) / t₁) * ⟪g x₁, v⟫_ℝ := by
      rw [hr_sq]
      rw [inner_sub_left] at hgd
      linarith
    have hrhs : ((t₂ - t₁) / t₁) * ⟪g x₁, v⟫_ℝ ≤ (|t₂ - t₁| / t₁) * (Real.sqrt ν * r) := by
      calc ((t₂ - t₁) / t₁) * ⟪g x₁, v⟫_ℝ
          ≤ |((t₂ - t₁) / t₁) * ⟪g x₁, v⟫_ℝ| := le_abs_self _
        _ = (|t₂ - t₁| / t₁) * |⟪g x₁, v⟫_ℝ| := by rw [abs_mul, abs_div, abs_of_pos ht₁]
        _ ≤ (|t₂ - t₁| / t₁) * (Real.sqrt ν * r) :=
            mul_le_mul_of_nonneg_left hgv_le (by positivity)
    have hcomb : r * (r / (1 + r)) ≤ r * (Real.sqrt ν * |t₂ - t₁| / t₁) := by
      have hl : r * (r / (1 + r)) = r ^ 2 / (1 + r) := by ring
      have hrr : r * (Real.sqrt ν * |t₂ - t₁| / t₁) =
          (|t₂ - t₁| / t₁) * (Real.sqrt ν * r) := by ring
      rw [hl, hrr]
      exact hmono'.trans hrhs
    exact le_of_mul_le_mul_left hcomb hr_pos

/-- Corollary: local Dikin-metric Lipschitz bound `‖x*(t₂) - x*(t₁)‖_{x*(t₁)} ≤ 2√ν |t₂ - t₁| / t₁`
whenever `√ν |t₂ - t₁| / t₁ ≤ 1 / 2`. -/
theorem centralPath_dikin_lipschitz {ν : ℝ} {dom : Set E} {F : E → ℝ} {g : E → E}
    {H : E → E →L[ℝ] E} {D3 : E → E → E → E → ℝ}
    (hb : IsSelfConcordantBarrier ν dom F g H D3) (A : E →L[ℝ] Y) (b : Y) (c : E)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) {x₁ x₂ : E}
    (hx₁ : IsCentralPathPoint dom g A b c t₁ x₁)
    (hx₂ : IsCentralPathPoint dom g A b c t₂ x₂)
    (hsmall : Real.sqrt ν * |t₂ - t₁| / t₁ ≤ 1 / 2) :
    localNorm (H x₁) (x₂ - x₁) ≤ 2 * Real.sqrt ν * |t₂ - t₁| / t₁ := by
  set r := localNorm (H x₁) (x₂ - x₁)
  set δ := Real.sqrt ν * |t₂ - t₁| / t₁
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hrat := centralPath_dikin_ratio_le hb A b c ht₁ hx₁ hx₂
  have hmul : r ≤ δ * (1 + r) := (div_le_iff₀ (by linarith : 0 < 1 + r)).mp hrat
  have h2 : 2 * Real.sqrt ν * |t₂ - t₁| / t₁ = 2 * δ := by dsimp [δ]; ring
  rw [h2]
  nlinarith

end GeneralCentralPath

section ConicCentralPaths

/-- **Exact primal-dual central path for semidefinite programming (`5.07`).**
Along the log-det barrier central path `t • C - 𝒜.adjoint (t • y) - X⁻¹ = 0` with `X ≻ 0`,
`𝒜 X = b`, and `𝒜.adjoint y + S = C`, the pair satisfies the exact complementarity equation
`X.val * S.val = (1 / t) • 1` and exact duality gap `⟪C, X⟫_ℝ - ⟪b, y⟫_ℝ = |n| / t`
([nesterov1994], Section 5.4.5). -/
@[main_result, cite nesterov1994
  "Section 5.4.5, SDP primal-dual central path X S = (1/t) I" (relation := exact)]
theorem sdp_primalDual_centralPath {n : Type*} [Fintype n] [DecidableEq n]
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (𝒜 : SymMatrix n →L[ℝ] Y) (b : Y) (C : SymMatrix n)
    {t : ℝ} (ht : 0 < t) {X S : SymMatrix n} {y : Y}
    (hX_pd : X.val.PosDef) (hprimal : 𝒜 X = b) (hdual : 𝒜.adjoint y + S = C)
    (hcp : t • C - 𝒜.adjoint (t • y) + logDetBarrierGrad X = 0) :
    X.val * S.val = (1 / t) • (1 : Matrix n n ℝ) ∧
      ⟪C, X⟫_ℝ - ⟪b, y⟫_ℝ = (Fintype.card n : ℝ) / t := by
  have hS_eq : t • S = symInv X := by
    have h1 : t • (C - 𝒜.adjoint y) = t • S := by
      rw [show C - 𝒜.adjoint y = S from sub_eq_of_eq_add' hdual.symm]
    have h2 : t • (C - 𝒜.adjoint y) = t • C - 𝒜.adjoint (t • y) := by
      rw [smul_sub, map_smul]
    have h3 : t • C - 𝒜.adjoint (t • y) = -logDetBarrierGrad X :=
      eq_neg_of_add_eq_zero_left hcp
    rw [← h1, h2, h3, logDetBarrierGrad, neg_neg]
  have hXS : X.val * S.val = (1 / t) • (1 : Matrix n n ℝ) := by
    have hmul : t • (X.val * S.val) = 1 := by
      have hSval : t • S.val = X.val⁻¹ := congrArg SymMatrix.val hS_eq
      rw [← Matrix.mul_smul, hSval, Matrix.mul_nonsing_inv X.val
        (isUnit_iff_ne_zero.mpr hX_pd.det_pos.ne')]
    calc X.val * S.val
        = t⁻¹ • (t • (X.val * S.val)) := by rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      _ = (1 / t) • (1 : Matrix n n ℝ) := by rw [hmul, one_div]
  refine ⟨hXS, ?_⟩
  have hgap : ⟪C, X⟫_ℝ - ⟪b, y⟫_ℝ = ⟪X, S⟫_ℝ := by
    calc ⟪C, X⟫_ℝ - ⟪b, y⟫_ℝ
        = ⟪𝒜.adjoint y + S, X⟫_ℝ - ⟪𝒜 X, y⟫_ℝ := by rw [hdual, hprimal]
      _ = ⟪𝒜.adjoint y, X⟫_ℝ + ⟪S, X⟫_ℝ - ⟪𝒜 X, y⟫_ℝ := by rw [inner_add_left]
      _ = ⟪y, 𝒜 X⟫_ℝ + ⟪S, X⟫_ℝ - ⟪𝒜 X, y⟫_ℝ := by rw [ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪X, S⟫_ℝ := by rw [real_inner_comm y (𝒜 X), real_inner_comm S X]; ring
  rw [hgap, SymMatrix.inner_eq_trace, hXS, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  ring

/-- **Exact primal-dual central path for infinite-dimensional Hilbert SOCP (`5.07`).**
Along the Lorentz barrier central path on `WithLp 2 (ℝ × H)` for any real Hilbert space `H`,
the pair `(z, s)` satisfies the exact Jordan complementarity equation `z ∘ s = (2 / t) e`
and exact duality gap `⟪c, z⟫_ℝ - ⟪b, y⟫_ℝ = 2 / t` ([nesterov1994], Section 5.4.3). -/
@[main_result, cite nesterov1994
  "Section 5.4.3, SOCP primal-dual central path z o s = (2/t) e" (relation := exact)]
theorem socp_primalDual_centralPath
    {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (𝒜 : WithLp 2 (ℝ × H) →L[ℝ] Y) (b : Y) (c : WithLp 2 (ℝ × H))
    {t : ℝ} (ht : 0 < t) {z s : WithLp 2 (ℝ × H)} {y : Y}
    (hz : z ∈ lorentzOpenCone H) (hprimal : 𝒜 z = b) (hdual : 𝒜.adjoint y + s = c)
    (hcp : t • c - 𝒜.adjoint (t • y) + lorentzBarrierGrad z = 0) :
    socMul z s = (2 / t) • socUnit H ∧ ⟪c, z⟫_ℝ - ⟪b, y⟫_ℝ = 2 / t := by
  have hs_pos : 0 < lorentzInner z z := lorentzInner_pos_of_mem hz
  have hs_eq : s = (2 / (t * lorentzInner z z)) • lorentzFlip z := by
    have h1 : t • (c - 𝒜.adjoint y) = t • s := by
      rw [show c - 𝒜.adjoint y = s from sub_eq_of_eq_add' hdual.symm]
    have h2 : t • (c - 𝒜.adjoint y) = t • c - 𝒜.adjoint (t • y) := by
      rw [smul_sub, map_smul]
    have h3 : t • c - 𝒜.adjoint (t • y) = -lorentzBarrierGrad z :=
      eq_neg_of_add_eq_zero_left hcp
    have hts : t • s = (2 / lorentzInner z z) • lorentzFlip z := by
      rw [← h1, h2, h3, lorentzBarrierGrad, neg_smul, neg_neg]
    calc s = t⁻¹ • (t • s) := by rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      _ = t⁻¹ • ((2 / lorentzInner z z) • lorentzFlip z) := by rw [hts]
      _ = (2 / (t * lorentzInner z z)) • lorentzFlip z := by
          rw [smul_smul]; congr 1; field_simp [ht.ne', hs_pos.ne']
  have hzs : socMul z s = (2 / t) • socUnit H := by
    rw [hs_eq, socMul_smul_right]
    have hzf : socMul z (lorentzFlip z) = lorentzInner z z • socUnit H := by
      apply WithLp.ofLp_injective 2
      ext
      · simp [socMul, lorentzFlip, lorentzInner, socUnit]; ring
      · simp [socMul, lorentzFlip, socUnit]
    rw [hzf, smul_smul]
    congr 1
    field_simp [ht.ne', hs_pos.ne']
  refine ⟨hzs, ?_⟩
  have hgap : ⟪c, z⟫_ℝ - ⟪b, y⟫_ℝ = ⟪s, z⟫_ℝ := by
    calc ⟪c, z⟫_ℝ - ⟪b, y⟫_ℝ
        = ⟪𝒜.adjoint y + s, z⟫_ℝ - ⟪𝒜 z, y⟫_ℝ := by rw [hdual, hprimal]
      _ = ⟪𝒜.adjoint y, z⟫_ℝ + ⟪s, z⟫_ℝ - ⟪𝒜 z, y⟫_ℝ := by rw [inner_add_left]
      _ = ⟪y, 𝒜 z⟫_ℝ + ⟪s, z⟫_ℝ - ⟪𝒜 z, y⟫_ℝ := by rw [ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪s, z⟫_ℝ := by rw [real_inner_comm y (𝒜 z)]; ring
  rw [hgap, hs_eq, real_inner_smul_left, inner_lorentzFlip]
  field_simp [ht.ne', hs_pos.ne']

end ConicCentralPaths

end OptimizationDynamics.ConvexDuality
