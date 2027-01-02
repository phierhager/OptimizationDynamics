/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Level-Set Interface Evolution and Normal-Velocity Shape-Gradient Descent

This module formalizes the core calculus of the Osher–Sethian level-set method and Burger–Stainko
shape-gradient descent:

- **Sublevel sets and outward unit normal**: `sublevelSet`, `zeroLevelSet`, `outwardNormal`,
  `outwardNormal_norm_eq_one`.
- **Hamilton–Jacobi level-set PDE & Eikonal identity**:
  - `levelSet_normal_velocity_eq`: along any curve `x(t)` on `φ(t, x(t)) = 0` solving the
    Hamilton–Jacobi level-set PDE `φ_t + V_n ‖∇φ‖ = 0`, we have `⟪x'(t), n(t)⟫ = V_n(t)`.
  - `signedDist_eikonal_velocity`: for signed-distance functions (`‖∇φ‖ = 1`), `φ_t = -V_n` and
    `⟪x'(t), ∇φ⟫ = V_n`.
  - `levelSet_transport_preserves_phi`: along the characteristic velocity field `x' = V_n n`,
    `φ(t, x(t)) = φ(0, x(0))` identically (hence sublevel and zero-level sets are invariant!).
- **Shape-gradient steepest descent**:
  - `levelSet_shape_gradient_descent`: for `J'(t) = ∫_{∂Ω} g V_n dμ`, choosing `V_n = -g` yields
    `J'(t) = -∫_{∂Ω} g² dμ ≤ 0` and integrated decrease `J(T) ≤ J(0)`.
  - `levelSet_volume_preserving_descent`: zero-mean projected normal velocity `V_n = -(g - ḡ)`
    preserves volume (`Vol'(t) = 0`) while decreasing the objective (`J'(t) = -∫ (g - ḡ)² dμ ≤ 0`).

Standard background references include [evans2010] and [brezis2011], together with
Osher–Sethian (1988) and Burger–Stainko (2006).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace OptimizationDynamics.OptimalControl.LevelSet

section LevelSetGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Evolving sublevel domain `Ω_t = {x | φ t x < 0}`. -/
def sublevelSet (φ : ℝ → E → ℝ) (t : ℝ) : Set E :=
  {x | φ t x < 0}

/-- Evolving zero level-set interface `Γ_t = {x | φ t x = 0}`. -/
def zeroLevelSet (φ : ℝ → E → ℝ) (t : ℝ) : Set E :=
  {x | φ t x = 0}

/-- Outward unit normal vector `n = ∇φ / ‖∇φ‖` (equals `0` where `∇φ = 0`). -/
def outwardNormal (g : E) : E :=
  ‖g‖⁻¹ • g

lemma outwardNormal_norm_eq_one {g : E} (hg : g ≠ 0) :
    ‖outwardNormal g‖ = 1 := by
  unfold outwardNormal
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hg)),
    inv_mul_cancel₀ (norm_pos_iff.mpr hg).ne']

lemma inner_outwardNormal_self {g : E} (hg : g ≠ 0) :
    ⟪g, outwardNormal g⟫_ℝ = ‖g‖ := by
  unfold outwardNormal
  rw [inner_smul_right, real_inner_self_eq_norm_sq]
  have hp : ‖g‖ ≠ 0 := (norm_pos_iff.mpr hg).ne'
  field_simp [hp]

/-- **Hamilton–Jacobi level-set normal velocity identity**:
along a curve `x(t)` staying on the zero level set (`(d/dt) φ(t, x(t)) = φ_t + ⟪∇φ, x'(t)⟫ = 0`)
for a level-set function solving `φ_t + V_n ‖∇φ‖ = 0`, the normal velocity of the interface equals
`V_n`: `⟪x'(t), n(t)⟫ = V_n(t)`. -/
@[main_result, folklore]
theorem levelSet_normal_velocity_eq {φ_t V_n : ℝ} {gradΦ x' : E}
    (hgrad : gradΦ ≠ 0)
    (hzero : φ_t + ⟪gradΦ, x'⟫_ℝ = 0)
    (hhj : φ_t + V_n * ‖gradΦ‖ = 0) :
    ⟪x', outwardNormal gradΦ⟫_ℝ = V_n := by
  have hnorm_pos : 0 < ‖gradΦ‖ := norm_pos_iff.mpr hgrad
  have hinner : ⟪gradΦ, x'⟫_ℝ = V_n * ‖gradΦ‖ := by linarith
  unfold outwardNormal
  rw [inner_smul_right, real_inner_comm gradΦ x', hinner]
  field_simp [hnorm_pos.ne']

/-- **Signed-distance Eikonal specialization** (`‖∇φ‖ = 1`):
`φ_t = -V_n` and `⟪x'(t), ∇φ⟫ = V_n` along the evolving zero level set. -/
theorem signedDist_eikonal_velocity {φ_t V_n : ℝ} {gradΦ x' : E}
    (heikonal : ‖gradΦ‖ = 1)
    (hzero : φ_t + ⟪gradΦ, x'⟫_ℝ = 0)
    (hhj : φ_t + V_n * ‖gradΦ‖ = 0) :
    φ_t = -V_n ∧ ⟪x', gradΦ⟫_ℝ = V_n := by
  have h1 : φ_t = -V_n := by rw [heikonal, mul_one] at hhj; linarith
  have h2 : ⟪x', gradΦ⟫_ℝ = V_n := by
    rw [real_inner_comm gradΦ x']; linarith
  exact ⟨h1, h2⟩

/-- **Characteristic invariance of level sets**:
if `φ` solves the Hamilton–Jacobi level-set PDE `φ_t(t, x(t)) + V_n(t) ‖∇φ(t, x(t))‖ = 0` along
the normal-velocity trajectory `x'(t) = V_n(t) * outwardNormal (∇φ(t, x(t)))`, then
`t ↦ φ(t, x(t))` is constant on `[0, T]` (hence preserves both `sublevelSet` and `zeroLevelSet`). -/
@[main_result, folklore]
theorem levelSet_transport_preserves_phi {T : ℝ}
    {φ : ℝ → E → ℝ} {φ_t V_n : ℝ → ℝ} {gradΦ x x' : ℝ → E}
    (hchain : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivAt (fun s ↦ φ s (x s)) (φ_t t + ⟪gradΦ t, x' t⟫_ℝ) t)
    (hgrad_ne : ∀ t ∈ Icc (0 : ℝ) T, gradΦ t ≠ 0)
    (hhj : ∀ t ∈ Icc (0 : ℝ) T, φ_t t + V_n t * ‖gradΦ t‖ = 0)
    (hvel : ∀ t ∈ Icc (0 : ℝ) T, x' t = V_n t • outwardNormal (gradΦ t))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    φ t (x t) = φ 0 (x 0) := by
  have hzero_d : ∀ s ∈ Icc (0 : ℝ) T, HasDerivAt (fun r ↦ φ r (x r)) 0 s := fun s hs ↦ by
    refine (hchain s hs).congr_deriv ?_
    rw [hvel s hs, inner_smul_right, inner_outwardNormal_self (hgrad_ne s hs)]
    exact hhj s hs
  have hcont : ContinuousOn (fun s ↦ φ s (x s)) (Icc 0 T) :=
    fun s hs ↦ (hzero_d s hs).continuousAt.continuousWithinAt
  have hderiv : ∀ s ∈ interior (Icc (0 : ℝ) T), HasDerivAt (fun r ↦ φ r (x r)) 0 s :=
    fun s hs ↦ hzero_d s (interior_subset hs)
  have hle := antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont
    (fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by rw [(hderiv s hs).deriv])
    ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have hge := monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hcont
    (fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by rw [(hderiv s hs).deriv])
    ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  exact le_antisymm hle hge

/-- Corollary: normal-velocity transport preserves both `sublevelSet` and `zeroLevelSet`. -/
theorem levelSet_transport_preserves_sets {T : ℝ}
    {φ : ℝ → E → ℝ} {φ_t V_n : ℝ → ℝ} {gradΦ x x' : ℝ → E}
    (hchain : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivAt (fun s ↦ φ s (x s)) (φ_t t + ⟪gradΦ t, x' t⟫_ℝ) t)
    (hgrad_ne : ∀ t ∈ Icc (0 : ℝ) T, gradΦ t ≠ 0)
    (hhj : ∀ t ∈ Icc (0 : ℝ) T, φ_t t + V_n t * ‖gradΦ t‖ = 0)
    (hvel : ∀ t ∈ Icc (0 : ℝ) T, x' t = V_n t • outwardNormal (gradΦ t))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (x t ∈ sublevelSet φ t ↔ x 0 ∈ sublevelSet φ 0) ∧
    (x t ∈ zeroLevelSet φ t ↔ x 0 ∈ zeroLevelSet φ 0) := by
  have h := levelSet_transport_preserves_phi hchain hgrad_ne hhj hvel ht
  exact ⟨by simp [sublevelSet, h], by simp [zeroLevelSet, h]⟩

end LevelSetGeometry

section ShapeGradientDescent

/-- **Steepest-descent normal-velocity energy dissipation** for level-set shape optimization:
if the shape objective `J(t)` satisfies the Hadamard derivative formula
`J'(t) = ∫_{Γ} g(t, x) V_n(t, x) dσ(x)`, choosing `V_n = -g` gives exact dissipation
`J'(t) = -∫_{Γ} g(t, x)² dσ(x) ≤ 0` and monotonicity `J(T) ≤ J(0)`. -/
@[main_result, folklore]
theorem levelSet_shape_gradient_descent {Γ : Type*} [MeasurableSpace Γ]
    (σ : Measure Γ) {T : ℝ} {J : ℝ → ℝ} {g : ℝ → Γ → ℝ}
    (hderiv : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivAt J (∫ x, g t x * (-g t x) ∂σ) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (HasDerivAt J (-(∫ x, (g t x) ^ 2 ∂σ)) t) ∧ J t ≤ J 0 := by
  have hd_eq : ∀ s ∈ Icc (0 : ℝ) T, HasDerivAt J (-(∫ x, (g s x) ^ 2 ∂σ)) s := fun s hs ↦ by
    refine (hderiv s hs).congr_deriv ?_
    have heq : (fun x ↦ g s x * (-g s x)) = fun x ↦ -((g s x) ^ 2) := by
      ext x; ring
    rw [heq, integral_neg]
  have hcont : ContinuousOn J (Icc 0 T) :=
    fun s hs ↦ (hd_eq s hs).continuousAt.continuousWithinAt
  have hmono := antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont
    (fun s hs ↦ (hd_eq s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [(hd_eq s (interior_subset hs)).deriv]
      exact neg_nonpos.mpr (integral_nonneg fun _ ↦ sq_nonneg _))
    ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  exact ⟨hd_eq t ht, hmono⟩

/-- **Volume-preserving level-set shape-gradient descent** on a finite boundary measure
`0 < σ(Γ) < ∞`: choosing the zero-mean projected normal velocity `V_n(x) = -(g(x) - ḡ)`
(where `ḡ = σ(Γ)⁻¹ ∫ g dσ`) simultaneously gives:
1. Exact volume preservation: `∫ V_n dσ = 0`.
2. Objective descent: `∫ g * V_n dσ = -∫ (g - ḡ)² dσ ≤ 0`. -/
@[main_result, folklore]
theorem levelSet_volume_preserving_descent {Γ : Type*} [MeasurableSpace Γ]
    (σ : Measure Γ) [IsFiniteMeasure σ] (hpos : 0 < σ.real univ)
    {g : Γ → ℝ} (hg : Integrable g σ) (hg2 : Integrable (fun x ↦ (g x) ^ 2) σ) :
    let gbar := (σ.real univ)⁻¹ * ∫ x, g x ∂σ
    let Vn : Γ → ℝ := fun x ↦ -(g x - gbar)
    (∫ x, Vn x ∂σ = 0) ∧
    (∫ x, g x * Vn x ∂σ = -(∫ x, (g x - gbar) ^ 2 ∂σ)) ∧
    (∫ x, g x * Vn x ∂σ ≤ 0) := by
  intro gbar Vn
  have hVn_zero : ∫ x, Vn x ∂σ = 0 := by
    dsimp only [Vn]
    rw [integral_neg, integral_sub hg (integrable_const gbar), integral_const]
    simp only [smul_eq_mul, gbar]
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, sub_self, neg_zero]
  have hsq_eq : ∫ x, g x * Vn x ∂σ = -(∫ x, (g x - gbar) ^ 2 ∂σ) := by
    have hpt : ∀ x, g x * Vn x = -((g x - gbar) ^ 2) + gbar * Vn x := fun x ↦ by
      dsimp only [Vn]; ring
    have hsq_int : Integrable (fun x ↦ -((g x - gbar) ^ 2)) σ := by
      refine ((((hg2.const_mul 2).add (integrable_const (2 * gbar ^ 2)))).mono' ?_ ?_).neg
      · exact (hg.aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2
      · refine Filter.Eventually.of_forall fun x ↦ ?_
        change ‖(g x - gbar) ^ 2‖ ≤ 2 * (g x) ^ 2 + 2 * gbar ^ 2
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg (g x + gbar)]
    have hgv_int : Integrable (fun x ↦ gbar * Vn x) σ :=
      (hg.sub (integrable_const gbar)).neg.const_mul gbar
    calc ∫ x, g x * Vn x ∂σ
        = ∫ x, (-((g x - gbar) ^ 2) + gbar * Vn x) ∂σ :=
          integral_congr_ae (Filter.Eventually.of_forall hpt)
      _ = ∫ x, -((g x - gbar) ^ 2) ∂σ + ∫ x, gbar * Vn x ∂σ :=
          integral_add hsq_int hgv_int
      _ = -(∫ x, (g x - gbar) ^ 2 ∂σ) + gbar * ∫ x, Vn x ∂σ := by
          rw [integral_neg, integral_const_mul]
      _ = -(∫ x, (g x - gbar) ^ 2 ∂σ) := by rw [hVn_zero, mul_zero, add_zero]
  have hle : ∫ x, g x * Vn x ∂σ ≤ 0 := by
    rw [hsq_eq]; exact neg_nonpos.mpr (integral_nonneg fun _ ↦ sq_nonneg _)
  exact ⟨hVn_zero, hsq_eq, hle⟩

end ShapeGradientDescent

end OptimizationDynamics.OptimalControl.LevelSet
