/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Order.SaddlePoint
public import OptimizationDynamics.Prox.Convex
import OptimizationDynamics.Meta.Provenance

/-!
# Alternating Direction Method of Multipliers (ADMM) dynamics

This module formalizes the two-block linearly coupled convex optimization problem
`min { f x + g z | x ∈ s, z ∈ t, A x + B z = c }` in real Hilbert spaces `X, Z, Y`:

* The ordinary and augmented Lagrangians (`admmLagrangian`, `admmAugmentedLagrangian`).
* Saddle-point characterization (`isSaddlePointOn_admmLagrangian_iff`).
* The ADMM update predicate (`IsADMMStep`) and its exact subdifferential characterization
  (`isADMMStep_iff_subdifferential`).
* The ADMM Lyapunov functional (`admmLyapunov`).
* Step and full-trajectory existence in finite dimensions under penalized coercivity
  (`admmStep_exists`, `admm_trajectory_exists`).
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics

section ADMMDefs

variable {X Z Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Ordinary Lagrangian `f p.1 + g p.2 + ⟪y, A p.1 + B p.2 - c⟫` for two-block ADMM. -/
def admmLagrangian (f : X → ℝ) (g : Z → ℝ) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y)
    (p : X × Z) (y : Y) : ℝ :=
  f p.1 + g p.2 + ⟪y, A p.1 + B p.2 - c⟫_ℝ

/-- Augmented Lagrangian `f x + g z + ⟪y, A x + B z - c⟫ + (ρ / 2) * ‖A x + B z - c‖ ^ 2`
for two-block ADMM. -/
noncomputable def admmAugmentedLagrangian (ρ : ℝ) (f : X → ℝ) (g : Z → ℝ)
    (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y) (x : X) (z : Z) (y : Y) : ℝ :=
  f x + g z + ⟪y, A x + B z - c⟫_ℝ + (ρ / 2) * ‖A x + B z - c‖ ^ 2

/-- ADMM quadratic Lyapunov energy `(2ρ)⁻¹ * ‖y - yStar‖ ^ 2 + (ρ / 2) * ‖B z - B zStar‖ ^ 2`. -/
noncomputable def admmLyapunov (ρ : ℝ) (B : Z →L[ℝ] Y) (zStar : Z) (yStar : Y)
    (z : Z) (y : Y) : ℝ :=
  (2 * ρ)⁻¹ * ‖y - yStar‖ ^ 2 + (ρ / 2) * ‖B z - B zStar‖ ^ 2

theorem admmLyapunov_nonneg {ρ : ℝ} (hρ : 0 < ρ) (B : Z →L[ℝ] Y) (zStar : Z) (yStar : Y)
    (z : Z) (y : Y) :
    0 ≤ admmLyapunov ρ B zStar yStar z y := by
  dsimp [admmLyapunov]
  positivity

/-- One step of two-block **ADMM**: given `(z, y)`, update
1. `x' ∈ argmin_{x ∈ s} L_ρ(x, z, y)`
2. `z' ∈ argmin_{z₀ ∈ t} L_ρ(x', z₀, y)`
3. `y' = y + ρ • (A x' + B z' - c)`. -/
def IsADMMStep (ρ : ℝ) (f : X → ℝ) (g : Z → ℝ) (s : Set X) (t : Set Z)
    (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y) (z : Z) (y : Y)
    (x' : X) (z' : Z) (y' : Y) : Prop :=
  x' ∈ s ∧ IsMinOn (fun x ↦ admmAugmentedLagrangian ρ f g A B c x z y) s x' ∧
    z' ∈ t ∧ IsMinOn (fun z₀ ↦ admmAugmentedLagrangian ρ f g A B c x' z₀ y) t z' ∧
    y' = y + ρ • (A x' + B z' - c)

section SubdifferentialChar

variable [CompleteSpace X] [CompleteSpace Z] [CompleteSpace Y]

/-- **Saddle-point characterization for the two-block ADMM Lagrangian.** -/
@[main_result, folklore]
theorem isSaddlePointOn_admmLagrangian_iff (f : X → ℝ) (g : Z → ℝ) (s : Set X) (t : Set Z)
    (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y) {xStar : X} (hxStar : xStar ∈ s)
    {zStar : Z} (hzStar : zStar ∈ t) (yStar : Y) :
    IsSaddlePointOn (s ×ˢ t) Set.univ (admmLagrangian f g A B c) (xStar, zStar) yStar ↔
      A xStar + B zStar = c ∧
        -(A.adjoint yStar) ∈ subdifferentialOn f s xStar ∧
        -(B.adjoint yStar) ∈ subdifferentialOn g t zStar := by
  constructor
  · intro hsad
    have hfeas : A xStar + B zStar = c := by
      by_contra hne
      let r : Y := A xStar + B zStar - c
      have hr0 : 0 < ‖r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      have h := hsad (xStar, zStar) ⟨hxStar, hzStar⟩ (yStar + r) (Set.mem_univ _)
      simp only [admmLagrangian, inner_add_left] at h
      have hrr : ⟪r, A xStar + B zStar - c⟫_ℝ = ‖r‖ ^ 2 := real_inner_self_eq_norm_sq r
      linarith
    refine ⟨hfeas, ⟨hxStar, fun x hx ↦ ?_⟩, ⟨hzStar, fun z hz ↦ ?_⟩⟩
    · have h := hsad (x, zStar) ⟨hx, hzStar⟩ yStar (Set.mem_univ _)
      simp only [admmLagrangian, hfeas, sub_self, inner_zero_right, add_zero] at h
      have hadj : ⟪-(A.adjoint yStar), x - xStar⟫_ℝ = -⟪yStar, A x + B zStar - c⟫_ℝ := by
        rw [inner_neg_left, A.adjoint_inner_left, map_sub]
        have hEq : A x - A xStar = A x + B zStar - c := by
          calc A x - A xStar = A x - (c - B zStar) := by
                rw [show c - B zStar = A xStar from by rw [← hfeas]; abel]
            _ = A x + B zStar - c := by abel
        rw [hEq]
      linarith
    · have h := hsad (xStar, z) ⟨hxStar, hz⟩ yStar (Set.mem_univ _)
      simp only [admmLagrangian, hfeas, sub_self, inner_zero_right, add_zero] at h
      have hadj : ⟪-(B.adjoint yStar), z - zStar⟫_ℝ = -⟪yStar, A xStar + B z - c⟫_ℝ := by
        rw [inner_neg_left, B.adjoint_inner_left, map_sub]
        have hEq : B z - B zStar = A xStar + B z - c := by
          calc B z - B zStar = B z - (c - A xStar) := by
                rw [show c - A xStar = B zStar from by rw [← hfeas]; abel]
            _ = A xStar + B z - c := by abel
        rw [hEq]
      linarith
  · rintro ⟨hfeas, hsubf, hsubg⟩ ⟨x, z⟩ ⟨hx, hz⟩ y _
    have hf1 := hsubf.2 x hx
    have hg1 := hsubg.2 z hz
    have hadjf : ⟪-(A.adjoint yStar), x - xStar⟫_ℝ = -⟪yStar, A x - A xStar⟫_ℝ := by
      rw [inner_neg_left, A.adjoint_inner_left, map_sub]
    have hadjg : ⟪-(B.adjoint yStar), z - zStar⟫_ℝ = -⟪yStar, B z - B zStar⟫_ℝ := by
      rw [inner_neg_left, B.adjoint_inner_left, map_sub]
    have hsplit : A x + B z - c = (A x - A xStar) + (B z - B zStar) := by
      calc A x + B z - c = A x + B z - (A xStar + B zStar) := by rw [hfeas]
        _ = (A x - A xStar) + (B z - B zStar) := by abel
    simp only [admmLagrangian, hfeas, sub_self, inner_zero_right, add_zero, hsplit,
      inner_add_right]
    linarith

private theorem isMinOn_admm_block_iff_subdifferential
    {ρ : ℝ} (hρ : 0 < ρ) {φ : X → ℝ} {s : Set X} (hφ : ConvexOn ℝ s φ)
    (A : X →L[ℝ] Y) (w y : Y) (x' : X) :
    x' ∈ s ∧ IsMinOn (fun x ↦ φ x + ⟪y, A x + w⟫_ℝ + (ρ / 2) * ‖A x + w‖ ^ 2) s x' ↔
      -(A.adjoint (y + ρ • (A x' + w))) ∈ subdifferentialOn φ s x' := by
  constructor
  · rintro ⟨hx', hmin⟩
    refine ⟨hx', fun x hx ↦ ?_⟩
    let yTilde : Y := y + ρ • (A x' + w)
    have hadj : ⟪-(A.adjoint yTilde), x - x'⟫_ℝ = -⟪yTilde, A x - A x'⟫_ℝ := by
      rw [inner_neg_left, A.adjoint_inner_left, map_sub]
    have hdiff : ∀ t : ℝ, 0 < t → t ≤ 1 →
        0 ≤ φ x - φ x' + ⟪yTilde, A x - A x'⟫_ℝ + t * ((ρ / 2) * ‖A x - A x'‖ ^ 2) := by
      intro t ht0 ht1
      let xt : X := (1 - t) • x' + t • x
      have hxt_mem : xt ∈ s := hφ.1 hx' hx (sub_nonneg.mpr ht1) ht0.le (by ring)
      have hle : φ x' + ⟪y, A x' + w⟫_ℝ + (ρ / 2) * ‖A x' + w‖ ^ 2 ≤
          φ xt + ⟪y, A xt + w⟫_ℝ + (ρ / 2) * ‖A xt + w‖ ^ 2 := hmin hxt_mem
      have hconv : φ xt ≤ (1 - t) * φ x' + t * φ x := by
        simpa [xt, smul_eq_mul] using hφ.2 hx' hx (sub_nonneg.mpr ht1) ht0.le (by ring)
      have hAxt : A xt + w = (A x' + w) + t • (A x - A x') := by
        dsimp [xt]
        rw [map_add, map_smul, map_smul]
        module
      conv_rhs at hle =>
        rw [hAxt, inner_add_right, norm_add_sq_real, inner_smul_right, inner_smul_right,
          norm_smul, Real.norm_of_nonneg ht0.le, mul_pow]
      have hyT_ip : ⟪yTilde, A x - A x'⟫_ℝ =
          ⟪y, A x - A x'⟫_ℝ + ρ * ⟪A x' + w, A x - A x'⟫_ℝ := by
        rw [show yTilde = y + ρ • (A x' + w) from rfl, inner_add_left, inner_smul_left,
          RCLike.conj_to_real]
      have hineq : 0 ≤ t * (φ x - φ x' + ⟪yTilde, A x - A x'⟫_ℝ +
          t * ((ρ / 2) * ‖A x - A x'‖ ^ 2)) := by
        rw [hyT_ip]
        linarith
      exact nonneg_of_mul_nonneg_right hineq ht0
    have hcont : Continuous (fun t : ℝ ↦
        φ x - φ x' + ⟪yTilde, A x - A x'⟫_ℝ + t * ((ρ / 2) * ‖A x - A x'‖ ^ 2)) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hlim : Tendsto (fun t : ℝ ↦
        φ x - φ x' + ⟪yTilde, A x - A x'⟫_ℝ + t * ((ρ / 2) * ‖A x - A x'‖ ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (φ x - φ x' + ⟪yTilde, A x - A x'⟫_ℝ)) := by
      simpa using (hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    have hge : 0 ≤ φ x - φ x' + ⟪yTilde, A x - A x'⟫_ℝ :=
      ge_of_tendsto hlim (eventually_nhdsWithin_iff.mpr
        (Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun t ht htpos ↦
          hdiff t htpos (le_of_lt (by simpa [Real.dist_eq, abs_of_pos htpos] using ht))⟩))
    linarith
  · intro hsub
    refine ⟨hsub.1, fun x hx ↦ ?_⟩
    change φ x' + ⟪y, A x' + w⟫_ℝ + (ρ / 2) * ‖A x' + w‖ ^ 2 ≤
      φ x + ⟪y, A x + w⟫_ℝ + (ρ / 2) * ‖A x + w‖ ^ 2
    have h1 := hsub.2 x hx
    have hadj : ⟪-(A.adjoint (y + ρ • (A x' + w))), x - x'⟫_ℝ =
        -⟪y + ρ • (A x' + w), A x - A x'⟫_ℝ := by
      rw [inner_neg_left, A.adjoint_inner_left, map_sub]
    have hyT_ip : ⟪y + ρ • (A x' + w), A x - A x'⟫_ℝ =
        ⟪y, A x - A x'⟫_ℝ + ρ * ⟪A x' + w, A x - A x'⟫_ℝ := by
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
    have hsplit : A x + w = (A x' + w) + (A x - A x') := by abel
    have hsq : 0 ≤ (ρ / 2) * ‖A x - A x'‖ ^ 2 := by positivity
    conv_rhs => rw [hsplit, norm_add_sq_real, inner_add_right]
    linarith

private theorem admm_isMinOn_add_const_iff {E : Type*} (φ : E → ℝ) (s : Set E) (x' : E) (c : ℝ) :
    IsMinOn (fun x ↦ φ x + c) s x' ↔ IsMinOn φ s x' :=
  forall₂_congr fun _ _ ↦ add_le_add_iff_right c

/-- **Subdifferential characterization of the two-block ADMM step.**
For convex `f` on `s`, convex `g` on `t`, and `ρ > 0`, `(x', z', y')` is an ADMM step from
`(z, y)` if and only if
* `-A.adjoint (y + ρ • (A x' + B z - c)) ∈ subdifferentialOn f s x'`,
* `-B.adjoint y' ∈ subdifferentialOn g t z'`, and
* `y' = y + ρ • (A x' + B z' - c)`.

This statement differs from [boyd2011] Section 3.2 by expressing the two block subproblem
optimality conditions via `subdifferentialOn` on convex sets `s, t` in Hilbert spaces. -/
@[main_result, cite boyd2011 "Section 3.2, ADMM optimality conditions" (relation := adapted)]
theorem isADMMStep_iff_subdifferential {ρ : ℝ} (hρ : 0 < ρ)
    {f : X → ℝ} {g : Z → ℝ} {s : Set X} {t : Set Z}
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g)
    (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y) (z : Z) (y : Y)
    (x' : X) (z' : Z) (y' : Y) :
    IsADMMStep ρ f g s t A B c z y x' z' y' ↔
      -(A.adjoint (y + ρ • (A x' + B z - c))) ∈ subdifferentialOn f s x' ∧
        -(B.adjoint y') ∈ subdifferentialOn g t z' ∧
        y' = y + ρ • (A x' + B z' - c) := by
  have hx_iff : x' ∈ s ∧ IsMinOn (fun x ↦ admmAugmentedLagrangian ρ f g A B c x z y) s x' ↔
      -(A.adjoint (y + ρ • (A x' + B z - c))) ∈ subdifferentialOn f s x' := by
    have hconst : (fun x ↦ admmAugmentedLagrangian ρ f g A B c x z y) =
        fun x ↦ (f x + ⟪y, A x + (B z - c)⟫_ℝ + (ρ / 2) * ‖A x + (B z - c)‖ ^ 2) + g z := by
      ext x
      simp only [admmAugmentedLagrangian]
      have hAx : A x + B z - c = A x + (B z - c) := by abel
      rw [hAx]
      ring
    rw [hconst, admm_isMinOn_add_const_iff]
    simpa [add_assoc, sub_eq_add_neg] using
      isMinOn_admm_block_iff_subdifferential hρ hf A (B z - c) y x'
  have hz_iff (hy' : y' = y + ρ • (A x' + B z' - c)) :
      z' ∈ t ∧ IsMinOn (fun z₀ ↦ admmAugmentedLagrangian ρ f g A B c x' z₀ y) t z' ↔
        -(B.adjoint y') ∈ subdifferentialOn g t z' := by
    have hconst : (fun z₀ ↦ admmAugmentedLagrangian ρ f g A B c x' z₀ y) =
        fun z₀ ↦ (g z₀ + ⟪y, B z₀ + (A x' - c)⟫_ℝ + (ρ / 2) * ‖B z₀ + (A x' - c)‖ ^ 2) + f x' := by
      ext z₀
      simp only [admmAugmentedLagrangian]
      have hBz : A x' + B z₀ - c = B z₀ + (A x' - c) := by abel
      rw [hBz]
      ring
    rw [hconst, admm_isMinOn_add_const_iff, hy']
    have heq : B z' + (A x' - c) = A x' + B z' - c := by abel
    simpa [heq] using isMinOn_admm_block_iff_subdifferential hρ hg B (A x' - c) y z'
  constructor
  · rintro ⟨hx', hminx, hz', hminz, hy'⟩
    exact ⟨hx_iff.mp ⟨hx', hminx⟩, (hz_iff hy').mp ⟨hz', hminz⟩, hy'⟩
  · rintro ⟨hsubf, hsubg, hy'⟩
    obtain ⟨hx', hminx⟩ := hx_iff.mpr hsubf
    obtain ⟨hz', hminz⟩ := (hz_iff hy').mpr hsubg
    exact ⟨hx', hminx, hz', hminz, hy'⟩

end SubdifferentialChar

section Existence

private theorem isMinOn_admm_block_exists [FiniteDimensional ℝ X]
    {ρ : ℝ} (hρ : 0 < ρ) {φ : X → ℝ} {s : Set X}
    (hs_closed : IsClosed s) (hs_ne : s.Nonempty) (hφ_cont : ContinuousOn φ s)
    (A : X →L[ℝ] Y) (w y : Y)
    (hcoerc : ∀ M : ℝ, ∃ R : ℝ, ∀ x ∈ s, R ≤ ‖x‖ → M ≤ φ x + (ρ / 4) * ‖A x‖ ^ 2) :
    ∃ x' ∈ s, IsMinOn (fun x ↦ φ x + ⟪y, A x + w⟫_ℝ + (ρ / 2) * ‖A x + w‖ ^ 2) s x' := by
  obtain ⟨x₀, hx₀⟩ := hs_ne
  let obj (x : X) : ℝ := φ x + ⟪y, A x + w⟫_ℝ + (ρ / 2) * ‖A x + w‖ ^ 2
  let c₀ : ℝ := obj x₀
  let K : ℝ := (3 * ρ / 4) * ‖w‖ ^ 2 + (2 / ρ) * ‖y‖ ^ 2
  obtain ⟨R₀, hR₀⟩ := hcoerc (c₀ + K + 1)
  let R : ℝ := max R₀ ‖x₀‖
  have hx₀_ball : x₀ ∈ s ∩ Metric.closedBall (0 : X) R :=
    ⟨hx₀, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact le_max_right _ _)⟩
  have hcpct : IsCompact (s ∩ Metric.closedBall (0 : X) R) :=
    (isCompact_closedBall (0 : X) R).inter_left hs_closed
  have hcont : ContinuousOn obj (s ∩ Metric.closedBall (0 : X) R) := by
    have hcont_s : ContinuousOn obj s := by
      refine hφ_cont.add (Continuous.continuousOn ?_) |>.add (Continuous.continuousOn ?_)
      · exact continuous_const.inner (A.continuous.add continuous_const)
      · exact continuous_const.mul ((A.continuous.add continuous_const).norm.pow 2)
    exact hcont_s.mono Set.inter_subset_left
  obtain ⟨x', hx'_mem, hx'_min⟩ := hcpct.exists_isMinOn ⟨x₀, hx₀_ball⟩ hcont
  refine ⟨x', hx'_mem.1, fun x hx ↦ ?_⟩
  by_cases hball : ‖x‖ ≤ R
  · exact hx'_min ⟨hx, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hball)⟩
  · push Not at hball
    have hx_le := hR₀ x hx ((le_max_left R₀ ‖x₀‖).trans hball.le)
    have hnorm_half : ‖A x‖ ^ 2 ≤ (3 / 2 : ℝ) * ‖A x + w‖ ^ 2 + 3 * ‖w‖ ^ 2 := by
      have htri : ‖A x‖ ≤ ‖A x + w‖ + ‖w‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (A x + w) w
      have hsq : ‖A x‖ ^ 2 ≤ (‖A x + w‖ + ‖w‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖A x + w‖ - 2 * ‖w‖)]
    have hquad_y : 0 ≤ (ρ / 8) * ‖A x + w‖ ^ 2 + ⟪y, A x + w⟫_ℝ + (2 / ρ) * ‖y‖ ^ 2 := by
      have hcs : -⟪y, A x + w⟫_ℝ ≤ ‖y‖ * ‖A x + w‖ := by
        simpa [inner_neg_left, norm_neg] using real_inner_le_norm (-y) (A x + w)
      have h0 : 0 ≤ (Real.sqrt (ρ / 8) * ‖A x + w‖ -
          (2 * Real.sqrt (ρ / 8))⁻¹ * ‖y‖) ^ 2 := sq_nonneg _
      have h1 : Real.sqrt (ρ / 8) ^ 2 = ρ / 8 := Real.sq_sqrt (by positivity)
      have h2 : ((2 * Real.sqrt (ρ / 8))⁻¹) ^ 2 = 2 / ρ := by
        rw [inv_pow, mul_pow, h1]
        field_simp [hρ.ne']
        ring
      have h3 : 2 * Real.sqrt (ρ / 8) * (2 * Real.sqrt (ρ / 8))⁻¹ = 1 := by
        field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < ρ / 8)).ne']
      rw [sub_sq] at h0
      have h0' : 0 ≤ Real.sqrt (ρ / 8) ^ 2 * ‖A x + w‖ ^ 2 -
          (2 * Real.sqrt (ρ / 8) * (2 * Real.sqrt (ρ / 8))⁻¹) * (‖y‖ * ‖A x + w‖) +
          ((2 * Real.sqrt (ρ / 8))⁻¹) ^ 2 * ‖y‖ ^ 2 := by
        linarith
      rw [h1, h2, h3] at h0'
      linarith
    have hpen_ax : (ρ / 4) * ‖A x‖ ^ 2 ≤ (3 * ρ / 8) * ‖A x + w‖ ^ 2 + (3 * ρ / 4) * ‖w‖ ^ 2 := by
      nlinarith
    have hobj_ge : c₀ < obj x := by
      dsimp [obj, K] at hx_le ⊢
      linarith
    exact (hx'_min hx₀_ball).trans hobj_ge.le

/-- **Existence of a two-block ADMM step** in finite dimensions when `s, t` are closed,
`f, g` are continuous on `s, t`, and `f + (ρ / 4) ‖A ·‖²` and `g + (ρ / 4) ‖B ·‖²` are coercive
on `s` and `t`. -/
@[main_result, folklore]
theorem admmStep_exists [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z]
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {g : Z → ℝ} {s : Set X} {t : Set Z}
    (hs_closed : IsClosed s) (hs_ne : s.Nonempty) (hf_cont : ContinuousOn f s)
    (ht_closed : IsClosed t) (ht_ne : t.Nonempty) (hg_cont : ContinuousOn g t)
    (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y)
    (hcoerc_f : ∀ M : ℝ, ∃ R : ℝ, ∀ x ∈ s, R ≤ ‖x‖ → M ≤ f x + (ρ / 4) * ‖A x‖ ^ 2)
    (hcoerc_g : ∀ M : ℝ, ∃ R : ℝ, ∀ z ∈ t, R ≤ ‖z‖ → M ≤ g z + (ρ / 4) * ‖B z‖ ^ 2)
    (z : Z) (y : Y) :
    ∃ (x' : X) (z' : Z) (y' : Y), IsADMMStep ρ f g s t A B c z y x' z' y' := by
  obtain ⟨x', hx', hminx⟩ := isMinOn_admm_block_exists hρ hs_closed hs_ne hf_cont A (B z - c) y
    hcoerc_f
  obtain ⟨z', hz', hminz⟩ := isMinOn_admm_block_exists hρ ht_closed ht_ne hg_cont B (A x' - c) y
    hcoerc_g
  refine ⟨x', z', y + ρ • (A x' + B z' - c), hx', fun x hx ↦ ?_, hz', fun z₀ hz₀ ↦ ?_, rfl⟩
  · have hle : f x' + ⟪y, A x' + (B z - c)⟫_ℝ + (ρ / 2) * ‖A x' + (B z - c)‖ ^ 2 ≤
        f x + ⟪y, A x + (B z - c)⟫_ℝ + (ρ / 2) * ‖A x + (B z - c)‖ ^ 2 := hminx hx
    change admmAugmentedLagrangian ρ f g A B c x' z y ≤
      admmAugmentedLagrangian ρ f g A B c x z y
    have heq (x₀ : X) : A x₀ + B z - c = A x₀ + (B z - c) := by abel
    simp only [admmAugmentedLagrangian, heq]
    linarith
  · have hle : g z' + ⟪y, B z' + (A x' - c)⟫_ℝ + (ρ / 2) * ‖B z' + (A x' - c)‖ ^ 2 ≤
        g z₀ + ⟪y, B z₀ + (A x' - c)⟫_ℝ + (ρ / 2) * ‖B z₀ + (A x' - c)‖ ^ 2 := hminz hz₀
    change admmAugmentedLagrangian ρ f g A B c x' z' y ≤
      admmAugmentedLagrangian ρ f g A B c x' z₀ y
    have heq (w₀ : Z) : A x' + B w₀ - c = B w₀ + (A x' - c) := by abel
    simp only [admmAugmentedLagrangian, heq]
    linarith

/-- **Existence of a full two-block ADMM trajectory** in finite dimensions. -/
theorem admm_trajectory_exists [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z]
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {g : Z → ℝ} {s : Set X} {t : Set Z}
    (hs_closed : IsClosed s) (hs_ne : s.Nonempty) (hf_cont : ContinuousOn f s)
    (ht_closed : IsClosed t) (ht_ne : t.Nonempty) (hg_cont : ContinuousOn g t)
    (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y)
    (hcoerc_f : ∀ M : ℝ, ∃ R : ℝ, ∀ x ∈ s, R ≤ ‖x‖ → M ≤ f x + (ρ / 4) * ‖A x‖ ^ 2)
    (hcoerc_g : ∀ M : ℝ, ∃ R : ℝ, ∀ z ∈ t, R ≤ ‖z‖ → M ≤ g z + (ρ / 4) * ‖B z‖ ^ 2)
    (z₀ : Z) (y₀ : Y) :
    ∃ (x : ℕ → X) (z : ℕ → Z) (y : ℕ → Y), z 0 = z₀ ∧ y 0 = y₀ ∧
      ∀ n, IsADMMStep ρ f g s t A B c (z n) (y n) (x n) (z (n + 1)) (y (n + 1)) := by
  have hex := admmStep_exists hρ hs_closed hs_ne hf_cont ht_closed ht_ne hg_cont A B c
    hcoerc_f hcoerc_g
  choose xstep zstep ystep hstep using hex
  let st : ℕ → Z × Y := Nat.rec (z₀, y₀) (fun _ p ↦ (zstep p.1 p.2, ystep p.1 p.2))
  let x : ℕ → X := fun n ↦ xstep (st n).1 (st n).2
  let z : ℕ → Z := fun n ↦ (st n).1
  let y : ℕ → Y := fun n ↦ (st n).2
  exact ⟨x, z, y, rfl, rfl, fun n ↦ hstep (st n).1 (st n).2⟩

end Existence

end ADMMDefs

end OptimizationDynamics
