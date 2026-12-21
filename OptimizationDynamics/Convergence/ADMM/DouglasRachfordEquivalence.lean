/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.ADMM
public import OptimizationDynamics.Dynamics.Splitting.ADMM
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Convergence.FixedPoint.KrasnoselskiiMann
import OptimizationDynamics.Convergence.Splitting.DouglasRachford
import OptimizationDynamics.Dynamics.Splitting.DouglasRachford

/-!
# Eckstein–Bertsekas Douglas–Rachford equivalence for full two-block ADMM

This module connects the standard two-block ADMM predicate `IsADMMStep`
(`OptimizationDynamics.Dynamics.ADMM`) directly to the dual Douglas–Rachford formulation
(`OptimizationDynamics.Dynamics.Splitting.ADMM`) of [eckstein1992], and adds **over-relaxed
(generalized) ADMM** for arbitrary relaxation parameters `α ∈ (0, 2)`:

* `isADMMStep_iff_is_admm_update`: exact equivalence between `IsADMMStep` and
  `Splitting.IsADMMUpdate`.
* `admm_step_eq_douglas_rachford_step`: every `IsADMMStep` advances the dual shadow variable
  `w = y - ρ • B z` by one exact step of `douglasRachfordStep JG JF` on the dual conjugate
  subdifferentials `dualConjugateOn B g t 0` and `dualConjugateOn A f s c`.
* `admm_shadow_eq_douglas_rachford_iterate`: trajectory-level identity
  `y n - ρ • B (z n) = (douglasRachfordStep JG JF)^[n] (y 0 - ρ • B (z 0))`.
* `admm_shadow_weak_convergence`: weak convergence of the ADMM shadow sequence
  `y n - ρ • B (z n)` to a fixed point `wLim` of `douglasRachfordStep JG JF` whose resolvent shadow
  `JG wLim` is a dual optimal solution (`(dF + dG).zeros`), via `douglasRachford_weak_convergence`.
* `IsRelaxedADMMStep`: **Eckstein–Bertsekas generalized (over-relaxed) ADMM** with relaxation
  factor `α ∈ (0, 2)`, its exact equivalence with the relaxed Krasnosel'skiĭ–Mann iteration of the
  dual Douglas–Rachford operator (`relaxedADMM_shadow_eq_mann_step`), and **weak convergence of the
  over-relaxed shadow sequence for all `α ∈ (0, 2)`** (`relaxedADMM_shadow_weak_convergence`).
-/

@[expose] public section

open Filter Function Set Topology
open scoped InnerProductSpace
open OptimizationDynamics.Splitting

namespace OptimizationDynamics

section Equivalence

variable {X Z Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace X] [CompleteSpace Z] [CompleteSpace Y] in
/-- Exact equivalence between `IsADMMStep` and `Splitting.IsADMMUpdate` for `ρ > 0`. -/
@[convergence (problem := convexOptimization) (algorithm := admm) (mode := lastIterate), folklore]
theorem isADMMStep_iff_is_admm_update {ρ : ℝ} (hρ : 0 < ρ)
    (f : X → ℝ) (g : Z → ℝ) (s : Set X) (t : Set Z)
    (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y)
    (z : Z) (y : Y) (x' : X) (z' : Z) (y' : Y) :
    IsADMMStep ρ f g s t A B c z y x' z' y' ↔
      IsADMMUpdate A B c f g s t ρ z y x' z' y' := by
  have hobj_x (x : X) :
      admmAugmentedLagrangian ρ f g A B c x z y =
        admmBlockObjective A f ρ (B z - c + ρ⁻¹ • y) x +
          (g z - (2 * ρ)⁻¹ * ‖y‖ ^ 2) := by
    simp only [admmAugmentedLagrangian, admmBlockObjective]
    have hEq : A x + (B z - c + ρ⁻¹ • y) = (A x + B z - c) + ρ⁻¹ • y := by abel
    rw [hEq, norm_add_sq_real, inner_smul_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), mul_pow, real_inner_comm (A x + B z - c) y]
    field_simp [hρ.ne']
    ring
  have hobj_z (z₀ : Z) :
      admmAugmentedLagrangian ρ f g A B c x' z₀ y =
        admmBlockObjective B g ρ (A x' - c + ρ⁻¹ • y) z₀ +
          (f x' - (2 * ρ)⁻¹ * ‖y‖ ^ 2) := by
    simp only [admmAugmentedLagrangian, admmBlockObjective]
    have hEq : B z₀ + (A x' - c + ρ⁻¹ • y) = (A x' + B z₀ - c) + ρ⁻¹ • y := by abel
    rw [hEq, norm_add_sq_real, inner_smul_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), mul_pow, real_inner_comm (A x' + B z₀ - c) y]
    field_simp [hρ.ne']
    ring
  constructor
  · rintro ⟨hx', hminx, hz', hminz, hy'⟩
    refine ⟨hx', hz', fun x hx ↦ ?_, fun z₀ hz₀ ↦ ?_, hy'⟩
    · have h := hminx hx
      change admmAugmentedLagrangian ρ f g A B c x' z y ≤
        admmAugmentedLagrangian ρ f g A B c x z y at h
      rw [hobj_x x', hobj_x x] at h
      exact le_of_add_le_add_right h
    · have h := hminz hz₀
      change admmAugmentedLagrangian ρ f g A B c x' z' y ≤
        admmAugmentedLagrangian ρ f g A B c x' z₀ y at h
      rw [hobj_z z', hobj_z z₀] at h
      exact le_of_add_le_add_right h
  · intro h
    refine ⟨h.first_mem, fun x hx ↦ ?_, h.second_mem, fun z₀ hz₀ ↦ ?_, h.multiplier⟩
    · have hle : admmBlockObjective A f ρ (B z - c + ρ⁻¹ • y) x' ≤
          admmBlockObjective A f ρ (B z - c + ρ⁻¹ • y) x := h.first_min hx
      change admmAugmentedLagrangian ρ f g A B c x' z y ≤
        admmAugmentedLagrangian ρ f g A B c x z y
      rw [hobj_x x', hobj_x x]
      exact add_le_add_left hle _
    · have hle : admmBlockObjective B g ρ (A x' - c + ρ⁻¹ • y) z' ≤
          admmBlockObjective B g ρ (A x' - c + ρ⁻¹ • y) z₀ := h.second_min hz₀
      change admmAugmentedLagrangian ρ f g A B c x' z' y ≤
        admmAugmentedLagrangian ρ f g A B c x' z₀ y
      rw [hobj_z z', hobj_z z₀]
      exact add_le_add_left hle _

/-- **Eckstein–Bertsekas single-step equivalence** directly for `IsADMMStep`:
each ADMM step is exactly one Douglas–Rachford step on the dual conjugate subdifferentials
applied to the shadow variable `y - ρ • B z` ([eckstein1992], Theorem 8). -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := admm) (mode := lastIterate),
  cite eckstein1992 "Theorem 8, ADMM equals dual Douglas–Rachford splitting" (relation := exact)]
theorem admm_step_eq_douglas_rachford_step {ρ : ℝ} (hρ : 0 < ρ)
    {f : X → ℝ} {g : Z → ℝ} {s : Set X} {t : Set Z}
    (hf : ConvexOn ℝ s f)
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y}
    {z z' : Z} {y y' : Y} {x' : X}
    (hstep : IsADMMStep ρ f g s t A B c z y x' z' y')
    (hstart : -(B.adjoint y) ∈ subdifferentialOn g t z)
    {JF JG : Y → Y}
    (hJF : (subdifferentialOn (dualConjugateOn A f s c)
      (dualConjugateDomain A f s c)).IsResolvent ρ JF)
    (hJG : (subdifferentialOn (dualConjugateOn B g t 0)
      (dualConjugateDomain B g t 0)).IsResolvent ρ JG) :
    douglasRachfordStep JG JF (y - ρ • B z) = y' - ρ • B z' := by
  have hupd := (isADMMStep_iff_is_admm_update hρ f g s t A B c z y x' z' y').mp hstep
  exact hupd.admm_eq_douglasRachfordStep hf hρ hstart hJF hJG

/-- **Eckstein–Bertsekas trajectory equivalence** directly for `IsADMMStep` ([eckstein1992],
Theorem 8). -/
@[convergence (problem := convexOptimization) (algorithm := admm) (mode := lastIterate),
  cite eckstein1992 "Theorem 8, ADMM shadow equals dual Douglas–Rachford iterate"
    (relation := exact)]
theorem admm_shadow_eq_douglas_rachford_iterate {ρ : ℝ} (hρ : 0 < ρ)
    {f : X → ℝ} {g : Z → ℝ} {s : Set X} {t : Set Z}
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g)
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y}
    {x : ℕ → X} {z : ℕ → Z} {y : ℕ → Y}
    (hstep : ∀ n, IsADMMStep ρ f g s t A B c (z n) (y n) (x n) (z (n + 1)) (y (n + 1)))
    (hstart : -(B.adjoint (y 0)) ∈ subdifferentialOn g t (z 0))
    {JF JG : Y → Y}
    (hJF : (subdifferentialOn (dualConjugateOn A f s c)
      (dualConjugateDomain A f s c)).IsResolvent ρ JF)
    (hJG : (subdifferentialOn (dualConjugateOn B g t 0)
      (dualConjugateDomain B g t 0)).IsResolvent ρ JG) (n : ℕ) :
    y n - ρ • B (z n) = (douglasRachfordStep JG JF)^[n] (y 0 - ρ • B (z 0)) :=
  admm_shadow_eq_douglasRachfordIterate hf hg hρ
    (x := fun k ↦ match k with | 0 => x 0 | k + 1 => x k)
    (fun k ↦ (isADMMStep_iff_is_admm_update hρ f g s t A B c
      (z k) (y k) (x k) (z (k + 1)) (y (k + 1))).mp (hstep k))
    hstart hJF hJG n

/-- **Weak convergence of the ADMM shadow sequence via Douglas–Rachford splitting**
([eckstein1992], Theorem 8). This differs from [eckstein1992] Theorem 8 by working in arbitrary
real Hilbert spaces without strong convexity or injectivity of `A, B`. -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := admm) (mode := lastIterate),
  cite eckstein1992 "Theorem 8, weak convergence via dual Douglas–Rachford splitting"
    (relation := adapted)]
theorem admm_shadow_weak_convergence {ρ : ℝ} (hρ : 0 < ρ)
    {f : X → ℝ} {g : Z → ℝ} {s : Set X} {t : Set Z}
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g)
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y}
    {x : ℕ → X} {z : ℕ → Z} {y : ℕ → Y}
    (hstep : ∀ n, IsADMMStep ρ f g s t A B c (z n) (y n) (x n) (z (n + 1)) (y (n + 1)))
    (hstart : -(B.adjoint (y 0)) ∈ subdifferentialOn g t (z 0))
    {JF JG : Y → Y}
    (hJF : (subdifferentialOn (dualConjugateOn A f s c)
      (dualConjugateDomain A f s c)).IsResolvent ρ JF)
    (hJG : (subdifferentialOn (dualConjugateOn B g t 0)
      (dualConjugateDomain B g t 0)).IsResolvent ρ JG)
    {xStar : X} (hxStar : xStar ∈ s) {zStar : Z} (hzStar : zStar ∈ t) {yStar : Y}
    (hsad : IsSaddlePointOn (s ×ˢ t) Set.univ (admmLagrangian f g A B c) (xStar, zStar) yStar) :
    let dF := subdifferentialOn (dualConjugateOn A f s c) (dualConjugateDomain A f s c)
    let dG := subdifferentialOn (dualConjugateOn B g t 0) (dualConjugateDomain B g t 0)
    ∃ wLim ∈ fixedPoints (douglasRachfordStep JG JF),
      JG wLim ∈ (dG.add dF).zeros ∧
      Tendsto (fun n ↦ toWeakSpace ℝ Y (y n - ρ • B (z n))) atTop (𝓝 (toWeakSpace ℝ Y wLim)) := by
  intro dF dG
  obtain ⟨hfeas, hsubf, hsubg⟩ :=
    (isSaddlePointOn_admmLagrangian_iff f g s t A B c hxStar hzStar yStar).mp hsad
  have hzero : (dG.add dF).zeros.Nonempty := by
    refine ⟨yStar, -(B zStar), ?_, c - A xStar, ?_, ?_⟩
    · exact dualSubgradientImage_le_subdifferentialOn B g t 0 yStar ⟨zStar, hsubg, by simp⟩
    · exact dualSubgradientImage_le_subdifferentialOn A f s c yStar ⟨xStar, hsubf, rfl⟩
    · rw [← hfeas]; abel
  obtain ⟨wLim, hwLim, hJG_zero, htend⟩ :=
    douglasRachford_weak_convergence
      (isMonotone_subdifferentialOn _ _) (isMonotone_subdifferentialOn _ _)
      hJG hJF hρ hzero (y 0 - ρ • B (z 0))
  have hEq (n : ℕ) : y n - ρ • B (z n) = douglasRachfordIterate JG JF (y 0 - ρ • B (z 0)) n :=
    admm_shadow_eq_douglas_rachford_iterate hρ hf hg hstep hstart hJF hJG n
  refine ⟨wLim, hwLim, hJG_zero, ?_⟩
  exact htend.congr fun n ↦ congrArg (toWeakSpace ℝ Y) (hEq n).symm

end Equivalence

section RelaxedADMM

variable {X Z Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- One step of **Eckstein–Bertsekas over-relaxed (generalized) two-block ADMM** with relaxation
parameter `α : ℝ` (`α = 1` recovers standard ADMM):
1. `x' ∈ s` minimizes `x ↦ f x + ⟪y, A x + B z - c⟫ + (ρ / 2) * ‖A x + B z - c‖ ^ 2`,
2. `z' ∈ t` minimizes `z₀ ↦ g z₀ + ⟪y, α • A x' + (1 - α) • (c - B z) + B z₀ - c⟫ +
   (ρ / 2) * ‖α • A x' + (1 - α) • (c - B z) + B z₀ - c‖ ^ 2`,
3. `y' = y + ρ • (α • A x' + (1 - α) • (c - B z) + B z' - c)`. -/
def IsRelaxedADMMStep (α ρ : ℝ) (f : X → ℝ) (g : Z → ℝ) (s : Set X) (t : Set Z)
    (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y) (z : Z) (y : Y)
    (x' : X) (z' : Z) (y' : Y) : Prop :=
  x' ∈ s ∧ IsMinOn (admmBlockObjective A f ρ (B z - c + ρ⁻¹ • y)) s x' ∧
    z' ∈ t ∧
    IsMinOn (admmBlockObjective B g ρ (α • A x' + (1 - α) • (c - B z) - c + ρ⁻¹ • y)) t z' ∧
    y' = y + ρ • (α • A x' + (1 - α) • (c - B z) + B z' - c)

/-- **Over-relaxed ADMM equals Krasnosel'skiĭ–Mann relaxation of dual Douglas–Rachford splitting.**
With relaxation factor `α`, the shadow variable `w = y - ρ • B z` evolves by
`w' = (1 - α / 2) • w + (α / 2) • reflected (douglasRachfordStep JG JF) w`, which is a
nonexpansive Krasnosel'skiĭ–Mann step with weight `θ = α / 2 ∈ (0, 1)` for all `α ∈ (0, 2)`
([eckstein1992], Theorem 8). -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := admm) (mode := lastIterate),
  cite eckstein1992 "Theorem 8, generalized over-relaxed ADMM equals relaxed DR"
    (relation := exact)]
theorem relaxedADMM_shadow_eq_mann_step {α ρ : ℝ} (hρ : 0 < ρ)
    {f : X → ℝ} {g : Z → ℝ} {s : Set X} {t : Set Z}
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g)
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y}
    {z z' : Z} {y y' : Y} {x' : X}
    (hstep : IsRelaxedADMMStep α ρ f g s t A B c z y x' z' y')
    (hstart : -(B.adjoint y) ∈ subdifferentialOn g t z)
    {JF JG : Y → Y}
    (hJF : (subdifferentialOn (dualConjugateOn A f s c)
      (dualConjugateDomain A f s c)).IsResolvent ρ JF)
    (hJG : (subdifferentialOn (dualConjugateOn B g t 0)
      (dualConjugateDomain B g t 0)).IsResolvent ρ JG) :
    (1 - α) • (y - ρ • B z) + α • douglasRachfordStep JG JF (y - ρ • B z) = y' - ρ • B z' := by
  let w := y - ρ • B z
  let q := y + ρ • (A x' + B z - c)
  have hresG : ρ⁻¹ • (w - y) ∈ dualSubgradientImage B g t 0 y := by
    refine ⟨z, hstart, ?_⟩
    rw [show w - y = ρ • (-B z) by dsimp [w]; simp only [smul_neg]; abel,
      smul_smul, inv_mul_cancel₀ hρ.ne', one_smul, zero_sub]
  have hG : JG w = y := (hJG.eq_of_residual_mem (isMonotone_subdifferentialOn _ _) hρ
    (dualSubgradientImage_le_subdifferentialOn B g t 0 _ hresG)).symm
  have href : reflected JG w = y + ρ • B z := by
    rw [reflected, hG]; dsimp [w]; module
  have hsubf : -(A.adjoint q) ∈ subdifferentialOn f s x' := by
    have hd := (isMinOn_admmBlockObjective_iff A hf hρ.le hstep.1).mp hstep.2.1
    rw [show ρ • (A x' + (B z - c + ρ⁻¹ • y)) = q by
      dsimp [q]
      rw [show A x' + (B z - c + ρ⁻¹ • y) = (A x' + B z - c) + ρ⁻¹ • y by abel,
        smul_add, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, add_comm]] at hd
    exact hd
  have hresF : ρ⁻¹ • (reflected JG w - q) ∈ dualSubgradientImage A f s c q := by
    refine ⟨x', hsubf, ?_⟩
    rw [href, show y + ρ • B z - q = ρ • (c - A x') by dsimp [q]; module,
      smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  have hF : JF (reflected JG w) = q := (hJF.eq_of_residual_mem (isMonotone_subdifferentialOn _ _) hρ
    (dualSubgradientImage_le_subdifferentialOn A f s c _ hresF)).symm
  have hDR : douglasRachfordStep JG JF w = q - ρ • B z := by
    rw [douglasRachfordStep, hF, hG]
    dsimp [w, q]; module
  have hsubg : -(B.adjoint y') ∈ subdifferentialOn g t z' := by
    have hd := (isMinOn_admmBlockObjective_iff B hg hρ.le hstep.2.2.1).mp hstep.2.2.2.1
    rw [show ρ • (B z' + (α • A x' + (1 - α) • (c - B z) - c + ρ⁻¹ • y)) = y' by
      rw [hstep.2.2.2.2,
        show B z' + (α • A x' + (1 - α) • (c - B z) - c + ρ⁻¹ • y) =
          (α • A x' + (1 - α) • (c - B z) + B z' - c) + ρ⁻¹ • y by abel,
        smul_add, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, add_comm]] at hd
    exact hd
  let w_next := (1 - α) • w + α • douglasRachfordStep JG JF w
  have hw_eq : w_next = y' - ρ • B z' := by
    dsimp [w_next]
    rw [hDR, hstep.2.2.2.2]
    dsimp [w, q]
    module
  exact hw_eq

/-- **Weak convergence of over-relaxed (generalized) two-block ADMM for all `α ∈ (0, 2)`.**
Since `douglasRachfordStep JG JF` is firmly nonexpansive, its reflection
`R := reflected (douglasRachfordStep JG JF)` is nonexpansive, and the over-relaxed ADMM shadow
update is exact Krasnosel'skiĭ–Mann iteration of `R` with constant weight `α / 2 ∈ (0, 1)`.
This differs from [eckstein1992] Theorem 8 by applying to the shadow sequence of
`IsRelaxedADMMStep` in arbitrary real Hilbert spaces. -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := admm) (mode := lastIterate),
  cite eckstein1992 "Theorem 8, weak convergence of generalized ADMM for α ∈ (0, 2)"
    (relation := adapted)]
theorem relaxedADMM_shadow_weak_convergence {α ρ : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hρ : 0 < ρ)
    {f : X → ℝ} {g : Z → ℝ} {s : Set X} {t : Set Z}
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g)
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y}
    {x : ℕ → X} {z : ℕ → Z} {y : ℕ → Y}
    (hstep : ∀ n, IsRelaxedADMMStep α ρ f g s t A B c (z n) (y n) (x n) (z (n + 1)) (y (n + 1)))
    (hstart : -(B.adjoint (y 0)) ∈ subdifferentialOn g t (z 0))
    {JF JG : Y → Y}
    (hJF : (subdifferentialOn (dualConjugateOn A f s c)
      (dualConjugateDomain A f s c)).IsResolvent ρ JF)
    (hJG : (subdifferentialOn (dualConjugateOn B g t 0)
      (dualConjugateDomain B g t 0)).IsResolvent ρ JG)
    {xStar : X} (hxStar : xStar ∈ s) {zStar : Z} (hzStar : zStar ∈ t) {yStar : Y}
    (hsad : IsSaddlePointOn (s ×ˢ t) Set.univ (admmLagrangian f g A B c) (xStar, zStar) yStar) :
    let dF := subdifferentialOn (dualConjugateOn A f s c) (dualConjugateDomain A f s c)
    let dG := subdifferentialOn (dualConjugateOn B g t 0) (dualConjugateDomain B g t 0)
    ∃ wLim ∈ fixedPoints (douglasRachfordStep JG JF),
      JG wLim ∈ (dG.add dF).zeros ∧
      Tendsto (fun n ↦ toWeakSpace ℝ Y (y n - ρ • B (z n))) atTop (𝓝 (toWeakSpace ℝ Y wLim)) := by
  intro dF dG
  have hconsistent (k : ℕ) : -(B.adjoint (y k)) ∈ subdifferentialOn g t (z k) := by
    cases k with
    | zero => exact hstart
    | succ k =>
      have hk := hstep k
      have hd := (isMinOn_admmBlockObjective_iff B hg hρ.le hk.2.2.1).mp hk.2.2.2.1
      rw [show ρ • (B (z (k + 1)) + (α • A (x k) + (1 - α) • (c - B (z k)) - c + ρ⁻¹ • y k)) =
          y (k + 1) by
        rw [hk.2.2.2.2,
          show B (z (k + 1)) + (α • A (x k) + (1 - α) • (c - B (z k)) - c + ρ⁻¹ • y k) =
            (α • A (x k) + (1 - α) • (c - B (z k)) + B (z (k + 1)) - c) + ρ⁻¹ • y k by abel,
          smul_add, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, add_comm]] at hd
      exact hd
  let T := douglasRachfordStep JG JF
  let R := reflected T
  have hT_firm : FirmlyNonexpansive T :=
    firmlyNonexpansive_douglasRachford
      (isMonotone_subdifferentialOn _ _) (isMonotone_subdifferentialOn _ _) hJG hJF hρ.le
  have hR_lip : LipschitzWith 1 R := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, R, reflected]
    have hsplit : (2 : ℝ) • T u - u - ((2 : ℝ) • T v - v) = (2 : ℝ) • (T u - T v) - (u - v) := by
      module
    have hsq : ‖(2 : ℝ) • (T u - T v) - (u - v)‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        mul_pow, inner_smul_left, RCLike.conj_to_real]
      linarith [hT_firm u v]
    rw [hsplit]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hfix_iff (p : Y) : p ∈ fixedPoints T ↔ p ∈ fixedPoints R := by
    simp only [mem_fixedPoints_iff, R, reflected]
    constructor <;> intro h
    · rw [h]; module
    · have he : (2 : ℝ) • (T p - p) = 0 := by
        calc (2 : ℝ) • (T p - p) = ((2 : ℝ) • T p - p) - p := by module
          _ = p - p := by rw [h]
          _ = 0 := sub_self p
      exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left (by norm_num))
  obtain ⟨hfeas, hsubf, hsubg⟩ :=
    (isSaddlePointOn_admmLagrangian_iff f g s t A B c hxStar hzStar yStar).mp hsad
  have hzero : (dG.add dF).zeros.Nonempty := by
    refine ⟨yStar, -(B zStar), ?_, c - A xStar, ?_, ?_⟩
    · exact dualSubgradientImage_le_subdifferentialOn B g t 0 yStar ⟨zStar, hsubg, by simp⟩
    · exact dualSubgradientImage_le_subdifferentialOn A f s c yStar ⟨xStar, hsubf, rfl⟩
    · rw [← hfeas]; abel
  obtain ⟨qStar, hqStar, _⟩ := exists_douglasRachford_eq_self_of_mem_zeros
    (isMonotone_subdifferentialOn _ _) (isMonotone_subdifferentialOn _ _)
    hJG hJF hρ hzero.choose_spec
  have hfixR : (fixedPoints R).Nonempty :=
    ⟨qStar, (hfix_iff qStar).mp (mem_fixedPoints_iff.mpr hqStar)⟩
  have hθ : ∀ _ : ℕ, α / 2 ∈ Icc (0 : ℝ) 1 := fun _ ↦ ⟨by linarith, by linarith⟩
  obtain ⟨⟨wLim, hwLimR, hlim⟩, -⟩ := krasnoselskiiMann_weak_convergence
    (x₀ := y 0 - ρ • B (z 0)) hR_lip hfixR hθ
    (fun hs ↦ by
      have h0 : Tendsto (fun _ : ℕ ↦ (α / 2) * (1 - α / 2)) atTop (𝓝 0) :=
        hs.tendsto_atTop_zero
      have hpos : 0 < (α / 2) * (1 - α / 2) := mul_pos (by linarith) (by linarith)
      linarith [tendsto_nhds_unique h0 tendsto_const_nhds])
  have hw_eq (n : ℕ) :
      y n - ρ • B (z n) = krasnoselskiiMann R (fun _ ↦ α / 2) (y 0 - ρ • B (z 0)) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [krasnoselskiiMann_succ, ← ih,
        ← relaxedADMM_shadow_eq_mann_step hρ hf hg (hstep n) (hconsistent n) hJF hJG]
      dsimp [R, T, reflected]
      module
  have hwLimT : wLim ∈ fixedPoints T := (hfix_iff wLim).mpr hwLimR
  exact ⟨wLim, hwLimT, douglasRachford_shadow_mem_zeros hJG hJF hρ (mem_fixedPoints_iff.mp hwLimT),
    hlim.congr fun n ↦ congrArg (toWeakSpace ℝ Y) (hw_eq n).symm⟩

end RelaxedADMM

end OptimizationDynamics
