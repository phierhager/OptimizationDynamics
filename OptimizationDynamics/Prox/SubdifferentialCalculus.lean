/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Prox.Convex
import OptimizationDynamics.Prox.FenchelRockafellar

/-!
# Qualified convex subdifferential sum and composite rules

The continuous-dual sandwich theorem constructs multipliers for a convex composite sum.
Riesz representation expresses them in the existing Hilbert-space graph API. Subtracting
a linear objective then proves the full qualified sum and chain rule, without differentiability
of either summand or closedness of either effective domain.
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.ConvexDuality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Subtracting a continuous linear functional preserves convexity on the effective domain. -/
theorem convexOn_sub_linear {f : E → ℝ} {s : Set E} (hf : ConvexOn ℝ s f)
    (u : StrongDual ℝ E) : ConvexOn ℝ s (fun x ↦ f x - u x) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := hf.2 hx hy ha hb hab
  simp only [map_add, map_smul, smul_eq_mul]
  change f (a • x + b • y) ≤ a * f x + b * f y at h
  linarith

end ConvexDuality

namespace Prox

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {f : H → ℝ} {g : K → ℝ} {s : Set H} {t : Set K} {A : H →L[ℝ] K}

/-- A feasible point minimizes a qualified convex composite sum exactly when the two existing
subdifferential graphs balance through the adjoint of the linear map. Multipliers are
constructed from the continuous-dual separation theorem. -/
@[main_result, folklore]
theorem isMinOn_add_comp_iff_exists_subdifferential (hf : ConvexOn ℝ s f)
    (hg : ConvexOn ℝ t g) (A : H →L[ℝ] K) {x₀ : H} (hx₀ : x₀ ∈ s) {M : ℝ}
    (hM : ∀ᶠ z in 𝓝 (A x₀), z ∈ t ∧ g z ≤ M) {x : H} (hx : x ∈ s) (hAx : A x ∈ t) :
    IsMinOn (fun y ↦ f y + g (A y)) (s ∩ A ⁻¹' t) x ↔
      ∃ w ∈ subdifferentialOn g t (A x), -(A.adjoint w) ∈ subdifferentialOn f s x := by
  rw [ConvexDuality.isMinOn_add_comp_iff_exists_dual hf hg A hx₀ hM hx hAx]
  constructor
  · rintro ⟨u, hfu, hgu⟩
    let w := (InnerProductSpace.toDual ℝ K).symm u
    have hu (z : K) : u z = ⟪w, z⟫_ℝ := InnerProductSpace.toDual_symm_apply.symm
    refine ⟨w, ⟨hAx, fun z hz ↦ ?_⟩, ⟨hx, fun y hy ↦ ?_⟩⟩
    · rw [← hu]
      exact hgu z hz
    · rw [inner_neg_left, A.adjoint_inner_left, ← hu]
      exact hfu y hy
  · rintro ⟨w, hwg, hwf⟩
    refine ⟨innerSL ℝ w, fun y hy ↦ ?_, fun z hz ↦ ?_⟩
    · have h := hwf.2 y hy
      rw [inner_neg_left, A.adjoint_inner_left] at h
      exact h
    · exact hwg.2 z hz

/-- **Moreau–Rockafellar composite sum rule.** A local finite upper bound on the second term
constructs the subgradient decomposition of `f + g ∘ A`. This differs from
[rockafellar1970b] in its Hilbert-space generality, explicit effective domains, and local
finite-upper-bound qualification. Neither summand needs to be differentiable or closed. -/
@[main_result, cite rockafellar1970b "Convex subdifferential sum and chain rules"
  (relation := adapted)]
theorem mem_subdifferentialOn_add_comp_iff (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g)
    (A : H →L[ℝ] K) {x₀ : H} (hx₀ : x₀ ∈ s) {M : ℝ}
    (hM : ∀ᶠ z in 𝓝 (A x₀), z ∈ t ∧ g z ≤ M) {u x : H} :
    u ∈ subdifferentialOn (fun y ↦ f y + g (A y)) (s ∩ A ⁻¹' t) x ↔
      ∃ w ∈ subdifferentialOn g t (A x), u - A.adjoint w ∈ subdifferentialOn f s x := by
  constructor
  · intro hu
    let f₀ := fun y ↦ f y - ⟪u, y⟫_ℝ
    have hf₀ : ConvexOn ℝ s f₀ := ConvexDuality.convexOn_sub_linear hf (innerSL ℝ u)
    have hmin : IsMinOn (fun y ↦ f₀ y + g (A y)) (s ∩ A ⁻¹' t) x := by
      intro y hy
      have h := hu.2 y hy
      change f x + g (A x) + ⟪u, y - x⟫_ℝ ≤ f y + g (A y) at h
      rw [inner_sub_right] at h
      change f x - ⟪u, x⟫_ℝ + g (A x) ≤ f y - ⟪u, y⟫_ℝ + g (A y)
      linarith
    obtain ⟨w, hwg, hwf⟩ :=
      (isMinOn_add_comp_iff_exists_subdifferential hf₀ hg A hx₀ hM hu.1.1 hu.1.2).mp hmin
    refine ⟨w, hwg, ⟨hu.1.1, fun y hy ↦ ?_⟩⟩
    have h := hwf.2 y hy
    change f x - ⟪u, x⟫_ℝ + ⟪-(A.adjoint w), y - x⟫_ℝ ≤ f y - ⟪u, y⟫_ℝ at h
    rw [inner_neg_left] at h
    rw [inner_sub_left, inner_sub_right]
    linarith
  · rintro ⟨w, hwg, hwf⟩
    refine ⟨⟨hwf.1, hwg.1⟩, fun y hy ↦ ?_⟩
    have h1 := hwf.2 y hy.1
    have h2 := hwg.2 (A y) hy.2
    rw [inner_sub_left] at h1
    rw [← map_sub, ← A.adjoint_inner_left] at h2
    change f x + g (A x) + ⟪u, y - x⟫_ℝ ≤ f y + g (A y)
    linarith

omit [CompleteSpace H] in
/-- The unconstrained zero objective has precisely the zero subgradient. -/
theorem subdifferentialOn_zero_univ (x : H) :
    subdifferentialOn (fun _ : H ↦ 0) univ x = {0} := by
  ext u
  constructor
  · intro hu
    have h := hu.2 (x + u) (mem_univ _)
    simp only [zero_add, add_sub_cancel_left, real_inner_self_eq_norm_sq] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))
  · rintro rfl
    exact ⟨mem_univ _, fun _ _ ↦ by simp⟩

/-- **Qualified subdifferential chain rule.** A subgradient of a convex linear composite is
the adjoint image of an actual subgradient of the outer function. This differs from
[rockafellar1970b] in its Hilbert-space generality and local finite-upper-bound qualification. -/
@[main_result, cite rockafellar1970b "Convex subdifferential chain rule" (relation := adapted)]
theorem mem_subdifferentialOn_comp_iff (hg : ConvexOn ℝ t g) (A : H →L[ℝ] K) {x₀ : H}
    {M : ℝ} (hM : ∀ᶠ z in 𝓝 (A x₀), z ∈ t ∧ g z ≤ M) {u x : H} :
    u ∈ subdifferentialOn (fun y ↦ g (A y)) (A ⁻¹' t) x ↔
      ∃ w ∈ subdifferentialOn g t (A x), u = A.adjoint w := by
  simpa only [zero_add, univ_inter, subdifferentialOn_zero_univ, mem_singleton_iff,
    sub_eq_zero] using mem_subdifferentialOn_add_comp_iff
      (convexOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ))) hg A (mem_univ x₀) hM

section Sum

variable {g : H → ℝ} {t : Set H}

/-- The qualified sum rule for two possibly nonsmooth objectives on different domains. -/
theorem mem_subdifferentialOn_add_domains_iff (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g)
    {x₀ : H} (hx₀ : x₀ ∈ s) {M : ℝ} (hM : ∀ᶠ z in 𝓝 x₀, z ∈ t ∧ g z ≤ M) {u x : H} :
    u ∈ subdifferentialOn (fun y ↦ f y + g y) (s ∩ t) x ↔
      ∃ w ∈ subdifferentialOn g t x, u - w ∈ subdifferentialOn f s x := by
  have hpre : (ContinuousLinearMap.id ℝ H) ⁻¹' t = t := by ext y; rfl
  simpa only [ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id,
    hpre] using mem_subdifferentialOn_add_comp_iff hf hg
      (ContinuousLinearMap.id ℝ H) hx₀ hM (u := u) (x := x)

/-- **Moreau–Rockafellar sum rule** in the existing operator graph API. This differs from
[rockafellar1970b] by using arbitrary real Hilbert spaces, real-valued effective domains,
and the local finite-upper-bound qualification. No smooth summand is assumed. -/
@[main_result, cite rockafellar1970b "Convex subdifferential sum rule" (relation := adapted)]
theorem subdifferentialOn_add_eq_add (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g)
    {x₀ : H} (hx₀ : x₀ ∈ s) {M : ℝ} (hM : ∀ᶠ z in 𝓝 x₀, z ∈ t ∧ g z ≤ M) :
    subdifferentialOn (fun y ↦ f y + g y) (s ∩ t) =
      (subdifferentialOn f s).add (subdifferentialOn g t) := by
  funext x
  ext u
  rw [mem_subdifferentialOn_add_domains_iff hf hg hx₀ hM]
  constructor
  · rintro ⟨w, hwg, hwf⟩
    exact ⟨u - w, hwf, w, hwg, sub_add_cancel _ _⟩
  · rintro ⟨v, hv, w, hw, he⟩
    refine ⟨w, hw, ?_⟩
    rw [← he, add_sub_cancel_right]
    exact hv

end Sum

end Prox

end OptimizationDynamics
