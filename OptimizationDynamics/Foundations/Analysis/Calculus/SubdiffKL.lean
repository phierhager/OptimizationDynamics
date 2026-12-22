/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected subdifferential KL section from
PaperLib/Optimization/VariationalAnalysis/LimitingSubdiff.lean in formal-papers, commit
6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026f]).
Changes: shared limiting gradient and desingularizer interfaces, explicit infinite-value
and nonempty compact-set guards, minimal independent dependencies, Lean/mathlib v4.34.1.
-/

module

public import OptimizationDynamics.Foundations.Analysis.Calculus.Desingularizing
public import OptimizationDynamics.Foundations.Analysis.Calculus.LimitingSubdiff
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import OptimizationDynamics.Meta.Provenance

/-!
# Intrinsic norm-limiting KL inequalities and compact uniformization

Pointwise local subdifferential KL properties on a nonempty compact constant finite level
set construct one desingularizer and actual spatial and energy radii on a tube around it.
Both infinite energy values remain explicit. No supplied uniform inequality, metric slope,
finite dimensionality, completeness, or lower semicontinuity is assumed.
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace OptimizationDynamics.VariationalAnalysis

section SubdiffKL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An extended-real functional `φ : E → EReal` satisfies the *subdifferential Kurdyka–Łojasiewicz
inequality* on `U ⊆ E` at critical level `c_star` over `(c_star, c_star + η)` with concave
desingularizing function `ψ` if `IsDesingularizingOn η ψ` holds and every `x ∈ U` with
finite energy `(φ x).toReal ∈ Set.Ioo c_star (c_star + η)` satisfies
`1 ≤ deriv ψ ((φ x).toReal - c_star) * ‖ξ‖` for every `ξ ∈ limitingSubdiff φ x`. -/
def SatisfiesSubdiffKLOn (φ : E → EReal) (U : Set E) (c_star η : ℝ) (ψ : ℝ → ℝ) : Prop :=
  IsDesingularizingOn η ψ ∧
    ∀ x ∈ U, φ x ≠ ⊥ → φ x ≠ ⊤ → (φ x).toReal ∈ Set.Ioo c_star (c_star + η) →
      ∀ ξ ∈ limitingSubdiff φ x, 1 ≤ deriv ψ ((φ x).toReal - c_star) * ‖ξ‖

/-- Definitional unfolding of `OptimizationDynamics.VariationalAnalysis.SatisfiesSubdiffKLOn`. -/
theorem satisfiesSubdiffKLOn_def (φ : E → EReal) (U : Set E) (c_star η : ℝ) (ψ : ℝ → ℝ) :
    SatisfiesSubdiffKLOn φ U c_star η ψ =
      (IsDesingularizingOn η ψ ∧
        ∀ x ∈ U, φ x ≠ ⊥ → φ x ≠ ⊤ → (φ x).toReal ∈ Set.Ioo c_star (c_star + η) →
          ∀ ξ ∈ limitingSubdiff φ x, 1 ≤ deriv ψ ((φ x).toReal - c_star) * ‖ξ‖) := rfl

/-- Simplification equivalence for
`OptimizationDynamics.VariationalAnalysis.SatisfiesSubdiffKLOn`. -/
@[simp, grind =]
theorem satisfiesSubdiffKLOn_iff {φ : E → EReal} {U : Set E} {c_star η : ℝ} {ψ : ℝ → ℝ} :
    SatisfiesSubdiffKLOn φ U c_star η ψ ↔
      IsDesingularizingOn η ψ ∧
        ∀ x ∈ U, φ x ≠ ⊥ → φ x ≠ ⊤ → (φ x).toReal ∈ Set.Ioo c_star (c_star + η) →
          ∀ ξ ∈ limitingSubdiff φ x, 1 ≤ deriv ψ ((φ x).toReal - c_star) * ‖ξ‖ := Iff.rfl

/-- Subset monotonicity of `SatisfiesSubdiffKLOn`. -/
theorem SatisfiesSubdiffKLOn.mono_set {φ : E → EReal} {U V : Set E} {c_star η : ℝ} {ψ : ℝ → ℝ}
    (h : SatisfiesSubdiffKLOn φ U c_star η ψ) (hVU : V ⊆ U) :
    SatisfiesSubdiffKLOn φ V c_star η ψ :=
  ⟨h.1, fun x hx ↦ h.2 x (hVU hx)⟩

/-- Horizon restriction of `SatisfiesSubdiffKLOn` to `0 < η' ≤ η`. -/
theorem SatisfiesSubdiffKLOn.mono_eta {φ : E → EReal} {U : Set E} {c_star η η' : ℝ} {ψ : ℝ → ℝ}
    (h : SatisfiesSubdiffKLOn φ U c_star η ψ) (hη' : 0 < η') (hle : η' ≤ η) :
    SatisfiesSubdiffKLOn φ U c_star η' ψ :=
  ⟨h.1.mono hη' hle, fun x hx hbot htop hmem ↦
    h.2 x hx hbot htop ⟨hmem.1, by linarith [hmem.2]⟩⟩

/-- An extended-real functional `φ : E → EReal` satisfies the *local subdifferential
Kurdyka–Łojasiewicz property at `x₀`* if `φ x₀` is finite and there exist a neighborhood
`U ∈ 𝓝 x₀`, a horizon `η > 0`, and a desingularizing function `ψ` such that
`SatisfiesSubdiffKLOn φ U (φ x₀).toReal η ψ`. -/
def HasLocalSubdiffKLAt (φ : E → EReal) (x₀ : E) : Prop :=
  φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
    ∃ U ∈ 𝓝 x₀, ∃ η ψ, SatisfiesSubdiffKLOn φ U (φ x₀).toReal η ψ

/-- Definitional unfolding of `OptimizationDynamics.VariationalAnalysis.HasLocalSubdiffKLAt`. -/
theorem hasLocalSubdiffKLAt_def (φ : E → EReal) (x₀ : E) :
    HasLocalSubdiffKLAt φ x₀ =
      (φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
        ∃ U ∈ 𝓝 x₀, ∃ η ψ, SatisfiesSubdiffKLOn φ U (φ x₀).toReal η ψ) := rfl

/-- Simplification equivalence for
`OptimizationDynamics.VariationalAnalysis.HasLocalSubdiffKLAt`. -/
@[simp, grind =]
theorem hasLocalSubdiffKLAt_iff {φ : E → EReal} {x₀ : E} :
    HasLocalSubdiffKLAt φ x₀ ↔
      φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
        ∃ U ∈ 𝓝 x₀, ∃ η ψ, SatisfiesSubdiffKLOn φ U (φ x₀).toReal η ψ := Iff.rfl

/-- An extended-real functional `φ : E → EReal` is a *subdifferential Kurdyka–Łojasiewicz
function* if it satisfies `HasLocalSubdiffKLAt φ x` at every point `x` with nonempty
`limitingSubdiff φ x`. -/
def IsSubdiffKLFun (φ : E → EReal) : Prop :=
  ∀ x, (limitingSubdiff φ x).Nonempty → HasLocalSubdiffKLAt φ x

/-- Definitional unfolding of `OptimizationDynamics.VariationalAnalysis.IsSubdiffKLFun`. -/
theorem isSubdiffKLFun_def (φ : E → EReal) :
    IsSubdiffKLFun φ = (∀ x, (limitingSubdiff φ x).Nonempty → HasLocalSubdiffKLAt φ x) := rfl

/-- Simplification equivalence for `OptimizationDynamics.VariationalAnalysis.IsSubdiffKLFun`. -/
@[simp, grind =]
theorem isSubdiffKLFun_iff {φ : E → EReal} :
    IsSubdiffKLFun φ ↔ ∀ x, (limitingSubdiff φ x).Nonempty → HasLocalSubdiffKLAt φ x := Iff.rfl

private lemma isDesingularizingOn_const_mul {η c : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsDesingularizingOn η ψ) (hc : 0 < c) :
    IsDesingularizingOn η (fun r ↦ c * ψ r) := by
  refine ⟨hψ.eta_pos, by simp [hψ.map_zero], continuousOn_const.mul hψ.continuousOn,
    hψ.concaveOn.smul hc.le, fun r hr ↦ ?_⟩
  have hd : HasDerivAt (fun t ↦ c * ψ t) (c * deriv ψ r) r :=
    (hψ.differentiableAt hr).hasDerivAt.const_mul c
  exact ⟨hd.differentiableAt, hd.deriv.symm ▸ mul_pos hc (hψ.deriv_pos hr)⟩

private lemma continuousOn_finset_sum_real {ι : Type*} (s : Finset ι) {S : Set ℝ}
    {ψ : ι → ℝ → ℝ} (h : ∀ i ∈ s, ContinuousOn (ψ i) S) :
    ContinuousOn (fun r ↦ ∑ i ∈ s, ψ i r) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun r _ ↦ by simp [Finset.sum_insert ha]

private lemma concaveOn_finset_sum_real {ι : Type*} (s : Finset ι) {S : Set ℝ}
    (hS : Convex ℝ S) {ψ : ι → ℝ → ℝ} (h : ∀ i ∈ s, ConcaveOn ℝ S (ψ i)) :
    ConcaveOn ℝ S (fun r ↦ ∑ i ∈ s, ψ i r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using concaveOn_const (0 : ℝ) hS
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun r _ ↦ by simp [Finset.sum_insert ha]

private lemma isDesingularizingOn_finset_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {η : ℝ} {ψ : ι → ℝ → ℝ} (hη : 0 < η)
    (hψ : ∀ i ∈ s, IsDesingularizingOn η (ψ i)) :
    IsDesingularizingOn η (fun r ↦ ∑ i ∈ s, ψ i r) := by
  refine ⟨hη, Finset.sum_eq_zero fun i hi ↦ (hψ i hi).map_zero,
    continuousOn_finset_sum_real s fun i hi ↦ (hψ i hi).continuousOn,
    concaveOn_finset_sum_real s (convex_Ico 0 η) fun i hi ↦ (hψ i hi).concaveOn, fun r hr ↦ ?_⟩
  have hderiv : HasDerivAt (fun t ↦ ∑ i ∈ s, ψ i t) (∑ i ∈ s, deriv (ψ i) r) r :=
    HasDerivAt.fun_sum fun i hi ↦ ((hψ i hi).differentiableAt hr).hasDerivAt
  exact ⟨hderiv.differentiableAt,
    hderiv.deriv.symm ▸ Finset.sum_pos (fun i hi ↦ (hψ i hi).deriv_pos hr) hs⟩

/-- **Uniformized Kurdyka–Łojasiewicz Lemma** (Bolte–Sabach–Teboulle 2014, Lemma 6): if `Ω` is a
nonempty compact subset of `E` on which `φ` takes the constant finite value `c_star` and
`HasLocalSubdiffKLAt φ x` holds at every `x ∈ Ω`, then there exist `ε > 0`, `η > 0`, and a single
concave desingularizing function `ψ` such that `SatisfiesSubdiffKLOn` holds on the `ε`-tubular
neighborhood `{x | Metric.infDist x Ω < ε}`.
This differs from [paperlib2026f] by reusing the shared norm-limiting subdifferential
and independent desingularizer API on the pinned Lean/mathlib toolchain.
-/
@[main_result, cite paperlib2026f (relation := adapted)]
theorem exists_uniform_subdiffKL_of_isCompact {φ : E → EReal} {Ω : Set E} {c_star : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    (hconst : ∀ x ∈ Ω, φ x = (c_star : EReal))
    (hkl : ∀ x ∈ Ω, HasLocalSubdiffKLAt φ x) :
    ∃ ε > (0 : ℝ), ∃ η ψ,
      SatisfiesSubdiffKLOn φ {x : E | Metric.infDist x Ω < ε} c_star η ψ := by
  have hex : ∀ x : Ω, ∃ (r η : ℝ) (ψ : ℝ → ℝ),
      0 < r ∧ SatisfiesSubdiffKLOn φ (Metric.ball x.1 r) c_star η ψ := by
    intro x
    obtain ⟨_, _, U, hU, η, ψ, hsat⟩ := hkl x.1 x.2
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    have htr : (φ x.1).toReal = c_star := by rw [hconst x.1 x.2, EReal.toReal_coe]
    rw [htr] at hsat
    exact ⟨r, η, ψ, hr, hsat.mono_set hball⟩
  choose r η ψ hr_pos hsat using hex
  have hcover : Ω ⊆ ⋃ x : Ω, Metric.ball x.1 (r x / 2) := fun x hx ↦
    Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨x, hx⟩))⟩
  obtain ⟨s, hs_cover⟩ := hΩ_comp.elim_finite_subcover
    (fun x : Ω ↦ Metric.ball x.1 (r x / 2)) (fun _ ↦ Metric.isOpen_ball) hcover
  have hs_ne : s.Nonempty := by
    obtain ⟨w, hw⟩ := hΩ_ne
    obtain ⟨x, hx, _⟩ := Set.mem_iUnion₂.1 (hs_cover hw)
    exact ⟨x, hx⟩
  let ε : ℝ := s.inf' hs_ne fun x ↦ r x / 2
  let η₀ : ℝ := s.inf' hs_ne fun x ↦ η x
  let ψ₀ : ℝ → ℝ := fun t ↦ ∑ x ∈ s, ψ x t
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hs_ne).2 fun x _ ↦ half_pos (hr_pos x)
  have hη₀_pos : 0 < η₀ := (Finset.lt_inf'_iff hs_ne).2 fun x _ ↦ (hsat x).1.eta_pos
  have hdes : IsDesingularizingOn η₀ ψ₀ :=
    isDesingularizingOn_finset_sum hs_ne hη₀_pos fun x hx ↦
      (hsat x).1.mono hη₀_pos (Finset.inf'_le (f := fun z ↦ η z) hx)
  refine ⟨ε, hε_pos, η₀, ψ₀, hdes, fun y hy hbot htop hval ξ hξ ↦ ?_⟩
  obtain ⟨w, hwΩ, hyw⟩ := (Metric.infDist_lt_iff hΩ_ne).1 hy
  obtain ⟨x, hxs, hwx⟩ := Set.mem_iUnion₂.1 (hs_cover hwΩ)
  have hyx : y ∈ Metric.ball x.1 (r x) := by
    rw [Metric.mem_ball] at hwx ⊢
    have hε_le : ε ≤ r x / 2 := Finset.inf'_le (f := fun z ↦ r z / 2) hxs
    have htri : dist y x.1 ≤ dist y w + dist w x.1 := dist_triangle y w x.1
    linarith
  have hη_le : η₀ ≤ η x := Finset.inf'_le (f := fun z ↦ η z) hxs
  have hval_x : (φ y).toReal ∈ Set.Ioo c_star (c_star + η x) :=
    ⟨hval.1, by linarith [hval.2]⟩
  have h1 := (hsat x).2 y hyx hbot htop hval_x ξ hξ
  set t : ℝ := (φ y).toReal - c_star
  have ht : t ∈ Set.Ioo 0 η₀ := ⟨sub_pos.2 hval.1, by linarith [hval.2]⟩
  have hderiv_eq : deriv ψ₀ t = ∑ z ∈ s, deriv (ψ z) t :=
    (HasDerivAt.fun_sum fun z hz ↦
      (((hsat z).1.mono hη₀_pos
        (Finset.inf'_le (f := fun u ↦ η u) hz)).differentiableAt ht).hasDerivAt).deriv
  have hderiv_le : deriv (ψ x) t ≤ deriv ψ₀ t := by
    rw [hderiv_eq]
    exact Finset.single_le_sum (fun z hz ↦
      (((hsat z).1.mono hη₀_pos (Finset.inf'_le (f := fun u ↦ η u) hz)).deriv_pos ht).le) hxs
  exact h1.trans (mul_le_mul_of_nonneg_right hderiv_le (norm_nonneg ξ))

private lemma hasLocalSubdiffKLAt_comp_continuousLinearEquiv_of {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {ψ : B → EReal} (f : A ≃L[ℝ] B) {a : A}
    (h : HasLocalSubdiffKLAt ψ (f a)) :
    HasLocalSubdiffKLAt (ψ ∘ f) a := by
  rcases h with ⟨hbot, htop, U, hU, η, χ, hdes, hkl⟩
  let C : ℝ := ‖(f.symm : B →L[ℝ] A)‖ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨hbot, htop, f ⁻¹' U, (f.continuous.continuousAt (x := a)).preimage_mem_nhds hU,
    η, fun r ↦ C * χ r, isDesingularizingOn_const_mul hdes hC_pos,
    fun y hy hybot hytop hyval ζ hζ ↦ ?_⟩
  dsimp only [Function.comp_apply] at hybot hytop hyval
  set ξ : B →L[ℝ] ℝ := ζ.comp (f.symm : B →L[ℝ] A)
  have hξ_comp : ξ.comp (f : A →L[ℝ] B) = ζ := by ext v; simp [ξ]
  have hξ_mem : ξ ∈ limitingSubdiff ψ (f y) :=
    (mem_limitingSubdiff_comp_continuousLinearEquiv f).1 (by rwa [hξ_comp])
  have h1 := hkl (f y) hy hybot hytop hyval ξ hξ_mem
  have hnorm : ‖ξ‖ ≤ C * ‖ζ‖ := by
    calc ‖ξ‖ ≤ ‖ζ‖ * ‖(f.symm : B →L[ℝ] A)‖ := ζ.opNorm_comp_le (f.symm : B →L[ℝ] A)
      _ = ‖(f.symm : B →L[ℝ] A)‖ * ‖ζ‖ := mul_comm _ _
      _ ≤ C * ‖ζ‖ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg ζ)
  have hr : (ψ (f y)).toReal - (ψ (f a)).toReal ∈ Set.Ioo 0 η :=
    ⟨sub_pos.2 hyval.1, by linarith [hyval.2]⟩
  have hderiv : deriv (fun r ↦ C * χ r) ((ψ (f y)).toReal - (ψ (f a)).toReal) =
      C * deriv χ ((ψ (f y)).toReal - (ψ (f a)).toReal) :=
    ((hdes.differentiableAt hr).hasDerivAt.const_mul C).deriv
  dsimp only [Function.comp_apply]
  rw [hderiv, mul_comm C, mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left hnorm (hdes.deriv_pos hr).le)

/-- Linear-homeomorphism invariance of `HasLocalSubdiffKLAt`.
This differs from [paperlib2026f] by reusing the shared norm-limiting subdifferential
and independent desingularizer API on the pinned Lean/mathlib toolchain.
-/
@[main_result, cite paperlib2026f (relation := adapted)]
theorem hasLocalSubdiffKLAt_comp_continuousLinearEquiv {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : F → EReal} (e : E ≃L[ℝ] F) {x : E} :
    HasLocalSubdiffKLAt (φ ∘ e) x ↔ HasLocalSubdiffKLAt φ (e x) := by
  refine ⟨fun h ↦ ?_, hasLocalSubdiffKLAt_comp_continuousLinearEquiv_of e⟩
  have hback := hasLocalSubdiffKLAt_comp_continuousLinearEquiv_of (ψ := φ ∘ e) e.symm (a := e x)
    (by rwa [ContinuousLinearEquiv.symm_apply_apply])
  have hcomp_eq : (φ ∘ e) ∘ e.symm = φ := by ext y; simp
  rwa [hcomp_eq] at hback

/-- Linear-homeomorphism invariance of `IsSubdiffKLFun`.
This differs from [paperlib2026f] by reusing the shared norm-limiting subdifferential
and independent desingularizer API on the pinned Lean/mathlib toolchain.
-/
@[main_result, cite paperlib2026f (relation := adapted)]
theorem isSubdiffKLFun_comp_continuousLinearEquiv {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : F → EReal} (e : E ≃L[ℝ] F) :
    IsSubdiffKLFun (φ ∘ e) ↔ IsSubdiffKLFun φ := by
  constructor
  · intro h y ⟨ξ, hξ⟩
    have hne : (limitingSubdiff (φ ∘ e) (e.symm y)).Nonempty :=
      ⟨ξ.comp (e : E →L[ℝ] F),
        (mem_limitingSubdiff_comp_continuousLinearEquiv e).2 (by simpa using hξ)⟩
    have hloc := h (e.symm y) hne
    simpa using (hasLocalSubdiffKLAt_comp_continuousLinearEquiv e).1 hloc
  · intro h x ⟨ζ, hζ⟩
    have hξ : ζ.comp (e.symm : F →L[ℝ] E) ∈ limitingSubdiff φ (e x) :=
      (mem_limitingSubdiff_comp_continuousLinearEquiv e).1 (by
        have hcomp : (ζ.comp (e.symm : F →L[ℝ] E)).comp (e : E →L[ℝ] F) = ζ := by ext v; simp
        rwa [hcomp])
    exact (hasLocalSubdiffKLAt_comp_continuousLinearEquiv e).2 (h (e x) ⟨_, hξ⟩)

end SubdiffKL

end OptimizationDynamics.VariationalAnalysis
