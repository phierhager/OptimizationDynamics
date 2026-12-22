/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import OptimizationDynamics.Foundations.Topology.Sequences

/-!
# The weak topology of a normed space

Weak convergence of a sequence `x` to `a` in a normed space `E` is convergence of
`toWeakSpace ℝ E ∘ x` to `toWeakSpace ℝ E a` in mathlib's `WeakSpace`. This file collects the
basic facts about it that the convergence theory of first-order methods uses, and introduces
reflexive normed spaces.

## Main definitions

* `NormedSpace.IsReflexive 𝕜 E`: the canonical embedding of `E` into its bidual is surjective.

## Main results

* `tendsto_toWeakSpace_iff`: weak convergence is convergence against every continuous linear
  functional.
* `Convex.isClosed_toWeakSpace_image_iff`: a convex set is weakly closed if and only if it is
  closed (Mazur).
* `isBounded_iff_forall_isBounded_image_strongDual`: weakly bounded sets are bounded (a
  consequence of the uniform boundedness principle).
* `isBounded_range_of_tendsto_toWeakSpace`: weakly convergent sequences are bounded.
* `IsSeqCompact.isBounded_preimage_toWeakSpace`, `IsCompact.isBounded_preimage_toWeakSpace`:
  weakly (sequentially) compact sets are bounded.
* `NormedSpace.IsReflexive.isCompact_toWeakSpace_image`: in a reflexive space, bounded closed
  convex sets are weakly compact.
* `NormedSpace.IsReflexive.completeSpace`: reflexive spaces are complete.
* `tendsto_toWeakSpace_iff_of_finiteDimensional`: in finite dimensions weak convergence is norm
  convergence.
* `IsCompactOperator.tendsto_of_tendsto_toWeakSpace`: a compact operator maps weakly convergent
  sequences to norm convergent sequences.
* Instances: complete inner product spaces and finite-dimensional spaces are reflexive.

Intended for upstreaming (next to `Mathlib.Analysis.Normed.Module.WeakDual`).
-/

@[expose] public section

open Bornology Filter Function Set Topology

section TopologicalModule

variable {𝕜 E α : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
  {l : Filter α} {f : α → E} {a : E}

/-- Convergence in the weak topology is convergence against every continuous linear functional. -/
theorem tendsto_toWeakSpace_iff :
    Tendsto (fun i ↦ toWeakSpace 𝕜 E (f i)) l (𝓝 (toWeakSpace 𝕜 E a)) ↔
      ∀ g : StrongDual 𝕜 E, Tendsto (fun i ↦ g (f i)) l (𝓝 (g a)) := by
  have hind : IsInducing
      (fun (x : WeakSpace 𝕜 E) (y : StrongDual 𝕜 E) ↦ (topDualPairing 𝕜 E).flip x y) := ⟨rfl⟩
  rw [hind.tendsto_nhds_iff, tendsto_pi_nhds]
  rfl

/-- Convergence implies weak convergence. -/
theorem Filter.Tendsto.toWeakSpace (h : Tendsto f l (𝓝 a)) :
    Tendsto (fun i ↦ toWeakSpace 𝕜 E (f i)) l (𝓝 (toWeakSpace 𝕜 E a)) :=
  ((toWeakSpaceCLM 𝕜 E).continuous.tendsto a).comp h

end TopologicalModule

section Real

variable {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {l : Filter α}
  {f : α → E} {a : E}

/-- **Mazur's theorem**, closedness form: a closed convex set is weakly closed. -/
theorem Convex.isClosed_toWeakSpace_image (hs : Convex ℝ s) (hc : IsClosed s) :
    IsClosed (toWeakSpace ℝ E '' s) := by
  rw [← closure_eq_iff_isClosed, ← hs.toWeakSpace_closure ℝ, hc.closure_eq]

/-- A convex set is weakly closed if and only if it is closed. -/
theorem Convex.isClosed_toWeakSpace_image_iff (hs : Convex ℝ s) :
    IsClosed (toWeakSpace ℝ E '' s) ↔ IsClosed s := by
  refine ⟨fun h ↦ ?_, hs.isClosed_toWeakSpace_image⟩
  have : s = toWeakSpaceCLM ℝ E ⁻¹' (toWeakSpace ℝ E '' s) := by
    ext x
    simp
  rw [this]
  exact h.preimage (toWeakSpaceCLM ℝ E).continuous

/-- A closed convex set contains the weak limits of its sequences (and nets). -/
theorem Convex.mem_of_tendsto_toWeakSpace [l.NeBot] (hs : Convex ℝ s) (hc : IsClosed s)
    (hf : ∀ᶠ i in l, f i ∈ s)
    (h : Tendsto (fun i ↦ toWeakSpace ℝ E (f i)) l (𝓝 (toWeakSpace ℝ E a))) : a ∈ s := by
  obtain ⟨b, hb, hba⟩ := (hs.isClosed_toWeakSpace_image hc).mem_of_tendsto h
    (hf.mono fun i hi ↦ mem_image_of_mem _ hi)
  rwa [← (toWeakSpace ℝ E).injective hba]

end Real

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜]

section Seminormed

variable [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {s : Set E}

/-- A set is bounded if and only if it is *weakly bounded*: its image under every continuous
linear functional is bounded. The nontrivial direction is the uniform boundedness principle
applied to the image of `s` in the bidual. -/
theorem isBounded_iff_forall_isBounded_image_strongDual :
    IsBounded s ↔ ∀ g : StrongDual 𝕜 E, IsBounded (g '' s) := by
  refine ⟨fun hs g ↦ g.lipschitzWith.isBounded_image hs, fun h ↦ ?_⟩
  have hpt : ∀ g : StrongDual 𝕜 E, ∃ C, ∀ x : s, ‖NormedSpace.inclusionInDoubleDual 𝕜 E x g‖ ≤ C :=
    fun g ↦ let ⟨C, hC⟩ := (h g).exists_norm_le; ⟨C, fun x ↦ hC _ (mem_image_of_mem g x.2)⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  refine isBounded_iff_forall_norm_le.mpr ⟨C, fun x hx ↦ ?_⟩
  rw [← (NormedSpace.inclusionInDoubleDualLi 𝕜).norm_map x]
  exact hC ⟨x, hx⟩

/-- A weakly convergent sequence is bounded. -/
theorem isBounded_range_of_tendsto_toWeakSpace {x : ℕ → E} {a : E}
    (h : Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 (toWeakSpace 𝕜 E a))) :
    IsBounded (range x) := by
  refine (isBounded_iff_forall_isBounded_image_strongDual (𝕜 := 𝕜)).mpr fun g ↦ ?_
  rw [← range_comp]
  exact Metric.isBounded_range_of_tendsto _ (tendsto_toWeakSpace_iff.mp h g)

/-- A weakly sequentially compact set is bounded. -/
theorem IsSeqCompact.isBounded_preimage_toWeakSpace {S : Set (WeakSpace 𝕜 E)}
    (hS : IsSeqCompact S) : IsBounded (toWeakSpace 𝕜 E ⁻¹' S) := by
  rw [isBounded_iff_forall_norm_le]
  by_contra! hne
  choose x hxS hx using fun n : ℕ ↦ hne n
  obtain ⟨b, -, φ, hφ, hlim⟩ := hS (x := fun n ↦ toWeakSpace 𝕜 E (x n)) hxS
  obtain ⟨C, hC⟩ := (isBounded_range_of_tendsto_toWeakSpace (x := x ∘ φ)
    (a := (toWeakSpace 𝕜 E).symm b) (by rwa [LinearEquiv.apply_symm_apply])).exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have h1 := hC _ (mem_range_self n)
  have h2 := hx (φ n)
  have h3 : (n : ℝ) ≤ φ n := by exact_mod_cast hφ.id_le n
  simp only [comp_apply] at h1
  linarith

/-- A weakly compact set is bounded. -/
theorem IsCompact.isBounded_preimage_toWeakSpace {S : Set (WeakSpace 𝕜 E)} (hS : IsCompact S) :
    IsBounded (toWeakSpace 𝕜 E ⁻¹' S) := by
  refine (isBounded_iff_forall_isBounded_image_strongDual (𝕜 := 𝕜)).mpr fun g ↦ ?_
  have hcont : Continuous fun y : WeakSpace 𝕜 E ↦ g ((toWeakSpace 𝕜 E).symm y) :=
    WeakBilin.eval_continuous (topDualPairing 𝕜 E).flip g
  refine ((hS.image hcont).isBounded).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨toWeakSpace 𝕜 E y, hy, rfl⟩

end Seminormed

end RCLike

/-! ### Reflexive spaces -/

namespace NormedSpace

/-- A normed space is *reflexive* if the canonical map `E → E''` into its bidual is surjective.

For `RCLike` scalars and normed spaces this is the standard notion (the canonical map is then an
isometric embedding, by Hahn–Banach). The class is stated for any nontrivially normed field and
seminormed space, where it is merely the surjectivity of `inclusionInDoubleDual` and need not have
its usual meaning; the results of this file use it over `RCLike` scalars. -/
class IsReflexive (𝕜 E : Type*) [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] : Prop where
  /-- Every element of the bidual is the evaluation at a point of `E`. -/
  surjective_inclusionInDoubleDual : Surjective (inclusionInDoubleDual 𝕜 E)

namespace IsReflexive

section Basic

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- In a reflexive space, the embedding of the weak space into the weak-star bidual is
surjective. -/
theorem surjective_inclusionInDoubleDualWeak [IsReflexive 𝕜 E] :
    Surjective (inclusionInDoubleDualWeak 𝕜 E) := by
  intro y
  obtain ⟨x, hx⟩ := surjective_inclusionInDoubleDual (𝕜 := 𝕜) (E := E) (WeakDual.toStrongDual y)
  refine ⟨toWeakSpace 𝕜 E x, WeakDual.toStrongDual.injective ?_⟩
  ext g
  exact congr($hx g)

end Basic

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A reflexive normed space is complete: the canonical embedding is an isometric isomorphism onto
the bidual, which is complete. -/
theorem completeSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [IsReflexive 𝕜 E] :
    CompleteSpace E :=
  (LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi 𝕜 (E := E))
    surjective_inclusionInDoubleDual).toIsometryEquiv.completeSpace

/-- A complete inner product space (a Hilbert space) is reflexive. -/
instance of_innerProductSpace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] : IsReflexive 𝕜 H where
  surjective_inclusionInDoubleDual φ := by
    let T := InnerProductSpace.toDual 𝕜 H
    let ψ : StrongDual 𝕜 H := LinearMap.mkContinuous
      { toFun := fun z ↦ starRingEnd 𝕜 (φ (T z))
        map_add' := fun z w ↦ by simp
        map_smul' := fun c z ↦ by simp [T, map_smulₛₗ] } ‖φ‖ fun z ↦ by
          simpa [T] using φ.le_opNorm (T z)
    refine ⟨T.symm ψ, ?_⟩
    ext g
    obtain ⟨z, rfl⟩ := T.surjective g
    rw [dual_def, InnerProductSpace.toDual_apply_apply, ← inner_conj_symm,
      InnerProductSpace.toDual_symm_apply]
    simp [ψ]

/-- A finite-dimensional normed space is reflexive. -/
instance of_finiteDimensional {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] : IsReflexive 𝕜 E where
  surjective_inclusionInDoubleDual := by
    have h₁ : Module.finrank 𝕜 (StrongDual 𝕜 E) = Module.finrank 𝕜 E := by
      rw [← (LinearMap.toContinuousLinearMap (𝕜 := 𝕜) (E := E) (F' := 𝕜)).finrank_eq,
        Subspace.dual_finrank_eq]
    have h₂ : Module.finrank 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) =
        Module.finrank 𝕜 (StrongDual 𝕜 E) := by
      rw [← (LinearMap.toContinuousLinearMap (𝕜 := 𝕜) (E := StrongDual 𝕜 E) (F' := 𝕜)).finrank_eq,
        Subspace.dual_finrank_eq]
    have hinj : Injective (inclusionInDoubleDual 𝕜 E).toLinearMap :=
      (inclusionInDoubleDualLi 𝕜 (E := E)).injective
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := 𝕜) (V := E)
      (V₂ := StrongDual 𝕜 (StrongDual 𝕜 E)) (h₁.symm.trans h₂.symm)).mp hinj

end RCLike

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsReflexive ℝ E] {s : Set E}

/-- In a reflexive space, bounded closed convex sets are weakly compact. -/
theorem isCompact_toWeakSpace_image (hb : IsBounded s) (hc : IsClosed s) (hs : Convex ℝ s) :
    IsCompact (toWeakSpace ℝ E '' s) := by
  have hpre : toWeakSpace ℝ E ⁻¹' (toWeakSpace ℝ E '' s) = s :=
    (toWeakSpace ℝ E).injective.preimage_image s
  have h := isCompact_closure_of_isBounded ℝ E (toWeakSpace ℝ E '' s) (by rwa [hpre])
    fun y _ ↦ surjective_inclusionInDoubleDualWeak y
  rwa [(hs.isClosed_toWeakSpace_image hc).closure_eq] at h

/-- In a reflexive space, closed balls are weakly compact. -/
theorem isCompact_toWeakSpace_closedBall (a : E) (r : ℝ) :
    IsCompact (toWeakSpace ℝ E '' Metric.closedBall a r) :=
  isCompact_toWeakSpace_image Metric.isBounded_closedBall Metric.isClosed_closedBall
    (convex_closedBall a r)

end Real

end IsReflexive

end NormedSpace

section FiniteDimensionalCompact

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
  [NormedSpace ℝ H]

/-- In a finite-dimensional real normed space, weak convergence is norm convergence. -/
theorem tendsto_toWeakSpace_iff_of_finiteDimensional [FiniteDimensional ℝ E] {ι : Type*}
    {l : Filter ι} {x : ι → E} {a : E} :
    Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) l (𝓝 (toWeakSpace ℝ E a)) ↔ Tendsto x l (𝓝 a) := by
  refine ⟨fun h ↦ ?_, Filter.Tendsto.toWeakSpace⟩
  have : FiniteDimensional ℝ (WeakSpace ℝ E) :=
    FiniteDimensional.of_injective (toWeakSpace ℝ E).symm.toLinearMap
      (toWeakSpace ℝ E).symm.injective
  have hcont : Continuous (toWeakSpace ℝ E).symm :=
    (toWeakSpace ℝ E).symm.toLinearMap.continuous_of_finiteDimensional
  have := (hcont.tendsto _).comp h
  simpa [Function.comp_def] using this

/-- **Compact operators map weakly convergent sequences to norm convergent ones.** -/
theorem IsCompactOperator.tendsto_of_tendsto_toWeakSpace {K : E →L[ℝ] H}
    (hK : IsCompactOperator K) {x : ℕ → E} {a : E}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E a))) :
    Tendsto (fun n ↦ K (x n)) atTop (𝓝 (K a)) := by
  have hbdd : IsBounded (range x) := isBounded_range_of_tendsto_toWeakSpace hx
  obtain ⟨C, hC, hKC⟩ := hK.image_subset_compact_of_bounded (f := (K : E →ₗ[ℝ] H)) hbdd
  refine tendsto_nhds_of_subseq_of_unique (fun φ _ ↦ ?_) fun φ hφ b hb ↦ ?_
  · obtain ⟨b, -, ψ, hψ, hb⟩ := hC.isSeqCompact
      (x := fun n ↦ K (x (φ n))) fun n ↦ hKC ⟨x (φ n), mem_range_self _, rfl⟩
    exact ⟨ψ, hψ, b, hb⟩
  · refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun g ↦ ?_
    have hw := (tendsto_toWeakSpace_iff.mp hx (g.comp K)).comp hφ.tendsto_atTop
    exact tendsto_nhds_unique ((g.continuous.tendsto b).comp hb) hw

end FiniteDimensionalCompact
