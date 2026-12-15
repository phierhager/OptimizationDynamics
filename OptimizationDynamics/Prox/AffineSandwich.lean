/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Portions copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5

Adapted from ConvexAnalysis/{Basic,SubgradientExistence,SumRule}.lean in
math-convex-analysis, commit 2b5509fe205cf49a95efe7923a92336dd9cae091
(see [schilly2026c]). Changes: real-valued effective-domain functions, continuous duals
instead of Riesz vectors, no completeness assumptions, imports, namespaces,
Lean/mathlib v4.34.1, and provenance annotations.
-/

module

public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.LocallyConvex.Separation
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Continuous affine sandwich separation

A local finite upper bound on one convex objective gives a continuous affine sandwich for
a lower bound on a sum with a continuous linear map. The objectives use real values on their
effective domains. Neither completeness nor lower semicontinuity is assumed. The geometric
separation argument is adapted from [schilly2026c].
-/

@[expose] public section

open Set Filter Topology

namespace OptimizationDynamics.ConvexDuality

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- A continuous linear functional on a product splits into horizontal and vertical parts. -/
theorem strongDual_prod_apply (φ : StrongDual ℝ (K × ℝ)) (y : K) (r : ℝ) :
    φ (y, r) = φ.comp (ContinuousLinearMap.inl ℝ K ℝ) y + r * φ (0, 1) := by
  have he : (y, r) = (y, 0) + r • ((0 : K), (1 : ℝ)) := by ext <;> simp
  rw [he, map_add, map_smul, smul_eq_mul]
  simp

omit [NormedSpace ℝ K] in
/-- A local domain neighborhood and finite upper bound give interior epigraph points. -/
theorem mem_interior_epigraph_of_eventually_mem_le {g : K → ℝ} {t : Set K} {z : K}
    {M r : ℝ} (hM : ∀ᶠ y in 𝓝 z, y ∈ t ∧ g y ≤ M) (hr : M < r) :
    (z, r) ∈ interior {p : K × ℝ | p.1 ∈ t ∧ g p.1 ≤ p.2} := by
  rw [mem_interior_iff_mem_nhds]
  have hfst : ∀ᶠ p : K × ℝ in 𝓝 (z, r), p.1 ∈ t ∧ g p.1 ≤ M :=
    (continuous_fst.tendsto (z, r)).eventually hM
  have hsnd : ∀ᶠ p : K × ℝ in 𝓝 (z, r), M < p.2 :=
    continuous_snd.continuousAt.tendsto.eventually (lt_mem_nhds hr)
  filter_upwards [hfst, hsnd] with p hp hpr
  exact ⟨hp.1, hp.2.trans hpr.le⟩

omit [NormedSpace ℝ K] in
/-- Interior epigraph points lie strictly above the objective. -/
theorem lt_of_mem_interior_epigraph {g : K → ℝ} {t : Set K} {p : K × ℝ}
    (hp : p ∈ interior {q : K × ℝ | q.1 ∈ t ∧ g q.1 ≤ q.2}) : g p.1 < p.2 := by
  rw [mem_interior_iff_mem_nhds] at hp
  have h : ∀ᶠ r in 𝓝 p.2, (p.1, r) ∈ {q : K × ℝ | q.1 ∈ t ∧ g q.1 ≤ q.2} :=
    (Continuous.continuousAt (by fun_prop)).preimage_mem_nhds (by simpa using hp)
  obtain ⟨r, hr, hmem⟩ := h.exists_lt
  exact hmem.2.trans_lt hr

/-- Separate a convex set from an epigraph with a strictly negative vertical coefficient.
The local bound and the shared vertical line exclude a vertical separating hyperplane. -/
theorem exists_nonvertical_separation {g : K → ℝ} {t : Set K} (hg : ConvexOn ℝ t g)
    {z : K} {M r : ℝ} (hM : ∀ᶠ y in 𝓝 z, y ∈ t ∧ g y ≤ M)
    {B : Set (K × ℝ)} (hB : Convex ℝ B)
    (hdisj : Disjoint (interior {p : K × ℝ | p.1 ∈ t ∧ g p.1 ≤ p.2}) B)
    (hr : (z, r) ∈ B) :
    ∃ (φ : StrongDual ℝ (K × ℝ)) (d : ℝ), φ (0, 1) < 0 ∧
      (∀ p : K × ℝ, p.1 ∈ t ∧ g p.1 ≤ p.2 → φ p ≤ d) ∧ ∀ p ∈ B, d ≤ φ p := by
  have hint := mem_interior_epigraph_of_eventually_mem_le hM (lt_add_one M)
  obtain ⟨φ, d, h1, h2⟩ := geometric_hahn_banach_open hg.convex_epigraph.interior
    isOpen_interior hB hdisj
  have hrM : r ≤ M := not_lt.mp fun h ↦
    Set.disjoint_left.mp hdisj (mem_interior_epigraph_of_eventually_mem_le hM h) hr
  refine ⟨φ, d, ?_, fun p hp ↦ ?_, h2⟩
  · have h := (h1 _ hint).trans_le (h2 _ hr)
    rw [strongDual_prod_apply φ z, strongDual_prod_apply φ z] at h
    nlinarith
  · have hcl : p ∈ closure (interior {q : K × ℝ | q.1 ∈ t ∧ g q.1 ≤ q.2}) := by
      rw [Convex.closure_interior_eq_closure_of_nonempty_interior hg.convex_epigraph ⟨_, hint⟩]
      exact subset_closure hp
    exact closure_minimal (fun q hq ↦ (h1 q hq).le)
      (isClosed_le φ.continuous continuous_const) hcl

/-- **Continuous affine sandwich theorem.** A real lower bound on a convex composite sum
constructs continuous affine minorants of its two terms. This differs from [schilly2026c]
by using continuous dual functionals on arbitrary real normed spaces, without completeness,
and the existing real-valued effective-domain representation. -/
@[main_result, cite schilly2026c (relation := adapted)]
theorem exists_affine_sandwich {f : E → ℝ} {g : K → ℝ} {s : Set E} {t : Set K}
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g) (A : E →L[ℝ] K) {x₀ : E}
    (hx₀ : x₀ ∈ s) {M c : ℝ}
    (hM : ∀ᶠ z in 𝓝 (A x₀), z ∈ t ∧ g z ≤ M)
    (hc : ∀ y ∈ s, A y ∈ t → c ≤ f y + g (A y)) :
    ∃ (ℓ : StrongDual ℝ K) (β : ℝ), (∀ z ∈ t, β + ℓ z ≤ g z) ∧
      ∀ y ∈ s, c - β - ℓ (A y) ≤ f y := by
  let B₀ : Set (E × ℝ) := {p | p.1 ∈ s ∧ f p.1 ≤ c - p.2}
  have hB₀ : Convex ℝ B₀ := by
    intro p hp q hq a b ha hb hab
    refine ⟨hf.1 hp.1 hq.1 ha hb hab, ?_⟩
    change f (a • p.1 + b • q.1) ≤ c - (a * p.2 + b * q.2)
    calc
      f (a • p.1 + b • q.1) ≤ a * f p.1 + b * f q.1 := hf.2 hp.1 hq.1 ha hb hab
      _ ≤ a * (c - p.2) + b * (c - q.2) :=
        add_le_add (mul_le_mul_of_nonneg_left hp.2 ha) (mul_le_mul_of_nonneg_left hq.2 hb)
      _ = c - (a * p.2 + b * q.2) := by linear_combination c * hab
  let L : E × ℝ →ₗ[ℝ] K × ℝ := A.toLinearMap.prodMap LinearMap.id
  let B := L '' B₀
  have hB : Convex ℝ B := hB₀.linear_image L
  have hdisj : Disjoint (interior {p : K × ℝ | p.1 ∈ t ∧ g p.1 ≤ p.2}) B := by
    rw [Set.disjoint_left]
    rintro _ hmem ⟨⟨y, r⟩, hy, rfl⟩
    have hlt : g (A y) < r := lt_of_mem_interior_epigraph hmem
    have hdom : A y ∈ t := (interior_subset hmem).1
    have hbound := hc y hy.1 hdom
    have hybound : f y ≤ c - r := hy.2
    linarith
  have hbase : (A x₀, c - f x₀) ∈ B :=
    ⟨(x₀, c - f x₀), ⟨hx₀, by dsimp; linarith⟩, rfl⟩
  obtain ⟨φ, d, hφ0, hepi, hsep⟩ := exists_nonvertical_separation hg hM hB hdisj hbase
  let α := φ ((0 : K), (1 : ℝ))
  let v := φ.comp (ContinuousLinearMap.inl ℝ K ℝ)
  let ℓ : StrongDual ℝ K := (-α)⁻¹ • v
  let β := (-α)⁻¹ * (-d)
  have hpos : 0 < -α := neg_pos.mpr hφ0
  refine ⟨ℓ, β, fun z hz ↦ ?_, fun y hy ↦ ?_⟩
  · have h := hepi (z, g z) ⟨hz, le_rfl⟩
    rw [strongDual_prod_apply] at h
    have he : β + ℓ z = (-α)⁻¹ * (v z - d) := by
      simp only [β, ℓ, smul_apply, smul_eq_mul]
      ring
    rw [he, inv_mul_le_iff₀ hpos]
    change v z + g z * α ≤ d at h
    nlinarith
  · have hmem : (A y, c - f y) ∈ B :=
      ⟨(y, c - f y), ⟨hy, by dsimp; linarith⟩, rfl⟩
    have h := hsep _ hmem
    rw [strongDual_prod_apply] at h
    change d ≤ v (A y) + (c - f y) * α at h
    have hbound : c - f y ≤ (-α)⁻¹ * (v (A y) - d) := by
      rw [le_inv_mul_iff₀ hpos]
      nlinarith
    dsimp [β, ℓ]
    simp only [smul_apply, smul_eq_mul]
    nlinarith

end OptimizationDynamics.ConvexDuality
