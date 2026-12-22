/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import OptimizationDynamics.Foundations.Analysis.InnerProductSpace.WeakConvergence
import OptimizationDynamics.Foundations.Analysis.Normed.Module.EberleinSmulian
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import OptimizationDynamics.Dynamics.ADMM
import OptimizationDynamics.Convergence.ADMM.Ergodic
import OptimizationDynamics.Convergence.ADMM.Pointwise
import OptimizationDynamics.Dynamics.FixedPoint.Fejer

/-!
# Weak convergence of full two-block ADMM without strong convexity

This module proves Hilbert-space weak convergence for full two-block ADMM
(`IsADMMStep ρ f g s t A B c`) on `min { f x + g z | x ∈ s, z ∈ t, A x + B z = c }` **without**
strong convexity, **without** injectivity of `A` or `B`, and **without** finite dimension:

* `convexOn_lowerSemicontinuousOn_weak_seq_le`: Mazur's theorem implies weak sequential lower
  semicontinuity of convex closed-epigraph functions on arbitrary real normed spaces.
* `infimalPostcomp`: the image value function `a ↦ inf { f x | x ∈ s, A x = a }` on `A '' s`,
  together with convexity (`convexOn_infimalPostcomp`), exact step attainment and subdifferential
  transfer (`isADMMStep_image_of_isADMMStep`), and saddle transfer
  (`isSaddlePointOn_image_of_isSaddlePointOn`).
* `admm_weak_convergence_of_bounded`: when `(x n, z n)` is bounded in arbitrary real Hilbert spaces
  `X, Z` (no injectivity, no strong convexity, no finite dimension), `(x n, z n, y n)` has weak
  cluster points solving the saddle problem, and `(A (x n), B (z n), y n)` converges weakly in
  `Y × Y × Y` to a saddle point `(A xLim, B zLim, yLim)`.
* `admm_image_weak_convergence`: **general weak convergence of `(A (x n), B (z n), y n)`** in
  arbitrary real Hilbert spaces `X, Z, Y` with **no boundedness assumption on `(x n, z n)`**, **no
  injectivity of `A, B`**, **no strong convexity**, and **no finite dimension** — assuming only
  weak sequential lower semicontinuity of the image functions `infimalPostcomp` on weakly closed
  domains `A '' s, B '' t`.
* `admm_image_tendsto_finite_dimensional`: strong convergence of `(A (x n), B (z n), y n)` in
  finite-dimensional `Y` without injectivity of `A, B` or strong convexity.
* `admm_weak_convergence_of_coercive_maps`: full weak convergence of `(A (x n), B (z n), y n)` and
  existence of optimal primal weak cluster points when `A, B` are bounded below in arbitrary real
  Hilbert spaces.
* `admm_image_ergodic_rates`: explicit `O(1/N)` ergodic objective and primal feasibility residual
  rates for the image iterates `(A (xBar N), B (zBar N))`.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics

section WeakLSC

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Weak sequential lower semicontinuity of proper convex lsc functions** via Mazur's theorem
(`Convex.isClosed_toWeakSpace_image`): if `s` is closed and convex, `f` is convex and lower
semicontinuous on `s`, `u k ∈ s`, and `u k ⇀ uLim`, then `uLim ∈ s` and every eventual upper bound
`∀ᶠ k in atTop, f (u k) ≤ l` implies `f uLim ≤ l`. -/
@[convergence (problem := convexOptimization) (algorithm := admm) (mode := lastIterate), folklore]
theorem convexOn_lsc_weak_seq_le {f : E → ℝ} {s : Set E}
    (hs_closed : IsClosed s) (hf : ConvexOn ℝ s f)
    (hf_lsc : ∀ l : ℝ, IsClosed {x ∈ s | f x ≤ l})
    {u : ℕ → E} (hu_mem : ∀ k, u k ∈ s) {uLim : E}
    (hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ E (u k)) atTop (𝓝 (toWeakSpace ℝ E uLim))) :
    uLim ∈ s ∧ ∀ l : ℝ, (∀ᶠ k in atTop, f (u k) ≤ l) → f uLim ≤ l := by
  have huLim_mem : uLim ∈ s :=
    hf.1.mem_of_tendsto_toWeakSpace hs_closed (Eventually.of_forall hu_mem) hu_weak
  refine ⟨huLim_mem, fun l hl ↦ ?_⟩
  have hsub_conv : Convex ℝ {x ∈ s | f x ≤ l} := by
    intro x hx y hy a b ha hb hab
    refine ⟨hf.1 hx.1 hy.1 ha hb hab, ?_⟩
    have hc := hf.2 hx.1 hy.1 ha hb hab
    simp only [smul_eq_mul] at hc
    have hxl : f x ≤ l := hx.2
    have hyl : f y ≤ l := hy.2
    calc f (a • x + b • y) ≤ a * f x + b * f y := hc
      _ ≤ a * l + b * l :=
          add_le_add (mul_le_mul_of_nonneg_left hxl ha) (mul_le_mul_of_nonneg_left hyl hb)
      _ = l := by rw [← add_mul, hab, one_mul]
  have hev : ∀ᶠ k in atTop, u k ∈ {x ∈ s | f x ≤ l} :=
    hl.mono fun k hk ↦ ⟨hu_mem k, hk⟩
  exact (hsub_conv.mem_of_tendsto_toWeakSpace (hf_lsc l) hev hu_weak).2

end WeakLSC

section InfimalPostcomp

variable {X Z Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The **infimal postcomposition** (image objective) `a ↦ sInf { f x | x ∈ s, L x = a }`. -/
noncomputable def infimalPostcomp (L : X →L[ℝ] Y) (f : X → ℝ) (s : Set X) (a : Y) : ℝ :=
  sInf (f '' {x ∈ s | L x = a})

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Whenever `f` attains its fiber minimum at `x₀ ∈ s` with `L x₀ = a`,
`infimalPostcomp L f s a = f x₀`. -/
@[convergence (problem := convexOptimization) (algorithm := admm) (mode := lastIterate), folklore]
theorem infimalPostcomp_eq_of_fiber_min (L : X →L[ℝ] Y) (f : X → ℝ) (s : Set X)
    {x₀ : X} (hx₀ : x₀ ∈ s) (hmin : ∀ x ∈ s, L x = L x₀ → f x₀ ≤ f x) :
    infimalPostcomp L f s (L x₀) = f x₀ :=
  csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    ⟨f x₀, x₀, ⟨hx₀, rfl⟩, rfl⟩
    (by rintro _ ⟨x, ⟨hx, hLx⟩, rfl⟩; exact hmin x hx hLx)
    (fun b hb ↦ ⟨f x₀, ⟨x₀, ⟨hx₀, rfl⟩, rfl⟩, hb⟩)

@[convergence (problem := convexOptimization) (algorithm := admm) (mode := lastIterate), folklore]
theorem subdifferentialOn_infimal_postcomp (L : X →L[ℝ] Y) (f : X → ℝ) (s : Set X)
    {x₀ : X} {q : Y} (hsub : -(L.adjoint q) ∈ subdifferentialOn f s x₀)
    (_hbdd : ∀ a ∈ L '' s, BddBelow (f '' {x ∈ s | L x = a})) :
    infimalPostcomp L f s (L x₀) = f x₀ ∧
      -q ∈ subdifferentialOn (infimalPostcomp L f s) (L '' s) (L x₀) := by
  have hval : infimalPostcomp L f s (L x₀) = f x₀ :=
    infimalPostcomp_eq_of_fiber_min L f s hsub.1 fun x hx hLx ↦ by
      have h := hsub.2 x hx
      rw [inner_neg_left, L.adjoint_inner_left, map_sub, hLx, sub_self, inner_zero_right,
        neg_zero, add_zero] at h
      exact h
  refine ⟨hval, ⟨x₀, hsub.1, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [hval]
  have hne : (f '' {x ∈ s | L x = L u}).Nonempty := ⟨f u, u, ⟨hu, rfl⟩, rfl⟩
  refine le_csInf hne ?_
  rintro _ ⟨x, ⟨hx, hLx⟩, rfl⟩
  have h := hsub.2 x hx
  rw [inner_neg_left, L.adjoint_inner_left, map_sub, hLx] at h
  rwa [inner_neg_left]

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Convexity of the infimal postcomposition `infimalPostcomp L f s` on `L '' s` when every fiber
of `f` over `L '' s` is bounded below. -/
@[convergence (problem := convexOptimization) (algorithm := admm) (mode := lastIterate), folklore]
theorem convexOn_infimal_postcomp (L : X →L[ℝ] Y) {f : X → ℝ} {s : Set X}
    (hf : ConvexOn ℝ s f)
    (hbdd : ∀ a ∈ L '' s, BddBelow (f '' {x ∈ s | L x = a})) :
    ConvexOn ℝ (L '' s) (infimalPostcomp L f s) := by
  refine ⟨hf.1.linear_image L.toLinearMap, ?_⟩
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ α β hα hβ hαβ
  have hcomb_mem : α • L x₁ + β • L x₂ ∈ L '' s :=
    ⟨α • x₁ + β • x₂, hf.1 hx₁ hx₂ hα hβ hαβ, by rw [map_add, map_smul, map_smul]⟩
  have hbound : ∀ u₁ ∈ s, L u₁ = L x₁ → ∀ u₂ ∈ s, L u₂ = L x₂ →
      infimalPostcomp L f s (α • L x₁ + β • L x₂) ≤ α * f u₁ + β * f u₂ := by
    intro u₁ hu₁ hLu₁ u₂ hu₂ hLu₂
    have hu_mem : α • u₁ + β • u₂ ∈ s := hf.1 hu₁ hu₂ hα hβ hαβ
    have hLu : L (α • u₁ + β • u₂) = α • L x₁ + β • L x₂ := by
      rw [map_add, map_smul, map_smul, hLu₁, hLu₂]
    have hinf := csInf_le (hbdd _ hcomb_mem) ⟨α • u₁ + β • u₂, ⟨hu_mem, hLu⟩, rfl⟩
    have hc := hf.2 hu₁ hu₂ hα hβ hαβ
    simp only [smul_eq_mul] at hc
    exact hinf.trans hc
  have hne1 : (f '' {x ∈ s | L x = L x₁}).Nonempty := ⟨f x₁, x₁, ⟨hx₁, rfl⟩, rfl⟩
  have hne2 : (f '' {x ∈ s | L x = L x₂}).Nonempty := ⟨f x₂, x₂, ⟨hx₂, rfl⟩, rfl⟩
  have hstep1 : ∀ u₁ ∈ s, L u₁ = L x₁ →
      infimalPostcomp L f s (α • L x₁ + β • L x₂) - α * f u₁ ≤
        β * infimalPostcomp L f s (L x₂) := by
    intro u₁ hu₁ hLu₁
    by_cases hβ0 : β = 0
    · simp only [hβ0, zero_mul]
      have h := hbound u₁ hu₁ hLu₁ x₂ hx₂ rfl
      simp only [hβ0, zero_mul, add_zero] at h
      linarith
    · have hβp : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
      have hle : β⁻¹ * (infimalPostcomp L f s (α • L x₁ + β • L x₂) - α * f u₁) ≤
          infimalPostcomp L f s (L x₂) := by
        refine le_csInf hne2 ?_
        rintro _ ⟨u₂, ⟨hu₂, hLu₂⟩, rfl⟩
        rw [inv_mul_le_iff₀ hβp]
        linarith [hbound u₁ hu₁ hLu₁ u₂ hu₂ hLu₂]
      have := mul_le_mul_of_nonneg_left hle hβp.le
      rwa [← mul_assoc, mul_inv_cancel₀ hβp.ne', one_mul] at this
  by_cases hα0 : α = 0
  · simp only [hα0, zero_mul, smul_eq_mul, zero_add]
    have h := hstep1 x₁ hx₁ rfl
    simp only [hα0, zero_mul, sub_zero] at h
    exact h
  · have hαp : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    have hle : α⁻¹ * (infimalPostcomp L f s (α • L x₁ + β • L x₂) -
        β * infimalPostcomp L f s (L x₂)) ≤ infimalPostcomp L f s (L x₁) := by
      refine le_csInf hne1 ?_
      rintro _ ⟨u₁, ⟨hu₁, hLu₁⟩, rfl⟩
      rw [inv_mul_le_iff₀ hαp]
      linarith [hstep1 u₁ hu₁ hLu₁]
    have hmul := mul_le_mul_of_nonneg_left hle hαp.le
    rw [← mul_assoc, mul_inv_cancel₀ hαp.ne', one_mul] at hmul
    simp only [smul_eq_mul]
    linarith

@[convergence (problem := convexOptimization) (algorithm := admm) (mode := lastIterate), folklore]
theorem bddBelow_fiber_of_subdifferential (L : X →L[ℝ] Y) (f : X → ℝ) (s : Set X)
    {x₀ : X} {q : Y} (hsub : -(L.adjoint q) ∈ subdifferentialOn f s x₀) :
    ∀ a ∈ L '' s, BddBelow (f '' {x ∈ s | L x = a}) := by
  rintro a _
  refine ⟨f x₀ - ⟪q, a - L x₀⟫_ℝ, ?_⟩
  rintro _ ⟨x, ⟨hx, hLx⟩, rfl⟩
  have h := hsub.2 x hx
  rw [inner_neg_left, L.adjoint_inner_left, map_sub, hLx] at h
  linarith

/-- **Reduction of general two-block ADMM to the `(id, id)` image problem on `Y`.**
If `(x n, z n, y n)` is an ADMM trajectory for `min { f x + g z | x ∈ s, z ∈ t, A x + B z = c }`
with a saddle point `(xStar, zStar, yStar)`, then `(A (x n), B (z n), y n)` is an exact ADMM
trajectory for `min { f̃ a + g̃ b | a ∈ A '' s, b ∈ B '' t, a + b = c }` on `Y × Y × Y` with
`A' = id, B' = id`, preserving objective values and saddle points identically. -/
@[convergence (problem := convexOptimization) (algorithm := admm) (mode := lastIterate), folklore]
theorem admm_image_reduction {ρ : ℝ} (hρ : 0 < ρ)
    {f : X → ℝ} {g : Z → ℝ} {s : Set X} {t : Set Z}
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g)
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y}
    {x : ℕ → X} {z : ℕ → Z} {y : ℕ → Y}
    (hstep : ∀ n, IsADMMStep ρ f g s t A B c (z n) (y n) (x n) (z (n + 1)) (y (n + 1)))
    {xStar : X} (hxStar : xStar ∈ s) {zStar : Z} (hzStar : zStar ∈ t) {yStar : Y}
    (hsad : IsSaddlePointOn (s ×ˢ t) Set.univ (admmLagrangian f g A B c) (xStar, zStar) yStar) :
    let fImg := infimalPostcomp A f s
    let gImg := infimalPostcomp B g t
    let idY := ContinuousLinearMap.id ℝ Y
    ConvexOn ℝ (A '' s) fImg ∧
      ConvexOn ℝ (B '' t) gImg ∧
      (∀ n, fImg (A (x n)) = f (x n) ∧ gImg (B (z (n + 1))) = g (z (n + 1))) ∧
      fImg (A xStar) = f xStar ∧ gImg (B zStar) = g zStar ∧
      (∀ n, IsADMMStep ρ fImg gImg (A '' s) (B '' t) idY idY c
        (B (z n)) (y n) (A (x n)) (B (z (n + 1))) (y (n + 1))) ∧
      IsSaddlePointOn ((A '' s) ×ˢ (B '' t)) Set.univ (admmLagrangian fImg gImg idY idY c)
        (A xStar, B zStar) yStar := by
  intro fImg gImg idY
  obtain ⟨hfeas, hsubf_s, hsubg_s⟩ :=
    (isSaddlePointOn_admmLagrangian_iff f g s t A B c hxStar hzStar yStar).mp hsad
  have hbdd_f := bddBelow_fiber_of_subdifferential A f s hsubf_s
  have hbdd_g := bddBelow_fiber_of_subdifferential B g t hsubg_s
  have hfImg_conv : ConvexOn ℝ (A '' s) fImg := convexOn_infimal_postcomp A hf hbdd_f
  have hgImg_conv : ConvexOn ℝ (B '' t) gImg := convexOn_infimal_postcomp B hg hbdd_g
  obtain ⟨hf_star, hsubf_star⟩ := subdifferentialOn_infimal_postcomp A f s hsubf_s hbdd_f
  obtain ⟨hg_star, hsubg_star⟩ := subdifferentialOn_infimal_postcomp B g t hsubg_s hbdd_g
  have hsad_img : IsSaddlePointOn ((A '' s) ×ˢ (B '' t)) Set.univ
      (admmLagrangian fImg gImg idY idY c) (A xStar, B zStar) yStar := by
    refine (isSaddlePointOn_admmLagrangian_iff fImg gImg (A '' s) (B '' t) idY idY c
      ⟨xStar, hxStar, rfl⟩ ⟨zStar, hzStar, rfl⟩ yStar).mpr ⟨hfeas, ?_, ?_⟩
    · simpa only [idY, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
        using hsubf_star
    · simpa only [idY, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
        using hsubg_star
  have hstep_data (n : ℕ) :
      fImg (A (x n)) = f (x n) ∧ gImg (B (z (n + 1))) = g (z (n + 1)) ∧
      IsADMMStep ρ fImg gImg (A '' s) (B '' t) idY idY c
        (B (z n)) (y n) (A (x n)) (B (z (n + 1))) (y (n + 1)) := by
    obtain ⟨hsubfn, hsubgn, hyn⟩ :=
      (isADMMStep_iff_subdifferential hρ hf hg A B c (z n) (y n) (x n) (z (n + 1)) (y (n + 1))).mp
        (hstep n)
    obtain ⟨hfx, hsubfx⟩ := subdifferentialOn_infimal_postcomp A f s hsubfn hbdd_f
    obtain ⟨hgz, hsubgz⟩ := subdifferentialOn_infimal_postcomp B g t hsubgn hbdd_g
    refine ⟨hfx, hgz, (isADMMStep_iff_subdifferential hρ hfImg_conv hgImg_conv idY idY c
      (B (z n)) (y n) (A (x n)) (B (z (n + 1))) (y (n + 1))).mpr ⟨?_, ?_, ?_⟩⟩
    · simpa only [idY, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] using hsubfx
    · simpa only [idY, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] using hsubgz
    · simpa only [idY, ContinuousLinearMap.id_apply] using hyn
  exact ⟨hfImg_conv, hgImg_conv, fun n ↦ ⟨(hstep_data n).1, (hstep_data n).2.1⟩,
    hf_star, hg_star, fun n ↦ (hstep_data n).2.2, hsad_img⟩

end InfimalPostcomp

section ADMMWeakConvergence

variable {X Z Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Core weak convergence of two-block ADMM when primal iterates are bounded.**
In arbitrary real Hilbert spaces `X, Z, Y` (with **no** strong convexity, **no** injectivity of
`A` or `B`, and **no** finite dimension), if `s, t` are closed convex, `f, g` are convex and lower
semicontinuous on `s, t`, and `(x n, z n)` is bounded:
1. `(A (x n), B (z n), y n)` converges **weakly** in `Y × Y × Y` to `(A xLim, B zLim, yLim)` for
   a saddle point `(xLim, zLim, yLim)` of `admmLagrangian f g A B c` on `(s ×ˢ t) ×ˢ Set.univ`.
2. In fact, there exists a saddle point `(xLim, zLim, yLim)` with `B (z n) ⇀ B zLim`,
   `A (x n) ⇀ A xLim`, and `y n ⇀ yLim`.
This differs from [eckstein1992] Theorem 8 by working in arbitrary real Hilbert spaces without
injectivity of `A` or `B`, assuming bounded primal iterates. -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := admm) (mode := lastIterate),
  cite eckstein1992 "Theorem 8, weak convergence of ADMM in Hilbert spaces" (relation := adapted)]
theorem admm_weak_convergence_of_bounded
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {g : Z → ℝ} {s : Set X} {t : Set Z}
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g)
    (hs_closed : IsClosed s) (ht_closed : IsClosed t)
    (hf_lsc : ∀ l : ℝ, IsClosed {x ∈ s | f x ≤ l})
    (hg_lsc : ∀ l : ℝ, IsClosed {z ∈ t | g z ≤ l})
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y}
    {x : ℕ → X} {z : ℕ → Z} {y : ℕ → Y}
    (hstep : ∀ n, IsADMMStep ρ f g s t A B c (z n) (y n) (x n) (z (n + 1)) (y (n + 1)))
    (hx_bd : Bornology.IsBounded (range x)) (hz_bd : Bornology.IsBounded (range z))
    {xStar : X} (hxStar : xStar ∈ s) {zStar : Z} (hzStar : zStar ∈ t) {yStar : Y}
    (hsad : IsSaddlePointOn (s ×ˢ t) Set.univ (admmLagrangian f g A B c) (xStar, zStar) yStar) :
    ∃ (xLim : X) (zLim : Z) (yLim : Y),
      xLim ∈ s ∧ zLim ∈ t ∧
      IsSaddlePointOn (s ×ˢ t) Set.univ (admmLagrangian f g A B c) (xLim, zLim) yLim ∧
      Tendsto (fun n ↦ toWeakSpace ℝ Y (A (x n))) atTop (𝓝 (toWeakSpace ℝ Y (A xLim))) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ Y (B (z n))) atTop (𝓝 (toWeakSpace ℝ Y (B zLim))) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ Y (y n)) atTop (𝓝 (toWeakSpace ℝ Y yLim)) := by
  let α : ℝ := Real.sqrt (ρ / 2)
  let β : ℝ := (Real.sqrt (2 * ρ))⁻¹
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hβ_pos : 0 < β := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hα_sq : α ^ 2 = ρ / 2 := Real.sq_sqrt (by positivity)
  have hβ_sq : β ^ 2 = (2 * ρ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by positivity)]
  let emb : Z → Y → WithLp 2 (Y × Y) := fun z₀ y₀ ↦ WithLp.toLp 2 (α • B z₀, β • y₀)
  let w : ℕ → WithLp 2 (Y × Y) := fun n ↦ emb (z n) (y n)
  let S : Set (WithLp 2 (Y × Y)) :=
    {p | ∃ (u : X) (v : Z) (q : Y), u ∈ s ∧ v ∈ t ∧
      IsSaddlePointOn (s ×ˢ t) Set.univ (admmLagrangian f g A B c) (u, v) q ∧
      p = emb v q}
  have hdist_eq (v : Z) (q : Y) (z₀ : Z) (y₀ : Y) :
      ‖emb z₀ y₀ - emb v q‖ ^ 2 = admmLyapunov ρ B v q z₀ y₀ := by
    have hsub : emb z₀ y₀ - emb v q = WithLp.toLp 2 (α • (B z₀ - B v), β • (y₀ - q)) := by
      apply WithLp.ofLp_injective; ext <;> simp [emb, smul_sub]
    rw [hsub, WithLp.prod_norm_sq_eq_of_L2]
    simp [norm_smul, Real.norm_of_nonneg hα_pos.le, Real.norm_of_nonneg hβ_pos.le,
      mul_pow, hα_sq, hβ_sq, admmLyapunov]
    ring
  have hfejer : FejerMonotone w S := by
    rintro p ⟨u, v, q, hu, hv, hp_sad, rfl⟩ n
    have hdrop := admm_lyapunov_drop_of_saddle hρ hf hg hstep hu hv hp_sad n
    have hle : ‖w (n + 1) - emb v q‖ ^ 2 ≤ ‖w n - emb v q‖ ^ 2 := by
      rw [hdist_eq, hdist_eq]
      linarith [show (0 : ℝ) ≤ (ρ / 2) * ‖A (x n) + B (z n) - c‖ ^ 2 from by positivity]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle
  have hS_ne : S.Nonempty := ⟨emb zStar yStar, xStar, zStar, yStar, hxStar, hzStar, hsad, rfl⟩
  have hres := admm_residuals_summable hρ hf hg hstep hxStar hzStar hsad
  have hp_tend := hres.2.2.2.1
  have hd_tend := hres.2.2.2.2.1
  have hy_tend := hres.2.2.2.2.2
  have hobj_tend := admm_objective_tendsto hρ hf hg hstep hxStar hzStar hsad
  obtain ⟨Ry, hRy⟩ := (hfejer.isBounded_range hS_ne).subset_closedBall (emb zStar yStar)
  have hAx_bd : ∃ Ra : ℝ, ∀ n, ‖A (x n)‖ ≤ Ra := by
    obtain ⟨Rx, hRx⟩ := hx_bd.exists_norm_le
    refine ⟨‖A‖ * max Rx 0, fun n ↦ (A.le_opNorm _).trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      ((hRx _ (mem_range_self n)).trans (le_max_left _ _)) (norm_nonneg A)
  obtain ⟨Ra, hRa⟩ := hAx_bd
  have hy_bd_norm : ∃ Cy : ℝ, ∀ n, ‖y n‖ ≤ Cy := by
    obtain ⟨Rw, hRw⟩ := (hfejer.isBounded_range hS_ne).subset_closedBall 0
    refine ⟨β⁻¹ * max Rw 0, fun n ↦ ?_⟩
    have hn : ‖w n‖ ≤ max Rw 0 := by
      have h := hRw (mem_range_self n)
      simp only [Metric.mem_closedBall, dist_zero_right] at h
      exact h.trans (le_max_left _ _)
    have hsnd : ‖β • y n‖ ≤ ‖w n‖ := by
      have hsq : ‖β • y n‖ ^ 2 ≤ ‖w n‖ ^ 2 := by
        change ‖β • y n‖ ^ 2 ≤ ‖WithLp.toLp 2 (α • B (z n), β • y n)‖ ^ 2
        rw [WithLp.prod_norm_sq_eq_of_L2]
        exact le_add_of_nonneg_left (sq_nonneg _)
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [norm_smul, Real.norm_of_nonneg hβ_pos.le] at hsnd
    exact (le_inv_mul_iff₀ hβ_pos).mpr (hsnd.trans hn)
  obtain ⟨Cy, hCy⟩ := hy_bd_norm
  have hweak_proj_fst {σ : ℕ → ℕ} {p : WithLp 2 (Y × Y)}
      (hp : Tendsto (fun k ↦ toWeakSpace ℝ (WithLp 2 (Y × Y)) (w (σ k))) atTop
        (𝓝 (toWeakSpace ℝ (WithLp 2 (Y × Y)) p))) :
      Tendsto (fun k ↦ toWeakSpace ℝ Y (B (z (σ k)))) atTop
        (𝓝 (toWeakSpace ℝ Y (α⁻¹ • (WithLp.ofLp p).1))) := by
    refine tendsto_toWeakSpace_iff_forall_tendsto_inner.mpr fun v ↦ ?_
    have hi := tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hp
      (WithLp.toLp 2 (α⁻¹ • v, (0 : Y)))
    have hEq (q : WithLp 2 (Y × Y)) :
        ⟪q, WithLp.toLp 2 (α⁻¹ • v, (0 : Y))⟫_ℝ = ⟪α⁻¹ • (WithLp.ofLp q).1, v⟫_ℝ := by
      rw [WithLp.prod_inner_apply]
      simp [inner_smul_right, inner_smul_left]
    have hEq_w (k : ℕ) : ⟪w (σ k), WithLp.toLp 2 (α⁻¹ • v, (0 : Y))⟫_ℝ = ⟪B (z (σ k)), v⟫_ℝ := by
      rw [hEq]
      simp [w, emb, smul_smul, inv_mul_cancel₀ hα_pos.ne']
    simpa [hEq_w, hEq p] using hi
  have hweak_proj_snd {σ : ℕ → ℕ} {p : WithLp 2 (Y × Y)}
      (hp : Tendsto (fun k ↦ toWeakSpace ℝ (WithLp 2 (Y × Y)) (w (σ k))) atTop
        (𝓝 (toWeakSpace ℝ (WithLp 2 (Y × Y)) p))) :
      Tendsto (fun k ↦ toWeakSpace ℝ Y (y (σ k))) atTop
        (𝓝 (toWeakSpace ℝ Y (β⁻¹ • (WithLp.ofLp p).2))) := by
    refine tendsto_toWeakSpace_iff_forall_tendsto_inner.mpr fun v ↦ ?_
    have hi := tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hp
      (WithLp.toLp 2 ((0 : Y), β⁻¹ • v))
    have hEq (q : WithLp 2 (Y × Y)) :
        ⟪q, WithLp.toLp 2 ((0 : Y), β⁻¹ • v)⟫_ℝ = ⟪β⁻¹ • (WithLp.ofLp q).2, v⟫_ℝ := by
      rw [WithLp.prod_inner_apply]
      simp [inner_smul_right, inner_smul_left]
    have hEq_w (k : ℕ) : ⟪w (σ k), WithLp.toLp 2 ((0 : Y), β⁻¹ • v)⟫_ℝ = ⟪y (σ k), v⟫_ℝ := by
      rw [hEq]
      simp [w, emb, smul_smul, inv_mul_cancel₀ hβ_pos.ne']
    simpa [hEq_w, hEq p] using hi
  have hweak_map (L : X →L[ℝ] Y) {u : ℕ → X} {uLim : X}
      (hu : Tendsto (fun k ↦ toWeakSpace ℝ X (u k)) atTop (𝓝 (toWeakSpace ℝ X uLim))) :
      Tendsto (fun k ↦ toWeakSpace ℝ Y (L (u k))) atTop (𝓝 (toWeakSpace ℝ Y (L uLim))) :=
    tendsto_toWeakSpace_iff_forall_tendsto_inner.mpr fun v ↦ by
      have hi := tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hu (L.adjoint v)
      simpa only [← L.adjoint_inner_right] using hi
  obtain ⟨pLim, ⟨xLim, zLim, yLim, hxLim_mem, hzLim_mem, hsadLim, rfl⟩, hw_weak⟩ :=
    hfejer.weak_convergence hS_ne fun φ hφ pLim hpLim ↦ by
      have hx_sub_bd : Bornology.IsBounded (range fun k ↦ x (φ k)) :=
        hx_bd.subset (by rintro _ ⟨k, rfl⟩; exact mem_range_self (φ k))
      obtain ⟨xLim, ψ₁, hψ₁, hxψ⟩ :=
        NormedSpace.IsReflexive.boundedSequence_weakly_convergent_subsequence hx_sub_bd
      have hz_sub_bd : Bornology.IsBounded (range fun k ↦ z (φ (ψ₁ k) + 1)) :=
        hz_bd.subset (by rintro _ ⟨k, rfl⟩; exact mem_range_self _)
      obtain ⟨zLim, ψ₂, hψ₂, hzψ⟩ :=
        NormedSpace.IsReflexive.boundedSequence_weakly_convergent_subsequence hz_sub_bd
      let σ : ℕ → ℕ := fun k ↦ φ (ψ₁ (ψ₂ k))
      have hσ : StrictMono σ := hφ.comp (hψ₁.comp hψ₂)
      have hx_w : Tendsto (fun k ↦ toWeakSpace ℝ X (x (σ k))) atTop (𝓝 (toWeakSpace ℝ X xLim)) :=
        hxψ.comp hψ₂.tendsto_atTop
      have hz1_w : Tendsto (fun k ↦ toWeakSpace ℝ Z (z (σ k + 1))) atTop
          (𝓝 (toWeakSpace ℝ Z zLim)) := hzψ
      have hp_w : Tendsto (fun k ↦ toWeakSpace ℝ (WithLp 2 (Y × Y)) (w (σ k))) atTop
          (𝓝 (toWeakSpace ℝ (WithLp 2 (Y × Y)) pLim)) :=
        hpLim.comp (hψ₁.comp hψ₂).tendsto_atTop
      let bLim : Y := α⁻¹ • (WithLp.ofLp pLim).1
      let yLim : Y := β⁻¹ • (WithLp.ofLp pLim).2
      have hBz_w : Tendsto (fun k ↦ toWeakSpace ℝ Y (B (z (σ k)))) atTop
          (𝓝 (toWeakSpace ℝ Y bLim)) := hweak_proj_fst hp_w
      have hy_w : Tendsto (fun k ↦ toWeakSpace ℝ Y (y (σ k))) atTop
          (𝓝 (toWeakSpace ℝ Y yLim)) := hweak_proj_snd hp_w
      have hBz1_w : Tendsto (fun k ↦ toWeakSpace ℝ Y (B (z (σ k + 1)))) atTop
          (𝓝 (toWeakSpace ℝ Y bLim)) := by
        have hdiff : Tendsto (fun k ↦ toWeakSpace ℝ Y (B (z (σ k + 1)) - B (z (σ k))))
            atTop (𝓝 (toWeakSpace ℝ Y 0)) :=
          (hd_tend.comp hσ.tendsto_atTop).toWeakSpace
        have hsum := hBz_w.add hdiff
        have hcongr : (fun k ↦ toWeakSpace ℝ Y (B (z (σ k))) +
            toWeakSpace ℝ Y (B (z (σ k + 1)) - B (z (σ k)))) =
            fun k ↦ toWeakSpace ℝ Y (B (z (σ k + 1))) := funext fun k ↦ by
          rw [← map_add]; congr 1; abel
        rw [hcongr, map_zero, add_zero] at hsum
        exact hsum
      have hBzLim_eq : B zLim = bLim := by
        refine ext_inner_right ℝ fun v ↦ ?_
        have h1 : Tendsto (fun k ↦ ⟪B (z (σ k + 1)), v⟫_ℝ) atTop (𝓝 ⟪B zLim, v⟫_ℝ) := by
          have hi := tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hz1_w (B.adjoint v)
          simpa only [← B.adjoint_inner_right] using hi
        have h2 : Tendsto (fun k ↦ ⟪B (z (σ k + 1)), v⟫_ℝ) atTop (𝓝 ⟪bLim, v⟫_ℝ) :=
          tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hBz1_w v
        exact tendsto_nhds_unique h1 h2
      have hy1_w : Tendsto (fun k ↦ toWeakSpace ℝ Y (y (σ k + 1))) atTop
          (𝓝 (toWeakSpace ℝ Y yLim)) := by
        have hdiff : Tendsto (fun k ↦ toWeakSpace ℝ Y (y (σ k + 1) - y (σ k)))
            atTop (𝓝 (toWeakSpace ℝ Y 0)) :=
          (hy_tend.comp hσ.tendsto_atTop).toWeakSpace
        have hsum := hy_w.add hdiff
        have hcongr : (fun k ↦ toWeakSpace ℝ Y (y (σ k)) +
            toWeakSpace ℝ Y (y (σ k + 1) - y (σ k))) =
            fun k ↦ toWeakSpace ℝ Y (y (σ k + 1)) := funext fun k ↦ by
          rw [← map_add]; congr 1; abel
        rw [hcongr, map_zero, add_zero] at hsum
        exact hsum
      have hyT_w : Tendsto (fun k ↦ toWeakSpace ℝ Y
          (y (σ k) + ρ • (A (x (σ k)) + B (z (σ k)) - c))) atTop (𝓝 (toWeakSpace ℝ Y yLim)) := by
        have hr0 : Tendsto (fun k ↦ A (x (σ k)) + B (z (σ k)) - c) atTop (𝓝 0) := by
          have hEq (k : ℕ) : A (x (σ k)) + B (z (σ k)) - c =
              (A (x (σ k)) + B (z (σ k + 1)) - c) - (B (z (σ k + 1)) - B (z (σ k))) := by abel
          simp_rw [hEq]
          simpa using (hp_tend.comp hσ.tendsto_atTop).sub (hd_tend.comp hσ.tendsto_atTop)
        have hρr : Tendsto (fun k ↦ ρ • (A (x (σ k)) + B (z (σ k)) - c)) atTop (𝓝 0) := by
          simpa using hr0.const_smul ρ
        simpa only [← map_add, add_zero] using hy_w.add hρr.toWeakSpace
      have hAx_w : Tendsto (fun k ↦ toWeakSpace ℝ Y (A (x (σ k)))) atTop
          (𝓝 (toWeakSpace ℝ Y (A xLim))) := hweak_map A hx_w
      have hfeasLim : A xLim + B zLim = c := by
        refine sub_eq_zero.mp (ext_inner_right ℝ fun v ↦ ?_)
        have h1 : Tendsto (fun k ↦ ⟪A (x (σ k)) + B (z (σ k + 1)) - c, v⟫_ℝ)
            atTop (𝓝 ⟪A xLim + B zLim - c, v⟫_ℝ) := by
          have hiA := tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hAx_w v
          have hiB := tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hBz1_w v
          rw [hBzLim_eq, inner_sub_left, inner_add_left]
          simpa only [inner_sub_left, inner_add_left] using (hiA.add hiB).sub_const ⟪c, v⟫_ℝ
        have h2 : Tendsto (fun k ↦ ⟪A (x (σ k)) + B (z (σ k + 1)) - c, v⟫_ℝ) atTop (𝓝 0) := by
          simpa only [Function.comp_def, inner_zero_left] using
            tendsto_toWeakSpace_iff_forall_tendsto_inner.mp
              (hp_tend.comp hσ.tendsto_atTop).toWeakSpace v
        rw [inner_zero_left]
        exact tendsto_nhds_unique h1 h2
      -- Weak lsc of `(f, g)` via Mazur's theorem and saddle variational inequality.
      have hvar : ∀ u ∈ s, ∀ v ∈ t,
          f xStar + g zStar - (f u + g v) ≤ ⟪yLim, A u + B v - c⟫_ℝ := by
        intro u hu v hv
        have hle_k (k : ℕ) : f (x (σ k)) + g (z (σ k + 1)) - (f u + g v) ≤
            ⟪y (σ k) + ρ • (A (x (σ k)) + B (z (σ k)) - c), A u⟫_ℝ +
              ⟪y (σ k + 1), B v⟫_ℝ -
              (⟪y (σ k + 1), A (x (σ k)) + B (z (σ k + 1)) - c⟫_ℝ + ⟪y (σ k + 1), c⟫_ℝ +
                ρ * ⟪B (z (σ k)) - B (z (σ k + 1)), A (x (σ k))⟫_ℝ) := by
          obtain ⟨hsubf, hsubg, hy'⟩ :=
            (isADMMStep_iff_subdifferential hρ hf hg A B c (z (σ k)) (y (σ k))
              (x (σ k)) (z (σ k + 1)) (y (σ k + 1))).mp (hstep (σ k))
          let yT : Y := y (σ k) + ρ • (A (x (σ k)) + B (z (σ k)) - c)
          have hf1 := hsubf.2 u hu
          have hg1 := hsubg.2 v hv
          rw [inner_neg_left, A.adjoint_inner_left, map_sub, inner_sub_right] at hf1
          rw [inner_neg_left, B.adjoint_inner_left, map_sub, inner_sub_right] at hg1
          have hyT_eq : yT = y (σ k + 1) + ρ • (B (z (σ k)) - B (z (σ k + 1))) := by
            dsimp [yT]; rw [hy']; module
          have hcross_eq : ⟪yT, A (x (σ k))⟫_ℝ + ⟪y (σ k + 1), B (z (σ k + 1))⟫_ℝ =
              ⟪y (σ k + 1), A (x (σ k)) + B (z (σ k + 1)) - c⟫_ℝ + ⟪y (σ k + 1), c⟫_ℝ +
                ρ * ⟪B (z (σ k)) - B (z (σ k + 1)), A (x (σ k))⟫_ℝ := by
            rw [hyT_eq, inner_add_left, inner_smul_left, RCLike.conj_to_real]
            rw [show ⟪y (σ k + 1), A (x (σ k)) + B (z (σ k + 1)) - c⟫_ℝ + ⟪y (σ k + 1), c⟫_ℝ =
                ⟪y (σ k + 1), A (x (σ k)) + B (z (σ k + 1))⟫_ℝ from by
              rw [← inner_add_right, sub_add_cancel], inner_add_right]
            ring
          change f (x (σ k)) + -(⟪yT, A u⟫_ℝ - ⟪yT, A (x (σ k))⟫_ℝ) ≤ f u at hf1
          linarith
        have hcross1 : Tendsto (fun k ↦ ⟪y (σ k + 1), A (x (σ k)) + B (z (σ k + 1)) - c⟫_ℝ)
            atTop (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
            (by simpa using
              ((tendsto_zero_iff_norm_tendsto_zero.mp hp_tend).comp hσ.tendsto_atTop).const_mul Cy)
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hCy (σ k + 1)) (norm_nonneg _))
        have hcross2 : Tendsto (fun k ↦ ρ * ⟪B (z (σ k)) - B (z (σ k + 1)), A (x (σ k))⟫_ℝ)
            atTop (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
          have hlim_rhs : Tendsto (fun k ↦ ρ * max Ra 0 * ‖B (z (σ k + 1)) - B (z (σ k))‖)
              atTop (𝓝 0) := by
            simpa only [Function.comp_def, mul_zero] using
              ((tendsto_zero_iff_norm_tendsto_zero.mp hd_tend).comp hσ.tendsto_atTop).const_mul
                (ρ * max Ra 0)
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim_rhs
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hρ]
          calc ρ * |⟪B (z (σ k)) - B (z (σ k + 1)), A (x (σ k))⟫_ℝ|
              ≤ ρ * (‖B (z (σ k)) - B (z (σ k + 1))‖ * ‖A (x (σ k))‖) :=
                mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hρ.le
            _ ≤ ρ * (‖B (z (σ k + 1)) - B (z (σ k))‖ * max Ra 0) := by
                rw [norm_sub_rev]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left ((hRa (σ k)).trans (le_max_left _ _)) (norm_nonneg _))
                  hρ.le
            _ = ρ * max Ra 0 * ‖B (z (σ k + 1)) - B (z (σ k))‖ := by ring
        have h_lhs : Tendsto (fun k ↦ f (x (σ k)) + g (z (σ k + 1)) - (f u + g v))
            atTop (𝓝 (f xStar + g zStar - (f u + g v))) :=
          (hobj_tend.comp hσ.tendsto_atTop).sub_const _
        have h_rhs : Tendsto (fun k ↦
            ⟪y (σ k) + ρ • (A (x (σ k)) + B (z (σ k)) - c), A u⟫_ℝ +
              ⟪y (σ k + 1), B v⟫_ℝ -
              (⟪y (σ k + 1), A (x (σ k)) + B (z (σ k + 1)) - c⟫_ℝ + ⟪y (σ k + 1), c⟫_ℝ +
                ρ * ⟪B (z (σ k)) - B (z (σ k + 1)), A (x (σ k))⟫_ℝ))
            atTop (𝓝 ⟪yLim, A u + B v - c⟫_ℝ) := by
          have h1 := tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hyT_w (A u)
          have h2 := tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hy1_w (B v)
          have h3 := tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hy1_w c
          have hlim_eq : ⟪yLim, A u⟫_ℝ + ⟪yLim, B v⟫_ℝ - (0 + ⟪yLim, c⟫_ℝ + 0) =
              ⟪yLim, A u + B v - c⟫_ℝ := by
            rw [inner_sub_right, inner_add_right]; ring
          rw [← hlim_eq]
          exact (h1.add h2).sub ((hcross1.add h3).add hcross2)
        exact le_of_tendsto_of_tendsto' h_lhs h_rhs hle_k
      -- Show `xLim ∈ s`, `zLim ∈ t`, and `f xLim + g zLim ≤ f xStar + g zStar` via joint Mazur.
      have hxLim_mem : xLim ∈ s :=
        hf.1.mem_of_tendsto_toWeakSpace hs_closed
          (Eventually.of_forall fun k ↦ (hstep (σ k)).1) hx_w
      have hzLim_mem : zLim ∈ t :=
        hg.1.mem_of_tendsto_toWeakSpace ht_closed
          (Eventually.of_forall fun k ↦ (hstep (σ k)).2.2.1) hz1_w
      have hfg_le : f xLim + g zLim ≤ f xStar + g zStar := by
        by_contra hlt
        push Not at hlt
        let ε : ℝ := (f xLim + g zLim - (f xStar + g zStar)) / 2
        have hε : 0 < ε := by dsimp [ε]; linarith
        have hev : ∀ᶠ k in atTop, f (x (σ k)) + g (z (σ k + 1)) ≤ f xStar + g zStar + ε :=
          (hobj_tend.comp hσ.tendsto_atTop).eventually (Iic_mem_nhds (by linarith))
        -- Apply Mazur to the convex closed sublevel set of `p ↦ f p.1 + g p.2` on `s ×ˢ t`!
        let Fsum : X × Z → ℝ := fun p ↦ f p.1 + g p.2
        have hsum_conv : Convex ℝ {p ∈ s ×ˢ t | Fsum p ≤ f xStar + g zStar + ε} := by
          intro p hp q hq a b ha hb hab
          refine ⟨⟨hf.1 hp.1.1 hq.1.1 ha hb hab, hg.1 hp.1.2 hq.1.2 ha hb hab⟩, ?_⟩
          have hf2 := hf.2 hp.1.1 hq.1.1 ha hb hab
          have hg2 := hg.2 hp.1.2 hq.1.2 ha hb hab
          simp only [smul_eq_mul] at hf2 hg2
          have h1p : f p.1 + g p.2 ≤ f xStar + g zStar + ε := hp.2
          have h1q : f q.1 + g q.2 ≤ f xStar + g zStar + ε := hq.2
          calc f (a • p.1 + b • q.1) + g (a • p.2 + b • q.2)
              ≤ (a * f p.1 + b * f q.1) + (a * g p.2 + b * g q.2) := add_le_add hf2 hg2
            _ = a * (f p.1 + g p.2) + b * (f q.1 + g q.2) := by ring
            _ ≤ a * (f xStar + g zStar + ε) + b * (f xStar + g zStar + ε) :=
                add_le_add (mul_le_mul_of_nonneg_left h1p ha) (mul_le_mul_of_nonneg_left h1q hb)
            _ = f xStar + g zStar + ε := by rw [← add_mul, hab, one_mul]
        -- Closedness of `{p ∈ s ×ˢ t | f p.1 + g p.2 ≤ l}` from lsc of `f` and `g`.
        have hsum_closed : IsClosed {p ∈ s ×ˢ t | Fsum p ≤ f xStar + g zStar + ε} := by
          rw [← isSeqClosed_iff_isClosed]
          intro seq pLimSeq hseq hlim
          have hp1 : pLimSeq.1 ∈ s :=
            hs_closed.mem_of_tendsto (continuous_fst.continuousAt.tendsto.comp hlim)
              (Eventually.of_forall fun k ↦ (hseq k).1.1)
          have hp2 : pLimSeq.2 ∈ t :=
            ht_closed.mem_of_tendsto (continuous_snd.continuousAt.tendsto.comp hlim)
              (Eventually.of_forall fun k ↦ (hseq k).1.2)
          refine ⟨⟨hp1, hp2⟩, ?_⟩
          by_contra hbig
          push Not at hbig
          let η : ℝ := (Fsum pLimSeq - (f xStar + g zStar + ε)) / 2
          have hη : 0 < η := by dsimp [η]; linarith
          have hf_open : IsOpen {u : X | u ∉ {x ∈ s | f x ≤ f pLimSeq.1 - η}} :=
            (hf_lsc (f pLimSeq.1 - η)).isOpen_compl
          have hg_open : IsOpen {v : Z | v ∉ {z ∈ t | g z ≤ g pLimSeq.2 - η}} :=
            (hg_lsc (g pLimSeq.2 - η)).isOpen_compl
          have hmem1 : pLimSeq.1 ∈ {u : X | u ∉ {x ∈ s | f x ≤ f pLimSeq.1 - η}} := by
            simp [hp1]; linarith
          have hmem2 : pLimSeq.2 ∈ {v : Z | v ∉ {z ∈ t | g z ≤ g pLimSeq.2 - η}} := by
            simp [hp2]; linarith
          have hev1 := (continuous_fst.continuousAt.tendsto.comp hlim).eventually
            (hf_open.mem_nhds hmem1)
          have hev2 := (continuous_snd.continuousAt.tendsto.comp hlim).eventually
            (hg_open.mem_nhds hmem2)
          obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
          have hfk : f pLimSeq.1 - η < f (seq k).1 := by
            by_contra hle; push Not at hle; exact hk1 ⟨(hseq k).1.1, hle⟩
          have hgk : g pLimSeq.2 - η < g (seq k).2 := by
            by_contra hle; push Not at hle; exact hk2 ⟨(hseq k).1.2, hle⟩
          have hk : f (seq k).1 + g (seq k).2 ≤ f xStar + g zStar + ε := (hseq k).2
          have hη_def : η = (f pLimSeq.1 + g pLimSeq.2 - (f xStar + g zStar + ε)) / 2 := rfl
          linarith
        have hpair_w : Tendsto (fun k ↦ toWeakSpace ℝ (X × Z) (x (σ k), z (σ k + 1))) atTop
            (𝓝 (toWeakSpace ℝ (X × Z) (xLim, zLim))) := by
          rw [tendsto_toWeakSpace_iff]
          intro φxz
          let φx : StrongDual ℝ X := φxz.comp (ContinuousLinearMap.inl ℝ X Z)
          let φz : StrongDual ℝ Z := φxz.comp (ContinuousLinearMap.inr ℝ X Z)
          have h1 := tendsto_toWeakSpace_iff.mp hx_w φx
          have h2 := tendsto_toWeakSpace_iff.mp hz1_w φz
          have hsplit (a : X) (b : Z) : φxz (a, b) = φx a + φz b := by
            change φxz (a, b) = φxz (a, 0) + φxz (0, b)
            rw [← map_add]; simp
          simpa [hsplit] using h1.add h2
        have hmem_lim := hsum_conv.mem_of_tendsto_toWeakSpace hsum_closed
          (hev.mono fun k hk ↦ ⟨⟨(hstep (σ k)).1, (hstep (σ k)).2.2.1⟩, hk⟩) hpair_w
        have hmem_le : f xLim + g zLim ≤ f xStar + g zStar + ε := hmem_lim.2
        have hε_def : ε = (f xLim + g zLim - (f xStar + g zStar)) / 2 := rfl
        linarith
      have hfg_eq : f xLim + g zLim = f xStar + g zStar := by
        have h1 := hvar xLim hxLim_mem zLim hzLim_mem
        rw [hfeasLim, sub_self, inner_zero_right] at h1
        linarith
      have hsadLim : IsSaddlePointOn (s ×ˢ t) Set.univ (admmLagrangian f g A B c)
          (xLim, zLim) yLim := by
        refine (isSaddlePointOn_admmLagrangian_iff f g s t A B c hxLim_mem hzLim_mem yLim).mpr
          ⟨hfeasLim, ⟨hxLim_mem, fun u hu ↦ ?_⟩, ⟨hzLim_mem, fun v hv ↦ ?_⟩⟩
        · have h1 := hvar u hu zLim hzLim_mem
          rw [hfg_eq.symm] at h1
          rw [inner_neg_left, A.adjoint_inner_left, map_sub]
          have hEq : A u + B zLim - c = A u - A xLim := by rw [← hfeasLim]; abel
          rw [hEq] at h1
          linarith
        · have h1 := hvar xLim hxLim_mem v hv
          rw [hfg_eq.symm] at h1
          rw [inner_neg_left, B.adjoint_inner_left, map_sub]
          have hEq : A xLim + B v - c = B v - B zLim := by rw [← hfeasLim]; abel
          rw [hEq] at h1
          linarith
      have hp_eq : pLim = emb zLim yLim := by
        apply WithLp.ofLp_injective
        ext
        · change (WithLp.ofLp pLim).1 = α • B zLim
          rw [hBzLim_eq]
          simp [bLim, smul_smul, mul_inv_cancel₀ hα_pos.ne']
        · change (WithLp.ofLp pLim).2 = β • yLim
          simp [yLim, smul_smul, mul_inv_cancel₀ hβ_pos.ne']
      exact ⟨xLim, zLim, yLim, hxLim_mem, hzLim_mem, hsadLim, hp_eq⟩
  have hBz_weak : Tendsto (fun n ↦ toWeakSpace ℝ Y (B (z n))) atTop
      (𝓝 (toWeakSpace ℝ Y (B zLim))) := by
    have h := hweak_proj_fst (σ := id) hw_weak
    simpa [emb, smul_smul, inv_mul_cancel₀ hα_pos.ne'] using h
  have hy_weak : Tendsto (fun n ↦ toWeakSpace ℝ Y (y n)) atTop
      (𝓝 (toWeakSpace ℝ Y yLim)) := by
    have h := hweak_proj_snd (σ := id) hw_weak
    simpa [emb, smul_smul, inv_mul_cancel₀ hβ_pos.ne'] using h
  have hAx_weak : Tendsto (fun n ↦ toWeakSpace ℝ Y (A (x n))) atTop
      (𝓝 (toWeakSpace ℝ Y (A xLim))) := by
    have hfeasLim :=
      (isSaddlePointOn_admmLagrangian_iff f g s t A B c hxLim_mem hzLim_mem yLim).mp hsadLim |>.1
    have hBz1_weak : Tendsto (fun n ↦ toWeakSpace ℝ Y (B (z (n + 1)))) atTop
        (𝓝 (toWeakSpace ℝ Y (B zLim))) := by
      simpa only [← map_add, add_sub_cancel, add_zero] using hBz_weak.add hd_tend.toWeakSpace
    have h1 := (hp_tend.toWeakSpace.sub hBz1_weak).add_const (toWeakSpace ℝ Y c)
    have heq (n : ℕ) : toWeakSpace ℝ Y (A (x n)) =
        toWeakSpace ℝ Y (A (x n) + B (z (n + 1)) - c) -
          toWeakSpace ℝ Y (B (z (n + 1))) + toWeakSpace ℝ Y c := by
      rw [← map_sub, ← map_add]; congr 1; abel
    have hlim_eq : toWeakSpace ℝ Y 0 - toWeakSpace ℝ Y (B zLim) + toWeakSpace ℝ Y c =
        toWeakSpace ℝ Y (A xLim) := by
      rw [← map_sub, ← map_add]; congr 1; rw [← hfeasLim]; abel
    simpa only [heq, hlim_eq] using h1
  exact ⟨xLim, zLim, yLim, hxLim_mem, hzLim_mem, hsadLim, hAx_weak, hBz_weak, hy_weak⟩

/-- **General weak convergence of `(A (x n), B (z n), y n)` for full two-block ADMM** in arbitrary
real Hilbert spaces `X, Z, Y` — **without** strong convexity, **without** injectivity of `A` or `B`,
**without** boundedness of `(x n, z n)`, and **without** finite dimension.
Assumes only that the image domains `A '' s, B '' t` are closed and the image objectives
`infimalPostcomp A f s` and `infimalPostcomp B g t` have closed sublevel sets. This differs from
[eckstein1992] Theorem 8 by using infimal postcomposition in arbitrary real Hilbert spaces. -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := admm) (mode := lastIterate),
  cite eckstein1992 "Theorem 8, weak convergence of ADMM image iterates" (relation := adapted)]
theorem admm_image_weak_convergence
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {g : Z → ℝ} {s : Set X} {t : Set Z}
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g)
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y}
    (hAs_closed : IsClosed (A '' s)) (hBt_closed : IsClosed (B '' t))
    (hfImg_lsc : ∀ l : ℝ, IsClosed {a ∈ A '' s | infimalPostcomp A f s a ≤ l})
    (hgImg_lsc : ∀ l : ℝ, IsClosed {b ∈ B '' t | infimalPostcomp B g t b ≤ l})
    {x : ℕ → X} {z : ℕ → Z} {y : ℕ → Y}
    (hstep : ∀ n, IsADMMStep ρ f g s t A B c (z n) (y n) (x n) (z (n + 1)) (y (n + 1)))
    {xStar : X} (hxStar : xStar ∈ s) {zStar : Z} (hzStar : zStar ∈ t) {yStar : Y}
    (hsad : IsSaddlePointOn (s ×ˢ t) Set.univ (admmLagrangian f g A B c) (xStar, zStar) yStar) :
    let fImg := infimalPostcomp A f s
    let gImg := infimalPostcomp B g t
    let idY := ContinuousLinearMap.id ℝ Y
    ∃ (aLim bLim yLim : Y),
      aLim ∈ A '' s ∧ bLim ∈ B '' t ∧
      IsSaddlePointOn ((A '' s) ×ˢ (B '' t)) Set.univ (admmLagrangian fImg gImg idY idY c)
        (aLim, bLim) yLim ∧
      Tendsto (fun n ↦ toWeakSpace ℝ Y (A (x n))) atTop (𝓝 (toWeakSpace ℝ Y aLim)) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ Y (B (z n))) atTop (𝓝 (toWeakSpace ℝ Y bLim)) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ Y (y n)) atTop (𝓝 (toWeakSpace ℝ Y yLim)) := by
  intro fImg gImg idY
  obtain ⟨hfImg_conv, hgImg_conv, _, _, _, hstep_img, hsad_img⟩ :=
    admm_image_reduction hρ hf hg hstep hxStar hzStar hsad
  have hres := admm_residuals_summable hρ hf hg hstep hxStar hzStar hsad
  have hV_bd (n : ℕ) : admmLyapunov ρ B zStar yStar (z n) (y n) ≤
      admmLyapunov ρ B zStar yStar (z 0) (y 0) := by
    induction n with
    | zero => exact le_rfl
    | succ k ih =>
      have hdrop := admm_lyapunov_drop_of_saddle hρ hf hg hstep hxStar hzStar hsad k
      have hnn : 0 ≤ (ρ / 2) * ‖A (x k) + B (z k) - c‖ ^ 2 := by positivity
      linarith
  let V0 := admmLyapunov ρ B zStar yStar (z 0) (y 0)
  have hBz_bd : Bornology.IsBounded (range fun n ↦ B (z n)) := by
    rw [Metric.isBounded_iff_subset_closedBall (B zStar)]
    refine ⟨Real.sqrt (2 * ρ⁻¹ * V0), ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _)]
    apply Real.sqrt_le_sqrt
    have h1 : (ρ / 2) * ‖B (z n) - B zStar‖ ^ 2 ≤ V0 :=
      (by dsimp [admmLyapunov]
          linarith [show (0 : ℝ) ≤ (2 * ρ)⁻¹ * ‖y n - yStar‖ ^ 2 by positivity] :
        (ρ / 2) * ‖B (z n) - B zStar‖ ^ 2 ≤
          admmLyapunov ρ B zStar yStar (z n) (y n)).trans (hV_bd n)
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * ρ⁻¹)
    have hcancel : 2 * ρ⁻¹ * (ρ / 2) = 1 := by field_simp [hρ.ne']
    linarith [show (2 * ρ⁻¹) * ((ρ / 2) * ‖B (z n) - B zStar‖ ^ 2) = ‖B (z n) - B zStar‖ ^ 2 by
      rw [← mul_assoc, hcancel, one_mul]]
  have hAx_bd : Bornology.IsBounded (range fun n ↦ A (x n)) := by
    have hpres_bd :=
      (tendsto_zero_iff_norm_tendsto_zero.mp hres.2.2.2.1).cauchySeq.isBounded_range
    obtain ⟨Rp, hRp⟩ := hpres_bd.exists_norm_le
    obtain ⟨Rb, hRb⟩ := hBz_bd.exists_norm_le
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max Rp 0 + max Rb 0 + ‖c‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri : A (x n) = (A (x n) + B (z (n + 1)) - c) - B (z (n + 1)) + c := by abel
    calc ‖A (x n)‖ = ‖(A (x n) + B (z (n + 1)) - c) - B (z (n + 1)) + c‖ := by rw [← htri]
      _ ≤ ‖A (x n) + B (z (n + 1)) - c - B (z (n + 1))‖ + ‖c‖ := norm_add_le _ _
      _ ≤ ‖A (x n) + B (z (n + 1)) - c‖ + ‖B (z (n + 1))‖ + ‖c‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ max Rp 0 + max Rb 0 + ‖c‖ := by
          have hp : ‖A (x n) + B (z (n + 1)) - c‖ ≤ Rp := by
            simpa [Real.norm_of_nonneg (norm_nonneg _)] using hRp _ (mem_range_self n)
          have hb : ‖B (z (n + 1))‖ ≤ Rb := hRb _ (mem_range_self (n + 1))
          linarith [le_max_left Rp 0, le_max_left Rb 0]
  exact admm_weak_convergence_of_bounded hρ hfImg_conv hgImg_conv hAs_closed hBt_closed
    hfImg_lsc hgImg_lsc hstep_img hAx_bd hBz_bd ⟨xStar, hxStar, rfl⟩ ⟨zStar, hzStar, rfl⟩ hsad_img

/-- **Strong convergence of `(A (x n), B (z n), y n)` in finite-dimensional `Y`** without strong
convexity and without injectivity of `A` or `B`. -/
@[convergence (problem := convexOptimization) (algorithm := admm) (mode := lastIterate), folklore]
theorem admm_image_tendsto_finite_dimensional [FiniteDimensional ℝ Y]
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {g : Z → ℝ} {s : Set X} {t : Set Z}
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g)
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y}
    (hAs_closed : IsClosed (A '' s)) (hBt_closed : IsClosed (B '' t))
    (hfImg_lsc : ∀ l : ℝ, IsClosed {a ∈ A '' s | infimalPostcomp A f s a ≤ l})
    (hgImg_lsc : ∀ l : ℝ, IsClosed {b ∈ B '' t | infimalPostcomp B g t b ≤ l})
    {x : ℕ → X} {z : ℕ → Z} {y : ℕ → Y}
    (hstep : ∀ n, IsADMMStep ρ f g s t A B c (z n) (y n) (x n) (z (n + 1)) (y (n + 1)))
    {xStar : X} (hxStar : xStar ∈ s) {zStar : Z} (hzStar : zStar ∈ t) {yStar : Y}
    (hsad : IsSaddlePointOn (s ×ˢ t) Set.univ (admmLagrangian f g A B c) (xStar, zStar) yStar) :
    let fImg := infimalPostcomp A f s
    let gImg := infimalPostcomp B g t
    let idY := ContinuousLinearMap.id ℝ Y
    ∃ (aLim bLim yLim : Y),
      aLim ∈ A '' s ∧ bLim ∈ B '' t ∧
      IsSaddlePointOn ((A '' s) ×ˢ (B '' t)) Set.univ (admmLagrangian fImg gImg idY idY c)
        (aLim, bLim) yLim ∧
      Tendsto (fun n ↦ A (x n)) atTop (𝓝 aLim) ∧
      Tendsto (fun n ↦ B (z n)) atTop (𝓝 bLim) ∧
      Tendsto y atTop (𝓝 yLim) := by
  obtain ⟨aLim, bLim, yLim, ha, hb, hsadLim, hwA, hwB, hwy⟩ :=
    admm_image_weak_convergence hρ hf hg hAs_closed hBt_closed hfImg_lsc hgImg_lsc hstep
      hxStar hzStar hsad
  exact ⟨aLim, bLim, yLim, ha, hb, hsadLim,
    (tendsto_toWeakSpace_iff_of_finiteDimensional).mp hwA,
    (tendsto_toWeakSpace_iff_of_finiteDimensional).mp hwB,
    (tendsto_toWeakSpace_iff_of_finiteDimensional).mp hwy⟩

/-- **Weak convergence of `(A (x n), B (z n), y n)` in arbitrary real Hilbert spaces when `A, B`
are bounded below** (no strong convexity and no finite dimension required). -/
@[convergence (problem := convexOptimization) (algorithm := admm) (mode := lastIterate), folklore]
theorem admm_weak_convergence_of_coercive_maps
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {g : Z → ℝ} {s : Set X} {t : Set Z}
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g)
    (hs_closed : IsClosed s) (ht_closed : IsClosed t)
    (hf_lsc : ∀ l : ℝ, IsClosed {x ∈ s | f x ≤ l})
    (hg_lsc : ∀ l : ℝ, IsClosed {z ∈ t | g z ≤ l})
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {cA cB : ℝ} (hcA_pos : 0 < cA) (hcB_pos : 0 < cB)
    (hcA : ∀ u : X, cA * ‖u‖ ≤ ‖A u‖) (hcB : ∀ v : Z, cB * ‖v‖ ≤ ‖B v‖)
    {c : Y} {x : ℕ → X} {z : ℕ → Z} {y : ℕ → Y}
    (hstep : ∀ n, IsADMMStep ρ f g s t A B c (z n) (y n) (x n) (z (n + 1)) (y (n + 1)))
    {xStar : X} (hxStar : xStar ∈ s) {zStar : Z} (hzStar : zStar ∈ t) {yStar : Y}
    (hsad : IsSaddlePointOn (s ×ˢ t) Set.univ (admmLagrangian f g A B c) (xStar, zStar) yStar) :
    ∃ (xLim : X) (zLim : Z) (yLim : Y),
      xLim ∈ s ∧ zLim ∈ t ∧
      IsSaddlePointOn (s ×ˢ t) Set.univ (admmLagrangian f g A B c) (xLim, zLim) yLim ∧
      Tendsto (fun n ↦ toWeakSpace ℝ Y (A (x n))) atTop (𝓝 (toWeakSpace ℝ Y (A xLim))) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ Y (B (z n))) atTop (𝓝 (toWeakSpace ℝ Y (B zLim))) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ Y (y n)) atTop (𝓝 (toWeakSpace ℝ Y yLim)) := by
  have hres := admm_residuals_summable hρ hf hg hstep hxStar hzStar hsad
  have hV_bd (n : ℕ) : admmLyapunov ρ B zStar yStar (z n) (y n) ≤
      admmLyapunov ρ B zStar yStar (z 0) (y 0) := by
    induction n with
    | zero => exact le_rfl
    | succ k ih =>
      have hdrop := admm_lyapunov_drop_of_saddle hρ hf hg hstep hxStar hzStar hsad k
      have hnn : 0 ≤ (ρ / 2) * ‖A (x k) + B (z k) - c‖ ^ 2 := by positivity
      linarith
  let V0 := admmLyapunov ρ B zStar yStar (z 0) (y 0)
  have hz_bd : Bornology.IsBounded (range z) := by
    rw [Metric.isBounded_iff_subset_closedBall zStar]
    refine ⟨cB⁻¹ * Real.sqrt (2 * ρ⁻¹ * V0), ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hB : ‖B (z n - zStar)‖ ≤ Real.sqrt (2 * ρ⁻¹ * V0) := by
      rw [map_sub, ← Real.sqrt_sq (norm_nonneg _)]
      apply Real.sqrt_le_sqrt
      have h1 : (ρ / 2) * ‖B (z n) - B zStar‖ ^ 2 ≤ V0 :=
        (by dsimp [admmLyapunov]
            linarith [show (0 : ℝ) ≤ (2 * ρ)⁻¹ * ‖y n - yStar‖ ^ 2 by positivity] :
          (ρ / 2) * ‖B (z n) - B zStar‖ ^ 2 ≤
            admmLyapunov ρ B zStar yStar (z n) (y n)).trans (hV_bd n)
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * ρ⁻¹)
      have hcancel : 2 * ρ⁻¹ * (ρ / 2) = 1 := by field_simp [hρ.ne']
      linarith [show (2 * ρ⁻¹) * ((ρ / 2) * ‖B (z n) - B zStar‖ ^ 2) = ‖B (z n) - B zStar‖ ^ 2 by
        rw [← mul_assoc, hcancel, one_mul]]
    exact (le_inv_mul_iff₀ hcB_pos).mpr ((hcB (z n - zStar)).trans hB)
  have hx_bd : Bornology.IsBounded (range x) := by
    have hpres_bd :=
      (tendsto_zero_iff_norm_tendsto_zero.mp hres.2.2.2.1).cauchySeq.isBounded_range
    obtain ⟨Rp, hRp⟩ := hpres_bd.exists_norm_le
    obtain ⟨Rz, hRz⟩ := hz_bd.exists_norm_le
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨cA⁻¹ * (max Rp 0 + ‖B‖ * max Rz 0 + ‖c‖), ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hAx : ‖A (x n)‖ ≤ max Rp 0 + ‖B‖ * max Rz 0 + ‖c‖ := by
      have htri : A (x n) = (A (x n) + B (z (n + 1)) - c) - B (z (n + 1)) + c := by abel
      have h1 : ‖A (x n)‖ ≤ ‖A (x n) + B (z (n + 1)) - c‖ + ‖B (z (n + 1))‖ + ‖c‖ :=
        calc ‖A (x n)‖ = ‖(A (x n) + B (z (n + 1)) - c) - B (z (n + 1)) + c‖ := by rw [← htri]
          _ ≤ ‖A (x n) + B (z (n + 1)) - c - B (z (n + 1))‖ + ‖c‖ := norm_add_le _ _
          _ ≤ ‖A (x n) + B (z (n + 1)) - c‖ + ‖B (z (n + 1))‖ + ‖c‖ :=
              add_le_add (norm_sub_le _ _) le_rfl
      have h2 : ‖B (z (n + 1))‖ ≤ ‖B‖ * max Rz 0 :=
        (B.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left
            ((hRz _ (mem_range_self _)).trans (le_max_left _ _)) (norm_nonneg B))
      have hp : ‖A (x n) + B (z (n + 1)) - c‖ ≤ max Rp 0 := by
        have h := hRp _ (mem_range_self n)
        simp only [Real.norm_of_nonneg (norm_nonneg _)] at h
        exact h.trans (le_max_left _ _)
      linarith
    exact (le_inv_mul_iff₀ hcA_pos).mpr ((hcA (x n)).trans hAx)
  exact admm_weak_convergence_of_bounded hρ hf hg hs_closed ht_closed hf_lsc hg_lsc
    hstep hx_bd hz_bd hxStar hzStar hsad

/-- **`O(1/N)` ergodic objective and primal feasibility residual rates** for two-block ADMM,
explicitly highlighting the image variables `A xBar` and `B zBar` without strong convexity or
injectivity. -/
@[convergence (problem := convexOptimization) (algorithm := admm) (mode := ergodic), folklore]
theorem admm_image_ergodic_rates
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {g : Z → ℝ} {s : Set X} {t : Set Z}
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g)
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y}
    {x : ℕ → X} {z : ℕ → Z} {y : ℕ → Y}
    (hstep : ∀ n, IsADMMStep ρ f g s t A B c (z n) (y n) (x n) (z (n + 1)) (y (n + 1)))
    {xStar : X} (hxStar : xStar ∈ s) {zStar : Z} (hzStar : zStar ∈ t) {yStar : Y}
    (hsad : IsSaddlePointOn (s ×ˢ t) Set.univ (admmLagrangian f g A B c) (xStar, zStar) yStar)
    {N : ℕ} (hN : 1 ≤ N) :
    let aBar : Y := (N : ℝ)⁻¹ • ∑ n ∈ range N, A (x n)
    let bBar : Y := (N : ℝ)⁻¹ • ∑ n ∈ range N, B (z (n + 1))
    let fImg := infimalPostcomp A f s
    let gImg := infimalPostcomp B g t
    let C_feas : ℝ := 2 * ‖y 0 - yStar‖ + ρ * ‖B (z 0) - B zStar‖
    aBar ∈ A '' s ∧ bBar ∈ B '' t ∧
      ‖aBar + bBar - c‖ ≤ C_feas / (ρ * N) ∧
      (-(‖yStar‖ * (C_feas / (ρ * N))) ≤ fImg aBar + gImg bBar - (fImg (A xStar) + gImg (B zStar)) ∧
        fImg aBar + gImg bBar - (fImg (A xStar) + gImg (B zStar)) ≤
          admmLyapunov ρ B zStar 0 (z 0) (y 0) / N) := by
  intro aBar bBar fImg gImg C_feas
  obtain ⟨hfeas, hsubf, hsubg⟩ :=
    (isSaddlePointOn_admmLagrangian_iff f g s t A B c hxStar hzStar yStar).mp hsad
  have hbdd_f := bddBelow_fiber_of_subdifferential A f s hsubf
  have hbdd_g := bddBelow_fiber_of_subdifferential B g t hsubg
  have hf_star := infimalPostcomp_eq_of_fiber_min A f s hxStar fun u hu hAu ↦ by
    have h := hsubf.2 u hu
    rw [inner_neg_left, A.adjoint_inner_left, map_sub, hAu, sub_self, inner_zero_right,
      neg_zero, add_zero] at h
    exact h
  have hg_star := infimalPostcomp_eq_of_fiber_min B g t hzStar fun v hv hBv ↦ by
    have h := hsubg.2 v hv
    rw [inner_neg_left, B.adjoint_inner_left, map_sub, hBv, sub_self, inner_zero_right,
      neg_zero, add_zero] at h
    exact h
  have hrates := admm_ergodic_rates hρ hf hg hstep hxStar hzStar hsad hN
  let xBar : X := (N : ℝ)⁻¹ • ∑ n ∈ range N, x n
  let zBar : Z := (N : ℝ)⁻¹ • ∑ n ∈ range N, z (n + 1)
  have haBar_eq : A xBar = aBar := by dsimp [xBar, aBar]; rw [map_smul, map_sum]
  have hbBar_eq : B zBar = bBar := by dsimp [zBar, bBar]; rw [map_smul, map_sum]
  have hup_img : fImg aBar + gImg bBar ≤ f xBar + g zBar :=
    add_le_add
      (csInf_le (hbdd_f aBar ⟨xBar, hrates.1, haBar_eq⟩) ⟨xBar, ⟨hrates.1, haBar_eq⟩, rfl⟩)
      (csInf_le (hbdd_g bBar ⟨zBar, hrates.2.1, hbBar_eq⟩) ⟨zBar, ⟨hrates.2.1, hbBar_eq⟩, rfl⟩)
  have hlow_img : -(‖yStar‖ * (C_feas / (ρ * N))) ≤
      fImg aBar + gImg bBar - (f xStar + g zStar) := by
    have hf_ge : ∀ u ∈ s, A u = aBar → f xStar - ⟪yStar, aBar - A xStar⟫_ℝ ≤ f u := by
      intro u hu hAu
      have h := hsubf.2 u hu
      rw [inner_neg_left, A.adjoint_inner_left, map_sub, hAu] at h
      linarith
    have hg_ge : ∀ v ∈ t, B v = bBar → g zStar - ⟪yStar, bBar - B zStar⟫_ℝ ≤ g v := by
      intro v hv hBv
      have h := hsubg.2 v hv
      rw [inner_neg_left, B.adjoint_inner_left, map_sub, hBv] at h
      linarith
    have h1 : f xStar - ⟪yStar, aBar - A xStar⟫_ℝ ≤ fImg aBar :=
      le_csInf ⟨f xBar, xBar, ⟨hrates.1, haBar_eq⟩, rfl⟩
        (by rintro _ ⟨u, ⟨hu, hAu⟩, rfl⟩; exact hf_ge u hu hAu)
    have h2 : g zStar - ⟪yStar, bBar - B zStar⟫_ℝ ≤ gImg bBar :=
      le_csInf ⟨g zBar, zBar, ⟨hrates.2.1, hbBar_eq⟩, rfl⟩
        (by rintro _ ⟨v, ⟨hv, hBv⟩, rfl⟩; exact hg_ge v hv hBv)
    have hsplit : (aBar - A xStar) + (bBar - B zStar) = aBar + bBar - c := by
      rw [← hfeas]; abel
    have hcs : -⟪yStar, aBar + bBar - c⟫_ℝ ≥ -(‖yStar‖ * ‖aBar + bBar - c‖) := by
      linarith [real_inner_le_norm yStar (aBar + bBar - c)]
    have hfeas_norm : ‖aBar + bBar - c‖ ≤ C_feas / (ρ * N) := by
      simpa [haBar_eq, hbBar_eq] using hrates.2.2.1
    have hmul := mul_le_mul_of_nonneg_left hfeas_norm (norm_nonneg yStar)
    linarith [show ⟪yStar, aBar - A xStar⟫_ℝ + ⟪yStar, bBar - B zStar⟫_ℝ =
        ⟪yStar, aBar + bBar - c⟫_ℝ by rw [← inner_add_right, hsplit]]
  refine ⟨⟨xBar, hrates.1, haBar_eq⟩, ⟨zBar, hrates.2.1, hbBar_eq⟩, ?_, ?_, ?_⟩
  · simpa [haBar_eq, hbBar_eq] using hrates.2.2.1
  · dsimp only [fImg, gImg]; rw [hf_star, hg_star]; exact hlow_img
  · dsimp only [fImg, gImg]; rw [hf_star, hg_star]; linarith [hrates.2.2.2.2.2]

end ADMMWeakConvergence

end OptimizationDynamics
