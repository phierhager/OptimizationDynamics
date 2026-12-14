/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Mirror maps and the Fenchel coupling

Regularized learning dynamics (dual averaging, mirror descent and their continuous-time limit, the
mirror flow) aggregate scores `y` in the dual space `StrongDual ℝ E` and play the *choice*
`Q y ∈ argmax_{x ∈ K} (y x - h x)` for a regularizer `h` on a strategy set `K`. With the convex
conjugate `h* y = y (Q y) - h (Q y)`, the *Fenchel coupling*

`F(p, y) = h p + h* y - y p`,   `p ∈ K`,

collects all terms of Fenchel's inequality and is the natural Lyapunov function of these dynamics
([mertikopoulos2016], [mertikopoulos2018], Definition 4.2): it is nonnegative on `K`, vanishes at
`p = Q y`, and (for a strictly concave choice problem) only there.

The strategy set `K` is part of the data, as in [mertikopoulos2018], Definition 3.1, where the
choice map `Q : V* → K` takes values in a compact set: the logit (softmax) map onto the simplex
(`OptimizationDynamics.Dynamics.MirrorFlow.Logit`) and Euclidean projections onto compact sets are
mirror maps on their strategy sets. A mirror map on `K = univ` is an unconstrained one; its choice
map is necessarily unbounded on a nontrivial space.

## Main definitions

* `MirrorMapOn E K`: a regularizer `h` on `E` and a choice map `Q` into `K` selecting maximizers
  of `y x - h x` over `K`.
* `MirrorMapOn.conjugate`: the convex conjugate `h* y = y (Q y) - h (Q y)`.
* `MirrorMapOn.fenchelCoupling p y = h p + h* y - y p`.
* `MirrorMapOn.IsStrict`: the maximizer over `K` is unique.
* `MirrorMapOn.HasConjugateGradient`: `h*` is differentiable with gradient `Q` (Danskin's
  theorem; this holds for strongly convex regularizers).
* `MirrorMapOn.euclidean H`: `h x = ‖x‖² / 2` on a Hilbert space, `K = univ`, with `Q` the Riesz
  map.

## Main results

* `MirrorMapOn.fenchelCoupling_nonneg`, `MirrorMapOn.fenchelCoupling_choice`,
  `MirrorMapOn.fenchelCoupling_eq_zero_iff`.
* `MirrorMapOn.hasDerivWithinAt_fenchelCoupling`: the rate of change of the coupling along a
  score path.
* `MirrorMapOn.euclidean_fenchelCoupling`: `F(p, y) = ‖Q y - p‖² / 2` for the Euclidean mirror
  map, which is strict and has conjugate gradient `Q`.

## References

* [mertikopoulos2016], [mertikopoulos2018]
-/

@[expose] public section

open scoped InnerProductSpace

namespace OptimizationDynamics

/-- A *mirror map* on the strategy set `K ⊆ E`: a regularizer `h` together with a *choice map* `Q`
with values in `K` such that `Q y` maximizes `x ↦ y x - h x` over `K`. -/
structure MirrorMapOn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) where
  /-- The regularizer (penalty function); only its values on `K` matter. -/
  regularizer : E → ℝ
  /-- The choice map (mirror map) from scores to strategies. -/
  choice : StrongDual ℝ E → E
  /-- The choice is a strategy. -/
  choice_mem : ∀ y, choice y ∈ K
  /-- The choice maximizes `x ↦ y x - h x` over the strategy set. -/
  le_choice : ∀ y, ∀ x ∈ K, y x - regularizer x ≤ y (choice y) - regularizer (choice y)

namespace MirrorMapOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} (M : MirrorMapOn E K)

/-- The convex conjugate `h* y = y (Q y) - h (Q y) = sup_{x ∈ K} (y x - h x)`. -/
def conjugate (y : StrongDual ℝ E) : ℝ :=
  y (M.choice y) - M.regularizer (M.choice y)

/-- **Fenchel's inequality** `y x ≤ h x + h* y` on the strategy set. -/
theorem apply_le_regularizer_add_conjugate {x : E} (hx : x ∈ K) (y : StrongDual ℝ E) :
    y x ≤ M.regularizer x + M.conjugate y := by
  have := M.le_choice y x hx
  rw [conjugate]
  linarith

/-- The *Fenchel coupling* `F(p, y) = h p + h* y - y p` ([mertikopoulos2018], Definition 4.2,
arXiv v2 numbering). -/
def fenchelCoupling (p : E) (y : StrongDual ℝ E) : ℝ :=
  M.regularizer p + M.conjugate y - y p

theorem fenchelCoupling_nonneg {p : E} (hp : p ∈ K) (y : StrongDual ℝ E) :
    0 ≤ M.fenchelCoupling p y := by
  have := M.apply_le_regularizer_add_conjugate hp y
  rw [fenchelCoupling]
  linarith

@[simp]
theorem fenchelCoupling_choice (y : StrongDual ℝ E) : M.fenchelCoupling (M.choice y) y = 0 := by
  simp [fenchelCoupling, conjugate]

/-- The choice problem has a *unique* maximizer over `K`: if `x ∈ K` and `y x - h x = h* y`, then
`x = Q y`. -/
def IsStrict : Prop :=
  ∀ y, ∀ x ∈ K, y x - M.regularizer x = M.conjugate y → x = M.choice y

/-- For a strict mirror map, the Fenchel coupling vanishes on `K` exactly at the choice. -/
theorem fenchelCoupling_eq_zero_iff (hM : M.IsStrict) {p : E} (hp : p ∈ K)
    {y : StrongDual ℝ E} : M.fenchelCoupling p y = 0 ↔ p = M.choice y := by
  refine ⟨fun h ↦ hM y p hp ?_, fun h ↦ h ▸ M.fenchelCoupling_choice y⟩
  rw [fenchelCoupling] at h
  linarith

/-- The convex conjugate is differentiable with gradient the choice map:
`D h* (y) = (v ↦ v (Q y))`. For a strongly convex regularizer this is Danskin's theorem. -/
def HasConjugateGradient : Prop :=
  ∀ y, HasFDerivAt M.conjugate (ContinuousLinearMap.apply ℝ ℝ (M.choice y)) y

/-- Along a score path differentiable within a set `S ⊆ ℝ`, the Fenchel coupling to a fixed `p`
changes at rate `y' (Q y - p)`. -/
@[main_result, folklore]
theorem hasDerivWithinAt_fenchelCoupling (hM : M.HasConjugateGradient) (p : E)
    {y : ℝ → StrongDual ℝ E} {y' : StrongDual ℝ E} {S : Set ℝ} {t : ℝ}
    (hy : HasDerivWithinAt y y' S t) :
    HasDerivWithinAt (fun s ↦ M.fenchelCoupling p (y s)) (y' (M.choice (y t) - p)) S t := by
  have h1 : HasDerivWithinAt (fun s ↦ M.conjugate (y s)) (y' (M.choice (y t))) S t :=
    (hM (y t)).comp_hasDerivWithinAt t hy
  have h2 : HasDerivWithinAt (fun s ↦ y s p) (y' p) S t :=
    (ContinuousLinearMap.apply ℝ ℝ p).hasFDerivAt.comp_hasDerivWithinAt t hy
  exact (HasDerivWithinAt.sub (h1.const_add (M.regularizer p)) h2).congr_deriv (by rw [map_sub])

/-- Along a differentiable score path, the Fenchel coupling to a fixed `p` changes at rate
`y' (Q y - p)`. -/
theorem hasDerivAt_fenchelCoupling (hM : M.HasConjugateGradient) (p : E)
    {y : ℝ → StrongDual ℝ E} {y' : StrongDual ℝ E} {t : ℝ} (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ M.fenchelCoupling p (y s)) (y' (M.choice (y t) - p)) t := by
  rw [← hasDerivWithinAt_univ] at hy ⊢
  exact M.hasDerivWithinAt_fenchelCoupling hM p hy

/-! ### The Euclidean mirror map -/

section Euclidean

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The Riesz map `StrongDual ℝ H → H`, as a continuous linear map. -/
noncomputable def rieszMap : StrongDual ℝ H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := (InnerProductSpace.toDual ℝ H).symm
      map_add' := map_add _
      map_smul' := fun c y ↦ by simp }
    1 (fun y ↦ by simp)

variable {H}

theorem rieszMap_apply (y : StrongDual ℝ H) :
    rieszMap H y = (InnerProductSpace.toDual ℝ H).symm y := rfl

theorem inner_rieszMap (y : StrongDual ℝ H) (x : H) : ⟪rieszMap H y, x⟫_ℝ = y x :=
  InnerProductSpace.toDual_symm_apply

variable (H)

/-- The *Euclidean mirror map* `h x = ‖x‖² / 2` on a Hilbert space, unconstrained (`K = univ`);
its choice map is the Riesz map. -/
noncomputable def euclidean : MirrorMapOn H Set.univ where
  regularizer x := ‖x‖ ^ 2 / 2
  choice := rieszMap H
  choice_mem _ := Set.mem_univ _
  le_choice y x _ := by
    rw [← inner_rieszMap y x, ← inner_rieszMap y (rieszMap H y), real_inner_self_eq_norm_sq]
    have h := norm_sub_sq_real (rieszMap H y) x
    nlinarith [sq_nonneg ‖rieszMap H y - x‖]

variable {H}

theorem euclidean_conjugate (y : StrongDual ℝ H) :
    (euclidean H).conjugate y = ‖rieszMap H y‖ ^ 2 / 2 := by
  simp only [conjugate, euclidean]
  rw [← inner_rieszMap y (rieszMap H y), real_inner_self_eq_norm_sq]
  ring

/-- The Fenchel coupling of the Euclidean mirror map is half the squared distance to the choice:
`F(p, y) = ‖Q y - p‖² / 2`. -/
theorem euclidean_fenchelCoupling (p : H) (y : StrongDual ℝ H) :
    (euclidean H).fenchelCoupling p y = ‖rieszMap H y - p‖ ^ 2 / 2 := by
  rw [fenchelCoupling, euclidean_conjugate, norm_sub_sq_real, inner_rieszMap]
  simp only [euclidean]
  ring

/-- The Euclidean mirror map is strict. -/
theorem euclidean_isStrict : (euclidean H).IsStrict := by
  intro y x _ h
  have h0 : (euclidean H).fenchelCoupling x y = 0 := by
    rw [fenchelCoupling]
    linarith
  rw [euclidean_fenchelCoupling] at h0
  have : ‖rieszMap H y - x‖ = 0 := by nlinarith [norm_nonneg (rieszMap H y - x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp this)).symm

/-- The conjugate of the Euclidean regularizer is differentiable with gradient the Riesz map. -/
theorem euclidean_hasConjugateGradient : (euclidean H).HasConjugateGradient := by
  intro y
  have h := HasFDerivAt.const_mul ((rieszMap H).hasFDerivAt (x := y)).norm_sq (1 / 2 : ℝ)
  have hfun : (euclidean H).conjugate = fun y ↦ 1 / 2 * ‖rieszMap H y‖ ^ 2 :=
    funext fun y ↦ by rw [euclidean_conjugate]; ring
  rw [hfun]
  convert h using 1
  ext v
  simp only [ContinuousLinearMap.apply_apply, smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  simp only [euclidean]
  rw [real_inner_comm, inner_rieszMap]
  simp

end Euclidean

end MirrorMapOn

end OptimizationDynamics
