/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Equilibrium
public import OptimizationDynamics.Geometry.Bregman
import OptimizationDynamics.Meta.Provenance

/-!
# Variational stability

For an operator `F : E → StrongDual ℝ E` (the game operator of a game with losses) and a set `s`,
a point `z ∈ s` solves the Minty variational inequality (`IsMintySolution F s z`) if
`0 ≤ F x (x - z)` for all `x ∈ s`, and is a *strict* Minty solution (`IsStrictMintySolution`) if
moreover equality holds only at `x = z`. The strict notion is the global *variational stability*
of [mertikopoulos2018], Definition 2.3, whose definition already includes the strictness; in this
library uses `IsMintySolution` for the non-strict inequality and `IsStrictMintySolution` for the
strict one. Both appear in the `minty` problem class. Such states are the natural
targets of mirror-type learning dynamics: the *dissipation* `F x (x - z)` is the rate at which the
Fenchel coupling to `z` decreases along the mirror flow (see
`OptimizationDynamics.Dynamics.MirrorFlow.Basic`).

## Main definitions

* `IsStrictMintySolution F s z`: `z ∈ s` and `0 < F x (x - z)` for every `x ∈ s` with `x ≠ z`.
* `IsRelativelyStronglyMonotoneAt μ ψ F s z`: `μ D_ψ(z, x) ≤ (F x - F z) (x - z)` for `x ∈ s`, the
  Bregman analogue of strong monotonicity at `z`.

## Main results

* `IsStrictMintySolution.eq_of_isVISolution`: a strictly variationally stable state is the only
  solution of the variational inequality.
* `IsVISolution.eq_of_isStronglyMonotoneOn`: uniqueness of solutions for strongly monotone
  operators.
* `Game.isNashEquilibrium_of_isMintySolution`: in a game with convex losses and a hemicontinuous
  game operator, variationally stable states are Nash equilibria.
* `Game.isNashEquilibrium_iff_eq_of_isStrictMintySolution`: a strictly variationally stable state
  is the unique Nash equilibrium ([mertikopoulos2018], Proposition 2.5).

## References

* [mertikopoulos2018]
* [rosen1965] for uniqueness of equilibria in strictly monotone games.
-/

@[expose] public section

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → StrongDual ℝ E}
  {s : Set E} {x z : E} {μ : ℝ}

/-- `z` is *strictly variationally stable* for `F` on `s` (a *strict Minty solution*): `z ∈ s`
and `0 < F x (x - z)` for every `x ∈ s` other than `z`. For the game operator of a game with losses
this is the global variational stability of [mertikopoulos2018], Definition 2.3, stated for losses
instead of payoffs. -/
def IsStrictMintySolution (F : E → StrongDual ℝ E) (s : Set E) (z : E) : Prop :=
  z ∈ s ∧ ∀ ⦃x⦄, x ∈ s → x ≠ z → 0 < F x (x - z)

theorem IsStrictMintySolution.mem (h : IsStrictMintySolution F s z) : z ∈ s := h.1

/-- A strict Minty solution is a Minty solution. -/
theorem IsStrictMintySolution.isMintySolution (h : IsStrictMintySolution F s z) :
    IsMintySolution F s z := by
  refine ⟨h.1, fun x hx ↦ ?_⟩
  by_cases hxz : x = z
  · simp [hxz]
  · exact (h.2 hx hxz).le

/-- At a strict Minty solution, the dissipation `F x (x - z)` vanishes only at `x = z`. -/
theorem IsStrictMintySolution.eq_of_apply_eq_zero (h : IsStrictMintySolution F s z) (hx : x ∈ s)
    (h0 : F x (x - z) = 0) : x = z := by
  by_contra hxz
  exact (h.2 hx hxz).ne' h0

/-- **A strictly variationally stable state is the only solution of the variational
inequality.** -/
theorem IsStrictMintySolution.eq_of_isVISolution (h : IsStrictMintySolution F s z)
    (hx : IsVISolution F s x) : x = z := by
  refine h.eq_of_apply_eq_zero hx.1 (le_antisymm ?_ ((h.isMintySolution).2 hx.1))
  have := hx.2 h.1
  rw [← neg_sub, map_neg] at this
  linarith

/-- A strict Minty solution of a hemicontinuous operator on a convex set solves the variational
inequality. -/
theorem IsStrictMintySolution.isVISolution (h : IsStrictMintySolution F s z) (hs : Convex ℝ s)
    (hF : IsHemicontinuousOn F s) : IsVISolution F s z :=
  h.isMintySolution.isVISolution hs hF

/-- **Uniqueness of solutions for strongly monotone operators.** If `F` is `μ`-strongly monotone
on `s` with `μ > 0`, the variational inequality has at most one solution. -/
@[main_result, folklore]
theorem VI.IsVISolution.eq_of_isStronglyMonotoneOn (hμ : 0 < μ) (hF : IsStronglyMonotoneOn μ F s)
    (hx : IsVISolution F s x) (hz : IsVISolution F s z) : x = z := by
  have h1 := hx.2 hz.1
  have h2 := hz.2 hx.1
  have hm := hF hx.1 hz.1
  rw [← neg_sub, map_neg] at h1
  simp only [sub_apply] at hm
  have hle : μ * ‖x - z‖ ^ 2 ≤ 0 := by linarith
  have : ‖x - z‖ ^ 2 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    linarith [mul_pos hμ hpos]
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
    (le_antisymm this (sq_nonneg _))))

/-- A `μ`-strongly monotone operator, `μ > 0`, with a solution of the variational inequality has a
strict Minty solution there (compare [rosen1965] and [mertikopoulos2018], Corollary 2.4, for
strictly monotone games). -/
theorem VI.IsVISolution.isStrictMintySolution_of_isStronglyMonotoneOn (hμ : 0 < μ)
    (hF : IsStronglyMonotoneOn μ F s) (hz : IsVISolution F s z) : IsStrictMintySolution F s z := by
  refine ⟨hz.1, fun x hx hxz ↦ ?_⟩
  have hm := hF hx hz.1
  have hv := hz.2 hx
  simp only [sub_apply] at hm
  have hpos : 0 < μ * ‖x - z‖ ^ 2 := mul_pos hμ (by
    have : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
    positivity)
  linarith

/-- `F` is *`μ`-strongly monotone relative to the Bregman regularizer `ψ`* at `z` on `s`:
`μ D_ψ(z, x) ≤ (F x - F z) (x - z)` for all `x ∈ s`. -/
def IsRelativelyStronglyMonotoneAt (μ : ℝ) (ψ : BregmanRegularizer E) (F : E → StrongDual ℝ E)
    (s : Set E) (z : E) : Prop :=
  ∀ ⦃x⦄, x ∈ s → μ * ψ.divergence z x ≤ (F x - F z) (x - z)

/-- At a solution of the variational inequality, relative strong monotonicity bounds the Bregman
divergence by the dissipation: `μ D_ψ(z, x) ≤ F x (x - z)`. -/
theorem IsRelativelyStronglyMonotoneAt.mul_divergence_le {ψ : BregmanRegularizer E}
    (h : IsRelativelyStronglyMonotoneAt μ ψ F s z) (hz : IsVISolution F s z) (hx : x ∈ s) :
    μ * ψ.divergence z x ≤ F x (x - z) := by
  have h1 := h hx
  have h2 := hz.2 hx
  simp only [sub_apply] at h1
  linarith

/-- With `μ > 0`, a solution of the variational inequality at which `F` is relatively strongly
monotone is a strict Minty solution, provided the divergence separates points. -/
theorem IsRelativelyStronglyMonotoneAt.isStrictMintySolution {ψ : BregmanRegularizer E}
    (h : IsRelativelyStronglyMonotoneAt μ ψ F s z) (hμ : 0 < μ) (hz : IsVISolution F s z)
    (hψ : ∀ ⦃x⦄, x ∈ s → x ≠ z → 0 < ψ.divergence z x) : IsStrictMintySolution F s z :=
  ⟨hz.1, fun _ hx hxz ↦ (mul_pos hμ (hψ hx hxz)).trans_le (h.mul_divergence_le hz hx)⟩

/-! ### Variational stability in games -/

namespace Game

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] {G : Game ι E} {x z : ∀ i, E i}

/-- **Variationally stable states are Nash equilibria.** In a game with convex strategy sets whose
losses are convex in the own strategy and differentiable at `z`, and whose game operator is
hemicontinuous on the feasible profiles, a Minty solution of the game operator is a Nash
equilibrium. -/
theorem isNashEquilibrium_of_isMintySolution (hconv : ∀ i, Convex ℝ (G.strategies i))
    (hloss : ∀ i, ConvexOn ℝ (G.strategies i) (fun y ↦ G.loss i (deviate z i y)))
    (hdiff : ∀ i, DifferentiableAt ℝ (fun y ↦ G.loss i (deviate z i y)) (z i))
    (hF : IsHemicontinuousOn G.operator G.profiles) (h : IsMintySolution G.operator G.profiles z) :
    G.IsNashEquilibrium z :=
  (isNashEquilibrium_iff_isVISolution hconv hloss hdiff).mpr
    (h.isVISolution (convex_pi fun i _ ↦ hconv i) hF)

/-- **A strictly variationally stable state is the unique Nash equilibrium**
([mertikopoulos2018], Proposition 2.5(b)). In a game with convex strategy sets whose losses are
convex and differentiable in the own strategy and whose game operator is hemicontinuous on the
feasible profiles, if `z` is strictly variationally stable then the Nash equilibria are exactly
`z`. It differs from the source only in being stated for losses and in making the regularity
assumptions explicit. -/
@[main_result, cite mertikopoulos2018 "Proposition 2.5(b) (arXiv v2)" (relation := adapted)]
theorem isNashEquilibrium_iff_eq_of_isStrictMintySolution (hconv : ∀ i, Convex ℝ (G.strategies i))
    (hloss : ∀ x, ∀ i, ConvexOn ℝ (G.strategies i) (fun y ↦ G.loss i (deviate x i y)))
    (hdiff : ∀ x, ∀ i, DifferentiableAt ℝ (fun y ↦ G.loss i (deviate x i y)) (x i))
    (hF : IsHemicontinuousOn G.operator G.profiles)
    (h : IsStrictMintySolution G.operator G.profiles z) :
    G.IsNashEquilibrium x ↔ x = z := by
  refine ⟨fun hx ↦ h.eq_of_isVISolution (hx.isVISolution hconv (hdiff x)), ?_⟩
  rintro rfl
  exact isNashEquilibrium_of_isMintySolution hconv (hloss x) (hdiff x) hF h.isMintySolution

end Game

namespace IsVISolution
export VI.IsVISolution (eq_of_isStronglyMonotoneOn
  isStrictMintySolution_of_isStronglyMonotoneOn)
end IsVISolution

end OptimizationDynamics
