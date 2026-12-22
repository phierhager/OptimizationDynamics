/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Equilibrium
public import Mathlib.Order.SaddlePoint
public import Mathlib.Analysis.Convex.Quasiconvex
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Topology.Sion

/-!
# Two-player zero-sum games

In a two-player zero-sum game the first player chooses `x ∈ U` and *minimizes* `f x y`, the
second player chooses `y ∈ V` and *maximizes* it (that is, minimizes `-f x y`). Nash equilibria
are the saddle points of `f` (mathlib's `IsSaddlePointOn U V f x y`: `f x v ≤ f u y` for all
`u ∈ U`, `v ∈ V`), and the quality of a candidate pair is measured by its *duality gap*
`sup_{v ∈ V} f x v - inf_{u ∈ U} f u y`.

## Main definitions

* `Game.zeroSum U V f`: the zero-sum game as a two-player `Game` with losses `f` and `-f`.
* `Game.zeroSumProfile x y`: the profile of the pair `(x, y)`.
* `Game.DualityGapLE U V f x y r`: the duality gap of `(x, y)` is at most `r`, i.e.
  `f x v - f u y ≤ r` for all `u ∈ U`, `v ∈ V`.
* `Game.dualityGap U V f x y`: the duality gap `sSup (f x '' V) - sInf ((f · y) '' U)`.
* `Game.saddleOperator f`: the operator `(x, y) ↦ (∂ₓ f, -∂_y f)` of a smooth zero-sum game on
  `E × F`.

## Main results

* `Game.isNashEquilibrium_zeroSum_iff`: Nash equilibria are saddle points.
* `Game.isSaddlePointOn_iff_dualityGapLE_zero`, `Game.DualityGapLE.isApproxNashEquilibrium`:
  gap bounds certify approximate equilibria.
* `Game.ergodic_duality_gap_le_of_saddle_residuals`: for convex-concave `f`, a bound `C` on
  cumulative saddle residuals `∑_{t < T} (f (x t) v - f u (y t))` bounds the gap of the averaged
  iterates by `C / T`. This is how regret bounds of learning dynamics become equilibrium
  guarantees.
* `Game.exists_isNashEquilibrium_zeroSum`: the minimax theorem ([vonneumann1928], [sion1958]) —
  continuous-enough quasi-convex-concave zero-sum games on compact convex sets have equilibria.
* `Game.isMonotoneOn_saddleOperator` and `Game.isSaddlePointOn_iff_isVISolution`: for a smooth
  convex-concave `f` the saddle operator is monotone and its variational inequality characterizes
  the saddle points.

## References

* [vonneumann1928] for finite games and [sion1958], Theorem 3.4, for the general minimax theorem.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.Game

universe u

/-! ### Duality gap -/

section DualityGap

variable {X Y : Type*}

/-- The *duality gap* of `(x, y)` over `U × V` is at most `r`: `f x v - f u y ≤ r` for all
`u ∈ U` and `v ∈ V`. -/
def DualityGapLE (U : Set X) (V : Set Y) (f : X → Y → ℝ) (x : X) (y : Y) (r : ℝ) : Prop :=
  ∀ ⦃u⦄, u ∈ U → ∀ ⦃v⦄, v ∈ V → f x v - f u y ≤ r

/-- The *duality gap* `sup_{v ∈ V} f x v - inf_{u ∈ U} f u y` of `(x, y)`, with mathlib's
conventions for `sSup` and `sInf` of unbounded or empty sets of reals. -/
noncomputable def dualityGap (U : Set X) (V : Set Y) (f : X → Y → ℝ) (x : X) (y : Y) : ℝ :=
  sSup ((f x ·) '' V) - sInf ((f · y) '' U)

variable {U : Set X} {V : Set Y} {f : X → Y → ℝ} {x : X} {y : Y} {r : ℝ}

theorem DualityGapLE.mono (h : DualityGapLE U V f x y r) {r' : ℝ} (hr : r ≤ r') :
    DualityGapLE U V f x y r' :=
  fun _ hu _ hv ↦ (h hu hv).trans hr

/-- A pair is a saddle point if and only if its duality gap is at most `0`. -/
theorem isSaddlePointOn_iff_dualityGapLE_zero :
    IsSaddlePointOn U V f x y ↔ DualityGapLE U V f x y 0 := by
  simp only [IsSaddlePointOn, DualityGapLE, sub_nonpos]

/-- The duality gap is nonnegative at a pair in `U × V`. -/
theorem DualityGapLE.nonneg (h : DualityGapLE U V f x y r) (hx : x ∈ U) (hy : y ∈ V) : 0 ≤ r := by
  simpa using h hx hy

/-- A gap bound bounds the real-valued duality gap, for nonempty `U` and `V`. -/
theorem DualityGapLE.dualityGap_le (h : DualityGapLE U V f x y r) (hU : U.Nonempty)
    (hV : V.Nonempty) : dualityGap U V f x y ≤ r := by
  obtain ⟨u₀, hu₀⟩ := hU
  have hsup : sSup ((f x ·) '' V) ≤ r + f u₀ y :=
    csSup_le (hV.image _) (by rintro _ ⟨v, hv, rfl⟩; linarith [h hu₀ hv])
  have hinf : sSup ((f x ·) '' V) - r ≤ sInf ((f · y) '' U) :=
    le_csInf ⟨_, u₀, hu₀, rfl⟩ (by
      rintro _ ⟨u, hu, rfl⟩
      have : sSup ((f x ·) '' V) ≤ r + f u y :=
        csSup_le (hV.image _) (by rintro _ ⟨v, hv, rfl⟩; linarith [h hu hv])
      linarith)
  rw [dualityGap]
  linarith [hsup]

/-- Conversely, if the values are bounded, the real-valued duality gap is a gap bound. -/
theorem dualityGapLE_dualityGap (hV : BddAbove ((f x ·) '' V)) (hU : BddBelow ((f · y) '' U)) :
    DualityGapLE U V f x y (dualityGap U V f x y) := by
  intro u hu v hv
  have h1 : f x v ≤ sSup ((f x ·) '' V) := le_csSup hV ⟨v, hv, rfl⟩
  have h2 : sInf ((f · y) '' U) ≤ f u y := csInf_le hU ⟨u, hu, rfl⟩
  rw [dualityGap]
  linarith

end DualityGap

/-! ### Zero-sum games as games -/

section Game

variable {X Y : Type u}

/-- The *two-player zero-sum game* in which player `0` chooses `x ∈ U` and minimizes `f x y`, and
player `1` chooses `y ∈ V` and minimizes `-f x y`. -/
def zeroSum (U : Set X) (V : Set Y) (f : X → Y → ℝ) : Game (Fin 2) ![X, Y] where
  strategies := Fin.cons U (Fin.cons V finZeroElim)
  loss i p := ![f (p 0) (p 1), -f (p 0) (p 1)] i

/-- The strategy profile of the pair `(x, y)`. -/
def zeroSumProfile (x : X) (y : Y) : ∀ i : Fin 2, ![X, Y] i :=
  Fin.cons x (Fin.cons y finZeroElim)

@[simp] theorem zeroSumProfile_zero (x : X) (y : Y) : zeroSumProfile x y 0 = x := rfl

@[simp] theorem zeroSumProfile_one (x : X) (y : Y) : zeroSumProfile x y 1 = y := rfl

theorem eq_zeroSumProfile (p : ∀ i : Fin 2, ![X, Y] i) : p = zeroSumProfile (p 0) (p 1) := by
  funext i
  fin_cases i <;> rfl

@[simp]
theorem deviate_zeroSumProfile_zero (x : X) (x' : ![X, Y] 0) (y : Y) :
    deviate (zeroSumProfile x y) 0 x' = zeroSumProfile (X := X) x' y := by
  funext i
  fin_cases i <;> rfl

@[simp]
theorem deviate_zeroSumProfile_one (x : X) (y : Y) (y' : ![X, Y] 1) :
    deviate (zeroSumProfile x y) 1 y' = zeroSumProfile (Y := Y) x y' := by
  funext i
  fin_cases i <;> rfl

variable {U : Set X} {V : Set Y} {f : X → Y → ℝ} {x : X} {y : Y} {r ε : ℝ}

@[simp] theorem zeroSum_strategies_zero : (zeroSum U V f).strategies 0 = U := rfl

@[simp] theorem zeroSum_strategies_one : (zeroSum U V f).strategies 1 = V := rfl

@[simp]
theorem zeroSum_loss_zero (p : ∀ i : Fin 2, ![X, Y] i) : (zeroSum U V f).loss 0 p = f (p 0) (p 1) :=
  rfl

@[simp]
theorem zeroSum_loss_one (p : ∀ i : Fin 2, ![X, Y] i) :
    (zeroSum U V f).loss 1 p = -f (p 0) (p 1) :=
  rfl

theorem zeroSumProfile_mem_profiles :
    zeroSumProfile x y ∈ (zeroSum U V f).profiles ↔ x ∈ U ∧ y ∈ V := by
  rw [mem_profiles, Fin.forall_fin_two]
  exact Iff.rfl

/-- **Nash equilibria of zero-sum games are saddle points.** -/
@[main_result, folklore]
theorem isNashEquilibrium_zeroSum_iff :
    (zeroSum U V f).IsNashEquilibrium (zeroSumProfile x y) ↔
      x ∈ U ∧ y ∈ V ∧ IsSaddlePointOn U V f x y := by
  rw [IsNashEquilibrium, zeroSumProfile_mem_profiles, Fin.forall_fin_two, and_assoc]
  refine and_congr_right fun hx ↦ and_congr_right fun hy ↦ ?_
  simp only [deviate_zeroSumProfile_zero, deviate_zeroSumProfile_one]
  simp only [zeroSum_strategies_zero, zeroSum_strategies_one, zeroSum_loss_zero,
    zeroSum_loss_one, zeroSumProfile_zero, zeroSumProfile_one, neg_le_neg_iff]
  refine ⟨fun h u hu v hv ↦ (h.2 v hv).trans (h.1 u hu), fun h ↦ ⟨fun u hu ↦ h u hu y hy,
    fun v hv ↦ h x hx v hv⟩⟩

/-- A duality gap of at most `r` certifies an `r`-Nash equilibrium of the zero-sum game. -/
theorem DualityGapLE.isApproxNashEquilibrium (h : DualityGapLE U V f x y r) (hx : x ∈ U)
    (hy : y ∈ V) : (zeroSum U V f).IsApproxNashEquilibrium r (zeroSumProfile x y) := by
  refine ⟨zeroSumProfile_mem_profiles.mpr ⟨hx, hy⟩, Fin.forall_fin_two.mpr ⟨fun u hu ↦ ?_,
    fun v hv ↦ ?_⟩⟩
  · have := h hu hy
    change f x y ≤ f u y + r
    linarith
  · have := h hx hv
    change -f x y ≤ -f x v + r
    linarith

/-- An `ε`-Nash equilibrium of the zero-sum game has duality gap at most `2 ε`. -/
theorem IsApproxNashEquilibrium.dualityGapLE
    (h : (zeroSum U V f).IsApproxNashEquilibrium ε (zeroSumProfile x y)) :
    DualityGapLE U V f x y (2 * ε) := by
  intro u hu v hv
  have h0 : f x y ≤ f u y + ε := h.2 0 u hu
  have h1 : -f x y ≤ -f x v + ε := h.2 1 v hv
  linarith

/-! ### The minimax theorem -/

/-- **Minimax theorem** ([sion1958], Theorem 3.4).
A zero-sum game on nonempty compact convex strategy sets of topological vector
spaces whose payoff is lower semicontinuous and quasiconvex in `x` and upper semicontinuous and
quasiconcave in `y` has a Nash equilibrium. This is mathlib's `Sion.exists_isSaddlePointOn`,
phrased for games. It differs from [sion1958], Theorem 3.4, which proves
`sup inf f = inf sup f` (with the maximizing player as the first argument), in concluding that a
saddle point exists, which follows from the equality of the minimax values because the extrema
are attained on compact sets. -/
@[main_result, cite sion1958 "Theorem 3.4" (relation := adapted)]
theorem exists_isNashEquilibrium_zeroSum {E F : Type u} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [TopologicalSpace F]
    [AddCommGroup F] [Module ℝ F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {U : Set E} {V : Set F} {f : E → F → ℝ} (hU : U.Nonempty) (hUc : Convex ℝ U)
    (hUk : IsCompact U) (hV : V.Nonempty) (hVc : Convex ℝ V) (hVk : IsCompact V)
    (hfx : ∀ v ∈ V, LowerSemicontinuousOn (fun u ↦ f u v) U)
    (hfx' : ∀ v ∈ V, QuasiconvexOn ℝ U fun u ↦ f u v)
    (hfy : ∀ u ∈ U, UpperSemicontinuousOn (fun v ↦ f u v) V)
    (hfy' : ∀ u ∈ U, QuasiconcaveOn ℝ V fun v ↦ f u v) :
    ∃ x y, (zeroSum U V f).IsNashEquilibrium (zeroSumProfile x y) := by
  obtain ⟨x, hx, y, hy, h⟩ :=
    Sion.exists_isSaddlePointOn hU hUc hUk hfx hfx' hVc hV hVk hfy hfy'
  exact ⟨x, y, isNashEquilibrium_zeroSum_iff.mpr ⟨hx, hy, h⟩⟩

end Game

/-! ### Averaged iterates of convex-concave games -/

section Average

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {U : Set E} {V : Set F} {f : E → F → ℝ}

/-- **Saddle residuals of the averaged iterates.** If `f` is convex in its first and concave in
its second argument, then for iterates `x t ∈ U`, `y t ∈ V` and a comparator `(u, v) ∈ U × V` the
saddle residual of the averages is at most the average saddle residual:
`f x̄ v - f u ȳ ≤ T⁻¹ ∑_{t < T} (f (x t) v - f u (y t))`, with
`x̄ = T⁻¹ ∑_{t < T} x t` and `ȳ = T⁻¹ ∑_{t < T} y t`. -/
theorem sub_le_average_of_convexOn_concaveOn
    (hfx : ∀ v ∈ V, ConvexOn ℝ U fun u ↦ f u v) (hfy : ∀ u ∈ U, ConcaveOn ℝ V fun v ↦ f u v)
    {x : ℕ → E} {y : ℕ → F} (hx : ∀ t, x t ∈ U) (hy : ∀ t, y t ∈ V) {T : ℕ} (hT : 0 < T)
    {u : E} (hu : u ∈ U) {v : F} (hv : v ∈ V) :
    f ((T : ℝ)⁻¹ • ∑ t ∈ range T, x t) v - f u ((T : ℝ)⁻¹ • ∑ t ∈ range T, y t) ≤
      (T : ℝ)⁻¹ * ∑ t ∈ range T, (f (x t) v - f u (y t)) := by
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hw : ∑ _t ∈ range T, (T : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_range, nsmul_eq_mul]
    field_simp
  have h1 := (hfx v hv).map_sum_le (t := range T) (w := fun _ ↦ (T : ℝ)⁻¹) (p := x)
    (fun _ _ ↦ by positivity) hw (fun t _ ↦ hx t)
  have h2 := (hfy u hu).le_map_sum (t := range T) (w := fun _ ↦ (T : ℝ)⁻¹) (p := y)
    (fun _ _ ↦ by positivity) hw (fun t _ ↦ hy t)
  simp only [smul_eq_mul, ← smul_sum, ← mul_sum] at h1 h2
  rw [sum_sub_distrib, mul_sub]
  linarith

/-- **From cumulative saddle residuals to the duality gap.** If `f` is convex-concave, the
iterates stay in `U × V`, and the cumulative saddle residuals against every comparator in `U × V`
are at most `C`, then the averaged iterates have duality gap at most `C / T`. Regret bounds of
learning dynamics in zero-sum games yield equilibrium guarantees this way. -/
@[main_result, folklore]
theorem ergodic_duality_gap_le_of_saddle_residuals
    (hfx : ∀ v ∈ V, ConvexOn ℝ U fun u ↦ f u v) (hfy : ∀ u ∈ U, ConcaveOn ℝ V fun v ↦ f u v)
    {x : ℕ → E} {y : ℕ → F} (hx : ∀ t, x t ∈ U) (hy : ∀ t, y t ∈ V) {T : ℕ} (hT : 0 < T)
    {C : ℝ} (hC : ∀ u ∈ U, ∀ v ∈ V, ∑ t ∈ range T, (f (x t) v - f u (y t)) ≤ C) :
    DualityGapLE U V f ((T : ℝ)⁻¹ • ∑ t ∈ range T, x t) ((T : ℝ)⁻¹ • ∑ t ∈ range T, y t)
      (C / T) := by
  intro u hu v hv
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  refine (sub_le_average_of_convexOn_concaveOn hfx hfy hx hy hT hu hv).trans ?_
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (hC u hu v hv) hT'.le

/-- The averaged iterates stay in convex strategy sets. -/
theorem average_mem_of_convex (hU : Convex ℝ U) {x : ℕ → E} (hx : ∀ t, x t ∈ U) {T : ℕ}
    (hT : 0 < T) : (T : ℝ)⁻¹ • ∑ t ∈ range T, x t ∈ U := by
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [smul_sum]
  refine hU.sum_mem (fun _ _ ↦ by positivity) ?_ fun t _ ↦ hx t
  rw [sum_const, card_range, nsmul_eq_mul]
  field_simp

end Average

/-! ### Smooth convex-concave games and their operator -/

section Smooth

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {U : Set E} {V : Set F} {f : E → F → ℝ} {x : E} {y : F}

/-- The *saddle operator* of `f` on `E × F`: `(x, y) ↦ (∂ₓ f (x, y), -∂_y f (x, y))`, paired with
directions `(u, v)` as `∂ₓ f (x, y) u - ∂_y f (x, y) v`. It is the game operator of the
zero-sum game in which the first player minimizes and the second maximizes `f`. -/
noncomputable def saddleOperator (f : E → F → ℝ) (z : E × F) : StrongDual ℝ (E × F) :=
  (fderiv ℝ (fun u ↦ f u z.2) z.1).comp (ContinuousLinearMap.fst ℝ E F) -
    (fderiv ℝ (fun v ↦ f z.1 v) z.2).comp (ContinuousLinearMap.snd ℝ E F)

theorem saddleOperator_apply (z w : E × F) :
    saddleOperator f z w =
      fderiv ℝ (fun u ↦ f u z.2) z.1 w.1 - fderiv ℝ (fun v ↦ f z.1 v) z.2 w.2 := rfl

/-- **The saddle operator of a convex-concave function is monotone.** -/
@[main_result, folklore]
theorem isMonotoneOn_saddleOperator (hfx : ∀ v ∈ V, ConvexOn ℝ U fun u ↦ f u v)
    (hfy : ∀ u ∈ U, ConcaveOn ℝ V fun v ↦ f u v)
    (hdx : ∀ u ∈ U, ∀ v ∈ V, DifferentiableAt ℝ (fun u' ↦ f u' v) u)
    (hdy : ∀ u ∈ U, ∀ v ∈ V, DifferentiableAt ℝ (fun v' ↦ f u v') v) :
    IsMonotoneOn (saddleOperator f) (U ×ˢ V) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨x', y'⟩ ⟨hx', hy'⟩
  dsimp only at hx hy hx' hy' ⊢
  simp only [sub_apply, saddleOperator_apply, Prod.fst_sub, Prod.snd_sub]
  have a1 := (hfx y hy).fderiv_apply_sub_le hx hx' (hdx x hx y hy).hasFDerivAt
  have a2 := (hfx y' hy').fderiv_apply_sub_le hx' hx (hdx x' hx' y' hy').hasFDerivAt
  have b1 := (hfy x hx).neg.fderiv_apply_sub_le hy hy' (hdy x hx y hy).hasFDerivAt.neg
  have b2 := (hfy x' hx').neg.fderiv_apply_sub_le hy' hy (hdy x' hx' y' hy').hasFDerivAt.neg
  simp only [neg_apply] at b1 b2
  rw [← neg_sub x x', map_neg] at a1
  rw [← neg_sub y y', map_neg] at b1
  simp only [Pi.neg_apply] at b1 b2
  linarith

/-- **Saddle points solve the variational inequality of the saddle operator.** For `f` convex in
`x` and concave in `y` on convex sets, and differentiable at `(x, y)` in each argument, `(x, y)`
is a saddle point if and only if it solves the variational inequality of the saddle operator on
`U × V`. -/
@[main_result, folklore]
theorem isSaddlePointOn_iff_isVISolution (hfx : ConvexOn ℝ U fun u ↦ f u y)
    (hfy : ConcaveOn ℝ V fun v ↦ f x v) (hx : x ∈ U)
    (hy : y ∈ V) (hdx : DifferentiableAt ℝ (fun u ↦ f u y) x)
    (hdy : DifferentiableAt ℝ (fun v ↦ f x v) y) :
    IsSaddlePointOn U V f x y ↔ IsVISolution (saddleOperator f) (U ×ˢ V) (x, y) := by
  refine ⟨fun h ↦ ⟨⟨hx, hy⟩, ?_⟩, fun h u hu v hv ↦ ?_⟩
  · rintro ⟨u, v⟩ ⟨hu, hv⟩
    have hmin : IsMinOn (fun u ↦ f u y) U x := fun u hu ↦ h u hu y hy
    have hmax : IsMinOn (-fun v ↦ f x v) V y := fun v hv ↦ by
      simpa using h x hx v hv
    have c1 := hmin.fderiv_apply_sub_nonneg hfx.1 hx hu hdx.hasFDerivAt
    have c2 := hmax.fderiv_apply_sub_nonneg hfy.1 hy hv hdy.hasFDerivAt.neg
    simp only [neg_apply] at c2
    rw [saddleOperator_apply]
    simp only [Prod.fst_sub, Prod.snd_sub]
    linarith
  · have h1 := h.2 (show (u, y) ∈ U ×ˢ V from ⟨hu, hy⟩)
    have h2 := h.2 (show (x, v) ∈ U ×ˢ V from ⟨hx, hv⟩)
    simp only [saddleOperator_apply, Prod.mk_sub_mk, sub_self, map_zero, sub_zero,
      zero_sub] at h1 h2
    have c1 := hfx.fderiv_apply_sub_le hx hu hdx.hasFDerivAt
    have c2 := hfy.neg.fderiv_apply_sub_le hy hv hdy.hasFDerivAt.neg
    simp only [neg_apply, Pi.neg_apply] at c2
    linarith

end Smooth

end OptimizationDynamics.Game

namespace OptimizationDynamics

alias Game.sionMinimax := Game.exists_isNashEquilibrium_zeroSum

@[deprecated (since := "2026-12-13")]
alias Game.dualityGapLE_average_of_sum_le :=
  OptimizationDynamics.Game.ergodic_duality_gap_le_of_saddle_residuals

@[deprecated (since := "2026-12-13")]
alias Game.ergodicDualityGap_le_of_saddleResiduals :=
  OptimizationDynamics.Game.ergodic_duality_gap_le_of_saddle_residuals

end OptimizationDynamics
