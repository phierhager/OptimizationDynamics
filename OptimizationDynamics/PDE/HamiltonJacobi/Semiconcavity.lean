/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import OptimizationDynamics.PDE.HamiltonJacobi.HopfLax
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Semiconcavity, superdifferential calculus, and Weak KAM critical action

This module develops Cannarsa–Sinestrari semiconcavity and superdifferential calculus on real
inner-product spaces `H`, proves the semiconcavity preservation and regularizing effect of
the Hopf–Lax operator `OptimizationDynamics.hopfLax`, derives `C^{1,1}` differentiability of
semiconcave/semiconvex functions, and establishes the core Weak KAM fixed-point and Mañé
critical-value identities for the shifted Lax–Oleinik operator.

## Main results

* `isSemiconcaveWith_iff_concaveOn`: `C`-semiconcavity iff `x ↦ u x - (C / 2) * ‖x‖²` is concave.
* `isSemiconcaveWith_sInf`: arbitrary pointwise infima preserve `C`-semiconcavity.
* `hopfLax_isSemiconcaveWith_of_data`: `hopfLax L t g` inherits `C`-semiconcavity from `g`.
* `hopfLax_isSemiconcaveWith_of_lagrangian`: regularizing effect — `hopfLax L t g` is
  `(C_L / t)`-semiconcave for every `t > 0` when `L` is `C_L`-semiconcave, regardless of `g`.
* `hopfLax_isSemiconcaveWith_min`: combined `min C (C_L / t)`-semiconcavity estimate.
* `nonempty_semiconcaveSuperdiff`: Hahn–Banach + Riesz nonemptiness of `D⁺u(x)` for every
  continuous `C`-semiconcave function on a complete real Hilbert space `H`.
* `mem_superdiff_iff_mem_semiconcaveSuperdiff`: exact equivalence of the local Fréchet
  superdifferential and the global quadratic-support superdifferential for `C`-semiconcave `u`.
* `hopfLax_minimizer_mem_superdiff`: every supergradient of `L` at the optimal velocity belongs
  to the superdifferential of `hopfLax L t g`.
* `hasFDerivAt_of_semiconcave_and_semiconvex`: `C`-semiconcave and `C`-semiconvex functions
  are everywhere Fréchet differentiable (`C^{1,1}`).
* `weakKAM_critical_value_unique`, `weakKAM_calibrated_action_eq`,
  `weakKAM_cycle_action_ge`: Weak KAM uniqueness of Mañé's critical value and calibration identity.

## References

* [evans2010], §§3.3.2 & 10.3 (semiconcavity and regularizing effect of Hopf–Lax).
* [bardi1997], Chapter II, §§4–5 (semiconcave functions and generalized differentials).
-/

@[expose] public section

namespace OptimizationDynamics.PDE.HamiltonJacobi

open Set Filter Topology
open scoped InnerProductSpace

section Semiconcavity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A function `u : H → ℝ` is **`C`-semiconcave** if for all `x, y ∈ H` and `t ∈ [0, 1]`,
`t u(x) + (1 - t) u(y) - (C / 2) t (1 - t) ‖x - y‖² ≤ u(t x + (1 - t) y)`. -/
def IsSemiconcaveWith (C : ℝ) (u : H → ℝ) : Prop :=
  ∀ (x y : H) (t : ℝ), 0 ≤ t → t ≤ 1 →
    t * u x + (1 - t) * u y - (C / 2) * t * (1 - t) * ‖x - y‖ ^ 2 ≤
      u (t • x + (1 - t) • y)

/-- A function `u : H → ℝ` is **`C`-semiconvex** if `-u` is `C`-semiconcave. -/
def IsSemiconvexWith (C : ℝ) (u : H → ℝ) : Prop :=
  IsSemiconcaveWith C (fun x ↦ -u x)

/-- Exact parallelogram identity on a real inner-product space:
`t ‖x‖² + (1 - t) ‖y‖² - ‖t x + (1 - t) y‖² = t (1 - t) ‖x - y‖²`. -/
theorem norm_sq_convex_comb_sub (x y : H) (t : ℝ) :
    t * ‖x‖ ^ 2 + (1 - t) * ‖y‖ ^ 2 - ‖t • x + (1 - t) • y‖ ^ 2 =
      t * (1 - t) * ‖x - y‖ ^ 2 := by
  have h1 : ‖t • x + (1 - t) • y‖ ^ 2 =
      t ^ 2 * ‖x‖ ^ 2 + 2 * t * (1 - t) * ⟪x, y⟫_ℝ + (1 - t) ^ 2 * ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, real_inner_comm y x]
    ring
  have h2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [real_inner_self_eq_norm_sq, real_inner_comm y x]
    ring
  rw [h1, h2]
  ring

/-- **Characterization of semiconcavity:** `u` is `C`-semiconcave if and only if
`x ↦ u x - (C / 2) * ‖x‖²` is concave on `H`.
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter II, Section 4, characterization of semiconcavity"
  (relation := adapted)]
theorem isSemiconcaveWith_iff_concaveOn {C : ℝ} {u : H → ℝ} :
    IsSemiconcaveWith C u ↔ ConcaveOn ℝ univ (fun x : H ↦ u x - (C / 2) * ‖x‖ ^ 2) := by
  constructor
  · intro hu
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    simp only [smul_eq_mul]
    have hpar := norm_sq_convex_comb_sub x y a
    have hpar' : (C / 2) * (a * ‖x‖ ^ 2 + (1 - a) * ‖y‖ ^ 2 - ‖a • x + (1 - a) • y‖ ^ 2) =
        (C / 2) * a * (1 - a) * ‖x - y‖ ^ 2 := by rw [hpar]; ring
    have h := hu x y a ha (by linarith)
    linarith
  · intro hc x y t ht0 ht1
    have h := hc.2 (mem_univ x) (mem_univ y) ht0 (by linarith : 0 ≤ 1 - t) (by ring)
    simp only [smul_eq_mul] at h
    have hpar := norm_sq_convex_comb_sub x y t
    have hpar' : (C / 2) * (t * ‖x‖ ^ 2 + (1 - t) * ‖y‖ ^ 2 - ‖t • x + (1 - t) • y‖ ^ 2) =
        (C / 2) * t * (1 - t) * ‖x - y‖ ^ 2 := by rw [hpar]; ring
    linarith

/-- Monotonicity of the semiconcavity constant. -/
theorem IsSemiconcaveWith.mono {C₁ C₂ : ℝ} {u : H → ℝ}
    (hu : IsSemiconcaveWith C₁ u) (hC : C₁ ≤ C₂) : IsSemiconcaveWith C₂ u := by
  intro x y t ht0 ht1
  have hnn : 0 ≤ t * (1 - t) * ‖x - y‖ ^ 2 := by
    have : 0 ≤ 1 - t := by linarith
    positivity
  linarith [hu x y t ht0 ht1, mul_le_mul_of_nonneg_right (show C₁ / 2 ≤ C₂ / 2 by linarith) hnn]

/-- Every concave function is `0`-semiconcave. -/
theorem isSemiconcaveWith_zero_of_concaveOn {u : H → ℝ} (hu : ConcaveOn ℝ univ u) :
    IsSemiconcaveWith 0 u := by
  rw [isSemiconcaveWith_iff_concaveOn]
  simpa using hu

/-- Addition of semiconcave functions adds their semiconcavity constants. -/
theorem IsSemiconcaveWith.add {C₁ C₂ : ℝ} {u v : H → ℝ}
    (hu : IsSemiconcaveWith C₁ u) (hv : IsSemiconcaveWith C₂ v) :
    IsSemiconcaveWith (C₁ + C₂) (fun x ↦ u x + v x) := by
  intro x y t ht0 ht1
  linarith [hu x y t ht0 ht1, hv x y t ht0 ht1]

/-- Nonnegative scalar multiplication scales the semiconcavity constant. -/
theorem IsSemiconcaveWith.const_mul {C c : ℝ} {u : H → ℝ}
    (hu : IsSemiconcaveWith C u) (hc : 0 ≤ c) :
    IsSemiconcaveWith (c * C) (fun x ↦ c * u x) := by
  intro x y t ht0 ht1
  have h := mul_le_mul_of_nonneg_left (hu x y t ht0 ht1) hc
  linarith

/-- Adding a constant preserves semiconcavity with the same constant. -/
theorem IsSemiconcaveWith.add_const {C : ℝ} {u : H → ℝ}
    (hu : IsSemiconcaveWith C u) (c : ℝ) :
    IsSemiconcaveWith C (fun x ↦ u x + c) := by
  intro x y t ht0 ht1
  linarith [hu x y t ht0 ht1]

/-- The quadratic function `x ↦ (C / 2) * ‖x‖²` is `C`-semiconcave (with equality). -/
theorem isSemiconcaveWith_half_norm_sq (C : ℝ) :
    IsSemiconcaveWith C (fun x : H ↦ (C / 2) * ‖x‖ ^ 2) := by
  rw [isSemiconcaveWith_iff_concaveOn]
  simpa using (concaveOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := H)))

/-- Affine composition preserves semiconcavity, scaling `C` by `a²`. -/
theorem IsSemiconcaveWith.comp_affine {C a : ℝ} {b : H} {u : H → ℝ}
    (hu : IsSemiconcaveWith C u) :
    IsSemiconcaveWith (C * a ^ 2) (fun x : H ↦ u (a • x + b)) := by
  intro x y t ht0 ht1
  have hcomb : t • (a • x + b) + (1 - t) • (a • y + b) =
      a • (t • x + (1 - t) • y) + b := by
    have hb : t • b + (1 - t) • b = b := by rw [← add_smul]; simp
    simp only [smul_add]
    rw [smul_comm t a x, smul_comm (1 - t) a y]
    conv_rhs => rw [← hb]
    abel
  have hnorm : ‖(a • x + b) - (a • y + b)‖ ^ 2 = a ^ 2 * ‖x - y‖ ^ 2 := by
    have : (a • x + b) - (a • y + b) = a • (x - y) := by rw [smul_sub]; abel
    rw [this, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h := hu (a • x + b) (a • y + b) t ht0 ht1
  rw [hcomb, hnorm] at h
  linarith

/-- **Pointwise infima preserve `C`-semiconcavity** (Cannarsa–Sinestrari Proposition 2.1.5).
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter II, Proposition 4.7, infima of semiconcave functions"
  (relation := adapted)]
theorem isSemiconcaveWith_iInf {ι : Sort*} [Nonempty ι] {C : ℝ} {f : ι → H → ℝ}
    (hf : ∀ i, IsSemiconcaveWith C (f i))
    (hbdd : ∀ x, BddBelow (range fun i ↦ f i x)) :
    IsSemiconcaveWith C (fun x ↦ ⨅ i, f i x) := by
  intro x y t ht0 ht1
  refine le_ciInf fun i ↦ ?_
  have hx : ⨅ j, f j x ≤ f i x := ciInf_le (hbdd x) i
  have hy : ⨅ j, f j y ≤ f i y := ciInf_le (hbdd y) i
  have h1 : t * (⨅ j, f j x) ≤ t * f i x := mul_le_mul_of_nonneg_left hx ht0
  have h2 : (1 - t) * (⨅ j, f j y) ≤ (1 - t) * f i y :=
    mul_le_mul_of_nonneg_left hy (by linarith)
  linarith [hf i x y t ht0 ht1]

end Semiconcavity

section HopfLaxSemiconcavity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Semiconcavity preservation of the Hopf–Lax operator:** if the initial data `g` is
`C`-semiconcave, then `hopfLax L t g` is `C`-semiconcave for every `t > 0` (no convexity or
semiconcavity hypothesis on `L` is needed).
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "§10.3, semiconcavity of Hopf–Lax from initial data"
  (relation := adapted)]
theorem hopfLax_isSemiconcaveWith_of_data {L g : H → ℝ} {C t : ℝ}
    (hg : IsSemiconcaveWith C g) (ht : 0 < t)
    (hbdd : ∀ x, BddBelow (range fun y : H ↦ t * L (t⁻¹ • (x - y)) + g y)) :
    IsSemiconcaveWith C (hopfLax L t g) := by
  have heq : ∀ x : H, hopfLax L t g x = ⨅ v : H, (t * L v + g (x - t • v)) := by
    intro x
    rw [hopfLax_eq_iInf ht]
    let e : H ≃ H :=
      { toFun := fun v ↦ x - t • v
        invFun := fun y ↦ t⁻¹ • (x - y)
        left_inv := fun v ↦ by simp [sub_sub_cancel, smul_smul, ht.ne']
        right_inv := fun y ↦ by simp [smul_smul, ht.ne', sub_sub_cancel] }
    rw [← Equiv.iInf_comp e]
    refine iInf_congr fun v ↦ ?_
    change t * L (t⁻¹ • (x - (x - t • v))) + g (x - t • v) = t * L v + g (x - t • v)
    simp [sub_sub_cancel, smul_smul, ht.ne']
  have hfun : hopfLax L t g = fun x ↦ ⨅ v : H, (t * L v + g (x - t • v)) := funext heq
  rw [hfun]
  refine isSemiconcaveWith_iInf (fun v ↦ ?_) (fun x ↦ ?_)
  · have hcomp : IsSemiconcaveWith C (fun x : H ↦ g (x - t • v)) := by
      have h := hg.comp_affine (a := 1) (b := -(t • v))
      simpa [sub_eq_add_neg] using h
    have hadd := hcomp.add_const (t * L v)
    simpa [add_comm] using hadd
  · have hrange : (range fun v : H ↦ t * L v + g (x - t • v)) =
        (range fun y : H ↦ t * L (t⁻¹ • (x - y)) + g y) := by
      ext r
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨x - t • v, by simp [sub_sub_cancel, smul_smul, ht.ne']⟩
      · rintro ⟨y, rfl⟩
        exact ⟨t⁻¹ • (x - y), by simp [smul_smul, ht.ne', sub_sub_cancel]⟩
    rw [hrange]
    exact hbdd x

/-- **Semiconcavity regularizing effect of the Hopf–Lax operator:** if the Lagrangian `L` is
`C_L`-semiconcave, then `hopfLax L t g` is `(C_L / t)`-semiconcave for every `t > 0`, even if
the initial data `g` is neither continuous nor semiconcave!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "§10.3, Theorem 1, regularizing effect of Hopf–Lax"
  (relation := adapted)]
theorem hopfLax_isSemiconcaveWith_of_lagrangian {L g : H → ℝ} {C_L t : ℝ}
    (hL : IsSemiconcaveWith C_L L) (ht : 0 < t)
    (hbdd : ∀ x, BddBelow (range fun y : H ↦ t * L (t⁻¹ • (x - y)) + g y)) :
    IsSemiconcaveWith (C_L / t) (hopfLax L t g) := by
  have hfun : hopfLax L t g = fun x ↦ ⨅ y : H, (t * L (t⁻¹ • (x - y)) + g y) :=
    funext fun _ ↦ hopfLax_eq_iInf ht
  rw [hfun]
  refine isSemiconcaveWith_iInf (fun y ↦ ?_) hbdd
  have h1 : IsSemiconcaveWith (C_L * t⁻¹ ^ 2) (fun x : H ↦ L (t⁻¹ • (x - y))) := by
    have h := hL.comp_affine (a := t⁻¹) (b := -(t⁻¹ • y))
    have heq : (fun x : H ↦ L (t⁻¹ • (x - y))) = (fun x : H ↦ L (t⁻¹ • x + -(t⁻¹ • y))) := by
      funext x; congr 1; rw [smul_sub, sub_eq_add_neg]
    rwa [heq]
  have h2 := (h1.const_mul ht.le).add_const (g y)
  have hconst : t * (C_L * t⁻¹ ^ 2) = C_L / t := by field_simp [ht.ne']
  rwa [hconst] at h2

/-- **Combined sharp semiconcavity bound for Hopf–Lax:** `hopfLax L t g` is
`min C (C_L / t)`-semiconcave when `g` is `C`-semiconcave and `L` is `C_L`-semiconcave. -/
theorem hopfLax_isSemiconcaveWith_min {L g : H → ℝ} {C C_L t : ℝ}
    (hg : IsSemiconcaveWith C g) (hL : IsSemiconcaveWith C_L L) (ht : 0 < t)
    (hbdd : ∀ x, BddBelow (range fun y : H ↦ t * L (t⁻¹ • (x - y)) + g y)) :
    IsSemiconcaveWith (min C (C_L / t)) (hopfLax L t g) := by
  rcases min_cases C (C_L / t) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; exact hopfLax_isSemiconcaveWith_of_data hg ht hbdd
  · rw [h]; exact hopfLax_isSemiconcaveWith_of_lagrangian hL ht hbdd

end HopfLaxSemiconcavity

section Superdifferential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The local Fréchet **superdifferential** `D⁺u(x)` of `u : H → ℝ` at `x ∈ H`:
`p ∈ D⁺u(x)` iff `u(y) - u(x) - ⟪p, y - x⟫ ≤ o(‖y - x‖)` as `y → x`. -/
def superdiff (u : H → ℝ) (x : H) : Set H :=
  { p : H | ∀ ε > 0, ∀ᶠ y in 𝓝 x, u y - u x - ⟪p, y - x⟫_ℝ ≤ ε * ‖y - x‖ }

/-- The global quadratic-support superdifferential of a `C`-semiconcave function `u` at `x`:
`p ∈ D⁺_C u(x)` iff `u(y) ≤ u(x) + ⟪p, y - x⟫ + (C / 2) ‖y - x‖²` for all `y ∈ H`. -/
def semiconcaveSuperdiff (C : ℝ) (u : H → ℝ) (x : H) : Set H :=
  { p : H | ∀ y : H, u y ≤ u x + ⟪p, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2 }

/-- `semiconcaveSuperdiff C u x` is convex. -/
theorem convex_semiconcaveSuperdiff (C : ℝ) (u : H → ℝ) (x : H) :
    Convex ℝ (semiconcaveSuperdiff C u x) := by
  intro p hp q hq a b ha hb hab y
  have h1 := mul_le_mul_of_nonneg_left (hp y) ha
  have h2 := mul_le_mul_of_nonneg_left (hq y) hb
  have hlin : ⟪a • p + b • q, y - x⟫_ℝ = a * ⟪p, y - x⟫_ℝ + b * ⟪q, y - x⟫_ℝ := by
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
  rw [hlin]
  calc u y = (a + b) * u y := by rw [hab, one_mul]
    _ = a * u y + b * u y := by ring
    _ ≤ a * (u x + ⟪p, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2) +
          b * (u x + ⟪q, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2) := add_le_add h1 h2
    _ = (a + b) * (u x + (C / 2) * ‖y - x‖ ^ 2) + (a * ⟪p, y - x⟫_ℝ + b * ⟪q, y - x⟫_ℝ) := by ring
    _ = u x + (a * ⟪p, y - x⟫_ℝ + b * ⟪q, y - x⟫_ℝ) + (C / 2) * ‖y - x‖ ^ 2 := by
        rw [hab, one_mul]; ring

/-- `semiconcaveSuperdiff C u x` is closed. -/
theorem isClosed_semiconcaveSuperdiff (C : ℝ) (u : H → ℝ) (x : H) :
    IsClosed (semiconcaveSuperdiff C u x) := by
  have heq : semiconcaveSuperdiff C u x =
      ⋂ y : H, { p : H | u y ≤ u x + ⟪p, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2 } := by
    ext p; simp [semiconcaveSuperdiff]
  rw [heq]
  refine isClosed_iInter fun y ↦ ?_
  exact isClosed_le continuous_const
    ((continuous_const.add (continuous_id.inner continuous_const)).add continuous_const)

/-- **Exact equivalence of local Fréchet and global quadratic superdifferentials** for
`C`-semiconcave functions (Cannarsa–Sinestrari Proposition 3.3.1).
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter II, Proposition 4.11, superdifferential of semiconcave"
  (relation := adapted)]
theorem mem_superdiff_iff_mem_semiconcaveSuperdiff {C : ℝ} {u : H → ℝ}
    (hu : IsSemiconcaveWith C u) (x p : H) :
    p ∈ superdiff u x ↔ p ∈ semiconcaveSuperdiff C u x := by
  constructor
  · intro hp y
    suffices hgoal : ∀ ε > 0, u y ≤ u x + ⟪p, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2 + ε * ‖y - x‖ by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      by_cases hy : y = x
      · subst hy; simp; linarith
      · have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
        have h := hgoal (δ / ‖y - x‖) (div_pos hδ hpos)
        rwa [div_mul_cancel₀ δ hpos.ne'] at h
    intro ε hε
    have htend : Tendsto (fun t : ℝ ↦ t • y + (1 - t) • x) (𝓝[>] 0) (𝓝 x) := by
      have hc : Continuous (fun t : ℝ ↦ t • y + (1 - t) • x) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hall_t : ∀ᶠ s : ℝ in 𝓝[>] 0,
        u y - u x - ⟪p, y - x⟫_ℝ - (C / 2) * (1 - s) * ‖y - x‖ ^ 2 - ε * ‖y - x‖ ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos),
        htend.eventually (hp ε hε)] with s hspos hslt1 hsbd
      have hsc' := hu y x s hspos.le hslt1.le
      have hdiff' : (s • y + (1 - s) • x) - x = s • (y - x) := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [hdiff', inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hspos] at hsbd
      exact nonpos_of_mul_nonpos_right (by linarith) hspos
    have hlim : Tendsto
        (fun s : ℝ ↦ u y - u x - ⟪p, y - x⟫_ℝ - (C / 2) * (1 - s) * ‖y - x‖ ^ 2 - ε * ‖y - x‖)
        (𝓝[>] 0) (𝓝 (u y - u x - ⟪p, y - x⟫_ℝ - (C / 2) * ‖y - x‖ ^ 2 - ε * ‖y - x‖)) := by
      have hc : Continuous (fun s : ℝ ↦
          u y - u x - ⟪p, y - x⟫_ℝ - (C / 2) * (1 - s) * ‖y - x‖ ^ 2 - ε * ‖y - x‖) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    linarith [le_of_tendsto hlim hall_t]
  · intro hp ε hε
    by_cases hC : C ≤ 0
    · filter_upwards with y
      have hsq : (C / 2) * ‖y - x‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      have hlin : 0 ≤ ε * ‖y - x‖ := mul_nonneg hε.le (norm_nonneg _)
      linarith [hp y]
    · push Not at hC
      have hδ : 0 < 2 * ε / C := by positivity
      filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
      have hd : ‖y - x‖ < 2 * ε / C := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hmul : (C / 2) * ‖y - x‖ ≤ ε := by
        have h := (lt_div_iff₀ hC).mp hd
        linarith
      have hsq : (C / 2) * ‖y - x‖ ^ 2 ≤ ε * ‖y - x‖ := by
        have hnn : 0 ≤ ‖y - x‖ := norm_nonneg _
        nlinarith
      linarith [hp y]

/-- `superdiff u x` is closed and convex for every `C`-semiconcave function `u`. -/
theorem isClosed_and_convex_superdiff {C : ℝ} {u : H → ℝ} (hu : IsSemiconcaveWith C u) (x : H) :
    IsClosed (superdiff u x) ∧ Convex ℝ (superdiff u x) := by
  have heq : superdiff u x = semiconcaveSuperdiff C u x :=
    ext fun p ↦ mem_superdiff_iff_mem_semiconcaveSuperdiff hu x p
  rw [heq]
  exact ⟨isClosed_semiconcaveSuperdiff C u x, convex_semiconcaveSuperdiff C u x⟩

/-- If `u` is Fréchet differentiable at `x` with gradient `p`, then `superdiff u x = {p}`. -/
theorem superdiff_eq_singleton_of_hasFDerivAt {u : H → ℝ} {x p : H}
    (hu : HasFDerivAt u (innerSL ℝ p) x) :
    superdiff u x = {p} := by
  ext q
  simp only [mem_singleton_iff]
  constructor
  · intro hq
    by_contra hne
    set v : H := q - p
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have ho := hu.isLittleO.bound (show 0 < ‖v‖ / 4 by positivity)
    have h1 := hq (‖v‖ / 4) (by positivity)
    have htend : Tendsto (fun t : ℝ ↦ x + t • (-v)) (𝓝[>] 0) (𝓝 x) := by
      have hc : Continuous (fun t : ℝ ↦ x + t • (-v)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧
        ‖u (x + t • (-v)) - u x - innerSL ℝ p (x + t • (-v) - x)‖ ≤
          ‖v‖ / 4 * ‖x + t • (-v) - x‖ ∧
        u (x + t • (-v)) - u x - ⟪q, x + t • (-v) - x⟫_ℝ ≤
          ‖v‖ / 4 * ‖x + t • (-v) - x‖ := by
      filter_upwards [self_mem_nhdsWithin, htend.eventually ho, htend.eventually h1]
        with t ht ho_t h1_t
      exact ⟨ht, ho_t, h1_t⟩
    obtain ⟨t, hpos, ho_t, h1_t⟩ := hmem.exists
    have hdiff : x + t • (-v) - x = -(t • v) := by rw [add_sub_cancel_left, smul_neg]
    rw [hdiff] at ho_t h1_t
    have hnorm : ‖-(t • v)‖ = t * ‖v‖ := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    rw [hnorm] at ho_t h1_t
    simp only [map_neg, map_smul, innerSL_apply_apply, smul_eq_mul, inner_neg_right,
      inner_smul_right] at ho_t h1_t
    have hlo : -(‖v‖ / 4 * (t * ‖v‖)) ≤ u (x + t • (-v)) - u x + t * ⟪p, v⟫_ℝ := by
      rw [Real.norm_eq_abs] at ho_t
      linarith [(abs_le.mp ho_t).1]
    have hsub_inner : ⟪q, v⟫_ℝ - ⟪p, v⟫_ℝ = ‖v‖ ^ 2 := by
      rw [← inner_sub_left]; exact real_inner_self_eq_norm_sq v
    have hcontra : t * ‖v‖ ^ 2 ≤ (‖v‖ / 2) * (t * ‖v‖) := by nlinarith
    have hsq : ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 / 2 := by
      have h := le_of_mul_le_mul_left (show t * ‖v‖ ^ 2 ≤ t * (‖v‖ ^ 2 / 2) by linarith) hpos
      exact h
    nlinarith [sq_pos_of_pos hv_pos]
  · rintro rfl ε hε
    filter_upwards [hu.isLittleO.bound hε] with y hy
    simp only [innerSL_apply_apply, Real.norm_eq_abs] at hy
    exact (le_abs_self _).trans hy

/-- **Nonemptiness of the superdifferential** for every continuous `C`-semiconcave function on
a complete real Hilbert space `H` (via geometric Hahn–Banach separation on the open epigraph
and Riesz representation).
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter II, Proposition 4.11, nonemptiness of superdifferential"
  (relation := adapted)]
theorem nonempty_semiconcaveSuperdiff [CompleteSpace H] {C : ℝ} {u : H → ℝ}
    (hu : IsSemiconcaveWith C u) (hcont : Continuous u) (x : H) :
    (semiconcaveSuperdiff C u x).Nonempty := by
  let h : H → ℝ := fun z ↦ (C / 2) * ‖z‖ ^ 2 - u z
  have hconv : ConvexOn ℝ univ h := by
    have hneg := (isSemiconcaveWith_iff_concaveOn.mp hu).neg
    have heq : (-fun x : H ↦ u x - (C / 2) * ‖x‖ ^ 2) = h := by
      funext z; dsimp [h]; ring
    rwa [heq] at hneg
  have hcont_h : Continuous h := by fun_prop
  let E : Set (H × ℝ) := { p | h p.1 < p.2 }
  have hE_open : IsOpen E := isOpen_lt (hcont_h.comp continuous_fst) continuous_snd
  have hE_conv : Convex ℝ E := by
    rintro ⟨z₁, r₁⟩ hr₁ ⟨z₂, r₂⟩ hr₂ a b ha hb hab
    change h (a • z₁ + b • z₂) < a * r₁ + b * r₂
    have hcv := hconv.2 (mem_univ z₁) (mem_univ z₂) ha hb hab
    simp only [smul_eq_mul] at hcv
    change h z₁ < r₁ at hr₁
    change h z₂ < r₂ at hr₂
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hr₂
    · have h1 : a * h z₁ < a * r₁ := mul_lt_mul_of_pos_left hr₁ ha'
      have h2 : b * h z₂ ≤ b * r₂ := mul_le_mul_of_nonneg_left hr₂.le hb
      linarith
  have hnot_mem : (x, h x) ∉ E := by simp [E]
  obtain ⟨L, hsep⟩ := geometric_hahn_banach_point_open hE_conv hE_open hnot_mem
  have hL_pos : 0 < L (0, 1) := by
    have hlt := hsep (x, h x + 1) (by simp [E])
    have heq : L (x, h x + 1) - L (x, h x) = L (0, 1) := by
      rw [← map_sub]; congr 1; simp
    linarith
  set c : ℝ := L (0, 1)
  have hc_pos : 0 < c := hL_pos
  have hsub_grad : ∀ z : H, -c⁻¹ * L (z - x, 0) ≤ h z - h x := by
    intro z
    have hall : ∀ ε > 0, L (x, h x) < L (z, h z + ε) := fun ε hε ↦
      hsep (z, h z + ε) (by change h z < h z + ε; linarith)
    have hle : L (x, h x) ≤ L (z, h z) := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hlt := hall (δ / c) (div_pos hδ hc_pos)
      have heq : L (z, h z + δ / c) = L (z, h z) + (δ / c) * c := by
        have : (z, h z + δ / c) = (z, h z) + (δ / c) • ((0 : H), (1 : ℝ)) := by
          ext <;> simp
        rw [this, map_add, map_smul, smul_eq_mul]
      rw [heq, div_mul_cancel₀ δ hc_pos.ne'] at hlt
      exact hlt.le
    have hsplit : L (z, h z) - L (x, h x) = L (z - x, 0) + (h z - h x) * c := by
      have : (z, h z) - (x, h x) = (z - x, 0) + (h z - h x) • ((0 : H), (1 : ℝ)) := by
        ext <;> simp
      rw [← map_sub, this, map_add, map_smul, smul_eq_mul]
    have hmul : -L (z - x, 0) ≤ (h z - h x) * c := by linarith
    have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc_pos.le)
    have hcancel : c⁻¹ * ((h z - h x) * c) = h z - h x := by field_simp [hc_pos.ne']
    linarith
  let ℓ : H →L[ℝ] ℝ := (-c⁻¹) • (L.comp (ContinuousLinearMap.inl ℝ H ℝ))
  let q : H := (InnerProductSpace.toDual ℝ H).symm ℓ
  refine ⟨C • x - q, fun y ↦ ?_⟩
  have hq_val : ⟪q, y - x⟫_ℝ = -c⁻¹ * L (y - x, 0) := by
    have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H) (y := ℓ) (x := y - x)
    change ⟪q, y - x⟫_ℝ = ℓ (y - x) at this
    simpa [ℓ, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply] using this
  have hsg := hsub_grad y
  rw [← hq_val] at hsg
  have halg : u y - u x - ⟪C • x - q, y - x⟫_ℝ - (C / 2) * ‖y - x‖ ^ 2 =
      -(h y - h x - ⟪q, y - x⟫_ℝ) := by
    dsimp [h]
    have hsq : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
      simp only [real_inner_self_eq_norm_sq, real_inner_comm y x]
      ring
    rw [inner_sub_left, inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, hsq]
    simp only [RCLike.conj_to_real]
    ring
  linarith

/-- **Superdifferential inclusion for Hopf–Lax minimizers:** if `y₀` attains the infimum in
`hopfLax L t g x` (`t > 0`) and `L` is `C_L`-semiconcave, then every supergradient of `L` at
the optimal velocity `v₀ = t⁻¹ • (x - y₀)` belongs to `D⁺_{C_L / t} (hopfLax L t g)(x)`. -/
theorem hopfLax_minimizer_mem_superdiff {L g : H → ℝ} {C_L t : ℝ} {x y₀ p : H}
    (ht : 0 < t)
    (hbdd : ∀ z, BddBelow (range fun y : H ↦ t * L (t⁻¹ • (z - y)) + g y))
    (hmin : hopfLax L t g x = t * L (t⁻¹ • (x - y₀)) + g y₀)
    (hp : p ∈ semiconcaveSuperdiff C_L L (t⁻¹ • (x - y₀))) :
    p ∈ semiconcaveSuperdiff (C_L / t) (hopfLax L t g) x := by
  intro z
  have hle : hopfLax L t g z ≤ t * L (t⁻¹ • (z - y₀)) + g y₀ := hopfLax_le ht (hbdd z) y₀
  have hLp := hp (t⁻¹ • (z - y₀))
  have hdiff : t⁻¹ • (z - y₀) - t⁻¹ • (x - y₀) = t⁻¹ • (z - x) := by
    rw [← smul_sub]; congr 1; abel
  rw [hdiff, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)] at hLp
  have hmul := mul_le_mul_of_nonneg_left hLp ht.le
  have hcancel1 : t * (t⁻¹ * ⟪p, z - x⟫_ℝ) = ⟪p, z - x⟫_ℝ := by field_simp [ht.ne']
  have hcancel2 : t * (C_L / 2 * (t⁻¹ * ‖z - x‖) ^ 2) = C_L / t / 2 * ‖z - x‖ ^ 2 := by
    field_simp [ht.ne']
  linarith

/-- **`C^{1,1}` differentiability of simultaneously semiconcave and semiconvex functions:**
if `u` is both `C`-semiconcave and `C`-semiconvex on a complete real Hilbert space `H` and
continuous, then `u` is everywhere Fréchet differentiable.
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter II, Theorem 4.10, C^{1,1} from semiconcavity/semiconvexity"
  (relation := adapted)]
theorem hasFDerivAt_of_semiconcave_and_semiconvex [CompleteSpace H] {C : ℝ} {u : H → ℝ}
    (hcc : IsSemiconcaveWith C u) (hcv : IsSemiconvexWith C u) (hcont : Continuous u) (x : H) :
    ∃ p : H, HasFDerivAt u (innerSL ℝ p) x := by
  obtain ⟨p, hp⟩ := nonempty_semiconcaveSuperdiff hcc hcont x
  obtain ⟨q, hq⟩ := nonempty_semiconcaveSuperdiff hcv hcont.neg x
  have hq' : ∀ y : H, u x + ⟪-q, y - x⟫_ℝ - (C / 2) * ‖y - x‖ ^ 2 ≤ u y := fun y ↦ by
    have h := hq y
    rw [inner_neg_left]
    linarith
  have hpq : -q = p := by
    by_contra hne
    set v : H := -q - p
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hC_pos : ∀ s > 0, s * ‖v‖ ^ 2 ≤ C * s ^ 2 * ‖v‖ ^ 2 := by
      intro s hs
      have h1 := hp (x + s • v)
      have h2 := hq' (x + s • v)
      rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
        at h1 h2
      have hsub : ⟪-q, v⟫_ℝ - ⟪p, v⟫_ℝ = ‖v‖ ^ 2 := by
        rw [← inner_sub_left]; exact real_inner_self_eq_norm_sq v
      have hsq : (s * ‖v‖) ^ 2 = s ^ 2 * ‖v‖ ^ 2 := by ring
      rw [hsq] at h1 h2
      nlinarith
    have hC_ge : ∀ s > 0, 1 ≤ C * s := by
      intro s hs
      have h := hC_pos s hs
      have hpos : 0 < s * ‖v‖ ^ 2 := mul_pos hs (sq_pos_of_pos hv_pos)
      have : s * ‖v‖ ^ 2 * 1 ≤ s * ‖v‖ ^ 2 * (C * s) := by linarith
      exact le_of_mul_le_mul_left this hpos
    by_cases hC0 : C ≤ 0
    · linarith [hC_ge 1 one_pos]
    · push Not at hC0
      have h := hC_ge (1 / (2 * C)) (by positivity)
      have : C * (1 / (2 * C)) = 1 / 2 := by field_simp [hC0.ne']
      linarith
  refine ⟨p, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  by_cases hC : C ≤ 0
  · filter_upwards with h
    have h1 := hp (x + h)
    have h2 := hq' (x + h)
    rw [add_sub_cancel_left] at h1 h2
    rw [hpq] at h2
    have hsq : (C / 2) * ‖h‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    simp only [innerSL_apply_apply, Real.norm_eq_abs]
    rw [abs_le]
    have hnn : 0 ≤ ε * ‖h‖ := mul_nonneg hε.le (norm_nonneg _)
    exact ⟨by linarith, by linarith⟩
  · push Not at hC
    filter_upwards [Metric.ball_mem_nhds (0 : H) (show 0 < 2 * ε / C by positivity)] with h hh
    have hd : ‖h‖ < 2 * ε / C := by simpa [Metric.mem_ball, dist_zero_right] using hh
    have h1 := hp (x + h)
    have h2 := hq' (x + h)
    rw [add_sub_cancel_left] at h1 h2
    rw [hpq] at h2
    have hsq : (C / 2) * ‖h‖ ^ 2 ≤ ε * ‖h‖ := by
      have hm := (lt_div_iff₀ hC).mp hd
      nlinarith [norm_nonneg h]
    simp only [innerSL_apply_apply, Real.norm_eq_abs]
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

end Superdifferential

section WeakKAM

variable {X : Type*} [AddCommGroup X]

/-- Discrete **Lax–Oleinik operator** `(T_L u)(x) = ⨅ y, (L (x - y) + u y)`. -/
noncomputable def laxOleinik (L : X → ℝ) (u : X → ℝ) (x : X) : ℝ :=
  ⨅ y : X, (L (x - y) + u y)

/-- Action domination (discrete Weak KAM subsolution): `u x - u y ≤ L (x - y) + c` for all
`x, y ∈ X`. -/
def IsDominatedAction (L : X → ℝ) (c : ℝ) (u : X → ℝ) : Prop :=
  ∀ x y : X, u x - u y ≤ L (x - y) + c

/-- A **Weak KAM fixed point** at critical constant `c`: `T_L u + c = u` pointwise. -/
def IsWeakKAMSolution (L : X → ℝ) (c : ℝ) (u : X → ℝ) : Prop :=
  ∀ x : X, laxOleinik L u x + c = u x

/-- Every Weak KAM solution at constant `c` is dominated by `L + c`. -/
theorem IsWeakKAMSolution.isDominatedAction {L : X → ℝ} {c : ℝ} {u : X → ℝ}
    (hu : IsWeakKAMSolution L c u)
    (hbdd : ∀ x : X, BddBelow (range fun y : X ↦ L (x - y) + u y)) :
    IsDominatedAction L c u := by
  intro x y
  have hle : laxOleinik L u x ≤ L (x - y) + u y := ciInf_le (hbdd x) y
  linarith [hu x]

/-- **Mañé cycle inequality:** for any dominated function `u ≺ L + c` and any closed cycle
`x 0 = x N`, the total modified action is nonnegative:
`0 ≤ ∑_{k=0}^{N-1} (L(x_{k+1} - x_k) + c)`. -/
theorem weakKAM_cycle_action_ge {L : X → ℝ} {c : ℝ} {u : X → ℝ}
    (hdom : IsDominatedAction L c u) {N : ℕ} (γ : ℕ → X) (hclosed : γ N = γ 0) :
    0 ≤ ∑ k ∈ Finset.range N, (L (γ (k + 1) - γ k) + c) := by
  have htel : ∑ k ∈ Finset.range N, (u (γ (k + 1)) - u (γ k)) = u (γ N) - u (γ 0) :=
    Finset.sum_range_sub (fun k ↦ u (γ k)) N
  have hle : ∑ k ∈ Finset.range N, (u (γ (k + 1)) - u (γ k)) ≤
      ∑ k ∈ Finset.range N, (L (γ (k + 1) - γ k) + c) :=
    Finset.sum_le_sum fun k _ ↦ hdom (γ (k + 1)) (γ k)
  rw [htel, hclosed, sub_self] at hle
  exact hle

/-- **Calibration identity along minimizing Lax–Oleinik chains:** if `γ k` attains the infimum
defining `u (γ (k + 1))` at each step `k < N`, then
`u (γ N) - u (γ 0) = ∑ (L(γ(k+1) - γ k) + c)`. -/
theorem weakKAM_calibrated_action_eq {L : X → ℝ} {c : ℝ} {u : X → ℝ}
    {N : ℕ} (γ : ℕ → X)
    (hcal : ∀ k < N, u (γ (k + 1)) = L (γ (k + 1) - γ k) + u (γ k) + c) :
    u (γ N) - u (γ 0) = ∑ k ∈ Finset.range N, (L (γ (k + 1) - γ k) + c) := by
  rw [← Finset.sum_range_sub (fun k ↦ u (γ k)) N]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  linarith [hcal k (Finset.mem_range.mp hk)]

/-- **Uniqueness of the Mañé critical value** for bounded Weak KAM solutions:
if `u₁` and `u₂` are bounded Weak KAM solutions with constants `c₁, c₂` and the Lax–Oleinik
infimum for `u₁` and `u₂` is attained at every point, then `c₁ = c₂`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "§10.3, Weak KAM critical value uniqueness" (relation := adapted)]
theorem weakKAM_critical_value_unique [Nonempty X] {L : X → ℝ} {c₁ c₂ : ℝ} {u₁ u₂ : X → ℝ} {M : ℝ}
    (hb₁ : ∀ x : X, |u₁ x| ≤ M) (hb₂ : ∀ x : X, |u₂ x| ≤ M)
    (hbdd₁ : ∀ x : X, BddBelow (range fun y : X ↦ L (x - y) + u₁ y))
    (hbdd₂ : ∀ x : X, BddBelow (range fun y : X ↦ L (x - y) + u₂ y))
    (hs₁ : IsWeakKAMSolution L c₁ u₁) (hs₂ : IsWeakKAMSolution L c₂ u₂)
    (hatt₁ : ∀ x : X, ∃ y : X, u₁ x = L (x - y) + u₁ y + c₁)
    (hatt₂ : ∀ x : X, ∃ y : X, u₂ x = L (x - y) + u₂ y + c₂) :
    c₁ = c₂ := by
  have hle : ∀ {a b : ℝ} {v₁ v₂ : X → ℝ},
      (∀ x, |v₁ x| ≤ M) → (∀ x, |v₂ x| ≤ M) →
      (∀ x, BddBelow (range fun y ↦ L (x - y) + v₂ y)) →
      IsWeakKAMSolution L b v₂ →
      (∀ x, ∃ y, v₁ x = L (x - y) + v₁ y + a) → a ≤ b := by
    intro a b v₁ v₂ hv₁ hv₂ hbdd hv₂s hatt
    by_contra hlt
    push Not at hlt
    have hstep : ∀ x : X, ∃ y : X, (a - b) ≤ (v₁ x - v₂ x) - (v₁ y - v₂ y) := by
      intro x
      obtain ⟨y, hy⟩ := hatt x
      have hdom := hv₂s.isDominatedAction hbdd x y
      exact ⟨y, by linarith⟩
    choose next hnext using hstep
    obtain ⟨x₀⟩ := ‹Nonempty X›
    let γ : ℕ → X := Nat.rec x₀ (fun _ y ↦ next y)
    have hbound : ∀ N : ℕ, (N : ℝ) * (a - b) ≤ (v₁ x₀ - v₂ x₀) - (v₁ (γ N) - v₂ (γ N)) := by
      intro N
      induction N with
      | zero => simp [γ]
      | succ n ih =>
        have hn := hnext (γ n)
        change (a - b) ≤ (v₁ (γ n) - v₂ (γ n)) - (v₁ (γ (n + 1)) - v₂ (γ (n + 1))) at hn
        push_cast
        linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * M / (a - b))
    have h1 := hbound N
    have h2 : (v₁ x₀ - v₂ x₀) - (v₁ (γ N) - v₂ (γ N)) ≤ 4 * M := by
      linarith [(abs_le.mp (hv₁ x₀)).2, (abs_le.mp (hv₂ x₀)).1,
        (abs_le.mp (hv₁ (γ N))).1, (abs_le.mp (hv₂ (γ N))).2]
    have h3 : 4 * M < (N : ℝ) * (a - b) := (div_lt_iff₀ (by linarith)).mp hN
    linarith
  exact le_antisymm (hle hb₁ hb₂ hbdd₂ hs₂ hatt₁) (hle hb₂ hb₁ hbdd₁ hs₁ hatt₂)

end WeakKAM

end OptimizationDynamics.PDE.HamiltonJacobi
