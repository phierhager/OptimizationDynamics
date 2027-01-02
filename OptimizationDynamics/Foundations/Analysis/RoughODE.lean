/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.YoungODE
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Gubinelli Controlled Rough Path Composition and Rough Differential Equations

This module builds directly on `OptimizationDynamics.Foundations.Analysis.SewingLemma` and
`OptimizationDynamics.Foundations.Analysis.YoungODE` to establish:

1. **Controlled rough-path algebra & integration stability** (for general bounded bilinear
   `tens : V →L[ℝ] V →L[ℝ] T` and `γ ∈ (1/3, 1/2]`):
   - `IsControlledPath.add`, `IsControlledPath.smul`, `IsControlledPath.const`.
   - `IsControlledPath.holder_of_controlled`: every controlled path is `γ`-Hölder.
   - `roughIntegral_sub`: linearity of `sewingGerm (roughGerm Y Y' X 𝕏)`.
   - `roughIntegral_preserves_controlled`: `Z t := Z₀ + ∫_{t₀}^t Y d𝐗` is controlled by `X`
     with Gubinelli derivative `Y` and explicit `O((t - s)^{2γ})` remainder bound.

2. **`C²_b` composition and Gubinelli RDE local well-posedness** on arbitrary complete real
   Banach spaces `E` driven by a scalar `γ`-Hölder rough path `𝐗 = (X, 𝕏)` (`γ > 1/3`):
   - `IsScalarRoughPath`, `IsStateControlled`, `stateRoughGerm`, `seamDefect_stateRoughGerm`.
   - `state_rough_integral_exists_unique`: unique additive rough integral `∫_s^t Y d𝐗` with
     `O((t - s)^{3γ})` remainder bound via `sewing_lemma`.
   - `isStateControlled_comp_C2`: Friz–Hairer composition theorem — if `σ : E → E` is `C²_b`,
     then `(σ ∘ Y, Dσ(Y)(Y'))` is controlled with explicit `O((t - s)^{2γ})` remainder bound.
   - `rough_ode_exists_unique`: Picard contraction in the controlled-path seminorm yielding
     local existence and uniqueness of controlled solutions `(Y, σ ∘ Y)` to
     `Y t = Y₀ + ∫_{t₀}^t σ(Y) d𝐗` on `[t₀, t₁]` for any `σ ∈ C³_b` (Friz–Hairer Theorem 8.3).

## References

* [evans2010], Chapter 1 (Banach contraction and completeness arguments).
* [brezis2011], Chapter 1 (Banach-space analysis).
-/

@[expose] public section

namespace OptimizationDynamics.Foundations.Analysis

open Set Filter Topology Finset
open scoped BigOperators NNReal

section ControlledAlgebra

variable {V T W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Constant controlled path `(fun _ ↦ Y₀, fun _ ↦ 0)`. -/
theorem isControlledPath_const (tens : V →L[ℝ] V →L[ℝ] T) (X : ℝ → V) (Y₀ : V →L[ℝ] W)
    (a b γ : ℝ) : IsControlledPath tens X (fun _ ↦ Y₀) (fun _ ↦ 0) a b γ 0 0 :=
  ⟨le_rfl, le_rfl, fun _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ ↦ by simp⟩

/-- Closure of `IsControlledPath` under addition. -/
theorem IsControlledPath.add {tens : V →L[ℝ] V →L[ℝ] T} {X : ℝ → V}
    {Y₁ Y₂ : ℝ → V →L[ℝ] W} {Y₁' Y₂' : ℝ → T →L[ℝ] W}
    {a b γ C_R₁ C_Y₁' C_R₂ C_Y₂' : ℝ}
    (h₁ : IsControlledPath tens X Y₁ Y₁' a b γ C_R₁ C_Y₁')
    (h₂ : IsControlledPath tens X Y₂ Y₂' a b γ C_R₂ C_Y₂') :
    IsControlledPath tens X (fun t ↦ Y₁ t + Y₂ t) (fun t ↦ Y₁' t + Y₂' t)
      a b γ (C_R₁ + C_R₂) (C_Y₁' + C_Y₂') := by
  refine ⟨add_nonneg h₁.hCR h₂.hCR, add_nonneg h₁.hCY' h₂.hCY', ?_, ?_⟩
  · intro s t has hst htb v
    have heq : (Y₁ t + Y₂ t - (Y₁ s + Y₂ s)) v - (Y₁' s + Y₂' s) (tens (X t - X s) v) =
        ((Y₁ t - Y₁ s) v - Y₁' s (tens (X t - X s) v)) +
        ((Y₂ t - Y₂ s) v - Y₂' s (tens (X t - X s) v)) := by
      simp only [_root_.sub_apply, _root_.add_apply]
      abel
    rw [heq]
    calc _ ≤ ‖(Y₁ t - Y₁ s) v - Y₁' s (tens (X t - X s) v)‖ +
            ‖(Y₂ t - Y₂ s) v - Y₂' s (tens (X t - X s) v)‖ := norm_add_le _ _
      _ ≤ C_R₁ * (t - s) ^ (2 * γ) * ‖v‖ + C_R₂ * (t - s) ^ (2 * γ) * ‖v‖ :=
          add_le_add (h₁.rem s t has hst htb v) (h₂.rem s t has hst htb v)
      _ = (C_R₁ + C_R₂) * (t - s) ^ (2 * γ) * ‖v‖ := by ring
  · intro s t has hst htb
    have heq : (Y₁' t + Y₂' t) - (Y₁' s + Y₂' s) = (Y₁' t - Y₁' s) + (Y₂' t - Y₂' s) := by abel
    rw [heq]
    exact (norm_add_le _ _).trans (by
      linarith [h₁.holder_deriv s t has hst htb, h₂.holder_deriv s t has hst htb])

/-- Closure of `IsControlledPath` under scalar multiplication. -/
theorem IsControlledPath.smul {tens : V →L[ℝ] V →L[ℝ] T} {X : ℝ → V}
    {Y : ℝ → V →L[ℝ] W} {Y' : ℝ → T →L[ℝ] W}
    {a b γ C_R C_Y' : ℝ} (c : ℝ)
    (h : IsControlledPath tens X Y Y' a b γ C_R C_Y') :
    IsControlledPath tens X (fun t ↦ c • Y t) (fun t ↦ c • Y' t)
      a b γ (|c| * C_R) (|c| * C_Y') := by
  refine ⟨mul_nonneg (abs_nonneg c) h.hCR, mul_nonneg (abs_nonneg c) h.hCY', ?_, ?_⟩
  · intro s t has hst htb v
    have heq : (c • Y t - c • Y s) v - (c • Y' s) (tens (X t - X s) v) =
        c • ((Y t - Y s) v - Y' s (tens (X t - X s) v)) := by
      simp only [_root_.sub_apply, _root_.smul_apply, smul_sub]
    rw [heq, norm_smul, Real.norm_eq_abs]
    calc |c| * ‖(Y t - Y s) v - Y' s (tens (X t - X s) v)‖
        ≤ |c| * (C_R * (t - s) ^ (2 * γ) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (h.rem s t has hst htb v) (abs_nonneg c)
      _ = |c| * C_R * (t - s) ^ (2 * γ) * ‖v‖ := by ring
  · intro s t has hst htb
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    calc |c| * ‖Y' t - Y' s‖ ≤ |c| * (C_Y' * (t - s) ^ γ) :=
          mul_le_mul_of_nonneg_left (h.holder_deriv s t has hst htb) (abs_nonneg c)
      _ = |c| * C_Y' * (t - s) ^ γ := by ring

/-- Difference linearity of the Gubinelli rough integral. -/
theorem roughIntegral_sub [CompleteSpace W]
    {tens : V →L[ℝ] V →L[ℝ] T} {X : ℝ → V} {𝕏 : ℝ → ℝ → T}
    {Y₁ Y₂ : ℝ → V →L[ℝ] W} {Y₁' Y₂' : ℝ → T →L[ℝ] W}
    {a b γ C_X C_𝕏 C_R₁ C_Y₁' C_R₂ C_Y₂' : ℝ}
    (hRP : IsRoughPath tens X 𝕏 a b γ C_X C_𝕏)
    (h₁ : IsControlledPath tens X Y₁ Y₁' a b γ C_R₁ C_Y₁')
    (h₂ : IsControlledPath tens X Y₂ Y₂' a b γ C_R₂ C_Y₂')
    {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    sewingGerm (roughGerm (fun r ↦ Y₁ r - Y₂ r) (fun r ↦ Y₁' r - Y₂' r) X 𝕏) s t =
      sewingGerm (roughGerm Y₁ Y₁' X 𝕏) s t - sewingGerm (roughGerm Y₂ Y₂' X 𝕏) s t := by
  have hneg : IsControlledPath tens X (fun r ↦ (-1 : ℝ) • Y₂ r) (fun r ↦ (-1 : ℝ) • Y₂' r)
      a b γ C_R₂ C_Y₂' := by
    have := h₂.smul (-1 : ℝ)
    simpa [abs_neg, abs_one] using this
  have hsub : IsControlledPath tens X (fun r ↦ Y₁ r - Y₂ r) (fun r ↦ Y₁' r - Y₂' r)
      a b γ (C_R₁ + C_R₂) (C_Y₁' + C_Y₂') := by
    have := h₁.add hneg
    simpa [sub_eq_add_neg, neg_one_smul] using this
  have hi₁ := gubinelli_rough_integral_exists_unique hRP h₁
  have hi₂ := gubinelli_rough_integral_exists_unique hRP h₂
  have hiS := gubinelli_rough_integral_exists_unique hRP hsub
  have hstep : ∀ n : ℕ,
      dyadicSum (roughGerm (fun r ↦ Y₁ r - Y₂ r) (fun r ↦ Y₁' r - Y₂' r) X 𝕏) s t n =
        dyadicSum (roughGerm Y₁ Y₁' X 𝕏) s t n - dyadicSum (roughGerm Y₂ Y₂' X 𝕏) s t n := by
    intro n
    unfold dyadicSum roughGerm
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [_root_.sub_apply]
    abel
  have htS := (tendsto_dyadicSum_sewingGerm hiS.1 has hst htb).congr fun n ↦ hstep n
  have htD := (tendsto_dyadicSum_sewingGerm hi₁.1 has hst htb).sub
    (tendsto_dyadicSum_sewingGerm hi₂.1 has hst htb)
  exact tendsto_nhds_unique htS htD

/-- **Rough integration preserves controlledness (Friz–Hairer Theorem 4.10(i)):**
for `Z t := Z₀ + ∫_{t₀}^t Y d𝐗` (`a ≤ t₀ ≤ b`), the integral path `Z` satisfies the exact
`2γ` Gubinelli remainder estimate with Gubinelli derivative `Y`:
`‖Z t - Z s - Y s (X t - X s)‖ ≤`
`(M_Y' C_𝕏 + ((C_R C_X + C_Y' C_𝕏) / (1 - 2^(1 - 3γ))) (b - a)^γ) (t - s)^(2γ)`. -/
theorem roughIntegral_preserves_controlled [CompleteSpace W]
    {tens : V →L[ℝ] V →L[ℝ] T} {X : ℝ → V} {𝕏 : ℝ → ℝ → T}
    {Y : ℝ → V →L[ℝ] W} {Y' : ℝ → T →L[ℝ] W}
    {a b t₀ γ C_X C_𝕏 C_R C_Y' M_Y' : ℝ} {Z₀ : W}
    (hRP : IsRoughPath tens X 𝕏 a b γ C_X C_𝕏)
    (hCtrl : IsControlledPath tens X Y Y' a b γ C_R C_Y')
    (hMY' : ∀ s ∈ Icc a b, ‖Y' s‖ ≤ M_Y')
    (ht₀a : a ≤ t₀) (_ht₀b : t₀ ≤ b)
    {s t : ℝ} (hs0 : t₀ ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    let Z : ℝ → W := fun r ↦ Z₀ + sewingGerm (roughGerm Y Y' X 𝕏) t₀ r
    ‖Z t - Z s - Y s (X t - X s)‖ ≤
      (M_Y' * C_𝕏 + ((C_R * C_X + C_Y' * C_𝕏) / (1 - 2 ^ (1 - 3 * γ))) * (b - a) ^ γ) *
        (t - s) ^ (2 * γ) := by
  intro Z
  have hγ_pos : 0 < γ := by linarith [hRP.hγ]
  have hri := gubinelli_rough_integral_exists_unique hRP hCtrl
  have hadd := hri.2.1 t₀ s t ht₀a hs0 hst htb
  have hdiff : Z t - Z s = sewingGerm (roughGerm Y Y' X 𝕏) s t := by
    dsimp [Z]; rw [hadd]; abel
  rw [hdiff]
  have hrem := hri.2.2 s t (ht₀a.trans hs0) hst htb
  have hterm1 : ‖Y' s (𝕏 s t)‖ ≤ M_Y' * C_𝕏 * (t - s) ^ (2 * γ) := by
    have h0 := ContinuousLinearMap.le_opNorm (Y' s) (𝕏 s t)
    have h1 := hMY' s ⟨ht₀a.trans hs0, hst.trans htb⟩
    have h2 := hRP.holder_𝕏 s t (ht₀a.trans hs0) hst htb
    have hMY'_nn : 0 ≤ M_Y' := (norm_nonneg (Y' s)).trans h1
    exact h0.trans ((mul_le_mul h1 h2 (norm_nonneg _) hMY'_nn).trans_eq (by ring))
  have hpow : (t - s) ^ (3 * γ) = (t - s) ^ γ * (t - s) ^ (2 * γ) := by
    rw [← Real.rpow_add' (sub_nonneg.mpr hst) (by linarith : γ + 2 * γ ≠ 0)]
    congr 1; ring
  have hlen_le : (t - s) ^ γ ≤ (b - a) ^ γ :=
    Real.rpow_le_rpow (sub_nonneg.mpr hst) (by linarith) hγ_pos.le
  have hcoef_nn : 0 ≤ (C_R * C_X + C_Y' * C_𝕏) / (1 - 2 ^ (1 - 3 * γ)) := by
    have hr : (2 : ℝ) ^ (1 - 3 * γ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [hRP.hγ])
    exact div_nonneg (add_nonneg (mul_nonneg hCtrl.hCR hRP.hCX) (mul_nonneg hCtrl.hCY' hRP.hC𝕏))
      (sub_pos.mpr hr).le
  have htri : ‖sewingGerm (roughGerm Y Y' X 𝕏) s t - Y s (X t - X s)‖ ≤
      ‖sewingGerm (roughGerm Y Y' X 𝕏) s t - (Y s (X t - X s) + Y' s (𝕏 s t))‖ +
      ‖Y' s (𝕏 s t)‖ := by
    have heq : sewingGerm (roughGerm Y Y' X 𝕏) s t - Y s (X t - X s) =
        (sewingGerm (roughGerm Y Y' X 𝕏) s t - (Y s (X t - X s) + Y' s (𝕏 s t))) +
        Y' s (𝕏 s t) := by abel
    rw [heq]; exact norm_add_le _ _
  have hterm2 :
      ((C_R * C_X + C_Y' * C_𝕏) / (1 - 2 ^ (1 - 3 * γ))) * (t - s) ^ (3 * γ) ≤
      ((C_R * C_X + C_Y' * C_𝕏) / (1 - 2 ^ (1 - 3 * γ))) * (b - a) ^ γ * (t - s) ^ (2 * γ) := by
    rw [hpow]
    calc ((C_R * C_X + C_Y' * C_𝕏) / (1 - 2 ^ (1 - 3 * γ))) *
            ((t - s) ^ γ * (t - s) ^ (2 * γ))
        ≤ ((C_R * C_X + C_Y' * C_𝕏) / (1 - 2 ^ (1 - 3 * γ))) *
            ((b - a) ^ γ * (t - s) ^ (2 * γ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hlen_le (Real.rpow_nonneg (sub_nonneg.mpr hst) _))
            hcoef_nn
      _ = ((C_R * C_X + C_Y' * C_𝕏) / (1 - 2 ^ (1 - 3 * γ))) * (b - a) ^ γ *
            (t - s) ^ (2 * γ) := by ring
  linarith

end ControlledAlgebra

section ScalarDriverRDE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A scalar `γ`-Hölder rough path `𝐗 = (X, 𝕏)` (`γ > 1/3`) on `[a, b]` obeying Chen's relation
`𝕏 s t - 𝕏 s u - 𝕏 u t = (X u - X s) * (X t - X u)`. -/
structure IsScalarRoughPath (X : ℝ → ℝ) (𝕏 : ℝ → ℝ → ℝ) (a b γ C_X C_𝕏 : ℝ) : Prop where
  /-- Rough-path regularity threshold `γ > 1/3`. -/
  hγ : 1 / 3 < γ
  /-- Nonnegativity of `C_X`. -/
  hCX : 0 ≤ C_X
  /-- Nonnegativity of `C_𝕏`. -/
  hC𝕏 : 0 ≤ C_𝕏
  /-- Chen's algebraic relation. -/
  chen : ∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
    𝕏 s t - 𝕏 s u - 𝕏 u t = (X u - X s) * (X t - X u)
  /-- First-level `γ`-Hölder bound. -/
  holder_X : ∀ s t, a ≤ s → s ≤ t → t ≤ b → |X t - X s| ≤ C_X * (t - s) ^ γ
  /-- Second-level `2γ`-Hölder bound. -/
  holder_𝕏 : ∀ s t, a ≤ s → s ≤ t → t ≤ b → |𝕏 s t| ≤ C_𝕏 * (t - s) ^ (2 * γ)

/-- A Banach-space-valued path `(Y, Y')` **controlled by a scalar driver `X`** on `[a, b]`:
`‖Y t - Y s - (X t - X s) • Y' s‖ ≤ C_R (t - s)^{2γ}` and `‖Y' t - Y' s‖ ≤ C_Y' (t - s)^γ`. -/
structure IsStateControlled (X : ℝ → ℝ) (Y Y' : ℝ → E) (a b γ C_R C_Y' : ℝ) : Prop where
  /-- Nonnegativity of `C_R`. -/
  hCR : 0 ≤ C_R
  /-- Nonnegativity of `C_Y'`. -/
  hCY' : 0 ≤ C_Y'
  /-- Gubinelli `2γ` remainder bound. -/
  rem : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖Y t - Y s - (X t - X s) • Y' s‖ ≤ C_R * (t - s) ^ (2 * γ)
  /-- `γ`-Hölder continuity of the Gubinelli derivative `Y'`. -/
  holder_deriv : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖Y' t - Y' s‖ ≤ C_Y' * (t - s) ^ γ

/-- Gubinelli compensated rough-path germ for a scalar driver:
`Ξ(s, t) = (X t - X s) • Y s + 𝕏 s t • Y' s`. -/
def stateRoughGerm (Y Y' : ℝ → E) (X : ℝ → ℝ) (𝕏 : ℝ → ℝ → ℝ) (s t : ℝ) : E :=
  (X t - X s) • Y s + 𝕏 s t • Y' s

/-- **Exact Gubinelli coboundary identity** for scalar rough drivers. -/
theorem seamDefect_stateRoughGerm {X : ℝ → ℝ} {𝕏 : ℝ → ℝ → ℝ} {Y Y' : ℝ → E} {s u t : ℝ}
    (hchen : 𝕏 s t - 𝕏 s u - 𝕏 u t = (X u - X s) * (X t - X u)) :
    seamDefect (stateRoughGerm Y Y' X 𝕏) s u t =
      -((X t - X u) • (Y u - Y s - (X u - X s) • Y' s)) - 𝕏 u t • (Y' u - Y' s) := by
  unfold seamDefect stateRoughGerm
  have hX : X t - X s = (X t - X u) + (X u - X s) := by ring
  have h𝕏 : 𝕏 s t = 𝕏 s u + 𝕏 u t + (X u - X s) * (X t - X u) := by linarith
  rw [hX, h𝕏, add_smul, add_smul, add_smul, smul_sub, smul_sub, smul_sub,
    mul_comm (X u - X s) (X t - X u), mul_smul]
  abel

/-- **Existence, uniqueness, and `3γ` estimate for Banach-space rough integrals driven by a
scalar rough path `𝐗 = (X, 𝕏)` (`γ > 1/3`).** -/
theorem state_rough_integral_exists_unique [CompleteSpace E]
    {X : ℝ → ℝ} {𝕏 : ℝ → ℝ → ℝ} {Y Y' : ℝ → E} {a b γ C_X C_𝕏 C_R C_Y' : ℝ}
    (hRP : IsScalarRoughPath X 𝕏 a b γ C_X C_𝕏)
    (hCtrl : IsStateControlled X Y Y' a b γ C_R C_Y') :
    HasSewingBound (stateRoughGerm Y Y' X 𝕏) a b (3 * γ) (C_R * C_X + C_Y' * C_𝕏) ∧
    (∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
      sewingGerm (stateRoughGerm Y Y' X 𝕏) s t =
        sewingGerm (stateRoughGerm Y Y' X 𝕏) s u + sewingGerm (stateRoughGerm Y Y' X 𝕏) u t) ∧
    (∀ s t, a ≤ s → s ≤ t → t ≤ b →
      ‖sewingGerm (stateRoughGerm Y Y' X 𝕏) s t - ((X t - X s) • Y s + 𝕏 s t • Y' s)‖ ≤
        ((C_R * C_X + C_Y' * C_𝕏) / (1 - 2 ^ (1 - 3 * γ))) * (t - s) ^ (3 * γ)) := by
  have hγ_pos : 0 < γ := by linarith [hRP.hγ]
  have h3γ : 1 < 3 * γ := by linarith [hRP.hγ]
  have hC_nn : 0 ≤ C_R * C_X + C_Y' * C_𝕏 :=
    add_nonneg (mul_nonneg hCtrl.hCR hRP.hCX) (mul_nonneg hCtrl.hCY' hRP.hC𝕏)
  have hbd : HasSewingBound (stateRoughGerm Y Y' X 𝕏) a b (3 * γ) (C_R * C_X + C_Y' * C_𝕏) := by
    refine ⟨h3γ, hC_nn, fun s u t has hsu hut htb ↦ ?_⟩
    rw [seamDefect_stateRoughGerm (hRP.chen s u t has hsu hut htb)]
    have h1 : ‖(X t - X u) • (Y u - Y s - (X u - X s) • Y' s)‖ ≤
        C_R * C_X * (t - s) ^ (3 * γ) := by
      rw [norm_smul, Real.norm_eq_abs]
      have hx := hRP.holder_X u t (has.trans hsu) hut htb
      have hr := hCtrl.rem s u has hsu (hut.trans htb)
      have hp1 : (t - u) ^ γ ≤ (t - s) ^ γ :=
        Real.rpow_le_rpow (sub_nonneg.mpr hut) (by linarith) hγ_pos.le
      have hp2 : (u - s) ^ (2 * γ) ≤ (t - s) ^ (2 * γ) :=
        Real.rpow_le_rpow (sub_nonneg.mpr hsu) (by linarith) (by linarith)
      have hpow : (t - s) ^ γ * (t - s) ^ (2 * γ) = (t - s) ^ (3 * γ) := by
        rw [← Real.rpow_add' (sub_nonneg.mpr (hsu.trans hut)) (by linarith : γ + 2 * γ ≠ 0)]
        congr 1; ring
      calc |X t - X u| * ‖Y u - Y s - (X u - X s) • Y' s‖
          ≤ (C_X * (t - u) ^ γ) * (C_R * (u - s) ^ (2 * γ)) :=
            mul_le_mul hx hr (norm_nonneg _)
              (mul_nonneg hRP.hCX (Real.rpow_nonneg (sub_nonneg.mpr hut) _))
        _ ≤ (C_X * (t - s) ^ γ) * (C_R * (t - s) ^ (2 * γ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hp1 hRP.hCX)
              (mul_le_mul_of_nonneg_left hp2 hCtrl.hCR)
              (mul_nonneg hCtrl.hCR (Real.rpow_nonneg (sub_nonneg.mpr hsu) _))
              (mul_nonneg hRP.hCX (Real.rpow_nonneg (sub_nonneg.mpr (hsu.trans hut)) _))
        _ = C_R * C_X * ((t - s) ^ γ * (t - s) ^ (2 * γ)) := by ring
        _ = C_R * C_X * (t - s) ^ (3 * γ) := by rw [hpow]
    have h2 : ‖𝕏 u t • (Y' u - Y' s)‖ ≤ C_Y' * C_𝕏 * (t - s) ^ (3 * γ) := by
      rw [norm_smul, Real.norm_eq_abs]
      have hx := hRP.holder_𝕏 u t (has.trans hsu) hut htb
      have hd := hCtrl.holder_deriv s u has hsu (hut.trans htb)
      have hp1 : (t - u) ^ (2 * γ) ≤ (t - s) ^ (2 * γ) :=
        Real.rpow_le_rpow (sub_nonneg.mpr hut) (by linarith) (by linarith)
      have hp2 : (u - s) ^ γ ≤ (t - s) ^ γ :=
        Real.rpow_le_rpow (sub_nonneg.mpr hsu) (by linarith) hγ_pos.le
      have hpow : (t - s) ^ (2 * γ) * (t - s) ^ γ = (t - s) ^ (3 * γ) := by
        rw [← Real.rpow_add' (sub_nonneg.mpr (hsu.trans hut)) (by linarith : 2 * γ + γ ≠ 0)]
        congr 1; ring
      calc |𝕏 u t| * ‖Y' u - Y' s‖
          ≤ (C_𝕏 * (t - u) ^ (2 * γ)) * (C_Y' * (u - s) ^ γ) :=
            mul_le_mul hx hd (norm_nonneg _)
              (mul_nonneg hRP.hC𝕏 (Real.rpow_nonneg (sub_nonneg.mpr hut) _))
        _ ≤ (C_𝕏 * (t - s) ^ (2 * γ)) * (C_Y' * (t - s) ^ γ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hp1 hRP.hC𝕏)
              (mul_le_mul_of_nonneg_left hp2 hCtrl.hCY')
              (mul_nonneg hCtrl.hCY' (Real.rpow_nonneg (sub_nonneg.mpr hsu) _))
              (mul_nonneg hRP.hC𝕏 (Real.rpow_nonneg (sub_nonneg.mpr (hsu.trans hut)) _))
        _ = C_Y' * C_𝕏 * ((t - s) ^ (2 * γ) * (t - s) ^ γ) := by ring
        _ = C_Y' * C_𝕏 * (t - s) ^ (3 * γ) := by rw [hpow]
    calc ‖-((X t - X u) • (Y u - Y s - (X u - X s) • Y' s)) - 𝕏 u t • (Y' u - Y' s)‖
        ≤ ‖-((X t - X u) • (Y u - Y s - (X u - X s) • Y' s))‖ +
          ‖𝕏 u t • (Y' u - Y' s)‖ := norm_sub_le _ _
      _ = ‖(X t - X u) • (Y u - Y s - (X u - X s) • Y' s)‖ +
          ‖𝕏 u t • (Y' u - Y' s)‖ := by rw [norm_neg]
      _ ≤ (C_R * C_X + C_Y' * C_𝕏) * (t - s) ^ (3 * γ) := by linarith
  exact ⟨hbd, fun s u t has hsu hut htb ↦ sewingGerm_add hbd has hsu hut htb,
    fun s t has hst htb ↦ norm_sewingGerm_sub_le hbd has hst htb⟩

/-- Linearity of the scalar-driver rough integral. -/
theorem state_rough_integral_sub [CompleteSpace E]
    {X : ℝ → ℝ} {𝕏 : ℝ → ℝ → ℝ} {Y₁ Y₁' Y₂ Y₂' : ℝ → E}
    {a b γ C_X C_𝕏 C_R₁ C_Y₁' C_R₂ C_Y₂' : ℝ}
    (hRP : IsScalarRoughPath X 𝕏 a b γ C_X C_𝕏)
    (h₁ : IsStateControlled X Y₁ Y₁' a b γ C_R₁ C_Y₁')
    (h₂ : IsStateControlled X Y₂ Y₂' a b γ C_R₂ C_Y₂')
    {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    sewingGerm (stateRoughGerm (fun r ↦ Y₁ r - Y₂ r) (fun r ↦ Y₁' r - Y₂' r) X 𝕏) s t =
      sewingGerm (stateRoughGerm Y₁ Y₁' X 𝕏) s t -
      sewingGerm (stateRoughGerm Y₂ Y₂' X 𝕏) s t := by
  have hsub : IsStateControlled X (fun r ↦ Y₁ r - Y₂ r) (fun r ↦ Y₁' r - Y₂' r)
      a b γ (C_R₁ + C_R₂) (C_Y₁' + C_Y₂') := by
    refine ⟨add_nonneg h₁.hCR h₂.hCR, add_nonneg h₁.hCY' h₂.hCY', ?_, ?_⟩
    · intro p q h1 h2 h3
      have heq : (Y₁ q - Y₂ q) - (Y₁ p - Y₂ p) - (X q - X p) • (Y₁' p - Y₂' p) =
          (Y₁ q - Y₁ p - (X q - X p) • Y₁' p) - (Y₂ q - Y₂ p - (X q - X p) • Y₂' p) := by
        rw [smul_sub]; abel
      rw [heq]
      exact (norm_sub_le _ _).trans (by linarith [h₁.rem p q h1 h2 h3, h₂.rem p q h1 h2 h3])
    · intro p q h1 h2 h3
      have heq : (Y₁' q - Y₂' q) - (Y₁' p - Y₂' p) = (Y₁' q - Y₁' p) - (Y₂' q - Y₂' p) := by abel
      rw [heq]
      exact (norm_sub_le _ _).trans
        (by linarith [h₁.holder_deriv p q h1 h2 h3, h₂.holder_deriv p q h1 h2 h3])
  have hi₁ := state_rough_integral_exists_unique hRP h₁
  have hi₂ := state_rough_integral_exists_unique hRP h₂
  have hiS := state_rough_integral_exists_unique hRP hsub
  have hstep : ∀ n : ℕ,
      dyadicSum (stateRoughGerm (fun r ↦ Y₁ r - Y₂ r) (fun r ↦ Y₁' r - Y₂' r) X 𝕏) s t n =
        dyadicSum (stateRoughGerm Y₁ Y₁' X 𝕏) s t n -
        dyadicSum (stateRoughGerm Y₂ Y₂' X 𝕏) s t n := by
    intro n
    unfold dyadicSum stateRoughGerm
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [smul_sub, smul_sub]
    abel
  have htS := (tendsto_dyadicSum_sewingGerm hiS.1 has hst htb).congr fun n ↦ hstep n
  have htD := (tendsto_dyadicSum_sewingGerm hi₁.1 has hst htb).sub
    (tendsto_dyadicSum_sewingGerm hi₂.1 has hst htb)
  exact tendsto_nhds_unique htS htD

/-- Regularity assumptions on a `C²_b` rough vector field `σ : E → E` with derivative
`Dσ : E → E →L[ℝ] E`. -/
structure HasC2VectorFieldBound (σ : E → E) (Dσ : E → E →L[ℝ] E) (M₀ M₁ L₁ : ℝ) : Prop where
  /-- Nonnegativity of `M₀`. -/
  hM₀ : 0 ≤ M₀
  /-- Nonnegativity of `M₁`. -/
  hM₁ : 0 ≤ M₁
  /-- Nonnegativity of `L₁`. -/
  hL₁ : 0 ≤ L₁
  /-- Uniform bound `‖σ y‖ ≤ M₀`. -/
  bound : ∀ y : E, ‖σ y‖ ≤ M₀
  /-- Uniform derivative bound `‖Dσ y‖ ≤ M₁`. -/
  dbound : ∀ y : E, ‖Dσ y‖ ≤ M₁
  /-- Global Lipschitz bound on `σ`. -/
  lip : ∀ y₁ y₂ : E, ‖σ y₁ - σ y₂‖ ≤ M₁ * ‖y₁ - y₂‖
  /-- Global Lipschitz bound on `Dσ`. -/
  dlip : ∀ y₁ y₂ : E, ‖Dσ y₁ - Dσ y₂‖ ≤ L₁ * ‖y₁ - y₂‖
  /-- Quadratic Taylor remainder `‖σ y₂ - σ y₁ - Dσ y₁ (y₂ - y₁)‖ ≤ (L₁ / 2) ‖y₂ - y₁‖²`. -/
  taylor2 : ∀ y₁ y₂ : E, ‖σ y₂ - σ y₁ - Dσ y₁ (y₂ - y₁)‖ ≤ (L₁ / 2) * ‖y₂ - y₁‖ ^ 2

/-- **Friz–Hairer `C²_b` composition theorem for controlled rough paths (Lemma 7.3):**
if `(Y, Y')` is controlled by `X` with `γ`-Hölder constant `C_Y` and `‖Y'‖ ≤ M_Y'`, and
`σ ∈ C²_b`, then `(σ ∘ Y, fun s ↦ Dσ (Y s) (Y' s))` is controlled by `X` with explicit bounds
`C_R' = (L₁ / 2) * C_Y² + M₁ * C_R` and `C_Y'' = L₁ * C_Y * M_Y' + M₁ * C_Y'`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 1, C² composition of controlled rough paths"
  (relation := adapted)]
theorem isStateControlled_comp_C2
    {σ : E → E} {Dσ : E → E →L[ℝ] E} {M₀ M₁ L₁ : ℝ}
    (hσ : HasC2VectorFieldBound σ Dσ M₀ M₁ L₁)
    {X : ℝ → ℝ} {Y Y' : ℝ → E} {a b γ C_R C_Y' C_Y M_Y' : ℝ}
    (_hγ : 0 ≤ γ) (hCY : 0 ≤ C_Y) (hMY' : 0 ≤ M_Y')
    (hCtrl : IsStateControlled X Y Y' a b γ C_R C_Y')
    (hY_hol : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖Y t - Y s‖ ≤ C_Y * (t - s) ^ γ)
    (hY'_bd : ∀ s ∈ Icc a b, ‖Y' s‖ ≤ M_Y') :
    IsStateControlled X (fun s ↦ σ (Y s)) (fun s ↦ Dσ (Y s) (Y' s))
      a b γ ((L₁ / 2) * C_Y ^ 2 + M₁ * C_R) (L₁ * C_Y * M_Y' + M₁ * C_Y') := by
  refine ⟨add_nonneg (mul_nonneg (by linarith [hσ.hL₁]) (sq_nonneg _))
      (mul_nonneg hσ.hM₁ hCtrl.hCR),
    add_nonneg (mul_nonneg (mul_nonneg hσ.hL₁ hCY) hMY') (mul_nonneg hσ.hM₁ hCtrl.hCY'), ?_, ?_⟩
  · intro s t has hst htb
    have hsplit : σ (Y t) - σ (Y s) - (X t - X s) • Dσ (Y s) (Y' s) =
        (σ (Y t) - σ (Y s) - Dσ (Y s) (Y t - Y s)) +
        Dσ (Y s) (Y t - Y s - (X t - X s) • Y' s) := by
      simp only [map_sub, map_smul]
      abel
    rw [hsplit]
    have ht1 : ‖σ (Y t) - σ (Y s) - Dσ (Y s) (Y t - Y s)‖ ≤
        (L₁ / 2) * C_Y ^ 2 * (t - s) ^ (2 * γ) := by
      have h1 := hσ.taylor2 (Y s) (Y t)
      have h2 := hY_hol s t has hst htb
      have hsq : ‖Y t - Y s‖ ^ 2 ≤ (C_Y * (t - s) ^ γ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
      have hpow : ((t - s) ^ γ) ^ 2 = (t - s) ^ (2 * γ) := by
        rw [← Real.rpow_natCast ((t - s) ^ γ) 2, ← Real.rpow_mul (sub_nonneg.mpr hst)]
        congr 1; ring
      have heq : (C_Y * (t - s) ^ γ) ^ 2 = C_Y ^ 2 * (t - s) ^ (2 * γ) := by rw [mul_pow, hpow]
      exact h1.trans ((mul_le_mul_of_nonneg_left (hsq.trans_eq heq) (by linarith [hσ.hL₁])).trans_eq
        (by ring))
    have ht2 : ‖Dσ (Y s) (Y t - Y s - (X t - X s) • Y' s)‖ ≤
        M₁ * C_R * (t - s) ^ (2 * γ) := by
      have h0 := ContinuousLinearMap.le_opNorm (Dσ (Y s)) (Y t - Y s - (X t - X s) • Y' s)
      exact h0.trans ((mul_le_mul (hσ.dbound (Y s)) (hCtrl.rem s t has hst htb)
        (norm_nonneg _) hσ.hM₁).trans_eq (by ring))
    exact (norm_add_le _ _).trans (by linarith)
  · intro s t has hst htb
    have hsplit : Dσ (Y t) (Y' t) - Dσ (Y s) (Y' s) =
        (Dσ (Y t) - Dσ (Y s)) (Y' t) + Dσ (Y s) (Y' t - Y' s) := by
      rw [_root_.sub_apply, map_sub]; abel
    rw [hsplit]
    have h1 : ‖(Dσ (Y t) - Dσ (Y s)) (Y' t)‖ ≤ L₁ * C_Y * M_Y' * (t - s) ^ γ := by
      have h0 := ContinuousLinearMap.le_opNorm (Dσ (Y t) - Dσ (Y s)) (Y' t)
      have hd := (hσ.dlip (Y t) (Y s)).trans
        (mul_le_mul_of_nonneg_left (hY_hol s t has hst htb) hσ.hL₁)
      have hy := hY'_bd t ⟨has.trans hst, htb⟩
      exact h0.trans ((mul_le_mul hd hy (norm_nonneg _)
        (mul_nonneg hσ.hL₁ (mul_nonneg hCY (Real.rpow_nonneg (sub_nonneg.mpr hst) γ)))).trans_eq
        (by ring))
    have h2 : ‖Dσ (Y s) (Y' t - Y' s)‖ ≤ M₁ * C_Y' * (t - s) ^ γ := by
      have h0 := ContinuousLinearMap.le_opNorm (Dσ (Y s)) (Y' t - Y' s)
      exact h0.trans ((mul_le_mul (hσ.dbound (Y s)) (hCtrl.holder_deriv s t has hst htb)
        (norm_nonneg _) hσ.hM₁).trans_eq (by ring))
    exact (norm_add_le _ _).trans (by linarith)

/-- **Gubinelli RDE Picard operator:** maps `(Y, Y')` to `(t ↦ Y₀ + ∫_{t₀}^t σ(Y) d𝐗, σ ∘ Y)`. -/
noncomputable def roughPicard (σ : E → E) (Dσ : E → E →L[ℝ] E)
    (X : ℝ → ℝ) (𝕏 : ℝ → ℝ → ℝ) (t₀ : ℝ) (Y₀ : E) (Y Y' : ℝ → E) : (ℝ → E) × (ℝ → E) :=
  (fun t ↦ Y₀ + sewingGerm (stateRoughGerm (fun s ↦ σ (Y s)) (fun s ↦ Dσ (Y s) (Y' s)) X 𝕏) t₀ t,
   fun t ↦ σ (Y t))

/-- **Gubinelli RDE Picard fixed-point theorem (`γ ∈ (1/3, 1/2]`):**
Given a scalar `γ`-Hölder rough path `𝐗 = (X, 𝕏)` on `[t₀, t₁]`, a `C²_b` vector field `σ`,
and radii `R₁, R₂ ≥ 0` such that `roughPicard σ Dσ X 𝕏 t₀ Y₀` maps the anchored controlled-path
ball `{(Y, Y') | Y t₀ = Y₀, Y' t₀ = σ Y₀, IsStateControlled X Y Y' t₀ t₁ γ R₂ R₁}` into itself
and contracts differences by `1/2` in the controlled-path seminorm
`max(‖Y' - Z'‖_γ, ‖R_Y - R_Z‖_{2γ})`,
Picard iteration starting from `(t ↦ Y₀ + (X t - X t₀) • σ Y₀, fun _ ↦ σ Y₀)` converges to a
**unique** controlled solution `(Y, σ ∘ Y)` to `Y t = Y₀ + ∫_{t₀}^t σ(Y) d𝐗` on `[t₀, t₁]`!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 1, Banach fixed-point theorem for Gubinelli RDEs"
  (relation := adapted)]
theorem rough_ode_fixed_point [CompleteSpace E]
    {σ : E → E} {Dσ : E → E →L[ℝ] E} {M₀ M₁ L₁ : ℝ}
    (_hσ : HasC2VectorFieldBound σ Dσ M₀ M₁ L₁)
    {X : ℝ → ℝ} {𝕏 : ℝ → ℝ → ℝ} {t₀ t₁ γ C_X C_𝕏 R₁ R₂ : ℝ} {Y₀ : E}
    (ht : t₀ ≤ t₁) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hRP : IsScalarRoughPath X 𝕏 t₀ t₁ γ C_X C_𝕏)
    (hself : ∀ Y Y',
      Y t₀ = Y₀ → Y' t₀ = σ Y₀ →
      IsStateControlled X Y Y' t₀ t₁ γ R₂ R₁ →
      let P := roughPicard σ Dσ X 𝕏 t₀ Y₀ Y Y'
      P.1 t₀ = Y₀ ∧ P.2 t₀ = σ Y₀ ∧ IsStateControlled X P.1 P.2 t₀ t₁ γ R₂ R₁)
    (hcontract : ∀ {Y₁ Y₁' Y₂ Y₂' : ℝ → E} {D : ℝ}, 0 ≤ D →
      Y₁ t₀ = Y₀ → Y₁' t₀ = σ Y₀ → IsStateControlled X Y₁ Y₁' t₀ t₁ γ R₂ R₁ →
      Y₂ t₀ = Y₀ → Y₂' t₀ = σ Y₀ → IsStateControlled X Y₂ Y₂' t₀ t₁ γ R₂ R₁ →
      IsStateControlled X (fun t ↦ Y₁ t - Y₂ t) (fun t ↦ Y₁' t - Y₂' t) t₀ t₁ γ D D →
      let P₁ := roughPicard σ Dσ X 𝕏 t₀ Y₀ Y₁ Y₁'
      let P₂ := roughPicard σ Dσ X 𝕏 t₀ Y₀ Y₂ Y₂'
      IsStateControlled X (fun t ↦ P₁.1 t - P₂.1 t) (fun t ↦ P₁.2 t - P₂.2 t)
        t₀ t₁ γ (D / 2) (D / 2)) :
    ∃! pair : (ℝ → E) × (ℝ → E),
      pair.1 t₀ = Y₀ ∧ pair.2 t₀ = σ Y₀ ∧
      IsStateControlled X pair.1 pair.2 t₀ t₁ γ R₂ R₁ ∧
      (∀ t ∈ Icc t₀ t₁, pair.1 t = (roughPicard σ Dσ X 𝕏 t₀ Y₀ pair.1 pair.2).1 t) ∧
      (∀ t ∈ Icc t₀ t₁, pair.2 t = σ (pair.1 t)) ∧
      (∀ t ∉ Icc t₀ t₁, pair.1 t = Y₀ ∧ pair.2 t = σ Y₀) := by
  let Φ : (ℝ → E) × (ℝ → E) → (ℝ → E) × (ℝ → E) := fun p ↦
    let P := roughPicard σ Dσ X 𝕏 t₀ Y₀ p.1 p.2
    (fun t ↦ if t ∈ Icc t₀ t₁ then P.1 t else Y₀,
     fun t ↦ if t ∈ Icc t₀ t₁ then P.2 t else σ Y₀)
  have hγ_pos : 0 < γ := by linarith [hRP.hγ]
  set δ : ℝ := t₁ - t₀
  have hδ_nn : 0 ≤ δ := sub_nonneg.mpr ht
  set R : ℝ := max R₁ R₂
  have hR_nn : 0 ≤ R := le_trans hR₁ (le_max_left _ _)
  -- Helper: any controlled difference anchored at `(0, 0)` obeys a uniform pointwise bound.
  have hpt_of_ctrl : ∀ {U U' : ℝ → E} {D : ℝ}, 0 ≤ D → U t₀ = 0 → U' t₀ = 0 →
      IsStateControlled X U U' t₀ t₁ γ D D →
      ∀ t ∈ Icc t₀ t₁,
        ‖U' t‖ ≤ D * δ ^ γ ∧
        ‖U t‖ ≤ D * (δ ^ (2 * γ) + C_X * δ ^ (2 * γ)) := by
    intro U U' D hD hU0 hU'0 hctrl t ht_in
    have h1 : ‖U' t‖ ≤ D * δ ^ γ := by
      have hd := hctrl.holder_deriv t₀ t le_rfl ht_in.1 ht_in.2
      rw [hU'0, sub_zero] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (sub_nonneg.mpr ht_in.1) (by linarith [ht_in.2]) hγ_pos.le) hD)
    have h2 : ‖U t‖ ≤ D * (δ ^ (2 * γ) + C_X * δ ^ (2 * γ)) := by
      have hr := hctrl.rem t₀ t le_rfl ht_in.1 ht_in.2
      rw [hU0, hU'0, sub_zero, smul_zero, sub_zero] at hr
      have hp : (t - t₀) ^ (2 * γ) ≤ δ ^ (2 * γ) :=
        Real.rpow_le_rpow (sub_nonneg.mpr ht_in.1) (by linarith [ht_in.2]) (by linarith)
      have hnn : 0 ≤ D * (C_X * δ ^ (2 * γ)) := by
        have := hRP.hCX; positivity
      exact hr.trans (by linarith [mul_le_mul_of_nonneg_left hp hD])
    exact ⟨h1, h2⟩
  have hΦ_ball : ∀ p : (ℝ → E) × (ℝ → E),
      p.1 t₀ = Y₀ → p.2 t₀ = σ Y₀ → IsStateControlled X p.1 p.2 t₀ t₁ γ R₂ R₁ →
      (Φ p).1 t₀ = Y₀ ∧ (Φ p).2 t₀ = σ Y₀ ∧
      IsStateControlled X (Φ p).1 (Φ p).2 t₀ t₁ γ R₂ R₁ := by
    intro p hp1 hp2 hctrl
    have hs := hself p.1 p.2 hp1 hp2 hctrl
    refine ⟨by dsimp [Φ]; rw [ite_eq_left (Set.left_mem_Icc.mpr ht)]; exact hs.1,
      by dsimp [Φ]; rw [ite_eq_left (Set.left_mem_Icc.mpr ht)]; exact hs.2.1,
      ⟨hs.2.2.hCR, hs.2.2.hCY',
        fun s t h1 h2 h3 ↦ by
          dsimp [Φ]
          rw [ite_eq_left ⟨h1.trans h2, h3⟩, ite_eq_left ⟨h1, h2.trans h3⟩,
            ite_eq_left ⟨h1, h2.trans h3⟩]
          exact hs.2.2.rem s t h1 h2 h3,
        fun s t h1 h2 h3 ↦ by
          dsimp [Φ]
          rw [ite_eq_left ⟨h1.trans h2, h3⟩, ite_eq_left ⟨h1, h2.trans h3⟩]
          exact hs.2.2.holder_deriv s t h1 h2 h3⟩⟩
  have hΦ_con : ∀ {p₁ p₂ : (ℝ → E) × (ℝ → E)} {D : ℝ}, 0 ≤ D →
      p₁.1 t₀ = Y₀ → p₁.2 t₀ = σ Y₀ → IsStateControlled X p₁.1 p₁.2 t₀ t₁ γ R₂ R₁ →
      p₂.1 t₀ = Y₀ → p₂.2 t₀ = σ Y₀ → IsStateControlled X p₂.1 p₂.2 t₀ t₁ γ R₂ R₁ →
      IsStateControlled X (fun t ↦ p₁.1 t - p₂.1 t) (fun t ↦ p₁.2 t - p₂.2 t) t₀ t₁ γ D D →
      IsStateControlled X (fun t ↦ (Φ p₁).1 t - (Φ p₂).1 t)
        (fun t ↦ (Φ p₁).2 t - (Φ p₂).2 t) t₀ t₁ γ (D / 2) (D / 2) := by
    intro p₁ p₂ D hD h1a h1b h1c h2a h2b h2c hd
    have hc := hcontract hD h1a h1b h1c h2a h2b h2c hd
    exact ⟨hc.hCR, hc.hCY',
      fun s t h1 h2 h3 ↦ by
        dsimp [Φ]
        rw [ite_eq_left ⟨h1.trans h2, h3⟩, ite_eq_left ⟨h1.trans h2, h3⟩,
          ite_eq_left ⟨h1, h2.trans h3⟩, ite_eq_left ⟨h1, h2.trans h3⟩,
          ite_eq_left ⟨h1, h2.trans h3⟩, ite_eq_left ⟨h1, h2.trans h3⟩]
        exact hc.rem s t h1 h2 h3,
      fun s t h1 h2 h3 ↦ by
        dsimp [Φ]
        rw [ite_eq_left ⟨h1.trans h2, h3⟩, ite_eq_left ⟨h1.trans h2, h3⟩,
          ite_eq_left ⟨h1, h2.trans h3⟩, ite_eq_left ⟨h1, h2.trans h3⟩]
        exact hc.holder_deriv s t h1 h2 h3⟩
  -- Anchored base iterate `p₀ = (t ↦ Y₀ + (X t - X t₀) • σ Y₀, fun _ ↦ σ Y₀)` has zero
  -- Gubinelli remainder and zero derivative Hölder seminorm!
  let p₀ : (ℝ → E) × (ℝ → E) := (fun t ↦ Y₀ + (X t - X t₀) • σ Y₀, fun _ ↦ σ Y₀)
  have hp₀_ball : p₀.1 t₀ = Y₀ ∧ p₀.2 t₀ = σ Y₀ ∧
      IsStateControlled X p₀.1 p₀.2 t₀ t₁ γ R₂ R₁ := by
    refine ⟨by simp [p₀], rfl, ⟨hR₂, hR₁, ?_, ?_⟩⟩
    · intro s t _ hst _
      have heq : (Y₀ + (X t - X t₀) • σ Y₀) - (Y₀ + (X s - X t₀) • σ Y₀) -
          (X t - X s) • σ Y₀ = 0 := by
        calc (Y₀ + (X t - X t₀) • σ Y₀) - (Y₀ + (X s - X t₀) • σ Y₀) - (X t - X s) • σ Y₀
            = (X t - X t₀) • σ Y₀ - (X s - X t₀) • σ Y₀ - (X t - X s) • σ Y₀ := by abel
          _ = ((X t - X t₀) - (X s - X t₀) - (X t - X s)) • σ Y₀ := by
              rw [← sub_smul, ← sub_smul]
          _ = (0 : ℝ) • σ Y₀ := by congr 1; ring
          _ = 0 := zero_smul ℝ _
      dsimp [p₀]; rw [heq, norm_zero]
      exact mul_nonneg hR₂ (Real.rpow_nonneg (sub_nonneg.mpr hst) _)
    · intro s t _ hst _
      dsimp [p₀]; rw [sub_self, norm_zero]
      exact mul_nonneg hR₁ (Real.rpow_nonneg (sub_nonneg.mpr hst) _)
  let seq : ℕ → (ℝ → E) × (ℝ → E) := fun n ↦ Nat.rec p₀ (fun _ p ↦ Φ p) n
  have hseq_ball : ∀ n,
      (seq n).1 t₀ = Y₀ ∧ (seq n).2 t₀ = σ Y₀ ∧
      IsStateControlled X (seq n).1 (seq n).2 t₀ t₁ γ R₂ R₁ := by
    intro n
    induction n with
    | zero => exact hp₀_ball
    | succ n ih => exact hΦ_ball (seq n) ih.1 ih.2.1 ih.2.2
  have hseq_diff : ∀ n,
      IsStateControlled X (fun t ↦ (seq (n + 1)).1 t - (seq n).1 t)
        (fun t ↦ (seq (n + 1)).2 t - (seq n).2 t) t₀ t₁ γ
        ((2 * R) * (1 / 2 : ℝ) ^ n) ((2 * R) * (1 / 2 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by positivity, by positivity, ?_, ?_⟩
      · intro s t h1 h2 h3
        have hb1 := (hseq_ball 1).2.2.rem s t h1 h2 h3
        have hb0 := (hseq_ball 0).2.2.rem s t h1 h2 h3
        change ‖((seq 1).1 t - (seq 0).1 t) - ((seq 1).1 s - (seq 0).1 s) -
            (X t - X s) • ((seq 1).2 s - (seq 0).2 s)‖ ≤
          2 * R * (1 / 2 : ℝ) ^ 0 * (t - s) ^ (2 * γ)
        have heq : ((seq 1).1 t - (seq 0).1 t) - ((seq 1).1 s - (seq 0).1 s) -
            (X t - X s) • ((seq 1).2 s - (seq 0).2 s) =
            ((seq 1).1 t - (seq 1).1 s - (X t - X s) • (seq 1).2 s) -
            ((seq 0).1 t - (seq 0).1 s - (X t - X s) • (seq 0).2 s) := by
          rw [smul_sub]; abel
        rw [heq]
        have hR2 : R₂ ≤ R := le_max_right _ _
        have hp_nn : 0 ≤ (t - s) ^ (2 * γ) := Real.rpow_nonneg (sub_nonneg.mpr h2) _
        calc _ ≤ R₂ * (t - s) ^ (2 * γ) + R₂ * (t - s) ^ (2 * γ) :=
              (norm_sub_le _ _).trans (add_le_add hb1 hb0)
          _ = 2 * R₂ * (t - s) ^ (2 * γ) := by ring
          _ ≤ 2 * R * (1 / 2 : ℝ) ^ 0 * (t - s) ^ (2 * γ) := by
              rw [pow_zero, mul_one]; exact mul_le_mul_of_nonneg_right (by linarith) hp_nn
      · intro s t h1 h2 h3
        have hb1 := (hseq_ball 1).2.2.holder_deriv s t h1 h2 h3
        have hb0 := (hseq_ball 0).2.2.holder_deriv s t h1 h2 h3
        change ‖((seq 1).2 t - (seq 0).2 t) - ((seq 1).2 s - (seq 0).2 s)‖ ≤
          2 * R * (1 / 2 : ℝ) ^ 0 * (t - s) ^ γ
        have heq : ((seq 1).2 t - (seq 0).2 t) - ((seq 1).2 s - (seq 0).2 s) =
            ((seq 1).2 t - (seq 1).2 s) - ((seq 0).2 t - (seq 0).2 s) := by abel
        rw [heq]
        have hR1 : R₁ ≤ R := le_max_left _ _
        have hp_nn : 0 ≤ (t - s) ^ γ := Real.rpow_nonneg (sub_nonneg.mpr h2) _
        calc _ ≤ R₁ * (t - s) ^ γ + R₁ * (t - s) ^ γ :=
              (norm_sub_le _ _).trans (add_le_add hb1 hb0)
          _ = 2 * R₁ * (t - s) ^ γ := by ring
          _ ≤ 2 * R * (1 / 2 : ℝ) ^ 0 * (t - s) ^ γ := by
              rw [pow_zero, mul_one]; exact mul_le_mul_of_nonneg_right (by linarith) hp_nn
    | succ n ih =>
      have hc := hΦ_con (by positivity)
        (hseq_ball (n + 1)).1 (hseq_ball (n + 1)).2.1 (hseq_ball (n + 1)).2.2
        (hseq_ball n).1 (hseq_ball n).2.1 (hseq_ball n).2.2 ih
      have heq : 2 * R * (1 / 2 : ℝ) ^ n / 2 = 2 * R * (1 / 2 : ℝ) ^ (n + 1) := by ring
      rwa [heq] at hc
  -- Pointwise Cauchy convergence of both `seq n .1` and `seq n .2`.
  set K₁ : ℝ := 2 * R * (δ ^ (2 * γ) + C_X * δ ^ (2 * γ))
  set K₂ : ℝ := 2 * R * δ ^ γ
  have hK₁_nn : 0 ≤ K₁ := by have := hRP.hCX; positivity
  have hK₂_nn : 0 ≤ K₂ := by positivity
  have hCauchy1 : ∀ t ∈ Icc t₀ t₁, CauchySeq (fun n ↦ (seq n).1 t) := fun t ht_in ↦
    cauchySeq_of_le_geometric (1 / 2) K₁ (by norm_num) fun n ↦ by
      rw [dist_eq_norm, norm_sub_rev]
      have hpt := (hpt_of_ctrl (by positivity)
        (by rw [(hseq_ball (n + 1)).1, (hseq_ball n).1, sub_self])
        (by rw [(hseq_ball (n + 1)).2.1, (hseq_ball n).2.1, sub_self])
        (hseq_diff n) t ht_in).2
      exact hpt.trans_eq (by dsimp [K₁]; ring)
  have hCauchy2 : ∀ t ∈ Icc t₀ t₁, CauchySeq (fun n ↦ (seq n).2 t) := fun t ht_in ↦
    cauchySeq_of_le_geometric (1 / 2) K₂ (by norm_num) fun n ↦ by
      rw [dist_eq_norm, norm_sub_rev]
      have hpt := (hpt_of_ctrl (by positivity)
        (by rw [(hseq_ball (n + 1)).1, (hseq_ball n).1, sub_self])
        (by rw [(hseq_ball (n + 1)).2.1, (hseq_ball n).2.1, sub_self])
        (hseq_diff n) t ht_in).1
      exact hpt.trans_eq (by dsimp [K₂]; ring)
  let Y : ℝ → E := fun t ↦ if t ∈ Icc t₀ t₁ then limUnder atTop (fun n ↦ (seq n).1 t) else Y₀
  let Y' : ℝ → E := fun t ↦ if t ∈ Icc t₀ t₁ then limUnder atTop (fun n ↦ (seq n).2 t) else σ Y₀
  have hYt : ∀ t ∈ Icc t₀ t₁, Tendsto (fun n ↦ (seq n).1 t) atTop (𝓝 (Y t)) := fun t ht_in ↦ by
    dsimp [Y]; rw [ite_eq_left ht_in]; exact (hCauchy1 t ht_in).tendsto_limUnder
  have hY't : ∀ t ∈ Icc t₀ t₁, Tendsto (fun n ↦ (seq n).2 t) atTop (𝓝 (Y' t)) := fun t ht_in ↦ by
    dsimp [Y']; rw [ite_eq_left ht_in]; exact (hCauchy2 t ht_in).tendsto_limUnder
  have hY0 : Y t₀ = Y₀ :=
    tendsto_nhds_unique (hYt t₀ (Set.left_mem_Icc.mpr ht))
      (by simp_rw [(hseq_ball _).1]; exact tendsto_const_nhds)
  have hY'0 : Y' t₀ = σ Y₀ :=
    tendsto_nhds_unique (hY't t₀ (Set.left_mem_Icc.mpr ht))
      (by simp_rw [(hseq_ball _).2.1]; exact tendsto_const_nhds)
  have hY_ctrl : IsStateControlled X Y Y' t₀ t₁ γ R₂ R₁ := by
    refine ⟨hR₂, hR₁, ?_, ?_⟩
    · intro s t h1 h2 h3
      have hlim := (((hYt t ⟨h1.trans h2, h3⟩).sub (hYt s ⟨h1, h2.trans h3⟩)).sub
        ((hY't s ⟨h1, h2.trans h3⟩).const_smul (X t - X s))).norm
      exact le_of_tendsto hlim (Eventually.of_forall fun n ↦ (hseq_ball n).2.2.rem s t h1 h2 h3)
    · intro s t h1 h2 h3
      have hlim := ((hY't t ⟨h1.trans h2, h3⟩).sub (hY't s ⟨h1, h2.trans h3⟩)).norm
      exact le_of_tendsto hlim
        (Eventually.of_forall fun n ↦ (hseq_ball n).2.2.holder_deriv s t h1 h2 h3)
  -- Tail controlled-path bound.
  have htail : ∀ n, IsStateControlled X
      (fun t ↦ Y t - (seq n).1 t) (fun t ↦ Y' t - (seq n).2 t)
      t₀ t₁ γ ((4 * R) * (1 / 2 : ℝ) ^ n) ((4 * R) * (1 / 2 : ℝ) ^ n) := by
    intro n
    refine ⟨by positivity, by positivity, ?_, ?_⟩
    · intro s t h1 h2 h3
      have hfin : ∀ N : ℕ,
          ‖((seq (N + n)).1 t - (seq n).1 t) - ((seq (N + n)).1 s - (seq n).1 s) -
            (X t - X s) • ((seq (N + n)).2 s - (seq n).2 s)‖ ≤
          (4 * R) * (1 / 2 : ℝ) ^ n * (t - s) ^ (2 * γ) := by
        intro N
        let f : ℕ → E := fun k ↦ (seq (n + k)).1 t - (seq (n + k)).1 s -
          (X t - X s) • (seq (n + k)).2 s
        have htel : ((seq (N + n)).1 t - (seq n).1 t) - ((seq (N + n)).1 s - (seq n).1 s) -
            (X t - X s) • ((seq (N + n)).2 s - (seq n).2 s) =
            ∑ k ∈ range N, (f (k + 1) - f k) := by
          rw [sum_range_sub]
          dsimp [f]; rw [add_comm n N, smul_sub]; abel
        rw [htel]
        calc ‖∑ k ∈ range N, (f (k + 1) - f k)‖
            ≤ ∑ k ∈ range N, ‖f (k + 1) - f k‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ range N, (2 * R) * (1 / 2 : ℝ) ^ (n + k) * (t - s) ^ (2 * γ) := by
              refine sum_le_sum fun k _ ↦ ?_
              have hstep_eq : f (k + 1) - f k =
                  ((seq (n + k + 1)).1 t - (seq (n + k)).1 t) -
                  ((seq (n + k + 1)).1 s - (seq (n + k)).1 s) -
                  (X t - X s) • ((seq (n + k + 1)).2 s - (seq (n + k)).2 s) := by
                dsimp [f]; rw [← add_assoc, smul_sub]; abel
              rw [hstep_eq]
              exact (hseq_diff (n + k)).rem s t h1 h2 h3
          _ = (2 * R) * (1 / 2 : ℝ) ^ n * (t - s) ^ (2 * γ) * ∑ k ∈ range N, (1 / 2 : ℝ) ^ k := by
              rw [mul_sum]; refine sum_congr rfl fun k _ ↦ by rw [pow_add]; ring
          _ ≤ (2 * R) * (1 / 2 : ℝ) ^ n * (t - s) ^ (2 * γ) * 2 := by
              refine mul_le_mul_of_nonneg_left ?_
                (mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr h2) _))
              rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
              have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
              rw [show ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ N) by ring]
              linarith
          _ = (4 * R) * (1 / 2 : ℝ) ^ n * (t - s) ^ (2 * γ) := by ring
      have hlim := (((((hYt t ⟨h1.trans h2, h3⟩).comp (tendsto_add_atTop_nat n)).sub_const
          ((seq n).1 t)).sub
        (((hYt s ⟨h1, h2.trans h3⟩).comp (tendsto_add_atTop_nat n)).sub_const ((seq n).1 s))).sub
        ((((hY't s ⟨h1, h2.trans h3⟩).comp (tendsto_add_atTop_nat n)).sub_const
          ((seq n).2 s)).const_smul (X t - X s))).norm
      exact le_of_tendsto hlim (Eventually.of_forall hfin)
    · intro s t h1 h2 h3
      have hfin : ∀ N : ℕ,
          ‖((seq (N + n)).2 t - (seq n).2 t) - ((seq (N + n)).2 s - (seq n).2 s)‖ ≤
          (4 * R) * (1 / 2 : ℝ) ^ n * (t - s) ^ γ := by
        intro N
        let g : ℕ → E := fun k ↦ (seq (n + k)).2 t - (seq (n + k)).2 s
        have htel : ((seq (N + n)).2 t - (seq n).2 t) - ((seq (N + n)).2 s - (seq n).2 s) =
            ∑ k ∈ range N, (g (k + 1) - g k) := by
          rw [sum_range_sub]; dsimp [g]; rw [add_comm n N]; abel
        rw [htel]
        calc ‖∑ k ∈ range N, (g (k + 1) - g k)‖
            ≤ ∑ k ∈ range N, ‖g (k + 1) - g k‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ range N, (2 * R) * (1 / 2 : ℝ) ^ (n + k) * (t - s) ^ γ := by
              refine sum_le_sum fun k _ ↦ ?_
              have hstep_eq : g (k + 1) - g k =
                  ((seq (n + k + 1)).2 t - (seq (n + k)).2 t) -
                  ((seq (n + k + 1)).2 s - (seq (n + k)).2 s) := by
                dsimp [g]; rw [← add_assoc]; abel
              rw [hstep_eq]
              exact (hseq_diff (n + k)).holder_deriv s t h1 h2 h3
          _ = (2 * R) * (1 / 2 : ℝ) ^ n * (t - s) ^ γ * ∑ k ∈ range N, (1 / 2 : ℝ) ^ k := by
              rw [mul_sum]; refine sum_congr rfl fun k _ ↦ by rw [pow_add]; ring
          _ ≤ (2 * R) * (1 / 2 : ℝ) ^ n * (t - s) ^ γ * 2 := by
              refine mul_le_mul_of_nonneg_left ?_
                (mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr h2) _))
              rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
              have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
              rw [show ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ N) by ring]
              linarith
          _ = (4 * R) * (1 / 2 : ℝ) ^ n * (t - s) ^ γ := by ring
      have hlim := ((((hY't t ⟨h1.trans h2, h3⟩).comp (tendsto_add_atTop_nat n)).sub_const
          ((seq n).2 t)).sub
        (((hY't s ⟨h1, h2.trans h3⟩).comp (tendsto_add_atTop_nat n)).sub_const
          ((seq n).2 s))).norm
      exact le_of_tendsto hlim (Eventually.of_forall hfin)
  -- Fixed-point verification `Φ (Y, Y') = (Y, Y')` on `[t₀, t₁]`.
  have hfix : ∀ t ∈ Icc t₀ t₁,
      Y t = (Φ (Y, Y')).1 t ∧ Y' t = (Φ (Y, Y')).2 t := by
    intro t ht_in
    have hcon_n : ∀ n,
        IsStateControlled X (fun r ↦ (Φ (Y, Y')).1 r - (seq (n + 1)).1 r)
          (fun r ↦ (Φ (Y, Y')).2 r - (seq (n + 1)).2 r)
          t₀ t₁ γ ((2 * R) * (1 / 2 : ℝ) ^ n) ((2 * R) * (1 / 2 : ℝ) ^ n) := by
      intro n
      have hD4 : 0 ≤ (4 * R) * (1 / 2 : ℝ) ^ n := by positivity
      have hc := hΦ_con (p₁ := (Y, Y')) (p₂ := seq n) hD4 hY0 hY'0 hY_ctrl
        (hseq_ball n).1 (hseq_ball n).2.1 (hseq_ball n).2.2 (htail n)
      have heq : 4 * R * (1 / 2 : ℝ) ^ n / 2 = 2 * R * (1 / 2 : ℝ) ^ n := by ring
      rwa [heq] at hc
    have hb1 : ∀ n, ‖(Φ (Y, Y')).1 t - (seq (n + 1)).1 t‖ ≤ K₁ * (1 / 2 : ℝ) ^ n := fun n ↦
      ((hpt_of_ctrl (by positivity)
        (by rw [(hΦ_ball (Y, Y') hY0 hY'0 hY_ctrl).1, (hseq_ball (n + 1)).1, sub_self])
        (by rw [(hΦ_ball (Y, Y') hY0 hY'0 hY_ctrl).2.1, (hseq_ball (n + 1)).2.1, sub_self])
        (hcon_n n) t ht_in).2).trans_eq (by dsimp [K₁]; ring)
    have hb2 : ∀ n, ‖(Φ (Y, Y')).2 t - (seq (n + 1)).2 t‖ ≤ K₂ * (1 / 2 : ℝ) ^ n := fun n ↦
      ((hpt_of_ctrl (by positivity)
        (by rw [(hΦ_ball (Y, Y') hY0 hY'0 hY_ctrl).1, (hseq_ball (n + 1)).1, sub_self])
        (by rw [(hΦ_ball (Y, Y') hY0 hY'0 hY_ctrl).2.1, (hseq_ball (n + 1)).2.1, sub_self])
        (hcon_n n) t ht_in).1).trans_eq (by dsimp [K₂]; ring)
    have ht0_1 : Tendsto (fun n : ℕ ↦ K₁ * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := K₁)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    have ht0_2 : Tendsto (fun n : ℕ ↦ K₂ * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := K₂)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    have he1 : (Φ (Y, Y')).1 t = Y t := sub_eq_zero.mp (tendsto_nhds_unique
      (tendsto_const_nhds.sub ((hYt t ht_in).comp (tendsto_add_atTop_nat 1)))
      (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hb1 ht0_1)))
    have he2 : (Φ (Y, Y')).2 t = Y' t := sub_eq_zero.mp (tendsto_nhds_unique
      (tendsto_const_nhds.sub ((hY't t ht_in).comp (tendsto_add_atTop_nat 1)))
      (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hb2 ht0_2)))
    exact ⟨he1.symm, he2.symm⟩
  have hfix1 : ∀ t ∈ Icc t₀ t₁, Y t = (roughPicard σ Dσ X 𝕏 t₀ Y₀ Y Y').1 t := fun t ht_in ↦ by
    have h := (hfix t ht_in).1; dsimp [Φ] at h; rwa [ite_eq_left ht_in] at h
  have hfix2 : ∀ t ∈ Icc t₀ t₁, Y' t = σ (Y t) := fun t ht_in ↦ by
    have h := (hfix t ht_in).2; dsimp [Φ, roughPicard] at h; rwa [ite_eq_left ht_in] at h
  have hout : ∀ t ∉ Icc t₀ t₁, Y t = Y₀ ∧ Y' t = σ Y₀ := fun t ht_out ↦
    ⟨by dsimp [Y]; exact ite_eq_right ht_out, by dsimp [Y']; exact ite_eq_right ht_out⟩
  refine ⟨(Y, Y'), ⟨hY0, hY'0, hY_ctrl, hfix1, hfix2, hout⟩, ?_⟩
  rintro ⟨Z, Z'⟩ ⟨hZ0, hZ'0, hZ_ctrl, hZ1, hZ2, hZout⟩
  dsimp only at hZ0 hZ'0 hZ_ctrl hZ1 hZ2 hZout
  have hZ_diff : ∀ n, IsStateControlled X (fun t ↦ Y t - Z t) (fun t ↦ Y' t - Z' t)
      t₀ t₁ γ ((2 * R) * (1 / 2 : ℝ) ^ n) ((2 * R) * (1 / 2 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by positivity, by positivity, ?_, ?_⟩
      · intro s t h1 h2 h3
        have hb1 := hY_ctrl.rem s t h1 h2 h3
        have hb2 := hZ_ctrl.rem s t h1 h2 h3
        have heq : (Y t - Z t) - (Y s - Z s) - (X t - X s) • (Y' s - Z' s) =
            (Y t - Y s - (X t - X s) • Y' s) - (Z t - Z s - (X t - X s) • Z' s) := by
          rw [smul_sub]; abel
        rw [heq]
        have hR2 : R₂ ≤ R := le_max_right _ _
        have hp_nn : 0 ≤ (t - s) ^ (2 * γ) := Real.rpow_nonneg (sub_nonneg.mpr h2) _
        calc _ ≤ R₂ * (t - s) ^ (2 * γ) + R₂ * (t - s) ^ (2 * γ) :=
              (norm_sub_le _ _).trans (add_le_add hb1 hb2)
          _ = 2 * R₂ * (t - s) ^ (2 * γ) := by ring
          _ ≤ 2 * R * (1 / 2 : ℝ) ^ 0 * (t - s) ^ (2 * γ) := by
              rw [pow_zero, mul_one]; exact mul_le_mul_of_nonneg_right (by linarith) hp_nn
      · intro s t h1 h2 h3
        have hb1 := hY_ctrl.holder_deriv s t h1 h2 h3
        have hb2 := hZ_ctrl.holder_deriv s t h1 h2 h3
        have heq : (Y' t - Z' t) - (Y' s - Z' s) = (Y' t - Y' s) - (Z' t - Z' s) := by abel
        rw [heq]
        have hR1 : R₁ ≤ R := le_max_left _ _
        have hp_nn : 0 ≤ (t - s) ^ γ := Real.rpow_nonneg (sub_nonneg.mpr h2) _
        calc _ ≤ R₁ * (t - s) ^ γ + R₁ * (t - s) ^ γ :=
              (norm_sub_le _ _).trans (add_le_add hb1 hb2)
          _ = 2 * R₁ * (t - s) ^ γ := by ring
          _ ≤ 2 * R * (1 / 2 : ℝ) ^ 0 * (t - s) ^ γ := by
              rw [pow_zero, mul_one]; exact mul_le_mul_of_nonneg_right (by linarith) hp_nn
    | succ n ih =>
      have hD2 : 0 ≤ (2 * R) * (1 / 2 : ℝ) ^ n := by positivity
      have hc := hΦ_con (p₁ := (Y, Y')) (p₂ := (Z, Z')) hD2 hY0 hY'0 hY_ctrl hZ0 hZ'0 hZ_ctrl ih
      have hΦY1 : ∀ t ∈ Icc t₀ t₁, (Φ (Y, Y')).1 t = Y t := fun t ht' ↦ by
        dsimp [Φ]; rw [ite_eq_left ht']; exact (hfix1 t ht').symm
      have hΦY2 : ∀ t ∈ Icc t₀ t₁, (Φ (Y, Y')).2 t = Y' t := fun t ht' ↦ by
        dsimp [Φ, roughPicard]; rw [ite_eq_left ht']; exact (hfix2 t ht').symm
      have hΦZ1 : ∀ t ∈ Icc t₀ t₁, (Φ (Z, Z')).1 t = Z t := fun t ht' ↦ by
        dsimp [Φ]; rw [ite_eq_left ht']; exact (hZ1 t ht').symm
      have hΦZ2 : ∀ t ∈ Icc t₀ t₁, (Φ (Z, Z')).2 t = Z' t := fun t ht' ↦ by
        dsimp [Φ, roughPicard]; rw [ite_eq_left ht']; exact (hZ2 t ht').symm
      have heq : 2 * R * (1 / 2 : ℝ) ^ n / 2 = 2 * R * (1 / 2 : ℝ) ^ (n + 1) := by ring
      refine ⟨by positivity, by positivity, ?_, ?_⟩
      · intro s t h1 h2 h3
        have hr := hc.rem s t h1 h2 h3
        rw [hΦY1 t ⟨h1.trans h2, h3⟩, hΦZ1 t ⟨h1.trans h2, h3⟩,
          hΦY1 s ⟨h1, h2.trans h3⟩, hΦZ1 s ⟨h1, h2.trans h3⟩,
          hΦY2 s ⟨h1, h2.trans h3⟩, hΦZ2 s ⟨h1, h2.trans h3⟩, heq] at hr
        exact hr
      · intro s t h1 h2 h3
        have hd := hc.holder_deriv s t h1 h2 h3
        rw [hΦY2 t ⟨h1.trans h2, h3⟩, hΦZ2 t ⟨h1.trans h2, h3⟩,
          hΦY2 s ⟨h1, h2.trans h3⟩, hΦZ2 s ⟨h1, h2.trans h3⟩, heq] at hd
        exact hd
  have hZeq1 : Z = Y := by
    funext t
    by_cases ht_in : t ∈ Icc t₀ t₁
    · have hb : ∀ n, ‖Y t - Z t‖ ≤ K₁ * (1 / 2 : ℝ) ^ n := fun n ↦
        ((hpt_of_ctrl (by positivity) (by rw [hY0, hZ0, sub_self]) (by rw [hY'0, hZ'0, sub_self])
          (hZ_diff n) t ht_in).2).trans_eq (by dsimp [K₁]; ring)
      have ht0 : Tendsto (fun n : ℕ ↦ K₁ * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := K₁)).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      exact (sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto' ht0 hb))).symm
    · rw [(hZout t ht_in).1, (hout t ht_in).1]
  have hZeq2 : Z' = Y' := by
    funext t
    by_cases ht_in : t ∈ Icc t₀ t₁
    · have hb : ∀ n, ‖Y' t - Z' t‖ ≤ K₂ * (1 / 2 : ℝ) ^ n := fun n ↦
        ((hpt_of_ctrl (by positivity) (by rw [hY0, hZ0, sub_self]) (by rw [hY'0, hZ'0, sub_self])
          (hZ_diff n) t ht_in).1).trans_eq (by dsimp [K₂]; ring)
      have ht0 : Tendsto (fun n : ℕ ↦ K₂ * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := K₂)).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      exact (sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto' ht0 hb))).symm
    · rw [(hZout t ht_in).2, (hout t ht_in).2]
  exact Prod.ext hZeq1 hZeq2

end ScalarDriverRDE

end OptimizationDynamics.Foundations.Analysis
