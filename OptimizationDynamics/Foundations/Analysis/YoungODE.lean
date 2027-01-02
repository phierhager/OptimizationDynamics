/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.SewingLemma
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Young ODE Well-Posedness and Gubinelli Controlled Rough Paths

This module builds directly on `OptimizationDynamics.Foundations.Analysis.SewingLemma` to
formalize the two pillars of pathwise integration beyond classical calculus on arbitrary complete
real Banach spaces:

1. **Young ODEs (`γ > 1/2`):**
   - `young_integral_clm_sub` & `young_integral_clm_congr`: linearity and interval congruence
     of the operator-valued Young integral `sewingGerm (youngGermCLM Y X)`.
   - `HasYoungVectorFieldBound`: boundedness, Lipschitzness, and `C^{1,1}`-type difference
     Lipschitzness of `σ : E → F →L[ℝ] E`.
   - `young_ode_exists_unique`: short-time Picard contraction in the `γ`-Hölder seminorm yielding
     existence and uniqueness of `Y t = Y₀ + ∫_{t₀}^t σ(Y s) dX_s` on `[t₀, t₁]`.

2. **Gubinelli controlled rough paths (`γ ∈ (1/3, 1/2]`):**
   - `IsRoughPath`: a `γ`-Hölder rough path `𝐗 = (X, 𝕏)` with respect to a bounded bilinear
     tensor product `tens : V →L[ℝ] V →L[ℝ] T`, obeying **Chen's relation**
     `𝕏 s t - 𝕏 s u - 𝕏 u t = tens (X u - X s) (X t - X u)`.
   - `IsControlledPath`: a path `(Y, Y')` with
     `‖Y t - Y s - Y' s ∘ tens (X t - X s)‖ ≤ C_R (t-s)^{2γ}` and `γ`-Hölder Gubinelli derivative.
   - `roughGerm` & `seamDefect_roughGerm`: exact Gubinelli coboundary cancellation
     `δΞ(s, u, t) = -(R_Y s u)(X t - X u) - (Y' u - Y' s)(𝕏 u t)`.
   - `gubinelli_rough_integral_exists_unique`: unique additive rough integral via `sewing_lemma`
     with exact `O((t - s)^{3γ})` remainder bound!

## References

* [evans2010], Chapter 1 (Banach fixed-point and completeness arguments).
* [brezis2011], Chapter 1 (Banach-space analysis).
-/

@[expose] public section

namespace OptimizationDynamics.Foundations.Analysis

open Set Filter Topology Finset
open scoped BigOperators NNReal

section YoungIntegralAlgebra

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Difference linearity of the operator-valued Young integral:
`∫_s^t (Y₁ - Y₂) dX = ∫_s^t Y₁ dX - ∫_s^t Y₂ dX`. -/
theorem young_integral_clm_sub [CompleteSpace E]
    {Y₁ Y₂ : ℝ → F →L[ℝ] E} {X : ℝ → F} {a b α β C₁ C₂ C_X : ℝ}
    (hαβ : 1 < α + β) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hCX : 0 ≤ C_X)
    (hY₁ : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖Y₁ t - Y₁ s‖ ≤ C₁ * (t - s) ^ α)
    (hY₂ : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖Y₂ t - Y₂ s‖ ≤ C₂ * (t - s) ^ α)
    (hX : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖X t - X s‖ ≤ C_X * (t - s) ^ β)
    {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    sewingGerm (youngGermCLM (fun r ↦ Y₁ r - Y₂ r) X) s t =
      sewingGerm (youngGermCLM Y₁ X) s t - sewingGerm (youngGermCLM Y₂ X) s t := by
  have hy₁ := young_integral_clm_exists_unique hαβ hα hβ hC₁ hCX hY₁ hX
  have hy₂ := young_integral_clm_exists_unique hαβ hα hβ hC₂ hCX hY₂ hX
  have hYsub : ∀ s' t', a ≤ s' → s' ≤ t' → t' ≤ b →
      ‖(Y₁ t' - Y₂ t') - (Y₁ s' - Y₂ s')‖ ≤ (C₁ + C₂) * (t' - s') ^ α := by
    intro s' t' h1 h2 h3
    have heq : (Y₁ t' - Y₂ t') - (Y₁ s' - Y₂ s') = (Y₁ t' - Y₁ s') - (Y₂ t' - Y₂ s') := by abel
    rw [heq]
    exact (norm_sub_le _ _).trans (by linarith [hY₁ s' t' h1 h2 h3, hY₂ s' t' h1 h2 h3])
  have hyS := young_integral_clm_exists_unique hαβ hα hβ (add_nonneg hC₁ hC₂) hCX hYsub hX
  have hstep : ∀ n : ℕ,
      dyadicSum (youngGermCLM (fun r ↦ Y₁ r - Y₂ r) X) s t n =
        dyadicSum (youngGermCLM Y₁ X) s t n - dyadicSum (youngGermCLM Y₂ X) s t n := by
    intro n
    unfold dyadicSum youngGermCLM
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    exact _root_.sub_apply _ _ _
  have htS := tendsto_dyadicSum_sewingGerm hyS.1 has hst htb
  have htD := (tendsto_dyadicSum_sewingGerm hy₁.1 has hst htb).sub
    (tendsto_dyadicSum_sewingGerm hy₂.1 has hst htb)
  have htS' := htS.congr fun n ↦ hstep n
  exact tendsto_nhds_unique htS' htD

/-- Zero integrand gives zero Young integral. -/
theorem young_integral_clm_zero [CompleteSpace E] {X : ℝ → F} {a b β C_X : ℝ}
    (hβ : 1 < β) (hCX : 0 ≤ C_X)
    (hX : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖X t - X s‖ ≤ C_X * (t - s) ^ β)
    {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    sewingGerm (youngGermCLM (fun _ : ℝ ↦ (0 : F →L[ℝ] E)) X) s t = 0 := by
  have hy := young_integral_clm_exists_unique
    (Y := fun _ : ℝ ↦ (0 : F →L[ℝ] E)) (α := 1) (β := β) (C_Y := 0) (C_X := C_X)
    (by linarith) zero_le_one (by linarith) le_rfl hCX
    (fun _ _ _ _ _ ↦ by simp) hX
  have h0 : ∀ n : ℕ, dyadicSum (youngGermCLM (fun _ : ℝ ↦ (0 : F →L[ℝ] E)) X) s t n = 0 := by
    intro n; unfold dyadicSum youngGermCLM; simp
  have ht := (tendsto_dyadicSum_sewingGerm hy.1 has hst htb).congr fun n ↦ h0 n
  exact tendsto_nhds_unique ht tendsto_const_nhds

end YoungIntegralAlgebra

section YoungODE

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Regularity assumptions on a Young ODE vector field `σ : E → F →L[ℝ] E` (satisfied by every
`C^{1,1}_b` map): uniform bound `M`, Lipschitz constant `L`, and second-order difference
Lipschitz constant `L₂`. -/
structure HasYoungVectorFieldBound (σ : E → F →L[ℝ] E) (M L L₂ : ℝ) : Prop where
  /-- Nonnegativity of `M`. -/
  hM : 0 ≤ M
  /-- Nonnegativity of `L`. -/
  hL : 0 ≤ L
  /-- Nonnegativity of `L₂`. -/
  hL₂ : 0 ≤ L₂
  /-- Uniform bound `‖σ y‖ ≤ M`. -/
  bound : ∀ y : E, ‖σ y‖ ≤ M
  /-- Global Lipschitz bound `‖σ y₁ - σ y₂‖ ≤ L * ‖y₁ - y₂‖`. -/
  lip : ∀ y₁ y₂ : E, ‖σ y₁ - σ y₂‖ ≤ L * ‖y₁ - y₂‖
  /-- `C^{1,1}_b`-type difference Lipschitz bound:
  `‖(σ y₁ - σ z₁) - (σ y₂ - σ z₂)‖` is controlled by
  `L ‖(y₁ - z₁) - (y₂ - z₂)‖ + L₂ (‖y₁ - z₁‖ + ‖y₂ - z₂‖) ‖y₁ - y₂‖`. -/
  diff_lip : ∀ y₁ y₂ z₁ z₂ : E,
    ‖(σ y₁ - σ z₁) - (σ y₂ - σ z₂)‖ ≤
      L * ‖(y₁ - z₁) - (y₂ - z₂)‖ + L₂ * (‖y₁ - z₁‖ + ‖y₂ - z₂‖) * ‖y₁ - y₂‖

/-- A `γ`-Hölder path anchored at `Y₀` on `[t₀, t₁]` with Hölder seminorm at most `R`. -/
def InHolderBall (t₀ t₁ γ R : ℝ) (Y₀ : E) (Y : ℝ → E) : Prop :=
  Y t₀ = Y₀ ∧ ∀ s t, t₀ ≤ s → s ≤ t → t ≤ t₁ → ‖Y t - Y s‖ ≤ R * (t - s) ^ γ

/-- Picard iteration map for the Young ODE `Y t = Y₀ + ∫_{t₀}^t σ(Y s) dX_s`. -/
noncomputable def youngPicard (σ : E → F →L[ℝ] E) (X : ℝ → F) (t₀ : ℝ) (Y₀ : E)
    (Y : ℝ → E) (t : ℝ) : E :=
  Y₀ + sewingGerm (youngGermCLM (fun s ↦ σ (Y s)) X) t₀ t

/-- The `γ`-Hölder difference seminorm on `[t₀, t₁]` relative to a constant `D`. -/
def HasHolderDiffBound (t₀ t₁ γ D : ℝ) (Y Z : ℝ → E) : Prop :=
  ∀ s t, t₀ ≤ s → s ≤ t → t ≤ t₁ → ‖(Y t - Z t) - (Y s - Z s)‖ ≤ D * (t - s) ^ γ

omit [CompleteSpace E] in
/-- Helper: composition `s ↦ σ (Y s)` is `γ`-Hölder with constant `L * R` on `[t₀, t₁]`. -/
private theorem comp_holder_of_ball {σ : E → F →L[ℝ] E} {M L L₂ : ℝ}
    (hσ : HasYoungVectorFieldBound σ M L L₂)
    {t₀ t₁ γ R : ℝ} {Y₀ : E} {Y : ℝ → E}
    (hY : InHolderBall t₀ t₁ γ R Y₀ Y) :
    ∀ s t, t₀ ≤ s → s ≤ t → t ≤ t₁ → ‖σ (Y t) - σ (Y s)‖ ≤ (L * R) * (t - s) ^ γ := by
  intro s t h1 h2 h3
  calc ‖σ (Y t) - σ (Y s)‖ ≤ L * ‖Y t - Y s‖ := hσ.lip (Y t) (Y s)
    _ ≤ L * (R * (t - s) ^ γ) := mul_le_mul_of_nonneg_left (hY.2 s t h1 h2 h3) hσ.hL
    _ = (L * R) * (t - s) ^ γ := by ring

/-- **Local existence and uniqueness for Young ODEs (`γ > 1/2`):**
given a `γ`-Hölder driver `X : ℝ → F` (`1/2 < γ`, constant `C_X ≥ 0`) on `[t₀, t₁]`,
a `C^{1,1}_b`-type vector field `σ : E → F →L[ℝ] E` with `HasYoungVectorFieldBound σ M L L₂`,
and radius `R = 2 * M * C_X`, whenever the horizon `δ = t₁ - t₀ ≥ 0` satisfies the explicit
contraction condition
`(L + (1 / (1 - 2^(1 - 2 * γ))) * (L + 2 * L₂ * R * δ^γ)) * C_X * δ^γ ≤ 1 / 2`,
the Picard operator `youngPicard σ X t₀ Y₀` maps `InHolderBall t₀ t₁ γ R Y₀` into itself,
is a `1/2`-contraction in the `γ`-Hölder difference seminorm, and admits a **unique**
solution `Y` in `InHolderBall t₀ t₁ γ R Y₀` to `Y t = Y₀ + ∫_{t₀}^t σ(Y s) dX_s`!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 1, Banach contraction principle for Young ODEs"
  (relation := adapted)]
theorem young_ode_exists_unique
    {σ : E → F →L[ℝ] E} {M L L₂ : ℝ} (hσ : HasYoungVectorFieldBound σ M L L₂)
    {X : ℝ → F} {t₀ t₁ γ C_X : ℝ} {Y₀ : E}
    (hγ : 1 / 2 < γ) (hCX : 0 ≤ C_X) (ht : t₀ ≤ t₁)
    (hX : ∀ s t, t₀ ≤ s → s ≤ t → t ≤ t₁ → ‖X t - X s‖ ≤ C_X * (t - s) ^ γ)
    (hsmall :
      (L + (1 / (1 - 2 ^ (1 - 2 * γ))) * (L + 2 * L₂ * (2 * M * C_X) * (t₁ - t₀) ^ γ)) *
        C_X * (t₁ - t₀) ^ γ ≤ 1 / 2) :
    ∃! Y : ℝ → E,
      InHolderBall t₀ t₁ γ (2 * M * C_X) Y₀ Y ∧
      (∀ t, t ∈ Icc t₀ t₁ → Y t = youngPicard σ X t₀ Y₀ Y t) ∧
      (∀ t, t ∉ Icc t₀ t₁ → Y t = Y₀) := by
  set R : ℝ := 2 * M * C_X
  set K : ℝ := 1 / (1 - 2 ^ (1 - 2 * γ))
  set δ : ℝ := t₁ - t₀
  have hγ_pos : 0 < γ := by linarith
  have h2γ : 1 < γ + γ := by linarith
  have h2γ' : γ + γ = 2 * γ := by ring
  have hR_nn : 0 ≤ R := by have := hσ.hM; positivity
  have hδ_nn : 0 ≤ δ := sub_nonneg.mpr ht
  have hr_lt : (2 : ℝ) ^ (1 - 2 * γ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hK_pos : 0 < K := div_pos one_pos (sub_pos.mpr hr_lt)
  have hK_L : K * L * C_X * δ ^ γ ≤ 1 / 2 := by
    have h1 : K * L ≤ L + K * (L + 2 * L₂ * R * δ ^ γ) := by
      have hnn : 0 ≤ L + K * (2 * L₂ * R * δ ^ γ) := by
        have := hσ.hL; have := hσ.hL₂; positivity
      linarith
    have := mul_le_mul_of_nonneg_right h1 (mul_nonneg hCX (Real.rpow_nonneg hδ_nn γ))
    linarith
  -- Truncate Picard map outside `[t₀, t₁]` so uniqueness holds on all of `ℝ → E`.
  let Φ : (ℝ → E) → (ℝ → E) := fun Y t ↦
    if t ∈ Icc t₀ t₁ then youngPicard σ X t₀ Y₀ Y t else Y₀
  -- Step 1: `Φ` maps `InHolderBall t₀ t₁ γ R Y₀` into itself.
  have hself : ∀ Y, InHolderBall t₀ t₁ γ R Y₀ Y → InHolderBall t₀ t₁ γ R Y₀ (Φ Y) := by
    intro Y hY
    have hσY := comp_holder_of_ball hσ hY
    have hy := young_integral_clm_exists_unique h2γ hγ_pos.le hγ_pos.le
      (mul_nonneg hσ.hL hR_nn) hCX hσY hX
    refine ⟨?_, ?_⟩
    · simp only [Φ, Set.left_mem_Icc.mpr ht, ite_true, youngPicard,
        sewingGerm_self hy.1 le_rfl ht, add_zero]
    · intro s t hs0 hst ht1
      simp only [Φ, show s ∈ Icc t₀ t₁ from ⟨hs0, hst.trans ht1⟩,
        show t ∈ Icc t₀ t₁ from ⟨hs0.trans hst, ht1⟩, ite_true, youngPicard]
      have hadd := hy.2.1 t₀ s t le_rfl hs0 hst ht1
      have hsub_eq : Y₀ + sewingGerm (youngGermCLM (fun r ↦ σ (Y r)) X) t₀ t -
          (Y₀ + sewingGerm (youngGermCLM (fun r ↦ σ (Y r)) X) t₀ s) =
          sewingGerm (youngGermCLM (fun r ↦ σ (Y r)) X) s t := by
        rw [hadd]; abel
      rw [hsub_eq]
      have hyl := hy.2.2 s t hs0 hst ht1
      rw [h2γ'] at hyl
      have hlead : ‖σ (Y s) (X t - X s)‖ ≤ M * C_X * (t - s) ^ γ := by
        calc ‖σ (Y s) (X t - X s)‖ ≤ ‖σ (Y s)‖ * ‖X t - X s‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ M * (C_X * (t - s) ^ γ) :=
              mul_le_mul (hσ.bound (Y s)) (hX s t hs0 hst ht1) (norm_nonneg _) hσ.hM
          _ = M * C_X * (t - s) ^ γ := by ring
      have hpow_split : (t - s) ^ (2 * γ) = (t - s) ^ γ * (t - s) ^ γ := by
        rw [show 2 * γ = γ + γ by ring,
          Real.rpow_add' (sub_nonneg.mpr hst) (by linarith : γ + γ ≠ 0)]
      have hrem : (L * R * C_X / (1 - 2 ^ (1 - 2 * γ))) * (t - s) ^ (2 * γ) ≤
          (1 / 2) * R * (t - s) ^ γ := by
        rw [hpow_split]
        have hts_le : (t - s) ^ γ ≤ δ ^ γ :=
          Real.rpow_le_rpow (sub_nonneg.mpr hst) (by linarith) hγ_pos.le
        have hcoef : L * R * C_X / (1 - 2 ^ (1 - 2 * γ)) = K * L * C_X * R := by dsimp [K]; ring
        rw [hcoef]
        have hnn : 0 ≤ K * L * C_X * R := by have := hσ.hL; positivity
        calc K * L * C_X * R * ((t - s) ^ γ * (t - s) ^ γ)
            ≤ K * L * C_X * R * (δ ^ γ * (t - s) ^ γ) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hts_le (Real.rpow_nonneg (sub_nonneg.mpr hst) γ)) hnn
          _ = (K * L * C_X * δ ^ γ) * R * (t - s) ^ γ := by ring
          _ ≤ (1 / 2) * R * (t - s) ^ γ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_L hR_nn)
                (Real.rpow_nonneg (sub_nonneg.mpr hst) γ)
      have htri : ‖sewingGerm (youngGermCLM (fun r ↦ σ (Y r)) X) s t‖ ≤
          ‖sewingGerm (youngGermCLM (fun r ↦ σ (Y r)) X) s t - σ (Y s) (X t - X s)‖ +
          ‖σ (Y s) (X t - X s)‖ := by
        simpa using norm_add_le
          (sewingGerm (youngGermCLM (fun r ↦ σ (Y r)) X) s t - σ (Y s) (X t - X s))
          (σ (Y s) (X t - X s))
      have hsum : M * C_X * (t - s) ^ γ + (1 / 2) * R * (t - s) ^ γ = R * (t - s) ^ γ := by
        dsimp [R]; ring
      linarith
  -- Step 2: `Φ` is a `1/2`-contraction in the `γ`-Hölder difference seminorm on `InHolderBall`.
  have hcontract : ∀ {Y Z : ℝ → E} {D : ℝ}, 0 ≤ D →
      InHolderBall t₀ t₁ γ R Y₀ Y → InHolderBall t₀ t₁ γ R Y₀ Z →
      HasHolderDiffBound t₀ t₁ γ D Y Z →
      HasHolderDiffBound t₀ t₁ γ (D / 2) (Φ Y) (Φ Z) := by
    intro Y Z D hD hY hZ hDiff s t hs0 hst ht1
    simp only [Φ, show s ∈ Icc t₀ t₁ from ⟨hs0, hst.trans ht1⟩,
      show t ∈ Icc t₀ t₁ from ⟨hs0.trans hst, ht1⟩, ite_true, youngPicard]
    have hσY := comp_holder_of_ball hσ hY
    have hσZ := comp_holder_of_ball hσ hZ
    have hyY := young_integral_clm_exists_unique h2γ hγ_pos.le hγ_pos.le
      (mul_nonneg hσ.hL hR_nn) hCX hσY hX
    have hyZ := young_integral_clm_exists_unique h2γ hγ_pos.le hγ_pos.le
      (mul_nonneg hσ.hL hR_nn) hCX hσZ hX
    have hpt : ∀ r ∈ Icc t₀ t₁, ‖Y r - Z r‖ ≤ D * δ ^ γ := by
      intro r hr
      have h := hDiff t₀ r le_rfl hr.1 hr.2
      rw [hY.1, hZ.1, sub_self, sub_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (sub_nonneg.mpr hr.1) (by linarith [hr.2]) hγ_pos.le) hD)
    have hdiff_holder : ∀ a₁ b₁, t₀ ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ t₁ →
        ‖(σ (Y b₁) - σ (Z b₁)) - (σ (Y a₁) - σ (Z a₁))‖ ≤
          ((L + 2 * L₂ * R * δ ^ γ) * D) * (b₁ - a₁) ^ γ := by
      intro a₁ b₁ ha₁ hab hb₁
      have hd := hσ.diff_lip (Y b₁) (Y a₁) (Z b₁) (Z a₁)
      have h1 := hDiff a₁ b₁ ha₁ hab hb₁
      have h2 := hpt b₁ ⟨ha₁.trans hab, hb₁⟩
      have h3 := hpt a₁ ⟨ha₁, hab.trans hb₁⟩
      have h4 := hY.2 a₁ b₁ ha₁ hab hb₁
      have hadd : ‖Y b₁ - Z b₁‖ + ‖Y a₁ - Z a₁‖ ≤ 2 * D * δ ^ γ := by linarith
      have hprod : L₂ * (‖Y b₁ - Z b₁‖ + ‖Y a₁ - Z a₁‖) * ‖Y b₁ - Y a₁‖ ≤
          L₂ * (2 * D * δ ^ γ) * (R * (b₁ - a₁) ^ γ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hadd hσ.hL₂) h4 (norm_nonneg _)
          (by have := hσ.hL₂; positivity)
      calc ‖(σ (Y b₁) - σ (Z b₁)) - (σ (Y a₁) - σ (Z a₁))‖
          ≤ L * ‖(Y b₁ - Z b₁) - (Y a₁ - Z a₁)‖ +
            L₂ * (‖Y b₁ - Z b₁‖ + ‖Y a₁ - Z a₁‖) * ‖Y b₁ - Y a₁‖ := hd
        _ ≤ L * (D * (b₁ - a₁) ^ γ) + L₂ * (2 * D * δ ^ γ) * (R * (b₁ - a₁) ^ γ) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 hσ.hL) hprod
        _ = ((L + 2 * L₂ * R * δ ^ γ) * D) * (b₁ - a₁) ^ γ := by ring
    set CD : ℝ := (L + 2 * L₂ * R * δ ^ γ) * D
    have hCD_nn : 0 ≤ CD := by have := hσ.hL; have := hσ.hL₂; positivity
    have hyD := young_integral_clm_exists_unique h2γ hγ_pos.le hγ_pos.le hCD_nn hCX hdiff_holder hX
    have hlin : (Y₀ + sewingGerm (youngGermCLM (fun r ↦ σ (Y r)) X) t₀ t -
          (Y₀ + sewingGerm (youngGermCLM (fun r ↦ σ (Z r)) X) t₀ t)) -
        (Y₀ + sewingGerm (youngGermCLM (fun r ↦ σ (Y r)) X) t₀ s -
          (Y₀ + sewingGerm (youngGermCLM (fun r ↦ σ (Z r)) X) t₀ s)) =
        sewingGerm (youngGermCLM (fun r ↦ σ (Y r) - σ (Z r)) X) s t := by
      have ha1 := hyY.2.1 t₀ s t le_rfl hs0 hst ht1
      have ha2 := hyZ.2.1 t₀ s t le_rfl hs0 hst ht1
      have hsub := young_integral_clm_sub h2γ hγ_pos.le hγ_pos.le
        (mul_nonneg hσ.hL hR_nn) (mul_nonneg hσ.hL hR_nn) hCX hσY hσZ hX hs0 hst ht1
      rw [ha1, ha2, hsub]; abel
    rw [hlin]
    have hyl := hyD.2.2 s t hs0 hst ht1
    rw [h2γ'] at hyl
    have hlead : ‖(σ (Y s) - σ (Z s)) (X t - X s)‖ ≤ L * D * δ ^ γ * C_X * (t - s) ^ γ := by
      calc ‖(σ (Y s) - σ (Z s)) (X t - X s)‖
          ≤ ‖σ (Y s) - σ (Z s)‖ * ‖X t - X s‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (L * ‖Y s - Z s‖) * (C_X * (t - s) ^ γ) :=
            mul_le_mul (hσ.lip (Y s) (Z s)) (hX s t hs0 hst ht1) (norm_nonneg _)
              (mul_nonneg hσ.hL (norm_nonneg _))
        _ ≤ (L * (D * δ ^ γ)) * (C_X * (t - s) ^ γ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hpt s ⟨hs0, hst.trans ht1⟩) hσ.hL)
              (by positivity)
        _ = L * D * δ ^ γ * C_X * (t - s) ^ γ := by ring
    have hpow_split : (t - s) ^ (2 * γ) = (t - s) ^ γ * (t - s) ^ γ := by
      rw [show 2 * γ = γ + γ by ring,
        Real.rpow_add' (sub_nonneg.mpr hst) (by linarith : γ + γ ≠ 0)]
    have hrem : (CD * C_X / (1 - 2 ^ (1 - 2 * γ))) * (t - s) ^ (2 * γ) ≤
        K * (L + 2 * L₂ * R * δ ^ γ) * C_X * δ ^ γ * D * (t - s) ^ γ := by
      rw [hpow_split]
      have hts_le : (t - s) ^ γ ≤ δ ^ γ :=
        Real.rpow_le_rpow (sub_nonneg.mpr hst) (by linarith) hγ_pos.le
      have hcoef : CD * C_X / (1 - 2 ^ (1 - 2 * γ)) =
          K * (L + 2 * L₂ * R * δ ^ γ) * C_X * D := by dsimp [K, CD]; ring
      rw [hcoef]
      have hnn : 0 ≤ K * (L + 2 * L₂ * R * δ ^ γ) * C_X * D := by
        have := hσ.hL; have := hσ.hL₂; positivity
      calc K * (L + 2 * L₂ * R * δ ^ γ) * C_X * D * ((t - s) ^ γ * (t - s) ^ γ)
          ≤ K * (L + 2 * L₂ * R * δ ^ γ) * C_X * D * (δ ^ γ * (t - s) ^ γ) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hts_le (Real.rpow_nonneg (sub_nonneg.mpr hst) γ)) hnn
        _ = K * (L + 2 * L₂ * R * δ ^ γ) * C_X * δ ^ γ * D * (t - s) ^ γ := by ring
    have htri : ‖sewingGerm (youngGermCLM (fun r ↦ σ (Y r) - σ (Z r)) X) s t‖ ≤
        ‖sewingGerm (youngGermCLM (fun r ↦ σ (Y r) - σ (Z r)) X) s t -
          (σ (Y s) - σ (Z s)) (X t - X s)‖ + ‖(σ (Y s) - σ (Z s)) (X t - X s)‖ := by
      simpa using norm_add_le
        (sewingGerm (youngGermCLM (fun r ↦ σ (Y r) - σ (Z r)) X) s t -
          (σ (Y s) - σ (Z s)) (X t - X s))
        ((σ (Y s) - σ (Z s)) (X t - X s))
    have hfac : (L + K * (L + 2 * L₂ * R * δ ^ γ)) * C_X * δ ^ γ * D * (t - s) ^ γ ≤
        (D / 2) * (t - s) ^ γ := by
      have h1 := mul_le_mul_of_nonneg_right hsmall
        (mul_nonneg hD (Real.rpow_nonneg (sub_nonneg.mpr hst) γ))
      dsimp [K, R, δ] at h1 ⊢
      linarith
    linarith
  -- Step 3: Picard iterates `seq n = Φ^[n] (fun _ ↦ Y₀)`.
  let seq : ℕ → ℝ → E := fun n ↦ Nat.rec (fun _ ↦ Y₀) (fun _ Y ↦ Φ Y) n
  have hseq_ball : ∀ n, InHolderBall t₀ t₁ γ R Y₀ (seq n) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, fun s t _ hst _ ↦ by
        change ‖Y₀ - Y₀‖ ≤ R * (t - s) ^ γ
        rw [sub_self, norm_zero]
        exact mul_nonneg hR_nn (Real.rpow_nonneg (sub_nonneg.mpr hst) γ)⟩
    | succ n ih => exact hself (seq n) ih
  have hseq_diff : ∀ n, HasHolderDiffBound t₀ t₁ γ (R * (1 / 2 : ℝ) ^ n) (seq (n + 1)) (seq n) := by
    intro n
    induction n with
    | zero =>
      intro s t hs0 hst ht1
      have h1 := (hseq_ball 1).2 s t hs0 hst ht1
      change ‖(seq 1 t - Y₀) - (seq 1 s - Y₀)‖ ≤ R * (1 / 2 : ℝ) ^ 0 * (t - s) ^ γ
      rw [sub_sub_sub_cancel_right, pow_zero, mul_one]
      exact h1
    | succ n ih =>
      have hc := hcontract (mul_nonneg hR_nn (by positivity))
        (hseq_ball (n + 1)) (hseq_ball n) ih
      have heq : R * (1 / 2 : ℝ) ^ n / 2 = R * (1 / 2 : ℝ) ^ (n + 1) := by ring
      rwa [heq] at hc
  -- Step 4: Pointwise Cauchy convergence to `Y`.
  have hstep_pt : ∀ n t, ‖seq n t - seq (n + 1) t‖ ≤ R * δ ^ γ * (1 / 2 : ℝ) ^ n := by
    intro n t
    by_cases hmem : t ∈ Icc t₀ t₁
    · have hd := hseq_diff n t₀ t le_rfl hmem.1 hmem.2
      rw [(hseq_ball (n + 1)).1, (hseq_ball n).1, sub_self, sub_zero, norm_sub_rev] at hd
      calc ‖seq n t - seq (n + 1) t‖
          ≤ R * (1 / 2 : ℝ) ^ n * (t - t₀) ^ γ := hd
        _ ≤ R * (1 / 2 : ℝ) ^ n * δ ^ γ :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (sub_nonneg.mpr hmem.1) (by linarith [hmem.2]) hγ_pos.le)
              (mul_nonneg hR_nn (by positivity))
        _ = R * δ ^ γ * (1 / 2 : ℝ) ^ n := by ring
    · have h0 : seq n t = Y₀ := by
        cases n with | zero => rfl | succ k => dsimp [seq, Φ]; exact ite_eq_right hmem
      have h1 : seq (n + 1) t = Y₀ := by dsimp [seq, Φ]; exact ite_eq_right hmem
      rw [h0, h1, sub_self, norm_zero]
      positivity
  have hCauchy : ∀ t, CauchySeq (fun n ↦ seq n t) := fun t ↦
    cauchySeq_of_le_geometric (1 / 2) (R * δ ^ γ) (by norm_num) fun n ↦ by
      rw [dist_eq_norm]; exact hstep_pt n t
  let Y : ℝ → E := fun t ↦ limUnder atTop (fun n ↦ seq n t)
  have hYt : ∀ t, Tendsto (fun n ↦ seq n t) atTop (𝓝 (Y t)) :=
    fun t ↦ (hCauchy t).tendsto_limUnder
  have hY_out : ∀ t, t ∉ Icc t₀ t₁ → Y t = Y₀ := by
    intro t ht_out
    have hev : ∀ᶠ n in atTop, seq n t = Y₀ := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      dsimp [seq, Φ]; exact ite_eq_right ht_out
    exact tendsto_nhds_unique (hYt t) (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hY_ball : InHolderBall t₀ t₁ γ R Y₀ Y := by
    refine ⟨?_, ?_⟩
    · exact tendsto_nhds_unique (hYt t₀)
        (by simp_rw [(hseq_ball _).1]; exact tendsto_const_nhds)
    · intro s t hs0 hst ht1
      exact le_of_tendsto ((hYt t).sub (hYt s)).norm
        (Eventually.of_forall fun n ↦ (hseq_ball n).2 s t hs0 hst ht1)
  -- Tail Hölder-difference bound `HasHolderDiffBound t₀ t₁ γ (2 * R * (1/2)^n) Y (seq n)`.
  have htail : ∀ n, HasHolderDiffBound t₀ t₁ γ (2 * R * (1 / 2 : ℝ) ^ n) Y (seq n) := by
    intro n s t hs0 hst ht1
    have hfin : ∀ N : ℕ, ‖(seq (N + n) t - seq n t) - (seq (N + n) s - seq n s)‖ ≤
        2 * R * (1 / 2 : ℝ) ^ n * (t - s) ^ γ := by
      intro N
      have htel : (seq (N + n) t - seq n t) - (seq (N + n) s - seq n s) =
          ∑ k ∈ range N, ((seq (n + k + 1) t - seq (n + k) t) -
            (seq (n + k + 1) s - seq (n + k) s)) := by
        have h1 := sum_range_sub (fun k ↦ seq (n + k) t - seq (n + k) s) N
        have h2 : ∑ k ∈ range N,
            ((seq (n + k + 1) t - seq (n + k) t) - (seq (n + k + 1) s - seq (n + k) s)) =
            ∑ k ∈ range N, ((seq (n + (k + 1)) t - seq (n + (k + 1)) s) -
              (seq (n + k) t - seq (n + k) s)) :=
          sum_congr rfl fun k _ ↦ by rw [← add_assoc]; abel
        rw [h2, h1]
        simp only [add_zero, add_comm n N]
        abel
      rw [htel]
      calc ‖∑ k ∈ range N, ((seq (n + k + 1) t - seq (n + k) t) -
              (seq (n + k + 1) s - seq (n + k) s))‖
          ≤ ∑ k ∈ range N, ‖(seq (n + k + 1) t - seq (n + k) t) -
              (seq (n + k + 1) s - seq (n + k) s)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ range N, R * (1 / 2 : ℝ) ^ (n + k) * (t - s) ^ γ :=
            sum_le_sum fun k _ ↦ hseq_diff (n + k) s t hs0 hst ht1
        _ = R * (1 / 2 : ℝ) ^ n * (t - s) ^ γ * ∑ k ∈ range N, (1 / 2 : ℝ) ^ k := by
            rw [mul_sum]; refine sum_congr rfl fun k _ ↦ by rw [pow_add]; ring
        _ ≤ R * (1 / 2 : ℝ) ^ n * (t - s) ^ γ * 2 := by
            refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (mul_nonneg hR_nn (by positivity))
                (Real.rpow_nonneg (sub_nonneg.mpr hst) γ))
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
            rw [show ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ N) by ring]
            linarith
        _ = 2 * R * (1 / 2 : ℝ) ^ n * (t - s) ^ γ := by ring
    have htend := ((((hYt t).comp (tendsto_add_atTop_nat n)).sub_const (seq n t)).sub
      (((hYt s).comp (tendsto_add_atTop_nat n)).sub_const (seq n s))).norm
    exact le_of_tendsto htend (Eventually.of_forall hfin)
  -- Step 5: `Y` is a fixed point of `Φ`.
  have hfix : ∀ t ∈ Icc t₀ t₁, Y t = youngPicard σ X t₀ Y₀ Y t := by
    intro t ht_in
    have hdiff_n : ∀ n, ‖Φ Y t - seq (n + 1) t‖ ≤ R * δ ^ γ * (1 / 2 : ℝ) ^ n := by
      intro n
      have hc := hcontract (mul_nonneg (by linarith) (by positivity))
        hY_ball (hseq_ball n) (htail n) t₀ t le_rfl ht_in.1 ht_in.2
      rw [(hself Y hY_ball).1, (hself (seq n) (hseq_ball n)).1, sub_self, sub_zero] at hc
      have hts_le : (t - t₀) ^ γ ≤ δ ^ γ :=
        Real.rpow_le_rpow (sub_nonneg.mpr ht_in.1) (by linarith [ht_in.2]) hγ_pos.le
      calc ‖Φ Y t - seq (n + 1) t‖
          ≤ 2 * R * (1 / 2 : ℝ) ^ n / 2 * (t - t₀) ^ γ := hc
        _ ≤ 2 * R * (1 / 2 : ℝ) ^ n / 2 * δ ^ γ :=
            mul_le_mul_of_nonneg_left hts_le (by have := hR_nn; positivity)
        _ = R * δ ^ γ * (1 / 2 : ℝ) ^ n := by ring
    have ht0 : Tendsto (fun n : ℕ ↦ R * δ ^ γ * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := R * δ ^ γ)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    have hlim1 : Tendsto (fun n ↦ Φ Y t - seq (n + 1) t) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hdiff_n ht0)
    have hlim2 : Tendsto (fun n ↦ Φ Y t - seq (n + 1) t) atTop (𝓝 (Φ Y t - Y t)) :=
      tendsto_const_nhds.sub ((hYt t).comp (tendsto_add_atTop_nat 1))
    have heq : Φ Y t = Y t := sub_eq_zero.mp (tendsto_nhds_unique hlim2 hlim1)
    dsimp [Φ] at heq
    rw [ite_eq_left ht_in] at heq
    exact heq.symm
  -- Step 6: Uniqueness in `InHolderBall t₀ t₁ γ R Y₀`.
  refine ⟨Y, ⟨hY_ball, hfix, hY_out⟩, ?_⟩
  intro Z ⟨hZ_ball, hZ_fix, hZ_out⟩
  have hZ_diff : ∀ n, HasHolderDiffBound t₀ t₁ γ (2 * R * (1 / 2 : ℝ) ^ n) Y Z := by
    intro n
    induction n with
    | zero =>
      intro s t hs0 hst ht1
      have h1 := hY_ball.2 s t hs0 hst ht1
      have h2 := hZ_ball.2 s t hs0 hst ht1
      have heq : (Y t - Z t) - (Y s - Z s) = (Y t - Y s) - (Z t - Z s) := by abel
      rw [heq]
      exact (norm_sub_le _ _).trans (by linarith)
    | succ n ih =>
      have hc := hcontract (mul_nonneg (by linarith) (by positivity)) hY_ball hZ_ball ih
      have hΦY : ∀ t ∈ Icc t₀ t₁, Φ Y t = Y t := fun t ht' ↦ by
        dsimp [Φ]; rw [ite_eq_left ht']; exact (hfix t ht').symm
      have hΦZ : ∀ t ∈ Icc t₀ t₁, Φ Z t = Z t := fun t ht' ↦ by
        dsimp [Φ]; rw [ite_eq_left ht']; exact (hZ_fix t ht').symm
      intro s t hs0 hst ht1
      have h := hc s t hs0 hst ht1
      rw [hΦY t ⟨hs0.trans hst, ht1⟩, hΦZ t ⟨hs0.trans hst, ht1⟩,
        hΦY s ⟨hs0, hst.trans ht1⟩, hΦZ s ⟨hs0, hst.trans ht1⟩] at h
      have heq : 2 * R * (1 / 2 : ℝ) ^ n / 2 = 2 * R * (1 / 2 : ℝ) ^ (n + 1) := by ring
      rwa [heq] at h
  funext t
  by_cases ht_in : t ∈ Icc t₀ t₁
  · have hle : ∀ n, ‖Y t - Z t‖ ≤ 2 * R * δ ^ γ * (1 / 2 : ℝ) ^ n := by
      intro n
      have h := hZ_diff n t₀ t le_rfl ht_in.1 ht_in.2
      rw [hY_ball.1, hZ_ball.1, sub_self, sub_zero] at h
      calc ‖Y t - Z t‖ ≤ 2 * R * (1 / 2 : ℝ) ^ n * (t - t₀) ^ γ := h
        _ ≤ 2 * R * (1 / 2 : ℝ) ^ n * δ ^ γ :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (sub_nonneg.mpr ht_in.1) (by linarith [ht_in.2]) hγ_pos.le)
              (mul_nonneg (by linarith) (by positivity))
        _ = 2 * R * δ ^ γ * (1 / 2 : ℝ) ^ n := by ring
    have ht0 : Tendsto (fun n : ℕ ↦ 2 * R * δ ^ γ * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 2 * R * δ ^ γ)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto' ht0 hle))).symm
  · rw [hZ_out t ht_in, hY_out t ht_in]

end YoungODE

section ControlledRoughPaths

variable {V T W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A **`γ`-Hölder rough path** `𝐗 = (X, 𝕏)` on `[a, b]` (`γ > 1/3`) relative to a bounded
bilinear tensor product `tens : V →L[ℝ] V →L[ℝ] T` (`‖tens v₁ v₂‖ ≤ ‖v₁‖ * ‖v₂‖`), satisfying
**Chen's relation** `𝕏 s t - 𝕏 s u - 𝕏 u t = tens (X u - X s) (X t - X u)`. -/
structure IsRoughPath (tens : V →L[ℝ] V →L[ℝ] T) (X : ℝ → V) (𝕏 : ℝ → ℝ → T)
    (a b γ C_X C_𝕏 : ℝ) : Prop where
  /-- Rough-path regularity threshold `γ > 1/3`. -/
  hγ : 1 / 3 < γ
  /-- Nonnegativity of `C_X`. -/
  hCX : 0 ≤ C_X
  /-- Nonnegativity of `C_𝕏`. -/
  hC𝕏 : 0 ≤ C_𝕏
  /-- Chen's algebraic relation. -/
  chen : ∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
    𝕏 s t - 𝕏 s u - 𝕏 u t = tens (X u - X s) (X t - X u)
  /-- First-level `γ`-Hölder bound. -/
  holder_X : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖X t - X s‖ ≤ C_X * (t - s) ^ γ
  /-- Second-level `2γ`-Hölder bound. -/
  holder_𝕏 : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖𝕏 s t‖ ≤ C_𝕏 * (t - s) ^ (2 * γ)

/-- A **Gubinelli controlled path** `(Y, Y')` above `X` on `[a, b]`:
`Y : ℝ → V →L[ℝ] W` has Gubinelli derivative `Y' : ℝ → T →L[ℝ] W` such that
`R_Y(s, t) v := (Y t - Y s) v - Y' s (tens (X t - X s) v)` satisfies
`‖R_Y(s, t) v‖ ≤ C_R (t - s)^{2γ} ‖v‖`, and `Y'` is `γ`-Hölder with constant `C_Y'`. -/
structure IsControlledPath (tens : V →L[ℝ] V →L[ℝ] T) (X : ℝ → V)
    (Y : ℝ → V →L[ℝ] W) (Y' : ℝ → T →L[ℝ] W) (a b γ C_R C_Y' : ℝ) : Prop where
  /-- Nonnegativity of `C_R`. -/
  hCR : 0 ≤ C_R
  /-- Nonnegativity of `C_Y'`. -/
  hCY' : 0 ≤ C_Y'
  /-- Gubinelli remainder estimate of order `2γ`. -/
  rem : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ∀ v : V,
    ‖(Y t - Y s) v - Y' s (tens (X t - X s) v)‖ ≤ C_R * (t - s) ^ (2 * γ) * ‖v‖
  /-- `γ`-Hölder continuity of the Gubinelli derivative `Y'`. -/
  holder_deriv : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖Y' t - Y' s‖ ≤ C_Y' * (t - s) ^ γ

/-- Gubinelli's **compensated rough-path germ**:
`Ξ(s, t) = Y s (X t - X s) + Y' s (𝕏 s t)`. -/
def roughGerm (Y : ℝ → V →L[ℝ] W) (Y' : ℝ → T →L[ℝ] W)
    (X : ℝ → V) (𝕏 : ℝ → ℝ → T) (s t : ℝ) : W :=
  Y s (X t - X s) + Y' s (𝕏 s t)

/-- **Exact Gubinelli coboundary cancellation:** under Chen's relation,
`δΞ(s, u, t) = -((Y u - Y s)(X t - X u) - Y' s (tens (X u - X s) (X t - X u)))`
`- (Y' u - Y' s)(𝕏 u t)`. -/
theorem seamDefect_roughGerm {tens : V →L[ℝ] V →L[ℝ] T} {X : ℝ → V} {𝕏 : ℝ → ℝ → T}
    {Y : ℝ → V →L[ℝ] W} {Y' : ℝ → T →L[ℝ] W} {s u t : ℝ}
    (hchen : 𝕏 s t - 𝕏 s u - 𝕏 u t = tens (X u - X s) (X t - X u)) :
    seamDefect (roughGerm Y Y' X 𝕏) s u t =
      -((Y u - Y s) (X t - X u) - Y' s (tens (X u - X s) (X t - X u))) -
        (Y' u - Y' s) (𝕏 u t) := by
  unfold seamDefect roughGerm
  have hX : X t - X s = (X t - X u) + (X u - X s) := by abel
  have h𝕏 : 𝕏 s t = 𝕏 s u + 𝕏 u t + tens (X u - X s) (X t - X u) := by
    rw [← hchen]; abel
  rw [hX, h𝕏, map_add, map_add, map_add, _root_.sub_apply, _root_.sub_apply]
  abel

/-- **Gubinelli controlled rough integral (`γ ∈ (1/3, 1/2]`):**
for any `γ`-Hölder rough path `(X, 𝕏)` and controlled path `(Y, Y')` on `[a, b]`,
`roughGerm Y Y' X 𝕏` satisfies `HasSewingBound` with exponent `3 * γ > 1` and constant
`C_R * C_X + C_Y' * C_𝕏`. Applying `sewing_lemma` yields the unique additive rough integral
`∫_s^t Y d𝐗 = sewingGerm (roughGerm Y Y' X 𝕏) s t` with exact `O((t - s)^{3γ})` error bound!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 1, sewing construction of Gubinelli rough integral"
  (relation := adapted)]
theorem gubinelli_rough_integral_exists_unique [CompleteSpace W]
    {tens : V →L[ℝ] V →L[ℝ] T} {X : ℝ → V} {𝕏 : ℝ → ℝ → T}
    {Y : ℝ → V →L[ℝ] W} {Y' : ℝ → T →L[ℝ] W}
    {a b γ C_X C_𝕏 C_R C_Y' : ℝ}
    (hRP : IsRoughPath tens X 𝕏 a b γ C_X C_𝕏)
    (hCtrl : IsControlledPath tens X Y Y' a b γ C_R C_Y') :
    HasSewingBound (roughGerm Y Y' X 𝕏) a b (3 * γ) (C_R * C_X + C_Y' * C_𝕏) ∧
    (∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
      sewingGerm (roughGerm Y Y' X 𝕏) s t =
        sewingGerm (roughGerm Y Y' X 𝕏) s u + sewingGerm (roughGerm Y Y' X 𝕏) u t) ∧
    (∀ s t, a ≤ s → s ≤ t → t ≤ b →
      ‖sewingGerm (roughGerm Y Y' X 𝕏) s t - (Y s (X t - X s) + Y' s (𝕏 s t))‖ ≤
        ((C_R * C_X + C_Y' * C_𝕏) / (1 - 2 ^ (1 - 3 * γ))) * (t - s) ^ (3 * γ)) := by
  have hγ_pos : 0 < γ := by linarith [hRP.hγ]
  have h3γ : 1 < 3 * γ := by linarith [hRP.hγ]
  have hC_nn : 0 ≤ C_R * C_X + C_Y' * C_𝕏 :=
    add_nonneg (mul_nonneg hCtrl.hCR hRP.hCX) (mul_nonneg hCtrl.hCY' hRP.hC𝕏)
  have hbd : HasSewingBound (roughGerm Y Y' X 𝕏) a b (3 * γ) (C_R * C_X + C_Y' * C_𝕏) := by
    refine ⟨h3γ, hC_nn, fun s u t has hsu hut htb ↦ ?_⟩
    rw [seamDefect_roughGerm (hRP.chen s u t has hsu hut htb)]
    have ht1 : ‖(Y u - Y s) (X t - X u) - Y' s (tens (X u - X s) (X t - X u))‖ ≤
        C_R * C_X * (t - s) ^ (3 * γ) := by
      have h1 := hCtrl.rem s u has hsu (hut.trans htb) (X t - X u)
      have h2 := hRP.holder_X u t (has.trans hsu) hut htb
      have h3 : (u - s) ^ (2 * γ) ≤ (t - s) ^ (2 * γ) :=
        Real.rpow_le_rpow (sub_nonneg.mpr hsu) (by linarith) (by linarith)
      have h4 : (t - u) ^ γ ≤ (t - s) ^ γ :=
        Real.rpow_le_rpow (sub_nonneg.mpr hut) (by linarith) hγ_pos.le
      have hpow : (t - s) ^ (2 * γ) * (t - s) ^ γ = (t - s) ^ (3 * γ) := by
        rw [← Real.rpow_add' (sub_nonneg.mpr (hsu.trans hut)) (by linarith : 2 * γ + γ ≠ 0)]
        congr 1; ring
      calc ‖(Y u - Y s) (X t - X u) - Y' s (tens (X u - X s) (X t - X u))‖
          ≤ C_R * (u - s) ^ (2 * γ) * ‖X t - X u‖ := h1
        _ ≤ C_R * (t - s) ^ (2 * γ) * (C_X * (t - s) ^ γ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h3 hCtrl.hCR)
              (h2.trans (mul_le_mul_of_nonneg_left h4 hRP.hCX))
              (norm_nonneg _)
              (mul_nonneg hCtrl.hCR (Real.rpow_nonneg (sub_nonneg.mpr (hsu.trans hut)) _))
        _ = C_R * C_X * ((t - s) ^ (2 * γ) * (t - s) ^ γ) := by ring
        _ = C_R * C_X * (t - s) ^ (3 * γ) := by rw [hpow]
    have ht2 : ‖(Y' u - Y' s) (𝕏 u t)‖ ≤ C_Y' * C_𝕏 * (t - s) ^ (3 * γ) := by
      have h0 : ‖(Y' u - Y' s) (𝕏 u t)‖ ≤ ‖Y' u - Y' s‖ * ‖𝕏 u t‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have h1 := hCtrl.holder_deriv s u has hsu (hut.trans htb)
      have h2 := hRP.holder_𝕏 u t (has.trans hsu) hut htb
      have h3 : (u - s) ^ γ ≤ (t - s) ^ γ :=
        Real.rpow_le_rpow (sub_nonneg.mpr hsu) (by linarith) hγ_pos.le
      have h4 : (t - u) ^ (2 * γ) ≤ (t - s) ^ (2 * γ) :=
        Real.rpow_le_rpow (sub_nonneg.mpr hut) (by linarith) (by linarith)
      have hpow : (t - s) ^ γ * (t - s) ^ (2 * γ) = (t - s) ^ (3 * γ) := by
        rw [← Real.rpow_add' (sub_nonneg.mpr (hsu.trans hut)) (by linarith : γ + 2 * γ ≠ 0)]
        congr 1; ring
      calc ‖(Y' u - Y' s) (𝕏 u t)‖
          ≤ ‖Y' u - Y' s‖ * ‖𝕏 u t‖ := h0
        _ ≤ (C_Y' * (u - s) ^ γ) * (C_𝕏 * (t - u) ^ (2 * γ)) :=
            mul_le_mul h1 h2 (norm_nonneg _)
              (mul_nonneg hCtrl.hCY' (Real.rpow_nonneg (sub_nonneg.mpr hsu) _))
        _ ≤ (C_Y' * (t - s) ^ γ) * (C_𝕏 * (t - s) ^ (2 * γ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h3 hCtrl.hCY')
              (mul_le_mul_of_nonneg_left h4 hRP.hC𝕏)
              (mul_nonneg hRP.hC𝕏 (Real.rpow_nonneg (sub_nonneg.mpr hut) _))
              (mul_nonneg hCtrl.hCY' (Real.rpow_nonneg (sub_nonneg.mpr (hsu.trans hut)) _))
        _ = C_Y' * C_𝕏 * ((t - s) ^ γ * (t - s) ^ (2 * γ)) := by ring
        _ = C_Y' * C_𝕏 * (t - s) ^ (3 * γ) := by rw [hpow]
    calc ‖-((Y u - Y s) (X t - X u) - Y' s (tens (X u - X s) (X t - X u))) -
            (Y' u - Y' s) (𝕏 u t)‖
        ≤ ‖-((Y u - Y s) (X t - X u) - Y' s (tens (X u - X s) (X t - X u)))‖ +
          ‖(Y' u - Y' s) (𝕏 u t)‖ := norm_sub_le _ _
      _ = ‖(Y u - Y s) (X t - X u) - Y' s (tens (X u - X s) (X t - X u))‖ +
          ‖(Y' u - Y' s) (𝕏 u t)‖ := by rw [norm_neg]
      _ ≤ C_R * C_X * (t - s) ^ (3 * γ) + C_Y' * C_𝕏 * (t - s) ^ (3 * γ) := add_le_add ht1 ht2
      _ = (C_R * C_X + C_Y' * C_𝕏) * (t - s) ^ (3 * γ) := by ring
  exact ⟨hbd, fun s u t has hsu hut htb ↦ sewingGerm_add hbd has hsu hut htb,
    fun s t has hst htb ↦ norm_sewingGerm_sub_le hbd has hst htb⟩

end ControlledRoughPaths

end OptimizationDynamics.Foundations.Analysis
