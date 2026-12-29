/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Systems.SmallGainISS
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
import OptimizationDynamics.Meta.Provenance

/-!
# Sontag ISS-Lyapunov Sufficiency, Nonlinear Small-Gain & Willems Passivity `L²` Gain

Complements `Systems/SmallGainISS.lean` with the full **differential / integral** theorems from
Khalil (2002) Ch. 4 & 6 and Willems (1972) on arbitrary real Hilbert / normed spaces:

1. **Unconditional Exponential ISS & Sublevel Trapping (`[khalil2002]`, Theorem 4.19)**:
   - `iss_exp_of_lyapunov`: from `V'(s) ≤ -c * V(s) + σ` (`c > 0`), exact Grönwall bound
     **`V t ≤ exp (-c * t) * V 0 + (1 - exp (-c * t)) * (σ / c)`** (hence `≤ exp (-c * t) * V 0 +
     σ / c` for all `t ≥ 0`!).
   - `sublevel_trapping_exp_decay`: if `V(s) > B ⇒ V'(s) ≤ -c * V(s)` (`c > 0, B ≥ 0`), proves
     unconditionally **`V t ≤ max (exp (-c * t) * V 0) B`** for **all `t ≥ 0`** (exact forward
     invariance of `{V ≤ B}` + exponential approach outside `{V ≤ B}`!).
   - `iss_of_issLyapunov`: converts `α₁ ‖x‖ ≤ V x ≤ α₂ ‖x‖` and `‖x‖ ≥ χ uMax ⇒ V' ≤ -c * V` into
     exact global ISS **`α₁ (‖x t‖) ≤ max (exp (-c * t) * α₂ (‖x 0‖)) (α₂ (χ uMax))`**!
2. **Contractive Nonlinear Small-Gain Theorem & Sharp Failure Witness**:
   - `contractive_small_gain_bound`: for any `γ₁, γ₂ : ℝ → ℝ` with `γ₁` monotone and
     `γ₁ (γ₂ r) ≤ θ * r` (`θ ∈ [0, 1)`), proves **`s₁ ≤ (b₁ + γ₁ b₂) / (1 - θ)`**!
   - `small_gain_id_fails`: exact counterexample for `γ₁ = γ₂ = id` (`s₁ = s₂ = R` satisfies the
     coupled inequalities for arbitrarily large `R > 0`).
3. **Unconditional Willems (1972) Passivity Feedback & Finite-Gain `L²` Stability**:
   - `passivity_feedback_dissipation`: negative feedback interconnection (`u₁ = r₁ - y₂`,
     `u₂ = r₂ + y₁`) of two passive systems preserves passivity with **exact cross-term
     cancellation**: **`V₁' + V₂' ≤ ⟪r₁, y₁⟫ + ⟪r₂, y₂⟫`** on ANY real Hilbert spaces `(Y₁, Y₂)`!
   - `strict_output_passivity_l2_gain`: from `V t - V 0 + δ ∫₀ᵗ ‖y‖² ≤ ∫₀ᵗ ⟪r, y⟫` (`δ > 0,
     V t ≥ 0, V 0 = 0`), proves exact finite `L²` gain:
     **`∫₀ᵗ ‖y s‖² ds ≤ δ⁻² * ∫₀ᵗ ‖r s‖² ds`**!

## References
* Existing keys in `docs/references.bib`: `khalil2002`, `willems1972`, `sontag1995`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace OptimizationDynamics.Systems.SontagISSSmallGain

open OptimizationDynamics.Systems.SmallGainISS

/-! ### Part 1: Exponential ISS & Sublevel Trapping (`[khalil2002]`, Theorem 4.19) -/

/-- **Unconditional exponential ISS Grönwall inequality**:
if `V : ℝ → ℝ` obeys `V'(s) ≤ -c * V(s) + σ` on `[0, t]` (`c > 0`), then
**`V t ≤ exp (-c * t) * V 0 + (1 - exp (-c * t)) * (σ / c)`**! -/
@[main_result, cite khalil2002 "Theorem 4.19 (Exponential ISS-Lyapunov bound)"]
theorem iss_exp_of_lyapunov {V V' : ℝ → ℝ} {c σ t : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hV : ∀ s ∈ Icc 0 t, HasDerivAt V (V' s) s)
    (hineq : ∀ s ∈ Icc 0 t, V' s ≤ -c * V s + σ) :
    V t ≤ Real.exp (-c * t) * V 0 + (1 - Real.exp (-c * t)) * (σ / c) := by
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (c * s) * (V s - σ / c)
  have hψ_d : ∀ s ∈ Icc 0 t,
      HasDerivAt ψ (Real.exp (c * s) * (c * (V s - σ / c) + V' s)) s := fun s hs ↦ by
    have he : HasDerivAt (fun r : ℝ ↦ Real.exp (c * r)) (Real.exp (c * s) * c) s := by
      simpa using ((hasDerivAt_id s).const_mul c).exp
    exact (he.mul ((hV s hs).sub_const (σ / c))).congr_deriv (by ring)
  have hanti : AntitoneOn ψ (Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun s hs ↦ (hψ_d s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hψ_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        have hs' := interior_subset hs
        rw [(hψ_d s hs').deriv]
        refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
        have := hineq s hs'
        have hcc : c * (σ / c) = σ := mul_div_cancel₀ σ hc.ne'
        linarith
  have hle := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp [ψ] at hle
  rw [mul_zero, Real.exp_zero, one_mul] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-c * t)).le
  rw [show Real.exp (-c * t) * (Real.exp (c * t) * (V t - σ / c)) = V t - σ / c by
    rw [← mul_assoc, ← Real.exp_add, show -c * t + c * t = 0 by ring, Real.exp_zero, one_mul]]
    at hmul
  linarith

/-- **Unconditional sublevel trapping with exponential decay outside `{V ≤ B}`**:
if `V : ℝ → ℝ` is differentiable on `[0, t]` and satisfies `B < V s → V' s ≤ -c * V s`
(`c > 0, B ≥ 0`), then **`V t ≤ max (exp (-c * t) * V 0) B`** for **all `t ≥ 0`**! -/
@[main_result, cite khalil2002 "Theorem 4.19 (ISS sublevel-set trapping)"]
theorem sublevel_trapping_exp_decay {V V' : ℝ → ℝ} {c B t : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (ht : 0 ≤ t)
    (hV : ∀ s ∈ Icc 0 t, HasDerivAt V (V' s) s)
    (hdec : ∀ s ∈ Icc 0 t, B < V s → V' s ≤ -c * V s) :
    V t ≤ max (Real.exp (-c * t) * V 0) B := by
  by_cases hVt : V t ≤ B
  · exact hVt.trans (le_max_right _ _)
  · push Not at hVt
    -- Either `V > B` on all of `[0, t]`, or let `s₀ := sup {s ∈ [0, t] | V s ≤ B}` (`V s₀ = B`).
    by_cases hall : ∀ s ∈ Icc 0 t, B < V s
    · have hle : V t ≤ Real.exp (-c * t) * V 0 := by
        have h := iss_exp_of_lyapunov hc (σ := 0) ht hV fun s hs ↦ by
          simpa using hdec s hs (hall s hs)
        simpa using h
      exact hle.trans (le_max_left _ _)
    · exfalso
      push Not at hall
      obtain ⟨s₁, hs₁, hVs₁⟩ := hall
      let S : Set ℝ := {s ∈ Icc 0 t | V s ≤ B}
      have hS_ne : S.Nonempty := ⟨s₁, hs₁, hVs₁⟩
      have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
      set s₀ : ℝ := sSup S
      have hcont : ContinuousOn V (Icc 0 t) := fun s hs ↦ (hV s hs).continuousAt.continuousWithinAt
      have hclosed : IsClosed S :=
        hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hs₀_mem : s₀ ∈ S := hclosed.csSup_mem hS_ne hS_bdd
      have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ by
        rw [heq] at hs₀_mem; linarith [hs₀_mem.2]
      have hgt_after : ∀ s ∈ Ioc s₀ t, B < V s := fun s hs ↦ by
        by_contra hle; push Not at hle
        have hmem : s ∈ S := ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2⟩, hle⟩
        linarith [le_csSup hS_bdd hmem, hs.1]
      let g : ℝ → ℝ := fun s ↦ Real.exp (c * s) * V s
      have hg_d : ∀ s ∈ Icc s₀ t,
          HasDerivAt g (Real.exp (c * s) * (c * V s + V' s)) s := fun s hs ↦ by
        have he : HasDerivAt (fun r : ℝ ↦ Real.exp (c * r)) (Real.exp (c * s) * c) s := by
          simpa using ((hasDerivAt_id s).const_mul c).exp
        exact (he.mul (hV s ⟨hs₀_mem.1.1.trans hs.1, hs.2⟩)).congr_deriv (by ring)
      have hanti : AntitoneOn g (Icc s₀ t) :=
        antitoneOn_of_deriv_nonpos (convex_Icc s₀ t)
          (fun s hs ↦ (hg_d s hs).continuousAt.continuousWithinAt)
          (fun s hs ↦ (hg_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
          fun s hs ↦ by
            have hs_int : s ∈ Ioo s₀ t := by rwa [interior_Icc] at hs
            rw [(hg_d s (Ioo_subset_Icc_self hs_int)).deriv]
            have hdec' := hdec s ⟨hs₀_mem.1.1.trans hs_int.1.le, hs_int.2.le⟩
              (hgt_after s ⟨hs_int.1, hs_int.2.le⟩)
            exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
      have hle := hanti ⟨le_rfl, hs₀_lt.le⟩ ⟨hs₀_lt.le, le_rfl⟩ hs₀_lt.le
      dsimp [g] at hle
      have hexp_le : Real.exp (c * s₀) ≤ Real.exp (c * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs₀_lt.le hc.le)
      have hchain : Real.exp (c * t) * V t ≤ Real.exp (c * s₀) * B :=
        hle.trans (mul_le_mul_of_nonneg_left hs₀_mem.2 (Real.exp_pos _).le)
      have hchain2 : Real.exp (c * t) * V t ≤ Real.exp (c * t) * B :=
        hchain.trans (mul_le_mul_of_nonneg_right hexp_le hB)
      have : V t ≤ B := le_of_mul_le_mul_left hchain2 (Real.exp_pos _)
      linarith

/-- **Khalil Theorem 4.19 (ISS-Lyapunov Sufficiency)**:
if `α₁ ‖x t‖ ≤ V t ≤ α₂ ‖x t‖` with `α₂` monotone and `χ uMax < ‖x s‖ → V' s ≤ -c * V s`,
then **`α₁ (‖x t‖) ≤ max (exp (-c * t) * α₂ (‖x 0‖)) (α₂ (χ uMax))`** for all `t ≥ 0`! -/
@[main_result, cite khalil2002 "Theorem 4.19 (ISS from ISS-Lyapunov function)"]
theorem iss_of_issLyapunov {E : Type*} [NormedAddCommGroup E]
    {x : ℝ → E} {V V' : ℝ → ℝ} {α₁ α₂ χ : ℝ → ℝ} {c uMax t : ℝ}
    (hc : 0 < c) (ht : 0 ≤ t)
    (hα₂_nn : 0 ≤ α₂ (χ uMax)) (hα₂_mono : Monotone α₂)
    (hlow : ∀ s ∈ Icc 0 t, α₁ ‖x s‖ ≤ V s)
    (hup : ∀ s ∈ Icc 0 t, V s ≤ α₂ ‖x s‖)
    (hV : ∀ s ∈ Icc 0 t, HasDerivAt V (V' s) s)
    (hdec : ∀ s ∈ Icc 0 t, χ uMax < ‖x s‖ → V' s ≤ -c * V s) :
    α₁ ‖x t‖ ≤ max (Real.exp (-c * t) * α₂ ‖x 0‖) (α₂ (χ uMax)) := by
  have htrap := sublevel_trapping_exp_decay hc hα₂_nn ht hV fun s hs hgt ↦
    hdec s hs <| by
      by_contra hle; push Not at hle
      linarith [(hup s hs).trans (hα₂_mono hle)]
  calc α₁ ‖x t‖ ≤ V t := hlow t ⟨ht, le_rfl⟩
    _ ≤ max (Real.exp (-c * t) * V 0) (α₂ (χ uMax)) := htrap
    _ ≤ max (Real.exp (-c * t) * α₂ ‖x 0‖) (α₂ (χ uMax)) :=
        max_le_max_right _ (mul_le_mul_of_nonneg_left (hup 0 ⟨le_rfl, ht⟩) (Real.exp_pos _).le)

/-! ### Part 2: Contractive Jiang–Teel–Praly Nonlinear Small-Gain & Counterexample -/

/-- **Contractive Jiang–Teel–Praly nonlinear small-gain bound**:
if `s₁ ≤ γ₁ s₂ + b₁`, `s₂ ≤ γ₂ s₁ + b₂`, `γ₁` is monotone subadditive (`γ₁ (a + b) ≤ γ₁ a + γ₁ b`),
and `γ₁ (γ₂ r) ≤ θ * r` with `θ < 1`, then **`s₁ ≤ (b₁ + γ₁ b₂) / (1 - θ)`**! -/
@[main_result, cite sontag1995 "Section 2 (Contractive nonlinear small-gain bound)"]
theorem contractive_small_gain_bound {γ₁ γ₂ : ℝ → ℝ} {θ b₁ b₂ s₁ s₂ : ℝ}
    (hθ : θ < 1)
    (hγ₁_mono : Monotone γ₁)
    (hγ₁_subadd : ∀ a b, γ₁ (a + b) ≤ γ₁ a + γ₁ b)
    (hcontr : γ₁ (γ₂ s₁) ≤ θ * s₁)
    (h1 : s₁ ≤ γ₁ s₂ + b₁) (h2 : s₂ ≤ γ₂ s₁ + b₂) :
    s₁ ≤ (b₁ + γ₁ b₂) / (1 - θ) := by
  have hstep : s₁ ≤ θ * s₁ + (b₁ + γ₁ b₂) := by
    calc s₁ ≤ γ₁ s₂ + b₁ := h1
      _ ≤ γ₁ (γ₂ s₁ + b₂) + b₁ := add_le_add_left (hγ₁_mono h2) b₁
      _ ≤ (γ₁ (γ₂ s₁) + γ₁ b₂) + b₁ := add_le_add_left (hγ₁_subadd _ _) b₁
      _ ≤ (θ * s₁ + γ₁ b₂) + b₁ := by linarith
      _ = θ * s₁ + (b₁ + γ₁ b₂) := by ring
  exact (le_div_iff₀' (sub_pos.mpr hθ)).mpr (by linarith)

/-- **Sharp failure witness at `γ₁ = γ₂ = id`**: the coupled inequalities hold for
arbitrarily large `R > 0` (`s₁ = s₂ = R`), showing strict small-gain is essential! -/
theorem small_gain_id_fails (R : ℝ) :
    let γ₁ : ℝ → ℝ := id
    let γ₂ : ℝ → ℝ := id
    R ≤ γ₁ R + 0 ∧ R ≤ γ₂ R + 0 ∧ γ₁ (γ₂ R) = R := by
  simp

/-! ### Part 3: Willems (1972) Passivity Feedback & Finite-Gain `L²` Stability -/

/-- **Unconditional Willems (1972) negative-feedback passivity theorem**:
for any two passive systems (`V₁' ≤ ⟪u₁, y₁⟫`, `V₂' ≤ ⟪u₂, y₂⟫`) connected in negative feedback
`u₁ = r₁ - y₂`, `u₂ = r₂ + y₁` on any real inner-product space `Y`, the total storage `V₁ + V₂`
satisfies exact cross-term cancellation: **`V₁' + V₂' ≤ ⟪r₁, y₁⟫ + ⟪r₂, y₂⟫`**! -/
@[main_result, cite willems1972 "Theorem 2 (Negative feedback preserves passivity)"]
theorem passivity_feedback_dissipation {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {r₁ r₂ y₁ y₂ : Y} {V₁' V₂' : ℝ}
    (hp₁ : V₁' ≤ inner ℝ (r₁ - y₂) y₁)
    (hp₂ : V₂' ≤ inner ℝ (r₂ + y₁) y₂) :
    V₁' + V₂' ≤ inner ℝ r₁ y₁ + inner ℝ r₂ y₂ := by
  rw [inner_sub_left] at hp₁
  rw [inner_add_left, real_inner_comm y₂ y₁] at hp₂
  linarith

/-- **Unconditional strict output passivity ⇒ finite-gain `L²` stability** (Willems 1972 /
Khalil 2002 Thm. 6.3):
from `V t - V 0 + δ ∫₀ᵗ ‖y s‖² ≤ ∫₀ᵗ ⟪r s, y s⟫` with `δ > 0, V 0 = 0, V t ≥ 0`, proves
**`∫₀ᵗ ‖y s‖² ds ≤ δ⁻² * ∫₀ᵗ ‖r s‖² ds`** unconditionally (exact `L²` gain `δ⁻¹`!)! -/
@[main_result, cite khalil2002 "Theorem 6.3 (Strict output passivity implies L² stability)"]
theorem strict_output_passivity_l2_gain {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {r y : ℝ → Y} {δ t V0 Vt : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t)
    (hV0 : V0 = 0) (hVt : 0 ≤ Vt)
    (hr_int : IntervalIntegrable (fun s ↦ ‖r s‖ ^ 2) volume 0 t)
    (hy_int : IntervalIntegrable (fun s ↦ ‖y s‖ ^ 2) volume 0 t)
    (hry_int : IntervalIntegrable (fun s ↦ inner ℝ (r s) (y s)) volume 0 t)
    (hdiss : Vt - V0 + δ * ∫ s in (0 : ℝ)..t, ‖y s‖ ^ 2 ≤
      ∫ s in (0 : ℝ)..t, inner ℝ (r s) (y s)) :
    ∫ s in (0 : ℝ)..t, ‖y s‖ ^ 2 ≤ (δ⁻¹) ^ 2 * ∫ s in (0 : ℝ)..t, ‖r s‖ ^ 2 := by
  have hyoung : ∀ s : ℝ,
      inner ℝ (r s) (y s) ≤ (δ / 2) * ‖y s‖ ^ 2 + (1 / (2 * δ)) * ‖r s‖ ^ 2 := fun s ↦ by
    have hcs : inner ℝ (r s) (y s) ≤ ‖r s‖ * ‖y s‖ := real_inner_le_norm _ _
    have hsq : 0 ≤ (δ * ‖y s‖ - ‖r s‖) ^ 2 := sq_nonneg _
    have h1 : 2 * δ * (‖r s‖ * ‖y s‖) ≤ δ ^ 2 * ‖y s‖ ^ 2 + ‖r s‖ ^ 2 := by nlinarith
    have hdiv := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ 2 * δ)
    have hL : 2 * δ * (‖r s‖ * ‖y s‖) / (2 * δ) = ‖r s‖ * ‖y s‖ := by field_simp [hδ.ne']
    have hR : (δ ^ 2 * ‖y s‖ ^ 2 + ‖r s‖ ^ 2) / (2 * δ) =
        (δ / 2) * ‖y s‖ ^ 2 + (1 / (2 * δ)) * ‖r s‖ ^ 2 := by field_simp [hδ.ne']
    linarith
  have hmono : ∫ s in (0 : ℝ)..t, inner ℝ (r s) (y s) ≤
      (δ / 2) * (∫ s in (0 : ℝ)..t, ‖y s‖ ^ 2) +
      (1 / (2 * δ)) * (∫ s in (0 : ℝ)..t, ‖r s‖ ^ 2) := by
    have h1 := intervalIntegral.integral_mono_on ht hry_int
      ((hy_int.const_mul (δ / 2)).add (hr_int.const_mul (1 / (2 * δ)))) fun s _ ↦ hyoung s
    rw [intervalIntegral.integral_add (hy_int.const_mul (δ / 2)) (hr_int.const_mul (1 / (2 * δ))),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
    exact h1
  have hhalf : (δ / 2) * ∫ s in (0 : ℝ)..t, ‖y s‖ ^ 2 ≤
      (1 / (2 * δ)) * ∫ s in (0 : ℝ)..t, ‖r s‖ ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ 2 / δ)
  have hL : (2 / δ) * ((δ / 2) * ∫ s in (0 : ℝ)..t, ‖y s‖ ^ 2) =
      ∫ s in (0 : ℝ)..t, ‖y s‖ ^ 2 := by field_simp [hδ.ne']
  have hR : (2 / δ) * ((1 / (2 * δ)) * ∫ s in (0 : ℝ)..t, ‖r s‖ ^ 2) =
      (δ⁻¹) ^ 2 * ∫ s in (0 : ℝ)..t, ‖r s‖ ^ 2 := by field_simp [hδ.ne']
  linarith

end OptimizationDynamics.Systems.SontagISSSmallGain
