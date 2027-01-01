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
**`V t ≤ exp (-c * t) * V 0 + (1 - exp (-c * t)) * (σ / c)`**! Ref: [khalil2002]. -/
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
(`c > 0, B ≥ 0`), then **`V t ≤ max (exp (-c * t) * V 0) B`** for **all `t ≥ 0`**!
Ref: [khalil2002]. -/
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
then **`α₁ (‖x t‖) ≤ max (exp (-c * t) * α₂ (‖x 0‖)) (α₂ (χ uMax))`** for all `t ≥ 0`!
Ref: [khalil2002]. -/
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
and `γ₁ (γ₂ r) ≤ θ * r` with `θ < 1`, then **`s₁ ≤ (b₁ + γ₁ b₂) / (1 - θ)`**! Ref: [sontag1995]. -/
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
satisfies exact cross-term cancellation: **`V₁' + V₂' ≤ ⟪r₁, y₁⟫ + ⟪r₂, y₂⟫`**!
Ref: [willems1972]. -/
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
**`∫₀ᵗ ‖y s‖² ds ≤ δ⁻² * ∫₀ᵗ ‖r s‖² ds`** unconditionally (exact `L²` gain `δ⁻¹`!)!
Ref: [khalil2002]. -/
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

/-! ### Part 4: General Class-`𝒦_∞` ISS-Lyapunov & General Nonlinear Small-Gain -/

/-- Class `𝒦` comparison function on `[0, ∞)`: continuous, strictly increasing, `α 0 = 0`. -/
def IsClassK (α : ℝ → ℝ) : Prop :=
  ContinuousOn α (Ici 0) ∧ StrictMonoOn α (Ici 0) ∧ α 0 = 0

/-- Class `𝒦_∞` comparison function on `[0, ∞)`: class `𝒦` and radially unbounded (`α → ∞`). -/
def IsClassKInf (α : ℝ → ℝ) : Prop :=
  IsClassK α ∧ Tendsto α atTop atTop

lemma IsClassK.nonneg {α : ℝ → ℝ} (hα : IsClassK α) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ α r := by
  rw [← hα.2.2]
  exact hα.2.1.monotoneOn le_rfl hr hr

lemma IsClassK.pos {α : ℝ → ℝ} (hα : IsClassK α) {r : ℝ} (hr : 0 < r) : 0 < α r := by
  rw [← hα.2.2]
  exact hα.2.1 le_rfl hr.le hr

lemma IsClassK.mono {α : ℝ → ℝ} (hα : IsClassK α) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    α a ≤ α b :=
  hα.2.1.monotoneOn ha (ha.trans hab) hab

/-- Explicit `𝒦ℒ` decay envelope associated to any class-`𝒦` dissipation rate `ρ`:
`issKLDecay ρ r t := sInf {M ≥ 0 | r ≤ M + t * ρ M}`. -/
noncomputable def issKLDecay (ρ : ℝ → ℝ) (r t : ℝ) : ℝ :=
  sInf {M : ℝ | 0 ≤ M ∧ r ≤ M + t * ρ M}

private lemma issKLDecay_set_nonempty {ρ : ℝ → ℝ} (hρ : IsClassK ρ) {r t : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ t) :
    {M : ℝ | 0 ≤ M ∧ r ≤ M + t * ρ M}.Nonempty :=
  ⟨r, hr, le_add_of_nonneg_right (mul_nonneg ht (hρ.nonneg hr))⟩

private lemma issKLDecay_set_bddBelow (ρ : ℝ → ℝ) (r t : ℝ) :
    BddBelow {M : ℝ | 0 ≤ M ∧ r ≤ M + t * ρ M} :=
  ⟨0, fun _ hM ↦ hM.1⟩

lemma issKLDecay_nonneg (ρ : ℝ → ℝ) (r t : ℝ) : 0 ≤ issKLDecay ρ r t := by
  by_cases hne : {M : ℝ | 0 ≤ M ∧ r ≤ M + t * ρ M}.Nonempty
  · exact le_csInf hne fun _ hM ↦ hM.1
  · simp [issKLDecay, Set.not_nonempty_iff_eq_empty.mp hne]

lemma issKLDecay_zero_left {ρ : ℝ → ℝ} (hρ : IsClassK ρ) (t : ℝ) :
    issKLDecay ρ 0 t = 0 :=
  le_antisymm
    (csInf_le (issKLDecay_set_bddBelow ρ 0 t) ⟨le_rfl, by simp [hρ.2.2]⟩)
    (issKLDecay_nonneg ρ 0 t)

lemma issKLDecay_zero_right {ρ : ℝ → ℝ} (_hρ : IsClassK ρ) {r : ℝ} (hr : 0 ≤ r) :
    issKLDecay ρ r 0 = r := by
  have heq : {M : ℝ | 0 ≤ M ∧ r ≤ M + 0 * ρ M} = Ici r := by
    ext M; simp only [mem_ofPred_eq, zero_mul, add_zero, mem_Ici]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hr.trans h, h⟩⟩
  rw [issKLDecay, heq, csInf_Ici]

lemma issKLDecay_le_self {ρ : ℝ → ℝ} (hρ : IsClassK ρ) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    issKLDecay ρ r t ≤ r :=
  csInf_le (issKLDecay_set_bddBelow ρ r t)
    ⟨hr, le_add_of_nonneg_right (mul_nonneg ht (hρ.nonneg hr))⟩

lemma issKLDecay_mono_left {ρ : ℝ → ℝ} (hρ : IsClassK ρ) {r₁ r₂ t : ℝ}
    (h12 : r₁ ≤ r₂) (hr₂ : 0 ≤ r₂) (ht : 0 ≤ t) :
    issKLDecay ρ r₁ t ≤ issKLDecay ρ r₂ t :=
  csInf_le_csInf (issKLDecay_set_bddBelow ρ r₁ t) (issKLDecay_set_nonempty hρ hr₂ ht)
    fun _ hM ↦ ⟨hM.1, h12.trans hM.2⟩

lemma issKLDecay_anti_right {ρ : ℝ → ℝ} (hρ : IsClassK ρ) {r t₁ t₂ : ℝ}
    (hr : 0 ≤ r) (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    issKLDecay ρ r t₂ ≤ issKLDecay ρ r t₁ :=
  csInf_le_csInf (issKLDecay_set_bddBelow ρ r t₂) (issKLDecay_set_nonempty hρ hr ht₁)
    fun _ hM ↦ ⟨hM.1, hM.2.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right h12 (hρ.nonneg hM.1)) _)⟩

/-- For every `r ≥ 0`, `issKLDecay ρ r t → 0` as `t → ∞` (genuine `𝒦ℒ` decay!). -/
lemma issKLDecay_tendsto_zero {ρ : ℝ → ℝ} (hρ : IsClassK ρ) {r : ℝ} (_hr : 0 ≤ r) :
    Tendsto (fun t : ℝ ↦ issKLDecay ρ r t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hρε : 0 < ρ (ε / 2) := hρ.pos (half_pos hε)
  refine ⟨r / ρ (ε / 2), fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (issKLDecay_nonneg ρ r t)]
  have hmem : ε / 2 ∈ {M : ℝ | 0 ≤ M ∧ r ≤ M + t * ρ M} :=
    ⟨(half_pos hε).le, by
      have hm : r ≤ t * ρ (ε / 2) := (div_le_iff₀ hρε).mp ht
      linarith⟩
  exact lt_of_le_of_lt (csInf_le (issKLDecay_set_bddBelow ρ r t) hmem) (half_lt_self hε)

/-- **General Class-`𝒦` Sublevel Trapping & `𝒦ℒ` Decay** (no linear rate required!):
if `V : ℝ → ℝ` is differentiable on `[0, t]` (`t ≥ 0`) and satisfies `B < V s → V' s ≤ -ρ (V s)`
for any class-`𝒦` function `ρ` (`B ≥ 0`), then
**`V t ≤ max (issKLDecay ρ (V 0) t) B`**! Ref: [sontag1995]. -/
@[main_result, cite sontag1995 "Theorem 1 (Class-K sublevel trapping and KL decay)"]
theorem sublevel_trapping_classK {V V' ρ : ℝ → ℝ} {B t : ℝ}
    (hρ : IsClassK ρ) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hV : ∀ s ∈ Icc 0 t, HasDerivAt V (V' s) s)
    (hdec : ∀ s ∈ Icc 0 t, B < V s → V' s ≤ -ρ (V s)) :
    V t ≤ max (issKLDecay ρ (V 0) t) B := by
  by_cases hVt : V t ≤ B
  · exact hVt.trans (le_max_right _ _)
  push Not at hVt
  -- Show `V t ≤ M` for every `M` with `B < M` and `V 0 ≤ M + t * ρ M`!
  have hle_M : ∀ M : ℝ, B < M → V 0 ≤ M + t * ρ M → V t ≤ M := fun M hBM hVM ↦ by
    by_contra hgt; push Not at hgt
    have hall : ∀ s ∈ Icc 0 t, M < V s := fun s hs ↦ by
      by_contra hle; push Not at hle
      let S : Set ℝ := {r ∈ Icc 0 t | V r ≤ M}
      have hS_ne : S.Nonempty := ⟨s, hs, hle⟩
      have hS_bdd : BddAbove S := ⟨t, fun _ hr ↦ hr.1.2⟩
      set s₀ : ℝ := sSup S
      have hcont : ContinuousOn V (Icc 0 t) := fun r hr ↦ (hV r hr).continuousAt.continuousWithinAt
      have hs₀_mem : s₀ ∈ S :=
        (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem hS_ne hS_bdd
      have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ by
        rw [heq] at hs₀_mem; linarith [hs₀_mem.2]
      have hanti : AntitoneOn V (Icc s₀ t) :=
        antitoneOn_of_deriv_nonpos (convex_Icc s₀ t)
          (fun r hr ↦ (hV r ⟨hs₀_mem.1.1.trans hr.1, hr.2⟩).continuousAt.continuousWithinAt)
          (fun r hr ↦ (hV r ⟨hs₀_mem.1.1.trans (interior_subset hr).1,
            (interior_subset hr).2⟩).differentiableAt.differentiableWithinAt)
          fun r hr ↦ by
            have hr' : r ∈ Ioo s₀ t := by rwa [interior_Icc] at hr
            have hMr : M < V r := by
              by_contra hmr; push Not at hmr
              have hm : r ∈ S := ⟨⟨hs₀_mem.1.1.trans hr'.1.le, hr'.2.le⟩, hmr⟩
              linarith [le_csSup hS_bdd hm, hr'.1]
            rw [(hV r ⟨hs₀_mem.1.1.trans hr'.1.le, hr'.2.le⟩).deriv]
            have hd' := hdec r ⟨hs₀_mem.1.1.trans hr'.1.le, hr'.2.le⟩ (lt_trans hBM hMr)
            linarith [hρ.nonneg (hB.trans (lt_trans hBM hMr).le)]
      have hle' := hanti ⟨le_rfl, hs₀_lt.le⟩ ⟨hs₀_lt.le, le_rfl⟩ hs₀_lt.le
      linarith [hs₀_mem.2]
    let g : ℝ → ℝ := fun s ↦ V s + ρ M * s
    have hg_d : ∀ s ∈ Icc 0 t, HasDerivAt g (V' s + ρ M) s := fun s hs ↦
      (hV s hs).add (by simpa using (hasDerivAt_id s).const_mul (ρ M))
    have hanti : AntitoneOn g (Icc 0 t) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        (fun s hs ↦ (hg_d s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hg_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          have hs' := interior_subset hs
          rw [(hg_d s hs').deriv]
          have hMs := hall s hs'
          have hd' := hdec s hs' (lt_trans hBM hMs)
          have hρm : ρ M ≤ ρ (V s) := hρ.mono (hB.trans hBM.le) hMs.le
          linarith
    have hle' := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    dsimp [g] at hle'
    linarith
  by_cases hV0 : V 0 ≤ B
  · exfalso
    have h0_le : ∀ ε : ℝ, 0 < ε → V t ≤ B + ε := fun ε hε ↦
      hle_M (B + ε) (by linarith)
        (by linarith [mul_nonneg ht (hρ.nonneg (by linarith : 0 ≤ B + ε))])
    have := h0_le ((V t - B) / 2) (by linarith)
    linarith
  push Not at hV0
  have hle_sup : V t ≤ max (issKLDecay ρ (V 0) t) B := by
    by_contra hlt; push Not at hlt
    have h1 : issKLDecay ρ (V 0) t < V t := lt_of_le_of_lt (le_max_left _ _) hlt
    obtain ⟨M, hM_mem, _⟩ := exists_lt_of_csInf_lt
      (issKLDecay_set_nonempty hρ (hB.trans hV0.le) ht) h1
    by_cases hBM : B < M
    · linarith [hle_M M hBM hM_mem.2]
    · push Not at hBM
      set M' : ℝ := B + (V t - B) / 2
      have hM'_gt_B : B < M' := by dsimp [M']; linarith
      have hM'_ge_M : M ≤ M' := by dsimp [M']; linarith
      have hM'_mem : V 0 ≤ M' + t * ρ M' :=
        hM_mem.2.trans (add_le_add hM'_ge_M
          (mul_le_mul_of_nonneg_left (hρ.mono hM_mem.1 hM'_ge_M) ht))
      have hVt_le : V t ≤ M' := hle_M M' hM'_gt_B hM'_mem
      dsimp [M'] at hVt_le; linarith
  exact hle_sup

/-- **Full Sontag–Wang (1995) / Khalil (2002) Theorem 4.19 `𝒦_∞` ISS-Lyapunov Sufficiency**:
for ANY class-`𝒦_∞` functions `α₁, α₂, α₃`, ANY class-`𝒦` gain `χ`, and ANY differentiable
Lyapunov function `V` along `x` satisfying
- `α₁ ‖x s‖ ≤ V s ≤ α₂ ‖x s‖`,
- `χ uMax < ‖x s‖ → V' s ≤ -α₃ ‖x s‖`,
there exists a genuine class-`𝒦` decay rate `ρ` (`ρ = α₃ ∘ α₂⁻¹`, explicitly constructed!)
such that for **all `t ≥ 0`**:
**`α₁ ‖x t‖ ≤ max (issKLDecay ρ (α₂ ‖x 0‖) t) (α₂ (χ uMax))`**,
with `issKLDecay ρ r 0 = r`, `issKLDecay ρ r` antitone, and `issKLDecay ρ r t → 0` as `t → ∞`!
(Zero linear rate / exponential decay assumption!) Ref: [sontag1995]. -/
@[main_result, cite sontag1995 "Theorem 1 (Full K_infty ISS-Lyapunov sufficiency)"]
theorem iss_of_issLyapunov_classKInf {E : Type*} [NormedAddCommGroup E]
    {x : ℝ → E} {V V' : ℝ → ℝ} {α₁ α₂ α₃ χ : ℝ → ℝ} {uMax t : ℝ}
    (hα₂ : IsClassKInf α₂) (hα₃ : IsClassK α₃)
    (ht : 0 ≤ t) (hχ_nn : 0 ≤ χ uMax)
    (hlow : ∀ s ∈ Icc 0 t, α₁ ‖x s‖ ≤ V s)
    (hup : ∀ s ∈ Icc 0 t, V s ≤ α₂ ‖x s‖)
    (hV : ∀ s ∈ Icc 0 t, HasDerivAt V (V' s) s)
    (hdec : ∀ s ∈ Icc 0 t, χ uMax < ‖x s‖ → V' s ≤ -α₃ ‖x s‖) :
    ∃ ρ : ℝ → ℝ, IsClassK ρ ∧
      (∀ r : ℝ, 0 ≤ r → issKLDecay ρ r 0 = r) ∧
      (∀ r : ℝ, 0 ≤ r → Tendsto (fun s : ℝ ↦ issKLDecay ρ r s) atTop (𝓝 0)) ∧
      α₁ ‖x t‖ ≤ max (issKLDecay ρ (α₂ ‖x 0‖) t) (α₂ (χ uMax)) := by
  -- Construct exact inverse `α₂⁻¹` on `[0, ∞)` using `sInf {u ≥ 0 | r ≤ α₂ u}`!
  let inv₂ : ℝ → ℝ := fun r ↦ sInf {u : ℝ | 0 ≤ u ∧ r ≤ α₂ u}
  have hinv_ne' : ∀ r : ℝ, {u : ℝ | 0 ≤ u ∧ r ≤ α₂ u}.Nonempty := fun r ↦ by
    obtain ⟨u, hu0, hur⟩ :=
      ((eventually_ge_atTop (0 : ℝ)).and (hα₂.2.eventually (eventually_ge_atTop r))).exists
    exact ⟨u, hu0, hur⟩
  have hinv_bdd : ∀ r : ℝ, BddBelow {u : ℝ | 0 ≤ u ∧ r ≤ α₂ u} := fun _ ↦ ⟨0, fun _ h ↦ h.1⟩
  have hinv_nn : ∀ r : ℝ, 0 ≤ inv₂ r := fun r ↦ le_csInf (hinv_ne' r) fun _ h ↦ h.1
  have hinv_zero : inv₂ 0 = 0 :=
    le_antisymm (csInf_le (hinv_bdd 0) ⟨le_rfl, by rw [hα₂.1.2.2]⟩) (hinv_nn 0)
  have hinv_left : ∀ u : ℝ, 0 ≤ u → inv₂ (α₂ u) = u := fun u hu ↦
    le_antisymm (csInf_le (hinv_bdd (α₂ u)) ⟨hu, le_rfl⟩)
      (le_csInf (hinv_ne' (α₂ u)) fun w hw ↦ by
        by_contra hlt; push Not at hlt
        linarith [hα₂.1.2.1 hw.1 hu hlt, hw.2])
  have hinv_right : ∀ r : ℝ, 0 ≤ r → α₂ (inv₂ r) = r := fun r hr ↦ by
    have hclosed : IsClosed {u : ℝ | 0 ≤ u ∧ r ≤ α₂ u} :=
      hα₂.1.1.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
    have hmem : inv₂ r ∈ {u : ℝ | 0 ≤ u ∧ r ≤ α₂ u} :=
      hclosed.csInf_mem (hinv_ne' r) (hinv_bdd r)
    refine le_antisymm ?_ hmem.2
    by_contra hgt; push Not at hgt
    have hpos : 0 < inv₂ r := by
      by_contra hz; push Not at hz
      have h0 : inv₂ r = 0 := le_antisymm hz (hinv_nn r)
      rw [h0, hα₂.1.2.2] at hgt; linarith
    have hcont : ContinuousAt α₂ (inv₂ r) := hα₂.1.1.continuousAt (Ici_mem_nhds hpos)
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont (α₂ (inv₂ r) - r) (by linarith)
    set w : ℝ := max 0 (inv₂ r - δ / 2)
    have hw_lt : w < inv₂ r := max_lt hpos (by linarith)
    have hw_dist : dist w (inv₂ r) < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : inv₂ r - δ / 2 ≤ w := le_max_right _ _
      linarith
    have hw_ge : r ≤ α₂ w := by
      have hc := hclose hw_dist; rw [Real.dist_eq] at hc; linarith [(abs_lt.mp hc).1]
    have hle := csInf_le (hinv_bdd r) ⟨le_max_left _ _, hw_ge⟩
    linarith
  have hinv_strict : StrictMonoOn inv₂ (Ici 0) := fun a ha b hb hab ↦ by
    by_contra hge; push Not at hge
    have h := hα₂.1.mono (hinv_nn b) hge
    rw [hinv_right a ha, hinv_right b hb] at h; linarith
  have hinv_cont : ContinuousOn inv₂ (Ici 0) := by
    intro r hr
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨α₂ ε, hα₂.1.pos hε, fun s hs hs_d ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs] at hs_d
      rw [hinv_zero, Real.dist_eq, sub_zero, abs_of_nonneg (hinv_nn s)]
      rw [← hinv_left ε hε.le]
      exact hinv_strict hs (hα₂.1.nonneg hε.le) hs_d
    · have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      set u0 : ℝ := inv₂ r
      have hu0_pos : 0 < u0 := by
        by_contra hz; push Not at hz
        have h0 : u0 = 0 := le_antisymm hz (hinv_nn r)
        have := hinv_right r hr; rw [show inv₂ r = u0 from rfl, h0, hα₂.1.2.2] at this; linarith
      set u_lo : ℝ := max 0 (u0 - ε / 2)
      set u_hi : ℝ := u0 + ε / 2
      have hlo_lt : u_lo < u0 := max_lt hu0_pos (by linarith)
      have hhi_gt : u0 < u_hi := by dsimp [u_hi]; linarith
      have hα_lo : α₂ u_lo < r := by
        rw [← hinv_right r hr]; exact hα₂.1.2.1 (le_max_left _ _) hu0_pos.le hlo_lt
      have hα_hi : r < α₂ u_hi := by
        rw [← hinv_right r hr]
        exact hα₂.1.2.1 hu0_pos.le (show 0 ≤ u_hi by dsimp [u_hi]; positivity) hhi_gt
      refine ⟨min (r - α₂ u_lo) (α₂ u_hi - r), by positivity, fun s hs hs_d ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hs_d
      have h1 : α₂ u_lo < s := by linarith [min_le_left (r - α₂ u_lo) (α₂ u_hi - r)]
      have h2 : s < α₂ u_hi := by linarith [min_le_right (r - α₂ u_lo) (α₂ u_hi - r)]
      have hlo_s : u_lo < inv₂ s := by
        rw [← hinv_left u_lo (le_max_left _ _)]
        exact hinv_strict (hα₂.1.nonneg (le_max_left _ _)) hs h1
      have hs_hi : inv₂ s < u_hi := by
        have hu_hi_nn : 0 ≤ u_hi := by dsimp [u_hi]; linarith
        rw [← hinv_left u_hi hu_hi_nn]
        exact hinv_strict hs (hα₂.1.nonneg hu_hi_nn) h2
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (0 : ℝ) (u0 - ε / 2)], by dsimp [u_hi] at hs_hi; linarith⟩
  let ρ : ℝ → ℝ := fun r ↦ α₃ (inv₂ r)
  have hρ_K : IsClassK ρ :=
    ⟨hα₃.1.comp hinv_cont (fun r _ ↦ hinv_nn r),
      hα₃.2.1.comp hinv_strict (fun r _ ↦ hinv_nn r),
      by dsimp [ρ]; rw [hinv_zero, hα₃.2.2]⟩
  refine ⟨ρ, hρ_K, fun r hr ↦ issKLDecay_zero_right hρ_K hr,
    fun r hr ↦ issKLDecay_tendsto_zero hρ_K hr, ?_⟩
  have htrap := sublevel_trapping_classK hρ_K (hα₂.1.nonneg hχ_nn) ht hV fun s hs hgt ↦ by
    have hx_gt : χ uMax < ‖x s‖ := by
      by_contra hle; push Not at hle
      linarith [(hup s hs).trans (hα₂.1.mono (norm_nonneg _) hle)]
    have hV_le : inv₂ (V s) ≤ ‖x s‖ := by
      rw [← hinv_left ‖x s‖ (norm_nonneg _)]
      exact hinv_strict.monotoneOn (le_trans (hα₂.1.nonneg hχ_nn) hgt.le)
        (hα₂.1.nonneg (norm_nonneg _)) (hup s hs)
    exact (hdec s hs hx_gt).trans (neg_le_neg (hα₃.mono (hinv_nn _) hV_le))
  calc α₁ ‖x t‖ ≤ V t := hlow t ⟨ht, le_rfl⟩
    _ ≤ max (issKLDecay ρ (V 0) t) (α₂ (χ uMax)) := htrap
    _ ≤ max (issKLDecay ρ (α₂ ‖x 0‖) t) (α₂ (χ uMax)) :=
        max_le_max_right _ (issKLDecay_mono_left hρ_K (hup 0 ⟨le_rfl, ht⟩)
          (hα₂.1.nonneg (norm_nonneg _)) ht)

/-- **General Jiang–Teel–Praly Nonlinear Small-Gain Theorem (`max`-form)**:
for ANY monotone `γ₁` and ANY nonlinear gains satisfying **`∀ r > 0, γ₁ (γ₂ r) < r`**
(zero linearity, zero subadditivity!), the coupled inequalities
`s₁ ≤ max (γ₁ s₂) b₁`, `s₂ ≤ max (γ₂ s₁) b₂` (`b₁, b₂ ≥ 0`) imply
**`s₁ ≤ max b₁ (γ₁ b₂)`**! Ref: [sontag1995]. -/
@[main_result, cite sontag1995 "Section 2 (General nonlinear small-gain, max-form)"]
theorem nonlinear_small_gain_max {γ₁ γ₂ : ℝ → ℝ} {b₁ b₂ s₁ s₂ : ℝ}
    (hb₁ : 0 ≤ b₁)
    (hγ₁_mono : Monotone γ₁)
    (hsg : ∀ r : ℝ, 0 < r → γ₁ (γ₂ r) < r)
    (h1 : s₁ ≤ max (γ₁ s₂) b₁) (h2 : s₂ ≤ max (γ₂ s₁) b₂) :
    s₁ ≤ max b₁ (γ₁ b₂) := by
  by_contra hgt; push Not at hgt
  have hs1_pos : 0 < s₁ := lt_of_le_of_lt (hb₁.trans (le_max_left _ _)) hgt
  have h1' : s₁ ≤ max (γ₁ (max (γ₂ s₁) b₂)) b₁ :=
    h1.trans (max_le_max_right b₁ (hγ₁_mono h2))
  have hγ_max : γ₁ (max (γ₂ s₁) b₂) = max (γ₁ (γ₂ s₁)) (γ₁ b₂) := by
    rcases le_total (γ₂ s₁) b₂ with h | h
    · rw [max_eq_right h, max_eq_right (hγ₁_mono h)]
    · rw [max_eq_left h, max_eq_left (hγ₁_mono h)]
  rw [hγ_max] at h1'
  have hcases : s₁ ≤ γ₁ (γ₂ s₁) ∨ s₁ ≤ γ₁ b₂ ∨ s₁ ≤ b₁ := by
    rcases le_max_iff.mp h1' with h | h
    · rcases le_max_iff.mp h with ha | hb
      · exact Or.inl ha
      · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr h)
  rcases hcases with ha | hb | hc
  · linarith [hsg s₁ hs1_pos]
  · linarith [le_max_right b₁ (γ₁ b₂)]
  · linarith [le_max_left b₁ (γ₁ b₂)]

/-- **General Jiang–Teel–Praly Additive Nonlinear Small-Gain Theorem**:
for ANY monotone gains `γ₁, γ₂ : ℝ → ℝ` and ANY positive scaling `ρ > 0` satisfying the
JTP small-gain condition **`∀ r > 0, (1 + ρ) * γ₁ ((1 + ρ) * γ₂ r) < r`**
(NO subadditivity, NO linear `θ < 1` on `γ₁ ∘ γ₂`!), the coupled additive inequalities
`s₁ ≤ γ₁ s₂ + b₁`, `s₂ ≤ γ₂ s₁ + b₂` (`b₁, b₂ ≥ 0`) imply
**`s₁ ≤ max ((1 + ρ⁻¹) * b₁) ((1 + ρ) * γ₁ ((1 + ρ⁻¹) * b₂))`**! Ref: [sontag1995]. -/
@[main_result, cite sontag1995 "Section 2 (Jiang–Teel–Praly additive nonlinear small-gain)"]
theorem nonlinear_small_gain_jtp {γ₁ γ₂ : ℝ → ℝ} {ρ b₁ b₂ s₁ s₂ : ℝ}
    (hρ : 0 < ρ) (hb₁ : 0 ≤ b₁)
    (hγ₁_mono : Monotone γ₁)
    (hsg : ∀ r : ℝ, 0 < r → (1 + ρ) * γ₁ ((1 + ρ) * γ₂ r) < r)
    (h1 : s₁ ≤ γ₁ s₂ + b₁) (h2 : s₂ ≤ γ₂ s₁ + b₂) :
    s₁ ≤ max ((1 + ρ⁻¹) * b₁) ((1 + ρ) * γ₁ ((1 + ρ⁻¹) * b₂)) := by
  have hsplit : ∀ a b : ℝ, a + b ≤ max ((1 + ρ) * a) ((1 + ρ⁻¹) * b) := fun a b ↦ by
    by_cases h : b ≤ ρ * a
    · exact (by linarith : a + b ≤ (1 + ρ) * a).trans (le_max_left _ _)
    · push Not at h
      have ha : a < ρ⁻¹ * b := by
        have := mul_lt_mul_of_pos_left h (inv_pos.mpr hρ)
        rwa [← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul] at this
      exact (by linarith : a + b ≤ (1 + ρ⁻¹) * b).trans (le_max_right _ _)
  exact nonlinear_small_gain_max (γ₁ := fun r ↦ (1 + ρ) * γ₁ r)
    (γ₂ := fun r ↦ (1 + ρ) * γ₂ r) (b₁ := (1 + ρ⁻¹) * b₁) (b₂ := (1 + ρ⁻¹) * b₂)
    (by positivity)
    (fun _ _ hab ↦ mul_le_mul_of_nonneg_left (hγ₁_mono hab) (by linarith))
    hsg
    (h1.trans (hsplit _ _))
    (h2.trans (hsplit _ _))

end OptimizationDynamics.Systems.SontagISSSmallGain
