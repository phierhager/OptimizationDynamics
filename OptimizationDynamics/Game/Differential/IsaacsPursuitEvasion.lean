/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Isaacs Pursuit–Evasion, Exact Apollonius Circle & Lady-in-the-Lake Escape

This module formalizes the classical geometric differential games of Isaacs (1965 Ch. 8–9;
Bardi–Capuzzo-Dolcetta 1997 Ch. VIII; Evans 2010 Ch. 10) in an arbitrary real Hilbert space `H`:

1. **Simple-motion pursuit–evasion (`x_P' = v_P u_P`, `x_E' = v_E u_E`, `‖u_i‖ ≤ 1`, radius `r`):**
   - Exact capture-time value function
     `captureTime vP vE r p e = max 0 ((‖p - e‖ - r) / (vP - vE))`.
   - **`isaacs_hamiltonian_simple_motion`**: exact Isaacs minimax identity and PDE verification
     `inf_{‖uP‖≤1} ⟪g, vP uP⟫ + sup_{‖uE‖≤1} ⟪-g, vE uE⟫ + 1 = 0` with
     `g = (p - e) / ((vP - vE) ‖p - e‖)` and common saddle controls `uP* = uE* = -(p - e)/‖p - e‖`.
   - **`pursuit_evasion_capture_guarantee`**: pure-pursuit feedback guarantees capture
     `‖xP(T) - xE(T)‖ ≤ r` at time `T = (‖xP(0) - xE(0)‖ - r) / (vP - vE)` against ALL evader
     controls `‖xE'(t)‖ ≤ vE`!
   - **`pursuit_evasion_survival_guarantee`**: constant pure-evasion along the initial separation
     unit vector guarantees survival `‖xP(t) - xE(t)‖ > r` for ALL `0 ≤ t < captureTime` against
     ALL pursuer controls `‖xP'(t)‖ ≤ vP`!
   - **`pursuit_evasion_eternal_evasion`**: sharp counterexample when `vP ≤ vE` — eternal evasion
     `‖xP(t) - xE(t)‖ ≥ ‖xP(0) - xE(0)‖ > r` for ALL `t ≥ 0`!
2. **Exact Apollonius Circle / Ball Theorem (`0 < k = vE / vP < 1`):**
   - **`apollonius_circle_exact`**: exact characterization
     `‖z - e‖ ≤ k * ‖z - p‖ ↔ ‖z - c‖ ≤ R` (and strict `< ↔ <`), where
     `c = (1 / (1 - k²)) • (e - k² • p)` and `R = (k / (1 - k²)) * ‖e - p‖`!
   - **`apollonius_farthest_escape_point`**: exact farthest escape point
     `z* = e + (k / (1 - k)) • (e - p)` lies on the Apollonius boundary, maximizes `‖z - e‖` over
     the entire Apollonius ball, and matches the exact capture time `‖z* - p‖ / vP = captureTime`!
3. **Classic Isaacs "Lady in the Lake" Escape Game (`γ = vP / vE > 1`):**
   - **`lady_in_lake_radial_escape`**: exact equivalence `(1 - 1/γ) / vE < π / vP ↔ γ < π + 1`
     plus concentric phase-matching angular velocity identity `vE / (1/γ) = vP`!
   - **`lady_in_lake_radial_fails_above`**: for every `γ ≥ π + 1`, the pure radial dash is caught
     or tied (`π / vP ≤ (1 - 1/γ) / vE`)!

## References

* [bardi1997], Chapter VIII (Isaacs differential games and pursuit–evasion value functions).
* [evans2010], Chapter 10 (Hamilton–Jacobi–Isaacs equation and saddle-point verification).
-/

@[expose] public section

namespace OptimizationDynamics.Game.Differential

open Set Real
open scoped InnerProductSpace

section SimpleMotionPursuitEvasion

/-- Exact capture-time value function `V(p, e) = max 0 ((‖p - e‖ - r) / (vP - vE))` for
simple-motion pursuit–evasion with speeds `vP > vE` and capture radius `r ≥ 0`. -/
noncomputable def captureTime {H : Type*} [NormedAddCommGroup H]
    (vP vE r : ℝ) (p e : H) : ℝ :=
  max 0 ((‖p - e‖ - r) / (vP - vE))

/-- **Exact Isaacs Minimax Identity & PDE Verification** for simple-motion pursuit–evasion
(`vP > vE ≥ 0`, `p ≠ e`):
letting `g := (1 / (vP - vE)) • (‖p - e‖⁻¹ • (p - e))` be `∇_p V = -∇_e V`,
the exact saddle point `uP* = uE* = -‖p - e‖⁻¹ • (p - e)` satisfies:
1. `⟪g, vP • uP*⟫ ≤ ⟪g, vP • uP⟫` for ALL `‖uP‖ ≤ 1`;
2. `⟪-g, vE • uE⟫ ≤ ⟪-g, vE • uE*⟫` for ALL `‖uE‖ ≤ 1`;
3. **Exact Isaacs PDE:** `⟪g, vP • uP*⟫ + ⟪-g, vE • uE*⟫ + 1 = 0`!
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997
  "Chapter VIII, Isaacs PDE verification for simple-motion pursuit–evasion" (relation := adapted)]
theorem isaacs_hamiltonian_simple_motion {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {vP vE : ℝ} (hvP : 0 ≤ vP) (hvE : 0 ≤ vE) (hfast : vE < vP)
    {p e : H} (hne : p ≠ e) :
    let d := ‖p - e‖⁻¹ • (p - e)
    let g := (1 / (vP - vE)) • d
    let ustar := -d
    ‖ustar‖ = 1 ∧
    (∀ uP : H, ‖uP‖ ≤ 1 → ⟪g, vP • ustar⟫_ℝ ≤ ⟪g, vP • uP⟫_ℝ) ∧
    (∀ uE : H, ‖uE‖ ≤ 1 → ⟪-g, vE • uE⟫_ℝ ≤ ⟪-g, vE • ustar⟫_ℝ) ∧
    ⟪g, vP • ustar⟫_ℝ + ⟪-g, vE • ustar⟫_ℝ + 1 = 0 := by
  intro d g ustar
  have hnorm_pos : 0 < ‖p - e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hd_norm : ‖d‖ = 1 := by
    dsimp [d]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hdiff_pos : 0 < vP - vE := sub_pos.mpr hfast
  have hdd : ⟪d, d⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hd_norm, one_pow]
  have hgd : ⟪g, d⟫_ℝ = 1 / (vP - vE) := by
    dsimp [g]; rw [inner_smul_left, hdd]; simp
  refine ⟨by rw [norm_neg, hd_norm], ?_, ?_, ?_⟩
  · intro uP huP
    dsimp [ustar]
    rw [inner_smul_right, inner_smul_right, inner_neg_right, hgd]
    have hcs : -⟪d, uP⟫_ℝ ≤ 1 := by
      calc -⟪d, uP⟫_ℝ ≤ |⟪d, uP⟫_ℝ| := neg_le_abs _
        _ ≤ ‖d‖ * ‖uP‖ := abs_real_inner_le_norm d uP
        _ ≤ 1 * 1 := mul_le_mul hd_norm.le huP (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hgu : -(1 / (vP - vE)) ≤ ⟪g, uP⟫_ℝ := by
      dsimp [g]; rw [inner_smul_left]; simp only [conj_trivial]
      have : 0 ≤ 1 / (vP - vE) := div_nonneg zero_le_one hdiff_pos.le
      nlinarith
    nlinarith
  · intro uE huE
    dsimp [ustar]
    rw [inner_neg_left, inner_neg_left, inner_smul_right, inner_smul_right, inner_neg_right, hgd]
    have hcs : -⟪d, uE⟫_ℝ ≤ 1 := by
      calc -⟪d, uE⟫_ℝ ≤ |⟪d, uE⟫_ℝ| := neg_le_abs _
        _ ≤ ‖d‖ * ‖uE‖ := abs_real_inner_le_norm d uE
        _ ≤ 1 * 1 := mul_le_mul hd_norm.le huE (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hgu : ⟪g, uE⟫_ℝ ≥ -(1 / (vP - vE)) := by
      dsimp [g]; rw [inner_smul_left]; simp only [conj_trivial]
      have : 0 ≤ 1 / (vP - vE) := div_nonneg zero_le_one hdiff_pos.le
      nlinarith
    nlinarith
  · dsimp [ustar]
    rw [inner_neg_left, inner_smul_right, inner_smul_right, inner_neg_right, hgd]
    field_simp [hdiff_pos.ne']; ring

/-- **Upper Saddle Guarantee — Pure Pursuit Captures in Time `≤ V(xP(0), xE(0))`:**
if the pursuer moves directly toward the evader at speed `vP`
(`xP'(t) = -vP • ((xP(t) - xE(t)) / ‖xP(t) - xE(t)‖)`), then against **ANY** `C¹` evader
trajectory with `‖xE'(t)‖ ≤ vE`, the separation satisfies
**`‖xP(T) - xE(T)‖ ≤ ‖xP(0) - xE(0)‖ - (vP - vE) * T`**, guaranteeing capture `≤ r` at
`T = (‖xP(0) - xE(0)‖ - r) / (vP - vE)`!
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997
  "Chapter VIII, Pure-pursuit capture guarantee for simple-motion pursuit–evasion"
  (relation := adapted)]
theorem pursuit_evasion_capture_guarantee {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {xP xE vP_traj vE_traj : ℝ → H} {vP vE T : ℝ}
    (hT : 0 ≤ T)
    (hdP : ∀ t ∈ Icc 0 T, HasDerivAt xP (vP_traj t) t)
    (hdE : ∀ t ∈ Icc 0 T, HasDerivAt xE (vE_traj t) t)
    (hsep : ∀ t ∈ Icc 0 T, xP t ≠ xE t)
    (hpure : ∀ t ∈ Icc 0 T, vP_traj t = (-vP * ‖xP t - xE t‖⁻¹) • (xP t - xE t))
    (hev_bd : ∀ t ∈ Icc 0 T, ‖vE_traj t‖ ≤ vE) :
    ‖xP T - xE T‖ ≤ ‖xP 0 - xE 0‖ - (vP - vE) * T := by
  let g : ℝ → ℝ := fun t ↦ ‖xP t - xE t‖ + (vP - vE) * t
  have hnorm_d : ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s ↦ ‖xP s - xE s‖)
        (⟪xP t - xE t, vP_traj t - vE_traj t⟫_ℝ / ‖xP t - xE t‖) t := fun t ht ↦ by
    have hpos : 0 < ‖xP t - xE t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hsep t ht))
    have hsq : HasDerivAt (fun s ↦ ‖xP s - xE s‖ ^ 2)
        (2 * ⟪xP t - xE t, vP_traj t - vE_traj t⟫_ℝ) t := by
      have hd := (hdP t ht).sub (hdE t ht)
      have h1 := hd.inner ℝ hd
      have hfun : (fun s ↦ ⟪xP s - xE s, xP s - xE s⟫_ℝ) = fun s ↦ ‖xP s - xE s‖ ^ 2 := by
        funext s; exact real_inner_self_eq_norm_sq _
      dsimp only [Pi.sub_apply] at h1
      rw [hfun] at h1
      have hval : ⟪xP t - xE t, vP_traj t - vE_traj t⟫_ℝ +
          ⟪vP_traj t - vE_traj t, xP t - xE t⟫_ℝ =
          2 * ⟪xP t - xE t, vP_traj t - vE_traj t⟫_ℝ := by
        rw [real_inner_comm (vP_traj t - vE_traj t) (xP t - xE t)]; ring
      exact hval ▸ h1
    have hsr := hsq.sqrt (pow_ne_zero 2 hpos.ne')
    have hfun2 : (fun s ↦ Real.sqrt (‖xP s - xE s‖ ^ 2)) = fun s ↦ ‖xP s - xE s‖ := by
      funext s; exact Real.sqrt_sq (norm_nonneg _)
    rw [hfun2, Real.sqrt_sq hpos.le] at hsr
    have hval2 : 2 * ⟪xP t - xE t, vP_traj t - vE_traj t⟫_ℝ / (2 * ‖xP t - xE t‖) =
        ⟪xP t - xE t, vP_traj t - vE_traj t⟫_ℝ / ‖xP t - xE t‖ := by
      field_simp [hpos.ne']
    exact hval2 ▸ hsr
  have hg_d : ∀ t ∈ Icc 0 T,
      HasDerivAt g (⟪xP t - xE t, vP_traj t - vE_traj t⟫_ℝ / ‖xP t - xE t‖ + (vP - vE)) t :=
    fun t ht ↦ (hnorm_d t ht).add (by
      have hd2 : HasDerivAt (fun r : ℝ ↦ (vP - vE) * r) (vP - vE) t := by
        simpa using (hasDerivAt_id t).const_mul (vP - vE)
      exact hd2)
  have hanti : AntitoneOn g (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t ht ↦ (hg_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have htm : t ∈ Icc 0 T := interior_subset ht
        rw [(hg_d t htm).deriv]
        have hpos : 0 < ‖xP t - xE t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hsep t htm))
        have hip : ⟪xP t - xE t, vP_traj t - vE_traj t⟫_ℝ ≤ -(vP - vE) * ‖xP t - xE t‖ := by
          rw [inner_sub_right, hpure t htm, inner_smul_right, real_inner_self_eq_norm_sq]
          have h1 : (-vP * ‖xP t - xE t‖⁻¹) * ‖xP t - xE t‖ ^ 2 = -vP * ‖xP t - xE t‖ := by
            field_simp [hpos.ne']
          have h2 : -⟪xP t - xE t, vE_traj t⟫_ℝ ≤ vE * ‖xP t - xE t‖ := by
            calc -⟪xP t - xE t, vE_traj t⟫_ℝ
                ≤ |⟪xP t - xE t, vE_traj t⟫_ℝ| := neg_le_abs _
              _ ≤ ‖xP t - xE t‖ * ‖vE_traj t‖ := abs_real_inner_le_norm _ _
              _ ≤ ‖xP t - xE t‖ * vE := mul_le_mul_of_nonneg_left (hev_bd t htm) hpos.le
              _ = vE * ‖xP t - xE t‖ := mul_comm _ _
          linarith
        have hdiv : ⟪xP t - xE t, vP_traj t - vE_traj t⟫_ℝ / ‖xP t - xE t‖ ≤ -(vP - vE) :=
          (div_le_iff₀ hpos).mpr hip
        linarith)
  have hle := hanti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  simp only [g, mul_zero, add_zero] at hle
  linarith

/-- **Lower Saddle Guarantee — Survival for ALL `t < V(xP(0), xE(0))`:**
by fleeing at full speed `vE` along the constant unit separation vector
`d₀ = -(xP(0) - xE(0)) / ‖xP(0) - xE(0)‖`, the evader guarantees
**`‖xP(t) - xE(t)‖ ≥ ‖xP(0) - xE(0)‖ - (vP - vE) * t`** against **ALL** pursuer controls
`‖xP'(t)‖ ≤ vP`!
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997
  "Chapter VIII, Lower-value survival guarantee for simple-motion pursuit–evasion"
  (relation := adapted)]
theorem pursuit_evasion_survival_guarantee {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {xP xE vP_traj : ℝ → H} {vP vE t : ℝ} (ht : 0 ≤ t)
    (hne : xP 0 ≠ xE 0)
    (hdP : ∀ s ∈ Icc 0 t, HasDerivAt xP (vP_traj s) s)
    (hpur_bd : ∀ s ∈ Icc 0 t, ‖vP_traj s‖ ≤ vP)
    (hE_line : ∀ s, xE s = xE 0 - (vE * s * ‖xP 0 - xE 0‖⁻¹) • (xP 0 - xE 0)) :
    ‖xP 0 - xE 0‖ - (vP - vE) * t ≤ ‖xP t - xE t‖ := by
  let d₀ : H := ‖xP 0 - xE 0‖⁻¹ • (xP 0 - xE 0)
  have hpos0 : 0 < ‖xP 0 - xE 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hd0_norm : ‖d₀‖ = 1 := by
    dsimp [d₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos0.le),
      inv_mul_cancel₀ hpos0.ne']
  let φ : ℝ → ℝ := fun s ↦ ⟪d₀, xP s - xE s⟫_ℝ + (vP - vE) * s
  have hE_d : ∀ s : ℝ, HasDerivAt xE ((-vE) • d₀) s := fun s ↦ by
    have hfun : xE = fun r ↦ xE 0 + (-(vE * r)) • d₀ := by
      funext r; rw [hE_line r]; dsimp [d₀]; rw [smul_smul]; module
    have hlin : HasDerivAt (fun r : ℝ ↦ -(vE * r)) (-vE) s := by
      have h1 := ((hasDerivAt_id s).const_mul vE).neg
      exact (by ring : -(vE * 1) = -vE) ▸ h1
    rw [hfun]; exact (hlin.smul_const d₀).const_add (xE 0)
  have hφ_d : ∀ s ∈ Icc 0 t, HasDerivAt φ (⟪d₀, vP_traj s - (-vE) • d₀⟫_ℝ + (vP - vE)) s :=
    fun s hs ↦ by
      have hd1 : HasDerivAt (fun r ↦ ⟪d₀, xP r - xE r⟫_ℝ) ⟪d₀, vP_traj s - (-vE) • d₀⟫_ℝ s := by
        have h := (hasDerivAt_const s d₀).inner ℝ ((hdP s hs).sub (hE_d s))
        simpa using h
      have hd2 : HasDerivAt (fun r : ℝ ↦ (vP - vE) * r) (vP - vE) s := by
        simpa using (hasDerivAt_id s).const_mul (vP - vE)
      exact hd1.add hd2
  have hmono : MonotoneOn φ (Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s hs ↦ (hφ_d s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hφ_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        have hsm : s ∈ Icc 0 t := interior_subset hs
        rw [(hφ_d s hsm).deriv]
        have hdd : ⟪d₀, d₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hd0_norm, one_pow]
        have hcs : -vP ≤ ⟪d₀, vP_traj s⟫_ℝ := by
          have : |⟪d₀, vP_traj s⟫_ℝ| ≤ vP :=
            (abs_real_inner_le_norm d₀ (vP_traj s)).trans (by
              rw [hd0_norm, one_mul]; exact hpur_bd s hsm)
          linarith [(abs_le.mp this).1]
        rw [inner_sub_right, inner_smul_right, hdd]; linarith)
  have hge := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hφ0 : φ 0 = ‖xP 0 - xE 0‖ := by
    simp only [φ, mul_zero, add_zero, d₀, inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq]
    field_simp [hpos0.ne']
  have hcs_t : ⟪d₀, xP t - xE t⟫_ℝ ≤ ‖xP t - xE t‖ := by
    calc ⟪d₀, xP t - xE t⟫_ℝ ≤ |⟪d₀, xP t - xE t⟫_ℝ| := le_abs_self _
      _ ≤ ‖d₀‖ * ‖xP t - xE t‖ := abs_real_inner_le_norm _ _
      _ = ‖xP t - xE t‖ := by rw [hd0_norm, one_mul]
  dsimp [φ] at hge; linarith

/-- **Sharp Counterexample — Eternal Evasion when `vP ≤ vE`:**
if the evader is at least as fast as the pursuer, fleeing along the initial separation ray
guarantees **`‖xP(t) - xE(t)‖ ≥ ‖xP(0) - xE(0)‖ > r` for ALL `t ≥ 0`** (`V = +∞`)! -/
theorem pursuit_evasion_eternal_evasion {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {xP xE vP_traj : ℝ → H} {vP vE r t : ℝ} (ht : 0 ≤ t)
    (hslow : vP ≤ vE) (hr : r < ‖xP 0 - xE 0‖)
    (hdP : ∀ s ∈ Icc 0 t, HasDerivAt xP (vP_traj s) s)
    (hpur_bd : ∀ s ∈ Icc 0 t, ‖vP_traj s‖ ≤ vP)
    (hE_line : ∀ s, xE s = xE 0 - (vE * s * ‖xP 0 - xE 0‖⁻¹) • (xP 0 - xE 0)) :
    r < ‖xP t - xE t‖ := by
  by_cases heq : xP 0 = xE 0
  · rw [heq, sub_self, norm_zero] at hr
    exact hr.trans_le (norm_nonneg _)
  have h := pursuit_evasion_survival_guarantee ht heq hdP hpur_bd hE_line
  nlinarith

end SimpleMotionPursuitEvasion

section ApolloniusCircle

/-- **Apollonius interception region** `𝒜(p, e, k) = { z ∈ H | ‖z - e‖ ≤ k * ‖z - p‖ }`. -/
def apolloniusSet {H : Type*} [NormedAddCommGroup H] (p e : H) (k : ℝ) : Set H :=
  { z | ‖z - e‖ ≤ k * ‖z - p‖ }

/-- Exact center `c = (1 / (1 - k²)) • (e - k² • p)` of the Apollonius ball. -/
noncomputable def apolloniusCenter {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (p e : H) (k : ℝ) : H :=
  (1 / (1 - k ^ 2)) • (e - k ^ 2 • p)

/-- Exact radius `R = (k / (1 - k²)) * ‖e - p‖` of the Apollonius ball. -/
noncomputable def apolloniusRadius {H : Type*} [NormedAddCommGroup H]
    (p e : H) (k : ℝ) : ℝ :=
  (k / (1 - k ^ 2)) * ‖e - p‖

/-- **Exact Apollonius Circle / Ball Theorem (`0 < k < 1`):**
in ANY real Hilbert space `H`,
**`‖z - e‖ ≤ k * ‖z - p‖ ↔ ‖z - c‖ ≤ R`** (and strict `< ↔ <`)!
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997
  "Chapter VIII, Exact Apollonius circle characterization for pursuit–evasion"
  (relation := adapted)]
theorem apollonius_circle_exact {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p e z : H) {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    (z ∈ apolloniusSet p e k ↔ ‖z - apolloniusCenter p e k‖ ≤ apolloniusRadius p e k) ∧
    (‖z - e‖ < k * ‖z - p‖ ↔ ‖z - apolloniusCenter p e k‖ < apolloniusRadius p e k) := by
  have hd : 0 < 1 - k ^ 2 := by nlinarith
  have hd_ne : 1 - k ^ 2 ≠ 0 := hd.ne'
  set c := apolloniusCenter p e k
  set R := apolloniusRadius p e k
  have hR_nn : 0 ≤ R := mul_nonneg (div_nonneg hk0.le hd.le) (norm_nonneg _)
  have hid : k ^ 2 * ‖z - p‖ ^ 2 - ‖z - e‖ ^ 2 = (1 - k ^ 2) * (R ^ 2 - ‖z - c‖ ^ 2) := by
    have hzc : (1 - k ^ 2) • (z - c) = (z - e) - k ^ 2 • (z - p) := by
      dsimp [c, apolloniusCenter]
      rw [smul_sub, smul_smul, mul_one_div_cancel hd_ne, one_smul]
      module
    have hnorm_lhs : (1 - k ^ 2) ^ 2 * ‖z - c‖ ^ 2 = ‖(z - e) - k ^ 2 • (z - p)‖ ^ 2 := by
      rw [← hzc, norm_smul, Real.norm_of_nonneg hd.le, mul_pow]
    have hexp_c : ‖(z - e) - k ^ 2 • (z - p)‖ ^ 2 =
        ‖z - e‖ ^ 2 - 2 * k ^ 2 * ⟪z - e, z - p⟫_ℝ + k ^ 4 * ‖z - p‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul,
        Real.norm_of_nonneg (sq_nonneg k)]; ring
    have hexp_ep : ‖e - p‖ ^ 2 =
        ‖z - e‖ ^ 2 - 2 * ⟪z - e, z - p⟫_ℝ + ‖z - p‖ ^ 2 := by
      have : e - p = (z - p) - (z - e) := by abel
      rw [this, norm_sub_sq_real, real_inner_comm (z - p) (z - e)]; ring
    have hR2 : (1 - k ^ 2) ^ 2 * R ^ 2 = k ^ 2 * ‖e - p‖ ^ 2 := by
      dsimp [R, apolloniusRadius]; field_simp [hd_ne]
    have hmul : (1 - k ^ 2) * ((1 - k ^ 2) * (R ^ 2 - ‖z - c‖ ^ 2)) =
        (1 - k ^ 2) * (k ^ 2 * ‖z - p‖ ^ 2 - ‖z - e‖ ^ 2) := by
      calc (1 - k ^ 2) * ((1 - k ^ 2) * (R ^ 2 - ‖z - c‖ ^ 2))
          = (1 - k ^ 2) ^ 2 * R ^ 2 - (1 - k ^ 2) ^ 2 * ‖z - c‖ ^ 2 := by ring
        _ = k ^ 2 * ‖e - p‖ ^ 2 - ‖(z - e) - k ^ 2 • (z - p)‖ ^ 2 := by rw [hR2, hnorm_lhs]
        _ = (1 - k ^ 2) * (k ^ 2 * ‖z - p‖ ^ 2 - ‖z - e‖ ^ 2) := by rw [hexp_ep, hexp_c]; ring
    exact (mul_left_cancel₀ hd_ne hmul).symm
  constructor
  · change ‖z - e‖ ≤ k * ‖z - p‖ ↔ ‖z - c‖ ≤ R
    have h1 : ‖z - e‖ ≤ k * ‖z - p‖ ↔ ‖z - e‖ ^ 2 ≤ k ^ 2 * ‖z - p‖ ^ 2 := by
      rw [← mul_pow]
      exact ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2,
        fun h ↦ le_of_sq_le_sq h (mul_nonneg hk0.le (norm_nonneg _))⟩
    have h2 : ‖z - c‖ ≤ R ↔ ‖z - c‖ ^ 2 ≤ R ^ 2 :=
      ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2,
        fun h ↦ le_of_sq_le_sq h hR_nn⟩
    rw [h1, h2]
    constructor <;> intro h <;> nlinarith [hid]
  · have h1 : ‖z - e‖ < k * ‖z - p‖ ↔ ‖z - e‖ ^ 2 < k ^ 2 * ‖z - p‖ ^ 2 := by
      rw [← mul_pow]
      exact ⟨fun h ↦ pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero,
        fun h ↦ by nlinarith [norm_nonneg (z - e), mul_nonneg hk0.le (norm_nonneg (z - p))]⟩
    have h2 : ‖z - c‖ < R ↔ ‖z - c‖ ^ 2 < R ^ 2 :=
      ⟨fun h ↦ pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero,
        fun h ↦ by nlinarith [norm_nonneg (z - c), hR_nn]⟩
    rw [h1, h2]
    constructor <;> intro h <;> nlinarith [hid]

/-- **Exact Farthest Escape Point of the Apollonius Ball (`z* = e + (k/(1-k))(e - p)`):**
`z*` lies on the Apollonius boundary, attains the maximum distance `‖z - e‖ ≤ (k/(1-k)) ‖e - p‖`
over the entire Apollonius ball, and has exact interception time **`‖z* - p‖ / vP = captureTime`**!
Adapted from [bardi1997]; differs from the cited statement in formalization scope.
-/
@[main_result, cite bardi1997
  "Chapter VIII, Farthest Apollonius escape point and optimal capture time" (relation := adapted)]
theorem apollonius_farthest_escape_point {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (p e : H) {vP vE : ℝ} (hvE : 0 < vE) (hfast : vE < vP) :
    let k := vE / vP
    let zstar := e + (k / (1 - k)) • (e - p)
    zstar ∈ apolloniusSet p e k ∧
    (∀ z ∈ apolloniusSet p e k, ‖z - e‖ ≤ ‖zstar - e‖) ∧
    ‖zstar - p‖ / vP = captureTime vP vE 0 p e := by
  have hvP : 0 < vP := hvE.trans hfast
  set k := vE / vP
  have hk0 : 0 < k := div_pos hvE hvP
  have hk1 : k < 1 := (div_lt_one hvP).mpr hfast
  have h1k : 0 < 1 - k := sub_pos.mpr hk1
  set zstar := e + (k / (1 - k)) • (e - p)
  have hze : ‖zstar - e‖ = (k / (1 - k)) * ‖e - p‖ := by
    have heq : zstar - e = (k / (1 - k)) • (e - p) := by dsimp [zstar]; abel
    rw [heq, norm_smul, Real.norm_of_nonneg (div_nonneg hk0.le h1k.le)]
  have hzp : ‖zstar - p‖ = (1 / (1 - k)) * ‖e - p‖ := by
    have heq : zstar - p = (1 / (1 - k)) • (e - p) := by
      dsimp [zstar]
      have h1 : 1 + k / (1 - k) = 1 / (1 - k) := by field_simp [h1k.ne']; ring
      calc e + (k / (1 - k)) • (e - p) - p = (1 : ℝ) • (e - p) + (k / (1 - k)) • (e - p) := by
            rw [one_smul]; abel
        _ = (1 + k / (1 - k)) • (e - p) := (add_smul _ _ _).symm
        _ = (1 / (1 - k)) • (e - p) := by rw [h1]
    rw [heq, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one h1k.le)]
  refine ⟨?_, ?_, ?_⟩
  · change ‖zstar - e‖ ≤ k * ‖zstar - p‖
    rw [hze, hzp]; field_simp [h1k.ne']; linarith
  · intro z hz
    rw [hze]
    have htri : ‖z - p‖ ≤ ‖z - e‖ + ‖e - p‖ := by
      have : z - p = (z - e) + (e - p) := by abel
      rw [this]; exact norm_add_le _ _
    have h1 : ‖z - e‖ ≤ k * (‖z - e‖ + ‖e - p‖) :=
      hz.trans (mul_le_mul_of_nonneg_left htri hk0.le)
    have h2 : ‖z - e‖ * (1 - k) ≤ k * ‖e - p‖ := by linarith
    have h3 : ‖z - e‖ ≤ k * ‖e - p‖ / (1 - k) := (le_div_iff₀ h1k).mpr h2
    have heq : k * ‖e - p‖ / (1 - k) = k / (1 - k) * ‖e - p‖ := by ring
    rwa [heq] at h3
  · rw [hzp, captureTime, sub_zero, norm_sub_rev p e,
      max_eq_right (div_nonneg (norm_nonneg _) (sub_pos.mpr hfast).le)]
    dsimp [k]; field_simp [hvP.ne', (sub_pos.mpr hfast).ne']

end ApolloniusCircle

section LadyInTheLake

/-- **Isaacs "Lady in the Lake" — Exact Radial-Dash Escape Threshold (`γ < π + 1`):**
on the unit disk with pursuer speed `vP = γ * vE` (`γ > 1, vE > 0`):
1. At concentric radius `r₀ = 1 / γ`, the lady matches angular velocity `vE / r₀ = vP`;
2. The radial-dash escape time `(1 - 1/γ) / vE` is strictly less than the monster's boundary arc
   time `π / vP` **if and only if `γ < π + 1`**!
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997
  "Chapter VIII, Lady-in-the-Lake radial-dash escape threshold γ < π + 1" (relation := adapted)]
theorem lady_in_lake_radial_escape {vE γ : ℝ} (hvE : 0 < vE) (hγ : 1 < γ) :
    let vP := γ * vE
    let r₀ := 1 / γ
    vE / r₀ = vP ∧
    ((1 - r₀) / vE < Real.pi / vP ↔ γ < Real.pi + 1) := by
  intro vP r₀
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hvP_pos : 0 < vP := mul_pos hγ_pos hvE
  constructor
  · dsimp [vP, r₀]; field_simp [hγ_pos.ne']
  · dsimp [vP, r₀]
    rw [div_lt_div_iff₀ hvE hvP_pos]
    have hlhs : (1 - 1 / γ) * (γ * vE) = (γ - 1) * vE := by field_simp [hγ_pos.ne']
    rw [hlhs]
    constructor <;> intro h <;> nlinarith

/-- **Lady-in-the-Lake Radial-Dash Failure above `π + 1`:**
for every `γ ≥ π + 1`, the pure radial dash is caught or tied (`π / vP ≤ (1 - 1/γ) / vE`). -/
theorem lady_in_lake_radial_fails_above {vE γ : ℝ} (hvE : 0 < vE) (hγ : Real.pi + 1 ≤ γ) :
    Real.pi / (γ * vE) ≤ (1 - 1 / γ) / vE := by
  have hgt : 1 < γ := by linarith [Real.pi_pos]
  exact not_lt.mp fun hlt ↦
    not_lt_of_ge hγ (((lady_in_lake_radial_escape hvE hgt).2).mp hlt)

end LadyInTheLake

end OptimizationDynamics.Game.Differential
