/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Game.Differential.IsaacsAndHJI

/-! # Differential game HJI verification, coupled HJ systems, and maximum principles
(`19.10`, `19.11`, `19.12`)

Builds directly on `OptimizationDynamics.Game.Differential.IsaacsAndHJI`,
`OptimizationDynamics.OptimalControl.HJB` (`hjb_trajectory_ftc`, `HasJointDeriv`), and
`OptimizationDynamics.OptimalControl.Pontryagin` (`pontryagin_maximum_principle_ae`,
`mangasarian_sufficient_optimality`) over **arbitrary complete real Hilbert spaces `H`** to
formalize:

## Main results
- **`19.10` (Differential game verification):**
  - `differential_game_hji_verification_saddle`: smooth `C¹` HJI verification theorem proving
    that any solution `W` of `W_t + H_isaacs(t, x, ∇_x W) = 0`, `W(T, x) = Φ(x)` with pointwise
    saddle-realizing admissible controls `(u*, w*)` yields an **exact global open-loop saddle
    point** with value `W(t₀, x₀) = V_lower = V_upper`.
  - `differential_game_hji_comparison_uniqueness`: classical HJI comparison principle `W₁ ≤ W₂`
    and uniqueness `W₁ = W₂` across `C¹` saddle-verified solutions on `[0, T] × H`.
- **`19.11` (Coupled Hamilton–Jacobi systems):**
  - `coupled_hj_verification_feedback_nash`: verification for `N`-player feedback Nash equilibria
    solving the coupled HJ PDE system `∂_t V_i + min_{v ∈ U_i} (⟪∇_x V_i, f(t, x, update u* i v)⟫ +
    L_i(t, x, update u* i v)) = 0` on arbitrary complete real Hilbert spaces `H`.
  - `coupled_hj_two_player_zerosum_reduces_to_hji`: exact equivalence between the 2-player
    zero-sum coupled HJ system (`V₁ = W`, `V₂ = -W`) and the scalar Isaacs HJI equation with
    pointwise saddle optimality.
- **`19.12` (Differential game maximum principles):**
  - `differential_game_open_loop_pmp_necessary`: multi-player open-loop Pontryagin Maximum
    Principle (necessary conditions) directly invoking `pontryagin_maximum_principle_ae` for every
    player `i` with coupled player-specific adjoint costates `p_i`.
  - `differential_game_pmp_sufficient_nash`: multi-player Mangasarian sufficient Maximum Principle
    directly invoking `mangasarian_sufficient_optimality` to certify global `N`-player open-loop
    Nash equilibria.

Note: Reuses existing verified repository BibTeX keys `[bardi1997]` and `[yongzhou1999]`.
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.DifferentialGame

open OptimizationDynamics.OptimalControl

/-! ### Part 1: Differential game HJI verification and comparison (`19.10`) -/

section HJIVerification

variable {H U W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace U] [MeasurableSpace W]

/-- **Smooth HJI Verification Theorem for zero-sum differential games (`19.10`, [bardi1997]).**
On an arbitrary complete real Hilbert space `H`, let `G : ZeroSumDiffGame H U W` and let
`W_fn ∈ C¹([0, T] × H, ℝ)` satisfy `W_fn(T, y) = G.data.Φ y`. Using `hjb_trajectory_ftc` directly
along actual Carathéodory trajectories:
1. If `u*` is admissible and satisfies `∂_t W_fn + ⟪∇_x W_fn, f(u*, w)⟫ + L(u*, w) ≤ 0` a.e. for
   every admissible `w`, then `G.payoff ht0 htT x₀ hu* hw ≤ W_fn(t₀, x₀)` for ALL admissible `w`.
2. If `w*` is admissible and satisfies `0 ≤ ∂_t W_fn + ⟪∇_x W_fn, f(u, w*)⟫ + L(u, w*)` a.e. for
   every admissible `u`, then `W_fn(t₀, x₀) ≤ G.payoff ht0 htT x₀ hu hw*` for ALL admissible `u`.
3. Together, if `(u*, w*)` satisfies equality a.e., then **`(u*, w*)` is an exact global open-loop
   saddle point** with value **`W_fn(t₀, x₀) = G.lowerOpenLoopValue = G.upperOpenLoopValue`**.
Adapted from [bardi1997] (differs from Euclidean HJI verification theorems by applying Hilbert-space
Fréchet `hjb_trajectory_ftc` on arbitrary complete real Hilbert spaces `H`). -/
@[main_result, cite bardi1997 "Chapter VIII, smooth HJI verification theorem"
  (relation := adapted)]
theorem differential_game_hji_verification_saddle (G : ZeroSumDiffGame H U W)
    (W_fn : ℝ → H → ℝ) (W_t : ℝ → H → ℝ) (W_x : ℝ → H → H)
    (hW_c1 : ContDiff ℝ 1 (Function.uncurry W_fn))
    (hW_deriv : ∀ t ∈ Icc 0 G.data.T, ∀ x : H, HasJointDeriv W_fn W_t W_x t x)
    (hW_term : ∀ x : H, W_fn G.data.T x = G.data.Φ x)
    {t₀ : ℝ} (ht0 : 0 ≤ t₀) (htT : t₀ ≤ G.data.T) (x₀ : H)
    {u_star : ℝ → U} {w_star : ℝ → W}
    (hu_star : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u_star)
    (hw_star : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w_star)
    (hupper : ∀ (w : ℝ → W) (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
      let joint_adm :
          IsOpenLoopAdmissible G.data.admissible t₀ G.data.T (fun s ↦ (u_star s, w s)) :=
        ⟨hu_star.1.prodMk hw.1, by
          filter_upwards [hu_star.2, hw.2] with s hsu hsw
          rw [G.hadm s]; exact ⟨hsu, hsw⟩⟩
      let x := G.data.stateFrom ht0 htT le_rfl x₀ joint_adm
      ∀ᵐ s ∂volume.restrict (Icc t₀ G.data.T),
        W_t s (x s) + isaacsPreHamiltonian G.data.f G.data.L s (x s) (W_x s (x s))
          (u_star s) (w s) ≤ 0)
    (hlower : ∀ (u : ℝ → U) (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
      let joint_adm :
          IsOpenLoopAdmissible G.data.admissible t₀ G.data.T (fun s ↦ (u s, w_star s)) :=
        ⟨hu.1.prodMk hw_star.1, by
          filter_upwards [hu.2, hw_star.2] with s hsu hsw
          rw [G.hadm s]; exact ⟨hsu, hsw⟩⟩
      let x := G.data.stateFrom ht0 htT le_rfl x₀ joint_adm
      ∀ᵐ s ∂volume.restrict (Icc t₀ G.data.T),
        0 ≤ W_t s (x s) + isaacsPreHamiltonian G.data.f G.data.L s (x s) (W_x s (x s))
          (u s) (w_star s)) :
    (∀ (w : ℝ → W) (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
      G.payoff ht0 htT x₀ hu_star hw ≤ W_fn t₀ x₀) ∧
    (∀ (u : ℝ → U) (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
      W_fn t₀ x₀ ≤ G.payoff ht0 htT x₀ hu hw_star) ∧
    G.payoff ht0 htT x₀ hu_star hw_star = W_fn t₀ x₀ ∧
    G.IsOpenLoopSaddle ht0 htT x₀ hu_star hw_star := by
  have hup_bd : ∀ (w : ℝ → W) (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
      G.payoff ht0 htT x₀ hu_star hw ≤ W_fn t₀ x₀ := by
    intro w hw
    let ja : IsOpenLoopAdmissible G.data.admissible t₀ G.data.T (fun s ↦ (u_star s, w s)) :=
      ⟨hu_star.1.prodMk hw.1, by
        filter_upwards [hu_star.2, hw.2] with s hsu hsw
        rw [G.hadm s]; exact ⟨hsu, hsw⟩⟩
    obtain ⟨hint_W, hftc⟩ := hjb_trajectory_ftc G.data W_fn W_t W_x hW_c1 hW_deriv
      ht0 htT le_rfl x₀ ja
    have hint_L : IntervalIntegrable
        (fun s ↦ G.data.L s (G.data.stateFrom ht0 htT le_rfl x₀ ja s) (u_star s, w s))
        volume t₀ G.data.T := by
      simpa only [BolzaControlData.stateFrom] using G.data.hL_int ht0 htT le_rfl ja x₀
    have hint_sum : IntegrableOn (fun s ↦
        W_t s (G.data.stateFrom ht0 htT le_rfl x₀ ja s) +
        isaacsPreHamiltonian G.data.f G.data.L s
          (G.data.stateFrom ht0 htT le_rfl x₀ ja s)
          (W_x s (G.data.stateFrom ht0 htT le_rfl x₀ ja s)) (u_star s) (w s)) (Icc t₀ G.data.T) :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le htT).mp (hint_W.add hint_L)).congr_fun
        (fun s _ ↦ by simp only [isaacsPreHamiltonian]; ring) measurableSet_Icc
    have hnonpos : ∫ s in t₀..G.data.T,
        (W_t s (G.data.stateFrom ht0 htT le_rfl x₀ ja s) +
        isaacsPreHamiltonian G.data.f G.data.L s
          (G.data.stateFrom ht0 htT le_rfl x₀ ja s)
          (W_x s (G.data.stateFrom ht0 htT le_rfl x₀ ja s)) (u_star s) (w s)) ≤ 0 := by
      rw [intervalIntegral.integral_of_le htT, ← integral_Icc_eq_integral_Ioc]
      have h1 := integral_mono_ae hint_sum (integrable_zero _ _ _) (by
        filter_upwards [hupper w hw] with s hs; exact hs)
      simpa using h1
    have hlin : (∫ s in t₀..G.data.T,
        (W_t s (G.data.stateFrom ht0 htT le_rfl x₀ ja s) +
        isaacsPreHamiltonian G.data.f G.data.L s
          (G.data.stateFrom ht0 htT le_rfl x₀ ja s)
          (W_x s (G.data.stateFrom ht0 htT le_rfl x₀ ja s)) (u_star s) (w s))) =
        (∫ s in t₀..G.data.T,
          (W_t s (G.data.stateFrom ht0 htT le_rfl x₀ ja s) +
            ⟪W_x s (G.data.stateFrom ht0 htT le_rfl x₀ ja s),
              G.data.f s (G.data.stateFrom ht0 htT le_rfl x₀ ja s) (u_star s, w s)⟫_ℝ)) +
        ∫ s in t₀..G.data.T,
          G.data.L s (G.data.stateFrom ht0 htT le_rfl x₀ ja s) (u_star s, w s) := by
      rw [← intervalIntegral.integral_add hint_W hint_L]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [isaacsPreHamiltonian]; ring
    have hterm_eq := hW_term (G.data.stateFrom ht0 htT le_rfl x₀ ja G.data.T)
    unfold ZeroSumDiffGame.payoff BolzaControlData.bolzaCostFrom bolzaCost
    linarith
  have hlow_bd : ∀ (u : ℝ → U) (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
      W_fn t₀ x₀ ≤ G.payoff ht0 htT x₀ hu hw_star := by
    intro u hu
    let ja : IsOpenLoopAdmissible G.data.admissible t₀ G.data.T (fun s ↦ (u s, w_star s)) :=
      ⟨hu.1.prodMk hw_star.1, by
        filter_upwards [hu.2, hw_star.2] with s hsu hsw
        rw [G.hadm s]; exact ⟨hsu, hsw⟩⟩
    obtain ⟨hint_W, hftc⟩ := hjb_trajectory_ftc G.data W_fn W_t W_x hW_c1 hW_deriv
      ht0 htT le_rfl x₀ ja
    have hint_L : IntervalIntegrable
        (fun s ↦ G.data.L s (G.data.stateFrom ht0 htT le_rfl x₀ ja s) (u s, w_star s))
        volume t₀ G.data.T := by
      simpa only [BolzaControlData.stateFrom] using G.data.hL_int ht0 htT le_rfl ja x₀
    have hint_sum : IntegrableOn (fun s ↦
        W_t s (G.data.stateFrom ht0 htT le_rfl x₀ ja s) +
        isaacsPreHamiltonian G.data.f G.data.L s
          (G.data.stateFrom ht0 htT le_rfl x₀ ja s)
          (W_x s (G.data.stateFrom ht0 htT le_rfl x₀ ja s)) (u s) (w_star s)) (Icc t₀ G.data.T) :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le htT).mp (hint_W.add hint_L)).congr_fun
        (fun s _ ↦ by simp only [isaacsPreHamiltonian]; ring) measurableSet_Icc
    have hnonneg : 0 ≤ ∫ s in t₀..G.data.T,
        (W_t s (G.data.stateFrom ht0 htT le_rfl x₀ ja s) +
        isaacsPreHamiltonian G.data.f G.data.L s
          (G.data.stateFrom ht0 htT le_rfl x₀ ja s)
          (W_x s (G.data.stateFrom ht0 htT le_rfl x₀ ja s)) (u s) (w_star s)) := by
      rw [intervalIntegral.integral_of_le htT, ← integral_Icc_eq_integral_Ioc]
      have h1 := integral_mono_ae (integrable_zero _ _ _) hint_sum (by
        filter_upwards [hlower u hu] with s hs; exact hs)
      simpa using h1
    have hlin : (∫ s in t₀..G.data.T,
        (W_t s (G.data.stateFrom ht0 htT le_rfl x₀ ja s) +
        isaacsPreHamiltonian G.data.f G.data.L s
          (G.data.stateFrom ht0 htT le_rfl x₀ ja s)
          (W_x s (G.data.stateFrom ht0 htT le_rfl x₀ ja s)) (u s) (w_star s))) =
        (∫ s in t₀..G.data.T,
          (W_t s (G.data.stateFrom ht0 htT le_rfl x₀ ja s) +
            ⟪W_x s (G.data.stateFrom ht0 htT le_rfl x₀ ja s),
              G.data.f s (G.data.stateFrom ht0 htT le_rfl x₀ ja s) (u s, w_star s)⟫_ℝ)) +
        ∫ s in t₀..G.data.T,
          G.data.L s (G.data.stateFrom ht0 htT le_rfl x₀ ja s) (u s, w_star s) := by
      rw [← intervalIntegral.integral_add hint_W hint_L]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [isaacsPreHamiltonian]; ring
    have hterm_eq := hW_term (G.data.stateFrom ht0 htT le_rfl x₀ ja G.data.T)
    unfold ZeroSumDiffGame.payoff BolzaControlData.bolzaCostFrom bolzaCost
    linarith
  have heq : G.payoff ht0 htT x₀ hu_star hw_star = W_fn t₀ x₀ :=
    le_antisymm (hup_bd w_star hw_star) (hlow_bd u_star hu_star)
  refine ⟨hup_bd, hlow_bd, heq, fun w hw ↦ ?_, fun u hu ↦ ?_⟩
  · rw [heq]; exact hup_bd w hw
  · rw [heq]; exact hlow_bd u hu

/-- **Classical HJI comparison and uniqueness (`19.10`, [bardi1997]).**
If `W₁, W₂ ∈ C¹([0, T] × H, ℝ)` are two saddle-verified HJI solutions on `[t₀, T] × H` with the
same terminal datum `G.data.Φ`, then **`W₁(t₀, x₀) = W₂(t₀, x₀)`** directly via
`differential_game_hji_verification_saddle` (and more generally, any subsolution value `W₁ ≤ J`
and supersolution value `J ≤ W₂` satisfy `W₁(t₀, x₀) ≤ W₂(t₀, x₀)`).
Adapted from [bardi1997] (differs from finite-dimensional HJI uniqueness by establishing exact
value equality on arbitrary complete real Hilbert spaces `H`). -/
@[main_result, cite bardi1997 "Chapter VIII, classical HJI comparison and uniqueness"
  (relation := adapted)]
theorem differential_game_hji_comparison_uniqueness (G : ZeroSumDiffGame H U W)
    (W₁ W₂ : ℝ → H → ℝ) (W₁_t W₂_t : ℝ → H → ℝ) (W₁_x W₂_x : ℝ → H → H)
    (h1_c1 : ContDiff ℝ 1 (Function.uncurry W₁)) (h2_c1 : ContDiff ℝ 1 (Function.uncurry W₂))
    (h1_deriv : ∀ t ∈ Icc 0 G.data.T, ∀ x : H, HasJointDeriv W₁ W₁_t W₁_x t x)
    (h2_deriv : ∀ t ∈ Icc 0 G.data.T, ∀ x : H, HasJointDeriv W₂ W₂_t W₂_x t x)
    (h1_term : ∀ x : H, W₁ G.data.T x = G.data.Φ x)
    (h2_term : ∀ x : H, W₂ G.data.T x = G.data.Φ x)
    {t₀ : ℝ} (ht0 : 0 ≤ t₀) (htT : t₀ ≤ G.data.T) (x₀ : H)
    {u₁ u₂ : ℝ → U} {w₁ w₂ : ℝ → W}
    (hu₁ : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u₁)
    (hw₁ : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w₁)
    (hu₂ : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u₂)
    (hw₂ : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w₂)
    (h1_up : ∀ (w : ℝ → W) (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
      let ja : IsOpenLoopAdmissible G.data.admissible t₀ G.data.T (fun s ↦ (u₁ s, w s)) :=
        ⟨hu₁.1.prodMk hw.1, by
          filter_upwards [hu₁.2, hw.2] with s hsu hsw; rw [G.hadm s]; exact ⟨hsu, hsw⟩⟩
      let x := G.data.stateFrom ht0 htT le_rfl x₀ ja
      ∀ᵐ s ∂volume.restrict (Icc t₀ G.data.T),
        W₁_t s (x s) + isaacsPreHamiltonian G.data.f G.data.L s (x s) (W₁_x s (x s))
          (u₁ s) (w s) ≤ 0)
    (h1_lo : ∀ (u : ℝ → U) (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
      let ja : IsOpenLoopAdmissible G.data.admissible t₀ G.data.T (fun s ↦ (u s, w₁ s)) :=
        ⟨hu.1.prodMk hw₁.1, by
          filter_upwards [hu.2, hw₁.2] with s hsu hsw; rw [G.hadm s]; exact ⟨hsu, hsw⟩⟩
      let x := G.data.stateFrom ht0 htT le_rfl x₀ ja
      ∀ᵐ s ∂volume.restrict (Icc t₀ G.data.T),
        0 ≤ W₁_t s (x s) + isaacsPreHamiltonian G.data.f G.data.L s (x s) (W₁_x s (x s))
          (u s) (w₁ s))
    (h2_up : ∀ (w : ℝ → W) (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
      let ja : IsOpenLoopAdmissible G.data.admissible t₀ G.data.T (fun s ↦ (u₂ s, w s)) :=
        ⟨hu₂.1.prodMk hw.1, by
          filter_upwards [hu₂.2, hw.2] with s hsu hsw; rw [G.hadm s]; exact ⟨hsu, hsw⟩⟩
      let x := G.data.stateFrom ht0 htT le_rfl x₀ ja
      ∀ᵐ s ∂volume.restrict (Icc t₀ G.data.T),
        W₂_t s (x s) + isaacsPreHamiltonian G.data.f G.data.L s (x s) (W₂_x s (x s))
          (u₂ s) (w s) ≤ 0)
    (h2_lo : ∀ (u : ℝ → U) (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
      let ja : IsOpenLoopAdmissible G.data.admissible t₀ G.data.T (fun s ↦ (u s, w₂ s)) :=
        ⟨hu.1.prodMk hw₂.1, by
          filter_upwards [hu.2, hw₂.2] with s hsu hsw; rw [G.hadm s]; exact ⟨hsu, hsw⟩⟩
      let x := G.data.stateFrom ht0 htT le_rfl x₀ ja
      ∀ᵐ s ∂volume.restrict (Icc t₀ G.data.T),
        0 ≤ W₂_t s (x s) + isaacsPreHamiltonian G.data.f G.data.L s (x s) (W₂_x s (x s))
          (u s) (w₂ s)) :
    W₁ t₀ x₀ = W₂ t₀ x₀ := by
  have hv1 := differential_game_hji_verification_saddle G W₁ W₁_t W₁_x h1_c1 h1_deriv h1_term
    ht0 htT x₀ hu₁ hw₁ h1_up h1_lo
  have hv2 := differential_game_hji_verification_saddle G W₂ W₂_t W₂_x h2_c1 h2_deriv h2_term
    ht0 htT x₀ hu₂ hw₂ h2_up h2_lo
  have hle1 : W₁ t₀ x₀ ≤ W₂ t₀ x₀ :=
    (hv1.2.1 u₂ hu₂).trans (hv2.1 w₁ hw₁)
  have hle2 : W₂ t₀ x₀ ≤ W₁ t₀ x₀ :=
    (hv2.2.1 u₁ hu₁).trans (hv1.1 w₂ hw₂)
  exact le_antisymm hle1 hle2

end HJIVerification

/-! ### Part 2: Coupled Hamilton–Jacobi systems (`19.11`) -/

section CoupledHJ

/-- **Coupled Hamilton–Jacobi verification for `N`-player open-loop-against-fixed-`u*` Nash
equilibria (`19.11`, [yongzhou1999]).**
Let `ι` be a player set, `H` be an arbitrary complete real Hilbert space, `V i ∈ C¹([0, T] × H, ℝ)`
solve the coupled Hamilton–Jacobi inequalities with terminal costs `Φ i`, and `u*` be an admissible
joint control profile on `[t₀, T]` such that for every player `i`:
- For every admissible unilateral deviation `v` (open-loop against fixed opponent controls `u* j`,
  `j ≠ i`, rather than closed-loop state-feedback responses, generating Carathéodory trajectory
  `x'`), `0 ≤ ∂_t V_i(s, x'(s)) + ⟪∇_x V_i(s, x'(s)), f(s, x'(s), update u*(s) i (v s))⟫ + L_i(...)`
  a.e.
- Under `u*` itself (trajectory `x*`), equality holds a.e.
Then **`u*` is an exact `N`-player Nash equilibrium** with player equilibrium costs
**`V_i(t₀, x₀) = J_i(u*) ≤ J_i(update u* i v)`** for every player `i` and every admissible
unilateral deviation `v`!
Adapted from [yongzhou1999] (differs from finite-dimensional coupled HJ verification by applying
Hilbert-space `hjb_trajectory_ftc` on arbitrary complete real Hilbert spaces `H`, with deviations
taken open-loop against fixed `u*` rather than closed-loop feedback responses). -/
@[main_result, cite yongzhou1999 "Chapter 4, coupled HJ verification for Nash equilibria"
  (relation := adapted)]
theorem coupled_hj_verification_feedback_nash {ι H : Type*} {U : ι → Type*}
    [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [∀ i, MeasurableSpace (U i)]
    (D : ∀ _i : ι, BolzaControlData H (∀ j, U j))
    (hf_shared : ∀ i j : ι, (D i).f = (D j).f)
    (hT_shared : ∀ i j : ι, (D i).T = (D j).T)
    (hadm_shared : ∀ i j : ι, (D i).admissible = (D j).admissible)
    (U_set : ∀ i, Set (U i))
    (hU_prod : ∀ i t, (D i).admissible t = Set.univ.pi U_set)
    (V : ι → ℝ → H → ℝ) (V_t : ι → ℝ → H → ℝ) (V_x : ι → ℝ → H → H)
    (hV_c1 : ∀ i, ContDiff ℝ 1 (Function.uncurry (V i)))
    (hV_deriv : ∀ i, ∀ t ∈ Icc 0 (D i).T, ∀ x : H, HasJointDeriv (V i) (V_t i) (V_x i) t x)
    (hV_term : ∀ i x, V i (D i).T x = (D i).Φ x)
    (i₀ : ι) {t₀ : ℝ} (ht0 : 0 ≤ t₀) (htT : t₀ ≤ (D i₀).T) (x₀ : H)
    {u_star : ℝ → (∀ j, U j)}
    (hu_star : ∀ i, IsOpenLoopAdmissible (D i).admissible t₀ (D i).T u_star)
    (hsub : ∀ i (v : ℝ → U i) (hv : IsOpenLoopAdmissible (fun _ ↦ U_set i) t₀ (D i).T v),
      let u_dev : ℝ → (∀ j, U j) := fun s ↦ Function.update (u_star s) i (v s)
      have hdev : IsOpenLoopAdmissible (D i).admissible t₀ (D i).T u_dev := by
        refine ⟨measurable_pi_iff.mpr fun j ↦ ?_, ?_⟩
        · by_cases hji : j = i
          · subst hji; simpa only [u_dev, Function.update_self] using hv.1
          · simpa only [u_dev, Function.update_of_ne hji] using
              (show Measurable fun x ↦ u_star x j from (measurable_pi_apply j).comp (hu_star i).1)
        · filter_upwards [(hu_star i).2, hv.2] with s hsu hsv
          rw [hU_prod i s]; intro j _
          by_cases hji : j = i
          · subst hji; simpa only [u_dev, Function.update_self] using hsv
          · rw [hU_prod i s] at hsu
            simpa only [u_dev, Function.update_of_ne hji] using hsu j trivial
      let x := (D i).stateFrom ht0 (by rwa [hT_shared i i₀]) le_rfl x₀ hdev
      ∀ᵐ s ∂volume.restrict (Icc t₀ (D i).T),
        0 ≤ V_t i s (x s) + ⟪V_x i s (x s), (D i).f s (x s) (u_dev s)⟫_ℝ +
          (D i).L s (x s) (u_dev s))
    (heq_star : ∀ i,
      let x := (D i).stateFrom ht0 (by rwa [hT_shared i i₀]) le_rfl x₀ (hu_star i)
      ∀ᵐ s ∂volume.restrict (Icc t₀ (D i).T),
        V_t i s (x s) + ⟪V_x i s (x s), (D i).f s (x s) (u_star s)⟫_ℝ +
          (D i).L s (x s) (u_star s) = 0) :
    ∀ i,
      (D i).bolzaCostFrom ht0 (by rwa [hT_shared i i₀]) x₀ (hu_star i) = V i t₀ x₀ ∧
      (∀ (v : ℝ → U i) (hv : IsOpenLoopAdmissible (fun _ ↦ U_set i) t₀ (D i).T v),
        let u_dev : ℝ → (∀ j, U j) := fun s ↦ Function.update (u_star s) i (v s)
        have hdev : IsOpenLoopAdmissible (D i).admissible t₀ (D i).T u_dev := by
          refine ⟨measurable_pi_iff.mpr fun j ↦ ?_, ?_⟩
          · by_cases hji : j = i
            · subst hji; simpa only [u_dev, Function.update_self] using hv.1
            · simpa only [u_dev, Function.update_of_ne hji] using
                (show Measurable fun x ↦ u_star x j from
                  (measurable_pi_apply j).comp (hu_star i).1)
          · filter_upwards [(hu_star i).2, hv.2] with s hsu hsv
            rw [hU_prod i s]; intro j _
            by_cases hji : j = i
            · subst hji; simpa only [u_dev, Function.update_self] using hsv
            · rw [hU_prod i s] at hsu
              simpa only [u_dev, Function.update_of_ne hji] using hsu j trivial
        (D i).bolzaCostFrom ht0 (by rwa [hT_shared i i₀]) x₀ (hu_star i) ≤
          (D i).bolzaCostFrom ht0 (by rwa [hT_shared i i₀]) x₀ hdev) := by
  have _ := hf_shared; have _ := hadm_shared
  intro i
  have htTi : t₀ ≤ (D i).T := by rwa [hT_shared i i₀]
  have hval_eq : (D i).bolzaCostFrom ht0 htTi x₀ (hu_star i) = V i t₀ x₀ := by
    obtain ⟨hint_V, hftc⟩ := hjb_trajectory_ftc (D i) (V i) (V_t i) (V_x i)
      (hV_c1 i) (hV_deriv i) ht0 htTi le_rfl x₀ (hu_star i)
    have hint_L : IntervalIntegrable
        (fun s ↦ (D i).L s ((D i).stateFrom ht0 htTi le_rfl x₀ (hu_star i) s) (u_star s))
        volume t₀ (D i).T := by
      simpa only [BolzaControlData.stateFrom] using (D i).hL_int ht0 htTi le_rfl (hu_star i) x₀
    have hzero : ∫ s in t₀..(D i).T,
        (V_t i s ((D i).stateFrom ht0 htTi le_rfl x₀ (hu_star i) s) +
          ⟪V_x i s ((D i).stateFrom ht0 htTi le_rfl x₀ (hu_star i) s),
            (D i).f s ((D i).stateFrom ht0 htTi le_rfl x₀ (hu_star i) s) (u_star s)⟫_ℝ +
          (D i).L s ((D i).stateFrom ht0 htTi le_rfl x₀ (hu_star i) s) (u_star s)) = 0 := by
      rw [intervalIntegral.integral_of_le htTi, ← integral_Icc_eq_integral_Ioc]
      exact integral_eq_zero_of_ae (by filter_upwards [heq_star i] with s hs; exact hs)
    have hlin := intervalIntegral.integral_add hint_V hint_L
    have hterm_eq := hV_term i ((D i).stateFrom ht0 htTi le_rfl x₀ (hu_star i) (D i).T)
    unfold BolzaControlData.bolzaCostFrom bolzaCost
    linarith
  refine ⟨hval_eq, fun v hv ↦ ?_⟩
  rw [hval_eq]
  let u_dev : ℝ → (∀ j, U j) := fun s ↦ Function.update (u_star s) i (v s)
  have hdev : IsOpenLoopAdmissible (D i).admissible t₀ (D i).T u_dev := by
    refine ⟨measurable_pi_iff.mpr fun j ↦ ?_, ?_⟩
    · by_cases hji : j = i
      · subst hji; simpa only [u_dev, Function.update_self] using hv.1
      · simpa only [u_dev, Function.update_of_ne hji] using
          (show Measurable fun x ↦ u_star x j from (measurable_pi_apply j).comp (hu_star i).1)
    · filter_upwards [(hu_star i).2, hv.2] with s hsu hsv
      rw [hU_prod i s]; intro j _
      by_cases hji : j = i
      · subst hji; simpa only [u_dev, Function.update_self] using hsv
      · rw [hU_prod i s] at hsu; simpa only [u_dev, Function.update_of_ne hji] using hsu j trivial
  obtain ⟨hint_V, hftc⟩ := hjb_trajectory_ftc (D i) (V i) (V_t i) (V_x i)
    (hV_c1 i) (hV_deriv i) ht0 htTi le_rfl x₀ hdev
  have hint_L : IntervalIntegrable
      (fun s ↦ (D i).L s ((D i).stateFrom ht0 htTi le_rfl x₀ hdev s) (u_dev s))
      volume t₀ (D i).T := by
    simpa only [BolzaControlData.stateFrom] using (D i).hL_int ht0 htTi le_rfl hdev x₀
  have hsum_int : IntegrableOn (fun s ↦
      V_t i s ((D i).stateFrom ht0 htTi le_rfl x₀ hdev s) +
        ⟪V_x i s ((D i).stateFrom ht0 htTi le_rfl x₀ hdev s),
          (D i).f s ((D i).stateFrom ht0 htTi le_rfl x₀ hdev s) (u_dev s)⟫_ℝ +
        (D i).L s ((D i).stateFrom ht0 htTi le_rfl x₀ hdev s) (u_dev s)) (Icc t₀ (D i).T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htTi).mp (hint_V.add hint_L)
  have hnn : 0 ≤ ∫ s in t₀..(D i).T,
      (V_t i s ((D i).stateFrom ht0 htTi le_rfl x₀ hdev s) +
        ⟪V_x i s ((D i).stateFrom ht0 htTi le_rfl x₀ hdev s),
          (D i).f s ((D i).stateFrom ht0 htTi le_rfl x₀ hdev s) (u_dev s)⟫_ℝ +
        (D i).L s ((D i).stateFrom ht0 htTi le_rfl x₀ hdev s) (u_dev s)) := by
    rw [intervalIntegral.integral_of_le htTi, ← integral_Icc_eq_integral_Ioc]
    simpa using integral_mono_ae (integrable_zero _ _ _) hsum_int
      (by filter_upwards [hsub i v hv] with s hs; exact hs)
  have hlin := intervalIntegral.integral_add hint_V hint_L
  have hterm_eq := hV_term i ((D i).stateFrom ht0 htTi le_rfl x₀ hdev (D i).T)
  unfold BolzaControlData.bolzaCostFrom bolzaCost
  linarith

/-- **Reduction of the 2-player zero-sum coupled HJ system to the scalar Isaacs HJI equation
(`19.11`, [yongzhou1999]).**
On an arbitrary real inner product space `H`, for running cost `L`, terminal cost `Φ`, and
potential pair `(V₁, V₂) = (W_fn, -W_fn)`, the coupled HJ saddle equations for player 1 minimizing
`L` and player 2 minimizing `-L` hold at `(u*, w*) ∈ U_set ×ˢ W_set` **if and only if** `W_fn`
satisfies the scalar Isaacs HJI equation `W_t + H⁻ = W_t + H⁺ = 0` with `(u*, w*)` attaining the
pointwise pre-Hamiltonian saddle point (and `V₁(T) = Φ`, `V₂(T) = -Φ`).
Adapted from [yongzhou1999] (differs from Euclidean 2-player examples by proving the exact
bidirectional equivalence with the Isaacs condition on arbitrary real inner product spaces `H`). -/
@[main_result, cite yongzhou1999 "Chapter 4, zero-sum coupled HJ reduction to Isaacs HJI"
  (relation := adapted)]
theorem coupled_hj_two_player_zerosum_reduces_to_hji {H U W : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : ℝ → H → U × W → H) (L : ℝ → H → U × W → ℝ) (Φ : H → ℝ)
    (U_set : Set U) (W_set : Set W)
    (W_fn W_t : ℝ → H → ℝ) (W_x : ℝ → H → H)
    (t : ℝ) (x : H) (u₀ : U) (w₀ : W) (hu₀ : u₀ ∈ U_set) (hw₀ : w₀ ∈ W_set)
    (hbb : ∀ w ∈ W_set, BddBelow ((fun u ↦ isaacsPreHamiltonian f L t x (W_x t x) u w) '' U_set))
    (hba : ∀ u ∈ U_set, BddAbove ((fun w ↦ isaacsPreHamiltonian f L t x (W_x t x) u w) '' W_set)) :
    ((W_t t x + isaacsPreHamiltonian f L t x (W_x t x) u₀ w₀ = 0 ∧
      ∀ u ∈ U_set,
        0 ≤ W_t t x + isaacsPreHamiltonian f L t x (W_x t x) u w₀) ∧
     ((-W_t t x + ⟪-W_x t x, f t x (u₀, w₀)⟫_ℝ + (-L t x (u₀, w₀)) = 0) ∧
      ∀ w ∈ W_set,
        0 ≤ -W_t t x + ⟪-W_x t x, f t x (u₀, w)⟫_ℝ + (-L t x (u₀, w))) ∧
     (W_fn t x = Φ x ∧ -W_fn t x = -Φ x)) ↔
    (SatisfiesIsaacsCondition f L U_set W_set t x (W_x t x) ∧
      W_t t x + isaacsLowerHamiltonian f L U_set W_set t x (W_x t x) = 0 ∧
      W_t t x + isaacsUpperHamiltonian f L U_set W_set t x (W_x t x) = 0 ∧
      W_t t x + isaacsPreHamiltonian f L t x (W_x t x) u₀ w₀ = 0 ∧
      (∀ u ∈ U_set,
        isaacsPreHamiltonian f L t x (W_x t x) u₀ w₀ ≤
          isaacsPreHamiltonian f L t x (W_x t x) u w₀) ∧
      (∀ w ∈ W_set,
        isaacsPreHamiltonian f L t x (W_x t x) u₀ w ≤
          isaacsPreHamiltonian f L t x (W_x t x) u₀ w₀) ∧
      W_fn t x = Φ x) := by
  have hneg (u : U) (w : W) :
      -W_t t x + ⟪-W_x t x, f t x (u, w)⟫_ℝ + (-L t x (u, w)) =
        -(W_t t x + isaacsPreHamiltonian f L t x (W_x t x) u w) := by
    simp only [isaacsPreHamiltonian, inner_neg_left]; ring
  constructor
  · rintro ⟨⟨heq1, hmin1⟩, ⟨_, hmin2⟩, ⟨hterm, _⟩⟩
    have hmin : ∀ u ∈ U_set,
        isaacsPreHamiltonian f L t x (W_x t x) u₀ w₀ ≤
          isaacsPreHamiltonian f L t x (W_x t x) u w₀ := fun u hu ↦ by
      linarith [hmin1 u hu, heq1]
    have hmax : ∀ w ∈ W_set,
        isaacsPreHamiltonian f L t x (W_x t x) u₀ w ≤
          isaacsPreHamiltonian f L t x (W_x t x) u₀ w₀ := fun w hw ↦ by
      have := hmin2 w hw; rw [hneg u₀ w] at this; linarith
    obtain ⟨hisaacs, hval⟩ := (isaacs_hamiltonian_weak_duality_and_saddle f L U_set W_set t x
      (W_x t x) ⟨u₀, hu₀⟩ ⟨w₀, hw₀⟩).2 u₀ hu₀ w₀ hw₀ hmax hmin hbb hba
    exact ⟨hisaacs, by linarith, by rw [← hisaacs]; linarith, heq1, hmin, hmax, hterm⟩
  · rintro ⟨_, _, _, heq1, hmin, hmax, hterm⟩
    refine ⟨⟨heq1, fun u hu ↦ by linarith [hmin u hu]⟩,
      ⟨by rw [hneg u₀ w₀]; linarith, fun w hw ↦ by rw [hneg u₀ w]; linarith [hmax w hw]⟩,
      ⟨hterm, by linarith⟩⟩

end CoupledHJ

/-! ### Part 3: Multi-player differential game maximum principles (`19.12`) -/

section DifferentialGamePMP

/-- Single-player induced Carathéodory control system obtained by fixing opponents' open-loop
controls `u_star` for all `j ≠ i`. -/
def playerInducedSystem {ι H : Type*} {U : ι → Type*}
    [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [∀ i, MeasurableSpace (U i)]
    (f : ℝ → H → (∀ j, U j) → H) (a b : ℝ) (k g : ℝ → ℝ)
    (U_set : ∀ i, Set (U i)) (u_star : ℝ → (∀ j, U j)) (i : ι)
    (hab : a ≤ b) (hk_int : IntegrableOn k (Icc a b))
    (hk_nn : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t)
    (hg_int : IntegrableOn g (Icc a b))
    (hstar_adm : IsOpenLoopAdmissible (fun _ ↦ Set.univ.pi U_set) a b u_star)
    (hf_meas : ∀ x {u}, IsOpenLoopAdmissible (fun _ ↦ Set.univ.pi U_set) a b u →
      AEStronglyMeasurable (fun t ↦ f t x (u t)) (volume.restrict (Icc a b)))
    (hf_bound : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ u ∈ Set.univ.pi U_set, ‖f t 0 u‖ ≤ g t)
    (hf_lip : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ u ∈ Set.univ.pi U_set, ∀ x y,
      ‖f t x u - f t y u‖ ≤ k t * ‖x - y‖) :
    ControlledCaratheodorySystem H (U i) where
  f t x v := f t x (Function.update (u_star t) i v)
  a := a
  b := b
  k := k
  g := g
  admissible _ := U_set i
  hab := hab
  hk_int := hk_int
  hk_nn := hk_nn
  hg_int := hg_int
  hf_meas x {v} hv := by
    refine hf_meas x ⟨measurable_pi_iff.mpr fun j ↦ ?_, ?_⟩
    · by_cases hji : j = i
      · subst hji; simpa only [Function.update_self] using hv.1
      · simpa only [Function.update_of_ne hji] using
          (show Measurable fun t ↦ u_star t j from (measurable_pi_apply j).comp hstar_adm.1)
    · filter_upwards [hstar_adm.2, hv.2] with t htu htv j _
      by_cases hji : j = i
      · subst hji; simpa only [Function.update_self] using htv
      · simpa only [Function.update_of_ne hji] using htu j trivial
  hf_bound := by
    filter_upwards [hstar_adm.2, hf_bound] with t htu hb v hv
    refine hb _ fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simpa only [Function.update_self] using hv
    · simpa only [Function.update_of_ne hji] using htu j trivial
  hf_lip := by
    filter_upwards [hstar_adm.2, hf_lip] with t htu hl v hv x y
    refine hl _ (fun j _ ↦ ?_) x y
    by_cases hji : j = i
    · subst hji; simpa only [Function.update_self] using hv
    · simpa only [Function.update_of_ne hji] using htu j trivial

/-- Coupled `N`-player Carathéodory differential game data on a real inner product space `H` with
shared dynamics `f(t, x, u)` and product admissible control constraints `∏ i, uSet i`. -/
structure CoupledDiffGame (ι H : Type*) (U : ι → Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [∀ i, MeasurableSpace (U i)] where
  /-- Shared controlled vector field `(t, x, u) ↦ f t x u`. -/
  f : ℝ → H → (∀ j, U j) → H
  /-- Initial time. -/
  a : ℝ
  /-- Terminal time. -/
  b : ℝ
  /-- Carathéodory spatial Lipschitz weight on `[a, b]`. -/
  k : ℝ → ℝ
  /-- Carathéodory zero-state growth bound on `[a, b]`. -/
  g : ℝ → ℝ
  /-- Per-player admissible control value set. -/
  uSet : ∀ i, Set (U i)
  /-- Nonempty horizon `a ≤ b`. -/
  hab : a ≤ b
  /-- Integrability of the Lipschitz weight `k`. -/
  hkInt : IntegrableOn k (Icc a b)
  /-- Nonnegativity of `k` a.e. -/
  hkNonneg : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t
  /-- Integrability of the zero-state bound `g`. -/
  hgInt : IntegrableOn g (Icc a b)
  /-- Measurability in time for every admissible joint control. -/
  hfMeas : ∀ x {u}, IsOpenLoopAdmissible (fun _ ↦ Set.univ.pi uSet) a b u →
    AEStronglyMeasurable (fun t ↦ f t x (u t)) (volume.restrict (Icc a b))
  /-- Uniform growth bound at `x = 0`. -/
  hfBound : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ u ∈ Set.univ.pi uSet, ‖f t 0 u‖ ≤ g t
  /-- Uniform spatial Lipschitz bound. -/
  hfLip : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ u ∈ Set.univ.pi uSet, ∀ x y,
    ‖f t x u - f t y u‖ ≤ k t * ‖x - y‖

/-- Player `i`'s induced single-player Carathéodory system inside a `CoupledDiffGame`, obtained
by fixing opponents' controls to `u_star j` (`j ≠ i`) via `playerInducedSystem`. -/
def CoupledDiffGame.inducedSystem {ι H : Type*} {U : ι → Type*}
    [DecidableEq ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [∀ i, MeasurableSpace (U i)]
    (G : CoupledDiffGame ι H U) (u_star : ℝ → (∀ j, U j))
    (hstar : IsOpenLoopAdmissible (fun _ ↦ Set.univ.pi G.uSet) G.a G.b u_star) (i : ι) :
    ControlledCaratheodorySystem H (U i) :=
  playerInducedSystem G.f G.a G.b G.k G.g G.uSet u_star i
    G.hab G.hkInt G.hkNonneg G.hgInt hstar G.hfMeas G.hfBound G.hfLip

/-- Player `i`'s induced open-loop coordinate control from a joint profile `u_star`. -/
theorem CoupledDiffGame.coordAdm {ι H : Type*} {U : ι → Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [∀ i, MeasurableSpace (U i)]
    (G : CoupledDiffGame ι H U) {u_star : ℝ → (∀ j, U j)}
    (hstar : IsOpenLoopAdmissible (fun _ ↦ Set.univ.pi G.uSet) G.a G.b u_star) (i : ι) :
    IsOpenLoopAdmissible (fun _ ↦ G.uSet i) G.a G.b (fun t ↦ u_star t i) :=
  ⟨show Measurable fun t ↦ u_star t i from (measurable_pi_apply i).comp hstar.1, by
    filter_upwards [hstar.2] with t ht
    exact ht i trivial⟩

/-- **Multi-player open-loop Pontryagin Maximum Principle (necessary conditions) (`19.12`,
[yongzhou1999]).**
Let `u*` be an open-loop Nash equilibrium of a **coupled** `N`-player differential game
`G : CoupledDiffGame ι H U` with shared dynamics `G.f`, initial state `x₀ : H`, player-specific
running costs `L : ι → ℝ → H → (∀ j, U j) → ℝ`, terminal costs `Φ : ι → H → ℝ`, and coupled
player-specific adjoint costates `p i` solving `ṗ_i = -A*(t) p_i - ∇_x L_i(t, x*, u*)`,
`p_i(T) = -∇_x Φ_i(x*(T))` on an arbitrary complete real Hilbert space `H`. Internally constructing
each player's induced single-player Carathéodory system `G.inducedSystem` (via
`playerInducedSystem`) and invoking `pontryagin_maximum_principle_ae`, for **every player `i`** and
almost every `t ∈ [G.a, G.b]`, `u*_i(t)` simultaneously maximizes player `i`'s coupled Hamiltonian
over unilateral deviations:
`⟪p_i(t), G.f(t, x*(t), update u*(t) i v)⟫ - L_i(t, x*(t), update u*(t) i v) ≤`
`⟪p_i(t), G.f(t, x*(t), u*(t))⟫ - L_i(t, x*(t), u*(t))` for all `v ∈ G.uSet i`.
Adapted from [yongzhou1999] (differs from finite-dimensional multi-player PMP formulations by
composing `pontryagin_maximum_principle_ae` via `playerInducedSystem` on arbitrary complete real
Hilbert spaces `H`). -/
@[main_result, cite yongzhou1999 "Chapter 3, multi-player differential game maximum principle"
  (relation := adapted)]
theorem differential_game_open_loop_pmp_necessary {ι H : Type*} {U : ι → Type*}
    [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [∀ i, TopologicalSpace (U i)] [∀ i, SecondCountableTopology (U i)]
    [∀ i, MeasurableSpace (U i)]
    (G : CoupledDiffGame ι H U)
    (x₀ : H) (L : ι → ℝ → H → (∀ j, U j) → ℝ) (Φ : ι → H → ℝ)
    (u_star : ℝ → (∀ j, U j))
    (hstar : IsOpenLoopAdmissible (fun _ ↦ Set.univ.pi G.uSet) G.a G.b u_star)
    (hnash : ∀ i {w : ℝ → U i} (hw : IsOpenLoopAdmissible (fun _ ↦ G.uSet i) G.a G.b w),
      bolzaCost (L i) (Φ i) G.a G.b
        ((G.inducedSystem u_star hstar i).state x₀ (G.coordAdm hstar i)) u_star ≤
      bolzaCost (L i) (Φ i) G.a G.b
        ((G.inducedSystem u_star hstar i).state x₀ hw)
        (fun t ↦ Function.update (u_star t) i (w t)))
    (gradΦ : ι → H)
    (hΦ_deriv : ∀ i, HasFDerivAt (Φ i) (innerSL ℝ (gradΦ i))
      ((G.inducedSystem u_star hstar i).state x₀ (G.coordAdm hstar i) G.b))
    (A : ι → ℝ → H →L[ℝ] H)
    (hA : ∀ i, AEStronglyMeasurable (A i) (volume.restrict (Icc G.a G.b)))
    (hAnorm : ∀ i, IntegrableOn (fun t ↦ ‖A i t‖) (Icc G.a G.b))
    (hf_taylor : ∀ i, ∀ η > 0, ∃ δ > 0, ∀ᵐ s ∂volume.restrict (Icc G.a G.b), ∀ y,
      let x := (G.inducedSystem u_star hstar i).state x₀ (G.coordAdm hstar i)
      ‖y - x s‖ ≤ δ → ‖G.f s y (u_star s) - G.f s (x s) (u_star s) - A i s (y - x s)‖ ≤
        η * ‖y - x s‖)
    (gradL : ι → ℝ → H)
    (hgradL : ∀ i, IntegrableOn (gradL i) (Icc G.a G.b))
    (hL_taylor : ∀ i, ∀ η > 0, ∃ δ > 0, ∀ᵐ s ∂volume.restrict (Icc G.a G.b), ∀ y,
      let x := (G.inducedSystem u_star hstar i).state x₀ (G.coordAdm hstar i)
      ‖y - x s‖ ≤ δ →
        |L i s y (u_star s) - L i s (x s) (u_star s) - ⟪gradL i s, y - x s⟫_ℝ| ≤
          η * ‖y - x s‖)
    (hL_meas : ∀ i, ∀ {y : ℝ → H} {w : ℝ → U i}, ContinuousOn y (Icc G.a G.b) →
      IsOpenLoopAdmissible (fun _ ↦ G.uSet i) G.a G.b w →
      AEStronglyMeasurable (fun s ↦ L i s (y s) (Function.update (u_star s) i (w s)))
        (volume.restrict (Icc G.a G.b)))
    (hLu_int : ∀ i,
      IntegrableOn (fun s ↦ L i s
        ((G.inducedSystem u_star hstar i).state x₀ (G.coordAdm hstar i) s) (u_star s))
        (Icc G.a G.b))
    (hLv_int : ∀ i, ∀ v ∈ G.uSet i,
      IntegrableOn (fun s ↦ L i s
        ((G.inducedSystem u_star hstar i).state x₀ (G.coordAdm hstar i) s)
        (Function.update (u_star s) i v)) (Icc G.a G.b))
    (hL_lip : ∀ i, ∀ v ∈ G.uSet i, ∃ k_L : ℝ → ℝ,
      IntegrableOn k_L (Icc G.a G.b) ∧
      (∀ᵐ s ∂volume.restrict (Icc G.a G.b), 0 ≤ k_L s) ∧
      (∀ᵐ s ∂volume.restrict (Icc G.a G.b), ∀ y,
        let x := (G.inducedSystem u_star hstar i).state x₀ (G.coordAdm hstar i)
        |L i s y (Function.update (u_star s) i v) -
          L i s (x s) (Function.update (u_star s) i v)| ≤ k_L s * ‖y - x s‖))
    (hf_cont : ∀ i, ∀ᵐ t ∂volume.restrict (Icc G.a G.b),
      ContinuousOn (fun v ↦ G.f t
        ((G.inducedSystem u_star hstar i).state x₀ (G.coordAdm hstar i) t)
        (Function.update (u_star t) i v)) (G.uSet i))
    (hL_cont : ∀ i, ∀ᵐ t ∂volume.restrict (Icc G.a G.b),
      ContinuousOn (fun v ↦ L i t
        ((G.inducedSystem u_star hstar i).state x₀ (G.coordAdm hstar i) t)
        (Function.update (u_star t) i v)) (G.uSet i))
    (p : ι → ℝ → H)
    (hp : ∀ i, IsAdjointCostate (A i) (gradL i) (-gradΦ i) G.a G.b (p i)) :
    ∀ i, ∀ᵐ t ∂volume.restrict (Icc G.a G.b), ∀ v ∈ G.uSet i,
      let x := (G.inducedSystem u_star hstar i).state x₀ (G.coordAdm hstar i)
      ⟪p i t, G.f t (x t) (Function.update (u_star t) i v)⟫_ℝ -
        L i t (x t) (Function.update (u_star t) i v) ≤
      ⟪p i t, G.f t (x t) (u_star t)⟫_ℝ - L i t (x t) (u_star t) := by
  intro i
  let S := G.inducedSystem u_star hstar i
  let L_i : ℝ → H → U i → ℝ := fun t y v ↦ L i t y (Function.update (u_star t) i v)
  have hu := G.coordAdm hstar i
  have hopt : ∀ {w : ℝ → U i} (hw : IsOpenLoopAdmissible S.admissible S.a S.b w),
      bolzaCost L_i (Φ i) S.a S.b (S.state x₀ hu) (fun t ↦ u_star t i) ≤
        bolzaCost L_i (Φ i) S.a S.b (S.state x₀ hw) w := by
    intro w hw
    have h1 : bolzaCost L_i (Φ i) S.a S.b (S.state x₀ hu) (fun t ↦ u_star t i) =
        bolzaCost (L i) (Φ i) G.a G.b (S.state x₀ hu) u_star := by
      simp only [bolzaCost, L_i, S, CoupledDiffGame.inducedSystem, playerInducedSystem,
        Function.update_eq_self]
    rw [h1]
    exact hnash i hw
  have hpmp := pontryagin_maximum_principle_ae S x₀ L_i (Φ i) (G.uSet i)
    (fun _ hv _ _ ↦ hv) hu hopt (gradΦ i) (hΦ_deriv i) (hA i) (hAnorm i)
    (by simpa only [S, CoupledDiffGame.inducedSystem, playerInducedSystem,
          Function.update_eq_self] using hf_taylor i)
    (gradL := gradL i) (hgradL i)
    (by simpa only [L_i, S, CoupledDiffGame.inducedSystem, playerInducedSystem,
          Function.update_eq_self] using hL_taylor i)
    (hL_meas i)
    (by simpa only [L_i, S, CoupledDiffGame.inducedSystem, playerInducedSystem,
          Function.update_eq_self] using hLu_int i)
    (hLv_int i) (hL_lip i) (hf_cont i) (hL_cont i) (hp i)
  filter_upwards [hpmp] with t ht v hv
  simpa only [pontryaginHamiltonian, L_i, S, CoupledDiffGame.inducedSystem, playerInducedSystem,
    Function.update_eq_self] using ht v hv

/-- **Multi-player Mangasarian sufficient Maximum Principle for open-loop Nash equilibria
(`19.12`, [yongzhou1999]).**
On an arbitrary complete real Hilbert space `H` and convex constraint sets `X_set, G.uSet i`, for a
**coupled** `N`-player differential game `G : CoupledDiffGame ι H U` with shared initial state
`x₀`, player-specific running costs `L i` and convex terminal costs `Φ i`, and joint profile
`u_star`: internally constructing each player's induced single-player system `G.inducedSystem`
(via `playerInducedSystem`) and invoking `mangasarian_sufficient_optimality`, if each player `i`
admits an adjoint costate `p i` with jointly concave Hamiltonian in `(x, v)` and a.e. unilateral
Hamiltonian maximization over `G.uSet i`, then `u_star` is an exact **global `N`-player open-loop
Nash equilibrium**!
Adapted from [yongzhou1999] (differs from finite-dimensional Nash sufficiency proofs by composing
`mangasarian_sufficient_optimality` via `playerInducedSystem` on arbitrary complete real Hilbert
spaces `H`). -/
@[main_result, cite yongzhou1999 "Chapter 3, sufficient maximum principle for Nash equilibria"
  (relation := adapted)]
theorem differential_game_pmp_sufficient_nash {ι H : Type*} {U : ι → Type*}
    [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, NormedSpace ℝ (U i)] [∀ i, MeasurableSpace (U i)]
    (G : CoupledDiffGame ι H U)
    (x₀ : H) (L : ι → ℝ → H → (∀ j, U j) → ℝ) (Φ : ι → H → ℝ)
    (X_set : Set H) (hU_conv : ∀ i, Convex ℝ (G.uSet i))
    (u_star : ℝ → (∀ j, U j))
    (hstar : IsOpenLoopAdmissible (fun _ ↦ Set.univ.pi G.uSet) G.a G.b u_star)
    (hx_in : ∀ i, ∀ t ∈ Icc G.a G.b,
      (G.inducedSystem u_star hstar i).state x₀ (G.coordAdm hstar i) t ∈ X_set)
    (gradΦ : ι → H) (hΦ_conv : ∀ i, ConvexOn ℝ X_set (Φ i))
    (hΦ_deriv : ∀ i, HasFDerivAt (Φ i) (innerSL ℝ (gradΦ i))
      ((G.inducedSystem u_star hstar i).state x₀ (G.coordAdm hstar i) G.b))
    (A : ι → ℝ → H →L[ℝ] H)
    (hA : ∀ i, AEStronglyMeasurable (A i) (volume.restrict (Icc G.a G.b)))
    (hAnorm : ∀ i, IntegrableOn (fun t ↦ ‖A i t‖) (Icc G.a G.b))
    (gradL : ι → ℝ → H) (hgradL : ∀ i, IntegrableOn (gradL i) (Icc G.a G.b))
    (p : ι → ℝ → H)
    (hp : ∀ i, IsAdjointCostate (A i) (gradL i) (-gradΦ i) G.a G.b (p i))
    (hLu_int : ∀ i,
      IntegrableOn (fun s ↦ L i s
        ((G.inducedSystem u_star hstar i).state x₀ (G.coordAdm hstar i) s) (u_star s))
        (Icc G.a G.b))
    (hH_conc : ∀ i, ∀ᵐ t ∂volume.restrict (Icc G.a G.b),
      ConcaveOn ℝ (X_set ×ˢ G.uSet i)
        (fun q : H × U i ↦
          ⟪p i t, G.f t q.1 (Function.update (u_star t) i q.2)⟫_ℝ -
            L i t q.1 (Function.update (u_star t) i q.2)))
    (hH_deriv : ∀ i, ∀ᵐ t ∂volume.restrict (Icc G.a G.b), ∃ D : (H × U i) →L[ℝ] ℝ,
      let x := (G.inducedSystem u_star hstar i).state x₀ (G.coordAdm hstar i)
      HasFDerivAt
        (fun q : H × U i ↦
          ⟪p i t, G.f t q.1 (Function.update (u_star t) i q.2)⟫_ℝ -
            L i t q.1 (Function.update (u_star t) i q.2))
        D (x t, u_star t i) ∧
      D.comp (ContinuousLinearMap.inl ℝ H (U i)) =
        innerSL ℝ ((A i t).adjoint (p i t) - gradL i t))
    (hH_max : ∀ i, ∀ᵐ t ∂volume.restrict (Icc G.a G.b), ∀ v ∈ G.uSet i,
      let x := (G.inducedSystem u_star hstar i).state x₀ (G.coordAdm hstar i)
      ⟪p i t, G.f t (x t) (Function.update (u_star t) i v)⟫_ℝ -
        L i t (x t) (Function.update (u_star t) i v) ≤
      ⟪p i t, G.f t (x t) (u_star t)⟫_ℝ - L i t (x t) (u_star t)) :
    ∀ i {w : ℝ → U i} (hw : IsOpenLoopAdmissible (fun _ ↦ G.uSet i) G.a G.b w),
      (∀ t ∈ Icc G.a G.b, (G.inducedSystem u_star hstar i).state x₀ hw t ∈ X_set) →
      IntegrableOn (fun s ↦ L i s ((G.inducedSystem u_star hstar i).state x₀ hw s)
        (Function.update (u_star s) i (w s))) (Icc G.a G.b) →
      bolzaCost (L i) (Φ i) G.a G.b
        ((G.inducedSystem u_star hstar i).state x₀ (G.coordAdm hstar i)) u_star ≤
      bolzaCost (L i) (Φ i) G.a G.b
        ((G.inducedSystem u_star hstar i).state x₀ hw)
        (fun t ↦ Function.update (u_star t) i (w t)) := by
  intro i w hw hy hLw
  let S := G.inducedSystem u_star hstar i
  let L_i : ℝ → H → U i → ℝ := fun t y v ↦ L i t y (Function.update (u_star t) i v)
  have hu := G.coordAdm hstar i
  have hres := mangasarian_sufficient_optimality S x₀ L_i (Φ i) X_set (G.uSet i) (hU_conv i)
    hu (hx_in i) hu.2 (gradΦ i) (hΦ_conv i) (hΦ_deriv i) (hA i) (hAnorm i) (hgradL i) (hp i)
    (by simpa only [L_i, S, CoupledDiffGame.inducedSystem, playerInducedSystem,
          Function.update_eq_self] using hLu_int i)
    (by simpa only [pontryaginHamiltonian, L_i, S, CoupledDiffGame.inducedSystem,
          playerInducedSystem] using hH_conc i)
    (by simpa only [pontryaginHamiltonian, L_i, S, CoupledDiffGame.inducedSystem,
          playerInducedSystem] using hH_deriv i)
    (by simpa only [pontryaginHamiltonian, L_i, S, CoupledDiffGame.inducedSystem,
          playerInducedSystem, Function.update_eq_self] using hH_max i)
    hw hy hw.2 hLw
  simpa only [bolzaCost, L_i, S, CoupledDiffGame.inducedSystem, playerInducedSystem,
    Function.update_eq_self] using hres

end DifferentialGamePMP

end OptimizationDynamics.DifferentialGame
