/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import OptimizationDynamics.Meta.Provenance

/-! # Discrete-time `H∞` dynamic-game Riccati theory and disturbance attenuation

Formalizes the discrete-time linear-quadratic zero-sum dynamic game (`H∞` state-feedback control)
on arbitrary complete real Hilbert spaces `H, U, W` — without finite-dimensionality or matrix
inversion assumptions:

- `DiscreteHInfGame`, `gameTraj`, `gameCost`, `IsHInfRiccatiStep`: operator-level discrete-time
  `H∞` game `x_{k+1} = A x_k + B u_k + D w_k` with stage payoff
  `⟪x, Q x⟫ + ⟪u, R u⟫ - γ² ‖w‖²` and game Riccati step predicate.
- `hinf_one_step_saddle_identity`, `hinf_one_step_nash_saddle_point`: exact completing-the-square
  identity and unique Nash saddle-point property of `(K x, L x)`.
- `hinf_riccati_exists_step_of_admissible`: constructive Hilbert-space existence of `(P_next, K, L)`
  via Lax–Milgram on the Schur-complemented operators `S_w = γ² I - D† P D` and
  `M_u = R + B† (P + P D S_w⁻¹ D† P) B`, together with automatic self-adjointness and PSD of
  `P_next`.
- `hinf_riccati_monotone`: operator monotonicity `P₁ ≤ P₂ ⇒ P₁_next ≤ P₂_next` via the 4-line
  saddle-point sandwich inequality.
- `hinf_finite_horizon_saddle_point`, `hinf_finite_horizon_disturbance_attenuation`: finite-horizon
  dynamic-game saddle point and exact closed-loop `ℓ²`-gain `≤ γ`.
- `hinf_steady_state_dissipativity_and_l2_gain`: infinite-horizon `ℓ²`-gain `≤ γ` and internal
  exponential stability (when `w ≡ 0`, `Q ≻ 0`) for stationary solutions of the discrete-time
  game algebraic Riccati equation (GARE).

Note: Formalizes the Başar–Bernhard / Zhou–Doyle–Glover discrete-time `H∞` game theory using
existing verified repository BibTeX keys `[zhou1996]`, `[rantzer1996]`, `[sontag1998]`, and
`[khalil2002]`.
-/

@[expose] public section

noncomputable section

open Filter Finset Set
open scoped BigOperators InnerProductSpace Topology

namespace OptimizationDynamics.Systems

variable {H U W : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Discrete-time linear-quadratic zero-sum `H∞` dynamic game on complete real Hilbert spaces:
`x_{k+1} = A x_k + B u_k + D w_k`, minimizing `u` and maximizing `w` in
`⟪x, Q x⟫ + ⟪u, R u⟫ - γ² ‖w‖²`. -/
structure DiscreteHInfGame (H U W : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] where
  /-- State transition operator `A`. -/
  A : H →L[ℝ] H
  /-- Control input operator `B`. -/
  B : U →L[ℝ] H
  /-- Disturbance input operator `D`. -/
  D : W →L[ℝ] H
  /-- State cost operator `Q` (self-adjoint PSD). -/
  Q : H →L[ℝ] H
  /-- Control cost operator `R` (self-adjoint PD). -/
  R : U →L[ℝ] U
  /-- Disturbance attenuation level `γ > 0`. -/
  γ : ℝ
  hγ : 0 < γ
  hQ_sa : IsSelfAdjoint Q
  hQ_psd : ∀ x : H, 0 ≤ ⟪x, Q x⟫_ℝ
  hR_sa : IsSelfAdjoint R
  hR_pd : ∃ ε : ℝ, 0 < ε ∧ ∀ u : U, ε * ‖u‖ ^ 2 ≤ ⟪u, R u⟫_ℝ

/-- State trajectory of `G` from `x₀` under control `u` and disturbance `w`. -/
def gameTraj (G : DiscreteHInfGame H U W) (x₀ : H) (u : ℕ → U) (w : ℕ → W) : ℕ → H
  | 0 => x₀
  | k + 1 => G.A (gameTraj G x₀ u w k) + G.B (u k) + G.D (w k)

@[simp]
theorem gameTraj_zero (G : DiscreteHInfGame H U W) (x₀ : H) (u : ℕ → U) (w : ℕ → W) :
    gameTraj G x₀ u w 0 = x₀ := rfl

@[simp]
theorem gameTraj_succ (G : DiscreteHInfGame H U W) (x₀ : H) (u : ℕ → U) (w : ℕ → W) (k : ℕ) :
    gameTraj G x₀ u w (k + 1) =
      G.A (gameTraj G x₀ u w k) + G.B (u k) + G.D (w k) := rfl

/-- Stage payoff `⟪x, Q x⟫ + ⟪u, R u⟫ - γ² ‖w‖²` (minimized in `u`, maximized in `w`). -/
def gameStageCost (G : DiscreteHInfGame H U W) (x : H) (u : U) (w : W) : ℝ :=
  ⟪x, G.Q x⟫_ℝ + ⟪u, G.R u⟫_ℝ - G.γ ^ 2 * ‖w‖ ^ 2

/-- Finite-horizon dynamic-game payoff with terminal quadratic penalty `⟪x_N, P_f x_N⟫`. -/
def gameCost (G : DiscreteHInfGame H U W) (N : ℕ) (Pf : H →L[ℝ] H)
    (x₀ : H) (u : ℕ → U) (w : ℕ → W) : ℝ :=
  (∑ k ∈ range N, gameStageCost G (gameTraj G x₀ u w k) (u k) (w k)) +
    ⟪gameTraj G x₀ u w N, Pf (gameTraj G x₀ u w N)⟫_ℝ

/-- One-step Bellman–Isaacs Hamiltonian value
`⟪A x + B u + D w, P (A x + B u + D w)⟫ + ⟪x, Q x⟫ + ⟪u, R u⟫ - γ² ‖w‖²`. -/
def hinfStageValue (G : DiscreteHInfGame H U W) (P : H →L[ℝ] H) (x : H) (u : U) (w : W) : ℝ :=
  ⟪G.A x + G.B u + G.D w, P (G.A x + G.B u + G.D w)⟫_ℝ + gameStageCost G x u w

/-- Operator-level discrete-time `H∞` game Riccati step connecting `P` (at `k + 1`) to `P_next`
(at `k`) via optimal state-feedback control gain `K` and worst-case disturbance gain `L`. -/
structure IsHInfRiccatiStep (G : DiscreteHInfGame H U W)
    (P P_next : H →L[ℝ] H) (K : H →L[ℝ] U) (L : H →L[ℝ] W) : Prop where
  P_sa : IsSelfAdjoint P
  P_next_sa : IsSelfAdjoint P_next
  P_psd : ∀ x : H, 0 ≤ ⟪x, P x⟫_ℝ
  P_next_psd : ∀ x : H, 0 ≤ ⟪x, P_next x⟫_ℝ
  /-- Strict concavity in the disturbance (`D† P D ≺ γ² I`). -/
  dist_adm : ∃ εw : ℝ, 0 < εw ∧ ∀ w : W, ⟪G.D w, P (G.D w)⟫_ℝ + εw * ‖w‖ ^ 2 ≤ G.γ ^ 2 * ‖w‖ ^ 2
  /-- First-order optimality in `u` at `(K x, L x)`. -/
  u_stat : ∀ x : H, G.B.adjoint (P (G.A x + G.B (K x) + G.D (L x))) + G.R (K x) = 0
  /-- First-order optimality in `w` at `(K x, L x)`. -/
  w_stat : ∀ x : H, G.D.adjoint (P (G.A x + G.B (K x) + G.D (L x))) - (G.γ ^ 2) • (L x) = 0
  /-- Riccati quadratic value identity. -/
  riccati_eq : ∀ x : H, ⟪x, P_next x⟫_ℝ = hinfStageValue G P x (K x) (L x)

private lemma inner_selfAdjoint_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} (hT : IsSelfAdjoint T) (x y : E) :
    ⟪x, T y⟫_ℝ = ⟪y, T x⟫_ℝ := by
  have h : T.adjoint = T := hT
  calc ⟪x, T y⟫_ℝ = ⟪T.adjoint x, y⟫_ℝ := (ContinuousLinearMap.adjoint_inner_left T y x).symm
    _ = ⟪T x, y⟫_ℝ := by rw [h]
    _ = ⟪y, T x⟫_ℝ := real_inner_comm _ _

private lemma inner_selfAdjoint_add_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} (hT : IsSelfAdjoint T) (x y : E) :
    ⟪x + y, T (x + y)⟫_ℝ = ⟪x, T x⟫_ℝ + 2 * ⟪y, T x⟫_ℝ + ⟪y, T y⟫_ℝ := by
  rw [map_add, inner_add_left, inner_add_right, inner_add_right,
    inner_selfAdjoint_symm hT x y]
  ring

/-- **Exact Hilbert-space completing-the-square identity for the `H∞` stage game.**
Adapted from [zhou1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite zhou1996 "Chapter 21, Discrete-time H∞ game completing-the-square"
  (relation := adapted)]
theorem hinf_one_step_saddle_identity (G : DiscreteHInfGame H U W)
    {P P_next : H →L[ℝ] H} {K : H →L[ℝ] U} {L : H →L[ℝ] W}
    (hstep : IsHInfRiccatiStep G P P_next K L) (x : H) (u : U) (w : W) :
    hinfStageValue G P x u w =
      ⟪x, P_next x⟫_ℝ +
        ⟪u - K x, G.R (u - K x)⟫_ℝ +
        ⟪G.B (u - K x), P (G.B (u - K x))⟫_ℝ +
        2 * ⟪G.B (u - K x), P (G.D (w - L x))⟫_ℝ +
        ⟪G.D (w - L x), P (G.D (w - L x))⟫_ℝ -
        G.γ ^ 2 * ‖w - L x‖ ^ 2 := by
  set z := G.A x + G.B (K x) + G.D (L x)
  set du := u - K x
  set dw := w - L x
  have hstate : G.A x + G.B u + G.D w = z + (G.B du + G.D dw) := by
    dsimp only [z, du, dw]
    rw [map_sub, map_sub]
    abel
  have hPexp : ⟪G.A x + G.B u + G.D w, P (G.A x + G.B u + G.D w)⟫_ℝ =
      ⟪z, P z⟫_ℝ + 2 * ⟪G.B du, P z⟫_ℝ + 2 * ⟪G.D dw, P z⟫_ℝ +
        ⟪G.B du, P (G.B du)⟫_ℝ + 2 * ⟪G.B du, P (G.D dw)⟫_ℝ +
        ⟪G.D dw, P (G.D dw)⟫_ℝ := by
    rw [hstate, inner_selfAdjoint_add_sq hstep.P_sa,
      inner_selfAdjoint_add_sq hstep.P_sa (G.B du) (G.D dw),
      inner_selfAdjoint_symm hstep.P_sa (G.D dw) (G.B du),
      inner_add_left (G.B du) (G.D dw) (P z)]
    ring
  have hu_eq : u = K x + du := by dsimp only [du]; abel
  have hw_eq : w = L x + dw := by dsimp only [dw]; abel
  have hRexp : ⟪u, G.R u⟫_ℝ = ⟪K x, G.R (K x)⟫_ℝ + 2 * ⟪du, G.R (K x)⟫_ℝ + ⟪du, G.R du⟫_ℝ := by
    conv_lhs => rw [hu_eq]
    exact inner_selfAdjoint_add_sq G.hR_sa (K x) du
  have hWexp : ‖w‖ ^ 2 = ‖L x‖ ^ 2 + 2 * ⟪dw, L x⟫_ℝ + ‖dw‖ ^ 2 := by
    conv_lhs => rw [hw_eq]
    rw [norm_add_sq_real, real_inner_comm (L x) dw]
  have hlin_u : ⟪G.B du, P z⟫_ℝ + ⟪du, G.R (K x)⟫_ℝ = 0 := by
    have h1 : ⟪G.B du, P z⟫_ℝ = ⟪du, G.B.adjoint (P z)⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right]
    rw [h1, ← inner_add_right, hstep.u_stat x, inner_zero_right]
  have hlin_w : ⟪G.D dw, P z⟫_ℝ - G.γ ^ 2 * ⟪dw, L x⟫_ℝ = 0 := by
    have h1 : ⟪G.D dw, P z⟫_ℝ = ⟪dw, G.D.adjoint (P z)⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right]
    rw [h1, ← real_inner_smul_right, ← inner_sub_right, hstep.w_stat x, inner_zero_right]
  have hric := hstep.riccati_eq x
  unfold hinfStageValue gameStageCost at hric ⊢
  rw [hPexp, hRexp, hWexp]
  linarith

/-- **Unique Nash saddle-point property of the one-step `H∞` game Riccati step.**
For every state `x`, `(K x, L x)` is the unique Nash saddle point of `hinfStageValue G P x`:
- `hinfStageValue G P x (K x) w ≤ ⟪x, P_next x⟫ ≤ hinfStageValue G P x u (L x)` for all `(u, w)`,
- strict inequality holds whenever `w ≠ L x` (resp. `u ≠ K x`).
Adapted from [zhou1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite zhou1996 "Chapter 21, One-step H∞ Nash saddle point" (relation := adapted)]
theorem hinf_one_step_nash_saddle_point (G : DiscreteHInfGame H U W)
    {P P_next : H →L[ℝ] H} {K : H →L[ℝ] U} {L : H →L[ℝ] W}
    (hstep : IsHInfRiccatiStep G P P_next K L) (x : H) :
    (∀ w : W, hinfStageValue G P x (K x) w ≤ ⟪x, P_next x⟫_ℝ) ∧
    (∀ u : U, ⟪x, P_next x⟫_ℝ ≤ hinfStageValue G P x u (L x)) ∧
    (∀ w : W, w ≠ L x → hinfStageValue G P x (K x) w < ⟪x, P_next x⟫_ℝ) ∧
    (∀ u : U, u ≠ K x → ⟪x, P_next x⟫_ℝ < hinfStageValue G P x u (L x)) := by
  obtain ⟨εw, hεw, hdw⟩ := hstep.dist_adm
  obtain ⟨εR, hεR, hR⟩ := G.hR_pd
  refine ⟨fun w ↦ ?_, fun u ↦ ?_, fun w hw ↦ ?_, fun u hu ↦ ?_⟩
  · have hid := hinf_one_step_saddle_identity G hstep x (K x) w
    simp only [sub_self, map_zero, inner_zero_left, inner_zero_right, mul_zero, add_zero] at hid
    linarith [hdw (w - L x), mul_nonneg hεw.le (sq_nonneg ‖w - L x‖)]
  · have hid := hinf_one_step_saddle_identity G hstep x u (L x)
    simp only [sub_self, map_zero, inner_zero_right, mul_zero, add_zero, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hid
    linarith [hR (u - K x), mul_nonneg hεR.le (sq_nonneg ‖u - K x‖), hstep.P_psd (G.B (u - K x))]
  · have hid := hinf_one_step_saddle_identity G hstep x (K x) w
    simp only [sub_self, map_zero, inner_zero_left, inner_zero_right, mul_zero, add_zero] at hid
    have hpos : 0 < εw * ‖w - L x‖ ^ 2 := mul_pos hεw (sq_pos_of_pos (norm_pos_iff.mpr
      (sub_ne_zero.mpr hw)))
    linarith [hdw (w - L x)]
  · have hid := hinf_one_step_saddle_identity G hstep x u (L x)
    simp only [sub_self, map_zero, inner_zero_right, mul_zero, add_zero, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hid
    have hpos : 0 < εR * ‖u - K x‖ ^ 2 := mul_pos hεR (sq_pos_of_pos (norm_pos_iff.mpr
      (sub_ne_zero.mpr hu)))
    linarith [hR (u - K x), hstep.P_psd (G.B (u - K x))]

/-- **Monotonicity of the discrete-time `H∞` game Riccati operator.**
If `P₁ ≤ P₂` in the Loewner order (`∀ z, ⟪z, P₁ z⟫ ≤ ⟪z, P₂ z⟫`), then `P₁_next ≤ P₂_next`
(proved in four lines from the Nash saddle-point sandwich inequality).
Adapted from [rantzer1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite rantzer1996 "Monotonicity of the H∞ game Riccati operator"
  (relation := adapted)]
theorem hinf_riccati_monotone (G : DiscreteHInfGame H U W)
    {P₁ P₁_next P₂ P₂_next : H →L[ℝ] H}
    {K₁ K₂ : H →L[ℝ] U} {L₁ L₂ : H →L[ℝ] W}
    (h1 : IsHInfRiccatiStep G P₁ P₁_next K₁ L₁)
    (h2 : IsHInfRiccatiStep G P₂ P₂_next K₂ L₂)
    (hle : ∀ z : H, ⟪z, P₁ z⟫_ℝ ≤ ⟪z, P₂ z⟫_ℝ) (x : H) :
    ⟪x, P₁_next x⟫_ℝ ≤ ⟪x, P₂_next x⟫_ℝ := by
  have hs1 := (hinf_one_step_nash_saddle_point G h1 x).2.1 (K₂ x)
  have hs2 := (hinf_one_step_nash_saddle_point G h2 x).1 (L₁ x)
  have hmid : hinfStageValue G P₁ x (K₂ x) (L₁ x) ≤ hinfStageValue G P₂ x (K₂ x) (L₁ x) := by
    unfold hinfStageValue
    linarith [hle (G.A x + G.B (K₂ x) + G.D (L₁ x))]
  exact hs1.trans (hmid.trans hs2)

/-- Helper: construct a bounded self-adjoint inverse of a self-adjoint coercive operator on a
complete real Hilbert space via Lax–Milgram. -/
private theorem exists_selfAdjoint_inv_of_coercive {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : E →L[ℝ] E} (hS_sa : IsSelfAdjoint S) {ε : ℝ} (hε : 0 < ε)
    (hco : ∀ x : E, ε * ‖x‖ ^ 2 ≤ ⟪x, S x⟫_ℝ) :
    ∃ T : E →L[ℝ] E, IsSelfAdjoint T ∧ (∀ x : E, 0 ≤ ⟪x, T x⟫_ℝ) ∧
      (∀ x : E, S (T x) = x) ∧ (∀ x : E, T (S x) = x) := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).comp S
  have hB_apply (x y : E) : B x y = ⟪S x, y⟫_ℝ := rfl
  have hB_co : IsCoercive B := ⟨ε, hε, fun x ↦ by
    change ε * ‖x‖ * ‖x‖ ≤ ⟪S x, x⟫_ℝ
    rw [real_inner_comm]
    nlinarith [hco x]⟩
  let T : E →L[ℝ] E := hB_co.continuousLinearEquivOfBilin.symm.toContinuousLinearMap
  have hST (x : E) : S (T x) = x := by
    have heq : ∀ y : E, ⟪S (T x), y⟫_ℝ = ⟪x, y⟫_ℝ := fun y ↦ by
      change B (T x) y = ⟪x, y⟫_ℝ
      rw [← hB_co.continuousLinearEquivOfBilin_apply]
      change ⟪hB_co.continuousLinearEquivOfBilin
        (hB_co.continuousLinearEquivOfBilin.symm x), y⟫_ℝ = ⟪x, y⟫_ℝ
      rw [hB_co.continuousLinearEquivOfBilin.apply_symm_apply]
    exact ext_inner_right ℝ heq
  have hTS (x : E) : T (S x) = x := by
    have hdiff : S (T (S x) - x) = 0 := by rw [map_sub, hST, sub_self]
    have h0 : ε * ‖T (S x) - x‖ ^ 2 ≤ 0 := by
      simpa only [hdiff, inner_zero_right] using hco (T (S x) - x)
    have hnorm0 : ‖T (S x) - x‖ = 0 := by
      by_contra hne
      have hp : 0 < ‖T (S x) - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      nlinarith [sq_pos_of_pos hp]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hT_sa : IsSelfAdjoint T := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    calc ⟪T x, y⟫_ℝ = ⟪T x, S (T y)⟫_ℝ := by rw [hST]
      _ = ⟪T y, S (T x)⟫_ℝ := inner_selfAdjoint_symm hS_sa _ _
      _ = ⟪T y, x⟫_ℝ := by rw [hST]
      _ = ⟪x, T y⟫_ℝ := real_inner_comm _ _
  have hT_psd (x : E) : 0 ≤ ⟪x, T x⟫_ℝ := by
    calc 0 ≤ ε * ‖T x‖ ^ 2 := by positivity
      _ ≤ ⟪T x, S (T x)⟫_ℝ := hco (T x)
      _ = ⟪T x, x⟫_ℝ := by rw [hST]
      _ = ⟪x, T x⟫_ℝ := real_inner_comm _ _
  exact ⟨T, hT_sa, hT_psd, hST, hTS⟩

/-- **Constructive existence of the discrete-time `H∞` game Riccati step on Hilbert spaces.**
For any self-adjoint PSD operator `P : H →L[ℝ] H` satisfying the disturbance admissibility
condition `D† P D + εw I ≤ γ² I` (`εw > 0`), constructs `(P_next, K, L)` satisfying
`IsHInfRiccatiStep G P P_next K L` via Lax–Milgram on the Schur-complemented operators
`S_w = γ² I - D† P D` and `M_u = R + B† (P + P D S_w⁻¹ D† P) B`.
Adapted from [zhou1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite zhou1996 "Theorem 21.3, Existence of discrete-time H∞ game Riccati step"
  (relation := adapted)]
theorem hinf_riccati_exists_step_of_admissible (G : DiscreteHInfGame H U W)
    {P : H →L[ℝ] H} (hP_sa : IsSelfAdjoint P) (hP_psd : ∀ x : H, 0 ≤ ⟪x, P x⟫_ℝ)
    {εw : ℝ} (hεw : 0 < εw)
    (hdw : ∀ w : W, ⟪G.D w, P (G.D w)⟫_ℝ + εw * ‖w‖ ^ 2 ≤ G.γ ^ 2 * ‖w‖ ^ 2) :
    ∃ (P_next : H →L[ℝ] H) (K : H →L[ℝ] U) (L : H →L[ℝ] W),
      IsHInfRiccatiStep G P P_next K L := by
  let Sw : W →L[ℝ] W := (G.γ ^ 2) • ContinuousLinearMap.id ℝ W - G.D.adjoint.comp (P.comp G.D)
  have hSw_sa : IsSelfAdjoint Sw := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro w₁ w₂
    change ⟪(G.γ ^ 2) • w₁ - G.D.adjoint (P (G.D w₁)), w₂⟫_ℝ =
      ⟪w₁, (G.γ ^ 2) • w₂ - G.D.adjoint (P (G.D w₂))⟫_ℝ
    rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
      inner_selfAdjoint_symm hP_sa (G.D w₁) (G.D w₂), real_inner_comm (G.D w₂) (P (G.D w₁))]
  have hSw_co : ∀ w : W, εw * ‖w‖ ^ 2 ≤ ⟪w, Sw w⟫_ℝ := fun w ↦ by
    change εw * ‖w‖ ^ 2 ≤ ⟪w, (G.γ ^ 2) • w - G.D.adjoint (P (G.D w))⟫_ℝ
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      ContinuousLinearMap.adjoint_inner_right]
    linarith [hdw w]
  obtain ⟨SwInv, hSwInv_sa, hSwInv_psd, hSw_mul, _⟩ :=
    exists_selfAdjoint_inv_of_coercive hSw_sa hεw hSw_co
  let Ptilde : H →L[ℝ] H := P + P.comp (G.D.comp (SwInv.comp (G.D.adjoint.comp P)))
  have hPt_sa : IsSelfAdjoint Ptilde := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪P x + P (G.D (SwInv (G.D.adjoint (P x)))), y⟫_ℝ =
      ⟪x, P y + P (G.D (SwInv (G.D.adjoint (P y))))⟫_ℝ
    rw [inner_add_left, inner_add_right]
    have h1 : ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ := by
      rw [real_inner_comm y (P x), inner_selfAdjoint_symm hP_sa y x]
    have h2 : ⟪P (G.D (SwInv (G.D.adjoint (P x)))), y⟫_ℝ =
        ⟪x, P (G.D (SwInv (G.D.adjoint (P y))))⟫_ℝ := by
      calc ⟪P (G.D (SwInv (G.D.adjoint (P x)))), y⟫_ℝ
          = ⟪y, P (G.D (SwInv (G.D.adjoint (P x))))⟫_ℝ := real_inner_comm _ _
        _ = ⟪G.D (SwInv (G.D.adjoint (P x))), P y⟫_ℝ :=
            inner_selfAdjoint_symm hP_sa y _
        _ = ⟪SwInv (G.D.adjoint (P x)), G.D.adjoint (P y)⟫_ℝ :=
            (ContinuousLinearMap.adjoint_inner_right G.D _ _).symm
        _ = ⟪G.D.adjoint (P x), SwInv (G.D.adjoint (P y))⟫_ℝ := by
            rw [real_inner_comm, inner_selfAdjoint_symm hSwInv_sa]
        _ = ⟪P x, G.D (SwInv (G.D.adjoint (P y)))⟫_ℝ :=
            ContinuousLinearMap.adjoint_inner_left G.D _ _
        _ = ⟪x, P (G.D (SwInv (G.D.adjoint (P y))))⟫_ℝ := by
            rw [real_inner_comm, inner_selfAdjoint_symm hP_sa]
    rw [h1, h2]
  have hPt_psd (x : H) : 0 ≤ ⟪x, Ptilde x⟫_ℝ := by
    change 0 ≤ ⟪x, P x + P (G.D (SwInv (G.D.adjoint (P x))))⟫_ℝ
    rw [inner_add_right]
    have h2 : ⟪x, P (G.D (SwInv (G.D.adjoint (P x))))⟫_ℝ =
        ⟪G.D.adjoint (P x), SwInv (G.D.adjoint (P x))⟫_ℝ := by
      calc ⟪x, P (G.D (SwInv (G.D.adjoint (P x))))⟫_ℝ
          = ⟪G.D (SwInv (G.D.adjoint (P x))), P x⟫_ℝ := inner_selfAdjoint_symm hP_sa x _
        _ = ⟪SwInv (G.D.adjoint (P x)), G.D.adjoint (P x)⟫_ℝ :=
            (ContinuousLinearMap.adjoint_inner_right G.D _ _).symm
        _ = ⟪G.D.adjoint (P x), SwInv (G.D.adjoint (P x))⟫_ℝ := real_inner_comm _ _
    rw [h2]
    exact add_nonneg (hP_psd x) (hSwInv_psd _)
  let Mu : U →L[ℝ] U := G.R + G.B.adjoint.comp (Ptilde.comp G.B)
  have hMu_sa : IsSelfAdjoint Mu := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u₁ u₂
    change ⟪G.R u₁ + G.B.adjoint (Ptilde (G.B u₁)), u₂⟫_ℝ =
      ⟪u₁, G.R u₂ + G.B.adjoint (Ptilde (G.B u₂))⟫_ℝ
    rw [inner_add_left, inner_add_right,
      real_inner_comm u₂ (G.R u₁), inner_selfAdjoint_symm G.hR_sa u₂ u₁,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm (G.B u₂) (Ptilde (G.B u₁)),
      inner_selfAdjoint_symm hPt_sa (G.B u₂) (G.B u₁)]
  obtain ⟨εR, hεR, hR⟩ := G.hR_pd
  have hMu_co : ∀ u : U, εR * ‖u‖ ^ 2 ≤ ⟪u, Mu u⟫_ℝ := fun u ↦ by
    change εR * ‖u‖ ^ 2 ≤ ⟪u, G.R u + G.B.adjoint (Ptilde (G.B u))⟫_ℝ
    rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right]
    linarith [hR u, hPt_psd (G.B u)]
  obtain ⟨MuInv, _, _, hMu_mul, _⟩ := exists_selfAdjoint_inv_of_coercive hMu_sa hεR hMu_co
  let K : H →L[ℝ] U := -(MuInv.comp (G.B.adjoint.comp (Ptilde.comp G.A)))
  let L : H →L[ℝ] W := SwInv.comp (G.D.adjoint.comp (P.comp (G.A + G.B.comp K)))
  let Acl : H →L[ℝ] H := G.A + G.B.comp K + G.D.comp L
  let P_next : H →L[ℝ] H :=
    G.Q + K.adjoint.comp (G.R.comp K) - (G.γ ^ 2) • (L.adjoint.comp L) +
      Acl.adjoint.comp (P.comp Acl)
  have hPnext_sa : IsSelfAdjoint P_next := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪G.Q x + K.adjoint (G.R (K x)) - (G.γ ^ 2) • L.adjoint (L x) +
        Acl.adjoint (P (Acl x)), y⟫_ℝ =
      ⟪x, G.Q y + K.adjoint (G.R (K y)) - (G.γ ^ 2) • L.adjoint (L y) +
        Acl.adjoint (P (Acl y))⟫_ℝ
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    have h1 : ⟪G.Q x, y⟫_ℝ = ⟪x, G.Q y⟫_ℝ := by
      rw [real_inner_comm, inner_selfAdjoint_symm G.hQ_sa y x]
    have h2 : ⟪G.R (K x), K y⟫_ℝ = ⟪K x, G.R (K y)⟫_ℝ := by
      rw [real_inner_comm, inner_selfAdjoint_symm G.hR_sa (K y) (K x)]
    have h4 : ⟪P (Acl x), Acl y⟫_ℝ = ⟪Acl x, P (Acl y)⟫_ℝ := by
      rw [real_inner_comm, inner_selfAdjoint_symm hP_sa (Acl y) (Acl x)]
    rw [h1, h2, h4]
  have hw_stat (x : H) :
      G.D.adjoint (P (G.A x + G.B (K x) + G.D (L x))) - (G.γ ^ 2) • (L x) = 0 := by
    have hSwL : Sw (L x) = G.D.adjoint (P (G.A x + G.B (K x))) := by
      change Sw (SwInv (G.D.adjoint (P (G.A x + G.B (K x))))) = _
      exact hSw_mul _
    rw [map_add, map_add]
    have hSw_def : Sw (L x) = (G.γ ^ 2) • (L x) - G.D.adjoint (P (G.D (L x))) := rfl
    have : G.D.adjoint (P (G.A x + G.B (K x))) =
        (G.γ ^ 2) • (L x) - G.D.adjoint (P (G.D (L x))) := by
      rw [← hSwL, hSw_def]
    rw [this]; abel
  have hu_stat (x : H) : G.B.adjoint (P (G.A x + G.B (K x) + G.D (L x))) + G.R (K x) = 0 := by
    have hPt_eq : P (G.A x + G.B (K x) + G.D (L x)) = Ptilde (G.A x + G.B (K x)) := by
      have hLx : L x = SwInv (G.D.adjoint (P (G.A x + G.B (K x)))) := rfl
      rw [hLx]
      change P (G.A x + G.B (K x) + G.D (SwInv (G.D.adjoint (P (G.A x + G.B (K x)))))) =
        P (G.A x + G.B (K x)) + P (G.D (SwInv (G.D.adjoint (P (G.A x + G.B (K x))))))
      exact map_add P _ _
    rw [hPt_eq]
    have hMuK : Mu (K x) = -G.B.adjoint (Ptilde (G.A x)) := by
      change Mu (-(MuInv (G.B.adjoint (Ptilde (G.A x))))) = _
      rw [map_neg, hMu_mul]
    have hMu_def : Mu (K x) = G.R (K x) + G.B.adjoint (Ptilde (G.B (K x))) := rfl
    have hsum : G.B.adjoint (Ptilde (G.A x + G.B (K x))) + G.R (K x) =
        G.B.adjoint (Ptilde (G.A x)) + Mu (K x) := by
      rw [map_add, map_add, hMu_def]; abel
    rw [hsum, hMuK, add_neg_cancel]
  have hric (x : H) : ⟪x, P_next x⟫_ℝ = hinfStageValue G P x (K x) (L x) := by
    unfold hinfStageValue gameStageCost
    change ⟪x, G.Q x + K.adjoint (G.R (K x)) - (G.γ ^ 2) • L.adjoint (L x) +
        Acl.adjoint (P (Acl x))⟫_ℝ = _
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    have hAcl : Acl x = G.A x + G.B (K x) + G.D (L x) := rfl
    rw [hAcl]; ring
  have hPnext_psd (x : H) : 0 ≤ ⟪x, P_next x⟫_ℝ := by
    set z := G.A x + G.B (K x) + G.D (L x)
    have hexp : ⟪G.A x + G.B (K x), P (G.A x + G.B (K x))⟫_ℝ =
        ⟪z, P z⟫_ℝ - 2 * ⟪G.D (L x), P z⟫_ℝ + ⟪G.D (L x), P (G.D (L x))⟫_ℝ := by
      have heq : G.A x + G.B (K x) = z + (-(G.D (L x))) := by dsimp only [z]; abel
      rw [heq, inner_selfAdjoint_add_sq hP_sa, inner_neg_left, map_neg, inner_neg_left,
        inner_neg_right, neg_neg]
      ring
    have hlin : ⟪G.D (L x), P z⟫_ℝ = G.γ ^ 2 * ‖L x‖ ^ 2 := by
      have h1 := congrArg (fun v : W ↦ ⟪L x, v⟫_ℝ) (hw_stat x)
      rw [inner_sub_right, inner_zero_right, ContinuousLinearMap.adjoint_inner_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
      linarith
    have hge : 0 ≤ ⟪G.A x + G.B (K x), P (G.A x + G.B (K x))⟫_ℝ +
        ⟪x, G.Q x⟫_ℝ + ⟪K x, G.R (K x)⟫_ℝ := by
      have hRK : 0 ≤ ⟪K x, G.R (K x)⟫_ℝ := (mul_nonneg hεR.le (sq_nonneg _)).trans (hR (K x))
      linarith [hP_psd (G.A x + G.B (K x)), G.hQ_psd x]
    have hneg : ⟪G.D (L x), P (G.D (L x))⟫_ℝ ≤ G.γ ^ 2 * ‖L x‖ ^ 2 := by
      linarith [hdw (L x), mul_nonneg hεw.le (sq_nonneg ‖L x‖)]
    have hric_x := hric x
    unfold hinfStageValue gameStageCost at hric_x
    linarith
  exact ⟨P_next, K, L, hP_sa, hPnext_sa, hP_psd, hPnext_psd, ⟨εw, hεw, hdw⟩,
    hu_stat, hw_stat, hric⟩

/-- **Finite-horizon discrete-time `H∞` dynamic-game saddle point.**
Along any backward Riccati recursion `IsHInfRiccatiStep G (P k) (P (k + 1)) (K k) (L k)`:
- Playing `u_k = K_{N-1-k} x_k` guarantees `gameCost ≤ ⟪x₀, P N x₀⟫` for every disturbance `w`;
- Playing `w_k = L_{N-1-k} x_k` guarantees `⟪x₀, P N x₀⟫ ≤ gameCost` for every control `u`;
- Together, `(u*, w*)` achieves the exact game value `⟪x₀, P N x₀⟫`.
Adapted from [zhou1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite zhou1996 "Theorem 21.1, Finite-horizon H∞ dynamic-game saddle point"
  (relation := adapted)]
theorem hinf_finite_horizon_saddle_point (G : DiscreteHInfGame H U W)
    (P : ℕ → H →L[ℝ] H) (K : ℕ → H →L[ℝ] U) (L : ℕ → H →L[ℝ] W)
    (hrec : ∀ k, IsHInfRiccatiStep G (P k) (P (k + 1)) (K k) (L k))
    (N : ℕ) (x₀ : H) :
    (∀ (w : ℕ → W) (u : ℕ → U),
      (∀ k < N, u k = K (N - 1 - k) (gameTraj G x₀ u w k)) →
      gameCost G N (P 0) x₀ u w ≤ ⟪x₀, P N x₀⟫_ℝ) ∧
    (∀ (u : ℕ → U) (w : ℕ → W),
      (∀ k < N, w k = L (N - 1 - k) (gameTraj G x₀ u w k)) →
      ⟪x₀, P N x₀⟫_ℝ ≤ gameCost G N (P 0) x₀ u w) := by
  induction N generalizing x₀ with
  | zero =>
    refine ⟨fun w u _ ↦ ?_, fun u w _ ↦ ?_⟩ <;> simp [gameCost, gameTraj]
  | succ N ih =>
    refine ⟨fun w u hu ↦ ?_, fun u w hw ↦ ?_⟩
    · let x₁ := gameTraj G x₀ u w 1
      let u' := fun k ↦ u (k + 1)
      let w' := fun k ↦ w (k + 1)
      have hshift (k : ℕ) : gameTraj G x₁ u' w' k = gameTraj G x₀ u w (k + 1) := by
        induction k with
        | zero => rfl
        | succ k ihk => simp [gameTraj, u', w', ihk]
      have hu' : ∀ k < N, u' k = K (N - 1 - k) (gameTraj G x₁ u' w' k) := by
        intro k hk
        rw [hshift k]
        have hidx : N + 1 - 1 - (k + 1) = N - 1 - k := by omega
        simpa only [u', hidx] using hu (k + 1) (by omega)
      have htail := (ih x₁).1 w' u' hu'
      have hu0 : u 0 = K N x₀ := by simpa using hu 0 (Nat.zero_lt_succ N)
      have hstep := (hinf_one_step_nash_saddle_point G (hrec N) x₀).1 (w 0)
      have hcost_split : gameCost G (N + 1) (P 0) x₀ u w =
          gameStageCost G x₀ (u 0) (w 0) + gameCost G N (P 0) x₁ u' w' := by
        unfold gameCost
        rw [Finset.sum_range_succ', hshift N]
        have hsum :
            ∑ k ∈ range N, gameStageCost G (gameTraj G x₀ u w (k + 1)) (u (k + 1)) (w (k + 1)) =
            ∑ k ∈ range N, gameStageCost G (gameTraj G x₁ u' w' k) (u' k) (w' k) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hshift k]
        rw [hsum, gameTraj_zero]; ring
      rw [hcost_split]
      unfold hinfStageValue at hstep
      have hx1 : x₁ = G.A x₀ + G.B (K N x₀) + G.D (w 0) := by
        simp [x₁, gameTraj, hu0]
      rw [hu0]
      linarith [htail, hstep, congrArg (fun z ↦ ⟪z, P N z⟫_ℝ) hx1]
    · let x₁ := gameTraj G x₀ u w 1
      let u' := fun k ↦ u (k + 1)
      let w' := fun k ↦ w (k + 1)
      have hshift (k : ℕ) : gameTraj G x₁ u' w' k = gameTraj G x₀ u w (k + 1) := by
        induction k with
        | zero => rfl
        | succ k ihk => simp [gameTraj, u', w', ihk]
      have hw' : ∀ k < N, w' k = L (N - 1 - k) (gameTraj G x₁ u' w' k) := by
        intro k hk
        rw [hshift k]
        have hidx : N + 1 - 1 - (k + 1) = N - 1 - k := by omega
        simpa only [w', hidx] using hw (k + 1) (by omega)
      have htail := (ih x₁).2 u' w' hw'
      have hw0 : w 0 = L N x₀ := by simpa using hw 0 (Nat.zero_lt_succ N)
      have hstep := (hinf_one_step_nash_saddle_point G (hrec N) x₀).2.1 (u 0)
      have hcost_split : gameCost G (N + 1) (P 0) x₀ u w =
          gameStageCost G x₀ (u 0) (w 0) + gameCost G N (P 0) x₁ u' w' := by
        unfold gameCost
        rw [Finset.sum_range_succ', hshift N]
        have hsum :
            ∑ k ∈ range N, gameStageCost G (gameTraj G x₀ u w (k + 1)) (u (k + 1)) (w (k + 1)) =
            ∑ k ∈ range N, gameStageCost G (gameTraj G x₁ u' w' k) (u' k) (w' k) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hshift k]
        rw [hsum, gameTraj_zero]; ring
      rw [hcost_split]
      unfold hinfStageValue at hstep
      have hx1 : x₁ = G.A x₀ + G.B (u 0) + G.D (L N x₀) := by
        simp [x₁, gameTraj, hw0]
      rw [hw0]
      linarith [htail, hstep, congrArg (fun z ↦ ⟪z, P N z⟫_ℝ) hx1]

/-- **Finite-horizon closed-loop `ℓ²`-gain `≤ γ` disturbance attenuation.**
Adapted from [zhou1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite zhou1996 "Corollary 21.1, Finite-horizon disturbance attenuation ≤ γ"
  (relation := adapted)]
theorem hinf_finite_horizon_disturbance_attenuation (G : DiscreteHInfGame H U W)
    (P : ℕ → H →L[ℝ] H) (K : ℕ → H →L[ℝ] U) (L : ℕ → H →L[ℝ] W)
    (hrec : ∀ k, IsHInfRiccatiStep G (P k) (P (k + 1)) (K k) (L k))
    (N : ℕ) (x₀ : H) (w : ℕ → W) (u : ℕ → U)
    (hu : ∀ k < N, u k = K (N - 1 - k) (gameTraj G x₀ u w k)) :
    (∑ k ∈ range N, (⟪gameTraj G x₀ u w k, G.Q (gameTraj G x₀ u w k)⟫_ℝ +
        ⟪u k, G.R (u k)⟫_ℝ)) ≤
      ⟪x₀, P N x₀⟫_ℝ + G.γ ^ 2 * ∑ k ∈ range N, ‖w k‖ ^ 2 := by
  have hsad := (hinf_finite_horizon_saddle_point G P K L hrec N x₀).1 w u hu
  unfold gameCost gameStageCost at hsad
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsad
  linarith [(hrec 0).P_psd (gameTraj G x₀ u w N)]

/-- **Stationary GARE: infinite-horizon `ℓ²`-gain `≤ γ` and internal exponential stability.**
For any stationary solution `IsHInfRiccatiStep G P P K L` of the discrete-time game algebraic
Riccati equation (GARE):
1. For every `N`, `x₀`, and disturbance `w`:
   `∑_{k<N} (⟪x_k, Q x_k⟫ + ⟪K x_k, R (K x_k)⟫) ≤ ⟪x₀, P x₀⟫ + γ² ∑_{k<N} ‖w_k‖²`.
2. For any `ℓ²` disturbance `Summable (fun k ↦ ‖w k‖²)`, the output+control energy is summable
   and bounded by `⟪x₀, P x₀⟫ + γ² ∑' k, ‖w k‖²`.
3. Under zero disturbance (`w ≡ 0`), if `αQ ‖x‖² ≤ ⟪x, Q x⟫` (`αQ > 0`) and `⟪x, P x⟫ ≤ MP ‖x‖²`
   (`0 < MP`, `αQ ≤ MP`), the closed-loop trajectory is exponentially stable:
   `αQ * ‖x_k‖² ≤ (1 - αQ / MP) ^ k * ⟪x₀, P x₀⟫`.
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998 "Discrete-time H∞ GARE stability and L2-gain attenuation"
  (relation := adapted)]
theorem hinf_steady_state_dissipativity_and_l2_gain (G : DiscreteHInfGame H U W)
    {P : H →L[ℝ] H} {K : H →L[ℝ] U} {L : H →L[ℝ] W}
    (hstat : IsHInfRiccatiStep G P P K L) :
    (∀ (N : ℕ) (x₀ : H) (w : ℕ → W) (u : ℕ → U),
      (∀ k < N, u k = K (gameTraj G x₀ u w k)) →
      (∑ k ∈ range N, (⟪gameTraj G x₀ u w k, G.Q (gameTraj G x₀ u w k)⟫_ℝ +
          ⟪u k, G.R (u k)⟫_ℝ)) ≤
        ⟪x₀, P x₀⟫_ℝ + G.γ ^ 2 * ∑ k ∈ range N, ‖w k‖ ^ 2) ∧
    (∀ (x₀ : H) (w : ℕ → W) (u : ℕ → U),
      (∀ k, u k = K (gameTraj G x₀ u w k)) →
      Summable (fun k ↦ ‖w k‖ ^ 2) →
      Summable (fun k ↦ ⟪gameTraj G x₀ u w k, G.Q (gameTraj G x₀ u w k)⟫_ℝ +
          ⟪u k, G.R (u k)⟫_ℝ) ∧
      (∑' k, (⟪gameTraj G x₀ u w k, G.Q (gameTraj G x₀ u w k)⟫_ℝ +
          ⟪u k, G.R (u k)⟫_ℝ)) ≤
        ⟪x₀, P x₀⟫_ℝ + G.γ ^ 2 * ∑' k, ‖w k‖ ^ 2) ∧
    (∀ {αQ MP : ℝ} (_hαQ : 0 < αQ) (_hMP : 0 < MP)
      (_hQ_pd : ∀ x : H, αQ * ‖x‖ ^ 2 ≤ ⟪x, G.Q x⟫_ℝ)
      (_hP_ub : ∀ x : H, ⟪x, P x⟫_ℝ ≤ MP * ‖x‖ ^ 2)
      (x₀ : H) (u : ℕ → U),
      (∀ k, u k = K (gameTraj G x₀ u (fun _ ↦ 0) k)) →
      ∀ k : ℕ, ⟪gameTraj G x₀ u (fun _ ↦ 0) k, P (gameTraj G x₀ u (fun _ ↦ 0) k)⟫_ℝ ≤
        (1 - αQ / MP) ^ k * ⟪x₀, P x₀⟫_ℝ) := by
  have hfin : ∀ (N : ℕ) (x₀ : H) (w : ℕ → W) (u : ℕ → U),
      (∀ k < N, u k = K (gameTraj G x₀ u w k)) →
      (∑ k ∈ range N, (⟪gameTraj G x₀ u w k, G.Q (gameTraj G x₀ u w k)⟫_ℝ +
          ⟪u k, G.R (u k)⟫_ℝ)) ≤
        ⟪x₀, P x₀⟫_ℝ + G.γ ^ 2 * ∑ k ∈ range N, ‖w k‖ ^ 2 := fun N x₀ w u hu ↦
    hinf_finite_horizon_disturbance_attenuation G (fun _ ↦ P) (fun _ ↦ K) (fun _ ↦ L)
      (fun _ ↦ hstat) N x₀ w u hu
  obtain ⟨εR, hεR, hR⟩ := G.hR_pd
  have hterm_nn (x : H) (u : U) : 0 ≤ ⟪x, G.Q x⟫_ℝ + ⟪u, G.R u⟫_ℝ :=
    add_nonneg (G.hQ_psd x) ((mul_nonneg hεR.le (sq_nonneg _)).trans (hR u))
  refine ⟨hfin, fun x₀ w u hu hw_sum ↦ ?_, fun {αQ MP} hαQ hMP hQ_pd hP_ub x₀ u hu k ↦ ?_⟩
  · have hpart (N : ℕ) :
        (∑ k ∈ range N, (⟪gameTraj G x₀ u w k, G.Q (gameTraj G x₀ u w k)⟫_ℝ +
            ⟪u k, G.R (u k)⟫_ℝ)) ≤
          ⟪x₀, P x₀⟫_ℝ + G.γ ^ 2 * ∑' k, ‖w k‖ ^ 2 := by
      have h1 := hfin N x₀ w u (fun k _ ↦ hu k)
      have h2 : ∑ k ∈ range N, ‖w k‖ ^ 2 ≤ ∑' k, ‖w k‖ ^ 2 :=
        hw_sum.sum_le_tsum (range N) fun _ _ ↦ sq_nonneg _
      nlinarith [sq_nonneg G.γ]
    have hsum : Summable (fun k ↦ ⟪gameTraj G x₀ u w k, G.Q (gameTraj G x₀ u w k)⟫_ℝ +
        ⟪u k, G.R (u k)⟫_ℝ) :=
      summable_of_sum_range_le (c := ⟪x₀, P x₀⟫_ℝ + G.γ ^ 2 * ∑' k, ‖w k‖ ^ 2)
        (fun k ↦ hterm_nn _ _) hpart
    exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩
  · by_cases hx0_eq : x₀ = 0
    · have hzero : ∀ j, gameTraj G x₀ u (fun _ ↦ 0) j = 0 := fun j ↦ by
        induction j with
        | zero => exact hx0_eq
        | succ j ihj => simp [gameTraj, hu j, ihj]
      rw [hzero k, hx0_eq]
      simp
    · have hratio_le : αQ / MP ≤ 1 := by
        have hstep0 := (hinf_one_step_nash_saddle_point G hstat x₀).1 0
        unfold hinfStageValue gameStageCost at hstep0
        simp only [map_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero, sub_zero] at hstep0
        have hR0 : 0 ≤ ⟪K x₀, G.R (K x₀)⟫_ℝ := (mul_nonneg hεR.le (sq_nonneg _)).trans (hR (K x₀))
        have hQP : αQ * ‖x₀‖ ^ 2 ≤ MP * ‖x₀‖ ^ 2 := by
          linarith [hQ_pd x₀, hP_ub x₀, hstat.P_psd (G.A x₀ + G.B (K x₀)), hstep0, hR0]
        have hxp : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0_eq)
        rw [div_le_one hMP]
        nlinarith
      induction k with
      | zero => simp
      | succ k ih =>
        set xk := gameTraj G x₀ u (fun _ ↦ 0) k
        have hstep := (hinf_one_step_nash_saddle_point G hstat xk).1 0
        unfold hinfStageValue gameStageCost at hstep
        simp only [map_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero, sub_zero] at hstep
        have hRk : 0 ≤ ⟪K xk, G.R (K xk)⟫_ℝ := (mul_nonneg hεR.le (sq_nonneg _)).trans (hR (K xk))
        have hdec : ⟪gameTraj G x₀ u (fun _ ↦ 0) (k + 1),
            P (gameTraj G x₀ u (fun _ ↦ 0) (k + 1))⟫_ℝ + ⟪xk, G.Q xk⟫_ℝ ≤ ⟪xk, P xk⟫_ℝ := by
          have hx1 : gameTraj G x₀ u (fun _ ↦ 0) (k + 1) = G.A xk + G.B (K xk) := by
            simp [gameTraj, xk, hu k]
          rw [hx1]; linarith
        have hQlb : (αQ / MP) * ⟪xk, P xk⟫_ℝ ≤ ⟪xk, G.Q xk⟫_ℝ := by
          have h1 : ⟪xk, P xk⟫_ℝ ≤ MP * ‖xk‖ ^ 2 := hP_ub xk
          have h2 : αQ * ‖xk‖ ^ 2 ≤ ⟪xk, G.Q xk⟫_ℝ := hQ_pd xk
          have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg hαQ.le hMP.le)
          have heq : αQ / MP * (MP * ‖xk‖ ^ 2) = αQ * ‖xk‖ ^ 2 := by field_simp [hMP.ne']
          linarith
        have h1 : ⟪gameTraj G x₀ u (fun _ ↦ 0) (k + 1),
            P (gameTraj G x₀ u (fun _ ↦ 0) (k + 1))⟫_ℝ ≤ (1 - αQ / MP) * ⟪xk, P xk⟫_ℝ := by
          linarith
        have h2 := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hratio_le)
        rw [pow_succ']
        linarith

end OptimizationDynamics.Systems
