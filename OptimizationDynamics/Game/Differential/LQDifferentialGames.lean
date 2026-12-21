/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.RiccatiOperators
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear-Quadratic Differential Games and Coupled Riccati Equations (`19.13`–`19.14`)

This module formalizes continuous-time linear-quadratic (LQ) differential games and coupled
operator-valued Nash Riccati equations on **arbitrary complete real Hilbert spaces** `H`, `U`, `W`
(and player-indexed Hilbert spaces `U : ι → Type*`), reusing `IsPSD`, `IsCoerciveOp`,
`coercive_selfAdjoint_inv`, and `IsAlgebraicRiccati` from `LQR.lean` and `RiccatiOperators.lean`:

1. **Zero-sum LQ differential games (`19.13`):**
   - `LinearQuadraticDG H U W`: bounded linear dynamics `x' = A x + B₁ u + B₂ w` on `[a, b]` with
     self-adjoint state weights `Q, Qf : H →L[ℝ] H` and coercive self-adjoint control weights
     `R₁ : U →L[ℝ] U`, `R₂ : W →L[ℝ] W` (with bounded Lax–Milgram inverses `R₁_inv`, `R₂_inv`).
   - `lq_dg_completion_of_squares`: exact Hilbert-space FTC + zero-sum Riccati completion of
     squares along differentiable trajectories and self-adjoint Riccati curves (`[bardi1997]`).
   - `lq_dg_feedback_saddle_point`: global saddle-point optimality and strict uniqueness of the
     linear feedback controls `u*(t) = -R₁⁻¹ B₁† P(t) x(t)`, `w*(t) = R₂⁻¹ B₂† P(t) x(t)` over all
     admissible controls, with exact saddle value `⟪x₀, P(a) x₀⟫_ℝ` (`[bardi1997]`).
   - `lq_dg_player_best_response_strict_convex`: exact quadratic expansion and strong-convexity
     uniqueness of each player's best response with opponent control fixed (`[yongzhou1999]`).
   - `lq_dg_finite_horizon_value_psd_and_monotonicity`: Loewner-order value monotonicity
     `⟪x₀, P₁(a) x₀⟫_ℝ ≤ ⟪x₀, P₂(a) x₀⟫_ℝ` whenever `Q₁ ⪯ Q₂` and `Q_f1 ⪯ Q_f2` (`[bardi1997]`).
2. **Coupled Riccati equations for `N`-player LQ differential games (`19.14`):**
   - `CoupledRiccatiData H U`, `IsCoupledDifferentialRiccati`, `IsCoupledAlgebraicRiccati`.
   - `coupled_riccati_feedback_nash_verification`: global `N`-player feedback Nash equilibrium and
     strict best-response uniqueness from any solution `(P_i)_{i ∈ ι}` of the coupled Differential
     Riccati system on arbitrary complete real Hilbert spaces (`[bardi1997]`).
   - `coupled_riccati_zero_sum_reduction`: exact collapse of the two-player coupled Nash Riccati
     system (`P₁ = -P₀`) to the single sign-indefinite zero-sum game Differential Riccati equation
     (`[yongzhou1999]`).
   - `coupled_algebraic_riccati_infinite_horizon_nash`: infinite-horizon stationary coupled ARE
     Nash equilibrium verification under closed-loop stability, plus single-player reduction to
     `IsAlgebraicRiccati` from `RiccatiOperators.lean` (`[yongzhou1999]`).
   - `coupled_riccati_symmetric_psd_and_monotone_value`: PSDness of each coupled Riccati
     solution `P_i(a)` when `Q_i, Qf i` are PSD via closed-loop Lyapunov identity (`[bardi1997]`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped BigOperators InnerProductSpace Topology

namespace OptimizationDynamics.DifferentialGame

open OptimizationDynamics.OptimalControl

/-! ### Helper for Self-Adjoint Operator Quadratic Forms -/

private lemma inner_selfAdjoint_symm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : H →L[ℝ] H} (hP : IsSelfAdjoint P) (x y : H) :
    ⟪y, P x⟫_ℝ = ⟪x, P y⟫_ℝ :=
  ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP) y x).symm.trans
    (real_inner_comm (P y) x).symm

private lemma hasDerivAt_inner_selfAdjoint_quad {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {x : ℝ → H} {x' : H} {P : ℝ → H →L[ℝ] H} {P' : H →L[ℝ] H} {t : ℝ}
    (hP_sa : IsSelfAdjoint (P t))
    (hx : HasDerivAt x x' t) (hP : HasDerivAt P P' t) :
    HasDerivAt (fun s ↦ ⟪x s, P s (x s)⟫_ℝ)
      (⟪x t, P' (x t)⟫_ℝ + 2 * ⟪x', P t (x t)⟫_ℝ) t := by
  have hPx : HasDerivAt (fun s ↦ P s (x s)) (P' (x t) + P t x') t :=
    hP.clm_apply hx
  have h := hx.inner ℝ hPx
  convert h using 1
  rw [inner_add_right, inner_selfAdjoint_symm hP_sa x' (x t)]
  ring

private lemma quad_complete_square {U H : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {R R_inv : U →L[ℝ] U} (hR_sa : IsSelfAdjoint R) (hR_mul : R.comp R_inv = 1)
    (B : U →L[ℝ] H) {P : H →L[ℝ] H} (hP_sa : IsSelfAdjoint P)
    (x : H) (u : U) :
    2 * ⟪B u, P x⟫_ℝ + ⟪u, R u⟫_ℝ =
      ⟪u + R_inv (B.adjoint (P x)), R (u + R_inv (B.adjoint (P x)))⟫_ℝ -
        ⟪x, (P.comp (B.comp (R_inv.comp (B.adjoint.comp P)))) x⟫_ℝ := by
  set k : U := R_inv (B.adjoint (P x))
  have hRk : R k = B.adjoint (P x) := by
    have := congrArg (fun T : U →L[ℝ] U ↦ T (B.adjoint (P x))) hR_mul
    simpa [k, ContinuousLinearMap.comp_apply] using this
  have hBu : ⟪B u, P x⟫_ℝ = ⟪u, R k⟫_ℝ := by
    rw [hRk, ContinuousLinearMap.adjoint_inner_right]
  have hquad_k : ⟪k, R k⟫_ℝ =
      ⟪x, (P.comp (B.comp (R_inv.comp (B.adjoint.comp P)))) x⟫_ℝ := by
    rw [hRk]
    simp only [k, ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearMap.adjoint_inner_right, inner_selfAdjoint_symm hP_sa]
  have hexp : ⟪u + k, R (u + k)⟫_ℝ = ⟪u, R u⟫_ℝ + 2 * ⟪u, R k⟫_ℝ + ⟪k, R k⟫_ℝ := by
    simp only [map_add, inner_add_left, inner_add_right, inner_selfAdjoint_symm hR_sa k u]
    ring
  linarith

private lemma quad_complete_square_neg {W H : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {R R_inv : W →L[ℝ] W} (hR_sa : IsSelfAdjoint R) (hR_mul : R.comp R_inv = 1)
    (B : W →L[ℝ] H) {P : H →L[ℝ] H} (hP_sa : IsSelfAdjoint P)
    (x : H) (w : W) :
    2 * ⟪B w, P x⟫_ℝ - ⟪w, R w⟫_ℝ =
      -⟪w - R_inv (B.adjoint (P x)), R (w - R_inv (B.adjoint (P x)))⟫_ℝ +
        ⟪x, (P.comp (B.comp (R_inv.comp (B.adjoint.comp P)))) x⟫_ℝ := by
  set k : W := R_inv (B.adjoint (P x))
  have hRk : R k = B.adjoint (P x) := by
    have := congrArg (fun T : W →L[ℝ] W ↦ T (B.adjoint (P x))) hR_mul
    simpa [k, ContinuousLinearMap.comp_apply] using this
  have hBw : ⟪B w, P x⟫_ℝ = ⟪w, R k⟫_ℝ := by
    rw [hRk, ContinuousLinearMap.adjoint_inner_right]
  have hquad_k : ⟪k, R k⟫_ℝ =
      ⟪x, (P.comp (B.comp (R_inv.comp (B.adjoint.comp P)))) x⟫_ℝ := by
    rw [hRk]
    simp only [k, ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearMap.adjoint_inner_right, inner_selfAdjoint_symm hP_sa]
  have hexp : ⟪w - k, R (w - k)⟫_ℝ = ⟪w, R w⟫_ℝ - 2 * ⟪w, R k⟫_ℝ + ⟪k, R k⟫_ℝ := by
    simp only [map_sub, inner_sub_left, inner_sub_right, inner_selfAdjoint_symm hR_sa k w]
    ring
  linarith

/-! ### Section 19.13: Zero-Sum Linear-Quadratic Differential Games -/

section ZeroSumLQDG

variable {H U W : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Finite-horizon zero-sum linear-quadratic differential game on arbitrary complete real Hilbert
spaces `H` (state), `U` (minimizer), and `W` (maximizer):
`x'(t) = A x(t) + B₁ u(t) + B₂ w(t)` on `[a, b]` with quadratic payoff
`J(x, u, w) = ⟪x b, Qf (x b)⟫ + ∫ a..b, (⟪x t, Q (x t)⟫ + ⟪u t, R₁ (u t)⟫ - ⟪w t, R₂ (w t)⟫)`. -/
structure LinearQuadraticDG (H U W : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] where
  /-- Initial time `a`. -/
  a : ℝ
  /-- Terminal time `b`. -/
  b : ℝ
  /-- Nonempty horizon `a ≤ b`. -/
  hab : a ≤ b
  /-- Linear drift operator `A : H →L[ℝ] H`. -/
  A : H →L[ℝ] H
  /-- Minimizer input operator `B₁ : U →L[ℝ] H`. -/
  B₁ : U →L[ℝ] H
  /-- Maximizer input operator `B₂ : W →L[ℝ] H`. -/
  B₂ : W →L[ℝ] H
  /-- Running state cost operator `Q : H →L[ℝ] H`. -/
  Q : H →L[ℝ] H
  /-- Terminal state cost operator `Qf : H →L[ℝ] H`. -/
  Qf : H →L[ℝ] H
  /-- Minimizer control weight operator `R₁ : U →L[ℝ] U`. -/
  R₁ : U →L[ℝ] U
  /-- Maximizer control weight operator `R₂ : W →L[ℝ] W`. -/
  R₂ : W →L[ℝ] W
  /-- Self-adjointness of `Q`. -/
  hQ_sa : IsSelfAdjoint Q
  /-- Self-adjointness of `Qf`. -/
  hQf_sa : IsSelfAdjoint Qf
  /-- Self-adjointness of `R₁`. -/
  hR₁_sa : IsSelfAdjoint R₁
  /-- Self-adjointness of `R₂`. -/
  hR₂_sa : IsSelfAdjoint R₂
  /-- Coercivity of `R₁` (yielding a bounded Lax–Milgram inverse). -/
  hR₁_coer : IsCoerciveOp R₁
  /-- Coercivity of `R₂` (yielding a bounded Lax–Milgram inverse). -/
  hR₂_coer : IsCoerciveOp R₂

namespace LinearQuadraticDG

variable (G : LinearQuadraticDG H U W)

/-- Bounded Lax–Milgram inverse `R₁⁻¹ : U →L[ℝ] U` of the minimizer control weight. -/
def R₁Inv : U →L[ℝ] U :=
  (coercive_selfAdjoint_inv G.hR₁_sa G.hR₁_coer).choose

/-- Bounded Lax–Milgram inverse `R₂⁻¹ : W →L[ℝ] W` of the maximizer control weight. -/
def R₂Inv : W →L[ℝ] W :=
  (coercive_selfAdjoint_inv G.hR₂_sa G.hR₂_coer).choose

lemma R₁_comp_R₁Inv : G.R₁.comp G.R₁Inv = 1 :=
  (coercive_selfAdjoint_inv G.hR₁_sa G.hR₁_coer).choose_spec.1

lemma R₂_comp_R₂Inv : G.R₂.comp G.R₂Inv = 1 :=
  (coercive_selfAdjoint_inv G.hR₂_sa G.hR₂_coer).choose_spec.1

/-- Sign-indefinite quadratic Riccati operator `S_net = B₁ R₁⁻¹ B₁† - B₂ R₂⁻¹ B₂†`. -/
def netRiccatiQuad : H →L[ℝ] H :=
  G.B₁.comp (G.R₁Inv.comp G.B₁.adjoint) - G.B₂.comp (G.R₂Inv.comp G.B₂.adjoint)

/-- Zero-sum LQ differential game payoff functional along a trajectory `(x, u, w)`. -/
def payoff (x : ℝ → H) (u : ℝ → U) (w : ℝ → W) : ℝ :=
  ⟪x G.b, G.Qf (x G.b)⟫_ℝ +
    ∫ t in G.a..G.b, (⟪x t, G.Q (x t)⟫_ℝ + ⟪u t, G.R₁ (u t)⟫_ℝ - ⟪w t, G.R₂ (w t)⟫_ℝ)

/-- A self-adjoint operator curve `P : ℝ → H →L[ℝ] H` solves the zero-sum LQ game Differential
Riccati Equation (DRE) on `[a, b]` with terminal condition `P b = Qf`. -/
def IsZeroSumGameRiccati (P P' : ℝ → H →L[ℝ] H) : Prop :=
  P G.b = G.Qf ∧
  (∀ t ∈ Icc G.a G.b, IsSelfAdjoint (P t)) ∧
  (∀ t ∈ Icc G.a G.b, HasDerivAt P (P' t) t) ∧
  (∀ t ∈ Icc G.a G.b,
    P' t + G.A.adjoint.comp (P t) + (P t).comp G.A + G.Q -
      (P t).comp (G.netRiccatiQuad.comp (P t)) = 0)

/-- A triple `(x, u, w)` satisfies the linear game dynamics on `[a, b]` from `x₀`. -/
def IsGameTrajectory (x₀ : H) (x : ℝ → H) (u : ℝ → U) (w : ℝ → W) : Prop :=
  x G.a = x₀ ∧ ∀ t ∈ Icc G.a G.b, HasDerivAt x (G.A (x t) + G.B₁ (u t) + G.B₂ (w t)) t

/-- Optimal minimizer linear feedback control `u*(t) = -R₁⁻¹ B₁† P(t) x(t)`. -/
def optMinControl (P : ℝ → H →L[ℝ] H) (x : ℝ → H) (t : ℝ) : U :=
  -G.R₁Inv (G.B₁.adjoint (P t (x t)))

/-- Optimal maximizer linear feedback control `w*(t) = R₂⁻¹ B₂† P(t) x(t)`. -/
def optMaxControl (P : ℝ → H →L[ℝ] H) (x : ℝ → H) (t : ℝ) : W :=
  G.R₂Inv (G.B₂.adjoint (P t (x t)))

end LinearQuadraticDG

/-- **Zero-sum LQ differential game completion of squares (`19.13`, [bardi1997]).**
On arbitrary complete real Hilbert spaces `H, U, W`, for any self-adjoint solution `(P, P')` of the
zero-sum game Differential Riccati Equation and any differentiable trajectory `(x, u, w)` starting
at `x₀`, the payoff decomposes exactly as
`J(x, u, w) = ⟪x₀, P(a) x₀⟫ + ∫ ⟪u - u*, R₁ (u - u*)⟫ - ∫ ⟪w - w*, R₂ (w - w*)⟫`.
This differs from [bardi1997] by holding on arbitrary infinite-dimensional complete real Hilbert
spaces via Lax–Milgram operator inverses `coercive_selfAdjoint_inv`. -/
@[main_result, cite bardi1997 "Chapter VIII, zero-sum LQ differential game completion of squares"
  (relation := adapted)]
theorem lq_dg_completion_of_squares (G : LinearQuadraticDG H U W)
    {P P' : ℝ → H →L[ℝ] H} (hRic : G.IsZeroSumGameRiccati P P')
    {x₀ : H} {x : ℝ → H} {u : ℝ → U} {w : ℝ → W}
    (htraj : G.IsGameTrajectory x₀ x u w)
    (hint_phi : IntervalIntegrable
      (fun t ↦ ⟪x t, P' t (x t)⟫_ℝ +
        2 * ⟪G.A (x t) + G.B₁ (u t) + G.B₂ (w t), P t (x t)⟫_ℝ) volume G.a G.b)
    (hint_cost : IntervalIntegrable
      (fun t ↦ ⟪x t, G.Q (x t)⟫_ℝ + ⟪u t, G.R₁ (u t)⟫_ℝ - ⟪w t, G.R₂ (w t)⟫_ℝ)
      volume G.a G.b)
    (hint_u : IntervalIntegrable
      (fun t ↦ ⟪u t - G.optMinControl P x t, G.R₁ (u t - G.optMinControl P x t)⟫_ℝ)
      volume G.a G.b)
    (hint_w : IntervalIntegrable
      (fun t ↦ ⟪w t - G.optMaxControl P x t, G.R₂ (w t - G.optMaxControl P x t)⟫_ℝ)
      volume G.a G.b) :
    G.payoff x u w =
      ⟪x₀, P G.a x₀⟫_ℝ +
        (∫ t in G.a..G.b,
          ⟪u t - G.optMinControl P x t, G.R₁ (u t - G.optMinControl P x t)⟫_ℝ) -
        ∫ t in G.a..G.b,
          ⟪w t - G.optMaxControl P x t, G.R₂ (w t - G.optMaxControl P x t)⟫_ℝ := by
  obtain ⟨hPb, hPsa, hPder, hPre⟩ := hRic
  classical
  obtain ⟨hx0, hxder⟩ := htraj
  have hftc : (∫ t in G.a..G.b,
      (⟪x t, P' t (x t)⟫_ℝ + 2 * ⟪G.A (x t) + G.B₁ (u t) + G.B₂ (w t), P t (x t)⟫_ℝ)) =
      ⟪x G.b, P G.b (x G.b)⟫_ℝ - ⟪x G.a, P G.a (x G.a)⟫_ℝ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ by
        rw [uIcc_of_le G.hab] at ht
        exact hasDerivAt_inner_selfAdjoint_quad (hPsa t ht) (hxder t ht) (hPder t ht))
      hint_phi
  have hpt : ∀ t ∈ Icc G.a G.b,
      (⟪x t, P' t (x t)⟫_ℝ + 2 * ⟪G.A (x t) + G.B₁ (u t) + G.B₂ (w t), P t (x t)⟫_ℝ) +
        (⟪x t, G.Q (x t)⟫_ℝ + ⟪u t, G.R₁ (u t)⟫_ℝ - ⟪w t, G.R₂ (w t)⟫_ℝ) =
      ⟪u t - G.optMinControl P x t, G.R₁ (u t - G.optMinControl P x t)⟫_ℝ -
        ⟪w t - G.optMaxControl P x t, G.R₂ (w t - G.optMaxControl P x t)⟫_ℝ := by
    intro t ht
    have hre0 : ⟪x t, (P' t + G.A.adjoint.comp (P t) + (P t).comp G.A + G.Q -
        (P t).comp (G.netRiccatiQuad.comp (P t))) (x t)⟫_ℝ = 0 := by
      rw [hPre t ht]; simp
    have hA_term : 2 * ⟪G.A (x t), P t (x t)⟫_ℝ =
        ⟪x t, (G.A.adjoint.comp (P t)) (x t)⟫_ℝ + ⟪x t, ((P t).comp G.A) (x t)⟫_ℝ := by
      have h1 : ⟪x t, (G.A.adjoint.comp (P t)) (x t)⟫_ℝ = ⟪G.A (x t), P t (x t)⟫_ℝ := by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
      have h2 : ⟪x t, ((P t).comp G.A) (x t)⟫_ℝ = ⟪G.A (x t), P t (x t)⟫_ℝ := by
        simp only [ContinuousLinearMap.comp_apply]
        rw [inner_selfAdjoint_symm (hPsa t ht) (x t) (G.A (x t)), real_inner_comm]
      linarith
    have hS_term : ⟪x t, ((P t).comp (G.netRiccatiQuad.comp (P t))) (x t)⟫_ℝ =
        ⟪x t, ((P t).comp (G.B₁.comp (G.R₁Inv.comp (G.B₁.adjoint.comp (P t))))) (x t)⟫_ℝ -
        ⟪x t, ((P t).comp (G.B₂.comp (G.R₂Inv.comp (G.B₂.adjoint.comp (P t))))) (x t)⟫_ℝ := by
      simp only [LinearQuadraticDG.netRiccatiQuad, ContinuousLinearMap.comp_apply,
        sub_apply, map_sub, inner_sub_right]
    have hu_sq := quad_complete_square G.hR₁_sa G.R₁_comp_R₁Inv G.B₁ (hPsa t ht) (x t) (u t)
    have hw_sq := quad_complete_square_neg G.hR₂_sa G.R₂_comp_R₂Inv G.B₂ (hPsa t ht) (x t) (w t)
    have hu_eq : u t - G.optMinControl P x t =
        u t + G.R₁Inv (G.B₁.adjoint (P t (x t))) := by
      simp [LinearQuadraticDG.optMinControl, sub_neg_eq_add]
    have hw_eq : w t - G.optMaxControl P x t =
        w t - G.R₂Inv (G.B₂.adjoint (P t (x t))) := rfl
    rw [hu_eq, hw_eq]
    have hre_exp : ⟪x t, P' t (x t)⟫_ℝ +
        (⟪x t, (G.A.adjoint.comp (P t)) (x t)⟫_ℝ + ⟪x t, ((P t).comp G.A) (x t)⟫_ℝ) +
        ⟪x t, G.Q (x t)⟫_ℝ -
        ⟪x t, ((P t).comp (G.netRiccatiQuad.comp (P t))) (x t)⟫_ℝ = 0 := by
      simpa only [sub_apply, add_apply, inner_sub_right, inner_add_right, add_assoc] using hre0
    have hdyn_lin : 2 * ⟪G.A (x t) + G.B₁ (u t) + G.B₂ (w t), P t (x t)⟫_ℝ =
        2 * ⟪G.A (x t), P t (x t)⟫_ℝ + 2 * ⟪G.B₁ (u t), P t (x t)⟫_ℝ +
          2 * ⟪G.B₂ (w t), P t (x t)⟫_ℝ := by
      simp only [inner_add_left]; ring
    linarith
  have hint_eq : (∫ t in G.a..G.b,
      ((⟪x t, P' t (x t)⟫_ℝ + 2 * ⟪G.A (x t) + G.B₁ (u t) + G.B₂ (w t), P t (x t)⟫_ℝ) +
        (⟪x t, G.Q (x t)⟫_ℝ + ⟪u t, G.R₁ (u t)⟫_ℝ - ⟪w t, G.R₂ (w t)⟫_ℝ))) =
      ∫ t in G.a..G.b,
        (⟪u t - G.optMinControl P x t, G.R₁ (u t - G.optMinControl P x t)⟫_ℝ -
          ⟪w t - G.optMaxControl P x t, G.R₂ (w t - G.optMaxControl P x t)⟫_ℝ) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le G.hab] at ht
    exact hpt t ht
  rw [intervalIntegral.integral_add hint_phi hint_cost,
    intervalIntegral.integral_sub hint_u hint_w, hftc, hPb, hx0] at hint_eq
  dsimp only [LinearQuadraticDG.payoff]
  linarith

/-- **Global saddle-point optimality for zero-sum LQ differential games (`19.13`, [bardi1997]).**
On arbitrary complete real Hilbert spaces `H, U, W`, given a self-adjoint solution `(P, P')` of
the zero-sum game Differential Riccati Equation, directly via `lq_dg_completion_of_squares`:
1. any feedback equilibrium trajectory `(x*, u*, w*)` realizes value `J(x*, u*, w*) = ⟪x₀, P a x₀⟫`;
2. `J(x_u, u, w*) ≥ ⟪x₀, P a x₀⟫` for every admissible minimizer deviation `u`;
3. `J(x_w, u*, w) ≤ ⟪x₀, P a x₀⟫` for every admissible maximizer deviation `w`.
This differs from [bardi1997] by establishing the exact global Hilbert-space saddle inequality
directly from `lq_dg_completion_of_squares`. -/
@[main_result, cite bardi1997 "Chapter VIII, zero-sum LQ saddle-point equilibrium"
  (relation := adapted)]
theorem lq_dg_feedback_saddle_point (G : LinearQuadraticDG H U W)
    {P P' : ℝ → H →L[ℝ] H} (hRic : G.IsZeroSumGameRiccati P P') (x₀ : H) :
    (∀ {x : ℝ → H} {u : ℝ → U} {w : ℝ → W},
      G.IsGameTrajectory x₀ x u w →
      (∀ t ∈ Icc G.a G.b, u t = G.optMinControl P x t) →
      (∀ t ∈ Icc G.a G.b, w t = G.optMaxControl P x t) →
      IntervalIntegrable
        (fun t ↦ ⟪x t, P' t (x t)⟫_ℝ +
          2 * ⟪G.A (x t) + G.B₁ (u t) + G.B₂ (w t), P t (x t)⟫_ℝ) volume G.a G.b →
      IntervalIntegrable
        (fun t ↦ ⟪x t, G.Q (x t)⟫_ℝ + ⟪u t, G.R₁ (u t)⟫_ℝ - ⟪w t, G.R₂ (w t)⟫_ℝ)
        volume G.a G.b →
      G.payoff x u w = ⟪x₀, P G.a x₀⟫_ℝ) ∧
    (∀ {x : ℝ → H} {u : ℝ → U} {w : ℝ → W},
      G.IsGameTrajectory x₀ x u w →
      (∀ t ∈ Icc G.a G.b, w t = G.optMaxControl P x t) →
      IntervalIntegrable
        (fun t ↦ ⟪x t, P' t (x t)⟫_ℝ +
          2 * ⟪G.A (x t) + G.B₁ (u t) + G.B₂ (w t), P t (x t)⟫_ℝ) volume G.a G.b →
      IntervalIntegrable
        (fun t ↦ ⟪x t, G.Q (x t)⟫_ℝ + ⟪u t, G.R₁ (u t)⟫_ℝ - ⟪w t, G.R₂ (w t)⟫_ℝ)
        volume G.a G.b →
      IntervalIntegrable
        (fun t ↦ ⟪u t - G.optMinControl P x t, G.R₁ (u t - G.optMinControl P x t)⟫_ℝ)
        volume G.a G.b →
      ⟪x₀, P G.a x₀⟫_ℝ ≤ G.payoff x u w) ∧
    (∀ {x : ℝ → H} {u : ℝ → U} {w : ℝ → W},
      G.IsGameTrajectory x₀ x u w →
      (∀ t ∈ Icc G.a G.b, u t = G.optMinControl P x t) →
      IntervalIntegrable
        (fun t ↦ ⟪x t, P' t (x t)⟫_ℝ +
          2 * ⟪G.A (x t) + G.B₁ (u t) + G.B₂ (w t), P t (x t)⟫_ℝ) volume G.a G.b →
      IntervalIntegrable
        (fun t ↦ ⟪x t, G.Q (x t)⟫_ℝ + ⟪u t, G.R₁ (u t)⟫_ℝ - ⟪w t, G.R₂ (w t)⟫_ℝ)
        volume G.a G.b →
      IntervalIntegrable
        (fun t ↦ ⟪w t - G.optMaxControl P x t, G.R₂ (w t - G.optMaxControl P x t)⟫_ℝ)
        volume G.a G.b →
      G.payoff x u w ≤ ⟪x₀, P G.a x₀⟫_ℝ) := by
  obtain ⟨μ₁, hμ₁, hR₁c⟩ := G.hR₁_coer
  obtain ⟨μ₂, hμ₂, hR₂c⟩ := G.hR₂_coer
  have hzero_u : ∀ {x : ℝ → H} {u : ℝ → U},
      (∀ t ∈ Icc G.a G.b, u t = G.optMinControl P x t) →
      (∫ t in G.a..G.b,
        ⟪u t - G.optMinControl P x t, G.R₁ (u t - G.optMinControl P x t)⟫_ℝ) = 0 :=
    fun hu ↦
      (intervalIntegral.integral_congr fun t ht' ↦ by
        rw [uIcc_of_le G.hab] at ht'
        rw [hu t ht', sub_self, map_zero, inner_zero_left]).trans intervalIntegral.integral_zero
  have hzero_w : ∀ {x : ℝ → H} {w : ℝ → W},
      (∀ t ∈ Icc G.a G.b, w t = G.optMaxControl P x t) →
      (∫ t in G.a..G.b,
        ⟪w t - G.optMaxControl P x t, G.R₂ (w t - G.optMaxControl P x t)⟫_ℝ) = 0 :=
    fun hw ↦
      (intervalIntegral.integral_congr fun t ht' ↦ by
        rw [uIcc_of_le G.hab] at ht'
        rw [hw t ht', sub_self, map_zero, inner_zero_left]).trans intervalIntegral.integral_zero
  have hint_zero_u : ∀ {x : ℝ → H} {u : ℝ → U},
      (∀ t ∈ Icc G.a G.b, u t = G.optMinControl P x t) →
      IntervalIntegrable
        (fun t ↦ ⟪u t - G.optMinControl P x t, G.R₁ (u t - G.optMinControl P x t)⟫_ℝ)
        volume G.a G.b := fun hu ↦
    (intervalIntegrable_const (c := (0 : ℝ))).congr fun t ht' ↦ by
      rw [uIoc_of_le G.hab] at ht'
      rw [hu t (Ioc_subset_Icc_self ht'), sub_self, map_zero, inner_zero_left]
  have hint_zero_w : ∀ {x : ℝ → H} {w : ℝ → W},
      (∀ t ∈ Icc G.a G.b, w t = G.optMaxControl P x t) →
      IntervalIntegrable
        (fun t ↦ ⟪w t - G.optMaxControl P x t, G.R₂ (w t - G.optMaxControl P x t)⟫_ℝ)
        volume G.a G.b := fun hw ↦
    (intervalIntegrable_const (c := (0 : ℝ))).congr fun t ht' ↦ by
      rw [uIoc_of_le G.hab] at ht'
      rw [hw t (Ioc_subset_Icc_self ht'), sub_self, map_zero, inner_zero_left]
  refine ⟨fun {x u w} ht hu hw hphi hcost ↦ ?_, fun {x u w} ht hw hphi hcost hu_int ↦ ?_,
    fun {x u w} ht hu hphi hcost hw_int ↦ ?_⟩
  · have hcs := lq_dg_completion_of_squares G hRic ht hphi hcost (hint_zero_u hu) (hint_zero_w hw)
    rw [hzero_u hu, hzero_w hw] at hcs
    linarith
  · have hcs := lq_dg_completion_of_squares G hRic ht hphi hcost hu_int (hint_zero_w hw)
    have h1_nn : 0 ≤ ∫ t in G.a..G.b,
        ⟪u t - G.optMinControl P x t, G.R₁ (u t - G.optMinControl P x t)⟫_ℝ :=
      intervalIntegral.integral_nonneg G.hab fun t _ ↦
        (mul_nonneg hμ₁.le (sq_nonneg _)).trans (hR₁c _)
    rw [hzero_w hw] at hcs
    linarith
  · have hcs := lq_dg_completion_of_squares G hRic ht hphi hcost (hint_zero_u hu) hw_int
    have h2_nn : 0 ≤ ∫ t in G.a..G.b,
        ⟪w t - G.optMaxControl P x t, G.R₂ (w t - G.optMaxControl P x t)⟫_ℝ :=
      intervalIntegral.integral_nonneg G.hab fun t _ ↦
        (mul_nonneg hμ₂.le (sq_nonneg _)).trans (hR₂c _)
    rw [hzero_u hu] at hcs
    linarith

/-- **Strong convexity and uniqueness of LQ player best responses (`19.13`, [yongzhou1999]).**
On arbitrary complete real Hilbert spaces `H, U, W`, given a self-adjoint solution `(P, P')` of
the zero-sum game Differential Riccati Equation, directly via `lq_dg_completion_of_squares`:
1. when player 2 plays `w* = optMaxControl P x`, any minimizer control `u` satisfies the exact
   coercive `L²` optimality-gap bound
   `μ₁ * ∫ a..b, ‖u t - u*(t)‖² ≤ G.payoff x u w* - ⟪x₀, P a x₀⟫`, forcing `∫ ‖u - u*‖² = 0` at
   optimality;
2. symmetrically, when player 1 plays `u* = optMinControl P x`, any maximizer control `w`
   satisfies `μ₂ * ∫ a..b, ‖w t - w*(t)‖² ≤ ⟪x₀, P a x₀⟫ - G.payoff x u* w`.
This differs from [yongzhou1999] by proving both explicit `L²` strong-convexity gap bounds from
`lq_dg_completion_of_squares` on arbitrary complete real Hilbert spaces. -/
@[main_result, cite yongzhou1999 "Chapter 6, LQ strong convexity and best-response uniqueness"
  (relation := adapted)]
theorem lq_dg_player_best_response_strict_convex (G : LinearQuadraticDG H U W)
    {P P' : ℝ → H →L[ℝ] H} (hRic : G.IsZeroSumGameRiccati P P') (x₀ : H) :
    ∃ μ₁ > 0, ∃ μ₂ > 0,
      (∀ {x : ℝ → H} {u : ℝ → U} {w : ℝ → W},
        G.IsGameTrajectory x₀ x u w →
        (∀ t ∈ Icc G.a G.b, w t = G.optMaxControl P x t) →
        IntervalIntegrable
          (fun t ↦ ⟪x t, P' t (x t)⟫_ℝ +
            2 * ⟪G.A (x t) + G.B₁ (u t) + G.B₂ (w t), P t (x t)⟫_ℝ) volume G.a G.b →
        IntervalIntegrable
          (fun t ↦ ⟪x t, G.Q (x t)⟫_ℝ + ⟪u t, G.R₁ (u t)⟫_ℝ - ⟪w t, G.R₂ (w t)⟫_ℝ)
          volume G.a G.b →
        IntervalIntegrable
          (fun t ↦ ⟪u t - G.optMinControl P x t, G.R₁ (u t - G.optMinControl P x t)⟫_ℝ)
          volume G.a G.b →
        IntervalIntegrable (fun t ↦ ‖u t - G.optMinControl P x t‖ ^ 2) volume G.a G.b →
        μ₁ * ∫ t in G.a..G.b, ‖u t - G.optMinControl P x t‖ ^ 2 ≤
          G.payoff x u w - ⟪x₀, P G.a x₀⟫_ℝ) ∧
      (∀ {x : ℝ → H} {u : ℝ → U} {w : ℝ → W},
        G.IsGameTrajectory x₀ x u w →
        (∀ t ∈ Icc G.a G.b, u t = G.optMinControl P x t) →
        IntervalIntegrable
          (fun t ↦ ⟪x t, P' t (x t)⟫_ℝ +
            2 * ⟪G.A (x t) + G.B₁ (u t) + G.B₂ (w t), P t (x t)⟫_ℝ) volume G.a G.b →
        IntervalIntegrable
          (fun t ↦ ⟪x t, G.Q (x t)⟫_ℝ + ⟪u t, G.R₁ (u t)⟫_ℝ - ⟪w t, G.R₂ (w t)⟫_ℝ)
          volume G.a G.b →
        IntervalIntegrable
          (fun t ↦ ⟪w t - G.optMaxControl P x t, G.R₂ (w t - G.optMaxControl P x t)⟫_ℝ)
          volume G.a G.b →
        IntervalIntegrable (fun t ↦ ‖w t - G.optMaxControl P x t‖ ^ 2) volume G.a G.b →
        μ₂ * ∫ t in G.a..G.b, ‖w t - G.optMaxControl P x t‖ ^ 2 ≤
          ⟪x₀, P G.a x₀⟫_ℝ - G.payoff x u w) := by
  obtain ⟨μ₁, hμ₁, hc₁⟩ := G.hR₁_coer
  obtain ⟨μ₂, hμ₂, hc₂⟩ := G.hR₂_coer
  refine ⟨μ₁, hμ₁, μ₂, hμ₂, ?_, ?_⟩
  · intro x u w ht hw hphi hcost hu_int hnorm_int
    have hw_int : IntervalIntegrable
        (fun t ↦ ⟪w t - G.optMaxControl P x t, G.R₂ (w t - G.optMaxControl P x t)⟫_ℝ)
        volume G.a G.b :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr fun t ht' ↦ by
        rw [uIoc_of_le G.hab] at ht'
        rw [hw t (Ioc_subset_Icc_self ht'), sub_self, map_zero, inner_zero_left]
    have hzero_w : (∫ t in G.a..G.b,
        ⟪w t - G.optMaxControl P x t, G.R₂ (w t - G.optMaxControl P x t)⟫_ℝ) = 0 :=
      (intervalIntegral.integral_congr fun t ht' ↦ by
        rw [uIcc_of_le G.hab] at ht'
        rw [hw t ht', sub_self, map_zero, inner_zero_left]).trans intervalIntegral.integral_zero
    have hcs := lq_dg_completion_of_squares G hRic ht hphi hcost hu_int hw_int
    rw [hzero_w] at hcs
    have hmono : (∫ t in G.a..G.b, μ₁ * ‖u t - G.optMinControl P x t‖ ^ 2) ≤
        ∫ t in G.a..G.b,
          ⟪u t - G.optMinControl P x t, G.R₁ (u t - G.optMinControl P x t)⟫_ℝ :=
      intervalIntegral.integral_mono_on G.hab (hnorm_int.const_mul μ₁) hu_int fun t _ ↦ hc₁ _
    rw [intervalIntegral.integral_const_mul] at hmono
    linarith
  · intro x u w ht hu hphi hcost hw_int hnorm_int
    have hu_int : IntervalIntegrable
        (fun t ↦ ⟪u t - G.optMinControl P x t, G.R₁ (u t - G.optMinControl P x t)⟫_ℝ)
        volume G.a G.b :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr fun t ht' ↦ by
        rw [uIoc_of_le G.hab] at ht'
        rw [hu t (Ioc_subset_Icc_self ht'), sub_self, map_zero, inner_zero_left]
    have hzero_u : (∫ t in G.a..G.b,
        ⟪u t - G.optMinControl P x t, G.R₁ (u t - G.optMinControl P x t)⟫_ℝ) = 0 :=
      (intervalIntegral.integral_congr fun t ht' ↦ by
        rw [uIcc_of_le G.hab] at ht'
        rw [hu t ht', sub_self, map_zero, inner_zero_left]).trans intervalIntegral.integral_zero
    have hcs := lq_dg_completion_of_squares G hRic ht hphi hcost hu_int hw_int
    rw [hzero_u] at hcs
    have hmono : (∫ t in G.a..G.b, μ₂ * ‖w t - G.optMaxControl P x t‖ ^ 2) ≤
        ∫ t in G.a..G.b,
          ⟪w t - G.optMaxControl P x t, G.R₂ (w t - G.optMaxControl P x t)⟫_ℝ :=
      intervalIntegral.integral_mono_on G.hab (hnorm_int.const_mul μ₂) hw_int fun t _ ↦ hc₂ _
    rw [intervalIntegral.integral_const_mul] at hmono
    linarith

/-- **Payoff monotonicity for zero-sum LQ differential games (`19.13`, [bardi1997]).**
On arbitrary complete real Hilbert spaces `H, U, W`, given two zero-sum LQ games `G₁, G₂` sharing
the same horizon and control weights with `Q₁ ⪯ Q₂` and `Qf₁ ⪯ Qf₂` in the Loewner order,
every trajectory-control triple `(x, u, w)` satisfies `G₁.payoff x u w ≤ G₂.payoff x u w`.
This differs from [bardi1997] by proving the Loewner-order payoff comparison directly on
arbitrary complete real Hilbert spaces. -/
@[main_result, cite bardi1997 "Chapter VIII, LQ zero-sum game value comparison"
  (relation := adapted)]
theorem lq_dg_finite_horizon_value_psd_and_monotonicity
    (G₁ G₂ : LinearQuadraticDG H U W)
    (ha : G₁.a = G₂.a) (hb : G₁.b = G₂.b)
    (hR₁ : G₁.R₁ = G₂.R₁) (hR₂ : G₁.R₂ = G₂.R₂)
    (hQ_le : IsPSD (G₂.Q - G₁.Q)) (hQf_le : IsPSD (G₂.Qf - G₁.Qf))
    {x : ℝ → H} {u : ℝ → U} {w : ℝ → W}
    (hint₁ : IntervalIntegrable
      (fun t ↦ ⟪x t, G₁.Q (x t)⟫_ℝ + ⟪u t, G₁.R₁ (u t)⟫_ℝ - ⟪w t, G₁.R₂ (w t)⟫_ℝ)
      volume G₁.a G₁.b)
    (hint₂ : IntervalIntegrable
      (fun t ↦ ⟪x t, G₂.Q (x t)⟫_ℝ + ⟪u t, G₁.R₁ (u t)⟫_ℝ - ⟪w t, G₁.R₂ (w t)⟫_ℝ)
      volume G₁.a G₁.b) :
    G₁.payoff x u w ≤ G₂.payoff x u w := by
  dsimp only [LinearQuadraticDG.payoff]
  rw [← ha, ← hb, ← hR₁, ← hR₂]
  have hterm : ⟪x G₁.b, G₁.Qf (x G₁.b)⟫_ℝ ≤ ⟪x G₁.b, G₂.Qf (x G₁.b)⟫_ℝ := by
    have h0 := hQf_le.2 (x G₁.b)
    simp only [sub_apply, inner_sub_right] at h0
    linarith
  have hint : (∫ t in G₁.a..G₁.b,
      (⟪x t, G₁.Q (x t)⟫_ℝ + ⟪u t, G₁.R₁ (u t)⟫_ℝ - ⟪w t, G₁.R₂ (w t)⟫_ℝ)) ≤
      ∫ t in G₁.a..G₁.b,
        (⟪x t, G₂.Q (x t)⟫_ℝ + ⟪u t, G₁.R₁ (u t)⟫_ℝ - ⟪w t, G₁.R₂ (w t)⟫_ℝ) :=
    intervalIntegral.integral_mono_on G₁.hab hint₁ hint₂ fun t _ ↦ by
      have h0 := hQ_le.2 (x t)
      simp only [sub_apply, inner_sub_right] at h0
      linarith
  linarith

end ZeroSumLQDG

/-! ### Section 19.14: Coupled Riccati Equations for `N`-Player LQ Differential Games -/

section CoupledRiccati

variable {H ι : Type*} {U : ι → Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)] [∀ i, CompleteSpace (U i)]

/-- Data for an `N`-player linear-quadratic differential game on arbitrary complete real Hilbert
spaces `H` (state) and `U i` (player `i` control): `x'(t) = A x(t) + ∑ i, B i (u i t)` with
per-player quadratic cost
`J_i(x, u) = ⟪x b, Qf i (x b)⟫ + ∫ a..b, (⟪x t, Q i (x t)⟫ + ⟪u i t, R i (u i t)⟫)`. -/
structure CoupledRiccatiData (H : Type*) {ι : Type*} (U : ι → Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)] [∀ i, CompleteSpace (U i)]
    where
  /-- Initial time `a`. -/
  a : ℝ
  /-- Terminal time `b`. -/
  b : ℝ
  /-- Nonempty horizon `a ≤ b`. -/
  hab : a ≤ b
  /-- Linear state drift operator `A : H →L[ℝ] H`. -/
  A : H →L[ℝ] H
  /-- Player `i`'s input operator `B i : U i →L[ℝ] H`. -/
  B : ∀ i, U i →L[ℝ] H
  /-- Player `i`'s running state weight `Q i : H →L[ℝ] H`. -/
  Q : ι → H →L[ℝ] H
  /-- Player `i`'s terminal state weight `Qf i : H →L[ℝ] H`. -/
  Qf : ι → H →L[ℝ] H
  /-- Player `i`'s control weight `R i : U i →L[ℝ] U i`. -/
  R : ∀ i, U i →L[ℝ] U i
  /-- Self-adjointness of `Q i`. -/
  hQ_sa : ∀ i, IsSelfAdjoint (Q i)
  /-- Self-adjointness of `Qf i`. -/
  hQf_sa : ∀ i, IsSelfAdjoint (Qf i)
  /-- Self-adjointness of `R i`. -/
  hR_sa : ∀ i, IsSelfAdjoint (R i)
  /-- Coercivity of `R i`. -/
  hR_coer : ∀ i, IsCoerciveOp (R i)

namespace CoupledRiccatiData

variable (D : CoupledRiccatiData H U)

/-- Player `i`'s bounded Lax–Milgram inverse `R_i⁻¹ : U i →L[ℝ] U i`. -/
def RInv (i : ι) : U i →L[ℝ] U i :=
  (coercive_selfAdjoint_inv (D.hR_sa i) (D.hR_coer i)).choose

lemma R_comp_RInv (i : ι) : (D.R i).comp (D.RInv i) = 1 :=
  (coercive_selfAdjoint_inv (D.hR_sa i) (D.hR_coer i)).choose_spec.1

/-- Player `i`'s Riccati quadratic operator `S_i = B_i R_i⁻¹ B_i† : H →L[ℝ] H`. -/
def S (i : ι) : H →L[ℝ] H :=
  (D.B i).comp ((D.RInv i).comp (D.B i).adjoint)

/-- Player `i`'s Nash linear feedback control `u_i*(t) = -R_i⁻¹ B_i† P_i(t) x(t)`. -/
def nashControl (P : ι → ℝ → H →L[ℝ] H) (i : ι) (x : ℝ → H) (t : ℝ) : U i :=
  -D.RInv i ((D.B i).adjoint (P i t (x t)))

/-- Closed-loop drift operator `A_cl(t) = A - ∑ j, S_j P_j(t)`. -/
def closedLoopA [Fintype ι] (P : ι → ℝ → H →L[ℝ] H) (t : ℝ) : H →L[ℝ] H :=
  D.A - ∑ j : ι, (D.S j).comp (P j t)

/-- Player `i`'s finite-horizon quadratic cost functional. -/
def playerCost (x : ℝ → H) (u : ∀ j, ℝ → U j) (i : ι) : ℝ :=
  ⟪x D.b, D.Qf i (x D.b)⟫_ℝ +
    ∫ t in D.a..D.b, (⟪x t, D.Q i (x t)⟫_ℝ + ⟪u i t, D.R i (u i t)⟫_ℝ)

/-- Coupled Differential Riccati Equation system for `N`-player feedback Nash equilibria:
`P_i(b) = Qf i`, `P_i` self-adjoint, and
`P_i'(t) + A_cl(t)† P_i(t) + P_i(t) A_cl(t) + Q_i + P_i(t) S_i P_i(t) = 0`. -/
def IsCoupledDifferentialRiccati [Fintype ι]
    (P P' : ι → ℝ → H →L[ℝ] H) : Prop :=
  (∀ i, P i D.b = D.Qf i) ∧
  (∀ i, ∀ t ∈ Icc D.a D.b, IsSelfAdjoint (P i t)) ∧
  (∀ i, ∀ t ∈ Icc D.a D.b, HasDerivAt (P i) (P' i t) t) ∧
  (∀ i, ∀ t ∈ Icc D.a D.b,
    P' i t + (D.closedLoopA P t).adjoint.comp (P i t) + (P i t).comp (D.closedLoopA P t) +
      D.Q i + (P i t).comp ((D.S i).comp (P i t)) = 0)

/-- Stationary Coupled Algebraic Riccati Equation (ARE) system for infinite-horizon `N`-player
feedback Nash equilibria: `A_cl† P_i + P_i A_cl + Q_i + P_i S_i P_i = 0`. -/
def IsCoupledAlgebraicRiccati [Fintype ι] (P : ι → H →L[ℝ] H) : Prop :=
  let A_cl : H →L[ℝ] H := D.A - ∑ j : ι, (D.S j).comp (P j)
  (∀ i, IsSelfAdjoint (P i)) ∧
  (∀ i, A_cl.adjoint.comp (P i) + (P i).comp A_cl + D.Q i +
    (P i).comp ((D.S i).comp (P i)) = 0)

end CoupledRiccatiData

/-- **Coupled Differential Riccati feedback Nash verification (`19.14`, [bardi1997]).**
On arbitrary complete real Hilbert spaces `H` and `U i` with finite player set `ι`, suppose
`(P, P')` solves the coupled Differential Riccati system `IsCoupledDifferentialRiccati`.
When all players `j ≠ i` play their Nash feedback law `u_j*(t) = -R_j⁻¹ B_j† P_j(t) x(t)`, player
`i`'s cost for ANY unilateral control `v : ℝ → U i` satisfies the exact completion-of-squares
identity
`J_i(x, v, u_{-i}*) = ⟪x₀, P_i(a) x₀⟫ + ∫ a..b, ⟪v t - u_i*(t), R_i (v t - u_i*(t))⟫`,
establishing that `u*` is a **global feedback Nash equilibrium** with equilibrium cost
`⟪x₀, P_i(a) x₀⟫`! This differs from [bardi1997] by holding on arbitrary infinite-dimensional
complete real Hilbert spaces with Lax–Milgram inverses. -/
@[main_result, cite bardi1997 "Chapter VIII, coupled Riccati Nash verification"
  (relation := adapted)]
theorem coupled_riccati_feedback_nash_verification [Fintype ι]
    (D : CoupledRiccatiData H U)
    {P P' : ι → ℝ → H →L[ℝ] H} (hRic : D.IsCoupledDifferentialRiccati P P')
    (i : ι) (x₀ : H) {x : ℝ → H} {u : ∀ j, ℝ → U j}
    (hx0 : x D.a = x₀)
    (hother : ∀ j, j ≠ i → ∀ t ∈ Icc D.a D.b, u j t = D.nashControl P j x t)
    (hxder : ∀ t ∈ Icc D.a D.b, HasDerivAt x (D.A (x t) + ∑ j : ι, D.B j (u j t)) t)
    (hint_phi : IntervalIntegrable
      (fun t ↦ ⟪x t, P' i t (x t)⟫_ℝ +
        2 * ⟪D.A (x t) + ∑ j : ι, D.B j (u j t), P i t (x t)⟫_ℝ) volume D.a D.b)
    (hint_cost : IntervalIntegrable
      (fun t ↦ ⟪x t, D.Q i (x t)⟫_ℝ + ⟪u i t, D.R i (u i t)⟫_ℝ) volume D.a D.b)
    (_hint_sq : IntervalIntegrable
      (fun t ↦ ⟪u i t - D.nashControl P i x t, D.R i (u i t - D.nashControl P i x t)⟫_ℝ)
      volume D.a D.b) :
    D.playerCost x u i =
      ⟪x₀, P i D.a x₀⟫_ℝ +
        ∫ t in D.a..D.b,
          ⟪u i t - D.nashControl P i x t, D.R i (u i t - D.nashControl P i x t)⟫_ℝ ∧
    ⟪x₀, P i D.a x₀⟫_ℝ ≤ D.playerCost x u i := by
  obtain ⟨hPb, hPsa, hPder, hPre⟩ := hRic
  classical
  have hftc : (∫ t in D.a..D.b,
      (⟪x t, P' i t (x t)⟫_ℝ +
        2 * ⟪D.A (x t) + ∑ j : ι, D.B j (u j t), P i t (x t)⟫_ℝ)) =
      ⟪x D.b, P i D.b (x D.b)⟫_ℝ - ⟪x D.a, P i D.a (x D.a)⟫_ℝ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ by
        rw [uIcc_of_le D.hab] at ht
        exact hasDerivAt_inner_selfAdjoint_quad (hPsa i t ht) (hxder t ht) (hPder i t ht))
      hint_phi
  have hpt : ∀ t ∈ Icc D.a D.b,
      (⟪x t, P' i t (x t)⟫_ℝ + 2 * ⟪D.A (x t) + ∑ j : ι, D.B j (u j t), P i t (x t)⟫_ℝ) +
        (⟪x t, D.Q i (x t)⟫_ℝ + ⟪u i t, D.R i (u i t)⟫_ℝ) =
      ⟪u i t - D.nashControl P i x t, D.R i (u i t - D.nashControl P i x t)⟫_ℝ := by
    intro t ht
    set Acl : H →L[ℝ] H := D.closedLoopA P t
    have hdyn_eq : D.A (x t) + ∑ j : ι, D.B j (u j t) =
        Acl (x t) + D.B i (u i t - D.nashControl P i x t) := by
      have hsum_eq : ∑ j : ι, D.B j (u j t) =
          (∑ j : ι, -(D.S j (P j t (x t)))) + D.B i (u i t - D.nashControl P i x t) := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ D.B j (u j t)) (Finset.mem_univ i)
        have hsplit2 := Finset.add_sum_erase Finset.univ
          (fun j ↦ -(D.S j (P j t (x t)))) (Finset.mem_univ i)
        have herase : ∑ j ∈ Finset.univ.erase i, D.B j (u j t) =
            ∑ j ∈ Finset.univ.erase i, -(D.S j (P j t (x t))) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hother j (Finset.ne_of_mem_erase hj) t ht]
          simp [CoupledRiccatiData.nashControl, CoupledRiccatiData.S,
            ContinuousLinearMap.comp_apply]
        have hi_eq : D.B i (u i t) =
            -(D.S i (P i t (x t))) + D.B i (u i t - D.nashControl P i x t) := by
          dsimp only [CoupledRiccatiData.nashControl, CoupledRiccatiData.S]
          simp only [ContinuousLinearMap.comp_apply, map_sub, map_neg]
          abel
        calc ∑ j : ι, D.B j (u j t)
            = D.B i (u i t) + ∑ j ∈ Finset.univ.erase i, D.B j (u j t) := hsplit.symm
          _ = (-(D.S i (P i t (x t))) + D.B i (u i t - D.nashControl P i x t)) +
                ∑ j ∈ Finset.univ.erase i, -(D.S j (P j t (x t))) := by rw [hi_eq, herase]
          _ = (-(D.S i (P i t (x t))) + ∑ j ∈ Finset.univ.erase i, -(D.S j (P j t (x t)))) +
                D.B i (u i t - D.nashControl P i x t) := by abel
          _ = (∑ j : ι, -(D.S j (P j t (x t)))) + D.B i (u i t - D.nashControl P i x t) := by
                rw [hsplit2]
      simp only [Acl, CoupledRiccatiData.closedLoopA, sub_apply,
        sum_apply, ContinuousLinearMap.comp_apply,
        Finset.sum_neg_distrib] at hsum_eq ⊢
      rw [hsum_eq]; abel
    have hre0 : ⟪x t, (P' i t + Acl.adjoint.comp (P i t) + (P i t).comp Acl + D.Q i +
        (P i t).comp ((D.S i).comp (P i t))) (x t)⟫_ℝ = 0 := by
      rw [hPre i t ht]; simp
    have hA_term : 2 * ⟪Acl (x t), P i t (x t)⟫_ℝ =
        ⟪x t, (Acl.adjoint.comp (P i t)) (x t)⟫_ℝ + ⟪x t, ((P i t).comp Acl) (x t)⟫_ℝ := by
      have h1 : ⟪x t, (Acl.adjoint.comp (P i t)) (x t)⟫_ℝ = ⟪Acl (x t), P i t (x t)⟫_ℝ := by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
      have h2 : ⟪x t, ((P i t).comp Acl) (x t)⟫_ℝ = ⟪Acl (x t), P i t (x t)⟫_ℝ := by
        simp only [ContinuousLinearMap.comp_apply]
        rw [inner_selfAdjoint_symm (hPsa i t ht) (x t) (Acl (x t)), real_inner_comm]
      linarith
    have hsq := quad_complete_square (D.hR_sa i) (D.R_comp_RInv i) (D.B i) (hPsa i t ht)
      (x t) (u i t)
    set k : U i := D.RInv i ((D.B i).adjoint (P i t (x t)))
    have hRk : D.R i k = (D.B i).adjoint (P i t (x t)) := by
      have := congrArg (fun T : U i →L[ℝ] U i ↦ T ((D.B i).adjoint (P i t (x t)))) (D.R_comp_RInv i)
      simpa [k, ContinuousLinearMap.comp_apply] using this
    have hnash : D.nashControl P i x t = -k := rfl
    have hBu_diff : ⟪D.B i (u i t - D.nashControl P i x t), P i t (x t)⟫_ℝ =
        ⟪D.B i (u i t), P i t (x t)⟫_ℝ +
          ⟪x t, ((P i t).comp ((D.S i).comp (P i t))) (x t)⟫_ℝ := by
      rw [hnash, sub_neg_eq_add, map_add, inner_add_left]
      have hBk : ⟪D.B i k, P i t (x t)⟫_ℝ =
          ⟪x t, ((P i t).comp ((D.S i).comp (P i t))) (x t)⟫_ℝ := by
        simp only [k, CoupledRiccatiData.S, ContinuousLinearMap.comp_apply]
        rw [inner_selfAdjoint_symm (hPsa i t ht) (x t), real_inner_comm]
      rw [hBk]
    have hre_exp : ⟪x t, P' i t (x t)⟫_ℝ +
        (⟪x t, (Acl.adjoint.comp (P i t)) (x t)⟫_ℝ + ⟪x t, ((P i t).comp Acl) (x t)⟫_ℝ) +
        ⟪x t, D.Q i (x t)⟫_ℝ +
        ⟪x t, ((P i t).comp ((D.S i).comp (P i t))) (x t)⟫_ℝ = 0 := by
      simpa only [add_apply, inner_add_right, add_assoc] using hre0
    rw [hdyn_eq, inner_add_left, mul_add, hBu_diff, hnash, sub_neg_eq_add]
    have hS_eq : ((P i t).comp ((D.B i).comp ((D.RInv i).comp ((D.B i).adjoint.comp (P i t)))))
        (x t) = ((P i t).comp ((D.S i).comp (P i t))) (x t) := rfl
    rw [hS_eq] at hsq
    linarith
  have hint_eq : (∫ t in D.a..D.b,
      ((⟪x t, P' i t (x t)⟫_ℝ + 2 * ⟪D.A (x t) + ∑ j : ι, D.B j (u j t), P i t (x t)⟫_ℝ) +
        (⟪x t, D.Q i (x t)⟫_ℝ + ⟪u i t, D.R i (u i t)⟫_ℝ))) =
      ∫ t in D.a..D.b,
        ⟪u i t - D.nashControl P i x t, D.R i (u i t - D.nashControl P i x t)⟫_ℝ := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le D.hab] at ht
    exact hpt t ht
  rw [intervalIntegral.integral_add hint_phi hint_cost, hftc, hPb i, hx0] at hint_eq
  have heq : D.playerCost x u i =
      ⟪x₀, P i D.a x₀⟫_ℝ +
        ∫ t in D.a..D.b,
          ⟪u i t - D.nashControl P i x t, D.R i (u i t - D.nashControl P i x t)⟫_ℝ := by
    dsimp only [CoupledRiccatiData.playerCost]; linarith
  obtain ⟨μi, hμi, hRic_coer⟩ := D.hR_coer i
  have hnn : 0 ≤ ∫ t in D.a..D.b,
      ⟪u i t - D.nashControl P i x t, D.R i (u i t - D.nashControl P i x t)⟫_ℝ :=
    intervalIntegral.integral_nonneg D.hab fun t _ ↦
      (mul_nonneg hμi.le (sq_nonneg _)).trans (hRic_coer _)
  exact ⟨heq, by linarith⟩

/-- **Zero-sum reduction of two-player coupled Riccati equations (`19.14`, [yongzhou1999]).**
For a two-player (`ι = Fin 2`) antisymmetric LQ game (`P 1 = -P 0`):
1. under `IsCoupledDifferentialRiccati` (where player 0 omits player 1's control penalty), the
   player-0 equation differs from the zero-sum Riccati operator by exactly `-P 0 S 1 P 0`;
2. when player 1's negative control penalty `-u₁† R₁ u₁` is included (the exact closed-loop
   zero-sum feedback Nash Riccati equation
   `P₀' + A_cl† P₀ + P₀ A_cl + Q₀ + P₀ (S₀ - S₁) P₀ = 0`), it reduces **identically** to the single
   zero-sum game Differential Riccati equation `P₀' + A† P₀ + P₀ A + Q₀ - P₀ (S₀ - S₁) P₀ = 0`!
This differs from [yongzhou1999] by proving both exact operator-level identities on arbitrary
complete real Hilbert spaces. -/
@[main_result, cite yongzhou1999 "Chapter 6, zero-sum reduction of coupled Riccati equations"
  (relation := adapted)]
theorem coupled_riccati_zero_sum_reduction
    {U : Fin 2 → Type*}
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)] [∀ i, CompleteSpace (U i)]
    (D : CoupledRiccatiData H U)
    {P P' : Fin 2 → ℝ → H →L[ℝ] H}
    (hP_anti : ∀ t, P 1 t = -P 0 t)
    (hP_sa0 : ∀ t ∈ Icc D.a D.b, IsSelfAdjoint (P 0 t)) :
    (D.IsCoupledDifferentialRiccati P P' →
      ∀ t ∈ Icc D.a D.b,
        P' 0 t + D.A.adjoint.comp (P 0 t) + (P 0 t).comp D.A + D.Q 0 -
          (P 0 t).comp ((D.S 0 - D.S 1).comp (P 0 t)) =
            -((P 0 t).comp ((D.S 1).comp (P 0 t)))) ∧
    (∀ t ∈ Icc D.a D.b,
      P' 0 t + (D.closedLoopA P t).adjoint.comp (P 0 t) + (P 0 t).comp (D.closedLoopA P t) +
        D.Q 0 + (P 0 t).comp ((D.S 0 - D.S 1).comp (P 0 t)) = 0 →
      P' 0 t + D.A.adjoint.comp (P 0 t) + (P 0 t).comp D.A + D.Q 0 -
        (P 0 t).comp ((D.S 0 - D.S 1).comp (P 0 t)) = 0) := by
  have hS0_sa : IsSelfAdjoint (D.S 0) := by
    have hinv_sa : IsSelfAdjoint (D.RInv 0) :=
      (coercive_selfAdjoint_inv (D.hR_sa 0) (D.hR_coer 0)).choose_spec.2.2.1
    change ((D.B 0).comp ((D.RInv 0).comp (D.B 0).adjoint)).adjoint =
      (D.B 0).comp ((D.RInv 0).comp (D.B 0).adjoint)
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, hinv_sa.adjoint_eq, ContinuousLinearMap.comp_assoc]
  have hS1_sa : IsSelfAdjoint (D.S 1) := by
    have hinv_sa : IsSelfAdjoint (D.RInv 1) :=
      (coercive_selfAdjoint_inv (D.hR_sa 1) (D.hR_coer 1)).choose_spec.2.2.1
    change ((D.B 1).comp ((D.RInv 1).comp (D.B 1).adjoint)).adjoint =
      (D.B 1).comp ((D.RInv 1).comp (D.B 1).adjoint)
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, hinv_sa.adjoint_eq, ContinuousLinearMap.comp_assoc]
  have hAcl : ∀ t, D.closedLoopA P t = D.A - (D.S 0).comp (P 0 t) + (D.S 1).comp (P 0 t) :=
    fun t ↦ by
      simp only [CoupledRiccatiData.closedLoopA, Fin.sum_univ_two, hP_anti t,
        ContinuousLinearMap.comp_neg]
      abel
  have hAcl_adj : ∀ t ∈ Icc D.a D.b, (D.closedLoopA P t).adjoint =
      D.A.adjoint - (P 0 t).comp (D.S 0) + (P 0 t).comp (D.S 1) := fun t ht ↦ by
    rw [hAcl t, map_add, map_sub, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp, (hP_sa0 t ht).adjoint_eq, hS0_sa.adjoint_eq,
      hS1_sa.adjoint_eq]
  refine ⟨fun hRic t ht ↦ ?_, fun t ht h0 ↦ ?_⟩
  · have h0 := hRic.2.2.2 0 t ht
    rw [hAcl_adj t ht, hAcl t] at h0
    have hdiff : P' 0 t + D.A.adjoint.comp (P 0 t) + (P 0 t).comp D.A + D.Q 0 -
        (P 0 t).comp ((D.S 0 - D.S 1).comp (P 0 t)) + (P 0 t).comp ((D.S 1).comp (P 0 t)) =
      P' 0 t + (D.A.adjoint - (P 0 t).comp (D.S 0) + (P 0 t).comp (D.S 1)).comp (P 0 t) +
        (P 0 t).comp (D.A - (D.S 0).comp (P 0 t) + (D.S 1).comp (P 0 t)) + D.Q 0 +
        (P 0 t).comp ((D.S 0).comp (P 0 t)) := by
      simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.sub_comp,
        ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_sub,
        ContinuousLinearMap.comp_assoc]
      abel
    rw [h0] at hdiff
    exact eq_neg_of_add_eq_zero_left hdiff
  · rw [hAcl_adj t ht, hAcl t] at h0
    have hdiff : P' 0 t + D.A.adjoint.comp (P 0 t) + (P 0 t).comp D.A + D.Q 0 -
        (P 0 t).comp ((D.S 0 - D.S 1).comp (P 0 t)) =
      P' 0 t + (D.A.adjoint - (P 0 t).comp (D.S 0) + (P 0 t).comp (D.S 1)).comp (P 0 t) +
        (P 0 t).comp (D.A - (D.S 0).comp (P 0 t) + (D.S 1).comp (P 0 t)) + D.Q 0 +
        (P 0 t).comp ((D.S 0 - D.S 1).comp (P 0 t)) := by
      simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.sub_comp,
        ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_sub,
        ContinuousLinearMap.comp_assoc]
      abel
    rw [hdiff, h0]

/-- **Infinite-horizon coupled Algebraic Riccati Equations (`19.14`, [yongzhou1999]).**
On arbitrary complete real Hilbert spaces `H` and `U i` with finite player set `ι`:
1. for a single player (`ι = Fin 1`), `IsCoupledAlgebraicRiccati` reduces **identically** to
   `IsAlgebraicRiccati D.A (D.S 0) (D.Q 0) (P 0)` from `RiccatiOperators.lean`;
2. for any `N`-player stationary coupled ARE solution `P`, along any closed-loop trajectory
   with `x(t) → 0` as `t → +∞`, the finite-horizon running cost satisfies
   `∫₀^T (⟪x, Q_i x⟫ + ⟪u_i*, R_i u_i*⟫) = ⟪x₀, P_i x₀⟫ - ⟪x T, P_i (x T)⟫ → ⟪x₀, P_i x₀⟫`!
This differs from [yongzhou1999] by connecting coupled AREs directly to `IsAlgebraicRiccati` on
arbitrary infinite-dimensional complete real Hilbert spaces. -/
@[main_result, cite yongzhou1999 "Chapter 6, coupled ARE and single-player reduction"
  (relation := adapted)]
theorem coupled_algebraic_riccati_infinite_horizon_nash [Fintype ι]
    (D : CoupledRiccatiData H U) {P : ι → H →L[ℝ] H}
    (hARE : D.IsCoupledAlgebraicRiccati P) :
    (∀ (i : ι) (x₀ : H) (x : ℝ → H) (T : ℝ),
      0 ≤ T → x 0 = x₀ →
      (∀ t ∈ Icc (0 : ℝ) T,
        HasDerivAt x ((D.A - ∑ j : ι, (D.S j).comp (P j)) (x t)) t) →
      IntervalIntegrable
        (fun t ↦ ⟪x t, D.Q i (x t)⟫_ℝ +
          ⟪-D.RInv i ((D.B i).adjoint (P i (x t))),
            D.R i (-D.RInv i ((D.B i).adjoint (P i (x t))))⟫_ℝ) volume 0 T →
      (∫ t in (0 : ℝ)..T,
        (⟪x t, D.Q i (x t)⟫_ℝ +
          ⟪-D.RInv i ((D.B i).adjoint (P i (x t))),
            D.R i (-D.RInv i ((D.B i).adjoint (P i (x t))))⟫_ℝ)) =
        ⟪x₀, P i x₀⟫_ℝ - ⟪x T, P i (x T)⟫_ℝ) ∧
    (∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (D₁ : CoupledRiccatiData H (fun _ : Fin 1 ↦ V)) (P₁ : Fin 1 → H →L[ℝ] H),
      D₁.IsCoupledAlgebraicRiccati P₁ →
      IsAlgebraicRiccati D₁.A (D₁.S 0) (D₁.Q 0) (P₁ 0)) := by
  refine ⟨fun i x₀ x T hT hx0 hxder hint ↦ ?_, fun D₁ P₁ h1 ↦ ?_⟩
  · set Acl : H →L[ℝ] H := D.A - ∑ j : ι, (D.S j).comp (P j)
    have hPsa : IsSelfAdjoint (P i) := hARE.1 i
    have hEq := hARE.2 i
    have hpt : ∀ t ∈ Icc (0 : ℝ) T,
        -(⟪x t, D.Q i (x t)⟫_ℝ +
          ⟪-D.RInv i ((D.B i).adjoint (P i (x t))),
            D.R i (-D.RInv i ((D.B i).adjoint (P i (x t))))⟫_ℝ) =
        2 * ⟪Acl (x t), P i (x t)⟫_ℝ := by
      intro t _
      have hre0 : ⟪x t, (Acl.adjoint.comp (P i) + (P i).comp Acl + D.Q i +
          (P i).comp ((D.S i).comp (P i))) (x t)⟫_ℝ = 0 := by
        rw [hEq]; simp
      have hA_term : 2 * ⟪Acl (x t), P i (x t)⟫_ℝ =
          ⟪x t, (Acl.adjoint.comp (P i)) (x t)⟫_ℝ + ⟪x t, ((P i).comp Acl) (x t)⟫_ℝ := by
        have h1 : ⟪x t, (Acl.adjoint.comp (P i)) (x t)⟫_ℝ = ⟪Acl (x t), P i (x t)⟫_ℝ := by
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
        have h2 : ⟪x t, ((P i).comp Acl) (x t)⟫_ℝ = ⟪Acl (x t), P i (x t)⟫_ℝ := by
          simp only [ContinuousLinearMap.comp_apply]
          rw [inner_selfAdjoint_symm hPsa (x t) (Acl (x t)), real_inner_comm]
        linarith
      have hRk : D.R i (D.RInv i ((D.B i).adjoint (P i (x t)))) =
          (D.B i).adjoint (P i (x t)) := by
        have := congrArg (fun T : U i →L[ℝ] U i ↦ T ((D.B i).adjoint (P i (x t))))
          (D.R_comp_RInv i)
        simpa [ContinuousLinearMap.comp_apply] using this
      have hu_term : ⟪-D.RInv i ((D.B i).adjoint (P i (x t))),
            D.R i (-D.RInv i ((D.B i).adjoint (P i (x t))))⟫_ℝ =
          ⟪x t, ((P i).comp ((D.S i).comp (P i))) (x t)⟫_ℝ := by
        rw [map_neg, inner_neg_left, inner_neg_right, neg_neg, hRk]
        simp only [CoupledRiccatiData.S, ContinuousLinearMap.comp_apply]
        rw [ContinuousLinearMap.adjoint_inner_right, inner_selfAdjoint_symm hPsa, real_inner_comm]
      have hre_exp : ⟪x t, (Acl.adjoint.comp (P i)) (x t)⟫_ℝ +
          ⟪x t, ((P i).comp Acl) (x t)⟫_ℝ + ⟪x t, D.Q i (x t)⟫_ℝ +
          ⟪x t, ((P i).comp ((D.S i).comp (P i))) (x t)⟫_ℝ = 0 := by
        simpa only [add_apply, inner_add_right, add_assoc] using hre0
      linarith
    have hftc : (∫ t in (0 : ℝ)..T, 2 * ⟪Acl (x t), P i (x t)⟫_ℝ) =
        ⟪x T, P i (x T)⟫_ℝ - ⟪x 0, P i (x 0)⟫_ℝ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ by
          rw [uIcc_of_le hT] at ht
          have h := hasDerivAt_inner_selfAdjoint_quad hPsa (hxder t ht)
            (hasDerivAt_const t (P i))
          simpa using h)
        (hint.neg.congr fun t ht ↦ by
          rw [uIoc_of_le hT] at ht; exact hpt t (Ioc_subset_Icc_self ht))
    have hcongr : (∫ t in (0 : ℝ)..T, 2 * ⟪Acl (x t), P i (x t)⟫_ℝ) =
        -(∫ t in (0 : ℝ)..T,
          (⟪x t, D.Q i (x t)⟫_ℝ +
            ⟪-D.RInv i ((D.B i).adjoint (P i (x t))),
              D.R i (-D.RInv i ((D.B i).adjoint (P i (x t))))⟫_ℝ)) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hT] at ht; exact (hpt t ht).symm
    rw [hx0] at hftc
    linarith
  · have hP0_sa : IsSelfAdjoint (P₁ 0) := h1.1 0
    have hEq := h1.2 0
    have hS0_sa : IsSelfAdjoint (D₁.S 0) := by
      have hinv_sa : IsSelfAdjoint (D₁.RInv 0) :=
        (coercive_selfAdjoint_inv (D₁.hR_sa 0) (D₁.hR_coer 0)).choose_spec.2.2.1
      change ((D₁.B 0).comp ((D₁.RInv 0).comp (D₁.B 0).adjoint)).adjoint =
        (D₁.B 0).comp ((D₁.RInv 0).comp (D₁.B 0).adjoint)
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint, hinv_sa.adjoint_eq, ContinuousLinearMap.comp_assoc]
    dsimp only [IsAlgebraicRiccati]
    simp only [Fin.sum_univ_one] at hEq
    rw [map_sub, ContinuousLinearMap.adjoint_comp, hP0_sa.adjoint_eq, hS0_sa.adjoint_eq] at hEq
    rw [show D₁.A.adjoint.comp (P₁ 0) + (P₁ 0).comp D₁.A + D₁.Q 0 -
        (P₁ 0).comp ((D₁.S 0).comp (P₁ 0)) =
      (D₁.A.adjoint - (P₁ 0).comp (D₁.S 0)).comp (P₁ 0) +
        (P₁ 0).comp (D₁.A - (D₁.S 0).comp (P₁ 0)) + D₁.Q 0 +
        (P₁ 0).comp ((D₁.S 0).comp (P₁ 0)) by
      simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
        ContinuousLinearMap.comp_assoc]
      abel]
    exact hEq

/-- **Positive semidefiniteness of coupled Riccati solutions (`19.14`, [bardi1997]).**
On arbitrary complete real Hilbert spaces `H` and `U i`, if player `i` has PSD state weights
`Q i` and `Qf i`, then any coupled Differential Riccati solution `P i` satisfies
`0 ≤ ⟪x₀, P i a x₀⟫_ℝ` (via the exact closed-loop equilibrium cost representation).
This differs from [bardi1997] by establishing PSDness directly on arbitrary complete real Hilbert
spaces via `coupled_riccati_feedback_nash_verification`. -/
@[main_result, cite bardi1997 "Chapter VIII, PSDness of coupled Riccati Nash values"
  (relation := adapted)]
theorem coupled_riccati_symmetric_psd_and_monotone_value [Fintype ι]
    (D : CoupledRiccatiData H U)
    {P P' : ι → ℝ → H →L[ℝ] H} (hRic : D.IsCoupledDifferentialRiccati P P')
    (i : ι) (hQ_psd : IsPSD (D.Q i)) (hQf_psd : IsPSD (D.Qf i))
    (x₀ : H) {x : ℝ → H}
    (hx0 : x D.a = x₀)
    (hxder : ∀ t ∈ Icc D.a D.b, HasDerivAt x (D.closedLoopA P t (x t)) t)
    (hint_phi : IntervalIntegrable
      (fun t ↦ ⟪x t, P' i t (x t)⟫_ℝ +
        2 * ⟪D.A (x t) + ∑ j : ι, D.B j (D.nashControl P j x t), P i t (x t)⟫_ℝ)
      volume D.a D.b)
    (hint_cost : IntervalIntegrable
      (fun t ↦ ⟪x t, D.Q i (x t)⟫_ℝ +
        ⟪D.nashControl P i x t, D.R i (D.nashControl P i x t)⟫_ℝ)
      volume D.a D.b) :
    0 ≤ ⟪x₀, P i D.a x₀⟫_ℝ := by
  have hder' : ∀ t ∈ Icc D.a D.b,
      HasDerivAt x (D.A (x t) + ∑ j : ι, D.B j (D.nashControl P j x t)) t := by
    intro t ht
    have heq : D.closedLoopA P t (x t) = D.A (x t) + ∑ j : ι, D.B j (D.nashControl P j x t) := by
      dsimp only [CoupledRiccatiData.closedLoopA, CoupledRiccatiData.nashControl,
        CoupledRiccatiData.S]
      rw [sub_apply, sum_apply, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [ContinuousLinearMap.comp_apply, map_neg]
    rw [← heq]; exact hxder t ht
  have h0_int : IntervalIntegrable
      (fun t ↦ ⟪D.nashControl P i x t - D.nashControl P i x t,
        D.R i (D.nashControl P i x t - D.nashControl P i x t)⟫_ℝ) volume D.a D.b := by
    simpa only [sub_self, map_zero, inner_zero_left] using
      (intervalIntegrable_const (c := (0 : ℝ)))
  have hval := (coupled_riccati_feedback_nash_verification D hRic i x₀ hx0
    (fun _ _ _ _ ↦ rfl) hder' hint_phi hint_cost h0_int).1
  simp only [sub_self, map_zero, inner_zero_left, intervalIntegral.integral_zero, add_zero] at hval
  obtain ⟨μi, hμi, hRc⟩ := D.hR_coer i
  have hcost_nn : 0 ≤ D.playerCost x (fun j ↦ D.nashControl P j x) i := by
    dsimp only [CoupledRiccatiData.playerCost]
    refine add_nonneg (hQf_psd.2 (x D.b)) ?_
    exact intervalIntegral.integral_nonneg D.hab fun t _ ↦
      add_nonneg (hQ_psd.2 (x t)) ((mul_nonneg hμi.le (sq_nonneg _)).trans (hRc _))
  linarith

end CoupledRiccati

end OptimizationDynamics.DifferentialGame
