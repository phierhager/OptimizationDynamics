/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Systems.Dissipativity
import OptimizationDynamics.Meta.Provenance

/-!
# Passivity theory and small-gain theorems

Formalizes passivity theory (`25.06`) and continuous- and discrete-time small-gain theorems
(`25.07`) on arbitrary complete real Hilbert and normed spaces, reusing `LTISystem` and
`IsLTIDissipative` from `OptimizationDynamics.Systems.Dissipativity`:

- **`25.06` Passivity theory**: `IsPassive`, `IsInputStrictlyPassive`, `IsOutputStrictlyPassive`,
  and `IsVeryStrictlyPassive`; negative feedback interconnection preserving passivity and
  output strict passivity; parallel interconnection preserving passivity and input strict
  passivity; zero-input Lyapunov stability and `L²` output dissipation bound.
- **`25.07` Small-gain theorem**: continuous-time Zames `L²` small-gain theorem with explicit
  closed-loop gain bound `1 / (1 - γ₁ γ₂)`, discrete-time `ℓ²` small-gain theorem with global
  summability, and Banach-space operator small-gain invertibility via Neumann series.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory intervalIntegral OptimizationDynamics.OptimalControl
open scoped InnerProductSpace

namespace OptimizationDynamics.Systems

variable {H H' U U' Y : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] [CompleteSpace U']
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Passivity of a continuous-time LTI system `sys : LTISystem H U U` with storage `V`:
Willems dissipativity with respect to the passivity supply rate `s(u, y) = ⟪u, y⟫_ℝ`. -/
def IsPassive (sys : LTISystem H U U) (V : H → ℝ) : Prop :=
  IsLTIDissipative sys (fun u y ↦ ⟪u, y⟫_ℝ) V

/-- Input strict passivity (ISP) with excess `δ > 0`:
dissipativity w.r.t. `s(u, y) = ⟪u, y⟫_ℝ - δ * ‖u‖²`. -/
def IsInputStrictlyPassive (sys : LTISystem H U U) (δ : ℝ) (V : H → ℝ) : Prop :=
  0 < δ ∧ IsLTIDissipative sys (fun u y ↦ ⟪u, y⟫_ℝ - δ * ‖u‖ ^ 2) V

/-- Output strict passivity (OSP) with excess `ε > 0`:
dissipativity w.r.t. `s(u, y) = ⟪u, y⟫_ℝ - ε * ‖y‖²`. -/
def IsOutputStrictlyPassive (sys : LTISystem H U U) (ε : ℝ) (V : H → ℝ) : Prop :=
  0 < ε ∧ IsLTIDissipative sys (fun u y ↦ ⟪u, y⟫_ℝ - ε * ‖y‖ ^ 2) V

/-- Very strict passivity (VSP) with input excess `δ > 0` and output excess `ε > 0`:
dissipativity w.r.t. `s(u, y) = ⟪u, y⟫_ℝ - δ * ‖u‖² - ε * ‖y‖²`. -/
def IsVeryStrictlyPassive (sys : LTISystem H U U) (δ ε : ℝ) (V : H → ℝ) : Prop :=
  0 < δ ∧ 0 < ε ∧
    IsLTIDissipative sys (fun u y ↦ ⟪u, y⟫_ℝ - δ * ‖u‖ ^ 2 - ε * ‖y‖ ^ 2) V

omit [CompleteSpace H] [CompleteSpace U] in
/-- Continuity of the passivity supply rate `(u, y) ↦ ⟪u, y⟫_ℝ`. -/
private lemma continuous_inner_supply : Continuous (Function.uncurry fun u y : U ↦ ⟪u, y⟫_ℝ) := by
  exact continuous_fst.inner continuous_snd

omit [CompleteSpace U] in
/-- **Negative feedback interconnection of passive systems (`25.06`, `[khalil2002]`).**
Given two passive LTI systems `(sys₁, V₁)` and `(sys₂, V₂)` with external inputs `(r₁, r₂)`
connected in standard negative feedback `u₁ = r₁ - y₂` and `u₂ = r₂ + y₁`, the additive
storage `V₁(x₁) + V₂(x₂)` satisfies the closed-loop passivity inequality
`V₁(x₁(t)) + V₂(x₂(t)) - (V₁ x₁₀ + V₂ x₂₀) ≤ ∫_0^t (⟪r₁, y₁⟫ + ⟪r₂, y₂⟫)`.
Moreover, if both systems are output strictly passive with excesses `ε₁, ε₂ > 0`, the
interconnection is output strictly passive with excess `min ε₁ ε₂`.
This differs from `[khalil2002]` by working on arbitrary complete real Hilbert spaces. -/
@[main_result, cite khalil2002 "Theorem 6.1 (Feedback interconnection of passive systems)"
    (relation := adapted)]
theorem passive_feedback_interconnection
    (sys₁ : LTISystem H U U) (sys₂ : LTISystem H' U U)
    {V₁ : H → ℝ} {V₂ : H' → ℝ}
    (x₁₀ : H) (x₂₀ : H') {r₁ r₂ u₁ u₂ : ℝ → U}
    (hr₁ : Continuous r₁) (hr₂ : Continuous r₂)
    (hu₁ : Continuous u₁) (hu₂ : Continuous u₂)
    (hfb₁ : ∀ τ : ℝ, u₁ τ = r₁ τ - sys₂.output x₂₀ u₂ τ)
    (hfb₂ : ∀ τ : ℝ, u₂ τ = r₂ τ + sys₁.output x₁₀ u₁ τ) :
    (IsPassive sys₁ V₁ → IsPassive sys₂ V₂ →
      ∀ t ≥ 0,
        (V₁ (sys₁.state x₁₀ u₁ t) + V₂ (sys₂.state x₂₀ u₂ t)) - (V₁ x₁₀ + V₂ x₂₀) ≤
          ∫ τ in (0 : ℝ)..t,
            (⟪r₁ τ, sys₁.output x₁₀ u₁ τ⟫_ℝ + ⟪r₂ τ, sys₂.output x₂₀ u₂ τ⟫_ℝ)) ∧
    (∀ {ε₁ ε₂ : ℝ}, IsOutputStrictlyPassive sys₁ ε₁ V₁ → IsOutputStrictlyPassive sys₂ ε₂ V₂ →
      ∀ t ≥ 0,
        (V₁ (sys₁.state x₁₀ u₁ t) + V₂ (sys₂.state x₂₀ u₂ t)) - (V₁ x₁₀ + V₂ x₂₀) ≤
          ∫ τ in (0 : ℝ)..t,
            (⟪r₁ τ, sys₁.output x₁₀ u₁ τ⟫_ℝ + ⟪r₂ τ, sys₂.output x₂₀ u₂ τ⟫_ℝ -
              min ε₁ ε₂ * (‖sys₁.output x₁₀ u₁ τ‖ ^ 2 + ‖sys₂.output x₂₀ u₂ τ‖ ^ 2))) := by
  have hy₁ : Continuous (sys₁.output x₁₀ u₁) :=
    (sys₁.C.continuous.comp (continuous_iff_continuousAt.mpr fun t ↦
      (ltiTrajectory_hasDerivAt sys₁.A sys₁.B x₁₀ hu₁ t).continuousAt)).add
      (sys₁.D.continuous.comp hu₁)
  have hy₂ : Continuous (sys₂.output x₂₀ u₂) :=
    (sys₂.C.continuous.comp (continuous_iff_continuousAt.mpr fun t ↦
      (ltiTrajectory_hasDerivAt sys₂.A sys₂.B x₂₀ hu₂ t).continuousAt)).add
      (sys₂.D.continuous.comp hu₂)
  have hcross (τ : ℝ) :
      ⟪u₁ τ, sys₁.output x₁₀ u₁ τ⟫_ℝ + ⟪u₂ τ, sys₂.output x₂₀ u₂ τ⟫_ℝ =
        ⟪r₁ τ, sys₁.output x₁₀ u₁ τ⟫_ℝ + ⟪r₂ τ, sys₂.output x₂₀ u₂ τ⟫_ℝ := by
    rw [hfb₁ τ, hfb₂ τ, inner_sub_left, inner_add_left,
      real_inner_comm (sys₁.output x₁₀ u₁ τ) (sys₂.output x₂₀ u₂ τ)]
    ring
  constructor
  · intro h1 h2 t ht
    have hd1 := h1.2.2 x₁₀ u₁ hu₁ t ht
    have hd2 := h2.2.2 x₂₀ u₂ hu₂ t ht
    have hi1 : IntervalIntegrable (fun τ ↦ ⟪u₁ τ, sys₁.output x₁₀ u₁ τ⟫_ℝ) volume 0 t :=
      (hu₁.inner hy₁).intervalIntegrable 0 t
    have hi2 : IntervalIntegrable (fun τ ↦ ⟪u₂ τ, sys₂.output x₂₀ u₂ τ⟫_ℝ) volume 0 t :=
      (hu₂.inner hy₂).intervalIntegrable 0 t
    have heq : (∫ τ in (0 : ℝ)..t, ⟪u₁ τ, sys₁.output x₁₀ u₁ τ⟫_ℝ) +
        (∫ τ in (0 : ℝ)..t, ⟪u₂ τ, sys₂.output x₂₀ u₂ τ⟫_ℝ) =
        ∫ τ in (0 : ℝ)..t,
          (⟪r₁ τ, sys₁.output x₁₀ u₁ τ⟫_ℝ + ⟪r₂ τ, sys₂.output x₂₀ u₂ τ⟫_ℝ) := by
      rw [← intervalIntegral.integral_add hi1 hi2]
      exact intervalIntegral.integral_congr fun τ _ ↦ hcross τ
    linarith
  · intro ε₁ ε₂ h1 h2 t ht
    have hd1 := h1.2.2.2 x₁₀ u₁ hu₁ t ht
    have hd2 := h2.2.2.2 x₂₀ u₂ hu₂ t ht
    have hi1 : IntervalIntegrable
        (fun τ ↦ ⟪u₁ τ, sys₁.output x₁₀ u₁ τ⟫_ℝ - ε₁ * ‖sys₁.output x₁₀ u₁ τ‖ ^ 2) volume 0 t :=
      ((hu₁.inner hy₁).sub (continuous_const.mul (hy₁.norm.pow 2))).intervalIntegrable 0 t
    have hi2 : IntervalIntegrable
        (fun τ ↦ ⟪u₂ τ, sys₂.output x₂₀ u₂ τ⟫_ℝ - ε₂ * ‖sys₂.output x₂₀ u₂ τ‖ ^ 2) volume 0 t :=
      ((hu₂.inner hy₂).sub (continuous_const.mul (hy₂.norm.pow 2))).intervalIntegrable 0 t
    have hrhs_c : Continuous fun τ ↦
        ⟪r₁ τ, sys₁.output x₁₀ u₁ τ⟫_ℝ + ⟪r₂ τ, sys₂.output x₂₀ u₂ τ⟫_ℝ -
          min ε₁ ε₂ * (‖sys₁.output x₁₀ u₁ τ‖ ^ 2 + ‖sys₂.output x₂₀ u₂ τ‖ ^ 2) :=
      ((hr₁.inner hy₁).add (hr₂.inner hy₂)).sub
        (continuous_const.mul ((hy₁.norm.pow 2).add (hy₂.norm.pow 2)))
    have hle : (∫ τ in (0 : ℝ)..t,
          (⟪u₁ τ, sys₁.output x₁₀ u₁ τ⟫_ℝ - ε₁ * ‖sys₁.output x₁₀ u₁ τ‖ ^ 2)) +
        (∫ τ in (0 : ℝ)..t,
          (⟪u₂ τ, sys₂.output x₂₀ u₂ τ⟫_ℝ - ε₂ * ‖sys₂.output x₂₀ u₂ τ‖ ^ 2)) ≤
        ∫ τ in (0 : ℝ)..t,
          (⟪r₁ τ, sys₁.output x₁₀ u₁ τ⟫_ℝ + ⟪r₂ τ, sys₂.output x₂₀ u₂ τ⟫_ℝ -
            min ε₁ ε₂ * (‖sys₁.output x₁₀ u₁ τ‖ ^ 2 + ‖sys₂.output x₂₀ u₂ τ‖ ^ 2)) := by
      rw [← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_mono_on ht (hi1.add hi2)
        (hrhs_c.intervalIntegrable 0 t) fun τ _ ↦ ?_
      have hc := hcross τ
      have hm1 : min ε₁ ε₂ ≤ ε₁ := min_le_left _ _
      have hm2 : min ε₁ ε₂ ≤ ε₂ := min_le_right _ _
      nlinarith [sq_nonneg ‖sys₁.output x₁₀ u₁ τ‖, sq_nonneg ‖sys₂.output x₂₀ u₂ τ‖]
    linarith

omit [CompleteSpace H] [CompleteSpace U] in
/-- **Zero-input Lyapunov stability and `L²` output bound of passive systems (`25.06`,
`[khalil2002]`).**
For any passive LTI system `(sys, V)` with zero input `u = 0`:
1. The storage function is nonincreasing: `V (x(t)) ≤ V x₀` for all `t ≥ 0`.
2. If `c ‖x‖² ≤ V x ≤ C ‖x‖²` (`0 < c`), then the zero-input trajectory is Lyapunov stable:
   `‖x(t)‖ ≤ √(C / c) * ‖x₀‖` for all `t ≥ 0`.
3. If `(sys, V)` is output strictly passive with excess `ε > 0`, the output satisfies the
   finite-horizon `L²` bound `∫ τ in 0..t, ‖y(τ)‖² ≤ V x₀ / ε` for all `t ≥ 0`.
This differs from `[khalil2002]` by operating on arbitrary complete real Hilbert spaces. -/
@[main_result, cite khalil2002 "Lemma 6.2 (Lyapunov stability of passive systems)"
    (relation := adapted)]
theorem passive_zero_input_lyapunov_stability (sys : LTISystem H U U) {V : H → ℝ} (x₀ : H) :
    (IsPassive sys V → ∀ t ≥ 0, V (sys.state x₀ 0 t) ≤ V x₀) ∧
    (IsPassive sys V → ∀ {c C : ℝ}, 0 < c → 0 ≤ C →
      (∀ x : H, c * ‖x‖ ^ 2 ≤ V x) → (∀ x : H, V x ≤ C * ‖x‖ ^ 2) →
      ∀ t ≥ 0, ‖sys.state x₀ 0 t‖ ≤ Real.sqrt (C / c) * ‖x₀‖) ∧
    (∀ {ε : ℝ}, IsOutputStrictlyPassive sys ε V →
      ∀ t ≥ 0, ∫ τ in (0 : ℝ)..t, ‖sys.output x₀ 0 τ‖ ^ 2 ≤ V x₀ / ε) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hp t ht
    have hd := hp.2.2 x₀ 0 continuous_const t ht
    simp only [Pi.zero_apply, inner_zero_left, intervalIntegral.integral_zero] at hd
    linarith
  · intro hp c C hc hC hlo hhi t ht
    have hd := hp.2.2 x₀ 0 continuous_const t ht
    simp only [Pi.zero_apply, inner_zero_left, intervalIntegral.integral_zero] at hd
    have hsq : ‖sys.state x₀ 0 t‖ ^ 2 ≤ (C / c) * ‖x₀‖ ^ 2 := by
      have h1 : c * ‖sys.state x₀ 0 t‖ ^ 2 ≤ C * ‖x₀‖ ^ 2 :=
        (hlo _).trans ((by linarith : V (sys.state x₀ 0 t) ≤ V x₀).trans (hhi x₀))
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hc).le
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h2
      linarith [show c⁻¹ * (C * ‖x₀‖ ^ 2) = (C / c) * ‖x₀‖ ^ 2 by ring]
    have hrhs : (Real.sqrt (C / c) * ‖x₀‖) ^ 2 = (C / c) * ‖x₀‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hC hc.le)]
    exact le_of_sq_le_sq (by rw [hrhs]; exact hsq) (by positivity)
  · intro ε hosp t ht
    have hd := hosp.2.2.2 x₀ 0 continuous_const t ht
    simp only [Pi.zero_apply, inner_zero_left, zero_sub, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul] at hd
    have hnn : 0 ≤ V (sys.state x₀ 0 t) := hosp.2.1 _
    rw [le_div_iff₀ hosp.1]
    linarith

omit [CompleteSpace U] in
/-- **Parallel interconnection of passive systems (`25.06`, `[khalil2002]`).**
Given two passive LTI systems `(sys₁, V₁)` and `(sys₂, V₂)` sharing input `u` with summed
output `y = y₁ + y₂`, the additive storage `V₁ + V₂` satisfies the passivity inequality.
If both are input strictly passive with excesses `δ₁, δ₂ > 0`, the parallel interconnection
is input strictly passive with additive excess `δ₁ + δ₂`.
This differs from `[khalil2002]` by working on arbitrary complete real Hilbert spaces. -/
@[main_result, cite khalil2002 "Chapter 6, Parallel interconnection of passive systems"
    (relation := adapted)]
theorem passive_parallel_interconnection
    (sys₁ : LTISystem H U U) (sys₂ : LTISystem H' U U)
    {V₁ : H → ℝ} {V₂ : H' → ℝ}
    (x₁₀ : H) (x₂₀ : H') {u : ℝ → U} (hu : Continuous u) :
    (IsPassive sys₁ V₁ → IsPassive sys₂ V₂ →
      ∀ t ≥ 0,
        (V₁ (sys₁.state x₁₀ u t) + V₂ (sys₂.state x₂₀ u t)) - (V₁ x₁₀ + V₂ x₂₀) ≤
          ∫ τ in (0 : ℝ)..t, ⟪u τ, sys₁.output x₁₀ u τ + sys₂.output x₂₀ u τ⟫_ℝ) ∧
    (∀ {δ₁ δ₂ : ℝ}, IsInputStrictlyPassive sys₁ δ₁ V₁ → IsInputStrictlyPassive sys₂ δ₂ V₂ →
      ∀ t ≥ 0,
        (V₁ (sys₁.state x₁₀ u t) + V₂ (sys₂.state x₂₀ u t)) - (V₁ x₁₀ + V₂ x₂₀) ≤
          ∫ τ in (0 : ℝ)..t,
            (⟪u τ, sys₁.output x₁₀ u τ + sys₂.output x₂₀ u τ⟫_ℝ - (δ₁ + δ₂) * ‖u τ‖ ^ 2)) := by
  have hy₁ : Continuous (sys₁.output x₁₀ u) :=
    (sys₁.C.continuous.comp (continuous_iff_continuousAt.mpr fun t ↦
      (ltiTrajectory_hasDerivAt sys₁.A sys₁.B x₁₀ hu t).continuousAt)).add
      (sys₁.D.continuous.comp hu)
  have hy₂ : Continuous (sys₂.output x₂₀ u) :=
    (sys₂.C.continuous.comp (continuous_iff_continuousAt.mpr fun t ↦
      (ltiTrajectory_hasDerivAt sys₂.A sys₂.B x₂₀ hu t).continuousAt)).add
      (sys₂.D.continuous.comp hu)
  constructor
  · intro h1 h2 t ht
    have hd1 := h1.2.2 x₁₀ u hu t ht
    have hd2 := h2.2.2 x₂₀ u hu t ht
    have hi1 : IntervalIntegrable (fun τ ↦ ⟪u τ, sys₁.output x₁₀ u τ⟫_ℝ) volume 0 t :=
      (hu.inner hy₁).intervalIntegrable 0 t
    have hi2 : IntervalIntegrable (fun τ ↦ ⟪u τ, sys₂.output x₂₀ u τ⟫_ℝ) volume 0 t :=
      (hu.inner hy₂).intervalIntegrable 0 t
    have heq : (∫ τ in (0 : ℝ)..t, ⟪u τ, sys₁.output x₁₀ u τ⟫_ℝ) +
        (∫ τ in (0 : ℝ)..t, ⟪u τ, sys₂.output x₂₀ u τ⟫_ℝ) =
        ∫ τ in (0 : ℝ)..t, ⟪u τ, sys₁.output x₁₀ u τ + sys₂.output x₂₀ u τ⟫_ℝ := by
      rw [← intervalIntegral.integral_add hi1 hi2]
      exact intervalIntegral.integral_congr fun τ _ ↦ (inner_add_right _ _ _).symm
    linarith
  · intro δ₁ δ₂ h1 h2 t ht
    have hd1 := h1.2.2.2 x₁₀ u hu t ht
    have hd2 := h2.2.2.2 x₂₀ u hu t ht
    have hi1 : IntervalIntegrable
        (fun τ ↦ ⟪u τ, sys₁.output x₁₀ u τ⟫_ℝ - δ₁ * ‖u τ‖ ^ 2) volume 0 t :=
      ((hu.inner hy₁).sub (continuous_const.mul (hu.norm.pow 2))).intervalIntegrable 0 t
    have hi2 : IntervalIntegrable
        (fun τ ↦ ⟪u τ, sys₂.output x₂₀ u τ⟫_ℝ - δ₂ * ‖u τ‖ ^ 2) volume 0 t :=
      ((hu.inner hy₂).sub (continuous_const.mul (hu.norm.pow 2))).intervalIntegrable 0 t
    have heq : (∫ τ in (0 : ℝ)..t, (⟪u τ, sys₁.output x₁₀ u τ⟫_ℝ - δ₁ * ‖u τ‖ ^ 2)) +
        (∫ τ in (0 : ℝ)..t, (⟪u τ, sys₂.output x₂₀ u τ⟫_ℝ - δ₂ * ‖u τ‖ ^ 2)) =
        ∫ τ in (0 : ℝ)..t,
          (⟪u τ, sys₁.output x₁₀ u τ + sys₂.output x₂₀ u τ⟫_ℝ - (δ₁ + δ₂) * ‖u τ‖ ^ 2) := by
      rw [← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [inner_add_right]; ring
    linarith

/-! ### `25.07` Small-gain theorems -/

/-- Finite-horizon `L²` norm `√(∫_0^T ‖f τ‖²)` of a signal `f : ℝ → E`. -/
def l2NormOn {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) (T : ℝ) : ℝ :=
  Real.sqrt (∫ τ in (0 : ℝ)..T, ‖f τ‖ ^ 2)

/-- Finite-gain `L²` stability on `[0, T]` with gain `γ ≥ 0` and bias `β ≥ 0`. -/
def HasFiniteL2GainOn {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (u : ℝ → E₁) (y : ℝ → E₂) (γ β : ℝ) : Prop :=
  0 ≤ γ ∧ 0 ≤ β ∧ ∀ T ≥ 0, l2NormOn y T ≤ γ * l2NormOn u T + β

omit [CompleteSpace U] [CompleteSpace U'] in
/-- Minkowski triangle inequality for `l2NormOn` of continuous signals on `[0, T]`. -/
private lemma l2NormOn_add_le {E : Type*} [NormedAddCommGroup E]
    {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g) {T : ℝ} (hT : 0 ≤ T) :
    l2NormOn (fun τ ↦ f τ + g τ) T ≤ l2NormOn f T + l2NormOn g T := by
  have hsq_f : IntervalIntegrable (fun τ ↦ ‖f τ‖ ^ 2) volume 0 T :=
    (hf.norm.pow 2).intervalIntegrable 0 T
  have hsq_g : IntervalIntegrable (fun τ ↦ ‖g τ‖ ^ 2) volume 0 T :=
    (hg.norm.pow 2).intervalIntegrable 0 T
  have hfg : IntervalIntegrable (fun τ ↦ ‖f τ‖ * ‖g τ‖) volume 0 T :=
    (hf.norm.mul hg.norm).intervalIntegrable 0 T
  have hsq_sum : IntervalIntegrable (fun τ ↦ ‖f τ + g τ‖ ^ 2) volume 0 T :=
    ((hf.add hg).norm.pow 2).intervalIntegrable 0 T
  have hcs : ∫ τ in (0 : ℝ)..T, ‖f τ‖ * ‖g τ‖ ≤ l2NormOn f T * l2NormOn g T := by
    let a := l2NormOn f T
    let b := l2NormOn g T
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hb : 0 ≤ b := Real.sqrt_nonneg _
    have hquad (s : ℝ) :
        0 ≤ s ^ 2 * a ^ 2 - 2 * s * (∫ τ in (0 : ℝ)..T, ‖f τ‖ * ‖g τ‖) + b ^ 2 := by
      have hnn : 0 ≤ ∫ τ in (0 : ℝ)..T, (s * ‖f τ‖ - ‖g τ‖) ^ 2 :=
        intervalIntegral.integral_nonneg hT fun τ _ ↦ sq_nonneg _
      have hexp : ∫ τ in (0 : ℝ)..T, (s * ‖f τ‖ - ‖g τ‖) ^ 2 =
          s ^ 2 * (∫ τ in (0 : ℝ)..T, ‖f τ‖ ^ 2) -
            2 * s * (∫ τ in (0 : ℝ)..T, ‖f τ‖ * ‖g τ‖) +
            (∫ τ in (0 : ℝ)..T, ‖g τ‖ ^ 2) := by
        have h1 : (fun τ ↦ (s * ‖f τ‖ - ‖g τ‖) ^ 2) =
            fun τ ↦ (s ^ 2 * ‖f τ‖ ^ 2 - 2 * s * (‖f τ‖ * ‖g τ‖)) + ‖g τ‖ ^ 2 := by
          funext τ; ring
        rw [h1, intervalIntegral.integral_add ((hsq_f.const_mul _).sub (hfg.const_mul _)) hsq_g,
          intervalIntegral.integral_sub (hsq_f.const_mul _) (hfg.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [hexp] at hnn
      have ha2 : a ^ 2 = ∫ τ in (0 : ℝ)..T, ‖f τ‖ ^ 2 :=
        Real.sq_sqrt (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
      have hb2 : b ^ 2 = ∫ τ in (0 : ℝ)..T, ‖g τ‖ ^ 2 :=
        Real.sq_sqrt (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
      rw [← ha2, ← hb2] at hnn
      linarith
    by_cases ha0 : a = 0
    · change ∫ τ in (0 : ℝ)..T, ‖f τ‖ * ‖g τ‖ ≤ a * b
      rw [ha0, zero_mul]
      by_contra hgt; push Not at hgt
      have hlin := hquad ((b ^ 2 + 1) / (2 * ∫ τ in (0 : ℝ)..T, ‖f τ‖ * ‖g τ‖))
      rw [ha0] at hlin
      have hval : 2 * ((b ^ 2 + 1) / (2 * ∫ τ in (0 : ℝ)..T, ‖f τ‖ * ‖g τ‖)) *
          (∫ τ in (0 : ℝ)..T, ‖f τ‖ * ‖g τ‖) = b ^ 2 + 1 := by field_simp [hgt.ne']
      linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hdisc := hquad ((∫ τ in (0 : ℝ)..T, ‖f τ‖ * ‖g τ‖) / a ^ 2)
      have hsimp : ((∫ τ in (0 : ℝ)..T, ‖f τ‖ * ‖g τ‖) / a ^ 2) ^ 2 * a ^ 2 -
          2 * ((∫ τ in (0 : ℝ)..T, ‖f τ‖ * ‖g τ‖) / a ^ 2) *
            (∫ τ in (0 : ℝ)..T, ‖f τ‖ * ‖g τ‖) + b ^ 2 =
          b ^ 2 - (∫ τ in (0 : ℝ)..T, ‖f τ‖ * ‖g τ‖) ^ 2 / a ^ 2 := by
        field_simp [ha_pos.ne']; ring
      rw [hsimp] at hdisc
      have hsq : (∫ τ in (0 : ℝ)..T, ‖f τ‖ * ‖g τ‖) ^ 2 ≤ (a * b) ^ 2 := by
        have : (∫ τ in (0 : ℝ)..T, ‖f τ‖ * ‖g τ‖) ^ 2 / a ^ 2 ≤ b ^ 2 := by linarith
        have := (div_le_iff₀ (sq_pos_of_pos ha_pos)).mp this
        linarith [show b ^ 2 * a ^ 2 = (a * b) ^ 2 by ring]
      exact le_of_sq_le_sq hsq (mul_nonneg ha hb)
  have hsq_le : ∫ τ in (0 : ℝ)..T, ‖f τ + g τ‖ ^ 2 ≤ (l2NormOn f T + l2NormOn g T) ^ 2 := by
    have hpt : ∫ τ in (0 : ℝ)..T, ‖f τ + g τ‖ ^ 2 ≤
        ∫ τ in (0 : ℝ)..T, (‖f τ‖ ^ 2 + 2 * (‖f τ‖ * ‖g τ‖) + ‖g τ‖ ^ 2) :=
      intervalIntegral.integral_mono_on hT hsq_sum
        ((hsq_f.add (hfg.const_mul 2)).add hsq_g) fun τ _ ↦ by
          have := norm_add_le (f τ) (g τ)
          nlinarith [norm_nonneg (f τ + g τ), norm_nonneg (f τ), norm_nonneg (g τ)]
    rw [intervalIntegral.integral_add (hsq_f.add (hfg.const_mul 2)) hsq_g,
      intervalIntegral.integral_add hsq_f (hfg.const_mul 2),
      intervalIntegral.integral_const_mul] at hpt
    have hf2 : l2NormOn f T ^ 2 = ∫ τ in (0 : ℝ)..T, ‖f τ‖ ^ 2 :=
      Real.sq_sqrt (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
    have hg2 : l2NormOn g T ^ 2 = ∫ τ in (0 : ℝ)..T, ‖g τ‖ ^ 2 :=
      Real.sq_sqrt (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
    nlinarith
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq_le⟩

omit [InnerProductSpace ℝ U] [CompleteSpace U]
  [InnerProductSpace ℝ U'] [CompleteSpace U'] in
/-- **Continuous-time Zames small-gain theorem (`25.07`, `[zames1966]`).**
Let continuous signals `(r₁, r₂, e₁, e₂, y₁, y₂)` on arbitrary real normed spaces `U, U'`
satisfy the feedback equations `e₁ = r₁ - y₂`, `e₂ = r₂ + y₁` and finite-gain `L²` bounds
`HasFiniteL2GainOn e₁ y₁ γ₁ β₁` and `HasFiniteL2GainOn e₂ y₂ γ₂ β₂` with `γ₁ * γ₂ < 1`.
Then for every `T ≥ 0`:
`l2NormOn e₁ T ≤ (1 / (1 - γ₁ γ₂)) * (l2NormOn r₁ T + γ₂ * l2NormOn r₂ T + β₂ + γ₂ * β₁)`
and symmetrically for `e₂`, plus explicit bounds on `y₁` and `y₂`.
This differs from `[zames1966]` by working on arbitrary real normed spaces `U, U'`. -/
@[main_result, cite zames1966 "Theorem 1 (Small-gain theorem)" (relation := adapted)]
theorem small_gain_continuous_bound
    {r₁ e₁ y₂ : ℝ → U} {r₂ e₂ y₁ : ℝ → U'}
    (hr₁ : Continuous r₁) (hr₂ : Continuous r₂)
    (hy₁ : Continuous y₁) (hy₂ : Continuous y₂)
    (hfb₁ : ∀ τ : ℝ, e₁ τ = r₁ τ - y₂ τ)
    (hfb₂ : ∀ τ : ℝ, e₂ τ = r₂ τ + y₁ τ)
    {γ₁ β₁ γ₂ β₂ : ℝ}
    (hg₁ : HasFiniteL2GainOn e₁ y₁ γ₁ β₁)
    (hg₂ : HasFiniteL2GainOn e₂ y₂ γ₂ β₂)
    (hsmall : γ₁ * γ₂ < 1) {T : ℝ} (hT : 0 ≤ T) :
    let s := 1 - γ₁ * γ₂
    0 < s ∧
    l2NormOn e₁ T ≤ s⁻¹ * (l2NormOn r₁ T + γ₂ * l2NormOn r₂ T + (β₂ + γ₂ * β₁)) ∧
    l2NormOn e₂ T ≤ s⁻¹ * (l2NormOn r₂ T + γ₁ * l2NormOn r₁ T + (β₁ + γ₁ * β₂)) ∧
    l2NormOn y₁ T ≤ γ₁ * s⁻¹ * (l2NormOn r₁ T + γ₂ * l2NormOn r₂ T + (β₂ + γ₂ * β₁)) + β₁ ∧
    l2NormOn y₂ T ≤ γ₂ * s⁻¹ * (l2NormOn r₂ T + γ₁ * l2NormOn r₁ T + (β₁ + γ₁ * β₂)) + β₂ := by
  intro s
  have hs : 0 < s := by dsimp [s]; linarith
  have he₁_le : l2NormOn e₁ T ≤ l2NormOn r₁ T + l2NormOn y₂ T := by
    have hfun : e₁ = fun τ ↦ r₁ τ + (-y₂ τ) := by funext τ; rw [hfb₁ τ, sub_eq_add_neg]
    rw [hfun]
    have hneg : l2NormOn (-y₂) T = l2NormOn y₂ T := by
      simp [l2NormOn]
    exact (l2NormOn_add_le hr₁ hy₂.neg hT).trans (by rw [hneg])
  have he₂_le : l2NormOn e₂ T ≤ l2NormOn r₂ T + l2NormOn y₁ T := by
    have hfun : e₂ = fun τ ↦ r₂ τ + y₁ τ := funext hfb₂
    rw [hfun]
    exact l2NormOn_add_le hr₂ hy₁ hT
  have hy₁_le : l2NormOn y₁ T ≤ γ₁ * l2NormOn e₁ T + β₁ := hg₁.2.2 T hT
  have hy₂_le : l2NormOn y₂ T ≤ γ₂ * l2NormOn e₂ T + β₂ := hg₂.2.2 T hT
  have h1 : s * l2NormOn e₁ T ≤ l2NormOn r₁ T + γ₂ * l2NormOn r₂ T + (β₂ + γ₂ * β₁) := by
    dsimp [s]; nlinarith [hg₁.1, hg₂.1]
  have h2 : s * l2NormOn e₂ T ≤ l2NormOn r₂ T + γ₁ * l2NormOn r₁ T + (β₁ + γ₁ * β₂) := by
    dsimp [s]; nlinarith [hg₁.1, hg₂.1]
  have he₁_bd : l2NormOn e₁ T ≤ s⁻¹ * (l2NormOn r₁ T + γ₂ * l2NormOn r₂ T + (β₂ + γ₂ * β₁)) := by
    have := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hs).le
    rwa [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] at this
  have he₂_bd : l2NormOn e₂ T ≤ s⁻¹ * (l2NormOn r₂ T + γ₁ * l2NormOn r₁ T + (β₁ + γ₁ * β₂)) := by
    have := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hs).le
    rwa [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] at this
  refine ⟨hs, he₁_bd, he₂_bd, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left he₁_bd hg₁.1
    linarith [mul_assoc γ₁ s⁻¹ (l2NormOn r₁ T + γ₂ * l2NormOn r₂ T + (β₂ + γ₂ * β₁))]
  · have := mul_le_mul_of_nonneg_left he₂_bd hg₂.1
    linarith [mul_assoc γ₂ s⁻¹ (l2NormOn r₂ T + γ₁ * l2NormOn r₁ T + (β₁ + γ₁ * β₂))]

/-- Minkowski triangle inequality for finite-horizon discrete `ℓ²` norms. -/
private lemma l2Seq_add_le {E : Type*} [NormedAddCommGroup E] (f g : ℕ → E) (N : ℕ) :
    Real.sqrt (∑ k ∈ Finset.range N, ‖f k + g k‖ ^ 2) ≤
      Real.sqrt (∑ k ∈ Finset.range N, ‖f k‖ ^ 2) +
        Real.sqrt (∑ k ∈ Finset.range N, ‖g k‖ ^ 2) := by
  have hcs : ∑ k ∈ Finset.range N, ‖f k‖ * ‖g k‖ ≤
      Real.sqrt (∑ k ∈ Finset.range N, ‖f k‖ ^ 2) *
        Real.sqrt (∑ k ∈ Finset.range N, ‖g k‖ ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun k ↦ ‖f k‖) (fun k ↦ ‖g k‖)
    have hrhs : (Real.sqrt (∑ k ∈ Finset.range N, ‖f k‖ ^ 2) *
        Real.sqrt (∑ k ∈ Finset.range N, ‖g k‖ ^ 2)) ^ 2 =
        (∑ k ∈ Finset.range N, ‖f k‖ ^ 2) * (∑ k ∈ Finset.range N, ‖g k‖ ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact le_of_sq_le_sq (by rw [hrhs]; exact hsq) (by positivity)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : ∑ k ∈ Finset.range N, ‖f k + g k‖ ^ 2 ≤
      ∑ k ∈ Finset.range N, (‖f k‖ ^ 2 + 2 * (‖f k‖ * ‖g k‖) + ‖g k‖ ^ 2) :=
    Finset.sum_le_sum fun k _ ↦ by
      have := norm_add_le (f k) (g k)
      nlinarith [norm_nonneg (f k + g k), norm_nonneg (f k), norm_nonneg (g k)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have hf2 : Real.sqrt (∑ k ∈ Finset.range N, ‖f k‖ ^ 2) ^ 2 =
      ∑ k ∈ Finset.range N, ‖f k‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hg2 : Real.sqrt (∑ k ∈ Finset.range N, ‖g k‖ ^ 2) ^ 2 =
      ∑ k ∈ Finset.range N, ‖g k‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  nlinarith

omit [InnerProductSpace ℝ U] [CompleteSpace U]
  [InnerProductSpace ℝ U'] [CompleteSpace U'] in
/-- **Discrete-time `ℓ²` small-gain theorem (`25.07`, `[zames1966]`).**
Let sequences `r₁, e₁, y₂ : ℕ → U` and `r₂, e₂, y₁ : ℕ → U'` on arbitrary real normed spaces
satisfy `e₁ k = r₁ k - y₂ k`, `e₂ k = r₂ k + y₁ k`, and finite-horizon `ℓ²` gain bounds
`√(∑_{k < N} ‖y₁ k‖²) ≤ γ₁ √(∑_{k < N} ‖e₁ k‖²) + β₁` and
`√(∑_{k < N} ‖y₂ k‖²) ≤ γ₂ √(∑_{k < N} ‖e₂ k‖²) + β₂` with `γ₁ * γ₂ < 1`.
Then every finite horizon `N : ℕ` obeys the exact `1 / (1 - γ₁ γ₂)` closed-loop bound, and if
`r₁, r₂ ∈ ℓ²` with `β₁ = β₂ = 0`, then `e₁, e₂, y₁, y₂ ∈ ℓ²`.
This differs from `[zames1966]` by operating on arbitrary real normed spaces `U, U'`. -/
@[main_result, cite zames1966 "Theorem 1 (Discrete-time small-gain theorem)"
    (relation := adapted)]
theorem small_gain_discrete_bound
    {r₁ e₁ y₂ : ℕ → U} {r₂ e₂ y₁ : ℕ → U'}
    (hfb₁ : ∀ k : ℕ, e₁ k = r₁ k - y₂ k)
    (hfb₂ : ∀ k : ℕ, e₂ k = r₂ k + y₁ k)
    {γ₁ β₁ γ₂ β₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hsmall : γ₁ * γ₂ < 1)
    (hbd₁ : ∀ N : ℕ, Real.sqrt (∑ k ∈ Finset.range N, ‖y₁ k‖ ^ 2) ≤
      γ₁ * Real.sqrt (∑ k ∈ Finset.range N, ‖e₁ k‖ ^ 2) + β₁)
    (hbd₂ : ∀ N : ℕ, Real.sqrt (∑ k ∈ Finset.range N, ‖y₂ k‖ ^ 2) ≤
      γ₂ * Real.sqrt (∑ k ∈ Finset.range N, ‖e₂ k‖ ^ 2) + β₂) :
    let s := 1 - γ₁ * γ₂
    (∀ N : ℕ,
      Real.sqrt (∑ k ∈ Finset.range N, ‖e₁ k‖ ^ 2) ≤
        s⁻¹ * (Real.sqrt (∑ k ∈ Finset.range N, ‖r₁ k‖ ^ 2) +
          γ₂ * Real.sqrt (∑ k ∈ Finset.range N, ‖r₂ k‖ ^ 2) + (β₂ + γ₂ * β₁)) ∧
      Real.sqrt (∑ k ∈ Finset.range N, ‖e₂ k‖ ^ 2) ≤
        s⁻¹ * (Real.sqrt (∑ k ∈ Finset.range N, ‖r₂ k‖ ^ 2) +
          γ₁ * Real.sqrt (∑ k ∈ Finset.range N, ‖r₁ k‖ ^ 2) + (β₁ + γ₁ * β₂))) ∧
    (β₁ = 0 → β₂ = 0 →
      Summable (fun k : ℕ ↦ ‖r₁ k‖ ^ 2) → Summable (fun k : ℕ ↦ ‖r₂ k‖ ^ 2) →
      Summable (fun k : ℕ ↦ ‖e₁ k‖ ^ 2) ∧ Summable (fun k : ℕ ↦ ‖e₂ k‖ ^ 2)) := by
  intro s
  have hs : 0 < s := by dsimp [s]; linarith
  have hfin : ∀ N : ℕ,
      Real.sqrt (∑ k ∈ Finset.range N, ‖e₁ k‖ ^ 2) ≤
        s⁻¹ * (Real.sqrt (∑ k ∈ Finset.range N, ‖r₁ k‖ ^ 2) +
          γ₂ * Real.sqrt (∑ k ∈ Finset.range N, ‖r₂ k‖ ^ 2) + (β₂ + γ₂ * β₁)) ∧
      Real.sqrt (∑ k ∈ Finset.range N, ‖e₂ k‖ ^ 2) ≤
        s⁻¹ * (Real.sqrt (∑ k ∈ Finset.range N, ‖r₂ k‖ ^ 2) +
          γ₁ * Real.sqrt (∑ k ∈ Finset.range N, ‖r₁ k‖ ^ 2) + (β₁ + γ₁ * β₂)) := fun N ↦ by
    have he1 : Real.sqrt (∑ k ∈ Finset.range N, ‖e₁ k‖ ^ 2) ≤
        Real.sqrt (∑ k ∈ Finset.range N, ‖r₁ k‖ ^ 2) +
          Real.sqrt (∑ k ∈ Finset.range N, ‖y₂ k‖ ^ 2) := by
      have h := l2Seq_add_le r₁ (fun k ↦ -y₂ k) N
      simpa only [← sub_eq_add_neg, ← hfb₁, norm_neg] using h
    have he2 : Real.sqrt (∑ k ∈ Finset.range N, ‖e₂ k‖ ^ 2) ≤
        Real.sqrt (∑ k ∈ Finset.range N, ‖r₂ k‖ ^ 2) +
          Real.sqrt (∑ k ∈ Finset.range N, ‖y₁ k‖ ^ 2) := by
      have h := l2Seq_add_le r₂ y₁ N
      simpa only [← hfb₂] using h
    have h1 : s * Real.sqrt (∑ k ∈ Finset.range N, ‖e₁ k‖ ^ 2) ≤
        Real.sqrt (∑ k ∈ Finset.range N, ‖r₁ k‖ ^ 2) +
          γ₂ * Real.sqrt (∑ k ∈ Finset.range N, ‖r₂ k‖ ^ 2) + (β₂ + γ₂ * β₁) := by
      dsimp [s]; nlinarith [hbd₁ N, hbd₂ N]
    have h2 : s * Real.sqrt (∑ k ∈ Finset.range N, ‖e₂ k‖ ^ 2) ≤
        Real.sqrt (∑ k ∈ Finset.range N, ‖r₂ k‖ ^ 2) +
          γ₁ * Real.sqrt (∑ k ∈ Finset.range N, ‖r₁ k‖ ^ 2) + (β₁ + γ₁ * β₂) := by
      dsimp [s]; nlinarith [hbd₁ N, hbd₂ N]
    constructor
    · have := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hs).le
      rwa [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] at this
    · have := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hs).le
      rwa [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] at this
  refine ⟨hfin, fun hβ₁ hβ₂ hr₁ hr₂ ↦ ?_⟩
  let B₁ := Real.sqrt (∑' k : ℕ, ‖r₁ k‖ ^ 2)
  let B₂ := Real.sqrt (∑' k : ℕ, ‖r₂ k‖ ^ 2)
  have hle1 (N : ℕ) : Real.sqrt (∑ k ∈ Finset.range N, ‖r₁ k‖ ^ 2) ≤ B₁ :=
    Real.sqrt_le_sqrt (hr₁.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _)
  have hle2 (N : ℕ) : Real.sqrt (∑ k ∈ Finset.range N, ‖r₂ k‖ ^ 2) ≤ B₂ :=
    Real.sqrt_le_sqrt (hr₂.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _)
  constructor
  · refine summable_of_sum_range_le (c := (s⁻¹ * (B₁ + γ₂ * B₂)) ^ 2)
      (fun _ ↦ sq_nonneg _) fun N ↦ ?_
    have hbd := (hfin N).1
    rw [hβ₁, hβ₂] at hbd
    have hle : Real.sqrt (∑ k ∈ Finset.range N, ‖e₁ k‖ ^ 2) ≤ s⁻¹ * (B₁ + γ₂ * B₂) := by
      refine hbd.trans (mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hs).le)
      have h1 := hle1 N; have h2 := hle2 N
      nlinarith
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
  · refine summable_of_sum_range_le (c := (s⁻¹ * (B₂ + γ₁ * B₁)) ^ 2)
      (fun _ ↦ sq_nonneg _) fun N ↦ ?_
    have hbd := (hfin N).2
    rw [hβ₁, hβ₂] at hbd
    have hle : Real.sqrt (∑ k ∈ Finset.range N, ‖e₂ k‖ ^ 2) ≤ s⁻¹ * (B₂ + γ₁ * B₁) := by
      refine hbd.trans (mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hs).le)
      have h1 := hle1 N; have h2 := hle2 N
      nlinarith
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq

omit [CompleteSpace H] [CompleteSpace H'] [CompleteSpace U'] [CompleteSpace Y] in
/-- **Operator small-gain invertibility and sensitivity bound (`25.07`, `[zhou1996]`).**
Let `G₁ : U →L[ℝ] U'` and `G₂ : U' →L[ℝ] U` be bounded linear operators between complete real
normed spaces with `‖G₁‖ * ‖G₂‖ < 1`. Then the Neumann series
`S = ∑' k : ℕ, (-(G₂.comp G₁)) ^ k` converges absolutely, gives the two-sided inverse of
`1 + G₂.comp G₁`, and satisfies the exact sensitivity bound
`‖S‖ ≤ (1 - ‖G₁‖ * ‖G₂‖)⁻¹`.
This differs from `[zhou1996]` by operating on arbitrary complete real Banach/Hilbert spaces. -/
@[main_result, cite zhou1996 "Theorem 9.1 (Small-gain theorem for linear operators)"
    (relation := adapted)]
theorem small_gain_lti_operator_invertibility (G₁ : U →L[ℝ] U') (G₂ : U' →L[ℝ] U)
    (hsmall : ‖G₁‖ * ‖G₂‖ < 1) :
    let L : U →L[ℝ] U := G₂.comp G₁
    let S : U →L[ℝ] U := ∑' k : ℕ, (-L) ^ k
    Summable (fun k : ℕ ↦ (-L) ^ k) ∧
    (1 + L) * S = 1 ∧ S * (1 + L) = 1 ∧
    ‖S‖ ≤ (1 - ‖G₁‖ * ‖G₂‖)⁻¹ := by
  intro L S
  let q : ℝ := ‖G₁‖ * ‖G₂‖
  have hq_nn : 0 ≤ q := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hL_le : ‖L‖ ≤ q := by
    calc ‖L‖ ≤ ‖G₂‖ * ‖G₁‖ := ContinuousLinearMap.opNorm_comp_le G₂ G₁
      _ = q := mul_comm _ _
  have hpow_le : ∀ k : ℕ, ‖(-L) ^ k‖ ≤ q ^ k := fun k ↦ by
    induction k with
    | zero =>
      rw [pow_zero, pow_zero]
      exact ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := U)
    | succ k ih =>
      rw [pow_succ']
      calc ‖(-L) * (-L) ^ k‖
          ≤ ‖-L‖ * ‖(-L) ^ k‖ := norm_mul_le _ _
        _ = ‖L‖ * ‖(-L) ^ k‖ := by rw [norm_neg]
        _ ≤ q * q ^ k := mul_le_mul hL_le ih (norm_nonneg _) hq_nn
        _ = q ^ (k + 1) := (pow_succ' q k).symm
  have hgeom : Summable (fun k : ℕ ↦ q ^ k) := summable_geometric_of_lt_one hq_nn hsmall
  have hsum : Summable (fun k : ℕ ↦ (-L) ^ k) := Summable.of_norm_bounded hgeom hpow_le
  have hpart_l (N : ℕ) : (1 + L) * (∑ k ∈ Finset.range N, (-L) ^ k) = 1 - (-L) ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, show 1 + L = 1 - (-L) by abel,
        sub_mul, one_mul, ← pow_succ']
      abel
  have hpart_r (N : ℕ) : (∑ k ∈ Finset.range N, (-L) ^ k) * (1 + L) = 1 - (-L) ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_mul, ih, show 1 + L = 1 - (-L) by abel,
        mul_sub, mul_one, ← pow_succ]
      abel
  have hlim : Tendsto (fun N : ℕ ↦ (-L) ^ N) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hprod_l : (1 + L) * S = 1 := by
    have ht1 : Tendsto (fun N : ℕ ↦ (1 + L) * ∑ k ∈ Finset.range N, (-L) ^ k)
        atTop (𝓝 ((1 + L) * S)) := tendsto_const_nhds.mul hsum.hasSum.tendsto_sum_nat
    have ht2 : Tendsto (fun N : ℕ ↦ (1 : U →L[ℝ] U) - (-L) ^ N) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hlim
    exact tendsto_nhds_unique ht1 (ht2.congr fun N ↦ (hpart_l N).symm)
  have hprod_r : S * (1 + L) = 1 := by
    have ht1 : Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range N, (-L) ^ k) * (1 + L))
        atTop (𝓝 (S * (1 + L))) := hsum.hasSum.tendsto_sum_nat.mul tendsto_const_nhds
    have ht2 : Tendsto (fun N : ℕ ↦ (1 : U →L[ℝ] U) - (-L) ^ N) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hlim
    exact tendsto_nhds_unique ht1 (ht2.congr fun N ↦ (hpart_r N).symm)
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖(-L) ^ k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpow_le hgeom
  have hnorm_S : ‖S‖ ≤ (1 - q)⁻¹ := by
    calc ‖S‖
        ≤ ∑' k : ℕ, ‖(-L) ^ k‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, q ^ k := hnorm_sum.tsum_le_tsum hpow_le hgeom
      _ = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq_nn hsmall
  exact ⟨hsum, hprod_l, hprod_r, hnorm_S⟩

end OptimizationDynamics.Systems
