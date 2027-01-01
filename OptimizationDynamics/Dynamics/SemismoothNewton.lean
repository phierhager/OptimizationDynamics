/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Newton
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Data.EReal.Inv
import Mathlib.Tactic.Measurability
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded
import OptimizationDynamics.Meta.Provenance

/-!
# Semismooth (Slant) Newton Methods in Banach and Function Spaces

This module develops slant / Newton differentiability in real Banach spaces, proves local
superlinear convergence of the abstract semismooth Newton iteration reusing `newtonStep` from
`OptimizationDynamics.Dynamics.Newton`, and establishes the fundamental `Lᵖ → L^q` (`q < p`)
norm-gap slant differentiability of the pointwise `max(0, ·)` and box-projection Nemytskii
operators on arbitrary finite measure spaces.

Main results:
- `IsSlantDifferentiableAt`: slant / Newton differentiability definition.
- `isSlantDifferentiableAt_of_hasFDerivAt`: bridge from Fréchet differentiability with
  continuous derivative.
- `isSlantDifferentiableAt_comp`: chain rule for slant-differentiable maps.
- `semismoothNewton_local_superlinear`: local superlinear convergence (with clean finite
  termination when `x n = p`) of abstract semismooth Newton.
- `maxZeroLp`, `maxZeroSlantDeriv`, `clampLp`, `clampSlantDeriv`, `lpMonoExp`: pointwise
  Nemytskii operators, Heaviside slant derivatives, and exponent-lowering inclusions from
  `Lp ℝ p μ` to `Lp ℝ q μ`.
- `isSlantDifferentiableAt_maxZeroLp` (`1 ≤ q < p < ⊤`) and
  `isSlantDifferentiableAt_maxZeroLp_top` (`1 ≤ q < ⊤`, `p = ⊤`): norm-gap slant
  differentiability on any finite measure space.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics

section AbstractSlant

variable {E Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Slant (Newton) differentiability of `F : E → Y` at `x` with generalized derivative
`G : E → E →L[ℝ] Y`: `‖F (x + h) - F x - G (x + h) h‖ / ‖h‖ → 0` as `h → 0`, `h ≠ 0`. -/
def IsSlantDifferentiableAt (F : E → Y) (G : E → E →L[ℝ] Y) (x : E) : Prop :=
  Tendsto (fun h : E ↦ ‖F (x + h) - F x - G (x + h) h‖ / ‖h‖) (𝓝[≠] 0) (𝓝 0)

/-- Constant maps are slant-differentiable with zero derivative. -/
theorem isSlantDifferentiableAt_const (c : Y) (x : E) :
    IsSlantDifferentiableAt (fun _ : E ↦ c) (fun _ ↦ 0) x := by
  unfold IsSlantDifferentiableAt
  simp [tendsto_const_nhds]

/-- Continuous linear maps are slant-differentiable with themselves as constant derivative. -/
theorem isSlantDifferentiableAt_clm (L : E →L[ℝ] Y) (x : E) :
    IsSlantDifferentiableAt L (fun _ ↦ L) x := by
  unfold IsSlantDifferentiableAt
  have heq : (fun h : E ↦ ‖L (x + h) - L x - L h‖ / ‖h‖) = fun _ ↦ 0 := by
    ext h; simp [map_add]
  rw [heq]; exact tendsto_const_nhds

/-- Every Fréchet-differentiable map with `G` continuous at `x` and `G x = f'` is
slant-differentiable at `x` with slant derivative `G`. -/
theorem isSlantDifferentiableAt_of_hasFDerivAt {F : E → Y} {f' : E →L[ℝ] Y}
    {G : E → E →L[ℝ] Y} {x : E} (hf : HasFDerivAt F f' x)
    (hG_cont : ContinuousAt G x) (hGx : G x = f') :
    IsSlantDifferentiableAt F G x := by
  unfold IsSlantDifferentiableAt
  have h1 : Tendsto (fun h : E ↦ ‖F (x + h) - F x - f' h‖ / ‖h‖) (𝓝[≠] 0) (𝓝 0) := by
    have ho := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf)
    rw [Metric.tendsto_nhds]
    intro ε hε
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [ho (half_pos hε)] with h hh
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    by_cases h0 : h = 0
    · simp [h0, hε]
    · have hp : 0 < ‖h‖ := norm_pos_iff.mpr h0
      exact ((div_le_iff₀ hp).mpr hh).trans_lt (half_lt_self hε)
  have h2 : Tendsto (fun h : E ↦ ‖G (x + h) - f'‖) (𝓝[≠] 0) (𝓝 0) := by
    have hshift : Tendsto (fun h : E ↦ x + h) (𝓝[≠] 0) (𝓝 x) :=
      ((continuous_const.add continuous_id).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).trans (by simp)
    have hGlim : Tendsto (fun h : E ↦ G (x + h)) (𝓝[≠] 0) (𝓝 f') := by
      rw [← hGx]; exact hG_cont.tendsto.comp hshift
    exact tendsto_iff_norm_sub_tendsto_zero.mp hGlim
  refine squeeze_zero (fun h ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)) (fun h ↦ ?_)
    (by simpa using h1.add h2)
  have hsplit : F (x + h) - F x - G (x + h) h =
      (F (x + h) - F x - f' h) - (G (x + h) - f') h := by
    simp only [sub_apply]; abel
  have hnorm_G : ‖(G (x + h) - f') h‖ / ‖h‖ ≤ ‖G (x + h) - f'‖ := by
    by_cases h0 : h = 0
    · simp [h0]
    · exact (div_le_iff₀ (norm_pos_iff.mpr h0)).mpr ((G (x + h) - f').le_opNorm h)
  calc ‖F (x + h) - F x - G (x + h) h‖ / ‖h‖
      ≤ (‖F (x + h) - F x - f' h‖ + ‖(G (x + h) - f') h‖) / ‖h‖ := by
        rw [hsplit]
        exact div_le_div_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
    _ = ‖F (x + h) - F x - f' h‖ / ‖h‖ + ‖(G (x + h) - f') h‖ / ‖h‖ := add_div _ _ _
    _ ≤ ‖F (x + h) - F x - f' h‖ / ‖h‖ + ‖G (x + h) - f'‖ := by linarith

/-- Sum rule for slant differentiability. -/
theorem isSlantDifferentiableAt_add {F₁ F₂ : E → Y} {G₁ G₂ : E → E →L[ℝ] Y} {x : E}
    (h1 : IsSlantDifferentiableAt F₁ G₁ x) (h2 : IsSlantDifferentiableAt F₂ G₂ x) :
    IsSlantDifferentiableAt (fun z ↦ F₁ z + F₂ z) (fun z ↦ G₁ z + G₂ z) x := by
  unfold IsSlantDifferentiableAt at *
  refine squeeze_zero (fun h ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)) (fun h ↦ ?_)
    (by simpa using h1.add h2)
  have heq : F₁ (x + h) + F₂ (x + h) - (F₁ x + F₂ x) - (G₁ (x + h) + G₂ (x + h)) h =
      (F₁ (x + h) - F₁ x - G₁ (x + h) h) + (F₂ (x + h) - F₂ x - G₂ (x + h) h) := by
    simp only [add_apply]; abel
  rw [heq, ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)

/-- Negation rule for slant differentiability. -/
theorem isSlantDifferentiableAt_neg {F : E → Y} {G : E → E →L[ℝ] Y} {x : E}
    (hF : IsSlantDifferentiableAt F G x) :
    IsSlantDifferentiableAt (fun z ↦ -F z) (fun z ↦ -G z) x := by
  unfold IsSlantDifferentiableAt at *
  refine hF.congr fun h ↦ ?_
  have heq : -F (x + h) - -F x - (-G (x + h)) h = -(F (x + h) - F x - G (x + h) h) := by
    simp only [neg_apply]; abel
  rw [heq, norm_neg]

/-- Difference rule for slant differentiability. -/
theorem isSlantDifferentiableAt_sub {F₁ F₂ : E → Y} {G₁ G₂ : E → E →L[ℝ] Y} {x : E}
    (h1 : IsSlantDifferentiableAt F₁ G₁ x) (h2 : IsSlantDifferentiableAt F₂ G₂ x) :
    IsSlantDifferentiableAt (fun z ↦ F₁ z - F₂ z) (fun z ↦ G₁ z - G₂ z) x := by
  simpa only [sub_eq_add_neg] using isSlantDifferentiableAt_add h1 (isSlantDifferentiableAt_neg h2)

/-- Scalar multiplication rule for slant differentiability. -/
theorem isSlantDifferentiableAt_smul (c : ℝ) {F : E → Y} {G : E → E →L[ℝ] Y} {x : E}
    (hF : IsSlantDifferentiableAt F G x) :
    IsSlantDifferentiableAt (fun z ↦ c • F z) (fun z ↦ c • G z) x := by
  unfold IsSlantDifferentiableAt at *
  have hlim : Tendsto (fun h : E ↦ |c| * (‖F (x + h) - F x - G (x + h) h‖ / ‖h‖))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa using hF.const_mul |c|
  refine hlim.congr fun h ↦ ?_
  have heq : c • F (x + h) - c • F x - (c • G (x + h)) h =
      c • (F (x + h) - F x - G (x + h) h) := by
    simp only [smul_apply, smul_sub]
  rw [heq, norm_smul, Real.norm_eq_abs, mul_div_assoc]

/-- Local Lipschitz bound at `x` implied by slant differentiability with locally bounded
generalized derivative. -/
lemma eventually_norm_sub_le_of_isSlantDifferentiableAt {F : E → Y} {G : E → E →L[ℝ] Y}
    {x : E} {C : ℝ} (_hC : 0 ≤ C) (hF : IsSlantDifferentiableAt F G x)
    (hG_bnd : ∀ᶠ h in 𝓝 0, ‖G (x + h)‖ ≤ C) :
    ∀ᶠ h in 𝓝 0, ‖F (x + h) - F x‖ ≤ (C + 1) * ‖h‖ := by
  have hsmall : ∀ᶠ h in 𝓝[≠] 0, ‖F (x + h) - F x - G (x + h) h‖ / ‖h‖ < 1 :=
    (Metric.tendsto_nhds.mp hF 1 one_pos).mono fun h hh ↦ by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))] at hh
  have hsmall_nhds : ∀ᶠ h in 𝓝 0, h ≠ 0 → ‖F (x + h) - F x - G (x + h) h‖ / ‖h‖ < 1 :=
    eventually_nhdsWithin_iff.mp hsmall
  filter_upwards [hG_bnd, hsmall_nhds] with h hGb hsm
  by_cases h0 : h = 0
  · simp [h0]
  · have hp : 0 < ‖h‖ := norm_pos_iff.mpr h0
    have hr : ‖F (x + h) - F x - G (x + h) h‖ ≤ 1 * ‖h‖ :=
      ((div_lt_iff₀ hp).mp (hsm h0)).le
    have hsplit : F (x + h) - F x = (F (x + h) - F x - G (x + h) h) + G (x + h) h := by abel
    calc ‖F (x + h) - F x‖
        ≤ ‖F (x + h) - F x - G (x + h) h‖ + ‖G (x + h) h‖ := by
          conv_lhs => rw [hsplit]
          exact norm_add_le _ _
      _ ≤ 1 * ‖h‖ + C * ‖h‖ :=
          add_le_add hr (((G (x + h)).le_opNorm h).trans
            (mul_le_mul_of_nonneg_right hGb (norm_nonneg h)))
      _ = (C + 1) * ‖h‖ := by ring

/-- **Chain rule for slant differentiability**: if `F₁` is slant-differentiable at `x` with
locally bounded `G₁`, and `F₂` is slant-differentiable at `F₁ x` with locally bounded `G₂`,
then `F₂ ∘ F₁` is slant-differentiable at `x` with slant derivative `(G₂ ∘ F₁) · G₁`. -/
@[main_result, folklore]
theorem isSlantDifferentiableAt_comp {F₁ : E → Z} {F₂ : Z → Y}
    {G₁ : E → E →L[ℝ] Z} {G₂ : Z → Z →L[ℝ] Y} {x : E} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hF₁ : IsSlantDifferentiableAt F₁ G₁ x)
    (hF₂ : IsSlantDifferentiableAt F₂ G₂ (F₁ x))
    (hG₁_bnd : ∀ᶠ h in 𝓝 0, ‖G₁ (x + h)‖ ≤ C₁)
    (hG₂_bnd : ∀ᶠ d in 𝓝 0, ‖G₂ (F₁ x + d)‖ ≤ C₂) :
    IsSlantDifferentiableAt (fun z ↦ F₂ (F₁ z)) (fun z ↦ (G₂ (F₁ z)).comp (G₁ z)) x := by
  have hlip : ∀ᶠ h in 𝓝 0, ‖F₁ (x + h) - F₁ x‖ ≤ (C₁ + 1) * ‖h‖ :=
    eventually_norm_sub_le_of_isSlantDifferentiableAt hC₁ hF₁ hG₁_bnd
  let L : ℝ := C₁ + 1
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have hΔ_tend : Tendsto (fun h : E ↦ F₁ (x + h) - F₁ x) (𝓝 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hlip, Metric.ball_mem_nhds (0 : E) (div_pos hε hL_pos)] with h hhl hhb
    rw [dist_zero_right]
    rw [Metric.mem_ball, dist_zero_right] at hhb
    exact hhl.trans_lt ((mul_lt_mul_of_pos_left hhb hL_pos).trans_eq (by field_simp [hL_pos.ne']))
  unfold IsSlantDifferentiableAt at *
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h2_ev : ∀ᶠ d in 𝓝 0, d ≠ 0 →
      ‖F₂ (F₁ x + d) - F₂ (F₁ x) - G₂ (F₁ x + d) d‖ / ‖d‖ < ε / (2 * L) :=
    eventually_nhdsWithin_iff.mp
      ((Metric.tendsto_nhds.mp hF₂ (ε / (2 * L)) (by positivity)).mono fun d hd ↦ by
        rwa [Real.dist_eq, sub_zero,
          abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))] at hd)
  have h1_ev : ∀ᶠ h in 𝓝[≠] 0,
      ‖F₁ (x + h) - F₁ x - G₁ (x + h) h‖ / ‖h‖ < ε / (2 * (C₂ + 1)) :=
    (Metric.tendsto_nhds.mp hF₁ (ε / (2 * (C₂ + 1))) (by positivity)).mono fun h hh ↦ by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))] at hh
  have hG₂_pull : ∀ᶠ h in 𝓝 0, ‖G₂ (F₁ (x + h))‖ ≤ C₂ :=
    (hΔ_tend.eventually hG₂_bnd).mono fun h hh ↦ by simpa [add_sub_cancel] using hh
  have h2_pull : ∀ᶠ h in 𝓝 0, F₁ (x + h) - F₁ x ≠ 0 →
      ‖F₂ (F₁ (x + h)) - F₂ (F₁ x) - G₂ (F₁ (x + h)) (F₁ (x + h) - F₁ x)‖ /
        ‖F₁ (x + h) - F₁ x‖ < ε / (2 * L) :=
    (hΔ_tend.eventually h2_ev).mono fun h hh hne ↦ by simpa [add_sub_cancel] using hh hne
  filter_upwards [h1_ev, (hlip.filter_mono nhdsWithin_le_nhds),
    (hG₂_pull.filter_mono nhdsWithin_le_nhds), (h2_pull.filter_mono nhdsWithin_le_nhds),
    self_mem_nhdsWithin] with h h1 hlip_h hG₂_h h2_h hne
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hp : 0 < ‖h‖ := norm_pos_iff.mpr hne
  set Δ := F₁ (x + h) - F₁ x
  have hsplit : F₂ (F₁ (x + h)) - F₂ (F₁ x) - (G₂ (F₁ (x + h))).comp (G₁ (x + h)) h =
      (F₂ (F₁ (x + h)) - F₂ (F₁ x) - G₂ (F₁ (x + h)) Δ) +
      G₂ (F₁ (x + h)) (F₁ (x + h) - F₁ x - G₁ (x + h) h) := by
    simp only [ContinuousLinearMap.comp_apply, Δ, map_sub]; abel
  have htermA : ‖F₂ (F₁ (x + h)) - F₂ (F₁ x) - G₂ (F₁ (x + h)) Δ‖ / ‖h‖ < ε / 2 := by
    by_cases hΔ : Δ = 0
    · have hf_eq : F₁ (x + h) = F₁ x := sub_eq_zero.mp hΔ
      simp [hf_eq, hΔ, half_pos hε]
    · have hΔp : 0 < ‖Δ‖ := norm_pos_iff.mpr hΔ
      have hdiv_le : ‖Δ‖ / ‖h‖ ≤ L := (div_le_iff₀ hp).mpr hlip_h
      calc ‖F₂ (F₁ (x + h)) - F₂ (F₁ x) - G₂ (F₁ (x + h)) Δ‖ / ‖h‖
          = (‖F₂ (F₁ (x + h)) - F₂ (F₁ x) - G₂ (F₁ (x + h)) Δ‖ / ‖Δ‖) * (‖Δ‖ / ‖h‖) := by
            field_simp [hΔp.ne', hp.ne']
        _ ≤ (‖F₂ (F₁ (x + h)) - F₂ (F₁ x) - G₂ (F₁ (x + h)) Δ‖ / ‖Δ‖) * L :=
            mul_le_mul_of_nonneg_left hdiv_le (div_nonneg (norm_nonneg _) (norm_nonneg _))
        _ < (ε / (2 * L)) * L := mul_lt_mul_of_pos_right (h2_h hΔ) hL_pos
        _ = ε / 2 := by field_simp [hL_pos.ne']
  have htermB : ‖G₂ (F₁ (x + h)) (F₁ (x + h) - F₁ x - G₁ (x + h) h)‖ / ‖h‖ < ε / 2 := by
    calc ‖G₂ (F₁ (x + h)) (F₁ (x + h) - F₁ x - G₁ (x + h) h)‖ / ‖h‖
        ≤ (C₂ * ‖F₁ (x + h) - F₁ x - G₁ (x + h) h‖) / ‖h‖ :=
          div_le_div_of_nonneg_right
            (((G₂ (F₁ (x + h))).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right hG₂_h (norm_nonneg _)))
            hp.le
      _ ≤ (C₂ + 1) * (‖F₁ (x + h) - F₁ x - G₁ (x + h) h‖ / ‖h‖) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (norm_nonneg _) hp.le)
      _ < (C₂ + 1) * (ε / (2 * (C₂ + 1))) :=
          mul_lt_mul_of_pos_left h1 (by linarith)
      _ = ε / 2 := by field_simp [show C₂ + 1 ≠ 0 by linarith]
  calc ‖F₂ (F₁ (x + h)) - F₂ (F₁ x) - (G₂ (F₁ (x + h))).comp (G₁ (x + h)) h‖ / ‖h‖
      ≤ (‖F₂ (F₁ (x + h)) - F₂ (F₁ x) - G₂ (F₁ (x + h)) Δ‖ +
          ‖G₂ (F₁ (x + h)) (F₁ (x + h) - F₁ x - G₁ (x + h) h)‖) / ‖h‖ := by
        rw [hsplit]; exact div_le_div_of_nonneg_right (norm_add_le _ _) hp.le
    _ = ‖F₂ (F₁ (x + h)) - F₂ (F₁ x) - G₂ (F₁ (x + h)) Δ‖ / ‖h‖ +
          ‖G₂ (F₁ (x + h)) (F₁ (x + h) - F₁ x - G₁ (x + h) h)‖ / ‖h‖ := add_div _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add htermA htermB
    _ = ε := add_halves ε

/-- **Local superlinear convergence of abstract semismooth Newton**: if `F p = 0`, `F` is
slant-differentiable at `p` with invertible generalized derivative `G`, and `‖(G z)⁻¹‖ ≤ B`
uniformly on `closedBall p r`, then for a sufficiently small ball `closedBall p δ` the
iterates `x n = (newtonStep F G)^[n] x₀` remain in `closedBall p δ`, converge to `p`, and
converge Q-superlinearly (`‖x (n + 1) - p‖ / ‖x n - p‖ → 0`, with `0 / 0 = 0` for exact
finite termination). Adapts [facchinei2004], Theorem 7.5.5, to general Banach spaces.
Adapted; differs from [facchinei2004] in formalization scope. -/
@[main_result, cite facchinei2004 "Theorem 7.5.5, semismooth Newton" (relation := adapted)]
theorem semismoothNewton_local_superlinear
    {F : E → Y} {G : E → E ≃L[ℝ] Y} {p : E} {r B : ℝ}
    (hr : 0 < r) (hB : 0 < B) (hzero : F p = 0)
    (hG : IsSlantDifferentiableAt F (fun z ↦ (G z : E →L[ℝ] Y)) p)
    (hinv : ∀ z ∈ Metric.closedBall p r, ‖((G z).symm : Y →L[ℝ] E)‖ ≤ B) :
    ∃ δ > 0, δ ≤ r ∧ ∀ x₀ ∈ Metric.closedBall p δ,
      let x n := (newtonStep F G)^[n] x₀
      (∀ n, x n ∈ Metric.closedBall p δ) ∧
      Tendsto (fun n ↦ ‖x n - p‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖x (n + 1) - p‖ / ‖x n - p‖) atTop (𝓝 0) := by
  have hstep_bound : ∀ z ∈ Metric.closedBall p r,
      ‖newtonStep F G z - p‖ ≤
        B * ‖F (p + (z - p)) - F p - (G (p + (z - p)) : E →L[ℝ] Y) (z - p)‖ := by
    intro z hz
    have hEq : newtonStep F G z - p =
        -((G z).symm (F z - F p - (G z : E →L[ℝ] Y) (z - p))) := by
      dsimp only [newtonStep]
      rw [hzero, sub_zero, map_sub, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply]
      abel
    rw [show p + (z - p) = z by abel, hEq, norm_neg]
    exact (((G z).symm : Y →L[ℝ] E).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hinv z hz) (norm_nonneg _))
  have hhalf_ev : ∀ᶠ h in 𝓝[≠] 0,
      ‖F (p + h) - F p - (G (p + h) : E →L[ℝ] Y) h‖ / ‖h‖ < (2 * B)⁻¹ :=
    (Metric.tendsto_nhds.mp hG (2 * B)⁻¹ (by positivity)).mono fun h hh ↦ by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))] at hh
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.mem_nhdsWithin_iff.mp hhalf_ev
  let δ : ℝ := min r (η₀ / 2)
  have hδ_pos : 0 < δ := lt_min hr (half_pos hη₀_pos)
  have hδ_le_r : δ ≤ r := min_le_left _ _
  refine ⟨δ, hδ_pos, hδ_le_r, fun x₀ hx₀ ↦ ?_⟩
  intro x
  have hcontract : ∀ z ∈ Metric.closedBall p δ,
      ‖newtonStep F G z - p‖ ≤ (1 / 2 : ℝ) * ‖z - p‖ := by
    intro z hz
    by_cases hzp : z = p
    · have hfix : newtonStep F G p = p := newtonStep_eq_self_iff.mpr hzero
      simp [hzp, hfix]
    · have hne : z - p ≠ 0 := sub_ne_zero.mpr hzp
      have hdist_le : ‖z - p‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hmem_ball : z - p ∈ Metric.ball (0 : E) η₀ ∩ {(0 : E)}ᶜ := by
        refine ⟨?_, hne⟩
        rw [Metric.mem_ball, dist_zero_right]
        exact hdist_le.trans_lt ((min_le_right r (η₀ / 2)).trans_lt (half_lt_self hη₀_pos))
      have hq : ‖F (p + (z - p)) - F p - (G (p + (z - p)) : E →L[ℝ] Y) (z - p)‖ / ‖z - p‖ <
          (2 * B)⁻¹ := hη₀ hmem_ball
      have hnp : 0 < ‖z - p‖ := norm_pos_iff.mpr hne
      have hres := ((div_lt_iff₀ hnp).mp hq).le
      calc ‖newtonStep F G z - p‖
          ≤ B * ‖F (p + (z - p)) - F p - (G (p + (z - p)) : E →L[ℝ] Y) (z - p)‖ :=
            hstep_bound z (Metric.closedBall_subset_closedBall hδ_le_r hz)
        _ ≤ B * ((2 * B)⁻¹ * ‖z - p‖) := mul_le_mul_of_nonneg_left hres hB.le
        _ = (1 / 2 : ℝ) * ‖z - p‖ := by field_simp [hB.ne']
  have hstay : ∀ n, x n ∈ Metric.closedBall p δ := by
    intro n
    induction n with
    | zero => simpa [x] using hx₀
    | succ n ih =>
      have hx_succ : x (n + 1) = newtonStep F G (x n) := by
        simp [x, Function.iterate_succ_apply']
      rw [hx_succ, Metric.mem_closedBall, dist_eq_norm]
      have hdist : ‖x n - p‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using ih
      linarith [hcontract (x n) ih]
  have hgeom : ∀ n, ‖x n - p‖ ≤ (1 / 2 : ℝ) ^ n * ‖x₀ - p‖ := by
    intro n
    induction n with
    | zero => simp [x]
    | succ n ih =>
      have hx_succ : x (n + 1) = newtonStep F G (x n) := by
        simp [x, Function.iterate_succ_apply']
      rw [hx_succ]
      calc ‖newtonStep F G (x n) - p‖
          ≤ (1 / 2 : ℝ) * ‖x n - p‖ := hcontract (x n) (hstay n)
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * ‖x₀ - p‖) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (n + 1) * ‖x₀ - p‖ := by ring
  have hconv : Tendsto (fun n ↦ ‖x n - p‖) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ norm_nonneg _) hgeom
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ‖x₀ - p‖)
  have hsuper : Tendsto (fun n ↦ ‖x (n + 1) - p‖ / ‖x n - p‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev : ∀ᶠ h in 𝓝[≠] 0,
        ‖F (p + h) - F p - (G (p + h) : E →L[ℝ] Y) h‖ / ‖h‖ < ε / B :=
      (Metric.tendsto_nhds.mp hG (ε / B) (div_pos hε hB)).mono fun h hh ↦ by
        rwa [Real.dist_eq, sub_zero,
          abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))] at hh
    obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhdsWithin_iff.mp hev
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv η hη_pos
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    by_cases hxp : x n = p
    · have hx_succ : x (n + 1) = p := by
        simp [x, Function.iterate_succ_apply', hxp, newtonStep_eq_self_iff.mpr hzero]
      simp [hxp, hx_succ, hε]
    · have hne : x n - p ≠ 0 := sub_ne_zero.mpr hxp
      have hnp : 0 < ‖x n - p‖ := norm_pos_iff.mpr hne
      have hlt_η : ‖x n - p‖ < η := by
        simpa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hN n hn
      have hq : ‖F (p + (x n - p)) - F p - (G (p + (x n - p)) : E →L[ℝ] Y) (x n - p)‖ /
          ‖x n - p‖ < ε / B := hη ⟨by simpa [Metric.mem_ball, dist_zero_right] using hlt_η, hne⟩
      have hx_succ : x (n + 1) = newtonStep F G (x n) := by
        simp [x, Function.iterate_succ_apply']
      rw [hx_succ]
      calc ‖newtonStep F G (x n) - p‖ / ‖x n - p‖
          ≤ (B * ‖F (p + (x n - p)) - F p - (G (p + (x n - p)) : E →L[ℝ] Y) (x n - p)‖) /
              ‖x n - p‖ :=
            div_le_div_of_nonneg_right
              (hstep_bound (x n) (Metric.closedBall_subset_closedBall hδ_le_r (hstay n))) hnp.le
        _ = B * (‖F (p + (x n - p)) - F p - (G (p + (x n - p)) : E →L[ℝ] Y) (x n - p)‖ /
              ‖x n - p‖) := mul_div_assoc _ _ _
        _ < B * (ε / B) := mul_lt_mul_of_pos_left hq hB
        _ = ε := mul_div_cancel₀ ε hB.ne'
  exact ⟨hstay, hconv, hsuper⟩

end AbstractSlant

section LpMaxZero

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Lowering the exponent `q ≤ p` on a finite measure space as a map `Lp ℝ p μ → Lp ℝ q μ`. -/
def lpMonoExp [IsFiniteMeasure μ] {p q : ℝ≥0∞} (hpq : q ≤ p) (u : Lp ℝ p μ) : Lp ℝ q μ :=
  ((Lp.memLp u).mono_exponent hpq).toLp u

lemma lpMonoExp_coeFn [IsFiniteMeasure μ] {p q : ℝ≥0∞} (hpq : q ≤ p) (u : Lp ℝ p μ) :
    (lpMonoExp hpq u : Ω → ℝ) =ᵐ[μ] (u : Ω → ℝ) :=
  ((Lp.memLp u).mono_exponent hpq).coeFn_toLp

lemma memLp_maxZero [IsFiniteMeasure μ] {p q : ℝ≥0∞} (hpq : q ≤ p) (u : Lp ℝ p μ) :
    MemLp (fun ω ↦ max (0 : ℝ) (u ω)) q μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ max (0 : ℝ) (u ω)) μ :=
    aestronglyMeasurable_const.sup (Lp.aestronglyMeasurable u)
  have hp : MemLp (fun ω ↦ max (0 : ℝ) (u ω)) p μ := by
    refine (Lp.memLp u).norm.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 (u ω))]
    exact max_le (abs_nonneg _) (le_abs_self _)
  exact hp.mono_exponent hpq

/-- Pointwise `max(0, ·)` Nemytskii operator `Lp ℝ p μ → Lp ℝ q μ` for `q ≤ p` on a finite
measure space. -/
def maxZeroLp [IsFiniteMeasure μ] {p q : ℝ≥0∞} (hpq : q ≤ p) (u : Lp ℝ p μ) : Lp ℝ q μ :=
  (memLp_maxZero hpq u).toLp (fun ω ↦ max (0 : ℝ) (u ω))

lemma maxZeroLp_coeFn [IsFiniteMeasure μ] {p q : ℝ≥0∞} (hpq : q ≤ p) (u : Lp ℝ p μ) :
    (maxZeroLp hpq u : Ω → ℝ) =ᵐ[μ] fun ω ↦ max (0 : ℝ) (u ω) :=
  (memLp_maxZero hpq u).coeFn_toLp

lemma memLp_heavisideMul [IsFiniteMeasure μ] {p q : ℝ≥0∞} (hpq : q ≤ p)
    (u h : Lp ℝ p μ) :
    MemLp (fun ω ↦ if 0 < u ω then h ω else 0) q μ := by
  have hset : NullMeasurableSet {ω | 0 < u ω} μ :=
    nullMeasurableSet_lt aemeasurable_const (Lp.aestronglyMeasurable u).aemeasurable
  have hmeas : AEStronglyMeasurable (fun ω ↦ if 0 < u ω then h ω else 0) μ := by
    have heq : (fun ω ↦ if 0 < u ω then h ω else 0) =
        {ω | 0 < u ω}.indicator (h : Ω → ℝ) := by
      ext ω; by_cases hω : 0 < u ω <;> simp [hω]
    rw [heq]
    exact (Lp.aestronglyMeasurable h).indicator₀ hset
  have hp : MemLp (fun ω ↦ if 0 < u ω then h ω else 0) p μ :=
    (Lp.memLp h).norm.mono' hmeas (Eventually.of_forall fun ω ↦ by
      by_cases hω : 0 < u ω
      · simp only [ite_eq_left hω, le_refl]
      · simp only [ite_eq_right hω, norm_zero, norm_nonneg])
  exact hp.mono_exponent hpq

@[nolint unusedArguments]
lemma norm_heavisideMul_le [IsFiniteMeasure μ] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : q ≤ p) (u h : Lp ℝ p μ) :
    ‖(memLp_heavisideMul hpq u h).toLp (fun ω ↦ if 0 < u ω then h ω else 0)‖ ≤
      (μ Set.univ).toReal ^ (q.toReal⁻¹ - p.toReal⁻¹) * ‖h‖ := by
  have hq1 : 1 ≤ q := Fact.out
  have hq0 : q ≠ 0 := by intro hz; simp [hz] at hq1
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (memLp_heavisideMul hpq u h).coeFn_toLp]
  have h1 : eLpNorm (fun ω ↦ if 0 < u ω then h ω else 0) q μ ≤ eLpNorm (h : Ω → ℝ) q μ := by
    refine eLpNorm_mono_ae (f := fun ω ↦ if 0 < u ω then h ω else 0) (g := (h : Ω → ℝ))
      ?_ (Eventually.of_forall fun ω ↦ ?_)
    · have hset : NullMeasurableSet {ω | 0 < u ω} μ :=
        nullMeasurableSet_lt aemeasurable_const (Lp.aestronglyMeasurable u).aemeasurable
      have heq : (fun ω ↦ if 0 < u ω then h ω else 0) =
          {ω | 0 < u ω}.indicator (h : Ω → ℝ) := by
        ext ω; by_cases hω : 0 < u ω <;> simp [hω]
      rw [heq]; exact (Lp.aestronglyMeasurable h).indicator₀ hset
    · by_cases hω : 0 < u ω
      · simp only [ite_eq_left hω, le_refl]
      · simp only [ite_eq_right hω, norm_zero, norm_nonneg]
  have h2 : eLpNorm (h : Ω → ℝ) q μ ≤
      eLpNorm (h : Ω → ℝ) p μ * μ Set.univ ^ (1 / q.toReal - 1 / p.toReal) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq (Lp.aestronglyMeasurable h)
  have hle := h1.trans h2
  have hexp_eq : 1 / q.toReal - 1 / p.toReal = q.toReal⁻¹ - p.toReal⁻¹ := by simp [one_div]
  rw [hexp_eq] at hle
  have hfin : eLpNorm (h : Ω → ℝ) p μ * μ Set.univ ^ (q.toReal⁻¹ - p.toReal⁻¹) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (Lp.eLpNorm_lt_top h).ne ?_
    have hnn : 0 ≤ q.toReal⁻¹ - p.toReal⁻¹ := by
      by_cases hp_top : p = ⊤
      · simp [hp_top]
      · have hle_r : q.toReal ≤ p.toReal := ENNReal.toReal_mono hp_top hpq
        have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 (ne_top_of_le_ne_top hp_top hpq)
        exact sub_nonneg.mpr (inv_anti₀ hq_pos hle_r)
    exact ENNReal.rpow_ne_top_of_nonneg hnn (measure_ne_top μ Set.univ)
  have ht := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at ht
  linarith

/-- Pointwise Heaviside slant derivative `h ↦ 1_{u > 0} h` from `Lp ℝ p μ` to `Lp ℝ q μ`. -/
def maxZeroSlantDeriv [IsFiniteMeasure μ] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : q ≤ p) (u : Lp ℝ p μ) :
    Lp ℝ p μ →L[ℝ] Lp ℝ q μ :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ (memLp_heavisideMul hpq u h).toLp (fun ω ↦ if 0 < u ω then h ω else 0)
      map_add' := fun h₁ h₂ ↦ by
        refine Lp.ext ?_
        filter_upwards [(memLp_heavisideMul hpq u (h₁ + h₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_heavisideMul hpq u h₁).toLp _)
            ((memLp_heavisideMul hpq u h₂).toLp _),
          (memLp_heavisideMul hpq u h₁).coeFn_toLp,
          (memLp_heavisideMul hpq u h₂).coeFn_toLp,
          Lp.coeFn_add h₁ h₂] with ω h12 hadd h1 h2 hh
        rw [h12, hadd, Pi.add_apply, h1, h2, hh, Pi.add_apply]
        by_cases hω : 0 < u ω <;> simp [hω]
      map_smul' := fun c h ↦ by
        refine Lp.ext ?_
        filter_upwards [(memLp_heavisideMul hpq u (c • h)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_heavisideMul hpq u h).toLp _),
          (memLp_heavisideMul hpq u h).coeFn_toLp,
          Lp.coeFn_smul c h] with ω hch hsm h1 hh
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hsm hh ⊢
        rw [hch, hsm, h1, hh]
        by_cases hω : 0 < u ω <;> simp [hω] }
    ((μ Set.univ).toReal ^ (q.toReal⁻¹ - p.toReal⁻¹))
    (norm_heavisideMul_le hpq u)

lemma maxZeroSlantDeriv_coeFn [IsFiniteMeasure μ] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : q ≤ p) (u h : Lp ℝ p μ) :
    (maxZeroSlantDeriv hpq u h : Ω → ℝ) =ᵐ[μ] fun ω ↦ if 0 < u ω then h ω else 0 :=
  (memLp_heavisideMul hpq u h).coeFn_toLp

/-- Uniform operator-norm bound on `maxZeroSlantDeriv hpq u`, independent of `u`. -/
lemma maxZeroSlantDeriv_opNorm_le [IsFiniteMeasure μ] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : q ≤ p) (u : Lp ℝ p μ) :
    ‖maxZeroSlantDeriv hpq u‖ ≤ (μ Set.univ).toReal ^ (q.toReal⁻¹ - p.toReal⁻¹) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg ENNReal.toReal_nonneg _) _

/-- Exact pointwise residual bound for `max(0, ·)` with the Heaviside slant derivative:
`|max(0, a + d) - max(0, a) - 1_{a + d > 0} d| ≤ 1_{a ≠ 0 ∧ |a| ≤ |d|} * |d|`. -/
private lemma maxZero_residual_abs_le (a d : ℝ) :
    |max (0 : ℝ) (a + d) - max (0 : ℝ) a - (if 0 < a + d then d else 0)| ≤
      if a ≠ 0 ∧ |a| ≤ |d| then |d| else 0 := by
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hd : 0 < d
    · simp [hd, max_eq_right hd.le]
    · simp [hd, max_eq_left (not_lt.mp hd)]
  · by_cases hlt : |d| < |a|
    · have hnot : ¬ (a ≠ 0 ∧ |a| ≤ |d|) := fun h ↦ hlt.not_ge h.2
      rw [ite_eq_right hnot]
      rcases lt_or_gt_of_ne ha0 with haneg | hapos
      · have hbad : a + d < 0 := by
          rw [abs_of_neg haneg] at hlt
          linarith [(abs_lt.mp hlt).2]
        simp [max_eq_left haneg.le, max_eq_left hbad.le, not_lt.mpr hbad.le]
      · have hgood : 0 < a + d := by
          rw [abs_of_pos hapos] at hlt
          linarith [(abs_lt.mp hlt).1]
        simp [max_eq_right hapos.le, max_eq_right hgood.le, hgood]
    · have hcond : a ≠ 0 ∧ |a| ≤ |d| := ⟨ha0, not_lt.mp hlt⟩
      rw [ite_eq_left hcond]
      rcases le_or_gt a 0 with haneg | hapos
      · rcases le_or_gt (a + d) 0 with hbad | hgood
        · simp [max_eq_left haneg, max_eq_left hbad, not_lt.mpr hbad]
        · rw [max_eq_left haneg, max_eq_right hgood.le, ite_eq_left hgood]
          have : a + d - 0 - d = a := by ring
          rw [this, abs_of_nonpos haneg, abs_of_pos (by linarith)]
          linarith
      · rcases le_or_gt (a + d) 0 with hbad | hgood
        · rw [max_eq_right hapos.le, max_eq_left hbad, ite_eq_right (not_lt.mpr hbad)]
          have : 0 - a - 0 = -a := by ring
          rw [this, abs_neg, abs_of_pos hapos, abs_of_neg (by linarith)]
          linarith
        · simp [max_eq_right hapos.le, max_eq_right hgood.le, hgood]

/-- **Norm-gap slant differentiability of `max(0, ·) : Lᵖ(μ) → L^q(μ)` for `1 ≤ q < p < ⊤`**:
on any finite measure space, the pointwise positive-part Nemytskii operator is slant
differentiable from `Lp ℝ p μ` to `Lp ℝ q μ` with Heaviside slant derivative
`maxZeroSlantDeriv`. This is the infinite-dimensional norm-gap mechanism underlying
semismooth Newton / PDAS in function spaces. -/
@[main_result, folklore]
theorem isSlantDifferentiableAt_maxZeroLp [IsFiniteMeasure μ]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hqp : q < p) (hp_top : p ≠ ⊤) (u : Lp ℝ p μ) :
    IsSlantDifferentiableAt (maxZeroLp (μ := μ) hqp.le) (maxZeroSlantDeriv hqp.le) u := by
  have hq1 : 1 ≤ q := Fact.out
  have hq_top : q ≠ ⊤ := ne_top_of_lt (hqp.trans_le le_top)
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (by intro h; simp [h] at hq1) hq_top
  have hp_pos : 0 < p.toReal := hq_pos.trans (ENNReal.toReal_strict_mono hp_top hqp)
  have hqp_r : q.toReal < p.toReal := ENNReal.toReal_strict_mono hp_top hqp
  let s : ℝ := p.toReal / q.toReal
  have hs_gt1 : 1 < s := (one_lt_div hq_pos).mpr hqp_r
  let s' : ℝ := p.toReal / (p.toReal - q.toReal)
  have hconj : s.HolderConjugate s' := by
    refine Real.holderConjugate_iff.mpr ⟨hs_gt1, ?_⟩
    dsimp [s, s']
    field_simp [hq_pos.ne', hp_pos.ne', (sub_pos.mpr hqp_r).ne']
    ring
  have hs'_pos : 0 < s' := div_pos hp_pos (sub_pos.mpr hqp_r)
  have hinv_diff_pos : 0 < q.toReal⁻¹ - p.toReal⁻¹ :=
    sub_pos.mpr (inv_strictAnti₀ hq_pos hqp_r)
  have hmeas_zero : Tendsto (fun n : ℕ ↦ (μ {ω | u ω ≠ 0 ∧ |u ω| < ((n : ℝ) + 1)⁻¹}).toReal)
      atTop (𝓝 0) := by
    let S : ℕ → Set Ω := fun n ↦ {ω | u ω ≠ 0 ∧ |u ω| < ((n : ℝ) + 1)⁻¹}
    have hS_meas : ∀ n, NullMeasurableSet (S n) μ := fun n ↦ by
      have h1 : NullMeasurableSet {ω | u ω ≠ 0} μ :=
        (nullMeasurableSet_eq_fun (Lp.aestronglyMeasurable u).aemeasurable
          aemeasurable_const).compl
      have h2 : NullMeasurableSet {ω | |u ω| < ((n : ℝ) + 1)⁻¹} μ :=
        nullMeasurableSet_lt (Lp.aestronglyMeasurable u).norm.aemeasurable aemeasurable_const
      exact h1.inter h2
    have hS_anti : Antitone S := by
      intro m n hmn ω hω
      refine ⟨hω.1, hω.2.trans_le ?_⟩
      exact inv_anti₀ (by positivity) (by have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn; linarith)
    have hS_empty : ⋂ n : ℕ, S n = ∅ := by
      ext ω
      simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, S, mem_ofPred_eq]
      by_cases hu0 : u ω = 0
      · exact ⟨0, fun h ↦ h.1 hu0⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hu0)
        refine ⟨n, fun h ↦ ?_⟩
        rw [one_div] at hn
        exact hn.not_gt h.2
    have ht := tendsto_measure_iInter_atTop hS_meas hS_anti ⟨0, measure_ne_top μ (S 0)⟩
    rw [hS_empty, measure_empty] at ht
    have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
    simpa only [Function.comp_def, ENNReal.toReal_zero] using hcomp
  unfold IsSlantDifferentiableAt
  rw [Metric.tendsto_nhds]
  intro ε hε
  let γ : ℝ := q.toReal⁻¹ - p.toReal⁻¹
  have hγ_pos : 0 < γ := hinv_diff_pos
  let τ : ℝ := ε ^ (γ⁻¹)
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hε _
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hmeas_zero (τ / 2) (half_pos hτ_pos)
  have hN_lt : (μ {ω | u ω ≠ 0 ∧ |u ω| < ((N : ℝ) + 1)⁻¹}).toReal < τ / 2 := by
    have := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at this
  let δ : ℝ := ((N : ℝ) + 1)⁻¹
  have hδ_pos : 0 < δ := by positivity
  let η : ℝ := δ * (τ / 2) ^ (p.toReal⁻¹)
  have hη_pos : 0 < η := mul_pos hδ_pos (Real.rpow_pos_of_pos (half_pos hτ_pos) _)
  refine Metric.mem_nhdsWithin_iff.mpr ⟨η, hη_pos, fun h ⟨hh_ball, hh_ne⟩ ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hh_ball
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh_ne
  change dist (‖maxZeroLp hqp.le (u + h) - maxZeroLp hqp.le u -
      maxZeroSlantDeriv hqp.le (u + h) h‖ / ‖h‖) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) hh_pos.le)]
  let A : Set Ω := {ω | u ω ≠ 0 ∧ |u ω| ≤ |h ω|}
  have hA_meas : NullMeasurableSet A μ := by
    have h1 : NullMeasurableSet {ω | u ω ≠ 0} μ :=
      (nullMeasurableSet_eq_fun (Lp.aestronglyMeasurable u).aemeasurable
        aemeasurable_const).compl
    have h2 : NullMeasurableSet {ω | |u ω| ≤ |h ω|} μ :=
      nullMeasurableSet_le (Lp.aestronglyMeasurable u).norm.aemeasurable
        (Lp.aestronglyMeasurable h).norm.aemeasurable
    exact h1.inter h2
  let res : Lp ℝ q μ := maxZeroLp hqp.le (u + h) - maxZeroLp hqp.le u -
    maxZeroSlantDeriv hqp.le (u + h) h
  have hres_ae : ∀ᵐ ω ∂μ, |res ω| ≤ A.indicator (fun ω ↦ |h ω|) ω := by
    filter_upwards [Lp.coeFn_sub (maxZeroLp hqp.le (u + h) - maxZeroLp hqp.le u)
        (maxZeroSlantDeriv hqp.le (u + h) h),
      Lp.coeFn_sub (maxZeroLp hqp.le (u + h)) (maxZeroLp hqp.le u),
      maxZeroLp_coeFn hqp.le (u + h),
      maxZeroLp_coeFn hqp.le u,
      maxZeroSlantDeriv_coeFn hqp.le (u + h) h,
      Lp.coeFn_add u h] with ω hs1 hs2 hm1 hm2 hd hadd
    rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, hm1, hm2, hd, hadd, Pi.add_apply]
    have hpt := maxZero_residual_abs_le (u ω) (h ω)
    by_cases hω : ω ∈ A
    · have hω' : u ω ≠ 0 ∧ |u ω| ≤ |h ω| := hω
      rw [indicator_of_mem hω]
      exact hpt.trans_eq (ite_eq_left hω')
    · have hω' : ¬ (u ω ≠ 0 ∧ |u ω| ≤ |h ω|) := hω
      rw [indicator_of_notMem hω]
      exact hpt.trans_eq (ite_eq_right hω')
  have hnorm_res : ‖res‖ ≤ (μ A).toReal ^ γ * ‖h‖ := by
    have hq0 : q ≠ 0 := by intro hz; simp [hz] at hq1
    have hp0 : p ≠ 0 := by intro hz; simp [hz] at hp_pos
    have h1 : eLpNorm (res : Ω → ℝ) q μ ≤ eLpNorm (A.indicator (h : Ω → ℝ)) q μ := by
      refine eLpNorm_mono_ae (Lp.aestronglyMeasurable res) ?_
      filter_upwards [hres_ae] with ω hω
      by_cases hmem : ω ∈ A
      · simpa only [indicator_of_mem hmem, Real.norm_eq_abs] using hω
      · simpa only [indicator_of_notMem hmem, norm_zero, Real.norm_eq_abs] using hω
    have h2 : eLpNorm (A.indicator (h : Ω → ℝ)) q μ = eLpNorm (h : Ω → ℝ) q (μ.restrict A) := by
      obtain ⟨B, hB_meas, hAB⟩ := hA_meas
      have hind_eq : A.indicator (h : Ω → ℝ) =ᵐ[μ] B.indicator (h : Ω → ℝ) := by
        filter_upwards [hAB] with ω hω
        have hiff : ω ∈ A ↔ ω ∈ B := by simpa using hω
        by_cases hm : ω ∈ A
        · rw [indicator_of_mem hm, indicator_of_mem (hiff.mp hm)]
        · rw [indicator_of_notMem hm, indicator_of_notMem (mt hiff.mpr hm)]
      rw [eLpNorm_congr_ae hind_eq,
        eLpNorm_indicator_eq_eLpNorm_restrict hB_meas,
        Measure.restrict_congr_set hAB.symm]
    have h3 : eLpNorm (h : Ω → ℝ) q (μ.restrict A) ≤
        eLpNorm (h : Ω → ℝ) p (μ.restrict A) *
          (μ.restrict A Set.univ) ^ (1 / q.toReal - 1 / p.toReal) :=
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp.le (Lp.aestronglyMeasurable h).restrict
    have h4 : eLpNorm (h : Ω → ℝ) p (μ.restrict A) ≤ eLpNorm (h : Ω → ℝ) p μ :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    have hμ_eq : μ.restrict A Set.univ = μ A := Measure.restrict_apply_univ A
    have hcomb : eLpNorm (res : Ω → ℝ) q μ ≤ eLpNorm (h : Ω → ℝ) p μ * (μ A) ^ γ := by
      have hhexp : 1 / q.toReal - 1 / p.toReal = γ := by simp [γ, one_div]
      calc eLpNorm (res : Ω → ℝ) q μ
          ≤ eLpNorm (h : Ω → ℝ) q (μ.restrict A) := h1.trans_eq h2
        _ ≤ eLpNorm (h : Ω → ℝ) p (μ.restrict A) * (μ A) ^ γ := by
            rwa [hμ_eq, hhexp] at h3
        _ ≤ eLpNorm (h : Ω → ℝ) p μ * (μ A) ^ γ :=
            mul_le_mul_of_nonneg_right h4 zero_le
    have hfin : eLpNorm (h : Ω → ℝ) p μ * (μ A) ^ γ ≠ ⊤ :=
      ENNReal.mul_ne_top (Lp.eLpNorm_lt_top h).ne
        (ENNReal.rpow_ne_top_of_nonneg hγ_pos.le (measure_ne_top μ A))
    rw [Lp.norm_def, Lp.norm_def]
    have htr := ENNReal.toReal_mono hfin hcomb
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at htr
    linarith
  have hsub : A ⊆ {ω | u ω ≠ 0 ∧ |u ω| < δ} ∪ {ω | δ ≤ |h ω|} := by
    intro ω hω
    by_cases hlt : |u ω| < δ
    · exact Or.inl ⟨hω.1, hlt⟩
    · exact Or.inr ((not_lt.mp hlt).trans hω.2)
  have hmarkov : (μ {ω | δ ≤ |h ω|}).toReal < τ / 2 := by
    have hmul : ENNReal.ofReal (δ ^ p.toReal) * μ {ω | δ ≤ |h ω|} ≤
        eLpNorm (h : Ω → ℝ) p μ ^ p.toReal := by
      have hsub_m : {ω | δ ≤ |h ω|} ⊆ {ω | ENNReal.ofReal (δ ^ p.toReal) ≤ ‖h ω‖ₑ ^ p.toReal} := by
        intro ω hω
        change δ ≤ |h ω| at hω
        rw [← Real.norm_eq_abs] at hω
        change ENNReal.ofReal (δ ^ p.toReal) ≤ ‖h ω‖ₑ ^ p.toReal
        calc ENNReal.ofReal (δ ^ p.toReal)
            ≤ ENNReal.ofReal (‖h ω‖ ^ p.toReal) :=
              ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hδ_pos.le hω hp_pos.le)
          _ = (ENNReal.ofReal ‖h ω‖) ^ p.toReal :=
              (ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le).symm
          _ = ‖h ω‖ₑ ^ p.toReal := by rw [ofReal_norm]
      have hcheb := mul_meas_ge_le_lintegral₀
        ((Lp.aestronglyMeasurable h).aemeasurable.enorm.pow_const p.toReal)
        (ENNReal.ofReal (δ ^ p.toReal))
      have hlint : ∫⁻ ω, ‖h ω‖ₑ ^ p.toReal ∂μ = eLpNorm (h : Ω → ℝ) p μ ^ p.toReal := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by intro hz; simp [hz] at hp_pos) hp_top,
          ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp_pos.ne', ENNReal.rpow_one]
        exact Lp.aestronglyMeasurable h
      exact (mul_le_mul_of_nonneg_left (measure_mono hsub_m) zero_le).trans
        (hcheb.trans_eq hlint)
    have hfin_r : eLpNorm (h : Ω → ℝ) p μ ^ p.toReal ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hp_pos.le (Lp.eLpNorm_lt_top h).ne
    have htr := ENNReal.toReal_mono hfin_r hmul
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hδ_pos.le _),
      ← ENNReal.toReal_rpow, ← Lp.norm_def] at htr
    have hle_div : (μ {ω | δ ≤ |h ω|}).toReal ≤ (‖h‖ / δ) ^ p.toReal := by
      rw [Real.div_rpow (norm_nonneg h) hδ_pos.le]
      exact (le_div_iff₀' (Real.rpow_pos_of_pos hδ_pos _)).mpr htr
    have hratio : ‖h‖ / δ < (τ / 2) ^ (p.toReal⁻¹) := by
      rwa [div_lt_iff₀ hδ_pos, mul_comm]
    calc (μ {ω | δ ≤ |h ω|}).toReal
        ≤ (‖h‖ / δ) ^ p.toReal := hle_div
      _ < ((τ / 2) ^ (p.toReal⁻¹)) ^ p.toReal :=
          Real.rpow_lt_rpow (div_nonneg (norm_nonneg h) hδ_pos.le) hratio hp_pos
      _ = τ / 2 := by
          rw [← Real.rpow_mul (half_pos hτ_pos).le, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
  have hμA_lt : (μ A).toReal < τ := by
    have h1 := (measure_mono (μ := μ) hsub).trans (measure_union_le _ _)
    have htr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) h1
    rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at htr
    linarith
  calc ‖res‖ / ‖h‖
      ≤ (μ A).toReal ^ γ := (div_le_iff₀ hh_pos).mpr hnorm_res
    _ < τ ^ γ := Real.rpow_lt_rpow ENNReal.toReal_nonneg hμA_lt hγ_pos
    _ = ε := by
        dsimp [τ]
        rw [← Real.rpow_mul hε.le, inv_mul_cancel₀ hγ_pos.ne', Real.rpow_one]

/-- **Norm-gap slant differentiability of `max(0, ·) : L^∞(μ) → L^q(μ)` for `1 ≤ q < ⊤`**. -/
@[main_result, folklore]
theorem isSlantDifferentiableAt_maxZeroLp_top [IsFiniteMeasure μ]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q < ⊤) (u : Lp ℝ ⊤ μ) :
    IsSlantDifferentiableAt (maxZeroLp (μ := μ) (p := ⊤) le_top)
      (maxZeroSlantDeriv (p := ⊤) (q := q) le_top) u := by
  have hq1 : 1 ≤ q := Fact.out
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (by intro h; simp [h] at hq1) hq_top.ne
  have hmeas_zero : Tendsto (fun n : ℕ ↦ (μ {ω | u ω ≠ 0 ∧ |u ω| < ((n : ℝ) + 1)⁻¹}).toReal)
      atTop (𝓝 0) := by
    let S : ℕ → Set Ω := fun n ↦ {ω | u ω ≠ 0 ∧ |u ω| < ((n : ℝ) + 1)⁻¹}
    have hS_meas : ∀ n, NullMeasurableSet (S n) μ := fun n ↦
      (nullMeasurableSet_eq_fun (Lp.aestronglyMeasurable u).aemeasurable
        aemeasurable_const).compl.inter
        (nullMeasurableSet_lt (Lp.aestronglyMeasurable u).norm.aemeasurable aemeasurable_const)
    have hS_anti : Antitone S := fun m n hmn ω hω ↦
      ⟨hω.1, hω.2.trans_le (inv_anti₀ (by positivity)
        (by have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn; linarith))⟩
    have hS_empty : ⋂ n : ℕ, S n = ∅ := by
      ext ω
      simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, S, mem_ofPred_eq]
      by_cases hu0 : u ω = 0
      · exact ⟨0, fun h ↦ h.1 hu0⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hu0)
        refine ⟨n, fun h ↦ ?_⟩
        rw [one_div] at hn
        exact hn.not_gt h.2
    have ht := tendsto_measure_iInter_atTop hS_meas hS_anti ⟨0, measure_ne_top μ (S 0)⟩
    rw [hS_empty, measure_empty] at ht
    have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
    simpa only [Function.comp_def, ENNReal.toReal_zero] using hcomp
  unfold IsSlantDifferentiableAt
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hmeas_zero (ε ^ q.toReal) (Real.rpow_pos_of_pos hε _)
  have hN_lt : (μ {ω | u ω ≠ 0 ∧ |u ω| < ((N : ℝ) + 1)⁻¹}).toReal < ε ^ q.toReal := by
    have := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at this
  let δ : ℝ := ((N : ℝ) + 1)⁻¹
  have hδ_pos : 0 < δ := by positivity
  refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ_pos, fun h ⟨hh_ball, hh_ne⟩ ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hh_ball
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh_ne
  change dist (‖maxZeroLp (p := ⊤) le_top (u + h) - maxZeroLp (p := ⊤) le_top u -
      maxZeroSlantDeriv (p := ⊤) (q := q) le_top (u + h) h‖ / ‖h‖) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) hh_pos.le)]
  let S : Set Ω := {ω | u ω ≠ 0 ∧ |u ω| < δ}
  have hS_meas : NullMeasurableSet S μ :=
    (nullMeasurableSet_eq_fun (Lp.aestronglyMeasurable u).aemeasurable
      aemeasurable_const).compl.inter
      (nullMeasurableSet_lt (Lp.aestronglyMeasurable u).norm.aemeasurable aemeasurable_const)
  let res : Lp ℝ q μ := maxZeroLp (p := ⊤) le_top (u + h) - maxZeroLp (p := ⊤) le_top u -
    maxZeroSlantDeriv (p := ⊤) (q := q) le_top (u + h) h
  have hh_ae : ∀ᵐ ω ∂μ, |h ω| ≤ ‖h‖ := by
    have hlt := ae_le_eLpNormEssSup (f := (h : Ω → ℝ)) (μ := μ)
    filter_upwards [hlt] with ω hω
    have hnorm : eLpNormEssSup (h : Ω → ℝ) μ = eLpNorm (h : Ω → ℝ) ⊤ μ :=
      (eLpNorm_exponent_top (Lp.aestronglyMeasurable h)).symm
    rw [hnorm] at hω
    have hfin : eLpNorm (h : Ω → ℝ) ⊤ μ ≠ ⊤ := (Lp.eLpNorm_lt_top h).ne
    have htr := ENNReal.toReal_mono hfin hω
    rw [← Lp.norm_def, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
      Real.norm_eq_abs] at htr
    exact htr
  have hres_ae : ∀ᵐ ω ∂μ, |res ω| ≤ S.indicator (fun _ ↦ ‖h‖) ω := by
    filter_upwards [Lp.coeFn_sub (maxZeroLp (p := ⊤) le_top (u + h) - maxZeroLp (p := ⊤) le_top u)
        (maxZeroSlantDeriv (p := ⊤) (q := q) le_top (u + h) h),
      Lp.coeFn_sub (maxZeroLp (p := ⊤) le_top (u + h)) (maxZeroLp (p := ⊤) le_top u),
      maxZeroLp_coeFn (p := ⊤) le_top (u + h),
      maxZeroLp_coeFn (p := ⊤) le_top u,
      maxZeroSlantDeriv_coeFn (p := ⊤) (q := q) le_top (u + h) h,
      Lp.coeFn_add u h, hh_ae] with ω hs1 hs2 hm1 hm2 hd hadd hhb
    rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, hm1, hm2, hd, hadd, Pi.add_apply]
    have hpt := maxZero_residual_abs_le (u ω) (h ω)
    by_cases hmem : ω ∈ S
    · rw [indicator_of_mem hmem]
      refine hpt.trans ?_
      split_ifs <;> linarith [norm_nonneg h]
    · rw [indicator_of_notMem hmem]
      have hnot : ¬ (u ω ≠ 0 ∧ |u ω| ≤ |h ω|) := fun hc ↦
        hmem ⟨hc.1, hc.2.trans_lt (hhb.trans_lt hh_ball)⟩
      exact hpt.trans_eq (ite_eq_right hnot)
  have hres_le : eLpNorm (res : Ω → ℝ) q μ ≤ (μ S) ^ (1 / q.toReal) * ENNReal.ofReal ‖h‖ := by
    have h1 : eLpNorm (res : Ω → ℝ) q μ ≤ eLpNorm (S.indicator fun _ : Ω ↦ ‖h‖) q μ := by
      refine eLpNorm_mono_ae (Lp.aestronglyMeasurable res) ?_
      filter_upwards [hres_ae] with ω hω
      rw [Real.norm_eq_abs]
      refine hω.trans ?_
      by_cases hmem : ω ∈ S
      · simp [hmem]
      · simp [hmem]
    rw [eLpNorm_indicator_const hS_meas (by intro hz; simp [hz] at hq_pos) hq_top.ne,
      ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg h)] at h1
    exact h1.trans_eq (mul_comm _ _)
  have hfin : (μ S) ^ (1 / q.toReal) * ENNReal.ofReal ‖h‖ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ S))
      ENNReal.ofReal_ne_top
  have htr := ENNReal.toReal_mono hfin hres_le
  rw [← Lp.norm_def, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (norm_nonneg h)] at htr
  have hdiv : ‖res‖ / ‖h‖ ≤ (μ S).toReal ^ (1 / q.toReal) :=
    (div_le_iff₀ hh_pos).mpr htr
  have hrhs_lt : (μ S).toReal ^ (1 / q.toReal) < ε := by
    have hlt := Real.rpow_lt_rpow ENNReal.toReal_nonneg hN_lt (by positivity : 0 < 1 / q.toReal)
    rw [← Real.rpow_mul hε.le, one_div, mul_inv_cancel₀ hq_pos.ne', Real.rpow_one] at hlt
    simpa only [S, δ, one_div] using hlt
  exact hdiv.trans_lt hrhs_lt

/-- Pointwise box-projection operator `clamp(ua, ub, u) = ua + max(0, u - ua) - max(0, u - ub)`
from `Lp ℝ p μ` to `Lp ℝ q μ` (`q ≤ p`). -/
def clampLp [IsFiniteMeasure μ] {p q : ℝ≥0∞} (hpq : q ≤ p)
    (ua ub u : Lp ℝ p μ) : Lp ℝ q μ :=
  lpMonoExp hpq ua + maxZeroLp hpq (u - ua) - maxZeroLp hpq (u - ub)

/-- Pointwise slant derivative of `clampLp ua ub`: `h ↦ (1_{u > ua} - 1_{u > ub}) h`. -/
def clampSlantDeriv [IsFiniteMeasure μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : q ≤ p)
    (ua ub u : Lp ℝ p μ) : Lp ℝ p μ →L[ℝ] Lp ℝ q μ :=
  maxZeroSlantDeriv hpq (u - ua) - maxZeroSlantDeriv hpq (u - ub)

/-- Slant differentiability of the box projection `clamp(ua, ub, ·) : Lᵖ → L^q`
(`1 ≤ q < p < ⊤`). -/
theorem isSlantDifferentiableAt_clampLp [IsFiniteMeasure μ]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqp : q < p) (hp_top : p ≠ ⊤)
    (ua ub u : Lp ℝ p μ) :
    IsSlantDifferentiableAt (clampLp (μ := μ) hqp.le ua ub)
      (clampSlantDeriv hqp.le ua ub) u := by
  have hlin1 : IsSlantDifferentiableAt (fun v : Lp ℝ p μ ↦ v - ua)
      (fun _ ↦ ContinuousLinearMap.id ℝ (Lp ℝ p μ)) u := by
    unfold IsSlantDifferentiableAt
    dsimp only [ContinuousLinearMap.id_apply]
    have heq : (fun h : Lp ℝ p μ ↦ ‖u + h - ua - (u - ua) - h‖ / ‖h‖) = fun _ ↦ 0 := by
      ext h
      have h0 : u + h - ua - (u - ua) - h = 0 := by abel
      simp
    rw [heq]; exact tendsto_const_nhds
  have hlin2 : IsSlantDifferentiableAt (fun v : Lp ℝ p μ ↦ v - ub)
      (fun _ ↦ ContinuousLinearMap.id ℝ (Lp ℝ p μ)) u := by
    unfold IsSlantDifferentiableAt
    dsimp only [ContinuousLinearMap.id_apply]
    have heq : (fun h : Lp ℝ p μ ↦ ‖u + h - ub - (u - ub) - h‖ / ‖h‖) = fun _ ↦ 0 := by
      ext h
      have h0 : u + h - ub - (u - ub) - h = 0 := by abel
      simp
    rw [heq]; exact tendsto_const_nhds
  let C : ℝ := (μ Set.univ).toReal ^ (q.toReal⁻¹ - p.toReal⁻¹)
  have hC : 0 ≤ C := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hc1 : IsSlantDifferentiableAt (fun v ↦ maxZeroLp hqp.le (v - ua))
      (fun v ↦ maxZeroSlantDeriv hqp.le (v - ua)) u := by
    simpa only [ContinuousLinearMap.comp_id] using
      isSlantDifferentiableAt_comp zero_le_one hC hlin1
        (isSlantDifferentiableAt_maxZeroLp hqp hp_top (u - ua))
        (Eventually.of_forall fun _ ↦ ContinuousLinearMap.norm_id_le)
        (Eventually.of_forall fun _ ↦ maxZeroSlantDeriv_opNorm_le hqp.le _)
  have hc2 : IsSlantDifferentiableAt (fun v ↦ maxZeroLp hqp.le (v - ub))
      (fun v ↦ maxZeroSlantDeriv hqp.le (v - ub)) u := by
    simpa only [ContinuousLinearMap.comp_id] using
      isSlantDifferentiableAt_comp zero_le_one hC hlin2
        (isSlantDifferentiableAt_maxZeroLp hqp hp_top (u - ub))
        (Eventually.of_forall fun _ ↦ ContinuousLinearMap.norm_id_le)
        (Eventually.of_forall fun _ ↦ maxZeroSlantDeriv_opNorm_le hqp.le _)
  have hsum := isSlantDifferentiableAt_add
    (isSlantDifferentiableAt_const (lpMonoExp hqp.le ua) u) hc1
  have hsub := isSlantDifferentiableAt_sub hsum hc2
  simp only [zero_add] at hsub
  exact hsub

end LpMaxZero

end OptimizationDynamics
