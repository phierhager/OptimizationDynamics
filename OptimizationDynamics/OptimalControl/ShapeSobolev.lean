/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Elliptic.BoxSobolev
import Mathlib.Analysis.Calculus.Deriv.Inv
import OptimizationDynamics.Meta.Provenance

/-!
# Multidimensional weak Sobolev shape optimization and material derivatives

Deepens roadmap entry `24.14` from the classical 1D interval family to arbitrary
`(n + 1)`-dimensional bounded domains in weak Sobolev space `BoxH1Zero a b`:

1. **General `C¹` parametric weak elliptic pullback optimization**: on any fixed
   `BoxH1Zero a b`, given a parameter family `θ ↦ (a(θ), L(θ))` with `a(θ)` uniformly
   coercive on a parameter set `Θ` in a real Banach space `P`, we construct the weak
   PDE state `y(θ) ∈ BoxH1Zero a b`, prove optimal shape existence over any nonempty
   compact `Θ`, prove Fréchet differentiability `HasFDerivAt` of `θ ↦ y(θ)` (the weak
   material derivative solving `a(θ)(Dy(θ)(h), v) = DL(θ)(h)(v) - Da(θ)(h)(y(θ), v)`),
   and derive the adjoint-based reduced shape derivative formula.
2. **Moving `(n + 1)`-dimensional box domain `Ω(ℓ) = ∏ (0, ℓ_j)` pulled back to the
   unit reference box `Ω₀ = (0, 1)^{n+1}`**:
   derives the exact Jacobian-scaled elliptic form
   `a(ℓ; u, v) = (∏_k ℓ_k) * (∑_i ℓ_i⁻² κ_i ⟪∂_i u, ∂_i v⟫ + c₀ ⟪u, v⟫)` and load
   `L(ℓ)(v) = (∏_k ℓ_k) * ⟪f₀, v⟫`, proves uniform coercivity on
   `Θ = {ℓ | ∀ j, ℓ_min ≤ ℓ_j ≤ ℓ_max}`, constructs an optimal multidimensional domain
   `ℓ* ∈ Θ` for volume-penalized physical tracking, and proves the exact weak material
   and adjoint-based reduced shape derivatives (including compliance sensitivity
   `D(∫_{Ω(ℓ)} f₀ u(ℓ))(h)`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Finset
open OptimizationDynamics.PDE.Elliptic
open scoped InnerProductSpace

namespace OptimizationDynamics.OptimalControl.ShapeSobolev

section AbstractParametricShape

variable {P V : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Weak elliptic state `y(θ) ∈ V` solving `a(θ)(y(θ), v) = L(θ)(v)`. -/
def paramState (a : P → V →L[ℝ] V →L[ℝ] ℝ) (hco : ∀ θ, IsCoercive (a θ))
    (L : P → StrongDual ℝ V) (θ : P) : V :=
  solutionOperator (a θ) (hco θ) (L θ)

omit [NormedSpace ℝ P] in
/-- Continuity of the weak elliptic state map `θ ↦ y(θ)` whenever `a` and `L` are continuous
in operator norm and `a` is coercive. -/
theorem continuousAt_paramState {a : P → V →L[ℝ] V →L[ℝ] ℝ} (hco : ∀ θ, IsCoercive (a θ))
    {L : P → StrongDual ℝ V} {θ₀ : P}
    (ha_cont : Tendsto (fun θ ↦ ‖a θ - a θ₀‖) (𝓝 θ₀) (𝓝 0))
    (hL_cont : Tendsto (fun θ ↦ ‖L θ - L θ₀‖) (𝓝 θ₀) (𝓝 0)) :
    ContinuousAt (paramState a hco L) θ₀ := by
  obtain ⟨c, hc, hcb⟩ := hco θ₀
  have hnorm_diff : ∀ θ : P,
      c * ‖paramState a hco L θ - paramState a hco L θ₀‖ ≤
        ‖L θ - L θ₀‖ + ‖a θ - a θ₀‖ * ‖paramState a hco L θ‖ := fun θ ↦ by
    let y := paramState a hco L θ
    let y₀ := paramState a hco L θ₀
    let d := y - y₀
    have h1 := solutionOperator_spec (a θ₀) (hco θ₀) (L θ₀) d
    have h2 := solutionOperator_spec (a θ) (hco θ) (L θ) d
    have hsub : a θ₀ d d = (L θ - L θ₀) d - (a θ - a θ₀) y d := by
      have h1' : a θ₀ y₀ d = L θ₀ d := h1
      have h2' : a θ y d = L θ d := h2
      have hl : a θ₀ d d = a θ₀ y d - a θ₀ y₀ d := by
        change a θ₀ (y - y₀) d = a θ₀ y d - a θ₀ y₀ d
        rw [map_sub (a θ₀) y y₀, _root_.sub_apply]
      rw [hl, _root_.sub_apply, _root_.sub_apply, _root_.sub_apply]
      linarith
    have hlb : c * ‖d‖ ^ 2 ≤ a θ₀ d d := by simpa [sq, mul_assoc] using hcb d
    have hub : (L θ - L θ₀) d - (a θ - a θ₀) y d ≤
        (‖L θ - L θ₀‖ + ‖a θ - a θ₀‖ * ‖y‖) * ‖d‖ := by
      have hb1 : (L θ - L θ₀) d ≤ ‖L θ - L θ₀‖ * ‖d‖ :=
        (le_abs_self _).trans ((L θ - L θ₀).le_opNorm d)
      have hb2 : -((a θ - a θ₀) y d) ≤ ‖a θ - a θ₀‖ * ‖y‖ * ‖d‖ := by
        have h := ((a θ - a θ₀) y).le_opNorm d
        have h' := (a θ - a θ₀).le_opNorm y
        have hmul := h.trans (mul_le_mul_of_nonneg_right h' (norm_nonneg d))
        exact (neg_le_abs _).trans hmul
      linarith
    by_cases hd : d = 0
    · change c * ‖d‖ ≤ _; rw [hd, norm_zero, mul_zero]; positivity
    · have hpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
      nlinarith
  have hsmall : ∀ᶠ θ in 𝓝 θ₀, ‖a θ - a θ₀‖ ≤ c / 2 :=
    (ha_cont.eventually (gt_mem_nhds (half_pos hc))).mono fun _ h ↦ h.le
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hbound_y : ∀ᶠ θ in 𝓝 θ₀,
      (c / 2) * ‖paramState a hco L θ - paramState a hco L θ₀‖ ≤
        ‖L θ - L θ₀‖ + ‖a θ - a θ₀‖ * ‖paramState a hco L θ₀‖ := by
    filter_upwards [hsmall] with θ hθ
    have hnd := hnorm_diff θ
    have htri : ‖paramState a hco L θ‖ ≤
        ‖paramState a hco L θ - paramState a hco L θ₀‖ + ‖paramState a hco L θ₀‖ :=
      norm_le_norm_sub_add _ _
    have hmul : ‖a θ - a θ₀‖ * ‖paramState a hco L θ‖ ≤
        (c / 2) * ‖paramState a hco L θ - paramState a hco L θ₀‖ +
        ‖a θ - a θ₀‖ * ‖paramState a hco L θ₀‖ := by
      have h1 := mul_le_mul_of_nonneg_left htri (norm_nonneg (a θ - a θ₀))
      have h2 := mul_le_mul_of_nonneg_right hθ
        (norm_nonneg (paramState a hco L θ - paramState a hco L θ₀))
      linarith
    linarith
  have hlim_rhs : Tendsto (fun θ ↦ ‖L θ - L θ₀‖ + ‖a θ - a θ₀‖ * ‖paramState a hco L θ₀‖)
      (𝓝 θ₀) (𝓝 0) := by
    simpa using hL_cont.add (ha_cont.mul_const ‖paramState a hco L θ₀‖)
  have hev_lt : ∀ᶠ θ in 𝓝 θ₀,
      ‖L θ - L θ₀‖ + ‖a θ - a θ₀‖ * ‖paramState a hco L θ₀‖ < (c / 2) * ε :=
    hlim_rhs.eventually (gt_mem_nhds (by positivity))
  have hev_dist : ∀ᶠ θ in 𝓝 θ₀, dist (paramState a hco L θ) (paramState a hco L θ₀) < ε := by
    filter_upwards [hbound_y, hev_lt] with θ hb hlt
    rw [dist_eq_norm]
    have hc2 : 0 < c / 2 := half_pos hc
    nlinarith
  exact Metric.mem_nhds_iff.mp hev_dist

private lemma norm_sub_tendsto_zero_of_hasFDerivAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E →L[ℝ] F} {x₀ : E} (hf : HasFDerivAt f f' x₀) :
    Tendsto (fun x ↦ ‖f x - f x₀‖) (𝓝 x₀) (𝓝 0) := by
  have ho : ∀ᶠ h in 𝓝 (0 : E), ‖f (x₀ + h) - f x₀ - f' h‖ ≤ 1 * ‖h‖ :=
    (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf)) one_pos
  have hsub : Tendsto (fun x : E ↦ x - x₀) (𝓝 x₀) (𝓝 0) := by
    have hc : Continuous (fun x : E ↦ x - x₀) := continuous_id.sub continuous_const
    simpa using hc.tendsto x₀
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsm : ∀ᶠ x in 𝓝 x₀, ‖x - x₀‖ < ε / (‖f'‖ + 1) := by
    have := Metric.tendsto_nhds.mp hsub (ε / (‖f'‖ + 1)) (by positivity)
    filter_upwards [this] with x hx
    simpa [dist_eq_norm] using hx
  filter_upwards [hsub.eventually ho, hsm] with x hox hxs
  have h1 := norm_le_norm_sub_add (f x - f x₀) (f' (x - x₀))
  have h2 := f'.le_opNorm (x - x₀)
  have h3 : ‖f x - f x₀‖ ≤ (‖f'‖ + 1) * ‖x - x₀‖ := by
    simp only [add_sub_cancel, one_mul] at hox
    linarith
  have hpos : 0 < ‖f'‖ + 1 := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  calc ‖f x - f x₀‖ ≤ (‖f'‖ + 1) * ‖x - x₀‖ := h3
    _ < (‖f'‖ + 1) * (ε / (‖f'‖ + 1)) := mul_lt_mul_of_pos_left hxs hpos
    _ = ε := mul_div_cancel₀ ε hpos.ne'

private lemma paramState_diff_bound
    {a : P → V →L[ℝ] V →L[ℝ] ℝ} (hco : ∀ θ, IsCoercive (a θ))
    {L : P → StrongDual ℝ V} {θ₀ : P}
    {a' : P →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)} {L' : P →L[ℝ] StrongDual ℝ V}
    {c : ℝ} (hcb : ∀ u : V, c * ‖u‖ * ‖u‖ ≤ a θ₀ u u) (h : P) :
    let y₀ := paramState a hco L θ₀
    let yh := paramState a hco L (θ₀ + h)
    let dy := solutionOperator (a θ₀) (hco θ₀) (L' h - a' h y₀)
    c * ‖yh - y₀ - dy‖ ≤
      ‖L (θ₀ + h) - L θ₀ - L' h‖ +
      ‖a (θ₀ + h) - a θ₀ - a' h‖ * ‖y₀‖ +
      ‖a (θ₀ + h) - a θ₀‖ * ‖yh - y₀‖ := by
  intro y₀ yh dy
  let r := yh - y₀ - dy
  have hweak : ∀ v : V, a θ₀ r v =
      (L (θ₀ + h) - L θ₀ - L' h) v -
      ((a (θ₀ + h) - a θ₀ - a' h) y₀) v -
      ((a (θ₀ + h) - a θ₀) (yh - y₀)) v := fun v ↦ by
    have h1 : a (θ₀ + h) yh v = L (θ₀ + h) v :=
      solutionOperator_spec (a (θ₀ + h)) (hco (θ₀ + h)) (L (θ₀ + h)) v
    have h2 : a θ₀ y₀ v = L θ₀ v := solutionOperator_spec (a θ₀) (hco θ₀) (L θ₀) v
    have h3 : a θ₀ dy v = L' h v - a' h y₀ v :=
      solutionOperator_spec (a θ₀) (hco θ₀) (L' h - a' h y₀) v
    have hl : a θ₀ r v = a θ₀ yh v - a θ₀ y₀ v - a θ₀ dy v := by
      change a θ₀ (yh - y₀ - dy) v = _
      rw [map_sub (a θ₀) (yh - y₀) dy, map_sub (a θ₀) yh y₀,
        _root_.sub_apply, _root_.sub_apply]
    rw [hl, _root_.sub_apply, _root_.sub_apply, _root_.sub_apply, _root_.sub_apply,
      _root_.sub_apply, _root_.sub_apply, _root_.sub_apply,
      map_sub (a (θ₀ + h)) yh y₀, map_sub (a θ₀) yh y₀,
      _root_.sub_apply, _root_.sub_apply, _root_.sub_apply]
    linarith
  by_cases hr0 : r = 0
  · change c * ‖r‖ ≤ _; rw [hr0, norm_zero, mul_zero]; positivity
  · have hpos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
    have hlb : c * ‖r‖ ^ 2 ≤ a θ₀ r r := by simpa [sq, mul_assoc] using hcb r
    rw [hweak r] at hlb
    have hb1 : (L (θ₀ + h) - L θ₀ - L' h) r ≤ ‖L (θ₀ + h) - L θ₀ - L' h‖ * ‖r‖ :=
      (le_abs_self _).trans ((L (θ₀ + h) - L θ₀ - L' h).le_opNorm r)
    have hb2 : -((a (θ₀ + h) - a θ₀ - a' h) y₀ r) ≤
        ‖a (θ₀ + h) - a θ₀ - a' h‖ * ‖y₀‖ * ‖r‖ := by
      have h_1 := ((a (θ₀ + h) - a θ₀ - a' h) y₀).le_opNorm r
      have h_2 := (a (θ₀ + h) - a θ₀ - a' h).le_opNorm y₀
      exact (neg_le_abs _).trans (h_1.trans (mul_le_mul_of_nonneg_right h_2 (norm_nonneg r)))
    have hb3 : -((a (θ₀ + h) - a θ₀) (yh - y₀) r) ≤
        ‖a (θ₀ + h) - a θ₀‖ * ‖yh - y₀‖ * ‖r‖ := by
      have h_1 := ((a (θ₀ + h) - a θ₀) (yh - y₀)).le_opNorm r
      have h_2 := (a (θ₀ + h) - a θ₀).le_opNorm (yh - y₀)
      exact (neg_le_abs _).trans (h_1.trans (mul_le_mul_of_nonneg_right h_2 (norm_nonneg r)))
    change c * ‖r‖ ≤ _
    nlinarith

/-- **Weak material derivative of the parametric elliptic PDE state**:
if `a` is Fréchet differentiable at `θ₀` in operator norm (with operator-norm bounded derivative
`a'`) and `L` is Fréchet differentiable at `θ₀`, then `θ ↦ y(θ)` is Fréchet differentiable at
`θ₀` with derivative `h ↦ Dy(h)` solving `a(θ₀)(Dy(h), v) = (L' h) v - (a' h) (y(θ₀)) v`. -/
@[main_result, folklore]
theorem hasFDerivAt_paramState
    {a : P → V →L[ℝ] V →L[ℝ] ℝ} (hco : ∀ θ, IsCoercive (a θ))
    {L : P → StrongDual ℝ V} {θ₀ : P}
    {a' : P →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)} {L' : P →L[ℝ] StrongDual ℝ V}
    (ha_li : (fun h : P ↦ a (θ₀ + h) - a θ₀ - a' h) =o[𝓝 0] (fun h : P ↦ h))
    (hL_d : HasFDerivAt L L' θ₀)
    (hC_a'_ex : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : P, ‖a' h‖ ≤ C * ‖h‖) :
    let y₀ := paramState a hco L θ₀
    let S₀ := solutionOperator (a θ₀) (hco θ₀)
    let rhs : P →L[ℝ] StrongDual ℝ V := L' - (ContinuousLinearMap.flip a' y₀)
    HasFDerivAt (paramState a hco L) (S₀.comp rhs) θ₀ := by
  intro y₀ S₀ rhs
  obtain ⟨C_a', hC_a', hC_a'_bd⟩ := hC_a'_ex
  have hadd_t : Tendsto (fun h : P ↦ θ₀ + h) (𝓝 0) (𝓝 θ₀) := by
    have hc_add : Continuous (fun h : P ↦ θ₀ + h) := continuous_const.add continuous_id
    simpa using hc_add.tendsto (0 : P)
  have hsub_t : Tendsto (fun θ : P ↦ θ - θ₀) (𝓝 θ₀) (𝓝 0) := by
    have hc : Continuous (fun θ : P ↦ θ - θ₀) := continuous_id.sub continuous_const
    simpa using hc.tendsto θ₀
  have ha_n : Tendsto (fun θ ↦ ‖a θ - a θ₀‖) (𝓝 θ₀) (𝓝 0) := by
    have ho : ∀ᶠ h in 𝓝 (0 : P), ‖a (θ₀ + h) - a θ₀ - a' h‖ ≤ 1 * ‖h‖ :=
      (Asymptotics.isLittleO_iff.mp ha_li) one_pos
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hsm : ∀ᶠ θ in 𝓝 θ₀, ‖θ - θ₀‖ < ε / (C_a' + 1) := by
      have := Metric.tendsto_nhds.mp hsub_t (ε / (C_a' + 1)) (by positivity)
      filter_upwards [this] with θ hθ
      simpa [dist_eq_norm] using hθ
    filter_upwards [hsub_t.eventually ho, hsm] with θ hox hxs
    simp only [add_sub_cancel, one_mul] at hox
    have h1 := norm_le_norm_sub_add (a θ - a θ₀) (a' (θ - θ₀))
    have h2 := hC_a'_bd (θ - θ₀)
    have hpos : 0 < C_a' + 1 := by positivity
    have hbd : ‖a θ - a θ₀‖ ≤ (C_a' + 1) * ‖θ - θ₀‖ := by linarith
    have hlt : (C_a' + 1) * ‖θ - θ₀‖ < ε :=
      (mul_lt_mul_of_pos_left hxs hpos).trans_eq (mul_div_cancel₀ ε hpos.ne')
    rw [Real.dist_eq, sub_zero]
    exact (abs_of_nonneg (norm_nonneg (a θ - a θ₀))).trans_lt (lt_of_le_of_lt hbd hlt)
  have hL_n : Tendsto (fun θ ↦ ‖L θ - L θ₀‖) (𝓝 θ₀) (𝓝 0) :=
    norm_sub_tendsto_zero_of_hasFDerivAt (F := StrongDual ℝ V) hL_d
  have hy_cont := continuousAt_paramState hco ha_n hL_n
  obtain ⟨c, hc, hcb⟩ := hco θ₀
  have hL_li : (fun h : P ↦ L (θ₀ + h) - L θ₀ - L' h) =o[𝓝 0] (fun h : P ↦ h) :=
    (hasFDerivAt_iff_isLittleO_nhds_zero (f := L) (f' := L') (x := θ₀)).mp hL_d
  have ha_diff_o : ∀ᶠ h in 𝓝 (0 : P), ‖a (θ₀ + h) - a θ₀‖ ≤ (C_a' + 1) * ‖h‖ := by
    filter_upwards [(Asymptotics.isLittleO_iff.mp ha_li) one_pos] with h hh
    have h1 := norm_le_norm_sub_add (a (θ₀ + h) - a θ₀) (a' h)
    have h2 := hC_a'_bd h
    rw [one_mul] at hh
    linarith
  have hgoal_o : (fun h : P ↦ paramState a hco L (θ₀ + h) - y₀ - S₀ (rhs h)) =o[𝓝 0]
      (fun h : P ↦ h) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hL_o := (Asymptotics.isLittleO_iff.mp hL_li) (show 0 < c * ε / 4 by positivity)
    have ha_o := (Asymptotics.isLittleO_iff.mp ha_li)
      (show 0 < c * ε / (4 * (‖y₀‖ + 1)) by positivity)
    have hy_sm : ∀ᶠ h in 𝓝 (0 : P), ‖paramState a hco L (θ₀ + h) - y₀‖ ≤
        (c * ε / (4 * (C_a' + 1))) := by
      have ht : Tendsto (fun h : P ↦ paramState a hco L (θ₀ + h)) (𝓝 0) (𝓝 y₀) :=
        hy_cont.tendsto.comp hadd_t
      have hlt := Metric.tendsto_nhds.mp ht (c * ε / (4 * (C_a' + 1))) (by positivity)
      filter_upwards [hlt] with h hh
      exact (by simpa [dist_eq_norm] using hh.le)
    filter_upwards [hL_o, ha_o, hy_sm, ha_diff_o] with h hLo hao hysm hado
    have hnorm_est := paramState_diff_bound hco (L := L) (a' := a') (L' := L') hcb h
    have ht1 : ‖L (θ₀ + h) - L θ₀ - L' h‖ ≤ (c * ε / 4) * ‖h‖ := hLo
    have ht2 : ‖a (θ₀ + h) - a θ₀ - a' h‖ * ‖y₀‖ ≤ (c * ε / 4) * ‖h‖ := by
      have h1 := mul_le_mul_of_nonneg_right hao (norm_nonneg y₀)
      have hfrac : ‖y₀‖ / (‖y₀‖ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      calc ‖a (θ₀ + h) - a θ₀ - a' h‖ * ‖y₀‖
          ≤ (c * ε / (4 * (‖y₀‖ + 1))) * ‖h‖ * ‖y₀‖ := h1
        _ = (c * ε / 4) * ‖h‖ * (‖y₀‖ / (‖y₀‖ + 1)) := by field_simp
        _ ≤ (c * ε / 4) * ‖h‖ * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = (c * ε / 4) * ‖h‖ := mul_one _
    have ht3 : ‖a (θ₀ + h) - a θ₀‖ * ‖paramState a hco L (θ₀ + h) - y₀‖ ≤ (c * ε / 4) * ‖h‖ := by
      have h1 := mul_le_mul_of_nonneg_left hysm (norm_nonneg (a (θ₀ + h) - a θ₀))
      have h2 := mul_le_mul_of_nonneg_right hado (by positivity : 0 ≤ c * ε / (4 * (C_a' + 1)))
      have hfrac : (C_a' + 1) / (C_a' + 1) = 1 := div_self (by positivity)
      calc ‖a (θ₀ + h) - a θ₀‖ * ‖paramState a hco L (θ₀ + h) - y₀‖
          ≤ ‖a (θ₀ + h) - a θ₀‖ * (c * ε / (4 * (C_a' + 1))) := h1
        _ ≤ (C_a' + 1) * ‖h‖ * (c * ε / (4 * (C_a' + 1))) := h2
        _ = (c * ε / 4) * ‖h‖ * ((C_a' + 1) / (C_a' + 1)) := by field_simp
        _ = (c * ε / 4) * ‖h‖ := by rw [hfrac, mul_one]
    have hsum : c * ‖paramState a hco L (θ₀ + h) - y₀ - S₀ (rhs h)‖ ≤ c * (ε * ‖h‖) := by
      have : (c * ε / 4) * ‖h‖ + (c * ε / 4) * ‖h‖ + (c * ε / 4) * ‖h‖ ≤ c * (ε * ‖h‖) := by
        nlinarith [mul_pos hc hε, norm_nonneg h]
      exact hnorm_est.trans (by linarith)
    exact le_of_mul_le_mul_left hsum hc
  exact hasFDerivAt_iff_isLittleO_nhds_zero.mpr hgoal_o

omit [NormedSpace ℝ P] in
/-- **Existence of an optimal weak PDE shape** on any nonempty compact parameter set `Θ`. -/
@[main_result, folklore]
theorem exists_optimal_paramShape {Θ : Set P} (hcomp : IsCompact Θ) (hne : Θ.Nonempty)
    {a : P → V →L[ℝ] V →L[ℝ] ℝ} (hco : ∀ θ, IsCoercive (a θ))
    {L : P → StrongDual ℝ V}
    (ha_cont : ∀ θ ∈ Θ, Tendsto (fun φ ↦ ‖a φ - a θ‖) (𝓝[Θ] θ) (𝓝 0))
    (hL_cont : ∀ θ ∈ Θ, Tendsto (fun φ ↦ ‖L φ - L θ‖) (𝓝[Θ] θ) (𝓝 0))
    {j : P → V → ℝ} (hj_cont : ContinuousOn (fun p : P × V ↦ j p.1 p.2) (Θ ×ˢ univ)) :
    ∃ θStar ∈ Θ, IsMinOn (fun θ ↦ j θ (paramState a hco L θ)) Θ θStar := by
  have hy_cont : ContinuousOn (paramState a hco L) Θ := fun θ hθ ↦ by
    obtain ⟨c, hc, hcb⟩ := hco θ
    have ha_t := ha_cont θ hθ
    have hL_t := hL_cont θ hθ
    have hsmall : ∀ᶠ φ in 𝓝[Θ] θ, ‖a φ - a θ‖ ≤ c / 2 :=
      (ha_t.eventually (gt_mem_nhds (half_pos hc))).mono fun _ h ↦ h.le
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    have hbound : ∀ᶠ φ in 𝓝[Θ] θ,
        (c / 2) * ‖paramState a hco L φ - paramState a hco L θ‖ ≤
          ‖L φ - L θ‖ + ‖a φ - a θ‖ * ‖paramState a hco L θ‖ := by
      filter_upwards [hsmall] with φ hφ
      let y := paramState a hco L φ
      let y₀ := paramState a hco L θ
      let d := y - y₀
      have hsub : a θ d d = (L φ - L θ) d - (a φ - a θ) y d := by
        have h1 : a θ y₀ d = L θ d := solutionOperator_spec (a θ) (hco θ) (L θ) d
        have h2 : a φ y d = L φ d := solutionOperator_spec (a φ) (hco φ) (L φ) d
        have hl : a θ d d = a θ y d - a θ y₀ d := by
          change a θ (y - y₀) d = a θ y d - a θ y₀ d
          rw [map_sub (a θ) y y₀, _root_.sub_apply]
        rw [hl, _root_.sub_apply, _root_.sub_apply, _root_.sub_apply]
        linarith
      have hlb : c * ‖d‖ ^ 2 ≤ a θ d d := by simpa [sq, mul_assoc] using hcb d
      have hub : (L φ - L θ) d - (a φ - a θ) y d ≤
          (‖L φ - L θ‖ + ‖a φ - a θ‖ * ‖y‖) * ‖d‖ := by
        have hb1 : (L φ - L θ) d ≤ ‖L φ - L θ‖ * ‖d‖ :=
          (le_abs_self _).trans ((L φ - L θ).le_opNorm d)
        have hb2 : -((a φ - a θ) y d) ≤ ‖a φ - a θ‖ * ‖y‖ * ‖d‖ :=
          (neg_le_abs _).trans (((a φ - a θ) y).le_opNorm d |>.trans
            (mul_le_mul_of_nonneg_right ((a φ - a θ).le_opNorm y) (norm_nonneg d)))
        linarith
      have hnd : c * ‖d‖ ≤ ‖L φ - L θ‖ + ‖a φ - a θ‖ * ‖y‖ := by
        by_cases hd : d = 0
        · rw [hd, norm_zero, mul_zero]; positivity
        · have hpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
          nlinarith
      have htri : ‖y‖ ≤ ‖d‖ + ‖y₀‖ := norm_le_norm_sub_add y y₀
      have hmul := mul_le_mul_of_nonneg_left htri (norm_nonneg (a φ - a θ))
      have hmul2 := mul_le_mul_of_nonneg_right hφ (norm_nonneg d)
      linarith
    have hlim : Tendsto (fun φ ↦ ‖L φ - L θ‖ + ‖a φ - a θ‖ * ‖paramState a hco L θ‖)
        (𝓝[Θ] θ) (𝓝 0) := by
      simpa using hL_t.add (ha_t.mul_const ‖paramState a hco L θ‖)
    filter_upwards [hbound, hlim.eventually (gt_mem_nhds (show 0 < (c / 2) * ε by positivity))]
      with φ hb hlt
    rw [dist_eq_norm]
    have hc2 : 0 < c / 2 := half_pos hc
    nlinarith
  have hcomp_cont : ContinuousOn (fun θ ↦ j θ (paramState a hco L θ)) Θ :=
    hj_cont.comp (continuousOn_id.prodMk hy_cont) fun θ hθ ↦ ⟨hθ, trivial⟩
  obtain ⟨θStar, hθStar, hmin⟩ := hcomp.exists_isMinOn hne hcomp_cont
  exact ⟨θStar, hθStar, hmin⟩

/-- **Adjoint-based reduced shape derivative** for general parametric weak elliptic PDEs:
if `p(θ₀)` solves `a(θ₀)(v, p(θ₀)) = j_y(θ₀, y(θ₀))(v)`, then
`DJ(θ₀)(h) = j_θ(θ₀, y(θ₀))(h) + L'(h)(p(θ₀)) - a'(h)(y(θ₀), p(θ₀))`. -/
@[main_result, folklore]
theorem hasFDerivAt_paramReducedObjective
    {a : P → V →L[ℝ] V →L[ℝ] ℝ} (hco : ∀ θ, IsCoercive (a θ))
    {L : P → StrongDual ℝ V} {θ₀ : P}
    {a' : P →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)} {L' : P →L[ℝ] StrongDual ℝ V}
    (ha_li : (fun h : P ↦ a (θ₀ + h) - a θ₀ - a' h) =o[𝓝 0] (fun h : P ↦ h))
    (hL_d : HasFDerivAt L L' θ₀)
    (hC_a'_ex : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : P, ‖a' h‖ ≤ C * ‖h‖)
    {j : P → V → ℝ} {j_θ : StrongDual ℝ P} {j_y : StrongDual ℝ V}
    (hj_d : HasFDerivAt (fun p : P × V ↦ j p.1 p.2)
      (j_θ.comp (ContinuousLinearMap.fst ℝ P V) +
        j_y.comp (ContinuousLinearMap.snd ℝ P V))
      (θ₀, paramState a hco L θ₀))
    {p₀ : V} (hp₀ : ∀ v : V, a θ₀ v p₀ = j_y v) :
    HasFDerivAt (fun θ ↦ j θ (paramState a hco L θ))
      (j_θ + (ContinuousLinearMap.apply ℝ ℝ p₀).comp L' -
        { toLinearMap :=
            { toFun := fun h ↦ a' h (paramState a hco L θ₀) p₀
              map_add' := fun h₁ h₂ ↦ by simp [map_add]
              map_smul' := fun c h ↦ by simp [map_smul] }
          cont := ((ContinuousLinearMap.apply ℝ ℝ p₀).continuous.comp
            ((ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) (paramState a hco L θ₀)).continuous.comp
              a'.continuous)) }) θ₀ := by
  have hy_d := hasFDerivAt_paramState hco ha_li hL_d hC_a'_ex
  have hcomp := hj_d.comp θ₀ ((hasFDerivAt_id θ₀).prodMk hy_d)
  refine hcomp.congr_fderiv ?_
  ext h
  simp only [_root_.add_apply, _root_.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.apply_apply]
  have hpair : j_y (solutionOperator (a θ₀) (hco θ₀)
      ((L' - ContinuousLinearMap.flip a' (paramState a hco L θ₀)) h)) =
      L' h p₀ - a' h (paramState a hco L θ₀) p₀ := by
    rw [← hp₀]
    exact solutionOperator_spec (a θ₀) (hco θ₀) _ p₀
  have hfst : (ContinuousLinearMap.fst ℝ P V)
      (h, (solutionOperator (a θ₀) (hco θ₀))
        (L' h - (a'.flip (paramState a hco L θ₀)) h)) = h := rfl
  have hsnd : (ContinuousLinearMap.snd ℝ P V)
      (h, (solutionOperator (a θ₀) (hco θ₀))
        (L' h - (a'.flip (paramState a hco L θ₀)) h)) =
      (solutionOperator (a θ₀) (hco θ₀))
        ((L' - ContinuousLinearMap.flip a' (paramState a hco L θ₀)) h) := rfl
  rw [hfst, hsnd, hpair]
  change j_θ h + (L' h p₀ - a' h (paramState a hco L θ₀) p₀) =
    j_θ h + L' h p₀ - a' h (paramState a hco L θ₀) p₀
  ring

end AbstractParametricShape

section MultidimBoxShape

variable {n : ℕ}

/-- Smooth positive clamping of box side-length vector `ℓ` to `[ℓ_min, ℓ_max]` so coercivity
holds globally in `ℝ^(n+1)` while agreeing with `ℓ` on the admissible shape box `Θ`. -/
def boxShapeSet (ℓ_min ℓ_max : ℝ) : Set (Fin (n + 1) → ℝ) :=
  {ℓ | ∀ j : Fin (n + 1), ℓ j ∈ Icc ℓ_min ℓ_max}

theorem isCompact_boxShapeSet (ℓ_min ℓ_max : ℝ) : IsCompact (boxShapeSet (n := n) ℓ_min ℓ_max) := by
  have heq : boxShapeSet (n := n) ℓ_min ℓ_max =
      Set.univ.pi fun _ : Fin (n + 1) ↦ Icc ℓ_min ℓ_max := by
    ext ℓ; simp [boxShapeSet, Set.mem_Icc, Pi.le_def, forall_and]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Clamped positive side-length `clampLen ℓ_min ℓ_max ℓ j = max ℓ_min (min ℓ_max (ℓ j))`. -/
def clampLen (ℓ_min ℓ_max : ℝ) (ℓ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  max ℓ_min (min ℓ_max (ℓ j))

/-- Reference unit box `Ω₀ = (0, 1)^(n + 1)` Sobolev space `H¹₀(Ω₀)`. -/
abbrev RefH1Zero (n : ℕ) :=
  BoxH1Zero (fun _ : Fin (n + 1) ↦ (0 : ℝ)) (fun _ : Fin (n + 1) ↦ (1 : ℝ))

/-- Pullback bilinear form `(u, v) ↦ ⟪T u, T v⟫_ℝ` along a bounded linear map `T : V →L[ℝ] W`. -/
def innerPullback {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (T : V →L[ℝ] W) : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟪T u, T v⟫_ℝ
          map_add' := fun v₁ v₂ ↦ by rw [map_add, inner_add_right]
          map_smul' := fun c v ↦ by simp [map_smul, inner_smul_right] }
      map_add' := fun u₁ u₂ ↦ by ext v; simp [map_add, inner_add_left]
      map_smul' := fun c u ↦ by ext v; simp [map_smul, inner_smul_left] }
    (‖T‖ * ‖T‖) fun u v ↦ by
      calc ‖⟪T u, T v⟫_ℝ‖ ≤ ‖T u‖ * ‖T v‖ := norm_inner_le_norm _ _
        _ ≤ (‖T‖ * ‖u‖) * (‖T‖ * ‖v‖) :=
            mul_le_mul (T.le_opNorm u) (T.le_opNorm v) (norm_nonneg _) (by positivity)
        _ = ‖T‖ * ‖T‖ * ‖u‖ * ‖v‖ := by ring

/-- Exact Jacobian-pulled-back weak elliptic bilinear form on the unit reference box
`Ω₀ = (0, 1)^(n + 1)` representing `-∑_i κ_i ∂_i² u + c₀ u` on the moving multidimensional
box `Ω(ℓ) = ∏_j (0, ℓ_j)`. -/
def boxPulledBackForm (κ : Fin (n + 1) → ℝ) (c₀ : ℝ)
    (ℓ : Fin (n + 1) → ℝ) : RefH1Zero n →L[ℝ] RefH1Zero n →L[ℝ] ℝ :=
  let a0 := fun _ : Fin (n + 1) ↦ (0 : ℝ)
  let b0 := fun _ : Fin (n + 1) ↦ (1 : ℝ)
  let jac := ∏ k : Fin (n + 1), ℓ k
  jac • ((∑ i : Fin (n + 1), (κ i / ℓ i ^ 2) • innerPullback (h1ZeroGrad a0 b0 i)) +
    c₀ • innerPullback (h1ZeroVal a0 b0))

lemma boxPulledBackForm_apply (κ : Fin (n + 1) → ℝ) (c₀ : ℝ)
    (ℓ : Fin (n + 1) → ℝ) (u v : RefH1Zero n) :
    boxPulledBackForm κ c₀ ℓ u v =
      (∏ k : Fin (n + 1), ℓ k) *
        ((∑ i : Fin (n + 1), (κ i / ℓ i ^ 2) *
            ⟪h1ZeroGrad (fun _ ↦ 0) (fun _ ↦ 1) i u,
              h1ZeroGrad (fun _ ↦ 0) (fun _ ↦ 1) i v⟫_ℝ) +
          c₀ * ⟪h1ZeroVal (fun _ ↦ 0) (fun _ ↦ 1) u,
            h1ZeroVal (fun _ ↦ 0) (fun _ ↦ 1) v⟫_ℝ) := by
  change (∏ k : Fin (n + 1), ℓ k) *
      ((∑ i : Fin (n + 1), (κ i / ℓ i ^ 2) • innerPullback (h1ZeroGrad _ _ i)) u v +
        c₀ * ⟪h1ZeroVal _ _ u, h1ZeroVal _ _ v⟫_ℝ) = _
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, innerPullback,
    LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk]

/-- Uniform coercivity of the pulled-back moving-box elliptic form on `boxShapeSet ℓ_min ℓ_max`. -/
theorem boxPulledBackForm_isCoercive (κ : Fin (n + 1) → ℝ) {c₀ ℓ_min ℓ_max : ℝ}
    (hκ : ∀ i, 0 < κ i) (hc₀ : 0 ≤ c₀) (hmin : 0 < ℓ_min)
    {ℓ : Fin (n + 1) → ℝ} (hℓ : ℓ ∈ boxShapeSet ℓ_min ℓ_max) :
    IsCoercive (boxPulledBackForm κ c₀ ℓ) := by
  have hℓ_pos : ∀ j, 0 < ℓ j := fun j ↦ hmin.trans_le (hℓ j).1
  have hjac_pos : 0 < ∏ k : Fin (n + 1), ℓ k := Finset.prod_pos fun k _ ↦ hℓ_pos k
  have hne : (Finset.univ : Finset (Fin (n + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
  let c_g : ℝ := Finset.univ.inf' hne (fun i ↦ κ i / ℓ i ^ 2)
  have hc_g : 0 < c_g := (Finset.lt_inf'_iff hne).mpr fun i _ ↦
    div_pos (hκ i) (sq_pos_of_pos (hℓ_pos i))
  let c : ℝ := (∏ k : Fin (n + 1), ℓ k) * (c_g / (1 + (n + 1 : ℝ)))
  refine ⟨c, mul_pos hjac_pos (div_pos hc_g (by positivity)), fun u ↦ ?_⟩
  rw [boxPulledBackForm_apply]
  have hpoinc : ‖h1ZeroVal (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) u‖ ^ 2 ≤
      ∑ i : Fin (n + 1), ‖h1ZeroGrad (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) i u‖ ^ 2 := by
    have h0 := poincare_boxH1Zero (fun _ : Fin (n + 1) ↦ (0 : ℝ)) (fun _ : Fin (n + 1) ↦ (1 : ℝ))
      (fun _ ↦ zero_lt_one) 0 u
    rw [sub_zero, one_mul] at h0
    have hsq : ‖h1ZeroVal (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) u‖ ^ 2 ≤
        ‖h1ZeroGrad (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) 0 u‖ ^ 2 := by
      nlinarith [norm_nonneg (h1ZeroVal (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) u),
        norm_nonneg (h1ZeroGrad (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) 0 u), h0]
    exact hsq.trans (Finset.single_le_sum (f := fun i : Fin (n + 1) ↦
      ‖h1ZeroGrad (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) i u‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin (n + 1))))
  have hnorm_le : ‖u‖ ^ 2 ≤
      (1 + (n + 1 : ℝ)) * ∑ i : Fin (n + 1),
        ‖h1ZeroGrad (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) i u‖ ^ 2 := by
    rw [boxH1Zero_norm_sq]
    have hnn : 0 ≤ (n + 1 : ℝ) * ∑ i : Fin (n + 1),
        ‖h1ZeroGrad (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) i u‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    nlinarith
  have hgrad_lb : c_g * ∑ i : Fin (n + 1),
        ‖h1ZeroGrad (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) i u‖ ^ 2 ≤
      ∑ i : Fin (n + 1), (κ i / ℓ i ^ 2) *
        ⟪h1ZeroGrad (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) i u,
          h1ZeroGrad (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) i u⟫_ℝ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)
  have hc0_nn : 0 ≤ c₀ * ⟪h1ZeroVal (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) u,
      h1ZeroVal (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) u⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]; positivity
  calc c * ‖u‖ * ‖u‖
      = (∏ k : Fin (n + 1), ℓ k) * ((c_g / (1 + (n + 1 : ℝ))) * ‖u‖ ^ 2) := by
          dsimp [c]; ring
    _ ≤ (∏ k : Fin (n + 1), ℓ k) * (c_g * ∑ i : Fin (n + 1),
          ‖h1ZeroGrad (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) i u‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hjac_pos.le
          have h1 := mul_le_mul_of_nonneg_left hnorm_le (div_nonneg hc_g.le (by positivity :
            (0 : ℝ) ≤ 1 + (n + 1 : ℝ)))
          have hcancel : c_g / (1 + (n + 1 : ℝ)) * (1 + (n + 1 : ℝ)) = c_g :=
            div_mul_cancel₀ c_g (by positivity)
          rw [← mul_assoc, hcancel] at h1
          exact h1
    _ ≤ (∏ k : Fin (n + 1), ℓ k) *
          ((∑ i : Fin (n + 1), (κ i / ℓ i ^ 2) *
              ⟪h1ZeroGrad (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) i u,
                h1ZeroGrad (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) i u⟫_ℝ) +
            c₀ * ⟪h1ZeroVal (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) u,
              h1ZeroVal (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) u⟫_ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) hjac_pos.le

private def absBoxForm {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (val : V →L[ℝ] W) (grad : Fin (n + 1) → V →L[ℝ] W)
    (κ : Fin (n + 1) → ℝ) (c₀ : ℝ) (ℓ : Fin (n + 1) → ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  (∏ k : Fin (n + 1), ℓ k) •
    ((∑ i : Fin (n + 1), (κ i / ℓ i ^ 2) • innerPullback (grad i)) + c₀ • innerPullback val)

private lemma absBoxForm_apply {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (val : V →L[ℝ] W) (grad : Fin (n + 1) → V →L[ℝ] W)
    (κ : Fin (n + 1) → ℝ) (c₀ : ℝ) (ℓ : Fin (n + 1) → ℝ) (u v : V) :
    absBoxForm val grad κ c₀ ℓ u v =
      (∏ k : Fin (n + 1), ℓ k) *
        ((∑ i : Fin (n + 1), (κ i / ℓ i ^ 2) * ⟪grad i u, grad i v⟫_ℝ) +
          c₀ * ⟪val u, val v⟫_ℝ) := by
  change (∏ k : Fin (n + 1), ℓ k) *
      ((∑ i : Fin (n + 1), (κ i / ℓ i ^ 2) • innerPullback (grad i)) u v +
        c₀ * ⟪val u, val v⟫_ℝ) = _
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, innerPullback,
    LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk]

private theorem exists_optimal_absBoxForm {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (val : V →L[ℝ] W) (grad : Fin (n + 1) → V →L[ℝ] W)
    (κ : Fin (n + 1) → ℝ) {c₀ ℓ_min ℓ_max : ℝ}
    (hmin : 0 < ℓ_min) (hle : ℓ_min ≤ ℓ_max)
    (hco : ∀ ℓ, IsCoercive (absBoxForm val grad κ c₀ (clampLen ℓ_min ℓ_max ℓ)))
    (l0 : StrongDual ℝ V) (zd : W) (volPen : ℝ) :
    let aClamped := fun ℓ ↦ absBoxForm val grad κ c₀ (clampLen ℓ_min ℓ_max ℓ)
    let L : (Fin (n + 1) → ℝ) → StrongDual ℝ V := fun ℓ ↦ (∏ k : Fin (n + 1), ℓ k) • l0
    let J : (Fin (n + 1) → ℝ) → ℝ := fun ℓ ↦
      (1 / 2 : ℝ) * (∏ k : Fin (n + 1), ℓ k) * ‖val (paramState aClamped hco L ℓ) - zd‖ ^ 2 +
      volPen * (∏ k : Fin (n + 1), ℓ k)
    ∃ ℓStar ∈ boxShapeSet ℓ_min ℓ_max, IsMinOn J (boxShapeSet ℓ_min ℓ_max) ℓStar := by
  intro aClamped L J
  have hcomp := isCompact_boxShapeSet (n := n) ℓ_min ℓ_max
  have hne : (boxShapeSet (n := n) ℓ_min ℓ_max).Nonempty :=
    ⟨fun _ ↦ ℓ_min, fun _ ↦ ⟨le_rfl, hle⟩⟩
  have hcl_cont : Continuous (clampLen (n := n) ℓ_min ℓ_max) :=
    continuous_pi fun j ↦ continuous_const.max (continuous_const.min (continuous_apply j))
  have ha_cont : ∀ θ ∈ boxShapeSet ℓ_min ℓ_max,
      Tendsto (fun φ ↦ ‖aClamped φ - aClamped θ‖) (𝓝[boxShapeSet ℓ_min ℓ_max] θ) (𝓝 0) := by
    intro θ _
    let jfun : (Fin (n + 1) → ℝ) → ℝ := fun ℓ ↦ ∏ k : Fin (n + 1), clampLen ℓ_min ℓ_max ℓ k
    let cfun : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ :=
      fun i ℓ ↦ κ i / clampLen ℓ_min ℓ_max ℓ i ^ 2
    have hj_c : Continuous jfun :=
      continuous_finsetProd _ fun k _ ↦ (continuous_apply k).comp hcl_cont
    have hc_c : ∀ i, Continuous (cfun i) := fun i ↦
      continuous_const.div (((continuous_apply i).comp hcl_cont).pow 2)
        fun ℓ ↦ pow_ne_zero 2 (hmin.trans_le (le_max_left _ _)).ne'
    let bound : (Fin (n + 1) → ℝ) → ℝ := fun φ ↦
      |jfun φ - jfun θ| *
          (∑ i : Fin (n + 1), |cfun i θ| * ‖innerPullback (grad i)‖ +
            |c₀| * ‖innerPullback val‖) +
        |jfun φ| * ∑ i : Fin (n + 1), |cfun i φ - cfun i θ| * ‖innerPullback (grad i)‖
    have hbd_le : ∀ φ, ‖aClamped φ - aClamped θ‖ ≤ bound φ := fun φ ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by dsimp [bound]; positivity) fun u ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by dsimp [bound]; positivity) fun v ↦ ?_
      have hdiff_eq : (aClamped φ - aClamped θ) u v =
          (jfun φ - jfun θ) *
            ((∑ i : Fin (n + 1), cfun i θ * ⟪grad i u, grad i v⟫_ℝ) + c₀ * ⟪val u, val v⟫_ℝ) +
          jfun φ * ∑ i : Fin (n + 1), (cfun i φ - cfun i θ) * ⟪grad i u, grad i v⟫_ℝ := by
        change aClamped φ u v - aClamped θ u v = _
        dsimp only [aClamped, jfun, cfun]
        rw [absBoxForm_apply, absBoxForm_apply]
        have hsum_sub :
            ∑ i : Fin (n + 1), κ i / clampLen ℓ_min ℓ_max φ i ^ 2 * ⟪grad i u, grad i v⟫_ℝ -
            ∑ i : Fin (n + 1), κ i / clampLen ℓ_min ℓ_max θ i ^ 2 * ⟪grad i u, grad i v⟫_ℝ =
            ∑ i : Fin (n + 1), (κ i / clampLen ℓ_min ℓ_max φ i ^ 2 -
              κ i / clampLen ℓ_min ℓ_max θ i ^ 2) * ⟪grad i u, grad i v⟫_ℝ := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        linear_combination (∏ k : Fin (n + 1), clampLen ℓ_min ℓ_max φ k) * hsum_sub
      rw [hdiff_eq]
      have hip_le : ∀ T : V →L[ℝ] W, |⟪T u, T v⟫_ℝ| ≤ ‖innerPullback T‖ * ‖u‖ * ‖v‖ := fun T ↦ by
        have h1 := ((innerPullback T) u).le_opNorm v
        have h2 := (innerPullback T).le_opNorm u
        have he : (innerPullback T) u v = ⟪T u, T v⟫_ℝ := rfl
        rw [he, Real.norm_eq_abs] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))
      have ht1 : |∑ i : Fin (n + 1), cfun i θ * ⟪grad i u, grad i v⟫_ℝ + c₀ * ⟪val u, val v⟫_ℝ| ≤
          (∑ i : Fin (n + 1), |cfun i θ| * ‖innerPullback (grad i)‖ +
            |c₀| * ‖innerPullback val‖) * (‖u‖ * ‖v‖) := by
        calc _ ≤ |∑ i : Fin (n + 1), cfun i θ * ⟪grad i u, grad i v⟫_ℝ| +
              |c₀ * ⟪val u, val v⟫_ℝ| := abs_add_le _ _
          _ ≤ (∑ i : Fin (n + 1), |cfun i θ| * |⟪grad i u, grad i v⟫_ℝ|) +
              |c₀| * |⟪val u, val v⟫_ℝ| :=
              add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun i _ ↦ by rw [abs_mul])) (by rw [abs_mul])
          _ ≤ (∑ i : Fin (n + 1), |cfun i θ| * (‖innerPullback (grad i)‖ * ‖u‖ * ‖v‖)) +
              |c₀| * (‖innerPullback val‖ * ‖u‖ * ‖v‖) :=
              add_le_add (Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left (hip_le _) (abs_nonneg _))
                (mul_le_mul_of_nonneg_left (hip_le _) (abs_nonneg _))
          _ = _ := by
                rw [add_mul, Finset.sum_mul]
                refine congrArg₂ _ (Finset.sum_congr rfl fun i _ ↦ by ring) (by ring)
      have ht2 : |∑ i : Fin (n + 1), (cfun i φ - cfun i θ) * ⟪grad i u, grad i v⟫_ℝ| ≤
          (∑ i : Fin (n + 1), |cfun i φ - cfun i θ| * ‖innerPullback (grad i)‖) * (‖u‖ * ‖v‖) := by
        calc _ ≤ ∑ i : Fin (n + 1), |cfun i φ - cfun i θ| * |⟪grad i u, grad i v⟫_ℝ| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun i _ ↦ by rw [abs_mul])
          _ ≤ ∑ i : Fin (n + 1), |cfun i φ - cfun i θ| * (‖innerPullback (grad i)‖ * ‖u‖ * ‖v‖) :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hip_le _) (abs_nonneg _)
          _ = _ := by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [Real.norm_eq_abs]
      calc _ ≤ |jfun φ - jfun θ| * |_| + |jfun φ| * |_| := by
              refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
        _ ≤ |jfun φ - jfun θ| * (_ * (‖u‖ * ‖v‖)) + |jfun φ| * (_ * (‖u‖ * ‖v‖)) :=
              add_le_add (mul_le_mul_of_nonneg_left ht1 (abs_nonneg _))
                (mul_le_mul_of_nonneg_left ht2 (abs_nonneg _))
        _ = bound φ * ‖u‖ * ‖v‖ := by dsimp [bound]; ring
    have hbd_lim : Tendsto bound (𝓝 θ) (𝓝 0) := by
      have hc : Continuous bound :=
        ((hj_c.sub continuous_const).abs.mul continuous_const).add
          (hj_c.abs.mul (continuous_finsetSum _ fun i _ ↦
            ((hc_c i).sub continuous_const).abs.mul continuous_const))
      simpa [bound] using hc.tendsto θ
    exact squeeze_zero (fun _ ↦ ContinuousLinearMap.opNorm_nonneg _) hbd_le
      (hbd_lim.mono_left nhdsWithin_le_nhds)
  have hL_cont : ∀ θ ∈ boxShapeSet ℓ_min ℓ_max,
      Tendsto (fun φ ↦ ‖L φ - L θ‖) (𝓝[boxShapeSet ℓ_min ℓ_max] θ) (𝓝 0) := by
    intro θ _
    have hc : Continuous fun φ : Fin (n + 1) → ℝ ↦
        |∏ k : Fin (n + 1), φ k - ∏ k : Fin (n + 1), θ k| * ‖l0‖ :=
      ((continuous_finsetProd _ fun k _ ↦ continuous_apply k).sub continuous_const).abs.mul
        continuous_const
    have hle : ∀ φ, ‖L φ - L θ‖ ≤
        |∏ k : Fin (n + 1), φ k - ∏ k : Fin (n + 1), θ k| * ‖l0‖ := fun φ ↦ by
      have he : L φ - L θ = ((∏ k : Fin (n + 1), φ k) - ∏ k : Fin (n + 1), θ k) • l0 := by
        dsimp only [L]; ext v; simp [sub_mul]
      rw [he, norm_smul, Real.norm_eq_abs]
    have hlim0 : Tendsto (fun φ : Fin (n + 1) → ℝ ↦
        |∏ k : Fin (n + 1), φ k - ∏ k : Fin (n + 1), θ k| * ‖l0‖) (𝓝 θ) (𝓝 0) := by
      simpa using hc.tendsto θ
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hle (hlim0.mono_left nhdsWithin_le_nhds)
  let jFun : (Fin (n + 1) → ℝ) → V → ℝ := fun ℓ u ↦
    (1 / 2 : ℝ) * (∏ k : Fin (n + 1), ℓ k) * ‖val u - zd‖ ^ 2 + volPen * (∏ k : Fin (n + 1), ℓ k)
  have hj_cont : ContinuousOn (fun p : (Fin (n + 1) → ℝ) × V ↦ jFun p.1 p.2)
      (boxShapeSet ℓ_min ℓ_max ×ˢ Set.univ) := by
    refine Continuous.continuousOn ?_
    have hjac : Continuous fun p : (Fin (n + 1) → ℝ) × V ↦ ∏ k : Fin (n + 1), p.1 k :=
      continuous_finsetProd _ fun k _ ↦ (continuous_apply k).comp continuous_fst
    have htrk : Continuous fun p : (Fin (n + 1) → ℝ) × V ↦ ‖val p.2 - zd‖ ^ 2 :=
      ((val.continuous.comp continuous_snd).sub continuous_const).norm.pow 2
    exact ((continuous_const.mul hjac).mul htrk).add (continuous_const.mul hjac)
  exact exists_optimal_paramShape hcomp hne hco ha_cont hL_cont hj_cont

private lemma hasFDerivAt_smul_const_aux {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → ℝ} {f' : StrongDual ℝ E} {x₀ : E}
    (hf : HasFDerivAt f f' x₀) (b : F) :
    HasFDerivAt (fun x ↦ f x • b) (f'.smulRight b) x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hfo := hasFDerivAt_iff_isLittleO_nhds_zero.mp hf
  refine (Asymptotics.IsBigO.of_bound ‖b‖ ?_).trans_isLittleO hfo
  filter_upwards with h
  have he : f (x₀ + h) • b - f x₀ • b - f' h • b = (f (x₀ + h) - f x₀ - f' h) • b := by
    rw [sub_smul, sub_smul]
  change ‖f (x₀ + h) • b - f x₀ • b - f' h • b‖ ≤ ‖b‖ * ‖f (x₀ + h) - f x₀ - f' h‖
  rw [he, norm_smul, Real.norm_eq_abs, mul_comm]

private lemma hasFDerivAt_smul_aux {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → ℝ} {f' : StrongDual ℝ E} {g : E → F} {g' : E →L[ℝ] F} {x₀ : E}
    (hf : HasFDerivAt f f' x₀) (hg : HasFDerivAt g g' x₀) :
    HasFDerivAt (fun x ↦ f x • g x) (f x₀ • g' + f'.smulRight (g x₀)) x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hfo := (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf))
    (show 0 < ε / (3 * (‖g x₀‖ + 1)) by positivity)
  have hgo := (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hg))
    (show 0 < ε / (3 * (|f x₀| + 1)) by positivity)
  have hfo1 := (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf)) one_pos
  have hg_n := norm_sub_tendsto_zero_of_hasFDerivAt hg
  have hadd_t : Tendsto (fun h : E ↦ x₀ + h) (𝓝 0) (𝓝 x₀) := by
    have hc : Continuous (fun h : E ↦ x₀ + h) := continuous_const.add continuous_id
    simpa using hc.tendsto (0 : E)
  have hg_sm : ∀ᶠ h in 𝓝 (0 : E), ‖g (x₀ + h) - g x₀‖ ≤ ε / (3 * (‖f'‖ + 1)) :=
    ((hg_n.comp hadd_t).eventually (gt_mem_nhds (by positivity))).mono fun _ h ↦ h.le
  filter_upwards [hfo, hgo, hfo1, hg_sm] with h hfh hgh hfh1 hgsh
  have hsplit : f (x₀ + h) • g (x₀ + h) - f x₀ • g x₀ - (f x₀ • g' h + f' h • g x₀) =
      f x₀ • (g (x₀ + h) - g x₀ - g' h) +
      (f (x₀ + h) - f x₀ - f' h) • g x₀ +
      (f (x₀ + h) - f x₀) • (g (x₀ + h) - g x₀) := by
    simp only [smul_sub, sub_smul]; abel
  change ‖f (x₀ + h) • g (x₀ + h) - f x₀ • g x₀ - (f x₀ • g' h + f' h • g x₀)‖ ≤ ε * ‖h‖
  rw [hsplit]
  have ht1 : ‖f x₀ • (g (x₀ + h) - g x₀ - g' h)‖ ≤ (ε / 3) * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |f x₀| * ‖g (x₀ + h) - g x₀ - g' h‖
        ≤ |f x₀| * (ε / (3 * (|f x₀| + 1)) * ‖h‖) :=
          mul_le_mul_of_nonneg_left hgh (abs_nonneg _)
      _ = (ε / 3) * ‖h‖ * (|f x₀| / (|f x₀| + 1)) := by field_simp
      _ ≤ (ε / 3) * ‖h‖ * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ = (ε / 3) * ‖h‖ := mul_one _
  have ht2 : ‖(f (x₀ + h) - f x₀ - f' h) • g x₀‖ ≤ (ε / 3) * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |f (x₀ + h) - f x₀ - f' h| * ‖g x₀‖
        ≤ (ε / (3 * (‖g x₀‖ + 1)) * ‖h‖) * ‖g x₀‖ :=
          mul_le_mul_of_nonneg_right hfh (norm_nonneg _)
      _ = (ε / 3) * ‖h‖ * (‖g x₀‖ / (‖g x₀‖ + 1)) := by field_simp
      _ ≤ (ε / 3) * ‖h‖ * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ = (ε / 3) * ‖h‖ := mul_one _
  have ht3 : ‖(f (x₀ + h) - f x₀) • (g (x₀ + h) - g x₀)‖ ≤ (ε / 3) * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hf_bd : |f (x₀ + h) - f x₀| ≤ (‖f'‖ + 1) * ‖h‖ := by
      have h1 := norm_le_norm_sub_add (f (x₀ + h) - f x₀) (f' h)
      have h2 := f'.le_opNorm h
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at h1
      rw [Real.norm_eq_abs] at hfh1 h2
      rw [one_mul] at hfh1
      linarith
    calc |f (x₀ + h) - f x₀| * ‖g (x₀ + h) - g x₀‖
        ≤ ((‖f'‖ + 1) * ‖h‖) * (ε / (3 * (‖f'‖ + 1))) :=
          mul_le_mul hf_bd hgsh (norm_nonneg _) (by positivity)
      _ = (ε / 3) * ‖h‖ := by field_simp
  calc ‖f x₀ • (g (x₀ + h) - g x₀ - g' h) +
          (f (x₀ + h) - f x₀ - f' h) • g x₀ +
          (f (x₀ + h) - f x₀) • (g (x₀ + h) - g x₀)‖
      ≤ ‖f x₀ • (g (x₀ + h) - g x₀ - g' h) + (f (x₀ + h) - f x₀ - f' h) • g x₀‖ +
          ‖(f (x₀ + h) - f x₀) • (g (x₀ + h) - g x₀)‖ := norm_add_le _ _
    _ ≤ ‖f x₀ • (g (x₀ + h) - g x₀ - g' h)‖ + ‖(f (x₀ + h) - f x₀ - f' h) • g x₀‖ +
          ‖(f (x₀ + h) - f x₀) • (g (x₀ + h) - g x₀)‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ε * ‖h‖ := by linarith

private lemma hasFDerivAt_add_aux {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {f' g' : E →L[ℝ] F} {x₀ : E}
    (hf : HasFDerivAt f f' x₀) (hg : HasFDerivAt g g' x₀) :
    HasFDerivAt (fun x ↦ f x + g x) (f' + g') x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h1 := hasFDerivAt_iff_isLittleO_nhds_zero.mp hf
  have h2 := hasFDerivAt_iff_isLittleO_nhds_zero.mp hg
  refine (h1.add h2).congr_left fun h ↦ ?_
  rw [_root_.add_apply]; abel

private lemma hasFDerivAt_add_const_aux {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E →L[ℝ] F} {x₀ : E}
    (hf : HasFDerivAt f f' x₀) (c : F) :
    HasFDerivAt (fun x ↦ f x + c) f' x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h1 := hasFDerivAt_iff_isLittleO_nhds_zero.mp hf
  refine h1.congr_left fun h ↦ ?_
  abel

private lemma norm_sum_smul_add_smul_le {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : ι → ℝ) (b : ι → F) (t : ℝ) (c : F) :
    ‖(∑ i : ι, s i • b i) + t • c‖ ≤ (∑ i : ι, |s i| * ‖b i‖) + |t| * ‖c‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_smul, Real.norm_eq_abs]))
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]

private theorem hasFDerivAt_absBoxForm {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (val : V →L[ℝ] W) (grad : Fin (n + 1) → V →L[ℝ] W)
    (κ : Fin (n + 1) → ℝ) {c₀ ℓ_min ℓ_max : ℝ}
    (hmin : 0 < ℓ_min)
    (hco : ∀ ℓ, IsCoercive (absBoxForm val grad κ c₀ (clampLen ℓ_min ℓ_max ℓ)))
    (l0 : StrongDual ℝ V)
    {ℓ₀ : Fin (n + 1) → ℝ} (hℓ₀ : ∀ j, ℓ₀ j ∈ Ioo ℓ_min ℓ_max) :
    let aClamped := fun ℓ ↦ absBoxForm val grad κ c₀ (clampLen ℓ_min ℓ_max ℓ)
    let L : (Fin (n + 1) → ℝ) → StrongDual ℝ V := fun ℓ ↦ (∏ k : Fin (n + 1), ℓ k) • l0
    DifferentiableAt ℝ (paramState aClamped hco L) ℓ₀ := by
  intro aClamped L
  have hev : ∀ᶠ ℓ in 𝓝 ℓ₀, clampLen ℓ_min ℓ_max ℓ = ℓ := by
    have hmem : {ℓ : Fin (n + 1) → ℝ | ∀ j, ℓ j ∈ Ioo ℓ_min ℓ_max} ∈ 𝓝 ℓ₀ := by
      have heq : {ℓ : Fin (n + 1) → ℝ | ∀ j, ℓ j ∈ Ioo ℓ_min ℓ_max} =
          ⋂ j : Fin (n + 1), (fun ℓ : Fin (n + 1) → ℝ ↦ ℓ j) ⁻¹' Ioo ℓ_min ℓ_max := by
        ext ℓ; simp
      rw [heq]
      exact Filter.iInter_mem.mpr fun j ↦
        (isOpen_Ioo.preimage (continuous_apply j)).mem_nhds (hℓ₀ j)
    filter_upwards [hmem] with ℓ hℓ
    funext j
    dsimp [clampLen]
    rw [min_eq_right (hℓ j).2.le, max_eq_right (hℓ j).1.le]
  have hjac_ex : ∃ Djac : StrongDual ℝ (Fin (n + 1) → ℝ),
      HasFDerivAt (fun ℓ : Fin (n + 1) → ℝ ↦ ∏ k : Fin (n + 1), ℓ k) Djac ℓ₀ := by
    have hprod : ∀ s : Finset (Fin (n + 1)), ∃ Ds : StrongDual ℝ (Fin (n + 1) → ℝ),
        HasFDerivAt (fun ℓ : Fin (n + 1) → ℝ ↦ ∏ k ∈ s, ℓ k) Ds ℓ₀ := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => exact ⟨0, by simpa using hasFDerivAt_const (1 : ℝ) ℓ₀⟩
      | cons a s ha ih =>
        obtain ⟨Ds, hDs⟩ := ih
        have h1 : HasFDerivAt (fun ℓ : Fin (n + 1) → ℝ ↦ ℓ a)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) a) ℓ₀ :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) a).hasFDerivAt
        have heq : (fun ℓ : Fin (n + 1) → ℝ ↦ ∏ k ∈ Finset.cons a s ha, ℓ k) =
            fun ℓ ↦ ℓ a * ∏ k ∈ s, ℓ k := funext fun ℓ ↦ Finset.prod_cons ha
        exact ⟨_, by rw [heq]; exact h1.mul hDs⟩
    exact hprod Finset.univ
  obtain ⟨Djac, hjac_fd⟩ := hjac_ex
  let bGrad : Fin (n + 1) → V →L[ℝ] V →L[ℝ] ℝ := fun i ↦ innerPullback (grad i)
  let bVal : V →L[ℝ] V →L[ℝ] ℝ := innerPullback val
  let fScalar : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun i ℓ ↦
    (∏ k : Fin (n + 1), ℓ k) * (κ i / ℓ i ^ 2)
  let fVal : (Fin (n + 1) → ℝ) → ℝ := fun ℓ ↦ (∏ k : Fin (n + 1), ℓ k) * c₀
  have hterm : ∀ i : Fin (n + 1), ∃ d : StrongDual ℝ (Fin (n + 1) → ℝ),
      HasFDerivAt (fScalar i) d ℓ₀ := fun i ↦ by
    have hne : ℓ₀ i ≠ 0 := (hmin.trans (hℓ₀ i).1).ne'
    have hp : HasDerivAt (fun x : ℝ ↦ κ i / x ^ 2) (-2 * κ i / ℓ₀ i ^ 3) (ℓ₀ i) := by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ℓ₀ i) (ℓ₀ i) := by
        have hm := (hasDerivAt_id' (ℓ₀ i)).mul (hasDerivAt_id' (ℓ₀ i))
        exact (hm.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
          change x ^ 2 = x * x; ring)).congr_deriv (by ring)
      exact ((hasDerivAt_const (ℓ₀ i) (κ i)).div hsq (pow_ne_zero 2 hne)).congr_deriv (by
        field_simp; ring)
    have hci := hp.comp_hasFDerivAt ℓ₀
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i).hasFDerivAt
    exact ⟨_, hjac_fd.mul hci⟩
  choose dScal hdScal using hterm
  have hdVal : HasFDerivAt fVal (c₀ • Djac) ℓ₀ :=
    (hjac_fd.mul_const c₀).congr_fderiv (by ext h; simp)
  let a'Lin : (Fin (n + 1) → ℝ) →ₗ[ℝ] (V →L[ℝ] V →L[ℝ] ℝ) :=
    { toFun := fun h ↦ (∑ i : Fin (n + 1), dScal i h • bGrad i) + (c₀ * Djac h) • bVal
      map_add' := fun h₁ h₂ ↦ by
        ext u v
        simp only [map_add, _root_.add_apply, _root_.sum_apply, _root_.smul_apply,
          smul_eq_mul, mul_add, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun r h ↦ by
        ext u v
        simp only [map_smul, _root_.add_apply, _root_.sum_apply, _root_.smul_apply,
          smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ by ring
        · ring }
  let a' : (Fin (n + 1) → ℝ) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ) :=
    { toLinearMap := a'Lin
      cont := @LinearMap.continuous_of_finiteDimensional ℝ _ (Fin (n + 1) → ℝ) _ _ _ _ _
        (V →L[ℝ] V →L[ℝ] ℝ) _ _ ContinuousLinearMap.topologicalSpace _ _ _ _ _ a'Lin }
  have hC_a' : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : Fin (n + 1) → ℝ, ‖a' h‖ ≤ C * ‖h‖ := by
    refine ⟨(∑ i : Fin (n + 1), ‖dScal i‖ * ‖bGrad i‖) + |c₀| * ‖Djac‖ * ‖bVal‖,
      by positivity, fun h ↦ ?_⟩
    have h1 := norm_sum_smul_add_smul_le (fun i ↦ dScal i h) bGrad (c₀ * Djac h) bVal
    have h2 : ∑ i : Fin (n + 1), |dScal i h| * ‖bGrad i‖ ≤
        (∑ i : Fin (n + 1), ‖dScal i‖ * ‖bGrad i‖) * ‖h‖ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hd := (dScal i).le_opNorm h
      rw [Real.norm_eq_abs] at hd
      exact (mul_le_mul_of_nonneg_right hd (norm_nonneg (bGrad i))).trans_eq (by ring)
    have h3 : |c₀ * Djac h| * ‖bVal‖ ≤ |c₀| * ‖Djac‖ * ‖bVal‖ * ‖h‖ := by
      rw [abs_mul]
      have hd := Djac.le_opNorm h
      rw [Real.norm_eq_abs] at hd
      have h4 := mul_le_mul_of_nonneg_left hd (abs_nonneg c₀)
      exact (mul_le_mul_of_nonneg_right h4 (norm_nonneg bVal)).trans_eq (by ring)
    change ‖(∑ i : Fin (n + 1), dScal i h • bGrad i) + (c₀ * Djac h) • bVal‖ ≤ _
    linarith
  have ha_li : (fun h : Fin (n + 1) → ℝ ↦ aClamped (ℓ₀ + h) - aClamped ℓ₀ - a' h) =o[𝓝 0]
      (fun h : Fin (n + 1) → ℝ ↦ h) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    let M : ℝ := (∑ i : Fin (n + 1), ‖bGrad i‖) + ‖bVal‖ + 1
    have hM_pos : 0 < M := by positivity
    have hsc_o : ∀ i : Fin (n + 1), ∀ᶠ h in 𝓝 (0 : Fin (n + 1) → ℝ),
        |fScalar i (ℓ₀ + h) - fScalar i ℓ₀ - dScal i h| ≤ (ε / M) * ‖h‖ := fun i ↦
      (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp (hdScal i)))
        (div_pos hε hM_pos)
    have hval_o : ∀ᶠ h in 𝓝 (0 : Fin (n + 1) → ℝ),
        |fVal (ℓ₀ + h) - fVal ℓ₀ - c₀ * Djac h| ≤ (ε / M) * ‖h‖ := by
      have ho := (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hdVal))
        (div_pos hε hM_pos)
      filter_upwards [ho] with h hh
      simpa [Real.norm_eq_abs, _root_.smul_apply, smul_eq_mul] using hh
    have hadd_t : Tendsto (fun h : Fin (n + 1) → ℝ ↦ ℓ₀ + h) (𝓝 0) (𝓝 ℓ₀) := by
      have hc : Continuous (fun h : Fin (n + 1) → ℝ ↦ ℓ₀ + h) := continuous_const.add continuous_id
      simpa using hc.tendsto 0
    have hadd_ev : ∀ᶠ h in 𝓝 (0 : Fin (n + 1) → ℝ), clampLen ℓ_min ℓ_max (ℓ₀ + h) = ℓ₀ + h :=
      hadd_t.eventually hev
    have hall : ∀ᶠ h in 𝓝 (0 : Fin (n + 1) → ℝ),
        ∀ i : Fin (n + 1), |fScalar i (ℓ₀ + h) - fScalar i ℓ₀ - dScal i h| ≤ (ε / M) * ‖h‖ :=
      Filter.eventually_all.mpr hsc_o
    filter_upwards [hall, hval_o, hadd_ev] with h hh hhv hcl
    have hform_eq : ∀ ℓ : Fin (n + 1) → ℝ, absBoxForm val grad κ c₀ ℓ =
        (∑ i : Fin (n + 1), fScalar i ℓ • bGrad i) + fVal ℓ • bVal := fun ℓ ↦ by
      ext u v
      rw [absBoxForm_apply, mul_add, Finset.mul_sum]
      simp [fScalar, fVal, bGrad, bVal, innerPullback, _root_.add_apply, _root_.sum_apply,
        _root_.smul_apply, smul_eq_mul, mul_assoc]
    have hdiff_eq : aClamped (ℓ₀ + h) - aClamped ℓ₀ - a' h =
        (∑ i : Fin (n + 1), (fScalar i (ℓ₀ + h) - fScalar i ℓ₀ - dScal i h) • bGrad i) +
        (fVal (ℓ₀ + h) - fVal ℓ₀ - c₀ * Djac h) • bVal := by
      dsimp only [aClamped, a', a'Lin]
      rw [hcl, hev.self_of_nhds, hform_eq (ℓ₀ + h), hform_eq ℓ₀]
      ext u v
      simp only [_root_.sub_apply, _root_.add_apply, _root_.sum_apply, _root_.smul_apply,
        smul_eq_mul, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        sub_mul, Finset.sum_sub_distrib]
      ring
    rw [hdiff_eq]
    have htri := norm_sum_smul_add_smul_le
      (fun i ↦ fScalar i (ℓ₀ + h) - fScalar i ℓ₀ - dScal i h) bGrad
      (fVal (ℓ₀ + h) - fVal ℓ₀ - c₀ * Djac h) bVal
    have hsum_le : (∑ i : Fin (n + 1),
          |fScalar i (ℓ₀ + h) - fScalar i ℓ₀ - dScal i h| * ‖bGrad i‖) +
        |fVal (ℓ₀ + h) - fVal ℓ₀ - c₀ * Djac h| * ‖bVal‖ ≤
        ((∑ i : Fin (n + 1), ‖bGrad i‖) + ‖bVal‖) * ((ε / M) * ‖h‖) := by
      rw [add_mul, Finset.sum_mul]
      refine add_le_add
        (Finset.sum_le_sum fun i _ ↦ by
          have := mul_le_mul_of_nonneg_right (hh i) (norm_nonneg (bGrad i))
          linarith)
        (by
          have := mul_le_mul_of_nonneg_right hhv (norm_nonneg bVal)
          linarith)
    have hfrac : (∑ i : Fin (n + 1), ‖bGrad i‖) + ‖bVal‖ ≤ M := by dsimp [M]; linarith
    calc _ ≤ ((∑ i : Fin (n + 1), ‖bGrad i‖) + ‖bVal‖) * ((ε / M) * ‖h‖) := htri.trans hsum_le
      _ ≤ M * ((ε / M) * ‖h‖) := mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = ε * ‖h‖ := by field_simp [hM_pos.ne']
  have hL_fd := hjac_fd.smul_const l0
  exact (hasFDerivAt_paramState hco ha_li hL_fd hC_a').differentiableAt

/-- **Existence of an optimal `(n + 1)`-dimensional moving-box domain shape** for the
volume-penalized weak `H¹₀` tracking problem on `Ω(ℓ) = ∏_j (0, ℓ_j)` with
`ℓ_min ≤ ℓ_j ≤ ℓ_max`. -/
@[main_result, folklore]
theorem exists_optimal_boxShape (κ : Fin (n + 1) → ℝ) {c₀ ℓ_min ℓ_max : ℝ}
    (hκ : ∀ i, 0 < κ i) (hc₀ : 0 ≤ c₀) (hmin : 0 < ℓ_min) (hle : ℓ_min ≤ ℓ_max)
    (f₀ zd : Lp ℝ 2 (boxMeasure (fun _ : Fin (n + 1) ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))))
    (volPen : ℝ) :
    let aClamped : (Fin (n + 1) → ℝ) → RefH1Zero n →L[ℝ] RefH1Zero n →L[ℝ] ℝ :=
      fun ℓ ↦ boxPulledBackForm κ c₀ (clampLen ℓ_min ℓ_max ℓ)
    have hco : ∀ ℓ, IsCoercive (aClamped ℓ) := fun _ ↦
      boxPulledBackForm_isCoercive κ hκ hc₀ hmin fun _ ↦
        ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩
    let L : (Fin (n + 1) → ℝ) → StrongDual ℝ (RefH1Zero n) :=
      fun ℓ ↦ (∏ k : Fin (n + 1), ℓ k) •
        h1ZeroL2Dual (fun _ ↦ 0) (fun _ ↦ 1) f₀
    let J : (Fin (n + 1) → ℝ) → ℝ := fun ℓ ↦
      let u := paramState aClamped hco L ℓ
      let jac := ∏ k : Fin (n + 1), ℓ k
      (1 / 2 : ℝ) * jac * ‖h1ZeroVal (fun _ ↦ 0) (fun _ ↦ 1) u - zd‖ ^ 2 + volPen * jac
    ∃ ℓStar ∈ boxShapeSet ℓ_min ℓ_max, IsMinOn J (boxShapeSet ℓ_min ℓ_max) ℓStar :=
  exists_optimal_absBoxForm (h1ZeroVal (fun _ ↦ 0) (fun _ ↦ 1))
    (fun i ↦ h1ZeroGrad (fun _ ↦ 0) (fun _ ↦ 1) i) κ hmin hle
    (fun _ ↦ boxPulledBackForm_isCoercive κ hκ hc₀ hmin fun _ ↦
      ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩)
    (h1ZeroL2Dual (fun _ ↦ 0) (fun _ ↦ 1) f₀) zd volPen

/-- **Exact Fréchet differentiability of the moving-box pulled-back state** in `RefH1Zero n`
at any interior positive side-length vector `ℓ₀` (`∀ j, 0 < ℓ₀ j`). -/
@[main_result, folklore]
theorem hasFDerivAt_boxPulledBackState (κ : Fin (n + 1) → ℝ) {c₀ ℓ_min ℓ_max : ℝ}
    (hκ : ∀ i, 0 < κ i) (hc₀ : 0 ≤ c₀) (hmin : 0 < ℓ_min)
    (f₀ : Lp ℝ 2 (boxMeasure (fun _ : Fin (n + 1) ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))))
    {ℓ₀ : Fin (n + 1) → ℝ} (hℓ₀ : ∀ j, ℓ₀ j ∈ Ioo ℓ_min ℓ_max) :
    let aClamped : (Fin (n + 1) → ℝ) → RefH1Zero n →L[ℝ] RefH1Zero n →L[ℝ] ℝ :=
      fun ℓ ↦ boxPulledBackForm κ c₀ (clampLen ℓ_min ℓ_max ℓ)
    have hco : ∀ ℓ, IsCoercive (aClamped ℓ) := fun _ ↦
      boxPulledBackForm_isCoercive κ hκ hc₀ hmin fun j ↦
        ⟨le_max_left _ _, max_le ((hℓ₀ j).1.le.trans (hℓ₀ j).2.le) (min_le_left _ _)⟩
    let L : (Fin (n + 1) → ℝ) → StrongDual ℝ (RefH1Zero n) :=
      fun ℓ ↦ (∏ k : Fin (n + 1), ℓ k) •
        h1ZeroL2Dual (fun _ ↦ 0) (fun _ ↦ 1) f₀
    DifferentiableAt ℝ (paramState aClamped hco L) ℓ₀ :=
  hasFDerivAt_absBoxForm (h1ZeroVal (fun _ ↦ 0) (fun _ ↦ 1))
    (fun i ↦ h1ZeroGrad (fun _ ↦ 0) (fun _ ↦ 1) i) κ hmin
    (fun _ ↦ boxPulledBackForm_isCoercive κ hκ hc₀ hmin fun j ↦
      ⟨le_max_left _ _, max_le ((hℓ₀ j).1.le.trans (hℓ₀ j).2.le) (min_le_left _ _)⟩)
    (h1ZeroL2Dual (fun _ ↦ 0) (fun _ ↦ 1) f₀) hℓ₀

end MultidimBoxShape

end OptimizationDynamics.OptimalControl.ShapeSobolev
