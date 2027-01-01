/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Systems.CLFAndBrockett
public import OptimizationDynamics.Foundations.Analysis.ODE.Nagumo
public import OptimizationDynamics.OptimalControl.ConstrainedViability
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import OptimizationDynamics.Meta.Provenance

/-!
# Ames Control Barrier Functions and CLF–CBF–QP Safety Filters

1. **Extended class-`𝒦` functions (`IsExtendedClassK`)** and **control barrier function**
   predicate (`ControlAffineSystem.IsCBF`) for zero-superlevel safe sets `C = {x | 0 ≤ h x}`.
2. **`cbf_forward_invariance`**: Nagumo-type forward invariance of `C = {x | 0 ≤ h x}` along
   any differentiable trajectory satisfying `d/dt h(x(t)) + α(h(x(t))) ≥ 0` for any `α` with
   `α r ≤ 0` for `r ≤ 0` (no Lipschitz assumption on `α` required), proved via
   `ODE.le_of_lower_dini_nonpos`.
3. **`cbf_exponential_lower_bound`**: exact exponential lower bound
   `h(x(t)) ≥ exp(-κ (t - t₀)) * h(x(t₀))` for linear class-`𝒦` `α(r) = κ * r`.
4. **`cbfQPSafetyFilter`**: exact closed-form Hilbert-space CBF–QP safety filter
   `u*(x) = u_ref(x) + (max 0 (-ψ(x)) / ‖b(x)‖²) • b(x)` with global optimality, uniqueness,
   minimal intervention, and continuity on `{x | b(x) ≠ 0}`.
5. **`clf_cbf_qp_existsUnique`**: safety-prioritizing relaxed CLF–CBF–QP on `WithLp 2 (U × ℝ)`
   via Hilbert projection onto the closed convex intersection of the CBF and relaxed CLF
   half-spaces.
6. **`cbf_invariance_via_constrained_viability`**: bridge to
   `OptimalControl.state_constrained_control_invariance_barrier` for nonsmooth locally Lipschitz
   barriers on arbitrary real Banach spaces.

## References
* `[clarke1998]`, `[khalil2002]`, `[sontag1998]`
* Missing keys for integrator (not yet in `docs/references.bib`): `ames2017`, `ames2019`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace OptimizationDynamics.Systems

/-! ### Part 1: Extended class-`𝒦` functions and CBF forward invariance -/

section ExtendedClassK

/-- An extended class-`𝒦` function `α : ℝ → ℝ`: continuous, strictly increasing, with `α 0 = 0`. -/
structure IsExtendedClassK (α : ℝ → ℝ) : Prop where
  /-- Continuity on all of `ℝ`. -/
  continuous : Continuous α
  /-- Strict monotonicity on all of `ℝ`. -/
  strictMono : StrictMono α
  /-- Zero at the origin. -/
  map_zero : α 0 = 0

theorem IsExtendedClassK.nonpos_of_nonpos {α : ℝ → ℝ} (hα : IsExtendedClassK α)
    {r : ℝ} (hr : r ≤ 0) : α r ≤ 0 := by
  rw [← hα.map_zero]
  exact hα.strictMono.monotone hr

theorem IsExtendedClassK.nonneg_of_nonneg {α : ℝ → ℝ} (hα : IsExtendedClassK α)
    {r : ℝ} (hr : 0 ≤ r) : 0 ≤ α r := by
  rw [← hα.map_zero]
  exact hα.strictMono.monotone hr

end ExtendedClassK

section CBFInvariance

/-- **Ames Control Barrier Function forward invariance.**
Let `h : H → ℝ` define the zero-superlevel safe set `C = {x | 0 ≤ h x}`, and let `α : ℝ → ℝ`
satisfy `α r ≤ 0` for all `r ≤ 0` (in particular, any `IsExtendedClassK α`, without requiring
Lipschitz continuity). If `x : ℝ → H` starts in `C` (`0 ≤ h (x t₀)`) and satisfies
`0 ≤ (h ∘ x)'(t) + α (h (x t))` on `[t₀, T]`, then `x t ∈ C` for all `t ∈ [t₀, T]`. -/
@[main_result, folklore]
theorem cbf_forward_invariance
    {H : Type*} {h : H → ℝ} {α : ℝ → ℝ}
    (hα_nonpos : ∀ r ≤ 0, α r ≤ 0)
    {x : ℝ → H} {d : ℝ → ℝ} {t₀ T : ℝ} (_ht : t₀ ≤ T) (hx0 : 0 ≤ h (x t₀))
    (hd : ∀ t ∈ Icc t₀ T, HasDerivAt (fun s ↦ h (x s)) (d t) t)
    (hcbf : ∀ t ∈ Icc t₀ T, 0 ≤ d t + α (h (x t))) :
    ∀ t ∈ Icc t₀ T, 0 ≤ h (x t) := by
  let g : ℝ → ℝ := fun s ↦ max 0 (-h (x (t₀ + s)))
  have hg_cont : ContinuousOn g (Icc 0 (T - t₀)) := by
    have hcomp : ContinuousOn (fun s ↦ -h (x (t₀ + s))) (Icc 0 (T - t₀)) := by
      intro s hs
      have hmem : t₀ + s ∈ Icc t₀ T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hhd := (hd (t₀ + s) hmem).comp s ((hasDerivAt_id s).const_add t₀)
      exact hhd.neg.continuousAt.continuousWithinAt
    exact continuousOn_const.sup hcomp
  have hg_dini : ∀ s ∈ Ico 0 (T - t₀), ∀ ε > 0, ∀ δ > 0,
      ∃ r ∈ Ioo 0 δ, g (s + r) ≤ g s + ε * r := by
    intro s hs ε hε δ hδ
    have hmem : t₀ + s ∈ Icc t₀ T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hhd : HasDerivAt (fun u ↦ -h (x (t₀ + u))) (-d (t₀ + s)) s := by
      have h1 := (hd (t₀ + s) hmem).comp s ((hasDerivAt_id s).const_add t₀)
      convert h1.neg using 1
      · rfl
      · ring
    by_cases hpos : 0 < h (x (t₀ + s))
    · have hcont := ((hd (t₀ + s) hmem).comp s ((hasDerivAt_id s).const_add t₀)).continuousAt
      have hev : ∀ᶠ u in 𝓝 s, 0 < h (x (t₀ + u)) :=
        hcont.eventually (lt_mem_nhds hpos)
      obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp hev
      let r : ℝ := min (δ / 2) (η / 2)
      have hr_pos : 0 < r := lt_min (half_pos hδ) (half_pos hη_pos)
      have hr_lt : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
      have hdist : dist (s + r) s < η := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr_pos]
        exact (min_le_right _ _).trans_lt (half_lt_self hη_pos)
      have hpos' : 0 < h (x (t₀ + (s + r))) := hη hdist
      refine ⟨r, ⟨hr_pos, hr_lt⟩, ?_⟩
      simp only [g, max_eq_left (neg_nonpos.mpr hpos'.le), max_eq_left (neg_nonpos.mpr hpos.le)]
      linarith [mul_pos hε hr_pos]
    · push Not at hpos
      have hd_nn : 0 ≤ d (t₀ + s) := by linarith [hcbf (t₀ + s) hmem, hα_nonpos _ hpos]
      have hslope : Tendsto (fun r : ℝ ↦ r⁻¹ * (-h (x (t₀ + (s + r))) - -h (x (t₀ + s))))
          (𝓝[>] 0) (𝓝 (-d (t₀ + s))) := by
        have hcomp : HasDerivAt (fun r : ℝ ↦ -h (x (t₀ + (s + r)))) (-d (t₀ + s)) 0 := by
          have hlin : HasDerivAt (fun r : ℝ ↦ s + r) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add s
          have hc := HasDerivAt.comp (0 : ℝ) (show HasDerivAt (fun u ↦ -h (x (t₀ + u)))
            (-d (t₀ + s)) (s + 0) by simpa using hhd) hlin
          simpa [Function.comp_def] using hc
        have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left
          (nhdsWithin_mono 0 (fun _ hr ↦ ne_of_gt hr))
        exact hs.congr fun r ↦ by simp [smul_eq_mul]
      have hev : ∀ᶠ r : ℝ in 𝓝[>] 0,
          r⁻¹ * (-h (x (t₀ + (s + r))) - -h (x (t₀ + s))) < ε :=
        hslope.eventually (gt_mem_nhds (by linarith : -d (t₀ + s) < ε))
      have hev_pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
      have hev_lt : ∀ᶠ r : ℝ in 𝓝[>] 0, r < δ := nhdsWithin_le_nhds (Iio_mem_nhds hδ)
      obtain ⟨r, hr_pos, hr_lt, hsr⟩ := (hev_pos.and (hev_lt.and hev)).exists
      have hle_step : -h (x (t₀ + (s + r))) ≤ -h (x (t₀ + s)) + ε * r := by
        have hmul := mul_lt_mul_of_pos_left hsr hr_pos
        rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at hmul
        linarith
      refine ⟨r, ⟨hr_pos, hr_lt⟩, ?_⟩
      dsimp [g]
      rw [max_eq_right (neg_nonneg.mpr hpos)]
      exact max_le (by linarith [mul_pos hε hr_pos, neg_nonneg.mpr hpos]) hle_step
  have hg_le := ODE.le_of_lower_dini_nonpos hg_cont hg_dini
  intro t ht_mem
  have hs_mem : t - t₀ ∈ Icc 0 (T - t₀) := ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
  have hres := hg_le (t - t₀) hs_mem
  simp only [g, add_zero, add_sub_cancel, max_eq_left (neg_nonpos.mpr hx0)] at hres
  have : -h (x t) ≤ 0 := (le_max_right 0 (-h (x t))).trans hres
  linarith

/-- **Exponential CBF lower bound** for linear extended class-`𝒦` function `α(r) = κ * r`:
if `d/dt h(x(t)) + κ * h(x(t)) ≥ 0` on `[t₀, T]`, then
`h(x(t)) ≥ exp(-κ * (t - t₀)) * h(x(t₀))`. -/
theorem cbf_exponential_lower_bound
    {H : Type*} {h : H → ℝ} {κ : ℝ}
    {x : ℝ → H} {d : ℝ → ℝ} {t₀ T : ℝ}
    (hd : ∀ t ∈ Icc t₀ T, HasDerivAt (fun s ↦ h (x s)) (d t) t)
    (hcbf : ∀ t ∈ Icc t₀ T, 0 ≤ d t + κ * h (x t)) :
    ∀ t ∈ Icc t₀ T, Real.exp (-κ * (t - t₀)) * h (x t₀) ≤ h (x t) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (κ * (s - t₀)) * h (x s)
  have hg_deriv : ∀ s ∈ Icc t₀ T,
      HasDerivAt g (Real.exp (κ * (s - t₀)) * (d s + κ * h (x s))) s := by
    intro s hs
    have hexp : HasDerivAt (fun r ↦ Real.exp (κ * (r - t₀)))
        (Real.exp (κ * (s - t₀)) * κ) s := by
      have hlin : HasDerivAt (fun r ↦ κ * (r - t₀)) κ s := by
        simpa using ((hasDerivAt_id s).sub_const t₀).const_mul κ
      exact hlin.exp
    convert hexp.mul (hd s hs) using 1; ring
  have hg_mono : MonotoneOn g (Icc t₀ T) := by
    have hanti : AntitoneOn (-g) (Icc t₀ T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ T) ?_ ?_ ?_
      · exact fun s hs ↦ (hg_deriv s hs).neg.continuousAt.continuousWithinAt
      · intro s hs
        exact (hg_deriv s (interior_subset hs)).neg.differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hg_deriv s (interior_subset hs)).neg.deriv]
        exact neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le (hcbf s (interior_subset hs)))
    intro a ha b hb hab
    linarith [show -g b ≤ -g a from hanti ha hb hab]
  intro t ht_mem
  have hle : g t₀ ≤ g t := hg_mono ⟨le_rfl, ht_mem.1.trans ht_mem.2⟩ ht_mem ht_mem.1
  simp only [g, sub_self, mul_zero, Real.exp_zero, one_mul] at hle
  have hm := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-κ * (t - t₀))).le
  have hcancel : Real.exp (-κ * (t - t₀)) * Real.exp (κ * (t - t₀)) = 1 := by
    rw [← Real.exp_add]; simp
  calc Real.exp (-κ * (t - t₀)) * h (x t₀)
      ≤ Real.exp (-κ * (t - t₀)) * (Real.exp (κ * (t - t₀)) * h (x t)) := hm
    _ = (Real.exp (-κ * (t - t₀)) * Real.exp (κ * (t - t₀))) * h (x t) := by ring
    _ = h (x t) := by rw [hcancel, one_mul]

/-- **Bridge to `OptimalControl.state_constrained_control_invariance_barrier`:**
for a locally Lipschitz (possibly nonsmooth) barrier `h` on an arbitrary real Banach space `E` and
linear class-`𝒦` rate `κ ≥ 0`, the Clarke barrier inequality on `g = -h` with `m t = κ` implies
forward invariance of the zero-superlevel safe set `{x | 0 ≤ h x}`.
Adapted from [clarke1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite clarke1998 "Clarke barrier invariance bridge for CBFs" (relation := adapted)]
theorem cbf_invariance_via_constrained_viability
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace U]
    (S : OptimalControl.ControlledCaratheodorySystem E U)
    {h : E → ℝ} (hh_loc : LocallyLipschitz h) {κ : ℝ}
    {x₀ : E} (hx₀ : 0 ≤ h x₀) {u : ℝ → U}
    (hu : OptimalControl.IsOpenLoopAdmissible S.admissible S.a S.b u)
    (hcbf : ∀ᵐ t ∂volume.restrict (Icc S.a S.b), ∀ x, h x < 0 →
      VariationalAnalysis.clarkeDirDeriv (fun z ↦ -h z) x (S.f t x (u t)) ≤
        ((κ * (-h x) : ℝ) : EReal)) :
    ∀ t ∈ Icc S.a S.b, 0 ≤ h (S.state x₀ hu t) := by
  have hg_loc : LocallyLipschitz (fun z ↦ -h z) := fun x ↦ by
    obtain ⟨K, s, hs, hlip⟩ := hh_loc x
    refine ⟨K, s, hs, fun y hy z hz ↦ ?_⟩
    simpa [edist_neg_neg] using hlip hy hz
  have hinv := OptimalControl.state_constrained_control_invariance_barrier S hg_loc
    (intervalIntegrable_const (c := κ)) (show -h x₀ ≤ 0 by linarith) hu
    (by
      filter_upwards [hcbf] with t ht x hx
      exact ht x (by linarith))
  intro t ht
  linarith [hinv t ht]

end CBFInvariance

/-! ### Part 2: CBF predicate, closed-form CBF–QP safety filter, and CLF–CBF–QP -/

section CBFQP

variable {H U : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Control Barrier Function (CBF) feasibility condition for a control-affine system `sys` and
admissible control set `U_ad`: at every state `x`, some admissible control achieves
`L_f h(x) + ⟪L_g h(x), u⟫ + α(h(x)) ≥ 0`. -/
def ControlAffineSystem.IsCBF (sys : ControlAffineSystem H U)
    (h : H → ℝ) (gradh : H → H) (α : ℝ → ℝ) (U_ad : Set U) : Prop :=
  ∀ x : H, ∃ u ∈ U_ad, 0 ≤ sys.lieDrift gradh x + ⟪sys.lieControl gradh x, u⟫_ℝ + α (h x)

/-- Residual of the reference control `uRef` in the CBF constraint:
`ψ(x) = L_f h(x) + ⟪L_g h(x), uRef(x)⟫ + α(h(x))`. -/
noncomputable def cbfResidual (sys : ControlAffineSystem H U)
    (h : H → ℝ) (gradh : H → H) (α : ℝ → ℝ) (uRef : H → U) (x : H) : ℝ :=
  sys.lieDrift gradh x + ⟪sys.lieControl gradh x, uRef x⟫_ℝ + α (h x)

open Classical in
/-- **Closed-form Ames CBF–QP safety filter** on arbitrary real Hilbert spaces `H, U`:
minimizes `(1 / 2) * ‖u - uRef x‖²` subject to `L_f h(x) + ⟪L_g h(x), u⟫ + α(h(x)) ≥ 0`. -/
noncomputable def cbfQPSafetyFilter (sys : ControlAffineSystem H U)
    (h : H → ℝ) (gradh : H → H) (α : ℝ → ℝ) (uRef : H → U) (x : H) : U :=
  let b := sys.lieControl gradh x
  if b = 0 then uRef x
  else uRef x + (max 0 (-cbfResidual sys h gradh α uRef x) / ‖b‖ ^ 2) • b

/-- **Exact optimality, uniqueness, minimal intervention, and feasibility of
`cbfQPSafetyFilter`.** -/
@[main_result, folklore]
theorem cbfQPSafetyFilter_isUniqueMinimizer (sys : ControlAffineSystem H U)
    (h : H → ℝ) (gradh : H → H) (α : ℝ → ℝ) (uRef : H → U)
    (x : H) (hb : sys.lieControl gradh x ≠ 0) :
    let uStar := cbfQPSafetyFilter sys h gradh α uRef x
    let feas := {u : U | 0 ≤ sys.lieDrift gradh x + ⟪sys.lieControl gradh x, u⟫_ℝ + α (h x)}
    uStar ∈ feas ∧
    (∀ u ∈ feas, (1 / 2 : ℝ) * ‖uStar - uRef x‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u - uRef x‖ ^ 2) ∧
    (∀ u ∈ feas, ‖u - uRef x‖ = ‖uStar - uRef x‖ → u = uStar) ∧
    (0 ≤ cbfResidual sys h gradh α uRef x → uStar = uRef x) := by
  intro uStar feas
  set b : U := sys.lieControl gradh x
  set ψ : ℝ := cbfResidual sys h gradh α uRef x
  set lam : ℝ := max 0 (-ψ) / ‖b‖ ^ 2
  have hb_pos : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb)
  have huStar_eq : uStar = uRef x + lam • b := by
    simp only [uStar, cbfQPSafetyFilter, ite_eq_right (fun h0 ↦ absurd h0 hb), lam, ψ, b]
  have hlam_nn : 0 ≤ lam := div_nonneg (le_max_left _ _) hb_pos.le
  have hfeas : uStar ∈ feas := by
    change 0 ≤ sys.lieDrift gradh x + ⟪b, uStar⟫_ℝ + α (h x)
    rw [huStar_eq, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hmul : lam * ‖b‖ ^ 2 = max 0 (-ψ) := div_mul_cancel₀ _ hb_pos.ne'
    have hψ_def : ψ = sys.lieDrift gradh x + ⟪b, uRef x⟫_ℝ + α (h x) := rfl
    linarith [le_max_right 0 (-ψ)]
  have hpyth : ∀ u ∈ feas, ‖u - uRef x‖ ^ 2 = ‖uStar - uRef x‖ ^ 2 + ‖u - uStar‖ ^ 2 +
      2 * lam * ⟪b, u - uStar⟫_ℝ := by
    intro u _
    have hsplit : u - uRef x = (uStar - uRef x) + (u - uStar) := by abel
    rw [hsplit, norm_add_sq_real, show uStar - uRef x = lam • b by rw [huStar_eq]; abel,
      inner_smul_left, RCLike.conj_to_real]
    ring
  have hcomp : ∀ u ∈ feas, 0 ≤ lam * ⟪b, u - uStar⟫_ℝ := by
    intro u hu
    by_cases hψ : 0 ≤ ψ
    · have : lam = 0 := by
        dsimp [lam]; rw [max_eq_left (by linarith)]; simp
      simp [this]
    · push Not at hψ
      have hlam_eq : lam * ‖b‖ ^ 2 = -ψ := by
        dsimp [lam]; rw [max_eq_right (by linarith)]; exact div_mul_cancel₀ _ hb_pos.ne'
      have huStar_val : sys.lieDrift gradh x + ⟪b, uStar⟫_ℝ + α (h x) = 0 := by
        rw [huStar_eq, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hlam_eq]
        dsimp [ψ, cbfResidual]; ring
      have hbu_nn : 0 ≤ ⟪b, u - uStar⟫_ℝ := by
        rw [inner_sub_right]
        change 0 ≤ sys.lieDrift gradh x + ⟪b, u⟫_ℝ + α (h x) at hu
        linarith
      exact mul_nonneg hlam_nn hbu_nn
  refine ⟨hfeas, ?_, ?_, ?_⟩
  · intro u hu
    have hp := hpyth u hu
    have hc := hcomp u hu
    nlinarith [sq_nonneg ‖u - uStar‖]
  · intro u hu hnorm
    have hp := hpyth u hu
    have hc := hcomp u hu
    have hnsq : ‖u - uRef x‖ ^ 2 = ‖uStar - uRef x‖ ^ 2 := by rw [hnorm]
    have hsq : ‖u - uStar‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖u - uStar‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u - uStar)]))
  · intro hψ
    rw [huStar_eq]
    have : lam = 0 := by
      dsimp [lam]; rw [max_eq_left (by linarith)]; simp
    simp [this]

/-- Continuity of `cbfQPSafetyFilter` at every point `x` where `L_g h(x) ≠ 0`. -/
theorem cbfQPSafetyFilter_continuousAt (sys : ControlAffineSystem H U)
    (h : H → ℝ) (gradh : H → H) (α : ℝ → ℝ) (uRef : H → U) {x : H}
    (hb_ne : sys.lieControl gradh x ≠ 0)
    (hf : ContinuousAt sys.f x) (hg : ContinuousAt sys.g x)
    (hgrad : ContinuousAt gradh x) (hαh : ContinuousAt (fun z ↦ α (h z)) x)
    (huRef : ContinuousAt uRef x) :
    ContinuousAt (cbfQPSafetyFilter sys h gradh α uRef) x := by
  have hb_cont : ContinuousAt (sys.lieControl gradh) x :=
    (ContinuousLinearMap.adjoint.continuous.continuousAt.comp hg).clm_apply hgrad
  have hψ_cont : ContinuousAt (cbfResidual sys h gradh α uRef) x :=
    ((hgrad.inner hf).add (hb_cont.inner huRef)).add hαh
  have hβ_pos : 0 < ‖sys.lieControl gradh x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb_ne)
  have hlam_cont : ContinuousAt
      (fun z ↦ max 0 (-cbfResidual sys h gradh α uRef z) / ‖sys.lieControl gradh z‖ ^ 2) x :=
    (continuousAt_const.sup hψ_cont.neg).div (hb_cont.norm.pow 2) hβ_pos.ne'
  have hformula : ContinuousAt
      (fun z ↦ uRef z + (max 0 (-cbfResidual sys h gradh α uRef z) /
        ‖sys.lieControl gradh z‖ ^ 2) • sys.lieControl gradh z) x :=
    huRef.add (hlam_cont.smul hb_cont)
  refine hformula.congr ?_
  filter_upwards [hb_cont.eventually_ne hb_ne] with z hz
  simp [cbfQPSafetyFilter, hz]

/-- Weighted rescaling equivalence `(u, δ) ↦ (u, √p * δ)` on `WithLp 2 (U × ℝ)`. -/
private noncomputable def qpScale {p : ℝ} (hp : 0 < p) :
    WithLp 2 (U × ℝ) ≃L[ℝ] WithLp 2 (U × ℝ) where
  toFun z := WithLp.toLp 2 ((WithLp.ofLp z).1, Real.sqrt p * (WithLp.ofLp z).2)
  invFun w := WithLp.toLp 2 ((WithLp.ofLp w).1, (Real.sqrt p)⁻¹ * (WithLp.ofLp w).2)
  left_inv z := congrArg (WithLp.toLp 2) (Prod.ext rfl (by
    simp [(Real.sqrt_pos.mpr hp).ne']))
  right_inv w := congrArg (WithLp.toLp 2) (Prod.ext rfl (by
    simp [(Real.sqrt_pos.mpr hp).ne']))
  map_add' a b := congrArg (WithLp.toLp 2) (Prod.ext rfl (by
    change Real.sqrt p * ((WithLp.ofLp a).2 + (WithLp.ofLp b).2) =
      Real.sqrt p * (WithLp.ofLp a).2 + Real.sqrt p * (WithLp.ofLp b).2
    ring))
  map_smul' r a := congrArg (WithLp.toLp 2) (Prod.ext rfl (by
    change Real.sqrt p * (r * (WithLp.ofLp a).2) = r * (Real.sqrt p * (WithLp.ofLp a).2)
    ring))
  continuous_toFun :=
    (WithLp.prod_continuous_toLp 2 U ℝ).comp
      (((WithLp.prod_continuous_ofLp 2 U ℝ).fst).prodMk
        (continuous_const.mul (WithLp.prod_continuous_ofLp 2 U ℝ).snd))
  continuous_invFun :=
    (WithLp.prod_continuous_toLp 2 U ℝ).comp
      (((WithLp.prod_continuous_ofLp 2 U ℝ).fst).prodMk
        (continuous_const.mul (WithLp.prod_continuous_ofLp 2 U ℝ).snd))

/-- **Relaxed CLF–CBF–QP existence, uniqueness, and guaranteed safety** on the product Hilbert
space `WithLp 2 (U × ℝ)` (minimizing `‖(u - uRef, √p * δ)‖²` subject to the hard CBF safety
constraint `L_f h + ⟪L_g h, u⟫ + α(h) ≥ 0` and the soft CLF stability constraint
`L_f V + ⟪L_g V, u⟫ ≤ -c V + δ`). -/
@[main_result, folklore]
theorem clf_cbf_qp_existsUnique (sys : ControlAffineSystem H U)
    (V h : H → ℝ) (gradV gradh : H → H) (α : ℝ → ℝ) (uRef : H → U)
    {c p : ℝ} (hp : 0 < p) (x : H)
    (hfeas_ne : ∃ u : U, 0 ≤ sys.lieDrift gradh x + ⟪sys.lieControl gradh x, u⟫_ℝ + α (h x)) :
    let F : Set (WithLp 2 (U × ℝ)) :=
      {z | 0 ≤ sys.lieDrift gradh x + ⟪sys.lieControl gradh x, (WithLp.ofLp z).1⟫_ℝ + α (h x) ∧
           sys.lieDrift gradV x + ⟪sys.lieControl gradV x, (WithLp.ofLp z).1⟫_ℝ ≤
             -c * V x + (WithLp.ofLp z).2}
    let cost : WithLp 2 (U × ℝ) → ℝ := fun z ↦
      (1 / 2 : ℝ) * ‖(WithLp.ofLp z).1 - uRef x‖ ^ 2 + (p / 2) * (WithLp.ofLp z).2 ^ 2
    ∃! zStar : WithLp 2 (U × ℝ), zStar ∈ F ∧ ∀ z ∈ F, cost zStar ≤ cost z := by
  intro F cost
  let target : WithLp 2 (U × ℝ) := WithLp.toLp 2 (uRef x, 0)
  let scale : WithLp 2 (U × ℝ) ≃L[ℝ] WithLp 2 (U × ℝ) := qpScale hp
  have hcost_eq : ∀ z : WithLp 2 (U × ℝ),
      cost z = (1 / 2 : ℝ) * ‖scale z - scale target‖ ^ 2 := fun z ↦ by
    have hsq : ‖scale z - scale target‖ ^ 2 =
        ‖(WithLp.ofLp z).1 - uRef x‖ ^ 2 + p * (WithLp.ofLp z).2 ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have h1 : (scale z - scale target).fst = (WithLp.ofLp z).1 - uRef x := rfl
      have h2 : (scale z - scale target).snd = Real.sqrt p * (WithLp.ofLp z).2 := by
        change Real.sqrt p * (WithLp.ofLp z).2 - Real.sqrt p * 0 = Real.sqrt p * (WithLp.ofLp z).2
        ring
      rw [h1, h2, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hp.le]
    rw [hsq]; dsimp [cost]; ring
  let S : Set (WithLp 2 (U × ℝ)) := scale '' F
  have hF_ne : F.Nonempty := by
    obtain ⟨u, hu⟩ := hfeas_ne
    refine ⟨WithLp.toLp 2
      (u, max 0 (sys.lieDrift gradV x + ⟪sys.lieControl gradV x, u⟫_ℝ + c * V x)),
      hu, ?_⟩
    change sys.lieDrift gradV x + ⟪sys.lieControl gradV x, u⟫_ℝ ≤
      -c * V x + max 0 (sys.lieDrift gradV x + ⟪sys.lieControl gradV x, u⟫_ℝ + c * V x)
    linarith [le_max_right 0 (sys.lieDrift gradV x + ⟪sys.lieControl gradV x, u⟫_ℝ + c * V x)]
  have hF_conv : Convex ℝ F := by
    rintro a ⟨ha1, ha2⟩ b ⟨hb1, hb2⟩ s t hs ht hst
    refine ⟨?_, ?_⟩
    · change 0 ≤ sys.lieDrift gradh x +
        ⟪sys.lieControl gradh x, s • (WithLp.ofLp a).1 + t • (WithLp.ofLp b).1⟫_ℝ + α (h x)
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have h1 := mul_le_mul_of_nonneg_left ha1 hs
      have h2 := mul_le_mul_of_nonneg_left hb1 ht
      have h3 : (s + t) * (sys.lieDrift gradh x + α (h x)) = sys.lieDrift gradh x + α (h x) := by
        rw [hst, one_mul]
      linarith
    · change sys.lieDrift gradV x +
        ⟪sys.lieControl gradV x, s • (WithLp.ofLp a).1 + t • (WithLp.ofLp b).1⟫_ℝ ≤
        -c * V x + (s * (WithLp.ofLp a).2 + t * (WithLp.ofLp b).2)
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have h1 := mul_le_mul_of_nonneg_left ha2 hs
      have h2 := mul_le_mul_of_nonneg_left hb2 ht
      have h3 : (s + t) * sys.lieDrift gradV x = sys.lieDrift gradV x := by rw [hst, one_mul]
      have h4 : (s + t) * (-c * V x) = -c * V x := by rw [hst, one_mul]
      linarith
  have hF_closed : IsClosed F := by
    have hc1 : Continuous (fun z : WithLp 2 (U × ℝ) ↦ (WithLp.ofLp z).1) :=
      (WithLp.prod_continuous_ofLp 2 U ℝ).fst
    have hc2 : Continuous (fun z : WithLp 2 (U × ℝ) ↦ (WithLp.ofLp z).2) :=
      (WithLp.prod_continuous_ofLp 2 U ℝ).snd
    have h1 : IsClosed {z : WithLp 2 (U × ℝ) |
        0 ≤ sys.lieDrift gradh x + ⟪sys.lieControl gradh x, (WithLp.ofLp z).1⟫_ℝ + α (h x)} :=
      isClosed_le continuous_const ((continuous_const.add (continuous_const.inner hc1)).add
        continuous_const)
    have h2 : IsClosed {z : WithLp 2 (U × ℝ) |
        sys.lieDrift gradV x + ⟪sys.lieControl gradV x, (WithLp.ofLp z).1⟫_ℝ ≤
          -c * V x + (WithLp.ofLp z).2} :=
      isClosed_le (continuous_const.add (continuous_const.inner hc1)) (continuous_const.add hc2)
    exact h1.inter h2
  have hS_ne : S.Nonempty := hF_ne.image scale
  have hS_conv : Convex ℝ S := hF_conv.linear_image scale.toLinearMap
  have hS_closed : IsClosed S := scale.toHomeomorph.isClosed_image.mpr hF_closed
  obtain ⟨wStar, hwS, hw_min⟩ :=
    exists_norm_eq_iInf_of_complete_convex hS_ne hS_closed.isComplete hS_conv (scale target)
  have hvi : ∀ w ∈ S, ⟪scale target - wStar, w - wStar⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hS_conv hwS).mp hw_min
  let zStar := scale.symm wStar
  have hscale_zStar : scale zStar = wStar := scale.apply_symm_apply wStar
  have hzF : zStar ∈ F := by
    obtain ⟨z, hz, hzeq⟩ := hwS
    have : z = zStar := scale.injective (hzeq.trans hscale_zStar.symm)
    rwa [← this]
  have hle_dist : ∀ z ∈ F, ‖scale target - wStar‖ ≤ ‖scale target - scale z‖ := fun z hz ↦ by
    have hmin_le : ∀ w ∈ S, ‖scale target - wStar‖ ≤ ‖scale target - w‖ := fun w hw ↦ by
      by_contra hlt
      push Not at hlt
      have hsub := hvi w hw
      have hsplit : scale target - w = (scale target - wStar) - (w - wStar) := by abel
      have hsq : ‖scale target - w‖ ^ 2 = ‖scale target - wStar‖ ^ 2 -
          2 * ⟪scale target - wStar, w - wStar⟫_ℝ + ‖w - wStar‖ ^ 2 := by
        rw [hsplit, norm_sub_sq_real]
      have hsq_lt : ‖scale target - w‖ ^ 2 < ‖scale target - wStar‖ ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg (scale target - w)]) hlt
      nlinarith [sq_nonneg ‖w - wStar‖]
    exact hmin_le (scale z) ⟨z, hz, rfl⟩
  refine ⟨zStar, ⟨hzF, fun z hz ↦ ?_⟩, ?_⟩
  · rw [hcost_eq zStar, hcost_eq z, hscale_zStar,
      norm_sub_rev wStar (scale target), norm_sub_rev (scale z) (scale target)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hle_dist z hz) 2) (by norm_num)
  · rintro z ⟨hz, hzmin⟩
    have h1 : cost z ≤ cost zStar := hzmin zStar hzF
    have h2 : cost zStar ≤ cost z := by
      rw [hcost_eq zStar, hcost_eq z, hscale_zStar,
        norm_sub_rev wStar (scale target), norm_sub_rev (scale z) (scale target)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hle_dist z hz) 2) (by norm_num)
    have hsq_eq : ‖scale z - scale target‖ ^ 2 = ‖wStar - scale target‖ ^ 2 := by
      have heq := le_antisymm h1 h2
      rw [hcost_eq z, hcost_eq zStar, hscale_zStar] at heq
      linarith
    have hvi_z : ⟪scale target - wStar, scale z - wStar⟫_ℝ ≤ 0 := hvi (scale z) ⟨z, hz, rfl⟩
    have hsplit : scale z - scale target = (wStar - scale target) + (scale z - wStar) := by abel
    rw [hsplit, norm_add_sq_real] at hsq_eq
    have hinner_nn : 0 ≤ ⟪wStar - scale target, scale z - wStar⟫_ℝ := by
      rw [show wStar - scale target = -(scale target - wStar) by abel, inner_neg_left]; linarith
    have hzero : ‖scale z - wStar‖ ^ 2 = 0 := by nlinarith
    have heq : scale z = wStar :=
      sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (scale z - wStar)]))
    exact scale.injective (heq.trans hscale_zStar.symm)

end CBFQP

end OptimizationDynamics.Systems
