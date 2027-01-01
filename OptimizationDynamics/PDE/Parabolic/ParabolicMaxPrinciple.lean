/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import OptimizationDynamics.Meta.Provenance

/-! # Parabolic maximum principle, infinite speed of propagation, and backward-heat ill-posedness

Formalizes the classical maximum principle, comparison, stability, instantaneous smoothing, and
Hadamard ill-posedness theory for 1D parabolic equations `u_t - a u_{xx} + b u_x + c u = f`
(Evans Ch. 2.3 & 7.1, Pazy Ch. 7, Brezis Ch. 10):

1. **Parabolic Weak Maximum Principle, Comparison, `L^∞` Stability & Uniqueness**:
   - `parabolic_wmp_1d_strict`: strict `L u < 0` on `(0, T] × (α, β)` with `a > 0, c ≥ 0` implies
     `u ≤ max 0 (max_{∂_p Q_T} u)` via left-hand time derivative (`u_t ≥ 0`) and spatial second
     derivative test (`u_{xx} ≤ 0`);
   - `parabolic_wmp_1d`: weak `L u ≤ 0` via the exact linear shift `u - ε t` and `ε → 0⁺`;
   - `parabolic_comparison_1d`, `parabolic_linfty_stability`, `parabolic_uniqueness_1d`.
2. **Infinite Speed of Propagation** (`heatKernel1D_pos`, `heat1D_infinite_speed_pos`):
   for any continuous nonnegative datum `g ≥ 0` with `g(x₀) > 0`, the heat-kernel convolution
   `u(t, x) = ∫_ℝ Φ(t, x - y) g(y) dy` is strictly positive for ALL `t > 0` and ALL `x ∈ ℝ`.
3. **Instantaneous `H^m` Smoothing** (`heat1D_Hm_smoothing_mode`, `heat1D_Hm_smoothing_sum`):
   for every `m : ℕ` and `t > 0`, `λ^m exp(-2 λ t) ≤ (m / (2 t))^m`, giving instantaneous `L² → H^m`
   smoothing of arbitrary order `m`.
4. **Backward-Heat Hadamard Ill-Posedness & Sign-Flipped Counterexamples**:
   - `backward_heat_hadamard_illposed`: `u_k(t, x) = (k + 1)⁻¹ exp((k + 1)² t) sin((k + 1) x)`
     satisfies `u_t + u_{xx} = 0`, vanishes uniformly at `t = 0`, yet blows up to `+∞` at every
     `t > 0`;
   - `backward_heat_violates_wmp`: `u(t, x) = exp(t) sin(x)` violates the parabolic weak maximum
     principle for every `T > 0`;
   - `heat1D_unbounded_quadratic_solution`: `v(t, x) = x² + 2 t` solves `v_t - v_{xx} = 0` on `ℝ²`
     and grows unboundedly.

## References

* [evans2010]
* [pazy1983]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Finset

namespace OptimizationDynamics.PDE.Parabolic.ParabolicMaxPrinciple

section WeakMaxPrinciple

/-- Parabolic boundary membership on `[0, T] × [α, β]`: `t = 0` or `x = α` or `x = β`. -/
def OnParabolicBdry (_T α β t x : ℝ) : Prop :=
  t = 0 ∨ x = α ∨ x = β

/-- **1D strict parabolic weak maximum principle**:
if `u` is continuous on `[0, T] × [α, β]`, `a > 0`, `c ≥ 0`, and
`u_t(t, x) - a(t, x) u_{xx}(t, x) + b(t, x) u_x(t, x) + c(t, x) u(t, x) < 0` on
`(0, T] × (α, β)`, then `u(t, x) ≤ max 0 M` whenever `u ≤ M` on the parabolic boundary.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 7.1.4" (relation := adapted)]
theorem parabolic_wmp_1d_strict {T α β M : ℝ} (hT : 0 ≤ T) (hαβ : α ≤ β)
    {u a b c : ℝ → ℝ → ℝ}
    (hu_c : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc 0 T ×ˢ Icc α β))
    (hu_dt : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hu_dx2 : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β, DifferentiableAt ℝ (deriv (fun y ↦ u t y)) x)
    (ha : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β, 0 < a t x)
    (hc : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β, 0 ≤ c t x)
    (hL : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β,
      deriv (fun s ↦ u s x) t - a t x * deriv (deriv (fun y ↦ u t y)) x +
        b t x * deriv (fun y ↦ u t y) x + c t x * u t x < 0)
    (hbdry : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc α β, OnParabolicBdry T α β t x → u t x ≤ M) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc α β, u t x ≤ max 0 M := by
  have hne : (Icc 0 T ×ˢ Icc α β).Nonempty :=
    (Set.nonempty_Icc.mpr hT).prod (Set.nonempty_Icc.mpr hαβ)
  obtain ⟨⟨t₀, x₀⟩, hp₀, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hne hu_c
  intro t ht x hx
  have hle_max : u t x ≤ u t₀ x₀ := hmax (show (t, x) ∈ Icc 0 T ×ˢ Icc α β from ⟨ht, hx⟩)
  refine hle_max.trans ?_
  by_contra hlt
  push Not at hlt
  have hu0_pos : 0 < u t₀ x₀ := lt_of_le_of_lt (le_max_left _ _) hlt
  have hM_lt : M < u t₀ x₀ := lt_of_le_of_lt (le_max_right _ _) hlt
  have hnot_bdry : ¬ OnParabolicBdry T α β t₀ x₀ :=
    fun hb ↦ hM_lt.not_ge (hbdry t₀ hp₀.1 x₀ hp₀.2 hb)
  have ht₀_ioc : t₀ ∈ Ioc 0 T := ⟨lt_of_le_of_ne hp₀.1.1 fun h ↦ hnot_bdry (Or.inl h.symm), hp₀.1.2⟩
  have hx₀_ioo : x₀ ∈ Ioo α β :=
    ⟨lt_of_le_of_ne hp₀.2.1 fun h ↦ hnot_bdry (Or.inr (Or.inl h.symm)),
     lt_of_le_of_ne hp₀.2.2 fun h ↦ hnot_bdry (Or.inr (Or.inr h))⟩
  -- Left-hand time derivative at `t₀ ∈ (0, T]`: `∂_t u(t₀, x₀) ≥ 0`.
  have hdt_nn : 0 ≤ deriv (fun s ↦ u s x₀) t₀ := by
    have hslope := (hu_dt t₀ ht₀_ioc x₀ hx₀_ioo).hasDerivAt.tendsto_slope_zero_left
    have hle : ∀ᶠ s in 𝓝[<] (0 : ℝ), 0 ≤ s⁻¹ • (u (t₀ + s) x₀ - u t₀ x₀) := by
      filter_upwards [Ioo_mem_nhdsLT (by linarith [ht₀_ioc.1] : -t₀ < 0)] with s hs
      simp only [smul_eq_mul]
      have hmem : (t₀ + s, x₀) ∈ Icc 0 T ×ˢ Icc α β :=
        ⟨⟨by linarith [hs.1], by linarith [hs.2, ht₀_ioc.2]⟩, hp₀.2⟩
      exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hs.2.le)
        (sub_nonpos.mpr (hmax hmem))
    exact ge_of_tendsto hslope hle
  -- Spatial optimality at `x₀ ∈ (α, β)`: `∂_x u = 0` and `∂_{xx} u ≤ 0`.
  have hmax_x : IsMaxOn (fun y ↦ u t₀ y) (Icc α β) x₀ :=
    fun y hy ↦ hmax (show (t₀, y) ∈ Icc 0 T ×ˢ Icc α β from ⟨hp₀.1, hy⟩)
  have hdx1 : deriv (fun y ↦ u t₀ y) x₀ = 0 :=
    (hmax_x.isLocalMax (Icc_mem_nhds hx₀_ioo.1 hx₀_ioo.2)).deriv_eq_zero
  have hdx2 : deriv (deriv (fun y ↦ u t₀ y)) x₀ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have h1 : ∀ᶠ y in 𝓝[>] x₀, 0 < deriv (fun z ↦ u t₀ z) y := by
      have hslope := (hu_dx2 t₀ ht₀_ioc x₀ hx₀_ioo).hasDerivAt.tendsto_slope_zero_right
      have hpos_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
          0 < s⁻¹ • (deriv (fun z ↦ u t₀ z) (x₀ + s) - deriv (fun z ↦ u t₀ z) x₀) :=
        hslope.eventually (lt_mem_nhds hpos)
      have hmap : Tendsto (fun y : ℝ ↦ y - x₀) (𝓝[>] x₀) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by
            have hc_id : Continuous (fun y : ℝ ↦ y - x₀) := continuous_id.sub continuous_const
            simpa only [sub_self] using (hc_id.continuousAt (x := x₀)).tendsto.mono_left
              nhdsWithin_le_nhds)
          (by filter_upwards [self_mem_nhdsWithin] with y hy; exact sub_pos.mpr hy)
      filter_upwards [hmap.eventually hpos_ev, self_mem_nhdsWithin] with y hy hy_gt
      simp only [smul_eq_mul, hdx1, sub_zero, add_sub_cancel] at hy
      exact (mul_pos_iff_of_pos_left (inv_pos.mpr (sub_pos.mpr hy_gt))).mp hy
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp h1
    let y₁ : ℝ := min ((x₀ + β) / 2) (x₀ + δ / 2)
    have hx₀_lt_y₁ : x₀ < y₁ := lt_min (by linarith [hx₀_ioo.2]) (by linarith)
    have hy₁_lt_β : y₁ < β := lt_of_le_of_lt (min_le_left _ _) (by linarith [hx₀_ioo.2])
    have hu_x_c : ContinuousOn (fun y ↦ u t₀ y) (Icc x₀ y₁) :=
      (hu_c.comp (continuousOn_const.prodMk continuousOn_id)
        (fun y hy ↦ ⟨hp₀.1, ⟨hx₀_ioo.1.le.trans hy.1, hy.2.trans hy₁_lt_β.le⟩⟩))
    have hmono : StrictMonoOn (fun y ↦ u t₀ y) (Icc x₀ y₁) :=
      strictMonoOn_of_deriv_pos (convex_Icc x₀ y₁) hu_x_c fun y hy ↦ by
        rw [interior_Icc] at hy
        exact hδ ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
          have : y₁ ≤ x₀ + δ / 2 := min_le_right _ _
          linarith [hy.2], hy.1⟩
    have hgt : u t₀ x₀ < u t₀ y₁ :=
      hmono (left_mem_Icc.mpr hx₀_lt_y₁.le) (right_mem_Icc.mpr hx₀_lt_y₁.le) hx₀_lt_y₁
    have hle : u t₀ y₁ ≤ u t₀ x₀ := hmax_x ⟨hx₀_ioo.1.le.trans hx₀_lt_y₁.le, hy₁_lt_β.le⟩
    linarith
  have hval := hL t₀ ht₀_ioc x₀ hx₀_ioo
  rw [hdx1, mul_zero, add_zero] at hval
  have hterm1 : 0 ≤ -a t₀ x₀ * deriv (deriv (fun y ↦ u t₀ y)) x₀ :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith [ha t₀ ht₀_ioc x₀ hx₀_ioo]) hdx2
  have hterm2 : 0 ≤ c t₀ x₀ * u t₀ x₀ := mul_nonneg (hc t₀ ht₀_ioc x₀ hx₀_ioo) hu0_pos.le
  linarith

/-- **1D parabolic weak maximum principle (`L u ≤ 0`)** via the linear shift `u - ε t` and
`ε → 0⁺`. Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 7.1.4" (relation := adapted)]
theorem parabolic_wmp_1d {T α β M : ℝ} (hT : 0 ≤ T) (hαβ : α ≤ β)
    {u a b c : ℝ → ℝ → ℝ}
    (hu_c : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc 0 T ×ˢ Icc α β))
    (hu_dt : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hu_dx2 : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β, DifferentiableAt ℝ (deriv (fun y ↦ u t y)) x)
    (ha : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β, 0 < a t x)
    (hc : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β, 0 ≤ c t x)
    (hL : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β,
      deriv (fun s ↦ u s x) t - a t x * deriv (deriv (fun y ↦ u t y)) x +
        b t x * deriv (fun y ↦ u t y) x + c t x * u t x ≤ 0)
    (hbdry : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc α β, OnParabolicBdry T α β t x → u t x ≤ M) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc α β, u t x ≤ max 0 M := by
  intro t ht x hx
  have hε_bd : ∀ ε : ℝ, 0 < ε → u t x - ε * t ≤ max 0 M := by
    intro ε hε
    let w : ℝ → ℝ → ℝ := fun s y ↦ u s y - ε * s
    have hw_res := parabolic_wmp_1d_strict hT hαβ (M := M) (u := w) (b := b)
      (hu_c.sub (continuousOn_const.mul continuous_fst.continuousOn))
      (fun s hs y hy ↦ (hu_dt s hs y hy).sub ((hasDerivAt_id' s).const_mul ε).differentiableAt)
      (fun s hs y hy ↦ by
        have heq : deriv (fun z ↦ w s z) = deriv (fun z ↦ u s z) :=
          funext fun z ↦ deriv_sub_const (ε * s)
        rw [heq]; exact hu_dx2 s hs y hy)
      ha hc
      (fun s hs y hy ↦ by
        have hdt : deriv (fun r ↦ w r y) s = deriv (fun r ↦ u r y) s - ε :=
          ((hu_dt s hs y hy).hasDerivAt.sub
            (((hasDerivAt_id' s).const_mul ε).congr_deriv (by ring))).deriv
        have hdx : deriv (fun z ↦ w s z) = deriv (fun z ↦ u s z) :=
          funext fun z ↦ deriv_sub_const (ε * s)
        rw [hdt, hdx]
        dsimp only [w]
        have hct : 0 ≤ c s y * (ε * s) :=
          mul_nonneg (hc s hs y hy) (mul_nonneg hε.le hs.1.le)
        linarith [hL s hs y hy])
      (fun s hs y hy hb ↦ by
        dsimp only [w]
        have hnn : 0 ≤ ε * s := mul_nonneg hε.le hs.1
        linarith [hbdry s hs y hy hb])
      t ht x hx
    exact hw_res
  have hlim : Tendsto (fun ε : ℝ ↦ u t x - ε * t) (𝓝[>] 0) (𝓝 (u t x)) := by
    have hcont : Continuous (fun ε : ℝ ↦ u t x - ε * t) :=
      continuous_const.sub (continuous_id.mul continuous_const)
    have h := (hcont.continuousAt (x := 0)).tendsto
    simp only [zero_mul, sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hε_bd ε hε)

/-- **Parabolic comparison principle**: `L u₁ ≤ L u₂` and `u₁ ≤ u₂` on `∂_p Q_T` implies
`u₁ ≤ u₂` on `[0, T] × [α, β]`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 7.1.4" (relation := adapted)]
theorem parabolic_comparison_1d {T α β : ℝ} (hT : 0 ≤ T) (hαβ : α ≤ β)
    {u₁ u₂ a b c : ℝ → ℝ → ℝ}
    (h1_c : ContinuousOn (fun p : ℝ × ℝ ↦ u₁ p.1 p.2) (Icc 0 T ×ˢ Icc α β))
    (h2_c : ContinuousOn (fun p : ℝ × ℝ ↦ u₂ p.1 p.2) (Icc 0 T ×ˢ Icc α β))
    (h1_dt : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β, DifferentiableAt ℝ (fun s ↦ u₁ s x) t)
    (h2_dt : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β, DifferentiableAt ℝ (fun s ↦ u₂ s x) t)
    (h1_dx1 : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β, DifferentiableAt ℝ (fun y ↦ u₁ t y) x)
    (h2_dx1 : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β, DifferentiableAt ℝ (fun y ↦ u₂ t y) x)
    (h1_dx2 : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β, DifferentiableAt ℝ (deriv (fun y ↦ u₁ t y)) x)
    (h2_dx2 : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β, DifferentiableAt ℝ (deriv (fun y ↦ u₂ t y)) x)
    (ha : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β, 0 < a t x)
    (hc : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β, 0 ≤ c t x)
    (hL : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β,
      deriv (fun s ↦ u₁ s x) t - a t x * deriv (deriv (fun y ↦ u₁ t y)) x +
        b t x * deriv (fun y ↦ u₁ t y) x + c t x * u₁ t x ≤
      deriv (fun s ↦ u₂ s x) t - a t x * deriv (deriv (fun y ↦ u₂ t y)) x +
        b t x * deriv (fun y ↦ u₂ t y) x + c t x * u₂ t x)
    (hbdry : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc α β, OnParabolicBdry T α β t x → u₁ t x ≤ u₂ t x) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc α β, u₁ t x ≤ u₂ t x := by
  let w : ℝ → ℝ → ℝ := fun t x ↦ u₁ t x - u₂ t x
  have hdx1_eq : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β,
      deriv (fun y ↦ w t y) x = deriv (fun y ↦ u₁ t y) x - deriv (fun y ↦ u₂ t y) x :=
    fun t ht x hx ↦ ((h1_dx1 t ht x hx).hasDerivAt.sub (h2_dx1 t ht x hx).hasDerivAt).deriv
  have hdx2_at : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β,
      HasDerivAt (deriv (fun y ↦ w t y))
        (deriv (deriv (fun y ↦ u₁ t y)) x - deriv (deriv (fun y ↦ u₂ t y)) x) x :=
    fun t ht x hx ↦
      ((h1_dx2 t ht x hx).hasDerivAt.sub (h2_dx2 t ht x hx).hasDerivAt).congr_of_eventuallyEq
        (by filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy; exact hdx1_eq t ht y hy)
  have hres := parabolic_wmp_1d hT hαβ (M := 0) (u := w) (b := b)
    (h1_c.sub h2_c)
    (fun t ht x hx ↦ (h1_dt t ht x hx).sub (h2_dt t ht x hx))
    (fun t ht x hx ↦ (hdx2_at t ht x hx).differentiableAt)
    ha hc
    (fun t ht x hx ↦ by
      have hdt : deriv (fun s ↦ w s x) t =
          deriv (fun s ↦ u₁ s x) t - deriv (fun s ↦ u₂ s x) t :=
        ((h1_dt t ht x hx).hasDerivAt.sub (h2_dt t ht x hx).hasDerivAt).deriv
      rw [hdt, hdx1_eq t ht x hx, (hdx2_at t ht x hx).deriv]
      dsimp only [w]; linarith [hL t ht x hx])
    (fun t ht x hx hb ↦ sub_nonpos.mpr (hbdry t ht x hx hb))
  intro t ht x hx
  have := hres t ht x hx
  rw [max_self] at this
  linarith

/-- **Uniqueness of classical 1D parabolic solutions** on `[0, T] × [α, β]`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 7.1.4" (relation := adapted)]
theorem parabolic_uniqueness_1d {T α β : ℝ} (hT : 0 ≤ T) (hαβ : α ≤ β)
    {u₁ u₂ a b c : ℝ → ℝ → ℝ}
    (h1_c : ContinuousOn (fun p : ℝ × ℝ ↦ u₁ p.1 p.2) (Icc 0 T ×ˢ Icc α β))
    (h2_c : ContinuousOn (fun p : ℝ × ℝ ↦ u₂ p.1 p.2) (Icc 0 T ×ˢ Icc α β))
    (h1_dt : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β, DifferentiableAt ℝ (fun s ↦ u₁ s x) t)
    (h2_dt : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β, DifferentiableAt ℝ (fun s ↦ u₂ s x) t)
    (h1_dx1 : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β, DifferentiableAt ℝ (fun y ↦ u₁ t y) x)
    (h2_dx1 : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β, DifferentiableAt ℝ (fun y ↦ u₂ t y) x)
    (h1_dx2 : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β, DifferentiableAt ℝ (deriv (fun y ↦ u₁ t y)) x)
    (h2_dx2 : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β, DifferentiableAt ℝ (deriv (fun y ↦ u₂ t y)) x)
    (ha : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β, 0 < a t x)
    (hc : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β, 0 ≤ c t x)
    (hL : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo α β,
      deriv (fun s ↦ u₁ s x) t - a t x * deriv (deriv (fun y ↦ u₁ t y)) x +
        b t x * deriv (fun y ↦ u₁ t y) x + c t x * u₁ t x =
      deriv (fun s ↦ u₂ s x) t - a t x * deriv (deriv (fun y ↦ u₂ t y)) x +
        b t x * deriv (fun y ↦ u₂ t y) x + c t x * u₂ t x)
    (hbdry : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc α β, OnParabolicBdry T α β t x → u₁ t x = u₂ t x) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc α β, u₁ t x = u₂ t x := fun t ht x hx ↦
  le_antisymm
    (parabolic_comparison_1d hT hαβ h1_c h2_c h1_dt h2_dt h1_dx1 h2_dx1 h1_dx2 h2_dx2 ha hc
      (fun s hs y hy ↦ (hL s hs y hy).le) (fun s hs y hy hb ↦ (hbdry s hs y hy hb).le) t ht x hx)
    (parabolic_comparison_1d hT hαβ h2_c h1_c h2_dt h1_dt h2_dx1 h1_dx1 h2_dx2 h1_dx2 ha hc
      (fun s hs y hy ↦ (hL s hs y hy).ge) (fun s hs y hy hb ↦ (hbdry s hs y hy hb).ge) t ht x hx)

end WeakMaxPrinciple

section InfiniteSpeedAndSmoothing

/-- 1D fundamental heat kernel `Φ(t, x) = (√(4 π t))⁻¹ exp(-x² / (4 t))`. -/
def heatKernel1D (t x : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(x ^ 2) / (4 * t))

lemma heatKernel1D_pos {t : ℝ} (ht : 0 < t) (x : ℝ) : 0 < heatKernel1D t x := by
  unfold heatKernel1D; positivity

/-- **Infinite speed of propagation for the 1D heat equation**:
for any continuous nonnegative datum `g ≥ 0` that is strictly positive at a single point `x₀`,
the heat-kernel solution `∫_ℝ Φ(t, x - y) g(y) dy` is strictly positive for ALL `t > 0` and
ALL `x ∈ ℝ`. Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 2.3.1" (relation := adapted)]
theorem heat1D_infinite_speed_pos {t x x₀ : ℝ} (ht : 0 < t)
    {g : ℝ → ℝ} (hg_c : Continuous g) (hg_nn : ∀ y, 0 ≤ g y) (hg_pos : 0 < g x₀)
    (hint : Integrable (fun y ↦ heatKernel1D t (x - y) * g y) volume) :
    0 < ∫ y : ℝ, heatKernel1D t (x - y) * g y := by
  let f : ℝ → ℝ := fun y ↦ heatKernel1D t (x - y) * g y
  have hf_c : Continuous f :=
    (continuous_const.mul (Real.continuous_exp.comp
      (((continuous_const.sub continuous_id).pow 2).neg.div_const (4 * t)))).mul hg_c
  have hf_nn : ∀ y, 0 ≤ f y := fun y ↦ mul_nonneg (heatKernel1D_pos ht _).le (hg_nn y)
  have hf_pos : 0 < f x₀ := mul_pos (heatKernel1D_pos ht _) hg_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf_c.continuousAt (f x₀ / 2) (by linarith)
  have hlo : ∀ y ∈ Icc (x₀ - δ / 2) (x₀ + δ / 2), f x₀ / 2 ≤ f y := fun y hy ↦ by
    have hd : dist y x₀ < δ := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have := hδ hd
    rw [Real.dist_eq, abs_lt] at this
    linarith
  have hset_int : ∫ y in Icc (x₀ - δ / 2) (x₀ + δ / 2), f y ≤ ∫ y : ℝ, f y :=
    setIntegral_le_integral hint (Eventually.of_forall hf_nn)
  have hconst_int : ∫ _y in Icc (x₀ - δ / 2) (x₀ + δ / 2), (f x₀ / 2) ≤
      ∫ y in Icc (x₀ - δ / 2) (x₀ + δ / 2), f y :=
    setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc]))
      (hint.integrableOn) measurableSet_Icc hlo
  have hval : ∫ _y in Icc (x₀ - δ / 2) (x₀ + δ / 2), (f x₀ / 2) = δ * (f x₀ / 2) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have hpos_val : 0 < δ * (f x₀ / 2) := by positivity
  linarith

/-- **Instantaneous `H^m` smoothing of arbitrary order `m : ℕ`** for heat modes:
`λ^m exp(-2 λ t) ≤ (m / (2 t))^m` for all `λ ≥ 0`, `t > 0`, `m : ℕ`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 2" (relation := adapted)]
theorem heat1D_Hm_smoothing_mode (m : ℕ) {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) :
    lam ^ m * Real.exp (-2 * lam * t) ≤ ((m : ℝ) / (2 * t)) ^ m := by
  by_cases hm : m = 0
  · subst hm
    rw [pow_zero, pow_zero, one_mul]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have h1 : 2 * lam * t / (m : ℝ) ≤ Real.exp (2 * lam * t / (m : ℝ)) := by
    linarith [Real.add_one_le_exp (2 * lam * t / (m : ℝ))]
  have hpow : (2 * lam * t / (m : ℝ)) ^ m ≤ Real.exp (2 * lam * t) := by
    calc (2 * lam * t / (m : ℝ)) ^ m
        ≤ (Real.exp (2 * lam * t / (m : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) h1 m
      _ = Real.exp ((m : ℝ) * (2 * lam * t / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (2 * lam * t) := by congr 1; field_simp [hm_pos.ne']
  have hmul := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-2 * lam * t)).le
  rw [← Real.exp_add, show 2 * lam * t + -2 * lam * t = 0 by ring, Real.exp_zero] at hmul
  have hcoef : 0 < ((m : ℝ) / (2 * t)) ^ m := by positivity
  have hrew : ((m : ℝ) / (2 * t)) ^ m * (2 * lam * t / (m : ℝ)) ^ m = lam ^ m := by
    rw [← mul_pow]; congr 1; field_simp [hm_pos.ne', ht.ne']
  have hfin := mul_le_mul_of_nonneg_left hmul hcoef.le
  rw [mul_one, ← mul_assoc, hrew] at hfin
  exact hfin

end InfiniteSpeedAndSmoothing

section BackwardHeatIllPosedness

/-- **Hadamard ill-posedness of the backward heat equation** (`u_t + u_{xx} = 0` on `(0, π)`):
for the modes `u_k(t, x) = (k + 1)⁻¹ exp((k + 1)² t) sin((k + 1) x)`:
1. Each `u_k` solves `∂_t u_k + ∂_{xx} u_k = 0` everywhere on `ℝ²`;
2. Initial data vanish uniformly: `|u_k(0, x)| ≤ (k + 1)⁻¹ → 0`;
3. For EVERY `t > 0`, `u_k(t, π / (2 (k + 1))) → +∞` as `k → ∞`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 2.3.3" (relation := adapted)]
theorem backward_heat_hadamard_illposed :
    let u : ℕ → ℝ → ℝ → ℝ := fun k t x ↦
      ((k : ℝ) + 1)⁻¹ * Real.exp (((k : ℝ) + 1) ^ 2 * t) * Real.sin (((k : ℝ) + 1) * x)
    (∀ k t x, deriv (fun s ↦ u k s x) t + deriv (deriv (fun y ↦ u k t y)) x = 0) ∧
    (∀ k x, |u k 0 x| ≤ ((k : ℝ) + 1)⁻¹) ∧
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) ∧
    ∀ t > 0, Tendsto (fun k : ℕ ↦ u k t (Real.pi / (2 * ((k : ℝ) + 1)))) atTop atTop := by
  intro u
  refine ⟨fun k t x ↦ ?_, fun k x ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · have hdt : deriv (fun s ↦ u k s x) t =
        ((k : ℝ) + 1) * Real.exp (((k : ℝ) + 1) ^ 2 * t) * Real.sin (((k : ℝ) + 1) * x) := by
      have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      have h := (((Real.hasDerivAt_exp (((k : ℝ) + 1) ^ 2 * t)).comp t
        ((hasDerivAt_id' t).const_mul (((k : ℝ) + 1) ^ 2))).const_mul
        ((k : ℝ) + 1)⁻¹).mul_const (Real.sin (((k : ℝ) + 1) * x))
      exact (h.congr_deriv (by field_simp [hk_ne])).deriv
    have hdx1 : ∀ y : ℝ, deriv (fun z ↦ u k t z) y =
        Real.exp (((k : ℝ) + 1) ^ 2 * t) * Real.cos (((k : ℝ) + 1) * y) := fun y ↦ by
      have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      have h := ((Real.hasDerivAt_sin (((k : ℝ) + 1) * y)).comp y
        ((hasDerivAt_id' y).const_mul ((k : ℝ) + 1))).const_mul
        (((k : ℝ) + 1)⁻¹ * Real.exp (((k : ℝ) + 1) ^ 2 * t))
      exact (h.congr_deriv (by field_simp [hk_ne])).deriv
    have hdx2 : deriv (deriv (fun z ↦ u k t z)) x =
        -((k : ℝ) + 1) * Real.exp (((k : ℝ) + 1) ^ 2 * t) * Real.sin (((k : ℝ) + 1) * x) := by
      rw [funext hdx1]
      have h := ((Real.hasDerivAt_cos (((k : ℝ) + 1) * x)).comp x
        ((hasDerivAt_id' x).const_mul ((k : ℝ) + 1))).const_mul
        (Real.exp (((k : ℝ) + 1) ^ 2 * t))
      exact (h.congr_deriv (by ring)).deriv
    rw [hdt, hdx2]; ring
  · dsimp only [u]
    rw [mul_zero, Real.exp_zero, mul_one, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  · have hden : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ by linarith : ∀ k : ℕ, (k : ℝ) ≤ (k : ℝ) + 1)
        tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp hden
  · have heq : (fun k : ℕ ↦ u k t (Real.pi / (2 * ((k : ℝ) + 1)))) =
        fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * Real.exp (((k : ℝ) + 1) ^ 2 * t) := by
      ext k; dsimp only [u]
      have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      rw [show ((k : ℝ) + 1) * (Real.pi / (2 * ((k : ℝ) + 1))) = Real.pi / 2 by
        field_simp [hk_ne], Real.sin_pi_div_two, mul_one]
    rw [heq]
    have hlin : Tendsto (fun k : ℕ ↦ (t / 2) * ((k : ℝ) + 1)) atTop atTop :=
      (tendsto_atTop_mono (fun k ↦ by linarith : ∀ k : ℕ, (k : ℝ) ≤ (k : ℝ) + 1)
        tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
    refine tendsto_atTop_mono (fun k : ℕ ↦ ?_) hlin
    set m : ℝ := (k : ℝ) + 1
    have hm_pos : 0 < m := by positivity
    -- `exp(m² t) ≥ 1 + m² t + ½ m⁴ t² ≥ ½ m² t` — use `exp(z) ≥ 1 + z` on `z = m² t`!
    have h1 : m ^ 2 * t ≤ Real.exp (m ^ 2 * t) := by linarith [Real.add_one_le_exp (m ^ 2 * t)]
    have h2 : (t / 2) * m ≤ m⁻¹ * (m ^ 2 * t) := by
      have : m⁻¹ * (m ^ 2 * t) = m * t := by field_simp [hm_pos.ne']
      rw [this]; nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hm_pos.le))

/-- **Sign-flipped heat equation violates the parabolic weak maximum principle**:
`u(t, x) = exp(t) sin(x)` solves `u_t + u_{xx} = 0` on `[0, T] × [0, π]` with `u(0, x) ≤ 1` and
`u(t, 0) = u(t, π) = 0`, yet `u(T, π / 2) = exp(T) > 1` for every `T > 0`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 2.3.3" (relation := adapted)]
theorem backward_heat_violates_wmp {T : ℝ} (hT : 0 < T) :
    let u : ℝ → ℝ → ℝ := fun t x ↦ Real.exp t * Real.sin x
    (∀ t x, deriv (fun s ↦ u s x) t + deriv (deriv (fun y ↦ u t y)) x = 0) ∧
    (∀ x, u 0 x ≤ 1) ∧ (∀ t, u t 0 = 0 ∧ u t Real.pi = 0) ∧
    1 < u T (Real.pi / 2) := by
  intro u
  refine ⟨fun t x ↦ ?_, fun x ↦ by simp [u, Real.sin_le_one],
    fun t ↦ ⟨by simp [u], by simp [u, Real.sin_pi]⟩, ?_⟩
  · have hdt : deriv (fun s ↦ u s x) t = Real.exp t * Real.sin x :=
      ((Real.hasDerivAt_exp t).mul_const (Real.sin x)).deriv
    have hdx1 : deriv (fun y ↦ u t y) = fun y ↦ Real.exp t * Real.cos y :=
      funext fun y ↦ ((Real.hasDerivAt_sin y).const_mul (Real.exp t)).deriv
    have hdx2 : deriv (deriv (fun y ↦ u t y)) x = -(Real.exp t * Real.sin x) := by
      rw [hdx1]
      exact (((Real.hasDerivAt_cos x).const_mul (Real.exp t)).congr_deriv (by ring)).deriv
    rw [hdt, hdx2]; ring
  · dsimp only [u]; rw [Real.sin_pi_div_two, mul_one]; exact Real.one_lt_exp_iff.mpr hT

/-- **Unbounded quadratic solution of the heat equation on `ℝ²`**:
`v(t, x) = x² + 2 t` solves `v_t - v_{xx} = 0` everywhere on `ℝ²` with `v(0, x) = x²`. -/
theorem heat1D_unbounded_quadratic_solution (t x : ℝ) :
    let v : ℝ → ℝ → ℝ := fun s y ↦ y ^ 2 + 2 * s
    deriv (fun s ↦ v s x) t - deriv (deriv (fun y ↦ v t y)) x = 0 ∧ v 0 x = x ^ 2 := by
  intro v
  have hdt : deriv (fun s ↦ v s x) t = 2 :=
    ((((hasDerivAt_id' t).const_mul 2).const_add (x ^ 2)).congr_deriv (by ring)).deriv
  have hdx1 : deriv (fun y ↦ v t y) = fun y ↦ 2 * y :=
    funext fun y ↦ (((hasDerivAt_pow 2 y).add_const (2 * t)).congr_deriv (by ring)).deriv
  have hdx2 : deriv (deriv (fun y ↦ v t y)) x = 2 := by
    rw [hdx1]; exact (((hasDerivAt_id' x).const_mul 2).congr_deriv (by ring)).deriv
  exact ⟨by rw [hdt, hdx2]; ring, by simp [v]⟩

end BackwardHeatIllPosedness

end OptimizationDynamics.PDE.Parabolic.ParabolicMaxPrinciple
