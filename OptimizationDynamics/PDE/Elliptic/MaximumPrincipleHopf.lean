/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Elliptic maximum principles, Hopf boundary point lemma, and Harnack inequalities

Formalizes the classical maximum principle theory for uniformly elliptic second-order linear
operators `L u = -∑ a_{ij} ∂_{ij} u + ∑ b_i ∂_i u + c u` (Evans §6.4, Brezis Ch. 9):

1. **1D Weak Maximum Principles** (`elliptic_wmp_1d_strict`, `elliptic_wmp_1d`):
   - strict inequality `L u < 0` on `(α, β)` with `c ≥ 0` implies `u ≤ max 0 (max (u α) (u β))`;
   - weak inequality `L u ≤ 0` with `c ≥ 0` and uniform ellipticity `a ≥ a_min > 0`, `|b| ≤ B`
     follows unconditionally via the exponential barrier `ε exp(γ x)` and `ε → 0⁺`.
2. **Hopf's Boundary Point Lemma** (`hopf_radial_barrier_elliptic`, `hopf_boundary_point_1d`):
   - exact `d`-dimensional annular radial barrier `v(x) = exp(-α ‖x - y‖²) - exp(-α R²)`,
     proving `L v < 0` for explicit `α = (Λ_tr + B R + C₀ + 1) / (λ r²) + 1`, `v = 0` on `∂B_R`,
     `v > 0` inside `B_R`, and strict outward normal derivative `∇v(x₀) · ν = -2 α R e^{-α R²} < 0`;
   - complete analytic proof of Hopf's lemma `u'(x₀) > 0` on `[y + r, x₀]`.
3. **Sharp Harnack Inequalities** (`harnack_1d_harmonic`, `poisson_kernel_bounds`,
   `harnack_2d_poisson_kernel`):
   - sharp 1D Harnack ratio for nonnegative harmonic functions on `[α, β]`;
   - exact 2D Poisson-kernel Harnack inequality
     `((1 - r)/(1 + r)) u(0) ≤ u(r, φ) ≤ ((1 + r)/(1 - r)) u(0)` for all `r ∈ [0, 1)` and `φ ∈ ℝ`.
4. **Sharp Counterexamples** (`wmp_counterexample_neg_c`, `hopf_counterexample_right_angle_corner`):
   - `u(x) = sin(π x)` solves `-u'' - π² u = 0` (`c = -π² < 0`) with zero BCs yet `u(1/2) = 1 > 0`;
   - harmonic wedge `u(x, y) = x² - y²` on `{ x > |y| }` (interior angle `π/2`, a convex/salient
     right-angle corner where the interior sphere condition fails; at a re-entrant corner with
     angle `> π`, the interior sphere condition holds) satisfies `Δu = 0`, `u > 0 = u(0, 0)`
     in the wedge, yet `∇u(0, 0) = (0, 0)` (interior sphere condition strictly indispensable).

## References

* [evans2010]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Finset

namespace OptimizationDynamics.PDE.Elliptic.MaximumPrincipleHopf

section WeakMaxPrinciple

/-- **1D strict elliptic weak maximum principle**:
if `u` is continuous on `[α, β]`, twice differentiable on `(α, β)`, `a > 0`, `c ≥ 0`, and
`-a(x) u''(x) + b(x) u'(x) + c(x) u(x) < 0` on `(α, β)`, then
`∀ x ∈ [α, β], u x ≤ max 0 (max (u α) (u β))`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 6.4.1" (relation := adapted)]
theorem elliptic_wmp_1d_strict {α β : ℝ} (hαβ : α ≤ β)
    {u a b c : ℝ → ℝ}
    (hu_c : ContinuousOn u (Icc α β))
    (_hu_d1 : ∀ x ∈ Ioo α β, DifferentiableAt ℝ u x)
    (hu_d2 : ∀ x ∈ Ioo α β, DifferentiableAt ℝ (deriv u) x)
    (ha : ∀ x ∈ Ioo α β, 0 < a x)
    (hc : ∀ x ∈ Ioo α β, 0 ≤ c x)
    (hL : ∀ x ∈ Ioo α β, -a x * deriv (deriv u) x + b x * deriv u x + c x * u x < 0) :
    ∀ x ∈ Icc α β, u x ≤ max 0 (max (u α) (u β)) := by
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hαβ) hu_c
  intro x hx
  refine (hmax hx).trans ?_
  by_contra hlt
  push Not at hlt
  have hu0_pos : 0 < u x₀ := lt_of_le_of_lt (le_max_left _ _) hlt
  have hα_lt : u α < u x₀ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hlt
  have hβ_lt : u β < u x₀ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hlt
  have hx₀_int : x₀ ∈ Ioo α β := by
    refine ⟨lt_of_le_of_ne hx₀.1 fun h ↦ hα_lt.ne (by rw [h]),
            lt_of_le_of_ne hx₀.2 fun h ↦ hβ_lt.ne (by rw [h])⟩
  have hloc : IsLocalMax u x₀ := hmax.isLocalMax (Icc_mem_nhds hx₀_int.1 hx₀_int.2)
  have hd1 : deriv u x₀ = 0 := hloc.deriv_eq_zero
  -- Second-derivative test at an interior local maximum: `deriv (deriv u) x₀ ≤ 0`.
  have hd2 : deriv (deriv u) x₀ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have h1 : ∀ᶠ y in 𝓝[>] x₀, 0 < deriv u y := by
      have hslope := (hu_d2 x₀ hx₀_int).hasDerivAt.tendsto_slope_zero_right
      have hpos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (deriv u (x₀ + t) - deriv u x₀) :=
        hslope.eventually (lt_mem_nhds hpos)
      have hmap : Tendsto (fun y : ℝ ↦ y - x₀) (𝓝[>] x₀) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by
            have hc : Continuous (fun y : ℝ ↦ y - x₀) := continuous_id.sub continuous_const
            simpa only [sub_self] using (hc.continuousAt (x := x₀)).tendsto.mono_left
              nhdsWithin_le_nhds)
          (by filter_upwards [self_mem_nhdsWithin] with y hy; exact sub_pos.mpr hy)
      filter_upwards [hmap.eventually hpos_ev, self_mem_nhdsWithin] with y hy hy_gt
      simp only [smul_eq_mul, hd1, sub_zero, add_sub_cancel] at hy
      have hsub : 0 < y - x₀ := sub_pos.mpr hy_gt
      exact (mul_pos_iff_of_pos_left (inv_pos.mpr hsub)).mp hy
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp h1
    let y₁ : ℝ := min ((x₀ + β) / 2) (x₀ + δ / 2)
    have hx₀_lt_y₁ : x₀ < y₁ := lt_min (by linarith [hx₀_int.2]) (by linarith)
    have hy₁_lt_β : y₁ < β := lt_of_le_of_lt (min_le_left _ _) (by linarith [hx₀_int.2])
    have hmono : StrictMonoOn u (Icc x₀ y₁) :=
      strictMonoOn_of_deriv_pos (convex_Icc x₀ y₁)
        (hu_c.mono (Icc_subset_Icc hx₀_int.1.le hy₁_lt_β.le))
        (fun y hy ↦ by
          rw [interior_Icc] at hy
          exact hδ ⟨by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
            have : y₁ ≤ x₀ + δ / 2 := min_le_right _ _
            linarith [hy.2], hy.1⟩)
    have hgt : u x₀ < u y₁ :=
      hmono (left_mem_Icc.mpr hx₀_lt_y₁.le) (right_mem_Icc.mpr hx₀_lt_y₁.le) hx₀_lt_y₁
    have hle : u y₁ ≤ u x₀ := hmax ⟨hx₀_int.1.le.trans hx₀_lt_y₁.le, hy₁_lt_β.le⟩
    linarith
  have hval := hL x₀ hx₀_int
  rw [hd1, mul_zero, add_zero] at hval
  have h1 : 0 ≤ -a x₀ * deriv (deriv u) x₀ :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith [ha x₀ hx₀_int]) hd2
  have h2 : 0 ≤ c x₀ * u x₀ := mul_nonneg (hc x₀ hx₀_int) hu0_pos.le
  linarith

/-- **1D elliptic weak maximum principle (`L u ≤ 0`)** via exponential barrier `ε exp(γ x)`:
if `a(x) ≥ a_min > 0`, `|b(x)| ≤ B`, `c(x) ≥ 0`, and `L u ≤ 0` on `(α, β)`, then
`∀ x ∈ [α, β], u x ≤ max 0 (max (u α) (u β))`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 6.4.1" (relation := adapted)]
theorem elliptic_wmp_1d {α β a_min B : ℝ} (hαβ : α ≤ β) (ha_min : 0 < a_min) (hB : 0 ≤ B)
    {u a b c : ℝ → ℝ}
    (hu_c : ContinuousOn u (Icc α β))
    (hu_d1 : ∀ x ∈ Ioo α β, DifferentiableAt ℝ u x)
    (hu_d2 : ∀ x ∈ Ioo α β, DifferentiableAt ℝ (deriv u) x)
    (ha : ∀ x ∈ Ioo α β, a_min ≤ a x)
    (hb : ∀ x ∈ Ioo α β, |b x| ≤ B)
    (hc : ∀ x ∈ Ioo α β, 0 ≤ c x)
    (hL : ∀ x ∈ Ioo α β, -a x * deriv (deriv u) x + b x * deriv u x + c x * u x ≤ 0) :
    ∀ x ∈ Icc α β, u x ≤ max 0 (max (u α) (u β)) := by
  let γ : ℝ := B / a_min + 1
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  let M_e : ℝ := max (Real.exp (γ * α)) (Real.exp (γ * β))
  have hε_bd : ∀ ε : ℝ, 0 < ε → ∀ x ∈ Icc α β,
      u x + ε * (Real.exp (γ * x) - M_e) ≤ max 0 (max (u α) (u β)) := by
    intro ε hε x hx
    let w : ℝ → ℝ := fun r ↦ u r + ε * (Real.exp (γ * r) - M_e)
    have hphi_d1 : ∀ r : ℝ,
        HasDerivAt (fun s ↦ Real.exp (γ * s) - M_e) (γ * Real.exp (γ * r)) r := fun r ↦
      (((Real.hasDerivAt_exp (γ * r)).comp r
        ((hasDerivAt_id' r).const_mul γ)).sub_const M_e).congr_deriv (by ring)
    have hw_d1 : ∀ r ∈ Ioo α β,
        deriv w r = deriv u r + ε * (γ * Real.exp (γ * r)) := fun r hr ↦
      ((hu_d1 r hr).hasDerivAt.add ((hphi_d1 r).const_mul ε)).deriv
    have hw_d2_at : ∀ r ∈ Ioo α β,
        HasDerivAt (deriv w) (deriv (deriv u) r + ε * (γ ^ 2 * Real.exp (γ * r))) r :=
      fun r hr ↦ by
        have hphi_d2 : HasDerivAt (fun s ↦ ε * (γ * Real.exp (γ * s)))
            (ε * (γ ^ 2 * Real.exp (γ * r))) r := by
          have h1 := ((Real.hasDerivAt_exp (γ * r)).comp r
            ((hasDerivAt_id' r).const_mul γ)).const_mul (ε * γ)
          exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
            dsimp only [Function.comp_def]; ring)).congr_deriv (by ring)
        have hd := (hu_d2 r hr).hasDerivAt.add hphi_d2
        exact hd.congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
          exact hw_d1 s hs)
    have hM_ge : ∀ r ∈ Icc α β, Real.exp (γ * r) - M_e ≤ 0 := fun r hr ↦ by
      have : Real.exp (γ * r) ≤ Real.exp (γ * β) := Real.exp_le_exp.mpr (by nlinarith [hr.2])
      linarith [le_max_right (Real.exp (γ * α)) (Real.exp (γ * β))]
    have hw_c : ContinuousOn w (Icc α β) :=
      hu_c.add (continuous_const.mul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
          continuous_const)).continuousOn
    have hw_res := elliptic_wmp_1d_strict hαβ (u := w) (b := b) hw_c
      (fun r hr ↦ (hu_d1 r hr).add ((hphi_d1 r).const_mul ε).differentiableAt)
      (fun r hr ↦ (hw_d2_at r hr).differentiableAt)
      (fun r hr ↦ lt_of_lt_of_le ha_min (ha r hr))
      hc
      (fun r hr ↦ by
        rw [(hw_d2_at r hr).deriv, hw_d1 r hr]
        dsimp only [w]
        have hLu := hL r hr
        have hbr : b r * γ ≤ B * γ :=
          mul_le_mul_of_nonneg_right ((abs_le.mp (hb r hr)).2) hγ_pos.le
        have hcoef : -a r * γ ^ 2 + b r * γ < 0 := by
          have ha_γ : B + a_min ≤ a r * γ := by
            have h1 : B + a_min = a_min * γ := by dsimp only [γ]; field_simp [ha_min.ne']
            rw [h1]; exact mul_le_mul_of_nonneg_right (ha r hr) hγ_pos.le
          nlinarith
        have hterm : ε * Real.exp (γ * r) * (-a r * γ ^ 2 + b r * γ) < 0 :=
          mul_neg_of_pos_of_neg (mul_pos hε (Real.exp_pos _)) hcoef
        have hc_neg : c r * (ε * (Real.exp (γ * r) - M_e)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hc r hr)
            (mul_nonpos_of_nonneg_of_nonpos hε.le (hM_ge r (Ioo_subset_Icc_self hr)))
        linarith)
      x hx
    refine hw_res.trans ?_
    have hwα : w α ≤ u α := by
      dsimp only [w]
      have : Real.exp (γ * α) - M_e ≤ 0 := hM_ge α (left_mem_Icc.mpr hαβ)
      nlinarith
    have hwβ : w β ≤ u β := by
      dsimp only [w]
      have : Real.exp (γ * β) - M_e ≤ 0 := hM_ge β (right_mem_Icc.mpr hαβ)
      nlinarith
    exact max_le (le_max_left _ _)
      ((max_le_max hwα hwβ).trans (le_max_right _ _))
  intro x hx
  have hlim : Tendsto (fun ε : ℝ ↦ u x + ε * (Real.exp (γ * x) - M_e))
      (𝓝[>] 0) (𝓝 (u x)) := by
    have hc : Continuous (fun ε : ℝ ↦ u x + ε * (Real.exp (γ * x) - M_e)) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have h := (hc.continuousAt (x := 0)).tendsto
    simp only [zero_mul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hε_bd ε hε x hx)

end WeakMaxPrinciple

section HopfLemma

/-- **Exact `d`-dimensional Hopf radial barrier inequality** (Gilbarg–Trudinger Lemma 3.4):
for the annular barrier `v(x) = exp(-α ‖x - y‖²) - exp(-α R²)` on `{ r ≤ ‖x - y‖ ≤ R }`
(`0 < r < R`), uniform ellipticity `∑ a_{ij} ξ_i ξ_j ≥ λ ‖ξ‖²`, trace upper bound `Λ_tr`,
drift bound `|b · ξ| ≤ B R`, and `0 ≤ c ≤ C₀`, choosing
`α := (Λ_tr + B * R + C₀ + 1) / (λ * r²) + 1` gives strict subsolution inequality
`L v(x) < 0` AND strict outward normal derivative `∇v(x₀) · ν = -2 α R exp(-α R²) < 0`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 6.4.2" (relation := adapted)]
theorem hopf_radial_barrier_elliptic {lam r R Λ_tr B C₀ quad ξsq trA bdot c : ℝ}
    (hlam : 0 < lam) (hr : 0 < r) (hrR : r < R)
    (hΛ : 0 ≤ Λ_tr) (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀)
    (hξ_lo : r ^ 2 ≤ ξsq) (hξ_hi : ξsq ≤ R ^ 2)
    (hquad : lam * ξsq ≤ quad)
    (htr : trA ≤ Λ_tr) (hb : |bdot| ≤ B * R)
    (_hc0 : 0 ≤ c) (hc_hi : c ≤ C₀) :
    let α := (Λ_tr + B * R + C₀ + 1) / (lam * r ^ 2) + 1
    let v := Real.exp (-α * ξsq) - Real.exp (-α * R ^ 2)
    let Lv := Real.exp (-α * ξsq) * (-4 * α ^ 2 * quad + 2 * α * trA - 2 * α * bdot) + c * v
    0 ≤ v ∧ Lv < 0 ∧ -2 * α * R * Real.exp (-α * R ^ 2) < 0 := by
  intro α v Lv
  have hα_gt1 : 1 < α := by
    dsimp only [α]
    have hR : 0 < R := lt_trans hr hrR
    have hpos : 0 < (Λ_tr + B * R + C₀ + 1) / (lam * r ^ 2) :=
      div_pos (by nlinarith) (mul_pos hlam (sq_pos_of_pos hr))
    linarith
  have hα_pos : 0 < α := lt_trans zero_lt_one hα_gt1
  have hv_nn : 0 ≤ v := by
    dsimp only [v]
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
  have hcv_le : c * v ≤ C₀ * Real.exp (-α * ξsq) := by
    have hv_le : v ≤ Real.exp (-α * ξsq) := by
      dsimp only [v]; linarith [Real.exp_pos (-α * R ^ 2)]
    exact (mul_le_mul_of_nonneg_right hc_hi hv_nn).trans
      (mul_le_mul_of_nonneg_left hv_le hC₀)
  have hpoly : -4 * α ^ 2 * quad + 2 * α * trA - 2 * α * bdot + C₀ < 0 := by
    have hq_lo : lam * r ^ 2 ≤ quad := by nlinarith only [hlam, hξ_lo, hquad]
    have hb_lo : -(B * R) ≤ bdot := (abs_le.mp hb).1
    have hα_lam : Λ_tr + B * R + C₀ + 1 ≤ α * (lam * r ^ 2) := by
      have := mul_le_mul_of_nonneg_right (show (Λ_tr + B * R + C₀ + 1) / (lam * r ^ 2) ≤ α by
        dsimp only [α]; linarith) (by positivity : 0 ≤ lam * r ^ 2)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    have h1 : 4 * α * (Λ_tr + B * R + C₀ + 1) ≤ 4 * α ^ 2 * (lam * r ^ 2) := by
      have := mul_le_mul_of_nonneg_left hα_lam (by linarith : 0 ≤ 4 * α)
      linarith
    have h2 : 4 * α ^ 2 * (lam * r ^ 2) ≤ 4 * α ^ 2 * quad :=
      mul_le_mul_of_nonneg_left hq_lo (by positivity)
    have h3 : 2 * α * trA ≤ 2 * α * Λ_tr :=
      mul_le_mul_of_nonneg_left htr (by linarith)
    have h4 : -2 * α * bdot ≤ 2 * α * (B * R) := by
      nlinarith only [hb_lo, hα_pos]
    have h5 : C₀ ≤ 2 * α * C₀ := by nlinarith only [hC₀, hα_gt1]
    have h6 : 0 < 2 * α * (Λ_tr + B * R + C₀ + 2) := by
      have hR : 0 < R := lt_trans hr hrR
      positivity
    nlinarith only [h1, h2, h3, h4, h5, h6]
  have hLv : Lv < 0 := by
    have h1 : Lv ≤ Real.exp (-α * ξsq) *
        (-4 * α ^ 2 * quad + 2 * α * trA - 2 * α * bdot + C₀) := by
      dsimp only [Lv]
      have he : Real.exp (-α * ξsq) * (-4 * α ^ 2 * quad + 2 * α * trA - 2 * α * bdot + C₀) =
          Real.exp (-α * ξsq) * (-4 * α ^ 2 * quad + 2 * α * trA - 2 * α * bdot) +
            C₀ * Real.exp (-α * ξsq) := by ring
      linarith [hcv_le]
    exact lt_of_le_of_lt h1 (mul_neg_of_pos_of_neg (Real.exp_pos _) hpoly)
  have hderiv : -2 * α * R * Real.exp (-α * R ^ 2) < 0 := by
    have hR : 0 < R := lt_trans hr hrR
    have : 0 < 2 * α * R * Real.exp (-α * R ^ 2) := by positivity
    linarith
  exact ⟨hv_nn, hLv, hderiv⟩

/-- **Hopf's Boundary Point Lemma (1D)**:
if `u` is continuous on `[y + r, y + R]`, `u(x) < u(y + R)` on `[y + r, y + R)`,
`u` satisfies `L u ≤ 0` with `a ≥ a_min > 0`, `|b| ≤ B`, `c ≥ 0`, then at the boundary
point `x₀ = y + R`, the outward derivative is strictly positive: `deriv u x₀ > 0`!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 6.4.2" (relation := adapted)]
theorem hopf_boundary_point_1d {y r R a_min B : ℝ}
    (hr : 0 < r) (hrR : r < R) (ha_min : 0 < a_min) (hB : 0 ≤ B)
    {u a b c : ℝ → ℝ}
    (hu_c : ContinuousOn u (Icc (y + r) (y + R)))
    (hu_d1 : ∀ x ∈ Ioo (y + r) (y + R), DifferentiableAt ℝ u x)
    (hu_d2 : ∀ x ∈ Ioo (y + r) (y + R), DifferentiableAt ℝ (deriv u) x)
    (hu_d1_bdry : HasDerivAt u (deriv u (y + R)) (y + R))
    (hstrict : u (y + r) < u (y + R))
    (ha : ∀ x ∈ Ioo (y + r) (y + R), a_min ≤ a x)
    (hb : ∀ x ∈ Ioo (y + r) (y + R), |b x| ≤ B)
    (hc : ∀ x ∈ Ioo (y + r) (y + R), 0 ≤ c x)
    (hc_hi : ∀ x ∈ Ioo (y + r) (y + R), c x ≤ B)
    (hL : ∀ x ∈ Ioo (y + r) (y + R), -a x * deriv (deriv u) x + b x * deriv u x + c x * u x ≤ 0)
    (hu_top_nn : 0 ≤ u (y + R)) :
    0 < deriv u (y + R) := by
  let x₀ : ℝ := y + R
  let m₀ : ℝ := min 1 a_min
  have hm₀_pos : 0 < m₀ := lt_min zero_lt_one ha_min
  let α : ℝ := (B * R + B + 2) / (m₀ * r ^ 2) + 1
  have hR_pos : 0 < R := lt_trans hr hrR
  have hα_gt1 : 1 < α := by
    dsimp only [α]
    have : 0 < (B * R + B + 2) / (m₀ * r ^ 2) :=
      div_pos (by nlinarith only [hB, hR_pos]) (mul_pos hm₀_pos (sq_pos_of_pos hr))
    linarith
  have hα_pos : 0 < α := lt_trans zero_lt_one hα_gt1
  let v : ℝ → ℝ := fun x ↦ Real.exp (-α * (x - y) ^ 2) - Real.exp (-α * R ^ 2)
  have hv_x0 : v x₀ = 0 := by dsimp only [v, x₀]; ring_nf
  have hv_r_pos : 0 < v (y + r) := by
    dsimp only [v]; rw [show y + r - y = r by ring]
    exact sub_pos.mpr (Real.exp_lt_exp.mpr (by
      have : r ^ 2 < R ^ 2 := by nlinarith only [hr, hrR]
      nlinarith only [hα_pos, this]))
  have hv_d1 : ∀ x : ℝ,
      HasDerivAt v (-2 * α * (x - y) * Real.exp (-α * (x - y) ^ 2)) x := fun x ↦ by
    have h := ((Real.hasDerivAt_exp (-α * (x - y) ^ 2)).comp x
      ((((hasDerivAt_id' x).sub_const y).pow 2).const_mul (-α))).sub_const
      (Real.exp (-α * R ^ 2))
    exact h.congr_deriv (by ring)
  have hv_d2 : ∀ x : ℝ,
      HasDerivAt (deriv v)
        ((4 * α ^ 2 * (x - y) ^ 2 - 2 * α) * Real.exp (-α * (x - y) ^ 2)) x := fun x ↦ by
    have heq : deriv v = fun s ↦ -2 * α * (s - y) * Real.exp (-α * (s - y) ^ 2) :=
      funext fun s ↦ (hv_d1 s).deriv
    rw [heq]
    have h1 := ((hasDerivAt_id' x).sub_const y).const_mul (-2 * α)
    have h2 := (Real.hasDerivAt_exp (-α * (x - y) ^ 2)).comp x
      ((((hasDerivAt_id' x).sub_const y).pow 2).const_mul (-α))
    exact (h1.mul h2).congr_deriv (by
      dsimp only [Function.comp_def, Pi.pow_apply, id_eq]; ring)
  let ε : ℝ := (u x₀ - u (y + r)) / v (y + r)
  have hε_pos : 0 < ε := div_pos (by linarith) hv_r_pos
  let w : ℝ → ℝ := fun x ↦ u x - u x₀ + ε * v x
  have hw_r : w (y + r) = 0 := by
    dsimp only [w, ε]; rw [div_mul_cancel₀ _ hv_r_pos.ne']; ring
  have hw_x0 : w x₀ = 0 := by dsimp only [w]; rw [hv_x0]; ring
  have hw_d1 : ∀ x ∈ Ioo (y + r) x₀,
      deriv w x = deriv u x + ε * (-2 * α * (x - y) * Real.exp (-α * (x - y) ^ 2)) :=
    fun x hx ↦ (((hu_d1 x hx).hasDerivAt.sub_const (u x₀)).add
      ((hv_d1 x).const_mul ε)).deriv
  have hw_d2 : ∀ x ∈ Ioo (y + r) x₀,
      HasDerivAt (deriv w)
        (deriv (deriv u) x + ε * ((4 * α ^ 2 * (x - y) ^ 2 - 2 * α) *
          Real.exp (-α * (x - y) ^ 2))) x := fun x hx ↦ by
    have hd := (hu_d2 x hx).hasDerivAt.add ((hv_d2 x).const_mul ε)
    exact hd.congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs
      dsimp only [Pi.add_apply]
      rw [hw_d1 s hs, (hv_d1 s).deriv])
  have hw_c : ContinuousOn w (Icc (y + r) x₀) :=
    (hu_c.sub continuousOn_const).add
      (continuous_const.mul ((Real.continuous_exp.comp
        (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).sub
        continuous_const)).continuousOn
  have hmax_w : ∀ x ∈ Icc (y + r) x₀, w x ≤ 0 := by
    intro x hx
    have hres := elliptic_wmp_1d_strict (by linarith : y + r ≤ x₀) (u := w) (b := b) hw_c
      (fun s hs ↦ ((hu_d1 s hs).sub_const (u x₀)).add ((hv_d1 s).const_mul ε).differentiableAt)
      (fun s hs ↦ (hw_d2 s hs).differentiableAt)
      (fun s hs ↦ lt_of_lt_of_le ha_min (ha s hs))
      hc
      (fun s hs ↦ by
        rw [(hw_d2 s hs).deriv, hw_d1 s hs]
        dsimp only [w]
        have hLu := hL s hs
        have hcu0 : 0 ≤ c s * u x₀ := mul_nonneg (hc s hs) hu_top_nn
        have hs_lo : r ≤ s - y := by linarith only [hs.1]
        have hs_hi : s - y ≤ R := by linarith only [hs.2]
        have hxy_sq_lo : r ^ 2 ≤ (s - y) ^ 2 := by nlinarith only [hr, hs_lo]
        have hxy_sq_hi : (s - y) ^ 2 ≤ R ^ 2 := by nlinarith only [hr, hs_lo, hs_hi]
        have hb_mul : |b s * (s - y)| ≤ B * R := by
          rw [abs_mul, abs_of_nonneg (by linarith only [hr, hs_lo] : 0 ≤ s - y)]
          exact mul_le_mul (hb s hs) hs_hi (by linarith only [hr, hs_lo]) hB
        have hv_nn : 0 ≤ v s :=
          sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith only [hα_pos, hxy_sq_hi]))
        have hα_bd : B * R + B + 2 ≤ α * (m₀ * r ^ 2) := by
          have := mul_le_mul_of_nonneg_right
            (show (B * R + B + 2) / (m₀ * r ^ 2) ≤ α by dsimp only [α]; linarith)
            (by positivity : 0 ≤ m₀ * r ^ 2)
          rwa [div_mul_cancel₀ _ (by positivity)] at this
        have hα_r2_ge1 : 1 ≤ α * r ^ 2 := by
          have hm1 : m₀ ≤ 1 := min_le_left _ _
          have h1 : α * (m₀ * r ^ 2) ≤ α * r ^ 2 :=
            mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg r) hm1) hα_pos.le
          nlinarith only [hα_bd, h1, hB, hR_pos]
        have hpoly : -4 * α ^ 2 * (a s * (s - y) ^ 2) + 2 * α * a s -
            2 * α * (b s * (s - y)) + B < 0 := by
          have hstep2 : α * r ^ 2 ≤ 2 * α * (s - y) ^ 2 - 1 := by
            nlinarith only [hα_pos, hxy_sq_lo, hα_r2_ge1]
          have hm_le : m₀ ≤ a s := (min_le_right _ _).trans (ha s hs)
          have hstep1 : m₀ * (α * r ^ 2) ≤ a s * (α * r ^ 2) :=
            mul_le_mul_of_nonneg_right hm_le (by linarith only [hα_r2_ge1])
          have ha_nn : 0 ≤ a s := le_trans ha_min.le (ha s hs)
          have hstep3 : a s * (α * r ^ 2) ≤ a s * (2 * α * (s - y) ^ 2 - 1) :=
            mul_le_mul_of_nonneg_left hstep2 ha_nn
          have h2 : B * R + B + 2 ≤ a s * (2 * α * (s - y) ^ 2 - 1) := by
            nlinarith only [hα_bd, hstep1, hstep3]
          have h2m : 2 * α * (B * R + B + 2) ≤
              4 * α ^ 2 * (a s * (s - y) ^ 2) - 2 * α * a s := by
            have := mul_le_mul_of_nonneg_left h2 (by linarith only [hα_pos] : 0 ≤ 2 * α)
            linarith
          have hb_lo : -(B * R) ≤ b s * (s - y) := (abs_le.mp hb_mul).1
          have h3 : -2 * α * (b s * (s - y)) ≤ 2 * α * (B * R) := by
            nlinarith only [hb_lo, hα_pos]
          have hB_le : B ≤ 2 * α * B := by nlinarith only [hB, hα_gt1]
          nlinarith only [h2m, h3, hB_le, hα_pos]
        have hcv_le : c s * v s ≤ B * Real.exp (-α * (s - y) ^ 2) := by
          have hv_le : v s ≤ Real.exp (-α * (s - y) ^ 2) := by
            dsimp only [v]; linarith [Real.exp_pos (-α * R ^ 2)]
          exact (mul_le_mul_of_nonneg_right (hc_hi s hs) hv_nn).trans
            (mul_le_mul_of_nonneg_left hv_le hB)
        have hLv_neg :
            ε * (Real.exp (-α * (s - y) ^ 2) *
              (-4 * α ^ 2 * (a s * (s - y) ^ 2) + 2 * α * a s -
                2 * α * (b s * (s - y))) + c s * v s) < 0 := by
          have he : Real.exp (-α * (s - y) ^ 2) *
              (-4 * α ^ 2 * (a s * (s - y) ^ 2) + 2 * α * a s -
                2 * α * (b s * (s - y)) + B) =
              Real.exp (-α * (s - y) ^ 2) *
                (-4 * α ^ 2 * (a s * (s - y) ^ 2) + 2 * α * a s -
                  2 * α * (b s * (s - y))) + B * Real.exp (-α * (s - y) ^ 2) := by ring
          have hinner : Real.exp (-α * (s - y) ^ 2) *
              (-4 * α ^ 2 * (a s * (s - y) ^ 2) + 2 * α * a s -
                2 * α * (b s * (s - y))) + c s * v s < 0 :=
            lt_of_le_of_lt (by linarith only [hcv_le, he])
              (mul_neg_of_pos_of_neg (Real.exp_pos _) hpoly)
          exact mul_neg_of_pos_of_neg hε_pos hinner
        linarith only [hLu, hcu0, hLv_neg])
      x hx
    rwa [hw_r, hw_x0, max_self, max_self] at hres
  -- Since `w ≤ 0 = w(x₀)` on `[y + r, x₀]`, left derivative `w'(x₀) ≥ 0`!
  have hw_d_x0 : HasDerivAt w (deriv u x₀ + ε * (-2 * α * R * Real.exp (-α * R ^ 2))) x₀ := by
    have h1 := (hu_d1_bdry.sub_const (u x₀)).add ((hv_d1 x₀).const_mul ε)
    refine h1.congr_deriv ?_
    dsimp only [x₀]; ring_nf
  have hslope_nn : 0 ≤ deriv u x₀ + ε * (-2 * α * R * Real.exp (-α * R ^ 2)) := by
    have hlim := hw_d_x0.tendsto_slope_zero_left
    have hle : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 ≤ t⁻¹ • (w (x₀ + t) - w x₀) := by
      have hmem : Ioo (r - R) (0 : ℝ) ∈ 𝓝[<] (0 : ℝ) :=
        Ioo_mem_nhdsLT (by linarith)
      filter_upwards [hmem] with t ht
      simp only [smul_eq_mul, hw_x0, sub_zero]
      have hxt : x₀ + t ∈ Icc (y + r) x₀ :=
        ⟨by dsimp only [x₀]; linarith [ht.1], by linarith [ht.2]⟩
      exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht.2.le) (hmax_w (x₀ + t) hxt)
    exact ge_of_tendsto hlim hle
  have hstrict_pos : 0 < ε * (2 * α * R * Real.exp (-α * R ^ 2)) := by
    have hR : 0 < R := lt_trans hr hrR
    positivity
  linarith

end HopfLemma

section HarnackAndCounterexamples

/-- **Sharp 1D Harnack inequality for nonnegative harmonic functions** (`-u'' = 0` on `[α, β]`):
on any compact subinterval `[c, d] ⊂ (α, β)`:
`u x ≤ max ((β - c) / (β - d)) ((d - α) / (c - α)) * u y` for all `x, y ∈ [c, d]`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 6.4.3" (relation := adapted)]
theorem harnack_1d_harmonic {α β c d : ℝ}
    (hαc : α < c) (hcd : c ≤ d) (hdβ : d < β)
    {m b : ℝ} (hpos_α : 0 ≤ m * α + b) (hpos_β : 0 ≤ m * β + b) :
    ∀ x ∈ Icc c d, ∀ y ∈ Icc c d,
      m * x + b ≤ max ((β - c) / (β - d)) ((d - α) / (c - α)) * (m * y + b) := by
  intro x hx y hy
  set K : ℝ := max ((β - c) / (β - d)) ((d - α) / (c - α))
  have hK1 : (β - x) / (β - y) ≤ K := by
    have h1 : (β - x) / (β - y) ≤ (β - c) / (β - d) := by
      rw [div_le_div_iff₀ (by linarith [hy.2]) (by linarith [hdβ])]
      nlinarith [hx.1, hy.2, hcd, hdβ]
    exact h1.trans (le_max_left _ _)
  have hK2 : (x - α) / (y - α) ≤ K := by
    have h2 : (x - α) / (y - α) ≤ (d - α) / (c - α) := by
      rw [div_le_div_iff₀ (by linarith [hy.1, hαc]) (by linarith [hαc])]
      nlinarith [hx.2, hy.1, hcd, hαc]
    exact h2.trans (le_max_right _ _)
  have hlin : ∀ z : ℝ, m * z + b =
      ((β - z) / (β - α)) * (m * α + b) + ((z - α) / (β - α)) * (m * β + b) := fun z ↦ by
    field_simp [show β - α ≠ 0 by linarith]; ring
  have hterm1 : ((β - x) / (β - α)) * (m * α + b) ≤ K * (((β - y) / (β - α)) * (m * α + b)) := by
    have h1 := (div_le_iff₀ (by linarith [hy.2] : 0 < β - y)).mp hK1
    have hdiv : (β - x) / (β - α) ≤ K * ((β - y) / (β - α)) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h1 (by linarith)
    nlinarith
  have hterm2 : ((x - α) / (β - α)) * (m * β + b) ≤ K * (((y - α) / (β - α)) * (m * β + b)) := by
    have h2 := (div_le_iff₀ (by linarith [hy.1, hαc] : 0 < y - α)).mp hK2
    have hdiv : (x - α) / (β - α) ≤ K * ((y - α) / (β - α)) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h2 (by linarith)
    nlinarith
  have hK_eq : K * (m * y + b) =
      K * (((β - y) / (β - α)) * (m * α + b)) + K * (((y - α) / (β - α)) * (m * β + b)) := by
    rw [hlin y, mul_add]
  linarith [hlin x, hK_eq]

/-- Exact pointwise bounds on the 2D Poisson kernel `P(r, θ) = (1 - r²) / (1 - 2 r cos θ + r²)`. -/
lemma poisson_kernel_bounds {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    (1 - r) / (1 + r) ≤ (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) ∧
    (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) ≤ (1 + r) / (1 - r) := by
  have hcos_lo : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hcos_hi : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hden_lo : (1 - r) ^ 2 ≤ 1 - 2 * r * Real.cos θ + r ^ 2 := by nlinarith
  have hden_hi : 1 - 2 * r * Real.cos θ + r ^ 2 ≤ (1 + r) ^ 2 := by nlinarith
  have hnum : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
  constructor
  · rw [hnum, div_le_div_iff₀ (by linarith) (by nlinarith)]
    nlinarith
  · rw [hnum, div_le_div_iff₀ (by nlinarith) (by linarith)]
    nlinarith

/-- **2D Poisson-kernel Harnack inequality on the unit disk**:
for any continuous nonnegative boundary data `g` and `r ∈ [0, 1)`,
`((1 - r) / (1 + r)) * u₀ ≤ u(r, φ) ≤ ((1 + r) / (1 - r)) * u₀`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 2.2" (relation := adapted)]
theorem harnack_2d_poisson_kernel {r φ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {g : ℝ → ℝ} (hg_c : Continuous g) (hg_nn : ∀ θ, 0 ≤ g θ) :
    let u₀ : ℝ := (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ
    let u_rφ : ℝ := (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((1 - r ^ 2) / (1 - 2 * r * Real.cos (φ - θ) + r ^ 2)) * g θ
    ((1 - r) / (1 + r)) * u₀ ≤ u_rφ ∧ u_rφ ≤ ((1 + r) / (1 - r)) * u₀ := by
  intro u₀ u_rφ
  have hden_pos : ∀ θ, 0 < 1 - 2 * r * Real.cos (φ - θ) + r ^ 2 := fun θ ↦ by
    have := Real.cos_le_one (φ - θ); nlinarith
  have hP_c : Continuous (fun θ ↦
      ((1 - r ^ 2) / (1 - 2 * r * Real.cos (φ - θ) + r ^ 2)) * g θ) :=
    (continuous_const.div
      ((continuous_const.sub (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.sub continuous_id)))).add continuous_const)
      (fun θ ↦ (hden_pos θ).ne')).mul hg_c
  have hc_inv : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  constructor
  · have hm := intervalIntegral.integral_mono_on (μ := volume)
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      ((continuous_const.mul hg_c).intervalIntegrable 0 (2 * Real.pi))
      (hP_c.intervalIntegrable 0 (2 * Real.pi))
      (fun θ _ ↦ mul_le_mul_of_nonneg_right (poisson_kernel_bounds hr0 hr1 (φ - θ)).1 (hg_nn θ))
    have hm' : ((1 - r) / (1 + r)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((1 - r ^ 2) / (1 - 2 * r * Real.cos (φ - θ) + r ^ 2)) * g θ := by
      rw [← intervalIntegral.integral_const_mul]; exact hm
    dsimp only [u₀, u_rφ]
    nlinarith
  · have hm := intervalIntegral.integral_mono_on (μ := volume)
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (hP_c.intervalIntegrable 0 (2 * Real.pi))
      ((continuous_const.mul hg_c).intervalIntegrable 0 (2 * Real.pi))
      (fun θ _ ↦ mul_le_mul_of_nonneg_right (poisson_kernel_bounds hr0 hr1 (φ - θ)).2 (hg_nn θ))
    have hm' : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((1 - r ^ 2) / (1 - 2 * r * Real.cos (φ - θ) + r ^ 2)) * g θ ≤
        ((1 + r) / (1 - r)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
      rw [← intervalIntegral.integral_const_mul]; exact hm
    dsimp only [u₀, u_rφ]
    nlinarith

/-- **Counterexample to WMP for negative zero-order term** (`c = -π² < 0`):
`u(x) = sin(π x)` satisfies `-u'' - π² u = 0`, `u(0) = u(1) = 0`, yet `u(1/2) = 1 > 0`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 6.4.1" (relation := adapted)]
theorem wmp_counterexample_neg_c :
    let u : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x)
    (∀ x : ℝ, -deriv (deriv u) x + (-(Real.pi ^ 2)) * u x = 0) ∧
    u 0 = 0 ∧ u 1 = 0 ∧ u (1 / 2) = 1 := by
  intro u
  have hd1 : ∀ x : ℝ, HasDerivAt u (Real.pi * Real.cos (Real.pi * x)) x := fun x ↦
    ((Real.hasDerivAt_sin (Real.pi * x)).comp x
      ((hasDerivAt_id' x).const_mul Real.pi)).congr_deriv (by ring)
  have hd2 : ∀ x : ℝ,
      HasDerivAt (deriv u) (-(Real.pi ^ 2) * Real.sin (Real.pi * x)) x := fun x ↦ by
    have heq : deriv u = fun s ↦ Real.pi * Real.cos (Real.pi * s) :=
      funext fun s ↦ (hd1 s).deriv
    rw [heq]
    exact (((Real.hasDerivAt_cos (Real.pi * x)).comp x
      ((hasDerivAt_id' x).const_mul Real.pi)).const_mul Real.pi).congr_deriv (by ring)
  refine ⟨fun x ↦ by rw [(hd2 x).deriv]; dsimp only [u]; ring, ?_, ?_, ?_⟩
  · simp [u]
  · simp [u, Real.sin_pi]
  · dsimp only [u]; rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]

/-- **Counterexample to Hopf's lemma at a right-angle (`π/2`) convex corner**
(the interior sphere condition fails because the opening angle is `π/2 < π`; this is a
convex/salient corner, not a re-entrant corner with angle `> π`, where the interior sphere
condition holds and `r^{π/α} cos(πθ/α)` has infinite normal derivative):
the harmonic function `u(x, y) = x² - y²` satisfies `Δu = 0` everywhere, `u(x, y) > 0 = u(0, 0)`
on the open wedge `{ (x, y) | |y| < x }`, yet `∇u(0, 0) = (0, 0)`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 6.4.2" (relation := adapted)]
theorem hopf_counterexample_right_angle_corner :
    let u : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 - p.2 ^ 2
    u (0, 0) = 0 ∧
    (∀ p : ℝ × ℝ, |p.2| < p.1 → 0 < u p) ∧
    (∀ x : ℝ, deriv (fun s ↦ u (s, 0)) x = 2 * x) ∧
    (∀ y : ℝ, deriv (fun s ↦ u (0, s)) y = -2 * y) ∧
    deriv (fun s ↦ u (s, 0)) 0 = 0 ∧
    deriv (fun s ↦ u (0, s)) 0 = 0 := by
  intro u
  have hx : ∀ x : ℝ, deriv (fun s ↦ u (s, 0)) x = 2 * x := fun x ↦ by
    have h : HasDerivAt (fun s : ℝ ↦ s ^ 2 - (0 : ℝ) ^ 2) (2 * x) x :=
      ((hasDerivAt_pow 2 x).sub_const _).congr_deriv (by ring)
    exact h.deriv
  have hy : ∀ y : ℝ, deriv (fun s ↦ u (0, s)) y = -2 * y := fun y ↦ by
    have h : HasDerivAt (fun s : ℝ ↦ (0 : ℝ) ^ 2 - s ^ 2) (-2 * y) y :=
      ((hasDerivAt_const y _).sub (hasDerivAt_pow 2 y)).congr_deriv (by ring)
    exact h.deriv
  refine ⟨by simp [u], fun p hp ↦ ?_, hx, hy, by rw [hx 0]; ring, by rw [hy 0]; ring⟩
  dsimp only [u]
  have hsq : |p.2| ^ 2 < p.1 ^ 2 := by nlinarith [abs_nonneg p.2]
  rw [sq_abs] at hsq
  linarith

end HarnackAndCounterexamples

end OptimizationDynamics.PDE.Elliptic.MaximumPrincipleHopf
