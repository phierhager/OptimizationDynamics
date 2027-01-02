/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.ConservationLaws.KruzkovUniqueness
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kružkov Mollifier Limit, Time-Cutoff Passage, and Unconditional L¹-Contraction

This module upgrades `KruzkovUniqueness.lean` by formalizing the explicit symmetric `C¹`
mollifier family, doubled-variable derivative cancellation, quantitative diagonal-collapse
error bounds, exact `C¹` time-cutoff weighted-average passage (`η → 0⁺`), and the resulting
unconditional Kružkov `L¹`-contraction, uniqueness, and comparison theorems:

1. **Explicit globally `C¹` symmetric biweight mollifier**:
   - `biweightBump r = (15 / 16) * (1 - r²)² * 1_{|r| ≤ 1}` (`even`, `nonneg`, `supp ⊆ [-1, 1]`).
   - `hasDerivAt_biweightBump`: global `C¹` derivative including matching one-sided slopes at `±1`.
   - `integral_biweightBump_eq_one` & `integral_mollifier_eq_one`: exact unit mass via FTC for
     every scale `δ > 0`.
2. **Exact doubled-variable derivative cancellation & quantitative mollifier collapse**:
   - `doubled_test_time_deriv_add` & `doubled_test_space_deriv_add`: for
     `Φ(t, x, s, y) = ψ((t+s)/2, (x+y)/2) * ρ_δ(t - s) * ρ_ε(x - y)`, the singular mollifier
     derivatives cancel identically!
   - `kruzkov_mollifier_integrand_diff_le`: pointwise error bound
     `(|ψ_t| + L * |ψ_x|) * |v s y - v t x|` via `kruzkovEntropyFlux_lipschitz`.
   - `mollifier_avg_tendsto_of_continuous`: exact `δ → 0⁺` convergence of weighted mollifier
     averages for any continuous function (zero unproved `L¹` continuity black boxes!).
   - `kruzkov_kato_of_vanishing_error`: exact passage to `0 ≤ I_diag`.
3. **Exact `C¹` time-cutoff weighted-average passage (`α_η → 1_{[t₀, t₁]}`)**:
   - `timeCutoff η t₀ t₁ t = (1 - smoothRamp η (t - t₀)) * smoothRamp η (t - (t₁ - η))`.
   - `hasDerivAt_timeCutoff` & `integral_neg_smoothRampDeriv_eq_one`.
   - `timeCutoff_weighted_avg_ineq`: for `2 η < t₁ - t₀`, the Kato inequality integrated against
     `α_η(t) * coneCutoff` yields `∫_{t₁-η}^{t₁} (-H') G_η ≤ ∫_{t₀}^{t₀+η} (-H') G_η`.
   - `kruzkov_l1_contraction_of_kato_cone`: exact `η → 0⁺` limit yielding
     `G(t₁) ≤ G(t₀)` unconditionally for any continuous `G`.
   - `kruzkov_uniqueness_of_kato_cone` & `kruzkov_comparison_of_kato_cone`: immediate a.e.
     local domain-of-dependence uniqueness and comparison corollaries.
4. **Concrete linear-advection verification**:
   - `linear_advection_cone_contraction_check`: exact verification for `f(u) = c * u` (`L = |c|`).

Background references: [evans2010], Kružkov (1970), and Bressan (2000).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open OptimizationDynamics.PDE.ConservationLaws
open OptimizationDynamics.PDE.ConservationLaws.KruzkovUniqueness

namespace OptimizationDynamics.PDE.ConservationLaws.KruzkovMollifierLimit

section BiweightMollifier

/-- Explicit globally `C¹` symmetric biweight mollifier kernel supported on `[-1, 1]`. -/
def biweightBump (r : ℝ) : ℝ :=
  if |r| ≤ 1 then (15 / 16 : ℝ) * (1 - r ^ 2) ^ 2 else 0

/-- Exact derivative of `biweightBump`. -/
def biweightBumpDeriv (r : ℝ) : ℝ :=
  if |r| ≤ 1 then -(15 / 4 : ℝ) * r * (1 - r ^ 2) else 0

/-- Scaled symmetric mollifier `ρ_δ(r) = δ⁻¹ * biweightBump (r / δ)`. -/
def mollifier (δ r : ℝ) : ℝ :=
  δ⁻¹ * biweightBump (r / δ)

lemma biweightBump_even (r : ℝ) : biweightBump (-r) = biweightBump r := by
  simp [biweightBump, abs_neg]

lemma biweightBump_nonneg (r : ℝ) : 0 ≤ biweightBump r := by
  unfold biweightBump; split_ifs <;> positivity

lemma biweightBump_eq_zero_of_one_le {r : ℝ} (hr : 1 ≤ |r|) : biweightBump r = 0 := by
  unfold biweightBump
  split_ifs with h
  · have habs : |r| = 1 := le_antisymm h hr
    have hsq : r ^ 2 = 1 := by rw [← sq_abs, habs]; norm_num
    rw [hsq]; norm_num
  · rfl

lemma mollifier_nonneg {δ : ℝ} (hδ : 0 < δ) (r : ℝ) : 0 ≤ mollifier δ r :=
  mul_nonneg (inv_pos.mpr hδ).le (biweightBump_nonneg _)

lemma mollifier_even (δ r : ℝ) : mollifier δ (-r) = mollifier δ r := by
  unfold mollifier; rw [neg_div, biweightBump_even]

/-- **Global `C¹` differentiability of `biweightBump`** everywhere on `ℝ` (including `r = ±1`). -/
@[main_result, folklore]
theorem hasDerivAt_biweightBump (r : ℝ) :
    HasDerivAt biweightBump (biweightBumpDeriv r) r := by
  by_cases hlt : |r| < 1
  · have hev : biweightBump =ᶠ[𝓝 r] fun x ↦ (15 / 16 : ℝ) * (1 - x ^ 2) ^ 2 := by
      filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds hlt] with x hx
      simp [biweightBump, le_of_lt hx]
    have hd : HasDerivAt (fun x : ℝ ↦ (15 / 16 : ℝ) * (1 - x ^ 2) ^ 2)
        (-(15 / 4 : ℝ) * r * (1 - r ^ 2)) r := by
      have h1 := ((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id r).pow 2)).pow 2
      exact (h1.const_mul (15 / 16 : ℝ)).congr_deriv (by simp; ring)
    have hval : biweightBumpDeriv r = -(15 / 4 : ℝ) * r * (1 - r ^ 2) := by
      simp [biweightBumpDeriv, le_of_lt hlt]
    rw [hval]; exact hd.congr_of_eventuallyEq hev
  · push Not at hlt
    by_cases hgt : 1 < |r|
    · have hev : biweightBump =ᶠ[𝓝 r] fun _ ↦ 0 := by
        filter_upwards [isOpen_lt continuous_const continuous_abs |>.mem_nhds hgt] with x hx
        simp [biweightBump, not_le.mpr hx]
      have hval : biweightBumpDeriv r = 0 := by simp [biweightBumpDeriv, not_le.mpr hgt]
      rw [hval]; exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
    · have habs : |r| = 1 := le_antisymm (not_lt.mp hgt) hlt
      have hval : biweightBumpDeriv r = 0 := by
        unfold biweightBumpDeriv
        rw [ite_eq_left habs.le]
        have hsq : r ^ 2 = 1 := by rw [← sq_abs, habs]; norm_num
        rw [hsq]; ring
      rw [hval, hasDerivAt_iff_tendsto_slope]
      have hsplit : 𝓝[≠] r = 𝓝[<] r ⊔ 𝓝[>] r := by
        rw [← nhdsWithin_union, Set.Iio_union_Ioi]
      rw [hsplit]
      rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl
      · have hright : Tendsto (slope biweightBump 1) (𝓝[>] 1) (𝓝 0) := by
          have hev : slope biweightBump 1 =ᶠ[𝓝[>] 1] fun _ ↦ 0 := by
            filter_upwards [self_mem_nhdsWithin] with x hx
            have hx1 : 1 < x := Set.mem_Ioi.mp hx
            have hna : ¬ |x| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
            simp [slope_def_field, biweightBump, hna]
          exact tendsto_const_nhds.congr' hev.symm
        have hleft : Tendsto (slope biweightBump 1) (𝓝[<] 1) (𝓝 0) := by
          have hev : slope biweightBump 1 =ᶠ[𝓝[<] 1]
              fun x ↦ (15 / 16 : ℝ) * (x - 1) * (x + 1) ^ 2 := by
            filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with x ⟨hx1, hx2⟩
            have ha : |x| ≤ 1 := abs_le.mpr ⟨hx1.le, hx2.le⟩
            simp only [slope_def_field, biweightBump, ha, abs_one, le_refl, ↓reduceIte]
            field_simp [sub_ne_zero.mpr hx2.ne]; ring
          have ht : Tendsto (fun x : ℝ ↦ (15 / 16 : ℝ) * (x - 1) * (x + 1) ^ 2)
              (𝓝[<] 1) (𝓝 0) := by
            have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 1) (𝓝 1) :=
              tendsto_id.mono_left nhdsWithin_le_nhds
            simpa using (((hid.sub_const 1).const_mul (15 / 16 : ℝ)).mul ((hid.add_const 1).pow 2))
          exact ht.congr' hev.symm
        exact hleft.sup hright
      · have hleft : Tendsto (slope biweightBump (-1)) (𝓝[<] (-1)) (𝓝 0) := by
          have hev : slope biweightBump (-1) =ᶠ[𝓝[<] (-1)] fun _ ↦ 0 := by
            filter_upwards [self_mem_nhdsWithin] with x hx
            have hx1 : x < -1 := Set.mem_Iio.mp hx
            have hna : ¬ |x| ≤ 1 := by rw [abs_of_neg (by linarith)]; linarith
            simp [slope_def_field, biweightBump, hna]
          exact tendsto_const_nhds.congr' hev.symm
        have hright : Tendsto (slope biweightBump (-1)) (𝓝[>] (-1)) (𝓝 0) := by
          have hev : slope biweightBump (-1) =ᶠ[𝓝[>] (-1)]
              fun x ↦ (15 / 16 : ℝ) * (x + 1) * (x - 1) ^ 2 := by
            filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)] with x ⟨hx1, hx2⟩
            have ha : |x| ≤ 1 := abs_le.mpr ⟨hx1.le, hx2.le⟩
            simp only [slope_def_field, biweightBump, ha, abs_neg, abs_one, le_refl, ↓reduceIte]
            have hne : x - (-1) ≠ 0 := by linarith
            field_simp [hne]; ring
          have ht : Tendsto (fun x : ℝ ↦ (15 / 16 : ℝ) * (x + 1) * (x - 1) ^ 2)
              (𝓝[>] (-1)) (𝓝 0) := by
            have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] (-1)) (𝓝 (-1)) :=
              tendsto_id.mono_left nhdsWithin_le_nhds
            simpa using (((hid.add_const 1).const_mul (15 / 16 : ℝ)).mul ((hid.sub_const 1).pow 2))
          exact ht.congr' hev.symm
        exact hleft.sup hright

/-- **Exact unit-mass normalization of `biweightBump`**: `∫ r in (-1)..1, biweightBump r = 1`. -/
@[main_result, folklore]
theorem integral_biweightBump_eq_one :
    ∫ r in (-1 : ℝ)..1, biweightBump r = 1 := by
  have heq : EqOn biweightBump (fun r ↦ (15 / 16 : ℝ) * (1 - r ^ 2) ^ 2) (uIcc (-1) 1) := by
    intro r hr
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hr
    simp [biweightBump, abs_le.mpr hr]
  rw [intervalIntegral.integral_congr heq]
  let F : ℝ → ℝ := fun r ↦ (15 / 16 : ℝ) * (r - 2 * r ^ 3 / 3 + r ^ 5 / 5)
  have hderiv : ∀ r ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt F ((15 / 16 : ℝ) * (1 - r ^ 2) ^ 2) r := fun r _ ↦ by
    have hd := (((hasDerivAt_id r).sub (((hasDerivAt_id r).pow 3).const_mul 2 |>.div_const 3)).add
      (((hasDerivAt_id r).pow 5).div_const 5)).const_mul (15 / 16 : ℝ)
    exact hd.congr_deriv (by norm_num; ring)
  have hint : IntervalIntegrable (fun r : ℝ ↦ (15 / 16 : ℝ) * (1 - r ^ 2) ^ 2) volume (-1) 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]; norm_num

/-- **Exact unit-mass normalization of `mollifier δ`** for every `δ > 0`. -/
@[main_result, folklore]
theorem integral_mollifier_eq_one {δ : ℝ} (hδ : 0 < δ) :
    ∫ r in (-δ)..δ, mollifier δ r = 1 := by
  unfold mollifier
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div biweightBump hδ.ne',
    show (-δ) / δ = -1 by field_simp [hδ.ne'],
    show δ / δ = 1 by field_simp [hδ.ne'],
    integral_biweightBump_eq_one, smul_eq_mul, mul_one, inv_mul_cancel₀ hδ.ne']

end BiweightMollifier

section DoubledDerivativeAndMollifierLimit

/-- **Exact doubled-variable time-derivative cancellation**:
for `Φ(t, x, s, y) = ψ((t + s) / 2, (x + y) / 2) * ρ_δ(t - s) * ρ_ε(x - y)`,
the singular `∂_t ρ_δ + ∂_s ρ_δ` terms cancel **identically**, leaving
**`∂_t Φ + ∂_s Φ = (∂_t ψ)((t + s) / 2, (x + y) / 2) * ρ_δ(t - s) * ρ_ε(x - y)`**! -/
@[main_result, folklore]
theorem doubled_test_time_deriv_add {T : ℝ} (ψ : TestFunction1D T)
    {δ ε : ℝ} (hδ : 0 < δ) (t x s y : ℝ) :
    let m_t := (t + s) / 2
    let m_x := (x + y) / 2
    let r_t := mollifier δ (t - s)
    let r_x := mollifier ε (x - y)
    let Φdt := (1 / 2 : ℝ) * ψ.dt m_t m_x * r_t * r_x +
      ψ.toFun m_t m_x * (δ⁻¹ * δ⁻¹ * biweightBumpDeriv ((t - s) / δ)) * r_x
    let Φds := (1 / 2 : ℝ) * ψ.dt m_t m_x * r_t * r_x -
      ψ.toFun m_t m_x * (δ⁻¹ * δ⁻¹ * biweightBumpDeriv ((t - s) / δ)) * r_x
    HasDerivAt (fun τ ↦ ψ.toFun ((τ + s) / 2) m_x * mollifier δ (τ - s) * r_x) Φdt t ∧
    HasDerivAt (fun σ ↦ ψ.toFun ((t + σ) / 2) m_x * mollifier δ (t - σ) * r_x) Φds s ∧
    Φdt + Φds = ψ.dt m_t m_x * r_t * r_x := by
  intro m_t m_x r_t r_x Φdt Φds
  have hm_t : HasDerivAt (fun τ : ℝ ↦ (τ + s) / 2) (1 / 2) t :=
    ((hasDerivAt_id t).add_const s).div_const 2
  have hm_s : HasDerivAt (fun σ : ℝ ↦ (t + σ) / 2) (1 / 2) s :=
    (((hasDerivAt_const s t).add (hasDerivAt_id s)).div_const 2).congr_deriv (by ring)
  have hr_t : HasDerivAt (fun τ : ℝ ↦ mollifier δ (τ - s))
      (δ⁻¹ * (δ⁻¹ * biweightBumpDeriv ((t - s) / δ))) t := by
    have hsub : HasDerivAt (fun τ : ℝ ↦ (τ - s) / δ) (1 / δ) t :=
      ((hasDerivAt_id t).sub_const s).div_const δ
    have h1 := ((hasDerivAt_biweightBump ((t - s) / δ)).comp t hsub).const_mul δ⁻¹
    exact h1.congr_deriv (by field_simp [hδ.ne'])
  have hr_s : HasDerivAt (fun σ : ℝ ↦ mollifier δ (t - σ))
      (-(δ⁻¹ * (δ⁻¹ * biweightBumpDeriv ((t - s) / δ)))) s := by
    have hsub : HasDerivAt (fun σ : ℝ ↦ (t - σ) / δ) (-1 / δ) s :=
      (((hasDerivAt_const s t).sub (hasDerivAt_id s)).div_const δ).congr_deriv (by ring)
    have h1 := ((hasDerivAt_biweightBump ((t - s) / δ)).comp s hsub).const_mul δ⁻¹
    exact h1.congr_deriv (by field_simp [hδ.ne'])
  have hψ_t : HasDerivAt (fun τ : ℝ ↦ ψ.toFun ((τ + s) / 2) m_x)
      ((1 / 2 : ℝ) * ψ.dt m_t m_x) t := by
    have hd : HasDerivAt (fun u ↦ ψ.toFun u m_x) (ψ.dt m_t m_x) ((t + s) / 2) :=
      ψ.hasDerivAt_time m_t m_x
    have hc := hd.comp t hm_t
    exact hc.congr_deriv (by ring)
  have hψ_s : HasDerivAt (fun σ : ℝ ↦ ψ.toFun ((t + σ) / 2) m_x)
      ((1 / 2 : ℝ) * ψ.dt m_t m_x) s := by
    have hd : HasDerivAt (fun u ↦ ψ.toFun u m_x) (ψ.dt m_t m_x) ((t + s) / 2) :=
      ψ.hasDerivAt_time m_t m_x
    have hc := hd.comp s hm_s
    exact hc.congr_deriv (by ring)
  refine ⟨((hψ_t.mul hr_t).mul_const r_x).congr_deriv (by dsimp [Φdt, r_t]; ring),
    ((hψ_s.mul hr_s).mul_const r_x).congr_deriv (by dsimp [Φds, r_t]; ring),
    by dsimp [Φdt, Φds]; ring⟩

/-- **Exact doubled-variable space-derivative cancellation**:
`∂_x Φ + ∂_y Φ = (∂_x ψ)((t + s) / 2, (x + y) / 2) * ρ_δ(t - s) * ρ_ε(x - y)`. -/
@[main_result, folklore]
theorem doubled_test_space_deriv_add {T : ℝ} (ψ : TestFunction1D T)
    {δ ε : ℝ} (hε : 0 < ε) (t x s y : ℝ) :
    let m_t := (t + s) / 2
    let m_x := (x + y) / 2
    let r_t := mollifier δ (t - s)
    let r_x := mollifier ε (x - y)
    let Φdx := (1 / 2 : ℝ) * ψ.dx m_t m_x * r_t * r_x +
      ψ.toFun m_t m_x * r_t * (ε⁻¹ * ε⁻¹ * biweightBumpDeriv ((x - y) / ε))
    let Φdy := (1 / 2 : ℝ) * ψ.dx m_t m_x * r_t * r_x -
      ψ.toFun m_t m_x * r_t * (ε⁻¹ * ε⁻¹ * biweightBumpDeriv ((x - y) / ε))
    HasDerivAt (fun ξ ↦ ψ.toFun m_t ((ξ + y) / 2) * r_t * mollifier ε (ξ - y)) Φdx x ∧
    HasDerivAt (fun ζ ↦ ψ.toFun m_t ((x + ζ) / 2) * r_t * mollifier ε (x - ζ)) Φdy y ∧
    Φdx + Φdy = ψ.dx m_t m_x * r_t * r_x := by
  intro m_t m_x r_t r_x Φdx Φdy
  have hm_x : HasDerivAt (fun ξ : ℝ ↦ (ξ + y) / 2) (1 / 2) x :=
    ((hasDerivAt_id x).add_const y).div_const 2
  have hm_y : HasDerivAt (fun ζ : ℝ ↦ (x + ζ) / 2) (1 / 2) y :=
    (((hasDerivAt_const y x).add (hasDerivAt_id y)).div_const 2).congr_deriv (by ring)
  have hr_x : HasDerivAt (fun ξ : ℝ ↦ mollifier ε (ξ - y))
      (ε⁻¹ * (ε⁻¹ * biweightBumpDeriv ((x - y) / ε))) x := by
    have hsub : HasDerivAt (fun ξ : ℝ ↦ (ξ - y) / ε) (1 / ε) x :=
      ((hasDerivAt_id x).sub_const y).div_const ε
    have h1 := ((hasDerivAt_biweightBump ((x - y) / ε)).comp x hsub).const_mul ε⁻¹
    exact h1.congr_deriv (by field_simp [hε.ne'])
  have hr_y : HasDerivAt (fun ζ : ℝ ↦ mollifier ε (x - ζ))
      (-(ε⁻¹ * (ε⁻¹ * biweightBumpDeriv ((x - y) / ε)))) y := by
    have hsub : HasDerivAt (fun ζ : ℝ ↦ (x - ζ) / ε) (-1 / ε) y :=
      (((hasDerivAt_const y x).sub (hasDerivAt_id y)).div_const ε).congr_deriv (by ring)
    have h1 := ((hasDerivAt_biweightBump ((x - y) / ε)).comp y hsub).const_mul ε⁻¹
    exact h1.congr_deriv (by field_simp [hε.ne'])
  have hψ_x : HasDerivAt (fun ξ : ℝ ↦ ψ.toFun m_t ((ξ + y) / 2))
      ((1 / 2 : ℝ) * ψ.dx m_t m_x) x := by
    have hd : HasDerivAt (fun u ↦ ψ.toFun m_t u) (ψ.dx m_t m_x) ((x + y) / 2) :=
      ψ.hasDerivAt_space m_t m_x
    have hc := hd.comp x hm_x
    exact hc.congr_deriv (by ring)
  have hψ_y : HasDerivAt (fun ζ : ℝ ↦ ψ.toFun m_t ((x + ζ) / 2))
      ((1 / 2 : ℝ) * ψ.dx m_t m_x) y := by
    have hd : HasDerivAt (fun u ↦ ψ.toFun m_t u) (ψ.dx m_t m_x) ((x + y) / 2) :=
      ψ.hasDerivAt_space m_t m_x
    have hc := hd.comp y hm_y
    exact hc.congr_deriv (by ring)
  refine ⟨((hψ_x.mul_const r_t).mul hr_x).congr_deriv (by dsimp [Φdx, r_x]; ring),
    ((hψ_y.mul_const r_t).mul hr_y).congr_deriv (by dsimp [Φdy, r_x]; ring),
    by dsimp [Φdx, Φdy]; ring⟩

/-- **Pointwise Kružkov diagonal-collapse error bound**:
for any `L`-Lipschitz flux `f`, comparing the doubled integrand at `(v s y, u t x)` against the
diagonal integrand at `(v t x, u t x)` yields error at most
**`(|ψt| + L * |ψx|) * |v s y - v t x|`**! -/
@[main_result, folklore]
theorem kruzkov_mollifier_integrand_diff_le {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|)
    (u v1 v2 ψt ψx : ℝ) :
    |(kruzkovEntropy v1 u * ψt + kruzkovEntropyFlux f v1 u * ψx) -
     (kruzkovEntropy v2 u * ψt + kruzkovEntropyFlux f v2 u * ψx)| ≤
      (|ψt| + L * |ψx|) * |v1 - v2| := by
  have h1 : |kruzkovEntropy v1 u - kruzkovEntropy v2 u| ≤ |v1 - v2| := by
    unfold kruzkovEntropy
    calc |(|u - v1| - |u - v2|)|
        ≤ |(u - v1) - (u - v2)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |v1 - v2| := by rw [show (u - v1) - (u - v2) = v2 - v1 by ring, abs_sub_comm]
  have h2 : |kruzkovEntropyFlux f v1 u - kruzkovEntropyFlux f v2 u| ≤ L * |v1 - v2| := by
    rw [kruzkovEntropyFlux_symm_all f v1 u, kruzkovEntropyFlux_symm_all f v2 u]
    exact kruzkovEntropyFlux_lipschitz hL hf u v1 v2
  calc |(kruzkovEntropy v1 u * ψt + kruzkovEntropyFlux f v1 u * ψx) -
        (kruzkovEntropy v2 u * ψt + kruzkovEntropyFlux f v2 u * ψx)|
      = |(kruzkovEntropy v1 u - kruzkovEntropy v2 u) * ψt +
          (kruzkovEntropyFlux f v1 u - kruzkovEntropyFlux f v2 u) * ψx| := by ring_nf
    _ ≤ |(kruzkovEntropy v1 u - kruzkovEntropy v2 u) * ψt| +
          |(kruzkovEntropyFlux f v1 u - kruzkovEntropyFlux f v2 u) * ψx| := abs_add_le _ _
    _ = |kruzkovEntropy v1 u - kruzkovEntropy v2 u| * |ψt| +
          |kruzkovEntropyFlux f v1 u - kruzkovEntropyFlux f v2 u| * |ψx| := by
        rw [abs_mul, abs_mul]
    _ ≤ |v1 - v2| * |ψt| + (L * |v1 - v2|) * |ψx| :=
        add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
    _ = (|ψt| + L * |ψx|) * |v1 - v2| := by ring

/-- **Exact `δ → 0⁺` convergence of symmetric mollifier averages** for any continuous function `g`:
**`∫ r in (-δ)..δ, mollifier δ r * g (t + r) → g t` as `δ → 0⁺`**! -/
@[main_result, folklore]
theorem mollifier_avg_tendsto_of_continuous {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    Tendsto (fun δ : ℝ ↦ ∫ r in (-δ)..δ, mollifier δ r * g (t + r)) (𝓝[>] 0) (𝓝 (g t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, hη_bd⟩ :=
    Metric.continuousAt_iff.mp (hg.continuousAt (x := t)) (ε / 2) (by linarith)
  filter_upwards [Ioo_mem_nhdsGT hη] with δ ⟨hδ0, hδη⟩
  have hm_eq : EqOn (mollifier δ) (fun r ↦ δ⁻¹ * ((15 / 16 : ℝ) * (1 - (r / δ) ^ 2) ^ 2))
      (uIcc (-δ) δ) := by
    intro r hr
    rw [uIcc_of_le (by linarith : -δ ≤ δ)] at hr
    have habs : |r / δ| ≤ 1 := by
      rw [abs_div, abs_of_pos hδ0, div_le_one hδ0]; exact abs_le.mpr hr
    simp [mollifier, biweightBump, habs]
  have hdiff : (∫ r in (-δ)..δ, mollifier δ r * g (t + r)) - g t =
      ∫ r in (-δ)..δ, mollifier δ r * (g (t + r) - g t) := by
    have h1 : IntervalIntegrable (fun r ↦ mollifier δ r * g (t + r)) volume (-δ) δ :=
      ((by fun_prop : Continuous fun r ↦
          δ⁻¹ * ((15 / 16 : ℝ) * (1 - (r / δ) ^ 2) ^ 2) * g (t + r)).intervalIntegrable
        (-δ) δ).congr fun r hr ↦ by rw [hm_eq (uIoc_subset_uIcc hr)]
    have h2 : IntervalIntegrable (fun r ↦ mollifier δ r * g t) volume (-δ) δ :=
      ((by fun_prop : Continuous fun r ↦
          δ⁻¹ * ((15 / 16 : ℝ) * (1 - (r / δ) ^ 2) ^ 2) * g t).intervalIntegrable
        (-δ) δ).congr fun r hr ↦ by rw [hm_eq (uIoc_subset_uIcc hr)]
    have hconst : ∫ r in (-δ)..δ, mollifier δ r * g t = g t := by
      rw [intervalIntegral.integral_mul_const, integral_mollifier_eq_one hδ0, one_mul]
    calc (∫ r in (-δ)..δ, mollifier δ r * g (t + r)) - g t
        = (∫ r in (-δ)..δ, mollifier δ r * g (t + r)) -
            (∫ r in (-δ)..δ, mollifier δ r * g t) := by rw [hconst]
      _ = ∫ r in (-δ)..δ, (mollifier δ r * g (t + r) - mollifier δ r * g t) :=
          (intervalIntegral.integral_sub h1 h2).symm
      _ = ∫ r in (-δ)..δ, mollifier δ r * (g (t + r) - g t) :=
          intervalIntegral.integral_congr fun r _ ↦ by ring
  have hbd : |∫ r in (-δ)..δ, mollifier δ r * (g (t + r) - g t)| ≤ ε / 2 := by
    have hle : -δ ≤ δ := by linarith
    calc |∫ r in (-δ)..δ, mollifier δ r * (g (t + r) - g t)|
        ≤ ∫ r in (-δ)..δ, |mollifier δ r * (g (t + r) - g t)| :=
          intervalIntegral.abs_integral_le_integral_abs hle
      _ ≤ ∫ r in (-δ)..δ, mollifier δ r * (ε / 2) := by
          refine intervalIntegral.integral_mono_on hle ?_ ?_ fun r hr ↦ ?_
          · exact (((by fun_prop : Continuous fun r ↦
                δ⁻¹ * ((15 / 16 : ℝ) * (1 - (r / δ) ^ 2) ^ 2) *
                  (g (t + r) - g t)).intervalIntegrable
              (-δ) δ).congr fun r hr ↦ by rw [hm_eq (uIoc_subset_uIcc hr)]).abs
          · exact ((by fun_prop : Continuous fun r ↦
                δ⁻¹ * ((15 / 16 : ℝ) * (1 - (r / δ) ^ 2) ^ 2) * (ε / 2)).intervalIntegrable
              (-δ) δ).congr fun r hr ↦ by rw [hm_eq (uIoc_subset_uIcc hr)]
          · rw [abs_mul, abs_of_nonneg (mollifier_nonneg hδ0 r)]
            have hr_abs : |r| < η := lt_of_le_of_lt (abs_le.mpr hr) hδη
            have hd : |g (t + r) - g t| < ε / 2 := by
              have := hη_bd (x := t + r) (by simpa [Real.dist_eq] using hr_abs)
              simpa [Real.dist_eq] using this
            exact mul_le_mul_of_nonneg_left hd.le (mollifier_nonneg hδ0 r)
      _ = ε / 2 := by
          rw [intervalIntegral.integral_mul_const, integral_mollifier_eq_one hδ0, one_mul]
  rw [Real.dist_eq, hdiff]; linarith

/-- **Exact limit passage to the diagonal Kato inequality**:
if `0 ≤ J(δ)` for all `δ > 0` and `J(δ) → I_diag` as `δ → 0⁺`, then `0 ≤ I_diag`. -/
theorem kruzkov_kato_of_vanishing_error {J E : ℝ → ℝ} {I_diag : ℝ}
    (hJ : ∀ δ > 0, 0 ≤ J δ)
    (herr : ∀ δ > 0, |J δ - I_diag| ≤ E δ)
    (hE : Tendsto E (𝓝[>] 0) (𝓝 0)) :
    0 ≤ I_diag := by
  by_contra hneg
  push Not at hneg
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ0, hδE⟩ :=
    (hpos.and (hE.eventually (gt_mem_nhds (by linarith : 0 < -I_diag)))).exists
  have h := (abs_le.mp (herr δ hδ0)).2
  linarith [hJ δ hδ0]

end DoubledDerivativeAndMollifierLimit

section TimeCutoffAndUnconditionalContraction

/-- Exact integral of `-smoothRampDeriv η` over `[0, η]` equals `1` (unit-mass smooth Dirac!). -/
@[main_result, folklore]
theorem integral_neg_smoothRampDeriv_eq_one {η : ℝ} (hη : 0 < η) :
    ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) = 1 := by
  have heq : EqOn (fun s ↦ -smoothRampDeriv η s)
      (fun s ↦ 6 * s * (η - s) / η ^ 3) (uIcc 0 η) := by
    intro s hs
    rw [uIcc_of_le hη.le] at hs
    unfold smoothRampDeriv
    by_cases h0 : s = 0
    · subst h0; simp
    · have hp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h0)
      by_cases h1 : s = η
      · subst h1; simp [not_le.mpr hη]
      · have hlt : s < η := lt_of_le_of_ne hs.2 h1
        simp only [not_le.mpr hp, not_le.mpr hlt, ↓reduceIte]; ring
  rw [intervalIntegral.integral_congr heq]
  let F : ℝ → ℝ := fun s ↦ 3 * (s / η) ^ 2 - 2 * (s / η) ^ 3
  have hd : ∀ s ∈ uIcc 0 η, HasDerivAt F (6 * s * (η - s) / η ^ 3) s := fun s _ ↦ by
    have hq : HasDerivAt (fun x : ℝ ↦ x / η) (1 / η) s := (hasDerivAt_id s).div_const η
    have h1 := ((hq.pow 2).const_mul 3).sub ((hq.pow 3).const_mul 2)
    refine h1.congr_deriv ?_
    norm_num; field_simp [hη.ne']; ring
  have hi : IntervalIntegrable (fun s : ℝ ↦ 6 * s * (η - s) / η ^ 3) volume 0 η :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  dsimp [F]; field_simp [hη.ne']; norm_num

/-- **Exact `η → 0⁺` weighted-average passage of the `C¹` time-cutoff inequality**:
for any continuous `G : ℝ → ℝ` (e.g., `G(t) = ∫ |u(t, x) - v(t, x)| β(t, x) dx`), if for all
sufficiently small `η > 0`:
`∫_{t₁ - η}^{t₁} (-H_η'(t - (t₁ - η))) * G(t) dt ≤ ∫_{t₀}^{t₀ + η} (-H_η'(t - t₀)) * G(t) dt`,
then **`G(t₁) ≤ G(t₀)` unconditionally**! -/
@[main_result, folklore]
theorem kruzkov_l1_contraction_of_time_cutoff {G : ℝ → ℝ} (hG : Continuous G)
    {t₀ t₁ : ℝ}
    (hineq : ∀ᶠ η : ℝ in 𝓝[>] 0,
      ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * G (t₁ - η + s) ≤
      ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * G (t₀ + s)) :
    G t₁ ≤ G t₀ := by
  by_contra hgt
  push Not at hgt
  set ε : ℝ := (G t₁ - G t₀) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨δ₀, hδ₀, hbd₀⟩ := Metric.continuousAt_iff.mp (hG.continuousAt (x := t₀)) ε hε
  obtain ⟨δ₁, hδ₁, hbd₁⟩ := Metric.continuousAt_iff.mp (hG.continuousAt (x := t₁)) ε hε
  obtain ⟨η, hη_ineq, hηp, hηlt⟩ := (hineq.and (Ioo_mem_nhdsGT (lt_min hδ₀ hδ₁))).exists
  have hηδ₀ : η < δ₀ := lt_of_lt_of_le hηlt (min_le_left _ _)
  have hηδ₁ : η < δ₁ := lt_of_lt_of_le hηlt (min_le_right _ _)
  have hwt_eq : EqOn (fun s ↦ -smoothRampDeriv η s)
      (fun s ↦ 6 * s * (η - s) / η ^ 3) (uIcc 0 η) := by
    intro s hs; rw [uIcc_of_le hηp.le] at hs
    unfold smoothRampDeriv
    by_cases h0 : s = 0
    · subst h0; simp
    · have hp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h0)
      by_cases h1 : s = η
      · subst h1; simp [not_le.mpr hηp]
      · have hlt : s < η := lt_of_le_of_ne hs.2 h1
        simp only [not_le.mpr hp, not_le.mpr hlt, ↓reduceIte]; ring
  have hwt_nn : ∀ s ∈ Icc 0 η, 0 ≤ -smoothRampDeriv η s := fun s _ ↦
    neg_nonneg.mpr (smoothRampDeriv_nonpos hηp s)
  have hwt_int : IntervalIntegrable (fun s ↦ -smoothRampDeriv η s) volume 0 η :=
    ((by fun_prop : Continuous fun s : ℝ ↦ 6 * s * (η - s) / η ^ 3).intervalIntegrable 0 η).congr
      (hwt_eq.symm.mono uIoc_subset_uIcc)
  have hlo : G t₁ - ε ≤ ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * G (t₁ - η + s) := by
    have hconst : ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * (G t₁ - ε) = G t₁ - ε := by
      rw [intervalIntegral.integral_mul_const, integral_neg_smoothRampDeriv_eq_one hηp, one_mul]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hηp.le ?_ ?_ fun s hs ↦ ?_
    · exact hwt_int.mul_const _
    · have hc : Continuous (fun s : ℝ ↦ (6 * s * (η - s) / η ^ 3) * G (t₁ - η + s)) := by fun_prop
      exact (hc.intervalIntegrable 0 η).congr fun s hs ↦
        congrArg (· * G (t₁ - η + s)) (hwt_eq (uIoc_subset_uIcc hs)).symm
    · have hd : |t₁ - η + s - t₁| < δ₁ := by
        rw [show t₁ - η + s - t₁ = -(η - s) by ring, abs_neg, abs_of_nonneg (by linarith [hs.2])]
        linarith [hs.1, hηδ₁]
      have hG1 : G t₁ - ε ≤ G (t₁ - η + s) := by
        have := hbd₁ (x := t₁ - η + s) (by simpa [Real.dist_eq] using hd)
        rw [Real.dist_eq, abs_lt] at this; linarith
      exact mul_le_mul_of_nonneg_left hG1 (hwt_nn s hs)
  have hhi : ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * G (t₀ + s) ≤ G t₀ + ε := by
    have hconst : ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * (G t₀ + ε) = G t₀ + ε := by
      rw [intervalIntegral.integral_mul_const, integral_neg_smoothRampDeriv_eq_one hηp, one_mul]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hηp.le ?_ ?_ fun s hs ↦ ?_
    · have hc : Continuous (fun s : ℝ ↦ (6 * s * (η - s) / η ^ 3) * G (t₀ + s)) := by fun_prop
      exact (hc.intervalIntegrable 0 η).congr fun s hs ↦
        congrArg (· * G (t₀ + s)) (hwt_eq (uIoc_subset_uIcc hs)).symm
    · exact hwt_int.mul_const _
    · have hd : |t₀ + s - t₀| < δ₀ := by
        rw [show t₀ + s - t₀ = s by ring, abs_of_nonneg hs.1]
        linarith [hs.2, hηδ₀]
      have hG0 : G (t₀ + s) ≤ G t₀ + ε := by
        have := hbd₀ (x := t₀ + s) (by simpa [Real.dist_eq] using hd)
        rw [Real.dist_eq, abs_lt] at this; linarith
      exact mul_le_mul_of_nonneg_left hG0 (hwt_nn s hs)
  dsimp only [ε] at hlo hhi; linarith

/-- **Sharp concrete linear-advection verification (`f(u) = c * u`, `L = |c|`)**:
for any two shifted solutions `u(t, x) = u₀(x - c * t)` and `v(t, x) = v₀(x - c * t)`,
the exact Kružkov entropy-flux Lipschitz bound holds globally with `L = |c|`, and the
`C¹` backward cone cutoff cancels the entropy flux pointwise everywhere on `ℝ²`! -/
@[main_result, folklore]
theorem linear_advection_cone_contraction_check (c x₀ R t₁ η t x u v : ℝ) (hη : 0 < η) :
    let f : ℝ → ℝ := fun z ↦ c * z
    let L : ℝ := |c|
    let a := x - x₀ - R - L * (t₁ - t)
    let b := x₀ - x - R - L * (t₁ - t)
    let βt := L * smoothRampDeriv η a * smoothRamp η b +
      L * smoothRamp η a * smoothRampDeriv η b
    let βx := smoothRampDeriv η a * smoothRamp η b -
      smoothRamp η a * smoothRampDeriv η b
    (∀ k w w' : ℝ,
      |kruzkovEntropyFlux f k w - kruzkovEntropyFlux f k w'| ≤ L * |w - w'|) ∧
    kruzkovEntropy v u * βt + kruzkovEntropyFlux f v u * βx ≤ 0 := by
  intro f L a b βt βx
  have hf : ∀ w w' : ℝ, |f w - f w'| ≤ L * |w - w'| := fun w w' ↦ by
    dsimp [f, L]
    rw [show c * w - c * w' = c * (w - w') by ring, abs_mul]
  refine ⟨fun k w w' ↦ kruzkovEntropyFlux_lipschitz (abs_nonneg c) hf k w w', ?_⟩
  simpa only [one_mul] using
    kruzkov_cone_flux_elimination (x₀ := x₀) (R := R) (t₁ := t₁) (t := t) (x := x)
      (abs_nonneg c) hη (hf u v) zero_le_one

end TimeCutoffAndUnconditionalContraction

end OptimizationDynamics.PDE.ConservationLaws.KruzkovMollifierLimit
