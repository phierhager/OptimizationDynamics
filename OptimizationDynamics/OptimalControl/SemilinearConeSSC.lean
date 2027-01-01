/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.SemilinearSSC
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import OptimizationDynamics.Meta.Provenance

/-! # Casas–Tröltzsch critical-cone second-order sufficient conditions

Extends `OptimizationDynamics.OptimalControl.SemilinearSSC` from full-cone coercivity to the
sharp Casas–Tröltzsch critical-cone second-order sufficient condition (SSC) for infinite-
dimensional Tikhonov-regularized (`reg > 0`) optimal control of 1D semilinear elliptic PDEs:

1. **Tangent and critical cones** (`tangentCone`, `criticalCone`): for a closed convex set
   `K ⊆ U` and `u* ∈ K`, `tangentCone K u*` is closed convex (hence weakly sequentially closed
   by `hilbert_weak_limit_mem_closed_convex`), and weak limits of normalized feasible directions
   with nonpositive first-order directional derivative lie in `criticalCone K u* g`.
2. **Abstract Legendre-form critical-cone SSC** (`legendre_quadratic_growth_of_critical_cone`):
   on an arbitrary complete real Hilbert space `U`, if `H(h, h) = reg * ‖h‖² + Q h` with
   `reg > 0`, `Q 0 = 0`, and `Q` weakly sequentially continuous on the unit ball, then strict
   positivity `0 < H(h, h)` on `criticalCone K u* g \ {0}` implies local quadratic growth
   `J u - J u* ≥ (δ / 4) ‖u - u*‖²` on `K ∩ ball u* ρ` (no `FiniteDimensional` assumption).
3. **1D semilinear elliptic Rellich–Kondrachov Legendre splitting**
   (`semilinear1D_casas_troltzsch_critical_cone_ssc`): using `boxH1Zero1D_compact_embedding`
   and the `H¹₀ ↪ L^∞` bound `contRep1D_abs_le`, the non-Tikhonov part of
   `semilinear1DReducedHessian` is weakly sequentially continuous on bounded sets, yielding
   quadratic growth from strict positivity on `criticalCone K u* (fderiv ℝ J u*) \ {0}` for
   any closed convex `K ⊆ U` and `reg > 0`.

## References

* [casasm1986]
* [bonnans2000]
* [brezis2011]
* [evans2010]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.OptimalControl.SobolevElliptic
open OptimizationDynamics.OptimalControl.SemilinearSSC
open scoped ENNReal NNReal

namespace OptimizationDynamics.OptimalControl.SemilinearConeSSC

section ConesAndLegendreSSC

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- The radial (contingent) tangent cone `T_K(u*) = closure {h | ∃ t > 0, u* + t • h ∈ K}`
of a subset `K` at `u*`. -/
def tangentCone (K : Set U) (uStar : U) : Set U :=
  closure {h : U | ∃ t : ℝ, 0 < t ∧ uStar + t • h ∈ K}

/-- The Casas–Tröltzsch / Bonnans–Shapiro critical cone
`C(u*) = {h ∈ T_K(u*) | g h = 0}`. -/
def criticalCone (K : Set U) (uStar : U) (g : StrongDual ℝ U) : Set U :=
  {h ∈ tangentCone K uStar | g h = 0}

omit [CompleteSpace U] in
lemma sub_mem_tangentCone {K : Set U} {uStar v : U} (hv : v ∈ K) :
    v - uStar ∈ tangentCone K uStar :=
  subset_closure ⟨1, zero_lt_one, by simpa only [one_smul, add_sub_cancel] using hv⟩

omit [CompleteSpace U] in
lemma smul_sub_mem_tangentCone {K : Set U} {uStar v : U} (hv : v ∈ K) {t : ℝ} (ht : 0 < t) :
    t⁻¹ • (v - uStar) ∈ tangentCone K uStar :=
  subset_closure ⟨t, ht, by
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel]
    exact hv⟩

omit [CompleteSpace U] in
lemma isClosed_tangentCone (K : Set U) (uStar : U) : IsClosed (tangentCone K uStar) :=
  isClosed_closure

omit [CompleteSpace U] in
lemma convex_tangentCone {K : Set U} (hK : Convex ℝ K) (uStar : U) :
    Convex ℝ (tangentCone K uStar) := by
  refine Convex.closure ?_
  rintro h₁ ⟨t₁, ht₁, hm₁⟩ h₂ ⟨t₂, ht₂, hm₂⟩ a b ha hb hab
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    subst ha0 hb1
    exact ⟨t₂, ht₂, by simpa only [zero_smul, one_smul, zero_add] using hm₂⟩
  · by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      subst hb0 ha1
      exact ⟨t₁, ht₁, by simpa only [zero_smul, one_smul, add_zero] using hm₁⟩
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      let t : ℝ := (a / t₁ + b / t₂)⁻¹
      have hden : 0 < a / t₁ + b / t₂ := add_pos (div_pos ha_pos ht₁) (div_pos hb_pos ht₂)
      have ht_pos : 0 < t := inv_pos.mpr hden
      let α₁ : ℝ := t * (a / t₁)
      let α₂ : ℝ := t * (b / t₂)
      have hα₁ : 0 ≤ α₁ := mul_nonneg ht_pos.le (div_nonneg ha ht₁.le)
      have hα₂ : 0 ≤ α₂ := mul_nonneg ht_pos.le (div_nonneg hb ht₂.le)
      have hα_sum : α₁ + α₂ = 1 := by
        dsimp only [α₁, α₂, t]
        rw [← mul_add, inv_mul_cancel₀ hden.ne']
      refine ⟨t, ht_pos, ?_⟩
      have hcomb : uStar + t • (a • h₁ + b • h₂) =
          α₁ • (uStar + t₁ • h₁) + α₂ • (uStar + t₂ • h₂) := by
        have h1 : α₁ * t₁ = t * a := by dsimp only [α₁]; field_simp [ht₁.ne']
        have h2 : α₂ * t₂ = t * b := by dsimp only [α₂]; field_simp [ht₂.ne']
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_add, smul_smul, smul_smul, h1, h2]
        have hu : uStar = (α₁ + α₂) • uStar := by rw [hα_sum, one_smul]
        conv_lhs => rw [hu, add_smul]
        abel
      rw [hcomb]
      exact hK hm₁ hm₂ hα₁ hα₂ hα_sum

omit [CompleteSpace U] in
/-- Weak lower semicontinuity of the squared Hilbert-space norm along sequences. -/
lemma norm_sq_le_liminf_of_weak_tendsto {h : ℕ → U} {hStar : U}
    (hw : ∀ w : U, Tendsto (fun n ↦ ⟪h n, w⟫_ℝ) atTop (𝓝 ⟪hStar, w⟫_ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ‖hStar‖ ^ 2 - ε ≤ ‖h n‖ ^ 2 := by
  intro ε hε
  have hlim : Tendsto (fun n ↦ 2 * ⟪h n, hStar⟫_ℝ - ‖hStar‖ ^ 2) atTop (𝓝 (‖hStar‖ ^ 2)) := by
    have h1 := ((hw hStar).const_mul 2).sub_const (‖hStar‖ ^ 2)
    rw [real_inner_self_eq_norm_sq] at h1
    simpa only [show 2 * ‖hStar‖ ^ 2 - ‖hStar‖ ^ 2 = ‖hStar‖ ^ 2 by ring] using h1
  filter_upwards [hlim.eventually (Ici_mem_nhds (sub_lt_self (‖hStar‖ ^ 2) hε))] with n hn
  have hnn : 0 ≤ ‖h n - hStar‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at hnn
  have : 2 * ⟪h n, hStar⟫_ℝ - ‖hStar‖ ^ 2 ≤ ‖h n‖ ^ 2 := by linarith
  exact hn.trans this

omit [CompleteSpace U] in
/-- **Second-order Taylor scalar lower bound via 1D mean value theorem** around `u*`. -/
lemma taylor_second_order_abs_rem {J : U → ℝ} {Hess : U →L[ℝ] StrongDual ℝ U}
    {uStar : U} (hJ_diff : ∀ᶠ u in 𝓝 uStar, DifferentiableAt ℝ J u)
    (hgrad : HasFDerivAt (fun u ↦ fderiv ℝ J u) Hess uStar)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ h : U, ‖h‖ < ρ →
      |J (uStar + h) - J uStar - fderiv ℝ J uStar h - (1 / 2 : ℝ) * Hess h h| ≤
        ε * ‖h‖ ^ 2 := by
  have hrem_ev := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hgrad)
    (c := ε) hε
  obtain ⟨ρ₁, hρ₁, hball₁⟩ := Metric.mem_nhds_iff.mp hrem_ev
  obtain ⟨ρ₂, hρ₂, hball₂⟩ := Metric.mem_nhds_iff.mp hJ_diff
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun h hnorm ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦
    J (uStar + t • h) - J uStar - t * fderiv ℝ J uStar h - (t ^ 2 / 2) * Hess h h
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g ((fderiv ℝ J (uStar + t • h) - fderiv ℝ J uStar - Hess (t • h)) h) t := by
    intro t ht
    have hline : HasDerivAt (fun s : ℝ ↦ uStar + s • h) h t := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const h).const_add uStar
    have hmem_diff : uStar + t • h ∈ Metric.ball uStar ρ₂ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans_lt
        (hnorm.trans_le (min_le_right _ _))
    have hJ_t : HasDerivAt (fun s : ℝ ↦ J (uStar + s • h))
        (fderiv ℝ J (uStar + t • h) h) t :=
      (hball₂ hmem_diff).hasFDerivAt.comp_hasDerivAt t hline
    have hlin_t : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ J uStar h) (fderiv ℝ J uStar h) t := by
      simpa only [one_mul, id_eq] using (hasDerivAt_id t).mul_const (fderiv ℝ J uStar h)
    have hquad_t : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) * Hess h h) (t * Hess h h) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
      exact hp.mul_const (Hess h h)
    refine (((hJ_t.sub_const (J uStar)).sub hlin_t).sub hquad_t).congr_deriv ?_
    simp only [sub_apply, map_smul, smul_apply, smul_eq_mul]
  have hg_bnd : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(fderiv ℝ J (uStar + t • h) - fderiv ℝ J uStar - Hess (t • h)) h‖ ≤ ε * ‖h‖ ^ 2 := by
    intro t ht
    have hth_ball : t • h ∈ Metric.ball (0 : U) ρ₁ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans_lt
        (hnorm.trans_le (min_le_left _ _))
    have hrem := hball₁ hth_ball
    rw [Set.mem_ofPred_eq] at hrem
    calc ‖(fderiv ℝ J (uStar + t • h) - fderiv ℝ J uStar - Hess (t • h)) h‖
        ≤ ‖fderiv ℝ J (uStar + t • h) - fderiv ℝ J uStar - Hess (t • h)‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm _ h
      _ ≤ (ε * ‖t • h‖) * ‖h‖ := mul_le_mul_of_nonneg_right hrem (norm_nonneg h)
      _ = ε * (t * ‖h‖) * ‖h‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
      _ ≤ ε * (1 * ‖h‖) * ‖h‖ := by gcongr; exact ht.2
      _ = ε * ‖h‖ ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (s := Icc 0 1)
    (fun t ht ↦ (hg_deriv t ht).hasDerivWithinAt) hg_bnd (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa only [g, one_smul, one_mul, one_pow, zero_smul, add_zero, zero_mul, sub_zero,
    sub_self, zero_pow two_ne_zero, Real.norm_eq_abs, abs_one, mul_one, zero_div] using hmvt

/-- **Abstract Legendre-form critical-cone SSC implies local quadratic growth**:
on any complete real Hilbert space `U` and convex admissible set `K ⊆ U`, if `u* ∈ K` satisfies
the first-order VI `DJ(u*)(v - u*) ≥ 0`, `fderiv ℝ J` is Fréchet differentiable at `u*` with
derivative `Hess` splitting as `Hess h h = reg * ‖h‖² + Q h` (`reg > 0`, `Q 0 = 0`, `Q` weakly
sequentially continuous on the closed unit ball), and `0 < Hess h h` for every nonzero
`h ∈ criticalCone K u* (fderiv ℝ J u*)`, then there exist `ρ > 0` and `δ > 0` such that
`J u - J u* ≥ (δ / 4) * ‖u - u*‖²` for all `u ∈ K` with `‖u - u*‖ < ρ`.
Adapted from [bonnans2000]; differs from the cited statement in formalization scope. -/
@[main_result, cite bonnans2000 "Theorem 3.45" (relation := adapted)]
theorem legendre_quadratic_growth_of_critical_cone
    {J : U → ℝ} {Hess : U →L[ℝ] StrongDual ℝ U} {Q : U → ℝ} {reg : ℝ}
    {K : Set U} (hK : Convex ℝ K) {uStar : U} (_huStar : uStar ∈ K)
    (hJ_diff : ∀ᶠ u in 𝓝 uStar, DifferentiableAt ℝ J u)
    (hvi : ∀ v ∈ K, 0 ≤ fderiv ℝ J uStar (v - uStar))
    (hgrad : HasFDerivAt (fun u ↦ fderiv ℝ J u) Hess uStar)
    (hreg : 0 < reg)
    (hsplit : ∀ h : U, Hess h h = reg * ‖h‖ ^ 2 + Q h)
    (hQ_zero : Q 0 = 0)
    (hQ_wsc : ∀ (hSeq : ℕ → U) (hLim : U), (∀ n, ‖hSeq n‖ ≤ 1) →
      (∀ w : U, Tendsto (fun n ↦ ⟪hSeq n, w⟫_ℝ) atTop (𝓝 ⟪hLim, w⟫_ℝ)) →
      Tendsto (fun n ↦ Q (hSeq n)) atTop (𝓝 (Q hLim)))
    (hssc : ∀ h ∈ criticalCone K uStar (fderiv ℝ J uStar), h ≠ 0 → 0 < Hess h h) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ K, ‖u - uStar‖ < ρ →
      (δ / 4) * ‖u - uStar‖ ^ 2 ≤ J u - J uStar := by
  by_contra hno
  push Not at hno
  have hex : ∀ n : ℕ, ∃ u ∈ K, ‖u - uStar‖ < (1 : ℝ) / (n + 1) ∧
      J u - J uStar < ((1 : ℝ) / (4 * (n + 1))) * ‖u - uStar‖ ^ 2 := fun n ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    obtain ⟨u, huK, hdist, hlt⟩ := hno (1 / ((n : ℝ) + 1)) (by positivity)
      (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨u, huK, hdist, hlt.trans_eq (by field_simp)⟩
  choose u huK hu_dist hu_lt using hex
  let t : ℕ → ℝ := fun n ↦ ‖u n - uStar‖
  let h : ℕ → U := fun n ↦ (t n)⁻¹ • (u n - uStar)
  have ht_pos : ∀ n, 0 < t n := fun n ↦ by
    by_contra hle
    have h0 : t n = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    have heq : u n = uStar := sub_eq_zero.mp (norm_eq_zero.mp h0)
    have hlt := hu_lt n
    rw [heq, sub_self, sub_self, norm_zero] at hlt
    norm_num at hlt
  have ht_tendsto : Tendsto t atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (ht_pos n).le) (fun n ↦ (hu_dist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hh_norm : ∀ n, ‖h n‖ = 1 := fun n ↦ by
    dsimp only [h]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos n).le)]
    exact inv_mul_cancel₀ (ht_pos n).ne'
  have hh_mem_T : ∀ n, h n ∈ tangentCone K uStar := fun n ↦
    smul_sub_mem_tangentCone (huK n) (ht_pos n)
  have hh_g_nn : ∀ n, 0 ≤ fderiv ℝ J uStar (h n) := fun n ↦ by
    dsimp only [h]
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (ht_pos n).le) (hvi (u n) (huK n))
  -- Extract a weakly convergent subsequence of the unit directions `h n`.
  obtain ⟨φ, hLim, hφ_mono, hLim_norm, hweak⟩ :=
    hilbert_bounded_weak_seq_compact h zero_le_one (fun n ↦ (hh_norm n).le)
  have htφ_pos : ∀ k, 0 < t (φ k) := fun k ↦ ht_pos (φ k)
  have htφ_0 : Tendsto (fun k ↦ t (φ k)) atTop (𝓝 0) :=
    ht_tendsto.comp hφ_mono.tendsto_atTop
  have hhφ_norm : ∀ k, ‖h (φ k)‖ = 1 := fun k ↦ hh_norm (φ k)
  have hQ_lim : Tendsto (fun k ↦ Q (h (φ k))) atTop (𝓝 (Q hLim)) :=
    hQ_wsc (fun k ↦ h (φ k)) hLim (fun k ↦ (hhφ_norm k).le) hweak
  -- `hLim` lies in the tangent cone by weak sequential closedness of closed convex sets.
  have hLim_T : hLim ∈ tangentCone K uStar :=
    hilbert_weak_limit_mem_closed_convex (isClosed_tangentCone K uStar)
      (convex_tangentCone hK uStar) (fun k ↦ hh_mem_T (φ k)) hweak
  -- Show `|rem k| / (t (φ k))^2 → 0` along the subsequence.
  let g0 : StrongDual ℝ U := fderiv ℝ J uStar
  let rem : ℕ → ℝ := fun k ↦
    J (u (φ k)) - J uStar - t (φ k) * g0 (h (φ k)) - (t (φ k) ^ 2 / 2) * Hess (h (φ k)) (h (φ k))
  have hrem_small : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, |rem k| ≤ ε * t (φ k) ^ 2 := fun ε hε ↦ by
    obtain ⟨ρ, hρ, hball⟩ := taylor_second_order_abs_rem hJ_diff hgrad hε
    filter_upwards [htφ_0.eventually (Iio_mem_nhds hρ)] with k hk
    have hstep := hball (u (φ k) - uStar) hk
    have hsplit_u : uStar + (u (φ k) - uStar) = u (φ k) := add_sub_cancel uStar _
    have hlin_u : g0 (u (φ k) - uStar) = t (φ k) * g0 (h (φ k)) := by
      have hu_eq : u (φ k) - uStar = t (φ k) • h (φ k) := by
        dsimp only [h]; rw [smul_smul, mul_inv_cancel₀ (htφ_pos k).ne', one_smul]
      rw [hu_eq, map_smul, smul_eq_mul]
    have hquad_u : Hess (u (φ k) - uStar) (u (φ k) - uStar) =
        t (φ k) ^ 2 * Hess (h (φ k)) (h (φ k)) := by
      have hu_eq : u (φ k) - uStar = t (φ k) • h (φ k) := by
        dsimp only [h]; rw [smul_smul, mul_inv_cancel₀ (htφ_pos k).ne', one_smul]
      have h1 : Hess (t (φ k) • h (φ k)) = t (φ k) • Hess (h (φ k)) :=
        map_smul Hess (t (φ k)) (h (φ k))
      have h2 : Hess (h (φ k)) (t (φ k) • h (φ k)) = t (φ k) * Hess (h (φ k)) (h (φ k)) := by
        rw [map_smul, smul_eq_mul]
      calc Hess (u (φ k) - uStar) (u (φ k) - uStar)
          = Hess (t (φ k) • h (φ k)) (t (φ k) • h (φ k)) := congrArg (fun x ↦ Hess x x) hu_eq
        _ = (t (φ k) • Hess (h (φ k))) (t (φ k) • h (φ k)) := by rw [h1]
        _ = t (φ k) * Hess (h (φ k)) (t (φ k) • h (φ k)) := by rw [smul_apply, smul_eq_mul]
        _ = t (φ k) * (t (φ k) * Hess (h (φ k)) (h (φ k))) := by rw [h2]
        _ = t (φ k) ^ 2 * Hess (h (φ k)) (h (φ k)) := by ring
    rw [hsplit_u, hlin_u, hquad_u] at hstep
    simpa only [rem, mul_div_assoc, show (1 / 2 : ℝ) * (t (φ k) ^ 2 *
      Hess (h (φ k)) (h (φ k))) = t (φ k) ^ 2 / 2 * Hess (h (φ k)) (h (φ k)) by ring] using hstep
  -- Upper bound on `Hess (h (φ k)) (h (φ k))` for every `ε > 0`.
  have hHess_upper : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop, Hess (h (φ k)) (h (φ k)) ≤ ε := fun ε hε ↦ by
    have h1_ev : ∀ᶠ k in atTop, (1 : ℝ) / (2 * ((φ k : ℝ) + 1)) ≤ ε / 2 := by
      have hlim : Tendsto (fun k ↦ (1 : ℝ) / (2 * ((φ k : ℝ) + 1))) atTop (𝓝 0) := by
        have hbase : Tendsto (fun k ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
        simpa only [show ∀ k : ℕ,
            (1 : ℝ) / (2 * ((φ k : ℝ) + 1)) = (1 / 2 : ℝ) * (1 / ((φ k : ℝ) + 1)) by
          intro k; field_simp, mul_zero] using hbase.const_mul (1 / 2 : ℝ)
      exact hlim.eventually (Iic_mem_nhds (half_pos hε))
    filter_upwards [h1_ev, hrem_small (ε / 4) (by positivity)] with k hk1 hkr
    have htk : 0 < t (φ k) ^ 2 := sq_pos_of_pos (htφ_pos k)
    have hlt_k : t (φ k) * g0 (h (φ k)) + (t (φ k) ^ 2 / 2) * Hess (h (φ k)) (h (φ k)) + rem k <
        ((1 : ℝ) / (4 * ((φ k : ℝ) + 1))) * t (φ k) ^ 2 := by
      have := hu_lt (φ k)
      change J (u (φ k)) - J uStar < _ at this
      dsimp only [rem]
      linarith
    have hg_nn : 0 ≤ t (φ k) * g0 (h (φ k)) := mul_nonneg (htφ_pos k).le (hh_g_nn (φ k))
    have hrem_low : -((ε / 4) * t (φ k) ^ 2) ≤ rem k := (abs_le.mp hkr).1
    have hmid : (t (φ k) ^ 2 / 2) * Hess (h (φ k)) (h (φ k)) ≤
        ((1 : ℝ) / (4 * ((φ k : ℝ) + 1)) + ε / 4) * t (φ k) ^ 2 := by linarith
    have hdiv : Hess (h (φ k)) (h (φ k)) ≤
        (1 : ℝ) / (2 * ((φ k : ℝ) + 1)) + ε / 2 := by
      have hmul : t (φ k) ^ 2 * Hess (h (φ k)) (h (φ k)) ≤
          t (φ k) ^ 2 * ((1 : ℝ) / (2 * ((φ k : ℝ) + 1)) + ε / 2) := by
        have hrhs : t (φ k) ^ 2 * ((1 : ℝ) / (2 * ((φ k : ℝ) + 1)) + ε / 2) =
            2 * (((1 : ℝ) / (4 * ((φ k : ℝ) + 1)) + ε / 4) * t (φ k) ^ 2) := by
          have hne : (φ k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne]; ring
        linarith
      exact le_of_mul_le_mul_left hmul htk
    linarith
  -- Deduce `g0 hLim = 0`, so `hLim ∈ criticalCone K uStar g0`.
  have hg_Lim_eq : g0 hLim = 0 := by
    have hg_weak : Tendsto (fun k ↦ g0 (h (φ k))) atTop (𝓝 (g0 hLim)) := by
      let v0 : U := (toDual ℝ U).symm g0
      have hconv := hweak v0
      have hl : (fun k ↦ ⟪h (φ k), v0⟫_ℝ) = fun k ↦ g0 (h (φ k)) := by
        ext k; rw [real_inner_comm]
        exact toDual_symm_apply (x := h (φ k)) (y := g0)
      have hr : ⟪hLim, v0⟫_ℝ = g0 hLim := by
        rw [real_inner_comm]
        exact toDual_symm_apply (x := hLim) (y := g0)
      rwa [hl, hr] at hconv
    have hg_nn : 0 ≤ g0 hLim :=
      ge_of_tendsto hg_weak (Eventually.of_forall fun k ↦ hh_g_nn (φ k))
    have hg_le : ∀ ε : ℝ, 0 < ε → g0 hLim ≤ ε := fun ε hε ↦ by
      have hQ_bd : ∀ᶠ k in atTop, Q hLim - 1 ≤ Q (h (φ k)) :=
        hQ_lim.eventually (Ici_mem_nhds (sub_lt_self (Q hLim) zero_lt_one))
      have h_hess_low : ∀ᶠ k in atTop, -(1 + |Q hLim|) ≤ Hess (h (φ k)) (h (φ k)) := by
        filter_upwards [hQ_bd] with k hk
        rw [hsplit, hhφ_norm k, one_pow, mul_one]
        linarith [hreg, neg_abs_le (Q hLim)]
      have ht_small : ∀ᶠ k in atTop,
          t (φ k) * ((1 : ℝ) / 4 + (1 + |Q hLim|) / 2 + 1) ≤ ε := by
        have hlim : Tendsto (fun k ↦ t (φ k) * ((1 : ℝ) / 4 + (1 + |Q hLim|) / 2 + 1))
            atTop (𝓝 0) := by
          simpa only [zero_mul] using htφ_0.mul_const _
        exact hlim.eventually (Iic_mem_nhds hε)
      have hle_ev : ∀ᶠ k in atTop, g0 (h (φ k)) ≤ ε := by
        filter_upwards [h_hess_low, hrem_small 1 zero_lt_one, ht_small] with k hhl hkr hts
        have hlt_k : t (φ k) * g0 (h (φ k)) + (t (φ k) ^ 2 / 2) * Hess (h (φ k)) (h (φ k)) +
            rem k < ((1 : ℝ) / (4 * ((φ k : ℝ) + 1))) * t (φ k) ^ 2 := by
          have := hu_lt (φ k)
          change J (u (φ k)) - J uStar < _ at this
          dsimp only [rem]
          linarith
        have hinv1 : (1 : ℝ) / (4 * ((φ k : ℝ) + 1)) ≤ 1 / 4 := by
          have : (1 : ℝ) ≤ (φ k : ℝ) + 1 := by exact_mod_cast Nat.succ_pos (φ k)
          exact one_div_le_one_div_of_le (by norm_num) (by linarith)
        have hrem_low : -(t (φ k) ^ 2) ≤ rem k := by linarith [(abs_le.mp hkr).1]
        have htk : 0 < t (φ k) := htφ_pos k
        have hcomb : t (φ k) * g0 (h (φ k)) ≤
            t (φ k) ^ 2 * ((1 : ℝ) / 4 + (1 + |Q hLim|) / 2 + 1) := by
          nlinarith [sq_nonneg (t (φ k))]
        nlinarith
      exact le_of_tendsto hg_weak hle_ev
    refine le_antisymm ?_ hg_nn
    by_contra hpos
    push Not at hpos
    linarith [hg_le (g0 hLim / 2) (half_pos hpos)]
  have hLim_crit : hLim ∈ criticalCone K uStar g0 := ⟨hLim_T, hg_Lim_eq⟩
  -- Split on `hLim = 0` vs `hLim ≠ 0` to derive a contradiction.
  by_cases h0 : hLim = 0
  · subst h0
    have hQ_small : ∀ᶠ k in atTop, -(reg / 4) ≤ Q (h (φ k)) := by
      rw [hQ_zero] at hQ_lim
      exact hQ_lim.eventually (Ici_mem_nhds (by linarith))
    have hcomb := (hHess_upper (reg / 4) (by positivity)).and hQ_small
    obtain ⟨k, hkH, hkQ⟩ := hcomb.exists
    rw [hsplit, hhφ_norm k, one_pow, mul_one] at hkH
    linarith
  · have hpos : 0 < Hess hLim hLim := hssc hLim hLim_crit h0
    set η : ℝ := Hess hLim hLim / 4
    have hη : 0 < η := by positivity
    have hQ_close : ∀ᶠ k in atTop, Q hLim - η ≤ Q (h (φ k)) :=
      hQ_lim.eventually (Ici_mem_nhds (sub_lt_self (Q hLim) hη))
    have hnorm_low : ∀ᶠ k in atTop, ‖hLim‖ ^ 2 - η / reg ≤ ‖h (φ k)‖ ^ 2 :=
      norm_sq_le_liminf_of_weak_tendsto hweak (η / reg) (div_pos hη hreg)
    have hcomb := ((hHess_upper η hη).and hQ_close).and hnorm_low
    obtain ⟨k, ⟨hkH, hkQ⟩, hkN⟩ := hcomb.exists
    rw [hsplit] at hkH
    have hreg_low : reg * ‖hLim‖ ^ 2 - η ≤ reg * ‖h (φ k)‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hkN hreg.le
      calc reg * ‖hLim‖ ^ 2 - η = reg * (‖hLim‖ ^ 2 - η / reg) := by field_simp [hreg.ne']
        _ ≤ reg * ‖h (φ k)‖ ^ 2 := this
    have hHess_eq : Hess hLim hLim = reg * ‖hLim‖ ^ 2 + Q hLim := hsplit hLim
    have h4η : 4 * η = Hess hLim hLim := by dsimp only [η]; ring
    linarith

end ConesAndLegendreSSC

section OneDimCasasTroltzschSSC

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Weak convergence in `BoxH1Zero1D α β` implies strong convergence in `L²(Ioo α β)` via
Rellich–Kondrachov (`boxH1Zero1D_compact_embedding`). -/
lemma boxH1Zero1D_weak_imp_strong_l2 (α β : ℝ) (hαβ : α < β)
    (y : ℕ → BoxH1Zero1D α β) (yLim : BoxH1Zero1D α β) {R : ℝ} (hbd : ∀ n, ‖y n‖ ≤ R)
    (hweak : ∀ w : BoxH1Zero1D α β,
      Tendsto (fun n ↦ ⟪y n, w⟫_ℝ) atTop (𝓝 ⟪yLim, w⟫_ℝ)) :
    Tendsto (fun n ↦ h1ZeroVal1D α β (y n)) atTop (𝓝 (h1ZeroVal1D α β yLim)) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hex : ∀ k : ℕ, ∃ n ≥ k, ε ≤ dist (h1ZeroVal1D α β (y n)) (h1ZeroVal1D α β yLim) := hfreq
  choose idx hidx_ge hidx_far using hex
  have hsub_seq : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, ε ≤ dist (h1ZeroVal1D α β (y (φ k)))
      (h1ZeroVal1D α β yLim) := by
    let ψ : ℕ → ℕ := fun k ↦ Nat.rec (idx 0) (fun _ prev ↦ idx (prev + 1)) k
    refine ⟨ψ, strictMono_nat_of_lt_succ fun k ↦ ?_, fun k ↦ ?_⟩
    · exact Nat.lt_of_succ_le (hidx_ge (ψ k + 1))
    · cases k with
      | zero => exact hidx_far 0
      | succ k => exact hidx_far (ψ k + 1)
  obtain ⟨φ, hφ_mono, hφ_far⟩ := hsub_seq
  have hmem_ball : ∀ k, h1ZeroVal (const1 α) (const1 β) (y (φ k)) ∈
      closure (h1ZeroVal (const1 α) (const1 β) ''
        Metric.closedBall (0 : BoxH1Zero1D α β) R) := fun k ↦
    subset_closure ⟨y (φ k), mem_closedBall_zero_iff.mpr (hbd (φ k)), rfl⟩
  obtain ⟨z, _, ψ, hψ_mono, hz_lim⟩ :=
    (boxH1Zero1D_compact_embedding α β hαβ R).isSeqCompact hmem_ball
  have hweak_l2 : ∀ g : Lp ℝ 2 (boxMeasure (const1 α) (const1 β)),
      Tendsto (fun k ↦ ⟪h1ZeroVal (const1 α) (const1 β) (y (φ (ψ k))), g⟫_ℝ)
        atTop (𝓝 ⟪h1ZeroVal (const1 α) (const1 β) yLim, g⟫_ℝ) := fun g ↦ by
    let w : BoxH1Zero1D α β := (h1ZeroVal (const1 α) (const1 β)).adjoint g
    have hcomp := (hweak w).comp (hφ_mono.comp hψ_mono).tendsto_atTop
    simpa only [Function.comp_def, w, ContinuousLinearMap.adjoint_inner_right] using hcomp
  have hz_eq : z = h1ZeroVal (const1 α) (const1 β) yLim := by
    refine ext_inner_right ℝ fun g ↦ ?_
    have h1 : Tendsto (fun k ↦ ⟪h1ZeroVal (const1 α) (const1 β) (y (φ (ψ k))), g⟫_ℝ)
        atTop (𝓝 ⟪z, g⟫_ℝ) :=
      (continuous_id.inner continuous_const).continuousAt.tendsto.comp hz_lim
    exact tendsto_nhds_unique h1 (hweak_l2 g)
  rw [hz_eq] at hz_lim
  have hdist_0 : Tendsto (fun k ↦ dist (h1ZeroVal1D α β (y (φ (ψ k))))
      (h1ZeroVal1D α β yLim)) atTop (𝓝 0) := by
    have heq : ∀ k, dist (h1ZeroVal1D α β (y (φ (ψ k)))) (h1ZeroVal1D α β yLim) =
        dist (h1ZeroVal (const1 α) (const1 β) (y (φ (ψ k))))
          (h1ZeroVal (const1 α) (const1 β) yLim) := fun k ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub, h1ZeroVal1D_norm]
    simp_rw [heq]
    exact tendsto_iff_dist_tendsto_zero.mp hz_lim
  obtain ⟨k, hk⟩ := (hdist_0.eventually (Iio_mem_nhds hε)).exists
  linarith [hφ_far (ψ k)]

set_option maxHeartbeats 800000 in
-- Unfolding the 1D Sobolev embedding, continuous representative, and L² integral bounds
-- in the weak-to-strong quadratic form limit exceeds the default 200k heartbeat limit.
/-- **Weak sequential continuity of the non-Tikhonov part of the 1D semilinear reduced Hessian**:
for `φ ∈ C²(ℝ)` and any bounded linear `S' : U →L[ℝ] BoxH1Zero1D α β`, the quadratic functional
`h ↦ ‖h1ZeroVal1D (S' h)‖² - ∫_{Ioo α β} φ''(y*) (S' h)² p*` is weakly sequentially continuous
on the closed unit ball of `U`. -/
lemma semilinear1D_nonquad_wsc (α β : ℝ) (hαβ : α < β) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ (2 : ℕ∞) φ) (yStar pStar : BoxH1Zero1D α β)
    (S' : U →L[ℝ] BoxH1Zero1D α β)
    {hSeq : ℕ → U} {hLim : U} (hbd : ∀ n, ‖hSeq n‖ ≤ 1)
    (hweak : ∀ w : U, Tendsto (fun n ↦ ⟪hSeq n, w⟫_ℝ) atTop (𝓝 ⟪hLim, w⟫_ℝ)) :
    Tendsto (fun n ↦ ‖h1ZeroVal1D α β (S' (hSeq n))‖ ^ 2 -
        nemytskii1DFDeriv2 α β hαβ φ hφ yStar (S' (hSeq n)) (S' (hSeq n)) pStar)
      atTop
      (𝓝 (‖h1ZeroVal1D α β (S' hLim)‖ ^ 2 -
        nemytskii1DFDeriv2 α β hαβ φ hφ yStar (S' hLim) (S' hLim) pStar)) := by
  have hy_weak : ∀ w : BoxH1Zero1D α β,
      Tendsto (fun n ↦ ⟪S' (hSeq n), w⟫_ℝ) atTop (𝓝 ⟪S' hLim, w⟫_ℝ) := fun w ↦ by
    have := hweak (S'.adjoint w)
    simpa only [ContinuousLinearMap.adjoint_inner_right] using this
  have hy_strong : Tendsto (fun n ↦ h1ZeroVal1D α β (S' (hSeq n)))
      atTop (𝓝 (h1ZeroVal1D α β (S' hLim))) :=
    boxH1Zero1D_weak_imp_strong_l2 α β hαβ (fun n ↦ S' (hSeq n)) (S' hLim)
      (R := ‖S'‖)
      (fun n ↦ (S'.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg S') (hbd n)))
      hy_weak
  have ht1 : Tendsto (fun n ↦ ‖h1ZeroVal1D α β (S' (hSeq n))‖ ^ 2)
      atTop (𝓝 (‖h1ZeroVal1D α β (S' hLim)‖ ^ 2)) :=
    (hy_strong.norm).pow 2
  -- Bound `|φ''(y*(t)) * p*(t)| ≤ M_w` uniformly on `Ioo α β`.
  have hdrv2_cont := (contDiff1_diff_and_contDeriv (contDiff2_deriv_contDiff1 hφ)).2
  obtain ⟨M₂, hM₂⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((hdrv2_cont.comp (h1ZeroToBCF α β hαβ.le yStar).continuous).continuousOn (s := univ))
  let M₂_nn : ℝ := max M₂ 0
  have hM₂_nn : 0 ≤ M₂_nn := le_max_right M₂ 0
  let M_p : ℝ := √(β - α) * ‖pStar‖
  have hM_p : 0 ≤ M_p := by positivity
  let M_w : ℝ := M₂_nn * M_p
  have hM_w : 0 ≤ M_w := by positivity
  have hderiv_le : ∀ u : BoxH1Zero1D α β, ‖h1ZeroDeriv1D α β u‖ ≤ ‖u‖ := fun u ↦ by
    rw [h1ZeroDeriv1D_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [boxH1Zero_norm_sq, Fin.sum_univ_one]; exact le_add_of_nonneg_left (sq_nonneg _))
  have hrep_sup : ∀ u : BoxH1Zero1D α β, ∀ t ∈ Icc α β,
      |contRep1D α β u t| ≤ √(β - α) * ‖u‖ := fun u t ht ↦
    (contRep1D_abs_le α β hαβ.le u ht).trans
      (mul_le_mul_of_nonneg_left (hderiv_le u) (Real.sqrt_nonneg _))
  let wt : ℝ → ℝ := fun t ↦ deriv (deriv φ) (contRep1D α β yStar t) * contRep1D α β pStar t
  have hwt_bnd : ∀ t ∈ Ioo α β, |wt t| ≤ M_w := fun t ht ↦ by
    dsimp only [wt]
    rw [abs_mul]
    have h1 : |deriv (deriv φ) (contRep1D α β yStar t)| ≤ M₂_nn :=
      (Real.norm_eq_abs _ ▸ hM₂ ⟨t, Ioo_subset_Icc_self ht⟩ (mem_univ _)).trans (le_max_left M₂ 0)
    exact mul_le_mul h1 (hrep_sup pStar t (Ioo_subset_Icc_self ht)) (abs_nonneg _) hM₂_nn
  -- Express `nemytskii1DFDeriv2 yStar u u pStar` as `∫ wt(t) * u(t)²` via `contRep1D_ae_eq`.
  have hq_eq : ∀ u : BoxH1Zero1D α β,
      nemytskii1DFDeriv2 α β hαβ φ hφ yStar u u pStar =
        ∫ t, wt t * (h1ZeroVal1D α β u : ℝ → ℝ) t * (h1ZeroVal1D α β u : ℝ → ℝ) t
          ∂intervalMeasure α β := fun u ↦ by
    rw [nemytskii1DFDeriv2_apply]
    refine integral_congr_ae ?_
    have hu_ae := contRep1D_ae_eq α β hαβ u
    have hp_ae := contRep1D_ae_eq α β hαβ pStar
    filter_upwards [hu_ae, hp_ae] with t htu htp
    dsimp only [wt]
    rw [htu, htp]; ring
  have hwt_int : ∀ u₁ u₂ : Lp ℝ 2 (intervalMeasure α β),
      Integrable (fun t ↦ wt t * u₁ t * u₂ t) (intervalMeasure α β) := fun u₁ u₂ ↦ by
    have hdom : Integrable (fun t ↦ M_w * |u₁ t| * |u₂ t|) (intervalMeasure α β) :=
      (((Lp.memLp u₁).norm.const_mul M_w).integrable_mul (Lp.memLp u₂).norm).congr
        (Eventually.of_forall fun t ↦ by simp only [Pi.mul_apply, Real.norm_eq_abs])
    have hwt_c : Continuous (fun t ↦
        deriv (deriv φ) ((h1ZeroToBCF α β hαβ.le yStar) (projIcc α β hαβ.le t)) *
          (h1ZeroToBCF α β hαβ.le pStar) (projIcc α β hαβ.le t)) :=
      (hdrv2_cont.comp ((h1ZeroToBCF α β hαβ.le yStar).continuous.comp continuous_projIcc)).mul
        ((h1ZeroToBCF α β hαβ.le pStar).continuous.comp continuous_projIcc)
    have hwt_m : AEStronglyMeasurable wt (intervalMeasure α β) := by
      refine hwt_c.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hpr : projIcc α β hαβ.le t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
        projIcc_of_mem hαβ.le (Ioo_subset_Icc_self ht)
      change deriv (deriv φ) ((h1ZeroToBCF α β hαβ.le yStar) (projIcc α β hαβ.le t)) *
          (h1ZeroToBCF α β hαβ.le pStar) (projIcc α β hαβ.le t) = wt t
      rw [hpr]; rfl
    refine hdom.mono' ((hwt_m.mul (Lp.aestronglyMeasurable u₁)).mul (Lp.aestronglyMeasurable u₂)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hwt_bnd t ht) (abs_nonneg _)) (abs_nonneg _)
  have hl2_cs : ∀ u₁ u₂ : Lp ℝ 2 (intervalMeasure α β),
      ∫ t, |u₁ t| * |u₂ t| ∂intervalMeasure α β ≤ ‖u₁‖ * ‖u₂‖ := fun u₁ u₂ ↦ by
    let a₁ : Lp ℝ 2 (intervalMeasure α β) := (Lp.memLp u₁).norm.toLp (fun t ↦ ‖u₁ t‖)
    let a₂ : Lp ℝ 2 (intervalMeasure α β) := (Lp.memLp u₂).norm.toLp (fun t ↦ ‖u₂ t‖)
    have ha₁ : ‖a₁‖ = ‖u₁‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(Lp.memLp u₁).norm.coeFn_toLp] with t ht
      dsimp only [a₁]; rw [ht]
      simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, Real.norm_eq_abs]
      rw [← sq, ← sq, sq_abs])
    have ha₂ : ‖a₂‖ = ‖u₂‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(Lp.memLp u₂).norm.coeFn_toLp] with t ht
      dsimp only [a₂]; rw [ht]
      simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, Real.norm_eq_abs]
      rw [← sq, ← sq, sq_abs])
    have hin : ∫ t, |u₁ t| * |u₂ t| ∂intervalMeasure α β = ⟪a₁, a₂⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(Lp.memLp u₁).norm.coeFn_toLp, (Lp.memLp u₂).norm.coeFn_toLp] with t h1 h2
      dsimp only [a₁, a₂]; rw [h1, h2]
      simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, Real.norm_eq_abs, mul_comm]
    rw [hin, ← ha₁, ← ha₂]
    exact real_inner_le_norm a₁ a₂
  have ht2 : Tendsto (fun n ↦ nemytskii1DFDeriv2 α β hαβ φ hφ yStar
      (S' (hSeq n)) (S' (hSeq n)) pStar)
      atTop (𝓝 (nemytskii1DFDeriv2 α β hαβ φ hφ yStar (S' hLim) (S' hLim) pStar)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let zLim := h1ZeroVal1D α β (S' hLim)
    have hnorm_bnd : Tendsto (fun n ↦ M_w * ‖h1ZeroVal1D α β (S' (hSeq n)) - zLim‖ *
        ‖h1ZeroVal1D α β (S' (hSeq n)) + zLim‖) atTop (𝓝 0) := by
      have hd0 : Tendsto (fun n ↦ ‖h1ZeroVal1D α β (S' (hSeq n)) - zLim‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hy_strong
      have hs0 : Tendsto (fun n ↦ ‖h1ZeroVal1D α β (S' (hSeq n)) + zLim‖)
          atTop (𝓝 ‖zLim + zLim‖) := (hy_strong.add tendsto_const_nhds).norm
      simpa only [mul_zero, zero_mul] using (hd0.const_mul M_w).mul hs0
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hnorm_bnd
    let zn : Lp ℝ 2 (intervalMeasure α β) := h1ZeroVal1D α β (S' (hSeq n))
    rw [hq_eq, hq_eq, Real.norm_eq_abs, ← integral_sub (hwt_int zn zn) (hwt_int zLim zLim)]
    have hcon : (fun t ↦ wt t * zn t * zn t - wt t * zLim t * zLim t) =ᵐ[intervalMeasure α β]
        fun t ↦ wt t * (zn - zLim) t * (zn + zLim) t := by
      filter_upwards [Lp.coeFn_sub zn zLim, Lp.coeFn_add zn zLim] with t hs ha
      rw [hs, ha, Pi.sub_apply, Pi.add_apply]; ring
    rw [integral_congr_ae hcon]
    have hni := norm_integral_le_integral_norm (μ := intervalMeasure α β)
      (fun t ↦ wt t * (zn - zLim) t * (zn + zLim) t)
    rw [Real.norm_eq_abs] at hni
    have hmono : ∫ t, ‖wt t * (zn - zLim) t * (zn + zLim) t‖ ∂intervalMeasure α β ≤
        M_w * ∫ t, |(zn - zLim) t| * |(zn + zLim) t| ∂intervalMeasure α β := by
      have hint_r : Integrable (fun t ↦ M_w * (|(zn - zLim) t| * |(zn + zLim) t|))
          (intervalMeasure α β) :=
        (((Lp.memLp (zn - zLim)).norm.integrable_mul (Lp.memLp (zn + zLim)).norm).const_mul
          M_w).congr (Eventually.of_forall fun t ↦ by simp only [Pi.mul_apply, Real.norm_eq_abs])
      calc _ ≤ ∫ t, M_w * (|(zn - zLim) t| * |(zn + zLim) t|) ∂intervalMeasure α β := by
            refine integral_mono_ae ((hwt_int (zn - zLim) (zn + zLim)).norm) hint_r ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            rw [Real.norm_eq_abs, abs_mul, abs_mul, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hwt_bnd t ht) (abs_nonneg _)) (abs_nonneg _)
        _ = _ := integral_const_mul M_w _
    have hcs := mul_le_mul_of_nonneg_left (hl2_cs (zn - zLim) (zn + zLim)) hM_w
    calc |∫ t, wt t * (zn - zLim) t * (zn + zLim) t ∂intervalMeasure α β|
        ≤ M_w * ∫ t, |(zn - zLim) t| * |(zn + zLim) t| ∂intervalMeasure α β := hni.trans hmono
      _ ≤ M_w * (‖zn - zLim‖ * ‖zn + zLim‖) := hcs
      _ = M_w * ‖h1ZeroVal1D α β (S' (hSeq n)) - zLim‖ *
            ‖h1ZeroVal1D α β (S' (hSeq n)) + zLim‖ := by dsimp only [zn]; ring
  exact ht1.sub ht2

set_option maxHeartbeats 800000 in
-- Unfolding the 1D elliptic form, C² Nemytskii operator, and BoxH1Zero1D embeddings
-- when instantiating legendre_quadratic_growth_of_critical_cone exceeds 200k heartbeats.
/-- **Casas–Tröltzsch critical-cone SSC for 1D semilinear elliptic optimal control**:
for any `φ ∈ C²(ℝ)` with `φ' ≥ 0`, Tikhonov parameter `reg > 0`, convex admissible set `K ⊆ U`,
and stationary point `u* ∈ K` satisfying the first-order adjoint VI and strict positivity
`0 < semilinear1DReducedHessian ... u* h h` for every nonzero
`h ∈ criticalCone K u* (fderiv ℝ J u*)`, there exist `ρ > 0` and `δ > 0` such that
`J(u) - J(u*) ≥ (δ / 4) * ‖u - u*‖²` for all `u ∈ K` with `‖u - u*‖ < ρ`.
Adapted from [bonnans2000]; differs from the cited statement in formalization scope. -/
@[main_result, cite bonnans2000 "Theorem 3.45" (relation := adapted)]
theorem semilinear1D_casas_troltzsch_critical_cone_ssc
    (α₀ β₀ κ_c c₀ : ℝ) (hαβ : α₀ < β₀) (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (2 : ℕ∞) φ) (hφ'_nn : ∀ t, 0 ≤ deriv φ t)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (f₀ : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (yd : Lp ℝ 2 (intervalMeasure α₀ β₀)) {reg : ℝ} (hreg : 0 < reg)
    {K : Set U} (hK : Convex ℝ K) {uStar : U} (huStar : uStar ∈ K)
    (hvi : ∀ v ∈ K, 0 ≤ ⟪B (v - uStar), h1ZeroVal (const1 α₀) (const1 β₀)
      (semilinear1DAdjoint α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ
        (contDiff2_to1 hφ) hφ'_nn B f₀ yd uStar)⟫_ℝ +
      reg * ⟪uStar, v - uStar⟫_ℝ)
    (hssc : ∀ h ∈ criticalCone K uStar
        (fderiv ℝ (semilinear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ
          (contDiff2_to1 hφ) hφ'_nn B f₀ yd reg) uStar),
        h ≠ 0 →
        0 < semilinear1DReducedHessian α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
          B f₀ yd reg uStar h h) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ K, ‖u - uStar‖ < ρ →
      (δ / 4) * ‖u - uStar‖ ^ 2 ≤
        semilinear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ
            (contDiff2_to1 hφ) hφ'_nn B f₀ yd reg u -
          semilinear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ
            (contDiff2_to1 hφ) hφ'_nn B f₀ yd reg uStar := by
  let hφ1 := contDiff2_to1 hφ
  let a := ellipticDirichletForm (const1 α₀) (const1 β₀) (fun _ _ ↦ κ_c) (fun _ ↦ c₀)
    (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const hκ.le hc₀
    (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
    (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
  let hco := ellipticDirichletForm_isCoercive (const1 α₀) (const1 β₀) (fun _ ↦ hαβ)
    (fun _ _ ↦ κ_c) (fun _ ↦ c₀) (fun _ ↦ aestronglyMeasurable_const)
    aestronglyMeasurable_const hκ hκ.le hc₀
    (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
    (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
    (Eventually.of_forall fun _ ↦ hc₀)
    (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
  let J := semilinear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ1 hφ'_nn B f₀ yd reg
  let S := semilinearSolution a (coerciveConst_pos a hco) (coerciveConst_spec a hco)
    (nemytskii1DDual α₀ β₀ hαβ φ (contDiff1_cont hφ1))
    (nemytskii1DDual_monotone α₀ β₀ hαβ φ (contDiff1_cont hφ1) (contDiff1_mono hφ1 hφ'_nn))
    (ContinuousOn.isHemicontinuousOn convex_univ
      (nemytskii1DDual_continuous α₀ β₀ hαβ φ (contDiff1_cont hφ1)).continuousOn)
  have hload_eq : ∀ u : U,
      (h1ZeroL2Dual (const1 α₀) (const1 β₀)).comp B u +
        h1ZeroL2Dual (const1 α₀) (const1 β₀) f₀ =
        h1ZeroL2Dual (const1 α₀) (const1 β₀) (f₀ + B u) := fun u ↦ by
    rw [ContinuousLinearMap.comp_apply,
      ← map_add (h1ZeroL2Dual (const1 α₀) (const1 β₀)) (B u) f₀]
    exact congrArg (h1ZeroL2Dual (const1 α₀) (const1 β₀)) (add_comm (B u) f₀)
  have hJ_eq : J = semilinearReducedObj a (coerciveConst_pos a hco) (coerciveConst_spec a hco)
      (nemytskii1DDual α₀ β₀ hαβ φ (contDiff1_cont hφ1))
      (nemytskii1DDual_monotone α₀ β₀ hαβ φ (contDiff1_cont hφ1) (contDiff1_mono hφ1 hφ'_nn))
      (ContinuousOn.isHemicontinuousOn convex_univ
        (nemytskii1DDual_continuous α₀ β₀ hαβ φ (contDiff1_cont hφ1)).continuousOn)
      ((h1ZeroL2Dual (const1 α₀) (const1 β₀)).comp B)
      (h1ZeroL2Dual (const1 α₀) (const1 β₀) f₀)
      (h1ZeroVal1D α₀ β₀) yd reg := by
    ext u
    have hst : semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ1 hφ'_nn B f₀ u =
        S ((h1ZeroL2Dual (const1 α₀) (const1 β₀)).comp B u +
          h1ZeroL2Dual (const1 α₀) (const1 β₀) f₀) :=
      congrArg S (hload_eq u).symm
    change (1 / 2 : ℝ) * ‖h1ZeroVal1D α₀ β₀
        (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ1 hφ'_nn B f₀ u) - yd‖ ^ 2 +
        (reg / 2) * ‖u‖ ^ 2 =
      (1 / 2 : ℝ) * ‖h1ZeroVal1D α₀ β₀
        (S ((h1ZeroL2Dual (const1 α₀) (const1 β₀)).comp B u +
          h1ZeroL2Dual (const1 α₀) (const1 β₀) f₀)) - yd‖ ^ 2 +
        (reg / 2) * ‖u‖ ^ 2
    rw [hst]
  let yStar := S ((h1ZeroL2Dual (const1 α₀) (const1 β₀)).comp B uStar +
    h1ZeroL2Dual (const1 α₀) (const1 β₀) f₀)
  have hy_eq : yStar = semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ1 hφ'_nn B f₀ uStar :=
    congrArg S (hload_eq uStar)
  have hgrad := hasFDerivAt_semilinearReducedGrad a (coerciveConst_pos a hco)
    (coerciveConst_spec a hco)
    (nemytskii1DDual α₀ β₀ hαβ φ (contDiff1_cont hφ1))
    (nemytskii1DDual_monotone α₀ β₀ hαβ φ (contDiff1_cont hφ1) (contDiff1_mono hφ1 hφ'_nn))
    (ContinuousOn.isHemicontinuousOn convex_univ
      (nemytskii1DDual_continuous α₀ β₀ hαβ φ (contDiff1_cont hφ1)).continuousOn)
    ((h1ZeroL2Dual (const1 α₀) (const1 β₀)).comp B)
    (h1ZeroL2Dual (const1 α₀) (const1 β₀) f₀)
    (h1ZeroVal1D α₀ β₀) yd reg
    (nemytskii1DFDeriv α₀ β₀ hαβ φ hφ1)
    (nemytskii1DFDeriv2 α₀ β₀ hαβ φ hφ yStar)
    (nemytskii1DFDeriv_nonneg α₀ β₀ hαβ φ hφ1 hφ'_nn) uStar
    (Eventually.of_forall fun y ↦ hasFDerivAt_nemytskii1DDual α₀ β₀ hαβ φ hφ1 y)
    (hasFDerivAt_nemytskii1DFDeriv α₀ β₀ hαβ φ hφ yStar)
  rw [← hJ_eq] at hgrad
  let Hess := semilinear1DReducedHessian α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ yd reg uStar
  have hgrad' : HasFDerivAt (fun u ↦ fderiv ℝ J u) Hess uStar := by
    have hH_eq :
        semilinearReducedHessian a (coerciveConst_pos a hco) (coerciveConst_spec a hco)
          (nemytskii1DDual α₀ β₀ hαβ φ (contDiff1_cont hφ1))
          (nemytskii1DDual_monotone α₀ β₀ hαβ φ (contDiff1_cont hφ1) (contDiff1_mono hφ1 hφ'_nn))
          (ContinuousOn.isHemicontinuousOn convex_univ
            (nemytskii1DDual_continuous α₀ β₀ hαβ φ (contDiff1_cont hφ1)).continuousOn)
          ((h1ZeroL2Dual (const1 α₀) (const1 β₀)).comp B)
          (h1ZeroL2Dual (const1 α₀) (const1 β₀) f₀)
          (h1ZeroVal1D α₀ β₀) yd reg
          (nemytskii1DFDeriv α₀ β₀ hαβ φ hφ1)
          (nemytskii1DFDeriv2 α₀ β₀ hαβ φ hφ yStar)
          (nemytskii1DFDeriv_nonneg α₀ β₀ hαβ φ hφ1 hφ'_nn) uStar = Hess := by
      dsimp only [Hess, semilinear1DReducedHessian]
      rw [hy_eq]
    rwa [← hH_eq]
  have hJ_diff : ∀ᶠ u in 𝓝 uStar, DifferentiableAt ℝ J u :=
    Eventually.of_forall fun u ↦
      (hasFDerivAt_semilinear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ1 hφ'_nn
        B f₀ yd reg u).differentiableAt
  have hvi_fderiv : ∀ v ∈ K, 0 ≤ fderiv ℝ J uStar (v - uStar) := fun v hv ↦ by
    have hf := (hasFDerivAt_semilinear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ1 hφ'_nn
      B f₀ yd reg uStar).fderiv
    rw [hf]
    simpa only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul, real_inner_comm (h1ZeroVal (const1 α₀) (const1 β₀) _) (B (v - uStar))]
      using hvi v hv
  have ha_lin : IsCoercive (a + nemytskii1DFDeriv α₀ β₀ hαβ φ hφ1 yStar) :=
    ⟨coerciveConst a hco, coerciveConst_pos a hco, fun v ↦ by
      change coerciveConst a hco * ‖v‖ * ‖v‖ ≤
        a v v + nemytskii1DFDeriv α₀ β₀ hαβ φ hφ1 yStar v v
      linarith [coerciveConst_spec a hco v,
        nemytskii1DFDeriv_nonneg α₀ β₀ hαβ φ hφ1 hφ'_nn yStar v]⟩
  let S' : U →L[ℝ] BoxH1Zero1D α₀ β₀ :=
    (solutionOperator (a + nemytskii1DFDeriv α₀ β₀ hαβ φ hφ1 yStar) ha_lin).comp
      ((h1ZeroL2Dual (const1 α₀) (const1 β₀)).comp B)
  let pStar : BoxH1Zero1D α₀ β₀ :=
    semilinearReducedAdjoint a (coerciveConst_pos a hco) (coerciveConst_spec a hco)
      (nemytskii1DDual α₀ β₀ hαβ φ (contDiff1_cont hφ1))
      (nemytskii1DDual_monotone α₀ β₀ hαβ φ (contDiff1_cont hφ1) (contDiff1_mono hφ1 hφ'_nn))
      (ContinuousOn.isHemicontinuousOn convex_univ
        (nemytskii1DDual_continuous α₀ β₀ hαβ φ (contDiff1_cont hφ1)).continuousOn)
      ((h1ZeroL2Dual (const1 α₀) (const1 β₀)).comp B)
      (h1ZeroL2Dual (const1 α₀) (const1 β₀) f₀)
      (h1ZeroVal1D α₀ β₀) yd (nemytskii1DFDeriv α₀ β₀ hαβ φ hφ1)
      (nemytskii1DFDeriv_nonneg α₀ β₀ hαβ φ hφ1 hφ'_nn) uStar
  let Q : U → ℝ := fun h ↦
    ‖h1ZeroVal1D α₀ β₀ (S' h)‖ ^ 2 -
      nemytskii1DFDeriv2 α₀ β₀ hαβ φ hφ yStar (S' h) (S' h) pStar
  have hsplit : ∀ h : U, Hess h h = reg * ‖h‖ ^ 2 + Q h := fun h ↦ by
    have hH_eq :
        Hess = semilinearReducedHessian a (coerciveConst_pos a hco) (coerciveConst_spec a hco)
          (nemytskii1DDual α₀ β₀ hαβ φ (contDiff1_cont hφ1))
          (nemytskii1DDual_monotone α₀ β₀ hαβ φ (contDiff1_cont hφ1) (contDiff1_mono hφ1 hφ'_nn))
          (ContinuousOn.isHemicontinuousOn convex_univ
            (nemytskii1DDual_continuous α₀ β₀ hαβ φ (contDiff1_cont hφ1)).continuousOn)
          ((h1ZeroL2Dual (const1 α₀) (const1 β₀)).comp B)
          (h1ZeroL2Dual (const1 α₀) (const1 β₀) f₀)
          (h1ZeroVal1D α₀ β₀) yd reg
          (nemytskii1DFDeriv α₀ β₀ hαβ φ hφ1)
          (nemytskii1DFDeriv2 α₀ β₀ hαβ φ hφ yStar)
          (nemytskii1DFDeriv_nonneg α₀ β₀ hαβ φ hφ1 hφ'_nn) uStar := by
      dsimp only [Hess, semilinear1DReducedHessian]
      rw [hy_eq]
    rw [hH_eq]
    simp only [semilinearReducedHessian, add_apply, sub_apply, smul_apply, smul_eq_mul,
      LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk, innerDualCLM_apply,
      real_inner_self_eq_norm_sq, Q, S', pStar]
    ring
  have hQ_zero : Q 0 = 0 := by simp [Q]
  have hQ_wsc : ∀ (hSeq : ℕ → U) (hLim : U), (∀ n, ‖hSeq n‖ ≤ 1) →
      (∀ w : U, Tendsto (fun n ↦ ⟪hSeq n, w⟫_ℝ) atTop (𝓝 ⟪hLim, w⟫_ℝ)) →
      Tendsto (fun n ↦ Q (hSeq n)) atTop (𝓝 (Q hLim)) := fun _ _ hbd hweak ↦
    semilinear1D_nonquad_wsc α₀ β₀ hαβ φ hφ yStar pStar S' hbd hweak
  exact legendre_quadratic_growth_of_critical_cone hK huStar hJ_diff hvi_fderiv hgrad'
    hreg hsplit hQ_zero hQ_wsc hssc

end OneDimCasasTroltzschSSC

end OptimizationDynamics.OptimalControl.SemilinearConeSSC
