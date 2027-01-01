/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OptimizationDynamics.Operator.BrezisEkeland
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OptimizationDynamics.Meta.Provenance

/-! # Maximal monotone evolutions, Brezis `O(1/t)` smoothing, and non-gradient counterexample

Formalizes Brezis's (1973, Ch. III) contraction, `L¹`-forcing stability, exact `O(1/t)`
regularization theorems for gradient flows `u' + ∂φ(u) ∋ 0` (reusing `IsSubgrad` from
`OptimizationDynamics.Operator.BrezisEkeland`), their discrete implicit-Euler (JKO) analogues,
two concrete parabolic/singular instantiations, and the skew-rotation counterexample:

1. **Monotone evolution contraction & `L¹`-forcing stability**:
   - `monotone_evolution_nonexpansive`: `‖u(T) - v(T)‖ ≤ ‖u(0) - v(0)‖`;
   - `monotone_evolution_exp_contraction`: `‖u(T) - v(T)‖ ≤ exp(-α T) ‖u(0) - v(0)‖`;
   - `monotone_evolution_L1_stability`: `‖u(T) - v(T)‖ ≤ ‖u(0) - v(0)‖ + ∫₀ᵀ ‖f(s) - g(s)‖ ds`
     (proved unconditionally via the regularized norm `√(‖u - v‖² + ε²)` and `ε → 0⁺`).
2. **Brezis (1973) Theorem 3.2 — exact `O(1/t)` gradient-flow smoothing**:
   - `brezis_energy_smoothing`: `φ(u(t)) - φ(u*) ≤ ‖u(0) - u*‖² / (2 t)`;
   - `brezis_velocity_smoothing`: `‖u'(t)‖ ≤ ‖u(0) - u*‖ / t` via Brezis's `s ↦ s (φ(u(s)) - φ(u*))`
     identity;
   - `brezis_strongly_convex_linear_decay`: `φ(u(T)) - φ(u*) ≤ exp(-2 α T) (φ(u(0)) - φ(u*))`;
   - `jko_discrete_energy_smoothing`: exact discrete implicit-Euler
     `φ(x_N) - φ(u*) ≤ ‖x₀ - u*‖² / (2 N τ)`.
3. **Concrete instantiations**:
   - `heat1D_mode_smoothing`: `|u_k'(t)| ≤ |u₀| / t` uniformly over all heat modes `k`;
   - `tv1D_finite_time_extinction`: exact finite-time extinction `u(t) = 0` for `t ≥ |u₀|` of the
     1D total-variation flow `u' + sgn(u) ∋ 0`.
4. **Sharp non-gradient counterexample** (`skewRotation_maximal_monotone_no_smoothing`):
   `A(x, y) = (-y, x)` on `ℝ × ℝ` is monotone with surjective `I + A`, its flow preserves norms,
   yet `‖u'(t)‖ = ‖u(0)‖` identically — violating `‖u'(t)‖ ≤ C / t` for every `C`.

## References

* [brezis1973]
* [brezis2011]
* [evans2010]
* [pazy1983]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace Finset
open OptimizationDynamics.Operator.BrezisEkeland

namespace OptimizationDynamics.PDE.Parabolic.GradientFlowRegularity

section MonotoneContraction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Exact exponential contraction for `α`-strongly monotone evolutions** (includes `α = 0`
nonexpansiveness): if `u' = -a`, `v' = -b`, and `α ‖u(t) - v(t)‖² ≤ ⟪a(t) - b(t), u(t) - v(t)⟫`,
then `‖u(T) - v(T)‖ ≤ exp(-α T) ‖u(0) - v(0)‖`.
Adapted from [brezis1973]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis1973 "Chapter III" (relation := adapted)]
theorem monotone_evolution_exp_contraction {α T : ℝ} (hT : 0 ≤ T)
    {u v a b : ℝ → H}
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (-a t) t)
    (hv : ∀ t ∈ Icc 0 T, HasDerivAt v (-b t) t)
    (hmon : ∀ t ∈ Icc 0 T, α * ‖u t - v t‖ ^ 2 ≤ ⟪a t - b t, u t - v t⟫_ℝ) :
    ‖u T - v T‖ ≤ Real.exp (-α * T) * ‖u 0 - v 0‖ := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (2 * α * t) * ‖u t - v t‖ ^ 2
  have hg_d : ∀ t ∈ Icc 0 T,
      HasDerivAt g (Real.exp (2 * α * t) *
        (2 * α * ‖u t - v t‖ ^ 2 - 2 * ⟪a t - b t, u t - v t⟫_ℝ)) t := fun t ht ↦ by
    have hd_sub : HasDerivAt (fun s ↦ u s - v s) (-(a t - b t)) t :=
      ((hu t ht).sub (hv t ht)).congr_deriv (by abel)
    have hd_nsq : HasDerivAt (fun s ↦ ‖u s - v s‖ ^ 2) (-2 * ⟪a t - b t, u t - v t⟫_ℝ) t := by
      have h1 := hd_sub.inner ℝ hd_sub
      have heq : (fun s ↦ ⟪u s - v s, u s - v s⟫_ℝ) = fun s ↦ ‖u s - v s‖ ^ 2 := by
        ext s; exact real_inner_self_eq_norm_sq _
      rw [heq] at h1
      exact h1.congr_deriv (by
        rw [real_inner_comm (u t - v t) (-(a t - b t)), inner_neg_right,
          real_inner_comm (a t - b t) (u t - v t)]; ring)
    have he : HasDerivAt (fun s ↦ Real.exp (2 * α * s)) (2 * α * Real.exp (2 * α * t)) t :=
      ((Real.hasDerivAt_exp (2 * α * t)).comp t
        ((hasDerivAt_id' t).const_mul (2 * α))).congr_deriv (by ring)
    exact (he.mul hd_nsq).congr_deriv (by ring)
  have hanti : AntitoneOn g (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t ht ↦ (hg_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht_mem := interior_subset ht
        rw [(hg_d t ht_mem).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hmon t ht_mem]))
  have hle : g T ≤ g 0 := hanti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  dsimp only [g] at hle
  rw [mul_zero, Real.exp_zero, one_mul] at hle
  have hexp_inv : Real.exp (-2 * α * T) * Real.exp (2 * α * T) = 1 := by
    rw [← Real.exp_add, show -2 * α * T + 2 * α * T = 0 by ring, Real.exp_zero]
  have hsq : ‖u T - v T‖ ^ 2 ≤ (Real.exp (-α * T) * ‖u 0 - v 0‖) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-α * T) = -2 * α * T by push_cast; ring]
    calc ‖u T - v T‖ ^ 2
        = (Real.exp (-2 * α * T) * Real.exp (2 * α * T)) * ‖u T - v T‖ ^ 2 := by
            rw [hexp_inv, one_mul]
      _ = Real.exp (-2 * α * T) * (Real.exp (2 * α * T) * ‖u T - v T‖ ^ 2) := by ring
      _ ≤ Real.exp (-2 * α * T) * ‖u 0 - v 0‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- **Nonexpansiveness of monotone evolutions** (`α = 0` specialization).
Adapted from [brezis1973]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis1973 "Chapter III" (relation := adapted)]
theorem monotone_evolution_nonexpansive {T : ℝ} (hT : 0 ≤ T)
    {u v a b : ℝ → H}
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (-a t) t)
    (hv : ∀ t ∈ Icc 0 T, HasDerivAt v (-b t) t)
    (hmon : ∀ t ∈ Icc 0 T, 0 ≤ ⟪a t - b t, u t - v t⟫_ℝ) :
    ‖u T - v T‖ ≤ ‖u 0 - v 0‖ := by
  have h := monotone_evolution_exp_contraction (α := 0) hT hu hv
    (fun t ht ↦ by simpa only [zero_mul] using hmon t ht)
  simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul] using h

/-- **Exact `L¹`-forcing stability for monotone evolutions**:
if `u' + a = f` and `v' + b = g` with `⟪a - b, u - v⟫ ≥ 0`, then
`‖u(T) - v(T)‖ ≤ ‖u(0) - v(0)‖ + ∫₀ᵀ ‖f(s) - g(s)‖ ds`.
Adapted from [brezis1973]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis1973 "Chapter III" (relation := adapted)]
theorem monotone_evolution_L1_stability {T : ℝ} (hT : 0 ≤ T)
    {u v a b f g : ℝ → H}
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (f t - a t) t)
    (hv : ∀ t ∈ Icc 0 T, HasDerivAt v (g t - b t) t)
    (hmon : ∀ t ∈ Icc 0 T, 0 ≤ ⟪a t - b t, u t - v t⟫_ℝ)
    (hfg_c : ContinuousOn (fun s ↦ ‖f s - g s‖) (Icc 0 T)) :
    ‖u T - v T‖ ≤ ‖u 0 - v 0‖ + ∫ s in (0 : ℝ)..T, ‖f s - g s‖ := by
  -- Prove for every `ε > 0` using `ρ_ε(t) = √(‖u(t) - v(t)‖² + ε²)`, then let `ε → 0⁺`.
  have hε_bd : ∀ ε : ℝ, 0 < ε →
      ‖u T - v T‖ ≤ Real.sqrt (‖u 0 - v 0‖ ^ 2 + ε ^ 2) + ∫ s in (0 : ℝ)..T, ‖f s - g s‖ := by
    intro ε hε
    let ρ : ℝ → ℝ := fun t ↦ Real.sqrt (‖u t - v t‖ ^ 2 + ε ^ 2)
    have hρ_pos : ∀ t, 0 < ρ t := fun t ↦ Real.sqrt_pos.mpr (by positivity)
    have hρ_d : ∀ t ∈ Icc 0 T,
        HasDerivAt ρ (⟪f t - g t - (a t - b t), u t - v t⟫_ℝ / ρ t) t := fun t ht ↦ by
      have hd_sub : HasDerivAt (fun s ↦ u s - v s) (f t - g t - (a t - b t)) t :=
        ((hu t ht).sub (hv t ht)).congr_deriv (by abel)
      have hd_nsq : HasDerivAt (fun s ↦ ‖u s - v s‖ ^ 2 + ε ^ 2)
          (2 * ⟪f t - g t - (a t - b t), u t - v t⟫_ℝ) t := by
        have h1 := hd_sub.inner ℝ hd_sub
        have heq : (fun s ↦ ⟪u s - v s, u s - v s⟫_ℝ) = fun s ↦ ‖u s - v s‖ ^ 2 := by
          ext s; exact real_inner_self_eq_norm_sq _
        rw [heq] at h1
        exact (h1.add_const (ε ^ 2)).congr_deriv (by
          rw [real_inner_comm (u t - v t) (f t - g t - (a t - b t))]; ring)
      have hne : ‖u t - v t‖ ^ 2 + ε ^ 2 ≠ 0 := by positivity
      exact (hd_nsq.sqrt hne).congr_deriv (by dsimp only [ρ]; field_simp [(hρ_pos t).ne'])
    let hfun : ℝ → ℝ := fun t ↦ ρ t - ∫ s in (0 : ℝ)..t, ‖f s - g s‖
    have hh_d : ∀ t ∈ Ioo 0 T,
        HasDerivAt hfun (⟪f t - g t - (a t - b t), u t - v t⟫_ℝ / ρ t - ‖f t - g t‖) t :=
      fun t ht ↦ by
        have hi_t : IntervalIntegrable (fun s ↦ ‖f s - g s‖) volume 0 t :=
          (hfg_c.mono (by
            rw [Set.uIcc_of_le ht.1.le]; exact Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable
        have hca : ContinuousAt (fun s ↦ ‖f s - g s‖) t :=
          hfg_c.continuousAt (Icc_mem_nhds ht.1 ht.2)
        have hmeas : StronglyMeasurableAtFilter (fun s ↦ ‖f s - g s‖) (𝓝 t) volume :=
          (hfg_c.mono (Ioo_subset_Icc_self)).stronglyMeasurableAtFilter isOpen_Ioo t ht
        have hint_d := intervalIntegral.integral_hasDerivAt_right hi_t hmeas hca
        exact (hρ_d t (Ioo_subset_Icc_self ht)).sub hint_d
    have hh_cont : ContinuousOn hfun (Icc 0 T) := by
      have hρ_c : ContinuousOn ρ (Icc 0 T) := fun t ht ↦
        (hρ_d t ht).continuousAt.continuousWithinAt
      have hint_int : IntegrableOn (fun s ↦ ‖f s - g s‖) (Set.uIcc 0 T) volume := by
        rw [Set.uIcc_of_le hT]; exact hfg_c.integrableOn_Icc
      have hint_c : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, ‖f s - g s‖) (Icc 0 T) :=
        (intervalIntegral.continuousOn_primitive_interval hint_int).mono (by rw [Set.uIcc_of_le hT])
      exact hρ_c.sub hint_c
    have hh_anti : AntitoneOn hfun (Icc 0 T) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hh_cont
        (fun t ht ↦ (hh_d t (by rwa [interior_Icc] at ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          have ht' : t ∈ Ioo 0 T := by rwa [interior_Icc] at ht
          rw [(hh_d t ht').deriv]
          have h1 : ⟪f t - g t - (a t - b t), u t - v t⟫_ℝ ≤ ‖f t - g t‖ * ρ t := by
            rw [inner_sub_left]
            have hm := hmon t (Ioo_subset_Icc_self ht')
            have hcs := real_inner_le_norm (f t - g t) (u t - v t)
            have hnorm_le : ‖u t - v t‖ ≤ ρ t :=
              Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])
            have hmul : ‖f t - g t‖ * ‖u t - v t‖ ≤ ‖f t - g t‖ * ρ t :=
              mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg _)
            linarith
          have := (div_le_iff₀ (hρ_pos t)).mpr h1
          linarith)
    have hle : hfun T ≤ hfun 0 := hh_anti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
    dsimp only [hfun] at hle
    simp only [intervalIntegral.integral_same, sub_zero] at hle
    have hnormT : ‖u T - v T‖ ≤ ρ T :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])
    have h0_eq : ρ 0 = Real.sqrt (‖u 0 - v 0‖ ^ 2 + ε ^ 2) := rfl
    linarith
  have hlim : Tendsto (fun ε : ℝ ↦
      Real.sqrt (‖u 0 - v 0‖ ^ 2 + ε ^ 2) + ∫ s in (0 : ℝ)..T, ‖f s - g s‖)
      (𝓝[>] 0) (𝓝 (‖u 0 - v 0‖ + ∫ s in (0 : ℝ)..T, ‖f s - g s‖)) := by
    have hc : Continuous (fun ε : ℝ ↦
        Real.sqrt (‖u 0 - v 0‖ ^ 2 + ε ^ 2) + ∫ s in (0 : ℝ)..T, ‖f s - g s‖) :=
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))).add continuous_const
    have h := (hc.continuousAt (x := 0)).tendsto
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq (norm_nonneg _)] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hε_bd ε hε)

end MonotoneContraction

section BrezisSmoothing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Brezis (1973) Theorem 3.2(a) — exact `O(1 / t)` energy smoothing** for subdifferential
gradient flows `-u'(s) ∈ ∂φ(u(s))`:
`φ(u(t)) - φ(u*) ≤ ‖u(0) - u*‖² / (2 t)` for ALL `t > 0`.
Adapted from [brezis1973]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis1973 "Chapter III, Theorem 3.2" (relation := adapted)]
theorem brezis_energy_smoothing {φ : H → ℝ} {u u' : ℝ → H} {uStar : H} {t : ℝ} (ht : 0 < t)
    (hu : ∀ s ∈ Icc 0 t, HasDerivAt u (u' s) s)
    (hsub : ∀ s ∈ Icc 0 t, IsSubgrad φ (u s) (-u' s))
    (hE_anti : AntitoneOn (fun s ↦ φ (u s) - φ uStar) (Icc 0 t))
    (hE_c : ContinuousOn (fun s ↦ φ (u s) - φ uStar) (Icc 0 t)) :
    φ (u t) - φ uStar ≤ ‖u 0 - uStar‖ ^ 2 / (2 * t) := by
  -- From EVI: `d/ds (½ ‖u(s) - u*‖² + ∫₀ˢ (φ(u(r)) - φ(u*)) dr) ≤ 0`.
  let G : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ‖u s - uStar‖ ^ 2 +
    ∫ r in (0 : ℝ)..s, (φ (u r) - φ uStar)
  have hG_d : ∀ s ∈ Ioo 0 t,
      HasDerivAt G (⟪u' s, u s - uStar⟫_ℝ + (φ (u s) - φ uStar)) s := fun s hs ↦ by
    have hd_sub : HasDerivAt (fun r ↦ u r - uStar) (u' s) s :=
      (hu s (Ioo_subset_Icc_self hs)).sub_const uStar
    have hd_nsq : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * ‖u r - uStar‖ ^ 2)
        ⟪u' s, u s - uStar⟫_ℝ s := by
      have h1 := hd_sub.inner ℝ hd_sub
      have heq : (fun r ↦ ⟪u r - uStar, u r - uStar⟫_ℝ) = fun r ↦ ‖u r - uStar‖ ^ 2 := by
        ext r; exact real_inner_self_eq_norm_sq _
      rw [heq] at h1
      exact (h1.const_mul (1 / 2 : ℝ)).congr_deriv (by
        rw [real_inner_comm (u s - uStar) (u' s)]; ring)
    have hi_s : IntervalIntegrable (fun r ↦ φ (u r) - φ uStar) volume 0 s :=
      (hE_c.mono (by
        rw [Set.uIcc_of_le hs.1.le]; exact Icc_subset_Icc le_rfl hs.2.le)).intervalIntegrable
    have hca : ContinuousAt (fun r ↦ φ (u r) - φ uStar) s :=
      hE_c.continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hmeas : StronglyMeasurableAtFilter (fun r ↦ φ (u r) - φ uStar) (𝓝 s) volume :=
      (hE_c.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
    exact hd_nsq.add (intervalIntegral.integral_hasDerivAt_right hi_s hmeas hca)
  have hG_c : ContinuousOn G (Icc 0 t) := by
    have hu_c : ContinuousOn u (Icc 0 t) := fun s hs ↦ (hu s hs).continuousAt.continuousWithinAt
    have h1 : ContinuousOn (fun s ↦ (1 / 2 : ℝ) * ‖u s - uStar‖ ^ 2) (Icc 0 t) :=
      continuousOn_const.mul ((hu_c.sub continuousOn_const).norm.pow 2)
    have hint_int : IntegrableOn (fun r ↦ φ (u r) - φ uStar) (Set.uIcc 0 t) volume := by
      rw [Set.uIcc_of_le ht.le]; exact hE_c.integrableOn_Icc
    have h2 : ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, (φ (u r) - φ uStar)) (Icc 0 t) :=
      (intervalIntegral.continuousOn_primitive_interval hint_int).mono
        (by rw [Set.uIcc_of_le ht.le])
    exact h1.add h2
  have hG_anti : AntitoneOn G (Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hG_c
      (fun s hs ↦ (hG_d s (by rwa [interior_Icc] at hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        have hs' : s ∈ Ioo 0 t := by rwa [interior_Icc] at hs
        rw [(hG_d s hs').deriv]
        have hsg := hsub s (Ioo_subset_Icc_self hs') uStar
        rw [inner_neg_left, show uStar - u s = -(u s - uStar) by abel, inner_neg_right,
          neg_neg] at hsg
        linarith)
  have hle : G t ≤ G 0 := hG_anti (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le
  dsimp only [G] at hle
  simp only [intervalIntegral.integral_same, add_zero] at hle
  have hint_lo : t * (φ (u t) - φ uStar) ≤ ∫ r in (0 : ℝ)..t, (φ (u r) - φ uStar) := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) ht.le
      (continuous_const.intervalIntegrable 0 t)
      ((hE_c.mono (by rw [Set.uIcc_of_le ht.le])).intervalIntegrable)
      (fun r hr ↦ hE_anti hr (right_mem_Icc.mpr ht.le) hr.2)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] using hm
  have hsq_nn : 0 ≤ (1 / 2 : ℝ) * ‖u t - uStar‖ ^ 2 := by positivity
  rw [le_div_iff₀ (by positivity : 0 < 2 * t)]
  linarith

omit [InnerProductSpace ℝ H] in
/-- **Brezis (1973) Theorem 3.2(b) — exact `O(1 / t)` velocity smoothing** for gradient flows:
using the magic identity `∫₀ᵗ s ‖u'(s)‖² ds = ∫₀ᵗ (φ(u(s)) - φ(u*)) ds - t (φ(u(t)) - φ(u*))`,
proves `‖u'(t)‖ ≤ ‖u(0) - u*‖ / t` for ALL `t > 0`.
Adapted from [brezis1973]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis1973 "Chapter III, Theorem 3.2" (relation := adapted)]
theorem brezis_velocity_smoothing {φ : H → ℝ} {u u' : ℝ → H} {uStar : H} {t : ℝ} (ht : 0 < t)
    (hmin : ∀ x : H, φ uStar ≤ φ x)
    (hE_d : ∀ s ∈ Icc 0 t, HasDerivAt (fun r ↦ φ (u r) - φ uStar) (-(‖u' s‖ ^ 2)) s)
    (hE_int : ∫ r in (0 : ℝ)..t, (φ (u r) - φ uStar) ≤ (1 / 2 : ℝ) * ‖u 0 - uStar‖ ^ 2)
    (hvel_anti : AntitoneOn (fun s ↦ ‖u' s‖ ^ 2) (Icc 0 t))
    (hvel_c : ContinuousOn (fun s ↦ ‖u' s‖ ^ 2) (Icc 0 t)) :
    ‖u' t‖ ≤ ‖u 0 - uStar‖ / t := by
  have hE_c : ContinuousOn (fun r ↦ φ (u r) - φ uStar) (Icc 0 t) :=
    fun s hs ↦ (hE_d s hs).continuousAt.continuousWithinAt
  have hprod_d : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r ↦ r * (φ (u r) - φ uStar))
        ((φ (u s) - φ uStar) - s * ‖u' s‖ ^ 2) s := fun s hs ↦ by
    rw [Set.uIcc_of_le ht.le] at hs
    exact ((hasDerivAt_id' s).mul (hE_d s hs)).congr_deriv (by ring)
  have hprod_c : ContinuousOn (fun s ↦ (φ (u s) - φ uStar) - s * ‖u' s‖ ^ 2) (Icc 0 t) :=
    hE_c.sub (continuousOn_id.mul hvel_c)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_d
    ((hprod_c.mono (by rw [Set.uIcc_of_le ht.le])).intervalIntegrable)
  rw [zero_mul, sub_zero] at hftc
  have hiE : IntervalIntegrable (fun s ↦ φ (u s) - φ uStar) volume 0 t :=
    (hE_c.mono (by rw [Set.uIcc_of_le ht.le])).intervalIntegrable
  have hiS : IntervalIntegrable (fun s ↦ s * ‖u' s‖ ^ 2) volume 0 t :=
    ((continuousOn_id.mul hvel_c).mono (by rw [Set.uIcc_of_le ht.le])).intervalIntegrable
  rw [intervalIntegral.integral_sub hiE hiS] at hftc
  have hEt_nn : 0 ≤ t * (φ (u t) - φ uStar) :=
    mul_nonneg ht.le (sub_nonneg.mpr (hmin (u t)))
  have hlo : (1 / 2 : ℝ) * t ^ 2 * ‖u' t‖ ^ 2 ≤ ∫ s in (0 : ℝ)..t, s * ‖u' s‖ ^ 2 := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) ht.le
      ((continuous_id.mul continuous_const).intervalIntegrable 0 t) hiS
      (fun s hs ↦ mul_le_mul_of_nonneg_left
        (hvel_anti hs (right_mem_Icc.mpr ht.le) hs.2) hs.1)
    have hlin : ∫ s in (0 : ℝ)..t, s * ‖u' t‖ ^ 2 = (1 / 2 : ℝ) * t ^ 2 * ‖u' t‖ ^ 2 := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun r ↦ (1 / 2 : ℝ) * r ^ 2 * ‖u' t‖ ^ 2) (s * ‖u' t‖ ^ 2) s :=
        fun s _ ↦ ((((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).mul_const
          (‖u' t‖ ^ 2)).congr_deriv (by ring))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_id.mul continuous_const).intervalIntegrable 0 t)]
      ring
    dsimp only [Pi.mul_apply, id_eq] at hm
    linarith
  have hsq : ‖u' t‖ ^ 2 ≤ (‖u 0 - uStar‖ / t) ^ 2 := by
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos ht)]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- **Linear energy convergence under the `α`-Polyak–Łojasiewicz inequality**:
if `d/ds (φ(u(s)) - φ(u*)) = -‖u'(s)‖²` and `2 α (φ(u(s)) - φ(u*)) ≤ ‖u'(s)‖²`, then
`φ(u(T)) - φ(u*) ≤ exp(-2 α T) (φ(u(0)) - φ(u*))`.
Adapted from [brezis1973]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis1973 "Chapter III" (relation := adapted)]
theorem brezis_strongly_convex_linear_decay {α T : ℝ} (hT : 0 ≤ T)
    {E velSq : ℝ → ℝ}
    (hE_d : ∀ t ∈ Icc 0 T, HasDerivAt E (-velSq t) t)
    (hPL : ∀ t ∈ Icc 0 T, 2 * α * E t ≤ velSq t) :
    E T ≤ Real.exp (-2 * α * T) * E 0 := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (2 * α * t) * E t
  have hg_d : ∀ t ∈ Icc 0 T,
      HasDerivAt g (Real.exp (2 * α * t) * (2 * α * E t - velSq t)) t := fun t ht ↦ by
    have he : HasDerivAt (fun s ↦ Real.exp (2 * α * s)) (2 * α * Real.exp (2 * α * t)) t :=
      ((Real.hasDerivAt_exp (2 * α * t)).comp t
        ((hasDerivAt_id' t).const_mul (2 * α))).congr_deriv (by ring)
    exact (he.mul (hE_d t ht)).congr_deriv (by ring)
  have hanti : AntitoneOn g (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t ht ↦ (hg_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht_mem := interior_subset ht
        rw [(hg_d t ht_mem).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hPL t ht_mem]))
  have hle : g T ≤ g 0 := hanti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  dsimp only [g] at hle
  rw [mul_zero, Real.exp_zero, one_mul] at hle
  have hexp_inv : Real.exp (-2 * α * T) * Real.exp (2 * α * T) = 1 := by
    rw [← Real.exp_add, show -2 * α * T + 2 * α * T = 0 by ring, Real.exp_zero]
  calc E T = (Real.exp (-2 * α * T) * Real.exp (2 * α * T)) * E T := by rw [hexp_inv, one_mul]
    _ = Real.exp (-2 * α * T) * (Real.exp (2 * α * T) * E T) := by ring
    _ ≤ Real.exp (-2 * α * T) * E 0 := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

/-- **Discrete JKO / implicit-Euler `O(1 / (N τ))` energy smoothing** for any step size `τ > 0`
and sequence satisfying `-((x (k+1) - x k) / τ) ∈ ∂φ(x (k+1))`:
`φ(x N) - φ(u*) ≤ ‖x 0 - u*‖² / (2 N τ)`.
Adapted from [brezis1973]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis1973 "Chapter III" (relation := adapted)]
theorem jko_discrete_energy_smoothing {φ : H → ℝ} {x : ℕ → H} {uStar : H}
    {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 0 < N)
    (hstep : ∀ k : ℕ, IsSubgrad φ (x (k + 1)) (-(τ⁻¹ • (x (k + 1) - x k)))) :
    φ (x N) - φ uStar ≤ ‖x 0 - uStar‖ ^ 2 / (2 * (N : ℝ) * τ) := by
  have hE_anti : ∀ k : ℕ, φ (x (k + 1)) ≤ φ (x k) := fun k ↦ by
    have h := hstep k (x k)
    rw [inner_neg_left, inner_smul_left] at h
    have hneg : -(τ⁻¹ * ⟪x (k + 1) - x k, x k - x (k + 1)⟫_ℝ) =
        τ⁻¹ * ‖x (k + 1) - x k‖ ^ 2 := by
      rw [show x k - x (k + 1) = -(x (k + 1) - x k) by abel, inner_neg_right,
        real_inner_self_eq_norm_sq]; ring
    simp only [RCLike.conj_to_real] at h
    linarith [mul_nonneg (inv_nonneg.mpr hτ.le) (sq_nonneg ‖x (k + 1) - x k‖)]
  have hE_le_N : ∀ k : ℕ, k ≤ N → φ (x N) ≤ φ (x k) := by
    intro k hk
    clear hN
    induction hk with
    | refl => exact le_rfl
    | @step m hm ih => exact (hE_anti m).trans ih
  have hdist : ∀ k : ℕ,
      2 * τ * (φ (x (k + 1)) - φ uStar) ≤ ‖x k - uStar‖ ^ 2 - ‖x (k + 1) - uStar‖ ^ 2 :=
    fun k ↦ by
      have h := hstep k uStar
      rw [inner_neg_left, inner_smul_left] at h
      simp only [RCLike.conj_to_real] at h
      have h2 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * τ)
      have hcancel : 2 * τ * (-(τ⁻¹ * ⟪x (k + 1) - x k, uStar - x (k + 1)⟫_ℝ)) =
          2 * ⟪x (k + 1) - x k, x (k + 1) - uStar⟫_ℝ := by
        rw [show uStar - x (k + 1) = -(x (k + 1) - uStar) by abel, inner_neg_right]
        field_simp [hτ.ne']
      rw [mul_add, hcancel] at h2
      have hpyth : ‖x k - uStar‖ ^ 2 =
          ‖x (k + 1) - uStar‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2 -
            2 * ⟪x (k + 1) - x k, x (k + 1) - uStar⟫_ℝ := by
        have : x k - uStar = (x (k + 1) - uStar) - (x (k + 1) - x k) := by abel
        rw [this, norm_sub_sq_real, real_inner_comm (x (k + 1) - uStar) (x (k + 1) - x k)]; ring
      nlinarith [sq_nonneg ‖x (k + 1) - x k‖]
  have hsum : ∑ k ∈ range N, (2 * τ * (φ (x (k + 1)) - φ uStar)) ≤
      ∑ k ∈ range N, (‖x k - uStar‖ ^ 2 - ‖x (k + 1) - uStar‖ ^ 2) :=
    sum_le_sum fun k _ ↦ hdist k
  have htele : ∀ m : ℕ, ∑ k ∈ range m, (‖x k - uStar‖ ^ 2 - ‖x (k + 1) - uStar‖ ^ 2) =
      ‖x 0 - uStar‖ ^ 2 - ‖x m - uStar‖ ^ 2 := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; ring
  rw [htele N] at hsum
  have hlo : (N : ℝ) * (2 * τ * (φ (x N) - φ uStar)) ≤
      ∑ k ∈ range N, (2 * τ * (φ (x (k + 1)) - φ uStar)) := by
    calc (N : ℝ) * (2 * τ * (φ (x N) - φ uStar))
        = ∑ _k ∈ range N, (2 * τ * (φ (x N) - φ uStar)) := by
            rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ range N, (2 * τ * (φ (x (k + 1)) - φ uStar)) :=
            sum_le_sum fun k hk ↦
              mul_le_mul_of_nonneg_left
                (sub_le_sub_right (hE_le_N (k + 1) (Nat.succ_le_of_lt (mem_range.mp hk))) _)
                (by positivity)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [le_div_iff₀ (by positivity : 0 < 2 * (N : ℝ) * τ)]
  nlinarith [sq_nonneg ‖x N - uStar‖]

end BrezisSmoothing

section ExamplesAndCounterexample

/-- **1D Dirichlet heat-mode `O(1 / t)` smoothing**: for every mode `λ ≥ 0` and every `t > 0`,
`|u'(t)| = λ exp(-λ t) |u₀| ≤ |u₀| / t` uniformly in `λ` (even for rough `L² \\ H²` data).
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
theorem heat1D_mode_smoothing {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (u₀ : ℝ) :
    |(-lam * Real.exp (-lam * t) * u₀)| ≤ |u₀| / t := by
  have h1 : lam * t ≤ Real.exp (lam * t) := by linarith [Real.add_one_le_exp (lam * t)]
  have h2 : lam * Real.exp (-lam * t) ≤ 1 / t := by
    have hmul : lam * t * Real.exp (-lam * t) ≤ 1 := by
      calc lam * t * Real.exp (-lam * t)
          ≤ Real.exp (lam * t) * Real.exp (-lam * t) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    rw [le_div_iff₀ ht]; linarith
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hlam, abs_of_pos (Real.exp_pos _)]
  calc lam * Real.exp (-lam * t) * |u₀|
      ≤ (1 / t) * |u₀| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    _ = |u₀| / t := by ring

/-- **Finite-time extinction of the 1D total-variation / sign subdifferential flow**
`u' + sgn(u) ∋ 0` (`φ(u) = |u|`): `u(t) = sgn(u₀) max(|u₀| - t, 0)` vanishes identically for
ALL `t ≥ |u₀|` (strictly faster than any exponential decay!).
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 5" (relation := adapted)]
theorem tv1D_finite_time_extinction (u₀ : ℝ) :
    let u : ℝ → ℝ := fun t ↦ (if 0 ≤ u₀ then (1 : ℝ) else -1) * max (|u₀| - t) 0
    u 0 = u₀ ∧ ∀ t ≥ |u₀|, u t = 0 := by
  intro u
  refine ⟨?_, fun t ht ↦ ?_⟩
  · dsimp only [u]
    rw [sub_zero, max_eq_left (abs_nonneg u₀)]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push Not at h; rw [abs_of_neg h]; ring
  · dsimp only [u]
    rw [max_eq_right (by linarith), mul_zero]

/-- Skew-symmetric rotation operator `A(x, y) = (-y, x)` on `ℝ × ℝ`. -/
def skewRotation : ℝ × ℝ → ℝ × ℝ := fun z ↦ (-z.2, z.1)

/-- **Sharp counterexample — non-gradient maximal monotone operator has NO smoothing effect**:
`skewRotation(x, y) = (-y, x)` on `ℝ × ℝ` satisfies:
1. Exact monotonicity (`(A z₁ - A z₂) · (z₁ - z₂) = 0`);
2. Maximality: `I + A` is surjective on `ℝ × ℝ`;
3. Exact unit-speed rotation solution `u(t)` with `u'(t) = -A(u(t))` and `‖u'(t)‖² = ‖u(0)‖²`
   for ALL `t ∈ ℝ`;
4. For every `u₀ ≠ (0, 0)`, NO constant `C` satisfies `∀ t > 0, ‖u'(t)‖ ≤ C / t`!
Adapted from [brezis1973]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis1973 "Chapter III" (relation := adapted)]
theorem skewRotation_maximal_monotone_no_smoothing (z₀ : ℝ × ℝ) (hz₀ : z₀ ≠ (0, 0)) :
    (∀ z₁ z₂ : ℝ × ℝ,
      ((skewRotation z₁).1 - (skewRotation z₂).1) * (z₁.1 - z₂.1) +
      ((skewRotation z₁).2 - (skewRotation z₂).2) * (z₁.2 - z₂.2) = 0) ∧
    (∀ w : ℝ × ℝ, ∃ z : ℝ × ℝ, (z.1 + (skewRotation z).1, z.2 + (skewRotation z).2) = w) ∧
    (let u : ℝ → ℝ × ℝ := fun t ↦
      (Real.cos t * z₀.1 + Real.sin t * z₀.2, -Real.sin t * z₀.1 + Real.cos t * z₀.2)
     let u' : ℝ → ℝ × ℝ := fun t ↦ -skewRotation (u t)
     (∀ t : ℝ, HasDerivAt (fun s ↦ (u s).1) (u' t).1 t ∧
               HasDerivAt (fun s ↦ (u s).2) (u' t).2 t) ∧
     (∀ t : ℝ, (u' t).1 ^ 2 + (u' t).2 ^ 2 = z₀.1 ^ 2 + z₀.2 ^ 2) ∧
     ¬ ∃ C : ℝ, ∀ t > 0, Real.sqrt ((u' t).1 ^ 2 + (u' t).2 ^ 2) ≤ C / t) := by
  refine ⟨fun z₁ z₂ ↦ by dsimp only [skewRotation]; ring,
    fun w ↦ ⟨((w.1 + w.2) / 2, (w.2 - w.1) / 2), by dsimp only [skewRotation]; ext <;> ring⟩, ?_⟩
  intro u u'
  have hspeed : ∀ t : ℝ, (u' t).1 ^ 2 + (u' t).2 ^ 2 = z₀.1 ^ 2 + z₀.2 ^ 2 := fun t ↦ by
    simp only [u', u, skewRotation, Prod.fst_neg, Prod.snd_neg, neg_neg]
    have hcs := Real.sin_sq_add_cos_sq t
    calc (-Real.sin t * z₀.1 + Real.cos t * z₀.2) ^ 2 +
          (-(Real.cos t * z₀.1 + Real.sin t * z₀.2)) ^ 2
        = (Real.sin t ^ 2 + Real.cos t ^ 2) * (z₀.1 ^ 2 + z₀.2 ^ 2) := by ring
      _ = z₀.1 ^ 2 + z₀.2 ^ 2 := by rw [hcs, one_mul]
  refine ⟨fun t ↦ ⟨?_, ?_⟩, hspeed, ?_⟩
  · simp only [u, u', skewRotation, Prod.fst_neg, neg_neg]
    exact (((Real.hasDerivAt_cos t).mul_const z₀.1).add
      ((Real.hasDerivAt_sin t).mul_const z₀.2)).congr_deriv (by ring)
  · simp only [u, u', skewRotation, Prod.snd_neg]
    exact ((((Real.hasDerivAt_sin t).neg).mul_const z₀.1).add
      ((Real.hasDerivAt_cos t).mul_const z₀.2)).congr_deriv (by ring)
  · rintro ⟨C, hC⟩
    have hpos_sq : 0 < z₀.1 ^ 2 + z₀.2 ^ 2 := by
      by_contra h
      push Not at h
      have h1 : z₀.1 = 0 := by nlinarith [sq_nonneg z₀.1, sq_nonneg z₀.2]
      have h2 : z₀.2 = 0 := by nlinarith [sq_nonneg z₀.1, sq_nonneg z₀.2]
      exact hz₀ (Prod.ext h1 h2)
    set r : ℝ := Real.sqrt (z₀.1 ^ 2 + z₀.2 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos_sq
    let t : ℝ := max 1 (max C 1 / r + 1)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hbd := hC t ht_pos
    rw [hspeed t] at hbd
    have hmul : r * t ≤ C := (le_div_iff₀ ht_pos).mp hbd
    have ht_ge : max C 1 / r + 1 ≤ t := le_max_right _ _
    have hbig : max C 1 + r ≤ r * t := by
      calc max C 1 + r = r * (max C 1 / r + 1) := by field_simp [hr_pos.ne']
        _ ≤ r * t := mul_le_mul_of_nonneg_left ht_ge hr_pos.le
    linarith [le_max_left C 1]

end ExamplesAndCounterexample

end OptimizationDynamics.PDE.Parabolic.GradientFlowRegularity
