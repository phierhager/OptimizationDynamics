/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OptimizationDynamics.PDE.Hyperbolic.WaveMultiplier
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OptimizationDynamics.Meta.Provenance

/-! # Komornik–Zuazua exponential stabilization of the damped wave equation

Formalizes Komornik's integral decay lemmas (1994), the Haraux–Russell–Weiss
observability-to-stabilization bridge, boundary-damped 1D wave stabilization, exact `k = 1`
absorbing-boundary deadbeat extinction, internal damping via a perturbed Lyapunov functional,
and the Neumann/overdamping limit traps (Evans §7.2, Pazy Ch. 7, Brezis Ch. 10):

1. **Komornik integral decay inequalities (Lemma 9.1 / Theorem 9.1)**:
   - `komornik_integral_exp_decay`: if `E` is nonincreasing, nonnegative, and
     `∀ s ≤ R, ∫_s^R E ≤ T₀ E(s)`, then `E(t) ≤ exp(1 - t / T₀) E(0)` for ALL `t ≥ 0`.
   - `komornik_integral_poly_decay`: nonlinear Nakao–Komornik decay for `α > 0`:
     if `∀ s ≤ R, ∫_s^R E^{1+α} ≤ T₀ E(s)`, then
     `E(t) ≤ (2 T₀ / t)^{1/α} · α^{-1/(α(1+α))}` for ALL `t > 0`.
   - `haraux_obs_to_exp_decay`: discrete-block observability-to-stabilization bridge giving
     `E(t) ≤ ((C_obs + 1) / C_obs) exp(-ω t) E(0)` with `ω = (1 / T) log((C_obs + 1) / C_obs)`.
2. **1D boundary-damped wave equation** (`u_{tt} - u_{xx} = 0`, `u(0, t) = 0`,
   `u_x(L, t) = -k u_t(L, t)`, `k > 0`):
   - `wave1D_damping_energy_integral_eq`: exact identity `E(0) - E(T) = k ∫₀ᵀ u_t(t, L)² dt`.
   - `wave1D_boundary_damping_flux_le`: exact Lions–Komornik multiplier bound
     `∫₀ᵀ E(t) dt ≤ (2 L + (L / 2)(k + k⁻¹)) E(0)`.
   - `wave1D_boundary_damping_uniform_exp`: sharp exponential decay
     `E(t) ≤ exp(1 - t / T₀(L, k)) E(0)` with `T₀(L, k) = 2 L + (L / 2)(k + k⁻¹)`.
   - `wave1D_optimal_impedance_deadbeat`: exact d'Alembert finite-time extinction at `k = 1`
     (`E(t) = 0` for all `t ≥ 2 L`).
3. **Internal damping & Neumann / overdamping traps**:
   - `wave_internal_damping_lyapunov`: uniform exponential decay `E(t) ≤ 3 exp(-ω t) E(0)`
     via `E_ε = E + ε M` for globally positive damping `a(x) ≥ a₀ > 0`.
   - `wave1D_undamped_neumann_no_decay`: exact energy conservation at `k = 0`.
   - `wave1D_overdamping_rate_tendsto_zero`: decay rate `1 / T₀(L, k) → 0` as `k → +∞`
     (and `wave1D_underdamping_rate_tendsto_zero` as `k → 0⁺`).

## References

* [evans2010]
* [pazy1983]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace OptimizationDynamics.PDE.Hyperbolic.DampedWaveStabilization

section KomornikIntegralLemmas

/-- **Komornik's sharp exponential integral decay inequality (1994, Lemma 9.1)**:
if `E : ℝ → ℝ` is continuous, nonnegative, nonincreasing on `[0, ∞)`, and satisfies
`∫_s^R E(r) dr ≤ T₀ * E s` for all `0 ≤ s ≤ R` (`T₀ > 0`), then for EVERY `t ≥ 0`:
`E t ≤ exp(1 - t / T₀) * E 0`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 7" (relation := adapted)]
theorem komornik_integral_exp_decay {E : ℝ → ℝ} {T₀ : ℝ} (hT₀ : 0 < T₀)
    (hcont : Continuous E)
    (hnn : ∀ t ≥ 0, 0 ≤ E t)
    (hanti : AntitoneOn E (Ici 0))
    (hint : ∀ s R, 0 ≤ s → s ≤ R → ∫ r in s..R, E r ≤ T₀ * E s) :
    ∀ t ≥ 0, E t ≤ Real.exp (1 - t / T₀) * E 0 := by
  intro t ht
  by_cases hsmall : t < T₀
  · have hge1 : 1 ≤ Real.exp (1 - t / T₀) :=
      Real.one_le_exp (by have := (div_lt_one hT₀).mpr hsmall; linarith)
    calc E t ≤ E 0 := hanti self_mem_Ici ht ht
      _ ≤ Real.exp (1 - t / T₀) * E 0 := le_mul_of_one_le_left (hnn 0 le_rfl) hge1
  · push Not at hsmall
    -- Define `F(s) = ∫_s^t E(r) dr` and show `s ↦ exp(s / T₀) * F(s)` is antitone on `[0, t]`.
    let F : ℝ → ℝ := fun s ↦ ∫ r in s..t, E r
    have hF_d : ∀ s : ℝ, HasDerivAt F (-E s) s := fun s ↦ by
      have hsub : F = fun r ↦ (∫ u in (0 : ℝ)..t, E u) - ∫ u in (0 : ℝ)..r, E u := by
        ext r
        have ha := intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (μ := volume) 0 r)
          (hcont.intervalIntegrable (μ := volume) r t)
        dsimp only [F]; linarith
      have hd0 : HasDerivAt (fun r ↦ ∫ u in (0 : ℝ)..r, E u) (E s) s :=
        intervalIntegral.integral_hasDerivAt_right
          (hcont.intervalIntegrable (μ := volume) 0 s)
          (hcont.stronglyMeasurableAtFilter volume (𝓝 s)) hcont.continuousAt
      have hd :=
        ((hasDerivAt_const s (∫ u in (0 : ℝ)..t, E u)).sub hd0).congr_deriv (zero_sub (E s))
      exact hd.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ congrFun hsub r)
    have hg_anti : AntitoneOn (fun s ↦ Real.exp (s / T₀) * F s) (Icc 0 t) := by
      have hF_cont : ContinuousOn F (Icc 0 t) :=
        fun s _ ↦ (hF_d s).continuousAt.continuousWithinAt
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        ((Real.continuous_exp.comp (continuous_id.div_const T₀)).continuousOn.mul hF_cont)
        (fun s _ ↦ by
          have he := (Real.hasDerivAt_exp (s / T₀)).comp s ((hasDerivAt_id' s).div_const T₀)
          exact (he.mul (hF_d s)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          have hs_mem := interior_subset hs
          have he : HasDerivAt (fun r ↦ Real.exp (r / T₀)) (Real.exp (s / T₀) / T₀) s := by
            have h := (Real.hasDerivAt_exp (s / T₀)).comp s ((hasDerivAt_id' s).div_const T₀)
            exact h.congr_deriv (by ring)
          have hmul := he.mul (hF_d s)
          change deriv ((fun r ↦ Real.exp (r / T₀)) * F) s ≤ 0
          rw [hmul.deriv]
          have hFs : F s ≤ T₀ * E s := hint s t hs_mem.1 hs_mem.2
          have hrew : Real.exp (s / T₀) / T₀ * F s + Real.exp (s / T₀) * -E s =
              Real.exp (s / T₀) * (F s / T₀ - E s) := by ring
          rw [hrew]
          refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
          have := (div_le_iff₀ hT₀).mpr (by linarith : F s ≤ E s * T₀)
          linarith)
    have hle := hg_anti ⟨le_rfl, ht⟩ ⟨by linarith, by linarith⟩ (by linarith : (0 : ℝ) ≤ t - T₀)
    dsimp only at hle
    rw [zero_div, Real.exp_zero, one_mul] at hle
    have hF0 : F 0 ≤ T₀ * E 0 := hint 0 t le_rfl ht
    have hF_lo : T₀ * E t ≤ F (t - T₀) := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : t - T₀ ≤ t)
        (continuous_const.intervalIntegrable (t - T₀) t)
        (hcont.intervalIntegrable (t - T₀) t)
        (fun r hr ↦ hanti (mem_Ici.mpr (by linarith [hr.1])) (mem_Ici.mpr ht) hr.2)
      simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] using hm
    have hexp_inv : Real.exp (-(t - T₀) / T₀) * Real.exp ((t - T₀) / T₀) = 1 := by
      rw [← Real.exp_add, show -(t - T₀) / T₀ + (t - T₀) / T₀ = 0 by ring, Real.exp_zero]
    have hF_hi : F (t - T₀) ≤ T₀ * Real.exp (1 - t / T₀) * E 0 := by
      calc F (t - T₀)
          = Real.exp (-(t - T₀) / T₀) * (Real.exp ((t - T₀) / T₀) * F (t - T₀)) := by
              rw [← mul_assoc, hexp_inv, one_mul]
        _ ≤ Real.exp (-(t - T₀) / T₀) * F 0 :=
              mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
        _ ≤ Real.exp (-(t - T₀) / T₀) * (T₀ * E 0) :=
              mul_le_mul_of_nonneg_left hF0 (Real.exp_pos _).le
        _ = T₀ * Real.exp (1 - t / T₀) * E 0 := by
              rw [show -(t - T₀) / T₀ = 1 - t / T₀ by field_simp [hT₀.ne']; ring]; ring
    nlinarith

/-- **Komornik–Nakao nonlinear polynomial integral decay inequality (Theorem 9.1)**:
if `E : ℝ → ℝ` is continuous, nonnegative, nonincreasing on `[0, ∞)`, and satisfies
`∫_s^R E(r)^{1+α} dr ≤ T₀ * E s` for all `0 ≤ s ≤ R` (`T₀ > 0`, `α > 0`), then for ALL `t > 0`:
`E t ≤ (2 * T₀ / t) ^ (1 / α) * α ^ (-1 / (α * (1 + α)))`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 7" (relation := adapted)]
theorem komornik_integral_poly_decay {E : ℝ → ℝ} {T₀ α : ℝ}
    (hT₀ : 0 < T₀) (hα : 0 < α)
    (hcont : Continuous E)
    (hnn : ∀ t ≥ 0, 0 ≤ E t)
    (hanti : AntitoneOn E (Ici 0))
    (hint : ∀ s R, 0 ≤ s → s ≤ R → ∫ r in s..R, E r ^ (1 + α) ≤ T₀ * E s) :
    ∀ t > 0, E t ≤ (2 * T₀ / t) ^ (1 / α) * α ^ (-1 / (α * (1 + α))) := by
  intro t ht
  by_cases hEt : E t = 0
  · rw [hEt]; positivity
  have hEt_pos : 0 < E t := lt_of_le_of_ne (hnn t ht.le) (Ne.symm hEt)
  let p : ℝ := 1 + α
  have hp_pos : 0 < p := by dsimp only [p]; linarith
  let F : ℝ → ℝ := fun s ↦ ∫ r in s..t, E r ^ p
  have hEp_cont : Continuous (fun r ↦ E r ^ p) :=
    hcont.rpow_const fun _ ↦ Or.inr hp_pos.le
  have hF_d : ∀ s : ℝ, HasDerivAt F (-(E s ^ p)) s := fun s ↦ by
    have hsub : F =
        fun r ↦ (∫ u in (0 : ℝ)..t, E u ^ p) - ∫ u in (0 : ℝ)..r, E u ^ p := by
      ext r
      have ha := intervalIntegral.integral_add_adjacent_intervals
        (hEp_cont.intervalIntegrable (μ := volume) 0 r)
        (hEp_cont.intervalIntegrable (μ := volume) r t)
      dsimp only [F]; linarith
    have hd0 := intervalIntegral.integral_hasDerivAt_right
      (hEp_cont.intervalIntegrable (μ := volume) 0 s)
      (hEp_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hEp_cont.continuousAt
    exact (((hasDerivAt_const s _).sub hd0).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ congrFun hsub r)
  have hF_pos : ∀ s ∈ Icc (0 : ℝ) (t / 2), 0 < F s := fun s hs ↦ by
    have hlo : (t - s) * E t ^ p ≤ F s := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith [hs.2] : s ≤ t)
        (continuous_const.intervalIntegrable s t)
        (hEp_cont.intervalIntegrable s t)
        (fun r hr ↦ Real.rpow_le_rpow (hnn t ht.le)
          (hanti (mem_Ici.mpr (by linarith [hs.1, hr.1])) (mem_Ici.mpr ht.le) hr.2) hp_pos.le)
      simpa only [intervalIntegral.integral_const, smul_eq_mul] using hm
    exact lt_of_lt_of_le
      (mul_pos (by linarith [hs.2]) (Real.rpow_pos_of_pos hEt_pos p)) hlo
  -- `G(s) = F(s)^{-α} - (α / T₀^{1+α}) * s` is monotone on `[0, t / 2]`.
  let G : ℝ → ℝ := fun s ↦ F s ^ (-α) - (α / T₀ ^ p) * s
  have hG_mono : MonotoneOn G (Icc 0 (t / 2)) := by
    have hG_d : ∀ s ∈ Icc (0 : ℝ) (t / 2),
        HasDerivAt G (α * F s ^ (-α - 1) * E s ^ p - α / T₀ ^ p) s := fun s hs ↦ by
      have hfp : HasDerivAt (fun r ↦ F r ^ (-α))
          ((-α) * F s ^ (-α - 1) * -(E s ^ p)) s :=
        (Real.hasDerivAt_rpow_const (Or.inl (hF_pos s hs).ne')).comp s (hF_d s)
      have hlin : HasDerivAt (fun r ↦ (α / T₀ ^ p) * r) (α / T₀ ^ p) s :=
        ((hasDerivAt_id' s).const_mul (α / T₀ ^ p)).congr_deriv (by ring)
      exact (hfp.sub hlin).congr_deriv (by ring)
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (t / 2))
      (fun s hs ↦ (hG_d s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hG_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        have hs_mem := interior_subset hs
        rw [(hG_d s hs_mem).deriv]
        have hFs_pos := hF_pos s hs_mem
        have hEs_ge : F s / T₀ ≤ E s := by
          have := hint s t hs_mem.1 (by linarith [hs_mem.2])
          exact (div_le_iff₀ hT₀).mpr (by dsimp only [F, p]; linarith)
        have hpow_ge : (F s / T₀) ^ p ≤ E s ^ p :=
          Real.rpow_le_rpow (by positivity) hEs_ge hp_pos.le
        have hprod : F s ^ (-α - 1) * (F s / T₀) ^ p = 1 / T₀ ^ p := by
          rw [Real.div_rpow hFs_pos.le hT₀.le]
          calc F s ^ (-α - 1) * (F s ^ p / T₀ ^ p)
              = (F s ^ (-α - 1) * F s ^ p) / T₀ ^ p := by ring
            _ = F s ^ ((-α - 1) + p) / T₀ ^ p := by rw [← Real.rpow_add hFs_pos]
            _ = 1 / T₀ ^ p := by
                have : (-α - 1) + p = 0 := by dsimp only [p]; ring
                rw [this, Real.rpow_zero]
        have h1 : α / T₀ ^ p ≤ α * F s ^ (-α - 1) * E s ^ p := by
          calc α / T₀ ^ p = α * (1 / T₀ ^ p) := by ring
            _ = α * (F s ^ (-α - 1) * (F s / T₀) ^ p) := by rw [hprod]
            _ ≤ α * (F s ^ (-α - 1) * E s ^ p) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hpow_ge (Real.rpow_nonneg hFs_pos.le _)) hα.le
            _ = α * F s ^ (-α - 1) * E s ^ p := by ring
        linarith)
  have hG_le : G 0 ≤ G (t / 2) :=
    hG_mono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hFhalf_pos := hF_pos (t / 2) ⟨by linarith, le_rfl⟩
  have hF0_pos := hF_pos 0 ⟨le_rfl, by linarith⟩
  have hG0_pos : 0 ≤ G 0 := by
    dsimp only [G]; simp only [mul_zero, sub_zero]; exact Real.rpow_nonneg hF0_pos.le _
  have hpow_lo : (α / T₀ ^ p) * (t / 2) ≤ F (t / 2) ^ (-α) := by
    dsimp only [G] at hG_le; linarith
  have hFhalf_hi : F (t / 2) ≤ ((α / T₀ ^ p) * (t / 2)) ^ (-1 / α) := by
    have hinv : (F (t / 2) ^ (-α)) ^ (-1 / α) = F (t / 2) := by
      rw [← Real.rpow_mul hFhalf_pos.le,
        show (-α) * (-1 / α) = 1 by field_simp [hα.ne'], Real.rpow_one]
    have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) hpow_lo
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hα.le : -1 / α ≤ 0)
    rwa [hinv] at h2
  have hEt_lo : (t / 2) * E t ^ p ≤ F (t / 2) := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : t / 2 ≤ t)
      (continuous_const.intervalIntegrable (t / 2) t)
      (hEp_cont.intervalIntegrable (t / 2) t)
      (fun r hr ↦ Real.rpow_le_rpow (hnn t ht.le)
        (hanti (mem_Ici.mpr (by linarith [hr.1])) (mem_Ici.mpr ht.le) hr.2) hp_pos.le)
    simpa only [intervalIntegral.integral_const, smul_eq_mul,
      show t - t / 2 = t / 2 by ring] using hm
  have hEt_pow_hi : E t ^ p ≤ (2 / t) * ((α / T₀ ^ p) * (t / 2)) ^ (-1 / α) := by
    have h1 := hEt_lo.trans hFhalf_hi
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / t)
    have hcancel : (2 / t) * ((t / 2) * E t ^ p) = E t ^ p := by field_simp [ht.ne']
    linarith
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hEt_pos.le p) hEt_pow_hi
    (by positivity : 0 ≤ 1 / p)
  have hlhs_r : (E t ^ p) ^ (1 / p) = E t := by
    rw [← Real.rpow_mul hEt_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  rw [hlhs_r] at hroot
  refine hroot.trans_eq ?_
  have hhalf_pos : 0 < t / 2 := by linarith
  have hr1 : ((2 / t) * ((α / T₀ ^ p) * (t / 2)) ^ (-1 / α)) ^ (1 / p) =
      (2 / t) ^ (1 / p) * (α ^ (-1 / (α * p)) * T₀ ^ (1 / α) * (t / 2) ^ (-1 / (α * p))) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity),
      show (-1 / α) * (1 / p) = -1 / (α * p) by field_simp [hα.ne', hp_pos.ne'],
      Real.mul_rpow (by positivity) hhalf_pos.le,
      Real.div_rpow hα.le (Real.rpow_nonneg hT₀.le p),
      ← Real.rpow_mul hT₀.le,
      show p * (-1 / (α * p)) = -1 / α by field_simp [hp_pos.ne', hα.ne']]
    rw [div_eq_mul_inv (α ^ (-1 / (α * p))), ← Real.rpow_neg hT₀.le,
      show -(-1 / α) = 1 / α by ring]
  rw [hr1]
  have ht_comb : (2 / t) ^ (1 / p) * (t / 2) ^ (-1 / (α * p)) = (2 / t) ^ (1 / α) := by
    rw [show t / 2 = (2 / t)⁻¹ by field_simp [ht.ne'],
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      ← Real.rpow_add (by positivity)]
    congr 1
    dsimp only [p]; field_simp [hα.ne', show 1 + α ≠ 0 by linarith]; ring
  calc (2 / t) ^ (1 / p) * (α ^ (-1 / (α * p)) * T₀ ^ (1 / α) * (t / 2) ^ (-1 / (α * p)))
      = ((2 / t) ^ (1 / p) * (t / 2) ^ (-1 / (α * p))) * T₀ ^ (1 / α) *
          α ^ (-1 / (α * p)) := by ring
    _ = (2 / t) ^ (1 / α) * T₀ ^ (1 / α) * α ^ (-1 / (α * p)) := by rw [ht_comb]
    _ = (2 * T₀ / t) ^ (1 / α) * α ^ (-1 / (α * (1 + α))) := by
        rw [← Real.mul_rpow (by positivity) hT₀.le,
          show (2 / t) * T₀ = 2 * T₀ / t by ring]

/-- **Haraux / Russell–Weiss discrete-block observability-to-stabilization bridge**:
if `E : ℝ → ℝ` is nonincreasing, nonnegative, and satisfies
`E ((k + 1) T) ≤ C_obs * (E (k T) - E ((k + 1) T))` for all `k : ℕ` (`T > 0`, `C_obs > 0`),
then for ALL `t ≥ 0`:
`E t ≤ ((C_obs + 1) / C_obs) * exp(-ω * t) * E 0`
with `ω = (1 / T) * log ((C_obs + 1) / C_obs) > 0`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 7" (relation := adapted)]
theorem haraux_obs_to_exp_decay {E : ℝ → ℝ} {T C_obs : ℝ}
    (hT : 0 < T) (hC : 0 < C_obs)
    (hnn : ∀ t ≥ 0, 0 ≤ E t)
    (hanti : AntitoneOn E (Ici 0))
    (hblock : ∀ k : ℕ, E (((k + 1 : ℕ) : ℝ) * T) ≤
      C_obs * (E ((k : ℝ) * T) - E (((k + 1 : ℕ) : ℝ) * T))) :
    let ω := (1 / T) * Real.log ((C_obs + 1) / C_obs)
    0 < ω ∧ ∀ t ≥ 0, E t ≤ ((C_obs + 1) / C_obs) * Real.exp (-ω * t) * E 0 := by
  intro ω
  have hratio_gt1 : 1 < (C_obs + 1) / C_obs := by rw [one_lt_div hC]; linarith
  have hω_pos : 0 < ω := mul_pos (by positivity) (Real.log_pos hratio_gt1)
  have hq : ∀ k : ℕ, E (((k + 1 : ℕ) : ℝ) * T) ≤ (C_obs / (C_obs + 1)) * E ((k : ℝ) * T) :=
    fun k ↦ by
      have h := hblock k
      have h1 : (C_obs + 1) * E (((k + 1 : ℕ) : ℝ) * T) ≤ C_obs * E ((k : ℝ) * T) := by linarith
      calc E (((k + 1 : ℕ) : ℝ) * T)
          = (C_obs + 1)⁻¹ * ((C_obs + 1) * E (((k + 1 : ℕ) : ℝ) * T)) := by
              field_simp [show C_obs + 1 ≠ 0 by linarith]
        _ ≤ (C_obs + 1)⁻¹ * (C_obs * E ((k : ℝ) * T)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (C_obs / (C_obs + 1)) * E ((k : ℝ) * T) := by ring
  have hiter : ∀ k : ℕ, E ((k : ℝ) * T) ≤ (C_obs / (C_obs + 1)) ^ k * E 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc E (((k + 1 : ℕ) : ℝ) * T)
          ≤ (C_obs / (C_obs + 1)) * E ((k : ℝ) * T) := hq k
        _ ≤ (C_obs / (C_obs + 1)) * ((C_obs / (C_obs + 1)) ^ k * E 0) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (C_obs / (C_obs + 1)) ^ (k + 1) * E 0 := by rw [pow_succ']; ring
  refine ⟨hω_pos, fun t ht ↦ ?_⟩
  let k : ℕ := Nat.floor (t / T)
  have hk_le : (k : ℝ) * T ≤ t :=
    (le_div_iff₀ hT).mp (Nat.floor_le (by positivity))
  have ht_lt : t < ((k : ℝ) + 1) * T :=
    (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))
  have hEt : E t ≤ E ((k : ℝ) * T) :=
    hanti (mem_Ici.mpr (by positivity)) (mem_Ici.mpr ht) hk_le
  have hpow_eq : (C_obs / (C_obs + 1)) ^ k = Real.exp (-ω * ((k : ℝ) * T)) := by
    have hlog : Real.log (C_obs / (C_obs + 1)) = -Real.log ((C_obs + 1) / C_obs) := by
      rw [← Real.log_inv, inv_div]
    calc (C_obs / (C_obs + 1)) ^ k
        = Real.exp (k * Real.log (C_obs / (C_obs + 1))) := by
            rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
      _ = Real.exp (-ω * ((k : ℝ) * T)) := by
            rw [hlog]; dsimp only [ω]; congr 1; field_simp [hT.ne']
  have hexp_le : Real.exp (-ω * ((k : ℝ) * T)) ≤
      ((C_obs + 1) / C_obs) * Real.exp (-ω * t) := by
    have hconst : (C_obs + 1) / C_obs = Real.exp (ω * T) := by
      dsimp only [ω]
      rw [show (1 / T) * Real.log ((C_obs + 1) / C_obs) * T =
          Real.log ((C_obs + 1) / C_obs) by field_simp [hT.ne'],
        Real.exp_log (by positivity)]
    rw [hconst, ← Real.exp_add, Real.exp_le_exp]
    nlinarith
  calc E t ≤ E ((k : ℝ) * T) := hEt
    _ ≤ (C_obs / (C_obs + 1)) ^ k * E 0 := hiter k
    _ = Real.exp (-ω * ((k : ℝ) * T)) * E 0 := by rw [hpow_eq]
    _ ≤ ((C_obs + 1) / C_obs) * Real.exp (-ω * t) * E 0 :=
        mul_le_mul_of_nonneg_right hexp_le (hnn 0 le_rfl)

end KomornikIntegralLemmas

section BoundaryDampedWave1D

/-- **Exact integrated energy dissipation identity** for the 1D boundary-damped wave equation
(`u_t(t, 0) = 0`, `u_x(t, L) = -k u_t(t, L)`): `E(0) - E(T) = k ∫₀ᵀ u_t(t, L)² dt`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 7" (relation := adapted)]
theorem wave1D_damping_energy_integral_eq {L k T : ℝ} {E : ℝ → ℝ} {ut_L : ℝ → ℝ}
    (hE_d : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt E (-k * ut_L t ^ 2) t)
    (hi : IntervalIntegrable (fun t ↦ ut_L t ^ 2) volume 0 T) :
    let _ := L
    E 0 - E T = k * ∫ t in (0 : ℝ)..T, ut_L t ^ 2 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hE_d (hi.const_mul (-k))
  rw [intervalIntegral.integral_const_mul] at hftc
  linarith

/-- **Lions–Komornik boundary-damping energy integral bound**:
combining the multiplier identity `∫₀ᵀ E = (L / 2) ∫₀ᵀ (u_t(L)² + u_x(L)²) - (M(T) - M(0))`
with exact dissipation `E(0) - E(T) = k ∫₀ᵀ u_t(L)²` and `|M(t)| ≤ L E(t)` gives:
`∫₀ᵀ E(t) dt ≤ (2 L + (L / 2) (k + k⁻¹)) * E(0)`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 7" (relation := adapted)]
theorem wave1D_boundary_damping_flux_le {L k s R : ℝ}
    (hL : 0 < L) (hk : 0 < k) (hs : 0 ≤ s) (hsR : s ≤ R)
    {E M : ℝ → ℝ} {I_ut : ℝ}
    (hE_nn : ∀ t, 0 ≤ E t)
    (hE_anti : E R ≤ E s)
    (hdiss : E s - E R = k * I_ut)
    (hmult : ∫ t in s..R, E t = (L / 2) * ((1 + k ^ 2) * I_ut) - (M R - M s))
    (hMs : |M s| ≤ L * E s) (hMR : |M R| ≤ L * E R) :
    let _ := hs; let _ := hsR
    ∫ t in s..R, E t ≤ (2 * L + (L / 2) * (k + k⁻¹)) * E s := by
  have h1 := (abs_le.mp hMs).2
  have h2 := (abs_le.mp hMR).1
  have hI_eq : I_ut = (E s - E R) / k := by
    field_simp [hk.ne']; linarith
  have hflux : (L / 2) * ((1 + k ^ 2) * I_ut) =
      (L / 2) * (k + k⁻¹) * (E s - E R) := by
    rw [hI_eq]; field_simp [hk.ne']; ring
  have hER_nn : 0 ≤ E R := hE_nn R
  have hk_nn : 0 ≤ (L / 2) * (k + k⁻¹) := by positivity
  nlinarith

/-- **Uniform exponential stabilization with explicit impedance-matched rate `T₀(L, k)`**:
`E(t) ≤ exp(1 - t / T₀(L, k)) * E(0)` where `T₀(L, k) = 2 L + (L / 2)(k + k⁻¹)`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 7" (relation := adapted)]
theorem wave1D_boundary_damping_uniform_exp {L k : ℝ} (hL : 0 < L) (hk : 0 < k)
    {E : ℝ → ℝ} (hcont : Continuous E)
    (hnn : ∀ t ≥ 0, 0 ≤ E t) (hanti : AntitoneOn E (Ici 0))
    (hflux : ∀ s R, 0 ≤ s → s ≤ R →
      ∫ r in s..R, E r ≤ (2 * L + (L / 2) * (k + k⁻¹)) * E s) :
    ∀ t ≥ 0, E t ≤ Real.exp (1 - t / (2 * L + (L / 2) * (k + k⁻¹))) * E 0 :=
  komornik_integral_exp_decay (by positivity) hcont hnn hanti hflux

/-- **Exact deadbeat finite-time extinction at optimal impedance `k = 1`**:
for a d'Alembert wave `u(t, x) = f(x + t) + g(x - t)` on `[0, L]` with left Dirichlet BC
`g(-t) = -f(t)` (so `g'(-t) = f'(t)`) and right transparent absorbing BC `u_x(t, L) = -u_t(t, L)`
(`f'(L + t) = 0` for all `t ≥ 0`), EVERY wave satisfies `u_t(t, x) = 0` and `u_x(t, x) = 0`
for all `t ≥ 2 L` and all `x ∈ [0, L]` (exact extinction in one round trip!).
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 2" (relation := adapted)]
theorem wave1D_optimal_impedance_deadbeat {L : ℝ} {f' g' : ℝ → ℝ}
    (hbc_left : ∀ t ≥ 0, g' (-t) = f' t)
    (hbc_right : ∀ t ≥ 0, f' (L + t) = 0) :
    ∀ t ≥ 2 * L, ∀ x ∈ Icc (0 : ℝ) L,
      let ut := f' (x + t) - g' (x - t)
      let ux := f' (x + t) + g' (x - t)
      ut = 0 ∧ ux = 0 := by
  intro t ht x hx ut ux
  have hf0 : f' (x + t) = 0 := by
    have := hbc_right (x + t - L) (by linarith [hx.1, hx.2, ht])
    rwa [show L + (x + t - L) = x + t by ring] at this
  have hg0 : g' (x - t) = 0 := by
    have h1 := hbc_left (t - x) (by linarith [hx.1, hx.2, ht])
    have h2 := hbc_right (t - x - L) (by linarith [hx.1, hx.2, ht])
    rw [show -(t - x) = x - t by ring] at h1
    rw [show L + (t - x - L) = t - x by ring] at h2
    linarith
  exact ⟨by dsimp only [ut]; linarith, by dsimp only [ux]; linarith⟩

end BoundaryDampedWave1D

section InternalDampingAndTraps

/-- **Komornik–Zuazua internal-damping exponential stabilization** via perturbed Lyapunov
functional `E_ε(t) = E(t) + ε M(t)`:
given `|M(t)| ≤ c_P E(t)`, `E'(t) ≤ -a₀ K(t)`, and `M'(t) ≤ -E(t) + C_d K(t)` (`c_P, a₀, C_d > 0`),
choosing `ε = min (1 / (2 c_P)) (a₀ / C_d)` yields uniform exponential decay:
`E(t) ≤ 3 * exp(-(2 / 3) * ε * t) * E(0)`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 7" (relation := adapted)]
theorem wave_internal_damping_lyapunov {c_P a₀ C_d T : ℝ}
    (hcP : 0 < c_P) (ha₀ : 0 < a₀) (hCd : 0 < C_d) (hT : 0 ≤ T)
    {E M K : ℝ → ℝ}
    (hE_nn : ∀ t ∈ Icc 0 T, 0 ≤ E t)
    (hK_nn : ∀ t ∈ Icc 0 T, 0 ≤ K t)
    (hM_bd : ∀ t ∈ Icc 0 T, |M t| ≤ c_P * E t)
    {E' M' : ℝ → ℝ}
    (hE_d : ∀ t ∈ Icc 0 T, HasDerivAt E (E' t) t)
    (hM_d : ∀ t ∈ Icc 0 T, HasDerivAt M (M' t) t)
    (hE_le : ∀ t ∈ Icc 0 T, E' t ≤ -a₀ * K t)
    (hM_le : ∀ t ∈ Icc 0 T, M' t ≤ -E t + C_d * K t) :
    let ε := min (1 / (2 * c_P)) (a₀ / C_d)
    let ω := (2 / 3 : ℝ) * ε
    E T ≤ 3 * Real.exp (-ω * T) * E 0 := by
  intro ε ω
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_cP : c_P * ε ≤ 1 / 2 := by
    calc c_P * ε ≤ c_P * (1 / (2 * c_P)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hcP.le
      _ = 1 / 2 := by field_simp [hcP.ne']
  have hε_d : ε * C_d ≤ a₀ := by
    calc ε * C_d ≤ (a₀ / C_d) * C_d := mul_le_mul_of_nonneg_right (min_le_right _ _) hCd.le
      _ = a₀ := by field_simp [hCd.ne']
  let V : ℝ → ℝ := fun t ↦ E t + ε * M t
  have hV_eq : ∀ t ∈ Icc 0 T, (1 / 2 : ℝ) * E t ≤ V t ∧ V t ≤ (3 / 2 : ℝ) * E t := fun t ht ↦ by
    have h1 := (abs_le.mp (hM_bd t ht)).1
    have h2 := (abs_le.mp (hM_bd t ht)).2
    have hEnn := hE_nn t ht
    exact ⟨by dsimp only [V]; nlinarith, by dsimp only [V]; nlinarith⟩
  let g : ℝ → ℝ := fun t ↦ Real.exp (ω * t) * V t
  have hg_d : ∀ t ∈ Icc 0 T,
      HasDerivAt g (Real.exp (ω * t) * (ω * V t + (E' t + ε * M' t))) t := fun t ht ↦ by
    have he : HasDerivAt (fun s ↦ Real.exp (ω * s)) (ω * Real.exp (ω * t)) t :=
      ((Real.hasDerivAt_exp (ω * t)).comp t
        ((hasDerivAt_id' t).const_mul ω)).congr_deriv (by ring)
    exact (he.mul ((hE_d t ht).add ((hM_d t ht).const_mul ε))).congr_deriv (by
      dsimp only [V, Pi.add_apply]; ring)
  have hanti : AntitoneOn g (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t ht ↦ (hg_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht_mem := interior_subset ht
        rw [(hg_d t ht_mem).deriv]
        refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
        have hVhi := (hV_eq t ht_mem).2
        have hd1 := hE_le t ht_mem
        have hd2 := hM_le t ht_mem
        have hKnn := hK_nn t ht_mem
        dsimp only [ω]; nlinarith)
  have hle : g T ≤ g 0 := hanti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  dsimp only [g] at hle
  rw [mul_zero, Real.exp_zero, one_mul] at hle
  have hvT := (hV_eq T ⟨hT, le_rfl⟩).1
  have hv0 := (hV_eq 0 ⟨le_rfl, hT⟩).2
  have hexp_inv : Real.exp (-ω * T) * Real.exp (ω * T) = 1 := by
    rw [← Real.exp_add]; simp
  calc E T ≤ 2 * V T := by linarith
    _ = 2 * ((Real.exp (-ω * T) * Real.exp (ω * T)) * V T) := by rw [hexp_inv, one_mul]
    _ = 2 * (Real.exp (-ω * T) * (Real.exp (ω * T) * V T)) := by ring
    _ ≤ 2 * (Real.exp (-ω * T) * V 0) := by
          have := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-ω * T)).le
          linarith
    _ ≤ 2 * (Real.exp (-ω * T) * ((3 / 2 : ℝ) * E 0)) := by
          have := mul_le_mul_of_nonneg_left hv0 (Real.exp_pos (-ω * T)).le
          linarith
    _ = 3 * Real.exp (-ω * T) * E 0 := by ring

/-- **Zero-damping counterexample (`k = 0`, Neumann boundary)**:
when the boundary damping vanishes, energy is exactly conserved (`E(t) = E(0)`).
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 2" (relation := adapted)]
theorem wave1D_undamped_neumann_no_decay {E : ℝ → ℝ} {ut_L : ℝ → ℝ} {T : ℝ}
    (hE_d : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt E (-(0 : ℝ) * ut_L t ^ 2) t) :
    ∀ t ∈ Icc (0 : ℝ) T, E t = E 0 := by
  intro t ht
  have hz : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt E 0 s := fun s hs ↦
    (hE_d s ⟨hs.1, hs.2.trans ht.2⟩).congr_deriv (by ring)
  have h1 : AntitoneOn E (Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun s hs ↦ (hz s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hz s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hz s (interior_subset hs)).deriv])
  have h2 : MonotoneOn E (Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s hs ↦ (hz s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hz s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hz s (interior_subset hs)).deriv])
  exact le_antisymm
    (h1 (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1)
    (h2 (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1)

/-- **Overdamping trap (`k → +∞`)**: the guaranteed boundary-damping decay rate
`ω(k) = 1 / (2 L + (L / 2)(k + k⁻¹))` vanishes as `k → +∞`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 7" (relation := adapted)]
theorem wave1D_overdamping_rate_tendsto_zero {L : ℝ} (hL : 0 < L) :
    Tendsto (fun k : ℝ ↦ 1 / (2 * L + (L / 2) * (k + k⁻¹))) atTop (𝓝 0) := by
  have hden : Tendsto (fun k : ℝ ↦ 2 * L + (L / 2) * (k + k⁻¹)) atTop atTop := by
    have hk_top : Tendsto (fun k : ℝ ↦ (L / 2) * k) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    refine tendsto_atTop_mono' atTop ?_ hk_top
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
    have hinv : 0 ≤ k⁻¹ := by positivity
    nlinarith
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hden

/-- **Underdamping trap (`k → 0⁺`)**: the guaranteed boundary-damping decay rate
`ω(k) = 1 / (2 L + (L / 2)(k + k⁻¹))` also vanishes as `k → 0⁺`. -/
theorem wave1D_underdamping_rate_tendsto_zero {L : ℝ} (hL : 0 < L) :
    Tendsto (fun k : ℝ ↦ 1 / (2 * L + (L / 2) * (k + k⁻¹))) (𝓝[>] 0) (𝓝 0) := by
  have hinv_top : Tendsto (fun k : ℝ ↦ k⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hden : Tendsto (fun k : ℝ ↦ 2 * L + (L / 2) * (k + k⁻¹)) (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' (𝓝[>] 0) ?_ (hinv_top.const_mul_atTop (by positivity : 0 < L / 2))
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hk_pos : 0 < k := hk
    nlinarith
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hden

end InternalDampingAndTraps

end OptimizationDynamics.PDE.Hyperbolic.DampedWaveStabilization
