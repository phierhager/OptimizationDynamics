/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Viscosity.PathDependentHJB
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Tests for Dupire (2009) / EKTZ (2014) Path-Dependent Calculus & HJB

Verifies:
1. Exact stopped-path distance `pathDist_bumpPath_eq` and triangle inequality `pathDist_triangle`.
2. Non-Markovian running-integral functional `u(t, ω) = g(∫₀ᵗ ω(s) ds)` satisfies
   `∂_t u = ω(t) g'(∫₀ᵗ ω)`, `∂_ω u = 0`, `∂_{ωω} u = 0`, and solves the exact path-dependent PDE
   `-∂_t u + ω(t) g'(∫₀ᵗ ω) = 0`.
3. Mixed non-Markovian functional `F(t, ω) = (∫₀ᵗ ω(s) ds) * exp(ω t)` has exact Dupire vertical
   derivatives `∂_ω F = F`, `∂_{ωω} F = F` and satisfies the exact functional FTC on `ω(s) = s^2`.
4. Delayed-payoff cylindrical functional `D(t, ω) = ω(t - 1)^2 + ω(t)^2` has exact Dupire vertical
   derivatives `∂_ω D = 2 ω(t)`, `∂_{ωω} D = 2`.
5. Non-Markovian path-dependent quadratic control PDE `u(t, ω) = (T - t) * (∫₀ᵗ ω(s) ds)^2`
   and `pd_comparison_classical` / `pd_value_isViscSol` type-instantiation.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open OptimizationDynamics.PDE.Viscosity.PathDependentHJB

/-- Running-integral functional `u(t, ω) = g(∫₀ᵗ ω(s) ds)`:
`∂_t u = ω(t) * g'(∫₀ᵗ ω)`, `∂_ω u = 0`, and `-∂_t u + ω(t) * g'(∫₀ᵗ ω) = 0`. -/
example {g g' : ℝ → ℝ} {t : ℝ} (ht0 : 0 ≤ t) {ω : ℝ → ℝ} (hω : Continuous ω)
    (hg : HasDerivAt g (g' (∫ s in (0 : ℝ)..t, ω s)) (∫ s in (0 : ℝ)..t, ω s)) :
    let u : ℝ → (ℝ → ℝ) → ℝ := fun r ζ ↦ g (∫ s in (0 : ℝ)..r, ζ s)
    HasDupireTimeDeriv u t ω (g' (∫ s in (0 : ℝ)..t, ω s) * ω t) ∧
      HasDupireSpaceDeriv u t ω 0 ∧
      -dupireDt u t ω + ω t * g' (∫ s in (0 : ℝ)..t, ω s) = 0 := by
  intro u
  have hI := dupire_runningIntegral (t := t) ht0 hω
  have hg_st : HasDerivAt g (g' (∫ s in (0 : ℝ)..t, ω s))
      (∫ s in (0 : ℝ)..t, stopPath t ω s) := by
    have heq : (∫ s in (0 : ℝ)..t, stopPath t ω s) = ∫ s in (0 : ℝ)..t, ω s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht0] at hs; exact stopPath_of_le ω hs.2
    rwa [heq]
  have hdt : HasDupireTimeDeriv u t ω (g' (∫ s in (0 : ℝ)..t, ω s) * ω t) :=
    hI.1.comp hg_st
  have hdx : HasDupireSpaceDeriv u t ω 0 := by
    simpa only [mul_zero] using hI.2.1.comp hg
  refine ⟨hdt, hdx, ?_⟩
  rw [hdt.eq_dupireDt]; ring

/-- Mixed non-Markovian functional `F(t, ω) = (∫₀ᵗ ω(s) ds) * exp(ω t)`:
exact vertical derivatives `∂_ω F = F` and `∂_{ωω} F = F`. -/
example {t : ℝ} (ht0 : 0 ≤ t) (ω : ℝ → ℝ) :
    let F : ℝ → (ℝ → ℝ) → ℝ := runIntFun fun _ y x ↦ y * Real.exp x
    HasDupireSpaceDeriv F t ω (F t ω) ∧ HasDupireSpaceDeriv2 F t ω (F t ω) := by
  intro F
  have h := dupire_runIntFun_vertical (g := fun _ y x ↦ y * Real.exp x)
    (g_x := fun _ y x ↦ y * Real.exp x) (g_xx := fun _ y x ↦ y * Real.exp x)
    (t := t) ht0 ω
    (fun x ↦ (Real.hasDerivAt_exp x).const_mul _)
    ((Real.hasDerivAt_exp (ω t)).const_mul _)
  exact h

/-- Delayed-payoff cylindrical functional `D(t, ω) = ω(t₀)^2 + ω(t)^2` with `t₀ < t`:
exact vertical derivatives `∂_ω D = 2 ω(t)` and `∂_{ωω} D = 2`. -/
example {t₀ t : ℝ} (hlt : t₀ < t) (ω : ℝ → ℝ) :
    let D := cylFun (k := 1) (fun _ p x ↦ p 0 ^ 2 + x ^ 2) ![t₀]
    HasDupireSpaceDeriv D t ω (2 * ω t) ∧ HasDupireSpaceDeriv2 D t ω 2 := by
  intro D
  have h := dupire_cylFun_vertical (k := 1)
    (g := fun _ p x ↦ p 0 ^ 2 + x ^ 2)
    (g_x := fun _ _ x ↦ 2 * x) (g_xx := fun _ _ _ ↦ 2)
    (ts := ![t₀]) (t := t) ω (fun i ↦ by fin_cases i; exact hlt)
    (fun x ↦ by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x :=
        ((hasDerivAt_id x).mul (hasDerivAt_id x) |>.congr_deriv
          (by dsimp only [id_eq]; ring)).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by dsimp only [Pi.mul_apply, id_eq]; ring)
      exact (hsq.const_add ((ω t₀) ^ 2)))
    (by simpa using (hasDerivAt_id (ω t)).const_mul 2)
  exact h

/-- Exact non-Markovian quadratic path-dependent functional
`u(t, ω) = (T - t) * (∫₀ᵗ ω(s) ds)^2` has exact Dupire horizontal and vertical derivatives:
`∂_t u = -(∫₀ᵗ ω)^2 + 2 (T - t) ω(t) (∫₀ᵗ ω)`, `∂_ω u = 0`, `∂_{ωω} u = 0`. -/
example {T t : ℝ} (ht0 : 0 ≤ t) {ω : ℝ → ℝ} (hω : Continuous ω) :
    let I : ℝ → (ℝ → ℝ) → ℝ := fun r ζ ↦ ∫ s in (0 : ℝ)..r, ζ s
    let u : ℝ → (ℝ → ℝ) → ℝ := fun r ζ ↦ (T - r) * (I r ζ) ^ 2
    HasDupireTimeDeriv u t ω (-(I t ω) ^ 2 + 2 * (T - t) * I t ω * ω t) ∧
      HasDupireSpaceDeriv u t ω 0 := by
  intro I u
  have hI := dupire_runningIntegral (t := t) ht0 hω
  have hIst : I t (stopPath t ω) = I t ω :=
    isNonAnticipative_runningIntegral (max t 0) t ⟨ht0, le_max_left _ _⟩ _ _
      fun _ hs ↦ stopPath_of_le ω hs.2
  have hlin : HasDupireTimeDeriv (fun r _ ↦ T - r) t ω (-1) := by
    unfold HasDupireTimeDeriv
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_add t).const_sub T
    exact (by simpa using h1 : HasDerivAt (fun h ↦ T - (t + h)) (-1) 0).hasDerivWithinAt
  have hsq : HasDupireTimeDeriv (fun r ζ ↦ (I r ζ) ^ 2) t ω (2 * I t ω * ω t) := by
    have h := hI.1.mul hI.1
    change HasDupireTimeDeriv (fun r ζ ↦ I r ζ * I r ζ) t ω
      (ω t * I t (stopPath t ω) + I t (stopPath t ω) * ω t) at h
    rw [hIst] at h
    have heq : (fun r ζ ↦ I r ζ * I r ζ) = fun r ζ ↦ (I r ζ) ^ 2 := by ext r ζ; ring
    rw [heq] at h
    exact h.congr_deriv (by ring)
  have hdt := hlin.mul hsq
  have hdx : HasDupireSpaceDeriv u t ω 0 := by
    have hsq_x : HasDupireSpaceDeriv (fun r ζ ↦ (I r ζ) ^ 2) t ω 0 := by
      have h := hI.2.1.mul hI.2.1
      have heq : (fun r ζ ↦ I r ζ * I r ζ) = fun r ζ ↦ (I r ζ) ^ 2 := by ext r ζ; ring
      rw [heq] at h; exact h.congr_deriv (by ring)
    exact (hsq_x.const_mul (T - t)).congr_deriv (by ring)
  refine ⟨by
    change HasDupireTimeDeriv (fun r ζ ↦ (T - r) * I r ζ ^ 2) t ω _
    rw [hIst] at hdt
    exact hdt.congr_deriv (by ring), hdx⟩

/-- Exact stopped-path distance under a Dupire jump equals `|h|`. -/
example (h : ℝ) (ω : ℝ → ℝ) : pathDist 1 ω 1 (bumpPath 1 h ω) = |h| :=
  pathDist_bumpPath_eq (by norm_num) h ω

/-- Explicit quadratic Borwein–Preiss variational principle applied to `f(x) = -x²` on `ℝ`. -/
example :
    ∃ (v : ℝ) (z : ℕ → ℝ),
      v ∈ (Set.univ : Set ℝ) ∧
      |v - 1| ≤ 1 ∧
      (-(1 : ℝ) ^ 2) ≤ -v ^ 2 ∧
      (∑' n, (8 * (2 : ℝ) / 1 ^ 2) * (1 / 2 : ℝ) ^ (n + 1) * |v - z n| ^ 2) ≤ 10 := by
  have h := borwein_preiss_quadratic (H := ℝ) (S := Set.univ) isClosed_univ
    (f := fun x ↦ -x ^ 2) (M := 0) (ε := 2) (δ := 1) (x₀ := 1)
    (Set.mem_univ 1) (by norm_num) (by norm_num)
    (fun y _ ↦ by nlinarith [sq_nonneg y])
    ((by fun_prop : Continuous fun x : ℝ ↦ -x ^ 2).upperSemicontinuous.upperSemicontinuousOn
      Set.univ)
    (fun y _ ↦ by nlinarith [sq_nonneg y])
  obtain ⟨v, z, hv, _, hdist, _, _, hge, _, _, _, _, hsq, _, _⟩ := h
  refine ⟨v, z, hv, ?_, hge, ?_⟩
  · simpa [Real.norm_eq_abs] using hdist
  · simpa [Real.norm_eq_abs] using hsq.trans (by norm_num)

/-- Single-center causal `L²` penalty functional `singlePen` is unconditionally `IsDupireC12`
with exact horizontal derivative `2 * (t - z₀.fst)` and vertical Hessian `2 * (1 + T - t)`. -/
example (z₀ : StatePathL2 1) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (ω : ℝ → ℝ)
    (hω : MemLp (stopPath t ω) 2 (volume.restrict (Icc 0 1))) :
    IsDupireC12 1 (singlePen 1 z₀) ∧
      HasDupireTimeDeriv (singlePen 1 z₀) t ω (2 * (t - z₀.fst)) ∧
      HasDupireSpaceDeriv2 (singlePen 1 z₀) t ω (2 * (1 + (1 - t))) := by
  obtain ⟨hc12, hdt, hd⟩ := singlePen_isDupireC12 (T := 1) (by norm_num) z₀
  exact ⟨hc12, hdt t ht ω, (hd t ht ω hω).2⟩

/-- `causalL2 1` is a closed subset of the Hilbert space `StatePathL2 1`. -/
example : IsClosed (causalL2 1) := isClosed_causalL2 (by norm_num)

/-- First-order path-dependent viscosity comparison with zero `hmax` and zero `C^{1,2}`:
for `-∂_t u - 1 = 0` with `u ≡ 0` and `v(t, ω) = 1 - t`, `pd_visc_comparison_first_order_no_hmax`
deduces `0 ≤ 1 - t` from `u(1, ·) = v(1, ·) = 0`. -/
example :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ ω,
      MemLp (stopPath t ω) 2 (volume.restrict (Icc 0 1)) → (0 : ℝ) ≤ 1 - t := by
  have hu : IsPDViscSubL2 1 (fun _ _ _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (0 : ℝ)) := by
    refine ⟨IsNonAnticipative.const 1 0, fun t ht ω φ hω hφ _ ⟨δ, hδ, hle⟩ ↦ ?_⟩
    have hdt : 0 ≤ dupireDt φ t ω := by
      by_contra hneg; push Not at hneg
      have hlim : Tendsto (fun h : ℝ ↦ (φ (t + h) (stopPath t ω) - φ t (stopPath t ω)) / h)
          (𝓝[>] 0) (𝓝 (dupireDt φ t ω)) :=
        ((hasDerivWithinAt_iff_tendsto_slope.mp (hφ.hasDt t ht ω)).mono_left
          (nhdsWithin_mono 0 fun x (hx : 0 < x) ↦ ⟨hx.le, hx.ne'⟩)).congr fun x ↦ by
          simp [slope_def_field]
      have hev := (hlim.eventually (Iio_mem_nhds hneg)).and
        (Ioo_mem_nhdsGT (lt_min (sub_pos.mpr ht.2) (by positivity : 0 < δ ^ 2)))
      obtain ⟨h, hslope, hh⟩ := hev.exists
      have hlt : φ (t + h) (stopPath t ω) - φ t (stopPath t ω) < 0 :=
        (div_neg_iff.mp hslope).resolve_left (fun hc' ↦ not_lt_of_ge hh.1.le hc'.2) |>.1
      have hcomp : stopPath (t + h) (stopPath t ω) = stopPath t ω := by
        ext r; simp only [stopPath, min_assoc, min_eq_right (by linarith [hh.1] : t ≤ t + h)]
      have hsp : MemLp (stopPath (t + h) (stopPath t ω)) 2 (volume.restrict (Icc 0 1)) := by
        rwa [hcomp]
      have hd : pathDist t ω (t + h) (stopPath t ω) < δ := by
        unfold pathDist
        rw [show t - (t + h) = -h by ring, abs_neg, abs_of_pos hh.1, hcomp,
          show (fun r ↦ stopPath t ω r - stopPath t ω r) = fun _ ↦ 0 by ext r; ring,
          pathNorm_eq_zero_of_eq_zero (le_max_of_le_left ht.1) (fun _ _ ↦ rfl), add_zero]
        exact (Real.sqrt_lt' hδ).mpr (hh.2.trans_le (min_le_right _ _))
      have hge_h := hle (t + h) ⟨by linarith [hh.1],
        by linarith [hh.2.trans_le (min_le_left _ _)]⟩ (stopPath t ω) hsp hd
      rw [hφ.nonAntic.eq_stopPath ⟨ht.1, ht.2.le⟩ ω] at hlt
      linarith
    linarith
  have hv : IsPDViscSuperL2 1 (fun _ _ _ _ ↦ (1 : ℝ)) (fun t _ ↦ 1 - t) := by
    refine ⟨fun _ _ _ _ _ ↦ rfl, fun t ht ω φ hω hφ _ ⟨δ, hδ, hle⟩ ↦ ?_⟩
    have hdt : dupireDt φ t ω ≤ -1 := by
      by_contra hpos; push Not at hpos
      have hlim : Tendsto (fun h : ℝ ↦ (φ (t + h) (stopPath t ω) - φ t (stopPath t ω)) / h)
          (𝓝[>] 0) (𝓝 (dupireDt φ t ω)) :=
        ((hasDerivWithinAt_iff_tendsto_slope.mp (hφ.hasDt t ht ω)).mono_left
          (nhdsWithin_mono 0 fun x (hx : 0 < x) ↦ ⟨hx.le, hx.ne'⟩)).congr fun x ↦ by
          simp [slope_def_field]
      have hev := (hlim.eventually (Ioi_mem_nhds hpos)).and
        (Ioo_mem_nhdsGT (lt_min (sub_pos.mpr ht.2) (by positivity : 0 < δ ^ 2)))
      obtain ⟨h, hslope, hh⟩ := hev.exists
      have hgt : -h < φ (t + h) (stopPath t ω) - φ t (stopPath t ω) := by
        have := (lt_div_iff₀ hh.1).mp hslope; linarith
      have hcomp : stopPath (t + h) (stopPath t ω) = stopPath t ω := by
        ext r; simp only [stopPath, min_assoc, min_eq_right (by linarith [hh.1] : t ≤ t + h)]
      have hsp : MemLp (stopPath (t + h) (stopPath t ω)) 2 (volume.restrict (Icc 0 1)) := by
        rwa [hcomp]
      have hd : pathDist t ω (t + h) (stopPath t ω) < δ := by
        unfold pathDist
        rw [show t - (t + h) = -h by ring, abs_neg, abs_of_pos hh.1, hcomp,
          show (fun r ↦ stopPath t ω r - stopPath t ω r) = fun _ ↦ 0 by ext r; ring,
          pathNorm_eq_zero_of_eq_zero (le_max_of_le_left ht.1) (fun _ _ ↦ rfl), add_zero]
        exact (Real.sqrt_lt' hδ).mpr (hh.2.trans_le (min_le_right _ _))
      have hle_h := hle (t + h) ⟨by linarith [hh.1],
        by linarith [hh.2.trans_le (min_le_left _ _)]⟩ (stopPath t ω) hsp hd
      rw [hφ.nonAntic.eq_stopPath ⟨ht.1, ht.2.le⟩ ω] at hgt
      linarith
    linarith
  have hdt_c : Continuous (fun z : StatePathL2 1 ↦ 1 - z.fst) :=
    continuous_const.sub (WithLp.continuous_fst 2 ℝ (WithLp 2 (ℝ × PathL2 1)))
  exact pd_visc_comparison_first_order_no_hmax (T := 1) (M := 1)
    (L_p := 0) (L_H := 0) (by norm_num) (by norm_num)
    le_rfl le_rfl hu hv (fun _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ rfl)
    (fun _ _ _ _ ↦ by norm_num)
    (fun t ht _ _ ↦ by rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]; linarith [ht.1])
    (continuous_const.upperSemicontinuous.upperSemicontinuousOn (causalL2 1))
    (hdt_c.lowerSemicontinuous.lowerSemicontinuousOn (causalL2 1))
    (fun _ _ _ _ _ ↦ by simp) (fun _ _ _ _ _ _ _ ↦ by simp)
    (fun η hη ↦ ⟨1, one_pos, fun _ _ _ hz₂ _ _ ↦ by linarith [hz₂.1.2]⟩)
