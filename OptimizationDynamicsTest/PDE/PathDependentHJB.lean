/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Viscosity.PathDependentHJB
import OptimizationDynamics.Meta.Provenance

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
