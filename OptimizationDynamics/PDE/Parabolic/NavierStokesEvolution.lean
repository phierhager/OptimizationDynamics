/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Elliptic.Stokes
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Evolutionary Incompressible Navier–Stokes: Energy, Absorbing Ball, and 2D Uniqueness

This module builds directly on `NavierStokesConvection` from
`OptimizationDynamics.PDE.Elliptic.Stokes` to formalize the core a priori estimates of the
evolutionary incompressible Navier–Stokes equations (Temam, Ladyzhenskaya):

- **Exact Galerkin energy equality**: `ns_evolution_energy_eq`
  (`½ ‖ι (u t)‖² + ν ∫₀ᵗ ‖u s‖² ds = ½ ‖ι (u 0)‖² + ∫₀ᵗ f s (u s) ds`).
- **Uniform `L^∞_t H ∩ L²_t V` a priori estimate**: `ns_evolution_apriori_bound`.
- **Exponential absorbing ball** (under Poincaré inequality `λ₁ ‖ι v‖² ≤ ‖v‖²` and `‖f s‖ ≤ F`):
  `ns_evolution_absorbing_ball` and `ns_evolution_absorbing_ball_le`.
- **2D weak–strong continuous dependence and uniqueness** via Ladyzhenskaya's inequality
  `|B(w, u₂, w)| ≤ C_L ‖ι w‖_H ‖w‖_V ‖u₂‖_V` and an integrating factor:
  `ns_2d_weak_strong_stability` and `ns_2d_weak_strong_unique`.

Standard background references include [evans2010], [brezis2011], and Temam's *Navier–Stokes
Equations*.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real
open scoped InnerProductSpace

namespace OptimizationDynamics.PDE.Parabolic

open OptimizationDynamics.PDE.Elliptic

section EvolutionaryNavierStokes

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Smooth (or `C¹`) Galerkin solution curve of the evolutionary Navier–Stokes equations on
`[0, T]` with continuous embedding `ι : V →L[ℝ] H`, viscosity `ν`, convection `B`, and forcing
`f : ℝ → StrongDual ℝ V`. -/
structure IsNSEvolutionCurve (B : NavierStokesConvection V) (ι : V →L[ℝ] H) (ν T : ℝ)
    (f : ℝ → StrongDual ℝ V) (u u' : ℝ → V) : Prop where
  /-- Time derivative in the pivot Hilbert space `H`. -/
  hasDeriv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt (fun s ↦ ι (u s)) (ι (u' t)) t
  /-- Continuity of `u` in `V` on `[0, T]`. -/
  cont_u : ContinuousOn u (Icc 0 T)
  /-- Continuity of `u'` in `V` on `[0, T]`. -/
  cont_u' : ContinuousOn u' (Icc 0 T)
  /-- Continuity of the forcing `f` in `V*` on `[0, T]`. -/
  cont_f : ContinuousOn f (Icc 0 T)
  /-- Weak evolutionary momentum balance on `[0, T]`. -/
  pde : ∀ t ∈ Icc (0 : ℝ) T, ∀ v : V,
    ⟪ι (u' t), ι v⟫_ℝ + ν * ⟪u t, v⟫_ℝ + B.form (u t) (u t) v = f t v

lemma hasDerivAt_half_norm_sq {B : NavierStokesConvection V} {ι : V →L[ℝ] H} {ν T : ℝ}
    {f : ℝ → StrongDual ℝ V} {u u' : ℝ → V}
    (h : IsNSEvolutionCurve B ι ν T f u u') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖ι (u s)‖ ^ 2) ⟪ι (u' t), ι (u t)⟫_ℝ t := by
  have hd := (h.hasDeriv t ht).inner ℝ (h.hasDeriv t ht)
  have hsm := hd.const_mul (1 / 2 : ℝ)
  have heq : (fun s ↦ (1 / 2 : ℝ) * ⟪ι (u s), ι (u s)⟫_ℝ) =
      fun s ↦ (1 / 2 : ℝ) * ‖ι (u s)‖ ^ 2 := by
    ext s; rw [real_inner_self_eq_norm_sq]
  rw [heq] at hsm
  refine hsm.congr_deriv ?_
  rw [real_inner_comm (ι (u t)) (ι (u' t))]; ring

lemma ns_energy_ode {B : NavierStokesConvection V} {ι : V →L[ℝ] H} {ν T : ℝ}
    {f : ℝ → StrongDual ℝ V} {u u' : ℝ → V}
    (h : IsNSEvolutionCurve B ι ν T f u u') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖ι (u s)‖ ^ 2) (f t (u t) - ν * ‖u t‖ ^ 2) t := by
  have hp := h.pde t ht (u t)
  rw [B.self_zero, add_zero, real_inner_self_eq_norm_sq] at hp
  exact (hasDerivAt_half_norm_sq h ht).congr_deriv (by linarith)

/-- **Exact evolutionary Navier–Stokes energy equality**:
`(1 / 2) ‖ι (u t)‖_H² + ν ∫₀ᵗ ‖u s‖_V² ds = (1 / 2) ‖ι (u 0)‖_H² + ∫₀ᵗ f s (u s) ds`. -/
@[main_result, folklore]
theorem ns_evolution_energy_eq {B : NavierStokesConvection V} {ι : V →L[ℝ] H} {ν T : ℝ}
    {f : ℝ → StrongDual ℝ V} {u u' : ℝ → V}
    (h : IsNSEvolutionCurve B ι ν T f u u') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (1 / 2 : ℝ) * ‖ι (u t)‖ ^ 2 + ν * ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2 =
      (1 / 2 : ℝ) * ‖ι (u 0)‖ ^ 2 + ∫ s in (0 : ℝ)..t, f s (u s) := by
  have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hcont_fu : ContinuousOn (fun s ↦ f s (u s)) (Icc 0 T) :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn (h.cont_f.prodMk h.cont_u)
  have hcont_n : ContinuousOn (fun s ↦ ν * ‖u s‖ ^ 2) (Icc 0 T) :=
    continuousOn_const.mul ((h.cont_u.norm).pow 2)
  have hint_fu : IntervalIntegrable (fun s ↦ f s (u s)) volume 0 t :=
    (hcont_fu.mono hsub).intervalIntegrable
  have hint_n : IntervalIntegrable (fun s ↦ ν * ‖u s‖ ^ 2) volume 0 t :=
    (hcont_n.mono hsub).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ ns_energy_ode h (hsub hs)) (hint_fu.sub hint_n)
  rw [intervalIntegral.integral_sub hint_fu hint_n, intervalIntegral.integral_const_mul] at hftc
  linarith

/-- **Uniform `L^∞_t H ∩ L²_t V` a priori energy estimate** for evolutionary Navier–Stokes:
`‖ι (u t)‖_H² + ν ∫₀ᵗ ‖u s‖_V² ds ≤ ‖ι (u 0)‖_H² + (1 / ν) ∫₀ᵗ ‖f s‖² ds`. -/
@[main_result, folklore]
theorem ns_evolution_apriori_bound {B : NavierStokesConvection V} {ι : V →L[ℝ] H} {ν T : ℝ}
    (hν : 0 < ν) {f : ℝ → StrongDual ℝ V} {u u' : ℝ → V}
    (h : IsNSEvolutionCurve B ι ν T f u u') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖ι (u t)‖ ^ 2 + ν * ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2 ≤
      ‖ι (u 0)‖ ^ 2 + (1 / ν) * ∫ s in (0 : ℝ)..t, ‖f s‖ ^ 2 := by
  have hE := ns_evolution_energy_eq h ht
  have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hcont_fu : ContinuousOn (fun s ↦ f s (u s)) (Icc 0 T) :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn (h.cont_f.prodMk h.cont_u)
  have hcont_n : ContinuousOn (fun s ↦ (ν / 2) * ‖u s‖ ^ 2) (Icc 0 T) :=
    continuousOn_const.mul ((h.cont_u.norm).pow 2)
  have hcont_f2 : ContinuousOn (fun s ↦ (1 / (2 * ν)) * ‖f s‖ ^ 2) (Icc 0 T) :=
    continuousOn_const.mul ((h.cont_f.norm).pow 2)
  have hint_fu : IntervalIntegrable (fun s ↦ f s (u s)) volume 0 t :=
    (hcont_fu.mono hsub).intervalIntegrable
  have hint_n : IntervalIntegrable (fun s ↦ (ν / 2) * ‖u s‖ ^ 2) volume 0 t :=
    (hcont_n.mono hsub).intervalIntegrable
  have hint_f2 : IntervalIntegrable (fun s ↦ (1 / (2 * ν)) * ‖f s‖ ^ 2) volume 0 t :=
    (hcont_f2.mono hsub).intervalIntegrable
  have hyoung : ∀ s, f s (u s) ≤ (ν / 2) * ‖u s‖ ^ 2 + (1 / (2 * ν)) * ‖f s‖ ^ 2 := fun s ↦ by
    have hcs : f s (u s) ≤ ‖f s‖ * ‖u s‖ := (le_abs_self _).trans ((f s).le_opNorm (u s))
    have hsq : 0 ≤ (ν * ‖u s‖ - ‖f s‖) ^ 2 := sq_nonneg _
    have h2ν : 0 < 2 * ν := by positivity
    have hid : (ν / 2) * ‖u s‖ ^ 2 + (1 / (2 * ν)) * ‖f s‖ ^ 2 - ‖f s‖ * ‖u s‖ =
        (ν * ‖u s‖ - ‖f s‖) ^ 2 / (2 * ν) := by
      field_simp [hν.ne']; ring
    linarith [div_nonneg hsq h2ν.le]
  have hint_le : ∫ s in (0 : ℝ)..t, f s (u s) ≤
      ((ν / 2) * ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) +
        ((1 / (2 * ν)) * ∫ s in (0 : ℝ)..t, ‖f s‖ ^ 2) := by
    have h1 := intervalIntegral.integral_mono_on ht.1 hint_fu (hint_n.add hint_f2) fun s _ ↦
      hyoung s
    have hadd := intervalIntegral.integral_add hint_n hint_f2
    have hc1 := intervalIntegral.integral_const_mul (μ := volume) (a := 0) (b := t) (ν / 2)
      (fun s ↦ ‖u s‖ ^ 2)
    have hc2 := intervalIntegral.integral_const_mul (μ := volume) (a := 0) (b := t) (1 / (2 * ν))
      (fun s ↦ ‖f s‖ ^ 2)
    change ∫ s in (0 : ℝ)..t, (f s) (u s) ≤
      ∫ s in (0 : ℝ)..t, ((ν / 2) * ‖u s‖ ^ 2 + (1 / (2 * ν)) * ‖f s‖ ^ 2) at h1
    rw [hadd] at h1
    change ∫ s in (0 : ℝ)..t, (f s) (u s) ≤
      (∫ s in (0 : ℝ)..t, (ν / 2) * ‖u s‖ ^ 2) +
        (∫ s in (0 : ℝ)..t, (1 / (2 * ν)) * ‖f s‖ ^ 2) at h1
    rw [hc1, hc2] at h1
    exact h1
  calc ‖ι (u t)‖ ^ 2 + ν * ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2
      = 2 * ((1 / 2 : ℝ) * ‖ι (u t)‖ ^ 2 + ν * ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) -
          ν * ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2 := by ring
    _ = 2 * ((1 / 2 : ℝ) * ‖ι (u 0)‖ ^ 2 + ∫ s in (0 : ℝ)..t, f s (u s)) -
          ν * ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2 := by rw [hE]
    _ ≤ 2 * ((1 / 2 : ℝ) * ‖ι (u 0)‖ ^ 2 +
          (((ν / 2) * ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) +
            ((1 / (2 * ν)) * ∫ s in (0 : ℝ)..t, ‖f s‖ ^ 2))) -
          ν * ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2 := by linarith [hint_le]
    _ = ‖ι (u 0)‖ ^ 2 + (1 / ν) * ∫ s in (0 : ℝ)..t, ‖f s‖ ^ 2 := by
          field_simp [hν.ne']; ring

/-- **Exponential absorbing ball** for evolutionary Navier–Stokes (Temam Ch. III):
under Poincaré inequality `lam₁ ‖ι v‖_H² ≤ ‖v‖_V²` (`lam₁ > 0`) and uniform forcing `‖f s‖ ≤ F`,
`‖ι (u t)‖_H² ≤ exp(-ν lam₁ t) ‖ι (u 0)‖_H² + (F² / (ν² lam₁)) * (1 - exp(-ν lam₁ t))`. -/
@[main_result, folklore]
theorem ns_evolution_absorbing_ball {B : NavierStokesConvection V} {ι : V →L[ℝ] H}
    {ν lam₁ F T : ℝ} (hν : 0 < ν) (hlam : 0 < lam₁) (_hF : 0 ≤ F)
    (hpoinc : ∀ v : V, lam₁ * ‖ι v‖ ^ 2 ≤ ‖v‖ ^ 2)
    {f : ℝ → StrongDual ℝ V} {u u' : ℝ → V}
    (h : IsNSEvolutionCurve B ι ν T f u u')
    (hf_bd : ∀ s ∈ Icc (0 : ℝ) T, ‖f s‖ ≤ F)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖ι (u t)‖ ^ 2 ≤
      exp (-(ν * lam₁ * t)) * ‖ι (u 0)‖ ^ 2 +
        (F ^ 2 / (ν ^ 2 * lam₁)) * (1 - exp (-(ν * lam₁ * t))) := by
  let a : ℝ := ν * lam₁
  have ha_pos : 0 < a := mul_pos hν hlam
  let φ : ℝ → ℝ := fun s ↦ exp (a * s) * ‖ι (u s)‖ ^ 2
  have hφ_deriv : ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivAt φ
        (exp (a * s) * (a * ‖ι (u s)‖ ^ 2 + 2 * (f s (u s) - ν * ‖u s‖ ^ 2))) s :=
    fun s hs ↦ by
      have h1 : HasDerivAt (fun r ↦ exp (a * r)) (exp (a * s) * a) s :=
        ((hasDerivAt_id s).const_mul a).exp.congr_deriv (by simp only [id_eq]; ring)
      have h2 : HasDerivAt (fun r ↦ ‖ι (u r)‖ ^ 2) (2 * (f s (u s) - ν * ‖u s‖ ^ 2)) s := by
        have ho := (ns_energy_ode h hs).const_mul 2
        have heq : (fun r ↦ 2 * ((1 / 2 : ℝ) * ‖ι (u r)‖ ^ 2)) = fun r ↦ ‖ι (u r)‖ ^ 2 := by
          ext r; ring
        rwa [heq] at ho
      exact (h1.mul h2).congr_deriv (by ring)
  have hderiv_le : ∀ s ∈ Icc (0 : ℝ) T,
      exp (a * s) * (a * ‖ι (u s)‖ ^ 2 + 2 * (f s (u s) - ν * ‖u s‖ ^ 2)) ≤
        exp (a * s) * (F ^ 2 / ν) := fun s hs ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    have hp := hpoinc (u s)
    have hcs : f s (u s) ≤ F * ‖u s‖ :=
      ((le_abs_self _).trans ((f s).le_opNorm (u s))).trans
        (mul_le_mul_of_nonneg_right (hf_bd s hs) (norm_nonneg _))
    have hsq : 0 ≤ (ν * ‖u s‖ - F) ^ 2 := sq_nonneg _
    have hid : 2 * F * ‖u s‖ - ν * ‖u s‖ ^ 2 ≤ F ^ 2 / ν := by
      rw [le_div_iff₀ hν]; nlinarith
    dsimp only [a]; nlinarith
  have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hcont_lhs : ContinuousOn
      (fun s ↦ exp (a * s) * (a * ‖ι (u s)‖ ^ 2 + 2 * (f s (u s) - ν * ‖u s‖ ^ 2)))
      (Icc 0 T) := by
    have he : ContinuousOn (fun s ↦ exp (a * s)) (Icc 0 T) :=
      (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have huH : ContinuousOn (fun s ↦ ‖ι (u s)‖ ^ 2) (Icc 0 T) :=
      ((ι.continuous.comp_continuousOn h.cont_u).norm).pow 2
    have hfu : ContinuousOn (fun s ↦ f s (u s)) (Icc 0 T) :=
      isBoundedBilinearMap_apply.continuous.comp_continuousOn (h.cont_f.prodMk h.cont_u)
    have huV : ContinuousOn (fun s ↦ ‖u s‖ ^ 2) (Icc 0 T) := (h.cont_u.norm).pow 2
    exact he.mul ((continuousOn_const.mul huH).add
      (continuousOn_const.mul (hfu.sub (continuousOn_const.mul huV))))
  have hcont_rhs : Continuous (fun s ↦ exp (a * s) * (F ^ 2 / ν)) :=
    (continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hφ_deriv s (hsub hs)) (hcont_lhs.mono hsub).intervalIntegrable
  have hint_le := intervalIntegral.integral_mono_on ht.1
    (hcont_lhs.mono hsub).intervalIntegrable (hcont_rhs.intervalIntegrable (μ := volume) 0 t)
    fun s hs ↦ hderiv_le s (Icc_subset_Icc_right ht.2 hs)
  have hrhs_val : ∫ s in (0 : ℝ)..t, exp (a * s) * (F ^ 2 / ν) =
      (F ^ 2 / (ν * a)) * (exp (a * t) - 1) := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun r ↦ exp (a * r) / a * (F ^ 2 / ν)) (exp (a * s) * (F ^ 2 / ν)) s :=
      fun s _ ↦ by
        have h1 : HasDerivAt (fun r ↦ exp (a * r)) (exp (a * s) * a) s :=
          ((hasDerivAt_id s).const_mul a).exp.congr_deriv (by simp only [id_eq]; ring)
        exact ((h1.div_const a).mul_const (F ^ 2 / ν)).congr_deriv (by field_simp [ha_pos.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_rhs.intervalIntegrable 0 t)]
    simp only [mul_zero, exp_zero]
    field_simp [hν.ne', ha_pos.ne']
  rw [hftc, hrhs_val] at hint_le
  have hφ0 : φ 0 = ‖ι (u 0)‖ ^ 2 := by simp [φ]
  rw [hφ0] at hint_le
  have hmul := mul_le_mul_of_nonneg_left hint_le (exp_pos (-(a * t))).le
  have he1 : exp (-(a * t)) * φ t = ‖ι (u t)‖ ^ 2 := by
    dsimp only [φ]; rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  have he2 : exp (-(a * t)) * (exp (a * t) - 1) = 1 - exp (-(a * t)) := by
    rw [mul_sub, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  have hden_eq : ν * a = ν ^ 2 * lam₁ := by dsimp [a]; ring
  have hrew : exp (-(a * t)) * (‖ι (u 0)‖ ^ 2 + (F ^ 2 / (ν * a)) * (exp (a * t) - 1)) =
      exp (-(a * t)) * ‖ι (u 0)‖ ^ 2 + (F ^ 2 / (ν ^ 2 * lam₁)) * (1 - exp (-(a * t))) := by
    rw [mul_add, hden_eq,
      show exp (-(a * t)) * (F ^ 2 / (ν ^ 2 * lam₁) * (exp (a * t) - 1)) =
        (F ^ 2 / (ν ^ 2 * lam₁)) * (exp (-(a * t)) * (exp (a * t) - 1)) by ring, he2]
  linarith

/-- Simplified absorbing-ball radius bound:
`‖ι (u t)‖_H² ≤ exp(-ν lam₁ t) ‖ι (u 0)‖_H² + F² / (ν² lam₁)`. -/
theorem ns_evolution_absorbing_ball_le {B : NavierStokesConvection V} {ι : V →L[ℝ] H}
    {ν lam₁ F T : ℝ} (hν : 0 < ν) (hlam : 0 < lam₁) (hF : 0 ≤ F)
    (hpoinc : ∀ v : V, lam₁ * ‖ι v‖ ^ 2 ≤ ‖v‖ ^ 2)
    {f : ℝ → StrongDual ℝ V} {u u' : ℝ → V}
    (h : IsNSEvolutionCurve B ι ν T f u u')
    (hf_bd : ∀ s ∈ Icc (0 : ℝ) T, ‖f s‖ ≤ F)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖ι (u t)‖ ^ 2 ≤ exp (-(ν * lam₁ * t)) * ‖ι (u 0)‖ ^ 2 + F ^ 2 / (ν ^ 2 * lam₁) := by
  have hb := ns_evolution_absorbing_ball hν hlam hF hpoinc h hf_bd ht
  have h1 : (F ^ 2 / (ν ^ 2 * lam₁)) * (1 - exp (-(ν * lam₁ * t))) ≤ F ^ 2 / (ν ^ 2 * lam₁) := by
    have hnn : 0 ≤ F ^ 2 / (ν ^ 2 * lam₁) := by positivity
    nlinarith [exp_pos (-(ν * lam₁ * t))]
  linarith

/-- **2D Navier–Stokes weak–strong continuous dependence** via Ladyzhenskaya's inequality
`|B(w, u₂, w)| ≤ C_L * ‖ι w‖_H * ‖w‖_V * ‖u₂‖_V` and an exponential integrating factor:
`‖ι (u₁ t - u₂ t)‖_H² ≤ exp((C_L² / (2 ν)) ∫₀ᵗ ‖u₂ s‖_V² ds) * ‖ι (u₁ 0 - u₂ 0)‖_H²`. -/
@[main_result, folklore]
theorem ns_2d_weak_strong_stability {B : NavierStokesConvection V} {ι : V →L[ℝ] H}
    {ν C_L T : ℝ} (hν : 0 < ν)
    {f : ℝ → StrongDual ℝ V} {u₁ u₁' u₂ u₂' : ℝ → V}
    (h₁ : IsNSEvolutionCurve B ι ν T f u₁ u₁')
    (h₂ : IsNSEvolutionCurve B ι ν T f u₂ u₂')
    (hlady : ∀ s ∈ Icc (0 : ℝ) T, ∀ w : V,
      |B.form w (u₂ s) w| ≤ C_L * ‖ι w‖ * ‖w‖ * ‖u₂ s‖)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖ι (u₁ t - u₂ t)‖ ^ 2 ≤
      exp ((C_L ^ 2 / (2 * ν)) * ∫ s in (0 : ℝ)..t, ‖u₂ s‖ ^ 2) * ‖ι (u₁ 0 - u₂ 0)‖ ^ 2 := by
  let w : ℝ → V := fun s ↦ u₁ s - u₂ s
  let g : ℝ → ℝ := fun s ↦ (C_L ^ 2 / (2 * ν)) * ‖u₂ s‖ ^ 2
  have hcont_g : ContinuousOn g (Icc 0 T) := continuousOn_const.mul ((h₂.cont_u.norm).pow 2)
  have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  let G : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, g r
  have hG_deriv : ∀ s ∈ Ioo (0 : ℝ) T, HasDerivAt G (g s) s := fun s hs ↦ by
    have hsub_s : uIcc (0 : ℝ) s ⊆ Icc 0 T := by
      rw [uIcc_of_le hs.1.le]; exact Icc_subset_Icc_right hs.2.le
    have hmem : Icc (0 : ℝ) T ∈ nhds s := Icc_mem_nhds hs.1 hs.2
    have hsm := (hcont_g.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter
      (μ := volume) isOpen_Ioo
    exact intervalIntegral.integral_hasDerivAt_right
      (hcont_g.mono hsub_s).intervalIntegrable
      (hsm s hs)
      (hcont_g.continuousAt hmem)
  have hG_cont : ContinuousOn G (Icc 0 T) := by
    have hT_nn : 0 ≤ T := ht.1.trans ht.2
    have hint_g : IntegrableOn g (uIcc 0 T) volume := by
      rw [uIcc_of_le hT_nn]; exact hcont_g.integrableOn_Icc
    exact (intervalIntegral.continuousOn_primitive_interval hint_g).mono
      (by rw [uIcc_of_le hT_nn])
  let ψ : ℝ → ℝ := fun s ↦ exp (-(G s)) * ‖ι (w s)‖ ^ 2
  have hψ_noninc : ψ t ≤ ψ 0 := by
    have hw_deriv : ∀ s ∈ Icc (0 : ℝ) T,
        HasDerivAt (fun r ↦ ‖ι (w r)‖ ^ 2)
          (-2 * ν * ‖w s‖ ^ 2 - 2 * B.form (w s) (u₂ s) (w s)) s := fun s hs ↦ by
      have hd1 : HasDerivAt (fun r ↦ ι (w r)) (ι (u₁' s - u₂' s)) s := by
        have h := (h₁.hasDeriv s hs).sub (h₂.hasDeriv s hs)
        refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
        · simp [w, map_sub]
        · simp [map_sub]
      have hd := (hd1.inner ℝ hd1).congr_deriv (by
        rw [real_inner_comm (ι (w s)) (ι (u₁' s - u₂' s))])
      have heq : (fun r ↦ ⟪ι (w r), ι (w r)⟫_ℝ) = fun r ↦ ‖ι (w r)‖ ^ 2 := by
        ext r; rw [real_inner_self_eq_norm_sq]
      rw [heq] at hd
      refine hd.congr_deriv ?_
      have hp1 := h₁.pde s hs (w s)
      have hp2 := h₂.pde s hs (w s)
      have hbl : B.form (u₁ s) (u₁ s) (w s) - B.form (u₂ s) (u₂ s) (w s) =
          B.form (w s) (u₂ s) (w s) := by
        have hu1_eq : u₁ s = w s + u₂ s := by dsimp [w]; abel
        calc B.form (u₁ s) (u₁ s) (w s) - B.form (u₂ s) (u₂ s) (w s)
            = B.form (w s + u₂ s) (w s + u₂ s) (w s) - B.form (u₂ s) (u₂ s) (w s) := by
                rw [hu1_eq]
          _ = (B.form (w s) (w s) (w s) + B.form (w s) (u₂ s) (w s)) +
                (B.form (u₂ s) (w s) (w s) + B.form (u₂ s) (u₂ s) (w s)) -
                B.form (u₂ s) (u₂ s) (w s) := by simp only [map_add, add_apply]; ring
          _ = B.form (w s) (u₂ s) (w s) := by rw [B.self_zero, B.self_zero]; ring
      have hin1 : ⟪ι (u₁' s - u₂' s), ι (w s)⟫_ℝ =
          ⟪ι (u₁' s), ι (w s)⟫_ℝ - ⟪ι (u₂' s), ι (w s)⟫_ℝ := by
        rw [map_sub, inner_sub_left]
      have hin2 : ν * ⟪w s, w s⟫_ℝ = ν * ⟪u₁ s, w s⟫_ℝ - ν * ⟪u₂ s, w s⟫_ℝ := by
        dsimp only [w]; rw [inner_sub_left]; ring
      rw [real_inner_self_eq_norm_sq] at hin2
      have hc : ⟪ι (w s), ι (u₁' s - u₂' s)⟫_ℝ = ⟪ι (u₁' s - u₂' s), ι (w s)⟫_ℝ :=
        real_inner_comm _ _
      linarith
    have hψ_d : ∀ s ∈ Ioo (0 : ℝ) T,
        HasDerivAt ψ
          (exp (-(G s)) * (-g s * ‖ι (w s)‖ ^ 2 - 2 * ν * ‖w s‖ ^ 2 -
            2 * B.form (w s) (u₂ s) (w s))) s := fun s hs ↦ by
      have h1 : HasDerivAt (fun r ↦ exp (-(G r))) (exp (-(G s)) * (-g s)) s :=
        (hG_deriv s hs).neg.exp
      exact (h1.mul (hw_deriv s (Ioo_subset_Icc_self hs))).congr_deriv (by ring)
    have hle0 : ∀ s ∈ Ioo (0 : ℝ) T,
        exp (-(G s)) * (-g s * ‖ι (w s)‖ ^ 2 - 2 * ν * ‖w s‖ ^ 2 -
          2 * B.form (w s) (u₂ s) (w s)) ≤ 0 := fun s hs ↦ by
      have hs' := Ioo_subset_Icc_self hs
      refine mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le ?_
      have hb := (abs_le.mp (hlady s hs' (w s))).1
      have hsq : 0 ≤ (2 * ν * ‖w s‖ - C_L * ‖u₂ s‖ * ‖ι (w s)‖) ^ 2 := sq_nonneg _
      dsimp only [g]
      have hpos : 0 < 2 * ν := by positivity
      have hid : 2 * C_L * ‖ι (w s)‖ * ‖w s‖ * ‖u₂ s‖ - 2 * ν * ‖w s‖ ^ 2 ≤
          (C_L ^ 2 / (2 * ν)) * ‖u₂ s‖ ^ 2 * ‖ι (w s)‖ ^ 2 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hpos]; nlinarith
      linarith
    have hψ_cont : ContinuousOn ψ (Icc 0 T) :=
      (continuous_exp.comp_continuousOn hG_cont.neg).mul
        (((ι.continuous.comp_continuousOn (h₁.cont_u.sub h₂.cont_u)).norm).pow 2)
    exact antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hψ_cont
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hψ_d s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        rw [(hψ_d s hs).deriv]; exact hle0 s hs)
      ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have hψ0 : ψ 0 = ‖ι (w 0)‖ ^ 2 := by simp [ψ, G]
  rw [hψ0] at hψ_noninc
  have hmul := mul_le_mul_of_nonneg_left hψ_noninc (exp_pos (G t)).le
  have he : exp (G t) * ψ t = ‖ι (w t)‖ ^ 2 := by
    dsimp only [ψ]; rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have hGt : G t = (C_L ^ 2 / (2 * ν)) * ∫ s in (0 : ℝ)..t, ‖u₂ s‖ ^ 2 := by
    dsimp only [G, g]; exact intervalIntegral.integral_const_mul _ _
  rw [he, hGt] at hmul
  exact hmul

/-- **2D Navier–Stokes weak–strong uniqueness**: if `u₁ 0 = u₂ 0`, then `ι (u₁ t) = ι (u₂ t)`
for all `t ∈ [0, T]`. -/
@[main_result, folklore]
theorem ns_2d_weak_strong_unique {B : NavierStokesConvection V} {ι : V →L[ℝ] H}
    {ν C_L T : ℝ} (hν : 0 < ν)
    {f : ℝ → StrongDual ℝ V} {u₁ u₁' u₂ u₂' : ℝ → V}
    (h₁ : IsNSEvolutionCurve B ι ν T f u₁ u₁')
    (h₂ : IsNSEvolutionCurve B ι ν T f u₂ u₂')
    (hlady : ∀ s ∈ Icc (0 : ℝ) T, ∀ w : V,
      |B.form w (u₂ s) w| ≤ C_L * ‖ι w‖ * ‖w‖ * ‖u₂ s‖)
    (hinit : ι (u₁ 0) = ι (u₂ 0))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ι (u₁ t) = ι (u₂ t) := by
  have hb := ns_2d_weak_strong_stability hν h₁ h₂ hlady ht
  rw [show ι (u₁ 0 - u₂ 0) = 0 by rw [map_sub, hinit, sub_self], norm_zero] at hb
  have hsq : ‖ι (u₁ t - u₂ t)‖ ^ 2 ≤ 0 := by simpa using hb
  have h0 : ι (u₁ t - u₂ t) = 0 :=
    norm_eq_zero.mp (by nlinarith [norm_nonneg (ι (u₁ t - u₂ t))])
  exact sub_eq_zero.mp (by rwa [map_sub] at h0)

end EvolutionaryNavierStokes

end OptimizationDynamics.PDE.Parabolic
