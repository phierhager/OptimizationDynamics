/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OptimizationDynamics.Foundations.Analysis.ODE.GlobalLipschitz
public import OptimizationDynamics.PDE.Elliptic.Stokes
public import OptimizationDynamics.PDE.Parabolic.LionsMagenesTrace
public import OptimizationDynamics.PDE.Parabolic.FaedoGalerkinEvolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import OptimizationDynamics.Foundations.Analysis.Normed.Module.EberleinSmulian
import OptimizationDynamics.Foundations.Topology.ContinuousMap.Ascoli
import OptimizationDynamics.Meta.Provenance

/-! # Infinite-Dimensional 2D Leray–Hopf Weak Solutions (Temam Ch. III, Thm. 3.1)

Constructs genuine infinite-dimensional Leray–Hopf weak solutions to the 2D incompressible
Navier–Stokes equations on an arbitrary separable Gelfand triple `E : EvolutionTriple V H`
with compact embedding `E.ι : V →L[ℝ] H`, skew-symmetric convection `B : NavierStokesConvection V`,
and 2D Ladyzhenskaya estimate (Temam 1997, Ch. III, Thm. 3.1 & Lemma 3.2):

1. **Hilbert-space radial retraction (`radialRetract`)**:
   `1`-Lipschitz retraction onto `closedBall 0 R` in any real inner-product space.
2. **Global Carathéodory Faedo–Galerkin existence (`galerkin_caratheodory_ns_exists`,
   `galerkin_ode_global_exists`)**:
   solves the nonlinear `m`-mode Galerkin system for any `L¹` (in particular `L²`) forcing via
   radial retraction, Bielecki weighted contraction, and the Bochner energy identity
   `FaedoGalerkinEvolution.bochner_norm_sq_sub`, proving uniform `L^∞(0, T; H) ∩ L²(0, T; V)`
   bounds and exact energy equality.
3. **Finite-projection Ehrling lemma & diagonal Arzelà–Ascoli extraction**:
   `finite_proj_ehrling` yields strong `L²(0, T; H)` compactness directly from uniform time
   equicontinuity of `t ↦ ⟪E.ι (u_m t), E.ι (w_k)⟫_H` without needing an eigenbasis.
4. **Infinite-dimensional 2D `L²(0, T; V)` convection limit passage (`ns_convection_limit_L2`)**:
   proves `∫₀ᵀ b(u_n, u_n, v) φ → ∫₀ᵀ b(u, u, v) φ` for measurable `L²(0, T; V)` sequences
   converging strongly in `L²(0, T; H)` using skew-symmetry and the 2D Ladyzhenskaya bound.
5. **Main theorem (`leray_hopf_2d_exists`, `leray_hopf_2d_exists_strongDual`)**:
   constructs `(u, u_tilde, g)` with `u ∈ L²(0, T; V)`, `u_tilde ∈ C_w([0, T]; H) ∩ L^∞(0, T; H)`,
   `u_tilde 0 = u₀`, `u_tilde =ᵐ E.ι ∘ u`, `g ∈ L²(0, T; V*)` representing `u'`, satisfying the
   exact weak 2D Navier–Stokes equation for all `v ∈ V` and `φ ∈ C¹([0, T])` with `φ T = 0`, and
   the sharp Leray–Hopf energy inequality on `[0, t]` for every `t ∈ [0, T]`.
6. **Concrete 3-mode Fourier triad benchmark** (`fourierTriadB`, `fourier_triad_global_exists`).

## References

* [temam1997]
* [evans2010]
* [brezis2011]
-/

@[expose] public section

set_option linter.style.longFile 3400

noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ENNReal BigOperators
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.PDE.Parabolic.LionsMagenesTrace
open OptimizationDynamics.PDE.Parabolic.FaedoGalerkinEvolution

namespace OptimizationDynamics.PDE.Parabolic.LerayHopfExistence2D

/-! ### Section 1: Hilbert-space radial retraction -/

section RadialRetraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial retraction onto the closed ball `closedBall 0 R` in a real inner-product space. -/
def radialRetract (R : ℝ) (y : E) : E :=
  if ‖y‖ ≤ R then y else (R / ‖y‖) • y

lemma radialRetract_norm_le {R : ℝ} (hR : 0 ≤ R) (y : E) : ‖radialRetract R y‖ ≤ R := by
  unfold radialRetract
  split_ifs with h
  · exact h
  · have hy : 0 < ‖y‖ := by linarith
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hy.le), div_mul_cancel₀ _ hy.ne']

lemma radialRetract_eq_self {R : ℝ} {y : E} (hy : ‖y‖ ≤ R) : radialRetract R y = y := by
  unfold radialRetract; simp [hy]

/-- **Exact `1`-Lipschitzness of the radial retraction onto `closedBall 0 R`** on any real
inner-product space (zero `[FiniteDimensional]` assumption). -/
lemma radialRetract_lipschitz {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith 1 (radialRetract (E := E) R) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hsq_le : ‖radialRetract R x - radialRetract R y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have hcase : ∀ a b : E, ‖a‖ ≤ R → R < ‖b‖ →
        ‖a - (R / ‖b‖) • b‖ ^ 2 ≤ ‖a - b‖ ^ 2 := fun a b ha hb ↦ by
      have hb_pos : 0 < ‖b‖ := lt_of_le_of_lt hR hb
      set t : ℝ := R / ‖b‖
      have ht0 : 0 ≤ t := div_nonneg hR hb_pos.le
      have ht1 : t ≤ 1 := (div_le_one hb_pos).mpr hb.le
      have ht_nb : t * ‖b‖ = R := div_mul_cancel₀ R hb_pos.ne'
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht0,
        real_inner_smul_right]
      have hcs : ⟪a, b⟫_ℝ ≤ ‖a‖ * ‖b‖ := real_inner_le_norm a b
      have hdiff : (‖a‖ ^ 2 - 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2) -
          (‖a‖ ^ 2 - 2 * (t * ⟪a, b⟫_ℝ) + (t * ‖b‖) ^ 2) =
          (1 - t) * ((1 + t) * ‖b‖ ^ 2 - 2 * ⟪a, b⟫_ℝ) := by ring
      have hfac : 0 ≤ (1 + t) * ‖b‖ ^ 2 - 2 * ⟪a, b⟫_ℝ := by
        have h1 : 2 * ⟪a, b⟫_ℝ ≤ 2 * (R * ‖b‖) := by
          have := mul_le_mul_of_nonneg_right ha hb_pos.le
          linarith
        have h2 : 2 * (R * ‖b‖) = 2 * t * ‖b‖ ^ 2 := by rw [← ht_nb]; ring
        nlinarith [sq_nonneg ‖b‖]
      nlinarith
    unfold radialRetract
    split_ifs with hx hy hy
    · exact le_rfl
    · exact hcase x y hx (lt_of_not_ge hy)
    · rw [norm_sub_rev ((R / ‖x‖) • x) y, norm_sub_rev x y]
      exact hcase y x hy (lt_of_not_ge hx)
    · have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hR (lt_of_not_ge hx)
      have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt hR (lt_of_not_ge hy)
      have htx : 0 ≤ R / ‖x‖ := div_nonneg hR hx_pos.le
      have hty : 0 ≤ R / ‖y‖ := div_nonneg hR hy_pos.le
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg htx, Real.norm_of_nonneg hty,
        real_inner_smul_left, real_inner_smul_right,
        show (R / ‖x‖) * ‖x‖ = R from div_mul_cancel₀ R hx_pos.ne',
        show (R / ‖y‖) * ‖y‖ = R from div_mul_cancel₀ R hy_pos.ne']
      have hcs : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
      have hcoef : R ^ 2 / (‖x‖ * ‖y‖) ≤ 1 :=
        (div_le_one (mul_pos hx_pos hy_pos)).mpr (by nlinarith [lt_of_not_ge hx, lt_of_not_ge hy])
      have hdiff : (‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) -
          (R ^ 2 - 2 * (R / ‖x‖ * (R / ‖y‖ * ⟪x, y⟫_ℝ)) + R ^ 2) =
          (‖x‖ - ‖y‖) ^ 2 +
            2 * (1 - R ^ 2 / (‖x‖ * ‖y‖)) * (‖x‖ * ‖y‖ - ⟪x, y⟫_ℝ) := by
        field_simp [hx_pos.ne', hy_pos.ne']; ring
      have hnn : 0 ≤ (‖x‖ - ‖y‖) ^ 2 +
          2 * (1 - R ^ 2 / (‖x‖ * ‖y‖)) * (‖x‖ * ‖y‖ - ⟪x, y⟫_ℝ) :=
        add_nonneg (sq_nonneg _)
          (mul_nonneg (by linarith) (sub_nonneg.mpr hcs))
      linarith
  nlinarith [norm_nonneg (radialRetract R x - radialRetract R y), norm_nonneg (x - y)]

end RadialRetraction

/-! ### Section 2: Global Faedo–Galerkin ODE (smooth and Carathéodory) -/

section GlobalGalerkinODE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Global existence and uniform energy bound for finite-mode Faedo–Galerkin Navier–Stokes ODEs
with continuous forcing on any complete real Hilbert space `E`. (For the full infinite-dimensional
weak Navier–Stokes theorem with `L²(0, T; V*)` forcing, see `leray_hopf_2d_exists`.) -/
theorem galerkin_ode_global_exists
    {A : E →L[ℝ] E} {B : E →L[ℝ] E →L[ℝ] E} {f : ℝ → E}
    {ν lam₁ T : ℝ} (hν : 0 < ν) (hlam₁ : 0 < lam₁) (hT : 0 ≤ T)
    (hcoerc : ∀ y : E, lam₁ * ‖y‖ ^ 2 ≤ ⟪A y, y⟫_ℝ)
    (hskew : ∀ y : E, ⟪B y y, y⟫_ℝ = 0)
    (hf_c : Continuous f) (y₀ : E) :
    ∃ y : ℝ → E,
      y 0 = y₀ ∧
      (∀ t ∈ Icc (0 : ℝ) T, HasDerivAt y (f t - ν • A (y t) - B (y t) (y t)) t) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        ‖y t‖ ^ 2 + ν * (∫ s in (0 : ℝ)..t, ⟪A (y s), y s⟫_ℝ) ≤
          ‖y₀‖ ^ 2 + (1 / (ν * lam₁)) * (∫ s in (0 : ℝ)..t, ‖f s‖ ^ 2)) := by
  let E_T : ℝ := ‖y₀‖ ^ 2 + (1 / (ν * lam₁)) * ∫ s in (0 : ℝ)..T, ‖f s‖ ^ 2
  have hET_nn : 0 ≤ E_T :=
    add_nonneg (sq_nonneg _)
      (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _))
  let R : ℝ := Real.sqrt E_T + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hET_lt_R2 : E_T < R ^ 2 := by
    have h1 : Real.sqrt E_T < R := by dsimp only [R]; linarith
    have h2 : (Real.sqrt E_T) ^ 2 < R ^ 2 := by nlinarith [Real.sqrt_nonneg E_T]
    rwa [Real.sq_sqrt hET_nn] at h2
  have hy0_lt_R : ‖y₀‖ < R := by
    have hf_nn : 0 ≤ ∫ s in (0 : ℝ)..T, ‖f s‖ ^ 2 :=
      intervalIntegral.integral_nonneg (μ := volume) hT fun _ _ ↦ sq_nonneg _
    have h1 : ‖y₀‖ ^ 2 ≤ E_T := by
      dsimp only [E_T]
      linarith [mul_nonneg (by positivity : 0 ≤ 1 / (ν * lam₁)) hf_nn]
    nlinarith [norm_nonneg y₀]
  let F : ℝ → E → E := fun t y ↦
    let yr := radialRetract R y
    f t - ν • A yr - B yr yr
  let K_val : ℝ := ν * ‖A‖ + 2 * ‖B‖ * R
  have hK_nn : 0 ≤ K_val := by dsimp only [K_val]; positivity
  let K : NNReal := ⟨K_val, hK_nn⟩
  have hF_lip : ∀ t : ℝ, LipschitzWith K (F t) := fun t ↦ by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    change ‖F t x - F t y‖ ≤ K_val * ‖x - y‖
    set xr := radialRetract R x
    set yr := radialRetract R y
    have hxr : ‖xr‖ ≤ R := radialRetract_norm_le hR_pos.le x
    have hyr : ‖yr‖ ≤ R := radialRetract_norm_le hR_pos.le y
    have hret_d : ‖xr - yr‖ ≤ ‖x - y‖ := by
      have := (radialRetract_lipschitz (E := E) hR_pos.le).dist_le_mul x y
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using this
    have hdiff : F t x - F t y = -(ν • A (xr - yr)) - (B (xr - yr) xr + B yr (xr - yr)) := by
      dsimp only [F]
      have hB_split : B xr xr - B yr yr = B (xr - yr) xr + B yr (xr - yr) := by
        rw [map_sub, sub_apply, map_sub]; abel
      rw [map_sub, smul_sub, ← hB_split]; abel
    rw [hdiff]
    have hA_bd : ‖ν • A (xr - yr)‖ ≤ ν * ‖A‖ * ‖xr - yr‖ := by
      rw [norm_smul, Real.norm_of_nonneg hν.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (A.le_opNorm _) hν.le
    have hB1 : ‖B (xr - yr) xr‖ ≤ ‖B‖ * R * ‖xr - yr‖ := by
      calc ‖B (xr - yr) xr‖ ≤ ‖B (xr - yr)‖ * ‖xr‖ := (B (xr - yr)).le_opNorm xr
        _ ≤ (‖B‖ * ‖xr - yr‖) * R :=
            mul_le_mul (B.le_opNorm _) hxr (norm_nonneg _) (by positivity)
        _ = ‖B‖ * R * ‖xr - yr‖ := by ring
    have hB2 : ‖B yr (xr - yr)‖ ≤ ‖B‖ * R * ‖xr - yr‖ := by
      calc ‖B yr (xr - yr)‖ ≤ ‖B yr‖ * ‖xr - yr‖ := (B yr).le_opNorm _
        _ ≤ (‖B‖ * ‖yr‖) * ‖xr - yr‖ :=
            mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
        _ ≤ (‖B‖ * R) * ‖xr - yr‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyr (norm_nonneg _))
              (norm_nonneg _)
    calc ‖-(ν • A (xr - yr)) - (B (xr - yr) xr + B yr (xr - yr))‖
        ≤ ‖-(ν • A (xr - yr))‖ + ‖B (xr - yr) xr + B yr (xr - yr)‖ := norm_sub_le _ _
      _ ≤ ‖ν • A (xr - yr)‖ + (‖B (xr - yr) xr‖ + ‖B yr (xr - yr)‖) := by
          rw [norm_neg]; exact add_le_add_right (norm_add_le _ _) _
      _ ≤ K_val * ‖xr - yr‖ := by dsimp only [K_val]; linarith
      _ ≤ K_val * ‖x - y‖ := mul_le_mul_of_nonneg_left hret_d hK_nn
  have hF_cont : ∀ y : E, Continuous (fun t ↦ F t y) := fun y ↦
    (hf_c.sub continuous_const).sub continuous_const
  obtain ⟨y, hy0, hy_ic⟩ := ODE.exists_integralCurve_of_lipschitzWith hF_lip hF_cont 0 y₀
  have hy_d : ∀ t : ℝ, HasDerivAt y (F t (y t)) t := fun t ↦ hy_ic t
  have hy_c : Continuous y := continuous_iff_continuousAt.mpr fun t ↦ (hy_d t).continuousAt
  have henergy : ∀ s ∈ Icc (0 : ℝ) T, (∀ r ∈ Icc (0 : ℝ) s, ‖y r‖ ≤ R) →
      ‖y s‖ ^ 2 + ν * (∫ r in (0 : ℝ)..s, ⟪A (y r), y r⟫_ℝ) ≤
        ‖y₀‖ ^ 2 + (1 / (ν * lam₁)) * (∫ r in (0 : ℝ)..s, ‖f r‖ ^ 2) := fun s hs hball ↦ by
    have hE_d : ∀ r ∈ uIcc (0 : ℝ) s,
        HasDerivAt (fun τ ↦ ‖y τ‖ ^ 2 + ν * ∫ τ' in (0 : ℝ)..τ, ⟪A (y τ'), y τ'⟫_ℝ)
          (2 * ⟪f r, y r⟫_ℝ - ν * ⟪A (y r), y r⟫_ℝ) r := fun r hr ↦ by
      rw [Set.uIcc_of_le hs.1] at hr
      have hnsq : HasDerivAt (fun τ ↦ ‖y τ‖ ^ 2) (2 * ⟪F r (y r), y r⟫_ℝ) r := by
        have h1 := (hy_d r).inner ℝ (hy_d r)
        have heq : (fun τ ↦ ⟪y τ, y τ⟫_ℝ) = fun τ ↦ ‖y τ‖ ^ 2 := by
          ext τ; exact real_inner_self_eq_norm_sq _
        rw [heq] at h1
        exact h1.congr_deriv (by rw [real_inner_comm (y r) (F r (y r))]; ring)
      have hret : radialRetract R (y r) = y r := radialRetract_eq_self (hball r hr)
      have hFr : ⟪F r (y r), y r⟫_ℝ = ⟪f r, y r⟫_ℝ - ν * ⟪A (y r), y r⟫_ℝ := by
        dsimp only [F]; rw [hret, inner_sub_left, inner_sub_left, real_inner_smul_left,
          hskew (y r), sub_zero]
      have hAy_c : Continuous (fun τ ↦ ⟪A (y τ), y τ⟫_ℝ) :=
        (A.continuous.comp hy_c).inner hy_c
      have hint_d : HasDerivAt (fun τ ↦ ∫ τ' in (0 : ℝ)..τ, ⟪A (y τ'), y τ'⟫_ℝ)
          ⟪A (y r), y r⟫_ℝ r :=
        intervalIntegral.integral_hasDerivAt_right (hAy_c.intervalIntegrable 0 r)
          (hAy_c.stronglyMeasurableAtFilter _ _) hAy_c.continuousAt
      exact (hnsq.add (hint_d.const_mul ν)).congr_deriv (by rw [hFr]; ring)
    have hAy_c : Continuous (fun τ ↦ ⟪A (y τ), y τ⟫_ℝ) := (A.continuous.comp hy_c).inner hy_c
    have hpt : ∀ r ∈ Icc (0 : ℝ) s,
        2 * ⟪f r, y r⟫_ℝ - ν * ⟪A (y r), y r⟫_ℝ ≤ (1 / (ν * lam₁)) * ‖f r‖ ^ 2 := fun r _ ↦ by
      have hcs : ⟪f r, y r⟫_ℝ ≤ ‖f r‖ * ‖y r‖ := real_inner_le_norm _ _
      have hsq : 0 ≤ (ν * lam₁ * ‖y r‖ - ‖f r‖) ^ 2 := sq_nonneg _
      have hmul : (2 * (‖f r‖ * ‖y r‖)) * (ν * lam₁) ≤
          ν ^ 2 * lam₁ ^ 2 * ‖y r‖ ^ 2 + ‖f r‖ ^ 2 := by linarith
      have hdiv := (le_div_iff₀ (mul_pos hν hlam₁)).mpr hmul
      have hsplit : (ν ^ 2 * lam₁ ^ 2 * ‖y r‖ ^ 2 + ‖f r‖ ^ 2) / (ν * lam₁) =
          ν * (lam₁ * ‖y r‖ ^ 2) + (1 / (ν * lam₁)) * ‖f r‖ ^ 2 := by
        field_simp [hν.ne', hlam₁.ne']
      have hνA : ν * (lam₁ * ‖y r‖ ^ 2) ≤ ν * ⟪A (y r), y r⟫_ℝ :=
        mul_le_mul_of_nonneg_left (hcoerc (y r)) hν.le
      linarith
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hE_d
      (((continuous_const.mul (hf_c.inner hy_c)).sub
        (continuous_const.mul hAy_c)).intervalIntegrable 0 s)
    simp only [intervalIntegral.integral_same, mul_zero, add_zero, hy0] at hftc
    have hm := intervalIntegral.integral_mono_on (μ := volume) hs.1
      (((continuous_const.mul (hf_c.inner hy_c)).sub
        (continuous_const.mul hAy_c)).intervalIntegrable 0 s)
      ((continuous_const.mul (hf_c.norm.pow 2)).intervalIntegrable 0 s)
      hpt
    dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply] at hm
    rw [intervalIntegral.integral_const_mul] at hm
    linarith
  have hstay : ∀ t ∈ Icc (0 : ℝ) T, ‖y t‖ ≤ R := by
    by_contra hbad
    push Not at hbad
    obtain ⟨t₁, ht₁, ht₁_gt⟩ := hbad
    let S : Set ℝ := { t ∈ Icc (0 : ℝ) T | R ≤ ‖y t‖ }
    have hS_ne : S.Nonempty := ⟨t₁, ht₁, ht₁_gt.le⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
    let tStar : ℝ := sInf S
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (isClosed_le continuous_const hy_c.norm)
    have htS_mem : tStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hball_star : ∀ r ∈ Icc (0 : ℝ) tStar, ‖y r‖ ≤ R := fun r hr ↦ by
      rcases eq_or_lt_of_le hr.2 with rfl | hlt
      · by_contra hgt; push Not at hgt
        have hpos : 0 < tStar := by
          by_contra h0; push Not at h0
          have : tStar = 0 := le_antisymm h0 htS_mem.1.1
          rw [this, hy0] at hgt; linarith
        have hev : ∀ᶠ s in 𝓝 tStar, R < ‖y s‖ :=
          (isOpen_lt continuous_const hy_c.norm).mem_nhds hgt
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hev
        let s := max 0 (tStar - δ / 2)
        have hs_lt : s < tStar := max_lt hpos (by linarith)
        have hs_in : s ∈ S :=
          ⟨⟨le_max_left _ _, hs_lt.le.trans htS_mem.1.2⟩,
           (hδ (by
             rw [Metric.mem_ball, Real.dist_eq, abs_lt]
             exact ⟨by linarith [le_max_right 0 (tStar - δ / 2)], by linarith⟩)).le⟩
        exact hs_lt.not_ge (csInf_le hS_bdd hs_in)
      · by_contra hgt; push Not at hgt
        exact hlt.not_ge (csInf_le hS_bdd ⟨⟨hr.1, hr.2.trans htS_mem.1.2⟩, hgt.le⟩)
    have hE_star := henergy tStar htS_mem.1 hball_star
    have hAy_nn : 0 ≤ ν * ∫ r in (0 : ℝ)..tStar, ⟪A (y r), y r⟫_ℝ :=
      mul_nonneg hν.le (intervalIntegral.integral_nonneg htS_mem.1.1 fun r _ ↦
        (mul_nonneg hlam₁.le (sq_nonneg _)).trans (hcoerc (y r)))
    have hft_le : ∫ r in (0 : ℝ)..tStar, ‖f r‖ ^ 2 ≤ ∫ r in (0 : ℝ)..T, ‖f r‖ ^ 2 := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        ((hf_c.norm.pow 2).intervalIntegrable (μ := volume) 0 tStar)
        ((hf_c.norm.pow 2).intervalIntegrable (μ := volume) tStar T)
      have hnn : 0 ≤ ∫ r in tStar..T, ‖f r‖ ^ 2 :=
        intervalIntegral.integral_nonneg (μ := volume) htS_mem.1.2 fun _ _ ↦ sq_nonneg _
      dsimp only [Pi.pow_apply] at h1
      linarith
    have hlt_R2 : ‖y tStar‖ ^ 2 < R ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hft_le (by positivity : 0 ≤ 1 / (ν * lam₁))
      dsimp only [E_T] at hET_lt_R2
      linarith
    have hge_R2 : R ^ 2 ≤ ‖y tStar‖ ^ 2 := by nlinarith [htS_mem.2, hR_pos]
    linarith
  refine ⟨y, hy0, fun t ht ↦ ?_, fun t ht ↦ henergy t ht fun r hr ↦ hstay r ⟨hr.1, hr.2.trans ht.2⟩⟩
  have hret : radialRetract R (y t) = y t := radialRetract_eq_self (hstay t ht)
  simpa only [F, hret] using hy_d t

/-- Global solution of the Carathéodory nonlinear ODE
`y(t) = y₀ + ∫₀ᵗ (g(s) - ν A (y s) - B (y s) (y s)) ds` on `[0, T]` via radial retraction,
Bielecki weighted contraction, and the exact Bochner energy identity. -/
theorem galerkin_caratheodory_ns_exists
    {A : E →L[ℝ] E} {B : E →L[ℝ] E →L[ℝ] E} {g : ℝ → E}
    {ν T R_bd : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (hcoerc : ∀ y : E, 0 ≤ ⟪A y, y⟫_ℝ)
    (hskew : ∀ y : E, ⟪B y y, y⟫_ℝ = 0)
    (hg : IntegrableOn g (Icc 0 T) volume) (y₀ : E)
    (hE_le : ∀ (y : ℝ → E), ContinuousOn y (Icc 0 T) →
      ∀ t ∈ Icc 0 T,
        2 * ∫ s in (0 : ℝ)..t, (⟪g s, y s⟫_ℝ - ν * ⟪A (y s), y s⟫_ℝ) ≤ R_bd)
    (hR_gt : ‖y₀‖ ^ 2 + R_bd < (Real.sqrt (max (‖y₀‖ ^ 2 + R_bd) 0) + 1) ^ 2) :
    ∃ y : C(Icc (0 : ℝ) T, E),
      let ye : ℝ → E := fun s ↦ if hs : s ∈ Icc 0 T then y ⟨s, hs⟩ else 0
      y ⟨0, ⟨le_rfl, hT⟩⟩ = y₀ ∧
      (∀ t : Icc (0 : ℝ) T,
        y t = y₀ + ∫ s in (0 : ℝ)..t.1, (g s - ν • A (ye s) - B (ye s) (ye s))) ∧
      (∀ t ∈ Icc 0 T,
        ‖ye t‖ ^ 2 - ‖y₀‖ ^ 2 =
          2 * ∫ s in (0 : ℝ)..t, (⟪g s, ye s⟫_ℝ - ν * ⟪A (ye s), ye s⟫_ℝ)) := by
  let _ := hν
  let _ := hcoerc
  let R : ℝ := Real.sqrt (max (‖y₀‖ ^ 2 + R_bd) 0) + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  let K : ℝ := ν * ‖A‖ + 2 * ‖B‖ * R
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  let N : E → E := fun y ↦
    let yr := radialRetract R y
    ν • A yr + B yr yr
  have hN_lip : ∀ x y : E, ‖N x - N y‖ ≤ K * ‖x - y‖ := fun x y ↦ by
    set xr := radialRetract R x
    set yr := radialRetract R y
    have hxr : ‖xr‖ ≤ R := radialRetract_norm_le hR_pos.le x
    have hyr : ‖yr‖ ≤ R := radialRetract_norm_le hR_pos.le y
    have hret_d : ‖xr - yr‖ ≤ ‖x - y‖ := by
      have := (radialRetract_lipschitz (E := E) hR_pos.le).dist_le_mul x y
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using this
    have hdiff : N x - N y = ν • A (xr - yr) + (B (xr - yr) xr + B yr (xr - yr)) := by
      dsimp only [N]
      have hB_split : B xr xr - B yr yr = B (xr - yr) xr + B yr (xr - yr) := by
        rw [map_sub, sub_apply, map_sub]; abel
      rw [map_sub, smul_sub, ← hB_split]; abel
    rw [hdiff]
    have hA_bd : ‖ν • A (xr - yr)‖ ≤ ν * ‖A‖ * ‖xr - yr‖ := by
      rw [norm_smul, Real.norm_of_nonneg hν.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (A.le_opNorm _) hν.le
    have hB1 : ‖B (xr - yr) xr‖ ≤ ‖B‖ * R * ‖xr - yr‖ :=
      ((B (xr - yr)).le_opNorm xr).trans <|
        (mul_le_mul (B.le_opNorm _) hxr (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hB2 : ‖B yr (xr - yr)‖ ≤ ‖B‖ * R * ‖xr - yr‖ :=
      ((B yr).le_opNorm _).trans <|
        (mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)).trans <|
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hyr (norm_nonneg _)) (norm_nonneg _)
    calc ‖ν • A (xr - yr) + (B (xr - yr) xr + B yr (xr - yr))‖
        ≤ ‖ν • A (xr - yr)‖ + (‖B (xr - yr) xr‖ + ‖B yr (xr - yr)‖) :=
          (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _ ≤ K * ‖xr - yr‖ := by dsimp only [K]; linarith
      _ ≤ K * ‖x - y‖ := mul_le_mul_of_nonneg_left hret_d hK_nn
  have hN_cont : Continuous N :=
    LipschitzWith.continuous (K := ⟨K, hK_nn⟩) (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      change ‖N x - N y‖ ≤ K * ‖x - y‖
      exact hN_lip x y)
  have hN_int : ∀ (c : C(Icc (0 : ℝ) T, E)) {s : Set ℝ}, s ⊆ Icc 0 T → MeasurableSet s →
      IntegrableOn (fun r ↦ N (if hr : r ∈ Icc 0 T then c ⟨r, hr⟩ else 0)) s volume :=
    fun c s hs_sub hs_m ↦ by
      have hc_cont : ContinuousOn (fun r ↦ N (if hr : r ∈ Icc 0 T then c ⟨r, hr⟩ else 0))
          (Icc 0 T) := by
        intro r hr
        have h1 : ContinuousWithinAt (fun x : Icc (0 : ℝ) T ↦ N (c x)) univ ⟨r, hr⟩ :=
          (hN_cont.comp c.continuous).continuousWithinAt
        rw [Metric.continuousWithinAt_iff] at h1 ⊢
        intro ε hε; obtain ⟨δ, hδ, hd⟩ := h1 ε hε
        refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
        simp only [hx, hr, ↓reduceDIte]
        exact hd trivial (by simpa [Subtype.dist_eq] using hdist)
      exact (hc_cont.integrableOn_Icc).mono_set hs_sub
  set w : ℝ := 2 * K + 1
  have hw_pos : 0 < w := by linarith
  let toW : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E) := fun c ↦
    ⟨fun t ↦ Real.exp (-w * t.1) • c t,
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul c.continuous⟩
  let fromW : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E) := fun c ↦
    ⟨fun t ↦ Real.exp (w * t.1) • c t,
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul c.continuous⟩
  let Φ : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E) := fun z ↦
    let c := fromW z
    let F : ℝ → E := fun s ↦ y₀ + ∫ r in (0 : ℝ)..s,
      (g r - N (if hr : r ∈ Icc 0 T then c ⟨r, hr⟩ else 0))
    have hF_c : ContinuousOn F (Icc 0 T) :=
      continuousOn_const.add
        ((intervalIntegral.continuousOn_primitive_interval
          (by rw [uIcc_of_le hT]
              exact hg.sub (hN_int c Subset.rfl measurableSet_Icc))).mono
          (by rw [uIcc_of_le hT]))
    toW ⟨fun t ↦ F t.1, hF_c.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  have hcontract : ContractingWith (1 / 2 : NNReal) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    set c₁ := fromW z₁
    set c₂ := fromW z₂
    have hsub_t : Ioc 0 t.1 ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl t.2.2)
    have hgi : ∀ c : C(Icc (0 : ℝ) T, E), IntervalIntegrable
        (fun s ↦ g s - N (if hs : s ∈ Icc 0 T then c ⟨s, hs⟩ else 0)) volume 0 t.1 := fun c ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.2.1]
      exact (hg.mono_set hsub_t).sub (hN_int c hsub_t measurableSet_Ioc)
    have hval : (Φ z₁ - Φ z₂) t = Real.exp (-w * t.1) •
        ∫ s in (0 : ℝ)..t.1,
          (N (if hs : s ∈ Icc 0 T then c₂ ⟨s, hs⟩ else 0) -
           N (if hs : s ∈ Icc 0 T then c₁ ⟨s, hs⟩ else 0)) := by
      change Real.exp (-w * t.1) • (y₀ + ∫ s in (0 : ℝ)..t.1, _) -
          Real.exp (-w * t.1) • (y₀ + ∫ s in (0 : ℝ)..t.1, _) = _
      rw [← smul_sub, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (hgi c₁) (hgi c₂)]
      congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
      abel
    rw [hval, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hdiff_i : IntervalIntegrable (fun s ↦
        ‖N (if hs : s ∈ Icc 0 T then c₂ ⟨s, hs⟩ else 0) -
          N (if hs : s ∈ Icc 0 T then c₁ ⟨s, hs⟩ else 0)‖) volume 0 t.1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.2.1]
      exact ((hN_int c₂ hsub_t measurableSet_Ioc).sub (hN_int c₁ hsub_t measurableSet_Ioc)).norm
    have hbd_int : ‖∫ s in (0 : ℝ)..t.1,
        (N (if hs : s ∈ Icc 0 T then c₂ ⟨s, hs⟩ else 0) -
         N (if hs : s ∈ Icc 0 T then c₁ ⟨s, hs⟩ else 0))‖ ≤
        ∫ s in (0 : ℝ)..t.1, K * ‖z₁ - z₂‖ * Real.exp (w * s) :=
      (intervalIntegral.norm_integral_le_integral_norm t.2.1).trans <|
        intervalIntegral.integral_mono_on t.2.1 hdiff_i
          ((continuous_const.mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable
            0 t.1)
          fun s hs ↦ by
            have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
            simp only [hsT, ↓reduceDIte]
            have hcy : ‖c₂ ⟨s, hsT⟩ - c₁ ⟨s, hsT⟩‖ = Real.exp (w * s) * ‖(z₁ - z₂) ⟨s, hsT⟩‖ := by
              change ‖Real.exp (w * s) • z₂ ⟨s, hsT⟩ - Real.exp (w * s) • z₁ ⟨s, hsT⟩‖ = _
              rw [← smul_sub, norm_smul, Real.norm_eq_abs,
                abs_of_pos (Real.exp_pos _), norm_sub_rev]; rfl
            calc ‖N (c₂ ⟨s, hsT⟩) - N (c₁ ⟨s, hsT⟩)‖
                ≤ K * ‖c₂ ⟨s, hsT⟩ - c₁ ⟨s, hsT⟩‖ := hN_lip _ _
              _ ≤ K * (Real.exp (w * s) * ‖z₁ - z₂‖) := by
                  rw [hcy]
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (z₁ - z₂) ⟨s, hsT⟩)
                      (Real.exp_pos _).le) hK_nn
              _ = K * ‖z₁ - z₂‖ * Real.exp (w * s) := by ring
    have hftc : ∫ s in (0 : ℝ)..t.1, Real.exp (w * s) = (Real.exp (w * t.1) - 1) / w := by
      have hcexp : Continuous (fun s : ℝ ↦ Real.exp (w * s)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (((Real.hasDerivAt_exp (w * s)).comp s
          ((hasDerivAt_id' s).const_mul w)).div_const w).congr_deriv
            (by rw [mul_one, mul_div_cancel_right₀ _ hw_pos.ne']))
        (hcexp.intervalIntegrable 0 t.1)
      simpa [mul_zero, Real.exp_zero, sub_div] using this
    rw [intervalIntegral.integral_const_mul, hftc] at hbd_int
    have hexp : Real.exp (-w * t.1) * (Real.exp (w * t.1) - 1) ≤ 1 := by
      rw [mul_sub, ← Real.exp_add, show -w * t.1 + w * t.1 = 0 by ring, Real.exp_zero, mul_one]
      linarith [Real.exp_pos (-w * t.1)]
    have hKw : K / w ≤ 1 / 2 := (div_le_div_iff₀ hw_pos two_pos).mpr (by dsimp [w]; linarith)
    exact (mul_le_mul_of_nonneg_left hbd_int (Real.exp_pos _).le).trans <|
      calc Real.exp (-w * t.1) * (K * ‖z₁ - z₂‖ * ((Real.exp (w * t.1) - 1) / w))
          = (K / w) * (Real.exp (-w * t.1) * (Real.exp (w * t.1) - 1)) * ‖z₁ - z₂‖ := by ring
        _ ≤ (1 / 2) * 1 * ‖z₁ - z₂‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hKw hexp
                (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr
                  (Real.one_le_exp (mul_nonneg hw_pos.le t.2.1)))) (by norm_num))
              (norm_nonneg _)
        _ = (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by ring
  have : Nonempty C(Icc (0 : ℝ) T, E) := ⟨0⟩
  let zstar := hcontract.fixedPoint Φ
  let y : C(Icc (0 : ℝ) T, E) := fromW zstar
  let ye : ℝ → E := fun s ↦ if hs : s ∈ Icc 0 T then y ⟨s, hs⟩ else 0
  have hfix : ∀ t : Icc (0 : ℝ) T, y t = y₀ + ∫ s in (0 : ℝ)..t.1, (g s - N (ye s)) := fun t ↦ by
    have ht := congrArg (fun z : C(Icc (0 : ℝ) T, E) ↦ Real.exp (w * t.1) • z t)
      hcontract.fixedPoint_isFixedPt.symm
    change Real.exp (w * t.1) • zstar t =
      Real.exp (w * t.1) • (Real.exp (-w * t.1) • (y₀ + ∫ s in (0 : ℝ)..t.1, _)) at ht
    rwa [smul_smul, ← Real.exp_add, show w * t.1 + -w * t.1 = 0 by ring, Real.exp_zero,
      one_smul] at ht
  have hrhs_int : IntegrableOn (fun s ↦ g s - N (ye s)) (Icc 0 T) volume :=
    hg.sub (hN_int y Subset.rfl measurableSet_Icc)
  have hye_eq : ∀ t ∈ Icc 0 T, ye t = y₀ + ∫ s in (0 : ℝ)..t, (g s - N (ye s)) := fun t ht ↦ by
    simp only [ye, ht, ↓reduceDIte]; exact hfix ⟨t, ht⟩
  have hye0 : ye 0 = y₀ := by
    have h := hye_eq 0 ⟨le_rfl, hT⟩
    simpa only [intervalIntegral.integral_same, add_zero] using h
  have hye_cont : ContinuousOn ye (Icc 0 T) := by
    have hF_c : ContinuousOn (fun t ↦ y₀ + ∫ s in (0 : ℝ)..t, (g s - N (ye s))) (Icc 0 T) :=
      continuousOn_const.add
        ((intervalIntegral.continuousOn_primitive_interval
          (by rw [uIcc_of_le hT]; exact hrhs_int)).mono (by rw [uIcc_of_le hT]))
    exact hF_c.congr fun t ht ↦ hye_eq t ht
  have hstay : ∀ t ∈ Icc (0 : ℝ) T, ‖ye t‖ ≤ R := by
    by_contra hbad
    push Not at hbad
    obtain ⟨t₁, ht₁, ht₁_gt⟩ := hbad
    let S : Set ℝ := { t ∈ Icc (0 : ℝ) T | R ≤ ‖ye t‖ }
    have hS_ne : S.Nonempty := ⟨t₁, ht₁, ht₁_gt.le⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
    have hS_closed : IsClosed S :=
      hye_cont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let tStar : ℝ := sInf S
    have htS_mem : tStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hball_star : ∀ r ∈ Icc (0 : ℝ) tStar, ‖ye r‖ ≤ R := fun r hr ↦ by
      rcases eq_or_lt_of_le hr.2 with rfl | hlt
      · by_contra hgt; push Not at hgt
        have hpos : 0 < tStar := by
          by_contra h0; push Not at h0
          have ht0 : tStar = 0 := le_antisymm h0 htS_mem.1.1
          have h0_bd : 2 * ∫ s in (0 : ℝ)..0, (⟪g s, ye s⟫_ℝ - ν * ⟪A (ye s), ye s⟫_ℝ) ≤ R_bd :=
            hE_le ye hye_cont 0 ⟨le_rfl, hT⟩
          simp only [intervalIntegral.integral_same, mul_zero] at h0_bd
          rw [ht0, hye0] at hgt
          have : ‖y₀‖ ^ 2 < R ^ 2 := by dsimp only [R]; linarith
          nlinarith [norm_nonneg y₀, hR_pos]
        have hc := hye_cont.norm.continuousWithinAt htS_mem.1
        rw [Metric.continuousWithinAt_iff] at hc
        obtain ⟨δ, hδ, hd⟩ := hc (‖ye tStar‖ - R) (by linarith)
        let s := max 0 (tStar - δ / 2)
        have hs_lt : s < tStar := max_lt hpos (by linarith)
        have hs_mem : s ∈ Icc 0 T := ⟨le_max_left _ _, hs_lt.le.trans htS_mem.1.2⟩
        have hs_d : dist s tStar < δ := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [le_max_right 0 (tStar - δ / 2)], by linarith⟩
        have hs_gt : R < ‖ye s‖ := by
          have := hd hs_mem hs_d
          rw [Real.dist_eq, abs_lt] at this
          linarith
        exact hs_lt.not_ge (csInf_le hS_bdd ⟨hs_mem, hs_gt.le⟩)
      · by_contra hgt; push Not at hgt
        exact hlt.not_ge (csInf_le hS_bdd ⟨⟨hr.1, hr.2.trans htS_mem.1.2⟩, hgt.le⟩)
    have hboch := bochner_norm_sq_sub (c₀ := y₀) hrhs_int tStar htS_mem.1
    dsimp only at hboch
    have hcongr_lhs : (y₀ + ∫ s in (0 : ℝ)..tStar, (g s - N (ye s))) = ye tStar :=
      (hye_eq tStar htS_mem.1).symm
    have hcongr_rhs : ∫ s in (0 : ℝ)..tStar,
          ⟪g s - N (ye s), y₀ + ∫ r in (0 : ℝ)..s, (g r - N (ye r))⟫_ℝ =
        ∫ s in (0 : ℝ)..tStar, (⟪g s, ye s⟫_ℝ - ν * ⟪A (ye s), ye s⟫_ℝ) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le htS_mem.1.1] at hs
        rw [← hye_eq s ⟨hs.1, hs.2.trans htS_mem.1.2⟩]
        dsimp only [N]
        rw [radialRetract_eq_self (hball_star s hs), inner_sub_left, inner_add_left,
          real_inner_smul_left, hskew (ye s), add_zero]
    rw [hcongr_lhs, hcongr_rhs] at hboch
    have hle := hE_le ye hye_cont tStar htS_mem.1
    have hlt_R2 : ‖ye tStar‖ ^ 2 < R ^ 2 := by dsimp only [R]; linarith
    have hge_R2 : R ^ 2 ≤ ‖ye tStar‖ ^ 2 := by nlinarith [htS_mem.2, hR_pos]
    linarith
  have hN_eq : ∀ s ∈ Icc 0 T, N (ye s) = ν • A (ye s) + B (ye s) (ye s) := fun s hs ↦ by
    dsimp only [N]; rw [radialRetract_eq_self (hstay s hs)]
  refine ⟨y, ?_, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · simpa only [ye, le_rfl, hT, mem_Icc, and_self, ↓reduceDIte] using hye0
  · rw [hfix t]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le t.2.1] at hs
    rw [hN_eq s ⟨hs.1, hs.2.trans t.2.2⟩]; abel
  · have hboch := bochner_norm_sq_sub (c₀ := y₀) hrhs_int t ht
    dsimp only at hboch
    have hcongr_lhs : (y₀ + ∫ s in (0 : ℝ)..t, (g s - N (ye s))) = ye t := (hye_eq t ht).symm
    have hcongr_rhs : ∫ s in (0 : ℝ)..t,
          ⟪g s - N (ye s), y₀ + ∫ r in (0 : ℝ)..s, (g r - N (ye r))⟫_ℝ =
        ∫ s in (0 : ℝ)..t, (⟪g s, ye s⟫_ℝ - ν * ⟪A (ye s), ye s⟫_ℝ) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs
        rw [← hye_eq s ⟨hs.1, hs.2.trans ht.2⟩, hN_eq s ⟨hs.1, hs.2.trans ht.2⟩,
          inner_sub_left, inner_add_left, real_inner_smul_left, hskew (ye s), add_zero]
    rwa [hcongr_lhs, hcongr_rhs] at hboch

end GlobalGalerkinODE

/-! ### Section 3: Finite-projection Ehrling lemma & diagonal Arzelà–Ascoli -/

section CompactnessTools

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Finite-projection Ehrling / Friedrichs lemma** (Temam Ch. III, Thm. 3.1):
if `E.ι : V →L[ℝ] H` is compact and `w : ℕ → V` has dense range in `V`, then for every `ε > 0`
there exist `N : ℕ` and `C > 0` such that for all `x : V`,
`‖E.ι x‖ ≤ ε * ‖x‖ + C * ∑ k ∈ Finset.range N, |⟪E.ι x, E.ι (w k)⟫_ℝ|`. -/
theorem finite_proj_ehrling (E : EvolutionTriple V H) (hi : IsCompactOperator E.ι)
    {w : ℕ → V} (hw_dense : Dense (range w)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ x : V,
      ‖E.ι x‖ ≤ ε * ‖x‖ + C * ∑ k ∈ Finset.range N, |⟪E.ι x, E.ι (w k)⟫_ℝ| := by
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ x : V,
      ε * ‖x‖ + (n + 1 : ℝ) * ∑ k ∈ Finset.range n, |⟪E.ι x, E.ι (w k)⟫_ℝ| < ‖E.ι x‖ :=
    fun n ↦ hnot n (n + 1 : ℝ) (by positivity)
  choose x hx using hex
  have hx_ne : ∀ n, x n ≠ 0 := fun n h0 ↦ by have := hx n; simp [h0] at this
  let v : ℕ → V := fun n ↦ (‖x n‖⁻¹ : ℝ) • x n
  have hv_norm : ∀ n, ‖v n‖ = 1 := fun n ↦ by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hx_ne n))]
  have hv_ineq : ∀ n : ℕ,
      ε + (n + 1 : ℝ) * ∑ k ∈ Finset.range n, |⟪E.ι (v n), E.ι (w k)⟫_ℝ| < ‖E.ι (v n)‖ :=
    fun n ↦ by
      have hp : 0 < ‖x n‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hx_ne n))
      have hm := mul_lt_mul_of_pos_left (hx n) hp
      have hl : ‖E.ι (v n)‖ = ‖x n‖⁻¹ * ‖E.ι (x n)‖ := by
        dsimp only [v]; rw [map_smul, norm_smul, Real.norm_of_nonneg hp.le]
      have hs : ∑ k ∈ Finset.range n, |⟪E.ι (v n), E.ι (w k)⟫_ℝ| =
          ‖x n‖⁻¹ * ∑ k ∈ Finset.range n, |⟪E.ι (x n), E.ι (w k)⟫_ℝ| := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [v]; rw [map_smul, real_inner_smul_left, abs_mul, abs_of_pos hp]
      rw [hl, hs]
      have hrew : ‖x n‖⁻¹ * (ε * ‖x n‖ +
            (n + 1 : ℝ) * ∑ k ∈ Finset.range n, |⟪E.ι (x n), E.ι (w k)⟫_ℝ|) =
          ε + (n + 1 : ℝ) * (‖x n‖⁻¹ * ∑ k ∈ Finset.range n, |⟪E.ι (x n), E.ι (w k)⟫_ℝ|) := by
        field_simp [norm_ne_zero_iff.mpr (hx_ne n)]
      rwa [hrew] at hm
  have hbdd : Bornology.IsBounded (range v) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨n, rfl⟩; exact (hv_norm n).le⟩
  obtain ⟨K, hK_cpt, hK_sub⟩ := hi.image_subset_compact_of_bounded (f := E.ι.toLinearMap) hbdd
  obtain ⟨y, -, φ, hφ, hy⟩ := hK_cpt.isSeqCompact (fun n ↦ hK_sub ⟨v n, mem_range_self n, rfl⟩)
  have hy_orth : ∀ k : ℕ, ⟪y, E.ι (w k)⟫_ℝ = 0 := fun k ↦ by
    have hlim : Tendsto (fun j ↦ |⟪E.ι (v (φ j)), E.ι (w k)⟫_ℝ|) atTop (𝓝 |⟪y, E.ι (w k)⟫_ℝ|) :=
      (hy.inner tendsto_const_nhds).abs
    have hzero : Tendsto (fun j ↦ |⟪E.ι (v (φ j)), E.ι (w k)⟫_ℝ|) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
        ((tendsto_const_nhds (x := ‖E.ι‖)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds :
            Tendsto (fun j : ℕ ↦ (j : ℝ) + 1) atTop atTop))
      filter_upwards [eventually_gt_atTop k] with j hj
      have hk_mem : k ∈ Finset.range (φ j) := Finset.mem_range.mpr (hj.trans_le (hφ.id_le j))
      have hterm : |⟪E.ι (v (φ j)), E.ι (w k)⟫_ℝ| ≤
          ∑ l ∈ Finset.range (φ j), |⟪E.ι (v (φ j)), E.ι (w l)⟫_ℝ| :=
        Finset.single_le_sum (f := fun l ↦ |⟪E.ι (v (φ j)), E.ι (w l)⟫_ℝ|)
          (fun _ _ ↦ abs_nonneg _) hk_mem
      have h1 : (j + 1 : ℝ) * |⟪E.ι (v (φ j)), E.ι (w k)⟫_ℝ| ≤ ‖E.ι‖ :=
        calc (j + 1 : ℝ) * |⟪E.ι (v (φ j)), E.ι (w k)⟫_ℝ|
            ≤ ((φ j : ℝ) + 1) * ∑ l ∈ Finset.range (φ j), |⟪E.ι (v (φ j)), E.ι (w l)⟫_ℝ| :=
              mul_le_mul (by exact_mod_cast Nat.succ_le_succ (hφ.id_le j)) hterm
                (abs_nonneg _) (by positivity)
          _ ≤ ‖E.ι (v (φ j))‖ := by linarith [hv_ineq (φ j)]
          _ ≤ ‖E.ι‖ := by simpa only [hv_norm (φ j), mul_one] using E.ι.le_opNorm (v (φ j))
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < j + 1)).mpr (by linarith)
    exact abs_eq_zero.mp (tendsto_nhds_unique hlim hzero)
  have hy_zero : y = 0 := by
    have hdH : Dense (E.ι '' range w) := by
      rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]; intro z
      rw [Metric.mem_closure_iff]; intro δ hδ
      obtain ⟨_, ⟨u, rfl⟩, hu⟩ := Metric.mem_closure_iff.mp (E.ι_dense z) (δ / 2) (by linarith)
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ :=
        Metric.mem_closure_iff.mp (hw_dense u) (δ / (2 * (‖E.ι‖ + 1))) (by positivity)
      refine ⟨E.ι (w k), ⟨w k, mem_range_self k, rfl⟩, ?_⟩
      calc dist z (E.ι (w k)) ≤ dist z (E.ι u) + dist (E.ι u) (E.ι (w k)) := dist_triangle _ _ _
        _ ≤ dist z (E.ι u) + ‖E.ι‖ * dist u (w k) :=
            add_le_add le_rfl (by rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact E.ι.le_opNorm _)
        _ < δ / 2 + (‖E.ι‖ + 1) * (δ / (2 * (‖E.ι‖ + 1))) :=
            add_lt_add_of_lt_of_le hu
              (mul_le_mul (by linarith) hk.le dist_nonneg (by positivity))
        _ = δ := by field_simp [show ‖E.ι‖ + 1 ≠ 0 by positivity]; ring
    have hcl : ∀ z ∈ closure (E.ι '' range w), ⟪y, z⟫_ℝ = 0 :=
      closure_minimal (by rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact hy_orth k)
        (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
    exact inner_self_eq_zero.mp (hcl y (by rw [hdH.closure_eq]; trivial))
  rw [hy_zero] at hy
  have hnorm_lim := hy.norm
  rw [norm_zero] at hnorm_lim
  obtain ⟨j, hj⟩ := (hnorm_lim.eventually (gt_mem_nhds hε)).exists
  have hge : ε ≤ ‖E.ι (v (φ j))‖ := by
    have hnn : 0 ≤ ((φ j : ℝ) + 1) * ∑ k ∈ Finset.range (φ j), |⟪E.ι (v (φ j)), E.ι (w k)⟫_ℝ| :=
      by positivity
    linarith [hv_ineq (φ j)]
  exact not_lt_of_ge hge hj

/-- Cantor diagonal extraction for a countable family of uniformly bounded, equicontinuous
sequences in `C([0, T], ℝ)`. -/
lemma diagonal_subseq_continuous {T : ℝ}
    (h : ℕ → ℕ → C(Icc (0 : ℝ) T, ℝ))
    (hbd : ∀ k, ∃ B : ℝ, ∀ m, ∀ t : Icc (0 : ℝ) T, |h k m t| ≤ B)
    (heq : ∀ k, Equicontinuous (fun m ↦ ⇑(h k m))) :
    ∃ (φ : ℕ → ℕ) (lim : ℕ → C(Icc (0 : ℝ) T, ℝ)),
      StrictMono φ ∧ ∀ k : ℕ, Tendsto (fun n ↦ h k (φ n)) atTop (𝓝 (lim k)) := by
  have hstep : ∀ (k : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (τ : ℕ → ℕ) (g : C(Icc (0 : ℝ) T, ℝ)),
        StrictMono τ ∧ Tendsto (fun n ↦ h k (ψ (τ n))) atTop (𝓝 g) := fun k ψ _ ↦ by
    obtain ⟨B, hB⟩ := hbd k
    have hK_cpt : IsCompact (Metric.closedBall (0 : ℝ) B) := isCompact_closedBall 0 B
    have hmem : ∀ n (t : Icc (0 : ℝ) T), h k (ψ n) t ∈ Metric.closedBall (0 : ℝ) B := fun n t ↦ by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; exact hB (ψ n) t
    have heq' : Equicontinuous (fun n ↦ ⇑(h k (ψ n))) := fun t ↦ by
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hd⟩ := Metric.equicontinuousAt_iff.mp (heq k t) ε hε
      exact ⟨δ, hδ, fun s hs n ↦ hd s hs (ψ n)⟩
    have hcomp : IsCompact (closure (range fun n ↦ h k (ψ n))) :=
      ContinuousMap.isCompact_closure_range_of_equicontinuous hK_cpt heq' hmem
    obtain ⟨g, -, τ, hτ, hg⟩ := hcomp.isSeqCompact (fun n ↦ subset_closure (mem_range_self n))
    exact ⟨τ, g, hτ, hg⟩
  -- Build nested subsequences `sub : ℕ → ℕ → ℕ` and limits `lim : ℕ → C(Icc 0 T, ℝ)`.
  let build : (k : ℕ) → Σ' (sub : ℕ → ℕ),
      StrictMono sub ∧ ∃ g : C(Icc (0 : ℝ) T, ℝ), Tendsto (fun n ↦ h k (sub n)) atTop (𝓝 g) :=
    Nat.rec
      (let p := hstep 0 id strictMono_id
       ⟨p.choose, p.choose_spec.choose_spec.1, p.choose_spec.choose, p.choose_spec.choose_spec.2⟩)
      fun k prev ↦
        let p := hstep (k + 1) prev.1 prev.2.1
        ⟨prev.1 ∘ p.choose, prev.2.1.comp p.choose_spec.choose_spec.1,
         p.choose_spec.choose, p.choose_spec.choose_spec.2⟩
  let sub : ℕ → ℕ → ℕ := fun k ↦ (build k).1
  let lim : ℕ → C(Icc (0 : ℝ) T, ℝ) := fun k ↦ (build k).2.2.choose
  have hsub_mono : ∀ k, StrictMono (sub k) := fun k ↦ (build k).2.1
  have hsub_lim : ∀ k, Tendsto (fun n ↦ h k (sub k n)) atTop (𝓝 (lim k)) :=
    fun k ↦ (build k).2.2.choose_spec
  have hsub_fac : ∀ k, ∃ τ : ℕ → ℕ, StrictMono τ ∧ sub (k + 1) = sub k ∘ τ := fun k ↦ by
    let p := hstep (k + 1) (build k).1 (build k).2.1
    exact ⟨p.choose, p.choose_spec.choose_spec.1, rfl⟩
  have hsub_fac_le : ∀ {j k : ℕ}, j ≤ k → ∃ τ : ℕ → ℕ, StrictMono τ ∧ sub k = sub j ∘ τ := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ m _ ih =>
      obtain ⟨τ₁, hτ₁, heq₁⟩ := ih
      obtain ⟨τ₂, hτ₂, heq₂⟩ := hsub_fac m
      exact ⟨τ₁ ∘ τ₂, hτ₁.comp hτ₂, by rw [heq₂, heq₁]; rfl⟩
  let φ : ℕ → ℕ := fun n ↦ sub n n
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ by
    obtain ⟨τ, hτ, heq⟩ := hsub_fac n
    change sub n n < sub (n + 1) (n + 1)
    rw [heq, Function.comp_apply]
    exact hsub_mono n (lt_of_lt_of_le (Nat.lt_succ_self n) (hτ.id_le (n + 1)))
  refine ⟨φ, lim, hφ_mono, fun k ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hsub_lim k) ε hε
  refine ⟨max k N₀, fun n hn ↦ ?_⟩
  have hkn : k ≤ n := (le_max_left _ _).trans hn
  obtain ⟨τ, hτ, heq⟩ := hsub_fac_le hkn
  have hge : N₀ ≤ τ n := ((le_max_right k N₀).trans hn).trans (hτ.id_le n)
  change dist (h k (sub n n)) (lim k) < ε
  rw [heq, Function.comp_apply]
  exact hN₀ (τ n) hge

end CompactnessTools

/-! ### Section 4: Infinite-dimensional 2D `L²(0, T; V)` convection limit & Leray–Hopf existence -/

section InfiniteDimLerayHopf2D

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma lp_norm_sq_eq_interval {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {T : ℝ} (hT : 0 ≤ T) (z : Lp F 2 (volume.restrict (Icc (0 : ℝ) T))) :
    ‖z‖ ^ 2 = ∫ s in (0 : ℝ)..T, ‖z s‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hT,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_self_eq_norm_sq _)

private lemma lp_sq_int {F : Type*} [NormedAddCommGroup F] {μ : Measure ℝ} (z : Lp F 2 μ) :
    Integrable (fun s ↦ ‖z s‖ ^ 2) μ :=
  ((Lp.memLp z).integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).congr
    (Eventually.of_forall fun _ ↦ Real.rpow_two _)

private lemma lp_l1_of_l2 {F : Type*} [NormedAddCommGroup F] {T : ℝ}
    (z : Lp F 2 (volume.restrict (Icc (0 : ℝ) T))) :
    IntegrableOn (z : ℝ → F) (Icc 0 T) volume :=
  haveI : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) T)) := ⟨by simp⟩
  (Lp.memLp z).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)

private lemma lp_cs_interval {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℝ}
    (hf_m : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hg_m : AEStronglyMeasurable g (volume.restrict (Icc 0 T)))
    (hf2 : IntegrableOn (fun s ↦ f s ^ 2) (Icc 0 T) volume)
    (hg2 : IntegrableOn (fun s ↦ g s ^ 2) (Icc 0 T) volume) :
    ∫ s in (0 : ℝ)..T, |f s * g s| ≤
      Real.sqrt (∫ s in (0 : ℝ)..T, f s ^ 2) * Real.sqrt (∫ s in (0 : ℝ)..T, g s ^ 2) := by
  let μT : Measure ℝ := volume.restrict (Icc 0 T)
  have hi_fg : Integrable (fun s ↦ |f s * g s|) μT :=
    ((hf2.add hg2).const_mul (1 / 2)).mono'
      (continuous_abs.comp_aestronglyMeasurable (hf_m.mul hg_m))
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_abs, abs_mul]
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (|f s| - |g s|), sq_abs (f s), sq_abs (g s)])
  set A := ∫ s in (0 : ℝ)..T, f s ^ 2
  set B_ := ∫ s in (0 : ℝ)..T, g s ^ 2
  set C := ∫ s in (0 : ℝ)..T, |f s * g s|
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
  have hB : 0 ≤ B_ := intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg hT fun _ _ ↦ abs_nonneg _
  have hq : ∀ r : ℝ, 0 ≤ r ^ 2 * A - 2 * r * C + B_ := fun r ↦ by
    have hnn : 0 ≤ ∫ s, (r * |f s| - |g s|) ^ 2 ∂μT := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun s ↦ (r * |f s| - |g s|) ^ 2) =
        fun s ↦ r ^ 2 * f s ^ 2 - 2 * r * |f s * g s| + g s ^ 2 := by
      ext s; rw [abs_mul]; nlinarith [sq_abs (f s), sq_abs (g s)]
    rw [hexp,
      integral_add (f := fun s ↦ r ^ 2 * f s ^ 2 - 2 * r * |f s * g s|)
        (g := fun s ↦ g s ^ 2) ((hf2.const_mul (r ^ 2)).sub (hi_fg.const_mul (2 * r))) hg2,
      integral_sub (f := fun s ↦ r ^ 2 * f s ^ 2)
        (g := fun s ↦ 2 * r * |f s * g s|) (hf2.const_mul (r ^ 2)) (hi_fg.const_mul (2 * r)),
      integral_const_mul, integral_const_mul] at hnn
    have hA' : ∫ s, f s ^ 2 ∂μT = A := by
      dsimp only [A, μT]; rw [intervalIntegral.integral_of_le hT,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hB' : ∫ s, g s ^ 2 ∂μT = B_ := by
      dsimp only [B_, μT]; rw [intervalIntegral.integral_of_le hT,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hC' : ∫ s, |f s * g s| ∂μT = C := by
      dsimp only [C, μT]; rw [intervalIntegral.integral_of_le hT,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    rwa [hA', hB', hC'] at hnn
  have hsq : C ^ 2 ≤ A * B_ := by
    by_cases hA0 : A = 0
    · by_contra hgt; push Not at hgt; rw [hA0, zero_mul] at hgt
      have hC_pos : 0 < C := by
        by_contra hle; push Not at hle; rw [le_antisymm hle hC] at hgt; simp at hgt
      have := hq ((B_ + 1) / (2 * C))
      rw [hA0, mul_zero, zero_sub] at this
      have hr : 2 * ((B_ + 1) / (2 * C)) * C = B_ + 1 := by field_simp [hC_pos.ne']
      linarith
    · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have := hq (C / A)
      have hr : A * ((C / A) ^ 2 * A - 2 * (C / A) * C + B_) = A * B_ - C ^ 2 := by
        field_simp [hA_pos.ne']; ring
      nlinarith [mul_nonneg hA_pos.le this]
  rw [← Real.sqrt_mul hA B_]
  exact (Real.le_sqrt hC (mul_nonneg hA hB)).mpr hsq

private lemma lp_norm_int_le_sqrt {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf_m : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hf2 : IntegrableOn (fun s ↦ f s ^ 2) (Icc 0 T) volume) :
    ∫ s in (0 : ℝ)..T, |f s| ≤ Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, f s ^ 2) := by
  have h := lp_cs_interval hT (f := fun _ ↦ (1 : ℝ)) (g := f)
    aestronglyMeasurable_const hf_m (integrableOn_const (hs := measure_Icc_lt_top.ne)) hf2
  simpa only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    mul_one] using h

private lemma cont_bound_Icc {T : ℝ} {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 T)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc 0 T, |φ s| ≤ B := by
  by_cases hne : (Icc 0 T).Nonempty
  · obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn hne hφ.norm
    exact ⟨|φ x|, abs_nonneg _, fun s hs ↦ by simpa [Real.norm_eq_abs] using hx hs⟩
  · exact ⟨0, le_rfl, fun s hs ↦ absurd ⟨s, hs⟩ hne⟩

omit [CompleteSpace V] [CompleteSpace H] in
/-- **2D Ladyzhenskaya estimate on the convection term for `u, u`:**
`∀ u v w, |b(u, v, w)| ≤ C_L √(‖ι u‖ ‖u‖) ‖v‖ √(‖ι w‖ ‖w‖)` implies
`|b(u, u, v)| ≤ C_L ‖ι u‖ ‖u‖ ‖v‖` by skew-symmetry. -/
lemma ladyzhenskaya_self_bound (B : NavierStokesConvection V) (ι : V →L[ℝ] H) {C_L : ℝ}
    (hLady : ∀ u v w : V,
      |B.form u v w| ≤ C_L * Real.sqrt (‖ι u‖ * ‖u‖) * ‖v‖ * Real.sqrt (‖ι w‖ * ‖w‖))
    (u v : V) :
    |B.form u u v| ≤ C_L * ‖ι u‖ * ‖u‖ * ‖v‖ := by
  rw [B.skew u u v, abs_neg]
  have h := hLady u v u
  have hsq : Real.sqrt (‖ι u‖ * ‖u‖) * Real.sqrt (‖ι u‖ * ‖u‖) = ‖ι u‖ * ‖u‖ :=
    Real.mul_self_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc |B.form u v u|
      ≤ C_L * Real.sqrt (‖ι u‖ * ‖u‖) * ‖v‖ * Real.sqrt (‖ι u‖ * ‖u‖) := h
    _ = C_L * (Real.sqrt (‖ι u‖ * ‖u‖) * Real.sqrt (‖ι u‖ * ‖u‖)) * ‖v‖ := by ring
    _ = C_L * ‖ι u‖ * ‖u‖ * ‖v‖ := by rw [hsq]; ring

omit [CompleteSpace V] [CompleteSpace H] in
/-- **Infinite-dimensional 2D convection limit passage in `L²(0, T; V)`
(Temam Ch. III, Lemma 3.2):**
NO `ContinuousOn` and NO pointwise-in-time test bound! From uniform `L²(0, T; V)` bounds,
the 2D Ladyzhenskaya inequality, and strong `L²(0, T; H)` convergence `∫₀ᵀ ‖ι (u_n - u)‖² → 0`,
proves `∫₀ᵀ b(u_n s, u_n s, v) φ s ds → ∫₀ᵀ b(u s, u s, v) φ s ds`.
Adapted from [temam1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite temam1997 "Chapter III, Lemma 3.2" (relation := adapted)]
theorem ns_convection_limit_L2 (B : NavierStokesConvection V) (ι : V →L[ℝ] H)
    {T M C_L : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) (hCL : 0 ≤ C_L)
    (hLady : ∀ u v w : V,
      |B.form u v w| ≤ C_L * Real.sqrt (‖ι u‖ * ‖u‖) * ‖v‖ * Real.sqrt (‖ι w‖ * ‖w‖))
    {u : ℕ → Lp V 2 (volume.restrict (Icc (0 : ℝ) T))}
    {uLim : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))}
    (hV_un : ∀ n, ‖u n‖ ≤ M)
    (hV_lim : ‖uLim‖ ≤ M)
    (hstrong : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..T, ‖ι (u n s - uLim s)‖ ^ 2) atTop (𝓝 0))
    (v : V) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 T)) :
    Tendsto (fun n ↦ ∫ s in (0 : ℝ)..T, B.form (u n s) (u n s) v * φ s) atTop
      (𝓝 (∫ s in (0 : ℝ)..T, B.form (uLim s) (uLim s) v * φ s)) := by
  let μT : Measure ℝ := volume.restrict (Icc 0 T)
  obtain ⟨Bφ, hBφ_nn, hBφ⟩ := cont_bound_Icc hφ
  have hB_int : ∀ (z : Lp V 2 μT),
      Integrable (fun s ↦ B.form (z s) (z s) v * φ s) μT := fun z ↦ by
    have hzm := (Lp.memLp z).aestronglyMeasurable
    have hB_m : AEStronglyMeasurable (fun s ↦ B.form (z s) (z s) v) μT :=
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
          ((B.form.continuous.comp_aestronglyMeasurable hzm).prodMk hzm)).prodMk
          aestronglyMeasurable_const))
    refine ((lp_sq_int z).const_mul (C_L * ‖ι‖ * ‖v‖ * Bφ)).mono'
      (hB_m.mul (hφ.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hb := ladyzhenskaya_self_bound B ι hLady (z s) v
    have hιz : ‖ι (z s)‖ ≤ ‖ι‖ * ‖z s‖ := ι.le_opNorm _
    calc |B.form (z s) (z s) v| * |φ s|
        ≤ (C_L * (‖ι‖ * ‖z s‖) * ‖z s‖ * ‖v‖) * Bφ :=
          mul_le_mul (hb.trans (by
            have h1 := mul_le_mul_of_nonneg_left hιz hCL
            have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (z s))
            exact mul_le_mul_of_nonneg_right h2 (norm_nonneg v)))
            (hBφ s hs) (abs_nonneg _) (by positivity)
      _ = C_L * ‖ι‖ * ‖v‖ * Bφ * ‖z s‖ ^ 2 := by ring
  have hcross : ∀ (a b : Lp V 2 μT),
      ∫ s in (0 : ℝ)..T,
        Real.sqrt (‖ι (a s)‖ * ‖a s‖) * Real.sqrt (‖ι (b s)‖ * ‖b s‖) ≤
      Real.sqrt (Real.sqrt (∫ s in (0 : ℝ)..T, ‖ι (a s)‖ ^ 2) * ‖a‖) *
        Real.sqrt (Real.sqrt (∫ s in (0 : ℝ)..T, ‖ι (b s)‖ ^ 2) * ‖b‖) := fun a b ↦ by
    have hsq_int : ∀ z : Lp V 2 μT,
        IntegrableOn (fun s ↦ ‖ι (z s)‖ * ‖z s‖) (Icc 0 T) volume := fun z ↦
      ((lp_sq_int z).const_mul ‖ι‖).mono'
        ((ι.continuous.comp_aestronglyMeasurable (Lp.memLp z).aestronglyMeasurable).norm.mul
          (Lp.memLp z).aestronglyMeasurable.norm)
        (Eventually.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          calc ‖ι (z s)‖ * ‖z s‖ ≤ (‖ι‖ * ‖z s‖) * ‖z s‖ :=
                mul_le_mul_of_nonneg_right (ι.le_opNorm _) (norm_nonneg _)
            _ = ‖ι‖ * ‖z s‖ ^ 2 := by ring)
    have hι_sq_int : ∀ z : Lp V 2 μT,
        IntegrableOn (fun s ↦ ‖ι (z s)‖ ^ 2) (Icc 0 T) volume := fun z ↦
      ((lp_sq_int z).const_mul (‖ι‖ ^ 2)).mono'
        ((ι.continuous.comp_aestronglyMeasurable (Lp.memLp z).aestronglyMeasurable).norm.pow 2)
        (Eventually.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (ι.le_opNorm _) 2)
    have h1 := lp_cs_interval hT
      (f := fun s ↦ Real.sqrt (‖ι (a s)‖ * ‖a s‖))
      (g := fun s ↦ Real.sqrt (‖ι (b s)‖ * ‖b s‖))
      (Real.continuous_sqrt.comp_aestronglyMeasurable
        ((ι.continuous.comp_aestronglyMeasurable (Lp.memLp a).aestronglyMeasurable).norm.mul
          (Lp.memLp a).aestronglyMeasurable.norm))
      (Real.continuous_sqrt.comp_aestronglyMeasurable
        ((ι.continuous.comp_aestronglyMeasurable (Lp.memLp b).aestronglyMeasurable).norm.mul
          (Lp.memLp b).aestronglyMeasurable.norm))
      ((hsq_int a).congr_fun (fun s _ ↦ (Real.sq_sqrt (by positivity)).symm) measurableSet_Icc)
      ((hsq_int b).congr_fun (fun s _ ↦ (Real.sq_sqrt (by positivity)).symm) measurableSet_Icc)
    have heq_abs : (fun s ↦ |Real.sqrt (‖ι (a s)‖ * ‖a s‖) * Real.sqrt (‖ι (b s)‖ * ‖b s‖)|) =
        fun s ↦ Real.sqrt (‖ι (a s)‖ * ‖a s‖) * Real.sqrt (‖ι (b s)‖ * ‖b s‖) := by
      ext s; exact abs_of_nonneg (by positivity)
    rw [heq_abs] at h1
    have hsq_eq : ∀ z : Lp V 2 μT,
        (fun s ↦ Real.sqrt (‖ι (z s)‖ * ‖z s‖) ^ 2) = fun s ↦ ‖ι (z s)‖ * ‖z s‖ :=
      fun z ↦ by ext s; exact Real.sq_sqrt (by positivity)
    rw [hsq_eq a, hsq_eq b] at h1
    have hcs_z : ∀ z : Lp V 2 μT,
        ∫ s in (0 : ℝ)..T, ‖ι (z s)‖ * ‖z s‖ ≤
          Real.sqrt (∫ s in (0 : ℝ)..T, ‖ι (z s)‖ ^ 2) * ‖z‖ := fun z ↦ by
      have hc := lp_cs_interval hT
        (ι.continuous.comp_aestronglyMeasurable (Lp.memLp z).aestronglyMeasurable).norm
        (Lp.memLp z).aestronglyMeasurable.norm (hι_sq_int z) (lp_sq_int z)
      have ha : (fun s ↦ |‖ι (z s)‖ * ‖z s‖|) = fun s ↦ ‖ι (z s)‖ * ‖z s‖ := by
        ext s; exact abs_of_nonneg (by positivity)
      rw [ha, ← lp_norm_sq_eq_interval hT z, Real.sqrt_sq (norm_nonneg z)] at hc
      exact hc
    exact h1.trans (mul_le_mul (Real.sqrt_le_sqrt (hcs_z a)) (Real.sqrt_le_sqrt (hcs_z b))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  let Kconst : ℝ := 2 * C_L * ‖v‖ * Bφ * Real.sqrt (2 * ‖ι‖ * M ^ 3)
  have hbd : ∀ n,
      |(∫ s in (0 : ℝ)..T, B.form (u n s) (u n s) v * φ s) -
        (∫ s in (0 : ℝ)..T, B.form (uLim s) (uLim s) v * φ s)| ≤
        Kconst * (∫ s in (0 : ℝ)..T, ‖ι (u n s - uLim s)‖ ^ 2) ^ (1 / 4 : ℝ) := fun n ↦ by
    have hiu : IntervalIntegrable (fun s ↦ B.form (u n s) (u n s) v * φ s) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      exact IntegrableOn.mono_set (hB_int (u n)) Ioc_subset_Icc_self
    have hil : IntervalIntegrable (fun s ↦ B.form (uLim s) (uLim s) v * φ s) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      exact IntegrableOn.mono_set (hB_int uLim) Ioc_subset_Icc_self
    rw [← intervalIntegral.integral_sub hiu hil]
    have hpt : ∀ s ∈ Icc (0 : ℝ) T,
        |B.form (u n s) (u n s) v * φ s - B.form (uLim s) (uLim s) v * φ s| ≤
          C_L * ‖v‖ * Bφ *
            (Real.sqrt (‖ι (u n s - uLim s)‖ * ‖u n s - uLim s‖) *
               Real.sqrt (‖ι (u n s)‖ * ‖u n s‖) +
             Real.sqrt (‖ι (u n s - uLim s)‖ * ‖u n s - uLim s‖) *
               Real.sqrt (‖ι (uLim s)‖ * ‖uLim s‖)) := fun s hs ↦ by
      rw [← sub_mul, abs_mul]
      have hdiff : B.form (u n s) (u n s) v - B.form (uLim s) (uLim s) v =
          -B.form (u n s - uLim s) v (u n s) - B.form (uLim s) v (u n s - uLim s) := by
        have h1 := B.skew (u n s) (u n s) v
        have h2 := B.skew (uLim s) (uLim s) v
        have h3 : B.form (u n s) v (u n s) - B.form (uLim s) v (u n s) =
            B.form (u n s - uLim s) v (u n s) := by rw [map_sub, sub_apply, sub_apply]
        have h4 : B.form (uLim s) v (u n s) - B.form (uLim s) v (uLim s) =
            B.form (uLim s) v (u n s - uLim s) := by rw [map_sub]
        linarith
      rw [hdiff]
      have htri : |-B.form (u n s - uLim s) v (u n s) - B.form (uLim s) v (u n s - uLim s)| ≤
          |B.form (u n s - uLim s) v (u n s)| + |B.form (uLim s) v (u n s - uLim s)| := by
        have := abs_sub (-B.form (u n s - uLim s) v (u n s)) (B.form (uLim s) v (u n s - uLim s))
        rwa [abs_neg] at this
      have hb1 := hLady (u n s - uLim s) v (u n s)
      have hb2 := hLady (uLim s) v (u n s - uLim s)
      exact (mul_le_mul (htri.trans (add_le_add hb1 hb2)) (hBφ s hs)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hcr_int : ∀ (a b : Lp V 2 μT),
        IntegrableOn (fun s ↦ Real.sqrt (‖ι (a s)‖ * ‖a s‖) *
          Real.sqrt (‖ι (b s)‖ * ‖b s‖)) (Icc 0 T) volume := fun a b ↦
      (((lp_sq_int a).add (lp_sq_int b)).const_mul (‖ι‖ / 2)).mono'
        ((Real.continuous_sqrt.comp_aestronglyMeasurable
          ((ι.continuous.comp_aestronglyMeasurable (Lp.memLp a).aestronglyMeasurable).norm.mul
            (Lp.memLp a).aestronglyMeasurable.norm)).mul
          (Real.continuous_sqrt.comp_aestronglyMeasurable
            ((ι.continuous.comp_aestronglyMeasurable (Lp.memLp b).aestronglyMeasurable).norm.mul
              (Lp.memLp b).aestronglyMeasurable.norm)))
        (Eventually.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          dsimp only [Pi.add_apply]
          have ha_le : ‖ι (a s)‖ * ‖a s‖ ≤ ‖ι‖ * ‖a s‖ ^ 2 := by
            calc ‖ι (a s)‖ * ‖a s‖ ≤ (‖ι‖ * ‖a s‖) * ‖a s‖ :=
                  mul_le_mul_of_nonneg_right (ι.le_opNorm _) (norm_nonneg _)
              _ = ‖ι‖ * ‖a s‖ ^ 2 := by ring
          have hb_le : ‖ι (b s)‖ * ‖b s‖ ≤ ‖ι‖ * ‖b s‖ ^ 2 := by
            calc ‖ι (b s)‖ * ‖b s‖ ≤ (‖ι‖ * ‖b s‖) * ‖b s‖ :=
                  mul_le_mul_of_nonneg_right (ι.le_opNorm _) (norm_nonneg _)
              _ = ‖ι‖ * ‖b s‖ ^ 2 := by ring
          nlinarith [sq_nonneg (Real.sqrt (‖ι (a s)‖ * ‖a s‖) - Real.sqrt (‖ι (b s)‖ * ‖b s‖)),
            Real.sq_sqrt (mul_nonneg (norm_nonneg (ι (a s))) (norm_nonneg (a s))),
            Real.sq_sqrt (mul_nonneg (norm_nonneg (ι (b s))) (norm_nonneg (b s)))])
    have hi_r : IntervalIntegrable (fun s ↦ C_L * ‖v‖ * Bφ *
        (Real.sqrt (‖ι ((u n - uLim) s)‖ * ‖(u n - uLim) s‖) *
           Real.sqrt (‖ι (u n s)‖ * ‖u n s‖) +
         Real.sqrt (‖ι ((u n - uLim) s)‖ * ‖(u n - uLim) s‖) *
           Real.sqrt (‖ι (uLim s)‖ * ‖uLim s‖))) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      exact IntegrableOn.mono_set
        (((hcr_int (u n - uLim) (u n)).add (hcr_int (u n - uLim) uLim)).const_mul _)
        Ioc_subset_Icc_self
    have hmono : |∫ s in (0 : ℝ)..T, (B.form (u n s) (u n s) v * φ s -
          B.form (uLim s) (uLim s) v * φ s)| ≤
        C_L * ‖v‖ * Bφ *
          ((∫ s in (0 : ℝ)..T, Real.sqrt (‖ι ((u n - uLim) s)‖ * ‖(u n - uLim) s‖) *
              Real.sqrt (‖ι (u n s)‖ * ‖u n s‖)) +
           (∫ s in (0 : ℝ)..T, Real.sqrt (‖ι ((u n - uLim) s)‖ * ‖(u n - uLim) s‖) *
              Real.sqrt (‖ι (uLim s)‖ * ‖uLim s‖))) := by
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hT
        (f := fun s ↦ B.form (u n s) (u n s) v * φ s - B.form (uLim s) (uLim s) v * φ s)
      have h2 : ∫ s in (0 : ℝ)..T,
          |B.form (u n s) (u n s) v * φ s - B.form (uLim s) (uLim s) v * φ s| ≤
        ∫ s in (0 : ℝ)..T, C_L * ‖v‖ * Bφ *
          (Real.sqrt (‖ι ((u n - uLim) s)‖ * ‖(u n - uLim) s‖) *
             Real.sqrt (‖ι (u n s)‖ * ‖u n s‖) +
           Real.sqrt (‖ι ((u n - uLim) s)‖ * ‖(u n - uLim) s‖) *
             Real.sqrt (‖ι (uLim s)‖ * ‖uLim s‖)) := by
        rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
        refine integral_mono_ae
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp (hiu.sub hil).abs)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hi_r) ?_
        have hsub_ioc : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), (u n - uLim) s = u n s - uLim s :=
          ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (Lp.coeFn_sub (u n) uLim)
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hsub_ioc] with s hs hsub
        rw [hsub]
        exact hpt s (Ioc_subset_Icc_self hs)
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
            (IntegrableOn.mono_set (hcr_int (u n - uLim) (u n)) Ioc_subset_Icc_self))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
            (IntegrableOn.mono_set (hcr_int (u n - uLim) uLim) Ioc_subset_Icc_self))] at h2
      exact h1.trans h2
    have hι_norm_le : ∀ z : Lp V 2 μT, ‖z‖ ≤ M →
        Real.sqrt (∫ s in (0 : ℝ)..T, ‖ι (z s)‖ ^ 2) * ‖z‖ ≤ ‖ι‖ * M ^ 2 := fun z hz ↦ by
      have h1 : ∫ s in (0 : ℝ)..T, ‖ι (z s)‖ ^ 2 ≤ ‖ι‖ ^ 2 * ‖z‖ ^ 2 := by
        rw [lp_norm_sq_eq_interval hT z, ← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        refine integral_mono_ae ?_ ((lp_sq_int z).const_mul (‖ι‖ ^ 2))
          (Eventually.of_forall fun s ↦ by
            dsimp only; rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ι.le_opNorm _) 2)
        exact ((lp_sq_int z).const_mul (‖ι‖ ^ 2)).mono'
          ((ι.continuous.comp_aestronglyMeasurable (Lp.memLp z).aestronglyMeasurable).norm.pow 2)
          (Eventually.of_forall fun s ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (ι.le_opNorm _) 2)
      calc Real.sqrt (∫ s in (0 : ℝ)..T, ‖ι (z s)‖ ^ 2) * ‖z‖
          ≤ Real.sqrt (‖ι‖ ^ 2 * ‖z‖ ^ 2) * ‖z‖ :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h1) (norm_nonneg z)
        _ = ‖ι‖ * ‖z‖ ^ 2 := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
              Real.sqrt_sq (norm_nonneg _)]; ring
        _ ≤ ‖ι‖ * M ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hz 2) (norm_nonneg _)
    have hdiff_norm : ‖u n - uLim‖ ≤ 2 * M :=
      (norm_sub_le _ _).trans (by linarith [hV_un n, hV_lim])
    have hι_eq : ∫ s in (0 : ℝ)..T, ‖ι ((u n - uLim) s)‖ ^ 2 =
        ∫ s in (0 : ℝ)..T, ‖ι (u n s - uLim s)‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (u n) uLim] with s hs; rw [hs, Pi.sub_apply]
    set S_n : ℝ := ∫ s in (0 : ℝ)..T, ‖ι (u n s - uLim s)‖ ^ 2
    have hSn_nn : 0 ≤ S_n := intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
    have hpow_eq : Real.sqrt (Real.sqrt S_n) = S_n ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hSn_nn]; norm_num
    have hterm : ∀ z : Lp V 2 μT, ‖z‖ ≤ M →
        ∫ s in (0 : ℝ)..T, Real.sqrt (‖ι ((u n - uLim) s)‖ * ‖(u n - uLim) s‖) *
          Real.sqrt (‖ι (z s)‖ * ‖z s‖) ≤
        Real.sqrt (2 * ‖ι‖ * M ^ 3) * S_n ^ (1 / 4 : ℝ) := fun z hz ↦ by
      have hc := hcross (u n - uLim) z
      rw [hι_eq] at hc
      have ha : Real.sqrt (Real.sqrt S_n * ‖u n - uLim‖) ≤
          Real.sqrt (2 * M) * S_n ^ (1 / 4 : ℝ) := by
        calc Real.sqrt (Real.sqrt S_n * ‖u n - uLim‖)
            ≤ Real.sqrt (Real.sqrt S_n * (2 * M)) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdiff_norm (Real.sqrt_nonneg _))
          _ = Real.sqrt (2 * M) * Real.sqrt (Real.sqrt S_n) := by
              rw [mul_comm, Real.sqrt_mul (by positivity)]
          _ = Real.sqrt (2 * M) * S_n ^ (1 / 4 : ℝ) := by rw [hpow_eq]
      have hb : Real.sqrt (Real.sqrt (∫ s in (0 : ℝ)..T, ‖ι (z s)‖ ^ 2) * ‖z‖) ≤
          Real.sqrt (‖ι‖ * M ^ 2) := Real.sqrt_le_sqrt (hι_norm_le z hz)
      exact hc.trans <|
        (mul_le_mul ha hb (Real.sqrt_nonneg _) (by positivity)).trans_eq (by
          calc Real.sqrt (2 * M) * S_n ^ (1 / 4 : ℝ) * Real.sqrt (‖ι‖ * M ^ 2)
              = (Real.sqrt (2 * M) * Real.sqrt (‖ι‖ * M ^ 2)) * S_n ^ (1 / 4 : ℝ) := by ring
            _ = Real.sqrt (2 * ‖ι‖ * M ^ 3) * S_n ^ (1 / 4 : ℝ) := by
                rw [← Real.sqrt_mul (by positivity)]; congr 2; ring)
    have ht1 := hterm (u n) (hV_un n)
    have ht2 := hterm uLim hV_lim
    exact hmono.trans <|
      (mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (by positivity)).trans_eq
        (by dsimp only [Kconst]; ring)
  have hrhs_lim : Tendsto (fun n ↦
      Kconst * (∫ s in (0 : ℝ)..T, ‖ι (u n s - uLim s)‖ ^ 2) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n ↦ (∫ s in (0 : ℝ)..T, ‖ι (u n s - uLim s)‖ ^ 2) ^ (1 / 4 : ℝ))
        atTop (𝓝 0) := by
      have hc :=
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).continuousAt.tendsto.comp
        hstrong
      simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using hc
    simpa only [mul_zero] using hpow.const_mul Kconst
  have hsub0 : Tendsto (fun n ↦
      (∫ s in (0 : ℝ)..T, B.form (u n s) (u n s) v * φ s) -
        (∫ s in (0 : ℝ)..T, B.form (uLim s) (uLim s) v * φ s)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ by rw [Real.norm_eq_abs]; exact hbd n) hrhs_lim
  simpa only [sub_add_cancel, zero_add] using
    hsub0.add_const (∫ s in (0 : ℝ)..T, B.form (uLim s) (uLim s) v * φ s)

omit [CompleteSpace V] in
/-- **Weak lower semicontinuity of the `L²(0, T; V)` norm** on `Lp V 2 (volume.restrict (Icc 0 T))`:
if `u n ⇀ u` weakly in `L²(0, T; V)` and `∫₀ᵗ ‖u n‖² ≤ M`, then `∫₀ᵗ ‖u‖² ≤ M`. -/
lemma leray_energy_lsc_L2 {T t M : ℝ} (_hT : 0 ≤ T) (ht : t ∈ Icc (0 : ℝ) T)
    {u : ℕ → Lp V 2 (volume.restrict (Icc (0 : ℝ) T))}
    {uLim : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))}
    (hbd : ∀ n, ∫ s in (0 : ℝ)..t, ‖u n s‖ ^ 2 ≤ M)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp V 2 (volume.restrict (Icc (0 : ℝ) T))) (u n))
      atTop (𝓝 (toWeakSpace ℝ (Lp V 2 (volume.restrict (Icc (0 : ℝ) T))) uLim))) :
    ∫ s in (0 : ℝ)..t, ‖uLim s‖ ^ 2 ≤ M := by
  let μT : Measure ℝ := volume.restrict (Icc 0 T)
  have hmem_ind : MemLp ((Icc 0 t).indicator (fun s ↦ uLim s)) 2 μT :=
    (Lp.memLp uLim).indicator measurableSet_Icc
  let z_t : Lp V 2 μT := hmem_ind.toLp _
  have hinner_eq : ∀ z : Lp V 2 μT, ⟪z, z_t⟫_ℝ = ∫ s in (0 : ℝ)..t, ⟪z s, uLim s⟫_ℝ := fun z ↦ by
    rw [L2.inner_def, intervalIntegral.integral_of_le ht.1,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have h1 : ∫ s, ⟪z s, z_t s⟫_ℝ ∂μT =
        ∫ s, (Icc 0 t).indicator (fun r ↦ ⟪z r, uLim r⟫_ℝ) s ∂μT := by
      refine integral_congr_ae ?_
      filter_upwards [hmem_ind.coeFn_toLp] with s hs
      rw [hs]; by_cases h : s ∈ Icc 0 t <;> simp [h]
    rw [h1, integral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc_right ht.2)]
  have hweak_inner : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t, ⟪u n s, uLim s⟫_ℝ) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, ‖uLim s‖ ^ 2)) := by
    have h1 := ((WeakBilin.eval_continuous (topDualPairing ℝ (Lp V 2 μT)).flip
      (innerSL ℝ z_t)).tendsto _).comp hweak
    change Tendsto (fun n ↦ (innerSL ℝ z_t) (u n)) atTop (𝓝 ((innerSL ℝ z_t) uLim)) at h1
    have heq_fn : (fun n ↦ (innerSL ℝ z_t) (u n)) =
        fun n ↦ ∫ s in (0 : ℝ)..t, ⟪u n s, uLim s⟫_ℝ := by
      ext n; rw [innerSL_apply_apply, real_inner_comm, hinner_eq (u n)]
    have heq_lim : (innerSL ℝ z_t) uLim = ∫ s in (0 : ℝ)..t, ‖uLim s‖ ^ 2 := by
      rw [innerSL_apply_apply, real_inner_comm, hinner_eq uLim]
      exact intervalIntegral.integral_congr fun s _ ↦ real_inner_self_eq_norm_sq _
    simpa only [heq_fn, heq_lim] using h1
  have hstep : ∀ n, 2 * (∫ s in (0 : ℝ)..t, ⟪u n s, uLim s⟫_ℝ) -
      (∫ s in (0 : ℝ)..t, ‖uLim s‖ ^ 2) ≤ M := fun n ↦ by
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖u n s - uLim s‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
    have hi1 : IntervalIntegrable (fun s ↦ ‖u n s‖ ^ 2) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
      exact IntegrableOn.mono_set (lp_sq_int (u n))
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))
    have hi3 : IntervalIntegrable (fun s ↦ ‖uLim s‖ ^ 2) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
      exact IntegrableOn.mono_set (lp_sq_int uLim)
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))
    have hi2_cc : IntegrableOn (fun s ↦ ⟪u n s, uLim s⟫_ℝ) (Icc 0 T) volume :=
      (((lp_sq_int (u n)).add (lp_sq_int uLim)).const_mul (1 / 2)).mono'
        ((Lp.memLp (u n)).aestronglyMeasurable.inner (Lp.memLp uLim).aestronglyMeasurable)
        (Eventually.of_forall fun s ↦ by
          rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
          nlinarith [abs_real_inner_le_norm (u n s) (uLim s),
            sq_nonneg (‖u n s‖ - ‖uLim s‖)])
    have hi2 : IntervalIntegrable (fun s ↦ ⟪u n s, uLim s⟫_ℝ) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
      exact IntegrableOn.mono_set hi2_cc (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))
    have hpt : (fun s ↦ ‖u n s - uLim s‖ ^ 2) =
        fun s ↦ ‖u n s‖ ^ 2 - 2 * ⟪u n s, uLim s⟫_ℝ + ‖uLim s‖ ^ 2 := by
      ext s; exact norm_sub_sq_real _ _
    rw [hpt, intervalIntegral.integral_add (hi1.sub (hi2.const_mul 2)) hi3,
      intervalIntegral.integral_sub hi1 (hi2.const_mul 2),
      intervalIntegral.integral_const_mul] at hnn
    linarith [hbd n]
  have hlim : Tendsto (fun n ↦ 2 * (∫ s in (0 : ℝ)..t, ⟪u n s, uLim s⟫_ℝ) -
      (∫ s in (0 : ℝ)..t, ‖uLim s‖ ^ 2)) atTop (𝓝 (∫ s in (0 : ℝ)..t, ‖uLim s‖ ^ 2)) := by
    have := (hweak_inner.const_mul 2).sub_const (∫ s in (0 : ℝ)..t, ‖uLim s‖ ^ 2)
    simpa only [show 2 * (∫ s in (0 : ℝ)..t, ‖uLim s‖ ^ 2) - (∫ s in (0 : ℝ)..t, ‖uLim s‖ ^ 2) =
      ∫ s in (0 : ℝ)..t, ‖uLim s‖ ^ 2 by ring] using this
  exact le_of_tendsto hlim (Eventually.of_forall hstep)

omit [CompleteSpace V] in
/-- Weak lower semicontinuity of the `L²(0, T; V)` norm (continuous-curve specialization). -/
theorem leray_energy_lsc {T M : ℝ} (hT : 0 ≤ T)
    {u : ℕ → ℝ → V} {uLim : ℝ → V}
    (hu_c : ∀ n, ContinuousOn (u n) (Icc 0 T))
    (huLim_c : ContinuousOn uLim (Icc 0 T))
    (hbd : ∀ n, ∫ t in (0 : ℝ)..T, ‖u n t‖ ^ 2 ≤ M)
    (hweak : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ⟪u n t, uLim t⟫_ℝ) atTop
      (𝓝 (∫ t in (0 : ℝ)..T, ‖uLim t‖ ^ 2))) :
    ∫ t in (0 : ℝ)..T, ‖uLim t‖ ^ 2 ≤ M := by
  have hstep : ∀ n, 2 * (∫ t in (0 : ℝ)..T, ⟪u n t, uLim t⟫_ℝ) -
      (∫ t in (0 : ℝ)..T, ‖uLim t‖ ^ 2) ≤ M := fun n ↦ by
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, ‖u n t - uLim t‖ ^ 2 :=
      intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
    have hi1 : IntervalIntegrable (fun t ↦ ‖u n t‖ ^ 2) volume 0 T :=
      (((hu_c n).norm.pow 2).mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable
    have hi2 : IntervalIntegrable (fun t ↦ ⟪u n t, uLim t⟫_ℝ) volume 0 T :=
      (((hu_c n).inner huLim_c).mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable
    have hi3 : IntervalIntegrable (fun t ↦ ‖uLim t‖ ^ 2) volume 0 T :=
      ((huLim_c.norm.pow 2).mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable
    have hpt : (fun t ↦ ‖u n t - uLim t‖ ^ 2) =
        fun t ↦ ‖u n t‖ ^ 2 - 2 * ⟪u n t, uLim t⟫_ℝ + ‖uLim t‖ ^ 2 := by
      ext t; exact norm_sub_sq_real _ _
    rw [hpt, intervalIntegral.integral_add (hi1.sub (hi2.const_mul 2)) hi3,
      intervalIntegral.integral_sub hi1 (hi2.const_mul 2),
      intervalIntegral.integral_const_mul] at hnn
    linarith [hbd n]
  have hlim : Tendsto (fun n ↦ 2 * (∫ t in (0 : ℝ)..T, ⟪u n t, uLim t⟫_ℝ) -
      (∫ t in (0 : ℝ)..T, ‖uLim t‖ ^ 2)) atTop (𝓝 (∫ t in (0 : ℝ)..T, ‖uLim t‖ ^ 2)) := by
    have := (hweak.const_mul 2).sub_const (∫ t in (0 : ℝ)..T, ‖uLim t‖ ^ 2)
    simpa only [show 2 * (∫ t in (0 : ℝ)..T, ‖uLim t‖ ^ 2) - (∫ t in (0 : ℝ)..T, ‖uLim t‖ ^ 2) =
      ∫ t in (0 : ℝ)..T, ‖uLim t‖ ^ 2 by ring] using this
  exact le_of_tendsto hlim (Eventually.of_forall hstep)

/-- Weak formulation predicate for a **genuine infinite-dimensional 2D Leray–Hopf weak solution**
`(u, u_tilde, g)` with `u ∈ L²(0, T; V)`, `u_tilde ∈ C_w([0, T]; H) ∩ L^∞(0, T; H)`,
`g ∈ L²(0, T; V*)` (identified with `Lp V 2 μT` via Riesz `toDual ℝ V`) representing the weak
time derivative `u' = f - ν A u - B(u, u)`. -/
structure Is2DLerayHopfWeakSol (E : EvolutionTriple V H) (B : NavierStokesConvection V)
    (ν T : ℝ) (u₀ : H)
    (f : Lp V 2 (volume.restrict (Icc (0 : ℝ) T)))
    (u : Lp V 2 (volume.restrict (Icc (0 : ℝ) T)))
    (u_tilde : ℝ → H)
    (g : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))) : Prop where
  /-- Weak continuity of the `H`-valued representative on `[0, T]`. -/
  weak_cont : ∀ h : H, ContinuousOn (fun t ↦ ⟪u_tilde t, h⟫_ℝ) (Icc 0 T)
  /-- Exact initial condition `u_tilde 0 = u₀` in `H`. -/
  init_eq : u_tilde 0 = u₀
  /-- Compatibility `u_tilde =ᵐ E.ι ∘ u` on `[0, T]`. -/
  ae_eq : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), u_tilde t = E.ι (u t)
  /-- Uniform `L^∞(0, T; H)` energy bound. -/
  linfty_H : ∀ t ∈ Icc (0 : ℝ) T,
    ‖u_tilde t‖ ^ 2 ≤ ‖u₀‖ ^ 2 + ν⁻¹ * ∫ s in (0 : ℝ)..T, ‖f s‖ ^ 2
  /-- Weak evolutionary 2D Navier–Stokes equation for all `v ∈ V` and `φ ∈ C¹([0, T])`, `φ(T)=0`. -/
  weak_eq : ∀ (v : V) (φ : ℝ → ℝ),
    ContinuousOn φ (Icc 0 T) →
    (∀ s ∈ Icc 0 T, HasDerivAt φ (deriv φ s) s) →
    ContinuousOn (deriv φ) (Icc 0 T) →
    φ T = 0 →
    -(∫ s in (0 : ℝ)..T, ⟪E.ι (u s), E.ι v⟫_ℝ * deriv φ s) +
      ν * (∫ s in (0 : ℝ)..T, ⟪u s, v⟫_ℝ * φ s) +
      (∫ s in (0 : ℝ)..T, B.form (u s) (u s) v * φ s) =
      φ 0 * ⟪u₀, E.ι v⟫_ℝ + ∫ s in (0 : ℝ)..T, ⟪f s, v⟫_ℝ * φ s
  /-- Identification of the `L²(0, T; V*)` weak time derivative `g = f - ν A u - B(u, u)`. -/
  time_deriv_eq : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)), ∀ v : V,
    ⟪g s, v⟫_ℝ = ⟪f s, v⟫_ℝ - ν * ⟪u s, v⟫_ℝ - B.form (u s) (u s) v
  /-- Sharp Leray–Hopf energy inequality on `[0, t]` for every `t ∈ [0, T]`. -/
  energy_ineq : ∀ t ∈ Icc (0 : ℝ) T,
    (1 / 2 : ℝ) * ‖u_tilde t‖ ^ 2 + ν * (∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) ≤
      (1 / 2 : ℝ) * ‖u₀‖ ^ 2 + ∫ s in (0 : ℝ)..t, ⟪f s, u s⟫_ℝ

/-- **Constructive `L²(0, T; V*)` weak time derivative for a 2D Navier–Stokes field**:
given `u ∈ L²(0, T; V)` with `‖E.ι (u s)‖ ≤ √E_T` a.e. and the 2D Ladyzhenskaya estimate,
constructs `g ∈ L²(0, T; V)` representing `f - ν A u - B(u, u)`. -/
lemma exists_ns_weak_time_deriv (E : EvolutionTriple V H) (B : NavierStokesConvection V)
    {ν T C_L E_T : ℝ} (hT : 0 ≤ T) (hCL : 0 ≤ C_L) (_hET : 0 ≤ E_T)
    (hLady : ∀ u v w : V,
      |B.form u v w| ≤ C_L * Real.sqrt (‖E.ι u‖ * ‖u‖) * ‖v‖ * Real.sqrt (‖E.ι w‖ * ‖w‖))
    (f u : Lp V 2 (volume.restrict (Icc (0 : ℝ) T)))
    (hH_ae : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)), ‖E.ι (u s)‖ ≤ Real.sqrt E_T) :
    ∃ g : Lp V 2 (volume.restrict (Icc (0 : ℝ) T)),
      ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)), ∀ v : V,
        ⟪g s, v⟫_ℝ = ⟪f s, v⟫_ℝ - ν * ⟪u s, v⟫_ℝ - B.form (u s) (u s) v := by
  let μT : Measure ℝ := volume.restrict (Icc 0 T)
  let _ := hT
  let bDual : V → V := fun x ↦ (InnerProductSpace.toDual ℝ V).symm (B.form x x)
  have hb_cont : Continuous bDual := by
    refine (InnerProductSpace.toDual ℝ V).symm.continuous.comp ?_
    exact isBoundedBilinearMap_apply.continuous.comp (B.form.continuous.prodMk continuous_id)
  have hb_norm : ∀ x : V, ‖bDual x‖ ≤ C_L * ‖E.ι x‖ * ‖x‖ := fun x ↦ by
    change ‖(InnerProductSpace.toDual ℝ V).symm (B.form x x)‖ ≤ _
    rw [(InnerProductSpace.toDual ℝ V).symm.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
      ladyzhenskaya_self_bound B E.ι hLady x v
  have hb_mem : MemLp (fun s ↦ bDual (u s)) 2 μT := by
    refine ((Lp.memLp u).norm.const_mul (C_L * Real.sqrt E_T)).mono'
      (hb_cont.comp_aestronglyMeasurable (Lp.memLp u).aestronglyMeasurable) ?_
    filter_upwards [hH_ae] with s hs
    exact (hb_norm (u s)).trans <| by
      have := mul_le_mul_of_nonneg_left hs hCL
      exact mul_le_mul_of_nonneg_right this (norm_nonneg (u s))
  let g : Lp V 2 μT := f - ν • u - hb_mem.toLp (fun s ↦ bDual (u s))
  refine ⟨g, ?_⟩
  filter_upwards [Lp.coeFn_sub (f - ν • u) (hb_mem.toLp _),
    Lp.coeFn_sub f (ν • u), Lp.coeFn_smul ν u, hb_mem.coeFn_toLp] with s h1 h2 h3 h4 v
  have hgs : g s = f s - ν • u s - bDual (u s) := by
    change (f - ν • u - hb_mem.toLp _) s = _
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4]
  rw [hgs, inner_sub_left, inner_sub_left, real_inner_smul_left]
  have hb_eq : ⟪bDual (u s), v⟫_ℝ = B.form (u s) (u s) v := by
    change ⟪(InnerProductSpace.toDual ℝ V).symm (B.form (u s) (u s)), v⟫_ℝ = _
    rw [← InnerProductSpace.toDual_apply_apply]
    exact congrArg (fun ℓ : StrongDual ℝ V ↦ ℓ v)
      ((InnerProductSpace.toDual ℝ V).apply_symm_apply _)
  rw [hb_eq]

/-- Helper: finite-dimensional Galerkin basis & projected operators on `W ≤ V`. -/
private lemma galerkin_ns_basis_pack (E : EvolutionTriple V H) (B : NavierStokesConvection V)
    (W : Submodule ℝ V) (Hm : Submodule ℝ H) (hHm : Hm = Submodule.map E.ι.toLinearMap W)
    [FiniteDimensional ℝ Hm] [CompleteSpace Hm] :
    ∃ (r : ℕ) (synth : EuclideanSpace ℝ (Fin r) →L[ℝ] V)
      (Am : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r))
      (Bm : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r))
      (adj : V →L[ℝ] EuclideanSpace ℝ (Fin r))
      (c₀ : H → EuclideanSpace ℝ (Fin r)),
      (∀ c d, ⟪E.ι (synth c), E.ι (synth d)⟫_ℝ = ⟪c, d⟫_ℝ) ∧
      (∀ c, ‖E.ι (synth c)‖ = ‖c‖) ∧
      (∀ c d, ⟪Am c, d⟫_ℝ = ⟪synth c, synth d⟫_ℝ) ∧
      (∀ c d e, ⟪Bm c d, e⟫_ℝ = B.form (synth c) (synth d) (synth e)) ∧
      (∀ y d, ⟪adj y, d⟫_ℝ = ⟪y, synth d⟫_ℝ) ∧
      (∀ v_t ∈ W, ∃ d, synth d = v_t) ∧
      (∀ u₀ : H, E.ι (synth (c₀ u₀)) = Hm.starProjection u₀) ∧
      (∀ u₀ : H, ‖c₀ u₀‖ ≤ ‖u₀‖) := by
  set r := Module.finrank ℝ Hm
  let b : OrthonormalBasis (Fin r) ℝ Hm := stdOrthonormalBasis ℝ Hm
  have hmem : ∀ j : Fin r, (b j : H) ∈ Submodule.map E.ι.toLinearMap W := fun j ↦
    hHm ▸ (b j).2
  let v : Fin r → V := fun j ↦ Classical.choose (hmem j)
  have hv_mem : ∀ j : Fin r, v j ∈ W := fun j ↦ (Classical.choose_spec (hmem j)).1
  have hιv : ∀ j : Fin r, E.ι (v j) = (b j : H) := fun j ↦ (Classical.choose_spec (hmem j)).2
  have hιv_orth : Orthonormal ℝ (fun j ↦ E.ι (v j)) :=
    orthonormal_iff_ite.mpr fun i j ↦ by
      simp_rw [hιv]; exact orthonormal_iff_ite.mp b.orthonormal i j
  let synth : EuclideanSpace ℝ (Fin r) →L[ℝ] V :=
    ∑ j : Fin r, (EuclideanSpace.proj j).smulRight (v j)
  have hsynth_apply : ∀ c : EuclideanSpace ℝ (Fin r), synth c = ∑ j : Fin r, c.ofLp j • v j :=
    fun c ↦ by simp [synth, ContinuousLinearMap.smulRight_apply]
  have hsynth_inner : ∀ c d : EuclideanSpace ℝ (Fin r),
      ⟪E.ι (synth c), E.ι (synth d)⟫_ℝ = ⟪c, d⟫_ℝ := fun c d ↦ by
    rw [hsynth_apply, hsynth_apply, map_sum, map_sum, sum_inner]
    simp_rw [inner_sum, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [hιv_orth.1 i]; ring
    · intro l _ hli
      simp [(orthonormal_iff_ite.mp hιv_orth i l).trans (ite_eq_right hli.symm)]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hsynth_ι_isom : ∀ c : EuclideanSpace ℝ (Fin r), ‖E.ι (synth c)‖ = ‖c‖ := fun c ↦ by
    have hsq : ‖E.ι (synth c)‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hsynth_inner]
    nlinarith [norm_nonneg (E.ι (synth c)), norm_nonneg c]
  let Am : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun c ↦ WithLp.toLp 2 fun i : Fin r ↦ ⟪synth c, v i⟫_ℝ
        map_add' := fun _ _ ↦ by ext i; simp [map_add, inner_add_left]
        map_smul' := fun _ _ ↦ by ext i; simp [map_smul, real_inner_smul_left] }
  have hAm_inner : ∀ c d, ⟪Am c, d⟫_ℝ = ⟪synth c, synth d⟫_ℝ := fun c d ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hsynth_apply d, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by
      simp only [Am, star_trivial, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, WithLp.ofLp_toLp, real_inner_smul_right]
  let Bm : EuclideanSpace ℝ (Fin r) →L[ℝ]
      EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun c ↦ LinearMap.toContinuousLinearMap
          { toFun := fun d ↦ WithLp.toLp 2 fun i : Fin r ↦ B.form (synth c) (synth d) (v i)
            map_add' := fun _ _ ↦ by ext i; simp [map_add]
            map_smul' := fun _ _ ↦ by ext i; simp [map_smul] }
        map_add' := fun _ _ ↦ by ext d i; simp [map_add]
        map_smul' := fun _ _ ↦ by ext d i; simp [map_smul] }
  have hBm_inner : ∀ c d e, ⟪Bm c d, e⟫_ℝ = B.form (synth c) (synth d) (synth e) := fun c d e ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hsynth_apply e, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by
      simp only [Bm, star_trivial, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, WithLp.ofLp_toLp, map_smul, smul_eq_mul]
  let adj : V →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    LinearMap.mkContinuous
      { toFun := fun y ↦ WithLp.toLp 2 fun i : Fin r ↦ ⟪y, v i⟫_ℝ
        map_add' := fun _ _ ↦ by ext i; simp [inner_add_left]
        map_smul' := fun _ _ ↦ by ext i; simp [real_inner_smul_left] }
      (Real.sqrt (∑ i : Fin r, ‖v i‖ ^ 2)) fun y ↦ by
        have hsq : ‖(WithLp.toLp 2 fun i : Fin r ↦ ⟪y, v i⟫_ℝ : EuclideanSpace ℝ (Fin r))‖ ^ 2 ≤
            (∑ i : Fin r, ‖v i‖ ^ 2) * ‖y‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
          have h := abs_real_inner_le_norm y (v i)
          have h2 : |⟪y, v i⟫_ℝ| ^ 2 ≤ (‖y‖ * ‖v i‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h 2
          rw [sq_abs] at h2
          linarith [show (‖y‖ * ‖v i‖) ^ 2 = ‖v i‖ ^ 2 * ‖y‖ ^ 2 by ring]
        have hrhs : (Real.sqrt (∑ i : Fin r, ‖v i‖ ^ 2) * ‖y‖) ^ 2 =
            (∑ i : Fin r, ‖v i‖ ^ 2) * ‖y‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        change ‖(WithLp.toLp 2 fun i : Fin r ↦ ⟪y, v i⟫_ℝ : EuclideanSpace ℝ (Fin r))‖ ≤ _
        nlinarith [norm_nonneg (WithLp.toLp 2 fun i : Fin r ↦ ⟪y, v i⟫_ℝ :
            EuclideanSpace ℝ (Fin r)),
          mul_nonneg (Real.sqrt_nonneg (∑ i : Fin r, ‖v i‖ ^ 2)) (norm_nonneg y)]
  have hadj_inner : ∀ y d, ⟪adj y, d⟫_ℝ = ⟪y, synth d⟫_ℝ := fun y d ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hsynth_apply d, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by
      simp only [adj, LinearMap.mkContinuous_apply, star_trivial, LinearMap.coe_mk,
        AddHom.coe_mk, WithLp.ofLp_toLp, real_inner_smul_right]
  have hd_of_mem : ∀ v_t ∈ W, ∃ d : EuclideanSpace ℝ (Fin r), synth d = v_t := fun v_t hv_t ↦ by
    have hmemH : E.ι v_t ∈ Hm := hHm.symm ▸ ⟨v_t, hv_t, rfl⟩
    refine ⟨b.repr ⟨E.ι v_t, hmemH⟩, E.ι_injective ?_⟩
    rw [hsynth_apply, map_sum]
    calc ∑ i : Fin r, E.ι ((b.repr ⟨E.ι v_t, hmemH⟩).ofLp i • v i)
        = ∑ i : Fin r, (b.repr ⟨E.ι v_t, hmemH⟩ i) • (b i : H) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hιv i]
      _ = E.ι v_t := by
          have := b.sum_repr' ⟨E.ι v_t, hmemH⟩
          simpa [b.repr_apply_apply] using congrArg Subtype.val this
  let c₀ : H → EuclideanSpace ℝ (Fin r) := fun u₀ ↦ WithLp.toLp 2 fun i : Fin r ↦ ⟪E.ι (v i), u₀⟫_ℝ
  have hιc₀ : ∀ u₀ : H, E.ι (synth (c₀ u₀)) = Hm.starProjection u₀ := fun u₀ ↦ by
    have hrepr := (b.sum_repr' (Hm.orthogonalProjectionOnto u₀)).symm
    calc E.ι (synth (c₀ u₀))
        = ∑ i : Fin r, ⟪E.ι (v i), u₀⟫_ℝ • (b i : H) := by
            rw [hsynth_apply, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, hιv]; simp [c₀, hιv]
      _ = ∑ i : Fin r, ⟪b i, Hm.orthogonalProjectionOnto u₀⟫_ℝ • (b i : H) :=
            Finset.sum_congr rfl fun i _ ↦ by
              have horth : ⟪(b i : H), u₀ - Hm.starProjection u₀⟫_ℝ = 0 :=
                Submodule.inner_right_of_mem_orthogonal (b i).2
                  (Hm.sub_starProjection_mem_orthogonal u₀)
              rw [inner_sub_right, sub_eq_zero] at horth
              exact congrArg (· • (b i : H)) (by rw [hιv i, horth]; rfl)
      _ = (Hm.orthogonalProjectionOnto u₀ : H) := by
          have hcoe : (Hm.orthogonalProjectionOnto u₀ : H) =
              ∑ i : Fin r, ⟪b i, Hm.orthogonalProjectionOnto u₀⟫_ℝ • (b i : H) := by
            simpa [Submodule.coe_sum, b.repr_apply_apply] using congrArg Subtype.val hrepr
          exact hcoe.symm
  have hc₀_le : ∀ u₀ : H, ‖c₀ u₀‖ ≤ ‖u₀‖ := fun u₀ ↦ by
    rw [← hsynth_ι_isom (c₀ u₀), hιc₀ u₀]; exact Hm.norm_orthogonalProjectionOnto_apply_le u₀
  exact ⟨r, synth, Am, Bm, adj, c₀, hsynth_inner, hsynth_ι_isom, hAm_inner, hBm_inner,
    hadj_inner, hd_of_mem, hιc₀, hc₀_le⟩

omit [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Helper: a priori energy bound `2 ∫₀ᵗ (⟪g, y⟫ - ν ⟪Am y, y⟫) ≤ ν⁻¹ ∫₀ᵀ ‖f‖²`. -/
private lemma galerkin_ns_energy_apriori_bound {r : ℕ}
    (synth : EuclideanSpace ℝ (Fin r) →L[ℝ] V)
    (Am : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r))
    (adj : V →L[ℝ] EuclideanSpace ℝ (Fin r))
    (hAm_inner : ∀ c d, ⟪Am c, d⟫_ℝ = ⟪synth c, synth d⟫_ℝ)
    (hadj_inner : ∀ y d, ⟪adj y, d⟫_ℝ = ⟪y, synth d⟫_ℝ)
    {ν T : ℝ} (hν : 0 < ν) (f : Lp V 2 (volume.restrict (Icc (0 : ℝ) T)))
    (y : ℝ → EuclideanSpace ℝ (Fin r)) (hy : ContinuousOn y (Icc 0 T))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    2 * ∫ s in (0 : ℝ)..t, (⟪adj (f s), y s⟫_ℝ - ν * ⟪Am (y s), y s⟫_ℝ) ≤
      ν⁻¹ * ∫ s in (0 : ℝ)..T, ‖f s‖ ^ 2 := by
  let gm : ℝ → EuclideanSpace ℝ (Fin r) := fun s ↦ adj (f s)
  have hgm_int : IntegrableOn gm (Icc 0 T) volume := adj.integrable_comp (lp_l1_of_l2 f)
  have hpt : ∀ s ∈ Icc (0 : ℝ) t,
      2 * (⟪gm s, y s⟫_ℝ - ν * ⟪Am (y s), y s⟫_ℝ) ≤ ν⁻¹ * ‖f s‖ ^ 2 := fun s _ ↦ by
    rw [hadj_inner, hAm_inner, real_inner_self_eq_norm_sq]
    have hcs : ⟪f s, synth (y s)⟫_ℝ ≤ ‖f s‖ * ‖synth (y s)‖ := real_inner_le_norm _ _
    have hsq : 0 ≤ (ν * ‖synth (y s)‖ - ‖f s‖) ^ 2 := sq_nonneg _
    have hmul : 2 * (‖f s‖ * ‖synth (y s)‖) * ν ≤ ν ^ 2 * ‖synth (y s)‖ ^ 2 + ‖f s‖ ^ 2 := by
      linarith
    have hdiv := (le_div_iff₀ hν).mpr hmul
    have hsplit : (ν ^ 2 * ‖synth (y s)‖ ^ 2 + ‖f s‖ ^ 2) / ν =
        ν * ‖synth (y s)‖ ^ 2 + ν⁻¹ * ‖f s‖ ^ 2 := by field_simp [hν.ne']
    linarith [mul_nonneg hν.le (sq_nonneg ‖synth (y s)‖)]
  obtain ⟨By, _, hBy⟩ := cont_bound_Icc hy.norm
  have h_l : IntervalIntegrable
      (fun s ↦ 2 * (⟪gm s, y s⟫_ℝ - ν * ⟪Am (y s), y s⟫_ℝ)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    refine (((IntegrableOn.mono_set hgm_int
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))).norm.const_mul
        (2 * By)).add (integrableOn_const (hs := measure_Ioc_lt_top.ne)
          (C := 2 * ν * ‖Am‖ * By ^ 2))).mono'
      (aestronglyMeasurable_const.mul
        (((hgm_int.aestronglyMeasurable.mono_set
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))).inner
            ((hy.mono (Ioc_subset_Icc_self.trans
              (Icc_subset_Icc le_rfl ht.2))).aestronglyMeasurable measurableSet_Ioc)).sub
          (aestronglyMeasurable_const.mul
            ((Am.continuous.comp_aestronglyMeasurable
              ((hy.mono (Ioc_subset_Icc_self.trans
                (Icc_subset_Icc le_rfl ht.2))).aestronglyMeasurable measurableSet_Ioc)).inner
              ((hy.mono (Ioc_subset_Icc_self.trans
                (Icc_subset_Icc le_rfl ht.2))).aestronglyMeasurable measurableSet_Ioc))))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsI : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hys : ‖y s‖ ≤ By := by simpa only [abs_of_nonneg (norm_nonneg _)] using hBy s hsI
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos (α := ℝ))]
    have h1 : |⟪gm s, y s⟫_ℝ| ≤ By * ‖gm s‖ :=
      (abs_real_inner_le_norm _ _).trans (by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hys (norm_nonneg _))
    have h2 : |ν * ⟪Am (y s), y s⟫_ℝ| ≤ ν * ‖Am‖ * By ^ 2 := by
      rw [abs_mul, abs_of_pos hν]
      have hAy : |⟪Am (y s), y s⟫_ℝ| ≤ ‖Am‖ * ‖y s‖ ^ 2 := by
        calc |⟪Am (y s), y s⟫_ℝ|
            ≤ ‖Am (y s)‖ * ‖y s‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖Am‖ * ‖y s‖) * ‖y s‖ :=
              mul_le_mul_of_nonneg_right (Am.le_opNorm _) (norm_nonneg _)
          _ = ‖Am‖ * ‖y s‖ ^ 2 := by ring
      calc ν * |⟪Am (y s), y s⟫_ℝ|
          ≤ ν * (‖Am‖ * ‖y s‖ ^ 2) := mul_le_mul_of_nonneg_left hAy hν.le
        _ ≤ ν * (‖Am‖ * By ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hys 2)
                (norm_nonneg _)) hν.le
        _ = ν * ‖Am‖ * By ^ 2 := by ring
    dsimp only [Pi.add_apply]
    linarith [abs_sub (⟪gm s, y s⟫_ℝ) (ν * ⟪Am (y s), y s⟫_ℝ)]
  have h_r : IntervalIntegrable (fun s ↦ ν⁻¹ * ‖f s‖ ^ 2) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    exact IntegrableOn.mono_set ((lp_sq_int f).const_mul ν⁻¹)
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))
  rw [← intervalIntegral.integral_const_mul]
  calc ∫ s in (0 : ℝ)..t, 2 * (⟪gm s, y s⟫_ℝ - ν * ⟪Am (y s), y s⟫_ℝ)
      ≤ ∫ s in (0 : ℝ)..t, ν⁻¹ * ‖f s‖ ^ 2 := intervalIntegral.integral_mono_on ht.1 h_l h_r hpt
    _ = ν⁻¹ * ∫ s in (0 : ℝ)..t, ‖f s‖ ^ 2 := intervalIntegral.integral_const_mul _ _
    _ ≤ ν⁻¹ * ∫ s in (0 : ℝ)..T, ‖f s‖ ^ 2 := mul_le_mul_of_nonneg_left (by
        have hi1 : IntervalIntegrable (fun s ↦ ‖f s‖ ^ 2) volume 0 t := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
          exact IntegrableOn.mono_set (lp_sq_int f)
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))
        have hi2 : IntervalIntegrable (fun s ↦ ‖f s‖ ^ 2) volume t T := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2]
          exact IntegrableOn.mono_set (lp_sq_int f)
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht.1 le_rfl))
        linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
          intervalIntegral.integral_nonneg (μ := volume) ht.2 (f := fun s ↦ ‖f s‖ ^ 2)
            fun _ _ ↦ sq_nonneg _]) (inv_nonneg.mpr hν.le)

/-- Helper: finite-dimensional Galerkin difference identity from ODE. -/
private lemma galerkin_ns_diff_of_ode (E : EvolutionTriple V H) (B : NavierStokesConvection V)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {ν T : ℝ} (f : Lp V 2 (volume.restrict (Icc (0 : ℝ) T)))
    (W : Submodule ℝ V) (synth : F →L[ℝ] V) (Am : F →L[ℝ] F) (Bm : F →L[ℝ] F →L[ℝ] F)
    (adj : V →L[ℝ] F) (c₀ : F)
    (hsynth_inner : ∀ c d, ⟪E.ι (synth c), E.ι (synth d)⟫_ℝ = ⟪c, d⟫_ℝ)
    (hAm_inner : ∀ c d, ⟪Am c, d⟫_ℝ = ⟪synth c, synth d⟫_ℝ)
    (hBm_inner : ∀ c d e, ⟪Bm c d, e⟫_ℝ = B.form (synth c) (synth d) (synth e))
    (hadj_inner : ∀ y d, ⟪adj y, d⟫_ℝ = ⟪y, synth d⟫_ℝ)
    (hd_of_mem : ∀ v_t ∈ W, ∃ d, synth d = v_t)
    (ce : ℝ → F) (hce_cont : ContinuousOn ce (Icc 0 T))
    (hce_int_eq : ∀ t ∈ Icc (0 : ℝ) T, ce t = c₀ +
      ∫ s in (0 : ℝ)..t, (adj (f s) - ν • Am (ce s) - Bm (ce s) (ce s))) :
    ∀ (v : V), v ∈ W → ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      ⟪E.ι (synth (ce t)), E.ι v⟫_ℝ - ⟪E.ι (synth (ce s)), E.ι v⟫_ℝ =
        ∫ r in s..t,
          (⟪f r, v⟫_ℝ - ν * ⟪synth (ce r), v⟫_ℝ - B.form (synth (ce r)) (synth (ce r)) v) := by
  have hgm_int : IntegrableOn (fun s ↦ adj (f s)) (Icc 0 T) volume :=
    adj.integrable_comp (lp_l1_of_l2 f)
  have hcont_rhs_term : ContinuousOn (fun s ↦ ν • Am (ce s) + Bm (ce s) (ce s)) (Icc 0 T) :=
    (continuousOn_const.smul (Am.continuous.comp_continuousOn hce_cont)).add
      ((Bm.continuous.comp_continuousOn hce_cont).clm_apply hce_cont)
  have hrhs_int : IntegrableOn (fun s ↦ adj (f s) - ν • Am (ce s) - Bm (ce s) (ce s))
      (Icc 0 T) volume :=
    (hgm_int.sub hcont_rhs_term.integrableOn_Icc).congr_fun
      (fun s _ ↦ by dsimp only [Pi.sub_apply]; abel) measurableSet_Icc
  intro v_t hv_t s hs t ht
  obtain ⟨d, hd⟩ := hd_of_mem v_t hv_t
  have hsub : ⟪d, ce t⟫_ℝ - ⟪d, ce s⟫_ℝ =
      ∫ r in s..t, ⟪d, adj (f r) - ν • Am (ce r) - Bm (ce r) (ce r)⟫_ℝ := by
    have hcomp_t := (innerSL ℝ d).intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (IntegrableOn.mono_set hrhs_int
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))))
    have hcomp_s := (innerSL ℝ d).intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr
        (IntegrableOn.mono_set hrhs_int
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hs.2))))
    have hi_st : IntervalIntegrable
        (fun r ↦ ⟪d, adj (f r) - ν • Am (ce r) - Bm (ce r) (ce r)⟫_ℝ) volume s t := by
      rw [intervalIntegrable_iff]
      exact IntegrableOn.mono_set ((innerSL ℝ d).integrable_comp hrhs_int) fun r hr ↦ by
        rw [Set.mem_uIoc] at hr
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
    have hi_0s : IntervalIntegrable
        (fun r ↦ ⟪d, adj (f r) - ν • Am (ce r) - Bm (ce r) (ce r)⟫_ℝ) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr
        (IntegrableOn.mono_set ((innerSL ℝ d).integrable_comp hrhs_int)
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hs.2)))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi_0s hi_st
    have hct : ⟪d, ce t⟫_ℝ = ⟪d, c₀⟫_ℝ +
        ∫ r in (0 : ℝ)..t, ⟪d, adj (f r) - ν • Am (ce r) - Bm (ce r) (ce r)⟫_ℝ := by
      rw [hce_int_eq t ht, inner_add_right]; congr 1
      simpa only [innerSL_apply_apply] using hcomp_t.symm
    have hcs : ⟪d, ce s⟫_ℝ = ⟪d, c₀⟫_ℝ +
        ∫ r in (0 : ℝ)..s, ⟪d, adj (f r) - ν • Am (ce r) - Bm (ce r) (ce r)⟫_ℝ := by
      rw [hce_int_eq s hs, inner_add_right]; congr 1
      simpa only [innerSL_apply_apply] using hcomp_s.symm
    rw [hct, hcs, ← hsplit]; ring
  have hl : ⟪d, ce t⟫_ℝ - ⟪d, ce s⟫_ℝ = ⟪E.ι (synth (ce t)), E.ι v_t⟫_ℝ -
      ⟪E.ι (synth (ce s)), E.ι v_t⟫_ℝ := by
    rw [← hd, hsynth_inner, hsynth_inner, real_inner_comm (ce t) d, real_inner_comm (ce s) d]
  rw [← hl, hsub]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [real_inner_comm, inner_sub_left, inner_sub_left, real_inner_smul_left,
    hadj_inner, hAm_inner, hBm_inner, hd]

/-- Helper: finite-dimensional Galerkin weak formulation via scalar IBP. -/
private lemma galerkin_ns_weak_eq_of_ode (E : EvolutionTriple V H) (B : NavierStokesConvection V)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {ν T : ℝ} (hT : 0 ≤ T) (u₀ : H) (f : Lp V 2 (volume.restrict (Icc (0 : ℝ) T)))
    (W : Submodule ℝ V) (Hm : Submodule ℝ H) [CompleteSpace Hm]
    (synth : F →L[ℝ] V) (Am : F →L[ℝ] F) (Bm : F →L[ℝ] F →L[ℝ] F)
    (adj : V →L[ℝ] F) (c₀ : F)
    (hsynth_inner : ∀ c d, ⟪E.ι (synth c), E.ι (synth d)⟫_ℝ = ⟪c, d⟫_ℝ)
    (hAm_inner : ∀ c d, ⟪Am c, d⟫_ℝ = ⟪synth c, synth d⟫_ℝ)
    (hBm_inner : ∀ c d e, ⟪Bm c d, e⟫_ℝ = B.form (synth c) (synth d) (synth e))
    (hadj_inner : ∀ y d, ⟪adj y, d⟫_ℝ = ⟪y, synth d⟫_ℝ)
    (hd_of_mem : ∀ v_t ∈ W, ∃ d, synth d = v_t)
    (hιc₀ : E.ι (synth c₀) = Hm.starProjection u₀)
    (ce : ℝ → F) (hce_cont : ContinuousOn ce (Icc 0 T))
    (u_m : Lp V 2 (volume.restrict (Icc (0 : ℝ) T)))
    (hum_ae : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)), u_m s = synth (ce s))
    (hce_int_eq : ∀ t ∈ Icc (0 : ℝ) T, ce t = c₀ +
      ∫ s in (0 : ℝ)..t, (adj (f s) - ν • Am (ce s) - Bm (ce s) (ce s))) :
    ∀ (v : V), v ∈ W → ∀ (φ : ℝ → ℝ),
      ContinuousOn φ (Icc 0 T) →
      (∀ s ∈ Icc 0 T, HasDerivAt φ (deriv φ s) s) →
      ContinuousOn (deriv φ) (Icc 0 T) →
      φ T = 0 →
      -(∫ s in (0 : ℝ)..T, ⟪E.ι (u_m s), E.ι v⟫_ℝ * deriv φ s) +
        ν * (∫ s in (0 : ℝ)..T, ⟪u_m s, v⟫_ℝ * φ s) +
        (∫ s in (0 : ℝ)..T, B.form (u_m s) (u_m s) v * φ s) =
        φ 0 * ⟪Hm.starProjection u₀, E.ι v⟫_ℝ + ∫ s in (0 : ℝ)..T, ⟪f s, v⟫_ℝ * φ s := by
  have huc_cont : ContinuousOn (fun s ↦ synth (ce s)) (Icc 0 T) :=
    synth.continuous.comp_continuousOn hce_cont
  have hgm_int : IntegrableOn (fun s ↦ adj (f s)) (Icc 0 T) volume :=
    adj.integrable_comp (lp_l1_of_l2 f)
  have hcont_rhs_term : ContinuousOn (fun s ↦ ν • Am (ce s) + Bm (ce s) (ce s)) (Icc 0 T) :=
    (continuousOn_const.smul (Am.continuous.comp_continuousOn hce_cont)).add
      ((Bm.continuous.comp_continuousOn hce_cont).clm_apply hce_cont)
  have hrhs_int : IntegrableOn (fun s ↦ adj (f s) - ν • Am (ce s) - Bm (ce s) (ce s))
      (Icc 0 T) volume :=
    (hgm_int.sub hcont_rhs_term.integrableOn_Icc).congr_fun
      (fun s _ ↦ by dsimp only [Pi.sub_apply]; abel) measurableSet_Icc
  intro v_t hv_t φ hφ_c hφ_d hφ'_c hφT
  obtain ⟨d, hd⟩ := hd_of_mem v_t hv_t
  let hscal : ℝ → ℝ := fun s ↦ ⟪d, adj (f s) - ν • Am (ce s) - Bm (ce s) (ce s)⟫_ℝ
  have hscal_int : IntegrableOn hscal (Icc 0 T) volume :=
    (innerSL ℝ d).integrable_comp hrhs_int
  have hibp := scalar_ibp_of_integral hT (α₀ := ⟪d, c₀⟫_ℝ) hscal_int hφ_d hφ'_c hφT
  have h1 : ∀ s ∈ Icc 0 T,
      ⟪d, c₀⟫_ℝ + ∫ r in (0 : ℝ)..s, hscal r = ⟪E.ι (synth (ce s)), E.ι v_t⟫_ℝ := fun s hs ↦ by
    have hcomp := (innerSL ℝ d).intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr
        (IntegrableOn.mono_set hrhs_int
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hs.2))))
    have heq : ⟪d, c₀⟫_ℝ + ∫ r in (0 : ℝ)..s, hscal r = ⟪d, ce s⟫_ℝ := by
      rw [hce_int_eq s hs, inner_add_right]
      exact congrArg (⟪d, c₀⟫_ℝ + ·) (by simpa only [innerSL_apply_apply] using hcomp)
    rw [heq, ← hd, hsynth_inner, real_inner_comm]
  have h2 : ⟪d, c₀⟫_ℝ = ⟪Hm.starProjection u₀, E.ι v_t⟫_ℝ := by
    rw [← hιc₀, ← hd, hsynth_inner, real_inner_comm]
  have hL : ∫ s in (0 : ℝ)..T, ⟪E.ι (u_m s), E.ι v_t⟫_ℝ * deriv φ s =
      ∫ s in (0 : ℝ)..T, (⟪d, c₀⟫_ℝ + ∫ r in (0 : ℝ)..s, hscal r) * deriv φ s := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [hum_ae, ae_restrict_mem measurableSet_Icc] with s hs hsI
    rw [hs, h1 s hsI]
  obtain ⟨Bφ, _, hBφ⟩ := cont_bound_Icc hφ_c
  have hif : IntervalIntegrable (fun s ↦ ⟪f s, v_t⟫_ℝ * φ s) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    have hcc : IntegrableOn (fun s ↦ ⟪f s, v_t⟫_ℝ * φ s) (Icc 0 T) volume :=
      ((lp_l1_of_l2 f).norm.const_mul (‖v_t‖ * Bφ)).mono'
        (((Lp.memLp f).aestronglyMeasurable.inner aestronglyMeasurable_const).mul
          (hφ_c.aestronglyMeasurable measurableSet_Icc))
        ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
          rw [norm_mul, Real.norm_eq_abs]
          exact (mul_le_mul (abs_real_inner_le_norm _ _) (hBφ s hs)
            (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring))
    exact IntegrableOn.mono_set hcc Ioc_subset_Icc_self
  have hiν : IntervalIntegrable (fun s ↦ ν * (⟪synth (ce s), v_t⟫_ℝ * φ s)) volume 0 T :=
    ((continuousOn_const.mul ((huc_cont.inner continuousOn_const).mul hφ_c)).mono
      (by rw [uIcc_of_le hT])).intervalIntegrable
  have hiB : IntervalIntegrable
      (fun s ↦ B.form (synth (ce s)) (synth (ce s)) v_t * φ s) volume 0 T :=
    ((((B.form.continuous.comp_continuousOn huc_cont).clm_apply huc_cont).clm_apply
        continuousOn_const).mul hφ_c |>.mono (by rw [uIcc_of_le hT])).intervalIntegrable
  have hR : ∫ s in (0 : ℝ)..T, hscal s * φ s =
      (∫ s in (0 : ℝ)..T, ⟪f s, v_t⟫_ℝ * φ s) -
      ν * (∫ s in (0 : ℝ)..T, ⟪synth (ce s), v_t⟫_ℝ * φ s) -
      (∫ s in (0 : ℝ)..T, B.form (synth (ce s)) (synth (ce s)) v_t * φ s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hif hiν,
      ← intervalIntegral.integral_sub (hif.sub hiν) hiB]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [hscal]
    rw [real_inner_comm, inner_sub_left, inner_sub_left, real_inner_smul_left,
      hadj_inner, hAm_inner, hBm_inner, hd]; ring
  have heq_ν : ∫ s in (0 : ℝ)..T, ⟪u_m s, v_t⟫_ℝ * φ s =
      ∫ s in (0 : ℝ)..T, ⟪synth (ce s), v_t⟫_ℝ * φ s := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [hum_ae] with s hs; rw [hs]
  have heq_B : ∫ s in (0 : ℝ)..T, B.form (u_m s) (u_m s) v_t * φ s =
      ∫ s in (0 : ℝ)..T, B.form (synth (ce s)) (synth (ce s)) v_t * φ s := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [hum_ae] with s hs; rw [hs]
  rw [hL, hibp, h2, hR, heq_ν, heq_B]; ring

/-- Helper: one finite-dimensional nonlinear Faedo–Galerkin approximation on `W ≤ V`. -/
private lemma galerkin_ns_step_exists (E : EvolutionTriple V H) (B : NavierStokesConvection V)
    {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (u₀ : H) (f : Lp V 2 (volume.restrict (Icc (0 : ℝ) T)))
    (W : Submodule ℝ V) (Hm : Submodule ℝ H) (hHm : Hm = Submodule.map E.ι.toLinearMap W)
    [FiniteDimensional ℝ Hm] [CompleteSpace Hm] :
    ∃ (u_m : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))) (u_c : ℝ → V),
      ContinuousOn u_c (Icc 0 T) ∧
      (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)), u_m s = u_c s) ∧
      E.ι (u_c 0) = Hm.starProjection u₀ ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        ‖E.ι (u_c t)‖ ^ 2 + ν * ∫ s in (0 : ℝ)..t, ‖u_c s‖ ^ 2 ≤
          ‖u₀‖ ^ 2 + ν⁻¹ * ∫ s in (0 : ℝ)..t, ‖f s‖ ^ 2) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        (1 / 2 : ℝ) * ‖E.ι (u_c t)‖ ^ 2 + ν * ∫ s in (0 : ℝ)..t, ‖u_c s‖ ^ 2 =
          (1 / 2 : ℝ) * ‖Hm.starProjection u₀‖ ^ 2 + ∫ s in (0 : ℝ)..t, ⟪f s, u_c s⟫_ℝ) ∧
      (∀ (v : V), v ∈ W → ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
        ⟪E.ι (u_c t), E.ι v⟫_ℝ - ⟪E.ι (u_c s), E.ι v⟫_ℝ =
          ∫ r in s..t, (⟪f r, v⟫_ℝ - ν * ⟪u_c r, v⟫_ℝ - B.form (u_c r) (u_c r) v)) ∧
      (∀ (v : V), v ∈ W → ∀ (φ : ℝ → ℝ),
        ContinuousOn φ (Icc 0 T) →
        (∀ s ∈ Icc 0 T, HasDerivAt φ (deriv φ s) s) →
        ContinuousOn (deriv φ) (Icc 0 T) →
        φ T = 0 →
        -(∫ s in (0 : ℝ)..T, ⟪E.ι (u_m s), E.ι v⟫_ℝ * deriv φ s) +
          ν * (∫ s in (0 : ℝ)..T, ⟪u_m s, v⟫_ℝ * φ s) +
          (∫ s in (0 : ℝ)..T, B.form (u_m s) (u_m s) v * φ s) =
          φ 0 * ⟪Hm.starProjection u₀, E.ι v⟫_ℝ + ∫ s in (0 : ℝ)..T, ⟪f s, v⟫_ℝ * φ s) := by
  let μT : Measure ℝ := volume.restrict (Icc 0 T)
  have : IsFiniteMeasure μT := ⟨by simp [μT]⟩
  obtain ⟨r, synth, Am, Bm, adj, c₀fn, hsynth_inner, hsynth_ι_isom, hAm_inner, hBm_inner,
    hadj_inner, hd_of_mem, hιc₀_fn, _⟩ := galerkin_ns_basis_pack E B W Hm hHm
  let c₀ := c₀fn u₀
  have hιc₀ : E.ι (synth c₀) = Hm.starProjection u₀ := hιc₀_fn u₀
  have hAm_coerc : ∀ c : EuclideanSpace ℝ (Fin r), 0 ≤ ⟪Am c, c⟫_ℝ := fun c ↦ by
    rw [hAm_inner, real_inner_self_eq_norm_sq]; exact sq_nonneg _
  have hBm_skew : ∀ c : EuclideanSpace ℝ (Fin r), ⟪Bm c c, c⟫_ℝ = 0 := fun c ↦ by
    rw [hBm_inner, B.self_zero]
  have hgm_int : IntegrableOn (fun s ↦ adj (f s)) (Icc 0 T) volume :=
    adj.integrable_comp (lp_l1_of_l2 f)
  let R_bd : ℝ := ν⁻¹ * ∫ s in (0 : ℝ)..T, ‖f s‖ ^ 2
  have hE_le : ∀ y : ℝ → EuclideanSpace ℝ (Fin r), ContinuousOn y (Icc 0 T) →
      ∀ t ∈ Icc 0 T,
        2 * ∫ s in (0 : ℝ)..t, (⟪adj (f s), y s⟫_ℝ - ν * ⟪Am (y s), y s⟫_ℝ) ≤ R_bd :=
    fun y hy t ht ↦
      galerkin_ns_energy_apriori_bound synth Am adj hAm_inner hadj_inner hν f y hy t ht
  have hR_gt : ‖c₀‖ ^ 2 + R_bd < (Real.sqrt (max (‖c₀‖ ^ 2 + R_bd) 0) + 1) ^ 2 := by
    have hm : 0 ≤ max (‖c₀‖ ^ 2 + R_bd) 0 := le_max_right _ _
    have h1 : Real.sqrt (max (‖c₀‖ ^ 2 + R_bd) 0) <
        Real.sqrt (max (‖c₀‖ ^ 2 + R_bd) 0) + 1 := by linarith
    have h2 : Real.sqrt (max (‖c₀‖ ^ 2 + R_bd) 0) ^ 2 <
        (Real.sqrt (max (‖c₀‖ ^ 2 + R_bd) 0) + 1) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (max (‖c₀‖ ^ 2 + R_bd) 0)]
    rw [Real.sq_sqrt hm] at h2
    linarith [le_max_left (‖c₀‖ ^ 2 + R_bd) 0]
  obtain ⟨cm, hcm0, hcm_eq, hcm_E⟩ :=
    galerkin_caratheodory_ns_exists hν hT hAm_coerc hBm_skew hgm_int c₀ hE_le hR_gt
  let ce : ℝ → EuclideanSpace ℝ (Fin r) := fun s ↦ if hs : s ∈ Icc 0 T then cm ⟨s, hs⟩ else 0
  let u_c : ℝ → V := fun s ↦ synth (ce s)
  have hce_cont : ContinuousOn ce (Icc 0 T) := by
    intro s hs
    have h1 : ContinuousWithinAt (fun x : Icc (0 : ℝ) T ↦ cm x) univ ⟨s, hs⟩ :=
      cm.continuous.continuousWithinAt
    rw [Metric.continuousWithinAt_iff] at h1 ⊢
    intro ε hε; obtain ⟨δ, hδ, hd⟩ := h1 ε hε
    refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
    simp only [ce, hx, hs, ↓reduceDIte]
    exact hd trivial (by simpa [Subtype.dist_eq] using hdist)
  have huc_cont : ContinuousOn u_c (Icc 0 T) := synth.continuous.comp_continuousOn hce_cont
  obtain ⟨Bu, _, hBu⟩ := cont_bound_Icc huc_cont.norm
  have hum_mem : MemLp u_c 2 μT := MemLp.of_bound
    (huc_cont.aestronglyMeasurable measurableSet_Icc) Bu
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
      simpa only [abs_of_nonneg (norm_nonneg _)] using hBu s hs)
  let u_m : Lp V 2 μT := hum_mem.toLp u_c
  have hce_int_eq : ∀ t ∈ Icc 0 T, ce t = c₀ +
      ∫ s in (0 : ℝ)..t, (adj (f s) - ν • Am (ce s) - Bm (ce s) (ce s)) := fun t ht ↦ by
    simp only [ce, ht, ↓reduceDIte]; exact hcm_eq ⟨t, ht⟩
  have henergy_eq : ∀ t ∈ Icc 0 T,
      (1 / 2 : ℝ) * ‖E.ι (u_c t)‖ ^ 2 + ν * ∫ s in (0 : ℝ)..t, ‖u_c s‖ ^ 2 =
        (1 / 2 : ℝ) * ‖Hm.starProjection u₀‖ ^ 2 + ∫ s in (0 : ℝ)..t, ⟪f s, u_c s⟫_ℝ :=
    fun t ht ↦ by
      have hE := hcm_E t ht
      rw [← hsynth_ι_isom (ce t), ← hsynth_ι_isom c₀, hιc₀] at hE
      have hrew : ∫ s in (0 : ℝ)..t, (⟪adj (f s), ce s⟫_ℝ - ν * ⟪Am (ce s), ce s⟫_ℝ) =
          (∫ s in (0 : ℝ)..t, ⟪f s, u_c s⟫_ℝ) - ν * ∫ s in (0 : ℝ)..t, ‖u_c s‖ ^ 2 := by
        have h1 : IntervalIntegrable (fun s ↦ ⟪f s, u_c s⟫_ℝ) volume 0 t := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
          have hcc : IntegrableOn (fun s ↦ ⟪f s, u_c s⟫_ℝ) (Icc 0 T) volume :=
            ((lp_l1_of_l2 f).norm.const_mul Bu).mono'
              ((Lp.memLp f).aestronglyMeasurable.inner
                (huc_cont.aestronglyMeasurable measurableSet_Icc))
              ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
                have hsu : ‖u_c s‖ ≤ Bu := by
                  simpa only [abs_of_nonneg (norm_nonneg _)] using hBu s hs
                rw [Real.norm_eq_abs]
                exact (abs_real_inner_le_norm _ _).trans (by
                  rw [mul_comm]; exact mul_le_mul_of_nonneg_right hsu (norm_nonneg _)))
          exact IntegrableOn.mono_set hcc (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))
        have h2 : IntervalIntegrable (fun s ↦ ν * ‖u_c s‖ ^ 2) volume 0 t :=
          ((continuousOn_const.mul (huc_cont.norm.pow 2)).mono
            (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h1 h2]
        exact intervalIntegral.integral_congr fun s _ ↦ by
          rw [hadj_inner, hAm_inner, real_inner_self_eq_norm_sq]
      rw [hrew] at hE; change (1 / 2 : ℝ) * ‖E.ι (synth (ce t))‖ ^ 2 + _ = _
      linarith
  have hapriori : ∀ t ∈ Icc 0 T,
      ‖E.ι (u_c t)‖ ^ 2 + ν * ∫ s in (0 : ℝ)..t, ‖u_c s‖ ^ 2 ≤
        ‖u₀‖ ^ 2 + ν⁻¹ * ∫ s in (0 : ℝ)..t, ‖f s‖ ^ 2 := fun t ht ↦ by
    have hE := henergy_eq t ht
    have hyoung : ∀ s, ⟪f s, u_c s⟫_ℝ ≤ (ν / 2) * ‖u_c s‖ ^ 2 + (1 / (2 * ν)) * ‖f s‖ ^ 2 :=
      fun s ↦ by
        have hcs : ⟪f s, u_c s⟫_ℝ ≤ ‖f s‖ * ‖u_c s‖ := real_inner_le_norm _ _
        have hsq : 0 ≤ (ν * ‖u_c s‖ - ‖f s‖) ^ 2 := sq_nonneg _
        have hid : (ν / 2) * ‖u_c s‖ ^ 2 + (1 / (2 * ν)) * ‖f s‖ ^ 2 - ‖f s‖ * ‖u_c s‖ =
            (ν * ‖u_c s‖ - ‖f s‖) ^ 2 / (2 * ν) := by field_simp [hν.ne']; ring
        linarith [div_nonneg hsq (by positivity : 0 ≤ 2 * ν)]
    have h_l : IntervalIntegrable (fun s ↦ ⟪f s, u_c s⟫_ℝ) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
      have hcc : IntegrableOn (fun s ↦ ⟪f s, u_c s⟫_ℝ) (Icc 0 T) volume :=
        ((lp_l1_of_l2 f).norm.const_mul Bu).mono'
          ((Lp.memLp f).aestronglyMeasurable.inner
            (huc_cont.aestronglyMeasurable measurableSet_Icc))
          ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
            have hsu : ‖u_c s‖ ≤ Bu := by simpa only [abs_of_nonneg (norm_nonneg _)] using hBu s hs
            rw [Real.norm_eq_abs]
            exact (abs_real_inner_le_norm _ _).trans (by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right hsu (norm_nonneg _)))
      exact IntegrableOn.mono_set hcc (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))
    have h_u : IntervalIntegrable (fun s ↦ (ν / 2) * ‖u_c s‖ ^ 2) volume 0 t :=
      ((continuousOn_const.mul (huc_cont.norm.pow 2)).mono
        (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
    have h_f : IntervalIntegrable (fun s ↦ (1 / (2 * ν)) * ‖f s‖ ^ 2) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
      exact IntegrableOn.mono_set ((lp_sq_int f).const_mul (1 / (2 * ν)))
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))
    have hm := intervalIntegral.integral_mono_on ht.1 h_l (h_u.add h_f) fun s _ ↦ hyoung s
    rw [intervalIntegral.integral_add h_u h_f, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hm
    have hp_le : ‖Hm.starProjection u₀‖ ^ 2 ≤ ‖u₀‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (Hm.norm_orthogonalProjectionOnto_apply_le u₀) 2
    have hrew : 2 * (1 / (2 * ν) * ∫ s in (0 : ℝ)..t, ‖f s‖ ^ 2) =
        ν⁻¹ * ∫ s in (0 : ℝ)..t, ‖f s‖ ^ 2 := by field_simp [hν.ne']
    linarith
  have hdiff_eq := galerkin_ns_diff_of_ode E B f W synth Am Bm adj c₀
    hsynth_inner hAm_inner hBm_inner hadj_inner hd_of_mem ce hce_cont hce_int_eq
  have hweak_um := galerkin_ns_weak_eq_of_ode E B hT u₀ f W Hm synth Am Bm adj c₀
    hsynth_inner hAm_inner hBm_inner hadj_inner hd_of_mem hιc₀ ce hce_cont u_m hum_mem.coeFn_toLp
    hce_int_eq
  refine ⟨u_m, u_c, huc_cont, hum_mem.coeFn_toLp, ?_, hapriori, henergy_eq, hdiff_eq, hweak_um⟩
  simpa only [u_c, ce, le_rfl, hT, mem_Icc, and_self, ↓reduceDIte, hcm0] using hιc₀

set_option maxHeartbeats 800000 in
-- Full infinite-dimensional Galerkin compactness + weak limit + energy inequality proof
/-- **Infinite-dimensional 2D Leray–Hopf weak solution existence theorem
(Temam 1997, Chapter III, Theorem 3.1):**
On ANY separable Gelfand triple `E : EvolutionTriple V H` with compact embedding
`hi : IsCompactOperator E.ι`, skew-symmetric trilinear convection `B : NavierStokesConvection V`,
and 2D Ladyzhenskaya estimate
`|B.form u v w| ≤ C_L * √(‖E.ι u‖ * ‖u‖) * ‖v‖ * √(‖E.ι w‖ * ‖w‖)`:
for EVERY `ν > 0`, `T > 0`, initial datum `u₀ ∈ H`, and forcing `f ∈ L²(0, T; V*)` (represented
by `f : Lp V 2 (volume.restrict (Icc 0 T))` via Riesz `toDual ℝ V`), there exist:
- `u ∈ L²(0, T; V)`,
- a weakly continuous representative `u_tilde : [0, T] → H` with `u_tilde 0 = u₀`,
  `u_tilde =ᵐ E.ι ∘ u`, and `‖u_tilde t‖² ≤ ‖u₀‖² + ν⁻¹ ∫₀ᵀ ‖f‖²` for all `t ∈ [0, T]`,
- weak time derivative `g ∈ L²(0, T; V*)` satisfying `g = f - ν A u - B(u, u)` a.e.,
solving the exact weak 2D Navier–Stokes equation for all `v ∈ V` and `φ ∈ C¹([0, T])` with
`φ T = 0`, together with the sharp Leray–Hopf energy inequality on `[0, t]` for all `t ∈ [0, T]`.
Adapted from [temam1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite temam1997 "Chapter III, Theorem 3.1" (relation := adapted)]
theorem leray_hopf_2d_exists (E : EvolutionTriple V H) [TopologicalSpace.SeparableSpace V]
    (B : NavierStokesConvection V) (hi : IsCompactOperator E.ι)
    {ν T C_L : ℝ} (hν : 0 < ν) (hT : 0 < T) (hCL : 0 ≤ C_L)
    (hLady : ∀ u v w : V,
      |B.form u v w| ≤ C_L * Real.sqrt (‖E.ι u‖ * ‖u‖) * ‖v‖ * Real.sqrt (‖E.ι w‖ * ‖w‖))
    (u₀ : H) (f : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))) :
    ∃ (u : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))) (u_tilde : ℝ → H)
      (g : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))),
      Is2DLerayHopfWeakSol E B ν T u₀ f u u_tilde g := by
  let μT : Measure ℝ := volume.restrict (Icc 0 T)
  have : IsFiniteMeasure μT := ⟨by simp [μT]⟩
  obtain ⟨s_dense, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense V
  obtain ⟨w, hw_range⟩ := hs_count.exists_eq_range hs_dense.nonempty
  have hw_dense : Dense (range w) := by rwa [← hw_range]
  let W : ℕ → Submodule ℝ V := fun m ↦ Submodule.span ℝ (w '' Set.Iio m)
  have hW_mono : Monotone W := fun _ _ hmn ↦
    Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hmn))
  have hW_fd : ∀ m, FiniteDimensional ℝ (W m) := fun m ↦
    Module.Finite.span_of_finite ℝ ((Set.finite_lt_nat m).image w)
  let Hm : ℕ → Submodule ℝ H := fun m ↦ Submodule.map E.ι.toLinearMap (W m)
  have : ∀ m, FiniteDimensional ℝ (Hm m) := fun m ↦ by
    have := hW_fd m; exact Module.Finite.map (W m) E.ι.toLinearMap
  have : ∀ m, CompleteSpace (Hm m) := fun m ↦ FiniteDimensional.complete ℝ _
  have hgal : ∀ m, ∃ (u_m : Lp V 2 μT) (u_c : ℝ → V),
      ContinuousOn u_c (Icc 0 T) ∧
      (∀ᵐ s ∂μT, u_m s = u_c s) ∧
      E.ι (u_c 0) = (Hm m).starProjection u₀ ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        ‖E.ι (u_c t)‖ ^ 2 + ν * ∫ s in (0 : ℝ)..t, ‖u_c s‖ ^ 2 ≤
          ‖u₀‖ ^ 2 + ν⁻¹ * ∫ s in (0 : ℝ)..t, ‖f s‖ ^ 2) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        (1 / 2 : ℝ) * ‖E.ι (u_c t)‖ ^ 2 + ν * ∫ s in (0 : ℝ)..t, ‖u_c s‖ ^ 2 =
          (1 / 2 : ℝ) * ‖(Hm m).starProjection u₀‖ ^ 2 + ∫ s in (0 : ℝ)..t, ⟪f s, u_c s⟫_ℝ) ∧
      (∀ (v : V), v ∈ W m → ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
        ⟪E.ι (u_c t), E.ι v⟫_ℝ - ⟪E.ι (u_c s), E.ι v⟫_ℝ =
          ∫ r in s..t, (⟪f r, v⟫_ℝ - ν * ⟪u_c r, v⟫_ℝ - B.form (u_c r) (u_c r) v)) ∧
      (∀ (v : V), v ∈ W m → ∀ (φ : ℝ → ℝ),
        ContinuousOn φ (Icc 0 T) →
        (∀ s ∈ Icc 0 T, HasDerivAt φ (deriv φ s) s) →
        ContinuousOn (deriv φ) (Icc 0 T) →
        φ T = 0 →
        -(∫ s in (0 : ℝ)..T, ⟪E.ι (u_m s), E.ι v⟫_ℝ * deriv φ s) +
          ν * (∫ s in (0 : ℝ)..T, ⟪u_m s, v⟫_ℝ * φ s) +
          (∫ s in (0 : ℝ)..T, B.form (u_m s) (u_m s) v * φ s) =
          φ 0 * ⟪(Hm m).starProjection u₀, E.ι v⟫_ℝ + ∫ s in (0 : ℝ)..T, ⟪f s, v⟫_ℝ * φ s) :=
    fun m ↦ by
      have := hW_fd m
      exact galerkin_ns_step_exists E B hν hT.le u₀ f (W m) (Hm m) rfl
  choose um uc huc_c hum_ae huc0 hapr hEeq hdiff hweak using hgal
  let E_T : ℝ := ‖u₀‖ ^ 2 + ν⁻¹ * ∫ s in (0 : ℝ)..T, ‖f s‖ ^ 2
  have hET_nn : 0 ≤ E_T := add_nonneg (sq_nonneg _)
    (mul_nonneg (inv_nonneg.mpr hν.le)
      (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _))
  let M₀ : ℝ := Real.sqrt (E_T / ν)
  have hM₀_nn : 0 ≤ M₀ := Real.sqrt_nonneg _
  have hH_bd : ∀ m, ∀ t ∈ Icc (0 : ℝ) T, ‖E.ι (uc m t)‖ ≤ Real.sqrt E_T := fun m t ht ↦ by
    have hft : ∫ s in (0 : ℝ)..t, ‖f s‖ ^ 2 ≤ ∫ s in (0 : ℝ)..T, ‖f s‖ ^ 2 := by
      have h1 : IntervalIntegrable (fun s ↦ ‖f s‖ ^ 2) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
          (IntegrableOn.mono_set (lp_sq_int f)
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)))
      have h2 : IntervalIntegrable (fun s ↦ ‖f s‖ ^ 2) volume t T :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mpr
          (IntegrableOn.mono_set (lp_sq_int f)
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht.1 le_rfl)))
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2,
        intervalIntegral.integral_nonneg (μ := volume) ht.2 (f := fun s ↦ ‖f s‖ ^ 2)
          fun _ _ ↦ sq_nonneg _]
    have hnn : 0 ≤ ν * ∫ s in (0 : ℝ)..t, ‖uc m s‖ ^ 2 :=
      mul_nonneg hν.le (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _)
    have h1 : ‖E.ι (uc m t)‖ ^ 2 ≤ E_T := by
      have := mul_le_mul_of_nonneg_left hft (inv_nonneg.mpr hν.le)
      dsimp only [E_T]; linarith [hapr m t ht]
    exact (Real.le_sqrt (norm_nonneg _) hET_nn).mpr h1
  have hV_bd : ∀ m, ‖um m‖ ≤ M₀ := fun m ↦ by
    have hsq : ‖um m‖ ^ 2 ≤ M₀ ^ 2 := by
      rw [lp_norm_sq_eq_interval hT.le (um m),
        show M₀ ^ 2 = E_T / ν from Real.sq_sqrt (by positivity)]
      have heq : ∫ s in (0 : ℝ)..T, ‖um m s‖ ^ 2 = ∫ s in (0 : ℝ)..T, ‖uc m s‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        refine integral_congr_ae ?_; filter_upwards [hum_ae m] with s hs; rw [hs]
      rw [heq, le_div_iff₀ hν]
      linarith [hapr m T ⟨hT.le, le_rfl⟩, sq_nonneg ‖E.ι (uc m T)‖]
    nlinarith [norm_nonneg (um m), hM₀_nn]
  -- Step 1: Weakly convergent subsequence in `L²(0, T; V)` via Eberlein–Šmulian.
  have hbdd_V : Bornology.IsBounded (range um) :=
    Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨M₀, by
      rintro _ ⟨m, rfl⟩; rw [mem_closedBall_zero_iff]; exact hV_bd m⟩
  obtain ⟨u, idx₁, hidx₁, hweak₁⟩ :=
    NormedSpace.IsReflexive.boundedSequence_weakly_convergent_subsequence (E := Lp V 2 μT) hbdd_V
  -- Step 2: Equicontinuous scalar projections `t ↦ ⟪E.ι (uc (idx₁ m) t), E.ι (w k)⟫_H`.
  let hproj : ℕ → ℕ → C(Icc (0 : ℝ) T, ℝ) := fun k m ↦
    ⟨fun t ↦ ⟪E.ι (uc (idx₁ m) t.1), E.ι (w k)⟫_ℝ,
      ((E.ι.continuous.comp_continuousOn (huc_c (idx₁ m))).inner continuousOn_const).comp_continuous
        continuous_subtype_val fun t ↦ t.2⟩
  have hproj_bd : ∀ k, ∃ B : ℝ, ∀ m, ∀ t : Icc (0 : ℝ) T, |hproj k m t| ≤ B := fun k ↦
    ⟨Real.sqrt E_T * ‖E.ι (w k)‖, fun m t ↦
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hH_bd (idx₁ m) t.1 t.2) (norm_nonneg _))⟩
  let C_eq : ℝ := ‖f‖ + (ν + C_L * Real.sqrt E_T) * M₀
  have hC_eq_nn : 0 ≤ C_eq := by dsimp only [C_eq]; positivity
  have hproj_holder : ∀ (k m : ℕ), k < idx₁ m → ∀ s t : Icc (0 : ℝ) T,
      |hproj k m t - hproj k m s| ≤ C_eq * ‖w k‖ * Real.sqrt |t.1 - s.1| := by
    intro k m hkm s t
    have hwk_mem : w k ∈ W (idx₁ m) := Submodule.subset_span ⟨k, hkm, rfl⟩
    have hsub_le : ∀ a b : Icc (0 : ℝ) T, a.1 ≤ b.1 →
        |hproj k m b - hproj k m a| ≤ C_eq * ‖w k‖ * Real.sqrt (b.1 - a.1) := fun a b hab ↦ by
      have hd := hdiff (idx₁ m) (w k) hwk_mem a.1 a.2 b.1 b.2
      change |⟪E.ι (uc (idx₁ m) b.1), E.ι (w k)⟫_ℝ - ⟪E.ι (uc (idx₁ m) a.1), E.ι (w k)⟫_ℝ| ≤ _
      rw [hd]
      have hdom_pt : ∀ r ∈ Icc a.1 b.1,
          |⟪f r, w k⟫_ℝ - ν * ⟪uc (idx₁ m) r, w k⟫_ℝ -
            B.form (uc (idx₁ m) r) (uc (idx₁ m) r) (w k)| ≤
            ‖w k‖ * (‖f r‖ + (ν + C_L * Real.sqrt E_T) * ‖uc (idx₁ m) r‖) := fun r hr ↦ by
        have hrT : r ∈ Icc 0 T := ⟨a.2.1.trans hr.1, hr.2.trans b.2.2⟩
        have h1 : |⟪f r, w k⟫_ℝ| ≤ ‖f r‖ * ‖w k‖ := abs_real_inner_le_norm _ _
        have h2 : |ν * ⟪uc (idx₁ m) r, w k⟫_ℝ| ≤ ν * ‖uc (idx₁ m) r‖ * ‖w k‖ := by
          rw [abs_mul, abs_of_pos hν]; nlinarith [abs_real_inner_le_norm (uc (idx₁ m) r) (w k)]
        have h3 : |B.form (uc (idx₁ m) r) (uc (idx₁ m) r) (w k)| ≤
            C_L * Real.sqrt E_T * ‖uc (idx₁ m) r‖ * ‖w k‖ :=
          (ladyzhenskaya_self_bound B E.ι hLady (uc (idx₁ m) r) (w k)).trans (by
            have ha := mul_le_mul_of_nonneg_left (hH_bd (idx₁ m) r hrT) hCL
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) (norm_nonneg _))
        calc |⟪f r, w k⟫_ℝ - ν * ⟪uc (idx₁ m) r, w k⟫_ℝ -
                B.form (uc (idx₁ m) r) (uc (idx₁ m) r) (w k)|
            ≤ |⟪f r, w k⟫_ℝ| + |ν * ⟪uc (idx₁ m) r, w k⟫_ℝ| +
                |B.form (uc (idx₁ m) r) (uc (idx₁ m) r) (w k)| :=
              (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
          _ ≤ ‖w k‖ * (‖f r‖ + (ν + C_L * Real.sqrt E_T) * ‖uc (idx₁ m) r‖) := by linarith
      have hi_f : IntegrableOn (fun r ↦ ‖f r‖) (Icc a.1 b.1) volume :=
        IntegrableOn.mono_set (lp_l1_of_l2 f).norm (Icc_subset_Icc a.2.1 b.2.2)
      have hi_u : IntegrableOn (fun r ↦ ‖uc (idx₁ m) r‖) (Icc a.1 b.1) volume :=
        ((huc_c (idx₁ m)).norm.mono (Icc_subset_Icc a.2.1 b.2.2)).integrableOn_Icc
      have hi_l : IntegrableOn (fun r ↦
          |⟪f r, w k⟫_ℝ - ν * ⟪uc (idx₁ m) r, w k⟫_ℝ -
            B.form (uc (idx₁ m) r) (uc (idx₁ m) r) (w k)|) (Icc a.1 b.1) volume :=
        ((hi_f.add (hi_u.const_mul (ν + C_L * Real.sqrt E_T))).const_mul ‖w k‖).mono'
          (continuous_abs.comp_aestronglyMeasurable
            ((((((Lp.memLp f).aestronglyMeasurable.mono_set (Icc_subset_Icc a.2.1 b.2.2)).inner
                aestronglyMeasurable_const).sub
              (aestronglyMeasurable_const.mul
                (((huc_c (idx₁ m)).mono (Icc_subset_Icc a.2.1 b.2.2)).aestronglyMeasurable
                  measurableSet_Icc |>.inner aestronglyMeasurable_const))).sub
              ((((B.form.continuous.comp_continuousOn (huc_c (idx₁ m))).clm_apply
                  (huc_c (idx₁ m))).clm_apply continuousOn_const).mono
                (Icc_subset_Icc a.2.1 b.2.2) |>.aestronglyMeasurable measurableSet_Icc))))
          ((ae_restrict_mem measurableSet_Icc).mono fun r hr ↦ by
            rw [Real.norm_eq_abs, abs_abs]; exact hdom_pt r hr)
      have hsub_cs : ∀ (z : ℝ → ℝ), AEStronglyMeasurable z (volume.restrict (Icc a.1 b.1)) →
          IntegrableOn (fun r ↦ z r ^ 2) (Icc a.1 b.1) volume →
          ∫ r in Icc a.1 b.1, |z r| ≤
            Real.sqrt (b.1 - a.1) * Real.sqrt (∫ r in Icc a.1 b.1, z r ^ 2) := fun z hz hz2 ↦ by
        have hmp : MeasurePreserving (fun r : ℝ ↦ a.1 + r)
            (volume.restrict (Icc 0 (b.1 - a.1))) (volume.restrict (Icc a.1 b.1)) := by
          have hm := measurePreserving_add_left (volume : Measure ℝ) a.1
          have hpre : (fun r : ℝ ↦ a.1 + r) ⁻¹' Icc a.1 b.1 = Icc 0 (b.1 - a.1) := by
            ext r; simp only [mem_preimage, mem_Icc]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
              fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
          have hadd_m : Measurable (fun r : ℝ ↦ a.1 + r) := measurable_const.add measurable_id
          refine ⟨hadd_m, ?_⟩
          ext S hS
          rw [Measure.map_apply hadd_m hS,
            Measure.restrict_apply (hS.preimage hadd_m),
            Measure.restrict_apply hS,
            show (fun r : ℝ ↦ a.1 + r) ⁻¹' S ∩ Icc 0 (b.1 - a.1) =
              (fun r : ℝ ↦ a.1 + r) ⁻¹' (S ∩ Icc a.1 b.1) by rw [preimage_inter, hpre],
            ← Measure.map_apply hadd_m (hS.inter measurableSet_Icc),
            hm.map_eq]
        have hcomp := lp_cs_interval (sub_nonneg.mpr hab) (f := fun _ ↦ (1 : ℝ))
          (g := fun r ↦ z (a.1 + r)) aestronglyMeasurable_const
          (hz.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving)
          (integrableOn_const (hs := measure_Icc_lt_top.ne))
          (hmp.integrable_comp_of_integrable hz2)
        have hshift1 : ∫ r in (0 : ℝ)..(b.1 - a.1), |z (a.1 + r)| =
            ∫ r in Icc a.1 b.1, |z r| := by
          rw [intervalIntegral.integral_comp_add_left (f := fun r ↦ |z r|) a.1,
            add_zero, add_sub_cancel, intervalIntegral.integral_of_le hab,
            ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        have hshift2 : ∫ r in (0 : ℝ)..(b.1 - a.1), z (a.1 + r) ^ 2 =
            ∫ r in Icc a.1 b.1, z r ^ 2 := by
          rw [intervalIntegral.integral_comp_add_left (f := fun r ↦ z r ^ 2) a.1,
            add_zero, add_sub_cancel, intervalIntegral.integral_of_le hab,
            ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        simpa only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
          mul_one, hshift1, hshift2] using hcomp
      have hf_ab : ∫ r in Icc a.1 b.1, ‖f r‖ ≤ Real.sqrt (b.1 - a.1) * ‖f‖ := by
        have h1 := hsub_cs (fun r ↦ ‖f r‖)
          ((Lp.memLp f).aestronglyMeasurable.norm.mono_set (Icc_subset_Icc a.2.1 b.2.2))
          (IntegrableOn.mono_set (lp_sq_int f) (Icc_subset_Icc a.2.1 b.2.2))
        simp only [abs_norm] at h1
        have h2 : ∫ r in Icc a.1 b.1, ‖f r‖ ^ 2 ≤ ‖f‖ ^ 2 := by
          rw [lp_norm_sq_eq_interval hT.le f, intervalIntegral.integral_of_le hT.le,
            ← MeasureTheory.integral_Icc_eq_integral_Ioc]
          exact setIntegral_mono_set (lp_sq_int f) (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Icc_subset_Icc a.2.1 b.2.2).eventuallyLE
        exact h1.trans (mul_le_mul_of_nonneg_left
          ((Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (norm_nonneg f))) (Real.sqrt_nonneg _))
      have hu_ab : ∫ r in Icc a.1 b.1, ‖uc (idx₁ m) r‖ ≤ Real.sqrt (b.1 - a.1) * M₀ := by
        have h1 := hsub_cs (fun r ↦ ‖uc (idx₁ m) r‖)
          (((huc_c (idx₁ m)).norm.mono (Icc_subset_Icc a.2.1 b.2.2)).aestronglyMeasurable
            measurableSet_Icc)
          ((((huc_c (idx₁ m)).norm.pow 2).mono (Icc_subset_Icc a.2.1 b.2.2)).integrableOn_Icc)
        simp only [abs_norm] at h1
        have h2 : ∫ r in Icc a.1 b.1, ‖uc (idx₁ m) r‖ ^ 2 ≤ M₀ ^ 2 := by
          have h3 : ∫ r in Icc a.1 b.1, ‖uc (idx₁ m) r‖ ^ 2 ≤
              ∫ r in Icc 0 T, ‖uc (idx₁ m) r‖ ^ 2 :=
            setIntegral_mono_set (((huc_c (idx₁ m)).norm.pow 2).integrableOn_Icc)
              (Eventually.of_forall fun _ ↦ sq_nonneg _)
              (Icc_subset_Icc a.2.1 b.2.2).eventuallyLE
          have h4 : ∫ r in Icc 0 T, ‖uc (idx₁ m) r‖ ^ 2 = ‖um (idx₁ m)‖ ^ 2 := by
            rw [lp_norm_sq_eq_interval hT.le (um (idx₁ m)),
              intervalIntegral.integral_of_le hT.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
            refine integral_congr_ae ?_; filter_upwards [hum_ae (idx₁ m)] with r hr; rw [hr]
          exact h3.trans (h4.le.trans (pow_le_pow_left₀ (norm_nonneg _) (hV_bd (idx₁ m)) 2))
        exact h1.trans (mul_le_mul_of_nonneg_left
          ((Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq hM₀_nn)) (Real.sqrt_nonneg _))
      calc |∫ r in a.1..b.1, (⟪f r, w k⟫_ℝ - ν * ⟪uc (idx₁ m) r, w k⟫_ℝ -
              B.form (uc (idx₁ m) r) (uc (idx₁ m) r) (w k))|
          ≤ ∫ r in a.1..b.1, |⟪f r, w k⟫_ℝ - ν * ⟪uc (idx₁ m) r, w k⟫_ℝ -
              B.form (uc (idx₁ m) r) (uc (idx₁ m) r) (w k)| :=
            intervalIntegral.abs_integral_le_integral_abs hab
        _ = ∫ r in Icc a.1 b.1, |⟪f r, w k⟫_ℝ - ν * ⟪uc (idx₁ m) r, w k⟫_ℝ -
              B.form (uc (idx₁ m) r) (uc (idx₁ m) r) (w k)| := by
            rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        _ ≤ ∫ r in Icc a.1 b.1,
              ‖w k‖ * (‖f r‖ + (ν + C_L * Real.sqrt E_T) * ‖uc (idx₁ m) r‖) :=
            integral_mono_ae hi_l
              ((hi_f.add (hi_u.const_mul (ν + C_L * Real.sqrt E_T))).const_mul ‖w k‖)
              ((ae_restrict_mem measurableSet_Icc).mono hdom_pt)
        _ = ‖w k‖ * ((∫ r in Icc a.1 b.1, ‖f r‖) +
              (ν + C_L * Real.sqrt E_T) * ∫ r in Icc a.1 b.1, ‖uc (idx₁ m) r‖) := by
            rw [integral_const_mul, integral_add hi_f (hi_u.const_mul _), integral_const_mul]
        _ ≤ ‖w k‖ * (Real.sqrt (b.1 - a.1) * ‖f‖ +
              (ν + C_L * Real.sqrt E_T) * (Real.sqrt (b.1 - a.1) * M₀)) :=
            mul_le_mul_of_nonneg_left
              (add_le_add hf_ab (mul_le_mul_of_nonneg_left hu_ab (by positivity))) (norm_nonneg _)
        _ = C_eq * ‖w k‖ * Real.sqrt (b.1 - a.1) := by dsimp only [C_eq]; ring
    rcases le_total s.1 t.1 with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact hsub_le s t hst
    · rw [abs_sub_comm (hproj k m t) (hproj k m s), abs_sub_comm t.1 s.1,
        abs_of_nonneg (sub_nonneg.mpr hts)]
      exact hsub_le t s hts
  have hproj_eq : ∀ k, Equicontinuous (fun m ↦ ⇑(hproj k m)) := fun k t ↦ by
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    let K_k : ℝ := C_eq * ‖w k‖ + 1
    have hK_k_pos : 0 < K_k :=
      add_pos_of_nonneg_of_pos (mul_nonneg hC_eq_nn (norm_nonneg _)) one_pos
    let δ₀ : ℝ := (ε / K_k) ^ 2
    have hδ₀_pos : 0 < δ₀ := sq_pos_of_pos (div_pos hε hK_k_pos)
    -- finitely many indices `m` with `idx₁ m ≤ k` are each continuous at `t`.
    have hcont_fin : ∀ m ∈ Finset.range (k + 1),
        ∃ δ > 0, ∀ s : Icc (0 : ℝ) T, dist s t < δ → dist (hproj k m s) (hproj k m t) < ε :=
      fun m _ ↦ Metric.continuousAt_iff.mp (hproj k m).continuous.continuousAt ε hε
    choose δf hδf_pos hδf using hcont_fin
    let δ : ℝ := (Finset.range (k + 1)).attach.fold min δ₀ fun m ↦ δf m.1 m.2
    have hδ_pos : 0 < δ := by
      have : ∀ (S : Finset { x // x ∈ Finset.range (k + 1) }),
          0 < S.fold min δ₀ fun m ↦ δf m.1 m.2 := fun S ↦ by
        induction S using Finset.cons_induction with
        | empty => simpa using hδ₀_pos
        | cons a s _ ih =>
          rw [Finset.fold_cons]; exact lt_min (hδf_pos a.1 a.2) ih
      exact this _
    have hδ_le_d0 : δ ≤ δ₀ := by
      have : ∀ (S : Finset { x // x ∈ Finset.range (k + 1) }),
          S.fold min δ₀ (fun m ↦ δf m.1 m.2) ≤ δ₀ := fun S ↦ by
        induction S using Finset.cons_induction with
        | empty => simp
        | cons a s _ ih => rw [Finset.fold_cons]; exact (min_le_right _ _).trans ih
      exact this _
    have hδ_le_f : ∀ (m : ℕ) (hm : m ∈ Finset.range (k + 1)), δ ≤ δf m hm := fun m hm ↦ by
      have : ∀ (S : Finset { x // x ∈ Finset.range (k + 1) })
          (a : { x // x ∈ Finset.range (k + 1) }), a ∈ S →
          S.fold min δ₀ (fun x ↦ δf x.1 x.2) ≤ δf a.1 a.2 := fun S a ha ↦ by
        induction S using Finset.cons_induction with
        | empty => simp at ha
        | cons b s _ ih =>
          rw [Finset.fold_cons]
          rcases Finset.mem_cons.mp ha with rfl | hmem
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (ih hmem)
      exact this _ ⟨m, hm⟩ (Finset.mem_attach _ _)
    refine ⟨δ, hδ_pos, fun s hs m ↦ ?_⟩
    by_cases hm : m < k + 1
    · rw [dist_comm]
      exact hδf m (Finset.mem_range.mpr hm) s (hs.trans_le (hδ_le_f m (Finset.mem_range.mpr hm)))
    · have hkm : k < idx₁ m := (Nat.lt_of_succ_le (Nat.le_of_not_lt hm)).trans_le (hidx₁.id_le m)
      rw [Real.dist_eq]
      have h1 := hproj_holder k m hkm s t
      have hs_lt : |t.1 - s.1| < δ₀ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] at hs
        exact hs.trans_le hδ_le_d0
      have hsq_lt : Real.sqrt |t.1 - s.1| < ε / K_k := by
        rw [show ε / K_k = Real.sqrt δ₀ from (Real.sqrt_sq (by positivity)).symm]
        exact Real.sqrt_lt_sqrt (abs_nonneg _) hs_lt
      calc |hproj k m t - hproj k m s|
          ≤ C_eq * ‖w k‖ * Real.sqrt |t.1 - s.1| := h1
        _ ≤ K_k * Real.sqrt |t.1 - s.1| :=
            mul_le_mul_of_nonneg_right (by dsimp only [K_k]; linarith) (Real.sqrt_nonneg _)
        _ < K_k * (ε / K_k) := mul_lt_mul_of_pos_left hsq_lt hK_k_pos
        _ = ε := mul_div_cancel₀ ε hK_k_pos.ne'
  obtain ⟨idx₂, hlim_c, hidx₂, hdiag⟩ := diagonal_subseq_continuous hproj hproj_bd hproj_eq
  let idx : ℕ → ℕ := idx₁ ∘ idx₂
  have hidx : StrictMono idx := hidx₁.comp hidx₂
  have hweak_sub : Tendsto (fun n ↦ toWeakSpace ℝ (Lp V 2 μT) (um (idx n))) atTop
      (𝓝 (toWeakSpace ℝ (Lp V 2 μT) u)) :=
    hweak₁.comp hidx₂.tendsto_atTop
  -- Step 3: Construct weakly continuous `u_tilde : [0, T] → H` via uniform convergence of inner
  -- products against dense `E.ι (range w)` + Riesz representation.
  have hinner_unif_w : ∀ k, TendstoUniformlyOn
      (fun n t ↦ ⟪E.ι (uc (idx n) t), E.ι (w k)⟫_ℝ)
      (fun t ↦ if ht : t ∈ Icc 0 T then hlim_c k ⟨t, ht⟩ else 0) atTop (Icc 0 T) := fun k ↦ by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp (hdiag k) ε hε)] with n hn t ht
    simp only [ht, ↓reduceDIte]
    rw [dist_comm]
    let e := ContinuousMap.isometryEquivBoundedOfCompact (Icc (0 : ℝ) T) ℝ
    exact ((BoundedContinuousFunction.dist_coe_le_dist (f := e (hproj k (idx₂ n)))
      (g := e (hlim_c k)) ⟨t, ht⟩).trans_eq (e.dist_eq _ _)).trans_lt hn
  have hinner_cauchy : ∀ y : H, ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) T,
      |⟪E.ι (uc (idx m) t), y⟫_ℝ - ⟪E.ι (uc (idx n) t), y⟫_ℝ| < ε := fun y ε hε ↦ by
    obtain ⟨_, ⟨v₀, rfl⟩, hv₀⟩ :=
      Metric.mem_closure_iff.mp (E.ι_dense y) (ε / (6 * (Real.sqrt E_T + 1))) (by positivity)
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ :=
      Metric.mem_closure_iff.mp (hw_dense v₀)
        (ε / (6 * (Real.sqrt E_T + 1) * (‖E.ι‖ + 1))) (by positivity)
    have hy_wk : ‖y - E.ι (w k)‖ < ε / (3 * (Real.sqrt E_T + 1)) := by
      have h1 : ‖y - E.ι v₀‖ < ε / (6 * (Real.sqrt E_T + 1)) := by
        simpa [dist_eq_norm] using hv₀
      have h2 : ‖E.ι v₀ - E.ι (w k)‖ ≤ ‖E.ι‖ * ‖v₀ - w k‖ := by
        rw [← map_sub]; exact E.ι.le_opNorm _
      have h3 : ‖v₀ - w k‖ < ε / (6 * (Real.sqrt E_T + 1) * (‖E.ι‖ + 1)) := by
        simpa [dist_eq_norm] using hk
      calc ‖y - E.ι (w k)‖ ≤ ‖y - E.ι v₀‖ + ‖E.ι v₀ - E.ι (w k)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ‖y - E.ι v₀‖ + (‖E.ι‖ + 1) * ‖v₀ - w k‖ :=
            add_le_add le_rfl (h2.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
        _ < ε / (6 * (Real.sqrt E_T + 1)) +
              (‖E.ι‖ + 1) * (ε / (6 * (Real.sqrt E_T + 1) * (‖E.ι‖ + 1))) :=
            add_lt_add_of_lt_of_le h1
              (mul_le_mul_of_nonneg_left h3.le (by positivity))
        _ = ε / (3 * (Real.sqrt E_T + 1)) := by
            field_simp [show Real.sqrt E_T + 1 ≠ 0 by positivity,
              show ‖E.ι‖ + 1 ≠ 0 by positivity]; ring
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp (hinner_unif_w k) (ε / 6) (by positivity))
    refine ⟨N, fun m hm n hn t ht ↦ ?_⟩
    have hm_d : |⟪E.ι (uc (idx m) t), E.ι (w k)⟫_ℝ - hlim_c k ⟨t, ht⟩| < ε / 6 := by
      have := hN m hm t ht
      simp only [ht, ↓reduceDIte, Real.dist_eq, abs_sub_comm] at this; exact this
    have hn_d : |⟪E.ι (uc (idx n) t), E.ι (w k)⟫_ℝ - hlim_c k ⟨t, ht⟩| < ε / 6 := by
      have := hN n hn t ht
      simp only [ht, ↓reduceDIte, Real.dist_eq, abs_sub_comm] at this; exact this
    have hdiff_y : |⟪E.ι (uc (idx m) t) - E.ι (uc (idx n) t), y - E.ι (w k)⟫_ℝ| < 2 * ε / 3 := by
      have hnb : ‖E.ι (uc (idx m) t) - E.ι (uc (idx n) t)‖ ≤ 2 * (Real.sqrt E_T + 1) := by
        calc _ ≤ ‖E.ι (uc (idx m) t)‖ + ‖E.ι (uc (idx n) t)‖ := norm_sub_le _ _
          _ ≤ Real.sqrt E_T + Real.sqrt E_T := add_le_add (hH_bd _ t ht) (hH_bd _ t ht)
          _ ≤ 2 * (Real.sqrt E_T + 1) := by linarith
      calc |⟪E.ι (uc (idx m) t) - E.ι (uc (idx n) t), y - E.ι (w k)⟫_ℝ|
          ≤ ‖E.ι (uc (idx m) t) - E.ι (uc (idx n) t)‖ * ‖y - E.ι (w k)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (2 * (Real.sqrt E_T + 1)) * ‖y - E.ι (w k)‖ :=
            mul_le_mul_of_nonneg_right hnb (norm_nonneg _)
        _ < (2 * (Real.sqrt E_T + 1)) * (ε / (3 * (Real.sqrt E_T + 1))) :=
            mul_lt_mul_of_pos_left hy_wk (by positivity)
        _ = 2 * ε / 3 := by field_simp [show Real.sqrt E_T + 1 ≠ 0 by positivity]
    have hsplit : ⟪E.ι (uc (idx m) t), y⟫_ℝ - ⟪E.ι (uc (idx n) t), y⟫_ℝ =
        ⟪E.ι (uc (idx m) t) - E.ι (uc (idx n) t), y - E.ι (w k)⟫_ℝ +
        (⟪E.ι (uc (idx m) t), E.ι (w k)⟫_ℝ - ⟪E.ι (uc (idx n) t), E.ι (w k)⟫_ℝ) := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
    rw [hsplit]
    have h1 := abs_add_le (⟪E.ι (uc (idx m) t) - E.ι (uc (idx n) t), y - E.ι (w k)⟫_ℝ)
      (⟪E.ι (uc (idx m) t), E.ι (w k)⟫_ℝ - ⟪E.ι (uc (idx n) t), E.ι (w k)⟫_ℝ)
    have h2 : |⟪E.ι (uc (idx m) t), E.ι (w k)⟫_ℝ - ⟪E.ι (uc (idx n) t), E.ι (w k)⟫_ℝ| < ε / 3 := by
      have htri := abs_sub (⟪E.ι (uc (idx m) t), E.ι (w k)⟫_ℝ - hlim_c k ⟨t, ht⟩)
        (⟪E.ι (uc (idx n) t), E.ι (w k)⟫_ℝ - hlim_c k ⟨t, ht⟩)
      have heq : (⟪E.ι (uc (idx m) t), E.ι (w k)⟫_ℝ - hlim_c k ⟨t, ht⟩) -
          (⟪E.ι (uc (idx n) t), E.ι (w k)⟫_ℝ - hlim_c k ⟨t, ht⟩) =
          ⟪E.ι (uc (idx m) t), E.ι (w k)⟫_ℝ - ⟪E.ι (uc (idx n) t), E.ι (w k)⟫_ℝ := by ring
      rw [heq] at htri; linarith
    linarith
  have hlim_ex : ∀ (t : ℝ), t ∈ Icc 0 T → ∀ y : H,
      ∃ l : ℝ, Tendsto (fun n ↦ ⟪E.ι (uc (idx n) t), y⟫_ℝ) atTop (𝓝 l) := fun t ht y ↦
    cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hinner_cauchy y ε hε
      exact ⟨N, fun m hm n hn ↦ by rw [Real.dist_eq]; exact hN m hm n hn t ht⟩
  let u_tilde : ℝ → H := fun t ↦
    if ht : t ∈ Icc 0 T then
      (InnerProductSpace.toDual ℝ H).symm <|
        LinearMap.mkContinuous
          { toFun := fun y ↦ (hlim_ex t ht y).choose
            map_add' := fun y₁ y₂ ↦ tendsto_nhds_unique (hlim_ex t ht (y₁ + y₂)).choose_spec
              (by simpa only [inner_add_right] using
                (hlim_ex t ht y₁).choose_spec.add (hlim_ex t ht y₂).choose_spec)
            map_smul' := fun r y ↦ tendsto_nhds_unique (hlim_ex t ht (r • y)).choose_spec
              (by simpa only [inner_smul_right, RingHom.id_apply, smul_eq_mul] using
                (hlim_ex t ht y).choose_spec.const_mul r) }
          (Real.sqrt E_T) fun y ↦
            le_of_tendsto (hlim_ex t ht y).choose_spec.abs
              (Eventually.of_forall fun n ↦
                (abs_real_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_right (hH_bd (idx n) t ht) (norm_nonneg y)))
    else 0
  have hu_tilde_weak : ∀ t ∈ Icc (0 : ℝ) T, ∀ y : H,
      Tendsto (fun n ↦ ⟪E.ι (uc (idx n) t), y⟫_ℝ) atTop (𝓝 ⟪u_tilde t, y⟫_ℝ) := fun t ht y ↦ by
    have heq : ⟪u_tilde t, y⟫_ℝ = (hlim_ex t ht y).choose := by
      simp only [u_tilde, ht, ↓reduceDIte]
      rw [← InnerProductSpace.toDual_apply_apply]
      exact congrArg (fun ℓ : StrongDual ℝ H ↦ ℓ y)
        ((InnerProductSpace.toDual ℝ H).apply_symm_apply _)
    rw [heq]; exact (hlim_ex t ht y).choose_spec
  have hu_tilde_unif : ∀ y : H, TendstoUniformlyOn
      (fun n t ↦ ⟪E.ι (uc (idx n) t), y⟫_ℝ) (fun t ↦ ⟪u_tilde t, y⟫_ℝ) atTop (Icc 0 T) :=
    fun y ↦ Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hinner_cauchy y (ε / 2) (by positivity)
      filter_upwards [eventually_ge_atTop N] with n hn t ht
      rw [Real.dist_eq, abs_sub_comm]
      have hle : |⟪E.ι (uc (idx n) t), y⟫_ℝ - ⟪u_tilde t, y⟫_ℝ| ≤ ε / 2 :=
        le_of_tendsto ((tendsto_const_nhds.sub (hu_tilde_weak t ht y)).abs)
          (by filter_upwards [eventually_ge_atTop N] with m hm
              exact (hN n hn m hm t ht).le)
      linarith
  have hu_tilde_cont : ∀ y : H, ContinuousOn (fun t ↦ ⟪u_tilde t, y⟫_ℝ) (Icc 0 T) := fun y ↦
    (hu_tilde_unif y).continuousOn (Frequently.of_forall fun n ↦
      (E.ι.continuous.comp_continuousOn (huc_c (idx n))).inner continuousOn_const)
  have hu_tilde_norm : ∀ t ∈ Icc (0 : ℝ) T, ‖u_tilde t‖ ^ 2 ≤ E_T := fun t ht ↦ by
    have h1 : ‖u_tilde t‖ ≤ Real.sqrt E_T := by
      simp only [u_tilde, ht, ↓reduceDIte]
      rw [(InnerProductSpace.toDual ℝ H).symm.norm_map]
      exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun y ↦
        le_of_tendsto (hlim_ex t ht y).choose_spec.abs
          (Eventually.of_forall fun n ↦
            (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right (hH_bd (idx n) t ht) (norm_nonneg y)))
    calc ‖u_tilde t‖ ^ 2 ≤ Real.sqrt E_T ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = E_T := Real.sq_sqrt hET_nn
  -- Step 4: Projection convergence `(Hm m).starProjection u₀ → u₀` and `u_tilde 0 = u₀`.
  have hproj_tend : Tendsto (fun m : ℕ ↦ (Hm m).starProjection u₀) atTop (𝓝 u₀) := by
    have hdH : Dense (⋃ m : ℕ, (Hm m : Set H)) := by
      rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]; intro y
      rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨_, ⟨v₀, rfl⟩, hv₀⟩ := Metric.mem_closure_iff.mp (E.ι_dense y) (ε / 2) (by linarith)
      obtain ⟨z, hz_mem, hz_d⟩ :=
        Metric.mem_closure_iff.mp (hs_dense v₀) (ε / (2 * (‖E.ι‖ + 1))) (by positivity)
      rw [hw_range] at hz_mem; obtain ⟨n, rfl⟩ := hz_mem
      refine ⟨E.ι (w n), Set.mem_iUnion.mpr ⟨n + 1, ⟨w n,
        Submodule.subset_span ⟨n, Nat.lt_succ_self n, rfl⟩, rfl⟩⟩, ?_⟩
      calc dist y (E.ι (w n)) ≤ dist y (E.ι v₀) + dist (E.ι v₀) (E.ι (w n)) := dist_triangle _ _ _
        _ ≤ dist y (E.ι v₀) + ‖E.ι‖ * dist v₀ (w n) :=
            add_le_add le_rfl (by rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact E.ι.le_opNorm _)
        _ < ε / 2 + (‖E.ι‖ + 1) * (ε / (2 * (‖E.ι‖ + 1))) :=
            add_lt_add_of_lt_of_le hv₀
              (mul_le_mul (by linarith) hz_d.le dist_nonneg (by positivity))
        _ = ε := by field_simp [show ‖E.ι‖ + 1 ≠ 0 by positivity]; ring
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp (hdH u₀) ε hε
    obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hy_mem
    refine ⟨N, fun m hm ↦ ?_⟩
    have hy_Hm : y ∈ Hm m := Submodule.map_mono (hW_mono hm) hN
    rw [dist_eq_norm, norm_sub_rev]
    have horth : ⟪u₀ - (Hm m).starProjection u₀, (Hm m).starProjection u₀ - y⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal
        ((Hm m).sub_mem ((Hm m).starProjection_apply_mem u₀) hy_Hm)
        ((Hm m).sub_starProjection_mem_orthogonal u₀)
    have hpyth : ‖u₀ - y‖ ^ 2 = ‖u₀ - (Hm m).starProjection u₀‖ ^ 2 +
        ‖(Hm m).starProjection u₀ - y‖ ^ 2 := by
      rw [show u₀ - y = (u₀ - (Hm m).starProjection u₀) +
        ((Hm m).starProjection u₀ - y) by abel, norm_add_sq_real, horth]; ring
    exact (show ‖u₀ - (Hm m).starProjection u₀‖ ≤ ‖u₀ - y‖ by
      nlinarith [norm_nonneg (u₀ - (Hm m).starProjection u₀), norm_nonneg (u₀ - y)]).trans_lt
      (by simpa [dist_eq_norm] using hy_dist)
  have hu_tilde_0 : u_tilde 0 = u₀ := by
    have heq : ∀ y : H, ⟪u_tilde 0 - u₀, y⟫_ℝ = 0 := fun y ↦ by
      rw [inner_sub_left, sub_eq_zero]
      have h1 := hu_tilde_weak 0 ⟨le_rfl, hT.le⟩ y
      simp_rw [huc0] at h1
      exact tendsto_nhds_unique h1 ((hproj_tend.comp hidx.tendsto_atTop).inner tendsto_const_nhds)
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (heq _))
  -- Step 5: Strong `L²(0, T; H)` Cauchy convergence via `finite_proj_ehrling`!
  have hι_mem : ∀ z : Lp V 2 μT, MemLp (fun s ↦ E.ι (z s)) 2 μT := fun z ↦
    ((Lp.memLp z).norm.const_mul ‖E.ι‖).mono'
      (E.ι.continuous.comp_aestronglyMeasurable (Lp.memLp z).aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ E.ι.le_opNorm _)
  let ιLp : Lp V 2 μT →L[ℝ] Lp H 2 μT :=
    LinearMap.mkContinuous
      { toFun := fun z ↦ (hι_mem z).toLp _
        map_add' := fun z₁ z₂ ↦ Lp.ext (by
          filter_upwards [(hι_mem (z₁ + z₂)).coeFn_toLp, (hι_mem z₁).coeFn_toLp,
            (hι_mem z₂).coeFn_toLp, Lp.coeFn_add z₁ z₂,
            Lp.coeFn_add ((hι_mem z₁).toLp _) ((hι_mem z₂).toLp _)] with s h1 h2 h3 ha1 ha2
          rw [h1, ha2, Pi.add_apply, h2, h3, ha1, Pi.add_apply, map_add])
        map_smul' := fun r z ↦ Lp.ext (by
          filter_upwards [(hι_mem (r • z)).coeFn_toLp, (hι_mem z).coeFn_toLp,
            Lp.coeFn_smul r z, Lp.coeFn_smul r ((hι_mem z).toLp _)] with s h1 h2 hs1 hs2
          rw [h1, RingHom.id_apply, hs2, Pi.smul_apply, h2, hs1, Pi.smul_apply, map_smul]) }
      ‖E.ι‖ fun z ↦ by
        have hsq : ‖(hι_mem z).toLp (fun s ↦ E.ι (z s))‖ ^ 2 ≤ (‖E.ι‖ * ‖z‖) ^ 2 := by
          rw [mul_pow, lp_norm_sq_eq_interval hT.le, lp_norm_sq_eq_interval hT.le,
            ← intervalIntegral.integral_const_mul,
            intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
            ← MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← MeasureTheory.integral_Icc_eq_integral_Ioc]
          refine integral_mono_ae (lp_sq_int _) ((lp_sq_int z).const_mul (‖E.ι‖ ^ 2)) ?_
          filter_upwards [(hι_mem z).coeFn_toLp] with s hs
          rw [hs, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (E.ι.le_opNorm _) 2
        exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hcauchy_H : CauchySeq (fun n ↦ ιLp (um (idx n))) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      let δ : ℝ := ε / (8 * (M₀ + 1))
      have hδ_pos : 0 < δ := by positivity
      obtain ⟨N_ehr, C_ehr, hC_ehr, hEhr⟩ := finite_proj_ehrling E hi hw_dense hδ_pos
      have hsum_unif : ∀ k ∈ Finset.range N_ehr,
          ∃ M_k : ℕ, ∀ m ≥ M_k, ∀ n ≥ M_k, ∀ t ∈ Icc (0 : ℝ) T,
            |⟪E.ι (uc (idx m) t), E.ι (w k)⟫_ℝ - ⟪E.ι (uc (idx n) t), E.ι (w k)⟫_ℝ| <
              ε / (4 * C_ehr * (N_ehr + 1) * (Real.sqrt T + 1)) := fun k _ ↦
        hinner_cauchy (E.ι (w k)) _ (by positivity)
      choose Mk hMk using hsum_unif
      let M_all : ℕ := (Finset.range N_ehr).attach.sup fun k ↦ Mk k.1 k.2
      refine ⟨M_all, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖ιLp (um (idx m)) - ιLp (um (idx n))‖ ^ 2 ≤ (ε / 2) ^ 2 := by
        rw [lp_norm_sq_eq_interval hT.le, intervalIntegral.integral_of_le hT.le,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        have h_ae : ∫ s, ‖(ιLp (um (idx m)) - ιLp (um (idx n))) s‖ ^ 2 ∂μT =
            ∫ s, ‖E.ι (uc (idx m) s - uc (idx n) s)‖ ^ 2 ∂μT := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (ιLp (um (idx m))) (ιLp (um (idx n))),
            (hι_mem (um (idx m))).coeFn_toLp, (hι_mem (um (idx n))).coeFn_toLp,
            hum_ae (idx m), hum_ae (idx n)] with s h1 h2 h3 h4 h5
          rw [h1, Pi.sub_apply]
          change ‖((hι_mem (um (idx m))).toLp _) s - ((hι_mem (um (idx n))).toLp _) s‖ ^ 2 = _
          rw [h2, h3, h4, h5, map_sub]
        rw [h_ae]
        let η : ℝ := ε / (4 * C_ehr * (N_ehr + 1) * (Real.sqrt T + 1))
        have hpt : ∀ s ∈ Icc 0 T,
            ‖E.ι (uc (idx m) s - uc (idx n) s)‖ ^ 2 ≤
              2 * δ ^ 2 * ‖uc (idx m) s - uc (idx n) s‖ ^ 2 +
              2 * (C_ehr * (N_ehr : ℝ) * η) ^ 2 := fun s hs ↦ by
          have he := hEhr (uc (idx m) s - uc (idx n) s)
          have hsum_le : ∑ k ∈ Finset.range N_ehr,
                |⟪E.ι (uc (idx m) s - uc (idx n) s), E.ι (w k)⟫_ℝ| ≤ (N_ehr : ℝ) * η := by
            calc ∑ k ∈ Finset.range N_ehr,
                  |⟪E.ι (uc (idx m) s - uc (idx n) s), E.ι (w k)⟫_ℝ|
                ≤ ∑ _k ∈ Finset.range N_ehr, η := Finset.sum_le_sum fun k hk ↦ by
                  have hmk : Mk k hk ≤ M_all :=
                    Finset.le_sup (f := fun x : { y // y ∈ Finset.range N_ehr } ↦ Mk x.1 x.2)
                      (Finset.mem_attach _ ⟨k, hk⟩)
                  rw [map_sub, inner_sub_left]
                  exact (hMk k hk m (hmk.trans hm) n (hmk.trans hn) s hs).le
              _ = (N_ehr : ℝ) * η := by simp
          have h1 : ‖E.ι (uc (idx m) s - uc (idx n) s)‖ ≤
              δ * ‖uc (idx m) s - uc (idx n) s‖ + C_ehr * (N_ehr : ℝ) * η :=
            he.trans (by linarith [mul_le_mul_of_nonneg_left hsum_le hC_ehr.le])
          have hsq1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          nlinarith [sq_nonneg (δ * ‖uc (idx m) s - uc (idx n) s‖ - C_ehr * (N_ehr : ℝ) * η)]
        have hi_l : IntegrableOn (fun s ↦ ‖E.ι (uc (idx m) s - uc (idx n) s)‖ ^ 2)
            (Icc 0 T) volume :=
          ((E.ι.continuous.comp_continuousOn ((huc_c (idx m)).sub (huc_c (idx n)))).norm.pow 2
            ).integrableOn_Icc
        have hi_u : IntegrableOn (fun s ↦ ‖uc (idx m) s - uc (idx n) s‖ ^ 2) (Icc 0 T) volume :=
          (((huc_c (idx m)).sub (huc_c (idx n))).norm.pow 2).integrableOn_Icc
        have hmono := integral_mono_ae hi_l
          ((hi_u.const_mul (2 * δ ^ 2)).add (integrableOn_const (hs := measure_Icc_lt_top.ne)))
          ((ae_restrict_mem measurableSet_Icc).mono hpt)
        dsimp only [Pi.add_apply] at hmono
        rw [integral_add
            (f := fun s ↦ 2 * δ ^ 2 * ‖uc (idx m) s - uc (idx n) s‖ ^ 2)
            (g := fun _ ↦ 2 * (C_ehr * (N_ehr : ℝ) * η) ^ 2)
            (hi_u.const_mul _) (integrableOn_const (hs := measure_Icc_lt_top.ne)),
          integral_const_mul, setIntegral_const,
          show (volume.real (Icc (0 : ℝ) T)) = T by
            simp [Measure.real, Real.volume_Icc, hT.le], smul_eq_mul] at hmono
        have hu_diff_le : ∫ s in Icc 0 T, ‖uc (idx m) s - uc (idx n) s‖ ^ 2 ≤ (2 * M₀) ^ 2 := by
          have heq_n : ∫ s in Icc 0 T, ‖uc (idx m) s - uc (idx n) s‖ ^ 2 =
              ‖um (idx m) - um (idx n)‖ ^ 2 := by
            rw [lp_norm_sq_eq_interval hT.le, intervalIntegral.integral_of_le hT.le,
              ← MeasureTheory.integral_Icc_eq_integral_Ioc]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_sub (um (idx m)) (um (idx n)),
              hum_ae (idx m), hum_ae (idx n)] with s h1 h2 h3
            rw [h1, Pi.sub_apply, h2, h3]
          rw [heq_n]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sub_le _ _).trans (by linarith [hV_bd (idx m), hV_bd (idx n)])) 2
        have ht1 : 2 * δ ^ 2 * (2 * M₀) ^ 2 ≤ ε ^ 2 / 8 := by
          have hdM : δ * (2 * M₀) ≤ ε / 4 := by
            dsimp only [δ]
            have : ε / (8 * (M₀ + 1)) * (2 * M₀) ≤ ε / (8 * (M₀ + 1)) * (2 * (M₀ + 1)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            exact this.trans_eq (by field_simp [show M₀ + 1 ≠ 0 by positivity]; ring)
          have := pow_le_pow_left₀ (by positivity) hdM 2
          nlinarith
        have ht2 : T * (2 * (C_ehr * (N_ehr : ℝ) * η) ^ 2) ≤ ε ^ 2 / 8 := by
          have hcη : C_ehr * (N_ehr : ℝ) * η * Real.sqrt T ≤ ε / 4 := by
            dsimp only [η]
            have h1 : (N_ehr : ℝ) * Real.sqrt T ≤ (N_ehr + 1) * (Real.sqrt T + 1) := by
              nlinarith [Real.sqrt_nonneg T]
            have h2 : C_ehr * (N_ehr : ℝ) * (ε / (4 * C_ehr * (N_ehr + 1) * (Real.sqrt T + 1))) *
                Real.sqrt T =
                ε / 4 * (((N_ehr : ℝ) * Real.sqrt T) / ((N_ehr + 1) * (Real.sqrt T + 1))) := by
              field_simp [hC_ehr.ne', show (N_ehr : ℝ) + 1 ≠ 0 by positivity,
                show Real.sqrt T + 1 ≠ 0 by positivity]
            rw [h2]
            have hdiv : ((N_ehr : ℝ) * Real.sqrt T) / ((N_ehr + 1) * (Real.sqrt T + 1)) ≤ 1 :=
              (div_le_one (by positivity)).mpr h1
            nlinarith
          have hsq2 := pow_le_pow_left₀ (by positivity) hcη 2
          rw [mul_pow, Real.sq_sqrt hT.le] at hsq2
          nlinarith
        have hm1 : 2 * δ ^ 2 * ∫ s in Icc 0 T, ‖uc (idx m) s - uc (idx n) s‖ ^ 2 ≤
            2 * δ ^ 2 * (2 * M₀) ^ 2 := mul_le_mul_of_nonneg_left hu_diff_le (by positivity)
        have hsum_le' : 2 * δ ^ 2 * (2 * M₀) ^ 2 + T * (2 * (C_ehr * (N_ehr : ℝ) * η) ^ 2) ≤
            (ε / 2) ^ 2 := by nlinarith
        exact hmono.trans ((add_le_add hm1 le_rfl).trans (by linarith))
      exact (le_of_sq_le_sq hsq (by positivity)).trans_lt (by linarith)
  obtain ⟨w_H, hw_H⟩ := cauchySeq_tendsto_of_complete hcauchy_H
  -- Identify `w_H = ιLp u` by weak continuity of `ιLp`.
  have hw_H_eq : w_H = ιLp u := by
    have hweak_ι : ∀ ℓ : StrongDual ℝ (Lp H 2 μT),
        Tendsto (fun n ↦ ℓ (ιLp (um (idx n)))) atTop (𝓝 (ℓ (ιLp u))) := fun ℓ ↦
      ((WeakBilin.eval_continuous (topDualPairing ℝ (Lp V 2 μT)).flip (ℓ.comp ιLp)).tendsto _).comp
        hweak_sub
    have hstrong_ι : ∀ ℓ : StrongDual ℝ (Lp H 2 μT),
        Tendsto (fun n ↦ ℓ (ιLp (um (idx n)))) atTop (𝓝 (ℓ w_H)) := fun ℓ ↦
      (ℓ.continuous.tendsto w_H).comp hw_H
    have heq : ∀ ℓ : StrongDual ℝ (Lp H 2 μT), ℓ (w_H - ιLp u) = 0 := fun ℓ ↦ by
      rw [map_sub, sub_eq_zero]; exact tendsto_nhds_unique (hstrong_ι ℓ) (hweak_ι ℓ)
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (heq (innerSL ℝ (w_H - ιLp u))))
  rw [hw_H_eq] at hw_H
  -- Strong `L²(0, T; H)` convergence in interval-integral form.
  have hstrong_int : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..T, ‖E.ι (um (idx n) s - u s)‖ ^ 2)
      atTop (𝓝 0) := by
    have hnorm := (tendsto_iff_norm_sub_tendsto_zero.mp hw_H).pow 2
    simp only [zero_pow two_ne_zero] at hnorm
    refine hnorm.congr fun n ↦ ?_
    rw [lp_norm_sq_eq_interval hT.le, intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_of_le hT.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (ιLp (um (idx n))) (ιLp u),
      (hι_mem (um (idx n))).coeFn_toLp, (hι_mem u).coeFn_toLp] with s h1 h2 h3
    rw [h1, Pi.sub_apply]
    change ‖((hι_mem (um (idx n))).toLp _) s - ((hι_mem u).toLp _) s‖ ^ 2 = _
    rw [h2, h3, map_sub]
  -- Identify `u_tilde =ᵐ E.ι ∘ u` via a.e. subsequence of `ιLp (um (idx n)) → ιLp u`.
  have hu_tilde_ae : ∀ᵐ s ∂μT, u_tilde s = E.ι (u s) := by
    have htm : TendstoInMeasure μT (fun n ↦ (ιLp (um (idx n)) : ℝ → H)) atTop (ιLp u) :=
      tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by
        have h := ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.mp hw_H)
        rw [ENNReal.ofReal_zero] at h
        refine h.congr fun n ↦ ?_
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (ιLp (um (idx n))) (ιLp u)] with s hs; exact hs)
    obtain ⟨ψ, hψ, hψ_ae⟩ := htm.exists_seq_tendsto_ae
    have h_all : ∀ᵐ s ∂μT,
        s ∈ Icc 0 T ∧ (∀ k, ιLp (um (idx (ψ k))) s = E.ι (uc (idx (ψ k)) s)) ∧
        ιLp u s = E.ι (u s) ∧ Tendsto (fun k ↦ ιLp (um (idx (ψ k))) s) atTop (𝓝 (ιLp u s)) := by
      have hae_k : ∀ᵐ s ∂μT, ∀ k, ιLp (um (idx (ψ k))) s = E.ι (uc (idx (ψ k)) s) :=
        ae_all_iff.mpr fun k ↦ by
          filter_upwards [(hι_mem (um (idx (ψ k)))).coeFn_toLp, hum_ae (idx (ψ k))] with s h1 h2
          exact h1.trans (congrArg E.ι h2)
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae_k, (hι_mem u).coeFn_toLp, hψ_ae]
        with s hs hk hu htend
      exact ⟨hs, hk, hu, htend⟩
    filter_upwards [h_all] with s ⟨hs, hk, hu, htend⟩
    have heq : ∀ y : H, ⟪u_tilde s - E.ι (u s), y⟫_ℝ = 0 := fun y ↦ by
      rw [inner_sub_left, sub_eq_zero]
      have h1 := (hu_tilde_weak s hs y).comp hψ.tendsto_atTop
      change Tendsto (fun k ↦ ⟪E.ι (uc (idx (ψ k)) s), y⟫_ℝ) atTop (𝓝 ⟪u_tilde s, y⟫_ℝ) at h1
      have h2 : Tendsto (fun k ↦ ⟪E.ι (uc (idx (ψ k)) s), y⟫_ℝ) atTop (𝓝 ⟪E.ι (u s), y⟫_ℝ) := by
        simpa only [hk, hu] using (htend.inner tendsto_const_nhds (y := y))
      exact tendsto_nhds_unique h1 h2
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (heq _))
  -- Step 6: Pass to the limit in the weak formulation for all `v ∈ V` and `φ ∈ C¹([0, T])`.
  have hV_lim : ‖u‖ ≤ M₀ := by
    have hsq : ‖u‖ ^ 2 ≤ M₀ ^ 2 := by
      rw [lp_norm_sq_eq_interval hT.le u]
      refine leray_energy_lsc_L2 hT.le ⟨hT.le, le_rfl⟩ (fun n ↦ ?_) hweak_sub
      rw [← lp_norm_sq_eq_interval hT.le (um (idx n))]
      exact pow_le_pow_left₀ (norm_nonneg _) (hV_bd (idx n)) 2
    nlinarith [norm_nonneg u, hM₀_nn]
  have hweak_pass : ∀ (v : V) (φ : ℝ → ℝ),
      ContinuousOn φ (Icc 0 T) →
      (∀ s ∈ Icc 0 T, HasDerivAt φ (deriv φ s) s) →
      ContinuousOn (deriv φ) (Icc 0 T) →
      φ T = 0 →
      -(∫ s in (0 : ℝ)..T, ⟪E.ι (u s), E.ι v⟫_ℝ * deriv φ s) +
        ν * (∫ s in (0 : ℝ)..T, ⟪u s, v⟫_ℝ * φ s) +
        (∫ s in (0 : ℝ)..T, B.form (u s) (u s) v * φ s) =
        φ 0 * ⟪u₀, E.ι v⟫_ℝ + ∫ s in (0 : ℝ)..T, ⟪f s, v⟫_ℝ * φ s := by
    intro v φ hφ_c hφ_d hφ'_c hφT
    have hdense_pass : ∀ (n₀ : ℕ) (z : V), z ∈ W n₀ →
        -(∫ s in (0 : ℝ)..T, ⟪E.ι (u s), E.ι z⟫_ℝ * deriv φ s) +
          ν * (∫ s in (0 : ℝ)..T, ⟪u s, z⟫_ℝ * φ s) +
          (∫ s in (0 : ℝ)..T, B.form (u s) (u s) z * φ s) =
          φ 0 * ⟪u₀, E.ι z⟫_ℝ + ∫ s in (0 : ℝ)..T, ⟪f s, z⟫_ℝ * φ s := fun n₀ z hz ↦ by
      obtain ⟨Bd, hBd_nn, hBd⟩ := cont_bound_Icc hφ'_c
      obtain ⟨Bφ, hBφ_nn, hBφ⟩ := cont_bound_Icc hφ_c
      let L₁ : Lp V 2 μT →L[ℝ] ℝ :=
        LinearMap.mkContinuous
          { toFun := fun y ↦ ∫ s in (0 : ℝ)..T, ⟪E.ι (y s), E.ι z⟫_ℝ * deriv φ s
            map_add' := fun y₁ y₂ ↦ by
              have hi : ∀ y : Lp V 2 μT,
                  IntervalIntegrable (fun s ↦ ⟪E.ι (y s), E.ι z⟫_ℝ * deriv φ s) volume 0 T :=
                fun y ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
                  (IntegrableOn.mono_set
                    (((lp_l1_of_l2 y).norm.const_mul (‖E.ι‖ * ‖E.ι z‖ * Bd)).mono'
                      (((E.ι.continuous.comp_aestronglyMeasurable
                        (Lp.memLp y).aestronglyMeasurable).inner aestronglyMeasurable_const).mul
                        (hφ'_c.aestronglyMeasurable measurableSet_Icc))
                      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
                        rw [norm_mul, Real.norm_eq_abs]
                        exact (mul_le_mul ((abs_real_inner_le_norm _ _).trans
                          (mul_le_mul_of_nonneg_right (E.ι.le_opNorm _) (norm_nonneg _)))
                          (hBd s hs) (abs_nonneg _) (by positivity)).trans_eq (by ring)))
                    Ioc_subset_Icc_self)
              rw [← intervalIntegral.integral_add (hi y₁) (hi y₂),
                intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
                ← MeasureTheory.integral_Icc_eq_integral_Ioc,
                ← MeasureTheory.integral_Icc_eq_integral_Ioc]
              refine integral_congr_ae ?_
              filter_upwards [Lp.coeFn_add y₁ y₂] with s hs
              rw [hs, Pi.add_apply, map_add, inner_add_left, add_mul]
            map_smul' := fun r y ↦ by
              rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
                ← MeasureTheory.integral_Icc_eq_integral_Ioc,
                ← MeasureTheory.integral_Icc_eq_integral_Ioc, RingHom.id_apply, smul_eq_mul,
                ← integral_const_mul]
              refine integral_congr_ae ?_
              filter_upwards [Lp.coeFn_smul r y] with s hs
              rw [hs, Pi.smul_apply, map_smul, real_inner_smul_left]; ring }
          (‖E.ι‖ * ‖E.ι z‖ * Bd * Real.sqrt T) fun y ↦ by
            have hi_y : IntervalIntegrable (fun s ↦ ⟪E.ι (y s), E.ι z⟫_ℝ * deriv φ s) volume 0 T :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
                (IntegrableOn.mono_set
                  (((lp_l1_of_l2 y).norm.const_mul (‖E.ι‖ * ‖E.ι z‖ * Bd)).mono'
                    (((E.ι.continuous.comp_aestronglyMeasurable
                      (Lp.memLp y).aestronglyMeasurable).inner aestronglyMeasurable_const).mul
                      (hφ'_c.aestronglyMeasurable measurableSet_Icc))
                    ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
                      rw [norm_mul, Real.norm_eq_abs]
                      exact (mul_le_mul ((abs_real_inner_le_norm _ _).trans
                        (mul_le_mul_of_nonneg_right (E.ι.le_opNorm _) (norm_nonneg _)))
                        (hBd s hs) (abs_nonneg _) (by positivity)).trans_eq (by ring)))
                  Ioc_subset_Icc_self)
            have hle := (intervalIntegral.norm_integral_le_integral_norm hT.le).trans <|
              intervalIntegral.integral_mono_ae_restrict hT.le hi_y.norm
                (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
                  (IntegrableOn.mono_set (lp_l1_of_l2 y).norm Ioc_subset_Icc_self)).const_mul
                  (‖E.ι‖ * ‖E.ι z‖ * Bd))
                ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
                  dsimp only; rw [norm_mul, Real.norm_eq_abs]
                  exact (mul_le_mul ((abs_real_inner_le_norm _ _).trans
                    (mul_le_mul_of_nonneg_right (E.ι.le_opNorm _) (norm_nonneg _)))
                    (hBd s hs) (abs_nonneg _) (by positivity)).trans_eq (by ring))
            rw [intervalIntegral.integral_const_mul] at hle
            have hcs :=
              lp_norm_int_le_sqrt hT.le (Lp.memLp y).aestronglyMeasurable.norm (lp_sq_int y)
            simp only [abs_norm] at hcs
            rw [← lp_norm_sq_eq_interval hT.le y, Real.sqrt_sq (norm_nonneg y)] at hcs
            exact hle.trans ((mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by ring))
      let L₂ : Lp V 2 μT →L[ℝ] ℝ :=
        LinearMap.mkContinuous
          { toFun := fun y ↦ ∫ s in (0 : ℝ)..T, ⟪y s, z⟫_ℝ * φ s
            map_add' := fun y₁ y₂ ↦ by
              have hi : ∀ y : Lp V 2 μT,
                  IntervalIntegrable (fun s ↦ ⟪y s, z⟫_ℝ * φ s) volume 0 T :=
                fun y ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
                  (IntegrableOn.mono_set
                    (((lp_l1_of_l2 y).norm.const_mul (‖z‖ * Bφ)).mono'
                      (((Lp.memLp y).aestronglyMeasurable.inner aestronglyMeasurable_const).mul
                        (hφ_c.aestronglyMeasurable measurableSet_Icc))
                      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
                        rw [norm_mul, Real.norm_eq_abs]
                        exact (mul_le_mul (abs_real_inner_le_norm _ _) (hBφ s hs)
                          (abs_nonneg _) (by positivity)).trans_eq (by ring)))
                    Ioc_subset_Icc_self)
              rw [← intervalIntegral.integral_add (hi y₁) (hi y₂),
                intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
                ← MeasureTheory.integral_Icc_eq_integral_Ioc,
                ← MeasureTheory.integral_Icc_eq_integral_Ioc]
              refine integral_congr_ae ?_
              filter_upwards [Lp.coeFn_add y₁ y₂] with s hs
              rw [hs, Pi.add_apply, inner_add_left, add_mul]
            map_smul' := fun r y ↦ by
              rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
                ← MeasureTheory.integral_Icc_eq_integral_Ioc,
                ← MeasureTheory.integral_Icc_eq_integral_Ioc, RingHom.id_apply, smul_eq_mul,
                ← integral_const_mul]
              refine integral_congr_ae ?_
              filter_upwards [Lp.coeFn_smul r y] with s hs
              rw [hs, Pi.smul_apply, real_inner_smul_left]; ring }
          (‖z‖ * Bφ * Real.sqrt T) fun y ↦ by
            have hi_y : IntervalIntegrable (fun s ↦ ⟪y s, z⟫_ℝ * φ s) volume 0 T :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
                (IntegrableOn.mono_set
                  (((lp_l1_of_l2 y).norm.const_mul (‖z‖ * Bφ)).mono'
                    (((Lp.memLp y).aestronglyMeasurable.inner aestronglyMeasurable_const).mul
                      (hφ_c.aestronglyMeasurable measurableSet_Icc))
                    ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
                      rw [norm_mul, Real.norm_eq_abs]
                      exact (mul_le_mul (abs_real_inner_le_norm _ _) (hBφ s hs)
                        (abs_nonneg _) (by positivity)).trans_eq (by ring)))
                  Ioc_subset_Icc_self)
            have hle := (intervalIntegral.norm_integral_le_integral_norm hT.le).trans <|
              intervalIntegral.integral_mono_ae_restrict hT.le hi_y.norm
                (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
                  (IntegrableOn.mono_set (lp_l1_of_l2 y).norm Ioc_subset_Icc_self)).const_mul
                  (‖z‖ * Bφ))
                ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
                  dsimp only; rw [norm_mul, Real.norm_eq_abs]
                  exact (mul_le_mul (abs_real_inner_le_norm _ _) (hBφ s hs)
                    (abs_nonneg _) (by positivity)).trans_eq (by ring))
            rw [intervalIntegral.integral_const_mul] at hle
            have hcs :=
              lp_norm_int_le_sqrt hT.le (Lp.memLp y).aestronglyMeasurable.norm (lp_sq_int y)
            simp only [abs_norm] at hcs
            rw [← lp_norm_sq_eq_interval hT.le y, Real.sqrt_sq (norm_nonneg y)] at hcs
            exact hle.trans ((mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by ring))
      have hB_lim := ns_convection_limit_L2 B E.ι hT.le hM₀_nn hCL hLady
        (fun n ↦ hV_bd (idx n)) hV_lim hstrong_int z hφ_c
      have hLHS : Tendsto (fun n ↦ -L₁ (um (idx n)) + ν * L₂ (um (idx n)) +
          ∫ s in (0 : ℝ)..T, B.form (um (idx n) s) (um (idx n) s) z * φ s) atTop
          (𝓝 (-L₁ u + ν * L₂ u + ∫ s in (0 : ℝ)..T, B.form (u s) (u s) z * φ s)) :=
        ((((WeakBilin.eval_continuous (topDualPairing ℝ (Lp V 2 μT)).flip L₁).tendsto _).comp
          hweak_sub).neg.add
        ((((WeakBilin.eval_continuous (topDualPairing ℝ (Lp V 2 μT)).flip L₂).tendsto _).comp
          hweak_sub).const_mul ν)).add hB_lim
      have hRHS : Tendsto (fun n ↦ φ 0 * ⟪(Hm (idx n)).starProjection u₀, E.ι z⟫_ℝ +
          ∫ s in (0 : ℝ)..T, ⟪f s, z⟫_ℝ * φ s) atTop
          (𝓝 (φ 0 * ⟪u₀, E.ι z⟫_ℝ + ∫ s in (0 : ℝ)..T, ⟪f s, z⟫_ℝ * φ s)) :=
        (((hproj_tend.comp hidx.tendsto_atTop).inner tendsto_const_nhds).const_mul _).add
          tendsto_const_nhds
      have hev : ∀ᶠ n in atTop,
          -L₁ (um (idx n)) + ν * L₂ (um (idx n)) +
            ∫ s in (0 : ℝ)..T, B.form (um (idx n) s) (um (idx n) s) z * φ s =
          φ 0 * ⟪(Hm (idx n)).starProjection u₀, E.ι z⟫_ℝ +
            ∫ s in (0 : ℝ)..T, ⟪f s, z⟫_ℝ * φ s := by
        filter_upwards [eventually_ge_atTop n₀] with n hn
        exact hweak (idx n) z (hW_mono (hn.trans (hidx.id_le n)) hz) φ hφ_c hφ_d hφ'_c hφT
      exact tendsto_nhds_unique (hLHS.congr' hev) hRHS
    -- Extend from dense `⋃ n, W n` to all `v : V` by continuity in `z`.
    obtain ⟨Bd, hBd_nn, hBd⟩ := cont_bound_Icc hφ'_c
    obtain ⟨Bφ, hBφ_nn, hBφ⟩ := cont_bound_Icc hφ_c
    have hcont_lin : ∀ (F : V → ℝ),
        (∀ z₁ z₂, F (z₁ + z₂) = F z₁ + F z₂) → (∀ r z, F (r • z) = r * F z) →
        (∃ C : ℝ, ∀ z : V, |F z| ≤ C * ‖z‖) → Continuous F := fun F ha hs ⟨C, hC⟩ ↦
      (LinearMap.mkContinuous ({ toFun := F, map_add' := ha, map_smul' := hs } : V →ₗ[ℝ] ℝ) C
        fun z ↦ hC z).continuous
    have hc_I : Continuous fun z : V ↦ ∫ s in (0 : ℝ)..T, ⟪E.ι (u s), E.ι z⟫_ℝ * deriv φ s := by
      have hi : ∀ z : V, IntervalIntegrable (fun s ↦ ⟪E.ι (u s), E.ι z⟫_ℝ * deriv φ s) volume 0 T :=
        fun z ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
          (IntegrableOn.mono_set
            (((lp_l1_of_l2 u).norm.const_mul (‖E.ι‖ * ‖E.ι z‖ * Bd)).mono'
              (((E.ι.continuous.comp_aestronglyMeasurable
                (Lp.memLp u).aestronglyMeasurable).inner aestronglyMeasurable_const).mul
                (hφ'_c.aestronglyMeasurable measurableSet_Icc))
              ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
                rw [norm_mul, Real.norm_eq_abs]
                exact (mul_le_mul ((abs_real_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_right (E.ι.le_opNorm _) (norm_nonneg _)))
                  (hBd s hs) (abs_nonneg _) (by positivity)).trans_eq (by ring)))
            Ioc_subset_Icc_self)
      refine hcont_lin _ (fun z₁ z₂ ↦ by
        rw [← intervalIntegral.integral_add (hi z₁) (hi z₂)]
        exact intervalIntegral.integral_congr fun _ _ ↦ by rw [map_add, inner_add_right, add_mul])
        (fun r z ↦ by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun _ _ ↦ by rw [map_smul, inner_smul_right]; ring)
        ⟨‖E.ι‖ ^ 2 * Bd * (∫ s in (0 : ℝ)..T, ‖u s‖), fun z ↦ by
          have hle := (intervalIntegral.norm_integral_le_integral_norm hT.le).trans <|
            intervalIntegral.integral_mono_ae_restrict hT.le (hi z).norm
              (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
                (IntegrableOn.mono_set (lp_l1_of_l2 u).norm Ioc_subset_Icc_self)).const_mul
                (‖E.ι‖ ^ 2 * Bd * ‖z‖))
              ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
                dsimp only; rw [norm_mul, Real.norm_eq_abs]
                calc |⟪E.ι (u s), E.ι z⟫_ℝ| * |deriv φ s|
                    ≤ (‖E.ι‖ * ‖u s‖ * (‖E.ι‖ * ‖z‖)) * Bd :=
                      mul_le_mul ((abs_real_inner_le_norm _ _).trans
                        (mul_le_mul (E.ι.le_opNorm _) (E.ι.le_opNorm _)
                          (norm_nonneg _) (by positivity)))
                        (hBd s hs) (abs_nonneg _) (by positivity)
                  _ = ‖E.ι‖ ^ 2 * Bd * ‖z‖ * ‖u s‖ := by ring)
          rw [intervalIntegral.integral_const_mul] at hle
          rw [← Real.norm_eq_abs]; linarith⟩
    have hc_ν : Continuous fun z : V ↦ ∫ s in (0 : ℝ)..T, ⟪u s, z⟫_ℝ * φ s := by
      have hi : ∀ z : V, IntervalIntegrable (fun s ↦ ⟪u s, z⟫_ℝ * φ s) volume 0 T :=
        fun z ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
          (IntegrableOn.mono_set
            (((lp_l1_of_l2 u).norm.const_mul (‖z‖ * Bφ)).mono'
              (((Lp.memLp u).aestronglyMeasurable.inner aestronglyMeasurable_const).mul
                (hφ_c.aestronglyMeasurable measurableSet_Icc))
              ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
                rw [norm_mul, Real.norm_eq_abs]
                exact (mul_le_mul (abs_real_inner_le_norm _ _) (hBφ s hs)
                  (abs_nonneg _) (by positivity)).trans_eq (by ring)))
            Ioc_subset_Icc_self)
      refine hcont_lin _ (fun z₁ z₂ ↦ by
        rw [← intervalIntegral.integral_add (hi z₁) (hi z₂)]
        exact intervalIntegral.integral_congr fun _ _ ↦ by rw [inner_add_right, add_mul])
        (fun r z ↦ by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun _ _ ↦ by rw [inner_smul_right]; ring)
        ⟨Bφ * (∫ s in (0 : ℝ)..T, ‖u s‖), fun z ↦ by
          have hle := (intervalIntegral.norm_integral_le_integral_norm hT.le).trans <|
            intervalIntegral.integral_mono_ae_restrict hT.le (hi z).norm
              (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
                (IntegrableOn.mono_set (lp_l1_of_l2 u).norm Ioc_subset_Icc_self)).const_mul
                  (Bφ * ‖z‖))
              ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
                dsimp only; rw [norm_mul, Real.norm_eq_abs]
                exact (mul_le_mul (abs_real_inner_le_norm _ _) (hBφ s hs)
                  (abs_nonneg _) (by positivity)).trans_eq (by ring))
          rw [intervalIntegral.integral_const_mul] at hle
          rw [← Real.norm_eq_abs]; linarith⟩
    have hc_B : Continuous fun z : V ↦ ∫ s in (0 : ℝ)..T, B.form (u s) (u s) z * φ s := by
      have hi : ∀ z : V, IntervalIntegrable (fun s ↦ B.form (u s) (u s) z * φ s) volume 0 T :=
        fun z ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
          (IntegrableOn.mono_set
            (((lp_sq_int u).const_mul (C_L * ‖E.ι‖ * ‖z‖ * Bφ)).mono'
              ((isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
                ((isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
                  ((B.form.continuous.comp_aestronglyMeasurable
                    (Lp.memLp u).aestronglyMeasurable).prodMk
                    (Lp.memLp u).aestronglyMeasurable)).prodMk
                  aestronglyMeasurable_const)).mul
                (hφ_c.aestronglyMeasurable measurableSet_Icc))
              ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
                rw [norm_mul, Real.norm_eq_abs]
                have hb := ladyzhenskaya_self_bound B E.ι hLady (u s) z
                exact (mul_le_mul (hb.trans (by
                  have h1 := mul_le_mul_of_nonneg_left (E.ι.le_opNorm (u s)) hCL
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (norm_nonneg _)))
                  (hBφ s hs) (abs_nonneg _) (by positivity)).trans_eq (by ring)))
            Ioc_subset_Icc_self)
      refine hcont_lin _ (fun z₁ z₂ ↦ by
        rw [← intervalIntegral.integral_add (hi z₁) (hi z₂)]
        exact intervalIntegral.integral_congr fun _ _ ↦ by rw [map_add, add_mul])
        (fun r z ↦ by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun _ _ ↦ by rw [map_smul, smul_eq_mul]; ring)
        ⟨C_L * ‖E.ι‖ * Bφ * (∫ s in (0 : ℝ)..T, ‖u s‖ ^ 2), fun z ↦ by
          have hle := (intervalIntegral.norm_integral_le_integral_norm hT.le).trans <|
            intervalIntegral.integral_mono_ae_restrict hT.le (hi z).norm
              (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
                (IntegrableOn.mono_set (lp_sq_int u) Ioc_subset_Icc_self)).const_mul
                (C_L * ‖E.ι‖ * Bφ * ‖z‖))
              ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
                dsimp only; rw [norm_mul, Real.norm_eq_abs]
                have hb := ladyzhenskaya_self_bound B E.ι hLady (u s) z
                exact (mul_le_mul (hb.trans (by
                  have h1 := mul_le_mul_of_nonneg_left (E.ι.le_opNorm (u s)) hCL
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (norm_nonneg _)))
                  (hBφ s hs) (abs_nonneg _) (by positivity)).trans_eq (by ring))
          rw [intervalIntegral.integral_const_mul] at hle
          rw [← Real.norm_eq_abs]; linarith⟩
    have hc_f : Continuous fun z : V ↦ ∫ s in (0 : ℝ)..T, ⟪f s, z⟫_ℝ * φ s := by
      have hi : ∀ z : V, IntervalIntegrable (fun s ↦ ⟪f s, z⟫_ℝ * φ s) volume 0 T :=
        fun z ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
          (IntegrableOn.mono_set
            (((lp_l1_of_l2 f).norm.const_mul (‖z‖ * Bφ)).mono'
              (((Lp.memLp f).aestronglyMeasurable.inner aestronglyMeasurable_const).mul
                (hφ_c.aestronglyMeasurable measurableSet_Icc))
              ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
                rw [norm_mul, Real.norm_eq_abs]
                exact (mul_le_mul (abs_real_inner_le_norm _ _) (hBφ s hs)
                  (abs_nonneg _) (by positivity)).trans_eq (by ring)))
            Ioc_subset_Icc_self)
      refine hcont_lin _ (fun z₁ z₂ ↦ by
        rw [← intervalIntegral.integral_add (hi z₁) (hi z₂)]
        exact intervalIntegral.integral_congr fun _ _ ↦ by rw [inner_add_right, add_mul])
        (fun r z ↦ by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun _ _ ↦ by rw [inner_smul_right]; ring)
        ⟨Bφ * (∫ s in (0 : ℝ)..T, ‖f s‖), fun z ↦ by
          have hle := (intervalIntegral.norm_integral_le_integral_norm hT.le).trans <|
            intervalIntegral.integral_mono_ae_restrict hT.le (hi z).norm
              (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
                (IntegrableOn.mono_set (lp_l1_of_l2 f).norm Ioc_subset_Icc_self)).const_mul
                  (Bφ * ‖z‖))
              ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
                dsimp only; rw [norm_mul, Real.norm_eq_abs]
                exact (mul_le_mul (abs_real_inner_le_norm _ _) (hBφ s hs)
                  (abs_nonneg _) (by positivity)).trans_eq (by ring))
          rw [intervalIntegral.integral_const_mul] at hle
          rw [← Real.norm_eq_abs]; linarith⟩
    have hc_u0 : Continuous fun z : V ↦ φ 0 * ⟪u₀, E.ι z⟫_ℝ :=
      continuous_const.mul (continuous_const.inner E.ι.continuous)
    have hclosed : IsClosed {z : V |
        -(∫ s in (0 : ℝ)..T, ⟪E.ι (u s), E.ι z⟫_ℝ * deriv φ s) +
          ν * (∫ s in (0 : ℝ)..T, ⟪u s, z⟫_ℝ * φ s) +
          (∫ s in (0 : ℝ)..T, B.form (u s) (u s) z * φ s) =
          φ 0 * ⟪u₀, E.ι z⟫_ℝ + ∫ s in (0 : ℝ)..T, ⟪f s, z⟫_ℝ * φ s} :=
      isClosed_eq ((hc_I.neg.add (continuous_const.mul hc_ν)).add hc_B) (hc_u0.add hc_f)
    have hsub : range w ⊆ {z : V |
        -(∫ s in (0 : ℝ)..T, ⟪E.ι (u s), E.ι z⟫_ℝ * deriv φ s) +
          ν * (∫ s in (0 : ℝ)..T, ⟪u s, z⟫_ℝ * φ s) +
          (∫ s in (0 : ℝ)..T, B.form (u s) (u s) z * φ s) =
          φ 0 * ⟪u₀, E.ι z⟫_ℝ + ∫ s in (0 : ℝ)..T, ⟪f s, z⟫_ℝ * φ s} := by
      rintro _ ⟨k, rfl⟩
      exact hdense_pass (k + 1) (w k) (Submodule.subset_span ⟨k, Nat.lt_succ_self k, rfl⟩)
    exact closure_minimal hsub hclosed (by rw [hw_dense.closure_eq]; trivial)
  -- Step 7: Sharp Leray–Hopf energy inequality on `[0, t]` via weak l.s.c. in `H` and `L²(0,t;V)`.
  have henergy_ineq : ∀ t ∈ Icc (0 : ℝ) T,
      (1 / 2 : ℝ) * ‖u_tilde t‖ ^ 2 + ν * (∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) ≤
        (1 / 2 : ℝ) * ‖u₀‖ ^ 2 + ∫ s in (0 : ℝ)..t, ⟪f s, u s⟫_ℝ := fun t ht ↦ by
    have hmem_ft : MemLp ((Icc 0 t).indicator (fun s ↦ f s)) 2 μT :=
      (Lp.memLp f).indicator measurableSet_Icc
    let ft : Lp V 2 μT := hmem_ft.toLp _
    have hinner_ft : ∀ z : Lp V 2 μT, ⟪z, ft⟫_ℝ = ∫ s in (0 : ℝ)..t, ⟪f s, z s⟫_ℝ := fun z ↦ by
      rw [L2.inner_def, intervalIntegral.integral_of_le ht.1,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      have h1 : ∫ s, ⟪z s, ft s⟫_ℝ ∂μT =
          ∫ s, (Icc 0 t).indicator (fun r ↦ ⟪f r, z r⟫_ℝ) s ∂μT := by
        refine integral_congr_ae ?_
        filter_upwards [hmem_ft.coeFn_toLp] with s hs
        rw [hs]; by_cases h : s ∈ Icc 0 t <;> simp [h, real_inner_comm]
      rw [h1, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        inter_eq_left.mpr (Icc_subset_Icc_right ht.2)]
    have hfu_lim : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t, ⟪f s, um (idx n) s⟫_ℝ) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, ⟪f s, u s⟫_ℝ)) := by
      have h1 := ((WeakBilin.eval_continuous (topDualPairing ℝ (Lp V 2 μT)).flip
        (innerSL ℝ ft)).tendsto _).comp hweak_sub
      change Tendsto (fun n ↦ (innerSL ℝ ft) (um (idx n))) atTop (𝓝 ((innerSL ℝ ft) u)) at h1
      have heq_n : (fun n ↦ (innerSL ℝ ft) (um (idx n))) =
          fun n ↦ ∫ s in (0 : ℝ)..t, ⟪f s, um (idx n) s⟫_ℝ := by
        ext n; rw [innerSL_apply_apply, real_inner_comm, hinner_ft (um (idx n))]
      have heq_u : (innerSL ℝ ft) u = ∫ s in (0 : ℝ)..t, ⟪f s, u s⟫_ℝ := by
        rw [innerSL_apply_apply, real_inner_comm, hinner_ft u]
      simpa only [heq_n, heq_u] using h1
    have hmem_ut : MemLp ((Icc 0 t).indicator (fun s ↦ u s)) 2 μT :=
      (Lp.memLp u).indicator measurableSet_Icc
    let ut : Lp V 2 μT := hmem_ut.toLp _
    have hinner_ut : ∀ z : Lp V 2 μT, ⟪z, ut⟫_ℝ = ∫ s in (0 : ℝ)..t, ⟪z s, u s⟫_ℝ := fun z ↦ by
      rw [L2.inner_def, intervalIntegral.integral_of_le ht.1,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      have h1 : ∫ s, ⟪z s, ut s⟫_ℝ ∂μT =
          ∫ s, (Icc 0 t).indicator (fun r ↦ ⟪z r, u r⟫_ℝ) s ∂μT := by
        refine integral_congr_ae ?_
        filter_upwards [hmem_ut.coeFn_toLp] with s hs
        rw [hs]; by_cases h : s ∈ Icc 0 t <;> simp [h]
      rw [h1, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        inter_eq_left.mpr (Icc_subset_Icc_right ht.2)]
    have huu_lim : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t, ⟪um (idx n) s, u s⟫_ℝ) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2)) := by
      have h1 := ((WeakBilin.eval_continuous (topDualPairing ℝ (Lp V 2 μT)).flip
        (innerSL ℝ ut)).tendsto _).comp hweak_sub
      change Tendsto (fun n ↦ (innerSL ℝ ut) (um (idx n))) atTop (𝓝 ((innerSL ℝ ut) u)) at h1
      have heq_n : (fun n ↦ (innerSL ℝ ut) (um (idx n))) =
          fun n ↦ ∫ s in (0 : ℝ)..t, ⟪um (idx n) s, u s⟫_ℝ := by
        ext n; rw [innerSL_apply_apply, real_inner_comm, hinner_ut (um (idx n))]
      have heq_u : (innerSL ℝ ut) u = ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2 := by
        rw [innerSL_apply_apply, real_inner_comm, hinner_ut u]
        exact intervalIntegral.integral_congr fun s _ ↦ real_inner_self_eq_norm_sq _
      simpa only [heq_n, heq_u] using h1
    have hlow_n : ∀ n,
        (1 / 2 : ℝ) * (2 * ⟪E.ι (uc (idx n) t), u_tilde t⟫_ℝ - ‖u_tilde t‖ ^ 2) +
          ν * (2 * (∫ s in (0 : ℝ)..t, ⟪um (idx n) s, u s⟫_ℝ) - ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) ≤
        (1 / 2 : ℝ) * ‖u₀‖ ^ 2 + ∫ s in (0 : ℝ)..t, ⟪f s, um (idx n) s⟫_ℝ := fun n ↦ by
      have hH_lsc : 2 * ⟪E.ι (uc (idx n) t), u_tilde t⟫_ℝ - ‖u_tilde t‖ ^ 2 ≤
          ‖E.ι (uc (idx n) t)‖ ^ 2 := by
        have hnn : 0 ≤ ‖E.ι (uc (idx n) t) - u_tilde t‖ ^ 2 := sq_nonneg _
        rw [norm_sub_sq_real] at hnn; linarith
      have hV_lsc : 2 * (∫ s in (0 : ℝ)..t, ⟪um (idx n) s, u s⟫_ℝ) -
          (∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) ≤ ∫ s in (0 : ℝ)..t, ‖um (idx n) s‖ ^ 2 := by
        have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖um (idx n) s - u s‖ ^ 2 :=
          intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
        have hi1 : IntervalIntegrable (fun s ↦ ‖um (idx n) s‖ ^ 2) volume 0 t :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
            (IntegrableOn.mono_set (lp_sq_int (um (idx n)))
              (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)))
        have hi3 : IntervalIntegrable (fun s ↦ ‖u s‖ ^ 2) volume 0 t :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
            (IntegrableOn.mono_set (lp_sq_int u)
              (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)))
        have hi2_cc : IntegrableOn (fun s ↦ ⟪um (idx n) s, u s⟫_ℝ) (Icc 0 T) volume :=
          (((lp_sq_int (um (idx n))).add (lp_sq_int u)).const_mul (1 / 2)).mono'
            ((Lp.memLp (um (idx n))).aestronglyMeasurable.inner (Lp.memLp u).aestronglyMeasurable)
            (Eventually.of_forall fun s ↦ by
              rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
              nlinarith [abs_real_inner_le_norm (um (idx n) s) (u s),
                sq_nonneg (‖um (idx n) s‖ - ‖u s‖)])
        have hi2 : IntervalIntegrable (fun s ↦ ⟪um (idx n) s, u s⟫_ℝ) volume 0 t :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
            (IntegrableOn.mono_set hi2_cc (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)))
        have hpt : (fun s ↦ ‖um (idx n) s - u s‖ ^ 2) =
            fun s ↦ ‖um (idx n) s‖ ^ 2 - 2 * ⟪um (idx n) s, u s⟫_ℝ + ‖u s‖ ^ 2 := by
          ext s; exact norm_sub_sq_real _ _
        rw [hpt, intervalIntegral.integral_add (hi1.sub (hi2.const_mul 2)) hi3,
          intervalIntegral.integral_sub hi1 (hi2.const_mul 2),
          intervalIntegral.integral_const_mul] at hnn
        linarith
      have hEq_n := hEeq (idx n) t ht
      have hV_eq : ∫ s in (0 : ℝ)..t, ‖um (idx n) s‖ ^ 2 =
          ∫ s in (0 : ℝ)..t, ‖uc (idx n) s‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        refine integral_congr_ae ?_
        exact (ae_restrict_of_ae_restrict_of_subset
          (Icc_subset_Icc_right ht.2) (hum_ae (idx n))).mono
          fun s hs ↦ by dsimp only; rw [hs]
      have hf_eq : ∫ s in (0 : ℝ)..t, ⟪f s, um (idx n) s⟫_ℝ =
          ∫ s in (0 : ℝ)..t, ⟪f s, uc (idx n) s⟫_ℝ := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        refine integral_congr_ae ?_
        exact (ae_restrict_of_ae_restrict_of_subset
          (Icc_subset_Icc_right ht.2) (hum_ae (idx n))).mono
          fun s hs ↦ by dsimp only; rw [hs]
      have hp_le : ‖(Hm (idx n)).starProjection u₀‖ ^ 2 ≤ ‖u₀‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((Hm (idx n)).norm_orthogonalProjectionOnto_apply_le u₀) 2
      calc (1 / 2 : ℝ) * (2 * ⟪E.ι (uc (idx n) t), u_tilde t⟫_ℝ - ‖u_tilde t‖ ^ 2) +
              ν * (2 * (∫ s in (0 : ℝ)..t, ⟪um (idx n) s, u s⟫_ℝ) - ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2)
          ≤ (1 / 2 : ℝ) * ‖E.ι (uc (idx n) t)‖ ^ 2 + ν * ∫ s in (0 : ℝ)..t, ‖um (idx n) s‖ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hH_lsc (by norm_num))
              (mul_le_mul_of_nonneg_left hV_lsc hν.le)
        _ = (1 / 2 : ℝ) * ‖(Hm (idx n)).starProjection u₀‖ ^ 2 +
              ∫ s in (0 : ℝ)..t, ⟪f s, um (idx n) s⟫_ℝ := by
            rw [hV_eq, hf_eq, hEq_n]
        _ ≤ (1 / 2 : ℝ) * ‖u₀‖ ^ 2 + ∫ s in (0 : ℝ)..t, ⟪f s, um (idx n) s⟫_ℝ :=
            add_le_add (mul_le_mul_of_nonneg_left hp_le (by norm_num)) le_rfl
    have hL_tend : Tendsto (fun n ↦
        (1 / 2 : ℝ) * (2 * ⟪E.ι (uc (idx n) t), u_tilde t⟫_ℝ - ‖u_tilde t‖ ^ 2) +
          ν * (2 * (∫ s in (0 : ℝ)..t, ⟪um (idx n) s, u s⟫_ℝ) - ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2))
        atTop (𝓝 ((1 / 2 : ℝ) * ‖u_tilde t‖ ^ 2 + ν * (∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2))) := by
      have h1 := ((hu_tilde_weak t ht (u_tilde t)).const_mul 2).sub_const (‖u_tilde t‖ ^ 2)
      rw [real_inner_self_eq_norm_sq, show 2 * ‖u_tilde t‖ ^ 2 - ‖u_tilde t‖ ^ 2 = ‖u_tilde t‖ ^ 2
        by ring] at h1
      have h2 := (huu_lim.const_mul 2).sub_const (∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2)
      rw [show 2 * (∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) - (∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) =
        ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2 by ring] at h2
      exact (h1.const_mul (1 / 2)).add (h2.const_mul ν)
    have hR_tend : Tendsto (fun n ↦ (1 / 2 : ℝ) * ‖u₀‖ ^ 2 +
        ∫ s in (0 : ℝ)..t, ⟪f s, um (idx n) s⟫_ℝ)
        atTop (𝓝 ((1 / 2 : ℝ) * ‖u₀‖ ^ 2 + ∫ s in (0 : ℝ)..t, ⟪f s, u s⟫_ℝ)) :=
      tendsto_const_nhds.add hfu_lim
    exact le_of_tendsto_of_tendsto hL_tend hR_tend (Eventually.of_forall hlow_n)
  -- Step 8: Construct the `L²(0, T; V*)` weak time derivative `g`.
  have hH_ae : ∀ᵐ s ∂μT, ‖E.ι (u s)‖ ≤ Real.sqrt E_T := by
    filter_upwards [hu_tilde_ae, ae_restrict_mem measurableSet_Icc] with s hs hsI
    rw [← hs]
    exact (Real.le_sqrt (norm_nonneg _) hET_nn).mpr (hu_tilde_norm s hsI)
  obtain ⟨g, hg⟩ := exists_ns_weak_time_deriv E B hT.le hCL hET_nn hLady f u hH_ae
  exact ⟨u, u_tilde, g,
    ⟨hu_tilde_cont, hu_tilde_0, hu_tilde_ae, hu_tilde_norm, hweak_pass, hg, henergy_ineq⟩⟩

/-- **Corollary with dual-valued forcing `f : L²(0, T; V*)` directly** (via the Riesz linear
isometry `(InnerProductSpace.toDual ℝ V).symm`).
Adapted from [temam1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite temam1997 "Chapter III, Theorem 3.1" (relation := adapted)]
theorem leray_hopf_2d_exists_strongDual (E : EvolutionTriple V H)
    [TopologicalSpace.SeparableSpace V]
    (B : NavierStokesConvection V) (hi : IsCompactOperator E.ι)
    {ν T C_L : ℝ} (hν : 0 < ν) (hT : 0 < T) (hCL : 0 ≤ C_L)
    (hLady : ∀ u v w : V,
      |B.form u v w| ≤ C_L * Real.sqrt (‖E.ι u‖ * ‖u‖) * ‖v‖ * Real.sqrt (‖E.ι w‖ * ‖w‖))
    (u₀ : H) (f : Lp (StrongDual ℝ V) 2 (volume.restrict (Icc (0 : ℝ) T))) :
    let μT : Measure ℝ := volume.restrict (Icc (0 : ℝ) T)
    ∃ (u : Lp V 2 μT) (u_tilde : ℝ → H) (g : Lp (StrongDual ℝ V) 2 μT),
      (∀ h : H, ContinuousOn (fun t ↦ ⟪u_tilde t, h⟫_ℝ) (Icc 0 T)) ∧
      u_tilde 0 = u₀ ∧
      (∀ᵐ t ∂μT, u_tilde t = E.ι (u t)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ‖u_tilde t‖ ^ 2 ≤ ‖u₀‖ ^ 2 + ν⁻¹ * ∫ s in (0 : ℝ)..T, ‖f s‖ ^ 2) ∧
      (∀ (v : V) (φ : ℝ → ℝ),
        ContinuousOn φ (Icc 0 T) →
        (∀ s ∈ Icc 0 T, HasDerivAt φ (deriv φ s) s) →
        ContinuousOn (deriv φ) (Icc 0 T) →
        φ T = 0 →
        -(∫ s in (0 : ℝ)..T, ⟪E.ι (u s), E.ι v⟫_ℝ * deriv φ s) +
          ν * (∫ s in (0 : ℝ)..T, ⟪u s, v⟫_ℝ * φ s) +
          (∫ s in (0 : ℝ)..T, B.form (u s) (u s) v * φ s) =
          φ 0 * ⟪u₀, E.ι v⟫_ℝ + ∫ s in (0 : ℝ)..T, f s v * φ s) ∧
      (∀ᵐ s ∂μT, ∀ v : V, g s v = f s v - ν * ⟪u s, v⟫_ℝ - B.form (u s) (u s) v) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        (1 / 2 : ℝ) * ‖u_tilde t‖ ^ 2 + ν * (∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) ≤
          (1 / 2 : ℝ) * ‖u₀‖ ^ 2 + ∫ s in (0 : ℝ)..t, f s (u s)) := by
  intro μT
  let riesz := (InnerProductSpace.toDual ℝ V).symm
  let rieszF := InnerProductSpace.toDual ℝ V
  have hfV_mem : MemLp (fun s ↦ riesz (f s)) 2 μT :=
    (Lp.memLp f).norm.mono'
      (riesz.continuous.comp_aestronglyMeasurable (Lp.memLp f).aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ by rw [riesz.norm_map])
  let fV : Lp V 2 μT := hfV_mem.toLp _
  have hfV_apply : ∀ᵐ s ∂μT, ∀ v : V, ⟪fV s, v⟫_ℝ = f s v := by
    filter_upwards [hfV_mem.coeFn_toLp] with s hs v
    rw [hs]; change ⟪(InnerProductSpace.toDual ℝ V).symm (f s), v⟫_ℝ = _
    rw [← InnerProductSpace.toDual_apply_apply]
    exact congrArg (fun ℓ : StrongDual ℝ V ↦ ℓ v)
      ((InnerProductSpace.toDual ℝ V).apply_symm_apply _)
  have hfV_norm : ∀ᵐ s ∂μT, ‖fV s‖ = ‖f s‖ := by
    filter_upwards [hfV_mem.coeFn_toLp] with s hs; rw [hs, riesz.norm_map]
  obtain ⟨u, u_tilde, gV, hsol⟩ := leray_hopf_2d_exists E B hi hν hT hCL hLady u₀ fV
  have hg_mem : MemLp (fun s ↦ rieszF (gV s)) 2 μT :=
    (Lp.memLp gV).norm.mono'
      (rieszF.continuous.comp_aestronglyMeasurable (Lp.memLp gV).aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ by rw [rieszF.norm_map])
  let g : Lp (StrongDual ℝ V) 2 μT := hg_mem.toLp _
  refine ⟨u, u_tilde, g, hsol.weak_cont, hsol.init_eq, hsol.ae_eq, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hnorm_eq : ∫ s in (0 : ℝ)..T, ‖fV s‖ ^ 2 = ∫ s in (0 : ℝ)..T, ‖f s‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact integral_congr_ae (hfV_norm.mono fun s hs ↦ by dsimp only; rw [hs])
    simpa only [hnorm_eq] using hsol.linfty_H t ht
  · intro v φ hφ_c hφ_d hφ'_c hφT
    have heq : ∫ s in (0 : ℝ)..T, ⟪fV s, v⟫_ℝ * φ s = ∫ s in (0 : ℝ)..T, f s v * φ s := by
      rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact integral_congr_ae (hfV_apply.mono fun s hs ↦ by dsimp only; rw [hs v])
    simpa only [heq] using hsol.weak_eq v φ hφ_c hφ_d hφ'_c hφT
  · filter_upwards [hg_mem.coeFn_toLp, hsol.time_deriv_eq, hfV_apply] with s h1 h2 h3 v
    rw [h1]; change ⟪gV s, v⟫_ℝ = _; rw [h2 v, h3 v]
  · intro t ht
    have heq : ∫ s in (0 : ℝ)..t, ⟪fV s, u s⟫_ℝ = ∫ s in (0 : ℝ)..t, f s (u s) := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact integral_congr_ae
        ((ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hfV_apply).mono
          fun s hs ↦ hs (u s))
    simpa only [heq] using hsol.energy_ineq t ht

end InfiniteDimLerayHopf2D

/-! ### Section 5: Concrete 3-mode Fourier triad benchmark -/

section FourierTriadBenchmark

/-- Explicit nonzero skew-symmetric 3-mode 2D Fourier Navier–Stokes triad convection operator
`B(u, v) = (u₁ v₂, -2 u₀ v₂, u₀ v₁)` on `EuclideanSpace ℝ (Fin 3)` (`⟪B(u, u), u⟫ = 0`). -/
def fourierTriadB :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let e := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
  let inner (u : EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun v ↦ e ![u 1 * v 2, -2 * u 0 * v 2, u 0 * v 1]
      map_add' := fun v₁ v₂ ↦ by ext i; fin_cases i <;> simp [e] <;> ring
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp [e] <;> ring }
  let outer : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    { toFun := fun u ↦ (inner u).toContinuousLinearMap
      map_add' := fun u₁ u₂ ↦ by ext v i; fin_cases i <;> simp [inner, e] <;> ring
      map_smul' := fun r u ↦ by ext v i; fin_cases i <;> simp [inner, e] <;> ring }
  outer.toContinuousLinearMap

lemma fourierTriadB_skew (u : EuclideanSpace ℝ (Fin 3)) :
    ⟪fourierTriadB u u, u⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [fourierTriadB]
  ring

/-- Global existence and exact energy bound on `[0, 10]` for the nonlinear 3-mode Fourier triad
Navier–Stokes ODE with unit viscosity and periodic forcing `f(t) = (sin t, cos t, 0)`. -/
theorem fourier_triad_global_exists (y₀ : EuclideanSpace ℝ (Fin 3)) :
    let f : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun t ↦ (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![Real.sin t, Real.cos t, 0]
    ∃ y : ℝ → EuclideanSpace ℝ (Fin 3),
      y 0 = y₀ ∧
      (∀ t ∈ Icc (0 : ℝ) 10, HasDerivAt y (f t - y t - fourierTriadB (y t) (y t)) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 10,
        ‖y t‖ ^ 2 + (∫ s in (0 : ℝ)..t, ‖y s‖ ^ 2) ≤
          ‖y₀‖ ^ 2 + (∫ s in (0 : ℝ)..t, ‖f s‖ ^ 2)) := by
  intro f
  have hf_c : Continuous f := by
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact Real.continuous_sin
    · exact Real.continuous_cos
    · exact continuous_const
  obtain ⟨y, hy0, hyd, hE⟩ := galerkin_ode_global_exists
    (A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
    (B := fourierTriadB) (f := f) (ν := 1) (lam₁ := 1) (T := 10)
    zero_lt_one zero_lt_one (by norm_num)
    (fun z ↦ by simp)
    fourierTriadB_skew hf_c y₀
  refine ⟨y, hy0, fun t ht ↦ by simpa only [one_smul, ContinuousLinearMap.id_apply] using hyd t ht,
    fun t ht ↦ by simpa only [one_mul, div_one, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq] using hE t ht⟩

end FourierTriadBenchmark

end OptimizationDynamics.PDE.Parabolic.LerayHopfExistence2D
