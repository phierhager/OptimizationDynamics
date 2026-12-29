/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OptimizationDynamics.Foundations.Analysis.ODE.GlobalLipschitz
public import OptimizationDynamics.PDE.Elliptic.Stokes
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OptimizationDynamics.Meta.Provenance

/-! # Global 2D Faedo–Galerkin existence, convection limit passage, and Leray–Hopf energy

Pushes `depth_audit.md` Rank #8 (`Ladyzhenskaya2DLerayHopf`) to unconditional global existence
of Faedo–Galerkin Navier–Stokes solutions on arbitrary real Hilbert spaces (Temam 1997,
Ch. III, Thm. 3.1 & Lemma 3.2):

1. **Hilbert-space radial retraction (`radialRetract`)**:
   proves `radialRetract_norm_le`, `radialRetract_eq_self`, and exact `1`-Lipschitzness
   `radialRetract_lipschitz` on any real inner-product space (no `[FiniteDimensional]`).
2. **Unconditional global Faedo–Galerkin existence (`galerkin_ode_global_exists`)**:
   for ANY complete real Hilbert space `E`, viscosity `ν > 0`, coercivity `λ₁ > 0`, horizon
   `T ≥ 0`, coercive linear operator `A : E →L[ℝ] E` (`λ₁ ‖y‖² ≤ ⟪A y, y⟫`), skew-symmetric
   bilinear convection `B : E →L[ℝ] E →L[ℝ] E` (`⟪B y y, y⟫ = 0`), continuous forcing
   `f : ℝ → E`, and initial datum `y₀ : E`:
   truncates by `radialRetract R` (`R = √(‖y₀‖² + (ν λ₁)⁻¹ ∫₀ᵀ ‖f‖²) + 1`), applies
   `ODE.exists_integralCurve_of_lipschitzWith`, and uses the exact a priori energy bound to show
   `∀ t ∈ [0, T], ‖y t‖ < R`, yielding a global exact solution and uniform energy bound on `[0, T]`.
3. **Nonlinear convection limit passage (`ns_convection_limit_tendsto`)**:
   from strong `L²(0, T; H)` convergence `‖ι (u_n - u)‖_{L²} → 0` and uniform `L²(0, T; V)`
   bounds, proves `∫₀ᵀ b(u_n, u_n, v) dt → ∫₀ᵀ b(u, u, v) dt` unconditionally via skew-symmetry!
4. **Weak lower semicontinuity of the `L²(0, T; V)` norm (`leray_energy_lsc`)**:
   gives the exact Leray–Hopf energy bound `∫₀ᵀ ‖u‖² ≤ M`.
5. **Concrete 3-mode nonlinear Fourier triad Navier–Stokes global existence on `[0, 10]`**
   (`fourierTriadB`, `fourier_triad_global_exists`): exact nonzero skew-symmetric quadratic
   coupling `B(u, v) = (u₁ v₂, -2 u₀ v₂, u₀ v₁)` with `⟪B(u, u), u⟫ = 0`.

## References

* [temam1997]
* [evans2010]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace
open OptimizationDynamics.PDE.Elliptic

namespace OptimizationDynamics.PDE.Parabolic.LerayHopfExistence2D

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

section GlobalGalerkinODE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Unconditional global existence & uniform energy bound for Faedo–Galerkin Navier–Stokes ODEs**
on any complete real Hilbert space `E` (covers every `N`-mode Galerkin projection for all `N : ℕ`
and every horizon `T ≥ 0`!):
given `ν > 0`, `λ₁ > 0`, coercive `A : E →L[ℝ] E` (`λ₁ ‖y‖² ≤ ⟪A y, y⟫`), skew-symmetric
bilinear convection `B : E →L[ℝ] E →L[ℝ] E` (`⟪B y y, y⟫ = 0`), continuous forcing `f : ℝ → E`,
and initial state `y₀ : E`, there exists `y : ℝ → E` satisfying:
1. `y 0 = y₀`;
2. `∀ t ∈ [0, T], HasDerivAt y (f t - ν • A (y t) - B (y t) (y t)) t`;
3. `∀ t ∈ [0, T], ‖y t‖² + ν ∫₀ᵗ ⟪A (y s), y s⟫ ds ≤ ‖y₀‖² + (ν λ₁)⁻¹ ∫₀ᵗ ‖f s‖² ds`. -/
@[main_result, cite temam1997 "Chapter III, Theorem 3.1" (relation := adapted)]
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
  -- Bootstrap: `∀ t ∈ [0, T], ‖y t‖ ≤ R` (in fact `< R`)!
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

end GlobalGalerkinODE

section ConvectionLimitAndEnergyLSC

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Nonlinear convection limit passage (Temam Ch. III, Lemma 3.2)**:
using exact trilinear skew-symmetry
`b(u_n, u_n, v) - b(u, u, v) = -b(u_n - u, v, u_n) - b(u, v, u_n - u)`,
strong `L²(0, T; H)` convergence `∫₀ᵀ ‖ι (u_n - u)‖² → 0` and uniform `L²(0, T; V)` bounds imply
`∫₀ᵀ b(u_n t, u_n t, v t) dt → ∫₀ᵀ b(u t, u t, v t) dt`! -/
@[main_result, cite temam1997 "Chapter III, Lemma 3.2" (relation := adapted)]
theorem ns_convection_limit_tendsto (B : NavierStokesConvection V) (ι : V →L[ℝ] H)
    {T M C_v : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) (hCv : 0 ≤ C_v)
    {u : ℕ → ℝ → V} {uLim v : ℝ → V}
    (hu_c : ∀ n, ContinuousOn (u n) (Icc 0 T))
    (huLim_c : ContinuousOn uLim (Icc 0 T))
    (hv_c : ContinuousOn v (Icc 0 T))
    (hV_un : ∀ n, ∫ t in (0 : ℝ)..T, ‖u n t‖ ^ 2 ≤ M ^ 2)
    (hV_lim : ∫ t in (0 : ℝ)..T, ‖uLim t‖ ^ 2 ≤ M ^ 2)
    (htest_bd : ∀ w z : V, ∀ t ∈ Icc (0 : ℝ) T,
      |B.form w (v t) z| ≤ C_v * ‖ι w‖ * ‖z‖ ∧ |B.form z (v t) w| ≤ C_v * ‖ι w‖ * ‖z‖)
    (hstrong : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ‖ι (u n t - uLim t)‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, B.form (u n t) (u n t) (v t)) atTop
      (𝓝 (∫ t in (0 : ℝ)..T, B.form (uLim t) (uLim t) (v t))) := by
  have hcs : ∀ {f g : ℝ → ℝ}, ContinuousOn f (Icc 0 T) → ContinuousOn g (Icc 0 T) →
      ∫ t in (0 : ℝ)..T, |f t * g t| ≤
        Real.sqrt (∫ t in (0 : ℝ)..T, f t ^ 2) * Real.sqrt (∫ t in (0 : ℝ)..T, g t ^ 2) :=
    fun {f g} hf hg ↦ by
      have hi_f : IntervalIntegrable (fun t ↦ f t ^ 2) volume 0 T :=
        ((hf.pow 2).mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable
      have hi_g : IntervalIntegrable (fun t ↦ g t ^ 2) volume 0 T :=
        ((hg.pow 2).mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable
      have hi_fg : IntervalIntegrable (fun t ↦ |f t * g t|) volume 0 T :=
        (((hf.mul hg).abs).mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable
      set A := ∫ t in (0 : ℝ)..T, f t ^ 2
      set B_ := ∫ t in (0 : ℝ)..T, g t ^ 2
      set C := ∫ t in (0 : ℝ)..T, |f t * g t|
      have hA : 0 ≤ A := intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
      have hB : 0 ≤ B_ := intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
      have hC : 0 ≤ C := intervalIntegral.integral_nonneg hT fun _ _ ↦ abs_nonneg _
      have hq : ∀ s : ℝ, 0 ≤ s ^ 2 * A - 2 * s * C + B_ := fun s ↦ by
        have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, (s * |f t| - |g t|) ^ 2 :=
          intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
        have hexp : (fun t ↦ (s * |f t| - |g t|) ^ 2) =
            fun t ↦ s ^ 2 * f t ^ 2 - 2 * s * |f t * g t| + g t ^ 2 := by
          ext t; rw [abs_mul]; nlinarith [sq_abs (f t), sq_abs (g t)]
        rw [hexp, intervalIntegral.integral_add
            ((hi_f.const_mul (s ^ 2)).sub (hi_fg.const_mul (2 * s))) hi_g,
          intervalIntegral.integral_sub (hi_f.const_mul (s ^ 2)) (hi_fg.const_mul (2 * s)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
        exact hnn
      have hsq : C ^ 2 ≤ A * B_ := by
        by_cases hA0 : A = 0
        · by_contra hgt; push Not at hgt; rw [hA0, zero_mul] at hgt
          have hC_pos : 0 < C := by
            by_contra hle; push Not at hle
            rw [le_antisymm hle hC] at hgt; simp at hgt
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
  have hbound : ∀ n,
      |∫ t in (0 : ℝ)..T, (B.form (u n t) (u n t) (v t) - B.form (uLim t) (uLim t) (v t))| ≤
        2 * C_v * M * Real.sqrt (∫ t in (0 : ℝ)..T, ‖ι (u n t - uLim t)‖ ^ 2) := fun n ↦ by
    have hpt : ∀ t ∈ Icc (0 : ℝ) T,
        |B.form (u n t) (u n t) (v t) - B.form (uLim t) (uLim t) (v t)| ≤
          C_v * (‖ι (u n t - uLim t)‖ * ‖u n t‖) + C_v * (‖ι (u n t - uLim t)‖ * ‖uLim t‖) :=
      fun t ht ↦ by
        have hdiff : B.form (u n t) (u n t) (v t) - B.form (uLim t) (uLim t) (v t) =
            -B.form (u n t - uLim t) (v t) (u n t) - B.form (uLim t) (v t) (u n t - uLim t) := by
          have h1 := B.skew (u n t) (u n t) (v t)
          have h2 := B.skew (uLim t) (uLim t) (v t)
          have h3 : B.form (u n t) (v t) (u n t) - B.form (uLim t) (v t) (u n t) =
              B.form (u n t - uLim t) (v t) (u n t) := by
            rw [map_sub, sub_apply, sub_apply]
          have h4 : B.form (uLim t) (v t) (u n t) - B.form (uLim t) (v t) (uLim t) =
              B.form (uLim t) (v t) (u n t - uLim t) := by
            rw [map_sub]
          linarith
        rw [hdiff]
        have htri : |-B.form (u n t - uLim t) (v t) (u n t) -
              B.form (uLim t) (v t) (u n t - uLim t)| ≤
            |B.form (u n t - uLim t) (v t) (u n t)| + |B.form (uLim t) (v t) (u n t - uLim t)| := by
          have := abs_sub (-B.form (u n t - uLim t) (v t) (u n t))
            (B.form (uLim t) (v t) (u n t - uLim t))
          rwa [abs_neg] at this
        have ⟨hb1, hb2⟩ := htest_bd (u n t - uLim t) (u n t) t ht
        have ⟨_, hb3⟩ := htest_bd (u n t - uLim t) (uLim t) t ht
        linarith
    have hdc : ContinuousOn (fun t ↦ ‖ι (u n t - uLim t)‖) (Icc 0 T) :=
      (ι.continuous.comp_continuousOn ((hu_c n).sub huLim_c)).norm
    have hi_lhs : IntervalIntegrable
        (fun t ↦ |B.form (u n t) (u n t) (v t) - B.form (uLim t) (uLim t) (v t)|) volume 0 T := by
      have hc1 : ContinuousOn (fun t ↦ B.form (u n t) (u n t) (v t)) (Icc 0 T) :=
        ((B.form.continuous.comp_continuousOn (hu_c n)).clm_apply (hu_c n)).clm_apply hv_c
      have hc2 : ContinuousOn (fun t ↦ B.form (uLim t) (uLim t) (v t)) (Icc 0 T) :=
        ((B.form.continuous.comp_continuousOn huLim_c).clm_apply huLim_c).clm_apply hv_c
      exact (((hc1.sub hc2).abs).mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable
    have hi_r1 : IntervalIntegrable (fun t ↦ C_v * (‖ι (u n t - uLim t)‖ * ‖u n t‖)) volume 0 T :=
      ((continuousOn_const.mul (hdc.mul (hu_c n).norm)).mono
        (by rw [Set.uIcc_of_le hT])).intervalIntegrable
    have hi_r2 : IntervalIntegrable
        (fun t ↦ C_v * (‖ι (u n t - uLim t)‖ * ‖uLim t‖)) volume 0 T :=
      ((continuousOn_const.mul (hdc.mul huLim_c.norm)).mono
        (by rw [Set.uIcc_of_le hT])).intervalIntegrable
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun t ↦ B.form (u n t) (u n t) (v t) - B.form (uLim t) (uLim t) (v t)) hT
    have h2 := intervalIntegral.integral_mono_on (μ := volume) hT hi_lhs (hi_r1.add hi_r2) hpt
    rw [intervalIntegral.integral_add hi_r1 hi_r2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h2
    have hcs1 : ∫ t in (0 : ℝ)..T, ‖ι (u n t - uLim t)‖ * ‖u n t‖ ≤
        Real.sqrt (∫ t in (0 : ℝ)..T, ‖ι (u n t - uLim t)‖ ^ 2) * M := by
      have heq : (fun t ↦ |‖ι (u n t - uLim t)‖ * ‖u n t‖|) =
          fun t ↦ ‖ι (u n t - uLim t)‖ * ‖u n t‖ := by ext t; exact abs_of_nonneg (by positivity)
      have hc := hcs hdc (hu_c n).norm
      rw [heq] at hc
      exact hc.trans (mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_sqrt (hV_un n)).trans_eq (Real.sqrt_sq hM)) (Real.sqrt_nonneg _))
    have hcs2 : ∫ t in (0 : ℝ)..T, ‖ι (u n t - uLim t)‖ * ‖uLim t‖ ≤
        Real.sqrt (∫ t in (0 : ℝ)..T, ‖ι (u n t - uLim t)‖ ^ 2) * M := by
      have heq : (fun t ↦ |‖ι (u n t - uLim t)‖ * ‖uLim t‖|) =
          fun t ↦ ‖ι (u n t - uLim t)‖ * ‖uLim t‖ := by ext t; exact abs_of_nonneg (by positivity)
      have hc := hcs hdc huLim_c.norm
      rw [heq] at hc
      exact hc.trans (mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_sqrt hV_lim).trans_eq (Real.sqrt_sq hM)) (Real.sqrt_nonneg _))
    have hc1 := mul_le_mul_of_nonneg_left hcs1 hCv
    have hc2 := mul_le_mul_of_nonneg_left hcs2 hCv
    calc |∫ t in (0 : ℝ)..T, (B.form (u n t) (u n t) (v t) - B.form (uLim t) (uLim t) (v t))|
        ≤ ∫ t in (0 : ℝ)..T, |B.form (u n t) (u n t) (v t) - B.form (uLim t) (uLim t) (v t)| := h1
      _ ≤ C_v * (∫ t in (0 : ℝ)..T, ‖ι (u n t - uLim t)‖ * ‖u n t‖) +
            C_v * (∫ t in (0 : ℝ)..T, ‖ι (u n t - uLim t)‖ * ‖uLim t‖) := h2
      _ ≤ 2 * C_v * M * Real.sqrt (∫ t in (0 : ℝ)..T, ‖ι (u n t - uLim t)‖ ^ 2) := by linarith
  have hlim_rhs : Tendsto (fun n ↦
      2 * C_v * M * Real.sqrt (∫ t in (0 : ℝ)..T, ‖ι (u n t - uLim t)‖ ^ 2)) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n ↦ Real.sqrt (∫ t in (0 : ℝ)..T, ‖ι (u n t - uLim t)‖ ^ 2))
        atTop (𝓝 0) := by
      have := Real.continuous_sqrt.continuousAt.tendsto.comp hstrong
      simpa only [Function.comp_def, Real.sqrt_zero] using this
    simpa only [mul_zero] using hsqrt.const_mul (2 * C_v * M)
  have hsub_zero : Tendsto (fun n ↦
      (∫ t in (0 : ℝ)..T, B.form (u n t) (u n t) (v t)) -
        (∫ t in (0 : ℝ)..T, B.form (uLim t) (uLim t) (v t))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) hlim_rhs
    have hi1 : IntervalIntegrable (fun t ↦ B.form (u n t) (u n t) (v t)) volume 0 T :=
      ((((B.form.continuous.comp_continuousOn (hu_c n)).clm_apply (hu_c n)).clm_apply hv_c).mono
        (by rw [Set.uIcc_of_le hT])).intervalIntegrable
    have hi2 : IntervalIntegrable (fun t ↦ B.form (uLim t) (uLim t) (v t)) volume 0 T :=
      ((((B.form.continuous.comp_continuousOn huLim_c).clm_apply huLim_c).clm_apply hv_c).mono
        (by rw [Set.uIcc_of_le hT])).intervalIntegrable
    rw [Real.norm_eq_abs, ← intervalIntegral.integral_sub hi1 hi2]
    exact hbound n
  simpa only [sub_add_cancel, zero_add] using hsub_zero.add_const
    (∫ t in (0 : ℝ)..T, B.form (uLim t) (uLim t) (v t))

/-- **Weak lower semicontinuity of the `L²(0, T; V)` norm** (yields the exact Leray–Hopf
energy inequality in the limit `n → ∞`). -/
@[main_result, cite temam1997 "Chapter III, Theorem 3.1" (relation := adapted)]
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

end ConvectionLimitAndEnergyLSC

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

/-- **Global existence & exact energy bound on `[0, 10]`** for the nonlinear 3-mode Fourier triad
Navier–Stokes ODE with unit viscosity and periodic forcing `f(t) = (sin t, cos t, 0)`. -/
@[main_result, cite temam1997 "Chapter III, Theorem 3.1" (relation := adapted)]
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
