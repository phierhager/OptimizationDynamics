/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.LinearQuadratic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import OptimizationDynamics.Meta.Provenance

/-!
# Original L² control values for a first-order mean-field model

Every native L² control on the original interval constructs an absolutely
continuous state solving `x′ = a` almost everywhere. Native uniqueness compares
against every original absolutely continuous state with that ODE and initial
condition. The original cost is integrated kinetic energy plus a quadratic
terminal distance to a prescribed population mean.

The existing quadratic-tracking theorem computes an exact cost-gap identity,
a unique actual optimal control and an attained value. Its native time and
space derivatives verify the original first-order HJB equation. Nonnegative
terminal weight and duration include zero-weight and zero-duration cases.
Mean-field consistency and law differentiation are separate developments.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace OptimizationDynamics.MeanFieldLQ
/-- All original native real L² controls on the actual Lebesgue interval [0,h]. -/
abbrev Control (h : ℝ) := Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) h))
/-- The native constant time control, including the zero-duration L² class. -/
def constantControl (h v : ℝ) : Control h := Lp.const 2 _ v
/-- The native bounded temporal integral, constructed from the actual constant-one control. -/
def totalControl (h : ℝ) : Control h →L[ℝ] ℝ := innerSL ℝ (constantControl h 1)

/-- The native bounded functional is exactly the original time-control integral. -/
@[folklore]
theorem totalControl_apply (h : ℝ) (a : Control h) :
    totalControl h a = ∫ s, a s ∂(volume.restrict (Icc (0 : ℝ) h)) := by
  rw [totalControl, innerSL_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 (volume.restrict (Icc (0 : ℝ) h)) (1 : ℝ)] with s hs
  simp only [constantControl] at hs ⊢
  simp only [hs, Function.const_apply, Real.inner_apply, one_mul]

/-- The original constant-control integral is duration times amplitude. -/
@[folklore]
theorem totalControl_constant {h : ℝ} (hh : 0 ≤ h) (v : ℝ) :
    totalControl h (constantControl h v) = h * v := by
  rw [totalControl_apply]
  have he : (∫ s, constantControl h v s ∂(volume.restrict (Icc (0 : ℝ) h))) =
      ∫ _ : ℝ, v ∂(volume.restrict (Icc (0 : ℝ) h)) := by
    exact integral_congr_ae (Lp.coeFn_const 2 _ v)
  rw [he]
  simp [Measure.real, Real.volume_Icc, hh]

/-- The actual constant-control construction is real linear in amplitude. -/
@[folklore]
theorem constantControl_smul (h v : ℝ) :
    constantControl h v = v • constantControl h 1 := by
  simpa only [constantControl, Lp.constₗ_apply, smul_eq_mul, mul_one] using
    (Lp.constₗ 2 (volume.restrict (Icc (0 : ℝ) h)) ℝ).map_smul v (1 : ℝ)

/-- Native L² pairing with a constant control computes its amplitude times the temporal
integral. -/
@[folklore]
theorem inner_constantControl (h v : ℝ) (a : Control h) :
    inner ℝ (constantControl h v) a = v * totalControl h a := by
  rw [constantControl_smul, real_inner_smul_left]
  rfl

/-- The squared native L² norm of a constant control is duration times squared amplitude. -/
@[folklore]
theorem norm_constantControl_sq {h : ℝ} (hh : 0 ≤ h) (v : ℝ) :
    ‖constantControl h v‖ ^ 2 = h * v ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_constantControl, totalControl_constant hh]
  ring

/-- The actual physical state obtained by integrating the original native L² time control. -/
def trajectory (h x : ℝ) (a : Control h) (s : ℝ) : ℝ := x + ∫ r in 0..s, a r

/-- Every original time control constructs the prescribed physical initial state. -/
@[folklore]
theorem trajectory_initial (h x : ℝ) (a : Control h) : trajectory h x a 0 = x := by
  simp [trajectory]

/-- Native L² time controls have original physical interval integrability. -/
@[folklore]
theorem control_intervalIntegrable {h : ℝ} (hh : 0 ≤ h) (a : Control h) :
    IntervalIntegrable a volume 0 h := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hh).mpr
  exact (Lp.memLp a).integrable (by norm_num)

/-- Every original L² control constructs a state solving its original ODE almost everywhere on
the physical horizon. -/
@[main_result, folklore]
theorem trajectory_hasDerivAt_ae {h : ℝ} (hh : 0 ≤ h) (x : ℝ) (a : Control h) :
    ∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) h → HasDerivAt (trajectory h x a) (a s) s := by
  filter_upwards [(control_intervalIntegrable hh a).ae_hasDerivAt_integral] with s hs
  intro hmem
  exact (hs (by simpa only [uIcc_of_le hh] using hmem) 0
    (by simpa only [uIcc_of_le hh] using (show (0 : ℝ) ∈ Icc 0 h from ⟨le_rfl, hh⟩))).const_add x

/-- The actual terminal state equals the initial state plus the bounded temporal integral. -/
@[folklore]
theorem trajectory_terminal {h : ℝ} (hh : 0 ≤ h) (x : ℝ) (a : Control h) :
    trajectory h x a h = x + totalControl h a := by
  rw [trajectory, totalControl_apply, intervalIntegral.integral_of_le hh,
    integral_Icc_eq_integral_Ioc]

/-- The original integrated kinetic energy and quadratic terminal population-mean tracking cost. -/
def controlCost (c h x m : ℝ) (a : Control h) : ℝ :=
  (1 / 2 : ℝ) * (∫ s, a s ^ 2 ∂(volume.restrict (Icc (0 : ℝ) h))) +
    c / 2 * (trajectory h x a h - m) ^ 2

/-- The actual integrated kinetic energy is the native squared L² norm, with the original
terminal state explicitly computed. -/
@[folklore]
theorem controlCost_eq {h : ℝ} (hh : 0 ≤ h) (c x m : ℝ) (a : Control h) :
    controlCost c h x m a = (1 / 2 : ℝ) * ‖a‖ ^ 2 +
      c / 2 * (x + totalControl h a - m) ^ 2 := by
  rw [controlCost, trajectory_terminal hh]
  have he : (∫ s, a s ^ 2 ∂(volume.restrict (Icc (0 : ℝ) h))) = ‖a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [Real.inner_apply, pow_two]
  rw [he]

/-- The actual terminal-weighted temporal integral as a bounded real observation map. -/
def trackingMap (c h : ℝ) : Control h →L[ℝ] ℝ := Real.sqrt c • totalControl h

/-- The original kinetic and terminal costs equal the existing quadratic-tracking functional
with a computed temporal observation map. -/
@[folklore]
theorem controlCost_tracking {c h : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h) (x m : ℝ) :
    controlCost c h x m = OptimalControl.trackingObjective (trackingMap c h)
      (-Real.sqrt c * (x - m)) 1 := by
  funext a
  rw [controlCost_eq hh]
  simp only [OptimalControl.trackingObjective, trackingMap, smul_apply, smul_eq_mul,
    Real.norm_eq_abs, sq_abs]
  have hs := Real.sq_sqrt hc
  nlinarith [sq_nonneg (Real.sqrt c * (x - m + totalControl h a))]

/-- The computed scalar Riccati coefficient of the original finite-horizon problem. -/
def riccati (c h : ℝ) : ℝ := c / (1 + c * h)
/-- The computed finite-horizon value, proved below to be the attained original control value. -/
def value (c h x m : ℝ) : ℝ := riccati c h / 2 * (x - m) ^ 2
/-- The constructed native constant optimal control from the original horizon, terminal weight,
initial state and terminal population mean. -/
def optimalControl (c h x m : ℝ) : Control h :=
  constantControl h (-riccati c h * (x - m))

/-- Nonnegative original weight and physical duration imply strict positivity of the computed
denominator. -/
@[folklore]
theorem denominator_pos {c h : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h) : 0 < 1 + c * h := by
  positivity

/-- The actual constructed control satisfies its computed original tracking normal equation. -/
@[folklore]
theorem optimalControl_normal_equation {c h : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h) (x m : ℝ) :
    c * (x + totalControl h (optimalControl c h x m) - m) - riccati c h * (x - m) = 0 := by
  rw [optimalControl, totalControl_constant hh, riccati]
  field_simp [ne_of_gt (denominator_pos hc hh)]
  ring

/-- The actual native adjoint tracking gradient at a constant control is computed from original
physical data. -/
@[folklore]
theorem trackingGradient_constant {c h : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h)
    (x m k : ℝ) :
    OptimalControl.trackingGradient (trackingMap c h) (-Real.sqrt c * (x - m)) 1
      (constantControl h k) = constantControl h (c * (x + h * k - m) + k) := by
  apply ext_inner_right ℝ
  intro a
  rw [OptimalControl.trackingGradient, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left, inner_constantControl, one_smul,
    inner_constantControl]
  simp only [trackingMap, smul_apply, smul_eq_mul, Real.inner_apply,
    totalControl_constant hh]
  have hs : (Real.sqrt c * (h * k) - -Real.sqrt c * (x - m)) *
      (Real.sqrt c * totalControl h a) = c * (x + h * k - m) * totalControl h a := by
    calc
      _ = (Real.sqrt c) ^ 2 * (x + h * k - m) * totalControl h a := by ring
      _ = _ := by rw [Real.sq_sqrt hc]
  linarith only [hs]

/-- The actual constructed optimal control has zero native tracking gradient. -/
@[folklore]
theorem trackingGradient_optimal {c h : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h) (x m : ℝ) :
    OptimalControl.trackingGradient (trackingMap c h) (-Real.sqrt c * (x - m)) 1
      (optimalControl c h x m) = 0 := by
  rw [optimalControl, trackingGradient_constant hc hh]
  have he := optimalControl_normal_equation hc hh x m
  rw [optimalControl, totalControl_constant hh] at he
  rw [show c * (x + h * (-riccati c h * (x - m)) - m) +
    (-riccati c h * (x - m)) = 0 by linarith only [he]]
  exact map_zero _

/-- The original cost of the constructed control is exactly the computed value. -/
@[folklore]
theorem controlCost_optimal {c h : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h) (x m : ℝ) :
    controlCost c h x m (optimalControl c h x m) = value c h x m := by
  rw [controlCost_eq hh, optimalControl, norm_constantControl_sq hh,
    totalControl_constant hh, value, riccati]
  field_simp [ne_of_gt (denominator_pos hc hh)]
  ring

/-- The original cost gap is an exact sum of nonnegative squared temporal and native L² control
displacements. -/
@[main_result, folklore]
theorem controlCost_gap {c h : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h)
    (x m : ℝ) (a : Control h) :
    controlCost c h x m a - value c h x m =
      c / 2 * (totalControl h (a - optimalControl c h x m)) ^ 2 +
        (1 / 2 : ℝ) * ‖a - optimalControl c h x m‖ ^ 2 := by
  have he := OptimalControl.trackingObjective_expansion (trackingMap c h)
    (-Real.sqrt c * (x - m)) 1 (optimalControl c h x m) a
  rw [← controlCost_tracking hc hh x m, controlCost_optimal hc hh,
    trackingGradient_optimal hc hh] at he
  simp only [inner_zero_left, add_zero, trackingMap, smul_apply, smul_eq_mul,
    Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hc] at he
  linarith only [he]

/-- The computed value bounds the original cost of every native L² time control. -/
@[folklore]
theorem controlCost_minimal {c h : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h)
    (x m : ℝ) (a : Control h) : value c h x m ≤ controlCost c h x m a := by
  have he := controlCost_gap hc hh x m a
  have h₁ : 0 ≤ c / 2 * (totalControl h (a - optimalControl c h x m)) ^ 2 := by positivity
  have h₂ : 0 ≤ (1 / 2 : ℝ) * ‖a - optimalControl c h x m‖ ^ 2 := by positivity
  linarith only [he, h₁, h₂]

/-- Exactly the constructed native control attains the original value, including zero weight or
zero duration. -/
@[folklore]
theorem controlCost_eq_value_iff {c h : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h)
    (x m : ℝ) (a : Control h) :
    controlCost c h x m a = value c h x m ↔ a = optimalControl c h x m := by
  constructor
  · intro ha
    have he := controlCost_gap hc hh x m a
    have hn : 0 ≤ c / 2 * (totalControl h (a - optimalControl c h x m)) ^ 2 := by positivity
    have hz : ‖a - optimalControl c h x m‖ = 0 := by
      nlinarith [sq_nonneg ‖a - optimalControl c h x m‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  · rintro rfl
    exact controlCost_optimal hc hh x m

/-- Original nonnegative terminal weight and duration construct a unique actual optimum over the
entire native L² control space. -/
@[main_result, folklore]
theorem exists_unique_optimalControl {c h : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h) (x m : ℝ) :
    ∃! a : Control h, ∀ b : Control h, controlCost c h x m a ≤ controlCost c h x m b := by
  refine ⟨optimalControl c h x m, fun b ↦ ?_, fun a ha ↦ ?_⟩
  · rw [controlCost_optimal hc hh]
    exact controlCost_minimal hc hh x m b
  · apply (controlCost_eq_value_iff hc hh x m a).mp
    exact le_antisymm (by simpa only [controlCost_optimal hc hh] using ha (optimalControl c h x m))
      (controlCost_minimal hc hh x m a)

/-- The physical trajectory of a native constant control is computed throughout the original
horizon. -/
@[folklore]
theorem trajectory_constant {h s : ℝ} (hs : 0 ≤ s) (sh : s ≤ h) (x k : ℝ) :
    trajectory h x (constantControl h k) s = x + s * k := by
  rw [trajectory]
  have ha : ∀ᵐ r ∂volume, r ∈ Icc (0 : ℝ) h → constantControl h k r = k :=
    (ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_const 2 _ k)
  have he : (∫ r in 0..s, constantControl h k r) = ∫ _ in (0 : ℝ)..s, k := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ha] with r hr hmem
    rw [uIoc_of_le hs] at hmem
    exact hr ⟨hmem.1.le, hmem.2.trans sh⟩
  rw [he, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]

/-- The actual scalar Riccati coefficient satisfies its computed original differential equation. -/
@[folklore]
theorem hasDerivAt_riccati {c h : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h) :
    HasDerivAt (riccati c) (-(riccati c h) ^ 2) h := by
  have he := (hasDerivAt_const h c).div
    (((hasDerivAt_id h).const_mul c).const_add 1) (ne_of_gt (denominator_pos hc hh))
  convert! he using 1
  simp only [riccati, id_eq, zero_mul, zero_sub, mul_one, div_pow]
  ring

/-- The original integral state has native absolute continuity on its physical horizon. -/
@[folklore]
theorem trajectory_absolutelyContinuous {h : ℝ} (hh : 0 ≤ h) (x : ℝ) (a : Control h) :
    AbsolutelyContinuousOnInterval (trajectory h x a) 0 h := by
  have hp := (control_intervalIntegrable hh a).absolutelyContinuousOnInterval_intervalIntegral
    (c := 0) (by simp)
  convert! (isometry_add_left x).lipschitzWith.comp_absolutelyContinuousOnInterval hp using 1

/-- Every original absolutely continuous state with the same initial condition and original
almost-everywhere ODE equals the constructed state throughout the physical horizon. -/
@[main_result, folklore]
theorem trajectory_unique {h : ℝ} (hh : 0 ≤ h) (x : ℝ) (a : Control h)
    {y : ℝ → ℝ} (hy : AbsolutelyContinuousOnInterval y 0 h) (hy0 : y 0 = x)
    (hdy : ∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) h → HasDerivAt y (a s) s) :
    ∀ s ∈ Icc (0 : ℝ) h, y s = trajectory h x a s := by
  have hd : ∀ᵐ s ∂volume, s ∈ uIcc (0 : ℝ) h →
      HasDerivAt (fun r ↦ y r - trajectory h x a r) 0 s := by
    filter_upwards [hdy, trajectory_hasDerivAt_ae hh x a] with s hs ht hmem
    rw [uIcc_of_le hh] at hmem
    convert! (hs hmem).sub (ht hmem) using 1
    simp
  obtain ⟨C, hC⟩ := (hy.sub (trajectory_absolutelyContinuous hh x a)).const_of_ae_hasDerivAt_zero hd
  have hc : C = 0 := by
    have he := hC 0 (by simp)
    simpa only [Pi.sub_apply, hy0, trajectory_initial, sub_self] using he.symm
  intro s hs
  have he := hC s (by simpa only [uIcc_of_le hh] using hs)
  simpa only [Pi.sub_apply, hc, sub_eq_zero] using he

/-- The attained value compares against every native L² control and every original absolutely
continuous state satisfying its initial condition and ODE. -/
@[main_result, folklore]
theorem value_le_original_cost {c h : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h)
    (x m : ℝ) (a : Control h) {y : ℝ → ℝ}
    (hy : AbsolutelyContinuousOnInterval y 0 h) (hy0 : y 0 = x)
    (hdy : ∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) h → HasDerivAt y (a s) s) :
    value c h x m ≤
      (1 / 2 : ℝ) * (∫ s, a s ^ 2 ∂(volume.restrict (Icc (0 : ℝ) h))) +
        c / 2 * (y h - m) ^ 2 := by
  rw [trajectory_unique hh x a hy hy0 hdy h ⟨hh, le_rfl⟩]
  exact controlCost_minimal hc hh x m a

/-- The native spatial derivative of the original attained control value is computed. -/
@[folklore]
theorem hasDerivAt_value_space (c h x m : ℝ) :
    HasDerivAt (fun z ↦ value c h z m) (riccati c h * (x - m)) x := by
  have he := (((hasDerivAt_id x).sub_const m).pow 2).const_mul (riccati c h / 2)
  convert! he using 1
  simp only [id_eq]
  ring

/-- The native backward-time derivative of the original attained control value is computed. -/
@[folklore]
theorem hasDerivAt_value_time {c T t : ℝ} (hc : 0 ≤ c) (ht : t ≤ T) (x m : ℝ) :
    HasDerivAt (fun s ↦ value c (T - s) x m)
      ((riccati c (T - t)) ^ 2 / 2 * (x - m) ^ 2) t := by
  have he := (((hasDerivAt_riccati hc (sub_nonneg.mpr ht)).comp t
    ((hasDerivAt_id t).const_sub T)).div_const 2).mul_const ((x - m) ^ 2)
  convert! he using 1
  ring

/-- The actual attained original control value solves its first-order Hamilton–Jacobi equation
on the physical time domain. -/
@[main_result, folklore]
theorem hamilton_jacobi {c T t : ℝ} (hc : 0 ≤ c) (ht : t ≤ T) (x m : ℝ) :
    deriv (fun s ↦ value c (T - s) x m) t -
      (1 / 2 : ℝ) * (deriv (fun z ↦ value c (T - t) z m) x) ^ 2 = 0 := by
  rw [(hasDerivAt_value_time hc ht x m).deriv, (hasDerivAt_value_space c (T - t) x m).deriv]
  ring

/-- Zero remaining duration recovers the original quadratic terminal population-mean cost. -/
@[folklore]
theorem value_terminal (c x m : ℝ) : value c 0 x m = c / 2 * (x - m) ^ 2 := by
  simp [value, riccati]

/-- The original pointwise running cost plus state drift paired with the value gradient. -/
def controlHamiltonian (p a : ℝ) : ℝ := a ^ 2 / 2 + p * a

/-- The original pointwise Hamiltonian gap is a computed nonnegative square. -/
@[folklore]
theorem controlHamiltonian_gap (p a : ℝ) :
    controlHamiltonian p a - (-(1 / 2 : ℝ) * p ^ 2) = (1 / 2 : ℝ) * (a + p) ^ 2 := by
  unfold controlHamiltonian
  ring

/-- The original real action Hamiltonian has its actual attained global minimum. -/
@[folklore]
theorem controlHamiltonian_isLeast (p : ℝ) :
    IsLeast (range (controlHamiltonian p)) (-(1 / 2 : ℝ) * p ^ 2) := by
  refine ⟨⟨-p, ?_⟩, ?_⟩
  · unfold controlHamiltonian
    ring
  · rintro r ⟨a, rfl⟩
    have he := controlHamiltonian_gap p a
    nlinarith only [he, sq_nonneg (a + p)]

/-- The actual attained control value solves HJB with the infimum of its original action
Hamiltonian, whose minimum is constructed rather than supplied. -/
@[folklore]
theorem hamilton_jacobi_infimum {c T t : ℝ} (hc : 0 ≤ c) (ht : t ≤ T) (x m : ℝ) :
    deriv (fun s ↦ value c (T - s) x m) t +
      sInf (range (controlHamiltonian (deriv (fun z ↦ value c (T - t) z m) x))) = 0 := by
  rw [(controlHamiltonian_isLeast _).csInf_eq]
  have he := hamilton_jacobi hc ht x m
  linarith only [he]

end OptimizationDynamics.MeanFieldLQ
