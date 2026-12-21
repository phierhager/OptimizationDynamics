/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.WienerEulerIntegrals
public import OptimizationDynamics.Probability.WienerIntervals
import Mathlib.Tactic.NormNum.RealSqrt
/-! # Explicit continuous original Euler paths and native integral realization -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped NNReal ENNReal Topology

namespace OptimizationDynamics

/-- Explicit continuous Euler states from the raw original-coordinate recursion.
Each frozen coefficient multiplies its own clipped time or Brownian increment. -/
noncomputable def wienerEulerContinuousState (b σ : ℝ → ℝ) (h : ℝ≥0) (x₀ : ℝ) :
    ℕ → ℝ≥0 → C(ℝ≥0, ℝ) → ℝ
  | 0, _, _ => x₀
  | n + 1, t, ω => wienerEulerContinuousState b σ h x₀ n t ω +
      b (wienerEulerState b σ h x₀ n ω) *
        (((min (wienerEulerTime h (n + 1)) t : ℝ≥0) : ℝ) -
          ((min (wienerEulerTime h n) t : ℝ≥0) : ℝ)) +
      σ (wienerEulerState b σ h x₀ n ω) *
        (ω (min (wienerEulerTime h (n + 1)) t) - ω (min (wienerEulerTime h n) t))

/-- Every explicit original Euler path is continuous, for arbitrary real coefficients. -/
theorem wienerEulerContinuousState_continuous (b σ : ℝ → ℝ) (h : ℝ≥0) (x₀ : ℝ)
    (N : ℕ) (ω : C(ℝ≥0, ℝ)) : Continuous (fun t ↦ wienerEulerContinuousState b σ h x₀ N t ω) := by
  induction N with
  | zero => exact continuous_const
  | succ N ih =>
    simp only [wienerEulerContinuousState]
    fun_prop

/-- Once its final cell is complete, the explicit Euler path equals the final raw state. -/
theorem wienerEulerContinuousState_tail (b σ : ℝ → ℝ) (h : ℝ≥0) (x₀ : ℝ)
    (N : ℕ) (ω : C(ℝ≥0, ℝ)) (t : ℝ≥0) (hNt : wienerEulerTime h N ≤ t) :
    wienerEulerContinuousState b σ h x₀ N t ω = wienerEulerState b σ h x₀ N ω := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have hNt' := (wienerEulerTime_mono h (Nat.le_succ N)).trans hNt
    rw [wienerEulerContinuousState, ih hNt', min_eq_left hNt, min_eq_left hNt']
    have hstep : ((wienerEulerTime h (N + 1) : ℝ≥0) : ℝ) -
        (wienerEulerTime h N : ℝ) = (h : ℝ) := by
      rw [wienerEulerTime_succ, NNReal.coe_add]
      ring
    rw [hstep, wienerEulerState]
    ring

/-- The explicit continuous Euler process agrees pointwise with every original grid state. -/
theorem wienerEulerContinuousState_grid (b σ : ℝ → ℝ) (h : ℝ≥0) (x₀ : ℝ)
    (N k : ℕ) (hkN : k ≤ N) (ω : C(ℝ≥0, ℝ)) :
    wienerEulerContinuousState b σ h x₀ N (wienerEulerTime h k) ω =
      wienerEulerState b σ h x₀ k ω := by
  induction N with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    rfl
  | succ N ih =>
    by_cases hk : k ≤ N
    · have hkn := wienerEulerTime_mono h hk
      have hkn1 := wienerEulerTime_mono h (hk.trans (Nat.le_succ N))
      rw [wienerEulerContinuousState, min_eq_right hkn1, min_eq_right hkn]
      simpa only [sub_self, mul_zero, add_zero] using ih hk
    · have heq : k = N + 1 := by omega
      subst k
      exact wienerEulerContinuousState_tail b σ h x₀ (N + 1) ω _ le_rfl

/-- Borel coefficients give actual past measurability of every explicit Euler slice. -/
theorem wienerEulerContinuousState_stronglyAdapted {b σ : ℝ → ℝ}
    (hb : Measurable b) (hσ : Measurable σ) (h : ℝ≥0) (x₀ : ℝ) (N : ℕ) :
    StronglyAdapted wienerFiltration (wienerEulerContinuousState b σ h x₀ N) := by
  induction N with
  | zero => intro t; exact stronglyMeasurable_const
  | succ N ih =>
    intro t
    by_cases hNt : wienerEulerTime h N ≤ t
    · have hZ : StronglyMeasurable[wienerFiltration t] (wienerEulerState b σ h x₀ N) :=
        (wienerEulerState_measurable hb hσ h x₀ N).stronglyMeasurable.mono
          (wienerFiltration.mono hNt)
      have hW1 : StronglyMeasurable[wienerFiltration t]
          (fun ω : C(ℝ≥0, ℝ) ↦ ω (min (wienerEulerTime h (N + 1)) t)) :=
        (isFilteredPreBrownian_wienerMeasure.stronglyAdapted _).mono
          (wienerFiltration.mono (min_le_right _ _))
      have hW0 : StronglyMeasurable[wienerFiltration t]
          (fun ω : C(ℝ≥0, ℝ) ↦ ω (min (wienerEulerTime h N) t)) :=
        (isFilteredPreBrownian_wienerMeasure.stronglyAdapted _).mono
          (wienerFiltration.mono (min_le_right _ _))
      let : MeasurableSpace C(ℝ≥0, ℝ) := wienerFiltration t
      exact ((ih t).add ((hb.comp hZ.measurable).stronglyMeasurable.mul_const _)).add
        ((hσ.comp hZ.measurable).stronglyMeasurable.mul (hW1.sub hW0))
    · have htN : t ≤ wienerEulerTime h N := (lt_of_not_ge hNt).le
      have htN1 := htN.trans (wienerEulerTime_mono h (Nat.le_succ N))
      simpa only [wienerEulerContinuousState, min_eq_right htN1, min_eq_right htN,
        sub_self, mul_zero, add_zero] using ih t

/-- The explicit continuous Euler process is predictable in the original
coordinate filtration, already for arbitrary Borel coefficients. -/
theorem wienerEulerContinuousState_predictable {b σ : ℝ → ℝ}
    (hb : Measurable b) (hσ : Measurable σ) (h : ℝ≥0) (x₀ : ℝ) (N : ℕ) :
    IsStronglyPredictable wienerFiltration (wienerEulerContinuousState b σ h x₀ N) := by
  apply (wienerEulerContinuousState_stronglyAdapted
    hb hσ h x₀ N).isStronglyPredictable_of_leftContinuous
  exact fun ω _ ↦ (wienerEulerContinuousState_continuous b σ h x₀ N ω).continuousWithinAt

/-- Constant nonzero drift and diffusion telescope to the exact original clipped path. -/
theorem wienerEulerContinuousState_const (b σ : ℝ) (h : ℝ≥0) (x₀ : ℝ) (N : ℕ)
    (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) :
    wienerEulerContinuousState (fun _ ↦ b) (fun _ ↦ σ) h x₀ N t ω =
      x₀ + b * ((min (wienerEulerTime h N) t : ℝ≥0) : ℝ) +
        σ * (ω (min (wienerEulerTime h N) t) - ω 0) := by
  induction N with
  | zero => simp [wienerEulerContinuousState, wienerEulerTime]
  | succ N ih => rw [wienerEulerContinuousState, ih]; ring

/-- Restriction to the entire original time band preserves the native predictable class. -/
theorem wienerBandIntegrand_full (T : ℝ≥0)
    (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    wienerBandIntegrand T 0 T φ = φ := by
  apply Lp.ext
  filter_upwards [wienerBandIntegrand_ae T 0 T zero_le φ,
    MathFin.FilteredIto.CommonPredictable.ae_fst_mem_Ioc_trimMeasureT
      (μ := wienerMeasure) T wienerFiltration] with z hz ht
  rw [hz]
  exact Set.indicator_of_mem
    (show z ∈ Set.Ioc 0 T ×ˢ (Set.univ : Set C(ℝ≥0, ℝ)) from ⟨ht, Set.mem_univ _⟩) _

/-- The native original Ito realization of the frozen actual Euler coefficients. -/
noncomputable def wienerEulerInterpolation (T : ℝ≥0) {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (h : ℝ≥0) (x₀ : ℝ) (N : ℕ)
    (hNT : wienerEulerTime h N ≤ T) : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ :=
  wienerItoProcess T x₀ (wienerEulerIntegrand T hb hσ h x₀ N hNT hb)
    (wienerEulerIntegrand T hb hσ h x₀ N hNT hσ)

/-- Appending a grid cell appends its actual frozen predictable coefficient class. -/
theorem wienerEulerIntegrand_succ (T : ℝ≥0) {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (h : ℝ≥0) (x₀ : ℝ) (N : ℕ)
    (hN1T : wienerEulerTime h (N + 1) ≤ T) {g : ℝ → ℝ} {Lg : ℝ≥0}
    (hg : LipschitzWith Lg g) :
    wienerEulerIntegrand T hb hσ h x₀ (N + 1) hN1T hg =
      wienerEulerIntegrand T hb hσ h x₀ N
        ((wienerEulerTime_mono h (Nat.le_succ N)).trans hN1T) hg +
      wienerEulerCoefficientStep T hb hσ h x₀ N hN1T hg := by
  unfold wienerEulerIntegrand
  rw [Fin.sum_univ_castSucc]
  rfl

/-- The actual frozen drift step has its clipped time-increment formula at every prefix. -/
theorem wienerEulerCoefficientStep_drift_process (T : ℝ≥0) {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (h : ℝ≥0) (x₀ : ℝ) (n : ℕ)
    (hnT : wienerEulerTime h (n + 1) ≤ T) {g : ℝ → ℝ} {Lg : ℝ≥0}
    (hg : LipschitzWith Lg g) :
    ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      wienerDriftProcess T (wienerEulerCoefficientStep T hb hσ h x₀ n hnT hg) t ω =
        g (wienerEulerState b σ h x₀ n ω) *
          (((min (wienerEulerTime h (n + 1)) t : ℝ≥0) : ℝ) -
            ((min (wienerEulerTime h n) t : ℝ≥0) : ℝ)) := by
  exact wienerStepIntegrand_drift_process T (wienerEulerTime h n)
    (wienerEulerTime h (n + 1)) (wienerEulerTime_mono h (Nat.le_succ n)) hnT
    (fun ω ↦ g (wienerEulerState b σ h x₀ n ω))
    (hg.continuous.measurable.comp
      (wienerEulerState_measurable hb.continuous.measurable hσ.continuous.measurable h x₀ n))
    (wiener_lipschitz_comp_moments hg
      ((wienerEulerState_measurable hb.continuous.measurable hσ.continuous.measurable
        h x₀ n).stronglyMeasurable.mono (wienerFiltration.le _))
      (wienerEulerState_memLp hb hσ h x₀ n)).1

/-- The actual frozen stochastic step has its clipped original-coordinate formula. -/
theorem wienerEulerCoefficientStep_integral_process (T : ℝ≥0) {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (h : ℝ≥0) (x₀ : ℝ) (n : ℕ)
    (hnT : wienerEulerTime h (n + 1) ≤ T) {g : ℝ → ℝ} {Lg : ℝ≥0}
    (hg : LipschitzWith Lg g) :
    ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      wienerItoIntegralProcess T (wienerEulerCoefficientStep T hb hσ h x₀ n hnT hg) t ω =
        g (wienerEulerState b σ h x₀ n ω) *
          (ω (min (wienerEulerTime h (n + 1)) t) - ω (min (wienerEulerTime h n) t)) := by
  exact wienerStepIntegrand_process T (wienerEulerTime h n)
    (wienerEulerTime h (n + 1)) (wienerEulerTime_mono h (Nat.le_succ n)) hnT
    (fun ω ↦ g (wienerEulerState b σ h x₀ n ω))
    (hg.continuous.measurable.comp
      (wienerEulerState_measurable hb.continuous.measurable hσ.continuous.measurable h x₀ n))
    (wiener_lipschitz_comp_moments hg
      ((wienerEulerState_measurable hb.continuous.measurable hσ.continuous.measurable
        h x₀ n).stronglyMeasurable.mono (wienerFiltration.le _))
      (wienerEulerState_memLp hb hσ h x₀ n)).1

/-- The native frozen-coefficient Ito realization equals the explicit raw Euler process
at every original time slice. -/
theorem wienerEulerInterpolation_eq_continuousState_slice (T : ℝ≥0) {b σ : ℝ → ℝ}
    {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ)
    (h : ℝ≥0) (x₀ : ℝ) (N : ℕ) (hNT : wienerEulerTime h N ≤ T)
    (t : ℝ≥0) (ht : t ≤ T) :
    wienerEulerInterpolation T hb hσ h x₀ N hNT t =ᵐ[wienerMeasure]
      wienerEulerContinuousState b σ h x₀ N t := by
  induction N with
  | zero =>
    have hb0 : wienerEulerIntegrand T hb hσ h x₀ 0 hNT hb = 0 := by
      simp [wienerEulerIntegrand]
    have hs0 : wienerEulerIntegrand T hb hσ h x₀ 0 hNT hσ = 0 := by
      simp [wienerEulerIntegrand]
    filter_upwards [wienerDriftProcess_zero_ae T t ht,
      wienerItoIntegralProcess_zero T] with ω hd hm
    change x₀ + wienerDriftProcess T (wienerEulerIntegrand T hb hσ h x₀ 0 hNT hb) t ω +
      wienerItoIntegralProcess T (wienerEulerIntegrand T hb hσ h x₀ 0 hNT hσ) t ω = x₀
    rw [hb0, hs0, hd, hm t ht]
    ring
  | succ N ih =>
    have hNT' := (wienerEulerTime_mono h (Nat.le_succ N)).trans hNT
    let Fd := wienerEulerIntegrand T hb hσ h x₀ N hNT' hb
    let Fn := wienerEulerIntegrand T hb hσ h x₀ N hNT' hσ
    let Sd := wienerEulerCoefficientStep T hb hσ h x₀ N hNT hb
    let Sn := wienerEulerCoefficientStep T hb hσ h x₀ N hNT hσ
    have hdsplit := wienerEulerIntegrand_succ T hb hσ h x₀ N hNT hb
    have hnsplit := wienerEulerIntegrand_succ T hb hσ h x₀ N hNT hσ
    filter_upwards [ih hNT', wienerDriftProcess_add_ae T Fd Sd t ht,
      wienerItoIntegralProcess_add_ae T Fn Sn t ht,
      wienerEulerCoefficientStep_drift_process T hb hσ h x₀ N hNT hb,
      wienerEulerCoefficientStep_integral_process T hb hσ h x₀ N hNT hσ]
      with ω hi hdadd hnadd hdstep hnstep
    change x₀ + wienerDriftProcess T
      (wienerEulerIntegrand T hb hσ h x₀ (N + 1) hNT hb) t ω +
      wienerItoIntegralProcess T
        (wienerEulerIntegrand T hb hσ h x₀ (N + 1) hNT hσ) t ω = _
    change x₀ + wienerDriftProcess T Fd t ω + wienerItoIntegralProcess T Fn t ω =
      wienerEulerContinuousState b σ h x₀ N t ω at hi
    rw [hdsplit, hnsplit, hdadd, hnadd, hdstep t ht, hnstep t ht,
      wienerEulerContinuousState]
    linarith

/-- Native and explicit original continuous Euler processes agree up to
indistinguishability on the whole horizon. -/
theorem wienerEulerInterpolation_eq_continuousState (T : ℝ≥0) {b σ : ℝ → ℝ}
    {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ)
    (h : ℝ≥0) (x₀ : ℝ) (N : ℕ) (hNT : wienerEulerTime h N ≤ T) :
    ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      wienerEulerInterpolation T hb hσ h x₀ N hNT t ω =
        wienerEulerContinuousState b σ h x₀ N t ω := by
  apply MathFin.FilteredIto.ae_forall_eq_of_continuousOn T
    (wienerItoProcess_continuousOn T x₀
      (wienerEulerIntegrand T hb hσ h x₀ N hNT hb)
      (wienerEulerIntegrand T hb hσ h x₀ N hNT hσ))
    (ae_of_all _ fun ω ↦ (wienerEulerContinuousState_continuous b σ h x₀ N ω).continuousOn)
  exact fun t ht ↦ wienerEulerInterpolation_eq_continuousState_slice T hb hσ h x₀ N hNT t ht

end OptimizationDynamics
