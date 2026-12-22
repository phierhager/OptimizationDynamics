/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.WienerEulerInterpolation
import OptimizationDynamics.Probability.WienerPathMoments
import OptimizationDynamics.Probability.WienerForwardEquation
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.DriftContinuous
public import OptimizationDynamics.Probability.WienerEulerEnergy
import Mathlib.Tactic.NormNum.RealSqrt
import OptimizationDynamics.Probability.WienerEulerConvergence
/-! # Original Euler expected uniform path error and strong refinement limit -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped NNReal ENNReal Topology

namespace OptimizationDynamics

/-- The actual continuous solution-minus-Euler path is the original Ito process
of its constructed coefficient-error classes, simultaneously throughout a full grid. -/
theorem IsWienerSDESolution.exists_euler_path_error_representation {T : ℝ≥0} {b σ : ℝ → ℝ}
    {x₀ : ℝ} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T b σ x₀ X H) {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) :
    ∃ β : PredictableL2 wienerMeasure wienerFiltration T,
      (⇑β =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration] fun z ↦ b (X z.1 z.2)) ∧
      ∀ (h : ℝ≥0) (N : ℕ) (hNT : wienerEulerTime h N ≤ T),
        wienerEulerTime h N = T →
        ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
          X t ω - wienerEulerInterpolation T hb hσ h x₀ N hNT t ω =
            wienerItoProcess T 0
              (wienerEulerDefectIntegrand T hb hσ h x₀ N hNT hb β)
              (wienerEulerDefectIntegrand T hb hσ h x₀ N hNT hσ H) t ω := by
  obtain ⟨β, hβ, hpath⟩ := hX.exists_ito_representation hb
  refine ⟨β, hβ, ?_⟩
  intro h N hNT hfull
  let Fd := wienerEulerIntegrand T hb hσ h x₀ N hNT hb
  let Fn := wienerEulerIntegrand T hb hσ h x₀ N hNT hσ
  have hdefb : wienerEulerDefectIntegrand T hb hσ h x₀ N hNT hb β = β - Fd := by
    change wienerBandIntegrand T 0 (wienerEulerTime h N) β - Fd = _
    rw [hfull, wienerBandIntegrand_full]
  have hdefs : wienerEulerDefectIntegrand T hb hσ h x₀ N hNT hσ H = H - Fn := by
    change wienerBandIntegrand T 0 (wienerEulerTime h N) H - Fn = _
    rw [hfull, wienerBandIntegrand_full]
  rw [hdefb, hdefs]
  have hDs : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      wienerDriftProcess T (β - Fd) t ω =
        wienerDriftProcess T β t ω - wienerDriftProcess T Fd t ω := by
    apply MathFin.FilteredIto.ae_forall_eq_of_continuousOn T
      (MathFin.FilteredIto.driftContinuousMod_continuousOn T ContinuousMap.measurable_eval (β - Fd))
    · filter_upwards [MathFin.FilteredIto.driftContinuousMod_continuousOn
        T ContinuousMap.measurable_eval β, MathFin.FilteredIto.driftContinuousMod_continuousOn
        T ContinuousMap.measurable_eval Fd] with ω hβω hFdω
      exact hβω.sub hFdω
    · exact fun t ht ↦ wienerDriftProcess_sub_ae T β Fd t ht
  have hMs : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      wienerItoIntegralProcess T (H - Fn) t ω =
        wienerItoIntegralProcess T H t ω - wienerItoIntegralProcess T Fn t ω := by
    apply MathFin.FilteredIto.ae_forall_eq_of_continuousOn T
      (wienerItoIntegralProcess_continuousOn T (H - Fn))
    · filter_upwards [wienerItoIntegralProcess_continuousOn T H,
        wienerItoIntegralProcess_continuousOn T Fn] with ω hHω hFnω
      exact hHω.sub hFnω
    · intro t ht
      have hsub := wienerItoIntegralProcess_add_ae T (H - Fn) Fn t ht
      filter_upwards [hsub] with ω hω
      have hsum : H - Fn + Fn = H := sub_add_cancel H Fn
      rw [hsum] at hω
      linarith
  filter_upwards [hpath, hDs, hMs] with ω hx hd hm t ht
  have hxt := hx t ht
  change X t ω = x₀ + wienerDriftProcess T β t ω + wienerItoIntegralProcess T H t ω at hxt
  change X t ω - (x₀ + wienerDriftProcess T Fd t ω + wienerItoIntegralProcess T Fn t ω) =
    0 + wienerDriftProcess T (β - Fd) t ω + wienerItoIntegralProcess T (H - Fn) t ω
  rw [hd t ht, hm t ht, hxt]
  ring

/-- One constant bounds the expected squared path supremum of the actual native
Euler error on every full finite grid. The grid error and all coefficient energies
are derived from the original solution equation. -/
theorem IsWienerSDESolution.exists_euler_uniform_mean_square_error_le
    {T : ℝ≥0} {b σ : ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T b σ x₀ X H) {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ≥0) (N : ℕ) (hNT : wienerEulerTime h N ≤ T),
      wienerEulerTime h N = T →
      MemLp (fun ω ↦ ⨆ t : Set.Iic T,
        |X t ω - wienerEulerInterpolation T hb hσ h x₀ N hNT t ω|) 2 wienerMeasure ∧
      (∫ ω, (⨆ t : Set.Iic T,
        |X t ω - wienerEulerInterpolation T hb hσ h x₀ N hNT t ω|) ^ 2 ∂wienerMeasure)
        ≤ C * (h : ℝ) := by
  obtain ⟨β, hβ, herror⟩ := hX.exists_euler_path_error_representation hb hσ
  obtain ⟨Ci, hCi, hinc⟩ := hX.exists_increment_second_moment_bound hb hσ
  obtain ⟨Cg, hCg, hgrid⟩ := hX.exists_euler_mean_square_error_le hb hσ
  let A := 4 * (T : ℝ) * (Lb : ℝ) ^ 2 + 16 * (Lσ : ℝ) ^ 2
  let C := A * (Ci + Cg) * (T : ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro h N hNT hfull
  let Db := wienerEulerDefectIntegrand T hb hσ h x₀ N hNT hb β
  let Ds := wienerEulerDefectIntegrand T hb hσ h x₀ N hNT hσ H
  let S := ∑ k : Fin N, ∫ ω, (X (wienerEulerTime h k.val) ω -
    wienerEulerState b σ h x₀ k.val ω) ^ 2 ∂wienerMeasure
  let Q := Ci * (N : ℝ) * (h : ℝ) ^ 2 + (h : ℝ) * S
  have hDb : ‖Db‖ ^ 2 ≤ 2 * (Lb : ℝ) ^ 2 * Q :=
    wienerEulerDefectIntegrand_energy_le T hb hσ h x₀ N hNT hX hb β hβ Ci hCi
      (fun a d had hdT ↦ (hinc a d had hdT).2)
  have hDs : ‖Ds‖ ^ 2 ≤ 2 * (Lσ : ℝ) ^ 2 * Q :=
    wienerEulerDefectIntegrand_energy_le T hb hσ h x₀ N hNT hX hσ H hX.diffusion Ci hCi
      (fun a d had hdT ↦ (hinc a d had hdT).2)
  have hS : S ≤ (N : ℝ) * (Cg * (h : ℝ)) := by
    calc
      _ ≤ ∑ _ : Fin N, Cg * (h : ℝ) := by
        apply Finset.sum_le_sum
        intro k _
        exact (hgrid h k.val ((wienerEulerTime_mono h k.isLt.le).trans hNT)).2
      _ = _ := by simp
  have hcap : (N : ℝ) * (h : ℝ) = (T : ℝ) := by
    have hc := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hfull
    simpa only [wienerEulerTime, NNReal.coe_mul, NNReal.coe_natCast] using hc
  have hQ : Q ≤ (Ci + Cg) * (T : ℝ) * (h : ℝ) := by
    calc
      _ ≤ Ci * (N : ℝ) * (h : ℝ) ^ 2 + (h : ℝ) * ((N : ℝ) * (Cg * (h : ℝ))) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hS h.coe_nonneg)
      _ = (Ci + Cg) * ((N : ℝ) * (h : ℝ)) * (h : ℝ) := by ring
      _ = _ := by rw [hcap]
  have hIto := wienerItoProcess_centered_max_l2 T 0 Db Ds
  simp only [sub_zero] at hIto
  have heq : (fun ω ↦ ⨆ t : Set.Iic T,
      |X t ω - wienerEulerInterpolation T hb hσ h x₀ N hNT t ω|) =ᵐ[wienerMeasure]
      (fun ω ↦ ⨆ t : Set.Iic T, |wienerItoProcess T 0 Db Ds t ω|) := by
    filter_upwards [herror h N hNT hfull] with ω hω
    exact iSup_congr (fun t ↦ congrArg abs (hω t t.property))
  refine ⟨hIto.1.ae_eq heq.symm, ?_⟩
  rw [integral_congr_ae (heq.mono (fun _ hω ↦ congrArg (fun x : ℝ ↦ x ^ 2) hω))]
  calc
    _ ≤ 2 * (T : ℝ) * ‖Db‖ ^ 2 + 8 * ‖Ds‖ ^ 2 := hIto.2
    _ ≤ 2 * (T : ℝ) * (2 * (Lb : ℝ) ^ 2 * Q) +
        8 * (2 * (Lσ : ℝ) ^ 2 * Q) :=
      add_le_add (mul_le_mul_of_nonneg_left hDb (by positivity))
        (mul_le_mul_of_nonneg_left hDs (by norm_num))
    _ = A * Q := by dsimp [A]; ring
    _ ≤ A * ((Ci + Cg) * (T : ℝ) * (h : ℝ)) := mul_le_mul_of_nonneg_left hQ hA
    _ = C * (h : ℝ) := by dsimp [C]; ring

/-- Every original scalar Lipschitz solution has one mean-square uniform-path
error constant for its actual explicit continuous Euler approximations. -/
theorem IsWienerSDESolution.exists_euler_continuous_mean_square_error_le
    {T : ℝ≥0} {b σ : ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T b σ x₀ X H) {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ≥0) (N : ℕ), wienerEulerTime h N = T →
      MemLp (fun ω ↦ ⨆ t : Set.Iic T,
        |X t ω - wienerEulerContinuousState b σ h x₀ N t ω|) 2 wienerMeasure ∧
      (∫ ω, (⨆ t : Set.Iic T,
        |X t ω - wienerEulerContinuousState b σ h x₀ N t ω|) ^ 2 ∂wienerMeasure)
        ≤ C * (h : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := hX.exists_euler_uniform_mean_square_error_le hb hσ
  refine ⟨C, hC, ?_⟩
  intro h N hfull
  have hs := hbound h N hfull.le hfull
  have heq : (fun ω ↦ ⨆ t : Set.Iic T,
      |X t ω - wienerEulerInterpolation T hb hσ h x₀ N hfull.le t ω|) =ᵐ[wienerMeasure]
      (fun ω ↦ ⨆ t : Set.Iic T, |X t ω - wienerEulerContinuousState b σ h x₀ N t ω|) := by
    filter_upwards [wienerEulerInterpolation_eq_continuousState T hb hσ h x₀ N hfull.le]
      with ω hω
    exact iSup_congr (fun t ↦ congrArg (fun a : ℝ ↦ |X t ω - a|) (hω t t.property))
  refine ⟨hs.1.ae_eq heq, ?_⟩
  exact (integral_congr_ae
    (heq.mono (fun _ hω ↦ congrArg (fun x : ℝ ↦ x ^ 2) hω))).symm.trans_le hs.2

/-- The actual explicit continuous Euler paths converge to the original
solution in the expected squared uniform path norm along refining meshes. -/
theorem IsWienerSDESolution.euler_continuous_mean_square_convergence
    {T : ℝ≥0} {b σ : ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T b σ x₀ X H) {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) :
    Tendsto (fun N : ℕ ↦ ∫ ω, (⨆ t : Set.Iic T,
      |X t ω - wienerEulerContinuousState b σ (T / (N + 1 : ℕ)) x₀ (N + 1) t ω|) ^ 2
        ∂wienerMeasure) atTop (nhds 0) := by
  obtain ⟨C, _hC, hbound⟩ := hX.exists_euler_continuous_mean_square_error_le hb hσ
  have hmesh : Tendsto (fun N : ℕ ↦ ((T / (N + 1 : ℕ) : ℝ≥0) : ℝ)) atTop (nhds 0) := by
    simpa only [NNReal.coe_div, NNReal.coe_natCast, Function.comp_def] using
      (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).comp (tendsto_add_atTop_nat 1)
  have hupper : Tendsto (fun N : ℕ ↦ C * ((T / (N + 1 : ℕ) : ℝ≥0) : ℝ)) atTop (nhds 0) :=
    by simpa only [mul_zero] using hmesh.const_mul C
  apply squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) _ hupper
  exact fun N ↦ (hbound _ _ (wienerEulerTime_refinement T N)).2

end OptimizationDynamics
