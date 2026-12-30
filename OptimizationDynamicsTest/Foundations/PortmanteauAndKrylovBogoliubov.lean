/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import OptimizationDynamics.Foundations.MeasureTheory.Integral.PortmanteauAndKrylovBogoliubov

/-!
# Tests for Portmanteau Theorem, Lyapunov Tightness, and Krylov–Bogoliubov Theorem

1. **`portmanteau_dirac_boundary_counterexample`**: `δ_{1/(n+1)} → δ_0` weakly on `ℝ`
   (verified via `portmanteau_tfae`), demonstrating sharpness of the null-frontier condition:
   `μ_n {0} = 0 ↛ 1 = μ {0}` because `0 ∈ frontier {0}`, while the closed-set `limsup` and
   open-set `liminf` inequalities hold strictly or with equality.
2. **`kb_addCircle_rotation`**: deterministic Krylov–Bogoliubov on the compact metric group
   `AddCircle (1 : ℝ)` for an arbitrary rotation `x ↦ x + α`.
3. **`kb_noncompact_affine_contraction`**: non-compact deterministic Foster–Lyapunov
   Krylov–Bogoliubov on `ℝ` for `T(x) = x / 2 + 1` with `V(x) = |x|`, yielding an invariant
   probability measure with `∫⁻ |x| dμ ≤ 2` (in fact `μ = δ_2`).
4. **`kb_noncompact_ar1_feller_kernel`**: non-compact genuinely random Feller Markov kernel on
   `ℝ`, `κ(x) = ½ δ_{x/2 + 1} + ½ δ_{x/2 - 1}`, with Lyapunov function `V(x) = |x|`, proving
   existence of an invariant probability measure `μ` (`κ ∘ₘ μ = μ`) satisfying `∫⁻ |x| dμ ≤ 2`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace OptimizationDynamics.Test.Foundations.PortmanteauAndKrylovBogoliubov

open OptimizationDynamics.Foundations.MeasureTheory.PortmanteauAndKrylovBogoliubov

/-- **Portmanteau boundary counterexample**: `δ_{1/(n+1)} → δ_0` weakly on `ℝ`, yet
`μ_n {0} = 0` for all `n` whereas `μ {0} = 1` (showing `μ (frontier A) = 0` is essential). -/
theorem portmanteau_dirac_boundary_counterexample :
    let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦
      ⟨Measure.dirac ((n + 1 : ℝ)⁻¹), inferInstance⟩
    let μ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
    Tendsto μs atTop (𝓝 μ) ∧
    (∀ n : ℕ, (μs n : Measure ℝ) {0} = 0) ∧
    (μ : Measure ℝ) {0} = 1 ∧
    ¬ Tendsto (fun n : ℕ ↦ (μs n : Measure ℝ) {0}) atTop (𝓝 ((μ : Measure ℝ) {0})) := by
  intro μs μ
  have ht : Tendsto μs atTop (𝓝 μ) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have h0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (by
        have h := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (tendsto_add_atTop_nat 1)
        exact h.congr fun n ↦ by simp)
    have hcont : Tendsto (fun n : ℕ ↦ f ((n + 1 : ℝ)⁻¹)) atTop (𝓝 (f 0)) :=
      (f.continuous.tendsto 0).comp h0
    simpa [μs, μ, integral_dirac' f _ f.continuous.stronglyMeasurable] using hcont
  have hzero : ∀ n : ℕ, (μs n : Measure ℝ) {0} = 0 := fun n ↦ by
    change Measure.dirac ((n + 1 : ℝ)⁻¹) {0} = 0
    rw [Measure.dirac_apply' _ (measurableSet_singleton 0)]
    have hne : (n + 1 : ℝ)⁻¹ ≠ 0 := by positivity
    simp [hne]
  have hone : (μ : Measure ℝ) {0} = 1 := by
    change Measure.dirac 0 {0} = 1
    simp
  have hnot : ¬ Tendsto (fun n : ℕ ↦ (μs n : Measure ℝ) {0}) atTop (𝓝 ((μ : Measure ℝ) {0})) := by
    intro hc
    simp_rw [hzero, hone] at hc
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hc)
  have _hclosed : limsup (fun n ↦ (μs n : Measure ℝ) {0}) atTop ≤ (μ : Measure ℝ) {0} := by
    have h13 := (portmanteau_tfae μs μ).out 1 3 rfl rfl
    exact h13.mp ht {0} isClosed_singleton
  exact ⟨ht, hzero, hone, hnot⟩

/-- **Deterministic Krylov–Bogoliubov on `AddCircle (1 : ℝ)`**: every circle rotation
`x ↦ x + α` preserves a Borel probability measure. -/
theorem kb_addCircle_rotation (α : AddCircle (1 : ℝ)) :
    ∃ μ : ProbabilityMeasure (AddCircle (1 : ℝ)),
      MeasurePreserving (fun x ↦ x + α) (μ : Measure (AddCircle (1 : ℝ)))
        (μ : Measure (AddCircle (1 : ℝ))) :=
  krylov_bogoliubov_map_compact (continuous_id.add continuous_const)

/-- **Non-compact deterministic Foster–Lyapunov Krylov–Bogoliubov on `ℝ`**:
`T(x) = x / 2 + 1` preserves a Borel probability measure `μ` with `∫⁻ |x| dμ ≤ 2`. -/
theorem kb_noncompact_affine_contraction :
    ∃ μ : ProbabilityMeasure ℝ,
      MeasurePreserving (fun x : ℝ ↦ x / 2 + 1) (μ : Measure ℝ) (μ : Measure ℝ) ∧
      ∫⁻ x : ℝ, ENNReal.ofReal |x| ∂(μ : Measure ℝ) ≤ ENNReal.ofReal 2 := by
  have hV_lsc : LowerSemicontinuous (fun x : ℝ ↦ ENNReal.ofReal |x|) :=
    (ENNReal.continuous_ofReal.comp continuous_abs).lowerSemicontinuous
  have hV_compact : ∀ M : ℝ, IsCompact {x : ℝ | ENNReal.ofReal |x| ≤ ENNReal.ofReal M} := fun M ↦ by
    by_cases hM : 0 ≤ M
    · have heq : {x : ℝ | ENNReal.ofReal |x| ≤ ENNReal.ofReal M} = Metric.closedBall 0 M := by
        ext x; simp [ENNReal.ofReal_le_ofReal_iff hM]
      rw [heq]; exact isCompact_closedBall 0 M
    · push Not at hM
      have heq : {x : ℝ | ENNReal.ofReal |x| ≤ ENNReal.ofReal M} = {0} := by
        ext x; rw [ENNReal.ofReal_of_nonpos hM.le]; simp [ENNReal.ofReal_eq_zero]
      rw [heq]; exact isCompact_singleton
  have hdrift : ∀ x : ℝ, ENNReal.ofReal |x / 2 + 1| ≤
      ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal |x| + ENNReal.ofReal 1 := fun x ↦ by
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← ENNReal.ofReal_add (by positivity) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |x / 2 + 1| ≤ |x / 2| + |1| := abs_add_le _ _
      _ = 1 / 2 * |x| + 1 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_one]; ring
  obtain ⟨μ, hmp, hmom⟩ := krylov_bogoliubov_map_lyapunov
    (T := fun x : ℝ ↦ x / 2 + 1)
    ((continuous_id.div_const 2).add continuous_const)
    hV_lsc hV_compact (α := 1 / 2) (C := 1) (by norm_num) (by norm_num) (by norm_num) hdrift
    (x₀ := 0) (by simp)
  exact ⟨μ, hmp, by simpa only [show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num] using hmom⟩

/-- **Non-compact Stochastic Feller Kernel (AR(1) with Rademacher noise) on `ℝ`**:
`κ(x) = ½ δ_{x/2 + 1} + ½ δ_{x/2 - 1}` is a genuinely random Markov kernel on the non-compact
Polish space `ℝ` satisfying the Foster–Lyapunov drift `∫⁻ |y| d(κ x) ≤ ½ |x| + 1`, hence admits
an invariant probability measure `μ` (`κ ∘ₘ μ = μ`) with stationary moment bound `∫⁻ |x| dμ ≤ 2`. -/
theorem kb_noncompact_ar1_feller_kernel :
    ∃ κ : Kernel ℝ ℝ, ∃ _ : IsMarkovKernel κ,
      (∀ x : ℝ, κ x = (1 / 2 : ℝ≥0∞) • Measure.dirac (x / 2 + 1) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (x / 2 - 1)) ∧
      ∃ μ : ProbabilityMeasure ℝ,
        κ ∘ₘ (μ : Measure ℝ) = (μ : Measure ℝ) ∧
        ∫⁻ x : ℝ, ENNReal.ofReal |x| ∂(μ : Measure ℝ) ≤ ENNReal.ofReal 2 := by
  let T₁ : ℝ → ℝ := fun x ↦ x / 2 + 1
  let T₂ : ℝ → ℝ := fun x ↦ x / 2 - 1
  have hT₁_m : Measurable T₁ := (continuous_id.div_const 2).add continuous_const |>.measurable
  have hT₂_m : Measurable T₂ := (continuous_id.div_const 2).sub continuous_const |>.measurable
  let κ : Kernel ℝ ℝ :=
    { toFun := fun x ↦ (1 / 2 : ℝ≥0∞) • Measure.dirac (T₁ x) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (T₂ x)
      measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
        simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ hs]
        exact ((measurable_const.mul ((measurable_const.indicator hs).comp hT₁_m)).add
          (measurable_const.mul ((measurable_const.indicator hs).comp hT₂_m))) }
  have hhalf_nt : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by
    rw [one_div]; exact ENNReal.inv_ne_top.mpr (by norm_num)
  have hmark : IsMarkovKernel κ := ⟨fun x ↦ ⟨by
    change ((1 / 2 : ℝ≥0∞) • Measure.dirac (T₁ x) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (T₂ x)) univ = 1
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
        Measure.dirac_apply' _ MeasurableSet.univ]
    simp only [indicator_univ, Pi.one_apply, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩⟩
  have hFeller : ∀ f : ℝ →ᵇ ℝ, Continuous (fun x ↦ ∫ y, f y ∂κ x) := fun f ↦ by
    have heq : (fun x ↦ ∫ y, f y ∂κ x) =
        fun x ↦ (1 / 2 : ℝ) * f (T₁ x) + (1 / 2 : ℝ) * f (T₂ x) := funext fun x ↦ by
      change ∫ y, f y ∂((1 / 2 : ℝ≥0∞) • Measure.dirac (T₁ x) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (T₂ x)) = _
      rw [integral_add_measure
            ((f.integrable _).smul_measure hhalf_nt)
            ((f.integrable _).smul_measure hhalf_nt),
          integral_smul_measure, integral_smul_measure,
          integral_dirac' f _ f.continuous.stronglyMeasurable,
          integral_dirac' f _ f.continuous.stronglyMeasurable]
      simp [smul_eq_mul, one_div]
    rw [heq]
    exact (continuous_const.mul (f.continuous.comp ((continuous_id.div_const 2).add
      continuous_const))).add (continuous_const.mul (f.continuous.comp
      ((continuous_id.div_const 2).sub continuous_const)))
  have hV_lsc : LowerSemicontinuous (fun x : ℝ ↦ ENNReal.ofReal |x|) :=
    (ENNReal.continuous_ofReal.comp continuous_abs).lowerSemicontinuous
  have hV_compact : ∀ M : ℝ, IsCompact {x : ℝ | ENNReal.ofReal |x| ≤ ENNReal.ofReal M} := fun M ↦ by
    by_cases hM : 0 ≤ M
    · have heq : {x : ℝ | ENNReal.ofReal |x| ≤ ENNReal.ofReal M} = Metric.closedBall 0 M := by
        ext x; simp [ENNReal.ofReal_le_ofReal_iff hM]
      rw [heq]; exact isCompact_closedBall 0 M
    · push Not at hM
      have heq : {x : ℝ | ENNReal.ofReal |x| ≤ ENNReal.ofReal M} = {0} := by
        ext x; rw [ENNReal.ofReal_of_nonpos hM.le]; simp [ENNReal.ofReal_eq_zero]
      rw [heq]; exact isCompact_singleton
  have hdrift : ∀ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal |y| ∂κ x ≤
      ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal |x| + ENNReal.ofReal 1 := fun x ↦ by
    change ∫⁻ y : ℝ, ENNReal.ofReal |y| ∂((1 / 2 : ℝ≥0∞) • Measure.dirac (T₁ x) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (T₂ x)) ≤ _
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac' _ hV_lsc.measurable, lintegral_dirac' _ hV_lsc.measurable,
        smul_eq_mul, smul_eq_mul]
    have hp : ENNReal.ofReal |T₁ x| ≤
        ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal |x| + ENNReal.ofReal 1 := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ← ENNReal.ofReal_add (by positivity) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc |x / 2 + 1| ≤ |x / 2| + |1| := abs_add_le _ _
        _ = 1 / 2 * |x| + 1 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_one]; ring
    have hm : ENNReal.ofReal |T₂ x| ≤
        ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal |x| + ENNReal.ofReal 1 := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ← ENNReal.ofReal_add (by positivity) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc |x / 2 - 1| ≤ |x / 2| + |1| := abs_sub _ _
        _ = 1 / 2 * |x| + 1 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_one]; ring
    calc (1 / 2 : ℝ≥0∞) * ENNReal.ofReal |T₁ x| + (1 / 2 : ℝ≥0∞) * ENNReal.ofReal |T₂ x|
        ≤ (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal |x| + ENNReal.ofReal 1) +
          (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal |x| + ENNReal.ofReal 1) :=
          add_le_add (mul_le_mul_right hp _) (mul_le_mul_right hm _)
      _ = ((1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞)) *
          (ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal |x| + ENNReal.ofReal 1) := by rw [add_mul]
      _ = ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal |x| + ENNReal.ofReal 1 := by
          rw [show (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 1 by
            simp only [one_div]; exact ENNReal.inv_two_add_inv_two, one_mul]
  obtain ⟨μ, hinv, hmom⟩ := @krylov_bogoliubov_kernel_lyapunov ℝ _ _ _ _ κ hmark hFeller
    (fun x : ℝ ↦ ENNReal.ofReal |x|) hV_lsc hV_compact (1 / 2) 1
    (by norm_num) (by norm_num) (by norm_num) hdrift 0 (by simp)
  exact ⟨κ, hmark, fun _ ↦ rfl, μ, hinv,
    by simpa only [show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num] using hmom⟩

end OptimizationDynamics.Test.Foundations.PortmanteauAndKrylovBogoliubov
