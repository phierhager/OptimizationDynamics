/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.PartialObsAndJump
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Probability.ControlledSDE
import OptimizationDynamics.OptimalControl.Stochastic.MultidimControlledSDE

/-! # Coupled multidimensional controlled jump-diffusion SDEs (`16.04`)

This module extends `MultidimControlledSDE` and `PartialObsAndJump` to coupled multidimensional
controlled jump-diffusion SDEs driven simultaneously by an `m`-dimensional orthogonal filtered
Brownian system `(W, ℱ, μ)` and a compensated Poisson counting martingale driver
`M_t = N_t - rate * t` (`CompensatedPoissonDriver`) on any monotone grid `0 = t₀ ≤ t₁ ≤ ⋯ ≤ tₙ = T`:

* `ControlledJumpDiffusionData`: extends `ControlledMultiSDEData` with a
  `CompensatedPoissonDriver`, linear growth bounds on `drift`/`diff`, and a bounded predictable
  jump-amplitude field `γ(t, ω, x, u) ∈ ℝ^d`.
* `jumpStepProcess`: predictable left-continuous cumulative compensated jump process
  `J_s(ω) = ∑_{k : t_{k+1} < s} (M_{t_{k+1}}(ω) - M_{t_k}(ω)) • γ(t_k, ω, X_{t_k}(ω), u_{t_k}(ω))`.
* `ControlledJumpDiffusionData.shiftData`: shifts `drift` and `diff` by any strongly predictable
  `L²` jump process `J`, preserving exact spatial Lipschitz constants and `L²_loc` anchor bounds.
* `existsUnique_controlled_jump_diffusion_sde`: global existence and uniqueness of the coupled
  solution `(X, Z)` with `X = Z + J` and `Z` solving the shifted multidimensional Brownian SDE.
* `controlled_jump_diffusion_l2_bound`: exact coupled `L²` moment bound for the actual state
  process `X` combining `multi_integral_gronwall_le` with `poissonSimpleIntegral_isometry`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open MathFin.FilteredIto.CommonPredictable
open MathFin.ItoIntegralL2 (timeMeasure)
open OptimizationDynamics.Probability.Multidim
open scoped ENNReal NNReal

namespace OptimizationDynamics.OptimalControl.Stochastic

section JumpDiffusion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {d m : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- **16.04 Controlled multidimensional jump-diffusion SDE data.**
Pairs controlled Lipschitz Brownian SDE data (`ControlledMultiSDEData`) with linear-growth bounds,
a compensated Poisson counting martingale driver (`CompensatedPoissonDriver`), and a bounded
predictable jump-amplitude field `γ(t, ω, x, u) ∈ ℝ^d`. -/
structure ControlledJumpDiffusionData (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω)
    (d m : ℕ) (U : Type*) (rate : ℝ≥0) [NormedAddCommGroup U] [NormedSpace ℝ U]
    extends ControlledMultiSDEData ℱ μ d m U where
  /-- Linear-growth constant for `drift` and each column of `diff`. -/
  growth : ℝ≥0
  /-- Linear-growth bound for `drift`. -/
  drift_growth : ∀ t ω x u, ‖drift t ω x u‖ ≤ (growth : ℝ) * (1 + ‖x‖ + ‖u‖)
  /-- Linear-growth bound for each diffusion column. -/
  diff_growth : ∀ t ω x u j, ‖diff t ω x u j‖ ≤ (growth : ℝ) * (1 + ‖x‖ + ‖u‖)
  /-- Underlying compensated Poisson counting martingale driver `M_t = N_t - rate * t`. -/
  driver : CompensatedPoissonDriver ℱ μ rate
  /-- Controlled jump-amplitude field `γ(t, ω, x, u) ∈ ℝ^d`. -/
  jumpAmp : ℝ≥0 → Ω → MultiState d → U → MultiState d
  /-- Uniform amplitude bound on `jumpAmp`. -/
  jumpBound : ℝ≥0
  /-- Pointwise amplitude bound on `jumpAmp`. -/
  jumpAmp_le : ∀ t ω x u, ‖jumpAmp t ω x u‖ ≤ (jumpBound : ℝ)
  /-- Adapted measurability of `jumpAmp` under composition with adapted `(X, u)`. -/
  jumpAmp_measurable : ∀ t {x : Ω → MultiState d} {u : Ω → U},
    StronglyMeasurable[ℱ t] x → StronglyMeasurable[ℱ t] u →
    StronglyMeasurable[ℱ t] (fun ω ↦ jumpAmp t ω (x ω) (u ω))

/-- A single left-continuous predictable jump term `s ↦ 1_{t₁ < s} • ξ ω` is strongly predictable
whenever `ξ` is `ℱ t₁`-strongly measurable. -/
lemma isStronglyPredictable_jumpTerm {t₁ : ℝ≥0} {ξ : Ω → MultiState d}
    (hξ : StronglyMeasurable[ℱ t₁] ξ) :
    IsStronglyPredictable ℱ (fun (s : ℝ≥0) (ω : Ω) ↦ if t₁ < s then ξ ω else 0) := by
  refine StronglyAdapted.isStronglyPredictable_of_leftContinuous (fun s ↦ ?_) fun ω s ↦ ?_
  · by_cases h : t₁ < s
    · simp only [ite_eq_left h]; exact hξ.mono (ℱ.mono h.le)
    · simp only [ite_eq_right h]; exact stronglyMeasurable_const
  · by_cases h : t₁ < s
    · have hmem : Set.Ioo t₁ s ∈ nhdsWithin s (Set.Iio s) :=
        Ioo_mem_nhdsLT h
      have heq : (fun r : ℝ≥0 ↦ if t₁ < r then ξ ω else 0) =ᶠ[nhdsWithin s (Set.Iio s)]
          fun _ ↦ ξ ω := by
        filter_upwards [hmem] with r hr; simp [ite_eq_left hr.1]
      simpa only [ContinuousWithinAt, ite_eq_left h] using tendsto_const_nhds.congr' heq.symm
    · have hmem : Set.Iio s ∈ nhdsWithin s (Set.Iio s) := self_mem_nhdsWithin
      have heq : (fun r : ℝ≥0 ↦ if t₁ < r then ξ ω else 0) =ᶠ[nhdsWithin s (Set.Iio s)]
          fun _ ↦ (0 : MultiState d) := by
        filter_upwards [hmem] with r hr
        exact ite_eq_right (not_lt.mpr (le_trans hr.le (not_lt.mp h)))
      simpa only [ContinuousWithinAt, ite_eq_right h] using tendsto_const_nhds.congr' heq.symm

/-- Predictable left-continuous cumulative compensated jump process on a monotone grid `t`:
`s ↦ ∑ k : Fin n, if t k.succ < s then (M_{t k.succ} - M_{t k.castSucc}) • γ_k ω else 0`. -/
noncomputable def jumpStepProcess {rate : ℝ≥0}
    (D : CompensatedPoissonDriver ℱ μ rate)
    {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (γ : Fin n → Ω → MultiState d)
    (s : ℝ≥0) (ω : Ω) : MultiState d :=
  ∑ k : Fin n, if t k.succ < s then (D.comp (t k.succ) ω - D.comp (t k.castSucc) ω) • γ k ω else 0

omit [IsProbabilityMeasure μ] in
lemma jumpStepProcess_zero {rate : ℝ≥0}
    (D : CompensatedPoissonDriver ℱ μ rate)
    {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (γ : Fin n → Ω → MultiState d) (ω : Ω) :
    jumpStepProcess D t γ 0 ω = 0 := by
  simp [jumpStepProcess]

omit [IsProbabilityMeasure μ] in
/-- `jumpStepProcess` is strongly predictable whenever each `γ k` is `ℱ (t k.castSucc)`-measurable
and `t` is monotone. -/
theorem isStronglyPredictable_jumpStepProcess {rate : ℝ≥0}
    (D : CompensatedPoissonDriver ℱ μ rate)
    {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht : Monotone t)
    {γ : Fin n → Ω → MultiState d}
    (hγ_meas : ∀ k, StronglyMeasurable[ℱ (t k.castSucc)] (γ k)) :
    IsStronglyPredictable ℱ (jumpStepProcess D t γ) := by
  unfold jumpStepProcess
  have hterm (k : Fin n) : IsStronglyPredictable ℱ (fun s ω ↦
      if t k.succ < s then (D.comp (t k.succ) ω - D.comp (t k.castSucc) ω) • γ k ω else 0) :=
    isStronglyPredictable_jumpTerm
      (((D.comp_adapted (t k.succ)).sub
        ((D.comp_adapted (t k.castSucc)).mono (ℱ.mono (ht (Fin.castSucc_le_succ k))))).smul
        ((hγ_meas k).mono (ℱ.mono (ht (Fin.castSucc_le_succ k)))))
  have hsum : StronglyMeasurable[ℱ.predictable]
      (fun z : ℝ≥0 × Ω ↦ ∑ k : Fin n,
        if t k.succ < z.1 then (D.comp (t k.succ) z.2 - D.comp (t k.castSucc) z.2) • γ k z.2
        else 0) :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦ hterm k
  exact hsum

omit [IsProbabilityMeasure μ] in
/-- `jumpStepProcess` lies in `L²(trimMeasureT T' ℱ)` for every finite horizon `T'`. -/
theorem memLp_jumpStepProcess {rate : ℝ≥0}
    (D : CompensatedPoissonDriver ℱ μ rate)
    {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht : Monotone t)
    {γ : Fin n → Ω → MultiState d}
    (hγ_meas : ∀ k, StronglyMeasurable[ℱ (t k.castSucc)] (γ k))
    {B : ℝ} (_hB_nn : 0 ≤ B) (hγ_bd : ∀ k ω, ‖γ k ω‖ ≤ B) (T' : ℝ≥0) :
    MemLp (Function.uncurry (jumpStepProcess D t γ)) 2 (trimMeasureT (μ := μ) T' ℱ) := by
  have := D.isProbability
  have hpred := isStronglyPredictable_jumpStepProcess D ht hγ_meas
  have hterm (k : Fin n) :
      MemLp (fun z : ℝ≥0 × Ω ↦ if t k.succ < z.1 then
          (D.comp (t k.succ) z.2 - D.comp (t k.castSucc) z.2) • γ k z.2 else 0) 2
        (trimMeasureT (μ := μ) T' ℱ) := by
    have hsm : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦
        if t k.succ < z.1 then
          (D.comp (t k.succ) z.2 - D.comp (t k.castSucc) z.2) • γ k z.2 else 0) :=
      isStronglyPredictable_jumpTerm
        (((D.comp_adapted (t k.succ)).sub
          ((D.comp_adapted (t k.castSucc)).mono (ℱ.mono (ht (Fin.castSucc_le_succ k))))).smul
          ((hγ_meas k).mono (ℱ.mono (ht (Fin.castSucc_le_succ k)))))
    have hinc_sq : Integrable (fun ω ↦
        (D.comp (t k.succ) ω - D.comp (t k.castSucc) ω) ^ 2) μ := by
      have h1 := D.integrable_sq (t k.succ)
      have h2 := D.integrable_sq (t k.castSucc)
      exact ((h1.const_mul 2).add (h2.const_mul 2)).mono'
        ((((D.comp_adapted (t k.succ)).mono (ℱ.le _)).sub
          ((D.comp_adapted (t k.castSucc)).mono (ℱ.le _))).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          change (D.comp (t k.succ) ω - D.comp (t k.castSucc) ω) ^ 2 ≤
            2 * (D.comp (t k.succ) ω) ^ 2 + 2 * (D.comp (t k.castSucc) ω) ^ 2
          nlinarith [sq_nonneg (D.comp (t k.succ) ω + D.comp (t k.castSucc) ω)])
    have hprod_int : Integrable (fun z : ℝ≥0 × Ω ↦
        B ^ 2 * (D.comp (t k.succ) z.2 - D.comp (t k.castSucc) z.2) ^ 2)
        ((timeMeasureT T').prod μ) := by
      have := (integrable_const (1 : ℝ) (μ := timeMeasureT T')).mul_prod (hinc_sq.const_mul (B ^ 2))
      simpa [one_mul] using this
    have hfin : (∫⁻ z, ENNReal.ofReal
        (‖if t k.succ < z.1 then
            (D.comp (t k.succ) z.2 - D.comp (t k.castSucc) z.2) • γ k z.2 else 0‖ ^ 2)
        ∂(trimMeasureT (μ := μ) T' ℱ)) < ⊤ := by
      have hmeas_p : Measurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦
          ENNReal.ofReal (‖if t k.succ < z.1 then
            (D.comp (t k.succ) z.2 - D.comp (t k.castSucc) z.2) • γ k z.2 else 0‖ ^ 2)) :=
        ENNReal.measurable_ofReal.comp ((hsm.norm.pow 2).measurable)
      rw [trimMeasureT, lintegral_trim ℱ.predictable_le_prod hmeas_p]
      calc ∫⁻ z, ENNReal.ofReal (‖if t k.succ < z.1 then
              (D.comp (t k.succ) z.2 - D.comp (t k.castSucc) z.2) • γ k z.2 else 0‖ ^ 2)
              ∂((timeMeasureT T').prod μ)
          ≤ ∫⁻ z, ENNReal.ofReal
              (B ^ 2 * (D.comp (t k.succ) z.2 - D.comp (t k.castSucc) z.2) ^ 2)
              ∂((timeMeasureT T').prod μ) := lintegral_mono fun z ↦ by
            refine ENNReal.ofReal_le_ofReal ?_
            by_cases h : t k.succ < z.1
            · simp only [ite_eq_left h, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
              have hbd := pow_le_pow_left₀ (norm_nonneg _) (hγ_bd k z.2) 2
              nlinarith [sq_nonneg (D.comp (t k.succ) z.2 - D.comp (t k.castSucc) z.2)]
            · simp only [ite_eq_right h, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
              positivity
        _ < ⊤ := lt_of_eq_of_lt (lintegral_congr fun z ↦ by
            simp [Real.enorm_eq_ofReal (by positivity :
              0 ≤ B ^ 2 * (D.comp (t k.succ) z.2 - D.comp (t k.castSucc) z.2) ^ 2)])
            hprod_int.hasFiniteIntegral
    have h1 : Integrable (fun z : ℝ≥0 × Ω ↦ ‖if t k.succ < z.1 then
        (D.comp (t k.succ) z.2 - D.comp (t k.castSucc) z.2) • γ k z.2 else 0‖ ^ 2)
        (trimMeasureT (μ := μ) T' ℱ) :=
      ⟨(hsm.norm.pow 2).aestronglyMeasurable, by
        simpa [HasFiniteIntegral, Real.enorm_eq_ofReal (sq_nonneg _)] using hfin⟩
    exact (memLp_two_iff_integrable_sq_norm (α := ℝ≥0 × Ω) (m := ℱ.predictable)
      hsm.aestronglyMeasurable).mpr h1
  have hsum_m : MemLp (fun z : ℝ≥0 × Ω ↦ ∑ k : Fin n,
      if t k.succ < z.1 then
        (D.comp (t k.succ) z.2 - D.comp (t k.castSucc) z.2) • γ k z.2 else 0) 2
      (trimMeasureT (μ := μ) T' ℱ) := memLp_finsetSum Finset.univ fun k _ ↦ hterm k
  exact hsum_m

omit [IsProbabilityMeasure μ] in
/-- Coordinatewise identification of `jumpStepProcess` with `poissonSimpleIntegral` at times
strictly past a grid node. -/
lemma jumpStepProcess_coord_eq_simple {rate : ℝ≥0}
    (D : CompensatedPoissonDriver ℱ μ rate)
    {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (γ : Fin n → Ω → MultiState d)
    (s : ℝ≥0) (ω : Ω) (a : Fin d) :
    jumpStepProcess D t γ s ω a =
      D.poissonSimpleIntegral t (fun k ω ↦ if t k.succ < s then γ k ω a else 0) ω := by
  unfold jumpStepProcess CompensatedPoissonDriver.poissonSimpleIntegral
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : t k.succ < s <;> simp [h, mul_comm]

omit [IsProbabilityMeasure μ] in
/-- `L²` bound on a single coordinate of `jumpStepProcess` via `poissonSimpleIntegral_isometry`. -/
lemma jumpStepProcess_coord_l2_le {rate : ℝ≥0}
    (D : CompensatedPoissonDriver ℱ μ rate)
    {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht : Monotone t)
    {γ : Fin n → Ω → MultiState d}
    (hγ_meas : ∀ k, StronglyMeasurable[ℱ (t k.castSucc)] (γ k))
    {B : ℝ} (hB_nn : 0 ≤ B) (hγ_bd : ∀ k ω, ‖γ k ω‖ ≤ B)
    (s : ℝ≥0) (a : Fin d) :
    ∫ ω, (jumpStepProcess D t γ s ω a) ^ 2 ∂μ ≤
      (rate : ℝ) * B ^ 2 * ((t (Fin.last n) : ℝ) - (t 0 : ℝ)) := by
  have := D.isProbability
  let H (k : Fin n) (ω : Ω) : ℝ := if t k.succ < s then γ k ω a else 0
  have hH_meas (k : Fin n) : StronglyMeasurable[ℱ (t k.castSucc)] (H k) := by
    by_cases h : t k.succ < s
    · simp only [H, ite_eq_left h]
      exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).comp_stronglyMeasurable (hγ_meas k)
    · simp only [H, ite_eq_right h]; exact stronglyMeasurable_const
  have hH_bd (k : Fin n) (ω : Ω) : ‖H k ω‖ ≤ B := by
    by_cases h : t k.succ < s
    · simp only [H, ite_eq_left h]
      exact (PiLp.norm_apply_le (γ k ω) a).trans (hγ_bd k ω)
    · simp only [H, ite_eq_right h, norm_zero]; exact hB_nn
  have heq : (fun ω ↦ (jumpStepProcess D t γ s ω a) ^ 2) =
      fun ω ↦ (D.poissonSimpleIntegral t H ω) ^ 2 := by
    ext ω; rw [jumpStepProcess_coord_eq_simple]
  rw [heq, D.poissonSimpleIntegral_isometry ht hH_meas (fun k ↦ ⟨B, hH_bd k⟩)]
  have hterm (k : Fin n) :
      ((t k.succ : ℝ) - (t k.castSucc : ℝ)) * ∫ ω, (H k ω) ^ 2 ∂μ ≤
        ((t k.succ : ℝ) - (t k.castSucc : ℝ)) * B ^ 2 := by
    have hdt : 0 ≤ (t k.succ : ℝ) - (t k.castSucc : ℝ) :=
      sub_nonneg.mpr (NNReal.coe_le_coe.mpr (ht (Fin.castSucc_le_succ k)))
    refine mul_le_mul_of_nonneg_left ?_ hdt
    have hi : Integrable (fun ω ↦ (H k ω) ^ 2) μ :=
      Integrable.of_bound (((hH_meas k).mono (ℱ.le _)).pow 2).aestronglyMeasurable (B ^ 2)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h1 : |H k ω| ≤ B := by simpa [Real.norm_eq_abs] using hH_bd k ω
          nlinarith [sq_abs (H k ω), abs_nonneg (H k ω)])
    calc ∫ ω, (H k ω) ^ 2 ∂μ
        ≤ ∫ _ : Ω, B ^ 2 ∂μ := integral_mono hi (integrable_const _) fun ω ↦ by
          have h1 : |H k ω| ≤ B := by simpa [Real.norm_eq_abs] using hH_bd k ω
          nlinarith [sq_abs (H k ω), abs_nonneg (H k ω)]
      _ = B ^ 2 := by simp
  have hsum : ∀ (k : ℕ) (r : Fin (k + 1) → ℝ≥0),
      ∑ i : Fin k, ((r i.succ : ℝ) - (r i.castSucc : ℝ)) = (r (Fin.last k) : ℝ) - (r 0 : ℝ) := by
    intro k
    induction k with
    | zero => intro r; simp
    | succ k ih =>
      intro r
      rw [Fin.sum_univ_castSucc]
      have hih := ih (fun i ↦ r i.castSucc)
      simp only [Fin.castSucc_zero, Fin.succ_castSucc, Fin.succ_last] at hih ⊢
      linarith
  calc (rate : ℝ) * ∑ k : Fin n, ((t k.succ : ℝ) - (t k.castSucc : ℝ)) *
          ∫ ω, (H k ω) ^ 2 ∂μ
      ≤ (rate : ℝ) * ∑ k : Fin n, ((t k.succ : ℝ) - (t k.castSucc : ℝ)) * B ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm k) rate.coe_nonneg
    _ = (rate : ℝ) * B ^ 2 * ∑ k : Fin n, ((t k.succ : ℝ) - (t k.castSucc : ℝ)) := by
        rw [← Finset.sum_mul]; ring
    _ = (rate : ℝ) * B ^ 2 * ((t (Fin.last n) : ℝ) - (t 0 : ℝ)) := by rw [hsum n t]

omit [IsProbabilityMeasure μ] in
/-- Uniform-in-time `L²` bound on `jumpStepProcess` via coordinate summation. -/
lemma jumpStepProcess_l2_le {rate : ℝ≥0}
    (D : CompensatedPoissonDriver ℱ μ rate)
    {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht : Monotone t)
    {γ : Fin n → Ω → MultiState d}
    (hγ_meas : ∀ k, StronglyMeasurable[ℱ (t k.castSucc)] (γ k))
    {B : ℝ} (hB_nn : 0 ≤ B) (hγ_bd : ∀ k ω, ‖γ k ω‖ ≤ B)
    (s : ℝ≥0) :
    ∫ ω, ‖jumpStepProcess D t γ s ω‖ ^ 2 ∂μ ≤
      (d : ℝ) * (rate : ℝ) * B ^ 2 * ((t (Fin.last n) : ℝ) - (t 0 : ℝ)) := by
  have := D.isProbability
  have hi_a (a : Fin d) : Integrable (fun ω ↦ (jumpStepProcess D t γ s ω a) ^ 2) μ := by
    have heq : (fun ω ↦ (jumpStepProcess D t γ s ω a) ^ 2) =
        fun ω ↦ (D.poissonSimpleIntegral t
          (fun k ω ↦ if t k.succ < s then γ k ω a else 0) ω) ^ 2 := by
      ext ω; rw [jumpStepProcess_coord_eq_simple]
    rw [heq]
    have hsm (k : Fin n) : StronglyMeasurable[ℱ (t k.castSucc)]
        (fun ω ↦ if t k.succ < s then γ k ω a else 0) := by
      by_cases h : t k.succ < s
      · simp only [ite_eq_left h]
        exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).comp_stronglyMeasurable (hγ_meas k)
      · simp only [ite_eq_right h]; exact stronglyMeasurable_const
    have hsq : ∀ k : Fin n, Integrable (fun ω ↦
        ((if t k.succ < s then γ k ω a else 0) *
          (D.comp (t k.succ) ω - D.comp (t k.castSucc) ω)) ^ 2) μ := fun k ↦ by
      have : (fun ω ↦ ((if t k.succ < s then γ k ω a else 0) *
          (D.comp (t k.succ) ω - D.comp (t k.castSucc) ω)) ^ 2) =
          fun ω ↦ (if t k.succ < s then γ k ω a else 0) ^ 2 *
            (D.comp (t k.succ) ω - D.comp (t k.castSucc) ω) ^ 2 := by ext ω; ring
      rw [this]
      refine (((D.integrable_sq (t k.succ)).const_mul (2 * B ^ 2)).add
        ((D.integrable_sq (t k.castSucc)).const_mul (2 * B ^ 2))).mono'
        ((((hsm k).mono (ℱ.le _)).pow 2).mul
          ((((D.comp_adapted (t k.succ)).mono (ℱ.le _)).sub
            ((D.comp_adapted (t k.castSucc)).mono (ℱ.le _))).pow 2)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have hH : |if t k.succ < s then γ k ω a else 0| ≤ B := by
        by_cases h : t k.succ < s
        · simp only [ite_eq_left h]
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (γ k ω) a).trans (hγ_bd k ω)
        · simp only [ite_eq_right h, abs_zero]; exact hB_nn
      have hH2 : (if t k.succ < s then γ k ω a else 0) ^ 2 ≤ B ^ 2 := by
        let q := if t k.succ < s then γ k ω a else 0
        nlinarith [sq_abs q, abs_nonneg q, show |q| ≤ B from hH]
      have hM2 : (D.comp (t k.succ) ω - D.comp (t k.castSucc) ω) ^ 2 ≤
          2 * (D.comp (t k.succ) ω) ^ 2 + 2 * (D.comp (t k.castSucc) ω) ^ 2 := by
        nlinarith [sq_nonneg (D.comp (t k.succ) ω + D.comp (t k.castSucc) ω)]
      change _ ≤ 2 * B ^ 2 * (D.comp (t k.succ) ω) ^ 2 + 2 * B ^ 2 * (D.comp (t k.castSucc) ω) ^ 2
      have h1 : (if t k.succ < s then γ k ω a else 0) ^ 2 *
          (D.comp (t k.succ) ω - D.comp (t k.castSucc) ω) ^ 2 ≤
          B ^ 2 * (2 * (D.comp (t k.succ) ω) ^ 2 + 2 * (D.comp (t k.castSucc) ω) ^ 2) :=
        mul_le_mul hH2 hM2 (sq_nonneg _) (sq_nonneg _)
      linarith
    have hmem (k : Fin n) : MemLp (fun ω ↦ (if t k.succ < s then γ k ω a else 0) *
        (D.comp (t k.succ) ω - D.comp (t k.castSucc) ω)) 2 μ :=
      (memLp_two_iff_integrable_sq
        ((((hsm k).mono (ℱ.le _)).mul (((D.comp_adapted (t k.succ)).mono (ℱ.le _)).sub
          ((D.comp_adapted (t k.castSucc)).mono (ℱ.le _)))).aestronglyMeasurable)).mpr (hsq k)
    exact (memLp_finsetSum Finset.univ fun k _ ↦ hmem k).integrable_sq
  have hnorm_eq : (fun ω ↦ ‖jumpStepProcess D t γ s ω‖ ^ 2) =
      fun ω ↦ ∑ a : Fin d, (jumpStepProcess D t γ s ω a) ^ 2 := by
    ext ω; rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm_eq, integral_finsetSum _ fun a _ ↦ hi_a a]
  calc ∑ a : Fin d, ∫ ω, (jumpStepProcess D t γ s ω a) ^ 2 ∂μ
      ≤ ∑ _a : Fin d, (rate : ℝ) * B ^ 2 * ((t (Fin.last n) : ℝ) - (t 0 : ℝ)) :=
        Finset.sum_le_sum fun a _ ↦ jumpStepProcess_coord_l2_le D ht hγ_meas hB_nn hγ_bd s a
    _ = (d : ℝ) * (rate : ℝ) * B ^ 2 * ((t (Fin.last n) : ℝ) - (t 0 : ℝ)) := by simp [mul_assoc]

/-- Shift controlled Brownian SDE data by a strongly predictable `L²_loc` jump process `J`. -/
def ControlledJumpDiffusionData.shiftData {rate : ℝ≥0}
    (J : ControlledJumpDiffusionData ℱ μ d m U rate)
    (Jp : ℝ≥0 → Ω → MultiState d)
    (hJp_pred : IsStronglyPredictable ℱ Jp)
    (hJp_mem : ∀ T : ℝ≥0, MemLp (Function.uncurry Jp) 2 (trimMeasureT (μ := μ) T ℱ)) :
    ControlledMultiSDEData ℱ μ d m U where
  drift s ω x u := J.drift s ω (x + Jp s ω) u
  diff s ω x u j := J.diff s ω (x + Jp s ω) u j
  driftLip := J.driftLip
  diffLip := J.diffLip
  drift_lipschitz s ω u := LipschitzWith.of_dist_le_mul fun x y ↦ by
    have h := (J.drift_lipschitz s ω u).dist_le_mul (x + Jp s ω) (y + Jp s ω)
    simpa [dist_eq_norm, add_sub_add_right_eq_sub] using h
  diff_lipschitz s ω u j := LipschitzWith.of_dist_le_mul fun x y ↦ by
    have h := (J.diff_lipschitz s ω u j).dist_le_mul (x + Jp s ω) (y + Jp s ω)
    simpa [dist_eq_norm, add_sub_add_right_eq_sub] using h
  drift_predictable hX hu := J.drift_predictable (hX.add hJp_pred) hu
  diff_predictable hX hu j := J.diff_predictable (hX.add hJp_pred) hu j
  drift_zero_memLp T {u} hu := by
    have hsm : StronglyMeasurable[ℱ.predictable]
        (fun z : ℝ≥0 × Ω ↦ J.drift z.1 z.2 (0 + Jp z.1 z.2) (u z.1 z.2)) :=
      J.drift_predictable (X := fun s ω ↦ (0 : MultiState d) + Jp s ω)
        (stronglyMeasurable_const.add hJp_pred) hu
    have hdom := (J.drift_zero_memLp T hu).norm.add ((hJp_mem T).norm.const_mul (J.driftLip : ℝ))
    refine hdom.mono' hsm.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    have hlip := (J.drift_lipschitz z.1 z.2 (u z.1 z.2)).dist_le_mul (0 + Jp z.1 z.2) 0
    simp only [dist_eq_norm, sub_zero] at hlip
    rw [zero_add] at hlip
    calc ‖J.drift z.1 z.2 (0 + Jp z.1 z.2) (u z.1 z.2)‖
        ≤ ‖J.drift z.1 z.2 0 (u z.1 z.2)‖ +
            ‖J.drift z.1 z.2 (0 + Jp z.1 z.2) (u z.1 z.2) - J.drift z.1 z.2 0 (u z.1 z.2)‖ := by
          simpa using norm_add_le (J.drift z.1 z.2 0 (u z.1 z.2))
            (J.drift z.1 z.2 (0 + Jp z.1 z.2) (u z.1 z.2) - J.drift z.1 z.2 0 (u z.1 z.2))
      _ ≤ ‖J.drift z.1 z.2 0 (u z.1 z.2)‖ + (J.driftLip : ℝ) * ‖Jp z.1 z.2‖ := by
          rw [zero_add]; exact add_le_add le_rfl hlip
  diff_zero_memLp T {u} hu j := by
    have hsm : StronglyMeasurable[ℱ.predictable]
        (fun z : ℝ≥0 × Ω ↦ J.diff z.1 z.2 (0 + Jp z.1 z.2) (u z.1 z.2) j) :=
      J.diff_predictable (X := fun s ω ↦ (0 : MultiState d) + Jp s ω)
        (stronglyMeasurable_const.add hJp_pred) hu j
    have hdom := (J.diff_zero_memLp T hu j).norm.add ((hJp_mem T).norm.const_mul (J.diffLip : ℝ))
    refine hdom.mono' hsm.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    have hlip := (J.diff_lipschitz z.1 z.2 (u z.1 z.2) j).dist_le_mul (0 + Jp z.1 z.2) 0
    simp only [dist_eq_norm, sub_zero] at hlip
    rw [zero_add] at hlip
    calc ‖J.diff z.1 z.2 (0 + Jp z.1 z.2) (u z.1 z.2) j‖
        ≤ ‖J.diff z.1 z.2 0 (u z.1 z.2) j‖ +
            ‖J.diff z.1 z.2 (0 + Jp z.1 z.2) (u z.1 z.2) j - J.diff z.1 z.2 0 (u z.1 z.2) j‖ := by
          simpa using norm_add_le (J.diff z.1 z.2 0 (u z.1 z.2) j)
            (J.diff z.1 z.2 (0 + Jp z.1 z.2) (u z.1 z.2) j - J.diff z.1 z.2 0 (u z.1 z.2) j)
      _ ≤ ‖J.diff z.1 z.2 0 (u z.1 z.2) j‖ + (J.diffLip : ℝ) * ‖Jp z.1 z.2‖ := by
          rw [zero_add]; exact add_le_add le_rfl hlip

omit [IsProbabilityMeasure μ] in
private lemma memLp_jumpStepProcess_at {rate : ℝ≥0}
    (D : CompensatedPoissonDriver ℱ μ rate)
    {n : ℕ} (t : Fin (n + 1) → ℝ≥0) {γ : Fin n → Ω → MultiState d}
    (hγ_meas : ∀ k, StronglyMeasurable[ℱ (t k.castSucc)] (γ k))
    {B : ℝ} (_hB_nn : 0 ≤ B) (hγ_bd : ∀ k ω, ‖γ k ω‖ ≤ B) (s : ℝ≥0) :
    MemLp (jumpStepProcess D t γ s) 2 μ := by
  have := D.isProbability
  have hterm (k : Fin n) : MemLp (fun ω ↦ if t k.succ < s then
      (D.comp (t k.succ) ω - D.comp (t k.castSucc) ω) • γ k ω else 0) 2 μ := by
    have hsm : StronglyMeasurable (fun ω ↦ if t k.succ < s then
        (D.comp (t k.succ) ω - D.comp (t k.castSucc) ω) • γ k ω else 0) := by
      by_cases h : t k.succ < s
      · simp only [ite_eq_left h]
        exact (((D.comp_adapted (t k.succ)).mono (ℱ.le _)).sub
          ((D.comp_adapted (t k.castSucc)).mono (ℱ.le _))).smul ((hγ_meas k).mono (ℱ.le _))
      · simp only [ite_eq_right h]; exact stronglyMeasurable_const
    refine (memLp_two_iff_integrable_sq_norm hsm.aestronglyMeasurable).mpr ?_
    have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
    refine (((D.integrable_sq (t k.succ)).const_mul (2 * B ^ 2)).add
      ((D.integrable_sq (t k.castSucc)).const_mul (2 * B ^ 2))).mono'
      (hsm.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases h : t k.succ < s
    · simp only [ite_eq_left h, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have h1 : ‖γ k ω‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hγ_bd k ω) 2
      have h2 : (D.comp (t k.succ) ω - D.comp (t k.castSucc) ω) ^ 2 ≤
          2 * (D.comp (t k.succ) ω) ^ 2 + 2 * (D.comp (t k.castSucc) ω) ^ 2 := by
        nlinarith [sq_nonneg (D.comp (t k.succ) ω + D.comp (t k.castSucc) ω)]
      change _ ≤ 2 * B ^ 2 * (D.comp (t k.succ) ω) ^ 2 +
        2 * B ^ 2 * (D.comp (t k.castSucc) ω) ^ 2
      nlinarith [mul_le_mul h1 h2 (sq_nonneg _) hB2]
    · simp only [ite_eq_right h, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
      change 0 ≤ 2 * B ^ 2 * (D.comp (t k.succ) ω) ^ 2 +
        2 * B ^ 2 * (D.comp (t k.castSucc) ω) ^ 2
      positivity
  exact memLp_finsetSum Finset.univ fun k _ ↦ hterm k

/-- **Coupled `L²` moment bound for a multidimensional controlled jump-diffusion SDE (`16.04`).**
For any coupled solution `X = Z + Jp` where `Jp` is the predictable compensated Poisson jump
process driven by `γ_k(ω) = J.jumpAmp (t k) ω (X (t k) ω) (u (t k) ω)` and `Z` solves the shifted
Brownian SDE `J.shiftData Jp` on `[0, T]`, the state process `X` satisfies an explicit exponential
`L²` bound depending on `X₀`, `u`, `J.growth`, `J.jumpBound`, `rate`, `d`, `m`, and `T`.
This differs from Chapter 1, Section 6 of [yongzhou1999] by proving the coupled bound directly on
the `CompensatedPoissonDriver` grid interface using `poissonSimpleIntegral_isometry`. -/
@[main_result, cite yongzhou1999 "Chapter 1, Section 6" (relation := adapted)]
theorem controlled_jump_diffusion_l2_bound {W : Fin m → ℝ≥0 → Ω → ℝ} {rate : ℝ≥0}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (J : ControlledJumpDiffusionData ℱ μ d m U rate)
    {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht : Monotone t) (htT : t (Fin.last n) ≤ T)
    {constraint : ℝ≥0 → Ω → Set U}
    (u : Probability.Multidim.AdmissibleControl ℱ U constraint)
    (hu_mem : MemLp (Function.uncurry u.control) 2 (trimMeasureT (μ := μ) T ℱ))
    {γ : Fin n → Ω → MultiState d}
    (hγ_meas : ∀ k, StronglyMeasurable[ℱ (t k.castSucc)] (γ k))
    (hγ_bd : ∀ k ω, ‖γ k ω‖ ≤ (J.jumpBound : ℝ))
    (hJp_pred : IsStronglyPredictable ℱ (jumpStepProcess J.driver t γ))
    (hJp_mem : ∀ T' : ℝ≥0, MemLp (Function.uncurry (jumpStepProcess J.driver t γ)) 2
      (trimMeasureT (μ := μ) T' ℱ))
    {X₀ : Ω → MultiState d} (_hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    {Z : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hZ : IsMultiSDESolution hW T
      ((J.shiftData (jumpStepProcess J.driver t γ) hJp_pred hJp_mem).toNonautonomousData
        u.predictable) X₀ Z bZ HZ) :
    let X := fun s ω ↦ Z s ω + jumpStepProcess J.driver t γ s ω
    let J2 : ℝ := (d : ℝ) * (rate : ℝ) * (J.jumpBound : ℝ) ^ 2 * (T : ℝ)
    let U2 : ℝ := 3 * ((T : ℝ) + ∫ z, ‖u.control z.1 z.2‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) +
      (T : ℝ) * J2)
    let G2 : ℝ := 2 * (J.growth : ℝ) ^ 2
    ∀ s ≤ T, ∫ ω, ‖X s ω‖ ^ 2 ∂μ ≤
      2 * ((3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) + 6 * ((T : ℝ) + (m : ℝ)) * G2 * U2) *
        Real.exp (6 * ((T : ℝ) + (m : ℝ)) * G2 * s)) + 2 * J2 := by
  intro X J2 U2 G2
  let Jp := jumpStepProcess J.driver t γ
  have hJp_l2 : ∀ s ≤ T, ∫ ω, ‖Jp s ω‖ ^ 2 ∂μ ≤ J2 := fun s _ ↦ by
    have h1 := jumpStepProcess_l2_le J.driver ht hγ_meas J.jumpBound.coe_nonneg hγ_bd s
    have hspan : (t (Fin.last n) : ℝ) - (t 0 : ℝ) ≤ (T : ℝ) := by
      linarith [(t 0).coe_nonneg, show (t (Fin.last n) : ℝ) ≤ (T : ℝ) from htT]
    exact h1.trans (mul_le_mul_of_nonneg_left hspan (by positivity))
  have hmass : (trimMeasureT (μ := μ) T ℱ).real Set.univ = (T : ℝ) := by
    rw [Measure.real, trimMeasureT, trim_measurableSet_eq _ MeasurableSet.univ,
      ← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := μ), mul_one, timeMeasureT,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      MathFin.ItoIntegralL2.timeMeasure_Ioc,
      ENNReal.toReal_ofReal (by rw [NNReal.coe_zero, sub_zero]; exact T.coe_nonneg),
      NNReal.coe_zero, sub_zero]
  have hJp_int_T : ∫ z, ‖Jp z.1 z.2‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) ≤ (T : ℝ) * J2 := by
    have hprod : Integrable (fun z : ℝ≥0 × Ω ↦ ‖Jp z.1 z.2‖ ^ 2) ((timeMeasureT T).prod μ) :=
      (memLp_of_memLp_trim ℱ.predictable_le_prod (hJp_mem T)).norm.integrable_sq
    have htrim_eq : ∫ z, ‖Jp z.1 z.2‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) =
        ∫ s in Set.Ioc (0 : ℝ≥0) T, (∫ ω, ‖Jp s ω‖ ^ 2 ∂μ) ∂timeMeasure := by
      have hsm_sq : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ ‖Jp z.1 z.2‖ ^ 2) :=
        hJp_pred.norm.pow 2
      have h1 : ∫ z, ‖Jp z.1 z.2‖ ^ 2 ∂(((timeMeasureT T).prod μ).trim ℱ.predictable_le_prod) =
          ∫ z, ‖Jp z.1 z.2‖ ^ 2 ∂((timeMeasureT T).prod μ) :=
        (integral_trim ℱ.predictable_le_prod hsm_sq).symm
      rw [trimMeasureT, h1, integral_prod _ hprod]
      rfl
    rw [htrim_eq]
    calc ∫ s in Set.Ioc (0 : ℝ≥0) T, (∫ ω, ‖Jp s ω‖ ^ 2 ∂μ) ∂timeMeasure
        ≤ ∫ _s in Set.Ioc (0 : ℝ≥0) T, J2 ∂timeMeasure := by
          refine setIntegral_mono_on hprod.integral_prod_left ?_ measurableSet_Ioc
            fun s hs ↦ hJp_l2 s hs.2
          exact integrableOn_const (by
            rw [MathFin.ItoIntegralL2.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
      _ = (T : ℝ) * J2 := by
          rw [setIntegral_const, Measure.real, MathFin.ItoIntegralL2.timeMeasure_Ioc,
            ENNReal.toReal_ofReal (by rw [NNReal.coe_zero, sub_zero]; exact T.coe_nonneg),
            NNReal.coe_zero, sub_zero, smul_eq_mul]
  let w (z : ℝ≥0 × Ω) : ℝ := 1 + ‖u.control z.1 z.2‖ + ‖Jp z.1 z.2‖
  have h1_int : Integrable (fun _ : ℝ≥0 × Ω ↦ (1 : ℝ)) (trimMeasureT (μ := μ) T ℱ) :=
    integrable_const (1 : ℝ)
  have hu_int : Integrable (fun z : ℝ≥0 × Ω ↦ ‖u.control z.1 z.2‖ ^ 2)
      (trimMeasureT (μ := μ) T ℱ) := hu_mem.norm.integrable_sq
  have hJp_int : Integrable (fun z : ℝ≥0 × Ω ↦ ‖Jp z.1 z.2‖ ^ 2)
      (trimMeasureT (μ := μ) T ℱ) := (hJp_mem T).norm.integrable_sq
  have hw_int : Integrable (fun z ↦ w z ^ 2) (trimMeasureT (μ := μ) T ℱ) :=
    (((memLp_const (1 : ℝ)).add hu_mem.norm).add (hJp_mem T).norm).integrable_sq
  have hw_le : ∫ z, w z ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) ≤ U2 := by
    have hi_r : Integrable (fun z : ℝ≥0 × Ω ↦ 3 * (1 + ‖u.control z.1 z.2‖ ^ 2 + ‖Jp z.1 z.2‖ ^ 2))
        (trimMeasureT (μ := μ) T ℱ) := ((h1_int.add hu_int).add hJp_int).const_mul 3
    have h1_eq : ∫ _z : ℝ≥0 × Ω, (1 : ℝ) ∂(trimMeasureT (μ := μ) T ℱ) = (T : ℝ) := by
      rw [integral_const, smul_eq_mul, mul_one, hmass]
    calc ∫ z, w z ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)
        ≤ ∫ z, 3 * (1 + ‖u.control z.1 z.2‖ ^ 2 + ‖Jp z.1 z.2‖ ^ 2)
            ∂(trimMeasureT (μ := μ) T ℱ) :=
          integral_mono hw_int hi_r fun z ↦ by
            dsimp only [w]
            nlinarith [sq_nonneg (1 - ‖u.control z.1 z.2‖), sq_nonneg (1 - ‖Jp z.1 z.2‖),
              sq_nonneg (‖u.control z.1 z.2‖ - ‖Jp z.1 z.2‖)]
      _ = 3 * ((T : ℝ) + ∫ z, ‖u.control z.1 z.2‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) +
            ∫ z, ‖Jp z.1 z.2‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)) := by
          have hadd1 : ∫ z, (1 + ‖u.control z.1 z.2‖ ^ 2 + ‖Jp z.1 z.2‖ ^ 2)
                ∂(trimMeasureT (μ := μ) T ℱ) =
              ∫ z, (1 + ‖u.control z.1 z.2‖ ^ 2) ∂(trimMeasureT (μ := μ) T ℱ) +
                ∫ z, ‖Jp z.1 z.2‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) :=
            integral_add (h1_int.add hu_int) hJp_int
          have hadd2 : ∫ z, (1 + ‖u.control z.1 z.2‖ ^ 2) ∂(trimMeasureT (μ := μ) T ℱ) =
              ∫ _z : ℝ≥0 × Ω, (1 : ℝ) ∂(trimMeasureT (μ := μ) T ℱ) +
                ∫ z, ‖u.control z.1 z.2‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) :=
            integral_add h1_int hu_int
          rw [integral_const_mul, hadd1, hadd2, h1_eq]
      _ ≤ U2 := by dsimp only [U2]; linarith
  -- Apply linear-growth Grönwall bound to `Z`.
  let ZZ : PredictableMultiL2 μ ℱ T d := hZ.memLp.toLp (Function.uncurry Z)
  have hZZ_ae : ⇑ZZ =ᵐ[trimMeasureT (μ := μ) T ℱ] Function.uncurry Z := hZ.memLp.coeFn_toLp
  let A : ℝ := 3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) + 6 * ((T : ℝ) + (m : ℝ)) * G2 * U2
  let K : ℝ := 6 * ((T : ℝ) + (m : ℝ)) * G2
  have hG2_nn : 0 ≤ G2 := by dsimp only [G2]; positivity
  have hU2_nn : 0 ≤ U2 := by
    dsimp only [U2]; refine mul_nonneg (by norm_num) ?_
    exact add_nonneg (add_nonneg T.coe_nonneg (integral_nonneg fun _ ↦ sq_nonneg _))
      (mul_nonneg T.coe_nonneg (by dsimp only [J2]; positivity))
  have hA_nn : 0 ≤ A := add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hG2_nn) hU2_nn)
  have hK_nn : 0 ≤ K := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hG2_nn
  have hZZ_int : Integrable (fun z ↦ ‖ZZ z‖ ^ 2) (trimMeasureT (μ := μ) T ℱ) :=
    (Lp.memLp ZZ).norm.integrable_sq
  have h_pt : ∀ s ≤ T, ∫ ω, ‖Z s ω‖ ^ 2 ∂μ ≤ A + K * multiBandEnergy T s ZZ := by
    intro s hsT
    have hi0 := hX₀_mem.norm.integrable_sq
    have hid : Integrable (fun ω ↦ ‖multiDriftProcess T ℱ bZ s ω‖ ^ 2) μ := by
      simpa [multiDriftProcess_zero] using
        (multiDriftProcess_memLp_sub T ℱ bZ (zero_le (a := s)) hsT).norm.integrable_sq
    have hii := (multiItoIntegralAt_memLp hW T HZ hsT).norm.integrable_sq
    have hsplit : ∫ ω, ‖Z s ω‖ ^ 2 ∂μ ≤
        3 * ∫ ω, ‖X₀ ω‖ ^ 2 ∂μ + 3 * ∫ ω, ‖multiDriftProcess T ℱ bZ s ω‖ ^ 2 ∂μ +
        3 * ∫ ω, ‖multiItoIntegralAt hW T HZ s ω‖ ^ 2 ∂μ := by
      have h_int_eq : ∫ ω, (3 * ‖X₀ ω‖ ^ 2 + 3 * ‖multiDriftProcess T ℱ bZ s ω‖ ^ 2 +
            3 * ‖multiItoIntegralAt hW T HZ s ω‖ ^ 2) ∂μ =
          3 * ∫ ω, ‖X₀ ω‖ ^ 2 ∂μ + 3 * ∫ ω, ‖multiDriftProcess T ℱ bZ s ω‖ ^ 2 ∂μ +
          3 * ∫ ω, ‖multiItoIntegralAt hW T HZ s ω‖ ^ 2 ∂μ := by
        rw [integral_add
          (f := fun ω ↦ 3 * ‖X₀ ω‖ ^ 2 + 3 * ‖multiDriftProcess T ℱ bZ s ω‖ ^ 2)
          (g := fun ω ↦ 3 * ‖multiItoIntegralAt hW T HZ s ω‖ ^ 2)
          ((hi0.const_mul 3).add (hid.const_mul 3)) (hii.const_mul 3),
          integral_add (f := fun ω ↦ 3 * ‖X₀ ω‖ ^ 2)
          (g := fun ω ↦ 3 * ‖multiDriftProcess T ℱ bZ s ω‖ ^ 2)
          (hi0.const_mul 3) (hid.const_mul 3),
          integral_const_mul, integral_const_mul, integral_const_mul]
      rw [← h_int_eq]
      refine integral_mono_ae
        ((multiItoProcess_memLp hW T hX₀_mem bZ HZ hsT).norm.integrable_sq.congr
          (hZ.equation.mono fun ω hω ↦ by dsimp only; rw [← hω s hsT]))
        (((hi0.const_mul 3).add (hid.const_mul 3)).add (hii.const_mul 3))
        (hZ.equation.mono fun ω hω ↦ ?_)
      dsimp only; rw [hω s hsT]
      have htri : ‖multiItoProcess hW T X₀ bZ HZ s ω‖ ≤
          ‖X₀ ω‖ + ‖multiDriftProcess T ℱ bZ s ω‖ + ‖multiItoIntegralAt hW T HZ s ω‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hsq : (‖X₀ ω‖ + ‖multiDriftProcess T ℱ bZ s ω‖ +
          ‖multiItoIntegralAt hW T HZ s ω‖) ^ 2 ≤
          3 * ‖X₀ ω‖ ^ 2 + 3 * ‖multiDriftProcess T ℱ bZ s ω‖ ^ 2 +
            3 * ‖multiItoIntegralAt hW T HZ s ω‖ ^ 2 := by
        nlinarith [sq_nonneg (‖X₀ ω‖ - ‖multiDriftProcess T ℱ bZ s ω‖),
          sq_nonneg (‖X₀ ω‖ - ‖multiItoIntegralAt hW T HZ s ω‖),
          sq_nonneg (‖multiDriftProcess T ℱ bZ s ω‖ - ‖multiItoIntegralAt hW T HZ s ω‖)]
      exact (sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact htri)).trans hsq
    have h_rhs_int : IntegrableOn (fun z : ℝ≥0 × Ω ↦ G2 * w z ^ 2 + G2 * ‖ZZ z‖ ^ 2)
        (Set.Ioc 0 s ×ˢ Set.univ) (trimMeasureT (μ := μ) T ℱ) :=
      ((hw_int.const_mul G2).add (hZZ_int.const_mul G2)).integrableOn
    have h_rhs_le : ∫ z in Set.Ioc 0 s ×ˢ Set.univ, (G2 * w z ^ 2 + G2 * ‖ZZ z‖ ^ 2)
        ∂(trimMeasureT (μ := μ) T ℱ) ≤ G2 * U2 + G2 * multiBandEnergy T s ZZ := by
      rw [integral_add (hw_int.const_mul G2).integrableOn (hZZ_int.const_mul G2).integrableOn,
        integral_const_mul, integral_const_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          ((setIntegral_le_integral hw_int (ae_of_all _ fun _ ↦ sq_nonneg _)).trans hw_le) hG2_nn)
        le_rfl
    have hdrift_bd : ∫ ω, ‖multiDriftProcess T ℱ bZ s ω‖ ^ 2 ∂μ ≤
        (T : ℝ) * (G2 * U2 + G2 * multiBandEnergy T s ZZ) := by
      have h0 := multiDriftProcess_norm_sq_sub_le T ℱ bZ (zero_le (a := s)) hsT
      simp only [multiDriftProcess_zero, sub_zero, NNReal.coe_zero] at h0
      have hi_l (a : Fin d) : IntegrableOn (fun z ↦ (bZ a z) ^ 2)
          (Set.Ioc 0 s ×ˢ Set.univ) (trimMeasureT (μ := μ) T ℱ) :=
        (Lp.memLp (bZ a)).integrable_sq.integrableOn
      have hb_sum : ∑ a : Fin d, ∫ z in Set.Ioc 0 s ×ˢ Set.univ, (bZ a z) ^ 2
            ∂(trimMeasureT (μ := μ) T ℱ) ≤ G2 * U2 + G2 * multiBandEnergy T s ZZ := by
        refine (show _ ≤ ∫ z in Set.Ioc 0 s ×ˢ Set.univ, _
            ∂(trimMeasureT (μ := μ) T ℱ) from ?_).trans h_rhs_le
        rw [← integral_finsetSum Finset.univ fun a _ ↦ hi_l a]
        refine setIntegral_mono_ae_restrict (integrable_finsetSum Finset.univ fun a _ ↦ hi_l a)
          h_rhs_int (ae_restrict_of_ae ?_)
        filter_upwards [ae_all_iff.mpr hZ.drift_ae, hZZ_ae] with z hbz hz
        have hnorm_eq : ∑ a : Fin d, (bZ a z) ^ 2 =
            ‖J.drift z.1 z.2 (Z z.1 z.2 + Jp z.1 z.2) (u.control z.1 z.2)‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [hbz a]; rfl
        have hg := J.drift_growth z.1 z.2 (Z z.1 z.2 + Jp z.1 z.2) (u.control z.1 z.2)
        have htri := norm_add_le (Z z.1 z.2) (Jp z.1 z.2)
        have hstep : ‖J.drift z.1 z.2 (Z z.1 z.2 + Jp z.1 z.2) (u.control z.1 z.2)‖ ≤
            (J.growth : ℝ) * (w z + ‖ZZ z‖) := by
          rw [show ‖ZZ z‖ = ‖Z z.1 z.2‖ by rw [hz]; rfl]
          exact hg.trans (mul_le_mul_of_nonneg_left
            (by dsimp only [w]; linarith) J.growth.coe_nonneg)
        rw [hnorm_eq]; dsimp only [G2]
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hstep 2, sq_nonneg (w z - ‖ZZ z‖)]
      have h_nn : 0 ≤ ∑ a : Fin d, ∫ z in Set.Ioc 0 s ×ˢ Set.univ, (bZ a z) ^ 2
          ∂(trimMeasureT (μ := μ) T ℱ) :=
        Finset.sum_nonneg fun _ _ ↦ setIntegral_nonneg
          (measurableSet_predictable_Ioc_prod 0 s MeasurableSet.univ) fun _ _ ↦ sq_nonneg _
      exact h0.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hsT) h_nn).trans
        (mul_le_mul_of_nonneg_left hb_sum T.coe_nonneg))
    have hdiff_bd : ∫ ω, ‖multiItoIntegralAt hW T HZ s ω‖ ^ 2 ∂μ ≤
        (m : ℝ) * (G2 * U2 + G2 * multiBandEnergy T s ZZ) := by
      rw [multiItoIntegralAt_isometry hW T HZ hsT, Finset.sum_comm]
      have hper_j (j : Fin m) : ∑ a : Fin d, ∫ z in Set.Ioc 0 s ×ˢ Set.univ, (HZ a j z) ^ 2
            ∂(trimMeasureT (μ := μ) T ℱ) ≤ G2 * U2 + G2 * multiBandEnergy T s ZZ := by
        have hi_l (a : Fin d) : IntegrableOn (fun z ↦ (HZ a j z) ^ 2)
            (Set.Ioc 0 s ×ˢ Set.univ) (trimMeasureT (μ := μ) T ℱ) :=
          (Lp.memLp (HZ a j)).integrable_sq.integrableOn
        refine (show _ ≤ ∫ z in Set.Ioc 0 s ×ˢ Set.univ, _
            ∂(trimMeasureT (μ := μ) T ℱ) from ?_).trans h_rhs_le
        rw [← integral_finsetSum Finset.univ fun a _ ↦ hi_l a]
        refine setIntegral_mono_ae_restrict (integrable_finsetSum Finset.univ fun a _ ↦ hi_l a)
          h_rhs_int (ae_restrict_of_ae ?_)
        filter_upwards [ae_all_iff.mpr fun a : Fin d ↦ hZ.diff_ae a j, hZZ_ae] with z hhz hz
        have hnorm_eq : ∑ a : Fin d, (HZ a j z) ^ 2 =
            ‖J.diff z.1 z.2 (Z z.1 z.2 + Jp z.1 z.2) (u.control z.1 z.2) j‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [hhz a]; rfl
        have hg := J.diff_growth z.1 z.2 (Z z.1 z.2 + Jp z.1 z.2) (u.control z.1 z.2) j
        have htri := norm_add_le (Z z.1 z.2) (Jp z.1 z.2)
        have hstep : ‖J.diff z.1 z.2 (Z z.1 z.2 + Jp z.1 z.2) (u.control z.1 z.2) j‖ ≤
            (J.growth : ℝ) * (w z + ‖ZZ z‖) := by
          rw [show ‖ZZ z‖ = ‖Z z.1 z.2‖ by rw [hz]; rfl]
          exact hg.trans (mul_le_mul_of_nonneg_left
            (by dsimp only [w]; linarith) J.growth.coe_nonneg)
        rw [hnorm_eq]; dsimp only [G2]
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hstep 2, sq_nonneg (w z - ‖ZZ z‖)]
      calc ∑ j : Fin m, ∑ a : Fin d, ∫ z in Set.Ioc 0 s ×ˢ Set.univ, (HZ a j z) ^ 2
              ∂(trimMeasureT (μ := μ) T ℱ)
          ≤ ∑ _j : Fin m, (G2 * U2 + G2 * multiBandEnergy T s ZZ) :=
            Finset.sum_le_sum fun j _ ↦ hper_j j
        _ = (m : ℝ) * (G2 * U2 + G2 * multiBandEnergy T s ZZ) := by
            simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, mul_add]
    have hmb_nn : 0 ≤ multiBandEnergy T s ZZ :=
      setIntegral_nonneg (measurableSet_predictable_Ioc_prod 0 s MeasurableSet.univ)
        fun _ _ ↦ sq_nonneg _
    dsimp only [A, K]
    nlinarith [hdrift_bd, hdiff_bd, hG2_nn, hU2_nn, hmb_nn, T.coe_nonneg,
      Nat.cast_nonneg (α := ℝ) m]
  let φ : ℝ → ℝ := fun r ↦ ∫ ω, ‖Z (Real.toNNReal r) ω‖ ^ 2 ∂μ
  let M : ℝ := A + K * ∫ z, ‖ZZ z‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)
  have h_bdd : ∀ s ≤ T, ∫ ω, ‖Z s ω‖ ^ 2 ∂μ ≤ M := fun s hsT ↦ by
    have hmb : multiBandEnergy T s ZZ ≤ ∫ z, ‖ZZ z‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) :=
      setIntegral_le_integral (Lp.memLp ZZ).norm.integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _)
    exact (h_pt s hsT).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmb hK_nn))
  have hZ_prod : Integrable (fun z : ℝ≥0 × Ω ↦ ‖Z z.1 z.2‖ ^ 2) ((timeMeasureT T).prod μ) :=
    (memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp ZZ)).norm.integrable_sq.congr
      ((ae_eq_of_ae_eq_trim hZZ_ae).mono fun z hz ↦ by
        change ZZ z = Function.uncurry Z z at hz
        dsimp only [Function.uncurry] at hz; dsimp only; rw [hz])
  have h_time_int : IntegrableOn (fun r : ℝ≥0 ↦ φ r) (Set.Ioc 0 T) timeMeasure := by
    have h1 : IntegrableOn (fun r : ℝ≥0 ↦ ∫ ω, ‖Z r ω‖ ^ 2 ∂μ)
        (Set.Ioc 0 T) timeMeasure := hZ_prod.integral_prod_left
    exact h1.congr_fun (fun r _ ↦ by simp [φ]) measurableSet_Ioc
  have h_gron := multi_integral_gronwall_le (T := (T : ℝ)) (A := A) (K := K) (M := M)
    hA_nn hK_nn (integrableOn_vol_of_timeMeasure h_time_int)
    (fun r hr ↦ h_bdd (Real.toNNReal r) (Real.toNNReal_le_iff_le_coe.mpr hr.2))
    (fun r hr ↦ by
      let r' : ℝ≥0 := ⟨r, hr.1⟩
      have hband : multiBandEnergy T r' ZZ = ∫ v in Set.Ioc (0 : ℝ) (r' : ℝ), φ v := by
        rw [multiBandEnergy_eq_slices T hr.2 ZZ hZZ_ae,
          ← setIntegral_timeMeasure_eq_vol (f := φ) r']
        exact setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ by simp [φ]
      change ∫ ω, ‖Z (Real.toNNReal r) ω‖ ^ 2 ∂μ ≤ A + K * ∫ v in Set.Ioc (0 : ℝ) (r' : ℝ), φ v
      rw [Real.toNNReal_of_nonneg hr.1, ← hband]
      exact h_pt r' hr.2)
  intro s hsT
  have hZ_bd : ∫ ω, ‖Z s ω‖ ^ 2 ∂μ ≤ A * Real.exp (K * s) := by
    simpa [φ] using h_gron (s : ℝ) ⟨s.coe_nonneg, hsT⟩
  have hZ_int_s : Integrable (fun ω ↦ ‖Z s ω‖ ^ 2) μ :=
    (multiItoProcess_memLp hW T hX₀_mem bZ HZ hsT).norm.integrable_sq.congr
      (hZ.equation.mono fun ω hω ↦ by dsimp only; rw [hω s hsT])
  have hJp_m_s : MemLp (Jp s) 2 μ :=
    memLp_jumpStepProcess_at J.driver t hγ_meas J.jumpBound.coe_nonneg hγ_bd s
  have hJp_int_s : Integrable (fun ω ↦ ‖Jp s ω‖ ^ 2) μ := hJp_m_s.norm.integrable_sq
  have hX_int_s : Integrable (fun ω ↦ ‖X s ω‖ ^ 2) μ := by
    have hZ_m_s : MemLp (Z s) 2 μ :=
      (multiItoProcess_memLp hW T hX₀_mem bZ HZ hsT).ae_eq
        (hZ.equation.mono fun ω hω ↦ (hω s hsT).symm)
    exact (hZ_m_s.add hJp_m_s).norm.integrable_sq
  calc ∫ ω, ‖X s ω‖ ^ 2 ∂μ
      ≤ ∫ ω, (2 * ‖Z s ω‖ ^ 2 + 2 * ‖Jp s ω‖ ^ 2) ∂μ :=
        integral_mono hX_int_s ((hZ_int_s.const_mul 2).add (hJp_int_s.const_mul 2)) fun ω ↦ by
          have htri : ‖X s ω‖ ≤ ‖Z s ω‖ + ‖Jp s ω‖ := norm_add_le (Z s ω) (Jp s ω)
          have hsq : ‖X s ω‖ ^ 2 ≤ (‖Z s ω‖ + ‖Jp s ω‖) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
              exact htri)
          nlinarith [hsq, sq_nonneg (‖Z s ω‖ - ‖Jp s ω‖)]
    _ = 2 * ∫ ω, ‖Z s ω‖ ^ 2 ∂μ + 2 * ∫ ω, ‖Jp s ω‖ ^ 2 ∂μ := by
        rw [integral_add (hZ_int_s.const_mul 2) (hJp_int_s.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * (A * Real.exp (K * s)) + 2 * J2 :=
        add_le_add (mul_le_mul_of_nonneg_left hZ_bd (by norm_num))
          (mul_le_mul_of_nonneg_left (hJp_l2 s hsT) (by norm_num))

/-- **Global existence and uniqueness for a coupled multidimensional controlled jump-diffusion SDE
(`16.04`).**
Given controlled jump-diffusion data `J`, a monotone grid `t : Fin (n + 1) → ℝ≥0`, predictable
bounded jump amplitudes `γ_k`, an admissible control `u`, and an `ℱ₀`-measurable `L²` initial state
`X₀`, there exists a globally path-continuous continuous-part process `Z` such that `X = Z + Jp`
solves the coupled jump-diffusion SDE uniquely up to indistinguishability. This differs from
Chapter 1, Section 6 of [yongzhou1999] by reducing the compensated-Poisson jump coupling to the
shifted multidimensional controlled Brownian SDE via `ControlledJumpDiffusionData.shiftData`. -/
@[main_result, cite yongzhou1999 "Chapter 1, Section 6" (relation := adapted)]
theorem existsUnique_controlled_jump_diffusion_sde {W : Fin m → ℝ≥0 → Ω → ℝ} {rate : ℝ≥0}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (J : ControlledJumpDiffusionData ℱ μ d m U rate)
    {n : ℕ} (t : Fin (n + 1) → ℝ≥0)
    (γ : Fin n → Ω → MultiState d)
    (hJp_pred : IsStronglyPredictable ℱ (jumpStepProcess J.driver t γ))
    (hJp_mem : ∀ T' : ℝ≥0, MemLp (Function.uncurry (jumpStepProcess J.driver t γ)) 2
      (trimMeasureT (μ := μ) T' ℱ))
    {constraint : ℝ≥0 → Ω → Set U}
    (u : Probability.Multidim.AdmissibleControl ℱ U constraint)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ) :
    ∃ Z : ℝ≥0 → Ω → MultiState d,
      IsGlobalControlledSDESolution hW
        (J.shiftData (jumpStepProcess J.driver t γ) hJp_pred hJp_mem) u X₀ Z ∧
      ∀ Z' : ℝ≥0 → Ω → MultiState d,
        IsGlobalControlledSDESolution hW
          (J.shiftData (jumpStepProcess J.driver t γ) hJp_pred hJp_mem) u X₀ Z' →
        ∀ᵐ ω ∂μ, ∀ s : ℝ≥0,
          Z' s ω + jumpStepProcess J.driver t γ s ω = Z s ω + jumpStepProcess J.driver t γ s ω := by
  obtain ⟨Z, hZ, huniq⟩ := existsUnique_controlled_multi_sde hW
    (J.shiftData (jumpStepProcess J.driver t γ) hJp_pred hJp_mem) u hX₀ hX₀_mem
  refine ⟨Z, hZ, fun Z' hZ' ↦ (huniq Z' hZ').mono fun ω hω s ↦ by rw [hω s]⟩

end JumpDiffusion

end OptimizationDynamics.OptimalControl.Stochastic
