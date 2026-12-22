/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonPredictableProcess
import OptimizationDynamics.OptimalControl.Stochastic.MultidimWeakFeedbackHelpers
import OptimizationDynamics.OptimalControl.Stochastic.MultidimWienerLaw
public import OptimizationDynamics.OptimalControl.Stochastic.MultidimIndepBrownian
public import OptimizationDynamics.Probability.Multidim.ItoIntegral
import OptimizationDynamics.OptimalControl.Stochastic.MultidimGirsanov
import OptimizationDynamics.OptimalControl.Stochastic.MultidimGirsanovMartingale
import OptimizationDynamics.Probability.Multidim.GlobalMultiSDE

/-! # Discontinuous Markovian Feedback Weak SDEs and Uniqueness in Law (`16.08`)

This module applies the multidimensional Cameron–Martin–Girsanov theorem (`MultidimGirsanov`) to
establish weak existence and uniqueness in law for multidimensional SDEs with arbitrary
Borel-measurable, uniformly bounded (possibly discontinuous) Markovian feedback drift:

* `IsWeakAdditiveFeedbackSolution`: weak solution `(Ω, ℱ, P, W, X)` on `[0, T]` of
  `dX_t = b(t, X_t) dt + dW_t`, `X_0 = x₀`.
* `IsWeakDiffusionFeedbackSolution`: weak solution `(Ω, ℱ, P, W, X)` on `[0, T]` of
  `dX_t = b(t, X_t) dt + ∑_j σ_j(t, X_t) dW^j_t`, `X_0 = x₀`.
* `exists_weak_solution_measurable_feedback`: every jointly Borel-measurable bounded (possibly
  discontinuous) drift `b : ℝ≥0 → MultiState d → MultiState d` admits a weak solution on `[0, T]`.
* `exists_weak_solution_measurable_feedback_diffusion`: extends weak existence to invertible
  Lipschitz diffusions `σ(t, x)` with uniformly bounded `σ(t, x)⁻¹ b(t, x)`.
* `unique_law_measurable_feedback`: any two weak solutions of `dX_t = b(t, X_t) dt + dW_t` with
  the same Borel-measurable bounded drift `b` and initial state `x₀` have identical path laws on
  `[0, T]`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.ItoIntegralL2
open scoped NNReal ENNReal RealInnerProductSpace

namespace OptimizationDynamics.OptimalControl.Stochastic

open OptimizationDynamics.Probability.Multidim

/-- Canonical `d`-dimensional vector Brownian path `t ↦ (j ↦ W j t ω) ∈ MultiState d`. -/
def multiWienerVec {d : ℕ} {Ω : Type*} (W : Fin d → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : MultiState d :=
  WithLp.toLp 2 fun j : Fin d ↦ W j t ω

/-- A weak solution on `[0, T]` to the additive-noise multidimensional SDE
`dX_t = b(t, X_t) dt + dW_t`, `X_0 = x₀`, with Borel-measurable feedback drift `b`. -/
structure IsWeakAdditiveFeedbackSolution {d : ℕ} (T : ℝ≥0)
    (b : ℝ≥0 → MultiState d → MultiState d) (x₀ : MultiState d)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → MultiState d) : Prop where
  prob : IsProbabilityMeasure P
  brownian : IsIndepCexpFilteredBrownian W ℱ P
  path_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Icc 0 T)
  predictable : IsStronglyPredictable ℱ X
  init_ae : ∀ᵐ ω ∂P, X 0 ω = x₀
  drift_int_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s (X s ω)) (Ioc 0 T) timeMeasure
  sde_ae : ∀ t ≤ T, ∀ᵐ ω ∂P,
    X t ω = x₀ + (∫ s in Ioc (0 : ℝ≥0) t, b s (X s ω) ∂timeMeasure) + multiWienerVec W t ω

/-- A weak solution on `[0, T]` to the multiplicative-noise multidimensional SDE
`dX_t = b(t, X_t) dt + ∑_{j=1}^m σ_j(t, X_t) dW^j_t`, `X_0 = x₀`. -/
structure IsWeakDiffusionFeedbackSolution {d m : ℕ} (T : ℝ≥0)
    (b : ℝ≥0 → MultiState d → MultiState d)
    (σ : ℝ≥0 → MultiState d → Fin m → MultiState d)
    (x₀ : MultiState d)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (W : Fin m → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → MultiState d) : Prop where
  prob : IsProbabilityMeasure P
  brownian : IsIndepCexpFilteredBrownian W ℱ P
  path_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Icc 0 T)
  predictable : IsStronglyPredictable ℱ X
  init_ae : ∀ᵐ ω ∂P, X 0 ω = x₀
  drift_int_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s (X s ω)) (Ioc 0 T) timeMeasure
  diff_integrand : ∃ (H : Fin d → Fin m → PredictableL2 P ℱ T),
    (∀ a j, ∀ᵐ z ∂(trimMeasureT (μ := P) T ℱ), H a j z = (σ z.1 (X z.1 z.2) j).ofLp a) ∧
    (∀ t ≤ T, ∀ᵐ ω ∂P,
      X t ω = x₀ + (∫ s in Ioc (0 : ℝ≥0) t, b s (X s ω) ∂timeMeasure) +
        multiItoIntegralAt brownian.toIsOrthogonalFilteredBrownian T H t ω)

/-- Clamped path restriction `w ↦ (j ↦ (t ↦ x₀_j + w_j(min t T)))` mapping `MultiWienerPath d`
into itself, used to express path laws on `[0, T]`. -/
def shiftedClampedPath {d : ℕ} (_x₀ : MultiState d) (T : ℝ≥0)
    (X : ℝ≥0 → MultiState d) (hcont : ContinuousOn X (Icc 0 T)) : MultiWienerPath d :=
  fun j ↦ ⟨fun t ↦ (X (min t T)).ofLp j,
    (((continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))).comp_continuousOn
      hcont).comp_continuous (continuous_id.min continuous_const)
        (fun t ↦ ⟨bot_le, min_le_right t T⟩)⟩

/-! ### Auxiliary lemmas: predictability, null-set transfer, and zero initial value -/

private lemma fst_nnreal_stronglyPredictable' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ z.1) := by
  have h1 : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ (z.1 : ℝ).toNNReal) :=
    continuous_real_toNNReal.comp_stronglyMeasurable (continuous_fst_stronglyPredictable ℱ)
  exact (funext fun _ ↦ Real.toNNReal_coe : (fun z : ℝ≥0 × Ω ↦ (z.1 : ℝ).toNNReal) = _) ▸ h1

private lemma indep_brownian_eval_zero_ae {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepCexpFilteredBrownian W ℱ P) (j : Fin d) :
    ∀ᵐ ω ∂P, W j 0 ω = 0 := by
  have hl := (hW.brownian j).toIsPreBrownianReal.hasLaw_eval 0
  have h0 : P (W j 0 ⁻¹' {0}ᶜ) = 0 := by
    rw [← Measure.map_apply (hW.measurable j 0) (measurableSet_singleton (0 : ℝ)).compl,
      hl.map_eq]
    simp [gaussianReal_zero_var]
  exact ae_iff.mpr h0

private lemma ae_mem_Ioc_trim {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P] (T : ℝ≥0) :
    ∀ᵐ z ∂(trimMeasureT (μ := P) T ℱ), z.1 ∈ Ioc (0 : ℝ≥0) T := by
  rw [ae_iff]
  have hset : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | z.1 ∈ Ioc (0 : ℝ≥0) T}ᶜ := by
    have : {z : ℝ≥0 × Ω | z.1 ∈ Ioc (0 : ℝ≥0) T}ᶜ = (Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω))ᶜ := by
      ext z; simp
    rw [this]
    exact (measurableSet_predictable_Ioc_prod (𝓕 := ℱ) (0 : ℝ≥0) T MeasurableSet.univ).compl
  change (((timeMeasureT T).prod P).trim ℱ.predictable_le_prod)
    {z : ℝ≥0 × Ω | z.1 ∈ Ioc (0 : ℝ≥0) T}ᶜ = 0
  rw [trim_measurableSet_eq ℱ.predictable_le_prod hset]
  have heq : {z : ℝ≥0 × Ω | z.1 ∈ Ioc (0 : ℝ≥0) T}ᶜ = (Ioc (0 : ℝ≥0) T)ᶜ ×ˢ Set.univ := by
    ext z; simp
  rw [heq, Measure.prod_prod, timeMeasureT,
    Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self,
    measure_empty, zero_mul]

private lemma trimMeasureT_eq_of_measurableSet {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    {S : Set (ℝ≥0 × Ω)} (hS : MeasurableSet[ℱ.predictable] S) :
    trimMeasureT (μ := P) T ℱ S = ((timeMeasureT T).prod P) S := by
  change (((timeMeasureT T).prod P).trim ℱ.predictable_le_prod) S = _
  exact trim_measurableSet_eq ℱ.predictable_le_prod hS

private lemma trimMeasureT_ac_of_ac {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (T : ℝ≥0) (hQ_ac : Q ≪ P) :
    trimMeasureT (μ := Q) T ℱ ≪ trimMeasureT (μ := P) T ℱ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  rw [trimMeasureT_eq_of_measurableSet ℱ P T hs] at h0
  rw [trimMeasureT_eq_of_measurableSet ℱ Q T hs]
  exact Measure.AbsolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl hQ_ac h0

private lemma isStronglyPredictable_add_brownian {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepCexpFilteredBrownian W ℱ P) (x₀ : MultiState d) :
    IsStronglyPredictable ℱ (fun t ω ↦ x₀ + multiWienerVec W t ω) := by
  refine StronglyAdapted.isStronglyPredictable_of_leftContinuous (fun t ↦ ?_) (fun ω t ↦ ?_)
  · let : MeasurableSpace Ω := ℱ t
    exact stronglyMeasurable_const.add ((PiLp.continuous_toLp 2 _).comp_stronglyMeasurable
      (Measurable.stronglyMeasurable (measurable_pi_iff.mpr fun j ↦
        ((hW.brownian j).stronglyAdapted t).measurable)))
  · exact (continuous_const.add ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j ↦ hW.continuous_eval j ω))).continuousWithinAt


/-- **Weak existence for multidimensional Borel-measurable bounded feedback SDEs (`16.08`):**
for any dimension `d : ℕ`, any horizon `T : ℝ≥0`, any initial state `x₀ : MultiState d`, and any
jointly Borel-measurable, uniformly bounded (possibly discontinuous!) drift
`b : ℝ≥0 → MultiState d → MultiState d` with `‖b t x‖ ≤ M`, there exists a weak solution
`(Q, Wt, X)` on the canonical `d`-dimensional product Wiener space `(MultiWienerPath d, ℱ^W)`.

Adapted from [karatzasshreve1991]: differs from Proposition 5.3.6 (which uses a local Novikov
argument for linear-growth drifts) by applying `multidim_girsanov_brownian` directly to the
uniformly bounded predictable drift `θ(s, ω) = b(s, x₀ + W_s(ω))` in arbitrary dimension `d`. -/
@[main_result, cite karatzasshreve1991 "Proposition 5.3.6, weak existence via Girsanov"
  (relation := adapted)]
theorem exists_weak_solution_measurable_feedback {d : ℕ} (T : ℝ≥0)
    (b : ℝ≥0 → MultiState d → MultiState d) {M : ℝ} (hM : 0 ≤ M)
    (hb_meas : Measurable (Function.uncurry b))
    (hb_bd : ∀ t ≤ T, ∀ x : MultiState d, ‖b t x‖ ≤ M)
    (x₀ : MultiState d) :
    ∃ (Q : Measure (MultiWienerPath d))
      (Wt : Fin d → ℝ≥0 → MultiWienerPath d → ℝ)
      (X : ℝ≥0 → MultiWienerPath d → MultiState d),
      IsWeakAdditiveFeedbackSolution T b x₀ (multiWienerFiltration d) Q Wt X := by
  let ℱ := multiWienerFiltration d
  let P := multiWienerMeasure d
  let W := multiWienerCoord d
  have hW : IsIndepCexpFilteredBrownian W ℱ P := isIndepFilteredBrownian_multiWiener d
  let X (t : ℝ≥0) (ω : MultiWienerPath d) : MultiState d := x₀ + multiWienerVec W t ω
  have hX_cont (ω : MultiWienerPath d) : Continuous (fun t : ℝ≥0 ↦ X t ω) :=
    continuous_const.add ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ (ω j).continuous))
  have hX_pred : IsStronglyPredictable ℱ X := isStronglyPredictable_add_brownian hW x₀
  -- Construct predictable `L²` vector `θ j (s, ω) := (b s (X s ω)).ofLp j`
  let θ_raw (j : Fin d) (z : ℝ≥0 × MultiWienerPath d) : ℝ := (b z.1 (X z.1 z.2)).ofLp j
  have hθ_sm (j : Fin d) : StronglyMeasurable[ℱ.predictable] (θ_raw j) := by
    let : MeasurableSpace (ℝ≥0 × MultiWienerPath d) := ℱ.predictable
    have hsm_t : StronglyMeasurable (fun z : ℝ≥0 × MultiWienerPath d ↦ z.1) :=
      fst_nnreal_stronglyPredictable' ℱ
    have h_arg : Measurable (fun z : ℝ≥0 × MultiWienerPath d ↦ (z.1, X z.1 z.2)) :=
      hsm_t.measurable.prodMk hX_pred.measurable
    exact ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).measurable.comp
      (hb_meas.comp h_arg) |>.stronglyMeasurable
  have hθ_bd_pt (t : ℝ≥0) (ht : t ≤ T) (ω : MultiWienerPath d) :
      ∑ j : Fin d, (θ_raw j (t, ω)) ^ 2 ≤ M ^ 2 := by
    have heq : ∑ j : Fin d, (θ_raw j (t, ω)) ^ 2 = ‖b t (X t ω)‖ ^ 2 := by
      dsimp only [θ_raw]; rw [EuclideanSpace.real_norm_sq_eq]
    rw [heq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb_bd t ht (X t ω)) 2
  let ν := trimMeasureT (μ := P) T ℱ
  have hθ_mem (j : Fin d) : MemLp (θ_raw j) 2 ν := by
    refine MemLp.of_bound (hθ_sm j).aestronglyMeasurable M
      ((ae_mem_Ioc_trim ℱ P T).mono fun z hz ↦ ?_)
    rw [Real.norm_eq_abs]
    have hsq := (Finset.single_le_sum (fun i _ ↦ sq_nonneg (θ_raw i z)) (Finset.mem_univ j)).trans
      (hθ_bd_pt z.1 hz.2 z.2)
    nlinarith [abs_nonneg (θ_raw j z), sq_abs (θ_raw j z)]
  let θ : Fin d → PredictableL2 P ℱ T := fun j ↦ (hθ_mem j).toLp (θ_raw j)
  have hθ_bd : ∀ᵐ z ∂ν, ∑ j : Fin d, (θ j z) ^ 2 ≤ M ^ 2 := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (hθ_mem j).coeFn_toLp,
      ae_mem_Ioc_trim ℱ P T] with z hz ht
    exact (Finset.sum_congr rfl fun j _ ↦ by rw [hz j]).trans_le (hθ_bd_pt z.1 ht.2 z.2)
  -- Apply multidimensional Girsanov theorem
  obtain ⟨hQ_prob, hQ_ac, _, Wt, hWt_bm, hWt_eq⟩ := multidim_girsanov_brownian hW T θ hM hθ_bd
  let Q := girsanovMeasure hW T θ
  have h_ae_θ_eq : ∀ᵐ ω ∂P, ∀ j : Fin d, ∀ᵐ s ∂(timeMeasureT T), θ j (s, ω) = θ_raw j (s, ω) := by
    have h_each (j : Fin d) :
        ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasureT T), θ j (s, ω) = θ_raw j (s, ω) := by
      have h1 : ∀ᵐ z ∂((timeMeasureT T).prod P), θ j z = θ_raw j z := by
        rw [ae_iff]
        have hm : MeasurableSet[ℱ.predictable] {z | θ j z ≠ θ_raw j z} :=
          ((Lp.stronglyMeasurable (θ j)).sub (hθ_sm j)).measurable
            (MeasurableSet.singleton (0 : ℝ)).compl |> fun h ↦ by
              convert h using 1; ext z; simp [sub_eq_zero]
        have h0 : ν {z | θ j z ≠ θ_raw j z} = 0 := ae_iff.mp (hθ_mem j).coeFn_toLp
        rwa [trimMeasureT_eq_of_measurableSet ℱ P T hm] at h0
      exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1)
    exact ae_all_iff.mpr h_each
  have hb_int (ω : MultiWienerPath d) :
      IntegrableOn (fun s ↦ b s (X s ω)) (Ioc 0 T) timeMeasure := by
    have : IsFiniteMeasure (timeMeasure.restrict (Ioc (0 : ℝ≥0) T)) :=
      ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
          exact ENNReal.ofReal_lt_top⟩
    have hm : Measurable (fun s : ℝ≥0 ↦ b s (X s ω)) :=
      hb_meas.comp (measurable_id.prodMk (hX_cont ω).measurable)
    exact Integrable.of_bound hm.aestronglyMeasurable M
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hb_bd s hs.2 (X s ω))
  refine ⟨Q, Wt, X,
    { prob := hQ_prob
      brownian := hWt_bm
      path_cont := fun ω ↦ (hX_cont ω).continuousOn
      predictable := hX_pred
      init_ae := ae_iff.mpr (hQ_ac (ae_iff.mp (by
        have h0 : ∀ᵐ ω ∂P, ∀ j : Fin d, W j 0 ω = 0 :=
          ae_all_iff.mpr fun j ↦ indep_brownian_eval_zero_ae hW j
        exact h0.mono fun ω hω ↦ by
          ext j; simp [X, multiWienerVec, hω j])))
      drift_int_ae := ae_of_all _ hb_int
      sde_ae := fun t ht ↦ by
        filter_upwards [ae_iff.mpr (hQ_ac (ae_iff.mp h_ae_θ_eq)),
          ae_all_iff.mpr hWt_eq] with ω hω hWtω
        ext j
        have h_coord_int : (∫ s in Ioc (0 : ℝ≥0) t, b s (X s ω) ∂timeMeasure).ofLp j =
            ∫ s in Ioc (0 : ℝ≥0) t, (b s (X s ω)).ofLp j ∂timeMeasure :=
          (ContinuousLinearMap.integral_comp_comm
            (EuclideanSpace.proj (𝕜 := ℝ) j)
            ((hb_int ω).mono_set (Ioc_subset_Ioc_right ht))).symm
        have h_congr : ∫ s in Ioc (0 : ℝ≥0) t, θ j (s, ω) ∂timeMeasure =
            ∫ s in Ioc (0 : ℝ≥0) t, (b s (X s ω)).ofLp j ∂timeMeasure :=
          integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht) (hω j))
        change x₀.ofLp j + W j t ω =
          x₀.ofLp j + (∫ s in Ioc (0 : ℝ≥0) t, b s (X s ω) ∂timeMeasure).ofLp j + Wt j t ω
        rw [hWtω j t, girsanovDriftW, min_eq_left ht, h_coord_int, h_congr]
        ring }⟩

/-- **Weak existence for invertible Lipschitz diffusions with measurable feedback drift (`16.08`):**
for any jointly continuous, uniformly Lipschitz diffusion `σ(t, x)` with linear growth and any
Borel-measurable feedback drift `b(t, x)` admitting a jointly Borel-measurable preimage `u = σ⁻¹ b`
satisfying `σ(t, x) u(t, x) = b(t, x)` and `‖u(t, x)‖ ≤ M`, the SDE
`dX_t = b(t, X_t) dt + ∑_j σ_j(t, X_t) dW^j_t`, `X_0 = x₀`, admits a weak solution on `[0, T]`.

Adapted from [karatzasshreve1991]: differs from the additive-noise case by first solving the
driftless Lipschitz SDE strongly and then tilting the driving `m`-dimensional Brownian motion via
`multidim_girsanov_brownian` with `θ(s, ω) = σ⁻¹(s, X_s(ω)) b(s, X_s(ω))`. -/
@[main_result, cite karatzasshreve1991 "Section 5.3.B, Girsanov weak existence with diffusion"
  (relation := adapted)]
theorem exists_weak_solution_measurable_feedback_diffusion {d m : ℕ} (T : ℝ≥0)
    (b : ℝ≥0 → MultiState d → MultiState d)
    (σ : ℝ≥0 → MultiState d → Fin m → MultiState d)
    (σ_inv_b : ℝ≥0 → MultiState d → Fin m → ℝ)
    {Lσ Mσ M : ℝ≥0}
    (hσ_cont : ∀ j, Continuous (fun p : ℝ≥0 × MultiState d ↦ σ p.1 p.2 j))
    (hσ_lip : ∀ t j, LipschitzWith Lσ (fun x ↦ σ t x j))
    (hσ_bd : ∀ t ≤ T, ∀ j, ‖σ t 0 j‖ ≤ (Mσ : ℝ))
    (hb_meas : Measurable (Function.uncurry b))
    (hinv_meas : ∀ j, Measurable (fun p : ℝ≥0 × MultiState d ↦ σ_inv_b p.1 p.2 j))
    (hinv_eq : ∀ t ≤ T, ∀ x : MultiState d,
      ∑ j : Fin m, (σ_inv_b t x j) • σ t x j = b t x)
    (hinv_bd : ∀ t ≤ T, ∀ x : MultiState d, ∑ j : Fin m, (σ_inv_b t x j) ^ 2 ≤ (M : ℝ) ^ 2)
    (x₀ : MultiState d) :
    ∃ (Q : Measure (MultiWienerPath m))
      (Wt : Fin m → ℝ≥0 → MultiWienerPath m → ℝ)
      (X : ℝ≥0 → MultiWienerPath m → MultiState d),
      IsWeakDiffusionFeedbackSolution T b σ x₀ (multiWienerFiltration m) Q Wt X := by
  let ℱ := multiWienerFiltration m
  let P := multiWienerMeasure m
  let W := multiWienerCoord m
  have hW : IsIndepCexpFilteredBrownian W ℱ P := isIndepFilteredBrownian_multiWiener m
  -- Step 1: Solve the driftless Lipschitz SDE `dX = ∑_j σ_j(t, X) dW^j` strongly
  let D₀ : NonautonomousMultiSDEData ℱ P d m :=
    { drift := fun _ _ _ ↦ 0
      diff := fun t _ x j ↦ if t ≤ T then σ t x j else 0
      driftLip := 0
      diffLip := Lσ
      drift_lipschitz := fun _ _ ↦ LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp
      diff_lipschitz := fun t _ j ↦ by
        split_ifs
        · exact hσ_lip t j
        · exact LipschitzWith.of_dist_le_mul fun _ _ ↦ by
            simp only [dist_self]; positivity
      drift_predictable := fun _ ↦ stronglyMeasurable_const
      diff_predictable := fun hX j ↦ by
        let : MeasurableSpace (ℝ≥0 × MultiWienerPath m) := ℱ.predictable
        have hsm_t : StronglyMeasurable (fun z : ℝ≥0 × MultiWienerPath m ↦ z.1) :=
          fst_nnreal_stronglyPredictable' ℱ
        exact StronglyMeasurable.ite (hsm_t.measurable measurableSet_Iic)
          ((hσ_cont j).comp_stronglyMeasurable (hsm_t.prodMk hX)) stronglyMeasurable_const
      drift_zero_memLp := fun _ ↦ memLp_const 0
      diff_zero_memLp := fun _ j ↦ by
        let : MeasurableSpace (ℝ≥0 × MultiWienerPath m) := ℱ.predictable
        have hsm_t : StronglyMeasurable (fun z : ℝ≥0 × MultiWienerPath m ↦ z.1) :=
          fst_nnreal_stronglyPredictable' ℱ
        refine MemLp.of_bound
          (StronglyMeasurable.ite (hsm_t.measurable measurableSet_Iic)
            ((hσ_cont j).comp_stronglyMeasurable (hsm_t.prodMk stronglyMeasurable_const))
            stronglyMeasurable_const).aestronglyMeasurable (Mσ : ℝ) (ae_of_all _ fun z ↦ ?_)
        split_ifs with ht
        · exact hσ_bd z.1 ht j
        · simp only [norm_zero, Mσ.coe_nonneg] }
  obtain ⟨X, hX_glob, _⟩ := existsUnique_global_multi_nonautonomous_sde
    hW.toIsOrthogonalFilteredBrownian D₀
    (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] (fun _ ↦ x₀)) (memLp_const x₀)
  obtain ⟨bZ, HZ, hX⟩ := hX_glob.horizon_solution T
  -- Step 2: Apply Girsanov with bounded predictable `θ j (s, ω) := σ_inv_b s (X s ω) j`
  let θ_raw (j : Fin m) (z : ℝ≥0 × MultiWienerPath m) : ℝ := σ_inv_b z.1 (X z.1 z.2) j
  have hθ_sm (j : Fin m) : StronglyMeasurable[ℱ.predictable] (θ_raw j) := by
    let : MeasurableSpace (ℝ≥0 × MultiWienerPath m) := ℱ.predictable
    have hsm_t : StronglyMeasurable (fun z : ℝ≥0 × MultiWienerPath m ↦ z.1) :=
      fst_nnreal_stronglyPredictable' ℱ
    exact ((hinv_meas j).comp (hsm_t.measurable.prodMk hX.predictable.measurable))
      |>.stronglyMeasurable
  let ν := trimMeasureT (μ := P) T ℱ
  have hpos : ∀ᵐ z ∂ν, z.1 ∈ Ioc (0 : ℝ≥0) T := ae_mem_Ioc_trim ℱ P T
  have hθ_mem (j : Fin m) : MemLp (θ_raw j) 2 ν :=
    MemLp.of_bound (hθ_sm j).aestronglyMeasurable (M : ℝ) (hpos.mono fun z hz ↦ by
      rw [Real.norm_eq_abs]
      have hsq := (Finset.single_le_sum (fun i _ ↦ sq_nonneg (θ_raw i z)) (Finset.mem_univ j)).trans
        (hinv_bd z.1 hz.2 (X z.1 z.2))
      nlinarith [abs_nonneg (θ_raw j z), sq_abs (θ_raw j z), M.coe_nonneg])
  let θ : Fin m → PredictableL2 P ℱ T := fun j ↦ (hθ_mem j).toLp (θ_raw j)
  have hθ_bd : ∀ᵐ z ∂ν, ∑ j : Fin m, (θ j z) ^ 2 ≤ (M : ℝ) ^ 2 := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (hθ_mem j).coeFn_toLp, hpos] with z hz ht
    exact (Finset.sum_congr rfl fun j _ ↦ by rw [hz j]).trans_le (hinv_bd z.1 ht.2 (X z.1 z.2))
  obtain ⟨hQ_prob, hQ_ac, _, Wt, hWt_bm, hWt_eq⟩ :=
    multidim_girsanov_brownian hW T θ M.coe_nonneg hθ_bd
  -- Step 3: Verify `∫ σ(s, X_s) dW_s = ∫ σ(s, X_s) dWt_s + ∫ b(s, X_s) ds` `Q`-a.s.
  have hX_cont_ae : ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Icc 0 T) := by
    have h_ito : ∀ᵐ ω ∂P, ∀ a : Fin d, ∀ j : Fin m,
        ContinuousOn (fun t : ℝ≥0 ↦ itoContinuousMod T (hW.measurable j) (HZ a j) t ω)
          (Icc 0 T) :=
      ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦
        itoContinuousMod_continuousOn (hW.brownian j) T (hW.measurable j)
          (hW.continuous_eval j) (HZ a j)
    have h_dr : ∀ᵐ ω ∂P, ∀ a : Fin d,
        ContinuousOn (fun t : ℝ≥0 ↦ scalarDriftMod T ℱ (bZ a) t ω) (Icc 0 T) :=
      ae_all_iff.mpr fun a ↦ scalarDriftMod_continuousOn T ℱ (bZ a)
    filter_upwards [hX.equation, h_dr, h_ito] with ω hω hd hi
    have hm_c : ContinuousOn (fun t : ℝ≥0 ↦
        multiItoProcess hW.toIsOrthogonalFilteredBrownian T (fun _ ↦ x₀) bZ HZ t ω) (Icc 0 T) := by
      refine (continuousOn_const.add ?_).add ?_
      · refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun a ↦ ?_)
        exact hd a
      · refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun a ↦ ?_)
        exact continuousOn_finsetSum Finset.univ fun j _ ↦ hi a j
    exact hm_c.congr fun t ht ↦ hω t ht.2
  refine ⟨girsanovMeasure hW T θ, Wt, X,
    { prob := hQ_prob
      brownian := hWt_bm
      path_cont := ae_iff.mpr (hQ_ac (ae_iff.mp hX_cont_ae))
      predictable := hX.predictable
      init_ae := ae_iff.mpr (hQ_ac (ae_iff.mp (by
        filter_upwards [hX.equation] with ω hω
        simp [hω 0 bot_le, multiItoProcess, multiDriftProcess_zero, multiItoIntegralAt_zero])))
      drift_int_ae := ae_iff.mpr (hQ_ac (ae_iff.mp (by
        have hX_prod : MemLp (Function.uncurry X) 2 ((timeMeasureT T).prod P) :=
          memLp_of_memLp_trim ℱ.predictable_le_prod hX.memLp
        filter_upwards [hX_prod.integrable one_le_two |>.prod_left_ae] with ω hω
        have hm : Measurable (fun s : ℝ≥0 ↦ b s (X s ω)) :=
          hb_meas.comp (measurable_id.prodMk
            ((hX.predictable.measurable.mono ℱ.predictable_le_prod le_rfl).comp
              measurable_prodMk_right))
        refine (((integrable_const ((m : ℝ) * (M : ℝ) * (Mσ : ℝ))).add
          (hω.norm.const_mul ((m : ℝ) * (M : ℝ) * (Lσ : ℝ))))).mono' hm.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [← hinv_eq s hs.2 (X s ω)]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j : Fin m, ‖σ_inv_b s (X s ω) j • σ s (X s ω) j‖
            ≤ ∑ _j : Fin m, (M : ℝ) * ((Mσ : ℝ) + (Lσ : ℝ) * ‖X s ω‖) :=
              Finset.sum_le_sum fun j _ ↦ by
                rw [norm_smul, Real.norm_eq_abs]
                have h1 : |σ_inv_b s (X s ω) j| ≤ (M : ℝ) := by
                  have hsq := (Finset.single_le_sum (fun i _ ↦ sq_nonneg (σ_inv_b s (X s ω) i))
                    (Finset.mem_univ j)).trans (hinv_bd s hs.2 (X s ω))
                  nlinarith [abs_nonneg (σ_inv_b s (X s ω) j), sq_abs (σ_inv_b s (X s ω) j),
                    M.coe_nonneg]
                have h2 : ‖σ s (X s ω) j‖ ≤ (Mσ : ℝ) + (Lσ : ℝ) * ‖X s ω‖ := by
                  have hl := (hσ_lip s j).dist_le_mul (X s ω) 0
                  rw [dist_eq_norm, dist_eq_norm, sub_zero] at hl
                  have ht := norm_add_le (σ s (X s ω) j - σ s 0 j) (σ s 0 j)
                  rw [sub_add_cancel] at ht
                  linarith [hσ_bd s hs.2 j]
                exact mul_le_mul h1 h2 (norm_nonneg _) M.coe_nonneg
          _ = (m : ℝ) * (M : ℝ) * (Mσ : ℝ) + (m : ℝ) * (M : ℝ) * (Lσ : ℝ) * ‖X s ω‖ := by
              simp; ring)))
      diff_integrand := by
        let Q := girsanovMeasure hW T θ
        let : IsProbabilityMeasure Q := hQ_prob
        let σ_raw (a : Fin d) (j : Fin m) (s : ℝ≥0) (ω : MultiWienerPath m) : ℝ :=
          (σ s (X s ω) j).ofLp a
        have hσ_pred (a : Fin d) (j : Fin m) : IsStronglyPredictable ℱ (σ_raw a j) := by
          let : MeasurableSpace (ℝ≥0 × MultiWienerPath m) := ℱ.predictable
          have hsm_t : StronglyMeasurable (fun z : ℝ≥0 × MultiWienerPath m ↦ z.1) :=
            fst_nnreal_stronglyPredictable' ℱ
          exact ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable
            ((hσ_cont j).comp_stronglyMeasurable (hsm_t.prodMk hX.predictable))
        have hZ_l2 := (multidim_doleans_dade_martingale hW T θ M.coe_nonneg hθ_bd).2.2.1
        have hZ_int := (multidim_doleans_dade_martingale hW T θ M.coe_nonneg hθ_bd).1
        let K4 : ℝ := 12 * (m : ℝ) * max ((Mσ : ℝ) ^ 2) ((Lσ : ℝ) ^ 2)
        have h_4th := sde_fourth_moment_bound hW.toIsOrthogonalFilteredBrownian T σ hσ_lip hσ_bd
          D₀ (fun _ _ _ _ ↦ rfl) (fun t ht _ _ _ ↦ by simp [D₀, ht]) x₀ hX
        -- `𝔼_Q[1 + ‖X_s‖²] ≤ (1 + ‖x₀‖²) exp((K4 + M²) T / 2)` uniformly in `s ≤ T`
        let C_Q : ℝ := (1 + ‖x₀‖ ^ 2) * Real.exp ((K4 + (M : ℝ) ^ 2) * (T : ℝ) / 2)
        have h_X_Q_l2 (s : ℝ≥0) (hs : s ≤ T) :
            ∫⁻ ω, ENNReal.ofReal (1 + ‖X s ω‖ ^ 2) ∂Q ≤ ENNReal.ofReal C_Q := by
          have hZ_meas : AEMeasurable (fun ω ↦ ENNReal.ofReal (doleansDadeExp hW T θ T ω)) P :=
            ENNReal.measurable_ofReal.comp_aemeasurable hZ_int.aestronglyMeasurable.aemeasurable
          have hX_meas : AEMeasurable (fun ω ↦ ENNReal.ofReal (1 + ‖X s ω‖ ^ 2)) P :=
            ENNReal.measurable_ofReal.comp_aemeasurable
              ((continuous_const.add (continuous_norm.pow 2)).comp_stronglyMeasurable
                ((hX.predictable.mono ℱ.predictable_le_prod).comp_measurable
                  (measurable_const.prodMk measurable_id))).aemeasurable
          have h_wd : ∫⁻ ω, ENNReal.ofReal (1 + ‖X s ω‖ ^ 2) ∂Q =
              ∫⁻ ω, ENNReal.ofReal (1 + ‖X s ω‖ ^ 2) *
                ENNReal.ofReal (doleansDadeExp hW T θ T ω) ∂P := by
            dsimp only [Q, girsanovMeasure]
            rw [lintegral_withDensity_eq_lintegral_mul₀ hZ_meas hX_meas]
            exact lintegral_congr fun ω ↦ mul_comm (ENNReal.ofReal (doleansDadeExp hW T θ T ω)) _
          rw [h_wd]
          have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
            hX_meas hZ_meas
          refine hcs.trans ?_
          have hA : (∫⁻ ω, (ENNReal.ofReal (1 + ‖X s ω‖ ^ 2)) ^ (2 : ℝ) ∂P) ≤
              ENNReal.ofReal ((1 + ‖x₀‖ ^ 2) ^ 2 * Real.exp (K4 * (T : ℝ))) := by
            have h_eq : (fun ω ↦ (ENNReal.ofReal (1 + ‖X s ω‖ ^ 2)) ^ (2 : ℝ)) =
                fun ω ↦ ENNReal.ofReal ((1 + ‖X s ω‖ ^ 2) ^ 2) := by
              ext ω
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
                ← ENNReal.ofReal_pow (by positivity)]
            rw [h_eq]
            exact (h_4th s hs).trans (ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (by positivity)))
                (sq_nonneg _)))
          have hB : (∫⁻ ω, (ENNReal.ofReal (doleansDadeExp hW T θ T ω)) ^ (2 : ℝ) ∂P) ≤
              ENNReal.ofReal (Real.exp ((M : ℝ) ^ 2 * (T : ℝ))) := by
            have h_eq : (fun ω ↦ (ENNReal.ofReal (doleansDadeExp hW T θ T ω)) ^ (2 : ℝ)) =
                fun ω ↦ ENNReal.ofReal ((doleansDadeExp hW T θ T ω) ^ 2) := by
              ext ω
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
                ← ENNReal.ofReal_pow (show 0 ≤ doleansDadeExp hW T θ T ω from
                  (Real.exp_pos _).le)]
            rw [h_eq]
            rw [← ofReal_integral_eq_lintegral_ofReal hZ_l2.1 (ae_of_all _ fun _ ↦ sq_nonneg _)]
            exact ENNReal.ofReal_le_ofReal hZ_l2.2
          refine (mul_le_mul' (ENNReal.rpow_le_rpow hA (by norm_num))
            (ENNReal.rpow_le_rpow hB (by norm_num))).trans ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
          refine le_of_eq (congrArg ENNReal.ofReal ?_)
          rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
            Real.mul_rpow (sq_nonneg _) (Real.exp_pos _).le,
            ← Real.exp_mul, ← Real.exp_mul, mul_assoc, ← Real.exp_add]
          congr 1
          · rw [← Real.rpow_natCast (1 + ‖x₀‖ ^ 2) 2, ← Real.rpow_mul (by positivity)]
            norm_num
          · congr 1; ring
        have hσ_mem_Q (a : Fin d) (j : Fin m) :
            MemLp (Function.uncurry (σ_raw a j)) 2 (trimMeasureT (μ := Q) T ℱ) := by
          rw [memLp_iff]
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
            (hσ_pred a j).aestronglyMeasurable]
          simp only [ENNReal.toReal_ofNat]
          let cσ : ℝ := 2 * max ((Mσ : ℝ) ^ 2) ((Lσ : ℝ) ^ 2)
          have h_bd_int : ∫⁻ z, ‖Function.uncurry (σ_raw a j) z‖ₑ ^ (2 : ℝ)
                ∂(trimMeasureT (μ := Q) T ℱ) ≤
              ENNReal.ofReal (cσ * C_Q * (T : ℝ)) := by
            have h_eq_tr : ∫⁻ z, ‖Function.uncurry (σ_raw a j) z‖ₑ ^ (2 : ℝ)
                  ∂(trimMeasureT (μ := Q) T ℱ) =
                ∫⁻ z, ‖Function.uncurry (σ_raw a j) z‖ₑ ^ (2 : ℝ)
                  ∂((timeMeasureT T).prod Q) :=
              lintegral_trim ℱ.predictable_le_prod
                ((hσ_pred a j).enorm.pow_const (2 : ℝ))
            rw [h_eq_tr, lintegral_prod _ ((hσ_pred a j).mono ℱ.predictable_le_prod
              |>.enorm.pow_const (2 : ℝ)).aemeasurable]
            calc ∫⁻ s, ∫⁻ ω, ‖σ_raw a j s ω‖ₑ ^ (2 : ℝ) ∂Q ∂(timeMeasureT T)
                ≤ ∫⁻ s, ENNReal.ofReal (cσ * C_Q) ∂(timeMeasureT T) := by
                  refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
                  calc ∫⁻ ω, ‖σ_raw a j s ω‖ₑ ^ (2 : ℝ) ∂Q
                      ≤ ∫⁻ ω, ENNReal.ofReal (cσ * (1 + ‖X s ω‖ ^ 2)) ∂Q :=
                        lintegral_mono fun ω ↦ by
                          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
                            ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
                            Real.norm_eq_abs, sq_abs]
                          refine ENNReal.ofReal_le_ofReal ?_
                          have hcoord : (σ_raw a j s ω) ^ 2 ≤ ‖σ s (X s ω) j‖ ^ 2 := by
                            have hc : |σ_raw a j s ω| ≤ ‖σ s (X s ω) j‖ := by
                              simpa [σ_raw, Real.norm_eq_abs] using
                                PiLp.norm_apply_le (σ s (X s ω) j) a
                            nlinarith [sq_abs (σ_raw a j s ω), abs_nonneg (σ_raw a j s ω)]
                          have hl := (hσ_lip s j).dist_le_mul (X s ω) 0
                          rw [dist_eq_norm, dist_eq_norm, sub_zero] at hl
                          have ht' := norm_add_le (σ s (X s ω) j - σ s 0 j) (σ s 0 j)
                          rw [sub_add_cancel] at ht'
                          have hnb : ‖σ s (X s ω) j‖ ≤ (Mσ : ℝ) + (Lσ : ℝ) * ‖X s ω‖ := by
                            linarith [hσ_bd s hs.2 j]
                          have hsq := pow_le_pow_left₀ (norm_nonneg _) hnb 2
                          have h0 := sq_nonneg ((Mσ : ℝ) - (Lσ : ℝ) * ‖X s ω‖)
                          rw [sub_sq] at h0; rw [add_sq] at hsq
                          have hm1 : (Mσ : ℝ) ^ 2 ≤ max ((Mσ : ℝ) ^ 2) ((Lσ : ℝ) ^ 2) :=
                            le_max_left _ _
                          have hm2 : (Lσ : ℝ) ^ 2 ≤ max ((Mσ : ℝ) ^ 2) ((Lσ : ℝ) ^ 2) :=
                            le_max_right _ _
                          exact hcoord.trans (by dsimp [cσ]; nlinarith [sq_nonneg ‖X s ω‖])
                    _ = ENNReal.ofReal cσ * ∫⁻ ω, ENNReal.ofReal (1 + ‖X s ω‖ ^ 2) ∂Q := by
                        have hcσ : 0 ≤ cσ := by dsimp only [cσ]; positivity
                        have heq : (fun ω ↦ ENNReal.ofReal (cσ * (1 + ‖X s ω‖ ^ 2))) =
                            fun ω ↦ ENNReal.ofReal cσ * ENNReal.ofReal (1 + ‖X s ω‖ ^ 2) := by
                          ext ω; exact ENNReal.ofReal_mul hcσ
                        rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                    _ ≤ ENNReal.ofReal cσ * ENNReal.ofReal C_Q := by
                        gcongr; exact h_X_Q_l2 s hs.2
                    _ = ENNReal.ofReal (cσ * C_Q) :=
                        (ENNReal.ofReal_mul (by dsimp [cσ]; positivity)).symm
              _ = ENNReal.ofReal (cσ * C_Q * (T : ℝ)) := by
                  rw [lintegral_const, timeMeasureT, Measure.restrict_apply_univ,
                    MathFin.ItoIntegralL2.timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
                    ← ENNReal.ofReal_mul (by dsimp [cσ, C_Q]; positivity)]
          exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
            (lt_of_le_of_lt h_bd_int ENNReal.ofReal_lt_top).ne
        let H : Fin d → Fin m → PredictableL2 Q ℱ T :=
          fun a j ↦ (hσ_mem_Q a j).toLp (Function.uncurry (σ_raw a j))
        refine ⟨H, fun a j ↦ (hσ_mem_Q a j).coeFn_toLp, fun t ht ↦ ?_⟩
        have h_trim_ac := trimMeasureT_ac_of_ac ℱ T hQ_ac
        have h_shift_all : ∀ᵐ ω ∂Q, ∀ a : Fin d, ∀ j : Fin m,
            itoContinuousMod T (hW.measurable j) (HZ a j) t ω =
              itoContinuousMod T (hWt_bm.measurable j) (H a j) t ω +
                ∫ s in Ioc (0 : ℝ≥0) t, σ_raw a j s ω * θ j (s, ω) ∂timeMeasure := by
          rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro j
          have hθ_bd_j : ∀ᵐ z ∂(trimMeasureT (μ := Q) T ℱ), |θ j (z.1, z.2)| ≤ (M : ℝ) :=
            ae_iff.mpr (h_trim_ac (ae_iff.mp (hθ_bd.mono fun z hz ↦ by
              have hsq : (θ j z) ^ 2 ≤ (M : ℝ) ^ 2 :=
                (Finset.single_le_sum (fun i _ ↦ sq_nonneg (θ i z)) (Finset.mem_univ j)).trans hz
              nlinarith [abs_nonneg (θ j z), sq_abs (θ j z), M.coe_nonneg])))
          have hdiff_P : ⇑(HZ a j) =ᵐ[trimMeasureT (μ := P) T ℱ]
              Function.uncurry (σ_raw a j) := by
            filter_upwards [hX.diff_ae a j, hpos] with z hz hzt
            rw [hz]; simp [D₀, hzt.2, σ_raw, Function.uncurry]
          have hθ_pr : IsStronglyPredictable ℱ (fun s ω ↦ θ j (s, ω)) :=
            Lp.stronglyMeasurable (θ j)
          exact girsanov_ito_shift_ae (hW.brownian j) (hW.measurable j) (hW.continuous_eval j)
            (hWt_bm.brownian j) (hWt_bm.measurable j) (hWt_bm.continuous_eval j) hQ_ac
            M.coe_nonneg hθ_pr hθ_bd_j
            ((hWt_eq j).mono fun ω hω s hs ↦ by
              rw [hω s, girsanovDriftW, min_eq_left hs])
            (HZ a j) (H a j) (hσ_pred a j) hdiff_P (hσ_mem_Q a j).coeFn_toLp ht
        have h_ae_bZ0 : ∀ᵐ ω ∂P, ∀ a' : Fin d,
            ∀ᵐ s ∂(timeMeasureT T), bZ a' (s, ω) = 0 := by
          rw [ae_all_iff]; intro a'
          have h1 : ∀ᵐ z ∂((timeMeasureT T).prod P), bZ a' z = 0 := by
            rw [ae_iff]
            have hm : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × MultiWienerPath m | bZ a' z ≠ 0} :=
              (Lp.stronglyMeasurable (bZ a')).measurable (MeasurableSet.singleton (0 : ℝ)).compl
            have h0 : trimMeasureT (μ := P) T ℱ {z | bZ a' z ≠ 0} = 0 :=
              ae_iff.mp ((hX.drift_ae a').mono fun z hz ↦ by simpa [D₀] using hz)
            rwa [trimMeasureT_eq_of_measurableSet ℱ P T hm] at h0
          exact Measure.ae_ae_of_ae_prod
            (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1)
        have h_ae_θ_eq : ∀ᵐ ω ∂P, ∀ j : Fin m,
            ∀ᵐ s ∂(timeMeasureT T), θ j (s, ω) = θ_raw j (s, ω) := by
          rw [ae_all_iff]; intro j
          have h1 : ∀ᵐ z ∂((timeMeasureT T).prod P), θ j z = θ_raw j z := by
            rw [ae_iff]
            have hm : MeasurableSet[ℱ.predictable] {z | θ j z ≠ θ_raw j z} := by
              convert ((Lp.stronglyMeasurable (θ j)).sub (hθ_sm j)).measurable
                (MeasurableSet.singleton (0 : ℝ)).compl using 1; ext z; simp [sub_eq_zero]
            have h0 : trimMeasureT (μ := P) T ℱ {z | θ j z ≠ θ_raw j z} = 0 :=
              ae_iff.mp (hθ_mem j).coeFn_toLp
            rwa [trimMeasureT_eq_of_measurableSet ℱ P T hm] at h0
          exact Measure.ae_ae_of_ae_prod
            (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1)
        have h_b_int : ∀ᵐ ω ∂Q, IntegrableOn (fun s ↦ b s (X s ω)) (Ioc 0 T) timeMeasure :=
          ae_iff.mpr (hQ_ac (ae_iff.mp (by
            have hX_prod : MemLp (Function.uncurry X) 2 ((timeMeasureT T).prod P) :=
              memLp_of_memLp_trim ℱ.predictable_le_prod hX.memLp
            filter_upwards [hX_prod.integrable one_le_two |>.prod_left_ae] with ω hω
            have hm : Measurable (fun s : ℝ≥0 ↦ b s (X s ω)) :=
              hb_meas.comp (measurable_id.prodMk
                ((hX.predictable.measurable.mono ℱ.predictable_le_prod le_rfl).comp
                  measurable_prodMk_right))
            refine (((integrable_const ((m : ℝ) * (M : ℝ) * (Mσ : ℝ))).add
              (hω.norm.const_mul ((m : ℝ) * (M : ℝ) * (Lσ : ℝ))))).mono' hm.aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            rw [← hinv_eq s hs.2 (X s ω)]
            refine (norm_sum_le _ _).trans ?_
            calc ∑ j : Fin m, ‖σ_inv_b s (X s ω) j • σ s (X s ω) j‖
                ≤ ∑ _j : Fin m, (M : ℝ) * ((Mσ : ℝ) + (Lσ : ℝ) * ‖X s ω‖) :=
                  Finset.sum_le_sum fun j _ ↦ by
                    rw [norm_smul, Real.norm_eq_abs]
                    have h1 : |σ_inv_b s (X s ω) j| ≤ (M : ℝ) := by
                      have hsq := (Finset.single_le_sum (fun i _ ↦ sq_nonneg (σ_inv_b s (X s ω) i))
                        (Finset.mem_univ j)).trans (hinv_bd s hs.2 (X s ω))
                      nlinarith [abs_nonneg (σ_inv_b s (X s ω) j), sq_abs (σ_inv_b s (X s ω) j),
                    M.coe_nonneg]
                    have h2 : ‖σ s (X s ω) j‖ ≤ (Mσ : ℝ) + (Lσ : ℝ) * ‖X s ω‖ := by
                      have hl := (hσ_lip s j).dist_le_mul (X s ω) 0
                      rw [dist_eq_norm, dist_eq_norm, sub_zero] at hl
                      have ht' := norm_add_le (σ s (X s ω) j - σ s 0 j) (σ s 0 j)
                      rw [sub_add_cancel] at ht'
                      linarith [hσ_bd s hs.2 j]
                    exact mul_le_mul h1 h2 (norm_nonneg _) M.coe_nonneg
              _ = (m : ℝ) * (M : ℝ) * (Mσ : ℝ) + (m : ℝ) * (M : ℝ) * (Lσ : ℝ) * ‖X s ω‖ := by
                  simp; ring)))
        have h_ae_dr : ∀ᵐ ω ∂P, ∀ a : Fin d, ∀ u ≤ T,
            scalarDriftMod T ℱ (bZ a) u ω = ∫ s in Ioc (0 : ℝ≥0) u, ⇑(bZ a) (s, ω) ∂timeMeasure :=
          ae_all_iff.mpr fun a ↦ scalarDriftMod_eq_setIntegral_all T ℱ (bZ a)
        filter_upwards [ae_iff.mpr (hQ_ac (ae_iff.mp hX.equation)), h_shift_all,
          ae_iff.mpr (hQ_ac (ae_iff.mp h_ae_bZ0)),
          ae_iff.mpr (hQ_ac (ae_iff.mp h_ae_dr)),
          ae_iff.mpr (hQ_ac (ae_iff.mp h_ae_θ_eq)), h_b_int,
          ae_iff.mpr (hQ_ac (ae_iff.mp hX_cont_ae))]
          with ω hXω hshω hbZω hdrω hθω hbiω hXcω
        ext a
        have h_eq_a := congrArg (fun v : MultiState d ↦ v.ofLp a) (hXω t ht)
        have hbZ0 (a' : Fin d) :
            ∫ s in Ioc (0 : ℝ≥0) t, bZ a' (s, ω) ∂timeMeasure = 0 :=
          integral_eq_zero_of_ae
            (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht) (hbZω a'))
        have hb_sum : (∫ s in Ioc (0 : ℝ≥0) t, b s (X s ω) ∂timeMeasure).ofLp a =
            ∑ j : Fin m, ∫ s in Ioc (0 : ℝ≥0) t, σ_raw a j s ω * θ j (s, ω) ∂timeMeasure := by
          have hcomm : (∫ s in Ioc (0 : ℝ≥0) t, b s (X s ω) ∂timeMeasure).ofLp a =
              ∫ s in Ioc (0 : ℝ≥0) t, (b s (X s ω)).ofLp a ∂timeMeasure :=
            (ContinuousLinearMap.integral_comp_comm
              (EuclideanSpace.proj (𝕜 := ℝ) a)
              (hbiω.mono_set (Ioc_subset_Ioc_right ht))).symm
          rw [hcomm]
          have h_sum_int (j : Fin m) :
              IntegrableOn (fun s ↦ σ_raw a j s ω * θ j (s, ω)) (Ioc 0 t) timeMeasure := by
            have h_θ_eq : (fun s ↦ σ_raw a j s ω * θ j (s, ω)) =ᵐ[timeMeasure.restrict (Ioc 0 t)]
                fun s ↦ σ_raw a j s ω * θ_raw j (s, ω) :=
              (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht) (hθω j)).mono
                fun s hs ↦ by dsimp only; rw [hs]
            refine (Integrable.congr ?_ h_θ_eq.symm)
            have h_s_cont : ContinuousOn (fun s ↦ σ_raw a j s ω) (Icc 0 T) :=
              ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn
                ((hσ_cont j).comp_continuousOn (continuousOn_id.prodMk hXcω))
            obtain ⟨Cσ, hCσ⟩ :=
              (isCompact_Icc.image_of_continuousOn h_s_cont).isBounded.subset_closedBall 0
            have h_m : Measurable (fun s ↦ σ_raw a j s ω * θ_raw j (s, ω)) :=
              (((hσ_pred a j).mono ℱ.predictable_le_prod).comp_measurable
                measurable_prodMk_right).measurable.mul
              (((hθ_sm j).mono ℱ.predictable_le_prod).comp_measurable
                measurable_prodMk_right).measurable
            have : IsFiniteMeasure (timeMeasure.restrict (Ioc (0 : ℝ≥0) t)) :=
              ⟨by simp [MathFin.ItoIntegralL2.timeMeasure_Ioc]⟩
            refine Integrable.of_bound h_m.aestronglyMeasurable (max Cσ 0 * (M : ℝ)) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            rw [Real.norm_eq_abs, abs_mul]
            have h1 : |σ_raw a j s ω| ≤ max Cσ 0 := by
              have hmem := hCσ ⟨s, ⟨bot_le, hs.2.trans ht⟩, rfl⟩
              rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
              exact hmem.trans (le_max_left _ _)
            have h2 : |θ_raw j (s, ω)| ≤ (M : ℝ) := by
              have hsq := (Finset.single_le_sum (fun i _ ↦ sq_nonneg (θ_raw i (s, ω)))
                (Finset.mem_univ j)).trans (hinv_bd s (hs.2.trans ht) (X s ω))
              nlinarith [abs_nonneg (θ_raw j (s, ω)), sq_abs (θ_raw j (s, ω)), M.coe_nonneg]
            exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
          have h_eq_fn : (fun s : ℝ≥0 ↦ (b s (X s ω)).ofLp a) =ᵐ[timeMeasure.restrict (Ioc 0 t)]
              fun s ↦ ∑ j : Fin m, σ_raw a j s ω * θ j (s, ω) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioc,
              ae_all_iff.mpr fun j ↦
                ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht) (hθω j)]
              with s hs hθs
            rw [← hinv_eq s (hs.2.trans ht) (X s ω)]
            simp only [σ_raw, θ_raw, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
              Pi.smul_apply, smul_eq_mul, hθs, mul_comm]
          rw [integral_congr_ae h_eq_fn, integral_finsetSum _ fun j _ ↦ h_sum_int j]
        change (X t ω).ofLp a =
          x₀.ofLp a + (∫ s in Ioc (0 : ℝ≥0) t, b s (X s ω) ∂timeMeasure).ofLp a +
            ∑ j : Fin m, itoContinuousMod T (hWt_bm.measurable j) (H a j) t ω
        have h_eq_a' : (X t ω).ofLp a =
            x₀.ofLp a + scalarDriftMod T ℱ (bZ a) t ω +
              ∑ j : Fin m, itoContinuousMod T (hW.measurable j) (HZ a j) t ω := h_eq_a
        rw [h_eq_a', hdrω a t ht, hbZ0 a, add_zero]
        simp_rw [hshω a]
        rw [Finset.sum_add_distrib, hb_sum]; ring }⟩

private def canonicalFeedbackTheta {d : ℕ} (T : ℝ≥0)
    (b : ℝ≥0 → MultiState d → MultiState d) {M : ℝ} (_hM : 0 ≤ M)
    (hb_meas : Measurable (Function.uncurry b))
    (hb_bd : ∀ t ≤ T, ∀ x : MultiState d, ‖b t x‖ ≤ M)
    (x₀ : MultiState d) :
    Fin d → PredictableL2 (multiWienerMeasure d) (multiWienerFiltration d) T :=
  let ℱ := multiWienerFiltration d
  let P := multiWienerMeasure d
  let W := multiWienerCoord d
  have hW : IsIndepCexpFilteredBrownian W ℱ P := isIndepFilteredBrownian_multiWiener d
  let X (t : ℝ≥0) (w : MultiWienerPath d) : MultiState d := x₀ + multiWienerVec W t w
  have hX_pred : IsStronglyPredictable ℱ X := isStronglyPredictable_add_brownian hW x₀
  fun j ↦
    let raw (z : ℝ≥0 × MultiWienerPath d) : ℝ := (b z.1 (X z.1 z.2)).ofLp j
    have hsm : StronglyMeasurable[ℱ.predictable] raw := by
      let : MeasurableSpace (ℝ≥0 × MultiWienerPath d) := ℱ.predictable
      have hsm_t : StronglyMeasurable (fun z : ℝ≥0 × MultiWienerPath d ↦ z.1) :=
        fst_nnreal_stronglyPredictable' ℱ
      exact ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).measurable.comp
        (hb_meas.comp (hsm_t.measurable.prodMk hX_pred.measurable)) |>.stronglyMeasurable
    have hmem : MemLp raw 2 (trimMeasureT (μ := P) T ℱ) :=
      MemLp.of_bound hsm.aestronglyMeasurable M ((ae_mem_Ioc_trim ℱ P T).mono fun z hz ↦ by
        rw [Real.norm_eq_abs]
        have hcoord : |raw z| ≤ ‖b z.1 (X z.1 z.2)‖ := by
          simpa [raw, Real.norm_eq_abs] using PiLp.norm_apply_le (b z.1 (X z.1 z.2)) j
        exact hcoord.trans (hb_bd z.1 hz.2 (X z.1 z.2)))
    hmem.toLp raw

private lemma canonicalFeedbackTheta_coeFn {d : ℕ} (T : ℝ≥0)
    (b : ℝ≥0 → MultiState d → MultiState d) {M : ℝ} (hM : 0 ≤ M)
    (hb_meas : Measurable (Function.uncurry b))
    (hb_bd : ∀ t ≤ T, ∀ x : MultiState d, ‖b t x‖ ≤ M)
    (x₀ : MultiState d) (j : Fin d) :
    ⇑(canonicalFeedbackTheta T b hM hb_meas hb_bd x₀ j)
      =ᵐ[trimMeasureT (μ := multiWienerMeasure d) T (multiWienerFiltration d)]
      fun z ↦ (b z.1 (x₀ + multiWienerVec (multiWienerCoord d) z.1 z.2)).ofLp j := by
  dsimp only [canonicalFeedbackTheta]
  exact MemLp.coeFn_toLp _

private lemma canonicalFeedbackTheta_sq_le {d : ℕ} (T : ℝ≥0)
    (b : ℝ≥0 → MultiState d → MultiState d) {M : ℝ} (hM : 0 ≤ M)
    (hb_meas : Measurable (Function.uncurry b))
    (hb_bd : ∀ t ≤ T, ∀ x : MultiState d, ‖b t x‖ ≤ M)
    (x₀ : MultiState d) :
    ∀ᵐ z ∂(trimMeasureT (μ := multiWienerMeasure d) T (multiWienerFiltration d)),
      ∑ j : Fin d, (canonicalFeedbackTheta T b hM hb_meas hb_bd x₀ j z) ^ 2 ≤ M ^ 2 := by
  filter_upwards [ae_all_iff.mpr fun j ↦
      canonicalFeedbackTheta_coeFn T b hM hb_meas hb_bd x₀ j,
    ae_mem_Ioc_trim (multiWienerFiltration d) (multiWienerMeasure d) T] with z hz hzt
  simp_rw [hz, ← EuclideanSpace.real_norm_sq_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb_bd z.1 hzt.2 _) 2

set_option maxHeartbeats 400000 in
-- Increased heartbeat budget for inverse Girsanov transport and predictable law transfer.
private lemma weak_feedback_expectation_eq_canonical {d : ℕ} (T : ℝ≥0)
    (b : ℝ≥0 → MultiState d → MultiState d) {M : ℝ} (hM : 0 ≤ M)
    (hb_meas : Measurable (Function.uncurry b))
    (hb_bd : ∀ t ≤ T, ∀ x : MultiState d, ‖b t x‖ ≤ M)
    (x₀ : MultiState d)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → MultiState d}
    (hsol : IsWeakAdditiveFeedbackSolution T b x₀ ℱ P W X)
    {F : MultiWienerPath d → ℝ} (hF_meas : Measurable F) {CF : ℝ} (hF_bd : ∀ w, |F w| ≤ CF) :
    ∫ ω, F (shiftedClampedPath x₀ T (fun t ↦ X t ω) (hsol.path_cont ω)) ∂P =
      ∫ w, doleansDadeExp (isIndepFilteredBrownian_multiWiener d) T
          (canonicalFeedbackTheta T b hM hb_meas hb_bd x₀) T w *
        F (shiftedClampedPath x₀ T
          (fun t ↦ x₀ + multiWienerVec (multiWienerCoord d) t w)
          ((continuous_const.add ((PiLp.continuous_toLp 2 _).comp
            (continuous_pi fun j ↦ (w j).continuous))).continuousOn))
        ∂(multiWienerMeasure d) := by
  let : IsProbabilityMeasure P := hsol.prob
  let hW := hsol.brownian
  let hW_can := isIndepFilteredBrownian_multiWiener d
  let θ_can := canonicalFeedbackTheta T b hM hb_meas hb_bd x₀
  -- Define `θ = -b(s, X_s)` on `(Ω, ℱ, P)`
  let θ_raw (j : Fin d) (z : ℝ≥0 × Ω) : ℝ := -(b z.1 (X z.1 z.2)).ofLp j
  have hθ_sm (j : Fin d) : StronglyMeasurable[ℱ.predictable] (θ_raw j) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hsm_t : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ z.1) := fst_nnreal_stronglyPredictable' ℱ
    exact ((((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).measurable.comp
      (hb_meas.comp (hsm_t.measurable.prodMk hsol.predictable.measurable))).neg).stronglyMeasurable
  have hθ_mem (j : Fin d) : MemLp (θ_raw j) 2 (trimMeasureT (μ := P) T ℱ) :=
    MemLp.of_bound (hθ_sm j).aestronglyMeasurable M ((ae_mem_Ioc_trim ℱ P T).mono fun z hz ↦ by
      rw [Real.norm_eq_abs, abs_neg]
      have hc : |(b z.1 (X z.1 z.2)).ofLp j| ≤ ‖b z.1 (X z.1 z.2)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (b z.1 (X z.1 z.2)) j
      exact hc.trans (hb_bd z.1 hz.2 (X z.1 z.2)))
  let θ : Fin d → PredictableL2 P ℱ T := fun j ↦ (hθ_mem j).toLp (θ_raw j)
  have hθ_bd : ∀ᵐ z ∂(trimMeasureT (μ := P) T ℱ), ∑ j : Fin d, (θ j z) ^ 2 ≤ M ^ 2 := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (hθ_mem j).coeFn_toLp,
      ae_mem_Ioc_trim ℱ P T] with z hz hzt
    have heq : ∑ j : Fin d, (θ j z) ^ 2 = ‖b z.1 (X z.1 z.2)‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hz j]; simp only [θ_raw, neg_sq]
    rw [heq]; exact pow_le_pow_left₀ (norm_nonneg _) (hb_bd z.1 hzt.2 (X z.1 z.2)) 2
  -- Apply Girsanov to tilt `P` to `Q` where `Wt_t = W_t + ∫₀ᵗ b(s, X_s) ds` is Brownian
  obtain ⟨hQ_prob, hQ_ac, hP_ac, Wt, hWt_bm, hWt_eq⟩ :=
    multidim_girsanov_brownian hW T θ hM hθ_bd
  let Q := girsanovMeasure hW T θ
  let : IsProbabilityMeasure Q := hQ_prob
  let Φ := brownianMultiPath Wt hWt_bm.continuous_eval
  have hΦ_m : Measurable Φ := measurable_brownianMultiPath hWt_bm.measurable hWt_bm.continuous_eval
  have hΦ_p := measurable_prod_brownianMultiPath_predictable hWt_bm
  have hlaw : Q.map Φ = multiWienerMeasure d := map_brownian_eq_multiWienerMeasure hWt_bm
  have htrim_law :
      @Measure.map _ _ ℱ.predictable (multiWienerFiltration d).predictable
        (fun z : ℝ≥0 × Ω ↦ (z.1, Φ z.2)) (trimMeasureT (μ := Q) T ℱ) =
      trimMeasureT (μ := multiWienerMeasure d) T (multiWienerFiltration d) := by
    refine @Measure.ext _ (multiWienerFiltration d).predictable _ _ fun S hS ↦ ?_
    have hmap := @Measure.map_apply (ℝ≥0 × Ω) (ℝ≥0 × MultiWienerPath d)
      ℱ.predictable (multiWienerFiltration d).predictable
      (trimMeasureT (μ := Q) T ℱ) (fun z ↦ (z.1, Φ z.2)) hΦ_p S hS
    rw [hmap,
      trimMeasureT_eq_of_measurableSet ℱ Q T (hΦ_p hS),
      trimMeasureT_eq_of_measurableSet (multiWienerFiltration d) (multiWienerMeasure d) T hS]
    change ((timeMeasureT T).prod Q) (Prod.map id Φ ⁻¹' S) =
      ((timeMeasureT T).prod (multiWienerMeasure d)) S
    rw [← Measure.map_apply (measurable_id.prodMap hΦ_m)
        ((multiWienerFiltration d).predictable_le_prod S hS),
      ← Measure.map_prod_map (timeMeasureT T) Q measurable_id hΦ_m,
      Measure.map_id, hlaw]
  have h_trim_ac := trimMeasureT_ac_of_ac ℱ T hQ_ac
  -- Identify `X t ω = x₀ + Wt t ω` for all `t ≤ T` `Q`-a.s. by continuity on `ℚ≥0 ∩ [0, T]`
  have h_ae_θ_eq : ∀ᵐ ω ∂P, ∀ j : Fin d,
      ∀ᵐ s ∂(timeMeasureT T), θ j (s, ω) = θ_raw j (s, ω) := by
    rw [ae_all_iff]; intro j
    have h1 : ∀ᵐ z ∂((timeMeasureT T).prod P), θ j z = θ_raw j z := by
      rw [ae_iff]
      have hm : MeasurableSet[ℱ.predictable] {z | θ j z ≠ θ_raw j z} := by
        convert ((Lp.stronglyMeasurable (θ j)).sub (hθ_sm j)).measurable
          (MeasurableSet.singleton (0 : ℝ)).compl using 1; ext z; simp [sub_eq_zero]
      have h0 : trimMeasureT (μ := P) T ℱ {z | θ j z ≠ θ_raw j z} = 0 :=
        ae_iff.mp (hθ_mem j).coeFn_toLp
      rwa [trimMeasureT_eq_of_measurableSet ℱ P T hm] at h0
    exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1)
  have h_X_eq_Wt : ∀ᵐ ω ∂Q, ∀ t ≤ T, X t ω = x₀ + multiWienerVec Wt t ω := by
    have hrat : ∀ᵐ ω ∂Q, ∀ q : ℚ≥0, q ≤ T → X q ω = x₀ + multiWienerVec Wt q ω := by
      have : Countable ℚ≥0 := Function.Injective.countable (f := fun q : ℚ≥0 ↦ (q : ℚ))
        fun _ _ h ↦ Subtype.ext h
      rw [ae_all_iff]; intro q; by_cases hq : q ≤ T
      · filter_upwards [ae_iff.mpr (hQ_ac (ae_iff.mp (hsol.sde_ae q hq))),
          ae_iff.mpr (hQ_ac (ae_iff.mp hsol.drift_int_ae)),
          ae_iff.mpr (hQ_ac (ae_iff.mp h_ae_θ_eq)),
          ae_all_iff.mpr hWt_eq] with ω hsde hdi hθω hWtω _
        rw [hsde]; ext j
        have hcomm : (∫ s in Ioc (0 : ℝ≥0) q, b s (X s ω) ∂timeMeasure).ofLp j =
            ∫ s in Ioc (0 : ℝ≥0) q, (b s (X s ω)).ofLp j ∂timeMeasure :=
          (ContinuousLinearMap.integral_comp_comm
            (EuclideanSpace.proj (𝕜 := ℝ) j)
            (hdi.mono_set (Ioc_subset_Ioc_right hq))).symm
        have hcongr : ∫ s in Ioc (0 : ℝ≥0) q, θ j (s, ω) ∂timeMeasure =
            -(∫ s in Ioc (0 : ℝ≥0) q, (b s (X s ω)).ofLp j ∂timeMeasure) := by
          rw [← integral_neg]
          exact integral_congr_ae
            ((ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hq) (hθω j)).mono
              fun s hs ↦ by dsimp only; rw [hs])
        change x₀.ofLp j + (∫ s in Ioc (0 : ℝ≥0) q, b s (X s ω) ∂timeMeasure).ofLp j + W j q ω =
          x₀.ofLp j + Wt j q ω
        rw [hWtω j q, girsanovDriftW, min_eq_left hq, hcongr, hcomm]; ring
      · exact ae_of_all _ fun _ h ↦ absurd h hq
    filter_upwards [hrat] with ω hω t ht
    by_cases hT0 : T = 0
    · subst hT0; have ht0 : t = 0 := le_antisymm ht bot_le; subst ht0
      simpa using hω 0 (by simp)
    · have hcont_l : ContinuousOn (fun u : ℝ≥0 ↦ X u ω) (Icc 0 T) := hsol.path_cont ω
      have hcont_r : ContinuousOn (fun u : ℝ≥0 ↦ x₀ + multiWienerVec Wt u ω) (Icc 0 T) :=
        (continuous_const.add ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun j ↦ hWt_bm.continuous_eval j ω))).continuousOn
      have hseq : ∃ q : ℕ → ℚ≥0, (∀ n, (q n : ℝ≥0) ≤ T) ∧
          Tendsto (fun n ↦ (q n : ℝ≥0)) atTop (𝓝 t) := by
        have h_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT0)
        have h_ex (n : ℕ) : ∃ q : ℚ≥0, (q : ℝ≥0) ≤ T ∧ |(q : ℝ) - (t : ℝ)| < 1 / ((n : ℝ) + 1) := by
          have hε : (0 : ℝ) < min (1 / ((n : ℝ) + 1)) (T : ℝ) :=
            lt_min (by positivity) h_pos
          by_cases ht0 : (t : ℝ) = 0
          · exact ⟨0, by simp, by simp only [NNRat.cast_zero, ht0, sub_zero, abs_zero]; positivity⟩
          · have htp : 0 < (t : ℝ) := lt_of_le_of_ne t.coe_nonneg (Ne.symm ht0)
            obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
              (show max 0 ((t : ℝ) - 1 / ((n : ℝ) + 1)) < (t : ℝ) from
                max_lt htp (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))
            have hq_nn : (0 : ℚ) ≤ q := by exact_mod_cast (le_max_left 0 _).trans hq1.le
            refine ⟨⟨q, hq_nn⟩, ?_, ?_⟩
            · have hqT : (q : ℝ) ≤ (T : ℝ) := hq2.le.trans (by exact_mod_cast ht)
              exact_mod_cast hqT
            · have hq_gt : (t : ℝ) - 1 / ((n : ℝ) + 1) < (q : ℝ) :=
                lt_of_le_of_lt (le_max_right _ _) hq1
              change |(q : ℝ) - (t : ℝ)| < 1 / ((n : ℝ) + 1)
              rw [abs_lt]; constructor <;> linarith
        choose q hq_le hq_d using h_ex
        refine ⟨q, hq_le, ?_⟩
        rw [← NNReal.tendsto_coe, tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ by
            rw [Real.norm_eq_abs]
            exact (hq_d n).le)
          tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨q, hq_le, hq_tend⟩ := hseq
      have hmem : ∀ n, (q n : ℝ≥0) ∈ Icc 0 T := fun n ↦ ⟨bot_le, hq_le n⟩
      have hl : Tendsto (fun n ↦ X (q n) ω) atTop (𝓝 (X t ω)) :=
        (hcont_l t ⟨bot_le, ht⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_tend
            (Eventually.of_forall hmem))
      have hr : Tendsto (fun n ↦ x₀ + multiWienerVec Wt (q n) ω) atTop
          (𝓝 (x₀ + multiWienerVec Wt t ω)) :=
        (hcont_r t ⟨bot_le, ht⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_tend
            (Eventually.of_forall hmem))
      exact tendsto_nhds_unique hl (hr.congr fun n ↦ (hω (q n) (hq_le n)).symm)
  -- Pull back `θ_can` along `Φ` and identify `θ_j = -(θ_can_j ∘ (id × Φ))`
  have hθ_pull_mem (j : Fin d) :
      MemLp (fun z : ℝ≥0 × Ω ↦ θ_can j (z.1, Φ z.2)) 2 (trimMeasureT (μ := Q) T ℱ) := by
    have hsm : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ θ_can j (z.1, Φ z.2)) :=
      (Lp.stronglyMeasurable (θ_can j)).comp_measurable hΦ_p
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      hsm.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    have hlm := @lintegral_map (ℝ≥0 × Ω) (ℝ≥0 × MultiWienerPath d)
      ℱ.predictable (multiWienerFiltration d).predictable
      (trimMeasureT (μ := Q) T ℱ)
      (fun z ↦ ‖θ_can j z‖ₑ ^ (2 : ℝ)) (fun z ↦ (z.1, Φ z.2))
      ((Lp.stronglyMeasurable (θ_can j)).enorm.pow_const (2 : ℝ)) hΦ_p
    rw [← hlm, htrim_law]
    have hf := (Lp.memLp (θ_can j)).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable (θ_can j))] at hf
    simpa only [ENNReal.toReal_ofNat] using hf
  let θ_pull (j : Fin d) : PredictableL2 Q ℱ T :=
    (hθ_pull_mem j).toLp (fun z ↦ θ_can j (z.1, Φ z.2))
  let θ_neg (j : Fin d) : PredictableL2 Q ℱ T := -(θ_pull j)
  have h_X_trim : ∀ᵐ z ∂(trimMeasureT (μ := Q) T ℱ),
      X z.1 z.2 = x₀ + multiWienerVec Wt z.1 z.2 := by
    have hXt_pred : IsStronglyPredictable ℱ (fun t ω ↦ x₀ + multiWienerVec Wt t ω) :=
      isStronglyPredictable_add_brownian hWt_bm x₀
    have hm_pred : MeasurableSet[ℱ.predictable]
        {z : ℝ≥0 × Ω | X z.1 z.2 = x₀ + multiWienerVec Wt z.1 z.2} := by
      have hsub_m : Measurable[ℱ.predictable]
          (fun z : ℝ≥0 × Ω ↦ X z.1 z.2 - (x₀ + multiWienerVec Wt z.1 z.2)) :=
        (hsol.predictable.sub hXt_pred).measurable
      have hm0 := hsub_m (measurableSet_singleton (0 : MultiState d))
      convert hm0 using 1
      ext z; exact sub_eq_zero.symm
    have hprod : ∀ᵐ z ∂((timeMeasureT T).prod Q), X z.1 z.2 = x₀ + multiWienerVec Wt z.1 z.2 := by
      have hm : MeasurableSet {z : ℝ≥0 × Ω | X z.1 z.2 = x₀ + multiWienerVec Wt z.1 z.2} :=
        ℱ.predictable_le_prod _ hm_pred
      rw [ae_iff]
      have hS_eq : {z : ℝ≥0 × Ω | ¬X z.1 z.2 = x₀ + multiWienerVec Wt z.1 z.2} =
          {z : ℝ≥0 × Ω | X z.1 z.2 = x₀ + multiWienerVec Wt z.1 z.2}ᶜ := rfl
      have hsw : ((timeMeasureT T).prod Q)
            {z | X z.1 z.2 = x₀ + multiWienerVec Wt z.1 z.2}ᶜ =
          (Q.prod (timeMeasureT T))
            (Prod.swap ⁻¹' {z | X z.1 z.2 = x₀ + multiWienerVec Wt z.1 z.2}ᶜ) := by
        rw [← Measure.prod_swap (μ := Q) (ν := timeMeasureT T),
          Measure.map_apply measurable_swap hm.compl]
      rw [hS_eq, hsw, Measure.prod_apply (hm.compl.preimage measurable_swap)]
      refine (lintegral_congr_ae (h_X_eq_Wt.mono fun ω hω ↦ ?_)).trans lintegral_zero
      refine measure_mono_null (t := (Ioc (0 : ℝ≥0) T)ᶜ)
        (fun s hs hmem ↦ hs (hω s hmem.2))
        (by rw [timeMeasureT, Measure.restrict_apply measurableSet_Ioc.compl,
          Set.compl_inter_self, measure_empty])
    rw [ae_iff] at hprod ⊢
    change (trimMeasureT T ℱ) {z | X z.1 z.2 = x₀ + multiWienerVec Wt z.1 z.2}ᶜ = 0
    rwa [trimMeasureT_eq_of_measurableSet ℱ Q T hm_pred.compl]
  have hθ_eq_neg_pull (j : Fin d) :
      ⇑(θ_neg j) =ᵐ[trimMeasureT (μ := Q) T ℱ] θ_raw j := by
    have hcan_pull : ∀ᵐ z ∂(trimMeasureT (μ := Q) T ℱ),
        θ_can j (z.1, Φ z.2) =
          (b z.1 (x₀ + multiWienerVec (multiWienerCoord d) z.1 (Φ z.2))).ofLp j := by
      have h0 := ae_iff.mp (canonicalFeedbackTheta_coeFn T b hM hb_meas hb_bd x₀ j)
      have hS_can : MeasurableSet[(multiWienerFiltration d).predictable]
          {a : ℝ≥0 × MultiWienerPath d | ¬θ_can j a =
            (b a.1 (x₀ + multiWienerVec (multiWienerCoord d) a.1 a.2)).ofLp j} := by
        let : MeasurableSpace (ℝ≥0 × MultiWienerPath d) := (multiWienerFiltration d).predictable
        have hsm_t : StronglyMeasurable (fun z : ℝ≥0 × MultiWienerPath d ↦ z.1) :=
          fst_nnreal_stronglyPredictable' (multiWienerFiltration d)
        have hX_p : IsStronglyPredictable (multiWienerFiltration d)
            (fun t w ↦ x₀ + multiWienerVec (multiWienerCoord d) t w) :=
          isStronglyPredictable_add_brownian hW_can x₀
        have hsm_r : StronglyMeasurable
            (fun z : ℝ≥0 × MultiWienerPath d ↦
              (b z.1 (x₀ + multiWienerVec (multiWienerCoord d) z.1 z.2)).ofLp j) :=
          ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).measurable.comp
            (hb_meas.comp (hsm_t.measurable.prodMk hX_p.measurable)) |>.stronglyMeasurable
        convert ((Lp.stronglyMeasurable (θ_can j)).sub hsm_r).measurable
          (MeasurableSet.singleton (0 : ℝ)).compl using 1
        ext z; simp [sub_eq_zero]
      change (trimMeasureT (μ := multiWienerMeasure d) T (multiWienerFiltration d))
        {a : ℝ≥0 × MultiWienerPath d | ¬θ_can j a =
          (b a.1 (x₀ + multiWienerVec (multiWienerCoord d) a.1 a.2)).ofLp j} = 0 at h0
      have hmap := @Measure.map_apply (ℝ≥0 × Ω) (ℝ≥0 × MultiWienerPath d)
        ℱ.predictable (multiWienerFiltration d).predictable
        (trimMeasureT (μ := Q) T ℱ) (fun z ↦ (z.1, Φ z.2)) hΦ_p
        {a : ℝ≥0 × MultiWienerPath d | ¬θ_can j a =
          (b a.1 (x₀ + multiWienerVec (multiWienerCoord d) a.1 a.2)).ofLp j} hS_can
      refine ae_iff.mpr ?_
      change (trimMeasureT (μ := Q) T ℱ) ((fun z : ℝ≥0 × Ω ↦ (z.1, Φ z.2)) ⁻¹'
        {a : ℝ≥0 × MultiWienerPath d | ¬θ_can j a =
          (b a.1 (x₀ + multiWienerVec (multiWienerCoord d) a.1 a.2)).ofLp j}) = 0
      rw [← hmap, htrim_law]
      exact h0
    filter_upwards [Lp.coeFn_neg (θ_pull j), (hθ_pull_mem j).coeFn_toLp,
      hcan_pull, h_X_trim] with z hneg hpull hcp hXz
    rw [hneg, Pi.neg_apply, hpull, hcp]; dsimp only [θ_raw]
    rw [hXz]; rfl
  -- Transfer the Doléans–Dade density inverse `(Z^{-b}_T)⁻¹ = Z^b_{can, T} ∘ Φ` `Q`-a.s.
  have hZ_inv_eq : ∀ᵐ ω ∂Q,
      (doleansDadeExp hW T θ T ω)⁻¹ = doleansDadeExp hW_can T θ_can T (Φ ω) := by
    have h_shift_all : ∀ᵐ ω ∂Q, ∀ j : Fin d,
        itoContinuousMod T (hW.measurable j) (θ j) T ω =
          itoContinuousMod T (hWt_bm.measurable j) (θ_neg j) T ω +
            ∫ s in Ioc (0 : ℝ≥0) T, θ_raw j (s, ω) * θ j (s, ω) ∂timeMeasure := by
      rw [ae_all_iff]; intro j
      have hθ_bd_j : ∀ᵐ z ∂(trimMeasureT (μ := Q) T ℱ), |θ j (z.1, z.2)| ≤ M :=
        ae_iff.mpr (h_trim_ac (ae_iff.mp (hθ_bd.mono fun z hz ↦ by
          have hsq := (Finset.single_le_sum (fun i _ ↦ sq_nonneg (θ i z))
            (Finset.mem_univ j)).trans hz
          nlinarith [abs_nonneg (θ j z), sq_abs (θ j z)])))
      have hθ_pr : IsStronglyPredictable ℱ (fun s ω ↦ θ j (s, ω)) :=
        Lp.stronglyMeasurable (θ j)
      have hθ_raw_pr : IsStronglyPredictable ℱ (fun s ω ↦ θ_raw j (s, ω)) := hθ_sm j
      exact girsanov_ito_shift_ae (hW.brownian j) (hW.measurable j) (hW.continuous_eval j)
        (hWt_bm.brownian j) (hWt_bm.measurable j) (hWt_bm.continuous_eval j) hQ_ac hM
        hθ_pr hθ_bd_j
        ((hWt_eq j).mono fun ω hω s hs ↦ by rw [hω s, girsanovDriftW, min_eq_left hs])
        (θ j) (θ_neg j) hθ_raw_pr (hθ_mem j).coeFn_toLp (hθ_eq_neg_pull j) le_rfl
    have h_pull_all : ∀ᵐ ω ∂Q, ∀ j : Fin d,
        itoContinuousMod T (hWt_bm.measurable j) (θ_pull j) T ω =
          itoContinuousMod T (hW_can.measurable j) (θ_can j) T (Φ ω) := by
      rw [ae_all_iff]; intro j
      exact itoContinuousMod_comp_brownianPath_ae hWt_bm T j (θ_can j) (θ_pull j)
        (hθ_pull_mem j).coeFn_toLp le_rfl
    have h_neg_ito_all : ∀ᵐ ω ∂Q, ∀ j : Fin d,
        itoContinuousMod T (hWt_bm.measurable j) (θ_neg j) T ω =
          -(itoContinuousMod T (hWt_bm.measurable j) (θ_pull j) T ω) := by
      rw [ae_all_iff]; intro j
      have h1 := itoContinuousMod_modification (hWt_bm.brownian j) T (hWt_bm.measurable j)
        (hWt_bm.continuous_eval j) (θ_neg j) le_rfl
      have h2 := itoContinuousMod_modification (hWt_bm.brownian j) T (hWt_bm.measurable j)
        (hWt_bm.continuous_eval j) (θ_pull j) le_rfl
      have h3 := (itoProcessCLM (hWt_bm.brownian j) T T (hWt_bm.measurable j)).map_neg (θ_pull j)
      filter_upwards [h1, h2, Lp.coeFn_neg
        (itoProcessCLM (hWt_bm.brownian j) T T (hWt_bm.measurable j) (θ_pull j))]
        with ω h1ω h2ω hnegω
      rw [h1ω, h2ω, show θ_neg j = -(θ_pull j) from rfl, h3, hnegω, Pi.neg_apply]
    have h_quad_eq : ∀ᵐ ω ∂Q, ∀ j : Fin d,
        ∀ᵐ s ∂(timeMeasureT T), θ j (s, ω) = θ_raw j (s, ω) ∧
          θ_raw j (s, ω) = -(θ_can j (s, Φ ω)) := by
      rw [ae_all_iff]; intro j
      have h1 : ∀ᵐ z ∂((timeMeasureT T).prod Q), θ_raw j z = -(θ_can j (z.1, Φ z.2)) := by
        rw [ae_iff]
        have hm : MeasurableSet[ℱ.predictable] {z | θ_raw j z ≠ -(θ_can j (z.1, Φ z.2))} := by
          have hadd_m : Measurable[ℱ.predictable]
              (fun z : ℝ≥0 × Ω ↦ θ_raw j z + θ_can j (z.1, Φ z.2)) :=
            ((hθ_sm j).add ((Lp.stronglyMeasurable (θ_can j)).comp_measurable hΦ_p)).measurable
          have hm0 := hadd_m (measurableSet_singleton (0 : ℝ)).compl
          convert hm0 using 1
          ext z; exact (not_congr add_eq_zero_iff_eq_neg).symm
        have h0 : trimMeasureT (μ := Q) T ℱ {z | θ_raw j z ≠ -(θ_can j (z.1, Φ z.2))} = 0 :=
          ae_iff.mp (by
            filter_upwards [hθ_eq_neg_pull j, Lp.coeFn_neg (θ_pull j),
              (hθ_pull_mem j).coeFn_toLp] with z h1 h2 h3
            rw [← h1, h2, Pi.neg_apply, h3])
        rwa [trimMeasureT, trim_measurableSet_eq ℱ.predictable_le_prod hm] at h0
      filter_upwards [ae_iff.mpr (hQ_ac (ae_iff.mp h_ae_θ_eq)),
        Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1)]
        with ω hω1 hω2
      filter_upwards [hω1 j, hω2] with s hs1 hs2
      exact ⟨hs1, hs2⟩
    filter_upwards [h_shift_all, h_pull_all, h_neg_ito_all, h_quad_eq]
      with ω hsh hpl hng hqd
    unfold doleansDadeExp
    simp only [min_self, ← Real.exp_neg]
    congr 1
    have hsum_ito : ∑ j : Fin d, itoContinuousMod T (hW.measurable j) (θ j) T ω =
        -(∑ j : Fin d, itoContinuousMod T (hW_can.measurable j) (θ_can j) T (Φ ω)) +
          ∑ j : Fin d, ∫ s in Ioc (0 : ℝ≥0) T, (θ_can j (s, Φ ω)) ^ 2 ∂timeMeasure := by
      simp_rw [hsh, hng, hpl, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ integral_congr_ae ((hqd j).mono fun s ⟨hs1, hs2⟩ ↦ ?_)
      dsimp only; rw [hs1, hs2]; ring
    have hsum_qv : ∑ j : Fin d, ∫ s in Ioc (0 : ℝ≥0) T, (θ j (s, ω)) ^ 2 ∂timeMeasure =
        ∑ j : Fin d, ∫ s in Ioc (0 : ℝ≥0) T, (θ_can j (s, Φ ω)) ^ 2 ∂timeMeasure :=
      Finset.sum_congr rfl fun j _ ↦ integral_congr_ae ((hqd j).mono fun s ⟨hs1, hs2⟩ ↦ by
        dsimp only; rw [hs1, hs2]; ring)
    rw [hsum_ito, hsum_qv]; ring
  -- Change measure from `P` to `Q` and push forward along `Φ`
  let clampedCan (w : MultiWienerPath d) : MultiWienerPath d :=
    shiftedClampedPath x₀ T (fun t ↦ x₀ + multiWienerVec (multiWienerCoord d) t w)
      ((continuous_const.add ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun j ↦ (w j).continuous))).continuousOn)
  have hcl_m : Measurable clampedCan := by
    refine measurable_pi_iff.mpr fun j ↦ ContinuousMap.measurable_iff_eval.mpr fun t ↦ ?_
    change Measurable (fun w : MultiWienerPath d ↦ x₀.ofLp j + w j (min t T))
    exact measurable_const.add ((ContinuousMap.measurable_eval (min t T)).comp
      (measurable_pi_apply j))
  have hZ_can_int : Integrable (doleansDadeExp hW_can T θ_can T) (multiWienerMeasure d) :=
    (multidim_doleans_dade_martingale hW_can T θ_can hM
      (canonicalFeedbackTheta_sq_le T b hM hb_meas hb_bd x₀)).1
  have hZ_can_sm : StronglyMeasurable (doleansDadeExp hW_can T θ_can T) := by
    unfold doleansDadeExp
    refine Real.continuous_exp.comp_stronglyMeasurable ?_
    refine (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ ?_).sub
      (stronglyMeasurable_const.mul (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ ?_))
    · exact ((itoContinuousMod_isStronglyPredictable (hW_can.brownian j) T (hW_can.measurable j)
        (hW_can.continuous_eval j) (θ_can j)).stronglyAdapted (min T T)).mono
        ((multiWienerFiltration d).le _)
    · exact (((Lp.stronglyMeasurable (θ_can j)).mono
        (multiWienerFiltration d).predictable_le_prod).pow 2).integral_prod_left
  have hZ_int_P : Integrable (doleansDadeExp hW T θ T) P :=
    (multidim_doleans_dade_martingale hW T θ hM hθ_bd).1
  have hg_can_int : Integrable (fun w ↦ doleansDadeExp hW_can T θ_can T w * F (clampedCan w))
      (multiWienerMeasure d) :=
    (hZ_can_int.mul_const (max CF 0)).mono'
      (hZ_can_sm.mul (hF_meas.comp hcl_m).stronglyMeasurable).aestronglyMeasurable
      (ae_of_all _ fun w ↦ by
        have hpos : 0 ≤ doleansDadeExp hW_can T θ_can T w := (Real.exp_pos _).le
        rw [norm_mul, Real.norm_of_nonneg hpos, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((hF_bd _).trans (le_max_left _ _)) hpos)
  have h_eq_X_can : ∀ᵐ ω ∂P,
      shiftedClampedPath x₀ T (fun t ↦ X t ω) (hsol.path_cont ω) = clampedCan (Φ ω) :=
    ae_iff.mpr (hP_ac (ae_iff.mp (h_X_eq_Wt.mono fun ω hω ↦ by
      ext j t; change (X (min t T) ω).ofLp j = (x₀ + multiWienerVec Wt (min t T) ω).ofLp j
      rw [hω (min t T) (min_le_right t T)])))
  calc ∫ ω, F (shiftedClampedPath x₀ T (fun t ↦ X t ω) (hsol.path_cont ω)) ∂P
      = ∫ ω, F (clampedCan (Φ ω)) ∂P :=
        integral_congr_ae (h_eq_X_can.mono fun ω hω ↦ by dsimp only; rw [hω])
    _ = ∫ ω, doleansDadeExp hW T θ T ω *
          ((doleansDadeExp hW T θ T ω)⁻¹ * F (clampedCan (Φ ω))) ∂P :=
        integral_congr_ae (ae_of_all _ fun ω ↦ by
          dsimp only; rw [← mul_assoc]
          have hpos : doleansDadeExp hW T θ T ω ≠ 0 := (Real.exp_pos _).ne'
          rw [mul_inv_cancel₀ hpos, one_mul])
    _ = ∫ ω, (doleansDadeExp hW T θ T ω)⁻¹ * F (clampedCan (Φ ω)) ∂Q := by
        have hZ_meas : Measurable (doleansDadeExp hW T θ T) := by
          unfold doleansDadeExp
          refine (Real.continuous_exp.comp_stronglyMeasurable ?_).measurable
          refine (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ ?_).sub
            (stronglyMeasurable_const.mul (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ ?_))
          · exact ((itoContinuousMod_isStronglyPredictable (hW.brownian j) T (hW.measurable j)
              (hW.continuous_eval j) (θ j)).stronglyAdapted (min T T)).mono (ℱ.le _)
          · exact (((Lp.stronglyMeasurable (θ j)).mono ℱ.predictable_le_prod).pow 2)
              |>.integral_prod_left
        change ∫ ω, doleansDadeExp hW T θ T ω *
            ((doleansDadeExp hW T θ T ω)⁻¹ * F (clampedCan (Φ ω))) ∂P =
          ∫ ω, (doleansDadeExp hW T θ T ω)⁻¹ * F (clampedCan (Φ ω))
            ∂(P.withDensity (ENNReal.ofReal ∘ doleansDadeExp hW T θ T))
        rw [integral_withDensity_eq_integral_toReal_smul
          (ENNReal.measurable_ofReal.comp hZ_meas)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        exact integral_congr_ae (ae_of_all _ fun ω ↦ by
          dsimp only [Function.comp_apply]
          have hpos : 0 ≤ doleansDadeExp hW T θ T ω := (Real.exp_pos _).le
          rw [ENNReal.toReal_ofReal hpos, smul_eq_mul])
    _ = ∫ ω, doleansDadeExp hW_can T θ_can T (Φ ω) * F (clampedCan (Φ ω)) ∂Q :=
        integral_congr_ae (hZ_inv_eq.mono fun ω hω ↦ by dsimp only; rw [hω])
    _ = ∫ w, doleansDadeExp hW_can T θ_can T w * F (clampedCan w) ∂(multiWienerMeasure d) := by
        have h_aesm : AEStronglyMeasurable
            (fun w ↦ doleansDadeExp hW_can T θ_can T w * F (clampedCan w)) (Q.map Φ) := by
          rw [hlaw]; exact hg_can_int.aestronglyMeasurable
        have h := integral_map hΦ_m.aemeasurable h_aesm
        rw [hlaw] at h
        exact h.symm

/-- **Uniqueness in law for multidimensional Borel-measurable bounded feedback SDEs (`16.08`):**
any two weak solutions `(Ω₁, ℱ₁, P₁, W₁, X₁)` and `(Ω₂, ℱ₂, P₂, W₂, X₂)` of
`dX_t = b(t, X_t) dt + dW_t`, `X_0 = x₀` on `[0, T]` with the same jointly Borel-measurable,
uniformly bounded drift `b` satisfy identical expectations for every bounded Borel-measurable
path functional `F : MultiWienerPath d → ℝ` evaluated on the clamped trajectory
`t ↦ X_i(min t T)`.

Adapted from [karatzasshreve1991]: differs from Proposition 5.3.10 by applying inverse Girsanov
(`multidim_girsanov_brownian` with `-b(s, X_s)`) to reduce both weak solutions to the same
Radon–Nikodym-weighted canonical `d`-dimensional Wiener integral. -/
@[main_result, cite karatzasshreve1991 "Proposition 5.3.10, uniqueness in law via Girsanov"
  (relation := adapted)]
theorem unique_law_measurable_feedback {d : ℕ} (T : ℝ≥0)
    (b : ℝ≥0 → MultiState d → MultiState d) {M : ℝ} (hM : 0 ≤ M)
    (hb_meas : Measurable (Function.uncurry b))
    (hb_bd : ∀ t ≤ T, ∀ x : MultiState d, ‖b t x‖ ≤ M)
    (x₀ : MultiState d)
    {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {ℱ₂ : Filtration ℝ≥0 mΩ₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {W₁ : Fin d → ℝ≥0 → Ω₁ → ℝ} {W₂ : Fin d → ℝ≥0 → Ω₂ → ℝ}
    {X₁ : ℝ≥0 → Ω₁ → MultiState d} {X₂ : ℝ≥0 → Ω₂ → MultiState d}
    (h1 : IsWeakAdditiveFeedbackSolution T b x₀ ℱ₁ P₁ W₁ X₁)
    (h2 : IsWeakAdditiveFeedbackSolution T b x₀ ℱ₂ P₂ W₂ X₂)
    {F : MultiWienerPath d → ℝ} (hF_meas : Measurable F) {CF : ℝ} (hF_bd : ∀ w, |F w| ≤ CF) :
    ∫ ω, F (shiftedClampedPath x₀ T (fun t ↦ X₁ t ω) (h1.path_cont ω)) ∂P₁ =
      ∫ ω, F (shiftedClampedPath x₀ T (fun t ↦ X₂ t ω) (h2.path_cont ω)) ∂P₂ :=
  (weak_feedback_expectation_eq_canonical T b hM hb_meas hb_bd x₀ h1 hF_meas hF_bd).trans
    (weak_feedback_expectation_eq_canonical T b hM hb_meas hb_bd x₀ h2 hF_meas hF_bd).symm

end OptimizationDynamics.OptimalControl.Stochastic
