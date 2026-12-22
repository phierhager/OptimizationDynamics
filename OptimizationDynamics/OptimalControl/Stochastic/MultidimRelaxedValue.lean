/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Foundations.Probability.Ito.Analysis.FiniteMeasureCauchySchwarz
import OptimizationDynamics.Probability.Multidim.EulerConvergence
import Mathlib.Probability.Kernel.MeasurableIntegral
public import OptimizationDynamics.OptimalControl.Stochastic.MultidimRelaxedAvg
import OptimizationDynamics.OptimalControl.Stochastic.MultidimRelaxedChattering

/-! # Multidimensional Nonlinear SDE Chattering and Zero Relaxation Gap (`16.07`)
This module proves the two headline theorems for relaxed stochastic controls (`16.07`):
* `multidim_nonlinear_sde_chattering_l2`: strong `L²` chattering approximation for arbitrary
  `(d, m)` nonlinear drift-controlled SDEs
  `dX_t = b(t, X_t, u_t) dt + ∑_{j=1}^m σ_j(t, X_t) dW^j_t`.
* `multidim_relaxed_value_eq_strict_inf`: zero relaxation gap between strict and relaxed Bolza
  optimal control values for continuous Lipschitz running and terminal costs.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.ItoIntegralL2
open scoped NNReal ENNReal RealInnerProductSpace

namespace OptimizationDynamics.OptimalControl.Stochastic

open OptimizationDynamics.Probability.Multidim

private lemma fst_nnreal_stronglyPredictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ z.1) := by
  have h1 : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ (z.1 : ℝ).toNNReal) :=
    continuous_real_toNNReal.comp_stronglyMeasurable (continuous_fst_stronglyPredictable ℱ)
  exact (funext fun _ ↦ Real.toNNReal_coe : (fun z : ℝ≥0 × Ω ↦ (z.1 : ℝ).toNNReal) = _) ▸ h1

/-! ### Part 3: Strong `L²` chattering approximation and zero relaxation gap (`16.07`) -/

section MainChattering

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {d m : ℕ}
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]

/-- Nonlinear drift-controlled multidimensional SDE data on `[0, T]` with uncontrolled
Lipschitz diffusion `σ(t, x)` and jointly continuous, uniformly Lipschitz-in-`x` drift
`b(t, x, a)`. -/
structure MultidimChatteringData (T : ℝ≥0) (d m : ℕ) (U : Type*)
    [NormedAddCommGroup U] [NormedSpace ℝ U] (U_set : Set U) where
  /-- Controlled drift field `(t, x, a) ↦ b(t, x, a) ∈ ℝ^d`. -/
  drift : ℝ≥0 → MultiState d → U → MultiState d
  /-- Uncontrolled diffusion columns `(t, x, j) ↦ σ_j(t, x) ∈ ℝ^d`. -/
  diff : ℝ≥0 → MultiState d → Fin m → MultiState d
  /-- Uniform spatial Lipschitz constant for `drift`. -/
  driftLip : ℝ≥0
  /-- Uniform spatial Lipschitz constant for each diffusion column. -/
  diffLip : ℝ≥0
  /-- Uniform anchor bound for `drift(t, 0, a)` on `[0, T] × U_set`. -/
  driftAnchor : ℝ
  /-- Uniform anchor bound for `diff(t, 0, j)` on `[0, T]`. -/
  diffAnchor : ℝ
  driftAnchor_nonneg : 0 ≤ driftAnchor
  diffAnchor_nonneg : 0 ≤ diffAnchor
  drift_cont : Continuous (fun q : (ℝ≥0 × MultiState d) × U ↦ drift q.1.1 q.1.2 q.2)
  diff_cont : ∀ j, Continuous (fun q : ℝ≥0 × MultiState d ↦ diff q.1 q.2 j)
  drift_lipschitz : ∀ t a, LipschitzWith driftLip (fun x ↦ drift t x a)
  diff_lipschitz : ∀ t j, LipschitzWith diffLip (fun x ↦ diff t x j)
  drift_anchor_bound : ∀ t ≤ T, ∀ a ∈ U_set, ‖drift t 0 a‖ ≤ driftAnchor
  diff_anchor_bound : ∀ t ≤ T, ∀ j, ‖diff t 0 j‖ ≤ diffAnchor

/-- Instantiates `NonautonomousMultiSDEData` for a relaxed control `κ` by integrating the
drift against `κ(t, ω)` (truncated to `0` past horizon `T`). -/
def MultidimChatteringData.toRelaxedSDEData {T : ℝ≥0} {U_set : Set U}
    (D : MultidimChatteringData T d m U U_set)
    (κ : MultidimRelaxedControl ℱ U U_set) :
    NonautonomousMultiSDEData ℱ μ d m where
  drift t ω x := if t ≤ T then relaxedDrift D.drift κ t ω x else 0
  diff t _ x j := if t ≤ T then D.diff t x j else 0
  driftLip := D.driftLip
  diffLip := D.diffLip
  drift_lipschitz t ω := by
    split_ifs with ht
    · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [dist_eq_norm, dist_eq_norm]
      unfold relaxedDrift
      have hi (z : MultiState d) : Integrable (fun a ↦ D.drift t z a) (κ.kernel (t, ω)) := by
        refine Integrable.of_bound
          ((D.drift_cont.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id))
            |>.aestronglyMeasurable) (D.driftAnchor + (D.driftLip : ℝ) * ‖z‖) ?_
        filter_upwards [κ.supported_on t ω] with a ha
        have h1 := (D.drift_lipschitz t a).dist_le_mul z 0
        rw [dist_eq_norm, dist_eq_norm, sub_zero] at h1
        have h2 := norm_add_le (D.drift t z a - D.drift t 0 a) (D.drift t 0 a)
        rw [sub_add_cancel] at h2
        linarith [D.drift_anchor_bound t ht a ha]
      rw [← integral_sub (hi x) (hi y)]
      calc ‖∫ a, (D.drift t x a - D.drift t y a) ∂(κ.kernel (t, ω))‖
          ≤ ∫ a, ‖D.drift t x a - D.drift t y a‖ ∂(κ.kernel (t, ω)) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _a, (D.driftLip : ℝ) * ‖x - y‖ ∂(κ.kernel (t, ω)) :=
            integral_mono ((hi x).sub (hi y)).norm (integrable_const _) fun a ↦ by
              simpa [dist_eq_norm] using (D.drift_lipschitz t a).dist_le_mul x y
        _ = (D.driftLip : ℝ) * ‖x - y‖ := by simp [probReal_univ]
    · refine LipschitzWith.of_dist_le_mul fun _ _ ↦ by
        simp only [dist_self]; positivity
  diff_lipschitz t _ j := by
    split_ifs
    · exact D.diff_lipschitz t j
    · refine LipschitzWith.of_dist_le_mul fun _ _ ↦ by
        simp only [dist_self]; positivity
  drift_predictable {X} hX := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hsm_t : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ z.1) :=
      fst_nnreal_stronglyPredictable ℱ
    have hsm_arg : StronglyMeasurable (fun p : (ℝ≥0 × Ω) × U ↦
        D.drift p.1.1 (X p.1.1 p.1.2) p.2) :=
      D.drift_cont.comp_stronglyMeasurable
        (((hsm_t.comp_measurable measurable_fst).prodMk (hX.comp_measurable measurable_fst)).prodMk
          measurable_snd.stronglyMeasurable)
    have hsm_int :
        StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ relaxedDrift D.drift κ z.1 z.2 (X z.1 z.2)) :=
      hsm_arg.integral_kernel_prod_right'
    have hm_le : MeasurableSet {z : ℝ≥0 × Ω | z.1 ≤ T} :=
      hsm_t.measurable measurableSet_Iic
    exact StronglyMeasurable.ite hm_le hsm_int stronglyMeasurable_const
  diff_predictable {X} hX j := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hsm_t : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ z.1) :=
      fst_nnreal_stronglyPredictable ℱ
    have hsm_d : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ D.diff z.1 (X z.1 z.2) j) :=
      (D.diff_cont j).comp_stronglyMeasurable (hsm_t.prodMk hX)
    have hm_le : MeasurableSet {z : ℝ≥0 × Ω | z.1 ≤ T} :=
      hsm_t.measurable measurableSet_Iic
    exact StronglyMeasurable.ite hm_le hsm_d stronglyMeasurable_const
  drift_zero_memLp S := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hsm_t : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ z.1) :=
      fst_nnreal_stronglyPredictable ℱ
    have hsm_arg : StronglyMeasurable (fun p : (ℝ≥0 × Ω) × U ↦ D.drift p.1.1 0 p.2) :=
      D.drift_cont.comp_stronglyMeasurable
        (((hsm_t.comp_measurable measurable_fst).prodMk stronglyMeasurable_const).prodMk
          measurable_snd.stronglyMeasurable)
    have hm_le : MeasurableSet {z : ℝ≥0 × Ω | z.1 ≤ T} :=
      hsm_t.measurable measurableSet_Iic
    have hsm : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
        if z.1 ≤ T then relaxedDrift D.drift κ z.1 z.2 0 else 0) :=
      StronglyMeasurable.ite hm_le hsm_arg.integral_kernel_prod_right' stronglyMeasurable_const
    refine MemLp.of_bound hsm.aestronglyMeasurable D.driftAnchor (ae_of_all _ fun z ↦ ?_)
    split_ifs with ht
    · unfold relaxedDrift
      calc ‖∫ a, D.drift z.1 0 a ∂(κ.kernel z)‖
          ≤ ∫ a, ‖D.drift z.1 0 a‖ ∂(κ.kernel z) := norm_integral_le_integral_norm _
        _ ≤ ∫ _a, D.driftAnchor ∂(κ.kernel z) := by
            refine integral_mono_ae ?_ (integrable_const _)
              ((κ.supported_on z.1 z.2).mono fun a ha ↦ D.drift_anchor_bound z.1 ht a ha)
            exact Integrable.of_bound
              ((D.drift_cont.comp ((continuous_const.prodMk continuous_const).prodMk
                continuous_id)).aestronglyMeasurable.norm) D.driftAnchor
              ((κ.supported_on z.1 z.2).mono fun a ha ↦ by
                simpa [Real.norm_of_nonneg (norm_nonneg _)] using
                  D.drift_anchor_bound z.1 ht a ha)
        _ = D.driftAnchor := by simp [probReal_univ]
    · simpa using D.driftAnchor_nonneg
  diff_zero_memLp S j := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hsm_t : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ z.1) :=
      fst_nnreal_stronglyPredictable ℱ
    have hsm_d : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ D.diff z.1 0 j) :=
      (D.diff_cont j).comp_stronglyMeasurable (hsm_t.prodMk stronglyMeasurable_const)
    have hm_le : MeasurableSet {z : ℝ≥0 × Ω | z.1 ≤ T} :=
      hsm_t.measurable measurableSet_Iic
    refine MemLp.of_bound
      ((StronglyMeasurable.ite hm_le hsm_d stronglyMeasurable_const).aestronglyMeasurable)
      D.diffAnchor (ae_of_all _ fun z ↦ ?_)
    split_ifs with ht
    · exact D.diff_anchor_bound z.1 ht j
    · simpa using D.diffAnchor_nonneg

/-- Instantiates `NonautonomousMultiSDEData` for a strict admissible control `u`. -/
def MultidimChatteringData.toStrictSDEData {T : ℝ≥0} {U_set : Set U}
    (D : MultidimChatteringData T d m U U_set)
    (u : AdmissibleControl ℱ U (fun _ _ ↦ U_set)) :
    NonautonomousMultiSDEData ℱ μ d m :=
  D.toRelaxedSDEData (diracRelaxedControl u)

set_option maxHeartbeats 400000 in
-- Increased heartbeat budget for the product-space chattering assembly and Grönwall bounds.
/-- Internal joint chattering lemma controlling both the state `L²` error `𝔼‖X^u_t - X^κ_t‖²`
and the running-cost averaging `L²` error `𝔼|∫_{(0, T]} (ℓ(s, X^κ_s, u_s) - ℓ_κ(s, X^κ_s)) ds|²`
simultaneously via the product-valued integrand `(D.drift, ℓ) : MultiState d × ℝ`. -/
private theorem multidim_chattering_with_cost {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    {T : ℝ≥0} {U_set : Set U} (hUc : IsCompact U_set) (hUne : U_set.Nonempty)
    (D : MultidimChatteringData T d m U U_set)
    (ℓ : ℝ≥0 → MultiState d → U → ℝ) {Lℓ : ℝ≥0} {Mℓ : ℝ} (_hMℓ : 0 ≤ Mℓ)
    (hℓ_cont : Continuous (fun q : (ℝ≥0 × MultiState d) × U ↦ ℓ q.1.1 q.1.2 q.2))
    (hℓ_lip : ∀ t a, LipschitzWith Lℓ (fun x ↦ ℓ t x a))
    (hℓ_bd : ∀ t ≤ T, ∀ a ∈ U_set, |ℓ t 0 a| ≤ Mℓ)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    (κ : MultidimRelaxedControl ℱ U U_set)
    {Xκ : ℝ≥0 → Ω → MultiState d}
    (hXκ_sol : IsGlobalMultiSDESolution hW (D.toRelaxedSDEData κ) X₀ Xκ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (u : AdmissibleControl ℱ U (fun _ _ ↦ U_set))
      (Xu : ℝ≥0 → Ω → MultiState d),
      IsGlobalMultiSDESolution hW (D.toStrictSDEData u) X₀ Xu ∧
      (∀ t ≤ T, ∫ ω, ‖Xu t ω - Xκ t ω‖ ^ 2 ∂μ < ε) ∧
      ∫ ω, (∫ s in Ioc (0 : ℝ≥0) T,
        (ℓ s (Xκ s ω) (u.control s ω) - relaxedCost ℓ κ s ω (Xκ s ω)) ∂timeMeasure) ^ 2 ∂μ < δ := by
  -- Extract horizon-`T` solution and uniform `L²` moment / increment bounds for `Xκ`
  obtain ⟨bκ, Hκ, hXκ⟩ := hXκ_sol.horizon_solution T
  let K_G : ℝ := 3 * ((T : ℝ) * (D.driftLip : ℝ) ^ 2 + (m : ℝ) * (D.diffLip : ℝ) ^ 2)
  have hKG_nn : 0 ≤ K_G := by positivity
  let α_c : ℝ := min (ε / (6 * Real.exp (K_G * (T : ℝ)))) δ
  have hα_pos : 0 < α_c := lt_min (by positivity) hδ
  have hα_le_ε : α_c ≤ ε / (6 * Real.exp (K_G * (T : ℝ))) := min_le_left _ _
  have hα_le_δ : α_c ≤ δ := min_le_right _ _
  -- Uniform `L²` moment bound on `[0, T]` from `multi_sde_l2_moment_bound`
  let MX : ℝ := (3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) +
    6 * ((T : ℝ) * ∫ z, ‖(D.toRelaxedSDEData (μ := μ) κ).drift z.1 z.2 0‖ ^ 2
            ∂(trimMeasureT (μ := μ) T ℱ) +
      ∑ j : Fin m, ∫ z, ‖(D.toRelaxedSDEData (μ := μ) κ).diff z.1 z.2 0 j‖ ^ 2
            ∂(trimMeasureT (μ := μ) T ℱ))) *
    Real.exp (6 * ((T : ℝ) * (D.driftLip : ℝ) ^ 2 + (m : ℝ) * (D.diffLip : ℝ) ^ 2) * (T : ℝ))
  have hMX_nn : 0 ≤ MX := by
    refine mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
      (mul_nonneg (by norm_num) (add_nonneg
        (mul_nonneg (NNReal.coe_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)))) (Real.exp_pos _).le
  have hXκ_mom (t : ℝ≥0) (ht : t ≤ T) : ∫ ω, ‖Xκ t ω‖ ^ 2 ∂μ ≤ MX := by
    have hm := multi_sde_l2_moment_bound hW T (D.toRelaxedSDEData κ) hX₀ hX₀_mem hXκ t ht
    refine hm.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ?_)
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by positivity)
    · exact add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
        (mul_nonneg (by norm_num) (add_nonneg
          (mul_nonneg (NNReal.coe_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)))
  have hXκ_mem (t : ℝ≥0) (ht : t ≤ T) : MemLp (Xκ t) 2 μ := by
    have h_ae : Xκ t =ᵐ[μ] multiItoProcess hW T X₀ bκ Hκ t :=
      hXκ.equation.mono fun ω hω ↦ hω t ht
    have h_ito := multiItoProcess_memLp hW T hX₀_mem bκ Hκ ht
    exact h_ito.ae_eq h_ae.symm
  -- Helper: Fubini on `(Ioc s t × univ)` for `‖Xκ z‖²`
  have hXκ_prod : MemLp (Function.uncurry Xκ) 2 ((timeMeasureT T).prod μ) :=
    memLp_of_memLp_trim ℱ.predictable_le_prod hXκ.memLp
  have hXκ_band_le (s t : ℝ≥0) (hst : s ≤ t) (htT : t ≤ T) :
      ∫ z in Ioc s t ×ˢ (Set.univ : Set Ω), ‖Xκ z.1 z.2‖ ^ 2
        ∂(trimMeasureT (μ := μ) T ℱ) ≤ MX * ((t : ℝ) - (s : ℝ)) := by
    have hS : MeasurableSet[ℱ.predictable] (Ioc s t ×ˢ (Set.univ : Set Ω)) :=
      measurableSet_predictable_Ioc_prod s t MeasurableSet.univ
    have h_trim_eq : ∫ z in Ioc s t ×ˢ (Set.univ : Set Ω), ‖Xκ z.1 z.2‖ ^ 2
        ∂(trimMeasureT (μ := μ) T ℱ) =
        ∫ z in Ioc s t ×ˢ (Set.univ : Set Ω), ‖Xκ z.1 z.2‖ ^ 2 ∂((timeMeasureT T).prod μ) := by
      rw [← integral_indicator (ℱ.predictable_le_prod _ hS),
        ← integral_indicator hS]
      have h_ind_sm : StronglyMeasurable[ℱ.predictable]
          ((Ioc s t ×ˢ (Set.univ : Set Ω)).indicator (fun z : ℝ≥0 × Ω ↦ ‖Xκ z.1 z.2‖ ^ 2)) :=
        (hXκ.predictable.norm.pow 2).indicator hS
      exact (integral_trim ℱ.predictable_le_prod h_ind_sm).symm
    have hres : ((timeMeasureT T).prod μ).restrict (Ioc s t ×ˢ (Set.univ : Set Ω)) =
        (timeMeasure.restrict (Ioc s t)).prod μ := by
      rw [← Measure.prod_restrict, Measure.restrict_univ,
        timeMeasureT, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (show Ioc s t ⊆ Ioc 0 T from
          fun r hr ↦ ⟨lt_of_le_of_lt bot_le hr.1, hr.2.trans htT⟩)]
    rw [h_trim_eq, hres]
    have hsq_i : Integrable (fun z : ℝ≥0 × Ω ↦ ‖Xκ z.1 z.2‖ ^ 2)
        ((timeMeasure.restrict (Ioc s t)).prod μ) :=
      hXκ_prod.norm.integrable_sq.mono_measure
        (Measure.prod_mono
          (Measure.restrict_mono (show Ioc s t ⊆ Ioc 0 T from
            fun r hr ↦ ⟨lt_of_le_of_lt bot_le hr.1, hr.2.trans htT⟩) le_rfl) le_rfl)
    rw [MeasureTheory.integral_prod _ hsq_i]
    have hfin : IsFiniteMeasure (timeMeasure.restrict (Ioc s t)) :=
      ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
          exact ENNReal.ofReal_lt_top⟩
    calc ∫ r in Ioc s t, (∫ ω, ‖Xκ r ω‖ ^ 2 ∂μ) ∂timeMeasure
        ≤ ∫ _r in Ioc s t, MX ∂timeMeasure :=
          integral_mono_ae hsq_i.integral_prod_left (integrable_const MX)
            ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ hXκ_mom r (hr.2.trans htT))
      _ = MX * ((t : ℝ) - (s : ℝ)) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real,
            MathFin.ItoIntegralL2.timeMeasure_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr (by exact_mod_cast hst))]
  -- Uniform `L²` time-increment bound `𝔼‖Xκ t - Xκ s‖² ≤ Cinc * (t - s)`
  let C_b : ℝ := 2 * (D.driftAnchor ^ 2 + (D.driftLip : ℝ) ^ 2 * MX)
  let C_σ : ℝ := 2 * (D.diffAnchor ^ 2 + (D.diffLip : ℝ) ^ 2 * MX)
  let Cinc : ℝ := 2 * (T : ℝ) * C_b + 2 * (m : ℝ) * C_σ
  have hCinc_nn : 0 ≤ Cinc := by positivity
  have hXκ_inc (s t : ℝ≥0) (hst : s ≤ t) (htT : t ≤ T) :
      ∫ ω, ‖Xκ t ω - Xκ s ω‖ ^ 2 ∂μ ≤ Cinc * ((t : ℝ) - (s : ℝ)) := by
    have h_ae_diff : (fun ω ↦ ‖Xκ t ω - Xκ s ω‖ ^ 2) =ᵐ[μ]
        fun ω ↦ ‖multiItoProcess hW T X₀ bκ Hκ t ω -
          multiItoProcess hW T X₀ bκ Hκ s ω‖ ^ 2 :=
      hXκ.equation.mono fun ω hω ↦ by dsimp only; rw [hω t htT, hω s (hst.trans htT)]
    have h_vol : ∫ _z in Ioc s t ×ˢ (Set.univ : Set Ω), (1 : ℝ)
        ∂(trimMeasureT (μ := μ) T ℱ) = (t : ℝ) - (s : ℝ) := by
      have hS : MeasurableSet[ℱ.predictable] (Ioc s t ×ˢ (Set.univ : Set Ω)) :=
        measurableSet_predictable_Ioc_prod s t MeasurableSet.univ
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      change ((((timeMeasureT T).prod μ).trim ℱ.predictable_le_prod)
        (Ioc s t ×ˢ (Set.univ : Set Ω))).toReal = (t : ℝ) - (s : ℝ)
      rw [trim_measurableSet_eq ℱ.predictable_le_prod hS, Measure.prod_prod, measure_univ, mul_one,
        timeMeasureT, Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr (show Ioc s t ⊆ Ioc 0 T from
          fun r hr ↦ ⟨lt_of_le_of_lt bot_le hr.1, hr.2.trans htT⟩),
        MathFin.ItoIntegralL2.timeMeasure_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (by exact_mod_cast hst))]
    have h_pos_t : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), z.1 ≤ T := by
      rw [ae_iff]
      have hS : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | z.1 ≤ T}ᶜ :=
        ((fst_nnreal_stronglyPredictable ℱ).measurable (measurableSet_Iic (a := T))).compl
      change (((timeMeasureT T).prod μ).trim ℱ.predictable_le_prod)
        {z : ℝ≥0 × Ω | z.1 ≤ T}ᶜ = 0
      rw [trim_measurableSet_eq ℱ.predictable_le_prod hS,
        show {z : ℝ≥0 × Ω | z.1 ≤ T}ᶜ = (Iic T)ᶜ ×ˢ Set.univ by ext z; simp [Set.mem_prod],
        Measure.prod_prod, timeMeasureT, Measure.restrict_apply measurableSet_Iic.compl,
        show (Iic T)ᶜ ∩ Ioc 0 T = ∅ by
          ext r; simp only [Set.mem_inter_iff, Set.mem_compl_iff,
            Set.mem_Iic, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false, not_and]
          exact fun h _ ↦ h,
        measure_empty, zero_mul]
    have h_b_bd : ∑ a : Fin d, ∫ z in Ioc s t ×ˢ (Set.univ : Set Ω), (bκ a z) ^ 2
        ∂(trimMeasureT (μ := μ) T ℱ) ≤ C_b * ((t : ℝ) - (s : ℝ)) := by
      have hfin_ν : IsFiniteMeasure ((trimMeasureT (μ := μ) T ℱ).restrict
          (Ioc s t ×ˢ (Set.univ : Set Ω))) := by
        have hS : MeasurableSet[ℱ.predictable] (Ioc s t ×ˢ (Set.univ : Set Ω)) :=
          measurableSet_predictable_Ioc_prod s t MeasurableSet.univ
        refine ⟨?_⟩
        rw [Measure.restrict_apply_univ]
        change (((timeMeasureT T).prod μ).trim ℱ.predictable_le_prod)
          (Ioc s t ×ˢ (Set.univ : Set Ω)) < ∞
        rw [trim_measurableSet_eq ℱ.predictable_le_prod hS, Measure.prod_prod, measure_univ,
          mul_one, timeMeasureT, Measure.restrict_apply measurableSet_Ioc,
          Set.inter_eq_left.mpr (show Ioc s t ⊆ Ioc 0 T from
            fun r hr ↦ ⟨lt_of_le_of_lt bot_le hr.1, hr.2.trans htT⟩),
          MathFin.ItoIntegralL2.timeMeasure_Ioc]
        exact ENNReal.ofReal_lt_top
      have hsum_i (a : Fin d) : IntegrableOn (fun z ↦ (bκ a z) ^ 2)
          (Ioc s t ×ˢ (Set.univ : Set Ω)) (trimMeasureT (μ := μ) T ℱ) :=
        ((Lp.memLp (bκ a)).norm.integrable_sq.congr (ae_of_all _ fun _ ↦ by
          simp [Real.norm_eq_abs])).integrableOn
      rw [← integral_finsetSum _ fun a _ ↦ hsum_i a]
      have hX_i : IntegrableOn (fun z : ℝ≥0 × Ω ↦ ‖Xκ z.1 z.2‖ ^ 2)
          (Ioc s t ×ˢ (Set.univ : Set Ω)) (trimMeasureT (μ := μ) T ℱ) :=
        (hXκ.memLp.norm.integrable_sq).integrableOn
      have h_rhs_i := ((integrable_const (D.driftAnchor ^ 2)).add
        (hX_i.const_mul ((D.driftLip : ℝ) ^ 2))).const_mul 2
      have hmono : ∫ z in Ioc s t ×ˢ (Set.univ : Set Ω), ∑ a : Fin d, (bκ a z) ^ 2
            ∂(trimMeasureT (μ := μ) T ℱ) ≤
          ∫ z in Ioc s t ×ˢ (Set.univ : Set Ω),
            2 * (D.driftAnchor ^ 2 + (D.driftLip : ℝ) ^ 2 * ‖Xκ z.1 z.2‖ ^ 2)
            ∂(trimMeasureT (μ := μ) T ℱ) := by
        refine integral_mono_ae (integrable_finsetSum _ fun a _ ↦ hsum_i a) h_rhs_i ?_
        filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hXκ.drift_ae),
          ae_restrict_of_ae h_pos_t] with z hbz hzt
        simp_rw [hbz]
        rw [← EuclideanSpace.real_norm_sq_eq]
        dsimp only [MultidimChatteringData.toRelaxedSDEData]
        rw [ite_eq_left hzt]
        have hgrow : ‖relaxedDrift D.drift κ z.1 z.2 (Xκ z.1 z.2)‖ ≤
            D.driftAnchor + (D.driftLip : ℝ) * ‖Xκ z.1 z.2‖ := by
          unfold relaxedDrift
          calc ‖∫ a, D.drift z.1 (Xκ z.1 z.2) a ∂(κ.kernel z)‖
              ≤ ∫ a, ‖D.drift z.1 (Xκ z.1 z.2) a‖ ∂(κ.kernel z) :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ _a, (D.driftAnchor + (D.driftLip : ℝ) * ‖Xκ z.1 z.2‖) ∂(κ.kernel z) := by
                have hpt (a : U) (ha : a ∈ U_set) : ‖D.drift z.1 (Xκ z.1 z.2) a‖ ≤
                    D.driftAnchor + (D.driftLip : ℝ) * ‖Xκ z.1 z.2‖ := by
                  have hl := (D.drift_lipschitz z.1 a).dist_le_mul (Xκ z.1 z.2) 0
                  rw [dist_eq_norm, dist_eq_norm, sub_zero] at hl
                  have ht := norm_add_le (D.drift z.1 (Xκ z.1 z.2) a - D.drift z.1 0 a)
                    (D.drift z.1 0 a)
                  rw [sub_add_cancel] at ht
                  linarith [D.drift_anchor_bound z.1 hzt a ha]
                refine integral_mono_ae
                  (Integrable.of_bound
                    (D.drift_cont.comp ((continuous_const.prodMk continuous_const).prodMk
                      continuous_id)).aestronglyMeasurable
                    (D.driftAnchor + (D.driftLip : ℝ) * ‖Xκ z.1 z.2‖)
                    ((κ.supported_on z.1 z.2).mono hpt)).norm
                  (integrable_const _) ((κ.supported_on z.1 z.2).mono hpt)
            _ = D.driftAnchor + (D.driftLip : ℝ) * ‖Xκ z.1 z.2‖ := by simp [probReal_univ]
        nlinarith [norm_nonneg (relaxedDrift D.drift κ z.1 z.2 (Xκ z.1 z.2)),
          D.driftAnchor_nonneg, mul_nonneg D.driftLip.coe_nonneg (norm_nonneg (Xκ z.1 z.2)),
          sq_nonneg (D.driftAnchor - (D.driftLip : ℝ) * ‖Xκ z.1 z.2‖)]
      rw [integral_const_mul, integral_add (integrable_const _) (hX_i.const_mul _),
        integral_const_mul] at hmono
      have hc1 : ∫ _z in Ioc s t ×ˢ (Set.univ : Set Ω), D.driftAnchor ^ 2
          ∂(trimMeasureT (μ := μ) T ℱ) = D.driftAnchor ^ 2 * ((t : ℝ) - (s : ℝ)) := by
        have := congrArg (D.driftAnchor ^ 2 * ·) h_vol
        rw [← integral_const_mul] at this
        simpa [mul_comm] using this
      rw [hc1] at hmono
      have hxb := mul_le_mul_of_nonneg_left (hXκ_band_le s t hst htT) (sq_nonneg (D.driftLip : ℝ))
      dsimp only [C_b]; linarith
    have h_σ_bd : ∑ a : Fin d, ∑ j : Fin m, ∫ z in Ioc s t ×ˢ (Set.univ : Set Ω), (Hκ a j z) ^ 2
        ∂(trimMeasureT (μ := μ) T ℱ) ≤ (m : ℝ) * C_σ * ((t : ℝ) - (s : ℝ)) := by
      have hfin_ν : IsFiniteMeasure ((trimMeasureT (μ := μ) T ℱ).restrict
          (Ioc s t ×ˢ (Set.univ : Set Ω))) := by
        have hS : MeasurableSet[ℱ.predictable] (Ioc s t ×ˢ (Set.univ : Set Ω)) :=
          measurableSet_predictable_Ioc_prod s t MeasurableSet.univ
        refine ⟨?_⟩
        rw [Measure.restrict_apply_univ]
        change (((timeMeasureT T).prod μ).trim ℱ.predictable_le_prod)
          (Ioc s t ×ˢ (Set.univ : Set Ω)) < ∞
        rw [trim_measurableSet_eq ℱ.predictable_le_prod hS, Measure.prod_prod, measure_univ,
          mul_one, timeMeasureT, Measure.restrict_apply measurableSet_Ioc,
          Set.inter_eq_left.mpr (show Ioc s t ⊆ Ioc 0 T from
            fun r hr ↦ ⟨lt_of_le_of_lt bot_le hr.1, hr.2.trans htT⟩),
          MathFin.ItoIntegralL2.timeMeasure_Ioc]
        exact ENNReal.ofReal_lt_top
      have hsum_i (a : Fin d) (j : Fin m) : IntegrableOn (fun z ↦ (Hκ a j z) ^ 2)
          (Ioc s t ×ˢ (Set.univ : Set Ω)) (trimMeasureT (μ := μ) T ℱ) :=
        ((Lp.memLp (Hκ a j)).norm.integrable_sq.congr (ae_of_all _ fun _ ↦ by
          simp [Real.norm_eq_abs])).integrableOn
      rw [Finset.sum_comm]
      have hj_bd (j : Fin m) : ∑ a : Fin d, ∫ z in Ioc s t ×ˢ (Set.univ : Set Ω), (Hκ a j z) ^ 2
          ∂(trimMeasureT (μ := μ) T ℱ) ≤ C_σ * ((t : ℝ) - (s : ℝ)) := by
        rw [← integral_finsetSum _ fun a _ ↦ hsum_i a j]
        have hX_i : IntegrableOn (fun z : ℝ≥0 × Ω ↦ ‖Xκ z.1 z.2‖ ^ 2)
            (Ioc s t ×ˢ (Set.univ : Set Ω)) (trimMeasureT (μ := μ) T ℱ) :=
          (hXκ.memLp.norm.integrable_sq).integrableOn
        have h_rhs_i := ((integrable_const (D.diffAnchor ^ 2)).add
          (hX_i.const_mul ((D.diffLip : ℝ) ^ 2))).const_mul 2
        have hmono : ∫ z in Ioc s t ×ˢ (Set.univ : Set Ω), ∑ a : Fin d, (Hκ a j z) ^ 2
              ∂(trimMeasureT (μ := μ) T ℱ) ≤
            ∫ z in Ioc s t ×ˢ (Set.univ : Set Ω),
              2 * (D.diffAnchor ^ 2 + (D.diffLip : ℝ) ^ 2 * ‖Xκ z.1 z.2‖ ^ 2)
              ∂(trimMeasureT (μ := μ) T ℱ) := by
          refine integral_mono_ae (integrable_finsetSum _ fun a _ ↦ hsum_i a j) h_rhs_i ?_
          filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr fun a ↦ hXκ.diff_ae a j),
            ae_restrict_of_ae h_pos_t] with z hσz hzt
          simp_rw [hσz]
          rw [← EuclideanSpace.real_norm_sq_eq]
          dsimp only [MultidimChatteringData.toRelaxedSDEData]
          rw [ite_eq_left hzt]
          have hl := (D.diff_lipschitz z.1 j).dist_le_mul (Xκ z.1 z.2) 0
          rw [dist_eq_norm, dist_eq_norm, sub_zero] at hl
          have ht := norm_add_le (D.diff z.1 (Xκ z.1 z.2) j - D.diff z.1 0 j) (D.diff z.1 0 j)
          rw [sub_add_cancel] at ht
          have hgrow : ‖D.diff z.1 (Xκ z.1 z.2) j‖ ≤
              D.diffAnchor + (D.diffLip : ℝ) * ‖Xκ z.1 z.2‖ := by
            linarith [D.diff_anchor_bound z.1 hzt j]
          nlinarith [norm_nonneg (D.diff z.1 (Xκ z.1 z.2) j),
            D.diffAnchor_nonneg, mul_nonneg D.diffLip.coe_nonneg (norm_nonneg (Xκ z.1 z.2)),
            sq_nonneg (D.diffAnchor - (D.diffLip : ℝ) * ‖Xκ z.1 z.2‖)]
        rw [integral_const_mul, integral_add (integrable_const _) (hX_i.const_mul _),
          integral_const_mul] at hmono
        have hc1 : ∫ _z in Ioc s t ×ˢ (Set.univ : Set Ω), D.diffAnchor ^ 2
            ∂(trimMeasureT (μ := μ) T ℱ) = D.diffAnchor ^ 2 * ((t : ℝ) - (s : ℝ)) := by
          have := congrArg (D.diffAnchor ^ 2 * ·) h_vol
          rw [← integral_const_mul] at this
          simpa [mul_comm] using this
        rw [hc1] at hmono
        have hxb := mul_le_mul_of_nonneg_left (hXκ_band_le s t hst htT) (sq_nonneg (D.diffLip : ℝ))
        dsimp only [C_σ]; linarith
      calc ∑ j : Fin m, ∑ a : Fin d, ∫ z in Ioc s t ×ˢ (Set.univ : Set Ω), (Hκ a j z) ^ 2
              ∂(trimMeasureT (μ := μ) T ℱ)
          ≤ ∑ _j : Fin m, C_σ * ((t : ℝ) - (s : ℝ)) := Finset.sum_le_sum fun j _ ↦ hj_bd j
        _ = (m : ℝ) * C_σ * ((t : ℝ) - (s : ℝ)) := by simp [mul_assoc]
    rw [integral_congr_ae h_ae_diff]
    have h_proc := multiItoProcess_norm_sq_sub_le hW T X₀ bκ Hκ hst htT
    have hdt : (t : ℝ) - (s : ℝ) ≤ (T : ℝ) := by
      have : (t : ℝ) ≤ (T : ℝ) := htT; linarith [NNReal.coe_nonneg s]
    have hdt_nn : 0 ≤ (t : ℝ) - (s : ℝ) :=
      sub_nonneg.mpr (by exact_mod_cast hst : (s : ℝ) ≤ (t : ℝ))
    have hC_b_nn : 0 ≤ C_b := by positivity
    have h1 : 2 * ((t : ℝ) - (s : ℝ)) *
          ∑ a : Fin d, ∫ z in Ioc s t ×ˢ (Set.univ : Set Ω), (bκ a z) ^ 2
            ∂(trimMeasureT (μ := μ) T ℱ) ≤
        2 * (T : ℝ) * C_b * ((t : ℝ) - (s : ℝ)) := by
      have ha := mul_le_mul_of_nonneg_left h_b_bd (by linarith : 0 ≤ 2 * ((t : ℝ) - (s : ℝ)))
      have hb := mul_le_mul_of_nonneg_right hdt (mul_nonneg hC_b_nn hdt_nn)
      linarith
    dsimp only [Cinc]
    linarith [h_proc, h1, h_σ_bd]
  -- Apply Banach-valued chattering lemma to `F = (D.drift, ℓ) : MultiState d × ℝ`
  let F : ℝ≥0 → MultiState d → U → MultiState d × ℝ := fun t x a ↦ (D.drift t x a, ℓ t x a)
  have hF_cont : Continuous (fun q : (ℝ≥0 × MultiState d) × U ↦ F q.1.1 q.1.2 q.2) :=
    D.drift_cont.prodMk hℓ_cont
  have hF_lip : ∀ t a, LipschitzWith (max D.driftLip Lℓ) (fun x ↦ F t x a) := fun t a ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Prod.dist_eq]
      exact max_le
        (((D.drift_lipschitz t a).dist_le_mul x y).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left D.driftLip Lℓ) dist_nonneg))
        (((hℓ_lip t a).dist_le_mul x y).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right D.driftLip Lℓ) dist_nonneg))
  have hF_bd : ∀ t ≤ T, ∀ a ∈ U_set, ‖F t 0 a‖ ≤ max D.driftAnchor Mℓ := fun t ht a ha ↦ by
    rw [Prod.norm_def]
    exact max_le
      ((D.drift_anchor_bound t ht a ha).trans (le_max_left _ _))
      (le_trans (by simpa [Real.norm_eq_abs] using hℓ_bd t ht a ha) (le_max_right _ _))
  obtain ⟨p, N, hp, hN, pts, w, hpts_mem, hw_meas, hw_nn, hw_sum, hchat_F⟩ :=
    chattering_integral_l2_bound T hUc hUne F (D.driftAnchor_nonneg.trans (le_max_left _ _))
      hF_cont hF_lip hF_bd κ hXκ.predictable hMX_nn hCinc_nn
      hXκ_mom hXκ_mem hXκ_inc hα_pos
  have hsm_t : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ z.1) :=
    fst_nnreal_stronglyPredictable ℱ
  have hsm_u : StronglyMeasurable[ℱ.predictable]
      (fun z : ℝ≥0 × Ω ↦ cyclingControl T hp pts w z.1 z.2) :=
    (cyclingAdmissibleControl T hp pts hpts_mem hw_meas hw_nn hw_sum).predictable
  have hsm_1 : StronglyMeasurable[ℱ.predictable]
      (fun z : ℝ≥0 × Ω ↦ F z.1 (Xκ z.1 z.2) (cyclingControl T hp pts w z.1 z.2)) :=
    hF_cont.comp_stronglyMeasurable ((hsm_t.prodMk hXκ.predictable).prodMk hsm_u)
  have hsm_2 : StronglyMeasurable[ℱ.predictable]
      (fun z : ℝ≥0 × Ω ↦ ∫ a, F z.1 (Xκ z.1 z.2) a ∂(κ.kernel z)) :=
    (hF_cont.comp_stronglyMeasurable
      (((hsm_t.comp_measurable measurable_fst).prodMk
        (hXκ.predictable.comp_measurable measurable_fst)).prodMk
        measurable_snd.stronglyMeasurable)).integral_kernel_prod_right'
  let MF : ℝ := max D.driftAnchor Mℓ
  let LF : ℝ := (max D.driftLip Lℓ : ℝ≥0)
  have hF_grow (s : ℝ≥0) (hs : s ≤ T) (x : MultiState d) {a : U} (ha : a ∈ U_set) :
      ‖F s x a‖ ≤ MF + LF * ‖x‖ := by
    have hl := (hF_lip s a).dist_le_mul x 0
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at hl
    have ht' := norm_add_le (F s x a - F s 0 a) (F s 0 a)
    rw [sub_add_cancel] at ht'
    linarith [hF_bd s hs a ha]
  have hF_int_k (s : ℝ≥0) (hs : s ≤ T) (ω : Ω) :
      Integrable (fun a ↦ F s (Xκ s ω) a) (κ.kernel (s, ω)) :=
    Integrable.of_bound
      (hF_cont.comp ((continuous_const.prodMk continuous_const).prodMk
        continuous_id)).aestronglyMeasurable
      (MF + LF * ‖Xκ s ω‖)
      ((κ.supported_on s ω).mono fun a ha ↦ hF_grow s hs (Xκ s ω) ha)
  have hF_avg_bd (s : ℝ≥0) (hs : s ≤ T) (ω : Ω) :
      ‖∫ a, F s (Xκ s ω) a ∂(κ.kernel (s, ω))‖ ≤ MF + LF * ‖Xκ s ω‖ :=
    calc _ ≤ ∫ a, ‖F s (Xκ s ω) a‖ ∂(κ.kernel (s, ω)) := norm_integral_le_integral_norm _
      _ ≤ ∫ _a, (MF + LF * ‖Xκ s ω‖) ∂(κ.kernel (s, ω)) :=
          integral_mono_ae (hF_int_k s hs ω).norm (integrable_const _)
            ((κ.supported_on s ω).mono fun a ha ↦ hF_grow s hs (Xκ s ω) ha)
      _ = MF + LF * ‖Xκ s ω‖ := by simp [probReal_univ]
  have hF_int_ae (t : ℝ≥0) (ht : t ≤ T) : ∀ᵐ ω ∂μ,
      IntegrableOn (fun s ↦ F s (Xκ s ω) (cyclingControl T hp pts w s ω) -
        ∫ a, F s (Xκ s ω) a ∂(κ.kernel (s, ω))) (Ioc (0 : ℝ≥0) t) timeMeasure := by
    filter_upwards [(hXκ_prod.integrable one_le_two).prod_left_ae] with ω hω
    have hfin : IsFiniteMeasure (timeMeasure.restrict (Ioc (0 : ℝ≥0) t)) :=
      ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
          exact ENNReal.ofReal_lt_top⟩
    refine ((integrable_const (2 * MF)).add ((hω.mono_measure
      (Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl)).norm.const_mul
      (2 * LF))).mono' (((hsm_1.sub hsm_2).mono ℱ.predictable_le_prod).comp_measurable
        (measurable_prodMk_right (y := ω))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h1 : ‖F s (Xκ s ω) (cyclingControl T hp pts w s ω)‖ ≤ MF + LF * ‖Xκ s ω‖ :=
      hF_grow s (hs.2.trans ht) (Xκ s ω)
        ((cyclingAdmissibleControl T hp pts hpts_mem hw_meas hw_nn hw_sum).mem_constraint s ω)
    have h2 := hF_avg_bd s (hs.2.trans ht) ω
    calc ‖F s (Xκ s ω) (cyclingControl T hp pts w s ω) - ∫ a, F s (Xκ s ω) a ∂(κ.kernel (s, ω))‖
        ≤ ‖F s (Xκ s ω) (cyclingControl T hp pts w s ω)‖ +
            ‖∫ a, F s (Xκ s ω) a ∂(κ.kernel (s, ω))‖ := norm_sub_le _ _
      _ ≤ 2 * MF + 2 * LF * ‖Xκ s ω‖ := by linarith
  have hF_proj_int (t : ℝ≥0) (ht : t ≤ T) :
      Integrable (fun ω ↦ ‖∫ s in Ioc (0 : ℝ≥0) t,
        (F s (Xκ s ω) (cyclingControl T hp pts w s ω) -
          ∫ a, F s (Xκ s ω) a ∂(κ.kernel (s, ω))) ∂timeMeasure‖ ^ 2) μ := by
    have hfin : IsFiniteMeasure (timeMeasure.restrict (Ioc (0 : ℝ≥0) t)) :=
      ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
          exact ENNReal.ofReal_lt_top⟩
    have h_band_sq : Integrable (fun z : ℝ≥0 × Ω ↦ (2 * MF + 2 * LF * ‖Xκ z.1 z.2‖) ^ 2)
        ((timeMeasure.restrict (Ioc (0 : ℝ≥0) t)).prod μ) := by
      have hXsq : Integrable (fun z : ℝ≥0 × Ω ↦ ‖Xκ z.1 z.2‖ ^ 2)
          ((timeMeasure.restrict (Ioc (0 : ℝ≥0) t)).prod μ) :=
        hXκ_prod.norm.integrable_sq.mono_measure
          (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl) le_rfl)
      exact ((integrable_const (2 * (2 * MF) ^ 2)).add
        (hXsq.const_mul (2 * (2 * LF) ^ 2))).mono'
        ((stronglyMeasurable_const.add (stronglyMeasurable_const.mul
          (hXκ.predictable.mono ℱ.predictable_le_prod).norm)).pow 2).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          dsimp only [Pi.add_apply, Function.uncurry]
          nlinarith [sq_nonneg (2 * MF - 2 * LF * ‖Xκ z.1 z.2‖)])
    have hsm_int := (StronglyMeasurable.integral_prod_left
      (f := fun s ω ↦ F s (Xκ s ω) (cyclingControl T hp pts w s ω) -
        ∫ a, F s (Xκ s ω) a ∂(κ.kernel (s, ω)))
      ((hsm_1.sub hsm_2).mono ℱ.predictable_le_prod)
      (μ := timeMeasure.restrict (Ioc (0 : ℝ≥0) t))).norm.pow 2
    refine (h_band_sq.integral_prod_right.const_mul (t : ℝ)).mono' hsm_int.aestronglyMeasurable ?_
    filter_upwards [hF_int_ae t ht, hXκ_prod.aestronglyMeasurable.prodMk_right,
      hXκ_prod.norm.integrable_sq.prod_left_ae] with ω hωi hωm hωsq
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h_lp : MemLp (fun s ↦ 2 * MF + 2 * LF * ‖Xκ s ω‖) 2
        (timeMeasure.restrict (Ioc (0 : ℝ≥0) t)) :=
      ((memLp_const (2 * MF)).add ((((memLp_two_iff_integrable_sq hωm.norm).mpr hωsq).mono_measure
        (Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl)).const_mul (2 * LF)))
    have h_nrm : ‖∫ s in Ioc (0 : ℝ≥0) t,
        (F s (Xκ s ω) (cyclingControl T hp pts w s ω) -
          ∫ a, F s (Xκ s ω) a ∂(κ.kernel (s, ω))) ∂timeMeasure‖ ≤
        ∫ s in Ioc (0 : ℝ≥0) t, (2 * MF + 2 * LF * ‖Xκ s ω‖) ∂timeMeasure := by
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hωi.norm
        (h_lp.integrable one_le_two) ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_))
      have h1 : ‖F s (Xκ s ω) (cyclingControl T hp pts w s ω)‖ ≤ MF + LF * ‖Xκ s ω‖ :=
        hF_grow s (hs.2.trans ht) (Xκ s ω)
          ((cyclingAdmissibleControl T hp pts hpts_mem hw_meas hw_nn hw_sum).mem_constraint s ω)
      have h2 := hF_avg_bd s (hs.2.trans ht) ω
      exact (norm_sub_le _ _).trans (by linarith)
    have hcs := MathFin.sq_integral_le_measureReal_mul h_lp
    change (∫ s in Ioc (0 : ℝ≥0) t, (2 * MF + 2 * LF * ‖Xκ s ω‖) ∂timeMeasure) ^ 2 ≤
      ((timeMeasure.restrict (Ioc (0 : ℝ≥0) t)) Set.univ).toReal * _ at hcs
    rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc,
      ENNReal.toReal_ofReal (by simp [t.coe_nonneg]), NNReal.coe_zero, sub_zero] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) h_nrm 2).trans hcs
  have hchat_fst_le (t : ℝ≥0) (ht : t ≤ T) : ∀ᵐ ω ∂μ,
      ‖∫ s in Ioc (0 : ℝ≥0) t,
        (D.drift s (Xκ s ω) (cyclingControl T hp pts w s ω) -
          ∫ a, D.drift s (Xκ s ω) a ∂(κ.kernel (s, ω))) ∂timeMeasure‖ ^ 2 ≤
      ‖∫ s in Ioc (0 : ℝ≥0) t,
        (F s (Xκ s ω) (cyclingControl T hp pts w s ω) -
          ∫ a, F s (Xκ s ω) a ∂(κ.kernel (s, ω))) ∂timeMeasure‖ ^ 2 := by
    filter_upwards [hF_int_ae t ht] with ω hω
    have hfst := (ContinuousLinearMap.fst ℝ (MultiState d) ℝ).integral_comp_comm hω
    have h_eq : (∫ s in Ioc (0 : ℝ≥0) t,
        (D.drift s (Xκ s ω) (cyclingControl T hp pts w s ω) -
          ∫ a, D.drift s (Xκ s ω) a ∂(κ.kernel (s, ω))) ∂timeMeasure) =
        (∫ s in Ioc (0 : ℝ≥0) t,
          (F s (Xκ s ω) (cyclingControl T hp pts w s ω) -
            ∫ a, F s (Xκ s ω) a ∂(κ.kernel (s, ω))) ∂timeMeasure).1 := by
      change _ = (ContinuousLinearMap.fst ℝ (MultiState d) ℝ) _
      rw [← hfst]; refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have h1 := (ContinuousLinearMap.fst ℝ (MultiState d) ℝ).integral_comp_comm
        (hF_int_k s (hs.2.trans ht) ω)
      change _ = _ - (ContinuousLinearMap.fst ℝ (MultiState d) ℝ) _
      rw [← h1]; rfl
    rw [h_eq]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le _) 2
  have hchat (t : ℝ≥0) (ht : t ≤ T) :
      ∫ ω, ‖∫ s in Ioc (0 : ℝ≥0) t,
        (D.drift s (Xκ s ω) (cyclingControl T hp pts w s ω) -
          ∫ a, D.drift s (Xκ s ω) a ∂(κ.kernel (s, ω))) ∂timeMeasure‖ ^ 2 ∂μ < α_c := by
    have hle : ∫ ω, ‖∫ s in Ioc (0 : ℝ≥0) t,
        (D.drift s (Xκ s ω) (cyclingControl T hp pts w s ω) -
          ∫ a, D.drift s (Xκ s ω) a ∂(κ.kernel (s, ω))) ∂timeMeasure‖ ^ 2 ∂μ ≤
      ∫ ω, ‖∫ s in Ioc (0 : ℝ≥0) t,
        (F s (Xκ s ω) (cyclingControl T hp pts w s ω) -
          ∫ a, F s (Xκ s ω) a ∂(κ.kernel (s, ω))) ∂timeMeasure‖ ^ 2 ∂μ := by
      have hsm_d : AEStronglyMeasurable (fun ω ↦ ‖∫ s in Ioc (0 : ℝ≥0) t,
          (D.drift s (Xκ s ω) (cyclingControl T hp pts w s ω) -
            ∫ a, D.drift s (Xκ s ω) a ∂(κ.kernel (s, ω))) ∂timeMeasure‖ ^ 2) μ := by
        let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        have h1 := D.drift_cont.comp_stronglyMeasurable
          ((hsm_t.prodMk hXκ.predictable).prodMk hsm_u)
        have h2 : StronglyMeasurable[ℱ.predictable]
            (fun z : ℝ≥0 × Ω ↦ ∫ a, D.drift z.1 (Xκ z.1 z.2) a ∂(κ.kernel z)) :=
          (D.drift_cont.comp_stronglyMeasurable (((hsm_t.comp_measurable measurable_fst).prodMk
            (hXκ.predictable.comp_measurable measurable_fst)).prodMk
            measurable_snd.stronglyMeasurable)).integral_kernel_prod_right'
        exact (StronglyMeasurable.integral_prod_left
          (f := fun s ω ↦ D.drift s (Xκ s ω) (cyclingControl T hp pts w s ω) -
            ∫ a, D.drift s (Xκ s ω) a ∂(κ.kernel (s, ω)))
          ((h1.sub h2).mono ℱ.predictable_le_prod)
          (μ := timeMeasure.restrict (Ioc (0 : ℝ≥0) t))).norm.pow 2 |>.aestronglyMeasurable
      exact integral_mono_ae
        ((hF_proj_int t ht).mono' hsm_d ((hchat_fst_le t ht).mono fun _ hω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω))
        (hF_proj_int t ht) (hchat_fst_le t ht)
    exact hle.trans_lt (hchat_F t ht)
  have hchat_cost :
      ∫ ω, (∫ s in Ioc (0 : ℝ≥0) T,
        (ℓ s (Xκ s ω) (cyclingControl T hp pts w s ω) -
          relaxedCost ℓ κ s ω (Xκ s ω)) ∂timeMeasure) ^ 2 ∂μ < δ := by
    have hle : ∫ ω, (∫ s in Ioc (0 : ℝ≥0) T,
        (ℓ s (Xκ s ω) (cyclingControl T hp pts w s ω) -
          relaxedCost ℓ κ s ω (Xκ s ω)) ∂timeMeasure) ^ 2 ∂μ ≤
      ∫ ω, ‖∫ s in Ioc (0 : ℝ≥0) T,
        (F s (Xκ s ω) (cyclingControl T hp pts w s ω) -
          ∫ a, F s (Xκ s ω) a ∂(κ.kernel (s, ω))) ∂timeMeasure‖ ^ 2 ∂μ := by
      have h_pt_ae : ∀ᵐ ω ∂μ,
          (∫ s in Ioc (0 : ℝ≥0) T,
            (ℓ s (Xκ s ω) (cyclingControl T hp pts w s ω) -
              relaxedCost ℓ κ s ω (Xκ s ω)) ∂timeMeasure) ^ 2 ≤
          ‖∫ s in Ioc (0 : ℝ≥0) T,
            (F s (Xκ s ω) (cyclingControl T hp pts w s ω) -
              ∫ a, F s (Xκ s ω) a ∂(κ.kernel (s, ω))) ∂timeMeasure‖ ^ 2 := by
        filter_upwards [hF_int_ae T le_rfl] with ω hω
        have hsnd := (ContinuousLinearMap.snd ℝ (MultiState d) ℝ).integral_comp_comm hω
        have h_eq : (∫ s in Ioc (0 : ℝ≥0) T,
            (ℓ s (Xκ s ω) (cyclingControl T hp pts w s ω) -
              relaxedCost ℓ κ s ω (Xκ s ω)) ∂timeMeasure) =
            (∫ s in Ioc (0 : ℝ≥0) T,
              (F s (Xκ s ω) (cyclingControl T hp pts w s ω) -
                ∫ a, F s (Xκ s ω) a ∂(κ.kernel (s, ω))) ∂timeMeasure).2 := by
          change _ = (ContinuousLinearMap.snd ℝ (MultiState d) ℝ) _
          rw [← hsnd]; refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          have h1 := (ContinuousLinearMap.snd ℝ (MultiState d) ℝ).integral_comp_comm
            (hF_int_k s hs.2 ω)
          change _ = _ - (ContinuousLinearMap.snd ℝ (MultiState d) ℝ) _
          rw [← h1]; rfl
        rw [h_eq]; rw [← sq_abs]
        let I := ∫ s in Ioc (0 : ℝ≥0) T,
          (F s (Xκ s ω) (cyclingControl T hp pts w s ω) -
            ∫ a, F s (Xκ s ω) a ∂(κ.kernel (s, ω))) ∂timeMeasure
        have hle : |I.2| ≤ ‖I‖ := by simpa [Real.norm_eq_abs] using norm_snd_le I
        exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      have hsm_c : AEStronglyMeasurable (fun ω ↦ (∫ s in Ioc (0 : ℝ≥0) T,
          (ℓ s (Xκ s ω) (cyclingControl T hp pts w s ω) -
            relaxedCost ℓ κ s ω (Xκ s ω)) ∂timeMeasure) ^ 2) μ := by
        let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        have h1 := hℓ_cont.comp_stronglyMeasurable ((hsm_t.prodMk hXκ.predictable).prodMk hsm_u)
        have h2 : StronglyMeasurable[ℱ.predictable]
            (fun z : ℝ≥0 × Ω ↦ relaxedCost ℓ κ z.1 z.2 (Xκ z.1 z.2)) :=
          (hℓ_cont.comp_stronglyMeasurable (((hsm_t.comp_measurable measurable_fst).prodMk
            (hXκ.predictable.comp_measurable measurable_fst)).prodMk
            measurable_snd.stronglyMeasurable)).integral_kernel_prod_right'
        exact (StronglyMeasurable.integral_prod_left
          (f := fun s ω ↦ ℓ s (Xκ s ω) (cyclingControl T hp pts w s ω) -
            relaxedCost ℓ κ s ω (Xκ s ω))
          ((h1.sub h2).mono ℱ.predictable_le_prod)
          (μ := timeMeasure.restrict (Ioc (0 : ℝ≥0) T))).pow 2 |>.aestronglyMeasurable
      exact integral_mono_ae
        ((hF_proj_int T le_rfl).mono' hsm_c
          (h_pt_ae.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω))
        (hF_proj_int T le_rfl) h_pt_ae
    exact hle.trans_lt ((hchat_F T le_rfl).trans_le hα_le_δ)
  let u := cyclingAdmissibleControl T hp pts hpts_mem hw_meas hw_nn hw_sum
  obtain ⟨Xu, hXu_sol, _⟩ := existsUnique_global_multi_nonautonomous_sde hW
    (D.toStrictSDEData u) hX₀ hX₀_mem
  obtain ⟨bu, Hu, hXu⟩ := hXu_sol.horizon_solution T
  refine ⟨u, Xu, hXu_sol, fun t ht ↦ ?_, hchat_cost⟩
  -- Apply `multidim_integral_gronwall_le` to `f s := 𝔼‖Xu s - Xκ s‖²`
  let f (s : ℝ≥0) : ℝ := ∫ ω, ‖Xu s ω - Xκ s ω‖ ^ 2 ∂μ
  have hXu_prod : MemLp (Function.uncurry Xu) 2 ((timeMeasureT T).prod μ) :=
    memLp_of_memLp_trim ℱ.predictable_le_prod hXu.memLp
  have hdiff_prod : MemLp (fun z : ℝ≥0 × Ω ↦ Xu z.1 z.2 - Xκ z.1 z.2) 2
      ((timeMeasureT T).prod μ) := hXu_prod.sub hXκ_prod
  have hf_band (s : ℝ≥0) (hs : s ≤ T) :
      ∫ z in Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω), ‖Xu z.1 z.2 - Xκ z.1 z.2‖ ^ 2
        ∂(trimMeasureT (μ := μ) T ℱ) = ∫ r in Ioc (0 : ℝ≥0) s, f r ∂timeMeasure := by
    have hS : MeasurableSet[ℱ.predictable] (Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω)) :=
      measurableSet_predictable_Ioc_prod 0 s MeasurableSet.univ
    have h_trim_eq : ∫ z in Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω), ‖Xu z.1 z.2 - Xκ z.1 z.2‖ ^ 2
        ∂(trimMeasureT (μ := μ) T ℱ) =
        ∫ z in Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω), ‖Xu z.1 z.2 - Xκ z.1 z.2‖ ^ 2
          ∂((timeMeasureT T).prod μ) := by
      rw [← integral_indicator (ℱ.predictable_le_prod _ hS), ← integral_indicator hS]
      exact (integral_trim ℱ.predictable_le_prod
        (((hXu.predictable.sub hXκ.predictable).norm.pow 2).indicator hS)).symm
    rw [h_trim_eq]
    have hres : ((timeMeasureT T).prod μ).restrict (Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω)) =
        (timeMeasure.restrict (Ioc (0 : ℝ≥0) s)).prod μ := by
      rw [← Measure.prod_restrict, Measure.restrict_univ,
        timeMeasureT, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Ioc_subset_Ioc_right hs)]
    rw [hres, MeasureTheory.integral_prod _ (hdiff_prod.norm.integrable_sq.mono_measure
      (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hs) le_rfl) le_rfl))]
  have h_gron (s : ℝ≥0) (hs : s ≤ T) :
      f s ≤ 3 * α_c + K_G * ∫ r in Ioc (0 : ℝ≥0) s, f r ∂timeMeasure := by
    let bκ_u : Fin d → PredictableL2 μ ℱ T := fun a ↦
      (D.toStrictSDEData u).compDrift T (hXκ.memLp.toLp (Function.uncurry Xκ)) a
    let d1 : Fin d → PredictableL2 μ ℱ T := fun a ↦ bu a - bκ_u a
    let d2 : Fin d → PredictableL2 μ ℱ T := fun a ↦ bκ_u a - bκ a
    let dH : Fin d → Fin m → PredictableL2 μ ℱ T := fun a j ↦ Hu a j - Hκ a j
    have hd1_i : Integrable (fun ω ↦ ‖multiDriftProcess T ℱ d1 s ω‖ ^ 2) μ := by
      simpa [multiDriftProcess_zero] using
        (multiDriftProcess_memLp_sub T ℱ d1 (zero_le (a := s)) hs).norm.integrable_sq
    have hd2_i : Integrable (fun ω ↦ ‖multiDriftProcess T ℱ d2 s ω‖ ^ 2) μ := by
      simpa [multiDriftProcess_zero] using
        (multiDriftProcess_memLp_sub T ℱ d2 (zero_le (a := s)) hs).norm.integrable_sq
    have hdH_i : Integrable (fun ω ↦ ‖multiItoIntegralAt hW T dH s ω‖ ^ 2) μ :=
      (multiItoIntegralAt_memLp hW T dH hs).norm.integrable_sq
    have hsplit_ae : ∀ᵐ ω ∂μ, Xu s ω - Xκ s ω =
        multiDriftProcess T ℱ d1 s ω + multiDriftProcess T ℱ d2 s ω +
          multiItoIntegralAt hW T dH s ω := by
      filter_upwards [hXu.equation, hXκ.equation,
        multiDriftProcess_sub_ae T ℱ bu bκ_u,
        multiDriftProcess_sub_ae T ℱ bκ_u bκ,
        multiItoIntegralAt_sub_ae hW T Hu Hκ] with ω hu hk hs1 hs2 hsH
      rw [hu s hs, hk s hs]
      have hsub_d : multiDriftProcess T ℱ bu s ω - multiDriftProcess T ℱ bκ s ω =
          multiDriftProcess T ℱ d1 s ω + multiDriftProcess T ℱ d2 s ω := by
        change _ = multiDriftProcess T ℱ (bu - bκ_u) s ω + multiDriftProcess T ℱ (bκ_u - bκ) s ω
        rw [← hs1 s hs, ← hs2 s hs]; abel
      have hsub_H : multiItoIntegralAt hW T Hu s ω - multiItoIntegralAt hW T Hκ s ω =
          multiItoIntegralAt hW T dH s ω := hsH s hs
      simp only [multiItoProcess]
      rw [← hsub_H, ← hsub_d]; abel
    have hfs_i : Integrable (fun ω ↦ ‖Xu s ω - Xκ s ω‖ ^ 2) μ :=
      ((multiItoProcess_memLp hW T hX₀_mem bu Hu hs).sub
        (multiItoProcess_memLp hW T hX₀_mem bκ Hκ hs)).norm.integrable_sq.congr
        (hXu.equation.and hXκ.equation |>.mono fun ω ⟨hu, hk⟩ ↦ by
          change ‖multiItoProcess hW T X₀ bu Hu s ω - multiItoProcess hW T X₀ bκ Hκ s ω‖ ^ 2 =
            ‖Xu s ω - Xκ s ω‖ ^ 2
          rw [hu s hs, hk s hs])
    have h3 : f s ≤ 3 * ∫ ω, ‖multiDriftProcess T ℱ d1 s ω‖ ^ 2 ∂μ +
        3 * ∫ ω, ‖multiDriftProcess T ℱ d2 s ω‖ ^ 2 ∂μ +
        3 * ∫ ω, ‖multiItoIntegralAt hW T dH s ω‖ ^ 2 ∂μ := by
      have hsum_i := ((hd1_i.const_mul 3).add (hd2_i.const_mul 3)).add (hdH_i.const_mul 3)
      have hmono := integral_mono_ae hfs_i hsum_i (hsplit_ae.mono fun ω hω ↦ by
        change ‖Xu s ω - Xκ s ω‖ ^ 2 ≤
          3 * ‖multiDriftProcess T ℱ d1 s ω‖ ^ 2 +
            3 * ‖multiDriftProcess T ℱ d2 s ω‖ ^ 2 +
            3 * ‖multiItoIntegralAt hW T dH s ω‖ ^ 2
        rw [hω]
        have htri : ‖multiDriftProcess T ℱ d1 s ω + multiDriftProcess T ℱ d2 s ω +
            multiItoIntegralAt hW T dH s ω‖ ≤ ‖multiDriftProcess T ℱ d1 s ω‖ +
              ‖multiDriftProcess T ℱ d2 s ω‖ + ‖multiItoIntegralAt hW T dH s ω‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (by
          nlinarith [sq_nonneg (‖multiDriftProcess T ℱ d1 s ω‖ - ‖multiDriftProcess T ℱ d2 s ω‖),
            sq_nonneg (‖multiDriftProcess T ℱ d1 s ω‖ - ‖multiItoIntegralAt hW T dH s ω‖),
            sq_nonneg (‖multiDriftProcess T ℱ d2 s ω‖ - ‖multiItoIntegralAt hW T dH s ω‖)]))
      dsimp only [Pi.add_apply] at hmono
      rw [integral_add (f := fun x ↦ 3 * ‖multiDriftProcess T ℱ d1 s x‖ ^ 2 +
            3 * ‖multiDriftProcess T ℱ d2 s x‖ ^ 2)
          ((hd1_i.const_mul 3).add (hd2_i.const_mul 3)) (hdH_i.const_mul 3),
        integral_add (hd1_i.const_mul 3) (hd2_i.const_mul 3),
        integral_const_mul, integral_const_mul, integral_const_mul] at hmono
      exact hmono
    have h_pos_t : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), z.1 ≤ T := by
      rw [ae_iff]
      have hS : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | z.1 ≤ T}ᶜ :=
        ((fst_nnreal_stronglyPredictable ℱ).measurable (measurableSet_Iic (a := T))).compl
      change (((timeMeasureT T).prod μ).trim ℱ.predictable_le_prod)
        {z : ℝ≥0 × Ω | z.1 ≤ T}ᶜ = 0
      rw [trim_measurableSet_eq ℱ.predictable_le_prod hS,
        show {z : ℝ≥0 × Ω | z.1 ≤ T}ᶜ = (Iic T)ᶜ ×ˢ Set.univ by ext z; simp [Set.mem_prod],
        Measure.prod_prod, timeMeasureT, Measure.restrict_apply measurableSet_Iic.compl,
        show (Iic T)ᶜ ∩ Ioc 0 T = ∅ by
          ext r; simp only [Set.mem_inter_iff, Set.mem_compl_iff,
            Set.mem_Iic, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false, not_and]
          exact fun h _ ↦ h,
        measure_empty, zero_mul]
    have hterm1 : ∫ ω, ‖multiDriftProcess T ℱ d1 s ω‖ ^ 2 ∂μ ≤
        (T : ℝ) * (D.driftLip : ℝ) ^ 2 * ∫ r in Ioc (0 : ℝ≥0) s, f r ∂timeMeasure := by
      have h0 := multiDriftProcess_norm_sq_sub_le T ℱ d1 (zero_le (a := s)) hs
      simp only [multiDriftProcess_zero, sub_zero, NNReal.coe_zero] at h0
      have hsum_i (a : Fin d) : IntegrableOn (fun z ↦ (d1 a z) ^ 2)
          (Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω)) (trimMeasureT (μ := μ) T ℱ) :=
        ((Lp.memLp (d1 a)).norm.integrable_sq.congr (ae_of_all _ fun _ ↦ by
          simp [Real.norm_eq_abs])).integrableOn
      have hbd : ∑ a : Fin d, ∫ z in Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω), (d1 a z) ^ 2
            ∂(trimMeasureT (μ := μ) T ℱ) ≤
          (D.driftLip : ℝ) ^ 2 * ∫ r in Ioc (0 : ℝ≥0) s, f r ∂timeMeasure := by
        rw [← hf_band s hs, ← integral_const_mul, ← integral_finsetSum _ fun a _ ↦ hsum_i a]
        refine integral_mono_ae (integrable_finsetSum _ fun a _ ↦ hsum_i a)
          (((hXu.memLp.sub hXκ.memLp).norm.integrable_sq.const_mul _).integrableOn) ?_
        filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr fun a ↦ Lp.coeFn_sub (bu a) (bκ_u a)),
          ae_restrict_of_ae (ae_all_iff.mpr hXu.drift_ae),
          ae_restrict_of_ae (ae_all_iff.mpr fun a ↦
            ((D.toStrictSDEData (μ := μ) u).compDrift_memLp T
              (hXκ.memLp.toLp (Function.uncurry Xκ)) a).coeFn_toLp),
          ae_restrict_of_ae hXκ.memLp.coeFn_toLp,
          ae_restrict_of_ae h_pos_t] with z hsub hbu hbk hXk hzt
        have heq_a (a : Fin d) : d1 a z =
            ((D.toStrictSDEData (μ := μ) u).drift z.1 z.2 (Xu z.1 z.2) -
              (D.toStrictSDEData (μ := μ) u).drift z.1 z.2 (Xκ z.1 z.2)) a := by
          rw [hsub a, Pi.sub_apply, hbu a]; dsimp only [bκ_u, NonautonomousMultiSDEData.compDrift]
          rw [hbk a, hXk]; rfl
        simp_rw [heq_a]
        rw [← EuclideanSpace.real_norm_sq_eq]
        have hl := ((D.toStrictSDEData (μ := μ) u).drift_lipschitz z.1 z.2).dist_le_mul
          (Xu z.1 z.2) (Xκ z.1 z.2)
        rw [dist_eq_norm, dist_eq_norm] at hl
        exact (sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact hl)).trans
          (le_of_eq (mul_pow _ _ 2))
      calc ∫ ω, ‖multiDriftProcess T ℱ d1 s ω‖ ^ 2 ∂μ
          ≤ (s : ℝ) * ∑ a : Fin d, ∫ z in Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω), (d1 a z) ^ 2
              ∂(trimMeasureT (μ := μ) T ℱ) := h0
        _ ≤ (T : ℝ) * ((D.driftLip : ℝ) ^ 2 * ∫ r in Ioc (0 : ℝ≥0) s, f r ∂timeMeasure) :=
            mul_le_mul (by exact_mod_cast hs) hbd
              (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) T.coe_nonneg
        _ = (T : ℝ) * (D.driftLip : ℝ) ^ 2 * ∫ r in Ioc (0 : ℝ≥0) s, f r ∂timeMeasure := by ring
    have hterm2 : ∫ ω, ‖multiDriftProcess T ℱ d2 s ω‖ ^ 2 ∂μ ≤ α_c := by
      have h_eq_d2 : (fun ω ↦ ‖multiDriftProcess T ℱ d2 s ω‖ ^ 2) =ᵐ[μ] fun ω ↦
          ‖∫ r in Ioc (0 : ℝ≥0) s,
            (D.drift r (Xκ r ω) (cyclingControl T hp pts w r ω) -
              ∫ a, D.drift r (Xκ r ω) a ∂(κ.kernel (r, ω))) ∂timeMeasure‖ ^ 2 := by
        have h_ae_coord : ∀ᵐ ω ∂μ, ∀ a : Fin d,
            scalarDriftMod T ℱ (d2 a) s ω =
              ∫ r in Ioc (0 : ℝ≥0) s, d2 a (r, ω) ∂timeMeasure :=
          ae_all_iff.mpr fun a ↦ (scalarDriftMod_eq_setIntegral_all T ℱ (d2 a)).mono
            fun ω hω ↦ hω s hs
        have h_ae_drift (a : Fin d) : ∀ᵐ ω ∂μ, ∀ᵐ r ∂(timeMeasure.restrict (Ioc (0 : ℝ≥0) s)),
            d2 a (r, ω) =
              (D.drift r (Xκ r ω) (cyclingControl T hp pts w r ω) -
                ∫ q, D.drift r (Xκ r ω) q ∂(κ.kernel (r, ω))) a := by
          have ha_trim : ⇑(d2 a) =ᵐ[trimMeasureT (μ := μ) T ℱ] fun z ↦
              (D.drift z.1 (Xκ z.1 z.2) (cyclingControl T hp pts w z.1 z.2) -
                ∫ q, D.drift z.1 (Xκ z.1 z.2) q ∂(κ.kernel z)) a := by
            filter_upwards [Lp.coeFn_sub (bκ_u a) (bκ a),
              (D.toStrictSDEData u).compDrift_memLp T (hXκ.memLp.toLp (Function.uncurry Xκ)) a
                |>.coeFn_toLp,
              hXκ.drift_ae a, hXκ.memLp.coeFn_toLp, h_pos_t] with z hsub hbk hdk hXk hzt
            rw [hsub, Pi.sub_apply]
            dsimp only [bκ_u, NonautonomousMultiSDEData.compDrift]
            rw [hbk, hdk, hXk]
            simp only [MultidimChatteringData.toStrictSDEData,
              MultidimChatteringData.toRelaxedSDEData, ite_eq_left hzt,
              relaxedDrift, diracRelaxedControl, Kernel.deterministic_apply, integral_dirac]
            rfl
          have h_sm_d2 : Measurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦
              d2 a z - (D.drift z.1 (Xκ z.1 z.2) (cyclingControl T hp pts w z.1 z.2) -
                ∫ q, D.drift z.1 (Xκ z.1 z.2) q ∂(κ.kernel z)) a) := by
            let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
            have h1 := Lp.stronglyMeasurable (d2 a)
            have hsm_t : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ z.1) :=
              fst_nnreal_stronglyPredictable ℱ
            have h2 : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
                D.drift z.1 (Xκ z.1 z.2) (cyclingControl T hp pts w z.1 z.2)) :=
              D.drift_cont.comp_stronglyMeasurable
                ((hsm_t.prodMk hXκ.predictable).prodMk
                  ((cyclingAdmissibleControl T hp pts hpts_mem hw_meas hw_nn hw_sum).predictable))
            have h3 : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
                ∫ q, D.drift z.1 (Xκ z.1 z.2) q ∂(κ.kernel z)) :=
              (D.drift_cont.comp_stronglyMeasurable
                (((hsm_t.comp_measurable measurable_fst).prodMk
                  (hXκ.predictable.comp_measurable measurable_fst)).prodMk
                  measurable_snd.stronglyMeasurable)).integral_kernel_prod_right'
            exact (h1.sub (((EuclideanSpace.proj a).continuous.comp_stronglyMeasurable
              (h2.sub h3)))).measurable
          have h_prod_ae : ⇑(d2 a) =ᵐ[(timeMeasureT T).prod μ] fun z ↦
              (D.drift z.1 (Xκ z.1 z.2) (cyclingControl T hp pts w z.1 z.2) -
                ∫ q, D.drift z.1 (Xκ z.1 z.2) q ∂(κ.kernel z)) a := by
            rw [Filter.EventuallyEq, ae_iff]
            have hm_bad : MeasurableSet[ℱ.predictable]
                {z : ℝ≥0 × Ω | ¬ d2 a z =
                  (D.drift z.1 (Xκ z.1 z.2) (cyclingControl T hp pts w z.1 z.2) -
                    ∫ q, D.drift z.1 (Xκ z.1 z.2) q ∂(κ.kernel z)) a} := by
              convert h_sm_d2 (measurableSet_singleton 0).compl using 1
              ext z; simp [sub_eq_zero]
            have := ae_iff.mp ha_trim
            have hteq : trimMeasureT (μ := μ) T ℱ
                {z : ℝ≥0 × Ω | d2 a z ≠
                  (D.drift z.1 (Xκ z.1 z.2) (cyclingControl T hp pts w z.1 z.2) -
                    ∫ q, D.drift z.1 (Xκ z.1 z.2) q ∂(κ.kernel z)) a} =
                ((timeMeasureT T).prod μ)
                  {z : ℝ≥0 × Ω | d2 a z ≠
                    (D.drift z.1 (Xκ z.1 z.2) (cyclingControl T hp pts w z.1 z.2) -
                      ∫ q, D.drift z.1 (Xκ z.1 z.2) q ∂(κ.kernel z)) a} :=
              trim_measurableSet_eq ℱ.predictable_le_prod hm_bad
            exact hteq.symm.trans this
          have h_res_ae : ∀ᵐ z ∂((timeMeasure.restrict (Ioc (0 : ℝ≥0) s)).prod μ),
              d2 a z = (D.drift z.1 (Xκ z.1 z.2) (cyclingControl T hp pts w z.1 z.2) -
                ∫ q, D.drift z.1 (Xκ z.1 z.2) q ∂(κ.kernel z)) a :=
            ae_mono (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hs) le_rfl)
              le_rfl) h_prod_ae
          exact Measure.ae_ae_of_ae_prod
            (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h_res_ae)
        have h_ae_d2_int : ∀ᵐ ω ∂μ, ∀ a : Fin d,
            IntegrableOn (fun r ↦ d2 a (r, ω)) (Ioc (0 : ℝ≥0) s) timeMeasure :=
          ae_all_iff.mpr fun a ↦
            (((memLp_prod_of_lp T ℱ (d2 a)).integrable one_le_two).prod_left_ae).mono fun ω hω ↦
              hω.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hs) le_rfl)
        filter_upwards [h_ae_coord, ae_all_iff.mpr h_ae_drift, h_ae_d2_int] with ω hc hd hi_d2
        congr 2; ext a
        rw [multiDriftProcess, PiLp.toLp_apply, hc a]
        have h_eval : (∫ r in Ioc (0 : ℝ≥0) s,
            (D.drift r (Xκ r ω) (cyclingControl T hp pts w r ω) -
              ∫ q, D.drift r (Xκ r ω) q ∂(κ.kernel (r, ω))) ∂timeMeasure) a =
            ∫ r in Ioc (0 : ℝ≥0) s,
              (D.drift r (Xκ r ω) (cyclingControl T hp pts w r ω) -
                ∫ q, D.drift r (Xκ r ω) q ∂(κ.kernel (r, ω))) a ∂timeMeasure := by
          let L : MultiState d →L[ℝ] ℝ := EuclideanSpace.proj a
          have hi : IntegrableOn (fun r ↦
              D.drift r (Xκ r ω) (cyclingControl T hp pts w r ω) -
                ∫ q, D.drift r (Xκ r ω) q ∂(κ.kernel (r, ω))) (Ioc (0 : ℝ≥0) s) timeMeasure := by
            have hsm_r : AEStronglyMeasurable (fun r ↦
                D.drift r (Xκ r ω) (cyclingControl T hp pts w r ω) -
                  ∫ q, D.drift r (Xκ r ω) q ∂(κ.kernel (r, ω)))
                (timeMeasure.restrict (Ioc (0 : ℝ≥0) s)) := by
              have hsm_t : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ z.1) :=
                fst_nnreal_stronglyPredictable ℱ
              have h2 : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦
                  D.drift z.1 (Xκ z.1 z.2) (cyclingControl T hp pts w z.1 z.2)) :=
                D.drift_cont.comp_stronglyMeasurable
                  ((hsm_t.prodMk hXκ.predictable).prodMk
                    (cyclingAdmissibleControl T hp pts hpts_mem hw_meas hw_nn
                      hw_sum).predictable)
              have h3 : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦
                  ∫ q, D.drift z.1 (Xκ z.1 z.2) q ∂(κ.kernel z)) :=
                let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
                (D.drift_cont.comp_stronglyMeasurable
                  (((hsm_t.comp_measurable measurable_fst).prodMk
                    (hXκ.predictable.comp_measurable measurable_fst)).prodMk
                    measurable_snd.stronglyMeasurable)).integral_kernel_prod_right'
              exact (((h2.sub h3).mono ℱ.predictable_le_prod).comp_measurable
                (measurable_prodMk_right (y := ω))).aestronglyMeasurable
            refine (integrable_finsetSum Finset.univ fun c _ ↦ (hi_d2 c).norm).mono' hsm_r ?_
            filter_upwards [ae_all_iff.mpr hd] with r hr
            let v : MultiState d :=
              D.drift r (Xκ r ω) (cyclingControl T hp pts w r ω) -
                ∫ q, D.drift r (Xκ r ω) q ∂(κ.kernel (r, ω))
            change ‖v‖ ≤ ∑ c : Fin d, ‖d2 c (r, ω)‖
            calc ‖v‖ ≤ ∑ c : Fin d, |v c| := by
                  have hsq := EuclideanSpace.real_norm_sq_eq v
                  have hsum_nn : 0 ≤ ∑ c : Fin d, |v c| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
                  have hle : ∑ c : Fin d, (v c) ^ 2 ≤ (∑ c : Fin d, |v c|) ^ 2 := by
                    calc ∑ c : Fin d, (v c) ^ 2
                        = ∑ c : Fin d, |v c| ^ 2 := Finset.sum_congr rfl fun c _ ↦ (sq_abs _).symm
                      _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
                  nlinarith [norm_nonneg v]
              _ = ∑ c : Fin d, ‖d2 c (r, ω)‖ :=
                  Finset.sum_congr rfl fun c _ ↦ by
                    change |v c| = ‖d2 c (r, ω)‖; rw [← hr c, Real.norm_eq_abs]
          exact (L.integral_comp_comm hi).symm
        rw [h_eval]
        exact integral_congr_ae (hd a)
      rw [integral_congr_ae h_eq_d2]
      exact (hchat s hs).le
    have hterm3 : ∫ ω, ‖multiItoIntegralAt hW T dH s ω‖ ^ 2 ∂μ ≤
        (m : ℝ) * (D.diffLip : ℝ) ^ 2 * ∫ r in Ioc (0 : ℝ≥0) s, f r ∂timeMeasure := by
      have h0 := multiItoIntegralAt_norm_sq_sub_eq hW T dH (zero_le (a := s)) hs
      simp only [multiItoIntegralAt_zero, sub_zero] at h0
      rw [h0, Finset.sum_comm]
      have hj_bd (j : Fin m) :
          ∑ a : Fin d, ∫ z in Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω), (dH a j z) ^ 2
            ∂(trimMeasureT (μ := μ) T ℱ) ≤
          (D.diffLip : ℝ) ^ 2 * ∫ r in Ioc (0 : ℝ≥0) s, f r ∂timeMeasure := by
        have hsum_i (a : Fin d) : IntegrableOn (fun z ↦ (dH a j z) ^ 2)
            (Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω)) (trimMeasureT (μ := μ) T ℱ) :=
          ((Lp.memLp (dH a j)).norm.integrable_sq.congr (ae_of_all _ fun _ ↦ by
            simp [Real.norm_eq_abs])).integrableOn
        rw [← hf_band s hs, ← integral_const_mul, ← integral_finsetSum _ fun a _ ↦ hsum_i a]
        have h_diff_int : IntegrableOn (fun z : ℝ≥0 × Ω ↦ (D.diffLip : ℝ) ^ 2 *
            ‖Xu z.1 z.2 - Xκ z.1 z.2‖ ^ 2)
            (Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω)) (trimMeasureT (μ := μ) T ℱ) :=
          ((hXu.memLp.sub hXκ.memLp).norm.integrable_sq.const_mul _).integrableOn
        refine integral_mono_ae (integrable_finsetSum _ fun a _ ↦ hsum_i a) h_diff_int ?_
        have hsub_all : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ),
            ∀ a : Fin d, dH a j z = Hu a j z - Hκ a j z :=
          ae_all_iff.mpr fun a ↦ Lp.coeFn_sub (Hu a j) (Hκ a j)
        have hhu_all : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ),
            ∀ a : Fin d,
              Hu a j z = ((D.toStrictSDEData (μ := μ) u).diff z.1 z.2 (Xu z.1 z.2) j) a :=
          ae_all_iff.mpr fun a ↦ hXu.diff_ae a j
        have hhk_all : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ),
            ∀ a : Fin d,
              Hκ a j z = ((D.toStrictSDEData (μ := μ) u).diff z.1 z.2 (Xκ z.1 z.2) j) a :=
          ae_all_iff.mpr fun a ↦ hXκ.diff_ae a j
        filter_upwards [ae_restrict_of_ae hsub_all, ae_restrict_of_ae hhu_all,
          ae_restrict_of_ae hhk_all, ae_restrict_of_ae h_pos_t] with z hsub hhu hhk _
        have heq_a (a : Fin d) : dH a j z =
            ((D.toStrictSDEData (μ := μ) u).diff z.1 z.2 (Xu z.1 z.2) j -
              (D.toStrictSDEData (μ := μ) u).diff z.1 z.2 (Xκ z.1 z.2) j) a := by
          rw [hsub a, hhu a, hhk a]; rfl
        simp_rw [heq_a]
        rw [← EuclideanSpace.real_norm_sq_eq]
        have hl := ((D.toStrictSDEData (μ := μ) u).diff_lipschitz z.1 z.2 j).dist_le_mul
          (Xu z.1 z.2) (Xκ z.1 z.2)
        rw [dist_eq_norm, dist_eq_norm] at hl
        exact (sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact hl)).trans
          (le_of_eq (mul_pow _ _ 2))
      calc ∑ j : Fin m, ∑ a : Fin d, ∫ z in Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω), (dH a j z) ^ 2
              ∂(trimMeasureT (μ := μ) T ℱ)
          ≤ ∑ _j : Fin m, (D.diffLip : ℝ) ^ 2 * ∫ r in Ioc (0 : ℝ≥0) s, f r ∂timeMeasure :=
            Finset.sum_le_sum fun j _ ↦ hj_bd j
        _ = (m : ℝ) * (D.diffLip : ℝ) ^ 2 * ∫ r in Ioc (0 : ℝ≥0) s, f r ∂timeMeasure := by
            simp [mul_assoc]
    dsimp only [K_G]; linarith [h3, hterm1, hterm2, hterm3]
  let MXu : ℝ := (3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) +
    6 * ((T : ℝ) * ∫ z, ‖(D.toStrictSDEData (μ := μ) u).drift z.1 z.2 0‖ ^ 2
            ∂(trimMeasureT (μ := μ) T ℱ) +
      ∑ j : Fin m, ∫ z, ‖(D.toStrictSDEData (μ := μ) u).diff z.1 z.2 0 j‖ ^ 2
            ∂(trimMeasureT (μ := μ) T ℱ))) *
    Real.exp (6 * ((T : ℝ) * (D.driftLip : ℝ) ^ 2 + (m : ℝ) * (D.diffLip : ℝ) ^ 2) * (T : ℝ))
  have hMXu_nn : 0 ≤ MXu :=
    mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
      (mul_nonneg (by norm_num) (add_nonneg
        (mul_nonneg (NNReal.coe_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)))) (Real.exp_pos _).le
  have hf_meas : AEStronglyMeasurable f (timeMeasureT T) :=
    (hdiff_prod.norm.integrable_sq).integral_prod_left.aestronglyMeasurable
  have h_bound := multidim_integral_gronwall_le (B := 2 * (MXu + MX))
    (by positivity) hKG_nn (by positivity)
    (fun s _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun s hs ↦ by
      have hXu_m : ∫ ω, ‖Xu s ω‖ ^ 2 ∂μ ≤ MXu := by
        have hm := multi_sde_l2_moment_bound hW T (D.toStrictSDEData u) hX₀ hX₀_mem hXu s hs
        refine hm.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ?_)
        · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (by positivity)
        · exact add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
            (mul_nonneg (by norm_num) (add_nonneg
              (mul_nonneg (NNReal.coe_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
              (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)))
      have hi_u : Integrable (fun ω ↦ ‖Xu s ω‖ ^ 2) μ :=
        (multiItoProcess_memLp hW T hX₀_mem bu Hu hs).norm.integrable_sq.congr
          (hXu.equation.mono fun ω hω ↦ congrArg (fun v ↦ ‖v‖ ^ 2) (hω s hs).symm)
      have hi_k : Integrable (fun ω ↦ ‖Xκ s ω‖ ^ 2) μ :=
        (multiItoProcess_memLp hW T hX₀_mem bκ Hκ hs).norm.integrable_sq.congr
          (hXκ.equation.mono fun ω hω ↦ congrArg (fun v ↦ ‖v‖ ^ 2) (hω s hs).symm)
      have hi_d : Integrable (fun ω ↦ ‖Xu s ω - Xκ s ω‖ ^ 2) μ :=
        ((multiItoProcess_memLp hW T hX₀_mem bu Hu hs).sub
          (multiItoProcess_memLp hW T hX₀_mem bκ Hκ hs)).norm.integrable_sq.congr
          ((hXu.equation.and hXκ.equation).mono fun ω ⟨hu, hk⟩ ↦
            congrArg (fun v ↦ ‖v‖ ^ 2) (congrArg₂ (· - ·) (hu s hs).symm (hk s hs).symm))
      calc f s ≤ ∫ ω, (2 * ‖Xu s ω‖ ^ 2 + 2 * ‖Xκ s ω‖ ^ 2) ∂μ :=
            integral_mono hi_d ((hi_u.const_mul 2).add (hi_k.const_mul 2)) fun ω ↦ by
              have htri := norm_sub_le (Xu s ω) (Xκ s ω)
              nlinarith [norm_nonneg (Xu s ω - Xκ s ω), norm_nonneg (Xu s ω), norm_nonneg (Xκ s ω),
                sq_nonneg (‖Xu s ω‖ - ‖Xκ s ω‖)]
        _ = 2 * ∫ ω, ‖Xu s ω‖ ^ 2 ∂μ + 2 * ∫ ω, ‖Xκ s ω‖ ^ 2 ∂μ := by
            rw [integral_add (hi_u.const_mul 2) (hi_k.const_mul 2),
              integral_const_mul, integral_const_mul]
        _ ≤ 2 * (MXu + MX) := by linarith [hXκ_mom s hs, hXu_m])
    hf_meas h_gron t ht
  have h_final : 3 * α_c * Real.exp (K_G * (t : ℝ)) < ε := by
    have h_exp_le : Real.exp (K_G * (t : ℝ)) ≤ Real.exp (K_G * (T : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) hKG_nn)
    have h_pos_e : 0 < Real.exp (K_G * (T : ℝ)) := Real.exp_pos _
    calc 3 * α_c * Real.exp (K_G * (t : ℝ))
        ≤ 3 * (ε / (6 * Real.exp (K_G * (T : ℝ)))) * Real.exp (K_G * (T : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hα_le_ε (by norm_num)) h_exp_le
            (Real.exp_pos _).le (by positivity)
      _ = ε / 2 := by field_simp [h_pos_e.ne']; ring
      _ < ε := by linarith
  exact h_bound.trans_lt h_final

/-- **Multidimensional nonlinear SDE strong `L²` chattering approximation (`16.07`):**
For any `(d, m)` orthogonal filtered Brownian system `(W, ℱ, μ)`, any compact nonempty control set
`U_set ⊆ U`, any drift-controlled nonlinear SDE `D : MultidimChatteringData T d m U U_set`, any
`ℱ₀`-measurable `L²` initial state `X₀`, any relaxed control `κ`, and any `ε > 0`, there exists a
piecewise-constant predictable strict control `u` (taking values in a finite subset of `U_set`)
such that the corresponding strict and relaxed strong solutions `X^u`, `X^κ` satisfy
`∀ t ≤ T, 𝔼‖X^u_t - X^κ_t‖² < ε`.

Adapted from [yongzhou1999]: differs from Chapter 2/4 compact-control relaxed control compactness
by proving explicit strong `L²` approximation on the same probability space via predictable cycling
controls and shifted cell averages for arbitrary `(d, m)` nonlinear drift-controlled SDEs. -/
@[main_result, cite yongzhou1999 "Chattering lemma / relaxed stochastic controls"
  (relation := adapted)]
theorem multidim_nonlinear_sde_chattering_l2 {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    {T : ℝ≥0} {U_set : Set U} (hUc : IsCompact U_set) (hUne : U_set.Nonempty)
    (D : MultidimChatteringData T d m U U_set)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    (κ : MultidimRelaxedControl ℱ U U_set)
    {Xκ : ℝ≥0 → Ω → MultiState d}
    (hXκ_sol : IsGlobalMultiSDESolution hW (D.toRelaxedSDEData κ) X₀ Xκ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : AdmissibleControl ℱ U (fun _ _ ↦ U_set))
      (Xu : ℝ≥0 → Ω → MultiState d),
      IsGlobalMultiSDESolution hW (D.toStrictSDEData u) X₀ Xu ∧
      (∀ t ≤ T, ∫ ω, ‖Xu t ω - Xκ t ω‖ ^ 2 ∂μ < ε) := by
  obtain ⟨u, Xu, hXu, hbd, _⟩ := multidim_chattering_with_cost hW hUc hUne D
    (fun _ _ _ ↦ (0 : ℝ)) (Lℓ := 0) (Mℓ := 0) le_rfl continuous_const
    (fun _ _ ↦ LipschitzWith.const 0) (fun _ _ _ _ ↦ by simp)
    hX₀ hX₀_mem κ hXκ_sol hε one_pos
  exact ⟨u, Xu, hXu, hbd⟩

/-- Bolza cost functional evaluated on a relaxed control `κ` and its strong solution `X`. -/
def multidimRelaxedBolzaCost {T : ℝ≥0} {U_set : Set U}
    (ℓ : ℝ≥0 → MultiState d → U → ℝ) (g : MultiState d → ℝ)
    (κ : MultidimRelaxedControl ℱ U U_set) (X : ℝ≥0 → Ω → MultiState d) : ℝ :=
  (∫ ω, ∫ s in Ioc (0 : ℝ≥0) T, relaxedCost ℓ κ s ω (X s ω) ∂timeMeasure ∂μ) +
    ∫ ω, g (X T ω) ∂μ

/-- Bolza cost functional evaluated on a strict admissible control `u` and its strong solution `X`.
-/
def multidimStrictBolzaCost {T : ℝ≥0} {U_set : Set U}
    (ℓ : ℝ≥0 → MultiState d → U → ℝ) (g : MultiState d → ℝ)
    (u : AdmissibleControl ℱ U (fun _ _ ↦ U_set)) (X : ℝ≥0 → Ω → MultiState d) : ℝ :=
  (∫ ω, ∫ s in Ioc (0 : ℝ≥0) T, ℓ s (X s ω) (u.control s ω) ∂timeMeasure ∂μ) +
    ∫ ω, g (X T ω) ∂μ

/-- **Zero relaxation gap for multidimensional nonlinear drift-controlled SDEs (`16.07`):**
for any compact nonempty control set `U_set ⊆ U`, any drift-controlled nonlinear SDE `D`, any
continuous running cost `ℓ` (uniformly Lipschitz in `x`, bounded on `[0, T] × {0} × U_set`), and
any Lipschitz terminal cost `g`, every relaxed control's Bolza cost can be matched to arbitrary
precision `ε > 0` by a piecewise-constant predictable strict control `u` (and conversely every
strict control embeds identically as `diracRelaxedControl u`).

Adapted from [yongzhou1999]: differs from weak-law relaxed optimality by proving zero relaxation
gap directly on a single fixed filtered probability space via the product-valued Banach chattering
lemma applied to `(D.drift, ℓ) : MultiState d × ℝ`. -/
@[main_result, cite yongzhou1999 "Zero relaxation gap for Bolza stochastic optimal control"
  (relation := adapted)]
theorem multidim_relaxed_value_eq_strict_inf {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    {T : ℝ≥0} {U_set : Set U} (hUc : IsCompact U_set) (hUne : U_set.Nonempty)
    (D : MultidimChatteringData T d m U U_set)
    (ℓ : ℝ≥0 → MultiState d → U → ℝ) (g : MultiState d → ℝ) {Lℓ Lg : ℝ≥0} {Mℓ : ℝ}
    (hMℓ : 0 ≤ Mℓ)
    (hℓ_cont : Continuous (fun q : (ℝ≥0 × MultiState d) × U ↦ ℓ q.1.1 q.1.2 q.2))
    (hℓ_lip : ∀ t a, LipschitzWith Lℓ (fun x ↦ ℓ t x a))
    (hℓ_bd : ∀ t ≤ T, ∀ a ∈ U_set, |ℓ t 0 a| ≤ Mℓ)
    (hg_lip : LipschitzWith Lg g)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ) :
    (∀ (u : AdmissibleControl ℱ U (fun _ _ ↦ U_set)) (Xu : ℝ≥0 → Ω → MultiState d),
      IsGlobalMultiSDESolution hW (D.toStrictSDEData u) X₀ Xu →
      IsGlobalMultiSDESolution hW (D.toRelaxedSDEData (diracRelaxedControl u)) X₀ Xu ∧
      multidimRelaxedBolzaCost (μ := μ) (T := T) ℓ g (diracRelaxedControl u) Xu =
        multidimStrictBolzaCost (μ := μ) (T := T) ℓ g u Xu) ∧
    (∀ (κ : MultidimRelaxedControl ℱ U U_set) (Xκ : ℝ≥0 → Ω → MultiState d),
      IsGlobalMultiSDESolution hW (D.toRelaxedSDEData κ) X₀ Xκ →
      ∀ {ε : ℝ}, 0 < ε →
      ∃ (u : AdmissibleControl ℱ U (fun _ _ ↦ U_set)) (Xu : ℝ≥0 → Ω → MultiState d),
        IsGlobalMultiSDESolution hW (D.toStrictSDEData u) X₀ Xu ∧
        |multidimStrictBolzaCost (μ := μ) (T := T) ℓ g u Xu -
          multidimRelaxedBolzaCost (μ := μ) (T := T) ℓ g κ Xκ| < ε) := by
  constructor
  · intro u Xu hXu; refine ⟨hXu, by simp only [multidimRelaxedBolzaCost, multidimStrictBolzaCost,
      relaxedCost_diracRelaxedControl]⟩
  · intro κ Xκ hXκ_sol ε hε
    let C_err : ℝ := (Lℓ : ℝ) * (T : ℝ) + (Lg : ℝ) + 1
    have hC_pos : 0 < C_err := by positivity
    let η : ℝ := ε / (3 * C_err)
    have hη_pos : 0 < η := by positivity
    obtain ⟨u, Xu, hXu_sol, hstate_bd, hcost_bd⟩ :=
      multidim_chattering_with_cost hW hUc hUne D ℓ hMℓ hℓ_cont hℓ_lip hℓ_bd
        hX₀ hX₀_mem κ hXκ_sol (sq_pos_of_pos hη_pos) (sq_pos_of_pos hη_pos)
    refine ⟨u, Xu, hXu_sol, ?_⟩
    obtain ⟨bu, Hu, hXu⟩ := hXu_sol.horizon_solution T
    obtain ⟨bκ, Hκ, hXκ⟩ := hXκ_sol.horizon_solution T
    have hXu_prod : MemLp (Function.uncurry Xu) 2 ((timeMeasureT T).prod μ) :=
      memLp_of_memLp_trim ℱ.predictable_le_prod hXu.memLp
    have hXκ_prod : MemLp (Function.uncurry Xκ) 2 ((timeMeasureT T).prod μ) :=
      memLp_of_memLp_trim ℱ.predictable_le_prod hXκ.memLp
    have h_mem_t (t : ℝ≥0) (ht : t ≤ T) :
        MemLp (Xu t) 2 μ ∧ MemLp (Xκ t) 2 μ :=
      ⟨(multiItoProcess_memLp hW T hX₀_mem bu Hu ht).ae_eq
          (hXu.equation.mono fun ω hω ↦ (hω t ht).symm),
       (multiItoProcess_memLp hW T hX₀_mem bκ Hκ ht).ae_eq
          (hXκ.equation.mono fun ω hω ↦ (hω t ht).symm)⟩
    -- L²-to-L¹ Cauchy–Schwarz on a probability space
    have h_l1_le_sqrt_l2 {f : Ω → ℝ} (hf : MemLp f 2 μ) :
        ∫ ω, |f ω| ∂μ ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) := by
      have hcs := MathFin.sq_integral_le_measureReal_mul hf.abs
      rw [measure_univ, ENNReal.toReal_one, one_mul] at hcs
      simp only [Pi.abs_apply, sq_abs] at hcs
      exact Real.le_sqrt_of_sq_le hcs
    -- Running cost term 1: `|𝔼∫ (ℓ(Xu, u) - ℓ(Xκ, u))| ≤ Lℓ * T * η`
    have hℓ_u_int : Integrable (fun z : ℝ≥0 × Ω ↦ ℓ z.1 (Xu z.1 z.2) (u.control z.1 z.2))
        ((timeMeasureT T).prod μ) := by
      have hsm_t : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ z.1) :=
        fst_nnreal_stronglyPredictable ℱ
      have hsm := (hℓ_cont.comp_stronglyMeasurable
        ((hsm_t.prodMk hXu.predictable).prodMk u.predictable)).mono ℱ.predictable_le_prod
      have hfin : IsFiniteMeasure ((timeMeasureT T).prod μ) := by
        refine Measure.prod.instIsFiniteMeasure (μ := timeMeasureT T) (ν := μ)
      refine ((integrable_const Mℓ).add (hXu_prod.norm.integrable one_le_two |>.const_mul
        (Lℓ : ℝ))).mono' hsm.aestronglyMeasurable ?_
      filter_upwards
        [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with z hz
      rw [Real.norm_eq_abs]
      have hl := (hℓ_lip z.1 (u.control z.1 z.2)).dist_le_mul (Xu z.1 z.2) 0
      rw [Real.dist_eq, dist_eq_norm, sub_zero] at hl
      have hb := hℓ_bd z.1 hz.2 (u.control z.1 z.2) (u.mem_constraint z.1 z.2)
      dsimp only [Pi.add_apply, Function.uncurry]
      linarith [abs_sub_abs_le_abs_sub (ℓ z.1 (Xu z.1 z.2) (u.control z.1 z.2))
        (ℓ z.1 0 (u.control z.1 z.2))]
    have hℓ_ku_int : Integrable (fun z : ℝ≥0 × Ω ↦ ℓ z.1 (Xκ z.1 z.2) (u.control z.1 z.2))
        ((timeMeasureT T).prod μ) := by
      have hsm_t : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ z.1) :=
        fst_nnreal_stronglyPredictable ℱ
      have hsm := (hℓ_cont.comp_stronglyMeasurable
        ((hsm_t.prodMk hXκ.predictable).prodMk u.predictable)).mono ℱ.predictable_le_prod
      refine ((integrable_const Mℓ).add (hXκ_prod.norm.integrable one_le_two |>.const_mul
        (Lℓ : ℝ))).mono' hsm.aestronglyMeasurable ?_
      filter_upwards
        [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with z hz
      rw [Real.norm_eq_abs]
      have hl := (hℓ_lip z.1 (u.control z.1 z.2)).dist_le_mul (Xκ z.1 z.2) 0
      rw [Real.dist_eq, dist_eq_norm, sub_zero] at hl
      have hb := hℓ_bd z.1 hz.2 (u.control z.1 z.2) (u.mem_constraint z.1 z.2)
      dsimp only [Pi.add_apply, Function.uncurry]
      linarith [abs_sub_abs_le_abs_sub (ℓ z.1 (Xκ z.1 z.2) (u.control z.1 z.2))
        (ℓ z.1 0 (u.control z.1 z.2))]
    have hℓ_κ_int : Integrable (fun z : ℝ≥0 × Ω ↦ relaxedCost ℓ κ z.1 z.2 (Xκ z.1 z.2))
        ((timeMeasureT T).prod μ) := by
      have hsm_t : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ z.1) :=
        fst_nnreal_stronglyPredictable ℱ
      have hsm : StronglyMeasurable[ℱ.predictable]
          (fun z : ℝ≥0 × Ω ↦ relaxedCost ℓ κ z.1 z.2 (Xκ z.1 z.2)) := by
        let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        exact (hℓ_cont.comp_stronglyMeasurable (((hsm_t.comp_measurable measurable_fst).prodMk
          (hXκ.predictable.comp_measurable measurable_fst)).prodMk
          measurable_snd.stronglyMeasurable)).integral_kernel_prod_right'
      have hsm' := hsm.mono ℱ.predictable_le_prod
      refine ((integrable_const Mℓ).add (hXκ_prod.norm.integrable one_le_two |>.const_mul
        (Lℓ : ℝ))).mono' hsm'.aestronglyMeasurable ?_
      filter_upwards
        [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with z hz
      rw [Real.norm_eq_abs]; unfold relaxedCost
      have hpt (a : U) (ha : a ∈ U_set) :
          |ℓ z.1 (Xκ z.1 z.2) a| ≤ Mℓ + (Lℓ : ℝ) * ‖Xκ z.1 z.2‖ := by
        have hl := (hℓ_lip z.1 a).dist_le_mul (Xκ z.1 z.2) 0
        rw [Real.dist_eq, dist_eq_norm, sub_zero] at hl
        have hb := hℓ_bd z.1 hz.2 a ha
        linarith [abs_sub_abs_le_abs_sub (ℓ z.1 (Xκ z.1 z.2) a) (ℓ z.1 0 a)]
      calc |∫ a, ℓ z.1 (Xκ z.1 z.2) a ∂(κ.kernel z)|
          ≤ ∫ a, |ℓ z.1 (Xκ z.1 z.2) a| ∂(κ.kernel z) := abs_integral_le_integral_abs
        _ ≤ ∫ _a, (Mℓ + (Lℓ : ℝ) * ‖Xκ z.1 z.2‖) ∂(κ.kernel z) :=
            integral_mono_ae
              (Integrable.of_bound
                (hℓ_cont.comp ((continuous_const.prodMk continuous_const).prodMk
                  continuous_id)).aestronglyMeasurable (Mℓ + (Lℓ : ℝ) * ‖Xκ z.1 z.2‖)
                ((κ.supported_on z.1 z.2).mono fun a ha ↦ by
                  simpa [Real.norm_eq_abs] using hpt a ha)).abs
              (integrable_const _) ((κ.supported_on z.1 z.2).mono hpt)
        _ = Mℓ + (Lℓ : ℝ) * ‖Xκ z.1 z.2‖ := by simp [probReal_univ]
    have h_run1 : |∫ ω, (∫ s in Ioc (0 : ℝ≥0) T, ℓ s (Xu s ω) (u.control s ω) ∂timeMeasure) ∂μ -
        ∫ ω, (∫ s in Ioc (0 : ℝ≥0) T, ℓ s (Xκ s ω) (u.control s ω) ∂timeMeasure) ∂μ| ≤
        (Lℓ : ℝ) * (T : ℝ) * η := by
      have hi_u : Integrable (fun ω ↦ ∫ s in Ioc (0 : ℝ≥0) T,
          ℓ s (Xu s ω) (u.control s ω) ∂timeMeasure) μ := hℓ_u_int.integral_prod_right
      have hi_ku : Integrable (fun ω ↦ ∫ s in Ioc (0 : ℝ≥0) T,
          ℓ s (Xκ s ω) (u.control s ω) ∂timeMeasure) μ := hℓ_ku_int.integral_prod_right
      rw [← integral_sub hi_u hi_ku]
      calc |∫ ω, ((∫ s in Ioc (0 : ℝ≥0) T, ℓ s (Xu s ω) (u.control s ω) ∂timeMeasure) -
              (∫ s in Ioc (0 : ℝ≥0) T, ℓ s (Xκ s ω) (u.control s ω) ∂timeMeasure)) ∂μ|
          = |∫ z, (ℓ z.1 (Xu z.1 z.2) (u.control z.1 z.2) -
              ℓ z.1 (Xκ z.1 z.2) (u.control z.1 z.2)) ∂((timeMeasureT T).prod μ)| := by
            have hsub_i : Integrable (fun z : ℝ≥0 × Ω ↦
                ℓ z.1 (Xu z.1 z.2) (u.control z.1 z.2) -
                  ℓ z.1 (Xκ z.1 z.2) (u.control z.1 z.2)) ((timeMeasureT T).prod μ) :=
              hℓ_u_int.sub hℓ_ku_int
            rw [MeasureTheory.integral_prod_symm _ hsub_i]
            congr 1; refine integral_congr_ae ?_
            filter_upwards [hℓ_u_int.prod_left_ae, hℓ_ku_int.prod_left_ae] with ω hu hk
            have h_int_u : IntegrableOn (fun s ↦ ℓ s (Xu s ω) (u.control s ω))
                (Ioc (0 : ℝ≥0) T) timeMeasure := hu
            have h_int_k : IntegrableOn (fun s ↦ ℓ s (Xκ s ω) (u.control s ω))
                (Ioc (0 : ℝ≥0) T) timeMeasure := hk
            exact (integral_sub h_int_u h_int_k).symm
        _ ≤ ∫ z, |ℓ z.1 (Xu z.1 z.2) (u.control z.1 z.2) -
              ℓ z.1 (Xκ z.1 z.2) (u.control z.1 z.2)| ∂((timeMeasureT T).prod μ) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z, (Lℓ : ℝ) * ‖Xu z.1 z.2 - Xκ z.1 z.2‖ ∂((timeMeasureT T).prod μ) :=
            integral_mono (hℓ_u_int.sub hℓ_ku_int).abs
              ((hXu_prod.sub hXκ_prod).norm.integrable one_le_two |>.const_mul _) fun z ↦ by
              simpa [Real.dist_eq, dist_eq_norm] using
                (hℓ_lip z.1 (u.control z.1 z.2)).dist_le_mul (Xu z.1 z.2) (Xκ z.1 z.2)
        _ = (Lℓ : ℝ) * ∫ s in Ioc (0 : ℝ≥0) T, (∫ ω, ‖Xu s ω - Xκ s ω‖ ∂μ) ∂timeMeasure := by
            have hdi : Integrable (fun z : ℝ≥0 × Ω ↦ ‖Xu z.1 z.2 - Xκ z.1 z.2‖)
                ((timeMeasureT T).prod μ) :=
              (hXu_prod.sub hXκ_prod).norm.integrable one_le_two
            rw [integral_const_mul, MeasureTheory.integral_prod _ hdi, timeMeasureT]
        _ ≤ (Lℓ : ℝ) * ∫ _s in Ioc (0 : ℝ≥0) T, η ∂timeMeasure := by
            have hfin_T : IsFiniteMeasure (timeMeasure.restrict (Ioc (0 : ℝ≥0) T)) :=
              ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
                  exact ENNReal.ofReal_lt_top⟩
            refine mul_le_mul_of_nonneg_left (integral_mono_ae
              ((hXu_prod.sub hXκ_prod).norm.integrable one_le_two).integral_prod_left
              (integrable_const η) ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_))
              Lℓ.coe_nonneg
            have hm := ((h_mem_t s hs.2).1.sub (h_mem_t s hs.2).2).norm
            have h1 := h_l1_le_sqrt_l2 hm
            simp only [abs_of_nonneg (norm_nonneg _)] at h1
            exact h1.trans (Real.sqrt_le_iff.mpr ⟨hη_pos.le, (hstate_bd s hs.2).le⟩)
        _ = (Lℓ : ℝ) * (T : ℝ) * η := by
            rw [setIntegral_const, smul_eq_mul, Measure.real,
              MathFin.ItoIntegralL2.timeMeasure_Ioc,
              ENNReal.toReal_ofReal (by simp [T.coe_nonneg]), NNReal.coe_zero, sub_zero]; ring
    -- Running cost term 2: `|𝔼∫ (ℓ(Xκ, u) - relaxedCost ℓ κ (Xκ))| < η`
    have h_run2 : |∫ ω, (∫ s in Ioc (0 : ℝ≥0) T, ℓ s (Xκ s ω) (u.control s ω) ∂timeMeasure) ∂μ -
        ∫ ω, (∫ s in Ioc (0 : ℝ≥0) T, relaxedCost ℓ κ s ω (Xκ s ω) ∂timeMeasure) ∂μ| < η := by
      have h_eq : ∫ ω, (∫ s in Ioc (0 : ℝ≥0) T, ℓ s (Xκ s ω) (u.control s ω) ∂timeMeasure) ∂μ -
          ∫ ω, (∫ s in Ioc (0 : ℝ≥0) T, relaxedCost ℓ κ s ω (Xκ s ω) ∂timeMeasure) ∂μ =
          ∫ ω, (∫ s in Ioc (0 : ℝ≥0) T,
            (ℓ s (Xκ s ω) (u.control s ω) - relaxedCost ℓ κ s ω (Xκ s ω)) ∂timeMeasure) ∂μ := by
        have hi_ku : Integrable (fun ω ↦ ∫ s in Ioc (0 : ℝ≥0) T,
            ℓ s (Xκ s ω) (u.control s ω) ∂timeMeasure) μ := hℓ_ku_int.integral_prod_right
        have hi_κ : Integrable (fun ω ↦ ∫ s in Ioc (0 : ℝ≥0) T,
            relaxedCost ℓ κ s ω (Xκ s ω) ∂timeMeasure) μ := hℓ_κ_int.integral_prod_right
        rw [← integral_sub hi_ku hi_κ]
        refine integral_congr_ae ?_
        filter_upwards [hℓ_ku_int.prod_left_ae, hℓ_κ_int.prod_left_ae] with ω hu hk
        exact (integral_sub hu hk).symm
      rw [h_eq]
      have h_lp : MemLp (fun ω ↦ ∫ s in Ioc (0 : ℝ≥0) T,
          (ℓ s (Xκ s ω) (u.control s ω) - relaxedCost ℓ κ s ω (Xκ s ω)) ∂timeMeasure) 2 μ := by
        have hsm : AEStronglyMeasurable (fun ω ↦ ∫ s in Ioc (0 : ℝ≥0) T,
            (ℓ s (Xκ s ω) (u.control s ω) - relaxedCost ℓ κ s ω (Xκ s ω)) ∂timeMeasure) μ :=
          (hℓ_ku_int.sub hℓ_κ_int).integral_prod_right.aestronglyMeasurable
        have h_int_sq : Integrable (fun ω ↦ (∫ s in Ioc (0 : ℝ≥0) T,
            (ℓ s (Xκ s ω) (u.control s ω) - relaxedCost ℓ κ s ω (Xκ s ω)) ∂timeMeasure) ^ 2) μ := by
          have hdom_sq : Integrable (fun z : ℝ≥0 × Ω ↦ (2 * Mℓ + 2 * (Lℓ : ℝ) * ‖Xκ z.1 z.2‖) ^ 2)
              ((timeMeasureT T).prod μ) :=
            ((integrable_const (2 * (2 * Mℓ) ^ 2)).add
              (hXκ_prod.norm.integrable_sq.const_mul (2 * (2 * (Lℓ : ℝ)) ^ 2))).mono'
              ((stronglyMeasurable_const.add (stronglyMeasurable_const.mul
                (hXκ.predictable.mono ℱ.predictable_le_prod).norm)).pow 2).aestronglyMeasurable
              (ae_of_all _ fun z ↦ by
                rw [Real.norm_of_nonneg (sq_nonneg _)]
                dsimp only [Pi.add_apply, Function.uncurry]
                nlinarith [sq_nonneg (2 * Mℓ - 2 * (Lℓ : ℝ) * ‖Xκ z.1 z.2‖)])
          refine (hdom_sq.integral_prod_right.const_mul (T : ℝ)).mono'
            (hsm.pow 2) ?_
          filter_upwards [(hℓ_ku_int.sub hℓ_κ_int).prod_left_ae,
            hXκ_prod.aestronglyMeasurable.prodMk_right,
            hXκ_prod.norm.integrable_sq.prod_left_ae] with ω hωd hωm hωsq
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hfin_T : IsFiniteMeasure (timeMeasureT T) :=
            ⟨by rw [timeMeasureT, Measure.restrict_apply_univ,
                  MathFin.ItoIntegralL2.timeMeasure_Ioc]
                exact ENNReal.ofReal_lt_top⟩
          have h_lp_s : MemLp (fun s ↦ 2 * Mℓ + 2 * (Lℓ : ℝ) * ‖Xκ s ω‖) 2 (timeMeasureT T) := by
            have hXω : MemLp (fun s ↦ ‖Xκ s ω‖) 2 (timeMeasureT T) :=
              (memLp_two_iff_integrable_sq (show AEStronglyMeasurable (fun s ↦ ‖Xκ s ω‖)
                (timeMeasureT T) from hωm.norm)).mpr hωsq
            exact (memLp_const (2 * Mℓ)).add (hXω.const_mul (2 * (Lℓ : ℝ)))
          have h_abs : |∫ s in Ioc (0 : ℝ≥0) T,
              (ℓ s (Xκ s ω) (u.control s ω) - relaxedCost ℓ κ s ω (Xκ s ω)) ∂timeMeasure| ≤
              ∫ s in Ioc (0 : ℝ≥0) T, (2 * Mℓ + 2 * (Lℓ : ℝ) * ‖Xκ s ω‖) ∂timeMeasure := by
            refine abs_integral_le_integral_abs.trans
              (integral_mono_ae hωd.abs (h_lp_s.integrable one_le_two)
                ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_))
            have h1 : |ℓ s (Xκ s ω) (u.control s ω)| ≤ Mℓ + (Lℓ : ℝ) * ‖Xκ s ω‖ := by
              have hl := (hℓ_lip s (u.control s ω)).dist_le_mul (Xκ s ω) 0
              rw [Real.dist_eq, dist_eq_norm, sub_zero] at hl
              have hb := hℓ_bd s hs.2 (u.control s ω) (u.mem_constraint s ω)
              linarith [abs_sub_abs_le_abs_sub (ℓ s (Xκ s ω) (u.control s ω))
                (ℓ s 0 (u.control s ω))]
            have h2 : |relaxedCost ℓ κ s ω (Xκ s ω)| ≤ Mℓ + (Lℓ : ℝ) * ‖Xκ s ω‖ := by
              unfold relaxedCost
              have hpt (a : U) (ha : a ∈ U_set) : |ℓ s (Xκ s ω) a| ≤ Mℓ + (Lℓ : ℝ) * ‖Xκ s ω‖ := by
                have hl := (hℓ_lip s a).dist_le_mul (Xκ s ω) 0
                rw [Real.dist_eq, dist_eq_norm, sub_zero] at hl
                have hb := hℓ_bd s hs.2 a ha
                linarith [abs_sub_abs_le_abs_sub (ℓ s (Xκ s ω) a) (ℓ s 0 a)]
              calc |∫ a, ℓ s (Xκ s ω) a ∂(κ.kernel (s, ω))|
                  ≤ ∫ a, |ℓ s (Xκ s ω) a| ∂(κ.kernel (s, ω)) := abs_integral_le_integral_abs
                _ ≤ ∫ _a, (Mℓ + (Lℓ : ℝ) * ‖Xκ s ω‖) ∂(κ.kernel (s, ω)) :=
                    integral_mono_ae
                      (Integrable.of_bound
                        (hℓ_cont.comp ((continuous_const.prodMk continuous_const).prodMk
                          continuous_id)).aestronglyMeasurable (Mℓ + (Lℓ : ℝ) * ‖Xκ s ω‖)
                        ((κ.supported_on s ω).mono fun a ha ↦ by
                          simpa [Real.norm_eq_abs] using hpt a ha)).abs
                      (integrable_const _) ((κ.supported_on s ω).mono hpt)
                _ = Mℓ + (Lℓ : ℝ) * ‖Xκ s ω‖ := by simp [probReal_univ]
            exact (abs_sub _ _).trans (by linarith)
          have hcs := MathFin.sq_integral_le_measureReal_mul h_lp_s
          change (∫ s, (2 * Mℓ + 2 * (Lℓ : ℝ) * ‖Xκ s ω‖) ∂(timeMeasureT T)) ^ 2 ≤
            ((timeMeasureT T) Set.univ).toReal * _ at hcs
          rw [timeMeasureT, Measure.restrict_apply_univ,
            MathFin.ItoIntegralL2.timeMeasure_Ioc,
            ENNReal.toReal_ofReal (by simp [T.coe_nonneg]), NNReal.coe_zero, sub_zero] at hcs
          exact (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) h_abs 2).trans hcs)
        exact (memLp_two_iff_integrable_sq hsm).mpr h_int_sq
      calc |∫ ω, (∫ s in Ioc (0 : ℝ≥0) T,
              (ℓ s (Xκ s ω) (u.control s ω) - relaxedCost ℓ κ s ω (Xκ s ω)) ∂timeMeasure) ∂μ|
          ≤ ∫ ω, |∫ s in Ioc (0 : ℝ≥0) T,
              (ℓ s (Xκ s ω) (u.control s ω) - relaxedCost ℓ κ s ω (Xκ s ω)) ∂timeMeasure| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ Real.sqrt (∫ ω, (∫ s in Ioc (0 : ℝ≥0) T,
              (ℓ s (Xκ s ω) (u.control s ω) - relaxedCost ℓ κ s ω (Xκ s ω)) ∂timeMeasure) ^ 2 ∂μ) :=
            h_l1_le_sqrt_l2 h_lp
        _ < Real.sqrt (η ^ 2) := Real.sqrt_lt_sqrt (integral_nonneg fun _ ↦ sq_nonneg _) hcost_bd
        _ = η := Real.sqrt_sq hη_pos.le
    -- Terminal cost term: `|𝔼(g(Xu T) - g(Xκ T))| ≤ Lg * η`
    have h_term : |∫ ω, g (Xu T ω) ∂μ - ∫ ω, g (Xκ T ω) ∂μ| ≤ (Lg : ℝ) * η := by
      have hg_int {X : Ω → MultiState d} (hX : MemLp X 2 μ) : Integrable (fun ω ↦ g (X ω)) μ :=
        ((integrable_const |g 0|).add ((hX.norm.integrable one_le_two).const_mul (Lg : ℝ))).mono'
          (hg_lip.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable)
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs]
            have hl := hg_lip.dist_le_mul (X ω) 0; rw [Real.dist_eq, dist_eq_norm, sub_zero] at hl
            dsimp only [Pi.add_apply]; linarith [abs_sub_abs_le_abs_sub (g (X ω)) (g 0)])
      rw [← integral_sub (hg_int (h_mem_t T le_rfl).1) (hg_int (h_mem_t T le_rfl).2)]
      calc |∫ ω, (g (Xu T ω) - g (Xκ T ω)) ∂μ|
          ≤ ∫ ω, |g (Xu T ω) - g (Xκ T ω)| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ ω, (Lg : ℝ) * ‖Xu T ω - Xκ T ω‖ ∂μ :=
            integral_mono ((hg_int (h_mem_t T le_rfl).1).sub (hg_int (h_mem_t T le_rfl).2)).abs
              ((((h_mem_t T le_rfl).1.sub (h_mem_t T le_rfl).2).norm.integrable
                one_le_two).const_mul _)
              fun ω ↦ by
                simpa [Real.dist_eq, dist_eq_norm] using hg_lip.dist_le_mul (Xu T ω) (Xκ T ω)
        _ = (Lg : ℝ) * ∫ ω, ‖Xu T ω - Xκ T ω‖ ∂μ := integral_const_mul _ _
        _ ≤ (Lg : ℝ) * η := by
            refine mul_le_mul_of_nonneg_left ?_ Lg.coe_nonneg
            have h1 := h_l1_le_sqrt_l2 ((h_mem_t T le_rfl).1.sub (h_mem_t T le_rfl).2).norm
            simp only [abs_of_nonneg (norm_nonneg _)] at h1
            exact h1.trans (Real.sqrt_le_iff.mpr ⟨hη_pos.le, (hstate_bd T le_rfl).le⟩)
    have hsplit : multidimStrictBolzaCost (μ := μ) (T := T) ℓ g u Xu -
        multidimRelaxedBolzaCost (μ := μ) (T := T) ℓ g κ Xκ =
        ((∫ ω, (∫ s in Ioc (0 : ℝ≥0) T, ℓ s (Xu s ω) (u.control s ω) ∂timeMeasure) ∂μ -
          ∫ ω, (∫ s in Ioc (0 : ℝ≥0) T, ℓ s (Xκ s ω) (u.control s ω) ∂timeMeasure) ∂μ) +
         (∫ ω, (∫ s in Ioc (0 : ℝ≥0) T, ℓ s (Xκ s ω) (u.control s ω) ∂timeMeasure) ∂μ -
          ∫ ω, (∫ s in Ioc (0 : ℝ≥0) T, relaxedCost ℓ κ s ω (Xκ s ω) ∂timeMeasure) ∂μ)) +
        (∫ ω, g (Xu T ω) ∂μ - ∫ ω, g (Xκ T ω) ∂μ) := by
      simp only [multidimStrictBolzaCost, multidimRelaxedBolzaCost]; ring
    rw [hsplit]
    have htri := (abs_add_le ((∫ ω, (∫ s in Ioc (0 : ℝ≥0) T,
        ℓ s (Xu s ω) (u.control s ω) ∂timeMeasure) ∂μ -
      ∫ ω, (∫ s in Ioc (0 : ℝ≥0) T, ℓ s (Xκ s ω) (u.control s ω) ∂timeMeasure) ∂μ) +
      (∫ ω, (∫ s in Ioc (0 : ℝ≥0) T, ℓ s (Xκ s ω) (u.control s ω) ∂timeMeasure) ∂μ -
      ∫ ω, (∫ s in Ioc (0 : ℝ≥0) T, relaxedCost ℓ κ s ω (Xκ s ω) ∂timeMeasure) ∂μ))
      (∫ ω, g (Xu T ω) ∂μ - ∫ ω, g (Xκ T ω) ∂μ)).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith [htri, h_run1, h_run2, h_term,
      show ((Lℓ : ℝ) * (T : ℝ) + (Lg : ℝ) + 1) * η = ε / 3 by
        dsimp only [η, C_err]; field_simp [hC_pos.ne']]
end MainChattering
end OptimizationDynamics.OptimalControl.Stochastic
