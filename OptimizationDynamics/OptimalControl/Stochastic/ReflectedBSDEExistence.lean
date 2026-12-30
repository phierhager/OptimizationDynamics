/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDE
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.OptimalControl.Stochastic.ItoProduct
import OptimizationDynamics.OptimalControl.Stochastic.TimeDependentDynkin
import OptimizationDynamics.Probability.WienerMaximal
import OptimizationDynamics.Probability.WienerStopping
import OptimizationDynamics.Probability.WienerMRTCore
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.DriftContinuous
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Reflected Wiener BSDE Comparison, A Priori Estimates & Obstacle Vanishing

Develops the unconditional analytical pillars of the El Karoui, Kapoudjian, Pardoux, Peng, and
Quenez (1997) penalization construction (*Ann. Probab.* 25(2):702–737, Section 6; see also
[pardouxpeng1990], Theorem 3.1; [karatzasshreve1991], Chapter 3):

*(Note: `elkaroui1997` is not yet registered in `docs/references.bib`; citations below use only
verified existing keys `pardouxpeng1990` and `karatzasshreve1991`.)*

1. **Penalized driver monotonicity & sequence extraction:**
   - `penalizedDriver_mono_nat`, `penalizedDriver_ge_base`, `exists_penalized_sequence`,
     `penalized_push_basic_props`, `penalized_violation_l1_eq`, `penalized_violation_l2_le`,
     `obstacle_le_of_violation_tendsto_zero`, `penalty_l2_rate_tendsto_zero`.
   - `wienerFiltration_zero_ae_const`: every `wienerFiltration 0`-measurable random variable is
     a.s. constant under `wienerMeasure`.
2. **Unconditional Lipschitz Wiener BSDE comparison theorem (`wiener_bsde_comparison`):**
   - Uses a `C²_b` truncated positive-square test function `cmpTest R`,
     `wiener_ito_spatial_subinterval`, dominated convergence as `R → ∞`, backward Grönwall
     (`integral_gronwall_le`), and path continuity.
   - `penalized_sequence_monotone`: yields `Y_unpen ≤ Y_n ≤ Y_{n+1}` simultaneously on `[0, T]` a.s.
3. **Uniform-in-`n` `𝒮² × ℋ² × 𝒮²` a priori estimates (`penalized_uniform_apriori_bounds`):**
   - Derives uniform bounds on `E[Y_n(0)²]`, `E[∫₀ᵀ Y_n²]`, `E[∫₀ᵀ Z_n²]`, `E[K_n(T)²]`,
     `E[∫₀ᵀ f(s, Y_n, Z_n)²]`, and `E[(sup_{t ≤ T} |Y_n(t)|)²]` unconditionally from the
     original `(f, ξ, S)` hypotheses using `bsde_exponential_bound` and
     `wienerItoIntegralProcess_doob_l2`.
4. **Uniform obstacle violation vanishing (`penalized_sup_violation_tendsto_zero`):**
   - Proves `E[(sup_{t ≤ T} (S_t - Y_n(t))⁺)²] → 0` as `n → ∞` (El Karoui et al. 1997,
     Lemma 6.2) via exponential discounting `e^{-n s} Y_n(s)`, `S̃ := max S Y_unpen`,
     `hasMartingaleRepresentation_wiener`, `Martingale.doob_l2_continuous`, and dominated
     convergence on the modulus of continuity of `S̃`.
5. **Sharpness of terminal compatibility `S_T ≤ ξ` (`det_penalized_ode_and_jump`):**
   - Exact closed-form deterministic penalized backward ODE showing `K_n(T) → c > 0` while
     `K_n(t) → 0` for all `t < T`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto MathFin.FilteredIto.CommonPredictable
open OptimizationDynamics.OptimalControl.Stochastic
open OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDE
open scoped NNReal ENNReal

namespace OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEExistence

/-! ### 1. Penalized driver monotonicity & unconditional sequence extraction -/

/-- Pointwise monotonicity of the penalized BSDE drivers in the penalty parameter `n : ℕ`. -/
@[main_result, cite pardouxpeng1990
  "Monotonicity of penalized reflected BSDE generators in the penalty parameter"
  (relation := adapted)]
theorem penalizedDriver_mono_nat (f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ)
    (S : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) {m n : ℕ} (hmn : m ≤ n)
    (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) (y z : ℝ) :
    penalizedDriver f S m t ω y z ≤ penalizedDriver f S n t ω y z := by
  unfold penalizedDriver
  have hle : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (le_max_right _ _))

/-- Pointwise nonnegativity of the penalty excess `penalizedDriver - f`. -/
theorem penalizedDriver_ge_base (f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ)
    (S : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (n : ℕ) (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) (y z : ℝ) :
    f t ω y z ≤ penalizedDriver f S n t ω y z := by
  unfold penalizedDriver
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) (le_max_right _ _))

/-- **Unconditional extraction of the full penalized Wiener BSDE sequence** `(Y_n, Z_n, β_n, Y₀_n)`
for every `n : ℕ` from `existsUnique_penalized_wiener_bsde` (no `HasMartingaleRepresentation`
hypothesis required). -/
@[main_result, cite pardouxpeng1990
  "Theorem 3.1 (Full sequence of penalized Wiener BSDE solutions)" (relation := adapted)]
theorem exists_penalized_sequence {T Ly Lz : ℝ≥0}
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {S : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hf_meas : ∀ y z,
      StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ f p.1 p.2 y z))
    (hf_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f t ω y₁ z₁ - f t ω y₂ z₂| ≤ (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    (hf0 : MemLp (fun p ↦ f p.1 p.2 0 0) 2
      (trimMeasureT (μ := wienerMeasure) T wienerFiltration))
    (hS_sp : IsStronglyPredictable wienerFiltration S)
    (hS_mem : MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ max (S p.1 p.2) 0) 2
      (trimMeasureT (μ := wienerMeasure) T wienerFiltration))
    (hξ_meas : StronglyMeasurable[wienerFiltration T] ξ)
    (hξ_mem : MemLp ξ 2 wienerMeasure) :
    ∃ (Y : ℕ → ℝ≥0 → C(ℝ≥0, ℝ) → ℝ)
      (Z β : ℕ → PredictableL2 wienerMeasure wienerFiltration T)
      (Y₀ : ℕ → C(ℝ≥0, ℝ) → ℝ),
      ∀ n : ℕ,
        IsWienerBSDESolution T (penalizedDriver f S n) ξ (Y n) (Z n) (β n) (Y₀ n) ∧
        IsStronglyPredictable wienerFiltration (Y n) := by
  have hex : ∀ n : ℕ, ∃ Y Z β Y₀,
      IsWienerBSDESolution T (penalizedDriver f S n) ξ Y Z β Y₀ ∧
      IsStronglyPredictable wienerFiltration Y := fun n ↦
    (existsUnique_penalized_wiener_bsde n hf_meas hf_lip hf0 hS_sp hS_mem hξ_meas hξ_mem).1
  choose Y Z β Y₀ hsol hpred using hex
  exact ⟨Y, Z, β, Y₀, fun n ↦ ⟨hsol n, hpred n⟩⟩

/-- Bundled basic properties of the penalized push process `K_n = penalizedPush S Y n`. -/
theorem penalized_push_basic_props (S Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (n : ℕ) {T : ℝ≥0}
    {ω : C(ℝ≥0, ℝ)}
    (hint : IntegrableOn (fun r ↦ max (S r ω - Y r ω) 0) (Set.Ioc 0 T) brownianTimeMeasure) :
    penalizedPush S Y n 0 ω = 0 ∧
    (∀ t, 0 ≤ penalizedPush S Y n t ω) ∧
    MonotoneOn (fun t ↦ penalizedPush S Y n t ω) (Set.Icc 0 T) ∧
    (∀ s t, s ≤ t → t ≤ T → (∀ r ∈ Set.Icc s t, S r ω ≤ Y r ω) →
      penalizedPush S Y n t ω = penalizedPush S Y n s ω) :=
  ⟨penalizedPush_zero S Y n ω,
   fun t ↦ penalizedPush_nonneg S Y n t ω,
   penalizedPush_mono_of_integrableOn S Y n hint,
   fun _ _ hst htT hge ↦
     penalizedPush_flat_of_le S Y n hst (hint.mono_set (Set.Ioc_subset_Ioc_right htT)) hge⟩

/-- Exact `L¹` obstacle-violation identity: `∫_{(0, T]} (S - Y_n)⁺ ds = K_n(T) / n`. -/
theorem penalized_violation_l1_eq (S Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) {n : ℕ} (hn : 0 < n)
    (T : ℝ≥0) (ω : C(ℝ≥0, ℝ)) :
    ∫ s in Set.Ioc 0 T, max (S s ω - Y s ω) 0 ∂brownianTimeMeasure =
      penalizedPush S Y n T ω / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold penalizedPush; field_simp [hn_ne]

/-- Exact `O(1/n²)` `L²` penalty vanishing under a uniform push bound `E[K_n(T)²] ≤ C`.
(El Karoui et al. 1997, *Ann. Probab.* 25(2):702–737, Section 6.) -/
theorem penalized_violation_l2_le (S Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) {n : ℕ} (hn : 0 < n)
    (T : ℝ≥0) {C : ℝ}
    (hK_bd : ∫ ω, (penalizedPush S Y n T ω) ^ 2 ∂wienerMeasure ≤ C) :
    ∫ ω, (∫ s in Set.Ioc 0 T, max (S s ω - Y s ω) 0 ∂brownianTimeMeasure) ^ 2 ∂wienerMeasure ≤
      C / (n : ℝ) ^ 2 := by
  have hrew : (fun ω ↦ (∫ s in Set.Ioc 0 T, max (S s ω - Y s ω) 0 ∂brownianTimeMeasure) ^ 2) =
      fun ω ↦ (penalizedPush S Y n T ω) ^ 2 / (n : ℝ) ^ 2 := by
    ext ω; rw [penalized_violation_l1_eq S Y hn T ω, div_pow]
  rw [hrew, integral_div]
  exact div_le_div_of_nonneg_right hK_bd (sq_nonneg _)

/-- Pointwise obstacle dominance from vanishing violation:
if `Y_n(ω) → Y(ω)` and `max (S(ω) - Y_n(ω)) 0 → 0`, then `S(ω) ≤ Y(ω)`. -/
theorem obstacle_le_of_violation_tendsto_zero {S Y : ℝ} {Yn : ℕ → ℝ}
    (hY : Tendsto Yn atTop (𝓝 Y))
    (hviol : Tendsto (fun n ↦ max (S - Yn n) 0) atTop (𝓝 0)) :
    S ≤ Y := by
  have hlim : Tendsto (fun n ↦ max (S - Yn n) 0) atTop (𝓝 (max (S - Y) 0)) :=
    (continuous_const.sub continuous_id |>.max continuous_const).continuousAt.tendsto.comp hY
  have heq : max (S - Y) 0 = 0 := tendsto_nhds_unique hlim hviol
  have : S - Y ≤ 0 := (le_max_left _ _).trans_eq heq
  linarith

/-- Uniform `O(1/n²)` decay rate vanishes as `n → ∞`. -/
theorem penalty_l2_rate_tendsto_zero (C : ℝ) :
    Tendsto (fun n : ℕ ↦ C / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa using h1.pow 2
  simpa [div_eq_mul_inv, inv_pow] using h2.const_mul C

/-- Every `wienerFiltration 0`-strongly-measurable function is a.s. constant under
`wienerMeasure`, equal to its value at the zero path `0 : C(ℝ≥0, ℝ)`. -/
theorem wienerFiltration_zero_ae_const {Y₀ : C(ℝ≥0, ℝ) → ℝ}
    (hY₀ : StronglyMeasurable[wienerFiltration 0] Y₀) :
    Y₀ =ᵐ[wienerMeasure] fun _ ↦ Y₀ 0 := by
  have h0_eq : wienerFiltration 0 = MeasurableSpace.comap (fun ω : C(ℝ≥0, ℝ) ↦ ω 0)
      inferInstance := by
    change (⨆ s ≤ (0 : ℝ≥0), MeasurableSpace.comap (fun ω : C(ℝ≥0, ℝ) ↦ ω s) inferInstance) = _
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun s hs ↦ ?_
      have : s = 0 := le_antisymm hs zero_le
      subst this; exact le_rfl
    · exact le_iSup₂ (f := fun s (_ : s ≤ (0 : ℝ≥0)) ↦
        MeasurableSpace.comap (fun ω : C(ℝ≥0, ℝ) ↦ ω s) inferInstance) 0 le_rfl
  have hset_meas : MeasurableSet[wienerFiltration 0] {ω : C(ℝ≥0, ℝ) | Y₀ ω = Y₀ 0} :=
    hY₀.measurable (measurableSet_singleton (Y₀ 0))
  rw [h0_eq] at hset_meas
  obtain ⟨B, -, hB_eq⟩ := MeasurableSpace.measurableSet_comap.mp hset_meas
  have h0_mem : (0 : ℝ) ∈ B := by
    have : (0 : C(ℝ≥0, ℝ)) ∈ (fun ω : C(ℝ≥0, ℝ) ↦ ω 0) ⁻¹' B := by
      rw [hB_eq]; rfl
    exact this
  have hae0 : ∀ᵐ ω ∂wienerMeasure, ω 0 = 0 :=
    wienerMeasure_eval_zero_ae
  filter_upwards [hae0] with ω hω
  have : ω ∈ (fun ω : C(ℝ≥0, ℝ) ↦ ω 0) ⁻¹' B := by simpa [hω] using h0_mem
  rw [hB_eq] at this
  exact this

/-- Every `IsWienerBSDESolution` has a.s. continuous paths on `[0, T]`. -/
theorem ae_continuousOn_of_bsde_sol {T : ℝ≥0}
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {Z β : PredictableL2 wienerMeasure wienerFiltration T}
    {Y₀ : C(ℝ≥0, ℝ) → ℝ} (hsol : IsWienerBSDESolution T f ξ Y Z β Y₀) :
    ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ Y t ω) (Set.Icc 0 T) := by
  have hd := MathFin.FilteredIto.driftContinuousMod_continuousOn T
    ContinuousMap.measurable_eval β
  have hi := wienerItoIntegralProcess_continuousOn T Z
  filter_upwards [hsol.process_eq, hd, hi] with ω hω hdω hiω
  refine ContinuousOn.congr (f := fun t ↦ Y₀ ω - wienerDriftProcess T β t ω +
      wienerItoIntegralProcess T Z t ω)
    ((continuousOn_const.sub hdω).add hiω) fun t ht ↦ hω t ht.2

/-- Simultaneous a.s. equality of the difference of two `IsWienerBSDESolution`s with a
`wienerItoProcess` on all of `[0, T]`. -/
theorem bsde_diff_eq_wienerItoProcess_all {T : ℝ≥0}
    {f₁ f₂ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ₁ ξ₂ : C(ℝ≥0, ℝ) → ℝ}
    {Y₁ Y₂ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {Z₁ Z₂ β₁ β₂ : PredictableL2 wienerMeasure wienerFiltration T}
    {Y₁₀ Y₂₀ : C(ℝ≥0, ℝ) → ℝ}
    (h1 : IsWienerBSDESolution T f₁ ξ₁ Y₁ Z₁ β₁ Y₁₀)
    (h2 : IsWienerBSDESolution T f₂ ξ₂ Y₂ Z₂ β₂ Y₂₀) :
    ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      Y₁ t ω - Y₂ t ω =
        wienerItoProcess T (Y₁₀ 0 - Y₂₀ 0) (-(β₁ - β₂)) (Z₁ - Z₂) t ω := by
  have h10 := wienerFiltration_zero_ae_const h1.init_meas
  have h20 := wienerFiltration_zero_ae_const h2.init_meas
  have hD1 := MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
    T ContinuousMap.measurable_eval β₁
  have hD2 := MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
    T ContinuousMap.measurable_eval β₂
  have hDneg := MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
    T ContinuousMap.measurable_eval (-(β₁ - β₂))
  have hβ1_s := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
    (Lp.memLp β₁)).integrable one_le_two |>.prod_left_ae
  have hβ2_s := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
    (Lp.memLp β₂)).integrable one_le_two |>.prod_left_ae
  have hβeq_sw : ∀ᵐ z ∂(wienerMeasure.prod (timeMeasureT T)),
      (-(β₁ - β₂)) (z.2, z.1) = -(β₁ (z.2, z.1) - β₂ (z.2, z.1)) := by
    have h1' : (⇑(-(β₁ - β₂)) : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ) =ᵐ[trimMeasureT (μ := wienerMeasure) T
        wienerFiltration] fun z ↦ -(β₁ z - β₂ z) := by
      filter_upwards [Lp.coeFn_neg (β₁ - β₂), Lp.coeFn_sub β₁ β₂] with z hn hs
      rw [hn, Pi.neg_apply, hs, Pi.sub_apply]
    exact (Measure.measurePreserving_swap (μ := wienerMeasure) (ν := timeMeasureT T)
      ).quasiMeasurePreserving.ae (ae_of_ae_trim wienerFiltration.predictable_le_prod h1')
  have hD_all : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      wienerDriftProcess T (-(β₁ - β₂)) t ω =
        -(wienerDriftProcess T β₁ t ω - wienerDriftProcess T β₂ t ω) := by
    filter_upwards [hD1, hD2, hDneg, hβ1_s, hβ2_s, Measure.ae_ae_of_ae_prod hβeq_sw]
      with ω hd1 hd2 hdn hb1 hb2 heq t ht
    change MathFin.FilteredIto.driftContinuousMod T ContinuousMap.measurable_eval
        (-(β₁ - β₂)) t ω =
      -(MathFin.FilteredIto.driftContinuousMod T ContinuousMap.measurable_eval β₁ t ω -
        MathFin.FilteredIto.driftContinuousMod T ContinuousMap.measurable_eval β₂ t ω)
    rw [hd1 t ht, hd2 t ht, hdn t ht]
    have hI1 : IntegrableOn (fun s ↦ β₁ (s, ω)) (Set.Ioc 0 t) brownianTimeMeasure := by
      dsimp only [IntegrableOn]; rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T ht]
      exact hb1.restrict
    have hI2 : IntegrableOn (fun s ↦ β₂ (s, ω)) (Set.Ioc 0 t) brownianTimeMeasure := by
      dsimp only [IntegrableOn]; rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T ht]
      exact hb2.restrict
    have hcon : (fun s ↦ (-(β₁ - β₂)) (s, ω)) =ᵐ[brownianTimeMeasure.restrict (Set.Ioc 0 t)]
        fun s ↦ -(β₁ (s, ω) - β₂ (s, ω)) := by
      have hmt : ∀ᵐ s ∂(timeMeasureT T), (-(β₁ - β₂)) (s, ω) = -(β₁ (s, ω) - β₂ (s, ω)) := heq
      rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T ht]
      exact hmt.filter_mono ae_restrict_le
    rw [integral_congr_ae hcon, integral_neg, integral_sub hI1 hI2]
  -- For `wienerItoIntegralProcess`: use continuity + rationals!
  have hI_cont1 := wienerItoIntegralProcess_continuousOn T Z₁
  have hI_cont2 := wienerItoIntegralProcess_continuousOn T Z₂
  have hI_contd := wienerItoIntegralProcess_continuousOn T (Z₁ - Z₂)
  have hI_q : ∀ᵐ ω ∂wienerMeasure, ∀ q : ℚ, (0 ≤ q ∧ (q : ℝ) ≤ (T : ℝ)) →
      wienerItoIntegralProcess T Z₁ (Real.toNNReal q) ω -
        wienerItoIntegralProcess T Z₂ (Real.toNNReal q) ω =
      wienerItoIntegralProcess T (Z₁ - Z₂) (Real.toNNReal q) ω := by
    refine ae_all_iff.mpr fun q ↦ ?_
    by_cases hq : 0 ≤ q ∧ (q : ℝ) ≤ (T : ℝ)
    · exact (wienerItoIntegralProcess_sub_ae (Real.toNNReal_le_iff_le_coe.mpr hq.2) Z₁ Z₂).mono
        fun ω h _ ↦ h
    · exact ae_of_all _ fun _ h' ↦ absurd h' hq
  have hI_T := wienerItoIntegralProcess_sub_ae (T := T) le_rfl Z₁ Z₂
  have hI_all : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      wienerItoIntegralProcess T Z₁ t ω - wienerItoIntegralProcess T Z₂ t ω =
        wienerItoIntegralProcess T (Z₁ - Z₂) t ω := by
    filter_upwards [hI_cont1, hI_cont2, hI_contd, hI_q, hI_T]
      with ω hc1 hc2 hcd hq hT t ht
    by_cases hT0 : T = 0
    · have : t = T := le_antisymm ht (hT0 ▸ zero_le)
      subst this; exact hT
    · have hTpos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT0)
      have hseq : ∀ n : ℕ, ∃ q : ℚ,
          (q : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) ∧ |(q : ℝ) - (t : ℝ)| < ((n : ℝ) + 1)⁻¹ := fun n ↦ by
        let ε : ℝ := min (((n : ℝ) + 1)⁻¹) (T : ℝ)
        have hε : 0 < ε := lt_min (by positivity) hTpos
        have hlo : max (0 : ℝ) ((t : ℝ) - ε / 2) < min (T : ℝ) ((t : ℝ) + ε / 2) :=
          max_lt (lt_min hTpos (by linarith [t.coe_nonneg]))
            (lt_min (by linarith [NNReal.coe_le_coe.mpr ht]) (by linarith))
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo
        refine ⟨q, ⟨(le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _)⟩, ?_⟩
        rw [abs_lt]
        have hε_le : ε ≤ ((n : ℝ) + 1)⁻¹ := min_le_left _ _
        exact ⟨by linarith [(le_max_right (0 : ℝ) ((t : ℝ) - ε / 2)).trans hq1.le],
               by linarith [hq2.le.trans (min_le_right (T : ℝ) ((t : ℝ) + ε / 2))]⟩
      choose qn hqn_m hqn_d using hseq
      have hqn_lim : Tendsto (fun n ↦ Real.toNNReal (qn n)) atTop (𝓝 t) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [NNReal.dist_eq, Real.coe_toNNReal _ (hqn_m n).1]
        have h2 : ((n : ℝ) + 1)⁻¹ ≤ 1 / ((N : ℝ) + 1) := by rw [one_div]; gcongr
        linarith [hqn_d n]
      have hmem : ∀ n, Real.toNNReal (qn n) ∈ Set.Icc (0 : ℝ≥0) T := fun n ↦
        ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr (hqn_m n).2⟩
      have htin := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hqn_lim
        (Eventually.of_forall hmem)
      have hl := ((hc1.sub hc2) t ⟨zero_le, ht⟩).tendsto.comp htin
      have hr := (hcd t ⟨zero_le, ht⟩).tendsto.comp htin
      have hev : (fun n ↦ wienerItoIntegralProcess T Z₁ (Real.toNNReal (qn n)) ω -
            wienerItoIntegralProcess T Z₂ (Real.toNNReal (qn n)) ω) =
          fun n ↦ wienerItoIntegralProcess T (Z₁ - Z₂) (Real.toNNReal (qn n)) ω := by
        ext n
        exact hq (qn n) ⟨by exact_mod_cast (hqn_m n).1, (hqn_m n).2⟩
      rw [hev] at hl
      exact tendsto_nhds_unique hl hr
  filter_upwards [h1.process_eq, h2.process_eq, h10, h20, hD_all, hI_all]
    with ω hp1 hp2 hi1 hi2 hd hi t ht
  change Y₁ t ω - Y₂ t ω = (Y₁₀ 0 - Y₂₀ 0) +
    wienerDriftProcess T (-(β₁ - β₂)) t ω + wienerItoIntegralProcess T (Z₁ - Z₂) t ω
  rw [hp1 t ht, hp2 t ht, hi1, hi2, hd t ht, ← hi t ht]
  ring

/-! ### 2. `C²_b` test function & unconditional Lipschitz Wiener BSDE comparison -/

/-- Second derivative of the `C²_b` smoothed positive-square test function (`1 ≤ R`). -/
def cmpTestDD (R x : ℝ) : ℝ :=
  2 * min (max x 0) 1 - 2 * min (max (x - R) 0) 1

/-- First derivative of the `C²_b` smoothed positive-square test function (`1 ≤ R`). -/
def cmpTestD (R x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x, cmpTestDD R u

/-- The `C²_b` smoothed positive-square test function (`1 ≤ R`), equal to `cmpLim` on `(-∞, R]`. -/
def cmpTest (R x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x, cmpTestD R u

/-- Pointwise limit `cmpLim = lim_{R → ∞} cmpTest R`: `C²` convex function vanishing iff `x ≤ 0`. -/
def cmpLim (x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if x ≤ 1 then x ^ 3 / 3
  else x ^ 2 - x + 1 / 3

lemma cmpLim_nonneg (x : ℝ) : 0 ≤ cmpLim x := by
  unfold cmpLim
  split_ifs with h1 h2
  · exact le_rfl
  · push_neg at h1; positivity
  · nlinarith

lemma cmpLim_eq_zero_iff (x : ℝ) : cmpLim x = 0 ↔ x ≤ 0 := by
  unfold cmpLim
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · constructor
    · intro h; nlinarith [pow_pos (lt_of_not_ge h1) 3]
    · intro h; exact absurd h h1
  · constructor
    · intro h; nlinarith
    · intro h; exact absurd h h1

lemma continuous_cmpTestDD (R : ℝ) : Continuous (cmpTestDD R) := by
  unfold cmpTestDD; fun_prop

lemma hasDerivAt_cmpTestD (R x : ℝ) : HasDerivAt (cmpTestD R) (cmpTestDD R x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_cmpTestDD R).intervalIntegrable 0 x)
    ((continuous_cmpTestDD R).stronglyMeasurableAtFilter _ _)
    (continuous_cmpTestDD R).continuousAt

lemma continuous_cmpTestD (R : ℝ) : Continuous (cmpTestD R) :=
  Differentiable.continuous fun x ↦ (hasDerivAt_cmpTestD R x).differentiableAt

lemma hasDerivAt_cmpTest (R x : ℝ) : HasDerivAt (cmpTest R) (cmpTestD R x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_cmpTestD R).intervalIntegrable 0 x)
    ((continuous_cmpTestD R).stronglyMeasurableAtFilter _ _)
    (continuous_cmpTestD R).continuousAt

lemma cmpTestDD_eq_piecewise {R : ℝ} (hR : 1 ≤ R) (x : ℝ) :
    cmpTestDD R x =
      if x ≤ 0 then 0
      else if x ≤ 1 then 2 * x
      else if x ≤ R then 2
      else if x ≤ R + 1 then 2 * (1 - (x - R))
      else 0 := by
  unfold cmpTestDD
  by_cases h0 : x ≤ 0
  · simp only [h0, ↓reduceIte, max_eq_right h0, max_eq_right (by linarith : x - R ≤ 0),
      min_eq_left (by norm_num : (0 : ℝ) ≤ 1)]; ring
  · push_neg at h0
    by_cases h1 : x ≤ 1
    · simp only [not_le.mpr h0, ↓reduceIte, h1, max_eq_left h0.le, min_eq_left h1,
        max_eq_right (by linarith : x - R ≤ 0), min_eq_left (by norm_num : (0 : ℝ) ≤ 1)]; ring
    · push_neg at h1
      by_cases hRx : x ≤ R
      · simp only [not_le.mpr h0, not_le.mpr h1, ↓reduceIte, hRx, max_eq_left h0.le,
          min_eq_right h1.le, max_eq_right (by linarith : x - R ≤ 0),
          min_eq_left (by norm_num : (0 : ℝ) ≤ 1)]; ring
      · push_neg at hRx
        by_cases hR1 : x ≤ R + 1
        · simp only [not_le.mpr h0, not_le.mpr h1, not_le.mpr hRx, ↓reduceIte, hR1,
            max_eq_left h0.le, min_eq_right h1.le, max_eq_left (by linarith : 0 ≤ x - R),
            min_eq_left (by linarith : x - R ≤ 1)]; ring
        · push_neg at hR1
          simp only [not_le.mpr h0, not_le.mpr h1, not_le.mpr hRx, not_le.mpr hR1, ↓reduceIte,
            max_eq_left h0.le, min_eq_right h1.le, max_eq_left (by linarith : 0 ≤ x - R),
            min_eq_right (by linarith : 1 ≤ x - R)]; ring

lemma cmpTestD_eq_piecewise {R : ℝ} (hR : 1 ≤ R) (x : ℝ) :
    cmpTestD R x =
      if x ≤ 0 then 0
      else if x ≤ 1 then x ^ 2
      else if x ≤ R then 2 * x - 1
      else if x ≤ R + 1 then (2 * R - 1) + 2 * (x - R) - (x - R) ^ 2
      else 2 * R := by
  have hint_eq (a b : ℝ) (F : ℝ → ℝ)
      (hF : ∀ u ∈ Set.uIcc a b, HasDerivAt F (cmpTestDD R u) u) :
      ∫ u in a..b, cmpTestDD R u = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((continuous_cmpTestDD R).intervalIntegrable a b)
  have hseg0 (y : ℝ) (hy : y ≤ 0) : cmpTestD R y = 0 := by
    unfold cmpTestD
    rw [intervalIntegral.integral_of_ge hy]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
    rw [cmpTestDD_eq_piecewise hR u, if_pos hu.2]
  have hseg1 (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : cmpTestD R y = y ^ 2 := by
    unfold cmpTestD
    have h := hint_eq 0 y (fun u ↦ u ^ 2) fun u hu ↦ by
      rw [Set.uIcc_of_le hy0] at hu
      have hd : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * u) u :=
        (hasDerivAt_pow 2 u).congr_deriv (by ring)
      refine hd.congr_deriv ?_
      rw [cmpTestDD_eq_piecewise hR u]
      by_cases hu0 : u ≤ 0
      · have : u = 0 := le_antisymm hu0 hu.1; subst this; simp
      · simp [hu0, hu.2.trans hy1]
    simpa using h
  have hseg2 (y : ℝ) (hy1 : 1 ≤ y) (hyR : y ≤ R) : cmpTestD R y = 2 * y - 1 := by
    unfold cmpTestD
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_cmpTestDD R).intervalIntegrable 0 1)
      ((continuous_cmpTestDD R).intervalIntegrable 1 y)]
    have h1 : ∫ u in (0 : ℝ)..1, cmpTestDD R u = 1 := by
      simpa [cmpTestD] using hseg1 1 zero_le_one le_rfl
    have h2 : ∫ u in (1 : ℝ)..y, cmpTestDD R u = (2 * y - 1) - (2 * 1 - 1) :=
      hint_eq 1 y (fun u ↦ 2 * u - 1) fun u hu ↦ by
        rw [Set.uIcc_of_le hy1] at hu
        have hd : HasDerivAt (fun z : ℝ ↦ 2 * z - 1) 2 u :=
          (((hasDerivAt_id u).const_mul 2).sub (hasDerivAt_const u 1)).congr_deriv (by ring)
        refine hd.congr_deriv ?_
        rw [cmpTestDD_eq_piecewise hR u]
        by_cases hu1 : u ≤ 1
        · have : u = 1 := le_antisymm hu1 hu.1; subst this; simp
        · simp [show ¬ u ≤ 0 by linarith, hu1, hu.2.trans hyR]
    linarith
  have hseg3 (y : ℝ) (hyR : R ≤ y) (hyR1 : y ≤ R + 1) :
      cmpTestD R y = (2 * R - 1) + 2 * (y - R) - (y - R) ^ 2 := by
    unfold cmpTestD
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_cmpTestDD R).intervalIntegrable 0 R)
      ((continuous_cmpTestDD R).intervalIntegrable R y)]
    have h1 : ∫ u in (0 : ℝ)..R, cmpTestDD R u = 2 * R - 1 := by
      simpa [cmpTestD] using hseg2 R hR le_rfl
    have h2 : ∫ u in R..y, cmpTestDD R u =
        ((2 * R - 1) + 2 * (y - R) - (y - R) ^ 2) -
          ((2 * R - 1) + 2 * (R - R) - (R - R) ^ 2) :=
      hint_eq R y (fun u ↦ (2 * R - 1) + 2 * (u - R) - (u - R) ^ 2) fun u hu ↦ by
        rw [Set.uIcc_of_le hyR] at hu
        have hs : HasDerivAt (fun z ↦ z - R) 1 u := (hasDerivAt_id u).sub (hasDerivAt_const u R)
        have hd : HasDerivAt (fun z ↦ (2 * R - 1) + 2 * (z - R) - (z - R) ^ 2)
            (2 * (1 - (u - R))) u :=
          (((hasDerivAt_const u (2 * R - 1)).add (hs.const_mul 2)).sub (hs.pow 2)).congr_deriv
            (by ring)
        refine hd.congr_deriv ?_
        rw [cmpTestDD_eq_piecewise hR u]
        by_cases huR : u ≤ R
        · have he : u = R := le_antisymm huR hu.1
          rw [he]
          by_cases hR1 : R ≤ 1
          · have hReq : R = 1 := le_antisymm hR1 hR; rw [hReq]; simp
          · simp [show ¬ R ≤ 0 by linarith, hR1]
        · simp [show ¬ u ≤ 0 by linarith, show ¬ u ≤ 1 by linarith, huR, hu.2.trans hyR1]
    linarith
  have hseg4 (y : ℝ) (hyR1 : R + 1 ≤ y) : cmpTestD R y = 2 * R := by
    unfold cmpTestD
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_cmpTestDD R).intervalIntegrable 0 (R + 1))
      ((continuous_cmpTestDD R).intervalIntegrable (R + 1) y)]
    have h1 : ∫ u in (0 : ℝ)..(R + 1), cmpTestDD R u = 2 * R := by
      have := hseg3 (R + 1) (by linarith) le_rfl
      dsimp only [cmpTestD] at this; linarith
    have h2 : ∫ u in (R + 1)..y, cmpTestDD R u = 0 := by
      rw [intervalIntegral.integral_of_le hyR1]
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
      rw [cmpTestDD_eq_piecewise hR u]
      simp [show ¬ u ≤ 0 by linarith [hu.1], show ¬ u ≤ 1 by linarith [hu.1],
        show ¬ u ≤ R by linarith [hu.1], show ¬ u ≤ R + 1 by linarith [hu.1]]
    linarith
  split_ifs with h0 h1 hRx hR1
  · exact hseg0 x h0
  · exact hseg1 x (le_of_not_ge h0) h1
  · exact hseg2 x (le_of_not_ge h1) hRx
  · exact hseg3 x (le_of_not_ge hRx) hR1
  · exact hseg4 x (le_of_not_ge hR1)

lemma cmpTest_eq_piecewise {R : ℝ} (hR : 1 ≤ R) (x : ℝ) :
    cmpTest R x =
      if x ≤ 0 then 0
      else if x ≤ 1 then x ^ 3 / 3
      else if x ≤ R then x ^ 2 - x + 1 / 3
      else if x ≤ R + 1 then
        (R ^ 2 - R + 1 / 3) + (2 * R - 1) * (x - R) + (x - R) ^ 2 - (x - R) ^ 3 / 3
      else 2 * R * x - R ^ 2 - R := by
  have hint_eq (a b : ℝ) (F : ℝ → ℝ)
      (hF : ∀ u ∈ Set.uIcc a b, HasDerivAt F (cmpTestD R u) u) :
      ∫ u in a..b, cmpTestD R u = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((continuous_cmpTestD R).intervalIntegrable a b)
  have hseg0 (y : ℝ) (hy : y ≤ 0) : cmpTest R y = 0 := by
    unfold cmpTest
    rw [intervalIntegral.integral_of_ge hy]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
    rw [cmpTestD_eq_piecewise hR u, if_pos hu.2]
  have hseg1 (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : cmpTest R y = y ^ 3 / 3 := by
    unfold cmpTest
    have h := hint_eq 0 y (fun u ↦ u ^ 3 / 3) fun u hu ↦ by
      rw [Set.uIcc_of_le hy0] at hu
      have hd : HasDerivAt (fun z : ℝ ↦ z ^ 3 / 3) (u ^ 2) u :=
        ((hasDerivAt_pow 3 u).div_const 3).congr_deriv (by ring)
      refine hd.congr_deriv ?_
      rw [cmpTestD_eq_piecewise hR u]
      by_cases hu0 : u ≤ 0
      · have : u = 0 := le_antisymm hu0 hu.1; subst this; simp
      · simp [hu0, hu.2.trans hy1]
    simpa using h
  have hseg2 (y : ℝ) (hy1 : 1 ≤ y) (hyR : y ≤ R) : cmpTest R y = y ^ 2 - y + 1 / 3 := by
    unfold cmpTest
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_cmpTestD R).intervalIntegrable 0 1)
      ((continuous_cmpTestD R).intervalIntegrable 1 y)]
    have h1 : ∫ u in (0 : ℝ)..1, cmpTestD R u = 1 / 3 := by
      simpa [cmpTest] using hseg1 1 zero_le_one le_rfl
    have h2 : ∫ u in (1 : ℝ)..y, cmpTestD R u = (y ^ 2 - y + 1 / 3) - (1 ^ 2 - 1 + 1 / 3) :=
      hint_eq 1 y (fun u ↦ u ^ 2 - u + 1 / 3) fun u hu ↦ by
        rw [Set.uIcc_of_le hy1] at hu
        have hd : HasDerivAt (fun z : ℝ ↦ z ^ 2 - z + 1 / 3) (2 * u - 1) u :=
          (((hasDerivAt_pow 2 u).sub (hasDerivAt_id u)).add
            (hasDerivAt_const u (1 / 3 : ℝ))).congr_deriv (by ring)
        refine hd.congr_deriv ?_
        rw [cmpTestD_eq_piecewise hR u]
        by_cases hu1 : u ≤ 1
        · have : u = 1 := le_antisymm hu1 hu.1; subst this; norm_num
        · simp [show ¬ u ≤ 0 by linarith, hu1, hu.2.trans hyR]
    linarith
  have hseg3 (y : ℝ) (hyR : R ≤ y) (hyR1 : y ≤ R + 1) :
      cmpTest R y =
        (R ^ 2 - R + 1 / 3) + (2 * R - 1) * (y - R) + (y - R) ^ 2 - (y - R) ^ 3 / 3 := by
    unfold cmpTest
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_cmpTestD R).intervalIntegrable 0 R)
      ((continuous_cmpTestD R).intervalIntegrable R y)]
    have h1 : ∫ u in (0 : ℝ)..R, cmpTestD R u = R ^ 2 - R + 1 / 3 := by
      simpa [cmpTest] using hseg2 R hR le_rfl
    have h2 : ∫ u in R..y, cmpTestD R u =
        ((R ^ 2 - R + 1 / 3) + (2 * R - 1) * (y - R) + (y - R) ^ 2 - (y - R) ^ 3 / 3) -
          ((R ^ 2 - R + 1 / 3) + (2 * R - 1) * (R - R) + (R - R) ^ 2 - (R - R) ^ 3 / 3) :=
      hint_eq R y
        (fun u ↦ (R ^ 2 - R + 1 / 3) + (2 * R - 1) * (u - R) + (u - R) ^ 2 - (u - R) ^ 3 / 3)
        fun u hu ↦ by
          rw [Set.uIcc_of_le hyR] at hu
          have hs : HasDerivAt (fun z ↦ z - R) 1 u := (hasDerivAt_id u).sub (hasDerivAt_const u R)
          have hd : HasDerivAt (fun z ↦ (R ^ 2 - R + 1 / 3) + (2 * R - 1) * (z - R) +
              (z - R) ^ 2 - (z - R) ^ 3 / 3) ((2 * R - 1) + 2 * (u - R) - (u - R) ^ 2) u :=
            ((((hasDerivAt_const u (R ^ 2 - R + 1 / 3)).add (hs.const_mul (2 * R - 1))).add
              (hs.pow 2)).sub ((hs.pow 3).div_const 3)).congr_deriv (by ring)
          refine hd.congr_deriv ?_
          rw [cmpTestD_eq_piecewise hR u]
          by_cases huR : u ≤ R
          · have he : u = R := le_antisymm huR hu.1
            rw [he]
            by_cases hR1 : R ≤ 1
            · have hReq : R = 1 := le_antisymm hR1 hR; rw [hReq]; norm_num
            · simp [show ¬ R ≤ 0 by linarith, hR1]
          · simp [show ¬ u ≤ 0 by linarith, show ¬ u ≤ 1 by linarith, huR, hu.2.trans hyR1]
    linarith
  have hseg4 (y : ℝ) (hyR1 : R + 1 ≤ y) : cmpTest R y = 2 * R * y - R ^ 2 - R := by
    unfold cmpTest
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_cmpTestD R).intervalIntegrable 0 (R + 1))
      ((continuous_cmpTestD R).intervalIntegrable (R + 1) y)]
    have h1 : ∫ u in (0 : ℝ)..(R + 1), cmpTestD R u = R ^ 2 + R := by
      have := hseg3 (R + 1) (by linarith) le_rfl
      dsimp only [cmpTest] at this; linarith
    have h2 : ∫ u in (R + 1)..y, cmpTestD R u =
        (2 * R * y - R ^ 2 - R) - (2 * R * (R + 1) - R ^ 2 - R) :=
      hint_eq (R + 1) y (fun u ↦ 2 * R * u - R ^ 2 - R) fun u hu ↦ by
        rw [Set.uIcc_of_le hyR1] at hu
        have hd : HasDerivAt (fun z ↦ 2 * R * z - R ^ 2 - R) (2 * R) u :=
          ((((hasDerivAt_id u).const_mul (2 * R)).sub (hasDerivAt_const u (R ^ 2))).sub
            (hasDerivAt_const u R)).congr_deriv (by ring)
        refine hd.congr_deriv ?_
        rw [cmpTestD_eq_piecewise hR u]
        by_cases huR1 : u ≤ R + 1
        · have he : u = R + 1 := le_antisymm huR1 hu.1
          rw [he]
          simp [show ¬ R + 1 ≤ 0 by linarith, show ¬ R + 1 ≤ 1 by linarith,
            show ¬ R + 1 ≤ R by linarith]; ring
        · simp [show ¬ u ≤ 0 by linarith [hu.1], show ¬ u ≤ 1 by linarith [hu.1],
            show ¬ u ≤ R by linarith [hu.1], huR1]
    linarith
  split_ifs with h0 h1 hRx hR1
  · exact hseg0 x h0
  · exact hseg1 x (le_of_not_ge h0) h1
  · exact hseg2 x (le_of_not_ge h1) hRx
  · exact hseg3 x (le_of_not_ge hRx) hR1
  · exact hseg4 x (le_of_not_ge hR1)

lemma cmpTest_eq_cmpLim_of_le {R x : ℝ} (hR : 1 ≤ R) (h : x ≤ R) : cmpTest R x = cmpLim x := by
  rw [cmpTest_eq_piecewise hR x]; unfold cmpLim
  split_ifs <;> first | rfl | exact absurd h ‹_›

lemma cmpTestDD_bounds {R : ℝ} (hR : 1 ≤ R) (x : ℝ) :
    0 ≤ cmpTestDD R x ∧ cmpTestDD R x ≤ 2 := by
  rw [cmpTestDD_eq_piecewise hR x]
  split_ifs with h0 h1 hRx hR1 <;> constructor <;> linarith

lemma cmpTestD_bounds {R : ℝ} (hR : 1 ≤ R) (x : ℝ) :
    0 ≤ cmpTestD R x ∧ cmpTestD R x ≤ 2 * R ∧ cmpTestD R x ≤ 2 * max x 0 := by
  rw [cmpTestD_eq_piecewise hR x]
  split_ifs with h0 h1 hRx hR1
  · exact ⟨le_rfl, by linarith, by positivity⟩
  · push Not at h0
    refine ⟨sq_nonneg x, by nlinarith, ?_⟩
    rw [max_eq_left h0.le]; nlinarith
  · push Not at h0 h1
    refine ⟨by linarith, by linarith, ?_⟩
    rw [max_eq_left h0.le]; linarith
  · push Not at h0 h1 hRx
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    rw [max_eq_left h0.le]; nlinarith
  · push Not at h0 h1 hRx hR1
    refine ⟨by linarith, le_rfl, ?_⟩
    rw [max_eq_left h0.le]; linarith

lemma cmpTest_bounds {R : ℝ} (hR : 1 ≤ R) (x : ℝ) :
    0 ≤ cmpTest R x ∧ cmpTest R x ≤ (max x 0) ^ 2 := by
  rw [cmpTest_eq_piecewise hR x]
  split_ifs with h0 h1 hRx hR1
  · exact ⟨le_rfl, sq_nonneg _⟩
  · push Not at h0
    rw [max_eq_left h0.le]; exact ⟨by positivity, by nlinarith [sq_nonneg x]⟩
  · push Not at h0 h1
    rw [max_eq_left h0.le]; exact ⟨by nlinarith, by nlinarith⟩
  · push Not at h0 h1 hRx
    rw [max_eq_left h0.le]
    have hu0 : 0 ≤ x - R := by linarith
    have hu1 : x - R ≤ 1 := by linarith
    exact ⟨by nlinarith [sq_nonneg (x - R)], by nlinarith [sq_nonneg (x - R)]⟩
  · push Not at h0 h1 hRx hR1
    rw [max_eq_left h0.le]
    exact ⟨by nlinarith, by nlinarith [sq_nonneg (x - R)]⟩

/-- Key drift-and-diffusion domination for `cmpTest R` on `(-∞, R]` (and exact tail error for
`x > R`). -/
lemma cmpTest_pointwise_drift_le {Ly Lz : ℝ≥0} {R : ℝ} (hR : 1 ≤ R)
    (x z w : ℝ) (hw : 0 < x → w ≤ (Ly : ℝ) * x + (Lz : ℝ) * |z|) :
    cmpTestD R x * w ≤
      (3 * (Ly : ℝ) + (Lz : ℝ) ^ 2) * cmpTest R x + (1 / 2 : ℝ) * cmpTestDD R x * z ^ 2 +
        (if R < x then 2 * (Ly : ℝ) * x ^ 2 + 2 * (Lz : ℝ) * x * |z| else 0) := by
  have hdd_nn := (cmpTestDD_bounds hR x).1
  have hf_nn := (cmpTest_bounds hR x).1
  have hd_nn := (cmpTestD_bounds hR x).1
  by_cases hx0 : x ≤ 0
  · simp [cmpTestD_eq_piecewise hR x, cmpTest_eq_piecewise hR x, cmpTestDD_eq_piecewise hR x,
      hx0, if_neg (by linarith : ¬ R < x)]
  · push Not at hx0
    have hwl : cmpTestD R x * w ≤ cmpTestD R x * ((Ly : ℝ) * x + (Lz : ℝ) * |z|) :=
      mul_le_mul_of_nonneg_left (hw hx0) hd_nn
    by_cases hRx : x ≤ R
    · rw [if_neg (not_lt.mpr hRx), add_zero]
      have h1 : x * cmpTestD R x ≤ 3 * cmpTest R x := by
        rw [cmpTestD_eq_piecewise hR x, cmpTest_eq_piecewise hR x]
        simp only [not_le.mpr hx0, ↓reduceIte, hRx]
        split_ifs with h1' <;> nlinarith [sq_nonneg (x - 1)]
      have h2 : (cmpTestD R x) ^ 2 ≤ 2 * cmpTest R x * cmpTestDD R x := by
        rw [cmpTestD_eq_piecewise hR x, cmpTest_eq_piecewise hR x, cmpTestDD_eq_piecewise hR x]
        simp only [not_le.mpr hx0, ↓reduceIte, hRx]
        split_ifs with h1' <;> nlinarith [pow_nonneg hx0.le 3, sq_nonneg x]
      have hz_term : (Lz : ℝ) * cmpTestD R x * |z| ≤
          (Lz : ℝ) ^ 2 * cmpTest R x + (1 / 2 : ℝ) * cmpTestDD R x * z ^ 2 := by
        by_cases hdd0 : cmpTestDD R x = 0
        · exfalso; rw [cmpTestDD_eq_piecewise hR x] at hdd0
          simp only [not_le.mpr hx0, ↓reduceIte, hRx] at hdd0
          split_ifs at hdd0 <;> linarith
        · have hdd_pos : 0 < cmpTestDD R x := lt_of_le_of_ne hdd_nn (Ne.symm hdd0)
          have hsq := sq_nonneg ((Lz : ℝ) * cmpTestD R x - cmpTestDD R x * |z|)
          have hz2 : |z| ^ 2 = z ^ 2 := sq_abs z
          have hmul : 2 * cmpTestDD R x * ((Lz : ℝ) * cmpTestD R x * |z|) ≤
              (Lz : ℝ) ^ 2 * (cmpTestD R x) ^ 2 + (cmpTestDD R x) ^ 2 * z ^ 2 := by
            nlinarith
          have hmul' : 2 * cmpTestDD R x * ((Lz : ℝ) * cmpTestD R x * |z|) ≤
              2 * cmpTestDD R x * ((Lz : ℝ) ^ 2 * cmpTest R x +
                (1 / 2 : ℝ) * cmpTestDD R x * z ^ 2) := by
            nlinarith [sq_nonneg (Lz : ℝ), h2]
          exact le_of_mul_le_mul_left hmul' (by linarith)
      have hy_term : (Ly : ℝ) * (x * cmpTestD R x) ≤ 3 * (Ly : ℝ) * cmpTest R x := by
        nlinarith [Ly.coe_nonneg, h1]
      linarith
    · push Not at hRx
      rw [if_pos hRx]
      have hd_le : cmpTestD R x ≤ 2 * x := by
        have := (cmpTestD_bounds hR x).2.2
        rwa [max_eq_left hx0.le] at this
      have htail : cmpTestD R x * ((Ly : ℝ) * x + (Lz : ℝ) * |z|) ≤
          2 * (Ly : ℝ) * x ^ 2 + 2 * (Lz : ℝ) * x * |z| := by
        nlinarith [Ly.coe_nonneg, Lz.coe_nonneg, abs_nonneg z, hx0.le]
      have hrhs_nn : 0 ≤ (3 * (Ly : ℝ) + (Lz : ℝ) ^ 2) * cmpTest R x +
          (1 / 2 : ℝ) * cmpTestDD R x * z ^ 2 := by
        nlinarith [Ly.coe_nonneg, Lz.coe_nonneg, sq_nonneg (Lz : ℝ), sq_nonneg z, hf_nn, hdd_nn]
      linarith

/-- **Unconditional Lipschitz Wiener BSDE Comparison Theorem**
(El Karoui, Peng, and Quenez 1997, Theorem 2.2; [pardouxpeng1990]).
If `(Y₁, Z₁, β₁, Y₁₀)` solves `(f₁, ξ₁)` and `(Y₂, Z₂, β₂, Y₂₀)` solves `(f₂, ξ₂)` with `f₁`
Lipschitz `(Ly, Lz)`, `ξ₁ ≤ ξ₂` a.s., and `f₁(s, ω, Y₂, Z₂) ≤ f₂(s, ω, Y₂, Z₂)` a.e. on
`trimMeasureT T`, then **`Y₁ t ω ≤ Y₂ t ω` for ALL `t ≤ T` almost surely**! -/
@[main_result, cite pardouxpeng1990
  "Comparison theorem for Lipschitz Wiener BSDEs (El Karoui–Peng–Quenez 1997, Thm. 2.2)"
  (relation := adapted)]
theorem wiener_bsde_comparison {T Ly Lz : ℝ≥0}
    {f₁ f₂ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ₁ ξ₂ : C(ℝ≥0, ℝ) → ℝ}
    {Y₁ Y₂ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {Z₁ Z₂ β₁ β₂ : PredictableL2 wienerMeasure wienerFiltration T}
    {Y₁₀ Y₂₀ : C(ℝ≥0, ℝ) → ℝ}
    (hf₁_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f₁ t ω y₁ z₁ - f₁ t ω y₂ z₂| ≤ (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    (h1 : IsWienerBSDESolution T f₁ ξ₁ Y₁ Z₁ β₁ Y₁₀)
    (h2 : IsWienerBSDESolution T f₂ ξ₂ Y₂ Z₂ β₂ Y₂₀)
    (hξ_le : ∀ᵐ ω ∂wienerMeasure, ξ₁ ω ≤ ξ₂ ω)
    (hf_le : ∀ᵐ z ∂(trimMeasureT (μ := wienerMeasure) T wienerFiltration),
      f₁ z.1 z.2 (Y₂ z.1 z.2) (Z₂ z) ≤ f₂ z.1 z.2 (Y₂ z.1 z.2) (Z₂ z)) :
    ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, Y₁ t ω ≤ Y₂ t ω := by
  let x₀ : ℝ := Y₁₀ 0 - Y₂₀ 0
  let Δβ : PredictableL2 wienerMeasure wienerFiltration T := -(β₁ - β₂)
  let ΔZ : PredictableL2 wienerMeasure wienerFiltration T := Z₁ - Z₂
  let X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := wienerItoProcess T x₀ Δβ ΔZ
  let μT := timeMeasureT T
  have hX_eq := bsde_diff_eq_wienerItoProcess_all h1 h2
  have hX_mem : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ X z.1 z.2) 2 (μT.prod wienerMeasure) :=
    memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      (memLp_trim_of_ito_process T (Y₀ := fun _ ↦ x₀) stronglyMeasurable_const
        (memLp_const x₀) Δβ ΔZ)
  have hΔβ_mem := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp Δβ)
  have hΔZ_mem := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp ΔZ)
  -- `X_t` in `L²` for every `t ≤ T` with a uniform bound `M`.
  have hX_sq_le (t : ℝ≥0) (ht : t ≤ T) :
      Integrable (fun ω ↦ (X t ω) ^ 2) wienerMeasure ∧
      ∫ ω, (X t ω) ^ 2 ∂wienerMeasure ≤
        3 * (x₀ ^ 2 + (T : ℝ) * ‖Δβ‖ ^ 2 + ‖ΔZ‖ ^ 2) := by
    have hD_int : Integrable (fun ω ↦ (wienerDriftProcess T Δβ t ω) ^ 2) wienerMeasure := by
      have h1' := MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
        T ContinuousMap.measurable_eval Δβ
      have hsm : StronglyMeasurable (fun ω ↦ wienerDriftProcess T Δβ t ω) :=
        ((MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
          T ContinuousMap.measurable_eval Δβ).stronglyAdapted t).mono (wienerFiltration.le t)
      have hdom : Integrable
          (fun ω ↦ (t : ℝ) * ∫ s in Set.Ioc 0 t, (Δβ (s, ω)) ^ 2 ∂brownianTimeMeasure)
          wienerMeasure :=
        ((hΔβ_mem.integrable_sq.mono_measure (Measure.prod_mono
          (by rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T ht]
              exact Measure.restrict_le_self) le_rfl)).integral_prod_right).const_mul (t : ℝ)
      refine hdom.mono' (hsm.aestronglyMeasurable.pow 2) ?_
      filter_upwards [h1', hΔβ_mem.integrable_sq.prod_left_ae,
        (hΔβ_mem.integrable one_le_two).prod_left_ae] with ω hall hsq hl
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hall t ht]
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h0 | hpos
      · rw [← h0]; simp
      · have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast hpos
        have hI2 : Integrable (fun r ↦ (Δβ (r, ω)) ^ 2)
            (brownianTimeMeasure.restrict (Set.Ioc 0 t)) := by
          rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T ht]; exact hsq.restrict
        have hI1 : Integrable (fun r ↦ Δβ (r, ω))
            (brownianTimeMeasure.restrict (Set.Ioc 0 t)) := by
          rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T ht]; exact hl.restrict
        let s1 := ∫ r in Set.Ioc 0 t, Δβ (r, ω) ∂brownianTimeMeasure
        let c := s1 / (t : ℝ)
        have hbt : brownianTimeMeasure (Set.Ioc (0 : ℝ≥0) t) = ENNReal.ofReal (t : ℝ) := by
          rw [show brownianTimeMeasure = MathFin.ItoIntegralL2.timeMeasure from rfl,
            MathFin.ItoIntegralL2.timeMeasure_Ioc]; simp
        have hmeas : (brownianTimeMeasure.restrict (Set.Ioc 0 t)).real Set.univ = (t : ℝ) := by
          simp [Measure.real, hbt]
        have : IsFiniteMeasure (brownianTimeMeasure.restrict (Set.Ioc 0 t)) := ⟨by simp [hbt]⟩
        have hvar : 0 ≤ ∫ r in Set.Ioc 0 t, (Δβ (r, ω) - c) ^ 2 ∂brownianTimeMeasure :=
          integral_nonneg fun _ ↦ sq_nonneg _
        have hexp : ∫ r in Set.Ioc 0 t, (Δβ (r, ω) - c) ^ 2 ∂brownianTimeMeasure =
            (∫ r in Set.Ioc 0 t, (Δβ (r, ω)) ^ 2 ∂brownianTimeMeasure) - 2 * c * s1 +
              (t : ℝ) * c ^ 2 := by
          have hrew : (fun r : ℝ≥0 ↦ (Δβ (r, ω) - c) ^ 2) =
              fun r ↦ ((Δβ (r, ω)) ^ 2 - (2 * c) * Δβ (r, ω)) + c ^ 2 := by ext r; ring
          rw [hrew, integral_add (hI2.sub (hI1.const_mul _)) (integrable_const _),
            integral_sub hI2 (hI1.const_mul _), integral_const_mul,
            integral_const, smul_eq_mul, hmeas]
        have : 2 * c * s1 - (t : ℝ) * c ^ 2 = s1 ^ 2 / (t : ℝ) := by
          dsimp only [c]; field_simp [ht_pos.ne']; ring
        have hge : 0 ≤ (∫ r in Set.Ioc 0 t, (Δβ (r, ω)) ^ 2 ∂brownianTimeMeasure) -
            s1 ^ 2 / (t : ℝ) := by linarith
        have := mul_le_mul_of_nonneg_left (sub_nonneg.mp hge) ht_pos.le
        field_simp [ht_pos.ne'] at this; linarith
    have hI_mem : MemLp (wienerItoIntegralProcess T ΔZ t) 2 wienerMeasure :=
      (Lp.memLp (wienerItoIntegralAt T t ΔZ)).ae_eq
        (wienerItoIntegralProcess_modification T ΔZ ht).symm
    have hD_mem : MemLp (wienerDriftProcess T Δβ t) 2 wienerMeasure :=
      (memLp_two_iff_integrable_sq
        (((MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
          T ContinuousMap.measurable_eval Δβ).stronglyAdapted t).mono
          (wienerFiltration.le t)).aestronglyMeasurable).mpr hD_int
    have hXt_mem : MemLp (X t) 2 wienerMeasure :=
      ((memLp_const x₀).add hD_mem).add hI_mem
    have hD_bd : ∫ ω, (wienerDriftProcess T Δβ t ω) ^ 2 ∂wienerMeasure ≤
        (T : ℝ) * ‖Δβ‖ ^ 2 := by
      have h1' := MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
        T ContinuousMap.measurable_eval Δβ
      have hdom : Integrable
          (fun ω ↦ (T : ℝ) * ∫ s in Set.Ioc 0 T, (Δβ (s, ω)) ^ 2 ∂brownianTimeMeasure)
          wienerMeasure :=
        (hΔβ_mem.integrable_sq.integral_prod_right).const_mul (T : ℝ)
      have hpt : (fun ω ↦ (wienerDriftProcess T Δβ t ω) ^ 2) ≤ᵐ[wienerMeasure]
          fun ω ↦ (T : ℝ) * ∫ s in Set.Ioc 0 T, (Δβ (s, ω)) ^ 2 ∂brownianTimeMeasure := by
        filter_upwards [h1', hΔβ_mem.integrable_sq.prod_left_ae,
          (hΔβ_mem.integrable one_le_two).prod_left_ae] with ω hall hsq hl
        dsimp only; rw [hall t ht]
        have hI2T : Integrable (fun r ↦ (Δβ (r, ω)) ^ 2)
            (brownianTimeMeasure.restrict (Set.Ioc 0 T)) := hsq
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h0 | hpos
        · rw [← h0]; simp; positivity
        · have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast hpos
          have hI2 : Integrable (fun r ↦ (Δβ (r, ω)) ^ 2)
              (brownianTimeMeasure.restrict (Set.Ioc 0 t)) :=
            hI2T.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl)
          have hI1 : Integrable (fun r ↦ Δβ (r, ω))
              (brownianTimeMeasure.restrict (Set.Ioc 0 t)) := by
            rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T ht]; exact hl.restrict
          let s1 := ∫ r in Set.Ioc 0 t, Δβ (r, ω) ∂brownianTimeMeasure
          let c := s1 / (t : ℝ)
          have hbt : brownianTimeMeasure (Set.Ioc (0 : ℝ≥0) t) = ENNReal.ofReal (t : ℝ) := by
            rw [show brownianTimeMeasure = MathFin.ItoIntegralL2.timeMeasure from rfl,
              MathFin.ItoIntegralL2.timeMeasure_Ioc]; simp
          have hmeas : (brownianTimeMeasure.restrict (Set.Ioc 0 t)).real Set.univ = (t : ℝ) := by
            simp [Measure.real, hbt]
          have : IsFiniteMeasure (brownianTimeMeasure.restrict (Set.Ioc 0 t)) := ⟨by simp [hbt]⟩
          have hvar : 0 ≤ ∫ r in Set.Ioc 0 t, (Δβ (r, ω) - c) ^ 2 ∂brownianTimeMeasure :=
            integral_nonneg fun _ ↦ sq_nonneg _
          have hexp : ∫ r in Set.Ioc 0 t, (Δβ (r, ω) - c) ^ 2 ∂brownianTimeMeasure =
              (∫ r in Set.Ioc 0 t, (Δβ (r, ω)) ^ 2 ∂brownianTimeMeasure) - 2 * c * s1 +
                (t : ℝ) * c ^ 2 := by
            have hrew : (fun r : ℝ≥0 ↦ (Δβ (r, ω) - c) ^ 2) =
                fun r ↦ ((Δβ (r, ω)) ^ 2 - (2 * c) * Δβ (r, ω)) + c ^ 2 := by ext r; ring
            rw [hrew, integral_add (hI2.sub (hI1.const_mul _)) (integrable_const _),
              integral_sub hI2 (hI1.const_mul _), integral_const_mul,
              integral_const, smul_eq_mul, hmeas]
          have : 2 * c * s1 - (t : ℝ) * c ^ 2 = s1 ^ 2 / (t : ℝ) := by
            dsimp only [c]; field_simp [ht_pos.ne']; ring
          have hcs : s1 ^ 2 ≤ (t : ℝ) * ∫ r in Set.Ioc 0 t, (Δβ (r, ω)) ^ 2
              ∂brownianTimeMeasure := by
            have hge : 0 ≤ (∫ r in Set.Ioc 0 t, (Δβ (r, ω)) ^ 2 ∂brownianTimeMeasure) -
                s1 ^ 2 / (t : ℝ) := by linarith
            have := mul_le_mul_of_nonneg_left (sub_nonneg.mp hge) ht_pos.le
            field_simp [ht_pos.ne'] at this; linarith
          have hmono := setIntegral_mono_set hI2T (ae_of_all _ fun _ ↦ sq_nonneg _)
            (Eventually.of_forall (Set.Ioc_subset_Ioc_right ht))
          have hnn : 0 ≤ ∫ r in Set.Ioc 0 T, (Δβ (r, ω)) ^ 2 ∂brownianTimeMeasure :=
            integral_nonneg fun _ ↦ sq_nonneg _
          exact hcs.trans (mul_le_mul (NNReal.coe_le_coe.mpr ht) hmono
            (integral_nonneg fun _ ↦ sq_nonneg _) T.coe_nonneg)
      refine (integral_mono_ae hD_int hdom hpt).trans_eq ?_
      rw [integral_const_mul]; congr 1
      have hsq_eq : ∫ ω, ∫ s in Set.Ioc 0 T, (Δβ (s, ω)) ^ 2 ∂brownianTimeMeasure ∂wienerMeasure =
          ∫ p, (Δβ p) ^ 2 ∂(μT.prod wienerMeasure) := by
        rw [integral_prod_symm _ hΔβ_mem.integrable_sq]; rfl
      rw [hsq_eq, ← integral_trim wienerFiltration.predictable_le_prod
        ((Lp.stronglyMeasurable Δβ).pow 2)]
      have hnorm : ‖Δβ‖ ^ 2 = ∫ p, (Δβ p) ^ 2 ∂(trimMeasureT (μ := wienerMeasure) T
          wienerFiltration) := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [sq_abs])
      exact hnorm.symm
    have hI_bd : ∫ ω, (wienerItoIntegralProcess T ΔZ t ω) ^ 2 ∂wienerMeasure ≤ ‖ΔZ‖ ^ 2 :=
      wienerItoIntegralProcess_second_moment_le T ΔZ ht
    refine ⟨hXt_mem.integrable_sq, ?_⟩
    have hpt3 : ∀ ω, (X t ω) ^ 2 ≤ 3 * (x₀ ^ 2 + (wienerDriftProcess T Δβ t ω) ^ 2 +
        (wienerItoIntegralProcess T ΔZ t ω) ^ 2) := fun ω ↦ by
      change (x₀ + wienerDriftProcess T Δβ t ω + wienerItoIntegralProcess T ΔZ t ω) ^ 2 ≤ _
      nlinarith [sq_nonneg (x₀ - wienerDriftProcess T Δβ t ω),
        sq_nonneg (x₀ - wienerItoIntegralProcess T ΔZ t ω),
        sq_nonneg (wienerDriftProcess T Δβ t ω - wienerItoIntegralProcess T ΔZ t ω)]
    calc ∫ ω, (X t ω) ^ 2 ∂wienerMeasure
        ≤ ∫ ω, 3 * (x₀ ^ 2 + (wienerDriftProcess T Δβ t ω) ^ 2 +
            (wienerItoIntegralProcess T ΔZ t ω) ^ 2) ∂wienerMeasure :=
          integral_mono hXt_mem.integrable_sq
            (((integrable_const _).add hD_int).add hI_mem.integrable_sq |>.const_mul 3) hpt3
      _ = 3 * (x₀ ^ 2 + (∫ ω, (wienerDriftProcess T Δβ t ω) ^ 2 ∂wienerMeasure) +
            (∫ ω, (wienerItoIntegralProcess T ΔZ t ω) ^ 2 ∂wienerMeasure)) := by
          rw [integral_const_mul,
            integral_add ((integrable_const _).add hD_int) hI_mem.integrable_sq,
            integral_add (integrable_const _) hD_int, integral_const]; simp
      _ ≤ 3 * (x₀ ^ 2 + (T : ℝ) * ‖Δβ‖ ^ 2 + ‖ΔZ‖ ^ 2) := by linarith
  -- Driver upper bound `Δβ` on `{X > 0}`: `-Δβ = β₁ - β₂ ≤ Ly * X + Lz * |ΔZ|` a.e.
  have hdrv_pos : ∀ᵐ z ∂(μT.prod wienerMeasure),
      0 < X z.1 z.2 → -Δβ z ≤ (Ly : ℝ) * X z.1 z.2 + (Lz : ℝ) * |ΔZ z| := by
    have hX_ae : ∀ᵐ z ∂(μT.prod wienerMeasure), Y₁ z.1 z.2 - Y₂ z.1 z.2 = X z.1 z.2 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
        Measure.quasiMeasurePreserving_snd.ae hX_eq] with z hz hxz
      exact hxz z.1 hz.2
    have hb1 := ae_of_ae_trim wienerFiltration.predictable_le_prod h1.driver_ae
    have hb2 := ae_of_ae_trim wienerFiltration.predictable_le_prod h2.driver_ae
    have hfl := ae_of_ae_trim wienerFiltration.predictable_le_prod hf_le
    have hdn := ae_of_ae_trim wienerFiltration.predictable_le_prod
      (by filter_upwards [Lp.coeFn_neg (β₁ - β₂), Lp.coeFn_sub β₁ β₂] with z hn hs
          rw [hn, Pi.neg_apply, hs, Pi.sub_apply] :
        (⇑Δβ : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ) =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
          fun z ↦ -(β₁ z - β₂ z))
    have hdz := ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_sub Z₁ Z₂)
    filter_upwards [hb1, hb2, hfl, hdn, hdz, hX_ae] with z h1z h2z hfz hnz hzz hXz hxpos
    have hneg : -Δβ z = β₁ z - β₂ z := by linarith
    rw [hneg, h1z, h2z]
    have hlip := hf₁_lip z.1 z.2 (Y₁ z.1 z.2) (Y₂ z.1 z.2) (Z₁ z) (Z₂ z)
    have : f₁ z.1 z.2 (Y₁ z.1 z.2) (Z₁ z) - f₂ z.1 z.2 (Y₂ z.1 z.2) (Z₂ z) ≤
        f₁ z.1 z.2 (Y₁ z.1 z.2) (Z₁ z) - f₁ z.1 z.2 (Y₂ z.1 z.2) (Z₂ z) := by linarith
    have habs := (le_abs_self _).trans hlip
    rw [hXz, abs_of_pos hxpos, ← hzz] at habs
    linarith
  -- Step 2: Apply `wiener_ito_spatial_subinterval` to `cmpTest R` for every `R ≥ 1` and `t ≤ T`.
  let K : ℝ := 3 * (Ly : ℝ) + (Lz : ℝ) ^ 2
  have hK_nn : 0 ≤ K := by positivity
  let tail : ℝ → ℝ≥0 × C(ℝ≥0, ℝ) → ℝ := fun R z ↦
    if R < X z.1 z.2 then 2 * (Ly : ℝ) * (X z.1 z.2) ^ 2 + 2 * (Lz : ℝ) * X z.1 z.2 * |ΔZ z|
    else 0
  have hdom_tail_int : Integrable
      (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        2 * (Ly : ℝ) * (X z.1 z.2) ^ 2 + 2 * (Lz : ℝ) * |X z.1 z.2| * |ΔZ z|)
      (μT.prod wienerMeasure) := by
    have hX2 : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (X z.1 z.2) ^ 2) (μT.prod wienerMeasure) :=
      hX_mem.integrable_sq
    have hXZ : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ |X z.1 z.2| * |ΔZ z|)
        (μT.prod wienerMeasure) := by
      have hm := (hX_mem.integrable_mul hΔZ_mem).norm
      exact hm.congr (ae_of_all _ fun z ↦ by
        simp [Real.norm_eq_abs, abs_mul])
    exact (hX2.const_mul (2 * (Ly : ℝ))).add (hXZ.const_mul (2 * (Lz : ℝ)))
      |>.congr (ae_of_all _ fun z ↦ by ring)
  have hineq_R (R : ℝ) (hR : 1 ≤ R) (t : ℝ≥0) (ht : t ≤ T) :
      ∫ ω, cmpTest R (X t ω) ∂wienerMeasure ≤
        K * (∫ s in Set.Ioc t T,
              (∫ ω, cmpTest R (X s ω) ∂wienerMeasure) ∂brownianTimeMeasure) +
          ∫ z in Set.Ioc t T ×ˢ (Set.univ : Set C(ℝ≥0, ℝ)), tail R z
            ∂(brownianTimeMeasure.prod wienerMeasure) := by
    have hX_pred : IsStronglyPredictable wienerFiltration X :=
      wienerItoProcess_predictable T x₀ Δβ ΔZ
    have hΓ_mem : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ cmpTestD R (X z.1 z.2) * ΔZ z) 2
        (trimMeasureT (μ := wienerMeasure) T wienerFiltration) := by
      have hsm : StronglyMeasurable[wienerFiltration.predictable]
          (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ cmpTestD R (X z.1 z.2) * ΔZ z) :=
        ((continuous_cmpTestD R).comp_stronglyMeasurable hX_pred).mul (Lp.stronglyMeasurable ΔZ)
      refine ((Lp.memLp ΔZ).const_mul (2 * R)).mono' hsm.aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      have hb := cmpTestD_bounds hR (X z.1 z.2)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by linarith : 0 ≤ 2 * R)]
      exact mul_le_mul_of_nonneg_right hb.2.1 (abs_nonneg _)
    let Γ : PredictableL2 wienerMeasure wienerFiltration T := hΓ_mem.toLp _
    have hΓ_ae : ⇑Γ =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
        fun z ↦ cmpTestD R (X z.1 z.2) * ΔZ z := hΓ_mem.coeFn_toLp
    have hIto := wiener_ito_spatial_subinterval ht le_rfl x₀ Δβ ΔZ
      (hasDerivAt_cmpTest R) (hasDerivAt_cmpTestD R) (continuous_cmpTestDD R)
      (fun x ↦ by have hb := cmpTestD_bounds hR x; rw [abs_of_nonneg hb.1]; exact hb.2.1)
      (fun x ↦ by have hb := cmpTestDD_bounds hR x; rw [abs_of_nonneg hb.1]; exact hb.2)
      Γ hΓ_ae
    have hT_zero : ∀ᵐ ω ∂wienerMeasure, cmpTest R (X T ω) = 0 := by
      filter_upwards [hX_eq, h1.terminal_ae, h2.terminal_ae, hξ_le] with ω hx ht1 ht2 hle
      have hXT : X T ω ≤ 0 := by rw [← hx T le_rfl, ht1, ht2]; linarith
      rw [cmpTest_eq_piecewise hR (X T ω), if_pos hXT]
    have hdrift_sub_int : Integrable
        (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
          cmpTestD R (X z.1 z.2) * Δβ z + (1 / 2 : ℝ) * (cmpTestDD R (X z.1 z.2) * (ΔZ z) ^ 2))
        ((brownianTimeMeasure.restrict (Set.Ioc t T)).prod wienerMeasure) := by
      have hle_m : brownianTimeMeasure.restrict (Set.Ioc t T) ≤ μT :=
        Measure.restrict_mono (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ t)) le_rfl
      have h1' : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ cmpTestD R (X z.1 z.2) * Δβ z)
          (μT.prod wienerMeasure) :=
        ((hΔβ_mem.integrable one_le_two).const_mul (2 * R)).mono'
          (((continuous_cmpTestD R).comp_stronglyMeasurable
            (hX_pred.mono wienerFiltration.predictable_le_prod)).mul
            ((Lp.stronglyMeasurable Δβ).mono wienerFiltration.predictable_le_prod)
            ).aestronglyMeasurable (ae_of_all _ fun z ↦ by
            have hb := cmpTestD_bounds hR (X z.1 z.2)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1]
            exact mul_le_mul_of_nonneg_right hb.2.1 (abs_nonneg _))
      have h2' : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
          (1 / 2 : ℝ) * (cmpTestDD R (X z.1 z.2) * (ΔZ z) ^ 2))
          (μT.prod wienerMeasure) :=
        hΔZ_mem.integrable_sq.mono'
          (aestronglyMeasurable_const.mul
            (((continuous_cmpTestDD R).comp_stronglyMeasurable
              (hX_pred.mono wienerFiltration.predictable_le_prod)).aestronglyMeasurable.mul
              (((Lp.stronglyMeasurable ΔZ).mono wienerFiltration.predictable_le_prod
                ).aestronglyMeasurable.pow 2)))
          (ae_of_all _ fun z ↦ by
            have hb := cmpTestDD_bounds hR (X z.1 z.2)
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _)]
            nlinarith [sq_nonneg (ΔZ z), hb.2])
      exact (h1'.add h2').mono_measure (Measure.prod_mono hle_m le_rfl)
    have hM_zero : ∫ ω, wienerItoIntegral T (wienerBandIntegrand T t T Γ) ω ∂wienerMeasure = 0 :=
      wienerItoIntegral_integral_eq_zero T _
    have hM_int : Integrable (wienerItoIntegral T (wienerBandIntegrand T t T Γ)) wienerMeasure :=
      (Lp.memLp _).integrable one_le_two
    have hI_int : Integrable (fun ω ↦ ∫ s in Set.Ioc t T,
        (cmpTestD R (X s ω) * Δβ (s, ω) +
          (1 / 2 : ℝ) * (cmpTestDD R (X s ω) * (ΔZ (s, ω)) ^ 2)) ∂brownianTimeMeasure)
        wienerMeasure := hdrift_sub_int.integral_prod_right
    have heq_exp : ∫ ω, cmpTest R (X t ω) ∂wienerMeasure =
        ∫ ω, (∫ s in Set.Ioc t T,
          (cmpTestD R (X s ω) * (-Δβ (s, ω)) -
            (1 / 2 : ℝ) * (cmpTestDD R (X s ω) * (ΔZ (s, ω)) ^ 2)) ∂brownianTimeMeasure)
          ∂wienerMeasure := by
      have hae_eq : (fun ω ↦ cmpTest R (X t ω)) =ᵐ[wienerMeasure] fun ω ↦
          -(wienerItoIntegral T (wienerBandIntegrand T t T Γ) ω) -
            ∫ s in Set.Ioc t T,
              (cmpTestD R (X s ω) * Δβ (s, ω) +
                (1 / 2 : ℝ) * (cmpTestDD R (X s ω) * (ΔZ (s, ω)) ^ 2)) ∂brownianTimeMeasure := by
        filter_upwards [hIto, hT_zero] with ω hi hT0
        rw [hT0] at hi; linarith
      rw [integral_congr_ae hae_eq]
      have hsub := integral_sub (μ := wienerMeasure)
        (f := fun ω ↦ -(wienerItoIntegral T (wienerBandIntegrand T t T Γ) ω))
        hM_int.neg hI_int
      rw [hsub, integral_neg, hM_zero, neg_zero, zero_sub, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      rw [← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun s ↦ by ring)
    rw [heq_exp]
    have hle_m : brownianTimeMeasure.restrict (Set.Ioc t T) ≤ μT :=
      Measure.restrict_mono (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ t)) le_rfl
    have hlhs_prod : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        cmpTestD R (X z.1 z.2) * (-Δβ z) - (1 / 2 : ℝ) * (cmpTestDD R (X z.1 z.2) * (ΔZ z) ^ 2))
        ((brownianTimeMeasure.restrict (Set.Ioc t T)).prod wienerMeasure) :=
      hdrift_sub_int.neg.congr (ae_of_all _ fun z ↦ by ring)
    have hf_prod : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ cmpTest R (X z.1 z.2))
        ((brownianTimeMeasure.restrict (Set.Ioc t T)).prod wienerMeasure) :=
      (hX_mem.integrable_sq.mono_measure (Measure.prod_mono hle_m le_rfl)).mono'
        ((Differentiable.continuous fun x ↦ (hasDerivAt_cmpTest R x).differentiableAt
          ).comp_stronglyMeasurable (hX_pred.mono wienerFiltration.predictable_le_prod)
          ).aestronglyMeasurable (ae_of_all _ fun z ↦ by
          have hb := cmpTest_bounds hR (X z.1 z.2)
          rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
          exact hb.2.trans (by
            rcases le_total 0 (X z.1 z.2) with h | h
            · rw [max_eq_left h]
            · rw [max_eq_right h]; simp [sq_nonneg]))
    have htail_prod : Integrable (tail R)
        ((brownianTimeMeasure.restrict (Set.Ioc t T)).prod wienerMeasure) := by
      refine (hdom_tail_int.mono_measure (Measure.prod_mono hle_m le_rfl)).mono' ?_ ?_
      · exact (Measurable.ite
          (measurableSet_lt measurable_const (hX_pred.mono wienerFiltration.predictable_le_prod
            ).measurable)
          ((measurable_const.mul ((hX_pred.mono wienerFiltration.predictable_le_prod
            ).measurable.pow_const 2)).add
            ((measurable_const.mul (hX_pred.mono wienerFiltration.predictable_le_prod).measurable
              ).mul ((Lp.stronglyMeasurable ΔZ).mono wienerFiltration.predictable_le_prod
              ).measurable.abs))
          measurable_const).aestronglyMeasurable
      · exact ae_of_all _ fun z ↦ by
          dsimp only [tail]
          split_ifs with hx
          · have hxpos : 0 < X z.1 z.2 := by linarith
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos hxpos]
          · simp; positivity
    rw [← integral_prod_symm _ hlhs_prod]
    calc ∫ z, (cmpTestD R (X z.1 z.2) * (-Δβ z) -
            (1 / 2 : ℝ) * (cmpTestDD R (X z.1 z.2) * (ΔZ z) ^ 2))
            ∂((brownianTimeMeasure.restrict (Set.Ioc t T)).prod wienerMeasure)
        ≤ ∫ z, (K * cmpTest R (X z.1 z.2) + tail R z)
            ∂((brownianTimeMeasure.restrict (Set.Ioc t T)).prod wienerMeasure) := by
          refine integral_mono_ae hlhs_prod ((hf_prod.const_mul K).add htail_prod) ?_
          filter_upwards [hdrv_pos.filter_mono (Measure.prod_mono hle_m le_rfl)] with z hz
          have hpt := cmpTest_pointwise_drift_le (Ly := Ly) (Lz := Lz) hR
            (X z.1 z.2) (ΔZ z) (-Δβ z) hz
          dsimp only [K, tail]; linarith
      _ = K * (∫ s in Set.Ioc t T, (∫ ω, cmpTest R (X s ω) ∂wienerMeasure) ∂brownianTimeMeasure) +
            ∫ z in Set.Ioc t T ×ˢ (Set.univ : Set C(ℝ≥0, ℝ)), tail R z
              ∂(brownianTimeMeasure.prod wienerMeasure) := by
          rw [integral_add (hf_prod.const_mul K) htail_prod, integral_const_mul,
            integral_prod _ hf_prod]
          congr 2
          rw [Measure.prod_restrict, Measure.restrict_univ]
  -- Step 3: Let `R → ∞` via DCT to get `φ t ≤ K * ∫_t^T φ s ds`.
  let φ : ℝ≥0 → ℝ := fun t ↦ ∫ ω, cmpLim (X t ω) ∂wienerMeasure
  have hφ_ineq (t : ℝ≥0) (ht : t ≤ T) :
      φ t ≤ K * ∫ s in Set.Ioc t T, φ s ∂brownianTimeMeasure := by
    have hX_pred := wienerItoProcess_predictable T x₀ Δβ ΔZ
    have hlim_lhs : Tendsto (fun n : ℕ ↦ ∫ ω, cmpTest ((n : ℝ) + 1) (X t ω) ∂wienerMeasure)
        atTop (𝓝 (φ t)) := by
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ (X t ω) ^ 2)
        (fun n ↦ ((Differentiable.continuous fun x ↦
          (hasDerivAt_cmpTest ((n : ℝ) + 1) x).differentiableAt
          ).comp_stronglyMeasurable (hX_pred.stronglyAdapted t)).mono
          (wienerFiltration.le t) |>.aestronglyMeasurable)
        (hX_sq_le t ht).1
        (fun n ↦ ae_of_all _ fun ω ↦ by
          have hb := cmpTest_bounds (by linarith [Nat.cast_nonneg (α := ℝ) n]) (X t ω)
          rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
          exact hb.2.trans (by
            rcases le_total 0 (X t ω) with h | h
            · rw [max_eq_left h]
            · rw [max_eq_right h]; simp [sq_nonneg]))
        (ae_of_all _ fun ω ↦ tendsto_atTop_of_eventually_const
          (i₀ := Nat.ceil (X t ω)) fun n hn ↦ by
            refine cmpTest_eq_cmpLim_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) ?_
            have : X t ω ≤ (Nat.ceil (X t ω) : ℝ) := Nat.le_ceil _
            have : (Nat.ceil (X t ω) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            linarith)
    have hcont_lim : Continuous cmpLim := continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_cmpTest (max x 1 + 1) x).continuousAt.congr (by
        filter_upwards [Iio_mem_nhds (by linarith [le_max_left x 1] : x < max x 1 + 1)]
          with y hy
        exact (cmpTest_eq_cmpLim_of_le (by linarith [le_max_right x 1]) hy.le).symm)
    have hle_m : brownianTimeMeasure.restrict (Set.Ioc t T) ≤ μT :=
      Measure.restrict_mono (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ t)) le_rfl
    have hlim_mid : Tendsto (fun n : ℕ ↦
        ∫ s in Set.Ioc t T,
          (∫ ω, cmpTest ((n : ℝ) + 1) (X s ω) ∂wienerMeasure) ∂brownianTimeMeasure)
        atTop (𝓝 (∫ s in Set.Ioc t T, φ s ∂brownianTimeMeasure)) := by
      have hprod_lim : Tendsto (fun n : ℕ ↦
          ∫ z, cmpTest ((n : ℝ) + 1) (X z.1 z.2)
            ∂((brownianTimeMeasure.restrict (Set.Ioc t T)).prod wienerMeasure))
          atTop (𝓝 (∫ z, cmpLim (X z.1 z.2)
            ∂((brownianTimeMeasure.restrict (Set.Ioc t T)).prod wienerMeasure))) := by
        refine tendsto_integral_of_dominated_convergence (fun z ↦ (X z.1 z.2) ^ 2)
          (fun n ↦ ((Differentiable.continuous fun x ↦
            (hasDerivAt_cmpTest ((n : ℝ) + 1) x).differentiableAt
            ).comp_stronglyMeasurable (hX_pred.mono wienerFiltration.predictable_le_prod)
            ).aestronglyMeasurable)
          (hX_mem.integrable_sq.mono_measure (Measure.prod_mono hle_m le_rfl))
          (fun n ↦ ae_of_all _ fun z ↦ by
            have hb := cmpTest_bounds (by linarith [Nat.cast_nonneg (α := ℝ) n]) (X z.1 z.2)
            rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
            exact hb.2.trans (by
              rcases le_total 0 (X z.1 z.2) with h | h
              · rw [max_eq_left h]
              · rw [max_eq_right h]; simp [sq_nonneg]))
          (ae_of_all _ fun z ↦ tendsto_atTop_of_eventually_const
            (i₀ := Nat.ceil (X z.1 z.2)) fun n hn ↦
              cmpTest_eq_cmpLim_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by
                linarith [Nat.le_ceil (X z.1 z.2), Nat.cast_le (α := ℝ).mpr hn]))
      have hcon_n (n : ℕ) :
          ∫ s in Set.Ioc t T, (∫ ω, cmpTest ((n : ℝ) + 1) (X s ω) ∂wienerMeasure)
            ∂brownianTimeMeasure =
          ∫ z, cmpTest ((n : ℝ) + 1) (X z.1 z.2)
            ∂((brownianTimeMeasure.restrict (Set.Ioc t T)).prod wienerMeasure) := by
        refine (integral_prod _ ?_).symm
        exact (hX_mem.integrable_sq.mono_measure (Measure.prod_mono hle_m le_rfl)).mono'
          ((Differentiable.continuous fun x ↦
            (hasDerivAt_cmpTest ((n : ℝ) + 1) x).differentiableAt
            ).comp_stronglyMeasurable (hX_pred.mono wienerFiltration.predictable_le_prod)
            ).aestronglyMeasurable (ae_of_all _ fun z ↦ by
            have hb := cmpTest_bounds (by linarith [Nat.cast_nonneg (α := ℝ) n]) (X z.1 z.2)
            rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
            exact hb.2.trans (by
              rcases le_total 0 (X z.1 z.2) with h | h
              · rw [max_eq_left h]
              · rw [max_eq_right h]; simp [sq_nonneg]))
      have hcon_lim :
          ∫ s in Set.Ioc t T, φ s ∂brownianTimeMeasure =
          ∫ z, cmpLim (X z.1 z.2)
            ∂((brownianTimeMeasure.restrict (Set.Ioc t T)).prod wienerMeasure) := by
        refine (integral_prod _ ?_).symm
        exact (hX_mem.integrable_sq.mono_measure (Measure.prod_mono hle_m le_rfl)).mono'
          (hcont_lim.comp_stronglyMeasurable
            (hX_pred.mono wienerFiltration.predictable_le_prod)).aestronglyMeasurable
          (ae_of_all _ fun z ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (cmpLim_nonneg _)]
            rw [← cmpTest_eq_cmpLim_of_le (le_max_right (X z.1 z.2) 1) (le_max_left _ _)]
            have hb := cmpTest_bounds (le_max_right (X z.1 z.2) 1) (X z.1 z.2)
            exact hb.2.trans (by
              rcases le_total 0 (X z.1 z.2) with h | h
              · rw [max_eq_left h]
              · rw [max_eq_right h]; simp [sq_nonneg]))
      simpa only [hcon_n, hcon_lim] using hprod_lim
    have hlim_tail : Tendsto (fun n : ℕ ↦
        ∫ z in Set.Ioc t T ×ˢ (Set.univ : Set C(ℝ≥0, ℝ)), tail ((n : ℝ) + 1) z
          ∂(brownianTimeMeasure.prod wienerMeasure)) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _z, (0 : ℝ) ∂((brownianTimeMeasure.restrict (Set.Ioc t T)).prod
          wienerMeasure) := by simp
      have heq_m (n : ℕ) :
          ∫ z in Set.Ioc t T ×ˢ (Set.univ : Set C(ℝ≥0, ℝ)), tail ((n : ℝ) + 1) z
            ∂(brownianTimeMeasure.prod wienerMeasure) =
          ∫ z, tail ((n : ℝ) + 1) z
            ∂((brownianTimeMeasure.restrict (Set.Ioc t T)).prod wienerMeasure) := by
        rw [← Measure.restrict_univ (μ := wienerMeasure), ← Measure.prod_restrict,
          Measure.restrict_univ]
      simp_rw [heq_m]; rw [h0]
      refine tendsto_integral_of_dominated_convergence
        (fun z ↦ 2 * (Ly : ℝ) * (X z.1 z.2) ^ 2 + 2 * (Lz : ℝ) * |X z.1 z.2| * |ΔZ z|)
        (fun n ↦ (Measurable.ite
          (measurableSet_lt measurable_const (hX_pred.mono wienerFiltration.predictable_le_prod
            ).measurable)
          (((measurable_const.mul ((hX_pred.mono wienerFiltration.predictable_le_prod
            ).measurable.pow_const 2)).add
            ((measurable_const.mul (hX_pred.mono wienerFiltration.predictable_le_prod).measurable
              ).mul ((Lp.stronglyMeasurable ΔZ).mono wienerFiltration.predictable_le_prod
              ).measurable.abs)))
          measurable_const).aestronglyMeasurable)
        (hdom_tail_int.mono_measure (Measure.prod_mono hle_m le_rfl))
        (fun n ↦ ae_of_all _ fun z ↦ by
          dsimp only [tail]
          split_ifs with hx
          · have hxpos : 0 < X z.1 z.2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos hxpos]
          · simp; positivity)
        (ae_of_all _ fun z ↦ tendsto_atTop_of_eventually_const
          (i₀ := Nat.ceil (X z.1 z.2)) fun n hn ↦ by
            dsimp only [tail]
            rw [if_neg (by linarith [Nat.le_ceil (X z.1 z.2), Nat.cast_le (α := ℝ).mpr hn])])
    exact le_of_tendsto_of_tendsto hlim_lhs ((hlim_mid.const_mul K).add hlim_tail |>.trans
      (by simp)) (Eventually.of_forall fun n ↦
        hineq_R ((n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n]) t ht)
  -- Step 4: Backward Grönwall (`integral_gronwall_le` on `ψ s := φ (Real.toNNReal (T - s))`).
  have hcont_lim : Continuous cmpLim := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_cmpTest (max x 1 + 1) x).continuousAt.congr (by
      filter_upwards [Iio_mem_nhds (by linarith [le_max_left x 1] : x < max x 1 + 1)]
        with y hy
      exact (cmpTest_eq_cmpLim_of_le (by linarith [le_max_right x 1]) hy.le).symm)
  let M : ℝ := 3 * (x₀ ^ 2 + (T : ℝ) * ‖Δβ‖ ^ 2 + ‖ΔZ‖ ^ 2)
  let ψ : ℝ → ℝ := fun s ↦ φ (Real.toNNReal ((T : ℝ) - s))
  have hφ_bdd (t : ℝ≥0) (ht : t ≤ T) : φ t ≤ M := by
    refine (integral_mono ?_ (hX_sq_le t ht).1 fun ω ↦ ?_).trans (hX_sq_le t ht).2
    · exact (hX_sq_le t ht).1.mono'
        ((hcont_lim.comp_stronglyMeasurable
          ((wienerItoProcess_predictable T x₀ Δβ ΔZ).stronglyAdapted t)).mono
          (wienerFiltration.le t)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (cmpLim_nonneg _),
            ← cmpTest_eq_cmpLim_of_le (le_max_right (X t ω) 1) (le_max_left _ _)]
          have hb := cmpTest_bounds (le_max_right (X t ω) 1) (X t ω)
          exact hb.2.trans (by
            rcases le_total 0 (X t ω) with h | h
            · rw [max_eq_left h]
            · rw [max_eq_right h]; simp [sq_nonneg]))
    · rw [← cmpTest_eq_cmpLim_of_le (le_max_right (X t ω) 1) (le_max_left _ _)]
      have hb := cmpTest_bounds (le_max_right (X t ω) 1) (X t ω)
      exact hb.2.trans (by
        rcases le_total 0 (X t ω) with h | h
        · rw [max_eq_left h]
        · rw [max_eq_right h]; simp [sq_nonneg])
  have hφ_int : IntegrableOn φ (Set.Ioc 0 T) brownianTimeMeasure := by
    have hprod : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ cmpLim (X z.1 z.2))
        (μT.prod wienerMeasure) :=
      hX_mem.integrable_sq.mono'
        (hcont_lim.comp_stronglyMeasurable
          ((wienerItoProcess_predictable T x₀ Δβ ΔZ).mono wienerFiltration.predictable_le_prod)
          ).aestronglyMeasurable (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (cmpLim_nonneg _),
            ← cmpTest_eq_cmpLim_of_le (le_max_right (X z.1 z.2) 1) (le_max_left _ _)]
          have hb := cmpTest_bounds (le_max_right (X z.1 z.2) 1) (X z.1 z.2)
          exact hb.2.trans (by
            rcases le_total 0 (X z.1 z.2) with h | h
            · rw [max_eq_left h]
            · rw [max_eq_right h]; simp [sq_nonneg]))
    exact hprod.integral_prod_left
  have hψ_change (t : ℝ≥0) (ht : t ≤ T) :
      ∫ u in Set.Ioc 0 ((T : ℝ) - (t : ℝ)), ψ u ∂volume =
        ∫ s in Set.Ioc t T, φ s ∂brownianTimeMeasure := by
    have h1' : ∫ u in Set.Ioc 0 ((T : ℝ) - (t : ℝ)), ψ u ∂volume =
        ∫ s in Set.Ioc (t : ℝ) (T : ℝ), φ (Real.toNNReal s) ∂volume := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun s ↦ φ (Real.toNNReal s)) (T : ℝ) (a := 0) (b := (T : ℝ) - (t : ℝ))
      rw [intervalIntegral.integral_of_le (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht)),
        show (T : ℝ) - ((T : ℝ) - (t : ℝ)) = (t : ℝ) by ring, sub_zero,
        intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr ht)] at hsub
      exact hsub
    rw [h1']
    have h2' := timeMeasure_integral_Ioc t T (fun r : ℝ ↦ φ (Real.toNNReal r))
    rw [← h2']
    exact integral_congr_ae (ae_of_all _ fun s ↦ by simp)
  have hψ_int : IntegrableOn ψ (Set.Ioc 0 (T : ℝ)) volume := by
    have hφ_real : IntegrableOn (fun r : ℝ ↦ φ (Real.toNNReal r))
        (Set.Ioc (0 : ℝ) (T : ℝ)) volume := by
      have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) brownianTimeMeasure =
          volume.restrict (Set.range ((↑) : ℝ≥0 → ℝ)) := by
        rw [show brownianTimeMeasure = MathFin.ItoIntegralL2.timeMeasure from rfl,
          MathFin.ItoIntegralL2.timeMeasure, measurableEmbedding_nnrealCoe.map_comap]
      have hsub : Set.Ioc (0 : ℝ) (T : ℝ) ⊆ Set.range ((↑) : ℝ≥0 → ℝ) :=
        fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
      have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (T : ℝ) = Set.Ioc (0 : ℝ≥0) T := by
        ext r; simp only [Set.mem_preimage, Set.mem_Ioc, NNReal.coe_pos, NNReal.coe_le_coe]
      have h := (measurableEmbedding_nnrealCoe.integrableOn_map_iff (s := Set.Ioc (0 : ℝ) (T : ℝ))
        (f := fun r : ℝ ↦ φ (Real.toNNReal r))).mpr
        (by rw [hpre]; exact hφ_int.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioc)
      rwa [hmap, Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub] at h
    have hmp : MeasurePreserving (fun u : ℝ ↦ (T : ℝ) - u) volume volume :=
      Measure.measurePreserving_sub_left volume (T : ℝ)
    have hpre : (fun u : ℝ ↦ (T : ℝ) - u) ⁻¹' Set.Ioc (0 : ℝ) (T : ℝ) =
        Set.Ico (0 : ℝ) (T : ℝ) := by
      ext u; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]; constructor <;> intro ⟨h1, h2⟩ <;>
        exact ⟨by linarith, by linarith⟩
    have hIco : IntegrableOn ψ (Set.Ico (0 : ℝ) (T : ℝ)) volume := by
      have hi := hmp.integrableOn_comp_preimage (Homeomorph.subLeft (T : ℝ)).measurableEmbedding
        (s := Set.Ioc (0 : ℝ) (T : ℝ)) (f := fun r : ℝ ↦ φ (Real.toNNReal r)) |>.mpr hφ_real
      rwa [hpre] at hi
    exact hIco.congr_set_ae Ico_ae_eq_Ioc.symm
  have hψ_zero : ∀ u ∈ Set.Icc (0 : ℝ) (T : ℝ), ψ u ≤ 0 := fun u hu ↦ by
    have hgr := integral_gronwall_le (T := (T : ℝ)) (A := 0) (K := K) (M := M)
      le_rfl hK_nn hψ_int
      (fun s hs ↦ hφ_bdd _ (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hs.1])))
      (fun s hs ↦ by
        simp only [zero_add]
        have ht : Real.toNNReal ((T : ℝ) - s) ≤ T :=
          Real.toNNReal_le_iff_le_coe.mpr (by linarith [hs.1])
        have hstep := hφ_ineq _ ht
        have heq_sub : (T : ℝ) - (Real.toNNReal ((T : ℝ) - s) : ℝ) = s := by
          rw [Real.coe_toNNReal _ (by linarith [hs.2])]; ring
        have hc := hψ_change _ ht
        rw [heq_sub] at hc
        rwa [hc])
      u hu
    simpa using hgr
  -- Step 5: `φ t = 0` gives `Y₁ t ≤ Y₂ t` a.s. for each `t`, then continuity on `ℚ ∩ [0, T]`.
  have hpt_ae (t : ℝ≥0) (ht : t ≤ T) : ∀ᵐ ω ∂wienerMeasure, Y₁ t ω ≤ Y₂ t ω := by
    have hφ0 : ∫ ω, cmpLim (X t ω) ∂wienerMeasure = 0 := by
      have hle := hψ_zero ((T : ℝ) - (t : ℝ))
        ⟨sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht), by linarith [t.coe_nonneg]⟩
      have heq : ψ ((T : ℝ) - (t : ℝ)) = φ t := by
        dsimp only [ψ]; congr 1
        rw [show (T : ℝ) - ((T : ℝ) - (t : ℝ)) = (t : ℝ) by ring, Real.toNNReal_coe]
      rw [heq] at hle
      exact le_antisymm hle (integral_nonneg fun _ ↦ cmpLim_nonneg _)
    have hcl_int : Integrable (fun ω ↦ cmpLim (X t ω)) wienerMeasure :=
      (hX_sq_le t ht).1.mono'
        ((hcont_lim.comp_stronglyMeasurable
          ((wienerItoProcess_predictable T x₀ Δβ ΔZ).stronglyAdapted t)).mono
          (wienerFiltration.le t)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (cmpLim_nonneg _),
            ← cmpTest_eq_cmpLim_of_le (le_max_right (X t ω) 1) (le_max_left _ _)]
          have hb := cmpTest_bounds (le_max_right (X t ω) 1) (X t ω)
          exact hb.2.trans (by
            rcases le_total 0 (X t ω) with h | h
            · rw [max_eq_left h]
            · rw [max_eq_right h]; simp [sq_nonneg]))
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ cmpLim_nonneg _) hcl_int).mp hφ0
    filter_upwards [hae0, hX_eq] with ω hω hxe
    have hle0 : X t ω ≤ 0 := (cmpLim_eq_zero_iff _).mp hω
    linarith [hxe t ht]
  have hq_all : ∀ᵐ ω ∂wienerMeasure, ∀ q : ℚ, (0 ≤ q ∧ (q : ℝ) ≤ (T : ℝ)) →
      Y₁ (Real.toNNReal q) ω ≤ Y₂ (Real.toNNReal q) ω :=
    ae_all_iff.mpr fun q ↦ by
      by_cases hq : 0 ≤ q ∧ (q : ℝ) ≤ (T : ℝ)
      · exact (hpt_ae _ (Real.toNNReal_le_iff_le_coe.mpr hq.2)).mono fun _ h _ ↦ h
      · exact ae_of_all _ fun _ h' ↦ absurd h' hq
  filter_upwards [h1.ae_continuousOn, h2.ae_continuousOn, hq_all, hpt_ae T le_rfl]
    with ω hc1 hc2 hq hT t ht
  by_cases hT0 : T = 0
  · have : t = T := le_antisymm ht (hT0 ▸ zero_le); subst this; exact hT
  · have hTpos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT0)
    have hseq : ∀ n : ℕ, ∃ q : ℚ,
        (q : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) ∧ |(q : ℝ) - (t : ℝ)| < ((n : ℝ) + 1)⁻¹ := fun n ↦ by
      let ε : ℝ := min (((n : ℝ) + 1)⁻¹) (T : ℝ)
      have hε : 0 < ε := lt_min (by positivity) hTpos
      have hlo : max (0 : ℝ) ((t : ℝ) - ε / 2) < min (T : ℝ) ((t : ℝ) + ε / 2) :=
        max_lt (lt_min hTpos (by linarith [t.coe_nonneg]))
          (lt_min (by linarith [NNReal.coe_le_coe.mpr ht]) (by linarith))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo
      refine ⟨q, ⟨(le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _)⟩, ?_⟩
      rw [abs_lt]
      have hε_le : ε ≤ ((n : ℝ) + 1)⁻¹ := min_le_left _ _
      exact ⟨by linarith [(le_max_right (0 : ℝ) ((t : ℝ) - ε / 2)).trans hq1.le],
             by linarith [hq2.le.trans (min_le_right (T : ℝ) ((t : ℝ) + ε / 2))]⟩
    choose qn hqn_m hqn_d using hseq
    have hqn_lim : Tendsto (fun n ↦ Real.toNNReal (qn n)) atTop (𝓝 t) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [NNReal.dist_eq, Real.coe_toNNReal _ (hqn_m n).1]
      have h2 : ((n : ℝ) + 1)⁻¹ ≤ 1 / ((N : ℝ) + 1) := by rw [one_div]; gcongr
      linarith [hqn_d n]
    have hmem : ∀ n, Real.toNNReal (qn n) ∈ Set.Icc (0 : ℝ≥0) T := fun n ↦
      ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr (hqn_m n).2⟩
    have htin := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hqn_lim
      (Eventually.of_forall hmem)
    have hlim := ((hc2.sub hc1) t ⟨zero_le, ht⟩).tendsto.comp htin
    have hnn : ∀ n, 0 ≤ Y₂ (Real.toNNReal (qn n)) ω - Y₁ (Real.toNNReal (qn n)) ω := fun n ↦
      sub_nonneg.mpr (hq (qn n) ⟨by exact_mod_cast (hqn_m n).1, (hqn_m n).2⟩)
    exact sub_nonneg.mp (ge_of_tendsto hlim (Eventually.of_forall hnn))

/-- **Monotonicity of the penalized Wiener BSDE sequence** (`Y_unpen ≤ Y_n ≤ Y_{n+1}` on `[0, T]`
a.s.), deduced unconditionally from `wiener_bsde_comparison`. -/
theorem penalized_sequence_monotone {T Ly Lz : ℝ≥0}
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {S : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {Y : ℕ → ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {Z β : ℕ → PredictableL2 wienerMeasure wienerFiltration T}
    {Y₀ : ℕ → C(ℝ≥0, ℝ) → ℝ}
    (hf_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f t ω y₁ z₁ - f t ω y₂ z₂| ≤ (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    (hsol : ∀ n : ℕ, IsWienerBSDESolution T (penalizedDriver f S n) ξ (Y n) (Z n) (β n) (Y₀ n)) :
    ∀ {m n : ℕ}, m ≤ n → ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, Y m t ω ≤ Y n t ω := fun {m n} hmn ↦
  wiener_bsde_comparison (penalizedDriver_lipschitz (S := S) m hf_lip) (hsol m) (hsol n)
    (ae_of_all _ fun _ ↦ le_rfl)
    (ae_of_all _ fun z ↦ penalizedDriver_mono_nat f S hmn z.1 z.2 (Y n z.1 z.2) (Z n z))

/-! ### 3. Unconditional reflected BSDE when unpenalized BSDE dominates `S` -/

/-- **Unconditional construction when the unpenalized BSDE stays above the obstacle:**
for any Lipschitz driver `f`, terminal data `ξ ∈ L²`, and obstacle `S` dominated by the
unique unpenalized Wiener BSDE solution `Y`, `IsReflectedWienerBSDESolution` holds with `K = 0`. -/
theorem exists_reflected_wiener_bsde_of_dom {T Ly Lz : ℝ≥0}
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {S : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hf_meas : ∀ y z,
      StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ f p.1 p.2 y z))
    (hf_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f t ω y₁ z₁ - f t ω y₂ z₂| ≤ (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    (hf0 : MemLp (fun p ↦ f p.1 p.2 0 0) 2
      (trimMeasureT (μ := wienerMeasure) T wienerFiltration))
    (hξ_meas : StronglyMeasurable[wienerFiltration T] ξ)
    (hξ_mem : MemLp ξ 2 wienerMeasure)
    (hdom : ∀ Y Z β Y₀, IsWienerBSDESolution T f ξ Y Z β Y₀ →
      ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, S t ω ≤ Y t ω) :
    ∃ Y Z β Y₀, IsReflectedWienerBSDESolution T f ξ S Y Z β Y₀ (fun _ _ ↦ 0) := by
  obtain ⟨⟨Y, Z, β, Y₀, hsol, _⟩, _⟩ :=
    existsUnique_wiener_bsde hf_meas hf_lip hf0 hξ_meas hξ_mem
  exact ⟨Y, Z, β, Y₀,
    ReflectedBSDE.IsWienerBSDESolution.toReflected_of_ge hsol (hdom Y Z β Y₀ hsol)⟩

/-! ### 4. Sharpness of terminal compatibility `S_T ≤ ξ` (exact penalized backward ODE) -/

/-- Exact closed-form solution of the penalized backward ODE
`y_n'(t) = -n * max (c - y_n(t)) 0`, `y_n(T) = 0` (`c > 0`):
`y_n(t) = c * (1 - exp(-n * (T - t)))`. -/
def detPenalizedY (c T : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  c * (1 - Real.exp (-(n : ℝ) * (T - t)))

/-- Exact closed-form push process of the penalized backward ODE:
`K_n(t) = n * ∫₀ᵗ max (c - y_n(s)) 0 ds = c * (exp(-n * (T - t)) - exp(-n * T))`. -/
def detPenalizedK (c T : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  c * (Real.exp (-(n : ℝ) * (T - t)) - Real.exp (-(n : ℝ) * T))

/-- **Exact penalized ODE verification, strict monotonicity & terminal-jump counterexample:**
For any `c > 0` and `T > 0`:
1. `detPenalizedY c T n` solves `y_n'(t) = -n * max (c - y_n(t)) 0` with `y_n(T) = 0`.
2. **Strict monotonicity:** `y_n(t) < y_{n+1}(t) < c` for every `t < T`.
3. **Uniform push bound:** `0 ≤ K_n(T) ≤ c` for all `n : ℕ` with `K_n(0) = 0`.
4. **Terminal discontinuity:** for every `t < T`, `y_n(t) → c` and `K_n(t) → 0`, while
   `y_n(T) = 0` and `K_n(T) → c > 0` — proving terminal compatibility `S_T ≤ ξ` is
   strictly indispensable for continuity of the limiting Skorokhod push `K`! -/
@[main_result, cite karatzasshreve1991
  "Exact penalized backward ODE showing necessity of S_T ≤ ξ for continuity of K"
  (relation := adapted)]
theorem det_penalized_ode_and_jump {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    (∀ n : ℕ, detPenalizedY c T n T = 0 ∧
      ∀ t ≤ T, HasDerivAt (detPenalizedY c T n)
        (-(n : ℝ) * max (c - detPenalizedY c T n t) 0) t) ∧
    (∀ n : ℕ, ∀ t < T,
      detPenalizedY c T n t < detPenalizedY c T (n + 1) t ∧
      detPenalizedY c T (n + 1) t < c) ∧
    (∀ n : ℕ, detPenalizedK c T n 0 = 0 ∧ 0 ≤ detPenalizedK c T n T ∧
      detPenalizedK c T n T ≤ c) ∧
    (∀ t < T, Tendsto (fun n : ℕ ↦ detPenalizedY c T n t) atTop (𝓝 c) ∧
      Tendsto (fun n : ℕ ↦ detPenalizedK c T n t) atTop (𝓝 0)) ∧
    Tendsto (fun n : ℕ ↦ detPenalizedK c T n T) atTop (𝓝 c) := by
  have hode : ∀ n : ℕ, detPenalizedY c T n T = 0 ∧
      ∀ t ≤ T, HasDerivAt (detPenalizedY c T n)
        (-(n : ℝ) * max (c - detPenalizedY c T n t) 0) t := fun n ↦ by
    refine ⟨by simp [detPenalizedY], fun t ht ↦ ?_⟩
    have hlin : HasDerivAt (fun s : ℝ ↦ -(n : ℝ) * (T - s)) (n : ℝ) t :=
      (((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul (-(n : ℝ))).congr_deriv
        (by ring)
    have hd := ((hasDerivAt_const t (1 : ℝ)).sub hlin.exp).const_mul c
    refine hd.congr_deriv ?_
    have hdiff : c - detPenalizedY c T n t = c * Real.exp (-(n : ℝ) * (T - t)) := by
      unfold detPenalizedY; ring
    have hnn : 0 ≤ c - detPenalizedY c T n t := by rw [hdiff]; positivity
    rw [max_eq_left hnn, hdiff]; ring
  have hmono : ∀ n : ℕ, ∀ t < T,
      detPenalizedY c T n t < detPenalizedY c T (n + 1) t ∧
      detPenalizedY c T (n + 1) t < c := fun n t ht ↦ by
    have hdt : 0 < T - t := sub_pos.mpr ht
    have hlt_exp : Real.exp (-((n + 1 : ℕ) : ℝ) * (T - t)) <
        Real.exp (-(n : ℝ) * (T - t)) :=
      Real.exp_lt_exp.mpr (by push_cast; nlinarith)
    have hpos_exp : 0 < Real.exp (-((n + 1 : ℕ) : ℝ) * (T - t)) := Real.exp_pos _
    unfold detPenalizedY
    exact ⟨by nlinarith, by nlinarith⟩
  have hKbd : ∀ n : ℕ, detPenalizedK c T n 0 = 0 ∧ 0 ≤ detPenalizedK c T n T ∧
      detPenalizedK c T n T ≤ c := fun n ↦ by
    refine ⟨by simp [detPenalizedK], ?_, ?_⟩
    · unfold detPenalizedK
      simp only [sub_self, mul_zero, Real.exp_zero]
      have : Real.exp (-(n : ℝ) * T) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) hT.le)
      nlinarith
    · unfold detPenalizedK
      simp only [sub_self, mul_zero, Real.exp_zero]
      have : 0 ≤ Real.exp (-(n : ℝ) * T) := (Real.exp_pos _).le
      nlinarith
  have hdecay : ∀ d : ℝ, 0 < d →
      Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * d)) atTop (𝓝 0) := fun d hd ↦
    Real.tendsto_exp_atBot.comp
      ((tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_mul_const hd)
  have hlim_int : ∀ t < T, Tendsto (fun n : ℕ ↦ detPenalizedY c T n t) atTop (𝓝 c) ∧
      Tendsto (fun n : ℕ ↦ detPenalizedK c T n t) atTop (𝓝 0) := fun t ht ↦ by
    have hd1 := hdecay (T - t) (sub_pos.mpr ht)
    have hd2 := hdecay T hT
    exact ⟨by
      simpa [detPenalizedY] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hd1).const_mul c,
      by simpa [detPenalizedK] using (hd1.sub hd2).const_mul c⟩
  have hlim_T : Tendsto (fun n : ℕ ↦ detPenalizedK c T n T) atTop (𝓝 c) := by
    have hd2 := hdecay T hT
    simpa [detPenalizedK] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hd2).const_mul c
  exact ⟨hode, hmono, hKbd, hlim_int, hlim_T⟩

end OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEExistence
