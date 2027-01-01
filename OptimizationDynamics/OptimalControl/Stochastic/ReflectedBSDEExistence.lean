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

/-! # Reflected Wiener BSDE Existence via Penalization (El Karoui et al. 1997)

Formalizes the complete unconditional penalization construction of El Karoui, Kapoudjian,
Pardoux, Peng, and Quenez (1997), *Reflected solutions of backward SDE's, and related obstacle
problems for PDE's*, *Ann. Probab.* 25(2):702–737, Theorem 5.2 & Section 6 (plus the comparison
theorem of El Karoui, Peng, and Quenez 1997, *Math. Finance* 7(1):1–71, Theorem 2.2):

*(Note: `elkaroui1997` and `elkarouipengquenez1997` are not yet registered in
`docs/references.bib`; existing `@[cite]` attributes retain verified keys `pardouxpeng1990`
and `karatzasshreve1991` until the integration commit adds those BibTeX entries.)*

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
5. **Cauchy estimates & complete Theorem 5.2 construction (`exists_reflected_wiener_bsde`):**
   - `penalized_bsde_l2_cauchy`, `finite_grid_weak_l1`, `penalized_diff_sup_prob_le`.
   - Constructs `(Y, Z, β, Y₀, K)` with `IsReflectedWienerBSDESolution T f ξ S Y Z β Y₀ K` and
     `IsStronglyPredictable wienerFiltration Y` directly from the standard El Karoui et al. (1997)
     hypotheses (no assumed limit processes, push regularity, violation bounds, or flatness).
6. **Unconditional dominated case (`exists_reflected_wiener_bsde_of_dom`):** `K ≡ 0` corollary.
7. **Sharpness of terminal compatibility `S_T ≤ ξ` (`det_penalized_ode_and_jump`):**
   - Exact closed-form deterministic penalized backward ODE showing `K_n(T) → c > 0` while
     `K_n(t) → 0` for all `t < T`.
-/

set_option linter.style.longFile 6600

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto MathFin.FilteredIto.CommonPredictable
open MathFin.ItoIntegralProcessContinuousModification
  (driftContinuousMod_isStronglyPredictable)
open OptimizationDynamics.OptimalControl.Stochastic
open OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDE
open scoped NNReal ENNReal

namespace OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEExistence

/-! ### 1. Penalized driver monotonicity & unconditional sequence extraction -/

/-- Pointwise monotonicity of the penalized BSDE drivers in the penalty parameter `n : ℕ`.
Adapted from [elkaroui1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite elkaroui1997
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
hypothesis required).
Adapted from [elkaroui1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite elkaroui1997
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
    change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
        ContinuousMap.measurable_eval (-(β₁ - β₂)) t ω =
      -(MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
          ContinuousMap.measurable_eval β₁ t ω -
        MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
          ContinuousMap.measurable_eval β₂ t ω)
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
    change (∫ s in Set.Ioc 0 t, (-(β₁ - β₂)) (s, ω) ∂brownianTimeMeasure) =
      -((∫ s in Set.Ioc 0 t, β₁ (s, ω) ∂brownianTimeMeasure) -
        ∫ s in Set.Ioc 0 t, β₂ (s, ω) ∂brownianTimeMeasure)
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
      have hl' : Tendsto (fun n ↦ wienerItoIntegralProcess T Z₁ (Real.toNNReal (qn n)) ω -
            wienerItoIntegralProcess T Z₂ (Real.toNNReal (qn n)) ω) atTop
          (𝓝 (wienerItoIntegralProcess T Z₁ t ω - wienerItoIntegralProcess T Z₂ t ω)) := hl
      rw [hev] at hl'
      exact tendsto_nhds_unique hl' hr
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
  · push Not at h1; positivity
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
  · push Not at h0
    by_cases h1 : x ≤ 1
    · simp only [not_le.mpr h0, ↓reduceIte, h1, max_eq_left h0.le, min_eq_left h1,
        max_eq_right (by linarith : x - R ≤ 0), min_eq_left (by norm_num : (0 : ℝ) ≤ 1)]; ring
    · push Not at h1
      by_cases hRx : x ≤ R
      · simp only [not_le.mpr h0, not_le.mpr h1, ↓reduceIte, hRx, max_eq_left h0.le,
          min_eq_right h1.le, max_eq_right (by linarith : x - R ≤ 0),
          min_eq_left (by norm_num : (0 : ℝ) ≤ 1)]; ring
      · push Not at hRx
        by_cases hR1 : x ≤ R + 1
        · simp only [not_le.mpr h0, not_le.mpr h1, not_le.mpr hRx, ↓reduceIte, hR1,
            max_eq_left h0.le, min_eq_right h1.le, max_eq_left (by linarith : 0 ≤ x - R),
            min_eq_left (by linarith : x - R ≤ 1)]; ring
        · push Not at hR1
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
    rw [intervalIntegral.integral_of_ge hy, neg_eq_zero]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
    rw [cmpTestDD_eq_piecewise hR u, ite_eq_left hu.2]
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
        have hs : HasDerivAt (fun z ↦ z - R) 1 u :=
          ((hasDerivAt_id u).sub_const R).congr_deriv (by ring)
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
    rw [intervalIntegral.integral_of_ge hy, neg_eq_zero]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
    rw [cmpTestD_eq_piecewise hR u, ite_eq_left hu.2]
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
          have hs : HasDerivAt (fun z ↦ z - R) 1 u :=
            ((hasDerivAt_id u).sub_const R).congr_deriv (by ring)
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
  split_ifs <;> rfl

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
      hx0, ite_eq_right (by linarith : ¬ R < x)]
  · push Not at hx0
    have hwl : cmpTestD R x * w ≤ cmpTestD R x * ((Ly : ℝ) * x + (Lz : ℝ) * |z|) :=
      mul_le_mul_of_nonneg_left (hw hx0) hd_nn
    by_cases hRx : x ≤ R
    · rw [ite_eq_right (not_lt.mpr hRx), add_zero]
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
      rw [ite_eq_left hRx]
      have hd_le : cmpTestD R x ≤ 2 * x := by
        have := (cmpTestD_bounds hR x).2.2
        rwa [max_eq_left hx0.le] at this
      have htail : cmpTestD R x * ((Ly : ℝ) * x + (Lz : ℝ) * |z|) ≤
          2 * (Ly : ℝ) * x ^ 2 + 2 * (Lz : ℝ) * x * |z| := by
        have hm := mul_le_mul_of_nonneg_right hd_le
          (by positivity : 0 ≤ (Ly : ℝ) * x + (Lz : ℝ) * |z|)
        linarith
      have hrhs_nn : 0 ≤ (3 * (Ly : ℝ) + (Lz : ℝ) ^ 2) * cmpTest R x +
          (1 / 2 : ℝ) * cmpTestDD R x * z ^ 2 := by
        nlinarith [Ly.coe_nonneg, Lz.coe_nonneg, sq_nonneg (Lz : ℝ), sq_nonneg z, hf_nn, hdd_nn]
      linarith

/-- **Unconditional Lipschitz Wiener BSDE Comparison Theorem**
(El Karoui, Peng, and Quenez 1997, Theorem 2.2; [pardouxpeng1990]).
If `(Y₁, Z₁, β₁, Y₁₀)` solves `(f₁, ξ₁)` and `(Y₂, Z₂, β₂, Y₂₀)` solves `(f₂, ξ₂)` with `f₁`
Lipschitz `(Ly, Lz)`, `ξ₁ ≤ ξ₂` a.s., and `f₁(s, ω, Y₂, Z₂) ≤ f₂(s, ω, Y₂, Z₂)` a.e. on
`trimMeasureT T`, then **`Y₁ t ω ≤ Y₂ t ω` for ALL `t ≤ T` almost surely**!
Adapted from [elkarouipengquenez1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite elkarouipengquenez1997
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
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
          ContinuousMap.measurable_eval Δβ t ω ^ 2 ≤ _
      rw [hall t ht]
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
          rw [hrew]
          have h1'' : ∫ r in Set.Ioc 0 t, ((Δβ (r, ω)) ^ 2 - (2 * c) * Δβ (r, ω)) + c ^ 2
              ∂brownianTimeMeasure =
            (∫ r in Set.Ioc 0 t, (Δβ (r, ω)) ^ 2 - (2 * c) * Δβ (r, ω) ∂brownianTimeMeasure) +
              ∫ _r in Set.Ioc 0 t, c ^ 2 ∂brownianTimeMeasure :=
            integral_add (hI2.sub (hI1.const_mul _)) (integrable_const _)
          have h2'' : ∫ r in Set.Ioc 0 t, (Δβ (r, ω)) ^ 2 - (2 * c) * Δβ (r, ω)
              ∂brownianTimeMeasure =
            (∫ r in Set.Ioc 0 t, (Δβ (r, ω)) ^ 2 ∂brownianTimeMeasure) -
              ∫ r in Set.Ioc 0 t, (2 * c) * Δβ (r, ω) ∂brownianTimeMeasure :=
            integral_sub hI2 (hI1.const_mul _)
          rw [h1'', h2'', integral_const_mul, integral_const, smul_eq_mul, hmeas]
        have : 2 * c * s1 - (t : ℝ) * c ^ 2 = s1 ^ 2 / (t : ℝ) := by
          dsimp only [c]; field_simp [ht_pos.ne']; ring
        have hge : 0 ≤ (∫ r in Set.Ioc 0 t, (Δβ (r, ω)) ^ 2 ∂brownianTimeMeasure) -
            s1 ^ 2 / (t : ℝ) := by linarith
        have := mul_le_mul_of_nonneg_left (sub_nonneg.mp hge) ht_pos.le
        field_simp [ht_pos.ne'] at this
        change s1 ^ 2 ≤ (t : ℝ) * ∫ s in Set.Ioc 0 t, (Δβ (s, ω)) ^ 2 ∂brownianTimeMeasure
        linarith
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
        change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
            ContinuousMap.measurable_eval Δβ t ω ^ 2 ≤ _
        rw [hall t ht]
        have hI2T : Integrable (fun r ↦ (Δβ (r, ω)) ^ 2)
            (brownianTimeMeasure.restrict (Set.Ioc 0 T)) := hsq
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h0 | hpos
        · rw [← h0]
          simp only [lt_self_iff_false, not_false_eq_true, Set.Ioc_eq_empty,
            Measure.restrict_empty, integral_zero_measure]
          rw [zero_pow (by norm_num : 2 ≠ 0)]
          exact mul_nonneg T.coe_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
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
            rw [hrew]
            have h1'' : ∫ r in Set.Ioc 0 t, ((Δβ (r, ω)) ^ 2 - (2 * c) * Δβ (r, ω)) + c ^ 2
                ∂brownianTimeMeasure =
              (∫ r in Set.Ioc 0 t, (Δβ (r, ω)) ^ 2 - (2 * c) * Δβ (r, ω) ∂brownianTimeMeasure) +
                ∫ _r in Set.Ioc 0 t, c ^ 2 ∂brownianTimeMeasure :=
              integral_add (hI2.sub (hI1.const_mul _)) (integrable_const _)
            have h2'' : ∫ r in Set.Ioc 0 t, (Δβ (r, ω)) ^ 2 - (2 * c) * Δβ (r, ω)
                ∂brownianTimeMeasure =
              (∫ r in Set.Ioc 0 t, (Δβ (r, ω)) ^ 2 ∂brownianTimeMeasure) -
                ∫ r in Set.Ioc 0 t, (2 * c) * Δβ (r, ω) ∂brownianTimeMeasure :=
              integral_sub hI2 (hI1.const_mul _)
            rw [h1'', h2'', integral_const_mul, integral_const, smul_eq_mul, hmeas]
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
      have htrim : ∫ p, (Δβ p) ^ 2 ∂(μT.prod wienerMeasure) =
          ∫ p, (Δβ p) ^ 2 ∂(trimMeasureT (μ := wienerMeasure) T wienerFiltration) := by
        exact integral_trim (f := fun p ↦ (Δβ p) ^ 2) wienerFiltration.predictable_le_prod
          ((Lp.stronglyMeasurable Δβ).pow 2)
      rw [hsq_eq, htrim]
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
          rw [integral_const_mul]
          have h1' : ∫ ω, (x₀ ^ 2 + (wienerDriftProcess T Δβ t ω) ^ 2) +
              (wienerItoIntegralProcess T ΔZ t ω) ^ 2 ∂wienerMeasure =
            (∫ ω, x₀ ^ 2 + (wienerDriftProcess T Δβ t ω) ^ 2 ∂wienerMeasure) +
              ∫ ω, (wienerItoIntegralProcess T ΔZ t ω) ^ 2 ∂wienerMeasure :=
            integral_add ((integrable_const _).add hD_int) hI_mem.integrable_sq
          have h2' : ∫ ω, x₀ ^ 2 + (wienerDriftProcess T Δβ t ω) ^ 2 ∂wienerMeasure =
            (∫ _ : C(ℝ≥0, ℝ), x₀ ^ 2 ∂wienerMeasure) +
              ∫ ω, (wienerDriftProcess T Δβ t ω) ^ 2 ∂wienerMeasure :=
            integral_add (integrable_const _) hD_int
          rw [h1', h2', integral_const]; simp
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
    have hzz' : ΔZ z = Z₁ z - Z₂ z := hzz
    rw [hXz, abs_of_pos hxpos, ← hzz'] at habs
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
        simp [Real.norm_eq_abs])
    exact ((hX2.const_mul (2 * (Ly : ℝ))).add (hXZ.const_mul (2 * (Lz : ℝ)))).congr
      (ae_of_all _ fun z ↦ by dsimp only [Pi.add_apply]; ring)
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
      refine ((Lp.memLp ΔZ).norm.const_mul (2 * R)).mono' hsm.aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      have hb := cmpTestD_bounds hR (X z.1 z.2)
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1]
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
      have hXT : X T ω ≤ 0 := by
        change wienerItoProcess T x₀ Δβ ΔZ T ω ≤ 0
        rw [← hx T le_rfl, ht1, ht2]; linarith
      rw [cmpTest_eq_piecewise hR (X T ω), ite_eq_left hXT]
    have hdrift_sub_int : Integrable
        (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
          cmpTestD R (X z.1 z.2) * Δβ z + (1 / 2 : ℝ) * (cmpTestDD R (X z.1 z.2) * (ΔZ z) ^ 2))
        ((brownianTimeMeasure.restrict (Set.Ioc t T)).prod wienerMeasure) := by
      have hle_m : brownianTimeMeasure.restrict (Set.Ioc t T) ≤ μT :=
        Measure.restrict_mono (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ t)) le_rfl
      have h1' : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ cmpTestD R (X z.1 z.2) * Δβ z)
          (μT.prod wienerMeasure) :=
        ((hΔβ_mem.integrable one_le_two).norm.const_mul (2 * R)).mono'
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
            simp only [Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
                (mul_nonneg hb.1 (sq_nonneg (ΔZ z))))]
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
      dsimp only; rw [← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun s ↦ by ring)
    rw [heq_exp]
    have hle_m : brownianTimeMeasure.restrict (Set.Ioc t T) ≤ μT :=
      Measure.restrict_mono (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ t)) le_rfl
    have hlhs_prod : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        cmpTestD R (X z.1 z.2) * (-Δβ z) - (1 / 2 : ℝ) * (cmpTestDD R (X z.1 z.2) * (ΔZ z) ^ 2))
        ((brownianTimeMeasure.restrict (Set.Ioc t T)).prod wienerMeasure) :=
      hdrift_sub_int.neg.congr (ae_of_all _ fun z ↦ by dsimp only [Pi.neg_apply]; ring)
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
              ).mul (continuous_abs.measurable.comp ((Lp.stronglyMeasurable ΔZ).mono
                wienerFiltration.predictable_le_prod).measurable)))
          measurable_const).aestronglyMeasurable
      · exact ae_of_all _ fun z ↦ by
          dsimp only [tail]
          split_ifs with hx
          · have hxpos : 0 < X z.1 z.2 := by linarith
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos hxpos]
          · simp only [norm_zero]; positivity
    rw [← integral_prod_symm _ hlhs_prod]
    calc ∫ z, (cmpTestD R (X z.1 z.2) * (-Δβ z) -
            (1 / 2 : ℝ) * (cmpTestDD R (X z.1 z.2) * (ΔZ z) ^ 2))
            ∂((brownianTimeMeasure.restrict (Set.Ioc t T)).prod wienerMeasure)
        ≤ ∫ z, (K * cmpTest R (X z.1 z.2) + tail R z)
            ∂((brownianTimeMeasure.restrict (Set.Ioc t T)).prod wienerMeasure) := by
          refine integral_mono_ae hlhs_prod ((hf_prod.const_mul K).add htail_prod) ?_
          filter_upwards [(Measure.absolutelyContinuous_of_le
            (Measure.prod_mono hle_m le_rfl)).ae_le hdrv_pos] with z hz
          have hpt := cmpTest_pointwise_drift_le (Ly := Ly) (Lz := Lz) hR
            (X z.1 z.2) (ΔZ z) (-Δβ z) hz
          dsimp only [K, tail]; linarith
      _ = K * (∫ s in Set.Ioc t T, (∫ ω, cmpTest R (X s ω) ∂wienerMeasure) ∂brownianTimeMeasure) +
            ∫ z in Set.Ioc t T ×ˢ (Set.univ : Set C(ℝ≥0, ℝ)), tail R z
              ∂(brownianTimeMeasure.prod wienerMeasure) := by
          rw [integral_add (hf_prod.const_mul K) htail_prod, integral_const_mul,
            integral_prod _ hf_prod]
          congr 2
          rw [← Measure.restrict_univ (μ := wienerMeasure), ← Measure.prod_restrict]
          simp only [Measure.restrict_univ]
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
          have hb := cmpTest_bounds
            (show (1 : ℝ) ≤ (n : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) n]) (X t ω)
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
        exact cmpTest_eq_cmpLim_of_le (by linarith [le_max_right x 1]) hy.le)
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
            have hb := cmpTest_bounds
              (show (1 : ℝ) ≤ (n : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) n]) (X z.1 z.2)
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
        refine (integral_prod (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
            cmpTest ((n : ℝ) + 1) (X z.1 z.2)) ?_).symm
        exact (hX_mem.integrable_sq.mono_measure (Measure.prod_mono hle_m le_rfl)).mono'
          ((Differentiable.continuous fun x ↦
            (hasDerivAt_cmpTest ((n : ℝ) + 1) x).differentiableAt
            ).comp_stronglyMeasurable (hX_pred.mono wienerFiltration.predictable_le_prod)
            ).aestronglyMeasurable (ae_of_all _ fun z ↦ by
            have hb := cmpTest_bounds
              (show (1 : ℝ) ≤ (n : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) n]) (X z.1 z.2)
            rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
            exact hb.2.trans (by
              rcases le_total 0 (X z.1 z.2) with h | h
              · rw [max_eq_left h]
              · rw [max_eq_right h]; simp [sq_nonneg]))
      have hcon_lim :
          ∫ s in Set.Ioc t T, φ s ∂brownianTimeMeasure =
          ∫ z, cmpLim (X z.1 z.2)
            ∂((brownianTimeMeasure.restrict (Set.Ioc t T)).prod wienerMeasure) := by
        refine (integral_prod (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
            cmpLim (X z.1 z.2)) ?_).symm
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
          ((measurable_const.mul ((hX_pred.mono wienerFiltration.predictable_le_prod
            ).measurable.pow_const 2)).add
            ((measurable_const.mul (hX_pred.mono wienerFiltration.predictable_le_prod).measurable
              ).mul (continuous_abs.measurable.comp ((Lp.stronglyMeasurable ΔZ).mono
                wienerFiltration.predictable_le_prod).measurable)))
          measurable_const).aestronglyMeasurable)
        (hdom_tail_int.mono_measure (Measure.prod_mono hle_m le_rfl))
        (fun n ↦ ae_of_all _ fun z ↦ by
          dsimp only [tail]
          split_ifs with hx
          · have hxpos : 0 < X z.1 z.2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos hxpos]
          · simp only [norm_zero]; positivity)
        (ae_of_all _ fun z ↦ tendsto_atTop_of_eventually_const
          (i₀ := Nat.ceil (X z.1 z.2)) fun n hn ↦ by
            dsimp only [tail]
            rw [ite_eq_right
              (by linarith [Nat.le_ceil (X z.1 z.2), Nat.cast_le (α := ℝ).mpr hn])])
    exact le_of_tendsto_of_tendsto hlim_lhs
      (by simpa using (hlim_mid.const_mul K).add hlim_tail)
      (Eventually.of_forall fun n ↦
        hineq_R ((n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n]) t ht)
  -- Step 4: Backward Grönwall (`integral_gronwall_le` on `ψ s := φ (Real.toNNReal (T - s))`).
  have hcont_lim : Continuous cmpLim := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_cmpTest (max x 1 + 1) x).continuousAt.congr (by
      filter_upwards [Iio_mem_nhds (by linarith [le_max_left x 1] : x < max x 1 + 1)]
        with y hy
      exact cmpTest_eq_cmpLim_of_le (by linarith [le_max_right x 1]) hy.le)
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
          MathFin.ItoIntegralL2.timeMeasure,
          MathFin.ItoIntegralL2.measurableEmbedding_nnrealCoe.map_comap]
      have hsub : Set.Ioc (0 : ℝ) (T : ℝ) ⊆ Set.range ((↑) : ℝ≥0 → ℝ) :=
        fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
      have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (T : ℝ) = Set.Ioc (0 : ℝ≥0) T := by
        ext r; simp only [Set.mem_preimage, Set.mem_Ioc, NNReal.coe_pos, NNReal.coe_le_coe]
      have h := (MathFin.ItoIntegralL2.measurableEmbedding_nnrealCoe.integrableOn_map_iff
        (s := Set.Ioc (0 : ℝ) (T : ℝ))
        (f := fun r : ℝ ↦ φ (Real.toNNReal r))).mpr
        (by rw [hpre]; exact hφ_int.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioc)
      dsimp only [IntegrableOn] at h ⊢
      rwa [hmap, Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub] at h
    have hmp : MeasurePreserving (fun u : ℝ ↦ (T : ℝ) - u) volume volume :=
      Measure.measurePreserving_sub_left volume (T : ℝ)
    have hpre : (fun u : ℝ ↦ (T : ℝ) - u) ⁻¹' Set.Ioc (0 : ℝ) (T : ℝ) =
        Set.Ico (0 : ℝ) (T : ℝ) := by
      ext u; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
      constructor <;> intro ⟨h1, h2⟩ <;>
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
  filter_upwards [ae_continuousOn_of_bsde_sol h1, ae_continuousOn_of_bsde_sol h2,
    hq_all, hpt_ae T le_rfl]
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

/-! ### 3. Penalized push decomposition & uniform `𝒮² × ℋ² × 𝒮²` a priori estimates -/

/-- Elementary quadratic growth bound for Lipschitz BSDE drivers:
`f(t, ω, y, z)² ≤ 3 * (f(t, ω, 0, 0)² + Ly² y² + Lz² z²)`. -/
lemma bsde_f_sq_le {Ly Lz : ℝ≥0}
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ}
    (hf_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f t ω y₁ z₁ - f t ω y₂ z₂| ≤ (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) (y z : ℝ) :
    (f t ω y z) ^ 2 ≤
      3 * ((f t ω 0 0) ^ 2 + (Ly : ℝ) ^ 2 * y ^ 2 + (Lz : ℝ) ^ 2 * z ^ 2) := by
  have h1 : |f t ω y z| ≤ |f t ω 0 0| + (Ly : ℝ) * |y| + (Lz : ℝ) * |z| := by
    have hlip := hf_lip t ω y 0 z 0
    simp only [sub_zero] at hlip
    have htri := abs_add_le (f t ω 0 0) (f t ω y z - f t ω 0 0)
    rw [show f t ω 0 0 + (f t ω y z - f t ω 0 0) = f t ω y z by ring] at htri
    linarith
  have hsq : |f t ω y z| ^ 2 ≤ (|f t ω 0 0| + (Ly : ℝ) * |y| + (Lz : ℝ) * |z|) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at hsq
  nlinarith [sq_nonneg (|f t ω 0 0| - (Ly : ℝ) * |y|),
    sq_nonneg (|f t ω 0 0| - (Lz : ℝ) * |z|),
    sq_nonneg ((Ly : ℝ) * |y| - (Lz : ℝ) * |z|),
    sq_abs (f t ω 0 0), sq_abs y, sq_abs z]

/-- Pathwise supremum of `|X(t, ω)|` over `t ∈ [0, T]`. -/
def supOnIic (T : ℝ≥0) (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (ω : C(ℝ≥0, ℝ)) : ℝ :=
  ⨆ t : Set.Iic T, |X t ω|

/-- Pathwise supremum of `max (X(t, ω)) 0` over `t ∈ [0, T]`. -/
def supPosOnIic (T : ℝ≥0) (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (ω : C(ℝ≥0, ℝ)) : ℝ :=
  ⨆ t : Set.Iic T, max (X t ω) 0

/-- Countable rational index type for `[0, T]`. -/
abbrev RatIcc (T : ℝ≥0) := {q : ℚ // 0 ≤ q ∧ (q : ℝ) ≤ (T : ℝ)}

lemma ratIcc_nonempty (T : ℝ≥0) : Nonempty (RatIcc T) :=
  ⟨⟨0, le_rfl, by simp [T.coe_nonneg]⟩⟩

lemma exists_ratIcc_tendsto {T t : ℝ≥0} (ht : t ≤ T) :
    ∃ qn : ℕ → RatIcc T, Tendsto (fun n ↦ Real.toNNReal (qn n).1) atTop (𝓝 t) := by
  by_cases hT0 : T = 0
  · refine ⟨fun _ ↦ ⟨0, le_rfl, by simp [T.coe_nonneg]⟩, ?_⟩
    have : t = 0 := le_antisymm (ht.trans_eq hT0) zero_le
    subst this
    change Tendsto (fun _ : ℕ ↦ Real.toNNReal (0 : ℚ)) atTop (𝓝 0)
    simp only [Rat.cast_zero, Real.toNNReal_zero, tendsto_const_nhds]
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
    refine ⟨fun n ↦ ⟨qn n, by exact_mod_cast (hqn_m n).1, (hqn_m n).2⟩, ?_⟩
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [NNReal.dist_eq, Real.coe_toNNReal _ (hqn_m n).1]
    have h2 : ((n : ℝ) + 1)⁻¹ ≤ 1 / ((N : ℝ) + 1) := by rw [one_div]; gcongr
    linarith [hqn_d n]

lemma continuousOn_sup_eq_rat_sup {T : ℝ≥0} {g : ℝ≥0 → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    (⨆ t : Set.Iic T, g t) = ⨆ q : RatIcc T, g (Real.toNNReal q.1) := by
  have hIic : (Set.Iic T : Set ℝ≥0) = Set.Icc 0 T := by
    ext t; simp only [Set.mem_Iic, Set.mem_Icc, zero_le, true_and]
  let : CompactSpace (Set.Iic T) := isCompact_iff_compactSpace.mp (hIic ▸ isCompact_Icc)
  have hgc : Continuous (fun t : Set.Iic T ↦ g t) :=
    hg.comp_continuous continuous_subtype_val fun t ↦ ⟨zero_le, t.property⟩
  have hbdd : BddAbove (Set.range fun t : Set.Iic T ↦ g t) :=
    isCompact_range hgc |>.bddAbove
  have hsub : Set.range (fun q : RatIcc T ↦ g (Real.toNNReal q.1)) ⊆
      Set.range (fun t : Set.Iic T ↦ g t) := by
    rintro _ ⟨q, rfl⟩
    exact ⟨⟨Real.toNNReal q.1, Real.toNNReal_le_iff_le_coe.mpr q.2.2⟩, rfl⟩
  have hbdd_q : BddAbove (Set.range fun q : RatIcc T ↦ g (Real.toNNReal q.1)) := hbdd.mono hsub
  have : Nonempty (RatIcc T) := ratIcc_nonempty T
  have : Nonempty (Set.Iic T) := ⟨⟨0, (zero_le : (0 : ℝ≥0) ≤ T)⟩⟩
  refine le_antisymm ?_ (ciSup_le fun q ↦
    le_ciSup hbdd ⟨Real.toNNReal q.1, Real.toNNReal_le_iff_le_coe.mpr q.2.2⟩)
  refine ciSup_le fun t ↦ ?_
  obtain ⟨qn, hqn⟩ := exists_ratIcc_tendsto t.property
  have hmem : ∀ n, Real.toNNReal (qn n).1 ∈ Set.Icc (0 : ℝ≥0) T := fun n ↦
    ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr (qn n).2.2⟩
  have hlim := (hg t ⟨zero_le, t.property⟩).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hqn (Eventually.of_forall hmem))
  exact le_of_tendsto hlim (Eventually.of_forall fun n ↦ le_ciSup hbdd_q (qn n))

lemma bddAbove_of_continuousOn_Iic {T : ℝ≥0} {g : ℝ≥0 → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    BddAbove (Set.range fun t : Set.Iic T ↦ g t) := by
  have hIic : (Set.Iic T : Set ℝ≥0) = Set.Icc 0 T := by
    ext t; simp only [Set.mem_Iic, Set.mem_Icc, zero_le, true_and]
  let : CompactSpace (Set.Iic T) := isCompact_iff_compactSpace.mp (hIic ▸ isCompact_Icc)
  exact isCompact_range (hg.comp_continuous continuous_subtype_val
    fun t ↦ ⟨zero_le, t.property⟩) |>.bddAbove

lemma supOnIic_aestronglyMeasurable {T : ℝ≥0} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hX_sp : IsStronglyPredictable wienerFiltration X)
    (hX_cont : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) :
    AEStronglyMeasurable (supOnIic T X) wienerMeasure := by
  have hq_sm : StronglyMeasurable[wienerFiltration T]
      (fun ω ↦ ⨆ q : RatIcc T, |X (Real.toNNReal q.1) ω|) := by
    have hm : Measurable[wienerFiltration T]
        (fun ω ↦ ⨆ q : RatIcc T, |X (Real.toNNReal q.1) ω|) :=
      Measurable.iSup fun q ↦ continuous_abs.measurable.comp
        (((hX_sp.stronglyAdapted (Real.toNNReal q.1)).mono
          (wienerFiltration.mono (Real.toNNReal_le_iff_le_coe.mpr q.2.2))).measurable)
    exact hm.stronglyMeasurable
  refine (hq_sm.mono (wienerFiltration.le T)).aestronglyMeasurable.congr ?_
  filter_upwards [hX_cont] with ω hω
  exact (continuousOn_sup_eq_rat_sup hω.abs).symm

lemma supPosOnIic_aestronglyMeasurable {T : ℝ≥0} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hX_sp : IsStronglyPredictable wienerFiltration X)
    (hX_cont : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) :
    AEStronglyMeasurable (supPosOnIic T X) wienerMeasure := by
  have hq_sm : StronglyMeasurable[wienerFiltration T]
      (fun ω ↦ ⨆ q : RatIcc T, max (X (Real.toNNReal q.1) ω) 0) := by
    have hm : Measurable[wienerFiltration T]
        (fun ω ↦ ⨆ q : RatIcc T, max (X (Real.toNNReal q.1) ω) 0) :=
      Measurable.iSup fun q ↦ (continuous_id.max continuous_const).measurable.comp
        (((hX_sp.stronglyAdapted (Real.toNNReal q.1)).mono
          (wienerFiltration.mono (Real.toNNReal_le_iff_le_coe.mpr q.2.2))).measurable)
    exact hm.stronglyMeasurable
  refine (hq_sm.mono (wienerFiltration.le T)).aestronglyMeasurable.congr ?_
  filter_upwards [hX_cont] with ω hω
  exact (continuousOn_sup_eq_rat_sup (hω.sup continuousOn_const)).symm

lemma supOnIic_nonneg {T : ℝ≥0} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {ω : C(ℝ≥0, ℝ)}
    (hc : ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) :
    0 ≤ supOnIic T X ω :=
  (abs_nonneg (X 0 ω)).trans
    (le_ciSup (bddAbove_of_continuousOn_Iic hc.abs) ⟨0, (zero_le : (0 : ℝ≥0) ≤ T)⟩)

lemma supPosOnIic_nonneg {T : ℝ≥0} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {ω : C(ℝ≥0, ℝ)}
    (hc : ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) :
    0 ≤ supPosOnIic T X ω :=
  (le_max_right (X 0 ω) 0).trans
    (le_ciSup (bddAbove_of_continuousOn_Iic (hc.sup continuousOn_const))
      ⟨0, (zero_le : (0 : ℝ≥0) ≤ T)⟩)

lemma le_supOnIic {T t : ℝ≥0} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {ω : C(ℝ≥0, ℝ)}
    (ht : t ≤ T) (hc : ContinuousOn (fun s ↦ X s ω) (Set.Icc 0 T)) :
    |X t ω| ≤ supOnIic T X ω :=
  le_ciSup (bddAbove_of_continuousOn_Iic hc.abs) ⟨t, ht⟩

lemma le_supPosOnIic {T t : ℝ≥0} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {ω : C(ℝ≥0, ℝ)}
    (ht : t ≤ T) (hc : ContinuousOn (fun s ↦ X s ω) (Set.Icc 0 T)) :
    max (X t ω) 0 ≤ supPosOnIic T X ω :=
  le_ciSup (bddAbove_of_continuousOn_Iic (hc.sup continuousOn_const)) ⟨t, ht⟩

lemma predictableL2_norm_sq_eq {T : ℝ≥0} (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    ‖φ‖ ^ 2 = ∫ p, (φ p) ^ 2 ∂((timeMeasureT T).prod wienerMeasure) := by
  have hnorm : ‖φ‖ ^ 2 =
      ∫ p, (φ p) ^ 2 ∂(trimMeasureT (μ := wienerMeasure) T wienerFiltration) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [sq_abs])
  rw [hnorm]
  exact (integral_trim (f := fun p ↦ (φ p) ^ 2) wienerFiltration.predictable_le_prod
    ((Lp.stronglyMeasurable φ).pow 2)).symm

/-- `L²` supremum bound for `wienerDriftProcess T β` on `[0, T]` via Cauchy–Schwarz. -/
lemma drift_sup_l2_le {T : ℝ≥0} (β : PredictableL2 wienerMeasure wienerFiltration T) :
    MemLp (supOnIic T (wienerDriftProcess T β)) 2 wienerMeasure ∧
    ∫ ω, (supOnIic T (wienerDriftProcess T β) ω) ^ 2 ∂wienerMeasure ≤ (T : ℝ) * ‖β‖ ^ 2 := by
  have hβ_mem := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp β)
  have hcont := MathFin.FilteredIto.driftContinuousMod_continuousOn
    T ContinuousMap.measurable_eval β
  have hsp :=
    MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
      T ContinuousMap.measurable_eval β
  have hDall := MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
    T ContinuousMap.measurable_eval β
  have hdom_int : Integrable
      (fun ω ↦ (T : ℝ) * ∫ s in Set.Ioc 0 T, (β (s, ω)) ^ 2 ∂brownianTimeMeasure)
      wienerMeasure :=
    (hβ_mem.integrable_sq.integral_prod_right).const_mul (T : ℝ)
  have hpt : ∀ᵐ ω ∂wienerMeasure,
      (supOnIic T (wienerDriftProcess T β) ω) ^ 2 ≤
        (T : ℝ) * ∫ s in Set.Ioc 0 T, (β (s, ω)) ^ 2 ∂brownianTimeMeasure := by
    filter_upwards [hDall, hcont, hβ_mem.integrable_sq.prod_left_ae,
      (hβ_mem.integrable one_le_two).prod_left_ae] with ω hall hc hsq hl
    have hsup_le : supOnIic T (wienerDriftProcess T β) ω ≤
        Real.sqrt ((T : ℝ) * ∫ s in Set.Ioc 0 T, (β (s, ω)) ^ 2 ∂brownianTimeMeasure) := by
      refine ciSup_le fun t ↦ ?_
      have ht : (t : ℝ≥0) ≤ T := t.property
      have hsq_t : (wienerDriftProcess T β t ω) ^ 2 ≤
          (T : ℝ) * ∫ s in Set.Ioc 0 T, (β (s, ω)) ^ 2 ∂brownianTimeMeasure := by
        change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
            ContinuousMap.measurable_eval β t ω ^ 2 ≤ _
        rw [hall t ht]
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h0 | hpos
        · rw [← h0]
          simp only [lt_self_iff_false, not_false_eq_true, Set.Ioc_eq_empty,
            Measure.restrict_empty, integral_zero_measure, ne_eq, OfNat.ofNat_ne_zero,
            zero_pow]
          exact mul_nonneg T.coe_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
        · have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast hpos
          have hI2T : Integrable (fun r ↦ (β (r, ω)) ^ 2)
              (brownianTimeMeasure.restrict (Set.Ioc 0 T)) := hsq
          have hI2 : Integrable (fun r ↦ (β (r, ω)) ^ 2)
              (brownianTimeMeasure.restrict (Set.Ioc 0 t)) :=
            hI2T.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl)
          have hI1 : Integrable (fun r ↦ β (r, ω))
              (brownianTimeMeasure.restrict (Set.Ioc 0 t)) := by
            rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T ht]; exact hl.restrict
          let s1 := ∫ r in Set.Ioc 0 t, β (r, ω) ∂brownianTimeMeasure
          let c := s1 / (t : ℝ)
          have hbt : brownianTimeMeasure (Set.Ioc (0 : ℝ≥0) t) = ENNReal.ofReal (t : ℝ) := by
            rw [show brownianTimeMeasure = MathFin.ItoIntegralL2.timeMeasure from rfl,
              MathFin.ItoIntegralL2.timeMeasure_Ioc]; simp
          have hmeas : (brownianTimeMeasure.restrict (Set.Ioc 0 t)).real Set.univ = (t : ℝ) := by
            simp [Measure.real, hbt]
          have : IsFiniteMeasure (brownianTimeMeasure.restrict (Set.Ioc 0 t)) := ⟨by simp [hbt]⟩
          have hvar : 0 ≤ ∫ r in Set.Ioc 0 t, (β (r, ω) - c) ^ 2 ∂brownianTimeMeasure :=
            integral_nonneg fun _ ↦ sq_nonneg _
          have hexp : ∫ r in Set.Ioc 0 t, (β (r, ω) - c) ^ 2 ∂brownianTimeMeasure =
              (∫ r in Set.Ioc 0 t, (β (r, ω)) ^ 2 ∂brownianTimeMeasure) - 2 * c * s1 +
                (t : ℝ) * c ^ 2 := by
            have hrew : (fun r : ℝ≥0 ↦ (β (r, ω) - c) ^ 2) =
                fun r ↦ ((β (r, ω)) ^ 2 - (2 * c) * β (r, ω)) + c ^ 2 := by ext r; ring
            rw [hrew]
            have h1'' : ∫ r in Set.Ioc 0 t, ((β (r, ω)) ^ 2 - (2 * c) * β (r, ω)) + c ^ 2
                ∂brownianTimeMeasure =
              (∫ r in Set.Ioc 0 t, (β (r, ω)) ^ 2 - (2 * c) * β (r, ω) ∂brownianTimeMeasure) +
                ∫ _r in Set.Ioc 0 t, c ^ 2 ∂brownianTimeMeasure :=
              integral_add (hI2.sub (hI1.const_mul _)) (integrable_const _)
            have h2'' : ∫ r in Set.Ioc 0 t, (β (r, ω)) ^ 2 - (2 * c) * β (r, ω)
                ∂brownianTimeMeasure =
              (∫ r in Set.Ioc 0 t, (β (r, ω)) ^ 2 ∂brownianTimeMeasure) -
                ∫ r in Set.Ioc 0 t, (2 * c) * β (r, ω) ∂brownianTimeMeasure :=
              integral_sub hI2 (hI1.const_mul _)
            rw [h1'', h2'', integral_const_mul, integral_const, smul_eq_mul, hmeas]
          have : 2 * c * s1 - (t : ℝ) * c ^ 2 = s1 ^ 2 / (t : ℝ) := by
            dsimp only [c]; field_simp [ht_pos.ne']; ring
          have hge : 0 ≤ (∫ r in Set.Ioc 0 t, (β (r, ω)) ^ 2 ∂brownianTimeMeasure) -
              s1 ^ 2 / (t : ℝ) := by linarith
          have hcs0 := mul_le_mul_of_nonneg_left (sub_nonneg.mp hge) ht_pos.le
          field_simp [ht_pos.ne'] at hcs0
          have hcs : s1 ^ 2 ≤ (t : ℝ) * ∫ r in Set.Ioc 0 t, (β (r, ω)) ^ 2
              ∂brownianTimeMeasure := by
            change s1 ^ 2 ≤ (t : ℝ) * ∫ s in Set.Ioc 0 t, (β (s, ω)) ^ 2 ∂brownianTimeMeasure
            linarith
          have hmono := setIntegral_mono_set hI2T (ae_of_all _ fun _ ↦ sq_nonneg _)
            (Eventually.of_forall (Set.Ioc_subset_Ioc_right ht))
          exact hcs.trans (mul_le_mul (NNReal.coe_le_coe.mpr ht) hmono
            (integral_nonneg fun _ ↦ sq_nonneg _) T.coe_nonneg)
      exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hsq_t)
    have hnn := supOnIic_nonneg hc
    exact (pow_le_pow_left₀ hnn hsup_le 2).trans_eq
      (Real.sq_sqrt (mul_nonneg T.coe_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)))
  have hmeas := supOnIic_aestronglyMeasurable (T := T) hsp hcont
  have hsq_int : Integrable (fun ω ↦ (supOnIic T (wienerDriftProcess T β) ω) ^ 2) wienerMeasure :=
    hdom_int.mono' (hmeas.pow 2) (hpt.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hω)
  refine ⟨(memLp_two_iff_integrable_sq hmeas).mpr hsq_int, ?_⟩
  refine (integral_mono_ae hsq_int hdom_int hpt).trans_eq ?_
  rw [integral_const_mul]; congr 1
  have hsq_eq : ∫ ω, ∫ s in Set.Ioc 0 T, (β (s, ω)) ^ 2 ∂brownianTimeMeasure ∂wienerMeasure =
      ∫ p, (β p) ^ 2 ∂((timeMeasureT T).prod wienerMeasure) := by
    rw [integral_prod_symm _ hβ_mem.integrable_sq]; rfl
  rw [hsq_eq, ← predictableL2_norm_sq_eq β]

/-- `MemLp` of `max (S ·) 0` on `trimMeasureT T` follows from `MemLp (supPosOnIic T S) 2`. -/
lemma memLp_trim_of_supPos_memLp {T : ℝ≥0} {S : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hS_sp : IsStronglyPredictable wienerFiltration S)
    (hS_cont : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ S t ω) (Set.Icc 0 T))
    (hS_sup : MemLp (supPosOnIic T S) 2 wienerMeasure) :
    MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ max (S p.1 p.2) 0) 2
      (trimMeasureT (μ := wienerMeasure) T wienerFiltration) := by
  have hsm : StronglyMeasurable[wienerFiltration.predictable]
      (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ max (S p.1 p.2) 0) :=
    let : MeasurableSpace (ℝ≥0 × C(ℝ≥0, ℝ)) := wienerFiltration.predictable
    (show StronglyMeasurable (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ S p.1 p.2) from hS_sp).sup
      stronglyMeasurable_const
  have hprod : MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ max (S p.1 p.2) 0) 2
      ((timeMeasureT T).prod wienerMeasure) := by
    have hdom : Integrable (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (supPosOnIic T S p.2) ^ 2)
        ((timeMeasureT T).prod wienerMeasure) :=
      (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ≥0 ↦ (1 : ℝ)) (timeMeasureT T)).mul_prod
        hS_sup.integrable_sq |>.congr (ae_of_all _ fun p ↦ by simp)
    refine (memLp_two_iff_integrable_sq
      (hsm.mono wienerFiltration.predictable_le_prod).aestronglyMeasurable).mpr ?_
    refine hdom.mono'
      ((hsm.mono wienerFiltration.predictable_le_prod).aestronglyMeasurable.pow 2) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
      Measure.quasiMeasurePreserving_snd.ae hS_cont] with p hp hc
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle := le_supPosOnIic hp.2 hc
    exact pow_le_pow_left₀ (le_max_right _ _) hle 2
  refine (memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).mpr ?_
  exact hprod.integrable_sq.trim wienerFiltration.predictable_le_prod (hsm.pow 2)

/-- Exact decomposition of any penalized Wiener BSDE solution into its base Lipschitz driver
`βf = f(·, Y, Z) ∈ PredictableL2` and its continuous nondecreasing push process
`K = penalizedPush S Y n`. -/
theorem penalized_sol_push_decomp {T Ly Lz : ℝ≥0} (n : ℕ)
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {S Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {Z β : PredictableL2 wienerMeasure wienerFiltration T}
    {Y₀ : C(ℝ≥0, ℝ) → ℝ}
    (hf_meas : ∀ y z,
      StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ f p.1 p.2 y z))
    (hf_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f t ω y₁ z₁ - f t ω y₂ z₂| ≤ (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    (hf0 : MemLp (fun p ↦ f p.1 p.2 0 0) 2
      (trimMeasureT (μ := wienerMeasure) T wienerFiltration))
    (hS_sp : IsStronglyPredictable wienerFiltration S)
    (hS_mem : MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ max (S p.1 p.2) 0) 2
      (trimMeasureT (μ := wienerMeasure) T wienerFiltration))
    (hsol : IsWienerBSDESolution T (penalizedDriver f S n) ξ Y Z β Y₀)
    (hY_sp : IsStronglyPredictable wienerFiltration Y) :
    ∃ βf : PredictableL2 wienerMeasure wienerFiltration T,
      (⇑βf =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
        fun z ↦ f z.1 z.2 (Y z.1 z.2) (Z z)) ∧
      (∀ᵐ ω ∂wienerMeasure,
        IntegrableOn (fun s ↦ max (S s ω - Y s ω) 0) (Set.Ioc 0 T) brownianTimeMeasure) ∧
      (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
        wienerDriftProcess T β t ω =
          wienerDriftProcess T βf t ω + penalizedPush S Y n t ω) ∧
      (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
        Y t ω = Y₀ ω - wienerDriftProcess T βf t ω - penalizedPush S Y n t ω +
          wienerItoIntegralProcess T Z t ω) ∧
      (∀ᵐ ω ∂wienerMeasure,
        penalizedPush S Y n T ω =
          Y₀ ω - ξ ω - wienerDriftProcess T βf T ω + wienerItoIntegralProcess T Z T ω) ∧
      (∀ᵐ ω ∂wienerMeasure,
        ContinuousOn (fun t ↦ penalizedPush S Y n t ω) (Set.Icc 0 T)) ∧
      MemLp (penalizedPush S Y n T) 2 wienerMeasure ∧
      (∀ᵐ ω ∂wienerMeasure,
        IntegrableOn (fun s ↦ (n : ℝ) * max (S s ω - Y s ω) 0) (Set.Ioc 0 T)
          brownianTimeMeasure) := by
  let μtr := trimMeasureT (μ := wienerMeasure) T wienerFiltration
  let Yp : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
    Y₀ ω + wienerDriftProcess T (-β) s ω + wienerItoIntegralProcess T Z s ω
  have hYp_mem := memLp_trim_of_ito_process T hsol.init_meas hsol.init_memLp (-β) Z
  let YL2 : PredictableL2 wienerMeasure wienerFiltration T := hYp_mem.toLp _
  have hY_eq_YL2 : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Y z.1 z.2) =ᵐ[μtr] ⇑YL2 := by
    have hprod : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Y z.1 z.2) =ᵐ[(timeMeasureT T).prod wienerMeasure]
        fun z ↦ Yp z.1 z.2 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
        Measure.quasiMeasurePreserving_snd.ae hsol.process_eq,
        Measure.quasiMeasurePreserving_snd.ae
          (ae_all_iff.mpr fun _ : Unit ↦
            MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
              T ContinuousMap.measurable_eval (-β)),
        Measure.quasiMeasurePreserving_snd.ae
          (MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
            T ContinuousMap.measurable_eval β),
        Measure.quasiMeasurePreserving_snd.ae
          (Measure.ae_ae_of_ae_prod
            ((Measure.measurePreserving_swap (μ := wienerMeasure) (ν := timeMeasureT T)
              ).quasiMeasurePreserving.ae
              (ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_neg β))))]
        with z hz hp hdneg hd hneg_ae
      have hdeq : wienerDriftProcess T (-β) z.1 z.2 = -wienerDriftProcess T β z.1 z.2 := by
        change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
            ContinuousMap.measurable_eval (-β) z.1 z.2 =
          -MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
            ContinuousMap.measurable_eval β z.1 z.2
        rw [hdneg () z.1 hz.2, hd z.1 hz.2, ← integral_neg]
        refine integral_congr_ae ?_
        have hmt : ∀ᵐ s ∂(timeMeasureT T), (-β) (s, z.2) = -β (s, z.2) := hneg_ae
        rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T hz.2]
        exact hmt.filter_mono ae_restrict_le
      dsimp only [Yp]; rw [hdeq, hp z.1 hz.2]; ring
    have hsm_diff : StronglyMeasurable[wienerFiltration.predictable]
        (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Y z.1 z.2) := hY_sp
    have hae_tr : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Y z.1 z.2) =ᵐ[μtr]
        fun z ↦ Yp z.1 z.2 := by
      have hsm_p : StronglyMeasurable[wienerFiltration.predictable]
          (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Yp z.1 z.2) :=
        ((isStronglyPredictable_init hsol.init_meas).add
          (MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
            T ContinuousMap.measurable_eval (-β))).add (wienerItoIntegralProcess_predictable T Z)
      have hset : MeasurableSet[wienerFiltration.predictable]
          {z : ℝ≥0 × C(ℝ≥0, ℝ) | Y z.1 z.2 ≠ Yp z.1 z.2} :=
        (measurableSet_eq_fun hsm_diff.measurable hsm_p.measurable).compl
      change μtr {z : ℝ≥0 × C(ℝ≥0, ℝ) | ¬ Y z.1 z.2 = Yp z.1 z.2} = 0
      rw [show μtr = ((timeMeasureT T).prod wienerMeasure).trim
          wienerFiltration.predictable_le_prod from rfl,
        trim_measurableSet_eq wienerFiltration.predictable_le_prod hset]
      exact hprod
    exact hae_tr.trans hYp_mem.coeFn_toLp.symm
  have hβf_mem' := randLipComp2_memLp T f hf_meas hf_lip hf0 YL2 Z
  let βf : PredictableL2 wienerMeasure wienerFiltration T := hβf_mem'.toLp _
  have hβf_ae : ⇑βf =ᵐ[μtr] fun z ↦ f z.1 z.2 (Y z.1 z.2) (Z z) := by
    filter_upwards [hβf_mem'.coeFn_toLp, hY_eq_YL2] with z hz hy
    rw [hz, hy]
  have hpen_ae : (⇑(β - βf) : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ) =ᵐ[μtr]
      fun z ↦ (n : ℝ) * max (S z.1 z.2 - Y z.1 z.2) 0 := by
    filter_upwards [Lp.coeFn_sub β βf, hsol.driver_ae, hβf_ae] with z hs hb hf
    rw [hs, Pi.sub_apply, hb, hf]; unfold penalizedDriver; ring
  have hpen_sw : ∀ᵐ z ∂(wienerMeasure.prod (timeMeasureT T)),
      (β (z.2, z.1) - βf (z.2, z.1)) = (n : ℝ) * max (S z.2 z.1 - Y z.2 z.1) 0 := by
    have h1 : (⇑(β - βf) : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ) =ᵐ[(timeMeasureT T).prod wienerMeasure]
        fun z ↦ (n : ℝ) * max (S z.1 z.2 - Y z.1 z.2) 0 :=
      ae_of_ae_trim wienerFiltration.predictable_le_prod hpen_ae
    have h2 : (⇑(β - βf) : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ) =ᵐ[(timeMeasureT T).prod wienerMeasure]
        fun z ↦ β z - βf z :=
      ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_sub β βf)
    exact (Measure.measurePreserving_swap (μ := wienerMeasure) (ν := timeMeasureT T)
      ).quasiMeasurePreserving.ae (h2.symm.trans h1)
  have hβ_sl := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
    (Lp.memLp β)).integrable one_le_two |>.prod_left_ae
  have hβf_sl := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
    (Lp.memLp βf)).integrable one_le_two |>.prod_left_ae
  have hpen_int : ∀ᵐ ω ∂wienerMeasure,
      IntegrableOn (fun s ↦ (n : ℝ) * max (S s ω - Y s ω) 0) (Set.Ioc 0 T)
        brownianTimeMeasure := by
    filter_upwards [hβ_sl, hβf_sl, Measure.ae_ae_of_ae_prod hpen_sw] with ω hb hf heq
    exact (hb.sub hf).congr heq
  have hmax_int : ∀ᵐ ω ∂wienerMeasure,
      IntegrableOn (fun s ↦ max (S s ω - Y s ω) 0) (Set.Ioc 0 T) brownianTimeMeasure := by
    have hS_prod := memLp_of_memLp_trim wienerFiltration.predictable_le_prod hS_mem
    have hY_prod := memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      ((Lp.memLp YL2).ae_eq hY_eq_YL2.symm)
    have hdom_sl := ((hS_prod.integrable one_le_two).add
      (hY_prod.integrable one_le_two).norm).prod_left_ae
    have hsm_pos_p : StronglyMeasurable[wienerFiltration.predictable]
        (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ max (S p.1 p.2 - Y p.1 p.2) 0) :=
      let : MeasurableSpace (ℝ≥0 × C(ℝ≥0, ℝ)) := wienerFiltration.predictable
      ((show StronglyMeasurable (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ S p.1 p.2) from hS_sp).sub
        hY_sp).sup stronglyMeasurable_const
    have hsm_pos : StronglyMeasurable
        (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ max (S p.1 p.2 - Y p.1 p.2) 0) :=
      hsm_pos_p.mono wienerFiltration.predictable_le_prod
    filter_upwards [hdom_sl] with ω hω
    refine hω.mono' (hsm_pos.comp_measurable (measurable_id.prodMk measurable_const)
      ).aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    refine max_le ?_ (add_nonneg (le_max_right _ _) (abs_nonneg _))
    linarith [le_max_left (S s ω) 0, neg_abs_le (Y s ω)]
  have hD_decomp : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      wienerDriftProcess T β t ω =
        wienerDriftProcess T βf t ω + penalizedPush S Y n t ω := by
    have hDβ := MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
      T ContinuousMap.measurable_eval β
    have hDβf := MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
      T ContinuousMap.measurable_eval βf
    filter_upwards [hDβ, hDβf, hβ_sl, hβf_sl, Measure.ae_ae_of_ae_prod hpen_sw]
      with ω hd hd' hb hf heq t ht
    change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
        ContinuousMap.measurable_eval β t ω =
      MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
        ContinuousMap.measurable_eval βf t ω + penalizedPush S Y n t ω
    rw [hd t ht, hd' t ht]
    have hIβ : IntegrableOn (fun s ↦ β (s, ω)) (Set.Ioc 0 t) brownianTimeMeasure := by
      dsimp only [IntegrableOn]; rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T ht]
      exact hb.restrict
    have hIβf : IntegrableOn (fun s ↦ βf (s, ω)) (Set.Ioc 0 t) brownianTimeMeasure := by
      dsimp only [IntegrableOn]; rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T ht]
      exact hf.restrict
    have hcon : (fun s ↦ β (s, ω) - βf (s, ω)) =ᵐ[brownianTimeMeasure.restrict (Set.Ioc 0 t)]
        fun s ↦ (n : ℝ) * max (S s ω - Y s ω) 0 := by
      have hmt : ∀ᵐ s ∂(timeMeasureT T), β (s, ω) - βf (s, ω) = (n : ℝ) * max (S s ω - Y s ω) 0 :=
        heq
      rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T ht]
      exact hmt.filter_mono ae_restrict_le
    unfold penalizedPush
    have hsub : (∫ s in Set.Ioc 0 t, β (s, ω) ∂brownianTimeMeasure) -
        (∫ s in Set.Ioc 0 t, βf (s, ω) ∂brownianTimeMeasure) =
        ∫ s in Set.Ioc 0 t, (n : ℝ) * max (S s ω - Y s ω) 0 ∂brownianTimeMeasure := by
      rw [← integral_sub hIβ hIβf, integral_congr_ae hcon]
    rw [integral_const_mul] at hsub
    change (∫ s in Set.Ioc 0 t, β (s, ω) ∂brownianTimeMeasure) =
      (∫ s in Set.Ioc 0 t, βf (s, ω) ∂brownianTimeMeasure) +
        (n : ℝ) * ∫ s in Set.Ioc 0 t, max (S s ω - Y s ω) 0 ∂brownianTimeMeasure
    linarith
  have hproc : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      Y t ω = Y₀ ω - wienerDriftProcess T βf t ω - penalizedPush S Y n t ω +
        wienerItoIntegralProcess T Z t ω := by
    filter_upwards [hsol.process_eq, hD_decomp] with ω hp hd t ht
    rw [hp t ht, hd t ht]; ring
  have hKT : ∀ᵐ ω ∂wienerMeasure,
      penalizedPush S Y n T ω =
        Y₀ ω - ξ ω - wienerDriftProcess T βf T ω + wienerItoIntegralProcess T Z T ω := by
    filter_upwards [hproc, hsol.terminal_ae] with ω hp ht
    have := hp T le_rfl; rw [ht] at this; linarith
  have hK_cont : ∀ᵐ ω ∂wienerMeasure,
      ContinuousOn (fun t ↦ penalizedPush S Y n t ω) (Set.Icc 0 T) := by
    have hc1 := MathFin.FilteredIto.driftContinuousMod_continuousOn
      T ContinuousMap.measurable_eval β
    have hc2 := MathFin.FilteredIto.driftContinuousMod_continuousOn
      T ContinuousMap.measurable_eval βf
    filter_upwards [hD_decomp, hc1, hc2] with ω hd h1 h2
    refine ContinuousOn.congr (f := fun t ↦
      wienerDriftProcess T β t ω - wienerDriftProcess T βf t ω) (h1.sub h2) fun t ht ↦ ?_
    linarith [hd t ht.2]
  have hK_mem : MemLp (penalizedPush S Y n T) 2 wienerMeasure := by
    have hD_mem := (drift_sup_l2_le βf).1
    have hDT_mem : MemLp (wienerDriftProcess T βf T) 2 wienerMeasure := by
      refine hD_mem.mono'
        (((MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
          T ContinuousMap.measurable_eval βf).stronglyAdapted T).mono
          (wienerFiltration.le T)).aestronglyMeasurable ?_
      filter_upwards
    [MathFin.FilteredIto.driftContinuousMod_continuousOn
        T ContinuousMap.measurable_eval βf] with ω hc
      rw [Real.norm_eq_abs]; exact le_supOnIic le_rfl hc
    have hMT_mem : MemLp (wienerItoIntegralProcess T Z T) 2 wienerMeasure :=
      (Lp.memLp (wienerItoIntegralAt T T Z)).ae_eq
        (wienerItoIntegralProcess_modification T Z le_rfl).symm
    have hξ_mem : MemLp ξ 2 wienerMeasure := by
      have hDT_β : MemLp (wienerDriftProcess T β T) 2 wienerMeasure := by
        refine (drift_sup_l2_le β).1.mono'
          (((driftContinuousMod_isStronglyPredictable
            T ContinuousMap.measurable_eval β).stronglyAdapted T).mono
            (wienerFiltration.le T)).aestronglyMeasurable ?_
        filter_upwards
          [MathFin.FilteredIto.driftContinuousMod_continuousOn
            T ContinuousMap.measurable_eval β] with ω hc
        rw [Real.norm_eq_abs]; exact le_supOnIic le_rfl hc
      exact (((hsol.init_memLp.sub hDT_β).add hMT_mem).ae_eq
        (by filter_upwards [hsol.process_eq, hsol.terminal_ae] with ω hp ht
            change Y₀ ω - wienerDriftProcess T β T ω + wienerItoIntegralProcess T Z T ω = ξ ω
            rw [← ht, hp T le_rfl]))
    exact (((hsol.init_memLp.sub hξ_mem).sub hDT_mem).add hMT_mem).ae_eq
      (hKT.mono fun ω hω ↦ hω.symm)
  exact ⟨βf, hβf_ae, hmax_int, hD_decomp, hproc, hKT, hK_cont, hK_mem, hpen_int⟩

private lemma wienerDriftProcess_zero_ae_all (T : ℝ≥0) :
    ∀ᵐ ω ∂wienerMeasure, ∀ s ≤ T,
      wienerDriftProcess T (0 : PredictableL2 wienerMeasure wienerFiltration T) s ω = 0 := by
  let Z0 : PredictableL2 wienerMeasure wienerFiltration T := 0
  have h0z : (⇑Z0 : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ) =ᵐ[(timeMeasureT T).prod wienerMeasure] fun _ ↦ 0 :=
    ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_zero _ _ _)
  have h0sw := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := wienerMeasure) (ν := timeMeasureT T)
      ).quasiMeasurePreserving.ae h0z)
  filter_upwards [MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
    T ContinuousMap.measurable_eval Z0, h0sw] with ω hd hz s hs
  change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
      ContinuousMap.measurable_eval Z0 s ω = 0
  rw [hd s hs]
  have hmt : ∀ᵐ u ∂(brownianTimeMeasure.restrict (Set.Ioc 0 s)), Z0 (u, ω) = 0 := by
    rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T hs]
    exact (hz : ∀ᵐ u ∂(timeMeasureT T), Z0 (u, ω) = 0).filter_mono ae_restrict_le
  change ∫ u in Set.Ioc 0 s, Z0 (u, ω) ∂brownianTimeMeasure = 0
  rw [integral_congr_ae hmt, integral_zero]

private lemma wienerItoIntegralProcess_zero_ae {T s : ℝ≥0} (hs : s ≤ T) :
    wienerItoIntegralProcess T (0 : PredictableL2 wienerMeasure wienerFiltration T) s
      =ᵐ[wienerMeasure] fun _ ↦ 0 := by
  let Z0 : PredictableL2 wienerMeasure wienerFiltration T := 0
  have h0_s := wienerItoIntegralProcess_second_moment_le T Z0 hs
  simp only [Z0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0_s
  have hint : Integrable (fun ω ↦ (wienerItoIntegralProcess T Z0 s ω) ^ 2) wienerMeasure :=
    ((Lp.memLp (wienerItoIntegralAt T s Z0)).ae_eq
      (wienerItoIntegralProcess_modification T Z0 hs).symm).integrable_sq
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp
    (le_antisymm h0_s (integral_nonneg fun _ ↦ sq_nonneg _))
  exact hz.mono fun ω hω ↦ sq_eq_zero_iff.mp hω

private lemma wienerItoIntegralProcess_at_zero_ae (T : ℝ≥0)
    (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    wienerItoIntegralProcess T φ 0 =ᵐ[wienerMeasure] fun _ ↦ 0 := by
  have h0 := wienerItoIntegral_norm T (wienerBandIntegrand T 0 0 φ)
  have hb0 : ‖wienerBandIntegrand T 0 0 φ‖ ^ 2 = 0 := by
    rw [predictableL2_norm_sq_eq]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_of_ae_trim wienerFiltration.predictable_le_prod
      (wienerBandIntegrand_ae T 0 0 (le_refl (0 : ℝ≥0)) φ)] with p hp
    have hnot : p.1 ∉ Set.Ioc (0 : ℝ≥0) 0 := by simp
    change (wienerBandIntegrand T 0 0 φ p) ^ 2 = 0
    rw [hp, Set.indicator_of_notMem (fun h ↦ hnot h.1)]; ring
  have hnorm0 : ‖wienerItoIntegralAt T 0 φ‖ = 0 := by
    rw [wienerItoIntegralAt_eq_band zero_le φ]
    rw [h0]; exact sq_eq_zero_iff.mp hb0
  exact (wienerItoIntegralProcess_modification T φ zero_le).trans
    (by rw [norm_eq_zero.mp hnorm0]; exact Lp.coeFn_zero _ _ _)

/-- **El Karoui et al. (1997), Lemma 6.1: uniform-in-`n` `𝒮² × ℋ² × 𝒮²` a priori estimates**
for the penalized Wiener BSDE sequence `(Y_n, Z_n, K_n, βf_n)`.
Derived unconditionally from `(f, ξ, S)` hypotheses alone via `bsde_exponential_bound`, the
pointwise identity `Y_n (S - Y_n)⁺ ≤ S⁺ (S - Y_n)⁺`, `bsde_f_sq_le`, and
`wienerItoIntegralProcess_doob_l2`. -/
private lemma sq_add_three_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

private lemma sq_signed_four_le (a b c d : ℝ) :
    (a - b - c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b + d), sq_nonneg (c + d)]

private lemma integrable_exp_mul_timeMeasureT {T : ℝ≥0} {γ : ℝ} (hγ : 0 ≤ γ)
    {g : ℝ≥0 → ℝ} (hg : Integrable g (timeMeasureT T)) :
    Integrable (fun s : ℝ≥0 ↦ Real.exp (γ * (s : ℝ)) * g s) (timeMeasureT T) :=
  hg.bdd_mul
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs.2) hγ))

set_option maxHeartbeats 800000 in -- Lemma 6.1 Young, Fubini & Doob L² assembly
theorem penalized_uniform_apriori_bounds {T Ly Lz : ℝ≥0}
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {S : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {Y : ℕ → ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {Z β βf : ℕ → PredictableL2 wienerMeasure wienerFiltration T}
    {Y₀ : ℕ → C(ℝ≥0, ℝ) → ℝ}
    (hf_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f t ω y₁ z₁ - f t ω y₂ z₂| ≤ (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    (hf0 : MemLp (fun p ↦ f p.1 p.2 0 0) 2
      (trimMeasureT (μ := wienerMeasure) T wienerFiltration))
    (hS_sp : IsStronglyPredictable wienerFiltration S)
    (hS_cont : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ S t ω) (Set.Icc 0 T))
    (hS_sup : MemLp (supPosOnIic T S) 2 wienerMeasure)
    (hξ_mem : MemLp ξ 2 wienerMeasure)
    (hsol : ∀ n, IsWienerBSDESolution T (penalizedDriver f S n) ξ (Y n) (Z n) (β n) (Y₀ n))
    (hY_sp : ∀ n, IsStronglyPredictable wienerFiltration (Y n))
    (hβf_ae : ∀ n, ⇑(βf n) =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ f z.1 z.2 (Y n z.1 z.2) (Z n z))
    (hproc_dec : ∀ n, ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      Y n t ω = Y₀ n ω - wienerDriftProcess T (βf n) t ω - penalizedPush S (Y n) n t ω +
        wienerItoIntegralProcess T (Z n) t ω)
    (hKT_dec : ∀ n, ∀ᵐ ω ∂wienerMeasure,
      penalizedPush S (Y n) n T ω =
        Y₀ n ω - ξ ω - wienerDriftProcess T (βf n) T ω + wienerItoIntegralProcess T (Z n) T ω)
    (hpen_int : ∀ n : ℕ, ∀ᵐ ω ∂wienerMeasure,
      IntegrableOn (fun s ↦ (n : ℝ) * max (S s ω - Y n s ω) 0) (Set.Ioc 0 T)
        brownianTimeMeasure)
    (hKT_mem : ∀ n, MemLp (penalizedPush S (Y n) n T) 2 wienerMeasure) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (∫ ω, (Y n 0 ω) ^ 2 ∂wienerMeasure) ≤ C ∧
      (∫ s in Set.Ioc 0 T, (∫ ω, (Y n s ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure) ≤ C ∧
      ‖Z n‖ ^ 2 ≤ C ∧
      (∫ ω, (penalizedPush S (Y n) n T ω) ^ 2 ∂wienerMeasure) ≤ C ∧
      ‖βf n‖ ^ 2 ≤ C ∧
      MemLp (supOnIic T (Y n)) 2 wienerMeasure ∧
      (∫ ω, (supOnIic T (Y n) ω) ^ 2 ∂wienerMeasure) ≤ C := by
  let μT := timeMeasureT T
  let α : ℝ := 2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2 + 1
  let θ : ℝ := 1 / 2
  let γ : ℝ := α + 1
  have hγ_pos : 0 < γ := by positivity
  let f0_prod := memLp_of_memLp_trim wienerFiltration.predictable_le_prod hf0
  let f0_norm_sq : ℝ := ∫ p, (f p.1 p.2 0 0) ^ 2 ∂(μT.prod wienerMeasure)
  have hf0_nn : 0 ≤ f0_norm_sq := integral_nonneg fun _ ↦ sq_nonneg _
  let ξ_sq : ℝ := ∫ ω, (ξ ω) ^ 2 ∂wienerMeasure
  have hξ_nn : 0 ≤ ξ_sq := integral_nonneg fun _ ↦ sq_nonneg _
  let S_sq : ℝ := ∫ ω, (supPosOnIic T S ω) ^ 2 ∂wienerMeasure
  have hS_nn : 0 ≤ S_sq := integral_nonneg fun _ ↦ sq_nonneg _
  let C₁ : ℝ := 4 * (ξ_sq + 3 * (T : ℝ) * f0_norm_sq)
  have hC₁_nn : 0 ≤ C₁ := by positivity
  let C₂ : ℝ := 4 * max 1 (max (3 * (T : ℝ) * (Ly : ℝ) ^ 2)
    (2 * (3 * (T : ℝ) * (Lz : ℝ) ^ 2 + 1)))
  have hC₂_nn : 0 ≤ C₂ := by positivity
  let ε : ℝ := 1 / (2 * (C₂ + 1))
  have hε_pos : 0 < ε := by positivity
  have hεC₂ : ε * C₂ ≤ 1 / 2 := by
    dsimp only [ε]
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  let C_lhs : ℝ := 2 * (Real.exp (γ * (T : ℝ)) * ξ_sq +
    Real.exp (γ * (T : ℝ)) * f0_norm_sq +
    (Real.exp (2 * γ * (T : ℝ)) / ε) * S_sq + ε * C₁)
  have hClhs_nn : 0 ≤ C_lhs := by positivity
  let C_K : ℝ := C₁ + C₂ * C_lhs
  have hCK_nn : 0 ≤ C_K := by positivity
  let C_βf : ℝ := 3 * (f0_norm_sq + (Ly : ℝ) ^ 2 * C_lhs + (Lz : ℝ) ^ 2 * (2 * C_lhs))
  have hCβf_nn : 0 ≤ C_βf := by positivity
  let C_sup : ℝ := 4 * (C_lhs + (T : ℝ) * C_βf + C_K + 4 * (2 * C_lhs))
  have hCsup_nn : 0 ≤ C_sup := by positivity
  let C : ℝ := max (2 * C_lhs) (max C_K (max C_βf C_sup))
  refine ⟨C, by positivity, fun n ↦ ?_⟩
  let Yn' : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
    Y₀ n ω - wienerDriftProcess T (β n) s ω + wienerItoIntegralProcess T (Z n) s ω
  have hYn_eq {s : ℝ≥0} (hs : s ≤ T) : Y n s =ᵐ[wienerMeasure] Yn' s :=
    (hsol n).process_eq.mono fun ω hω ↦ hω s hs
  have hYn_prod_eq : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Y n z.1 z.2) =ᵐ[μT.prod wienerMeasure]
      fun z ↦ Yn' z.1 z.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
      Measure.quasiMeasurePreserving_snd.ae (hsol n).process_eq] with z hz hp
    exact hp z.1 hz.2
  have hβ_prod := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp (β n))
  have hβf_prod := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp (βf n))
  have hZ_prod := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp (Z n))
  have hYn'_mem : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Yn' z.1 z.2) 2 (μT.prod wienerMeasure) := by
    have h0 := memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      (memLp_trim_of_ito_process T (hsol n).init_meas (hsol n).init_memLp (-(β n)) (Z n))
    refine h0.ae_eq ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
      Measure.quasiMeasurePreserving_snd.ae
        (MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
          T ContinuousMap.measurable_eval (-(β n))),
      Measure.quasiMeasurePreserving_snd.ae
        (MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
          T ContinuousMap.measurable_eval (β n)),
      Measure.quasiMeasurePreserving_snd.ae
        (Measure.ae_ae_of_ae_prod
          ((Measure.measurePreserving_swap (μ := wienerMeasure) (ν := μT)
            ).quasiMeasurePreserving.ae
            (ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_neg (β n)))))]
      with z hz hdneg hd hneg_ae
    have hdeq : wienerDriftProcess T (-(β n)) z.1 z.2 = -wienerDriftProcess T (β n) z.1 z.2 := by
      change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
          ContinuousMap.measurable_eval (-(β n)) z.1 z.2 =
        -MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
          ContinuousMap.measurable_eval (β n) z.1 z.2
      rw [hdneg z.1 hz.2, hd z.1 hz.2, ← integral_neg]
      refine integral_congr_ae ?_
      have hmt : ∀ᵐ s ∂μT, (-(β n)) (s, z.2) = -β n (s, z.2) := hneg_ae
      rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T hz.2]
      exact hmt.filter_mono ae_restrict_le
    dsimp only [Yn']; rw [hdeq]; ring
  have hYn_mem : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Y n z.1 z.2) 2 (μT.prod wienerMeasure) :=
    hYn'_mem.ae_eq hYn_prod_eq.symm
  -- Penalty cross-term `supPos S * n * max (S - Y n) 0` is integrable on `μT × wienerMeasure`.
  have hS_prod := memLp_of_memLp_trim wienerFiltration.predictable_le_prod
    (memLp_trim_of_supPos_memLp hS_sp hS_cont hS_sup)
  have hpen_prod_mem : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (n : ℝ) * max (S z.1 z.2 - Y n z.1 z.2) 0)
      2 (μT.prod wienerMeasure) := by
    have heq : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (n : ℝ) * max (S z.1 z.2 - Y n z.1 z.2) 0) =ᵐ[
        μT.prod wienerMeasure] fun z ↦ β n z - βf n z := by
      filter_upwards [ae_of_ae_trim wienerFiltration.predictable_le_prod (hsol n).driver_ae,
        ae_of_ae_trim wienerFiltration.predictable_le_prod (hβf_ae n)] with z hb hf
      rw [hb, hf]; unfold penalizedDriver; ring
    exact (hβ_prod.sub hβf_prod).ae_eq heq.symm
  have hSsup_prod : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ supPosOnIic T S z.2) 2
      (μT.prod wienerMeasure) := by
    have hsm : AEStronglyMeasurable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ supPosOnIic T S z.2)
        (μT.prod wienerMeasure) :=
      (supPosOnIic_aestronglyMeasurable hS_sp hS_cont).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    refine (memLp_two_iff_integrable_sq hsm).mpr ?_
    exact ((integrable_const (1 : ℝ) : Integrable (fun _ : ℝ≥0 ↦ (1 : ℝ)) μT).mul_prod
      hS_sup.integrable_sq).congr (ae_of_all _ fun z ↦ by simp)
  have hpen_dom_int : Integrable
      (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        2 * (supPosOnIic T S z.2 * ((n : ℝ) * max (S z.1 z.2 - Y n z.1 z.2) 0)))
      (μT.prod wienerMeasure) :=
    (hSsup_prod.integrable_mul hpen_prod_mem).const_mul 2
  -- Define `r s` and verify `hr_int` and `hr_bound` for `bsde_exponential_bound`.
  let r : ℝ≥0 → ℝ := fun s ↦
    (∫ ω, (f s ω 0 0) ^ 2 ∂wienerMeasure) +
      2 * ∫ ω, supPosOnIic T S ω * ((n : ℝ) * max (S s ω - Y n s ω) 0) ∂wienerMeasure
  have hr_int : Integrable r μT :=
    f0_prod.integrable_sq.integral_prod_left.add
      (hpen_dom_int.integral_prod_left.congr (ae_of_all _ fun s ↦ by
        dsimp only; rw [integral_const_mul]))
  have hr_bound : ∀ᵐ s ∂μT,
      ∫ ω, 2 * (Yn' s ω - (0 -
          wienerDriftProcess T (0 : PredictableL2 wienerMeasure wienerFiltration T) s ω +
          wienerItoIntegralProcess T (0 : PredictableL2 wienerMeasure wienerFiltration T) s ω)) *
        (β n - 0) (s, ω) ∂wienerMeasure ≤
        α * ∫ ω, (Yn' s ω - (0 -
          wienerDriftProcess T (0 : PredictableL2 wienerMeasure wienerFiltration T) s ω +
          wienerItoIntegralProcess T (0 : PredictableL2 wienerMeasure wienerFiltration T) s ω)) ^ 2
          ∂wienerMeasure +
        θ * ∫ ω, (Z n - 0) (s, ω) ^ 2 ∂wienerMeasure + r s := by
    -- Simplify `0` terms and apply pointwise Young + penalty domination.
    have hdrv := ae_of_ae_trim wienerFiltration.predictable_le_prod (hsol n).driver_ae
    have hsw_drv := Measure.ae_ae_of_ae_prod hdrv
    have hpt_all : ∀ᵐ z ∂(μT.prod wienerMeasure),
        2 * (Yn' z.1 z.2 * β n z) ≤
          α * (Yn' z.1 z.2) ^ 2 + θ * (Z n z) ^ 2 +
            ((f z.1 z.2 0 0) ^ 2 +
              2 * (supPosOnIic T S z.2 * ((n : ℝ) * max (S z.1 z.2 - Y n z.1 z.2) 0))) := by
      filter_upwards [hdrv, hYn_prod_eq,
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
        Measure.quasiMeasurePreserving_snd.ae hS_cont] with z hb hy hz hSc
      rw [hb, ← hy]
      unfold penalizedDriver
      have hlip := hf_lip z.1 z.2 (Y n z.1 z.2) 0 (Z n z) 0
      simp only [sub_zero] at hlip
      have h1 : 2 * (Y n z.1 z.2 * f z.1 z.2 (Y n z.1 z.2) (Z n z)) ≤
          α * (Y n z.1 z.2) ^ 2 + θ * (Z n z) ^ 2 + (f z.1 z.2 0 0) ^ 2 := by
        have htri := abs_add_le (f z.1 z.2 0 0) (f z.1 z.2 (Y n z.1 z.2) (Z n z) - f z.1 z.2 0 0)
        rw [show f z.1 z.2 0 0 + (f z.1 z.2 (Y n z.1 z.2) (Z n z) - f z.1 z.2 0 0) =
          f z.1 z.2 (Y n z.1 z.2) (Z n z) by ring] at htri
        have hprod : Y n z.1 z.2 * f z.1 z.2 (Y n z.1 z.2) (Z n z) ≤
            |Y n z.1 z.2| * (|f z.1 z.2 0 0| + (Ly : ℝ) * |Y n z.1 z.2| +
              (Lz : ℝ) * |Z n z|) :=
          (le_abs_self _).trans (by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
        set yv := Y n z.1 z.2
        set zv := Z n z
        set f0 := f z.1 z.2 0 0
        have hy1 : 2 * (|yv| * |f0|) ≤ yv ^ 2 + f0 ^ 2 := by
          have := sq_nonneg (|yv| - |f0|)
          rw [sub_sq, sq_abs, sq_abs] at this; linarith
        have hy2 : 2 * ((Lz : ℝ) * |yv| * |zv|) ≤
            2 * (Lz : ℝ) ^ 2 * yv ^ 2 + (1 / 2 : ℝ) * zv ^ 2 := by
          have := sq_nonneg (2 * (Lz : ℝ) * |yv| - |zv|)
          rw [sub_sq, mul_pow, mul_pow, sq_abs, sq_abs] at this; linarith
        have hsqy : |yv| * |yv| = yv ^ 2 := by rw [← sq, sq_abs]
        have hprod' : yv * f z.1 z.2 yv zv ≤
            |yv| * |f0| + (Ly : ℝ) * yv ^ 2 + (Lz : ℝ) * |yv| * |zv| := by
          have h1' : |yv| * (|f0| + (Ly : ℝ) * |yv| + (Lz : ℝ) * |zv|) =
              |yv| * |f0| + (Ly : ℝ) * (|yv| * |yv|) + (Lz : ℝ) * |yv| * |zv| := by ring
          rw [h1', hsqy] at hprod; exact hprod
        dsimp only [α, θ]; linarith
      have h2 : Y n z.1 z.2 * ((n : ℝ) * max (S z.1 z.2 - Y n z.1 z.2) 0) ≤
          supPosOnIic T S z.2 * ((n : ℝ) * max (S z.1 z.2 - Y n z.1 z.2) 0) := by
        rcases le_total (S z.1 z.2 - Y n z.1 z.2) 0 with hle | hge
        · simp [max_eq_right hle]
        · have hleS : Y n z.1 z.2 ≤ supPosOnIic T S z.2 :=
            (by linarith : Y n z.1 z.2 ≤ S z.1 z.2).trans
              ((le_max_left _ _).trans (le_supPosOnIic hz.2 hSc))
          exact mul_le_mul_of_nonneg_right hleS (mul_nonneg (Nat.cast_nonneg n) (le_max_right _ _))
      linarith
    let Z0 : PredictableL2 wienerMeasure wienerFiltration T := 0
    have h0_D_all := wienerDriftProcess_zero_ae_all T
    have h0_I : ∀ s ≤ T, wienerItoIntegralProcess T Z0 s =ᵐ[wienerMeasure] fun _ ↦ 0 :=
      fun _ hs ↦ wienerItoIntegralProcess_zero_ae hs
    have h_lhs_int := ((hYn'_mem.integrable_mul hβ_prod).const_mul 2).prod_right_ae
    have h_y2_int := hYn'_mem.integrable_sq.prod_right_ae
    have h_z2_int := hZ_prod.integrable_sq.prod_right_ae
    have h_f0_int := f0_prod.integrable_sq.prod_right_ae
    have h_p_int := hpen_dom_int.prod_right_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc, Measure.ae_ae_of_ae_prod hpt_all,
      h_lhs_int, h_y2_int, h_z2_int, h_f0_int, h_p_int]
      with s hs hpts hlhs hy2 hz2 hf0s hps
    have h0D_s := h0_D_all.mono fun ω h ↦ h s hs.2
    have h0I_s := h0_I s hs.2
    have hl_eq : (fun ω ↦ 2 * (Yn' s ω - (0 - wienerDriftProcess T Z0 s ω +
          wienerItoIntegralProcess T Z0 s ω)) * (β n - Z0) (s, ω)) =ᵐ[wienerMeasure]
        fun ω ↦ 2 * (Yn' s ω * β n (s, ω)) := by
      have hsub0 : β n - Z0 = β n := sub_zero _
      filter_upwards [h0D_s, h0I_s] with ω hd hi
      rw [hd, hi, hsub0]; ring
    have hy_eq : (fun ω ↦ (Yn' s ω - (0 - wienerDriftProcess T Z0 s ω +
          wienerItoIntegralProcess T Z0 s ω)) ^ 2) =ᵐ[wienerMeasure]
        fun ω ↦ (Yn' s ω) ^ 2 := by
      filter_upwards [h0D_s, h0I_s] with ω hd hi
      rw [hd, hi]; ring
    have hz_eq : (fun ω ↦ (Z n - Z0) (s, ω) ^ 2) =ᵐ[wienerMeasure] fun ω ↦ (Z n (s, ω)) ^ 2 := by
      have hsub0 : Z n - Z0 = Z n := sub_zero _
      exact ae_of_all _ fun ω ↦ by rw [hsub0]
    rw [integral_congr_ae hl_eq, integral_congr_ae hy_eq, integral_congr_ae hz_eq]
    have hmono := integral_mono_ae hlhs
      (((hy2.const_mul α).add (hz2.const_mul θ)).add (hf0s.add hps)) hpts
    refine hmono.trans_eq ?_
    have hi1 := integral_add ((hy2.const_mul α).add (hz2.const_mul θ)) (hf0s.add hps)
    have hi2 := integral_add (hy2.const_mul α) (hz2.const_mul θ)
    have hi3 := integral_add hf0s hps
    dsimp only [r, Pi.add_apply] at *
    rw [hi1, hi2, hi3, integral_const_mul, integral_const_mul, integral_const_mul]
  have hbound := bsde_exponential_bound (T := T) (γ := γ) (α := α) (θ := θ) hγ_pos
    (hsol n).init_meas stronglyMeasurable_const (hsol n).init_memLp (memLp_const 0)
    (β n) 0 (Z n) 0 r hr_int hr_bound
  dsimp only at hbound
  -- Finish algebra!
  have h0D_all := wienerDriftProcess_zero_ae_all T
  have h0I_s : ∀ s ≤ T,
      wienerItoIntegralProcess T (0 : PredictableL2 wienerMeasure wienerFiltration T) s
        =ᵐ[wienerMeasure] fun _ ↦ 0 := fun _ hs ↦ wienerItoIntegralProcess_zero_ae hs
  let IY : ℝ := ∫ s in Set.Ioc 0 T, (∫ ω, (Y n s ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure
  let I0 : ℝ := ∫ ω, (Y n 0 ω) ^ 2 ∂wienerMeasure
  let IZ : ℝ := ‖Z n‖ ^ 2
  let IK : ℝ := ∫ ω, (penalizedPush S (Y n) n T ω) ^ 2 ∂wienerMeasure
  let Iβf : ℝ := ‖βf n‖ ^ 2
  let LHS : ℝ := I0 + IY + (1 / 2 : ℝ) * IZ
  have hI0_eq : ∫ ω, (Yn' 0 ω - (0 - wienerDriftProcess T 0 0 ω +
      wienerItoIntegralProcess T 0 0 ω)) ^ 2 ∂wienerMeasure = I0 := by
    refine integral_congr_ae ?_
    filter_upwards [hYn_eq zero_le, h0D_all, h0I_s 0 zero_le] with ω hy hd hi
    rw [← hy, hd 0 zero_le, hi]; ring
  have hIT_eq : ∫ ω, (Yn' T ω - (0 - wienerDriftProcess T 0 T ω +
      wienerItoIntegralProcess T 0 T ω)) ^ 2 ∂wienerMeasure = ξ_sq := by
    refine integral_congr_ae ?_
    filter_upwards [hYn_eq le_rfl, (hsol n).terminal_ae, h0D_all, h0I_s T le_rfl]
      with ω hy ht hd hi
    rw [← hy, ht, hd T le_rfl, hi]; ring
  have hIY_le : IY ≤ ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) *
      (∫ ω, (Yn' s ω - (0 - wienerDriftProcess T 0 s ω +
        wienerItoIntegralProcess T 0 s ω)) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure := by
    have hcon : ∀ᵐ s ∂μT, (∫ ω, (Yn' s ω - (0 - wienerDriftProcess T 0 s ω +
        wienerItoIntegralProcess T 0 s ω)) ^ 2 ∂wienerMeasure) =
        ∫ ω, (Y n s ω) ^ 2 ∂wienerMeasure := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      refine integral_congr_ae ?_
      filter_upwards [hYn_eq hs.2, h0D_all, h0I_s s hs.2] with ω hy hd hi
      rw [← hy, hd s hs.2, hi]; ring
    have hφ_int : Integrable (fun s ↦ ∫ ω, (Y n s ω) ^ 2 ∂wienerMeasure) μT :=
      hYn_mem.integrable_sq.integral_prod_left
    have hφ_e : Integrable (fun s : ℝ≥0 ↦ Real.exp (γ * (s : ℝ)) *
        ∫ ω, (Y n s ω) ^ 2 ∂wienerMeasure) μT :=
      integrable_exp_mul_timeMeasureT hγ_pos.le hφ_int
    have hcon_e : (fun s : ℝ≥0 ↦ Real.exp (γ * (s : ℝ)) *
        ∫ ω, (Yn' s ω - (0 - wienerDriftProcess T 0 s ω +
          wienerItoIntegralProcess T 0 s ω)) ^ 2 ∂wienerMeasure) =ᵐ[μT]
        fun s : ℝ≥0 ↦ Real.exp (γ * (s : ℝ)) * ∫ ω, (Y n s ω) ^ 2 ∂wienerMeasure :=
      hcon.mono fun s hs ↦ by dsimp only; rw [hs]
    change (∫ s, ∫ ω, (Y n s ω) ^ 2 ∂wienerMeasure ∂μT) ≤
      ∫ s : ℝ≥0, Real.exp (γ * (s : ℝ)) *
        ∫ ω, (Yn' s ω - (0 - wienerDriftProcess T 0 s ω +
          wienerItoIntegralProcess T 0 s ω)) ^ 2 ∂wienerMeasure ∂μT
    rw [integral_congr_ae hcon_e]
    refine integral_mono_ae hφ_int hφ_e ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h1le : 1 ≤ Real.exp (γ * (s : ℝ)) :=
      Real.one_le_exp (mul_nonneg hγ_pos.le s.coe_nonneg)
    nlinarith [integral_nonneg (μ := wienerMeasure) fun ω ↦ sq_nonneg (Y n s ω)]
  have hIZ_le : IZ ≤ ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) *
      (∫ ω, (Z n - 0) (s, ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure := by
    have hψ_int : Integrable (fun s ↦ ∫ ω, (Z n (s, ω)) ^ 2 ∂wienerMeasure) μT :=
      hZ_prod.integrable_sq.integral_prod_left
    have hψ_e : Integrable (fun s : ℝ≥0 ↦ Real.exp (γ * (s : ℝ)) *
        ∫ ω, (Z n (s, ω)) ^ 2 ∂wienerMeasure) μT :=
      integrable_exp_mul_timeMeasureT hγ_pos.le hψ_int
    have hIZ_eq : IZ = ∫ s, ∫ ω, (Z n (s, ω)) ^ 2 ∂wienerMeasure ∂μT := by
      dsimp only [IZ]; rw [predictableL2_norm_sq_eq (Z n)]
      exact integral_prod _ hZ_prod.integrable_sq
    rw [hIZ_eq]
    refine (integral_mono_ae hψ_int hψ_e ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
      have h1le : 1 ≤ Real.exp (γ * (s : ℝ)) :=
        Real.one_le_exp (mul_nonneg hγ_pos.le s.coe_nonneg)
      nlinarith [integral_nonneg (μ := wienerMeasure) fun ω ↦ sq_nonneg (Z n (s, ω))]
    · exact integral_congr_ae (ae_of_all _ fun s ↦ by
        have hsub0 : Z n - (0 : PredictableL2 wienerMeasure wienerFiltration T) = Z n :=
          sub_zero _
        dsimp only; rw [hsub0])
  have hrhs_le : ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * r s ∂brownianTimeMeasure ≤
      Real.exp (γ * (T : ℝ)) * f0_norm_sq +
        (Real.exp (2 * γ * (T : ℝ)) / ε) * S_sq + ε * IK := by
    have hre : Integrable (fun s : ℝ≥0 ↦ Real.exp (γ * (s : ℝ)) * r s) μT :=
      integrable_exp_mul_timeMeasureT hγ_pos.le hr_int
    have h1 : ∫ s, Real.exp (γ * (s : ℝ)) * r s ∂μT ≤
        Real.exp (γ * (T : ℝ)) * ∫ s, r s ∂μT := by
      refine (integral_mono_ae hre (hr_int.const_mul _) ?_).trans_eq (integral_const_mul _ _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hr_nn : 0 ≤ r s := add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
        (mul_nonneg (by norm_num) (integral_nonneg_of_ae (hS_cont.mono fun ω hc ↦
          mul_nonneg (supPosOnIic_nonneg hc)
            (mul_nonneg (Nat.cast_nonneg n) (le_max_right _ _)))))
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs.2) hγ_pos.le)) hr_nn
    have h_int_r : ∫ s, r s ∂μT =
        f0_norm_sq + 2 * ∫ ω, supPosOnIic T S ω * penalizedPush S (Y n) n T ω ∂wienerMeasure := by
      dsimp only [r]
      rw [integral_add f0_prod.integrable_sq.integral_prod_left
        (hpen_dom_int.integral_prod_left.congr (ae_of_all _ fun s ↦ by
          dsimp only; rw [integral_const_mul]))]
      congr 1
      · exact (integral_prod _ f0_prod.integrable_sq).symm
      · rw [integral_const_mul]
        have hfub := integral_prod_symm _ (hSsup_prod.integrable_mul hpen_prod_mem)
        have h1' : ∫ s, ∫ ω, supPosOnIic T S ω * ((n : ℝ) * max (S s ω - Y n s ω) 0)
            ∂wienerMeasure ∂μT =
            ∫ ω, ∫ s in Set.Ioc 0 T, supPosOnIic T S ω * ((n : ℝ) * max (S s ω - Y n s ω) 0)
              ∂brownianTimeMeasure ∂wienerMeasure := by
          exact (integral_prod (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
            supPosOnIic T S z.2 * ((n : ℝ) * max (S z.1 z.2 - Y n z.1 z.2) 0))
            (hSsup_prod.integrable_mul hpen_prod_mem)).symm.trans hfub
        rw [h1']; congr 1; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only
        rw [integral_const_mul, integral_const_mul]; unfold penalizedPush; ring
    have hyoung : 2 * Real.exp (γ * (T : ℝ)) *
        ∫ ω, supPosOnIic T S ω * penalizedPush S (Y n) n T ω ∂wienerMeasure ≤
        (Real.exp (2 * γ * (T : ℝ)) / ε) * S_sq + ε * IK := by
      have hpt : ∀ ω, 2 * Real.exp (γ * (T : ℝ)) *
          (supPosOnIic T S ω * penalizedPush S (Y n) n T ω) ≤
          (Real.exp (2 * γ * (T : ℝ)) / ε) * (supPosOnIic T S ω) ^ 2 +
            ε * (penalizedPush S (Y n) n T ω) ^ 2 := fun ω ↦ by
        have hsq := sq_nonneg (Real.exp (γ * (T : ℝ)) * supPosOnIic T S ω -
          ε * penalizedPush S (Y n) n T ω)
        have hexp2 : Real.exp (γ * (T : ℝ)) ^ 2 = Real.exp (2 * γ * (T : ℝ)) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have hmul : 2 * ε * Real.exp (γ * (T : ℝ)) *
            (supPosOnIic T S ω * penalizedPush S (Y n) n T ω) ≤
            Real.exp (2 * γ * (T : ℝ)) * (supPosOnIic T S ω) ^ 2 +
              ε ^ 2 * (penalizedPush S (Y n) n T ω) ^ 2 := by
          rw [sub_sq, mul_pow, mul_pow, hexp2] at hsq; linarith
        have hdiv := div_le_div_of_nonneg_right hmul hε_pos.le
        have hne : ε ≠ 0 := hε_pos.ne'
        have hlhs : 2 * ε * Real.exp (γ * (T : ℝ)) *
            (supPosOnIic T S ω * penalizedPush S (Y n) n T ω) / ε =
            2 * Real.exp (γ * (T : ℝ)) *
              (supPosOnIic T S ω * penalizedPush S (Y n) n T ω) := by
          rw [show 2 * ε * Real.exp (γ * (T : ℝ)) *
              (supPosOnIic T S ω * penalizedPush S (Y n) n T ω) =
            (2 * Real.exp (γ * (T : ℝ)) *
              (supPosOnIic T S ω * penalizedPush S (Y n) n T ω)) * ε by ring,
            mul_div_cancel_right₀ _ hne]
        have hrhs : (Real.exp (2 * γ * (T : ℝ)) * (supPosOnIic T S ω) ^ 2 +
            ε ^ 2 * (penalizedPush S (Y n) n T ω) ^ 2) / ε =
            (Real.exp (2 * γ * (T : ℝ)) / ε) * (supPosOnIic T S ω) ^ 2 +
              ε * (penalizedPush S (Y n) n T ω) ^ 2 := by
          rw [add_div, mul_div_right_comm (Real.exp (2 * γ * (T : ℝ))),
            mul_div_right_comm (ε ^ 2), show ε ^ 2 / ε = ε by rw [sq, mul_div_cancel_left₀ _ hne]]
        rwa [hlhs, hrhs] at hdiv
      have hi_l := (hS_sup.integrable_mul (hKT_mem n)).const_mul (2 * Real.exp (γ * (T : ℝ)))
      have hi_r := (hS_sup.integrable_sq.const_mul (Real.exp (2 * γ * (T : ℝ)) / ε)).add
        ((hKT_mem n).integrable_sq.const_mul ε)
      calc 2 * Real.exp (γ * (T : ℝ)) *
              ∫ ω, supPosOnIic T S ω * penalizedPush S (Y n) n T ω ∂wienerMeasure
          = ∫ ω, 2 * Real.exp (γ * (T : ℝ)) *
              (supPosOnIic T S ω * penalizedPush S (Y n) n T ω) ∂wienerMeasure :=
            (integral_const_mul _ _).symm
        _ ≤ ∫ ω, (Real.exp (2 * γ * (T : ℝ)) / ε) * (supPosOnIic T S ω) ^ 2 +
              ε * (penalizedPush S (Y n) n T ω) ^ 2 ∂wienerMeasure := integral_mono hi_l hi_r hpt
        _ = (Real.exp (2 * γ * (T : ℝ)) / ε) * S_sq + ε * IK := by
            rw [integral_add (hS_sup.integrable_sq.const_mul _)
              ((hKT_mem n).integrable_sq.const_mul _),
              integral_const_mul, integral_const_mul]
    calc ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * r s ∂brownianTimeMeasure
        ≤ Real.exp (γ * (T : ℝ)) * ∫ s, r s ∂μT := h1
      _ = Real.exp (γ * (T : ℝ)) * f0_norm_sq +
            2 * Real.exp (γ * (T : ℝ)) *
              ∫ ω, supPosOnIic T S ω * penalizedPush S (Y n) n T ω ∂wienerMeasure := by
          rw [h_int_r]; ring
      _ ≤ Real.exp (γ * (T : ℝ)) * f0_norm_sq +
            (Real.exp (2 * γ * (T : ℝ)) / ε) * S_sq + ε * IK := by linarith
  have hLHS_raw : LHS ≤ Real.exp (γ * (T : ℝ)) * ξ_sq + Real.exp (γ * (T : ℝ)) * f0_norm_sq +
      (Real.exp (2 * γ * (T : ℝ)) / ε) * S_sq + ε * IK := by
    rw [hI0_eq, hIT_eq] at hbound
    have hga : γ - α = 1 := by dsimp only [γ]; ring
    have h1t : 1 - θ = 1 / 2 := by dsimp only [θ]; norm_num
    rw [hga, h1t, one_mul] at hbound
    dsimp only [LHS]; linarith
  -- Bound `Iβf` and `IK` in terms of `LHS`.
  have hIβf_le : Iβf ≤ 3 * (f0_norm_sq + (Ly : ℝ) ^ 2 * IY + (Lz : ℝ) ^ 2 * IZ) := by
    dsimp only [Iβf]; rw [predictableL2_norm_sq_eq (βf n)]
    have hpt : (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (βf n p) ^ 2) ≤ᵐ[μT.prod wienerMeasure]
        fun p ↦ 3 * ((f p.1 p.2 0 0) ^ 2 + (Ly : ℝ) ^ 2 * (Y n p.1 p.2) ^ 2 +
          (Lz : ℝ) ^ 2 * (Z n p) ^ 2) := by
      filter_upwards [ae_of_ae_trim wienerFiltration.predictable_le_prod (hβf_ae n)] with p hp
      rw [hp]; exact bsde_f_sq_le hf_lip p.1 p.2 (Y n p.1 p.2) (Z n p)
    have hdom := ((f0_prod.integrable_sq.add (hYn_mem.integrable_sq.const_mul ((Ly : ℝ) ^ 2))).add
      (hZ_prod.integrable_sq.const_mul ((Lz : ℝ) ^ 2))).const_mul 3
    refine (integral_mono_ae hβf_prod.integrable_sq hdom hpt).trans_eq ?_
    rw [integral_const_mul]
    congr 1
    have hi1 : ∫ p, (f p.1 p.2 0 0 ^ 2 + (Ly : ℝ) ^ 2 * Y n p.1 p.2 ^ 2) +
          (Lz : ℝ) ^ 2 * Z n p ^ 2 ∂(μT.prod wienerMeasure) =
        (∫ p, f p.1 p.2 0 0 ^ 2 + (Ly : ℝ) ^ 2 * Y n p.1 p.2 ^ 2 ∂(μT.prod wienerMeasure)) +
          ∫ p, (Lz : ℝ) ^ 2 * Z n p ^ 2 ∂(μT.prod wienerMeasure) :=
      integral_add (f0_prod.integrable_sq.add (hYn_mem.integrable_sq.const_mul ((Ly : ℝ) ^ 2)))
        (hZ_prod.integrable_sq.const_mul ((Lz : ℝ) ^ 2))
    have hi2 : ∫ p, f p.1 p.2 0 0 ^ 2 + (Ly : ℝ) ^ 2 * Y n p.1 p.2 ^ 2
          ∂(μT.prod wienerMeasure) =
        (∫ p, f p.1 p.2 0 0 ^ 2 ∂(μT.prod wienerMeasure)) +
          ∫ p, (Ly : ℝ) ^ 2 * Y n p.1 p.2 ^ 2 ∂(μT.prod wienerMeasure) :=
      integral_add f0_prod.integrable_sq (hYn_mem.integrable_sq.const_mul ((Ly : ℝ) ^ 2))
    change (∫ p, ((f p.1 p.2 0 0 ^ 2 + (Ly : ℝ) ^ 2 * Y n p.1 p.2 ^ 2) +
        (Lz : ℝ) ^ 2 * Z n p ^ 2) ∂(μT.prod wienerMeasure)) = _
    rw [hi1, hi2, integral_const_mul, integral_const_mul]
    have hIY_eq : ∫ p, (Y n p.1 p.2) ^ 2 ∂(μT.prod wienerMeasure) = IY :=
      integral_prod _ hYn_mem.integrable_sq
    have hIZ_eq : ∫ p, (Z n p) ^ 2 ∂(μT.prod wienerMeasure) = IZ :=
      (predictableL2_norm_sq_eq (Z n)).symm
    rw [hIY_eq, hIZ_eq]
  have hIK_le : IK ≤ C₁ + C₂ * LHS := by
    have hD_sup := drift_sup_l2_le (βf n)
    have hDT_mem : MemLp (wienerDriftProcess T (βf n) T) 2 wienerMeasure := by
      refine hD_sup.1.mono'
        (((MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
          T ContinuousMap.measurable_eval (βf n)).stronglyAdapted T).mono
          (wienerFiltration.le T)).aestronglyMeasurable ?_
      filter_upwards
        [MathFin.FilteredIto.driftContinuousMod_continuousOn
          T ContinuousMap.measurable_eval (βf n)] with ω hc
      rw [Real.norm_eq_abs]; exact le_supOnIic le_rfl hc
    have hDT_bd : ∫ ω, (wienerDriftProcess T (βf n) T ω) ^ 2 ∂wienerMeasure ≤
        (T : ℝ) * Iβf := by
      refine (integral_mono_ae hDT_mem.integrable_sq hD_sup.1.integrable_sq ?_).trans hD_sup.2
      filter_upwards
        [MathFin.FilteredIto.driftContinuousMod_continuousOn
          T ContinuousMap.measurable_eval (βf n)] with ω hc
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (le_supOnIic le_rfl hc) 2
      rwa [sq_abs] at h1
    have hMT_mem : MemLp (wienerItoIntegralProcess T (Z n) T) 2 wienerMeasure :=
      (Lp.memLp (wienerItoIntegralAt T T (Z n))).ae_eq
        (wienerItoIntegralProcess_modification T (Z n) le_rfl).symm
    have hMT_bd : ∫ ω, (wienerItoIntegralProcess T (Z n) T ω) ^ 2 ∂wienerMeasure ≤ IZ :=
      wienerItoIntegralProcess_second_moment_le T (Z n) le_rfl
    have hM0_ae := wienerItoIntegralProcess_at_zero_ae T (Z n)
    have hYn0_eq : Y n 0 =ᵐ[wienerMeasure] Y₀ n := by
      filter_upwards [(hsol n).process_eq,
        MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
          T ContinuousMap.measurable_eval (β n), hM0_ae] with ω hp hd hi
      have h0 := hp 0 zero_le
      have hD0 : wienerDriftProcess T (β n) 0 ω = 0 := by
        change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
            ContinuousMap.measurable_eval (β n) 0 ω = 0
        rw [hd 0 zero_le]; simp
      rw [h0, hD0, hi]; ring
    have hpt4 : (fun ω ↦ (penalizedPush S (Y n) n T ω) ^ 2) ≤ᵐ[wienerMeasure]
        fun ω ↦ 4 * ((Y₀ n ω) ^ 2 + (ξ ω) ^ 2 +
          (wienerDriftProcess T (βf n) T ω) ^ 2 + (wienerItoIntegralProcess T (Z n) T ω) ^ 2) :=
      (hKT_dec n).mono fun ω hω ↦ by
        dsimp only; rw [hω]; exact sq_signed_four_le _ _ _ _
    have hsum_int := (((((hsol n).init_memLp.integrable_sq.add hξ_mem.integrable_sq).add
      hDT_mem.integrable_sq).add hMT_mem.integrable_sq).const_mul 4)
    have hI0_init : ∫ ω, (Y₀ n ω) ^ 2 ∂wienerMeasure = I0 :=
      integral_congr_ae (hYn0_eq.symm.mono fun ω hω ↦ by simp [hω])
    have hIK4 : IK ≤ 4 * (I0 + ξ_sq + (T : ℝ) * Iβf + IZ) := by
      have hi_01 := (hsol n).init_memLp.integrable_sq.add hξ_mem.integrable_sq
      have hi_012 := hi_01.add hDT_mem.integrable_sq
      have hsum_eq : ∫ ω, 4 * ((Y₀ n ω) ^ 2 + (ξ ω) ^ 2 +
            (wienerDriftProcess T (βf n) T ω) ^ 2 +
            (wienerItoIntegralProcess T (Z n) T ω) ^ 2) ∂wienerMeasure =
          4 * (I0 + ξ_sq + (∫ ω, (wienerDriftProcess T (βf n) T ω) ^ 2 ∂wienerMeasure) +
            (∫ ω, (wienerItoIntegralProcess T (Z n) T ω) ^ 2 ∂wienerMeasure)) := by
        have h1 : ∫ ω, ((Y₀ n ω ^ 2 + ξ ω ^ 2) + wienerDriftProcess T (βf n) T ω ^ 2) +
            wienerItoIntegralProcess T (Z n) T ω ^ 2 ∂wienerMeasure =
          (∫ ω, (Y₀ n ω ^ 2 + ξ ω ^ 2) + wienerDriftProcess T (βf n) T ω ^ 2 ∂wienerMeasure) +
            ∫ ω, wienerItoIntegralProcess T (Z n) T ω ^ 2 ∂wienerMeasure :=
          integral_add hi_012 hMT_mem.integrable_sq
        have h2 : ∫ ω, (Y₀ n ω ^ 2 + ξ ω ^ 2) + wienerDriftProcess T (βf n) T ω ^ 2
            ∂wienerMeasure =
          (∫ ω, Y₀ n ω ^ 2 + ξ ω ^ 2 ∂wienerMeasure) +
            ∫ ω, wienerDriftProcess T (βf n) T ω ^ 2 ∂wienerMeasure :=
          integral_add hi_01 hDT_mem.integrable_sq
        have h3 : ∫ ω, Y₀ n ω ^ 2 + ξ ω ^ 2 ∂wienerMeasure =
          (∫ ω, Y₀ n ω ^ 2 ∂wienerMeasure) + ∫ ω, ξ ω ^ 2 ∂wienerMeasure :=
          integral_add (hsol n).init_memLp.integrable_sq hξ_mem.integrable_sq
        rw [integral_const_mul, h1, h2, h3, hI0_init]
      have hm := integral_mono_ae (hKT_mem n).integrable_sq hsum_int hpt4
      change IK ≤ ∫ ω, 4 * ((Y₀ n ω) ^ 2 + (ξ ω) ^ 2 +
          (wienerDriftProcess T (βf n) T ω) ^ 2 +
          (wienerItoIntegralProcess T (Z n) T ω) ^ 2) ∂wienerMeasure at hm
      rw [hsum_eq] at hm; linarith [hm, hDT_bd, hMT_bd]
    have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ ↦ sq_nonneg _
    have hIY_nn : 0 ≤ IY := integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hIZ_nn : 0 ≤ IZ := sq_nonneg _
    have hc0 : (1 : ℝ) ≤ max 1 (max (3 * (T : ℝ) * (Ly : ℝ) ^ 2)
        (2 * (3 * (T : ℝ) * (Lz : ℝ) ^ 2 + 1))) := le_max_left _ _
    have hcY : 3 * (T : ℝ) * (Ly : ℝ) ^ 2 ≤ max 1 (max (3 * (T : ℝ) * (Ly : ℝ) ^ 2)
        (2 * (3 * (T : ℝ) * (Lz : ℝ) ^ 2 + 1))) := (le_max_left _ _).trans (le_max_right _ _)
    have hcZ : 2 * (3 * (T : ℝ) * (Lz : ℝ) ^ 2 + 1) ≤ max 1 (max (3 * (T : ℝ) * (Ly : ℝ) ^ 2)
        (2 * (3 * (T : ℝ) * (Lz : ℝ) ^ 2 + 1))) := (le_max_right _ _).trans (le_max_right _ _)
    have h1' : I0 ≤ max 1 (max (3 * (T : ℝ) * (Ly : ℝ) ^ 2)
        (2 * (3 * (T : ℝ) * (Lz : ℝ) ^ 2 + 1))) * I0 :=
      by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc0 hI0_nn
    have h2' : 3 * (T : ℝ) * (Ly : ℝ) ^ 2 * IY ≤ max 1 (max (3 * (T : ℝ) * (Ly : ℝ) ^ 2)
        (2 * (3 * (T : ℝ) * (Lz : ℝ) ^ 2 + 1))) * IY :=
      mul_le_mul_of_nonneg_right hcY hIY_nn
    have h3' : (3 * (T : ℝ) * (Lz : ℝ) ^ 2 + 1) * IZ ≤
        max 1 (max (3 * (T : ℝ) * (Ly : ℝ) ^ 2)
          (2 * (3 * (T : ℝ) * (Lz : ℝ) ^ 2 + 1))) * ((1 / 2 : ℝ) * IZ) :=
      by have h := mul_le_mul_of_nonneg_right hcZ (by positivity : 0 ≤ (1 / 2 : ℝ) * IZ)
         linarith
    have h4' : (T : ℝ) * Iβf ≤
        3 * (T : ℝ) * f0_norm_sq + 3 * (T : ℝ) * (Ly : ℝ) ^ 2 * IY +
          3 * (T : ℝ) * (Lz : ℝ) ^ 2 * IZ := by
      have h := mul_le_mul_of_nonneg_left hIβf_le T.coe_nonneg
      linarith
    dsimp only [C₁, C₂, LHS]; linarith
  have hLHS_le : LHS ≤ C_lhs := by
    dsimp only [C_lhs]
    have h1 := mul_le_mul_of_nonneg_left hIK_le hε_pos.le
    have hLHS_nn : 0 ≤ LHS := by
      dsimp only [LHS, I0, IY, IZ]
      have : 0 ≤ I0 := integral_nonneg fun _ ↦ sq_nonneg _
      have : 0 ≤ IY := integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      positivity
    have h2' : ε * (C₂ * LHS) ≤ (1 / 2 : ℝ) * LHS := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hεC₂ hLHS_nn
    linarith [hLHS_raw, h1, h2']
  have hIK_bd : IK ≤ C_K := by
    dsimp only [C_K]; exact hIK_le.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hLHS_le hC₂_nn) C₁)
  have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ ↦ sq_nonneg _
  have hIY_nn : 0 ≤ IY := integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hIZ_nn : 0 ≤ IZ := sq_nonneg _
  have hI0_bd : I0 ≤ C_lhs := by dsimp only [LHS] at hLHS_le; linarith
  have hIY_bd : IY ≤ C_lhs := by dsimp only [LHS] at hLHS_le; linarith
  have hIZ_bd : IZ ≤ 2 * C_lhs := by dsimp only [LHS] at hLHS_le; linarith
  have hIβf_bd : Iβf ≤ C_βf := by
    dsimp only [C_βf]; nlinarith [sq_nonneg (Ly : ℝ), sq_nonneg (Lz : ℝ)]
  -- Supremum bound for `Y n` via `wienerItoIntegralProcess_doob_l2` and `drift_sup_l2_le`.
  have hY_cont : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ Y n t ω) (Set.Icc 0 T) :=
    ae_continuousOn_of_bsde_sol (hsol n)
  have hD_sup := drift_sup_l2_le (βf n)
  have hM_sup := wienerItoIntegralProcess_doob_l2 T (Z n)
  have hsup_pt : ∀ᵐ ω ∂wienerMeasure,
      (supOnIic T (Y n) ω) ^ 2 ≤
        4 * ((Y₀ n ω) ^ 2 + (supOnIic T (wienerDriftProcess T (βf n)) ω) ^ 2 +
          (penalizedPush S (Y n) n T ω) ^ 2 +
          (supOnIic T (wienerItoIntegralProcess T (Z n)) ω) ^ 2) := by
    have hDc := MathFin.FilteredIto.driftContinuousMod_continuousOn
      T ContinuousMap.measurable_eval (βf n)
    have hMc := wienerItoIntegralProcess_continuousOn T (Z n)
    filter_upwards [hproc_dec n, hY_cont, hDc, hMc, hpen_int n] with ω hp hYc hDω hMω hpi
    let R : ℝ := |Y₀ n ω| + supOnIic T (wienerDriftProcess T (βf n)) ω +
      penalizedPush S (Y n) n T ω + supOnIic T (wienerItoIntegralProcess T (Z n)) ω
    have hR_nn : 0 ≤ R := by
      have h1 := supOnIic_nonneg hDω
      have h2 := penalizedPush_nonneg S (Y n) n T ω
      have h3 := supOnIic_nonneg hMω
      positivity
    have hsup_le : supOnIic T (Y n) ω ≤ R := by
      refine ciSup_le fun t ↦ ?_
      rw [hp t t.property]
      have hd_le := le_supOnIic t.property hDω
      have hm_le := le_supOnIic t.property hMω
      have hk_nn := penalizedPush_nonneg S (Y n) n t ω
      have hk_le : penalizedPush S (Y n) n t ω ≤ penalizedPush S (Y n) n T ω := by
        dsimp only [penalizedPush]
        have hI : IntegrableOn (fun s ↦ (n : ℝ) * max (S s ω - Y n s ω) 0)
            (Set.Ioc 0 T) brownianTimeMeasure := hpi
        rw [← integral_const_mul, ← integral_const_mul]
        exact setIntegral_mono_set hI (ae_of_all _ fun _ ↦
          mul_nonneg (Nat.cast_nonneg n) (le_max_right _ _))
          (Eventually.of_forall (Set.Ioc_subset_Ioc_right t.property))
      calc |Y₀ n ω - wienerDriftProcess T (βf n) t ω - penalizedPush S (Y n) n t ω +
              wienerItoIntegralProcess T (Z n) t ω|
          ≤ |Y₀ n ω| + |wienerDriftProcess T (βf n) t ω| + |penalizedPush S (Y n) n t ω| +
              |wienerItoIntegralProcess T (Z n) t ω| := by
            have t1 := abs_add_le
              (Y₀ n ω - wienerDriftProcess T (βf n) t ω - penalizedPush S (Y n) n t ω)
              (wienerItoIntegralProcess T (Z n) t ω)
            have t2 := abs_sub
              (Y₀ n ω - wienerDriftProcess T (βf n) t ω) (penalizedPush S (Y n) n t ω)
            have t3 := abs_sub (Y₀ n ω) (wienerDriftProcess T (βf n) t ω)
            linarith
        _ ≤ R := by
            rw [abs_of_nonneg hk_nn]
            have hd' : |wienerDriftProcess T (βf n) t ω| ≤
                supOnIic T (wienerDriftProcess T (βf n)) ω := hd_le
            dsimp only [R]; linarith
    have hsq := pow_le_pow_left₀ (supOnIic_nonneg hYc) hsup_le 2
    refine hsq.trans ?_
    have h4 := sq_signed_four_le (|Y₀ n ω|)
      (-supOnIic T (wienerDriftProcess T (βf n)) ω)
      (-penalizedPush S (Y n) n T ω)
      (supOnIic T (wienerItoIntegralProcess T (Z n)) ω)
    simpa only [R, sub_neg_eq_add, neg_sq, sq_abs] using h4
  have hsup_dom : Integrable (fun ω ↦
      4 * ((Y₀ n ω) ^ 2 + (supOnIic T (wienerDriftProcess T (βf n)) ω) ^ 2 +
        (penalizedPush S (Y n) n T ω) ^ 2 +
        (supOnIic T (wienerItoIntegralProcess T (Z n)) ω) ^ 2)) wienerMeasure :=
    ((((hsol n).init_memLp.integrable_sq.add hD_sup.1.integrable_sq).add
      (hKT_mem n).integrable_sq).add hM_sup.1.integrable_sq).const_mul 4
  have hsup_sm := supOnIic_aestronglyMeasurable (T := T) (hY_sp n) hY_cont
  have hsup_int : Integrable (fun ω ↦ (supOnIic T (Y n) ω) ^ 2) wienerMeasure :=
    hsup_dom.mono' (hsup_sm.pow 2) (hsup_pt.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hω)
  have hsup_mem : MemLp (supOnIic T (Y n)) 2 wienerMeasure :=
    (memLp_two_iff_integrable_sq hsup_sm).mpr hsup_int
  have hsup_bd : ∫ ω, (supOnIic T (Y n) ω) ^ 2 ∂wienerMeasure ≤ C_sup := by
    have hM0_ae := wienerItoIntegralProcess_at_zero_ae T (Z n)
    have hI0_init : ∫ ω, (Y₀ n ω) ^ 2 ∂wienerMeasure = I0 := by
      refine integral_congr_ae ?_
      filter_upwards [(hsol n).process_eq,
        MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
          T ContinuousMap.measurable_eval (β n), hM0_ae] with ω hp hd hi
      have h0 := hp 0 zero_le
      have hD0 : wienerDriftProcess T (β n) 0 ω = 0 := by
        change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
            ContinuousMap.measurable_eval (β n) 0 ω = 0
        rw [hd 0 zero_le]; simp
      rw [h0, hD0, hi]; ring
    refine (integral_mono_ae hsup_int hsup_dom hsup_pt).trans ?_
    rw [integral_const_mul]
    have hi_01 := (hsol n).init_memLp.integrable_sq.add hD_sup.1.integrable_sq
    have hi_012 := hi_01.add (hKT_mem n).integrable_sq
    have h1' : ∫ ω, ((Y₀ n ω ^ 2 + supOnIic T (wienerDriftProcess T (βf n)) ω ^ 2) +
          penalizedPush S (Y n) n T ω ^ 2) +
          supOnIic T (wienerItoIntegralProcess T (Z n)) ω ^ 2 ∂wienerMeasure =
        (∫ ω, (Y₀ n ω ^ 2 + supOnIic T (wienerDriftProcess T (βf n)) ω ^ 2) +
          penalizedPush S (Y n) n T ω ^ 2 ∂wienerMeasure) +
          ∫ ω, supOnIic T (wienerItoIntegralProcess T (Z n)) ω ^ 2 ∂wienerMeasure :=
      integral_add hi_012 hM_sup.1.integrable_sq
    have h2' : ∫ ω, (Y₀ n ω ^ 2 + supOnIic T (wienerDriftProcess T (βf n)) ω ^ 2) +
          penalizedPush S (Y n) n T ω ^ 2 ∂wienerMeasure =
        (∫ ω, Y₀ n ω ^ 2 + supOnIic T (wienerDriftProcess T (βf n)) ω ^ 2 ∂wienerMeasure) +
          ∫ ω, penalizedPush S (Y n) n T ω ^ 2 ∂wienerMeasure :=
      integral_add hi_01 (hKT_mem n).integrable_sq
    have h3' : ∫ ω, Y₀ n ω ^ 2 + supOnIic T (wienerDriftProcess T (βf n)) ω ^ 2
          ∂wienerMeasure =
        (∫ ω, Y₀ n ω ^ 2 ∂wienerMeasure) +
          ∫ ω, supOnIic T (wienerDriftProcess T (βf n)) ω ^ 2 ∂wienerMeasure :=
      integral_add (hsol n).init_memLp.integrable_sq hD_sup.1.integrable_sq
    rw [h1', h2', h3', hI0_init]
    have hD2 : ∫ ω, (supOnIic T (wienerDriftProcess T (βf n)) ω) ^ 2 ∂wienerMeasure ≤
        (T : ℝ) * C_βf := hD_sup.2.trans (mul_le_mul_of_nonneg_left hIβf_bd T.coe_nonneg)
    have hM2 : ∫ ω, (supOnIic T (wienerItoIntegralProcess T (Z n)) ω) ^ 2 ∂wienerMeasure ≤
        4 * (2 * C_lhs) := hM_sup.2.trans (by linarith)
    dsimp only [C_sup]; linarith
  have hC1 : 2 * C_lhs ≤ C := le_max_left _ _
  refine ⟨hI0_bd.trans (by linarith),
    hIY_bd.trans (by linarith),
    hIZ_bd.trans (le_max_left _ _),
    hIK_bd.trans ((le_max_left _ _).trans (le_max_right _ _)),
    hIβf_bd.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    hsup_mem,
    hsup_bd.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩

/-! ### 4. Uniform obstacle violation vanishing (El Karoui et al. 1997, Lemma 6.2) -/

/-- Singletons have zero `brownianTimeMeasure`. -/
private lemma integral_mul_le_sqrt_mul_sqrt_gen {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, f x * g x ∂μ ≤
      Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
  have hfg : Integrable (fun x ↦ f x * g x) μ := hf.integrable_mul hg
  have hf2 : Integrable (fun x ↦ (f x) ^ 2) μ := hf.integrable_sq
  have hg2 : Integrable (fun x ↦ (g x) ^ 2) μ := hg.integrable_sq
  let a := ∫ x, (f x) ^ 2 ∂μ
  let b := ∫ x, (g x) ^ 2 ∂μ
  let c := ∫ x, f x * g x ∂μ
  have ha : 0 ≤ a := integral_nonneg fun _ ↦ sq_nonneg _
  have hb : 0 ≤ b := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad (t : ℝ) : 0 ≤ a - 2 * t * c + t ^ 2 * b := by
    have hnn : 0 ≤ ∫ x, (f x - t * g x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hrew : (fun x ↦ (f x - t * g x) ^ 2) =
        fun x ↦ ((f x) ^ 2 - (2 * t) * (f x * g x)) + t ^ 2 * (g x) ^ 2 := by ext x; ring
    have h1 : ∫ x, (f x ^ 2 - (2 * t) * (f x * g x)) + t ^ 2 * g x ^ 2 ∂μ =
        (∫ x, f x ^ 2 - (2 * t) * (f x * g x) ∂μ) + ∫ x, t ^ 2 * g x ^ 2 ∂μ :=
      integral_add (hf2.sub (hfg.const_mul (2 * t))) (hg2.const_mul (t ^ 2))
    have h2 : ∫ x, f x ^ 2 - (2 * t) * (f x * g x) ∂μ =
        (∫ x, f x ^ 2 ∂μ) - ∫ x, (2 * t) * (f x * g x) ∂μ :=
      integral_sub hf2 (hfg.const_mul (2 * t))
    rw [hrew, h1, h2, integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hcs_sq : c ^ 2 ≤ a * b := by
    by_cases hb0 : b = 0
    · have hc0 : c = 0 := by
        by_contra hne
        have h := hquad ((a + 1) / (2 * c))
        rw [hb0, mul_zero, add_zero] at h
        have : 2 * ((a + 1) / (2 * c)) * c = a + 1 := by field_simp [hne]
        linarith
      rw [hc0, hb0]; simp
    · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have h := hquad (c / b)
      have := mul_le_mul_of_nonneg_right h hb_pos.le
      have heq : (a - 2 * (c / b) * c + (c / b) ^ 2 * b) * b = a * b - c ^ 2 := by
        field_simp [hb_pos.ne']; ring
      linarith
  have h1 : c ≤ |c| := le_abs_self c
  have h2 : |c| ≤ Real.sqrt (a * b) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs_sq
  exact h1.trans (h2.trans_eq (Real.sqrt_mul ha b))

lemma brownianTimeMeasure_singleton (u : ℝ≥0) : brownianTimeMeasure {u} = 0 := by
  have hemb := MathFin.ItoIntegralL2.measurableEmbedding_nnrealCoe
  rw [show brownianTimeMeasure = MathFin.ItoIntegralL2.timeMeasure from rfl,
    MathFin.ItoIntegralL2.timeMeasure, hemb.comap_apply, Set.image_singleton]
  simp

/-- Elementary 1D exponential integral on `Ioc a b`:
`∫ s in Ioc a b, n * exp (-n * s) ds = exp (-n * a) - exp (-n * b)`. -/
lemma setIntegral_Ioc_mul_exp_neg (n : ℕ) {a b : ℝ≥0} (hab : a ≤ b) :
    ∫ s in Set.Ioc a b, (n : ℝ) * Real.exp (-(n : ℝ) * (s : ℝ)) ∂brownianTimeMeasure =
      Real.exp (-(n : ℝ) * (a : ℝ)) - Real.exp (-(n : ℝ) * (b : ℝ)) := by
  rw [show brownianTimeMeasure = MathFin.ItoIntegralL2.timeMeasure from rfl,
    timeMeasure_integral_Ioc a b (fun x : ℝ ↦ (n : ℝ) * Real.exp (-(n : ℝ) * x)),
    ← intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab)]
  have hd : ∀ x ∈ Set.uIcc (a : ℝ) (b : ℝ),
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-(n : ℝ) * x))
        ((n : ℝ) * Real.exp (-(n : ℝ) * x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(n : ℝ) * x) (-(n : ℝ)) x := by
      simpa using (hasDerivAt_id x).const_mul (-(n : ℝ))
    exact h1.exp.neg.congr_deriv (by ring)
  have hc : Continuous (fun x : ℝ ↦ (n : ℝ) * Real.exp (-(n : ℝ) * x)) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  linarith

/-- Elementary `L²` Cauchy–Schwarz bound on the discounted drift integral:
for `n ≥ 1` and `t ≤ T`,
`∫ s in Ioc t T, exp (-n * (s - t)) * |g s| ds ≤ (1 / √(2n)) * √(∫ s in Ioc 0 T, g s ^ 2 ds)`. -/
lemma discounted_drift_abs_le {T t : ℝ≥0} (ht : t ≤ T) {n : ℕ} (hn : 0 < n) {g : ℝ≥0 → ℝ}
    (hg : IntegrableOn (fun s ↦ (g s) ^ 2) (Set.Ioc 0 T) brownianTimeMeasure)
    (hg1 : IntegrableOn g (Set.Ioc 0 T) brownianTimeMeasure) :
    ∫ s in Set.Ioc t T, Real.exp (-(n : ℝ) * ((s : ℝ) - (t : ℝ))) * |g s| ∂brownianTimeMeasure ≤
      (1 / Real.sqrt (2 * (n : ℝ))) *
        Real.sqrt (∫ s in Set.Ioc 0 T, (g s) ^ 2 ∂brownianTimeMeasure) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hIoc_sub : Set.Ioc t T ⊆ Set.Ioc (0 : ℝ≥0) T := Set.Ioc_subset_Ioc_left zero_le
  have hbt_fin : brownianTimeMeasure (Set.Ioc t T) ≠ ⊤ := by
    rw [show brownianTimeMeasure = MathFin.ItoIntegralL2.timeMeasure from rfl,
      MathFin.ItoIntegralL2.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top
  let μ := brownianTimeMeasure.restrict (Set.Ioc t T)
  let e : ℝ≥0 → ℝ := fun s ↦ Real.exp (-(n : ℝ) * ((s : ℝ) - (t : ℝ)))
  have he_sm : Continuous e := by fun_prop
  have he_bdd : ∀ s ∈ Set.Ioc t T, ‖e s‖ ≤ 1 := fun s hs ↦ by
    dsimp only [e]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_le_coe.mpr hs.1.le])
  have he_mem : MemLp e 2 μ := by
    have : IsFiniteMeasure μ := ⟨by simp [μ, hbt_fin.lt_top]⟩
    exact MemLp.of_bound he_sm.aestronglyMeasurable 1
      ((ae_restrict_mem measurableSet_Ioc).mono he_bdd)
  have hg_mem : MemLp (fun s ↦ |g s|) 2 μ :=
    (memLp_two_iff_integrable_sq (hg1.mono_set hIoc_sub).aestronglyMeasurable.norm).mpr
      ((hg.mono_set hIoc_sub).congr (ae_of_all _ fun s ↦ by simp [sq_abs]))
  have hcs : ∫ s, e s * |g s| ∂μ ≤
      Real.sqrt (∫ s, (e s) ^ 2 ∂μ) * Real.sqrt (∫ s, (|g s|) ^ 2 ∂μ) :=
    integral_mul_le_sqrt_mul_sqrt_gen he_mem hg_mem
  have he_sq_le : ∫ s, (e s) ^ 2 ∂μ ≤ 1 / (2 * (n : ℝ)) := by
    have hrew : (fun s : ℝ≥0 ↦ (e s) ^ 2) =
        fun s : ℝ≥0 ↦ Real.exp (2 * (n : ℝ) * (t : ℝ)) *
          Real.exp (-((2 * n : ℕ) : ℝ) * (s : ℝ)) := by
      ext s; dsimp only [e]; rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    have h2n := setIntegral_Ioc_mul_exp_neg (2 * n) ht
    have hmul : ((2 * n : ℕ) : ℝ) * ∫ s, (e s) ^ 2 ∂μ =
        1 - Real.exp (-(2 * (n : ℝ) * ((T : ℝ) - (t : ℝ)))) := by
      rw [show ∫ s, (e s) ^ 2 ∂μ = ∫ s in Set.Ioc t T, (e s) ^ 2 ∂brownianTimeMeasure from rfl,
        hrew, integral_const_mul, ← mul_assoc, mul_comm ((2 * n : ℕ) : ℝ), mul_assoc,
        ← integral_const_mul, h2n, mul_sub, ← Real.exp_add, ← Real.exp_add]
      push_cast
      have ha1 : 2 * (n : ℝ) * (t : ℝ) + -(2 * (n : ℝ)) * (t : ℝ) = 0 := by ring
      have ha2 : 2 * (n : ℝ) * (t : ℝ) + -(2 * (n : ℝ)) * (T : ℝ) =
          -(2 * (n : ℝ) * ((T : ℝ) - (t : ℝ))) := by ring
      rw [ha1, Real.exp_zero, ha2]
    have hexp_pos : 0 ≤ Real.exp (-(2 * (n : ℝ) * ((T : ℝ) - (t : ℝ)))) := (Real.exp_pos _).le
    have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    push_cast at hmul
    rw [le_div_iff₀ h2n_pos]; linarith
  have hg_sq_le : ∫ s, (|g s|) ^ 2 ∂μ ≤ ∫ s in Set.Ioc 0 T, (g s) ^ 2 ∂brownianTimeMeasure := by
    have hcon : ∫ s, (|g s|) ^ 2 ∂μ = ∫ s in Set.Ioc t T, (g s) ^ 2 ∂brownianTimeMeasure :=
      integral_congr_ae (ae_of_all _ fun s ↦ sq_abs (g s))
    rw [hcon]
    exact setIntegral_mono_set hg (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hIoc_sub)
  refine hcs.trans ?_
  have h1 : Real.sqrt (∫ s, (e s) ^ 2 ∂μ) ≤ 1 / Real.sqrt (2 * (n : ℝ)) := by
    have := Real.sqrt_le_sqrt he_sq_le
    rwa [Real.sqrt_div (by norm_num), Real.sqrt_one] at this
  exact mul_le_mul h1 (Real.sqrt_le_sqrt hg_sq_le) (Real.sqrt_nonneg _) (by positivity)

/-- **Exact Fubini discounting identity** for any `IsWienerBSDESolution` on `[t, T]`
against any `wienerFiltration t`-measurable set `A`:
`∫_A e^{-nt} Y_t = ∫_A (e^{-nT} ξ + ∫_{Ioc t T} e^{-ns} (n Y_s + β_s) ds)`. -/
lemma discounted_bsde_setIntegral_eq {T t : ℝ≥0} (ht : t ≤ T) (n : ℕ)
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {Z β : PredictableL2 wienerMeasure wienerFiltration T}
    {Y₀ : C(ℝ≥0, ℝ) → ℝ}
    (hsol : IsWienerBSDESolution T f ξ Y Z β Y₀)
    {A : Set C(ℝ≥0, ℝ)} (hA : MeasurableSet[wienerFiltration t] A) :
    ∫ ω in A, Real.exp (-(n : ℝ) * (t : ℝ)) * Y t ω ∂wienerMeasure =
      ∫ ω in A, (Real.exp (-(n : ℝ) * (T : ℝ)) * ξ ω +
        ∫ s in Set.Ioc t T, Real.exp (-(n : ℝ) * (s : ℝ)) *
          ((n : ℝ) * Y s ω + β (s, ω)) ∂brownianTimeMeasure) ∂wienerMeasure := by
  have hAm : MeasurableSet A := wienerFiltration.le t _ hA
  let μA := wienerMeasure.restrict A
  let ν := brownianTimeMeasure.restrict (Set.Ioc t T)
  have hν_le : ν ≤ timeMeasureT T :=
    Measure.restrict_mono (Set.Ioc_subset_Ioc_left zero_le) le_rfl
  have hν_fin : IsFiniteMeasure ν := ⟨by
    simp [ν, show brownianTimeMeasure = MathFin.ItoIntegralL2.timeMeasure from rfl,
      MathFin.ItoIntegralL2.timeMeasure_Ioc]⟩
  have hβ_prod := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp β)
  have hβ_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ β z) (ν.prod μA) :=
    (hβ_prod.integrable one_le_two).mono_measure (Measure.prod_mono hν_le Measure.restrict_le_self)
  have hY_int_of_le {s : ℝ≥0} (hs : s ≤ T) : Integrable (Y s) wienerMeasure := by
    have hD : MemLp (wienerDriftProcess T β s) 2 wienerMeasure := by
      refine (drift_sup_l2_le β).1.mono'
        (((MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
          T ContinuousMap.measurable_eval β).stronglyAdapted s).mono
          (wienerFiltration.le s)).aestronglyMeasurable ?_
      filter_upwards
        [MathFin.FilteredIto.driftContinuousMod_continuousOn
          T ContinuousMap.measurable_eval β] with ω hc
      rw [Real.norm_eq_abs]; exact le_supOnIic hs hc
    have hM : MemLp (wienerItoIntegralProcess T Z s) 2 wienerMeasure :=
      (Lp.memLp (wienerItoIntegralAt T s Z)).ae_eq
        (wienerItoIntegralProcess_modification T Z hs).symm
    exact (((hsol.init_memLp.sub hD).add hM).ae_eq
      (hsol.process_eq.mono fun ω hω ↦ (hω s hs).symm)).integrable one_le_two
  have hY_prod_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Y z.1 z.2) (ν.prod μA) := by
    have hYp := memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      (memLp_trim_of_ito_process T hsol.init_meas hsol.init_memLp (-β) Z)
    have hcon : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Y z.1 z.2) =ᵐ[(timeMeasureT T).prod wienerMeasure]
        fun z ↦ Y₀ z.2 + wienerDriftProcess T (-β) z.1 z.2 +
          wienerItoIntegralProcess T Z z.1 z.2 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
        Measure.quasiMeasurePreserving_snd.ae hsol.process_eq,
        Measure.quasiMeasurePreserving_snd.ae
          (MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
            T ContinuousMap.measurable_eval (-β)),
        Measure.quasiMeasurePreserving_snd.ae
          (MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
            T ContinuousMap.measurable_eval β),
        Measure.quasiMeasurePreserving_snd.ae
          (Measure.ae_ae_of_ae_prod
            ((Measure.measurePreserving_swap (μ := wienerMeasure) (ν := timeMeasureT T)
              ).quasiMeasurePreserving.ae
              (ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_neg β))))]
        with z hz hp hdneg hd hneg_ae
      have hdeq : wienerDriftProcess T (-β) z.1 z.2 = -wienerDriftProcess T β z.1 z.2 := by
        change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
            ContinuousMap.measurable_eval (-β) z.1 z.2 =
          -MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
            ContinuousMap.measurable_eval β z.1 z.2
        rw [hdneg z.1 hz.2, hd z.1 hz.2, ← integral_neg]
        refine integral_congr_ae ?_
        have hmt : ∀ᵐ s ∂(timeMeasureT T), (-β) (s, z.2) = -β (s, z.2) := hneg_ae
        rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T hz.2]
        exact hmt.filter_mono ae_restrict_le
      rw [hdeq, hp z.1 hz.2]; ring
    exact ((hYp.ae_eq hcon.symm).integrable one_le_two).mono_measure
      (Measure.prod_mono hν_le Measure.restrict_le_self)
  have hY_inc {s : ℝ≥0} (hts : t ≤ s) (hsT : s ≤ T) :
      ∫ ω, Y s ω ∂μA = (∫ ω, Y t ω ∂μA) -
        ∫ u in Set.Ioc t s, (∫ ω, β (u, ω) ∂μA) ∂brownianTimeMeasure := by
    have hsub_eq : (fun ω ↦ Y s ω) =ᵐ[wienerMeasure] fun ω ↦
        Y t ω - (∫ u in Set.Ioc t s, β (u, ω) ∂brownianTimeMeasure) +
          (wienerItoIntegralProcess T Z s ω - wienerItoIntegralProcess T Z t ω) := by
      have hDall := MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
        T ContinuousMap.measurable_eval β
      have hβ_sl := (hβ_prod.integrable one_le_two).prod_left_ae
      filter_upwards [hsol.process_eq, hDall, hβ_sl] with ω hp hd hb
      have hI : IntegrableOn (fun u ↦ β (u, ω)) (Set.Ioc 0 s) brownianTimeMeasure := by
        dsimp only [IntegrableOn]; rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T hsT]
        exact hb.restrict
      have hsp : (∫ u in Set.Ioc 0 s, β (u, ω) ∂brownianTimeMeasure) =
          (∫ u in Set.Ioc 0 t, β (u, ω) ∂brownianTimeMeasure) +
            (∫ u in Set.Ioc t s, β (u, ω) ∂brownianTimeMeasure) := by
        rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ t) hts]
        exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hI.mono_set (Set.Ioc_subset_Ioc_right hts))
          (hI.mono_set (Set.Ioc_subset_Ioc_left zero_le))
      have h1 : wienerDriftProcess T β s ω = ∫ u in Set.Ioc 0 s, β (u, ω) ∂brownianTimeMeasure :=
        hd s hsT
      have h2 : wienerDriftProcess T β t ω = ∫ u in Set.Ioc 0 t, β (u, ω) ∂brownianTimeMeasure :=
        hd t ht
      linarith [hp s hsT, hp t ht, hsp]
    have hD_sub_int : Integrable (fun ω ↦ ∫ u in Set.Ioc t s, β (u, ω) ∂brownianTimeMeasure) μA :=
      (hβ_int.mono_measure (Measure.prod_mono
        (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hsT) le_rfl) le_rfl)).integral_prod_right
    have hM_sub_int : Integrable
        (fun ω ↦ wienerItoIntegralProcess T Z s ω - wienerItoIntegralProcess T Z t ω) μA :=
      (((Lp.memLp (wienerItoIntegralAt T s Z)).ae_eq
        (wienerItoIntegralProcess_modification T Z hsT).symm).integrable
          one_le_two).integrableOn.sub
        (((Lp.memLp (wienerItoIntegralAt T t Z)).ae_eq
          (wienerItoIntegralProcess_modification T Z ht).symm).integrable one_le_two).integrableOn
    have hM0 : ∫ ω, (wienerItoIntegralProcess T Z s ω - wienerItoIntegralProcess T Z t ω) ∂μA = 0 :=
      wienerItoIntegralProcess_setIntegral_eq hts hsT Z hA
    have hcon : (fun ω ↦ Y s ω) =ᵐ[μA] fun ω ↦
        Y t ω - (∫ u in Set.Ioc t s, β (u, ω) ∂brownianTimeMeasure) +
          (wienerItoIntegralProcess T Z s ω - wienerItoIntegralProcess T Z t ω) :=
      hsub_eq.filter_mono (ae_restrict_le (s := A))
    have hadd_m := integral_add ((hY_int_of_le ht).integrableOn.sub hD_sub_int) hM_sub_int
    have hsub_d := integral_sub (hY_int_of_le ht).integrableOn hD_sub_int
    dsimp only [Pi.add_apply, Pi.sub_apply] at hadd_m hsub_d
    rw [integral_congr_ae hcon, hadd_m, hsub_d, hM0, add_zero]
    congr 1
    exact (integral_prod_symm _ (hβ_int.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hsT) le_rfl) le_rfl))).symm.trans
      (integral_prod _ (hβ_int.mono_measure (Measure.prod_mono
        (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hsT) le_rfl) le_rfl)))
  let ψ : ℝ≥0 → ℝ := fun u ↦ ∫ ω, β (u, ω) ∂μA
  have hψ_int : Integrable ψ ν := hβ_int.integral_prod_left
  let e : ℝ≥0 → ℝ := fun s ↦ Real.exp (-(n : ℝ) * (s : ℝ))
  have he_bdd : ∀ s ∈ Set.Ioc t T, ‖e s‖ ≤ 1 := fun s _ ↦ by
    dsimp only [e]; rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) s.coe_nonneg)
  have he_cont : Continuous e := by fun_prop
  -- 2D Fubini on `{(s, u) ∈ Ioc t T × Ioc t T | u ≤ s}`:
  let F : ℝ≥0 × ℝ≥0 → ℝ := fun p ↦
    if p.2 ≤ p.1 then (n : ℝ) * e p.1 * ψ p.2 else 0
  have hF_int : Integrable F (ν.prod ν) := by
    have hdom : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ (n : ℝ) * |ψ p.2|) (ν.prod ν) :=
      ((integrable_const (1 : ℝ) : Integrable (fun _ : ℝ≥0 ↦ (1 : ℝ)) ν).mul_prod
        (hψ_int.norm.const_mul (n : ℝ))).congr (ae_of_all _ fun p ↦ by simp)
    refine hdom.mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · have hbase : AEStronglyMeasurable (fun p : ℝ≥0 × ℝ≥0 ↦ (n : ℝ) * e p.1 * ψ p.2) (ν.prod ν) :=
        ((aestronglyMeasurable_const.mul
          (he_cont.comp continuous_fst).aestronglyMeasurable).mul
          (hψ_int.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd))
      have heq_ind : F = Set.indicator {p : ℝ≥0 × ℝ≥0 | p.2 ≤ p.1}
          (fun p ↦ (n : ℝ) * e p.1 * ψ p.2) := by
        ext p; simp [F, Set.indicator]
      rw [heq_ind]
      exact hbase.indicator (measurableSet_le measurable_snd measurable_fst)
    · dsimp only [F]
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
          abs_of_nonneg (Real.exp_pos _).le]
        have hle1 : e p.1 ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) p.1.coe_nonneg)
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg n)).trans_eq (mul_one _))
          (abs_nonneg _)
      · simp only [norm_zero]; positivity
  have hF_swap : ∫ s, (∫ u, F (s, u) ∂ν) ∂ν = ∫ u, (∫ s, F (s, u) ∂ν) ∂ν :=
    integral_integral_swap hF_int
  have hF_lhs : ∫ s, (∫ u, F (s, u) ∂ν) ∂ν =
      ∫ s in Set.Ioc t T, (n : ℝ) * e s *
        (∫ u in Set.Ioc t s, ψ u ∂brownianTimeMeasure) ∂brownianTimeMeasure := by
    refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    have heq : (fun u ↦ F (s, u)) = Set.indicator (Set.Iic s) (fun u ↦ (n : ℝ) * e s * ψ u) := by
      ext u; simp [F, Set.indicator]
    change ∫ u, F (s, u) ∂ν = _
    rw [heq, integral_indicator measurableSet_Iic, integral_const_mul]
    have hset : Set.Iic s ∩ Set.Ioc t T = Set.Ioc t s := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hs.2⟩⟩
    rw [Measure.restrict_restrict measurableSet_Iic, hset]
  have hF_rhs : ∫ u, (∫ s, F (s, u) ∂ν) ∂ν =
      ∫ u in Set.Ioc t T, (e u - e T) * ψ u ∂brownianTimeMeasure := by
    refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_)
    have heq : (fun s ↦ F (s, u)) = Set.indicator (Set.Ici u) (fun s ↦ (n : ℝ) * e s * ψ u) := by
      ext s; simp [F, Set.indicator]
    change ∫ s, F (s, u) ∂ν = _
    rw [heq, integral_indicator measurableSet_Ici, integral_mul_const]
    have hset : Set.Ici u ∩ Set.Ioc t T = Set.Icc u T := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hu.1.trans_le h1, h2⟩⟩
    rw [Measure.restrict_restrict measurableSet_Ici, hset]
    have hae_set : (Set.Icc u T : Set ℝ≥0) =ᵐ[brownianTimeMeasure] Set.Ioc u T := by
      have : Set.Icc u T = insert u (Set.Ioc u T) := by
        ext s; simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_Ioc]
        constructor
        · intro ⟨h1, h2⟩; rcases eq_or_lt_of_le h1 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hlt, h2⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨le_rfl, hu.2⟩
          · exact ⟨h1.le, h2⟩
      rw [this]
      exact MeasureTheory.ae_eq_set.mpr ⟨
        measure_mono_null (fun x hx ↦ by
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
          exact hx.1.resolve_right hx.2) (brownianTimeMeasure_singleton u),
        by
          have : Set.Ioc u T \ insert u (Set.Ioc u T) = ∅ := by
            ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_Ioc,
              Set.mem_empty_iff_false, iff_false, not_and, not_or]
            exact fun ⟨h1, h2⟩ _ h ↦ h h1 h2
          simp only [this, measure_empty]⟩
    rw [setIntegral_congr_set hae_set, setIntegral_Ioc_mul_exp_neg n hu.2]
  -- Evaluate the RHS of the theorem via Fubini.
  have hY_e_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ e z.1 * ((n : ℝ) * Y z.1 z.2))
      (ν.prod μA) :=
    (hY_prod_int.const_mul (n : ℝ)).bdd_mul
      (he_cont.comp continuous_fst).aestronglyMeasurable
      (Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono he_bdd))
  have hβ_e_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ e z.1 * β z) (ν.prod μA) :=
    hβ_int.bdd_mul (he_cont.comp continuous_fst).aestronglyMeasurable
      (Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono he_bdd))
  have hsum_int := hY_e_int.add hβ_e_int
  have hξ_int : Integrable (fun ω ↦ e T * ξ ω) μA :=
    (((hY_int_of_le le_rfl).congr hsol.terminal_ae).integrableOn).const_mul (e T)
  have hrhs_eval :
      ∫ ω in A, (e T * ξ ω + ∫ s in Set.Ioc t T, e s * ((n : ℝ) * Y s ω + β (s, ω))
          ∂brownianTimeMeasure) ∂wienerMeasure =
      e T * (∫ ω, ξ ω ∂μA) +
        (∫ s in Set.Ioc t T, (n : ℝ) * e s * (∫ ω, Y s ω ∂μA) ∂brownianTimeMeasure) +
        (∫ s in Set.Ioc t T, e s * ψ s ∂brownianTimeMeasure) := by
    rw [show ∫ ω in A, _ ∂wienerMeasure = ∫ ω, _ ∂μA from rfl,
      integral_add hξ_int (hsum_int.integral_prod_right.congr
        (ae_of_all _ fun ω ↦ integral_congr_ae
          (ae_of_all _ fun s ↦ by dsimp only [Pi.add_apply]; ring))),
      integral_const_mul]
    have hsw : ∫ ω, (∫ s, e s * ((n : ℝ) * Y s ω + β (s, ω)) ∂ν) ∂μA =
        ∫ s, (∫ ω, e s * ((n : ℝ) * Y s ω + β (s, ω)) ∂μA) ∂ν := by
      have hi : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ e z.1 * ((n : ℝ) * Y z.1 z.2 + β z))
          (ν.prod μA) := hsum_int.congr (ae_of_all _ fun z ↦ by dsimp only [Pi.add_apply]; ring)
      rw [← integral_prod_symm _ hi, integral_prod _ hi]
    rw [hsw]
    have hsplit : ∫ s, (∫ ω, e s * ((n : ℝ) * Y s ω + β (s, ω)) ∂μA) ∂ν =
        (∫ s, (n : ℝ) * e s * (∫ ω, Y s ω ∂μA) ∂ν) + (∫ s, e s * ψ s ∂ν) := by
      have hi1 : Integrable (fun s ↦ (n : ℝ) * e s * (∫ ω, Y s ω ∂μA)) ν :=
        hY_e_int.integral_prod_left.congr (ae_of_all _ fun s ↦ by
          dsimp only; rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring))
      have hi2 : Integrable (fun s ↦ e s * ψ s) ν :=
        hβ_e_int.integral_prod_left.congr (ae_of_all _ fun s ↦ by
          dsimp only; rw [← integral_const_mul])
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae ?_
      filter_upwards [hY_prod_int.prod_right_ae, hβ_int.prod_right_ae] with s hYs hβs
      have hi := integral_add ((hYs.const_mul (n : ℝ)).const_mul (e s)) (hβs.const_mul (e s))
      have heq_f : (fun ω ↦ e s * ((n : ℝ) * Y s ω + β (s, ω))) =
          fun ω ↦ e s * ((n : ℝ) * Y s ω) + e s * β (s, ω) := by ext ω; ring
      rw [heq_f, hi, integral_const_mul, integral_const_mul, integral_const_mul]
      dsimp only [ψ]; ring
    rw [hsplit, add_assoc]
  rw [integral_const_mul]
  change e t * (∫ ω, Y t ω ∂μA) = _
  rw [hrhs_eval]
  have hξ_eq : ∫ ω, ξ ω ∂μA = (∫ ω, Y t ω ∂μA) - ∫ u in Set.Ioc t T, ψ u ∂brownianTimeMeasure := by
    rw [integral_congr_ae (hsol.terminal_ae.symm.filter_mono ae_restrict_le)]
    exact hY_inc ht le_rfl
  have hY_term : ∫ s in Set.Ioc t T, (n : ℝ) * e s * (∫ ω, Y s ω ∂μA) ∂brownianTimeMeasure =
      (e t - e T) * (∫ ω, Y t ω ∂μA) -
        ∫ u in Set.Ioc t T, (e u - e T) * ψ u ∂brownianTimeMeasure := by
    have hcon : (fun s ↦ (n : ℝ) * e s * (∫ ω, Y s ω ∂μA)) =ᵐ[ν]
        fun s ↦ (n : ℝ) * e s * (∫ ω, Y t ω ∂μA) - (∫ u, F (s, u) ∂ν) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [hY_inc hs.1.le hs.2]
      have hfu : ∫ u, F (s, u) ∂ν =
          (n : ℝ) * e s * (∫ u in Set.Ioc t s, ψ u ∂brownianTimeMeasure) := by
        have heq : (fun u ↦ F (s, u)) =
            Set.indicator (Set.Iic s) (fun u ↦ (n : ℝ) * e s * ψ u) := by
          ext u; simp [F, Set.indicator]
        rw [heq, integral_indicator measurableSet_Iic, integral_const_mul]
        have hset : Set.Iic s ∩ Set.Ioc t T = Set.Ioc t s := by
          ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
          exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hs.2⟩⟩
        rw [Measure.restrict_restrict measurableSet_Iic, hset]
      rw [hfu]; ring
    have hi_const : Integrable (fun s ↦ (n : ℝ) * e s * (∫ ω, Y t ω ∂μA)) ν :=
      ((he_cont.const_mul (n : ℝ)).mul continuous_const).integrableOn_Ioc
        |>.congr_fun (fun _ _ ↦ rfl) measurableSet_Ioc
    change ∫ s, (n : ℝ) * e s * (∫ ω, Y s ω ∂μA) ∂ν = _
    rw [integral_congr_ae hcon, integral_sub hi_const hF_int.integral_prod_left,
      integral_mul_const, setIntegral_Ioc_mul_exp_neg n ht, hF_swap, hF_rhs]
  have heψ_int : Integrable (fun u ↦ e u * ψ u) ν :=
    hψ_int.bdd_mul he_cont.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono he_bdd)
  have hsub_int : ∫ u in Set.Ioc t T, (e u - e T) * ψ u ∂brownianTimeMeasure =
      (∫ u in Set.Ioc t T, e u * ψ u ∂brownianTimeMeasure) -
        e T * (∫ u in Set.Ioc t T, ψ u ∂brownianTimeMeasure) := by
    have hrew : (fun u ↦ (e u - e T) * ψ u) = fun u ↦ e u * ψ u - e T * ψ u := by ext u; ring
    rw [hrew, integral_sub heψ_int (hψ_int.const_mul (e T)), integral_const_mul]
  rw [hξ_eq, hY_term, hsub_int]; ring

/-- Countable rational pair index for the modulus of continuity on `[0, T]`. -/
abbrev RatPairMod (T δ : ℝ≥0) :=
  {pq : RatIcc T × RatIcc T // |(pq.1.1 : ℝ) - (pq.2.1 : ℝ)| ≤ 2 * (δ : ℝ)}

lemma ratPairMod_nonempty (T δ : ℝ≥0) : Nonempty (RatPairMod T δ) :=
  ⟨⟨(⟨0, le_rfl, by simp [T.coe_nonneg]⟩, ⟨0, le_rfl, by simp [T.coe_nonneg]⟩),
    by simp [δ.coe_nonneg]⟩⟩

/-- Pathwise modulus of continuity of `X` on `[0, T]` at scale `2 δ` (evaluated on rationals
for strict `wienerFiltration T`-measurability). -/
def pathMod (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (T δ : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : ℝ :=
  ⨆ p : RatPairMod T δ, |X (Real.toNNReal p.1.1.1) ω - X (Real.toNNReal p.1.2.1) ω|

lemma pathMod_bddAbove {T δ : ℝ≥0} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {ω : C(ℝ≥0, ℝ)}
    (hc : ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) :
    BddAbove (Set.range fun p : RatPairMod T δ ↦
      |X (Real.toNNReal p.1.1.1) ω - X (Real.toNNReal p.1.2.1) ω|) := by
  refine ⟨2 * supOnIic T X ω, ?_⟩
  rintro _ ⟨p, rfl⟩
  have h1 := le_supOnIic (Real.toNNReal_le_iff_le_coe.mpr p.1.1.2.2) hc
  have h2 := le_supOnIic (Real.toNNReal_le_iff_le_coe.mpr p.1.2.2.2) hc
  linarith [abs_sub (X (Real.toNNReal p.1.1.1) ω) (X (Real.toNNReal p.1.2.1) ω)]

lemma pathMod_nonneg {T δ : ℝ≥0} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {ω : C(ℝ≥0, ℝ)}
    (hc : ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) :
    0 ≤ pathMod X T δ ω :=
  let p0 : RatPairMod T δ :=
    ⟨(⟨0, le_rfl, by simp [T.coe_nonneg]⟩, ⟨0, le_rfl, by simp [T.coe_nonneg]⟩),
      by simp [δ.coe_nonneg]⟩
  (abs_nonneg _).trans (le_ciSup (pathMod_bddAbove (δ := δ) hc) p0)

lemma pathMod_le_two_sup {T δ : ℝ≥0} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {ω : C(ℝ≥0, ℝ)}
    (hc : ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) :
    pathMod X T δ ω ≤ 2 * supOnIic T X ω := by
  have : Nonempty (RatPairMod T δ) := ratPairMod_nonempty T δ
  refine ciSup_le fun p ↦ ?_
  have h1 := le_supOnIic (Real.toNNReal_le_iff_le_coe.mpr p.1.1.2.2) hc
  have h2 := le_supOnIic (Real.toNNReal_le_iff_le_coe.mpr p.1.2.2.2) hc
  linarith [abs_sub (X (Real.toNNReal p.1.1.1) ω) (X (Real.toNNReal p.1.2.1) ω)]

lemma abs_sub_le_pathMod {T δ s t : ℝ≥0} (hδ : 0 < δ) (hs : s ≤ T) (ht : t ≤ T)
    (hst : |(s : ℝ) - (t : ℝ)| ≤ (δ : ℝ))
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {ω : C(ℝ≥0, ℝ)}
    (hc : ContinuousOn (fun r ↦ X r ω) (Set.Icc 0 T)) :
    |X s ω - X t ω| ≤ pathMod X T δ ω := by
  obtain ⟨q1, hq1⟩ := exists_ratIcc_tendsto hs
  obtain ⟨q2, hq2⟩ := exists_ratIcc_tendsto ht
  have hm1 : ∀ n, Real.toNNReal (q1 n).1 ∈ Set.Icc (0 : ℝ≥0) T := fun n ↦
    ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr (q1 n).2.2⟩
  have hm2 : ∀ n, Real.toNNReal (q2 n).1 ∈ Set.Icc (0 : ℝ≥0) T := fun n ↦
    ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr (q2 n).2.2⟩
  have hl1 := (hc s ⟨zero_le, hs⟩).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq1 (Eventually.of_forall hm1))
  have hl2 := (hc t ⟨zero_le, ht⟩).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq2 (Eventually.of_forall hm2))
  have hlim : Tendsto (fun n ↦ |X (Real.toNNReal (q1 n).1) ω - X (Real.toNNReal (q2 n).1) ω|)
      atTop (𝓝 |X s ω - X t ω|) := (hl1.sub hl2).abs
  have hd_lim : Tendsto (fun n ↦ |((q1 n).1 : ℝ) - ((q2 n).1 : ℝ)|)
      atTop (𝓝 |(s : ℝ) - (t : ℝ)|) := by
    have h1' : Tendsto (fun n ↦ ((q1 n).1 : ℝ)) atTop (𝓝 (s : ℝ)) := by
      simpa only [Function.comp_def,
        Real.coe_toNNReal _ (Rat.cast_nonneg.mpr (q1 _).2.1)] using
        (NNReal.continuous_coe.tendsto s).comp hq1
    have h2' : Tendsto (fun n ↦ ((q2 n).1 : ℝ)) atTop (𝓝 (t : ℝ)) := by
      simpa only [Function.comp_def,
        Real.coe_toNNReal _ (Rat.cast_nonneg.mpr (q2 _).2.1)] using
        (NNReal.continuous_coe.tendsto t).comp hq2
    exact (h1'.sub h2').abs
  have hev : ∀ᶠ n in atTop, |((q1 n).1 : ℝ) - ((q2 n).1 : ℝ)| ≤ 2 * (δ : ℝ) :=
    (hd_lim.eventually (Iio_mem_nhds (by linarith [NNReal.coe_pos.mpr hδ]))).mono fun _ h ↦ h.le
  refine le_of_tendsto hlim (hev.mono fun n hn ↦ ?_)
  exact le_ciSup (pathMod_bddAbove (δ := δ) hc) ⟨(q1 n, q2 n), hn⟩

lemma pathMod_tendsto_zero {T : ℝ≥0} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {ω : C(ℝ≥0, ℝ)}
    (hc : ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) :
    Tendsto (fun k : ℕ ↦ pathMod X T ((1 : ℝ≥0) / ((k : ℝ≥0) + 1)) ω) atTop (𝓝 0) := by
  have huc : UniformContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hc
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by linarith)
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (by linarith : 0 < η / 2)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hnn := pathMod_nonneg (δ := (1 : ℝ≥0) / ((k : ℝ≥0) + 1)) hc
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have : Nonempty (RatPairMod T ((1 : ℝ≥0) / ((k : ℝ≥0) + 1))) :=
    ratPairMod_nonempty T _
  have hle : pathMod X T ((1 : ℝ≥0) / ((k : ℝ≥0) + 1)) ω ≤ ε / 2 := by
    refine ciSup_le fun p ↦ ?_
    have hq1 : Real.toNNReal p.1.1.1 ∈ Set.Icc (0 : ℝ≥0) T :=
      ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr p.1.1.2.2⟩
    have hq2 : Real.toNNReal p.1.2.1 ∈ Set.Icc (0 : ℝ≥0) T :=
      ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr p.1.2.2.2⟩
    have hdist : dist (Real.toNNReal p.1.1.1) (Real.toNNReal p.1.2.1) < η := by
      rw [NNReal.dist_eq, Real.coe_toNNReal _ (by exact_mod_cast p.1.1.2.1),
        Real.coe_toNNReal _ (by exact_mod_cast p.1.2.2.1)]
      have h2d : 2 * (((1 : ℝ≥0) / ((k : ℝ≥0) + 1) : ℝ≥0) : ℝ) ≤ 2 * (1 / ((K : ℝ) + 1)) := by
        push_cast; gcongr
      linarith [p.2]
    have hd := hη_uc _ hq1 _ hq2 hdist
    rw [Real.dist_eq] at hd; exact hd.le
  linarith

lemma pathMod_stronglyMeasurable {T δ : ℝ≥0} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hX_sp : IsStronglyPredictable wienerFiltration X) :
    StronglyMeasurable[wienerFiltration T] (pathMod X T δ) := by
  have hm : Measurable[wienerFiltration T] (pathMod X T δ) :=
    Measurable.iSup fun p ↦ continuous_abs.measurable.comp
      ((((hX_sp.stronglyAdapted (Real.toNNReal p.1.1.1)).mono
          (wienerFiltration.mono (Real.toNNReal_le_iff_le_coe.mpr p.1.1.2.2))).sub
        ((hX_sp.stronglyAdapted (Real.toNNReal p.1.2.1)).mono
          (wienerFiltration.mono (Real.toNNReal_le_iff_le_coe.mpr p.1.2.2.2)))).measurable)
  exact hm.stronglyMeasurable

/-- Conditional expectation is an `L²` contraction: `∫ (μ[f | m])² ≤ ∫ f²`. -/
lemma integral_condExp_sq_le {m : MeasurableSpace C(ℝ≥0, ℝ)}
    (_hm : m ≤ ContinuousMap.measurableSpace) {f : C(ℝ≥0, ℝ) → ℝ}
    (hf : MemLp f 2 wienerMeasure) :
    MemLp (wienerMeasure[f | m]) 2 wienerMeasure ∧
    ∫ ω, (wienerMeasure[f | m] ω) ^ 2 ∂wienerMeasure ≤ ∫ ω, (f ω) ^ 2 ∂wienerMeasure := by
  have hmem : MemLp (wienerMeasure[f | m]) 2 wienerMeasure := hf.condExp (by norm_num)
  refine ⟨hmem, ?_⟩
  have h1 := MeasureTheory.eLpNorm_condExp_le_eLpNorm (μ := wienerMeasure) (m := m) f
    (p := 2) (by norm_num)
  have hnorm : ‖hmem.toLp _‖ ≤ ‖hf.toLp f‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono ?_ ?_
    · rw [eLpNorm_congr_ae hf.coeFn_toLp]; exact hf.eLpNorm_lt_top.ne
    · rw [eLpNorm_congr_ae hmem.coeFn_toLp, eLpNorm_congr_ae hf.coeFn_toLp]; exact h1
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hl : ‖hmem.toLp _‖ ^ 2 = ∫ ω, (wienerMeasure[f | m] ω) ^ 2 ∂wienerMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hmem.coeFn_toLp.mono fun ω hω ↦ by
      dsimp only; rw [hω, RCLike.inner_apply, conj_trivial]; ring)
  have hr : ‖hf.toLp f‖ ^ 2 = ∫ ω, (f ω) ^ 2 ∂wienerMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hf.coeFn_toLp.mono fun ω hω ↦ by
      dsimp only; rw [hω, RCLike.inner_apply, conj_trivial]; ring)
  linarith

/-- **El Karoui et al. (1997), Lemma 6.2: uniform obstacle violation vanishing**
`E[(sup_{t ≤ T} (S_t - Y_n(t))⁺)²] → 0` as `n → ∞`. -/
theorem penalized_sup_violation_tendsto_zero {T Ly Lz : ℝ≥0}
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {S : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {Y : ℕ → ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {Z β βf : ℕ → PredictableL2 wienerMeasure wienerFiltration T}
    {Y₀ : ℕ → C(ℝ≥0, ℝ) → ℝ} {C_bd : ℝ} (_hC_bd : 0 ≤ C_bd)
    (hf_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f t ω y₁ z₁ - f t ω y₂ z₂| ≤ (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    (hS_sp : IsStronglyPredictable wienerFiltration S)
    (hS_cont : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ S t ω) (Set.Icc 0 T))
    (hS_sup : MemLp (supPosOnIic T S) 2 wienerMeasure)
    (hS_term : ∀ᵐ ω ∂wienerMeasure, S T ω ≤ ξ ω)
    (hξ_mem : MemLp ξ 2 wienerMeasure)
    (hsol : ∀ n, IsWienerBSDESolution T (penalizedDriver f S n) ξ (Y n) (Z n) (β n) (Y₀ n))
    (hY_sp : ∀ n, IsStronglyPredictable wienerFiltration (Y n))
    (hβf_ae : ∀ n, ⇑(βf n) =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ f z.1 z.2 (Y n z.1 z.2) (Z n z))
    (hβf_bd : ∀ n, ‖βf n‖ ^ 2 ≤ C_bd)
    (hY0_sup : MemLp (supOnIic T (Y 0)) 2 wienerMeasure) :
    (∀ n, MemLp (supPosOnIic T (fun t ω ↦ S t ω - Y n t ω)) 2 wienerMeasure) ∧
    Tendsto (fun n : ℕ ↦
      ∫ ω, (supPosOnIic T (fun t ω ↦ S t ω - Y n t ω) ω) ^ 2 ∂wienerMeasure)
      atTop (𝓝 0) := by
  let S' : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t ω ↦ max (S t ω) (Y 0 t ω)
  have hS'_sp : IsStronglyPredictable wienerFiltration S' :=
    let : MeasurableSpace (ℝ≥0 × C(ℝ≥0, ℝ)) := wienerFiltration.predictable
    (show StronglyMeasurable (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ S p.1 p.2) from hS_sp).sup (hY_sp 0)
  have hS'_cont : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ S' t ω) (Set.Icc 0 T) := by
    filter_upwards [hS_cont, ae_continuousOn_of_bsde_sol (hsol 0)] with ω hS hY
    exact hS.sup hY
  have hS'_term : ∀ᵐ ω ∂wienerMeasure, S' T ω ≤ ξ ω := by
    filter_upwards [hS_term, (hsol 0).terminal_ae] with ω hS hY
    exact max_le hS hY.le
  have hS'_sup_mem : MemLp (supOnIic T S') 2 wienerMeasure := by
    have hdom := hS_sup.add hY0_sup
    refine hdom.mono' (supOnIic_aestronglyMeasurable hS'_sp hS'_cont) ?_
    filter_upwards [hS_cont, ae_continuousOn_of_bsde_sol (hsol 0), hS'_cont] with ω hSc hYc hS'c
    rw [Real.norm_eq_abs, abs_of_nonneg (supOnIic_nonneg hS'c)]
    refine ciSup_le fun t ↦ ?_
    have h1 := le_supPosOnIic t.property hSc
    have h2 := le_supOnIic t.property hYc
    dsimp only [S', Pi.add_apply]
    rcases le_total (S t ω) (Y 0 t ω) with h | h
    · rw [max_eq_right h]; linarith [supPosOnIic_nonneg hSc]
    · rw [max_eq_left h]
      exact abs_le.mpr ⟨by linarith [neg_abs_le (Y 0 t ω), supPosOnIic_nonneg hSc],
        by linarith [le_max_left (S t ω) 0, abs_nonneg (Y 0 t ω)]⟩
  have hmono_0 : ∀ n, ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, Y 0 t ω ≤ Y n t ω := fun n ↦
    penalized_sequence_monotone hf_lip hsol (Nat.zero_le n)
  have hviol_meas : ∀ n, AEStronglyMeasurable
      (supPosOnIic T (fun t ω ↦ S t ω - Y n t ω)) wienerMeasure := fun n ↦
    supPosOnIic_aestronglyMeasurable (hS_sp.sub (hY_sp n)) (by
      filter_upwards [hS_cont, ae_continuousOn_of_bsde_sol (hsol n)] with ω h1 h2
      exact h1.sub h2)
  have hviol_mem : ∀ n, MemLp (supPosOnIic T (fun t ω ↦ S t ω - Y n t ω)) 2 wienerMeasure :=
    fun n ↦ by
      refine (hS'_sup_mem.add hY0_sup).mono' (hviol_meas n) ?_
      filter_upwards [hS_cont, ae_continuousOn_of_bsde_sol (hsol n),
        ae_continuousOn_of_bsde_sol (hsol 0), hS'_cont, hmono_0 n] with ω hSc hYn hY0 hS'c hm
      rw [Real.norm_eq_abs, abs_of_nonneg (supPosOnIic_nonneg (hSc.sub hYn))]
      refine ciSup_le fun t ↦ ?_
      dsimp only [Pi.add_apply]
      have h1 : S t ω ≤ S' t ω := le_max_left _ _
      have h2 := le_supOnIic t.property hS'c
      have h3 := le_supOnIic t.property hY0
      refine max_le ?_ (add_nonneg (supOnIic_nonneg hS'c) (supOnIic_nonneg hY0))
      linarith [hm t t.property, le_abs_self (S' t ω), neg_abs_le (Y 0 t ω)]
  -- Core estimate for any fixed `δ > 0` and `n ≥ 1`.
  have hcore (δ : ℝ≥0) (hδ : 0 < δ) (n : ℕ) (hn : 0 < n) :
      ∫ ω, (supPosOnIic T (fun t ω ↦ S t ω - Y n t ω) ω) ^ 2 ∂wienerMeasure ≤
        24 * (∫ ω, (pathMod S' T δ ω) ^ 2 ∂wienerMeasure) +
        96 * Real.exp (-2 * (n : ℝ) * (δ : ℝ)) *
          (∫ ω, (supOnIic T S' ω) ^ 2 ∂wienerMeasure) +
        (12 / (n : ℝ)) * C_bd := by
    let Fβ : C(ℝ≥0, ℝ) → ℝ := fun ω ↦
      Real.sqrt (∫ s in Set.Ioc 0 T, (βf n (s, ω)) ^ 2 ∂brownianTimeMeasure)
    have hβf_prod := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp (βf n))
    have hFβ_mem : MemLp Fβ 2 wienerMeasure := by
      have hsm := (Real.continuous_sqrt.comp_aestronglyMeasurable
        hβf_prod.integrable_sq.integral_prod_right.aestronglyMeasurable)
      refine (memLp_two_iff_integrable_sq hsm).mpr ?_
      refine hβf_prod.integrable_sq.integral_prod_right.congr (ae_of_all _ fun ω ↦ ?_)
      dsimp only [Fβ]; exact (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
    have hFβ_sq : ∫ ω, (Fβ ω) ^ 2 ∂wienerMeasure = ‖βf n‖ ^ 2 := by
      have hcon : (fun ω ↦ (Fβ ω) ^ 2) = fun ω ↦
          ∫ s in Set.Ioc 0 T, (βf n (s, ω)) ^ 2 ∂brownianTimeMeasure := by
        ext ω; dsimp only [Fβ]; exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
      rw [hcon, predictableL2_norm_sq_eq (βf n)]
      exact (integral_prod_symm _ hβf_prod.integrable_sq).symm
    have hmod_mem : MemLp (pathMod S' T δ) 2 wienerMeasure :=
      (hS'_sup_mem.const_mul 2).mono'
        ((pathMod_stronglyMeasurable hS'_sp).mono (wienerFiltration.le T)).aestronglyMeasurable
        (hS'_cont.mono fun ω hc ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (pathMod_nonneg hc)]
          exact pathMod_le_two_sup hc)
    let N : C(ℝ≥0, ℝ) → ℝ := fun ω ↦
      pathMod S' T δ ω + 2 * Real.exp (-(n : ℝ) * (δ : ℝ)) * supOnIic T S' ω +
        (1 / Real.sqrt (2 * (n : ℝ))) * Fβ ω
    have hN_mem : MemLp N 2 wienerMeasure :=
      ((hmod_mem.add (hS'_sup_mem.const_mul _)).add (hFβ_mem.const_mul _))
    let G : C(ℝ≥0, ℝ) → ℝ := wienerMeasure[N | wienerFiltration T]
    have hG_l2 := integral_condExp_sq_le (wienerFiltration.le T) hN_mem
    obtain ⟨c, Γ, hc_meas, hc_mem, hG_rep⟩ :=
      hasMartingaleRepresentation_wiener T G stronglyMeasurable_condExp hG_l2.1
    let M : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t ω ↦ c ω + wienerItoIntegralProcess T Γ t ω
    have hM_cont : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ M t ω) (Set.Icc 0 T) :=
      (wienerItoIntegralProcess_continuousOn T Γ).mono fun ω hc ↦ continuousOn_const.add hc
    -- Pointwise-in-`t` conditional bound: `S' t - Y n t ≤ M t` a.s.
    have hpt_t (t : ℝ≥0) (ht : t ≤ T) : ∀ᵐ ω ∂wienerMeasure, S' t ω - Y n t ω ≤ M t ω := by
      have hset : ∀ A : Set C(ℝ≥0, ℝ), MeasurableSet[wienerFiltration t] A →
          ∫ ω in A, (S' t ω - Y n t ω) ∂wienerMeasure ≤ ∫ ω in A, M t ω ∂wienerMeasure := by
        intro A hA
        have hAm : MeasurableSet A := wienerFiltration.le t _ hA
        have hdisc := discounted_bsde_setIntegral_eq ht n (hsol n) hA
        let μA := wienerMeasure.restrict A
        let ν := brownianTimeMeasure.restrict (Set.Ioc t T)
        have hν_le : ν ≤ timeMeasureT T :=
          Measure.restrict_mono (Set.Ioc_subset_Ioc_left zero_le) le_rfl
        have : IsFiniteMeasure ν := ⟨by
          simp [ν, show brownianTimeMeasure = MathFin.ItoIntegralL2.timeMeasure from rfl,
            MathFin.ItoIntegralL2.timeMeasure_Ioc]⟩
        have hdrv_ge : ∀ᵐ z ∂(ν.prod μA),
            βf n z + (n : ℝ) * S' z.1 z.2 ≤ (n : ℝ) * Y n z.1 z.2 + β n z := by
          have h1 := ae_of_ae_trim wienerFiltration.predictable_le_prod (hsol n).driver_ae
          have h2 := ae_of_ae_trim wienerFiltration.predictable_le_prod (hβf_ae n)
          have hm : ν.prod μA ≤ (timeMeasureT T).prod wienerMeasure :=
            Measure.prod_mono hν_le Measure.restrict_le_self
          filter_upwards [(Measure.absolutelyContinuous_of_le hm).ae_le h1,
            (Measure.absolutelyContinuous_of_le hm).ae_le h2,
            Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
            Measure.quasiMeasurePreserving_snd.ae
              ((hmono_0 n).filter_mono (ae_restrict_le (s := A)))] with z hb hf hz h0
          rw [hb, hf]; unfold penalizedDriver
          have hmax : S' z.1 z.2 ≤ Y n z.1 z.2 + max (S z.1 z.2 - Y n z.1 z.2) 0 := by
            dsimp only [S']
            refine max_le ?_ ?_
            · linarith [le_max_left (S z.1 z.2 - Y n z.1 z.2) 0]
            · linarith [h0 z.1 hz.2, le_max_right (S z.1 z.2 - Y n z.1 z.2) 0]
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        -- Pathwise lower bound on `e^{-n(T-t)} ξ + ∫_{Ioc t T} e^{-n(s-t)} (βf n + n S')`.
        let e_t : ℝ≥0 → ℝ := fun s ↦ Real.exp (-(n : ℝ) * ((s : ℝ) - (t : ℝ)))
        have he_t_bdd : ∀ s ∈ Set.Ioc t T, ‖e_t s‖ ≤ 1 := fun s hs ↦ by
          dsimp only [e_t]; rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_le_coe.mpr hs.1.le])
        have hS'_prod_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ S' z.1 z.2) (ν.prod μA) := by
          have hdom : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ supOnIic T S' z.2) (ν.prod μA) :=
            ((integrable_const (1 : ℝ) : Integrable (fun _ : ℝ≥0 ↦ (1 : ℝ)) ν).mul_prod
              (hS'_sup_mem.integrable one_le_two).integrableOn).congr (ae_of_all _ fun z ↦ by simp)
          refine hdom.mono' ((hS'_sp.mono wienerFiltration.predictable_le_prod
            ).aestronglyMeasurable) ?_
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
            Measure.quasiMeasurePreserving_snd.ae
              (hS'_cont.filter_mono (ae_restrict_le (s := A)))] with z hz hc
          rw [Real.norm_eq_abs]; exact le_supOnIic hz.2 hc
        have hβf_prod_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ βf n z) (ν.prod μA) :=
          (hβf_prod.integrable one_le_two).mono_measure
            (Measure.prod_mono hν_le Measure.restrict_le_self)
        have hY_prod_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Y n z.1 z.2) (ν.prod μA) := by
          have hYp := memLp_of_memLp_trim wienerFiltration.predictable_le_prod
            (memLp_trim_of_ito_process T (hsol n).init_meas (hsol n).init_memLp (-(β n)) (Z n))
          have hcon : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Y n z.1 z.2) =ᵐ[
              (timeMeasureT T).prod wienerMeasure]
              fun z ↦ Y₀ n z.2 + wienerDriftProcess T (-(β n)) z.1 z.2 +
                wienerItoIntegralProcess T (Z n) z.1 z.2 := by
            filter_upwards [Measure.quasiMeasurePreserving_fst.ae
                (ae_restrict_mem measurableSet_Ioc),
              Measure.quasiMeasurePreserving_snd.ae (hsol n).process_eq,
              Measure.quasiMeasurePreserving_snd.ae
                (MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
                  T ContinuousMap.measurable_eval (-(β n))),
              Measure.quasiMeasurePreserving_snd.ae
                (MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
                  T ContinuousMap.measurable_eval (β n)),
              Measure.quasiMeasurePreserving_snd.ae
                (Measure.ae_ae_of_ae_prod
                  ((Measure.measurePreserving_swap (μ := wienerMeasure) (ν := timeMeasureT T)
                    ).quasiMeasurePreserving.ae
                    (ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_neg (β n)))))]
              with z hz hp hdneg hd hneg_ae
            have hdeq : wienerDriftProcess T (-(β n)) z.1 z.2 =
                -wienerDriftProcess T (β n) z.1 z.2 := by
              change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
                  ContinuousMap.measurable_eval (-(β n)) z.1 z.2 =
                -MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
                  ContinuousMap.measurable_eval (β n) z.1 z.2
              rw [hdneg z.1 hz.2, hd z.1 hz.2, ← integral_neg]
              refine integral_congr_ae ?_
              have hmt : ∀ᵐ s ∂(timeMeasureT T), (-(β n)) (s, z.2) = -β n (s, z.2) := hneg_ae
              rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T hz.2]
              exact hmt.filter_mono ae_restrict_le
            rw [hdeq, hp z.1 hz.2]; ring
          exact ((hYp.ae_eq hcon.symm).integrable one_le_two).mono_measure
            (Measure.prod_mono hν_le Measure.restrict_le_self)
        have hβ_prod_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ β n z) (ν.prod μA) :=
          ((memLp_of_memLp_trim wienerFiltration.predictable_le_prod
            (Lp.memLp (β n))).integrable one_le_two).mono_measure
            (Measure.prod_mono hν_le Measure.restrict_le_self)
        have hmul_disc : ∫ ω in A, Y n t ω ∂wienerMeasure =
            ∫ ω in A, (e_t T * ξ ω +
              ∫ s in Set.Ioc t T, e_t s * ((n : ℝ) * Y n s ω + β n (s, ω))
                ∂brownianTimeMeasure) ∂wienerMeasure := by
          have hm := congrArg (Real.exp ((n : ℝ) * (t : ℝ)) * ·) hdisc
          rw [← integral_const_mul, ← integral_const_mul] at hm
          have hl : (fun ω ↦ Real.exp ((n : ℝ) * (t : ℝ)) *
              (Real.exp (-(n : ℝ) * (t : ℝ)) * Y n t ω)) = Y n t := by
            ext ω; rw [← mul_assoc, ← Real.exp_add]; simp
          have hr : (fun ω ↦ Real.exp ((n : ℝ) * (t : ℝ)) *
              (Real.exp (-(n : ℝ) * (T : ℝ)) * ξ ω +
                ∫ s in Set.Ioc t T, Real.exp (-(n : ℝ) * (s : ℝ)) *
                  ((n : ℝ) * Y n s ω + β n (s, ω)) ∂brownianTimeMeasure)) =
              fun ω ↦ e_t T * ξ ω +
                ∫ s in Set.Ioc t T, e_t s * ((n : ℝ) * Y n s ω + β n (s, ω))
                  ∂brownianTimeMeasure := by
            ext ω; rw [mul_add, ← mul_assoc, ← Real.exp_add, ← integral_const_mul]
            congr 1
            · dsimp only [e_t]; congr 2; ring
            · refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
              dsimp only [e_t]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
          rwa [hl, hr] at hm
        have hlow_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
            e_t z.1 * (βf n z + (n : ℝ) * S' z.1 z.2)) (ν.prod μA) :=
          (hβf_prod_int.add (hS'_prod_int.const_mul (n : ℝ))).bdd_mul
            (by fun_prop : Continuous fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ e_t z.1).aestronglyMeasurable
            (Measure.quasiMeasurePreserving_fst.ae
              ((ae_restrict_mem measurableSet_Ioc).mono he_t_bdd))
        have hhigh_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
            e_t z.1 * ((n : ℝ) * Y n z.1 z.2 + β n z)) (ν.prod μA) :=
          ((hY_prod_int.const_mul (n : ℝ)).add hβ_prod_int).bdd_mul
            (by fun_prop : Continuous fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ e_t z.1).aestronglyMeasurable
            (Measure.quasiMeasurePreserving_fst.ae
              ((ae_restrict_mem measurableSet_Ioc).mono he_t_bdd))
        have hY_ge : ∫ ω, (e_t T * S' T ω +
            ∫ s in Set.Ioc t T, e_t s * (βf n (s, ω) + (n : ℝ) * S' s ω)
              ∂brownianTimeMeasure) ∂μA ≤ ∫ ω in A, Y n t ω ∂wienerMeasure := by
          rw [hmul_disc]
          have hS'T_int : Integrable (fun ω ↦ e_t T * S' T ω) μA :=
            ((hS'_sup_mem.integrable one_le_two).mono'
              ((hS'_sp.stronglyAdapted T).mono (wienerFiltration.le T)).aestronglyMeasurable
              (hS'_cont.mono fun ω hc ↦ by rw [Real.norm_eq_abs]; exact le_supOnIic le_rfl hc)
            ).integrableOn.const_mul (e_t T)
          have hξ_int : Integrable (fun ω ↦ e_t T * ξ ω) μA :=
            (hξ_mem.integrable one_le_two).integrableOn.const_mul (e_t T)
          have h1 := integral_mono_ae (hS'T_int.add hlow_int.integral_prod_right)
            (hξ_int.add hhigh_int.integral_prod_right) (by
              have hsw := (Measure.measurePreserving_swap (μ := μA) (ν := ν)
                ).quasiMeasurePreserving.ae hdrv_ge
              filter_upwards [hS'_term.filter_mono ae_restrict_le,
                Measure.ae_ae_of_ae_prod hsw,
                hlow_int.prod_left_ae,
                hhigh_int.prod_left_ae] with ω hT hdrv hl hh
              exact add_le_add (mul_le_mul_of_nonneg_left hT (Real.exp_pos _).le)
                (integral_mono_ae hl hh (hdrv.mono fun s hs ↦
                  mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le)))
          exact h1
        -- Now prove `S' t ω - (e_t T * S' T ω + ∫_{Ioc t T} e_t s * (βf n + n S')) ≤ N ω` a.s.!
        have hpt_N : ∀ᵐ ω ∂μA,
            S' t ω - (e_t T * S' T ω +
              ∫ s in Set.Ioc t T, e_t s * (βf n (s, ω) + (n : ℝ) * S' s ω)
                ∂brownianTimeMeasure) ≤ N ω := by
          have hβf_sl2 := hβf_prod.integrable_sq.prod_left_ae
          have hβf_sl1 := (hβf_prod.integrable one_le_two).prod_left_ae
          filter_upwards [hS'_cont.filter_mono ae_restrict_le,
            hβf_sl2.filter_mono ae_restrict_le, hβf_sl1.filter_mono ae_restrict_le]
            with ω hc hsq hl1
          have hI_S' : IntegrableOn (fun s ↦ e_t s * ((n : ℝ) * S' s ω))
              (Set.Ioc t T) brownianTimeMeasure := by
            have hcont_f : ContinuousOn (fun s ↦ e_t s * ((n : ℝ) * S' s ω)) (Set.Icc t T) :=
              (by fun_prop : Continuous fun s : ℝ≥0 ↦ e_t s).continuousOn.mul
                (continuousOn_const.mul (hc.mono (Set.Icc_subset_Icc_left zero_le)))
            have hfin : brownianTimeMeasure (Set.Ioc t T) ≠ ⊤ := by
              rw [show brownianTimeMeasure = MathFin.ItoIntegralL2.timeMeasure from rfl,
                MathFin.ItoIntegralL2.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top
            obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_f
            exact (integrableOn_const hfin).mono'
              ((hcont_f.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
              ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
                hB s (Set.Ioc_subset_Icc_self hs))
          have hI_βf : IntegrableOn (fun s ↦ e_t s * βf n (s, ω))
              (Set.Ioc t T) brownianTimeMeasure :=
            (hl1.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_left zero_le) le_rfl)
              ).bdd_mul (by fun_prop : Continuous e_t).aestronglyMeasurable
              ((ae_restrict_mem measurableSet_Ioc).mono he_t_bdd)
          have hsp_int : ∫ s in Set.Ioc t T, e_t s * (βf n (s, ω) + (n : ℝ) * S' s ω)
              ∂brownianTimeMeasure =
              (∫ s in Set.Ioc t T, e_t s * βf n (s, ω) ∂brownianTimeMeasure) +
              (∫ s in Set.Ioc t T, e_t s * ((n : ℝ) * S' s ω) ∂brownianTimeMeasure) := by
            have hrew : (fun s ↦ e_t s * (βf n (s, ω) + (n : ℝ) * S' s ω)) =
                fun s ↦ e_t s * βf n (s, ω) + e_t s * ((n : ℝ) * S' s ω) := by ext s; ring
            rw [hrew, integral_add hI_βf hI_S']
          rw [hsp_int]
          have hβ_bd : -(∫ s in Set.Ioc t T, e_t s * βf n (s, ω) ∂brownianTimeMeasure) ≤
              (1 / Real.sqrt (2 * (n : ℝ))) * Fβ ω := by
            have h1 : -(∫ s in Set.Ioc t T, e_t s * βf n (s, ω) ∂brownianTimeMeasure) ≤
                ∫ s in Set.Ioc t T, e_t s * |βf n (s, ω)| ∂brownianTimeMeasure := by
              rw [← integral_neg]
              exact integral_mono hI_βf.neg
                (hI_βf.norm.congr (ae_of_all _ fun s ↦ by
                  dsimp only [e_t]; rw [Real.norm_eq_abs, abs_mul,
                    abs_of_nonneg (Real.exp_pos _).le]))
                fun s ↦ by
                  have hnn := (Real.exp_pos (-(n : ℝ) * ((s : ℝ) - (t : ℝ)))).le
                  nlinarith [neg_abs_le (βf n (s, ω))]
            exact h1.trans (discounted_drift_abs_le ht hn hsq hl1)
          have hwt_eq : ∀ a b : ℝ≥0, a ≤ b →
              ∫ s in Set.Ioc a b, (n : ℝ) * e_t s ∂brownianTimeMeasure = e_t a - e_t b := by
            intro a b hab
            have hrew : (fun s : ℝ≥0 ↦ (n : ℝ) * e_t s) =
                fun s : ℝ≥0 ↦ Real.exp ((n : ℝ) * (t : ℝ)) *
                  ((n : ℝ) * Real.exp (-(n : ℝ) * (s : ℝ))) := by
              ext s; dsimp only [e_t]
              rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
            rw [hrew, integral_const_mul, setIntegral_Ioc_mul_exp_neg n hab, mul_sub,
              ← Real.exp_add, ← Real.exp_add]
            dsimp only [e_t]; congr 1 <;> (congr 1; ring)
          have hS'_diff_le : S' t ω - (e_t T * S' T ω +
              ∫ s in Set.Ioc t T, e_t s * ((n : ℝ) * S' s ω) ∂brownianTimeMeasure) ≤
              pathMod S' T δ ω + 2 * Real.exp (-(n : ℝ) * (δ : ℝ)) * supOnIic T S' ω := by
            have h1_wt : e_t T + ∫ s in Set.Ioc t T, (n : ℝ) * e_t s ∂brownianTimeMeasure = 1 := by
              rw [hwt_eq t T ht]; dsimp only [e_t]; simp
            have hI_wt : IntegrableOn (fun s ↦ (n : ℝ) * e_t s)
                (Set.Ioc t T) brownianTimeMeasure :=
              (by fun_prop : Continuous fun s : ℝ≥0 ↦ (n : ℝ) * e_t s).continuousOn
                |>.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
            have hS'_eq : S' t ω - (e_t T * S' T ω +
                ∫ s in Set.Ioc t T, e_t s * ((n : ℝ) * S' s ω) ∂brownianTimeMeasure) =
                e_t T * (S' t ω - S' T ω) +
                ∫ s in Set.Ioc t T, ((n : ℝ) * e_t s) * (S' t ω - S' s ω)
                  ∂brownianTimeMeasure := by
              have hrew : (fun s : ℝ≥0 ↦ ((n : ℝ) * e_t s) * (S' t ω - S' s ω)) =
                  fun s ↦ (n : ℝ) * e_t s * S' t ω - e_t s * ((n : ℝ) * S' s ω) := by ext s; ring
              rw [hrew, integral_sub (hI_wt.mul_const (S' t ω)) hI_S', integral_mul_const]
              linarith [mul_eq_mul_right_iff.mpr (Or.inl h1_wt) |>.trans (one_mul (S' t ω))]
            rw [hS'_eq]
            by_cases hTδ : (T : ℝ) - (t : ℝ) ≤ (δ : ℝ)
            · have hbd_T : S' t ω - S' T ω ≤ pathMod S' T δ ω :=
                (le_abs_self _).trans (abs_sub_le_pathMod hδ ht le_rfl
                  (by rw [abs_of_nonpos (by linarith [NNReal.coe_le_coe.mpr ht])]; linarith) hc)
              have hbd_s : ∀ s ∈ Set.Ioc t T, S' t ω - S' s ω ≤ pathMod S' T δ ω := fun s hs ↦
                (le_abs_self _).trans (abs_sub_le_pathMod hδ ht hs.2
                  (by rw [abs_of_nonpos (by linarith [NNReal.coe_le_coe.mpr hs.1.le])]
                      linarith [NNReal.coe_le_coe.mpr hs.2]) hc)
              have h1 := mul_le_mul_of_nonneg_left hbd_T
                (Real.exp_pos (-(n : ℝ) * ((T : ℝ) - (t : ℝ)))).le
              have h2 := integral_mono_ae
                (((hI_wt.mul_const (S' t ω)).sub hI_S').congr
                  (ae_of_all _ fun s ↦ by dsimp only [Pi.sub_apply]; ring))
                (hI_wt.mul_const (pathMod S' T δ ω))
                ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
                  mul_le_mul_of_nonneg_left (hbd_s s hs)
                    (mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos _).le))
              rw [integral_mul_const] at h2
              have htail_nn : 0 ≤ 2 * Real.exp (-(n : ℝ) * (δ : ℝ)) * supOnIic T S' ω := by
                have := supOnIic_nonneg hc; positivity
              have h_a : e_t T * (S' t ω - S' T ω) ≤ e_t T * pathMod S' T δ ω := h1
              have h_b : ∫ s in Set.Ioc t T, ((n : ℝ) * e_t s) * (S' t ω - S' s ω)
                  ∂brownianTimeMeasure ≤
                  (∫ s in Set.Ioc t T, (n : ℝ) * e_t s ∂brownianTimeMeasure) *
                    pathMod S' T δ ω := h2
              have h_sum := add_le_add h_a h_b
              rw [← add_mul, h1_wt, one_mul] at h_sum; linarith
            · push Not at hTδ
              let tδ : ℝ≥0 := t + δ
              have httδ : t ≤ tδ := le_self_add
              have htδT : tδ ≤ T := by
                rw [← NNReal.coe_le_coe]; change (t : ℝ) + (δ : ℝ) ≤ (T : ℝ); linarith
              have hbd_T : S' t ω - S' T ω ≤ 2 * supOnIic T S' ω := by
                linarith [le_abs_self (S' t ω - S' T ω), abs_sub (S' t ω) (S' T ω),
                  le_supOnIic ht hc, le_supOnIic le_rfl hc]
              have hbd_near : ∀ s ∈ Set.Ioc t tδ, S' t ω - S' s ω ≤ pathMod S' T δ ω :=
                fun s hs ↦ (le_abs_self _).trans (abs_sub_le_pathMod hδ ht (hs.2.trans htδT)
                  (by rw [abs_of_nonpos (by linarith [NNReal.coe_le_coe.mpr hs.1.le])]
                      have : (s : ℝ) ≤ (t : ℝ) + (δ : ℝ) := by
                        simpa [tδ] using NNReal.coe_le_coe.mpr hs.2
                      linarith) hc)
              have hbd_far : ∀ s ∈ Set.Ioc tδ T, S' t ω - S' s ω ≤ 2 * supOnIic T S' ω :=
                fun s hs ↦ by
                  linarith [le_abs_self (S' t ω - S' s ω), abs_sub (S' t ω) (S' s ω),
                    le_supOnIic ht hc, le_supOnIic hs.2 hc]
              have hsplit_u : ∫ s in Set.Ioc t T, ((n : ℝ) * e_t s) * (S' t ω - S' s ω)
                  ∂brownianTimeMeasure =
                  (∫ s in Set.Ioc t tδ, ((n : ℝ) * e_t s) * (S' t ω - S' s ω)
                    ∂brownianTimeMeasure) +
                  (∫ s in Set.Ioc tδ T, ((n : ℝ) * e_t s) * (S' t ω - S' s ω)
                    ∂brownianTimeMeasure) := by
                have hI : IntegrableOn (fun s ↦ ((n : ℝ) * e_t s) * (S' t ω - S' s ω))
                    (Set.Ioc t T) brownianTimeMeasure :=
                  ((hI_wt.mul_const (S' t ω)).sub hI_S').congr
                    (ae_of_all _ fun s ↦ by dsimp only [Pi.sub_apply]; ring)
                rw [← Set.Ioc_union_Ioc_eq_Ioc httδ htδT]
                exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
                  (hI.mono_set (Set.Ioc_subset_Ioc_right htδT))
                  (hI.mono_set (Set.Ioc_subset_Ioc_left httδ))
              have hnear_le : ∫ s in Set.Ioc t tδ, ((n : ℝ) * e_t s) * (S' t ω - S' s ω)
                  ∂brownianTimeMeasure ≤ pathMod S' T δ ω := by
                have hI : IntegrableOn (fun s ↦ ((n : ℝ) * e_t s) * (S' t ω - S' s ω))
                    (Set.Ioc t tδ) brownianTimeMeasure :=
                  (((hI_wt.mul_const (S' t ω)).sub hI_S').congr
                    (ae_of_all _ fun s ↦ by dsimp only [Pi.sub_apply]; ring)).mono_measure
                      (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htδT) le_rfl)
                have h1 := integral_mono_ae hI
                  ((hI_wt.mono_set (Set.Ioc_subset_Ioc_right htδT)).mul_const (pathMod S' T δ ω))
                  ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
                    mul_le_mul_of_nonneg_left (hbd_near s hs)
                      (mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos _).le))
                rw [integral_mul_const, hwt_eq t tδ httδ] at h1
                have he1 : e_t t = 1 := by dsimp only [e_t]; simp
                have he_nn : 0 ≤ e_t tδ := (Real.exp_pos _).le
                nlinarith [pathMod_nonneg (δ := δ) hc]
              have hfar_le : e_t T * (S' t ω - S' T ω) +
                  ∫ s in Set.Ioc tδ T, ((n : ℝ) * e_t s) * (S' t ω - S' s ω)
                    ∂brownianTimeMeasure ≤
                  2 * Real.exp (-(n : ℝ) * (δ : ℝ)) * supOnIic T S' ω := by
                have hI : IntegrableOn (fun s ↦ ((n : ℝ) * e_t s) * (S' t ω - S' s ω))
                    (Set.Ioc tδ T) brownianTimeMeasure :=
                  (((hI_wt.mul_const (S' t ω)).sub hI_S').congr
                    (ae_of_all _ fun s ↦ by dsimp only [Pi.sub_apply]; ring)).mono_measure
                      (Measure.restrict_mono (Set.Ioc_subset_Ioc_left httδ) le_rfl)
                have h1 := integral_mono_ae hI
                  ((hI_wt.mono_set (Set.Ioc_subset_Ioc_left httδ)).mul_const (2 * supOnIic T S' ω))
                  ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
                    mul_le_mul_of_nonneg_left (hbd_far s hs)
                      (mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos _).le))
                rw [integral_mul_const, hwt_eq tδ T htδT] at h1
                have h2 := mul_le_mul_of_nonneg_left hbd_T
                  (Real.exp_pos (-(n : ℝ) * ((T : ℝ) - (t : ℝ)))).le
                have heδ : e_t tδ = Real.exp (-(n : ℝ) * (δ : ℝ)) := by
                  dsimp only [e_t, tδ]; congr 1; push_cast; ring
                rw [heδ, sub_mul] at h1
                linarith [h1, h2]
              rw [hsplit_u]; linarith
          dsimp only [N]; linarith
        have hS't_int : Integrable (S' t) μA :=
          ((hS'_sup_mem.integrable one_le_two).mono'
            ((hS'_sp.stronglyAdapted t).mono (wienerFiltration.le t)).aestronglyMeasurable
            (hS'_cont.mono fun ω hc ↦ by
              rw [Real.norm_eq_abs]; exact le_supOnIic ht hc)).integrableOn
        have hYnt_int : Integrable (Y n t) μA := by
          have hD : MemLp (wienerDriftProcess T (β n) t) 2 wienerMeasure := by
            refine (drift_sup_l2_le (β n)).1.mono'
              (((driftContinuousMod_isStronglyPredictable
                T ContinuousMap.measurable_eval (β n)).stronglyAdapted t).mono
                (wienerFiltration.le t)).aestronglyMeasurable ?_
            filter_upwards
              [MathFin.FilteredIto.driftContinuousMod_continuousOn
                T ContinuousMap.measurable_eval (β n)] with ω hc
            rw [Real.norm_eq_abs]; exact le_supOnIic ht hc
          have hM' : MemLp (wienerItoIntegralProcess T (Z n) t) 2 wienerMeasure :=
            (Lp.memLp (wienerItoIntegralAt T t (Z n))).ae_eq
              (wienerItoIntegralProcess_modification T (Z n) ht).symm
          exact ((((hsol n).init_memLp.sub hD).add hM').ae_eq
            ((hsol n).process_eq.mono fun ω hω ↦ (hω t ht).symm)).integrable one_le_two
              |>.integrableOn
        have hS'T_int : Integrable (fun ω ↦ e_t T * S' T ω) μA :=
          ((hS'_sup_mem.integrable one_le_two).mono'
            ((hS'_sp.stronglyAdapted T).mono (wienerFiltration.le T)).aestronglyMeasurable
            (hS'_cont.mono fun ω hc ↦ by rw [Real.norm_eq_abs]; exact le_supOnIic le_rfl hc)
          ).integrableOn.const_mul (e_t T)
        have hsub_le : ∫ ω in A, (S' t ω - Y n t ω) ∂wienerMeasure ≤
            ∫ ω in A, N ω ∂wienerMeasure := by
          rw [integral_sub hS't_int hYnt_int]
          have h1 := integral_mono_ae (hS't_int.sub (hS'T_int.add hlow_int.integral_prod_right))
            (hN_mem.integrable one_le_two).integrableOn hpt_N
          have hsub' : ∫ ω, (S' t ω - (e_t T * S' T ω +
              ∫ s in Set.Ioc t T, e_t s * (βf n (s, ω) + (n : ℝ) * S' s ω)
                ∂brownianTimeMeasure)) ∂μA =
            (∫ ω, S' t ω ∂μA) - ∫ ω, (e_t T * S' T ω +
              ∫ s in Set.Ioc t T, e_t s * (βf n (s, ω) + (n : ℝ) * S' s ω)
                ∂brownianTimeMeasure) ∂μA :=
            integral_sub hS't_int (hS'T_int.add hlow_int.integral_prod_right)
          have hsub'' : ∫ ω, S' t ω ∂μA - ∫ ω, (e_t T * S' T ω +
              ∫ s in Set.Ioc t T, e_t s * (βf n (s, ω) + (n : ℝ) * S' s ω)
                ∂brownianTimeMeasure) ∂μA ≤ ∫ ω, N ω ∂μA := by
            rw [← hsub']; exact h1
          have hY_ge' : ∫ ω, (e_t T * S' T ω +
              ∫ s in Set.Ioc t T, e_t s * (βf n (s, ω) + (n : ℝ) * S' s ω)
                ∂brownianTimeMeasure) ∂μA ≤ ∫ ω, Y n t ω ∂μA := hY_ge
          change ∫ ω, S' t ω ∂μA - ∫ ω, Y n t ω ∂μA ≤ ∫ ω, N ω ∂μA
          linarith [hsub'', hY_ge']
        have hN_eq_M : ∫ ω in A, N ω ∂wienerMeasure = ∫ ω in A, M t ω ∂wienerMeasure := by
          rw [← setIntegral_condExp (wienerFiltration.le T) (hN_mem.integrable one_le_two)
            (wienerFiltration.mono ht _ hA)]
          change ∫ ω in A, G ω ∂wienerMeasure = _
          rw [integral_congr_ae (hG_rep.filter_mono (ae_restrict_le (s := A)))]
          have hc_int : Integrable c μA := (hc_mem.integrable one_le_two).integrableOn
          have hIT_int : Integrable (wienerItoIntegral T Γ) μA :=
            ((Lp.memLp (wienerItoIntegral T Γ)).integrable one_le_two).integrableOn
          have hIt_int : Integrable (wienerItoIntegralProcess T Γ t) μA :=
            (((Lp.memLp (wienerItoIntegralAt T t Γ)).ae_eq
              (wienerItoIntegralProcess_modification T Γ ht).symm).integrable one_le_two
              ).integrableOn
          have hIT_eq : ∫ ω in A, wienerItoIntegral T Γ ω ∂wienerMeasure =
              ∫ ω in A, wienerItoIntegralProcess T Γ t ω ∂wienerMeasure := by
            rw [show (wienerItoIntegral T Γ : C(ℝ≥0, ℝ) → ℝ) = wienerItoIntegralAt T T Γ
              from congrArg (fun u : Lp ℝ 2 wienerMeasure ↦ (u : C(ℝ≥0, ℝ) → ℝ))
                (wienerItoIntegralAt_terminal T Γ).symm]
            rw [integral_congr_ae ((wienerItoIntegralProcess_modification T Γ le_rfl).symm
              |>.filter_mono (ae_restrict_le (s := A)))]
            have hm := wienerItoIntegralProcess_setIntegral_eq ht le_rfl Γ hA
            rw [integral_sub
              (((Lp.memLp (wienerItoIntegralAt T T Γ)).ae_eq
                (wienerItoIntegralProcess_modification T Γ le_rfl).symm).integrable one_le_two
                ).integrableOn hIt_int] at hm
            linarith
          change ∫ ω, c ω + wienerItoIntegral T Γ ω ∂μA =
            ∫ ω, c ω + wienerItoIntegralProcess T Γ t ω ∂μA
          rw [integral_add hc_int hIT_int, integral_add hc_int hIt_int, hIT_eq]
        exact hsub_le.trans_eq hN_eq_M
      have hl_sm : StronglyMeasurable[wienerFiltration t] (fun ω ↦ S' t ω - Y n t ω) :=
        (hS'_sp.stronglyAdapted t).sub ((hY_sp n).stronglyAdapted t)
      have hr_sm : StronglyMeasurable[wienerFiltration t] (M t) :=
        (hc_meas.mono (wienerFiltration.mono zero_le)).add
          ((wienerItoIntegralProcess_predictable T Γ).stronglyAdapted t)
      have hl_int : Integrable (fun ω ↦ S' t ω - Y n t ω)
          (wienerMeasure.trim (wienerFiltration.le t)) := by
        have h1 : Integrable (S' t) wienerMeasure :=
          (hS'_sup_mem.integrable one_le_two).mono'
            ((hS'_sp.stronglyAdapted t).mono (wienerFiltration.le t)).aestronglyMeasurable
            (hS'_cont.mono fun ω hc ↦ by rw [Real.norm_eq_abs]; exact le_supOnIic ht hc)
        have h2 : Integrable (Y n t) wienerMeasure := by
          have hD : MemLp (wienerDriftProcess T (β n) t) 2 wienerMeasure := by
            refine (drift_sup_l2_le (β n)).1.mono'
              (((driftContinuousMod_isStronglyPredictable
                T ContinuousMap.measurable_eval (β n)).stronglyAdapted t).mono
                (wienerFiltration.le t)).aestronglyMeasurable ?_
            filter_upwards
              [MathFin.FilteredIto.driftContinuousMod_continuousOn
                T ContinuousMap.measurable_eval (β n)] with ω hc
            rw [Real.norm_eq_abs]; exact le_supOnIic ht hc
          have hM' : MemLp (wienerItoIntegralProcess T (Z n) t) 2 wienerMeasure :=
            (Lp.memLp (wienerItoIntegralAt T t (Z n))).ae_eq
              (wienerItoIntegralProcess_modification T (Z n) ht).symm
          exact ((((hsol n).init_memLp.sub hD).add hM').ae_eq
            ((hsol n).process_eq.mono fun ω hω ↦ (hω t ht).symm)).integrable one_le_two
        exact (h1.sub h2).trim (wienerFiltration.le t) hl_sm
      have hr_int : Integrable (M t) (wienerMeasure.trim (wienerFiltration.le t)) := by
        have h1 := (hc_mem.add ((Lp.memLp (wienerItoIntegralAt T t Γ)).ae_eq
          (wienerItoIntegralProcess_modification T Γ ht).symm)).integrable one_le_two
        exact h1.trim (wienerFiltration.le t) hr_sm
      refine ae_le_of_ae_le_trim (hm := wienerFiltration.le t) ?_
      refine ae_le_of_forall_setIntegral_le hl_int hr_int fun A hA _ ↦ ?_
      rw [← setIntegral_trim (wienerFiltration.le t) hl_sm hA,
        ← setIntegral_trim (wienerFiltration.le t) hr_sm hA]
      exact hset A hA
    -- Extend `S' t - Y n t ≤ M t` to ALL `t ≤ T` via rationals + continuity.
    have hq_all : ∀ᵐ ω ∂wienerMeasure, ∀ q : RatIcc T,
        S' (Real.toNNReal q.1) ω - Y n (Real.toNNReal q.1) ω ≤ M (Real.toNNReal q.1) ω :=
      ae_all_iff.mpr fun q ↦ hpt_t _ (Real.toNNReal_le_iff_le_coe.mpr q.2.2)
    have hsup_le_M : ∀ᵐ ω ∂wienerMeasure,
        supPosOnIic T (fun t ω ↦ S t ω - Y n t ω) ω ≤ supOnIic T M ω := by
      filter_upwards [hS'_cont, hS_cont, ae_continuousOn_of_bsde_sol (hsol n), hM_cont, hq_all]
        with ω hS'c hSc hYc hMc hq
      have hM_nn := supOnIic_nonneg hMc
      refine ciSup_le fun t ↦ ?_
      refine max_le ?_ hM_nn
      obtain ⟨qn, hqn⟩ := exists_ratIcc_tendsto t.property
      have hmem : ∀ k, Real.toNNReal (qn k).1 ∈ Set.Icc (0 : ℝ≥0) T := fun k ↦
        ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr (qn k).2.2⟩
      have htin := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hqn
        (Eventually.of_forall hmem)
      have hl := ((hS'c.sub hYc) t ⟨zero_le, t.property⟩).tendsto.comp htin
      have hr := (hMc t ⟨zero_le, t.property⟩).tendsto.comp htin
      have hle_t : S' t ω - Y n t ω ≤ M t ω :=
        le_of_tendsto_of_tendsto hl hr (Eventually.of_forall fun k ↦ hq (qn k))
      exact (sub_le_sub_right (le_max_left _ _) _).trans
        (hle_t.trans ((le_abs_self _).trans (le_supOnIic t.property hMc)))
    -- Apply `wienerItoIntegralProcess_doob_l2` to `M`.
    have hdoob := wienerItoIntegralProcess_doob_l2 T Γ
    have hM_sup_bd : ∫ ω, (supOnIic T M ω) ^ 2 ∂wienerMeasure ≤
        8 * ∫ ω, (G ω) ^ 2 ∂wienerMeasure := by
      have hc_const : c =ᵐ[wienerMeasure] fun _ ↦ c 0 := wienerFiltration_zero_ae_const hc_meas
      have hpt_M : ∀ᵐ ω ∂wienerMeasure,
          (supOnIic T M ω) ^ 2 ≤
            2 * (c 0) ^ 2 + 2 * (supOnIic T (wienerItoIntegralProcess T Γ) ω) ^ 2 := by
        filter_upwards [hc_const, hM_cont, wienerItoIntegralProcess_continuousOn T Γ]
          with ω hc0 hMc hIc
        have hle : supOnIic T M ω ≤ |c 0| + supOnIic T (wienerItoIntegralProcess T Γ) ω := by
          refine ciSup_le fun t ↦ ?_
          dsimp only [M]; rw [hc0]
          exact (abs_add_le _ _).trans (add_le_add le_rfl (le_supOnIic t.property hIc))
        have hsq := pow_le_pow_left₀ (supOnIic_nonneg hMc) hle 2
        nlinarith [sq_nonneg (|c 0| - supOnIic T (wienerItoIntegralProcess T Γ) ω),
          sq_abs (c 0)]
      have hM_sm : AEStronglyMeasurable (supOnIic T M) wienerMeasure :=
        supOnIic_aestronglyMeasurable
          ((isStronglyPredictable_init hc_meas).add (wienerItoIntegralProcess_predictable T Γ))
          hM_cont
      have hdom := (integrable_const (2 * (c 0) ^ 2)).add (hdoob.1.integrable_sq.const_mul 2)
      have hM_int := hdom.mono' (hM_sm.pow 2) (hpt_M.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hω)
      have hG_sq : ∫ ω, (G ω) ^ 2 ∂wienerMeasure = (c 0) ^ 2 + ‖Γ‖ ^ 2 := by
        have heq : (fun ω ↦ (G ω) ^ 2) =ᵐ[wienerMeasure]
            fun ω ↦ (c 0) ^ 2 + 2 * c 0 * wienerItoIntegral T Γ ω +
              (wienerItoIntegral T Γ ω) ^ 2 := by
          filter_upwards [hG_rep, hc_const] with ω hg hc0
          rw [hg, hc0]; ring
        rw [integral_congr_ae heq]
        have hI1 : Integrable (wienerItoIntegral T Γ) wienerMeasure :=
          (Lp.memLp _).integrable one_le_two
        have hI2 : Integrable (fun ω ↦ (wienerItoIntegral T Γ ω) ^ 2) wienerMeasure :=
          (Lp.memLp _).integrable_sq
        have hadd1 := integral_add ((integrable_const ((c 0) ^ 2)).add
          (hI1.const_mul (2 * c 0))) hI2
        have hadd2 := integral_add (integrable_const ((c 0) ^ 2)) (hI1.const_mul (2 * c 0))
        dsimp only [Pi.add_apply] at hadd1 hadd2
        rw [hadd1, hadd2, integral_const, integral_const_mul,
          wienerItoIntegral_integral_eq_zero T Γ]
        have hI_norm : ∫ ω, (wienerItoIntegral T Γ ω) ^ 2 ∂wienerMeasure = ‖Γ‖ ^ 2 := by
          rw [← wienerItoIntegral_norm T Γ, ← real_inner_self_eq_norm_sq, L2.inner_def]
          exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [sq_abs])
        simp [hI_norm]
      have h1 := integral_mono_ae hM_int hdom hpt_M
      have ha : ∫ ω, 2 * (c 0) ^ 2 + 2 * (supOnIic T (wienerItoIntegralProcess T Γ) ω) ^ 2
            ∂wienerMeasure =
          (∫ _ω, 2 * (c 0) ^ 2 ∂wienerMeasure) +
            ∫ ω, 2 * (supOnIic T (wienerItoIntegralProcess T Γ) ω) ^ 2 ∂wienerMeasure :=
        integral_add (integrable_const (2 * (c 0) ^ 2)) (hdoob.1.integrable_sq.const_mul 2)
      have h1' : ∫ ω, (supOnIic T M ω) ^ 2 ∂wienerMeasure ≤
          ∫ ω, 2 * (c 0) ^ 2 + 2 * (supOnIic T (wienerItoIntegralProcess T Γ) ω) ^ 2
            ∂wienerMeasure := h1
      rw [ha, integral_const, integral_const_mul] at h1'
      have h1 := h1'
      simp only [probReal_univ, smul_eq_mul, one_mul] at h1
      rw [hG_sq]
      have hd2 : ∫ ω, (supOnIic T (wienerItoIntegralProcess T Γ) ω) ^ 2 ∂wienerMeasure ≤
          4 * ‖Γ‖ ^ 2 := hdoob.2
      have h2 := mul_le_mul_of_nonneg_left hd2 (by norm_num : (0 : ℝ) ≤ 2)
      linarith [h1, h2, sq_nonneg (c 0)]
    have hN_sq_le : ∫ ω, (N ω) ^ 2 ∂wienerMeasure ≤
        3 * (∫ ω, (pathMod S' T δ ω) ^ 2 ∂wienerMeasure) +
        12 * Real.exp (-2 * (n : ℝ) * (δ : ℝ)) * (∫ ω, (supOnIic T S' ω) ^ 2 ∂wienerMeasure) +
        (3 / (2 * (n : ℝ))) * C_bd := by
      have hpt3 : ∀ ω, (N ω) ^ 2 ≤
          3 * (pathMod S' T δ ω) ^ 2 +
          12 * Real.exp (-2 * (n : ℝ) * (δ : ℝ)) * (supOnIic T S' ω) ^ 2 +
          (3 / (2 * (n : ℝ))) * (Fβ ω) ^ 2 := fun ω ↦ by
        dsimp only [N]
        have hexp2 : Real.exp (-(n : ℝ) * (δ : ℝ)) ^ 2 = Real.exp (-2 * (n : ℝ) * (δ : ℝ)) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have hsq_rt : (1 / Real.sqrt (2 * (n : ℝ))) ^ 2 = 1 / (2 * (n : ℝ)) := by
          rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
        have h3 := sq_add_three_le (pathMod S' T δ ω)
          (2 * Real.exp (-(n : ℝ) * (δ : ℝ)) * supOnIic T S' ω)
          ((1 / Real.sqrt (2 * (n : ℝ))) * Fβ ω)
        have heq1 : (2 * Real.exp (-(n : ℝ) * (δ : ℝ)) * supOnIic T S' ω) ^ 2 =
            4 * Real.exp (-2 * (n : ℝ) * (δ : ℝ)) * (supOnIic T S' ω) ^ 2 := by
          rw [mul_pow, mul_pow, hexp2]; ring
        have heq2 : ((1 / Real.sqrt (2 * (n : ℝ))) * Fβ ω) ^ 2 =
            (1 / (2 * (n : ℝ))) * (Fβ ω) ^ 2 := by rw [mul_pow, hsq_rt]
        rw [heq1, heq2] at h3
        refine h3.trans_eq ?_; ring
      have h1 := integral_mono hN_mem.integrable_sq
        (((hmod_mem.integrable_sq.const_mul 3).add
          (hS'_sup_mem.integrable_sq.const_mul _)).add
          (hFβ_mem.integrable_sq.const_mul _)) hpt3
      have ha1 := integral_add ((hmod_mem.integrable_sq.const_mul 3).add
        (hS'_sup_mem.integrable_sq.const_mul (12 * Real.exp (-2 * (n : ℝ) * (δ : ℝ)))))
        (hFβ_mem.integrable_sq.const_mul (3 / (2 * (n : ℝ))))
      have ha2 := integral_add (hmod_mem.integrable_sq.const_mul 3)
        (hS'_sup_mem.integrable_sq.const_mul (12 * Real.exp (-2 * (n : ℝ) * (δ : ℝ))))
      dsimp only [Pi.add_apply] at ha1 ha2
      have h1' : ∫ ω, (N ω) ^ 2 ∂wienerMeasure ≤
          (∫ ω, 3 * (pathMod S' T δ ω) ^ 2 +
            12 * Real.exp (-2 * (n : ℝ) * (δ : ℝ)) * (supOnIic T S' ω) ^ 2 +
            (3 / (2 * (n : ℝ))) * (Fβ ω) ^ 2 ∂wienerMeasure) := h1
      rw [ha1, ha2, integral_const_mul, integral_const_mul, integral_const_mul, hFβ_sq] at h1'
      have h1 := h1'
      have hbd := mul_le_mul_of_nonneg_left (hβf_bd n) (by positivity : (0 : ℝ) ≤ 3 / (2 * (n : ℝ)))
      linarith
    have hM_sup_int : Integrable (fun ω ↦ (supOnIic T M ω) ^ 2) wienerMeasure := by
      have hM_sm := supOnIic_aestronglyMeasurable
        ((isStronglyPredictable_init hc_meas).add (wienerItoIntegralProcess_predictable T Γ))
        hM_cont
      refine ((integrable_const (2 * (c 0) ^ 2)).add
        (hdoob.1.integrable_sq.const_mul 2)).mono' (hM_sm.pow 2) ?_
      filter_upwards [wienerFiltration_zero_ae_const hc_meas, hM_cont,
        wienerItoIntegralProcess_continuousOn T Γ] with ω hc0 hMc hIc
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hle : supOnIic T M ω ≤ |c 0| + supOnIic T (wienerItoIntegralProcess T Γ) ω := by
        refine ciSup_le fun t ↦ ?_
        dsimp only [M]; rw [hc0]
        exact (abs_add_le _ _).trans (add_le_add le_rfl (le_supOnIic t.property hIc))
      have hsq := pow_le_pow_left₀ (supOnIic_nonneg hMc) hle 2
      have h0 : 0 ≤ (|c 0| - supOnIic T (wienerItoIntegralProcess T Γ) ω) ^ 2 :=
        sq_nonneg _
      have h1' : (|c 0| + supOnIic T (wienerItoIntegralProcess T Γ) ω) ^ 2 ≤
          2 * (c 0) ^ 2 + 2 * (supOnIic T (wienerItoIntegralProcess T Γ) ω) ^ 2 := by
        have hs : (|c 0| + supOnIic T (wienerItoIntegralProcess T Γ) ω) ^ 2 +
            (|c 0| - supOnIic T (wienerItoIntegralProcess T Γ) ω) ^ 2 =
            2 * (c 0) ^ 2 + 2 * (supOnIic T (wienerItoIntegralProcess T Γ) ω) ^ 2 := by
          rw [add_sq, sub_sq, sq_abs]; ring
        linarith [h0, hs]
      exact hsq.trans h1'
    have hviol_le_M : ∫ ω, (supPosOnIic T (fun t ω ↦ S t ω - Y n t ω) ω) ^ 2 ∂wienerMeasure ≤
        ∫ ω, (supOnIic T M ω) ^ 2 ∂wienerMeasure :=
      integral_mono_ae (hviol_mem n).integrable_sq hM_sup_int (by
        filter_upwards [hsup_le_M, hS_cont, ae_continuousOn_of_bsde_sol (hsol n)] with ω hle h1 h2
        exact pow_le_pow_left₀ (supPosOnIic_nonneg (h1.sub h2)) hle 2)
    have h8G := mul_le_mul_of_nonneg_left hG_l2.2 (by norm_num : (0 : ℝ) ≤ 8)
    have h8N := mul_le_mul_of_nonneg_left hN_sq_le (by norm_num : (0 : ℝ) ≤ 8)
    have heq_r : 8 * (3 * (∫ ω, (pathMod S' T δ ω) ^ 2 ∂wienerMeasure) +
          12 * Real.exp (-2 * (n : ℝ) * (δ : ℝ)) *
            (∫ ω, (supOnIic T S' ω) ^ 2 ∂wienerMeasure) +
          (3 / (2 * (n : ℝ))) * C_bd) =
        24 * (∫ ω, (pathMod S' T δ ω) ^ 2 ∂wienerMeasure) +
        96 * Real.exp (-2 * (n : ℝ) * (δ : ℝ)) *
          (∫ ω, (supOnIic T S' ω) ^ 2 ∂wienerMeasure) +
        (12 / (n : ℝ)) * C_bd := by ring
    rw [heq_r] at h8N
    linarith [hviol_le_M, hM_sup_bd, h8G, h8N]
  refine ⟨hviol_mem, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick `δ = 1 / (k + 1)` via DCT on `pathMod S' T (1 / (k + 1))`.
  have hmod_lim : Tendsto (fun k : ℕ ↦
      ∫ ω, (pathMod S' T ((1 : ℝ≥0) / ((k : ℝ≥0) + 1)) ω) ^ 2 ∂wienerMeasure) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂wienerMeasure := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ 4 * (supOnIic T S' ω) ^ 2)
      (fun k ↦ ((pathMod_stronglyMeasurable hS'_sp).mono
        (wienerFiltration.le T)).aestronglyMeasurable.pow 2)
      (hS'_sup_mem.integrable_sq.const_mul 4)
      (fun k ↦ hS'_cont.mono fun ω hc ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hle := pathMod_le_two_sup (δ := (1 : ℝ≥0) / ((k : ℝ≥0) + 1)) hc
        nlinarith [pathMod_nonneg (δ := (1 : ℝ≥0) / ((k : ℝ≥0) + 1)) hc])
      (hS'_cont.mono fun ω hc ↦ by simpa using (pathMod_tendsto_zero hc).pow 2)
  obtain ⟨k, hk⟩ := (hmod_lim.eventually (Iio_mem_nhds (by linarith : 0 < ε / 72))).exists
  let δ : ℝ≥0 := (1 : ℝ≥0) / ((k : ℝ≥0) + 1)
  have hδ_pos : 0 < δ := by positivity
  have hterm1 : 24 * (∫ ω, (pathMod S' T δ ω) ^ 2 ∂wienerMeasure) < ε / 3 := by
    linarith [show ∫ ω, (pathMod S' T δ ω) ^ 2 ∂wienerMeasure < ε / 72 from hk]
  have hlim2 : Tendsto (fun n : ℕ ↦
      96 * Real.exp (-2 * (n : ℝ) * (δ : ℝ)) * (∫ ω, (supOnIic T S' ω) ^ 2 ∂wienerMeasure))
      atTop (𝓝 0) := by
    have hd : Tendsto (fun n : ℕ ↦ Real.exp (-2 * (n : ℝ) * (δ : ℝ))) atTop (𝓝 0) := by
      have h := Real.tendsto_exp_atBot.comp
        ((tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_mul_const
          (show 0 < 2 * (δ : ℝ) by positivity))
      exact h.congr (fun n ↦ by dsimp only [Function.comp_def]; congr 1; ring)
    simpa using (hd.const_mul 96).mul_const _
  have hlim3 : Tendsto (fun n : ℕ ↦ (12 / (n : ℝ)) * C_bd) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 12).mul_const C_bd
  obtain ⟨N₁, hN₁⟩ :=
    (hlim2.eventually (Iio_mem_nhds (by linarith : 0 < ε / 3))).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ :=
    (hlim3.eventually (Iio_mem_nhds (by linarith : 0 < ε / 3))).exists_forall_of_atTop
  refine ⟨max 1 (max N₁ N₂), fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.one_pos ((le_max_left _ _).trans hn)
  have h1 : n ≥ N₁ := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have h2 : n ≥ N₂ := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  linarith [hcore δ hδ_pos n hn_pos, hN₁ n h1, hN₂ n h2]

/-! ### 5. Cauchy estimates & complete El Karoui et al. (1997) Theorem 5.2 construction -/

/-- Elementary pointwise El Karoui et al. (1997) eq. (6.11) cross-term inequality:
`(ym - yn) * (m (S - ym)⁺ - n (S - yn)⁺) ≤ (m + n) * (S - ym)⁺ * (S - yn)⁺`. -/
lemma elkaroui_cross_term_le (m n : ℕ) (S ym yn : ℝ) :
    (ym - yn) * ((m : ℝ) * max (S - ym) 0 - (n : ℝ) * max (S - yn) 0) ≤
      (m : ℝ) * max (S - ym) 0 * max (S - yn) 0 +
      (n : ℝ) * max (S - yn) 0 * max (S - ym) 0 := by
  have hm : (ym - S) * max (S - ym) 0 ≤ 0 := by
    rcases le_total 0 (S - ym) with h | h
    · rw [max_eq_left h]; nlinarith
    · rw [max_eq_right h]; simp
  have hn : (yn - S) * max (S - yn) 0 ≤ 0 := by
    rcases le_total 0 (S - yn) with h | h
    · rw [max_eq_left h]; nlinarith
    · rw [max_eq_right h]; simp
  have h1 : (S - yn) * ((m : ℝ) * max (S - ym) 0) ≤
      (m : ℝ) * max (S - ym) 0 * max (S - yn) 0 := by
    have hnn : 0 ≤ (m : ℝ) * max (S - ym) 0 := mul_nonneg (Nat.cast_nonneg m) (le_max_right _ _)
    nlinarith [le_max_left (S - yn) 0]
  have h2 : (S - ym) * ((n : ℝ) * max (S - yn) 0) ≤
      (n : ℝ) * max (S - yn) 0 * max (S - ym) 0 := by
    have hnn : 0 ≤ (n : ℝ) * max (S - yn) 0 := mul_nonneg (Nat.cast_nonneg n) (le_max_right _ _)
    nlinarith [le_max_left (S - ym) 0]
  have hsp : (ym - yn) * ((m : ℝ) * max (S - ym) 0 - (n : ℝ) * max (S - yn) 0) =
      (m : ℝ) * ((ym - S) * max (S - ym) 0) + (S - yn) * ((m : ℝ) * max (S - ym) 0) +
      (n : ℝ) * ((yn - S) * max (S - yn) 0) + (S - ym) * ((n : ℝ) * max (S - yn) 0) := by ring
  nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]

/-- **Cauchy-Schwarz inequality in `L²(wienerMeasure)`.** -/
lemma integral_mul_le_sqrt_mul_sqrt {f g : C(ℝ≥0, ℝ) → ℝ}
    (hf : MemLp f 2 wienerMeasure) (hg : MemLp g 2 wienerMeasure) :
    ∫ ω, f ω * g ω ∂wienerMeasure ≤
      Real.sqrt (∫ ω, (f ω) ^ 2 ∂wienerMeasure) *
        Real.sqrt (∫ ω, (g ω) ^ 2 ∂wienerMeasure) :=
  integral_mul_le_sqrt_mul_sqrt_gen hf hg

/-- **Finite-grid weak `(1, 1)` maximal inequality** proved by direct induction on a sorted list
of times in `[0, T]` (no stopping-time API overhead). -/
lemma finite_grid_weak_l1 {T : ℝ≥0} {Z : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {R : C(ℝ≥0, ℝ) → ℝ}
    {lam : ℝ} (_hlam : 0 < lam)
    (_hR_nn : ∀ᵐ ω ∂wienerMeasure, 0 ≤ R ω) (hR_int : Integrable R wienerMeasure)
    (hZ_sm : ∀ t ≤ T, StronglyMeasurable[wienerFiltration t] (Z t))
    (hZ_int : ∀ t ≤ T, Integrable (Z t) wienerMeasure)
    (hZ_le : ∀ t ≤ T, ∀ A : Set C(ℝ≥0, ℝ), MeasurableSet[wienerFiltration t] A →
      ∫ ω in A, Z t ω ∂wienerMeasure ≤ ∫ ω in A, R ω ∂wienerMeasure) :
    ∀ (L : List ℝ≥0), L.Pairwise (· ≤ ·) → (∀ t ∈ L, t ≤ T) →
      ∀ (t₀ : ℝ≥0), (∀ t ∈ L, t₀ ≤ t) →
      ∀ (B : Set C(ℝ≥0, ℝ)), MeasurableSet[wienerFiltration t₀] B →
        lam * wienerMeasure.real (B ∩ {ω | ∃ t ∈ L, lam ≤ Z t ω}) ≤
          ∫ ω in (B ∩ {ω | ∃ t ∈ L, lam ≤ Z t ω}), R ω ∂wienerMeasure := by
  intro L
  induction L with
  | nil =>
    intro _ _ _ _ B _
    simp
  | cons t ts ih =>
    intro hpw hle t₀ ht₀ B hB
    rw [List.pairwise_cons] at hpw
    have htT : t ≤ T := hle t (List.mem_cons_self ..)
    have htsT : ∀ u ∈ ts, u ≤ T := fun u hu ↦ hle u (List.mem_cons_of_mem _ hu)
    have ht₀t : t₀ ≤ t := ht₀ t (List.mem_cons_self ..)
    have hBt : MeasurableSet[wienerFiltration t] B := wienerFiltration.mono ht₀t _ hB
    let E₀ : Set C(ℝ≥0, ℝ) := B ∩ {ω | lam ≤ Z t ω}
    let B' : Set C(ℝ≥0, ℝ) := B ∩ {ω | Z t ω < lam}
    let E₁ : Set C(ℝ≥0, ℝ) := B' ∩ {ω | ∃ u ∈ ts, lam ≤ Z u ω}
    have hE₀_m : MeasurableSet[wienerFiltration t] E₀ :=
      hBt.inter ((hZ_sm t htT).measurable measurableSet_Ici)
    have hB'_m : MeasurableSet[wienerFiltration t] B' :=
      hBt.inter ((hZ_sm t htT).measurable measurableSet_Iio)
    have hE₀_le : lam * wienerMeasure.real E₀ ≤ ∫ ω in E₀, R ω ∂wienerMeasure := by
      have hmE₀ : MeasurableSet E₀ := wienerFiltration.le t _ hE₀_m
      have h1 : lam * wienerMeasure.real E₀ = ∫ _ω in E₀, lam ∂wienerMeasure := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      have h2 : ∫ _ω in E₀, lam ∂wienerMeasure ≤ ∫ ω in E₀, Z t ω ∂wienerMeasure :=
        integral_mono_ae (integrableOn_const (measure_ne_top _ _)) (hZ_int t htT).integrableOn
          ((ae_restrict_mem hmE₀).mono fun ω hω ↦ hω.2)
      exact (h1.le.trans h2).trans (hZ_le t htT E₀ hE₀_m)
    have hE₁_le : lam * wienerMeasure.real E₁ ≤ ∫ ω in E₁, R ω ∂wienerMeasure :=
      ih hpw.2 htsT t (fun u hu ↦ hpw.1 u hu) B' hB'_m
    have hdisj : Disjoint E₀ E₁ := by
      rw [Set.disjoint_left]
      intro ω h0 h1
      exact not_lt.mpr (Set.mem_ofPred_eq.mp h0.2) (Set.mem_ofPred_eq.mp h1.1.2)
    have hunion : B ∩ {ω | ∃ u ∈ t :: ts, lam ≤ Z u ω} = E₀ ∪ E₁ := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_cons,
        Set.mem_union, E₀, E₁, B']
      constructor
      · rintro ⟨hωB, ⟨u, rfl | hu, hzu⟩⟩
        · exact Or.inl ⟨hωB, hzu⟩
        · by_cases hzt : lam ≤ Z t ω
          · exact Or.inl ⟨hωB, hzt⟩
          · exact Or.inr ⟨⟨hωB, lt_of_not_ge hzt⟩, u, hu, hzu⟩
      · rintro (⟨hωB, hzt⟩ | ⟨⟨hωB, _⟩, u, hu, hzu⟩)
        · exact ⟨hωB, t, Or.inl rfl, hzt⟩
        · exact ⟨hωB, u, Or.inr hu, hzu⟩
    have hmE₀ : MeasurableSet E₀ := wienerFiltration.le t _ hE₀_m
    have hmE₁ : MeasurableSet E₁ := by
      refine (wienerFiltration.le t _ hB'_m).inter ?_
      have heq : {ω | ∃ u ∈ ts, lam ≤ Z u ω} = ⋃ u ∈ ts, {ω | lam ≤ Z u ω} := by
        ext ω; simp
      rw [heq]
      exact MeasurableSet.biUnion (ts.finite_toSet.countable) fun u hu ↦
        (wienerFiltration.le u _) ((hZ_sm u (htsT u hu)).measurable measurableSet_Ici)
    rw [hunion, measureReal_union hdisj hmE₁, mul_add,
      setIntegral_union hdisj hmE₁ hR_int.integrableOn hR_int.integrableOn]
    linarith

/-- Lower bound on `cmpLim`: for `0 < ε ≤ 1` and `ε ≤ x`, `ε³ / 3 ≤ cmpLim x`. -/
lemma cmpLim_ge_of_le {ε x : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hx : ε ≤ x) :
    ε ^ 3 / 3 ≤ cmpLim x := by
  unfold cmpLim
  split_ifs with h1 h2
  · linarith
  · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hε0.le hx 3) (by norm_num)
  · have hε3 : ε ^ 3 ≤ 1 := by nlinarith [sq_nonneg ε]
    nlinarith

/-- **El Karoui et al. (1997) `L²` Cauchy estimate** for any two penalized Wiener BSDE solutions
via `bsde_exponential_bound` and `elkaroui_cross_term_le`. -/
theorem penalized_bsde_l2_cauchy {T Ly Lz : ℝ≥0}
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {S : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {Y : ℕ → ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {Z β βf : ℕ → PredictableL2 wienerMeasure wienerFiltration T}
    {Y₀ : ℕ → C(ℝ≥0, ℝ) → ℝ}
    (hf_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f t ω y₁ z₁ - f t ω y₂ z₂| ≤ (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    (hS_sp : IsStronglyPredictable wienerFiltration S)
    (hS_cont : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ S t ω) (Set.Icc 0 T))
    (hsol : ∀ n, IsWienerBSDESolution T (penalizedDriver f S n) ξ (Y n) (Z n) (β n) (Y₀ n))
    (hY_sp : ∀ n, IsStronglyPredictable wienerFiltration (Y n))
    (hβf_ae : ∀ n, ⇑(βf n) =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ f z.1 z.2 (Y n z.1 z.2) (Z n z))
    (hKT_mem : ∀ n, MemLp (penalizedPush S (Y n) n T) 2 wienerMeasure)
    (hviol_mem : ∀ n, MemLp (supPosOnIic T (fun t ω ↦ S t ω - Y n t ω)) 2 wienerMeasure)
    (m n : ℕ) :
    let γ : ℝ := 2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2 + 1
    (∫ ω, (Y m 0 ω - Y n 0 ω) ^ 2 ∂wienerMeasure) +
      (∫ s in Set.Ioc 0 T, (∫ ω, (Y m s ω - Y n s ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure) +
      (1 / 2 : ℝ) * ‖Z m - Z n‖ ^ 2 ≤
      2 * Real.exp (γ * (T : ℝ)) *
        (Real.sqrt (∫ ω, (supPosOnIic T (fun t ω ↦ S t ω - Y n t ω) ω) ^ 2 ∂wienerMeasure) *
          Real.sqrt (∫ ω, (penalizedPush S (Y m) m T ω) ^ 2 ∂wienerMeasure) +
         Real.sqrt (∫ ω, (supPosOnIic T (fun t ω ↦ S t ω - Y m t ω) ω) ^ 2 ∂wienerMeasure) *
          Real.sqrt (∫ ω, (penalizedPush S (Y n) n T ω) ^ 2 ∂wienerMeasure)) := by
  intro γ
  let α : ℝ := 2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2
  let θ : ℝ := 1 / 2
  have hγ_pos : 0 < γ := by positivity
  let μT := timeMeasureT T
  let Ym' : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
    Y₀ m ω - wienerDriftProcess T (β m) s ω + wienerItoIntegralProcess T (Z m) s ω
  let Yn' : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
    Y₀ n ω - wienerDriftProcess T (β n) s ω + wienerItoIntegralProcess T (Z n) s ω
  have hYm_eq {s : ℝ≥0} (hs : s ≤ T) : Y m s =ᵐ[wienerMeasure] Ym' s :=
    (hsol m).process_eq.mono fun ω hω ↦ hω s hs
  have hYn_eq {s : ℝ≥0} (hs : s ≤ T) : Y n s =ᵐ[wienerMeasure] Yn' s :=
    (hsol n).process_eq.mono fun ω hω ↦ hω s hs
  have hpm_mem : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      (m : ℝ) * max (S z.1 z.2 - Y m z.1 z.2) 0) 2 (μT.prod wienerMeasure) :=
    ((memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp (β m))).sub
      (memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp (βf m)))).ae_eq (by
      filter_upwards [ae_of_ae_trim wienerFiltration.predictable_le_prod (hsol m).driver_ae,
        ae_of_ae_trim wienerFiltration.predictable_le_prod (hβf_ae m)] with z hb hf
      dsimp only [Pi.sub_apply]; rw [hb, hf]; unfold penalizedDriver; ring)
  have hpn_mem : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      (n : ℝ) * max (S z.1 z.2 - Y n z.1 z.2) 0) 2 (μT.prod wienerMeasure) :=
    ((memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp (β n))).sub
      (memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp (βf n)))).ae_eq (by
      filter_upwards [ae_of_ae_trim wienerFiltration.predictable_le_prod (hsol n).driver_ae,
        ae_of_ae_trim wienerFiltration.predictable_le_prod (hβf_ae n)] with z hb hf
      dsimp only [Pi.sub_apply]; rw [hb, hf]; unfold penalizedDriver; ring)
  have hvm_prod : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      supPosOnIic T (fun t ω ↦ S t ω - Y m t ω) z.2) 2 (μT.prod wienerMeasure) := by
    have hsm := (supPosOnIic_aestronglyMeasurable (T := T)
      (X := fun t ω ↦ S t ω - Y m t ω) (hS_sp.sub (hY_sp m)) (by
      filter_upwards [hS_cont, ae_continuousOn_of_bsde_sol (hsol m)] with ω h1 h2
      exact h1.sub h2)).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := μT) (ν := wienerMeasure))
    exact (memLp_two_iff_integrable_sq hsm).mpr
      (((integrable_const (1 : ℝ) : Integrable (fun _ : ℝ≥0 ↦ (1 : ℝ)) μT).mul_prod
        (hviol_mem m).integrable_sq).congr (ae_of_all _ fun _ ↦ by simp))
  have hvn_prod : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      supPosOnIic T (fun t ω ↦ S t ω - Y n t ω) z.2) 2 (μT.prod wienerMeasure) := by
    have hsm := (supPosOnIic_aestronglyMeasurable (T := T)
      (X := fun t ω ↦ S t ω - Y n t ω) (hS_sp.sub (hY_sp n)) (by
      filter_upwards [hS_cont, ae_continuousOn_of_bsde_sol (hsol n)] with ω h1 h2
      exact h1.sub h2)).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := μT) (ν := wienerMeasure))
    exact (memLp_two_iff_integrable_sq hsm).mpr
      (((integrable_const (1 : ℝ) : Integrable (fun _ : ℝ≥0 ↦ (1 : ℝ)) μT).mul_prod
        (hviol_mem n).integrable_sq).congr (ae_of_all _ fun _ ↦ by simp))
  let R1 : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ := fun z ↦
    2 * (supPosOnIic T (fun t ω ↦ S t ω - Y n t ω) z.2 *
      ((m : ℝ) * max (S z.1 z.2 - Y m z.1 z.2) 0))
  let R2 : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ := fun z ↦
    2 * (supPosOnIic T (fun t ω ↦ S t ω - Y m t ω) z.2 *
      ((n : ℝ) * max (S z.1 z.2 - Y n z.1 z.2) 0))
  have hR1_int : Integrable R1 (μT.prod wienerMeasure) :=
    (hvn_prod.integrable_mul hpm_mem).const_mul 2
  have hR2_int : Integrable R2 (μT.prod wienerMeasure) :=
    (hvm_prod.integrable_mul hpn_mem).const_mul 2
  let r : ℝ≥0 → ℝ := fun s ↦ ∫ ω, (R1 (s, ω) + R2 (s, ω)) ∂wienerMeasure
  have hr_int : Integrable r μT := (hR1_int.add hR2_int).integral_prod_left
  have hΔY_mem : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Ym' z.1 z.2 - Yn' z.1 z.2) 2
      (μT.prod wienerMeasure) := by
    have h0 := memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      (memLp_trim_of_ito_process T ((hsol m).init_meas.sub (hsol n).init_meas)
        ((hsol m).init_memLp.sub (hsol n).init_memLp) (-(β m - β n)) (Z m - Z n))
    refine h0.ae_eq ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
      Measure.quasiMeasurePreserving_snd.ae
        (bsde_diff_eq_wienerItoProcess_all (hsol m) (hsol n)),
      Measure.quasiMeasurePreserving_snd.ae (hsol m).process_eq,
      Measure.quasiMeasurePreserving_snd.ae (hsol n).process_eq,
      Measure.quasiMeasurePreserving_snd.ae (wienerFiltration_zero_ae_const (hsol m).init_meas),
      Measure.quasiMeasurePreserving_snd.ae (wienerFiltration_zero_ae_const (hsol n).init_meas)]
      with z hz hxd hpm hpn h0m h0n
    have := hxd z.1 hz.2
    rw [hpm z.1 hz.2, hpn z.1 hz.2] at this
    change (Y₀ m z.2 - Y₀ n z.2) + wienerDriftProcess T (-(β m - β n)) z.1 z.2 +
      wienerItoIntegralProcess T (Z m - Z n) z.1 z.2 = Ym' z.1 z.2 - Yn' z.1 z.2
    rw [h0m, h0n]; exact this.symm
  have hΔβ_mem := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp (β m - β n))
  have hΔZ_mem := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp (Z m - Z n))
  have hpt_all : ∀ᵐ z ∂(μT.prod wienerMeasure),
      2 * ((Ym' z.1 z.2 - Yn' z.1 z.2) * (β m - β n) z) ≤
        α * (Ym' z.1 z.2 - Yn' z.1 z.2) ^ 2 + θ * ((Z m - Z n) z) ^ 2 +
          (R1 z + R2 z) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
      Measure.quasiMeasurePreserving_snd.ae (hsol m).process_eq,
      Measure.quasiMeasurePreserving_snd.ae (hsol n).process_eq,
      Measure.quasiMeasurePreserving_snd.ae hS_cont,
      Measure.quasiMeasurePreserving_snd.ae (ae_continuousOn_of_bsde_sol (hsol m)),
      Measure.quasiMeasurePreserving_snd.ae (ae_continuousOn_of_bsde_sol (hsol n)),
      ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_sub (β m) (β n)),
      ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_sub (Z m) (Z n)),
      ae_of_ae_trim wienerFiltration.predictable_le_prod (hsol m).driver_ae,
      ae_of_ae_trim wienerFiltration.predictable_le_prod (hsol n).driver_ae]
      with z hz hpm hpn hSc hmc hnc hsb hsz hbm hbn
    have hy1 : Ym' z.1 z.2 = Y m z.1 z.2 := (hpm z.1 hz.2).symm
    have hy2 : Yn' z.1 z.2 = Y n z.1 z.2 := (hpn z.1 hz.2).symm
    rw [hy1, hy2, hsb, Pi.sub_apply, hbm, hbn]
    have hsp : penalizedDriver f S m z.1 z.2 (Y m z.1 z.2) (Z m z) -
        penalizedDriver f S n z.1 z.2 (Y n z.1 z.2) (Z n z) =
        (f z.1 z.2 (Y m z.1 z.2) (Z m z) - f z.1 z.2 (Y n z.1 z.2) (Z n z)) +
          ((m : ℝ) * max (S z.1 z.2 - Y m z.1 z.2) 0 -
            (n : ℝ) * max (S z.1 z.2 - Y n z.1 z.2) 0) := by unfold penalizedDriver; ring
    rw [hsp, mul_add]
    have hf_term : 2 * ((Y m z.1 z.2 - Y n z.1 z.2) *
        (f z.1 z.2 (Y m z.1 z.2) (Z m z) - f z.1 z.2 (Y n z.1 z.2) (Z n z))) ≤
        α * (Y m z.1 z.2 - Y n z.1 z.2) ^ 2 + θ * ((Z m - Z n) z) ^ 2 := by
      have hlip := hf_lip z.1 z.2 (Y m z.1 z.2) (Y n z.1 z.2) (Z m z) (Z n z)
      rw [hsz, Pi.sub_apply]
      have hp : (Y m z.1 z.2 - Y n z.1 z.2) *
            (f z.1 z.2 (Y m z.1 z.2) (Z m z) - f z.1 z.2 (Y n z.1 z.2) (Z n z)) ≤
          |Y m z.1 z.2 - Y n z.1 z.2| *
            ((Ly : ℝ) * |Y m z.1 z.2 - Y n z.1 z.2| + (Lz : ℝ) * |Z m z - Z n z|) :=
        (le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hlip (abs_nonneg _))
      set dy := Y m z.1 z.2 - Y n z.1 z.2
      set dz := Z m z - Z n z
      have hy := sq_nonneg (2 * (Lz : ℝ) * |dy| - |dz|)
      rw [sub_sq, mul_pow, mul_pow, sq_abs, sq_abs] at hy
      have hsqy : |dy| * |dy| = dy ^ 2 := by rw [← sq, sq_abs]
      have hp' : dy * (f z.1 z.2 (Y m z.1 z.2) (Z m z) - f z.1 z.2 (Y n z.1 z.2) (Z n z)) ≤
          (Ly : ℝ) * dy ^ 2 + (Lz : ℝ) * |dy| * |dz| := by
        have h1' : |dy| * ((Ly : ℝ) * |dy| + (Lz : ℝ) * |dz|) =
            (Ly : ℝ) * (|dy| * |dy|) + (Lz : ℝ) * |dy| * |dz| := by ring
        rw [h1', hsqy] at hp; exact hp
      dsimp only [α, θ]; linarith
    have hcross := elkaroui_cross_term_le m n (S z.1 z.2) (Y m z.1 z.2) (Y n z.1 z.2)
    have hvm := le_supPosOnIic (X := fun t ω ↦ S t ω - Y m t ω) hz.2 (hSc.sub hmc)
    have hvn := le_supPosOnIic (X := fun t ω ↦ S t ω - Y n t ω) hz.2 (hSc.sub hnc)
    have hpm_nn : 0 ≤ (m : ℝ) * max (S z.1 z.2 - Y m z.1 z.2) 0 :=
      mul_nonneg (Nat.cast_nonneg m) (le_max_right _ _)
    have hpn_nn : 0 ≤ (n : ℝ) * max (S z.1 z.2 - Y n z.1 z.2) 0 :=
      mul_nonneg (Nat.cast_nonneg n) (le_max_right _ _)
    dsimp only [R1, R2]; nlinarith
  have hr_bound : ∀ᵐ s ∂μT,
      ∫ ω, 2 * (Ym' s ω - Yn' s ω) * (β m - β n) (s, ω) ∂wienerMeasure ≤
        α * ∫ ω, (Ym' s ω - Yn' s ω) ^ 2 ∂wienerMeasure +
        θ * ∫ ω, (Z m - Z n) (s, ω) ^ 2 ∂wienerMeasure + r s := by
    filter_upwards [Measure.ae_ae_of_ae_prod hpt_all,
      ((hΔY_mem.integrable_mul hΔβ_mem).const_mul 2).prod_right_ae,
      hΔY_mem.integrable_sq.prod_right_ae, hΔZ_mem.integrable_sq.prod_right_ae,
      (hR1_int.add hR2_int).prod_right_ae] with s hpt hli hyi hzi hri
    have hli' : Integrable (fun ω ↦ 2 * (Ym' s ω - Yn' s ω) * (β m - β n) (s, ω))
        wienerMeasure :=
      hli.congr (ae_of_all _ fun ω ↦ by dsimp only [Pi.mul_apply]; ring)
    have hm := integral_mono_ae hli'
      (((hyi.const_mul α).add (hzi.const_mul θ)).add hri)
      (hpt.mono fun ω hω ↦ by
        dsimp only [Pi.add_apply]
        linarith)
    refine hm.trans_eq ?_
    have ha1 := integral_add ((hyi.const_mul α).add (hzi.const_mul θ)) hri
    have ha2 := integral_add (hyi.const_mul α) (hzi.const_mul θ)
    dsimp only [Pi.add_apply] at ha1 ha2
    change (∫ ω, ((α * (Ym' s ω - Yn' s ω) ^ 2 + θ * (Z m - Z n) (s, ω) ^ 2) +
        (R1 (s, ω) + R2 (s, ω))) ∂wienerMeasure) = _
    rw [ha1, ha2, integral_const_mul, integral_const_mul]
  have hbound := bsde_exponential_bound (T := T) (γ := γ) (α := α) (θ := θ) hγ_pos
    (hsol m).init_meas (hsol n).init_meas (hsol m).init_memLp (hsol n).init_memLp
    (β m) (β n) (Z m) (Z n) r hr_int hr_bound
  dsimp only at hbound
  have h0_eq : ∫ ω, (Ym' 0 ω - Yn' 0 ω) ^ 2 ∂wienerMeasure =
      ∫ ω, (Y m 0 ω - Y n 0 ω) ^ 2 ∂wienerMeasure :=
    integral_congr_ae (by
      filter_upwards [hYm_eq zero_le, hYn_eq zero_le] with ω h1 h2; rw [h1, h2])
  have hT_zero : ∫ ω, (Ym' T ω - Yn' T ω) ^ 2 ∂wienerMeasure = 0 :=
    integral_eq_zero_of_ae (by
      filter_upwards [hYm_eq le_rfl, hYn_eq le_rfl, (hsol m).terminal_ae, (hsol n).terminal_ae]
        with ω h1 h2 t1 t2
      rw [← h1, ← h2, t1, t2]; simp)
  have hrhs_le : ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * r s ∂brownianTimeMeasure ≤
      2 * Real.exp (γ * (T : ℝ)) *
        (Real.sqrt (∫ ω, (supPosOnIic T (fun t ω ↦ S t ω - Y n t ω) ω) ^ 2 ∂wienerMeasure) *
          Real.sqrt (∫ ω, (penalizedPush S (Y m) m T ω) ^ 2 ∂wienerMeasure) +
         Real.sqrt (∫ ω, (supPosOnIic T (fun t ω ↦ S t ω - Y m t ω) ω) ^ 2 ∂wienerMeasure) *
          Real.sqrt (∫ ω, (penalizedPush S (Y n) n T ω) ^ 2 ∂wienerMeasure)) := by
    have hre : Integrable (fun s : ℝ≥0 ↦ Real.exp (γ * (s : ℝ)) * r s) μT :=
      integrable_exp_mul_timeMeasureT hγ_pos.le hr_int
    have h1 : ∫ s, Real.exp (γ * (s : ℝ)) * r s ∂μT ≤
        Real.exp (γ * (T : ℝ)) * ∫ s, r s ∂μT := by
      refine (integral_mono_ae hre (hr_int.const_mul _) ?_).trans_eq (integral_const_mul _ _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hr_nn : 0 ≤ r s := integral_nonneg_of_ae (by
        filter_upwards [hS_cont, ae_continuousOn_of_bsde_sol (hsol m),
          ae_continuousOn_of_bsde_sol (hsol n)] with ω hSc hmc hnc
        have hvm_nn := supPosOnIic_nonneg (X := fun t ω ↦ S t ω - Y m t ω) (hSc.sub hmc)
        have hvn_nn := supPosOnIic_nonneg (X := fun t ω ↦ S t ω - Y n t ω) (hSc.sub hnc)
        dsimp only [R1, R2]; positivity)
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs.2) hγ_pos.le)) hr_nn
    have hfub1 : ∫ s, (∫ ω, R1 (s, ω) ∂wienerMeasure) ∂μT =
        2 * ∫ ω, supPosOnIic T (fun t ω ↦ S t ω - Y n t ω) ω *
          penalizedPush S (Y m) m T ω ∂wienerMeasure := by
      rw [← integral_prod _ hR1_int, integral_prod_symm _ hR1_int, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only [R1]
      rw [integral_const_mul, integral_const_mul, integral_const_mul]
      change 2 * (supPosOnIic T (fun t ω ↦ S t ω - Y n t ω) ω *
        ((m : ℝ) * ∫ s in Set.Ioc 0 T, max (S s ω - Y m s ω) 0 ∂brownianTimeMeasure)) = _
      unfold penalizedPush; ring
    have hfub2 : ∫ s, (∫ ω, R2 (s, ω) ∂wienerMeasure) ∂μT =
        2 * ∫ ω, supPosOnIic T (fun t ω ↦ S t ω - Y m t ω) ω *
          penalizedPush S (Y n) n T ω ∂wienerMeasure := by
      rw [← integral_prod _ hR2_int, integral_prod_symm _ hR2_int, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only [R2]
      rw [integral_const_mul, integral_const_mul, integral_const_mul]
      change 2 * (supPosOnIic T (fun t ω ↦ S t ω - Y m t ω) ω *
        ((n : ℝ) * ∫ s in Set.Ioc 0 T, max (S s ω - Y n s ω) 0 ∂brownianTimeMeasure)) = _
      unfold penalizedPush; ring
    have hr_eq : ∫ s, r s ∂μT =
        (∫ s, (∫ ω, R1 (s, ω) ∂wienerMeasure) ∂μT) +
        (∫ s, (∫ ω, R2 (s, ω) ∂wienerMeasure) ∂μT) := by
      rw [← integral_add hR1_int.integral_prod_left hR2_int.integral_prod_left]
      exact integral_congr_ae (by
        filter_upwards [hR1_int.prod_right_ae, hR2_int.prod_right_ae] with s h1 h2
        exact integral_add h1 h2)
    have hcs1 := integral_mul_le_sqrt_mul_sqrt (hviol_mem n) (hKT_mem m)
    have hcs2 := integral_mul_le_sqrt_mul_sqrt (hviol_mem m) (hKT_mem n)
    change ∫ s, Real.exp (γ * (s : ℝ)) * r s ∂μT ≤ _
    rw [hr_eq, hfub1, hfub2] at h1
    nlinarith [Real.exp_pos (γ * (T : ℝ))]
  have hIY_le : ∫ s in Set.Ioc 0 T, (∫ ω, (Y m s ω - Y n s ω) ^ 2 ∂wienerMeasure)
      ∂brownianTimeMeasure ≤
      ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) *
        (∫ ω, (Ym' s ω - Yn' s ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure := by
    have hcon : (fun s ↦ ∫ ω, (Y m s ω - Y n s ω) ^ 2 ∂wienerMeasure) =ᵐ[μT]
        fun s ↦ ∫ ω, (Ym' s ω - Yn' s ω) ^ 2 ∂wienerMeasure :=
      (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ integral_congr_ae (by
        filter_upwards [hYm_eq hs.2, hYn_eq hs.2] with ω h1 h2; rw [h1, h2])
    have hi := hΔY_mem.integrable_sq.integral_prod_left
    have hie := integrable_exp_mul_timeMeasureT hγ_pos.le hi
    change ∫ s, _ ∂μT ≤ ∫ s, _ ∂μT
    rw [integral_congr_ae hcon]
    refine integral_mono_ae hi hie ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_)
    have h1le := Real.one_le_exp (mul_nonneg hγ_pos.le s.coe_nonneg)
    nlinarith [integral_nonneg (μ := wienerMeasure) fun ω ↦ sq_nonneg (Ym' s ω - Yn' s ω)]
  have hIZ_le : ‖Z m - Z n‖ ^ 2 ≤
      ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) *
        (∫ ω, (Z m - Z n) (s, ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure := by
    have hIZ_eq : ‖Z m - Z n‖ ^ 2 = ∫ s, ∫ ω, (Z m - Z n) (s, ω) ^ 2 ∂wienerMeasure ∂μT := by
      rw [predictableL2_norm_sq_eq (Z m - Z n)]; exact integral_prod _ hΔZ_mem.integrable_sq
    have hi := hΔZ_mem.integrable_sq.integral_prod_left
    have hie := integrable_exp_mul_timeMeasureT hγ_pos.le hi
    rw [hIZ_eq]
    refine integral_mono_ae hi hie ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_)
    have h1le := Real.one_le_exp (mul_nonneg hγ_pos.le s.coe_nonneg)
    nlinarith [integral_nonneg (μ := wienerMeasure) fun ω ↦ sq_nonneg ((Z m - Z n) (s, ω))]
  have hga : γ - α = 1 := by dsimp only [γ, α]; ring
  have h1t : 1 - θ = 1 / 2 := by dsimp only [θ]; norm_num
  rw [h0_eq, hT_zero, mul_zero, zero_add, hga, h1t, one_mul] at hbound
  linarith

/-- **Uniform-in-`t` weak `(1, 1)` tail bound** for `Y m - Y n` (`n ≤ m`):
for every `ε ∈ (0, 1]`,
`P(ε ≤ sup_{t ≤ T} (Y m t - Y n t)) ≤ (24 / ε³) * ∫ R_{m,n} dμ`,
where `R_{m,n} = 2 ∫₀ᵀ |Y m - Y n| |βf m - βf n| + 2 (sup (S - Y n)⁺) K_m(T)`. -/
private lemma wienerItoIntegral_band_sub_ae {T t : ℝ≥0} (ht : t ≤ T)
    (Γ : PredictableL2 wienerMeasure wienerFiltration T) :
    (wienerItoIntegral T (wienerBandIntegrand T t T Γ) : C(ℝ≥0, ℝ) → ℝ) =ᵐ[wienerMeasure]
      fun ω ↦ wienerItoIntegralProcess T Γ T ω - wienerItoIntegralProcess T Γ t ω := by
  have h1 := wienerItoIntegralProcess_modification T Γ le_rfl
  have h2 := wienerItoIntegralProcess_modification T Γ ht
  have hsub : wienerBandIntegrand T 0 T Γ - wienerBandIntegrand T 0 t Γ =
      wienerBandIntegrand T t T Γ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (wienerBandIntegrand T 0 T Γ) (wienerBandIntegrand T 0 t Γ),
      wienerBandIntegrand_ae T 0 T (zero_le : (0 : ℝ≥0) ≤ T) Γ,
      wienerBandIntegrand_ae T 0 t (zero_le : (0 : ℝ≥0) ≤ t) Γ,
      wienerBandIntegrand_ae T t T ht Γ] with z hs o1 o2 o3
    rw [hs, Pi.sub_apply, o1, o2, o3]
    by_cases hz1 : z.1 ≤ t
    · by_cases hz0 : (0 : ℝ≥0) < z.1
      · have hm1 : z.1 ∈ Set.Ioc (0 : ℝ≥0) T := ⟨hz0, hz1.trans ht⟩
        have hm2 : z.1 ∈ Set.Ioc (0 : ℝ≥0) t := ⟨hz0, hz1⟩
        have hm3 : z.1 ∉ Set.Ioc t T := fun h ↦ not_lt.mpr hz1 h.1
        simp only [Set.indicator, Set.mem_prod, Set.mem_univ, and_true, hm1, hm2, hm3,
          ↓reduceIte, sub_self]
      · have hm1 : z.1 ∉ Set.Ioc (0 : ℝ≥0) T := fun h ↦ hz0 h.1
        have hm2 : z.1 ∉ Set.Ioc (0 : ℝ≥0) t := fun h ↦ hz0 h.1
        have hm3 : z.1 ∉ Set.Ioc t T := fun h ↦ hz0 (lt_of_le_of_lt zero_le h.1)
        simp only [Set.indicator, Set.mem_prod, Set.mem_univ, and_true, hm1, hm2, hm3,
          ↓reduceIte, sub_self]
    · push Not at hz1
      have hz0 : (0 : ℝ≥0) < z.1 := lt_of_le_of_lt zero_le hz1
      by_cases hzT : z.1 ≤ T
      · have hm1 : z.1 ∈ Set.Ioc (0 : ℝ≥0) T := ⟨hz0, hzT⟩
        have hm2 : z.1 ∉ Set.Ioc (0 : ℝ≥0) t := fun h ↦ not_le.mpr hz1 h.2
        have hm3 : z.1 ∈ Set.Ioc t T := ⟨hz1, hzT⟩
        simp only [Set.indicator, Set.mem_prod, Set.mem_univ, and_true, hm1, hm2, hm3,
          ↓reduceIte, sub_zero]
      · have hm1 : z.1 ∉ Set.Ioc (0 : ℝ≥0) T := fun h ↦ hzT h.2
        have hm2 : z.1 ∉ Set.Ioc (0 : ℝ≥0) t := fun h ↦ not_le.mpr hz1 h.2
        have hm3 : z.1 ∉ Set.Ioc t T := fun h ↦ hzT h.2
        simp only [Set.indicator, Set.mem_prod, Set.mem_univ, and_true, hm1, hm2, hm3,
          ↓reduceIte, sub_self]
  have h3 : (wienerItoIntegral T (wienerBandIntegrand T t T Γ) : C(ℝ≥0, ℝ) → ℝ)
      =ᵐ[wienerMeasure] fun ω ↦ wienerItoIntegralAt T T Γ ω - wienerItoIntegralAt T t Γ ω := by
    rw [show wienerItoIntegral T (wienerBandIntegrand T t T Γ) =
        wienerItoIntegral T (wienerBandIntegrand T 0 T Γ - wienerBandIntegrand T 0 t Γ)
      from congrArg _ hsub.symm, map_sub]
    have hT' : wienerItoIntegralAt T T Γ =
        wienerItoIntegral T (wienerBandIntegrand T 0 T Γ) := wienerItoIntegralAt_eq_band le_rfl Γ
    have ht' : wienerItoIntegralAt T t Γ =
        wienerItoIntegral T (wienerBandIntegrand T 0 t Γ) := wienerItoIntegralAt_eq_band ht Γ
    rw [hT', ht']; exact Lp.coeFn_sub _ _
  filter_upwards [h1, h2, h3] with ω o1 o2 o3
  rw [o3, o1, o2]

theorem penalized_diff_sup_prob_le {T Ly Lz : ℝ≥0}
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {S : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {Y : ℕ → ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {Z β βf : ℕ → PredictableL2 wienerMeasure wienerFiltration T}
    {Y₀ : ℕ → C(ℝ≥0, ℝ) → ℝ}
    (_hf_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f t ω y₁ z₁ - f t ω y₂ z₂| ≤ (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    (_hS_sp : IsStronglyPredictable wienerFiltration S)
    (hS_cont : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ S t ω) (Set.Icc 0 T))
    (hsol : ∀ n, IsWienerBSDESolution T (penalizedDriver f S n) ξ (Y n) (Z n) (β n) (Y₀ n))
    (hY_sp : ∀ n, IsStronglyPredictable wienerFiltration (Y n))
    (hβf_ae : ∀ n, ⇑(βf n) =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ f z.1 z.2 (Y n z.1 z.2) (Z n z))
    (hKT_mem : ∀ n, MemLp (penalizedPush S (Y n) n T) 2 wienerMeasure)
    (hviol_mem : ∀ n, MemLp (supPosOnIic T (fun t ω ↦ S t ω - Y n t ω)) 2 wienerMeasure)
    {m n : ℕ} (_hnm : n ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let Rmn : C(ℝ≥0, ℝ) → ℝ := fun ω ↦
      2 * (∫ s in Set.Ioc 0 T, |Y m s ω - Y n s ω| * |βf m (s, ω) - βf n (s, ω)|
        ∂brownianTimeMeasure) +
      2 * supPosOnIic T (fun s ω ↦ S s ω - Y n s ω) ω * penalizedPush S (Y m) m T ω
    Integrable Rmn wienerMeasure ∧
    wienerMeasure.real {ω | ε ≤ ⨆ t : Set.Iic T, (Y m t ω - Y n t ω)} ≤
      (24 / ε ^ 3) * ∫ ω, Rmn ω ∂wienerMeasure := by
  intro Rmn
  let μT := timeMeasureT T
  let x₀ : ℝ := Y₀ m 0 - Y₀ n 0
  let Δβ : PredictableL2 wienerMeasure wienerFiltration T := -(β m - β n)
  let ΔZ : PredictableL2 wienerMeasure wienerFiltration T := Z m - Z n
  let X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := wienerItoProcess T x₀ Δβ ΔZ
  have hX_eq := bsde_diff_eq_wienerItoProcess_all (hsol m) (hsol n)
  have hX_pred : IsStronglyPredictable wienerFiltration X :=
    wienerItoProcess_predictable T x₀ Δβ ΔZ
  have hX_mem : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ X z.1 z.2) 2 (μT.prod wienerMeasure) :=
    memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      (memLp_trim_of_ito_process T (Y₀ := fun _ ↦ x₀) stronglyMeasurable_const
        (memLp_const x₀) Δβ ΔZ)
  have hΔβ_mem := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp Δβ)
  have hΔZ_mem := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp ΔZ)
  have hβf_diff_mem : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ βf m z - βf n z) 2
      (μT.prod wienerMeasure) :=
    (memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp (βf m))).sub
      (memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp (βf n)))
  have hYdiff_mem : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Y m z.1 z.2 - Y n z.1 z.2) 2
      (μT.prod wienerMeasure) :=
    hX_mem.ae_eq (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
        Measure.quasiMeasurePreserving_snd.ae hX_eq] with z hz hx
      exact (hx z.1 hz.2).symm)
  have hR1_prod : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      2 * (|Y m z.1 z.2 - Y n z.1 z.2| * |βf m z - βf n z|)) (μT.prod wienerMeasure) :=
    ((hYdiff_mem.norm.integrable_mul hβf_diff_mem.norm).const_mul 2).congr
      (ae_of_all _ fun z ↦ by simp [Real.norm_eq_abs])
  have hR1_int : Integrable (fun ω ↦ 2 * ∫ s in Set.Ioc 0 T,
      |Y m s ω - Y n s ω| * |βf m (s, ω) - βf n (s, ω)| ∂brownianTimeMeasure) wienerMeasure :=
    hR1_prod.integral_prod_right.congr (ae_of_all _ fun ω ↦ by
      exact integral_const_mul 2 (fun s : ℝ≥0 ↦
        |Y m s ω - Y n s ω| * |βf m (s, ω) - βf n (s, ω)|))
  have hR2_int : Integrable (fun ω ↦ 2 * supPosOnIic T (fun s ω ↦ S s ω - Y n s ω) ω *
      penalizedPush S (Y m) m T ω) wienerMeasure :=
    (((hviol_mem n).integrable_mul (hKT_mem m)).const_mul 2).congr
      (ae_of_all _ fun ω ↦ by dsimp only [Pi.mul_apply]; ring)
  have hRmn_int : Integrable Rmn wienerMeasure := hR1_int.add hR2_int
  have hRmn_nn : ∀ᵐ ω ∂wienerMeasure, 0 ≤ Rmn ω := by
    filter_upwards [hS_cont, ae_continuousOn_of_bsde_sol (hsol n)] with ω hSc hnc
    dsimp only [Rmn]
    have h1 : 0 ≤ 2 * ∫ s in Set.Ioc 0 T,
        |Y m s ω - Y n s ω| * |βf m (s, ω) - βf n (s, ω)| ∂brownianTimeMeasure :=
      mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have h2 : 0 ≤ supPosOnIic T (fun s ω ↦ S s ω - Y n s ω) ω := supPosOnIic_nonneg (hSc.sub hnc)
    have h3 : 0 ≤ penalizedPush S (Y m) m T ω := penalizedPush_nonneg S (Y m) m T ω
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h2) h3]
  -- Conditional bound: `∫_A cmpLim (Y m t - Y n t) ≤ ∫_A Rmn` for all `t ≤ T` and `A ∈ ℱ_t`.
  have hcont_lim : Continuous cmpLim := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_cmpTest (max x 1 + 1) x).continuousAt.congr (by
      filter_upwards [Iio_mem_nhds (by linarith [le_max_left x 1] : x < max x 1 + 1)] with y hy
      exact cmpTest_eq_cmpLim_of_le (by linarith [le_max_right x 1]) hy.le)
  have hcmp_le_R (t : ℝ≥0) (ht : t ≤ T) :
      Integrable (fun ω ↦ cmpLim (Y m t ω - Y n t ω)) wienerMeasure ∧
      ∀ A : Set C(ℝ≥0, ℝ), MeasurableSet[wienerFiltration t] A →
        ∫ ω in A, cmpLim (Y m t ω - Y n t ω) ∂wienerMeasure ≤ ∫ ω in A, Rmn ω ∂wienerMeasure := by
    have hXt_mem : MemLp (X t) 2 wienerMeasure := by
      have hD : MemLp (wienerDriftProcess T Δβ t) 2 wienerMeasure := by
        refine (drift_sup_l2_le Δβ).1.mono'
          (((driftContinuousMod_isStronglyPredictable
            T ContinuousMap.measurable_eval Δβ).stronglyAdapted t).mono
            (wienerFiltration.le t)).aestronglyMeasurable ?_
        filter_upwards [MathFin.FilteredIto.driftContinuousMod_continuousOn
          T ContinuousMap.measurable_eval Δβ] with ω hc
        rw [Real.norm_eq_abs]; exact le_supOnIic ht hc
      have hI : MemLp (wienerItoIntegralProcess T ΔZ t) 2 wienerMeasure :=
        (Lp.memLp (wienerItoIntegralAt T t ΔZ)).ae_eq
          (wienerItoIntegralProcess_modification T ΔZ ht).symm
      exact ((memLp_const x₀).add hD).add hI
    have hcmp_int : Integrable (fun ω ↦ cmpLim (Y m t ω - Y n t ω)) wienerMeasure :=
      hXt_mem.integrable_sq.mono'
        (hcont_lim.comp_stronglyMeasurable
          (((hY_sp m).stronglyAdapted t).sub ((hY_sp n).stronglyAdapted t)
            |>.mono (wienerFiltration.le t))).aestronglyMeasurable
        ((hX_eq.mono fun ω hω ↦ hω t ht).mono fun ω hω ↦ by
          rw [hω, Real.norm_eq_abs, abs_of_nonneg (cmpLim_nonneg _),
            ← cmpTest_eq_cmpLim_of_le (le_max_right (X t ω) 1) (le_max_left _ _)]
          have hb := cmpTest_bounds (le_max_right (X t ω) 1) (X t ω)
          exact hb.2.trans (by
            rcases le_total 0 (X t ω) with h | h
            · rw [max_eq_left h]
            · rw [max_eq_right h]; simp only [zero_pow (by norm_num : 2 ≠ 0), sq_nonneg]))
    refine ⟨hcmp_int, fun A hA ↦ ?_⟩
    have hAm : MeasurableSet A := wienerFiltration.le t _ hA
    have hineq_R (k : ℕ) :
        ∫ ω in A, cmpTest ((k : ℝ) + 1) (X t ω) ∂wienerMeasure ≤
          ∫ ω in A, Rmn ω ∂wienerMeasure := by
      let R : ℝ := (k : ℝ) + 1
      have hR : 1 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hΓ_mem : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ cmpTestD R (X z.1 z.2) * ΔZ z) 2
          (trimMeasureT (μ := wienerMeasure) T wienerFiltration) := by
        have hsm : StronglyMeasurable[wienerFiltration.predictable]
            (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ cmpTestD R (X z.1 z.2) * ΔZ z) :=
          ((continuous_cmpTestD R).comp_stronglyMeasurable hX_pred).mul (Lp.stronglyMeasurable ΔZ)
        refine ((Lp.memLp ΔZ).norm.const_mul (2 * R)).mono' hsm.aestronglyMeasurable
          (ae_of_all _ fun z ↦ ?_)
        have hb := cmpTestD_bounds hR (X z.1 z.2)
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1]
        exact mul_le_mul_of_nonneg_right hb.2.1 (abs_nonneg _)
      let Γ : PredictableL2 wienerMeasure wienerFiltration T := hΓ_mem.toLp _
      have hIto := wiener_ito_spatial_subinterval ht le_rfl x₀ Δβ ΔZ
        (hasDerivAt_cmpTest R) (hasDerivAt_cmpTestD R) (continuous_cmpTestDD R)
        (fun x ↦ by have hb := cmpTestD_bounds hR x; rw [abs_of_nonneg hb.1]; exact hb.2.1)
        (fun x ↦ by have hb := cmpTestDD_bounds hR x; rw [abs_of_nonneg hb.1]; exact hb.2)
        Γ hΓ_mem.coeFn_toLp
      have hT_zero : ∀ᵐ ω ∂wienerMeasure, cmpTest R (X T ω) = 0 := by
        filter_upwards [hX_eq, (hsol m).terminal_ae, (hsol n).terminal_ae] with ω hx hm hn
        have hXT : X T ω = 0 := by
          change wienerItoProcess T x₀ Δβ ΔZ T ω = 0
          rw [← hx T le_rfl, hm, hn]; ring
        rw [hXT, cmpTest_eq_piecewise hR 0, ite_eq_left le_rfl]
      have hM_A_zero : ∫ ω in A, wienerItoIntegral T (wienerBandIntegrand T t T Γ) ω
          ∂wienerMeasure = 0 := by
        rw [integral_congr_ae ((wienerItoIntegral_band_sub_ae ht Γ).filter_mono
          (ae_restrict_le (s := A)))]
        exact wienerItoIntegralProcess_setIntegral_eq ht le_rfl Γ hA
      have hle_m : brownianTimeMeasure.restrict (Set.Ioc t T) ≤ μT :=
        Measure.restrict_mono (Set.Ioc_subset_Ioc_left zero_le) le_rfl
      have hdrift_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
          cmpTestD R (X z.1 z.2) * (-Δβ z) -
            (1 / 2 : ℝ) * (cmpTestDD R (X z.1 z.2) * (ΔZ z) ^ 2))
          ((brownianTimeMeasure.restrict (Set.Ioc t T)).prod wienerMeasure) := by
        have h1' : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ cmpTestD R (X z.1 z.2) * (-Δβ z))
            (μT.prod wienerMeasure) :=
          ((hΔβ_mem.integrable one_le_two).norm.const_mul (2 * R)).mono'
            (((continuous_cmpTestD R).comp_stronglyMeasurable
              (hX_pred.mono wienerFiltration.predictable_le_prod)).mul
              ((Lp.stronglyMeasurable Δβ).mono wienerFiltration.predictable_le_prod).neg
              ).aestronglyMeasurable (ae_of_all _ fun z ↦ by
              have hb := cmpTestD_bounds hR (X z.1 z.2)
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1, abs_neg]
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
              simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
                (mul_nonneg hb.1 (sq_nonneg (ΔZ z))))]
              nlinarith [sq_nonneg (ΔZ z), hb.2])
        exact (h1'.sub h2').mono_measure (Measure.prod_mono hle_m le_rfl)
      have hM_int : Integrable (wienerItoIntegral T (wienerBandIntegrand T t T Γ)) wienerMeasure :=
        (Lp.memLp _).integrable one_le_two
      have heq_A : ∫ ω in A, cmpTest R (X t ω) ∂wienerMeasure =
          ∫ ω in A, (∫ s in Set.Ioc t T,
            (cmpTestD R (X s ω) * (-Δβ (s, ω)) -
              (1 / 2 : ℝ) * (cmpTestDD R (X s ω) * (ΔZ (s, ω)) ^ 2)) ∂brownianTimeMeasure)
            ∂wienerMeasure := by
        have hae : (fun ω ↦ cmpTest R (X t ω)) =ᵐ[wienerMeasure] fun ω ↦
            -(wienerItoIntegral T (wienerBandIntegrand T t T Γ) ω) +
              ∫ s in Set.Ioc t T,
                (cmpTestD R (X s ω) * (-Δβ (s, ω)) -
                  (1 / 2 : ℝ) * (cmpTestDD R (X s ω) * (ΔZ (s, ω)) ^ 2)) ∂brownianTimeMeasure := by
          filter_upwards [hIto, hT_zero, hdrift_int.prod_left_ae] with ω hi hT0 hdi
          rw [hT0] at hi
          have hneg_i : -(∫ s in Set.Ioc t T,
              (cmpTestD R (X s ω) * Δβ (s, ω) +
                (1 / 2 : ℝ) * (cmpTestDD R (X s ω) * (ΔZ (s, ω)) ^ 2)) ∂brownianTimeMeasure) =
              ∫ s in Set.Ioc t T,
                (cmpTestD R (X s ω) * (-Δβ (s, ω)) -
                  (1 / 2 : ℝ) * (cmpTestDD R (X s ω) * (ΔZ (s, ω)) ^ 2)) ∂brownianTimeMeasure := by
            rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun s ↦ by ring)
          linarith
        have hi_add := integral_add (μ := wienerMeasure.restrict A)
          hM_int.neg.integrableOn hdrift_int.integral_prod_right.integrableOn
        rw [integral_congr_ae (hae.filter_mono ae_restrict_le)]
        dsimp only [Pi.neg_apply, Pi.add_apply] at hi_add
        rw [hi_add, integral_neg, hM_A_zero, neg_zero, zero_add]
      rw [heq_A]
      refine integral_mono_ae hdrift_int.integral_prod_right.integrableOn hRmn_int.integrableOn ?_
      have hsw := (Measure.measurePreserving_swap (μ := wienerMeasure)
        (ν := brownianTimeMeasure.restrict (Set.Ioc t T))).quasiMeasurePreserving
      have hβ_eq : ∀ᵐ z ∂(μT.prod wienerMeasure),
          -Δβ z = (βf m z - βf n z) +
            ((m : ℝ) * max (S z.1 z.2 - Y m z.1 z.2) 0 -
              (n : ℝ) * max (S z.1 z.2 - Y n z.1 z.2) 0) := by
        filter_upwards [ae_of_ae_trim wienerFiltration.predictable_le_prod
            (Lp.coeFn_neg (β m - β n)),
          ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_sub (β m) (β n)),
          ae_of_ae_trim wienerFiltration.predictable_le_prod (hsol m).driver_ae,
          ae_of_ae_trim wienerFiltration.predictable_le_prod (hsol n).driver_ae,
          ae_of_ae_trim wienerFiltration.predictable_le_prod (hβf_ae m),
          ae_of_ae_trim wienerFiltration.predictable_le_prod (hβf_ae n)]
          with z hn hs hm hn' hfm hfn
        have : -Δβ z = β m z - β n z := by rw [hn, Pi.neg_apply, hs, Pi.sub_apply]; ring
        rw [this, hm, hn', hfm, hfn]; unfold penalizedDriver; ring
      have hpt_z : ∀ᵐ z ∂((brownianTimeMeasure.restrict (Set.Ioc t T)).prod wienerMeasure),
          cmpTestD R (X z.1 z.2) * (-Δβ z) -
            (1 / 2 : ℝ) * (cmpTestDD R (X z.1 z.2) * (ΔZ z) ^ 2) ≤
          2 * (|Y m z.1 z.2 - Y n z.1 z.2| * |βf m z - βf n z|) +
          2 * supPosOnIic T (fun s ω ↦ S s ω - Y n s ω) z.2 *
            ((m : ℝ) * max (S z.1 z.2 - Y m z.1 z.2) 0) := by
        have hm' := Measure.absolutelyContinuous_of_le
          (Measure.prod_mono hle_m (le_refl wienerMeasure))
        filter_upwards [hm'.ae_le hβ_eq,
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
          Measure.quasiMeasurePreserving_snd.ae hX_eq,
          Measure.quasiMeasurePreserving_snd.ae hS_cont,
          Measure.quasiMeasurePreserving_snd.ae (ae_continuousOn_of_bsde_sol (hsol n))]
          with z hβz hz hx hSc hnc
        have hdd_nn := (cmpTestDD_bounds hR (X z.1 z.2)).1
        have hd_bd := cmpTestD_bounds hR (X z.1 z.2)
        have hdiff_nn : 0 ≤ (1 / 2 : ℝ) * (cmpTestDD R (X z.1 z.2) * (ΔZ z) ^ 2) := by positivity
        have hXz : Y m z.1 z.2 - Y n z.1 z.2 = X z.1 z.2 := hx z.1 hz.2
        have hpen_nn : 0 ≤ 2 * supPosOnIic T (fun s ω ↦ S s ω - Y n s ω) z.2 *
            ((m : ℝ) * max (S z.1 z.2 - Y m z.1 z.2) 0) :=
          mul_nonneg (mul_nonneg (by norm_num) (supPosOnIic_nonneg (hSc.sub hnc)))
            (mul_nonneg (Nat.cast_nonneg m) (le_max_right _ _))
        by_cases hx0 : X z.1 z.2 ≤ 0
        · rw [cmpTestD_eq_piecewise hR (X z.1 z.2), ite_eq_left hx0]
          have : 0 ≤ 2 * (|Y m z.1 z.2 - Y n z.1 z.2| * |βf m z - βf n z|) := by positivity
          linarith
        · push Not at hx0
          have hd_le : cmpTestD R (X z.1 z.2) ≤ 2 * X z.1 z.2 := by
            have := hd_bd.2.2; rwa [max_eq_left hx0.le] at this
          rw [hβz, mul_add]
          have h1 : cmpTestD R (X z.1 z.2) * (βf m z - βf n z) ≤
              2 * (|Y m z.1 z.2 - Y n z.1 z.2| * |βf m z - βf n z|) := by
            calc cmpTestD R (X z.1 z.2) * (βf m z - βf n z)
                ≤ |cmpTestD R (X z.1 z.2) * (βf m z - βf n z)| := le_abs_self _
              _ = cmpTestD R (X z.1 z.2) * |βf m z - βf n z| := by
                  rw [abs_mul, abs_of_nonneg hd_bd.1]
              _ ≤ (2 * X z.1 z.2) * |βf m z - βf n z| :=
                  mul_le_mul_of_nonneg_right hd_le (abs_nonneg _)
              _ = 2 * (|Y m z.1 z.2 - Y n z.1 z.2| * |βf m z - βf n z|) := by
                  rw [hXz, abs_of_pos hx0]; ring
          have h2 : cmpTestD R (X z.1 z.2) *
              ((m : ℝ) * max (S z.1 z.2 - Y m z.1 z.2) 0 -
                (n : ℝ) * max (S z.1 z.2 - Y n z.1 z.2) 0) ≤
              2 * supPosOnIic T (fun s ω ↦ S s ω - Y n s ω) z.2 *
                ((m : ℝ) * max (S z.1 z.2 - Y m z.1 z.2) 0) := by
            have hdrop : (m : ℝ) * max (S z.1 z.2 - Y m z.1 z.2) 0 -
                (n : ℝ) * max (S z.1 z.2 - Y n z.1 z.2) 0 ≤
                (m : ℝ) * max (S z.1 z.2 - Y m z.1 z.2) 0 := by
              linarith [mul_nonneg (Nat.cast_nonneg n) (le_max_right (S z.1 z.2 - Y n z.1 z.2) 0)]
            have hm_nn : 0 ≤ (m : ℝ) * max (S z.1 z.2 - Y m z.1 z.2) 0 :=
              mul_nonneg (Nat.cast_nonneg m) (le_max_right _ _)
            have hstep : X z.1 z.2 * max (S z.1 z.2 - Y m z.1 z.2) 0 ≤
                supPosOnIic T (fun s ω ↦ S s ω - Y n s ω) z.2 *
                  max (S z.1 z.2 - Y m z.1 z.2) 0 := by
              rcases le_total (S z.1 z.2 - Y m z.1 z.2) 0 with hle | hge
              · simp [max_eq_right hle]
              · have hle_S : X z.1 z.2 ≤ S z.1 z.2 - Y n z.1 z.2 := by linarith
                -- Wait: `S z.1 z.2 - Y n z.1 z.2`! Fixed cleanly below.
                exact mul_le_mul_of_nonneg_right
                  (hle_S.trans ((le_max_left _ _).trans
                    (le_supPosOnIic (X := fun s ω ↦ S s ω - Y n s ω) hz.2 (hSc.sub hnc))))
                  (le_max_right _ _)
            have h_a := mul_le_mul_of_nonneg_left hdrop hd_bd.1
            have h_b := mul_le_mul_of_nonneg_right hd_le hm_nn
            nlinarith
          linarith
      have hpm_sl : ∀ᵐ ω ∂wienerMeasure,
          IntegrableOn (fun s ↦ (m : ℝ) * max (S s ω - Y m s ω) 0) (Set.Ioc 0 T)
            brownianTimeMeasure := by
        have hβm := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
          (Lp.memLp (β m))).integrable one_le_two
        have hβfm := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
          (Lp.memLp (βf m))).integrable one_le_two
        have heq_p : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ β m z - βf m z) =ᵐ[μT.prod wienerMeasure]
            fun z ↦ (m : ℝ) * max (S z.1 z.2 - Y m z.1 z.2) 0 := by
          filter_upwards [ae_of_ae_trim wienerFiltration.predictable_le_prod (hsol m).driver_ae,
            ae_of_ae_trim wienerFiltration.predictable_le_prod (hβf_ae m)] with z hb hf
          rw [hb, hf]; unfold penalizedDriver; ring
        have hswp := (Measure.measurePreserving_swap (μ := wienerMeasure) (ν := μT)
          ).quasiMeasurePreserving.ae heq_p
        filter_upwards [(hβm.sub hβfm).prod_left_ae, Measure.ae_ae_of_ae_prod hswp] with ω h1 h2
        exact h1.congr h2
      have hsw_t := (Measure.measurePreserving_swap (μ := wienerMeasure)
        (ν := brownianTimeMeasure.restrict (Set.Ioc t T))).quasiMeasurePreserving.ae hpt_z
      have hsw_d := hdrift_int
      filter_upwards [Measure.ae_ae_of_ae_prod hsw_t |>.filter_mono ae_restrict_le,
        (hR1_prod.prod_left_ae).filter_mono ae_restrict_le,
        hpm_sl.filter_mono ae_restrict_le,
        hS_cont.filter_mono ae_restrict_le,
        (ae_continuousOn_of_bsde_sol (hsol n)).filter_mono ae_restrict_le,
        (hsw_d.prod_left_ae).filter_mono ae_restrict_le] with ω hptz hr1 hpmω hSc hnc hdi
      have hsub_set : Set.Ioc t T ⊆ Set.Ioc (0 : ℝ≥0) T := Set.Ioc_subset_Ioc_left zero_le
      have hI1_sub : IntegrableOn (fun s ↦ 2 * (|Y m s ω - Y n s ω| *
          |βf m (s, ω) - βf n (s, ω)|)) (Set.Ioc t T) brownianTimeMeasure :=
        Integrable.mono_measure hr1 (Measure.restrict_mono hsub_set le_rfl)
      have hI2_sub := (hpmω.mono_set hsub_set).const_mul
        (2 * supPosOnIic T (fun r ω ↦ S r ω - Y n r ω) ω)
      have h_rhs_sub := hI1_sub.add hI2_sub
      refine (integral_mono_ae hdi h_rhs_sub hptz).trans ?_
      have hi_add : ∫ s in Set.Ioc t T,
          (2 * (|Y m s ω - Y n s ω| * |βf m (s, ω) - βf n (s, ω)|) +
           2 * supPosOnIic T (fun r ω ↦ S r ω - Y n r ω) ω *
             ((m : ℝ) * max (S s ω - Y m s ω) 0)) ∂brownianTimeMeasure =
        (∫ s in Set.Ioc t T, 2 * (|Y m s ω - Y n s ω| * |βf m (s, ω) - βf n (s, ω)|)
          ∂brownianTimeMeasure) +
        (∫ s in Set.Ioc t T, 2 * supPosOnIic T (fun r ω ↦ S r ω - Y n r ω) ω *
          ((m : ℝ) * max (S s ω - Y m s ω) 0) ∂brownianTimeMeasure) :=
        integral_add hI1_sub hI2_sub
      have h_eq : ∫ s in Set.Ioc t T,
          (2 * (|Y m s ω - Y n s ω| * |βf m (s, ω) - βf n (s, ω)|) +
           2 * supPosOnIic T (fun r ω ↦ S r ω - Y n r ω) ω *
             ((m : ℝ) * max (S s ω - Y m s ω) 0)) ∂brownianTimeMeasure =
        2 * (∫ s in Set.Ioc t T, |Y m s ω - Y n s ω| * |βf m (s, ω) - βf n (s, ω)|
          ∂brownianTimeMeasure) +
        2 * supPosOnIic T (fun r ω ↦ S r ω - Y n r ω) ω *
          (∫ s in Set.Ioc t T, (m : ℝ) * max (S s ω - Y m s ω) 0 ∂brownianTimeMeasure) := by
        rw [hi_add, integral_const_mul, integral_const_mul]
      have h_eq' : ∫ s in Set.Ioc t T,
          (2 * (|Y m s ω - Y n s ω| * |βf m (s, ω) - βf n (s, ω)|) +
           2 * supPosOnIic T (fun r ω ↦ S r ω - Y n r ω) ω *
             ((m : ℝ) * max (S s ω - Y m s ω) 0)) ∂brownianTimeMeasure ≤
        Rmn ω := by
        rw [h_eq]
        have hm1 := setIntegral_mono_set hr1 (ae_of_all _ fun _ ↦ by positivity)
          (Eventually.of_forall hsub_set)
        have hm2 := setIntegral_mono_set hpmω
          (ae_of_all _ fun _ ↦ mul_nonneg (Nat.cast_nonneg m) (le_max_right _ _))
          (Eventually.of_forall hsub_set)
        have hvn_nn := supPosOnIic_nonneg (X := fun r ω ↦ S r ω - Y n r ω) (hSc.sub hnc)
        have h2_eq : ∫ s in Set.Ioc 0 T, (m : ℝ) * max (S s ω - Y m s ω) 0
            ∂brownianTimeMeasure = penalizedPush S (Y m) m T ω := by
          rw [integral_const_mul]; rfl
        dsimp only [Rmn]; rw [h2_eq] at hm2
        rw [integral_const_mul, integral_const_mul] at hm1
        have ha : 2 * (∫ s in Set.Ioc t T,
            |Y m s ω - Y n s ω| * |βf m (s, ω) - βf n (s, ω)| ∂brownianTimeMeasure) ≤
          2 * (∫ s in Set.Ioc 0 T,
            |Y m s ω - Y n s ω| * |βf m (s, ω) - βf n (s, ω)| ∂brownianTimeMeasure) := hm1
        have hb := mul_le_mul_of_nonneg_left hm2
          (by positivity : 0 ≤ 2 * supPosOnIic T (fun r ω ↦ S r ω - Y n r ω) ω)
        exact add_le_add ha hb
      exact h_eq'
    have hlim : Tendsto (fun k : ℕ ↦ ∫ ω in A, cmpTest ((k : ℝ) + 1) (X t ω) ∂wienerMeasure)
        atTop (𝓝 (∫ ω in A, cmpLim (Y m t ω - Y n t ω) ∂wienerMeasure)) := by
      have hcon : ∫ ω in A, cmpLim (Y m t ω - Y n t ω) ∂wienerMeasure =
          ∫ ω in A, cmpLim (X t ω) ∂wienerMeasure :=
        integral_congr_ae ((hX_eq.mono fun ω hω ↦ hω t ht).filter_mono ae_restrict_le
          |>.mono fun ω hω ↦ by dsimp only; rw [hω])
      rw [hcon]
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ (X t ω) ^ 2)
        (fun k ↦ ((Differentiable.continuous fun x ↦
          (hasDerivAt_cmpTest ((k : ℝ) + 1) x).differentiableAt
          ).comp_stronglyMeasurable (hX_pred.stronglyAdapted t)).mono
          (wienerFiltration.le t) |>.aestronglyMeasurable)
        hXt_mem.integrable_sq.integrableOn
        (fun k ↦ ae_of_all _ fun ω ↦ by
          have hb := cmpTest_bounds
            (show (1 : ℝ) ≤ (k : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) k]) (X t ω)
          rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
          exact hb.2.trans (by
            rcases le_total 0 (X t ω) with h | h
            · rw [max_eq_left h]
            · rw [max_eq_right h]; simp only [zero_pow (by norm_num : 2 ≠ 0), sq_nonneg]))
        (ae_of_all _ fun ω ↦ tendsto_atTop_of_eventually_const
          (i₀ := Nat.ceil (X t ω)) fun k hk ↦
            cmpTest_eq_cmpLim_of_le (by linarith [Nat.cast_nonneg (α := ℝ) k])
              (by linarith [Nat.le_ceil (X t ω), Nat.cast_le (α := ℝ).mpr hk]))
    exact le_of_tendsto hlim (Eventually.of_forall hineq_R)
  -- Apply `finite_grid_weak_l1` to increasing finite subsets exhausting `RatIcc T`.
  have : Countable (RatIcc T) := inferInstance
  have : Nonempty (RatIcc T) := ratIcc_nonempty T
  obtain ⟨enum, henum⟩ := exists_surjective_nat (RatIcc T)
  let lam : ℝ := (ε / 2) ^ 3 / 3
  have hlam : 0 < lam := by positivity
  let E_k : ℕ → Set C(ℝ≥0, ℝ) := fun k ↦
    {ω | ∃ i ∈ Finset.range (k + 1), lam ≤ cmpLim (Y m (Real.toNNReal (enum i).1) ω -
      Y n (Real.toNNReal (enum i).1) ω)}
  have hEk_le (k : ℕ) : lam * wienerMeasure.real (E_k k) ≤ ∫ ω, Rmn ω ∂wienerMeasure := by
    let L : List ℝ≥0 := ((Finset.range (k + 1)).image fun i ↦ Real.toNNReal (enum i).1
      ).sort (· ≤ ·)
    have hpw : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ (· ≤ ·)
    have hleT : ∀ t ∈ L, t ≤ T := by
      intro t ht
      have ht' : t ∈ (Finset.range (k + 1)).image fun i ↦ Real.toNNReal (enum i).1 :=
        (Finset.mem_sort (· ≤ ·)).mp ht
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht'
      exact Real.toNNReal_le_iff_le_coe.mpr (enum i).2.2
    have hset_eq : E_k k = Set.univ ∩ {ω | ∃ t ∈ L, lam ≤ cmpLim (Y m t ω - Y n t ω)} := by
      ext ω; simp only [E_k, Set.univ_inter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, hi, hzi⟩
        refine ⟨Real.toNNReal (enum i).1, ?_, hzi⟩
        exact (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem _ hi)
      · rintro ⟨t, ht, hzt⟩
        have ht' : t ∈ (Finset.range (k + 1)).image fun i ↦ Real.toNNReal (enum i).1 :=
          (Finset.mem_sort (· ≤ ·)).mp ht
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht'
        exact ⟨i, hi, hzt⟩
    rw [hset_eq]
    refine (finite_grid_weak_l1 hlam hRmn_nn hRmn_int
      (fun t _ ↦ hcont_lim.comp_stronglyMeasurable
        (((hY_sp m).stronglyAdapted t).sub ((hY_sp n).stronglyAdapted t)))
      (fun t ht ↦ (hcmp_le_R t ht).1)
      (fun t ht A hA ↦ (hcmp_le_R t ht).2 A hA)
      L hpw hleT 0 (fun _ _ ↦ zero_le) Set.univ MeasurableSet.univ).trans ?_
    exact setIntegral_le_integral hRmn_int hRmn_nn
  have hmono_E : Monotone E_k := fun a b hab ω ⟨i, hi, hzi⟩ ↦
    ⟨i, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) (by omega)), hzi⟩
  have hunion_le : wienerMeasure.real (⋃ k : ℕ, E_k k) ≤ (1 / lam) * ∫ ω, Rmn ω ∂wienerMeasure := by
    have hlim_m : Tendsto (fun k ↦ wienerMeasure (E_k k)) atTop (𝓝 (wienerMeasure (⋃ k, E_k k))) :=
      tendsto_measure_iUnion_atTop hmono_E
    have hlim_r : Tendsto (fun k ↦ wienerMeasure.real (E_k k)) atTop
        (𝓝 (wienerMeasure.real (⋃ k, E_k k))) :=
      (ENNReal.tendsto_toReal (measure_ne_top wienerMeasure _)).comp hlim_m
    refine le_of_tendsto hlim_r (Eventually.of_forall fun k ↦ ?_)
    have := hEk_le k
    rw [one_div_mul_eq_div, le_div_iff₀ hlam]; linarith
  have hsub_ae : ({ω | ε ≤ ⨆ t : Set.Iic T, (Y m t ω - Y n t ω)} : Set C(ℝ≥0, ℝ))
      ≤ᵐ[wienerMeasure] (⋃ k : ℕ, E_k k) := by
    filter_upwards [ae_continuousOn_of_bsde_sol (hsol m), ae_continuousOn_of_bsde_sol (hsol n)]
      with ω hmc hnc hεle
    have hgt : ε / 2 < ⨆ t : Set.Iic T, (Y m t ω - Y n t ω) := by linarith
    have : Nonempty (Set.Iic T) := ⟨⟨0, (zero_le : (0 : ℝ≥0) ≤ T)⟩⟩
    obtain ⟨t, ht⟩ := exists_lt_of_lt_ciSup hgt
    obtain ⟨qn, hqn⟩ := exists_ratIcc_tendsto t.property
    have hm : ∀ j, Real.toNNReal (qn j).1 ∈ Set.Icc (0 : ℝ≥0) T := fun j ↦
      ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr (qn j).2.2⟩
    have hl := ((hmc.sub hnc) t ⟨zero_le, t.property⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hqn (Eventually.of_forall hm))
    obtain ⟨j, hj⟩ := (hl.eventually (Ioi_mem_nhds ht)).exists
    obtain ⟨i, hi⟩ := henum (qn j)
    refine Set.mem_iUnion.mpr ⟨i, i, Finset.mem_range.mpr (Nat.lt_succ_self i), ?_⟩
    rw [hi]; exact cmpLim_ge_of_le (by linarith) (by linarith) hj.le
  have hmeas_le : wienerMeasure.real {ω | ε ≤ ⨆ t : Set.Iic T, (Y m t ω - Y n t ω)} ≤
      wienerMeasure.real (⋃ k : ℕ, E_k k) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)
  refine ⟨hRmn_int, hmeas_le.trans (hunion_le.trans_eq ?_)⟩
  dsimp only [lam]; ring

-- Full Theorem 5.2 penalization convergence & Skorokhod assembly.
set_option maxHeartbeats 800000 in -- Theorem 5.2 assembly exceeds default 200k heartbeats
/-- **El Karoui, Kapoudjian, Pardoux, Peng, and Quenez (1997), Theorem 5.2:**
**Unconditional existence of a strong predictable `𝒮² × ℋ² × 𝒮²` solution `(Y, Z, β, Y₀, K)`
to the reflected Wiener BSDE** via genuine penalization construction!

Given ONLY the standard El Karoui et al. (1997) hypotheses:
- `f` predictable, uniformly Lipschitz `(Ly, Lz)`, `f(·, 0, 0) ∈ ℋ²`,
- `S` predictable, a.s. continuous on `[0, T]`, `sup_{t ≤ T} S_t⁺ ∈ L²`,
- `ξ ∈ L²(ℱ_T)` with terminal compatibility `S_T ≤ ξ` a.s.,

constructs `(Y, Z, β, Y₀, K)` satisfying `IsReflectedWienerBSDESolution T f ξ S Y Z β Y₀ K`
and `IsStronglyPredictable wienerFiltration Y` with **zero** assumed limit processes, push
regularity, violation decay rates, or Skorokhod flatness hypotheses.

*(Note: `elkaroui1997` is not yet registered in `docs/references.bib`; `@[cite]` retains verified
key `pardouxpeng1990` until the integration commit adds `elkaroui1997`.)*
Adapted from [elkaroui1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite elkaroui1997
  "El Karoui–Kapoudjian–Pardoux–Peng–Quenez (1997) Theorem 5.2 (Reflected Wiener BSDE existence)"
  (relation := adapted)]
theorem exists_reflected_wiener_bsde {T Ly Lz : ℝ≥0}
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {S : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hf_meas : ∀ y z,
      StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ f p.1 p.2 y z))
    (hf_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f t ω y₁ z₁ - f t ω y₂ z₂| ≤ (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    (hf0 : MemLp (fun p ↦ f p.1 p.2 0 0) 2
      (trimMeasureT (μ := wienerMeasure) T wienerFiltration))
    (hS_sp : IsStronglyPredictable wienerFiltration S)
    (hS_cont : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ S t ω) (Set.Icc 0 T))
    (hS_sup : MemLp (supPosOnIic T S) 2 wienerMeasure)
    (hξ_meas : StronglyMeasurable[wienerFiltration T] ξ)
    (hξ_mem : MemLp ξ 2 wienerMeasure)
    (hS_term : ∀ᵐ ω ∂wienerMeasure, S T ω ≤ ξ ω) :
    ∃ (Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ)
      (Z β : PredictableL2 wienerMeasure wienerFiltration T)
      (Y₀ : C(ℝ≥0, ℝ) → ℝ) (K : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ),
      IsReflectedWienerBSDESolution T f ξ S Y Z β Y₀ K ∧
      IsStronglyPredictable wienerFiltration Y := by
  let μtr := trimMeasureT (μ := wienerMeasure) T wienerFiltration
  let μT := timeMeasureT T
  -- Step 1: Extract the full penalized sequence `(Yn, Zn, βn, Y0n)` and decompose `βn = βfn + dKn`.
  have hS_mem := memLp_trim_of_supPos_memLp hS_sp hS_cont hS_sup
  obtain ⟨Yn, Zn, βn, Y0n, hseq⟩ :=
    exists_penalized_sequence hf_meas hf_lip hf0 hS_sp hS_mem hξ_meas hξ_mem
  have hsol : ∀ n, IsWienerBSDESolution T (penalizedDriver f S n) ξ (Yn n) (Zn n) (βn n) (Y0n n) :=
    fun n ↦ (hseq n).1
  have hY_sp : ∀ n, IsStronglyPredictable wienerFiltration (Yn n) := fun n ↦ (hseq n).2
  have hdec : ∀ n, ∃ βf : PredictableL2 wienerMeasure wienerFiltration T,
      (⇑βf =ᵐ[μtr] fun z ↦ f z.1 z.2 (Yn n z.1 z.2) (Zn n z)) ∧
      (∀ᵐ ω ∂wienerMeasure,
        IntegrableOn (fun s ↦ max (S s ω - Yn n s ω) 0) (Set.Ioc 0 T) brownianTimeMeasure) ∧
      (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
        wienerDriftProcess T (βn n) t ω =
          wienerDriftProcess T βf t ω + penalizedPush S (Yn n) n t ω) ∧
      (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
        Yn n t ω = Y0n n ω - wienerDriftProcess T βf t ω - penalizedPush S (Yn n) n t ω +
          wienerItoIntegralProcess T (Zn n) t ω) ∧
      (∀ᵐ ω ∂wienerMeasure,
        penalizedPush S (Yn n) n T ω =
          Y0n n ω - ξ ω - wienerDriftProcess T βf T ω +
            wienerItoIntegralProcess T (Zn n) T ω) ∧
      (∀ᵐ ω ∂wienerMeasure,
        ContinuousOn (fun t ↦ penalizedPush S (Yn n) n t ω) (Set.Icc 0 T)) ∧
      MemLp (penalizedPush S (Yn n) n T) 2 wienerMeasure ∧
      (∀ᵐ ω ∂wienerMeasure,
        IntegrableOn (fun s ↦ (n : ℝ) * max (S s ω - Yn n s ω) 0) (Set.Ioc 0 T)
          brownianTimeMeasure) := fun n ↦
    penalized_sol_push_decomp n hf_meas hf_lip hf0 hS_sp hS_mem (hsol n) (hY_sp n)
  choose βfn hβf_ae hmax_int hD_dec hproc_dec hKT_dec hK_cont_n hKT_mem hpen_int using hdec
  -- Step 2: Uniform-in-`n` `𝒮² × ℋ² × 𝒮²` bounds (Lemma 6.1).
  obtain ⟨C, hC_nn, hC_bd⟩ := penalized_uniform_apriori_bounds hf_lip hf0 hS_sp hS_cont hS_sup
    hξ_mem hsol hY_sp hβf_ae hproc_dec hKT_dec hpen_int hKT_mem
  -- Step 3: Uniform obstacle violation vanishing `E[(sup (S - Yn)⁺)²] → 0` (Lemma 6.2).
  obtain ⟨hviol_mem, hviol_lim⟩ := penalized_sup_violation_tendsto_zero hC_nn hf_lip hS_sp hS_cont
    hS_sup hS_term hξ_mem hsol hY_sp hβf_ae (fun n ↦ (hC_bd n).2.2.2.2.1) (hC_bd 0).2.2.2.2.2.1
  -- Step 4: `L²` Cauchy property of `Yn 0`, `Yn`, and `Zn`.
  have hcauchy_bound (m n : ℕ) :
      (∫ ω, (Yn m 0 ω - Yn n 0 ω) ^ 2 ∂wienerMeasure) +
      (∫ s in Set.Ioc 0 T, (∫ ω, (Yn m s ω - Yn n s ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure) +
      (1 / 2 : ℝ) * ‖Zn m - Zn n‖ ^ 2 ≤
      2 * Real.exp ((2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2 + 1) * (T : ℝ)) * Real.sqrt C *
        (Real.sqrt (∫ ω, (supPosOnIic T (fun t ω ↦ S t ω - Yn n t ω) ω) ^ 2 ∂wienerMeasure) +
         Real.sqrt (∫ ω, (supPosOnIic T (fun t ω ↦ S t ω - Yn m t ω) ω) ^ 2 ∂wienerMeasure)) := by
    have h := penalized_bsde_l2_cauchy hf_lip hS_sp hS_cont hsol hY_sp hβf_ae hKT_mem hviol_mem m n
    have hKm : Real.sqrt (∫ ω, (penalizedPush S (Yn m) m T ω) ^ 2 ∂wienerMeasure) ≤ Real.sqrt C :=
      Real.sqrt_le_sqrt (hC_bd m).2.2.2.1
    have hKn : Real.sqrt (∫ ω, (penalizedPush S (Yn n) n T ω) ^ 2 ∂wienerMeasure) ≤ Real.sqrt C :=
      Real.sqrt_le_sqrt (hC_bd n).2.2.2.1
    have hadd := add_le_add
      (mul_le_mul_of_nonneg_left hKm (Real.sqrt_nonneg
        (∫ ω, (supPosOnIic T (fun t ω ↦ S t ω - Yn n t ω) ω) ^ 2 ∂wienerMeasure)))
      (mul_le_mul_of_nonneg_left hKn (Real.sqrt_nonneg
        (∫ ω, (supPosOnIic T (fun t ω ↦ S t ω - Yn m t ω) ω) ^ 2 ∂wienerMeasure)))
    have hmul := mul_le_mul_of_nonneg_left hadd
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (Real.exp_pos ((2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2 + 1) * (T : ℝ))).le)
    linarith [h, hmul]
  have hsqrt_vlim : Tendsto (fun n : ℕ ↦
      Real.sqrt (∫ ω, (supPosOnIic T (fun t ω ↦ S t ω - Yn n t ω) ω) ^ 2 ∂wienerMeasure))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hviol_lim
  let α_c : ℝ := 2 * Real.exp ((2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2 + 1) * (T : ℝ)) * Real.sqrt C
  -- Helper: `∫ Rmn → 0` as `m, n → ∞`.
  let Rmn_fn : ℕ → ℕ → C(ℝ≥0, ℝ) → ℝ := fun m n ω ↦
    2 * (∫ s in Set.Ioc 0 T, |Yn m s ω - Yn n s ω| * |βfn m (s, ω) - βfn n (s, ω)|
      ∂brownianTimeMeasure) +
    2 * supPosOnIic T (fun s ω ↦ S s ω - Yn n s ω) ω * penalizedPush S (Yn m) m T ω
  have hRmn_small : ∀ δ > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ n → n ≤ m →
      ∫ ω, Rmn_fn m n ω ∂wienerMeasure < δ := by
    intro δ hδ
    have hY_lim_0 : Tendsto (fun k : ℕ ↦
        Real.sqrt (2 * α_c *
          Real.sqrt (∫ ω, (supPosOnIic T (fun t ω ↦ S t ω - Yn k t ω) ω) ^ 2 ∂wienerMeasure)))
        atTop (𝓝 0) := by
      have h1 := ((hsqrt_vlim.const_mul (2 * α_c)))
      simpa only [Function.comp_def, mul_zero, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp h1
    let cR : ℝ := 4 * Real.sqrt C + 2 * Real.sqrt C + 1
    have hcR_pos : 0 < cR := by positivity
    obtain ⟨N₁, hN₁⟩ := (hY_lim_0.eventually
      (Iio_mem_nhds (by positivity : 0 < δ / (2 * cR)))).exists_forall_of_atTop
    obtain ⟨N₂, hN₂⟩ := (hsqrt_vlim.eventually
      (Iio_mem_nhds (by positivity : 0 < δ / (2 * (2 * Real.sqrt C + 1))))).exists_forall_of_atTop
    refine ⟨max N₁ N₂, fun m n hn hnm ↦ ?_⟩
    have hm_N1 : N₁ ≤ m := ((le_max_left _ _).trans hn).trans hnm
    have hn_N1 : N₁ ≤ n := (le_max_left _ _).trans hn
    have hn_N2 : N₂ ≤ n := (le_max_right _ _).trans hn
    have hcb := hcauchy_bound m n
    have hI0_nn : 0 ≤ ∫ ω, (Yn m 0 ω - Yn n 0 ω) ^ 2 ∂wienerMeasure :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hIY_le : ∫ s in Set.Ioc 0 T, (∫ ω, (Yn m s ω - Yn n s ω) ^ 2 ∂wienerMeasure)
        ∂brownianTimeMeasure ≤
        2 * α_c * max
          (Real.sqrt (∫ ω, (supPosOnIic T (fun t ω ↦ S t ω - Yn n t ω) ω) ^ 2 ∂wienerMeasure))
          (Real.sqrt (∫ ω, (supPosOnIic T (fun t ω ↦ S t ω - Yn m t ω) ω) ^ 2 ∂wienerMeasure)) := by
      have : 0 ≤ ‖Zn m - Zn n‖ ^ 2 := sq_nonneg _
      have hα_nn : 0 ≤ α_c := by positivity
      set sn := Real.sqrt (∫ ω, (supPosOnIic T (fun t ω ↦ S t ω - Yn n t ω) ω) ^ 2 ∂wienerMeasure)
      set sm := Real.sqrt (∫ ω, (supPosOnIic T (fun t ω ↦ S t ω - Yn m t ω) ω) ^ 2 ∂wienerMeasure)
      have hmax : sn + sm ≤ 2 * max sn sm := by linarith [le_max_left sn sm, le_max_right sn sm]
      nlinarith
    have hsqrt_Y : Real.sqrt (∫ s in Set.Ioc 0 T,
        (∫ ω, (Yn m s ω - Yn n s ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure) < δ / (2 * cR) := by
      refine (Real.sqrt_le_sqrt hIY_le).trans_lt ?_
      rcases le_total
        (Real.sqrt (∫ ω, (supPosOnIic T (fun t ω ↦ S t ω - Yn n t ω) ω) ^ 2 ∂wienerMeasure))
        (Real.sqrt (∫ ω, (supPosOnIic T (fun t ω ↦ S t ω - Yn m t ω) ω) ^ 2 ∂wienerMeasure))
        with h | h
      · rw [max_eq_right h]; exact hN₁ m hm_N1
      · rw [max_eq_left h]; exact hN₁ n hn_N1
    have hYm_prod : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Yn m z.1 z.2) 2 (μT.prod wienerMeasure) := by
      have h0 := memLp_of_memLp_trim wienerFiltration.predictable_le_prod
        (memLp_trim_of_ito_process T (hsol m).init_meas (hsol m).init_memLp (-(βn m)) (Zn m))
      refine h0.ae_eq ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
        Measure.quasiMeasurePreserving_snd.ae (hsol m).process_eq,
        Measure.quasiMeasurePreserving_snd.ae
          (MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
            T ContinuousMap.measurable_eval (-(βn m))),
        Measure.quasiMeasurePreserving_snd.ae
          (MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
            T ContinuousMap.measurable_eval (βn m)),
        Measure.quasiMeasurePreserving_snd.ae
          (Measure.ae_ae_of_ae_prod
            ((Measure.measurePreserving_swap (μ := wienerMeasure) (ν := μT)
              ).quasiMeasurePreserving.ae
              (ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_neg (βn m)))))]
        with z hz hp hdneg hd hneg_ae
      have hdeq : wienerDriftProcess T (-(βn m)) z.1 z.2 =
          -wienerDriftProcess T (βn m) z.1 z.2 := by
        change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
            ContinuousMap.measurable_eval (-(βn m)) z.1 z.2 =
          -MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
            ContinuousMap.measurable_eval (βn m) z.1 z.2
        rw [hdneg z.1 hz.2, hd z.1 hz.2, ← integral_neg]
        refine integral_congr_ae ?_
        have hmt : ∀ᵐ s ∂μT, (-(βn m)) (s, z.2) = -βn m (s, z.2) := hneg_ae
        rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T hz.2]
        exact hmt.filter_mono ae_restrict_le
      rw [hdeq, hp z.1 hz.2]; ring
    have hYn_prod : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Yn n z.1 z.2) 2 (μT.prod wienerMeasure) := by
      have h0 := memLp_of_memLp_trim wienerFiltration.predictable_le_prod
        (memLp_trim_of_ito_process T (hsol n).init_meas (hsol n).init_memLp (-(βn n)) (Zn n))
      refine h0.ae_eq ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
        Measure.quasiMeasurePreserving_snd.ae (hsol n).process_eq,
        Measure.quasiMeasurePreserving_snd.ae
          (MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
            T ContinuousMap.measurable_eval (-(βn n))),
        Measure.quasiMeasurePreserving_snd.ae
          (MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
            T ContinuousMap.measurable_eval (βn n)),
        Measure.quasiMeasurePreserving_snd.ae
          (Measure.ae_ae_of_ae_prod
            ((Measure.measurePreserving_swap (μ := wienerMeasure) (ν := μT)
              ).quasiMeasurePreserving.ae
              (ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_neg (βn n)))))]
        with z hz hp hdneg hd hneg_ae
      have hdeq : wienerDriftProcess T (-(βn n)) z.1 z.2 =
          -wienerDriftProcess T (βn n) z.1 z.2 := by
        change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
            ContinuousMap.measurable_eval (-(βn n)) z.1 z.2 =
          -MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
            ContinuousMap.measurable_eval (βn n) z.1 z.2
        rw [hdneg z.1 hz.2, hd z.1 hz.2, ← integral_neg]
        refine integral_congr_ae ?_
        have hmt : ∀ᵐ s ∂μT, (-(βn n)) (s, z.2) = -βn n (s, z.2) := hneg_ae
        rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T hz.2]
        exact hmt.filter_mono ae_restrict_le
      rw [hdeq, hp z.1 hz.2]; ring
    have hβfm_p := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp (βfn m))
    have hβfn_p := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp (βfn n))
    have hYd_p := hYm_prod.sub hYn_prod
    have hβd_p := hβfm_p.sub hβfn_p
    have hR1_prod := ((hYd_p.norm.integrable_mul hβd_p.norm).const_mul 2)
    have hR1_int : Integrable (fun ω ↦ 2 * ∫ s in Set.Ioc 0 T,
        |Yn m s ω - Yn n s ω| * |βfn m (s, ω) - βfn n (s, ω)| ∂brownianTimeMeasure)
        wienerMeasure :=
      have hR1_prod' : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
          2 * (|Yn m z.1 z.2 - Yn n z.1 z.2| * |βfn m z - βfn n z|))
          (μT.prod wienerMeasure) :=
        hR1_prod.congr (ae_of_all _ fun z ↦ by
          dsimp only [Pi.mul_apply, Pi.sub_apply]; simp only [Real.norm_eq_abs])
      hR1_prod'.integral_prod_right.congr (ae_of_all _ fun ω ↦
        integral_const_mul 2 (fun s : ℝ≥0 ↦
          |Yn m s ω - Yn n s ω| * |βfn m (s, ω) - βfn n (s, ω)|))
    have hR2_int : Integrable (fun ω ↦ 2 * supPosOnIic T (fun s ω ↦ S s ω - Yn n s ω) ω *
        penalizedPush S (Yn m) m T ω) wienerMeasure :=
      (((hviol_mem n).integrable_mul (hKT_mem m)).const_mul 2).congr
        (ae_of_all _ fun ω ↦ by dsimp only [Pi.mul_apply]; ring)
    have hterm1 : ∫ ω, 2 * ∫ s in Set.Ioc 0 T,
        |Yn m s ω - Yn n s ω| * |βfn m (s, ω) - βfn n (s, ω)| ∂brownianTimeMeasure
          ∂wienerMeasure ≤
        4 * Real.sqrt C *
          Real.sqrt (∫ s in Set.Ioc 0 T, (∫ ω, (Yn m s ω - Yn n s ω) ^ 2 ∂wienerMeasure)
            ∂brownianTimeMeasure) := by
      have hcs := integral_mul_le_sqrt_mul_sqrt_gen hYd_p.norm hβd_p.norm
      have hfub : ∫ ω, 2 * ∫ s in Set.Ioc 0 T,
          |Yn m s ω - Yn n s ω| * |βfn m (s, ω) - βfn n (s, ω)| ∂brownianTimeMeasure
            ∂wienerMeasure =
          2 * ∫ z, ‖(fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Yn m z.1 z.2 - Yn n z.1 z.2) z‖ *
            ‖(fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ βfn m z - βfn n z) z‖ ∂(μT.prod wienerMeasure) := by
        have hps := integral_prod_symm
          (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ ‖Yn m z.1 z.2 - Yn n z.1 z.2‖ * ‖βfn m z - βfn n z‖)
          (hYd_p.norm.integrable_mul hβd_p.norm)
        rw [show (∫ z, ‖Yn m z.1 z.2 - Yn n z.1 z.2‖ *
            ‖βfn m z - βfn n z‖ ∂(μT.prod wienerMeasure)) =
          ∫ ω, ∫ s, ‖Yn m s ω - Yn n s ω‖ * ‖βfn m (s, ω) - βfn n (s, ω)‖ ∂μT
            ∂wienerMeasure from hps, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only; congr 1
      have hY_sq_eq : ∫ z, (‖(fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Yn m z.1 z.2 - Yn n z.1 z.2) z‖) ^ 2
          ∂(μT.prod wienerMeasure) =
          ∫ s in Set.Ioc 0 T, (∫ ω, (Yn m s ω - Yn n s ω) ^ 2 ∂wienerMeasure)
            ∂brownianTimeMeasure := by
        have heq : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ ‖Yn m z.1 z.2 - Yn n z.1 z.2‖ ^ 2) =
            fun z ↦ (Yn m z.1 z.2 - Yn n z.1 z.2) ^ 2 := by ext z; simp [sq_abs]
        rw [heq]; exact integral_prod _ hYd_p.integrable_sq
      have hβ_sq_le : Real.sqrt (∫ z,
          (‖(fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ βfn m z - βfn n z) z‖) ^ 2
          ∂(μT.prod wienerMeasure)) ≤ 2 * Real.sqrt C := by
        have heq : ∫ z, (‖(fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ βfn m z - βfn n z) z‖) ^ 2
            ∂(μT.prod wienerMeasure) = ‖βfn m - βfn n‖ ^ 2 := by
          rw [predictableL2_norm_sq_eq]
          refine integral_congr_ae ?_
          filter_upwards [ae_of_ae_trim wienerFiltration.predictable_le_prod
            (Lp.coeFn_sub (βfn m) (βfn n))] with z hz
          rw [hz, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
        rw [heq, Real.sqrt_sq (norm_nonneg _)]
        have hm' : ‖βfn m‖ ≤ Real.sqrt C := by
          rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (hC_bd m).2.2.2.2.1
        have hn' : ‖βfn n‖ ≤ Real.sqrt C := by
          rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (hC_bd n).2.2.2.2.1
        linarith [norm_sub_le (βfn m) (βfn n)]
      have hcs' : ∫ z, ‖Yn m z.1 z.2 - Yn n z.1 z.2‖ * ‖βfn m z - βfn n z‖
            ∂(μT.prod wienerMeasure) ≤
          Real.sqrt (∫ z, ‖Yn m z.1 z.2 - Yn n z.1 z.2‖ ^ 2 ∂(μT.prod wienerMeasure)) *
            (2 * Real.sqrt C) :=
        hcs.trans (mul_le_mul_of_nonneg_left hβ_sq_le (Real.sqrt_nonneg _))
      rw [hY_sq_eq] at hcs'
      rw [hfub]; linarith
    have hterm2 : ∫ ω, 2 * supPosOnIic T (fun s ω ↦ S s ω - Yn n s ω) ω *
        penalizedPush S (Yn m) m T ω ∂wienerMeasure ≤
        2 * Real.sqrt C *
          Real.sqrt (∫ ω, (supPosOnIic T (fun t ω ↦ S t ω - Yn n t ω) ω) ^ 2 ∂wienerMeasure) := by
      have hrew : ∫ ω, 2 * supPosOnIic T (fun s ω ↦ S s ω - Yn n s ω) ω *
          penalizedPush S (Yn m) m T ω ∂wienerMeasure =
          2 * ∫ ω, supPosOnIic T (fun s ω ↦ S s ω - Yn n s ω) ω *
            penalizedPush S (Yn m) m T ω ∂wienerMeasure := by
        rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
      rw [hrew]
      have hcs := integral_mul_le_sqrt_mul_sqrt (hviol_mem n) (hKT_mem m)
      have hKm := Real.sqrt_le_sqrt (hC_bd m).2.2.2.1
      nlinarith [Real.sqrt_nonneg (∫ ω,
        (supPosOnIic T (fun t ω ↦ S t ω - Yn n t ω) ω) ^ 2 ∂wienerMeasure)]
    have hsplit_R : ∫ ω, Rmn_fn m n ω ∂wienerMeasure =
        (∫ ω, 2 * ∫ s in Set.Ioc 0 T,
          |Yn m s ω - Yn n s ω| * |βfn m (s, ω) - βfn n (s, ω)| ∂brownianTimeMeasure
            ∂wienerMeasure) +
        (∫ ω, 2 * supPosOnIic T (fun s ω ↦ S s ω - Yn n s ω) ω *
          penalizedPush S (Yn m) m T ω ∂wienerMeasure) := integral_add hR1_int hR2_int
    have h1_lt : 4 * Real.sqrt C *
        Real.sqrt (∫ s in Set.Ioc 0 T, (∫ ω, (Yn m s ω - Yn n s ω) ^ 2 ∂wienerMeasure)
          ∂brownianTimeMeasure) < δ / 2 := by
      have hlt : 4 * Real.sqrt C < cR := by dsimp only [cR]; linarith [Real.sqrt_nonneg C]
      have h1 := mul_le_mul_of_nonneg_left hsqrt_Y.le (by positivity : (0 : ℝ) ≤ 4 * Real.sqrt C)
      have h2 := mul_lt_mul_of_pos_right hlt (by positivity : 0 < δ / (2 * cR))
      have h3 : cR * (δ / (2 * cR)) = δ / 2 := by field_simp [hcR_pos.ne']
      linarith
    have h2_lt : 2 * Real.sqrt C *
        Real.sqrt (∫ ω, (supPosOnIic T (fun t ω ↦ S t ω - Yn n t ω) ω) ^ 2 ∂wienerMeasure) <
        δ / 2 := by
      have hlt : 2 * Real.sqrt C < 2 * Real.sqrt C + 1 := by linarith
      have h1 := mul_le_mul_of_nonneg_left (hN₂ n hn_N2).le
        (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt C)
      have h2 := mul_lt_mul_of_pos_right hlt
        (by positivity : 0 < δ / (2 * (2 * Real.sqrt C + 1)))
      have h3 : (2 * Real.sqrt C + 1) * (δ / (2 * (2 * Real.sqrt C + 1))) = δ / 2 := by
        field_simp [(by positivity : (0 : ℝ) < 2 * Real.sqrt C + 1).ne']
      linarith
    linarith
  -- Step 5: Extract fast subsequence `sub k` with `P(sup ΔY ≥ 2^{-k}) ≤ 2^{-k}`.
  have hex_N (k : ℕ) : ∃ N : ℕ, ∀ m n : ℕ, N ≤ n → n ≤ m →
      ∫ ω, Rmn_fn m n ω ∂wienerMeasure < (1 / 24 : ℝ) * (2 : ℝ) ^ (-(4 * (k : ℤ))) :=
    hRmn_small _ (mul_pos (by norm_num) (zpow_pos (by norm_num : (0 : ℝ) < 2) _))
  choose Nk hNk using hex_N
  let sub : ℕ → ℕ := Nat.rec (Nk 0) fun k prev ↦ max (prev + 1) (Nk (k + 1))
  have hsub_strict : StrictMono sub := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hsub_ge (k : ℕ) : Nk k ≤ sub k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hbad_le (k : ℕ) :
      wienerMeasure {ω | ((2 : ℝ) ^ (-(k : ℤ))) ≤
        ⨆ t : Set.Iic T, (Yn (sub (k + 1)) t ω - Yn (sub k) t ω)} ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℤ))) := by
    have hε0 : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
    have hε1 : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := by
      have : (-(k : ℤ)) ≤ 0 := by omega
      exact zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) this
    have hp := (penalized_diff_sup_prob_le hf_lip hS_sp hS_cont hsol hY_sp hβf_ae
      hKT_mem hviol_mem (hsub_strict.monotone (Nat.le_succ k)) hε0 hε1).2
    have hRlt := hNk k (sub (k + 1)) (sub k) (hsub_ge k) (hsub_strict.monotone (Nat.le_succ k))
    have hr : wienerMeasure.real {ω | ((2 : ℝ) ^ (-(k : ℤ))) ≤
        ⨆ t : Set.Iic T, (Yn (sub (k + 1)) t ω - Yn (sub k) t ω)} ≤
        (2 : ℝ) ^ (-(k : ℤ)) := by
      refine hp.trans ((mul_le_mul_of_nonneg_left hRlt.le (by positivity)).trans_eq ?_)
      rw [show (24 / ((2 : ℝ) ^ (-(k : ℤ))) ^ 3) * ((1 / 24 : ℝ) * (2 : ℝ) ^ (-(4 * (k : ℤ)))) =
        (2 : ℝ) ^ (-(4 * (k : ℤ))) / ((2 : ℝ) ^ (-(k : ℤ))) ^ 3 by ring]
      rw [← zpow_natCast ((2 : ℝ) ^ (-(k : ℤ))) 3, ← zpow_mul,
        ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; push_cast; ring
    have hfin := measure_ne_top wienerMeasure
      {ω | ((2 : ℝ) ^ (-(k : ℤ))) ≤ ⨆ t : Set.Iic T, (Yn (sub (k + 1)) t ω - Yn (sub k) t ω)}
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hr
  have hsum_ne_top : (∑' k : ℕ, wienerMeasure {ω | ((2 : ℝ) ^ (-(k : ℤ))) ≤
      ⨆ t : Set.Iic T, (Yn (sub (k + 1)) t ω - Yn (sub k) t ω)}) ≠ ⊤ := by
    have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbad_le)
    have hrew : (fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℤ)))) =
        fun k : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      ext k; congr 1; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [hrew, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg (by norm_num) k) hgeom]
    exact ENNReal.ofReal_ne_top
  have hbc := MeasureTheory.ae_eventually_notMem hsum_ne_top
  -- Define the strictly predictable limit process `Y` via `EReal.liminf`.
  let Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t ω ↦
    (Filter.liminf (fun n : ℕ ↦ (Yn n t ω : EReal)) atTop).toReal
  have hY_sp_lim : IsStronglyPredictable wienerFiltration Y := by
    have hm : Measurable[wienerFiltration.predictable]
        (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦
          Filter.liminf (fun n : ℕ ↦ (Yn n p.1 p.2 : EReal)) atTop) :=
      Measurable.liminf fun n ↦
        measurable_coe_real_ereal.comp (hY_sp n).measurable
    exact (measurable_ereal_toReal.comp hm).stronglyMeasurable
  -- A.s. monotonicity on all pairs `m ≤ n` simultaneously on `[0, T]`.
  have hmono_all : ∀ᵐ ω ∂wienerMeasure, ∀ m n : ℕ, m ≤ n → ∀ t ≤ T, Yn m t ω ≤ Yn n t ω :=
    ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦ by
      by_cases hmn : m ≤ n
      · exact (penalized_sequence_monotone hf_lip hsol hmn).mono fun _ h _ ↦ h
      · exact ae_of_all _ fun _ h' ↦ absurd h' hmn
  -- Uniform a.s. convergence `Yn n · ω → Y · ω` on `[0, T]`!
  have hY_unif : ∀ᵐ ω ∂wienerMeasure,
      TendstoUniformlyOn (fun n t ↦ Yn n t ω) (fun t ↦ Y t ω) atTop (Set.Icc 0 T) := by
    have hcont_all : ∀ᵐ ω ∂wienerMeasure, ∀ n : ℕ, ContinuousOn (fun t ↦ Yn n t ω) (Set.Icc 0 T) :=
      ae_all_iff.mpr fun n ↦ ae_continuousOn_of_bsde_sol (hsol n)
    filter_upwards [hbc, hmono_all, hcont_all] with ω hω_bc hm hc
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hω_bc
    -- For `k ≥ K₀`, `0 ≤ Yn (sub (k+1)) t ω - Yn (sub k) t ω < 2^{-k}` for all `t ∈ [0, T]`.
    have hstep (k : ℕ) (hk : K₀ ≤ k) (t : ℝ≥0) (ht : t ≤ T) :
        0 ≤ Yn (sub (k + 1)) t ω - Yn (sub k) t ω ∧
        Yn (sub (k + 1)) t ω - Yn (sub k) t ω < (2 : ℝ) ^ (-(k : ℤ)) := by
      refine ⟨sub_nonneg.mpr (hm _ _ (hsub_strict.monotone (Nat.le_succ k)) t ht), ?_⟩
      have hnot : ¬ ((2 : ℝ) ^ (-(k : ℤ))) ≤
          ⨆ r : Set.Iic T, (Yn (sub (k + 1)) r ω - Yn (sub k) r ω) := hK₀ k hk
      have hlt := lt_of_not_ge hnot
      have hle_sup := le_ciSup
        (bddAbove_of_continuousOn_Iic ((hc (sub (k + 1))).sub (hc (sub k)))) ⟨t, ht⟩
      exact lt_of_le_of_lt hle_sup hlt
    -- Show `Yn n t ω` is uniformly Cauchy on `Icc 0 T` (hence converges uniformly to `Y t ω`!).
    have hlim_sub (t : ℝ≥0) (ht : t ≤ T) :
        ∃ y : ℝ, Tendsto (fun n ↦ Yn n t ω) atTop (𝓝 y) ∧
          ∀ k ≥ K₀, ∀ n ≥ sub k, |y - Yn n t ω| ≤ 2 * (2 : ℝ) ^ (-(k : ℤ)) := by
      have hcauchy : CauchySeq (fun k ↦ Yn (sub k) t ω) := by
        refine cauchySeq_of_dist_le_of_summable (fun k ↦ if K₀ ≤ k then (2 : ℝ) ^ (-(k : ℤ))
          else |Yn (sub (k + 1)) t ω - Yn (sub k) t ω|) ?_ ?_
        · intro k
          rw [Real.dist_eq, abs_sub_comm]
          split_ifs with hk
          · rw [abs_of_nonneg (hstep k hk t ht).1]; exact (hstep k hk t ht).2.le
          · exact le_rfl
        · have hgeom : Summable (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))) := by
            have heq : (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))) = fun k : ℕ ↦ (1 / 2 : ℝ) ^ k := by
              ext k; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
            rw [heq]; exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
          exact hgeom.congr_cofinite (by
            rw [Nat.cofinite_eq_atTop]
            filter_upwards [eventually_ge_atTop K₀] with k hk; simp [hk])
      obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
      have hmono_t : Monotone (fun n ↦ Yn n t ω) := fun a b hab ↦ hm a b hab t ht
      have hfull : Tendsto (fun n ↦ Yn n t ω) atTop (𝓝 y) := by
        have h2_all : ∀ n : ℕ, Yn n t ω ≤ y := fun n ↦
          ge_of_tendsto hy (eventually_atTop.mpr ⟨n, fun j hj ↦
            hmono_t (hj.trans (hsub_strict.id_le j))⟩)
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hy) ε hε
        refine ⟨sub K, fun n hn ↦ ?_⟩
        rw [Real.dist_eq]
        have h1 := hmono_t hn
        have h2 := h2_all n
        have hK0' := hK K le_rfl
        rw [Real.dist_eq, abs_lt] at hK0'
        rw [abs_lt]; constructor <;> linarith
      refine ⟨y, hfull, fun k hk n hn ↦ ?_⟩
      have htail : ∀ j : ℕ, Yn (sub (k + j)) t ω - Yn (sub k) t ω ≤ 2 * (2 : ℝ) ^ (-(k : ℤ)) := by
        intro j
        induction j with
        | zero => simp only [add_zero, sub_self]; positivity
        | succ j ih =>
          have hsum_eq : ∀ m : ℕ, Yn (sub (k + m)) t ω - Yn (sub k) t ω =
              ∑ i ∈ Finset.range m,
                (Yn (sub (k + i + 1)) t ω - Yn (sub (k + i)) t ω) := fun m ↦ by
            induction m with
            | zero => simp
            | succ m ihm =>
              rw [Finset.sum_range_succ, show k + (m + 1) = k + m + 1 by omega]; linarith
          rw [hsum_eq (j + 1)]
          have hle_sum : ∑ i ∈ Finset.range (j + 1),
              (Yn (sub (k + i + 1)) t ω - Yn (sub (k + i)) t ω) ≤
              (2 : ℝ) ^ (-(k : ℤ)) * ∑ i ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ i := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hst := (hstep (k + i) (Nat.le_trans hk (Nat.le_add_right k i)) t ht).2.le
            refine hst.trans_eq ?_
            rw [show -((k + i : ℕ) : ℤ) = -(k : ℤ) + -(i : ℤ) by push_cast; ring,
              zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_neg,
              zpow_natCast, zpow_natCast, one_div, inv_pow]
          have hgeom_le : ∑ i ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ i ≤ 2 := by
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) (j + 1)]
            have hp := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (j + 1)
            have hd : ((1 / 2 : ℝ) ^ (j + 1) - 1) / ((1 / 2 : ℝ) - 1) =
                2 - 2 * (1 / 2 : ℝ) ^ (j + 1) := by ring
            rw [hd]; linarith
          refine hle_sum.trans ?_
          rw [mul_comm (2 : ℝ)]
          exact mul_le_mul_of_nonneg_left hgeom_le
            (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      have hsub_lim : Tendsto (fun j ↦ Yn (sub (k + j)) t ω - Yn (sub k) t ω)
          atTop (𝓝 (y - Yn (sub k) t ω)) :=
        (((hy.comp (tendsto_add_atTop_nat k)).congr
          (fun j ↦ by dsimp only [Function.comp_def]; rw [add_comm])).sub
          (tendsto_const_nhds (x := Yn (sub k) t ω)))
      have hy_sub : y - Yn (sub k) t ω ≤ 2 * (2 : ℝ) ^ (-(k : ℤ)) :=
        le_of_tendsto hsub_lim (Eventually.of_forall htail)
      have hyn_le_y : Yn n t ω ≤ y := ge_of_tendsto hfull
        (eventually_atTop.mpr ⟨n, fun m hm' ↦ hmono_t hm'⟩)
      have hsub_le_n : Yn (sub k) t ω ≤ Yn n t ω := hmono_t hn
      rw [abs_of_nonneg (sub_nonneg.mpr hyn_le_y)]; linarith
    have hY_eq_y (t : ℝ≥0) (ht : t ≤ T) : ∀ k ≥ K₀, ∀ n ≥ sub k,
        |Y t ω - Yn n t ω| ≤ 2 * (2 : ℝ) ^ (-(k : ℤ)) := by
      obtain ⟨y, hy, hbd⟩ := hlim_sub t ht
      have hER : Tendsto (fun n ↦ (Yn n t ω : EReal)) atTop (𝓝 (y : EReal)) :=
        continuous_coe_real_ereal.continuousAt.tendsto.comp hy
      have hYe : Y t ω = y := by dsimp only [Y]; rw [hER.liminf_eq, EReal.toReal_coe]
      rw [hYe]; exact hbd
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hgeom0 : Tendsto (fun k : ℕ ↦ 2 * (2 : ℝ) ^ (-(k : ℤ))) atTop (𝓝 0) := by
      have heq : (fun k : ℕ ↦ 2 * (2 : ℝ) ^ (-(k : ℤ))) = fun k : ℕ ↦ 2 * (1 / 2 : ℝ) ^ k := by
        ext k; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      rw [heq]; simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
    obtain ⟨K, hK⟩ := (hgeom0.eventually (Iio_mem_nhds hε)).exists_forall_of_atTop
    let k := max K₀ K
    refine eventually_atTop.mpr ⟨sub k, fun n hn t ht ↦ ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hY_eq_y t ht.2 k (le_max_left _ _) n hn) (hK k (le_max_right _ _))
  -- Step 6: Limit properties of `Y`, `Z`, `β`, `Y₀`, and `K`.
  have hY_cont : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ Y t ω) (Set.Icc 0 T) := by
    filter_upwards [hY_unif, ae_all_iff.mpr fun n ↦ ae_continuousOn_of_bsde_sol (hsol n)]
      with ω hu hc
    exact hu.continuousOn (Eventually.frequently (Eventually.of_forall hc))
  have hY_term : Y T =ᵐ[wienerMeasure] ξ := by
    filter_upwards [hY_unif, ae_all_iff.mpr fun n ↦ (hsol n).terminal_ae] with ω hu ht
    have hlim := hu.tendsto_at ⟨zero_le, le_rfl⟩
    simp_rw [ht] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  -- `Y 0 t ≤ Yn n t ≤ Y t` a.s. on `[0, T]`.
  have hY_sand : ∀ n, ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, Yn 0 t ω ≤ Yn n t ω ∧ Yn n t ω ≤ Y t ω :=
    fun n ↦ by
      filter_upwards [hY_unif, hmono_all] with ω hu hm t ht
      refine ⟨hm 0 n (Nat.zero_le n) t ht, ?_⟩
      exact ge_of_tendsto (hu.tendsto_at ⟨zero_le, ht⟩)
        (eventually_atTop.mpr ⟨n, fun m hnm ↦ hm n m hnm t ht⟩)
  -- `supOnIic T Y ∈ L²` via Fatou's lemma!
  have hY_sup_mem : MemLp (supOnIic T Y) 2 wienerMeasure := by
    have hsm := supOnIic_aestronglyMeasurable hY_sp_lim hY_cont
    have hfatou : ∫⁻ ω, ENNReal.ofReal ((supOnIic T Y ω) ^ 2) ∂wienerMeasure ≤
        ENNReal.ofReal C := by
      have hlim_sup : ∀ᵐ ω ∂wienerMeasure,
          Tendsto (fun n ↦ ENNReal.ofReal ((supOnIic T (Yn n) ω) ^ 2))
            atTop (𝓝 (ENNReal.ofReal ((supOnIic T Y ω) ^ 2))) := by
        filter_upwards [hY_unif, hY_cont,
          ae_all_iff.mpr fun n ↦ ae_continuousOn_of_bsde_sol (hsol n)] with ω hu hYc hc
        have htend : Tendsto (fun n ↦ supOnIic T (Yn n) ω) atTop (𝓝 (supOnIic T Y ω)) := by
          rw [Metric.tendsto_atTop] at *
          intro ε hε
          obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp hu (ε / 2)
            (by linarith)).exists_forall_of_atTop
          refine ⟨N, fun n hn ↦ ?_⟩
          rw [Real.dist_eq, abs_lt]
          have h1 : supOnIic T (Yn n) ω ≤ supOnIic T Y ω + ε / 2 := ciSup_le fun t ↦ by
            have hlt := hN n hn t ⟨zero_le, t.property⟩; rw [Real.dist_eq] at hlt
            have hab := abs_sub_abs_le_abs_sub (Yn n t ω) (Y t ω)
            linarith [le_supOnIic t.property hYc, abs_sub_comm (Y t ω) (Yn n t ω),
              le_abs_self (|Yn n t ω| - |Y t ω|)]
          have h2 : supOnIic T Y ω ≤ supOnIic T (Yn n) ω + ε / 2 := ciSup_le fun t ↦ by
            have hlt := hN n hn t ⟨zero_le, t.property⟩; rw [Real.dist_eq] at hlt
            have hab := abs_sub_abs_le_abs_sub (Y t ω) (Yn n t ω)
            linarith [le_supOnIic t.property (hc n),
              le_abs_self (|Y t ω| - |Yn n t ω|)]
          constructor <;> linarith
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (htend.pow 2)
      have hfl : ∫⁻ ω, liminf (fun n : ℕ ↦ ENNReal.ofReal ((supOnIic T (Yn n) ω) ^ 2)) atTop
            ∂wienerMeasure ≤
          liminf (fun n : ℕ ↦ ∫⁻ ω, ENNReal.ofReal ((supOnIic T (Yn n) ω) ^ 2) ∂wienerMeasure)
            atTop :=
        lintegral_liminf_le' fun n ↦
          ENNReal.measurable_ofReal.comp_aemeasurable
            ((supOnIic_aestronglyMeasurable (hY_sp n) (ae_continuousOn_of_bsde_sol (hsol n))
              ).pow 2).aemeasurable
      have hlhs : ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal ((supOnIic T (Yn n) ω) ^ 2)) atTop
          ∂wienerMeasure = ∫⁻ ω, ENNReal.ofReal ((supOnIic T Y ω) ^ 2) ∂wienerMeasure :=
        lintegral_congr_ae (hlim_sup.mono fun ω hω ↦ hω.liminf_eq)
      rw [hlhs] at hfl
      refine hfl.trans (liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_)
      obtain ⟨n, hn⟩ := hb.exists
      have hbd_n : ∫⁻ ω, ENNReal.ofReal ((supOnIic T (Yn n) ω) ^ 2) ∂wienerMeasure ≤
          ENNReal.ofReal C := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hC_bd n).2.2.2.2.2.1.integrable_sq
          (ae_of_all _ fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hC_bd n).2.2.2.2.2.2
      exact hn.trans hbd_n
    have hsq_int : Integrable (fun ω ↦ (supOnIic T Y ω) ^ 2) wienerMeasure := by
      refine ⟨hsm.pow 2, ?_⟩
      have hconv : (∫⁻ ω, ‖(supOnIic T Y ω) ^ 2‖ₑ ∂wienerMeasure) =
          ∫⁻ ω, ENNReal.ofReal ((supOnIic T Y ω) ^ 2) ∂wienerMeasure :=
        lintegral_congr fun ω ↦ by
          rw [Real.enorm_eq_ofReal (sq_nonneg _)]
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
    exact (memLp_two_iff_integrable_sq hsm).mpr hsq_int
  -- DCT gives `E[(sup |Y - Yn|)²] → 0` and `E[∫ |Y - Yn|²] → 0`.
  have hY_sup_conv : Tendsto (fun n : ℕ ↦
      ∫ ω, (supOnIic T (fun t ω ↦ Y t ω - Yn n t ω) ω) ^ 2 ∂wienerMeasure) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂wienerMeasure := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ 2 * (supOnIic T Y ω) ^ 2 + 2 * (supOnIic T (Yn 0) ω) ^ 2)
      (fun n ↦ (supOnIic_aestronglyMeasurable (hY_sp_lim.sub (hY_sp n)) (by
        filter_upwards [hY_cont, ae_continuousOn_of_bsde_sol (hsol n)] with ω h1 h2
        exact h1.sub h2)).pow 2)
      ((hY_sup_mem.integrable_sq.const_mul 2).add
        ((hC_bd 0).2.2.2.2.2.1.integrable_sq.const_mul 2))
      (fun n ↦ by
        filter_upwards [hY_sand n, hY_cont, ae_continuousOn_of_bsde_sol (hsol n),
          ae_continuousOn_of_bsde_sol (hsol 0)] with ω hs hYc hnc h0c
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hle : supOnIic T (fun t ω ↦ Y t ω - Yn n t ω) ω ≤
            supOnIic T Y ω + supOnIic T (Yn 0) ω := ciSup_le fun t ↦ by
          have ⟨h1, h2⟩ := hs t t.property
          change |Y t ω - Yn n t ω| ≤ supOnIic T Y ω + supOnIic T (Yn 0) ω
          rw [abs_of_nonneg (sub_nonneg.mpr h2)]
          linarith [le_abs_self (Y t ω), neg_abs_le (Yn 0 t ω),
            le_supOnIic (X := Y) t.property hYc,
            le_supOnIic (X := Yn 0) t.property h0c]
        have hsq := pow_le_pow_left₀ (supOnIic_nonneg (hYc.sub hnc)) hle 2
        nlinarith [sq_nonneg (supOnIic T Y ω - supOnIic T (Yn 0) ω)])
      (by
        filter_upwards [hY_unif, hY_cont,
          ae_all_iff.mpr fun n ↦ ae_continuousOn_of_bsde_sol (hsol n)] with ω hu hYc hc
        have htend : Tendsto (fun n ↦ supOnIic T (fun t ω ↦ Y t ω - Yn n t ω) ω)
            atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp hu (ε / 2)
            (by linarith)).exists_forall_of_atTop
          refine ⟨N, fun n hn ↦ ?_⟩
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (supOnIic_nonneg (hYc.sub (hc n)))]
          have hle : supOnIic T (fun t ω ↦ Y t ω - Yn n t ω) ω ≤ ε / 2 := ciSup_le fun t ↦ by
            have hlt' := hN n hn t ⟨zero_le, t.property⟩
            rw [Real.dist_eq] at hlt'
            exact hlt'.le
          linarith
        simpa using htend.pow 2)
  -- `Zn` is Cauchy in complete `PredictableL2` → obtain `Z`.
  have hZ_cauchy : CauchySeq Zn := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (hsqrt_vlim.eventually
      (Iio_mem_nhds (by positivity : 0 < ε ^ 2 / (4 * (α_c + 1))))).exists_forall_of_atTop
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hcb := hcauchy_bound m n
    have hI0_nn : 0 ≤ ∫ ω, (Yn m 0 ω - Yn n 0 ω) ^ 2 ∂wienerMeasure :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hIY_nn : 0 ≤ ∫ s in Set.Ioc 0 T,
        (∫ ω, (Yn m s ω - Yn n s ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure :=
      integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hlt_sq : ‖Zn m - Zn n‖ ^ 2 < ε ^ 2 := by
      have h1 := hN m hm
      have h2 := hN n hn
      have hα_nn : 0 ≤ α_c := by positivity
      have hden : 0 < 4 * (α_c + 1) := by positivity
      have hmul : 4 * α_c * (ε ^ 2 / (4 * (α_c + 1))) < ε ^ 2 := by
        rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith [sq_pos_of_pos hε]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt_sq
  obtain ⟨Z, hZ_lim⟩ := cauchySeq_tendsto_of_complete hZ_cauchy
  -- `Y0n n 0` is Cauchy in `ℝ` → obtain `y₀` and `Y₀ := fun _ ↦ y₀`.
  have hY0_cauchy : CauchySeq (fun n ↦ Y0n n 0) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (hsqrt_vlim.eventually
      (Iio_mem_nhds (by positivity : 0 < ε ^ 2 / (2 * (α_c + 1))))).exists_forall_of_atTop
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have h0eq : ∫ ω, (Yn m 0 ω - Yn n 0 ω) ^ 2 ∂wienerMeasure = (Y0n m 0 - Y0n n 0) ^ 2 := by
      have hcon : (fun ω ↦ (Yn m 0 ω - Yn n 0 ω) ^ 2) =ᵐ[wienerMeasure]
          fun _ ↦ (Y0n m 0 - Y0n n 0) ^ 2 := by
        filter_upwards [(hsol m).process_eq, (hsol n).process_eq,
          wienerFiltration_zero_ae_const (hsol m).init_meas,
          wienerFiltration_zero_ae_const (hsol n).init_meas,
          MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
            T ContinuousMap.measurable_eval (βn m),
          MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
            T ContinuousMap.measurable_eval (βn n),
          wienerItoIntegralProcess_at_zero_ae T (Zn m),
          wienerItoIntegralProcess_at_zero_ae T (Zn n)]
          with ω hpm hpn h0m h0n hdm hdn him hin
        have hdm0 : wienerDriftProcess T (βn m) 0 ω = 0 := by
          change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
              ContinuousMap.measurable_eval (βn m) 0 ω = 0; rw [hdm 0 zero_le]; simp
        have hdn0 : wienerDriftProcess T (βn n) 0 ω = 0 := by
          change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
              ContinuousMap.measurable_eval (βn n) 0 ω = 0; rw [hdn 0 zero_le]; simp
        rw [hpm 0 zero_le, hpn 0 zero_le, h0m, h0n, hdm0, hdn0, him, hin]; ring
      rw [integral_congr_ae hcon, integral_const]; simp
    have hcb := hcauchy_bound m n
    rw [h0eq] at hcb
    have hIY_nn : 0 ≤ ∫ s in Set.Ioc 0 T,
        (∫ ω, (Yn m s ω - Yn n s ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure :=
      integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hZ_nn : 0 ≤ ‖Zn m - Zn n‖ ^ 2 := sq_nonneg _
    have hsq : (Y0n m 0 - Y0n n 0) ^ 2 < ε ^ 2 := by
      have hα_nn : 0 ≤ α_c := by positivity
      have hden : 0 < 2 * (α_c + 1) := by positivity
      have hmul : 2 * α_c * (ε ^ 2 / (2 * (α_c + 1))) < ε ^ 2 := by
        rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith [sq_pos_of_pos hε]
      nlinarith [hN m hm, hN n hn]
    have habs : |Y0n m 0 - Y0n n 0| ^ 2 < ε ^ 2 := by rwa [sq_abs]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le habs
  obtain ⟨y₀, hy₀_lim⟩ := cauchySeq_tendsto_of_complete hY0_cauchy
  let Y₀ : C(ℝ≥0, ℝ) → ℝ := fun _ ↦ y₀
  -- Define `β := f(·, Y, Z) ∈ PredictableL2` and verify `βfn n → β` in `PredictableL2`.
  have hY_L2_mem : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Y z.1 z.2) 2 μtr := by
    have hprod : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Y z.1 z.2) 2 (μT.prod wienerMeasure) := by
      have hdom : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (supOnIic T Y z.2) ^ 2)
          (μT.prod wienerMeasure) :=
        ((integrable_const (1 : ℝ) : Integrable (fun _ : ℝ≥0 ↦ (1 : ℝ)) μT).mul_prod
          hY_sup_mem.integrable_sq).congr (ae_of_all _ fun _ ↦ by simp)
      refine (memLp_two_iff_integrable_sq
        (hY_sp_lim.mono wienerFiltration.predictable_le_prod).aestronglyMeasurable).mpr ?_
      refine hdom.mono' ((hY_sp_lim.mono wienerFiltration.predictable_le_prod
        ).aestronglyMeasurable.pow 2) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
        Measure.quasiMeasurePreserving_snd.ae hY_cont] with z hz hc
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_supOnIic hz.2 hc) 2 |> fun h ↦ by
        rwa [sq_abs] at h
    exact (memLp_two_iff_integrable_sq hY_sp_lim.aestronglyMeasurable).mpr
      (hprod.integrable_sq.trim wienerFiltration.predictable_le_prod (hY_sp_lim.pow 2))
  let YL2 : PredictableL2 wienerMeasure wienerFiltration T := hY_L2_mem.toLp _
  have hβ_mem' := randLipComp2_memLp T f hf_meas hf_lip hf0 YL2 Z
  let β : PredictableL2 wienerMeasure wienerFiltration T := hβ_mem'.toLp _
  have hβ_ae : ⇑β =ᵐ[μtr] fun z ↦ f z.1 z.2 (Y z.1 z.2) (Z z) := by
    filter_upwards [hβ_mem'.coeFn_toLp, hY_L2_mem.coeFn_toLp] with z h1 h2
    rw [h1, h2]
  have hβf_lim : Tendsto βfn atTop (𝓝 β) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hZ_sq_lim : Tendsto (fun n ↦ ‖Zn n - Z‖ ^ 2) atTop (𝓝 0) := by
      have := (Metric.tendsto_atTop.mp hZ_lim)
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hZ_lim).pow 2
    have hsum_lim : Tendsto (fun n ↦
        2 * (Ly : ℝ) ^ 2 * (T : ℝ) *
          (∫ ω, (supOnIic T (fun t ω ↦ Y t ω - Yn n t ω) ω) ^ 2 ∂wienerMeasure) +
        2 * (Lz : ℝ) ^ 2 * ‖Zn n - Z‖ ^ 2) atTop (𝓝 0) := by
      simpa using (hY_sup_conv.const_mul (2 * (Ly : ℝ) ^ 2 * (T : ℝ))).add
        (hZ_sq_lim.const_mul (2 * (Lz : ℝ) ^ 2))
    obtain ⟨N, hN⟩ := (hsum_lim.eventually (Iio_mem_nhds (sq_pos_of_pos hε))).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖βfn n - β‖ ^ 2 ≤
        2 * (Ly : ℝ) ^ 2 * (T : ℝ) *
          (∫ ω, (supOnIic T (fun t ω ↦ Y t ω - Yn n t ω) ω) ^ 2 ∂wienerMeasure) +
        2 * (Lz : ℝ) ^ 2 * ‖Zn n - Z‖ ^ 2 := by
      rw [predictableL2_norm_sq_eq (βfn n - β)]
      have hpt : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ ((βfn n - β) z) ^ 2) ≤ᵐ[μT.prod wienerMeasure]
          fun z ↦ 2 * (Ly : ℝ) ^ 2 * (supOnIic T (fun t ω ↦ Y t ω - Yn n t ω) z.2) ^ 2 +
            2 * (Lz : ℝ) ^ 2 * ((Zn n - Z) z) ^ 2 := by
        filter_upwards [ae_of_ae_trim wienerFiltration.predictable_le_prod
            (Lp.coeFn_sub (βfn n) β),
          ae_of_ae_trim wienerFiltration.predictable_le_prod (hβf_ae n),
          ae_of_ae_trim wienerFiltration.predictable_le_prod hβ_ae,
          ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_sub (Zn n) Z),
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
          Measure.quasiMeasurePreserving_snd.ae hY_cont,
          Measure.quasiMeasurePreserving_snd.ae (ae_continuousOn_of_bsde_sol (hsol n))]
          with z hs hf1 hf2 hz hzm hYc hnc
        rw [hs, Pi.sub_apply, hf1, hf2, hz, Pi.sub_apply]
        have hlip := hf_lip z.1 z.2 (Yn n z.1 z.2) (Y z.1 z.2) (Zn n z) (Z z)
        have hsup := le_supOnIic (X := fun t ω ↦ Y t ω - Yn n t ω) hzm.2 (hYc.sub hnc)
        rw [abs_sub_comm] at hsup
        have h1 : |f z.1 z.2 (Yn n z.1 z.2) (Zn n z) - f z.1 z.2 (Y z.1 z.2) (Z z)| ≤
            (Ly : ℝ) * supOnIic T (fun t ω ↦ Y t ω - Yn n t ω) z.2 +
            (Lz : ℝ) * |Zn n z - Z z| :=
          hlip.trans (add_le_add (mul_le_mul_of_nonneg_left hsup Ly.coe_nonneg) le_rfl)
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at h2
        nlinarith [sq_nonneg ((Ly : ℝ) * supOnIic T (fun t ω ↦ Y t ω - Yn n t ω) z.2 -
          (Lz : ℝ) * |Zn n z - Z z|), sq_abs (Zn n z - Z z)]
      have hsup_n_mem : MemLp (supOnIic T (fun t ω ↦ Y t ω - Yn n t ω)) 2 wienerMeasure := by
        have hsm := supOnIic_aestronglyMeasurable (hY_sp_lim.sub (hY_sp n)) (by
          filter_upwards [hY_cont, ae_continuousOn_of_bsde_sol (hsol n)] with ω h1 h2
          exact h1.sub h2)
        refine (hY_sup_mem.add (hC_bd 0).2.2.2.2.2.1).mono' hsm ?_
        filter_upwards [hY_sand n, hY_cont, ae_continuousOn_of_bsde_sol (hsol n),
          ae_continuousOn_of_bsde_sol (hsol 0)] with ω hs hYc hnc h0c
        rw [Real.norm_eq_abs, abs_of_nonneg (supOnIic_nonneg (hYc.sub hnc))]
        exact ciSup_le fun t ↦ by
          have ⟨h1, h2⟩ := hs t t.property
          change |Y t ω - Yn n t ω| ≤ supOnIic T Y ω + supOnIic T (Yn 0) ω
          rw [abs_of_nonneg (sub_nonneg.mpr h2)]
          linarith [le_abs_self (Y t ω), neg_abs_le (Yn 0 t ω),
            le_supOnIic (X := Y) t.property hYc,
            le_supOnIic (X := Yn 0) t.property h0c]
      have hd1 : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
          2 * (Ly : ℝ) ^ 2 * (supOnIic T (fun t ω ↦ Y t ω - Yn n t ω) z.2) ^ 2)
          (μT.prod wienerMeasure) :=
        ((integrable_const (2 * (Ly : ℝ) ^ 2) : Integrable (fun _ : ℝ≥0 ↦ _) μT).mul_prod
          hsup_n_mem.integrable_sq).congr (ae_of_all _ fun z ↦ by simp [mul_assoc])
      have hd2 : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ 2 * (Lz : ℝ) ^ 2 * ((Zn n - Z) z) ^ 2)
          (μT.prod wienerMeasure) :=
        (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
          (Lp.memLp (Zn n - Z))).integrable_sq.const_mul _
      have hl_int := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
        (Lp.memLp (βfn n - β))).integrable_sq
      refine (integral_mono_ae hl_int (hd1.add hd2) hpt).trans_eq ?_
      have hi12 : ∫ z, 2 * (Ly : ℝ) ^ 2 * (supOnIic T (fun t ω ↦ Y t ω - Yn n t ω) z.2) ^ 2 +
            2 * (Lz : ℝ) ^ 2 * ((Zn n - Z) z) ^ 2 ∂(μT.prod wienerMeasure) =
          (∫ z, 2 * (Ly : ℝ) ^ 2 * (supOnIic T (fun t ω ↦ Y t ω - Yn n t ω) z.2) ^ 2
            ∂(μT.prod wienerMeasure)) +
          ∫ z, 2 * (Lz : ℝ) ^ 2 * ((Zn n - Z) z) ^ 2 ∂(μT.prod wienerMeasure) :=
        integral_add hd1 hd2
      change (∫ z, (2 * (Ly : ℝ) ^ 2 * (supOnIic T (fun t ω ↦ Y t ω - Yn n t ω) z.2) ^ 2 +
            2 * (Lz : ℝ) ^ 2 * ((Zn n - Z) z) ^ 2) ∂(μT.prod wienerMeasure)) = _
      rw [hi12]
      have h1 : ∫ z, 2 * (Ly : ℝ) ^ 2 * (supOnIic T (fun t ω ↦ Y t ω - Yn n t ω) z.2) ^ 2
          ∂(μT.prod wienerMeasure) =
          2 * (Ly : ℝ) ^ 2 * (T : ℝ) *
            ∫ ω, (supOnIic T (fun t ω ↦ Y t ω - Yn n t ω) ω) ^ 2 ∂wienerMeasure := by
        rw [integral_prod _ hd1]
        have hbt : (μT : Measure ℝ≥0).real Set.univ = (T : ℝ) := by
          simp [μT, timeMeasureT, Measure.real, MathFin.ItoIntegralL2.timeMeasure_Ioc]
        have hcon : (fun _ : ℝ≥0 ↦ ∫ ω, 2 * (Ly : ℝ) ^ 2 *
            (supOnIic T (fun t ω ↦ Y t ω - Yn n t ω) ω) ^ 2 ∂wienerMeasure) =
            fun _ : ℝ≥0 ↦ 2 * (Ly : ℝ) ^ 2 *
              ∫ ω, (supOnIic T (fun t ω ↦ Y t ω - Yn n t ω) ω) ^ 2 ∂wienerMeasure := by
          ext _; rw [integral_const_mul]
        rw [hcon, integral_const, smul_eq_mul, hbt]; ring
      rw [h1, integral_const_mul, ← predictableL2_norm_sq_eq (Zn n - Z)]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (hsq.trans_lt (hN n hn))
  -- Define `K t ω := Y₀ ω - Y t ω - wienerDriftProcess T β t ω + wienerItoIntegralProcess T Z t ω`.
  let K : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t ω ↦
    Y₀ ω - Y t ω - wienerDriftProcess T β t ω + wienerItoIntegralProcess T Z t ω
  -- Prove `E[(sup |Kn - K|)²] → 0`, extract a.s. convergent subsequence `subK`.
  have hK_sup_conv : Tendsto (fun n : ℕ ↦
      ∫ ω, (supOnIic T (fun t ω ↦ penalizedPush S (Yn n) n t ω - K t ω) ω) ^ 2 ∂wienerMeasure)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂wienerMeasure := by simp
    have hD_lim : Tendsto (fun n ↦ ‖βfn n - β‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hβf_lim).pow 2
    have hZ_sq_lim : Tendsto (fun n ↦ ‖Zn n - Z‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hZ_lim).pow 2
    have hY0_sq_lim : Tendsto (fun n ↦ (Y0n n 0 - y₀) ^ 2) atTop (𝓝 0) := by
      simpa using (hy₀_lim.sub (tendsto_const_nhds (x := y₀))).pow 2
    have hrhs_lim : Tendsto (fun n ↦
        4 * ((Y0n n 0 - y₀) ^ 2 +
          (∫ ω, (supOnIic T (fun t ω ↦ Y t ω - Yn n t ω) ω) ^ 2 ∂wienerMeasure) +
          (T : ℝ) * ‖βfn n - β‖ ^ 2 + 4 * ‖Zn n - Z‖ ^ 2)) atTop (𝓝 0) := by
      simpa using (((hY0_sq_lim.add hY_sup_conv).add (hD_lim.const_mul (T : ℝ))).add
        (hZ_sq_lim.const_mul 4)).const_mul 4
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hrhs_lim
    have hD_sub_ae : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
        wienerDriftProcess T (βfn n) t ω - wienerDriftProcess T β t ω =
          wienerDriftProcess T (βfn n - β) t ω := by
      have h1 := MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
        T ContinuousMap.measurable_eval (βfn n)
      have h2 := MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
        T ContinuousMap.measurable_eval β
      have h3 := MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
        T ContinuousMap.measurable_eval (βfn n - β)
      have hs1 := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
        (Lp.memLp (βfn n))).integrable one_le_two |>.prod_left_ae
      have hs2 := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
        (Lp.memLp β)).integrable one_le_two |>.prod_left_ae
      have hsw := (Measure.measurePreserving_swap (μ := wienerMeasure) (ν := μT)
        ).quasiMeasurePreserving.ae (ae_of_ae_trim wienerFiltration.predictable_le_prod
          (Lp.coeFn_sub (βfn n) β))
      filter_upwards [h1, h2, h3, hs1, hs2, Measure.ae_ae_of_ae_prod hsw]
        with ω hd1 hd2 hd3 hb1 hb2 heq t ht
      change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
          ContinuousMap.measurable_eval (βfn n) t ω -
        MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
          ContinuousMap.measurable_eval β t ω =
        MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
          ContinuousMap.measurable_eval (βfn n - β) t ω
      rw [hd1 t ht, hd2 t ht, hd3 t ht]
      have hI1 : IntegrableOn (fun s ↦ βfn n (s, ω)) (Set.Ioc 0 t) brownianTimeMeasure := by
        dsimp only [IntegrableOn]; rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T ht]
        exact hb1.restrict
      have hI2 : IntegrableOn (fun s ↦ β (s, ω)) (Set.Ioc 0 t) brownianTimeMeasure := by
        dsimp only [IntegrableOn]; rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T ht]
        exact hb2.restrict
      have hcon : (fun s ↦ (βfn n - β) (s, ω)) =ᵐ[brownianTimeMeasure.restrict (Set.Ioc 0 t)]
          fun s ↦ βfn n (s, ω) - β (s, ω) := by
        rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T ht]
        exact (heq : ∀ᵐ s ∂μT, (βfn n - β) (s, ω) = βfn n (s, ω) - β (s, ω)).filter_mono
          ae_restrict_le
      change (∫ s in Set.Ioc 0 t, βfn n (s, ω) ∂brownianTimeMeasure) -
          (∫ s in Set.Ioc 0 t, β (s, ω) ∂brownianTimeMeasure) =
        ∫ s in Set.Ioc 0 t, (βfn n - β) (s, ω) ∂brownianTimeMeasure
      rw [integral_congr_ae hcon, integral_sub hI1 hI2]
    have hI_sub_ae : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
        wienerItoIntegralProcess T (Zn n) t ω - wienerItoIntegralProcess T Z t ω =
          wienerItoIntegralProcess T (Zn n - Z) t ω := by
      have hq : ∀ᵐ ω ∂wienerMeasure, ∀ q : RatIcc T,
          wienerItoIntegralProcess T (Zn n) (Real.toNNReal q.1) ω -
            wienerItoIntegralProcess T Z (Real.toNNReal q.1) ω =
          wienerItoIntegralProcess T (Zn n - Z) (Real.toNNReal q.1) ω :=
        ae_all_iff.mpr fun q ↦
          wienerItoIntegralProcess_sub_ae (Real.toNNReal_le_iff_le_coe.mpr q.2.2) (Zn n) Z
      filter_upwards [wienerItoIntegralProcess_continuousOn T (Zn n),
        wienerItoIntegralProcess_continuousOn T Z,
        wienerItoIntegralProcess_continuousOn T (Zn n - Z), hq] with ω hc1 hc2 hcd hqω t ht
      obtain ⟨qn, hqn⟩ := exists_ratIcc_tendsto ht
      have hmem : ∀ j, Real.toNNReal (qn j).1 ∈ Set.Icc (0 : ℝ≥0) T := fun j ↦
        ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr (qn j).2.2⟩
      have htin := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hqn
        (Eventually.of_forall hmem)
      have hl : Tendsto (fun j ↦ wienerItoIntegralProcess T (Zn n) (Real.toNNReal (qn j).1) ω -
            wienerItoIntegralProcess T Z (Real.toNNReal (qn j).1) ω) atTop
          (𝓝 (wienerItoIntegralProcess T (Zn n) t ω - wienerItoIntegralProcess T Z t ω)) :=
        ((hc1.sub hc2) t ⟨zero_le, ht⟩).tendsto.comp htin
      have hr := (hcd t ⟨zero_le, ht⟩).tendsto.comp htin
      rw [show (fun j ↦ wienerItoIntegralProcess T (Zn n) (Real.toNNReal (qn j).1) ω -
          wienerItoIntegralProcess T Z (Real.toNNReal (qn j).1) ω) =
        fun j ↦ wienerItoIntegralProcess T (Zn n - Z) (Real.toNNReal (qn j).1) ω from
        funext fun j ↦ hqω (qn j)] at hl
      exact tendsto_nhds_unique hl hr
    have hD_sup := drift_sup_l2_le (βfn n - β)
    have hM_sup := wienerItoIntegralProcess_doob_l2 T (Zn n - Z)
    have hY_n_sup : MemLp (supOnIic T (fun t ω ↦ Y t ω - Yn n t ω)) 2 wienerMeasure := by
      have hsm := supOnIic_aestronglyMeasurable (hY_sp_lim.sub (hY_sp n)) (by
        filter_upwards [hY_cont, ae_continuousOn_of_bsde_sol (hsol n)] with ω h1 h2
        exact h1.sub h2)
      refine (hY_sup_mem.add (hC_bd 0).2.2.2.2.2.1).mono' hsm ?_
      filter_upwards [hY_sand n, hY_cont, ae_continuousOn_of_bsde_sol (hsol n),
        ae_continuousOn_of_bsde_sol (hsol 0)] with ω hs hYc hnc h0c
      rw [Real.norm_eq_abs, abs_of_nonneg (supOnIic_nonneg (hYc.sub hnc))]
      exact ciSup_le fun t ↦ by
        have ⟨h1, h2⟩ := hs t t.property
        change |Y t ω - Yn n t ω| ≤ supOnIic T Y ω + supOnIic T (Yn 0) ω
        rw [abs_of_nonneg (sub_nonneg.mpr h2)]
        linarith [le_abs_self (Y t ω), neg_abs_le (Yn 0 t ω),
          le_supOnIic (X := Y) t.property hYc,
          le_supOnIic (X := Yn 0) t.property h0c]
    have hK_cont_lim : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ K t ω) (Set.Icc 0 T) := by
      filter_upwards [hY_cont,
        MathFin.FilteredIto.driftContinuousMod_continuousOn T ContinuousMap.measurable_eval β,
        wienerItoIntegralProcess_continuousOn T Z] with ω hYc hDc hMc
      exact ((continuousOn_const.sub hYc).sub hDc).add hMc
    have hK_sp_lim : IsStronglyPredictable wienerFiltration K :=
      (((isStronglyPredictable_init stronglyMeasurable_const).sub hY_sp_lim).sub
        (MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
          T ContinuousMap.measurable_eval β)).add (wienerItoIntegralProcess_predictable T Z)
    have hK_diff_pt : ∀ᵐ ω ∂wienerMeasure,
        (supOnIic T (fun t ω ↦ penalizedPush S (Yn n) n t ω - K t ω) ω) ^ 2 ≤
        4 * ((Y0n n 0 - y₀) ^ 2 +
          (supOnIic T (fun t ω ↦ Y t ω - Yn n t ω) ω) ^ 2 +
          (supOnIic T (wienerDriftProcess T (βfn n - β)) ω) ^ 2 +
          (supOnIic T (wienerItoIntegralProcess T (Zn n - Z)) ω) ^ 2) := by
      filter_upwards [hproc_dec n, wienerFiltration_zero_ae_const (hsol n).init_meas,
        hD_sub_ae, hI_sub_ae, hK_cont_n n, hK_cont_lim, hY_cont,
        ae_continuousOn_of_bsde_sol (hsol n),
        MathFin.FilteredIto.driftContinuousMod_continuousOn
          T ContinuousMap.measurable_eval (βfn n - β),
        wienerItoIntegralProcess_continuousOn T (Zn n - Z)]
        with ω hp h0n hDs hIs hKnc hKc hYc hnc hDc hMc
      have hsup_le : supOnIic T (fun t ω ↦ penalizedPush S (Yn n) n t ω - K t ω) ω ≤
          |Y0n n 0 - y₀| + supOnIic T (fun t ω ↦ Y t ω - Yn n t ω) ω +
            supOnIic T (wienerDriftProcess T (βfn n - β)) ω +
            supOnIic T (wienerItoIntegralProcess T (Zn n - Z)) ω := ciSup_le fun t ↦ by
        have hpeq : penalizedPush S (Yn n) n t ω - K t ω =
            (Y0n n 0 - y₀) + (Y t ω - Yn n t ω) -
              wienerDriftProcess T (βfn n - β) t ω +
              wienerItoIntegralProcess T (Zn n - Z) t ω := by
          have := hp t t.property; dsimp only [K, Y₀]
          rw [h0n] at this; linarith [hDs t t.property, hIs t t.property]
        change |penalizedPush S (Yn n) n t ω - K t ω| ≤ _
        rw [hpeq]
        have t1 := abs_add_le
          ((Y0n n 0 - y₀) + (Y t ω - Yn n t ω) - wienerDriftProcess T (βfn n - β) t ω)
          (wienerItoIntegralProcess T (Zn n - Z) t ω)
        have t2 := abs_sub ((Y0n n 0 - y₀) + (Y t ω - Yn n t ω))
          (wienerDriftProcess T (βfn n - β) t ω)
        have t3 := abs_add_le (Y0n n 0 - y₀) (Y t ω - Yn n t ω)
        have h1' : |Y t ω - Yn n t ω| ≤ supOnIic T (fun t ω ↦ Y t ω - Yn n t ω) ω :=
          le_supOnIic (X := fun t ω ↦ Y t ω - Yn n t ω) t.property (hYc.sub hnc)
        have h2' : |wienerDriftProcess T (βfn n - β) t ω| ≤
            supOnIic T (wienerDriftProcess T (βfn n - β)) ω := le_supOnIic t.property hDc
        have h3' : |wienerItoIntegralProcess T (Zn n - Z) t ω| ≤
            supOnIic T (wienerItoIntegralProcess T (Zn n - Z)) ω := le_supOnIic t.property hMc
        linarith
      have hsq := pow_le_pow_left₀ (supOnIic_nonneg (hKnc.sub hKc)) hsup_le 2
      refine hsq.trans ?_
      have h4 := sq_signed_four_le (|Y0n n 0 - y₀|)
        (-supOnIic T (fun t ω ↦ Y t ω - Yn n t ω) ω)
        (-supOnIic T (wienerDriftProcess T (βfn n - β)) ω)
        (supOnIic T (wienerItoIntegralProcess T (Zn n - Z)) ω)
      simpa only [sub_neg_eq_add, neg_sq, sq_abs] using h4
    have hdom := ((((integrable_const ((Y0n n 0 - y₀) ^ 2)).add hY_n_sup.integrable_sq).add
      hD_sup.1.integrable_sq).add hM_sup.1.integrable_sq).const_mul 4
    have hKn_eq_D : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
        penalizedPush S (Yn n) n t ω = wienerDriftProcess T (βn n - βfn n) t ω := by
      have h1 := MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
        T ContinuousMap.measurable_eval (βn n)
      have h2 := MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
        T ContinuousMap.measurable_eval (βfn n)
      have h3 := MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
        T ContinuousMap.measurable_eval (βn n - βfn n)
      have hs1 := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
        (Lp.memLp (βn n))).integrable one_le_two |>.prod_left_ae
      have hs2 := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
        (Lp.memLp (βfn n))).integrable one_le_two |>.prod_left_ae
      have hsw := (Measure.measurePreserving_swap (μ := wienerMeasure) (ν := μT)
        ).quasiMeasurePreserving.ae (ae_of_ae_trim wienerFiltration.predictable_le_prod
          (Lp.coeFn_sub (βn n) (βfn n)))
      filter_upwards [hD_dec n, h1, h2, h3, hs1, hs2, Measure.ae_ae_of_ae_prod hsw]
        with ω hd hd1 hd2 hd3 hb1 hb2 heq t ht
      have hDsub : wienerDriftProcess T (βn n) t ω - wienerDriftProcess T (βfn n) t ω =
          wienerDriftProcess T (βn n - βfn n) t ω := by
        change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
            ContinuousMap.measurable_eval (βn n) t ω -
          MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
            ContinuousMap.measurable_eval (βfn n) t ω =
          MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
            ContinuousMap.measurable_eval (βn n - βfn n) t ω
        rw [hd1 t ht, hd2 t ht, hd3 t ht]
        have hI1 : IntegrableOn (fun s ↦ βn n (s, ω)) (Set.Ioc 0 t) brownianTimeMeasure := by
          dsimp only [IntegrableOn]; rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T ht]
          exact hb1.restrict
        have hI2 : IntegrableOn (fun s ↦ βfn n (s, ω)) (Set.Ioc 0 t) brownianTimeMeasure := by
          dsimp only [IntegrableOn]; rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T ht]
          exact hb2.restrict
        have hcon : (fun s ↦ (βn n - βfn n) (s, ω)) =ᵐ[brownianTimeMeasure.restrict (Set.Ioc 0 t)]
            fun s ↦ βn n (s, ω) - βfn n (s, ω) := by
          rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T ht]
          exact (heq : ∀ᵐ s ∂μT, (βn n - βfn n) (s, ω) = βn n (s, ω) - βfn n (s, ω)).filter_mono
            ae_restrict_le
        change (∫ s in Set.Ioc 0 t, βn n (s, ω) ∂brownianTimeMeasure) -
            (∫ s in Set.Ioc 0 t, βfn n (s, ω) ∂brownianTimeMeasure) =
          ∫ s in Set.Ioc 0 t, (βn n - βfn n) (s, ω) ∂brownianTimeMeasure
        rw [integral_congr_ae hcon, integral_sub hI1 hI2]
      linarith [hd t ht]
    have hK_diff_sm : AEStronglyMeasurable
        (supOnIic T (fun t ω ↦ penalizedPush S (Yn n) n t ω - K t ω)) wienerMeasure := by
      have hsp := (driftContinuousMod_isStronglyPredictable
        T ContinuousMap.measurable_eval (βn n - βfn n)).sub hK_sp_lim
      have hc : ∀ᵐ ω ∂wienerMeasure, ContinuousOn
          (fun t ↦ wienerDriftProcess T (βn n - βfn n) t ω - K t ω) (Set.Icc 0 T) := by
        filter_upwards [MathFin.FilteredIto.driftContinuousMod_continuousOn
          T ContinuousMap.measurable_eval (βn n - βfn n), hK_cont_lim] with ω h1 h2
        exact h1.sub h2
      refine (supOnIic_aestronglyMeasurable hsp hc).congr ?_
      filter_upwards [hKn_eq_D] with ω hω
      exact iSup_congr fun t ↦ by
        change |wienerDriftProcess T (βn n - βfn n) t ω - K t ω| =
          |penalizedPush S (Yn n) n t ω - K t ω|
        rw [hω t t.property]
    refine (integral_mono_ae (hdom.mono' (hK_diff_sm.pow 2)
      (hK_diff_pt.mono fun ω hω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hω))
      hdom hK_diff_pt).trans ?_
    rw [integral_const_mul]
    have h_01 := (integrable_const ((Y0n n 0 - y₀) ^ 2)).add hY_n_sup.integrable_sq
    have h_012 := h_01.add hD_sup.1.integrable_sq
    have hi1 : ∫ ω, (((Y0n n 0 - y₀) ^ 2 +
          supOnIic T (fun t ω ↦ Y t ω - Yn n t ω) ω ^ 2) +
          supOnIic T (wienerDriftProcess T (βfn n - β)) ω ^ 2) +
          supOnIic T (wienerItoIntegralProcess T (Zn n - Z)) ω ^ 2 ∂wienerMeasure =
        (∫ ω, ((Y0n n 0 - y₀) ^ 2 +
          supOnIic T (fun t ω ↦ Y t ω - Yn n t ω) ω ^ 2) +
          supOnIic T (wienerDriftProcess T (βfn n - β)) ω ^ 2 ∂wienerMeasure) +
        ∫ ω, supOnIic T (wienerItoIntegralProcess T (Zn n - Z)) ω ^ 2 ∂wienerMeasure :=
      integral_add h_012 hM_sup.1.integrable_sq
    have hi2 : ∫ ω, ((Y0n n 0 - y₀) ^ 2 +
          supOnIic T (fun t ω ↦ Y t ω - Yn n t ω) ω ^ 2) +
          supOnIic T (wienerDriftProcess T (βfn n - β)) ω ^ 2 ∂wienerMeasure =
        (∫ ω, (Y0n n 0 - y₀) ^ 2 +
          supOnIic T (fun t ω ↦ Y t ω - Yn n t ω) ω ^ 2 ∂wienerMeasure) +
        ∫ ω, supOnIic T (wienerDriftProcess T (βfn n - β)) ω ^ 2 ∂wienerMeasure :=
      integral_add h_01 hD_sup.1.integrable_sq
    have hi3 : ∫ ω, (Y0n n 0 - y₀) ^ 2 +
          supOnIic T (fun t ω ↦ Y t ω - Yn n t ω) ω ^ 2 ∂wienerMeasure =
        (∫ _ω, (Y0n n 0 - y₀) ^ 2 ∂wienerMeasure) +
        ∫ ω, supOnIic T (fun t ω ↦ Y t ω - Yn n t ω) ω ^ 2 ∂wienerMeasure :=
      integral_add (integrable_const ((Y0n n 0 - y₀) ^ 2)) hY_n_sup.integrable_sq
    change 4 * (∫ ω, (((Y0n n 0 - y₀) ^ 2 +
          supOnIic T (fun t ω ↦ Y t ω - Yn n t ω) ω ^ 2) +
          supOnIic T (wienerDriftProcess T (βfn n - β)) ω ^ 2) +
          supOnIic T (wienerItoIntegralProcess T (Zn n - Z)) ω ^ 2 ∂wienerMeasure) ≤ _
    rw [hi1, hi2, hi3, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    have hM2 : ∫ ω, supOnIic T (wienerItoIntegralProcess T (Zn n - Z)) ω ^ 2
        ∂wienerMeasure ≤ 4 * ‖Zn n - Z‖ ^ 2 := hM_sup.2
    linarith [hD_sup.2, hM2]
  -- Extract a.s. uniformly convergent subsequence `subK` for `Kn → K`.
  have hsubK_ex (j : ℕ) : ∃ N : ℕ, ∀ n ≥ N,
      ∫ ω, (supOnIic T (fun t ω ↦ penalizedPush S (Yn n) n t ω - K t ω) ω) ^ 2 ∂wienerMeasure <
      (1 / 2 : ℝ) ^ (3 * j) :=
    (hK_sup_conv.eventually (Iio_mem_nhds (by positivity))).exists_forall_of_atTop
  choose NK hNK using hsubK_ex
  let subK : ℕ → ℕ := Nat.rec (NK 0) fun j prev ↦ max (prev + 1) (NK (j + 1))
  have hsubK_ge (j : ℕ) : NK j ≤ subK j := by
    cases j with | zero => exact le_rfl | succ _ => exact le_max_right _ _
  have hsubK_lim : Tendsto subK atTop atTop :=
    (strictMono_nat_of_lt_succ fun j ↦ lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
      ).tendsto_atTop
  -- Borel–Cantelli on `K_{subK j} → K` uniformly on `[0, T]` a.s.
  have hK_unif_sub : ∀ᵐ ω ∂wienerMeasure,
      TendstoUniformlyOn (fun j t ↦ penalizedPush S (Yn (subK j)) (subK j) t ω)
        (fun t ↦ K t ω) atTop (Set.Icc 0 T) := by
    have hK_bc : (∑' j : ℕ, wienerMeasure
        {ω | (1 / 2 : ℝ) ^ j ≤
          supOnIic T (fun t ω ↦ penalizedPush S (Yn (subK j)) (subK j) t ω - K t ω) ω}) ≠ ⊤ := by
      have hK_diff_int_all (n : ℕ) :
          Integrable (fun ω ↦
            (supOnIic T (fun t ω ↦ penalizedPush S (Yn n) n t ω - K t ω) ω) ^ 2)
            wienerMeasure := by
        have hsp_K : IsStronglyPredictable wienerFiltration K :=
          (((isStronglyPredictable_init stronglyMeasurable_const).sub hY_sp_lim).sub
          (MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
            T ContinuousMap.measurable_eval β)).add (wienerItoIntegralProcess_predictable T Z)
        have hKc_lim : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ K t ω) (Set.Icc 0 T) := by
          filter_upwards [hY_cont,
            MathFin.FilteredIto.driftContinuousMod_continuousOn T ContinuousMap.measurable_eval β,
            wienerItoIntegralProcess_continuousOn T Z] with ω hYc hDc hMc
          exact ((continuousOn_const.sub hYc).sub hDc).add hMc
        have hKn_eq_D : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
            penalizedPush S (Yn n) n t ω = wienerDriftProcess T (βn n - βfn n) t ω := by
          have h1 := MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
            T ContinuousMap.measurable_eval (βn n)
          have h2 := MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
            T ContinuousMap.measurable_eval (βfn n)
          have h3 := MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
            T ContinuousMap.measurable_eval (βn n - βfn n)
          have hs1 := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
            (Lp.memLp (βn n))).integrable one_le_two |>.prod_left_ae
          have hs2 := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
            (Lp.memLp (βfn n))).integrable one_le_two |>.prod_left_ae
          have hsw := (Measure.measurePreserving_swap (μ := wienerMeasure) (ν := μT)
            ).quasiMeasurePreserving.ae (ae_of_ae_trim wienerFiltration.predictable_le_prod
              (Lp.coeFn_sub (βn n) (βfn n)))
          filter_upwards [hD_dec n, h1, h2, h3, hs1, hs2, Measure.ae_ae_of_ae_prod hsw]
            with ω hd hd1 hd2 hd3 hb1 hb2 heq t ht
          have hDsub : wienerDriftProcess T (βn n) t ω - wienerDriftProcess T (βfn n) t ω =
              wienerDriftProcess T (βn n - βfn n) t ω := by
            change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
                ContinuousMap.measurable_eval (βn n) t ω -
              MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
                ContinuousMap.measurable_eval (βfn n) t ω =
              MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
                ContinuousMap.measurable_eval (βn n - βfn n) t ω
            rw [hd1 t ht, hd2 t ht, hd3 t ht]
            have hI1 : IntegrableOn (fun s ↦ βn n (s, ω)) (Set.Ioc 0 t) brownianTimeMeasure := by
              dsimp only [IntegrableOn]; rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T ht]
              exact hb1.restrict
            have hI2 : IntegrableOn (fun s ↦ βfn n (s, ω)) (Set.Ioc 0 t) brownianTimeMeasure := by
              dsimp only [IntegrableOn]; rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T ht]
              exact hb2.restrict
            have hcon : (fun s ↦ (βn n - βfn n) (s, ω)) =ᵐ[
                brownianTimeMeasure.restrict (Set.Ioc 0 t)]
                fun s ↦ βn n (s, ω) - βfn n (s, ω) := by
              rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T ht]
              exact (heq : ∀ᵐ s ∂μT, (βn n - βfn n) (s, ω) = βn n (s, ω) - βfn n (s, ω)).filter_mono
                ae_restrict_le
            change (∫ s in Set.Ioc 0 t, βn n (s, ω) ∂brownianTimeMeasure) -
                (∫ s in Set.Ioc 0 t, βfn n (s, ω) ∂brownianTimeMeasure) =
              ∫ s in Set.Ioc 0 t, (βn n - βfn n) (s, ω) ∂brownianTimeMeasure
            rw [integral_congr_ae hcon, integral_sub hI1 hI2]
          linarith [hd t ht]
        have hsm : AEStronglyMeasurable
            (supOnIic T (fun t ω ↦ penalizedPush S (Yn n) n t ω - K t ω)) wienerMeasure := by
          have hsp := (driftContinuousMod_isStronglyPredictable
            T ContinuousMap.measurable_eval (βn n - βfn n)).sub hsp_K
          have hc : ∀ᵐ ω ∂wienerMeasure, ContinuousOn
              (fun t ↦ wienerDriftProcess T (βn n - βfn n) t ω - K t ω) (Set.Icc 0 T) := by
            filter_upwards [MathFin.FilteredIto.driftContinuousMod_continuousOn
              T ContinuousMap.measurable_eval (βn n - βfn n), hKc_lim] with ω h1 h2
            exact h1.sub h2
          exact (supOnIic_aestronglyMeasurable hsp hc).congr
            (hKn_eq_D.mono fun ω hω ↦ iSup_congr fun t ↦ by
              change |wienerDriftProcess T (βn n - βfn n) t ω - K t ω| =
                |penalizedPush S (Yn n) n t ω - K t ω|
              rw [hω t t.property])
        have hKn_sup_mem : MemLp (supOnIic T (wienerDriftProcess T (βn n - βfn n))) 2
            wienerMeasure :=
          (drift_sup_l2_le (βn n - βfn n)).1
        have hK_sup_mem : MemLp (supOnIic T K) 2 wienerMeasure := by
          have hdom := (((memLp_const |y₀|).add hY_sup_mem).add (drift_sup_l2_le β).1).add
            (wienerItoIntegralProcess_doob_l2 T Z).1
          refine hdom.mono' (supOnIic_aestronglyMeasurable hsp_K hKc_lim) ?_
          filter_upwards [hKc_lim, hY_cont,
            MathFin.FilteredIto.driftContinuousMod_continuousOn T ContinuousMap.measurable_eval β,
            wienerItoIntegralProcess_continuousOn T Z] with ω hKc hYc hDc hMc
          rw [Real.norm_eq_abs, abs_of_nonneg (supOnIic_nonneg hKc)]
          exact ciSup_le fun t ↦ by
            dsimp only [K, Y₀, Pi.add_apply]
            have t1 := abs_add_le (y₀ - Y t ω - wienerDriftProcess T β t ω)
              (wienerItoIntegralProcess T Z t ω)
            have t2 := abs_sub (y₀ - Y t ω) (wienerDriftProcess T β t ω)
            have t3 := abs_sub y₀ (Y t ω)
            have h1' := le_supOnIic t.property hYc
            have h2' : |wienerDriftProcess T β t ω| ≤
                supOnIic T (wienerDriftProcess T β) ω := le_supOnIic t.property hDc
            have h3' : |wienerItoIntegralProcess T Z t ω| ≤
                ⨆ s : Set.Iic T, |wienerItoIntegralProcess T Z s ω| :=
              le_supOnIic t.property hMc
            linarith
        have hdom := (hKn_sup_mem.add hK_sup_mem).integrable_sq
        refine hdom.mono' (hsm.pow 2) ?_
        filter_upwards [hKn_eq_D, hK_cont_n n, hKc_lim,
          MathFin.FilteredIto.driftContinuousMod_continuousOn
            T ContinuousMap.measurable_eval (βn n - βfn n)] with ω heq hKnc hKc hDc
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hle : supOnIic T (fun t ω ↦ penalizedPush S (Yn n) n t ω - K t ω) ω ≤
            supOnIic T (wienerDriftProcess T (βn n - βfn n)) ω + supOnIic T K ω :=
          ciSup_le fun t ↦ by
            dsimp only; rw [heq t t.property]
            exact (abs_sub _ _).trans (add_le_add (le_supOnIic t.property hDc)
              (le_supOnIic t.property hKc))
        exact pow_le_pow_left₀ (supOnIic_nonneg (hKnc.sub hKc)) hle 2
      have hterm_le (j : ℕ) : wienerMeasure
          {ω | (1 / 2 : ℝ) ^ j ≤
            supOnIic T (fun t ω ↦ penalizedPush S (Yn (subK j)) (subK j) t ω - K t ω) ω} ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
        let f_j : C(ℝ≥0, ℝ) → ℝ := fun ω ↦
          (supOnIic T (fun t ω ↦ penalizedPush S (Yn (subK j)) (subK j) t ω - K t ω) ω) ^ 2
        have hint_j := hK_diff_int_all (subK j)
        have hsub : {ω | (1 / 2 : ℝ) ^ j ≤
              supOnIic T (fun t ω ↦ penalizedPush S (Yn (subK j)) (subK j) t ω - K t ω) ω} ⊆
            {ω | ENNReal.ofReal (((1 / 2 : ℝ) ^ j) ^ 2) ≤ ENNReal.ofReal (f_j ω)} := by
          intro ω hω; exact ENNReal.ofReal_le_ofReal
            (pow_le_pow_left₀ (by positivity) hω 2)
        have hmark := mul_meas_ge_le_lintegral₀
          (ENNReal.measurable_ofReal.comp_aemeasurable hint_j.aestronglyMeasurable.aemeasurable)
          (ENNReal.ofReal (((1 / 2 : ℝ) ^ j) ^ 2))
        have hlin : ∫⁻ ω, ENNReal.ofReal (f_j ω) ∂wienerMeasure ≤
            ENNReal.ofReal ((1 / 2 : ℝ) ^ (3 * j)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint_j (ae_of_all _ fun _ ↦ sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hNK j (subK j) (hsubK_ge j)).le
        have hmul : ENNReal.ofReal (((1 / 2 : ℝ) ^ j) ^ 2) *
            wienerMeasure {ω | (1 / 2 : ℝ) ^ j ≤
              supOnIic T (fun t ω ↦ penalizedPush S (Yn (subK j)) (subK j) t ω - K t ω) ω} ≤
            ENNReal.ofReal (((1 / 2 : ℝ) ^ j) ^ 2) * ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
          refine ((mul_le_mul' le_rfl (measure_mono hsub)).trans
            (hmark.trans hlin)).trans_eq ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [← pow_mul, ← pow_add]; congr 1; ring
        have hne0 : ENNReal.ofReal (((1 / 2 : ℝ) ^ j) ^ 2) ≠ 0 := by
          rw [ne_eq, ENNReal.ofReal_eq_zero]; push Not; positivity
        exact (ENNReal.mul_le_mul_iff_right hne0 ENNReal.ofReal_ne_top).mp hmul
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hterm_le)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
      exact ENNReal.ofReal_ne_top
    filter_upwards [MeasureTheory.ae_eventually_notMem hK_bc,
      ae_all_iff.mpr hK_cont_n,
      (by filter_upwards [hY_cont,
            MathFin.FilteredIto.driftContinuousMod_continuousOn T ContinuousMap.measurable_eval β,
            wienerItoIntegralProcess_continuousOn T Z] with ω hYc hDc hMc
          exact ((continuousOn_const.sub hYc).sub hDc).add hMc :
        ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ K t ω) (Set.Icc 0 T))]
      with ω hbcω hKnc hKc
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp hbcω
    obtain ⟨J₂, hJ₂⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).eventually (Iio_mem_nhds hε)).exists_forall_of_atTop
    refine eventually_atTop.mpr ⟨max J₁ J₂, fun j hj t ht ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hlt := lt_of_not_ge (hJ₁ j ((le_max_left _ _).trans hj))
    exact (le_supOnIic ht.2 ((hKnc (subK j)).sub hKc)).trans_lt
      (lt_trans hlt (hJ₂ j ((le_max_right _ _).trans hj)))
  -- Assemble `IsReflectedWienerBSDESolution T f ξ S Y Z β Y₀ K`!
  have hobs_all : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, S t ω ≤ Y t ω := by
    have hsub_vlim : Tendsto (fun j ↦
        ∫ ω, (supPosOnIic T (fun t ω ↦ S t ω - Yn j t ω) ω) ^ 2 ∂wienerMeasure)
        atTop (𝓝 0) := hviol_lim
    have hfatou : ∫⁻ ω, ENNReal.ofReal ((supPosOnIic T (fun t ω ↦ S t ω - Y t ω) ω) ^ 2)
        ∂wienerMeasure = 0 := by
      refine le_antisymm ?_ bot_le
      have hlim_v : ∀ᵐ ω ∂wienerMeasure,
          Tendsto (fun n ↦ ENNReal.ofReal ((supPosOnIic T (fun t ω ↦ S t ω - Yn n t ω) ω) ^ 2))
            atTop (𝓝 (ENNReal.ofReal ((supPosOnIic T (fun t ω ↦ S t ω - Y t ω) ω) ^ 2))) := by
        filter_upwards [hY_unif, hS_cont, hY_cont,
          ae_all_iff.mpr fun n ↦ ae_continuousOn_of_bsde_sol (hsol n)] with ω hu hSc hYc hc
        have htend : Tendsto (fun n ↦ supPosOnIic T (fun t ω ↦ S t ω - Yn n t ω) ω)
            atTop (𝓝 (supPosOnIic T (fun t ω ↦ S t ω - Y t ω) ω)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp hu (ε / 2)
            (by linarith)).exists_forall_of_atTop
          refine ⟨N, fun n hn ↦ ?_⟩
          rw [Real.dist_eq, abs_lt]
          have h1 : supPosOnIic T (fun t ω ↦ S t ω - Yn n t ω) ω ≤
              supPosOnIic T (fun t ω ↦ S t ω - Y t ω) ω + ε / 2 := ciSup_le fun t ↦ by
            have hlt := hN n hn t ⟨zero_le, t.property⟩; rw [Real.dist_eq, abs_lt] at hlt
            have hm := le_supPosOnIic (X := fun t ω ↦ S t ω - Y t ω) t.property (hSc.sub hYc)
            have hmx : max (S t ω - Yn n t ω) 0 ≤ max (S t ω - Y t ω) 0 + ε / 2 :=
              max_le (by linarith [le_max_left (S t ω - Y t ω) 0])
                (by linarith [le_max_right (S t ω - Y t ω) 0])
            linarith
          have h2 : supPosOnIic T (fun t ω ↦ S t ω - Y t ω) ω ≤
              supPosOnIic T (fun t ω ↦ S t ω - Yn n t ω) ω + ε / 2 := ciSup_le fun t ↦ by
            have hlt := hN n hn t ⟨zero_le, t.property⟩; rw [Real.dist_eq, abs_lt] at hlt
            have hm := le_supPosOnIic (X := fun t ω ↦ S t ω - Yn n t ω)
              t.property (hSc.sub (hc n))
            have hmx : max (S t ω - Y t ω) 0 ≤ max (S t ω - Yn n t ω) 0 + ε / 2 :=
              max_le (by linarith [le_max_left (S t ω - Yn n t ω) 0])
                (by linarith [le_max_right (S t ω - Yn n t ω) 0])
            linarith
          constructor <;> linarith
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (htend.pow 2)
      have hfl : ∫⁻ ω, liminf (fun n : ℕ ↦
              ENNReal.ofReal ((supPosOnIic T (fun t ω ↦ S t ω - Yn n t ω) ω) ^ 2)) atTop
            ∂wienerMeasure ≤
          liminf (fun n : ℕ ↦ ∫⁻ ω,
            ENNReal.ofReal ((supPosOnIic T (fun t ω ↦ S t ω - Yn n t ω) ω) ^ 2)
            ∂wienerMeasure) atTop :=
        lintegral_liminf_le' fun n ↦
          ENNReal.measurable_ofReal.comp_aemeasurable
            ((supPosOnIic_aestronglyMeasurable (hS_sp.sub (hY_sp n)) (by
              filter_upwards [hS_cont, ae_continuousOn_of_bsde_sol (hsol n)] with ω h1 h2
              exact h1.sub h2)).pow 2).aemeasurable
      have hlhs := lintegral_congr_ae (hlim_v.mono fun ω hω ↦ hω.liminf_eq)
      rw [hlhs] at hfl
      have hrhs0 : liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal
          ((supPosOnIic T (fun t ω ↦ S t ω - Yn n t ω) ω) ^ 2) ∂wienerMeasure) atTop = 0 := by
        have hrew : (fun n ↦ ∫⁻ ω, ENNReal.ofReal
            ((supPosOnIic T (fun t ω ↦ S t ω - Yn n t ω) ω) ^ 2) ∂wienerMeasure) =
            fun n ↦ ENNReal.ofReal
              (∫ ω, (supPosOnIic T (fun t ω ↦ S t ω - Yn n t ω) ω) ^ 2 ∂wienerMeasure) := by
          ext n; exact (ofReal_integral_eq_lintegral_ofReal (hviol_mem n).integrable_sq
            (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
        rw [hrew]
        exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hviol_lim).liminf_eq.trans
          ENNReal.ofReal_zero
      exact hfl.trans_eq hrhs0
    have hmeas_v : AEMeasurable (fun ω ↦ ENNReal.ofReal
        ((supPosOnIic T (fun t ω ↦ S t ω - Y t ω) ω) ^ 2)) wienerMeasure :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((supPosOnIic_aestronglyMeasurable (hS_sp.sub hY_sp_lim) (by
          filter_upwards [hS_cont, hY_cont] with ω h1 h2; exact h1.sub h2)).pow 2).aemeasurable
    have hae0 := (lintegral_eq_zero_iff' hmeas_v).mp hfatou
    filter_upwards [hae0, hS_cont, hY_cont] with ω hω hSc hYc t ht
    have hsq0 : (supPosOnIic T (fun r ω ↦ S r ω - Y r ω) ω) ^ 2 = 0 :=
      le_antisymm (ENNReal.ofReal_eq_zero.mp hω) (sq_nonneg _)
    have h0 : supPosOnIic T (fun r ω ↦ S r ω - Y r ω) ω = 0 := sq_eq_zero_iff.mp hsq0
    have hle := le_supPosOnIic (X := fun r ω ↦ S r ω - Y r ω) ht (hSc.sub hYc)
    rw [h0] at hle
    linarith [le_max_left (S t ω - Y t ω) 0]
  have hK_sol : IsReflectedWienerBSDESolution T f ξ S Y Z β Y₀ K :=
    { init_meas := stronglyMeasurable_const
      init_memLp := memLp_const y₀
      push_zero := by
        filter_upwards [hK_unif_sub] with ω hu
        have hlim := hu.tendsto_at ⟨le_rfl, zero_le⟩
        simp_rw [penalizedPush_zero] at hlim
        exact tendsto_nhds_unique hlim tendsto_const_nhds
      push_mono := by
        filter_upwards [hK_unif_sub, ae_all_iff.mpr hmax_int] with ω hu hi s hs t ht hst
        have hls := hu.tendsto_at hs
        have hlt := hu.tendsto_at ht
        exact le_of_tendsto_of_tendsto hls hlt (Eventually.of_forall fun j ↦
          penalizedPush_mono_of_integrableOn S (Yn (subK j)) (subK j) (hi (subK j)) hs ht hst)
      push_cont := by
        filter_upwards [hY_cont,
          MathFin.FilteredIto.driftContinuousMod_continuousOn T ContinuousMap.measurable_eval β,
          wienerItoIntegralProcess_continuousOn T Z] with ω hYc hDc hMc
        exact ((continuousOn_const.sub hYc).sub hDc).add hMc
      push_adapted := fun t _ ↦
        (((stronglyMeasurable_const.sub (hY_sp_lim.stronglyAdapted t)).sub
          ((driftContinuousMod_isStronglyPredictable
            T ContinuousMap.measurable_eval β).stronglyAdapted t)).add
          ((wienerItoIntegralProcess_predictable T Z).stronglyAdapted t))
      push_memLp := by
        have hDT_mem : MemLp (wienerDriftProcess T β T) 2 wienerMeasure := by
          refine (drift_sup_l2_le β).1.mono'
            (((driftContinuousMod_isStronglyPredictable
              T ContinuousMap.measurable_eval β).stronglyAdapted T).mono
              (wienerFiltration.le T)).aestronglyMeasurable ?_
          filter_upwards
            [MathFin.FilteredIto.driftContinuousMod_continuousOn T ContinuousMap.measurable_eval β]
            with ω hc
          rw [Real.norm_eq_abs]; exact le_supOnIic le_rfl hc
        have hMT_mem : MemLp (wienerItoIntegralProcess T Z T) 2 wienerMeasure :=
          (Lp.memLp (wienerItoIntegralAt T T Z)).ae_eq
            (wienerItoIntegralProcess_modification T Z le_rfl).symm
        exact ((((memLp_const y₀).sub hξ_mem).sub hDT_mem).add hMT_mem).ae_eq
          (hY_term.mono fun ω hω ↦ by
            change (y₀ - ξ ω - wienerDriftProcess T β T ω + wienerItoIntegralProcess T Z T ω) =
              y₀ - Y T ω - wienerDriftProcess T β T ω + wienerItoIntegralProcess T Z T ω
            rw [hω])
      process_eq := ae_of_all _ fun ω t _ ↦ by dsimp only [K]; ring
      driver_ae := hβ_ae
      terminal_ae := hY_term
      obstacle_le := hobs_all
      skorokhod_flat := by
        filter_upwards [hY_unif, hK_unif_sub, hS_cont, hY_cont, ae_all_iff.mpr hmax_int]
          with ω hYu hKu hSc hYc hi s t hst htT hpos
        obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨s, le_rfl, hst⟩
          ((hYc.sub hSc).mono (Set.Icc_subset_Icc zero_le htT))
        have hδ : 0 < Y r₀ ω - S r₀ ω := sub_pos.mpr (hpos r₀ hr₀)
        obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp hYu (Y r₀ ω - S r₀ ω) hδ
          ).exists_forall_of_atTop
        have hev : ∀ᶠ j in atTop,
            penalizedPush S (Yn (subK j)) (subK j) t ω =
            penalizedPush S (Yn (subK j)) (subK j) s ω :=
          (hsubK_lim.eventually (eventually_ge_atTop N)).mono fun j hj ↦
            penalizedPush_flat_of_le S (Yn (subK j)) (subK j) hst
              ((hi (subK j)).mono_set (Set.Ioc_subset_Ioc_right htT)) fun r hr ↦ by
                have h1 := hN (subK j) hj r ⟨zero_le, hr.2.trans htT⟩
                rw [Real.dist_eq, abs_lt] at h1
                have h2 : Y r₀ ω - S r₀ ω ≤ Y r ω - S r ω := hmin hr
                linarith
        have hls := hKu.tendsto_at ⟨zero_le, hst.trans htT⟩
        have hlt := hKu.tendsto_at ⟨zero_le, htT⟩
        exact tendsto_nhds_unique hlt (hls.congr' (hev.mono fun _ h ↦ h.symm)) }
  exact ⟨Y, Z, β, Y₀, K, hK_sol, hY_sp_lim⟩

/-! ### 6. Unconditional reflected BSDE when unpenalized BSDE dominates `S` -/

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

/-! ### 7. Sharpness of terminal compatibility `S_T ≤ ξ` (exact penalized backward ODE) -/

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
   strictly indispensable for continuity of the limiting Skorokhod push `K`!
Adapted from [elkaroui1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite elkaroui1997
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
