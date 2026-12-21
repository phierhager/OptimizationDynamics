/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.GeneratorHJB
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.OptimalControl.Stochastic.TimeDependentDynkin
import OptimizationDynamics.Probability.WienerPathMoments

/-! # Stochastic dynamic programming and verification theorems

This module formalizes topics `16.09` and `16.13`:
- **`16.09` Stochastic dynamic programming principle (`stochastic_dpp_submartingale`,
  `stochastic_dpp_martingale_equality`, `stochastic_dpp_supersolution_of_constant_controls`,
  `stochastic_dpp_implies_hjb`):** cost-to-go Bellman supermartingale monotonicity along admissible
  controls, Bellman martingale identity along HJB-minimizing controls, and derivation of the
  backward stochastic HJB PDE from the two-sided dynamic programming principle.
- **`16.13` Stochastic verification (`stochastic_verification_lower_bound`,
  `stochastic_verification_of_minimizing_control`, `stochastic_verification`):** global
  optimality of HJB-minimizing Lipschitz Markov feedback controls over all strong admissible
  controls and exact identification of the optimal value `V(0, x₀)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace OptimizationDynamics.OptimalControl.Stochastic

open MathFin.ItoIntegralL2 (timeMeasure)
open MathFin.FilteredIto.CommonPredictable (trimMeasureT timeMeasureT)

/-! ### Shared helpers for controlled initial slices, running cost integrability, and shifts -/

private theorem controlled_state_zero_ae {T : ℝ≥0} {b σ : ℝ → ℝ → ℝ} {x₀ : ℝ}
    {u : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsControlledWienerSDESolution T b σ x₀ u X H) :
    ∀ᵐ ω ∂wienerMeasure, X 0 ω = x₀ := by
  filter_upwards [hX.equation, wienerItoIntegralProcess_zero_time T H] with ω heq hint0
  have h0 := heq 0 (zero_le : (0 : ℝ≥0) ≤ T)
  have hint_eq0 : wienerItoIntegralProcess T H 0 ω = 0 := hint0
  change X 0 ω = x₀ + (∫ s in Ioc 0 0, b (X s ω) (u s ω) ∂timeMeasure) +
    wienerItoIntegralProcess T H 0 ω at h0
  rw [Set.Ioc_self 0, MeasureTheory.setIntegral_empty, hint_eq0, add_zero, add_zero] at h0
  exact h0

private theorem controlled_expectation_V0 {T : ℝ≥0} {b σ : ℝ → ℝ → ℝ} {x₀ : ℝ}
    {u : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsControlledWienerSDESolution T b σ x₀ u X H) (V : ℝ → ℝ → ℝ) :
    (∫ ω, V (0 : ℝ) (X 0 ω) ∂wienerMeasure) = V 0 x₀ := by
  have hpt : (fun ω ↦ V 0 (X 0 ω)) =ᵐ[wienerMeasure] fun _ ↦ V 0 x₀ :=
    (controlled_state_zero_ae hX).mono fun _ hω ↦ congrArg (V 0) hω
  rw [integral_congr_ae hpt, integral_const, probReal_univ, one_smul]

private theorem controlled_runningCost_integrable_of_quad {T : ℝ≥0} {U_set : Set ℝ}
    {b σ ℓ : ℝ → ℝ → ℝ} {x₀ Cℓ : ℝ}
    (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hℓ_quad : ∀ x a, |ℓ x a| ≤ Cℓ * (1 + x ^ 2 + a ^ 2))
    (u : WienerAdmissibleControl T U_set)
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsControlledWienerSDESolution T b σ x₀ u.process X H) :
    Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ ℓ (X z.1 z.2) (u.process z.1 z.2))
      ((timeMeasureT T).prod wienerMeasure) := by
  have hX_prod : MemLp (Function.uncurry X) 2 ((timeMeasureT T).prod wienerMeasure) :=
    memLp_of_memLp_trim wienerFiltration.predictable_le_prod hX.memLp
  have hX_sq : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (X z.1 z.2) ^ 2)
      ((timeMeasureT T).prod wienerMeasure) := by
    simpa only [Function.uncurry, Real.norm_eq_abs, sq_abs] using hX_prod.integrable_sq
  have hu_prod : MemLp (Function.uncurry u.process) 2 ((timeMeasureT T).prod wienerMeasure) :=
    memLp_of_memLp_trim wienerFiltration.predictable_le_prod u.memLp
  have hu_sq : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (u.process z.1 z.2) ^ 2)
      ((timeMeasureT T).prod wienerMeasure) := by
    simpa only [Function.uncurry, Real.norm_eq_abs, sq_abs] using hu_prod.integrable_sq
  have hX_meas : Measurable (Function.uncurry X) :=
    hX.predictable.measurable.mono wienerFiltration.predictable_le_prod le_rfl
  have hu_meas : Measurable (Function.uncurry u.process) :=
    u.predictable.measurable.mono wienerFiltration.predictable_le_prod le_rfl
  have hℓ_m : AEStronglyMeasurable
      (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ ℓ (X z.1 z.2) (u.process z.1 z.2))
      ((timeMeasureT T).prod wienerMeasure) :=
    (hℓ_meas.comp (hX_meas.prodMk hu_meas)).aestronglyMeasurable
  refine (((integrable_const |Cℓ|).add (hX_sq.const_mul |Cℓ|)).add
    (hu_sq.const_mul |Cℓ|)).mono' hℓ_m ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  have h1 := (hℓ_quad (X z.1 z.2) (u.process z.1 z.2)).trans
    (mul_le_mul_of_nonneg_right (le_abs_self Cℓ) (by positivity))
  change |ℓ (X z.1 z.2) (u.process z.1 z.2)| ≤
    |Cℓ| + |Cℓ| * X z.1 z.2 ^ 2 + |Cℓ| * u.process z.1 z.2 ^ 2
  linarith

private theorem shifted_value_hasDerivAt_t {V V_t : ℝ → ℝ → ℝ}
    (hVt : ∀ t x : ℝ, HasDerivAt (fun s ↦ V s x) (V_t t x) t) (t₀ : ℝ) :
    ∀ s y : ℝ, HasDerivAt (fun r ↦ V (t₀ + r) y) (V_t (t₀ + s) y) s := by
  intro s y
  have hcomp := (hVt (t₀ + s) y).comp s ((hasDerivAt_id s).const_add t₀)
  simpa only [Function.comp_def, id_eq, mul_one] using hcomp

private theorem shifted_value_bounds {T t₀ : ℝ≥0} (ht₀ : t₀ ≤ T) {F : ℝ → ℝ → ℝ} {C : ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |F t x| ≤ C) :
    ∀ s ∈ Icc (0 : ℝ) (T - t₀ : ℝ≥0), ∀ x : ℝ, |F ((t₀ : ℝ) + s) x| ≤ C := by
  intro s hs x
  have hsub : ((T - t₀ : ℝ≥0) : ℝ) = (T : ℝ) - (t₀ : ℝ) := NNReal.coe_sub ht₀
  exact hC _ ⟨by linarith [t₀.coe_nonneg, hs.1], by linarith [hs.2, hsub]⟩ x

private theorem compact_action_open_cover {U_set : Set ℝ}
    (hUc : IsCompact U_set) (hUne : U_set.Nonempty)
    {obj : (ℝ × ℝ) × ℝ → ℝ} (hobj_cont : Continuous obj)
    {x₀ η : ℝ} (hη : ∀ a ∈ U_set, η / 2 < obj (((0 : ℝ), x₀), a)) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ s : ℝ, |s| < δ → ∀ y : ℝ, |y - x₀| < δ → ∀ a ∈ U_set, η / 2 < obj ((s, y), a) := by
  classical
  have h_rad : ∀ a : ℝ, a ∈ U_set →
      ∃ r : ℝ, 0 < r ∧ ∀ q ∈ Metric.ball (((0 : ℝ), x₀), a) r, η / 2 < obj q := fun a ha ↦
    Metric.isOpen_iff.mp (isOpen_Ioi.preimage hobj_cont) (((0 : ℝ), x₀), a) (hη a ha)
  choose rad hrad_pos hrad_ball using fun a (ha : a ∈ U_set) ↦ h_rad a ha
  let rfn : ℝ → ℝ := fun a ↦ if ha : a ∈ U_set then rad a ha / 2 else 1
  have hrfn_pos : ∀ a, 0 < rfn a := fun a ↦ by
    by_cases ha : a ∈ U_set
    · simp only [rfn, ha, ↓reduceDIte]; exact half_pos (hrad_pos a ha)
    · simp only [rfn, ha, ↓reduceDIte]; exact zero_lt_one
  have h_cov : U_set ⊆ ⋃ a ∈ U_set, Metric.ball a (rfn a) := fun a ha ↦
    Set.mem_biUnion ha (Metric.mem_ball_self (hrfn_pos a))
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hUc.elim_finite_subcover_image
    (fun a _ ↦ Metric.isOpen_ball) h_cov
  let tFin : Finset ℝ := ht_fin.toFinset
  have ht_ne : tFin.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hUne
    obtain ⟨a, ha_t, _⟩ := Set.mem_iUnion₂.mp (ht_cov ha₀)
    exact ⟨a, ht_fin.mem_toFinset.mpr ha_t⟩
  refine ⟨tFin.inf' ht_ne rfn, (Finset.lt_inf'_iff ht_ne).mpr fun a _ ↦ hrfn_pos a, ?_⟩
  intro s hs y hy a' ha'
  obtain ⟨a, ha_t, ha_ball⟩ := Set.mem_iUnion₂.mp (ht_cov ha')
  have ha_fin : a ∈ tFin := ht_fin.mem_toFinset.mpr ha_t
  have ha_U : a ∈ U_set := ht_sub ha_t
  have hδ_le : tFin.inf' ht_ne rfn ≤ rfn a := Finset.inf'_le rfn ha_fin
  have hrfn_eq : rfn a = rad a ha_U / 2 := by simp only [rfn, ha_U, ↓reduceDIte]
  have hrad_half : rfn a < rad a ha_U := by
    rw [hrfn_eq]
    exact half_lt_self (hrad_pos a ha_U)
  have hdist_sy : dist (s, y) ((0 : ℝ), x₀) < rad a ha_U := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · simpa [Real.dist_eq] using lt_of_lt_of_le hs hδ_le |>.trans hrad_half
    · simpa [Real.dist_eq] using lt_of_lt_of_le hy hδ_le |>.trans hrad_half
  have hdist_a : dist a' a < rad a ha_U :=
    (Metric.mem_ball.mp ha_ball).trans hrad_half
  have hdist_q : dist ((s, y), a') (((0 : ℝ), x₀), a) < rad a ha_U := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hdist_sy, hdist_a⟩
  exact hrad_ball a ha_U _ (Metric.mem_ball.mpr hdist_q)

/-! ### 16.09 Stochastic dynamic programming principle -/

/-- **Bellman cost-to-go supermartingale monotonicity (`16.09`).**
If `V` is a `C^{1,2}` supersolution (`V_t + H_HJB ≥ 0`) with bounded partials on `[0, T] × ℝ`,
then along any admissible controlled trajectory `(u, X)` with integrable running cost `ℓ`, the
expected cost-to-go satisfies `E[V(a, X_a)] ≤ E[V(b_t, X_{b_t})] + E[∫_a^{b_t} ℓ(X_r, u_r) dr]`
for every `a ≤ b_t ≤ T`. -/
theorem stochastic_dpp_submartingale {T a b_t : ℝ≥0} (hab : a ≤ b_t) (hbT : b_t ≤ T)
    {b σ ℓ : ℝ → ℝ → ℝ} {x₀ : ℝ} {U_set : Set ℝ}
    (hUc : IsCompact U_set)
    (hb_cont : ∀ x, Continuous (b x)) (hσ_cont : ∀ x, Continuous (σ x))
    (hℓ_cont : ∀ x, Continuous (ℓ x))
    (hb_meas : Measurable (Function.uncurry b))
    {Lb : ℝ≥0} (hb_lip : ∀ a, LipschitzWith Lb (fun x ↦ b x a))
    {Cb : ℝ} (hb_growth : ∀ a, |b 0 a| ≤ Cb * (1 + |a|))
    (u : WienerAdmissibleControl T U_set)
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsControlledWienerSDESolution T b σ x₀ u.process X H)
    (hℓ_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ ℓ (X z.1 z.2) (u.process z.1 z.2))
      ((timeMeasureT T).prod wienerMeasure))
    {V V_t V_x V_xx : ℝ → ℝ → ℝ}
    (hVt : ∀ t x : ℝ, HasDerivAt (fun s ↦ V s x) (V_t t x) t)
    (hVx : ∀ t x : ℝ, HasDerivAt (fun y ↦ V t y) (V_x t x) x)
    (hVxx : ∀ t x : ℝ, HasDerivAt (fun y ↦ V_x t y) (V_xx t x) x)
    (hVtc : Continuous (Function.uncurry V_t))
    (hVxc : Continuous (Function.uncurry V_x))
    (hVxxc : Continuous (Function.uncurry V_xx))
    {C₀ C₁ C₂ : ℝ}
    (hC₀ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_t t x| ≤ C₀)
    (hC₁ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_x t x| ≤ C₁)
    (hC₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_xx t x| ≤ C₂)
    (hHJB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      0 ≤ V_t t x + stochasticHJBHamiltonian b σ ℓ U_set x (V_x t x) (V_xx t x)) :
    (∫ ω, V a (X a ω) ∂wienerMeasure) ≤
      (∫ ω, V b_t (X b_t ω) ∂wienerMeasure) +
        ∫ r in Ioc a b_t, (∫ ω, ℓ (X r ω) (u.process r ω) ∂wienerMeasure) ∂timeMeasure := by
  obtain ⟨_, _, hG, hdyn⟩ := controlled_wiener_dynkin_td_subinterval hab hbT u hX
    hb_meas hb_lip hb_growth hVt hVx hVxx hVtc hVxc hVxxc hC₀ hC₁ hC₂
  have hsubT : (timeMeasure.restrict (Ioc a b_t)).prod wienerMeasure ≤
      (timeMeasureT T).prod wienerMeasure :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc bot_le hbT) le_rfl) le_rfl
  have hℓ_sub : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ ℓ (X z.1 z.2) (u.process z.1 z.2))
      ((timeMeasure.restrict (Ioc a b_t)).prod wienerMeasure) :=
    hℓ_int.mono_measure hsubT
  have hnonneg : 0 ≤ ∫ z : ℝ≥0 × C(ℝ≥0, ℝ),
      ((V_t (z.1 : ℝ) (X z.1 z.2) + controlledGenerator b σ (X z.1 z.2) (u.process z.1 z.2)
        (V_x (z.1 : ℝ) (X z.1 z.2)) (V_xx (z.1 : ℝ) (X z.1 z.2))) +
        ℓ (X z.1 z.2) (u.process z.1 z.2))
      ∂((timeMeasure.restrict (Ioc a b_t)).prod wienerMeasure) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_fst_mem_restrict_prod measurableSet_Ioc] with z hz
    have hzT : (z.1 : ℝ) ∈ Icc (0 : ℝ) T :=
      ⟨z.1.coe_nonneg, NNReal.coe_le_coe.mpr (hz.2.trans hbT)⟩
    have hle := stochasticHJBHamiltonian_le hUc hb_cont hσ_cont hℓ_cont
      (x := X z.1 z.2) (u.mem_constraint z.1 z.2)
      (V_x (z.1 : ℝ) (X z.1 z.2)) (V_xx (z.1 : ℝ) (X z.1 z.2))
    change 0 ≤ _
    linarith [hHJB (z.1 : ℝ) hzT (X z.1 z.2)]
  rw [integral_add hG hℓ_sub, integral_prod _ hG, integral_prod _ hℓ_sub] at hnonneg
  change 0 ≤ (∫ r in Ioc a b_t, (∫ ω, (V_t (r : ℝ) (X r ω) +
      controlledGenerator b σ (X r ω) (u.process r ω)
        (V_x (r : ℝ) (X r ω)) (V_xx (r : ℝ) (X r ω))) ∂wienerMeasure) ∂timeMeasure) +
      ∫ r in Ioc a b_t, (∫ ω, ℓ (X r ω) (u.process r ω) ∂wienerMeasure) ∂timeMeasure at hnonneg
  linarith

/-- **Bellman martingale identity along an HJB-minimizing control (`16.09`).**
When `u` attains `V_t(r, X_r) + ℓ(X_r, u_r) + L^{u_r} V(r, X_r) = 0` almost everywhere on
`[a, b_t] × Ω`, the cost-to-go process is constant in expectation on `[a, b_t]`. -/
theorem stochastic_dpp_martingale_equality {T a b_t : ℝ≥0} (hab : a ≤ b_t) (hbT : b_t ≤ T)
    {b σ ℓ : ℝ → ℝ → ℝ} {x₀ : ℝ} {U_set : Set ℝ}
    (hb_meas : Measurable (Function.uncurry b))
    {Lb : ℝ≥0} (hb_lip : ∀ a, LipschitzWith Lb (fun x ↦ b x a))
    {Cb : ℝ} (hb_growth : ∀ a, |b 0 a| ≤ Cb * (1 + |a|))
    (u : WienerAdmissibleControl T U_set)
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsControlledWienerSDESolution T b σ x₀ u.process X H)
    (hℓ_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ ℓ (X z.1 z.2) (u.process z.1 z.2))
      ((timeMeasureT T).prod wienerMeasure))
    {V V_t V_x V_xx : ℝ → ℝ → ℝ}
    (hVt : ∀ t x : ℝ, HasDerivAt (fun s ↦ V s x) (V_t t x) t)
    (hVx : ∀ t x : ℝ, HasDerivAt (fun y ↦ V t y) (V_x t x) x)
    (hVxx : ∀ t x : ℝ, HasDerivAt (fun y ↦ V_x t y) (V_xx t x) x)
    (hVtc : Continuous (Function.uncurry V_t))
    (hVxc : Continuous (Function.uncurry V_x))
    (hVxxc : Continuous (Function.uncurry V_xx))
    {C₀ C₁ C₂ : ℝ}
    (hC₀ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_t t x| ≤ C₀)
    (hC₁ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_x t x| ≤ C₁)
    (hC₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_xx t x| ≤ C₂)
    (hmin : ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ) ∂((timeMeasureT T).prod wienerMeasure),
      V_t (z.1 : ℝ) (X z.1 z.2) + ℓ (X z.1 z.2) (u.process z.1 z.2) +
        controlledGenerator b σ (X z.1 z.2) (u.process z.1 z.2)
          (V_x (z.1 : ℝ) (X z.1 z.2)) (V_xx (z.1 : ℝ) (X z.1 z.2)) = 0) :
    (∫ ω, V a (X a ω) ∂wienerMeasure) =
      (∫ ω, V b_t (X b_t ω) ∂wienerMeasure) +
        ∫ r in Ioc a b_t, (∫ ω, ℓ (X r ω) (u.process r ω) ∂wienerMeasure) ∂timeMeasure := by
  obtain ⟨_, _, hG, hdyn⟩ := controlled_wiener_dynkin_td_subinterval hab hbT u hX
    hb_meas hb_lip hb_growth hVt hVx hVxx hVtc hVxc hVxxc hC₀ hC₁ hC₂
  have hsubT : (timeMeasure.restrict (Ioc a b_t)).prod wienerMeasure ≤
      (timeMeasureT T).prod wienerMeasure :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc bot_le hbT) le_rfl) le_rfl
  have hℓ_sub : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ ℓ (X z.1 z.2) (u.process z.1 z.2))
      ((timeMeasure.restrict (Ioc a b_t)).prod wienerMeasure) :=
    hℓ_int.mono_measure hsubT
  have hzero : (∫ z : ℝ≥0 × C(ℝ≥0, ℝ),
      ((V_t (z.1 : ℝ) (X z.1 z.2) + controlledGenerator b σ (X z.1 z.2) (u.process z.1 z.2)
        (V_x (z.1 : ℝ) (X z.1 z.2)) (V_xx (z.1 : ℝ) (X z.1 z.2))) +
        ℓ (X z.1 z.2) (u.process z.1 z.2))
      ∂((timeMeasure.restrict (Ioc a b_t)).prod wienerMeasure)) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hmin.filter_mono (ae_mono hsubT)] with z hz
    rw [Pi.zero_apply]
    linarith
  rw [integral_add hG hℓ_sub, integral_prod _ hG, integral_prod _ hℓ_sub] at hzero
  change (∫ r in Ioc a b_t, (∫ ω, (V_t (r : ℝ) (X r ω) +
      controlledGenerator b σ (X r ω) (u.process r ω)
        (V_x (r : ℝ) (X r ω)) (V_xx (r : ℝ) (X r ω))) ∂wienerMeasure) ∂timeMeasure) +
      ∫ r in Ioc a b_t, (∫ ω, ℓ (X r ω) (u.process r ω) ∂wienerMeasure) ∂timeMeasure = 0 at hzero
  linarith

private theorem hjb_lower_bound_at_slice {T : ℝ≥0} (t₀ : ℝ≥0) (ht₀ : t₀ < T) (x₀ a : ℝ)
    {U_set : Set ℝ} (ha : a ∈ U_set) {b σ ℓ : ℝ → ℝ → ℝ}
    (hb_cont : Continuous (Function.uncurry b)) (hσ_cont : Continuous (Function.uncurry σ))
    (hℓ_cont : Continuous (Function.uncurry ℓ))
    {Lb Lσ : ℝ≥0} (hb_lip : ∀ a, LipschitzWith Lb (fun x ↦ b x a))
    (hσ_lip : ∀ a, LipschitzWith Lσ (fun x ↦ σ x a))
    {Cb Cσ Cℓ : ℝ} (hCb : 0 ≤ Cb) (hCσ : 0 ≤ Cσ)
    (hb_growth : ∀ a, |b 0 a| ≤ Cb * (1 + |a|))
    (hσ_growth : ∀ a, |σ 0 a| ≤ Cσ * (1 + |a|))
    (hℓ_quad : ∀ x a, |ℓ x a| ≤ Cℓ * (1 + x ^ 2 + a ^ 2))
    {V V_t V_x V_xx : ℝ → ℝ → ℝ}
    (hVt : ∀ t x : ℝ, HasDerivAt (fun s ↦ V s x) (V_t t x) t)
    (hVx : ∀ t x : ℝ, HasDerivAt (fun y ↦ V t y) (V_x t x) x)
    (hVxx : ∀ t x : ℝ, HasDerivAt (fun y ↦ V_x t y) (V_xx t x) x)
    (hVtc : Continuous (Function.uncurry V_t))
    (hVxc : Continuous (Function.uncurry V_x))
    (hVxxc : Continuous (Function.uncurry V_xx))
    {C₀ C₁ C₂ : ℝ}
    (hC₀ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_t t x| ≤ C₀)
    (hC₁ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_x t x| ≤ C₁)
    (hC₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_xx t x| ≤ C₂)
    (hDPP_sub : ∀ {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
      {H : PredictableL2 wienerMeasure wienerFiltration (T - t₀)},
      IsControlledWienerSDESolution (T - t₀) b σ x₀
        (WienerAdmissibleControl.const (T - t₀) ha).process X H →
      ∀ h ∈ Ioc (0 : ℝ≥0) (T - t₀),
        V (t₀ : ℝ) x₀ ≤ (∫ ω, V ((t₀ : ℝ) + (h : ℝ)) (X h ω) ∂wienerMeasure) +
          ∫ r in Ioc 0 h, (∫ ω, ℓ (X r ω) a ∂wienerMeasure) ∂timeMeasure) :
    0 ≤ V_t (t₀ : ℝ) x₀ + ℓ x₀ a +
      controlledGenerator b σ x₀ a (V_x (t₀ : ℝ) x₀) (V_xx (t₀ : ℝ) x₀) := by
  let T' : ℝ≥0 := T - t₀
  have hT' : 0 < T' := tsub_pos_of_lt ht₀
  let ua := WienerAdmissibleControl.const T' ha
  obtain ⟨X, H, hX, _, _⟩ := exists_unique_controlled_wiener_sde T' hCb hCσ
    hb_cont.measurable hσ_cont.measurable hb_lip hσ_lip hb_growth hσ_growth x₀ ua
  let Vs : ℝ → ℝ → ℝ := fun s y ↦ V ((t₀ : ℝ) + s) y
  let Vs_t : ℝ → ℝ → ℝ := fun s y ↦ V_t ((t₀ : ℝ) + s) y
  let Vs_x : ℝ → ℝ → ℝ := fun s y ↦ V_x ((t₀ : ℝ) + s) y
  let Vs_xx : ℝ → ℝ → ℝ := fun s y ↦ V_xx ((t₀ : ℝ) + s) y
  have hVs_t := shifted_value_hasDerivAt_t hVt (t₀ : ℝ)
  have hVs_x : ∀ s y : ℝ, HasDerivAt (fun z ↦ Vs s z) (Vs_x s y) y :=
    fun s y ↦ hVx ((t₀ : ℝ) + s) y
  have hVs_xx : ∀ s y : ℝ, HasDerivAt (fun z ↦ Vs_x s z) (Vs_xx s y) y :=
    fun s y ↦ hVxx ((t₀ : ℝ) + s) y
  have hshift : Continuous (fun p : ℝ × ℝ ↦ ((t₀ : ℝ) + p.1, p.2)) :=
    (continuous_const.add continuous_fst).prodMk continuous_snd
  have hVs_tc : Continuous (Function.uncurry Vs_t) := hVtc.comp hshift
  have hVs_xc : Continuous (Function.uncurry Vs_x) := hVxc.comp hshift
  have hVs_xxc : Continuous (Function.uncurry Vs_xx) := hVxxc.comp hshift
  have hCs₀ := shifted_value_bounds ht₀.le hC₀
  have hCs₁ := shifted_value_bounds ht₀.le hC₁
  have hCs₂ := shifted_value_bounds ht₀.le hC₂
  obtain ⟨β, _, hpath⟩ := controlled_drift_rep hX ua.predictable
    hb_cont.measurable hb_lip hb_growth ua.memLp
  obtain ⟨hS_memLp, _⟩ := wienerItoProcess_centered_max_l2 T' x₀ β H
  let S : C(ℝ≥0, ℝ) → ℝ := fun ω ↦ ⨆ t : Set.Iic T', |wienerItoProcess T' x₀ β H t ω - x₀|
  have hS_sq_int : Integrable (fun ω ↦ S ω ^ 2) wienerMeasure := hS_memLp.integrable_sq
  let Φ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun r ω ↦
    Vs_t (r : ℝ) (X r ω) + ℓ (X r ω) a +
      controlledGenerator b σ (X r ω) a (Vs_x (r : ℝ) (X r ω)) (Vs_xx (r : ℝ) (X r ω))
  have hIic : (Set.Iic T' : Set ℝ≥0) = Set.Icc 0 T' := by
    ext u; simp [Set.mem_Iic, Set.mem_Icc]
  have h_sup_ae : ∀ r ≤ T', ∀ᵐ ω ∂wienerMeasure, |X r ω - x₀| ≤ S ω := by
    intro r hrT'
    filter_upwards [hpath, wienerItoProcess_continuousOn T' x₀ β H] with ω hp hcont
    rw [hp r hrT']
    have hcont_sub : Continuous fun u : Set.Iic T' ↦ |wienerItoProcess T' x₀ β H u ω - x₀| :=
      ((hcont.comp_continuous continuous_subtype_val fun u ↦ ⟨bot_le, u.property⟩).sub
        continuous_const).abs
    have : CompactSpace (Set.Iic T') := isCompact_iff_compactSpace.mp (hIic ▸ isCompact_Icc)
    exact le_ciSup (isCompact_range hcont_sub).bddAbove ⟨r, hrT'⟩
  let Ka : ℝ := |C₀| + |Cℓ| * (1 + 2 * x₀ ^ 2 + a ^ 2) +
    (|b x₀ a| + (Lb : ℝ) * |x₀|) * |C₁| +
    (2 * |σ x₀ a| ^ 2 + 2 * (Lσ : ℝ) ^ 2 * x₀ ^ 2) * |C₂|
  let Kb : ℝ := 2 * |Cℓ| + (Lb : ℝ) * |C₁| + 2 * (Lσ : ℝ) ^ 2 * |C₂|
  have hKb_nn : 0 ≤ Kb := by positivity
  let dom : C(ℝ≥0, ℝ) → ℝ := fun ω ↦ |Ka| + |C₁| * |(Lb : ℝ)| * S ω + Kb * S ω ^ 2
  have hdom_int : Integrable dom wienerMeasure :=
    ((integrable_const |Ka|).add
      ((hS_memLp.integrable (by norm_num)).const_mul (|C₁| * |(Lb : ℝ)|))).add
      (hS_sq_int.const_mul Kb)
  have hΦ_dom : ∀ r ≤ T', ∀ᵐ ω ∂wienerMeasure, |Φ r ω| ≤ dom ω := by
    intro r hrT'
    filter_upwards [h_sup_ae r hrT'] with ω hω
    have hrIcc : (r : ℝ) ∈ Icc (0 : ℝ) T' := ⟨r.coe_nonneg, NNReal.coe_le_coe.mpr hrT'⟩
    have h0 : |Vs_t (r : ℝ) (X r ω)| ≤ |C₀| := (hCs₀ _ hrIcc _).trans (le_abs_self C₀)
    have hX_sq : (X r ω) ^ 2 ≤ 2 * x₀ ^ 2 + 2 * S ω ^ 2 := by
      have h1 : (X r ω) ^ 2 ≤ 2 * x₀ ^ 2 + 2 * (X r ω - x₀) ^ 2 := by
        nlinarith [sq_nonneg (X r ω - 2 * x₀)]
      have h2 : (X r ω - x₀) ^ 2 ≤ S ω ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hω 2
      linarith
    have hℓ_bd : |ℓ (X r ω) a| ≤ |Cℓ| * (1 + 2 * x₀ ^ 2 + a ^ 2) + 2 * |Cℓ| * S ω ^ 2 := by
      have h1 := (hℓ_quad (X r ω) a).trans
        (mul_le_mul_of_nonneg_right (le_abs_self Cℓ) (by positivity))
      have h2 : |Cℓ| * (1 + (X r ω) ^ 2 + a ^ 2) ≤
          |Cℓ| * (1 + (2 * x₀ ^ 2 + 2 * S ω ^ 2) + a ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg Cℓ)
      linarith
    have hb_bd : |b (X r ω) a| ≤ |b x₀ a| + (Lb : ℝ) * S ω := by
      have hdiff : |b (X r ω) a - b x₀ a| ≤ (Lb : ℝ) * |X r ω - x₀| := by
        simpa [Real.dist_eq] using (hb_lip a).dist_le_mul (X r ω) x₀
      have htr : |b (X r ω) a| ≤ |b x₀ a| + |b (X r ω) a - b x₀ a| := by
        simpa [sub_eq_add_neg, add_comm] using abs_add_le (b (X r ω) a - b x₀ a) (b x₀ a)
      linarith [mul_le_mul_of_nonneg_left hω Lb.coe_nonneg]
    have hσ_bd : σ (X r ω) a ^ 2 ≤ 2 * σ x₀ a ^ 2 + 2 * (Lσ : ℝ) ^ 2 * S ω ^ 2 := by
      have hdiff : |σ (X r ω) a - σ x₀ a| ≤ (Lσ : ℝ) * |X r ω - x₀| := by
        simpa [Real.dist_eq] using (hσ_lip a).dist_le_mul (X r ω) x₀
      have htot : |σ (X r ω) a| ≤ |σ x₀ a| + (Lσ : ℝ) * S ω := by
        have htr : |σ (X r ω) a| ≤ |σ x₀ a| + |σ (X r ω) a - σ x₀ a| := by
          simpa [sub_eq_add_neg, add_comm] using abs_add_le (σ (X r ω) a - σ x₀ a) (σ x₀ a)
        linarith [mul_le_mul_of_nonneg_left hω Lσ.coe_nonneg]
      have hsq : σ (X r ω) a ^ 2 ≤ (|σ x₀ a| + (Lσ : ℝ) * S ω) ^ 2 := by
        rw [← sq_abs (σ (X r ω) a)]
        exact pow_le_pow_left₀ (abs_nonneg _) htot 2
      nlinarith [sq_nonneg (|σ x₀ a| - (Lσ : ℝ) * S ω), sq_abs (σ x₀ a)]
    have hbVx : |b (X r ω) a * Vs_x (r : ℝ) (X r ω)| ≤
        (|b x₀ a| + (Lb : ℝ) * S ω) * |C₁| := by
      rw [abs_mul]
      exact mul_le_mul hb_bd ((hCs₁ _ hrIcc _).trans (le_abs_self C₁))
        (abs_nonneg (Vs_x (r : ℝ) (X r ω))) ((abs_nonneg (b (X r ω) a)).trans hb_bd)
    have hσVxx : |1 / 2 * (σ (X r ω) a ^ 2 * Vs_xx (r : ℝ) (X r ω))| ≤
        (2 * σ x₀ a ^ 2 + 2 * (Lσ : ℝ) ^ 2 * S ω ^ 2) * |C₂| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_mul,
        abs_of_nonneg (sq_nonneg (σ (X r ω) a))]
      have h1 : σ (X r ω) a ^ 2 * |Vs_xx (r : ℝ) (X r ω)| ≤
          (2 * σ x₀ a ^ 2 + 2 * (Lσ : ℝ) ^ 2 * S ω ^ 2) * |C₂| :=
        mul_le_mul hσ_bd ((hCs₂ _ hrIcc _).trans (le_abs_self C₂))
          (abs_nonneg (Vs_xx (r : ℝ) (X r ω))) (by positivity)
      have hnn : 0 ≤ (2 * σ x₀ a ^ 2 + 2 * (Lσ : ℝ) ^ 2 * S ω ^ 2) * |C₂| := by positivity
      linarith
    have hΦ_abs : |Φ r ω| ≤ |Vs_t (r : ℝ) (X r ω)| + |ℓ (X r ω) a| +
        (|b (X r ω) a * Vs_x (r : ℝ) (X r ω)| +
          |1 / 2 * (σ (X r ω) a ^ 2 * Vs_xx (r : ℝ) (X r ω))|) := by
      dsimp only [Φ, controlledGenerator]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
    have hLb_abs : |C₁| * |(Lb : ℝ)| = (Lb : ℝ) * |C₁| := by
      rw [abs_of_nonneg Lb.coe_nonneg, mul_comm]
    have hx0_nn : 0 ≤ (Lb : ℝ) * |x₀| * |C₁| := by positivity
    have hσx_nn : 0 ≤ 2 * (Lσ : ℝ) ^ 2 * x₀ ^ 2 * |C₂| := by positivity
    have hσ_sq : σ x₀ a ^ 2 = |σ x₀ a| ^ 2 := (sq_abs _).symm
    rw [hσ_sq] at hσVxx
    have h_sum_le : |Φ r ω| ≤ Ka + |C₁| * |(Lb : ℝ)| * S ω + Kb * S ω ^ 2 := by
      have h1 : |b (X r ω) a * Vs_x (r : ℝ) (X r ω)| ≤
          (|b x₀ a| + (Lb : ℝ) * |x₀|) * |C₁| + |C₁| * |(Lb : ℝ)| * S ω := by
        calc
          |b (X r ω) a * Vs_x (r : ℝ) (X r ω)|
              ≤ (|b x₀ a| + (Lb : ℝ) * S ω) * |C₁| := hbVx
          _ = |b x₀ a| * |C₁| + (Lb : ℝ) * |C₁| * S ω := by ring
          _ ≤ |b x₀ a| * |C₁| + (Lb : ℝ) * |x₀| * |C₁| + (Lb : ℝ) * |C₁| * S ω := by linarith
          _ = (|b x₀ a| + (Lb : ℝ) * |x₀|) * |C₁| + |C₁| * |(Lb : ℝ)| * S ω := by
              rw [hLb_abs]; ring
      have h2 : |1 / 2 * (σ (X r ω) a ^ 2 * Vs_xx (r : ℝ) (X r ω))| ≤
          (2 * |σ x₀ a| ^ 2 + 2 * (Lσ : ℝ) ^ 2 * x₀ ^ 2) * |C₂| +
            2 * (Lσ : ℝ) ^ 2 * |C₂| * S ω ^ 2 := by
        calc
          |1 / 2 * (σ (X r ω) a ^ 2 * Vs_xx (r : ℝ) (X r ω))|
              ≤ (2 * |σ x₀ a| ^ 2 + 2 * (Lσ : ℝ) ^ 2 * S ω ^ 2) * |C₂| := hσVxx
          _ = 2 * |σ x₀ a| ^ 2 * |C₂| + 2 * (Lσ : ℝ) ^ 2 * |C₂| * S ω ^ 2 := by ring
          _ ≤ (2 * |σ x₀ a| ^ 2 + 2 * (Lσ : ℝ) ^ 2 * x₀ ^ 2) * |C₂| +
                2 * (Lσ : ℝ) ^ 2 * |C₂| * S ω ^ 2 := by
              have : 2 * |σ x₀ a| ^ 2 * |C₂| ≤
                  (2 * |σ x₀ a| ^ 2 + 2 * (Lσ : ℝ) ^ 2 * x₀ ^ 2) * |C₂| := by
                nlinarith [hσx_nn]
              linarith
      have hKb_eq : Kb * S ω ^ 2 = 2 * |Cℓ| * S ω ^ 2 + (Lb : ℝ) * |C₁| * S ω ^ 2 +
          2 * (Lσ : ℝ) ^ 2 * |C₂| * S ω ^ 2 := by
        dsimp only [Kb]; ring
      have hLbS2_nn : 0 ≤ (Lb : ℝ) * |C₁| * S ω ^ 2 := by positivity
      dsimp only [Ka]
      linarith
    exact h_sum_le.trans (by
      dsimp only [dom]
      linarith [le_abs_self Ka])
  let F : ℝ≥0 → ℝ := fun r ↦ ∫ ω, Φ r ω ∂wienerMeasure
  have hΦ_int : ∀ r ≤ T', Integrable (Φ r) wienerMeasure := by
    intro r hrT'
    refine hdom_int.mono' ?_ ?_
    · have hXr : Measurable (fun ω ↦ X r ω) :=
        ((hX.predictable.stronglyAdapted r).mono (wienerFiltration.le r)).measurable
      have hm1 : Measurable (fun ω ↦ Vs_t (r : ℝ) (X r ω)) :=
        (hVs_tc.comp (continuous_const.prodMk continuous_id)).measurable.comp hXr
      have hm2 : Measurable (fun ω ↦ ℓ (X r ω) a) :=
        (hℓ_cont.comp (continuous_id.prodMk continuous_const)).measurable.comp hXr
      have hm3 : Measurable (fun ω ↦ b (X r ω) a * Vs_x (r : ℝ) (X r ω)) :=
        ((hb_cont.comp (continuous_id.prodMk continuous_const)).measurable.comp hXr).mul
          ((hVs_xc.comp (continuous_const.prodMk continuous_id)).measurable.comp hXr)
      have hm4 : Measurable (fun ω ↦ 1 / 2 * (σ (X r ω) a ^ 2 * Vs_xx (r : ℝ) (X r ω))) :=
        measurable_const.mul
          ((((hσ_cont.comp (continuous_id.prodMk continuous_const)).measurable.comp hXr).pow_const
            2).mul ((hVs_xxc.comp (continuous_const.prodMk continuous_id)).measurable.comp hXr))
      exact (hm1.add hm2 |>.add (hm3.add hm4)).aestronglyMeasurable
    · filter_upwards [hΦ_dom r hrT'] with ω hω
      rwa [Real.norm_eq_abs]
  have hX0_ae := controlled_state_zero_ae hX
  have hF0 : F 0 = V_t (t₀ : ℝ) x₀ + ℓ x₀ a +
      controlledGenerator b σ x₀ a (V_x (t₀ : ℝ) x₀) (V_xx (t₀ : ℝ) x₀) := by
    have hpt0 : Φ 0 =ᵐ[wienerMeasure] fun _ ↦
        V_t (t₀ : ℝ) x₀ + ℓ x₀ a +
          controlledGenerator b σ x₀ a (V_x (t₀ : ℝ) x₀) (V_xx (t₀ : ℝ) x₀) :=
      hX0_ae.mono fun ω hω ↦ by simp [Φ, Vs_t, Vs_x, Vs_xx, hω]
    rw [show F 0 = ∫ ω, Φ 0 ω ∂wienerMeasure from rfl, integral_congr_ae hpt0,
      integral_const, probReal_univ, one_smul]
  have hℓ_T' := controlled_runningCost_integrable_of_quad hℓ_cont.measurable hℓ_quad ua hX
  have hF_nonneg_and_int : ∀ h ∈ Ioc (0 : ℝ≥0) T',
      IntegrableOn F (Ioc 0 h) timeMeasure ∧ 0 ≤ ∫ r in Ioc 0 h, F r ∂timeMeasure := by
    intro h hh
    obtain ⟨_, _, hG, hdyn⟩ := controlled_wiener_dynkin_td_subinterval
      (zero_le : (0 : ℝ≥0) ≤ h) hh.2 ua hX hb_cont.measurable hb_lip hb_growth
      hVs_t hVs_x hVs_xx hVs_tc hVs_xc hVs_xxc hCs₀ hCs₁ hCs₂
    have hdyn0 := hDPP_sub hX h hh
    have hV0 := controlled_expectation_V0 hX Vs
    have hsub_sum : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Φ z.1 z.2) =
        fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
          (Vs_t (z.1 : ℝ) (X z.1 z.2) + controlledGenerator b σ (X z.1 z.2) a
            (Vs_x (z.1 : ℝ) (X z.1 z.2)) (Vs_xx (z.1 : ℝ) (X z.1 z.2))) +
          ℓ (X z.1 z.2) a := by
      ext z; dsimp only [Φ, ua, WienerAdmissibleControl.const]; ring
    have hG' : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        Vs_t (z.1 : ℝ) (X z.1 z.2) + controlledGenerator b σ (X z.1 z.2) a
          (Vs_x (z.1 : ℝ) (X z.1 z.2)) (Vs_xx (z.1 : ℝ) (X z.1 z.2)))
        ((timeMeasure.restrict (Ioc 0 h)).prod wienerMeasure) := by
      simpa only [ua, WienerAdmissibleControl.const] using hG
    have h_ell_h : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ ℓ (X z.1 z.2) a)
        ((timeMeasure.restrict (Ioc 0 h)).prod wienerMeasure) := by
      have h1 := hℓ_T'.mono_measure (Measure.prod_mono
        (Measure.restrict_mono (Ioc_subset_Ioc_right hh.2) le_rfl) le_rfl)
      simpa only [ua, WienerAdmissibleControl.const] using h1
    have hΦ_prod : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Φ z.1 z.2)
        ((timeMeasure.restrict (Ioc 0 h)).prod wienerMeasure) := by
      rw [hsub_sum]
      exact hG'.add h_ell_h
    have h_swap := integral_prod (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Φ z.1 z.2) hΦ_prod
    have h_rhs_sum : (∫ z : ℝ≥0 × C(ℝ≥0, ℝ), Φ z.1 z.2
        ∂((timeMeasure.restrict (Ioc 0 h)).prod wienerMeasure)) =
        (∫ r in Ioc 0 h, ∫ ω, (Vs_t (r : ℝ) (X r ω) + controlledGenerator b σ (X r ω) a
          (Vs_x (r : ℝ) (X r ω)) (Vs_xx (r : ℝ) (X r ω))) ∂wienerMeasure ∂timeMeasure) +
        ∫ r in Ioc 0 h, ∫ ω, ℓ (X r ω) a ∂wienerMeasure ∂timeMeasure := by
      rw [hsub_sum, integral_add hG' h_ell_h, integral_prod _ hG', integral_prod _ h_ell_h]
    have hV_shift_0 : Vs 0 x₀ = V (t₀ : ℝ) x₀ := by simp [Vs]
    have hdyn' : (∫ ω, V ((t₀ : ℝ) + (h : ℝ)) (X h ω) ∂wienerMeasure) - V (t₀ : ℝ) x₀ =
        ∫ r in Ioc 0 h, ∫ ω, (Vs_t (r : ℝ) (X r ω) + controlledGenerator b σ (X r ω) a
          (Vs_x (r : ℝ) (X r ω)) (Vs_xx (r : ℝ) (X r ω))) ∂wienerMeasure ∂timeMeasure := by
      have h0 : (∫ ω, Vs ((0 : ℝ≥0) : ℝ) (X 0 ω) ∂wienerMeasure) = V (t₀ : ℝ) x₀ := by
        simpa only [NNReal.coe_zero, hV_shift_0] using hV0
      simpa only [Vs, h0, ua, WienerAdmissibleControl.const] using hdyn
    have hF_eq : (∫ r in Ioc 0 h, F r ∂timeMeasure) =
        (∫ ω, V ((t₀ : ℝ) + (h : ℝ)) (X h ω) ∂wienerMeasure) - V (t₀ : ℝ) x₀ +
          ∫ r in Ioc 0 h, ∫ ω, ℓ (X r ω) a ∂wienerMeasure ∂timeMeasure := by
      change (∫ r in Ioc 0 h, ∫ ω, Φ r ω ∂wienerMeasure ∂timeMeasure) = _
      rw [← h_swap, h_rhs_sum, ← hdyn']
    refine ⟨hΦ_prod.integral_prod_left, ?_⟩
    linarith
  have hF_rc : Tendsto F (𝓝[>] (0 : ℝ≥0)) (𝓝 (F 0)) := by
    rw [tendsto_iff_seq_tendsto]
    intro r hr_tend
    have hr_base : Tendsto r atTop (𝓝 (0 : ℝ≥0)) := (tendsto_nhdsWithin_iff.mp hr_tend).1
    have hr_ev : ∀ᶠ n in atTop, r n ≤ T' :=
      (hr_base.eventually (Iio_mem_nhds hT')).mono fun _ hn ↦ hn.le
    let r' : ℕ → ℝ≥0 := fun n ↦ min (r n) T'
    have hr'_le : ∀ n, r' n ≤ T' := fun n ↦ min_le_right _ _
    have hr'_eq : ∀ᶠ n in atTop, r' n = r n := hr_ev.mono fun n hn ↦ min_eq_left hn
    have hF_eq_ev : ∀ᶠ n in atTop, F (r' n) = F (r n) := hr'_eq.mono fun n hn ↦ congrArg F hn
    have hr'_tend : Tendsto r' atTop (𝓝 (0 : ℝ≥0)) :=
      hr_base.congr' (hr'_eq.mono fun _ hn ↦ hn.symm)
    have h_coe_tend : Tendsto (fun n ↦ (r' n : ℝ)) atTop (𝓝 0) := by
      have h1 := NNReal.continuous_coe.continuousAt.tendsto.comp hr'_tend
      simpa only [Function.comp_def, NNReal.coe_zero] using h1
    have hr'_pt : ∀ᵐ ω ∂wienerMeasure, Tendsto (fun n ↦ Φ (r' n) ω) atTop (𝓝 (Φ 0 ω)) := by
      filter_upwards [hpath, wienerItoProcess_continuousOn T' x₀ β H, hX0_ae] with ω hp hcont _
      have hX_tend : Tendsto (fun n ↦ X (r' n) ω) atTop (𝓝 (X 0 ω)) := by
        have h_sub : ∀ n, r' n ∈ Icc (0 : ℝ≥0) T' := fun n ↦ ⟨bot_le, hr'_le n⟩
        have h_ito_tend : Tendsto (fun n ↦ wienerItoProcess T' x₀ β H (r' n) ω) atTop
            (𝓝 (wienerItoProcess T' x₀ β H 0 ω)) :=
          (hcont 0 ⟨bot_le, bot_le⟩).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr'_tend
              (Eventually.of_forall h_sub))
        have heq_all : (fun n ↦ X (r' n) ω) = fun n ↦ wienerItoProcess T' x₀ β H (r' n) ω := by
          ext n; exact hp (r' n) (hr'_le n)
        rw [hp 0 bot_le, heq_all]
        exact h_ito_tend
      have hΦ_cont : Continuous fun p : ℝ × ℝ ↦
          Vs_t p.1 p.2 + ℓ p.2 a +
            controlledGenerator b σ p.2 a (Vs_x p.1 p.2) (Vs_xx p.1 p.2) := by
        dsimp only [controlledGenerator]
        have hℓ_p : Continuous fun p : ℝ × ℝ ↦ ℓ p.2 a :=
          (hℓ_cont.comp (continuous_id.prodMk continuous_const)).comp continuous_snd
        have hb_p : Continuous fun p : ℝ × ℝ ↦ b p.2 a :=
          (hb_cont.comp (continuous_id.prodMk continuous_const)).comp continuous_snd
        have hσ_p : Continuous fun p : ℝ × ℝ ↦ σ p.2 a :=
          (hσ_cont.comp (continuous_id.prodMk continuous_const)).comp continuous_snd
        exact (hVs_tc.add hℓ_p).add ((hb_p.mul hVs_xc).add
          (continuous_const.mul ((hσ_p.pow 2).mul hVs_xxc)))
      have h_lim := (hΦ_cont.continuousAt (x := ((0 : ℝ), X 0 ω))).tendsto.comp
        (h_coe_tend.prodMk_nhds hX_tend)
      simpa only [Φ, NNReal.coe_zero, Function.comp_def] using h_lim
    have htend' := tendsto_integral_of_dominated_convergence dom
      (fun n ↦ (hΦ_int (r' n) (hr'_le n)).aestronglyMeasurable) hdom_int
      (fun n ↦ (hΦ_dom (r' n) (hr'_le n)).mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h)
      hr'_pt
    exact htend'.congr' hF_eq_ev
  by_contra hneg
  push Not at hneg
  rw [← hF0] at hneg
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ≥0), F r < F 0 / 2 := hF_rc (Iio_mem_nhds (by linarith))
  obtain ⟨u, hu0, hu_ball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  let h : ℝ≥0 := min ⟨u / 2, (half_pos hu0).le⟩ T'
  have hh0 : 0 < h := lt_min (half_pos hu0) hT'
  have hhT' : h ≤ T' := min_le_right _ _
  have hh_lt : ∀ r ∈ Ioc (0 : ℝ≥0) h, F r < F 0 / 2 := by
    intro r hr
    have hdist : dist r 0 < u := by
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg r.coe_nonneg]
      have h1 : (r : ℝ) ≤ (⟨u / 2, (half_pos hu0).le⟩ : ℝ≥0) :=
        NNReal.coe_le_coe.mpr (hr.2.trans (min_le_left _ _))
      exact h1.trans_lt (half_lt_self hu0)
    exact hu_ball hdist hr.1
  obtain ⟨h_int_F, h_nonneg_F⟩ := hF_nonneg_and_int h ⟨hh0, hhT'⟩
  have : IsFiniteMeasure (timeMeasure.restrict (Ioc 0 h)) :=
    ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
        exact ENNReal.ofReal_lt_top⟩
  have h_le_half : (∫ r in Ioc 0 h, F r ∂timeMeasure) ≤
      ∫ _ in Ioc 0 h, (F 0 / 2) ∂timeMeasure :=
    setIntegral_mono_on h_int_F (integrable_const (F 0 / 2)) measurableSet_Ioc
      fun r hr ↦ (hh_lt r hr).le
  have h_val : (∫ _ in Ioc 0 h, (F 0 / 2) ∂timeMeasure) = (h : ℝ) * (F 0 / 2) := by
    rw [timeMeasure_integral_Ioc 0 h (fun _ ↦ F 0 / 2), NNReal.coe_zero,
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (NNReal.coe_nonneg h),
      sub_zero]
  have hh_pos : (0 : ℝ) < (h : ℝ) := NNReal.coe_pos.mpr hh0
  have h_strict : (h : ℝ) * (F 0 / 2) < 0 := mul_neg_of_pos_of_neg hh_pos (by linarith)
  linarith

/-- **16.09 Constant-control DPP implies the HJB supersolution inequality.**
Whenever `V(t, x)` satisfies the Bellman sub-optimality inequality along restarted constant-control
SDE trajectories for every `a ∈ U_set`, `V` satisfies `0 ≤ V_t + H_HJB` on `[0, T] × ℝ`. -/
theorem stochastic_dpp_supersolution_of_constant_controls {T : ℝ≥0} (hT : 0 < T)
    {b σ ℓ : ℝ → ℝ → ℝ} {U_set : Set ℝ}
    (hUne : U_set.Nonempty)
    (hb_cont : Continuous (Function.uncurry b)) (hσ_cont : Continuous (Function.uncurry σ))
    (hℓ_cont : Continuous (Function.uncurry ℓ))
    {Lb Lσ : ℝ≥0} (hb_lip : ∀ a, LipschitzWith Lb (fun x ↦ b x a))
    (hσ_lip : ∀ a, LipschitzWith Lσ (fun x ↦ σ x a))
    {Cb Cσ Cℓ : ℝ} (hCb : 0 ≤ Cb) (hCσ : 0 ≤ Cσ)
    (hb_growth : ∀ a, |b 0 a| ≤ Cb * (1 + |a|))
    (hσ_growth : ∀ a, |σ 0 a| ≤ Cσ * (1 + |a|))
    (hℓ_quad : ∀ x a, |ℓ x a| ≤ Cℓ * (1 + x ^ 2 + a ^ 2))
    {V V_t V_x V_xx : ℝ → ℝ → ℝ}
    (hVt : ∀ t x : ℝ, HasDerivAt (fun s ↦ V s x) (V_t t x) t)
    (hVx : ∀ t x : ℝ, HasDerivAt (fun y ↦ V t y) (V_x t x) x)
    (hVxx : ∀ t x : ℝ, HasDerivAt (fun y ↦ V_x t y) (V_xx t x) x)
    (hVtc : Continuous (Function.uncurry V_t))
    (hVxc : Continuous (Function.uncurry V_x))
    (hVxxc : Continuous (Function.uncurry V_xx))
    {C₀ C₁ C₂ : ℝ}
    (hC₀ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_t t x| ≤ C₀)
    (hC₁ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_x t x| ≤ C₁)
    (hC₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_xx t x| ≤ C₂)
    (hDPP_sub : ∀ (t₀ : ℝ≥0), t₀ < T → ∀ (x₀ : ℝ) {a : ℝ} (ha : a ∈ U_set),
      ∀ {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration (T - t₀)},
      IsControlledWienerSDESolution (T - t₀) b σ x₀
        (WienerAdmissibleControl.const (T - t₀) ha).process X H →
      ∀ h ∈ Ioc (0 : ℝ≥0) (T - t₀),
        V (t₀ : ℝ) x₀ ≤ (∫ ω, V ((t₀ : ℝ) + (h : ℝ)) (X h ω) ∂wienerMeasure) +
          ∫ r in Ioc 0 h, (∫ ω, ℓ (X r ω) a ∂wienerMeasure) ∂timeMeasure) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      0 ≤ V_t t x + stochasticHJBHamiltonian b σ ℓ U_set x (V_x t x) (V_xx t x) := by
  have h_open : ∀ t₀ : ℝ≥0, t₀ < T → ∀ x₀ : ℝ, ∀ a ∈ U_set,
      0 ≤ V_t (t₀ : ℝ) x₀ + ℓ x₀ a +
        controlledGenerator b σ x₀ a (V_x (t₀ : ℝ) x₀) (V_xx (t₀ : ℝ) x₀) :=
    fun t₀ ht₀ x₀ a ha ↦ hjb_lower_bound_at_slice t₀ ht₀ x₀ a ha hb_cont hσ_cont hℓ_cont
      hb_lip hσ_lip hCb hCσ hb_growth hσ_growth hℓ_quad hVt hVx hVxx hVtc hVxc hVxxc
      hC₀ hC₁ hC₂ (hDPP_sub t₀ ht₀ x₀ ha)
  intro t ht x
  by_cases ht_lt : t < (T : ℝ)
  · let t₀ : ℝ≥0 := ⟨t, ht.1⟩
    have hle_sInf : -V_t t x ≤ sInf ((fun a ↦ ℓ x a +
        controlledGenerator b σ x a (V_x t x) (V_xx t x)) '' U_set) := by
      refine le_csInf (hUne.image _) ?_
      rintro y ⟨a, ha, rfl⟩
      have h_a := h_open t₀ (NNReal.coe_lt_coe.mp ht_lt) x a ha
      rw [show (t₀ : ℝ) = t from rfl] at h_a
      linarith
    change 0 ≤ V_t t x + sInf ((fun a ↦ ℓ x a +
      controlledGenerator b σ x a (V_x t x) (V_xx t x)) '' U_set)
    linarith
  · have ht_eq : t = (T : ℝ) := le_antisymm ht.2 (not_lt.mp ht_lt)
    subst ht_eq
    have h_open_all : ∀ a ∈ U_set, 0 ≤ V_t (T : ℝ) x + ℓ x a +
        controlledGenerator b σ x a (V_x (T : ℝ) x) (V_xx (T : ℝ) x) := by
      intro a ha
      let tSeq : ℕ → ℝ≥0 := fun n ↦ T * ((n : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0))
      have ht_lt_seq : ∀ n, tSeq n < T := fun n ↦ by
        have hfrac : ((n : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) < 1 := by
          rw [div_lt_one (by positivity)]
          norm_cast; omega
        simpa [tSeq] using mul_lt_of_lt_one_right hT hfrac
      have ht_coe_tend : Tendsto (fun n : ℕ ↦ (tSeq n : ℝ)) atTop (𝓝 (T : ℝ)) := by
        have heq : (fun n : ℕ ↦ (tSeq n : ℝ)) =
            fun n : ℕ ↦ (T : ℝ) * (1 - 1 / ((n : ℝ) + 1)) := by
          ext n
          simp only [tSeq, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast]
          push_cast
          have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hpos]
          ring
        rw [heq]
        have hfrac_tend : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
          simpa using
            (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.mul hfrac_tend
      have h_lim_fn : Tendsto (fun n ↦ V_t (tSeq n : ℝ) x + ℓ x a +
          controlledGenerator b σ x a (V_x (tSeq n : ℝ) x) (V_xx (tSeq n : ℝ) x)) atTop
          (𝓝 (V_t (T : ℝ) x + ℓ x a +
            controlledGenerator b σ x a (V_x (T : ℝ) x) (V_xx (T : ℝ) x))) := by
        dsimp only [controlledGenerator]
        have h1 : Tendsto (fun n ↦ V_t (tSeq n : ℝ) x) atTop (𝓝 (V_t (T : ℝ) x)) := by
          simpa only [Function.comp_def, Function.uncurry, id_eq] using
            (hVtc.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp
              ht_coe_tend
        have h2 : Tendsto (fun n ↦ V_x (tSeq n : ℝ) x) atTop (𝓝 (V_x (T : ℝ) x)) := by
          simpa only [Function.comp_def, Function.uncurry, id_eq] using
            (hVxc.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp
              ht_coe_tend
        have h3 : Tendsto (fun n ↦ V_xx (tSeq n : ℝ) x) atTop (𝓝 (V_xx (T : ℝ) x)) := by
          simpa only [Function.comp_def, Function.uncurry, id_eq] using
            (hVxxc.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp
              ht_coe_tend
        exact (h1.add tendsto_const_nhds).add
          ((tendsto_const_nhds.mul h2).add (tendsto_const_nhds.mul (tendsto_const_nhds.mul h3)))
      exact ge_of_tendsto h_lim_fn (Eventually.of_forall fun n ↦
        h_open (tSeq n) (ht_lt_seq n) x a ha)
    have hle_sInf : -V_t (T : ℝ) x ≤ sInf ((fun a ↦ ℓ x a +
        controlledGenerator b σ x a (V_x (T : ℝ) x) (V_xx (T : ℝ) x)) '' U_set) := by
      refine le_csInf (hUne.image _) ?_
      rintro y ⟨a, ha, rfl⟩
      linarith [h_open_all a ha]
    change 0 ≤ V_t (T : ℝ) x + sInf ((fun a ↦ ℓ x a +
      controlledGenerator b σ x a (V_x (T : ℝ) x) (V_xx (T : ℝ) x)) '' U_set)
    linarith

private theorem hjb_upper_bound_at_slice {T : ℝ≥0} (t₀ : ℝ≥0) (ht₀ : t₀ < T) (x₀ : ℝ)
    {b σ ℓ : ℝ → ℝ → ℝ} {U_set : Set ℝ} {R : ℝ}
    (hUc : IsCompact U_set) (hUne : U_set.Nonempty) (hUb : ∀ a ∈ U_set, |a| ≤ R)
    (hb_cont : Continuous (Function.uncurry b)) (hσ_cont : Continuous (Function.uncurry σ))
    (hℓ_cont : Continuous (Function.uncurry ℓ))
    {Lb : ℝ≥0} (hb_lip : ∀ a, LipschitzWith Lb (fun x ↦ b x a))
    {Cb Cσ Cℓ : ℝ} (hb_growth : ∀ a, |b 0 a| ≤ Cb * (1 + |a|))
    (hσ_bdd : ∀ x a, |σ x a| ≤ Cσ) (hℓ_lin : ∀ x a, |ℓ x a| ≤ Cℓ * (1 + |x| + |a|))
    (hℓ_quad : ∀ x a, |ℓ x a| ≤ (2 * |Cℓ|) * (1 + x ^ 2 + a ^ 2))
    {V V_t V_x V_xx : ℝ → ℝ → ℝ}
    (hVt : ∀ t x : ℝ, HasDerivAt (fun s ↦ V s x) (V_t t x) t)
    (hVx : ∀ t x : ℝ, HasDerivAt (fun y ↦ V t y) (V_x t x) x)
    (hVxx : ∀ t x : ℝ, HasDerivAt (fun y ↦ V_x t y) (V_xx t x) x)
    (hVtc : Continuous (Function.uncurry V_t))
    (hVxc : Continuous (Function.uncurry V_x))
    (hVxxc : Continuous (Function.uncurry V_xx))
    {C₀ C₁ C₂ : ℝ}
    (hC₀ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_t t x| ≤ C₀)
    (hC₁ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_x t x| ≤ C₁)
    (hC₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_xx t x| ≤ C₂)
    (hDPP_inf : ∀ (ε : ℝ), 0 < ε → ∀ h ∈ Ioc (0 : ℝ≥0) (T - t₀),
      ∃ (u : WienerAdmissibleControl (T - t₀) U_set) (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ)
        (H : PredictableL2 wienerMeasure wienerFiltration (T - t₀)),
        IsControlledWienerSDESolution (T - t₀) b σ x₀ u.process X H ∧
        (∫ ω, V ((t₀ : ℝ) + (h : ℝ)) (X h ω) ∂wienerMeasure) +
          (∫ r in Ioc 0 h, (∫ ω, ℓ (X r ω) (u.process r ω) ∂wienerMeasure) ∂timeMeasure) ≤
            V (t₀ : ℝ) x₀ + ε * (h : ℝ)) :
    V_t (t₀ : ℝ) x₀ + stochasticHJBHamiltonian b σ ℓ U_set x₀ (V_x (t₀ : ℝ) x₀)
      (V_xx (t₀ : ℝ) x₀) ≤ 0 := by
  by_contra hpos
  push Not at hpos
  let T' : ℝ≥0 := T - t₀
  have hT' : 0 < T' := tsub_pos_of_lt ht₀
  let η : ℝ := V_t (t₀ : ℝ) x₀ +
    stochasticHJBHamiltonian b σ ℓ U_set x₀ (V_x (t₀ : ℝ) x₀) (V_xx (t₀ : ℝ) x₀)
  have hη : 0 < η := hpos
  let Vs : ℝ → ℝ → ℝ := fun s y ↦ V ((t₀ : ℝ) + s) y
  let Vs_t : ℝ → ℝ → ℝ := fun s y ↦ V_t ((t₀ : ℝ) + s) y
  let Vs_x : ℝ → ℝ → ℝ := fun s y ↦ V_x ((t₀ : ℝ) + s) y
  let Vs_xx : ℝ → ℝ → ℝ := fun s y ↦ V_xx ((t₀ : ℝ) + s) y
  have hVs_t := shifted_value_hasDerivAt_t hVt (t₀ : ℝ)
  have hVs_x : ∀ s y : ℝ, HasDerivAt (fun z ↦ Vs s z) (Vs_x s y) y :=
    fun s y ↦ hVx ((t₀ : ℝ) + s) y
  have hVs_xx : ∀ s y : ℝ, HasDerivAt (fun z ↦ Vs_x s z) (Vs_xx s y) y :=
    fun s y ↦ hVxx ((t₀ : ℝ) + s) y
  have hshift : Continuous (fun p : ℝ × ℝ ↦ ((t₀ : ℝ) + p.1, p.2)) :=
    (continuous_const.add continuous_fst).prodMk continuous_snd
  have hVs_tc : Continuous (Function.uncurry Vs_t) := hVtc.comp hshift
  have hVs_xc : Continuous (Function.uncurry Vs_x) := hVxc.comp hshift
  have hVs_xxc : Continuous (Function.uncurry Vs_xx) := hVxxc.comp hshift
  have hCs₀ := shifted_value_bounds ht₀.le hC₀
  have hCs₁ := shifted_value_bounds ht₀.le hC₁
  have hCs₂ := shifted_value_bounds ht₀.le hC₂
  let obj : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
    Vs_t q.1.1 q.1.2 + ℓ q.1.2 q.2 +
      controlledGenerator b σ q.1.2 q.2 (Vs_x q.1.1 q.1.2) (Vs_xx q.1.1 q.1.2)
  have hobj_cont : Continuous obj := by
    dsimp only [obj, controlledGenerator]
    have hVt_q : Continuous fun q : (ℝ × ℝ) × ℝ ↦ Vs_t q.1.1 q.1.2 := hVs_tc.comp continuous_fst
    have hVx_q : Continuous fun q : (ℝ × ℝ) × ℝ ↦ Vs_x q.1.1 q.1.2 := hVs_xc.comp continuous_fst
    have hVxx_q : Continuous fun q : (ℝ × ℝ) × ℝ ↦ Vs_xx q.1.1 q.1.2 :=
      hVs_xxc.comp continuous_fst
    have hℓ_q : Continuous fun q : (ℝ × ℝ) × ℝ ↦ ℓ q.1.2 q.2 :=
      hℓ_cont.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    have hb_q : Continuous fun q : (ℝ × ℝ) × ℝ ↦ b q.1.2 q.2 :=
      hb_cont.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    have hσ_q : Continuous fun q : (ℝ × ℝ) × ℝ ↦ σ q.1.2 q.2 :=
      hσ_cont.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    exact (hVt_q.add hℓ_q).add ((hb_q.mul hVx_q).add
      (continuous_const.mul ((hσ_q.pow 2).mul hVxx_q)))
  have hη_gt : ∀ a ∈ U_set, η / 2 < obj (((0 : ℝ), x₀), a) := by
    intro a ha
    have hle := stochasticHJBHamiltonian_le (b := b) (σ := σ) (ℓ := ℓ) hUc
      (fun y ↦ hb_cont.comp (continuous_const.prodMk continuous_id))
      (fun y ↦ hσ_cont.comp (continuous_const.prodMk continuous_id))
      (fun y ↦ hℓ_cont.comp (continuous_const.prodMk continuous_id))
      (x := x₀) ha (V_x (t₀ : ℝ) x₀) (V_xx (t₀ : ℝ) x₀)
    dsimp only [obj, Vs_t, Vs_x, Vs_xx]
    rw [add_zero]
    dsimp only [η] at hη ⊢
    linarith
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := compact_action_open_cover hUc hUne hobj_cont hη_gt
  let C₀b : ℝ := |Cb| * (1 + max R 0) + (Lb : ℝ) * |x₀|
  let K₀ : ℝ := |C₀| + |Cℓ| * (1 + |x₀| + max R 0) + C₀b * |C₁| + 1 / 2 * Cσ ^ 2 * |C₂|
  let K₁ : ℝ := |Cℓ| + (Lb : ℝ) * |C₁|
  let C_unif : ℝ := (4 * (T' : ℝ) * C₀b ^ 2 + 2 * Cσ ^ 2) *
    Real.exp (4 * (T' : ℝ) * (Lb : ℝ) ^ 2 * (T' : ℝ))
  let A_err : ℝ := ((η / 2 + K₀) / δ ^ 2 + K₁ / δ) * C_unif
  have hK₀_nn : 0 ≤ K₀ := by positivity
  have hK₁_nn : 0 ≤ K₁ := by positivity
  have hCunif_nn : 0 ≤ C_unif := by positivity
  have hAerr_nn : 0 ≤ A_err := by positivity
  let h_real : ℝ := min (T' : ℝ) (min (δ / 2) (η / (4 * (A_err + 1))))
  have h_pos_r : 0 < h_real := by
    refine lt_min (NNReal.coe_pos.mpr hT') (lt_min (half_pos hδ_pos) ?_)
    positivity
  let h : ℝ≥0 := ⟨h_real, h_pos_r.le⟩
  have hh0 : 0 < h := h_pos_r
  have hhT' : h ≤ T' := min_le_left _ _
  have hhδ : (h : ℝ) < δ :=
    (min_le_right _ _ |>.trans (min_le_left _ _)).trans_lt (half_lt_self hδ_pos)
  have hh_err : A_err * (h : ℝ) ≤ η / 4 := by
    have hle : (h : ℝ) ≤ η / (4 * (A_err + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    calc
      A_err * (h : ℝ) ≤ A_err * (η / (4 * (A_err + 1))) :=
        mul_le_mul_of_nonneg_left hle hAerr_nn
      _ = (A_err / (A_err + 1)) * (η / 4) := by field_simp
      _ ≤ 1 * (η / 4) := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = η / 4 := one_mul _
  obtain ⟨u, X, H, hX, hDPP_val⟩ := hDPP_inf (η / 8) (by linarith) h ⟨hh0, hhT'⟩
  obtain ⟨_, _, hG, hdyn⟩ := controlled_wiener_dynkin_td_subinterval
    (zero_le : (0 : ℝ≥0) ≤ h) hhT' u hX hb_cont.measurable hb_lip hb_growth
    hVs_t hVs_x hVs_xx hVs_tc hVs_xc hVs_xxc hCs₀ hCs₁ hCs₂
  have hV0 : (∫ ω, Vs ((0 : ℝ≥0) : ℝ) (X 0 ω) ∂wienerMeasure) = V (t₀ : ℝ) x₀ := by
    simpa only [NNReal.coe_zero, Vs, add_zero] using controlled_expectation_V0 hX Vs
  have hℓ_T' := controlled_runningCost_integrable_of_quad hℓ_cont.measurable hℓ_quad u hX
  have hℓ_prod : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ ℓ (X z.1 z.2) (u.process z.1 z.2))
      ((timeMeasure.restrict (Ioc 0 h)).prod wienerMeasure) :=
    hℓ_T'.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioc_subset_Ioc_right hhT') le_rfl) le_rfl)
  have h_inc_le := controlled_wiener_increment_second_moment_le hUb hb_cont.measurable
    hb_lip hb_growth hσ_bdd u hX hhT'
  let μh := (timeMeasure.restrict (Ioc 0 h)).prod wienerMeasure
  have h_pt_lower : ∀ r ∈ Ioc (0 : ℝ≥0) h, ∀ ω : C(ℝ≥0, ℝ),
      η / 2 - ((η / 2 + K₀) / δ ^ 2 + K₁ / δ) * (X r ω - x₀) ^ 2 ≤
        obj (((r : ℝ), X r ω), u.process r ω) := by
    intro r hr ω
    by_cases hball : |X r ω - x₀| < δ
    · have hr_abs : |(r : ℝ)| < δ := by
        rw [abs_of_nonneg r.coe_nonneg]
        exact (NNReal.coe_le_coe.mpr hr.2).trans_lt hhδ
      have hgt := hδ_prop (r : ℝ) hr_abs (X r ω) hball (u.process r ω) (u.mem_constraint r ω)
      have hsub_nn : 0 ≤ ((η / 2 + K₀) / δ ^ 2 + K₁ / δ) * (X r ω - x₀) ^ 2 := by positivity
      linarith
    · have hge : δ ≤ |X r ω - x₀| := le_of_not_gt hball
      have h1_le : 1 ≤ (X r ω - x₀) ^ 2 / δ ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hδ_pos), one_mul, ← sq_abs (X r ω - x₀)]
        exact pow_le_pow_left₀ hδ_pos.le hge 2
      have hz_le : |X r ω - x₀| ≤ (X r ω - x₀) ^ 2 / δ := by
        have hmul : δ * |X r ω - x₀| ≤ |X r ω - x₀| * |X r ω - x₀| :=
          mul_le_mul_of_nonneg_right hge (abs_nonneg _)
        rw [← sq, sq_abs] at hmul
        exact (le_div_iff₀ hδ_pos).mpr (by linarith)
      have hrIcc : (r : ℝ) ∈ Icc (0 : ℝ) T' :=
        ⟨r.coe_nonneg, NNReal.coe_le_coe.mpr (hr.2.trans hhT')⟩
      have h0 : |Vs_t (r : ℝ) (X r ω)| ≤ |C₀| := (hCs₀ _ hrIcc _).trans (le_abs_self C₀)
      have hu_bd : |u.process r ω| ≤ max R 0 :=
        (hUb _ (u.mem_constraint r ω)).trans (le_max_left R 0)
      have hℓ_bd : |ℓ (X r ω) (u.process r ω)| ≤
          |Cℓ| * (1 + |x₀| + max R 0) + |Cℓ| * |X r ω - x₀| := by
        have h1 := (hℓ_lin (X r ω) (u.process r ω)).trans
          (mul_le_mul_of_nonneg_right (le_abs_self Cℓ) (by positivity))
        have htr : |X r ω| ≤ |x₀| + |X r ω - x₀| := by
          simpa [sub_eq_add_neg, add_comm] using abs_add_le (X r ω - x₀) x₀
        have h2 : |Cℓ| * (1 + |X r ω| + |u.process r ω|) ≤
            |Cℓ| * (1 + |x₀| + |X r ω - x₀| + max R 0) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg Cℓ)
        linarith
      have hb_bd : |b (X r ω) (u.process r ω)| ≤ C₀b + (Lb : ℝ) * |X r ω - x₀| := by
        have h1 : |b (X r ω) (u.process r ω) - b x₀ (u.process r ω)| ≤
            (Lb : ℝ) * |X r ω - x₀| := by
          simpa [Real.dist_eq] using (hb_lip (u.process r ω)).dist_le_mul (X r ω) x₀
        have h2 : |b x₀ (u.process r ω) - b 0 (u.process r ω)| ≤ (Lb : ℝ) * |x₀| := by
          simpa [Real.dist_eq, sub_zero] using (hb_lip (u.process r ω)).dist_le_mul x₀ 0
        have h3 : |b 0 (u.process r ω)| ≤ |Cb| * (1 + max R 0) :=
          (hb_growth _).trans (mul_le_mul (le_abs_self Cb) (by linarith) (by positivity)
            (abs_nonneg Cb))
        have h_b0 : b (X r ω) (u.process r ω) =
            (b (X r ω) (u.process r ω) - b x₀ (u.process r ω)) +
              ((b x₀ (u.process r ω) - b 0 (u.process r ω)) + b 0 (u.process r ω)) := by ring
        rw [h_b0]
        exact ((abs_add_le _ _).trans (add_le_add h1
          ((abs_add_le _ _).trans (add_le_add h2 h3)))).trans_eq (by dsimp only [C₀b]; ring)
      have hbVx : |b (X r ω) (u.process r ω) * Vs_x (r : ℝ) (X r ω)| ≤
          C₀b * |C₁| + (Lb : ℝ) * |C₁| * |X r ω - x₀| := by
        rw [abs_mul]
        exact (mul_le_mul hb_bd ((hCs₁ _ hrIcc _).trans (le_abs_self C₁))
          (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hσVxx : |1 / 2 * (σ (X r ω) (u.process r ω) ^ 2 * Vs_xx (r : ℝ) (X r ω))| ≤
          1 / 2 * Cσ ^ 2 * |C₂| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_mul,
          abs_of_nonneg (sq_nonneg (σ (X r ω) (u.process r ω)))]
        have hσ2 : σ (X r ω) (u.process r ω) ^ 2 ≤ Cσ ^ 2 := by
          rw [← sq_abs (σ (X r ω) (u.process r ω))]
          exact pow_le_pow_left₀ (abs_nonneg _) (hσ_bdd _ _) 2
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul hσ2 ((hCs₂ _ hrIcc _).trans (le_abs_self C₂))
            (abs_nonneg (Vs_xx (r : ℝ) (X r ω))) (sq_nonneg Cσ)) (by norm_num)).trans_eq
          (by ring)
      have hobj_abs : |obj (((r : ℝ), X r ω), u.process r ω)| ≤ K₀ + K₁ * |X r ω - x₀| := by
        have htr : |obj (((r : ℝ), X r ω), u.process r ω)| ≤
            |Vs_t (r : ℝ) (X r ω)| + |ℓ (X r ω) (u.process r ω)| +
              (|b (X r ω) (u.process r ω) * Vs_x (r : ℝ) (X r ω)| +
                |1 / 2 * (σ (X r ω) (u.process r ω) ^ 2 * Vs_xx (r : ℝ) (X r ω))|) := by
          dsimp only [obj, controlledGenerator]
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
        have hK₁_eq : K₁ * |X r ω - x₀| =
            |Cℓ| * |X r ω - x₀| + (Lb : ℝ) * |C₁| * |X r ω - x₀| := by
          dsimp only [K₁]; ring
        dsimp only [K₀]
        linarith
      have h_low : -(K₀ + K₁ * |X r ω - x₀|) ≤ obj (((r : ℝ), X r ω), u.process r ω) :=
        (neg_le_neg hobj_abs).trans (neg_abs_le _)
      have hηK_nn : 0 ≤ η / 2 + K₀ := by linarith
      have h1_mul := mul_le_mul_of_nonneg_left h1_le hηK_nn
      have h2_mul := mul_le_mul_of_nonneg_left hz_le hK₁_nn
      have hring : (η / 2 + K₀) * ((X r ω - x₀) ^ 2 / δ ^ 2) +
          K₁ * ((X r ω - x₀) ^ 2 / δ) =
          ((η / 2 + K₀) / δ ^ 2 + K₁ / δ) * (X r ω - x₀) ^ 2 := by ring
      linarith
  have h_int_sum : (∫ ω, V ((t₀ : ℝ) + (h : ℝ)) (X h ω) ∂wienerMeasure) - V (t₀ : ℝ) x₀ +
      ∫ r in Ioc 0 h, (∫ ω, ℓ (X r ω) (u.process r ω) ∂wienerMeasure) ∂timeMeasure =
      ∫ z : ℝ≥0 × C(ℝ≥0, ℝ), obj (((z.1 : ℝ), X z.1 z.2), u.process z.1 z.2) ∂μh := by
    have hdyn' : (∫ ω, V ((t₀ : ℝ) + (h : ℝ)) (X h ω) ∂wienerMeasure) - V (t₀ : ℝ) x₀ =
        ∫ r in Ioc 0 h, (∫ ω, (Vs_t (r : ℝ) (X r ω) + controlledGenerator b σ (X r ω)
          (u.process r ω) (Vs_x (r : ℝ) (X r ω)) (Vs_xx (r : ℝ) (X r ω)))
          ∂wienerMeasure) ∂timeMeasure := by
      simpa only [Vs, hV0] using hdyn
    have h_eq : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        obj (((z.1 : ℝ), X z.1 z.2), u.process z.1 z.2)) =
        fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
          (Vs_t (z.1 : ℝ) (X z.1 z.2) + controlledGenerator b σ (X z.1 z.2) (u.process z.1 z.2)
            (Vs_x (z.1 : ℝ) (X z.1 z.2)) (Vs_xx (z.1 : ℝ) (X z.1 z.2))) +
          ℓ (X z.1 z.2) (u.process z.1 z.2) := by
      ext z; dsimp only [obj]; ring
    rw [hdyn', h_eq, integral_add hG hℓ_prod, integral_prod _ hG, integral_prod _ hℓ_prod]
  have h_obj_int : Integrable
      (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ obj (((z.1 : ℝ), X z.1 z.2), u.process z.1 z.2)) μh := by
    have h_eq : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        obj (((z.1 : ℝ), X z.1 z.2), u.process z.1 z.2)) =
        fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
          (Vs_t (z.1 : ℝ) (X z.1 z.2) + controlledGenerator b σ (X z.1 z.2) (u.process z.1 z.2)
            (Vs_x (z.1 : ℝ) (X z.1 z.2)) (Vs_xx (z.1 : ℝ) (X z.1 z.2))) +
          ℓ (X z.1 z.2) (u.process z.1 z.2) := by
      ext z; dsimp only [obj]; ring
    rw [h_eq]
    exact hG.add hℓ_prod
  have hX_prod : MemLp (Function.uncurry X) 2 ((timeMeasureT T').prod wienerMeasure) :=
    memLp_of_memLp_trim wienerFiltration.predictable_le_prod hX.memLp
  have h_x_sq_prod : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (X z.1 z.2 - x₀) ^ 2) μh := by
    have hX_sq' : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (X z.1 z.2 - x₀) ^ 2)
        ((timeMeasureT T').prod wienerMeasure) := by
      simpa only [Pi.sub_apply, Function.uncurry, Real.norm_eq_abs, sq_abs] using
        (hX_prod.sub (memLp_const x₀)).integrable_sq
    exact hX_sq'.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioc_subset_Ioc_right hhT') le_rfl) le_rfl)
  have : IsFiniteMeasure (timeMeasure.restrict (Ioc 0 h)) :=
    ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
        exact ENNReal.ofReal_lt_top⟩
  have h_lower_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      η / 2 - ((η / 2 + K₀) / δ ^ 2 + K₁ / δ) * (X z.1 z.2 - x₀) ^ 2) μh :=
    (integrable_const _).sub (h_x_sq_prod.const_mul _)
  have h_ae_lower : ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ) ∂μh,
      η / 2 - ((η / 2 + K₀) / δ ^ 2 + K₁ / δ) * (X z.1 z.2 - x₀) ^ 2 ≤
        obj (((z.1 : ℝ), X z.1 z.2), u.process z.1 z.2) := by
    filter_upwards [ae_fst_mem_restrict_prod measurableSet_Ioc] with z hz
    exact h_pt_lower z.1 hz z.2
  have h_int_mono := integral_mono_ae h_lower_int h_obj_int h_ae_lower
  have h_lower_val : (∫ z : ℝ≥0 × C(ℝ≥0, ℝ),
      (η / 2 - ((η / 2 + K₀) / δ ^ 2 + K₁ / δ) * (X z.1 z.2 - x₀) ^ 2) ∂μh) =
      (h : ℝ) * (η / 2) - ((η / 2 + K₀) / δ ^ 2 + K₁ / δ) *
        ∫ r in Ioc 0 h, (∫ ω, (X r ω - x₀) ^ 2 ∂wienerMeasure) ∂timeMeasure := by
    rw [integral_sub (integrable_const _) (h_x_sq_prod.const_mul _), integral_const_mul,
      integral_prod (fun z ↦ (X z.1 z.2 - x₀) ^ 2) h_x_sq_prod]
    have h_vol : (∫ _ : ℝ≥0 × C(ℝ≥0, ℝ), (η / 2 : ℝ) ∂μh) = (h : ℝ) * (η / 2) := by
      rw [integral_const, smul_eq_mul]
      have hμ_real : μh.real univ = (h : ℝ) := by
        dsimp only [μh]
        simp only [← Set.univ_prod_univ, Measure.real_def, Measure.prod_prod,
          Measure.restrict_apply_univ, measure_univ, mul_one,
          MathFin.ItoIntegralL2.timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
          ENNReal.toReal_ofReal h.coe_nonneg]
      rw [hμ_real]
    rw [h_vol]
  have h_sq_bound : ∫ r in Ioc 0 h, (∫ ω, (X r ω - x₀) ^ 2 ∂wienerMeasure) ∂timeMeasure ≤
      (h : ℝ) * (C_unif * (h : ℝ)) := by
    have h_c : IntegrableOn (fun _ : ℝ≥0 ↦ C_unif * (h : ℝ)) (Ioc 0 h) timeMeasure :=
      integrable_const _
    have hle := setIntegral_mono_on h_x_sq_prod.integral_prod_left h_c measurableSet_Ioc
      fun r hr ↦ h_inc_le r hr.2
    refine hle.trans_eq ?_
    rw [timeMeasure_integral_Ioc 0 h (fun _ ↦ C_unif * (h : ℝ)), NNReal.coe_zero,
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (NNReal.coe_nonneg h),
      sub_zero]
  have hcoeff_nn : 0 ≤ (η / 2 + K₀) / δ ^ 2 + K₁ / δ := by positivity
  have h_err_mul := mul_le_mul_of_nonneg_left h_sq_bound hcoeff_nn
  have hh_pos : (0 : ℝ) < (h : ℝ) := NNReal.coe_pos.mpr hh0
  have h_eqA : ((η / 2 + K₀) / δ ^ 2 + K₁ / δ) * ((h : ℝ) * (C_unif * (h : ℝ))) =
      A_err * (h : ℝ) * (h : ℝ) := by
    dsimp only [A_err, C_unif]; ring
  have h_step1 : (h : ℝ) * (η / 2) - A_err * (h : ℝ) * (h : ℝ) ≤ (η / 8) * (h : ℝ) := by
    linarith [h_int_sum, h_int_mono, h_lower_val, h_err_mul, h_eqA, hDPP_val]
  have h_step2 : (η / 4) * (h : ℝ) ≤ (h : ℝ) * (η / 2) - A_err * (h : ℝ) * (h : ℝ) := by
    have hh2 := mul_le_mul_of_nonneg_right hh_err hh_pos.le
    linarith
  linarith [mul_pos (by linarith : (0 : ℝ) < η / 8) hh_pos]

/-- **16.09 Stochastic dynamic programming principle implies the classical HJB PDE.**
Under Lipschitz drift `b`, bounded Lipschitz diffusion `σ`, linear-growth running cost `ℓ`, and
compact nonempty control set `U_set`, any `C^{1,2}` function `V` with bounded derivatives on
`[0, T] × ℝ`, terminal datum `V(T, x) = g(x)`, and satisfying the two-sided dynamic programming
principle is a classical solution of the backward stochastic HJB equation. This differs from
[bellman1957] (Chapter III) by establishing the limit passage on `wienerMeasure` paths. -/
@[main_result, cite bellman1957 "Chapter III, Dynamic Programming Principle to HJB PDE"
  (relation := adapted)]
theorem stochastic_dpp_implies_hjb {T : ℝ≥0} (hT : 0 < T)
    {b σ ℓ : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {U_set : Set ℝ}
    (hUc : IsCompact U_set) (hUne : U_set.Nonempty)
    (hb_cont : Continuous (Function.uncurry b)) (hσ_cont : Continuous (Function.uncurry σ))
    (hℓ_cont : Continuous (Function.uncurry ℓ))
    {Lb Lσ : ℝ≥0} (hb_lip : ∀ a, LipschitzWith Lb (fun x ↦ b x a))
    (hσ_lip : ∀ a, LipschitzWith Lσ (fun x ↦ σ x a))
    {Cb Cσ Cℓ : ℝ} (hCb : 0 ≤ Cb) (hCσ : 0 ≤ Cσ)
    (hb_growth : ∀ a, |b 0 a| ≤ Cb * (1 + |a|))
    (hσ_bdd : ∀ x a, |σ x a| ≤ Cσ)
    (hℓ_lin : ∀ x a, |ℓ x a| ≤ Cℓ * (1 + |x| + |a|))
    {V V_t V_x V_xx : ℝ → ℝ → ℝ}
    (hVt : ∀ t x : ℝ, HasDerivAt (fun s ↦ V s x) (V_t t x) t)
    (hVx : ∀ t x : ℝ, HasDerivAt (fun y ↦ V t y) (V_x t x) x)
    (hVxx : ∀ t x : ℝ, HasDerivAt (fun y ↦ V_x t y) (V_xx t x) x)
    (hVtc : Continuous (Function.uncurry V_t))
    (hVxc : Continuous (Function.uncurry V_x))
    (hVxxc : Continuous (Function.uncurry V_xx))
    {C₀ C₁ C₂ : ℝ}
    (hC₀ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_t t x| ≤ C₀)
    (hC₁ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_x t x| ≤ C₁)
    (hC₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_xx t x| ≤ C₂)
    (hTerm : ∀ x : ℝ, V (T : ℝ) x = g x)
    (hDPP_sub : ∀ (t₀ : ℝ≥0), t₀ < T → ∀ (x₀ : ℝ) {a : ℝ} (ha : a ∈ U_set),
      ∀ {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration (T - t₀)},
      IsControlledWienerSDESolution (T - t₀) b σ x₀
        (WienerAdmissibleControl.const (T - t₀) ha).process X H →
      ∀ h ∈ Ioc (0 : ℝ≥0) (T - t₀),
        V (t₀ : ℝ) x₀ ≤ (∫ ω, V ((t₀ : ℝ) + (h : ℝ)) (X h ω) ∂wienerMeasure) +
          ∫ r in Ioc 0 h, (∫ ω, ℓ (X r ω) a ∂wienerMeasure) ∂timeMeasure)
    (hDPP_inf : ∀ (t₀ : ℝ≥0), t₀ < T → ∀ (x₀ : ℝ) (ε : ℝ), 0 < ε →
      ∀ h ∈ Ioc (0 : ℝ≥0) (T - t₀),
      ∃ (u : WienerAdmissibleControl (T - t₀) U_set) (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ)
        (H : PredictableL2 wienerMeasure wienerFiltration (T - t₀)),
        IsControlledWienerSDESolution (T - t₀) b σ x₀ u.process X H ∧
        (∫ ω, V ((t₀ : ℝ) + (h : ℝ)) (X h ω) ∂wienerMeasure) +
          (∫ r in Ioc 0 h, (∫ ω, ℓ (X r ω) (u.process r ω) ∂wienerMeasure) ∂timeMeasure) ≤
            V (t₀ : ℝ) x₀ + ε * (h : ℝ)) :
    IsClassicalStochasticHJBSolution T b σ ℓ g U_set V V_t V_x V_xx := by
  have hσ_growth : ∀ a, |σ 0 a| ≤ Cσ * (1 + |a|) := fun a ↦
    (hσ_bdd 0 a).trans (le_mul_of_one_le_right hCσ (by linarith [abs_nonneg a]))
  have hℓ_quad : ∀ x a, |ℓ x a| ≤ (2 * |Cℓ|) * (1 + x ^ 2 + a ^ 2) := fun x a ↦ by
    have h1 := (hℓ_lin x a).trans (mul_le_mul_of_nonneg_right (le_abs_self Cℓ) (by positivity))
    have hx : |x| ≤ 1 / 2 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    have ha : |a| ≤ 1 / 2 + a ^ 2 := by nlinarith [sq_nonneg (|a| - 1), sq_abs a]
    have hmul := mul_le_mul_of_nonneg_left (show 1 + |x| + |a| ≤ 2 * (1 + x ^ 2 + a ^ 2) by
      linarith [sq_nonneg x, sq_nonneg a]) (abs_nonneg Cℓ)
    linarith
  have hSuper := stochastic_dpp_supersolution_of_constant_controls hT hUne hb_cont hσ_cont
    hℓ_cont hb_lip hσ_lip hCb hCσ hb_growth hσ_growth hℓ_quad hVt hVx hVxx hVtc hVxc hVxxc
    hC₀ hC₁ hC₂ hDPP_sub
  obtain ⟨R, hUb⟩ : ∃ R : ℝ, ∀ a ∈ U_set, |a| ≤ R := by
    obtain ⟨R, hR⟩ := hUc.isBounded.subset_closedBall 0
    exact ⟨R, fun a ha ↦ by simpa [Real.dist_eq] using hR ha⟩
  have hSub_open : ∀ t₀ : ℝ≥0, t₀ < T → ∀ x₀ : ℝ,
      V_t (t₀ : ℝ) x₀ + stochasticHJBHamiltonian b σ ℓ U_set x₀ (V_x (t₀ : ℝ) x₀)
        (V_xx (t₀ : ℝ) x₀) ≤ 0 := fun t₀ ht₀ x₀ ↦
    hjb_upper_bound_at_slice t₀ ht₀ x₀ hUc hUne hUb hb_cont hσ_cont hℓ_cont hb_lip hb_growth
      hσ_bdd hℓ_lin hℓ_quad hVt hVx hVxx hVtc hVxc hVxxc hC₀ hC₁ hC₂ (hDPP_inf t₀ ht₀ x₀)
  refine ⟨hVt, hVx, hVxx, hVtc, hVxc, hVxxc, hTerm, fun t ht x ↦ ?_⟩
  by_cases ht_lt : t < (T : ℝ)
  · exact le_antisymm (hSub_open ⟨t, ht.1⟩ (NNReal.coe_lt_coe.mp ht_lt) x) (hSuper t ht x)
  · have ht_eq : t = (T : ℝ) := le_antisymm ht.2 (not_lt.mp ht_lt)
    subst ht_eq
    refine le_antisymm ?_ (hSuper (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩ x)
    let tSeq : ℕ → ℝ≥0 := fun n ↦ T * ((n : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0))
    have ht_lt_seq : ∀ n, tSeq n < T := fun n ↦ by
      have hfrac : ((n : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) < 1 := by
        rw [div_lt_one (by positivity)]; norm_cast; omega
      simpa [tSeq] using mul_lt_of_lt_one_right hT hfrac
    have ht_coe_tend : Tendsto (fun n : ℕ ↦ (tSeq n : ℝ)) atTop (𝓝 (T : ℝ)) := by
      have heq : (fun n : ℕ ↦ (tSeq n : ℝ)) =
          fun n : ℕ ↦ (T : ℝ) * (1 - 1 / ((n : ℝ) + 1)) := by
        ext n
        simp only [tSeq, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast]
        push_cast
        have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hpos]; ring
      rw [heq]
      have hfrac_tend : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        simpa using
          (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.mul hfrac_tend
    have ha_seq : ∀ n, ∃ a ∈ U_set,
        V_t (tSeq n : ℝ) x + ℓ x a +
          controlledGenerator b σ x a (V_x (tSeq n : ℝ) x) (V_xx (tSeq n : ℝ) x) ≤ 0 := by
      intro n
      have hc : Continuous fun a ↦ ℓ x a +
          controlledGenerator b σ x a (V_x (tSeq n : ℝ) x) (V_xx (tSeq n : ℝ) x) := by
        dsimp only [controlledGenerator]
        exact (hℓ_cont.comp (continuous_const.prodMk continuous_id)).add
          (((hb_cont.comp (continuous_const.prodMk continuous_id)).mul continuous_const).add
            (continuous_const.mul
              (((hσ_cont.comp (continuous_const.prodMk continuous_id)).pow 2).mul
                continuous_const)))
      obtain ⟨a, ha_mem, ha_min⟩ := hUc.exists_isMinOn hUne hc.continuousOn
      refine ⟨a, ha_mem, ?_⟩
      have h_inf_eq : sInf ((fun u ↦ ℓ x u +
          controlledGenerator b σ x u (V_x (tSeq n : ℝ) x) (V_xx (tSeq n : ℝ) x)) '' U_set) =
          ℓ x a + controlledGenerator b σ x a (V_x (tSeq n : ℝ) x) (V_xx (tSeq n : ℝ) x) := by
        refine le_antisymm ?_ (le_csInf (hUne.image _) ?_)
        · exact csInf_le (hUc.image hc).bddBelow ⟨a, ha_mem, rfl⟩
        · rintro _ ⟨u, hu, rfl⟩
          exact ha_min hu
      have h_eq0 := hSub_open (tSeq n) (ht_lt_seq n) x
      change V_t (tSeq n : ℝ) x + sInf ((fun u ↦ ℓ x u +
        controlledGenerator b σ x u (V_x (tSeq n : ℝ) x) (V_xx (tSeq n : ℝ) x)) '' U_set) ≤ 0
        at h_eq0
      rw [h_inf_eq] at h_eq0
      linarith
    choose aSeq haSeq_mem haSeq_le using ha_seq
    obtain ⟨a_lim, ha_lim_mem, φ_sub, hφ_strict, ha_tend⟩ :=
      hUc.tendsto_subseq (fun n ↦ haSeq_mem n)
    have h_fn_tend : Tendsto (fun n ↦ V_t (tSeq (φ_sub n) : ℝ) x + ℓ x (aSeq (φ_sub n)) +
        controlledGenerator b σ x (aSeq (φ_sub n)) (V_x (tSeq (φ_sub n) : ℝ) x)
          (V_xx (tSeq (φ_sub n) : ℝ) x)) atTop
        (𝓝 (V_t (T : ℝ) x + ℓ x a_lim +
          controlledGenerator b σ x a_lim (V_x (T : ℝ) x) (V_xx (T : ℝ) x))) := by
      have ht_sub : Tendsto (fun n ↦ (tSeq (φ_sub n) : ℝ)) atTop (𝓝 (T : ℝ)) :=
        ht_coe_tend.comp hφ_strict.tendsto_atTop
      have h1 : Tendsto (fun n ↦ V_t (tSeq (φ_sub n) : ℝ) x) atTop (𝓝 (V_t (T : ℝ) x)) := by
        simpa only [Function.comp_def, Function.uncurry, id_eq] using
          (hVtc.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp ht_sub
      have h2 : Tendsto (fun n ↦ V_x (tSeq (φ_sub n) : ℝ) x) atTop (𝓝 (V_x (T : ℝ) x)) := by
        simpa only [Function.comp_def, Function.uncurry, id_eq] using
          (hVxc.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp ht_sub
      have h3 : Tendsto (fun n ↦ V_xx (tSeq (φ_sub n) : ℝ) x) atTop (𝓝 (V_xx (T : ℝ) x)) := by
        simpa only [Function.comp_def, Function.uncurry, id_eq] using
          (hVxxc.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp ht_sub
      have hℓ_t : Tendsto (fun n ↦ ℓ x (aSeq (φ_sub n))) atTop (𝓝 (ℓ x a_lim)) := by
        simpa only [Function.comp_def, Function.uncurry, id_eq] using
          (hℓ_cont.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp ha_tend
      have hb_t : Tendsto (fun n ↦ b x (aSeq (φ_sub n))) atTop (𝓝 (b x a_lim)) := by
        simpa only [Function.comp_def, Function.uncurry, id_eq] using
          (hb_cont.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp ha_tend
      have hσ_t : Tendsto (fun n ↦ σ x (aSeq (φ_sub n))) atTop (𝓝 (σ x a_lim)) := by
        simpa only [Function.comp_def, Function.uncurry, id_eq] using
          (hσ_cont.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp ha_tend
      dsimp only [controlledGenerator]
      exact (h1.add hℓ_t).add ((hb_t.mul h2).add
        (tendsto_const_nhds.mul ((hσ_t.pow 2).mul h3)))
    have h_lim_le : V_t (T : ℝ) x + ℓ x a_lim +
        controlledGenerator b σ x a_lim (V_x (T : ℝ) x) (V_xx (T : ℝ) x) ≤ 0 :=
      le_of_tendsto h_fn_tend (Eventually.of_forall fun n ↦ haSeq_le (φ_sub n))
    have h_inf_le := stochasticHJBHamiltonian_le (b := b) (σ := σ) (ℓ := ℓ) hUc
      (fun y ↦ hb_cont.comp (continuous_const.prodMk continuous_id))
      (fun y ↦ hσ_cont.comp (continuous_const.prodMk continuous_id))
      (fun y ↦ hℓ_cont.comp (continuous_const.prodMk continuous_id))
      (x := x) ha_lim_mem (V_x (T : ℝ) x) (V_xx (T : ℝ) x)
    linarith

/-! ### 16.13 Stochastic verification theorem -/

/-- **16.13 Verification lower bound for HJB supersolutions.**
Any `C^{1,2}` function `V` with bounded derivatives on `[0, T] × ℝ` satisfying `V(T, x) ≤ P.g x`
and `0 ≤ V_t + H_HJB` lower-bounds the cost of every strong admissible control system `S`. -/
theorem stochastic_verification_lower_bound {T : ℝ≥0} {U_set : Set ℝ}
    (P : StochasticControlProblem T U_set)
    (hUc : IsCompact U_set)
    (hb_cont : ∀ x, Continuous (P.drift x)) (hσ_cont : ∀ x, Continuous (P.diffusion x))
    (hℓ_cont : ∀ x, Continuous (P.runningCost x))
    (hb_meas : Measurable (Function.uncurry P.drift))
    {Lb : ℝ≥0} (hb_lip : ∀ a, LipschitzWith Lb (fun x ↦ P.drift x a))
    {Cb : ℝ} (hb_growth : ∀ a, |P.drift 0 a| ≤ Cb * (1 + |a|))
    {V V_t V_x V_xx : ℝ → ℝ → ℝ}
    (hVt : ∀ t x : ℝ, HasDerivAt (fun s ↦ V s x) (V_t t x) t)
    (hVx : ∀ t x : ℝ, HasDerivAt (fun y ↦ V t y) (V_x t x) x)
    (hVxx : ∀ t x : ℝ, HasDerivAt (fun y ↦ V_x t y) (V_xx t x) x)
    (hVtc : Continuous (Function.uncurry V_t))
    (hVxc : Continuous (Function.uncurry V_x))
    (hVxxc : Continuous (Function.uncurry V_xx))
    {C₀ C₁ C₂ : ℝ}
    (hC₀ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_t t x| ≤ C₀)
    (hC₁ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_x t x| ≤ C₁)
    (hC₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_xx t x| ≤ C₂)
    (hTerm_le : ∀ x : ℝ, V (T : ℝ) x ≤ P.terminalCost x)
    (hHJB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      0 ≤ V_t t x + stochasticHJBHamiltonian P.drift P.diffusion P.runningCost U_set x
        (V_x t x) (V_xx t x))
    (S : StrongControlledSystem P)
    (hℓ_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      P.runningCost (S.state z.1 z.2) (S.control.process z.1 z.2))
      ((timeMeasureT T).prod wienerMeasure))
    (hg_int : Integrable (fun ω ↦ P.terminalCost (S.state T ω)) wienerMeasure) :
    V 0 P.x₀ ≤ S.cost := by
  have hsub := stochastic_dpp_submartingale (zero_le : (0 : ℝ≥0) ≤ T) le_rfl hUc
    hb_cont hσ_cont hℓ_cont hb_meas hb_lip hb_growth S.control S.isSolution hℓ_int
    hVt hVx hVxx hVtc hVxc hVxxc hC₀ hC₁ hC₂ hHJB
  have hdyn := controlled_wiener_dynkin_td S.control S.isSolution
    hb_meas hb_lip hb_growth hVt hVx hVxx hVtc hVxc hVxxc hC₀ hC₁ hC₂
  have h0int := controlled_expectation_V0 S.isSolution V
  have hTerm_int : (∫ ω, V (T : ℝ) (S.state T ω) ∂wienerMeasure) ≤
      ∫ ω, P.terminalCost (S.state T ω) ∂wienerMeasure :=
    integral_mono hdyn.1 hg_int fun ω ↦ hTerm_le (S.state T ω)
  have hswap : (∫ r in Ioc 0 T, (∫ ω, P.runningCost (S.state r ω) (S.control.process r ω)
      ∂wienerMeasure) ∂timeMeasure) =
      ∫ ω, ∫ r in Ioc 0 T, P.runningCost (S.state r ω) (S.control.process r ω)
        ∂timeMeasure ∂wienerMeasure :=
    integral_integral_swap (f := fun r ω ↦
      P.runningCost (S.state r ω) (S.control.process r ω)) hℓ_int
  change V 0 P.x₀ ≤ expectedHorizonCost wienerMeasure T P.runningCost P.terminalCost
    S.state S.control.process
  dsimp only [expectedHorizonCost]
  have hsub' : V 0 P.x₀ ≤ (∫ ω, V (T : ℝ) (S.state T ω) ∂wienerMeasure) +
      ∫ r in Ioc 0 T, (∫ ω, P.runningCost (S.state r ω) (S.control.process r ω)
        ∂wienerMeasure) ∂timeMeasure := by
    simpa only [NNReal.coe_zero, h0int] using hsub
  linarith

/-- **16.13 Exact value identification and optimality for an HJB-minimizing strong system.** -/
theorem stochastic_verification_of_minimizing_control {T : ℝ≥0} {U_set : Set ℝ}
    (P : StochasticControlProblem T U_set)
    (hUc : IsCompact U_set)
    (hb_cont : ∀ x, Continuous (P.drift x)) (hσ_cont : ∀ x, Continuous (P.diffusion x))
    (hℓ_cont : ∀ x, Continuous (P.runningCost x))
    (hb_meas : Measurable (Function.uncurry P.drift))
    {Lb : ℝ≥0} (hb_lip : ∀ a, LipschitzWith Lb (fun x ↦ P.drift x a))
    {Cb : ℝ} (hb_growth : ∀ a, |P.drift 0 a| ≤ Cb * (1 + |a|))
    {V V_t V_x V_xx : ℝ → ℝ → ℝ}
    (hHJB : IsClassicalStochasticHJBSolution T P.drift P.diffusion P.runningCost P.terminalCost
      U_set V V_t V_x V_xx)
    {C₀ C₁ C₂ : ℝ}
    (hC₀ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_t t x| ≤ C₀)
    (hC₁ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_x t x| ≤ C₁)
    (hC₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_xx t x| ≤ C₂)
    (S_star : StrongControlledSystem P)
    (hℓ_star : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      P.runningCost (S_star.state z.1 z.2) (S_star.control.process z.1 z.2))
      ((timeMeasureT T).prod wienerMeasure))
    (hmin : ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ) ∂((timeMeasureT T).prod wienerMeasure),
      V_t (z.1 : ℝ) (S_star.state z.1 z.2) +
        P.runningCost (S_star.state z.1 z.2) (S_star.control.process z.1 z.2) +
        controlledGenerator P.drift P.diffusion (S_star.state z.1 z.2)
          (S_star.control.process z.1 z.2)
          (V_x (z.1 : ℝ) (S_star.state z.1 z.2)) (V_xx (z.1 : ℝ) (S_star.state z.1 z.2)) = 0) :
    S_star.cost = V 0 P.x₀ ∧
      ∀ S : StrongControlledSystem P,
        Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
          P.runningCost (S.state z.1 z.2) (S.control.process z.1 z.2))
          ((timeMeasureT T).prod wienerMeasure) →
        Integrable (fun ω ↦ P.terminalCost (S.state T ω)) wienerMeasure →
        S_star.cost ≤ S.cost := by
  have heq_m := stochastic_dpp_martingale_equality (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
    hb_meas hb_lip hb_growth S_star.control S_star.isSolution hℓ_star
    hHJB.hasDerivAt_t hHJB.hasDerivAt_x hHJB.hasDerivAt_xx
    hHJB.cont_t hHJB.cont_x hHJB.cont_xx hC₀ hC₁ hC₂ hmin
  have h0int := controlled_expectation_V0 S_star.isSolution V
  have hTerm_eq : (∫ ω, V (T : ℝ) (S_star.state T ω) ∂wienerMeasure) =
      ∫ ω, P.terminalCost (S_star.state T ω) ∂wienerMeasure :=
    integral_congr_ae (ae_of_all _ fun ω ↦ hHJB.terminal (S_star.state T ω))
  have hswap : (∫ r in Ioc 0 T, (∫ ω, P.runningCost (S_star.state r ω)
      (S_star.control.process r ω) ∂wienerMeasure) ∂timeMeasure) =
      ∫ ω, ∫ r in Ioc 0 T, P.runningCost (S_star.state r ω) (S_star.control.process r ω)
        ∂timeMeasure ∂wienerMeasure :=
    integral_integral_swap (f := fun r ω ↦
      P.runningCost (S_star.state r ω) (S_star.control.process r ω)) hℓ_star
  have heq_m' : V 0 P.x₀ =
      (∫ ω, P.terminalCost (S_star.state T ω) ∂wienerMeasure) +
        ∫ ω, ∫ r in Ioc 0 T, P.runningCost (S_star.state r ω) (S_star.control.process r ω)
          ∂timeMeasure ∂wienerMeasure := by
    have h0' : (∫ ω, V ((0 : ℝ≥0) : ℝ) (S_star.state 0 ω) ∂wienerMeasure) = V 0 P.x₀ := by
      simpa only [NNReal.coe_zero] using h0int
    rw [h0', hTerm_eq, hswap] at heq_m
    exact heq_m
  have hcost_eq : S_star.cost = V 0 P.x₀ := by
    change expectedHorizonCost wienerMeasure T P.runningCost P.terminalCost
      S_star.state S_star.control.process = V 0 P.x₀
    dsimp only [expectedHorizonCost]
    linarith
  refine ⟨hcost_eq, fun S hℓ_S hg_S ↦ ?_⟩
  rw [hcost_eq]
  exact stochastic_verification_lower_bound P hUc hb_cont hσ_cont hℓ_cont hb_meas hb_lip hb_growth
    hHJB.hasDerivAt_t hHJB.hasDerivAt_x hHJB.hasDerivAt_xx hHJB.cont_t hHJB.cont_x hHJB.cont_xx
    hC₀ hC₁ hC₂ (fun x ↦ (hHJB.terminal x).le)
    (fun t ht x ↦ (hHJB.hjb_eq t ht x).ge) S hℓ_S hg_S

/-- **16.13 Stochastic Verification Theorem.**
Given a classical `C^{1,2}` solution `(V, V_t, V_x, V_{xx})` of the backward stochastic HJB PDE
with bounded partials on `[0, T] × ℝ`, quadratic-growth running cost `P.runningCost`, and a
Lipschitz Markov feedback policy `π` attaining the HJB infimum pointwise on `[0, T] × ℝ`, the
closed-loop strong controlled system `S*` generated by `π` via
`exists_unique_markov_feedback_wiener_sde` attains `S*.cost = V(0, P.x₀)` and minimizes
expected horizon cost over all strong admissible controlled systems `S : StrongControlledSystem P`.
This differs from [yongzhou1999] (Chapter 5, Theorem 5.1) by working with `wienerMeasure` paths. -/
@[main_result, cite yongzhou1999 "Chapter 5, Theorem 5.1, Stochastic Verification Theorem"
  (relation := adapted)]
theorem stochastic_verification {T : ℝ≥0} {U_set : Set ℝ}
    (P : StochasticControlProblem T U_set)
    (hUc : IsCompact U_set)
    (hb_cont : Continuous (Function.uncurry P.drift))
    (hσ_cont : Continuous (Function.uncurry P.diffusion))
    (hℓ_cont : Continuous (Function.uncurry P.runningCost))
    {Lb : ℝ≥0} (hb_lip : ∀ a, LipschitzWith Lb (fun x ↦ P.drift x a))
    {Cb Cℓ : ℝ} (hb_growth : ∀ a, |P.drift 0 a| ≤ Cb * (1 + |a|))
    (hℓ_quad : ∀ x a, |P.runningCost x a| ≤ Cℓ * (1 + x ^ 2 + a ^ 2))
    {V V_t V_x V_xx : ℝ → ℝ → ℝ}
    (hHJB : IsClassicalStochasticHJBSolution T P.drift P.diffusion P.runningCost P.terminalCost
      U_set V V_t V_x V_xx)
    {C₀ C₁ C₂ : ℝ}
    (hC₀ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_t t x| ≤ C₀)
    (hC₁ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_x t x| ≤ C₁)
    (hC₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_xx t x| ≤ C₂)
    (π : MarkovFeedback U_set) {Lbπ Lσπ : ℝ≥0} {Cπ : ℝ}
    (hπ : IsLipschitzMarkovFeedback P.drift P.diffusion π Lbπ Lσπ Cπ)
    (hπ_min : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      V_t t x + P.runningCost x (π.policy x) +
        controlledGenerator P.drift P.diffusion x (π.policy x) (V_x t x) (V_xx t x) = 0) :
    ∃ S_star : StrongControlledSystem P,
      S_star.cost = V 0 P.x₀ ∧
      ∀ S : StrongControlledSystem P, S_star.cost ≤ S.cost := by
  obtain ⟨X_star, H_star, u_star, hu_eq, _, hX_star, _⟩ :=
    exists_unique_markov_feedback_wiener_sde T π hπ P.x₀
  let S_star : StrongControlledSystem P := ⟨u_star, X_star, H_star, hX_star⟩
  have hℓ_all : ∀ S : StrongControlledSystem P, Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      P.runningCost (S.state z.1 z.2) (S.control.process z.1 z.2))
      ((timeMeasureT T).prod wienerMeasure) := fun S ↦
    controlled_runningCost_integrable_of_quad hℓ_cont.measurable hℓ_quad S.control S.isSolution
  have hg_all : ∀ S : StrongControlledSystem P,
      Integrable (fun ω ↦ P.terminalCost (S.state T ω)) wienerMeasure := by
    intro S
    have hdyn := controlled_wiener_dynkin_td S.control S.isSolution
      hb_cont.measurable hb_lip hb_growth hHJB.hasDerivAt_t hHJB.hasDerivAt_x hHJB.hasDerivAt_xx
      hHJB.cont_t hHJB.cont_x hHJB.cont_xx hC₀ hC₁ hC₂
    simpa only [hHJB.terminal] using hdyn.1
  have hmin_star : ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ) ∂((timeMeasureT T).prod wienerMeasure),
      V_t (z.1 : ℝ) (S_star.state z.1 z.2) +
        P.runningCost (S_star.state z.1 z.2) (S_star.control.process z.1 z.2) +
        controlledGenerator P.drift P.diffusion (S_star.state z.1 z.2)
          (S_star.control.process z.1 z.2)
          (V_x (z.1 : ℝ) (S_star.state z.1 z.2)) (V_xx (z.1 : ℝ) (S_star.state z.1 z.2)) = 0 := by
    filter_upwards [ae_fst_mem_restrict_prod measurableSet_Ioc] with z hz
    have hzT : (z.1 : ℝ) ∈ Icc (0 : ℝ) T := ⟨z.1.coe_nonneg, NNReal.coe_le_coe.mpr hz.2⟩
    change V_t (z.1 : ℝ) (X_star z.1 z.2) +
        P.runningCost (X_star z.1 z.2) (u_star.process z.1 z.2) +
        controlledGenerator P.drift P.diffusion (X_star z.1 z.2) (u_star.process z.1 z.2)
          (V_x (z.1 : ℝ) (X_star z.1 z.2)) (V_xx (z.1 : ℝ) (X_star z.1 z.2)) = 0
    rw [hu_eq z.1 z.2]
    exact hπ_min (z.1 : ℝ) hzT (X_star z.1 z.2)
  obtain ⟨hcost, hopt⟩ := stochastic_verification_of_minimizing_control P hUc
    (fun x ↦ hb_cont.comp (continuous_const.prodMk continuous_id))
    (fun x ↦ hσ_cont.comp (continuous_const.prodMk continuous_id))
    (fun x ↦ hℓ_cont.comp (continuous_const.prodMk continuous_id))
    hb_cont.measurable hb_lip hb_growth hHJB hC₀ hC₁ hC₂ S_star (hℓ_all S_star) hmin_star
  exact ⟨S_star, hcost, fun S ↦ hopt S (hℓ_all S) (hg_all S)⟩

end Stochastic

end OptimalControl

end OptimizationDynamics
