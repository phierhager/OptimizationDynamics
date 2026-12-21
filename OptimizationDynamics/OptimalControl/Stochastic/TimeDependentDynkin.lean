/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.GeneratorHJB
public import OptimizationDynamics.Probability.WienerExpectations
import OptimizationDynamics.Probability.WienerIntervals
import OptimizationDynamics.Probability.WienerStopping
import OptimizationDynamics.Probability.WienerPathMoments

/-! # Time-dependent Dynkin formulas and controlled L² increment estimates

This module provides reusable time-dependent stochastic calculus lemmas for controlled Wiener
SDEs on `[0, T]`:
- **`wiener_ito_dynkin_td_subinterval`**, **`controlled_wiener_dynkin_td_subinterval`**, and
  **`controlled_wiener_dynkin_td`**: time-dependent `C^{1,2}` Dynkin expectation formulas with
  bounded partials on `[0, T] × ℝ`, derived by time-step freezing and dominated convergence.
- **`integral_gronwall_le`** and **`controlled_wiener_increment_second_moment_le`**:
  Picard-iteration integral Grönwall inequality and uniform `O(h)` small-time `L²` displacement
  bounds for controlled Wiener SDEs with bounded controls.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace OptimizationDynamics.OptimalControl.Stochastic

open MathFin.ItoIntegralL2 (timeMeasure measurableEmbedding_nnrealCoe)
open MathFin.FilteredIto.CommonPredictable (trimMeasureT timeMeasureT)

/-! ### Time-dependent Dynkin identity on subintervals -/

/-- Space-time drift integrand `V_t(r, X_r) + β_r V_x(r, X_r) + ½ γ_r² V_{xx}(r, X_r)` for a
time-dependent `C^{1,2}` test function `(V_t, V_x, V_{xx})`. -/
def wienerTimeSpaceDriftIntegrand (T : ℝ≥0) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    (V_t V_x V_xx : ℝ → ℝ → ℝ) (r : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : ℝ :=
  V_t (r : ℝ) (wienerItoProcess T x₀ β γ r ω) +
    wienerItoDriftIntegrand T x₀ β γ (V_x (r : ℝ)) (V_xx (r : ℝ)) r ω

/-- Almost-everywhere first coordinate membership for `(timeMeasure.restrict s).prod wienerMeasure`.
-/
theorem ae_fst_mem_restrict_prod {s : Set ℝ≥0} (hs : MeasurableSet s) :
    ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ) ∂((timeMeasure.restrict s).prod wienerMeasure), z.1 ∈ s :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hs)

/-- Rewrites a `timeMeasure` set integral over `Ioc a b` as a Lebesgue integral over
`Ioc (a : ℝ) (b : ℝ)`. -/
theorem timeMeasure_integral_Ioc (a b : ℝ≥0) (f : ℝ → ℝ) :
    (∫ r in Ioc a b, f (r : ℝ) ∂timeMeasure) =
      ∫ s in Ioc (a : ℝ) (b : ℝ), f s := by
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) timeMeasure =
      volume.restrict (Set.range ((↑) : ℝ≥0 → ℝ)) := by
    rw [timeMeasure, measurableEmbedding_nnrealCoe.map_comap]
  have hIoc_sub : Ioc (a : ℝ) (b : ℝ) ⊆ Set.range ((↑) : ℝ≥0 → ℝ) := by
    intro x hx
    exact ⟨⟨x, le_trans a.coe_nonneg hx.1.le⟩, rfl⟩
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (a : ℝ) (b : ℝ) = Ioc a b := by
    ext r
    simp only [mem_preimage, mem_Ioc, NNReal.coe_lt_coe, NNReal.coe_le_coe]
  calc
    (∫ r in Ioc a b, f (r : ℝ) ∂timeMeasure)
        = ∫ r in ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (a : ℝ) (b : ℝ), f (r : ℝ) ∂timeMeasure := by
      rw [hpre]
    _ = ∫ s in Ioc (a : ℝ) (b : ℝ), f s ∂(Measure.map ((↑) : ℝ≥0 → ℝ) timeMeasure) := by
      exact (measurableEmbedding_nnrealCoe.setIntegral_map (s := Ioc (a : ℝ) b) f).symm
    _ = ∫ s in Ioc (a : ℝ) (b : ℝ), f s ∂(volume.restrict (Set.range ((↑) : ℝ≥0 → ℝ))) := by
      rw [hmap]
    _ = ∫ s in Ioc (a : ℝ) (b : ℝ), f s := by
      rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hIoc_sub]

private theorem wiener_ito_dynkin_at_subinterval {T a b_t : ℝ≥0} (hab : a ≤ b_t)
    (hbT : b_t ≤ T) (x₀ : ℝ) (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hf'' : Continuous f'')
    {C₁ C₂ : ℝ} (hf1 : ∀ x, |f' x| ≤ C₁) (hf2 : ∀ x, |f'' x| ≤ C₂) :
    Integrable (fun ω ↦ f (wienerItoProcess T x₀ β γ a ω)) wienerMeasure ∧
    Integrable (fun ω ↦ f (wienerItoProcess T x₀ β γ b_t ω)) wienerMeasure ∧
    (∫ ω, f (wienerItoProcess T x₀ β γ b_t ω) ∂wienerMeasure) -
        (∫ ω, f (wienerItoProcess T x₀ β γ a ω) ∂wienerMeasure) =
      ∫ r in Ioc a b_t,
        (∫ ω, wienerItoDriftIntegrand T x₀ β γ f' f'' r ω ∂wienerMeasure) ∂timeMeasure := by
  have haT : a ≤ T := hab.trans hbT
  obtain ⟨hFa, hdyna⟩ := wiener_ito_dynkin_at T a haT x₀ β γ hf hf' hf'' hf1 hf2
  obtain ⟨hFb, hdyn⟩ := wiener_ito_dynkin_at T b_t hbT x₀ β γ hf hf' hf'' hf1 hf2
  have hA := predictableL2_drift_correction_integrable T (wienerItoProcess T x₀ β γ)
    (wienerItoProcess_predictable T x₀ β γ) β γ
    (Differentiable.continuous fun x ↦ (hf' x).differentiableAt) hf'' hf1 hf2
  have hInt_T : Integrable
      (fun r ↦ ∫ ω, wienerItoDriftIntegrand T x₀ β γ f' f'' r ω ∂wienerMeasure)
      (timeMeasure.restrict (Ioc 0 T)) :=
    hA.integral_prod_left
  have hInt_b : IntegrableOn
      (fun r ↦ ∫ ω, wienerItoDriftIntegrand T x₀ β γ f' f'' r ω ∂wienerMeasure)
      (Ioc 0 b_t) timeMeasure :=
    hInt_T.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hbT) le_rfl)
  have hInt_a : IntegrableOn
      (fun r ↦ ∫ ω, wienerItoDriftIntegrand T x₀ β γ f' f'' r ω ∂wienerMeasure)
      (Ioc 0 a) timeMeasure :=
    hInt_b.mono_set (Ioc_subset_Ioc_right hab)
  have hInt_ab : IntegrableOn
      (fun r ↦ ∫ ω, wienerItoDriftIntegrand T x₀ β γ f' f'' r ω ∂wienerMeasure)
      (Ioc a b_t) timeMeasure :=
    hInt_b.mono_set (Ioc_subset_Ioc_left (bot_le : (0 : ℝ≥0) ≤ a))
  have hunion : Ioc 0 a ∪ Ioc a b_t = Ioc 0 b_t := Set.Ioc_union_Ioc_eq_Ioc bot_le hab
  have hdisj : Disjoint (Ioc 0 a) (Ioc a b_t) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ not_lt_of_ge h₁.2 h₂.1
  have hsplit : (∫ r in Ioc 0 b_t,
      (∫ ω, wienerItoDriftIntegrand T x₀ β γ f' f'' r ω ∂wienerMeasure) ∂timeMeasure) =
      (∫ r in Ioc 0 a,
        (∫ ω, wienerItoDriftIntegrand T x₀ β γ f' f'' r ω ∂wienerMeasure) ∂timeMeasure) +
      ∫ r in Ioc a b_t,
        (∫ ω, wienerItoDriftIntegrand T x₀ β γ f' f'' r ω ∂wienerMeasure) ∂timeMeasure := by
    rw [← hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hInt_a hInt_ab]
  refine ⟨hFa, hFb, ?_⟩
  linarith

private def gridPt (a b_t : ℝ≥0) (n k : ℕ) : ℝ≥0 :=
  a + (k : ℝ≥0) * ((b_t - a) / ((n + 1 : ℕ) : ℝ≥0))

private theorem gridPt_zero (a b_t : ℝ≥0) (n : ℕ) : gridPt a b_t n 0 = a := by
  simp [gridPt]

private theorem gridPt_last {a b_t : ℝ≥0} (hab : a ≤ b_t) (n : ℕ) :
    gridPt a b_t n (n + 1) = b_t := by
  simp only [gridPt]
  have hne : ((n + 1 : ℕ) : ℝ≥0) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hne, add_tsub_cancel_of_le hab]

private theorem gridPt_mono (a b_t : ℝ≥0) (n : ℕ) :
    Monotone (gridPt a b_t n) := by
  intro k₁ k₂ hk
  dsimp only [gridPt]
  gcongr

private theorem gridPt_le_right {a b_t : ℝ≥0} (hab : a ≤ b_t) (n k : ℕ)
    (hk : k ≤ n + 1) : gridPt a b_t n k ≤ b_t :=
  (gridPt_mono a b_t n hk).trans_eq (gridPt_last hab n)

private theorem left_le_gridPt (a b_t : ℝ≥0) (n k : ℕ) :
    a ≤ gridPt a b_t n k :=
  (gridPt_zero a b_t n).symm.trans_le (gridPt_mono a b_t n (Nat.zero_le k))

private theorem gridPt_sub_coe {a b_t : ℝ≥0} (hab : a ≤ b_t) (n k : ℕ) :
    (gridPt a b_t n (k + 1) : ℝ) - (gridPt a b_t n k : ℝ) =
      ((b_t : ℝ) - a) / ((n + 1 : ℕ) : ℝ) := by
  simp only [gridPt, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_sub hab]
  push_cast
  ring

private theorem gridPt_mem_Ioc_find {a b_t : ℝ≥0} (hab : a ≤ b_t) (n : ℕ) {r : ℝ≥0}
    (hr : r ∈ Ioc a b_t) :
    ∃ k < n + 1, r ∈ Ioc (gridPt a b_t n k) (gridPt a b_t n (k + 1)) := by
  classical
  have hex : ∃ m, r ≤ gridPt a b_t n m := ⟨n + 1, hr.2.trans_eq (gridPt_last hab n).symm⟩
  let m := Nat.find hex
  have hm_spec : r ≤ gridPt a b_t n m := Nat.find_spec hex
  have hm_ne : m ≠ 0 := by
    intro h0
    have hle : r ≤ a := by simpa [m, h0, gridPt_zero] using hm_spec
    exact (not_le_of_gt hr.1) hle
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have hk_lt : k < m := by omega
  have hlt : gridPt a b_t n k < r := lt_of_not_ge (Nat.find_min hex hk_lt)
  have hm_le : m ≤ n + 1 := Nat.find_min' hex (hr.2.trans_eq (gridPt_last hab n).symm)
  refine ⟨k, by omega, hlt, by simpa [hk] using hm_spec⟩

private theorem gridPt_Ioc_disjoint (a b_t : ℝ≥0) (n k₁ k₂ : ℕ)
    (hneq : k₁ ≠ k₂) :
    Disjoint (Ioc (gridPt a b_t n k₁) (gridPt a b_t n (k₁ + 1)))
      (Ioc (gridPt a b_t n k₂) (gridPt a b_t n (k₂ + 1))) := by
  wlog hlt : k₁ < k₂
  · exact (this a b_t n k₂ k₁ hneq.symm (lt_of_le_of_ne (not_lt.mp hlt) hneq.symm)).symm
  rw [Set.disjoint_left]
  intro r hr₁ hr₂
  have hle : gridPt a b_t n (k₁ + 1) ≤ gridPt a b_t n k₂ :=
    gridPt_mono a b_t n (Nat.succ_le_of_lt hlt)
  exact not_lt_of_ge (hr₁.2.trans hle) hr₂.1

private def tdBound (T : ℝ≥0) (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    (C₀ C₁ C₂ : ℝ) (z : ℝ≥0 × C(ℝ≥0, ℝ)) : ℝ :=
  |C₀| + (|C₁| * |β z| + 1 / 2 * (|C₂| * γ z ^ 2))

private theorem tdBound_integrable {T a b_t : ℝ≥0} (hbT : b_t ≤ T)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T) (C₀ C₁ C₂ : ℝ) :
    Integrable (tdBound T β γ C₀ C₁ C₂)
      ((timeMeasure.restrict (Ioc a b_t)).prod wienerMeasure) := by
  have hsub : (timeMeasure.restrict (Ioc a b_t)).prod wienerMeasure ≤
      (timeMeasure.restrict (Ioc 0 T)).prod wienerMeasure :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc bot_le hbT) le_rfl) le_rfl
  have hβ_mem : MemLp (⇑β) 2 ((timeMeasureT T).prod wienerMeasure) :=
    MathFin.FilteredIto.CommonPredictable.memLp_prod_of_lp T wienerFiltration β
  have hγ_mem : MemLp (⇑γ) 2 ((timeMeasureT T).prod wienerMeasure) :=
    MathFin.FilteredIto.CommonPredictable.memLp_prod_of_lp T wienerFiltration γ
  have hβ_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ |β z|)
      ((timeMeasureT T).prod wienerMeasure) :=
    (hβ_mem.integrable (by norm_num)).norm
  have hγ2_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ γ z ^ 2)
      ((timeMeasureT T).prod wienerMeasure) := by
    simpa [Real.norm_eq_abs, sq_abs] using hγ_mem.integrable_sq
  have h1 : Integrable (fun _ : ℝ≥0 × C(ℝ≥0, ℝ) ↦ |C₀|)
      ((timeMeasureT T).prod wienerMeasure) := integrable_const |C₀|
  have h2 : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ |C₁| * |β z|)
      ((timeMeasureT T).prod wienerMeasure) := hβ_int.const_mul |C₁|
  have h3 : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ 1 / 2 * (|C₂| * γ z ^ 2))
      ((timeMeasureT T).prod wienerMeasure) := (hγ2_int.const_mul |C₂|).const_mul (1 / 2)
  exact (h1.add (h2.add h3)).mono_measure hsub

private theorem abs_drift_add_le {vt vx vxx βv γv C₀ C₁ C₂ : ℝ}
    (h0 : |vt| ≤ C₀) (h1 : |vx| ≤ C₁) (h2 : |vxx| ≤ C₂) :
    |vt + (vx * βv + 1 / 2 * (vxx * γv ^ 2))| ≤
      |C₀| + (|C₁| * |βv| + 1 / 2 * (|C₂| * γv ^ 2)) := by
  have hb0 : |vt| ≤ |C₀| := h0.trans (le_abs_self C₀)
  have hb1 : |vx * βv| ≤ |C₁| * |βv| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (h1.trans (le_abs_self C₁)) (abs_nonneg _)
  have hb2 : |1 / 2 * (vxx * γv ^ 2)| ≤ 1 / 2 * (|C₂| * γv ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_mul,
      abs_of_nonneg (sq_nonneg γv)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (h2.trans (le_abs_self C₂)) (sq_nonneg γv)) (by norm_num)
  exact (abs_add_le _ _).trans (add_le_add hb0 ((abs_add_le _ _).trans (add_le_add hb1 hb2)))

private def tdStepTerm (T a b_t : ℝ≥0) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    (V_t V_x V_xx : ℝ → ℝ → ℝ) (n k : ℕ) (z : ℝ≥0 × C(ℝ≥0, ℝ)) : ℝ :=
  (Ioc (gridPt a b_t n k) (gridPt a b_t n (k + 1))).indicator (fun _ ↦
    V_t (z.1 : ℝ) (wienerItoProcess T x₀ β γ (gridPt a b_t n (k + 1)) z.2) +
      wienerItoDriftIntegrand T x₀ β γ (V_x (gridPt a b_t n k : ℝ))
        (V_xx (gridPt a b_t n k : ℝ)) z.1 z.2) z.1

private def tdStepIntegrand (T a b_t : ℝ≥0) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    (V_t V_x V_xx : ℝ → ℝ → ℝ) (n : ℕ) (z : ℝ≥0 × C(ℝ≥0, ℝ)) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), tdStepTerm T a b_t x₀ β γ V_t V_x V_xx n k z

private theorem tdStepTerm_integrable {T a b_t : ℝ≥0} (hab : a ≤ b_t) (hbT : b_t ≤ T)
    (x₀ : ℝ) (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    {V_t V_x V_xx : ℝ → ℝ → ℝ}
    (hVtc : Continuous (Function.uncurry V_t))
    (hVxc : Continuous (Function.uncurry V_x))
    (hVxxc : Continuous (Function.uncurry V_xx))
    {C₀ C₁ C₂ : ℝ}
    (hC₀ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_t t x| ≤ C₀)
    (hC₁ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_x t x| ≤ C₁)
    (hC₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_xx t x| ≤ C₂)
    (n k : ℕ) (hk : k < n + 1) :
    Integrable (tdStepTerm T a b_t x₀ β γ V_t V_x V_xx n k)
      ((timeMeasure.restrict (Ioc a b_t)).prod wienerMeasure) := by
  let μab := (timeMeasure.restrict (Ioc a b_t)).prod wienerMeasure
  let X := wienerItoProcess T x₀ β γ
  let t₀ := gridPt a b_t n k
  let t₁ := gridPt a b_t n (k + 1)
  have ht₀_T : t₀ ≤ T := (gridPt_le_right hab n k (by omega)).trans hbT
  have ht₀_Icc : (t₀ : ℝ) ∈ Icc (0 : ℝ) T := ⟨t₀.coe_nonneg, NNReal.coe_le_coe.mpr ht₀_T⟩
  have hX_meas : Measurable (Function.uncurry X) :=
    (wienerItoProcess_predictable T x₀ β γ).measurable.mono
      wienerFiltration.predictable_le_prod le_rfl
  have hX₁_meas : Measurable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ X t₁ z.2) :=
    (hX_meas.comp (measurable_const.prodMk measurable_id)).comp measurable_snd
  have hsubT : μab ≤ (timeMeasureT T).prod wienerMeasure :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc bot_le hbT) le_rfl) le_rfl
  have hβ_aem : AEStronglyMeasurable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ β (z.1, z.2)) μab :=
    (MathFin.FilteredIto.CommonPredictable.memLp_prod_of_lp T wienerFiltration
      β).aestronglyMeasurable.mono_measure hsubT
  have hγ_aem : AEStronglyMeasurable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ γ (z.1, z.2)) μab :=
    (MathFin.FilteredIto.CommonPredictable.memLp_prod_of_lp T wienerFiltration
      γ).aestronglyMeasurable.mono_measure hsubT
  have hm1 : AEStronglyMeasurable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ V_t (z.1 : ℝ) (X t₁ z.2)) μab :=
    (hVtc.measurable.comp
      ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk hX₁_meas)).aestronglyMeasurable
  have hvx : AEStronglyMeasurable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ V_x t₀ (X z.1 z.2)) μab :=
    ((hVxc.comp (continuous_const.prodMk continuous_id)).measurable.comp
      hX_meas).aestronglyMeasurable
  have hvxx : AEStronglyMeasurable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ V_xx t₀ (X z.1 z.2)) μab :=
    ((hVxxc.comp (continuous_const.prodMk continuous_id)).measurable.comp
      hX_meas).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      wienerItoDriftIntegrand T x₀ β γ (V_x t₀) (V_xx t₀) z.1 z.2) μab :=
    (hvx.mul hβ_aem).add (aestronglyMeasurable_const.mul (hvxx.mul (hγ_aem.pow 2)))
  have hm_ind : AEStronglyMeasurable (tdStepTerm T a b_t x₀ β γ V_t V_x V_xx n k) μab := by
    have hset : MeasurableSet {z : ℝ≥0 × C(ℝ≥0, ℝ) | z.1 ∈ Ioc t₀ t₁} :=
      measurableSet_Ioc.preimage measurable_fst
    exact (hm1.add hm2).indicator hset
  refine (tdBound_integrable hbT β γ C₀ C₁ C₂).mono' hm_ind ?_
  filter_upwards [ae_fst_mem_restrict_prod measurableSet_Ioc] with z hz
  have hzT : (z.1 : ℝ) ∈ Icc (0 : ℝ) T :=
    ⟨z.1.coe_nonneg, NNReal.coe_le_coe.mpr (hz.2.trans hbT)⟩
  dsimp only [tdStepTerm, tdBound]
  rw [Real.norm_eq_abs]
  by_cases hmem : z.1 ∈ Ioc t₀ t₁
  · rw [Set.indicator_of_mem hmem]
    exact abs_drift_add_le (hC₀ _ hzT _) (hC₁ _ ht₀_Icc _) (hC₂ _ ht₀_Icc _)
  · rw [Set.indicator_of_notMem hmem, abs_zero]
    have hβ0 : 0 ≤ |C₁| * |β z| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hγ0 : 0 ≤ 1 / 2 * (|C₂| * γ z ^ 2) := by positivity
    linarith [abs_nonneg C₀]

private theorem tdStepIntegrand_integral_eq {T a b_t : ℝ≥0} (hab : a ≤ b_t) (hbT : b_t ≤ T)
    (x₀ : ℝ) (β γ : PredictableL2 wienerMeasure wienerFiltration T)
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
    (n : ℕ) :
    (∫ z, tdStepIntegrand T a b_t x₀ β γ V_t V_x V_xx n z
        ∂((timeMeasure.restrict (Ioc a b_t)).prod wienerMeasure)) =
      (∫ ω, V b_t (wienerItoProcess T x₀ β γ b_t ω) ∂wienerMeasure) -
        ∫ ω, V a (wienerItoProcess T x₀ β γ a ω) ∂wienerMeasure := by
  let μab := (timeMeasure.restrict (Ioc a b_t)).prod wienerMeasure
  let X := wienerItoProcess T x₀ β γ
  have hX_meas : Measurable (Function.uncurry X) :=
    (wienerItoProcess_predictable T x₀ β γ).measurable.mono
      wienerFiltration.predictable_le_prod le_rfl
  have hsum_int : (∫ z, tdStepIntegrand T a b_t x₀ β γ V_t V_x V_xx n z ∂μab) =
      ∑ k ∈ Finset.range (n + 1), ∫ z, tdStepTerm T a b_t x₀ β γ V_t V_x V_xx n k z ∂μab := by
    simpa only [tdStepIntegrand] using integral_finsetSum _ fun k hk ↦
      tdStepTerm_integrable hab hbT x₀ β γ hVtc hVxc hVxxc hC₀ hC₁ hC₂ n k
        (Finset.mem_range.mp hk)
  have hterm_eq : ∀ k ∈ Finset.range (n + 1),
      (∫ z, tdStepTerm T a b_t x₀ β γ V_t V_x V_xx n k z ∂μab) =
        (∫ ω, V (gridPt a b_t n (k + 1)) (X (gridPt a b_t n (k + 1)) ω) ∂wienerMeasure) -
        (∫ ω, V (gridPt a b_t n k) (X (gridPt a b_t n k) ω) ∂wienerMeasure) := by
    intro k hk
    have hk_lt : k < n + 1 := Finset.mem_range.mp hk
    let t₀ := gridPt a b_t n k
    let t₁ := gridPt a b_t n (k + 1)
    have ht₀_le : t₀ ≤ t₁ := gridPt_mono a b_t n (Nat.le_succ k)
    have ha_t₀ : a ≤ t₀ := left_le_gridPt a b_t n k
    have ht₁_b : t₁ ≤ b_t := gridPt_le_right hab n (k + 1) (by omega)
    have ht₀_T : t₀ ≤ T := (ht₀_le.trans ht₁_b).trans hbT
    have ht₁_T : t₁ ≤ T := ht₁_b.trans hbT
    have ht₀_Icc : (t₀ : ℝ) ∈ Icc (0 : ℝ) T := ⟨t₀.coe_nonneg, NNReal.coe_le_coe.mpr ht₀_T⟩
    have ht₁_Icc : (t₁ : ℝ) ∈ Icc (0 : ℝ) T := ⟨t₁.coe_nonneg, NNReal.coe_le_coe.mpr ht₁_T⟩
    have hIoc_sub : Ioc t₀ t₁ ⊆ Ioc a b_t := Ioc_subset_Ioc ha_t₀ ht₁_b
    let μk := (timeMeasure.restrict (Ioc t₀ t₁)).prod wienerMeasure
    have : IsFiniteMeasure (timeMeasure.restrict (Ioc t₀ t₁)) :=
      ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
          exact ENNReal.ofReal_lt_top⟩
    have hpart1 : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ V_t (z.1 : ℝ) (X t₁ z.2)) μk := by
      have hX₁_meas : Measurable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ X t₁ z.2) :=
        (hX_meas.comp (measurable_const.prodMk measurable_id)).comp measurable_snd
      have hm1 : Measurable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ V_t (z.1 : ℝ) (X t₁ z.2)) :=
        hVtc.measurable.comp
          ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk hX₁_meas)
      refine (integrable_const |C₀|).mono' hm1.aestronglyMeasurable ?_
      filter_upwards [ae_fst_mem_restrict_prod measurableSet_Ioc] with z hz
      have hzT : (z.1 : ℝ) ∈ Icc (0 : ℝ) T :=
        ⟨z.1.coe_nonneg, NNReal.coe_le_coe.mpr ((hIoc_sub hz).2.trans hbT)⟩
      rw [Real.norm_eq_abs]
      exact (hC₀ _ hzT _).trans (le_abs_self C₀)
    have hpart2 : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        wienerItoDriftIntegrand T x₀ β γ (V_x t₀) (V_xx t₀) z.1 z.2) μk := by
      have hA0 := predictableL2_drift_correction_integrable T X
        (wienerItoProcess_predictable T x₀ β γ) β γ
        (Differentiable.continuous fun x ↦ (hVxx t₀ x).differentiableAt)
        (hVxxc.comp (continuous_const.prodMk continuous_id))
        (hC₁ t₀ ht₀_Icc) (hC₂ t₀ ht₀_Icc)
      exact hA0.mono_measure (Measure.prod_mono
        (Measure.restrict_mono (Ioc_subset_Ioc bot_le ht₁_T) le_rfl) le_rfl)
    have hstep_as_prod : (∫ z, tdStepTerm T a b_t x₀ β γ V_t V_x V_xx n k z ∂μab) =
        (∫ z, V_t (z.1 : ℝ) (X t₁ z.2) ∂μk) +
          ∫ z, wienerItoDriftIntegrand T x₀ β γ (V_x t₀) (V_xx t₀) z.1 z.2 ∂μk := by
      have hind : (∫ z, tdStepTerm T a b_t x₀ β γ V_t V_x V_xx n k z ∂μab) =
          ∫ z in Ioc t₀ t₁ ×ˢ univ,
            (V_t (z.1 : ℝ) (X t₁ z.2) +
              wienerItoDriftIntegrand T x₀ β γ (V_x t₀) (V_xx t₀) z.1 z.2) ∂μab := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
        · refine setIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ) ?_
          intro z hz
          exact Set.indicator_of_mem hz.1 _
        · intro z hz
          have hz' : z.1 ∉ Ioc t₀ t₁ := fun h ↦ hz ⟨h, Set.mem_univ _⟩
          exact Set.indicator_of_notMem hz' _
      have hμk_eq : μab.restrict (Ioc t₀ t₁ ×ˢ univ) = μk := by
        dsimp only [μab, μk]
        rw [Measure.restrict_prod_eq_prod_univ,
          Measure.restrict_restrict (measurableSet_Ioc.prod MeasurableSet.univ),
          Set.prod_inter_prod, univ_inter, inter_eq_left.mpr hIoc_sub,
          ← Measure.restrict_prod_eq_prod_univ]
      rw [hind, hμk_eq, integral_add hpart1 hpart2]
    have hdyn_space := wiener_ito_dynkin_at_subinterval ht₀_le ht₁_T x₀ β γ
      (hVx t₀) (hVxx t₀) (hVxxc.comp (continuous_const.prodMk continuous_id))
      (hC₁ t₀ ht₀_Icc) (hC₂ t₀ ht₀_Icc)
    have hdyn_space_eq : (∫ z, wienerItoDriftIntegrand T x₀ β γ (V_x t₀) (V_xx t₀) z.1 z.2 ∂μk) =
        (∫ ω, V t₀ (X t₁ ω) ∂wienerMeasure) - ∫ ω, V t₀ (X t₀ ω) ∂wienerMeasure := by
      rw [integral_prod _ hpart2]
      exact hdyn_space.2.2.symm
    have htime_ftc : ∀ ω, (∫ r in Ioc t₀ t₁, V_t (r : ℝ) (X t₁ ω) ∂timeMeasure) =
        V t₁ (X t₁ ω) - V t₀ (X t₁ ω) := by
      intro ω
      rw [timeMeasure_integral_Ioc t₀ t₁ (fun s ↦ V_t s (X t₁ ω))]
      have hleR : (t₀ : ℝ) ≤ (t₁ : ℝ) := NNReal.coe_le_coe.mpr ht₀_le
      rw [← intervalIntegral.integral_of_le hleR]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hVt s (X t₁ ω))
        ((hVtc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
    have hVt_int_all : Integrable (fun ω ↦ V t₁ (X t₁ ω)) wienerMeasure :=
      (wiener_ito_dynkin_at T t₁ ht₁_T x₀ β γ (hVx t₁) (hVxx t₁)
        (hVxxc.comp (continuous_const.prodMk continuous_id))
        (hC₁ t₁ ht₁_Icc) (hC₂ t₁ ht₁_Icc)).1
    have htime_eq : (∫ z, V_t (z.1 : ℝ) (X t₁ z.2) ∂μk) =
        (∫ ω, V t₁ (X t₁ ω) ∂wienerMeasure) - ∫ ω, V t₀ (X t₁ ω) ∂wienerMeasure := by
      rw [integral_prod_symm _ hpart1]
      simp_rw [htime_ftc]
      exact integral_sub hVt_int_all hdyn_space.2.1
    rw [hstep_as_prod, htime_eq, hdyn_space_eq]
    ring
  rw [hsum_int, Finset.sum_congr rfl hterm_eq,
    Finset.sum_range_sub (fun k ↦ ∫ ω, V (gridPt a b_t n k) (X (gridPt a b_t n k) ω)
      ∂wienerMeasure) (n + 1),
    gridPt_zero, gridPt_last hab]

private theorem tdStepIntegrand_norm_le {T a b_t : ℝ≥0} (hab : a ≤ b_t) (hbT : b_t ≤ T)
    (x₀ : ℝ) (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    {V_t V_x V_xx : ℝ → ℝ → ℝ}
    {C₀ C₁ C₂ : ℝ}
    (hC₀ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_t t x| ≤ C₀)
    (hC₁ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_x t x| ≤ C₁)
    (hC₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_xx t x| ≤ C₂)
    (n : ℕ) :
    ∀ᵐ z ∂((timeMeasure.restrict (Ioc a b_t)).prod wienerMeasure),
      ‖tdStepIntegrand T a b_t x₀ β γ V_t V_x V_xx n z‖ ≤ tdBound T β γ C₀ C₁ C₂ z := by
  let X := wienerItoProcess T x₀ β γ
  filter_upwards [ae_fst_mem_restrict_prod measurableSet_Ioc] with z hz
  have hzT : (z.1 : ℝ) ∈ Icc (0 : ℝ) T :=
    ⟨z.1.coe_nonneg, NNReal.coe_le_coe.mpr (hz.2.trans hbT)⟩
  obtain ⟨k₀, hk₀, hmem₀⟩ := gridPt_mem_Ioc_find hab n hz
  have hsum_single : tdStepIntegrand T a b_t x₀ β γ V_t V_x V_xx n z =
      V_t (z.1 : ℝ) (X (gridPt a b_t n (k₀ + 1)) z.2) +
        wienerItoDriftIntegrand T x₀ β γ (V_x (gridPt a b_t n k₀ : ℝ))
          (V_xx (gridPt a b_t n k₀ : ℝ)) z.1 z.2 := by
    dsimp only [tdStepIntegrand]
    rw [Finset.sum_eq_single k₀]
    · dsimp only [tdStepTerm]
      exact Set.indicator_of_mem hmem₀ _
    · intro k _ hkne
      have hnot : z.1 ∉ Ioc (gridPt a b_t n k) (gridPt a b_t n (k + 1)) :=
        Set.disjoint_left.mp (gridPt_Ioc_disjoint a b_t n k k₀ hkne).symm hmem₀
      dsimp only [tdStepTerm]
      exact Set.indicator_of_notMem hnot _
    · intro hk_not
      exact absurd (Finset.mem_range.mpr hk₀) hk_not
  rw [hsum_single, Real.norm_eq_abs]
  let t₀ := gridPt a b_t n k₀
  have ht₀_T : t₀ ≤ T := (gridPt_le_right hab n k₀ (by omega)).trans hbT
  have ht₀_Icc : (t₀ : ℝ) ∈ Icc (0 : ℝ) T := ⟨t₀.coe_nonneg, NNReal.coe_le_coe.mpr ht₀_T⟩
  dsimp only [wienerItoDriftIntegrand, tdBound]
  exact abs_drift_add_le (hC₀ _ hzT _) (hC₁ _ ht₀_Icc _) (hC₂ _ ht₀_Icc _)

private theorem tdStepIntegrand_tendsto_ae {T a b_t : ℝ≥0} (hab : a ≤ b_t) (hbT : b_t ≤ T)
    (x₀ : ℝ) (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    {V_t V_x V_xx : ℝ → ℝ → ℝ}
    (hVtc : Continuous (Function.uncurry V_t))
    (hVxc : Continuous (Function.uncurry V_x))
    (hVxxc : Continuous (Function.uncurry V_xx)) :
    ∀ᵐ z ∂((timeMeasure.restrict (Ioc a b_t)).prod wienerMeasure),
      Tendsto (fun n ↦ tdStepIntegrand T a b_t x₀ β γ V_t V_x V_xx n z) atTop
        (𝓝 (wienerTimeSpaceDriftIntegrand T x₀ β γ V_t V_x V_xx z.1 z.2)) := by
  let X := wienerItoProcess T x₀ β γ
  have hcont_prod : ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ)
      ∂((timeMeasure.restrict (Ioc a b_t)).prod wienerMeasure),
      ContinuousOn (fun t ↦ X t z.2) (Icc 0 T) :=
    Measure.quasiMeasurePreserving_snd.ae (wienerItoProcess_continuousOn T x₀ β γ)
  filter_upwards [ae_fst_mem_restrict_prod measurableSet_Ioc, hcont_prod] with z hz hXc
  let kSeq : ℕ → ℕ := fun n ↦ Classical.choose (gridPt_mem_Ioc_find hab n hz)
  have hk_spec : ∀ n, kSeq n < n + 1 ∧
      z.1 ∈ Ioc (gridPt a b_t n (kSeq n)) (gridPt a b_t n (kSeq n + 1)) :=
    fun n ↦ Classical.choose_spec (gridPt_mem_Ioc_find hab n hz)
  have hstep_z : ∀ n, tdStepIntegrand T a b_t x₀ β γ V_t V_x V_xx n z =
      V_t (z.1 : ℝ) (X (gridPt a b_t n (kSeq n + 1)) z.2) +
        wienerItoDriftIntegrand T x₀ β γ (V_x (gridPt a b_t n (kSeq n) : ℝ))
          (V_xx (gridPt a b_t n (kSeq n) : ℝ)) z.1 z.2 := by
    intro n
    dsimp only [tdStepIntegrand]
    rw [Finset.sum_eq_single (kSeq n)]
    · dsimp only [tdStepTerm]
      exact Set.indicator_of_mem (hk_spec n).2 _
    · intro k _ hkne
      have hnot : z.1 ∉ Ioc (gridPt a b_t n k) (gridPt a b_t n (k + 1)) :=
        Set.disjoint_left.mp (gridPt_Ioc_disjoint a b_t n k (kSeq n) hkne).symm (hk_spec n).2
      dsimp only [tdStepTerm]
      exact Set.indicator_of_notMem hnot _
    · intro hk_not
      exact absurd (Finset.mem_range.mpr (hk_spec n).1) hk_not
  simp_rw [hstep_z]
  have hdiv_tendsto : Tendsto (fun n : ℕ ↦ ((b_t : ℝ) - a) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have ht₀_lim : Tendsto (fun n ↦ (gridPt a b_t n (kSeq n) : ℝ)) atTop (𝓝 (z.1 : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_const_nhds.sub hdiv_tendsto :
        Tendsto (fun n : ℕ ↦ (z.1 : ℝ) - ((b_t : ℝ) - a) / ((n + 1 : ℕ) : ℝ))
          atTop (𝓝 (z.1 : ℝ)))
      tendsto_const_nhds ?_ ?_
    · filter_upwards with n
      have hsub := gridPt_sub_coe hab n (kSeq n)
      have hle := NNReal.coe_le_coe.mpr (hk_spec n).2.2
      linarith
    · filter_upwards with n
      exact (NNReal.coe_lt_coe.mpr (hk_spec n).2.1).le
  have ht₁_lim : Tendsto (fun n ↦ gridPt a b_t n (kSeq n + 1)) atTop (𝓝 z.1) := by
    rw [← NNReal.tendsto_coe]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hdiv_tendsto :
        Tendsto (fun n : ℕ ↦ (z.1 : ℝ) + ((b_t : ℝ) - a) / ((n + 1 : ℕ) : ℝ))
          atTop (𝓝 (z.1 : ℝ))) ?_ ?_
    · filter_upwards with n
      exact NNReal.coe_le_coe.mpr (hk_spec n).2.2
    · filter_upwards with n
      have hsub := gridPt_sub_coe hab n (kSeq n)
      have hlt_k := NNReal.coe_lt_coe.mpr (hk_spec n).2.1
      linarith
  have hz_Icc : z.1 ∈ Icc 0 T := ⟨bot_le, hz.2.trans hbT⟩
  have ht₁_mem : ∀ n, gridPt a b_t n (kSeq n + 1) ∈ Icc 0 T := fun n ↦ by
    have hk_lt := (hk_spec n).1
    exact ⟨bot_le, (gridPt_le_right hab n (kSeq n + 1) (by omega)).trans hbT⟩
  have hX_lim : Tendsto (fun n ↦ X (gridPt a b_t n (kSeq n + 1)) z.2) atTop (𝓝 (X z.1 z.2)) :=
    (hXc z.1 hz_Icc).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ ht₁_lim (Eventually.of_forall ht₁_mem))
  have hVt_lim : Tendsto (fun n ↦ V_t (z.1 : ℝ) (X (gridPt a b_t n (kSeq n + 1)) z.2))
      atTop (𝓝 (V_t (z.1 : ℝ) (X z.1 z.2))) :=
    (hVtc.continuousAt (x := ((z.1 : ℝ), X z.1 z.2))).tendsto.comp
      ((tendsto_const_nhds (x := (z.1 : ℝ))).prodMk_nhds hX_lim)
  have hVx_lim : Tendsto (fun n ↦ V_x (gridPt a b_t n (kSeq n) : ℝ) (X z.1 z.2))
      atTop (𝓝 (V_x (z.1 : ℝ) (X z.1 z.2))) :=
    (hVxc.continuousAt (x := ((z.1 : ℝ), X z.1 z.2))).tendsto.comp
      (ht₀_lim.prodMk_nhds (tendsto_const_nhds (x := X z.1 z.2)))
  have hVxx_lim : Tendsto (fun n ↦ V_xx (gridPt a b_t n (kSeq n) : ℝ) (X z.1 z.2))
      atTop (𝓝 (V_xx (z.1 : ℝ) (X z.1 z.2))) :=
    (hVxxc.continuousAt (x := ((z.1 : ℝ), X z.1 z.2))).tendsto.comp
      (ht₀_lim.prodMk_nhds (tendsto_const_nhds (x := X z.1 z.2)))
  dsimp only [wienerTimeSpaceDriftIntegrand, wienerItoDriftIntegrand]
  exact hVt_lim.add ((hVx_lim.mul tendsto_const_nhds).add
    (tendsto_const_nhds.mul (hVxx_lim.mul tendsto_const_nhds)))

/-- **Time-dependent Dynkin formula on a subinterval `[a, b_t] ⊆ [0, T]`** for `L²` Itô
processes and `C^{1,2}` functions `V(t, x)` with bounded derivatives on `[0, T] × ℝ`. -/
theorem wiener_ito_dynkin_td_subinterval {T a b_t : ℝ≥0} (hab : a ≤ b_t) (hbT : b_t ≤ T)
    (x₀ : ℝ) (β γ : PredictableL2 wienerMeasure wienerFiltration T)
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
    (hC₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_xx t x| ≤ C₂) :
    Integrable (fun ω ↦ V a (wienerItoProcess T x₀ β γ a ω)) wienerMeasure ∧
    Integrable (fun ω ↦ V b_t (wienerItoProcess T x₀ β γ b_t ω)) wienerMeasure ∧
    Integrable (Function.uncurry (wienerTimeSpaceDriftIntegrand T x₀ β γ V_t V_x V_xx))
      ((timeMeasure.restrict (Ioc a b_t)).prod wienerMeasure) ∧
    (∫ ω, V b_t (wienerItoProcess T x₀ β γ b_t ω) ∂wienerMeasure) -
        (∫ ω, V a (wienerItoProcess T x₀ β γ a ω) ∂wienerMeasure) =
      ∫ r in Ioc a b_t,
        (∫ ω, wienerTimeSpaceDriftIntegrand T x₀ β γ V_t V_x V_xx r ω ∂wienerMeasure)
          ∂timeMeasure := by
  let X := wienerItoProcess T x₀ β γ
  have hVa_int : Integrable (fun ω ↦ V a (X a ω)) wienerMeasure :=
    (wiener_ito_dynkin_at T a (hab.trans hbT) x₀ β γ (hVx a) (hVxx a)
      (hVxxc.comp (continuous_const.prodMk continuous_id))
      (hC₁ a ⟨a.coe_nonneg, NNReal.coe_le_coe.mpr (hab.trans hbT)⟩)
      (hC₂ a ⟨a.coe_nonneg, NNReal.coe_le_coe.mpr (hab.trans hbT)⟩)).1
  have hVb_int : Integrable (fun ω ↦ V b_t (X b_t ω)) wienerMeasure :=
    (wiener_ito_dynkin_at T b_t hbT x₀ β γ (hVx b_t) (hVxx b_t)
      (hVxxc.comp (continuous_const.prodMk continuous_id))
      (hC₁ b_t ⟨b_t.coe_nonneg, NNReal.coe_le_coe.mpr hbT⟩)
      (hC₂ b_t ⟨b_t.coe_nonneg, NNReal.coe_le_coe.mpr hbT⟩)).1
  let μab := (timeMeasure.restrict (Ioc a b_t)).prod wienerMeasure
  have hX_meas : Measurable (Function.uncurry X) :=
    (wienerItoProcess_predictable T x₀ β γ).measurable.mono
      wienerFiltration.predictable_le_prod le_rfl
  have hsubT : μab ≤ (timeMeasureT T).prod wienerMeasure :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc bot_le hbT) le_rfl) le_rfl
  have hβ_aem : AEStronglyMeasurable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ β (z.1, z.2)) μab :=
    (MathFin.FilteredIto.CommonPredictable.memLp_prod_of_lp T wienerFiltration
      β).aestronglyMeasurable.mono_measure hsubT
  have hγ_aem : AEStronglyMeasurable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ γ (z.1, z.2)) μab :=
    (MathFin.FilteredIto.CommonPredictable.memLp_prod_of_lp T wienerFiltration
      γ).aestronglyMeasurable.mono_measure hsubT
  have hVt_m : AEStronglyMeasurable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ V_t (z.1 : ℝ) (X z.1 z.2)) μab :=
    (hVtc.measurable.comp
      ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk hX_meas)).aestronglyMeasurable
  have hVx_m : AEStronglyMeasurable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ V_x (z.1 : ℝ) (X z.1 z.2)) μab :=
    (hVxc.measurable.comp
      ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk hX_meas)).aestronglyMeasurable
  have hVxx_m : AEStronglyMeasurable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ V_xx (z.1 : ℝ) (X z.1 z.2)) μab :=
    (hVxxc.measurable.comp
      ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk hX_meas)).aestronglyMeasurable
  have hlim_meas : AEStronglyMeasurable
      (Function.uncurry (wienerTimeSpaceDriftIntegrand T x₀ β γ V_t V_x V_xx)) μab :=
    hVt_m.add ((hVx_m.mul hβ_aem).add (aestronglyMeasurable_const.mul (hVxx_m.mul (hγ_aem.pow 2))))
  have hlim_int : Integrable
      (Function.uncurry (wienerTimeSpaceDriftIntegrand T x₀ β γ V_t V_x V_xx)) μab := by
    refine (tdBound_integrable hbT β γ C₀ C₁ C₂).mono' hlim_meas ?_
    filter_upwards [ae_fst_mem_restrict_prod measurableSet_Ioc] with z hz
    have hzT : (z.1 : ℝ) ∈ Icc (0 : ℝ) T :=
      ⟨z.1.coe_nonneg, NNReal.coe_le_coe.mpr (hz.2.trans hbT)⟩
    dsimp only [Function.uncurry, wienerTimeSpaceDriftIntegrand, wienerItoDriftIntegrand, tdBound]
    rw [Real.norm_eq_abs]
    exact abs_drift_add_le (hC₀ _ hzT _) (hC₁ _ hzT _) (hC₂ _ hzT _)
  refine ⟨hVa_int, hVb_int, hlim_int, ?_⟩
  have hstep_aemeas : ∀ n, AEStronglyMeasurable
      (tdStepIntegrand T a b_t x₀ β γ V_t V_x V_xx n) μab := fun n ↦
    (integrable_finsetSum _ fun k hk ↦
      tdStepTerm_integrable hab hbT x₀ β γ hVtc hVxc hVxxc hC₀ hC₁ hC₂ n k
        (Finset.mem_range.mp hk)).aestronglyMeasurable
  have htend := tendsto_integral_of_dominated_convergence (tdBound T β γ C₀ C₁ C₂) hstep_aemeas
    (tdBound_integrable hbT β γ C₀ C₁ C₂)
    (tdStepIntegrand_norm_le hab hbT x₀ β γ hC₀ hC₁ hC₂)
    (tdStepIntegrand_tendsto_ae hab hbT x₀ β γ hVtc hVxc hVxxc)
  have hconst_tend : Tendsto
      (fun n ↦ ∫ z, tdStepIntegrand T a b_t x₀ β γ V_t V_x V_xx n z ∂μab) atTop
      (𝓝 ((∫ ω, V b_t (X b_t ω) ∂wienerMeasure) - ∫ ω, V a (X a ω) ∂wienerMeasure)) := by
    have heq_fn : (fun n ↦ ∫ z, tdStepIntegrand T a b_t x₀ β γ V_t V_x V_xx n z ∂μab) =
        fun _ ↦ (∫ ω, V b_t (X b_t ω) ∂wienerMeasure) - ∫ ω, V a (X a ω) ∂wienerMeasure := by
      ext n
      exact tdStepIntegrand_integral_eq hab hbT x₀ β γ hVt hVx hVxx hVtc hVxc hVxxc
        hC₀ hC₁ hC₂ n
    rw [heq_fn]
    exact tendsto_const_nhds
  have heq_prod : (∫ ω, V b_t (X b_t ω) ∂wienerMeasure) -
      (∫ ω, V a (X a ω) ∂wienerMeasure) =
      ∫ z, Function.uncurry (wienerTimeSpaceDriftIntegrand T x₀ β γ V_t V_x V_xx) z ∂μab :=
    tendsto_nhds_unique hconst_tend htend
  rw [heq_prod, integral_prod _ hlim_int]
  rfl

/-- **Time-dependent controlled Dynkin formula on `[a, b_t] ⊆ [0, T]`** for a strong controlled
Wiener SDE solution `(X, H)` with admissible control `u`. -/
theorem controlled_wiener_dynkin_td_subinterval {T a b_t : ℝ≥0} (hab : a ≤ b_t) (hbT : b_t ≤ T)
    {b σ : ℝ → ℝ → ℝ} {x₀ : ℝ} {U_set : Set ℝ}
    (u : WienerAdmissibleControl T U_set)
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsControlledWienerSDESolution T b σ x₀ u.process X H)
    (hb_meas : Measurable (Function.uncurry b))
    {Lb : ℝ≥0} (hb_lip : ∀ a, LipschitzWith Lb (fun x ↦ b x a))
    {Cb : ℝ} (hb_growth : ∀ a, |b 0 a| ≤ Cb * (1 + |a|))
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
    (hC₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_xx t x| ≤ C₂) :
    Integrable (fun ω ↦ V a (X a ω)) wienerMeasure ∧
    Integrable (fun ω ↦ V b_t (X b_t ω)) wienerMeasure ∧
    Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      V_t (z.1 : ℝ) (X z.1 z.2) +
        controlledGenerator b σ (X z.1 z.2) (u.process z.1 z.2)
          (V_x (z.1 : ℝ) (X z.1 z.2)) (V_xx (z.1 : ℝ) (X z.1 z.2)))
      ((timeMeasure.restrict (Ioc a b_t)).prod wienerMeasure) ∧
    (∫ ω, V b_t (X b_t ω) ∂wienerMeasure) - (∫ ω, V a (X a ω) ∂wienerMeasure) =
      ∫ r in Ioc a b_t, (∫ ω, (V_t (r : ℝ) (X r ω) +
        controlledGenerator b σ (X r ω) (u.process r ω)
          (V_x (r : ℝ) (X r ω)) (V_xx (r : ℝ) (X r ω))) ∂wienerMeasure) ∂timeMeasure := by
  obtain ⟨β, hβ, hpath⟩ :=
    controlled_drift_rep hX u.predictable hb_meas hb_lip hb_growth u.memLp
  have hXY := MathFin.FilteredIto.ae_eq_trim_of_pathwise T ContinuousMap.measurable_eval
    hX.predictable (wienerItoProcess_predictable T x₀ β H) hpath
  have hXYprod := ae_of_ae_trim wienerFiltration.predictable_le_prod hXY
  have hβprod := ae_of_ae_trim wienerFiltration.predictable_le_prod hβ
  have hHprod := ae_of_ae_trim wienerFiltration.predictable_le_prod hX.diffusion
  have hsubT : (timeMeasure.restrict (Ioc a b_t)).prod wienerMeasure ≤
      (timeMeasure.restrict (Ioc 0 T)).prod wienerMeasure :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc bot_le hbT) le_rfl) le_rfl
  obtain ⟨hVa, hVb, hA, hdyn⟩ := wiener_ito_dynkin_td_subinterval hab hbT x₀ β H
    hVt hVx hVxx hVtc hVxc hVxxc hC₀ hC₁ hC₂
  have hAG : Function.uncurry (wienerTimeSpaceDriftIntegrand T x₀ β H V_t V_x V_xx)
      =ᵐ[(timeMeasure.restrict (Ioc a b_t)).prod wienerMeasure]
        fun z ↦ V_t (z.1 : ℝ) (X z.1 z.2) +
          controlledGenerator b σ (X z.1 z.2) (u.process z.1 z.2)
            (V_x (z.1 : ℝ) (X z.1 z.2)) (V_xx (z.1 : ℝ) (X z.1 z.2)) := by
    filter_upwards [hXYprod.filter_mono (ae_mono hsubT),
      hβprod.filter_mono (ae_mono hsubT),
      hHprod.filter_mono (ae_mono hsubT)] with z hxy hbz hHz
    dsimp only [Function.uncurry, wienerTimeSpaceDriftIntegrand, wienerItoDriftIntegrand,
      controlledGenerator] at hxy hbz hHz ⊢
    rw [← hxy, hbz]
    have hHz' : H z = σ (X z.1 z.2) (u.process z.1 z.2) := hHz
    rw [hHz']
    ring
  have hG := hA.congr hAG
  have hterm_a : (fun ω ↦ V a (X a ω)) =ᵐ[wienerMeasure]
      fun ω ↦ V a (wienerItoProcess T x₀ β H a ω) :=
    hpath.mono fun ω hω ↦ congrArg (V a) (hω a (hab.trans hbT))
  have hterm_b : (fun ω ↦ V b_t (X b_t ω)) =ᵐ[wienerMeasure]
      fun ω ↦ V b_t (wienerItoProcess T x₀ β H b_t ω) :=
    hpath.mono fun ω hω ↦ congrArg (V b_t) (hω b_t hbT)
  refine ⟨hVa.congr hterm_a.symm, hVb.congr hterm_b.symm, hG, ?_⟩
  have heq_int : (∫ ω, V b_t (X b_t ω) ∂wienerMeasure) - (∫ ω, V a (X a ω) ∂wienerMeasure) =
      (∫ ω, V b_t (wienerItoProcess T x₀ β H b_t ω) ∂wienerMeasure) -
        (∫ ω, V a (wienerItoProcess T x₀ β H a ω) ∂wienerMeasure) := by
    rw [integral_congr_ae hterm_b, integral_congr_ae hterm_a]
  rw [heq_int, hdyn]
  have hprod_eq : (∫ z, Function.uncurry
        (wienerTimeSpaceDriftIntegrand T x₀ β H V_t V_x V_xx) z
        ∂((timeMeasure.restrict (Ioc a b_t)).prod wienerMeasure)) =
      ∫ z, (V_t (z.1 : ℝ) (X z.1 z.2) +
        controlledGenerator b σ (X z.1 z.2) (u.process z.1 z.2)
          (V_x (z.1 : ℝ) (X z.1 z.2)) (V_xx (z.1 : ℝ) (X z.1 z.2)))
        ∂((timeMeasure.restrict (Ioc a b_t)).prod wienerMeasure) :=
    integral_congr_ae hAG
  have h1 := integral_prod _ hA
  have h2 := integral_prod _ hG
  calc
    (∫ r in Ioc a b_t, (∫ ω, wienerTimeSpaceDriftIntegrand T x₀ β H V_t V_x V_xx r ω
        ∂wienerMeasure) ∂timeMeasure)
        = ∫ z, Function.uncurry (wienerTimeSpaceDriftIntegrand T x₀ β H V_t V_x V_xx) z
            ∂((timeMeasure.restrict (Ioc a b_t)).prod wienerMeasure) := h1.symm
    _ = ∫ z, (V_t (z.1 : ℝ) (X z.1 z.2) +
          controlledGenerator b σ (X z.1 z.2) (u.process z.1 z.2)
            (V_x (z.1 : ℝ) (X z.1 z.2)) (V_xx (z.1 : ℝ) (X z.1 z.2)))
            ∂((timeMeasure.restrict (Ioc a b_t)).prod wienerMeasure) := hprod_eq
    _ = ∫ r in Ioc a b_t, (∫ ω, (V_t (r : ℝ) (X r ω) +
          controlledGenerator b σ (X r ω) (u.process r ω)
            (V_x (r : ℝ) (X r ω)) (V_xx (r : ℝ) (X r ω))) ∂wienerMeasure) ∂timeMeasure := h2

/-- **Full-horizon time-dependent controlled Dynkin formula on `[0, T]`** using `X 0 = x₀` a.e. -/
theorem controlled_wiener_dynkin_td {T : ℝ≥0}
    {b σ : ℝ → ℝ → ℝ} {x₀ : ℝ} {U_set : Set ℝ}
    (u : WienerAdmissibleControl T U_set)
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsControlledWienerSDESolution T b σ x₀ u.process X H)
    (hb_meas : Measurable (Function.uncurry b))
    {Lb : ℝ≥0} (hb_lip : ∀ a, LipschitzWith Lb (fun x ↦ b x a))
    {Cb : ℝ} (hb_growth : ∀ a, |b 0 a| ≤ Cb * (1 + |a|))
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
    (hC₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |V_xx t x| ≤ C₂) :
    Integrable (fun ω ↦ V T (X T ω)) wienerMeasure ∧
    Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      V_t (z.1 : ℝ) (X z.1 z.2) +
        controlledGenerator b σ (X z.1 z.2) (u.process z.1 z.2)
          (V_x (z.1 : ℝ) (X z.1 z.2)) (V_xx (z.1 : ℝ) (X z.1 z.2)))
      ((timeMeasureT T).prod wienerMeasure) ∧
    (∫ ω, V T (X T ω) ∂wienerMeasure) - V 0 x₀ =
      ∫ r in Ioc 0 T, (∫ ω, (V_t (r : ℝ) (X r ω) +
        controlledGenerator b σ (X r ω) (u.process r ω)
          (V_x (r : ℝ) (X r ω)) (V_xx (r : ℝ) (X r ω))) ∂wienerMeasure) ∂timeMeasure := by
  obtain ⟨_, hVT, hG, hdyn⟩ := controlled_wiener_dynkin_td_subinterval (a := (0 : ℝ≥0))
    (b_t := T) (zero_le : (0 : ℝ≥0) ≤ T) le_rfl u hX hb_meas hb_lip hb_growth
    hVt hVx hVxx hVtc hVxc hVxxc hC₀ hC₁ hC₂
  have hX0 : (fun ω ↦ V ((0 : ℝ≥0) : ℝ) (X 0 ω)) =ᵐ[wienerMeasure] fun _ ↦ V 0 x₀ := by
    filter_upwards [hX.equation, wienerItoIntegralProcess_zero_time T H] with ω heq hint0
    have h0 := heq 0 (zero_le : (0 : ℝ≥0) ≤ T)
    have hIoc0 : (Ioc (0 : ℝ≥0) 0) = ∅ := Set.Ioc_self 0
    have hint_eq0 : (wienerItoIntegralProcess T H 0 ω) = 0 := hint0
    change X 0 ω = x₀ + (∫ s in Ioc 0 0, b (X s ω) (u.process s ω) ∂timeMeasure) +
      wienerItoIntegralProcess T H 0 ω at h0
    rw [hIoc0, MeasureTheory.setIntegral_empty, hint_eq0, add_zero, add_zero] at h0
    rw [h0, NNReal.coe_zero]
  have h0int : (∫ ω, V ((0 : ℝ≥0) : ℝ) (X 0 ω) ∂wienerMeasure) = V 0 x₀ := by
    rw [integral_congr_ae hX0]
    simp [integral_const]
  rw [NNReal.coe_zero] at h0int
  refine ⟨hVT, hG, ?_⟩
  simpa only [h0int, NNReal.coe_zero] using hdyn

/-! ### Integral Grönwall inequality and small-time L² displacement bounds -/

/-- Integral Grönwall inequality on `[0, T]` for bounded integrable functions via Picard
iteration. -/
theorem integral_gronwall_le {T A K M : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    {φ : ℝ → ℝ} (hφ_int : IntegrableOn φ (Ioc 0 T) volume)
    (hφ_bdd : ∀ t ∈ Icc 0 T, φ t ≤ M)
    (hφ_ineq : ∀ t ∈ Icc 0 T, φ t ≤ A + K * ∫ s in Ioc 0 t, φ s) :
    ∀ t ∈ Icc 0 T, φ t ≤ A * Real.exp (K * t) := by
  have hiter : ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      φ t ≤ A * (∑ k ∈ Finset.range n, (K * t) ^ k / (Nat.factorial k : ℝ)) +
        M * (K * t) ^ n / (Nat.factorial n : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, pow_zero, mul_one,
        Nat.factorial_zero, Nat.cast_one, div_one]
      exact hφ_bdd t ht
    | succ n ih =>
      intro t ht
      have hIoc_sub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
      have hφ_t_int : IntegrableOn φ (Ioc 0 t) volume := hφ_int.mono_set hIoc_sub
      let rhs : ℝ → ℝ := fun s ↦
        A * (∑ k ∈ Finset.range n, (K * s) ^ k / (Nat.factorial k : ℝ)) +
          M * (K * s) ^ n / (Nat.factorial n : ℝ)
      have hrhs_int : IntegrableOn rhs (Ioc 0 t) volume :=
        ((Continuous.integrableOn_Icc (by fun_prop : Continuous rhs)).mono_set Ioc_subset_Icc_self)
      have hle_int : (∫ s in Ioc 0 t, φ s) ≤ ∫ s in Ioc 0 t, rhs s := by
        refine setIntegral_mono_on hφ_t_int hrhs_int measurableSet_Ioc ?_
        intro s hs
        exact ih s ⟨hs.1.le, hs.2.trans ht.2⟩
      have hpow_int : ∀ m : ℕ, (∫ s in Ioc 0 t, s ^ m) = t ^ (m + 1) / (m + 1 : ℝ) := by
        intro m
        rw [← intervalIntegral.integral_of_le ht.1]
        simp [integral_pow]
      have hcalc : (∫ s in Ioc 0 t, rhs s) =
          A * (∑ k ∈ Finset.range n, (K ^ k * (t ^ (k + 1) / (k + 1 : ℝ))) /
            (Nat.factorial k : ℝ)) +
            M * (K ^ n * (t ^ (n + 1) / (n + 1 : ℝ))) / (Nat.factorial n : ℝ) := by
        have hsum_eq : (fun s ↦ A * (∑ k ∈ Finset.range n, (K * s) ^ k / (Nat.factorial k : ℝ))) =
            fun s ↦ ∑ k ∈ Finset.range n, A * (K ^ k / (Nat.factorial k : ℝ) * s ^ k) := by
          ext s
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_pow]
          ring
        have h1_int : IntegrableOn
            (fun s ↦ A * (∑ k ∈ Finset.range n, (K * s) ^ k / (Nat.factorial k : ℝ)))
            (Ioc 0 t) volume :=
          (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
        have h2_int : IntegrableOn (fun s ↦ M * (K * s) ^ n / (Nat.factorial n : ℝ))
            (Ioc 0 t) volume :=
          (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
        rw [integral_add h1_int h2_int]
        have hfirst : (∫ s in Ioc 0 t,
            A * (∑ k ∈ Finset.range n, (K * s) ^ k / (Nat.factorial k : ℝ))) =
            A * (∑ k ∈ Finset.range n,
              (K ^ k * (t ^ (k + 1) / (k + 1 : ℝ))) / (Nat.factorial k : ℝ)) := by
          rw [hsum_eq, integral_finsetSum _ fun k _ ↦
            (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_const_mul, integral_const_mul, hpow_int k]
          ring
        have hsecond : (∫ s in Ioc 0 t, M * (K * s) ^ n / (Nat.factorial n : ℝ)) =
            M * (K ^ n * (t ^ (n + 1) / (n + 1 : ℝ))) / (Nat.factorial n : ℝ) := by
          have heq2 : (fun s ↦ M * (K * s) ^ n / (Nat.factorial n : ℝ)) =
              fun s ↦ (M * K ^ n / (Nat.factorial n : ℝ)) * s ^ n := by
            ext s; rw [mul_pow]; ring
          rw [heq2, integral_const_mul, hpow_int n]
          ring
        rw [hfirst, hsecond]
      have hmain := (hφ_ineq t ht).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle_int hK))
      rw [hcalc] at hmain
      have hfin : A + K * (A * (∑ k ∈ Finset.range n,
          (K ^ k * (t ^ (k + 1) / (k + 1 : ℝ))) / (Nat.factorial k : ℝ)) +
          M * (K ^ n * (t ^ (n + 1) / (n + 1 : ℝ))) / (Nat.factorial n : ℝ)) =
          A * (∑ k ∈ Finset.range (n + 1), (K * t) ^ k / (Nat.factorial k : ℝ)) +
            M * (K * t) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Finset.mul_sum,
          mul_add, mul_one]
        have htail : K * (M * (K ^ n * (t ^ (n + 1) / (n + 1 : ℝ))) / (Nat.factorial n : ℝ)) =
            M * (K * t) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]
          push_cast
          field_simp
          ring
        have hsum_step : ∑ k ∈ Finset.range n,
            K * (A * ((K ^ k * (t ^ (k + 1) / (k + 1 : ℝ))) / (Nat.factorial k : ℝ))) =
            ∑ k ∈ Finset.range n, A * ((K * t) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]
          push_cast
          field_simp
          ring
        rw [hsum_step, htail]
        ring
      exact hmain.trans_eq hfin
  intro t ht
  have hsum_exp : ∀ n, ∑ k ∈ Finset.range n, (K * t) ^ k / (Nat.factorial k : ℝ) ≤
      Real.exp (K * t) :=
    fun n ↦ Real.sum_le_exp_of_nonneg (mul_nonneg hK ht.1) n
  have hbound_n : ∀ n, φ t ≤ A * Real.exp (K * t) +
      M * (K * t) ^ n / (Nat.factorial n : ℝ) := fun n ↦
    (hiter n t ht).trans (add_le_add
      (mul_le_mul_of_nonneg_left (hsum_exp n) hA) le_rfl)
  have hrem_tendsto : Tendsto (fun n : ℕ ↦ M * (K * t) ^ n / (Nat.factorial n : ℝ))
      atTop (𝓝 0) := by
    have h0 := (Real.summable_pow_div_factorial (K * t)).tendsto_atTop_zero
    simpa [mul_div_assoc, mul_zero] using h0.const_mul M
  have hlim_le : Tendsto (fun n : ℕ ↦ A * Real.exp (K * t) +
      M * (K * t) ^ n / (Nat.factorial n : ℝ)) atTop (𝓝 (A * Real.exp (K * t))) := by
    simpa using tendsto_const_nhds.add hrem_tendsto
  exact ge_of_tendsto hlim_le (Eventually.of_forall hbound_n)

/-- Uniform small-time `L²` displacement bound `E[(X_s - x₀)²] ≤ C_unif * h` for controlled Wiener
SDEs with bounded controls, Lipschitz drift, and bounded diffusion. -/
theorem controlled_wiener_increment_second_moment_le {T : ℝ≥0}
    {b σ : ℝ → ℝ → ℝ} {x₀ : ℝ} {U_set : Set ℝ} {R : ℝ}
    (hUb : ∀ a ∈ U_set, |a| ≤ R)
    (hb_meas : Measurable (Function.uncurry b))
    {Lb : ℝ≥0} (hb_lip : ∀ a, LipschitzWith Lb (fun x ↦ b x a))
    {Cb : ℝ} (hb_growth : ∀ a, |b 0 a| ≤ Cb * (1 + |a|))
    {Cσ : ℝ} (hσ_bdd : ∀ x a, |σ x a| ≤ Cσ)
    (u : WienerAdmissibleControl T U_set)
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsControlledWienerSDESolution T b σ x₀ u.process X H)
    {h : ℝ≥0} (hhT : h ≤ T) :
    let C₀b := |Cb| * (1 + max R 0) + (Lb : ℝ) * |x₀|
    let C_unif := (4 * (T : ℝ) * C₀b ^ 2 + 2 * Cσ ^ 2) *
      Real.exp (4 * (T : ℝ) * (Lb : ℝ) ^ 2 * (T : ℝ))
    ∀ s ≤ h, (∫ ω, (X s ω - x₀) ^ 2 ∂wienerMeasure) ≤ C_unif * (h : ℝ) := by
  intro C₀b C_unif s hsh
  have hC₀b_nonneg : 0 ≤ C₀b := by positivity
  obtain ⟨β, hβ, hpath⟩ :=
    controlled_drift_rep hX u.predictable hb_meas hb_lip hb_growth u.memLp
  have hX0_eq : ∀ᵐ ω ∂wienerMeasure, X 0 ω = x₀ := by
    filter_upwards [hX.equation, wienerItoIntegralProcess_zero_time T H] with ω heq hint0
    have h0 := heq 0 (zero_le : (0 : ℝ≥0) ≤ T)
    have hint_eq0 : wienerItoIntegralProcess T H 0 ω = 0 := hint0
    change X 0 ω = x₀ + (∫ r in Ioc 0 0, b (X r ω) (u.process r ω) ∂timeMeasure) +
      wienerItoIntegralProcess T H 0 ω at h0
    rw [Set.Ioc_self 0, MeasureTheory.setIntegral_empty, hint_eq0, add_zero, add_zero] at h0
    exact h0
  have hIto0 : ∀ᵐ ω ∂wienerMeasure, wienerItoProcess T x₀ β H 0 ω = x₀ := by
    filter_upwards [hpath, hX0_eq] with ω hp hx0
    rw [← hp 0 (zero_le : (0 : ℝ≥0) ≤ T), hx0]
  obtain ⟨hS_memLp, _⟩ := wienerItoProcess_centered_max_l2 T x₀ β H
  let S : C(ℝ≥0, ℝ) → ℝ := fun ω ↦ ⨆ t : Set.Iic T, |wienerItoProcess T x₀ β H t ω - x₀|
  let M : ℝ := ∫ ω, S ω ^ 2 ∂wienerMeasure
  have hS_sq_int : Integrable (fun ω ↦ S ω ^ 2) wienerMeasure := hS_memLp.integrable_sq
  let φ : ℝ → ℝ := fun t ↦ ∫ ω, (X (Real.toNNReal t) ω - x₀) ^ 2 ∂wienerMeasure
  have hφ_eq : ∀ r : ℝ≥0, φ (r : ℝ) = ∫ ω, (X r ω - x₀) ^ 2 ∂wienerMeasure := by
    intro r
    simp only [φ, Real.toNNReal_coe]
  have hIic : (Set.Iic T : Set ℝ≥0) = Set.Icc 0 T := by
    ext u; simp [Set.mem_Iic, Set.mem_Icc]
  have h_sup_ae : ∀ r : ℝ≥0, r ≤ T → ∀ᵐ ω ∂wienerMeasure, (X r ω - x₀) ^ 2 ≤ S ω ^ 2 := by
    intro r hrT
    filter_upwards [hpath, wienerItoProcess_continuousOn T x₀ β H] with ω hp hcont
    rw [hp r hrT]
    have hcont_sub : Continuous fun u : Set.Iic T ↦
        |wienerItoProcess T x₀ β H u ω - x₀| :=
      ((hcont.comp_continuous continuous_subtype_val fun u ↦ ⟨bot_le, u.property⟩).sub
        continuous_const).abs
    have : CompactSpace (Set.Iic T) := isCompact_iff_compactSpace.mp (hIic ▸ isCompact_Icc)
    have hbdd : BddAbove (Set.range fun u : Set.Iic T ↦
        |wienerItoProcess T x₀ β H u ω - x₀|) :=
      (isCompact_range hcont_sub).bddAbove
    have hle : |wienerItoProcess T x₀ β H r ω - x₀| ≤ S ω :=
      le_ciSup hbdd ⟨r, hrT⟩
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
  have hX_prod : MemLp (Function.uncurry X) 2 ((timeMeasureT T).prod wienerMeasure) :=
    memLp_of_memLp_trim wienerFiltration.predictable_le_prod hX.memLp
  have hX_sub_sq : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (X z.1 z.2 - x₀) ^ 2)
      ((timeMeasureT T).prod wienerMeasure) := by
    simpa only [Pi.sub_apply, Function.uncurry, Real.norm_eq_abs, sq_abs] using
      (hX_prod.sub (memLp_const x₀)).integrable_sq
  have hφ_tm : Integrable (fun r : ℝ≥0 ↦ φ (r : ℝ)) (timeMeasureT T) := by
    have hint_r : Integrable (fun r ↦ ∫ ω, (X r ω - x₀) ^ 2 ∂wienerMeasure) (timeMeasureT T) :=
      hX_sub_sq.integral_prod_left
    refine hint_r.congr ?_
    filter_upwards with r
    exact (hφ_eq r).symm
  have hφ_int : IntegrableOn φ (Ioc 0 (T : ℝ)) volume := by
    have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasureT T) =
        volume.restrict (Ioc 0 (T : ℝ)) := by
      ext s hs
      rw [Measure.map_apply NNReal.continuous_coe.measurable hs, Measure.restrict_apply hs,
        timeMeasureT, Measure.restrict_apply (NNReal.continuous_coe.measurable hs),
        timeMeasure, measurableEmbedding_nnrealCoe.comap_apply]
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
      constructor
      · rintro ⟨r, ⟨hr, hrT⟩, rfl⟩
        exact ⟨hr, hrT.1, hrT.2⟩
      · rintro ⟨hxs, hx0, hxT⟩
        exact ⟨⟨x, hx0.le⟩, ⟨hxs, hx0, hxT⟩, rfl⟩
    rw [IntegrableOn, ← hmap, measurableEmbedding_nnrealCoe.integrable_map_iff]
    exact hφ_tm
  have hφ_bdd : ∀ t ∈ Icc (0 : ℝ) T, φ t ≤ M := by
    intro t ht
    have ht_le : Real.toNNReal t ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht.2
    have h_int_t : Integrable (fun ω ↦ (X (Real.toNNReal t) ω - x₀) ^ 2) wienerMeasure := by
      refine hS_sq_int.mono' ?_ ?_
      · exact (((hX.predictable.stronglyAdapted (Real.toNNReal t)).mono
          (wienerFiltration.le _)).sub stronglyMeasurable_const).pow 2 |>.aestronglyMeasurable
      · filter_upwards [h_sup_ae (Real.toNNReal t) ht_le] with ω hω
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hω
    exact integral_mono_ae h_int_t hS_sq_int (h_sup_ae (Real.toNNReal t) ht_le)
  have hφ_ineq : ∀ t ∈ Icc (0 : ℝ) (h : ℝ),
      φ t ≤ (4 * (T : ℝ) * C₀b ^ 2 + 2 * Cσ ^ 2) * (h : ℝ) +
        (4 * (T : ℝ) * (Lb : ℝ) ^ 2) * ∫ u in Ioc 0 t, φ u := by
    intro t ht
    let t₀ : ℝ≥0 := ⟨t, ht.1⟩
    have ht₀_h : t₀ ≤ h := NNReal.coe_le_coe.mp ht.2
    have ht₀_T : t₀ ≤ T := ht₀_h.trans hhT
    have hinc := wienerItoProcess_increment_second_moment_le T 0 t₀
      (zero_le : (0 : ℝ≥0) ≤ t₀) ht₀_T x₀ β H
    have hLHS : φ t = ∫ ω, (wienerItoProcess T x₀ β H t₀ ω -
        wienerItoProcess T x₀ β H 0 ω) ^ 2 ∂wienerMeasure := by
      rw [show t = (t₀ : ℝ) from rfl, hφ_eq t₀]
      apply integral_congr_ae
      filter_upwards [hpath, hIto0] with ω hp hx0
      rw [hp t₀ ht₀_T, hx0]
    have hβ_norm := wienerBandIntegrand_norm_sq_of_ae T 0 t₀ (zero_le : (0 : ℝ≥0) ≤ t₀)
      ht₀_T β (fun r ω ↦ b (X r ω) (u.process r ω)) hβ
    have hH_norm := wienerBandIntegrand_norm_sq_of_ae T 0 t₀ (zero_le : (0 : ℝ≥0) ≤ t₀)
      ht₀_T H (fun r ω ↦ σ (X r ω) (u.process r ω)) hX.diffusion
    have hb_sq_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        b (X z.1 z.2) (u.process z.1 z.2) ^ 2) ((timeMeasureT T).prod wienerMeasure) := by
      have hβ_sq : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (β z) ^ 2)
          ((timeMeasureT T).prod wienerMeasure) := by
        simpa [Real.norm_eq_abs, sq_abs] using
          (MathFin.FilteredIto.CommonPredictable.memLp_prod_of_lp T wienerFiltration
            β).integrable_sq
      exact hβ_sq.congr ((ae_of_ae_trim wienerFiltration.predictable_le_prod hβ).mono
        fun z hz ↦ congrArg (· ^ 2) hz)
    have hb_slice_le : ∀ r ≤ T,
        (∫ ω, b (X r ω) (u.process r ω) ^ 2 ∂wienerMeasure) ≤
          2 * C₀b ^ 2 + 2 * (Lb : ℝ) ^ 2 * φ (r : ℝ) := by
      intro r hrT
      rw [hφ_eq r]
      have h_int_r : Integrable (fun ω ↦ (X r ω - x₀) ^ 2) wienerMeasure := by
        refine hS_sq_int.mono' ?_ ?_
        · exact (((hX.predictable.stronglyAdapted r).mono
            (wienerFiltration.le _)).sub stronglyMeasurable_const).pow 2 |>.aestronglyMeasurable
        · filter_upwards [h_sup_ae r hrT] with ω hω
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact hω
      have h_rhs_int : Integrable (fun ω ↦ 2 * C₀b ^ 2 + 2 * (Lb : ℝ) ^ 2 * (X r ω - x₀) ^ 2)
          wienerMeasure :=
        (integrable_const _).add (h_int_r.const_mul _)
      have h_pt_b : ∀ ω, b (X r ω) (u.process r ω) ^ 2 ≤
          2 * C₀b ^ 2 + 2 * (Lb : ℝ) ^ 2 * (X r ω - x₀) ^ 2 := by
        intro ω
        have hu_bd : |u.process r ω| ≤ max R 0 :=
          (hUb _ (u.mem_constraint r ω)).trans (le_max_left R 0)
        have h1 : |b (X r ω) (u.process r ω) - b x₀ (u.process r ω)| ≤
            (Lb : ℝ) * |X r ω - x₀| := by
          simpa [Real.dist_eq] using (hb_lip (u.process r ω)).dist_le_mul (X r ω) x₀
        have h2 : |b x₀ (u.process r ω) - b 0 (u.process r ω)| ≤ (Lb : ℝ) * |x₀| := by
          simpa [Real.dist_eq, sub_zero] using (hb_lip (u.process r ω)).dist_le_mul x₀ 0
        have h3 : |b 0 (u.process r ω)| ≤ |Cb| * (1 + max R 0) :=
          (hb_growth _).trans (mul_le_mul (le_abs_self Cb) (by linarith) (by positivity)
            (abs_nonneg Cb))
        have htot : |b (X r ω) (u.process r ω)| ≤ C₀b + (Lb : ℝ) * |X r ω - x₀| := by
          have h_b0 : b (X r ω) (u.process r ω) =
              (b (X r ω) (u.process r ω) - b x₀ (u.process r ω)) +
                ((b x₀ (u.process r ω) - b 0 (u.process r ω)) + b 0 (u.process r ω)) := by ring
          rw [h_b0]
          have htr := (abs_add_le _ _).trans (add_le_add h1
            ((abs_add_le _ _).trans (add_le_add h2 h3)))
          dsimp only [C₀b]
          linarith
        have hsq : b (X r ω) (u.process r ω) ^ 2 ≤ (C₀b + (Lb : ℝ) * |X r ω - x₀|) ^ 2 := by
          rw [← sq_abs (b (X r ω) (u.process r ω))]
          exact pow_le_pow_left₀ (abs_nonneg _) htot 2
        nlinarith [sq_nonneg (C₀b - (Lb : ℝ) * |X r ω - x₀|), sq_abs (X r ω - x₀)]
      have h_lhs_int : Integrable (fun ω ↦ b (X r ω) (u.process r ω) ^ 2) wienerMeasure := by
        refine h_rhs_int.mono' ?_ ?_
        · have hb_m : Measurable (fun ω ↦ b (X r ω) (u.process r ω)) :=
            hb_meas.comp ((((hX.predictable.stronglyAdapted r).mono
              (wienerFiltration.le _)).measurable).prodMk
              (((u.predictable.stronglyAdapted r).mono (wienerFiltration.le _)).measurable))
          exact (hb_m.pow_const 2).aestronglyMeasurable
        · filter_upwards with ω
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact h_pt_b ω
      refine (integral_mono h_lhs_int h_rhs_int h_pt_b).trans_eq ?_
      rw [integral_add (integrable_const _) (h_int_r.const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul]
    have hb_band_le : ‖wienerBandIntegrand T 0 t₀ β‖ ^ 2 ≤
        2 * C₀b ^ 2 * t + 2 * (Lb : ℝ) ^ 2 * ∫ u in Ioc 0 t, φ u := by
      rw [hβ_norm]
      have h_sub_Ioc : Ioc 0 t₀ ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht₀_T
      have h_lhs_t_int : IntegrableOn
          (fun r ↦ ∫ ω, b (X r ω) (u.process r ω) ^ 2 ∂wienerMeasure)
          (Ioc 0 t₀) timeMeasure :=
        hb_sq_int.integral_prod_left.mono_measure (Measure.restrict_mono h_sub_Ioc le_rfl)
      have h_φ_tm_sub : IntegrableOn (fun r : ℝ≥0 ↦ 2 * C₀b ^ 2 + 2 * (Lb : ℝ) ^ 2 * φ (r : ℝ))
          (Ioc 0 t₀) timeMeasure := by
        have : IsFiniteMeasure (timeMeasure.restrict (Ioc 0 t₀)) :=
          ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
              exact ENNReal.ofReal_lt_top⟩
        have h_c : Integrable (fun _ : ℝ≥0 ↦ 2 * C₀b ^ 2) (timeMeasure.restrict (Ioc 0 t₀)) :=
          integrable_const _
        exact h_c.add ((hφ_tm.mono_measure (Measure.restrict_mono h_sub_Ioc le_rfl)).const_mul _)
      have h_le1 := setIntegral_mono_on h_lhs_t_int h_φ_tm_sub measurableSet_Ioc fun r hr ↦
        hb_slice_le r (hr.2.trans ht₀_T)
      have h_rhs_tm : (∫ r in Ioc 0 t₀, (2 * C₀b ^ 2 + 2 * (Lb : ℝ) ^ 2 * φ (r : ℝ)) ∂timeMeasure) =
          2 * C₀b ^ 2 * t + 2 * (Lb : ℝ) ^ 2 * ∫ u in Ioc 0 t, φ u := by
        rw [timeMeasure_integral_Ioc 0 t₀ (fun x ↦ 2 * C₀b ^ 2 + 2 * (Lb : ℝ) ^ 2 * φ x)]
        have hIoc_t : Ioc (0 : ℝ) t ⊆ Ioc 0 (T : ℝ) :=
          Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr ht₀_T)
        have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        have hc_vol : Integrable (fun _ : ℝ ↦ 2 * C₀b ^ 2) (volume.restrict (Ioc (0 : ℝ) t)) :=
          integrable_const _
        have hφ_vol : Integrable (fun x : ℝ ↦ 2 * (Lb : ℝ) ^ 2 * φ x)
            (volume.restrict (Ioc (0 : ℝ) t)) :=
          (hφ_int.mono_set hIoc_t).const_mul _
        rw [NNReal.coe_zero, show (t₀ : ℝ) = t from rfl, integral_add hc_vol hφ_vol,
          integral_const_mul (2 * (Lb : ℝ) ^ 2) φ]
        have hvol : (∫ _ in Ioc (0 : ℝ) t, (2 * C₀b ^ 2 : ℝ)) = 2 * C₀b ^ 2 * t := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht.1, sub_zero]
          ring
        rw [hvol]
      exact h_le1.trans_eq h_rhs_tm
    have hH_band_le : ‖wienerBandIntegrand T 0 t₀ H‖ ^ 2 ≤ Cσ ^ 2 * t := by
      rw [hH_norm]
      have h_sub_Ioc : Ioc 0 t₀ ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht₀_T
      have hH_sq : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
          σ (X z.1 z.2) (u.process z.1 z.2) ^ 2) ((timeMeasureT T).prod wienerMeasure) := by
        have hH2 : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (H z) ^ 2)
            ((timeMeasureT T).prod wienerMeasure) := by
          simpa [Real.norm_eq_abs, sq_abs] using
            (MathFin.FilteredIto.CommonPredictable.memLp_prod_of_lp T wienerFiltration
              H).integrable_sq
        exact hH2.congr ((ae_of_ae_trim wienerFiltration.predictable_le_prod hX.diffusion).mono
          fun z hz ↦ congrArg (· ^ 2) hz)
      have h_lhs_t_int : IntegrableOn
          (fun r ↦ ∫ ω, σ (X r ω) (u.process r ω) ^ 2 ∂wienerMeasure)
          (Ioc 0 t₀) timeMeasure :=
        hH_sq.integral_prod_left.mono_measure (Measure.restrict_mono h_sub_Ioc le_rfl)
      have : IsFiniteMeasure (timeMeasure.restrict (Ioc 0 t₀)) :=
        ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
            exact ENNReal.ofReal_lt_top⟩
      have h_c : IntegrableOn (fun _ : ℝ≥0 ↦ Cσ ^ 2) (Ioc 0 t₀) timeMeasure :=
        integrable_const _
      have hle := setIntegral_mono_on h_lhs_t_int h_c measurableSet_Ioc fun r _ ↦ by
        refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
          (integrable_const (Cσ ^ 2)) (ae_of_all _ fun ω ↦ ?_)).trans_eq
          (by simp [integral_const, probReal_univ])
        rw [← sq_abs (σ (X r ω) (u.process r ω))]
        exact pow_le_pow_left₀ (abs_nonneg _) (hσ_bdd _ _) 2
      refine hle.trans_eq ?_
      rw [timeMeasure_integral_Ioc 0 t₀ (fun _ ↦ Cσ ^ 2), NNReal.coe_zero,
        setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (NNReal.coe_nonneg t₀),
        sub_zero]
      rw [show (t₀ : ℝ) = t from rfl]
      ring
    rw [hLHS]
    refine hinc.trans ?_
    have hmul_T : 2 * (T : ℝ) * ‖wienerBandIntegrand T 0 t₀ β‖ ^ 2 ≤
        4 * (T : ℝ) * C₀b ^ 2 * t + 4 * (T : ℝ) * (Lb : ℝ) ^ 2 * ∫ u in Ioc 0 t, φ u := by
      have h2T : 0 ≤ 2 * (T : ℝ) := by positivity
      calc
        2 * (T : ℝ) * ‖wienerBandIntegrand T 0 t₀ β‖ ^ 2
            ≤ 2 * (T : ℝ) * (2 * C₀b ^ 2 * t + 2 * (Lb : ℝ) ^ 2 * ∫ u in Ioc 0 t, φ u) :=
          mul_le_mul_of_nonneg_left hb_band_le h2T
        _ = 4 * (T : ℝ) * C₀b ^ 2 * t + 4 * (T : ℝ) * (Lb : ℝ) ^ 2 * ∫ u in Ioc 0 t, φ u := by
          ring
    have h2H : 2 * ‖wienerBandIntegrand T 0 t₀ H‖ ^ 2 ≤ 2 * Cσ ^ 2 * t := by linarith
    have ht_le_h : t ≤ (h : ℝ) := ht.2
    have hcoeff_nonneg : 0 ≤ 4 * (T : ℝ) * C₀b ^ 2 + 2 * Cσ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left ht_le_h hcoeff_nonneg]
  have hh_sub : Ioc 0 (h : ℝ) ⊆ Ioc 0 (T : ℝ) :=
    Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hhT)
  have hIcc_sub : ∀ t ∈ Icc (0 : ℝ) (h : ℝ), t ∈ Icc (0 : ℝ) (T : ℝ) := fun t ht ↦
    ⟨ht.1, ht.2.trans (NNReal.coe_le_coe.mpr hhT)⟩
  have hG := integral_gronwall_le (T := (h : ℝ))
    (A := (4 * (T : ℝ) * C₀b ^ 2 + 2 * Cσ ^ 2) * (h : ℝ))
    (K := 4 * (T : ℝ) * (Lb : ℝ) ^ 2) (M := M) (by positivity) (by positivity)
    (hφ_int.mono_set hh_sub) (fun t ht ↦ hφ_bdd t (hIcc_sub t ht)) hφ_ineq
  have hs_mem : (s : ℝ) ∈ Icc (0 : ℝ) (h : ℝ) := ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hsh⟩
  rw [← hφ_eq s]
  refine (hG (s : ℝ) hs_mem).trans ?_
  have hK_le : 4 * (T : ℝ) * (Lb : ℝ) ^ 2 * (s : ℝ) ≤
      4 * (T : ℝ) * (Lb : ℝ) ^ 2 * (T : ℝ) := by
    gcongr
    exact NNReal.coe_le_coe.mpr (hsh.trans hhT)
  have hexp := Real.exp_le_exp.mpr hK_le
  have hA_nn : 0 ≤ (4 * (T : ℝ) * C₀b ^ 2 + 2 * Cσ ^ 2) * (h : ℝ) := by positivity
  calc
    (4 * (T : ℝ) * C₀b ^ 2 + 2 * Cσ ^ 2) * (h : ℝ) * Real.exp (4 * (T : ℝ) * (Lb : ℝ) ^ 2 * (s : ℝ))
        ≤ (4 * (T : ℝ) * C₀b ^ 2 + 2 * Cσ ^ 2) * (h : ℝ) *
            Real.exp (4 * (T : ℝ) * (Lb : ℝ) ^ 2 * (T : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp hA_nn
    _ = C_unif * (h : ℝ) := by dsimp only [C_unif]; ring

end Stochastic

end OptimalControl

end OptimizationDynamics
