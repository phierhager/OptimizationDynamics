/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.Multidim.ShiftIto
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Probability.Multidim.EulerConvergence
import OptimizationDynamics.Probability.Multidim.StrongMarkov

/-! # Continuous-Time Strong Markov Property for Multidimensional Lipschitz SDEs (`4.06`)

This module proves the continuous-time strong Markov property (`multi_sde_strong_markov`) for
autonomous globally Lipschitz multidimensional SDEs
`dX_t = b(X_t) dt + ∑ j, σ_j(X_t) dW^j_t` on the canonical `m`-dimensional continuous Wiener
space `(MultiWienerPath m, multiWienerFiltration m, multiWienerMeasure m)`.

## Main definitions and results

* `multiAutoSol`, `multiSDESemigroup`, `multiSDESemigroup_lipschitz`: canonical global solution
  and Feller continuity of the SDE transition semigroup from `multi_sde_l2_diff_le`.
* `multiSDEKernel`: genuine Markov kernel `x ↦ law(X^x_t)`.
* `multi_sde_markov_det_lip`: deterministic-time Markov property via Euler–Maruyama convergence.
* `multi_sde_strong_markov`: strong Markov property at any a.s.-finite stopping time for all
  `L¹`-integrable strongly measurable observables.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Metric Set Function
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.ItoIntegralL2
open scoped NNReal ENNReal RealInnerProductSpace BoundedContinuousFunction

namespace OptimizationDynamics.Probability.Multidim

section MultiSDEStrongMarkov

variable {d m : ℕ}

/-! ### Canonical autonomous solution, Feller semigroup, and Markov kernel -/

/-- Canonical unique global strong solution starting at deterministic state `x`. -/
def multiAutoSol
    (b : MultiState d → MultiState d) (σ : MultiState d → Fin m → MultiState d)
    {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : ∀ j, LipschitzWith Lσ (fun x ↦ σ x j))
    (x : MultiState d) : ℝ≥0 → MultiWienerPath m → MultiState d :=
  (existsUnique_global_multi_nonautonomous_sde
    (isOrthogonalFilteredBrownian_multiWiener m)
    (autoMultiSDEData (multiWienerFiltration m) (multiWienerMeasure m) b σ hb hσ)
    (X₀ := fun _ ↦ x) stronglyMeasurable_const (memLp_const x)).choose

lemma multiAutoSol_spec
    (b : MultiState d → MultiState d) (σ : MultiState d → Fin m → MultiState d)
    {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : ∀ j, LipschitzWith Lσ (fun x ↦ σ x j))
    (x : MultiState d) :
    IsGlobalMultiSDESolution (isOrthogonalFilteredBrownian_multiWiener m)
      (autoMultiSDEData (multiWienerFiltration m) (multiWienerMeasure m) b σ hb hσ)
      (fun _ ↦ x) (multiAutoSol b σ hb hσ x) :=
  (existsUnique_global_multi_nonautonomous_sde
    (isOrthogonalFilteredBrownian_multiWiener m)
    (autoMultiSDEData (multiWienerFiltration m) (multiWienerMeasure m) b σ hb hσ)
    (X₀ := fun _ ↦ x) stronglyMeasurable_const (memLp_const x)).choose_spec.1

/-- Transition semigroup `P_t f x := 𝔼[f(X^x_t)]` of an autonomous Lipschitz SDE. -/
def multiSDESemigroup
    (b : MultiState d → MultiState d) (σ : MultiState d → Fin m → MultiState d)
    {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : ∀ j, LipschitzWith Lσ (fun x ↦ σ x j))
    (t : ℝ≥0) (f : MultiState d → ℝ) (x : MultiState d) : ℝ :=
  ∫ ω, f (multiAutoSol b σ hb hσ x t ω) ∂(multiWienerMeasure m)

/-- Helper: at any fixed time `t ≤ T`, an `IsMultiSDESolution` starting from an `L²` state lies in
`L²(μ)`. -/
lemma isMultiSDESolution_eval_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    {hW : IsOrthogonalFilteredBrownian W ℱ μ} {T : ℝ≥0}
    {S : NonautonomousMultiSDEData ℱ μ d m} {X₀ : Ω → MultiState d} (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ) {t : ℝ≥0} (htT : t ≤ T) :
    MemLp (X t) 2 μ := by
  have h_eq : X t =ᵐ[μ] multiItoProcess hW T X₀ bZ HZ t :=
    hX.equation.mono fun ω hω ↦ hω t htT
  refine MemLp.ae_eq h_eq.symm ?_
  have h_drift : MemLp (multiDriftProcess T ℱ bZ t) 2 μ := by
    have h0 : multiDriftProcess T ℱ bZ t = fun ω ↦
        multiDriftProcess T ℱ bZ t ω - multiDriftProcess T ℱ bZ 0 ω := by
      ext ω a; simp [multiDriftProcess, scalarDriftMod_zero]
    rw [h0]
    exact multiDriftProcess_memLp_sub T ℱ bZ (zero_le (a := t)) htT
  exact (hX₀_mem.add h_drift).add (multiItoIntegralAt_memLp hW T HZ htT)

/-- **Feller continuity (`4.06`):** for any bounded Lipschitz observable `f`, `P_t f` is
Lipschitz continuous (hence continuous) on `MultiState d`, directly from `multi_sde_l2_diff_le`. -/
lemma multiSDESemigroup_lipschitz
    (b : MultiState d → MultiState d) (σ : MultiState d → Fin m → MultiState d)
    {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : ∀ j, LipschitzWith Lσ (fun x ↦ σ x j))
    (t : ℝ≥0) {Lf : ℝ≥0} {f : MultiState d → ℝ} (hf : LipschitzWith Lf f) :
    LipschitzWith
      (Lf * Real.toNNReal (Real.sqrt (3 *
        Real.exp (3 * ((t : ℝ) * (Lb : ℝ) ^ 2 + (m : ℝ) * (Lσ : ℝ) ^ 2) * (t : ℝ)))))
      (multiSDESemigroup b σ hb hσ t f) := by
  let μ := multiWienerMeasure m
  let ℱ := multiWienerFiltration m
  let S := autoMultiSDEData ℱ μ b σ hb hσ
  let C_t : ℝ := Real.sqrt (3 *
    Real.exp (3 * ((t : ℝ) * (Lb : ℝ) ^ 2 + (m : ℝ) * (Lσ : ℝ) ^ 2) * (t : ℝ)))
  have hC_nn : 0 ≤ C_t := Real.sqrt_nonneg _
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  obtain ⟨bx, Hx, hsol_x⟩ := (multiAutoSol_spec b σ hb hσ x).horizon_solution t
  obtain ⟨by_, Hy, hsol_y⟩ := (multiAutoSol_spec b σ hb hσ y).horizon_solution t
  have hdiff := multi_sde_l2_diff_le (isOrthogonalFilteredBrownian_multiWiener m) t S
    (X₀ := fun _ ↦ x) (Y₀ := fun _ ↦ y)
    stronglyMeasurable_const (memLp_const x) stronglyMeasurable_const (memLp_const y)
    hsol_x hsol_y t le_rfl
  have h_const_sq : ∫ _ : MultiWienerPath m, ‖x - y‖ ^ 2 ∂μ = ‖x - y‖ ^ 2 := by
    simp [integral_const, measureReal_def, measure_univ]
  have h_l2 : ∫ ω, ‖multiAutoSol b σ hb hσ x t ω - multiAutoSol b σ hb hσ y t ω‖ ^ 2 ∂μ ≤
      C_t ^ 2 * ‖x - y‖ ^ 2 := by
    rw [h_const_sq] at hdiff
    have hsq : C_t ^ 2 = 3 *
        Real.exp (3 * ((t : ℝ) * (Lb : ℝ) ^ 2 + (m : ℝ) * (Lσ : ℝ) ^ 2) * (t : ℝ)) :=
      Real.sq_sqrt (by positivity)
    rw [hsq]
    have : S.driftLip = Lb := rfl
    have : S.diffLip = Lσ := rfl
    simp only [‹S.driftLip = Lb›, ‹S.diffLip = Lσ›] at hdiff
    linarith
  have hx_mem : MemLp (multiAutoSol b σ hb hσ x t) 2 μ :=
    isMultiSDESolution_eval_memLp (memLp_const x) hsol_x le_rfl
  have hy_mem : MemLp (multiAutoSol b σ hb hσ y t) 2 μ :=
    isMultiSDESolution_eval_memLp (memLp_const y) hsol_y le_rfl
  have hxy_mem : MemLp (fun ω ↦ multiAutoSol b σ hb hσ x t ω - multiAutoSol b σ hb hσ y t ω) 2 μ :=
    hx_mem.sub hy_mem
  have hf_int : ∀ z : MultiState d, Integrable (fun ω ↦ f (multiAutoSol b σ hb hσ z t ω)) μ := by
    intro z
    obtain ⟨bz, Hz, hsz⟩ := (multiAutoSol_spec b σ hb hσ z).horizon_solution t
    have hz_mem : MemLp (multiAutoSol b σ hb hσ z t) 2 μ :=
      isMultiSDESolution_eval_memLp (memLp_const z) hsz le_rfl
    have hz_int : Integrable (fun ω ↦ ‖multiAutoSol b σ hb hσ z t ω - 0‖) μ := by
      simpa using (hz_mem.integrable one_le_two).norm
    refine Integrable.mono'
      (hz_int.const_mul (Lf : ℝ) |>.add (integrable_const |f 0|))
      (hf.continuous.comp_aestronglyMeasurable hz_mem.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    have hbd := hf.dist_le_mul (multiAutoSol b σ hb hσ z t ω) 0
    rw [Real.dist_eq, dist_eq_norm] at hbd
    have htri := abs_sub_abs_le_abs_sub (f (multiAutoSol b σ hb hσ z t ω)) (f 0)
    rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]; linarith
  have h_l1 : ∫ ω, ‖multiAutoSol b σ hb hσ x t ω - multiAutoSol b σ hb hσ y t ω‖ ∂μ ≤
      C_t * ‖x - y‖ := by
    have h_cs : (∫ ω, ‖multiAutoSol b σ hb hσ x t ω - multiAutoSol b σ hb hσ y t ω‖ ∂μ) ^ 2 ≤
        ∫ ω, ‖multiAutoSol b σ hb hσ x t ω - multiAutoSol b σ hb hσ y t ω‖ ^ 2 ∂μ := by
      let u := fun ω ↦ ‖multiAutoSol b σ hb hσ x t ω - multiAutoSol b σ hb hσ y t ω‖
      let m0 := ∫ ω, u ω ∂μ
      have h_var : 0 ≤ ∫ ω, (u ω - m0) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hu_sq : Integrable (fun ω ↦ u ω ^ 2) μ := hxy_mem.norm.integrable_sq
      have hu_1 : Integrable (fun ω ↦ 2 * m0 * u ω) μ :=
        (hxy_mem.norm.integrable one_le_two).const_mul _
      have hu_sub : Integrable (fun ω ↦ u ω ^ 2 - 2 * m0 * u ω) μ := hu_sq.sub hu_1
      have h1 : ∫ ω, (u ω - m0) ^ 2 ∂μ = (∫ ω, u ω ^ 2 ∂μ) - m0 ^ 2 := by
        have h_exp : (fun ω ↦ (u ω - m0) ^ 2) = fun ω ↦ (u ω ^ 2 - 2 * m0 * u ω) + m0 ^ 2 := by
          ext ω; ring
        rw [h_exp, integral_add hu_sub (integrable_const _), integral_sub hu_sq hu_1,
          integral_const_mul, integral_const, smul_eq_mul, measureReal_def, measure_univ,
          ENNReal.toReal_one, one_mul]
        change (∫ ω, u ω ^ 2 ∂μ) - 2 * m0 * m0 + m0 ^ 2 = (∫ ω, u ω ^ 2 ∂μ) - m0 ^ 2
        ring
      linarith
    have h_sq : (∫ ω, ‖multiAutoSol b σ hb hσ x t ω - multiAutoSol b σ hb hσ y t ω‖ ∂μ) ^ 2 ≤
        (C_t * ‖x - y‖) ^ 2 := by
      rw [mul_pow]; exact h_cs.trans h_l2
    have hnn1 : 0 ≤ ∫ ω, ‖multiAutoSol b σ hb hσ x t ω - multiAutoSol b σ hb hσ y t ω‖ ∂μ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    have hnn2 : 0 ≤ C_t * ‖x - y‖ := mul_nonneg hC_nn (norm_nonneg _)
    nlinarith
  rw [Real.dist_eq, dist_eq_norm]
  calc |multiSDESemigroup b σ hb hσ t f x - multiSDESemigroup b σ hb hσ t f y|
      = |∫ ω, (f (multiAutoSol b σ hb hσ x t ω) - f (multiAutoSol b σ hb hσ y t ω)) ∂μ| := by
          dsimp only [multiSDESemigroup]; rw [integral_sub (hf_int x) (hf_int y)]
    _ ≤ ∫ ω, |f (multiAutoSol b σ hb hσ x t ω) - f (multiAutoSol b σ hb hσ y t ω)| ∂μ :=
          abs_integral_le_integral_abs
    _ ≤ ∫ ω, (Lf : ℝ) * ‖multiAutoSol b σ hb hσ x t ω - multiAutoSol b σ hb hσ y t ω‖ ∂μ := by
          refine integral_mono ((hf_int x).sub (hf_int y)).abs
            ((hxy_mem.norm.integrable one_le_two).const_mul _) fun ω ↦ ?_
          simpa [Real.dist_eq, dist_eq_norm] using
            hf.dist_le_mul (multiAutoSol b σ hb hσ x t ω) (multiAutoSol b σ hb hσ y t ω)
    _ = (Lf : ℝ) * ∫ ω, ‖multiAutoSol b σ hb hσ x t ω - multiAutoSol b σ hb hσ y t ω‖ ∂μ :=
          integral_const_mul _ _
    _ ≤ (Lf : ℝ) * (C_t * ‖x - y‖) := mul_le_mul_of_nonneg_left h_l1 (NNReal.coe_nonneg Lf)
    _ = ((Lf * Real.toNNReal C_t : ℝ≥0) : ℝ) * ‖x - y‖ := by
          push_cast; rw [Real.coe_toNNReal C_t hC_nn]; ring

/-- Bounded Lipschitz monotone approximation `φ_n(y) = min (n · dist(y, Uᶜ), 1)` of `1_U` for an
open set `U ⊆ MultiState d`. -/
private noncomputable def openIndicatorApprox
    (U : Set (MultiState d)) (n : ℕ) (y : MultiState d) : ℝ := by
  classical
  exact if Uᶜ.Nonempty then min ((n : ℝ) * Metric.infDist y Uᶜ) 1 else 1

private lemma openIndicatorApprox_spec {U : Set (MultiState d)} (hU : IsOpen U) :
    (∀ n : ℕ, LipschitzWith (n : ℝ≥0) (openIndicatorApprox U n)) ∧
    (∀ n y, 0 ≤ openIndicatorApprox U n y) ∧
    (∀ n y, openIndicatorApprox U n y ≤ 1) ∧
    Monotone (fun n y ↦ ENNReal.ofReal (openIndicatorApprox U n y)) ∧
    (∀ y, (⨆ n : ℕ, ENNReal.ofReal (openIndicatorApprox U n y)) =
      U.indicator (fun _ ↦ (1 : ℝ≥0∞)) y) := by
  classical
  have hdef : ∀ n y, openIndicatorApprox U n y =
      if Uᶜ.Nonempty then min ((n : ℝ) * Metric.infDist y Uᶜ) 1 else 1 := fun n y ↦ by
    unfold openIndicatorApprox; split_ifs <;> rfl
  refine ⟨fun n ↦ ?_, fun n y ↦ ?_, fun n y ↦ ?_, fun n₁ n₂ h12 y ↦ ?_, fun y ↦ ?_⟩
  · by_cases hne : Uᶜ.Nonempty
    · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [hdef, hdef, ite_eq_left hne, ite_eq_left hne, Real.dist_eq]
      have h1 : |min ((n : ℝ) * infDist x Uᶜ) 1 - min ((n : ℝ) * infDist y Uᶜ) 1| ≤
          |(n : ℝ) * infDist x Uᶜ - (n : ℝ) * infDist y Uᶜ| := by
        simpa using abs_min_sub_min_le_max ((n : ℝ) * infDist x Uᶜ) 1
          ((n : ℝ) * infDist y Uᶜ) 1
      have h2 : |(n : ℝ) * infDist x Uᶜ - (n : ℝ) * infDist y Uᶜ| =
          (n : ℝ) * |infDist x Uᶜ - infDist y Uᶜ| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      have h3 : |infDist x Uᶜ - infDist y Uᶜ| ≤ dist x y := by
        simpa [Real.dist_eq] using (Metric.lipschitz_infDist_pt Uᶜ).dist_le_mul x y
      exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)))
    · have : openIndicatorApprox U n = fun _ ↦ (1 : ℝ) :=
        funext fun y ↦ by rw [hdef, ite_eq_right hne]
      rw [this]
      exact (LipschitzWith.const' 1).weaken bot_le
  · rw [hdef]; split_ifs
    · exact le_min (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg) zero_le_one
    · exact zero_le_one
  · rw [hdef]; split_ifs <;> [exact min_le_right _ _; exact le_rfl]
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [hdef, hdef]; split_ifs
    · exact min_le_min (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h12)
        Metric.infDist_nonneg) le_rfl
    · exact le_rfl
  · by_cases hy : y ∈ U
    · rw [Set.indicator_of_mem hy]
      by_cases hne : Uᶜ.Nonempty
      · have hpos : 0 < Metric.infDist y Uᶜ :=
          (hU.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simp [hy])
        obtain ⟨n, hn⟩ := exists_nat_ge (1 / Metric.infDist y Uᶜ)
        refine le_antisymm (iSup_le fun k ↦ by
          have hk : openIndicatorApprox U k y ≤ 1 := by
            rw [hdef, ite_eq_left hne]; exact min_le_right _ _
          simpa using ENNReal.ofReal_le_ofReal hk) ?_
        have hge : 1 ≤ (n : ℝ) * Metric.infDist y Uᶜ := by rwa [div_le_iff₀ hpos] at hn
        have hval : openIndicatorApprox U n y = 1 := by
          rw [hdef, ite_eq_left hne, min_eq_right hge]
        have := le_iSup (fun k : ℕ ↦ ENNReal.ofReal (openIndicatorApprox U k y)) n
        rwa [hval, ENNReal.ofReal_one] at this
      · have hval : ∀ k, openIndicatorApprox U k y = 1 := fun k ↦ by
          rw [hdef, ite_eq_right hne]
        simp_rw [hval, ENNReal.ofReal_one, ciSup_const]
    · rw [Set.indicator_of_notMem hy]
      have hne : Uᶜ.Nonempty := ⟨y, hy⟩
      have hz : Metric.infDist y Uᶜ = 0 := Metric.infDist_zero_of_mem hy
      have hval : ∀ k, openIndicatorApprox U k y = 0 := fun k ↦ by
        rw [hdef, ite_eq_left hne, hz]; simp
      simp_rw [hval, ENNReal.ofReal_zero, ciSup_const]

/-- Measurable Markov kernel `x ↦ law(X^x_t)` associated with an autonomous Lipschitz SDE. -/
def multiSDEKernel
    (b : MultiState d → MultiState d) (σ : MultiState d → Fin m → MultiState d)
    {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : ∀ j, LipschitzWith Lσ (fun x ↦ σ x j))
    (t : ℝ≥0) : Kernel (MultiState d) (MultiState d) where
  toFun x := (multiWienerMeasure m).map (fun ω ↦ multiAutoSol b σ hb hσ x t ω)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
    have h_open : ∀ U : Set (MultiState d), IsOpen U →
        Measurable (fun x : MultiState d ↦
          ((multiWienerMeasure m).map (fun ω ↦ multiAutoSol b σ hb hσ x t ω)) U) := by
      intro U hU
      let φ := openIndicatorApprox U
      obtain ⟨hφ_lip, hφ_nn, hφ_le1, hφ_mono, hφ_sup⟩ := openIndicatorApprox_spec hU
      have h_eq : ∀ x : MultiState d,
          ((multiWienerMeasure m).map (fun ω ↦ multiAutoSol b σ hb hσ x t ω)) U =
            ⨆ n : ℕ, ENNReal.ofReal (multiSDESemigroup b σ hb hσ t (φ n) x) := fun x ↦ by
        obtain ⟨bx, Hx, hsx⟩ := (multiAutoSol_spec b σ hb hσ x).horizon_solution t
        have hxm : AEMeasurable (fun ω ↦ multiAutoSol b σ hb hσ x t ω) (multiWienerMeasure m) :=
          (isMultiSDESolution_eval_memLp (memLp_const x) hsx le_rfl).aemeasurable
        calc ((multiWienerMeasure m).map (fun ω ↦ multiAutoSol b σ hb hσ x t ω)) U
            = ∫⁻ y, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) y
                ∂((multiWienerMeasure m).map (fun ω ↦ multiAutoSol b σ hb hσ x t ω)) := by
                rw [lintegral_indicator hU.measurableSet, lintegral_one,
                  Measure.restrict_apply_univ]
          _ = ∫⁻ y, (⨆ n : ℕ, ENNReal.ofReal (φ n y))
                ∂((multiWienerMeasure m).map (fun ω ↦ multiAutoSol b σ hb hσ x t ω)) := by
                simp_rw [← hφ_sup]; rfl
          _ = ⨆ n : ℕ, ∫⁻ y, ENNReal.ofReal (φ n y)
                ∂((multiWienerMeasure m).map (fun ω ↦ multiAutoSol b σ hb hσ x t ω)) :=
                lintegral_iSup
                  (fun n ↦ ENNReal.measurable_ofReal.comp (hφ_lip n).continuous.measurable) hφ_mono
          _ = ⨆ n : ℕ, ENNReal.ofReal (multiSDESemigroup b σ hb hσ t (φ n) x) := by
                refine iSup_congr fun n ↦ ?_
                have h_m : Measurable (fun y ↦ ENNReal.ofReal (φ n y)) :=
                  ENNReal.measurable_ofReal.comp (hφ_lip n).continuous.measurable
                rw [lintegral_map' h_m.aemeasurable hxm]
                have h_int : Integrable (fun ω ↦ φ n (multiAutoSol b σ hb hσ x t ω))
                    (multiWienerMeasure m) :=
                  Integrable.of_bound
                    ((hφ_lip n).continuous.comp_aestronglyMeasurable hxm.aestronglyMeasurable) 1
                    (ae_of_all _ fun ω ↦ by
                      rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn n _)]
                      exact hφ_le1 n (multiAutoSol b σ hb hσ x t ω))
                exact (ofReal_integral_eq_lintegral_ofReal h_int
                  (ae_of_all _ fun ω ↦ hφ_nn n (multiAutoSol b σ hb hσ x t ω))).symm
      simp_rw [h_eq]
      exact Measurable.iSup fun n ↦ ENNReal.measurable_ofReal.comp
        (multiSDESemigroup_lipschitz b σ hb hσ t (hφ_lip n)).continuous.measurable
    -- Extend from open sets to all Borel sets via Dynkin π-λ theorem.
    have h_gen : (inferInstance : MeasurableSpace (MultiState d)) =
        MeasurableSpace.generateFrom {U : Set (MultiState d) | IsOpen U} :=
      BorelSpace.measurable_eq
    refine MeasurableSpace.induction_on_inter
      (C := fun A _ ↦ Measurable (fun x : MultiState d ↦
        ((multiWienerMeasure m).map (fun ω ↦ multiAutoSol b σ hb hσ x t ω)) A))
      (h_eq := h_gen) (h_inter := isPiSystem_isOpen)
      (empty := by simp [measurable_const])
      (basic := h_open)
      (compl := fun A hA hAm ↦ by
        have h_c : ∀ x, ((multiWienerMeasure m).map (fun ω ↦ multiAutoSol b σ hb hσ x t ω)) Aᶜ =
            1 - ((multiWienerMeasure m).map (fun ω ↦ multiAutoSol b σ hb hσ x t ω)) A := fun x ↦ by
          obtain ⟨bx, Hx, hsx⟩ := (multiAutoSol_spec b σ hb hσ x).horizon_solution t
          have : IsProbabilityMeasure
              ((multiWienerMeasure m).map (fun ω ↦ multiAutoSol b σ hb hσ x t ω)) :=
            ⟨by
              rw [Measure.map_apply_of_aemeasurable
                (isMultiSDESolution_eval_memLp (memLp_const x) hsx le_rfl).aemeasurable
                MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
          rw [measure_compl hA (measure_ne_top _ _), measure_univ]
        simp_rw [h_c]
        exact measurable_const.sub hAm)
      (iUnion := fun f hfd hfm ihf ↦ by
        simp_rw [measure_iUnion hfd hfm]
        exact Measurable.tsum ihf) E hE

instance multiSDEKernel_isMarkovKernel
    (b : MultiState d → MultiState d) (σ : MultiState d → Fin m → MultiState d)
    {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : ∀ j, LipschitzWith Lσ (fun x ↦ σ x j))
    (t : ℝ≥0) : IsMarkovKernel (multiSDEKernel b σ hb hσ t) :=
  ⟨fun x ↦ by
    obtain ⟨bx, Hx, hsx⟩ := (multiAutoSol_spec b σ hb hσ x).horizon_solution t
    exact ⟨by
      change ((multiWienerMeasure m).map (fun ω ↦ multiAutoSol b σ hb hσ x t ω)) Set.univ = 1
      rw [Measure.map_apply_of_aemeasurable
        (isMultiSDESolution_eval_memLp (memLp_const x) hsx le_rfl).aemeasurable
        MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩

/-! ### Deterministic-time Markov property via Euler–Maruyama -/

/-- Recursive deterministic Euler–Maruyama map taking initial state `x` and `k` increment vectors
`dw : Fin k → Fin m → ℝ`. -/
def multiEulerMap (b : MultiState d → MultiState d) (σ : MultiState d → Fin m → MultiState d)
    (h : ℝ≥0) : ∀ k : ℕ, MultiState d → (Fin k → Fin m → ℝ) → MultiState d
  | 0, x, _ => x
  | k + 1, x, dw =>
      let y := multiEulerMap b σ h k x (fun i ↦ dw i.castSucc)
      y + (h : ℝ) • b y + ∑ j : Fin m, dw (Fin.last k) j • σ y j

lemma continuous_multiEulerMap
    (b : MultiState d → MultiState d) (σ : MultiState d → Fin m → MultiState d)
    (hb : Continuous b) (hσ : ∀ j, Continuous (fun x ↦ σ x j)) (h : ℝ≥0) :
    ∀ k : ℕ, Continuous (Function.uncurry (multiEulerMap b σ h k))
  | 0 => continuous_fst
  | k + 1 => by
    have hprev : Continuous (fun q : MultiState d × (Fin (k + 1) → Fin m → ℝ) ↦
        multiEulerMap b σ h k q.1 (fun i ↦ q.2 i.castSucc)) :=
      (continuous_multiEulerMap b σ hb hσ h k).comp
        (continuous_fst.prodMk (continuous_pi fun i ↦
          (continuous_apply i.castSucc).comp continuous_snd))
    have hlast : ∀ j : Fin m, Continuous (fun q : MultiState d × (Fin (k + 1) → Fin m → ℝ) ↦
        q.2 (Fin.last k) j) := fun j ↦
      (continuous_apply j).comp ((continuous_apply (Fin.last k)).comp continuous_snd)
    exact (hprev.add ((continuous_const : Continuous fun _ ↦ (h : ℝ)).smul (hb.comp hprev))).add
      (continuous_finsetSum Finset.univ fun j _ ↦
        (hlast j).smul ((hσ j).comp hprev))

private lemma multiEulerMap_eq_multiEulerState {Ω : Type*}
    (b : MultiState d → MultiState d) (σ : MultiState d → Fin m → MultiState d)
    (W : Fin m → ℝ≥0 → Ω → ℝ) (h : ℝ≥0) (X₀ : Ω → MultiState d) (k : ℕ) (ω : Ω) :
    multiEulerMap b σ h k (X₀ ω)
      (fun i j ↦ W j (multiEulerTime h (i.val + 1)) ω - W j (multiEulerTime h i.val) ω) =
    multiEulerState (fun _ ↦ b) (fun _ ↦ σ) W h X₀ k ω := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [multiEulerMap, multiEulerState]
    rw [show (fun (i : Fin k) j ↦ W j (multiEulerTime h (i.castSucc.val + 1)) ω -
        W j (multiEulerTime h i.castSucc.val) ω) =
        fun (i : Fin k) j ↦ W j (multiEulerTime h (i.val + 1)) ω -
          W j (multiEulerTime h i.val) ω from rfl, ih]
    rfl

private lemma tendsto_mul_sqrt_div (L C : ℝ) (t : ℝ≥0) :
    Tendsto (fun N : ℕ ↦ L * Real.sqrt (C * ((t : ℝ) / ((N + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun N : ℕ ↦ C * ((t : ℝ) * ((1 : ℝ) / ((N : ℝ) + 1))))
      atTop (𝓝 (C * ((t : ℝ) * 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.mul h1)
  have h3 : Tendsto (fun N : ℕ ↦ C * ((t : ℝ) / ((N + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa [mul_div_assoc, Nat.cast_add, Nat.cast_one, div_eq_mul_inv] using h2
  simpa using (tendsto_const_nhds (x := L)).mul (Real.continuous_sqrt.continuousAt.tendsto.comp h3)

private lemma multi_sde_markov_det_lip
    (b : MultiState d → MultiState d) (σ : MultiState d → Fin m → MultiState d)
    {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : ∀ j, LipschitzWith Lσ (fun x ↦ σ x j))
    {X₀ : MultiWienerPath m → MultiState d} {X : ℝ≥0 → MultiWienerPath m → MultiState d}
    (hX : IsGlobalMultiSDESolution (isOrthogonalFilteredBrownian_multiWiener m)
      (autoMultiSDEData (multiWienerFiltration m) (multiWienerMeasure m) b σ hb hσ) X₀ X)
    (hX0_mem : MemLp X₀ 2 (multiWienerMeasure m))
    (d₀ t : ℝ≥0) {C : Set (MultiWienerPath m)}
    (hC : MeasurableSet[multiWienerFiltration m d₀] C)
    {Lf : ℝ≥0} {f : MultiState d → ℝ} (hf : LipschitzWith Lf f) {Mf : ℝ}
    (hMf : ∀ y, |f y| ≤ Mf) :
    ∫ ω in C, f (X (d₀ + t) ω) ∂(multiWienerMeasure m) =
      ∫ ω in C, multiSDESemigroup b σ hb hσ t f (X d₀ ω) ∂(multiWienerMeasure m) := by
  let μ := multiWienerMeasure m
  let ℱ := multiWienerFiltration m
  let hW := isOrthogonalFilteredBrownian_multiWiener m
  let hWd := isOrthogonalFilteredBrownian_multiWiener_shift m d₀
  let S_et := MultiSDEEulerTimeData.ofAutonomous b σ hb hσ
  have hXd_sm : StronglyMeasurable[ℱ d₀] (X d₀) := by
    obtain ⟨bd, Hd, hsd⟩ := hX.horizon_solution d₀
    have h_adapt := hsd.predictable.stronglyAdapted d₀
    exact h_adapt
  have hXd_mem : MemLp (X d₀) 2 μ := by
    obtain ⟨bd, Hd, hsd⟩ := hX.horizon_solution d₀
    exact isMultiSDESolution_eval_memLp hX0_mem hsd le_rfl
  obtain ⟨b', H', hY⟩ := hX.shift_multiWiener hb hσ d₀ t
  obtain ⟨C_Y, hCY_nn, hCY⟩ := multi_sde_euler_uniform_grid_error hWd t S_et
    (X₀ := X d₀) (by change StronglyMeasurable[ℱ (d₀ + 0)] (X d₀); rwa [add_zero]) hXd_mem hY
  -- Define Euler step size `h_N = t / (N + 1)` and increment extractor `Δ(ω)`.
  have h_eq_N : ∀ N : ℕ,
      let h : ℝ≥0 := t / ((N + 1 : ℕ) : ℝ≥0)
      let Δ : MultiWienerPath m → (Fin (N + 1) → Fin m → ℝ) :=
        fun w i j ↦ w j (multiEulerTime h (i.val + 1)) - w j (multiEulerTime h i.val)
      ∫ ω in C, f (multiEulerMap b σ h (N + 1) (X d₀ ω) (Δ (multiWienerDetShift d₀ ω))) ∂μ =
        ∫ ω in C, (∫ w, f (multiEulerMap b σ h (N + 1) (X d₀ ω) (Δ w)) ∂μ) ∂μ := by
    intro N h Δ
    have hΔ_m : Measurable Δ :=
      Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
        ((ContinuousMap.measurable_eval (multiEulerTime h (i.val + 1))).comp
          (measurable_pi_apply j)).sub
        ((ContinuousMap.measurable_eval (multiEulerTime h i.val)).comp (measurable_pi_apply j))
    have hXd_m : Measurable (X d₀) := (hXd_sm.mono (ℱ.le d₀)).measurable
    have hC0 : MeasurableSet C := ℱ.le d₀ C hC
    -- Product factorization of `(X d₀, Δ ∘ θ_{d₀})` on `μ.restrict C`.
    have h_prod : (μ.restrict C).map (fun ω ↦ (X d₀ ω, Δ (multiWienerDetShift d₀ ω))) =
        ((μ.restrict C).map (X d₀)).prod (μ.map Δ) := by
      have : IsFiniteMeasure
          ((μ.restrict C).map (fun ω ↦ (X d₀ ω, Δ (multiWienerDetShift d₀ ω)))) :=
        Measure.isFiniteMeasure_map _ _
      have : IsFiniteMeasure ((μ.restrict C).map (X d₀)) := Measure.isFiniteMeasure_map _ _
      have : IsFiniteMeasure (μ.map Δ) := Measure.isFiniteMeasure_map _ _
      refine (Measure.prod_eq fun U V hU hV ↦ ?_).symm
      have hprod_m : Measurable (fun ω ↦ (X d₀ ω, Δ (multiWienerDetShift d₀ ω))) :=
        hXd_m.prodMk (hΔ_m.comp (measurable_multiWienerDetShift d₀))
      rw [Measure.map_apply hprod_m (hU.prod hV),
        Measure.restrict_apply (hprod_m (hU.prod hV)),
        Measure.map_apply hXd_m hU, Measure.restrict_apply (hXd_m hU),
        Measure.map_apply hΔ_m hV]
      have hCU : MeasurableSet[ℱ d₀] (C ∩ X d₀ ⁻¹' U) := hC.inter (hXd_sm.measurable hU)
      have h_sh := congrArg (fun ν : Measure (MultiWienerPath m) ↦ ν (Δ ⁻¹' V))
        (multiWiener_det_shift_restrict_map d₀ hCU)
      rw [Measure.map_apply (measurable_multiWienerDetShift d₀) (hΔ_m hV),
        Measure.restrict_apply ((measurable_multiWienerDetShift d₀) (hΔ_m hV)),
        Measure.smul_apply, smul_eq_mul] at h_sh
      have hset : (fun ω ↦ (X d₀ ω, Δ (multiWienerDetShift d₀ ω))) ⁻¹' (U ×ˢ V) ∩ C =
          multiWienerDetShift d₀ ⁻¹' (Δ ⁻¹' V) ∩ (C ∩ X d₀ ⁻¹' U) := by
        ext ω; simp [and_left_comm, and_comm, and_assoc]
      rw [hset, h_sh, Set.inter_comm]
    let G : MultiState d × (Fin (N + 1) → Fin m → ℝ) → ℝ :=
      fun q ↦ f (multiEulerMap b σ h (N + 1) q.1 q.2)
    have hG_cont : Continuous G :=
      hf.continuous.comp (continuous_multiEulerMap b σ hb.continuous
        (fun j ↦ (hσ j).continuous) h (N + 1))
    have hG_int : Integrable G (((μ.restrict C).map (X d₀)).prod (μ.map Δ)) := by
      have : IsFiniteMeasure (((μ.restrict C).map (X d₀)).prod (μ.map Δ)) := inferInstance
      exact Integrable.of_bound hG_cont.aestronglyMeasurable Mf
        (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hMf _)
    calc ∫ ω in C, G (X d₀ ω, Δ (multiWienerDetShift d₀ ω)) ∂μ
        = ∫ q, G q ∂((μ.restrict C).map (fun ω ↦ (X d₀ ω, Δ (multiWienerDetShift d₀ ω)))) :=
            (integral_map
              (hXd_m.prodMk (hΔ_m.comp (measurable_multiWienerDetShift d₀))).aemeasurable
              hG_cont.aestronglyMeasurable).symm
      _ = ∫ q, G q ∂(((μ.restrict C).map (X d₀)).prod (μ.map Δ)) := by rw [h_prod]
      _ = ∫ x, (∫ dw, G (x, dw) ∂(μ.map Δ)) ∂((μ.restrict C).map (X d₀)) :=
            integral_prod G hG_int
      _ = ∫ ω in C, (∫ dw, G (X d₀ ω, dw) ∂(μ.map Δ)) ∂μ :=
            integral_map hXd_m.aemeasurable
              (hG_cont.stronglyMeasurable.integral_prod_right).aestronglyMeasurable
      _ = ∫ ω in C, (∫ w, G (X d₀ ω, Δ w) ∂μ) ∂μ := by
            refine setIntegral_congr_fun hC0 fun ω _ ↦ ?_
            exact integral_map hΔ_m.aemeasurable
              (hG_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  -- Helper: Lipschitz bound `|∫ f(Y) - ∫ f(Z)| ≤ Lf * √(∫ ‖Y - Z‖²)`.
  have h_lip_l2 : ∀ {Y Z : MultiWienerPath m → MultiState d},
      MemLp Y 2 μ → MemLp Z 2 μ →
      ∫ ω, |f (Y ω) - f (Z ω)| ∂μ ≤ (Lf : ℝ) * Real.sqrt (∫ ω, ‖Y ω - Z ω‖ ^ 2 ∂μ) := by
    intro Y Z hYm hZm
    have hYZ : MemLp (fun ω ↦ Y ω - Z ω) 2 μ := hYm.sub hZm
    have hcs : ∫ ω, ‖Y ω - Z ω‖ ∂μ ≤ Real.sqrt (∫ ω, ‖Y ω - Z ω‖ ^ 2 ∂μ) := by
      let u := fun ω ↦ ‖Y ω - Z ω‖
      let m0 := ∫ ω, u ω ∂μ
      have h_var : 0 ≤ ∫ ω, (u ω - m0) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hu_sq : Integrable (fun ω ↦ u ω ^ 2) μ := hYZ.norm.integrable_sq
      have hu_1 : Integrable (fun ω ↦ 2 * m0 * u ω) μ :=
        (hYZ.norm.integrable one_le_two).const_mul _
      have h1 : ∫ ω, (u ω - m0) ^ 2 ∂μ = (∫ ω, u ω ^ 2 ∂μ) - m0 ^ 2 := by
        have h_sub_int : Integrable (fun ω ↦ u ω ^ 2 - 2 * m0 * u ω) μ := hu_sq.sub hu_1
        have he : (fun ω ↦ (u ω - m0) ^ 2) = fun ω ↦ (u ω ^ 2 - 2 * m0 * u ω) + m0 ^ 2 := by
          ext ω; ring
        rw [he, integral_add h_sub_int (integrable_const _), integral_sub hu_sq hu_1,
          integral_const_mul, integral_const, smul_eq_mul, measureReal_def, measure_univ,
          ENNReal.toReal_one, one_mul]
        change (∫ ω, u ω ^ 2 ∂μ) - 2 * m0 * m0 + m0 ^ 2 = (∫ ω, u ω ^ 2 ∂μ) - m0 ^ 2
        ring
      have hm0_nn : 0 ≤ m0 := integral_nonneg fun _ ↦ norm_nonneg _
      exact (Real.le_sqrt hm0_nn (integral_nonneg fun _ ↦ sq_nonneg _)).mpr (by linarith)
    calc ∫ ω, |f (Y ω) - f (Z ω)| ∂μ
        ≤ ∫ ω, (Lf : ℝ) * ‖Y ω - Z ω‖ ∂μ := by
            refine integral_mono ?_ ((hYZ.norm.integrable one_le_two).const_mul _) fun ω ↦ by
              simpa [Real.dist_eq, dist_eq_norm] using hf.dist_le_mul (Y ω) (Z ω)
            exact Integrable.of_bound
              ((hf.continuous.comp_aestronglyMeasurable hYm.aestronglyMeasurable).sub
                (hf.continuous.comp_aestronglyMeasurable hZm.aestronglyMeasurable)).norm
              (2 * Mf) (ae_of_all _ fun ω ↦ by
                rw [Real.norm_eq_abs, abs_abs]
                linarith [abs_sub (f (Y ω)) (f (Z ω)), hMf (Y ω), hMf (Z ω)])
      _ = (Lf : ℝ) * ∫ ω, ‖Y ω - Z ω‖ ∂μ := integral_const_mul _ _
      _ ≤ (Lf : ℝ) * Real.sqrt (∫ ω, ‖Y ω - Z ω‖ ^ 2 ∂μ) :=
            mul_le_mul_of_nonneg_left hcs (NNReal.coe_nonneg Lf)
  -- LHS converges to `∫ ω in C, f (X (d₀ + t) ω) ∂μ`.
  have h_lhs : Tendsto (fun N : ℕ ↦
      let h : ℝ≥0 := t / ((N + 1 : ℕ) : ℝ≥0)
      let Δ : MultiWienerPath m → (Fin (N + 1) → Fin m → ℝ) :=
        fun w i j ↦ w j (multiEulerTime h (i.val + 1)) - w j (multiEulerTime h i.val)
      ∫ ω in C, f (multiEulerMap b σ h (N + 1) (X d₀ ω) (Δ (multiWienerDetShift d₀ ω))) ∂μ)
      atTop (𝓝 (∫ ω in C, f (X (d₀ + t) ω) ∂μ)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) (tendsto_mul_sqrt_div Lf C_Y t)
    set h : ℝ≥0 := t / ((N + 1 : ℕ) : ℝ≥0)
    have h_map_eq : ∀ ω, multiEulerMap b σ h (N + 1) (X d₀ ω)
        (fun i j ↦ multiWienerDetShift d₀ ω j (multiEulerTime h (i.val + 1)) -
          multiWienerDetShift d₀ ω j (multiEulerTime h i.val)) =
        multiEulerState S_et.drift S_et.diff (shiftBrownian (multiWienerCoord m) d₀) h (X d₀)
          (N + 1) ω := fun ω ↦ by
      have h_eq_inc : (fun (i : Fin (N + 1)) j ↦
          multiWienerDetShift d₀ ω j (multiEulerTime h (i.val + 1)) -
            multiWienerDetShift d₀ ω j (multiEulerTime h i.val)) =
          fun i j ↦ shiftBrownian (multiWienerCoord m) d₀ j (multiEulerTime h (i.val + 1)) ω -
            shiftBrownian (multiWienerCoord m) d₀ j (multiEulerTime h i.val) ω := by
        ext i j; simp [multiWienerDetShift, wienerDetShift, shiftBrownian, multiWienerCoord]
      rw [h_eq_inc]
      exact multiEulerMap_eq_multiEulerState b σ (shiftBrownian (multiWienerCoord m) d₀) h
        (X d₀) (N + 1) ω
    have h_ht : multiEulerTime h (N + 1) ≤ t := by
      simp only [multiEulerTime, h]
      exact (mul_div_cancel₀ t (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N))).le
    have h_eul_mem : MemLp (multiEulerState S_et.drift S_et.diff
        (shiftBrownian (multiWienerCoord m) d₀) h (X d₀) (N + 1)) 2 μ :=
      (multiEulerState_adapted_and_memLp hWd t S_et
        (by change StronglyMeasurable[ℱ (d₀ + 0)] (X d₀); rwa [add_zero])
        hXd_mem h (N + 1) h_ht).2
    have hY_mem : MemLp (X (d₀ + t)) 2 μ := isMultiSDESolution_eval_memLp hXd_mem hY le_rfl
    have hfE_int : Integrable (fun ω ↦ f (multiEulerState S_et.drift S_et.diff
        (shiftBrownian (multiWienerCoord m) d₀) h (X d₀) (N + 1) ω)) μ :=
      Integrable.of_bound
        (hf.continuous.comp_aestronglyMeasurable h_eul_mem.aestronglyMeasurable) Mf
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hMf _)
    have hfY_int : Integrable (fun ω ↦ f (X (d₀ + t) ω)) μ :=
      Integrable.of_bound (hf.continuous.comp_aestronglyMeasurable hY_mem.aestronglyMeasurable) Mf
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hMf _)
    have h_abs_int : Integrable (fun ω ↦ |f (multiEulerState S_et.drift S_et.diff
        (shiftBrownian (multiWienerCoord m) d₀) h (X d₀) (N + 1) ω) - f (X (d₀ + t) ω)|) μ :=
      (hfE_int.sub hfY_int).abs
    calc ‖∫ ω in C, f (multiEulerMap b σ h (N + 1) (X d₀ ω) _) ∂μ -
            ∫ ω in C, f (X (d₀ + t) ω) ∂μ‖
        = |∫ ω in C, (f (multiEulerState S_et.drift S_et.diff
            (shiftBrownian (multiWienerCoord m) d₀) h (X d₀) (N + 1) ω) -
              f (X (d₀ + t) ω)) ∂μ| := by
            simp_rw [h_map_eq, Real.norm_eq_abs]
            rw [← integral_sub hfE_int.integrableOn hfY_int.integrableOn]
      _ ≤ ∫ ω in C, |f (multiEulerState S_et.drift S_et.diff
            (shiftBrownian (multiWienerCoord m) d₀) h (X d₀) (N + 1) ω) - f (X (d₀ + t) ω)| ∂μ :=
            abs_integral_le_integral_abs
      _ ≤ ∫ ω, |f (multiEulerState S_et.drift S_et.diff
            (shiftBrownian (multiWienerCoord m) d₀) h (X d₀) (N + 1) ω) - f (X (d₀ + t) ω)| ∂μ :=
            setIntegral_le_integral h_abs_int (ae_of_all _ fun _ ↦ abs_nonneg _)
      _ ≤ (Lf : ℝ) * Real.sqrt (∫ ω, ‖X (d₀ + t) ω - multiEulerState S_et.drift S_et.diff
            (shiftBrownian (multiWienerCoord m) d₀) h (X d₀) (N + 1) ω‖ ^ 2 ∂μ) := by
            have hl := h_lip_l2 hY_mem h_eul_mem
            have heq : ∀ ω, |f (multiEulerState S_et.drift S_et.diff
                (shiftBrownian (multiWienerCoord m) d₀) h (X d₀) (N + 1) ω) - f (X (d₀ + t) ω)| =
                |f (X (d₀ + t) ω) - f (multiEulerState S_et.drift S_et.diff
                (shiftBrownian (multiWienerCoord m) d₀) h (X d₀) (N + 1) ω)| :=
              fun ω ↦ abs_sub_comm _ _
            simpa only [heq] using hl
      _ ≤ (Lf : ℝ) * Real.sqrt (C_Y * ((t : ℝ) / ((N + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hCY (N + 1) (Nat.succ_pos N)))
              (NNReal.coe_nonneg Lf)
  -- RHS converges to `∫ ω in C, multiSDESemigroup b σ hb hσ t f (X d₀ ω) ∂μ` by DCT.
  have h_rhs : Tendsto (fun N : ℕ ↦
      let h : ℝ≥0 := t / ((N + 1 : ℕ) : ℝ≥0)
      let Δ : MultiWienerPath m → (Fin (N + 1) → Fin m → ℝ) :=
        fun w i j ↦ w j (multiEulerTime h (i.val + 1)) - w j (multiEulerTime h i.val)
      ∫ ω in C, (∫ w, f (multiEulerMap b σ h (N + 1) (X d₀ ω) (Δ w)) ∂μ) ∂μ)
      atTop (𝓝 (∫ ω in C, multiSDESemigroup b σ hb hσ t f (X d₀ ω) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Mf) ?_ (integrable_const Mf) ?_ ?_
    · intro N
      let h : ℝ≥0 := t / ((N + 1 : ℕ) : ℝ≥0)
      let Δ : MultiWienerPath m → (Fin (N + 1) → Fin m → ℝ) :=
        fun w i j ↦ w j (multiEulerTime h (i.val + 1)) - w j (multiEulerTime h i.val)
      have hΔ_m : Measurable Δ :=
        Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
          ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply j)).sub
          ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply j))
      have hG_m : StronglyMeasurable (Function.uncurry fun (x : MultiState d)
          (w : MultiWienerPath m) ↦ f (multiEulerMap b σ h (N + 1) x (Δ w))) :=
        (hf.continuous.comp (continuous_multiEulerMap b σ hb.continuous
          (fun j ↦ (hσ j).continuous) h (N + 1))).stronglyMeasurable.comp_measurable
          (measurable_fst.prodMk (hΔ_m.comp measurable_snd))
      exact (hG_m.integral_prod_right.comp_measurable
        (hXd_sm.mono (ℱ.le d₀)).measurable).aestronglyMeasurable
    · intro N
      refine ae_of_all _ fun ω ↦ ?_
      let h : ℝ≥0 := t / ((N + 1 : ℕ) : ℝ≥0)
      let Δ : MultiWienerPath m → (Fin (N + 1) → Fin m → ℝ) :=
        fun w i j ↦ w j (multiEulerTime h (i.val + 1)) - w j (multiEulerTime h i.val)
      have hbd := norm_integral_le_of_norm_le_const (μ := μ) (C := Mf)
        (f := fun w ↦ f (multiEulerMap b σ h (N + 1) (X d₀ ω) (Δ w)))
        (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact hMf _)
      simpa only [h, Δ, Nat.cast_add, Nat.cast_one, measureReal_def, measure_univ,
        ENNReal.toReal_one, mul_one] using hbd
    · refine ae_of_all _ fun ω ↦ ?_
      let x := X d₀ ω
      obtain ⟨bx, Hx, hsx⟩ := (multiAutoSol_spec b σ hb hσ x).horizon_solution t
      obtain ⟨C_x, _, hCx⟩ := multi_sde_euler_uniform_grid_error hW t S_et
        (X₀ := fun _ ↦ x) stronglyMeasurable_const (memLp_const x) hsx
      have hx_mem : MemLp (multiAutoSol b σ hb hσ x t) 2 μ :=
        isMultiSDESolution_eval_memLp (memLp_const x) hsx le_rfl
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) (tendsto_mul_sqrt_div Lf C_x t)
      set h : ℝ≥0 := t / ((N + 1 : ℕ) : ℝ≥0)
      have heq_w : ∀ w, multiEulerMap b σ h (N + 1) x
          (fun i j ↦ w j (multiEulerTime h (i.val + 1)) - w j (multiEulerTime h i.val)) =
          multiEulerState S_et.drift S_et.diff (multiWienerCoord m) h (fun _ ↦ x) (N + 1) w :=
        fun w ↦ multiEulerMap_eq_multiEulerState b σ (multiWienerCoord m) h (fun _ ↦ x) (N + 1) w
      have h_ht : multiEulerTime h (N + 1) ≤ t := by
        simp only [multiEulerTime, h]
        exact (mul_div_cancel₀ t (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N))).le
      have h_ex_mem : MemLp (multiEulerState S_et.drift S_et.diff
          (multiWienerCoord m) h (fun _ ↦ x) (N + 1)) 2 μ :=
        (multiEulerState_adapted_and_memLp hW t S_et
          stronglyMeasurable_const (memLp_const x) h (N + 1) h_ht).2
      have hfxE_int : Integrable (fun w ↦ f (multiEulerState S_et.drift S_et.diff
          (multiWienerCoord m) h (fun _ ↦ x) (N + 1) w)) μ :=
        Integrable.of_bound
          (hf.continuous.comp_aestronglyMeasurable h_ex_mem.aestronglyMeasurable) Mf
          (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact hMf _)
      have hfx_int : Integrable (fun w ↦ f (multiAutoSol b σ hb hσ x t w)) μ :=
        Integrable.of_bound (hf.continuous.comp_aestronglyMeasurable hx_mem.aestronglyMeasurable) Mf
          (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact hMf _)
      calc ‖∫ w, f (multiEulerMap b σ h (N + 1) x _) ∂μ -
              multiSDESemigroup b σ hb hσ t f x‖
          = |∫ w, (f (multiEulerState S_et.drift S_et.diff (multiWienerCoord m) h
              (fun _ ↦ x) (N + 1) w) - f (multiAutoSol b σ hb hσ x t w)) ∂μ| := by
              simp_rw [heq_w, multiSDESemigroup, Real.norm_eq_abs]
              rw [← integral_sub hfxE_int hfx_int]
        _ ≤ ∫ w, |f (multiEulerState S_et.drift S_et.diff (multiWienerCoord m) h
              (fun _ ↦ x) (N + 1) w) - f (multiAutoSol b σ hb hσ x t w)| ∂μ :=
              abs_integral_le_integral_abs
        _ ≤ (Lf : ℝ) * Real.sqrt (∫ w, ‖multiAutoSol b σ hb hσ x t w -
              multiEulerState S_et.drift S_et.diff (multiWienerCoord m) h
              (fun _ ↦ x) (N + 1) w‖ ^ 2 ∂μ) := by
              have hl := h_lip_l2 hx_mem h_ex_mem
              have he : (fun w ↦ |f (multiEulerState S_et.drift S_et.diff (multiWienerCoord m) h
                  (fun _ ↦ x) (N + 1) w) - f (multiAutoSol b σ hb hσ x t w)|) =
                  fun w ↦ |f (multiAutoSol b σ hb hσ x t w) -
                  f (multiEulerState S_et.drift S_et.diff (multiWienerCoord m) h
                  (fun _ ↦ x) (N + 1) w)| := funext fun w ↦ abs_sub_comm _ _
              rwa [he]
        _ ≤ (Lf : ℝ) * Real.sqrt (C_x * ((t : ℝ) / ((N + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hCx (N + 1) (Nat.succ_pos N)))
                (NNReal.coe_nonneg Lf)
  exact tendsto_nhds_unique h_lhs (h_rhs.congr fun N ↦ (h_eq_N N).symm)

/-! ### Strong Markov property at almost surely finite stopping times -/

/-- Lower dyadic approximation `τ_n⁻(s) := ⌊2^n s⌋ / 2^n` (with value `0` at `⊤`). -/
private def dyadicLowerNN (n : ℕ) : WithTop ℝ≥0 → ℝ≥0
  | none => 0
  | some s => (Nat.floor ((2 : ℝ≥0) ^ n * s) : ℝ≥0) / (2 : ℝ≥0) ^ n

private lemma dyadicUpperNN_tendsto (s : ℝ≥0) :
    Tendsto (fun n ↦ dyadicUpperNN n (s : WithTop ℝ≥0)) atTop (𝓝 s) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n : ℕ ↦ s + 1 / (2 : ℝ≥0) ^ n) atTop (𝓝 s) by
      have h0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      have h1 : Tendsto (fun n : ℕ ↦ s + (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 (s + 0)) :=
        tendsto_const_nhds.add h0
      simpa [one_div_pow] using h1)
    (fun n ↦ (dyadicUpperNN_spec n s).1.le) (fun n ↦ (dyadicUpperNN_spec n s).2)

private lemma dyadicLowerNN_tendsto (s : ℝ≥0) :
    Tendsto (fun n ↦ dyadicLowerNN n (s : WithTop ℝ≥0)) atTop (𝓝 s) := by
  have h2pos : ∀ n : ℕ, (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := fun n ↦ by positivity
  have h_le : ∀ n : ℕ, dyadicLowerNN n (s : WithTop ℝ≥0) ≤ s := fun n ↦ by
    change (Nat.floor ((2 : ℝ≥0) ^ n * s) : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ s
    rw [div_le_iff₀ (h2pos n)]
    simpa [mul_comm] using Nat.floor_le (by positivity : (0 : ℝ≥0) ≤ (2 : ℝ≥0) ^ n * s)
  have h_ge : ∀ n : ℕ, s ≤ dyadicLowerNN n (s : WithTop ℝ≥0) + 1 / (2 : ℝ≥0) ^ n := fun n ↦ by
    change s ≤ (Nat.floor ((2 : ℝ≥0) ^ n * s) : ℝ≥0) / (2 : ℝ≥0) ^ n + 1 / (2 : ℝ≥0) ^ n
    rw [← add_div, le_div_iff₀ (h2pos n)]
    have hlt := Nat.lt_floor_add_one ((2 : ℝ≥0) ^ n * s)
    simpa [mul_comm] using hlt.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun n : ℕ ↦ s - 1 / (2 : ℝ≥0) ^ n) atTop (𝓝 s) by
      have h0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      have h1 : Tendsto (fun n : ℕ ↦ s - (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 (s - 0)) :=
        tendsto_const_nhds.sub h0
      simpa [one_div_pow] using h1)
    tendsto_const_nhds
    (fun n ↦ tsub_le_iff_right.mpr (h_ge n)) h_le

/-- **Continuous-time strong Markov property for autonomous Lipschitz SDEs (`4.06`):**
For any globally Lipschitz autonomous coefficients `b : MultiState d → MultiState d` and
`σ : MultiState d → Fin m → MultiState d`, any `L²` initial state `X₀`, any global
strong solution `X` on `(MultiWienerPath m, multiWienerFiltration m, multiWienerMeasure m)`, any
almost surely finite stopping time `τ : MultiWienerPath m → WithTop ℝ≥0`, any lag `t : ℝ≥0`, and
any strongly measurable observable `f : MultiState d → ℝ` such that
`ω ↦ f (X ((τ ω).untopD 0 + t) ω)` is integrable under `multiWienerMeasure m`,
`𝔼[f (X_{τ+t}) | ℱ_τ] =ᵐ multiSDESemigroup b σ hb hσ t f (X_τ)`.

Adapted from [karatzasshreve1991]: differs from the source theorem by proving the deterministic-time
Markov property via Euler–Maruyama convergence and passing to arbitrary a.s.-finite stopping times
via dyadic approximations (`τ_n⁻ ↑ τ` for stopping-time measurability and `τ_n⁺ ↓ τ` for the
Markov identity), Feller continuity from `multi_sde_l2_diff_le`, bounded Lipschitz approximation of
open-set indicators with the Dynkin π-λ theorem, and `f⁺ - f⁻` decomposition (avoiding
right-continuity augmentation of `multiWienerFiltration m`). -/
@[main_result, cite karatzasshreve1991 "Strong Markov property for Lipschitz SDEs"
  (relation := adapted)]
theorem multi_sde_strong_markov
    (b : MultiState d → MultiState d) (σ : MultiState d → Fin m → MultiState d)
    {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : ∀ j, LipschitzWith Lσ (fun x ↦ σ x j))
    {X₀ : MultiWienerPath m → MultiState d} {X : ℝ≥0 → MultiWienerPath m → MultiState d}
    (hX : IsGlobalMultiSDESolution (isOrthogonalFilteredBrownian_multiWiener m)
      (autoMultiSDEData (multiWienerFiltration m) (multiWienerMeasure m) b σ hb hσ) X₀ X)
    (hX0_mem : MemLp X₀ 2 (multiWienerMeasure m))
    {τ : MultiWienerPath m → WithTop ℝ≥0}
    (hτ : IsStoppingTime (multiWienerFiltration m) τ)
    (hfinite : ∀ᵐ ω ∂(multiWienerMeasure m), τ ω ≠ ⊤)
    (t : ℝ≥0) {f : MultiState d → ℝ} (hf : StronglyMeasurable f)
    (hf_int : Integrable (fun ω ↦ f (X ((τ ω).untopD 0 + t) ω)) (multiWienerMeasure m)) :
    (multiWienerMeasure m)[fun ω ↦ f (X ((τ ω).untopD 0 + t) ω) | hτ.measurableSpace]
      =ᵐ[multiWienerMeasure m]
        fun ω ↦ multiSDESemigroup b σ hb hσ t f (X ((τ ω).untopD 0) ω) := by
  let μ := multiWienerMeasure m
  let ℱ := multiWienerFiltration m
  let P := multiSDESemigroup b σ hb hσ t
  let K := multiSDEKernel b σ hb hσ t
  let Xτ : MultiWienerPath m → MultiState d := fun ω ↦ X ((τ ω).untopD 0) ω
  let Xτt : MultiWienerPath m → MultiState d := fun ω ↦ X ((τ ω).untopD 0 + t) ω
  have hX_meas : ∀ q : ℝ≥0, Measurable (X q) := fun q ↦ by
    obtain ⟨bd, _, hsd⟩ := hX.horizon_solution q
    exact (hsd.predictable.stronglyAdapted q).measurable.mono (ℱ.le q) le_rfl
  have hX_sm_F : ∀ q : ℝ≥0, Measurable[ℱ q] (X q) := fun q ↦ by
    obtain ⟨bd, _, hsd⟩ := hX.horizon_solution q
    exact (hsd.predictable.stronglyAdapted q).measurable
  have hlt_eq : ∀ q : ℝ≥0, MeasurableSet[ℱ q] {ω | τ ω < (q : WithTop ℝ≥0)} := fun q ↦ by
    by_cases hq0 : q = 0
    · subst hq0
      have : {ω | τ ω < ((0 : ℝ≥0) : WithTop ℝ≥0)} = ∅ := by ext ω; cases τ ω <;> simp
      rw [this]; exact @MeasurableSet.empty _ (ℱ 0)
    · have hq_pos : 0 < q := pos_iff_ne_zero.mpr hq0
      have h_un : {ω | τ ω < (q : WithTop ℝ≥0)} =
          ⋃ j : ℕ, {ω | τ ω ≤ (((q - 1 / ((j + 1 : ℕ) : ℝ≥0) : ℝ≥0) : WithTop ℝ≥0))} := by
        ext ω
        cases hτω : τ ω with
        | top =>
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion]; rw [hτω]
          simp only [not_top_lt, top_le_iff, WithTop.coe_ne_top, exists_false]
        | coe s =>
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion]; rw [hτω]
          simp only [WithTop.coe_lt_coe, WithTop.coe_le_coe]
          constructor
          · intro hsq
            obtain ⟨j, hj⟩ := exists_nat_gt (1 / ((q : ℝ) - (s : ℝ)))
            refine ⟨j, ?_⟩
            have hpos : (0 : ℝ) < (q : ℝ) - (s : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hsq)
            have hinv : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) < (q : ℝ) - (s : ℝ) := by
              have hjp : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
              have hj1 : 1 / ((q : ℝ) - (s : ℝ)) < ((j + 1 : ℕ) : ℝ) :=
                hj.trans (by push_cast; linarith)
              rw [div_lt_iff₀ hjp]
              have := (div_lt_iff₀ hpos).mp hj1
              linarith
            rw [← NNReal.coe_le_coe]
            have hq_ge : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by linarith [s.coe_nonneg]
            rw [NNReal.coe_sub (by
              rw [← NNReal.coe_le_coe]; push_cast at hq_ge ⊢; exact hq_ge)]
            push_cast at hinv ⊢; linarith
          · rintro ⟨j, hle⟩
            exact lt_of_le_of_lt hle (tsub_lt_self hq_pos (by positivity))
      rw [h_un]
      exact MeasurableSet.iUnion fun j ↦ ℱ.mono tsub_le_self _ (hτ _)
  -- Helper: dyadic partition of `A ∈ ℱ_τ` into `S n r ∈ ℱ (d_hi r)`.
  have h_dyad_part : ∀ (A : Set (MultiWienerPath m)), MeasurableSet[hτ.measurableSpace] A →
      ∀ n : ℕ,
      let d_hi : ℕ → ℝ≥0 := fun r ↦ ((r + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n
      let d_lo : ℕ → ℝ≥0 := fun r ↦ (r : ℝ≥0) / (2 : ℝ≥0) ^ n
      let S : ℕ → Set (MultiWienerPath m) := fun r ↦
        A ∩ {ω | (d_lo r : WithTop ℝ≥0) ≤ τ ω} ∩ {ω | τ ω < (d_hi r : WithTop ℝ≥0)}
      (∀ r, MeasurableSet[ℱ (d_hi r)] (S r)) ∧
      Pairwise (Disjoint on S) ∧
      (A =ᵐ[μ] ⋃ r, S r) ∧
      (∀ r ω, ω ∈ S r → dyadicUpperNN n (τ ω) = d_hi r) ∧
      (∀ r ω, ω ∈ S r → dyadicLowerNN n (τ ω) = d_lo r) := by
    intro A hA n d_hi d_lo S
    have hfl_eq : ∀ (r : ℕ) (ω : MultiWienerPath m) (s : ℝ≥0),
        τ ω = (s : WithTop ℝ≥0) → (d_lo r : WithTop ℝ≥0) ≤ τ ω → τ ω < (d_hi r : WithTop ℝ≥0) →
        Nat.floor ((2 : ℝ≥0) ^ n * s) = r := fun r ω s hτω h1 h2 ↦ by
      have h2pos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := by positivity
      have hge : d_lo r ≤ s := WithTop.coe_le_coe.mp (by simpa [hτω] using h1)
      have hlt : s < d_hi r := WithTop.coe_lt_coe.mp (by simpa [hτω] using h2)
      have hfl_ge : (r : ℝ≥0) ≤ (2 : ℝ≥0) ^ n * s := by
        simpa [mul_comm] using (div_le_iff₀ h2pos).mp hge
      have hfl_lt : (2 : ℝ≥0) ^ n * s < ((r + 1 : ℕ) : ℝ≥0) := by
        simpa [mul_comm] using (lt_div_iff₀ h2pos).mp hlt
      exact (Nat.floor_eq_iff (by positivity)).mpr ⟨hfl_ge, by push_cast at hfl_lt; exact hfl_lt⟩
    refine ⟨fun r ↦ ?_, fun r₁ r₂ hne ↦ ?_, ?_, fun r ω hω ↦ ?_, fun r ω hω ↦ ?_⟩
    · have hd_le : d_lo r ≤ d_hi r := by dsimp only [d_lo, d_hi]; gcongr; exact Nat.le_succ r
      have h1 : MeasurableSet[ℱ (d_hi r)] (A ∩ {ω | τ ω ≤ (d_hi r : WithTop ℝ≥0)}) := hA.2 (d_hi r)
      have h2 := hlt_eq (d_hi r)
      have h3 : MeasurableSet[ℱ (d_hi r)] {ω | (d_lo r : WithTop ℝ≥0) ≤ τ ω} := by
        have : {ω | (d_lo r : WithTop ℝ≥0) ≤ τ ω} = {ω | τ ω < (d_lo r : WithTop ℝ≥0)}ᶜ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]; exact not_lt.symm
        rw [this]; exact (ℱ.mono hd_le _ (hlt_eq (d_lo r))).compl
      have h_eq_S : S r = (A ∩ {ω | τ ω ≤ (d_hi r : WithTop ℝ≥0)}) ∩
          {ω | (d_lo r : WithTop ℝ≥0) ≤ τ ω} ∩ {ω | τ ω < (d_hi r : WithTop ℝ≥0)} := by
        ext ω; simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨⟨ha, hge⟩, hlt⟩ ↦ ⟨⟨⟨ha, hlt.le⟩, hge⟩, hlt⟩,
          fun ⟨⟨⟨ha, _⟩, hge⟩, hlt⟩ ↦ ⟨⟨ha, hge⟩, hlt⟩⟩
      rw [h_eq_S]; exact (h1.inter h3).inter h2
    · change Disjoint (S r₁) (S r₂)
      rw [Set.disjoint_left]
      intro ω h1 h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h_le : d_hi r₁ ≤ d_lo r₂ := by dsimp only [d_hi, d_lo]; gcongr; exact hlt
        exact not_lt_of_ge ((WithTop.coe_le_coe.mpr h_le).trans h2.1.2) h1.2
      · have h_le : d_hi r₂ ≤ d_lo r₁ := by dsimp only [d_hi, d_lo]; gcongr; exact hgt
        exact not_lt_of_ge ((WithTop.coe_le_coe.mpr h_le).trans h1.1.2) h2.2
    · filter_upwards [hfinite] with ω hω
      refine propext ?_
      cases hτω : τ ω with
      | top => exact absurd hτω hω
      | coe s =>
        simp only [Set.mem_iUnion, S, Set.mem_inter_iff, Set.mem_ofPred_eq, hτω,
          WithTop.coe_le_coe, WithTop.coe_lt_coe]
        refine ⟨fun ha ↦ ?_, fun ⟨_, ⟨ha, _⟩, _⟩ ↦ ha⟩
        refine ⟨Nat.floor ((2 : ℝ≥0) ^ n * s), ⟨ha, ?_⟩, ?_⟩
        · dsimp only [d_lo]
          rw [div_le_iff₀ (by positivity : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n)]
          simpa [mul_comm] using Nat.floor_le (by positivity : (0 : ℝ≥0) ≤ (2 : ℝ≥0) ^ n * s)
        · exact (dyadicUpperNN_spec n s).1
    · cases hτω : τ ω with
      | top =>
        have hlt : τ ω < (d_hi r : WithTop ℝ≥0) := hω.2
        rw [hτω] at hlt; exact absurd hlt not_top_lt
      | coe s =>
        have hfl := hfl_eq r ω s hτω hω.1.2 hω.2
        simp [dyadicUpperNN, hfl, d_hi]
    · cases hτω : τ ω with
      | top =>
        have hlt : τ ω < (d_hi r : WithTop ℝ≥0) := hω.2
        rw [hτω] at hlt; exact absurd hlt not_top_lt
      | coe s =>
        have hfl := hfl_eq r ω s hτω hω.1.2 hω.2
        simp [dyadicLowerNN, hfl, d_lo]
  -- Helper: measurability of `ω ↦ F (dyadicUpperNN n (τ ω)) ω`.
  have h_meas_dyad_up : ∀ (n : ℕ) (F : ℝ≥0 → MultiWienerPath m → ℝ),
      (∀ q, Measurable (F q)) → Measurable (fun ω ↦ F (dyadicUpperNN n (τ ω)) ω) := by
    intro n F hF
    let d_hi : ℕ → ℝ≥0 := fun r ↦ ((r + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n
    let d_lo : ℕ → ℝ≥0 := fun r ↦ (r : ℝ≥0) / (2 : ℝ≥0) ^ n
    let S : ℕ → Set (MultiWienerPath m) := fun r ↦
      Set.univ ∩ {ω | (d_lo r : WithTop ℝ≥0) ≤ τ ω} ∩ {ω | τ ω < (d_hi r : WithTop ℝ≥0)}
    obtain ⟨hS_d, _, _, hS_eq, _⟩ := h_dyad_part Set.univ MeasurableSet.univ n
    have htop_m : MeasurableSet {ω | τ ω = ⊤} :=
      (hτ.measurable.mono hτ.measurableSpace_le le_rfl) (measurableSet_singleton ⊤)
    intro E hE
    have hpre : (fun ω ↦ F (dyadicUpperNN n (τ ω)) ω) ⁻¹' E =
        (⋃ r : ℕ, S r ∩ F (d_hi r) ⁻¹' E) ∪ ({ω | τ ω = ⊤} ∩ F 0 ⁻¹' E) := by
      ext ω
      cases hτω : τ ω with
      | top =>
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
          Set.mem_ofPred_eq, hτω, true_and, dyadicUpperNN]
        refine ⟨fun h ↦ Or.inr h, fun h ↦ ?_⟩
        rcases h with ⟨r, hr, _⟩ | h
        · have hlt : τ ω < (d_hi r : WithTop ℝ≥0) := hr.2
          rw [hτω] at hlt; exact absurd hlt not_top_lt
        · exact h
      | coe s =>
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
          Set.mem_ofPred_eq, hτω, WithTop.coe_ne_top, false_and, or_false]
        constructor
        · intro hmem
          let r := Nat.floor ((2 : ℝ≥0) ^ n * s)
          have hr_mem : ω ∈ S r := by
            refine ⟨⟨trivial, ?_⟩, ?_⟩
            · simp only [Set.mem_ofPred_eq, hτω, WithTop.coe_le_coe, d_lo]
              rw [div_le_iff₀ (by positivity : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n)]
              have hf0 : (r : ℝ≥0) ≤ (2 : ℝ≥0) ^ n * s := Nat.floor_le (by positivity)
              rwa [mul_comm] at hf0
            · simp only [Set.mem_ofPred_eq, hτω, WithTop.coe_lt_coe]
              exact (dyadicUpperNN_spec n s).1
          have hd : dyadicUpperNN n (s : WithTop ℝ≥0) = d_hi r := by
            have := hS_eq r ω hr_mem; rwa [hτω] at this
          refine ⟨r, hr_mem, ?_⟩
          rw [← hd]; exact hmem
        · rintro ⟨r, hr_mem, hmem⟩
          have hd : dyadicUpperNN n (s : WithTop ℝ≥0) = d_hi r := by
            have := hS_eq r ω hr_mem; rwa [hτω] at this
          change F (dyadicUpperNN n (s : WithTop ℝ≥0)) ω ∈ E
          rw [hd]; exact hmem
    rw [hpre]
    exact (MeasurableSet.iUnion fun r ↦
      (ℱ.le (d_hi r) _ (hS_d r)).inter (hF (d_hi r) hE)).union (htop_m.inter (hF 0 hE))
  -- Step 1: `Xτ` is a.e.-`hτ.measurableSpace`-strongly measurable via lower dyadic approximations.
  have hXτ_sm : AEStronglyMeasurable[hτ.measurableSpace] Xτ μ := by
    let Xn : ℕ → MultiWienerPath m → MultiState d := fun n ω ↦ X (dyadicLowerNN n (τ ω)) ω
    have hXn_sm : ∀ n, StronglyMeasurable[hτ.measurableSpace] (Xn n) := fun n ↦ by
      let d_hi : ℕ → ℝ≥0 := fun r ↦ ((r + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n
      let d_lo : ℕ → ℝ≥0 := fun r ↦ (r : ℝ≥0) / (2 : ℝ≥0) ^ n
      let S : ℕ → Set (MultiWienerPath m) := fun r ↦
        Set.univ ∩ {ω | (d_lo r : WithTop ℝ≥0) ≤ τ ω} ∩ {ω | τ ω < (d_hi r : WithTop ℝ≥0)}
      obtain ⟨hS_d, _, _, _, hS_lo⟩ := h_dyad_part Set.univ MeasurableSet.univ n
      have htop_iSup : MeasurableSet[⨆ u, ℱ u] {ω | τ ω = ⊤} := by
        have : {ω | τ ω = ⊤} = (⋃ k : ℕ, {ω | τ ω ≤ ((k : ℝ≥0) : WithTop ℝ≥0)})ᶜ := by
          ext ω; cases hτω : τ ω with
          | top => simp [hτω]
          | coe s =>
            simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, hτω,
              WithTop.coe_ne_top, WithTop.coe_le_coe, not_exists, not_le]
            obtain ⟨k, hk⟩ := exists_nat_ge (s : ℝ)
            exact ⟨False.elim, fun h ↦ absurd (h k) (by rw [not_lt]; exact_mod_cast hk)⟩
        rw [this]
        have hu : MeasurableSet[⨆ u, ℱ u] (⋃ k : ℕ, {ω | τ ω ≤ ((k : ℝ≥0) : WithTop ℝ≥0)}) :=
          @MeasurableSet.iUnion _ _ (⨆ u, ℱ u) _ _ fun k ↦
            le_iSup (fun u ↦ ℱ u) (k : ℝ≥0) _ (hτ (k : ℝ≥0))
        exact hu.compl
      have hm_n : Measurable[hτ.measurableSpace] (Xn n) := by
        intro E hE
        have hpre : Xn n ⁻¹' E =
            (⋃ r : ℕ, S r ∩ X (d_lo r) ⁻¹' E) ∪ ({ω | τ ω = ⊤} ∩ X 0 ⁻¹' E) := by
          ext ω
          cases hτω : τ ω with
          | top =>
            simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
              Set.mem_ofPred_eq, hτω, true_and, Xn, dyadicLowerNN]
            refine ⟨fun h ↦ Or.inr h, fun h ↦ ?_⟩
            rcases h with ⟨r, hr, _⟩ | h
            · have hlt : τ ω < (d_hi r : WithTop ℝ≥0) := hr.2
              rw [hτω] at hlt; exact absurd hlt not_top_lt
            · exact h
          | coe s =>
            simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
              Set.mem_ofPred_eq, hτω, WithTop.coe_ne_top, false_and, or_false]
            constructor
            · intro hmem
              let r := Nat.floor ((2 : ℝ≥0) ^ n * s)
              have hr_mem : ω ∈ S r := by
                refine ⟨⟨trivial, ?_⟩, ?_⟩
                · simp only [Set.mem_ofPred_eq, hτω, WithTop.coe_le_coe, d_lo]
                  rw [div_le_iff₀ (by positivity : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n)]
                  have hf0 : (r : ℝ≥0) ≤ (2 : ℝ≥0) ^ n * s := Nat.floor_le (by positivity)
                  rwa [mul_comm] at hf0
                · simp only [Set.mem_ofPred_eq, hτω, WithTop.coe_lt_coe]
                  exact (dyadicUpperNN_spec n s).1
              have hd : dyadicLowerNN n (s : WithTop ℝ≥0) = d_lo r := by
                have := hS_lo r ω hr_mem; rwa [hτω] at this
              refine ⟨r, hr_mem, ?_⟩
              dsimp only [Xn] at hmem; rw [hτω] at hmem
              rw [← hd]; exact hmem
            · rintro ⟨r, hr_mem, hmem⟩
              have hd : dyadicLowerNN n (s : WithTop ℝ≥0) = d_lo r := by
                have := hS_lo r ω hr_mem; rwa [hτω] at this
              dsimp only [Xn]; rw [hτω]
              rw [hd]; exact hmem
        rw [hpre]
        refine MeasurableSet.union (MeasurableSet.iUnion fun r ↦ ?_) ?_
        · have hd_le : d_lo r ≤ d_hi r := by dsimp only [d_lo, d_hi]; gcongr; exact Nat.le_succ r
          have h_base : MeasurableSet[ℱ (d_hi r)] (S r ∩ X (d_lo r) ⁻¹' E) :=
            (hS_d r).inter (ℱ.mono hd_le _ (hX_sm_F (d_lo r) hE))
          refine ⟨le_iSup (fun u ↦ ℱ u) (d_hi r) _ h_base, fun q ↦ ?_⟩
          by_cases hq_hi : d_hi r ≤ q
          · have hsub : S r ∩ {ω | τ ω ≤ (q : WithTop ℝ≥0)} = S r :=
              Set.inter_eq_self_of_subset_left fun ω hω ↦
                hω.2.le.trans (WithTop.coe_le_coe.mpr hq_hi)
            rw [Set.inter_assoc, Set.inter_comm (X (d_lo r) ⁻¹' E), ← Set.inter_assoc, hsub]
            exact ℱ.mono hq_hi _ h_base
          · by_cases hq_lo : q < d_lo r
            · have hemp : S r ∩ {ω | τ ω ≤ (q : WithTop ℝ≥0)} = ∅ := by
                ext ω; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
                rintro ⟨h1, h2⟩
                exact not_lt_of_ge (h1.1.2.trans h2) (WithTop.coe_lt_coe.mpr hq_lo)
              rw [Set.inter_assoc, Set.inter_comm (X (d_lo r) ⁻¹' E), ← Set.inter_assoc, hemp,
                Set.empty_inter]
              exact @MeasurableSet.empty _ (ℱ q)
            · have hle_lo : d_lo r ≤ q := le_of_not_gt hq_lo
              have hlt_hi : q < d_hi r := lt_of_not_ge hq_hi
              have hsub : S r ∩ {ω | τ ω ≤ (q : WithTop ℝ≥0)} =
                  {ω | (d_lo r : WithTop ℝ≥0) ≤ τ ω} ∩ {ω | τ ω ≤ (q : WithTop ℝ≥0)} := by
                ext ω; simp only [S, Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_ofPred_eq]
                exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩,
                  fun ⟨h1, h3⟩ ↦ ⟨⟨h1, lt_of_le_of_lt h3 (WithTop.coe_lt_coe.mpr hlt_hi)⟩, h3⟩⟩
              have hge_m : MeasurableSet[ℱ q] {ω | (d_lo r : WithTop ℝ≥0) ≤ τ ω} := by
                have : {ω | (d_lo r : WithTop ℝ≥0) ≤ τ ω} =
                    {ω | τ ω < (d_lo r : WithTop ℝ≥0)}ᶜ := by
                  ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]; exact not_lt.symm
                rw [this]; exact (ℱ.mono hle_lo _ (hlt_eq (d_lo r))).compl
              rw [Set.inter_assoc, Set.inter_comm (X (d_lo r) ⁻¹' E), ← Set.inter_assoc, hsub]
              exact (hge_m.inter (hτ q)).inter (ℱ.mono hle_lo _ (hX_sm_F (d_lo r) hE))
        · refine ⟨htop_iSup.inter (le_iSup (fun u ↦ ℱ u) 0 _ (hX_sm_F 0 hE)), fun q ↦ ?_⟩
          have hemp : ({ω | τ ω = ⊤} ∩ X 0 ⁻¹' E) ∩ {ω | τ ω ≤ (q : WithTop ℝ≥0)} = ∅ := by
            ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false]
            rintro ⟨⟨htop, _⟩, hle⟩
            have : (⊤ : WithTop ℝ≥0) ≤ (q : WithTop ℝ≥0) := by rwa [← htop]
            exact not_le_of_gt (WithTop.coe_lt_top q) this
          rw [hemp]; exact @MeasurableSet.empty _ (ℱ q)
      exact hm_n.stronglyMeasurable
    let E_conv : Set (MultiWienerPath m) := {ω | CauchySeq (fun n ↦ Xn n ω)}
    have hE_conv_m : MeasurableSet[hτ.measurableSpace] E_conv := by
      have heq : E_conv = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ p : ℕ, ⋂ q : ℕ,
          {ω | N ≤ p → N ≤ q → dist (Xn p ω) (Xn q ω) < 1 / ((k : ℝ) + 1)} := by
        ext ω; simp only [E_conv, Set.mem_ofPred_eq, Metric.cauchySeq_iff, Set.mem_iInter,
          Set.mem_iUnion]
        refine ⟨fun h k ↦ ?_, fun h ε hε ↦ ?_⟩
        · obtain ⟨N, hN⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
          exact ⟨N, fun p q hp hq ↦ hN p hp q hq⟩
        · obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
          obtain ⟨N, hN⟩ := h k
          refine ⟨N, fun p hp q hq ↦ (hN p q hp hq).trans ?_⟩
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
          have h1 : 1 < ((k : ℝ) + 1) * ε := by
            have := (div_lt_iff₀ hε).mp hk; linarith
          linarith
      rw [heq]
      refine @MeasurableSet.iInter _ _ hτ.measurableSpace _ _ fun k ↦
        @MeasurableSet.iUnion _ _ hτ.measurableSpace _ _ fun N ↦
        @MeasurableSet.iInter _ _ hτ.measurableSpace _ _ fun p ↦
        @MeasurableSet.iInter _ _ hτ.measurableSpace _ _ fun q ↦ ?_
      by_cases hpq : N ≤ p ∧ N ≤ q
      · have : {ω | N ≤ p → N ≤ q → dist (Xn p ω) (Xn q ω) < 1 / ((k : ℝ) + 1)} =
            (fun ω ↦ dist (Xn p ω) (Xn q ω)) ⁻¹' Set.Iio (1 / ((k : ℝ) + 1)) := by
          ext ω; simp [hpq.1, hpq.2]
        rw [this]
        have hdm : Measurable[hτ.measurableSpace] (fun ω ↦ dist (Xn p ω) (Xn q ω)) :=
          continuous_dist.measurable.comp ((hXn_sm p).measurable.prodMk (hXn_sm q).measurable)
        exact hdm measurableSet_Iio
      · have : {ω | N ≤ p → N ≤ q → dist (Xn p ω) (Xn q ω) < 1 / ((k : ℝ) + 1)} = Set.univ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          intro hp hq; exact absurd ⟨hp, hq⟩ hpq
        rw [this]; exact @MeasurableSet.univ _ hτ.measurableSpace
    let Xτ₀ : MultiWienerPath m → MultiState d :=
      fun ω ↦ E_conv.indicator (fun ω ↦ limUnder atTop (fun n ↦ Xn n ω)) ω
    have hXτ₀_sm : StronglyMeasurable[hτ.measurableSpace] Xτ₀ :=
      stronglyMeasurable_of_tendsto (m := hτ.measurableSpace) atTop
        (fun n ↦ (hXn_sm n).indicator hE_conv_m) (tendsto_pi_nhds.mpr fun ω ↦ by
          by_cases hc : ω ∈ E_conv
          · obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
            simp only [Xτ₀, Set.indicator_of_mem hc, hy.limUnder_eq]
            exact hy
          · simp only [Xτ₀, Set.indicator_of_notMem hc]
            exact tendsto_const_nhds)
    have hXτ₀_ae : Xτ =ᵐ[μ] Xτ₀ := by
      filter_upwards [hfinite, hX.continuous] with ω hω hcont
      cases hτω : τ ω with
      | top => exact absurd hτω hω
      | coe s =>
        have ht : Tendsto (fun n ↦ Xn n ω) atTop (𝓝 (Xτ ω)) := by
          have hlim := (hcont.tendsto s).comp (dyadicLowerNN_tendsto s)
          dsimp only [Function.comp_def] at hlim
          have hval : (s : WithTop ℝ≥0).untopD 0 = s := rfl
          simpa only [Xn, Xτ, hτω, hval] using hlim
        have hc : ω ∈ E_conv := ht.cauchySeq
        simp only [Xτ₀, Set.indicator_of_mem hc, ht.limUnder_eq]
    exact ⟨Xτ₀, hXτ₀_sm, hXτ₀_ae⟩
  have hXτ_m : AEMeasurable Xτ μ :=
    (hXτ_sm.mono hτ.measurableSpace_le).aemeasurable
  have hXτt_m : AEMeasurable Xτt μ := by
    let Xnt : ℕ → MultiWienerPath m → MultiState d := fun n ω ↦ X (dyadicUpperNN n (τ ω) + t) ω
    have hXnt_sm : ∀ n, Measurable (Xnt n) := fun n ↦ by
      let d_hi : ℕ → ℝ≥0 := fun r ↦ ((r + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n
      let d_lo : ℕ → ℝ≥0 := fun r ↦ (r : ℝ≥0) / (2 : ℝ≥0) ^ n
      let S : ℕ → Set (MultiWienerPath m) := fun r ↦
        Set.univ ∩ {ω | (d_lo r : WithTop ℝ≥0) ≤ τ ω} ∩ {ω | τ ω < (d_hi r : WithTop ℝ≥0)}
      obtain ⟨hS_d, _, _, hS_eq, _⟩ := h_dyad_part Set.univ MeasurableSet.univ n
      have htop_m : MeasurableSet {ω | τ ω = ⊤} :=
        (hτ.measurable.mono hτ.measurableSpace_le le_rfl) (measurableSet_singleton ⊤)
      intro E hE
      have hpre : Xnt n ⁻¹' E =
          (⋃ r : ℕ, S r ∩ X (d_hi r + t) ⁻¹' E) ∪ ({ω | τ ω = ⊤} ∩ X t ⁻¹' E) := by
        ext ω
        cases hτω : τ ω with
        | top =>
          simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
            Set.mem_ofPred_eq, hτω, true_and, Xnt, dyadicUpperNN, zero_add]
          refine ⟨fun h ↦ Or.inr h, fun h ↦ ?_⟩
          rcases h with ⟨r, hr, _⟩ | h
          · have hlt : τ ω < (d_hi r : WithTop ℝ≥0) := hr.2
            rw [hτω] at hlt; exact absurd hlt not_top_lt
          · exact h
        | coe s =>
          simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
            Set.mem_ofPred_eq, hτω, WithTop.coe_ne_top, false_and, or_false]
          constructor
          · intro hmem
            let r := Nat.floor ((2 : ℝ≥0) ^ n * s)
            have hr_mem : ω ∈ S r := by
              refine ⟨⟨trivial, ?_⟩, ?_⟩
              · simp only [Set.mem_ofPred_eq, hτω, WithTop.coe_le_coe, d_lo]
                rw [div_le_iff₀ (by positivity : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n)]
                have hf0 : (r : ℝ≥0) ≤ (2 : ℝ≥0) ^ n * s := Nat.floor_le (by positivity)
                rwa [mul_comm] at hf0
              · simp only [Set.mem_ofPred_eq, hτω, WithTop.coe_lt_coe]
                exact (dyadicUpperNN_spec n s).1
            have hd : dyadicUpperNN n (s : WithTop ℝ≥0) = d_hi r := by
              have := hS_eq r ω hr_mem; rwa [hτω] at this
            refine ⟨r, hr_mem, ?_⟩
            dsimp only [Xnt] at hmem; rw [hτω] at hmem
            rw [← hd]; exact hmem
          · rintro ⟨r, hr_mem, hmem⟩
            have hd : dyadicUpperNN n (s : WithTop ℝ≥0) = d_hi r := by
              have := hS_eq r ω hr_mem; rwa [hτω] at this
            dsimp only [Xnt]; rw [hτω]
            rw [hd]; exact hmem
      rw [hpre]
      exact (MeasurableSet.iUnion fun r ↦
        (ℱ.le (d_hi r) _ (hS_d r)).inter (hX_meas (d_hi r + t) hE)).union
        (htop_m.inter (hX_meas t hE))
    refine (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ (hXnt_sm n).stronglyMeasurable.aestronglyMeasurable) ?_).aemeasurable
    filter_upwards [hfinite, hX.continuous] with ω hω hcont
    cases hτω : τ ω with
    | top => exact absurd hτω hω
    | coe s =>
      have ht := (hcont.tendsto (s + t)).comp ((dyadicUpperNN_tendsto s).add tendsto_const_nhds)
      dsimp only [Function.comp_def] at ht
      simpa only [Xnt, Xτt, hτω, WithTop.untopD_coe] using ht
  -- Step 2: Set-integral identity for every bounded Lipschitz `g` via dyadic approximation.
  have h_eq_lip : ∀ (A : Set (MultiWienerPath m)), MeasurableSet[hτ.measurableSpace] A →
      ∀ {Lg : ℝ≥0} {g : MultiState d → ℝ}, LipschitzWith Lg g →
      ∀ {Mg : ℝ}, (∀ y, |g y| ≤ Mg) →
      ∫ ω in A, g (Xτt ω) ∂μ = ∫ ω in A, P g (Xτ ω) ∂μ := by
    intro A hA Lg g hg Mg hMg
    have hPg_lip := multiSDESemigroup_lipschitz b σ hb hσ t hg
    have h_lhs_m : ∀ n, Measurable (fun ω ↦ g (X (dyadicUpperNN n (τ ω) + t) ω)) := fun n ↦
      h_meas_dyad_up n (fun q ω ↦ g (X (q + t) ω)) fun q ↦ hg.continuous.measurable.comp (hX_meas _)
    have h_rhs_m : ∀ n, Measurable (fun ω ↦ P g (X (dyadicUpperNN n (τ ω)) ω)) := fun n ↦
      h_meas_dyad_up n (fun q ω ↦ P g (X q ω))
        fun q ↦ hPg_lip.continuous.measurable.comp (hX_meas _)
    have h_eq_n : ∀ n : ℕ,
        ∫ ω in A, g (X (dyadicUpperNN n (τ ω) + t) ω) ∂μ =
          ∫ ω in A, P g (X (dyadicUpperNN n (τ ω)) ω) ∂μ := by
      intro n
      let d_hi : ℕ → ℝ≥0 := fun r ↦ ((r + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n
      let S : ℕ → Set (MultiWienerPath m) := fun r ↦
        A ∩ {ω | ((r : ℝ≥0) / (2 : ℝ≥0) ^ n : WithTop ℝ≥0) ≤ τ ω} ∩
          {ω | τ ω < (d_hi r : WithTop ℝ≥0)}
      obtain ⟨hS_d, hS_disj, h_ae_eq, hS_eq, _⟩ := h_dyad_part A hA n
      have hS_m : ∀ r, MeasurableSet (S r) := fun r ↦ ℱ.le (d_hi r) _ (hS_d r)
      have h_lhs_int : Integrable (fun ω ↦ g (X (dyadicUpperNN n (τ ω) + t) ω)) μ :=
        Integrable.of_bound (h_lhs_m n).aestronglyMeasurable Mg
          (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hMg _)
      have h_rhs_int : Integrable (fun ω ↦ P g (X (dyadicUpperNN n (τ ω)) ω)) μ :=
        Integrable.of_bound (h_rhs_m n).aestronglyMeasurable Mg (ae_of_all _ fun ω ↦ by
          have h := norm_integral_le_of_norm_le_const (μ := μ) (C := Mg)
            (f := fun w ↦ g (multiAutoSol b σ hb hσ (X (dyadicUpperNN n (τ ω)) ω) t w))
            (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact hMg _)
          simpa [P, multiSDESemigroup, measureReal_def, measure_univ] using h)
      calc ∫ ω in A, g (X (dyadicUpperNN n (τ ω) + t) ω) ∂μ
          = ∫ ω in ⋃ r, S r, g (X (dyadicUpperNN n (τ ω) + t) ω) ∂μ :=
              setIntegral_congr_set h_ae_eq
        _ = ∑' r, ∫ ω in S r, g (X (dyadicUpperNN n (τ ω) + t) ω) ∂μ :=
              integral_iUnion hS_m hS_disj h_lhs_int.integrableOn
        _ = ∑' r, ∫ ω in S r, g (X (d_hi r + t) ω) ∂μ :=
              tsum_congr fun r ↦ setIntegral_congr_fun (hS_m r) fun ω hω ↦ by
                rw [hS_eq r ω hω]
        _ = ∑' r, ∫ ω in S r, P g (X (d_hi r) ω) ∂μ :=
              tsum_congr fun r ↦ multi_sde_markov_det_lip b σ hb hσ hX hX0_mem
                (d_hi r) t (hS_d r) hg hMg
        _ = ∑' r, ∫ ω in S r, P g (X (dyadicUpperNN n (τ ω)) ω) ∂μ :=
              tsum_congr fun r ↦ setIntegral_congr_fun (hS_m r) fun ω hω ↦ by
                rw [hS_eq r ω hω]
        _ = ∫ ω in ⋃ r, S r, P g (X (dyadicUpperNN n (τ ω)) ω) ∂μ :=
              (integral_iUnion hS_m hS_disj h_rhs_int.integrableOn).symm
        _ = ∫ ω in A, P g (X (dyadicUpperNN n (τ ω)) ω) ∂μ :=
              (setIntegral_congr_set h_ae_eq).symm
    have ht_lhs : Tendsto (fun n ↦ ∫ ω in A, g (X (dyadicUpperNN n (τ ω) + t) ω) ∂μ)
        atTop (𝓝 (∫ ω in A, g (Xτt ω) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ Mg)
        (fun n ↦ (h_lhs_m n).aestronglyMeasurable) (integrable_const Mg)
        (fun n ↦ ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hMg _)
        (ae_restrict_of_ae ?_)
      filter_upwards [hfinite, hX.continuous] with ω hω hcont
      cases hτω : τ ω with
      | top => exact absurd hτω hω
      | coe s =>
        have ht := (hg.continuous.tendsto (X (s + t) ω)).comp
          ((hcont.tendsto (s + t)).comp ((dyadicUpperNN_tendsto s).add tendsto_const_nhds))
        dsimp only [Function.comp_def] at ht
        simpa only [Xτt, hτω, WithTop.untopD_coe] using ht
    have ht_rhs : Tendsto (fun n ↦ ∫ ω in A, P g (X (dyadicUpperNN n (τ ω)) ω) ∂μ)
        atTop (𝓝 (∫ ω in A, P g (Xτ ω) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ Mg)
        (fun n ↦ (h_rhs_m n).aestronglyMeasurable) (integrable_const Mg)
        (fun n ↦ ae_of_all _ fun ω ↦ by
          have h := norm_integral_le_of_norm_le_const (μ := μ) (C := Mg)
            (f := fun w ↦ g (multiAutoSol b σ hb hσ (X (dyadicUpperNN n (τ ω)) ω) t w))
            (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact hMg _)
          simpa [P, multiSDESemigroup, measureReal_def, measure_univ] using h)
        (ae_restrict_of_ae ?_)
      filter_upwards [hfinite, hX.continuous] with ω hω hcont
      cases hτω : τ ω with
      | top => exact absurd hτω hω
      | coe s =>
        have ht := (hPg_lip.continuous.tendsto (X s ω)).comp
          ((hcont.tendsto s).comp (dyadicUpperNN_tendsto s))
        dsimp only [Function.comp_def] at ht
        simpa only [Xτ, hτω, WithTop.untopD_coe, P] using ht
    exact tendsto_nhds_unique ht_lhs (ht_rhs.congr fun n ↦ (h_eq_n n).symm)
  -- Step 3: Deduce measure equality `(μ.restrict A).map Xτt = ((μ.restrict A).map Xτ).bind K`.
  have hK_eval : ∀ (x : MultiState d) (g : MultiState d → ℝ), StronglyMeasurable g →
      ∫ y, g y ∂K x = P g x := fun x g hg ↦ by
    obtain ⟨bx, _, hsx⟩ := (multiAutoSol_spec b σ hb hσ x).horizon_solution t
    exact integral_map (isMultiSDESolution_eval_memLp (memLp_const x) hsx le_rfl).aemeasurable
      hg.aestronglyMeasurable
  have h_meas_eq : ∀ (A : Set (MultiWienerPath m)), MeasurableSet[hτ.measurableSpace] A →
      (μ.restrict A).map Xτt = ((μ.restrict A).map Xτ).bind K := by
    intro A hA
    have hXτ_r : AEMeasurable Xτ (μ.restrict A) := hXτ_m.restrict
    have hXτt_r : AEMeasurable Xτt (μ.restrict A) := hXτt_m.restrict
    have h_univ_l : ((μ.restrict A).map Xτt) Set.univ = μ A := by
      rw [Measure.map_apply_of_aemeasurable hXτt_r MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply_univ]
    have h_univ_r : (((μ.restrict A).map Xτ).bind K) Set.univ = μ A := by
      rw [Measure.bind_apply MeasurableSet.univ K.measurable.aemeasurable]
      simp_rw [measure_univ, lintegral_one]
      rw [Measure.map_apply_of_aemeasurable hXτ_r MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply_univ]
    have h_open : ∀ U : Set (MultiState d), IsOpen U →
        ((μ.restrict A).map Xτt) U = (((μ.restrict A).map Xτ).bind K) U := fun U hU ↦ by
      let φ := openIndicatorApprox U
      obtain ⟨hφ_lip, hφ_nn, hφ_le1, hφ_mono, hφ_sup⟩ := openIndicatorApprox_spec hU
      have h_lin : ∀ ν : Measure (MultiState d),
          ν U = ⨆ n : ℕ, ∫⁻ y, ENNReal.ofReal (φ n y) ∂ν := fun ν ↦ by
        calc ν U = ∫⁻ y, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂ν := by
                rw [lintegral_indicator hU.measurableSet, lintegral_one,
                  Measure.restrict_apply_univ]
          _ = ∫⁻ y, (⨆ n : ℕ, ENNReal.ofReal (φ n y)) ∂ν := by simp_rw [← hφ_sup]; rfl
          _ = ⨆ n : ℕ, ∫⁻ y, ENNReal.ofReal (φ n y) ∂ν :=
                lintegral_iSup (fun n ↦
                  ENNReal.measurable_ofReal.comp (hφ_lip n).continuous.measurable) hφ_mono
      rw [h_lin, h_lin]
      refine iSup_congr fun n ↦ ?_
      have hφm : Measurable (fun y ↦ ENNReal.ofReal (φ n y)) :=
        ENNReal.measurable_ofReal.comp (hφ_lip n).continuous.measurable
      have hPφ_lip := multiSDESemigroup_lipschitz b σ hb hσ t (hφ_lip n)
      have h_lhs : ∫⁻ y, ENNReal.ofReal (φ n y) ∂((μ.restrict A).map Xτt) =
          ENNReal.ofReal (∫ ω in A, φ n (Xτt ω) ∂μ) := by
        rw [lintegral_map' hφm.aemeasurable hXτt_r]
        have hi : Integrable (fun ω ↦ φ n (Xτt ω)) (μ.restrict A) :=
          Integrable.of_bound
            ((hφ_lip n).continuous.comp_aestronglyMeasurable hXτt_r.aestronglyMeasurable) 1
            (ae_of_all _ fun ω ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn n _)]; exact hφ_le1 n _)
        exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω ↦ hφ_nn n _)).symm
      have h_rhs : ∫⁻ y, ENNReal.ofReal (φ n y) ∂(((μ.restrict A).map Xτ).bind K) =
          ENNReal.ofReal (∫ ω in A, P (φ n) (Xτ ω) ∂μ) := by
        rw [Measure.lintegral_bind K.measurable.aemeasurable hφm.aemeasurable,
          lintegral_map' (hφm.lintegral_kernel).aemeasurable hXτ_r]
        have hK_eq : ∀ ω, ∫⁻ y, ENNReal.ofReal (φ n y) ∂K (Xτ ω) =
            ENNReal.ofReal (P (φ n) (Xτ ω)) := fun ω ↦ by
          have hi : Integrable (fun y ↦ φ n y) (K (Xτ ω)) :=
            Integrable.of_bound (hφ_lip n).continuous.aestronglyMeasurable 1
              (ae_of_all _ fun y ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn n _)]; exact hφ_le1 n _)
          rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y ↦ hφ_nn n _),
            hK_eval (Xτ ω) (φ n) (hφ_lip n).continuous.stronglyMeasurable]
        simp_rw [hK_eq]
        have hi : Integrable (fun ω ↦ P (φ n) (Xτ ω)) (μ.restrict A) :=
          Integrable.of_bound
            (hPφ_lip.continuous.comp_aestronglyMeasurable hXτ_r.aestronglyMeasurable) 1
            (ae_of_all _ fun ω ↦ by
              have h := norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
                (f := fun w ↦ φ n (multiAutoSol b σ hb hσ (Xτ ω) t w))
                (ae_of_all _ fun w ↦ by
                  rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn n _)]; exact hφ_le1 n _)
              simpa [P, multiSDESemigroup, measureReal_def, measure_univ] using h)
        have hP_nn : ∀ ω, 0 ≤ P (φ n) (Xτ ω) := fun ω ↦
          integral_nonneg fun w ↦ hφ_nn n _
        exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hP_nn)).symm
      rw [h_lhs, h_rhs, h_eq_lip A hA (hφ_lip n) (Mg := 1) (fun y ↦ by
        rw [abs_of_nonneg (hφ_nn n y)]; exact hφ_le1 n y)]
    ext E hE
    refine MeasurableSpace.induction_on_inter
      (C := fun B _ ↦ ((μ.restrict A).map Xτt) B = (((μ.restrict A).map Xτ).bind K) B)
      (h_eq := BorelSpace.measurable_eq) (h_inter := isPiSystem_isOpen)
      (empty := by simp)
      (basic := h_open)
      (compl := fun B hB hBeq ↦ by
        have hfin_l : ((μ.restrict A).map Xτt) B ≠ ⊤ :=
          ne_top_of_le_ne_top (by rw [h_univ_l]; exact measure_ne_top μ A)
            (measure_mono (Set.subset_univ B))
        have hfin_r : (((μ.restrict A).map Xτ).bind K) B ≠ ⊤ :=
          ne_top_of_le_ne_top (by rw [h_univ_r]; exact measure_ne_top μ A)
            (measure_mono (Set.subset_univ B))
        rw [measure_compl hB hfin_l, measure_compl hB hfin_r, h_univ_l, h_univ_r, hBeq])
      (iUnion := fun g hgd hgm ihg ↦ by
        rw [measure_iUnion hgd hgm, measure_iUnion hgd hgm]
        exact tsum_congr ihg) E hE
  -- Step 4: Conclude conditional expectation identity for general `L¹`-integrable `f`.
  let fpos : MultiState d → ℝ := fun y ↦ max (f y) 0
  let fneg : MultiState d → ℝ := fun y ↦ max (-f y) 0
  have hfpos_sm : StronglyMeasurable fpos := hf.sup stronglyMeasurable_const
  have hfneg_sm : StronglyMeasurable fneg := hf.neg.sup stronglyMeasurable_const
  have hfpos_nn : ∀ y, 0 ≤ fpos y := fun y ↦ le_max_right _ _
  have hfneg_nn : ∀ y, 0 ≤ fneg y := fun y ↦ le_max_right _ _
  have h_split : ∀ y, f y = fpos y - fneg y := fun y ↦ by
    dsimp only [fpos, fneg]; rcases le_total 0 (f y) with h | h <;>
      [simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)];
       simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]]
  have h_lin_eq : ∀ (A : Set (MultiWienerPath m)), MeasurableSet[hτ.measurableSpace] A →
      ∀ (g : MultiState d → ℝ), StronglyMeasurable g → (∀ y, 0 ≤ g y) →
      ∫⁻ ω in A, ENNReal.ofReal (g (Xτt ω)) ∂μ =
        ∫⁻ ω in A, (∫⁻ y, ENNReal.ofReal (g y) ∂K (Xτ ω)) ∂μ := fun A hA g hg hgnn ↦ by
    have hgm : Measurable (fun y ↦ ENNReal.ofReal (g y)) :=
      ENNReal.measurable_ofReal.comp hg.measurable
    calc ∫⁻ ω in A, ENNReal.ofReal (g (Xτt ω)) ∂μ
        = ∫⁻ y, ENNReal.ofReal (g y) ∂((μ.restrict A).map Xτt) :=
            (lintegral_map' hgm.aemeasurable hXτt_m.restrict).symm
      _ = ∫⁻ y, ENNReal.ofReal (g y) ∂(((μ.restrict A).map Xτ).bind K) := by
            rw [h_meas_eq A hA]
      _ = ∫⁻ x, (∫⁻ y, ENNReal.ofReal (g y) ∂K x) ∂((μ.restrict A).map Xτ) :=
            Measure.lintegral_bind K.measurable.aemeasurable hgm.aemeasurable
      _ = ∫⁻ ω in A, (∫⁻ y, ENNReal.ofReal (g y) ∂K (Xτ ω)) ∂μ :=
            lintegral_map' hgm.lintegral_kernel.aemeasurable hXτ_m.restrict
  have hfpos_int : Integrable (fun ω ↦ fpos (Xτt ω)) μ := hf_int.sup (integrable_zero _ _ _)
  have hfneg_int : Integrable (fun ω ↦ fneg (Xτt ω)) μ := hf_int.neg.sup (integrable_zero _ _ _)
  have h_lin_pos_fin : ∫⁻ ω, (∫⁻ y, ENNReal.ofReal (fpos y) ∂K (Xτ ω)) ∂μ ≠ ⊤ := by
    have h := h_lin_eq Set.univ MeasurableSet.univ fpos hfpos_sm hfpos_nn
    rw [Measure.restrict_univ] at h
    rw [← h, ← ofReal_integral_eq_lintegral_ofReal hfpos_int (ae_of_all _ fun ω ↦ hfpos_nn _)]
    exact ENNReal.ofReal_ne_top
  have h_lin_neg_fin : ∫⁻ ω, (∫⁻ y, ENNReal.ofReal (fneg y) ∂K (Xτ ω)) ∂μ ≠ ⊤ := by
    have h := h_lin_eq Set.univ MeasurableSet.univ fneg hfneg_sm hfneg_nn
    rw [Measure.restrict_univ] at h
    rw [← h, ← ofReal_integral_eq_lintegral_ofReal hfneg_int (ae_of_all _ fun ω ↦ hfneg_nn _)]
    exact ENNReal.ofReal_ne_top
  have h_pos_ae_fin : ∀ᵐ ω ∂μ, ∫⁻ y, ENNReal.ofReal (fpos y) ∂K (Xτ ω) < ⊤ :=
    ae_lt_top' ((ENNReal.measurable_ofReal.comp hfpos_sm.measurable).lintegral_kernel.aemeasurable
      |>.comp_aemeasurable hXτ_m) h_lin_pos_fin
  have h_neg_ae_fin : ∀ᵐ ω ∂μ, ∫⁻ y, ENNReal.ofReal (fneg y) ∂K (Xτ ω) < ⊤ :=
    ae_lt_top' ((ENNReal.measurable_ofReal.comp hfneg_sm.measurable).lintegral_kernel.aemeasurable
      |>.comp_aemeasurable hXτ_m) h_lin_neg_fin
  have h_Ppos_eq : ∀ᵐ ω ∂μ,
      ENNReal.ofReal (P fpos (Xτ ω)) = ∫⁻ y, ENNReal.ofReal (fpos y) ∂K (Xτ ω) := by
    filter_upwards [h_pos_ae_fin] with ω hω
    have hi : Integrable fpos (K (Xτ ω)) := by
      refine ⟨hfpos_sm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hfpos_nn)]; exact hω
    rw [← hK_eval (Xτ ω) fpos hfpos_sm]
    exact ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hfpos_nn)
  have h_Pneg_eq : ∀ᵐ ω ∂μ,
      ENNReal.ofReal (P fneg (Xτ ω)) = ∫⁻ y, ENNReal.ofReal (fneg y) ∂K (Xτ ω) := by
    filter_upwards [h_neg_ae_fin] with ω hω
    have hi : Integrable fneg (K (Xτ ω)) := by
      refine ⟨hfneg_sm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hfneg_nn)]; exact hω
    rw [← hK_eval (Xτ ω) fneg hfneg_sm]
    exact ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hfneg_nn)
  have h_Pf_split : ∀ᵐ ω ∂μ, P f (Xτ ω) = P fpos (Xτ ω) - P fneg (Xτ ω) := by
    filter_upwards [h_pos_ae_fin, h_neg_ae_fin] with ω hp hn
    have hip : Integrable fpos (K (Xτ ω)) :=
      ⟨hfpos_sm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hfpos_nn)).mpr hp⟩
    have hin : Integrable fneg (K (Xτ ω)) :=
      ⟨hfneg_sm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hfneg_nn)).mpr hn⟩
    rw [← hK_eval (Xτ ω) f hf, ← hK_eval (Xτ ω) fpos hfpos_sm, ← hK_eval (Xτ ω) fneg hfneg_sm,
      ← integral_sub hip hin]
    exact integral_congr_ae (ae_of_all _ h_split)
  have hPf_sm : StronglyMeasurable (P f) := by
    have : P f = fun x ↦ ∫ y, f y ∂K x := funext fun x ↦ (hK_eval x f hf).symm
    rw [this]; exact hf.integral_kernel
  have hPpos_sm : StronglyMeasurable (P fpos) := by
    have : P fpos = fun x ↦ ∫ y, fpos y ∂K x := funext fun x ↦ (hK_eval x fpos hfpos_sm).symm
    rw [this]; exact hfpos_sm.integral_kernel
  have hPneg_sm : StronglyMeasurable (P fneg) := by
    have : P fneg = fun x ↦ ∫ y, fneg y ∂K x := funext fun x ↦ (hK_eval x fneg hfneg_sm).symm
    rw [this]; exact hfneg_sm.integral_kernel
  have h_Ppos_int : Integrable (fun ω ↦ P fpos (Xτ ω)) μ := by
    have hnn : ∀ ω, 0 ≤ P fpos (Xτ ω) := fun ω ↦ by
      rw [← hK_eval (Xτ ω) fpos hfpos_sm]; exact integral_nonneg hfpos_nn
    refine ⟨(hPpos_sm.measurable.comp_aemeasurable hXτ_m).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn), lintegral_congr_ae h_Ppos_eq]
    exact lt_top_iff_ne_top.mpr h_lin_pos_fin
  have h_Pneg_int : Integrable (fun ω ↦ P fneg (Xτ ω)) μ := by
    have hnn : ∀ ω, 0 ≤ P fneg (Xτ ω) := fun ω ↦ by
      rw [← hK_eval (Xτ ω) fneg hfneg_sm]; exact integral_nonneg hfneg_nn
    refine ⟨(hPneg_sm.measurable.comp_aemeasurable hXτ_m).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn), lintegral_congr_ae h_Pneg_eq]
    exact lt_top_iff_ne_top.mpr h_lin_neg_fin
  have h_rhs_int : Integrable (fun ω ↦ P f (Xτ ω)) μ :=
    (h_Ppos_int.sub h_Pneg_int).congr (h_Pf_split.mono fun _ h ↦ h.symm)
  have h_rhs_sm : AEStronglyMeasurable[hτ.measurableSpace] (fun ω ↦ P f (Xτ ω)) μ :=
    ⟨fun ω ↦ P f (hXτ_sm.mk Xτ ω),
      hPf_sm.comp_measurable hXτ_sm.stronglyMeasurable_mk.measurable,
      hXτ_sm.ae_eq_mk.mono fun ω hω ↦ congrArg (P f) hω⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le hf_int
    (fun A _ _ ↦ h_rhs_int.integrableOn) (fun A hA _ ↦ ?_) h_rhs_sm).symm
  have h_eq_nn : ∀ (g : MultiState d → ℝ), StronglyMeasurable g → (∀ y, 0 ≤ g y) →
      Integrable (fun ω ↦ g (Xτt ω)) μ → Integrable (fun ω ↦ P g (Xτ ω)) μ →
      (∀ᵐ ω ∂μ, ENNReal.ofReal (P g (Xτ ω)) = ∫⁻ y, ENNReal.ofReal (g y) ∂K (Xτ ω)) →
      ∫ ω in A, P g (Xτ ω) ∂μ = ∫ ω in A, g (Xτt ω) ∂μ := fun g hg hgnn hi_l hi_r hPg ↦ by
    have hPnn : ∀ ω, 0 ≤ P g (Xτ ω) := fun ω ↦ by
      rw [← hK_eval (Xτ ω) g hg]; exact integral_nonneg hgnn
    have hof : ENNReal.ofReal (∫ ω in A, P g (Xτ ω) ∂μ) =
        ENNReal.ofReal (∫ ω in A, g (Xτt ω) ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi_r.integrableOn (ae_of_all _ hPnn),
        ofReal_integral_eq_lintegral_ofReal hi_l.integrableOn (ae_of_all _ fun ω ↦ hgnn _),
        lintegral_congr_ae (ae_restrict_of_ae hPg), h_lin_eq A hA g hg hgnn]
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg hPnn) (integral_nonneg fun ω ↦ hgnn _)).mp hof
  calc ∫ ω in A, P f (Xτ ω) ∂μ
      = ∫ ω in A, (P fpos (Xτ ω) - P fneg (Xτ ω)) ∂μ :=
          integral_congr_ae (ae_restrict_of_ae h_Pf_split)
    _ = ∫ ω in A, P fpos (Xτ ω) ∂μ - ∫ ω in A, P fneg (Xτ ω) ∂μ :=
          integral_sub h_Ppos_int.integrableOn h_Pneg_int.integrableOn
    _ = ∫ ω in A, fpos (Xτt ω) ∂μ - ∫ ω in A, fneg (Xτt ω) ∂μ := by
          rw [h_eq_nn fpos hfpos_sm hfpos_nn hfpos_int h_Ppos_int h_Ppos_eq,
            h_eq_nn fneg hfneg_sm hfneg_nn hfneg_int h_Pneg_int h_Pneg_eq]
    _ = ∫ ω in A, (fpos (Xτt ω) - fneg (Xτt ω)) ∂μ :=
          (integral_sub hfpos_int.integrableOn hfneg_int.integrableOn).symm
    _ = ∫ ω in A, f (Xτt ω) ∂μ :=
          integral_congr_ae (ae_of_all _ fun ω ↦ (h_split _).symm)

end MultiSDEStrongMarkov

end OptimizationDynamics.Probability.Multidim
