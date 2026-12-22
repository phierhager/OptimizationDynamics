/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.One
import OptimizationDynamics.Game.Transport.Compact
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Game.Transport.Finite
import OptimizationDynamics.Game.Transport.Duality

/-!
# General Kantorovich–Rubinstein Strong Duality and Quantization (`23.04`)

This module lifts the finite Kantorovich theorem (`FINITE_KANTOROVICH` in
`OptimizationDynamics.Game.Transport.Duality`) to general second-countable Borel metric spaces via
measurable finite-ball quantization, explicit block-product plan lifting (without gluing or
`StandardBorelSpace`), Tychonoff diagonal subsequence extraction, and dominated convergence.

* `quantIdx`, `quantPts`, `liftFiniteCoupling`: reusable quantization and finite-coupling lifting
  primitives (also used by `PolishKantorovich.lean` for general bounded/l.s.c. Kantorovich duality).
* `exists_optimal_lipschitz_potential_edist`, `exists_optimal_lipschitz_potential`, and
  `kantorovichRubinstein_strong_duality`: general Kantorovich–Rubinstein strong duality with an
  attained `1`-Lipschitz dual potential `φ*` (`φ* o = 0`) on any second-countable Borel metric space
  (`[villani2009]`, Remark 6.5 / Theorem 5.10).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Finset
open scoped ENNReal NNReal BoundedContinuousFunction

namespace OptimizationDynamics

section Quantization

variable {X : Type*} [MetricSpace X]

/-- Recursive finite-ball first-hit index sending points outside `⋃ i < N, ball (s i) r` to `0`
and points inside some ball to a nonzero index `j.succ`. -/
def quantIdx (s : ℕ → X) (r : ℝ) : (N : ℕ) → X → Fin (N + 1)
  | 0, _ => 0
  | N + 1, x =>
    haveI := Classical.propDecidable (x ∈ Metric.ball (s N) r)
    if x ∈ Metric.ball (s N) r then Fin.last (N + 1) else (quantIdx s r N x).castSucc

/-- Finite codebook `[o, s 0, ..., s (N - 1)]` paired with `quantIdx s r N`. -/
def quantPts (s : ℕ → X) (o : X) (N : ℕ) : Fin (N + 1) → X :=
  Fin.cons o (fun i : Fin N ↦ s i)

theorem dist_quantPts_lt_of_ne_zero (s : ℕ → X) (o : X) {r : ℝ} {N : ℕ} {x : X}
    (h : quantIdx s r N x ≠ 0) : dist x (quantPts s o N (quantIdx s r N x)) < r := by
  induction N with
  | zero => exact absurd (Fin.eq_zero _) h
  | succ N ih =>
    dsimp [quantIdx] at h ⊢
    by_cases hx : x ∈ Metric.ball (s N) r
    · simp only [hx, ↓reduceIte, quantPts, Fin.cons_last]
      exact Metric.mem_ball.mp hx
    · simp only [hx, ↓reduceIte] at h ⊢
      have h' : quantIdx s r N x ≠ 0 := fun hz ↦ h (by simp [hz])
      have hind := ih h'
      cases hq : quantIdx s r N x using Fin.cases with
      | zero => exact absurd hq h'
      | succ j =>
        simpa [hq, quantPts] using hind

theorem quantPts_of_eq_zero (s : ℕ → X) (o : X) {r : ℝ} {N : ℕ} {x : X}
    (h : quantIdx s r N x = 0) : quantPts s o N (quantIdx s r N x) = o := by
  rw [h]; rfl

theorem quantIdx_ne_zero_of_lt {s : ℕ → X} {r : ℝ} {x : X} {k N : ℕ}
    (hk : x ∈ Metric.ball (s k) r) (hkN : k < N) : quantIdx s r N x ≠ 0 := by
  induction N with
  | zero => exact absurd hkN (Nat.not_lt_zero _)
  | succ N ih =>
    dsimp [quantIdx]
    by_cases hx : x ∈ Metric.ball (s N) r
    · simp only [hx, ↓reduceIte, Fin.ext_iff, Fin.val_last, Fin.val_zero]
      exact Nat.succ_ne_zero N
    · simp only [hx, ↓reduceIte]
      have hne : quantIdx s r N x ≠ 0 := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hkN with hlt | rfl
        · exact ih hlt
        · exact absurd hk hx
      exact fun hz ↦ hne (Fin.castSucc_injective _ hz)

theorem dist_quantPts_le_max (s : ℕ → X) (o : X) (r : ℝ) (N : ℕ) (x : X) :
    dist x (quantPts s o N (quantIdx s r N x)) ≤ max r (dist x o) := by
  by_cases h0 : quantIdx s r N x = 0
  · rw [quantPts_of_eq_zero s o h0]
    exact le_max_right _ _
  · exact (dist_quantPts_lt_of_ne_zero s o h0).le.trans (le_max_left _ _)

section MeasurableQuant

variable [MeasurableSpace X] [BorelSpace X]

private theorem measurable_apply_of_countable {I α β : Type*} [Countable I]
    [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace α] [MeasurableSpace β]
    {q : α → I} (hq : Measurable q) {f : I → α → β} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x ↦ f (q x) x) := by
  intro s hs
  have heq : (fun x ↦ f (q x) x) ⁻¹' s = ⋃ i : I, (q ⁻¹' {i} ∩ f i ⁻¹' s) := by
    ext x; simp
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦ (hq (measurableSet_singleton i)).inter (hf i hs)

theorem measurable_quantIdx (s : ℕ → X) (r : ℝ) (N : ℕ) : Measurable (quantIdx s r N) := by
  induction N with
  | zero => exact measurable_const
  | succ N ih =>
    dsimp [quantIdx]
    exact Measurable.ite measurableSet_ball measurable_const (measurable_from_top.comp ih)

theorem measurable_dist_quantPts (s : ℕ → X) (o : X) (r : ℝ) (N : ℕ) :
    Measurable (fun x : X ↦ dist x (quantPts s o N (quantIdx s r N x))) :=
  measurable_apply_of_countable (measurable_quantIdx s r N)
    (fun _ ↦ (continuous_id.dist continuous_const).measurable)

theorem eventually_integral_quantization_firstMoment {s : ℕ → X} (hs : DenseRange s) (o : X)
    {r : ℝ} (hr : 0 < r) (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : X ↦ dist x o) μ) :
    ∀ᶠ N in atTop, ∫ x, dist x (quantPts s o N (quantIdx s r N x)) ∂μ < 2 * r := by
  let g : ℕ → X → ℝ := fun N x ↦ max (dist x (quantPts s o N (quantIdx s r N x))) r
  have hg_meas (N : ℕ) : AEStronglyMeasurable (g N) μ :=
    ((measurable_dist_quantPts s o r N).max measurable_const).aestronglyMeasurable
  have hg_bound (N : ℕ) (x : X) : ‖g N x‖ ≤ max r (dist x o) := by
    rw [Real.norm_of_nonneg (le_trans hr.le (le_max_right _ _))]
    exact max_le (dist_quantPts_le_max s o r N x) (le_max_left _ _)
  have hbound_int : Integrable (fun x : X ↦ max r (dist x o)) μ :=
    (integrable_const r).sup hμ
  have hlim (x : X) : Tendsto (fun N ↦ g N x) atTop (𝓝 r) := by
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hs x r hr
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k + 1, fun N hN ↦ ?_⟩)
    have hne := quantIdx_ne_zero_of_lt (Metric.mem_ball.mpr hk) hN
    exact (max_eq_right (dist_quantPts_lt_of_ne_zero s o hne).le).symm
  have ht := tendsto_integral_of_dominated_convergence (fun x ↦ max r (dist x o))
    hg_meas hbound_int (fun N ↦ ae_of_all _ (hg_bound N)) (ae_of_all _ hlim)
  rw [integral_const, probReal_univ, one_smul] at ht
  refine (ht.eventually (eventually_lt_nhds (by linarith : r < 2 * r))).mono fun N hN ↦ ?_
  have hle : ∫ x, dist x (quantPts s o N (quantIdx s r N x)) ∂μ ≤ ∫ x, g N x ∂μ := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ dist_nonneg) ?_ (ae_of_all _ fun _ ↦
      le_max_left _ _)
    exact Integrable.mono' hbound_int (hg_meas N) (ae_of_all _ (hg_bound N))
  exact hle.trans_lt hN

theorem eventually_integral_quantization_boundedMin {s : ℕ → X} (hs : DenseRange s) (o : X)
    {r : ℝ} (hr : 0 < r) (μ : Measure X) [IsProbabilityMeasure μ] :
    ∀ᶠ N in atTop, ∫ x, min (dist x (quantPts s o N (quantIdx s r N x))) 1 ∂μ < 2 * r := by
  let g : ℕ → X → ℝ := fun N x ↦ max (min (dist x (quantPts s o N (quantIdx s r N x))) 1) r
  have hg_meas (N : ℕ) : AEStronglyMeasurable (g N) μ :=
    (((measurable_dist_quantPts s o r N).min measurable_const).max
      measurable_const).aestronglyMeasurable
  have hg_bound (N : ℕ) (x : X) : ‖g N x‖ ≤ max 1 r := by
    rw [Real.norm_of_nonneg (le_trans hr.le (le_max_right _ _))]
    exact max_le ((min_le_right _ _).trans (le_max_left _ _)) (le_max_right _ _)
  have hlim (x : X) : Tendsto (fun N ↦ g N x) atTop (𝓝 r) := by
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hs x r hr
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k + 1, fun N hN ↦ ?_⟩)
    have hne := quantIdx_ne_zero_of_lt (Metric.mem_ball.mpr hk) hN
    exact (max_eq_right ((min_le_left _ _).trans
      (dist_quantPts_lt_of_ne_zero s o hne).le)).symm
  have ht := tendsto_integral_of_dominated_convergence (fun _ ↦ max 1 r)
    hg_meas (integrable_const _) (fun N ↦ ae_of_all _ (hg_bound N)) (ae_of_all _ hlim)
  rw [integral_const, probReal_univ, one_smul] at ht
  refine (ht.eventually (eventually_lt_nhds (by linarith : r < 2 * r))).mono fun N hN ↦ ?_
  have hle : ∫ x, min (dist x (quantPts s o N (quantIdx s r N x))) 1 ∂μ ≤ ∫ x, g N x ∂μ := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ le_min dist_nonneg zero_le_one)
      ?_ (ae_of_all _ fun _ ↦ le_max_left _ _)
    exact Integrable.mono' (integrable_const (max 1 r)) (hg_meas N) (ae_of_all _ (hg_bound N))
  exact hle.trans_lt hN

end MeasurableQuant

end Quantization

section BlockCoupling

theorem integrable_comp_fintype {I α : Type*} [Finite I]
    [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {q : α → I} (hq : Measurable q) (f : I → ℝ) :
    Integrable (fun x ↦ f (q x)) μ := by
  let := Fintype.ofFinite I
  have hf_meas : Measurable f := fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet
  refine Integrable.of_bound (hf_meas.comp hq).aestronglyMeasurable (∑ i : I, |f i|)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun i : I ↦ |f i|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ (q x))

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Lift a finite optimal coupling `γ : I → J → ℝ` between measurable finite partitions `q : X → I`
and `q' : Y → J` to an exact measure coupling `Γ` of `(μ, ν)` without requiring gluing or
`StandardBorelSpace`. -/
def liftFiniteCoupling {I J : Type*} [Fintype I] [Fintype J]
    (μ : Measure X) (ν : Measure Y) (q : X → I) (q' : Y → J) (γ : I → J → ℝ) :
    Measure (X × Y) :=
  ∑ i : I, ∑ j : J,
    if μ.real (q ⁻¹' {i}) = 0 ∨ ν.real (q' ⁻¹' {j}) = 0 then 0
    else ENNReal.ofReal (γ i j / (μ.real (q ⁻¹' {i}) * ν.real (q' ⁻¹' {j}))) •
      ((μ.restrict (q ⁻¹' {i})).prod (ν.restrict (q' ⁻¹' {j})))

theorem sum_real_preimage_eq_one {I : Type*} [Fintype I]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    (μ : Measure X) [IsProbabilityMeasure μ] {q : X → I} (hq : Measurable q) :
    ∑ i : I, μ.real (q ⁻¹' {i}) = 1 := by
  have hq_meas (i : I) : MeasurableSet (q ⁻¹' {i}) := hq (measurableSet_singleton i)
  have hunion : (Set.univ : Set X) = ⋃ i ∈ (Finset.univ : Finset I), q ⁻¹' {i} := by
    ext x; simp
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset I) (fun i ↦ q ⁻¹' {i}) := by
    intro a _ b _ hab
    simp only [Function.onFun, Set.disjoint_left, Set.mem_preimage, Set.mem_singleton_iff]
    intro x hxa hxb
    exact hab (hxa.symm.trans hxb)
  have hm : ∑ i : I, μ (q ⁻¹' {i}) = 1 := by
    rw [← measure_biUnion_finset hdisj (fun i _ ↦ hq_meas i), ← hunion, measure_univ]
  have hreal : ∑ i : I, μ.real (q ⁻¹' {i}) = (∑ i : I, μ (q ⁻¹' {i})).toReal := by
    simp only [Measure.real_def]
    rw [ENNReal.toReal_sum (fun i _ ↦ measure_ne_top μ _)]
  rw [hreal, hm, ENNReal.toReal_one]

theorem integral_comp_singleton_measure {I : Type*} [Fintype I]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    (μ : Measure X) [IsProbabilityMeasure μ] {q : X → I} (hq : Measurable q) (f : I → ℝ) :
    ∫ x, f (q x) ∂μ = ∑ i : I, μ.real (q ⁻¹' {i}) * f i := by
  have hint : Integrable f (μ.map q) := Integrable.of_finite
  rw [← integral_map hq.aemeasurable hint.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Measure.real_def, Measure.map_apply hq (measurableSet_singleton i), smul_eq_mul]

theorem isCoupling_liftFiniteCoupling {I J : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace J] [MeasurableSingletonClass J]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q : X → I} {q' : Y → J} (hq : Measurable q) (hq' : Measurable q')
    {γ : I → J → ℝ}
    (hγ : OptimizationDynamics.Transport.IsCoupling
      (fun i ↦ μ.real (q ⁻¹' {i})) (fun j ↦ ν.real (q' ⁻¹' {j})) γ) :
    ProbabilityTheory.IsCoupling (liftFiniteCoupling μ ν q q' γ) μ ν := by
  classical
  have hpi_nonneg (i : I) : 0 ≤ μ.real (q ⁻¹' {i}) := measureReal_nonneg
  have hqj_nonneg (j : J) : 0 ≤ ν.real (q' ⁻¹' {j}) := measureReal_nonneg
  have hq_meas (i : I) : MeasurableSet (q ⁻¹' {i}) := hq (measurableSet_singleton i)
  have hq'_meas (j : J) : MeasurableSet (q' ⁻¹' {j}) := hq' (measurableSet_singleton j)
  constructor
  · ext E hE
    rw [Measure.map_apply measurable_fst hE]
    unfold liftFiniteCoupling
    simp only [Measure.coe_finsetSum, Finset.sum_apply]
    have hterm (i : I) (j : J) :
        (if μ.real (q ⁻¹' {i}) = 0 ∨ ν.real (q' ⁻¹' {j}) = 0 then (0 : Measure (X × Y))
         else ENNReal.ofReal (γ i j / (μ.real (q ⁻¹' {i}) * ν.real (q' ⁻¹' {j}))) •
           ((μ.restrict (q ⁻¹' {i})).prod (ν.restrict (q' ⁻¹' {j})))) (Prod.fst ⁻¹' E) =
        (if μ.real (q ⁻¹' {i}) = 0 then 0 else ENNReal.ofReal (γ i j / μ.real (q ⁻¹' {i}))) *
          μ.restrict (q ⁻¹' {i}) E := by
      by_cases hi : μ.real (q ⁻¹' {i}) = 0
      · simp only [hi, true_or, ↓reduceIte, Measure.coe_zero, Pi.zero_apply, zero_mul]
      · by_cases hj : ν.real (q' ⁻¹' {j}) = 0
        · have hγ0 : γ i j = 0 := hγ.eq_zero_of_right hj i
          simp [hi, hj, hγ0]
        · have hpre : Prod.fst ⁻¹' E = E ×ˢ (Set.univ : Set Y) := by ext z; simp
          simp only [hi, hj, or_self, ↓reduceIte, Measure.smul_apply, smul_eq_mul,
            hpre, Measure.prod_prod, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
            ← ofReal_measureReal (ne_of_lt (measure_lt_top ν (q' ⁻¹' {j})))]
          rw [mul_comm (μ.restrict (q ⁻¹' {i}) E), ← mul_assoc]
          congr 1
          rw [← ENNReal.ofReal_mul (div_nonneg (hγ.1 i j)
            (mul_nonneg (hpi_nonneg i) (hqj_nonneg j)))]
          congr 1
          field_simp [hi, hj]
    simp_rw [hterm, ← Finset.sum_mul]
    have hrow (i : I) :
        (∑ j : J, (if μ.real (q ⁻¹' {i}) = 0 then 0
          else ENNReal.ofReal (γ i j / μ.real (q ⁻¹' {i})))) * μ.restrict (q ⁻¹' {i}) E =
          μ.restrict (q ⁻¹' {i}) E := by
      by_cases hi : μ.real (q ⁻¹' {i}) = 0
      · simp only [hi, ↓reduceIte, Finset.sum_const_zero, zero_mul]
        have hμ0 : μ (q ⁻¹' {i}) = 0 :=
          (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hi
        rw [Measure.restrict_apply hE]
        exact (measure_mono_null Set.inter_subset_right hμ0).symm
      · simp only [hi, ↓reduceIte]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ div_nonneg (hγ.1 i j) (hpi_nonneg i)),
          ← Finset.sum_div, hγ.2.1 i, div_self hi, ENNReal.ofReal_one, one_mul]
    simp_rw [hrow, Measure.restrict_apply hE]
    have hunion : E = ⋃ i ∈ (Finset.univ : Finset I), (E ∩ q ⁻¹' {i}) := by
      ext x
      simp
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset I) (fun i ↦ E ∩ q ⁻¹' {i}) := by
      intro a _ b _ hab
      rw [Function.onFun, Set.disjoint_left]
      intro x hxa hxb
      exact hab (hxa.2.symm.trans hxb.2)
    conv_rhs => rw [hunion]
    rw [measure_biUnion_finset hdisj (fun i _ ↦ hE.inter (hq_meas i))]
  · ext F hF
    rw [Measure.map_apply measurable_snd hF]
    unfold liftFiniteCoupling
    simp only [Measure.coe_finsetSum, Finset.sum_apply]
    have hterm (i : I) (j : J) :
        (if μ.real (q ⁻¹' {i}) = 0 ∨ ν.real (q' ⁻¹' {j}) = 0 then (0 : Measure (X × Y))
         else ENNReal.ofReal (γ i j / (μ.real (q ⁻¹' {i}) * ν.real (q' ⁻¹' {j}))) •
           ((μ.restrict (q ⁻¹' {i})).prod (ν.restrict (q' ⁻¹' {j})))) (Prod.snd ⁻¹' F) =
        (if ν.real (q' ⁻¹' {j}) = 0 then 0 else ENNReal.ofReal (γ i j / ν.real (q' ⁻¹' {j}))) *
          ν.restrict (q' ⁻¹' {j}) F := by
      by_cases hj : ν.real (q' ⁻¹' {j}) = 0
      · simp only [hj, or_true, ↓reduceIte, Measure.coe_zero, Pi.zero_apply, zero_mul]
      · by_cases hi : μ.real (q ⁻¹' {i}) = 0
        · have hγ0 : γ i j = 0 := hγ.eq_zero_of_left hi j
          simp [hi, hj, hγ0]
        · have hpre : Prod.snd ⁻¹' F = (Set.univ : Set X) ×ˢ F := by ext z; simp
          simp only [hi, hj, or_self, ↓reduceIte, Measure.smul_apply, smul_eq_mul,
            hpre, Measure.prod_prod, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
            ← ofReal_measureReal (ne_of_lt (measure_lt_top μ (q ⁻¹' {i}))), ← mul_assoc]
          congr 1
          rw [← ENNReal.ofReal_mul (div_nonneg (hγ.1 i j)
            (mul_nonneg (hpi_nonneg i) (hqj_nonneg j)))]
          congr 1
          field_simp [hi, hj]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    have hcol (j : J) :
        (∑ i : I, (if ν.real (q' ⁻¹' {j}) = 0 then 0
          else ENNReal.ofReal (γ i j / ν.real (q' ⁻¹' {j})))) * ν.restrict (q' ⁻¹' {j}) F =
          ν.restrict (q' ⁻¹' {j}) F := by
      by_cases hj : ν.real (q' ⁻¹' {j}) = 0
      · simp only [hj, ↓reduceIte, Finset.sum_const_zero, zero_mul]
        have hν0 : ν (q' ⁻¹' {j}) = 0 :=
          (measureReal_eq_zero_iff (measure_ne_top ν _)).mp hj
        rw [Measure.restrict_apply hF]
        exact (measure_mono_null Set.inter_subset_right hν0).symm
      · simp only [hj, ↓reduceIte]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ div_nonneg (hγ.1 i j) (hqj_nonneg j)),
          ← Finset.sum_div, hγ.2.2 j, div_self hj, ENNReal.ofReal_one, one_mul]
    simp_rw [hcol, Measure.restrict_apply hF]
    have hunion : F = ⋃ j ∈ (Finset.univ : Finset J), (F ∩ q' ⁻¹' {j}) := by
      ext y
      simp
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset J) (fun j ↦ F ∩ q' ⁻¹' {j}) := by
      intro a _ b _ hab
      rw [Function.onFun, Set.disjoint_left]
      intro y hya hyb
      exact hab (hya.2.symm.trans hyb.2)
    conv_rhs => rw [hunion]
    rw [measure_biUnion_finset hdisj (fun j _ ↦ hF.inter (hq'_meas j))]

theorem integral_comp_liftFiniteCoupling {I J : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace J] [MeasurableSingletonClass J]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q : X → I} {q' : Y → J} (hq : Measurable q) (hq' : Measurable q')
    {γ : I → J → ℝ}
    (hγ : OptimizationDynamics.Transport.IsCoupling
      (fun i ↦ μ.real (q ⁻¹' {i})) (fun j ↦ ν.real (q' ⁻¹' {j})) γ)
    (f : I → J → ℝ) :
    ∫ z : X × Y, f (q z.1) (q' z.2) ∂(liftFiniteCoupling μ ν q q' γ) =
      ∑ i : I, ∑ j : J, γ i j * f i j := by
  classical
  have hpi_nonneg (i : I) : 0 ≤ μ.real (q ⁻¹' {i}) := measureReal_nonneg
  have hqj_nonneg (j : J) : 0 ≤ ν.real (q' ⁻¹' {j}) := measureReal_nonneg
  have hq_meas (i : I) : MeasurableSet (q ⁻¹' {i}) := hq (measurableSet_singleton i)
  have hq'_meas (j : J) : MeasurableSet (q' ⁻¹' {j}) := hq' (measurableSet_singleton j)
  have hΓ := isCoupling_liftFiniteCoupling μ ν hq hq' hγ
  let : IsProbabilityMeasure (liftFiniteCoupling μ ν q q' γ) := hΓ.isProbabilityMeasure
  have hm : Measurable (fun z : X × Y ↦ (q z.1, q' z.2)) :=
    (hq.comp measurable_fst).prodMk (hq'.comp measurable_snd)
  have hmap : (liftFiniteCoupling μ ν q q' γ).map (fun z : X × Y ↦ (q z.1, q' z.2)) =
      ∑ i : I, ∑ j : J, ENNReal.ofReal (γ i j) • Measure.dirac (i, j) := by
    ext S hS
    rw [Measure.map_apply hm hS]
    unfold liftFiniteCoupling
    simp only [Measure.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi : μ.real (q ⁻¹' {i}) = 0
    · have hγ0 : γ i j = 0 := hγ.eq_zero_of_left hi j
      simp [hi, hγ0]
    · by_cases hj : ν.real (q' ⁻¹' {j}) = 0
      · have hγ0 : γ i j = 0 := hγ.eq_zero_of_right hj i
        simp [hj, hγ0]
      · simp only [hi, hj, or_self, ↓reduceIte, Measure.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ hS]
        by_cases hmem : (i, j) ∈ S
        · simp only [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
          have hsub : (q ⁻¹' {i}) ×ˢ (q' ⁻¹' {j}) ⊆ (fun z : X × Y ↦ (q z.1, q' z.2)) ⁻¹' S := by
            intro z hz
            change (q z.1, q' z.2) ∈ S
            have hz1 : q z.1 = i := hz.1
            have hz2 : q' z.2 = j := hz.2
            rw [hz1, hz2]
            exact hmem
          have huniv : ((μ.restrict (q ⁻¹' {i})).prod (ν.restrict (q' ⁻¹' {j})))
              ((q ⁻¹' {i}) ×ˢ (q' ⁻¹' {j})) =
              ((μ.restrict (q ⁻¹' {i})).prod (ν.restrict (q' ⁻¹' {j}))) Set.univ := by
            rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.prod_prod,
              Measure.restrict_apply' (hq_meas i), Measure.restrict_apply' (hq'_meas j),
              Measure.restrict_apply MeasurableSet.univ, Measure.restrict_apply MeasurableSet.univ,
              Set.inter_self, Set.inter_self, Set.univ_inter, Set.univ_inter]
          have hsup : (μ.restrict (q ⁻¹' {i})).prod (ν.restrict (q' ⁻¹' {j}))
              ((fun z : X × Y ↦ (q z.1, q' z.2)) ⁻¹' S) =
              (μ.restrict (q ⁻¹' {i})).prod (ν.restrict (q' ⁻¹' {j})) Set.univ :=
            le_antisymm (measure_mono (Set.subset_univ _)) (huniv ▸ measure_mono hsub)
          rw [hsup, ← Set.univ_prod_univ, Measure.prod_prod,
            Measure.restrict_apply MeasurableSet.univ,
            Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Set.univ_inter,
            ← ofReal_measureReal (ne_of_lt (measure_lt_top μ (q ⁻¹' {i}))),
            ← ofReal_measureReal (ne_of_lt (measure_lt_top ν (q' ⁻¹' {j}))),
            ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (hγ.1 i j)
              (mul_nonneg (hpi_nonneg i) (hqj_nonneg j))),
            ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (hγ.1 i j)
              (mul_nonneg (hpi_nonneg i) (hqj_nonneg j))) (hpi_nonneg i))]
          congr 1
          field_simp [hi, hj]
        · simp only [Set.indicator_of_notMem hmem, mul_zero]
          have hnull : (μ.restrict (q ⁻¹' {i})).prod (ν.restrict (q' ⁻¹' {j}))
              ((fun z : X × Y ↦ (q z.1, q' z.2)) ⁻¹' S) = 0 := by
            rw [Measure.prod_apply (hm hS)]
            have hae : (fun x ↦ (ν.restrict (q' ⁻¹' {j}))
                (Prod.mk x ⁻¹' ((fun z : X × Y ↦ (q z.1, q' z.2)) ⁻¹' S)))
                =ᵐ[μ.restrict (q ⁻¹' {i})] 0 := by
              rw [Filter.EventuallyEq, ae_restrict_iff' (hq_meas i)]
              refine ae_of_all _ fun x hx ↦ ?_
              have hx_eq : q x = i := hx
              rw [Measure.restrict_apply (measurable_prodMk_left (hm hS))]
              have hinter : Prod.mk x ⁻¹' ((fun z : X × Y ↦ (q z.1, q' z.2)) ⁻¹' S) ∩
                  q' ⁻¹' {j} = ∅ := by
                ext y
                simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
                  Set.mem_empty_iff_false, iff_false, not_and]
                intro hxy hy
                have hy_eq : q' y = j := hy
                rw [hx_eq, hy_eq] at hxy
                exact hmem hxy
              rw [hinter, measure_empty, Pi.zero_apply]
            rw [lintegral_congr_ae hae]
            simp
          rw [hnull, mul_zero]
  have hint : Integrable (fun p : I × J ↦ f p.1 p.2)
      ((liftFiniteCoupling μ ν q q' γ).map (fun z : X × Y ↦ (q z.1, q' z.2))) :=
    Integrable.of_finite
  rw [← integral_map hm.aemeasurable hint.aestronglyMeasurable, hmap]
  simp only [← Finset.sum_product']
  rw [integral_finsetSum_measure
    (fun _ _ ↦ Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hγ.1 p.1 p.2), integral_dirac, smul_eq_mul]

end BlockCoupling

section CompactnessAndLimits

/-- Subsequence extraction on countable bounded arrays via Tychonoff sequential compactness. -/
theorem exists_subseq_forall_tendsto {f : ℕ → ℕ → ℝ} {B : ℕ → ℝ}
    (hb : ∀ k n, |f k n| ≤ B n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, ∃ l, Tendsto (fun k ↦ f (φ k) n) atTop (𝓝 l) := by
  let S : Set (ℕ → ℝ) := Set.univ.pi (fun n ↦ Set.Icc (-B n) (B n))
  have hS : IsCompact S := isCompact_univ_pi (fun n ↦ isCompact_Icc)
  have hf : ∀ k, (fun n ↦ f k n) ∈ S := fun k n _ ↦ abs_le.mp (hb k n)
  obtain ⟨g, _, φ, hφ, hlim⟩ := hS.tendsto_subseq hf
  refine ⟨φ, hφ, fun n ↦ ⟨g n, (continuous_apply n).continuousAt.tendsto.comp hlim⟩⟩

/-- Pointwise convergence on a dense sequence of a uniformly `L`-Lipschitz sequence in `X → ℝ`
implies pointwise convergence everywhere on `X` to an `L`-Lipschitz limit. -/
theorem exists_pointwise_limit_of_dense_lipschitz {X : Type*} [MetricSpace X]
    {s : ℕ → X} (hs : DenseRange s) {f : ℕ → X → ℝ} {L : ℝ≥0}
    (hL : ∀ k, LipschitzWith L (f k))
    (hconv : ∀ n, ∃ l, Tendsto (fun k ↦ f k (s n)) atTop (𝓝 l)) :
    ∃ g : X → ℝ, LipschitzWith L g ∧ ∀ x, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x)) := by
  have hcauchy (x : X) : CauchySeq (fun k ↦ f k x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε3 : 0 < ε / (3 * ((L : ℝ) + 1)) := by positivity
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hs x (ε / (3 * ((L : ℝ) + 1))) hε3
    obtain ⟨l, hl⟩ := hconv n
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq (ε / 3) (by positivity)
    refine ⟨K, fun i hi j hj ↦ ?_⟩
    have hi_lip : |f i x - f i (s n)| ≤ (L : ℝ) * dist x (s n) := by
      simpa [Real.dist_eq] using (hL i).dist_le_mul x (s n)
    have hj_lip : |f j x - f j (s n)| ≤ (L : ℝ) * dist x (s n) := by
      simpa [Real.dist_eq] using (hL j).dist_le_mul x (s n)
    have hLn : (L : ℝ) * dist x (s n) < ε / 3 := by
      have hratio : (L : ℝ) / ((L : ℝ) + 1) < 1 :=
        (div_lt_one (by positivity : (0 : ℝ) < (L : ℝ) + 1)).mpr (lt_add_one _)
      have hL1 : (L : ℝ) + 1 ≠ 0 := by positivity
      calc (L : ℝ) * dist x (s n)
          ≤ (L : ℝ) * (ε / (3 * ((L : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hn.le L.2
        _ = ((L : ℝ) / ((L : ℝ) + 1)) * (ε / 3) := by field_simp [hL1]
        _ < 1 * (ε / 3) := mul_lt_mul_of_pos_right hratio (by positivity)
        _ = ε / 3 := one_mul _
    have hmid : dist (f i (s n)) (f j (s n)) < ε / 3 := hK i hi j hj
    rw [Real.dist_eq] at hmid ⊢
    calc |f i x - f j x|
        = |(f i x - f i (s n)) + ((f i (s n) - f j (s n)) + (f j (s n) - f j x))| := by ring_nf
      _ ≤ |f i x - f i (s n)| + |(f i (s n) - f j (s n)) + (f j (s n) - f j x)| :=
          abs_add_le _ _
      _ ≤ |f i x - f i (s n)| + (|f i (s n) - f j (s n)| + |f j (s n) - f j x|) :=
          add_le_add le_rfl (abs_add_le _ _)
      _ ≤ (L : ℝ) * dist x (s n) + (|f i (s n) - f j (s n)| + (L : ℝ) * dist x (s n)) := by
          rw [abs_sub_comm (f j (s n)) (f j x)]
          linarith
      _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
      _ = ε := by ring
  let g (x : X) : ℝ := limUnder atTop (fun k ↦ f k x)
  have hlim (x : X) : Tendsto (fun k ↦ f k x) atTop (𝓝 (g x)) :=
    (hcauchy x).tendsto_limUnder
  have hg_lip : LipschitzWith L g := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    refine le_of_tendsto_of_tendsto ((hlim x).dist (hlim y)) tendsto_const_nhds ?_
    exact Eventually.of_forall fun k ↦ (hL k).dist_le_mul x y
  exact ⟨g, hg_lip, hlim⟩

/-- Every `L`-Lipschitz function on a metric space with finite `o`-first-moment is integrable. -/
theorem integrable_of_lipschitzWith {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {L : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith L f)
    (o : X) {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : X ↦ dist x o) μ) : Integrable f μ := by
  have hb (x : X) : ‖f x‖ ≤ ‖f o‖ + L * dist x o := by
    calc ‖f x‖ ≤ ‖f o‖ + ‖f x - f o‖ := norm_le_insert' _ _
      _ ≤ ‖f o‖ + L * dist x o :=
        add_le_add_right (by simpa [Real.dist_eq] using hf.dist_le_mul x o) _
  exact Integrable.mono' ((integrable_const ‖f o‖).add (hμ.const_mul L))
    hf.continuous.aestronglyMeasurable (ae_of_all _ hb)

end CompactnessAndLimits

section KantorovichRubinstein

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
private theorem lipschitzWith_finset_inf'_dist_sub {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (pts : I → X) (v : I → ℝ) :
    LipschitzWith 1 (fun x : X ↦ s.inf' hs (fun j ↦ dist x (pts j) - v j)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
  have h1 (a b : X) : s.inf' hs (fun j ↦ dist a (pts j) - v j) -
      s.inf' hs (fun j ↦ dist b (pts j) - v j) ≤ dist a b := by
    obtain ⟨j, hj, hmin⟩ := s.exists_mem_eq_inf' hs (fun j ↦ dist b (pts j) - v j)
    rw [hmin]
    have hle := s.inf'_le (fun k ↦ dist a (pts k) - v k) hj
    linarith [dist_triangle a b (pts j)]
  exact ⟨h1 x y, by simpa [dist_comm y x] using h1 y x⟩

open ProbabilityTheory OptimizationDynamics.Transport in
/-- **General Kantorovich–Rubinstein strong duality (`edist` version, `23.04`).** On any
second-countable Borel metric space `(X, d)` with basepoint `o`, for any
`μ ν : WassersteinOneProbability o`, there exists a `1`-Lipschitz dual potential `φ* : X → ℝ` with
`φ* o = 0` that attains `(wassersteinOneEDist μ ν).toReal` (`[villani2009]`, Remark 6.5). This
needs no completeness or `StandardBorelSpace` assumption. -/
theorem exists_optimal_lipschitz_potential_edist [SecondCountableTopology X]
    (o : X) (μ ν : ProbabilityTheory.WassersteinOneProbability o) :
    ∃ φ : X → ℝ, LipschitzWith 1 φ ∧ φ o = 0 ∧
      Integrable φ (μ.toProbabilityMeasure : Measure X) ∧
      Integrable φ (ν.toProbabilityMeasure : Measure X) ∧
      (wassersteinOneEDist (μ.toProbabilityMeasure : Measure X)
          (ν.toProbabilityMeasure : Measure X)).toReal =
        (∫ x, φ x ∂(μ.toProbabilityMeasure : Measure X)) -
          ∫ y, φ y ∂(ν.toProbabilityMeasure : Measure X) := by
  let : Nonempty X := ⟨o⟩
  let μm : Measure X := (μ.toProbabilityMeasure : Measure X)
  let νm : Measure X := (ν.toProbabilityMeasure : Measure X)
  have hμ_int : Integrable (fun x : X ↦ dist x o) μm := by
    refine ⟨(by fun_prop : Measurable (fun x : X ↦ dist x o)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ dist_nonneg)]
    simpa only [← edist_dist] using μ.finiteMoment
  have hν_int : Integrable (fun x : X ↦ dist x o) νm := by
    refine ⟨(by fun_prop : Measurable (fun x : X ↦ dist x o)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ dist_nonneg)]
    simpa only [← edist_dist] using ν.finiteMoment
  have hW_fin : wassersteinOneEDist μm νm ≠ ⊤ :=
    (wassersteinOneEDist_lt_top o μ.finiteMoment ν.finiteMoment).ne
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq X
  have hN_exists (k : ℕ) : ∃ N : ℕ,
      (∫ x, dist x (quantPts s o N (quantIdx s (1 / ((k : ℝ) + 1)) N x)) ∂μm <
        2 * (1 / ((k : ℝ) + 1))) ∧
      (∫ y, dist y (quantPts s o N (quantIdx s (1 / ((k : ℝ) + 1)) N y)) ∂νm <
        2 * (1 / ((k : ℝ) + 1))) :=
    ((eventually_integral_quantization_firstMoment hs o (by positivity) μm hμ_int).and
      (eventually_integral_quantization_firstMoment hs o (by positivity) νm hν_int)).exists
  choose N hNμ hNν using hN_exists
  let r (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let q (k : ℕ) : X → Fin (N k + 1) := quantIdx s (r k) (N k)
  let pts (k : ℕ) : Fin (N k + 1) → X := quantPts s o (N k)
  have hq_meas (k : ℕ) : Measurable (q k) := measurable_quantIdx s (r k) (N k)
  let p (k : ℕ) (i : Fin (N k + 1)) : ℝ := μm.real (q k ⁻¹' {i})
  let q' (k : ℕ) (j : Fin (N k + 1)) : ℝ := νm.real (q k ⁻¹' {j})
  let c (k : ℕ) (i j : Fin (N k + 1)) : ℝ := dist (pts k i) (pts k j)
  have hsum_eq (k : ℕ) : (∑ i, p k i) = ∑ j, q' k j := by
    rw [sum_real_preimage_eq_one μm (hq_meas k), sum_real_preimage_eq_one νm (hq_meas k)]
  have hdual_exists (k : ℕ) : ∃ u v : Fin (N k + 1) → ℝ,
      IsDualFeasible (c k) u v ∧
      dualTransportValue (p k) (q' k) u v = optimalTransportCost (p k) (q' k) (c k) :=
    exists_kantorovich_potentials (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_nonneg)
      (hsum_eq k) (c k)
  choose u v hdual hdual_eq using hdual_exists
  have hplan_exists (k : ℕ) : ∃ γ : Fin (N k + 1) → Fin (N k + 1) → ℝ,
      OptimizationDynamics.Transport.IsCoupling (p k) (q' k) γ ∧
      transportCost (c k) γ = optimalTransportCost (p k) (q' k) (c k) :=
    exists_optimalCoupling (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_nonneg)
      (hsum_eq k) (c k)
  choose γ hγ hγ_eq using hplan_exists
  let ψ (k : ℕ) (x : X) : ℝ :=
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ dist x (pts k j) - v k j)
  let φk (k : ℕ) (x : X) : ℝ := ψ k x - ψ k o
  have hφk_zero (k : ℕ) : φk k o = 0 := sub_self _
  have hφk_lip (k : ℕ) : LipschitzWith 1 (φk k) := by
    have hψ := lipschitzWith_finset_inf'_dist_sub Finset.univ Finset.univ_nonempty (pts k) (v k)
    rw [lipschitzWith_iff_dist_le_mul] at hψ ⊢
    intro x y
    simpa [φk, Real.dist_eq] using hψ x y
  have hφk_bound (k : ℕ) (x : X) : |φk k x| ≤ dist x o := by
    simpa [Real.dist_eq, hφk_zero k] using (hφk_lip k).dist_le_mul x o
  have hgap (k : ℕ) : (wassersteinOneEDist μm νm).toReal - 8 * r k ≤
      ∫ x, φk k x ∂μm - ∫ y, φk k y ∂νm := by
    let Γ := liftFiniteCoupling μm νm (q k) (q k) (γ k)
    have hΓ := isCoupling_liftFiniteCoupling μm νm (hq_meas k) (hq_meas k) (hγ k)
    let : IsProbabilityMeasure Γ := hΓ.isProbabilityMeasure
    have hΓ_int_dist : Integrable (fun z : X × X ↦ dist z.1 z.2) Γ := by
      have h1 : Integrable (fun z : X × X ↦ dist z.1 o) Γ :=
        (hΓ.map_fst ▸ hμ_int).comp_measurable measurable_fst
      have h2 : Integrable (fun z : X × X ↦ dist z.2 o) Γ :=
        (hΓ.map_snd ▸ hν_int).comp_measurable measurable_snd
      refine Integrable.mono' (h1.add h2)
        (continuous_fst.dist continuous_snd).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg dist_nonneg]
      simpa [dist_comm o z.2] using dist_triangle z.1 o z.2
    have hW_le : (wassersteinOneEDist μm νm).toReal ≤ ∫ z : X × X, dist z.1 z.2 ∂Γ := by
      have hed : wassersteinOneEDist μm νm ≤ ∫⁻ z : X × X, edist z.1 z.2 ∂Γ :=
        wassersteinOneEDist_le_lintegral hΓ
      have hlin : (∫⁻ z : X × X, edist z.1 z.2 ∂Γ) =
          ENNReal.ofReal (∫ z : X × X, dist z.1 z.2 ∂Γ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hΓ_int_dist (ae_of_all _ fun _ ↦ dist_nonneg)]
        simp only [edist_dist]
      rw [hlin] at hed
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
      rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ dist_nonneg)] at hto
    have hq1_int : Integrable (fun x : X ↦ dist x (pts k (q k x))) μm := by
      refine Integrable.mono' ((integrable_const (r k)).sup hμ_int)
        (measurable_dist_quantPts s o (r k) (N k)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg dist_nonneg]
      exact dist_quantPts_le_max s o (r k) (N k) x
    have hq2_int : Integrable (fun y : X ↦ dist y (pts k (q k y))) νm := by
      refine Integrable.mono' ((integrable_const (r k)).sup hν_int)
        (measurable_dist_quantPts s o (r k) (N k)).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg dist_nonneg]
      exact dist_quantPts_le_max s o (r k) (N k) y
    have htri_int : ∫ z : X × X, dist z.1 z.2 ∂Γ ≤
        (∫ x, dist x (pts k (q k x)) ∂μm) +
          (∫ z : X × X, dist (pts k (q k z.1)) (pts k (q k z.2)) ∂Γ) +
          (∫ y, dist y (pts k (q k y)) ∂νm) := by
      have ha1 : Integrable (fun z : X × X ↦ dist z.1 (pts k (q k z.1))) Γ := by
        have h := hq1_int
        rw [← hΓ.map_fst] at h
        exact h.comp_measurable measurable_fst
      have ha2 : Integrable (fun z : X × X ↦ dist (pts k (q k z.1)) (pts k (q k z.2))) Γ :=
        integrable_comp_fintype ((hq_meas k).prodMap (hq_meas k))
          (fun p : Fin (N k + 1) × Fin (N k + 1) ↦ dist (pts k p.1) (pts k p.2))
      have ha3 : Integrable (fun z : X × X ↦ dist z.2 (pts k (q k z.2))) Γ := by
        have h := hq2_int
        rw [← hΓ.map_snd] at h
        exact h.comp_measurable measurable_snd
      have hm1 : ∫ z : X × X, dist z.1 (pts k (q k z.1)) ∂Γ = ∫ x, dist x (pts k (q k x)) ∂μm := by
        have h := integral_map (φ := Prod.fst) (μ := Γ) measurable_fst.aemeasurable
          (by rw [hΓ.map_fst]; exact hq1_int.aestronglyMeasurable)
        rw [hΓ.map_fst] at h
        exact h.symm
      have hm3 : ∫ z : X × X, dist z.2 (pts k (q k z.2)) ∂Γ = ∫ y, dist y (pts k (q k y)) ∂νm := by
        have h := integral_map (φ := Prod.snd) (μ := Γ) measurable_snd.aemeasurable
          (by rw [hΓ.map_snd]; exact hq2_int.aestronglyMeasurable)
        rw [hΓ.map_snd] at h
        exact h.symm
      calc ∫ z : X × X, dist z.1 z.2 ∂Γ
          ≤ ∫ z : X × X, (dist z.1 (pts k (q k z.1)) +
              dist (pts k (q k z.1)) (pts k (q k z.2)) +
              dist z.2 (pts k (q k z.2))) ∂Γ := by
            refine integral_mono hΓ_int_dist ((ha1.add ha2).add ha3) fun z ↦ ?_
            have h1 := dist_triangle z.1 (pts k (q k z.1)) z.2
            have h2 := dist_triangle (pts k (q k z.1)) (pts k (q k z.2)) z.2
            linarith [dist_comm z.2 (pts k (q k z.2))]
        _ = (∫ x, dist x (pts k (q k x)) ∂μm) +
              (∫ z : X × X, dist (pts k (q k z.1)) (pts k (q k z.2)) ∂Γ) +
              (∫ y, dist y (pts k (q k y)) ∂νm) := by
            have h12 := integral_add ha1 ha2
            have h123 := integral_add (ha1.add ha2) ha3
            simp only [Pi.add_apply] at h12 h123
            rw [h123, h12, hm1, hm3]
    have hcost_eq : ∫ z : X × X, dist (pts k (q k z.1)) (pts k (q k z.2)) ∂Γ =
        optimalTransportCost (p k) (q' k) (c k) := by
      rw [integral_comp_liftFiniteCoupling μm νm (hq_meas k) (hq_meas k) (hγ k) (c k)]
      exact hγ_eq k
    have hdualsum : optimalTransportCost (p k) (q' k) (c k) ≤
        (∫ x, φk k (pts k (q k x)) ∂μm) - ∫ y, φk k (pts k (q k y)) ∂νm := by
      rw [← hdual_eq k,
        integral_comp_singleton_measure μm (hq_meas k) (fun i ↦ φk k (pts k i)),
        integral_comp_singleton_measure νm (hq_meas k) (fun j ↦ φk k (pts k j))]
      have hu (i : Fin (N k + 1)) : u k i ≤ ψ k (pts k i) := by
        refine Finset.le_inf' _ _ fun j _ ↦ ?_
        linarith [hdual k i j]
      have hv (j : Fin (N k + 1)) : v k j ≤ -ψ k (pts k j) := by
        have hle := Finset.inf'_le (fun l ↦ dist (pts k j) (pts k l) - v k l) (Finset.mem_univ j)
        rw [dist_self, zero_sub] at hle
        linarith
      have hp_sum : ∑ i, p k i = 1 := sum_real_preimage_eq_one μm (hq_meas k)
      have hq_sum : ∑ j, q' k j = 1 := sum_real_preimage_eq_one νm (hq_meas k)
      calc dualTransportValue (p k) (q' k) (u k) (v k)
          = ∑ i, p k i * u k i + ∑ j, q' k j * v k j := rfl
        _ ≤ ∑ i, p k i * ψ k (pts k i) + ∑ j, q' k j * (-ψ k (pts k j)) :=
            add_le_add
              (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hu i) measureReal_nonneg)
              (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv j) measureReal_nonneg)
        _ = (∑ i, p k i * (ψ k (pts k i) - ψ k o)) -
              ∑ j, q' k j * (ψ k (pts k j) - ψ k o) := by
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, hq_sum, one_mul,
              mul_neg, Finset.sum_neg_distrib]
            ring
    have hφ_int_μ : Integrable (φk k) μm := integrable_of_lipschitzWith (hφk_lip k) o hμ_int
    have hφ_int_ν : Integrable (φk k) νm := integrable_of_lipschitzWith (hφk_lip k) o hν_int
    have hφq_int_μ : Integrable (fun x ↦ φk k (pts k (q k x))) μm :=
      integrable_comp_fintype (hq_meas k) (fun i ↦ φk k (pts k i))
    have hφq_int_ν : Integrable (fun y ↦ φk k (pts k (q k y))) νm :=
      integrable_comp_fintype (hq_meas k) (fun j ↦ φk k (pts k j))
    have herr_μ : ∫ x, φk k (pts k (q k x)) ∂μm - ∫ x, φk k x ∂μm < 2 * r k := by
      rw [← integral_sub hφq_int_μ hφ_int_μ]
      refine (integral_mono (hφq_int_μ.sub hφ_int_μ) hq1_int fun x ↦ ?_).trans_lt (hNμ k)
      have hlip := (hφk_lip k).dist_le_mul (pts k (q k x)) x
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_comm] at hlip
      exact (le_abs_self _).trans hlip
    have herr_ν : ∫ y, φk k y ∂νm - ∫ y, φk k (pts k (q k y)) ∂νm < 2 * r k := by
      rw [← integral_sub hφ_int_ν hφq_int_ν]
      refine (integral_mono (hφ_int_ν.sub hφq_int_ν) hq2_int fun y ↦ ?_).trans_lt (hNν k)
      have hlip := (hφk_lip k).dist_le_mul y (pts k (q k y))
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
      exact (le_abs_self _).trans hlip
    linarith [hNμ k, hNν k]
  obtain ⟨τ, hτ_mono, hτ_conv⟩ :=
    exists_subseq_forall_tendsto (f := fun k n ↦ φk k (s n)) (B := fun n ↦ dist (s n) o)
      (fun k n ↦ hφk_bound k (s n))
  obtain ⟨φ, hφ_lip, hφ_lim⟩ :=
    exists_pointwise_limit_of_dense_lipschitz hs (fun k ↦ hφk_lip (τ k)) hτ_conv
  have hφ_zero : φ o = 0 :=
    tendsto_nhds_unique (hφ_lim o) (by simp [hφk_zero])
  have hφ_int_μ : Integrable φ μm := integrable_of_lipschitzWith hφ_lip o hμ_int
  have hφ_int_ν : Integrable φ νm := integrable_of_lipschitzWith hφ_lip o hν_int
  have hμ_tend : Tendsto (fun k ↦ ∫ x, φk (τ k) x ∂μm) atTop (𝓝 (∫ x, φ x ∂μm)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ dist x o)
      (fun k ↦ (hφk_lip (τ k)).continuous.aestronglyMeasurable) hμ_int
      (fun k ↦ ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hφk_bound (τ k) x)
      (ae_of_all _ hφ_lim)
  have hν_tend : Tendsto (fun k ↦ ∫ y, φk (τ k) y ∂νm) atTop (𝓝 (∫ y, φ y ∂νm)) :=
    tendsto_integral_of_dominated_convergence (fun y ↦ dist y o)
      (fun k ↦ (hφk_lip (τ k)).continuous.aestronglyMeasurable) hν_int
      (fun k ↦ ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hφk_bound (τ k) y)
      (ae_of_all _ hφ_lim)
  have hr_tend : Tendsto (fun k ↦ (wassersteinOneEDist μm νm).toReal - 8 * r (τ k))
      atTop (𝓝 (wassersteinOneEDist μm νm).toReal) := by
    have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hr0 : Tendsto (fun k ↦ r (τ k)) atTop (𝓝 0) := hinv.comp hτ_mono.tendsto_atTop
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hr0)
  have h_ge : (wassersteinOneEDist μm νm).toReal ≤ (∫ x, φ x ∂μm) - ∫ y, φ y ∂νm :=
    le_of_tendsto_of_tendsto hr_tend (hμ_tend.sub hν_tend)
      (Eventually.of_forall fun k ↦ hgap (τ k))
  have h_le : (∫ x, φ x ∂μm) - ∫ y, φ y ∂νm ≤ (wassersteinOneEDist μm νm).toReal := by
    have hKR := norm_integral_sub_le_mul_wassersteinOneDist
      hφ_lip hφ_int_μ hφ_int_ν hW_fin
    rw [Real.norm_eq_abs, NNReal.coe_one, one_mul] at hKR
    exact (le_abs_self _).trans hKR
  exact ⟨φ, hφ_lip, hφ_zero, hφ_int_μ, hφ_int_ν, le_antisymm h_ge h_le⟩

open ProbabilityTheory in
/-- **General Kantorovich–Rubinstein strong duality (`23.04`).** On any second-countable Borel
metric space `(X, d)` with basepoint `o`, for any `μ ν : WassersteinOneProbability o`, there
exists a `1`-Lipschitz dual potential `φ* : X → ℝ` with `φ* o = 0` that attains `W₁(μ, ν)`:
`dist μ ν = ∫ x, φ* x ∂μ - ∫ y, φ* y ∂ν` (`[villani2009]`, Remark 6.5). This differs from
`[villani2009]` by proving the separable metric case directly via finite ball quantization and
finite Kantorovich duality without assuming Polish completeness. -/
@[main_result,
  cite villani2009
    "Remark 6.5 / Theorem 5.10 (Kantorovich-Rubinstein duality)" (relation := adapted)]
theorem exists_optimal_lipschitz_potential [SecondCountableTopology X] [StandardBorelSpace X]
    (o : X) (μ ν : ProbabilityTheory.WassersteinOneProbability o) :
    ∃ φ : X → ℝ, LipschitzWith 1 φ ∧ φ o = 0 ∧
      Integrable φ (μ.toProbabilityMeasure : Measure X) ∧
      Integrable φ (ν.toProbabilityMeasure : Measure X) ∧
      dist μ ν =
        (∫ x, φ x ∂(μ.toProbabilityMeasure : Measure X)) -
          ∫ y, φ y ∂(ν.toProbabilityMeasure : Measure X) :=
  exists_optimal_lipschitz_potential_edist o μ ν

open ProbabilityTheory in
/-- Kantorovich–Rubinstein supremum formula over `1`-Lipschitz normalized potentials (`23.04`). -/
theorem kantorovichRubinstein_strong_duality [SecondCountableTopology X] [StandardBorelSpace X]
    (o : X) (μ ν : ProbabilityTheory.WassersteinOneProbability o) :
    dist μ ν =
      ⨆ (φ : {f : X → ℝ // LipschitzWith 1 f ∧ f o = 0}),
        (∫ x, φ.1 x ∂(μ.toProbabilityMeasure : Measure X)) -
          ∫ y, φ.1 y ∂(ν.toProbabilityMeasure : Measure X) := by
  let μm : Measure X := (μ.toProbabilityMeasure : Measure X)
  let νm : Measure X := (ν.toProbabilityMeasure : Measure X)
  have hμ_int : Integrable (fun x : X ↦ dist x o) μm := by
    refine ⟨(by fun_prop : Measurable (fun x : X ↦ dist x o)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ dist_nonneg)]
    simpa only [← edist_dist] using μ.finiteMoment
  have hν_int : Integrable (fun x : X ↦ dist x o) νm := by
    refine ⟨(by fun_prop : Measurable (fun x : X ↦ dist x o)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ dist_nonneg)]
    simpa only [← edist_dist] using ν.finiteMoment
  let : Nonempty {f : X → ℝ // LipschitzWith 1 f ∧ f o = 0} := ⟨⟨0, LipschitzWith.const' 0, rfl⟩⟩
  obtain ⟨φ, hlip, hzero, _, _, heq⟩ := exists_optimal_lipschitz_potential o μ ν
  refine le_antisymm ?_ ?_
  · rw [heq]
    refine le_ciSup
      (f := fun ψ : {f : X → ℝ // LipschitzWith 1 f ∧ f o = 0} ↦
        (∫ x, ψ.1 x ∂μm) - ∫ y, ψ.1 y ∂νm) ?_ ⟨φ, ⟨hlip, hzero⟩⟩
    refine ⟨dist μ ν, ?_⟩
    rintro _ ⟨ψ, rfl⟩
    have hKR := ProbabilityTheory.norm_integral_sub_le_mul_wassersteinOneDist
      ψ.2.1 (integrable_of_lipschitzWith ψ.2.1 o hμ_int)
      (integrable_of_lipschitzWith ψ.2.1 o hν_int) (edist_ne_top μ ν)
    rw [Real.norm_eq_abs, NNReal.coe_one, one_mul] at hKR
    exact (le_abs_self _).trans hKR
  · refine ciSup_le fun ψ ↦ ?_
    have hKR := ProbabilityTheory.norm_integral_sub_le_mul_wassersteinOneDist
      ψ.2.1 (integrable_of_lipschitzWith ψ.2.1 o hμ_int)
      (integrable_of_lipschitzWith ψ.2.1 o hν_int) (edist_ne_top μ ν)
    rw [Real.norm_eq_abs, NNReal.coe_one, one_mul] at hKR
    exact (le_abs_self _).trans hKR

end KantorovichRubinstein

end OptimizationDynamics
