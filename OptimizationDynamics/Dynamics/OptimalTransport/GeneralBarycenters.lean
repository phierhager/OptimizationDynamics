/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.Barycenter
import Mathlib.MeasureTheory.Measure.Prokhorov
import OptimizationDynamics.Foundations.MeasureTheory.Integral.WeakLowerSemicontinuity
import OptimizationDynamics.Foundations.Probability.Wasserstein.Compact
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Probability.FosterLyapunov

/-!
# General Wasserstein Barycenters: Noncompact, Hilbert Multimarginal, and Uniqueness

This module upgrades `23.10` from compact spaces to full generality across three settings:

1. **Noncompact proper metric spaces (`[ProperSpace X] [SecondCountableTopology X]`)**:
   - Proves `exists_wasserstein_barycenter_of_proper` and
     `exists_wasserstein_metric_barycenter_of_proper` by bounding the `o`-anchored second moment
     on sublevels and applying Markov tightness (`isTightMeasureSet_of_lintegral_le`) together with
     Prokhorov + Tychonoff compactness (`[agueh2011]`).
2. **Arbitrary complete separable real Hilbert spaces (infinite dimensions included)**:
   - Establishes the finite-family gluing construction, the Hilbert variance identity, and
     `agueh_carlier_multimarginal_equivalence`: the Wasserstein barycenter infimum equals the
     Agueh–Carlier multimarginal optimal transport infimum, both are attained, and pushforward
     along the Euclidean/Hilbert barycentric map `y ↦ ∑ i, λ i • y i` maps every multimarginal
     optimizer to a `P₂(H)` barycenter (`exists_wasserstein_barycenter_hilbert`).
3. **Uniqueness under a deterministic optimal transport marginal**:
   - Proves `wasserstein_barycenter_unique_of_unique_map` on any Borel metric space `X`: if some
     positive-weight marginal `μ i₀` has only deterministic `W₂`-optimal couplings against every
     second-moment target, then the `W₂` barycenter is unique.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics

section ProperBarycenter

variable {X I : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] [SecondCountableTopology X] [Fintype I]

private abbrev ProperVar (X I : Type*) [MeasurableSpace X] :=
  ProbabilityMeasure X × (I → ProbabilityMeasure (X × X))

private def properFeasible (μ : I → ProbabilityMeasure X) : Set (ProperVar X I) :=
  {z | ∀ i, (z.2 i).map Prod.fst = z.1 ∧ (z.2 i).map Prod.snd = μ i}

private def properJointObjective (w : I → ℝ≥0) (z : ProperVar X I) : ℝ≥0∞ :=
  ∑ i, (w i : ℝ≥0∞) * ∫⁻ p, edist p.1 p.2 ^ 2 ∂(z.2 i : Measure (X × X))

omit [ProperSpace X] [Fintype I] in
private lemma properFeasible_isClosed (μ : I → ProbabilityMeasure X) :
    IsClosed (properFeasible μ) := by
  simp only [properFeasible, Set.ofPred_forall]
  refine isClosed_iInter fun i ↦ IsClosed.inter ?_ ?_
  · exact isClosed_eq
      ((ProbabilityMeasure.continuous_map continuous_fst).comp
        ((continuous_apply i).comp continuous_snd))
      continuous_fst
  · exact isClosed_eq
      ((ProbabilityMeasure.continuous_map continuous_snd).comp
        ((continuous_apply i).comp continuous_snd))
      continuous_const

omit [ProperSpace X] in
private lemma lowerSemicontinuous_properJointObjective (w : I → ℝ≥0) :
    LowerSemicontinuous (properJointObjective (X := X) w) := by
  unfold properJointObjective
  apply lowerSemicontinuous_sum
  intro i _
  have hC := lowerSemicontinuous_lintegral_probability
    ((by fun_prop : Continuous (fun p : X × X ↦ edist p.1 p.2 ^ 2)).lowerSemicontinuous)
  have hi : Continuous (fun z : ProperVar X I ↦ z.2 i) :=
    (continuous_apply i).comp continuous_snd
  have hL := hC.comp hi
  have hm := ENNReal.continuous_const_mul (a := (w i : ℝ≥0∞)) ENNReal.coe_ne_top
  exact hm.comp_lowerSemicontinuous hL (fun _ _ h ↦ mul_le_mul_of_nonneg_left h zero_le)

omit [ProperSpace X] in
private lemma secondMoment_fst_le_of_coupling (o : X) {ρ μ : Measure X} {π : Measure (X × X)}
    (hπ : IsCoupling π ρ μ) :
    (∫⁻ x, edist x o ^ 2 ∂ρ) ≤
      2 * (∫⁻ p, edist p.1 p.2 ^ 2 ∂π) + 2 * (∫⁻ y, edist y o ^ 2 ∂μ) := by
  have hpt : ∀ p : X × X, edist p.1 o ^ 2 ≤ 2 * edist p.1 p.2 ^ 2 + 2 * edist p.2 o ^ 2 := by
    intro p
    have htri : edist p.1 o ≤ edist p.1 p.2 + edist p.2 o := edist_triangle p.1 p.2 o
    have hsq : edist p.1 o ^ 2 ≤ (edist p.1 p.2 + edist p.2 o) ^ 2 :=
      pow_le_pow_left₀ zero_le htri 2
    have hid : (edist p.1 p.2 + edist p.2 o) ^ 2 ≤ 2 * edist p.1 p.2 ^ 2 + 2 * edist p.2 o ^ 2 := by
      rcases eq_or_ne (edist p.1 p.2) ∞ with h1 | h1
      · simp [h1]
      rcases eq_or_ne (edist p.2 o) ∞ with h2 | h2
      · simp [h2]
      have hl : (edist p.1 p.2 + edist p.2 o) ^ 2 =
          ENNReal.ofReal ((dist p.1 p.2 + dist p.2 o) ^ 2) := by
        simp [edist_dist, ENNReal.ofReal_add dist_nonneg dist_nonneg,
          ENNReal.ofReal_pow (add_nonneg dist_nonneg dist_nonneg)]
      have hr : 2 * edist p.1 p.2 ^ 2 + 2 * edist p.2 o ^ 2 =
          ENNReal.ofReal (2 * dist p.1 p.2 ^ 2 + 2 * dist p.2 o ^ 2) := by
        simp [edist_dist, ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_pow]
      rw [hl, hr]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (dist p.1 p.2 - dist p.2 o)])
    exact hsq.trans hid
  calc
    (∫⁻ x, edist x o ^ 2 ∂ρ) = ∫⁻ p, edist p.1 o ^ 2 ∂π := by
      rw [← hπ.map_fst, lintegral_map (by fun_prop) measurable_fst]
    _ ≤ ∫⁻ p, (2 * edist p.1 p.2 ^ 2 + 2 * edist p.2 o ^ 2) ∂π := lintegral_mono hpt
    _ = 2 * (∫⁻ p, edist p.1 p.2 ^ 2 ∂π) + 2 * (∫⁻ p, edist p.2 o ^ 2 ∂π) := by
      rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
        lintegral_const_mul _ (by fun_prop)]
    _ = 2 * (∫⁻ p, edist p.1 p.2 ^ 2 ∂π) + 2 * (∫⁻ y, edist y o ^ 2 ∂μ) := by
      rw [← hπ.map_snd, lintegral_map (by fun_prop) measurable_snd]

private theorem exists_proper_barycenter_min (o : X) (w : I → ℝ≥0)
    (μ : I → ProbabilityMeasure X) (hμ : ∀ i, (μ i : Measure X) ∈ secondMomentProbabilities o) :
    ∃ ν : ProbabilityMeasure X, (ν : Measure X) ∈ secondMomentProbabilities o ∧
      ∀ ρ : ProbabilityMeasure X,
        wassersteinBarycenterObjective w (fun i ↦ (μ i : Measure X)) (ν : Measure X) ≤
          wassersteinBarycenterObjective w (fun i ↦ (μ i : Measure X)) (ρ : Measure X) := by
  classical
  by_cases hw : ∃ i₀ : I, 0 < w i₀
  · obtain ⟨i₀, hi₀⟩ := hw
    let δ : ProbabilityMeasure X := (Measure.dirac o).toProbabilityMeasure
    let C := fun p : X × X ↦ edist p.1 p.2 ^ 2
    have hC : LowerSemicontinuous C := (by fun_prop : Continuous C).lowerSemicontinuous
    let Γ₀ := fun i ↦ optimalProbabilityCoupling δ (μ i) C hC
    have hΓ₀ (i : I) := isCoupling_optimalProbabilityCoupling δ (μ i) C hC
    let M₀ : ℝ≥0∞ := properJointObjective w (δ, Γ₀)
    have hδ_mom : (∫⁻ x, edist x o ^ 2 ∂(δ : Measure X)) = 0 := by
      change ∫⁻ x, edist x o ^ 2 ∂(Measure.dirac o) = 0
      rw [lintegral_dirac' _ (by fun_prop)]
      simp
    have hM₀_lt : M₀ < ∞ := by
      refine ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
      rw [optimalProbabilityCoupling_cost_eq_iInf δ (μ i) C hC]
      exact wassersteinTwoCost_lt_top o (hδ_mom.symm ▸ ENNReal.zero_lt_top) (hμ i).2
    let S : Set (ProperVar X I) := {z ∈ properFeasible μ | properJointObjective w z ≤ M₀}
    have hS_ne : S.Nonempty := by
      refine ⟨(δ, Γ₀), fun i ↦ ?_, le_rfl⟩
      exact ⟨ProbabilityMeasure.toMeasure_injective (hΓ₀ i).map_fst,
        ProbabilityMeasure.toMeasure_injective (hΓ₀ i).map_snd⟩
    have hS_closed : IsClosed S :=
      (properFeasible_isClosed μ).inter
        ((lowerSemicontinuous_properJointObjective w).isClosed_preimage M₀)
    have hw0_pos : (0 : ℝ≥0∞) < w i₀ := ENNReal.coe_pos.mpr hi₀
    have hw0_ne : (w i₀ : ℝ≥0∞) ≠ 0 := hw0_pos.ne'
    let B₀ : ℝ≥0∞ := 2 * (M₀ / w i₀) + 2 * ∫⁻ y, edist y o ^ 2 ∂(μ i₀ : Measure X)
    have hB₀_lt : B₀ < ∞ := by
      refine ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) ?_,
        ENNReal.mul_lt_top (by norm_num) (hμ i₀).2⟩
      exact ENNReal.div_lt_top hM₀_lt.ne hw0_ne
    let B_nn : ℝ≥0 := B₀.toNNReal
    have hB_eq : (B_nn : ℝ≥0∞) = B₀ := ENNReal.coe_toNNReal hB₀_lt.ne
    have hmom_bound : ∀ z ∈ S, ∫⁻ x, edist x o ^ 2 ∂(z.1 : Measure X) ≤ B_nn := by
      intro z hz
      have hterm : (w i₀ : ℝ≥0∞) * ∫⁻ p, edist p.1 p.2 ^ 2 ∂(z.2 i₀ : Measure (X × X)) ≤ M₀ :=
        (Finset.single_le_sum (fun j _ ↦ zero_le) (Finset.mem_univ i₀)).trans hz.2
      have hcost_le : ∫⁻ p, edist p.1 p.2 ^ 2 ∂(z.2 i₀ : Measure (X × X)) ≤ M₀ / w i₀ :=
        ENNReal.le_div_iff_mul_le (Or.inl hw0_ne) (Or.inl ENNReal.coe_ne_top) |>.mpr
          (by rwa [mul_comm])
      have hcoup : IsCoupling (z.2 i₀ : Measure (X × X)) (z.1 : Measure X) (μ i₀ : Measure X) :=
        ⟨congrArg ProbabilityMeasure.toMeasure (hz.1 i₀).1,
          congrArg ProbabilityMeasure.toMeasure (hz.1 i₀).2⟩
      rw [hB_eq]
      exact (secondMoment_fst_le_of_coupling o hcoup).trans
        (add_le_add (mul_le_mul_of_nonneg_left hcost_le zero_le) le_rfl)
    have hV_comp : ∀ R : ℝ≥0, IsCompact {x : X | nndist x o ^ 2 ≤ R} := by
      intro R
      have heq : {x : X | nndist x o ^ 2 ≤ R} = Metric.closedBall o (Real.sqrt (R : ℝ)) := by
        ext x
        simp only [mem_ofPred_eq, Metric.mem_closedBall]
        constructor
        · intro hx
          have hx' : dist x o ^ 2 ≤ (R : ℝ) := by exact_mod_cast hx
          exact Real.le_sqrt_of_sq_le hx'
        · intro hx
          have hx' : dist x o ^ 2 ≤ (R : ℝ) := by
            have := (sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mpr hx
            rwa [Real.sq_sqrt (NNReal.coe_nonneg R)] at this
          exact_mod_cast hx'
      rw [heq]
      exact isCompact_closedBall o _
    have hT1 : IsTightMeasureSet {m : Measure X | ∃ z ∈ S, (z.1 : Measure X) = m} := by
      refine isTightMeasureSet_of_lintegral_le
        (by fun_prop : Measurable (fun x : X ↦ nndist x o ^ 2)) hV_comp B_nn ?_
      rintro m ⟨z, hz, rfl⟩
      have heq : (fun x : X ↦ ((nndist x o ^ 2 : ℝ≥0) : ℝ≥0∞)) = fun x ↦ edist x o ^ 2 := by
        ext x; rw [edist_nndist]; norm_cast
      rw [heq]
      exact hmom_bound z hz
    have hK1_comp : IsCompact (closure (Prod.fst '' S)) :=
      isCompact_closure_of_isTightMeasureSet (hT1.subset (by
        rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩))
    have hK2_comp : ∀ i : I, IsCompact (closure ((fun z : ProperVar X I ↦ z.2 i) '' S)) := by
      intro i
      refine isCompact_closure_of_isTightMeasureSet (IsTightMeasureSet.prodMk ?_ ?_)
      · refine hT1.subset ?_
        rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
        refine ⟨z, hz, ?_⟩
        exact (congrArg ProbabilityMeasure.toMeasure (hz.1 i).1).symm
      · refine (isTightMeasureSet_singleton (μ := (μ i : Measure X))).subset ?_
        rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
        change (z.2 i : Measure (X × X)).map Prod.snd = (μ i : Measure X)
        exact congrArg ProbabilityMeasure.toMeasure (hz.1 i).2
    let K_box : Set (ProperVar X I) :=
      closure (Prod.fst '' S) ×ˢ
        Set.univ.pi (fun i ↦ closure ((fun z : ProperVar X I ↦ z.2 i) '' S))
    have hK_box_comp : IsCompact K_box := hK1_comp.prod (isCompact_univ_pi hK2_comp)
    have hS_sub : S ⊆ K_box := by
      intro z hz
      exact ⟨subset_closure ⟨z, hz, rfl⟩, fun i _ ↦ subset_closure ⟨z, hz, rfl⟩⟩
    have hS_comp : IsCompact S := hK_box_comp.of_isClosed_subset hS_closed hS_sub
    obtain ⟨z, hz, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hS_ne hS_comp
      ((lowerSemicontinuous_properJointObjective w).lowerSemicontinuousOn _)
    have hz_mom : (z.1 : Measure X) ∈ secondMomentProbabilities o :=
      ⟨inferInstance, (hmom_bound z hz).trans_lt (hB_eq ▸ hB₀_lt)⟩
    refine ⟨z.1, hz_mom, fun ρ ↦ ?_⟩
    let Γ := fun i ↦ optimalProbabilityCoupling ρ (μ i) C hC
    have hΓ (i : I) := isCoupling_optimalProbabilityCoupling ρ (μ i) C hC
    have hΓ_feas : (ρ, Γ) ∈ properFeasible μ := fun i ↦
      ⟨ProbabilityMeasure.toMeasure_injective (hΓ i).map_fst,
        ProbabilityMeasure.toMeasure_injective (hΓ i).map_snd⟩
    have hΓcost (i : I) : (∫⁻ p, edist p.1 p.2 ^ 2 ∂(Γ i : Measure (X × X))) =
        wassersteinTwoCost (ρ : Measure X) (μ i : Measure X) :=
      optimalProbabilityCoupling_cost_eq_iInf ρ (μ i) C hC
    have h_obj_z : wassersteinBarycenterObjective w (fun i ↦ (μ i : Measure X)) (z.1 : Measure X) ≤
        properJointObjective w z := by
      refine Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (wassersteinTwoCost_le_lintegral ?_) zero_le
      exact ⟨congrArg ProbabilityMeasure.toMeasure (hz.1 i).1,
        congrArg ProbabilityMeasure.toMeasure (hz.1 i).2⟩
    have h_obj_rho : properJointObjective w (ρ, Γ) =
        wassersteinBarycenterObjective w (fun i ↦ (μ i : Measure X)) (ρ : Measure X) := by
      simp [properJointObjective, wassersteinBarycenterObjective, hΓcost]
    by_cases hle : properJointObjective w (ρ, Γ) ≤ M₀
    · exact h_obj_z.trans ((hmin ⟨hΓ_feas, hle⟩).trans_eq h_obj_rho)
    · have hM₀_le : M₀ ≤ properJointObjective w (ρ, Γ) := (not_le.mp hle).le
      exact h_obj_z.trans ((hz.2.trans hM₀_le).trans_eq h_obj_rho)
  · push Not at hw
    have hw0 : ∀ i : I, w i = 0 := fun i ↦ le_antisymm (hw i) zero_le
    let δ : ProbabilityMeasure X := (Measure.dirac o).toProbabilityMeasure
    refine ⟨δ, ⟨inferInstance, ?_⟩, fun ρ ↦ ?_⟩
    · change ∫⁻ x, edist x o ^ 2 ∂(Measure.dirac o) < ∞
      rw [lintegral_dirac' _ (by fun_prop)]
      simp
    · simp [wassersteinBarycenterObjective, hw0]

/-- **Existence of metric `W₂` barycenters on noncompact proper metric spaces (`23.10`).**
On any `[ProperSpace X] [SecondCountableTopology X]` (such as `EuclideanSpace ℝ (Fin d)`),
every finite weighted family of laws in `WassersteinTwoProbability o` admits a `W₂` barycenter. -/
@[main_result, folklore]
theorem exists_wasserstein_metric_barycenter_of_proper (o : X) (w : I → ℝ≥0)
    (μ : I → WassersteinTwoProbability o) :
    ∃ ν : WassersteinTwoProbability o, ∀ ρ : WassersteinTwoProbability o,
      (∑ i, (w i : ℝ) * dist ν (μ i) ^ 2) ≤ ∑ i, (w i : ℝ) * dist ρ (μ i) ^ 2 := by
  obtain ⟨p, hp_mom, hmin⟩ := exists_proper_barycenter_min o w (fun i ↦ (μ i).toProbabilityMeasure)
    (fun i ↦ ⟨inferInstance, (μ i).finiteMoment⟩)
  let ν : WassersteinTwoProbability o := ⟨p, hp_mom.2⟩
  refine ⟨ν, fun ρ ↦ ?_⟩
  have hfin : wassersteinBarycenterObjective w (fun i ↦ ((μ i).toProbabilityMeasure : Measure X))
      (ρ.toProbabilityMeasure : Measure X) < ∞ :=
    ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.mul_lt_top ENNReal.coe_lt_top
      (wassersteinTwoCost_lt_top o ρ.finiteMoment (μ i).finiteMoment)
  have hb := ENNReal.toReal_mono hfin.ne (hmin ρ.toProbabilityMeasure)
  change (wassersteinBarycenterObjective w (fun i ↦ ((μ i).toProbabilityMeasure : Measure X))
    (ν.toProbabilityMeasure : Measure X)).toReal ≤
    (wassersteinBarycenterObjective w (fun i ↦ ((μ i).toProbabilityMeasure : Measure X))
      (ρ.toProbabilityMeasure : Measure X)).toReal at hb
  simpa only [wassersteinBarycenterObjective_toReal] using hb

/-- **Existence of `W₂` barycenters on noncompact proper metric spaces (`23.10`).**
In any `[ProperSpace X] [SecondCountableTopology X]`, every finite weighted family of second-moment
probability measures admits a genuine `IsWassersteinBarycenter` with finite objective. -/
@[main_result, folklore]
theorem exists_wasserstein_barycenter_of_proper (o : X) (w : I → ℝ≥0) (μ : I → Measure X)
    (hμ : ∀ i, μ i ∈ secondMomentProbabilities o) :
    ∃ ν : Measure X, IsWassersteinBarycenter o w μ ν ∧
      wassersteinBarycenterObjective w μ ν < ∞ := by
  let μp : I → ProbabilityMeasure X := fun i ↦ ⟨μ i, (hμ i).1⟩
  obtain ⟨p, hp_mom, hmin⟩ := exists_proper_barycenter_min o w μp hμ
  have hfin : wassersteinBarycenterObjective w μ (p : Measure X) < ∞ := by
    refine (hmin ((Measure.dirac o).toProbabilityMeasure)).trans_lt ?_
    refine ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
    refine wassersteinTwoCost_lt_top o ?_ (hμ i).2
    change ∫⁻ x, edist x o ^ 2 ∂(Measure.dirac o) < ∞
    rw [lintegral_dirac' _ (by fun_prop)]
    simp
  refine ⟨p, ⟨hμ, hp_mom, fun ρ hρ ↦ hmin ⟨ρ, hρ.1⟩⟩, hfin⟩

end ProperBarycenter

section HilbertMultimarginal

section GluingFinite

private lemma map_compProd_comap_fst {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) [IsFiniteMeasure μ] (K : Kernel B C) [IsMarkovKernel K]
    (f : A → B) (hf : Measurable f) :
    (μ ⊗ₘ K.comap f hf).map (fun p ↦ (f p.1, p.2)) = (μ.map f) ⊗ₘ K := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs,
    Measure.compProd_apply (hs.preimage (by fun_prop)), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  rfl

private theorem exists_fin_gluing_over_first {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] :
    ∀ (k : ℕ) (μ : Fin k → Measure X) (π : Fin k → Measure (X × X)),
      (∀ i, IsCoupling (π i) ν (μ i)) →
      ∃ Γ : Measure (X × (Fin k → X)), IsProbabilityMeasure Γ ∧
        Γ.map Prod.fst = ν ∧ ∀ i : Fin k, Γ.map (fun p ↦ (p.1, p.2 i)) = π i := by
  intro k
  induction k with
  | zero =>
    intro μ π _
    let Γ : Measure (X × (Fin 0 → X)) := ν.map (fun x ↦ (x, finZeroElim))
    have hm : Measurable (fun x : X ↦ (x, (finZeroElim : Fin 0 → X))) := by fun_prop
    have hΓ_prob : IsProbabilityMeasure Γ :=
      ⟨by rw [Measure.map_apply hm .univ, preimage_univ, measure_univ]⟩
    refine ⟨Γ, hΓ_prob, ?_, fun i ↦ Fin.elim0 i⟩
    rw [Measure.map_map measurable_fst hm]
    exact Measure.map_id
  | succ k ih =>
    intro μ π hπ
    have : Nonempty X := nonempty_of_isProbabilityMeasure ν
    obtain ⟨Γ₀, hΓ₀_prob, hΓ₀_fst, hΓ₀_pair⟩ := ih (fun j ↦ μ j.castSucc) (fun j ↦ π j.castSucc)
      (fun j ↦ hπ j.castSucc)
    have hπ_last_fin : IsFiniteMeasure (π (Fin.last k)) := by
      have : IsProbabilityMeasure (π (Fin.last k)) := by
        constructor
        rw [← measure_univ (μ := ν), ← (hπ (Fin.last k)).map_fst,
          Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
      infer_instance
    let K : Kernel (X × (Fin k → X)) X :=
      (π (Fin.last k)).condKernel.comap Prod.fst measurable_fst
    let Γ₁ : Measure ((X × (Fin k → X)) × X) := Γ₀ ⊗ₘ K
    let e : (X × (Fin k → X)) × X → X × (Fin (k + 1) → X) :=
      fun q ↦ (q.1.1, Fin.snoc q.1.2 q.2)
    have he : Measurable e := by
      refine measurable_fst.fst.prodMk (measurable_pi_iff.mpr fun i ↦ ?_)
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last]; fun_prop
      · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst.snd
    let Γ := Γ₁.map e
    have hΓ_prob : IsProbabilityMeasure Γ :=
      ⟨by rw [Measure.map_apply he .univ, preimage_univ, measure_univ]⟩
    refine ⟨Γ, hΓ_prob, ?_, fun i ↦ ?_⟩
    · rw [Measure.map_map measurable_fst he]
      have h1 : (Prod.fst ∘ e) = Prod.fst ∘ Prod.fst := rfl
      rw [h1, ← Measure.map_map measurable_fst measurable_fst]
      change (Γ₀ ⊗ₘ K).fst.map Prod.fst = ν
      rw [Measure.fst_compProd, hΓ₀_fst]
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Measure.map_map (by fun_prop) he]
        have h1 : ((fun p : X × (Fin (k + 1) → X) ↦ (p.1, p.2 (Fin.last k))) ∘ e) =
            fun q : (X × (Fin k → X)) × X ↦ (q.1.1, q.2) := by
          ext q <;> simp [e]
        rw [h1, show Γ₁ = Γ₀ ⊗ₘ K from rfl,
          map_compProd_comap_fst Γ₀ (π (Fin.last k)).condKernel Prod.fst measurable_fst, hΓ₀_fst,
          ← (hπ (Fin.last k)).map_fst]
        exact (π (Fin.last k)).disintegrate (π (Fin.last k)).condKernel
      · rw [Measure.map_map (by fun_prop) he]
        have h1 : ((fun p : X × (Fin (k + 1) → X) ↦ (p.1, p.2 j.castSucc)) ∘ e) =
            (fun p : X × (Fin k → X) ↦ (p.1, p.2 j)) ∘ Prod.fst := by
          ext q <;> simp [e]
        rw [h1, ← Measure.map_map (by fun_prop) measurable_fst]
        change (Γ₀ ⊗ₘ K).fst.map (fun p : X × (Fin k → X) ↦ (p.1, p.2 j)) = π j.castSucc
        rw [Measure.fst_compProd]
        exact hΓ₀_pair j

private theorem exists_fintype_gluing_over_first {X I : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Finite I] (ν : Measure X) [IsProbabilityMeasure ν]
    (μ : I → Measure X) (π : I → Measure (X × X)) (hπ : ∀ i, IsCoupling (π i) ν (μ i)) :
    ∃ Γ : Measure (X × (I → X)), IsProbabilityMeasure Γ ∧
      Γ.map Prod.fst = ν ∧ ∀ i : I, Γ.map (fun p ↦ (p.1, p.2 i)) = π i := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  obtain ⟨Γ₀, hΓ₀_prob, hΓ₀_fst, hΓ₀_pair⟩ := exists_fin_gluing_over_first ν m
    (fun j ↦ μ (e.symm j)) (fun j ↦ π (e.symm j)) (fun j ↦ hπ (e.symm j))
  let mapI : X × (Fin m → X) → X × (I → X) := fun p ↦ (p.1, fun i ↦ p.2 (e i))
  have hm : Measurable mapI := measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦
    (measurable_pi_apply (e i)).comp measurable_snd)
  have hΓ_prob : IsProbabilityMeasure (Γ₀.map mapI) :=
    ⟨by rw [Measure.map_apply hm .univ, preimage_univ, measure_univ]⟩
  refine ⟨Γ₀.map mapI, hΓ_prob, ?_, fun i ↦ ?_⟩
  · rw [Measure.map_map measurable_fst hm]
    exact hΓ₀_fst
  · rw [Measure.map_map (by fun_prop) hm]
    change Measure.map (fun p : X × (Fin m → X) ↦ (p.1, p.2 (e i))) Γ₀ = π i
    simpa [mapI] using hΓ₀_pair (e i)

end GluingFinite

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [Fintype I]

/-- Normalized Hilbert barycentric map `y ↦ ∑ i, (w i / ∑ j, w j) • y i`. -/
def hilbertBarycentricMap (w : I → ℝ≥0) (y : I → H) : H :=
  ∑ i, ((w i : ℝ) / ∑ j, (w j : ℝ)) • y i

/-- Agueh–Carlier multimarginal cost `(y : I → H) ↦ ∑ i, w i * ‖y i - ȳ(y)‖²`. -/
def multimarginalBarycenterCost (w : I → ℝ≥0) (y : I → H) : ℝ :=
  ∑ i, (w i : ℝ) * ‖y i - hilbertBarycentricMap w y‖ ^ 2

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private lemma hilbert_variance_identity {w : I → ℝ≥0} (hw : 0 < ∑ j, (w j : ℝ))
    (x : H) (y : I → H) :
    (∑ i, (w i : ℝ) * ‖x - y i‖ ^ 2) =
      (∑ j, (w j : ℝ)) * ‖x - hilbertBarycentricMap w y‖ ^ 2 +
        multimarginalBarycenterCost w y := by
  let S : ℝ := ∑ j, (w j : ℝ)
  let b : H := hilbertBarycentricMap w y
  have hsum_w : (∑ i, (w i : ℝ) / S) = 1 := by
    rw [← Finset.sum_div]
    exact div_self hw.ne'
  have hzero : (∑ i, (w i : ℝ) • (b - y i)) = 0 := by
    have h1 : (∑ i, (w i : ℝ) • b) = S • b := by
      rw [← Finset.sum_smul]
    have h2 : (∑ i, (w i : ℝ) • y i) = S • b := by
      dsimp [b, hilbertBarycentricMap]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, mul_div_cancel₀ _ hw.ne']
    simp only [smul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
  have hpt : ∀ i, (w i : ℝ) * ‖x - y i‖ ^ 2 =
      (w i : ℝ) * ‖x - b‖ ^ 2 + (w i : ℝ) * ‖y i - b‖ ^ 2 +
        2 * inner ℝ (x - b) ((w i : ℝ) • (b - y i)) := fun i ↦ by
    have hsplit : x - y i = (x - b) + (b - y i) := by abel
    have hns := norm_add_sq_real (x - b) (b - y i)
    rw [← hsplit, norm_sub_rev b (y i)] at hns
    rw [real_inner_smul_right]
    linear_combination (w i : ℝ) * hns
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum, hzero, inner_zero_right,
    mul_zero, add_zero]
  rw [← Finset.sum_mul]
  rfl

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private lemma continuous_hilbertBarycentricMap (w : I → ℝ≥0) :
    Continuous (hilbertBarycentricMap (H := H) w) :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.smul (continuous_apply i)

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private lemma continuous_multimarginalBarycenterCost (w : I → ℝ≥0) :
    Continuous (multimarginalBarycenterCost (H := H) w) :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul
    (((continuous_apply i).sub (continuous_hilbertBarycentricMap w)).norm.pow 2)

omit [InnerProductSpace ℝ H] [Fintype I] in
private lemma isTightMeasureSet_multimarginal [Finite I] (μ : I → ProbabilityMeasure H) :
    IsTightMeasureSet
      {m : Measure (I → H) | ∃ γ : ProbabilityMeasure (I → H),
        (∀ i, γ.map (Function.eval i) = μ i) ∧ (γ : Measure (I → H)) = m} := by
  classical
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  let n : ℕ := m + 1
  have hεn : 0 < ε / (n : ℝ≥0∞) :=
    ENNReal.div_pos hε.ne' (ENNReal.natCast_ne_top n)
  have hsingle : ∀ i : I, ∃ K : Set H, IsCompact K ∧ (μ i : Measure H) Kᶜ ≤ ε / (n : ℝ≥0∞) := by
    intro i
    obtain ⟨K, hK, hKm⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := (μ i : Measure H))) _ hεn
    exact ⟨K, hK, hKm _ rfl⟩
  choose K hK_comp hK_meas using hsingle
  refine ⟨Set.univ.pi K, isCompact_univ_pi hK_comp, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  have hcompl : (Set.univ.pi K)ᶜ ⊆
      ⋃ j : Fin m, (fun y : I → H ↦ y (e.symm j)) ⁻¹' (K (e.symm j))ᶜ := by
    intro y hy
    simp only [mem_compl_iff, mem_univ_pi, not_forall, mem_iUnion, mem_preimage] at hy ⊢
    obtain ⟨i, hi⟩ := hy
    exact ⟨e i, by simpa using hi⟩
  calc
    (γ : Measure (I → H)) (Set.univ.pi K)ᶜ ≤
        (γ : Measure (I → H)) (⋃ j : Fin m, (fun y : I → H ↦ y (e.symm j)) ⁻¹' (K (e.symm j))ᶜ) :=
      measure_mono hcompl
    _ ≤ ∑ j : Fin m, (γ : Measure (I → H)) ((fun y : I → H ↦ y (e.symm j)) ⁻¹' (K (e.symm j))ᶜ) :=
      measure_iUnion_fintype_le _ _
    _ = ∑ j : Fin m, (μ (e.symm j) : Measure H) (K (e.symm j))ᶜ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Measure.map_apply (measurable_pi_apply (e.symm j))
        (hK_comp (e.symm j)).isClosed.measurableSet.compl]
      exact congrArg (fun m : Measure H ↦ m (K (e.symm j))ᶜ)
        (congrArg ProbabilityMeasure.toMeasure (hγ (e.symm j)))
    _ ≤ ∑ _ : Fin m, (ε / (n : ℝ≥0∞)) := Finset.sum_le_sum fun j _ ↦ hK_meas (e.symm j)
    _ = (m : ℝ≥0∞) * (ε / (n : ℝ≥0∞)) := by simp
    _ ≤ (n : ℝ≥0∞) * (ε / (n : ℝ≥0∞)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) zero_le
    _ ≤ ε := ENNReal.mul_div_le

/-- **Agueh–Carlier multimarginal OT equivalence in arbitrary Hilbert spaces (`23.10`).**
In any complete separable real inner-product space `H` (without local compactness) and for any
nonzero nonnegative weights `w : I → ℝ≥0` and laws `μ i ∈ secondMomentProbabilities o`:
1. The multimarginal coupling space `Π(μ)` is nonempty and weakly compact, and the Agueh–Carlier
   multimarginal functional `γ ↦ ∫ ∑ i, w i * ‖y i - ȳ(y)‖² dγ` attains its minimum at `γStar`;
2. The `W₂` barycenter infimum equals the multimarginal OT infimum identically;
3. Pushforward by `hilbertBarycentricMap w` maps `γStar` to a `W₂` barycenter (`[agueh2011]`). -/
@[main_result, cite agueh2011 "Multimarginal OT equivalence for Wasserstein barycenters"
  (relation := generalizes)]
theorem agueh_carlier_multimarginal_equivalence (o : H) (w : I → ℝ≥0) (hw : 0 < ∑ i, w i)
    (μ : I → Measure H) (hμ : ∀ i, μ i ∈ secondMomentProbabilities o) :
    let couplings :=
      {γ : ProbabilityMeasure (I → H) | ∀ i : I, γ.map (Function.eval i) = ⟨μ i, (hμ i).1⟩}
    let J : ProbabilityMeasure (I → H) → ℝ≥0∞ := fun γ ↦
      ∫⁻ y, ENNReal.ofReal (multimarginalBarycenterCost w y) ∂(γ : Measure (I → H))
    ∃ γStar ∈ couplings,
      (∀ γ ∈ couplings, J γStar ≤ J γ) ∧
      (J γStar < ∞) ∧
      let νStar := (γStar : Measure (I → H)).map (hilbertBarycentricMap w)
      IsWassersteinBarycenter o w μ νStar ∧
      wassersteinBarycenterObjective w μ νStar = J γStar := by
  classical
  have : Nonempty H := ⟨o⟩
  intro couplings J
  let μp : I → ProbabilityMeasure H := fun i ↦ ⟨μ i, (hμ i).1⟩
  have hPi_closed : IsClosed couplings := by
    simp only [couplings, Set.ofPred_forall]
    exact isClosed_iInter fun i ↦
      isClosed_eq (ProbabilityMeasure.continuous_map (continuous_apply i)) continuous_const
  have hPi_ne : couplings.Nonempty := by
    have (i : I) : IsProbabilityMeasure (μ i) := (hμ i).1
    let γ₀ : Measure (I → H) := Measure.pi μ
    have : IsProbabilityMeasure γ₀ := inferInstance
    refine ⟨γ₀.toProbabilityMeasure, fun i ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
    change (γ₀.map (Function.eval i)) = μ i
    rw [Measure.pi_map_eval, Finset.prod_eq_one (fun j _ ↦ measure_univ), one_smul]
  have hPi_comp : IsCompact couplings := by
    have hc := isCompact_closure_of_isTightMeasureSet (S := couplings)
      ((isTightMeasureSet_multimarginal μp).subset (by rintro _ ⟨γ, hγ, rfl⟩; exact ⟨γ, hγ, rfl⟩))
    rwa [hPi_closed.closure_eq] at hc
  have hJ_lsc : LowerSemicontinuous J :=
    lowerSemicontinuous_lintegral_probability
      (ENNReal.continuous_ofReal.comp
        (continuous_multimarginalBarycenterCost w)).lowerSemicontinuous
  obtain ⟨γStar, hγStar_mem, hγStar_min⟩ := LowerSemicontinuousOn.exists_isMinOn hPi_ne hPi_comp
    (hJ_lsc.lowerSemicontinuousOn _)
  have hw_real : 0 < ∑ i, (w i : ℝ) := by exact_mod_cast hw
  have hcost_bound : ∀ (y : I → H),
      multimarginalBarycenterCost w y ≤ ∑ i, (w i : ℝ) * dist (y i) o ^ 2 := fun y ↦ by
    have hid := hilbert_variance_identity hw_real o y
    simp only [dist_eq_norm, norm_sub_rev (y _) o] at hid ⊢
    have hnonneg : 0 ≤ (∑ j, (w j : ℝ)) * ‖o - hilbertBarycentricMap w y‖ ^ 2 := by positivity
    linarith [hid, hnonneg]
  have hJ_lt_top : ∀ γ ∈ couplings, J γ < ∞ := fun γ hγ ↦ by
    have hle : J γ ≤ ∑ i, (w i : ℝ≥0∞) * ∫⁻ x, edist x o ^ 2 ∂(μ i) := by
      calc
        J γ ≤ ∫⁻ y, ∑ i, (w i : ℝ≥0∞) * edist (y i) o ^ 2 ∂(γ : Measure (I → H)) := by
          refine lintegral_mono fun y ↦ ?_
          have h1 : ENNReal.ofReal (multimarginalBarycenterCost w y) ≤
              ENNReal.ofReal (∑ i, (w i : ℝ) * dist (y i) o ^ 2) :=
            ENNReal.ofReal_le_ofReal (hcost_bound y)
          refine h1.trans_eq ?_
          rw [ENNReal.ofReal_sum_of_nonneg
            (fun i _ ↦ mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _))]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_pow dist_nonneg, ← edist_dist]
        _ = ∑ i, (w i : ℝ≥0∞) * ∫⁻ y, edist (y i) o ^ 2 ∂(γ : Measure (I → H)) := by
          rw [lintegral_finsetSum _ fun i _ ↦ by fun_prop]
          refine Finset.sum_congr rfl fun i _ ↦ lintegral_const_mul _ (by fun_prop)
        _ = ∑ i, (w i : ℝ≥0∞) * ∫⁻ x, edist x o ^ 2 ∂(μ i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hm : (γ : Measure (I → H)).map (Function.eval i) = μ i :=
            congrArg ProbabilityMeasure.toMeasure (hγ i)
          rw [← hm, lintegral_map (by fun_prop) (measurable_pi_apply i)]
    exact hle.trans_lt (ENNReal.sum_lt_top.mpr fun i _ ↦
      ENNReal.mul_lt_top ENNReal.coe_lt_top (hμ i).2)
  let νStar : Measure H := (γStar : Measure (I → H)).map (hilbertBarycentricMap w)
  have hνStar_prob : IsProbabilityMeasure νStar :=
    ⟨by rw [Measure.map_apply (continuous_hilbertBarycentricMap w).measurable .univ,
      preimage_univ, measure_univ]⟩
  have hνStar_upper : wassersteinBarycenterObjective w μ νStar ≤ J γStar := by
    calc
      wassersteinBarycenterObjective w μ νStar =
          ∑ i, (w i : ℝ≥0∞) * wassersteinTwoCost νStar (μ i) := rfl
      _ ≤ ∑ i, (w i : ℝ≥0∞) *
            ∫⁻ y, edist (hilbertBarycentricMap w y) (y i) ^ 2 ∂(γStar : Measure (I → H)) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ zero_le
        let πi : Measure (H × H) :=
          (γStar : Measure (I → H)).map (fun y ↦ (hilbertBarycentricMap w y, y i))
        have hm_i : Measurable (fun y : I → H ↦ (hilbertBarycentricMap w y, y i)) :=
          (continuous_hilbertBarycentricMap w).measurable.prodMk (measurable_pi_apply i)
        have hπi : IsCoupling πi νStar (μ i) := by
          constructor
          · rw [Measure.map_map measurable_fst hm_i]; rfl
          · rw [Measure.map_map measurable_snd hm_i]
            exact congrArg ProbabilityMeasure.toMeasure (hγStar_mem i)
        exact (wassersteinTwoCost_le_lintegral hπi).trans_eq
          (lintegral_map (by fun_prop) hm_i)
      _ = J γStar := by
        have h_term (i : I) :
            (w i : ℝ≥0∞) * ∫⁻ y, edist (hilbertBarycentricMap w y) (y i) ^ 2
              ∂(γStar : Measure (I → H)) =
            ∫⁻ y, (w i : ℝ≥0∞) * edist (hilbertBarycentricMap w y) (y i) ^ 2
              ∂(γStar : Measure (I → H)) :=
          (lintegral_const_mul _
            (((continuous_hilbertBarycentricMap w).measurable.edist
              (measurable_pi_apply i)).pow_const 2)).symm
        simp_rw [h_term]
        rw [← lintegral_finsetSum _ fun i _ ↦
          (((continuous_hilbertBarycentricMap w).measurable.edist
            (measurable_pi_apply i)).pow_const 2).const_mul _]
        congr 1
        ext y
        simp only [multimarginalBarycenterCost, ENNReal.ofReal_sum_of_nonneg
          (fun i _ ↦ mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)),
          ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
          edist_dist, dist_eq_norm, norm_sub_rev (hilbertBarycentricMap w y),
          ENNReal.ofReal_pow (norm_nonneg _)]
  have hνStar_mom : νStar ∈ secondMomentProbabilities o := by
    refine ⟨hνStar_prob, ?_⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : I, 0 < w i₀ := by
      by_contra h
      push Not at h
      have h0 : ∀ i, w i = 0 := fun i ↦ le_antisymm (h i) zero_le
      simp [h0] at hw
    have hw0_pos : (0 : ℝ≥0∞) < w i₀ := ENNReal.coe_pos.mpr hi₀
    have hcost_lt : wassersteinTwoCost νStar (μ i₀) < ∞ := by
      have hdiv : wassersteinTwoCost νStar (μ i₀) ≤ J γStar / w i₀ :=
        ENNReal.le_div_iff_mul_le (Or.inl hw0_pos.ne') (Or.inl ENNReal.coe_ne_top) |>.mpr
          (by rw [mul_comm]; exact (Finset.single_le_sum (fun j _ ↦ zero_le)
            (Finset.mem_univ i₀)).trans hνStar_upper)
      exact hdiv.trans_lt (ENNReal.div_lt_top (hJ_lt_top γStar hγStar_mem).ne hw0_pos.ne')
    let C := fun p : H × H ↦ edist p.1 p.2 ^ 2
    let Γi := optimalProbabilityCoupling νStar.toProbabilityMeasure ⟨μ i₀, (hμ i₀).1⟩ C
      ((by fun_prop : Continuous C).lowerSemicontinuous)
    have hΓi := isCoupling_optimalProbabilityCoupling νStar.toProbabilityMeasure
      ⟨μ i₀, (hμ i₀).1⟩ C ((by fun_prop : Continuous C).lowerSemicontinuous)
    have hΓi_cost : ∫⁻ p, edist p.1 p.2 ^ 2 ∂(Γi : Measure (H × H)) < ∞ := by
      have h_eq := optimalProbabilityCoupling_cost_eq_iInf νStar.toProbabilityMeasure
        ⟨μ i₀, (hμ i₀).1⟩ C ((by fun_prop : Continuous C).lowerSemicontinuous)
      change ∫⁻ p, C p ∂(Γi : Measure (H × H)) < ∞
      rw [h_eq]
      exact hcost_lt
    exact (secondMoment_fst_le_of_coupling o hΓi).trans_lt
      (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) hΓi_cost,
        ENNReal.mul_lt_top (by norm_num) (hμ i₀).2⟩)
  have hlower_bound : ∀ ρ ∈ secondMomentProbabilities o,
      J γStar ≤ wassersteinBarycenterObjective w μ ρ := by
    intro ρ hρ
    have : IsProbabilityMeasure ρ := hρ.1
    let C := fun p : H × H ↦ edist p.1 p.2 ^ 2
    have hC : LowerSemicontinuous C := (by fun_prop : Continuous C).lowerSemicontinuous
    let ρp : ProbabilityMeasure H := ⟨ρ, hρ.1⟩
    let π := fun i ↦ (optimalProbabilityCoupling ρp ⟨μ i, (hμ i).1⟩ C hC : Measure (H × H))
    have hπ (i : I) : IsCoupling (π i) ρ (μ i) :=
      isCoupling_optimalProbabilityCoupling ρp ⟨μ i, (hμ i).1⟩ C hC
    have hπ_cost (i : I) : (∫⁻ p, edist p.1 p.2 ^ 2 ∂(π i)) = wassersteinTwoCost ρ (μ i) :=
      optimalProbabilityCoupling_cost_eq_iInf ρp ⟨μ i, (hμ i).1⟩ C hC
    obtain ⟨Γ, hΓ_prob, hΓ_fst, hΓ_pair⟩ := exists_fintype_gluing_over_first ρ μ π hπ
    let γ : ProbabilityMeasure (I → H) := ⟨Γ.map Prod.snd,
      ⟨by rw [Measure.map_apply measurable_snd .univ, preimage_univ, measure_univ]⟩⟩
    have hγ_mem : γ ∈ couplings := fun i ↦ ProbabilityMeasure.toMeasure_injective (by
      change (Γ.map Prod.snd).map (Function.eval i) = μ i
      rw [Measure.map_map (measurable_pi_apply i) measurable_snd,
        ← (hπ i).map_snd, ← hΓ_pair i, Measure.map_map measurable_snd (by fun_prop)]
      rfl)
    have hJγ_le : J γ ≤ ∫⁻ q : H × (I → H),
        ∑ i, (w i : ℝ≥0∞) * edist q.1 (q.2 i) ^ 2 ∂Γ := by
      calc
        J γ = ∫⁻ q : H × (I → H), ENNReal.ofReal (multimarginalBarycenterCost w q.2) ∂Γ :=
          lintegral_map
            (ENNReal.continuous_ofReal.comp (continuous_multimarginalBarycenterCost w)).measurable
            measurable_snd
        _ ≤ ∫⁻ q : H × (I → H), ENNReal.ofReal (∑ i, (w i : ℝ) * ‖q.1 - q.2 i‖ ^ 2) ∂Γ := by
          refine lintegral_mono fun q ↦ ENNReal.ofReal_le_ofReal ?_
          have hid := hilbert_variance_identity hw_real q.1 q.2
          have hnn : 0 ≤ (∑ j, (w j : ℝ)) * ‖q.1 - hilbertBarycentricMap w q.2‖ ^ 2 := by positivity
          linarith [hid, hnn]
        _ = ∫⁻ q : H × (I → H), ∑ i, (w i : ℝ≥0∞) * edist q.1 (q.2 i) ^ 2 ∂Γ := by
          congr 1
          ext q
          rw [ENNReal.ofReal_sum_of_nonneg
            (fun i _ ↦ mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _))]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_pow (norm_nonneg _), ← dist_eq_norm, ← edist_dist]
    calc
      J γStar ≤ J γ := hγStar_min hγ_mem
      _ ≤ ∫⁻ q : H × (I → H), ∑ i, (w i : ℝ≥0∞) * edist q.1 (q.2 i) ^ 2 ∂Γ := hJγ_le
      _ = ∑ i, (w i : ℝ≥0∞) * ∫⁻ q : H × (I → H), edist q.1 (q.2 i) ^ 2 ∂Γ := by
        rw [lintegral_finsetSum _ fun i _ ↦ by fun_prop]
        refine Finset.sum_congr rfl fun i _ ↦ lintegral_const_mul _ (by fun_prop)
      _ = ∑ i, (w i : ℝ≥0∞) * ∫⁻ p : H × H, edist p.1 p.2 ^ 2 ∂(π i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← hΓ_pair i, lintegral_map (by fun_prop) (by fun_prop)]
      _ = wassersteinBarycenterObjective w μ ρ := by
        simp [wassersteinBarycenterObjective, hπ_cost]
  refine ⟨γStar, hγStar_mem, hγStar_min, hJ_lt_top γStar hγStar_mem,
    ⟨hμ, hνStar_mom, fun ρ hρ ↦ hνStar_upper.trans (hlower_bound ρ hρ)⟩,
    le_antisymm hνStar_upper (hlower_bound νStar hνStar_mom)⟩

/-- **Existence of `W₂` barycenters in arbitrary separable real Hilbert spaces (`23.10`).**
Without local compactness (`[ProperSpace H]` not assumed), every finite weighted family of laws
in `secondMomentProbabilities o` over a complete separable real inner-product space `H` admits
an `IsWassersteinBarycenter` with finite objective (`[agueh2011]`). -/
@[main_result, cite agueh2011 "Existence of Wasserstein barycenters in Hilbert spaces"
  (relation := generalizes)]
theorem exists_wasserstein_barycenter_hilbert (o : H) (w : I → ℝ≥0) (μ : I → Measure H)
    (hμ : ∀ i, μ i ∈ secondMomentProbabilities o) :
    ∃ ν : Measure H, IsWassersteinBarycenter o w μ ν ∧
      wassersteinBarycenterObjective w μ ν < ∞ := by
  classical
  by_cases hw : 0 < ∑ i, w i
  · obtain ⟨γStar, _, _, hJ_lt, hbar, heq⟩ :=
      agueh_carlier_multimarginal_equivalence o w hw μ hμ
    exact ⟨_, hbar, heq.symm ▸ hJ_lt⟩
  · push Not at hw
    have hw0 : ∀ i : I, w i = 0 := fun i ↦ by
      have hle : w i ≤ ∑ j, w j := Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i)
      exact le_antisymm (hle.trans hw) zero_le
    refine ⟨Measure.dirac o, ⟨hμ, ⟨inferInstance, ?_⟩, fun ρ _ ↦ ?_⟩, ?_⟩
    · rw [lintegral_dirac' _ (by fun_prop)]; simp
    · simp [wassersteinBarycenterObjective, hw0]
    · simp [wassersteinBarycenterObjective, hw0]

end HilbertMultimarginal

section Uniqueness

variable {X I : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype I]

omit [MetricSpace X] [BorelSpace X] in
private lemma coupling_snd_eq_map_of_ae_graph {p q : Measure X} {π : Measure (X × X)}
    (hπ : IsCoupling π p q) {T : X → X} (hTm : Measurable T)
    (hae : ∀ᵐ z ∂π, z.2 = T z.1) :
    q = p.map T := by
  calc
    q = π.map Prod.snd := hπ.map_snd.symm
    _ = π.map (fun z : X × X ↦ T z.1) := by
      refine Measure.map_congr ?_
      filter_upwards [hae] with z hz
      exact hz
    _ = (π.map Prod.fst).map T := (Measure.map_map hTm measurable_fst).symm
    _ = p.map T := by rw [hπ.map_fst]

/-- **Uniqueness of Wasserstein barycenters under a deterministic optimal map marginal (`23.10`).**
On any Borel metric space `X`, if a positive-weight marginal `μ i₀` (`w i₀ > 0`) has the property
that for every second-moment target `ρ ∈ secondMomentProbabilities o`, every `W₂`-optimal coupling
of `(μ i₀, ρ)` concentrates `a.e.` on the graph `{(x, T x)}` of a measurable map `T : X → X`,
then any two `IsWassersteinBarycenter o w μ` measures coincide (`[agueh2011]`). -/
@[main_result, cite agueh2011 "Uniqueness of Wasserstein barycenters via unique optimal maps"
  (relation := generalizes)]
theorem wasserstein_barycenter_unique_of_unique_map (o : X) (w : I → ℝ≥0) (μ : I → Measure X)
    {i₀ : I} (hi₀ : 0 < w i₀)
    (hdet : ∀ ρ ∈ secondMomentProbabilities o, ∀ π : Measure (X × X),
      IsCoupling π (μ i₀) ρ →
      (∫⁻ p, edist p.1 p.2 ^ 2 ∂π) = wassersteinTwoCost (μ i₀) ρ →
      ∃ T : X → X, Measurable T ∧ ∀ᵐ p ∂π, p.2 = T p.1)
    {ν₁ ν₂ : Measure X}
    (h₁ : IsWassersteinBarycenter o w μ ν₁) (h₂ : IsWassersteinBarycenter o w μ ν₂)
    [CompleteSpace X] [SecondCountableTopology X] :
    ν₁ = ν₂ := by
  classical
  have hμ := h₁.1
  let ν : Measure X := (1 / 2 : ℝ≥0∞) • ν₁ + (1 / 2 : ℝ≥0∞) • ν₂
  have hν_prob : IsProbabilityMeasure ν := by
    constructor
    simp only [ν, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := h₁.2.1.1
    have := h₂.2.1.1
    simp [measure_univ, ENNReal.inv_two_add_inv_two]
  have hν_mom : ν ∈ secondMomentProbabilities o := by
    refine ⟨hν_prob, ?_⟩
    simp only [ν]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) (h₁.2.1.2),
      ENNReal.mul_lt_top (by norm_num) (h₂.2.1.2)⟩
  let C := fun p : X × X ↦ edist p.1 p.2 ^ 2
  have hC : LowerSemicontinuous C := (by fun_prop : Continuous C).lowerSemicontinuous
  let π₁ : I → Measure (X × X) := fun i ↦
    (optimalProbabilityCoupling ⟨μ i, (hμ i).1⟩ ⟨ν₁, h₁.2.1.1⟩ C hC : Measure (X × X))
  let π₂ : I → Measure (X × X) := fun i ↦
    (optimalProbabilityCoupling ⟨μ i, (hμ i).1⟩ ⟨ν₂, h₂.2.1.1⟩ C hC : Measure (X × X))
  have hπ₁ (i : I) : IsCoupling (π₁ i) (μ i) ν₁ :=
    isCoupling_optimalProbabilityCoupling ⟨μ i, (hμ i).1⟩ ⟨ν₁, h₁.2.1.1⟩ C hC
  have hπ₂ (i : I) : IsCoupling (π₂ i) (μ i) ν₂ :=
    isCoupling_optimalProbabilityCoupling ⟨μ i, (hμ i).1⟩ ⟨ν₂, h₂.2.1.1⟩ C hC
  have hcost₁ (i : I) : (∫⁻ p, edist p.1 p.2 ^ 2 ∂(π₁ i)) = wassersteinTwoCost ν₁ (μ i) := by
    change ∫⁻ p, C p ∂(π₁ i) = _
    rw [optimalProbabilityCoupling_cost_eq_iInf ⟨μ i, (hμ i).1⟩ ⟨ν₁, h₁.2.1.1⟩ C hC]
    change wassersteinTwoCost (μ i) ν₁ = wassersteinTwoCost ν₁ (μ i)
    exact wassersteinTwoCost_comm _ _
  have hcost₂ (i : I) : (∫⁻ p, edist p.1 p.2 ^ 2 ∂(π₂ i)) = wassersteinTwoCost ν₂ (μ i) := by
    change ∫⁻ p, C p ∂(π₂ i) = _
    rw [optimalProbabilityCoupling_cost_eq_iInf ⟨μ i, (hμ i).1⟩ ⟨ν₂, h₂.2.1.1⟩ C hC]
    change wassersteinTwoCost (μ i) ν₂ = wassersteinTwoCost ν₂ (μ i)
    exact wassersteinTwoCost_comm _ _
  let π : I → Measure (X × X) := fun i ↦ (1 / 2 : ℝ≥0∞) • π₁ i + (1 / 2 : ℝ≥0∞) • π₂ i
  have hπ (i : I) : IsCoupling (π i) (μ i) ν := by
    constructor
    · ext s hs
      rw [Measure.map_apply measurable_fst hs]
      dsimp only [π]
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
        ← Measure.map_apply measurable_fst hs, ← Measure.map_apply measurable_fst hs,
        (hπ₁ i).map_fst, (hπ₂ i).map_fst, ← add_mul, one_div, ENNReal.inv_two_add_inv_two, one_mul]
    · ext s hs
      rw [Measure.map_apply measurable_snd hs]
      dsimp only [π, ν]
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        ← Measure.map_apply measurable_snd hs, ← Measure.map_apply measurable_snd hs,
        (hπ₁ i).map_snd, (hπ₂ i).map_snd]
  have hcost_le (i : I) : wassersteinTwoCost ν (μ i) ≤
      (1 / 2 : ℝ≥0∞) * wassersteinTwoCost ν₁ (μ i) +
        (1 / 2 : ℝ≥0∞) * wassersteinTwoCost ν₂ (μ i) := by
    calc
      wassersteinTwoCost ν (μ i) = wassersteinTwoCost (μ i) ν := wassersteinTwoCost_comm _ _
      _ ≤ ∫⁻ p, edist p.1 p.2 ^ 2 ∂(π i) := wassersteinTwoCost_le_lintegral (hπ i)
      _ = (1 / 2 : ℝ≥0∞) * wassersteinTwoCost ν₁ (μ i) +
            (1 / 2 : ℝ≥0∞) * wassersteinTwoCost ν₂ (μ i) := by
        simp only [π, lintegral_add_measure, lintegral_smul_measure, hcost₁ i, hcost₂ i,
          smul_eq_mul]
  have hM_eq : wassersteinBarycenterObjective w μ ν₁ = wassersteinBarycenterObjective w μ ν₂ :=
    le_antisymm (h₁.2.2 ν₂ h₂.2.1) (h₂.2.2 ν₁ h₁.2.1)
  have hM_lt : wassersteinBarycenterObjective w μ ν₁ < ∞ := by
    have := h₁.2.1.1
    have (i : I) := (hμ i).1
    exact ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.mul_lt_top ENNReal.coe_lt_top
      (wassersteinTwoCost_lt_top o h₁.2.1.2 (hμ i).2)
  have h_half_eq : (∑ i : I, (w i : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * wassersteinTwoCost ν₁ (μ i) +
        (1 / 2 : ℝ≥0∞) * wassersteinTwoCost ν₂ (μ i))) =
      wassersteinBarycenterObjective w μ ν₁ := by
    simp only [mul_add, Finset.sum_add_distrib]
    have hm1 : (∑ i : I, (w i : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * wassersteinTwoCost ν₁ (μ i))) =
        (1 / 2 : ℝ≥0∞) * wassersteinBarycenterObjective w μ ν₁ := by
      simp_rw [mul_left_comm (w _ : ℝ≥0∞) (1 / 2 : ℝ≥0∞), ← Finset.mul_sum]; rfl
    have hm2 : (∑ i : I, (w i : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * wassersteinTwoCost ν₂ (μ i))) =
        (1 / 2 : ℝ≥0∞) * wassersteinBarycenterObjective w μ ν₂ := by
      simp_rw [mul_left_comm (w _ : ℝ≥0∞) (1 / 2 : ℝ≥0∞), ← Finset.mul_sum]; rfl
    rw [hm1, hm2, ← hM_eq, ← mul_add, ← two_mul]
    have h2 : (1 / 2 : ℝ≥0∞) * (2 * wassersteinBarycenterObjective w μ ν₁) =
        wassersteinBarycenterObjective w μ ν₁ := by
      rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    exact h2
  have h_opt_all : wassersteinBarycenterObjective w μ ν =
      ∑ i, (w i : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * wassersteinTwoCost ν₁ (μ i) +
        (1 / 2 : ℝ≥0∞) * wassersteinTwoCost ν₂ (μ i)) := by
    refine le_antisymm (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcost_le i) zero_le)
      ?_
    rw [h_half_eq]
    exact h₁.2.2 ν hν_mom
  have hi₀_eq : wassersteinTwoCost ν (μ i₀) =
      (1 / 2 : ℝ≥0∞) * wassersteinTwoCost ν₁ (μ i₀) +
        (1 / 2 : ℝ≥0∞) * wassersteinTwoCost ν₂ (μ i₀) := by
    have hsum_split : ∀ i ∈ Finset.univ,
        (w i : ℝ≥0∞) * wassersteinTwoCost ν (μ i) ≤
          (w i : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * wassersteinTwoCost ν₁ (μ i) +
            (1 / 2 : ℝ≥0∞) * wassersteinTwoCost ν₂ (μ i)) := fun i _ ↦
      mul_le_mul_of_nonneg_left (hcost_le i) zero_le
    have hterm_eq : (w i₀ : ℝ≥0∞) * wassersteinTwoCost ν (μ i₀) =
        (w i₀ : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * wassersteinTwoCost ν₁ (μ i₀) +
          (1 / 2 : ℝ≥0∞) * wassersteinTwoCost ν₂ (μ i₀)) := by
      refine le_antisymm (hsum_split i₀ (Finset.mem_univ i₀)) ?_
      by_contra hlt
      have hstrict : (w i₀ : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * wassersteinTwoCost ν₁ (μ i₀) +
          (1 / 2 : ℝ≥0∞) * wassersteinTwoCost ν₂ (μ i₀)) >
          (w i₀ : ℝ≥0∞) * wassersteinTwoCost ν (μ i₀) := not_le.mp hlt
      have hrest : ∑ i ∈ Finset.univ.erase i₀, (w i : ℝ≥0∞) * wassersteinTwoCost ν (μ i) ≤
          ∑ i ∈ Finset.univ.erase i₀, (w i : ℝ≥0∞) *
            ((1 / 2 : ℝ≥0∞) * wassersteinTwoCost ν₁ (μ i) +
              (1 / 2 : ℝ≥0∞) * wassersteinTwoCost ν₂ (μ i)) :=
        Finset.sum_le_sum fun i hi ↦ hsum_split i (Finset.mem_univ i)
      have hlt_sum := ENNReal.add_lt_add_of_lt_of_le ?_ hstrict hrest
      · have hL_eq : ↑(w i₀) * wassersteinTwoCost ν (μ i₀) +
            ∑ i ∈ Finset.univ.erase i₀, ↑(w i) * wassersteinTwoCost ν (μ i) =
            wassersteinBarycenterObjective w μ ν :=
          Finset.add_sum_erase Finset.univ (fun i ↦ ↑(w i) * wassersteinTwoCost ν (μ i))
            (Finset.mem_univ i₀)
        have hR_eq : ↑(w i₀) * (1 / 2 * wassersteinTwoCost ν₁ (μ i₀) +
              1 / 2 * wassersteinTwoCost ν₂ (μ i₀)) +
            ∑ i ∈ Finset.univ.erase i₀, ↑(w i) *
              (1 / 2 * wassersteinTwoCost ν₁ (μ i) + 1 / 2 * wassersteinTwoCost ν₂ (μ i)) =
            ∑ i, ↑(w i) * (1 / 2 * wassersteinTwoCost ν₁ (μ i) +
              1 / 2 * wassersteinTwoCost ν₂ (μ i)) :=
          Finset.add_sum_erase Finset.univ
            (fun i ↦ ↑(w i) * (1 / 2 * wassersteinTwoCost ν₁ (μ i) +
              1 / 2 * wassersteinTwoCost ν₂ (μ i))) (Finset.mem_univ i₀)
        rw [hL_eq, hR_eq] at hlt_sum
        exact hlt_sum.ne h_opt_all
      · refine ne_top_of_le_ne_top hM_lt.ne ?_
        calc
          ∑ i ∈ Finset.univ.erase i₀, (w i : ℝ≥0∞) * wassersteinTwoCost ν (μ i) ≤
              ∑ i ∈ Finset.univ, (w i : ℝ≥0∞) * wassersteinTwoCost ν (μ i) :=
            Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
          _ = wassersteinBarycenterObjective w μ ν := rfl
          _ = wassersteinBarycenterObjective w μ ν₁ := h_opt_all.trans h_half_eq
    have hw0_pos : (0 : ℝ≥0∞) < w i₀ := ENNReal.coe_pos.mpr hi₀
    exact (ENNReal.mul_right_inj hw0_pos.ne' ENNReal.coe_ne_top).mp hterm_eq
  have hpi₀_opt : (∫⁻ p, edist p.1 p.2 ^ 2 ∂(π i₀)) = wassersteinTwoCost (μ i₀) ν := by
    rw [wassersteinTwoCost_comm, hi₀_eq]
    simp only [π, lintegral_add_measure, lintegral_smul_measure, hcost₁ i₀, hcost₂ i₀, smul_eq_mul]
  obtain ⟨T, hTm, hae⟩ := hdet ν hν_mom (π i₀) (hπ i₀) hpi₀_opt
  have hnull : π i₀ {p | p.2 ≠ T p.1} = 0 := ae_iff.mp hae
  have hae₁ : ∀ᵐ p ∂(π₁ i₀), p.2 = T p.1 := by
    refine ae_iff.mpr (le_antisymm ?_ zero_le)
    have hsm : (1 / 2 : ℝ≥0∞) * π₁ i₀ {p | p.2 ≠ T p.1} ≤ π i₀ {p | p.2 ≠ T p.1} := by
      simp only [π, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact le_self_add
    rw [hnull, nonpos_iff_eq_zero, mul_eq_zero] at hsm
    rcases hsm with hhalf | hzero
    · exfalso; revert hhalf; norm_num
    · exact hzero.le
  have hae₂ : ∀ᵐ p ∂(π₂ i₀), p.2 = T p.1 := by
    refine ae_iff.mpr (le_antisymm ?_ zero_le)
    have hsm : (1 / 2 : ℝ≥0∞) * π₂ i₀ {p | p.2 ≠ T p.1} ≤ π i₀ {p | p.2 ≠ T p.1} := by
      simp only [π, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact le_add_self
    rw [hnull, nonpos_iff_eq_zero, mul_eq_zero] at hsm
    rcases hsm with hhalf | hzero
    · exfalso; revert hhalf; norm_num
    · exact hzero.le
  rw [coupling_snd_eq_map_of_ae_graph (hπ₁ i₀) hTm hae₁,
    coupling_snd_eq_map_of_ae_graph (hπ₂ i₀) hTm hae₂]

end Uniqueness

end OptimizationDynamics
