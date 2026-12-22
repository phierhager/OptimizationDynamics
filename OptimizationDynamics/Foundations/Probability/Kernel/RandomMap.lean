/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.Probability.Kernel.Feller
public import OptimizationDynamics.Foundations.Probability.Wasserstein.Basic
import OptimizationDynamics.Foundations.Probability.Kernel.Coupling

/-! # Original random updates and their synchronous couplings

An original measurable update map and a fixed noise probability construct both
the state transition and the joint transition that uses the same noise for two
initial states. Original statewise Lipschitz bounds derive the expected-distance
contraction, rather than requiring a supplied coupling certificate.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Filter Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ProbabilityTheory.Kernel

variable {S T N : Type*} [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace N]

/-- Apply the original map after sampling a fresh noise with the prescribed law. -/
noncomputable def randomMap (ν : ProbabilityMeasure N) (F : S × N → T) : Kernel S T :=
  (Kernel.id ×ₖ Kernel.const S (ν : Measure N)).map F

theorem randomMap_apply (ν : ProbabilityMeasure N) {F : S × N → T} (hF : Measurable F) (x : S) :
    randomMap ν F x = (ν : Measure N).map (fun ξ ↦ F (x, ξ)) := by
  rw [randomMap, Kernel.map_apply _ hF, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hF measurable_prodMk_left]
  rfl

theorem isMarkovKernel_randomMap (ν : ProbabilityMeasure N) {F : S × N → T}
    (hF : Measurable F) : IsMarkovKernel (randomMap ν F) :=
  IsMarkovKernel.map _ hF

/-- Original statewise continuity gives weakly continuous rows, for arbitrary
noise probabilities. Only joint measurability is needed in the noise variable. -/
theorem continuous_randomMap [TopologicalSpace S] [FirstCountableTopology S]
    [TopologicalSpace T] [OpensMeasurableSpace T]
    (ν : ProbabilityMeasure N) {F : S × N → T} (hF : Measurable F)
    (hcont : ∀ ξ, Continuous (fun x ↦ F (x, ξ))) :
    letI := isMarkovKernel_randomMap ν hF
    Continuous (fun x ↦ (randomMap ν F x).toProbabilityMeasure) := by
  have := isMarkovKernel_randomMap ν hF
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro g
  have heq (x : S) : ∫ y, g y ∂(randomMap ν F x).toProbabilityMeasure =
      ∫ ξ, g (F (x, ξ)) ∂(ν : Measure N) := by
    change ∫ y, g y ∂randomMap ν F x = _
    rw [randomMap_apply ν hF]
    exact integral_map_of_stronglyMeasurable
      (hF.comp (measurable_const.prodMk measurable_id)) g.continuous.stronglyMeasurable
  simp_rw [heq]
  exact continuous_of_dominated
    (fun x ↦ (g.continuous.stronglyMeasurable.comp_measurable
      (hF.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
    (fun x ↦ .of_forall fun ξ ↦ g.norm_coe_le_norm (F (x, ξ)))
    (integrable_const ‖g‖) (.of_forall fun ξ ↦ g.continuous.comp (hcont ξ))

/-- The actual joint update uses one common original noise sample. -/
noncomputable def synchronousKernel (ν : ProbabilityMeasure N) (F : S × N → T) :
    Kernel (S × S) (T × T) := randomMap ν (fun p ↦ (F (p.1.1, p.2), F (p.1.2, p.2)))

theorem isMarkovKernel_synchronousKernel (ν : ProbabilityMeasure N) {F : S × N → T}
    (hF : Measurable F) : IsMarkovKernel (synchronousKernel ν F) :=
  isMarkovKernel_randomMap ν ((hF.comp (by fun_prop)).prodMk (hF.comp (by fun_prop)))

/-- The synchronous update has exactly the original transition in each coordinate. -/
theorem isCoupling_synchronousKernel (ν : ProbabilityMeasure N) {F : S × N → T}
    (hF : Measurable F) (p : S × S) :
    IsCoupling (synchronousKernel ν F p) (randomMap ν F p.1) (randomMap ν F p.2) := by
  have hm : Measurable (fun z : (S × S) × N ↦ (F (z.1.1, z.2), F (z.1.2, z.2))) :=
    (hF.comp (by fun_prop)).prodMk (hF.comp (by fun_prop))
  rw [synchronousKernel, randomMap_apply ν hm, randomMap_apply ν hF,
    randomMap_apply ν hF]
  have hp : Measurable (fun ξ ↦ (F (p.1, ξ), F (p.2, ξ))) :=
    (hF.comp (measurable_const.prodMk measurable_id)).prodMk
      (hF.comp (measurable_const.prodMk measurable_id))
  constructor
  · rw [Measure.map_map measurable_fst hp]
    rfl
  · rw [Measure.map_map measurable_snd hp]
    rfl

variable [PseudoMetricSpace S] [OpensMeasurableSpace S]

/-- Original statewise Lipschitz updates give an additive distance drift from
the original noise displacement at a single anchor. -/
theorem lintegral_edist_randomMap_le (ν : ProbabilityMeasure N) {F : S × N → S}
    (hF : Measurable F) (q : ℝ≥0) (hq : ∀ ξ, LipschitzWith q (fun x ↦ F (x, ξ))) (x o : S) :
    ∫⁻ y, edist y o ∂randomMap ν F x ≤ q * edist x o +
      ∫⁻ ξ, edist (F (o, ξ)) o ∂(ν : Measure N) := by
  have hm : Measurable (fun ξ ↦ F (x, ξ)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  rw [randomMap_apply ν hF, MeasureTheory.lintegral_map (by fun_prop) hm]
  calc
    _ ≤ ∫⁻ ξ, q * edist x o + edist (F (o, ξ)) o ∂(ν : Measure N) :=
      lintegral_mono (fun ξ ↦ (edist_triangle _ (F (o, ξ)) _).trans
        (add_le_add ((hq ξ).edist_le_mul x o) le_rfl))
    _ = _ := by
      rw [lintegral_add_left measurable_const, MeasureTheory.lintegral_const]
      simp

variable [SecondCountableTopology S]

/-- A statewise Lipschitz original update contracts the actual synchronous row
cost, for every original noise probability. -/
theorem lintegral_edist_synchronousKernel_le (ν : ProbabilityMeasure N) {F : S × N → S}
    (hF : Measurable F) (q : ℝ≥0) (hq : ∀ ξ, LipschitzWith q (fun x ↦ F (x, ξ))) (p : S × S) :
    ∫⁻ z, edist z.1 z.2 ∂synchronousKernel ν F p ≤ q * edist p.1 p.2 := by
  have hm : Measurable (fun z : (S × S) × N ↦ (F (z.1.1, z.2), F (z.1.2, z.2))) :=
    (hF.comp (by fun_prop)).prodMk (hF.comp (by fun_prop))
  have hp : Measurable (fun ξ ↦ (F (p.1, ξ), F (p.2, ξ))) :=
    (hF.comp (measurable_const.prodMk measurable_id)).prodMk
      (hF.comp (measurable_const.prodMk measurable_id))
  rw [synchronousKernel, randomMap_apply ν hm, MeasureTheory.lintegral_map (by fun_prop) hp]
  calc
    _ ≤ ∫⁻ _ξ : N, q * edist p.1 p.2 ∂(ν : Measure N) :=
      lintegral_mono (fun ξ ↦ (hq ξ).edist_le_mul _ _)
    _ = _ := by simp

/-- Original measurable statewise Lipschitz updates directly contract the actual
Markov-law iterates. Both the transition and its coupling are constructed here. -/
@[main_result, folklore]
theorem randomMap_wasserstein_iterate_bound (ν : ProbabilityMeasure N) {F : S × N → S}
    (hF : Measurable F) (q : ℝ≥0) (hq : ∀ ξ, LipschitzWith q (fun x ↦ F (x, ξ)))
    (μ₀ μ₁ : ProbabilityMeasure S) (n : ℕ) :
    letI := isMarkovKernel_randomMap ν hF
    wassersteinOneEDist ((probabilityPush (randomMap ν F))^[n] μ₀ : Measure S)
      ((probabilityPush (randomMap ν F))^[n] μ₁ : Measure S) ≤
      (q : ℝ≥0∞) ^ n * wassersteinOneEDist (μ₀ : Measure S) (μ₁ : Measure S) := by
  have := isMarkovKernel_randomMap ν hF
  have := isMarkovKernel_synchronousKernel ν hF
  exact coupling_wasserstein_iterate_bound _ (synchronousKernel ν F)
    (isCoupling_synchronousKernel ν hF) q (lintegral_edist_synchronousKernel_le ν hF q hq) μ₀ μ₁ n

end ProbabilityTheory.Kernel
