/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.OneComplete
public import OptimizationDynamics.Foundations.Probability.Kernel.RandomMap
import OptimizationDynamics.Foundations.Probability.Kernel.Coupling
import OptimizationDynamics.Foundations.Probability.Wasserstein.Compact
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import OptimizationDynamics.Foundations.Probability.Kernel.Trajectory
public import Mathlib.Topology.MetricSpace.Contracting
import OptimizationDynamics.Meta.Provenance

/-!
# Actual discrete McKean–Vlasov random updates

An original measurable update depends on both the state and its current law.
Original state/law Lipschitz bounds and one anchor noise moment derive moment
preservation and a nonlinear W1 law map. Native Ionescu–Tulcea constructs its
actual self-consistent trajectories. Strict combined contraction and the proved
W1 completeness construct a unique nonlinear stationary law and convergence.
No law update, path, output moment, stationary probability or contraction of
probability laws is supplied as a certificate.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Function Topology Finset Preorder
open scoped ENNReal NNReal
namespace OptimizationDynamics
variable {X N : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] [MeasurableSpace N]

/-- Original data for a discrete law-dependent random update on the finite-first-
moment domain. The hypotheses concern the point update and one reference noise
moment, not an already constructed law map or trajectory. -/
structure McKeanVlasovUpdate (o : X) (N : Type*) [MeasurableSpace N] where
  /-- The original noise probability. -/
  noise : ProbabilityMeasure N
  /-- The original update, with the current population law as an argument. -/
  update : WassersteinOneProbability o → X × N → X
  /-- Each frozen-law update is jointly measurable in state and noise. -/
  measurable_update : ∀ μ, Measurable (update μ)
  /-- State sensitivity. -/
  stateLip : ℝ≥0
  /-- Population-law sensitivity. -/
  lawLip : ℝ≥0
  /-- Original pointwise sensitivity in state and current law. -/
  edist_update_le : ∀ (μ ν : WassersteinOneProbability o) (ξ : N) (x y : X),
    edist (update μ (x, ξ)) (update ν (y, ξ)) ≤
      stateLip * edist x y + lawLip * edist μ ν
  /-- Only one original reference-law/reference-state noise moment is assumed. -/
  noiseMoment_lt_top : (∫⁻ ξ, edist (update (WassersteinOneProbability.dirac o o) (o, ξ)) o
    ∂(noise : Measure N)) < ∞

namespace McKeanVlasovUpdate

section Raw
variable (o : X) (σ : ProbabilityMeasure N) (F : WassersteinOneProbability o → X × N → X)
  (hF : ∀ μ, Measurable (F μ))

private def rawLawUpdate (μ : WassersteinOneProbability o) : ProbabilityMeasure X :=
  let : IsMarkovKernel (Kernel.randomMap σ (F μ)) := Kernel.isMarkovKernel_randomMap σ (hF μ)
  Kernel.probabilityPush (Kernel.randomMap σ (F μ)) μ.toProbabilityMeasure

private def rawCrossKernel (μ ν : WassersteinOneProbability o) : Kernel (X × X) (X × X) :=
  Kernel.randomMap σ (fun p ↦ (F μ (p.1.1, p.2), F ν (p.1.2, p.2)))

omit [CompleteSpace X] [BorelSpace X] [SecondCountableTopology X] in
include hF in
private theorem raw_cross_coupling (μ ν : WassersteinOneProbability o) (p : X × X) :
    IsCoupling (rawCrossKernel o σ F μ ν p)
      (Kernel.randomMap σ (F μ) p.1) (Kernel.randomMap σ (F ν) p.2) := by
  have hm : Measurable (fun z : (X × X) × N ↦
      (F μ (z.1.1, z.2), F ν (z.1.2, z.2))) :=
    ((hF μ).comp (by fun_prop)).prodMk ((hF ν).comp (by fun_prop))
  have hp : Measurable (fun ξ : N ↦ (F μ (p.1, ξ), F ν (p.2, ξ))) :=
    ((hF μ).comp (measurable_const.prodMk measurable_id)).prodMk
      ((hF ν).comp (measurable_const.prodMk measurable_id))
  rw [rawCrossKernel, Kernel.randomMap_apply σ hm, Kernel.randomMap_apply σ (hF μ),
    Kernel.randomMap_apply σ (hF ν)]
  constructor
  · rw [Measure.map_map measurable_fst hp]
    rfl
  · rw [Measure.map_map measurable_snd hp]
    rfl

private theorem raw_law_contraction (a b : ℝ≥0)
    (hLip : ∀ (μ ν : WassersteinOneProbability o) (ξ : N) (x y : X),
      edist (F μ (x, ξ)) (F ν (y, ξ)) ≤ a * edist x y + b * edist μ ν)
    (μ ν : WassersteinOneProbability o) :
    wassersteinOneEDist (rawLawUpdate o σ F hF μ : Measure X)
      (rawLawUpdate o σ F hF ν : Measure X) ≤ (a + b : ℝ≥0) * edist μ ν := by
  obtain ⟨π, hπ, hc⟩ := exists_optimal_wassersteinOneCoupling
    (μ.toProbabilityMeasure : Measure X) (ν.toProbabilityMeasure : Measure X)
  have := hπ.isProbabilityMeasure
  have hC : ∀ p : X × X,
      (∫⁻ z, edist z.1 z.2 ∂rawCrossKernel o σ F μ ν p) ≤ a * edist p.1 p.2 + b * edist μ ν := by
    intro p
    have hm : Measurable (fun z : (X × X) × N ↦
        (F μ (z.1.1, z.2), F ν (z.1.2, z.2))) :=
      ((hF μ).comp (by fun_prop)).prodMk ((hF ν).comp (by fun_prop))
    have hp : Measurable (fun ξ : N ↦ (F μ (p.1, ξ), F ν (p.2, ξ))) :=
      ((hF μ).comp (measurable_const.prodMk measurable_id)).prodMk
        ((hF ν).comp (measurable_const.prodMk measurable_id))
    rw [rawCrossKernel, Kernel.randomMap_apply σ hm,
      lintegral_map (by fun_prop : Measurable (fun z : X × X ↦ edist z.1 z.2)) hp]
    calc
      _ ≤ ∫⁻ _ξ : N, a * edist p.1 p.2 + b * edist μ ν ∂(σ : Measure N) :=
        lintegral_mono fun ξ ↦ hLip μ ν ξ p.1 p.2
      _ = _ := by simp
  have hcoupling := hπ.comp_kernel (Kernel.randomMap σ (F μ))
    (Kernel.randomMap σ (F ν)) (rawCrossKernel o σ F μ ν) (raw_cross_coupling o σ F hF μ ν)
  calc
    _ ≤ ∫⁻ z, edist z.1 z.2 ∂(rawCrossKernel o σ F μ ν ∘ₘ π) :=
      wassersteinOneEDist_le_lintegral hcoupling
    _ = ∫⁻ p, ∫⁻ z, edist z.1 z.2 ∂rawCrossKernel o σ F μ ν p ∂π :=
      Measure.lintegral_bind (Kernel.aemeasurable _) (by fun_prop)
    _ ≤ ∫⁻ p, a * edist p.1 p.2 + b * edist μ ν ∂π := lintegral_mono hC
    _ = a * (∫⁻ p, edist p.1 p.2 ∂π) + b * edist μ ν := by
      rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop)]
      simp
    _ = _ := by
      rw [hc]
      change (a : ℝ≥0∞) * edist μ ν + b * edist μ ν = _
      rw [ENNReal.coe_add, add_mul]

private theorem raw_moment_bound (a b : ℝ≥0)
    (hLip : ∀ (μ ν : WassersteinOneProbability o) (ξ : N) (x y : X),
      edist (F μ (x, ξ)) (F ν (y, ξ)) ≤ a * edist x y + b * edist μ ν)
    (μ : WassersteinOneProbability o) :
    (∫⁻ y, edist y o ∂(rawLawUpdate o σ F hF μ : Measure X)) ≤
      a * (∫⁻ x, edist x o ∂(μ.toProbabilityMeasure : Measure X)) +
        (b * edist μ (WassersteinOneProbability.dirac o o) +
          ∫⁻ ξ, edist (F (WassersteinOneProbability.dirac o o) (o, ξ)) o ∂(σ : Measure N)) := by
  let r := WassersteinOneProbability.dirac o o
  have hr (x : X) : (∫⁻ y, edist y o ∂Kernel.randomMap σ (F μ) x) ≤
      a * edist x o + (b * edist μ r + ∫⁻ ξ, edist (F r (o, ξ)) o ∂(σ : Measure N)) := by
    have hm : Measurable (fun ξ : N ↦ F μ (x, ξ)) :=
      (hF μ).comp (measurable_const.prodMk measurable_id)
    rw [Kernel.randomMap_apply σ (hF μ),
      lintegral_map (by fun_prop : Measurable (fun y : X ↦ edist y o)) hm]
    calc
      _ ≤ ∫⁻ ξ, (a * edist x o + b * edist μ r) + edist (F r (o, ξ)) o ∂(σ : Measure N) :=
        lintegral_mono fun ξ ↦ (edist_triangle _ (F r (o, ξ)) _).trans
          (add_le_add (hLip μ r ξ x o) le_rfl)
      _ = _ := by rw [lintegral_add_left measurable_const]; simp [add_assoc]
  change (∫⁻ y, edist y o ∂(μ.toProbabilityMeasure : Measure X).bind
    (Kernel.randomMap σ (F μ))) ≤ _
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) (by fun_prop)]
  calc
    _ ≤ ∫⁻ x, a * edist x o + (b * edist μ r +
        ∫⁻ ξ, edist (F r (o, ξ)) o ∂(σ : Measure N)) ∂(μ.toProbabilityMeasure : Measure X) :=
      lintegral_mono hr
    _ = _ := by
      rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop)]
      simp [r]

private theorem raw_moment_finite (a b : ℝ≥0)
    (hLip : ∀ (μ ν : WassersteinOneProbability o) (ξ : N) (x y : X),
      edist (F μ (x, ξ)) (F ν (y, ξ)) ≤ a * edist x y + b * edist μ ν)
    (hnoise : (∫⁻ ξ, edist (F (WassersteinOneProbability.dirac o o) (o, ξ)) o
      ∂(σ : Measure N)) < ∞) (μ : WassersteinOneProbability o) :
    (∫⁻ y, edist y o ∂(rawLawUpdate o σ F hF μ : Measure X)) < ∞ := by
  apply (raw_moment_bound o σ F hF a b hLip μ).trans_lt
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top μ.finiteMoment,
      ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top (edist_lt_top _ _), hnoise⟩⟩

private def rawStep (a b : ℝ≥0)
    (hLip : ∀ (μ ν : WassersteinOneProbability o) (ξ : N) (x y : X),
      edist (F μ (x, ξ)) (F ν (y, ξ)) ≤ a * edist x y + b * edist μ ν)
    (hnoise : (∫⁻ ξ, edist (F (WassersteinOneProbability.dirac o o) (o, ξ)) o
      ∂(σ : Measure N)) < ∞) (μ : WassersteinOneProbability o) : WassersteinOneProbability o :=
  ⟨rawLawUpdate o σ F hF μ, raw_moment_finite o σ F hF a b hLip hnoise μ⟩

private theorem raw_step_lipschitz (a b : ℝ≥0)
    (hLip : ∀ (μ ν : WassersteinOneProbability o) (ξ : N) (x y : X),
      edist (F μ (x, ξ)) (F ν (y, ξ)) ≤ a * edist x y + b * edist μ ν)
    (hnoise : (∫⁻ ξ, edist (F (WassersteinOneProbability.dirac o o) (o, ξ)) o
      ∂(σ : Measure N)) < ∞) : LipschitzWith (a + b) (rawStep o σ F hF a b hLip hnoise) :=
  raw_law_contraction o σ F hF a b hLip

end Raw

variable {o : X} (R : McKeanVlasovUpdate o N)

/-- The actual original noise update with the current law held fixed. -/
def transition (μ : WassersteinOneProbability o) : Kernel X X :=
  Kernel.randomMap R.noise (R.update μ)

instance transition_markov (μ : WassersteinOneProbability o) : IsMarkovKernel (R.transition μ) :=
  Kernel.isMarkovKernel_randomMap R.noise (R.measurable_update μ)

/-- The actual next probability, obtained by applying the original frozen-law
transition to that same current law. -/
def lawUpdate (μ : WassersteinOneProbability o) : ProbabilityMeasure X :=
  Kernel.probabilityPush (R.transition μ) μ.toProbabilityMeasure

/-- The original pointwise sensitivity gives a moment estimate for the actual
law update from the single reference noise displacement. -/
theorem moment_lawUpdate_le (μ : WassersteinOneProbability o) :
    (∫⁻ y, edist y o ∂(R.lawUpdate μ : Measure X)) ≤
      R.stateLip * (∫⁻ x, edist x o ∂(μ.toProbabilityMeasure : Measure X)) +
        (R.lawLip * edist μ (WassersteinOneProbability.dirac o o) +
          ∫⁻ ξ, edist (R.update (WassersteinOneProbability.dirac o o) (o, ξ)) o
            ∂(R.noise : Measure N)) :=
  raw_moment_bound o R.noise R.update R.measurable_update R.stateLip R.lawLip R.edist_update_le μ

/-- The nonlinear law step in the original W1 domain. Its output moment is
proved from the raw update data and the single anchor noise moment. -/
def step (μ : WassersteinOneProbability o) : WassersteinOneProbability o :=
  ⟨R.lawUpdate μ, by
    exact raw_moment_finite o R.noise R.update R.measurable_update R.stateLip R.lawLip
      R.edist_update_le R.noiseMoment_lt_top μ⟩

/-- The constructed moment-domain point has precisely the actual updated law. -/
theorem step_toProbabilityMeasure (μ : WassersteinOneProbability o) :
    (R.step μ).toProbabilityMeasure = R.lawUpdate μ := rfl

/-- Original state and law sensitivities add to the Lipschitz constant of the
actual nonlinear probability update. The joint coupling is constructed from one
common original noise sample and an attained original initial coupling. -/
@[main_result, folklore]
theorem step_lipschitz : LipschitzWith (R.stateLip + R.lawLip) R.step :=
  raw_step_lipschitz o R.noise R.update R.measurable_update R.stateLip R.lawLip
    R.edist_update_le R.noiseMoment_lt_top

/-- At time n, sample the original update using the last state in the full
history and the actual n-th nonlinear population-law iterate. -/
def historyKernel (μ : WassersteinOneProbability o) (n : ℕ) :
    Kernel (Finset.Iic n → X) X :=
  (R.transition (R.step^[n] μ)).comap
    (fun h ↦ h ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)

instance historyKernel_markov (μ : WassersteinOneProbability o) (n : ℕ) :
    IsMarkovKernel (R.historyKernel μ n) := by
  unfold historyKernel
  infer_instance

/-- The actual infinite path law constructed by native Ionescu–Tulcea from the
original initial probability and the original law-dependent point updates. -/
def trajectoryMeasure (μ : WassersteinOneProbability o) : Measure (ℕ → X) :=
  Kernel.trajMeasure (μ.toProbabilityMeasure : Measure X) (R.historyKernel μ)

instance trajectoryMeasure_probability (μ : WassersteinOneProbability o) :
    IsProbabilityMeasure (R.trajectoryMeasure μ) := by
  unfold trajectoryMeasure
  infer_instance

/-- Full-history consistency with the original next-state kernel. This is
stronger than prescribing only one-time or adjacent-pair marginal laws. -/
theorem trajectoryMeasure_prefix_succ (μ : WassersteinOneProbability o) (n : ℕ) :
    (R.trajectoryMeasure μ).map (frestrictLe n) ⊗ₘ R.historyKernel μ n =
      (R.trajectoryMeasure μ).map (fun ω ↦ (frestrictLe n ω, ω (n + 1))) :=
  Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ : ℕ ↦ X) (κ := R.historyKernel μ) (μ₀ := (μ.toProbabilityMeasure : Measure X))

private theorem trajectoryMeasure_marginal_succ (μ : WassersteinOneProbability o) (n : ℕ) :
    (R.trajectoryMeasure μ).map (fun ω ↦ ω (n + 1)) =
      R.transition (R.step^[n] μ) ∘ₘ (R.trajectoryMeasure μ).map (fun ω ↦ ω n) := by
  have heval : Measurable (fun h : Finset.Iic n → X ↦ h ⟨n, mem_Iic.mpr le_rfl⟩) :=
    measurable_pi_apply _
  have hsnd := congrArg Measure.snd (R.trajectoryMeasure_prefix_succ μ n)
  rw [Measure.snd_compProd, Measure.snd, Measure.map_map measurable_snd (by fun_prop)] at hsnd
  simp only [Function.comp_def] at hsnd
  rw [← hsnd, historyKernel,
    ← Kernel.comp_deterministic_eq_comap (R.transition (R.step^[n] μ)) heval,
    ← Measure.comp_assoc, Measure.deterministic_comp_eq_map,
    Measure.map_map heval (measurable_frestrictLe n)]
  rfl

/-- Every sampled coordinate of the constructed infinite path has exactly the
current nonlinear population law used in the original update. No path law,
output moment, marginal recurrence or population consistency is assumed. -/
@[main_result, folklore]
theorem trajectoryMeasure_marginal (μ : WassersteinOneProbability o) (n : ℕ) :
    (R.trajectoryMeasure μ).map (fun ω ↦ ω n) =
      ((R.step^[n] μ).toProbabilityMeasure : Measure X) := by
  induction n with
  | zero => exact Kernel.trajMeasure_map_eval_zero _ _
  | succ n ih =>
    rw [trajectoryMeasure_marginal_succ, ih, iterate_succ_apply']
    rfl

private instance : Nonempty (WassersteinOneProbability o) :=
  ⟨WassersteinOneProbability.dirac o o⟩

private theorem contracting (h : R.stateLip + R.lawLip < 1) :
    ContractingWith (R.stateLip + R.lawLip) R.step := ⟨h, R.step_lipschitz⟩

/-- The stationary law is constructed by native Banach on the already proved
complete original W1 metric, not provided as an input. -/
def stationary (h : R.stateLip + R.lawLip < 1) : WassersteinOneProbability o :=
  let : Nonempty (WassersteinOneProbability o) := ⟨WassersteinOneProbability.dirac o o⟩
  ContractingWith.fixedPoint (K := R.stateLip + R.lawLip) R.step (by exact R.contracting h)

/-- The selected stationary point solves the original law-dependent equation. -/
theorem lawUpdate_stationary (h : R.stateLip + R.lawLip < 1) :
    R.lawUpdate (R.stationary h) = (R.stationary h).toProbabilityMeasure :=
  congrArg WassersteinOneProbability.toProbabilityMeasure (R.contracting h).fixedPoint_isFixedPt

/-- Every solution of the original nonlinear stationary-law equation in P1 is
the constructed stationary law. -/
theorem stationary_unique (h : R.stateLip + R.lawLip < 1) {μ : WassersteinOneProbability o}
    (hμ : R.lawUpdate μ = μ.toProbabilityMeasure) : μ = R.stationary h := by
  apply (R.contracting h).fixedPoint_unique
  exact WassersteinOneProbability.ext hμ

/-- Raw law-dependent point updates with strict combined sensitivity construct
a unique stationary native probability in the entire original P1 domain. -/
@[main_result, folklore]
theorem existsUnique_stationary (h : R.stateLip + R.lawLip < 1) :
    ∃! μ : WassersteinOneProbability o, R.lawUpdate μ = μ.toProbabilityMeasure :=
  ⟨R.stationary h, R.lawUpdate_stationary h, fun _ hμ ↦ R.stationary_unique h hμ⟩

/-- Actual nonlinear law iterates have the original combined geometric rate. -/
@[main_result, folklore]
theorem dist_iterate_stationary_le (h : R.stateLip + R.lawLip < 1)
    (μ : WassersteinOneProbability o) (n : ℕ) :
    dist (R.step^[n] μ) (R.stationary h) ≤
      (R.stateLip + R.lawLip : ℝ≥0) ^ n * dist μ (R.stationary h) := by
  have he : R.step^[n] (R.stationary h) = R.stationary h :=
    (R.contracting h).fixedPoint_isFixedPt.iterate n
  simpa only [he, NNReal.coe_pow] using (R.step_lipschitz.iterate n).dist_le_mul μ (R.stationary h)

/-- Native W1 convergence of the actual nonlinear population-law iterates. -/
theorem tendsto_iterate_stationary (h : R.stateLip + R.lawLip < 1)
    (μ : WassersteinOneProbability o) :
    Tendsto (fun n ↦ R.step^[n] μ) atTop (𝓝 (R.stationary h)) :=
  (R.contracting h).tendsto_iterate_fixedPoint μ

/-- The actual self-consistent sampled marginals converge at the original
combined geometric W1 rate and natively weakly to the constructed nonlinear
stationary law. Its existence and finite moment are conclusions of the raw data. -/
@[main_result, folklore]
theorem trajectory_stationary_convergence (h : R.stateLip + R.lawLip < 1)
    (μ : WassersteinOneProbability o) :
    (∀ n, wassersteinOneEDist ((R.trajectoryMeasure μ).map (fun ω ↦ ω n))
      ((R.stationary h).toProbabilityMeasure : Measure X) ≤
        (R.stateLip + R.lawLip : ℝ≥0∞) ^ n * edist μ (R.stationary h)) ∧
      Tendsto (fun n ↦ (R.trajectoryMeasure μ).toProbabilityMeasure.map (fun ω ↦ ω n))
        atTop (𝓝 (R.stationary h).toProbabilityMeasure) := by
  have he : ∀ n : ℕ, R.step^[n] (R.stationary h) = R.stationary h :=
    fun n ↦ (R.contracting h).fixedPoint_isFixedPt.iterate n
  constructor
  · intro n
    rw [R.trajectoryMeasure_marginal μ n]
    change edist (R.step^[n] μ) (R.stationary h) ≤ _
    simpa only [he n, ENNReal.coe_pow, ENNReal.coe_add] using
      (R.step_lipschitz.iterate n).edist_le_mul μ (R.stationary h)
  · have hcoord (n : ℕ) :
        (R.trajectoryMeasure μ).toProbabilityMeasure.map (fun ω ↦ ω n) =
          (R.step^[n] μ).toProbabilityMeasure :=
      ProbabilityMeasure.toMeasure_injective (R.trajectoryMeasure_marginal μ n)
    simp_rw [hcoord]
    exact (WassersteinOneProbability.continuous_toProbabilityMeasure o).tendsto
      (R.stationary h) |>.comp (R.tendsto_iterate_stationary h μ)

end McKeanVlasovUpdate
end OptimizationDynamics
