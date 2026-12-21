/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.FirstOrderLinearQuadratic
public import OptimizationDynamics.Probability.BrownianMotion
import OptimizationDynamics.Probability.ConditionalProduct
import OptimizationDynamics.Meta.Provenance

/-!
# Constructed common-noise mean-field controls and conditional populations

The original probability is canonical Wiener path measure times an arbitrary
native real P2 initial law. Actual native L2 variables construct the conditional
population law. Native Fubini proves its conditional-expectation identities
given the full original common-noise natural filtration, and the constructed
population is a native Markov kernel on that information.

Original controls have actual strongly progressive time representatives. Their
physical states are strongly progressive and satisfy the original additive
controlled Wiener integral equation. The constructed controls and continuous
state paths satisfy those original conditions. The derived terminal conditional
mean cancels common noise from the original terminal tracking error; the
existing all-L2 quadratic-control gap proves attained expected optimality
against every original feasible finite-cost deviation. The optimal control
classes and physical state paths for that fixed population are unique almost
surely. The conditional population and actual best responses give a constructed
common-noise equilibrium. Zero duration, terminal weight and noise are allowed.

Only real additive common noise, unit kinetic cost and terminal mean tracking
are considered. General stochastic HJB or forward SPDEs, common-noise master
equations, idiosyncratic diffusion, nonlinear coupling and general equilibrium
uniqueness are outside these statements.
-/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace OptimizationDynamics.CommonNoiseLQ

/-- The original continuous-path sample space of the constructed native real Wiener probability. -/
abbrev Path := C(ℝ≥0, ℝ)

/-- The original full common-noise natural sigma-algebra on the joint Wiener and initial-state
space. -/
abbrev commonSigma (t : ℝ≥0) : MeasurableSpace (Path × ℝ) :=
  (wienerFiltration t).comap Prod.fst

/-- The actual native initial-law L2 variable formed by optimal private-state transport and the
original common Wiener translation. -/
def stateVariable (c T σ : ℝ) (μ : WassersteinTwoProbability (0 : ℝ))
    (t : ℝ≥0) (ω : Path) : Lions.L2Variable μ.toProbabilityMeasure :=
  Lions.affineRV μ.toProbabilityMeasure (Lions.identityVariable μ)
      (MeanFieldLQ.velocityVariable c T μ) (t : ℝ) +
    Lp.const 2 (μ.toProbabilityMeasure : Measure ℝ) (σ * ω t)

/-- The actual native P2 population law conditional on a common continuous Wiener path,
constructed from the original initial law and physical state map. -/
def population (c T σ : ℝ) (μ : WassersteinTwoProbability (0 : ℝ))
    (t : ℝ≥0) (ω : Path) : WassersteinTwoProbability (0 : ℝ) :=
  Lions.law μ.toProbabilityMeasure (stateVariable c T σ μ t ω)

/-- The constructed original physical state with private initial coordinate and shared canonical
Wiener noise. -/
def particle (c T σ : ℝ) (μ : WassersteinTwoProbability (0 : ℝ))
    (t : ℝ≥0) (z : Path × ℝ) : ℝ :=
  MeanFieldLQ.particle c T μ t z.2 + σ * z.1 t

/-- The native L2 variable realizes the original physical controlled-state map almost everywhere
under the original initial law. -/
@[folklore]
theorem stateVariable_ae (c T σ : ℝ) (μ : WassersteinTwoProbability (0 : ℝ))
    (t : ℝ≥0) (ω : Path) :
    stateVariable c T σ μ t ω =ᵐ[(μ.toProbabilityMeasure : Measure ℝ)]
      fun x ↦ particle c T σ μ t (ω,x) := by
  filter_upwards [Lp.coeFn_add
      (Lions.affineRV μ.toProbabilityMeasure (Lions.identityVariable μ)
        (MeanFieldLQ.velocityVariable c T μ) t)
      (Lp.const 2 (μ.toProbabilityMeasure : Measure ℝ) (σ * ω t)),
    Lions.affineRV_ae μ.toProbabilityMeasure (Lions.identityVariable μ)
      (MeanFieldLQ.velocityVariable c T μ) t,
    Lions.identityVariable_ae μ, MeanFieldLQ.velocityVariable_ae c T μ,
    Lp.coeFn_const 2 (μ.toProbabilityMeasure : Measure ℝ) (σ * ω t)] with x ha hb hc hd he
  change (Lions.affineRV μ.toProbabilityMeasure (Lions.identityVariable μ)
    (MeanFieldLQ.velocityVariable c T μ) (t : ℝ) +
      Lp.const 2 (μ.toProbabilityMeasure : Measure ℝ) (σ * ω t)) x = _
  rw [ha]
  simp only [Pi.add_apply, hb, hc, hd, he]
  dsimp [particle, MeanFieldLQ.particle]
  ring

/-- The constructed native P2 population is the actual push-forward of the original initial
probability by its physical noisy state. -/
@[folklore]
theorem population_toMeasure (c T σ : ℝ) (μ : WassersteinTwoProbability (0 : ℝ))
    (t : ℝ≥0) (ω : Path) :
    ((population c T σ μ t ω).toProbabilityMeasure : Measure ℝ) =
      (μ.toProbabilityMeasure : Measure ℝ).map (fun x ↦ particle c T σ μ t (ω,x)) := by
  exact Measure.map_congr (stateVariable_ae c T σ μ t ω)

/-- The actual conditional population mean is the original initial mean plus the common Wiener
displacement. -/
@[folklore]
theorem population_mean (c T σ : ℝ) (μ : WassersteinTwoProbability (0 : ℝ))
    (t : ℝ≥0) (ω : Path) :
    Lions.mean (population c T σ μ t ω) = Lions.mean μ + σ * ω t := by
  have hb := MeanFieldLQ.population_mean c T μ (t : ℝ)
  simp only [MeanFieldLQ.population, Lions.transportPath, Lions.mean_law] at hb
  simp only [population, Lions.mean_law, stateVariable, map_add, hb,
    MeanFieldLQ.meanLinearMap_const]

/-- The original physical state is jointly measurable for the full common history and private
initial state. -/
@[folklore]
theorem particle_measurable_common (c T σ : ℝ) (μ : WassersteinTwoProbability (0 : ℝ))
    (t : ℝ≥0) :
    StronglyMeasurable[(wienerFiltration t).prod (inferInstance : MeasurableSpace ℝ)]
      (particle c T σ μ t) := by
  have hw : StronglyMeasurable[wienerFiltration t] (fun ω : Path ↦ ω t) :=
    wiener_coordinates_martingale.stronglyAdapted t
  let : MeasurableSpace Path := wienerFiltration t
  have hp : Continuous (MeanFieldLQ.particle c T μ (t : ℝ)) := by
    unfold MeanFieldLQ.particle
    fun_prop
  exact (hp.stronglyMeasurable.comp_measurable measurable_snd).add
    ((hw.comp_measurable measurable_fst).const_mul σ)

/-- Every measurable test of the actual conditional P2 population equals its original
initial-law push-forward integral. -/
@[folklore]
theorem integral_population (c T σ : ℝ) (μ : WassersteinTwoProbability (0 : ℝ))
    (t : ℝ≥0) (ω : Path) (φ : ℝ → ℝ) (hφ : Measurable φ) :
    (∫ x, φ x ∂((population c T σ μ t ω).toProbabilityMeasure : Measure ℝ)) =
      ∫ x, φ (particle c T σ μ t (ω,x)) ∂(μ.toProbabilityMeasure : Measure ℝ) := by
  rw [population_toMeasure]
  apply integral_map
  · exact (by unfold particle MeanFieldLQ.particle; fun_prop :
      Continuous (fun x ↦ particle c T σ μ t (ω,x))).measurable.aemeasurable
  · exact hφ.aestronglyMeasurable

/-- The constructed P2 law is an actual conditional population given the full original
common-noise filtration. Every bounded Borel real test satisfies the native original-product
conditional-expectation identity. -/
@[main_result, folklore]
theorem conditional_population (c T σ : ℝ) (μ : WassersteinTwoProbability (0 : ℝ))
    (t : ℝ≥0) (φ : ℝ → ℝ) (hφ : Measurable φ)
    (C : ℝ) (hC : ∀ x, |φ x| ≤ C) :
    (fun z : Path × ℝ ↦ ∫ x, φ x
        ∂((population c T σ μ t z.1).toProbabilityMeasure : Measure ℝ))
      =ᵐ[wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ)]
        (wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ))[
          fun z ↦ φ (particle c T σ μ t z) | commonSigma t] := by
  have hfm : StronglyMeasurable[(wienerFiltration t).prod
      (inferInstance : MeasurableSpace ℝ)] (fun z ↦ φ (particle c T σ μ t z)) :=
    hφ.stronglyMeasurable.comp_measurable (particle_measurable_common c T σ μ t).measurable
  have hf : Integrable (fun z ↦ φ (particle c T σ μ t z))
      (wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ)) := by
    have hm : (wienerFiltration t).prod (inferInstance : MeasurableSpace ℝ) ≤
        (inferInstance : MeasurableSpace (Path × ℝ)) :=
      sup_le_sup (MeasurableSpace.comap_mono (wienerFiltration.le t)) le_rfl
    apply Integrable.of_bound (hfm.mono hm).aestronglyMeasurable C
    exact .of_forall fun z ↦ by simpa only [Real.norm_eq_abs] using hC (particle c T σ μ t z)
  have he := condExp_prod_fst (wienerFiltration t) wienerMeasure
    (μ.toProbabilityMeasure : Measure ℝ) (wienerFiltration.le t) _ hf hfm
  convert! he using 1
  funext z
  exact integral_population c T σ μ t z.1 φ hφ

/-- Original P2 integrability and the constructed Wiener coordinate law derive integrability of
the original physical state on the actual joint probability. -/
@[folklore]
theorem particle_integrable (c T σ : ℝ) (μ : WassersteinTwoProbability (0 : ℝ))
    (t : ℝ≥0) : Integrable (particle c T σ μ t)
      (wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ)) := by
  have hv : Integrable (MeanFieldLQ.particle c T μ (t : ℝ))
      (μ.toProbabilityMeasure : Measure ℝ) := by
    exact (Lions.integrable_id μ).sub
      (((Lions.integrable_id μ).sub (integrable_const (Lions.mean μ))).const_mul
        ((t : ℝ) * MeanFieldLQ.riccati c T))
  have hw := isBrownianReal_wienerMeasure.toIsPreBrownianReal.integrable_eval t
  exact (hv.comp_snd wienerMeasure).add
    ((hw.comp_fst (μ.toProbabilityMeasure : Measure ℝ)).const_mul σ)

/-- The actual population mean is the native conditional expectation of the original physical
state given the full common history. This unbounded test uses derived original state
integrability. -/
@[main_result, folklore]
theorem conditional_mean (c T σ : ℝ) (μ : WassersteinTwoProbability (0 : ℝ))
    (t : ℝ≥0) :
    (fun z : Path × ℝ ↦ Lions.mean (population c T σ μ t z.1))
      =ᵐ[wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ)]
        (wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ))[
          particle c T σ μ t | commonSigma t] := by
  have he := condExp_prod_fst (wienerFiltration t) wienerMeasure
    (μ.toProbabilityMeasure : Measure ℝ) (wienerFiltration.le t) _
    (particle_integrable c T σ μ t) (particle_measurable_common c T σ μ t)
  convert! he using 1
  funext z
  exact integral_population c T σ μ t z.1 id measurable_id

/-- The constructed actual conditional population starts from the original initial law almost
surely. The original Wiener coordinate at zero vanishes almost surely, rather than on every
continuous path. -/
@[folklore]
theorem population_initial (c T σ : ℝ) (μ : WassersteinTwoProbability (0 : ℝ)) :
    ∀ᵐ ω ∂wienerMeasure, population c T σ μ 0 ω = μ := by
  filter_upwards [isBrownianReal_wienerMeasure.toIsPreBrownianReal.eval_zero_ae_eq_zero]
    with ω hω
  simp [population, stateVariable, Lions.affineRV, hω, Lions.law_identityVariable]

/-- With unit common-noise amplitude, the actual conditional population mean minus its initial
mean has the original native Brownian Gaussian marginal law. -/
@[main_result, folklore]
theorem centered_mean_hasLaw (c T : ℝ) (μ : WassersteinTwoProbability (0 : ℝ))
    (t : ℝ≥0) :
    HasLaw (fun ω : Path ↦ Lions.mean (population c T 1 μ t ω) - Lions.mean μ)
      (gaussianReal 0 t) wienerMeasure := by
  convert! isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw_eval t using 1
  funext ω
  rw [population_mean]
  ring

/-- The original individual information: full common Wiener history together with the private
initial state. -/
def individualFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Path × ℝ)) where
  seq t := commonSigma t ⊔ (inferInstance : MeasurableSpace ℝ).comap Prod.snd
  mono' _ _ ht := sup_le_sup (MeasurableSpace.comap_mono (wienerFiltration.mono ht)) le_rfl
  le' t := sup_le ((MeasurableSpace.comap_mono (wienerFiltration.le t)).trans
    measurable_fst.comap_le) measurable_snd.comap_le

/-- The actual original optimal time process, constant in time and measurable in the private
initial state. -/
def rawControl (c T : ℝ) (μ : WassersteinTwoProbability (0 : ℝ))
    (_t : ℝ≥0) (z : Path × ℝ) : ℝ :=
  -MeanFieldLQ.riccati c T * (z.2 - Lions.mean μ)

/-- The private initial coordinate is available in the original individual filtration at every
time. -/
@[folklore]
theorem initial_stronglyMeasurable (t : ℝ≥0) :
    StronglyMeasurable[individualFiltration t] (Prod.snd : Path × ℝ → ℝ) := by
  have hm : (inferInstance : MeasurableSpace ℝ).comap (Prod.snd : Path × ℝ → ℝ) ≤
      individualFiltration t := by
    change _ ≤ commonSigma t ⊔ (inferInstance : MeasurableSpace ℝ).comap Prod.snd
    exact le_sup_right
  have hh : Measurable[individualFiltration t] (Prod.snd : Path × ℝ → ℝ) :=
    measurable_iff_comap_le.mpr hm
  exact hh.stronglyMeasurable

/-- The constructed original optimal control is strongly adapted to the actual individual
information. -/
@[folklore]
theorem rawControl_stronglyAdapted (c T : ℝ) (μ : WassersteinTwoProbability (0 : ℝ)) :
    StronglyAdapted individualFiltration (rawControl c T μ) := by
  intro t
  exact ((initial_stronglyMeasurable t).sub stronglyMeasurable_const).const_mul
    (-MeanFieldLQ.riccati c T)

/-- The constructed original control process is natively strongly progressive in the actual
individual filtration. -/
@[main_result, folklore]
theorem rawControl_progressive (c T : ℝ) (μ : WassersteinTwoProbability (0 : ℝ)) :
    IsStronglyProgressive individualFiltration (rawControl c T μ) :=
  (rawControl_stronglyAdapted c T μ).isStronglyProgressive_of_continuous
    (fun _ ↦ continuous_const)

/-- The actual constructed noisy state is strongly adapted to the original individual
information. -/
@[folklore]
theorem particle_stronglyAdapted (c T σ : ℝ) (μ : WassersteinTwoProbability (0 : ℝ)) :
    StronglyAdapted individualFiltration (particle c T σ μ) := by
  intro t
  have hv := initial_stronglyMeasurable t
  have hw : StronglyMeasurable[commonSigma t] (fun z : Path × ℝ ↦ z.1 t) :=
    (wiener_coordinates_martingale.stronglyAdapted t).comp_measurable
      (measurable_iff_comap_le.mpr le_rfl)
  have hp : Continuous (MeanFieldLQ.particle c T μ (t : ℝ)) := by
    unfold MeanFieldLQ.particle
    fun_prop
  have hm : commonSigma t ≤ individualFiltration t := by
    change commonSigma t ≤ commonSigma t ⊔ _
    exact le_sup_left
  exact (hp.stronglyMeasurable.comp_measurable hv.measurable).add
    ((hw.mono hm).const_mul σ)

/-- The actual constructed physical state has continuous paths and is natively strongly
progressive. -/
@[main_result, folklore]
theorem particle_progressive (c T σ : ℝ) (μ : WassersteinTwoProbability (0 : ℝ)) :
    IsStronglyProgressive individualFiltration (particle c T σ μ) := by
  apply (particle_stronglyAdapted c T σ μ).isStronglyProgressive_of_continuous
  intro z
  unfold particle MeanFieldLQ.particle
  have hω := z.1.continuous
  fun_prop

/-- The original additive controlled Wiener integral state for a native random L2 time-control
class. Progressivity is imposed on feasible pairs; this expression is defined for every
class. -/
def controlledState (T : ℝ≥0) (σ : ℝ)
    (A : Path × ℝ → MeanFieldLQ.Control (T : ℝ)) (t : ℝ≥0) (z : Path × ℝ) : ℝ :=
  MeanFieldLQ.trajectory T z.2 (A z) t + σ * z.1 t

/-- The original integrated kinetic energy and terminal tracking to a prescribed conditional
population mean, evaluated on the actual control and physical state. -/
def originalCost (c : ℝ) (T : ℝ≥0)
    (m : ℝ≥0 → Path → WassersteinTwoProbability (0 : ℝ))
    (A : Path × ℝ → MeanFieldLQ.Control (T : ℝ))
    (Y : ℝ≥0 → Path × ℝ → ℝ) (z : Path × ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ s, A z s ^ 2 ∂(volume.restrict (Icc (0 : ℝ) (T : ℝ)))) +
    c / 2 * (Y T z - Lions.mean (m T z.1)) ^ 2

/-- The actual native optimal time-control class from the original data and private initial
coordinate. -/
def optimalControl (c : ℝ) (T : ℝ≥0) (μ : WassersteinTwoProbability (0 : ℝ))
    (z : Path × ℝ) : MeanFieldLQ.Control (T : ℝ) :=
  MeanFieldLQ.optimalControl c T z.2 (Lions.mean μ)

/-- The constructed noisy particle is the original controlled integral state of its actual
native optimal control throughout the physical horizon. -/
@[folklore]
theorem optimal_controlled_state (c σ : ℝ) (T : ℝ≥0)
    (μ : WassersteinTwoProbability (0 : ℝ)) {t : ℝ≥0} (ht : t ≤ T) (z : Path × ℝ) :
    controlledState T σ (optimalControl c T μ) t z = particle c T σ μ t z := by
  unfold controlledState optimalControl particle
  exact congrArg (fun x : ℝ ↦ x + σ * z.1 t)
    (MeanFieldLQ.particle_trajectory (T := (T : ℝ)) (t := (t : ℝ))
      t.2 (by exact_mod_cast ht) c z.2 μ)

/-- The original noisy control cost equals the existing native L2 control cost because the
actual common-noise terminal population mean is derived and the shared Wiener displacement
cancels. -/
@[folklore]
theorem originalCost_controlled (c σ : ℝ) (T : ℝ≥0)
    (μ : WassersteinTwoProbability (0 : ℝ))
    (A : Path × ℝ → MeanFieldLQ.Control (T : ℝ)) (z : Path × ℝ) :
    originalCost c T (population c T σ μ) A (controlledState T σ A) z =
      MeanFieldLQ.controlCost c T z.2 (Lions.mean μ) (A z) := by
  simp only [originalCost, controlledState, population_mean, MeanFieldLQ.controlCost]
  ring

/-- The original common-noise control cost has an exact pathwise all-L2-control gap using the
actual constructed terminal conditional mean. No optimizer or value certificate is an input. -/
@[main_result, folklore]
theorem originalCost_gap {c σ : ℝ} (hc : 0 ≤ c) (T : ℝ≥0)
    (μ : WassersteinTwoProbability (0 : ℝ))
    (A : Path × ℝ → MeanFieldLQ.Control (T : ℝ)) (z : Path × ℝ) :
    originalCost c T (population c T σ μ) A (controlledState T σ A) z -
        MeanFieldLQ.value c T z.2 (Lions.mean μ) =
      c / 2 * (MeanFieldLQ.totalControl T (A z - optimalControl c T μ z)) ^ 2 +
        (1 / 2 : ℝ) * ‖A z - optimalControl c T μ z‖ ^ 2 := by
  rw [originalCost_controlled]
  exact MeanFieldLQ.controlCost_gap hc T.2 z.2 (Lions.mean μ) (A z)

/-- The original cost of the actual constructed progressive control and physical state attains
the derived native control value. -/
@[folklore]
theorem optimal_cost {c σ : ℝ} (hc : 0 ≤ c) (T : ℝ≥0)
    (μ : WassersteinTwoProbability (0 : ℝ)) (z : Path × ℝ) :
    originalCost c T (population c T σ μ) (optimalControl c T μ) (particle c T σ μ) z =
      MeanFieldLQ.value c T z.2 (Lions.mean μ) := by
  have he := optimal_controlled_state c σ T μ (le_refl T) z
  unfold originalCost
  rw [← he]
  change originalCost c T (population c T σ μ) (optimalControl c T μ)
    (controlledState T σ (optimalControl c T μ)) z = _
  rw [originalCost_controlled]
  exact MeanFieldLQ.controlCost_optimal hc T.2 z.2 (Lions.mean μ)

/-- The original native P2 hypothesis derives integrability of the attained value on the actual
joint Wiener and initial-state probability. -/
@[folklore]
theorem value_integrable (c : ℝ) (T : ℝ≥0) (μ : WassersteinTwoProbability (0 : ℝ)) :
    Integrable (fun z : Path × ℝ ↦ MeanFieldLQ.value c T z.2 (Lions.mean μ))
      (wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ)) := by
  have hh : MemLp (fun x : ℝ ↦ x - Lions.mean μ) 2
      (μ.toProbabilityMeasure : Measure ℝ) :=
    (Lions.memLp_id μ).sub (memLp_const (Lions.mean μ))
  exact (hh.integrable_sq.const_mul (MeanFieldLQ.riccati c T / 2)).comp_snd wienerMeasure

/-- The constructed actual original optimum has finite expected original kinetic and terminal
cost. -/
@[folklore]
theorem optimal_cost_integrable {c σ : ℝ} (hc : 0 ≤ c) (T : ℝ≥0)
    (μ : WassersteinTwoProbability (0 : ℝ)) :
    Integrable (originalCost c T (population c T σ μ) (optimalControl c T μ)
      (particle c T σ μ)) (wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ)) := by
  change Integrable (fun z ↦ originalCost c T (population c T σ μ)
    (optimalControl c T μ) (particle c T σ μ) z) _
  simpa only [optimal_cost hc T μ] using value_integrable c T μ

/-- An original random native L2 time-control class has an actual strongly progressive real
time-process representative, almost surely in the original joint probability and almost
everywhere in physical time. -/
def HasProgressiveRealization (T : ℝ≥0) (μ : WassersteinTwoProbability (0 : ℝ))
    (A : Path × ℝ → MeanFieldLQ.Control (T : ℝ)) : Prop :=
  ∃ a : ℝ≥0 → Path × ℝ → ℝ, IsStronglyProgressive individualFiltration a ∧
    ∀ᵐ z ∂(wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ)),
      (fun s : ℝ ↦ a (Real.toNNReal s) z) =ᵐ[volume.restrict (Icc (0 : ℝ) (T : ℝ))] A z

/-- Original stochastic feasibility: an actual progressive control realization, a strongly
progressive physical state, and the original additive controlled Wiener integral equation
throughout the physical horizon on one event of probability one. -/
def FeasiblePair (T : ℝ≥0) (σ : ℝ) (μ : WassersteinTwoProbability (0 : ℝ))
    (A : Path × ℝ → MeanFieldLQ.Control (T : ℝ))
    (Y : ℝ≥0 → Path × ℝ → ℝ) : Prop :=
  HasProgressiveRealization T μ A ∧ IsStronglyProgressive individualFiltration Y ∧
    ∀ᵐ z ∂(wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ)),
      ∀ t ≤ T, Y t z = controlledState T σ A t z

/-- The actual constructed native control class has the original explicit strongly progressive
constant-time representative. Native L2 representatives are identified almost everywhere in
time. -/
@[folklore]
theorem optimalControl_progressive_realization (c : ℝ) (T : ℝ≥0)
    (μ : WassersteinTwoProbability (0 : ℝ)) :
    HasProgressiveRealization T μ (optimalControl c T μ) := by
  refine ⟨rawControl c T μ, rawControl_progressive c T μ, .of_forall fun z ↦ ?_⟩
  exact (Lp.coeFn_const 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ)))
    (-MeanFieldLQ.riccati c T * (z.2 - Lions.mean μ))).symm

/-- The constructed actual native control and noisy physical state satisfy every original
stochastic feasibility condition. -/
@[folklore]
theorem optimal_feasible (c σ : ℝ) (T : ℝ≥0) (μ : WassersteinTwoProbability (0 : ℝ)) :
    FeasiblePair T σ μ (optimalControl c T μ) (particle c T σ μ) := by
  refine ⟨optimalControl_progressive_realization c T μ,
    particle_progressive c T σ μ, .of_forall fun z t ht ↦ ?_⟩
  exact (optimal_controlled_state c σ T μ ht z).symm

/-- The attained original value bounds the actual original cost of every original progressive
feasible control-state pair, almost surely. -/
@[folklore]
theorem original_cost_verification {c σ : ℝ} (hc : 0 ≤ c) (T : ℝ≥0)
    (μ : WassersteinTwoProbability (0 : ℝ))
    (A : Path × ℝ → MeanFieldLQ.Control (T : ℝ)) (Y : ℝ≥0 → Path × ℝ → ℝ)
    (hY : FeasiblePair T σ μ A Y) :
    ∀ᵐ z ∂(wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ)),
      MeanFieldLQ.value c T z.2 (Lions.mean μ) ≤
        originalCost c T (population c T σ μ) A Y z := by
  filter_upwards [hY.2.2] with z hz
  have he : originalCost c T (population c T σ μ) A Y z =
      originalCost c T (population c T σ μ) A (controlledState T σ A) z := by
    unfold originalCost
    rw [hz T le_rfl]
  rw [he, originalCost_controlled]
  exact MeanFieldLQ.controlCost_minimal hc T.2 z.2 (Lions.mean μ) (A z)

/-- The constructed original common-noise control-state pair attains the minimum expected
original cost against every original progressive feasible pair of finite expected cost, with
the constructed conditional population held fixed. -/
@[main_result, folklore]
theorem expected_original_cost_minimal {c σ : ℝ} (hc : 0 ≤ c) (T : ℝ≥0)
    (μ : WassersteinTwoProbability (0 : ℝ))
    (A : Path × ℝ → MeanFieldLQ.Control (T : ℝ)) (Y : ℝ≥0 → Path × ℝ → ℝ)
    (hY : FeasiblePair T σ μ A Y)
    (hcost : Integrable (originalCost c T (population c T σ μ) A Y)
      (wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ))) :
    (∫ z, originalCost c T (population c T σ μ) (optimalControl c T μ)
      (particle c T σ μ) z ∂(wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ))) ≤
        ∫ z, originalCost c T (population c T σ μ) A Y z
          ∂(wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ)) := by
  simp_rw [optimal_cost hc T μ]
  exact integral_mono_ae (value_integrable c T μ) hcost
    (original_cost_verification hc T μ A Y hY)

/-- Every original additive controlled integral state has the private original initial state
almost surely under the actual constructed Wiener product probability. -/
@[folklore]
theorem controlledState_initial (T : ℝ≥0) (σ : ℝ)
    (μ : WassersteinTwoProbability (0 : ℝ))
    (A : Path × ℝ → MeanFieldLQ.Control (T : ℝ)) :
    ∀ᵐ z ∂(wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ)),
      controlledState T σ A 0 z = z.2 := by
  have hw := isBrownianReal_wienerMeasure.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hz : ∀ᵐ z ∂(wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ)),
      z.1 0 = 0 :=
    (measurePreserving_fst (μ := wienerMeasure)
      (ν := (μ.toProbabilityMeasure : Measure ℝ))).quasiMeasurePreserving.tendsto_ae hw
  filter_upwards [hz] with z h
  simp [controlledState, MeanFieldLQ.trajectory_initial, h]

/-- Every original stochastic feasible state has the prescribed private initial condition almost
surely. -/
@[folklore]
theorem FeasiblePair.initial {T : ℝ≥0} {σ : ℝ} {μ : WassersteinTwoProbability (0 : ℝ)}
    {A : Path × ℝ → MeanFieldLQ.Control (T : ℝ)} {Y : ℝ≥0 → Path × ℝ → ℝ}
    (hY : FeasiblePair T σ μ A Y) :
    ∀ᵐ z ∂(wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ)), Y 0 z = z.2 := by
  filter_upwards [hY.2.2, controlledState_initial T σ μ A] with z hz h0
  rw [hz 0 (by positivity)]
  exact h0

/-- The actual conditional population is measurable on every Borel set for the full original
common-noise natural sigma-algebra. -/
@[folklore]
theorem population_measurable_apply (c T σ : ℝ) (μ : WassersteinTwoProbability (0 : ℝ))
    (t : ℝ≥0) {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable[wienerFiltration t]
      (fun ω : Path ↦ ((population c T σ μ t ω).toProbabilityMeasure : Measure ℝ) S) := by
  let : MeasurableSpace Path := wienerFiltration t
  have hs : MeasurableSet {z : Path × ℝ | particle c T σ μ t z ∈ S} :=
    (particle_measurable_common c T σ μ t).measurable hS
  have he := measurable_measure_prodMk_left (ν := (μ.toProbabilityMeasure : Measure ℝ)) hs
  convert! he using 1
  funext ω
  rw [population_toMeasure, Measure.map_apply (by
    unfold particle MeanFieldLQ.particle
    fun_prop) hS]
  rfl

/-- The actual constructed conditional population as a native kernel from the full
common-history measurable space. -/
def populationKernel (c T σ : ℝ) (μ : WassersteinTwoProbability (0 : ℝ))
    (t : ℝ≥0) :
    @Kernel Path ℝ (wienerFiltration t) (inferInstance : MeasurableSpace ℝ) := by
  let : MeasurableSpace Path := wienerFiltration t
  refine ⟨(fun ω ↦ ((population c T σ μ t ω).toProbabilityMeasure : Measure ℝ)), ?_⟩
  exact Measure.measurable_of_measurable_coe _ (fun _ hS ↦
    population_measurable_apply c T σ μ t hS)

/-- The actual full-common-history population kernel is a native Markov kernel, with each output
already constructed in the original finite-second-moment law domain. -/
@[main_result, folklore]
theorem populationKernel_markov (c T σ : ℝ) (μ : WassersteinTwoProbability (0 : ℝ))
    (t : ℝ≥0) : @IsMarkovKernel Path ℝ (wienerFiltration t)
      (inferInstance : MeasurableSpace ℝ) (populationKernel c T σ μ t) := by
  refine ⟨fun ω ↦ ?_⟩
  change IsProbabilityMeasure ((population c T σ μ t ω).toProbabilityMeasure : Measure ℝ)
  infer_instance

/-- An actual original common-noise mean-field equilibrium is constructed on the canonical
Wiener and native P2 initial-state product. The population is its original conditional state
law given the full common history; original progressive control-state feasibility, finite
attained expected cost and comparison against every original finite-cost feasible deviation
are proved. -/
@[main_result, folklore]
theorem exists_common_noise_equilibrium {c σ : ℝ} (hc : 0 ≤ c) (T : ℝ≥0)
    (μ : WassersteinTwoProbability (0 : ℝ)) :
    ∃ m : ℝ≥0 → Path → WassersteinTwoProbability (0 : ℝ),
    ∃ A : Path × ℝ → MeanFieldLQ.Control (T : ℝ),
    ∃ Y : ℝ≥0 → Path × ℝ → ℝ,
      (∀ᵐ ω ∂wienerMeasure, m 0 ω = μ) ∧ FeasiblePair T σ μ A Y ∧
      Integrable (originalCost c T m A Y)
        (wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ)) ∧
      (∀ t ≤ T, ∀ φ : ℝ → ℝ, Measurable φ → ∀ C : ℝ, (∀ x, |φ x| ≤ C) →
        (fun z : Path × ℝ ↦ ∫ x, φ x ∂((m t z.1).toProbabilityMeasure : Measure ℝ))
          =ᵐ[wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ)]
            (wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ))[
              fun z ↦ φ (Y t z) | commonSigma t]) ∧
      (∀ B : Path × ℝ → MeanFieldLQ.Control (T : ℝ),
        ∀ Z : ℝ≥0 → Path × ℝ → ℝ, FeasiblePair T σ μ B Z →
          Integrable (originalCost c T m B Z)
            (wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ)) →
            (∫ z, originalCost c T m A Y z
              ∂(wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ))) ≤
                ∫ z, originalCost c T m B Z z
                  ∂(wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ))) := by
  refine ⟨population c T σ μ, optimalControl c T μ, particle c T σ μ,
    population_initial c T σ μ, optimal_feasible c σ T μ,
    optimal_cost_integrable hc T μ, ?_, ?_⟩
  · intro t _ φ hφ C hC
    exact conditional_population c T σ μ t φ hφ C hC
  · intro B Z hZ hcost
    exact expected_original_cost_minimal hc T μ B Z hZ hcost

/-- Every original stochastic feasible state has the original integral-state cost, almost
surely, for any prescribed conditional population flow. -/
@[folklore]
theorem FeasiblePair.cost_eq {T : ℝ≥0} {σ : ℝ} {μ : WassersteinTwoProbability (0 : ℝ)}
    {A : Path × ℝ → MeanFieldLQ.Control (T : ℝ)} {Y : ℝ≥0 → Path × ℝ → ℝ}
    (hY : FeasiblePair T σ μ A Y) (c : ℝ)
    (m : ℝ≥0 → Path → WassersteinTwoProbability (0 : ℝ)) :
    ∀ᵐ z ∂(wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ)),
      originalCost c T m A Y z = originalCost c T m A (controlledState T σ A) z := by
  filter_upwards [hY.2.2] with z hz
  unfold originalCost
  rw [hz T le_rfl]

/-- Against the constructed actual conditional population, finite-cost original feasible pairs
attain the expected minimum exactly when their native L2 control classes equal the
constructed optimum almost surely. -/
@[main_result, folklore]
theorem expected_cost_eq_iff {c σ : ℝ} (hc : 0 ≤ c) (T : ℝ≥0)
    (μ : WassersteinTwoProbability (0 : ℝ))
    (A : Path × ℝ → MeanFieldLQ.Control (T : ℝ)) (Y : ℝ≥0 → Path × ℝ → ℝ)
    (hY : FeasiblePair T σ μ A Y)
    (hcost : Integrable (originalCost c T (population c T σ μ) A Y)
      (wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ))) :
    ((∫ z, originalCost c T (population c T σ μ) A Y z
      ∂(wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ))) =
        ∫ z, originalCost c T (population c T σ μ) (optimalControl c T μ)
          (particle c T σ μ) z
            ∂(wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ))) ↔
      A =ᵐ[wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ)] optimalControl c T μ := by
  constructor
  · intro he
    have hg : Integrable (fun z ↦ originalCost c T (population c T σ μ) A Y z -
        MeanFieldLQ.value c T z.2 (Lions.mean μ))
        (wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ)) :=
      hcost.sub (value_integrable c T μ)
    have hn : ∀ᵐ z ∂(wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ)),
        0 ≤ originalCost c T (population c T σ μ) A Y z -
          MeanFieldLQ.value c T z.2 (Lions.mean μ) := by
      filter_upwards [original_cost_verification hc T μ A Y hY] with z hz
      exact sub_nonneg.mpr hz
    have hi : (∫ z, (originalCost c T (population c T σ μ) A Y z -
        MeanFieldLQ.value c T z.2 (Lions.mean μ))
        ∂(wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ))) = 0 := by
      rw [integral_sub hcost (value_integrable c T μ), he]
      simp_rw [optimal_cost hc T μ]
      exact sub_self _
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn hg).mp hi
    filter_upwards [hz, hY.cost_eq c (population c T σ μ)] with z hz hEq
    change originalCost c T (population c T σ μ) A Y z -
      MeanFieldLQ.value c T z.2 (Lions.mean μ) = 0 at hz
    rw [hEq, originalCost_controlled] at hz
    exact (MeanFieldLQ.controlCost_eq_value_iff hc T.2 z.2 (Lions.mean μ) (A z)).mp
      (sub_eq_zero.mp hz)
  · intro hA
    apply integral_congr_ae
    filter_upwards [hY.cost_eq c (population c T σ μ), hA] with z hEq hz
    rw [hEq, originalCost_controlled, hz, optimal_cost hc T μ]
    exact MeanFieldLQ.controlCost_optimal hc T.2 z.2 (Lions.mean μ)

/-- For the constructed actual conditional population, an original feasible pair attaining the
expected minimum has the original optimal physical state at every horizon time on one event
of probability one. This is not uniqueness of all mean-field equilibria. -/
@[main_result, folklore]
theorem expected_cost_eq_state {c σ : ℝ} (hc : 0 ≤ c) (T : ℝ≥0)
    (μ : WassersteinTwoProbability (0 : ℝ))
    (A : Path × ℝ → MeanFieldLQ.Control (T : ℝ)) (Y : ℝ≥0 → Path × ℝ → ℝ)
    (hY : FeasiblePair T σ μ A Y)
    (hcost : Integrable (originalCost c T (population c T σ μ) A Y)
      (wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ)))
    (he : (∫ z, originalCost c T (population c T σ μ) A Y z
      ∂(wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ))) =
        ∫ z, originalCost c T (population c T σ μ) (optimalControl c T μ)
          (particle c T σ μ) z ∂(wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ))) :
    ∀ᵐ z ∂(wienerMeasure.prod (μ.toProbabilityMeasure : Measure ℝ)),
      ∀ t ≤ T, Y t z = particle c T σ μ t z := by
  have hA := (expected_cost_eq_iff hc T μ A Y hY hcost).mp he
  filter_upwards [hA, hY.2.2] with z hz hZ t ht
  rw [hZ t ht]
  change MeanFieldLQ.trajectory T z.2 (A z) t + σ * z.1 t = _
  rw [hz]
  exact optimal_controlled_state c σ T μ ht z

/-- Removing the original common Wiener displacement from the constructed integral state leaves
an actual absolutely continuous physical drift primitive on the original horizon. -/
@[folklore]
theorem controlledState_drift_absolutelyContinuous (T : ℝ≥0) (σ : ℝ)
    (A : Path × ℝ → MeanFieldLQ.Control (T : ℝ)) (z : Path × ℝ) :
    AbsolutelyContinuousOnInterval
      (fun s : ℝ ↦ controlledState T σ A (Real.toNNReal s) z -
        σ * z.1 (Real.toNNReal s)) 0 T := by
  apply (MeanFieldLQ.trajectory_absolutelyContinuous T.2 z.2 (A z)).congr
  intro s hs
  rw [uIcc_of_le T.2] at hs
  simp [controlledState, Real.toNNReal_of_nonneg hs.1]

/-- The original finite-variation state component has the original native time control as
derivative almost everywhere in the physical interior. No derivative of a Wiener path is
asserted. -/
@[folklore]
theorem controlledState_drift_hasDerivAt_ae (T : ℝ≥0) (σ : ℝ)
    (A : Path × ℝ → MeanFieldLQ.Control (T : ℝ)) (z : Path × ℝ) :
    ∀ᵐ s ∂volume, s ∈ Ioo (0 : ℝ) (T : ℝ) →
      HasDerivAt (fun r : ℝ ↦ controlledState T σ A (Real.toNNReal r) z -
        σ * z.1 (Real.toNNReal r)) (A z s) s := by
  filter_upwards [MeanFieldLQ.trajectory_hasDerivAt_ae T.2 z.2 (A z)] with s hD hs
  have he : (fun r : ℝ ↦ controlledState T σ A (Real.toNNReal r) z -
        σ * z.1 (Real.toNNReal r)) =ᶠ[nhds s] MeanFieldLQ.trajectory T z.2 (A z) := by
    filter_upwards [Ioi_mem_nhds hs.1] with r hr
    have hr0 : 0 ≤ r := (show (0 : ℝ) < r from hr).le
    simp [controlledState, Real.toNNReal_of_nonneg hr0]
  exact (hD ⟨hs.1.le, hs.2.le⟩).congr_of_eventuallyEq he


end OptimizationDynamics.CommonNoiseLQ
