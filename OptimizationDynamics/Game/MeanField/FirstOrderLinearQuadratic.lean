/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.MeanFieldLinearQuadratic
public import OptimizationDynamics.Game.MeanField.Lions
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import OptimizationDynamics.Meta.Provenance

/-!
# Constructed first-order linear-quadratic mean-field games and master values

Original agents have dynamics `x′ = a`, all native L² time controls, kinetic
cost `a²/2` and terminal coupling `c (x - mean μ_T)²/2`. The finite horizon
and terminal weight are nonnegative. Any native real P2 initial law constructs
an actual W2-continuous population flow, original optimal controls and their
physical states. Original mean preservation discharges population consistency.

The actual attained value solves the coupled HJB and weak zero-diffusion
Fokker–Planck equations, with comparisons against all original admissible
controls and absolutely continuous physical states. Its coherent native Lions
derivative solves the first-order master equation for every current P2 law.
No diffusion, density, generic nonlinear PDE, common noise or higher measure
derivative result is asserted.
-/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal SchwartzMap
namespace OptimizationDynamics.MeanFieldLQ

/-- The actual native L² initial-state variable for the constructed optimal population
velocities. -/
def velocityVariable (c T : ℝ) (μ : WassersteinTwoProbability (0 : ℝ)) :
    Lions.L2Variable μ.toProbabilityMeasure :=
  -riccati c T • (Lions.identityVariable μ -
    Lp.const 2 (μ.toProbabilityMeasure : Measure ℝ) (Lions.mean μ))

/-- The actual native P2 law of initial agents transported by their constructed optimal
controls. -/
def population (c T : ℝ) (μ : WassersteinTwoProbability (0 : ℝ)) (t : ℝ) :
    WassersteinTwoProbability (0 : ℝ) := Lions.transportPath μ (velocityVariable c T μ) t

/-- The physical state trajectory from each original initial state and initial population mean. -/
def particle (c T : ℝ) (μ : WassersteinTwoProbability (0 : ℝ)) (t x : ℝ) : ℝ :=
  x - t * riccati c T * (x - Lions.mean μ)

/-- The actual optimal feedback at the original time, current state and current population mean. -/
def feedback (c T t x : ℝ) (μ : WassersteinTwoProbability (0 : ℝ)) : ℝ :=
  -riccati c (T - t) * (x - Lions.mean μ)

/-- The attained original remaining-horizon value as a function of the current native P2
population law. -/
def masterValue (c T t x : ℝ) (μ : WassersteinTwoProbability (0 : ℝ)) : ℝ :=
  value c (T - t) x (Lions.mean μ)

/-- The computed coherent Lions spatial derivative of the actual population-dependent value. -/
def masterLawDerivative (c T t x : ℝ) (μ : WassersteinTwoProbability (0 : ℝ)) (_v : ℝ) : ℝ :=
  -riccati c (T - t) * (x - Lions.mean μ)

/-- The native L² velocity variable realizes the original centered initial-state formula almost
everywhere. -/
@[folklore]
theorem velocityVariable_ae (c T : ℝ) (μ : WassersteinTwoProbability (0 : ℝ)) :
    velocityVariable c T μ =ᵐ[(μ.toProbabilityMeasure : Measure ℝ)]
      fun x ↦ -riccati c T * (x - Lions.mean μ) := by
  filter_upwards [Lp.coeFn_smul (-riccati c T)
    (Lions.identityVariable μ - Lp.const 2 (μ.toProbabilityMeasure : Measure ℝ) (Lions.mean μ)),
    Lp.coeFn_sub (Lions.identityVariable μ)
      (Lp.const 2 (μ.toProbabilityMeasure : Measure ℝ) (Lions.mean μ)),
    Lions.identityVariable_ae μ,
    Lp.coeFn_const 2 (μ.toProbabilityMeasure : Measure ℝ) (Lions.mean μ)] with x hs hd hx hm
  change (-riccati c T • (Lions.identityVariable μ -
    Lp.const 2 (μ.toProbabilityMeasure : Measure ℝ) (Lions.mean μ))) x = _
  rw [hs]
  change -riccati c T * ((Lions.identityVariable μ -
    Lp.const 2 (μ.toProbabilityMeasure : Measure ℝ) (Lions.mean μ)) x) = _
  simp only [hd, Pi.sub_apply, hx, hm, Function.const_apply, id_eq]

/-- The native population is exactly the push-forward of the original initial law by the actual
particle trajectory. -/
@[folklore]
theorem population_toMeasure (c T : ℝ) (μ : WassersteinTwoProbability (0 : ℝ)) (t : ℝ) :
    ((population c T μ t).toProbabilityMeasure : Measure ℝ) =
      (μ.toProbabilityMeasure : Measure ℝ).map (particle c T μ t) := by
  rw [population, Lions.transportPath_toMeasure]
  apply Measure.map_congr
  filter_upwards [velocityVariable_ae c T μ] with x hx
  simp only [hx, particle]
  ring

/-- The native mean functional computes the actual mean of a constant original probability-space
variable. -/
@[folklore]
theorem meanLinearMap_const (μ : ProbabilityMeasure ℝ) (m : ℝ) :
    Lions.meanLinearMap μ (Lp.const 2 (μ : Measure ℝ) m) = m := by
  rw [Lions.meanLinearMap_apply]
  rw [integral_congr_ae (Lp.coeFn_const 2 (μ : Measure ℝ) m)]
  simp

/-- The constructed population velocity has mean zero under the original initial probability. -/
@[folklore]
theorem mean_velocityVariable (c T : ℝ) (μ : WassersteinTwoProbability (0 : ℝ)) :
    Lions.meanLinearMap μ.toProbabilityMeasure (velocityVariable c T μ) = 0 := by
  have hm : Lions.meanLinearMap μ.toProbabilityMeasure (Lions.identityVariable μ) =
      Lions.mean μ := by
    rw [← Lions.mean_law, Lions.law_identityVariable]
  simp only [velocityVariable, map_smul, map_sub, hm, meanLinearMap_const,
    sub_self, smul_zero]

/-- The original native population mean is preserved by the actual constructed dynamics. -/
@[folklore]
theorem population_mean (c T : ℝ) (μ : WassersteinTwoProbability (0 : ℝ)) (t : ℝ) :
    Lions.mean (population c T μ t) = Lions.mean μ := by
  have hm : Lions.meanLinearMap μ.toProbabilityMeasure (Lions.identityVariable μ) =
      Lions.mean μ := by rw [← Lions.mean_law, Lions.law_identityVariable]
  simp only [population, Lions.transportPath, Lions.mean_law, Lions.affineRV,
    map_add, map_smul, hm, mean_velocityVariable, smul_zero, add_zero]

/-- At time zero the actual constructed native population equals the prescribed original law. -/
@[folklore]
theorem population_initial (c T : ℝ) (μ : WassersteinTwoProbability (0 : ℝ)) :
    population c T μ 0 = μ := by
  simp only [population, Lions.transportPath, Lions.affineRV, zero_smul, add_zero,
    Lions.law_identityVariable]

/-- Every physical particle path is the actual original state of its constructed optimal native
L² time control. -/
@[folklore]
theorem particle_trajectory {T t : ℝ} (ht : 0 ≤ t) (tT : t ≤ T) (c x : ℝ)
    (μ : WassersteinTwoProbability (0 : ℝ)) :
    trajectory T x (optimalControl c T x (Lions.mean μ)) t = particle c T μ t x := by
  rw [optimalControl, trajectory_constant ht tT, particle]
  ring

/-- The actual physical particle trajectory has its computed original optimal velocity. -/
@[folklore]
theorem hasDerivAt_particle (c T : ℝ) (μ : WassersteinTwoProbability (0 : ℝ)) (x t : ℝ) :
    HasDerivAt (fun s ↦ particle c T μ s x) (-riccati c T * (x - Lions.mean μ)) t := by
  have he := ((((hasDerivAt_id t).mul_const (riccati c T)).mul_const
    (x - Lions.mean μ)).const_sub x)
  convert! he using 1
  ring

/-- The actual current-law feedback along each original particle path equals its constructed
optimal velocity. -/
@[folklore]
theorem feedback_particle {c T t : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T) (ht : t ≤ T)
    (μ : WassersteinTwoProbability (0 : ℝ)) (x : ℝ) :
    feedback c T t (particle c T μ t x) (population c T μ t) =
      -riccati c T * (x - Lions.mean μ) := by
  rw [feedback, particle, population_mean, riccati, riccati]
  field_simp [ne_of_gt (denominator_pos hc hT),
    ne_of_gt (denominator_pos hc (sub_nonneg.mpr ht))]
  ring

/-- The actual native P2 population curve is Lipschitz in the original W2 metric with its native
L² velocity bound. -/
@[main_result, folklore]
theorem population_lipschitz (c T : ℝ) (μ : WassersteinTwoProbability (0 : ℝ)) :
    LipschitzWith (Real.toNNReal ‖velocityVariable c T μ‖) (population c T μ) := by
  apply LipschitzWith.of_dist_le_mul
  intro t s
  have he := (Lions.lipschitz_law μ.toProbabilityMeasure).dist_le_mul
    (Lions.affineRV μ.toProbabilityMeasure (Lions.identityVariable μ) (velocityVariable c T μ) t)
    (Lions.affineRV μ.toProbabilityMeasure (Lions.identityVariable μ) (velocityVariable c T μ) s)
  have hd :
      Lions.affineRV μ.toProbabilityMeasure (Lions.identityVariable μ) (velocityVariable c T μ) t -
      Lions.affineRV μ.toProbabilityMeasure (Lions.identityVariable μ) (velocityVariable c T μ) s =
      (t - s) • velocityVariable c T μ := by
    simp only [Lions.affineRV, sub_smul]
    abel
  simpa [population, Lions.transportPath, dist_eq_norm, hd, norm_smul, Real.norm_eq_abs,
    mul_comm] using he

/-- The attained original value has the computed coherent Lions derivative in every native L²
realization. -/
@[main_result, folklore]
theorem masterValue_lions_derivative (c T t x : ℝ)
    (μ : WassersteinTwoProbability (0 : ℝ)) :
    Lions.HasLionsDerivativeAt (masterValue c T t x) μ (masterLawDerivative c T t x μ) := by
  have he : HasDerivAt (fun m : ℝ ↦ value c (T - t) x m)
      (-riccati c (T - t) * (x - Lions.mean μ)) (Lions.mean μ) := by
    have hh := (((hasDerivAt_id (Lions.mean μ)).const_sub x).pow 2).const_mul
      (riccati c (T - t) / 2)
    convert! hh using 1
    simp only [id_eq]
    ring
  change Lions.HasLionsDerivativeAt (fun ν ↦ value c (T - t) x (Lions.mean ν)) μ
    (fun _ ↦ -riccati c (T - t) * (x - Lions.mean μ))
  simpa only [mul_one] using
    Lions.HasLionsDerivativeAt.comp μ (Lions.hasLionsDerivativeAt_mean μ) he

/-- The actual attained value solves the original first-order HJB equation for each fixed
current population mean. -/
@[folklore]
theorem masterValue_hamilton_jacobi {c T t : ℝ} (hc : 0 ≤ c) (ht : t ≤ T)
    (x : ℝ) (μ : WassersteinTwoProbability (0 : ℝ)) :
    deriv (fun s ↦ masterValue c T s x μ) t -
      (1 / 2 : ℝ) * (deriv (fun z ↦ masterValue c T t z μ) x) ^ 2 = 0 :=
  hamilton_jacobi hc ht x (Lions.mean μ)

/-- The actual mean-field feedback has zero integral under its original native P2 population. -/
@[folklore]
theorem integral_feedback (c T t : ℝ) (μ : WassersteinTwoProbability (0 : ℝ)) :
    (∫ v, feedback c T t v μ ∂(μ.toProbabilityMeasure : Measure ℝ)) = 0 := by
  have hi : Integrable (fun v : ℝ ↦ v) (μ.toProbabilityMeasure : Measure ℝ) :=
    Lions.integrable_id μ
  have hz : (∫ v, (v - Lions.mean μ) ∂(μ.toProbabilityMeasure : Measure ℝ)) = 0 := by
    calc
      _ = (∫ v : ℝ, v ∂(μ.toProbabilityMeasure : Measure ℝ)) -
          (∫ _ : ℝ, Lions.mean μ ∂(μ.toProbabilityMeasure : Measure ℝ)) :=
        integral_sub hi (integrable_const _)
      _ = 0 := by simp [Lions.mean]
  change (∫ v, (-riccati c (T - t)) * (v - Lions.mean μ)
    ∂(μ.toProbabilityMeasure : Measure ℝ)) = 0
  rw [integral_const_mul, hz, mul_zero]

/-- The original master transport term vanishes by the computed coherent law derivative and
centered population feedback. -/
@[folklore]
theorem master_transport_zero (c T t x : ℝ) (μ : WassersteinTwoProbability (0 : ℝ)) :
    (∫ v, masterLawDerivative c T t x μ v * feedback c T t v μ
      ∂(μ.toProbabilityMeasure : Measure ℝ)) = 0 := by
  rw [show (fun v ↦ masterLawDerivative c T t x μ v * feedback c T t v μ) =
    (fun v ↦ (-riccati c (T - t) * (x - Lions.mean μ)) * feedback c T t v μ) from rfl,
    integral_const_mul, integral_feedback, mul_zero]

/-- The actual attained value and its coherent native Lions derivative solve the original first-
order master equation. -/
@[main_result, folklore]
theorem master_equation {c T t : ℝ} (hc : 0 ≤ c) (ht : t ≤ T)
    (x : ℝ) (μ : WassersteinTwoProbability (0 : ℝ)) :
    deriv (fun s ↦ masterValue c T s x μ) t -
      (1 / 2 : ℝ) * (deriv (fun z ↦ masterValue c T t z μ) x) ^ 2 +
      (∫ v, masterLawDerivative c T t x μ v * feedback c T t v μ
        ∂(μ.toProbabilityMeasure : Measure ℝ)) = 0 := by
  rw [master_transport_zero, add_zero]
  exact masterValue_hamilton_jacobi hc ht x μ

/-- The actual master value satisfies its original population-mean terminal coupling condition. -/
@[folklore]
theorem master_terminal (c T x : ℝ) (μ : WassersteinTwoProbability (0 : ℝ)) :
    masterValue c T T x μ = c / 2 * (x - Lions.mean μ) ^ 2 := by
  rw [masterValue, sub_self, value_terminal]

/-- The actual transported population has a derived weak derivative for every original Schwartz
test, with domination derived from the native second moment. -/
@[folklore]
theorem weak_population_derivative (c T : ℝ) (μ : WassersteinTwoProbability (0 : ℝ))
    (ψ : 𝓢(ℝ, ℝ)) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ v, ψ (particle c T μ s v) ∂(μ.toProbabilityMeasure : Measure ℝ))
      (∫ v, deriv ψ (particle c T μ t v) * (-riccati c T * (v - Lions.mean μ))
        ∂(μ.toProbabilityMeasure : Measure ℝ)) t := by
  let dψ := SchwartzMap.derivCLM ℝ ℝ ψ
  let F : ℝ → ℝ → ℝ := fun s v ↦ ψ (particle c T μ s v)
  let F' : ℝ → ℝ → ℝ := fun s v ↦ dψ (particle c T μ s v) *
    (-riccati c T * (v - Lions.mean μ))
  let bound : ℝ → ℝ := fun v ↦ SchwartzMap.seminorm ℝ 0 0 dψ *
    ‖-riccati c T * (v - Lions.mean μ)‖
  have hp (s : ℝ) : Continuous (particle c T μ s) := by
    change Continuous (fun v : ℝ ↦ v - s * riccati c T * (v - Lions.mean μ))
    fun_prop
  have hF (s : ℝ) : AEStronglyMeasurable (F s) (μ.toProbabilityMeasure : Measure ℝ) :=
    (ψ.continuous.comp (hp s)).aestronglyMeasurable
  have hFint : Integrable (F t) (μ.toProbabilityMeasure : Measure ℝ) :=
    (integrable_const (SchwartzMap.seminorm ℝ 0 0 ψ)).mono' (hF t)
      (ae_of_all _ fun v ↦ ψ.norm_le_seminorm ℝ _)
  have hFp : AEStronglyMeasurable (F' t) (μ.toProbabilityMeasure : Measure ℝ) := by
    apply Continuous.aestronglyMeasurable
    exact (dψ.continuous.comp (hp t)).mul (by fun_prop)
  have hb : Integrable bound (μ.toProbabilityMeasure : Measure ℝ) :=
    (((Lions.integrable_id μ).sub (integrable_const (Lions.mean μ))).const_mul
      (-riccati c T)).norm.const_mul _
  have hd : ∀ᵐ v ∂(μ.toProbabilityMeasure : Measure ℝ), ∀ s ∈ (univ : Set ℝ),
      HasDerivAt (fun u ↦ F u v) (F' s v) s := by
    filter_upwards with v s hs
    exact (ψ.hasDerivAt _).comp s (hasDerivAt_particle c T μ v s)
  have hbound : ∀ᵐ v ∂(μ.toProbabilityMeasure : Measure ℝ), ∀ s ∈ (univ : Set ℝ),
      ‖F' s v‖ ≤ bound v := by
    filter_upwards with v s hs
    dsimp only [F', bound]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (dψ.norm_le_seminorm ℝ _) (norm_nonneg _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (by simp)
    (Eventually.of_forall hF) hFint hFp hbound hb hd).2

/-- The actual native population curve solves the original weak zero-diffusion Fokker–Planck
equation with its own current population feedback. -/
@[main_result, folklore]
theorem fokker_planck {c T t : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T) (ht : t ≤ T)
    (μ : WassersteinTwoProbability (0 : ℝ)) (ψ : 𝓢(ℝ, ℝ)) :
    HasDerivAt (fun s ↦ ∫ v, ψ v ∂((population c T μ s).toProbabilityMeasure : Measure ℝ))
      (∫ v, deriv ψ v * feedback c T t v (population c T μ t)
        ∂((population c T μ t).toProbabilityMeasure : Measure ℝ)) t := by
  have hp (s : ℝ) : Measurable (particle c T μ s) := by
    change Measurable (fun v : ℝ ↦ v - s * riccati c T * (v - Lions.mean μ))
    fun_prop
  have hd : Continuous (deriv ψ) := (SchwartzMap.derivCLM ℝ ℝ ψ).continuous
  have hl : (fun s ↦ ∫ v, ψ v ∂((population c T μ s).toProbabilityMeasure : Measure ℝ)) =
      (fun s ↦ ∫ v, ψ (particle c T μ s v) ∂(μ.toProbabilityMeasure : Measure ℝ)) := by
    funext s
    rw [population_toMeasure, integral_map (hp s).aemeasurable ψ.continuous.aestronglyMeasurable]
  rw [hl]
  have hr : (∫ v, deriv ψ v * feedback c T t v (population c T μ t)
      ∂((population c T μ t).toProbabilityMeasure : Measure ℝ)) =
      ∫ v, deriv ψ (particle c T μ t v) * (-riccati c T * (v - Lions.mean μ))
        ∂(μ.toProbabilityMeasure : Measure ℝ) := by
    have hfunc : AEStronglyMeasurable
        (fun v : ℝ ↦ deriv ψ v * feedback c T t v (population c T μ t))
        ((μ.toProbabilityMeasure : Measure ℝ).map (particle c T μ t)) := by
      apply Continuous.aestronglyMeasurable
      exact hd.mul (by change Continuous (fun v : ℝ ↦
        -riccati c (T - t) * (v - Lions.mean (population c T μ t))); fun_prop)
    have hmap : (∫ v, deriv ψ v * feedback c T t v (population c T μ t)
        ∂(μ.toProbabilityMeasure : Measure ℝ).map (particle c T μ t)) =
        ∫ v, deriv ψ (particle c T μ t v) *
          feedback c T t (particle c T μ t v) (population c T μ t)
            ∂(μ.toProbabilityMeasure : Measure ℝ) :=
      integral_map (hp t).aemeasurable hfunc
    rw [population_toMeasure, hmap]
    apply integral_congr_ae
    filter_upwards with v
    rw [feedback_particle hc hT ht]
  rw [hr]
  exact weak_population_derivative c T μ ψ t

/-- The actual constructed representative-agent control attains its value against the terminal
mean of its own original population law. -/
@[folklore]
theorem equilibrium_optimal_control {c T : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T)
    (μ : WassersteinTwoProbability (0 : ℝ)) (x : ℝ) :
    controlCost c T x (Lions.mean (population c T μ T))
      (optimalControl c T x (Lions.mean μ)) = masterValue c T 0 x μ := by
  rw [population_mean]
  simpa only [masterValue, sub_zero] using controlCost_optimal hc hT x (Lions.mean μ)

/-- The actual equilibrium value bounds every original L² time-control deviation and every
absolutely continuous state satisfying its original ODE. -/
@[folklore]
theorem equilibrium_deviation {c T : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T)
    (μ : WassersteinTwoProbability (0 : ℝ)) (x : ℝ) (a : Control T) {y : ℝ → ℝ}
    (hy : AbsolutelyContinuousOnInterval y 0 T) (hy0 : y 0 = x)
    (hdy : ∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) T → HasDerivAt y (a s) s) :
    masterValue c T 0 x μ ≤
      (1 / 2 : ℝ) * (∫ s, a s ^ 2 ∂(volume.restrict (Icc (0 : ℝ) T))) +
        c / 2 * (y T - Lions.mean (population c T μ T)) ^ 2 := by
  rw [population_mean]
  simpa only [masterValue, sub_zero] using
    value_le_original_cost hc hT x (Lions.mean μ) a hy hy0 hdy

/-- Evaluating the master value along the actual population curve agrees with the original
fixed-mean equilibrium value. -/
@[folklore]
theorem masterValue_on_population (c T t x : ℝ) (μ : WassersteinTwoProbability (0 : ℝ)) :
    masterValue c T t x (population c T μ t) = masterValue c T t x μ := by
  rw [masterValue, population_mean]
  rfl

/-- The actual population equals the original law of the native physical states driven by the
constructed optimal controls. -/
@[folklore]
theorem population_controlled_law {T t : ℝ} (ht : 0 ≤ t) (tT : t ≤ T) (c : ℝ)
    (μ : WassersteinTwoProbability (0 : ℝ)) :
    ((population c T μ t).toProbabilityMeasure : Measure ℝ) =
      (μ.toProbabilityMeasure : Measure ℝ).map
        (fun x ↦ trajectory T x (optimalControl c T x (Lions.mean μ)) t) := by
  rw [population_toMeasure]
  congr 1
  funext x
  exact (particle_trajectory ht tT c x μ).symm

/-- The actual current-law population feedback is the negative spatial derivative of the
original equilibrium value. -/
@[folklore]
theorem feedback_eq_neg_value_derivative (c T t x : ℝ)
    (μ : WassersteinTwoProbability (0 : ℝ)) :
    feedback c T t x (population c T μ t) =
      -deriv (fun z ↦ masterValue c T t z μ) x := by
  rw [feedback, population_mean]
  change -riccati c (T - t) * (x - Lions.mean μ) =
    -deriv (fun z ↦ value c (T - t) z (Lions.mean μ)) x
  rw [(hasDerivAt_value_space c (T - t) x (Lions.mean μ)).deriv]
  ring

/-- Original nonnegative terminal weight, finite nonnegative horizon and an arbitrary real P2
law construct an actual coupled HJB–weak-Fokker–Planck solution, its own-law optimal
controls and verification against all original admissible states and controls. -/
@[main_result, folklore]
theorem exists_coupled_equilibrium {c T : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T)
    (μ : WassersteinTwoProbability (0 : ℝ)) :
    ∃ (u : ℝ → ℝ → ℝ) (m : ℝ → WassersteinTwoProbability (0 : ℝ)) (a : ℝ → Control T),
      m 0 = μ ∧
      (∀ t ∈ Icc (0 : ℝ) T, ((m t).toProbabilityMeasure : Measure ℝ) =
        (μ.toProbabilityMeasure : Measure ℝ).map (fun x ↦ trajectory T x (a x) t)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x,
        deriv (fun s ↦ u s x) t - (1 / 2 : ℝ) * (deriv (u t) x) ^ 2 = 0) ∧
      (∀ x, u T x = c / 2 * (x - Lions.mean (m T)) ^ 2) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ ψ : 𝓢(ℝ, ℝ),
        HasDerivAt (fun s ↦ ∫ v, ψ v ∂((m s).toProbabilityMeasure : Measure ℝ))
          (∫ v, deriv ψ v * (-deriv (u t) v) ∂((m t).toProbabilityMeasure : Measure ℝ)) t) ∧
      (∀ x, controlCost c T x (Lions.mean (m T)) (a x) = u 0 x) ∧
      (∀ x (b : Control T) (y : ℝ → ℝ), AbsolutelyContinuousOnInterval y 0 T →
        y 0 = x → (∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) T → HasDerivAt y (b s) s) →
          u 0 x ≤ (1 / 2 : ℝ) * (∫ s, b s ^ 2 ∂(volume.restrict (Icc (0 : ℝ) T))) +
            c / 2 * (y T - Lions.mean (m T)) ^ 2) := by
  refine ⟨fun t x ↦ masterValue c T t x μ, population c T μ,
    fun x ↦ optimalControl c T x (Lions.mean μ), population_initial c T μ,
    fun t ht ↦ population_controlled_law ht.1 ht.2 c μ,
    fun t ht x ↦ masterValue_hamilton_jacobi hc ht.2 x μ, ?_, ?_,
    equilibrium_optimal_control hc hT μ, ?_⟩
  · intro x
    rw [population_mean]
    exact master_terminal c T x μ
  · intro t ht ψ
    have he := fokker_planck hc hT ht.2 μ ψ
    have hf : (fun v ↦ deriv ψ v * feedback c T t v (population c T μ t)) =
        (fun v ↦ deriv ψ v * (-deriv (fun z ↦ masterValue c T t z μ) v)) := by
      funext v
      rw [feedback_eq_neg_value_derivative]
    rw [hf] at he
    exact he
  · intro x b y hy hy0 hdy
    exact equilibrium_deviation hc hT μ x b hy hy0 hdy

/-- The actual feedback path has optimal native continuation controls at every physical
remaining horizon. -/
@[folklore]
theorem continuation_optimal_control {c T t : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T)
    (ht : t ≤ T) (μ : WassersteinTwoProbability (0 : ℝ)) (x : ℝ) :
    optimalControl c (T - t) (particle c T μ t x) (Lions.mean (population c T μ T)) =
      constantControl (T - t) (-riccati c T * (x - Lions.mean μ)) := by
  rw [optimalControl, population_mean]
  congr 1
  have he := feedback_particle hc hT ht μ x
  simpa only [feedback, population_mean] using he

/-- The original master value is the actual attained least cost over the entire native
remaining-horizon L² control space. -/
@[main_result, folklore]
theorem masterValue_isLeast {c T t : ℝ} (hc : 0 ≤ c) (ht : t ≤ T)
    (x : ℝ) (μ : WassersteinTwoProbability (0 : ℝ)) :
    IsLeast (range (controlCost c (T - t) x (Lions.mean μ))) (masterValue c T t x μ) := by
  refine ⟨⟨optimalControl c (T - t) x (Lions.mean μ), ?_⟩, ?_⟩
  · exact controlCost_optimal hc (sub_nonneg.mpr ht) x (Lions.mean μ)
  · rintro z ⟨a, rfl⟩
    exact controlCost_minimal hc (sub_nonneg.mpr ht) x (Lions.mean μ) a

end OptimizationDynamics.MeanFieldLQ
