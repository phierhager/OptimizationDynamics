/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.MeanField.ContinuousFictitiousPlay
import OptimizationDynamics.Convergence.MeanField.MeasureMirrorDescent
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Tactic.NormNum

/-!
# Regression tests for continuous-state mean-field learning (`20.16`, `20.17`)

Concrete non-vacuous instances and `#print axioms` audits for every `@[main_result]` in:
- `ContinuousFictitiousPlay` (`20.16`): continuous-state discounted potential MFG on
  `[0, 1] × [0, 1]` with action-driven state transitions `a ↦ diracProba a`, quadratic
  tracking cost `(x - a)²` and mean-interaction congestion `x · mean(μ)`, checking `O(1/n)`
  and `O(log n / n)` potential bounds, `[K, 2K]` best-iterate exploitability and full-history
  deviation bounds, potential limit, and subsequential weak equilibrium convergence.
- `MeasureMirrorDescent` (`20.17`): atomless continuous-state entropic mirror descent on `ℝ`
  with uniform reference `μ₀ = volume|_{[0,1]}` and tilted comparator `ρ = μ₀.tilted g`,
  checking regret, `O(1/√N)` potential and monotone VI rates, `O(1/n)` relatively smooth
  last-iterate convergence for the quadratic moment potential, and `#print axioms` audits.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open OptimizationDynamics OptimizationDynamics.ContinuousMFG
open OptimizationDynamics.LasryLionsMonotonicity

namespace OptimizationDynamicsTest.ContinuousMeanFieldLearning

section ContinuousFictitiousPlayTest

private abbrev UnitDom := Icc (0 : ℝ) 1

private def x₀ : UnitDom := ⟨0, by simp⟩

private def mean (μ : ProbabilityMeasure UnitDom) : ℝ :=
  ∫ y : UnitDom, (y : ℝ) ∂(μ : Measure UnitDom)

private lemma continuous_mean : Continuous mean :=
  ProbabilityMeasure.continuous_integral_continuousMap
    (⟨Subtype.val, continuous_subtype_val⟩ : C(UnitDom, ℝ))

private lemma integrable_val (μ : ProbabilityMeasure UnitDom) :
    Integrable (fun y : UnitDom ↦ (y : ℝ)) (μ : Measure UnitDom) :=
  (integrable_const (1 : ℝ)).mono' continuous_subtype_val.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by
      have hy := y.2
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hy.1], hy.2⟩)

private lemma mean_mem_Icc (μ : ProbabilityMeasure UnitDom) : mean μ ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact integral_nonneg fun y ↦ y.2.1
  · calc
      mean μ ≤ ∫ _ : UnitDom, (1 : ℝ) ∂(μ : Measure UnitDom) :=
        integral_mono_of_nonneg (ae_of_all _ fun y ↦ y.2.1) (integrable_const 1)
          (ae_of_all _ fun y ↦ y.2.2)
      _ = 1 := by simp

/-- Continuous-state discounted MFG on `[0, 1] × [0, 1]`: deterministic action-selected
transitions `diracProba a`, quadratic tracking cost `(x - a)²` plus linear congestion
`x · mean(μ)`. -/
private def G₀ : ContinuousStateMFG UnitDom UnitDom where
  init := diracProba x₀
  discount := 1 / 2
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num
  cost x a μ := ((x : ℝ) - a) ^ 2 + (x : ℝ) * mean μ
  cost_continuous :=
    (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).sub
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).pow 2).add
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
        (continuous_mean.comp continuous_snd))
  transition _ a _ := diracProba a
  transition_continuous :=
    continuous_diracProba.comp (continuous_snd.comp continuous_fst)

private lemma hasMixtureDerivative_sq_mean :
    HasMixtureDerivative (fun μ ↦ (1 / 2 : ℝ) * mean μ ^ 2)
      (fun μ (x : UnitDom) ↦ (x : ℝ) * mean μ) univ := by
  intro μ ν _ _
  refine ⟨fun t _ ↦ ⟨(integrable_val μ).mul_const _, (integrable_val ν).mul_const _⟩,
    fun t ht ↦ ?_⟩
  have hmean : ∀ s ∈ Icc (0 : ℝ) 1,
      mean (probMix μ ν s) = (1 - s) * mean μ + s * mean ν :=
    fun s hs ↦ integral_probMix hs (integrable_val μ) (integrable_val ν)
  have hderiv : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ((1 - s) * mean μ + s * mean ν) ^ 2)
      (((1 - t) * mean μ + t * mean ν) * (mean ν - mean μ)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 - s) * mean μ + s * mean ν)
        (mean ν - mean μ) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * mean μ) ((-1) * mean μ) t := by
        simpa using ((hasDerivAt_id t).const_sub 1).mul_const (mean μ)
      have h2 : HasDerivAt (fun s : ℝ ↦ s * mean ν) (1 * mean ν) t :=
        (hasDerivAt_id t).mul_const (mean ν)
      convert h1.add h2 using 1
      ring
    convert (hlin.pow 2).const_mul (1 / 2 : ℝ) using 1
    ring
  have hdiff :
      ∫ x : UnitDom, (x : ℝ) * mean (probMix μ ν t) ∂(ν : Measure UnitDom) -
        ∫ x : UnitDom, (x : ℝ) * mean (probMix μ ν t) ∂(μ : Measure UnitDom) =
      ((1 - t) * mean μ + t * mean ν) * (mean ν - mean μ) := by
    rw [integral_mul_const, integral_mul_const, hmean t ht]
    change mean ν * _ - mean μ * _ = _
    ring
  rw [hdiff]
  exact hderiv.hasDerivWithinAt.congr (fun s hs ↦ by simp only [hmean s hs])
    (by simp only [hmean t ht])

private lemma G₀_potential :
    IsContinuousPotentialMFG G₀ (fun p ↦ ((p.1 : ℝ) - p.2) ^ 2)
      (fun μ ↦ (1 / 2 : ℝ) * mean μ ^ 2) (fun μ (x : UnitDom) ↦ (x : ℝ) * mean μ) where
  transition_indep _ _ _ _ := rfl
  cost_eq _ _ _ := rfl
  continuous_c₀ :=
    ((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).pow 2
  hasMixtureDerivative := hasMixtureDerivative_sq_mean

private lemma G₀_monotone :
    IsLasryLionsMonotone (fun μ (x : UnitDom) ↦ (x : ℝ) * mean μ) univ := by
  have hk := hilbert_kernel_lasry_lions_monotone (fun x : UnitDom ↦ (x : ℝ)) integrable_val
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm, mean] using hk

private lemma G₀_smooth :
    IsMixtureSmooth (fun μ (x : UnitDom) ↦ (x : ℝ) * mean μ) univ 1 := by
  intro μ ν _ _ t ht
  have hmean : mean (probMix μ ν t) = (1 - t) * mean μ + t * mean ν :=
    integral_probMix ht (integrable_val μ) (integrable_val ν)
  have hslope : ∀ s ∈ Icc (0 : ℝ) 1,
      mixtureSlope (fun η (x : UnitDom) ↦ (x : ℝ) * mean η) μ ν s =
        ((1 - s) * mean μ + s * mean ν) * (mean ν - mean μ) := by
    intro s hs
    have hms : mean (probMix μ ν s) = (1 - s) * mean μ + s * mean ν :=
      integral_probMix hs (integrable_val μ) (integrable_val ν)
    simp only [mixtureSlope]
    rw [integral_mul_const, integral_mul_const]
    change mean ν * mean (probMix μ ν s) - mean μ * mean (probMix μ ν s) = _
    rw [hms]
    ring
  rw [hslope t ht, hslope 0 ⟨le_rfl, zero_le_one⟩]
  have heq : ((1 - t) * mean μ + t * mean ν) * (mean ν - mean μ) -
      ((1 - 0) * mean μ + 0 * mean ν) * (mean ν - mean μ) = t * (mean ν - mean μ) ^ 2 := by
    ring
  rw [heq, one_mul]
  have hμ := mean_mem_Icc μ
  have hν := mean_mem_Icc ν
  have hsq : (mean ν - mean μ) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_le]
    exact ⟨by linarith [hμ.2, hν.1], by linarith [hμ.1, hν.2]⟩
  nlinarith [ht.1]

private def ν₀ : ProbabilityMeasure (UnitDom × UnitDom) :=
  policyOccupancy G₀ G₀.init (fun _ ↦ x₀) measurable_const

private lemma ν₀_feasible : IsDiscountedOccupancy G₀ G₀.init ν₀ :=
  policyOccupancy_isDiscountedOccupancy G₀ G₀.init (fun _ ↦ x₀) measurable_const

private lemma cont_sq_mean :
    Continuous fun μ : ProbabilityMeasure UnitDom ↦ (1 / 2 : ℝ) * mean μ ^ 2 :=
  (continuous_mean.pow 2).const_mul _

private def c₀ : UnitDom × UnitDom → ℝ := fun p ↦ ((p.1 : ℝ) - p.2) ^ 2

private def Φ₀ : ProbabilityMeasure UnitDom → ℝ := fun μ ↦ (1 / 2 : ℝ) * mean μ ^ 2

private def F₀ : ProbabilityMeasure UnitDom → UnitDom → ℝ :=
  fun μ x ↦ (x : ℝ) * mean μ

/-- `20.16` continuous-state regression check: both `2/(n+2)` and `1/(n+1)` fictitious play on
`G₀` achieve explicit potential bounds, `[K, 2K]` full-history exploitability bounds, potential
value convergence, and subsequential equilibrium convergence. -/
example (n : ℕ) (hn : 1 ≤ n) (z : ProbabilityMeasure (UnitDom × UnitDom))
    (hz : IsDiscountedOccupancy G₀ G₀.init z) :
    (potentialValue Φ₀ c₀ (continuousFictitiousPlay G₀ twoDivSchedule ν₀ n) -
      potentialValue Φ₀ c₀ z ≤ 2 * 1 / ((n : ℝ) + 2)) ∧
    (potentialValue Φ₀ c₀ (continuousFictitiousPlay G₀ equalWeightSchedule ν₀ n) -
      potentialValue Φ₀ c₀ z ≤ 1 * (1 + Real.log n) / (2 * n)) :=
  ⟨continuousFictitiousPlay_potential_le_two_div G₀ G₀_potential G₀_monotone G₀_smooth
      ν₀_feasible hz hn,
    continuousFictitiousPlay_potential_le_inv_succ G₀ G₀_potential G₀_monotone G₀_smooth
      ν₀_feasible hz hn⟩

example (K : ℕ) (hK : 1 ≤ K) :
    (∃ k ∈ Finset.Icc K (2 * K),
      exploitability G₀ (continuousFictitiousPlay G₀ twoDivSchedule ν₀ k) ≤
        4 * 1 / ((K : ℝ) + 2) ∧
      ∀ σ : HistoryPolicy UnitDom UnitDom,
        ∫ p, G₀.cost p.1 p.2 (marginalX (continuousFictitiousPlay G₀ twoDivSchedule ν₀ k))
            ∂(continuousFictitiousPlay G₀ twoDivSchedule ν₀ k :
              Measure (UnitDom × UnitDom)) ≤
          historyReturn G₀ (marginalX (continuousFictitiousPlay G₀ twoDivSchedule ν₀ k)) σ +
            4 * 1 / ((K : ℝ) + 2)) ∧
    (∃ k ∈ Finset.Icc K (2 * K),
      exploitability G₀ (continuousFictitiousPlay G₀ equalWeightSchedule ν₀ k) ≤
        1 * (2 + Real.log K) / K ∧
      ∀ σ : HistoryPolicy UnitDom UnitDom,
        ∫ p, G₀.cost p.1 p.2
              (marginalX (continuousFictitiousPlay G₀ equalWeightSchedule ν₀ k))
            ∂(continuousFictitiousPlay G₀ equalWeightSchedule ν₀ k :
              Measure (UnitDom × UnitDom)) ≤
          historyReturn G₀
              (marginalX (continuousFictitiousPlay G₀ equalWeightSchedule ν₀ k)) σ +
            1 * (2 + Real.log K) / K) :=
  ⟨continuousFictitiousPlay_exists_exploitability_le_two_div G₀ G₀_potential cont_sq_mean
      G₀_monotone G₀_smooth ν₀_feasible hK,
    continuousFictitiousPlay_exists_exploitability_le_inv_succ G₀ G₀_potential cont_sq_mean
      G₀_monotone G₀_smooth ν₀_feasible hK⟩

example :
    ((∃ ν_eq : ProbabilityMeasure (UnitDom × UnitDom),
      IsContinuousMFGEquilibrium G₀ (marginalX ν_eq) ν_eq ∧
      Tendsto
        (fun n ↦ potentialValue Φ₀ c₀ (continuousFictitiousPlay G₀ twoDivSchedule ν₀ n))
        atTop (𝓝 (potentialValue Φ₀ c₀ ν_eq))) ∧
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto
        (fun m ↦ exploitability G₀ (continuousFictitiousPlay G₀ twoDivSchedule ν₀ (φ m)))
        atTop (𝓝 0) ∧
      ∃ ν_lim : ProbabilityMeasure (UnitDom × UnitDom),
        MapClusterPt ν_lim atTop
          (fun m ↦ continuousFictitiousPlay G₀ twoDivSchedule ν₀ (φ m)) ∧
        IsContinuousMFGEquilibrium G₀ (marginalX ν_lim) ν_lim)) ∧
    ((∃ ν_eq : ProbabilityMeasure (UnitDom × UnitDom),
      IsContinuousMFGEquilibrium G₀ (marginalX ν_eq) ν_eq ∧
      Tendsto
        (fun n ↦
          potentialValue Φ₀ c₀ (continuousFictitiousPlay G₀ equalWeightSchedule ν₀ n))
        atTop (𝓝 (potentialValue Φ₀ c₀ ν_eq))) ∧
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto
        (fun m ↦
          exploitability G₀ (continuousFictitiousPlay G₀ equalWeightSchedule ν₀ (φ m)))
        atTop (𝓝 0) ∧
      ∃ ν_lim : ProbabilityMeasure (UnitDom × UnitDom),
        MapClusterPt ν_lim atTop
          (fun m ↦ continuousFictitiousPlay G₀ equalWeightSchedule ν₀ (φ m)) ∧
        IsContinuousMFGEquilibrium G₀ (marginalX ν_lim) ν_lim)) :=
  ⟨continuousFictitiousPlay_tendsto_equilibrium_two_div G₀ G₀_potential cont_sq_mean
      G₀_monotone G₀_smooth ν₀_feasible,
    continuousFictitiousPlay_tendsto_equilibrium_inv_succ G₀ G₀_potential cont_sq_mean
      G₀_monotone G₀_smooth ν₀_feasible⟩

#print axioms continuousFictitiousPlay_potential_le_two_div
#print axioms continuousFictitiousPlay_potential_le_inv_succ
#print axioms continuousFictitiousPlay_exists_exploitability_le_two_div
#print axioms continuousFictitiousPlay_exists_exploitability_le_inv_succ
#print axioms continuousFictitiousPlay_tendsto_equilibrium_two_div
#print axioms continuousFictitiousPlay_tendsto_equilibrium_inv_succ

end ContinuousFictitiousPlayTest

section MeasureMirrorDescentTest

open OptimizationDynamics.MeasureMirrorDescent

private def unif01 : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Icc (0 : ℝ) 1), ⟨by simp⟩⟩

private def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

private lemma measurable_clamp01 : Measurable clamp01 :=
  measurable_const.max (measurable_const.min measurable_id)

private lemma abs_clamp01_le (x : ℝ) : |clamp01 x| ≤ 1 := by
  rw [abs_le]
  constructor
  · exact le_trans (by norm_num) (le_max_left 0 _)
  · exact max_le (by norm_num) (min_le_left 1 x)

private lemma integrable_exp_clamp01 :
    Integrable (fun x : ℝ ↦ Real.exp (clamp01 x)) (unif01 : Measure ℝ) := by
  refine Integrable.of_bound
    (Real.continuous_exp.measurable.comp measurable_clamp01).aestronglyMeasurable
    (Real.exp 1) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr ((abs_le.mp (abs_clamp01_le x)).2)

private def tiltedCmp : ProbabilityMeasure ℝ :=
  ⟨(unif01 : Measure ℝ).tilted clamp01, isProbabilityMeasure_tilted integrable_exp_clamp01⟩

private lemma tiltedCmp_ac : (tiltedCmp : Measure ℝ) ≪ (unif01 : Measure ℝ) :=
  tilted_absolutelyContinuous (unif01 : Measure ℝ) clamp01

private lemma tiltedCmp_integrable_llr :
    Integrable (llr (tiltedCmp : Measure ℝ) (unif01 : Measure ℝ))
      (tiltedCmp : Measure ℝ) := by
  have hae : llr ((unif01 : Measure ℝ).tilted clamp01) (unif01 : Measure ℝ)
      =ᵐ[(unif01 : Measure ℝ)]
      fun x ↦ clamp01 x - Real.log (∫ z, Real.exp (clamp01 z) ∂(unif01 : Measure ℝ)) +
        llr (unif01 : Measure ℝ) (unif01 : Measure ℝ) x :=
    llr_tilted_left Measure.AbsolutelyContinuous.rfl integrable_exp_clamp01
      measurable_clamp01.aemeasurable
  have hae_tilted : llr (tiltedCmp : Measure ℝ) (unif01 : Measure ℝ)
      =ᵐ[(tiltedCmp : Measure ℝ)]
      fun x ↦ clamp01 x - Real.log (∫ z, Real.exp (clamp01 z) ∂(unif01 : Measure ℝ)) := by
    filter_upwards [tiltedCmp_ac.ae_le hae, tiltedCmp_ac.ae_le (llr_self (unif01 : Measure ℝ))]
      with x hx1 hx2
    change llr ((unif01 : Measure ℝ).tilted clamp01) (unif01 : Measure ℝ) x = _
    simp [hx1, hx2]
  refine (integrable_congr hae_tilted).mpr ?_
  refine (Integrable.of_bound measurable_clamp01.aestronglyMeasurable 1
    (ae_of_all _ abs_clamp01_le)).sub (integrable_const _)

private def F_quad (μ : ProbabilityMeasure ℝ) (x : ℝ) : ℝ :=
  (∫ y, clamp01 y ∂(μ : Measure ℝ)) * clamp01 x

private lemma measurable_F_quad (μ : ProbabilityMeasure ℝ) : Measurable (F_quad μ) :=
  measurable_clamp01.const_mul _

private lemma abs_F_quad_le (μ : ProbabilityMeasure ℝ) (x : ℝ) : |F_quad μ x| ≤ 1 := by
  rw [F_quad, abs_mul]
  have h1 : |∫ y, clamp01 y ∂(μ : Measure ℝ)| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le_const (μ := (μ : Measure ℝ)) (f := clamp01)
      (C := 1) (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using abs_clamp01_le y)
    simpa using h
  have h2 : |clamp01 x| ≤ 1 := abs_clamp01_le x
  nlinarith [abs_nonneg (∫ y, clamp01 y ∂(μ : Measure ℝ)), abs_nonneg (clamp01 x)]

private lemma mono_F_quad : IsLasryLionsMonotone F_quad Set.univ := by
  intro μ ν _ _
  have hll : llPairing F_quad μ ν =
      (∫ x, clamp01 x ∂(μ : Measure ℝ) - ∫ x, clamp01 x ∂(ν : Measure ℝ)) ^ 2 := by
    unfold llPairing F_quad
    simp only [integral_const_mul]
    ring
  rw [hll]
  exact sq_nonneg _

/-- `20.17` atomless continuous-state regression check: entropic mirror descent on `ℝ` with
`μ₀ = volume|_{[0,1]}` and tilted comparator `tiltedCmp` satisfies regret, `O(1/√N)` monotone
VI gap, and `O(1/n)` last-iterate potential error for the quadratic moment potential. -/
example (N : ℕ) (hN : 0 < N) :
    (∑ n ∈ Finset.range N,
      (∫ x, F_quad (mirrorDescent F_quad (1 / 2) unif01 n) x
          ∂(mirrorDescent F_quad (1 / 2) unif01 n : Measure ℝ) -
        ∫ x, F_quad (mirrorDescent F_quad (1 / 2) unif01 n) x ∂(tiltedCmp : Measure ℝ)) ≤
      kl tiltedCmp unif01 / (1 / 2) + (N : ℝ) * (1 / 2) * 1 ^ 2 / 2) ∧
    (∫ x, F_quad tiltedCmp x
          ∂(mdAverage F_quad (1 / Real.sqrt N) unif01 N : Measure ℝ) -
        ∫ x, F_quad tiltedCmp x ∂(tiltedCmp : Measure ℝ) ≤
      (kl tiltedCmp unif01 / 1 + 1 * 1 ^ 2 / 2) / Real.sqrt N) ∧
    ((1 / 2 : ℝ) *
        (∫ x, clamp01 x ∂(mirrorDescent F_quad (1 / 2) unif01 N : Measure ℝ)) ^ 2 -
      (1 / 2 : ℝ) * (∫ x, clamp01 x ∂(tiltedCmp : Measure ℝ)) ^ 2 ≤
      kl tiltedCmp unif01 / ((1 / 2 : ℝ) * (N : ℝ))) := by
  refine ⟨mirrorDescent_regret_le (by norm_num) measurable_F_quad abs_F_quad_le
      tiltedCmp_ac tiltedCmp_integrable_llr N,
    mirrorDescent_averaged_vi_gap_sqrt_le (by norm_num) measurable_F_quad abs_F_quad_le
      mono_F_quad tiltedCmp_ac tiltedCmp_integrable_llr hN, ?_⟩
  have h := quadraticMoment_mirror_descent_last_iterate_le (g := clamp01) (Bg := 1) (κ := 1)
    (η := 1 / 2) (by norm_num) (by norm_num) (by norm_num) measurable_clamp01 abs_clamp01_le
    tiltedCmp_ac tiltedCmp_integrable_llr hN
  change (1 / 2 : ℝ) *
      (∫ x, clamp01 x ∂(mirrorDescent (fun μ x ↦
        (1 : ℝ) * (∫ y, clamp01 y ∂(μ : Measure ℝ)) * clamp01 x)
        (1 / 2) unif01 N : Measure ℝ)) ^ 2 - _ ≤ _ at h
  simp only [one_mul] at h
  exact h

#print axioms mirrorDescent_regret_le
#print axioms mirrorDescent_averaged_potential_gap_le
#print axioms mirrorDescent_averaged_potential_gap_sqrt_le
#print axioms mirrorDescent_best_iterate_potential_gap_le
#print axioms mirrorDescent_best_iterate_potential_gap_sqrt_le
#print axioms mirrorDescent_averaged_vi_gap_le
#print axioms mirrorDescent_averaged_vi_gap_sqrt_le
#print axioms mirrorDescent_relative_smooth_last_iterate_le
#print axioms quadraticMoment_mirror_descent_last_iterate_le

end MeasureMirrorDescentTest

end OptimizationDynamicsTest.ContinuousMeanFieldLearning
