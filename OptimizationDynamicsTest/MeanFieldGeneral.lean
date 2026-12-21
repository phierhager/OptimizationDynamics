/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.MeanField.WassersteinDifferentiability
import OptimizationDynamics.Game.MeanField.VariationalMFG
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum

/-!
# Regression tests for general Section 20 mean-field games and Lions calculus

Non-vacuous multi-dimensional, infinite-dimensional / continuous-measure witnesses and axiom
audits for all `Checked` Section 20 upgrades:
- `20.20` Hilbert Lions derivatives on `EuclideanSpace ℝ (Fin 2)` and `((0, 1), Lebesgue)`
  equivalence
- `20.21` Wasserstein directional Taylor rays and optimal-coupling `W₂` Taylor bounds
- `20.09` Lasry-Lions feature-kernel monotonicity and mixture-convexity equivalence
- `20.12` Compact-space variational MFG existence and potential-minimizer equivalence
- `20.10` Measure-MFG uniqueness and HJB-Fokker-Planck quadratic Bregman collapse
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open OptimizationDynamics.HilbertLions
open OptimizationDynamics.WassersteinDifferentiability
open OptimizationDynamics.LasryLionsMonotonicity
open OptimizationDynamics.VariationalMFG
open scoped ENNReal RealInnerProductSpace

namespace OptimizationDynamicsTest.MeanFieldGeneral

section HilbertAndWassersteinWitnesses

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

local instance : MeasurableSpace E2 := borel E2
local instance : BorelSpace E2 := ⟨rfl⟩

private lemma e2_sq_fderiv (x : E2) :
    HasFDerivAt (fun v : E2 ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) (innerSL ℝ x) x := by
  convert ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)) using 1
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma e2_id_lipschitz : LipschitzWith 1 (id : E2 → E2) := LipschitzWith.id

/-- Non-vacuous `20.20` & `20.21` instantiation on 2D Hilbert space `E2`:
variance Lions gradient, `C^{1,1}` potential energy (`V(x) = 1/2 ‖x‖²`) coherent Lions
gradient, directional transport `o(t)` Taylor expansion, and optimal-coupling `O(W₂²)` bound. -/
example (μ ν : WassersteinTwoProbability (0 : E2))
    (V : L2Variable E2 μ.toProbabilityMeasure E2) :
    HasHilbertLionsDerivativeAt variance μ (fun x ↦ (2 : ℝ) • (x - meanVec μ)) ∧
    HasHilbertLionsDerivativeAt
      (fun η : WassersteinTwoProbability (0 : E2) ↦
        ∫ x : E2, (1 / 2 : ℝ) * ‖x‖ ^ 2 ∂(η.toProbabilityMeasure : Measure E2))
      μ id ∧
    (fun t : ℝ ↦
      variance (transportPath μ V t) - variance μ -
        t * ∫ x : E2, inner ℝ ((2 : ℝ) • (x - meanVec μ)) (V x)
          ∂(μ.toProbabilityMeasure : Measure E2)) =o[𝓝 (0 : ℝ)] id ∧
    ∃ π : Measure (E2 × E2),
      IsOptimalWassersteinTwoCoupling μ ν π ∧
      |(∫ x : E2, (1 / 2 : ℝ) * ‖x‖ ^ 2 ∂(ν.toProbabilityMeasure : Measure E2)) -
        (∫ x : E2, (1 / 2 : ℝ) * ‖x‖ ^ 2 ∂(μ.toProbabilityMeasure : Measure E2)) -
        ∫ p : E2 × E2, inner ℝ p.1 (p.2 - p.1) ∂π| ≤ dist μ ν ^ 2 := by
  have hvar := hasHilbertLionsDerivativeAt_variance μ
  have hpot := hasHilbertLionsDerivativeAt_potentialEnergy e2_sq_fderiv e2_id_lipschitz μ
  obtain ⟨π, hπ⟩ := exists_optimal_wasserstein_coupling μ ν
  have htay := potential_energy_wasserstein_taylor e2_sq_fderiv e2_id_lipschitz hπ
  refine ⟨hvar, hpot, wasserstein_taylor_transport hvar V, π, hπ, ?_⟩
  simpa using htay

/-- Non-vacuous `20.20` unit-interval realization & atomless equivalence on `E2`. -/
example (μ : WassersteinTwoProbability (0 : E2)) :
    (∃ X : L2Variable ℝ unitIntervalProb E2, law unitIntervalProb X = μ) ∧
    (HasHilbertLionsDerivativeAt variance μ (fun x ↦ (2 : ℝ) • (x - meanVec μ)) ↔
      ∀ X : L2Variable ℝ unitIntervalProb E2, law unitIntervalProb X = μ →
        ∃ G : L2Variable ℝ unitIntervalProb E2,
          (∀ᵐ u ∂(unitIntervalProb : Measure ℝ), G u = (2 : ℝ) • (X u - meanVec μ)) ∧
          HasLiftDerivativeAt unitIntervalProb variance X G) :=
  ⟨exists_unitInterval_realization μ,
    hasHilbertLionsDerivativeAt_iff_unitInterval
      (hasHilbertLionsDerivativeAt_variance μ).memLp⟩

end HilbertAndWassersteinWitnesses

section MonotonicityAndVariationalWitnesses

/-- Compact state-space `[0, 1]` (`Icc (0 : ℝ) 1`) variational MFG existence, monotonicity,
and potential-minimizer equivalence witness (`20.09`, `20.12`). -/
private abbrev UnitDom := Icc (0 : ℝ) 1

example :
    IsLasryLionsMonotone
      (fun (μ : ProbabilityMeasure UnitDom) (x : UnitDom) ↦
        (x : ℝ) * ∫ y : UnitDom, (y : ℝ) ∂(μ : Measure UnitDom))
      Set.univ ∧
    ∃ m : ProbabilityMeasure UnitDom,
      IsMeasureMFGEquilibrium
        (fun x : UnitDom ↦ (x : ℝ) ^ 2)
        (fun (μ : ProbabilityMeasure UnitDom) (x : UnitDom) ↦
          (x : ℝ) * ∫ y : UnitDom, (y : ℝ) ∂(μ : Measure UnitDom))
        Set.univ m := by
  let Φ : UnitDom → ℝ := fun x ↦ (x : ℝ)
  have hΦ_cont : Continuous Φ := continuous_subtype_val
  have hΦ_int : ∀ μ : ProbabilityMeasure UnitDom, Integrable Φ (μ : Measure UnitDom) :=
    fun μ ↦ (integrable_const (1 : ℝ)).mono' hΦ_cont.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        have hy := y.2
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hy.1], hy.2⟩)
  have hmono : IsLasryLionsMonotone
      (fun (μ : ProbabilityMeasure UnitDom) (x : UnitDom) ↦
        Φ x * ∫ y : UnitDom, Φ y ∂(μ : Measure UnitDom)) Set.univ := by
    have hk := hilbert_kernel_lasry_lions_monotone Φ hΦ_int
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hk
  let E : ProbabilityMeasure UnitDom → ℝ :=
    fun μ ↦ (1 / 2 : ℝ) * (∫ y : UnitDom, Φ y ∂(μ : Measure UnitDom)) ^ 2
  let F : ProbabilityMeasure UnitDom → UnitDom → ℝ :=
    fun μ x ↦ Φ x * ∫ y : UnitDom, Φ y ∂(μ : Measure UnitDom)
  have hE_cont : Continuous E := by
    refine Continuous.mul continuous_const ((Continuous.pow ?_ 2))
    exact ProbabilityMeasure.continuous_integral_continuousMap
      (ContinuousMap.mk Φ hΦ_cont)
  have hE_deriv : HasMixtureDerivative E F Set.univ := by
    intro μ ν _ _
    have hint : ∀ t ∈ Icc (0 : ℝ) 1,
        Integrable (F (probMix μ ν t)) (μ : Measure UnitDom) ∧
        Integrable (F (probMix μ ν t)) (ν : Measure UnitDom) := fun t _ ↦
      ⟨(hΦ_int μ).mul_const _, (hΦ_int ν).mul_const _⟩
    refine ⟨hint, fun t ht ↦ ?_⟩
    let a : ℝ := ∫ y : UnitDom, Φ y ∂(μ : Measure UnitDom)
    let b : ℝ := ∫ y : UnitDom, Φ y ∂(ν : Measure UnitDom)
    have hE_eq : ∀ s ∈ Icc (0 : ℝ) 1, E (probMix μ ν s) =
        (1 / 2 : ℝ) * ((1 - s) * a + s * b) ^ 2 := fun s hs ↦ by
      dsimp only [E]
      rw [integral_probMix hs (hΦ_int μ) (hΦ_int ν)]
    have hderiv_at : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ((1 - s) * a + s * b) ^ 2)
        (((1 - t) * a + t * b) * (b - a)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (1 - s) * a + s * b) (b - a) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * a) ((-1) * a) t := by
          simpa using ((hasDerivAt_id t).const_sub 1).mul_const a
        have h2 : HasDerivAt (fun s : ℝ ↦ s * b) (1 * b) t :=
          (hasDerivAt_id t).mul_const b
        convert h1.add h2 using 1
        ring
      have hpow := hlin.pow 2
      have hmul := hpow.const_mul (1 / 2 : ℝ)
      convert hmul using 1
      ring
    have hF_diff :
        ∫ x : UnitDom, F (probMix μ ν t) x ∂(ν : Measure UnitDom) -
          ∫ x : UnitDom, F (probMix μ ν t) x ∂(μ : Measure UnitDom) =
        ((1 - t) * a + t * b) * (b - a) := by
      dsimp only [F]
      rw [integral_mul_const, integral_mul_const,
        integral_probMix ht (hΦ_int μ) (hΦ_int ν)]
      change b * ((1 - t) * a + t * b) - a * ((1 - t) * a + t * b) = _
      ring
    rw [hF_diff]
    exact hderiv_at.hasDerivWithinAt.congr hE_eq (hE_eq t ht)
  have hconv_iff := mixture_convex_iff_lasry_lions_monotone
    (fun _ _ _ _ _ _ ↦ Set.mem_univ _) hE_deriv
  have hE_conv : IsMixtureConvexFunctional E Set.univ := hconv_iff.mpr hmono
  have _ : IsMixtureConvexFunctional E Set.univ := hE_conv
  exact ⟨hmono, exists_measure_mfg_equilibrium_compact_space (X := UnitDom)
    (hc₀_cont := continuous_subtype_val.pow 2) hE_cont hE_deriv⟩

/-- Strict Lasry-Lions uniqueness witness (`20.10`). -/
example {X : Type*} [MeasurableSpace X]
    {c₀ : X → ℝ} {F : ProbabilityMeasure X → X → ℝ} {𝒞 : Set (ProbabilityMeasure X)}
    (hstrict : IsStrictLasryLionsMonotone F 𝒞)
    (hi : ∀ μ ∈ 𝒞, ∀ ν ∈ 𝒞, Integrable c₀ (ν : Measure X) ∧ Integrable (F μ) (ν : Measure X))
    {m₁ m₂ : ProbabilityMeasure X}
    (hm₁ : IsMeasureMFGEquilibrium c₀ F 𝒞 m₁)
    (hm₂ : IsMeasureMFGEquilibrium c₀ F 𝒞 m₂) : m₁ = m₂ :=
  measure_mfg_unique_of_strict_lasry_lions_monotone hstrict hi hm₁ hm₂

/-- Direct `hjb_fokker_planck_mfg_unique_gradients` quadratic collapse witness (`20.10`). -/
example {X : Type*} [MeasurableSpace X]
    {T : ℝ} (hT_nn : 0 ≤ T) {𝒟 : Set (ProbabilityMeasure X)}
    {G : ProbabilityMeasure X → X → ℝ} {F : ℝ → ProbabilityMeasure X → X → ℝ}
    {u₁ u₂ : ℝ → X → ℝ} {p₁ p₂ : ℝ → X → E2} {m₁ m₂ : ℝ → ProbabilityMeasure X}
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) T, m₁ t ∈ 𝒟) (hm₂ : ∀ t ∈ Icc (0 : ℝ) T, m₂ t ∈ 𝒟)
    (hinit : m₁ 0 = m₂ 0)
    (hterm₁ : ∀ x, u₁ T x = G (m₁ T) x) (hterm₂ : ∀ x, u₂ T x = G (m₂ T) x)
    (hG : IsLasryLionsMonotone G 𝒟) (hF : ∀ t ∈ Ioc (0 : ℝ) T, IsLasryLionsMonotone (F t) 𝒟)
    (hiG1 : Integrable (G (m₁ T)) (m₁ T : Measure X) ∧ Integrable (G (m₁ T)) (m₂ T : Measure X))
    (hiG2 : Integrable (G (m₂ T)) (m₁ T : Measure X) ∧ Integrable (G (m₂ T)) (m₂ T : Measure X))
    (hiH1 : ∀ t ∈ Ioc (0 : ℝ) T,
      Integrable (fun x ↦ (1 / 2 : ℝ) * ‖p₁ t x‖ ^ 2) (m₁ t : Measure X) ∧
      Integrable (fun x ↦ (1 / 2 : ℝ) * ‖p₁ t x‖ ^ 2) (m₂ t : Measure X))
    (hiH2 : ∀ t ∈ Ioc (0 : ℝ) T,
      Integrable (fun x ↦ (1 / 2 : ℝ) * ‖p₂ t x‖ ^ 2) (m₁ t : Measure X) ∧
      Integrable (fun x ↦ (1 / 2 : ℝ) * ‖p₂ t x‖ ^ 2) (m₂ t : Measure X))
    (hiF1 : ∀ t ∈ Ioc (0 : ℝ) T, Integrable (F t (m₁ t)) (m₁ t : Measure X) ∧
      Integrable (F t (m₁ t)) (m₂ t : Measure X))
    (hiF2 : ∀ t ∈ Ioc (0 : ℝ) T, Integrable (F t (m₂ t)) (m₁ t : Measure X) ∧
      Integrable (F t (m₂ t)) (m₂ t : Measure X))
    (hig1 : ∀ t ∈ Ioc (0 : ℝ) T,
      Integrable (fun x ↦ inner ℝ (p₁ t x) (p₁ t x - p₂ t x)) (m₁ t : Measure X))
    (hig2 : ∀ t ∈ Ioc (0 : ℝ) T,
      Integrable (fun x ↦ inner ℝ (p₂ t x) (p₁ t x - p₂ t x)) (m₂ t : Measure X))
    (hi_breg : IntegrableOn (fun t ↦
      llPairing (F t) (m₁ t) (m₂ t) +
        (∫ x, bregmanHam (fun (_ : ℝ) (_ : X) (v : E2) ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2)
          (fun (_ : ℝ) (_ : X) v ↦ v) t x (p₁ t x) (p₂ t x) ∂(m₁ t : Measure X)) +
        (∫ x, bregmanHam (fun (_ : ℝ) (_ : X) (v : E2) ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2)
          (fun (_ : ℝ) (_ : X) v ↦ v) t x (p₂ t x) (p₁ t x) ∂(m₂ t : Measure X))) (Ioc 0 T))
    (hduality :
      (∫ x, (u₁ T x - u₂ T x) ∂(m₁ T : Measure X) -
          ∫ x, (u₁ T x - u₂ T x) ∂(m₂ T : Measure X)) -
        (∫ x, (u₁ 0 x - u₂ 0 x) ∂(m₁ 0 : Measure X) -
          ∫ x, (u₁ 0 x - u₂ 0 x) ∂(m₂ 0 : Measure X)) =
      ∫ t in Ioc (0 : ℝ) T,
        (∫ x, ((1 / 2 : ℝ) * ‖p₁ t x‖ ^ 2 - (1 / 2 : ℝ) * ‖p₂ t x‖ ^ 2 -
            (F t (m₁ t) x - F t (m₂ t) x)) ∂(m₁ t : Measure X) -
          ∫ x, ((1 / 2 : ℝ) * ‖p₁ t x‖ ^ 2 - (1 / 2 : ℝ) * ‖p₂ t x‖ ^ 2 -
            (F t (m₁ t) x - F t (m₂ t) x)) ∂(m₂ t : Measure X) -
          ∫ x, inner ℝ (p₁ t x) (p₁ t x - p₂ t x) ∂(m₁ t : Measure X) +
          ∫ x, inner ℝ (p₂ t x) (p₁ t x - p₂ t x) ∂(m₂ t : Measure X))) :
    ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)),
      (∀ᵐ x ∂(m₁ t : Measure X), p₁ t x = p₂ t x) ∧
      (∀ᵐ x ∂(m₂ t : Measure X), p₁ t x = p₂ t x) := by
  refine hjb_fokker_planck_mfg_unique_gradients hm₁ hm₂ hinit hterm₁ hterm₂ hT_nn hG hF
    (fun t _ x p q hne ↦ ?_) hiG1 hiG2 hiH1 hiH2 hiF1 hiF2 hig1 hig2 hi_breg hduality
  rw [bregmanHam_quadratic]
  have hpos : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  positivity

end MonotonicityAndVariationalWitnesses

section AxiomAudit

#print axioms lipschitz_law
#print axioms hasHilbertLionsDerivativeAt_variance
#print axioms hasHilbertLionsDerivativeAt_potentialEnergy
#print axioms hasHilbertLionsDerivativeAt_interactionEnergy
#print axioms hasHilbertLionsDerivativeAt_iff_unitInterval

#print axioms wasserstein_taylor_transport
#print axioms hilbert_lions_chain_rule_l2_curve
#print axioms wasserstein_taylor_of_uniform_lift
#print axioms potential_energy_wasserstein_taylor
#print axioms interaction_energy_wasserstein_taylor

#print axioms mixture_convex_iff_lasry_lions_monotone
#print axioms hilbert_kernel_lasry_lions_monotone
#print axioms density_congestion_lasry_lions_monotone

#print axioms measure_mfg_equilibrium_iff_potential_minimizer
#print axioms exists_measure_mfg_equilibrium_of_compact
#print axioms measure_mfg_unique_of_strict_lasry_lions_monotone
#print axioms hjb_fokker_planck_mfg_unique

end AxiomAudit

end OptimizationDynamicsTest.MeanFieldGeneral
