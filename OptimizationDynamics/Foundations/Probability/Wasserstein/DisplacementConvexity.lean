/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.Jacobian
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.Probability.Wasserstein.LpMetric
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Displacement Convexity of Potential, Interaction, and Entropy Functionals (`23.09`)

This module proves McCann displacement convexity (`[mccann1997]`, `[villani2009]` Chapter 17) across
all three canonical classes of Wasserstein functionals:

1. **Potential energy** on general geodesic metric spaces
   (`potentialEnergy_lintegral_displacement_convex`, `potentialEnergy_displacement_convex`) and
   **`κ`-convex potential energy** on separable real inner-product spaces
   (`potentialEnergy_kappa_displacement_convex`).
2. **Interaction energy** on arbitrary separable Borel normed spaces for measurable convex
   interaction kernels `W : E → ℝ` (`interactionEnergy_lintegral_displacement_convex`,
   `interactionEnergy_displacement_convex`).
3. **McCann internal / differential entropy and `κ`-convex relative entropy `klDiv`** along
   differentiable monotone-SPD pushforwards `(1 - t) • id + t • φ` on finite-dimensional real
   inner-product spaces:
   * `log_det_convexComb_ge`: spectral-theorem concavity of `t ↦ log det ((1 - t) I + t A)` for
     every symmetric positive-definite linear operator `A` (`[mccann1997]`, Lemma 1.1).
   * `differentialEntropy_displacement_convex`: McCann's theorem for Boltzmann–Shannon entropy.
   * `klDiv_gibbs_kappa_displacement_convex`: `κ`-displacement convexity of
     `InformationTheory.klDiv` against `κ`-log-concave Gibbs reference measures `exp(-V) volume`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology OptimizationDynamics InformationTheory
open scoped ENNReal NNReal unitInterval

namespace ProbabilityTheory

section MetricPotentialDisplacementConvexity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MetricSpace X] [BorelSpace X] in
/-- **Potential energy displacement convexity in `ℝ≥0∞` (`23.09`).** Along any coupling `π` of
`(μ, ν)` and measurable geodesic interpolation `γ · t`, any measurable geodesically convex
nonnegative-truncated potential `V : X → ℝ` has `ENNReal.ofReal ∘ V` convex along `μ_t`. -/
theorem potentialEnergy_lintegral_displacement_convex
    {γ : X × X → unitInterval → X}
    (hγ_meas : ∀ t : unitInterval, Measurable (fun z : X × X ↦ γ z t))
    {π : Measure (X × X)} {μ ν : Measure X}
    (hπ : IsCoupling π μ ν) {V : X → ℝ} (hV_meas : Measurable V)
    (hV_conv : ∀ x y : X, ∀ t : unitInterval,
      V (γ (x, y) t) ≤ (1 - (t : ℝ)) * V x + (t : ℝ) * V y) (t : unitInterval) :
    ∫⁻ x : X, ENNReal.ofReal (V x) ∂(π.map (fun z : X × X ↦ γ z t)) ≤
      ENNReal.ofReal (1 - (t : ℝ)) * (∫⁻ x : X, ENNReal.ofReal (V x) ∂μ) +
        ENNReal.ofReal (t : ℝ) * (∫⁻ y : X, ENNReal.ofReal (V y) ∂ν) := by
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have h1t : (0 : ℝ) ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  rw [lintegral_map (by fun_prop) (hγ_meas t)]
  have hpt (z : X × X) :
      ENNReal.ofReal (V (γ z t)) ≤
        ENNReal.ofReal (1 - (t : ℝ)) * ENNReal.ofReal (V z.1) +
          ENNReal.ofReal (t : ℝ) * ENNReal.ofReal (V z.2) := by
    calc ENNReal.ofReal (V (γ z t))
        ≤ ENNReal.ofReal ((1 - (t : ℝ)) * V z.1 + (t : ℝ) * V z.2) :=
          ENNReal.ofReal_le_ofReal (hV_conv z.1 z.2 t)
      _ ≤ ENNReal.ofReal ((1 - (t : ℝ)) * V z.1) + ENNReal.ofReal ((t : ℝ) * V z.2) :=
          ENNReal.ofReal_add_le
      _ = ENNReal.ofReal (1 - (t : ℝ)) * ENNReal.ofReal (V z.1) +
            ENNReal.ofReal (t : ℝ) * ENNReal.ofReal (V z.2) := by
          rw [ENNReal.ofReal_mul h1t, ENNReal.ofReal_mul ht0]
  calc ∫⁻ z : X × X, ENNReal.ofReal (V (γ z t)) ∂π
      ≤ ∫⁻ z : X × X, (ENNReal.ofReal (1 - (t : ℝ)) * ENNReal.ofReal (V z.1) +
          ENNReal.ofReal (t : ℝ) * ENNReal.ofReal (V z.2)) ∂π := lintegral_mono hpt
    _ = ENNReal.ofReal (1 - (t : ℝ)) * (∫⁻ z : X × X, ENNReal.ofReal (V z.1) ∂π) +
          ENNReal.ofReal (t : ℝ) * (∫⁻ z : X × X, ENNReal.ofReal (V z.2) ∂π) := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
          lintegral_const_mul _ (by fun_prop)]
    _ = ENNReal.ofReal (1 - (t : ℝ)) * (∫⁻ x : X, ENNReal.ofReal (V x) ∂μ) +
          ENNReal.ofReal (t : ℝ) * (∫⁻ y : X, ENNReal.ofReal (V y) ∂ν) := by
        rw [← hπ.map_fst, lintegral_map (by fun_prop) measurable_fst,
          ← hπ.map_snd, lintegral_map (by fun_prop) measurable_snd]

omit [MetricSpace X] [BorelSpace X] in
/-- **Potential energy displacement convexity in `ℝ` (`23.09`).** -/
theorem potentialEnergy_displacement_convex
    {γ : X × X → unitInterval → X}
    (hγ_meas : ∀ t : unitInterval, Measurable (fun z : X × X ↦ γ z t))
    {π : Measure (X × X)} {μ ν : Measure X}
    (hπ : IsCoupling π μ ν) {V : X → ℝ}
    (hV_int_μ : Integrable V μ) (hV_int_ν : Integrable V ν)
    (hV_int_t : ∀ t : unitInterval, Integrable V (π.map (fun z : X × X ↦ γ z t)))
    (hV_conv : ∀ x y : X, ∀ t : unitInterval,
      V (γ (x, y) t) ≤ (1 - (t : ℝ)) * V x + (t : ℝ) * V y) (t : unitInterval) :
    ∫ x : X, V x ∂(π.map (fun z : X × X ↦ γ z t)) ≤
      (1 - (t : ℝ)) * (∫ x : X, V x ∂μ) + (t : ℝ) * (∫ y : X, V y ∂ν) := by
  have h1 : Integrable (fun z : X × X ↦ V z.1) π :=
    (hπ.map_fst ▸ hV_int_μ).comp_measurable measurable_fst
  have h2 : Integrable (fun z : X × X ↦ V z.2) π :=
    (hπ.map_snd ▸ hV_int_ν).comp_measurable measurable_snd
  have ht_int : Integrable (fun z : X × X ↦ V (γ z t)) π :=
    (integrable_map_measure (hV_int_t t).aestronglyMeasurable (hγ_meas t).aemeasurable).mp
      (hV_int_t t)
  rw [integral_map (hγ_meas t).aemeasurable (hV_int_t t).aestronglyMeasurable]
  have hm := integral_mono ht_int ((h1.const_mul (1 - (t : ℝ))).add (h2.const_mul (t : ℝ)))
    fun z ↦ hV_conv z.1 z.2 t
  simp only [Pi.add_apply] at hm
  have hadd := integral_add (h1.const_mul (1 - (t : ℝ))) (h2.const_mul (t : ℝ))
  have heq1 : ∫ z : X × X, V z.1 ∂π = ∫ x : X, V x ∂μ := by
    have h := integral_map (φ := Prod.fst) (μ := π) measurable_fst.aemeasurable
      (by rw [hπ.map_fst]; exact hV_int_μ.aestronglyMeasurable)
    rw [hπ.map_fst] at h
    exact h.symm
  have heq2 : ∫ z : X × X, V z.2 ∂π = ∫ y : X, V y ∂ν := by
    have h := integral_map (φ := Prod.snd) (μ := π) measurable_snd.aemeasurable
      (by rw [hπ.map_snd]; exact hV_int_ν.aestronglyMeasurable)
    rw [hπ.map_snd] at h
    exact h.symm
  calc ∫ z : X × X, V (γ z t) ∂π
      ≤ (1 - (t : ℝ)) * (∫ z : X × X, V z.1 ∂π) + (t : ℝ) * (∫ z : X × X, V z.2 ∂π) := by
        rw [hadd, integral_const_mul, integral_const_mul] at hm
        exact hm
    _ = (1 - (t : ℝ)) * (∫ x : X, V x ∂μ) + (t : ℝ) * (∫ y : X, V y ∂ν) := by
        rw [heq1, heq2]

/-- **Quantitative `κ`-displacement convexity of `κ`-convex potential energy in `W_2` (`23.09`).**
Along an optimal `W_2` coupling in any separable standard Borel Hilbert/inner-product space `H`
(infinite-dimensional included),
`∫ V dμ_t ≤ (1 - t) ∫ V dμ + t ∫ V dν - (κ/2) t(1-t) W_2(μ,ν)^2`. -/
theorem potentialEnergy_kappa_displacement_convex {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [StandardBorelSpace H]
    [Fact ((1 : ℝ) ≤ 2)] {o : H} (μ ν : WassersteinPProbability 2 o)
    {V : H → ℝ} {κ : ℝ}
    (hV_int_μ : Integrable V (μ.toProbabilityMeasure : Measure H))
    (hV_int_ν : Integrable V (ν.toProbabilityMeasure : Measure H))
    (hV_conv : ∀ x y : H, ∀ t : unitInterval,
      V ((1 - (t : ℝ)) • x + (t : ℝ) • y) ≤
        (1 - (t : ℝ)) * V x + (t : ℝ) * V y - (κ / 2) * (t : ℝ) * (1 - (t : ℝ)) * dist x y ^ 2) :
    ∃ path : unitInterval → WassersteinPProbability 2 o,
      path 0 = μ ∧ path 1 = ν ∧
      (∀ s t : unitInterval, dist (path s) (path t) = |(t : ℝ) - (s : ℝ)| * dist μ ν) ∧
      (∀ t : unitInterval,
        Integrable V ((path t).toProbabilityMeasure : Measure H) →
        ∫ x : H, V x ∂((path t).toProbabilityMeasure : Measure H) ≤
          (1 - (t : ℝ)) * (∫ x : H, V x ∂(μ.toProbabilityMeasure : Measure H)) +
            (t : ℝ) * (∫ y : H, V y ∂(ν.toProbabilityMeasure : Measure H)) -
            (κ / 2) * (t : ℝ) * (1 - (t : ℝ)) * dist μ ν ^ 2) := by
  let γ (z : H × H) (t : unitInterval) : H := (1 - (t : ℝ)) • z.1 + (t : ℝ) • z.2
  have hγ_meas (t : unitInterval) : Measurable (fun z : H × H ↦ γ z t) :=
    ((continuous_const.smul continuous_fst).add (continuous_const.smul continuous_snd)).measurable
  have hγ0 (x y : H) : γ (x, y) 0 = x := by simp [γ]
  have hγ1 (x y : H) : γ (x, y) 1 = y := by simp [γ]
  have hγ_speed (x y : H) (s t : unitInterval) :
      dist (γ (x, y) s) (γ (x, y) t) = |(t : ℝ) - (s : ℝ)| * dist x y := by
    dsimp [γ]
    rw [dist_eq_norm]
    have hdiff : ((1 - (s : ℝ)) • x + (s : ℝ) • y) - ((1 - (t : ℝ)) • x + (t : ℝ) • y) =
        ((t : ℝ) - (s : ℝ)) • (x - y) := by module
    rw [hdiff, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
  obtain ⟨π, hπc, hπopt⟩ := WassersteinPProbability.exists_optimal_wassersteinPCoupling 2
    (μ.toProbabilityMeasure : Measure H) (ν.toProbabilityMeasure : Measure H)
  let : IsProbabilityMeasure π := hπc.isProbabilityMeasure
  have hp2 : (0 : ℝ) < 2 := by norm_num
  let pushMeasure (t : unitInterval) : ProbabilityMeasure H :=
    ⟨π.map (fun z : H × H ↦ γ z t),
      (Measure.isProbabilityMeasure_map_iff (hγ_meas t).aemeasurable).mpr inferInstance⟩
  have hmom (t : unitInterval) :
      ∫⁻ x : H, edist x o ^ (2 : ℝ) ∂(pushMeasure t : Measure H) < ⊤ := by
    rw [show (pushMeasure t : Measure H) = π.map (fun z : H × H ↦ γ z t) from rfl,
      lintegral_map (by fun_prop) (hγ_meas t)]
    have hpt (z : H × H) :
        edist (γ z t) o ^ (2 : ℝ) ≤ (2 : ℝ≥0∞) ^ (2 : ℝ) * (edist z.1 z.2 ^ (2 : ℝ) +
          edist z.1 o ^ (2 : ℝ)) := by
      have hd1 : dist (γ z t) z.1 ≤ dist z.1 z.2 := by
        have h0 : dist (γ z t) z.1 = dist (γ z 0) (γ z t) := by rw [hγ0 z.1 z.2, dist_comm]
        rw [h0, hγ_speed z.1 z.2 0 t]
        simpa [abs_of_nonneg t.2.1] using mul_le_of_le_one_left (dist_nonneg (x := z.1) (y := z.2))
          t.2.2
      have htri : edist (γ z t) o ≤ edist z.1 z.2 + edist z.1 o := by
        rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
        exact ENNReal.ofReal_le_ofReal ((dist_triangle (γ z t) z.1 o).trans (add_le_add hd1 le_rfl))
      calc edist (γ z t) o ^ (2 : ℝ) ≤ (edist z.1 z.2 + edist z.1 o) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow htri hp2.le
        _ ≤ (2 : ℝ≥0∞) ^ (2 : ℝ) * (edist z.1 z.2 ^ (2 : ℝ) + edist z.1 o ^ (2 : ℝ)) := by
            have h2max : edist z.1 z.2 + edist z.1 o ≤ 2 * max (edist z.1 z.2) (edist z.1 o) := by
              rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
            calc (edist z.1 z.2 + edist z.1 o) ^ (2 : ℝ)
                ≤ (2 * max (edist z.1 z.2) (edist z.1 o)) ^ (2 : ℝ) :=
                  ENNReal.rpow_le_rpow h2max hp2.le
              _ = (2 : ℝ≥0∞) ^ (2 : ℝ) * max (edist z.1 z.2) (edist z.1 o) ^ (2 : ℝ) :=
                  ENNReal.mul_rpow_of_nonneg _ _ hp2.le
              _ ≤ (2 : ℝ≥0∞) ^ (2 : ℝ) * (edist z.1 z.2 ^ (2 : ℝ) + edist z.1 o ^ (2 : ℝ)) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  rcases le_total (edist z.1 z.2) (edist z.1 o) with h | h
                  · rw [max_eq_right h]; exact le_add_self
                  · rw [max_eq_left h]; exact le_self_add
    have hcost_fin : ∫⁻ z : H × H, edist z.1 z.2 ^ (2 : ℝ) ∂π < ⊤ := by
      rw [hπopt]
      exact WassersteinPProbability.wassersteinPCost_lt_top hp2.le μ.finiteMoment ν.finiteMoment
    have hmom_fin : ∫⁻ z : H × H, edist z.1 o ^ (2 : ℝ) ∂π < ⊤ := by
      have hmap : ∫⁻ z : H × H, edist z.1 o ^ (2 : ℝ) ∂π =
          ∫⁻ x : H, edist x o ^ (2 : ℝ) ∂(μ.toProbabilityMeasure : Measure H) := by
        rw [← hπc.map_fst, lintegral_map (by fun_prop) measurable_fst]
      rw [hmap]; exact μ.finiteMoment
    calc ∫⁻ z : H × H, edist (γ z t) o ^ (2 : ℝ) ∂π
        ≤ ∫⁻ z : H × H, (2 : ℝ≥0∞) ^ (2 : ℝ) * (edist z.1 z.2 ^ (2 : ℝ) +
            edist z.1 o ^ (2 : ℝ)) ∂π := lintegral_mono hpt
      _ = (2 : ℝ≥0∞) ^ (2 : ℝ) * ((∫⁻ z : H × H, edist z.1 z.2 ^ (2 : ℝ) ∂π) +
            (∫⁻ z : H × H, edist z.1 o ^ (2 : ℝ) ∂π)) := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop)]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp2.le ENNReal.coe_ne_top)
          (ENNReal.add_lt_top.mpr ⟨hcost_fin, hmom_fin⟩)
  let path (t : unitInterval) : WassersteinPProbability 2 o := ⟨pushMeasure t, hmom t⟩
  have hpath0 : path 0 = μ := by
    apply WassersteinPProbability.ext; apply Subtype.ext
    change π.map (fun z : H × H ↦ γ z 0) = (μ.toProbabilityMeasure : Measure H)
    have heq : (fun z : H × H ↦ γ z 0) = Prod.fst := funext fun z ↦ hγ0 z.1 z.2
    rw [heq, hπc.map_fst]
  have hpath1 : path 1 = ν := by
    apply WassersteinPProbability.ext; apply Subtype.ext
    change π.map (fun z : H × H ↦ γ z 1) = (ν.toProbabilityMeasure : Measure H)
    have heq : (fun z : H × H ↦ γ z 1) = Prod.snd := funext fun z ↦ hγ1 z.1 z.2
    rw [heq, hπc.map_snd]
  have hdist_le (s t : unitInterval) :
      dist (path s) (path t) ≤ |(t : ℝ) - (s : ℝ)| * dist μ ν := by
    let πst : Measure (H × H) := π.map (fun z : H × H ↦ (γ z s, γ z t))
    have hst_coup : IsCoupling πst ((path s).toProbabilityMeasure : Measure H)
        ((path t).toProbabilityMeasure : Measure H) := by
      let : IsProbabilityMeasure πst :=
        (Measure.isProbabilityMeasure_map_iff
          ((hγ_meas s).prodMk (hγ_meas t)).aemeasurable).mpr inferInstance
      refine ⟨?_, ?_⟩
      · change (π.map _).map Prod.fst = π.map (fun z ↦ γ z s)
        rw [Measure.map_map measurable_fst ((hγ_meas s).prodMk (hγ_meas t))]; rfl
      · change (π.map _).map Prod.snd = π.map (fun z ↦ γ z t)
        rw [Measure.map_map measurable_snd ((hγ_meas s).prodMk (hγ_meas t))]; rfl
    have hedist_le : edist (path s) (path t) ≤ ENNReal.ofReal |(t : ℝ) - (s : ℝ)| * edist μ ν := by
      rw [WassersteinPProbability.edist_eq,
        show edist μ ν = wassersteinPEDist 2 (μ.toProbabilityMeasure : Measure H)
          (ν.toProbabilityMeasure : Measure H) from WassersteinPProbability.edist_eq μ ν]
      have hle_int := wassersteinPEDist_le_lintegral_rpow hp2 hst_coup
      have hmap_cost : ∫⁻ w : H × H, edist w.1 w.2 ^ (2 : ℝ) ∂πst =
          ENNReal.ofReal (|(t : ℝ) - (s : ℝ)| ^ (2 : ℝ)) *
            ∫⁻ z : H × H, edist z.1 z.2 ^ (2 : ℝ) ∂π := by
        dsimp [πst]
        rw [lintegral_map (by fun_prop) ((hγ_meas s).prodMk (hγ_meas t))]
        have hfn : (fun z : H × H ↦ edist (γ z s) (γ z t) ^ (2 : ℝ)) =
            fun z : H × H ↦ ENNReal.ofReal (|(t : ℝ) - (s : ℝ)| ^ (2 : ℝ)) *
              edist z.1 z.2 ^ (2 : ℝ) := by
          funext z
          rw [edist_dist, hγ_speed z.1 z.2 s t, ENNReal.ofReal_mul (abs_nonneg _), ← edist_dist,
            ENNReal.mul_rpow_of_nonneg _ _ hp2.le,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp2.le]
        rw [hfn, lintegral_const_mul _ (by fun_prop)]
      refine hle_int.trans ?_
      rw [hmap_cost, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp2.le),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) 2)
          (one_div_nonneg.mpr hp2.le),
        ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp2.ne', Real.rpow_one, hπopt]
      rfl
    have h_toReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (edist_ne_top μ ν)) hedist_le
    rw [← dist_edist, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      ← dist_edist] at h_toReal
    exact h_toReal
  have hspeed (s t : unitInterval) : dist (path s) (path t) = |(t : ℝ) - (s : ℝ)| * dist μ ν := by
    apply le_antisymm (hdist_le s t)
    wlog hst : (s : ℝ) ≤ (t : ℝ) generalizing s t
    · rw [dist_comm (path s) (path t), abs_sub_comm]
      exact this t s (le_of_not_ge hst)
    have h0s : dist μ (path s) ≤ (s : ℝ) * dist μ ν := by
      have h0_coe : ((0 : unitInterval) : ℝ) = 0 := rfl
      simpa only [hpath0, h0_coe, sub_zero, abs_of_nonneg s.2.1] using hdist_le 0 s
    have ht1 : dist (path t) ν ≤ (1 - (t : ℝ)) * dist μ ν := by
      have h1_coe : ((1 : unitInterval) : ℝ) = 1 := rfl
      have h1t : (0 : ℝ) ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
      simpa only [hpath1, h1_coe, abs_of_nonneg h1t] using hdist_le t 1
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    linarith [dist_triangle μ (path s) ν, dist_triangle (path s) (path t) ν, h0s, ht1]
  have hdist2_int : Integrable (fun z : H × H ↦ dist z.1 z.2 ^ (2 : ℝ)) π := by
    refine ⟨(by fun_prop :
      Measurable (fun z : H × H ↦ dist z.1 z.2 ^ (2 : ℝ))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ Real.rpow_nonneg dist_nonneg _)]
    have h_eq : (fun z : H × H ↦ ENNReal.ofReal (dist z.1 z.2 ^ (2 : ℝ))) =
        fun z ↦ edist z.1 z.2 ^ (2 : ℝ) := by
      funext z; rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp2.le]
    rw [h_eq, hπopt]
    exact WassersteinPProbability.wassersteinPCost_lt_top hp2.le μ.finiteMoment ν.finiteMoment
  have hdist2_eq : ∫ z : H × H, dist z.1 z.2 ^ (2 : ℝ) ∂π = dist μ ν ^ 2 := by
    have hlin : ENNReal.ofReal (∫ z : H × H, dist z.1 z.2 ^ (2 : ℝ) ∂π) =
        wassersteinPCost 2 (μ.toProbabilityMeasure : Measure H)
          (ν.toProbabilityMeasure : Measure H) := by
      rw [ofReal_integral_eq_lintegral_ofReal hdist2_int
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg dist_nonneg _)]
      rw [← hπopt]
      refine lintegral_congr fun z ↦ ?_
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp2.le]
    have hcost_eq : wassersteinPCost 2 (μ.toProbabilityMeasure : Measure H)
        (ν.toProbabilityMeasure : Measure H) = ENNReal.ofReal (dist μ ν ^ 2) := by
      have hfin :=
        WassersteinPProbability.wassersteinPCost_lt_top hp2.le μ.finiteMoment ν.finiteMoment
      have hcost_real : (wassersteinPCost 2 (μ.toProbabilityMeasure : Measure H)
          (ν.toProbabilityMeasure : Measure H)).toReal = dist μ ν ^ 2 := by
        rw [← WassersteinPProbability.dist_rpow_eq_cost μ ν]
        norm_num
      rw [← hcost_real, ENNReal.ofReal_toReal hfin.ne]
    rw [hcost_eq] at hlin
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg _)
      (sq_nonneg _)).mp hlin
  refine ⟨path, hpath0, hpath1, hspeed, fun t ht_int ↦ ?_⟩
  have h1 : Integrable (fun z : H × H ↦ V z.1) π :=
    (hπc.map_fst ▸ hV_int_μ).comp_measurable measurable_fst
  have h2 : Integrable (fun z : H × H ↦ V z.2) π :=
    (hπc.map_snd ▸ hV_int_ν).comp_measurable measurable_snd
  have hvt : Integrable (fun z : H × H ↦ V (γ z t)) π :=
    (integrable_map_measure ht_int.aestronglyMeasurable (hγ_meas t).aemeasurable).mp ht_int
  change ∫ x : H, V x ∂(π.map (fun z : H × H ↦ γ z t)) ≤ _
  rw [integral_map (hγ_meas t).aemeasurable ht_int.aestronglyMeasurable]
  let c : ℝ := (κ / 2) * (t : ℝ) * (1 - (t : ℝ))
  have hrhs_int : Integrable (fun z : H × H ↦
      (1 - (t : ℝ)) * V z.1 + (t : ℝ) * V z.2 - c * dist z.1 z.2 ^ (2 : ℝ)) π :=
    ((h1.const_mul (1 - (t : ℝ))).add (h2.const_mul (t : ℝ))).sub (hdist2_int.const_mul c)
  have hm := integral_mono hvt hrhs_int fun z ↦ by
    simpa [c, Real.rpow_natCast] using hV_conv z.1 z.2 t
  have hsub := integral_sub ((h1.const_mul (1 - (t : ℝ))).add (h2.const_mul (t : ℝ)))
    (hdist2_int.const_mul c)
  have hadd := integral_add (h1.const_mul (1 - (t : ℝ))) (h2.const_mul (t : ℝ))
  simp only [Pi.add_apply] at hsub
  have heq1 : ∫ z : H × H, V z.1 ∂π = ∫ x : H, V x ∂(μ.toProbabilityMeasure : Measure H) := by
    have h := integral_map (φ := Prod.fst) (μ := π) measurable_fst.aemeasurable
      (by rw [hπc.map_fst]; exact hV_int_μ.aestronglyMeasurable)
    rw [hπc.map_fst] at h; exact h.symm
  have heq2 : ∫ z : H × H, V z.2 ∂π = ∫ y : H, V y ∂(ν.toProbabilityMeasure : Measure H) := by
    have h := integral_map (φ := Prod.snd) (μ := π) measurable_snd.aemeasurable
      (by rw [hπc.map_snd]; exact hV_int_ν.aestronglyMeasurable)
    rw [hπc.map_snd] at h; exact h.symm
  have hrhs_eq : ∫ z : H × H,
      ((1 - (t : ℝ)) * V z.1 + (t : ℝ) * V z.2 - c * dist z.1 z.2 ^ (2 : ℝ)) ∂π =
      (1 - (t : ℝ)) * (∫ x : H, V x ∂(μ.toProbabilityMeasure : Measure H)) +
        (t : ℝ) * (∫ y : H, V y ∂(ν.toProbabilityMeasure : Measure H)) -
        c * dist μ ν ^ 2 := by
    have h2sq : ∫ z : H × H, dist z.1 z.2 ^ (2 : ℝ) ∂π = dist μ ν ^ 2 := hdist2_eq
    rw [hsub, hadd, integral_const_mul, integral_const_mul, integral_const_mul,
      heq1, heq2, h2sq]
  exact hm.trans_eq hrhs_eq

end MetricPotentialDisplacementConvexity

section InteractionDisplacementConvexity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Interaction energy displacement convexity in `ℝ≥0∞` (`23.09`, `[mccann1997]`).**
On any separable Borel normed space (infinite-dimensional Banach spaces included), for any
measurable convex interaction kernel `W : E → ℝ`, the interaction energy
`ℱ_W(ρ) := ∫⁻ x, ∫⁻ y, ENNReal.ofReal (W (x - y)) ∂ρ ∂ρ` is displacement convex along any
coupling interpolation `μ_t := π.map (fun z ↦ (1 - t) z.1 + t z.2)`. This differs from
`[mccann1997]` by working over arbitrary separable Borel normed spaces with `ENNReal.ofReal`
truncation rather than smooth compactly supported densities on `ℝ^d`. -/
@[main_result, cite mccann1997
  "Section 2 (Displacement convexity of interaction energy)" (relation := adapted)]
theorem interactionEnergy_lintegral_displacement_convex [SecondCountableTopology E]
    {π : Measure (E × E)} {μ ν : Measure E} [IsProbabilityMeasure π]
    (hπ : IsCoupling π μ ν) {W : E → ℝ} (hW_meas : Measurable W)
    (hW_conv : ConvexOn ℝ Set.univ W) (t : unitInterval) :
    let γ : E × E → E := fun z ↦ (1 - (t : ℝ)) • z.1 + (t : ℝ) • z.2
    let μt : Measure E := π.map γ
    ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (W (x - y)) ∂μt ∂μt ≤
      ENNReal.ofReal (1 - (t : ℝ)) * (∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (W (x - y)) ∂μ ∂μ) +
        ENNReal.ofReal (t : ℝ) * (∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (W (x - y)) ∂ν ∂ν) := by
  intro γ μt
  have hγ_meas : Measurable γ :=
    ((continuous_const.smul continuous_fst).add (continuous_const.smul continuous_snd)).measurable
  let : IsProbabilityMeasure μ := hπ.map_fst ▸
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure ν := hπ.map_snd ▸
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure μt :=
    (Measure.isProbabilityMeasure_map_iff hγ_meas.aemeasurable).mpr inferInstance
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have h1t : (0 : ℝ) ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have h_sum_t : (1 - (t : ℝ)) + (t : ℝ) = 1 := by ring
  have hlhs : ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (W (x - y)) ∂μt ∂μt =
      ∫⁻ w : (E × E) × (E × E), ENNReal.ofReal (W (γ w.1 - γ w.2)) ∂(π.prod π) := by
    rw [← lintegral_prod (fun p : E × E ↦ ENNReal.ofReal (W (p.1 - p.2))) (by fun_prop)]
    dsimp [μt]
    rw [Measure.map_prod_map π π hγ_meas hγ_meas,
      lintegral_map (by fun_prop) (hγ_meas.prodMap hγ_meas)]
    rfl
  have hμ_prod : ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (W (x - y)) ∂μ ∂μ =
      ∫⁻ w : (E × E) × (E × E), ENNReal.ofReal (W (w.1.1 - w.2.1)) ∂(π.prod π) := by
    rw [← lintegral_prod (fun p : E × E ↦ ENNReal.ofReal (W (p.1 - p.2))) (by fun_prop)]
    have hmap : μ.prod μ = (π.prod π).map (Prod.map Prod.fst Prod.fst) := by
      rw [← hπ.map_fst, Measure.map_prod_map π π measurable_fst measurable_fst]
    rw [hmap, lintegral_map (by fun_prop) (measurable_fst.prodMap measurable_fst)]
    rfl
  have hν_prod : ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (W (x - y)) ∂ν ∂ν =
      ∫⁻ w : (E × E) × (E × E), ENNReal.ofReal (W (w.1.2 - w.2.2)) ∂(π.prod π) := by
    rw [← lintegral_prod (fun p : E × E ↦ ENNReal.ofReal (W (p.1 - p.2))) (by fun_prop)]
    have hmap : ν.prod ν = (π.prod π).map (Prod.map Prod.snd Prod.snd) := by
      rw [← hπ.map_snd, Measure.map_prod_map π π measurable_snd measurable_snd]
    rw [hmap, lintegral_map (by fun_prop) (measurable_snd.prodMap measurable_snd)]
    rfl
  have hpt (w : (E × E) × (E × E)) :
      ENNReal.ofReal (W (γ w.1 - γ w.2)) ≤
        ENNReal.ofReal (1 - (t : ℝ)) * ENNReal.ofReal (W (w.1.1 - w.2.1)) +
          ENNReal.ofReal (t : ℝ) * ENNReal.ofReal (W (w.1.2 - w.2.2)) := by
    have hdiff_eq :
        γ w.1 - γ w.2 = (1 - (t : ℝ)) • (w.1.1 - w.2.1) + (t : ℝ) • (w.1.2 - w.2.2) := by
      dsimp [γ]; module
    have hconv := hW_conv.2 (Set.mem_univ (w.1.1 - w.2.1)) (Set.mem_univ (w.1.2 - w.2.2))
      h1t ht0 h_sum_t
    rw [← hdiff_eq, smul_eq_mul, smul_eq_mul] at hconv
    calc ENNReal.ofReal (W (γ w.1 - γ w.2))
        ≤ ENNReal.ofReal ((1 - (t : ℝ)) * W (w.1.1 - w.2.1) + (t : ℝ) * W (w.1.2 - w.2.2)) :=
          ENNReal.ofReal_le_ofReal hconv
      _ ≤ ENNReal.ofReal ((1 - (t : ℝ)) * W (w.1.1 - w.2.1)) +
            ENNReal.ofReal ((t : ℝ) * W (w.1.2 - w.2.2)) := ENNReal.ofReal_add_le
      _ = ENNReal.ofReal (1 - (t : ℝ)) * ENNReal.ofReal (W (w.1.1 - w.2.1)) +
            ENNReal.ofReal (t : ℝ) * ENNReal.ofReal (W (w.1.2 - w.2.2)) := by
          rw [ENNReal.ofReal_mul h1t, ENNReal.ofReal_mul ht0]
  rw [hlhs, hμ_prod, hν_prod]
  calc ∫⁻ w : (E × E) × (E × E), ENNReal.ofReal (W (γ w.1 - γ w.2)) ∂(π.prod π)
      ≤ ∫⁻ w : (E × E) × (E × E),
          (ENNReal.ofReal (1 - (t : ℝ)) * ENNReal.ofReal (W (w.1.1 - w.2.1)) +
            ENNReal.ofReal (t : ℝ) * ENNReal.ofReal (W (w.1.2 - w.2.2))) ∂(π.prod π) :=
          lintegral_mono hpt
    _ = ENNReal.ofReal (1 - (t : ℝ)) *
            (∫⁻ w : (E × E) × (E × E), ENNReal.ofReal (W (w.1.1 - w.2.1)) ∂(π.prod π)) +
          ENNReal.ofReal (t : ℝ) *
            (∫⁻ w : (E × E) × (E × E), ENNReal.ofReal (W (w.1.2 - w.2.2)) ∂(π.prod π)) := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
          lintegral_const_mul _ (by fun_prop)]

/-- **Interaction energy displacement convexity in `ℝ` (`23.09`).** -/
theorem interactionEnergy_displacement_convex [SecondCountableTopology E]
    {π : Measure (E × E)} {μ ν : Measure E} [IsProbabilityMeasure π]
    (hπ : IsCoupling π μ ν) {W : E → ℝ} (hW_conv : ConvexOn ℝ Set.univ W)
    (t : unitInterval)
    (hW_int_μ : Integrable (fun z : E × E ↦ W (z.1 - z.2)) (μ.prod μ))
    (hW_int_ν : Integrable (fun z : E × E ↦ W (z.1 - z.2)) (ν.prod ν))
    (hW_int_t : Integrable (fun z : E × E ↦ W (z.1 - z.2))
      ((π.map (fun z : E × E ↦ (1 - (t : ℝ)) • z.1 + (t : ℝ) • z.2)).prod
        (π.map (fun z : E × E ↦ (1 - (t : ℝ)) • z.1 + (t : ℝ) • z.2)))) :
    let γ : E × E → E := fun z ↦ (1 - (t : ℝ)) • z.1 + (t : ℝ) • z.2
    let μt : Measure E := π.map γ
    ∫ x : E, ∫ y : E, W (x - y) ∂μt ∂μt ≤
      (1 - (t : ℝ)) * (∫ x : E, ∫ y : E, W (x - y) ∂μ ∂μ) +
        (t : ℝ) * (∫ x : E, ∫ y : E, W (x - y) ∂ν ∂ν) := by
  intro γ μt
  have hγ_meas : Measurable γ :=
    ((continuous_const.smul continuous_fst).add (continuous_const.smul continuous_snd)).measurable
  let : IsProbabilityMeasure μ := hπ.map_fst ▸
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure ν := hπ.map_snd ▸
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure μt :=
    (Measure.isProbabilityMeasure_map_iff hγ_meas.aemeasurable).mpr inferInstance
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have h1t : (0 : ℝ) ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have h_sum_t : (1 - (t : ℝ)) + (t : ℝ) = 1 := by ring
  have hmap_μ : μ.prod μ = (π.prod π).map (Prod.map Prod.fst Prod.fst) := by
    rw [← hπ.map_fst, Measure.map_prod_map π π measurable_fst measurable_fst]
  have hmap_ν : ν.prod ν = (π.prod π).map (Prod.map Prod.snd Prod.snd) := by
    rw [← hπ.map_snd, Measure.map_prod_map π π measurable_snd measurable_snd]
  have hmap_t : μt.prod μt = (π.prod π).map (Prod.map γ γ) := by
    dsimp [μt]; rw [Measure.map_prod_map π π hγ_meas hγ_meas]
  have h1 : Integrable (fun w : (E × E) × (E × E) ↦ W (w.1.1 - w.2.1)) (π.prod π) := by
    rw [hmap_μ] at hW_int_μ
    exact (integrable_map_measure hW_int_μ.aestronglyMeasurable
      (measurable_fst.prodMap measurable_fst).aemeasurable).mp hW_int_μ
  have h2 : Integrable (fun w : (E × E) × (E × E) ↦ W (w.1.2 - w.2.2)) (π.prod π) := by
    rw [hmap_ν] at hW_int_ν
    exact (integrable_map_measure hW_int_ν.aestronglyMeasurable
      (measurable_snd.prodMap measurable_snd).aemeasurable).mp hW_int_ν
  have ht' : Integrable (fun w : (E × E) × (E × E) ↦ W (γ w.1 - γ w.2)) (π.prod π) := by
    rw [hmap_t] at hW_int_t
    exact (integrable_map_measure hW_int_t.aestronglyMeasurable
      (hγ_meas.prodMap hγ_meas).aemeasurable).mp hW_int_t
  have hlhs : ∫ x : E, ∫ y : E, W (x - y) ∂μt ∂μt =
      ∫ w : (E × E) × (E × E), W (γ w.1 - γ w.2) ∂(π.prod π) := by
    rw [← integral_prod (fun p : E × E ↦ W (p.1 - p.2)) hW_int_t, hmap_t,
      integral_map (hγ_meas.prodMap hγ_meas).aemeasurable
        (by rw [← hmap_t]; exact hW_int_t.aestronglyMeasurable)]
    rfl
  have heq_μ : ∫ x : E, ∫ y : E, W (x - y) ∂μ ∂μ =
      ∫ w : (E × E) × (E × E), W (w.1.1 - w.2.1) ∂(π.prod π) := by
    rw [← integral_prod (fun p : E × E ↦ W (p.1 - p.2)) hW_int_μ, hmap_μ,
      integral_map (measurable_fst.prodMap measurable_fst).aemeasurable
        (by rw [← hmap_μ]; exact hW_int_μ.aestronglyMeasurable)]
    rfl
  have heq_ν : ∫ x : E, ∫ y : E, W (x - y) ∂ν ∂ν =
      ∫ w : (E × E) × (E × E), W (w.1.2 - w.2.2) ∂(π.prod π) := by
    rw [← integral_prod (fun p : E × E ↦ W (p.1 - p.2)) hW_int_ν, hmap_ν,
      integral_map (measurable_snd.prodMap measurable_snd).aemeasurable
        (by rw [← hmap_ν]; exact hW_int_ν.aestronglyMeasurable)]
    rfl
  have hpt (w : (E × E) × (E × E)) :
      W (γ w.1 - γ w.2) ≤ (1 - (t : ℝ)) * W (w.1.1 - w.2.1) + (t : ℝ) * W (w.1.2 - w.2.2) := by
    have hdiff_eq :
        γ w.1 - γ w.2 = (1 - (t : ℝ)) • (w.1.1 - w.2.1) + (t : ℝ) • (w.1.2 - w.2.2) := by
      dsimp [γ]; module
    simpa [hdiff_eq, smul_eq_mul] using
      hW_conv.2 (Set.mem_univ (w.1.1 - w.2.1)) (Set.mem_univ (w.1.2 - w.2.2)) h1t ht0 h_sum_t
  have hm := integral_mono ht' ((h1.const_mul (1 - (t : ℝ))).add (h2.const_mul (t : ℝ))) hpt
  simp only [Pi.add_apply] at hm
  have hadd := integral_add (h1.const_mul (1 - (t : ℝ))) (h2.const_mul (t : ℝ))
  rw [hlhs, heq_μ, heq_ν]
  rw [hadd, integral_const_mul, integral_const_mul] at hm
  exact hm

end InteractionDisplacementConvexity

section McCannEntropyDisplacementConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Spectral-theorem log-determinant concavity (`[mccann1997]`, Lemma 1.1).**
For any symmetric positive-definite linear operator `A : H →ₗ[ℝ] H` on a finite-dimensional real
inner-product space and any `t ∈ [0, 1]`, the operator `(1 - t) • id + t • A` has strictly positive
determinant satisfying `t * log (det A) ≤ log (det ((1 - t) • id + t • A))`. -/
theorem log_det_convexComb_ge {A : H →ₗ[ℝ] H} (hS : A.IsSymmetric)
    (hpd : ∀ v : H, v ≠ 0 → 0 < inner ℝ v (A v)) (t : unitInterval) :
    0 < LinearMap.det A ∧
      0 < LinearMap.det ((1 - (t : ℝ)) • LinearMap.id + (t : ℝ) • A) ∧
      (t : ℝ) * Real.log (LinearMap.det A) ≤
        Real.log (LinearMap.det ((1 - (t : ℝ)) • LinearMap.id + (t : ℝ) • A)) := by
  let n : ℕ := Module.finrank ℝ H
  let b : OrthonormalBasis (Fin n) ℝ H := hS.eigenvectorBasis rfl
  let ev : Fin n → ℝ := hS.eigenvalues rfl
  have hev_pos (i : Fin n) : 0 < ev i := by
    have hbi : b i ≠ 0 := b.orthonormal.ne_zero i
    have heig := hS.apply_eigenvectorBasis rfl i
    have hin : inner ℝ (b i) (A (b i)) = ev i := by
      change inner ℝ (b i) (A (b i)) = hS.eigenvalues rfl i
      rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
      norm_num
    exact hin ▸ hpd (b i) hbi
  have hdetA : LinearMap.det A = ∏ i : Fin n, ev i :=
    hS.det_eq_prod_eigenvalues rfl
  let B : H →ₗ[ℝ] H := (1 - (t : ℝ)) • LinearMap.id + (t : ℝ) • A
  have hB_mat : LinearMap.toMatrix b.toBasis b.toBasis B =
      Matrix.diagonal (fun i : Fin n ↦ (1 - (t : ℝ)) + (t : ℝ) * ev i) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    have hBj : B (b.toBasis j) = ((1 - (t : ℝ)) + (t : ℝ) * ev j) • b.toBasis j := by
      dsimp [B]
      change (1 - (t : ℝ)) • b j + (t : ℝ) • A (b j) = ((1 - (t : ℝ)) + (t : ℝ) * ev j) • b j
      have heig : A (b j) = ev j • b j := hS.apply_eigenvectorBasis rfl j
      rw [heig, smul_smul, ← add_smul]
    rw [hBj, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hdetB : LinearMap.det B = ∏ i : Fin n, ((1 - (t : ℝ)) + (t : ℝ) * ev i) := by
    rw [← LinearMap.det_toMatrix b.toBasis B, hB_mat, Matrix.det_diagonal]
  have hA_pos : 0 < LinearMap.det A := by
    rw [hdetA]
    exact Finset.prod_pos fun i _ ↦ hev_pos i
  have hterm_pos (i : Fin n) : 0 < (1 - (t : ℝ)) + (t : ℝ) * ev i := by
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    rcases eq_or_lt_of_le ht0 with h0 | ht_pos
    · rw [← h0]; norm_num
    · have h1t : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr ht1
      have hmul : 0 < (t : ℝ) * ev i := mul_pos ht_pos (hev_pos i)
      linarith
  have hB_pos : 0 < LinearMap.det B := by
    rw [hdetB]
    exact Finset.prod_pos fun i _ ↦ hterm_pos i
  refine ⟨hA_pos, hB_pos, ?_⟩
  rw [hdetA, hdetB, Real.log_prod (fun i _ ↦ (hev_pos i).ne'),
    Real.log_prod (fun i _ ↦ (hterm_pos i).ne'), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hc := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr (hev_pos i))
    (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
  simpa [Real.log_one, smul_eq_mul] using hc

variable [MeasurableSpace H] [BorelSpace H]

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
private theorem inner_strictMono_of_pd {φ : H → H} {φ' : H → H →L[ℝ] H}
    (hφ : ∀ x, HasFDerivAt φ (φ' x) x)
    (hpd : ∀ x (v : H), v ≠ 0 → 0 < inner ℝ v (φ' x v)) {x y : H} (hne : x ≠ y) :
    0 < inner ℝ (y - x) (φ y - φ x) := by
  let g (s : ℝ) : ℝ := inner ℝ (y - x) (φ (x + s • (y - x)) - φ x)
  have hg_deriv (s : ℝ) : HasDerivAt g (inner ℝ (y - x) (φ' (x + s • (y - x)) (y - x))) s := by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) s := by
      simpa using ((hasDerivAt_id s).smul_const (y - x)).const_add x
    have hcomp : HasDerivAt (fun s : ℝ ↦ φ (x + s • (y - x)) - φ x)
        (φ' (x + s • (y - x)) (y - x)) s :=
      ((hφ (x + s • (y - x))).comp_hasDerivAt s hline).sub_const (φ x)
    exact ((hasDerivAt_const s (y - x)).inner ℝ hcomp).congr_deriv (by simp)
  have hg_strict : StrictMonoOn g (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt) fun s _ ↦ ?_
    rw [(hg_deriv s).deriv]
    exact hpd (x + s • (y - x)) (y - x) (sub_ne_zero.mpr (Ne.symm hne))
  have h01 := hg_strict (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_lt_one
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = inner ℝ (y - x) (φ y - φ x) := by simp [g]
  linarith

open scoped Classical in
private theorem pushforward_convexComb_withDensity (ref : Measure H) [ref.IsAddHaarMeasure]
    {ρ₀ : H → ℝ} (hρ₀_meas : Measurable ρ₀)
    {φ : H → H} {φ' : H → H →L[ℝ] H} (hφ : ∀ x, HasFDerivAt φ (φ' x) x)
    (hS : ∀ x, (φ' x).toLinearMap.IsSymmetric)
    (hpd : ∀ x (v : H), v ≠ 0 → 0 < inner ℝ v (φ' x v)) (t : unitInterval) :
    let T : H → H := fun x ↦ (1 - (t : ℝ)) • x + (t : ℝ) • φ x
    let T' (x : H) : H →L[ℝ] H := (1 - (t : ℝ)) • ContinuousLinearMap.id ℝ H + (t : ℝ) • φ' x
    ∃ (Tinv : H → H) (ρt : H → ℝ),
      Measurable Tinv ∧ Measurable ρt ∧
      (∀ x, Tinv (T x) = x) ∧
      (∀ x, 0 < LinearMap.det (T' x).toLinearMap) ∧
      (∀ x, ρt (T x) = ρ₀ x / LinearMap.det (T' x).toLinearMap) ∧
      ((ref.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x))).map T =
        ref.withDensity (fun y ↦ ENNReal.ofReal (ρt y))) := by
  intro T T'
  have hT_fderiv (x : H) : HasFDerivAt T (T' x) x :=
    ((hasFDerivAt_id x).const_smul (1 - (t : ℝ))).add ((hφ x).const_smul (t : ℝ))
  have hT_meas : Measurable T :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hT_fderiv x).continuousAt).measurable
  have hT_inj : Function.Injective T := by
    intro x y hxy
    by_contra hne
    have hinner_φ := inner_strictMono_of_pd hφ hpd hne
    have hinner_T : inner ℝ (y - x) (T y - T x) =
        (1 - (t : ℝ)) * ‖y - x‖ ^ 2 + (t : ℝ) * inner ℝ (y - x) (φ y - φ x) := by
      have hdiff : T y - T x = (1 - (t : ℝ)) • (y - x) + (t : ℝ) • (φ y - φ x) := by
        dsimp [T]; module
      rw [hdiff, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
    have hpos : 0 < inner ℝ (y - x) (T y - T x) := by
      rw [hinner_T]
      rcases eq_or_lt_of_le t.2.1 with h0 | ht_pos
      · rw [← h0]; norm_num
        exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne)))
      · have h1 : 0 ≤ (1 - (t : ℝ)) * ‖y - x‖ ^ 2 := mul_nonneg (sub_nonneg.mpr t.2.2) (sq_nonneg _)
        have h2 : 0 < (t : ℝ) * inner ℝ (y - x) (φ y - φ x) := mul_pos ht_pos hinner_φ
        linarith
    rw [hxy, sub_self, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  have hdet_pos (x : H) : 0 < LinearMap.det (T' x).toLinearMap :=
    (log_det_convexComb_ge (hS x) (hpd x) t).2.1
  have himg_meas (S : Set H) (hSm : MeasurableSet S) : MeasurableSet (T '' S) :=
    measurable_image_of_fderivWithin hSm (fun x _ ↦ (hT_fderiv x).hasFDerivWithinAt) hT_inj.injOn
  let o : H := 0
  let Tinv : H → H := fun y ↦ if y ∈ T '' Set.univ then Function.invFun T y else o
  have hTinv_meas : Measurable Tinv := by
    intro S hSm
    have hpre : Tinv ⁻¹' S =
        (if o ∈ S then (T '' Set.univ)ᶜ else ∅) ∪ (T '' S) := by
      ext y
      by_cases hy : y ∈ T '' Set.univ
      · rcases hy with ⟨x, _, rfl⟩
        have hleft : Function.invFun T (T x) = x := Function.leftInverse_invFun hT_inj x
        have hximg : T x ∈ T '' Set.univ := Set.mem_image_of_mem T (Set.mem_univ x)
        simp only [Set.mem_preimage, Set.mem_union, Tinv, hximg, ↓reduceIte, hleft]
        constructor
        · intro hxS; right; exact ⟨x, hxS, rfl⟩
        · rintro (hbad | ⟨x', hx', heq⟩)
          · by_cases ho : o ∈ S
            · simp only [ho, ↓reduceIte, Set.mem_compl_iff] at hbad
              exact absurd hximg hbad
            · simp only [ho, ↓reduceIte] at hbad
              exact False.elim hbad
          · rw [← hT_inj heq]; exact hx'
      · simp only [Set.mem_preimage, Set.mem_union, Tinv, hy, ↓reduceIte]
        constructor
        · intro hoS
          left
          simp only [hoS, ↓reduceIte]
          exact hy
        · rintro (hcomp | ⟨x, _, rfl⟩)
          · by_cases ho : o ∈ S
            · exact ho
            · simp only [ho, ↓reduceIte] at hcomp
              exact False.elim hcomp
          · exact absurd (Set.mem_image_of_mem T (Set.mem_univ x)) hy
    rw [hpre]
    refine MeasurableSet.union ?_ (himg_meas S hSm)
    by_cases ho : o ∈ S
    · simp only [ho, ↓reduceIte]; exact (himg_meas Set.univ MeasurableSet.univ).compl
    · simp only [ho, ↓reduceIte]; exact MeasurableSet.empty
  have hTinv_left (x : H) : Tinv (T x) = x := by
    have hx : T x ∈ T '' Set.univ := Set.mem_image_of_mem T (Set.mem_univ x)
    simp only [Tinv, hx, ↓reduceIte, Function.leftInverse_invFun hT_inj x]
  have hT'_meas : Measurable (fun x : H ↦ (T' x).det) := by
    have h_eq : (fun x : H ↦ (T' x).det) = fun x ↦ (fderiv ℝ T x).det := by
      funext x
      rw [(hT_fderiv x).fderiv]
    rw [h_eq]
    exact ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ T)
  let ρt : H → ℝ := fun y ↦
    if y ∈ T '' Set.univ then ρ₀ (Tinv y) / (T' (Tinv y)).det else 0
  have hρt_meas : Measurable ρt :=
    Measurable.ite (himg_meas Set.univ MeasurableSet.univ)
      ((hρ₀_meas.comp hTinv_meas).div (hT'_meas.comp hTinv_meas)) measurable_const
  have hρt_eval (x : H) : ρt (T x) = ρ₀ x / (T' x).det := by
    have hx : T x ∈ T '' Set.univ := Set.mem_image_of_mem T (Set.mem_univ x)
    simp only [ρt, hx, ↓reduceIte, hTinv_left x]
  have hmap_eq : (ref.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x))).map T =
      ref.withDensity (fun y ↦ ENNReal.ofReal (ρt y)) := by
    ext E hEm
    rw [Measure.map_apply hT_meas hEm,
      withDensity_apply _ (hT_meas hEm),
      withDensity_apply _ hEm]
    have himg_eq : E ∩ (T '' Set.univ) = T '' (T ⁻¹' E) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_preimage, Set.mem_univ, true_and]
      constructor
      · rintro ⟨hyE, x, rfl⟩; exact ⟨x, hyE, rfl⟩
      · rintro ⟨x, hxE, rfl⟩; exact ⟨hxE, x, rfl⟩
    have hzero_outside : ∫⁻ y in E \ (T '' Set.univ), ENNReal.ofReal (ρt y) ∂ref = 0 := by
      rw [← lintegral_indicator (hEm.diff (himg_meas Set.univ MeasurableSet.univ))]
      have hzero : Set.indicator (E \ (T '' Set.univ)) (fun y ↦ ENNReal.ofReal (ρt y)) = 0 := by
        funext y
        by_cases hy : y ∈ E \ (T '' Set.univ)
        · simp only [Set.indicator_of_mem hy, Pi.zero_apply]
          dsimp [ρt]
          split_ifs with h
          · exact absurd h hy.2
          · exact ENNReal.ofReal_zero
        · simp only [Set.indicator_of_notMem hy, Pi.zero_apply]
      rw [hzero]
      simp
    have hsplit : ∫⁻ y in E, ENNReal.ofReal (ρt y) ∂ref =
        ∫⁻ y in E ∩ (T '' Set.univ), ENNReal.ofReal (ρt y) ∂ref := by
      have hunion : E = (E ∩ (T '' Set.univ)) ∪ (E \ (T '' Set.univ)) :=
        (Set.inter_union_sdiff E (T '' Set.univ)).symm
      have hdisj : Disjoint (E ∩ (T '' Set.univ)) (E \ (T '' Set.univ)) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
      conv_lhs => rw [hunion]
      rw [lintegral_union (hEm.diff (himg_meas Set.univ MeasurableSet.univ)) hdisj,
        hzero_outside, add_zero]
    rw [hsplit, himg_eq,
      lintegral_image_eq_lintegral_abs_det_fderiv_mul ref (hT_meas hEm)
        (fun x _ ↦ (hT_fderiv x).hasFDerivWithinAt) hT_inj.injOn]
    refine setLIntegral_congr_fun (hT_meas hEm) fun x _ ↦ ?_
    have hpos_det : 0 < (T' x).det := hdet_pos x
    rw [hρt_eval x, abs_of_pos hpos_det,
      ← ENNReal.ofReal_mul hpos_det.le, mul_div_cancel₀ _ hpos_det.ne']
  exact ⟨Tinv, ρt, hTinv_meas, hρt_meas, hTinv_left, hdet_pos, hρt_eval, hmap_eq⟩

omit [BorelSpace H] in
private theorem integrable_log_det_convexComb
    {μ₀ : Measure H} [IsFiniteMeasure μ₀] {φ' : H → H →L[ℝ] H}
    (hS : ∀ x, (φ' x).toLinearMap.IsSymmetric)
    (hpd : ∀ x (v : H), v ≠ 0 → 0 < inner ℝ v (φ' x v))
    (hφ'_int : Integrable (fun x : H ↦ ‖φ' x‖) μ₀)
    (hlog_φ'_int : Integrable (fun x : H ↦ Real.log (φ' x).det) μ₀) (t : unitInterval)
    (hφ'_meas : Measurable (fun x : H ↦
      (1 - (t : ℝ)) • ContinuousLinearMap.id ℝ H + (t : ℝ) • φ' x)) :
    Integrable (fun x : H ↦
      Real.log ((1 - (t : ℝ)) • ContinuousLinearMap.id ℝ H + (t : ℝ) • φ' x).det) μ₀ := by
  let T' (x : H) : H →L[ℝ] H := (1 - (t : ℝ)) • ContinuousLinearMap.id ℝ H + (t : ℝ) • φ' x
  let n : ℕ := Module.finrank ℝ H
  have hbound (x : H) :
      ‖Real.log (T' x).det‖ ≤
        |Real.log (φ' x).det| + (n : ℝ) * (1 + ‖φ' x‖) := by
    have hlog_ge := log_det_convexComb_ge (hS x) (hpd x) t
    have hT'_pos : 0 < (T' x).det := hlog_ge.2.1
    have hlog_low : (t : ℝ) * Real.log (φ' x).det ≤ Real.log (T' x).det := hlog_ge.2.2
    have hlog_up : Real.log (T' x).det ≤ (n : ℝ) * (1 + ‖φ' x‖) := by
      let b : OrthonormalBasis (Fin n) ℝ H := (hS x).eigenvectorBasis rfl
      let ev : Fin n → ℝ := (hS x).eigenvalues rfl
      have hev_pos (i : Fin n) : 0 < ev i := by
        have heig := (hS x).apply_eigenvectorBasis rfl i
        have hin : inner ℝ (b i) (φ' x (b i)) = ev i := by
          change inner ℝ (b i) ((φ' x).toLinearMap (b i)) = (hS x).eigenvalues rfl i
          rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
          norm_num
        exact hin ▸ hpd x (b i) (b.orthonormal.ne_zero i)
      have hev_le (i : Fin n) : ev i ≤ ‖φ' x‖ := by
        have hbi_norm : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
        have heig : φ' x (b i) = ev i • b i := (hS x).apply_eigenvectorBasis rfl i
        calc ev i = ‖ev i • b i‖ := by
              rw [norm_smul, hbi_norm, mul_one, Real.norm_of_nonneg (hev_pos i).le]
          _ = ‖φ' x (b i)‖ := by rw [heig]
          _ ≤ ‖φ' x‖ * ‖b i‖ := (φ' x).le_opNorm (b i)
          _ = ‖φ' x‖ := by rw [hbi_norm, mul_one]
      have hdet_eq : LinearMap.det (T' x).toLinearMap =
          ∏ i : Fin n, ((1 - (t : ℝ)) + (t : ℝ) * ev i) := by
        have hB_mat : LinearMap.toMatrix b.toBasis b.toBasis (T' x).toLinearMap =
            Matrix.diagonal (fun i : Fin n ↦ (1 - (t : ℝ)) + (t : ℝ) * ev i) := by
          ext i j
          rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
          have hBj : (T' x).toLinearMap (b.toBasis j) =
              ((1 - (t : ℝ)) + (t : ℝ) * ev j) • b.toBasis j := by
            dsimp [T']
            change (1 - (t : ℝ)) • b j + (t : ℝ) • (φ' x).toLinearMap (b j) =
              ((1 - (t : ℝ)) + (t : ℝ) * ev j) • b j
            have heig : (φ' x).toLinearMap (b j) = ev j • b j :=
              (hS x).apply_eigenvectorBasis rfl j
            rw [heig, smul_smul, ← add_smul]
          rw [hBj, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
            smul_eq_mul]
          by_cases hij : j = i
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        rw [← LinearMap.det_toMatrix b.toBasis, hB_mat, Matrix.det_diagonal]
      have hterm_pos (i : Fin n) : 0 < (1 - (t : ℝ)) + (t : ℝ) * ev i := by
        rcases eq_or_lt_of_le t.2.1 with h0 | ht_pos
        · rw [← h0]; norm_num
        · linarith [sub_nonneg.mpr t.2.2, mul_pos ht_pos (hev_pos i)]
      change Real.log (LinearMap.det (T' x).toLinearMap) ≤ _
      rw [hdet_eq, Real.log_prod (fun i _ ↦ (hterm_pos i).ne')]
      calc ∑ i : Fin n, Real.log ((1 - (t : ℝ)) + (t : ℝ) * ev i)
          ≤ ∑ i : Fin n, ((1 - (t : ℝ)) + (t : ℝ) * ev i) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            linarith [Real.log_le_sub_one_of_pos (hterm_pos i)]
        _ ≤ ∑ _i : Fin n, (1 + ‖φ' x‖) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have h1t : 1 - (t : ℝ) ≤ 1 := by linarith [t.2.1]
            have hmul : (t : ℝ) * ev i ≤ 1 * ‖φ' x‖ :=
              mul_le_mul t.2.2 (hev_le i) (hev_pos i).le zero_le_one
            linarith
        _ = (n : ℝ) * (1 + ‖φ' x‖) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [Real.norm_eq_abs, abs_le]
    have hlow' : -|Real.log (φ' x).det| ≤ (t : ℝ) * Real.log (φ' x).det := by
      rcases le_total 0 (Real.log (φ' x).det) with hl | hl
      · calc -|Real.log (φ' x).det| ≤ 0 := by linarith [abs_nonneg (Real.log (φ' x).det)]
          _ ≤ (t : ℝ) * Real.log (φ' x).det := mul_nonneg t.2.1 hl
      · have hle : (t : ℝ) * (-Real.log (φ' x).det) ≤ |Real.log (φ' x).det| := by
          rw [← abs_of_nonpos hl]
          exact mul_le_of_le_one_left (abs_nonneg _) t.2.2
        linarith [show (t : ℝ) * (-Real.log (φ' x).det) = -((t : ℝ) * Real.log (φ' x).det) by ring]
    have hnn_up : 0 ≤ (n : ℝ) * (1 + ‖φ' x‖) := by positivity
    have hnn_ab : 0 ≤ |Real.log (φ' x).det| := abs_nonneg _
    constructor <;> linarith
  have hdom : Integrable (fun x : H ↦ |Real.log (φ' x).det| + (n : ℝ) * (1 + ‖φ' x‖)) μ₀ :=
    hlog_φ'_int.abs.add (((integrable_const (1 : ℝ)).add hφ'_int).const_mul (n : ℝ))
  have hmeas : Measurable (fun x : H ↦ Real.log (T' x).det) :=
    Real.measurable_log.comp (ContinuousLinearMap.continuous_det.measurable.comp hφ'_meas)
  exact Integrable.mono' hdom hmeas.aestronglyMeasurable (ae_of_all _ hbound)

/-- **McCann's displacement convexity of differential entropy (`23.09`, `[mccann1997]`).**
Along a convex-combination transport `T_t := (1 - t) • id + t • φ` with symmetric positive-definite
Fréchet derivative `φ'` on a finite-dimensional real inner-product space `H` with Haar measure
`ref`, the differential entropy `ℋ(μ_t) = ∫ y, log (ρ_t y) ∂μ_t` is convex in `t ∈ [0, 1]`:
`ℋ(μ_t) ≤ (1 - t) ℋ(μ₀) + t ℋ(μ₁)`. This differs from `[mccann1997]` by explicitly assuming an
everywhere-differentiable transport map `φ` with symmetric positive-definite `φ'` rather than
constructing `φ` from Brenier's polar factorization theorem. -/
@[main_result, cite mccann1997
  "Theorem 2.2 (Displacement convexity of internal entropy)" (relation := adapted)]
theorem differentialEntropy_displacement_convex (ref : Measure H) [ref.IsAddHaarMeasure]
    {ρ₀ : H → ℝ} (hρ₀_meas : Measurable ρ₀) (hρ₀_pos : ∀ x, 0 < ρ₀ x)
    (hμ₀_prob : IsProbabilityMeasure (ref.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x))))
    {φ : H → H} {φ' : H → H →L[ℝ] H} (hφ : ∀ x, HasFDerivAt φ (φ' x) x)
    (hS : ∀ x, (φ' x).toLinearMap.IsSymmetric)
    (hpd : ∀ x (v : H), v ≠ 0 → 0 < inner ℝ v (φ' x v))
    (hlogρ₀_int : Integrable (fun x : H ↦ Real.log (ρ₀ x))
      (ref.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x))))
    (hφ'_int : Integrable (fun x : H ↦ ‖φ' x‖)
      (ref.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x))))
    (hlog_φ'_int : Integrable (fun x : H ↦ Real.log (φ' x).det)
      (ref.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x)))) (t : unitInterval) :
    let μ₀ : Measure H := ref.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x))
    let T (s : unitInterval) (x : H) : H := (1 - (s : ℝ)) • x + (s : ℝ) • φ x
    ∃ (ρt ρ₁ : H → ℝ),
      Measurable ρt ∧ Measurable ρ₁ ∧
      μ₀.map (T t) = ref.withDensity (fun y ↦ ENNReal.ofReal (ρt y)) ∧
      μ₀.map (T 1) = ref.withDensity (fun y ↦ ENNReal.ofReal (ρ₁ y)) ∧
      Integrable (fun y : H ↦ Real.log (ρt y)) (μ₀.map (T t)) ∧
      Integrable (fun y : H ↦ Real.log (ρ₁ y)) (μ₀.map (T 1)) ∧
      (∫ y : H, Real.log (ρt y) ∂(μ₀.map (T t))) ≤
        (1 - (t : ℝ)) * (∫ x : H, Real.log (ρ₀ x) ∂μ₀) +
          (t : ℝ) * (∫ y : H, Real.log (ρ₁ y) ∂(μ₀.map (T 1))) := by
  intro μ₀ T
  obtain ⟨Tinv_t, ρt, hTinv_t_meas, hρt_meas, _, hdet_t_pos, hρt_eval, hmap_t⟩ :=
    pushforward_convexComb_withDensity ref hρ₀_meas hφ hS hpd t
  obtain ⟨Tinv_1, ρ₁, hTinv_1_meas, hρ₁_meas, _, hdet_1_pos, hρ₁_eval, hmap_1⟩ :=
    pushforward_convexComb_withDensity ref hρ₀_meas hφ hS hpd 1
  let T' (s : unitInterval) (x : H) : H →L[ℝ] H :=
    (1 - (s : ℝ)) • ContinuousLinearMap.id ℝ H + (s : ℝ) • φ' x
  have hT_meas (s : unitInterval) : Measurable (T s) := by
    have hT_fderiv (x : H) : HasFDerivAt (T s) (T' s x) x :=
      ((hasFDerivAt_id x).const_smul (1 - (s : ℝ))).add ((hφ x).const_smul (s : ℝ))
    exact (continuous_iff_continuousAt.mpr fun x ↦ (hT_fderiv x).continuousAt).measurable
  have hT'_meas (s : unitInterval) : Measurable (T' s) := by
    have h_eq : T' s = fderiv ℝ (T s) := by
      funext x
      exact (((hasFDerivAt_id x).const_smul (1 - (s : ℝ))).add
        ((hφ x).const_smul (s : ℝ))).fderiv.symm
    rw [h_eq]
    exact measurable_fderiv ℝ (T s)
  have hlog_t_int : Integrable (fun x : H ↦ Real.log (T' t x).det) μ₀ :=
    integrable_log_det_convexComb hS hpd hφ'_int hlog_φ'_int t (hT'_meas t)
  have hlog_1_int : Integrable (fun x : H ↦ Real.log (T' 1 x).det) μ₀ := by
    have h_eq : (fun x : H ↦ Real.log (T' 1 x).det) = fun x ↦ Real.log (φ' x).det := by
      funext x; simp [T']
    rwa [h_eq]
  have hcomp_t : (fun x : H ↦ Real.log (ρt (T t x))) =
      fun x ↦ Real.log (ρ₀ x) - Real.log (T' t x).det := by
    funext x
    rw [hρt_eval x, Real.log_div (hρ₀_pos x).ne' (hdet_t_pos x).ne']
  have hcomp_1 : (fun x : H ↦ Real.log (ρ₁ (T 1 x))) =
      fun x ↦ Real.log (ρ₀ x) - Real.log (T' 1 x).det := by
    funext x
    rw [hρ₁_eval x, Real.log_div (hρ₀_pos x).ne' (hdet_1_pos x).ne']
  have hint_t : Integrable (fun y : H ↦ Real.log (ρt y)) (μ₀.map (T t)) := by
    rw [integrable_map_measure hρt_meas.log.aestronglyMeasurable (hT_meas t).aemeasurable]
    change Integrable (fun x : H ↦ Real.log (ρt (T t x))) μ₀
    rw [hcomp_t]
    exact hlogρ₀_int.sub hlog_t_int
  have hint_1 : Integrable (fun y : H ↦ Real.log (ρ₁ y)) (μ₀.map (T 1)) := by
    rw [integrable_map_measure hρ₁_meas.log.aestronglyMeasurable (hT_meas 1).aemeasurable]
    change Integrable (fun x : H ↦ Real.log (ρ₁ (T 1 x))) μ₀
    rw [hcomp_1]
    exact hlogρ₀_int.sub hlog_1_int
  refine ⟨ρt, ρ₁, hρt_meas, hρ₁_meas, hmap_t, hmap_1, hint_t, hint_1, ?_⟩
  rw [integral_map (hT_meas t).aemeasurable hρt_meas.log.aestronglyMeasurable,
    integral_map (hT_meas 1).aemeasurable hρ₁_meas.log.aestronglyMeasurable,
    hcomp_t, hcomp_1,
    integral_sub hlogρ₀_int hlog_t_int, integral_sub hlogρ₀_int hlog_1_int]
  have h1_det (x : H) : Real.log (T' 1 x).det = Real.log (φ' x).det := by
    simp [T']
  have h_log_int_ineq : (t : ℝ) * (∫ x : H, Real.log (T' 1 x).det ∂μ₀) ≤
      ∫ x : H, Real.log (T' t x).det ∂μ₀ := by
    rw [← integral_const_mul]
    refine integral_mono (hlog_1_int.const_mul (t : ℝ)) hlog_t_int fun x ↦ ?_
    rw [h1_det x]
    exact (log_det_convexComb_ge (hS x) (hpd x) t).2.2
  linarith

/-- **Bakry–Émery / Otto–Villani `κ`-displacement convexity of `klDiv` (`23.09`, `[villani2009]`).**
For a `κ`-convex potential `V : H → ℝ` with Gibbs probability measure
`γ := ref.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (-V y)))`, along any differentiable
monotone-SPD transport `T_t = (1 - t) id + t φ`, the relative entropy `klDiv (μ_t) γ` satisfies
`(klDiv μ_t γ).toReal ≤ (1 - t) (klDiv μ₀ γ).toReal + t (klDiv μ₁ γ).toReal -`
`(κ / 2) * t * (1 - t) * ∫ ‖φ x - x‖^2 dμ₀`. This differs from `[villani2009]` by specializing to
flat finite-dimensional inner-product spaces with explicit SPD-Jacobian transport maps rather than
general Riemannian manifolds with `Ric ≥ κ`. -/
@[main_result, cite villani2009
  "Theorem 17.15 (Displacement convexity of relative entropy)" (relation := adapted)]
theorem klDiv_gibbs_kappa_displacement_convex (ref : Measure H) [ref.IsAddHaarMeasure]
    {ρ₀ : H → ℝ} (hρ₀_meas : Measurable ρ₀) (hρ₀_pos : ∀ x, 0 < ρ₀ x)
    (hμ₀_prob : IsProbabilityMeasure (ref.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x))))
    {V : H → ℝ} (hV_meas : Measurable V) {κ : ℝ}
    (hV_conv : ∀ x y : H, ∀ t : unitInterval,
      V ((1 - (t : ℝ)) • x + (t : ℝ) • y) ≤
        (1 - (t : ℝ)) * V x + (t : ℝ) * V y - (κ / 2) * (t : ℝ) * (1 - (t : ℝ)) * dist x y ^ 2)
    (hγ_prob : IsProbabilityMeasure (ref.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (-V y)))))
    {φ : H → H} {φ' : H → H →L[ℝ] H} (hφ : ∀ x, HasFDerivAt φ (φ' x) x)
    (hS : ∀ x, (φ' x).toLinearMap.IsSymmetric)
    (hpd : ∀ x (v : H), v ≠ 0 → 0 < inner ℝ v (φ' x v))
    (hlogρ₀_int : Integrable (fun x : H ↦ Real.log (ρ₀ x))
      (ref.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x))))
    (hφ'_int : Integrable (fun x : H ↦ ‖φ' x‖)
      (ref.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x))))
    (hlog_φ'_int : Integrable (fun x : H ↦ Real.log (φ' x).det)
      (ref.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x))))
    (hV_int_0 : Integrable V (ref.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x))))
    (hV_int_1 : Integrable V ((ref.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x))).map φ))
    (hdist2_int : Integrable (fun x : H ↦ dist x (φ x) ^ 2)
      (ref.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x)))) (t : unitInterval)
    (hV_int_t : Integrable V
      ((ref.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x))).map
        (fun x : H ↦ (1 - (t : ℝ)) • x + (t : ℝ) • φ x))) :
    let μ₀ : Measure H := ref.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x))
    let γ : Measure H := ref.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (-V y)))
    let T (s : unitInterval) (x : H) : H := (1 - (s : ℝ)) • x + (s : ℝ) • φ x
    (klDiv (μ₀.map (T t)) γ).toReal ≤
      (1 - (t : ℝ)) * (klDiv μ₀ γ).toReal + (t : ℝ) * (klDiv (μ₀.map (T 1)) γ).toReal -
        (κ / 2) * (t : ℝ) * (1 - (t : ℝ)) * (∫ x : H, dist x (φ x) ^ 2 ∂μ₀) := by
  intro μ₀ γ T
  have hT_meas (s : unitInterval) : Measurable (T s) := by
    have hT_fderiv (x : H) :
        HasFDerivAt (T s) ((1 - (s : ℝ)) • ContinuousLinearMap.id ℝ H + (s : ℝ) • φ' x) x :=
      ((hasFDerivAt_id x).const_smul (1 - (s : ℝ))).add ((hφ x).const_smul (s : ℝ))
    exact (continuous_iff_continuousAt.mpr fun x ↦ (hT_fderiv x).continuousAt).measurable
  let : IsProbabilityMeasure (μ₀.map (T t)) :=
    (Measure.isProbabilityMeasure_map_iff (hT_meas t).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ₀.map (T 1)) :=
    (Measure.isProbabilityMeasure_map_iff (hT_meas 1).aemeasurable).mpr inferInstance
  have hkl_eq (ρ : H → ℝ) (hρ_meas : Measurable ρ)
      (hν_prob : IsProbabilityMeasure (ref.withDensity (fun y ↦ ENNReal.ofReal (ρ y))))
      (hρ_pos_ae : ∀ᵐ y ∂(ref.withDensity (fun y ↦ ENNReal.ofReal (ρ y))), 0 < ρ y)
      (hlogρ_int : Integrable (fun y ↦ Real.log (ρ y))
        (ref.withDensity (fun y ↦ ENNReal.ofReal (ρ y))))
      (hV_int : Integrable V (ref.withDensity (fun y ↦ ENNReal.ofReal (ρ y)))) :
      (klDiv (ref.withDensity (fun y ↦ ENNReal.ofReal (ρ y))) γ).toReal =
        (∫ y : H, Real.log (ρ y) ∂(ref.withDensity (fun y ↦ ENNReal.ofReal (ρ y)))) +
          (∫ y : H, V y ∂(ref.withDensity (fun y ↦ ENNReal.ofReal (ρ y)))) := by
    let ν : Measure H := ref.withDensity (fun y ↦ ENNReal.ofReal (ρ y))
    have h_rel : ν = γ.withDensity (fun y ↦ ENNReal.ofReal (ρ y * Real.exp (V y))) := by
      dsimp [ν, γ]
      rw [← withDensity_mul ref (by fun_prop) (by fun_prop)]
      refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [Pi.mul_apply]
      by_cases hρy : 0 ≤ ρ y
      · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
          show Real.exp (-V y) * (ρ y * Real.exp (V y)) = ρ y by
            rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]]
      · have hle : ρ y ≤ 0 := le_of_not_ge hρy
        have hmul : ρ y * Real.exp (V y) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos _).le
        rw [ENNReal.ofReal_of_nonpos hle, ENNReal.ofReal_of_nonpos hmul, mul_zero]
    have h_ac : ν ≪ γ := h_rel ▸ withDensity_absolutelyContinuous γ _
    have h_rn : ν.rnDeriv γ =ᵐ[γ] (fun y ↦ ENNReal.ofReal (ρ y * Real.exp (V y))) := by
      rw [h_rel]
      exact Measure.rnDeriv_withDensity γ
        (ENNReal.measurable_ofReal.comp (hρ_meas.mul (Real.continuous_exp.measurable.comp hV_meas)))
    have h_rn_ν : ν.rnDeriv γ =ᵐ[ν] (fun y ↦ ENNReal.ofReal (ρ y * Real.exp (V y))) := h_ac h_rn
    have h_llr : llr ν γ =ᵐ[ν] fun y ↦ Real.log (ρ y) + V y := by
      filter_upwards [h_rn_ν, hρ_pos_ae] with y hy hy_pos
      change Real.log (ν.rnDeriv γ y).toReal = Real.log (ρ y) + V y
      rw [hy, ENNReal.toReal_ofReal (mul_nonneg hy_pos.le (Real.exp_pos _).le),
        Real.log_mul hy_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    have h_univ : ν Set.univ = γ Set.univ := by rw [measure_univ, measure_univ]
    rw [toReal_klDiv_of_measure_eq h_ac h_univ, integral_congr_ae h_llr,
      integral_add hlogρ_int hV_int]
  obtain ⟨ρt, ρ₁, hρt_meas, hρ₁_meas, hmap_t, hmap_1, hint_t, hint_1, hent_ineq⟩ :=
    differentialEntropy_displacement_convex ref hρ₀_meas hρ₀_pos hμ₀_prob hφ hS hpd hlogρ₀_int
      hφ'_int hlog_φ'_int t
  have hae_pos (ρ : H → ℝ) (hρ_meas : Measurable ρ) :
      ∀ᵐ y ∂(ref.withDensity (fun y ↦ ENNReal.ofReal (ρ y))), 0 < ρ y := by
    rw [ae_iff]
    have hset : {y : H | ¬0 < ρ y} = {y : H | ρ y ≤ 0} := by
      ext y; simp only [Set.mem_ofPred_eq, not_lt]
    have hm : MeasurableSet {y : H | ρ y ≤ 0} := hρ_meas measurableSet_Iic
    rw [hset, withDensity_apply _ hm, ← lintegral_indicator hm]
    have hzero : Set.indicator {y : H | ρ y ≤ 0} (fun y ↦ ENNReal.ofReal (ρ y)) = 0 := by
      funext y
      by_cases hy : ρ y ≤ 0
      · simp [hy, ENNReal.ofReal_eq_zero.mpr hy]
      · simp [hy]
    simp [hzero]
  have hT1_eq : T 1 = φ := by funext x; simp [T]
  have hV_int_1' : Integrable V (μ₀.map (T 1)) := by simpa only [hT1_eq] using hV_int_1
  have hkl0 : (klDiv μ₀ γ).toReal = (∫ x : H, Real.log (ρ₀ x) ∂μ₀) + (∫ x : H, V x ∂μ₀) :=
    hkl_eq ρ₀ hρ₀_meas hμ₀_prob (ae_of_all _ hρ₀_pos) hlogρ₀_int hV_int_0
  have hklt : (klDiv (μ₀.map (T t)) γ).toReal =
      (∫ y : H, Real.log (ρt y) ∂(μ₀.map (T t))) + (∫ y : H, V y ∂(μ₀.map (T t))) := by
    have heq := hkl_eq ρt hρt_meas (hmap_t ▸ inferInstance) (hae_pos ρt hρt_meas)
      (hmap_t ▸ hint_t) (hmap_t ▸ hV_int_t)
    simpa only [← hmap_t] using heq
  have hkl1 : (klDiv (μ₀.map (T 1)) γ).toReal =
      (∫ y : H, Real.log (ρ₁ y) ∂(μ₀.map (T 1))) + (∫ y : H, V y ∂(μ₀.map (T 1))) := by
    have heq := hkl_eq ρ₁ hρ₁_meas (hmap_1 ▸ inferInstance) (hae_pos ρ₁ hρ₁_meas)
      (hmap_1 ▸ hint_1) (hmap_1 ▸ hV_int_1')
    simpa only [← hmap_1] using heq
  have hV_ineq : ∫ y : H, V y ∂(μ₀.map (T t)) ≤
      (1 - (t : ℝ)) * (∫ x : H, V x ∂μ₀) + (t : ℝ) * (∫ y : H, V y ∂(μ₀.map (T 1))) -
        (κ / 2) * (t : ℝ) * (1 - (t : ℝ)) * (∫ x : H, dist x (φ x) ^ 2 ∂μ₀) := by
    rw [integral_map (hT_meas t).aemeasurable hV_int_t.aestronglyMeasurable,
      integral_map (hT_meas 1).aemeasurable hV_int_1'.aestronglyMeasurable]
    have hVt_comp : Integrable (fun x : H ↦ V (T t x)) μ₀ :=
      (integrable_map_measure hV_int_t.aestronglyMeasurable (hT_meas t).aemeasurable).mp hV_int_t
    have hV1_comp : Integrable (fun x : H ↦ V (T 1 x)) μ₀ :=
      (integrable_map_measure hV_int_1'.aestronglyMeasurable (hT_meas 1).aemeasurable).mp hV_int_1'
    let c : ℝ := (κ / 2) * (t : ℝ) * (1 - (t : ℝ))
    have hrhs_int : Integrable (fun x : H ↦
        (1 - (t : ℝ)) * V x + (t : ℝ) * V (T 1 x) - c * dist x (φ x) ^ 2) μ₀ :=
      ((hV_int_0.const_mul (1 - (t : ℝ))).add (hV1_comp.const_mul (t : ℝ))).sub
        (hdist2_int.const_mul c)
    have hm := integral_mono hVt_comp hrhs_int fun x ↦ by
      simpa [T, c, hT1_eq] using hV_conv x (φ x) t
    have hsub := integral_sub ((hV_int_0.const_mul (1 - (t : ℝ))).add (hV1_comp.const_mul (t : ℝ)))
      (hdist2_int.const_mul c)
    have hadd := integral_add (hV_int_0.const_mul (1 - (t : ℝ))) (hV1_comp.const_mul (t : ℝ))
    simp only [Pi.add_apply] at hsub
    rw [hsub, hadd, integral_const_mul, integral_const_mul, integral_const_mul] at hm
    exact hm
  rw [hklt, hkl0, hkl1]
  linarith

end McCannEntropyDisplacementConvexity

end ProbabilityTheory

