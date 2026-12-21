/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.ForMathlib.Probability.Wasserstein.LpMetric
import OptimizationDynamics.ForMathlib.Probability.Wasserstein.LpConvergence
import OptimizationDynamics.ForMathlib.Probability.Wasserstein.PolishGeodesic
import OptimizationDynamics.ForMathlib.Probability.Wasserstein.DisplacementConvexity
import OptimizationDynamics.Game.Transport.KantorovichDuality
import OptimizationDynamics.Game.Transport.PolishKantorovich
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Regression tests for Checked Section 23 Wasserstein and Kantorovich results

Non-vacuous concrete witnesses and boundary guards across the four `Checked` Section 23
entries (`23.01`, `23.04`, `23.08`, `23.09`):
- `23.01`: `W_3` completeness on `ℝ`, convergence of `δ_{1/(n+1)} → δ_0` in `W_2` via
  weak+second-moment equivalence, and a counterexample showing weak convergence without
  second-moment convergence fails `W_2` convergence.
- `23.04`: attained `1`-Lipschitz dual potential for `W_1(δ_2, δ_0) = 2` and general Polish
  lower-semicontinuous Kantorovich strong duality on `ℝ × ℝ`.
- `23.08`: `HasMetricMidpoints ℝ` and constant-speed `W_3` / `W_2` geodesics between Dirac laws.
- `23.09`: `κ`-convex potential energy, quadratic interaction energy, McCann differential entropy
  convexity, and Bakry–Émery / Otto–Villani `1`-displacement convexity of `klDiv` against
  `gaussianReal 0 1` along `φ x = (2 : ℝ) • x`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology OptimizationDynamics InformationTheory
open scoped ENNReal unitInterval BoundedContinuousFunction

namespace OptimizationDynamicsTest.WassersteinGeneral

private instance : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩
private instance : Fact ((1 : ℝ) ≤ 3) := ⟨by norm_num⟩

private lemma dirac_moment_lt_top (p : ℝ) (hp : 0 ≤ p) (a o : ℝ) :
    ∫⁻ x : ℝ, edist x o ^ p ∂Measure.dirac a < ∞ := by
  rw [lintegral_dirac' _ (by fun_prop)]
  exact ENNReal.rpow_lt_top_of_nonneg hp (edist_ne_top a o)

private def wDirac (p : ℝ) (hp : 0 ≤ p) (a : ℝ) : WassersteinPProbability p (0 : ℝ) :=
  ⟨(Measure.dirac a).toProbabilityMeasure, by
    change ∫⁻ x : ℝ, edist x 0 ^ p ∂Measure.dirac a < ∞
    exact dirac_moment_lt_top p hp a 0⟩

private def wOneDirac (a : ℝ) : WassersteinOneProbability (0 : ℝ) :=
  ⟨(Measure.dirac a).toProbabilityMeasure, by
    change ∫⁻ x : ℝ, edist x 0 ∂Measure.dirac a < ∞
    rw [lintegral_dirac' _ (by fun_prop)]
    exact edist_lt_top a 0⟩

/-! ### `23.01` General `W_p` completeness & weak+moment convergence equivalence -/

private example : CompleteSpace (WassersteinPProbability 3 (0 : ℝ)) := inferInstance

private example :
    Tendsto (fun n : ℕ ↦ wDirac 2 (by norm_num) (1 / ((n : ℝ) + 1)))
      atTop (𝓝 (wDirac 2 (by norm_num) 0)) := by
  refine (wassersteinP_tendsto_iff_weak_and_moment).2 ⟨?_, ?_⟩
  · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hfun : (fun n : ℕ ↦
        ∫ x, f x ∂((wDirac 2 (by norm_num) (1 / ((n : ℝ) + 1))).toProbabilityMeasure :
          Measure ℝ)) =
        fun n : ℕ ↦ f (1 / ((n : ℝ) + 1)) := by
      ext n
      change ∫ x, f x ∂Measure.dirac (1 / ((n : ℝ) + 1)) = _
      exact integral_dirac f _
    have hlim :
        ∫ x, f x ∂((wDirac 2 (by norm_num) 0).toProbabilityMeasure : Measure ℝ) = f 0 := by
      change ∫ x, f x ∂Measure.dirac (0 : ℝ) = f 0
      exact integral_dirac f 0
    rw [hfun, hlim]
    exact (f.continuous.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  · have hmom : (fun n : ℕ ↦
        ∫ x : ℝ, dist x 0 ^ (2 : ℝ) ∂
          ((wDirac 2 (by norm_num) (1 / ((n : ℝ) + 1))).toProbabilityMeasure : Measure ℝ)) =
        fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ (2 : ℝ) := by
      ext n
      change ∫ x : ℝ, dist x 0 ^ (2 : ℝ) ∂Measure.dirac (1 / ((n : ℝ) + 1)) = _
      rw [integral_dirac (fun x : ℝ ↦ dist x 0 ^ (2 : ℝ)) _, dist_zero_right,
        Real.norm_of_nonneg (by positivity)]
    have h0 :
        ∫ x : ℝ, dist x 0 ^ (2 : ℝ) ∂
          ((wDirac 2 (by norm_num) 0).toProbabilityMeasure : Measure ℝ) = 0 := by
      change ∫ x : ℝ, dist x 0 ^ (2 : ℝ) ∂Measure.dirac (0 : ℝ) = 0
      simp
    rw [hmom, h0]
    have hbase : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)] using
      hbase.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 2))

private def escapingSeq (n : ℕ) : WassersteinPProbability 2 (0 : ℝ) :=
  let w : ℝ≥0∞ := 1 / ((n : ℝ≥0∞) + 1) ^ 2
  ⟨⟨(1 - w) • Measure.dirac 0 + w • Measure.dirac ((n : ℝ) + 1), by
    have hle : w ≤ 1 := by
      have h1 : (1 : ℝ≥0∞) ≤ ((n : ℝ≥0∞) + 1) ^ 2 := by
        have : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞) + 1 := le_add_self
        simpa using pow_le_pow_left' this 2
      exact ENNReal.div_le_of_le_mul (by simpa using h1)
    constructor
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      measure_univ, measure_univ, mul_one, mul_one]
    exact tsub_add_cancel_of_le hle⟩, by
    change ∫⁻ x : ℝ, edist x 0 ^ (2 : ℝ) ∂
      ((1 - w) • Measure.dirac 0 + w • Measure.dirac ((n : ℝ) + 1)) < ∞
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (by fun_prop), lintegral_dirac' _ (by fun_prop)]
    have h0 : edist (0 : ℝ) 0 ^ (2 : ℝ) = 0 := by norm_num
    rw [h0, smul_zero, zero_add, smul_eq_mul]
    have hw_top : w < ∞ := ENNReal.div_lt_top ENNReal.one_ne_top (by positivity)
    exact ENNReal.mul_lt_top hw_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (edist_ne_top ((n : ℝ) + 1) 0))⟩

private example :
    ¬ Tendsto escapingSeq atTop (𝓝 (wDirac 2 (by norm_num) 0)) := by
  intro hconv
  have hmom := (wassersteinP_tendsto_iff_weak_and_moment.mp hconv).2
  have hconst : ∀ n : ℕ,
      ∫ x : ℝ, dist x 0 ^ (2 : ℝ) ∂((escapingSeq n).toProbabilityMeasure : Measure ℝ) = 1 := by
    intro n
    let w : ℝ≥0∞ := 1 / ((n : ℝ≥0∞) + 1) ^ 2
    change ∫ x : ℝ, dist x 0 ^ (2 : ℝ) ∂
      ((1 - w) • Measure.dirac 0 + w • Measure.dirac ((n : ℝ) + 1)) = 1
    have hlt1 : (1 - w) ≠ ⊤ := by finiteness
    have hlt2 : w ≠ ⊤ := ENNReal.div_lt_top ENNReal.one_ne_top (by positivity) |>.ne
    have hdir0 : Integrable (fun x : ℝ ↦ dist x 0 ^ (2 : ℝ)) (Measure.dirac 0) :=
      integrable_dirac (by simp)
    have hdirn : Integrable (fun x : ℝ ↦ dist x 0 ^ (2 : ℝ)) (Measure.dirac ((n : ℝ) + 1)) :=
      integrable_dirac (by simp)
    rw [integral_add_measure (hdir0.smul_measure hlt1) (hdirn.smul_measure hlt2),
      integral_smul_measure, integral_smul_measure]
    have hi0 : ∫ x : ℝ, dist x 0 ^ (2 : ℝ) ∂Measure.dirac 0 = 0 := by simp
    have hin : ∫ x : ℝ, dist x 0 ^ (2 : ℝ) ∂Measure.dirac ((n : ℝ) + 1) =
        ((n : ℝ) + 1) ^ (2 : ℝ) := by
      rw [integral_dirac' (fun x : ℝ ↦ dist x 0 ^ (2 : ℝ)) _ (by fun_prop), dist_zero_right,
        Real.norm_of_nonneg (by positivity)]
    rw [hi0, hin, smul_eq_mul, mul_zero, zero_add, smul_eq_mul]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have htoReal : w.toReal = 1 / ((n : ℝ) + 1) ^ 2 := by
      have hcast : ((n : ℝ≥0∞) + 1) = ENNReal.ofReal ((n : ℝ) + 1) := by
        rw [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]
      dsimp [w]
      rw [one_div, one_div, ENNReal.toReal_inv, hcast, ← ENNReal.ofReal_pow hpos.le,
        ENNReal.toReal_ofReal (by positivity)]
    rw [htoReal]
    have hpow : (((n : ℝ) + 1) ^ (2 : ℝ)) = ((n : ℝ) + 1) ^ (2 : ℕ) := by norm_cast
    rw [hpow]
    field_simp
  have hlim0 :
      ∫ x : ℝ, dist x 0 ^ (2 : ℝ) ∂((wDirac 2 (by norm_num) 0).toProbabilityMeasure : Measure ℝ) =
        0 := by
    change ∫ x : ℝ, dist x 0 ^ (2 : ℝ) ∂Measure.dirac (0 : ℝ) = 0
    simp
  simp_rw [hconst, hlim0] at hmom
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hmom
  norm_num at h10

/-! ### `23.04` Attained KR potential and Polish l.s.c. Kantorovich duality -/

private example :
    ∃ φ : ℝ → ℝ, LipschitzWith 1 φ ∧ φ 0 = 0 ∧
      dist (wOneDirac 2) (wOneDirac 0) = φ 2 - φ 0 := by
  obtain ⟨φ, hφ_lip, hφ0, -, -, hdist⟩ :=
    exists_optimal_lipschitz_potential (0 : ℝ) (wOneDirac 2) (wOneDirac 0)
  refine ⟨φ, hφ_lip, hφ0, ?_⟩
  have h2 : ∫ x, φ x ∂((wOneDirac 2).toProbabilityMeasure : Measure ℝ) = φ 2 := by
    change ∫ x, φ x ∂Measure.dirac (2 : ℝ) = φ 2
    exact integral_dirac φ 2
  have h0 : ∫ y, φ y ∂((wOneDirac 0).toProbabilityMeasure : Measure ℝ) = φ 0 := by
    change ∫ y, φ y ∂Measure.dirac (0 : ℝ) = φ 0
    exact integral_dirac φ 0
  rw [h2, h0] at hdist
  exact hdist

private example :
    (⨅ (π : Measure (ℝ × ℝ)) (_ : IsCoupling π (Measure.dirac (0 : ℝ)) (Measure.dirac 2)),
        ∫⁻ z, min (1 : ℝ≥0∞) (edist z.1 z.2) ∂π) =
      ⨆ (p : {p : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ) //
          ∀ x y : ℝ, ENNReal.ofReal (p.1 x + p.2 y) ≤ min 1 (edist x y)}),
        ENNReal.ofReal (∫ x, p.1.1 x ∂Measure.dirac (0 : ℝ) +
          ∫ y, p.1.2 y ∂Measure.dirac (2 : ℝ)) :=
  kantorovich_strong_duality_lsc (Measure.dirac (0 : ℝ)) (Measure.dirac 2)
    (continuous_min.comp (continuous_const.prodMk continuous_edist)).lowerSemicontinuous

/-! ### `23.08` Proper metric-midpoint & normed `W_p` geodesics -/

private example : HasMetricMidpoints ℝ := inferInstance

private example :
    ∃ path : unitInterval → WassersteinPProbability 3 (0 : ℝ),
      path 0 = wDirac 3 (by norm_num) 0 ∧
      path 1 = wDirac 3 (by norm_num) 2 ∧
      ∀ s t : unitInterval,
        dist (path s) (path t) =
          |(t : ℝ) - (s : ℝ)| * dist (wDirac 3 (by norm_num) 0) (wDirac 3 (by norm_num) 2) :=
  exists_wassersteinP_geodesic_normed
    (wDirac 3 (by norm_num) 0) (wDirac 3 (by norm_num) 2)

private example :
    ∃ path : unitInterval → WassersteinPProbability 2 (0 : ℝ),
      path 0 = wDirac 2 (by norm_num) 0 ∧
      path 1 = wDirac 2 (by norm_num) 2 ∧
      ∀ s t : unitInterval,
        dist (path s) (path t) =
          |(t : ℝ) - (s : ℝ)| * dist (wDirac 2 (by norm_num) 0) (wDirac 2 (by norm_num) 2) :=
  exists_wassersteinP_geodesic_of_proper
    (wDirac 2 (by norm_num) 0) (wDirac 2 (by norm_num) 2)

/-! ### `23.09` Displacement convexity (potential, interaction, entropy, Gibbs `klDiv`) -/

private example :
    ∃ path : unitInterval → WassersteinPProbability 2 (0 : ℝ),
      path 0 = wDirac 2 (by norm_num) 0 ∧
      path 1 = wDirac 2 (by norm_num) 2 ∧
      (∀ t : unitInterval,
        Integrable (fun x : ℝ ↦ x ^ 2) ((path t).toProbabilityMeasure : Measure ℝ) →
        ∫ x : ℝ, x ^ 2 ∂((path t).toProbabilityMeasure : Measure ℝ) ≤
          (1 - (t : ℝ)) * (∫ x : ℝ, x ^ 2 ∂
            ((wDirac 2 (by norm_num) 0).toProbabilityMeasure : Measure ℝ)) +
            (t : ℝ) * (∫ y : ℝ, y ^ 2 ∂
              ((wDirac 2 (by norm_num) 2).toProbabilityMeasure : Measure ℝ)) -
            (2 / 2) * (t : ℝ) * (1 - (t : ℝ)) *
              dist (wDirac 2 (by norm_num) 0) (wDirac 2 (by norm_num) 2) ^ 2) := by
  have hconv (x y : ℝ) (s : unitInterval) :
      ((1 - (s : ℝ)) • x + (s : ℝ) • y) ^ 2 ≤
        (1 - (s : ℝ)) * x ^ 2 + (s : ℝ) * y ^ 2 -
          (2 / 2) * (s : ℝ) * (1 - (s : ℝ)) * dist x y ^ 2 := by
    rw [smul_eq_mul, smul_eq_mul, Real.dist_eq, sq_abs]
    nlinarith [sq_nonneg ((x - y) * ((s : ℝ) - 1)), s.2.1, s.2.2]
  obtain ⟨path, hp0, hp1, -, hdec⟩ := potentialEnergy_kappa_displacement_convex
    (wDirac 2 (by norm_num) 0) (wDirac 2 (by norm_num) 2)
    (V := fun x : ℝ ↦ x ^ 2) (κ := 2)
    (integrable_dirac (by simp)) (integrable_dirac (by simp)) hconv
  exact ⟨path, hp0, hp1, hdec⟩

private example (t : unitInterval) :
    let γ : ℝ × ℝ → ℝ := fun z ↦ (1 - (t : ℝ)) • z.1 + (t : ℝ) • z.2
    let μ := Measure.dirac (0 : ℝ)
    let ν := Measure.dirac (2 : ℝ)
    let μt := (μ.prod ν).map γ
    ∫ x : ℝ, ∫ y : ℝ, (x - y) ^ 2 ∂μt ∂μt ≤
      (1 - (t : ℝ)) * (∫ x : ℝ, ∫ y : ℝ, (x - y) ^ 2 ∂μ ∂μ) +
        (t : ℝ) * (∫ x : ℝ, ∫ y : ℝ, (x - y) ^ 2 ∂ν ∂ν) := by
  have hint_prod (a b : ℝ) : Integrable (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2)
      ((Measure.dirac a).prod (Measure.dirac b)) := by
    rw [Measure.dirac_prod, Measure.map_dirac]
    exact integrable_dirac (by simp)
  have hγ_dirac : ((Measure.dirac (0 : ℝ)).prod (Measure.dirac 2)).map
      (fun z ↦ (1 - (t : ℝ)) • z.1 + (t : ℝ) • z.2) =
      Measure.dirac ((1 - (t : ℝ)) • (0 : ℝ) + (t : ℝ) • (2 : ℝ)) := by
    rw [Measure.dirac_prod, Measure.map_dirac, Measure.map_dirac]
  refine interactionEnergy_displacement_convex (μ := Measure.dirac (0 : ℝ)) (ν := Measure.dirac 2)
    (π := (Measure.dirac (0 : ℝ)).prod (Measure.dirac 2))
    ⟨by simp, by simp⟩ (W := fun u : ℝ ↦ u ^ 2) (Even.convexOn_pow (by decide : Even 2)) t
    (hint_prod 0 0) (hint_prod 2 2) ?_
  rw [hγ_dirac]
  exact hint_prod _ _

private example (t : unitInterval) :
    let φ : ℝ → ℝ := fun x ↦ (2 : ℝ) • x
    let μ₀ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x))
    let T (s : unitInterval) (x : ℝ) : ℝ := (1 - (s : ℝ)) • x + (s : ℝ) • φ x
    (klDiv (μ₀.map (T t)) μ₀).toReal ≤
      (1 - (t : ℝ)) * (klDiv μ₀ μ₀).toReal +
        (t : ℝ) * (klDiv (μ₀.map (T 1)) μ₀).toReal -
        (1 / 2) * (t : ℝ) * (1 - (t : ℝ)) * ∫ x : ℝ, dist x (φ x) ^ 2 ∂μ₀ := by
  let ρ₀ := gaussianPDFReal 0 1
  have hμ₀_eq : volume.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x)) = gaussianReal 0 1 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]; rfl
  have hμ₀_prob : IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x))) := by
    rw [hμ₀_eq]; infer_instance
  let V : ℝ → ℝ := fun y ↦ y ^ 2 / 2 + Real.log (Real.sqrt (2 * Real.pi))
  have hγ_eq : volume.withDensity (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-V y))) =
      gaussianReal 0 1 := by
    rw [← hμ₀_eq]
    congr 1; ext y
    have hsqrt : 0 < Real.sqrt (2 * Real.pi) := by positivity
    congr 1
    simp only [V, neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hsqrt, ρ₀, gaussianPDFReal,
      NNReal.coe_one, mul_one, sub_zero, neg_div]
    ring
  have hγ_prob : IsProbabilityMeasure
      (volume.withDensity (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-V y)))) := by
    rw [hγ_eq]; infer_instance
  have hlog_eq : (fun x : ℝ ↦ Real.log (ρ₀ x)) = fun x ↦ -V x := by
    ext x
    have hsqrt : 0 < Real.sqrt (2 * Real.pi) := by positivity
    simp only [ρ₀, gaussianPDFReal, V, NNReal.coe_one, mul_one, sub_zero]
    rw [Real.log_mul (inv_ne_zero hsqrt.ne') (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]
    ring
  have hx2_int : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
    have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
    simpa [pow_two] using hmem.integrable_sq
  have hV_int : Integrable V (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x))) := by
    rw [hμ₀_eq]
    exact (hx2_int.div_const 2).add (integrable_const _)
  have hV_scale_int (c : ℝ) :
      Integrable (fun x : ℝ ↦ V (c * x)) (gaussianReal 0 1) := by
    have hfn : (fun x : ℝ ↦ V (c * x)) =
        fun x ↦ (c ^ 2 / 2) * x ^ 2 + Real.log (Real.sqrt (2 * Real.pi)) := by
      ext x; simp only [V]; ring
    rw [hfn]
    exact (hx2_int.const_mul _).add (integrable_const _)
  have hlog_int : Integrable (fun x : ℝ ↦ Real.log (ρ₀ x))
      (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x))) := by
    rw [hlog_eq]
    exact hV_int.neg
  have hV_conv (x y : ℝ) (s : unitInterval) :
      V ((1 - (s : ℝ)) • x + (s : ℝ) • y) ≤
        (1 - (s : ℝ)) * V x + (s : ℝ) * V y -
          (1 / 2) * (s : ℝ) * (1 - (s : ℝ)) * dist x y ^ 2 := by
    simp only [V, smul_eq_mul, Real.dist_eq, sq_abs]
    nlinarith [sq_nonneg ((x - y) * ((s : ℝ) - 1)), s.2.1, s.2.2]
  have hφ (x : ℝ) : HasFDerivAt (fun z : ℝ ↦ (2 : ℝ) • z)
      ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) x :=
    (hasFDerivAt_id x).const_smul (2 : ℝ)
  have hdisp := klDiv_gibbs_kappa_displacement_convex volume
    (by fun_prop : Measurable ρ₀) (fun x ↦ gaussianPDFReal_pos 0 1 x one_ne_zero)
    hμ₀_prob (by fun_prop : Measurable V) hV_conv hγ_prob
    hφ (fun _ v w ↦ by
      simp only [ContinuousLinearMap.coe_coe, smul_apply, ContinuousLinearMap.coe_id', id_eq]
      rw [real_inner_smul_left, real_inner_smul_right])
    (fun _ v hv ↦ by
      simp only [smul_apply, ContinuousLinearMap.coe_id', id_eq]
      rw [real_inner_smul_right]
      exact mul_pos two_pos (real_inner_self_pos.mpr hv))
    hlog_int (integrable_const _) (integrable_const _) hV_int
    (by
      rw [hμ₀_eq, integrable_map_measure (by fun_prop) (by fun_prop)]
      simpa [Function.comp_def, smul_eq_mul] using hV_scale_int 2)
    (by
      rw [hμ₀_eq]
      have hT : (fun x : ℝ ↦ dist x ((2 : ℝ) • x) ^ 2) = fun x : ℝ ↦ x ^ 2 := by
        ext x; rw [smul_eq_mul, Real.dist_eq, show x - 2 * x = -x by ring, abs_neg, sq_abs]
      rw [hT]
      exact hx2_int)
    t
    (by
      rw [hμ₀_eq, integrable_map_measure (by fun_prop) (by fun_prop)]
      have hcomb : (fun x : ℝ ↦ V ((1 - (t : ℝ)) • x + (t : ℝ) • (2 : ℝ) • x)) =
          fun x ↦ V ((1 + (t : ℝ)) * x) := by
        ext x; simp only [smul_eq_mul]; congr 1; ring
      change Integrable (fun x : ℝ ↦ V ((1 - (t : ℝ)) • x + (t : ℝ) • (2 : ℝ) • x))
        (gaussianReal 0 1)
      rw [hcomb]
      exact hV_scale_int (1 + (t : ℝ)))
  simpa only [← hμ₀_eq, hγ_eq] using hdisp

/-! ### Axiom audit for all new `@[main_result]` theorems -/

#print axioms ProbabilityTheory.wassersteinPEDist_triangle
#print axioms ProbabilityTheory.WassersteinPProbability.instMetricSpace
#print axioms ProbabilityTheory.WassersteinPProbability.instCompleteSpace
#print axioms ProbabilityTheory.wassersteinP_tendsto_iff_weak_and_moment
#print axioms OptimizationDynamics.exists_optimal_lipschitz_potential
#print axioms OptimizationDynamics.kantorovich_strong_duality_lsc
#print axioms ProbabilityTheory.exists_wassersteinP_geodesic_of_selector
#print axioms ProbabilityTheory.interactionEnergy_lintegral_displacement_convex
#print axioms ProbabilityTheory.differentialEntropy_displacement_convex
#print axioms ProbabilityTheory.klDiv_gibbs_kappa_displacement_convex

end OptimizationDynamicsTest.WassersteinGeneral
