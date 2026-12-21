/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.OptimalTransport.ExtendedFreeEnergy
import OptimizationDynamics.Dynamics.OptimalTransport.FreeEnergyJKO
import OptimizationDynamics.Dynamics.OptimalTransport.MultidimContinuity
import OptimizationDynamics.Dynamics.OptimalTransport.MultidimFokkerPlanck

/-!
# Verification Suite for Section 23 Checked Entries (`23.12`, `23.13`, `23.17`)

Exercises concrete non-vacuous instantiations of all main results in:
- `OptimizationDynamics.Dynamics.OptimalTransport.ExtendedFreeEnergy` (`23.12`),
- `OptimizationDynamics.Dynamics.OptimalTransport.FreeEnergyJKO` (`23.13`),
- `OptimizationDynamics.Dynamics.OptimalTransport.MultidimContinuity` (`23.17`, `ν = 0`),
- `OptimizationDynamics.Dynamics.OptimalTransport.MultidimFokkerPlanck` (`23.17`, `ν > 0`).
-/

namespace OptimizationDynamicsTest.FreeEnergyFokkerPlanck

open OptimizationDynamics
open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal MatrixOrder Laplacian

private lemma integrable_quad_stdGaussian (d : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ dist x 0 ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hexp := integrable_exp_sq_stdGaussian d (α := 1 / 4) (by norm_num)
  refine (hexp.const_mul 4).mono'
    ((continuous_id.dist continuous_const).pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := Real.add_one_le_exp (dist x 0 ^ 2 / 4)
  have h2 : dist x 0 ^ 2 / 4 ≤ Real.exp (1 / 4 * dist x 0 ^ 2) := by
    calc dist x 0 ^ 2 / 4 ≤ dist x 0 ^ 2 / 4 + 1 := by linarith
      _ ≤ Real.exp (dist x 0 ^ 2 / 4) := h1
      _ = Real.exp (1 / 4 * dist x 0 ^ 2) := by ring_nf
  linarith

private lemma lintegral_quad_stdGaussian_lt_top (d : ℕ) :
    (∫⁻ x : EuclideanSpace ℝ (Fin d), edist x 0 ^ 2
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) < ∞ := by
  have h_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ edist x 0 ^ 2) =
      fun x ↦ ENNReal.ofReal (dist x 0 ^ 2) := by
    ext x
    rw [edist_dist, ENNReal.ofReal_pow dist_nonneg]
  rw [h_eq, ← ofReal_integral_eq_lintegral_ofReal (integrable_quad_stdGaussian d)
    (.of_forall fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

private lemma lintegral_pair_sq_stdGaussian_lt_top (d : ℕ) :
    let E := EuclideanSpace ℝ (Fin d)
    (∫⁻ p : E × E, ENNReal.ofReal (dist p.1 p.2 ^ 2)
      ∂((stdGaussian E).prod (stdGaussian E))) < ∞ := by
  intro E
  have h_int : Integrable (fun p : E × E ↦ dist p.1 p.2 ^ 2)
      ((stdGaussian E).prod (stdGaussian E)) := by
    have hq := integrable_quad_stdGaussian d
    refine ((hq.comp_fst (ν := stdGaussian E)).const_mul 2 |>.add
      ((hq.comp_snd (μ := stdGaussian E)).const_mul 2)).mono'
      (continuous_dist.pow 2).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : dist p.1 p.2 ≤ dist p.1 0 + dist p.2 0 := dist_triangle_right p.1 p.2 0
    have hsq : (dist p.1 0 + dist p.2 0) ^ 2 ≤ 2 * dist p.1 0 ^ 2 + 2 * dist p.2 0 ^ 2 := by
      nlinarith [sq_nonneg (dist p.1 0 - dist p.2 0)]
    have h1 : dist p.1 p.2 ^ 2 ≤ (dist p.1 0 + dist p.2 0) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg htri 2
    exact h1.trans hsq
  rw [← ofReal_integral_eq_lintegral_ofReal h_int (.of_forall fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

/-! ### 1. Extended Free Energy Functional (`23.12`) -/

/-- Concrete 2D quadratic potential + quadratic interaction + relative entropy wrt `stdGaussian`:
weak lower semicontinuity, compact sublevels, uniform `P₂` coercivity, and Donsker–Varadhan. -/
theorem test_2d_extended_free_energy_and_donsker_varadhan :
    let E := EuclideanSpace ℝ (Fin 2)
    let V : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (dist x 0 ^ 2)
    let W : E × E → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (dist p.1 p.2 ^ 2)
    let gRef : ProbabilityMeasure E := (stdGaussian E).toProbabilityMeasure
    LowerSemicontinuous (fun μ : ProbabilityMeasure E ↦
        euclideanGibbsFreeEnergy V W 1 (μ : Measure E)) ∧
      IsCompact {μ : ProbabilityMeasure E |
        euclideanGibbsFreeEnergy V W 1 (μ : Measure E) ≤ 5} ∧
      (∃ C : ℝ, ∀ μ : Measure E, IsProbabilityMeasure μ →
        euclideanGibbsFreeEnergy V W 1 μ ≤ 5 →
        (∫⁻ x, edist x 0 ^ 2 ∂μ) ≤ ENNReal.ofReal C) ∧
      (∀ μ : Measure E, IsProbabilityMeasure μ →
        klDiv μ (gRef : Measure E) =
          ⨆ g : BoundedContinuousFunction E ℝ,
            ENNReal.ofReal
              ((∫ x, g x ∂μ) - Real.log (∫ x, Real.exp (g x) ∂(gRef : Measure E)))) := by
  intro E V W gRef
  have hV : LowerSemicontinuous V :=
    ENNReal.continuous_ofReal.comp_lowerSemicontinuous
      ((continuous_id.dist continuous_const).pow 2).lowerSemicontinuous
      (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h)
  have hW : LowerSemicontinuous W :=
    ENNReal.continuous_ofReal.comp_lowerSemicontinuous (continuous_dist.pow 2).lowerSemicontinuous
      (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h)
  have hlsc : LowerSemicontinuous (fun μ : ProbabilityMeasure E ↦
      euclideanGibbsFreeEnergy V W 1 (μ : Measure E)) := by
    obtain ⟨h1, _, _⟩ := extended_free_energy_lsc_and_coercive hV hW gRef one_ne_zero (by simp)
    exact h1
  obtain ⟨hcomp, hP2⟩ :=
    euclideanGibbsFreeEnergy_coercive_and_compact hV hW one_ne_zero (by simp) (M := 5) (by simp)
  refine ⟨hlsc, hcomp, hP2, fun μ hμ ↦ ?_⟩
  exact donsker_varadhan_variational_formula μ (gRef : Measure E)

/-- Concrete strict linear-mixture convexity of `klDiv` on a finite space (`23.12`). -/
theorem test_kl_div_strict_convex_bool :
    let ref : Measure Bool := (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)
    have _hprob_ref : IsProbabilityMeasure ref := ⟨by
      simp only [ref, Measure.coe_smul, Measure.coe_add, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, measure_univ, one_div]
      norm_num
      exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩
  let μ₁ : Measure Bool := Measure.dirac true
  let μ₂ : Measure Bool := Measure.dirac false
  let μmid : Measure Bool := ENNReal.ofReal (1 / 2 : ℝ) • μ₁ + ENNReal.ofReal (1 / 2 : ℝ) • μ₂
  klDiv μmid ref <
    ENNReal.ofReal (1 / 2 : ℝ) * klDiv μ₁ ref + ENNReal.ofReal (1 / 2 : ℝ) * klDiv μ₂ ref := by
  intro ref _hprob_ref μ₁ μ₂ μmid
  have hne : μ₁ ≠ μ₂ := by
    intro h
    have hpt := congrArg (fun m : Measure Bool ↦ m {true}) h
    simp [μ₁, μ₂] at hpt
  have hac₁ : μ₁ ≪ ref := Measure.AbsolutelyContinuous.mk fun s _ h0 ↦ by
    by_cases ht : true ∈ s
    · simp only [ref, Measure.coe_smul, Measure.coe_add, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul] at h0
      have hsum : (Measure.dirac true s + Measure.dirac false s) = 0 :=
        (mul_eq_zero.mp h0).resolve_left (by simp)
      have ht0 : Measure.dirac true s = 0 := (add_eq_zero.mp hsum).1
      simp [ht] at ht0
    · simp [μ₁, ht]
  have hac₂ : μ₂ ≪ ref := Measure.AbsolutelyContinuous.mk fun s _ h0 ↦ by
    by_cases hf : false ∈ s
    · simp only [ref, Measure.coe_smul, Measure.coe_add, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul] at h0
      have hsum : (Measure.dirac true s + Measure.dirac false s) = 0 :=
        (mul_eq_zero.mp h0).resolve_left (by simp)
      have hf0 : Measure.dirac false s = 0 := (add_eq_zero.mp hsum).2
      simp [hf] at hf0
    · simp [μ₂, hf]
  have hkl₁ : klDiv μ₁ ref < ∞ := by
    rw [klDiv_eq_lintegral_klFun_of_ac hac₁,
      ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
        (.of_forall fun _ ↦ klFun_nonneg ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_lt_top
  have hkl₂ : klDiv μ₂ ref < ∞ := by
    rw [klDiv_eq_lintegral_klFun_of_ac hac₂,
      ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
        (.of_forall fun _ ↦ klFun_nonneg ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_lt_top
  have hcvx := kl_div_strict_convex ref hne hkl₁ hkl₂ (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  norm_num at hcvx
  exact hcvx

/-! ### 2. Extended Free-Energy JKO Scheme (`23.13`) -/

/-- Concrete 2D JKO step existence from a singular Dirac input `μ₀ = δ_{e₀}` (infinite initial
relative entropy `F(μ₀) = ∞`), discrete `tsum` `W₂²` dissipation, and KL/Euclidean uniqueness
(`23.13`). -/
theorem test_2d_jko_existence_dissipation_and_uniqueness :
    let E := EuclideanSpace ℝ (Fin 2)
    let V : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (dist x 0 ^ 2)
    let W : E × E → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (dist p.1 p.2 ^ 2)
    let gRef : ProbabilityMeasure E := (stdGaussian E).toProbabilityMeasure
    let e₀ : E := EuclideanSpace.equiv (Fin 2) ℝ |>.symm ![1, 0]
    let μ₀_w2 : WassersteinTwoProbability (0 : E) :=
      ⟨⟨Measure.dirac e₀, inferInstance⟩, by simp⟩
    (∃ ν : Measure E,
      IsExtendedJKOStep (0 : E) (1 / 2) (euclideanGibbsFreeEnergy V W 1)
        (μ₀_w2.toProbabilityMeasure : Measure E) ν ∧
      euclideanGibbsFreeEnergy V W 1 ν < ∞) ∧
    (∃ ν₀ : Measure E,
      IsExtendedJKOStep (0 : E) (1 / 2) (extendedFreeEnergy V W (stdGaussian E) 0)
        (μ₀_w2.toProbabilityMeasure : Measure E) ν₀ ∧
      extendedFreeEnergy V W (stdGaussian E) 0 ν₀ < ∞) ∧
    (∃ seq : ℕ → WassersteinTwoProbability (0 : E),
      let F := extendedFreeEnergy V W (gRef : Measure E) 1
      Summable (fun k : ℕ ↦
        (wassersteinTwoCost ((seq (k + 2)).toProbabilityMeasure : Measure E)
          ((seq (k + 1)).toProbabilityMeasure : Measure E)).toReal) ∧
      (∑' k : ℕ,
        (wassersteinTwoCost ((seq (k + 2)).toProbabilityMeasure : Measure E)
          ((seq (k + 1)).toProbabilityMeasure : Measure E)).toReal) ≤
        2 * (1 / 2 : ℝ) * (F ((seq 1).toProbabilityMeasure : Measure E)).toReal) ∧
    (∀ ν₁ ν₂ : Measure E,
      IsExtendedJKOStep (0 : E) (1 / 2)
        (extendedFreeEnergy V (fun _ ↦ 0) (stdGaussian E) 1)
        (μ₀_w2.toProbabilityMeasure : Measure E) ν₁ →
      IsExtendedJKOStep (0 : E) (1 / 2)
        (extendedFreeEnergy V (fun _ ↦ 0) (stdGaussian E) 1)
        (μ₀_w2.toProbabilityMeasure : Measure E) ν₂ →
      ν₁ = ν₂) ∧
    (∀ ν₁ ν₂ : Measure E,
      IsExtendedJKOStep (0 : E) (1 / 2)
        (extendedFreeEnergy V (fun _ ↦ 0) (stdGaussian E) 0)
        (stdGaussian E) ν₁ →
      IsExtendedJKOStep (0 : E) (1 / 2)
        (extendedFreeEnergy V (fun _ ↦ 0) (stdGaussian E) 0)
        (stdGaussian E) ν₂ →
      ν₁ = ν₂) := by
  intro E V W gRef e₀ μ₀_w2
  let σ_w2 : WassersteinTwoProbability (0 : E) :=
    ⟨gRef, lintegral_quad_stdGaussian_lt_top 2⟩
  have hV : LowerSemicontinuous V :=
    ENNReal.continuous_ofReal.comp_lowerSemicontinuous
      ((continuous_id.dist continuous_const).pow 2).lowerSemicontinuous
      (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h)
  have hW : LowerSemicontinuous W :=
    ENNReal.continuous_ofReal.comp_lowerSemicontinuous (continuous_dist.pow 2).lowerSemicontinuous
      (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h)
  have hV_gauss : (∫⁻ x, V x ∂(stdGaussian E)) < ∞ := by
    simpa [V, edist_dist, ENNReal.ofReal_pow dist_nonneg] using lintegral_quad_stdGaussian_lt_top 2
  have hW_gauss : (∫⁻ p, W p ∂((stdGaussian E).prod (stdGaussian E))) < ∞ :=
    lintegral_pair_sq_stdGaussian_lt_top 2
  have hσ_1 : extendedFreeEnergy V W (gRef : Measure E) 1
      (σ_w2.toProbabilityMeasure : Measure E) < ∞ := by
    change extendedPotentialEnergyENNReal V (stdGaussian E) +
      extendedInteractionEnergy W (stdGaussian E) +
      1 * klDiv (stdGaussian E) (stdGaussian E) < ∞
    rw [klDiv_self, one_mul, add_zero]
    exact ENNReal.add_lt_top.mpr ⟨hV_gauss, ENNReal.mul_lt_top (by simp) hW_gauss⟩
  have hσ_0 : extendedFreeEnergy V W (stdGaussian E) 0
      (σ_w2.toProbabilityMeasure : Measure E) < ∞ := by
    change extendedPotentialEnergyENNReal V (stdGaussian E) +
      extendedInteractionEnergy W (stdGaussian E) +
      0 * klDiv (stdGaussian E) (stdGaussian E) < ∞
    rw [zero_mul, add_zero]
    exact ENNReal.add_lt_top.mpr ⟨hV_gauss, ENNReal.mul_lt_top (by simp) hW_gauss⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨ν, hstep, hfin⟩ := euclidean_gibbs_jko_step_exists hV hW one_ne_zero (by simp)
      (by norm_num : (0 : ℝ) < 1 / 2) hV_gauss hW_gauss μ₀_w2
    exact ⟨ν, hstep, hfin⟩
  · have hV_comp : ∀ C : ℝ≥0∞, C < ∞ → IsCompact {x : E | V x ≤ C} := fun C hC ↦ by
      have h_eq : {x : E | V x ≤ C} = Metric.closedBall (0 : E) (Real.sqrt C.toReal) := by
        ext x
        simp only [V, mem_ofPred_eq, Metric.mem_closedBall]
        constructor
        · intro hx
          have h1 : dist x 0 ^ 2 ≤ C.toReal :=
            (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
              (hx.trans_eq (ENNReal.ofReal_toReal hC.ne).symm)
          exact Real.le_sqrt_of_sq_le h1
        · intro hx
          have h1 : dist x 0 ^ 2 ≤ Real.sqrt C.toReal ^ 2 :=
            pow_le_pow_left₀ dist_nonneg hx 2
          rw [Real.sq_sqrt ENNReal.toReal_nonneg] at h1
          calc ENNReal.ofReal (dist x 0 ^ 2) ≤ ENNReal.ofReal C.toReal :=
              ENNReal.ofReal_le_ofReal h1
            _ = C := ENNReal.ofReal_toReal hC.ne
      rw [h_eq]
      exact isCompact_closedBall 0 (Real.sqrt C.toReal)
    obtain ⟨ν₀, hstep, hfin, _⟩ :=
      coercive_potential_jko_step_exists (0 : E) hV hV_comp hW (stdGaussian E)
        (by norm_num : (0 : ℝ) < 1 / 2) μ₀_w2 σ_w2 hσ_0
    exact ⟨ν₀, hstep, hfin⟩
  · refine ⟨freeEnergyJKOIterate (0 : E) hV hW gRef one_ne_zero (by simp)
        (by norm_num : (0 : ℝ) < 1 / 2) μ₀_w2 σ_w2 hσ_1, ?_⟩
    obtain ⟨_, _, _, hsumm, htsum⟩ :=
      free_energy_jko_dissipation_sum (0 : E) hV hW gRef one_ne_zero (by simp)
        (by norm_num : (0 : ℝ) < 1 / 2) μ₀_w2 σ_w2 hσ_1
    exact ⟨hsumm, htsum⟩
  · intro ν₁ ν₂ h₁ h₂
    have hfeas : ∃ ρ ∈ secondMomentProbabilities (0 : E),
        extendedFreeEnergy V (fun _ ↦ 0) (stdGaussian E) 1 ρ < ∞ := by
      refine ⟨stdGaussian E, ⟨inferInstance, lintegral_quad_stdGaussian_lt_top 2⟩, ?_⟩
      change extendedPotentialEnergyENNReal V (stdGaussian E) +
        extendedInteractionEnergy (fun _ ↦ 0) (stdGaussian E) +
        1 * klDiv (stdGaussian E) (stdGaussian E) < ∞
      simp only [extendedInteractionEnergy, lintegral_zero, mul_zero, add_zero, klDiv_self]
      exact hV_gauss
    exact free_energy_jko_unique_of_kl (0 : E) V (stdGaussian E) one_ne_zero (by simp) hfeas h₁ h₂
  · intro ν₁ ν₂ h₁ h₂
    have hV_conv : ∀ x y : E,
        V ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤
          (1 / 2 : ℝ≥0∞) * V x + (1 / 2 : ℝ≥0∞) * V y := fun x y ↦ by
      have hreal : dist ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) 0 ^ 2 ≤
          (1 / 2 : ℝ) * dist x 0 ^ 2 + (1 / 2 : ℝ) * dist y 0 ^ 2 := by
        simp only [dist_zero_right]
        have htri : ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ ≤
            (1 / 2 : ℝ) * ‖x‖ + (1 / 2 : ℝ) * ‖y‖ := by
          calc ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖
              ≤ ‖(1 / 2 : ℝ) • x‖ + ‖(1 / 2 : ℝ) • y‖ := norm_add_le _ _
            _ = (1 / 2 : ℝ) * ‖x‖ + (1 / 2 : ℝ) * ‖y‖ := by
                simp [norm_smul]
        have hsq : ((1 / 2 : ℝ) * ‖x‖ + (1 / 2 : ℝ) * ‖y‖) ^ 2 ≤
            (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
          nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
        exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
      have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div]
      calc V ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)
          ≤ ENNReal.ofReal ((1 / 2 : ℝ) * dist x 0 ^ 2 + (1 / 2 : ℝ) * dist y 0 ^ 2) :=
            ENNReal.ofReal_le_ofReal hreal
        _ = (1 / 2 : ℝ≥0∞) * V x + (1 / 2 : ℝ≥0∞) * V y := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num), hhalf]
    have hW_conv : ∀ p q : E × E,
        (fun _ : E × E ↦ (0 : ℝ≥0∞)) ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) ≤
          (1 / 2 : ℝ≥0∞) * (0 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) * (0 : ℝ≥0∞) := fun _ _ ↦ by simp
    have h_ac : (stdGaussian E : Measure E) ≪ volume := by
      have hS1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
      obtain ⟨_, _, _, _, _, _, h_ac0, _, _, _⟩ :=
        gaussian_matrix_brenier_transport (0 : E) (0 : E) hS1 hS1
      rwa [multivariateGaussian_zero_one] at h_ac0
    have hfeas : ∃ ρ ∈ secondMomentProbabilities (0 : E),
        extendedFreeEnergy V (fun _ ↦ 0) (stdGaussian E) 0 ρ < ∞ := by
      refine ⟨stdGaussian E, ⟨inferInstance, lintegral_quad_stdGaussian_lt_top 2⟩, ?_⟩
      change extendedPotentialEnergyENNReal V (stdGaussian E) +
        extendedInteractionEnergy (fun _ ↦ 0) (stdGaussian E) +
        0 * klDiv (stdGaussian E) (stdGaussian E) < ∞
      simp only [extendedInteractionEnergy, lintegral_zero, mul_zero, zero_mul, add_zero]
      exact hV_gauss
    exact free_energy_jko_unique_euclidean hV.measurable hV_conv measurable_const hW_conv
      (stdGaussian E) h_ac hfeas h₁ h₂

/-! ### 3. Multidimensional Continuity, Stein Identity, and Fokker–Planck PDE (`23.17`) -/

/-- Concrete 2D characteristic continuity PDE (`ν = 0`) and Brenier geodesic Eulerian continuity
PDE (`23.17`). -/
theorem test_2d_continuity_and_brenier_geodesic :
    let E := EuclideanSpace ℝ (Fin 2)
    let μ₀ : ProbabilityMeasure E := (stdGaussian E).toProbabilityMeasure
    let m₀ : E := EuclideanSpace.equiv (Fin 2) ℝ |>.symm ![2, -1]
    let T_char : ℝ → E → E := fun t x ↦ x + t • m₀
    let hT_char : ∀ t, Measurable (T_char t) := fun t ↦ measurable_id.add_const (t • m₀)
    IsWeakFokkerPlanck (characteristicFlow μ₀ T_char hT_char) (fun _ _ ↦ m₀) 0 Set.univ ∧
    (∃ (T : E → E) (hT : Measurable T) (v : ℝ → E → E),
      let γ : ℝ → E → E := fun t x ↦ (1 - t) • x + t • T x
      let μ_geo := characteristicFlow μ₀ γ
        (fun t ↦ (measurable_id.const_smul (1 - t)).add (hT.const_smul t))
      μ_geo 0 = μ₀ ∧
      (μ_geo 1 : Measure E) =
        multivariateGaussian m₀ (Matrix.diagonal ![4, 9]) ∧
      IsWeakFokkerPlanck μ_geo v 0 Set.univ) := by
  intro E μ₀ m₀ T_char hT_char
  constructor
  · refine multidim_characteristic_continuity μ₀ T_char (fun _ _ ↦ m₀) Set.univ hT_char
      (fun _ _ ↦ measurable_const) fun t _ ↦
        ⟨Set.univ, Filter.univ_mem, fun _ ↦ ‖m₀‖, integrable_const _,
          fun r _ x ↦ by
            simpa [T_char] using ((hasDerivAt_id r).smul_const m₀).const_add x,
          fun _ _ _ ↦ le_rfl⟩
  · have hS1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
    have hS2 : (Matrix.diagonal ![(4 : ℝ), 9]).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
      have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hx
        ext i
        fin_cases i <;> simp [h]
      have hdot : star x ⬝ᵥ Matrix.mulVec (Matrix.diagonal ![(4 : ℝ), 9]) x =
          4 * x 0 ^ 2 + 9 * x 1 ^ 2 := by
        simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, star_trivial,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hdot]
      rcases hx01 with h0 | h1
      · have hpos : 0 < 4 * x 0 ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero h0)
        linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) (sq_nonneg (x 1))]
      · have hpos : 0 < 9 * x 1 ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero h1)
        linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg (x 0))]
    obtain ⟨_, _, _, _, hμ₁_mom, hμ₂_mom, hμ₁_ac, _, _, _⟩ :=
      gaussian_matrix_brenier_transport (0 : E) m₀ hS1 hS2
    have h1_eq : multivariateGaussian (0 : E) (1 : Matrix (Fin 2) (Fin 2) ℝ) = stdGaussian E :=
      multivariateGaussian_zero_one
    rw [h1_eq] at hμ₁_mom hμ₁_ac
    let ν : ProbabilityMeasure E :=
      ⟨multivariateGaussian m₀ (Matrix.diagonal ![4, 9]), by
        dsimp only [multivariateGaussian]
        exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩
    obtain ⟨T, hT, v, ⟨h0, h1⟩, _, _, hfp⟩ :=
      multidim_brenier_geodesic_continuity (μ₀ := μ₀) (ν := ν) hμ₁_mom hμ₂_mom hμ₁_ac
    refine ⟨T, hT, v, h0, ?_, hfp⟩
    simpa [ν] using congrArg Subtype.val h1

/-- Concrete 2D Stein identity tested on BOTH `BoundedC2Test.ofSchwartz` and
`BoundedC2Test.ofHasCompactSupport`, plus 2D heat PDE, 2D Langevin PDE, and Gibbs equilibrium
contraction (`23.17`). -/
theorem test_2d_stein_heat_langevin_and_gibbs
    (φ_sch : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℝ)
    (f_cs : EuclideanSpace ℝ (Fin 2) → ℝ) (hf_c2 : ContDiff ℝ 2 f_cs)
    (hf_supp : HasCompactSupport f_cs) :
    let E := EuclideanSpace ℝ (Fin 2)
    let μ₀ : ProbabilityMeasure E := (stdGaussian E).toProbabilityMeasure
    let m : E := EuclideanSpace.equiv (Fin 2) ℝ |>.symm ![1, -2]
    let θ : ℝ := 2
    let ν : ℝ := 3
    (∫ z : E, inner ℝ (gradient (BoundedC2Test.ofSchwartz φ_sch) (m + (3 : ℝ) • z)) z
        ∂stdGaussian E =
      (3 : ℝ) * ∫ z : E, Δ (BoundedC2Test.ofSchwartz φ_sch : E → ℝ) (m + (3 : ℝ) • z)
        ∂stdGaussian E) ∧
    (∫ z : E, inner ℝ (gradient (BoundedC2Test.ofHasCompactSupport f_cs hf_c2 hf_supp)
        (m + (1 / 2 : ℝ) • z)) z ∂stdGaussian E =
      (1 / 2 : ℝ) * ∫ z : E,
        Δ (BoundedC2Test.ofHasCompactSupport f_cs hf_c2 hf_supp : E → ℝ) (m + (1 / 2 : ℝ) • z)
        ∂stdGaussian E) ∧
    (heatFlow μ₀ ν 0 = μ₀ ∧
      IsWeakFokkerPlanck (heatFlow μ₀ ν) (fun _ _ ↦ 0) ν (Set.Ioi 0)) ∧
    (ouFlow μ₀ m θ ν 0 = μ₀ ∧
      IsWeakFokkerPlanck (ouFlow μ₀ m θ ν) (fun _ x ↦ -θ • (x - m)) ν (Set.Ioi 0)) ∧
    (IsWeakFokkerPlanck (fun _ ↦ gibbsEquilibrium m θ ν) (fun _ x ↦ -θ • (x - m)) ν Set.univ ∧
      (∀ t ≥ 0, ouFlow (gibbsEquilibrium m θ ν) m θ ν t = gibbsEquilibrium m θ ν) ∧
      (∀ t ≥ 0,
        wassersteinTwoCost (ouFlow μ₀ m θ ν t : Measure E)
          (gibbsEquilibrium m θ ν : Measure E) ≤
        ENNReal.ofReal (Real.exp (-2 * θ * t)) *
          wassersteinTwoCost (μ₀ : Measure E) (gibbsEquilibrium m θ ν : Measure E))) := by
  intro E μ₀ m θ ν
  have hmom : Integrable (fun x : E ↦ ‖x‖) (μ₀ : Measure E) :=
    (IsGaussian.integrable_id (μ := stdGaussian E)).norm
  refine ⟨multidim_gaussian_stein_identity (BoundedC2Test.ofSchwartz φ_sch) m 3,
    multidim_gaussian_stein_identity
      (BoundedC2Test.ofHasCompactSupport f_cs hf_c2 hf_supp) m (1 / 2),
    multidim_heat_fokker_planck μ₀ (by norm_num : (0 : ℝ) < ν),
    multidim_langevin_fokker_planck μ₀ m
      (by norm_num : (0 : ℝ) < θ) (by norm_num : (0 : ℝ) < ν) hmom,
    ?_⟩
  obtain ⟨hstat, hinv, hcon⟩ :=
    multidim_langevin_gibbs_convergence m (by norm_num : (0 : ℝ) < θ) (by norm_num : (0 : ℝ) < ν)
  refine ⟨hstat, hinv, fun t ht ↦ hcon.2 μ₀ ht⟩

/-! ### 4. Standard-Axiom Audit for All 17 `@[main_result]` Theorems -/

-- 23.12 (`ExtendedFreeEnergy`)
#print axioms OptimizationDynamics.extended_interaction_energy_lower_semicontinuous
#print axioms OptimizationDynamics.donsker_varadhan_variational_formula
#print axioms OptimizationDynamics.kl_div_lower_semicontinuous
#print axioms OptimizationDynamics.kl_div_compact_sublevels
#print axioms OptimizationDynamics.kl_div_strict_convex
#print axioms OptimizationDynamics.extended_free_energy_lsc_and_coercive

-- 23.13 (`FreeEnergyJKO`)
#print axioms OptimizationDynamics.free_energy_jko_step_exists
#print axioms OptimizationDynamics.coercive_potential_jko_step_exists
#print axioms OptimizationDynamics.free_energy_jko_dissipation_sum
#print axioms OptimizationDynamics.free_energy_jko_unique_of_kl
#print axioms OptimizationDynamics.free_energy_jko_unique_euclidean

-- 23.17 (`MultidimContinuity` & `MultidimFokkerPlanck`)
#print axioms OptimizationDynamics.multidim_characteristic_continuity
#print axioms OptimizationDynamics.multidim_brenier_geodesic_continuity
#print axioms OptimizationDynamics.multidim_gaussian_stein_identity
#print axioms OptimizationDynamics.multidim_heat_fokker_planck
#print axioms OptimizationDynamics.multidim_langevin_fokker_planck
#print axioms OptimizationDynamics.multidim_langevin_gibbs_convergence

end OptimizationDynamicsTest.FreeEnergyFokkerPlanck
