/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.OptimalControl.Stochastic.MultidimDynkin
import OptimizationDynamics.OptimalControl.Stochastic.MultidimGirsanov
import OptimizationDynamics.OptimalControl.Stochastic.MultidimGirsanovMartingale
import OptimizationDynamics.OptimalControl.Stochastic.MultidimRelaxedValue
import OptimizationDynamics.OptimalControl.Stochastic.MultidimViscosityDPP
import OptimizationDynamics.OptimalControl.Stochastic.MultidimWeakFeedback

/-! # Non-Vacuous Witnesses and Axiom Checks (`16.07`–`16.09`)

This test module provides concrete multidimensional witnesses for:
* `16.07`: 2D drift-controlled SDE with nonconvex control set `{-1, 1} ⊆ ℝ`.
* `16.08`: 2D weak existence and uniqueness in law for a genuinely discontinuous sign feedback
  drift `b(t, x) = (if x 0 ≥ 0 then 1 else -1) e₀`, plus invertible diffusion existence.
* `16.09`: 2D stochastic dynamic programming yielding a Crandall–Lions viscosity solution for
  constant running cost `ℓ ≡ 1` and exact linear value `V(t, x) = T - t`.
* `#print axioms` on all 11 `@[main_result]` declarations across `16.07`–`16.09`.
-/

set_option linter.privateModule false
open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFin.FilteredIto.CommonPredictable
open MathFin.ItoIntegralL2
open OptimizationDynamics.Probability.Multidim
open OptimizationDynamics.OptimalControl.Stochastic
open scoped NNReal ENNReal

namespace OptimizationDynamicsTest.MultidimStochasticControlChecked

/-! ### `16.08` Witness: Discontinuous 2D sign feedback drift -/

/-- Genuinely discontinuous 2D Markovian feedback drift `b(t, x) = (if x 0 ≥ 0 then 1 else -1) e₀`.
-/
noncomputable def signFeedbackDrift2D (_t : ℝ≥0) (x : MultiState 2) : MultiState 2 :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (if 0 ≤ x.ofLp 0 then (1 : ℝ) else -1) else 0

lemma signFeedbackDrift2D_not_continuous :
    ¬ Continuous (signFeedbackDrift2D 0) := by
  intro hcont
  have hcoord : Continuous (fun r : ℝ ↦ (signFeedbackDrift2D 0 (r • basisVec 2 0)).ofLp 0) := by
    have h1 := ((continuous_apply (0 : Fin 2)).comp (PiLp.continuous_ofLp 2 _)).comp hcont
    exact h1.comp (continuous_id.smul continuous_const)
  have heq : (fun r : ℝ ↦ (signFeedbackDrift2D 0 (r • basisVec 2 0)).ofLp 0) =
      fun r : ℝ ↦ if 0 ≤ r then (1 : ℝ) else -1 := by
    ext r; simp [signFeedbackDrift2D, basisVec]
  rw [heq] at hcoord
  have hlim : Tendsto (fun n : ℕ ↦ (-(1 / ((n : ℝ) + 1)) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using h1.neg
  have hval := (hcoord.tendsto 0).comp hlim
  have hconst : (fun n : ℕ ↦ if (0 : ℝ) ≤ -(1 / ((n : ℝ) + 1)) then (1 : ℝ) else -1) =
      fun _ ↦ (-1 : ℝ) := by
    ext n
    have hneg : -(1 / ((n : ℝ) + 1)) < 0 := by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    rw [ite_eq_right (not_le.mpr hneg)]
  change Tendsto (fun n : ℕ ↦ if (0 : ℝ) ≤ -(1 / ((n : ℝ) + 1)) then (1 : ℝ) else -1)
    atTop (𝓝 (if (0 : ℝ) ≤ 0 then (1 : ℝ) else -1)) at hval
  rw [hconst, ite_eq_left le_rfl] at hval
  have heq' : (-1 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hval
  norm_num at heq'

lemma signFeedbackDrift2D_measurable : Measurable (Function.uncurry signFeedbackDrift2D) := by
  have h0 : Measurable (fun p : ℝ≥0 × MultiState 2 ↦ (p.2).ofLp 0) :=
    ((continuous_apply (0 : Fin 2)).comp (PiLp.continuous_ofLp 2
      (fun _ : Fin 2 ↦ ℝ))).measurable.comp measurable_snd
  have hset : MeasurableSet {p : ℝ≥0 × MultiState 2 | (0 : ℝ) ≤ (p.2).ofLp 0} :=
    measurableSet_le measurable_const h0
  have hpi : Measurable (fun p : ℝ≥0 × MultiState 2 ↦ fun i : Fin 2 ↦
      if i = 0 then (if (0 : ℝ) ≤ (p.2).ofLp 0 then (1 : ℝ) else -1) else 0) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    by_cases hi : i = 0
    · simp only [hi, ite_true]
      exact Measurable.ite hset measurable_const measurable_const
    · simp only [hi, ite_false]; exact measurable_const
  exact (PiLp.continuous_toLp 2 _).measurable.comp hpi

lemma signFeedbackDrift2D_norm_le (t : ℝ≥0) (x : MultiState 2) :
    ‖signFeedbackDrift2D t x‖ ≤ 1 := by
  have hsq : ‖signFeedbackDrift2D t x‖ ^ 2 ≤ 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [signFeedbackDrift2D, Fin.sum_univ_two, ite_true,
      show (1 : Fin 2) ≠ 0 by decide, ite_false, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    split_ifs <;> norm_num
  nlinarith [norm_nonneg (signFeedbackDrift2D t x)]

/-- Non-vacuous 2D existence and uniqueness in law for the discontinuous sign feedback SDE. -/
theorem witness_discontinuous_feedback_2d (T : ℝ≥0) (x₀ : MultiState 2) :
    ∃ (Q : Measure (MultiWienerPath 2))
      (Wt : Fin 2 → ℝ≥0 → MultiWienerPath 2 → ℝ)
      (X : ℝ≥0 → MultiWienerPath 2 → MultiState 2),
      IsWeakAdditiveFeedbackSolution T signFeedbackDrift2D x₀
        (multiWienerFiltration 2) Q Wt X :=
  exists_weak_solution_measurable_feedback T signFeedbackDrift2D zero_le_one
    signFeedbackDrift2D_measurable (fun t _ x ↦ signFeedbackDrift2D_norm_le t x) x₀

/-- Non-vacuous 2D multiplicative-noise weak existence with `σ_j(t, x) = e_j` and discontinuous
drift `signFeedbackDrift2D`. -/
theorem witness_diffusion_feedback_2d (T : ℝ≥0) (x₀ : MultiState 2) :
    ∃ (Q : Measure (MultiWienerPath 2))
      (Wt : Fin 2 → ℝ≥0 → MultiWienerPath 2 → ℝ)
      (X : ℝ≥0 → MultiWienerPath 2 → MultiState 2),
      IsWeakDiffusionFeedbackSolution T signFeedbackDrift2D
        (fun _ _ j ↦ basisVec 2 j) x₀ (multiWienerFiltration 2) Q Wt X := by
  let invB : ℝ≥0 → MultiState 2 → Fin 2 → ℝ := fun _ x j ↦
    if j = 0 then (if 0 ≤ x.ofLp 0 then (1 : ℝ) else -1) else 0
  have hinv_m (j : Fin 2) : Measurable (fun p : ℝ≥0 × MultiState 2 ↦ invB p.1 p.2 j) := by
    by_cases hj : j = 0
    · simp only [invB, hj, ite_true]
      have h0 : Measurable (fun p : ℝ≥0 × MultiState 2 ↦ (p.2).ofLp 0) :=
        ((continuous_apply (0 : Fin 2)).comp (PiLp.continuous_ofLp 2
          (fun _ : Fin 2 ↦ ℝ))).measurable.comp measurable_snd
      exact Measurable.ite (measurableSet_le measurable_const h0) measurable_const measurable_const
    · simp only [invB, hj, ite_false]; exact measurable_const
  exact exists_weak_solution_measurable_feedback_diffusion T signFeedbackDrift2D
    (fun _ _ j ↦ basisVec 2 j) invB (Lσ := 0) (Mσ := 1) (M := 1)
    (fun _ ↦ continuous_const)
    (fun _ _ ↦ LipschitzWith.const _)
    (fun _ _ j ↦ by
      have : ‖basisVec 2 j‖ = 1 := by
        have hsq : ‖basisVec 2 j‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          fin_cases j <;> simp [basisVec]
        nlinarith [norm_nonneg (basisVec 2 j)]
      rw [this]; norm_num)
    signFeedbackDrift2D_measurable hinv_m
    (fun _ _ x ↦ by
      ext i; fin_cases i <;>
        (simp only [invB, signFeedbackDrift2D, basisVec, Fin.sum_univ_two, ite_true, ite_false,
          show (1 : Fin 2) ≠ 0 by decide, zero_smul, add_zero];
         split_ifs <;> simp_all))
    (fun _ _ x ↦ by simp only [invB, Fin.sum_univ_two, ite_true,
      show (1 : Fin 2) ≠ 0 by decide, ite_false]; split_ifs <;> norm_num)
    x₀

/-- Uniqueness in law witness: any two weak solutions for `signFeedbackDrift2D` agree on all
bounded Borel path functionals. -/
theorem witness_unique_law_discontinuous_2d (T : ℝ≥0) (x₀ : MultiState 2)
    {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {ℱ₂ : Filtration ℝ≥0 mΩ₂}
    {ℙ₁ : Measure Ω₁} {ℙ₂ : Measure Ω₂}
    {W₁ : Fin 2 → ℝ≥0 → Ω₁ → ℝ} {W₂ : Fin 2 → ℝ≥0 → Ω₂ → ℝ}
    {X₁ : ℝ≥0 → Ω₁ → MultiState 2} {X₂ : ℝ≥0 → Ω₂ → MultiState 2}
    (h1 : IsWeakAdditiveFeedbackSolution T signFeedbackDrift2D x₀ ℱ₁ ℙ₁ W₁ X₁)
    (h2 : IsWeakAdditiveFeedbackSolution T signFeedbackDrift2D x₀ ℱ₂ ℙ₂ W₂ X₂)
    {F : MultiWienerPath 2 → ℝ} (hF_m : Measurable F) {CF : ℝ} (hF_bd : ∀ w, |F w| ≤ CF) :
    ∫ ω, F (shiftedClampedPath x₀ T (fun t ↦ X₁ t ω) (h1.path_cont ω)) ∂ℙ₁ =
      ∫ ω, F (shiftedClampedPath x₀ T (fun t ↦ X₂ t ω) (h2.path_cont ω)) ∂ℙ₂ :=
  unique_law_measurable_feedback T signFeedbackDrift2D zero_le_one
    signFeedbackDrift2D_measurable (fun t _ x ↦ signFeedbackDrift2D_norm_le t x)
    x₀ h1 h2 hF_m hF_bd

/-! ### `16.07` Witness: 2D nonconvex two-point control set `{-1, 1}` -/

/-- Non-vacuous 2D chattering data on the nonconvex compact set `{-1, 1} ⊆ ℝ`. -/
noncomputable def chatteringData2D (T : ℝ≥0) :
    MultidimChatteringData T 2 2 ℝ ({-1, 1} : Set ℝ) where
  drift := fun _ x u ↦ u • basisVec 2 0 + (1 / 2 : ℝ) • x
  diff := fun _ _ j ↦ basisVec 2 j
  driftLip := 1
  diffLip := 0
  driftAnchor := 1
  diffAnchor := 1
  drift_cont := by
    have h1 : Continuous (fun q : (ℝ≥0 × MultiState 2) × ℝ ↦ q.2 • basisVec 2 0) :=
      continuous_snd.smul continuous_const
    have h2 : Continuous (fun q : (ℝ≥0 × MultiState 2) × ℝ ↦ (1 / 2 : ℝ) • q.1.2) :=
      (continuous_const : Continuous fun _ : (ℝ≥0 × MultiState 2) × ℝ ↦ (1 / 2 : ℝ)).smul
        (continuous_snd.comp continuous_fst)
    exact h1.add h2
  diff_cont := fun _ ↦ continuous_const
  drift_lipschitz := fun _ u ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), NNReal.coe_one, one_mul]
    linarith [norm_nonneg (x - y)]
  diff_lipschitz := fun _ _ ↦ LipschitzWith.const _
  driftAnchor_nonneg := zero_le_one
  diffAnchor_nonneg := zero_le_one
  drift_anchor_bound := fun _ _ u hu ↦ by
    have hnorm : ‖basisVec 2 0‖ = 1 := by
      have hsq : ‖basisVec 2 0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [basisVec]
      nlinarith [norm_nonneg (basisVec 2 0)]
    simp only [smul_zero, add_zero, norm_smul, hnorm, mul_one]
    rcases hu with rfl | rfl <;> norm_num
  diff_anchor_bound := fun _ _ j ↦ by
    have hsq : ‖basisVec 2 j‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      fin_cases j <;> simp [basisVec]
    nlinarith [norm_nonneg (basisVec 2 j)]

/-- Concrete 2D zero-relaxation-gap instantiation on `U_set = {-1, 1}`. -/
theorem witness_zero_relaxation_gap_2d (T : ℝ≥0) (x₀ : MultiState 2) :
    let D := chatteringData2D T
    let ℓ : ℝ≥0 → MultiState 2 → ℝ → ℝ := fun _ _ u ↦ u ^ 2
    let g : MultiState 2 → ℝ := fun x ↦ ‖x‖
    let hW := (isIndepFilteredBrownian_multiWiener 2).toIsOrthogonalFilteredBrownian
    (∀ (u : AdmissibleControl (multiWienerFiltration 2) ℝ (fun _ _ ↦ {-1, 1}))
        (Xu : ℝ≥0 → MultiWienerPath 2 → MultiState 2),
      IsGlobalMultiSDESolution hW (D.toStrictSDEData u) (fun _ ↦ x₀) Xu →
      IsGlobalMultiSDESolution hW (D.toRelaxedSDEData (diracRelaxedControl u)) (fun _ ↦ x₀) Xu ∧
      multidimRelaxedBolzaCost (μ := multiWienerMeasure 2) (T := T) ℓ g
        (diracRelaxedControl u) Xu =
        multidimStrictBolzaCost (μ := multiWienerMeasure 2) (T := T) ℓ g u Xu) ∧
    (∀ (κ : MultidimRelaxedControl (multiWienerFiltration 2) ℝ {-1, 1})
        (Xκ : ℝ≥0 → MultiWienerPath 2 → MultiState 2),
      IsGlobalMultiSDESolution hW (D.toRelaxedSDEData κ) (fun _ ↦ x₀) Xκ →
      ∀ {ε : ℝ}, 0 < ε →
      ∃ (u : AdmissibleControl (multiWienerFiltration 2) ℝ (fun _ _ ↦ {-1, 1}))
        (Xu : ℝ≥0 → MultiWienerPath 2 → MultiState 2),
        IsGlobalMultiSDESolution hW (D.toStrictSDEData u) (fun _ ↦ x₀) Xu ∧
        |multidimStrictBolzaCost (μ := multiWienerMeasure 2) (T := T) ℓ g u Xu -
          multidimRelaxedBolzaCost (μ := multiWienerMeasure 2) (T := T) ℓ g κ Xκ| < ε) := by
  exact multidim_relaxed_value_eq_strict_inf
    (isIndepFilteredBrownian_multiWiener 2).toIsOrthogonalFilteredBrownian
    (isCompact_singleton.union isCompact_singleton) ⟨-1, Or.inl rfl⟩
    (chatteringData2D T) (fun _ _ u ↦ u ^ 2) (fun x ↦ ‖x‖) (Lℓ := 0) (Lg := 1) (Mℓ := 1) zero_le_one
    (continuous_snd.pow 2) (fun _ _ ↦ LipschitzWith.const _)
    (fun _ _ u hu ↦ by rcases hu with rfl | rfl <;> norm_num)
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      exact abs_norm_sub_norm_le x y)
    stronglyMeasurable_const (memLp_const x₀)

/-! ### `16.09` Witness: 2D viscosity HJB solution from DPP -/

/-- Concrete 2D instantiation of `multidim_dpp_implies_viscosity_solution` for constant running
cost `ℓ ≡ 1`, zero drift/diffusion, and exact value function `V(t, x) = T - t`. -/
theorem witness_viscosity_dpp_2d (T : ℝ≥0) :
    IsMultidimViscositySolution (d := 2) (m := 2) (U := ℝ)
      (fun _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) (fun _ _ _ ↦ 1) ({0} : Set ℝ) T
      (fun t _ ↦ (T : ℝ) - t) := by
  let hW := (isIndepFilteredBrownian_multiWiener 2).toIsOrthogonalFilteredBrownian
  have hsub_int (h : ℝ≥0) :
      ∫ _ω : MultiWienerPath 2, ∫ _s in Ioc (0 : ℝ≥0) h, (1 : ℝ) ∂timeMeasure
        ∂(multiWienerMeasure 2) = (h : ℝ) := by
    simp [Measure.real, MathFin.ItoIntegralL2.timeMeasure_Ioc]
  exact multidim_dpp_implies_viscosity_solution hW T
    (fun _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) (fun _ _ _ ↦ 1)
    isCompact_singleton ⟨0, rfl⟩
    (Lb := 0) (Lσ := 0) (M₀ := 0) (Cℓ := 1)
    continuous_const (fun _ ↦ continuous_const) continuous_const
    (fun _ _ ↦ LipschitzWith.const _) (fun _ _ _ ↦ LipschitzWith.const _)
    (fun _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ x _ ↦ by simp only [abs_one, NNReal.coe_one, one_mul]; linarith [sq_nonneg ‖x‖])
    (fun t _ ↦ (T : ℝ) - t)
    (fun _ _ h _ _ _ _ _ _ _ _ _ ↦ by
      refine ⟨integrable_const _, ?_⟩
      rw [hsub_int h, integral_const, probReal_univ, one_smul]; linarith)
    (fun t₀ x₀ h _ _ _ _ _ ↦ by
      let C := shiftedDetControlledData (d := 2) (m := 2) (U := ℝ)
        (fun _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) (Lb := 0) (Lσ := 0) (M₀ := 0)
        continuous_const (fun _ ↦ continuous_const)
        (fun _ _ ↦ LipschitzWith.const _) (fun _ _ _ ↦ LipschitzWith.const _)
        (fun _ _ ↦ by simp) (fun _ _ _ ↦ by simp) t₀
        (ℱ := multiWienerFiltration 2) (μ := multiWienerMeasure 2)
      let ua : AdmissibleControl (multiWienerFiltration 2) ℝ (fun _ _ ↦ ({0} : Set ℝ)) :=
        ⟨fun _ _ ↦ 0, stronglyMeasurable_const, fun _ _ ↦ rfl⟩
      obtain ⟨X, hX, _⟩ := existsUnique_global_multi_nonautonomous_sde hW
        (C.toNonautonomousData ua.predictable) stronglyMeasurable_const (memLp_const x₀)
      obtain ⟨bZ, HZ, hsol⟩ := hX.horizon_solution h
      exact ⟨ua, X, bZ, HZ, hsol, integrable_const _, by
        rw [hsub_int h, integral_const, probReal_univ, one_smul]; nlinarith⟩)

/-! ### Axiom checks for all 11 `@[main_result]` declarations -/

#print axioms OptimizationDynamics.OptimalControl.Stochastic.multidim_nonlinear_sde_chattering_l2
#print axioms OptimizationDynamics.OptimalControl.Stochastic.multidim_relaxed_value_eq_strict_inf
#print axioms OptimizationDynamics.OptimalControl.Stochastic.multidim_doleans_dade_martingale
#print axioms OptimizationDynamics.OptimalControl.Stochastic.multidim_girsanov_brownian
#print axioms
  OptimizationDynamics.OptimalControl.Stochastic.exists_weak_solution_measurable_feedback
#print axioms
  OptimizationDynamics.OptimalControl.Stochastic.exists_weak_solution_measurable_feedback_diffusion
#print axioms OptimizationDynamics.OptimalControl.Stochastic.unique_law_measurable_feedback
#print axioms OptimizationDynamics.OptimalControl.Stochastic.multidim_controlled_dynkin_td
#print axioms
  OptimizationDynamics.OptimalControl.Stochastic.multidim_dpp_implies_viscosity_subsolution
#print axioms
  OptimizationDynamics.OptimalControl.Stochastic.multidim_dpp_implies_viscosity_supersolution
#print axioms
  OptimizationDynamics.OptimalControl.Stochastic.multidim_dpp_implies_viscosity_solution

end OptimizationDynamicsTest.MultidimStochasticControlChecked
