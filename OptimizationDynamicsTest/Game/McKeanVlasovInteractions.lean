/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.MeanField.McKeanVlasovChaos
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Tactic.NormNum

/-!
# Regression tests for McKean–Vlasov dynamics, stability and chaos (`20.01`–`20.03`)

Concrete non-vacuous witnesses and `#print axioms` audits for every `@[main_result]` in:
- `McKeanVlasovFlow`: deterministic and Brownian McKean–Vlasov existence/uniqueness and
  Picard–Volterra contraction on `ℝ`.
- `McKeanVlasovStability`: `W₂` stability, dissipative contraction with unique stationary law
  for a mean-field Ornstein–Uhlenbeck / Kuramoto-style drift, and a concrete Feller
  `MarkovSemigroup` on `ℝ` converging weakly to `δ₀`.
- `MeanFieldInteractions`: Lions chain rule, weak Vlasov PDE, genuinely non-additive
  `sin`-modulated mean-field interaction `F(t, x, ∫ y dμ(y)) = -2 x + sin(∫ y dμ(y))`, and
  global interacting `N`-particle well-posedness.
- `McKeanVlasovChaos`: quantitative `O(1/√N)` Sznitman propagation of chaos on `ℝ`.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
open ProbabilityTheory OptimizationDynamics.HilbertLions OptimizationDynamics.McKeanVlasovFlow

section ConcreteModels

/-- Non-additive dissipative mean-field drift on `ℝ`: `b(t, x, μ) = -2 x + sin(∫ y dμ(y))`. -/
noncomputable def kuramotoModulatedDrift : LipschitzDrift ℝ :=
  nonadditiveFeatureDrift (G := ℝ) (fun _ y ↦ y) 1
    (fun _ _ y y' ↦ by
      simp [NNReal.coe_one, one_mul])
    (fun _ x z ↦ -2 * x + Real.sin z) 2
    (fun _ x x' z z' ↦ by
      have hs : |Real.sin z - Real.sin z'| ≤ |z - z'| := by
        simpa [dist_eq_norm, Real.norm_eq_abs] using Real.lipschitzWith_sin.dist_le_mul z z'
      have hsub : (-2 * x + Real.sin z) - (-2 * x' + Real.sin z') =
          -2 * (x - x') + (Real.sin z - Real.sin z') := by ring
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, hsub]
      calc |-2 * (x - x') + (Real.sin z - Real.sin z')|
          ≤ |-2 * (x - x')| + |Real.sin z - Real.sin z'| := abs_add_le _ _
        _ = 2 * |x - x'| + |Real.sin z - Real.sin z'| := by rw [abs_mul]; norm_num
        _ ≤ 2 * |x - x'| + |z - z'| := add_le_add le_rfl hs
        _ ≤ 2 * (|x - x'| + |z - z'|) := by linarith [abs_nonneg (z - z')])
    (fun _ _ ↦ continuous_const)

/-- Strict dissipativity `(α = 2, β = 1)` of `kuramotoModulatedDrift`. -/
theorem isDissipative_kuramotoModulatedDrift :
    IsDissipativeDrift kuramotoModulatedDrift 2 1 where
  beta_nonneg := by norm_num
  beta_lt_alpha := by norm_num
  inner_le _ x y μ ν := by
    have hmean : |∫ z : ℝ, z ∂(μ.toProbabilityMeasure : Measure ℝ) -
        ∫ z : ℝ, z ∂(ν.toProbabilityMeasure : Measure ℝ)| ≤ dist μ ν := by
      have hw1 : wassersteinOneEDist (μ.toProbabilityMeasure : Measure ℝ)
          (ν.toProbabilityMeasure : Measure ℝ) ≠ ∞ :=
        (wassersteinOneEDist_lt_top (0 : ℝ) μ.firstMoment_lt_top ν.firstMoment_lt_top).ne
      have hkr := norm_integral_sub_le_mul_wassersteinOneDist (f := id) LipschitzWith.id
        (integrable_of_lipschitzWith LipschitzWith.id μ)
        (integrable_of_lipschitzWith LipschitzWith.id ν) hw1
      have hw12 : wassersteinOneDist (μ.toProbabilityMeasure : Measure ℝ)
            (ν.toProbabilityMeasure : Measure ℝ) ≤ dist μ ν := by
        have hl := (WassersteinTwoProbability.lipschitzWith_toWassersteinOneProbability
          (0 : ℝ)).dist_le_mul μ ν
        simpa [WassersteinTwoProbability.dist_eq, WassersteinOneProbability.dist_eq,
          WassersteinTwoProbability.toWassersteinOneProbability_toProbabilityMeasure] using hl
      simpa [Real.norm_eq_abs, NNReal.coe_one, one_mul] using hkr.trans (by simpa using hw12)
    have hsin : |Real.sin (∫ z : ℝ, z ∂(μ.toProbabilityMeasure : Measure ℝ)) -
        Real.sin (∫ z : ℝ, z ∂(ν.toProbabilityMeasure : Measure ℝ))| ≤ dist μ ν := by
      have hs := Real.lipschitzWith_sin.dist_le_mul
        (∫ z : ℝ, z ∂(μ.toProbabilityMeasure : Measure ℝ))
        (∫ z : ℝ, z ∂(ν.toProbabilityMeasure : Measure ℝ))
      have hs' : |Real.sin (∫ z : ℝ, z ∂(μ.toProbabilityMeasure : Measure ℝ)) -
          Real.sin (∫ z : ℝ, z ∂(ν.toProbabilityMeasure : Measure ℝ))| ≤
          |∫ z : ℝ, z ∂(μ.toProbabilityMeasure : Measure ℝ) -
            ∫ z : ℝ, z ∂(ν.toProbabilityMeasure : Measure ℝ)| := by
        simpa [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul] using hs
      exact hs'.trans hmean
    change ⟪x - y, (-2 * x + Real.sin _) - (-2 * y + Real.sin _)⟫ ≤ _
    rw [show ⟪x - y, (-2 * x + Real.sin (∫ z : ℝ, z ∂(μ.toProbabilityMeasure : Measure ℝ))) -
          (-2 * y + Real.sin (∫ z : ℝ, z ∂(ν.toProbabilityMeasure : Measure ℝ)))⟫ =
        ((-2 * x + Real.sin (∫ z : ℝ, z ∂(μ.toProbabilityMeasure : Measure ℝ))) -
          (-2 * y + Real.sin (∫ z : ℝ, z ∂(ν.toProbabilityMeasure : Measure ℝ)))) * (x - y)
      from rfl]
    simp only [Real.norm_eq_abs, sq_abs]
    have hcs : (x - y) * (Real.sin (∫ z : ℝ, z ∂(μ.toProbabilityMeasure : Measure ℝ)) -
        Real.sin (∫ z : ℝ, z ∂(ν.toProbabilityMeasure : Measure ℝ))) ≤
        |x - y| * dist μ ν :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hsin (abs_nonneg _))
    nlinarith [sq_abs (x - y)]

/-- Concrete non-vacuous application of `mvFlow_existsUnique_stationary` on `ℝ`. -/
example : ∃! μ_star : WassersteinTwoProbability (0 : ℝ),
    (∀ t : ℝ, 0 ≤ t → mvFlow kuramotoModulatedDrift μ_star t = μ_star) ∧
      ∀ (μ₀ : WassersteinTwoProbability (0 : ℝ)) {t : ℝ}, 0 ≤ t →
        dist (mvFlow kuramotoModulatedDrift μ₀ t) μ_star ≤
          Real.exp (-(2 - 1) * t) * dist μ₀ μ_star :=
  mvFlow_existsUnique_stationary isDissipative_kuramotoModulatedDrift (fun _ _ _ _ ↦ rfl)

/-- Concrete non-vacuous exponential `W₂` contraction on `ℝ`. -/
example (μ₀ ν₀ : WassersteinTwoProbability (0 : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    dist (mvFlow kuramotoModulatedDrift μ₀ t) (mvFlow kuramotoModulatedDrift ν₀ t) ≤
      Real.exp (-t) * dist μ₀ ν₀ := by
  simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
    mvFlow_dissipative_dist_le isDissipative_kuramotoModulatedDrift μ₀ ν₀ ht

/-- Concrete deterministic Feller Markov semigroup on `ℝ`: `κ(t, x) = δ_{e^{-t} x}`. -/
noncomputable def expContractionSemigroup : MarkovSemigroup ℝ where
  kernel t x := diracProba (Real.exp (-(t : ℝ)) * x)
  kernel_zero x := by simp [diracProba]
  chapman_kolmogorov s t x := by
    change (Measure.dirac ∘ fun y : ℝ ↦ Real.exp (-(t : ℝ)) * y) ∘ₘ
        Measure.dirac (Real.exp (-(s : ℝ)) * x) =
      Measure.dirac (Real.exp (-((s + t : ℝ≥0) : ℝ)) * x)
    rw [Measure.dirac_bind (f := Measure.dirac ∘ fun y : ℝ ↦ Real.exp (-(t : ℝ)) * y)
      (Measure.measurable_dirac.comp (measurable_const_mul _))]
    dsimp only [Function.comp_apply]
    congr 1
    rw [NNReal.coe_add, neg_add, Real.exp_add]
    ring
  continuous_kernel :=
    continuous_diracProba.comp
      ((Real.continuous_exp.comp (NNReal.continuous_coe.comp continuous_fst).neg).mul
        continuous_snd)

/-- Weak convergence of `expContractionSemigroup` to `δ₀`. -/
example (μ₀ : ProbabilityMeasure ℝ) :
    Tendsto (fun t : ℝ≥0 ↦ expContractionSemigroup.evolve μ₀ t)
      atTop (𝓝 (diracProba (0 : ℝ))) ∧
      ∀ s : ℝ≥0, expContractionSemigroup.evolve (diracProba (0 : ℝ)) s = diracProba (0 : ℝ) := by
  have h := MarkovSemigroup.markovSemigroup_ergodic_weak expContractionSemigroup (diracProba 0)
    (fun x ↦ by
      have hlim : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ)) * x) atTop (𝓝 0) := by
        have ht : Tendsto (fun t : ℝ≥0 ↦ -(t : ℝ)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
        simpa using (Real.tendsto_exp_atBot.comp ht).mul_const x
      exact (continuous_diracProba.tendsto 0).comp hlim)
  exact ⟨h.1 μ₀, h.2⟩

/-- Concrete non-vacuous `O(1/√N)` propagation of chaos instance for `kuramotoModulatedDrift`
with zero forcing and `N ≥ 1` i.i.d. copies of `ξ₀ = 0`. -/
example {N : ℕ} (hN : 0 < N) :
    let P₀ : ProbabilityMeasure ℝ := diracProba 0
    let b := nonadditiveFeatureDrift (fun _ (y : ℝ) ↦ y) 1
      (fun _ _ y y' ↦ (LipschitzWith.id.norm_sub_le y y').trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by norm_num)))
      (fun _ x z ↦ -2 * x + Real.sin z) 2
      (fun _ x x' z z' ↦ by
        have hs : |Real.sin z - Real.sin z'| ≤ |z - z'| := by
          simpa [dist_eq_norm, Real.norm_eq_abs] using Real.lipschitzWith_sin.dist_le_mul z z'
        have hsub : (-2 * x + Real.sin z) - (-2 * x' + Real.sin z') =
            -2 * (x - x') + (Real.sin z - Real.sin z') := by ring
        rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, hsub]
        calc |-2 * (x - x') + (Real.sin z - Real.sin z')|
            ≤ |-2 * (x - x')| + |Real.sin z - Real.sin z'| := abs_add_le _ _
          _ = 2 * |x - x'| + |Real.sin z - Real.sin z'| := by rw [abs_mul]; norm_num
          _ ≤ 2 * |x - x'| + |z - z'| := add_le_add le_rfl hs
          _ ≤ 2 * (|x - x'| + |z - z'|) := by linarith [abs_nonneg (z - z')])
      (fun _ _ ↦ continuous_const)
    let P := piProbabilityMeasure P₀ N
    let Y₀ := solution P₀ b 0 continuous_const 0
    let X := particleSolution P b hN (fun _ ↦ 0) continuous_const 0
    ∀ t ∈ Icc (0 : ℝ) 1, ‖X t - iidParticleLift P₀ N (Y₀ t)‖ ≤
      2 * (1 : ℝ) * 0 * t * Real.exp (2 * b.lip * t) := by
  intro P₀ b P Y₀ X t ht
  have hY₀ : ∀ s, Y₀ s = 0 := by
    have huniq := mckeanVlasov_existsUnique P₀ b 0 continuous_const 0
    have h0 : Continuous (fun _ : ℝ ↦ (0 : L2Variable ℝ P₀ ℝ)) ∧
        ∀ s, (0 : L2Variable ℝ P₀ ℝ) =
          0 + (∫ r in (0 : ℝ)..s, b.lift P₀ r 0) + (0 : ℝ → L2Variable ℝ P₀ ℝ) s := by
      refine ⟨continuous_const, fun s ↦ ?_⟩
      have hb0 : ∀ r, b.lift P₀ r (0 : L2Variable ℝ P₀ ℝ) = 0 := fun r ↦ by
        ext1
        filter_upwards [b.lift_ae P₀ r (0 : L2Variable ℝ P₀ ℝ),
          Lp.coeFn_zero ℝ 2 (P₀ : Measure ℝ)] with ω hω hz
        rw [hω, hz]
        have hmean0 : ∫ y : ℝ, y ∂((law P₀ (0 : L2Variable ℝ P₀ ℝ)).toProbabilityMeasure :
            Measure ℝ) = 0 := by
          rw [law_toMeasure,
            integral_map (f := fun y : ℝ ↦ y) (Lp.aestronglyMeasurable _).aemeasurable
              continuous_id.aestronglyMeasurable]
          exact integral_congr_ae (Lp.coeFn_zero ℝ 2 (P₀ : Measure ℝ)) |>.trans (by simp)
        change -2 * (0 : ℝ) + Real.sin _ = 0
        rw [hmean0, Real.sin_zero]
        ring
      simp [hb0]
    have hsol := huniq.unique (⟨continuous_solution P₀ b 0 continuous_const 0,
      solution_eq P₀ b 0 continuous_const 0⟩) h0
    intro s; exact congrFun hsol s
  have hchaos := sznitman_propagation_of_chaos_rate (E := ℝ) (K := ℝ)
    id 1 LipschitzWith.id (fun _ x z ↦ -2 * x + Real.sin z) 2
    (fun _ x x' z z' ↦ by
      have hs : |Real.sin z - Real.sin z'| ≤ |z - z'| := by
        simpa [dist_eq_norm, Real.norm_eq_abs] using Real.lipschitzWith_sin.dist_le_mul z z'
      have hsub : (-2 * x + Real.sin z) - (-2 * x' + Real.sin z') =
          -2 * (x - x') + (Real.sin z - Real.sin z') := by ring
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, hsub]
      calc |-2 * (x - x') + (Real.sin z - Real.sin z')|
          ≤ |-2 * (x - x')| + |Real.sin z - Real.sin z'| := abs_add_le _ _
        _ = 2 * |x - x'| + |Real.sin z - Real.sin z'| := by rw [abs_mul]; norm_num
        _ ≤ 2 * |x - x'| + |z - z'| := add_le_add le_rfl hs
        _ ≤ 2 * (|x - x'| + |z - z'|) := by linarith [abs_nonneg (z - z')])
    (fun _ _ ↦ continuous_const) P₀ 0 continuous_const 0 hN (T := 1) (M := 0) (by norm_num)
    (fun s _ ↦ by
      have hs := hY₀ s
      change ‖Y₀ s‖ ≤ 0
      rw [hs, norm_zero]) t ht
  simpa [X, Y₀, P, b, map_zero] using hchaos.1

end ConcreteModels

#print axioms OptimizationDynamics.McKeanVlasovFlow.mckeanVlasov_existsUnique
#print axioms OptimizationDynamics.McKeanVlasovFlow.brownian_mckeanVlasov_existsUnique
#print axioms OptimizationDynamics.McKeanVlasovFlow.picard_volterra_existsUnique
#print axioms OptimizationDynamics.McKeanVlasovFlow.mckeanVlasov_picard_contraction
#print axioms OptimizationDynamics.McKeanVlasovFlow.mvFlow_dist_le
#print axioms OptimizationDynamics.McKeanVlasovFlow.brownianMvFlow_dist_le
#print axioms OptimizationDynamics.McKeanVlasovFlow.mvFlow_dissipative_dist_le
#print axioms OptimizationDynamics.McKeanVlasovFlow.mvFlow_existsUnique_stationary
#print axioms OptimizationDynamics.McKeanVlasovFlow.MarkovSemigroup.markovSemigroup_ergodic_weak
#print axioms OptimizationDynamics.McKeanVlasovFlow.mckeanVlasov_lions_chain_rule
#print axioms OptimizationDynamics.McKeanVlasovFlow.mckeanVlasov_vlasov_continuity_pde
#print axioms OptimizationDynamics.McKeanVlasovFlow.nonlinearInteraction_mckeanVlasov_existsUnique
#print axioms OptimizationDynamics.McKeanVlasovFlow.particleSystem_existsUnique
#print axioms OptimizationDynamics.McKeanVlasovFlow.sznitman_propagation_of_chaos_rate
