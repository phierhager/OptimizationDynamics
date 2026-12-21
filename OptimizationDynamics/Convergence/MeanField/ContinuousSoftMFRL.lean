/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.ContinuousStateMFGEquilibrium
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy

/-!
# Continuous Compact Polish Soft-Bellman MFRL (`20.15`)

Establishes unconditional soft-Bellman equilibrium existence and vanishing-temperature convergence
on arbitrary nonempty compact Polish state-action spaces `(X, A)` with jointly continuous
population-dependent costs and transitions (`ContinuousStateMFG X A`) and any reference action
probability measure `ρ : ProbabilityMeasure A`:

1. **`exists_continuous_soft_bellman_mfg`**: Unconditional existence (without any contraction
   condition) of a continuous soft-Bellman equilibrium `(μ*, ν*, V*)` at any temperature `τ > 0`
   via fixed points on `ProbabilityMeasure X` with continuous Gibbs-Boltzmann Radon–Nikodym kernels.
2. **`vanishing_continuous_soft_bellman_converges`**: When `ρ` has full topological support
   (`IsOpenPosMeasure`), any sequence `(μ_n, ν_n, V_n)` of `τ_n`-soft-Bellman equilibria with
   `τ_n → 0⁺` admits a weakly convergent subsequence converging to an exact unregularized
   `IsContinuousMFGEquilibrium G μ* ν*`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology Set
open scoped BoundedContinuousFunction ENNReal NNReal

namespace OptimizationDynamics.GeneralMFRL

section ContinuousSoftBellman

open OptimizationDynamics.ContinuousMFG

variable {X A : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] [TopologicalSpace A] [CompactSpace A] [PolishSpace A]
  [Nonempty A] [MeasurableSpace A] [BorelSpace A]

/-- Soft partition function `Z(x) = ∫ a, exp(-Q(x, a) / τ) dρ(a)` in cost convention. -/
noncomputable def softZ (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (ρ : ProbabilityMeasure A) (τ : ℝ) (v : C(X, ℝ)) (x : X) : ℝ :=
  ∫ a, Real.exp (-(bellmanQ G μ v x a) / τ) ∂(ρ : Measure A)

private lemma continuous_bellmanQ_action (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (v : C(X, ℝ)) (x : X) :
    Continuous fun a : A ↦ bellmanQ G μ v x a :=
  (bellmanQ_continuous G).comp
    ((((continuous_const (y := x)).prodMk continuous_const).prodMk continuous_const).prodMk
      continuous_id)

private lemma bellmanQ_bounded (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (v : C(X, ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x a, |bellmanQ G μ v x a| ≤ M := by
  have hcont : Continuous fun p : X × A ↦ bellmanQ G μ v p.1 p.2 :=
    (bellmanQ_continuous G).comp
      (((continuous_fst.prodMk continuous_const).prodMk continuous_const).prodMk continuous_snd)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x a ↦ ?_⟩
  have h1 := hM (x, a) (mem_univ _)
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (le_max_left _ _)

@[folklore, nolint taxonomy]
lemma softZ_bounds (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (ρ : ProbabilityMeasure A) {τ : ℝ} (hτ : 0 < τ) (v : C(X, ℝ)) :
    ∃ m M : ℝ, 0 < m ∧ ∀ x, m ≤ softZ G μ ρ τ v x ∧ softZ G μ ρ τ v x ≤ M := by
  obtain ⟨B, _, hbd⟩ := bellmanQ_bounded G μ v
  refine ⟨Real.exp (-B / τ), Real.exp (B / τ), Real.exp_pos _, fun x ↦ ?_⟩
  have hcont_a : Continuous fun a : A ↦ Real.exp (-(bellmanQ G μ v x a) / τ) :=
    Real.continuous_exp.comp ((Continuous.neg (continuous_bellmanQ_action G μ v x)).div_const τ)
  have hint : Integrable (fun a ↦ Real.exp (-(bellmanQ G μ v x a) / τ)) (ρ : Measure A) :=
    hcont_a.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlo : ∀ a, Real.exp (-B / τ) ≤ Real.exp (-(bellmanQ G μ v x a) / τ) := fun a ↦ by
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hτ.le)
    linarith [(abs_le.mp (hbd x a)).2]
  have hhi : ∀ a, Real.exp (-(bellmanQ G μ v x a) / τ) ≤ Real.exp (B / τ) := fun a ↦ by
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hτ.le)
    linarith [(abs_le.mp (hbd x a)).1]
  refine ⟨?_, ?_⟩
  · calc Real.exp (-B / τ) = ∫ _a : A, Real.exp (-B / τ) ∂(ρ : Measure A) := by simp
      _ ≤ softZ G μ ρ τ v x := integral_mono (integrable_const _) hint hlo
  · calc softZ G μ ρ τ v x ≤ ∫ _a : A, Real.exp (B / τ) ∂(ρ : Measure A) :=
          integral_mono hint (integrable_const _) hhi
      _ = Real.exp (B / τ) := by simp

@[folklore, nolint taxonomy]
lemma continuous_softZ_param (G : ContinuousStateMFG X A) (ρ : ProbabilityMeasure A)
    {τ : ℝ} :
    Continuous fun p : (ProbabilityMeasure X × X) × C(X, ℝ) ↦ softZ G p.1.1 ρ τ p.2 p.1.2 := by
  let F : (ProbabilityMeasure X × X) × C(X, ℝ) → A → ℝ :=
    fun p a ↦ Real.exp (-(bellmanQ G p.1.1 p.2 p.1.2 a) / τ)
  have h1 : Continuous fun q : ((ProbabilityMeasure X × X) × C(X, ℝ)) × A ↦ q.1.1.2 :=
    continuous_snd.comp (continuous_fst.comp continuous_fst)
  have h2 : Continuous fun q : ((ProbabilityMeasure X × X) × C(X, ℝ)) × A ↦ q.1.1.1 :=
    continuous_fst.comp (continuous_fst.comp continuous_fst)
  have h3 : Continuous fun q : ((ProbabilityMeasure X × X) × C(X, ℝ)) × A ↦ q.1.2 :=
    continuous_snd.comp continuous_fst
  have hF : Continuous (Function.uncurry F) :=
    Real.continuous_exp.comp
      (((bellmanQ_continuous G).comp
        (((h1.prodMk h2).prodMk h3).prodMk continuous_snd)).neg.div_const
        τ)
  exact (continuous_integral_param hF).comp (continuous_id.prodMk continuous_const)

/-- Soft-Bellman operator on `C(X, ℝ)`:
`(softBellmanOp G μ ρ τ v) x = -τ * log (∫ a, exp(-bellmanQ G μ v x a / τ) dρ(a))`. -/
noncomputable def softBellmanOp (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (ρ : ProbabilityMeasure A) {τ : ℝ} (hτ : 0 < τ) (v : C(X, ℝ)) : C(X, ℝ) where
  toFun x := -τ * Real.log (softZ G μ ρ τ v x)
  continuous_toFun := by
    have hZcont : Continuous fun x ↦ softZ G μ ρ τ v x :=
      (continuous_softZ_param G ρ).comp
        ((continuous_const.prodMk continuous_id).prodMk continuous_const)
    obtain ⟨m, _, hm, hbd⟩ := softZ_bounds G μ ρ hτ v
    exact continuous_const.mul (Continuous.log hZcont fun x ↦ (hm.trans_le (hbd x).1).ne')

private lemma softBellmanOp_le_of_pointwise (G : ContinuousStateMFG X A)
    (μ₁ μ₂ : ProbabilityMeasure X) (ρ : ProbabilityMeasure A) {τ : ℝ} (hτ : 0 < τ)
    (u v : C(X, ℝ)) {C : ℝ} (hC : 0 ≤ C)
    (hdiff : ∀ x a, |bellmanQ G μ₁ u x a - bellmanQ G μ₂ v x a| ≤ C) :
    dist (softBellmanOp G μ₁ ρ hτ u) (softBellmanOp G μ₂ ρ hτ v) ≤ C := by
  rw [ContinuousMap.dist_le hC]
  intro x
  rw [Real.dist_eq, abs_le]
  have hpoint (μp μq : ProbabilityMeasure X) (p q : C(X, ℝ))
      (hpq : ∀ x a, bellmanQ G μp p x a - bellmanQ G μq q x a ≤ C) :
      softBellmanOp G μp ρ hτ p x - softBellmanOp G μq ρ hτ q x ≤ C := by
    have hq_cont : Continuous fun a : A ↦ Real.exp (-(bellmanQ G μq q x a) / τ) :=
      Real.continuous_exp.comp
        ((Continuous.neg (continuous_bellmanQ_action G μq q x)).div_const τ)
    have hp_cont : Continuous fun a : A ↦ Real.exp (-(bellmanQ G μp p x a) / τ) :=
      Real.continuous_exp.comp
        ((Continuous.neg (continuous_bellmanQ_action G μp p x)).div_const τ)
    have hq_int : Integrable (fun a ↦ Real.exp (-(bellmanQ G μq q x a) / τ)) (ρ : Measure A) :=
      hq_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hp_int : Integrable (fun a ↦ Real.exp (-(bellmanQ G μp p x a) / τ)) (ρ : Measure A) :=
      hp_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let r : ℝ := C / τ
    have hle_a (a : A) :
        Real.exp (-(bellmanQ G μq q x a) / τ) ≤
          Real.exp r * Real.exp (-(bellmanQ G μp p x a) / τ) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hdiv := div_le_div_of_nonneg_right (hpq x a) hτ.le
      rw [sub_div] at hdiv
      rw [neg_div, neg_div]
      change -(bellmanQ G μq q x a / τ) ≤ C / τ + -(bellmanQ G μp p x a / τ)
      linarith
    have hZ_le : softZ G μq ρ τ q x ≤ Real.exp r * softZ G μp ρ τ p x := by
      calc softZ G μq ρ τ q x
          ≤ ∫ a, Real.exp r * Real.exp (-(bellmanQ G μp p x a) / τ) ∂(ρ : Measure A) :=
            integral_mono hq_int (hp_int.const_mul _) hle_a
        _ = Real.exp r * softZ G μp ρ τ p x := integral_const_mul _ _
    obtain ⟨mp, _, hmp, hbdp⟩ := softZ_bounds G μp ρ hτ p
    obtain ⟨mq, _, hmq, hbdq⟩ := softZ_bounds G μq ρ hτ q
    have hlog := Real.log_le_log (hmq.trans_le (hbdq x).1) hZ_le
    rw [Real.log_mul (Real.exp_pos _).ne' (hmp.trans_le (hbdp x).1).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hτ.le
    have hτne : τ ≠ 0 := hτ.ne'
    have heq : τ * (r + Real.log (softZ G μp ρ τ p x)) =
        C + τ * Real.log (softZ G μp ρ τ p x) := by dsimp only [r]; field_simp
    simp only [softBellmanOp, ContinuousMap.coe_mk]
    linarith
  have h1 := hpoint μ₁ μ₂ u v fun x a ↦ (abs_le.mp (hdiff x a)).2
  have h2 := hpoint μ₂ μ₁ v u fun x a ↦ by
    have := (abs_le.mp (hdiff x a)).1; linarith
  exact ⟨by linarith, h1⟩

private lemma softBellmanOp_dist_le (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (ρ : ProbabilityMeasure A) {τ : ℝ} (hτ : 0 < τ) (u v : C(X, ℝ)) :
    dist (softBellmanOp G μ ρ hτ u) (softBellmanOp G μ ρ hτ v) ≤ G.discount * dist u v := by
  refine softBellmanOp_le_of_pointwise G μ μ ρ hτ u v (mul_nonneg G.discount_nonneg dist_nonneg)
    fun x a ↦ ?_
  calc |bellmanQ G μ u x a - bellmanQ G μ v x a|
      = |G.discount * (∫ x', u x' ∂(G.transition x a μ : Measure X) -
          ∫ x', v x' ∂(G.transition x a μ : Measure X))| := by
        simp only [bellmanQ]; congr 1; ring
    _ = G.discount * |∫ x', u x' ∂(G.transition x a μ : Measure X) -
          ∫ x', v x' ∂(G.transition x a μ : Measure X)| := by
        rw [abs_mul, abs_of_nonneg G.discount_nonneg]
    _ ≤ G.discount * dist u v :=
        mul_le_mul_of_nonneg_left (abs_integral_sub_le_dist _ u v) G.discount_nonneg

@[folklore, nolint taxonomy]
lemma softBellmanOp_contracting (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (ρ : ProbabilityMeasure A) {τ : ℝ} (hτ : 0 < τ) :
    ContractingWith (Real.toNNReal G.discount) (softBellmanOp G μ ρ hτ) := by
  refine ⟨by rw [Real.toNNReal_lt_one]; exact G.discount_lt_one, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.coe_toNNReal G.discount G.discount_nonneg]
  exact softBellmanOp_dist_le G μ ρ hτ u v

/-- Unique continuous soft-Bellman value function `V*(μ, τ) ∈ C(X, ℝ)` solving
`softBellmanOp G μ ρ τ V* = V*`. -/
noncomputable def softRepresentativeValue (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (ρ : ProbabilityMeasure A) {τ : ℝ} (hτ : 0 < τ) : C(X, ℝ) :=
  (softBellmanOp_contracting G μ ρ hτ).fixedPoint (softBellmanOp G μ ρ hτ)

private lemma softRepresentativeValue_eq (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (ρ : ProbabilityMeasure A) {τ : ℝ} (hτ : 0 < τ) :
    softBellmanOp G μ ρ hτ (softRepresentativeValue G μ ρ hτ) =
      softRepresentativeValue G μ ρ hτ :=
  (softBellmanOp_contracting G μ ρ hτ).fixedPoint_isFixedPt

private lemma continuous_softRepresentativeValue (G : ContinuousStateMFG X A)
    (ρ : ProbabilityMeasure A) {τ : ℝ} (hτ : 0 < τ) :
    Continuous fun μ : ProbabilityMeasure X ↦ softRepresentativeValue G μ ρ hτ := by
  rw [continuous_iff_continuousAt]
  intro μ₀
  have h1g : 0 < 1 - G.discount := sub_pos.mpr G.discount_lt_one
  have hV_cont : Continuous fun p : ProbabilityMeasure X × X ↦
      softBellmanOp G p.1 ρ hτ (softRepresentativeValue G μ₀ ρ hτ) p.2 := by
    have hZ : Continuous fun p : ProbabilityMeasure X × X ↦
        softZ G p.1 ρ τ (softRepresentativeValue G μ₀ ρ hτ) p.2 :=
      (continuous_softZ_param G ρ).comp
        ((continuous_id (X := ProbabilityMeasure X × X)).prodMk continuous_const)
    have hpos : ∀ p : ProbabilityMeasure X × X,
        softZ G p.1 ρ τ (softRepresentativeValue G μ₀ ρ hτ) p.2 ≠ 0 := fun p ↦ by
      obtain ⟨m, _, hm, hbd⟩ := softZ_bounds G p.1 ρ hτ (softRepresentativeValue G μ₀ ρ hτ)
      exact (hm.trans_le (hbd p.2).1).ne'
    exact continuous_const.mul (Continuous.log hZ hpos)
  have hsup : Continuous fun μ : ProbabilityMeasure X ↦
      softBellmanOp G μ ρ hτ (softRepresentativeValue G μ₀ ρ hτ) :=
    continuous_eval_sup_of_compact hV_cont
  have hkey : ∀ μ : ProbabilityMeasure X,
      dist (softRepresentativeValue G μ ρ hτ) (softRepresentativeValue G μ₀ ρ hτ) ≤
        (1 - G.discount)⁻¹ *
          dist (softBellmanOp G μ ρ hτ (softRepresentativeValue G μ₀ ρ hτ))
            (softBellmanOp G μ₀ ρ hτ (softRepresentativeValue G μ₀ ρ hτ)) := by
    intro μ
    have hle : (1 - G.discount) *
        dist (softRepresentativeValue G μ ρ hτ) (softRepresentativeValue G μ₀ ρ hτ) ≤
        dist (softBellmanOp G μ ρ hτ (softRepresentativeValue G μ₀ ρ hτ))
          (softBellmanOp G μ₀ ρ hτ (softRepresentativeValue G μ₀ ρ hτ)) := by
      have htri := dist_triangle
        (softRepresentativeValue G μ ρ hτ)
        (softBellmanOp G μ ρ hτ (softRepresentativeValue G μ₀ ρ hτ))
        (softRepresentativeValue G μ₀ ρ hτ)
      have hc := softBellmanOp_dist_le G μ ρ hτ
        (softRepresentativeValue G μ ρ hτ) (softRepresentativeValue G μ₀ ρ hτ)
      rw [softRepresentativeValue_eq G μ ρ hτ] at hc
      have hrew :
          dist (softBellmanOp G μ ρ hτ (softRepresentativeValue G μ₀ ρ hτ))
            (softRepresentativeValue G μ₀ ρ hτ) =
          dist (softBellmanOp G μ ρ hτ (softRepresentativeValue G μ₀ ρ hτ))
            (softBellmanOp G μ₀ ρ hτ (softRepresentativeValue G μ₀ ρ hτ)) := by
        rw [softRepresentativeValue_eq G μ₀ ρ hτ]
      linarith
    rw [le_inv_mul_iff₀ h1g]
    exact hle
  have htend : Tendsto (fun μ : ProbabilityMeasure X ↦ (1 - G.discount)⁻¹ *
      dist (softBellmanOp G μ ρ hτ (softRepresentativeValue G μ₀ ρ hτ))
        (softBellmanOp G μ₀ ρ hτ (softRepresentativeValue G μ₀ ρ hτ))) (𝓝 μ₀) (𝓝 0) := by
    have hc : Tendsto (fun _ : ProbabilityMeasure X ↦
        softBellmanOp G μ₀ ρ hτ (softRepresentativeValue G μ₀ ρ hτ)) (𝓝 μ₀)
        (𝓝 (softBellmanOp G μ₀ ρ hτ (softRepresentativeValue G μ₀ ρ hτ))) := tendsto_const_nhds
    have h1 : Tendsto (fun μ : ProbabilityMeasure X ↦
        dist (softBellmanOp G μ ρ hτ (softRepresentativeValue G μ₀ ρ hτ))
          (softBellmanOp G μ₀ ρ hτ (softRepresentativeValue G μ₀ ρ hτ))) (𝓝 μ₀) (𝓝 0) := by
      simpa using (hsup.tendsto μ₀).dist hc
    simpa using h1.const_mul (1 - G.discount)⁻¹
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) hkey htend)

/-- Gibbs-Boltzmann Radon–Nikodym density `dκ_G(x)/dρ(a)` in cost convention. -/
noncomputable def gibbsDensity (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (ρ : ProbabilityMeasure A) (τ : ℝ) (v : C(X, ℝ)) (x : X) (a : A) : ℝ :=
  Real.exp (-(bellmanQ G μ v x a) / τ) / softZ G μ ρ τ v x

private lemma gibbsDensity_pos (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (ρ : ProbabilityMeasure A) {τ : ℝ} (hτ : 0 < τ) (v : C(X, ℝ)) (x : X) (a : A) :
    0 < gibbsDensity G μ ρ τ v x a := by
  obtain ⟨m, _, hm, hbd⟩ := softZ_bounds G μ ρ hτ v
  exact div_pos (Real.exp_pos _) (hm.trans_le (hbd x).1)

private lemma gibbsDensity_integral (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (ρ : ProbabilityMeasure A) {τ : ℝ} (hτ : 0 < τ) (v : C(X, ℝ)) (x : X) :
    ∫ a, gibbsDensity G μ ρ τ v x a ∂(ρ : Measure A) = 1 := by
  obtain ⟨m, _, hm, hbd⟩ := softZ_bounds G μ ρ hτ v
  have hZpos : 0 < softZ G μ ρ τ v x := hm.trans_le (hbd x).1
  simp only [gibbsDensity, div_eq_mul_inv, integral_mul_const]
  exact mul_inv_cancel₀ hZpos.ne'

/-- Gibbs-Boltzmann stationary action kernel `κ_G(x) ∈ ProbabilityMeasure A` with density
`gibbsDensity` w.r.t. `ρ`. -/
noncomputable def gibbsActionMeasure (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (ρ : ProbabilityMeasure A) {τ : ℝ} (hτ : 0 < τ) (v : C(X, ℝ)) (x : X) :
    ProbabilityMeasure A :=
  ⟨(ρ : Measure A).withDensity (fun a ↦ ENNReal.ofReal (gibbsDensity G μ ρ τ v x a)), by
    constructor
    have hcont : Continuous fun a : A ↦ gibbsDensity G μ ρ τ v x a :=
      Continuous.div_const
        (Real.continuous_exp.comp
          ((Continuous.neg (continuous_bellmanQ_action G μ v x)).div_const τ)) _
    have hint : Integrable (fun a ↦ gibbsDensity G μ ρ τ v x a) (ρ : Measure A) :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun a ↦ (gibbsDensity_pos G μ ρ hτ v x a).le)]
    rw [gibbsDensity_integral G μ ρ hτ v x, ENNReal.ofReal_one]⟩

private lemma gibbsActionMeasure_integral (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (ρ : ProbabilityMeasure A) {τ : ℝ} (hτ : 0 < τ) (v : C(X, ℝ)) (x : X)
    {g : A → ℝ} (hg : Measurable g) (hg_bdd : ∃ C, ∀ a, |g a| ≤ C) :
    ∫ a, g a ∂(gibbsActionMeasure G μ ρ hτ v x : Measure A) =
      ∫ a, gibbsDensity G μ ρ τ v x a * g a ∂(ρ : Measure A) := by
  obtain ⟨C, hC⟩ := hg_bdd
  have hw_cont : Continuous fun a : A ↦ gibbsDensity G μ ρ τ v x a :=
    Continuous.div_const
      (Real.continuous_exp.comp
        ((Continuous.neg (continuous_bellmanQ_action G μ v x)).div_const τ)) _
  obtain ⟨W, hW⟩ := isCompact_univ.exists_bound_of_continuousOn hw_cont.continuousOn
  have hw_bdd : ∀ a, |gibbsDensity G μ ρ τ v x a| ≤ max W 0 := fun a ↦ by
    have h1 := hW a (mem_univ _)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  have hnonneg_eq : ∀ {f : A → ℝ}, Measurable f → (∀ a, 0 ≤ f a) → (∃ K, ∀ a, |f a| ≤ K) →
      ∫ a, f a ∂(gibbsActionMeasure G μ ρ hτ v x : Measure A) =
        ∫ a, gibbsDensity G μ ρ τ v x a * f a ∂(ρ : Measure A) := by
    intro f hf hf_nn ⟨K, hK⟩
    have hf_int : Integrable f (gibbsActionMeasure G μ ρ hτ v x : Measure A) :=
      Integrable.of_bound hf.aestronglyMeasurable K (ae_of_all _ fun a ↦ by
        rw [Real.norm_eq_abs]; exact hK a)
    have hwf_int : Integrable (fun a ↦ gibbsDensity G μ ρ τ v x a * f a) (ρ : Measure A) :=
      Integrable.of_bound (hw_cont.measurable.mul hf).aestronglyMeasurable (max W 0 * max K 0)
        (ae_of_all _ fun a ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hw_bdd a) ((hK a).trans (le_max_left _ _)) (abs_nonneg _)
            (le_max_right _ _))
    rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf_nn)
      (integral_nonneg fun a ↦ mul_nonneg (gibbsDensity_pos G μ ρ hτ v x a).le (hf_nn a))]
    rw [ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn)]
    rw [ofReal_integral_eq_lintegral_ofReal hwf_int
      (ae_of_all _ fun a ↦ mul_nonneg (gibbsDensity_pos G μ ρ hτ v x a).le (hf_nn a))]
    change ∫⁻ a, ENNReal.ofReal (f a) ∂((ρ : Measure A).withDensity fun a ↦
        ENNReal.ofReal (gibbsDensity G μ ρ τ v x a)) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hw_cont.measurable.ennreal_ofReal
      hf.ennreal_ofReal]
    refine lintegral_congr fun a ↦ ?_
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (gibbsDensity_pos G μ ρ hτ v x a).le, mul_comm]
  let gp : A → ℝ := fun a ↦ max (g a) 0
  let gm : A → ℝ := fun a ↦ max (-g a) 0
  have hgp_m : Measurable gp := hg.max measurable_const
  have hgm_m : Measurable gm := hg.neg.max measurable_const
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  have hgp_bdd : ∀ a, |gp a| ≤ max C 0 := fun a ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans ((hC a).trans (le_max_left _ _))) hC0
  have hgm_bdd : ∀ a, |gm a| ≤ max C 0 := fun a ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (by rw [abs_neg]; exact (hC a).trans (le_max_left _ _))) hC0
  have hgp_eq := hnonneg_eq hgp_m (fun a ↦ le_max_right _ _) ⟨max C 0, hgp_bdd⟩
  have hgm_eq := hnonneg_eq hgm_m (fun a ↦ le_max_right _ _) ⟨max C 0, hgm_bdd⟩
  have hgp_i : Integrable gp (gibbsActionMeasure G μ ρ hτ v x : Measure A) :=
    Integrable.of_bound hgp_m.aestronglyMeasurable (max C 0) (ae_of_all _ fun a ↦ by
      rw [Real.norm_eq_abs]; exact hgp_bdd a)
  have hgm_i : Integrable gm (gibbsActionMeasure G μ ρ hτ v x : Measure A) :=
    Integrable.of_bound hgm_m.aestronglyMeasurable (max C 0) (ae_of_all _ fun a ↦ by
      rw [Real.norm_eq_abs]; exact hgm_bdd a)
  have hwgp_i : Integrable (fun a ↦ gibbsDensity G μ ρ τ v x a * gp a) (ρ : Measure A) :=
    Integrable.of_bound (hw_cont.measurable.mul hgp_m).aestronglyMeasurable (max W 0 * max C 0)
      (ae_of_all _ fun a ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hw_bdd a) (hgp_bdd a) (abs_nonneg _) (le_max_right _ _))
  have hwgm_i : Integrable (fun a ↦ gibbsDensity G μ ρ τ v x a * gm a) (ρ : Measure A) :=
    Integrable.of_bound (hw_cont.measurable.mul hgm_m).aestronglyMeasurable (max W 0 * max C 0)
      (ae_of_all _ fun a ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hw_bdd a) (hgm_bdd a) (abs_nonneg _) (le_max_right _ _))
  have hg_split : (fun a ↦ g a) = fun a ↦ gp a - gm a := by
    ext a
    simp only [gp, gm]
    rcases le_total 0 (g a) with h | h <;> simp [h]
  have hwg_split : (fun a ↦ gibbsDensity G μ ρ τ v x a * g a) =
      fun a ↦ gibbsDensity G μ ρ τ v x a * gp a - gibbsDensity G μ ρ τ v x a * gm a := by
    ext a
    simp only [gp, gm]
    rcases le_total 0 (g a) with h | h <;> simp [h]
  calc ∫ a, g a ∂(gibbsActionMeasure G μ ρ hτ v x : Measure A)
      = ∫ a, (gp a - gm a) ∂(gibbsActionMeasure G μ ρ hτ v x : Measure A) := by rw [hg_split]
    _ = ∫ a, gp a ∂(gibbsActionMeasure G μ ρ hτ v x : Measure A) -
          ∫ a, gm a ∂(gibbsActionMeasure G μ ρ hτ v x : Measure A) := integral_sub hgp_i hgm_i
    _ = ∫ a, gibbsDensity G μ ρ τ v x a * gp a ∂(ρ : Measure A) -
          ∫ a, gibbsDensity G μ ρ τ v x a * gm a ∂(ρ : Measure A) := by rw [hgp_eq, hgm_eq]
    _ = ∫ a, (gibbsDensity G μ ρ τ v x a * gp a - gibbsDensity G μ ρ τ v x a * gm a)
          ∂(ρ : Measure A) := (integral_sub hwgp_i hwgm_i).symm
    _ = ∫ a, gibbsDensity G μ ρ τ v x a * g a ∂(ρ : Measure A) := by rw [← hwg_split]

private lemma continuous_gibbsActionMeasure (G : ContinuousStateMFG X A) (ρ : ProbabilityMeasure A)
    {τ : ℝ} (hτ : 0 < τ) :
    Continuous fun p : ProbabilityMeasure X × X ↦
      gibbsActionMeasure G p.1 ρ hτ (softRepresentativeValue G p.1 ρ hτ) p.2 := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral]
  intro φ
  have heq : (fun p : ProbabilityMeasure X × X ↦
      ∫ a, φ a ∂(gibbsActionMeasure G p.1 ρ hτ (softRepresentativeValue G p.1 ρ hτ) p.2 :
        Measure A)) =
      fun p : ProbabilityMeasure X × X ↦
        ∫ a, gibbsDensity G p.1 ρ τ (softRepresentativeValue G p.1 ρ hτ) p.2 a * φ a
          ∂(ρ : Measure A) := by
    ext p
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn φ.continuous.continuousOn
    exact gibbsActionMeasure_integral G p.1 ρ hτ (softRepresentativeValue G p.1 ρ hτ) p.2
      φ.continuous.measurable ⟨C, fun a ↦ by simpa [Real.norm_eq_abs] using hC a (mem_univ _)⟩
  rw [heq]
  have hV := continuous_softRepresentativeValue G ρ hτ
  have h_x : Continuous fun q : (ProbabilityMeasure X × X) × A ↦ q.1.2 :=
    continuous_snd.comp continuous_fst
  have h_mu : Continuous fun q : (ProbabilityMeasure X × X) × A ↦ q.1.1 :=
    continuous_fst.comp continuous_fst
  have h_val : Continuous fun q : (ProbabilityMeasure X × X) × A ↦
      softRepresentativeValue G q.1.1 ρ hτ := hV.comp h_mu
  have hQ_joint : Continuous fun q : (ProbabilityMeasure X × X) × A ↦
      bellmanQ G q.1.1 (softRepresentativeValue G q.1.1 ρ hτ) q.1.2 q.2 :=
    (bellmanQ_continuous G).comp (((h_x.prodMk h_mu).prodMk h_val).prodMk continuous_snd)
  have hZ_joint : Continuous fun p : ProbabilityMeasure X × X ↦
      softZ G p.1 ρ τ (softRepresentativeValue G p.1 ρ hτ) p.2 :=
    (continuous_softZ_param G ρ).comp
      ((continuous_id (X := ProbabilityMeasure X × X)).prodMk (hV.comp continuous_fst))
  have hZ_ne : ∀ q : (ProbabilityMeasure X × X) × A,
      softZ G q.1.1 ρ τ (softRepresentativeValue G q.1.1 ρ hτ) q.1.2 ≠ 0 := fun q ↦ by
    obtain ⟨m, _, hm, hbd⟩ := softZ_bounds G q.1.1 ρ hτ (softRepresentativeValue G q.1.1 ρ hτ)
    exact (hm.trans_le (hbd q.1.2).1).ne'
  let F : (ProbabilityMeasure X × X) → A → ℝ := fun p a ↦
    gibbsDensity G p.1 ρ τ (softRepresentativeValue G p.1 ρ hτ) p.2 a * φ a
  have hF : Continuous (Function.uncurry F) := by
    refine Continuous.mul ?_ (φ.continuous.comp continuous_snd)
    exact (Real.continuous_exp.comp (hQ_joint.neg.div_const τ)).div
      (hZ_joint.comp continuous_fst) hZ_ne
  exact (continuous_integral_param hF).comp (continuous_id.prodMk continuous_const)

section KernelHelpers

omit [CompactSpace X] [PolishSpace X] [Nonempty X] [CompactSpace A] [PolishSpace A]
  [Nonempty A] in
/-- Lift an action kernel `κ : X → ProbabilityMeasure A` to state-action pairs `(x, a)`. -/
def liftActionKernel (κ : X → ProbabilityMeasure A) (x : X) : ProbabilityMeasure (X × A) :=
  probMap (κ x) (fun a ↦ (x, a)) (continuous_const.prodMk continuous_id).measurable

omit [PolishSpace X] [Nonempty X] [Nonempty A] in
@[folklore, nolint taxonomy]
lemma continuous_liftActionKernel (κ : X → ProbabilityMeasure A) (hκ : Continuous κ) :
    Continuous (liftActionKernel κ) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral]
  intro φ
  have heq : (fun x ↦ ∫ q, φ q ∂(liftActionKernel κ x : Measure (X × A))) =
      fun x ↦ ∫ a, φ (x, a) ∂(κ x : Measure A) := by
    ext x
    exact integral_map (continuous_const.prodMk continuous_id).measurable.aemeasurable
      φ.continuous.aestronglyMeasurable
  rw [heq]
  have hF : Continuous (Function.uncurry fun x (a : A) ↦ φ (x, a)) :=
    φ.continuous.comp (continuous_fst.prodMk continuous_snd)
  exact (continuous_integral_param hF).comp (continuous_id.prodMk hκ)

/-- One-step state-action transition kernel induced by `G.transition` and policy `κ`. -/
def stepTransitionKernel (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (κ : X → ProbabilityMeasure A) (hκ : Continuous κ) (p : X × A) :
    ProbabilityMeasure (X × A) :=
  ⟨(G.transition p.1 p.2 μ : Measure X).bind fun x' ↦ (liftActionKernel κ x' : Measure (X × A)),
    isProbabilityMeasure_bind (G.transition p.1 p.2 μ : Measure X)
      (fun x' ↦ (liftActionKernel κ x' : Measure (X × A)))
      (measurable_toMeasure_of_continuous (continuous_liftActionKernel κ hκ))
      fun x' ↦ (liftActionKernel κ x').property⟩

@[folklore, nolint taxonomy]
lemma continuous_stepTransitionKernel (G : ContinuousStateMFG X A)
    (μ : ProbabilityMeasure X) (κ : X → ProbabilityMeasure A) (hκ : Continuous κ) :
    Continuous (stepTransitionKernel G μ κ hκ) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral]
  intro φ
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn φ.continuous.continuousOn
  have hlift_m : Measurable fun x' ↦ (liftActionKernel κ x' : Measure (X × A)) :=
    measurable_toMeasure_of_continuous (continuous_liftActionKernel κ hκ)
  have hlift_p : ∀ x', IsProbabilityMeasure (liftActionKernel κ x' : Measure (X × A)) :=
    fun x' ↦ (liftActionKernel κ x').property
  have heq : (fun p : X × A ↦ ∫ q, φ q ∂(stepTransitionKernel G μ κ hκ p : Measure (X × A))) =
      fun p : X × A ↦ ∫ x', (∫ a', φ (x', a') ∂(κ x' : Measure A))
        ∂(G.transition p.1 p.2 μ : Measure X) := by
    ext p
    rw [show (stepTransitionKernel G μ κ hκ p : Measure (X × A)) =
        (G.transition p.1 p.2 μ : Measure X).bind
          (fun x' ↦ (liftActionKernel κ x' : Measure (X × A))) from rfl]
    rw [integral_bind_of_bounded (C := C) (G.transition p.1 p.2 μ : Measure X) _ hlift_m hlift_p
      φ.continuous.measurable fun q ↦ by
        simpa [Real.norm_eq_abs] using hC q (mem_univ _)]
    refine integral_congr_ae (ae_of_all _ fun x' ↦ ?_)
    exact integral_map (continuous_const.prodMk continuous_id).measurable.aemeasurable
      φ.continuous.aestronglyMeasurable
  rw [heq]
  have hF1 : Continuous (Function.uncurry fun x' (a' : A) ↦ φ (x', a')) :=
    φ.continuous.comp (continuous_fst.prodMk continuous_snd)
  have hinner : Continuous fun x' : X ↦ ∫ a', φ (x', a') ∂(κ x' : Measure A) :=
    (continuous_integral_param hF1).comp (continuous_id.prodMk hκ)
  have hF2 : Continuous (Function.uncurry fun (_ : X × A) x' ↦
      ∫ a', φ (x', a') ∂(κ x' : Measure A)) := hinner.comp continuous_snd
  exact (continuous_integral_param hF2).comp
    (continuous_id.prodMk (G.transition_continuous.comp (continuous_id.prodMk continuous_const)))

/-- Initial state-action law obtained by pairing `G.init` with policy `κ`. -/
def kernelStepLawZero (G : ContinuousStateMFG X A) (κ : X → ProbabilityMeasure A)
    (hκ : Continuous κ) : ProbabilityMeasure (X × A) :=
  ⟨(G.init : Measure X).bind (fun x ↦ (liftActionKernel κ x : Measure (X × A))),
    isProbabilityMeasure_bind (G.init : Measure X)
      (fun x ↦ (liftActionKernel κ x : Measure (X × A)))
      (measurable_toMeasure_of_continuous (continuous_liftActionKernel κ hκ))
      fun x ↦ (liftActionKernel κ x).property⟩

/-- Push a state-action law forward one step under `stepTransitionKernel`. -/
def kernelStepLawSucc (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (κ : X → ProbabilityMeasure A) (hκ : Continuous κ)
    (prev : ProbabilityMeasure (X × A)) : ProbabilityMeasure (X × A) :=
  ⟨(prev : Measure (X × A)).bind
      (fun p ↦ (stepTransitionKernel G μ κ hκ p : Measure (X × A))),
    isProbabilityMeasure_bind (prev : Measure (X × A))
      (fun p ↦ (stepTransitionKernel G μ κ hκ p : Measure (X × A)))
      (measurable_toMeasure_of_continuous (continuous_stepTransitionKernel G μ κ hκ))
      fun p ↦ (stepTransitionKernel G μ κ hκ p).property⟩

end KernelHelpers

/-- `t`-step state-action distribution induced by initial law `G.init`, mean-field transition
`G.transition · · μ`, and continuous stationary randomized policy `κ : X → ProbabilityMeasure A`. -/
noncomputable def kernelStepLaw (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (κ : X → ProbabilityMeasure A) (hκ : Continuous κ) : ℕ → ProbabilityMeasure (X × A)
  | 0 => kernelStepLawZero G κ hκ
  | t + 1 => kernelStepLawSucc G μ κ hκ (kernelStepLaw G μ κ hκ t)

private lemma kernelStepLaw_zero_integral (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (κ : X → ProbabilityMeasure A) (hκ : Continuous κ)
    {f : X × A → ℝ} (hf : Measurable f) {C : ℝ} (hf_bdd : ∀ p, |f p| ≤ C) :
    ∫ p, f p ∂(kernelStepLaw G μ κ hκ 0 : Measure (X × A)) =
      ∫ x, (∫ a, f (x, a) ∂(κ x : Measure A)) ∂(G.init : Measure X) := by
  rw [show (kernelStepLaw G μ κ hκ 0 : Measure (X × A)) =
      (G.init : Measure X).bind (fun x ↦ (liftActionKernel κ x : Measure (X × A))) from rfl]
  rw [integral_bind_of_bounded (C := C) (G.init : Measure X)
    (fun x ↦ (liftActionKernel κ x : Measure (X × A)))
    (measurable_toMeasure_of_continuous (continuous_liftActionKernel κ hκ))
    (fun x ↦ (liftActionKernel κ x).property) hf hf_bdd]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact integral_map (continuous_const.prodMk continuous_id).measurable.aemeasurable
    hf.aestronglyMeasurable

private lemma kernelStepLaw_succ_integral (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (κ : X → ProbabilityMeasure A) (hκ : Continuous κ) (t : ℕ)
    {f : X × A → ℝ} (hf : Measurable f) {C : ℝ} (hf_bdd : ∀ p, |f p| ≤ C) :
    ∫ p, f p ∂(kernelStepLaw G μ κ hκ (t + 1) : Measure (X × A)) =
      ∫ p, (∫ x', (∫ a', f (x', a') ∂(κ x' : Measure A)) ∂(G.transition p.1 p.2 μ : Measure X))
        ∂(kernelStepLaw G μ κ hκ t : Measure (X × A)) := by
  rw [show (kernelStepLaw G μ κ hκ (t + 1) : Measure (X × A)) =
      (kernelStepLaw G μ κ hκ t : Measure (X × A)).bind
        (fun p ↦ (stepTransitionKernel G μ κ hκ p : Measure (X × A))) from rfl]
  rw [integral_bind_of_bounded (C := C) (kernelStepLaw G μ κ hκ t : Measure (X × A))
    (fun p ↦ (stepTransitionKernel G μ κ hκ p : Measure (X × A)))
    (measurable_toMeasure_of_continuous (continuous_stepTransitionKernel G μ κ hκ))
    (fun p ↦ (stepTransitionKernel G μ κ hκ p).property) hf hf_bdd]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only
  rw [show (stepTransitionKernel G μ κ hκ p : Measure (X × A)) =
      (G.transition p.1 p.2 μ : Measure X).bind
        (fun x' ↦ (liftActionKernel κ x' : Measure (X × A))) from rfl]
  rw [integral_bind_of_bounded (C := C) (G.transition p.1 p.2 μ : Measure X)
    (fun x' ↦ (liftActionKernel κ x' : Measure (X × A)))
    (measurable_toMeasure_of_continuous (continuous_liftActionKernel κ hκ))
    (fun x' ↦ (liftActionKernel κ x').property) hf hf_bdd]
  refine integral_congr_ae (ae_of_all _ fun x' ↦ ?_)
  exact integral_map (continuous_const.prodMk continuous_id).measurable.aemeasurable
    hf.aestronglyMeasurable

/-- Discounted state-action occupancy measure generated by a continuous randomized stationary
policy `κ : X → ProbabilityMeasure A` against frozen mean field `μ`. -/
noncomputable def kernelOccupancy (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (κ : X → ProbabilityMeasure A) (hκ : Continuous κ) : ProbabilityMeasure (X × A) :=
  let m : Measure (X × A) :=
    ENNReal.ofReal (1 - G.discount) •
      Measure.sum (fun t : ℕ ↦ ENNReal.ofReal (G.discount ^ t) •
        (kernelStepLaw G μ κ hκ t : Measure (X × A)))
  ⟨m, by
    constructor
    have h1g : 0 ≤ 1 - G.discount := sub_nonneg.mpr G.discount_lt_one.le
    have hts : Summable fun t : ℕ ↦ G.discount ^ t :=
      summable_geometric_of_lt_one G.discount_nonneg G.discount_lt_one
    calc m Set.univ
        = ENNReal.ofReal (1 - G.discount) * ∑' t : ℕ, ENNReal.ofReal (G.discount ^ t) := by
          simp [m, Measure.sum_apply _ MeasurableSet.univ]
      _ = ENNReal.ofReal (1 - G.discount) * ENNReal.ofReal (∑' t : ℕ, G.discount ^ t) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun t ↦ pow_nonneg G.discount_nonneg t) hts]
      _ = ENNReal.ofReal ((1 - G.discount) * (1 - G.discount)⁻¹) := by
          rw [tsum_geometric_of_lt_one G.discount_nonneg G.discount_lt_one,
            ← ENNReal.ofReal_mul h1g]
      _ = 1 := by
          rw [mul_inv_cancel₀ (sub_ne_zero.mpr G.discount_lt_one.ne'), ENNReal.ofReal_one]⟩

private lemma kernelOccupancy_integral (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (κ : X → ProbabilityMeasure A) (hκ : Continuous κ)
    {f : X × A → ℝ} (hf : Measurable f) {C : ℝ} (hf_bdd : ∀ p, |f p| ≤ C) :
    ∫ p, f p ∂(kernelOccupancy G μ κ hκ : Measure (X × A)) =
      (1 - G.discount) * ∑' t : ℕ,
        G.discount ^ t * ∫ p, f p ∂(kernelStepLaw G μ κ hκ t : Measure (X × A)) := by
  have h1g : 0 ≤ 1 - G.discount := sub_nonneg.mpr G.discount_lt_one.le
  have hts_nn : ∀ {g : X × A → ℝ}, Measurable g → (∀ p, 0 ≤ g p) → (∃ K, ∀ p, |g p| ≤ K) →
      ∫ p, g p ∂(kernelOccupancy G μ κ hκ : Measure (X × A)) =
        (1 - G.discount) * ∑' t : ℕ,
          G.discount ^ t * ∫ p, g p ∂(kernelStepLaw G μ κ hκ t : Measure (X × A)) := by
    intro g hg hg_nn ⟨K, hK⟩
    have hg_int_oc : Integrable g (kernelOccupancy G μ κ hκ : Measure (X × A)) :=
      Integrable.of_bound hg.aestronglyMeasurable K (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs]; exact hK p)
    have hsum_g : Summable fun t : ℕ ↦
        G.discount ^ t * ∫ p, g p ∂(kernelStepLaw G μ κ hκ t : Measure (X × A)) := by
      refine Summable.of_nonneg_of_le
        (fun t ↦ mul_nonneg (pow_nonneg G.discount_nonneg t) (integral_nonneg hg_nn))
        (fun t ↦ ?_)
        ((summable_geometric_of_lt_one G.discount_nonneg G.discount_lt_one).mul_right (max K 0))
      have hint_t : Integrable g (kernelStepLaw G μ κ hκ t : Measure (X × A)) :=
        Integrable.of_bound hg.aestronglyMeasurable K (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs]; exact hK p)
      have hib : ∫ p, g p ∂(kernelStepLaw G μ κ hκ t : Measure (X × A)) ≤ max K 0 := by
        calc ∫ p, g p ∂(kernelStepLaw G μ κ hκ t : Measure (X × A))
            ≤ ∫ _p, max K 0 ∂(kernelStepLaw G μ κ hκ t : Measure (X × A)) :=
              integral_mono hint_t (integrable_const _) fun p ↦
                (le_abs_self _).trans ((hK p).trans (le_max_left K 0))
          _ = max K 0 := by simp
      exact mul_le_mul_of_nonneg_left hib (pow_nonneg G.discount_nonneg t)
    have hrhs_nn : 0 ≤ (1 - G.discount) * ∑' t : ℕ,
        G.discount ^ t * ∫ p, g p ∂(kernelStepLaw G μ κ hκ t : Measure (X × A)) :=
      mul_nonneg h1g (tsum_nonneg fun t ↦
        mul_nonneg (pow_nonneg G.discount_nonneg t) (integral_nonneg hg_nn))
    rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hg_nn) hrhs_nn]
    rw [ofReal_integral_eq_lintegral_ofReal hg_int_oc (ae_of_all _ hg_nn)]
    change ∫⁻ p, ENNReal.ofReal (g p) ∂(ENNReal.ofReal (1 - G.discount) •
      Measure.sum (fun t : ℕ ↦ ENNReal.ofReal (G.discount ^ t) •
        (kernelStepLaw G μ κ hκ t : Measure (X × A)))) = _
    rw [lintegral_smul_measure, lintegral_sum_measure]
    have hterm (t : ℕ) :
        ∫⁻ p, ENNReal.ofReal (g p) ∂(ENNReal.ofReal (G.discount ^ t) •
            (kernelStepLaw G μ κ hκ t : Measure (X × A))) =
          ENNReal.ofReal (G.discount ^ t *
            ∫ p, g p ∂(kernelStepLaw G μ κ hκ t : Measure (X × A))) := by
      have hint_t : Integrable g (kernelStepLaw G μ κ hκ t : Measure (X × A)) :=
        Integrable.of_bound hg.aestronglyMeasurable K (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs]; exact hK p)
      rw [lintegral_smul_measure,
        ← ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ hg_nn),
        smul_eq_mul, ← ENNReal.ofReal_mul (pow_nonneg G.discount_nonneg t)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun t ↦
      mul_nonneg (pow_nonneg G.discount_nonneg t) (integral_nonneg hg_nn)) hsum_g]
    change ENNReal.ofReal (1 - G.discount) * ENNReal.ofReal (∑' t : ℕ,
      G.discount ^ t * ∫ p, g p ∂(kernelStepLaw G μ κ hκ t : Measure (X × A))) = _
    rw [← ENNReal.ofReal_mul h1g]
  let fp : X × A → ℝ := fun p ↦ max (f p) 0
  let fm : X × A → ℝ := fun p ↦ max (-f p) 0
  have hfp_m : Measurable fp := hf.max measurable_const
  have hfm_m : Measurable fm := hf.neg.max measurable_const
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  have hfp_bdd : ∀ p, |fp p| ≤ max C 0 := fun p ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans ((hf_bdd p).trans (le_max_left _ _))) hC0
  have hfm_bdd : ∀ p, |fm p| ≤ max C 0 := fun p ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (by rw [abs_neg]; exact (hf_bdd p).trans (le_max_left _ _)))
      hC0
  have hfp_eq := hts_nn hfp_m (fun p ↦ le_max_right _ _) ⟨max C 0, hfp_bdd⟩
  have hfm_eq := hts_nn hfm_m (fun p ↦ le_max_right _ _) ⟨max C 0, hfm_bdd⟩
  have hfp_int : Integrable fp (kernelOccupancy G μ κ hκ : Measure (X × A)) :=
    Integrable.of_bound hfp_m.aestronglyMeasurable (max C 0) (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs]; exact hfp_bdd p)
  have hfm_int : Integrable fm (kernelOccupancy G μ κ hκ : Measure (X × A)) :=
    Integrable.of_bound hfm_m.aestronglyMeasurable (max C 0) (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs]; exact hfm_bdd p)
  have hsum_part (g : X × A → ℝ) (hg : Measurable g) (hg_nn : ∀ p, 0 ≤ g p)
      (hg_bdd : ∀ p, |g p| ≤ max C 0) :
      Summable fun t : ℕ ↦
        G.discount ^ t * ∫ p, g p ∂(kernelStepLaw G μ κ hκ t : Measure (X × A)) := by
    refine Summable.of_nonneg_of_le
      (fun t ↦ mul_nonneg (pow_nonneg G.discount_nonneg t) (integral_nonneg hg_nn))
      (fun t ↦ ?_) ((summable_geometric_of_lt_one G.discount_nonneg G.discount_lt_one).mul_right
        (max C 0))
    have ht_i : Integrable g (kernelStepLaw G μ κ hκ t : Measure (X × A)) :=
      Integrable.of_bound hg.aestronglyMeasurable (max C 0) (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs]; exact hg_bdd p)
    exact mul_le_mul_of_nonneg_left (by
      calc ∫ p, g p ∂(kernelStepLaw G μ κ hκ t : Measure (X × A))
          ≤ ∫ _p, max C 0 ∂(kernelStepLaw G μ κ hκ t : Measure (X × A)) :=
            integral_mono ht_i (integrable_const _) fun p ↦ (le_abs_self _).trans (hg_bdd p)
        _ = max C 0 := by simp) (pow_nonneg G.discount_nonneg t)
  have hsum_p := hsum_part fp hfp_m (fun p ↦ le_max_right _ _) hfp_bdd
  have hsum_m := hsum_part fm hfm_m (fun p ↦ le_max_right _ _) hfm_bdd
  have hf_split : f = fun p ↦ fp p - fm p := by
    ext p
    simp only [fp, fm]
    rcases le_total 0 (f p) with h | h <;> simp [h]
  calc ∫ p, f p ∂(kernelOccupancy G μ κ hκ : Measure (X × A))
      = ∫ p, fp p ∂(kernelOccupancy G μ κ hκ : Measure (X × A)) -
          ∫ p, fm p ∂(kernelOccupancy G μ κ hκ : Measure (X × A)) := by
        rw [hf_split, integral_sub hfp_int hfm_int]
    _ = (1 - G.discount) * ((∑' t : ℕ, G.discount ^ t *
          ∫ p, fp p ∂(kernelStepLaw G μ κ hκ t : Measure (X × A))) -
          (∑' t : ℕ, G.discount ^ t *
          ∫ p, fm p ∂(kernelStepLaw G μ κ hκ t : Measure (X × A)))) := by
        rw [hfp_eq, hfm_eq]; ring
    _ = (1 - G.discount) * ∑' t : ℕ,
          (G.discount ^ t * ∫ p, fp p ∂(kernelStepLaw G μ κ hκ t : Measure (X × A)) -
          G.discount ^ t * ∫ p, fm p ∂(kernelStepLaw G μ κ hκ t : Measure (X × A))) := by
        rw [hsum_p.tsum_sub hsum_m]
    _ = (1 - G.discount) * ∑' t : ℕ,
          G.discount ^ t * ∫ p, f p ∂(kernelStepLaw G μ κ hκ t : Measure (X × A)) := by
        refine congrArg ((1 - G.discount) * ·) (tsum_congr fun t ↦ ?_)
        have h1 : Integrable fp (kernelStepLaw G μ κ hκ t : Measure (X × A)) :=
          Integrable.of_bound hfp_m.aestronglyMeasurable (max C 0) (ae_of_all _ fun p ↦ by
            rw [Real.norm_eq_abs]; exact hfp_bdd p)
        have h2 : Integrable fm (kernelStepLaw G μ κ hκ t : Measure (X × A)) :=
          Integrable.of_bound hfm_m.aestronglyMeasurable (max C 0) (ae_of_all _ fun p ↦ by
            rw [Real.norm_eq_abs]; exact hfm_bdd p)
        rw [hf_split, integral_sub h1 h2, mul_sub]

private lemma kernelOccupancy_isDiscountedOccupancy (G : ContinuousStateMFG X A)
    (μ : ProbabilityMeasure X) (κ : X → ProbabilityMeasure A) (hκ : Continuous κ) :
    IsDiscountedOccupancy G μ (kernelOccupancy G μ κ hκ) := by
  intro φ
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn φ.continuous.continuousOn
  have hφ_bdd : ∀ p : X × A, |φ p.1| ≤ C := fun p ↦ by
    simpa [Real.norm_eq_abs] using hC p.1 (mem_univ _)
  have h0 : ∫ p, φ p.1 ∂(kernelStepLaw G μ κ hκ 0 : Measure (X × A)) =
      ∫ x, φ x ∂(G.init : Measure X) := by
    rw [kernelStepLaw_zero_integral G μ κ hκ (f := fun p : X × A ↦ φ p.1)
      (φ.continuous.comp continuous_fst).measurable hφ_bdd]
    simp
  have hsucc (t : ℕ) :
      ∫ p, φ p.1 ∂(kernelStepLaw G μ κ hκ (t + 1) : Measure (X × A)) =
        ∫ p, (∫ y, φ y ∂(G.transition p.1 p.2 μ : Measure X))
          ∂(kernelStepLaw G μ κ hκ t : Measure (X × A)) := by
    rw [kernelStepLaw_succ_integral G μ κ hκ t (f := fun p : X × A ↦ φ p.1)
      (φ.continuous.comp continuous_fst).measurable hφ_bdd]
    simp
  have hts1 : Summable fun t : ℕ ↦
      G.discount ^ t * ∫ p, φ p.1 ∂(kernelStepLaw G μ κ hκ t : Measure (X × A)) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one G.discount_nonneg G.discount_lt_one).mul_right (max C 0))
      fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg G.discount_nonneg t)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg G.discount_nonneg t)
    exact (abs_integral_le_norm (kernelStepLaw G μ κ hκ t)
      ⟨fun p : X × A ↦ φ p.1, φ.continuous.comp continuous_fst⟩).trans (by
      rw [ContinuousMap.norm_le _ (le_max_right C 0)]
      intro p
      simpa [Real.norm_eq_abs] using (hφ_bdd p).trans (le_max_left C 0))
  have hpsi_F : Continuous (Function.uncurry fun (_ : X × A) (y : X) ↦ φ y) :=
    φ.continuous.comp continuous_snd
  have hpsi_cont : Continuous fun p : X × A ↦ ∫ y, φ y ∂(G.transition p.1 p.2 μ : Measure X) :=
    (continuous_integral_param hpsi_F).comp
      (continuous_id.prodMk (G.transition_continuous.comp (continuous_id.prodMk continuous_const)))
  have hpsi_bdd : ∀ p : X × A,
      |∫ y, φ y ∂(G.transition p.1 p.2 μ : Measure X)| ≤ max C 0 := fun p ↦ by
    have := abs_integral_le_norm (G.transition p.1 p.2 μ) φ
    exact this.trans (by
      rw [ContinuousMap.norm_le _ (le_max_right C 0)]
      intro y
      simpa [Real.norm_eq_abs] using (hφ_bdd (y, Classical.arbitrary A)).trans (le_max_left C 0))
  rw [kernelOccupancy_integral G μ κ hκ (f := fun p : X × A ↦ φ p.1)
    (φ.continuous.comp continuous_fst).measurable hφ_bdd]
  rw [kernelOccupancy_integral G μ κ hκ hpsi_cont.measurable hpsi_bdd]
  rw [hts1.tsum_eq_zero_add, pow_zero, one_mul, h0]
  have hts_shift : ∑' t : ℕ, G.discount ^ (t + 1) *
      ∫ p, φ p.1 ∂(kernelStepLaw G μ κ hκ (t + 1) : Measure (X × A)) =
      G.discount * ∑' t : ℕ, G.discount ^ t *
        ∫ p, (∫ y, φ y ∂(G.transition p.1 p.2 μ : Measure X))
          ∂(kernelStepLaw G μ κ hκ t : Measure (X × A)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun t ↦ ?_
    rw [pow_succ', hsucc t]
    ring
  rw [hts_shift]
  ring

private lemma kernelOccupancy_inner_eq (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (κ : X → ProbabilityMeasure A) (hκ : Continuous κ)
    {f : X × A → ℝ} (hf : Continuous f) :
    ∫ p, f p ∂(kernelOccupancy G μ κ hκ : Measure (X × A)) =
      ∫ p, (∫ a', f (p.1, a') ∂(κ p.1 : Measure A))
        ∂(kernelOccupancy G μ κ hκ : Measure (X × A)) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hf_bdd : ∀ p : X × A, |f p| ≤ C := fun p ↦ by
    simpa [Real.norm_eq_abs] using hC p (mem_univ _)
  let fbar : X × A → ℝ := fun p ↦ ∫ a', f (p.1, a') ∂(κ p.1 : Measure A)
  have hF_inner : Continuous (Function.uncurry fun x a' ↦ f (x, a')) := hf
  have hfbar_cont : Continuous fbar :=
    ((continuous_integral_param hF_inner).comp (continuous_id.prodMk hκ)).comp continuous_fst
  have hfbar_bdd : ∀ p : X × A, |fbar p| ≤ max C 0 := fun p ↦ by
    calc |fbar p|
        ≤ ∫ a', |f (p.1, a')| ∂(κ p.1 : Measure A) := abs_integral_le_integral_abs
      _ ≤ ∫ _a', max C 0 ∂(κ p.1 : Measure A) := by
          refine integral_mono ?_ (integrable_const _) fun a' ↦ (hf_bdd _).trans (le_max_left C 0)
          exact (hf.comp (continuous_const.prodMk continuous_id)
            ).abs.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      _ = max C 0 := by simp
  rw [kernelOccupancy_integral G μ κ hκ hf.measurable hf_bdd,
    kernelOccupancy_integral G μ κ hκ hfbar_cont.measurable hfbar_bdd]
  refine congrArg ((1 - G.discount) * ·) (tsum_congr fun t ↦ congrArg (G.discount ^ t * ·) ?_)
  cases t with
  | zero =>
      rw [kernelStepLaw_zero_integral G μ κ hκ hf.measurable hf_bdd,
        kernelStepLaw_zero_integral G μ κ hκ hfbar_cont.measurable hfbar_bdd]
      simp [fbar]
  | succ t =>
      rw [kernelStepLaw_succ_integral G μ κ hκ t hf.measurable hf_bdd,
        kernelStepLaw_succ_integral G μ κ hκ t hfbar_cont.measurable hfbar_bdd]
      simp [fbar]

/-- Bundled Gibbs-Boltzmann action kernel `x ↦ gibbsActionMeasure(V*(μ))`. -/
noncomputable def gibbsKernel (G : ContinuousStateMFG X A) (ρ : ProbabilityMeasure A)
    {τ : ℝ} (hτ : 0 < τ) (μ : ProbabilityMeasure X) (x : X) : ProbabilityMeasure A :=
  gibbsActionMeasure G μ ρ hτ (softRepresentativeValue G μ ρ hτ) x

@[folklore, nolint taxonomy]
lemma continuous_gibbsKernel (G : ContinuousStateMFG X A) (ρ : ProbabilityMeasure A)
    {τ : ℝ} (hτ : 0 < τ) (μ : ProbabilityMeasure X) :
    Continuous (gibbsKernel G ρ hτ μ) := by
  have h := (continuous_gibbsActionMeasure G ρ hτ).comp
    (continuous_const (y := μ) |>.prodMk (continuous_id (X := X)))
  exact h

private lemma continuous_gibbsOccupancy (G : ContinuousStateMFG X A) (ρ : ProbabilityMeasure A)
    {τ : ℝ} (hτ : 0 < τ) :
    Continuous fun μ : ProbabilityMeasure X ↦
      kernelOccupancy G μ (gibbsKernel G ρ hτ μ) (continuous_gibbsKernel G ρ hτ μ) := by
  have hκ_joint : Continuous fun p : ProbabilityMeasure X × X ↦ gibbsKernel G ρ hτ p.1 p.2 :=
    continuous_gibbsActionMeasure G ρ hτ
  have hstep_cont : ∀ t : ℕ, Continuous fun μ : ProbabilityMeasure X ↦
      kernelStepLaw G μ (gibbsKernel G ρ hτ μ) (continuous_gibbsKernel G ρ hτ μ) t := by
    intro t
    induction t with
    | zero =>
        rw [ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral]
        intro φ
        obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn φ.continuous.continuousOn
        have heq : (fun μ : ProbabilityMeasure X ↦
            ∫ p, φ p ∂(kernelStepLaw G μ (gibbsKernel G ρ hτ μ)
              (continuous_gibbsKernel G ρ hτ μ) 0 : Measure (X × A))) =
            fun μ : ProbabilityMeasure X ↦
              ∫ x, (∫ a, φ (x, a) ∂(gibbsKernel G ρ hτ μ x : Measure A)) ∂(G.init : Measure X) := by
          ext μ
          exact kernelStepLaw_zero_integral G μ (gibbsKernel G ρ hτ μ)
            (continuous_gibbsKernel G ρ hτ μ) φ.continuous.measurable
            fun p ↦ by simpa [Real.norm_eq_abs] using hC p (mem_univ _)
        rw [heq]
        have hF1 : Continuous (Function.uncurry fun (p : ProbabilityMeasure X × X) (a : A) ↦
            φ (p.2, a)) :=
          φ.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
        have hinner : Continuous (Function.uncurry fun (μ : ProbabilityMeasure X) (x : X) ↦
            ∫ a, φ (x, a) ∂(gibbsKernel G ρ hτ μ x : Measure A)) :=
          (continuous_integral_param hF1).comp (continuous_id.prodMk hκ_joint)
        exact (continuous_integral_param hinner).comp
          ((continuous_id (X := ProbabilityMeasure X)).prodMk (continuous_const (y := G.init)))
    | succ t ih =>
        rw [ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral]
        intro φ
        obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn φ.continuous.continuousOn
        have heq : (fun μ : ProbabilityMeasure X ↦
            ∫ p, φ p ∂(kernelStepLaw G μ (gibbsKernel G ρ hτ μ)
              (continuous_gibbsKernel G ρ hτ μ) (t + 1) : Measure (X × A))) =
            fun μ : ProbabilityMeasure X ↦
              ∫ p, (∫ x', (∫ a', φ (x', a') ∂(gibbsKernel G ρ hτ μ x' : Measure A))
                ∂(G.transition p.1 p.2 μ : Measure X))
                ∂(kernelStepLaw G μ (gibbsKernel G ρ hτ μ)
                  (continuous_gibbsKernel G ρ hτ μ) t : Measure (X × A)) := by
          ext μ
          exact kernelStepLaw_succ_integral G μ (gibbsKernel G ρ hτ μ)
            (continuous_gibbsKernel G ρ hτ μ) t φ.continuous.measurable
            fun p ↦ by simpa [Real.norm_eq_abs] using hC p (mem_univ _)
        rw [heq]
        have hF1 : Continuous (Function.uncurry fun (p : ProbabilityMeasure X × X) (a' : A) ↦
            φ (p.2, a')) :=
          φ.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
        let f1 : ProbabilityMeasure X × X → ℝ :=
          fun p ↦ ∫ a', φ (p.2, a') ∂(gibbsKernel G ρ hτ p.1 p.2 : Measure A)
        have hf1 : Continuous f1 :=
          (continuous_integral_param (Z := ProbabilityMeasure X × X) (W := A) hF1).comp
            (continuous_id.prodMk hκ_joint)
        have htrans : Continuous fun q : ProbabilityMeasure X × (X × A) ↦
            G.transition q.2.1 q.2.2 q.1 :=
          G.transition_continuous.comp (continuous_snd.prodMk continuous_fst)
        have hF2 : Continuous (Function.uncurry fun (q : ProbabilityMeasure X × (X × A)) (x' : X) ↦
            f1 (q.1, x')) :=
          hf1.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
        let f2 : ProbabilityMeasure X × (X × A) → ℝ :=
          fun q ↦ ∫ x', f1 (q.1, x') ∂(G.transition q.2.1 q.2.2 q.1 : Measure X)
        have hf2 : Continuous f2 :=
          (continuous_integral_param (Z := ProbabilityMeasure X × (X × A)) (W := X) hF2).comp
            (continuous_id.prodMk htrans)
        have hF3 : Continuous (Function.uncurry fun (μ : ProbabilityMeasure X) (p : X × A) ↦
            f2 (μ, p)) := hf2
        exact (continuous_integral_param (Z := ProbabilityMeasure X) (W := X × A) hF3).comp
          ((continuous_id (X := ProbabilityMeasure X)).prodMk ih)
  rw [ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral]
  intro φ
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn φ.continuous.continuousOn
  have hφ_bdd : ∀ p : X × A, |φ p| ≤ C := fun p ↦ by
    simpa [Real.norm_eq_abs] using hC p (mem_univ _)
  have heq : (fun μ : ProbabilityMeasure X ↦
      ∫ p, φ p ∂(kernelOccupancy G μ (gibbsKernel G ρ hτ μ)
        (continuous_gibbsKernel G ρ hτ μ) : Measure (X × A))) =
      fun μ : ProbabilityMeasure X ↦
        (1 - G.discount) * ∑' t : ℕ,
          G.discount ^ t * ∫ p, φ p ∂(kernelStepLaw G μ (gibbsKernel G ρ hτ μ)
            (continuous_gibbsKernel G ρ hτ μ) t : Measure (X × A)) := by
    ext μ
    exact kernelOccupancy_integral G μ (gibbsKernel G ρ hτ μ)
      (continuous_gibbsKernel G ρ hτ μ) φ.continuous.measurable hφ_bdd
  rw [heq]
  let φb : X × A →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact φ
  have hterm_cont (t : ℕ) : Continuous fun μ : ProbabilityMeasure X ↦
      G.discount ^ t * ∫ p, φ p ∂(kernelStepLaw G μ (gibbsKernel G ρ hτ μ)
        (continuous_gibbsKernel G ρ hτ μ) t : Measure (X × A)) :=
    continuous_const.mul
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction φb).comp (hstep_cont t))
  refine continuous_const.mul (continuous_tsum (u := fun t : ℕ ↦ G.discount ^ t * max C 0)
    hterm_cont ((summable_geometric_of_lt_one G.discount_nonneg G.discount_lt_one).mul_right
      (max C 0)) fun t μ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg G.discount_nonneg t)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg G.discount_nonneg t)
  exact (abs_integral_le_norm (kernelStepLaw G μ (gibbsKernel G ρ hτ μ)
    (continuous_gibbsKernel G ρ hτ μ) t) φ).trans (by
    rw [ContinuousMap.norm_le _ (le_max_right C 0)]
    intro p
    simpa [Real.norm_eq_abs] using (hφ_bdd p).trans (le_max_left C 0))

/-- **Continuous compact Polish soft-Bellman MFE existence (`20.15`, `[lasry2007]`).**
For ANY continuous-state compact Polish MFG `G : ContinuousStateMFG X A`, ANY reference action
probability measure `ρ : ProbabilityMeasure A`, and ANY regularization temperature `τ > 0`
(with no contraction condition), there exists a soft-Bellman equilibrium `(μ*, ν*, V*)`
satisfying fixed-point soft optimality, population consistency, discounted occupancy, nonnegative
relative entropy, exact KL-regularized value identity, and approximate Nash optimality gap
`(1 - γ) ∫ (V* - representativeValue G μ*) ∂G.init`.

This differs from `[lasry2007]` by constructing regularized equilibria unconditionally on compact
Polish state-action spaces for arbitrary continuous-time/discount couplings via Schauder/Kakutani
fixed points on `ProbabilityMeasure X` with continuous Gibbs-Boltzmann Radon–Nikodym kernels. -/
@[main_result, cite lasry2007 "Section 2 (Soft-Bellman continuous-state MFG equilibrium)"
    (relation := adapted), nolint taxonomy]
theorem exists_continuous_soft_bellman_mfg (G : ContinuousStateMFG X A)
    (ρ : ProbabilityMeasure A) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (μStar : ProbabilityMeasure X) (νStar : ProbabilityMeasure (X × A)) (VStar : C(X, ℝ)),
      softBellmanOp G μStar ρ hτ VStar = VStar ∧
      marginalX νStar = μStar ∧
      IsDiscountedOccupancy G μStar νStar ∧
      0 ≤ ∫ p, Real.log (gibbsDensity G μStar ρ τ VStar p.1 p.2) ∂(νStar : Measure (X × A)) ∧
      ∫ p, G.cost p.1 p.2 μStar ∂(νStar : Measure (X × A)) +
          τ * ∫ p, Real.log (gibbsDensity G μStar ρ τ VStar p.1 p.2)
            ∂(νStar : Measure (X × A)) =
        (1 - G.discount) * ∫ x, VStar x ∂(G.init : Measure X) ∧
      (∀ x : X, representativeValue G μStar x ≤ VStar x) ∧
      (∀ ν' : ProbabilityMeasure (X × A), IsDiscountedOccupancy G μStar ν' →
        ∫ p, G.cost p.1 p.2 μStar ∂(νStar : Measure (X × A)) ≤
          ∫ p, G.cost p.1 p.2 μStar ∂(ν' : Measure (X × A)) +
            (1 - G.discount) * ∫ x, (VStar x - representativeValue G μStar x)
              ∂(G.init : Measure X)) := by
  let Φ : ProbabilityMeasure X → Set (ProbabilityMeasure X) :=
    fun μ ↦ {marginalX (kernelOccupancy G μ
      (gibbsKernel G ρ hτ μ) (continuous_gibbsKernel G ρ hτ μ))}
  have hΦ_closed : IsClosed {p : ProbabilityMeasure X × ProbabilityMeasure X | p.2 ∈ Φ p.1} :=
    isClosed_eq continuous_snd
      ((continuous_marginalX.comp (continuous_gibbsOccupancy G ρ hτ)).comp continuous_fst)
  obtain ⟨μStar, hμStar⟩ := exists_fixed_point_probabilityMeasure (Φ := Φ)
    (fun μ ↦ Set.singleton_nonempty _)
    (fun μ ν₁ ν₂ h1 h2 t ht0 ht1 ↦ by
      rw [Set.mem_singleton_iff] at h1 h2 ⊢
      subst h1 h2
      exact probToWeakDual_injective (by
        rw [probToWeakDual_probCombo _ _ ht0 ht1, ← add_smul, sub_add_cancel, one_smul]))
    hΦ_closed
  rw [Set.mem_singleton_iff] at hμStar
  let VStar := softRepresentativeValue G μStar ρ hτ
  let νStar :=
    kernelOccupancy G μStar (gibbsKernel G ρ hτ μStar) (continuous_gibbsKernel G ρ hτ μStar)
  have hVfix : softBellmanOp G μStar ρ hτ VStar = VStar :=
    softRepresentativeValue_eq G μStar ρ hτ
  have hocc : IsDiscountedOccupancy G μStar νStar :=
    kernelOccupancy_isDiscountedOccupancy G μStar
      (gibbsKernel G ρ hτ μStar) (continuous_gibbsKernel G ρ hτ μStar)
  let w : X × A → ℝ := fun p ↦ gibbsDensity G μStar ρ τ VStar p.1 p.2
  have hw_pos : ∀ p, 0 < w p := fun p ↦ gibbsDensity_pos G μStar ρ hτ VStar p.1 p.2
  have hw_cont : Continuous w := by
    have hZcont : Continuous fun x ↦ softZ G μStar ρ τ VStar x :=
      (continuous_softZ_param G ρ).comp ((continuous_const.prodMk continuous_id).prodMk
        continuous_const)
    obtain ⟨m, _, hm, hbd⟩ := softZ_bounds G μStar ρ hτ VStar
    exact (Real.continuous_exp.comp (((bellmanQ_continuous G).comp
      (((continuous_fst.prodMk continuous_const).prodMk continuous_const).prodMk
        continuous_snd)).neg.div_const τ)).div (hZcont.comp continuous_fst)
      fun p ↦ (hm.trans_le (hbd p.1).1).ne'
  have hlogw_cont : Continuous fun p ↦ Real.log (w p) :=
    Continuous.log hw_cont fun p ↦ (hw_pos p).ne'
  have hkl_nonneg : 0 ≤ ∫ p, Real.log (w p) ∂(νStar : Measure (X × A)) := by
    rw [kernelOccupancy_inner_eq G μStar
      (gibbsKernel G ρ hτ μStar) (continuous_gibbsKernel G ρ hτ μStar) hlogw_cont]
    refine integral_nonneg fun p ↦ ?_
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hlogw_cont.continuousOn
    change 0 ≤ ∫ a', Real.log (w (p.1, a')) ∂(gibbsActionMeasure G μStar ρ hτ VStar p.1 : Measure A)
    rw [gibbsActionMeasure_integral G μStar ρ hτ VStar p.1
      (g := fun a' ↦ Real.log (w (p.1, a')))
      (hlogw_cont.comp (continuous_const.prodMk continuous_id)).measurable
      ⟨C, fun a ↦ by simpa [Real.norm_eq_abs] using hC (p.1, a) (mem_univ _)⟩]
    have hpoint (a : A) : w (p.1, a) - 1 ≤ w (p.1, a) * Real.log (w (p.1, a)) := by
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (hw_pos (p.1, a)))
      rw [Real.log_inv] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (hw_pos (p.1, a)).le
      rw [mul_neg, mul_sub, mul_inv_cancel₀ (hw_pos (p.1, a)).ne', mul_one] at hmul
      linarith
    have hw_int : Integrable (fun a ↦ w (p.1, a) - 1) (ρ : Measure A) :=
      ((hw_cont.comp (continuous_const.prodMk continuous_id)).sub continuous_const
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hwl_int : Integrable (fun a ↦ w (p.1, a) * Real.log (w (p.1, a))) (ρ : Measure A) :=
      ((hw_cont.comp (continuous_const.prodMk continuous_id)).mul
        (hlogw_cont.comp (continuous_const.prodMk continuous_id))
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc 0 = ∫ a, (w (p.1, a) - 1) ∂(ρ : Measure A) := by
          have hw1_int : Integrable (fun a ↦ w (p.1, a)) (ρ : Measure A) :=
            (hw_cont.comp (continuous_const.prodMk continuous_id)
              ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          rw [integral_sub hw1_int (integrable_const _)]
          simp [w, gibbsDensity_integral G μStar ρ hτ VStar p.1]
      _ ≤ ∫ a, w (p.1, a) * Real.log (w (p.1, a)) ∂(ρ : Measure A) :=
          integral_mono hw_int hwl_int hpoint
  have hlogw_pt (p : X × A) :
      G.cost p.1 p.2 μStar + G.discount * ∫ y, VStar y ∂(G.transition p.1 p.2 μStar : Measure X) +
        τ * Real.log (w p) = VStar p.1 := by
    have hZ_eq : -τ * Real.log (softZ G μStar ρ τ VStar p.1) = VStar p.1 :=
      congrFun (congrArg DFunLike.coe hVfix) p.1
    have hZ_pos : 0 < softZ G μStar ρ τ VStar p.1 := by
      obtain ⟨m, _, hm, hbd⟩ := softZ_bounds G μStar ρ hτ VStar
      exact hm.trans_le (hbd p.1).1
    have hlog_eq : Real.log (w p) = -(bellmanQ G μStar VStar p.1 p.2) / τ -
        Real.log (softZ G μStar ρ τ VStar p.1) := by
      simp only [w, gibbsDensity]
      rw [Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
    have hτne : τ ≠ 0 := hτ.ne'
    have hbell : G.cost p.1 p.2 μStar +
        G.discount * ∫ y, VStar y ∂(G.transition p.1 p.2 μStar : Measure X) =
        bellmanQ G μStar VStar p.1 p.2 := rfl
    rw [hbell, hlog_eq, ← hZ_eq]
    field_simp
    ring
  have hcost_eq :
      ∫ p, G.cost p.1 p.2 μStar ∂(νStar : Measure (X × A)) +
          τ * ∫ p, Real.log (w p) ∂(νStar : Measure (X × A)) =
        (1 - G.discount) * ∫ x, VStar x ∂(G.init : Measure X) := by
    have hc_i : Integrable (fun p : X × A ↦ G.cost p.1 p.2 μStar) (νStar : Measure (X × A)) :=
      (G.cost_continuous.comp ((continuous_fst.prodMk continuous_snd).prodMk continuous_const)
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have ht_cont : Continuous fun p : X × A ↦
        G.discount * ∫ y, VStar y ∂(G.transition p.1 p.2 μStar : Measure X) :=
      continuous_const.mul ((continuous_integral_param (Z := X × A) (W := X)
        (F := fun _ y ↦ VStar y) (VStar.continuous.comp continuous_snd)).comp
        (continuous_id.prodMk
          (G.transition_continuous.comp (continuous_id.prodMk continuous_const))))
    have ht_i : Integrable (fun p : X × A ↦
        G.discount * ∫ y, VStar y ∂(G.transition p.1 p.2 μStar : Measure X))
        (νStar : Measure (X × A)) :=
      ht_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hlw_i : Integrable (fun p : X × A ↦ τ * Real.log (w p)) (νStar : Measure (X × A)) :=
      (continuous_const.mul hlogw_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsum : ∫ p, (G.cost p.1 p.2 μStar +
        G.discount * ∫ y, VStar y ∂(G.transition p.1 p.2 μStar : Measure X) +
        τ * Real.log (w p)) ∂(νStar : Measure (X × A)) =
        ∫ p, VStar p.1 ∂(νStar : Measure (X × A)) :=
      integral_congr_ae (ae_of_all _ hlogw_pt)
    have hadd1 := integral_add hc_i ht_i
    have hadd2 := integral_add (hc_i.add ht_i) hlw_i
    change ∫ p, ((G.cost p.1 p.2 μStar +
        G.discount * ∫ y, VStar y ∂(G.transition p.1 p.2 μStar : Measure X)) +
        τ * Real.log (w p)) ∂(νStar : Measure (X × A)) = _ at hsum
    have hcm1 := integral_const_mul G.discount
      (fun p : X × A ↦ ∫ y, VStar y ∂(G.transition p.1 p.2 μStar : Measure X))
      (μ := (νStar : Measure (X × A)))
    have hcm2 := integral_const_mul τ (fun p : X × A ↦ Real.log (w p))
      (μ := (νStar : Measure (X × A)))
    have hocc_V := hocc VStar
    dsimp only [Pi.add_apply] at hadd1 hadd2
    linarith
  have hrep_le : ∀ x : X, representativeValue G μStar x ≤ VStar x := by
    intro x
    have hcomp (u v : C(X, ℝ)) (huv : ∀ x, u x ≤ v x) (x : X) :
        bellmanOp G μStar u x ≤ softBellmanOp G μStar ρ hτ v x := by
      have hpoint (a : A) :
          Real.exp (-(bellmanQ G μStar v x a) / τ) ≤
            Real.exp (-(bellmanOp G μStar u x) / τ) := by
        refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hτ.le)
        have h1 : bellmanOp G μStar u x ≤ bellmanQ G μStar u x a :=
          bellmanOp_le_bellmanQ G μStar u x a
        have h2 : bellmanQ G μStar u x a ≤ bellmanQ G μStar v x a := by
          simp only [bellmanQ]
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ G.discount_nonneg)
          refine integral_mono
            (u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            huv
        linarith
      have hZ_le : softZ G μStar ρ τ v x ≤ Real.exp (-(bellmanOp G μStar u x) / τ) := by
        have hint : Integrable (fun a ↦ Real.exp (-(bellmanQ G μStar v x a) / τ))
            (ρ : Measure A) :=
          (Real.continuous_exp.comp
            ((Continuous.neg (continuous_bellmanQ_action G μStar v x)).div_const τ)
            ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        calc softZ G μStar ρ τ v x
            ≤ ∫ _a : A, Real.exp (-(bellmanOp G μStar u x) / τ) ∂(ρ : Measure A) :=
              integral_mono hint (integrable_const _) hpoint
          _ = Real.exp (-(bellmanOp G μStar u x) / τ) := by simp
      obtain ⟨m, _, hm, hbd⟩ := softZ_bounds G μStar ρ hτ v
      have hlog := Real.log_le_log (hm.trans_le (hbd x).1) hZ_le
      rw [Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hτ.le
      have hτne : τ ≠ 0 := hτ.ne'
      have heq : τ * (-(bellmanOp G μStar u x) / τ) = -bellmanOp G μStar u x := by
        field_simp
      simp only [softBellmanOp, ContinuousMap.coe_mk]
      linarith
    have hpt (n : ℕ) (x : X) :
        ((bellmanOp G μStar)^[n] VStar) x ≤ VStar x := by
      induction n generalizing x with
      | zero => exact le_rfl
      | succ n ih =>
          rw [Function.iterate_succ_apply']
          calc bellmanOp G μStar ((bellmanOp G μStar)^[n] VStar) x
              ≤ softBellmanOp G μStar ρ hτ VStar x :=
                hcomp ((bellmanOp G μStar)^[n] VStar) VStar ih x
            _ = VStar x := congrFun (congrArg DFunLike.coe hVfix) x
    have htend := (bellmanOp_contracting G μStar).tendsto_iterate_fixedPoint VStar
    have htend_x : Tendsto (fun n ↦ ((bellmanOp G μStar)^[n] VStar) x) atTop
        (𝓝 (representativeValue G μStar x)) :=
      (continuous_eval_const x).continuousAt.tendsto.comp htend
    exact le_of_tendsto htend_x (Filter.Eventually.of_forall fun n ↦ hpt n x)
  refine ⟨μStar, νStar, VStar, hVfix, hμStar.symm, hocc, hkl_nonneg, hcost_eq, hrep_le, ?_⟩
  intro ν' hν'
  have hge := occupancy_cost_ge_representativeValue G μStar hν'
  have hτ_kl : 0 ≤ τ * ∫ p, Real.log (w p) ∂(νStar : Measure (X × A)) :=
    mul_nonneg hτ.le hkl_nonneg
  have hV_int : Integrable (fun x ↦ VStar x) (G.init : Measure X) :=
    VStar.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrep_int : Integrable (fun x ↦ representativeValue G μStar x) (G.init : Measure X) :=
    (representativeValue G μStar).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hV_int hrep_int]
  linarith

/-- **Vanishing-temperature convergence of compact Polish soft-Bellman MFEs to exact unregularized
`IsContinuousMFGEquilibrium` (`20.15`, `[glicksberg1952]`).**
Let `G : ContinuousStateMFG X A` on compact Polish spaces `(X, A)` and let
`ρ : ProbabilityMeasure A`
have full topological support (`(ρ : Measure A).IsOpenPosMeasure`). For ANY sequence `τ_n → 0⁺`
and ANY sequence `(μ_n, ν_n, V_n)` of `τ_n`-soft-Bellman equilibria satisfying consistency,
discounted occupancy, and `∫ G.cost dν_n ≤ (1 - γ) ∫ V_n dG.init`, the sequence `(μ_n, ν_n)`
admits a weakly convergent subsequence converging to an exact unregularized mean-field equilibrium
`IsContinuousMFGEquilibrium G μ* ν*`.

This differs from `[glicksberg1952]` by establishing exact weak convergence of continuous Gibbs
soft-Bellman equilibria on compact Polish spaces under vanishing temperature `τ_n → 0⁺`. -/
@[main_result, cite glicksberg1952
    "Vanishing-temperature convergence of continuous Polish soft-Bellman MFEs"
    (relation := adapted),
  convergence (problem := regularized) (algorithm := smoothBestResponse) (mode := subsequential)
    (rate := "weak subsequential convergence as τ_n → 0⁺")]
theorem vanishing_continuous_soft_bellman_converges (G : ContinuousStateMFG X A)
    (ρ : ProbabilityMeasure A) (hρ : (ρ : Measure A).IsOpenPosMeasure)
    {τ : ℕ → ℝ} (hτ_pos : ∀ n, 0 < τ n) (hτ_zero : Tendsto τ atTop (𝓝 0))
    (μ : ℕ → ProbabilityMeasure X) (ν : ℕ → ProbabilityMeasure (X × A)) (V : ℕ → C(X, ℝ))
    (hV : ∀ n, softBellmanOp G (μ n) ρ (hτ_pos n) (V n) = V n)
    (hmarg : ∀ n, marginalX (ν n) = μ n)
    (hocc : ∀ n, IsDiscountedOccupancy G (μ n) (ν n))
    (hcost : ∀ n, ∫ p, G.cost p.1 p.2 (μ n) ∂(ν n : Measure (X × A)) ≤
      (1 - G.discount) * ∫ x, V n x ∂(G.init : Measure X)) :
    ∃ (φ : ℕ → ℕ) (μStar : ProbabilityMeasure X) (νStar : ProbabilityMeasure (X × A)),
      StrictMono φ ∧ Tendsto (fun k ↦ μ (φ k)) atTop (𝓝 μStar) ∧
      Tendsto (fun k ↦ ν (φ k)) atTop (𝓝 νStar) ∧ IsContinuousMFGEquilibrium G μStar νStar := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  let := TopologicalSpace.upgradeIsCompletelyMetrizable A
  obtain ⟨νStar, _, φ, hφ, hν_lim⟩ := isCompact_univ.tendsto_subseq (x := ν) fun _ ↦ mem_univ _
  let μStar : ProbabilityMeasure X := marginalX νStar
  have hμ_lim : Tendsto (fun k ↦ μ (φ k)) atTop (𝓝 μStar) := by
    have heq : (fun k ↦ μ (φ k)) = fun k ↦ marginalX (ν (φ k)) := funext fun k ↦ (hmarg _).symm
    rw [heq]
    exact (continuous_marginalX.tendsto νStar).comp hν_lim
  have hocc_lim : IsDiscountedOccupancy G μStar νStar := by
    change (μStar, νStar) ∈ {p : ProbabilityMeasure X × ProbabilityMeasure (X × A) |
      IsDiscountedOccupancy G p.1 p.2}
    exact (occupancy_closedGraph G).mem_of_tendsto (hμ_lim.prodMk_nhds hν_lim)
      (Filter.Eventually.of_forall fun k ↦ hocc (φ k))
  have h1g : 0 < 1 - G.discount := sub_pos.mpr G.discount_lt_one
  have hcost_lim : Tendsto (fun k ↦ ∫ p, G.cost p.1 p.2 (μ (φ k)) ∂(ν (φ k) : Measure (X × A)))
      atTop (𝓝 (∫ p, G.cost p.1 p.2 μStar ∂(νStar : Measure (X × A)))) :=
    ((continuous_cost_integral G).tendsto (μStar, νStar)).comp (hμ_lim.prodMk_nhds hν_lim)
  let VStar := representativeValue G μStar
  let Qfunc : ProbabilityMeasure X → C(X × A, ℝ) := fun μ' ↦
    ⟨fun p ↦ bellmanQ G μ' VStar p.1 p.2,
      (bellmanQ_continuous G).comp
        (((continuous_fst.prodMk continuous_const).prodMk continuous_const).prodMk
          continuous_snd)⟩
  have hQfunc_cont : Continuous Qfunc := by
    refine continuous_eval_sup_of_compact (F := fun μ' (p : X × A) ↦ bellmanQ G μ' VStar p.1 p.2) ?_
    exact (bellmanQ_continuous G).comp
      ((((continuous_fst.comp continuous_snd).prodMk continuous_fst).prodMk continuous_const).prodMk
        (continuous_snd.comp continuous_snd))
  have hQ_tend : Tendsto (fun k ↦ dist (Qfunc (μ (φ k))) (Qfunc μStar)) atTop (𝓝 0) := by
    simpa using ((hQfunc_cont.tendsto μStar).comp hμ_lim).dist
      (tendsto_const_nhds (x := Qfunc μStar))
  have hbell_dist_lim : Tendsto (fun k ↦ dist (V (φ k)) VStar) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let ε' : ℝ := ε * (1 - G.discount) / 4
    have hε' : 0 < ε' := by positivity
    have hQ_joint_cont : Continuous fun p : X × A ↦ bellmanQ G μStar VStar p.1 p.2 :=
      (Qfunc μStar).continuous
    have hdiff_cont : Continuous fun p : X × A ↦ bellmanQ G μStar VStar p.1 p.2 - VStar p.1 :=
      hQ_joint_cont.sub (VStar.continuous.comp continuous_fst)
    have hex_nbhd : ∀ x₀ : X, ∃ U : Set X, ∃ W : Set A,
        IsOpen U ∧ x₀ ∈ U ∧ IsOpen W ∧ W.Nonempty ∧
          ∀ x ∈ U, ∀ a ∈ W, bellmanQ G μStar VStar x a - VStar x < ε' := by
      intro x₀
      obtain ⟨aMin, _, haMin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
        (continuous_bellmanQ_action G μStar VStar x₀).continuousOn
      have hV_eq_min : VStar x₀ = bellmanQ G μStar VStar x₀ aMin := by
        have heq : VStar x₀ = bellmanOp G μStar VStar x₀ :=
          congrFun (congrArg DFunLike.coe (representativeValue_bellman_eq G μStar).symm) x₀
        rw [heq]
        exact le_antisymm (bellmanOp_le_bellmanQ G μStar VStar x₀ aMin)
          (le_ciInf fun a ↦ haMin (mem_univ a))
      have hmem : {p : X × A | bellmanQ G μStar VStar p.1 p.2 - VStar p.1 < ε'} ∈
          𝓝 (x₀, aMin) := by
        refine (isOpen_lt hdiff_cont continuous_const).mem_nhds ?_
        simp only [mem_ofPred_eq, ← hV_eq_min, sub_self]
        exact hε'
      obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp hmem
      obtain ⟨U', hU'_sub, hU'_open, hx₀U'⟩ := mem_nhds_iff.mp hU
      obtain ⟨W', hW'_sub, hW'_open, haW'⟩ := mem_nhds_iff.mp hW
      refine ⟨U', W', hU'_open, hx₀U', hW'_open, ⟨aMin, haW'⟩, fun x hx a ha ↦ ?_⟩
      exact hUW (Set.mk_mem_prod (hU'_sub hx) (hW'_sub ha))
    choose U W hU_open hxU hW_open hW_ne hUW using hex_nbhd
    obtain ⟨sX, hsX⟩ := isCompact_univ.elim_finite_subcover U hU_open
      fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxU x⟩
    have hsX_ne : sX.Nonempty := by
      obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
      obtain ⟨x₁, hx₁, _⟩ := Set.mem_iUnion₂.mp (hsX (mem_univ x₀))
      exact ⟨x₁, hx₁⟩
    have hball_pos : ∀ x₁ ∈ sX, 0 < ((ρ : Measure A) (W x₁)).toReal := fun x₁ _ ↦ by
      have hp : 0 < (ρ : Measure A) (W x₁) := (hW_open x₁).measure_pos (ρ : Measure A) (hW_ne x₁)
      exact ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
    let mA : ℝ := sX.inf' hsX_ne fun x₁ ↦ ((ρ : Measure A) (W x₁)).toReal
    have hmA_pos : 0 < mA := (Finset.lt_inf'_iff hsX_ne).2 fun x₁ hx₁ ↦ hball_pos x₁ hx₁
    have hmA_le1 : mA ≤ 1 := by
      obtain ⟨x₁, hx₁⟩ := hsX_ne
      calc mA ≤ ((ρ : Measure A) (W x₁)).toReal := Finset.inf'_le _ hx₁
        _ ≤ ((ρ : Measure A) Set.univ).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
        _ = 1 := by simp
    have hlog_neg : 0 ≤ -Real.log mA := neg_nonneg.mpr (Real.log_nonpos hmA_pos.le hmA_le1)
    have h_soft_close (k : ℕ) :
        dist (softBellmanOp G μStar ρ (hτ_pos (φ k)) VStar) VStar ≤
          ε' + τ (φ k) * (-Real.log mA) := by
      rw [ContinuousMap.dist_le (add_nonneg hε'.le (mul_nonneg (hτ_pos (φ k)).le hlog_neg))]
      intro x
      rw [Real.dist_eq, abs_le]
      have hlo : VStar x ≤ softBellmanOp G μStar ρ (hτ_pos (φ k)) VStar x := by
        have hpoint (a : A) :
            Real.exp (-(bellmanQ G μStar VStar x a) / τ (φ k)) ≤
              Real.exp (-(VStar x) / τ (φ k)) := by
          refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (hτ_pos (φ k)).le)
          have := representativeValue_le_bellmanQ G μStar x a
          linarith
        have hZ_le : softZ G μStar ρ (τ (φ k)) VStar x ≤ Real.exp (-(VStar x) / τ (φ k)) := by
          have hint : Integrable (fun a ↦ Real.exp (-(bellmanQ G μStar VStar x a) / τ (φ k)))
              (ρ : Measure A) :=
            (Real.continuous_exp.comp
              ((Continuous.neg (continuous_bellmanQ_action G μStar VStar x)).div_const (τ (φ k)))
              ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          calc softZ G μStar ρ (τ (φ k)) VStar x
              ≤ ∫ _a : A, Real.exp (-(VStar x) / τ (φ k)) ∂(ρ : Measure A) :=
                integral_mono hint (integrable_const _) hpoint
            _ = Real.exp (-(VStar x) / τ (φ k)) := by simp
        obtain ⟨m, _, hm, hbd⟩ := softZ_bounds G μStar ρ (hτ_pos (φ k)) VStar
        have hlog := Real.log_le_log (hm.trans_le (hbd x).1) hZ_le
        rw [Real.log_exp] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (hτ_pos (φ k)).le
        have hτne : τ (φ k) ≠ 0 := (hτ_pos (φ k)).ne'
        have heq : τ (φ k) * (-(VStar x) / τ (φ k)) = -VStar x := by field_simp
        simp only [softBellmanOp, ContinuousMap.coe_mk]
        linarith
      have hhi : softBellmanOp G μStar ρ (hτ_pos (φ k)) VStar x ≤
          VStar x + ε' + τ (φ k) * (-Real.log mA) := by
        obtain ⟨x₁, hx₁_s, hx_U⟩ := Set.mem_iUnion₂.mp (hsX (mem_univ x))
        have hsub : ∀ a ∈ W x₁, bellmanQ G μStar VStar x a ≤ VStar x + ε' := fun a ha ↦ by
          linarith [hUW x₁ x hx_U a ha]
        have hZ_ge : mA * Real.exp (-(VStar x + ε') / τ (φ k)) ≤
            softZ G μStar ρ (τ (φ k)) VStar x := by
          have hU_m : MeasurableSet (W x₁) := (hW_open x₁).measurableSet
          let g : A → ℝ :=
            Set.indicator (W x₁) (fun _ ↦ Real.exp (-(VStar x + ε') / τ (φ k)))
          have hg_int : Integrable g (ρ : Measure A) := (integrable_const _).indicator hU_m
          have hint : Integrable (fun a ↦ Real.exp (-(bellmanQ G μStar VStar x a) / τ (φ k)))
              (ρ : Measure A) :=
            (Real.continuous_exp.comp
              ((Continuous.neg (continuous_bellmanQ_action G μStar VStar x)).div_const (τ (φ k)))
              ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hle_ind : ∀ a, g a ≤ Real.exp (-(bellmanQ G μStar VStar x a) / τ (φ k)) := fun a ↦ by
            by_cases ha : a ∈ W x₁
            · simp only [g, Set.indicator_of_mem ha]
              exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
                (neg_le_neg (hsub a ha)) (hτ_pos (φ k)).le)
            · simp only [g, Set.indicator_of_notMem ha]
              exact (Real.exp_pos _).le
          calc mA * Real.exp (-(VStar x + ε') / τ (φ k))
              ≤ ((ρ : Measure A) (W x₁)).toReal * Real.exp (-(VStar x + ε') / τ (φ k)) :=
                mul_le_mul_of_nonneg_right (Finset.inf'_le _ hx₁_s) (Real.exp_pos _).le
            _ = ∫ a, g a ∂(ρ : Measure A) := by
                simp only [g, integral_indicator hU_m, integral_const, smul_eq_mul,
                  Measure.real_def, Measure.restrict_apply MeasurableSet.univ, univ_inter]
            _ ≤ softZ G μStar ρ (τ (φ k)) VStar x := integral_mono hg_int hint hle_ind
        have hpos_m : 0 < mA * Real.exp (-(VStar x + ε') / τ (φ k)) :=
          mul_pos hmA_pos (Real.exp_pos _)
        have hlog := Real.log_le_log hpos_m hZ_ge
        rw [Real.log_mul hmA_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (hτ_pos (φ k)).le
        have hτne : τ (φ k) ≠ 0 := (hτ_pos (φ k)).ne'
        have heq : τ (φ k) * (Real.log mA + -(VStar x + ε') / τ (φ k)) =
            τ (φ k) * Real.log mA - (VStar x + ε') := by field_simp; ring
        simp only [softBellmanOp, ContinuousMap.coe_mk]
        linarith
      exact ⟨by linarith [mul_nonneg (hτ_pos (φ k)).le hlog_neg], by linarith⟩
    have hV_diff (k : ℕ) :
        dist (V (φ k)) VStar ≤ (1 - G.discount)⁻¹ *
          (dist (Qfunc (μ (φ k))) (Qfunc μStar) + (ε' + τ (φ k) * (-Real.log mA))) := by
      have hbell_mu : dist (softBellmanOp G (μ (φ k)) ρ (hτ_pos (φ k)) VStar)
          (softBellmanOp G μStar ρ (hτ_pos (φ k)) VStar) ≤
          dist (Qfunc (μ (φ k))) (Qfunc μStar) := by
        refine softBellmanOp_le_of_pointwise G (μ (φ k)) μStar ρ (hτ_pos (φ k)) VStar VStar
          dist_nonneg fun x a ↦ ?_
        have h := ContinuousMap.dist_apply_le_dist (x, a)
          (f := Qfunc (μ (φ k))) (g := Qfunc μStar)
        rw [Real.dist_eq] at h
        exact h
      have hcontr := softBellmanOp_dist_le G (μ (φ k)) ρ (hτ_pos (φ k)) (V (φ k)) VStar
      have htri1 := dist_triangle (softBellmanOp G (μ (φ k)) ρ (hτ_pos (φ k)) (V (φ k)))
        (softBellmanOp G (μ (φ k)) ρ (hτ_pos (φ k)) VStar) VStar
      have htri2 := dist_triangle (softBellmanOp G (μ (φ k)) ρ (hτ_pos (φ k)) VStar)
        (softBellmanOp G μStar ρ (hτ_pos (φ k)) VStar) VStar
      rw [hV (φ k)] at htri1 hcontr
      have hmul : (1 - G.discount) * dist (V (φ k)) VStar ≤
          dist (Qfunc (μ (φ k))) (Qfunc μStar) + (ε' + τ (φ k) * (-Real.log mA)) := by
        linarith [h_soft_close k]
      rw [le_inv_mul_iff₀ h1g]
      exact hmul
    have hτ_lim : Tendsto (fun k ↦ τ (φ k) * (-Real.log mA)) atTop (𝓝 0) := by
      simpa using (hτ_zero.comp hφ.tendsto_atTop).mul_const (-Real.log mA)
    rw [Metric.tendsto_atTop] at hQ_tend hτ_lim
    obtain ⟨K₁, hK₁⟩ := hQ_tend ε' hε'
    obtain ⟨K₂, hK₂⟩ := hτ_lim ε' hε'
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    have hq_k := hK₁ k ((le_max_left K₁ K₂).trans hk)
    have ht_k := hK₂ k ((le_max_right K₁ K₂).trans hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hq_k
    rw [Real.dist_eq, sub_zero] at ht_k
    have hthis : dist (Qfunc (μ (φ k))) (Qfunc μStar) + (ε' + τ (φ k) * (-Real.log mA)) <
        3 * ε' := by linarith [(abs_lt.mp ht_k).2]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    calc dist (V (φ k)) VStar
        ≤ (1 - G.discount)⁻¹ *
            (dist (Qfunc (μ (φ k))) (Qfunc μStar) + (ε' + τ (φ k) * (-Real.log mA))) :=
          hV_diff k
      _ < (1 - G.discount)⁻¹ * (3 * ε') :=
          mul_lt_mul_of_pos_left hthis (inv_pos.mpr h1g)
      _ = 3 / 4 * ε := by dsimp only [ε']; field_simp [h1g.ne']
      _ < ε := by linarith
  have hV_int_lim : Tendsto (fun k ↦ (1 - G.discount) * ∫ x, V (φ k) x ∂(G.init : Measure X))
      atTop (𝓝 ((1 - G.discount) * ∫ x, VStar x ∂(G.init : Measure X))) := by
    refine tendsto_const_nhds.mul ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.tendsto_atTop] at hbell_dist_lim
    obtain ⟨K, hK⟩ := hbell_dist_lim ε hε
    refine ⟨K, fun k hk ↦ ?_⟩
    have hdk := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hdk
    rw [Real.dist_eq]
    exact (abs_integral_sub_le_dist G.init (V (φ k)) VStar).trans_lt hdk
  have h_bellman_ineq :
      ∫ p, G.cost p.1 p.2 μStar ∂(νStar : Measure (X × A)) ≤
        (1 - G.discount) * ∫ x, VStar x ∂(G.init : Measure X) :=
    le_of_tendsto_of_tendsto hcost_lim hV_int_lim (Filter.Eventually.of_forall fun k ↦ hcost (φ k))
  refine ⟨φ, μStar, νStar, hφ, hμ_lim, hν_lim, ?_⟩
  exact (continuous_mfg_equilibrium_iff_bellman G μStar νStar).2 ⟨rfl, hocc_lim, h_bellman_ineq⟩

end ContinuousSoftBellman

end OptimizationDynamics.GeneralMFRL
