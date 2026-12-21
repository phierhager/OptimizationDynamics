/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.VI.Basic
public import OptimizationDynamics.DecisionProcess.General.PolicyIteration
public import OptimizationDynamics.Game.Stochastic.ZeroSumGeneralApprox
import OptimizationDynamics.Meta.Provenance

/-! # Separating exact and approximate solutions (`27.10`)

Formalizes exact vs `ε`-approximate solution predicates, residual certificates, stability bounds
as `ε → 0`, and explicit **strict separation witnesses** across three pillars:

1. **Banach variational inequalities (`vi_approx_solution_strict_separation`,
   `vi_approx_to_exact_stability_strongly_monotone`):**
   exact Stampacchia VI solutions are precisely the intersection of `ε`-approximate VI solutions
   over all `ε > 0`; on `[0, 1]` with `F x = x`, every `ε > 0` admits a strictly suboptimal
   `ε`-approximate solution; and under `μ`-strong monotonicity, every `ε`-approximate solution
   lies within `√(ε / μ)` of every exact solution.
2. **General measurable MDPs (`IsEpsOptimalPolicyBM`,
   `general_mdp_approx_optimal_iff_exact_at_zero`):**
   on arbitrary measurable state spaces `S` and Polish Borel action spaces `A`, exact optimality
   is the intersection of `ε`-optimality over `ε > 0`, residual bounds imply `ε`-optimality, and
   a concrete 1-state 2-action `GeneralMDP` exhibits an `ε`-optimal policy that is not exact for
   every `ε > 0`.
3. **General measurable zero-sum stochastic games (`general_zerosum_approx_saddle_separation`):**
   on arbitrary measurable `S` and compact metric Borel `A, B`, exact full-history saddle points
   are equivalent to `dynamicExploitability ≤ ε` for all `ε > 0`, and extracted stationary kernels
   achieve `dynamicExploitability ≤ ε` whenever `shapleyResidual v ≤ (1 - γ) ε / 2`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics.Separation

/-! ### 1. Exact vs `ε`-approximate variational inequality solutions -/

/-- **Exact vs `ε`-approximate VI separation (`27.10`).**
On any real normed space `E`: (a) every exact VI solution is `ε`-approximate for `ε ≥ 0`,
(b) exactness equals holding for every `ε > 0`, and (c) on `ℝ` with `F x = x` and `s = [0, 1]`,
every `ε > 0` admits an `ε`-approximate solution that fails exactness. -/
@[main_result, folklore]
theorem vi_approx_solution_strict_separation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → StrongDual ℝ E) (s : Set E) (x : E) :
    (∀ ε : ℝ, 0 ≤ ε → VI.IsVISolution F s x → VI.IsApproxVISolution ε F s x) ∧
    (VI.IsVISolution F s x ↔ ∀ ε : ℝ, 0 < ε → VI.IsApproxVISolution ε F s x) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ y : ℝ,
        VI.IsApproxVISolution ε (fun r : ℝ ↦ r • ContinuousLinearMap.id ℝ ℝ) (Icc 0 1) y ∧
        ¬ VI.IsVISolution (fun r : ℝ ↦ r • ContinuousLinearMap.id ℝ ℝ) (Icc 0 1) y) := by
  refine ⟨fun ε hε hx ↦ ⟨hx.1, fun y hy ↦ by linarith [hx.2 hy]⟩, ?_, fun ε hε ↦ ?_⟩
  · constructor
    · intro hx ε hε; exact ⟨hx.1, fun y hy ↦ by linarith [hx.2 hy]⟩
    · intro hall
      refine ⟨(hall 1 zero_lt_one).1, fun y hy ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      have hpos : 0 < -(F x (y - x)) / 2 := by linarith
      have := (hall (-(F x (y - x)) / 2) hpos).2 hy
      linarith
  · let y : ℝ := min ε 1 / 2
    have hy_pos : 0 < y := by
      have : 0 < min ε 1 := lt_min hε zero_lt_one
      dsimp only [y]; linarith
    have hy_le : y ≤ 1 := by
      have : min ε 1 ≤ 1 := min_le_right _ _
      dsimp only [y]; linarith
    refine ⟨y, ⟨⟨hy_pos.le, hy_le⟩, fun z hz ↦ ?_⟩, fun hex ↦ ?_⟩
    · simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      have hz_nn : 0 ≤ z := hz.1
      have hysq : y ^ 2 ≤ ε := by
        have hpos_m : 0 < min ε 1 := lt_min hε zero_lt_one
        have h1 : y ≤ min ε 1 := by dsimp only [y]; linarith
        have h2 : y ≤ 1 := hy_le
        have h3 : y ≤ ε := h1.trans (min_le_left _ _)
        nlinarith
      nlinarith
    · have h0 := hex.2 (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at h0
      nlinarith

/-- **Quantitative stability of `ε`-approximate VI solutions under strong monotonicity (`27.10`).**
On any real normed space `E`, if `F` is `μ`-strongly monotone (`μ > 0`) on `s`, every
`ε`-approximate VI solution `x` lies within `√(ε / μ)` of any exact VI solution `x*`, proving
convergence to the unique exact solution as `ε → 0`. -/
@[main_result, folklore]
theorem vi_approx_to_exact_stability_strongly_monotone
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ ε : ℝ} (hμ : 0 < μ)
    {F : E → StrongDual ℝ E} {s : Set E}
    (hsm : IsStronglyMonotoneOn μ F s)
    {xstar x : E} (hstar : VI.IsVISolution F s xstar) (hx : VI.IsApproxVISolution ε F s x) :
    ‖x - xstar‖ ≤ Real.sqrt (ε / μ) := by
  have h1 := hsm hx.1 hstar.1
  have h2 := hstar.2 hx.1
  have h3 := hx.2 hstar.1
  simp only [sub_apply] at h1
  have hneg : F x (x - xstar) = -F x (xstar - x) := by rw [← neg_sub xstar x, map_neg]
  have hsq : μ * ‖x - xstar‖ ^ 2 ≤ ε := by linarith
  have hdiv : ‖x - xstar‖ ^ 2 ≤ ε / μ := (le_div_iff₀' hμ).mpr hsq
  calc ‖x - xstar‖ = Real.sqrt (‖x - xstar‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (ε / μ) := Real.sqrt_le_sqrt hdiv

/-! ### 2. Exact vs `ε`-optimal stationary policies on general measurable MDPs -/

/-- A stationary Markov policy `κ : Kernel S A` is `ε`-optimal on `GeneralMDP S A` if its
expected discounted return exceeds the optimal value expectation by at most `ε` for every initial
probability measure `μ`. -/
def IsEpsOptimalPolicyBM {S A : Type*} [MeasurableSpace S] [TopologicalSpace A]
    [MeasurableSpace A] [BorelSpace A] [PolishSpace A]
    (M : GeneralMDP S A) (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (ε : ℝ) (κ : Kernel S A) [IsMarkovKernel κ] : Prop :=
  ∀ (μ : Measure S) [IsProbabilityMeasure μ],
    M.discountedReturn (GeneralMDP.stationaryPolicy κ) μ ≤
      ∫ s, M.optimalValueBM hcost_cont hker s ∂μ + ε

/-- **Exact vs `ε`-optimal policy separation on general measurable MDPs (`27.10`).**
On any `GeneralMDP S A` (arbitrary measurable `S`, Polish Borel `A`):
(a) exact optimality equals `IsEpsOptimalPolicyBM ε κ` for every `ε > 0`;
(b) a `v` with policy residual `‖T_κ v - v‖ ≤ (1 - γ) δ` and optimality residual
`‖T v - v‖ ≤ (1 - γ) δ` certifies `2 δ`-optimality of `κ`;
(c) a concrete 1-state 2-action `GeneralMDP` exhibits, for every `ε > 0`, an `ε`-optimal
stationary policy that is strictly suboptimal. This differs from [puterman1994], Theorem 6.2.10,
by pairing residual-based `ε`-optimality with a strict non-exactness witness. -/
@[main_result, cite puterman1994 "Theorem 6.2.10" (relation := adapted)]
theorem general_mdp_approx_optimal_iff_exact_at_zero {S A : Type*}
    [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [PolishSpace A]
    (M : GeneralMDP S A) (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (κ : Kernel S A) [IsMarkovKernel κ] :
    (IsEpsOptimalPolicyBM M hcost_cont hker 0 κ ↔
      ∀ ε : ℝ, 0 < ε → IsEpsOptimalPolicyBM M hcost_cont hker ε κ) ∧
    (∀ (v : BoundedMeasurable S) (δ : ℝ),
      ‖M.policyOperatorBM κ v - v‖ ≤ (1 - (M.discount : ℝ)) * δ →
      ‖M.bellmanOperatorBM hcost_cont hker v - v‖ ≤ (1 - (M.discount : ℝ)) * δ →
      IsEpsOptimalPolicyBM M hcost_cont hker (2 * δ) κ) ∧
    (∃ (M₀ : GeneralMDP Unit Bool) (hc₀ : ∀ s, Continuous (M₀.cost s))
      (hk₀ : M₀.SetwiseContinuousInAction),
      ∀ ε : ℝ, 0 < ε →
        ∃ (κ₀ : Kernel Unit Bool) (_ : IsMarkovKernel κ₀),
          IsEpsOptimalPolicyBM M₀ hc₀ hk₀ ε κ₀ ∧
          ¬ IsEpsOptimalPolicyBM M₀ hc₀ hk₀ 0 κ₀) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h0 ε hε μ _
      linarith [h0 μ]
    · intro hall μ _
      by_contra hlt
      push Not at hlt
      set gap := M.discountedReturn (GeneralMDP.stationaryPolicy κ) μ -
        (∫ s, M.optimalValueBM hcost_cont hker s ∂μ + 0)
      have hpos : 0 < gap / 2 := by linarith
      have := hall (gap / 2) hpos μ
      linarith
  · intro v δ hresκ hres μ _
    have h1 : ‖v - M.policyValueBM κ‖ ≤ δ := by
      have hb := (M.policyOperatorBM_contracting κ).aposteriori_dist_iterate_fixedPoint_le v 0
      rw [dist_eq_norm, dist_eq_norm] at hb
      have hb' : ‖v - M.policyValueBM κ‖ ≤
          ‖M.policyOperatorBM κ v - v‖ / (1 - (M.discount : ℝ)) := by
        simpa only [Function.iterate_zero_apply, Nat.zero_add, Function.iterate_one,
          GeneralMDP.policyValueBM, norm_sub_rev v] using hb
      exact hb'.trans ((div_le_iff₀' M.one_sub_discount_pos).mpr hresκ)
    have h2 : ‖v - M.optimalValueBM hcost_cont hker‖ ≤ δ := by
      have hb := (M.bellmanOperatorBM_contracting hcost_cont hker
        ).aposteriori_dist_iterate_fixedPoint_le v 0
      rw [dist_eq_norm, dist_eq_norm] at hb
      have hb' : ‖v - M.optimalValueBM hcost_cont hker‖ ≤
          ‖M.bellmanOperatorBM hcost_cont hker v - v‖ / (1 - (M.discount : ℝ)) := by
        simpa only [Function.iterate_zero_apply, Nat.zero_add, Function.iterate_one,
          GeneralMDP.optimalValueBM, norm_sub_rev v] using hb
      exact hb'.trans ((div_le_iff₀' M.one_sub_discount_pos).mpr hres)
    have hdiff : ∀ s, M.policyValueBM κ s ≤ M.optimalValueBM hcost_cont hker s + 2 * δ := by
      intro s
      have ha : |v s - M.policyValueBM κ s| ≤ δ :=
        ((v - M.policyValueBM κ).abs_apply_le_norm s).trans h1
      have hb : |v s - M.optimalValueBM hcost_cont hker s| ≤ δ :=
        ((v - M.optimalValueBM hcost_cont hker).abs_apply_le_norm s).trans h2
      linarith [(abs_le.mp ha).1, (abs_le.mp hb).2]
    rw [M.discountedReturn_stationary_eq_integral_policyValueBM κ μ]
    calc ∫ s, M.policyValueBM κ s ∂μ
        ≤ ∫ s, (M.optimalValueBM hcost_cont hker s + 2 * δ) ∂μ :=
          integral_mono ((M.policyValueBM κ).integrable μ)
            (((M.optimalValueBM hcost_cont hker).integrable μ).add (integrable_const _)) hdiff
      _ = ∫ s, M.optimalValueBM hcost_cont hker s ∂μ + 2 * δ := by
          rw [integral_add ((M.optimalValueBM hcost_cont hker).integrable μ) (integrable_const _),
            integral_const]
          simp
  · let P₀ : ControlledMarkovProcess Unit Bool :=
      { transition := Kernel.deterministic (fun _ ↦ ()) measurable_const
        isMarkov_transition := inferInstance }
    let M₀ : GeneralMDP Unit Bool :=
      GeneralMDP.ofCompactAction P₀ (fun _ b ↦ if b then (1 : ℝ) else 0)
        (measurable_of_countable (fun p : Unit × Bool ↦ if p.2 then (1 : ℝ) else 0))
        ⟨1, fun _ b ↦ by cases b <;> norm_num⟩
        ⟨1 / 2, by norm_num⟩ (by change (1 / 2 : ℝ) < 1; norm_num)
    have hc₀ : ∀ s, Continuous (M₀.cost s) := fun _ ↦ continuous_of_discreteTopology
    have hk₀ : M₀.SetwiseContinuousInAction := fun _ _ ↦ continuous_of_discreteTopology
    have hvstar0 : M₀.optimalValueBM hc₀ hk₀ = 0 := by
      symm
      refine (M₀.bellmanOperatorBM_contracting hc₀ hk₀).fixedPoint_unique ?_
      ext s
      change ParametricOptimization.minimumValue M₀.admissible
        (Function.uncurry (M₀.actionValue 0)) s = 0
      have hval : ∀ b : Bool, M₀.actionValue 0 s b = if b then (1 : ℝ) else 0 := fun b ↦ by
        simp [GeneralMDP.actionValue, M₀, P₀, GeneralMDP.ofCompactAction]
      have hbd : BddBelow (M₀.actionValue 0 s '' Set.univ) :=
        ⟨0, by rintro _ ⟨b, _, rfl⟩; rw [hval b]; cases b <;> norm_num⟩
      exact le_antisymm
        (csInf_le hbd ⟨false, Set.mem_univ _, by simp [hval]⟩)
        (le_csInf ⟨0, false, Set.mem_univ _, by simp [hval]⟩
          (by
            rintro _ ⟨b, _, rfl⟩
            change 0 ≤ M₀.actionValue 0 s b
            rw [hval b]; cases b <;> norm_num))
    refine ⟨M₀, hc₀, hk₀, fun ε hε ↦ ?_⟩
    let p : ℝ := min 1 (ε / 2)
    have hp_pos : 0 < p := lt_min zero_lt_one (half_pos hε)
    have hp_le_one : p ≤ 1 := min_le_left _ _
    let ν : Measure Bool :=
      ENNReal.ofReal (1 - p) • Measure.dirac false + ENNReal.ofReal p • Measure.dirac true
    have hν_prob : IsProbabilityMeasure ν := ⟨by
      simp only [ν, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_add (by linarith) hp_pos.le,
        show (1 - p) + p = 1 by ring, ENNReal.ofReal_one]⟩
    let κ₀ : Kernel Unit Bool := Kernel.const Unit ν
    have hκ₀_mk : IsMarkovKernel κ₀ := ⟨fun _ ↦ hν_prob⟩
    have hval_κ₀ : M₀.policyValueBM κ₀ = BoundedMeasurable.const Unit (2 * p) := by
      symm
      refine M₀.policyValueBM_unique κ₀ ?_
      ext s
      rw [GeneralMDP.policyOperatorBM_apply]
      have hcost : ∀ b : Bool, M₀.actionValue (BoundedMeasurable.const Unit (2 * p)) s b =
          (if b then (1 : ℝ) else 0) + (1 / 2 : ℝ) * (2 * p) := fun b ↦ by
        simp only [GeneralMDP.actionValue, M₀, P₀, GeneralMDP.ofCompactAction,
          Kernel.deterministic_apply, BoundedMeasurable.const_apply, integral_dirac]
        rfl
      change ∫ b, M₀.actionValue (BoundedMeasurable.const Unit (2 * p)) s b ∂ν = 2 * p
      simp_rw [hcost]
      have hi_f : Integrable (fun b : Bool ↦ (if b then (1 : ℝ) else 0) + (1 / 2 : ℝ) * (2 * p))
          (Measure.dirac false) := integrable_dirac (by exact enorm_lt_top)
      have hi_t : Integrable (fun b : Bool ↦ (if b then (1 : ℝ) else 0) + (1 / 2 : ℝ) * (2 * p))
          (Measure.dirac true) := integrable_dirac (by exact enorm_lt_top)
      rw [integral_add_measure
        (hi_f.smul_measure ENNReal.ofReal_lt_top.ne)
        (hi_t.smul_measure ENNReal.ofReal_lt_top.ne),
        integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac,
        ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hp_pos.le]
      simp [smul_eq_mul]; ring
    refine ⟨κ₀, hκ₀_mk, fun μ _ ↦ ?_, fun h0 ↦ ?_⟩
    · rw [M₀.discountedReturn_stationary_eq_integral_policyValueBM κ₀ μ, hval_κ₀, hvstar0]
      simp only [BoundedMeasurable.const_apply, BoundedMeasurable.zero_apply, integral_const]
      have : p ≤ ε / 2 := min_le_right _ _
      simp [measureReal_def]; linarith
    · have := h0 (Measure.dirac ())
      rw [M₀.discountedReturn_stationary_eq_integral_policyValueBM κ₀ (Measure.dirac ()),
        hval_κ₀, hvstar0] at this
      simp at this
      linarith

/-! ### 3. Exact vs `ε`-saddle separation on general zero-sum stochastic games -/

/-- **Exact vs `ε`-saddle separation on general zero-sum stochastic games (`27.10`).**
On any `GeneralZeroSumGame S A B` (arbitrary measurable `S`, compact metric Borel `A, B`):
(a) a full-history profile `(σ, τ)` is an exact saddle point iff `dynamicExploitability σ τ μ₀ ≤ ε`
for every `ε > 0`;
(b) for any `v : BoundedMeasurable S` with `shapleyResidual v ≤ (1 - γ) ε / 2`, the extracted
stationary kernels `(minimizingKernelAt v, maximizingKernelAt v)` achieve
`dynamicExploitability ≤ ε`. This differs from [shapley1953] by expressing approximate Nash
separation via the full-history dynamic exploitability functional. -/
@[main_result, cite shapley1953 "Stochastic games" (relation := adapted)]
theorem general_zerosum_approx_saddle_separation
    {S A B : Type*} [MeasurableSpace S]
    [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
    (G : GeneralZeroSumGame S A B) (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    (∀ (σ : GeneralZeroSumGame.HistoryStrategy S A B A)
       (τ : GeneralZeroSumGame.HistoryStrategy S A B B),
      IsSaddlePointOn Set.univ Set.univ (fun s t ↦ G.historyValue s t μ₀) σ τ ↔
        ∀ ε : ℝ, 0 < ε → G.dynamicExploitability σ τ μ₀ ≤ ε) ∧
    (∀ (v : BoundedMeasurable S) (ε : ℝ),
      G.shapleyResidual v ≤ (1 - (G.jointModel.discount : ℝ)) * ε / 2 →
      G.dynamicExploitability
        (GeneralZeroSumGame.stationaryHistoryStrategy (G.minimizingKernelAt v))
        (GeneralZeroSumGame.stationaryHistoryStrategy (G.maximizingKernelAt v)) μ₀ ≤ ε) := by
  refine ⟨fun σ τ ↦ ?_, fun v ε hres ↦ ?_⟩
  · rw [← G.dynamic_exploitability_eq_zero_iff σ τ μ₀]
    have hnn := G.dynamicExploitability_nonneg σ τ μ₀
    constructor
    · intro hz ε hε; rw [hz]; exact hε.le
    · intro hall
      refine le_antisymm ?_ hnn
      by_contra hpos
      push Not at hpos
      have := hall (G.dynamicExploitability σ τ μ₀ / 2) (half_pos hpos)
      linarith
  · have h1 := G.dynamic_exploitability_le_residual v μ₀
    have hpos : 0 < 1 - (G.jointModel.discount : ℝ) := G.jointModel.one_sub_discount_pos
    have h2 : 2 * G.shapleyResidual v / (1 - (G.jointModel.discount : ℝ)) ≤ ε := by
      rw [div_le_iff₀ hpos]; linarith
    exact h1.trans h2

end OptimizationDynamics.Separation
