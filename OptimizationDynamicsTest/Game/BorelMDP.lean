/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.BorelMDP
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import OptimizationDynamics.Meta.Provenance

/-! # Tests for General-State Discounted Borel MDPs

Instantiates a genuine **continuous-state 1D discounted stochastic control MDP** on
`S = ℝ`, compact action space `A = [-1, 1]`, symmetric random Markov kernel
`Q(s, a) = (1/2) δ_{s + a + 1} + (1/2) δ_{s + a - 1}`, bounded continuous reward
`r(s, a) = -min (s²) 4 - (1/2) a²`, and discount `β = 1/2`, verifying:
- `FellerMDP` construction & `bellmanBCF_contracting` (`ContractingWith (1/2)`),
- unique continuous optimal value function `v* : ℝ →ᵇ ℝ` (`optimalValueBCF_fixed`),
- geometric value iteration `‖T^[n] 0 - v*‖ ≤ (1/2)^n * ‖v*‖`,
- existence of a Borel-measurable optimal stationary policy `f* : ℝ → [-1, 1]`,
- nonpositivity `v*(s) ≤ 0` everywhere on `ℝ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BoundedContinuousFunction
open OptimizationDynamics.Game.Stochastic

/-- Compact action space `A = [-1, 1]`. -/
abbrev UnitAction : Type := Icc (-1 : ℝ) 1

instance : Nonempty UnitAction := ⟨⟨0, by norm_num, by norm_num⟩⟩

/-- Symmetric 2-point random transition kernel on `ℝ`:
`Q(s, a) = (1/2) • δ_{s + a + 1} + (1/2) • δ_{s + a - 1}`. -/
def symStepKernel : Kernel (ℝ × UnitAction) ℝ where
  toFun p := (1 / 2 : ℝ≥0∞) • Measure.dirac (p.1 + p.2.1 + 1) +
             (1 / 2 : ℝ≥0∞) • Measure.dirac (p.1 + p.2.1 - 1)
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    have h1 : Measurable (fun p : ℝ × UnitAction ↦ p.1 + p.2.1 + 1) :=
      (measurable_fst.add (measurable_subtype_coe.comp measurable_snd)).add measurable_const
    have h2 : Measurable (fun p : ℝ × UnitAction ↦ p.1 + p.2.1 - 1) :=
      (measurable_fst.add (measurable_subtype_coe.comp measurable_snd)).sub measurable_const
    have hm1 : Measurable (fun p : ℝ × UnitAction ↦ Measure.dirac (p.1 + p.2.1 + 1) s) :=
      (Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp h1)
    have hm2 : Measurable (fun p : ℝ × UnitAction ↦ Measure.dirac (p.1 + p.2.1 - 1) s) :=
      (Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp h2)
    have hsum : Measurable (fun p : ℝ × UnitAction ↦
        (1 / 2 : ℝ≥0∞) * Measure.dirac (p.1 + p.2.1 + 1) s +
        (1 / 2 : ℝ≥0∞) * Measure.dirac (p.1 + p.2.1 - 1) s) :=
      (hm1.const_mul (1 / 2 : ℝ≥0∞)).add (hm2.const_mul (1 / 2 : ℝ≥0∞))
    have heq : (fun p : ℝ × UnitAction ↦
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (p.1 + p.2.1 + 1) +
         (1 / 2 : ℝ≥0∞) • Measure.dirac (p.1 + p.2.1 - 1)) s) =
        fun p : ℝ × UnitAction ↦
          (1 / 2 : ℝ≥0∞) * Measure.dirac (p.1 + p.2.1 + 1) s +
          (1 / 2 : ℝ≥0∞) * Measure.dirac (p.1 + p.2.1 - 1) s :=
      funext fun p ↦ by
        simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq]; exact hsum

instance : IsMarkovKernel symStepKernel := ⟨fun p ↦ ⟨by
  simp only [symStepKernel, Kernel.coe_mk, Measure.coe_add, Measure.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  norm_num [ENNReal.inv_two_add_inv_two]⟩⟩

lemma integral_symStepKernel (f : ℝ → ℝ) (p : ℝ × UnitAction) :
    ∫ s', f s' ∂(symStepKernel p) =
      (1 / 2 : ℝ) * f (p.1 + p.2.1 + 1) + (1 / 2 : ℝ) * f (p.1 + p.2.1 - 1) := by
  change ∫ s', f s' ∂((1 / 2 : ℝ≥0∞) • Measure.dirac (p.1 + p.2.1 + 1) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (p.1 + p.2.1 - 1)) = _
  rw [integral_add_measure
    (integrable_dirac (by simp) |>.smul_measure (by simp))
    (integrable_dirac (by simp) |>.smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp

/-- Concrete continuous-state discounted Feller MDP on `ℝ × [-1, 1]`. -/
def invFellerMDP : FellerMDP ℝ UnitAction where
  Q := symStepKernel
  isMarkov := inferInstance
  reward p := -min (p.1 ^ 2) 4 - (1 / 2 : ℝ) * p.2.1 ^ 2
  R := 5
  hR := by norm_num
  reward_bdd p := by
    have h1 : 0 ≤ min (p.1 ^ 2) 4 := le_min (sq_nonneg _) (by norm_num)
    have h2 : min (p.1 ^ 2) 4 ≤ 4 := min_le_right _ _
    have h3 : 0 ≤ p.2.1 ^ 2 := sq_nonneg _
    have h4 : p.2.1 ^ 2 ≤ 1 := by
      have := p.2.2; nlinarith [this.1, this.2]
    rw [abs_le]; constructor <;> linarith
  reward_cont := by
    have hc1 : Continuous (fun p : ℝ × UnitAction ↦ min (p.1 ^ 2) 4) :=
      (continuous_fst.pow 2).min continuous_const
    have hc2 : Continuous (fun p : ℝ × UnitAction ↦ p.2.1 ^ 2) :=
      (continuous_subtype_val.comp continuous_snd).pow 2
    exact hc1.neg.sub (continuous_const.mul hc2)
  feller v := by
    have heq : (fun p : ℝ × UnitAction ↦ ∫ s', v s' ∂(symStepKernel p)) =
        fun p ↦ (1 / 2 : ℝ) * v (p.1 + p.2.1 + 1) + (1 / 2 : ℝ) * v (p.1 + p.2.1 - 1) := by
      ext p; exact integral_symStepKernel v p
    rw [heq]
    have h1 : Continuous (fun p : ℝ × UnitAction ↦ p.1 + p.2.1 + 1) := by fun_prop
    have h2 : Continuous (fun p : ℝ × UnitAction ↦ p.1 + p.2.1 - 1) := by fun_prop
    exact (continuous_const.mul (v.continuous.comp h1)).add
      (continuous_const.mul (v.continuous.comp h2))
  β := 1 / 2
  hβ0 := by norm_num
  hβ1 := by norm_num

/-- Concrete Feller MDP optimal value, geometric convergence, Borel optimal policy, and `v* ≤ 0`. -/
example :
    (∀ n : ℕ, ‖(bellmanBCF invFellerMDP)^[n] 0 - optimalValueBCF invFellerMDP‖ ≤
      (1 / 2 : ℝ) ^ n * ‖optimalValueBCF invFellerMDP‖) ∧
    (∃ f : ℝ → UnitAction, Measurable f ∧
      ∀ s, qValF invFellerMDP (optimalValueBCF invFellerMDP) (s, f s) =
        optimalValueBCF invFellerMDP s) ∧
    (∀ s : ℝ, optimalValueBCF invFellerMDP s ≤ 0) := by
  refine ⟨fun n ↦ ?_, invFellerMDP.exists_optimal_stationary_policy, ?_⟩
  · have h := valueIterationBCF_geom_conv invFellerMDP 0 n
    rw [zero_sub, norm_neg] at h
    simpa only [show invFellerMDP.β = 1 / 2 from rfl] using h
  · have hle : ∀ n : ℕ, ∀ s : ℝ, (bellmanBCF invFellerMDP)^[n] 0 s ≤ 0 := by
      intro n
      induction n with
      | zero => intro _; exact le_rfl
      | succ n ih =>
        intro s
        rw [Function.iterate_succ_apply', bellmanBCF_apply]
        refine ciSup_le fun a ↦ ?_
        have hr : invFellerMDP.reward (s, a) ≤ 0 := by
          dsimp only [invFellerMDP]
          linarith [le_min (sq_nonneg s) (by norm_num : (0 : ℝ) ≤ 4), sq_nonneg a.1]
        have hi : ∫ s', (bellmanBCF invFellerMDP)^[n] 0 s' ∂(symStepKernel (s, a)) ≤ 0 := by
          rw [integral_symStepKernel]; linarith [ih (s + a.1 + 1), ih (s + a.1 - 1)]
        change invFellerMDP.reward (s, a) +
          (1 / 2 : ℝ) * ∫ s', (bellmanBCF invFellerMDP)^[n] 0 s' ∂(symStepKernel (s, a)) ≤ 0
        linarith
    intro s
    have ht := (bellmanBCF_contracting invFellerMDP).tendsto_iterate_fixedPoint 0
    have hpt : Filter.Tendsto (fun n ↦ (bellmanBCF invFellerMDP)^[n] 0 s) Filter.atTop
        (nhds (optimalValueBCF invFellerMDP s)) :=
      Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht ε hε
        exact ⟨N, fun n hn ↦ by
          rw [Real.dist_eq]
          have h1 := ((bellmanBCF invFellerMDP)^[n] 0 -
            optimalValueBCF invFellerMDP).norm_coe_le_norm s
          have h2 : dist ((bellmanBCF invFellerMDP)^[n] 0) (optimalValueBCF invFellerMDP) < ε :=
            hN n hn
          rw [dist_eq_norm] at h2
          exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using h1) h2⟩
    exact le_of_tendsto hpt (Filter.Eventually.of_forall fun n ↦ hle n s)
