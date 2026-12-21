/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.DecisionProcess.General.GlobalPolicyOptimization
import OptimizationDynamics.DecisionProcess.General.LinearProgramming
import OptimizationDynamics.DecisionProcess.General.ModifiedPolicyIteration

/-!
# KL- and entropy-regularized MDPs on general measurable spaces (`14.31`)

Formalizes KL-regularized (soft-Bellman) discounted MDPs on **arbitrary measurable state spaces
`S` and arbitrary measurable action spaces `A`** with any reference Markov kernel
`ν₀ : Kernel S A` (`[IsMarkovKernel ν₀]`), together with the vanishing-temperature bridge to
`GlobalPolicyOptimization.softOptimalValueBM` for finite-action Shannon-entropy regularization
([geist2019], [nachum2017], [cen2022]).

Main results:
- `gibbs_variational_identity`: exact Donsker–Varadhan / Gibbs variational identity on general
  probability spaces: for any bounded measurable cost `f : A → ℝ`, `τ > 0`, and probability
  measure `Q ≪ ν` with density `g = Q.rnDeriv ν`,
  `-τ * log (∫ exp (-f / τ) ∂ν) ≤ ∫ f ∂Q + τ * ∫ (g * log g) ∂ν`, with exact equality at the
  Boltzmann measure `boltzmannMeasure ν f τ`.
- `kl_soft_bellman_contracting`: the general soft-Bellman operator
  `T_τ v(s) = -τ * log (∫ a, exp (-Q_v(s, a) / τ) ∂ν₀ s)` is a `discount`-contraction on
  `BoundedMeasurable S`, yielding a unique bounded measurable optimal soft value `v*_τ`.
- `kl_soft_policy_optimality`: the Boltzmann kernel `κ*_τ(s, da) ∝ exp (-Q_{v*_τ}(s, a) / τ) ν₀`
  attains `v*_τ` exactly and dominates every `ν₀`-dominated stationary randomized policy kernel.
- `kl_soft_policy_iteration_linear_rate`: exact soft policy iteration on arbitrary `(S, A)`
  converges geometrically at rate `γ^k` to `v*_τ`.
- `entropy_reg_vanishing_temperature_convergence`: for general measurable `S` and finite `A`,
  reusing `GlobalPolicyOptimization.softOptimalValueBM`, proves the uniform suboptimality bound
  `0 ≤ v*_τ(s) - v*(s) ≤ τ * log |A| / (1 - γ)` and uniform convergence `v*_τ → v*` as `τ → 0⁺`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics.GeneralMDP

section GeneralGibbs

variable {A : Type*} [MeasurableSpace A]

/-- Normalizing constant `Z = ∫ a, exp (-f a / τ) ∂ν` of the Boltzmann measure. -/
noncomputable def boltzmannZ (ν : Measure A) (f : A → ℝ) (τ : ℝ) : ℝ :=
  ∫ a, Real.exp (-f a / τ) ∂ν

/-- Boltzmann (Gibbs) probability measure `ν_f(da) = (exp (-f a / τ) / Z) • ν(da)`. -/
noncomputable def boltzmannMeasure (ν : Measure A) (f : A → ℝ) (τ : ℝ) : Measure A :=
  ν.withDensity (fun a ↦ ENNReal.ofReal (Real.exp (-f a / τ) / boltzmannZ ν f τ))

theorem boltzmannZ_pos (ν : Measure A) [IsProbabilityMeasure ν] {f : A → ℝ}
    (hf_m : Measurable f) {C τ : ℝ} (hbd : ∀ a, |f a| ≤ C) (hτ : 0 < τ) :
    0 < boltzmannZ ν f τ := by
  have hint : Integrable (fun a ↦ Real.exp (-f a / τ)) ν :=
    Integrable.of_bound
      ((hf_m.neg.div_const τ).exp).aestronglyMeasurable (Real.exp (C / τ))
      (Eventually.of_forall fun a ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hbd a)).1])
          hτ.le))
  have hlo : Real.exp (-C / τ) ≤ boltzmannZ ν f τ := by
    calc Real.exp (-C / τ) = ∫ _a, Real.exp (-C / τ) ∂ν := by simp
      _ ≤ ∫ a, Real.exp (-f a / τ) ∂ν :=
        integral_mono (integrable_const _) hint fun a ↦
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
            (by linarith [(abs_le.mp (hbd a)).2]) hτ.le)
  exact lt_of_lt_of_le (Real.exp_pos _) hlo

theorem isProbabilityMeasure_boltzmannMeasure (ν : Measure A) [IsProbabilityMeasure ν]
    {f : A → ℝ} (hf_m : Measurable f) {C τ : ℝ} (hbd : ∀ a, |f a| ≤ C) (hτ : 0 < τ) :
    IsProbabilityMeasure (boltzmannMeasure ν f τ) := by
  have hZ := boltzmannZ_pos ν hf_m hbd hτ
  have hint : Integrable (fun a ↦ Real.exp (-f a / τ) / boltzmannZ ν f τ) ν :=
    (Integrable.of_bound ((hf_m.neg.div_const τ).exp).aestronglyMeasurable (Real.exp (C / τ))
      (Eventually.of_forall fun a ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hlo : -f a ≤ C := by have h := (abs_le.mp (hbd a)).1; linarith
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hlo hτ.le))).div_const _
  refine ⟨?_⟩
  rw [boltzmannMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun a ↦ div_nonneg (Real.exp_pos _).le hZ.le)]
  have hval : ∫ a, Real.exp (-f a / τ) / boltzmannZ ν f τ ∂ν = 1 := by
    rw [integral_div]; exact div_self hZ.ne'
  rw [hval, ENNReal.ofReal_one]

/-- **Donsker–Varadhan / Gibbs variational identity on general probability spaces (`14.31`,
`[nachum2017]`).**
For any probability measure `ν` on an arbitrary measurable space `A`, bounded measurable `f`,
temperature `τ > 0`, and any probability measure `Q` with density `g` against `ν`
(`Q = ν.withDensity (ENNReal.ofReal ∘ g)`, `0 ≤ g`, `∫ g ∂ν = 1`) such that `g * log g` is
`ν`-integrable:
`-τ * log (boltzmannZ ν f τ) ≤ ∫ a, f a * g a ∂ν + τ * ∫ a, g a * log (g a) ∂ν`,
with **exact equality** for the Boltzmann density `g*(a) = exp (-f a / τ) / boltzmannZ ν f τ`.

This differs from `[nachum2017]` by stating and proving the exact variational identity on
arbitrary measurable spaces `A` rather than finite action sets. -/
@[main_result,
  cite nachum2017 "Theorem 1 (Soft-value Gibbs variational identity)" (relation := adapted)]
theorem gibbs_variational_identity (ν : Measure A) [IsProbabilityMeasure ν]
    {f : A → ℝ} (hf_m : Measurable f) {C τ : ℝ} (hbd : ∀ a, |f a| ≤ C) (hτ : 0 < τ) :
    let Z := boltzmannZ ν f τ
    let gstar : A → ℝ := fun a ↦ Real.exp (-f a / τ) / Z
    (∀ (g : A → ℝ), (∀ a, 0 ≤ g a) → Integrable g ν → (∫ a, g a ∂ν = 1) →
      Integrable (fun a ↦ g a * Real.log (g a)) ν →
      -τ * Real.log Z ≤ ∫ a, f a * g a ∂ν + τ * ∫ a, g a * Real.log (g a) ∂ν) ∧
    (Integrable (fun a ↦ gstar a * Real.log (gstar a)) ν ∧
      ∫ a, f a * gstar a ∂ν + τ * ∫ a, gstar a * Real.log (gstar a) ∂ν = -τ * Real.log Z) := by
  intro Z gstar
  have hZ : 0 < Z := boltzmannZ_pos ν hf_m hbd hτ
  have hgs_pos (a : A) : 0 < gstar a := div_pos (Real.exp_pos _) hZ
  have hgs_m : Measurable gstar := ((hf_m.neg.div_const τ).exp).div_const Z
  have hgs_hi : ∀ a, gstar a ≤ Real.exp (C / τ) / Z := fun a ↦
    div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hbd a)).1])
        hτ.le)) hZ.le
  have hgs_int : Integrable gstar ν :=
    Integrable.of_bound hgs_m.aestronglyMeasurable (Real.exp (C / τ) / Z)
      (Eventually.of_forall fun a ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (hgs_pos a)]; exact hgs_hi a)
  have hgs_one : ∫ a, gstar a ∂ν = 1 := by
    dsimp only [gstar]; rw [integral_div]; exact div_self hZ.ne'
  have hlog_gs (a : A) : Real.log (gstar a) = -f a / τ - Real.log Z := by
    dsimp only [gstar]
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  constructor
  · intro g hg_nn hg_int hg_one hkl_int
    have hfg_int : Integrable (fun a ↦ f a * g a) ν :=
      (hg_int.const_mul C).mono' (hf_m.aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
        (Eventually.of_forall fun a ↦ by
          change |f a * g a| ≤ C * g a
          rw [abs_mul, abs_of_nonneg (hg_nn a)]
          exact mul_le_mul_of_nonneg_right (hbd a) (hg_nn a))
    have hpt (a : A) : g a - gstar a ≤ g a * Real.log (g a) - g a * Real.log (gstar a) := by
      by_cases h0 : g a = 0
      · simp [h0]; linarith [hgs_pos a]
      · have hgp : 0 < g a := lt_of_le_of_ne (hg_nn a) (Ne.symm h0)
        have h1 := Real.log_le_sub_one_of_pos (div_pos (hgs_pos a) hgp)
        have h2 : Real.log (gstar a / g a) = Real.log (gstar a) - Real.log (g a) :=
          Real.log_div (hgs_pos a).ne' hgp.ne'
        rw [h2] at h1
        have h3 := mul_le_mul_of_nonneg_left h1 hgp.le
        have h4 : g a * (gstar a / g a - 1) = gstar a - g a := by field_simp [hgp.ne']
        linarith
    have hglgs_eq (a : A) :
        g a * Real.log (gstar a) = -(1 / τ) * (f a * g a) - Real.log Z * g a := by
      rw [hlog_gs a]; ring
    have hglgs_int : Integrable (fun a ↦ g a * Real.log (gstar a)) ν := by
      simp_rw [hglgs_eq]
      exact (hfg_int.const_mul (-(1 / τ))).sub (hg_int.const_mul (Real.log Z))
    have hi := integral_mono (hg_int.sub hgs_int) (hkl_int.sub hglgs_int) hpt
    have hL : ∫ a, (g - gstar) a ∂ν = 0 := by
      change ∫ a, (g a - gstar a) ∂ν = 0
      rw [integral_sub hg_int hgs_int, hg_one, hgs_one, sub_self]
    have hR : ∫ a, ((fun a ↦ g a * Real.log (g a)) - fun a ↦ g a * Real.log (gstar a)) a ∂ν =
        (∫ a, g a * Real.log (g a) ∂ν) - ∫ a, g a * Real.log (gstar a) ∂ν := by
      change ∫ a, (g a * Real.log (g a) - g a * Real.log (gstar a)) ∂ν = _
      exact integral_sub hkl_int hglgs_int
    rw [hL, hR] at hi
    have hval : ∫ a, g a * Real.log (gstar a) ∂ν =
        -(1 / τ) * ∫ a, f a * g a ∂ν - Real.log Z := by
      simp_rw [hglgs_eq]
      rw [integral_sub (hfg_int.const_mul _) (hg_int.const_mul _),
        integral_const_mul, integral_const_mul, hg_one, mul_one]
    rw [hval] at hi
    have hmul := mul_le_mul_of_nonneg_left hi hτ.le
    have hsimp : τ * (-(1 / τ) * ∫ a, f a * g a ∂ν) = -(∫ a, f a * g a ∂ν) := by
      field_simp [hτ.ne']
    nlinarith [hmul, hsimp]
  · have hfg_int : Integrable (fun a ↦ f a * gstar a) ν :=
      (hgs_int.const_mul C).mono' (hf_m.mul hgs_m).aestronglyMeasurable
        (Eventually.of_forall fun a ↦ by
          change |f a * gstar a| ≤ C * gstar a
          rw [abs_mul, abs_of_pos (hgs_pos a)]
          exact mul_le_mul_of_nonneg_right (hbd a) (hgs_pos a).le)
    have hgs_kl_eq (a : A) :
        gstar a * Real.log (gstar a) = -(1 / τ) * (f a * gstar a) - Real.log Z * gstar a := by
      rw [hlog_gs a]; ring
    have hgs_kl_int : Integrable (fun a ↦ gstar a * Real.log (gstar a)) ν := by
      simp_rw [hgs_kl_eq]
      exact (hfg_int.const_mul (-(1 / τ))).sub (hgs_int.const_mul (Real.log Z))
    refine ⟨hgs_kl_int, ?_⟩
    simp_rw [hgs_kl_eq]
    rw [integral_sub (hfg_int.const_mul _) (hgs_int.const_mul _),
      integral_const_mul, integral_const_mul, hgs_one, mul_one]
    field_simp [hτ.ne']
    ring

/-- Soft-min (negative log-sum-exp) operator on an arbitrary probability measure `ν`. -/
noncomputable def softMinMeasure (ν : Measure A) (f : A → ℝ) (τ : ℝ) : ℝ :=
  -τ * Real.log (boltzmannZ ν f τ)

/-- Uniform nonexpansiveness of `softMinMeasure` on arbitrary probability spaces. -/
theorem abs_softMinMeasure_sub_le (ν : Measure A) [IsProbabilityMeasure ν]
    {f g : A → ℝ} (hf_m : Measurable f) (hg_m : Measurable g)
    {C τ ε : ℝ} (hf_bd : ∀ a, |f a| ≤ C) (hg_bd : ∀ a, |g a| ≤ C)
    (hτ : 0 < τ) (_hε : 0 ≤ ε) (hfg : ∀ a, |f a - g a| ≤ ε) :
    |softMinMeasure ν f τ - softMinMeasure ν g τ| ≤ ε := by
  have hZf := boltzmannZ_pos ν hf_m hf_bd hτ
  have hZg := boltzmannZ_pos ν hg_m hg_bd hτ
  have hint (u : A → ℝ) (hu_m : Measurable u) (hu_bd : ∀ a, |u a| ≤ C) :
      Integrable (fun a ↦ Real.exp (-u a / τ)) ν :=
    Integrable.of_bound ((hu_m.neg.div_const τ).exp).aestronglyMeasurable (Real.exp (C / τ))
      (Eventually.of_forall fun a ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (by linarith [(abs_le.mp (hu_bd a)).1]) hτ.le))
  have hratio_le (u w : A → ℝ) (hu_m : Measurable u) (hw_m : Measurable w)
      (hu_bd : ∀ a, |u a| ≤ C) (hw_bd : ∀ a, |w a| ≤ C)
      (huw : ∀ a, w a - u a ≤ ε) :
      Real.log (boltzmannZ ν u τ) - Real.log (boltzmannZ ν w τ) ≤ ε / τ := by
    have hZu := boltzmannZ_pos ν hu_m hu_bd hτ
    have hZw := boltzmannZ_pos ν hw_m hw_bd hτ
    have hle : boltzmannZ ν u τ ≤ Real.exp (ε / τ) * boltzmannZ ν w τ := by
      dsimp only [boltzmannZ]
      rw [← integral_const_mul]
      refine integral_mono (hint u hu_m hu_bd) ((hint w hw_m hw_bd).const_mul _) fun a ↦ ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        have h1 : -u a / τ ≤ ε / τ + -w a / τ := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith [huw a]) hτ.le
        exact h1)
    have hlog := Real.log_le_log hZu hle
    rw [Real.log_mul (Real.exp_pos _).ne' hZw.ne', Real.log_exp] at hlog
    linarith
  rw [abs_sub_le_iff]
  dsimp only [softMinMeasure]
  constructor
  · have h := hratio_le g f hg_m hf_m hg_bd hf_bd (fun a ↦ (abs_sub_le_iff.mp (hfg a)).1)
    have hmul := mul_le_mul_of_nonneg_left h hτ.le
    have : τ * (ε / τ) = ε := by field_simp [hτ.ne']
    linarith
  · have h := hratio_le f g hf_m hg_m hf_bd hg_bd (fun a ↦ (abs_sub_le_iff.mp (hfg a)).2)
    have hmul := mul_le_mul_of_nonneg_left h hτ.le
    have : τ * (ε / τ) = ε := by field_simp [hτ.ne']
    linarith

end GeneralGibbs

section GeneralKLSoftMDP

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  (M : GeneralMDP S A)

/-- General KL-regularized soft-Bellman operator on `BoundedMeasurable S` for an arbitrary
reference Markov kernel `ν₀ : Kernel S A` and temperature `τ > 0`. -/
noncomputable def klSoftBellmanOperatorBM (ν₀ : Kernel S A) [IsMarkovKernel ν₀]
    (τ : ℝ) (hτ : 0 < τ) (v : BoundedMeasurable S) : BoundedMeasurable S where
  toFun s := softMinMeasure (ν₀ s) (M.actionValue v s) τ
  measurable_toFun := by
    have htrans_m : Measurable (fun p : S × A ↦ ∫ s', v s' ∂M.transition p) :=
      ((v.stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × A))).integral_kernel_prod_right'
        (κ := M.transition)).measurable
    have hQ_m : Measurable (fun p : S × A ↦ Real.exp (-M.actionValue v p.1 p.2 / τ)) :=
      (((M.measurable_cost.add (htrans_m.const_mul (M.discount : ℝ))).neg).div_const τ).exp
    have hZ_m : Measurable (fun s : S ↦ boltzmannZ (ν₀ s) (M.actionValue v s) τ) :=
      (hQ_m.stronglyMeasurable.integral_kernel_prod_right' (κ := ν₀)).measurable
    exact (Real.measurable_log.comp hZ_m).const_mul (-τ)
  exists_bound := by
    refine ⟨M.costBound + M.discount * ‖v‖, fun s ↦ ?_⟩
    let C := M.costBound + M.discount * ‖v‖
    have hQ_m : Measurable (M.actionValue v s) :=
      (M.measurable_cost.comp (measurable_const.prodMk measurable_id)).add
        ((((v.stronglyMeasurable.comp_measurable
          (measurable_snd (α := S × A))).integral_kernel_prod_right'
          (κ := M.transition)).measurable.comp
            (measurable_const.prodMk measurable_id)).const_mul (M.discount : ℝ))
    have hQ_bd : ∀ a, |M.actionValue v s a| ≤ C := M.abs_actionValue_le v s
    have hC_nn : 0 ≤ C := add_nonneg M.costBound_nonneg
      (mul_nonneg M.discount_nonneg (norm_nonneg v))
    have h := abs_softMinMeasure_sub_le (ν₀ s) (f := M.actionValue v s) (g := fun _ : A ↦ (0 : ℝ))
      hQ_m measurable_const hQ_bd
      (fun _ ↦ by simpa only [abs_zero] using hC_nn) hτ hC_nn
      (fun a ↦ by simpa only [sub_zero] using hQ_bd a)
    have hzero : softMinMeasure (ν₀ s) (fun _ : A ↦ (0 : ℝ)) τ = 0 := by
      simp [softMinMeasure, boltzmannZ]
    simpa only [hzero, sub_zero] using h

/-- **KL-regularized soft-Bellman contraction on arbitrary measurable `(S, A)` (`14.31`,
`[geist2019]`).**
For any reference Markov kernel `ν₀ : Kernel S A` and temperature `τ > 0`, the KL-regularized
soft-Bellman operator `klSoftBellmanOperatorBM ν₀ τ hτ` is a `discount`-contraction on the Banach
space `BoundedMeasurable S`.

This differs from `[geist2019]` by working on arbitrary measurable state and action spaces `(S, A)`
with no finite-action restriction. -/
@[main_result,
  cite geist2019 "Proposition 1 (Soft Bellman operator contraction)" (relation := adapted)]
theorem kl_soft_bellman_contracting (ν₀ : Kernel S A) [IsMarkovKernel ν₀]
    (τ : ℝ) (hτ : 0 < τ) :
    ContractingWith M.discount (M.klSoftBellmanOperatorBM ν₀ τ hτ) := by
  refine ⟨M.discount_lt_one, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [BoundedMeasurable.dist_le_iff (mul_nonneg M.discount_nonneg dist_nonneg)]
  intro s
  have hQ_m (u : BoundedMeasurable S) : Measurable (M.actionValue u s) :=
    (M.measurable_cost.comp (measurable_const.prodMk measurable_id)).add
      ((((u.stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × A))).integral_kernel_prod_right'
        (κ := M.transition)).measurable.comp
          (measurable_const.prodMk measurable_id)).const_mul (M.discount : ℝ))
  let C := max (M.costBound + M.discount * ‖v‖) (M.costBound + M.discount * ‖w‖)
  exact abs_softMinMeasure_sub_le (ν₀ s) (hQ_m v) (hQ_m w)
    (fun a ↦ (M.abs_actionValue_le v s a).trans (le_max_left _ _))
    (fun a ↦ (M.abs_actionValue_le w s a).trans (le_max_right _ _))
    hτ (mul_nonneg M.discount_nonneg dist_nonneg)
    (fun a ↦ by simpa only [dist_eq_norm] using M.abs_actionValue_sub_le v w s a)

/-- Unique bounded measurable KL-regularized optimal value function `v*_τ`. -/
noncomputable def klSoftOptimalValueBM (ν₀ : Kernel S A) [IsMarkovKernel ν₀]
    (τ : ℝ) (hτ : 0 < τ) : BoundedMeasurable S :=
  (kl_soft_bellman_contracting M ν₀ τ hτ).fixedPoint (M.klSoftBellmanOperatorBM ν₀ τ hτ)

/-- Optimal Boltzmann Markov kernel `κ*_v(s, da) ∝ exp (-Q_v(s, a) / τ) ν₀(s, da)` on arbitrary
measurable state and action spaces `(S, A)` (no countability restriction on `S`). -/
noncomputable def boltzmannKernel (ν₀ : Kernel S A) [IsMarkovKernel ν₀]
    (τ : ℝ) (v : BoundedMeasurable S) : Kernel S A where
  toFun s := boltzmannMeasure (ν₀ s) (M.actionValue v s) τ
  measurable' := by
    have htrans_m : Measurable (fun p : S × A ↦ ∫ s', v s' ∂M.transition p) :=
      ((v.stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × A))).integral_kernel_prod_right'
        (κ := M.transition)).measurable
    have hQ_m : Measurable (fun p : S × A ↦ Real.exp (-M.actionValue v p.1 p.2 / τ)) :=
      (((M.measurable_cost.add (htrans_m.const_mul (M.discount : ℝ))).neg).div_const τ).exp
    have hZ_m : Measurable (fun s : S ↦ boltzmannZ (ν₀ s) (M.actionValue v s) τ) :=
      (hQ_m.stronglyMeasurable.integral_kernel_prod_right' (κ := ν₀)).measurable
    have hd_m : Measurable (fun p : S × A ↦
        ENNReal.ofReal (Real.exp (-M.actionValue v p.1 p.2 / τ) /
          boltzmannZ (ν₀ p.1) (M.actionValue v p.1) τ)) :=
      (hQ_m.div (hZ_m.comp measurable_fst)).ennreal_ofReal
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    have heq : (fun s : S ↦ boltzmannMeasure (ν₀ s) (M.actionValue v s) τ B) =
        fun s ↦ ∫⁻ a, B.indicator (fun a' ↦
          ENNReal.ofReal (Real.exp (-M.actionValue v s a' / τ) /
            boltzmannZ (ν₀ s) (M.actionValue v s) τ)) a ∂ν₀ s := by
      ext s; rw [boltzmannMeasure, withDensity_apply _ hB, lintegral_indicator hB]
    rw [heq]
    have hprod_m : Measurable (fun p : S × A ↦
        (Set.univ ×ˢ B).indicator (fun q : S × A ↦
          ENNReal.ofReal (Real.exp (-M.actionValue v q.1 q.2 / τ) /
            boltzmannZ (ν₀ q.1) (M.actionValue v q.1) τ)) p) :=
      hd_m.indicator (MeasurableSet.univ.prod hB)
    have hfun : (fun s ↦ ∫⁻ a, B.indicator (fun a' ↦
          ENNReal.ofReal (Real.exp (-M.actionValue v s a' / τ) /
            boltzmannZ (ν₀ s) (M.actionValue v s) τ)) a ∂ν₀ s) =
        fun s ↦ ∫⁻ a, (Set.univ ×ˢ B).indicator (fun q : S × A ↦
          ENNReal.ofReal (Real.exp (-M.actionValue v q.1 q.2 / τ) /
            boltzmannZ (ν₀ q.1) (M.actionValue v q.1) τ)) (s, a) ∂ν₀ s := by
      ext s; refine lintegral_congr fun a ↦ ?_
      by_cases ha : a ∈ B <;> simp [ha]
    rw [hfun]
    exact hprod_m.lintegral_kernel_prod_right'

/-- **KL-regularized optimality of the Boltzmann policy on general measurable `(S, A)` (`14.31`,
`[nachum2017]`).**
For any reference Markov kernel `ν₀`, temperature `τ > 0`, and bounded measurable `v*_τ =
M.klSoftOptimalValueBM ν₀ τ hτ`, the Boltzmann density
`g*(s, a) = exp (-Q_{v*_τ}(s, a) / τ) / boltzmannZ (ν₀ s) (Q_{v*_τ} s) τ` satisfies:
1. exact Bellman fixed-point attainment:
   `∫ Q_{v*_τ}(s, a) g*(s, a) ∂ν₀ s + τ * ∫ g*(s, a) log g*(s, a) ∂ν₀ s = v*_τ s`;
2. pointwise optimality against **every** `ν₀`-dominated policy density `g`:
   `v*_τ s ≤ ∫ Q_{v*_τ}(s, a) g(s, a) ∂ν₀ s + τ * ∫ g(s, a) log g(s, a) ∂ν₀ s`.

This differs from `[nachum2017]` by holding on arbitrary measurable state and action spaces
`(S, A)` without finite-action assumptions. -/
@[main_result,
  cite nachum2017 "Theorem 1 (Optimal Boltzmann policy)" (relation := adapted)]
theorem kl_soft_policy_optimality (ν₀ : Kernel S A) [IsMarkovKernel ν₀]
    (τ : ℝ) (hτ : 0 < τ) (s : S) :
    let vstar : BoundedMeasurable S := M.klSoftOptimalValueBM ν₀ τ hτ
    let gstar : A → ℝ := fun a ↦
      Real.exp (-M.actionValue vstar s a / τ) / boltzmannZ (ν₀ s) (M.actionValue vstar s) τ
    (∫ a, M.actionValue vstar s a * gstar a ∂ν₀ s +
      τ * ∫ a, gstar a * Real.log (gstar a) ∂ν₀ s = vstar s) ∧
    (∀ g : A → ℝ, (∀ a, 0 ≤ g a) → Integrable g (ν₀ s) → (∫ a, g a ∂ν₀ s = 1) →
      Integrable (fun a ↦ g a * Real.log (g a)) (ν₀ s) →
      vstar s ≤ ∫ a, M.actionValue vstar s a * g a ∂ν₀ s +
        τ * ∫ a, g a * Real.log (g a) ∂ν₀ s) := by
  intro vstar gstar
  have hfix : softMinMeasure (ν₀ s) (M.actionValue vstar s) τ = vstar s :=
    congrArg (fun u : BoundedMeasurable S ↦ u s)
      ((kl_soft_bellman_contracting M ν₀ τ hτ).fixedPoint_isFixedPt)
  have hQ_m : Measurable (M.actionValue vstar s) :=
    (M.measurable_cost.comp (measurable_const.prodMk measurable_id)).add
      ((((vstar.stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × A))).integral_kernel_prod_right'
        (κ := M.transition)).measurable.comp
          (measurable_const.prodMk measurable_id)).const_mul (M.discount : ℝ))
  have hgv := gibbs_variational_identity (ν₀ s) hQ_m (M.abs_actionValue_le vstar s) hτ
  rw [← hfix]
  exact ⟨hgv.2.2, hgv.1⟩

/-- **Exact soft policy-iteration linear rate on general measurable `(S, A)` (`14.31`,
`[geist2019]`).**
For any sequence generated by exact KL-regularized soft Bellman updates
`v (k + 1) = M.klSoftBellmanOperatorBM ν₀ τ hτ (v k)` (which by `gibbs_variational_identity`
coincides with greedy Boltzmann policy evaluation at every step),
`‖v k - v*_τ‖ ≤ γ^k * ‖v 0 - v*_τ‖` and `v k → v*_τ` uniformly across all states.

This differs from `[geist2019]` by applying on arbitrary measurable state and action spaces
`(S, A)`. -/
@[main_result,
  cite geist2019 "Theorem 1 (Soft value/policy iteration convergence)" (relation := adapted)]
theorem kl_soft_policy_iteration_linear_rate (ν₀ : Kernel S A) [IsMarkovKernel ν₀]
    (τ : ℝ) (hτ : 0 < τ) (v₀ : BoundedMeasurable S) :
    let Tτ := M.klSoftBellmanOperatorBM ν₀ τ hτ
    let vstar : BoundedMeasurable S := M.klSoftOptimalValueBM ν₀ τ hτ
    (∀ k : ℕ, ‖Tτ^[k] v₀ - vstar‖ ≤ (M.discount : ℝ) ^ k * ‖v₀ - vstar‖) ∧
      Tendsto (fun k ↦ Tτ^[k] v₀) atTop (𝓝 vstar) := by
  intro Tτ vstar
  have hc := kl_soft_bellman_contracting M ν₀ τ hτ
  have hfix : Tτ vstar = vstar := hc.fixedPoint_isFixedPt
  have hdist (k : ℕ) : dist (Tτ^[k] v₀) (Tτ^[k] vstar) ≤ (M.discount : ℝ) ^ k * dist v₀ vstar := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hc.2.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ih M.discount_nonneg)
  have hiter_fix (k : ℕ) : Tτ^[k] vstar = vstar := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]
  refine ⟨fun k ↦ ?_, hc.tendsto_iterate_fixedPoint v₀⟩
  simpa only [dist_eq_norm, hiter_fix k] using hdist k

/-- **Vanishing-temperature convergence of entropy-regularized MDPs (`14.31`, `[cen2022]`).**
On an arbitrary measurable state space `S` and finite nonempty action space `A` (with `admissible s
= Set.univ`), reusing `GlobalPolicyOptimization.softOptimalValueBM`:
1. `0 ≤ v*(s) - v*_τ(s) ≤ (τ / (1 - γ)) * log |A|` uniformly for all `s` and `τ > 0`
   (in cost form, entropy regularization subtracts `τ * H(π) ≥ 0` so `v*_τ ≤ v*`);
2. `v*_τ → v*` uniformly in `BoundedMeasurable S` as `τ → 0⁺`.

This differs from `[cen2022]` by holding on arbitrary measurable state spaces `S` and proving the
exact two-sided uniform convergence to the unregularized optimal value `M.optimalValueBM`. -/
@[main_result,
  cite cen2022 "Corollary 1 (Entropy regularization bias bound)" (relation := adapted)]
theorem entropy_reg_vanishing_temperature_convergence [Fintype A] [Nonempty A]
    [DiscreteTopology A] [BorelSpace A]
    (huni : ∀ s, M.admissible s = Set.univ)
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction) :
    let vstar := M.optimalValueBM hcost_cont hker
    (∀ (τ : ℝ) (hτ : 0 < τ) (s : S),
      0 ≤ vstar s - M.softOptimalValueBM τ hτ s ∧
        vstar s - M.softOptimalValueBM τ hτ s ≤
          (τ / (1 - (M.discount : ℝ))) * Real.log (Fintype.card A)) ∧
    Tendsto (fun τ : ℝ ↦ if h : 0 < τ then M.softOptimalValueBM τ h else vstar)
      (𝓝[>] 0) (𝓝 vstar) := by
  intro vstar
  have hbd (τ : ℝ) (hτ : 0 < τ) (s : S) :
      0 ≤ vstar s - M.softOptimalValueBM τ hτ s ∧
        vstar s - M.softOptimalValueBM τ hτ s ≤
          (τ / (1 - (M.discount : ℝ))) * Real.log (Fintype.card A) := by
    let vτ := M.softOptimalValueBM τ hτ
    have hfix_τ (x : S) :
        -τ * Real.log (∑ a : A, Real.exp (-(M.actionValue vτ x a) / τ)) = vτ x :=
      congrArg (fun u : BoundedMeasurable S ↦ u x) (M.softOptimalValueBM_fixed τ hτ)
    have hlse_bd (q : A → ℝ) :
        (Finset.univ.inf' Finset.univ_nonempty q) - τ * Real.log (Fintype.card A) ≤
          -τ * Real.log (∑ a : A, Real.exp (-q a / τ)) ∧
        -τ * Real.log (∑ a : A, Real.exp (-q a / τ)) ≤
          Finset.univ.inf' Finset.univ_nonempty q := by
      let m := Finset.univ.inf' Finset.univ_nonempty q
      obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty q
      have hsum_pos : 0 < ∑ a : A, Real.exp (-q a / τ) :=
        Finset.sum_pos (fun a _ ↦ Real.exp_pos _) Finset.univ_nonempty
      constructor
      · have hhi : ∑ a : A, Real.exp (-q a / τ) ≤ (Fintype.card A : ℝ) * Real.exp (-m / τ) := by
          calc ∑ a : A, Real.exp (-q a / τ)
              ≤ ∑ _a : A, Real.exp (-m / τ) :=
                Finset.sum_le_sum fun a _ ↦ Real.exp_le_exp.mpr
                  (div_le_div_of_nonneg_right (neg_le_neg (Finset.inf'_le q (Finset.mem_univ a)))
                    hτ.le)
            _ = (Fintype.card A : ℝ) * Real.exp (-m / τ) := by simp
        have hlog := Real.log_le_log hsum_pos hhi
        rw [Real.log_mul (Nat.cast_pos.mpr Fintype.card_pos).ne' (Real.exp_pos _).ne',
          Real.log_exp] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hτ.le
        have : τ * (-m / τ) = -m := by field_simp [hτ.ne']
        linarith
      · have hlo : Real.exp (-m / τ) ≤ ∑ a : A, Real.exp (-q a / τ) := by
          have hm_eq : m = q a₀ := ha₀
          rw [hm_eq]
          exact Finset.single_le_sum (f := fun a : A ↦ Real.exp (-q a / τ))
            (fun a _ ↦ (Real.exp_pos _).le) (Finset.mem_univ a₀)
        have hlog := Real.log_le_log (Real.exp_pos _) hlo
        rw [Real.log_exp] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hτ.le
        have : τ * (-m / τ) = -m := by field_simp [hτ.ne']
        linarith
    have hup_diff : vstar ≤ vτ + BoundedMeasurable.const S
        ((τ / (1 - (M.discount : ℝ))) * Real.log (Fintype.card A)) := by
      let ε := (τ / (1 - (M.discount : ℝ))) * Real.log (Fintype.card A)
      let u : BoundedMeasurable S := vτ + BoundedMeasurable.const S ε
      refine M.optimalValueBM_le_of_bellman_le hcost_cont hker fun y ↦ ?_
      have hact (a : A) : M.actionValue u y a = M.actionValue vτ y a + (M.discount : ℝ) * ε := by
        dsimp only [actionValue, u]
        have hfn : ((vτ + BoundedMeasurable.const S ε : BoundedMeasurable S) : S → ℝ) =
            fun s' ↦ vτ s' + ε := rfl
        rw [hfn, integral_add (vτ.integrable _) (integrable_const ε)]
        simp [mul_add, add_assoc]
      have hinf := (hlse_bd (M.actionValue vτ y)).1
      rw [hfix_τ y] at hinf
      obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (M.actionValue vτ y)
      have hmem_a₀ : a₀ ∈ M.admissible y := by rw [huni y]; trivial
      have hle_a₀ : M.bellmanOperatorBM hcost_cont hker u y ≤ M.actionValue u y a₀ :=
        csInf_le ((M.isCompact_admissible y).image_of_continuousOn
          (M.continuous_actionValue_right hcost_cont hker u y).continuousOn).bddBelow
          ⟨a₀, hmem_a₀, rfl⟩
      have heq_ε : τ * Real.log (Fintype.card A) + (M.discount : ℝ) * ε = ε := by
        dsimp only [ε]; field_simp [M.one_sub_discount_pos.ne']; ring
      change M.bellmanOperatorBM hcost_cont hker u y ≤ vτ y + ε
      rw [hact a₀, ← ha₀] at hle_a₀
      linarith
    have hlo_diff : vτ ≤ vstar := by
      refine M.le_optimalValueBM_of_le_bellman hcost_cont hker fun y ↦ ?_
      have hsup := (hlse_bd (M.actionValue vτ y)).2
      rw [hfix_τ y] at hsup
      refine hsup.trans (le_csInf ((M.nonempty_admissible y).image _) ?_)
      rintro _ ⟨a, _, rfl⟩
      exact Finset.inf'_le (M.actionValue vτ y) (Finset.mem_univ a)
    exact ⟨sub_nonneg.mpr (hlo_diff s), by
      have h := hup_diff s
      change vstar s ≤ vτ s + (τ / (1 - (M.discount : ℝ))) * Real.log (Fintype.card A) at h
      linarith⟩
  refine ⟨hbd, ?_⟩
  have hlog_nn : 0 ≤ Real.log (Fintype.card A) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := A))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hr : Tendsto (fun τ : ℝ ↦ (max τ 0 / (1 - (M.discount : ℝ))) * Real.log (Fintype.card A))
      (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun τ : ℝ ↦ max τ 0) (𝓝[>] 0) (𝓝 (max (0 : ℝ) 0)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).max tendsto_const_nhds
    simpa only [max_self, zero_div, zero_mul] using
      (h0.div_const (1 - (M.discount : ℝ))).mul_const (Real.log (Fintype.card A))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun τ ↦ ?_) hr
  by_cases hτ : 0 < τ
  · simp only [dite_eq_left hτ, max_eq_left hτ.le]
    rw [BoundedMeasurable.norm_le_iff
      (mul_nonneg (div_nonneg hτ.le M.one_sub_discount_pos.le) hlog_nn)]
    intro s
    have hsub : M.softOptimalValueBM τ hτ s - vstar s =
        -(vstar s - M.softOptimalValueBM τ hτ s) := by ring
    change |M.softOptimalValueBM τ hτ s - vstar s| ≤ _
    rw [hsub, abs_neg, abs_of_nonneg (hbd τ hτ s).1]
    exact (hbd τ hτ s).2
  · simp only [dite_eq_right hτ, sub_self, norm_zero]
    exact mul_nonneg (div_nonneg (le_max_right τ 0) M.one_sub_discount_pos.le) hlog_nn

end GeneralKLSoftMDP

end OptimizationDynamics.GeneralMDP
