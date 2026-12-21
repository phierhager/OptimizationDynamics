/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.PolicyGradientDomination
import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.Positivity.Finset

/-!
# Global policy optimization convergence rates (`15.19`)

This module proves unconditional, finite-time global convergence rates for natural policy gradient
(NPG), policy mirror descent, entropy-regularized NPG, and smooth Łojasiewicz/PL policy gradient on
general measurable state spaces `S` and finite action spaces `A`:

1. **Finite-action KL divergence & mirror-descent three-point identity:**
   Gibbs' inequality `klDiv_nonneg` and the exact multiplicative-weights / softmax mirror-descent
   identity `klDiv_softmaxMirrorStep_identity`.
2. **Unregularized NPG / Policy Mirror Descent `O(1/T)` global rate (`[agarwal2021]` Theorem 5.3):**
   With zero state-coverage assumptions and any step size `η > 0`, the iterates
   `π_{t+1}(a | s) ∝ π_t(a | s) exp(-η A^{π_t}(s, a))` improve monotonically pointwise at every
   state and satisfy
   `V^{π_T}(μ) - V^{π*}(μ) ≤ (1/T)((η(1-γ))⁻¹ ∫ KL(π*(s) ‖ π₀(s)) dν_S^{π*} + 2 C / (1-γ)²)`.
3. **Entropy-regularized NPG linear convergence (`[cen2022]` Theorem 1):**
   For any regularization weight `τ > 0` and step size `0 < η ≤ 1 / τ`, the soft-regularized NPG
   iterates `π_{t+1}(a | s) ∝ π_t(a | s)^{1 - η τ} exp(-η Q_τ^{π_t}(s, a))` satisfy exact
   geometric contraction of `Ψ_t = sup_s ((V_τ^{π_t}(s) - V_τ*(s)) + τ KL(π* ‖ π_t))`:
   `Ψ_{t} ≤ (1 - η τ (1 - γ))^t * Ψ₀`, recovering exact soft policy iteration rate `γ^t` at
   `η = 1 / τ` and linear-to-`τ log |A|` unregularized suboptimality bounds.
4. **Smooth PL / Łojasiewicz `O(1/T)` descent rate (`[agarwal2021]` Theorem 5.1):**
   A self-contained recursion proving `f(x_T) - f* ≤ (α * T)⁻¹` whenever
   `f(x_{t+1}) - f(x_t) ≤ -α (f(x_t) - f*)²`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics.GeneralMDP

/-! ### Part 1: Finite-action KL divergence & mirror-descent three-point identity -/

section FiniteKL

variable {A : Type*} [Fintype A]

/-- Kullback–Leibler divergence `KL(p ‖ q) = ∑ a, p a * log (p a / q a)` on a finite set `A`. -/
noncomputable def klDiv (p q : A → ℝ) : ℝ :=
  ∑ a : A, p a * Real.log (p a / q a)

@[simp]
theorem klDiv_self {p : A → ℝ} : klDiv p p = 0 := by
  dsimp only [klDiv]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases ha : p a = 0
  · simp [ha]
  · simp [div_self ha]

/-- Gibbs' inequality with an explicit `∑ q a = 1` hypothesis. -/
theorem klDiv_nonneg_of_sum_eq_one {p q : A → ℝ} (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1)
    (hq_pos : ∀ a, 0 < q a) (hq_sum : ∑ a, q a = 1) : 0 ≤ klDiv p q := by
  have hterm (a : A) : p a - q a ≤ p a * Real.log (p a / q a) := by
    by_cases ha : p a = 0
    · simp [ha]; linarith [hq_pos a]
    · have hp_pos : 0 < p a := lt_of_le_of_ne (hp_nn a) (Ne.symm ha)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hq_pos a) hp_pos)
      have hflip : Real.log (q a / p a) = -Real.log (p a / q a) := by
        rw [← Real.log_inv, inv_div]
      rw [hflip] at hlog
      have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hlog) hp_pos.le
      have : p a * (1 - q a / p a) = p a - q a := by field_simp [hp_pos.ne']
      linarith
  have hsum : ∑ a, (p a - q a) ≤ klDiv p q := Finset.sum_le_sum fun a _ ↦ hterm a
  rw [Finset.sum_sub_distrib, hp_sum, hq_sum, sub_self] at hsum
  exact hsum

/-- Softmax mirror-descent / NPG normalizing constant `Z = ∑ b, p b * exp(-η * f b)`. -/
noncomputable def mirrorZ (p f : A → ℝ) (η : ℝ) : ℝ :=
  ∑ b : A, p b * Real.exp (-η * f b)

/-- Softmax mirror-descent / NPG update `p'(a) = p(a) * exp(-η * f(a)) / Z`. -/
noncomputable def mirrorStep (p f : A → ℝ) (η : ℝ) (a : A) : ℝ :=
  p a * Real.exp (-η * f a) / mirrorZ p f η

theorem mirrorZ_pos [Nonempty A] {p : A → ℝ} (hp_pos : ∀ a, 0 < p a) (f : A → ℝ) (η : ℝ) :
    0 < mirrorZ p f η :=
  Finset.sum_pos (fun a _ ↦ mul_pos (hp_pos a) (Real.exp_pos _)) Finset.univ_nonempty

theorem mirrorStep_pos [Nonempty A] {p : A → ℝ} (hp_pos : ∀ a, 0 < p a) (f : A → ℝ) (η : ℝ)
    (a : A) : 0 < mirrorStep p f η a :=
  div_pos (mul_pos (hp_pos a) (Real.exp_pos _)) (mirrorZ_pos hp_pos f η)

theorem sum_mirrorStep_eq_one [Nonempty A] {p : A → ℝ} (hp_pos : ∀ a, 0 < p a)
    (f : A → ℝ) (η : ℝ) : ∑ a : A, mirrorStep p f η a = 1 := by
  dsimp only [mirrorStep]
  rw [← Finset.sum_div]
  exact div_self (mirrorZ_pos hp_pos f η).ne'

/-- **Exact mirror-descent / NPG three-point KL identity:** for any `q ∈ Δ(A)`,
`η * (∑ a, q a * f a) + log Z = KL(q ‖ p') - KL(q ‖ p)`. -/
theorem mirrorStep_three_point [Nonempty A] {p q : A → ℝ}
    (hp_pos : ∀ a, 0 < p a) (hq_nn : ∀ a, 0 ≤ q a) (hq_sum : ∑ a, q a = 1)
    (f : A → ℝ) (η : ℝ) :
    η * (∑ a, q a * f a) + Real.log (mirrorZ p f η) =
      klDiv q (mirrorStep p f η) - klDiv q p := by
  have hZ := mirrorZ_pos hp_pos f η
  have hterm (a : A) :
      q a * Real.log (q a / mirrorStep p f η a) - q a * Real.log (q a / p a) =
        q a * (η * f a + Real.log (mirrorZ p f η)) := by
    by_cases ha : q a = 0
    · simp [ha]
    · have hqp : 0 < q a := lt_of_le_of_ne (hq_nn a) (Ne.symm ha)
      have hmp := mirrorStep_pos hp_pos f η a
      rw [← mul_sub, ← Real.log_div (div_pos hqp hmp).ne' (div_pos hqp (hp_pos a)).ne']
      congr 1
      have hrat : (q a / mirrorStep p f η a) / (q a / p a) =
          mirrorZ p f η * Real.exp (η * f a) := by
        dsimp only [mirrorStep]
        have he := Real.exp_neg (η * f a)
        rw [neg_mul] at *
        field_simp [hqp.ne', (hp_pos a).ne', hZ.ne', (Real.exp_pos (η * f a)).ne']
        rw [Real.exp_neg]
        field_simp [(Real.exp_pos (η * f a)).ne']
      rw [hrat, Real.log_mul hZ.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
  dsimp only [klDiv]
  rw [← Finset.sum_sub_distrib]
  simp_rw [hterm, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hq_sum, one_mul]
  congr 1
  simp_rw [mul_left_comm (q _) η (f _), ← Finset.mul_sum]

/-- When `∑ p a * f a = 0`, `log (mirrorZ p f η) = KL(p ‖ mirrorStep p f η) ≥ 0`. -/
theorem log_mirrorZ_nonneg [Nonempty A] {p : A → ℝ}
    (hp_pos : ∀ a, 0 < p a) (hp_sum : ∑ a, p a = 1)
    (f : A → ℝ) (hf0 : ∑ a, p a * f a = 0) (η : ℝ) :
    0 ≤ Real.log (mirrorZ p f η) := by
  have hid := mirrorStep_three_point hp_pos (fun a ↦ (hp_pos a).le) hp_sum f η
  rw [hf0, mul_zero, zero_add, klDiv_self, sub_zero] at hid
  rw [hid]
  exact klDiv_nonneg_of_sum_eq_one (fun a ↦ (hp_pos a).le) hp_sum
    (mirrorStep_pos hp_pos f η) (sum_mirrorStep_eq_one hp_pos f η)

/-- **One-step decrease of the mirror-descent update:** for any `η > 0` and centered `f`,
`∑ a, p'(a) * f(a) ≤ -η⁻¹ * log (mirrorZ p f η) ≤ 0`. -/
theorem mirrorStep_expected_le_neg_logZ [Nonempty A] {p : A → ℝ}
    (hp_pos : ∀ a, 0 < p a) (hp_sum : ∑ a, p a = 1)
    (f : A → ℝ) {η : ℝ} (hη : 0 < η) :
    ∑ a, mirrorStep p f η a * f a ≤ -η⁻¹ * Real.log (mirrorZ p f η) := by
  have hp' := mirrorStep_pos hp_pos f η
  have hs' := sum_mirrorStep_eq_one hp_pos f η
  have hid := mirrorStep_three_point hp_pos (fun a ↦ (hp' a).le) hs' f η
  rw [klDiv_self, zero_sub] at hid
  have hkl : 0 ≤ klDiv (mirrorStep p f η) p :=
    klDiv_nonneg_of_sum_eq_one (fun a ↦ (hp' a).le) hs' hp_pos hp_sum
  have hmul : η * (∑ a, mirrorStep p f η a * f a) ≤ -Real.log (mirrorZ p f η) := by linarith
  calc ∑ a, mirrorStep p f η a * f a
      = η⁻¹ * (η * ∑ a, mirrorStep p f η a * f a) := by field_simp [hη.ne']
    _ ≤ η⁻¹ * (-Real.log (mirrorZ p f η)) := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hη.le)
    _ = -η⁻¹ * Real.log (mirrorZ p f η) := by ring

/-- Upper bound `KL(q ‖ uniform) ≤ log |A|`. -/
theorem klDiv_uniform_le_log_card [Nonempty A] {q : A → ℝ}
    (hq_nn : ∀ a, 0 ≤ q a) (hq_sum : ∑ a, q a = 1) :
    klDiv q (fun _ ↦ (Fintype.card A : ℝ)⁻¹) ≤ Real.log (Fintype.card A : ℝ) := by
  have hcard : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have hterm (a : A) :
      q a * Real.log (q a / (Fintype.card A : ℝ)⁻¹) ≤ q a * Real.log (Fintype.card A : ℝ) := by
    by_cases ha : q a = 0
    · simp [ha]
    · have hqp : 0 < q a := lt_of_le_of_ne (hq_nn a) (Ne.symm ha)
      have hq1 : q a ≤ 1 := by
        rw [← hq_sum]; exact Finset.single_le_sum (fun b _ ↦ hq_nn b) (Finset.mem_univ a)
      rw [div_inv_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ hqp.le
      exact Real.log_le_log (mul_pos hqp hcard) (by nlinarith)
  calc klDiv q (fun _ ↦ (Fintype.card A : ℝ)⁻¹)
      ≤ ∑ a : A, q a * Real.log (Fintype.card A : ℝ) := Finset.sum_le_sum fun a _ ↦ hterm a
    _ = (∑ a : A, q a) * Real.log (Fintype.card A : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = Real.log (Fintype.card A : ℝ) := by rw [hq_sum, one_mul]

end FiniteKL

/-! ### Part 2: Unregularized NPG / Policy Mirror Descent `O(1/T)` rate (`15.19`) -/

section UnregularizedNPG

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  [Fintype A] [Nonempty A] [MeasurableSingletonClass A] (M : GeneralMDP S A)

/-- Measurable strictly positive finite-action policy data. -/
structure PosFinitePolicy (S A : Type*) [MeasurableSpace S] [Fintype A] where
  /-- Action probabilities `prob s a > 0`. -/
  prob : S → A → ℝ
  /-- Measurability of `s ↦ prob s a` for every action `a`. -/
  measurable_prob : ∀ a, Measurable (fun s ↦ prob s a)
  /-- Strict positivity at every state-action pair. -/
  prob_pos : ∀ s a, 0 < prob s a
  /-- Simplex normalization at every state. -/
  sum_prob : ∀ s, ∑ a : A, prob s a = 1

namespace PosFinitePolicy

/-- Induced stationary Markov kernel. -/
noncomputable def toKernel (π : PosFinitePolicy S A) : Kernel S A :=
  finiteActionKernel π.prob

instance (π : PosFinitePolicy S A) : IsMarkovKernel π.toKernel :=
  isMarkovKernel_finiteActionKernel π.prob π.measurable_prob (fun s a ↦ (π.prob_pos s a).le)
    π.sum_prob

omit [TopologicalSpace A] [Nonempty A] in
theorem integral_toKernel (π : PosFinitePolicy S A) (s : S) (f : A → ℝ) :
    ∫ a, f a ∂π.toKernel s = ∑ a : A, π.prob s a * f a :=
  integral_finiteActionKernel π.prob π.measurable_prob (fun s a ↦ (π.prob_pos s a).le)
    π.sum_prob s f

/-- One step of unregularized NPG / multiplicative-weights policy mirror descent:
`π'(a | s) = π(a | s) * exp(-η * A^π(s, a)) / Z(s)`. -/
noncomputable def npgStep (η : ℝ) (π : PosFinitePolicy S A) : PosFinitePolicy S A where
  prob s a := mirrorStep (π.prob s) (M.policyAdvantageBM π.toKernel s) η a
  measurable_prob a :=
    ((π.measurable_prob a).mul (Real.measurable_exp.comp
      (measurable_const.mul ((M.measurable_policyAdvantageBM π.toKernel).comp
        (measurable_id.prodMk measurable_const))))).div
      (Finset.measurable_sum Finset.univ fun b _ ↦
        (π.measurable_prob b).mul (Real.measurable_exp.comp
          (measurable_const.mul ((M.measurable_policyAdvantageBM π.toKernel).comp
            (measurable_id.prodMk measurable_const)))))
  prob_pos s a := mirrorStep_pos (π.prob_pos s) _ η a
  sum_prob s := sum_mirrorStep_eq_one (π.prob_pos s) _ η

/-- Iterated unregularized NPG / policy mirror descent sequence. -/
noncomputable def npgSeq (η : ℝ) (π₀ : PosFinitePolicy S A) : ℕ → PosFinitePolicy S A
  | 0 => π₀
  | t + 1 => (npgSeq η π₀ t).npgStep M η

/-- **Pointwise monotonic improvement of unregularized NPG (`[agarwal2021]`):**
for every `η > 0` and every state `s`,
`V^{π'}(s) ≤ V^π(s)` and `0 ≤ log Z(s) ≤ η * (V^π(s) - V^{π'}(s))`. -/
theorem npgStep_monotonic_and_logZ_le (π : PosFinitePolicy S A) {η : ℝ} (hη : 0 < η) (s : S) :
    let π' := π.npgStep M η
    M.policyValueBM π'.toKernel s ≤ M.policyValueBM π.toKernel s ∧
    0 ≤ Real.log (mirrorZ (π.prob s) (M.policyAdvantageBM π.toKernel s) η) ∧
    Real.log (mirrorZ (π.prob s) (M.policyAdvantageBM π.toKernel s) η) ≤
      η * (M.policyValueBM π.toKernel s - M.policyValueBM π'.toKernel s) := by
  intro π'
  have hA0 (x : S) : ∑ a, π.prob x a * M.policyAdvantageBM π.toKernel x a = 0 := by
    rw [← π.integral_toKernel x]; exact M.integral_policyAdvantageBM_self π.toKernel x
  have hlogZ_nn (x : S) :
      0 ≤ Real.log (mirrorZ (π.prob x) (M.policyAdvantageBM π.toKernel x) η) :=
    log_mirrorZ_nonneg (π.prob_pos x) (π.sum_prob x) _ (hA0 x) η
  have hstep_le (x : S) :
      ∫ a, M.policyAdvantageBM π.toKernel x a ∂π'.toKernel x ≤
        -η⁻¹ * Real.log (mirrorZ (π.prob x) (M.policyAdvantageBM π.toKernel x) η) := by
    rw [π'.integral_toKernel x]
    exact mirrorStep_expected_le_neg_logZ (π.prob_pos x) (π.sum_prob x) _ hη
  have hval_le (x : S) : M.policyValueBM π'.toKernel x ≤ M.policyValueBM π.toKernel x := by
    have hpd := M.performance_difference_stationary π.toKernel π'.toKernel (Measure.dirac x)
    rw [M.discountedReturn_stationary_eq_integral_policyValueBM π'.toKernel,
      M.discountedReturn_stationary_eq_integral_policyValueBM π.toKernel,
      integral_dirac' _ _ (M.policyValueBM π'.toKernel).stronglyMeasurable,
      integral_dirac' _ _ (M.policyValueBM π.toKernel).stronglyMeasurable] at hpd
    have hneg : (1 - (M.discount : ℝ))⁻¹ *
        ∫ y, (∫ a, M.policyAdvantageBM π.toKernel y a ∂π'.toKernel y)
          ∂M.stateOccupationMeasure (stationaryPolicy π'.toKernel) (Measure.dirac x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr M.one_sub_discount_pos.le)
        (integral_nonpos_of_ae (Eventually.of_forall fun y ↦
          (hstep_le y).trans (by
            have h0 := mul_nonneg (inv_nonneg.mpr hη.le) (hlogZ_nn y)
            change -η⁻¹ * Real.log (mirrorZ (π.prob y) (M.policyAdvantageBM π.toKernel y) η) ≤ 0
            rw [neg_mul]; linarith)))
    linarith
  have hT_le : M.policyOperatorBM π'.toKernel (M.policyValueBM π.toKernel) s ≤
      M.policyValueBM π.toKernel s -
        η⁻¹ * Real.log (mirrorZ (π.prob s) (M.policyAdvantageBM π.toKernel s) η) := by
    have hfix : M.policyOperatorBM π'.toKernel (M.policyValueBM π.toKernel) s -
        M.policyValueBM π.toKernel s =
        ∫ a, M.policyAdvantageBM π.toKernel s a ∂π'.toKernel s := by
      change (∫ a, M.actionValue (M.policyValueBM π.toKernel) s a ∂π'.toKernel s) -
          M.policyValueBM π.toKernel s =
        ∫ a, (M.actionValue (M.policyValueBM π.toKernel) s a -
          M.policyValueBM π.toKernel s) ∂π'.toKernel s
      rw [integral_sub (M.integrable_actionValue_kernel π'.toKernel _ s) (integrable_const _)]
      simp
    linarith [hstep_le s]
  have hstep_val : M.policyValueBM π'.toKernel s ≤
      M.policyOperatorBM π'.toKernel (M.policyValueBM π.toKernel) s := by
    have hfix : M.policyValueBM π'.toKernel s =
        M.policyOperatorBM π'.toKernel (M.policyValueBM π'.toKernel) s :=
      (congrArg (fun g : BoundedMeasurable S ↦ g s) (M.policyValueBM_fixed π'.toKernel)).symm
    rw [hfix]
    exact M.policyOperatorBM_mono π'.toKernel hval_le s
  have hbound : Real.log (mirrorZ (π.prob s) (M.policyAdvantageBM π.toKernel s) η) ≤
      η * (M.policyValueBM π.toKernel s - M.policyValueBM π'.toKernel s) := by
    have h1 : η⁻¹ * Real.log (mirrorZ (π.prob s) (M.policyAdvantageBM π.toKernel s) η) ≤
        M.policyValueBM π.toKernel s - M.policyValueBM π'.toKernel s := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hη.le
    simpa [mul_assoc, hη.ne'] using h2
  exact ⟨hval_le s, hlogZ_nn s, hbound⟩

/-- **Unconditional `O(1/T)` global convergence of NPG / Policy Mirror Descent (`[agarwal2021]`).**
On an arbitrary measurable state space `S` and finite action space `A`, with **no state-coverage
assumption** and **any step size `η > 0`**, for every comparator stationary policy `π*` and every
initial probability measure `μ`, the last iterate `π_T = npgSeq M η π₀ T` satisfies:
`V^{π_T}(μ) - V^{π*}(μ) ≤ (1 / T) * ((η * (1 - γ))⁻¹ * ∫ KL(π*(s) ‖ π₀(s)) dν_S^{π*}`
`+ 2C / (1 - γ)²)`.
This differs from [agarwal2021] by using cost minimization on arbitrary measurable state spaces `S`
and finite action spaces `A`. -/
@[main_result, cite agarwal2021 "Theorem 5.3, NPG global O(1/T) rate" (relation := adapted)]
theorem npg_mirror_descent_rate_inv_steps
    (π₀ : PosFinitePolicy S A) (πstar : PosFinitePolicy S A)
    (μ : Measure S) [IsProbabilityMeasure μ] {η : ℝ} (hη : 0 < η) {T : ℕ} (hT : 0 < T)
    (hkl_int : Integrable (fun s : S ↦ klDiv (πstar.prob s) (π₀.prob s))
      (M.stateOccupationMeasure (stationaryPolicy πstar.toKernel) μ)) :
    let πT := npgSeq M η π₀ T
    let νstar := M.stateOccupationMeasure (stationaryPolicy πstar.toKernel) μ
    M.discountedReturn (stationaryPolicy πT.toKernel) μ -
      M.discountedReturn (stationaryPolicy πstar.toKernel) μ ≤
      (T : ℝ)⁻¹ * ((η * (1 - (M.discount : ℝ)))⁻¹ *
          ∫ s, klDiv (πstar.prob s) (π₀.prob s) ∂νstar +
        2 * M.costBound / ((1 - (M.discount : ℝ)) ^ 2)) := by
  intro πT νstar
  let seq := npgSeq M η π₀
  have h1γ : 0 < 1 - (M.discount : ℝ) := M.one_sub_discount_pos
  have hnorm_v (κ : Kernel S A) [IsMarkovKernel κ] :
      ‖M.policyValueBM κ‖ ≤ M.costBound / (1 - (M.discount : ℝ)) := by
    refine (BoundedMeasurable.norm_le_iff (div_nonneg M.costBound_nonneg h1γ.le)).mpr fun s ↦ ?_
    have hbd := M.abs_discountedReturn_le (stationaryPolicy κ) (Measure.dirac s)
    rw [M.discountedReturn_stationary_eq_integral_policyValueBM κ,
      integral_dirac' _ _ (M.policyValueBM κ).stronglyMeasurable] at hbd
    exact hbd
  have hkl_m (t : ℕ) : Measurable (fun s : S ↦ klDiv (πstar.prob s) ((seq t).prob s)) :=
    Finset.measurable_sum Finset.univ fun a _ ↦
      (πstar.measurable_prob a).mul
        (Real.measurable_log.comp ((πstar.measurable_prob a).div ((seq t).measurable_prob a)))
  have hkl_int_t (t : ℕ) :
      Integrable (fun s : S ↦ klDiv (πstar.prob s) ((seq t).prob s)) νstar := by
    induction t with
    | zero => exact hkl_int
    | succ t ih =>
      have hlogZ_m : Measurable (fun s : S ↦
          Real.log (mirrorZ ((seq t).prob s) (M.policyAdvantageBM (seq t).toKernel s) η)) :=
        Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun a _ ↦
          ((seq t).measurable_prob a).mul (Real.measurable_exp.comp
            (measurable_const.mul ((M.measurable_policyAdvantageBM (seq t).toKernel).comp
              (measurable_id.prodMk measurable_const)))))
      have hlogZ_int : Integrable (fun s : S ↦
          Real.log (mirrorZ ((seq t).prob s)
            (M.policyAdvantageBM (seq t).toKernel s) η)) νstar := by
        refine Integrable.of_bound hlogZ_m.aestronglyMeasurable
          (η * (2 * M.costBound / (1 - (M.discount : ℝ)))) (Eventually.of_forall fun s ↦ ?_)
        obtain ⟨_, hnn, hle⟩ := npgStep_monotonic_and_logZ_le M (seq t) hη s
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        refine hle.trans (mul_le_mul_of_nonneg_left ?_ hη.le)
        calc M.policyValueBM (seq t).toKernel s - M.policyValueBM (seq (t + 1)).toKernel s
            ≤ |M.policyValueBM (seq t).toKernel s| + |M.policyValueBM (seq (t + 1)).toKernel s| :=
              (le_abs_self _).trans (abs_sub _ _)
          _ ≤ ‖M.policyValueBM (seq t).toKernel‖ + ‖M.policyValueBM (seq (t + 1)).toKernel‖ :=
              add_le_add ((M.policyValueBM _).abs_apply_le_norm s)
                ((M.policyValueBM _).abs_apply_le_norm s)
          _ ≤ M.costBound / (1 - (M.discount : ℝ)) + M.costBound / (1 - (M.discount : ℝ)) :=
              add_le_add (hnorm_v _) (hnorm_v _)
          _ = 2 * M.costBound / (1 - (M.discount : ℝ)) := by ring
      have hA_int : Integrable (fun s : S ↦
          ∫ a, M.policyAdvantageBM (seq t).toKernel s a ∂πstar.toKernel s) νstar :=
        Integrable.of_bound
          ((M.measurable_policyAdvantageBM (seq t).toKernel).stronglyMeasurable
            |>.integral_kernel_prod_right' (κ := πstar.toKernel)).measurable.aestronglyMeasurable
          (M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM (seq t).toKernel‖)
          (Eventually.of_forall fun s ↦ by
            rw [Real.norm_eq_abs]
            have hi : Integrable (fun a ↦ M.policyAdvantageBM (seq t).toKernel s a)
                (πstar.toKernel s) := Integrable.of_finite
            calc |∫ a, M.policyAdvantageBM (seq t).toKernel s a ∂πstar.toKernel s|
                = ‖∫ a, M.policyAdvantageBM (seq t).toKernel s a ∂πstar.toKernel s‖ :=
                  (Real.norm_eq_abs _).symm
              _ ≤ ∫ a, ‖M.policyAdvantageBM (seq t).toKernel s a‖ ∂πstar.toKernel s :=
                  norm_integral_le_integral_norm _
              _ ≤ ∫ _a, (M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM (seq t).toKernel‖)
                  ∂πstar.toKernel s :=
                  integral_mono hi.norm (integrable_const _) (fun a ↦ by
                    simpa only [Real.norm_eq_abs] using
                      M.abs_policyAdvantageBM_le (seq t).toKernel s a)
              _ = _ := by simp)
      have heq (s : S) : klDiv (πstar.prob s) ((seq (t + 1)).prob s) =
          klDiv (πstar.prob s) ((seq t).prob s) +
          η * (∫ a, M.policyAdvantageBM (seq t).toKernel s a ∂πstar.toKernel s) +
          Real.log (mirrorZ ((seq t).prob s) (M.policyAdvantageBM (seq t).toKernel s) η) := by
        have hid := mirrorStep_three_point ((seq t).prob_pos s)
          (fun a ↦ (πstar.prob_pos s a).le) (πstar.sum_prob s)
          (M.policyAdvantageBM (seq t).toKernel s) η
        rw [πstar.integral_toKernel s]
        change klDiv (πstar.prob s) (mirrorStep ((seq t).prob s) _ η) = _
        linarith
      simp_rw [heq]
      exact (ih.add (hA_int.const_mul η)).add hlogZ_int
  have hstep (t : ℕ) :
      M.discountedReturn (stationaryPolicy (seq t).toKernel) μ -
        M.discountedReturn (stationaryPolicy πstar.toKernel) μ ≤
      (η * (1 - (M.discount : ℝ)))⁻¹ *
        ((∫ s, klDiv (πstar.prob s) ((seq t).prob s) ∂νstar) -
          (∫ s, klDiv (πstar.prob s) ((seq (t + 1)).prob s) ∂νstar)) +
      (1 - (M.discount : ℝ))⁻¹ *
        ((∫ s, M.policyValueBM (seq t).toKernel s ∂νstar) -
          (∫ s, M.policyValueBM (seq (t + 1)).toKernel s ∂νstar)) := by
    have hdiff : M.discountedReturn (stationaryPolicy (seq t).toKernel) μ -
        M.discountedReturn (stationaryPolicy πstar.toKernel) μ =
        (1 - (M.discount : ℝ))⁻¹ *
          ∫ s, (-∫ a, M.policyAdvantageBM (seq t).toKernel s a ∂πstar.toKernel s) ∂νstar := by
      rw [integral_neg, mul_neg,
        ← M.performance_difference_stationary (seq t).toKernel πstar.toKernel μ]
      ring
    have hpt (s : S) :
        -∫ a, M.policyAdvantageBM (seq t).toKernel s a ∂πstar.toKernel s ≤
          η⁻¹ * (klDiv (πstar.prob s) ((seq t).prob s) -
              klDiv (πstar.prob s) ((seq (t + 1)).prob s)) +
            (M.policyValueBM (seq t).toKernel s - M.policyValueBM (seq (t + 1)).toKernel s) := by
      have hid := mirrorStep_three_point ((seq t).prob_pos s)
        (fun a ↦ (πstar.prob_pos s a).le) (πstar.sum_prob s)
        (M.policyAdvantageBM (seq t).toKernel s) η
      obtain ⟨_, _, hlog_le⟩ := npgStep_monotonic_and_logZ_le M (seq t) hη s
      rw [πstar.integral_toKernel s]
      have h1 : η * (-∑ a, πstar.prob s a * M.policyAdvantageBM (seq t).toKernel s a) ≤
          (klDiv (πstar.prob s) ((seq t).prob s) -
            klDiv (πstar.prob s) ((seq (t + 1)).prob s)) +
          η * (M.policyValueBM (seq t).toKernel s - M.policyValueBM (seq (t + 1)).toKernel s) := by
        have hid' : η * (∑ a, πstar.prob s a * M.policyAdvantageBM (seq t).toKernel s a) +
            Real.log (mirrorZ ((seq t).prob s) (M.policyAdvantageBM (seq t).toKernel s) η) =
            klDiv (πstar.prob s) ((seq (t + 1)).prob s) -
              klDiv (πstar.prob s) ((seq t).prob s) := hid
        have hlog' :
            Real.log (mirrorZ ((seq t).prob s) (M.policyAdvantageBM (seq t).toKernel s) η) ≤
            η * (M.policyValueBM (seq t).toKernel s - M.policyValueBM (seq (t + 1)).toKernel s) :=
          hlog_le
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hη.le)
      calc -∑ a, πstar.prob s a * M.policyAdvantageBM (seq t).toKernel s a
          = η⁻¹ * (η * (-∑ a, πstar.prob s a * M.policyAdvantageBM (seq t).toKernel s a)) := by
            field_simp [hη.ne']
        _ ≤ η⁻¹ * ((klDiv (πstar.prob s) ((seq t).prob s) -
              klDiv (πstar.prob s) ((seq (t + 1)).prob s)) +
            η * (M.policyValueBM (seq t).toKernel s -
              M.policyValueBM (seq (t + 1)).toKernel s)) := h2
        _ = _ := by field_simp [hη.ne']
    have hA_int : Integrable (fun s : S ↦
        -∫ a, M.policyAdvantageBM (seq t).toKernel s a ∂πstar.toKernel s) νstar :=
      Integrable.of_bound
        ((((M.measurable_policyAdvantageBM (seq t).toKernel).stronglyMeasurable
          |>.integral_kernel_prod_right' (κ := πstar.toKernel)).measurable.neg
          ).aestronglyMeasurable)
        (M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM (seq t).toKernel‖)
        (Eventually.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_neg]
          have hi : Integrable (fun a ↦ M.policyAdvantageBM (seq t).toKernel s a)
              (πstar.toKernel s) := Integrable.of_finite
          calc |∫ a, M.policyAdvantageBM (seq t).toKernel s a ∂πstar.toKernel s|
              = ‖∫ a, M.policyAdvantageBM (seq t).toKernel s a ∂πstar.toKernel s‖ :=
                (Real.norm_eq_abs _).symm
            _ ≤ ∫ a, ‖M.policyAdvantageBM (seq t).toKernel s a‖ ∂πstar.toKernel s :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ _a, (M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM (seq t).toKernel‖)
                ∂πstar.toKernel s :=
                integral_mono hi.norm (integrable_const _) (fun a ↦ by
                  simpa only [Real.norm_eq_abs] using
                    M.abs_policyAdvantageBM_le (seq t).toKernel s a)
            _ = _ := by simp)
    have hkl_diff := (hkl_int_t t).sub (hkl_int_t (t + 1))
    have hv_diff := ((M.policyValueBM (seq t).toKernel).integrable νstar).sub
      ((M.policyValueBM (seq (t + 1)).toKernel).integrable νstar)
    rw [hdiff]
    calc (1 - (M.discount : ℝ))⁻¹ *
            ∫ s, (-∫ a, M.policyAdvantageBM (seq t).toKernel s a ∂πstar.toKernel s) ∂νstar
        ≤ (1 - (M.discount : ℝ))⁻¹ *
            ∫ s, (η⁻¹ * (klDiv (πstar.prob s) ((seq t).prob s) -
                klDiv (πstar.prob s) ((seq (t + 1)).prob s)) +
              (M.policyValueBM (seq t).toKernel s -
                M.policyValueBM (seq (t + 1)).toKernel s)) ∂νstar :=
          mul_le_mul_of_nonneg_left
            (integral_mono hA_int ((hkl_diff.const_mul η⁻¹).add hv_diff) hpt)
            (inv_nonneg.mpr h1γ.le)
      _ = _ := by
          have hadd := integral_add (hkl_diff.const_mul η⁻¹) hv_diff
          have hcm := integral_const_mul η⁻¹
            (fun s ↦ klDiv (πstar.prob s) ((seq t).prob s) -
              klDiv (πstar.prob s) ((seq (t + 1)).prob s)) (μ := νstar)
          have hsub1 : ∫ s, (klDiv (πstar.prob s) ((seq t).prob s) -
              klDiv (πstar.prob s) ((seq (t + 1)).prob s)) ∂νstar =
              (∫ s, klDiv (πstar.prob s) ((seq t).prob s) ∂νstar) -
              (∫ s, klDiv (πstar.prob s) ((seq (t + 1)).prob s) ∂νstar) :=
            integral_sub (hkl_int_t t) (hkl_int_t (t + 1))
          have hsub2 : ∫ s, (M.policyValueBM (seq t).toKernel s -
              M.policyValueBM (seq (t + 1)).toKernel s) ∂νstar =
              (∫ s, M.policyValueBM (seq t).toKernel s ∂νstar) -
              (∫ s, M.policyValueBM (seq (t + 1)).toKernel s ∂νstar) :=
            integral_sub ((M.policyValueBM (seq t).toKernel).integrable _)
              ((M.policyValueBM (seq (t + 1)).toKernel).integrable _)
          change (1 - (M.discount : ℝ))⁻¹ *
              ∫ s, (η⁻¹ * (klDiv (πstar.prob s) ((seq t).prob s) -
                    klDiv (πstar.prob s) ((seq (t + 1)).prob s)) +
                  (M.policyValueBM (seq t).toKernel s -
                    M.policyValueBM (seq (t + 1)).toKernel s)) ∂νstar = _
          have hadd' :
              ∫ s, (η⁻¹ * (klDiv (πstar.prob s) ((seq t).prob s) -
                    klDiv (πstar.prob s) ((seq (t + 1)).prob s)) +
                  (M.policyValueBM (seq t).toKernel s -
                    M.policyValueBM (seq (t + 1)).toKernel s)) ∂νstar =
                (∫ s, η⁻¹ * (klDiv (πstar.prob s) ((seq t).prob s) -
                    klDiv (πstar.prob s) ((seq (t + 1)).prob s)) ∂νstar) +
                  ∫ s, (M.policyValueBM (seq t).toKernel s -
                    M.policyValueBM (seq (t + 1)).toKernel s) ∂νstar := hadd
          rw [hadd', hcm, hsub1, hsub2]
          field_simp [hη.ne', h1γ.ne', show -((M.discount : ℝ) * η) + η ≠ 0 by nlinarith]
  have hmono_ret {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
      M.discountedReturn (stationaryPolicy (seq t₂).toKernel) μ ≤
        M.discountedReturn (stationaryPolicy (seq t₁).toKernel) μ := by
    induction hle with
    | refl => exact le_rfl
    | @step m _ ih =>
      refine le_trans ?_ ih
      rw [M.discountedReturn_stationary_eq_integral_policyValueBM (seq (m + 1)).toKernel,
        M.discountedReturn_stationary_eq_integral_policyValueBM (seq m).toKernel]
      exact integral_mono ((M.policyValueBM _).integrable _) ((M.policyValueBM _).integrable _)
        (fun s ↦ (npgStep_monotonic_and_logZ_le M (seq m) hη s).1)
  have hsum : ∑ t ∈ Finset.range T,
      (M.discountedReturn (stationaryPolicy (seq t).toKernel) μ -
        M.discountedReturn (stationaryPolicy πstar.toKernel) μ) ≤
      (η * (1 - (M.discount : ℝ)))⁻¹ * ∫ s, klDiv (πstar.prob s) (π₀.prob s) ∂νstar +
        2 * M.costBound / ((1 - (M.discount : ℝ)) ^ 2) := by
    have h1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hstep t
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have ht1 : ∑ t ∈ Finset.range T,
        ((∫ s, klDiv (πstar.prob s) ((seq t).prob s) ∂νstar) -
          (∫ s, klDiv (πstar.prob s) ((seq (t + 1)).prob s) ∂νstar)) =
        (∫ s, klDiv (πstar.prob s) (π₀.prob s) ∂νstar) -
          (∫ s, klDiv (πstar.prob s) ((seq T).prob s) ∂νstar) := by
      simpa [seq, npgSeq] using
        Finset.sum_range_sub' (fun t ↦ ∫ s, klDiv (πstar.prob s) ((seq t).prob s) ∂νstar) T
    have ht2 : ∑ t ∈ Finset.range T,
        ((∫ s, M.policyValueBM (seq t).toKernel s ∂νstar) -
          (∫ s, M.policyValueBM (seq (t + 1)).toKernel s ∂νstar)) =
        (∫ s, M.policyValueBM π₀.toKernel s ∂νstar) -
          (∫ s, M.policyValueBM (seq T).toKernel s ∂νstar) := by
      simpa [seq, npgSeq] using
        Finset.sum_range_sub' (fun t ↦ ∫ s, M.policyValueBM (seq t).toKernel s ∂νstar) T
    rw [ht1, ht2] at h1
    have hklT_nn : 0 ≤ ∫ s, klDiv (πstar.prob s) ((seq T).prob s) ∂νstar :=
      integral_nonneg fun s ↦ klDiv_nonneg_of_sum_eq_one
        (fun a ↦ (πstar.prob_pos s a).le) (πstar.sum_prob s)
        ((seq T).prob_pos s) ((seq T).sum_prob s)
    have hv_diff_le : (∫ s, M.policyValueBM π₀.toKernel s ∂νstar) -
        (∫ s, M.policyValueBM (seq T).toKernel s ∂νstar) ≤
        2 * M.costBound / (1 - (M.discount : ℝ)) := by
      have ha : |∫ s, M.policyValueBM π₀.toKernel s ∂νstar| ≤
          M.costBound / (1 - (M.discount : ℝ)) :=
        ((M.policyValueBM π₀.toKernel).abs_integral_le_norm νstar).trans (hnorm_v _)
      have hb : |∫ s, M.policyValueBM (seq T).toKernel s ∂νstar| ≤
          M.costBound / (1 - (M.discount : ℝ)) :=
        ((M.policyValueBM (seq T).toKernel).abs_integral_le_norm νstar).trans (hnorm_v _)
      have h1 : ∫ s, M.policyValueBM π₀.toKernel s ∂νstar ≤ M.costBound / (1 - (M.discount : ℝ)) :=
        (le_abs_self _).trans ha
      have h2 : -∫ s, M.policyValueBM (seq T).toKernel s ∂νstar ≤
          M.costBound / (1 - (M.discount : ℝ)) := (neg_le_abs _).trans hb
      have h3 : (∫ s, M.policyValueBM π₀.toKernel s ∂νstar) -
          (∫ s, M.policyValueBM (seq T).toKernel s ∂νstar) ≤
          M.costBound / (1 - (M.discount : ℝ)) + M.costBound / (1 - (M.discount : ℝ)) :=
        by linarith
      exact h3.trans_eq (by ring)
    have hcoef1 : 0 ≤ (η * (1 - (M.discount : ℝ)))⁻¹ :=
      inv_nonneg.mpr (mul_pos hη h1γ).le
    have hcoef2 : 0 ≤ (1 - (M.discount : ℝ))⁻¹ := inv_nonneg.mpr h1γ.le
    calc ∑ t ∈ Finset.range T,
            (M.discountedReturn (stationaryPolicy (seq t).toKernel) μ -
              M.discountedReturn (stationaryPolicy πstar.toKernel) μ)
        ≤ (η * (1 - (M.discount : ℝ)))⁻¹ *
            ((∫ s, klDiv (πstar.prob s) (π₀.prob s) ∂νstar) -
              (∫ s, klDiv (πstar.prob s) ((seq T).prob s) ∂νstar)) +
          (1 - (M.discount : ℝ))⁻¹ *
            ((∫ s, M.policyValueBM π₀.toKernel s ∂νstar) -
              (∫ s, M.policyValueBM (seq T).toKernel s ∂νstar)) := h1
      _ ≤ (η * (1 - (M.discount : ℝ)))⁻¹ * (∫ s, klDiv (πstar.prob s) (π₀.prob s) ∂νstar) +
          (1 - (M.discount : ℝ))⁻¹ * (2 * M.costBound / (1 - (M.discount : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_left (by linarith) hcoef1)
            (mul_le_mul_of_nonneg_left hv_diff_le hcoef2)
      _ = _ := by field_simp [h1γ.ne']
  have hT_le_avg : (T : ℝ) *
      (M.discountedReturn (stationaryPolicy (seq T).toKernel) μ -
        M.discountedReturn (stationaryPolicy πstar.toKernel) μ) ≤
      ∑ t ∈ Finset.range T,
        (M.discountedReturn (stationaryPolicy (seq t).toKernel) μ -
          M.discountedReturn (stationaryPolicy πstar.toKernel) μ) := by
    calc (T : ℝ) * (M.discountedReturn (stationaryPolicy (seq T).toKernel) μ -
            M.discountedReturn (stationaryPolicy πstar.toKernel) μ)
        = ∑ _t ∈ Finset.range T,
            (M.discountedReturn (stationaryPolicy (seq T).toKernel) μ -
              M.discountedReturn (stationaryPolicy πstar.toKernel) μ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun t ht ↦
            sub_le_sub_right (hmono_ret (Finset.mem_range.mp ht).le) _
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  calc M.discountedReturn (stationaryPolicy πT.toKernel) μ -
          M.discountedReturn (stationaryPolicy πstar.toKernel) μ
      = (T : ℝ)⁻¹ * ((T : ℝ) * (M.discountedReturn (stationaryPolicy (seq T).toKernel) μ -
          M.discountedReturn (stationaryPolicy πstar.toKernel) μ)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hTpos.ne', one_mul]
    _ ≤ (T : ℝ)⁻¹ * ((η * (1 - (M.discount : ℝ)))⁻¹ *
          ∫ s, klDiv (πstar.prob s) (π₀.prob s) ∂νstar +
        2 * M.costBound / ((1 - (M.discount : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (hT_le_avg.trans hsum) (inv_nonneg.mpr hTpos.le)

end PosFinitePolicy

end UnregularizedNPG

/-! ### Part 3: Entropy-regularized NPG linear convergence (`15.19`, `[cen2022]`) -/

section EntropyNPG

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  [Fintype A] [Nonempty A] [MeasurableSingletonClass A] (M : GeneralMDP S A)

/-- Shannon negative entropy `∑ a, p a * log (p a)` (bounded in `[-log |A|, 0]` on `Δ(A)`). -/
noncomputable def negEntropy (p : A → ℝ) : ℝ :=
  ∑ a : A, p a * Real.log (p a)

omit [TopologicalSpace A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem negEntropy_bounds {p : A → ℝ} (hp_pos : ∀ a, 0 < p a) (hp_sum : ∑ a, p a = 1) :
    -Real.log (Fintype.card A : ℝ) ≤ negEntropy p ∧ negEntropy p ≤ 0 := by
  constructor
  · have hkl := klDiv_uniform_le_log_card (fun a ↦ (hp_pos a).le) hp_sum
    have hcard : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
    have heq : klDiv p (fun _ ↦ (Fintype.card A : ℝ)⁻¹) =
        negEntropy p + Real.log (Fintype.card A : ℝ) := by
      dsimp only [klDiv, negEntropy]
      simp_rw [div_inv_eq_mul, Real.log_mul (hp_pos _).ne' hcard.ne', mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul]
    linarith [klDiv_nonneg_of_sum_eq_one (fun a ↦ (hp_pos a).le) hp_sum
      (fun _ ↦ inv_pos.mpr hcard)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne'])]
  · refine Finset.sum_nonpos fun a _ ↦ mul_nonpos_of_nonneg_of_nonpos (hp_pos a).le ?_
    exact Real.log_nonpos (hp_pos a).le (by
      rw [← hp_sum]; exact Finset.single_le_sum (fun b _ ↦ (hp_pos b).le) (Finset.mem_univ a))

/-- Soft-regularized policy operator for a fixed policy `π` and temperature `τ ≥ 0`. -/
noncomputable def softPolicyOperatorBM (τ : ℝ) (π : PosFinitePolicy S A)
    (v : BoundedMeasurable S) : BoundedMeasurable S where
  toFun s := ∑ a : A, π.prob s a * (M.actionValue v s a + τ * Real.log (π.prob s a))
  measurable_toFun :=
    Finset.measurable_sum Finset.univ fun a _ ↦
      (π.measurable_prob a).mul
        ((M.measurable_cost.comp (measurable_id.prodMk measurable_const) |>.add
          ((((v.stronglyMeasurable.comp_measurable
            (measurable_snd (α := S × A))).integral_kernel_prod_right'
              (κ := M.transition)).measurable.comp
              (measurable_id.prodMk measurable_const)).const_mul _)).add
          (measurable_const.mul (Real.measurable_log.comp (π.measurable_prob a))))
  exists_bound := by
    refine ⟨M.costBound + (M.discount : ℝ) * ‖v‖ +
        |τ| * Real.log (Fintype.card A : ℝ), fun s ↦ ?_⟩
    have hsplit : ∑ a : A, π.prob s a * (M.actionValue v s a + τ * Real.log (π.prob s a)) =
        (∑ a : A, π.prob s a * M.actionValue v s a) + τ * negEntropy (π.prob s) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm (π.prob s _) τ,
        mul_assoc, ← Finset.mul_sum]
      rfl
    rw [hsplit]
    have h1 : |∑ a : A, π.prob s a * M.actionValue v s a| ≤
        M.costBound + (M.discount : ℝ) * ‖v‖ := by
      calc |∑ a : A, π.prob s a * M.actionValue v s a|
          ≤ ∑ a : A, |π.prob s a * M.actionValue v s a| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : A, π.prob s a * (M.costBound + (M.discount : ℝ) * ‖v‖) :=
            Finset.sum_le_sum fun a _ ↦ by
              rw [abs_mul, abs_of_nonneg (π.prob_pos s a).le]
              exact mul_le_mul_of_nonneg_left (M.abs_actionValue_le v s a) (π.prob_pos s a).le
        _ = M.costBound + (M.discount : ℝ) * ‖v‖ := by
            rw [← Finset.sum_mul, π.sum_prob s, one_mul]
    have hne := negEntropy_bounds (π.prob_pos s) (π.sum_prob s)
    have h2 : |τ * negEntropy (π.prob s)| ≤ |τ| * Real.log (Fintype.card A : ℝ) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg τ)
      rw [abs_of_nonpos hne.2]; linarith [hne.1]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

omit [MeasurableSingletonClass A] in
theorem softPolicyOperatorBM_contracting (τ : ℝ) (π : PosFinitePolicy S A) :
    ContractingWith M.discount (M.softPolicyOperatorBM τ π) := by
  refine ⟨M.discount_lt_one, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine (BoundedMeasurable.norm_le_iff (mul_nonneg M.discount_nonneg (norm_nonneg _))).mpr
    fun s ↦ ?_
  have hdiff : M.softPolicyOperatorBM τ π u s - M.softPolicyOperatorBM τ π v s =
      ∑ a : A, π.prob s a *
        ((M.discount : ℝ) * ∫ s', (u s' - v s') ∂M.transition (s, a)) := by
    change (∑ a : A, π.prob s a * (M.actionValue u s a + τ * Real.log (π.prob s a))) -
        (∑ a : A, π.prob s a * (M.actionValue v s a + τ * Real.log (π.prob s a))) = _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← mul_sub]
    congr 1
    dsimp only [actionValue]
    rw [integral_sub (u.integrable _) (v.integrable _)]
    ring
  change |M.softPolicyOperatorBM τ π u s - M.softPolicyOperatorBM τ π v s| ≤ _
  rw [hdiff]
  calc |∑ a : A, π.prob s a * ((M.discount : ℝ) * ∫ s', (u s' - v s') ∂M.transition (s, a))|
      ≤ ∑ a : A, |π.prob s a * ((M.discount : ℝ) * ∫ s', (u s' - v s') ∂M.transition (s, a))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : A, π.prob s a * ((M.discount : ℝ) * ‖u - v‖) :=
        Finset.sum_le_sum fun a _ ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg (π.prob_pos s a).le, abs_of_nonneg M.discount_nonneg]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ((u - v).abs_integral_le_norm _) M.discount_nonneg)
            (π.prob_pos s a).le
    _ = (M.discount : ℝ) * ‖u - v‖ := by rw [← Finset.sum_mul, π.sum_prob s, one_mul]

/-- Unique entropy-regularized policy value `V_τ^π : BoundedMeasurable S`. -/
noncomputable def softPolicyValueBM (τ : ℝ) (π : PosFinitePolicy S A) : BoundedMeasurable S :=
  (M.softPolicyOperatorBM_contracting τ π).fixedPoint _

omit [MeasurableSingletonClass A] in
theorem softPolicyValueBM_fixed (τ : ℝ) (π : PosFinitePolicy S A) :
    M.softPolicyOperatorBM τ π (M.softPolicyValueBM τ π) = M.softPolicyValueBM τ π :=
  (M.softPolicyOperatorBM_contracting τ π).fixedPoint_isFixedPt

omit [MeasurableSingletonClass A] in
theorem softPolicyOperatorBM_mono (τ : ℝ) (π : PosFinitePolicy S A)
    {u v : BoundedMeasurable S} (h : ∀ s, u s ≤ v s) (s : S) :
    M.softPolicyOperatorBM τ π u s ≤ M.softPolicyOperatorBM τ π v s := by
  dsimp only [softPolicyOperatorBM]
  refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (π.prob_pos s a).le
  have hi : ∫ s', u s' ∂M.transition (s, a) ≤ ∫ s', v s' ∂M.transition (s, a) :=
    integral_mono (u.integrable _) (v.integrable _) h
  dsimp only [actionValue]
  nlinarith [M.discount_nonneg]

omit [MeasurableSingletonClass A] in
theorem softPolicyValueBM_le_of_le_operator (τ : ℝ) (π : PosFinitePolicy S A)
    {v : BoundedMeasurable S} (h : ∀ s, M.softPolicyOperatorBM τ π v s ≤ v s) (s : S) :
    M.softPolicyValueBM τ π s ≤ v s := by
  have hiter (n : ℕ) : ∀ x, (M.softPolicyOperatorBM τ π)^[n] v x ≤ v x := by
    induction n with
    | zero => intro x; exact le_rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply']
      exact (M.softPolicyOperatorBM_mono τ π ih x).trans (h x)
  have htend := (M.softPolicyOperatorBM_contracting τ π).tendsto_iterate_fixedPoint v
  have hpt : Tendsto (fun n ↦ (M.softPolicyOperatorBM τ π)^[n] v s) atTop
      (𝓝 (M.softPolicyValueBM τ π s)) := by
    rw [Metric.tendsto_atTop] at htend ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := htend ε hε
    exact ⟨N, fun n hn ↦ by
      have := hN n hn
      rw [dist_eq_norm] at this
      rw [Real.dist_eq]
      exact ((BoundedMeasurable.abs_apply_le_norm _ s).trans_lt this)⟩
  exact le_of_tendsto hpt (Eventually.of_forall fun n ↦ hiter n s)

omit [MeasurableSingletonClass A] in
theorem le_softPolicyValueBM_of_operator_le (τ : ℝ) (π : PosFinitePolicy S A)
    {v : BoundedMeasurable S} (h : ∀ s, v s ≤ M.softPolicyOperatorBM τ π v s) (s : S) :
    v s ≤ M.softPolicyValueBM τ π s := by
  have hiter (n : ℕ) : ∀ x, v x ≤ (M.softPolicyOperatorBM τ π)^[n] v x := by
    induction n with
    | zero => intro x; exact le_rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply']
      exact (h x).trans (M.softPolicyOperatorBM_mono τ π ih x)
  have htend := (M.softPolicyOperatorBM_contracting τ π).tendsto_iterate_fixedPoint v
  have hpt : Tendsto (fun n ↦ (M.softPolicyOperatorBM τ π)^[n] v s) atTop
      (𝓝 (M.softPolicyValueBM τ π s)) := by
    rw [Metric.tendsto_atTop] at htend ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := htend ε hε
    exact ⟨N, fun n hn ↦ by
      have := hN n hn
      rw [dist_eq_norm] at this
      rw [Real.dist_eq]
      exact ((BoundedMeasurable.abs_apply_le_norm _ s).trans_lt this)⟩
  exact ge_of_tendsto hpt (Eventually.of_forall fun n ↦ hiter n s)

/-- Negative log-sum-exp soft Bellman operator `T_τ v(s) = -τ log (∑ a, exp(-Q_v(s, a) / τ))`. -/
noncomputable def softBellmanOperatorBM (τ : ℝ) (hτ : 0 < τ)
    (v : BoundedMeasurable S) : BoundedMeasurable S where
  toFun s := -τ * Real.log (∑ a : A, Real.exp (-M.actionValue v s a / τ))
  measurable_toFun :=
    measurable_const.mul (Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun a _ ↦
      Real.measurable_exp.comp (((M.measurable_cost.comp
        (measurable_id.prodMk measurable_const) |>.add
          ((((v.stronglyMeasurable.comp_measurable
            (measurable_snd (α := S × A))).integral_kernel_prod_right'
              (κ := M.transition)).measurable.comp
              (measurable_id.prodMk measurable_const)).const_mul _)).neg).div_const τ)))
  exists_bound := by
    refine ⟨M.costBound + (M.discount : ℝ) * ‖v‖ + τ * Real.log (Fintype.card A : ℝ), fun s ↦ ?_⟩
    set B := M.costBound + (M.discount : ℝ) * ‖v‖
    have hcard : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
    have hlo : Real.exp (-B / τ) ≤ ∑ a : A, Real.exp (-M.actionValue v s a / τ) := by
      let a₀ : A := Classical.arbitrary A
      refine (Real.exp_le_exp.mpr ?_).trans
        (Finset.single_le_sum (fun a _ ↦ (Real.exp_pos _).le) (Finset.mem_univ a₀))
      have ha₀ : M.actionValue v s a₀ ≤ B := (le_abs_self _).trans (M.abs_actionValue_le v s a₀)
      exact div_le_div_of_nonneg_right (neg_le_neg ha₀) hτ.le
    have hhi : ∑ a : A, Real.exp (-M.actionValue v s a / τ) ≤
        (Fintype.card A : ℝ) * Real.exp (B / τ) := by
      calc ∑ a : A, Real.exp (-M.actionValue v s a / τ)
          ≤ ∑ _a : A, Real.exp (B / τ) := Finset.sum_le_sum fun a _ ↦
            Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
              ((neg_le_abs _).trans (M.abs_actionValue_le v s a)) hτ.le)
        _ = _ := by simp
    have hlog_lo := Real.log_le_log (Real.exp_pos _) hlo
    rw [Real.log_exp] at hlog_lo
    have hlog_hi := Real.log_le_log (Finset.sum_pos (fun a _ ↦ Real.exp_pos _)
      Finset.univ_nonempty) hhi
    rw [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_hi
    have h1 : -τ * Real.log (∑ a : A, Real.exp (-M.actionValue v s a / τ)) ≤ B := by
      have := mul_le_mul_of_nonneg_left hlog_lo hτ.le
      rw [mul_div_cancel₀ _ hτ.ne'] at this; linarith
    have h2 : -(B + τ * Real.log (Fintype.card A : ℝ)) ≤
        -τ * Real.log (∑ a : A, Real.exp (-M.actionValue v s a / τ)) := by
      have := mul_le_mul_of_nonneg_left hlog_hi hτ.le
      rw [mul_add, mul_div_cancel₀ _ hτ.ne'] at this; linarith
    have hlogc_nn : 0 ≤ Real.log (Fintype.card A : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := A))
    rw [abs_le]
    exact ⟨by nlinarith, by nlinarith⟩

omit [TopologicalSpace A] [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- Softmax-log-sum-exp Lipschitz bound:
`|-τ log ∑ exp(-x/τ) - (-τ log ∑ exp(-y/τ))| ≤ sup_a |x a - y a|`. -/
theorem abs_neg_tau_lse_sub_le {τ : ℝ} (hτ : 0 < τ) (x y : A → ℝ) {ε : ℝ}
    (h : ∀ a, |x a - y a| ≤ ε) :
    |(-τ * Real.log (∑ a : A, Real.exp (-x a / τ))) -
      (-τ * Real.log (∑ a : A, Real.exp (-y a / τ)))| ≤ ε := by
  have hbound (x y : A → ℝ) (hxy : ∀ a, x a - y a ≤ ε) :
      (-τ * Real.log (∑ a : A, Real.exp (-x a / τ))) -
        (-τ * Real.log (∑ a : A, Real.exp (-y a / τ))) ≤ ε := by
    have hle : ∑ a : A, Real.exp (-y a / τ) ≤
        Real.exp (ε / τ) * ∑ a : A, Real.exp (-x a / τ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have : -y a / τ ≤ ε / τ + -x a / τ := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith [hxy a]) hτ.le
      exact this
    have hlog := Real.log_le_log (Finset.sum_pos (fun a _ ↦ Real.exp_pos _)
      Finset.univ_nonempty) hle
    rw [Real.log_mul (Real.exp_pos _).ne'
      (Finset.sum_pos (fun a _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hτ.le
    rw [mul_add, mul_div_cancel₀ _ hτ.ne'] at hmul; linarith
  refine abs_le.mpr ⟨?_, hbound x y fun a ↦ (abs_le.mp (h a)).2⟩
  have h1 := hbound y x fun a ↦ by have ha := (abs_le.mp (h a)).1; linarith
  linarith

omit [MeasurableSingletonClass A] in
theorem softBellmanOperatorBM_contracting (τ : ℝ) (hτ : 0 < τ) :
    ContractingWith M.discount (M.softBellmanOperatorBM τ hτ) := by
  refine ⟨M.discount_lt_one, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine (BoundedMeasurable.norm_le_iff (mul_nonneg M.discount_nonneg (norm_nonneg _))).mpr
    fun s ↦ abs_neg_tau_lse_sub_le hτ (M.actionValue u s) (M.actionValue v s) fun a ↦ by
      dsimp only [actionValue]
      have : M.cost s a + (M.discount : ℝ) * (∫ s', u s' ∂M.transition (s, a)) -
          (M.cost s a + (M.discount : ℝ) * ∫ s', v s' ∂M.transition (s, a)) =
          (M.discount : ℝ) * ∫ s', (u s' - v s') ∂M.transition (s, a) := by
        rw [integral_sub (u.integrable _) (v.integrable _)]; ring
      rw [this, abs_mul, abs_of_nonneg M.discount_nonneg]
      exact mul_le_mul_of_nonneg_left ((u - v).abs_integral_le_norm _) M.discount_nonneg

/-- Unique entropy-regularized optimal value function `V_τ* : BoundedMeasurable S`. -/
noncomputable def softOptimalValueBM (τ : ℝ) (hτ : 0 < τ) : BoundedMeasurable S :=
  (M.softBellmanOperatorBM_contracting τ hτ).fixedPoint _

omit [MeasurableSingletonClass A] in
theorem softOptimalValueBM_fixed (τ : ℝ) (hτ : 0 < τ) :
    M.softBellmanOperatorBM τ hτ (M.softOptimalValueBM τ hτ) = M.softOptimalValueBM τ hτ :=
  (M.softBellmanOperatorBM_contracting τ hτ).fixedPoint_isFixedPt

/-- Optimal Boltzmann policy `π_τ*(a | s) ∝ exp(-Q_τ*(s, a) / τ)`. -/
noncomputable def softOptimalPolicy (τ : ℝ) (hτ : 0 < τ) : PosFinitePolicy S A where
  prob s a := Real.exp (-M.actionValue (M.softOptimalValueBM τ hτ) s a / τ) /
    ∑ b : A, Real.exp (-M.actionValue (M.softOptimalValueBM τ hτ) s b / τ)
  measurable_prob a := by
    have hq_m (b : A) : Measurable (fun s ↦
        -M.actionValue (M.softOptimalValueBM τ hτ) s b / τ) :=
      (((M.measurable_cost.comp (measurable_id.prodMk measurable_const)).add
        ((((M.softOptimalValueBM τ hτ).stronglyMeasurable.comp_measurable
          (measurable_snd (α := S × A))).integral_kernel_prod_right'
            (κ := M.transition)).measurable.comp
            (measurable_id.prodMk measurable_const) |>.const_mul _)).neg).div_const τ
    exact (Real.measurable_exp.comp (hq_m a)).div
      (Finset.measurable_sum Finset.univ fun b _ ↦ Real.measurable_exp.comp (hq_m b))
  prob_pos s a := div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun b _ ↦ Real.exp_pos _) Finset.univ_nonempty)
  sum_prob s := by
    rw [← Finset.sum_div]
    exact div_self (Finset.sum_pos (fun b _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

omit [TopologicalSpace A] [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- Exact variational identity: for ANY `p ∈ Δ(A)` and ANY `q : A → ℝ`,
`∑ a, p a * (q a + τ * log (p a)) = -τ log (∑ b, exp(-q b / τ)) + τ * KL(p ‖ boltzmann q τ)`. -/
theorem expected_soft_eq_lse_add_kl {τ : ℝ} (hτ : 0 < τ) {p : A → ℝ}
    (hp_pos : ∀ a, 0 < p a) (hp_sum : ∑ a, p a = 1) (q : A → ℝ) :
    ∑ a : A, p a * (q a + τ * Real.log (p a)) =
      -τ * Real.log (∑ b : A, Real.exp (-q b / τ)) +
        τ * klDiv p (fun a ↦ Real.exp (-q a / τ) / ∑ b : A, Real.exp (-q b / τ)) := by
  set Z := ∑ b : A, Real.exp (-q b / τ)
  have hZ : 0 < Z := Finset.sum_pos (fun b _ ↦ Real.exp_pos _) Finset.univ_nonempty
  dsimp only [klDiv]
  rw [Finset.mul_sum]
  have hconst : -τ * Real.log Z = ∑ a : A, p a * (-τ * Real.log Z) := by
    rw [← Finset.sum_mul, hp_sum, one_mul]
  rw [hconst, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Real.log_div (hp_pos a).ne' (div_pos (Real.exp_pos _) hZ).ne',
    Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  field_simp [hτ.ne']; ring

omit [MeasurableSingletonClass A] in
/-- `V_τ*` is the exact soft value of the Boltzmann optimal policy `π_τ*`, and dominates every
`π : PosFinitePolicy S A`. -/
theorem softPolicyValueBM_softOptimalPolicy (τ : ℝ) (hτ : 0 < τ) :
    M.softPolicyValueBM τ (M.softOptimalPolicy τ hτ) = M.softOptimalValueBM τ hτ := by
  have hfix : M.softPolicyOperatorBM τ (M.softOptimalPolicy τ hτ) (M.softOptimalValueBM τ hτ) =
      M.softOptimalValueBM τ hτ := by
    ext s
    change ∑ a : A, (M.softOptimalPolicy τ hτ).prob s a *
        (M.actionValue (M.softOptimalValueBM τ hτ) s a +
          τ * Real.log ((M.softOptimalPolicy τ hτ).prob s a)) = _
    rw [expected_soft_eq_lse_add_kl hτ ((M.softOptimalPolicy τ hτ).prob_pos s)
      ((M.softOptimalPolicy τ hτ).sum_prob s)]
    change _ + τ * klDiv ((M.softOptimalPolicy τ hτ).prob s) ((M.softOptimalPolicy τ hτ).prob s) = _
    rw [klDiv_self, mul_zero, add_zero]
    exact congrArg (fun g : BoundedMeasurable S ↦ g s) (M.softOptimalValueBM_fixed τ hτ)
  ext s
  exact le_antisymm
    (M.softPolicyValueBM_le_of_le_operator τ _ (fun x ↦ (congrArg (· x) hfix).le) s)
    (M.le_softPolicyValueBM_of_operator_le τ _ (fun x ↦ (congrArg (· x) hfix).ge) s)

omit [MeasurableSingletonClass A] in
theorem softOptimalValueBM_le_softPolicyValueBM (τ : ℝ) (hτ : 0 < τ)
    (π : PosFinitePolicy S A) (s : S) :
    M.softOptimalValueBM τ hτ s ≤ M.softPolicyValueBM τ π s := by
  refine M.le_softPolicyValueBM_of_operator_le τ π (fun x ↦ ?_) s
  change _ ≤ ∑ a : A, π.prob x a *
      (M.actionValue (M.softOptimalValueBM τ hτ) x a + τ * Real.log (π.prob x a))
  rw [expected_soft_eq_lse_add_kl hτ (π.prob_pos x) (π.sum_prob x)]
  have hfix : -τ * Real.log (∑ b : A,
      Real.exp (-M.actionValue (M.softOptimalValueBM τ hτ) x b / τ)) =
      M.softOptimalValueBM τ hτ x :=
    congrArg (fun g : BoundedMeasurable S ↦ g x) (M.softOptimalValueBM_fixed τ hτ)
  rw [hfix]
  have hkl : 0 ≤ klDiv (π.prob x) (fun a ↦
      Real.exp (-M.actionValue (M.softOptimalValueBM τ hτ) x a / τ) /
        ∑ b : A, Real.exp (-M.actionValue (M.softOptimalValueBM τ hτ) x b / τ)) :=
    klDiv_nonneg_of_sum_eq_one (fun a ↦ (π.prob_pos x a).le) (π.sum_prob x)
      ((M.softOptimalPolicy τ hτ).prob_pos x) ((M.softOptimalPolicy τ hτ).sum_prob x)
  nlinarith

/-- One step of entropy-regularized NPG (`[cen2022]`):
`π'(a | s) = π(a | s)^{1 - η τ} * exp(-η * Q_τ^π(s, a)) / Z(s)`. -/
noncomputable def entropyNpgStep (τ η : ℝ) (π : PosFinitePolicy S A) : PosFinitePolicy S A where
  prob s a := mirrorStep (π.prob s)
    (fun b ↦ M.actionValue (M.softPolicyValueBM τ π) s b + τ * Real.log (π.prob s b)) η a
  measurable_prob a := by
    have hq_m (b : A) : Measurable (fun s ↦
        M.actionValue (M.softPolicyValueBM τ π) s b + τ * Real.log (π.prob s b)) :=
      ((M.measurable_cost.comp (measurable_id.prodMk measurable_const)).add
        ((((M.softPolicyValueBM τ π).stronglyMeasurable.comp_measurable
          (measurable_snd (α := S × A))).integral_kernel_prod_right'
            (κ := M.transition)).measurable.comp
            (measurable_id.prodMk measurable_const) |>.const_mul _)).add
        (measurable_const.mul (Real.measurable_log.comp (π.measurable_prob b)))
    exact ((π.measurable_prob a).mul (Real.measurable_exp.comp
      (measurable_const.mul (hq_m a)))).div
      (Finset.measurable_sum Finset.univ fun b _ ↦
        (π.measurable_prob b).mul (Real.measurable_exp.comp (measurable_const.mul (hq_m b))))
  prob_pos s a := mirrorStep_pos (π.prob_pos s) _ η a
  sum_prob s := sum_mirrorStep_eq_one (π.prob_pos s) _ η

/-- Iterated entropy-regularized NPG sequence. -/
noncomputable def entropyNpgSeq (τ η : ℝ) (π₀ : PosFinitePolicy S A) :
    ℕ → PosFinitePolicy S A
  | 0 => π₀
  | t + 1 => M.entropyNpgStep τ η (entropyNpgSeq τ η π₀ t)

omit [MeasurableSingletonClass A] in
/-- **Exact linear/geometric convergence of entropy-regularized NPG (`[cen2022]` Theorem 1).**
On an arbitrary measurable state space `S` and finite action space `A`, with **no state-coverage
assumption**, for every `τ > 0` and step size `0 < η ≤ 1 / τ`, the Lyapunov potential
`Ψ_t := sup_s ((V_τ^{π_t}(s) - V_τ*(s)) + τ * KL(π_τ*(s) ‖ π_t(s)))` contracts geometrically:
`0 ≤ V_τ^{π_t}(s) - V_τ*(s) ≤ (1 - η * τ * (1 - γ))^t * Ψ₀` and
`0 ≤ τ * KL(π_τ*(s) ‖ π_t(s)) ≤ (1 - η * τ * (1 - γ))^t * Ψ₀` for all `t : ℕ` and `s : S`.
This differs from [cen2022] by using cost minimization on arbitrary measurable state spaces `S`
and proving the exact combined value-plus-KL contraction. -/
@[main_result, cite cen2022 "Theorem 1, entropy-regularized NPG linear convergence"
  (relation := adapted)]
theorem entropy_npg_linear_convergence
    (τ η : ℝ) (hτ : 0 < τ) (hη : 0 < η) (hητ : η * τ ≤ 1)
    (π₀ : PosFinitePolicy S A) {Ψ₀ : ℝ}
    (hΨ₀ : ∀ s : S,
      (M.softPolicyValueBM τ π₀ s - M.softOptimalValueBM τ hτ s) +
        τ * klDiv ((M.softOptimalPolicy τ hτ).prob s) (π₀.prob s) ≤ Ψ₀) :
    let πstar := M.softOptimalPolicy τ hτ
    let seq := M.entropyNpgSeq τ η π₀
    ∀ (t : ℕ) (s : S),
      (M.softPolicyValueBM τ (seq t) s - M.softOptimalValueBM τ hτ s) +
        τ * klDiv (πstar.prob s) ((seq t).prob s) ≤
      (1 - η * τ * (1 - (M.discount : ℝ))) ^ t * Ψ₀ := by
  intro πstar seq t
  have hρ_nn : 0 ≤ 1 - η * τ * (1 - (M.discount : ℝ)) := by
    have : η * τ * (1 - (M.discount : ℝ)) ≤ 1 * 1 :=
      mul_le_mul hητ (by linarith [M.discount_nonneg]) M.one_sub_discount_pos.le zero_le_one
    linarith
  induction t with
  | zero => intro s; simpa [seq, entropyNpgSeq] using hΨ₀ s
  | succ t ih =>
    intro s
    set π := seq t
    set π' := M.entropyNpgStep τ η π
    set v := M.softPolicyValueBM τ π
    set vstar := M.softOptimalValueBM τ hτ
    let f (x : S) (a : A) : ℝ := M.actionValue v x a + τ * Real.log (π.prob x a)
    let Z (x : S) : ℝ := mirrorZ (π.prob x) (f x) η
    have hZ_pos (x : S) : 0 < Z x := mirrorZ_pos (π.prob_pos x) (f x) η
    have hEf_eq_v (x : S) : ∑ a : A, π.prob x a * f x a = v x :=
      congrArg (fun g : BoundedMeasurable S ↦ g x) (M.softPolicyValueBM_fixed τ π)
    have hlogZ_ge (x : S) : -η * v x ≤ Real.log (Z x) := by
      have hid := mirrorStep_three_point (π.prob_pos x) (fun a ↦ (π.prob_pos x a).le)
        (π.sum_prob x) (f x) η
      rw [hEf_eq_v x, klDiv_self, sub_zero] at hid
      have hkl : 0 ≤ klDiv (π.prob x) (mirrorStep (π.prob x) (f x) η) :=
        klDiv_nonneg_of_sum_eq_one (fun a ↦ (π.prob_pos x a).le) (π.sum_prob x)
          (π'.prob_pos x) (π'.sum_prob x)
      change η * v x + Real.log (Z x) = klDiv (π.prob x) (mirrorStep (π.prob x) (f x) η) at hid
      linarith
    have hT_le_x (x : S) : M.softPolicyOperatorBM τ π' v x ≤
        (1 - η * τ) * v x - τ * Real.log (Z x) := by
      have hlog_eq (a : A) :
          M.actionValue v x a + τ * Real.log (π'.prob x a) =
            (1 - η * τ) * f x a - τ * Real.log (Z x) := by
        dsimp only [π', entropyNpgStep, mirrorStep, f, Z]
        rw [Real.log_div (mul_pos (π.prob_pos x a) (Real.exp_pos _)).ne' (hZ_pos x).ne',
          Real.log_mul (π.prob_pos x a).ne' (Real.exp_pos _).ne', Real.log_exp]
        ring
      have hsum_eq : M.softPolicyOperatorBM τ π' v x =
          (1 - η * τ) * (∑ a : A, π'.prob x a * f x a) - τ * Real.log (Z x) := by
        change ∑ a : A, π'.prob x a * (M.actionValue v x a + τ * Real.log (π'.prob x a)) = _
        have hrew (a : A) : π'.prob x a * (M.actionValue v x a + τ * Real.log (π'.prob x a)) =
            (1 - η * τ) * (π'.prob x a * f x a) - π'.prob x a * (τ * Real.log (Z x)) := by
          rw [hlog_eq a]; ring
        simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          π'.sum_prob x, one_mul]
      have hEf'_le : ∑ a : A, π'.prob x a * f x a ≤ -η⁻¹ * Real.log (Z x) := by
        have hid := mirrorStep_three_point (π.prob_pos x) (fun a ↦ (π'.prob_pos x a).le)
          (π'.sum_prob x) (f x) η
        have hmp : mirrorStep (π.prob x) (f x) η = π'.prob x := rfl
        rw [hmp, klDiv_self, zero_sub] at hid
        have hkl := klDiv_nonneg_of_sum_eq_one (fun a ↦ (π'.prob_pos x a).le) (π'.sum_prob x)
          (π.prob_pos x) (π.sum_prob x)
        have hmul : η * (∑ a, π'.prob x a * f x a) ≤ -Real.log (Z x) := by
          change η * (∑ a, π'.prob x a * f x a) + Real.log (Z x) = _ at hid
          linarith
        calc ∑ a, π'.prob x a * f x a
            = η⁻¹ * (η * ∑ a, π'.prob x a * f x a) := by field_simp [hη.ne']
          _ ≤ η⁻¹ * (-Real.log (Z x)) := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hη.le)
          _ = -η⁻¹ * Real.log (Z x) := by ring
      have hmono := mul_le_mul_of_nonneg_left hEf'_le (by linarith : 0 ≤ 1 - η * τ)
      rw [hsum_eq]
      have hsimp : (1 - η * τ) * (-η⁻¹ * Real.log (Z x)) - τ * Real.log (Z x) =
          -η⁻¹ * Real.log (Z x) := by field_simp [hη.ne']; ring
      have hfinal : -η⁻¹ * Real.log (Z x) ≤ v x := by
        have := mul_le_mul_of_nonneg_left (hlogZ_ge x) (inv_nonneg.mpr hη.le)
        rw [show η⁻¹ * (-η * v x) = -v x by field_simp [hη.ne']] at this
        linarith
      calc (1 - η * τ) * (∑ a, π'.prob x a * f x a) - τ * Real.log (Z x)
          ≤ (1 - η * τ) * (-η⁻¹ * Real.log (Z x)) - τ * Real.log (Z x) := by linarith
        _ = (1 - η * τ) * v x - τ * Real.log (Z x) -
              (1 - η * τ) * (η⁻¹ * Real.log (Z x) + v x) := by field_simp [hη.ne']; ring
        _ ≤ (1 - η * τ) * v x - τ * Real.log (Z x) := by
              have hnn : 0 ≤ η⁻¹ * Real.log (Z x) + v x := by
                have := mul_le_mul_of_nonneg_left (hlogZ_ge x) (inv_nonneg.mpr hη.le)
                field_simp [hη.ne'] at this; linarith
              nlinarith
    have hT_le_v (x : S) : M.softPolicyOperatorBM τ π' v x ≤ v x := by
      have := hT_le_x x
      nlinarith [hlogZ_ge x]
    have hval_le_rhs : M.softPolicyValueBM τ π' s ≤ (1 - η * τ) * v s - τ * Real.log (Z s) := by
      have hfix : M.softPolicyValueBM τ π' s =
          M.softPolicyOperatorBM τ π' (M.softPolicyValueBM τ π') s :=
        (congrArg (fun g : BoundedMeasurable S ↦ g s) (M.softPolicyValueBM_fixed τ π')).symm
      rw [hfix]
      exact (M.softPolicyOperatorBM_mono τ π'
        (M.softPolicyValueBM_le_of_le_operator τ π' hT_le_v) s).trans (hT_le_x s)
    have hkl_id : -τ * Real.log (Z s) =
        η * τ * (∑ a : A, πstar.prob s a * (M.actionValue v s a + τ * Real.log (πstar.prob s a))) +
          τ * (1 - η * τ) * klDiv (πstar.prob s) (π.prob s) -
          τ * klDiv (πstar.prob s) (π'.prob s) := by
      have hid := mirrorStep_three_point (π.prob_pos s) (fun a ↦ (πstar.prob_pos s a).le)
        (πstar.sum_prob s) (f s) η
      have hsplit : ∑ a : A, πstar.prob s a * f s a =
          (∑ a : A, πstar.prob s a * (M.actionValue v s a + τ * Real.log (πstar.prob s a))) -
            τ * klDiv (πstar.prob s) (π.prob s) := by
        dsimp only [f, klDiv]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Real.log_div (πstar.prob_pos s a).ne' (π.prob_pos s a).ne']; ring
      rw [hsplit] at hid
      have hmul := congrArg (τ * ·) hid
      dsimp only [Z, π', entropyNpgStep] at *
      linarith
    have hstar_diff :
        (∑ a : A, πstar.prob s a * (M.actionValue v s a + τ * Real.log (πstar.prob s a))) -
          vstar s ≤ (M.discount : ℝ) * ((1 - η * τ * (1 - (M.discount : ℝ))) ^ t * Ψ₀) := by
      have hfix_star : ∑ a : A, πstar.prob s a *
          (M.actionValue vstar s a + τ * Real.log (πstar.prob s a)) = vstar s := by
        have h := congrArg (fun g : BoundedMeasurable S ↦ g s) (M.softPolicyValueBM_fixed τ πstar)
        rw [M.softPolicyValueBM_softOptimalPolicy τ hτ] at h
        exact h
      rw [← hfix_star, ← Finset.sum_sub_distrib]
      have hterm_eq (a : A) :
          πstar.prob s a * (M.actionValue v s a + τ * Real.log (πstar.prob s a)) -
            πstar.prob s a * (M.actionValue vstar s a + τ * Real.log (πstar.prob s a)) =
          πstar.prob s a * ((M.discount : ℝ) * ∫ s', (v s' - vstar s') ∂M.transition (s, a)) := by
        rw [← mul_sub]; congr 1; dsimp only [actionValue]
        rw [integral_sub (v.integrable _) (vstar.integrable _)]; ring
      simp_rw [hterm_eq]
      calc ∑ a : A, πstar.prob s a *
              ((M.discount : ℝ) * ∫ s', (v s' - vstar s') ∂M.transition (s, a))
          ≤ ∑ a : A, πstar.prob s a *
              ((M.discount : ℝ) * ((1 - η * τ * (1 - (M.discount : ℝ))) ^ t * Ψ₀)) :=
            Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (by
                calc ∫ s', (v s' - vstar s') ∂M.transition (s, a)
                    ≤ ∫ _s', ((1 - η * τ * (1 - (M.discount : ℝ))) ^ t * Ψ₀) ∂M.transition (s, a) :=
                      integral_mono ((v - vstar).integrable _) (integrable_const _) fun s' ↦ by
                        have hkl_nn : 0 ≤ klDiv (πstar.prob s') (π.prob s') :=
                          klDiv_nonneg_of_sum_eq_one (fun b ↦ (πstar.prob_pos s' b).le)
                            (πstar.sum_prob s') (π.prob_pos s') (π.sum_prob s')
                        nlinarith [ih s']
                  _ = _ := by simp) M.discount_nonneg) (πstar.prob_pos s a).le
        _ = (M.discount : ℝ) * ((1 - η * τ * (1 - (M.discount : ℝ))) ^ t * Ψ₀) := by
            rw [← Finset.sum_mul, πstar.sum_prob s, one_mul]
    have hcomb : (M.softPolicyValueBM τ π' s - vstar s) +
        τ * klDiv (πstar.prob s) (π'.prob s) ≤
        (1 - η * τ) * ((v s - vstar s) + τ * klDiv (πstar.prob s) (π.prob s)) +
          η * τ * ((M.discount : ℝ) * ((1 - η * τ * (1 - (M.discount : ℝ))) ^ t * Ψ₀)) := by
      have hmul_s := mul_le_mul_of_nonneg_left hstar_diff (mul_pos hη hτ).le
      linarith
    have h1 := mul_le_mul_of_nonneg_left (ih s) (by linarith : 0 ≤ 1 - η * τ)
    calc (M.softPolicyValueBM τ π' s - vstar s) + τ * klDiv (πstar.prob s) (π'.prob s)
        ≤ (1 - η * τ) * ((1 - η * τ * (1 - (M.discount : ℝ))) ^ t * Ψ₀) +
            η * τ * ((M.discount : ℝ) * ((1 - η * τ * (1 - (M.discount : ℝ))) ^ t * Ψ₀)) := by
          linarith
      _ = (1 - η * τ * (1 - (M.discount : ℝ))) ^ (t + 1) * Ψ₀ := by
          rw [pow_succ]; ring

omit [MeasurableSingletonClass A] in
/-- **Exact Soft Policy Iteration (`η = 1 / τ`) recovers geometric `γ^t` contraction
(`[cen2022]`).** This differs from [cen2022] by specializing Theorem 1 to cost minimization on
arbitrary measurable state spaces `S` and finite action spaces `A`. -/
@[main_result, cite cen2022 "Corollary 1, soft policy iteration rate" (relation := adapted)]
theorem entropy_npg_exact_spi_rate
    (τ : ℝ) (hτ : 0 < τ) (π₀ : PosFinitePolicy S A) {Ψ₀ : ℝ}
    (hΨ₀ : ∀ s : S,
      (M.softPolicyValueBM τ π₀ s - M.softOptimalValueBM τ hτ s) +
        τ * klDiv ((M.softOptimalPolicy τ hτ).prob s) (π₀.prob s) ≤ Ψ₀)
    (t : ℕ) (s : S) :
    M.softPolicyValueBM τ (M.entropyNpgSeq τ τ⁻¹ π₀ t) s - M.softOptimalValueBM τ hτ s ≤
      (M.discount : ℝ) ^ t * Ψ₀ := by
  have h := M.entropy_npg_linear_convergence τ τ⁻¹ hτ (inv_pos.mpr hτ)
    (by simp [hτ.ne']) π₀ hΨ₀ t s
  have hrate : 1 - τ⁻¹ * τ * (1 - (M.discount : ℝ)) = (M.discount : ℝ) := by
    field_simp [hτ.ne']; ring
  rw [hrate] at h
  have hkl_nn : 0 ≤ klDiv ((M.softOptimalPolicy τ hτ).prob s)
      ((M.entropyNpgSeq τ τ⁻¹ π₀ t).prob s) :=
    klDiv_nonneg_of_sum_eq_one (fun a ↦ ((M.softOptimalPolicy τ hτ).prob_pos s a).le)
      ((M.softOptimalPolicy τ hτ).sum_prob s)
      ((M.entropyNpgSeq τ τ⁻¹ π₀ t).prob_pos s)
      ((M.entropyNpgSeq τ τ⁻¹ π₀ t).sum_prob s)
  nlinarith

/-- **Unregularized suboptimality bound from entropy-regularized NPG (`[cen2022]`):**
for every `t : ℕ` and every stationary policy `π*`,
`V^{π_t}(μ) - V^{π*}(μ) ≤ τ * log |A| / (1 - γ) + (1 - η * τ * (1 - γ))^t * Ψ₀`.
This differs from [cen2022] by working on arbitrary measurable state spaces `S` under cost
minimization. -/
@[main_result, cite cen2022 "Theorem 1, unregularized suboptimality" (relation := adapted)]
theorem unregularized_value_gap_of_entropy_npg
    (τ η : ℝ) (hτ : 0 < τ) (hη : 0 < η) (hητ : η * τ ≤ 1)
    (π₀ πstar : PosFinitePolicy S A) (μ : Measure S) [IsProbabilityMeasure μ] {Ψ₀ : ℝ}
    (hΨ₀ : ∀ s : S,
      (M.softPolicyValueBM τ π₀ s - M.softOptimalValueBM τ hτ s) +
        τ * klDiv ((M.softOptimalPolicy τ hτ).prob s) (π₀.prob s) ≤ Ψ₀)
    (t : ℕ) :
    let πt := M.entropyNpgSeq τ η π₀ t
    M.discountedReturn (stationaryPolicy πt.toKernel) μ -
      M.discountedReturn (stationaryPolicy πstar.toKernel) μ ≤
      τ * Real.log (Fintype.card A : ℝ) / (1 - (M.discount : ℝ)) +
        (1 - η * τ * (1 - (M.discount : ℝ))) ^ t * Ψ₀ := by
  intro πt
  have hsoft_le_unreg (π : PosFinitePolicy S A) (s : S) :
      M.policyValueBM π.toKernel s - τ * Real.log (Fintype.card A : ℝ) / (1 - (M.discount : ℝ)) ≤
        M.softPolicyValueBM τ π s ∧
      M.softPolicyValueBM τ π s ≤ M.policyValueBM π.toKernel s := by
    constructor
    · refine M.le_softPolicyValueBM_of_operator_le τ π
        (v := M.policyValueBM π.toKernel - BoundedMeasurable.const S
          (τ * Real.log (Fintype.card A : ℝ) / (1 - (M.discount : ℝ)))) (fun x ↦ ?_) s
      have hfix : M.policyValueBM π.toKernel x =
          ∑ a : A, π.prob x a * M.actionValue (M.policyValueBM π.toKernel) x a := by
        have h := congrArg (fun g : BoundedMeasurable S ↦ g x) (M.policyValueBM_fixed π.toKernel)
        change ∫ a, M.actionValue (M.policyValueBM π.toKernel) x a ∂π.toKernel x = _ at h
        rw [π.integral_toKernel x] at h; exact h.symm
      change M.policyValueBM π.toKernel x -
          τ * Real.log (Fintype.card A : ℝ) / (1 - (M.discount : ℝ)) ≤
        ∑ a : A, π.prob x a *
          (M.actionValue (M.policyValueBM π.toKernel -
            BoundedMeasurable.const S
              (τ * Real.log (Fintype.card A : ℝ) / (1 - (M.discount : ℝ)))) x a +
            τ * Real.log (π.prob x a))
      have hsplit : ∑ a : A, π.prob x a *
            (M.actionValue (M.policyValueBM π.toKernel -
              BoundedMeasurable.const S
                (τ * Real.log (Fintype.card A : ℝ) / (1 - (M.discount : ℝ)))) x a +
              τ * Real.log (π.prob x a)) =
          (∑ a : A, π.prob x a * M.actionValue (M.policyValueBM π.toKernel) x a) -
            (M.discount : ℝ) * (τ * Real.log (Fintype.card A : ℝ) / (1 - (M.discount : ℝ))) +
            τ * negEntropy (π.prob x) := by
        have hsub (a : A) :
            M.actionValue (M.policyValueBM π.toKernel -
              BoundedMeasurable.const S
                (τ * Real.log (Fintype.card A : ℝ) / (1 - (M.discount : ℝ)))) x a =
            M.actionValue (M.policyValueBM π.toKernel) x a -
              (M.discount : ℝ) * (τ * Real.log (Fintype.card A : ℝ) / (1 - (M.discount : ℝ))) := by
          dsimp only [actionValue]
          have hsub_fn :
              (fun s' ↦ (⇑(M.policyValueBM π.toKernel) -
                ⇑(BoundedMeasurable.const S
                  (τ * Real.log (Fintype.card A : ℝ) / (1 - (M.discount : ℝ))))) s') =
              fun s' ↦ M.policyValueBM π.toKernel s' -
                τ * Real.log (Fintype.card A : ℝ) / (1 - (M.discount : ℝ)) := rfl
          rw [hsub_fn,
            integral_sub ((M.policyValueBM _).integrable _) (integrable_const _),
            integral_const]
          rw [probReal_univ, one_smul]; ring
        have hrew (a : A) :
            π.prob x a * (M.actionValue (M.policyValueBM π.toKernel -
              BoundedMeasurable.const S
                (τ * Real.log (Fintype.card A : ℝ) / (1 - (M.discount : ℝ)))) x a +
              τ * Real.log (π.prob x a)) =
            (π.prob x a * M.actionValue (M.policyValueBM π.toKernel) x a -
              π.prob x a * ((M.discount : ℝ) *
                (τ * Real.log (Fintype.card A : ℝ) / (1 - (M.discount : ℝ))))) +
              τ * (π.prob x a * Real.log (π.prob x a)) := by
          rw [hsub a]; ring
        simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          π.sum_prob x, one_mul, ← Finset.mul_sum]
        rfl
      rw [hsplit, ← hfix]
      have hne := (negEntropy_bounds (π.prob_pos x) (π.sum_prob x)).1
      have halg : τ * Real.log (Fintype.card A : ℝ) / (1 - (M.discount : ℝ)) -
          (M.discount : ℝ) * (τ * Real.log (Fintype.card A : ℝ) / (1 - (M.discount : ℝ))) =
          τ * Real.log (Fintype.card A : ℝ) := by
        field_simp [M.one_sub_discount_pos.ne']
      nlinarith
    · refine M.softPolicyValueBM_le_of_le_operator τ π (fun x ↦ ?_) s
      have hfix : M.policyValueBM π.toKernel x =
          ∑ a : A, π.prob x a * M.actionValue (M.policyValueBM π.toKernel) x a := by
        have h := congrArg (fun g : BoundedMeasurable S ↦ g x) (M.policyValueBM_fixed π.toKernel)
        change ∫ a, M.actionValue (M.policyValueBM π.toKernel) x a ∂π.toKernel x = _ at h
        rw [π.integral_toKernel x] at h; exact h.symm
      change ∑ a : A, π.prob x a *
          (M.actionValue (M.policyValueBM π.toKernel) x a + τ * Real.log (π.prob x a)) ≤
        M.policyValueBM π.toKernel x
      have hsplit : ∑ a : A, π.prob x a *
            (M.actionValue (M.policyValueBM π.toKernel) x a + τ * Real.log (π.prob x a)) =
          (∑ a : A, π.prob x a * M.actionValue (M.policyValueBM π.toKernel) x a) +
            τ * negEntropy (π.prob x) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm (π.prob x _) τ,
          mul_assoc, ← Finset.mul_sum]
        rfl
      rw [hsplit, ← hfix]
      nlinarith [(negEntropy_bounds (π.prob_pos x) (π.sum_prob x)).2]
  have hpt (s : S) : M.policyValueBM πt.toKernel s - M.policyValueBM πstar.toKernel s ≤
      τ * Real.log (Fintype.card A : ℝ) / (1 - (M.discount : ℝ)) +
        (1 - η * τ * (1 - (M.discount : ℝ))) ^ t * Ψ₀ := by
    have h1 := (hsoft_le_unreg πt s).1
    have h2 := (hsoft_le_unreg πstar s).2
    have h3 := M.softOptimalValueBM_le_softPolicyValueBM τ hτ πstar s
    have h4 := M.entropy_npg_linear_convergence τ η hτ hη hητ π₀ hΨ₀ t s
    have hkl_nn : 0 ≤ klDiv ((M.softOptimalPolicy τ hτ).prob s) (πt.prob s) :=
      klDiv_nonneg_of_sum_eq_one (fun a ↦ ((M.softOptimalPolicy τ hτ).prob_pos s a).le)
        ((M.softOptimalPolicy τ hτ).sum_prob s) (πt.prob_pos s) (πt.sum_prob s)
    nlinarith
  rw [M.discountedReturn_stationary_eq_integral_policyValueBM πt.toKernel,
    M.discountedReturn_stationary_eq_integral_policyValueBM πstar.toKernel,
    ← integral_sub ((M.policyValueBM _).integrable _) ((M.policyValueBM _).integrable _)]
  have hle := integral_mono
    ((M.policyValueBM πt.toKernel - M.policyValueBM πstar.toKernel).integrable μ)
    (integrable_const _) hpt
  rw [integral_const, probReal_univ, one_smul] at hle
  exact hle

end EntropyNPG

/-! ### Part 4: Smooth PL / Łojasiewicz `O(1/T)` descent rate (`15.19`) -/

/-- **Finite-time `O(1/T)` rate for smooth Łojasiewicz/PL policy gradient (`[agarwal2021]`).**
Whenever a nonnegative optimality gap sequence `Δ : ℕ → ℝ` satisfies the smooth-descent +
gradient-domination recursion `Δ (t + 1) ≤ Δ t - α * (Δ t)^2` (for `α > 0`), it converges at rate
`Δ T ≤ (α * T)⁻¹` for every `T ≥ 1`. This differs from [agarwal2021] by isolating the exact
algebraic `O(1/T)` recurrence for reuse across softmax and parameterized PG instantiations. -/
@[main_result, cite agarwal2021 "Theorem 5.1, softmax PG O(1/T) rate" (relation := adapted)]
theorem pg_smooth_pl_rate_inv_steps (Δ : ℕ → ℝ) {α : ℝ} (hα : 0 < α)
    (hnn : ∀ t, 0 ≤ Δ t) (hrec : ∀ t, Δ (t + 1) ≤ Δ t - α * (Δ t) ^ 2)
    {T : ℕ} (hT : 0 < T) :
    Δ T ≤ (α * (T : ℝ))⁻¹ := by
  by_cases h0 : Δ T = 0
  · rw [h0]; exact inv_nonneg.mpr (mul_pos hα (by exact_mod_cast hT)).le
  · have hanti (t k : ℕ) : Δ (t + k) ≤ Δ t := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hs : Δ (t + k + 1) ≤ Δ (t + k) := by nlinarith [hrec (t + k), sq_nonneg (Δ (t + k))]
        exact hs.trans ih
    have hpos (t : ℕ) (ht : t ≤ T) : 0 < Δ t := by
      have hle : Δ T ≤ Δ t := by
        simpa [Nat.add_sub_of_le ht] using hanti t (T - t)
      exact lt_of_lt_of_le (lt_of_le_of_ne (hnn T) (Ne.symm h0)) hle
    have hinv_step (t : ℕ) (ht : t < T) : α ≤ (Δ (t + 1))⁻¹ - (Δ t)⁻¹ := by
      have ht1 := hpos (t + 1) ht
      have ht0 := hpos t ht.le
      have h1 : Δ (t + 1) ≤ Δ t * (1 - α * Δ t) := by linarith [hrec t]
      have h2 : Δ (t + 1) * (1 + α * Δ t) ≤ Δ t := by
        calc Δ (t + 1) * (1 + α * Δ t)
            ≤ Δ t * (1 - α * Δ t) * (1 + α * Δ t) :=
              mul_le_mul_of_nonneg_right h1 (by linarith [mul_pos hα ht0])
          _ = Δ t * (1 - (α * Δ t) ^ 2) := by ring
          _ ≤ Δ t * 1 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (α * Δ t)]) ht0.le
          _ = Δ t := mul_one _
      have h3 : (1 + α * Δ t) / Δ t ≤ (Δ (t + 1))⁻¹ := by
        rw [div_le_iff₀ ht0, ← div_eq_inv_mul]
        rw [le_div_iff₀ ht1]; linarith
      have : (1 + α * Δ t) / Δ t = (Δ t)⁻¹ + α := by field_simp [ht0.ne']
      linarith
    have hsum : (T : ℝ) * α ≤ (Δ T)⁻¹ - (Δ 0)⁻¹ := by
      calc (T : ℝ) * α = ∑ _t ∈ Finset.range T, α := by simp
        _ ≤ ∑ t ∈ Finset.range T, ((Δ (t + 1))⁻¹ - (Δ t)⁻¹) :=
            Finset.sum_le_sum fun t ht ↦ hinv_step t (Finset.mem_range.mp ht)
        _ = (Δ T)⁻¹ - (Δ 0)⁻¹ := Finset.sum_range_sub (fun t ↦ (Δ t)⁻¹) T
    have hinv_ge : α * (T : ℝ) ≤ (Δ T)⁻¹ := by
      have h0nn : 0 ≤ (Δ 0)⁻¹ := inv_nonneg.mpr (hnn 0)
      linarith
    have hTpos : 0 < α * (T : ℝ) := mul_pos hα (by exact_mod_cast hT)
    exact (le_inv_comm₀ hTpos (hpos T le_rfl)).mp hinv_ge

end OptimizationDynamics.GeneralMDP
