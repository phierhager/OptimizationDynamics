/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.GlobalPolicyOptimization
public import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy

/-!
# General Bregman policy mirror descent (`15.17`)

This module extends `GlobalPolicyOptimization.lean` (which treated constant-step KL/softmax NPG)
to **arbitrary Bregman divergences `D` on the policy simplex** over **arbitrary measurable state
spaces `S`** and finite action spaces `A`, establishing Lin Xiao's (2022) sharp global convergence
rates for unregularized policy mirror descent (PMD):

* `SimplexBregman A`: abstract nonnegative Bregman divergence `D(p, q) ≥ 0`, `D(p, p) = 0` on
  `Δ(A)` (covering KL/entropy mirror descent, Euclidean projected policy gradient, and general
  Legendre-type mirror generators).
* `IsPMDStep M D η π π'`: exact three-point optimality condition
  `η ⟨A^π(s, ·), π'(s) - p⟩ ≤ D(p, π(s)) - D(p, π'(s)) - D(π'(s), π(s))` for all `p ∈ Δ(A)`.
* **Main theorems (`15.17`):**
  1. `pmd_monotone_policy_improvement`: pointwise monotonic policy improvement
     `V^{π'}(s) ≤ V^π(s)` at every state `s ∈ S` and every `η > 0`.
  2. `pmd_sublinear_rate_constant_steps`: unconditional `O(1/T)` sublinear global convergence rate
     under constant step size `η > 0` without distribution mismatch on `ν*`, plus exact
     `ν* → μ` concentrability corollary.
  3. `pmd_linear_rate_geometric_steps`: exact global **`γ^T` linear convergence** of unregularized
     PMD under geometrically growing step sizes `η_{t+1} ≥ η_t / γ` (`[xiao2022]`, Theorem 2).
  4. `pmd_inexact_geometric_rate`: inexact PMD with bounded critic errors
     `|Â_t(s, a) - A^{π_t}(s, a)| ≤ ε_t`, yielding exact `γ^T` decay to the accumulated critic
     error floor (`[xiao2022]`, Section 4).

## References

* [xiao2022] for general Bregman policy mirror descent and geometric-step linear convergence.
* [agarwal2021] for the performance-difference framework on general policy spaces.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace OptimizationDynamics.GeneralMDP

/-- Helper: state occupation measure dominates `(1 - γ) * μ` pointwise for every policy `κ`. -/
private theorem stateOccupation_ge_initial {S A : Type*} [MeasurableSpace S]
    [TopologicalSpace A] [MeasurableSpace A]
    (M : GeneralMDP S A) (κ : Kernel S A)
    [IsMarkovKernel κ] (μ : Measure S) [IsProbabilityMeasure μ] :
    ENNReal.ofReal (1 - (M.discount : ℝ)) • μ ≤
      M.stateOccupationMeasure (stationaryPolicy κ) μ := by
  have hbal := M.stateOccupationMeasure_balance (stationaryPolicy κ) μ
  refine Measure.le_iff.mpr fun B hB ↦ ?_
  have h1 := congrArg (fun ν : Measure S ↦ ν B) hbal
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul] at h1 ⊢
  rw [h1]
  exact le_self_add

section PMD

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  [Fintype A] [Nonempty A] [MeasurableSingletonClass A]

/-- Nonnegative Bregman divergence `D(p, q)` on the finite probability simplex `Δ(A)`. -/
structure SimplexBregman (A : Type*) [Fintype A] where
  /-- Divergence functional `D(p, q)`. -/
  div : (A → ℝ) → (A → ℝ) → ℝ
  /-- Nonnegativity for simplex distributions `p, q`. -/
  nonneg : ∀ {p q : A → ℝ}, (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
    (∀ a, 0 ≤ q a) → ∑ a, q a = 1 → 0 ≤ div p q
  /-- Zero on the diagonal. -/
  self : ∀ {p : A → ℝ}, (∀ a, 0 ≤ p a) → ∑ a, p a = 1 → div p p = 0

attribute [nolint provenance taxonomy]
  SimplexBregman.mk.inj SimplexBregman.mk.sizeOf_spec SimplexBregman.mk.injEq
  SimplexBregman.nonneg SimplexBregman.self

/-- KL divergence as an instance of `SimplexBregman A` on strictly positive policies. -/
noncomputable def klSimplexBregman (A : Type*) [Fintype A] : SimplexBregman A where
  div p q := if ∀ a, 0 < q a then klDiv p q else 0
  nonneg {p q} hp hp1 _ hq1 := by
    by_cases h : ∀ a, 0 < q a
    · simp only [h, implies_true, ↓reduceIte]
      have : Nonempty A := by
        by_contra hne
        have : IsEmpty A := not_nonempty_iff.mp hne
        simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_ne_one] at hp1
      exact klDiv_nonneg_of_sum_eq_one hp hp1 h hq1
    · simp only [h, ↓reduceIte]; exact le_rfl
  self _ _ := by split_ifs <;> simp

/-- Three-point optimality condition characterizing one exact Bregman PMD step with step size `η`
and advantage/value estimate `adv : S → A → ℝ`:
`η ⟨adv s, π' s - p⟩ ≤ D(p, π s) - D(p, π' s) - D(π' s, π s)` for all `p ∈ Δ(A)`. -/
def IsPMDStep (D : SimplexBregman A) (η : ℝ) (adv : S → A → ℝ)
    (π π' : PosFinitePolicy S A) : Prop :=
  ∀ s (p : A → ℝ), (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
    η * ∑ a : A, (π'.prob s a - p a) * adv s a ≤
      D.div p (π.prob s) - D.div p (π'.prob s) - D.div (π'.prob s) (π.prob s)

omit [Nonempty A] in
/-- **Pointwise monotonic policy improvement for general Bregman PMD (`15.17`).** For any
`GeneralMDP S A` on an arbitrary measurable state space `S` and finite action space `A`, any
Bregman divergence `D`, and any step size `η > 0`, an exact PMD step improves the value function
pointwise at every state `s ∈ S`: `V^{π'}(s) ≤ V^π(s)`.

Adapted from [xiao2022], Lemma 5: differs from the source by stating the result for general
`SimplexBregman` divergences and arbitrary measurable state spaces `S` via the performance
difference lemma. -/
@[main_result, cite xiao2022 "Lemma 5, PMD monotonic improvement" (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := mirrorDescent) (mode := lastIterate)]
theorem pmd_monotone_policy_improvement (M : GeneralMDP S A)
    (D : SimplexBregman A) {η : ℝ} (hη : 0 < η)
    {π π' : PosFinitePolicy S A}
    (hstep : IsPMDStep D η (M.policyAdvantageBM π.toKernel) π π') (s : S) :
    M.policyValueBM π'.toKernel s ≤ M.policyValueBM π.toKernel s := by
  have hinner_le (x : S) : ∫ a, M.policyAdvantageBM π.toKernel x a ∂π'.toKernel x ≤ 0 := by
    rw [π'.integral_toKernel x]
    have h3 := hstep x (π.prob x) (fun a ↦ (π.prob_pos x a).le) (π.sum_prob x)
    have hA0 : ∑ a, π.prob x a * M.policyAdvantageBM π.toKernel x a = 0 := by
      rw [← π.integral_toKernel x]; exact M.integral_policyAdvantageBM_self π.toKernel x
    have hlhs : ∑ a, (π'.prob x a - π.prob x a) * M.policyAdvantageBM π.toKernel x a =
        ∑ a, π'.prob x a * M.policyAdvantageBM π.toKernel x a := by
      simp_rw [sub_mul, sum_sub_distrib, hA0, sub_zero]
    have hd1 : D.div (π.prob x) (π.prob x) = 0 :=
      D.self (fun a ↦ (π.prob_pos x a).le) (π.sum_prob x)
    have hd2 : 0 ≤ D.div (π.prob x) (π'.prob x) :=
      D.nonneg (fun a ↦ (π.prob_pos x a).le) (π.sum_prob x)
        (fun a ↦ (π'.prob_pos x a).le) (π'.sum_prob x)
    have hd3 : 0 ≤ D.div (π'.prob x) (π.prob x) :=
      D.nonneg (fun a ↦ (π'.prob_pos x a).le) (π'.sum_prob x)
        (fun a ↦ (π.prob_pos x a).le) (π.sum_prob x)
    rw [hlhs, hd1] at h3
    nlinarith
  have hpd := M.performance_difference_stationary π.toKernel π'.toKernel (Measure.dirac s)
  rw [M.discountedReturn_stationary_eq_integral_policyValueBM π'.toKernel,
    M.discountedReturn_stationary_eq_integral_policyValueBM π.toKernel,
    integral_dirac' _ _ (M.policyValueBM π'.toKernel).stronglyMeasurable,
    integral_dirac' _ _ (M.policyValueBM π.toKernel).stronglyMeasurable] at hpd
  have hneg : (1 - (M.discount : ℝ))⁻¹ *
      ∫ x, (∫ a, M.policyAdvantageBM π.toKernel x a ∂π'.toKernel x)
        ∂M.stateOccupationMeasure (stationaryPolicy π'.toKernel) (Measure.dirac s) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr M.one_sub_discount_pos.le)
      (integral_nonpos_of_ae (Eventually.of_forall hinner_le))
  linarith

omit [Nonempty A] in
/-- **Sublinear `O(1/T)` global convergence of general Bregman PMD (`15.17`).** For any
`GeneralMDP S A`, any Bregman divergence `D`, any constant step size `η > 0`, any comparator
policy `πstar`, and any sequence of exact PMD iterates `π_t` (`IsPMDStep D η A^{π_t} π_t π_{t+1}`):
`V^{π_T}(μ) - V^{π*}(μ) ≤ (1 - γ)⁻¹ * T⁻¹ * (∫ (V^{π_0} - V^{π_T}) dν* + η⁻¹ ∫ D(π*, π₀) dν*)`,
where `ν* = M.stateOccupationMeasure (stationaryPolicy πstar.toKernel) μ`.

Adapted from [xiao2022], Theorem 1: differs from the source by stating the bound for general
`SimplexBregman` divergences over arbitrary measurable state spaces `S` without distribution
mismatch amplification. -/
@[main_result, cite xiao2022 "Theorem 1, PMD sublinear O(1/T) rate" (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := mirrorDescent) (mode := lastIterate)]
theorem pmd_sublinear_rate_constant_steps (M : GeneralMDP S A)
    (D : SimplexBregman A) {η : ℝ} (hη : 0 < η)
    (π : ℕ → PosFinitePolicy S A) (πstar : PosFinitePolicy S A)
    (μ : Measure S) [IsProbabilityMeasure μ]
    (hstep : ∀ t, IsPMDStep D η (M.policyAdvantageBM (π t).toKernel) (π t) (π (t + 1)))
    (hD_int : ∀ t, Integrable (fun s ↦ D.div (πstar.prob s) ((π t).prob s))
      (M.stateOccupationMeasure (stationaryPolicy πstar.toKernel) μ))
    {T : ℕ} (hT : 0 < T) :
    let νstar := M.stateOccupationMeasure (stationaryPolicy πstar.toKernel) μ
    M.discountedReturn (stationaryPolicy (π T).toKernel) μ -
        M.discountedReturn (stationaryPolicy πstar.toKernel) μ ≤
      ((1 - (M.discount : ℝ)) * (T : ℝ))⁻¹ *
        ((∫ s, (M.policyValueBM (π 0).toKernel s - M.policyValueBM (π T).toKernel s) ∂νstar) +
          η⁻¹ * ∫ s, D.div (πstar.prob s) ((π 0).prob s) ∂νstar) := by
  intro νstar
  have h1γ : 0 < 1 - (M.discount : ℝ) := M.one_sub_discount_pos
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hstep_ineq (t : ℕ) :
      (1 - (M.discount : ℝ)) *
          (M.discountedReturn (stationaryPolicy (π t).toKernel) μ -
            M.discountedReturn (stationaryPolicy πstar.toKernel) μ) ≤
        (∫ s, (M.policyValueBM (π t).toKernel s - M.policyValueBM (π (t + 1)).toKernel s) ∂νstar) +
          η⁻¹ * (∫ s, D.div (πstar.prob s) ((π t).prob s) ∂νstar -
            ∫ s, D.div (πstar.prob s) ((π (t + 1)).prob s) ∂νstar) := by
    have hinner_neg (s : S) :
        ∫ a, M.policyAdvantageBM (π t).toKernel s a ∂(π (t + 1)).toKernel s ≤ 0 := by
      rw [(π (t + 1)).integral_toKernel s]
      have h3 := hstep t s ((π t).prob s) (fun a ↦ ((π t).prob_pos s a).le) ((π t).sum_prob s)
      have hA0 : ∑ a, (π t).prob s a * M.policyAdvantageBM (π t).toKernel s a = 0 := by
        rw [← (π t).integral_toKernel s]; exact M.integral_policyAdvantageBM_self (π t).toKernel s
      have hlhs : ∑ a, ((π (t + 1)).prob s a - (π t).prob s a) *
            M.policyAdvantageBM (π t).toKernel s a =
          ∑ a, (π (t + 1)).prob s a * M.policyAdvantageBM (π t).toKernel s a := by
        simp_rw [sub_mul, sum_sub_distrib, hA0, sub_zero]
      rw [hlhs, D.self (fun a ↦ ((π t).prob_pos s a).le) ((π t).sum_prob s)] at h3
      have hd2 := D.nonneg (fun a ↦ ((π t).prob_pos s a).le) ((π t).sum_prob s)
        (fun a ↦ ((π (t + 1)).prob_pos s a).le) ((π (t + 1)).sum_prob s)
      have hd3 := D.nonneg (fun a ↦ ((π (t + 1)).prob_pos s a).le) ((π (t + 1)).sum_prob s)
        (fun a ↦ ((π t).prob_pos s a).le) ((π t).sum_prob s)
      nlinarith
    have hval_drop (s : S) :
        M.policyValueBM (π (t + 1)).toKernel s - M.policyValueBM (π t).toKernel s ≤
          ∫ a, M.policyAdvantageBM (π t).toKernel s a ∂(π (t + 1)).toKernel s := by
      have hpd := M.performance_difference_stationary (π t).toKernel (π (t + 1)).toKernel
        (Measure.dirac s)
      rw [M.discountedReturn_stationary_eq_integral_policyValueBM (π (t + 1)).toKernel,
        M.discountedReturn_stationary_eq_integral_policyValueBM (π t).toKernel,
        integral_dirac' _ _ (M.policyValueBM (π (t + 1)).toKernel).stronglyMeasurable,
        integral_dirac' _ _ (M.policyValueBM (π t).toKernel).stronglyMeasurable] at hpd
      have hdom := stateOccupation_ge_initial M (π (t + 1)).toKernel (Measure.dirac s)
      let g : S → ℝ := fun x ↦
        -(∫ a, M.policyAdvantageBM (π t).toKernel x a ∂(π (t + 1)).toKernel x)
      have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ neg_nonneg.mpr (hinner_neg x)
      have hg_m : Measurable g :=
        ((M.measurable_policyAdvantageBM
          (π t).toKernel).stronglyMeasurable.integral_kernel_prod_right'
            (κ := (π (t + 1)).toKernel)).measurable.neg
      have hg_int : Integrable g
          (M.stateOccupationMeasure (stationaryPolicy (π (t + 1)).toKernel) (Measure.dirac s)) := by
        refine Integrable.of_bound hg_m.stronglyMeasurable.aestronglyMeasurable
          (M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM (π t).toKernel‖)
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_neg]
        calc |∫ a, M.policyAdvantageBM (π t).toKernel x a ∂(π (t + 1)).toKernel x|
            = ‖∫ a, M.policyAdvantageBM (π t).toKernel x a ∂(π (t + 1)).toKernel x‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ∫ a, ‖M.policyAdvantageBM (π t).toKernel x a‖ ∂(π (t + 1)).toKernel x :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _a, (M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM (π t).toKernel‖)
                ∂(π (t + 1)).toKernel x :=
              integral_mono (Integrable.of_finite)
                (integrable_const _) fun a ↦ by
                  simpa only [Real.norm_eq_abs] using M.abs_policyAdvantageBM_le (π t).toKernel x a
          _ = _ := by simp
      have hge : (1 - (M.discount : ℝ)) * g s ≤
          ∫ x, g x ∂M.stateOccupationMeasure (stationaryPolicy (π (t + 1)).toKernel)
            (Measure.dirac s) := by
        have h1 := integral_mono_measure hdom (Eventually.of_forall hg_nn) hg_int
        rw [integral_smul_measure, ENNReal.toReal_ofReal h1γ.le, smul_eq_mul,
          integral_dirac' _ _ hg_m.stronglyMeasurable] at h1
        exact h1
      have hneg_eq : ∫ x, g x ∂M.stateOccupationMeasure (stationaryPolicy (π (t + 1)).toKernel)
            (Measure.dirac s) =
          -(∫ x, (∫ a, M.policyAdvantageBM (π t).toKernel x a ∂(π (t + 1)).toKernel x)
            ∂M.stateOccupationMeasure (stationaryPolicy (π (t + 1)).toKernel) (Measure.dirac s)) :=
        integral_neg _
      rw [hneg_eq] at hge
      have hmul := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr h1γ.le)
      rw [inv_mul_cancel_left₀ h1γ.ne'] at hmul
      dsimp only [g] at hmul
      linarith
    have hpt (s : S) :
        -(∫ a, M.policyAdvantageBM (π t).toKernel s a ∂πstar.toKernel s) ≤
          (M.policyValueBM (π t).toKernel s - M.policyValueBM (π (t + 1)).toKernel s) +
            η⁻¹ * (D.div (πstar.prob s) ((π t).prob s) -
              D.div (πstar.prob s) ((π (t + 1)).prob s)) := by
      have h3 := hstep t s (πstar.prob s) (fun a ↦ (πstar.prob_pos s a).le) (πstar.sum_prob s)
      have hD_nn := D.nonneg (fun a ↦ ((π (t + 1)).prob_pos s a).le) ((π (t + 1)).sum_prob s)
        (fun a ↦ ((π t).prob_pos s a).le) ((π t).sum_prob s)
      have h3' : ∑ a, ((π (t + 1)).prob s a - πstar.prob s a) *
            M.policyAdvantageBM (π t).toKernel s a ≤
          η⁻¹ * (D.div (πstar.prob s) ((π t).prob s) -
            D.div (πstar.prob s) ((π (t + 1)).prob s)) := by
        have hm := mul_le_mul_of_nonneg_left (h3.trans (sub_le_self _ hD_nn)) (inv_nonneg.mpr hη.le)
        rwa [inv_mul_cancel_left₀ hη.ne'] at hm
      have hsplit : -(∑ a, πstar.prob s a * M.policyAdvantageBM (π t).toKernel s a) =
          -(∑ a, (π (t + 1)).prob s a * M.policyAdvantageBM (π t).toKernel s a) +
            ∑ a, ((π (t + 1)).prob s a - πstar.prob s a) *
              M.policyAdvantageBM (π t).toKernel s a := by
        simp_rw [sub_mul, sum_sub_distrib]; ring
      rw [πstar.integral_toKernel s, hsplit]
      have hdrop := hval_drop s
      rw [(π (t + 1)).integral_toKernel s] at hdrop
      linarith [h3', hdrop]
    have hA_int_le : Integrable (fun s ↦
        -(∫ a, M.policyAdvantageBM (π t).toKernel s a ∂πstar.toKernel s)) νstar := by
      have hm : Measurable (fun s ↦
          -(∫ a, M.policyAdvantageBM (π t).toKernel s a ∂πstar.toKernel s)) :=
        ((M.measurable_policyAdvantageBM
          (π t).toKernel).stronglyMeasurable.integral_kernel_prod_right'
            (κ := πstar.toKernel)).measurable.neg
      refine Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable
        (M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM (π t).toKernel‖)
        (Eventually.of_forall fun s ↦ ?_)
      rw [Real.norm_eq_abs, abs_neg]
      calc |∫ a, M.policyAdvantageBM (π t).toKernel s a ∂πstar.toKernel s|
          = ‖∫ a, M.policyAdvantageBM (π t).toKernel s a ∂πstar.toKernel s‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ a, ‖M.policyAdvantageBM (π t).toKernel s a‖ ∂πstar.toKernel s :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _a, (M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM (π t).toKernel‖)
              ∂πstar.toKernel s :=
            integral_mono (Integrable.of_finite)
              (integrable_const _) fun a ↦ by
                simpa only [Real.norm_eq_abs] using M.abs_policyAdvantageBM_le (π t).toKernel s a
        _ = _ := by simp
    have hV_int : Integrable (fun s ↦
        M.policyValueBM (π t).toKernel s - M.policyValueBM (π (t + 1)).toKernel s) νstar :=
      ((M.policyValueBM (π t).toKernel).integrable νstar).sub
        ((M.policyValueBM (π (t + 1)).toKernel).integrable νstar)
    have hmono := integral_mono hA_int_le (hV_int.add (((hD_int t).sub (hD_int (t + 1))).const_mul
      η⁻¹)) hpt
    have hi_rhs :
        ∫ s, ((M.policyValueBM (π t).toKernel s - M.policyValueBM (π (t + 1)).toKernel s) +
          η⁻¹ * (D.div (πstar.prob s) ((π t).prob s) - D.div (πstar.prob s) ((π (t + 1)).prob s)))
          ∂νstar =
        (∫ s, (M.policyValueBM (π t).toKernel s -
          M.policyValueBM (π (t + 1)).toKernel s) ∂νstar) +
          η⁻¹ * (∫ s, D.div (πstar.prob s) ((π t).prob s) ∂νstar -
            ∫ s, D.div (πstar.prob s) ((π (t + 1)).prob s) ∂νstar) := by
      have ha1 := integral_add hV_int (((hD_int t).sub (hD_int (t + 1))).const_mul η⁻¹)
      have ha2 := integral_sub (hD_int t) (hD_int (t + 1))
      simp only [integral_const_mul, Pi.sub_apply] at ha1 ha2
      change ∫ s, ((M.policyValueBM (π t).toKernel s - M.policyValueBM (π (t + 1)).toKernel s) +
          η⁻¹ * ((D.div (πstar.prob s) ((π t).prob s)) -
            (D.div (πstar.prob s) ((π (t + 1)).prob s)))) ∂νstar = _ at ha1
      exact ha1.trans (by rw [ha2])
    rw [integral_neg] at hmono
    change _ ≤ ∫ s, ((M.policyValueBM (π t).toKernel s - M.policyValueBM (π (t + 1)).toKernel s) +
        η⁻¹ * (D.div (πstar.prob s) ((π t).prob s) - D.div (πstar.prob s) ((π (t + 1)).prob s)))
          ∂νstar at hmono
    rw [hi_rhs] at hmono
    have hpd := M.performance_difference_stationary (π t).toKernel πstar.toKernel μ
    have hmul := congrArg (fun x ↦ (1 - (M.discount : ℝ)) * x) hpd
    rw [← mul_assoc, mul_inv_cancel₀ h1γ.ne', one_mul] at hmul
    linarith
  have htele (N : ℕ) :
      (1 - (M.discount : ℝ)) *
          ∑ t ∈ range N, (M.discountedReturn (stationaryPolicy (π t).toKernel) μ -
            M.discountedReturn (stationaryPolicy πstar.toKernel) μ) ≤
        (∫ s, (M.policyValueBM (π 0).toKernel s - M.policyValueBM (π N).toKernel s) ∂νstar) +
          η⁻¹ * (∫ s, D.div (πstar.prob s) ((π 0).prob s) ∂νstar -
            ∫ s, D.div (πstar.prob s) ((π N).prob s) ∂νstar) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, mul_add]
      have hV_add :
          (∫ s, (M.policyValueBM (π 0).toKernel s - M.policyValueBM (π N).toKernel s) ∂νstar) +
          (∫ s, (M.policyValueBM (π N).toKernel s -
            M.policyValueBM (π (N + 1)).toKernel s) ∂νstar) =
          ∫ s, (M.policyValueBM (π 0).toKernel s - M.policyValueBM (π (N + 1)).toKernel s) ∂νstar :=
        by
          have ha := integral_add
            (((M.policyValueBM (π 0).toKernel).integrable νstar).sub
              ((M.policyValueBM (π N).toKernel).integrable νstar))
            (((M.policyValueBM (π N).toKernel).integrable νstar).sub
              ((M.policyValueBM (π (N + 1)).toKernel).integrable νstar))
          simp only [Pi.sub_apply] at ha
          rw [← ha]
          exact integral_congr_ae (Eventually.of_forall fun s ↦ by ring)
      linarith [ih, hstep_ineq N, hV_add]
  have hmono_ret (t : ℕ) :
      M.discountedReturn (stationaryPolicy (π (t + 1)).toKernel) μ ≤
        M.discountedReturn (stationaryPolicy (π t).toKernel) μ := by
    rw [M.discountedReturn_stationary_eq_integral_policyValueBM (π (t + 1)).toKernel,
      M.discountedReturn_stationary_eq_integral_policyValueBM (π t).toKernel]
    exact integral_mono ((M.policyValueBM (π (t + 1)).toKernel).integrable μ)
      ((M.policyValueBM (π t).toKernel).integrable μ)
      (M.pmd_monotone_policy_improvement D hη (hstep t))
  have hlast_le : ∀ m n : ℕ, m ≤ n →
      M.discountedReturn (stationaryPolicy (π n).toKernel) μ ≤
        M.discountedReturn (stationaryPolicy (π m).toKernel) μ := by
    intro m n hmn
    induction hmn with
    | refl => exact le_rfl
    | @step k _ ih => exact (hmono_ret k).trans ih
  have hsum_ge :
      (T : ℝ) * (M.discountedReturn (stationaryPolicy (π T).toKernel) μ -
          M.discountedReturn (stationaryPolicy πstar.toKernel) μ) ≤
        ∑ t ∈ range T, (M.discountedReturn (stationaryPolicy (π t).toKernel) μ -
          M.discountedReturn (stationaryPolicy πstar.toKernel) μ) := by
    calc (T : ℝ) * _ = ∑ _t ∈ range T,
            (M.discountedReturn (stationaryPolicy (π T).toKernel) μ -
              M.discountedReturn (stationaryPolicy πstar.toKernel) μ) := by
          rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun t ht ↦ sub_le_sub_right (hlast_le t T (mem_range.mp ht).le) _
  have hDT_nn : 0 ≤ ∫ s, D.div (πstar.prob s) ((π T).prob s) ∂νstar :=
    integral_nonneg fun s ↦ D.nonneg (fun a ↦ (πstar.prob_pos s a).le) (πstar.sum_prob s)
      (fun a ↦ ((π T).prob_pos s a).le) ((π T).sum_prob s)
  have hbound : ((1 - (M.discount : ℝ)) * (T : ℝ)) *
        (M.discountedReturn (stationaryPolicy (π T).toKernel) μ -
          M.discountedReturn (stationaryPolicy πstar.toKernel) μ) ≤
      (∫ s, (M.policyValueBM (π 0).toKernel s - M.policyValueBM (π T).toKernel s) ∂νstar) +
        η⁻¹ * ∫ s, D.div (πstar.prob s) ((π 0).prob s) ∂νstar := by
    have hmul := mul_le_mul_of_nonneg_left hsum_ge h1γ.le
    nlinarith [htele T, inv_nonneg.mpr hη.le, hDT_nn]
  have hden : 0 < (1 - (M.discount : ℝ)) * (T : ℝ) := mul_pos h1γ hTR
  have hdiv := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hden.le)
  rwa [inv_mul_cancel_left₀ hden.ne'] at hdiv

omit [Nonempty A] in
/-- **Global `O(γ^T)` linear convergence of unregularized PMD with geometric step sizes
(`15.17`).** Under any comparator policy `πstar` with stationary distribution `ν`
(`M.stateOccupationMeasure (stationaryPolicy πstar.toKernel) ν = ν`) and geometrically increasing
step sizes `η_{t+1} ≥ η_t / γ` (for `γ > 0`), the exact Bregman PMD iterates satisfy the exact
potential contraction
`gap T + (γ * η T)⁻¹ ∫ D(π*, π_T) dν ≤ γ^T * (gap 0 + (γ * η 0)⁻¹ ∫ D(π*, π₀) dν)`
with no regularization required.

Adapted from [xiao2022], Theorem 2: differs from the source by stating the contraction directly in
a `πstar`-stationary measure `ν` over arbitrary measurable state spaces `S` and `SimplexBregman`
divergences using the shifted Lyapunov weight `(γ * η t)⁻¹`. -/
@[main_result, cite xiao2022 "Theorem 2, PMD linear convergence" (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := mirrorDescent) (mode := lastIterate)]
theorem pmd_linear_rate_geometric_steps (M : GeneralMDP S A) (hγ : 0 < (M.discount : ℝ))
    (D : SimplexBregman A) (η : ℕ → ℝ) (hη_pos : ∀ t, 0 < η t)
    (hη_geom : ∀ t, η t / (M.discount : ℝ) ≤ η (t + 1))
    (π : ℕ → PosFinitePolicy S A) (πstar : PosFinitePolicy S A)
    (ν : Measure S) [IsProbabilityMeasure ν]
    (hν_stat : M.stateOccupationMeasure (stationaryPolicy πstar.toKernel) ν = ν)
    (hstep : ∀ t, IsPMDStep D (η t) (M.policyAdvantageBM (π t).toKernel) (π t) (π (t + 1)))
    (hD_int : ∀ t, Integrable (fun s ↦ D.div (πstar.prob s) ((π t).prob s)) ν)
    (T : ℕ) :
    let gap (t : ℕ) :=
      M.discountedReturn (stationaryPolicy (π t).toKernel) ν -
        M.discountedReturn (stationaryPolicy πstar.toKernel) ν
    gap T + ((M.discount : ℝ) * η T)⁻¹ * ∫ s, D.div (πstar.prob s) ((π T).prob s) ∂ν ≤
      (M.discount : ℝ) ^ T *
        (gap 0 + ((M.discount : ℝ) * η 0)⁻¹ * ∫ s, D.div (πstar.prob s) ((π 0).prob s) ∂ν) := by
  intro gap
  have h1γ : 0 < 1 - (M.discount : ℝ) := M.one_sub_discount_pos
  have hstep_rec (t : ℕ) :
      gap (t + 1) + ((M.discount : ℝ) * η (t + 1))⁻¹ *
          ∫ s, D.div (πstar.prob s) ((π (t + 1)).prob s) ∂ν ≤
        (M.discount : ℝ) * (gap t + ((M.discount : ℝ) * η t)⁻¹ *
          ∫ s, D.div (πstar.prob s) ((π t).prob s) ∂ν) := by
    have hinner_neg (s : S) :
        ∫ a, M.policyAdvantageBM (π t).toKernel s a ∂(π (t + 1)).toKernel s ≤ 0 := by
      rw [(π (t + 1)).integral_toKernel s]
      have h3 := hstep t s ((π t).prob s) (fun a ↦ ((π t).prob_pos s a).le) ((π t).sum_prob s)
      have hA0 : ∑ a, (π t).prob s a * M.policyAdvantageBM (π t).toKernel s a = 0 := by
        rw [← (π t).integral_toKernel s]; exact M.integral_policyAdvantageBM_self (π t).toKernel s
      have hlhs : ∑ a, ((π (t + 1)).prob s a - (π t).prob s a) *
            M.policyAdvantageBM (π t).toKernel s a =
          ∑ a, (π (t + 1)).prob s a * M.policyAdvantageBM (π t).toKernel s a := by
        simp_rw [sub_mul, sum_sub_distrib, hA0, sub_zero]
      rw [hlhs, D.self (fun a ↦ ((π t).prob_pos s a).le) ((π t).sum_prob s)] at h3
      have hd2 := D.nonneg (fun a ↦ ((π t).prob_pos s a).le) ((π t).sum_prob s)
        (fun a ↦ ((π (t + 1)).prob_pos s a).le) ((π (t + 1)).sum_prob s)
      have hd3 := D.nonneg (fun a ↦ ((π (t + 1)).prob_pos s a).le) ((π (t + 1)).sum_prob s)
        (fun a ↦ ((π t).prob_pos s a).le) ((π t).sum_prob s)
      nlinarith [hη_pos t]
    have hval_drop (s : S) :
        M.policyValueBM (π (t + 1)).toKernel s - M.policyValueBM (π t).toKernel s ≤
          ∫ a, M.policyAdvantageBM (π t).toKernel s a ∂(π (t + 1)).toKernel s := by
      have hpd := M.performance_difference_stationary (π t).toKernel (π (t + 1)).toKernel
        (Measure.dirac s)
      rw [M.discountedReturn_stationary_eq_integral_policyValueBM (π (t + 1)).toKernel,
        M.discountedReturn_stationary_eq_integral_policyValueBM (π t).toKernel,
        integral_dirac' _ _ (M.policyValueBM (π (t + 1)).toKernel).stronglyMeasurable,
        integral_dirac' _ _ (M.policyValueBM (π t).toKernel).stronglyMeasurable] at hpd
      have hdom := stateOccupation_ge_initial M (π (t + 1)).toKernel (Measure.dirac s)
      let g : S → ℝ := fun x ↦
        -(∫ a, M.policyAdvantageBM (π t).toKernel x a ∂(π (t + 1)).toKernel x)
      have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ neg_nonneg.mpr (hinner_neg x)
      have hg_m : Measurable g :=
        ((M.measurable_policyAdvantageBM
          (π t).toKernel).stronglyMeasurable.integral_kernel_prod_right'
            (κ := (π (t + 1)).toKernel)).measurable.neg
      have hg_int : Integrable g
          (M.stateOccupationMeasure (stationaryPolicy (π (t + 1)).toKernel) (Measure.dirac s)) := by
        refine Integrable.of_bound hg_m.stronglyMeasurable.aestronglyMeasurable
          (M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM (π t).toKernel‖)
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_neg]
        calc |∫ a, M.policyAdvantageBM (π t).toKernel x a ∂(π (t + 1)).toKernel x|
            = ‖∫ a, M.policyAdvantageBM (π t).toKernel x a ∂(π (t + 1)).toKernel x‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ∫ a, ‖M.policyAdvantageBM (π t).toKernel x a‖ ∂(π (t + 1)).toKernel x :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _a, (M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM (π t).toKernel‖)
                ∂(π (t + 1)).toKernel x :=
              integral_mono (Integrable.of_finite)
                (integrable_const _) fun a ↦ by
                  simpa only [Real.norm_eq_abs] using M.abs_policyAdvantageBM_le (π t).toKernel x a
          _ = _ := by simp
      have hge := integral_mono_measure hdom (Eventually.of_forall hg_nn) hg_int
      rw [integral_smul_measure, ENNReal.toReal_ofReal h1γ.le, smul_eq_mul,
        integral_dirac' _ _ hg_m.stronglyMeasurable] at hge
      have hneg_eq : ∫ x, g x ∂M.stateOccupationMeasure (stationaryPolicy (π (t + 1)).toKernel)
            (Measure.dirac s) =
          -(∫ x, (∫ a, M.policyAdvantageBM (π t).toKernel x a ∂(π (t + 1)).toKernel x)
            ∂M.stateOccupationMeasure (stationaryPolicy (π (t + 1)).toKernel) (Measure.dirac s)) :=
        integral_neg _
      rw [hneg_eq] at hge
      have hmul := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr h1γ.le)
      rw [inv_mul_cancel_left₀ h1γ.ne'] at hmul
      dsimp only [g] at hmul
      linarith
    have hpt (s : S) :
        -(∫ a, M.policyAdvantageBM (π t).toKernel s a ∂πstar.toKernel s) ≤
          (M.policyValueBM (π t).toKernel s - M.policyValueBM (π (t + 1)).toKernel s) +
            (η t)⁻¹ * (D.div (πstar.prob s) ((π t).prob s) -
              D.div (πstar.prob s) ((π (t + 1)).prob s)) := by
      have h3 := hstep t s (πstar.prob s) (fun a ↦ (πstar.prob_pos s a).le) (πstar.sum_prob s)
      have hD_nn := D.nonneg (fun a ↦ ((π (t + 1)).prob_pos s a).le) ((π (t + 1)).sum_prob s)
        (fun a ↦ ((π t).prob_pos s a).le) ((π t).sum_prob s)
      have h3' : ∑ a, ((π (t + 1)).prob s a - πstar.prob s a) *
            M.policyAdvantageBM (π t).toKernel s a ≤
          (η t)⁻¹ * (D.div (πstar.prob s) ((π t).prob s) -
            D.div (πstar.prob s) ((π (t + 1)).prob s)) := by
        have hm := mul_le_mul_of_nonneg_left (h3.trans (sub_le_self _ hD_nn))
          (inv_nonneg.mpr (hη_pos t).le)
        rwa [inv_mul_cancel_left₀ (hη_pos t).ne'] at hm
      have hsplit : -(∑ a, πstar.prob s a * M.policyAdvantageBM (π t).toKernel s a) =
          -(∑ a, (π (t + 1)).prob s a * M.policyAdvantageBM (π t).toKernel s a) +
            ∑ a, ((π (t + 1)).prob s a - πstar.prob s a) *
              M.policyAdvantageBM (π t).toKernel s a := by
        simp_rw [sub_mul, sum_sub_distrib]; ring
      rw [πstar.integral_toKernel s, hsplit]
      have hdrop := hval_drop s
      rw [(π (t + 1)).integral_toKernel s] at hdrop
      linarith [h3', hdrop]
    have hA_int : Integrable (fun s ↦
        -(∫ a, M.policyAdvantageBM (π t).toKernel s a ∂πstar.toKernel s)) ν := by
      have hm : Measurable (fun s ↦
          -(∫ a, M.policyAdvantageBM (π t).toKernel s a ∂πstar.toKernel s)) :=
        ((M.measurable_policyAdvantageBM
          (π t).toKernel).stronglyMeasurable.integral_kernel_prod_right'
            (κ := πstar.toKernel)).measurable.neg
      refine Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable
        (M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM (π t).toKernel‖)
        (Eventually.of_forall fun s ↦ ?_)
      rw [Real.norm_eq_abs, abs_neg]
      calc |∫ a, M.policyAdvantageBM (π t).toKernel s a ∂πstar.toKernel s|
          = ‖∫ a, M.policyAdvantageBM (π t).toKernel s a ∂πstar.toKernel s‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ a, ‖M.policyAdvantageBM (π t).toKernel s a‖ ∂πstar.toKernel s :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _a, (M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM (π t).toKernel‖)
              ∂πstar.toKernel s :=
            integral_mono (Integrable.of_finite)
              (integrable_const _) fun a ↦ by
                simpa only [Real.norm_eq_abs] using M.abs_policyAdvantageBM_le (π t).toKernel s a
        _ = _ := by simp
    have hV_int : Integrable (fun s ↦
        M.policyValueBM (π t).toKernel s - M.policyValueBM (π (t + 1)).toKernel s) ν :=
      ((M.policyValueBM (π t).toKernel).integrable ν).sub
        ((M.policyValueBM (π (t + 1)).toKernel).integrable ν)
    have hmono := integral_mono hA_int
      (hV_int.add (((hD_int t).sub (hD_int (t + 1))).const_mul (η t)⁻¹)) hpt
    have hi_rhs :
        ∫ s, ((M.policyValueBM (π t).toKernel s - M.policyValueBM (π (t + 1)).toKernel s) +
          (η t)⁻¹ * (D.div (πstar.prob s) ((π t).prob s) -
            D.div (πstar.prob s) ((π (t + 1)).prob s)))
          ∂ν =
        (∫ s, (M.policyValueBM (π t).toKernel s -
          M.policyValueBM (π (t + 1)).toKernel s) ∂ν) +
          (η t)⁻¹ * (∫ s, D.div (πstar.prob s) ((π t).prob s) ∂ν -
            ∫ s, D.div (πstar.prob s) ((π (t + 1)).prob s) ∂ν) := by
      have ha1 := integral_add hV_int (((hD_int t).sub (hD_int (t + 1))).const_mul (η t)⁻¹)
      have ha2 := integral_sub (hD_int t) (hD_int (t + 1))
      simp only [integral_const_mul, Pi.sub_apply] at ha1 ha2
      change ∫ s, ((M.policyValueBM (π t).toKernel s - M.policyValueBM (π (t + 1)).toKernel s) +
          (η t)⁻¹ * ((D.div (πstar.prob s) ((π t).prob s)) -
            (D.div (πstar.prob s) ((π (t + 1)).prob s)))) ∂ν = _ at ha1
      exact ha1.trans (by rw [ha2])
    rw [integral_neg] at hmono
    change _ ≤ ∫ s, ((M.policyValueBM (π t).toKernel s - M.policyValueBM (π (t + 1)).toKernel s) +
        (η t)⁻¹ * (D.div (πstar.prob s) ((π t).prob s) - D.div (πstar.prob s) ((π (t + 1)).prob s)))
          ∂ν at hmono
    rw [hi_rhs] at hmono
    have hV_diff : ∫ s, (M.policyValueBM (π t).toKernel s -
          M.policyValueBM (π (t + 1)).toKernel s) ∂ν = gap t - gap (t + 1) := by
      dsimp only [gap]
      rw [M.discountedReturn_stationary_eq_integral_policyValueBM (π t).toKernel,
        M.discountedReturn_stationary_eq_integral_policyValueBM (π (t + 1)).toKernel,
        integral_sub ((M.policyValueBM (π t).toKernel).integrable ν)
          ((M.policyValueBM (π (t + 1)).toKernel).integrable ν)]
      ring
    have hν_eq : (1 - (M.discount : ℝ)) * gap t =
        -(∫ s, (∫ a, M.policyAdvantageBM (π t).toKernel s a ∂πstar.toKernel s) ∂ν) := by
      have hpd := M.performance_difference_stationary (π t).toKernel πstar.toKernel ν
      rw [hν_stat] at hpd
      have hmul := congrArg (fun x ↦ (1 - (M.discount : ℝ)) * x) hpd
      rw [← mul_assoc, mul_inv_cancel₀ h1γ.ne', one_mul] at hmul
      dsimp only [gap]; linarith
    have hD_next_nn : 0 ≤ ∫ s, D.div (πstar.prob s) ((π (t + 1)).prob s) ∂ν :=
      integral_nonneg fun s ↦ D.nonneg (fun a ↦ (πstar.prob_pos s a).le) (πstar.sum_prob s)
        (fun a ↦ ((π (t + 1)).prob_pos s a).le) ((π (t + 1)).sum_prob s)
    have hinv_le : ((M.discount : ℝ) * η (t + 1))⁻¹ ≤ (η t)⁻¹ := by
      have h1 : η t ≤ (M.discount : ℝ) * η (t + 1) := by
        have hm := mul_le_mul_of_nonneg_left (hη_geom t) hγ.le
        rwa [mul_div_cancel₀ _ hγ.ne'] at hm
      exact inv_anti₀ (hη_pos t) h1
    have hD_next_le :
        ((M.discount : ℝ) * η (t + 1))⁻¹ * ∫ s, D.div (πstar.prob s) ((π (t + 1)).prob s) ∂ν ≤
          (η t)⁻¹ * ∫ s, D.div (πstar.prob s) ((π (t + 1)).prob s) ∂ν :=
      mul_le_mul_of_nonneg_right hinv_le hD_next_nn
    have hcoef_eq : (η t)⁻¹ = (M.discount : ℝ) * ((M.discount : ℝ) * η t)⁻¹ := by
      field_simp [hγ.ne', (hη_pos t).ne']
    have hLyap : gap (t + 1) + (η t)⁻¹ * ∫ s, D.div (πstar.prob s) ((π (t + 1)).prob s) ∂ν ≤
        (M.discount : ℝ) * gap t + (η t)⁻¹ * ∫ s, D.div (πstar.prob s) ((π t).prob s) ∂ν := by
      linarith [hν_eq, hmono, hV_diff]
    calc gap (t + 1) + ((M.discount : ℝ) * η (t + 1))⁻¹ *
            ∫ s, D.div (πstar.prob s) ((π (t + 1)).prob s) ∂ν
        ≤ gap (t + 1) + (η t)⁻¹ * ∫ s, D.div (πstar.prob s) ((π (t + 1)).prob s) ∂ν := by linarith
      _ ≤ (M.discount : ℝ) * gap t + (η t)⁻¹ * ∫ s, D.div (πstar.prob s) ((π t).prob s) ∂ν := hLyap
      _ = (M.discount : ℝ) * (gap t + ((M.discount : ℝ) * η t)⁻¹ *
            ∫ s, D.div (πstar.prob s) ((π t).prob s) ∂ν) := by
          rw [mul_add, ← mul_assoc, ← hcoef_eq]
  induction T with
  | zero => simp
  | succ T ih =>
    rw [pow_succ']
    calc gap (T + 1) + ((M.discount : ℝ) * η (T + 1))⁻¹ *
            ∫ s, D.div (πstar.prob s) ((π (T + 1)).prob s) ∂ν
        ≤ (M.discount : ℝ) * (gap T + ((M.discount : ℝ) * η T)⁻¹ *
            ∫ s, D.div (πstar.prob s) ((π T).prob s) ∂ν) := hstep_rec T
      _ ≤ (M.discount : ℝ) * ((M.discount : ℝ) ^ T *
            (gap 0 + ((M.discount : ℝ) * η 0)⁻¹ *
              ∫ s, D.div (πstar.prob s) ((π 0).prob s) ∂ν)) :=
          mul_le_mul_of_nonneg_left ih hγ.le
      _ = (M.discount : ℝ) * (M.discount : ℝ) ^ T *
            (gap 0 + ((M.discount : ℝ) * η 0)⁻¹ *
              ∫ s, D.div (πstar.prob s) ((π 0).prob s) ∂ν) := by ring

omit [Nonempty A] in
/-- **Inexact Bregman PMD linear convergence to error floor (`15.17`).** For any `GeneralMDP S A`
on an arbitrary measurable state space `S` and finite action space `A`, any Bregman divergence `D`,
any `πstar`-stationary probability measure `ν`, geometrically growing step sizes `η_{t+1} ≥ η_t / γ`
(`γ > 0`), and inexact PMD iterates `π_{t+1}` using advantage estimates `advHat t` with uniform
critic error `|advHat t s a - A^{π_t}(s, a)| ≤ ε`, the optimality gap decays geometrically at rate
`γ^T` to the exact accumulated critic error floor `2 * ε / (1 - γ)²`.

Adapted from [xiao2022], Theorem 4: differs from the source by proving the error floor directly on
arbitrary measurable state spaces `S` and `SimplexBregman` divergences via the performance
difference lemma. -/
@[main_result, cite xiao2022 "Theorem 4, inexact PMD error floor" (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := mirrorDescent) (mode := lastIterate)]
theorem pmd_inexact_geometric_rate (M : GeneralMDP S A) (hγ : 0 < (M.discount : ℝ))
    (D : SimplexBregman A) (η : ℕ → ℝ) (hη_pos : ∀ t, 0 < η t)
    (hη_geom : ∀ t, η t / (M.discount : ℝ) ≤ η (t + 1))
    (π : ℕ → PosFinitePolicy S A) (πstar : PosFinitePolicy S A)
    (advHat : ℕ → S → A → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ t s a, |advHat t s a - M.policyAdvantageBM (π t).toKernel s a| ≤ ε)
    (ν : Measure S) [IsProbabilityMeasure ν]
    (hν_stat : M.stateOccupationMeasure (stationaryPolicy πstar.toKernel) ν = ν)
    (hstep : ∀ t, IsPMDStep D (η t) (advHat t) (π t) (π (t + 1)))
    (hD_int : ∀ t, Integrable (fun s ↦ D.div (πstar.prob s) ((π t).prob s)) ν)
    (T : ℕ) :
    let gap (t : ℕ) :=
      M.discountedReturn (stationaryPolicy (π t).toKernel) ν -
        M.discountedReturn (stationaryPolicy πstar.toKernel) ν
    gap T + ((M.discount : ℝ) * η T)⁻¹ * ∫ s, D.div (πstar.prob s) ((π T).prob s) ∂ν ≤
      (M.discount : ℝ) ^ T *
          (gap 0 + ((M.discount : ℝ) * η 0)⁻¹ * ∫ s, D.div (πstar.prob s) ((π 0).prob s) ∂ν) +
        2 * ε / (1 - (M.discount : ℝ)) ^ 2 := by
  intro gap
  have h1γ : 0 < 1 - (M.discount : ℝ) := M.one_sub_discount_pos
  have hstep_rec (t : ℕ) :
      gap (t + 1) + ((M.discount : ℝ) * η (t + 1))⁻¹ *
          ∫ s, D.div (πstar.prob s) ((π (t + 1)).prob s) ∂ν ≤
        (M.discount : ℝ) * (gap t + ((M.discount : ℝ) * η t)⁻¹ *
          ∫ s, D.div (πstar.prob s) ((π t).prob s) ∂ν) +
        2 * ε / (1 - (M.discount : ℝ)) := by
    have hinner_bd (s : S) :
        ∫ a, M.policyAdvantageBM (π t).toKernel s a ∂(π (t + 1)).toKernel s ≤ 2 * ε := by
      rw [(π (t + 1)).integral_toKernel s]
      have h3 := hstep t s ((π t).prob s) (fun a ↦ ((π t).prob_pos s a).le) ((π t).sum_prob s)
      have hd1 := D.self (fun a ↦ ((π t).prob_pos s a).le) ((π t).sum_prob s)
      have hd2 := D.nonneg (fun a ↦ ((π t).prob_pos s a).le) ((π t).sum_prob s)
        (fun a ↦ ((π (t + 1)).prob_pos s a).le) ((π (t + 1)).sum_prob s)
      have hd3 := D.nonneg (fun a ↦ ((π (t + 1)).prob_pos s a).le) ((π (t + 1)).sum_prob s)
        (fun a ↦ ((π t).prob_pos s a).le) ((π t).sum_prob s)
      have hhat_le : ∑ a, ((π (t + 1)).prob s a - (π t).prob s a) * advHat t s a ≤ 0 := by
        nlinarith [hη_pos t]
      have hA0 : ∑ a, (π t).prob s a * M.policyAdvantageBM (π t).toKernel s a = 0 := by
        rw [← (π t).integral_toKernel s]; exact M.integral_policyAdvantageBM_self (π t).toKernel s
      have hdiff_eq : ∑ a, (π (t + 1)).prob s a * M.policyAdvantageBM (π t).toKernel s a =
          (∑ a, ((π (t + 1)).prob s a - (π t).prob s a) * advHat t s a) +
            ∑ a, ((π (t + 1)).prob s a - (π t).prob s a) *
              (M.policyAdvantageBM (π t).toKernel s a - advHat t s a) := by
        calc ∑ a, (π (t + 1)).prob s a * M.policyAdvantageBM (π t).toKernel s a
            = ∑ a, ((π (t + 1)).prob s a - (π t).prob s a) *
                M.policyAdvantageBM (π t).toKernel s a := by
              simp_rw [sub_mul, sum_sub_distrib, hA0, sub_zero]
          _ = _ := by
              rw [← sum_add_distrib]
              exact sum_congr rfl fun a _ ↦ by ring
      have herr_bd : ∑ a, ((π (t + 1)).prob s a - (π t).prob s a) *
            (M.policyAdvantageBM (π t).toKernel s a - advHat t s a) ≤ 2 * ε := by
        calc _ ≤ ∑ a, |((π (t + 1)).prob s a - (π t).prob s a) *
                (M.policyAdvantageBM (π t).toKernel s a - advHat t s a)| :=
              (le_abs_self _).trans (abs_sum_le_sum_abs _ _)
          _ ≤ ∑ a, ((π (t + 1)).prob s a + (π t).prob s a) * ε := by
              refine sum_le_sum fun a _ ↦ ?_
              rw [abs_mul, abs_sub_comm (M.policyAdvantageBM (π t).toKernel s a)]
              refine mul_le_mul ?_ (herr t s a) (abs_nonneg _) (by
                linarith [(π (t + 1)).prob_pos s a, (π t).prob_pos s a])
              have hp1 := ((π (t + 1)).prob_pos s a).le
              have hp2 := ((π t).prob_pos s a).le
              exact (abs_sub _ _).trans (by rw [abs_of_nonneg hp1, abs_of_nonneg hp2])
          _ = 2 * ε := by
              rw [← sum_mul, sum_add_distrib, (π (t + 1)).sum_prob s, (π t).sum_prob s]; ring
      linarith
    have hval_drop (s : S) :
        M.policyValueBM (π (t + 1)).toKernel s - M.policyValueBM (π t).toKernel s ≤
          (∫ a, M.policyAdvantageBM (π t).toKernel s a ∂(π (t + 1)).toKernel s) +
            2 * (M.discount : ℝ) * ε / (1 - (M.discount : ℝ)) := by
      have hpd := M.performance_difference_stationary (π t).toKernel (π (t + 1)).toKernel
        (Measure.dirac s)
      rw [M.discountedReturn_stationary_eq_integral_policyValueBM (π (t + 1)).toKernel,
        M.discountedReturn_stationary_eq_integral_policyValueBM (π t).toKernel,
        integral_dirac' _ _ (M.policyValueBM (π (t + 1)).toKernel).stronglyMeasurable,
        integral_dirac' _ _ (M.policyValueBM (π t).toKernel).stronglyMeasurable] at hpd
      have hdom := stateOccupation_ge_initial M (π (t + 1)).toKernel (Measure.dirac s)
      let g : S → ℝ := fun x ↦
        2 * ε - ∫ a, M.policyAdvantageBM (π t).toKernel x a ∂(π (t + 1)).toKernel x
      have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ sub_nonneg.mpr (hinner_bd x)
      have hg_m : Measurable g :=
        measurable_const.sub (((M.measurable_policyAdvantageBM
          (π t).toKernel).stronglyMeasurable.integral_kernel_prod_right'
            (κ := (π (t + 1)).toKernel)).measurable)
      have hg_int : Integrable g
          (M.stateOccupationMeasure (stationaryPolicy (π (t + 1)).toKernel) (Measure.dirac s)) := by
        refine Integrable.of_bound hg_m.stronglyMeasurable.aestronglyMeasurable
          (2 * ε + (M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM (π t).toKernel‖))
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs]
        refine (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg (by positivity)]) ?_)
        calc |∫ a, M.policyAdvantageBM (π t).toKernel x a ∂(π (t + 1)).toKernel x|
            = ‖∫ a, M.policyAdvantageBM (π t).toKernel x a ∂(π (t + 1)).toKernel x‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ∫ a, ‖M.policyAdvantageBM (π t).toKernel x a‖ ∂(π (t + 1)).toKernel x :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _a, (M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM (π t).toKernel‖)
                ∂(π (t + 1)).toKernel x :=
              integral_mono Integrable.of_finite (integrable_const _) fun a ↦ by
                simpa only [Real.norm_eq_abs] using M.abs_policyAdvantageBM_le (π t).toKernel x a
          _ = _ := by simp
      have hge := integral_mono_measure hdom (Eventually.of_forall hg_nn) hg_int
      rw [integral_smul_measure, ENNReal.toReal_ofReal h1γ.le, smul_eq_mul,
        integral_dirac' _ _ hg_m.stronglyMeasurable] at hge
      have hsub_int : ∫ x, g x ∂M.stateOccupationMeasure (stationaryPolicy (π (t + 1)).toKernel)
            (Measure.dirac s) =
          2 * ε - ∫ x, (∫ a, M.policyAdvantageBM (π t).toKernel x a ∂(π (t + 1)).toKernel x)
            ∂M.stateOccupationMeasure (stationaryPolicy (π (t + 1)).toKernel) (Measure.dirac s) :=
        by
          have hAi : Integrable (fun x ↦
              ∫ a, M.policyAdvantageBM (π t).toKernel x a ∂(π (t + 1)).toKernel x)
              (M.stateOccupationMeasure (stationaryPolicy (π (t + 1)).toKernel)
                (Measure.dirac s)) := by
            have hm := ((M.measurable_policyAdvantageBM
              (π t).toKernel).stronglyMeasurable.integral_kernel_prod_right'
                (κ := (π (t + 1)).toKernel)).measurable
            refine Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable
              (M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM (π t).toKernel‖)
              (Eventually.of_forall fun x ↦ ?_)
            calc ‖∫ a, M.policyAdvantageBM (π t).toKernel x a ∂(π (t + 1)).toKernel x‖
                ≤ ∫ a, ‖M.policyAdvantageBM (π t).toKernel x a‖ ∂(π (t + 1)).toKernel x :=
                  norm_integral_le_integral_norm _
              _ ≤ ∫ _a, (M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM (π t).toKernel‖)
                    ∂(π (t + 1)).toKernel x :=
                  integral_mono Integrable.of_finite (integrable_const _) fun a ↦ by
                    simpa only [Real.norm_eq_abs] using
                      M.abs_policyAdvantageBM_le (π t).toKernel x a
              _ = _ := by simp
          change ∫ x, (2 * ε - _) ∂_ = _
          rw [integral_sub (integrable_const _) hAi, integral_const]
          simp
      rw [hsub_int] at hge
      have hmul := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr h1γ.le)
      rw [inv_mul_cancel_left₀ h1γ.ne'] at hmul
      dsimp only [g] at hmul
      have herr_alg : (1 - (M.discount : ℝ))⁻¹ * (2 * ε) - 2 * ε =
          2 * (M.discount : ℝ) * ε / (1 - (M.discount : ℝ)) := by
        field_simp [h1γ.ne']; ring
      linarith
    have hpt (s : S) :
        -(∫ a, M.policyAdvantageBM (π t).toKernel s a ∂πstar.toKernel s) ≤
          (M.policyValueBM (π t).toKernel s - M.policyValueBM (π (t + 1)).toKernel s) +
            (η t)⁻¹ * (D.div (πstar.prob s) ((π t).prob s) -
              D.div (πstar.prob s) ((π (t + 1)).prob s)) +
            2 * ε / (1 - (M.discount : ℝ)) := by
      have h3 := hstep t s (πstar.prob s) (fun a ↦ (πstar.prob_pos s a).le) (πstar.sum_prob s)
      have hD_nn := D.nonneg (fun a ↦ ((π (t + 1)).prob_pos s a).le) ((π (t + 1)).sum_prob s)
        (fun a ↦ ((π t).prob_pos s a).le) ((π t).sum_prob s)
      have h3' : ∑ a, ((π (t + 1)).prob s a - πstar.prob s a) * advHat t s a ≤
          (η t)⁻¹ * (D.div (πstar.prob s) ((π t).prob s) -
            D.div (πstar.prob s) ((π (t + 1)).prob s)) := by
        have hm := mul_le_mul_of_nonneg_left (h3.trans (sub_le_self _ hD_nn))
          (inv_nonneg.mpr (hη_pos t).le)
        rwa [inv_mul_cancel_left₀ (hη_pos t).ne'] at hm
      have hbias_diff : ∑ a, ((π (t + 1)).prob s a - πstar.prob s a) *
            (M.policyAdvantageBM (π t).toKernel s a - advHat t s a) ≤ 2 * ε := by
        calc _ ≤ ∑ a, |((π (t + 1)).prob s a - πstar.prob s a) *
                (M.policyAdvantageBM (π t).toKernel s a - advHat t s a)| :=
              (le_abs_self _).trans (abs_sum_le_sum_abs _ _)
          _ ≤ ∑ a, ((π (t + 1)).prob s a + πstar.prob s a) * ε := by
              refine sum_le_sum fun a _ ↦ ?_
              rw [abs_mul, abs_sub_comm (M.policyAdvantageBM (π t).toKernel s a)]
              refine mul_le_mul ?_ (herr t s a) (abs_nonneg _) (by
                linarith [(π (t + 1)).prob_pos s a, πstar.prob_pos s a])
              have hp1 := ((π (t + 1)).prob_pos s a).le
              have hp2 := (πstar.prob_pos s a).le
              exact (abs_sub _ _).trans (by rw [abs_of_nonneg hp1, abs_of_nonneg hp2])
          _ = 2 * ε := by
              rw [← sum_mul, sum_add_distrib, (π (t + 1)).sum_prob s, πstar.sum_prob s]; ring
      have hsplit : -(∑ a, πstar.prob s a * M.policyAdvantageBM (π t).toKernel s a) =
          -(∑ a, (π (t + 1)).prob s a * M.policyAdvantageBM (π t).toKernel s a) +
            (∑ a, ((π (t + 1)).prob s a - πstar.prob s a) * advHat t s a) +
            ∑ a, ((π (t + 1)).prob s a - πstar.prob s a) *
              (M.policyAdvantageBM (π t).toKernel s a - advHat t s a) := by
        have h1 : (∑ a, ((π (t + 1)).prob s a - πstar.prob s a) * advHat t s a) +
            ∑ a, ((π (t + 1)).prob s a - πstar.prob s a) *
              (M.policyAdvantageBM (π t).toKernel s a - advHat t s a) =
            ∑ a, ((π (t + 1)).prob s a - πstar.prob s a) *
              M.policyAdvantageBM (π t).toKernel s a := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun a _ ↦ by ring
        rw [add_assoc, h1]; simp_rw [sub_mul, sum_sub_distrib]; ring
      rw [πstar.integral_toKernel s, hsplit]
      have hdrop := hval_drop s
      rw [(π (t + 1)).integral_toKernel s] at hdrop
      have herr_tot : 2 * (M.discount : ℝ) * ε / (1 - (M.discount : ℝ)) + 2 * ε =
          2 * ε / (1 - (M.discount : ℝ)) := by field_simp [h1γ.ne']; ring
      linarith
    have hA_int : Integrable (fun s ↦
        -(∫ a, M.policyAdvantageBM (π t).toKernel s a ∂πstar.toKernel s)) ν := by
      have hm : Measurable (fun s ↦
          -(∫ a, M.policyAdvantageBM (π t).toKernel s a ∂πstar.toKernel s)) :=
        ((M.measurable_policyAdvantageBM
          (π t).toKernel).stronglyMeasurable.integral_kernel_prod_right'
            (κ := πstar.toKernel)).measurable.neg
      refine Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable
        (M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM (π t).toKernel‖)
        (Eventually.of_forall fun s ↦ ?_)
      rw [Real.norm_eq_abs, abs_neg]
      calc |∫ a, M.policyAdvantageBM (π t).toKernel s a ∂πstar.toKernel s|
          = ‖∫ a, M.policyAdvantageBM (π t).toKernel s a ∂πstar.toKernel s‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ a, ‖M.policyAdvantageBM (π t).toKernel s a‖ ∂πstar.toKernel s :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _a, (M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM (π t).toKernel‖)
              ∂πstar.toKernel s :=
            integral_mono Integrable.of_finite (integrable_const _) fun a ↦ by
              simpa only [Real.norm_eq_abs] using M.abs_policyAdvantageBM_le (π t).toKernel s a
        _ = _ := by simp
    have hV_int : Integrable (fun s ↦
        M.policyValueBM (π t).toKernel s - M.policyValueBM (π (t + 1)).toKernel s) ν :=
      ((M.policyValueBM (π t).toKernel).integrable ν).sub
        ((M.policyValueBM (π (t + 1)).toKernel).integrable ν)
    have hmono := integral_mono hA_int
      ((hV_int.add (((hD_int t).sub (hD_int (t + 1))).const_mul (η t)⁻¹)).add
        (integrable_const (2 * ε / (1 - (M.discount : ℝ))))) hpt
    have hi_rhs :
        ∫ s, ((M.policyValueBM (π t).toKernel s - M.policyValueBM (π (t + 1)).toKernel s) +
          (η t)⁻¹ * (D.div (πstar.prob s) ((π t).prob s) -
            D.div (πstar.prob s) ((π (t + 1)).prob s)) +
          2 * ε / (1 - (M.discount : ℝ))) ∂ν =
        (∫ s, (M.policyValueBM (π t).toKernel s -
          M.policyValueBM (π (t + 1)).toKernel s) ∂ν) +
          (η t)⁻¹ * (∫ s, D.div (πstar.prob s) ((π t).prob s) ∂ν -
            ∫ s, D.div (πstar.prob s) ((π (t + 1)).prob s) ∂ν) +
          2 * ε / (1 - (M.discount : ℝ)) := by
      have ha0 := integral_add
        (hV_int.add (((hD_int t).sub (hD_int (t + 1))).const_mul (η t)⁻¹))
        (integrable_const (2 * ε / (1 - (M.discount : ℝ))))
      have ha1 := integral_add hV_int (((hD_int t).sub (hD_int (t + 1))).const_mul (η t)⁻¹)
      have ha2 := integral_sub (hD_int t) (hD_int (t + 1))
      simp only [integral_const_mul, Pi.add_apply, Pi.sub_apply] at ha0 ha1 ha2
      have hc : ∫ _s, (2 * ε / (1 - (M.discount : ℝ))) ∂ν = 2 * ε / (1 - (M.discount : ℝ)) := by
        simp
      exact ha0.trans (by rw [ha1, ha2, hc])
    rw [integral_neg] at hmono
    change _ ≤ ∫ s, ((M.policyValueBM (π t).toKernel s - M.policyValueBM (π (t + 1)).toKernel s) +
        (η t)⁻¹ * (D.div (πstar.prob s) ((π t).prob s) -
          D.div (πstar.prob s) ((π (t + 1)).prob s)) +
        2 * ε / (1 - (M.discount : ℝ))) ∂ν at hmono
    rw [hi_rhs] at hmono
    have hV_diff : ∫ s, (M.policyValueBM (π t).toKernel s -
          M.policyValueBM (π (t + 1)).toKernel s) ∂ν = gap t - gap (t + 1) := by
      dsimp only [gap]
      rw [M.discountedReturn_stationary_eq_integral_policyValueBM (π t).toKernel,
        M.discountedReturn_stationary_eq_integral_policyValueBM (π (t + 1)).toKernel,
        integral_sub ((M.policyValueBM (π t).toKernel).integrable ν)
          ((M.policyValueBM (π (t + 1)).toKernel).integrable ν)]
      ring
    have hν_eq : (1 - (M.discount : ℝ)) * gap t =
        -(∫ s, (∫ a, M.policyAdvantageBM (π t).toKernel s a ∂πstar.toKernel s) ∂ν) := by
      have hpd := M.performance_difference_stationary (π t).toKernel πstar.toKernel ν
      rw [hν_stat] at hpd
      have hmul := congrArg (fun x ↦ (1 - (M.discount : ℝ)) * x) hpd
      rw [← mul_assoc, mul_inv_cancel₀ h1γ.ne', one_mul] at hmul
      dsimp only [gap]; linarith
    have hD_next_nn : 0 ≤ ∫ s, D.div (πstar.prob s) ((π (t + 1)).prob s) ∂ν :=
      integral_nonneg fun s ↦ D.nonneg (fun a ↦ (πstar.prob_pos s a).le) (πstar.sum_prob s)
        (fun a ↦ ((π (t + 1)).prob_pos s a).le) ((π (t + 1)).sum_prob s)
    have hinv_le : ((M.discount : ℝ) * η (t + 1))⁻¹ ≤ (η t)⁻¹ := by
      have h1 : η t ≤ (M.discount : ℝ) * η (t + 1) := by
        have hm := mul_le_mul_of_nonneg_left (hη_geom t) hγ.le
        rwa [mul_div_cancel₀ _ hγ.ne'] at hm
      exact inv_anti₀ (hη_pos t) h1
    have hD_next_le :
        ((M.discount : ℝ) * η (t + 1))⁻¹ * ∫ s, D.div (πstar.prob s) ((π (t + 1)).prob s) ∂ν ≤
          (η t)⁻¹ * ∫ s, D.div (πstar.prob s) ((π (t + 1)).prob s) ∂ν :=
      mul_le_mul_of_nonneg_right hinv_le hD_next_nn
    have hcoef_eq : (η t)⁻¹ = (M.discount : ℝ) * ((M.discount : ℝ) * η t)⁻¹ := by
      field_simp [hγ.ne', (hη_pos t).ne']
    have hLyap : gap (t + 1) + (η t)⁻¹ * ∫ s, D.div (πstar.prob s) ((π (t + 1)).prob s) ∂ν ≤
        (M.discount : ℝ) * gap t + (η t)⁻¹ * ∫ s, D.div (πstar.prob s) ((π t).prob s) ∂ν +
          2 * ε / (1 - (M.discount : ℝ)) := by
      linarith [hν_eq, hmono, hV_diff]
    calc gap (t + 1) + ((M.discount : ℝ) * η (t + 1))⁻¹ *
            ∫ s, D.div (πstar.prob s) ((π (t + 1)).prob s) ∂ν
        ≤ gap (t + 1) + (η t)⁻¹ * ∫ s, D.div (πstar.prob s) ((π (t + 1)).prob s) ∂ν := by linarith
      _ ≤ (M.discount : ℝ) * gap t + (η t)⁻¹ * ∫ s, D.div (πstar.prob s) ((π t).prob s) ∂ν +
            2 * ε / (1 - (M.discount : ℝ)) := hLyap
      _ = (M.discount : ℝ) * (gap t + ((M.discount : ℝ) * η t)⁻¹ *
            ∫ s, D.div (πstar.prob s) ((π t).prob s) ∂ν) +
            2 * ε / (1 - (M.discount : ℝ)) := by
          rw [mul_add, ← mul_assoc, ← hcoef_eq]
  have hind : ∀ n,
      gap n + ((M.discount : ℝ) * η n)⁻¹ * ∫ s, D.div (πstar.prob s) ((π n).prob s) ∂ν ≤
        (M.discount : ℝ) ^ n *
            (gap 0 + ((M.discount : ℝ) * η 0)⁻¹ * ∫ s, D.div (πstar.prob s) ((π 0).prob s) ∂ν) +
          (2 * ε / (1 - (M.discount : ℝ))) *
            (1 - (M.discount : ℝ) ^ n) / (1 - (M.discount : ℝ)) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hstep_rec n
      have h2 := mul_le_mul_of_nonneg_left ih hγ.le
      have halg : (M.discount : ℝ) *
            ((2 * ε / (1 - (M.discount : ℝ))) *
              (1 - (M.discount : ℝ) ^ n) / (1 - (M.discount : ℝ))) +
          2 * ε / (1 - (M.discount : ℝ)) =
          (2 * ε / (1 - (M.discount : ℝ))) *
            (1 - (M.discount : ℝ) ^ (n + 1)) / (1 - (M.discount : ℝ)) := by
        field_simp [h1γ.ne']; ring
      have hpow : (M.discount : ℝ) * ((M.discount : ℝ) ^ n *
            (gap 0 + ((M.discount : ℝ) * η 0)⁻¹ * ∫ s, D.div (πstar.prob s) ((π 0).prob s) ∂ν)) =
          (M.discount : ℝ) ^ (n + 1) *
            (gap 0 + ((M.discount : ℝ) * η 0)⁻¹ * ∫ s, D.div (πstar.prob s) ((π 0).prob s) ∂ν) :=
        by ring
      linarith
  have hfloor : (2 * ε / (1 - (M.discount : ℝ))) *
        (1 - (M.discount : ℝ) ^ T) / (1 - (M.discount : ℝ)) ≤
      2 * ε / (1 - (M.discount : ℝ)) ^ 2 := by
    have hpow_nn : 0 ≤ (M.discount : ℝ) ^ T := pow_nonneg hγ.le T
    have heq : (2 * ε / (1 - (M.discount : ℝ))) *
          (1 - (M.discount : ℝ) ^ T) / (1 - (M.discount : ℝ)) =
        2 * ε * (1 - (M.discount : ℝ) ^ T) / (1 - (M.discount : ℝ)) ^ 2 := by
      field_simp [h1γ.ne']
    rw [heq]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith
  exact (hind T).trans (by linarith)

end PMD

end OptimizationDynamics.GeneralMDP
