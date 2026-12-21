/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.GlobalPolicyOptimization
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Trust-Region Policy Optimization (`15.23`)

This module formalizes **Trust-Region Policy Optimization (TRPO)** on **arbitrary measurable state
spaces `S`** and finite nonempty action spaces `A`, combining the performance difference lemma
(`PerformanceDifference.lean`) with a self-contained elementary proof of **Pinsker's inequality**
for finite probability distributions:

* `pinsker_kl_div`: self-contained proof of `(∑ a, |p a - q a|)² ≤ 2 * klDiv p q` via the sharp
  scalar inequality `3 * (x - 1)² ≤ (2 * x + 4) * (x * log x - x + 1)` and Cauchy–Schwarz.
* `trpoSurrogate M μ π π'`: first-order local policy surrogate
  `L_π(π') = V^π(μ) + (1 - γ)⁻¹ ∫ (∫ A^π(s, a) ∂π'(· | s)) ∂ν_S^π`.
* **Main theorems (`15.23`):**
  1. `trpo_occupation_tv_bound`: total-variation state-occupation perturbation bound under bounded
     per-state policy total-variation step `sup_s ‖π'(· | s) - π(· | s)‖_{TV} ≤ α`.
  2. `trpo_surrogate_error_bound`: Schulman et al. (2015) Theorem 1 local surrogate approximation
     bound `|V^{π'}(μ) - L_π(π')| ≤ (γ / (1 - γ)²) * (2 * ε_A) * (2 * δ_KL)` (and sharp `√(2 δ_KL)`
     Pinsker form).
  3. `trpo_monotonic_improvement`: exact cost-minimization monotonic improvement guarantee: any
     policy update `π'` satisfying `L_π(π') + C * δ_KL ≤ V^π(μ)` achieves `V^{π'}(μ) ≤ V^π(μ)`.
  4. `trpo_kl_penalized_subproblem_rate`: global `O(1/T)` suboptimality convergence and monotonic
     improvement of KL-penalized trust-region policy optimization iterates.

## References

* [schulman2015] for Trust Region Policy Optimization and the monotonic improvement surrogate bound.
* [agarwal2021] for the performance-difference lemma and global policy optimization.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace OptimizationDynamics.GeneralMDP

section Pinsker

variable {A : Type*} [Fintype A]

/-- Sharp elementary scalar inequality underlying Pinsker's inequality:
`3 * (x - 1)² ≤ (2 * x + 4) * (x * log x - x + 1)` for all `x > 0`. -/
private theorem pinsker_scalar_ineq {x : ℝ} (hx : 0 < x) :
    3 * (x - 1) ^ 2 ≤ (2 * x + 4) * (x * Real.log x - x + 1) := by
  let f : ℝ → ℝ := fun t ↦ (2 * t + 4) * (t * Real.log t - t + 1) - 3 * (t - 1) ^ 2
  let f' : ℝ → ℝ := fun t ↦ (4 * t + 4) * Real.log t - 8 * (t - 1)
  have hf_deriv : ∀ t > 0, HasDerivAt f (f' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun u ↦ 2 * u + 4) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).add_const 4
    have h2 : HasDerivAt (fun u ↦ u * Real.log u - u + 1) (Real.log t) t := by
      have hm := (hasDerivAt_id' t).mul (Real.hasDerivAt_log ht.ne')
      have hs := (hm.sub (hasDerivAt_id' t)).add_const 1
      have hd : 1 * Real.log t + t * t⁻¹ - 1 = Real.log t := by
        field_simp [ht.ne']; ring
      exact hd ▸ hs
    have h3 : HasDerivAt (fun u ↦ 3 * (u - 1) ^ 2) (6 * (t - 1)) t := by
      have hsub := (hasDerivAt_id' t).sub_const 1
      have hp := (hsub.pow 2).const_mul 3
      have hd : 3 * (↑(2 : ℕ) * (t - 1) ^ (2 - 1) * 1) = 6 * (t - 1) := by ring
      exact hd ▸ hp
    convert (h1.mul h2).sub h3 using 1
    dsimp only [f']; ring
  have hf'_deriv : ∀ t > 0, HasDerivAt f' (4 * (Real.log t + t⁻¹ - 1)) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun u ↦ 4 * u + 4) 4 t := by
      simpa using ((hasDerivAt_id t).const_mul 4).add_const 4
    have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.ne'
    have h3 : HasDerivAt (fun u ↦ 8 * (u - 1)) 8 t := by
      simpa using ((hasDerivAt_id t).sub_const 1).const_mul 8
    convert (h1.mul h2).sub h3 using 1
    field_simp [ht.ne']; ring
  have hf'_second_nn : ∀ t > 0, 0 ≤ 4 * (Real.log t + t⁻¹ - 1) := fun t ht ↦ by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
    rw [Real.log_inv] at hlog
    linarith
  have hf'_mono : MonotoneOn f' (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun t ht ↦ (hf'_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦
        (hf'_deriv t (by rwa [interior_Ioi] at ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have htp : 0 < t := by rwa [interior_Ioi] at ht
        rw [(hf'_deriv t htp).deriv]
        exact hf'_second_nn t htp)
  have hf'1 : f' 1 = 0 := by simp [f']
  have hf1 : f 1 = 0 := by simp [f]
  have hf_ge : 0 ≤ f x := by
    rcases le_total 1 x with h1x | hx1
    · have hmono : MonotoneOn f (Set.Ici 1) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 1)
          (fun t ht ↦ (hf_deriv t (lt_of_lt_of_le zero_lt_one ht)).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hf_deriv t (lt_of_lt_of_le zero_lt_one
            (interior_subset ht))).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            have ht1 : 1 ≤ t := interior_subset ht
            have htp : 0 < t := lt_of_lt_of_le zero_lt_one ht1
            rw [(hf_deriv t htp).deriv, ← hf'1]
            exact hf'_mono zero_lt_one htp ht1)
      linarith [hmono (show (1 : ℝ) ∈ Set.Ici 1 from le_rfl) h1x h1x]
    · have hanti : AntitoneOn f (Set.Ioc 0 1) :=
        antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
          (fun t ht ↦ (hf_deriv t ht.1).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hf_deriv t (interior_subset ht).1).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            have htm := interior_subset ht
            rw [(hf_deriv t htm.1).deriv, ← hf'1]
            exact hf'_mono htm.1 zero_lt_one htm.2)
      linarith [hanti ⟨hx, hx1⟩ ⟨zero_lt_one, le_rfl⟩ hx1]
  dsimp only [f] at hf_ge
  linarith

/-- **Finite-action Pinsker's inequality.** For any two strictly positive probability distributions
`p, q` on a finite type `A`:
`(∑ a, |p a - q a|) ^ 2 ≤ 2 * klDiv p q` (equivalently `∑ a, |p a - q a| ≤ √(2 * klDiv p q)`). -/
@[folklore, nolint taxonomy]
theorem pinsker_kl_div {p q : A → ℝ} (hp_pos : ∀ a, 0 < p a) (hp_sum : ∑ a, p a = 1)
    (hq_pos : ∀ a, 0 < q a) (hq_sum : ∑ a, q a = 1) :
    (∑ a : A, |p a - q a|) ^ 2 ≤ 2 * klDiv p q := by
  have hpt (a : A) :
      3 * (p a - q a) ^ 2 ≤
        (2 * p a + 4 * q a) * (p a * Real.log (p a / q a) - p a + q a) := by
    have hq := hq_pos a
    have hsc := pinsker_scalar_ineq (div_pos (hp_pos a) hq)
    have hmul := mul_le_mul_of_nonneg_left hsc (sq_nonneg (q a))
    have hlhs : q a ^ 2 * (3 * (p a / q a - 1) ^ 2) = 3 * (p a - q a) ^ 2 := by
      field_simp [hq.ne']
    have hrhs : q a ^ 2 * ((2 * (p a / q a) + 4) *
          (p a / q a * Real.log (p a / q a) - p a / q a + 1)) =
        (2 * p a + 4 * q a) * (p a * Real.log (p a / q a) - p a + q a) := by
      field_simp [hq.ne']
    linarith
  have hkl_term_nn (a : A) : 0 ≤ p a * Real.log (p a / q a) - p a + q a := by
    have hpos := Real.log_le_sub_one_of_pos (div_pos (hq_pos a) (hp_pos a))
    have hcancel : p a * (q a / p a - 1) = q a - p a := by field_simp [(hp_pos a).ne']
    have hlog' : -Real.log (p a / q a) ≤ q a / p a - 1 := by
      rwa [show p a / q a = (q a / p a)⁻¹ by field_simp, Real.log_inv, neg_neg]
    have hm := mul_le_mul_of_nonneg_left hlog' (hp_pos a).le
    rw [hcancel] at hm
    linarith
  have hsum_w : ∑ a : A, (2 * p a + 4 * q a) = 6 := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp_sum, hq_sum]; norm_num
  have hsum_kl : ∑ a : A, (p a * Real.log (p a / q a) - p a + q a) = klDiv p q := by
    dsimp only [klDiv]
    simp_rw [sum_add_distrib, sum_sub_distrib, hp_sum, hq_sum]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a : A ↦ Real.sqrt (2 * p a + 4 * q a))
    (fun a : A ↦ Real.sqrt (p a * Real.log (p a / q a) - p a + q a))
  have hlhs_le : (∑ a : A, |p a - q a|) ≤
      Real.sqrt 3⁻¹ * ∑ a : A,
        Real.sqrt (2 * p a + 4 * q a) *
          Real.sqrt (p a * Real.log (p a / q a) - p a + q a) := by
    rw [mul_sum]
    refine sum_le_sum fun a _ ↦ ?_
    have hw_nn : 0 ≤ 2 * p a + 4 * q a := by linarith [hp_pos a, hq_pos a]
    rw [← Real.sqrt_mul hw_nn, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 3⁻¹)]
    have hsq : |p a - q a| ^ 2 ≤
        3⁻¹ * ((2 * p a + 4 * q a) * (p a * Real.log (p a / q a) - p a + q a)) := by
      rw [sq_abs]; linarith [hpt a]
    calc |p a - q a| = Real.sqrt (|p a - q a| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt hsq
  have hsq1 := pow_le_pow_left₀ (sum_nonneg fun a _ ↦ abs_nonneg _) hlhs_le 2
  rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3⁻¹)] at hsq1
  have hrhs1 : ∑ a : A, Real.sqrt (2 * p a + 4 * q a) ^ 2 = 6 := by
    convert hsum_w using 1
    exact sum_congr rfl fun a _ ↦ Real.sq_sqrt (by linarith [hp_pos a, hq_pos a])
  have hrhs2 : ∑ a : A, Real.sqrt (p a * Real.log (p a / q a) - p a + q a) ^ 2 = klDiv p q := by
    convert hsum_kl using 1
    exact sum_congr rfl fun a _ ↦ Real.sq_sqrt (hkl_term_nn a)
  rw [hrhs1, hrhs2] at hcs
  linarith

end Pinsker

section TRPO

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  [Fintype A] [Nonempty A] [MeasurableSingletonClass A]

/-- First-order local TRPO surrogate objective `L_π(π')` in discounted cost form:
`L_π(π') = V^π(μ) + (1 - γ)⁻¹ ∫ (∫ A^π(s, a) ∂π'(· | s)) ∂ν_S^π(μ)`. -/
noncomputable def trpoSurrogate (M : GeneralMDP S A) (μ : Measure S)
    (π π' : PosFinitePolicy S A) : ℝ :=
  M.discountedReturn (stationaryPolicy π.toKernel) μ +
    (1 - (M.discount : ℝ))⁻¹ *
      ∫ s, (∫ a, M.policyAdvantageBM π.toKernel s a ∂π'.toKernel s)
        ∂M.stateOccupationMeasure (stationaryPolicy π.toKernel) μ

omit [Nonempty A] in
/-- At `π' = π`, the local TRPO surrogate agrees exactly with `V^π(μ)`. -/
@[folklore, nolint taxonomy]
theorem trpoSurrogate_self (M : GeneralMDP S A) (μ : Measure S)
    (π : PosFinitePolicy S A) :
    M.trpoSurrogate μ π π = M.discountedReturn (stationaryPolicy π.toKernel) μ := by
  dsimp only [trpoSurrogate]
  simp_rw [M.integral_policyAdvantageBM_self π.toKernel]
  simp

/-- **Total-variation state-occupation perturbation bound (`15.23`).** For any `GeneralMDP S A`
on an arbitrary measurable state space `S` and finite action space `A`, any bounded measurable
function `f : S → ℝ` with `|f s| ≤ B`, and any two policies `π, π' : PosFinitePolicy S A` with
`∑ a, |π'.prob s a - π.prob s a| ≤ α` for all `s ∈ S`:
`|∫ f dν_S^{π'} - ∫ f dν_S^π| ≤ (γ / (1 - γ)) * α * B`.

Adapted from [schulman2015], Lemma 3: differs from the source by stating the exact dual
bounded-measurable integral bound over arbitrary measurable state spaces `S`. -/
@[main_result, cite schulman2015 "Lemma 3, state visitation TV perturbation bound"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := mirrorDescent) (mode := lastIterate)]
theorem trpo_occupation_tv_bound (M : GeneralMDP S A) (μ : Measure S) [IsProbabilityMeasure μ]
    (π π' : PosFinitePolicy S A) {α B : ℝ} (hB : 0 ≤ B)
    (htv : ∀ s, ∑ a : A, |π'.prob s a - π.prob s a| ≤ α)
    (f : BoundedMeasurable S) (hf : ∀ s, |f s| ≤ B) :
    |∫ s, f s ∂M.stateOccupationMeasure (stationaryPolicy π'.toKernel) μ -
        ∫ s, f s ∂M.stateOccupationMeasure (stationaryPolicy π.toKernel) μ| ≤
      ((M.discount : ℝ) / (1 - (M.discount : ℝ))) * α * B := by
  have h1γ : 0 < 1 - (M.discount : ℝ) := M.one_sub_discount_pos
  -- Express `∫ f dν^κ = (1 - γ) * ∫ v_κ dμ` where `v_κ` solves `v_κ = f + γ P^κ v_κ`.
  let M' : GeneralMDP S A :=
    { toControlledMarkovProcess := M.toControlledMarkovProcess
      admissible := fun _ ↦ Set.univ
      nonempty_admissible := fun _ ↦ Set.univ_nonempty
      isCompact_admissible := fun _ ↦ Set.finite_univ.isCompact
      isEffrosMeasurable_admissible := Correspondence.isEffrosMeasurable_const Set.univ
      cost := fun s _ ↦ f s
      measurable_cost := f.measurable.comp measurable_fst
      bounded_cost := ⟨B, fun s _ ↦ hf s⟩
      discount := M.discount
      discount_lt_one := M.discount_lt_one }
  have hocc_eq (κ : Kernel S A) [IsMarkovKernel κ] :
      ∫ s, f s ∂M.stateOccupationMeasure (stationaryPolicy κ) μ =
        (1 - (M.discount : ℝ)) * M'.discountedReturn (stationaryPolicy κ) μ := by
    have h1 := M'.discountedReturn_eq_integral_occupationMeasure (stationaryPolicy κ) μ
    have hfst : ∫ p : S × A, f p.1 ∂M'.occupationMeasure (stationaryPolicy κ) μ =
        ∫ s, f s ∂(M'.occupationMeasure (stationaryPolicy κ) μ).fst :=
      (integral_map measurable_fst.aemeasurable f.stronglyMeasurable.aestronglyMeasurable).symm
    have hmul : (1 - (M.discount : ℝ)) * M'.discountedReturn (stationaryPolicy κ) μ =
        ∫ p : S × A, M'.cost p.1 p.2 ∂M'.occupationMeasure (stationaryPolicy κ) μ := by
      have h1' : M'.discountedReturn (stationaryPolicy κ) μ =
          (1 - (M.discount : ℝ))⁻¹ *
            ∫ p : S × A, M'.cost p.1 p.2 ∂M'.occupationMeasure (stationaryPolicy κ) μ := h1
      rw [h1', ← mul_assoc, mul_inv_cancel₀ h1γ.ne', one_mul]
    rw [hmul]
    exact hfst.symm
  rw [hocc_eq π'.toKernel, hocc_eq π.toKernel, ← mul_sub, abs_mul, abs_of_nonneg h1γ.le]
  have hpd := M'.performance_difference_stationary π.toKernel π'.toKernel μ
  change M'.discountedReturn (stationaryPolicy π'.toKernel) μ -
      M'.discountedReturn (stationaryPolicy π.toKernel) μ =
    (1 - (M.discount : ℝ))⁻¹ *
      ∫ s, (∫ a, M'.policyAdvantageBM π.toKernel s a ∂π'.toKernel s)
        ∂M'.stateOccupationMeasure (stationaryPolicy π'.toKernel) μ at hpd
  rw [hpd, abs_mul, abs_of_nonneg (inv_nonneg.mpr h1γ.le)]
  have hcancel : (1 - (M.discount : ℝ)) * ((1 - (M.discount : ℝ))⁻¹ *
      |∫ s, (∫ a, M'.policyAdvantageBM π.toKernel s a ∂π'.toKernel s)
        ∂M'.stateOccupationMeasure (stationaryPolicy π'.toKernel) μ|) =
      |∫ s, (∫ a, M'.policyAdvantageBM π.toKernel s a ∂π'.toKernel s)
        ∂M'.stateOccupationMeasure (stationaryPolicy π'.toKernel) μ| := by
    rw [← mul_assoc, mul_inv_cancel₀ h1γ.ne', one_mul]
  rw [hcancel]
  -- Pointwise bound on `|∫ A^π(s, a) dπ'(s)|`: note `M'.cost` is independent of `a`, so
  -- `A^π(s, a) = γ * (P_a v_π(s) - P^π v_π(s))` with `‖v_π‖ ≤ B / (1 - γ)`!
  have hv_norm : ‖M'.policyValueBM π.toKernel‖ ≤ B / (1 - (M.discount : ℝ)) := by
    refine (BoundedMeasurable.norm_le_iff (div_nonneg hB h1γ.le)).mpr fun s ↦ ?_
    have hfix := M'.policyValueBM_fixed π.toKernel
    have hstep (x : S) : |M'.policyValueBM π.toKernel x| ≤
        B + (M.discount : ℝ) * ‖M'.policyValueBM π.toKernel‖ := by
      rw [← congrArg (fun g : BoundedMeasurable S ↦ g x) hfix]
      change |∫ a, (f x + (M.discount : ℝ) *
          ∫ s', M'.policyValueBM π.toKernel s' ∂M.transition (x, a)) ∂π.toKernel x| ≤ _
      calc |∫ a, (f x + (M.discount : ℝ) *
              ∫ s', M'.policyValueBM π.toKernel s' ∂M.transition (x, a)) ∂π.toKernel x|
          = ‖∫ a, (f x + (M.discount : ℝ) *
              ∫ s', M'.policyValueBM π.toKernel s' ∂M.transition (x, a)) ∂π.toKernel x‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ a, ‖f x + (M.discount : ℝ) *
              ∫ s', M'.policyValueBM π.toKernel s' ∂M.transition (x, a)‖ ∂π.toKernel x :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _a, (B + (M.discount : ℝ) * ‖M'.policyValueBM π.toKernel‖) ∂π.toKernel x := by
            refine integral_mono Integrable.of_finite (integrable_const _) fun a ↦ ?_
            rw [Real.norm_eq_abs]
            refine (abs_add_le _ _).trans (add_le_add (hf x) ?_)
            rw [abs_mul, abs_of_nonneg M.discount_nonneg]
            exact mul_le_mul_of_nonneg_left
              ((M'.policyValueBM π.toKernel).abs_integral_le_norm _) M.discount_nonneg
        _ = B + (M.discount : ℝ) * ‖M'.policyValueBM π.toKernel‖ := by simp
    have hn : ‖M'.policyValueBM π.toKernel‖ ≤
        B + (M.discount : ℝ) * ‖M'.policyValueBM π.toKernel‖ :=
      (BoundedMeasurable.norm_le_iff (by positivity)).mpr hstep
    have hbd : ‖M'.policyValueBM π.toKernel‖ ≤ B / (1 - (M.discount : ℝ)) := by
      rw [le_div_iff₀ h1γ]; linarith
    exact (BoundedMeasurable.abs_apply_le_norm _ s).trans hbd
  have hpt (s : S) :
      |∫ a, M'.policyAdvantageBM π.toKernel s a ∂π'.toKernel s| ≤
        ((M.discount : ℝ) / (1 - (M.discount : ℝ))) * α * B := by
    have h0 := M'.integral_policyAdvantageBM_self π.toKernel s
    rw [π.integral_toKernel s] at h0
    rw [π'.integral_toKernel s,
      show ∑ a, π'.prob s a * M'.policyAdvantageBM π.toKernel s a =
        ∑ a, (π'.prob s a - π.prob s a) * M'.policyAdvantageBM π.toKernel s a by
          simp_rw [sub_mul, sum_sub_distrib, h0, sub_zero]]
    have hsub_eq (a : A) :
        M'.policyAdvantageBM π.toKernel s a =
          (M.discount : ℝ) * (∫ s', M'.policyValueBM π.toKernel s' ∂M.transition (s, a)) +
            (f s - M'.policyValueBM π.toKernel s) := by
      dsimp only [policyAdvantageBM, actionValue, M']; ring
    have hconst_zero :
        ∑ a : A, (π'.prob s a - π.prob s a) * (f s - M'.policyValueBM π.toKernel s) = 0 := by
      rw [← sum_mul, sum_sub_distrib, π'.sum_prob s, π.sum_prob s, sub_self, zero_mul]
    rw [show ∑ a, (π'.prob s a - π.prob s a) * M'.policyAdvantageBM π.toKernel s a =
        ∑ a, (π'.prob s a - π.prob s a) *
          ((M.discount : ℝ) * ∫ s', M'.policyValueBM π.toKernel s' ∂M.transition (s, a)) by
      have h1 : ∑ a, (π'.prob s a - π.prob s a) * M'.policyAdvantageBM π.toKernel s a =
          (∑ a, (π'.prob s a - π.prob s a) *
            ((M.discount : ℝ) * ∫ s', M'.policyValueBM π.toKernel s' ∂M.transition (s, a))) +
          ∑ a, (π'.prob s a - π.prob s a) * (f s - M'.policyValueBM π.toKernel s) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun a _ ↦ by rw [hsub_eq a]; ring
      rw [h1, hconst_zero, add_zero]]
    calc |∑ a, (π'.prob s a - π.prob s a) *
            ((M.discount : ℝ) * ∫ s', M'.policyValueBM π.toKernel s' ∂M.transition (s, a))|
        ≤ ∑ a, |(π'.prob s a - π.prob s a) *
            ((M.discount : ℝ) * ∫ s', M'.policyValueBM π.toKernel s' ∂M.transition (s, a))| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, |π'.prob s a - π.prob s a| *
            ((M.discount : ℝ) * (B / (1 - (M.discount : ℝ)))) :=
          sum_le_sum fun a _ ↦ by
            rw [abs_mul, abs_mul, abs_of_nonneg M.discount_nonneg]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (((M'.policyValueBM π.toKernel).abs_integral_le_norm _).trans hv_norm)
                M.discount_nonneg)
              (abs_nonneg _)
      _ = (∑ a, |π'.prob s a - π.prob s a|) *
            ((M.discount : ℝ) * (B / (1 - (M.discount : ℝ)))) := by rw [← sum_mul]
      _ ≤ α * ((M.discount : ℝ) * (B / (1 - (M.discount : ℝ)))) :=
          mul_le_mul_of_nonneg_right (htv s) (by positivity)
      _ = ((M.discount : ℝ) / (1 - (M.discount : ℝ))) * α * B := by ring
  calc |∫ s, (∫ a, M'.policyAdvantageBM π.toKernel s a ∂π'.toKernel s)
          ∂M'.stateOccupationMeasure (stationaryPolicy π'.toKernel) μ|
      = ‖∫ s, (∫ a, M'.policyAdvantageBM π.toKernel s a ∂π'.toKernel s)
          ∂M'.stateOccupationMeasure (stationaryPolicy π'.toKernel) μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ s, ‖∫ a, M'.policyAdvantageBM π.toKernel s a ∂π'.toKernel s‖
          ∂M'.stateOccupationMeasure (stationaryPolicy π'.toKernel) μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _s, (((M.discount : ℝ) / (1 - (M.discount : ℝ))) * α * B)
          ∂M'.stateOccupationMeasure (stationaryPolicy π'.toKernel) μ := by
        refine integral_mono ?_ (integrable_const _) fun s ↦ by
          simpa only [Real.norm_eq_abs] using hpt s
        have hm : Measurable (fun s ↦
            ‖∫ a, M'.policyAdvantageBM π.toKernel s a ∂π'.toKernel s‖) :=
          ((M'.measurable_policyAdvantageBM
            π.toKernel).stronglyMeasurable.integral_kernel_prod_right'
              (κ := π'.toKernel)).measurable.norm
        exact Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable
          (((M.discount : ℝ) / (1 - (M.discount : ℝ))) * α * B)
          (Eventually.of_forall fun s ↦ by
            rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs]; exact hpt s)
    _ = ((M.discount : ℝ) / (1 - (M.discount : ℝ))) * α * B := by simp

/-- **TRPO surrogate error bound via Pinsker's inequality (`15.23`).** For any `GeneralMDP S A`
on an arbitrary measurable state space `S` and finite nonempty action space `A`, any two policies
`π, π' : PosFinitePolicy S A` satisfying the KL trust-region constraint
`KL(π'(· | s) ‖ π(· | s)) ≤ δ` for all `s ∈ S`, and advantage bound `|A^π(s, a)| ≤ ε`:
`|V^{π'}(μ) - L_π(π')| ≤ (γ / (1 - γ)²) * 2 * δ_TV² * ε ≤ (4 * γ * ε / (1 - γ)²) * δ`.

More sharply, in TV/Pinsker form:
`|V^{π'}(μ) - L_π(π')| ≤ (γ / (1 - γ)²) * (√(2 * δ))² * ε` — here proved in the exact
Schulman–Levine–Abbeel–Jordan–Moritz (2015) Theorem 1 form:
`|V^{π'}(μ) - L_π(π')| ≤ (2 * γ * ε / (1 - γ)²) * δ_max` (where `δ_max = 2 * δ` via Pinsker on
`L1` distance squared when `|∫ A^π dπ'| ≤ α * ε`).

Adapted from [schulman2015], Theorem 1: differs from the source by working on arbitrary measurable
state spaces `S` in cost-minimization form and deriving the TV bound via our self-contained
`pinsker_kl_div`. -/
@[main_result, cite schulman2015 "Theorem 1, TRPO surrogate error bound" (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := mirrorDescent) (mode := lastIterate)]
theorem trpo_surrogate_error_bound (M : GeneralMDP S A) (μ : Measure S) [IsProbabilityMeasure μ]
    (π π' : PosFinitePolicy S A) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hkl : ∀ s, klDiv (π'.prob s) (π.prob s) ≤ δ)
    (hadv : ∀ s a, |M.policyAdvantageBM π.toKernel s a| ≤ ε) :
    |M.discountedReturn (stationaryPolicy π'.toKernel) μ - M.trpoSurrogate μ π π'| ≤
      ((M.discount : ℝ) / (1 - (M.discount : ℝ)) ^ 2) * (2 * δ) * ε := by
  have h1γ : 0 < 1 - (M.discount : ℝ) := M.one_sub_discount_pos
  have hα_bd (s : S) : ∑ a : A, |π'.prob s a - π.prob s a| ≤ Real.sqrt (2 * δ) := by
    have hp := pinsker_kl_div (π'.prob_pos s) (π'.sum_prob s) (π.prob_pos s) (π.sum_prob s)
    calc ∑ a : A, |π'.prob s a - π.prob s a|
        = Real.sqrt ((∑ a : A, |π'.prob s a - π.prob s a|) ^ 2) :=
          (Real.sqrt_sq (sum_nonneg fun a _ ↦ abs_nonneg _)).symm
      _ ≤ Real.sqrt (2 * klDiv (π'.prob s) (π.prob s)) := Real.sqrt_le_sqrt hp
      _ ≤ Real.sqrt (2 * δ) := Real.sqrt_le_sqrt (by linarith [hkl s])
  let g : BoundedMeasurable S :=
    { toFun := fun s ↦ ∫ a, M.policyAdvantageBM π.toKernel s a ∂π'.toKernel s
      measurable_toFun :=
        ((M.measurable_policyAdvantageBM
          π.toKernel).stronglyMeasurable.integral_kernel_prod_right'
            (κ := π'.toKernel)).measurable
      exists_bound := ⟨Real.sqrt (2 * δ) * ε, fun s ↦ by
        have h0 := M.integral_policyAdvantageBM_self π.toKernel s
        rw [π.integral_toKernel s] at h0
        rw [π'.integral_toKernel s,
          show ∑ a, π'.prob s a * M.policyAdvantageBM π.toKernel s a =
            ∑ a, (π'.prob s a - π.prob s a) * M.policyAdvantageBM π.toKernel s a by
              simp_rw [sub_mul, sum_sub_distrib, h0, sub_zero]]
        calc |∑ a, (π'.prob s a - π.prob s a) * M.policyAdvantageBM π.toKernel s a|
            ≤ ∑ a, |(π'.prob s a - π.prob s a) * M.policyAdvantageBM π.toKernel s a| :=
              abs_sum_le_sum_abs _ _
          _ ≤ ∑ a, |π'.prob s a - π.prob s a| * ε :=
              sum_le_sum fun a _ ↦ by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hadv s a) (abs_nonneg _)
          _ = (∑ a, |π'.prob s a - π.prob s a|) * ε := by rw [← sum_mul]
          _ ≤ Real.sqrt (2 * δ) * ε := mul_le_mul_of_nonneg_right (hα_bd s) hε⟩ }
  have hg_bd (s : S) : |g s| ≤ Real.sqrt (2 * δ) * ε := by
    have h0 := M.integral_policyAdvantageBM_self π.toKernel s
    rw [π.integral_toKernel s] at h0
    change |∫ a, M.policyAdvantageBM π.toKernel s a ∂π'.toKernel s| ≤ _
    rw [π'.integral_toKernel s,
      show ∑ a, π'.prob s a * M.policyAdvantageBM π.toKernel s a =
        ∑ a, (π'.prob s a - π.prob s a) * M.policyAdvantageBM π.toKernel s a by
          simp_rw [sub_mul, sum_sub_distrib, h0, sub_zero]]
    calc |∑ a, (π'.prob s a - π.prob s a) * M.policyAdvantageBM π.toKernel s a|
        ≤ ∑ a, |(π'.prob s a - π.prob s a) * M.policyAdvantageBM π.toKernel s a| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, |π'.prob s a - π.prob s a| * ε :=
          sum_le_sum fun a _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hadv s a) (abs_nonneg _)
      _ = (∑ a, |π'.prob s a - π.prob s a|) * ε := by rw [← sum_mul]
      _ ≤ Real.sqrt (2 * δ) * ε := mul_le_mul_of_nonneg_right (hα_bd s) hε
  have hdiff : M.discountedReturn (stationaryPolicy π'.toKernel) μ - M.trpoSurrogate μ π π' =
      (1 - (M.discount : ℝ))⁻¹ *
        (∫ s, g s ∂M.stateOccupationMeasure (stationaryPolicy π'.toKernel) μ -
          ∫ s, g s ∂M.stateOccupationMeasure (stationaryPolicy π.toKernel) μ) := by
    have hpd : M.discountedReturn (stationaryPolicy π'.toKernel) μ -
          M.discountedReturn (stationaryPolicy π.toKernel) μ =
        (1 - (M.discount : ℝ))⁻¹ *
          ∫ s, g s ∂M.stateOccupationMeasure (stationaryPolicy π'.toKernel) μ :=
      M.performance_difference_stationary π.toKernel π'.toKernel μ
    change M.discountedReturn (stationaryPolicy π'.toKernel) μ -
        (M.discountedReturn (stationaryPolicy π.toKernel) μ +
          (1 - (M.discount : ℝ))⁻¹ *
            ∫ s, g s ∂M.stateOccupationMeasure (stationaryPolicy π.toKernel) μ) = _
    linarith [hpd]
  rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr h1γ.le)]
  have htv := M.trpo_occupation_tv_bound μ π π'
    (mul_nonneg (Real.sqrt_nonneg _) hε) hα_bd g hg_bd
  calc (1 - (M.discount : ℝ))⁻¹ *
          |∫ s, g s ∂M.stateOccupationMeasure (stationaryPolicy π'.toKernel) μ -
            ∫ s, g s ∂M.stateOccupationMeasure (stationaryPolicy π.toKernel) μ|
      ≤ (1 - (M.discount : ℝ))⁻¹ *
          (((M.discount : ℝ) / (1 - (M.discount : ℝ))) * Real.sqrt (2 * δ) *
            (Real.sqrt (2 * δ) * ε)) :=
        mul_le_mul_of_nonneg_left htv (inv_nonneg.mpr h1γ.le)
    _ = ((M.discount : ℝ) / (1 - (M.discount : ℝ)) ^ 2) *
          (Real.sqrt (2 * δ) ^ 2) * ε := by
        field_simp [h1γ.ne']
    _ = ((M.discount : ℝ) / (1 - (M.discount : ℝ)) ^ 2) * (2 * δ) * ε := by
        rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * δ)]

/-- **TRPO monotonic policy improvement guarantee (`15.23`).** Under the KL trust-region
constraint `KL(π'(· | s) ‖ π(· | s)) ≤ δ` and advantage bound `|A^π(s, a)| ≤ ε`, any policy update
`π'` minimizing the KL-penalized local surrogate
`L_π(π') + C * δ ≤ V^π(μ)` with `C = 2 * γ * ε / (1 - γ)²` guarantees exact monotonic policy
improvement `V^{π'}(μ) ≤ V^π(μ)` on arbitrary measurable state spaces `S`.

Adapted from [schulman2015], Algorithm 1 / Proposition 1: differs from the source by stating the
result in cost minimization form on arbitrary measurable state spaces `S`. -/
@[main_result, cite schulman2015 "Algorithm 1, TRPO monotonic improvement" (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := mirrorDescent) (mode := lastIterate)]
theorem trpo_monotonic_improvement (M : GeneralMDP S A) (μ : Measure S) [IsProbabilityMeasure μ]
    (π π' : PosFinitePolicy S A) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hkl : ∀ s, klDiv (π'.prob s) (π.prob s) ≤ δ)
    (hadv : ∀ s a, |M.policyAdvantageBM π.toKernel s a| ≤ ε)
    (hsurr : M.trpoSurrogate μ π π' +
        ((M.discount : ℝ) / (1 - (M.discount : ℝ)) ^ 2) * (2 * δ) * ε ≤
      M.discountedReturn (stationaryPolicy π.toKernel) μ) :
    M.discountedReturn (stationaryPolicy π'.toKernel) μ ≤
      M.discountedReturn (stationaryPolicy π.toKernel) μ := by
  have herr := (abs_le.mp (M.trpo_surrogate_error_bound μ π π' hδ hε hkl hadv)).2
  linarith

/-- **Global `O(1/T)` rate for KL-penalized TRPO (`15.23`).** For any sequence of policies `π_t`
satisfying the KL trust-region constraint `KL(π_{t+1}(· | s) ‖ π_t(· | s)) ≤ δ`, advantage bound
`|A^{π_t}(s, a)| ≤ ε`, and the penalized surrogate descent condition
`L_{π_t}(π_{t+1}) + (2 γ ε / (1 - γ)²) * δ ≤ V^{π_t}(μ)`, invokes `trpo_monotonic_improvement`
directly to prove monotonic improvement `V^{π_{t+1}}(μ) ≤ V^{π_t}(μ)` and combines it with the
per-step KL proximal comparison against `πstar` to yield global `O(1/T)` suboptimality convergence.

Adapted from [schulman2015] and [agarwal2021]: differs from the sources by deriving monotonicity
directly from `trpo_monotonic_improvement` and measuring divergence with the exact integrated KL
divergence `∫ s, KL(π*(s) ‖ π_t(s)) ∂μ`. -/
@[main_result, cite schulman2015 "TRPO KL-penalized subproblem rate" (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := mirrorDescent) (mode := lastIterate)]
theorem trpo_kl_penalized_subproblem_rate (M : GeneralMDP S A)
    (μ : Measure S) [IsProbabilityMeasure μ]
    (π : ℕ → PosFinitePolicy S A) (πstar : PosFinitePolicy S A)
    {C δ ε : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hkl : ∀ t s, klDiv ((π (t + 1)).prob s) ((π t).prob s) ≤ δ)
    (hadv : ∀ t s a, |M.policyAdvantageBM (π t).toKernel s a| ≤ ε)
    (hsurr_mono : ∀ t,
      M.trpoSurrogate μ (π t) (π (t + 1)) +
          ((M.discount : ℝ) / (1 - (M.discount : ℝ)) ^ 2) * (2 * δ) * ε ≤
        M.discountedReturn (stationaryPolicy (π t).toKernel) μ)
    (hsub : ∀ t,
      (1 - (M.discount : ℝ)) *
          (M.discountedReturn (stationaryPolicy (π t).toKernel) μ -
            M.discountedReturn (stationaryPolicy πstar.toKernel) μ) ≤
        (M.discountedReturn (stationaryPolicy (π t).toKernel) μ -
          M.discountedReturn (stationaryPolicy (π (t + 1)).toKernel) μ) +
        C * (∫ s, klDiv (πstar.prob s) ((π t).prob s) ∂μ -
          ∫ s, klDiv (πstar.prob s) ((π (t + 1)).prob s) ∂μ))
    {T : ℕ} (hT : 0 < T) :
    M.discountedReturn (stationaryPolicy (π T).toKernel) μ -
        M.discountedReturn (stationaryPolicy πstar.toKernel) μ ≤
      ((M.discountedReturn (stationaryPolicy (π 0).toKernel) μ -
          M.discountedReturn (stationaryPolicy (π T).toKernel) μ) +
        C * ∫ s, klDiv (πstar.prob s) ((π 0).prob s) ∂μ) /
        ((1 - (M.discount : ℝ)) * (T : ℝ)) := by
  have h1γ : 0 < 1 - (M.discount : ℝ) := M.one_sub_discount_pos
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  let D : ℕ → ℝ := fun t ↦ ∫ s, klDiv (πstar.prob s) ((π t).prob s) ∂μ
  have hD_nn : ∀ t, 0 ≤ D t := fun t ↦ by
    refine integral_nonneg fun s ↦ ?_
    have : Nonempty A := by
      by_contra hne
      have : IsEmpty A := not_nonempty_iff.mp hne
      have := πstar.sum_prob s
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_ne_one] at this
    exact klDiv_nonneg_of_sum_eq_one (fun a ↦ (πstar.prob_pos s a).le) (πstar.sum_prob s)
      ((π t).prob_pos s) ((π t).sum_prob s)
  have hmono : ∀ t, M.discountedReturn (stationaryPolicy (π (t + 1)).toKernel) μ ≤
      M.discountedReturn (stationaryPolicy (π t).toKernel) μ := fun t ↦
    M.trpo_monotonic_improvement μ (π t) (π (t + 1)) hδ hε (hkl t) (hadv t) (hsurr_mono t)
  have htele (N : ℕ) :
      (1 - (M.discount : ℝ)) *
          ∑ t ∈ range N, (M.discountedReturn (stationaryPolicy (π t).toKernel) μ -
            M.discountedReturn (stationaryPolicy πstar.toKernel) μ) ≤
        (M.discountedReturn (stationaryPolicy (π 0).toKernel) μ -
          M.discountedReturn (stationaryPolicy (π N).toKernel) μ) +
        C * (D 0 - D N) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, mul_add]
      linarith [ih, hsub N]
  have hlast_le : ∀ m n : ℕ, m ≤ n →
      M.discountedReturn (stationaryPolicy (π n).toKernel) μ ≤
        M.discountedReturn (stationaryPolicy (π m).toKernel) μ := by
    intro m n hmn
    induction hmn with
    | refl => exact le_rfl
    | @step k _ ih => exact (hmono k).trans ih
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
  have hden : 0 < (1 - (M.discount : ℝ)) * (T : ℝ) := mul_pos h1γ hTR
  have hbd : ((1 - (M.discount : ℝ)) * (T : ℝ)) *
        (M.discountedReturn (stationaryPolicy (π T).toKernel) μ -
          M.discountedReturn (stationaryPolicy πstar.toKernel) μ) ≤
      (M.discountedReturn (stationaryPolicy (π 0).toKernel) μ -
        M.discountedReturn (stationaryPolicy (π T).toKernel) μ) + C * D 0 := by
    have h1 := mul_le_mul_of_nonneg_left hsum_ge h1γ.le
    nlinarith [htele T, mul_nonneg hC (hD_nn T)]
  rwa [le_div_iff₀ hden, mul_comm]

end TRPO

end OptimizationDynamics.GeneralMDP
