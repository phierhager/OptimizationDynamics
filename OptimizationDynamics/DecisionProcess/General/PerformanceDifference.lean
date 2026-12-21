/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.OccupancyFlow
public import OptimizationDynamics.DecisionProcess.General.PolicyIteration
import OptimizationDynamics.Meta.Provenance

/-!
# General-state performance difference lemma (`14.24`)

For any general discounted MDP `M` on an arbitrary measurable state space `S` and arbitrary
measurable action space `A` (with no continuity, compactness, or finite-space assumptions), this
module defines the exact policy advantage function
`A^κ(s, a) = Q^κ(s, a) - v^κ(s)` and establishes the general discounted performance difference
lemma (Kakade–Langford 2002; Puterman Chapter 6):

* **Full-history PDL (`performance_difference_history`)**: For every full-history randomized
  policy `π` and every stationary randomized Markov kernel `κ`,
  `V^π(μ) - V^κ(μ) = (1 - γ)⁻¹ ∫ A^κ(s, a) dν^π(s, a)`.
* **Stationary PDL (`performance_difference_stationary`)**: Normalized, unnormalized, and
  state-occupation-disintegrated forms comparing any two stationary randomized policies `κ, κ'`.
* **Deterministic specialization & policy-improvement corollaries**:
  `performance_difference_deterministic`, `discountedReturn_le_of_advantage_nonpos`,
  `optimal_of_advantage_nonneg`, and the quantitative advantage-supremum bound
  `abs_discountedReturn_sub_le_advantage_sup`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics.GeneralMDP

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  (M : GeneralMDP S A)

/-- Advantage function of a stationary randomized Markov policy `κ` under the cost-minimization
convention: `A^κ(s, a) = Q^κ(s, a) - v^κ(s)`. -/
noncomputable def policyAdvantageBM (κ : Kernel S A) [IsMarkovKernel κ] (s : S) (a : A) : ℝ :=
  M.actionValue (M.policyValueBM κ) s a - M.policyValueBM κ s

theorem measurable_policyAdvantageBM (κ : Kernel S A) [IsMarkovKernel κ] :
    Measurable (fun p : S × A ↦ M.policyAdvantageBM κ p.1 p.2) := by
  set v := M.policyValueBM κ
  have htrans_m : Measurable (fun p : S × A ↦ ∫ s', v s' ∂M.transition p) :=
    ((v.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × A))).integral_kernel_prod_right' (κ := M.transition)).measurable
  exact (M.measurable_cost.add (htrans_m.const_mul (M.discount : ℝ))).sub
    (v.measurable.comp measurable_fst)

theorem abs_policyAdvantageBM_le (κ : Kernel S A) [IsMarkovKernel κ] (s : S) (a : A) :
    |M.policyAdvantageBM κ s a| ≤
      M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM κ‖ := by
  set v := M.policyValueBM κ
  calc
    |M.actionValue v s a - v s| ≤ |M.actionValue v s a| + |v s| := abs_sub _ _
    _ ≤ (M.costBound + (M.discount : ℝ) * ‖v‖) + ‖v‖ :=
      add_le_add (M.abs_actionValue_le v s a) (v.abs_apply_le_norm s)
    _ = M.costBound + (1 + (M.discount : ℝ)) * ‖v‖ := by ring

theorem integrable_policyAdvantageBM (κ : Kernel S A) [IsMarkovKernel κ]
    (ρ : Measure (S × A)) [IsFiniteMeasure ρ] :
    Integrable (fun p : S × A ↦ M.policyAdvantageBM κ p.1 p.2) ρ :=
  Integrable.of_bound (M.measurable_policyAdvantageBM κ).aestronglyMeasurable
    (M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM κ‖)
    (Eventually.of_forall fun p ↦ by
      simpa only [Real.norm_eq_abs] using M.abs_policyAdvantageBM_le κ p.1 p.2)

/-- Zero expected on-policy advantage: `∫ a, A^κ(s, a) ∂κ s = 0` at every state `s`. -/
theorem integral_policyAdvantageBM_self (κ : Kernel S A) [IsMarkovKernel κ] (s : S) :
    ∫ a, M.policyAdvantageBM κ s a ∂κ s = 0 := by
  set v := M.policyValueBM κ
  change ∫ a, (M.actionValue v s a - v s) ∂κ s = 0
  rw [integral_sub (M.integrable_actionValue_kernel κ v s) (integrable_const _), integral_const]
  simp only [probReal_univ, one_smul]
  have hfix : ∫ a, M.actionValue v s a ∂κ s = v s :=
    congrArg (fun g : BoundedMeasurable S ↦ g s) (M.policyValueBM_fixed κ)
  linarith

/-- **General performance difference lemma (full-history vs stationary).** On an arbitrary
measurable state space `S` and measurable action space `A`, for every full-history randomized
policy `π`, every stationary randomized Markov kernel `κ`, and every initial probability law `μ`:
`V^π(μ) - V^κ(μ) = (1 - γ)⁻¹ ∫ A^κ(s, a) dν^π(s, a)` [puterman1994]. -/
@[main_result, cite puterman1994 "Chapter 6, policy evaluation and improvement"
  (relation := generalizes)]
theorem performance_difference_history
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (κ : Kernel S A) [IsMarkovKernel κ]
    (μ : Measure S) [IsProbabilityMeasure μ] :
    M.discountedReturn π μ - M.discountedReturn (stationaryPolicy κ) μ =
      (1 - (M.discount : ℝ))⁻¹ *
        ∫ p, M.policyAdvantageBM κ p.1 p.2 ∂M.occupationMeasure π μ := by
  have h := M.advantage_identity_of_balance (M.stateOccupationMeasure_balance π μ)
    (M.policyValueBM κ)
  rw [M.discountedReturn_eq_integral_occupationMeasure π μ,
    M.discountedReturn_stationary_eq_integral_policyValueBM κ μ]
  exact h.symm

/-- **General performance difference lemma (unnormalized occupation measure).**
`V^π(μ) - V^κ(μ) = ∫ A^κ(s, a) dη^π(s, a)` for every full-history policy `π` and
stationary Markov kernel `κ` [puterman1994]. -/
theorem performance_difference_history_unnormalized
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (κ : Kernel S A) [IsMarkovKernel κ]
    (μ : Measure S) [IsProbabilityMeasure μ] :
    M.discountedReturn π μ - M.discountedReturn (stationaryPolicy κ) μ =
      ∫ p, M.policyAdvantageBM κ p.1 p.2 ∂M.unnormalizedOccupationMeasure π μ := by
  rw [M.performance_difference_history π κ μ,
    M.occupationMeasure_eq_smul_unnormalized π μ, integral_smul_measure]
  have hcoef : (1 - (M.discount : ℝ≥0∞)).toReal = 1 - (M.discount : ℝ) := by
    rw [ENNReal.toReal_sub_of_le (by exact_mod_cast M.discount_lt_one.le) ENNReal.one_ne_top]
    simp
  rw [hcoef, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ M.one_sub_discount_pos.ne', one_mul]

/-- **General performance difference lemma (stationary vs stationary, state-occupation form).**
For any two stationary randomized Markov kernels `κ, κ'` and initial probability measure `μ`:
`V^{κ'}(μ) - V^κ(μ) = (1 - γ)⁻¹ ∫_S (∫_A A^κ(s, a) ∂κ'(s)) ∂ν_S^{κ'}(s)`
[puterman1994]. -/
@[main_result, cite puterman1994 "Chapter 6, policy evaluation and improvement"
  (relation := generalizes)]
theorem performance_difference_stationary
    (κ κ' : Kernel S A) [IsMarkovKernel κ] [IsMarkovKernel κ']
    (μ : Measure S) [IsProbabilityMeasure μ] :
    M.discountedReturn (stationaryPolicy κ') μ - M.discountedReturn (stationaryPolicy κ) μ =
      (1 - (M.discount : ℝ))⁻¹ *
        ∫ s, (∫ a, M.policyAdvantageBM κ s a ∂κ' s)
          ∂M.stateOccupationMeasure (stationaryPolicy κ') μ := by
  rw [M.performance_difference_history (stationaryPolicy κ') κ μ,
    M.occupationMeasure_stationary_disintegrate κ' μ]
  have hA_int : Integrable (fun p : S × A ↦ M.policyAdvantageBM κ p.1 p.2)
      (M.stateOccupationMeasure (stationaryPolicy κ') μ ⊗ₘ κ') := by
    rw [← M.occupationMeasure_stationary_disintegrate κ' μ]
    exact M.integrable_policyAdvantageBM κ _
  rw [Measure.integral_compProd hA_int]

/-- **Deterministic-policy specialization of the performance difference lemma.** -/
@[main_result, folklore]
theorem performance_difference_deterministic
    (κ : Kernel S A) [IsMarkovKernel κ]
    {f : S → A} (hf : Measurable f)
    (μ : Measure S) [IsProbabilityMeasure μ] :
    M.discountedReturn (deterministicPolicy f hf) μ - M.discountedReturn (stationaryPolicy κ) μ =
      (1 - (M.discount : ℝ))⁻¹ *
        ∫ s, M.policyAdvantageBM κ s (f s)
          ∂M.stateOccupationMeasure (deterministicPolicy f hf) μ := by
  have h := M.performance_difference_stationary κ (Kernel.deterministic f hf) μ
  have heq : M.discountedReturn (deterministicPolicy f hf) μ -
      M.discountedReturn (stationaryPolicy κ) μ =
      (1 - (M.discount : ℝ))⁻¹ *
        ∫ s, (∫ a, M.policyAdvantageBM κ s a ∂Kernel.deterministic f hf s)
          ∂M.stateOccupationMeasure (deterministicPolicy f hf) μ := h
  rw [heq]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  have hsm : StronglyMeasurable (fun a : A ↦ M.policyAdvantageBM κ s a) :=
    ((M.measurable_policyAdvantageBM κ).comp
      (measurable_const.prodMk measurable_id)).stronglyMeasurable
  dsimp only
  rw [Kernel.deterministic_apply, integral_dirac' _ _ hsm]

/-- **Policy-improvement consequence of PDL:** if `κ'` has nonpositive expected `κ`-advantage
`ν_S^{κ'}`-a.e., then `V^{κ'}(μ) ≤ V^κ(μ)`. -/
theorem discountedReturn_le_of_advantage_nonpos
    (κ κ' : Kernel S A) [IsMarkovKernel κ] [IsMarkovKernel κ']
    (μ : Measure S) [IsProbabilityMeasure μ]
    (hadv : ∀ᵐ s ∂M.stateOccupationMeasure (stationaryPolicy κ') μ,
      ∫ a, M.policyAdvantageBM κ s a ∂κ' s ≤ 0) :
    M.discountedReturn (stationaryPolicy κ') μ ≤
      M.discountedReturn (stationaryPolicy κ) μ := by
  have hle : (1 - (M.discount : ℝ))⁻¹ *
      ∫ s, (∫ a, M.policyAdvantageBM κ s a ∂κ' s)
        ∂M.stateOccupationMeasure (stationaryPolicy κ') μ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr M.one_sub_discount_pos.le)
      (integral_nonpos_of_ae hadv)
  rw [← M.performance_difference_stationary κ κ' μ] at hle
  linarith

/-- **Global optimality from nonnegative advantage:** if `A^κ(s, a) ≥ 0` for every state `s` and
admissible action `a ∈ Γ(s)`, then `κ` achieves minimum discounted cost against **every**
admissible full-history randomized policy `π` and every initial law `μ`. -/
theorem optimal_of_advantage_nonneg [BorelSpace A] [PolishSpace A]
    (κ : Kernel S A) [IsMarkovKernel κ]
    (hadv : ∀ s, ∀ a ∈ M.admissible s, 0 ≤ M.policyAdvantageBM κ s a)
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] (hπ : M.IsAdmissiblePolicy π) :
    M.discountedReturn (stationaryPolicy κ) μ ≤ M.discountedReturn π μ := by
  have hflow := M.occupationMeasure_isDiscountedFlow π μ hπ
  have hae : ∀ᵐ p ∂M.occupationMeasure π μ, p.2 ∈ M.admissible p.1 :=
    ae_iff.mpr hflow.admissible_ae
  have hnonneg : 0 ≤ (1 - (M.discount : ℝ))⁻¹ *
      ∫ p, M.policyAdvantageBM κ p.1 p.2 ∂M.occupationMeasure π μ := by
    refine mul_nonneg (inv_nonneg.mpr M.one_sub_discount_pos.le) (integral_nonneg_of_ae ?_)
    filter_upwards [hae] with p hp
    exact hadv p.1 p.2 hp
  rw [← M.performance_difference_history π κ μ] at hnonneg
  linarith

/-- **Quantitative policy-comparison bound from uniform expected advantage:**
if `|∫_A A^κ(s, a) ∂κ'(s)| ≤ ε` for `ν_S^{κ'}`-a.e. `s`, then
`|V^{κ'}(μ) - V^κ(μ)| ≤ ε / (1 - γ)` [puterman1994]. -/
@[main_result, cite puterman1994 "Chapter 6, policy evaluation and improvement"
  (relation := generalizes)]
theorem abs_discountedReturn_sub_le_advantage_sup
    (κ κ' : Kernel S A) [IsMarkovKernel κ] [IsMarkovKernel κ']
    (μ : Measure S) [IsProbabilityMeasure μ] {ε : ℝ}
    (hbd : ∀ᵐ s ∂M.stateOccupationMeasure (stationaryPolicy κ') μ,
      |∫ a, M.policyAdvantageBM κ s a ∂κ' s| ≤ ε) :
    |M.discountedReturn (stationaryPolicy κ') μ - M.discountedReturn (stationaryPolicy κ) μ| ≤
      ε / (1 - (M.discount : ℝ)) := by
  rw [M.performance_difference_stationary κ κ' μ, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr M.one_sub_discount_pos.le), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr M.one_sub_discount_pos.le)
  have hsm : Measurable (fun s : S ↦ ∫ a, M.policyAdvantageBM κ s a ∂κ' s) :=
    ((M.measurable_policyAdvantageBM κ).stronglyMeasurable.integral_kernel_prod_right'
      (κ := κ')).measurable
  have hε_nonneg : 0 ≤ ε := by
    by_contra hlt
    push Not at hlt
    have hempty : ∀ᵐ s ∂M.stateOccupationMeasure (stationaryPolicy κ') μ, False := by
      filter_upwards [hbd] with s hs
      linarith [abs_nonneg (∫ a, M.policyAdvantageBM κ s a ∂κ' s)]
    rw [ae_iff] at hempty
    simp at hempty
  have hint : Integrable (fun s : S ↦ ∫ a, M.policyAdvantageBM κ s a ∂κ' s)
      (M.stateOccupationMeasure (stationaryPolicy κ') μ) :=
    Integrable.of_bound hsm.aestronglyMeasurable ε
      (by filter_upwards [hbd] with s hs; simpa only [Real.norm_eq_abs] using hs)
  calc
    |∫ s, (∫ a, M.policyAdvantageBM κ s a ∂κ' s)
        ∂M.stateOccupationMeasure (stationaryPolicy κ') μ|
        = ‖∫ s, (∫ a, M.policyAdvantageBM κ s a ∂κ' s)
            ∂M.stateOccupationMeasure (stationaryPolicy κ') μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ s, ‖∫ a, M.policyAdvantageBM κ s a ∂κ' s‖
          ∂M.stateOccupationMeasure (stationaryPolicy κ') μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _s, ε ∂M.stateOccupationMeasure (stationaryPolicy κ') μ :=
      integral_mono_ae hint.norm (integrable_const _) (by
        filter_upwards [hbd] with s hs; simpa only [Real.norm_eq_abs] using hs)
    _ = ε := by simp

end OptimizationDynamics.GeneralMDP
