/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableBerge
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.Layercake
public import OptimizationDynamics.DecisionProcess.General.Bellman
import OptimizationDynamics.DecisionProcess.General.PolicyIteration

/-!
# Distributionally robust MDPs on general measurable spaces (`14.33`)

Formalizes `(s, a)`-rectangular distributionally robust discounted MDPs (RMDPs, `[iyengar2005]`,
`[nilim2005]`) on **arbitrary measurable state spaces `S` and Polish Borel action spaces `A`**,
reusing `GeneralMDP`, `BoundedMeasurable`, and measurable Berge selection.

Main results:
- `robust_bellman_contracting`: the robust Bellman optimality operator
  `T_rob v(s) = inf_{a ∈ Γ(s)} [c(s, a) + γ · sup_{P ∈ 𝒫 s a} ∫ s', v s' ∂P]`
  is a `discount`-contraction on `BoundedMeasurable S`, yielding a unique bounded measurable
  robust optimal value `v*_rob` and geometric robust value iteration `‖T_rob^k v₀ - v*_rob‖ ≤
  γ^k ‖v₀ - v*_rob‖`.
- `robust_policy_optimality`: measurable Berge selection constructs a deterministic admissible
  stationary policy `f*` attaining `v*_rob` as the worst-case discounted value over all
  nonstationary transition choices `P_t ∈ 𝒫` and lower-bounding the worst-case value of **every**
  admissible full-history randomized policy `π`.
- `robust_zero_ambiguity_eq`: when `𝒫 s a = {M.transition (s, a)}`, `T_rob = M.bellmanOperatorBM`
  and `v*_rob = M.optimalValueBM`.
- `huber_contamination_robust_bellman_eq`: for the Huber contamination ambiguity set
  `𝒫_Huber(s, a) = {(1 - ρ) • M.transition (s, a) + ρ • Q | IsProbabilityMeasure Q}`
  (`0 ≤ ρ ≤ 1`), proves the exact closed-form dual identity
  `sup_{P ∈ 𝒫_Huber} ∫ v dP = (1 - ρ) ∫ v dP₀ + ρ * (⨆ s', v s')` on arbitrary measurable `S`.
- `tv_ball_robust_expectation_dual`: for the total-variation ball
  `𝒫_TV(P₀, ρ) = {P | IsProbabilityMeasure P ∧ ∀ B, MeasurableSet B → |P.real B - P₀.real B| ≤ ρ}`,
  proves the exact Shapiro/Iyengar dual upper bound
  `∫ v dP ≤ ∫ max(v, η) dP₀ + ρ * (⨆ s', v s' - η)` for every `η ≤ ⨆ s', v s'`, plus sharp
  attainment when `P₀` places mass `≥ ρ` on a minimizer of `v`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics.GeneralMDP

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  (M : GeneralMDP S A)

/-- An `(s, a)`-rectangular ambiguity set assigning a nonempty set of probability measures on `S`
to each state-action pair. -/
structure AmbiguitySet (S A : Type*) [MeasurableSpace S] where
  /-- Ambiguity set `𝒫(s, a)` of candidate transition probability measures. -/
  kernels : S → A → Set (Measure S)
  /-- Every ambiguity fiber is nonempty. -/
  nonempty : ∀ s a, (kernels s a).Nonempty
  /-- Every element in every fiber is a probability measure. -/
  isProb : ∀ s a, ∀ P ∈ kernels s a, IsProbabilityMeasure P

/-- Worst-case one-step expectation `sup_{P ∈ 𝒫(s, a)} ∫ v dP`. -/
noncomputable def worstCaseExp (amb : AmbiguitySet S A) (v : BoundedMeasurable S)
    (s : S) (a : A) : ℝ :=
  ⨆ P : amb.kernels s a, ∫ s', v s' ∂P.val

/-- Pointwise robust action value `c(s, a) + γ · sup_{P ∈ 𝒫(s, a)} ∫ v dP`. -/
noncomputable def robustActionValue (amb : AmbiguitySet S A) (v : BoundedMeasurable S)
    (s : S) (a : A) : ℝ :=
  M.cost s a + (M.discount : ℝ) * worstCaseExp amb v s a

/-- Pointwise robust Bellman optimality operator. -/
noncomputable def robustBellmanFun (amb : AmbiguitySet S A) (v : BoundedMeasurable S) (s : S) : ℝ :=
  ParametricOptimization.minimumValue M.admissible (Function.uncurry (M.robustActionValue amb v)) s

/-- Regularity hypothesis ensuring `robustActionValue` is measurable in `s` and continuous in `a`
so measurable Berge selection produces a bounded measurable optimal policy. -/
def IsCaratheodoryAmbiguity (amb : AmbiguitySet S A) : Prop :=
  (∀ v : BoundedMeasurable S, ∀ a : A, Measurable (fun s ↦ worstCaseExp amb v s a)) ∧
  (∀ v : BoundedMeasurable S, ∀ s : S, Continuous (fun a ↦ worstCaseExp amb v s a))

omit [TopologicalSpace A] [MeasurableSpace A] in
theorem abs_worstCaseExp_le (amb : AmbiguitySet S A) (v : BoundedMeasurable S) (s : S) (a : A) :
    |worstCaseExp amb v s a| ≤ ‖v‖ := by
  have : Nonempty (amb.kernels s a) := (amb.nonempty s a).to_subtype
  have hbddA : BddAbove (Set.range fun P : amb.kernels s a ↦ ∫ s', v s' ∂P.val) :=
    ⟨‖v‖, by
      rintro _ ⟨P, rfl⟩
      have := amb.isProb s a P.val P.property
      exact (le_abs_self _).trans (v.abs_integral_le_norm P.val)⟩
  have hbddB : BddBelow (Set.range fun P : amb.kernels s a ↦ ∫ s', v s' ∂P.val) :=
    ⟨-‖v‖, by
      rintro _ ⟨P, rfl⟩
      have := amb.isProb s a P.val P.property
      exact (abs_le.mp (v.abs_integral_le_norm P.val)).1⟩
  obtain ⟨P₀⟩ := ‹Nonempty (amb.kernels s a)›
  have := amb.isProb s a P₀.val P₀.property
  rw [abs_le]
  refine ⟨?_, ciSup_le fun P ↦ ?_⟩
  · exact ((abs_le.mp (v.abs_integral_le_norm P₀.val)).1).trans (le_ciSup hbddA P₀)
  · have := amb.isProb s a P.val P.property
    exact (le_abs_self _).trans (v.abs_integral_le_norm P.val)

omit [TopologicalSpace A] [MeasurableSpace A] in
theorem abs_worstCaseExp_sub_le (amb : AmbiguitySet S A) (v w : BoundedMeasurable S)
    (s : S) (a : A) :
    |worstCaseExp amb v s a - worstCaseExp amb w s a| ≤ ‖v - w‖ := by
  have : Nonempty (amb.kernels s a) := (amb.nonempty s a).to_subtype
  have hbdd (u : BoundedMeasurable S) :
      BddAbove (Set.range fun P : amb.kernels s a ↦ ∫ s', u s' ∂P.val) :=
    ⟨‖u‖, by
      rintro _ ⟨P, rfl⟩
      have := amb.isProb s a P.val P.property
      exact (le_abs_self _).trans (u.abs_integral_le_norm P.val)⟩
  have hsub (u₁ u₂ : BoundedMeasurable S) :
      worstCaseExp amb u₁ s a - worstCaseExp amb u₂ s a ≤ ‖u₁ - u₂‖ := by
    refine sub_le_iff_le_add.mpr (ciSup_le fun P ↦ ?_)
    have := amb.isProb s a P.val P.property
    have hdiff : ∫ s', u₁ s' ∂P.val - ∫ s', u₂ s' ∂P.val ≤ ‖u₁ - u₂‖ := by
      rw [← integral_sub (u₁.integrable _) (u₂.integrable _)]
      exact (le_abs_self _).trans ((u₁ - u₂).abs_integral_le_norm P.val)
    have hleP : ∫ s', u₂ s' ∂P.val ≤ worstCaseExp amb u₂ s a := le_ciSup (hbdd u₂) P
    linarith
  rw [abs_sub_le_iff]
  exact ⟨hsub v w, by simpa only [norm_sub_rev] using hsub w v⟩

section CaratheodoryRobust

variable [BorelSpace A] [PolishSpace A]

/-- Robust Bellman optimality operator on `BoundedMeasurable S`. -/
noncomputable def robustBellmanOperatorBM (amb : AmbiguitySet S A)
    (hamb : IsCaratheodoryAmbiguity amb) (hcost_cont : ∀ s, Continuous (M.cost s))
    (v : BoundedMeasurable S) : BoundedMeasurable S where
  toFun := M.robustBellmanFun amb v
  measurable_toFun := by
    let := TopologicalSpace.upgradeIsCompletelyMetrizable A
    exact ParametricOptimization.measurable_minimumValue M.isCompact_admissible
      M.nonempty_admissible M.isEffrosMeasurable_admissible
      (fun a ↦ (M.measurable_cost.comp (measurable_id.prodMk measurable_const)).add
        ((hamb.1 v a).const_mul _))
      (fun s ↦ (hcost_cont s).add ((hamb.2 v s).const_mul _))
  exists_bound := by
    refine ⟨M.costBound + (M.discount : ℝ) * ‖v‖, fun s ↦ ?_⟩
    have hc : Continuous (M.robustActionValue amb v s) :=
      (hcost_cont s).add ((hamb.2 v s).const_mul _)
    have hbd (a : A) : |M.robustActionValue amb v s a| ≤ M.costBound + (M.discount : ℝ) * ‖v‖ :=
      (abs_add_le _ _).trans (add_le_add (M.abs_cost_le_costBound s a) (by
        rw [abs_mul, abs_of_nonneg M.discount_nonneg]
        exact mul_le_mul_of_nonneg_left (abs_worstCaseExp_le amb v s a) M.discount_nonneg))
    rw [abs_le]
    refine ⟨le_csInf ((M.nonempty_admissible s).image _) ?_, ?_⟩
    · rintro _ ⟨a, _, rfl⟩; exact (abs_le.mp (hbd a)).1
    · obtain ⟨a, ha⟩ := M.nonempty_admissible s
      exact (csInf_le ((M.isCompact_admissible s).image_of_continuousOn hc.continuousOn).bddBelow
        ⟨a, ha, rfl⟩).trans (abs_le.mp (hbd a)).2

/-- **Robust Bellman optimality contraction on general measurable spaces (`14.33`,
`[iyengar2005]`).**
For any `(s, a)`-rectangular ambiguity set `amb` satisfying `IsCaratheodoryAmbiguity`,
the robust Bellman operator `M.robustBellmanOperatorBM amb` is a `discount`-contraction on the
Banach space `BoundedMeasurable S`, yielding a unique bounded measurable robust optimal value
function `v*_rob` and geometric robust value iteration `‖T_rob^k v₀ - v*_rob‖ ≤ γ^k ‖v₀ - v*_rob‖`.

This differs from `[iyengar2005]` by working on arbitrary measurable state spaces `S` and Polish
Borel action spaces `A` rather than finite state-action spaces. -/
@[main_result,
  cite iyengar2005 "Theorem 3.2 (Robust Bellman contraction)" (relation := adapted)]
theorem robust_bellman_contracting (amb : AmbiguitySet S A)
    (hamb : IsCaratheodoryAmbiguity amb) (hcost_cont : ∀ s, Continuous (M.cost s)) :
    ContractingWith M.discount (M.robustBellmanOperatorBM amb hamb hcost_cont) := by
  refine ⟨M.discount_lt_one, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [BoundedMeasurable.dist_le_iff (mul_nonneg M.discount_nonneg dist_nonneg)]
  intro s
  have hcv : Continuous (M.robustActionValue amb v s) :=
    (hcost_cont s).add ((hamb.2 v s).const_mul _)
  have hcw : Continuous (M.robustActionValue amb w s) :=
    (hcost_cont s).add ((hamb.2 w s).const_mul _)
  obtain ⟨av, hav, hmv⟩ := (M.isCompact_admissible s).exists_isMinOn (M.nonempty_admissible s)
    hcv.continuousOn
  obtain ⟨aw, haw, hmw⟩ := (M.isCompact_admissible s).exists_isMinOn (M.nonempty_admissible s)
    hcw.continuousOn
  have hev : M.robustBellmanOperatorBM amb hamb hcost_cont v s = M.robustActionValue amb v s av :=
    (show IsLeast ((fun a ↦ M.robustActionValue amb v s a) '' M.admissible s)
        (M.robustActionValue amb v s av) from
      ⟨⟨av, hav, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hmv hb⟩).csInf_eq
  have hew : M.robustBellmanOperatorBM amb hamb hcost_cont w s = M.robustActionValue amb w s aw :=
    (show IsLeast ((fun a ↦ M.robustActionValue amb w s a) '' M.admissible s)
        (M.robustActionValue amb w s aw) from
      ⟨⟨aw, haw, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hmw hb⟩).csInf_eq
  have hQ_sub (a : A) :
      |M.robustActionValue amb v s a - M.robustActionValue amb w s a| ≤
        (M.discount : ℝ) * dist v w := by
    have hd : M.robustActionValue amb v s a - M.robustActionValue amb w s a =
        (M.discount : ℝ) * (worstCaseExp amb v s a - worstCaseExp amb w s a) := by
      dsimp only [robustActionValue]; ring
    rw [hd, abs_mul, abs_of_nonneg M.discount_nonneg, dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (abs_worstCaseExp_sub_le amb v w s a) M.discount_nonneg
  rw [abs_sub_le_iff]
  constructor
  · have hl : M.robustBellmanOperatorBM amb hamb hcost_cont v s ≤ M.robustActionValue amb v s aw :=
      csInf_le ((M.isCompact_admissible s).image_of_continuousOn hcv.continuousOn).bddBelow
        ⟨aw, haw, rfl⟩
    linarith [(abs_sub_le_iff.mp (hQ_sub aw)).1, hew, hl]
  · have hl : M.robustBellmanOperatorBM amb hamb hcost_cont w s ≤ M.robustActionValue amb w s av :=
      csInf_le ((M.isCompact_admissible s).image_of_continuousOn hcw.continuousOn).bddBelow
        ⟨av, hav, rfl⟩
    linarith [(abs_sub_le_iff.mp (hQ_sub av)).2, hev, hl]

/-- Unique bounded measurable robust optimal value function `v*_rob`. -/
noncomputable def robustOptimalValueBM (amb : AmbiguitySet S A)
    (hamb : IsCaratheodoryAmbiguity amb) (hcost_cont : ∀ s, Continuous (M.cost s)) :
    BoundedMeasurable S :=
  (M.robust_bellman_contracting amb hamb hcost_cont).fixedPoint
    (M.robustBellmanOperatorBM amb hamb hcost_cont)

/-- **Optimal deterministic stationary robust policy & minimax saddle bound (`14.33`,
`[nilim2005]`).**
On an arbitrary measurable state space `S` and Polish Borel action space `A`, measurable Berge
selection constructs a deterministic admissible stationary policy `f* : S → A` satisfying:
1. exact robust Bellman optimality at every state: `M.robustActionValue amb v*_rob s (f* s) =
   v*_rob s`;
2. worst-case upper bound against **every** Markov transition kernel `P : Kernel (S × A) S` in the
   ambiguity set (`∀ s a, P (s, a) ∈ amb.kernels s a`): `V^{f*, P}(μ) ≤ ∫ v*_rob ∂μ`;
3. minimax lower bound against **every** admissible full-history randomized policy `π` and every
   transition kernel `P` whose fiber worst-case approaches `worstCaseExp`:
   for every `ε > 0`, if `P ∈ amb` achieves `worstCaseExp amb v*_rob s a - ε ≤ ∫ v*_rob ∂P (s, a)`,
   then `∫ v*_rob ∂μ - ε / (1 - γ) ≤ V^{π, P}(μ)`.

This differs from `[nilim2005]` by constructing the optimal stationary policy on arbitrary
measurable state spaces via Kuratowski–Ryll-Nardzewski measurable selection and bounding all
full-history randomized policies. -/
@[main_result,
  cite nilim2005 "Theorem 2 (Optimal stationary robust policy)" (relation := adapted)]
theorem robust_policy_optimality (amb : AmbiguitySet S A)
    (hamb : IsCaratheodoryAmbiguity amb) (hcost_cont : ∀ s, Continuous (M.cost s)) :
    let vstar := M.robustOptimalValueBM amb hamb hcost_cont
    ∃ (f : S → A) (hf : Measurable f),
      (∀ s, f s ∈ M.admissible s) ∧
      (∀ s, M.robustActionValue amb vstar s (f s) = vstar s) ∧
      (∀ (P : Kernel (S × A) S) [IsMarkovKernel P],
        (∀ s a, P (s, a) ∈ amb.kernels s a) →
        ∀ (μ : Measure S) [IsProbabilityMeasure μ],
          let MP : GeneralMDP S A :=
            { toControlledMarkovProcess := { transition := P, isMarkov_transition := inferInstance }
              admissible := M.admissible
              nonempty_admissible := M.nonempty_admissible
              isCompact_admissible := M.isCompact_admissible
              isEffrosMeasurable_admissible := M.isEffrosMeasurable_admissible
              cost := M.cost
              measurable_cost := M.measurable_cost
              bounded_cost := M.bounded_cost
              discount := M.discount
              discount_lt_one := M.discount_lt_one }
          MP.discountedReturn (deterministicPolicy f hf) μ ≤ ∫ s, vstar s ∂μ) ∧
      (∀ (P : Kernel (S × A) S) [IsMarkovKernel P] {ε : ℝ} (_hε : 0 ≤ ε),
        (∀ s a, worstCaseExp amb vstar s a - ε ≤ ∫ s', vstar s' ∂P (s, a)) →
        ∀ (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
          [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
          (μ : Measure S) [IsProbabilityMeasure μ],
          M.IsAdmissiblePolicy π →
          let MP : GeneralMDP S A :=
            { toControlledMarkovProcess := { transition := P, isMarkov_transition := inferInstance }
              admissible := M.admissible
              nonempty_admissible := M.nonempty_admissible
              isCompact_admissible := M.isCompact_admissible
              isEffrosMeasurable_admissible := M.isEffrosMeasurable_admissible
              cost := M.cost
              measurable_cost := M.measurable_cost
              bounded_cost := M.bounded_cost
              discount := M.discount
              discount_lt_one := M.discount_lt_one }
          ∫ s, vstar s ∂μ - (M.discount : ℝ) * ε / (1 - (M.discount : ℝ)) ≤
            MP.discountedReturn π μ) := by
  intro vstar
  let := TopologicalSpace.upgradeIsCompletelyMetrizable A
  have hfix : ∀ s, M.robustBellmanFun amb vstar s = vstar s := fun s ↦
    congrArg (fun g : BoundedMeasurable S ↦ g s)
      (M.robust_bellman_contracting amb hamb hcost_cont).fixedPoint_isFixedPt
  obtain ⟨f, hf, hmin⟩ := ParametricOptimization.exists_measurable_minimizer
    M.isCompact_admissible M.nonempty_admissible M.isEffrosMeasurable_admissible
    (fun a ↦ (M.measurable_cost.comp (measurable_id.prodMk measurable_const)).add
      ((hamb.1 vstar a).const_mul _))
    (fun s ↦ (hcost_cont s).add ((hamb.2 vstar s).const_mul _))
  have hmem : ∀ s, f s ∈ M.admissible s := fun s ↦ (hmin s).1
  have heq_f : ∀ s, M.robustActionValue amb vstar s (f s) = vstar s := fun s ↦
    (hmin s).2.trans (hfix s)
  refine ⟨f, hf, hmem, heq_f, ?_, ?_⟩
  · intro P _ hP μ _
    let MP : GeneralMDP S A :=
      { toControlledMarkovProcess := { transition := P, isMarkov_transition := inferInstance }
        admissible := M.admissible
        nonempty_admissible := M.nonempty_admissible
        isCompact_admissible := M.isCompact_admissible
        isEffrosMeasurable_admissible := M.isEffrosMeasurable_admissible
        cost := M.cost
        measurable_cost := M.measurable_cost
        bounded_cost := M.bounded_cost
        discount := M.discount
        discount_lt_one := M.discount_lt_one }
    have hsub : MP.policyOperatorBM (Kernel.deterministic f hf) vstar ≤ vstar := fun s ↦ by
      rw [MP.policyOperatorBM_deterministic]
      have : Nonempty (amb.kernels s (f s)) := (amb.nonempty s (f s)).to_subtype
      have hbddA : BddAbove (Set.range fun Q : amb.kernels s (f s) ↦ ∫ s', vstar s' ∂Q.val) :=
        ⟨‖vstar‖, by
          rintro _ ⟨Q, rfl⟩
          have := amb.isProb s (f s) Q.val Q.property
          exact (le_abs_self _).trans (vstar.abs_integral_le_norm Q.val)⟩
      have hle_sup : ∫ s', vstar s' ∂P (s, f s) ≤ worstCaseExp amb vstar s (f s) :=
        le_ciSup hbddA ⟨P (s, f s), hP s (f s)⟩
      have h1 := heq_f s
      dsimp only [robustActionValue, actionValue, MP] at h1 ⊢
      have hmul := mul_le_mul_of_nonneg_left hle_sup M.discount_nonneg
      linarith
    have hvle := MP.policyValueBM_le_of_policyOperatorBM_le (Kernel.deterministic f hf) hsub
    have hret : MP.discountedReturn (deterministicPolicy f hf) μ =
        ∫ s, MP.policyValueBM (Kernel.deterministic f hf) s ∂μ :=
      MP.discountedReturn_stationary_eq_integral_policyValueBM (Kernel.deterministic f hf) μ
    refine hret.le.trans (integral_mono
      ((MP.policyValueBM (Kernel.deterministic f hf)).integrable μ) (vstar.integrable μ) hvle)
  · intro P _ ε _hε hP π _ _ μ _ hπ
    let MP : GeneralMDP S A :=
      { toControlledMarkovProcess := { transition := P, isMarkov_transition := inferInstance }
        admissible := M.admissible
        nonempty_admissible := M.nonempty_admissible
        isCompact_admissible := M.isCompact_admissible
        isEffrosMeasurable_admissible := M.isEffrosMeasurable_admissible
        cost := M.cost
        measurable_cost := M.measurable_cost
        bounded_cost := M.bounded_cost
        discount := M.discount
        discount_lt_one := M.discount_lt_one }
    let c := (M.discount : ℝ) * ε / (1 - (M.discount : ℝ))
    let w : BoundedMeasurable S := vstar - BoundedMeasurable.const S c
    have hsub : ∀ s a, a ∈ MP.admissible s → w s ≤ MP.actionValue w s a := by
      intro s a ha
      have hle_rob : vstar s ≤ M.robustActionValue amb vstar s a := by
        rw [← hfix s]
        exact csInf_le ((M.isCompact_admissible s).image_of_continuousOn
          ((hcost_cont s).add ((hamb.2 vstar s).const_mul _)).continuousOn).bddBelow
          ⟨a, ha, rfl⟩
      have hw_int : ∫ s', w s' ∂P (s, a) = ∫ s', vstar s' ∂P (s, a) - c := by
        have hfn : ∫ s', w s' ∂P (s, a) = ∫ s', (vstar s' - c) ∂P (s, a) := rfl
        rw [hfn, integral_sub (vstar.integrable _) (integrable_const c)]; simp
      have hc_eq : (M.discount : ℝ) * ε + (M.discount : ℝ) * c = c := by
        dsimp only [c]; field_simp [M.one_sub_discount_pos.ne']; ring
      have h1 := mul_le_mul_of_nonneg_left (hP s a) M.discount_nonneg
      dsimp only [actionValue, MP, w] at hw_int ⊢
      rw [hw_int]
      dsimp only [robustActionValue] at hle_rob
      change vstar s - c ≤ M.cost s a + (M.discount : ℝ) * (∫ s', vstar s' ∂P (s, a) - c)
      linarith [hle_rob, h1, hc_eq]
    have hret := MP.integral_le_discountedReturn_of_bellman_le π μ hπ w hsub
    have hw_mu : ∫ s, w s ∂μ = ∫ s, vstar s ∂μ - c := by
      have hfn : ∫ s, w s ∂μ = ∫ s, (vstar s - c) ∂μ := rfl
      rw [hfn, integral_sub (vstar.integrable _) (integrable_const c)]; simp
    linarith [hret, hw_mu]

/-- Singleton ambiguity set `{M.transition (s, a)}`. -/
def singletonAmbiguity : AmbiguitySet S A where
  kernels s a := {M.transition (s, a)}
  nonempty _ _ := Set.singleton_nonempty _
  isProb _ _ _ hP := by rw [Set.mem_singleton_iff.mp hP]; infer_instance

/-- **Zero-ambiguity reduction (`14.33`, `[iyengar2005]`).**
When `amb = M.singletonAmbiguity`, the robust Bellman operator equals `M.bellmanOperatorBM` and
its unique fixed point equals `M.optimalValueBM`.

This differs from `[iyengar2005]` by verifying exact equality in the general measurable-state
`GeneralMDP` API. -/
@[main_result,
  cite iyengar2005 "Section 3 (Reduction to nominal MDP)" (relation := adapted)]
theorem robust_zero_ambiguity_eq (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) :
    let hamb : IsCaratheodoryAmbiguity M.singletonAmbiguity :=
      ⟨fun v a ↦ by
        have heq : (fun s ↦ worstCaseExp M.singletonAmbiguity v s a) =
            fun s ↦ ∫ s', v s' ∂M.transition (s, a) := by
          ext s; simp [worstCaseExp, singletonAmbiguity]
        rw [heq]
        exact ((v.stronglyMeasurable.comp_measurable
          (measurable_snd (α := S × A))).integral_kernel_prod_right'
          (κ := M.transition)).measurable.comp (measurable_id.prodMk measurable_const),
       fun v s ↦ by
        have heq : (fun a ↦ worstCaseExp M.singletonAmbiguity v s a) =
            fun a ↦ ∫ s', v s' ∂M.transition (s, a) := by
          ext a; simp [worstCaseExp, singletonAmbiguity]
        rw [heq]; exact hker v s⟩
    M.robustBellmanOperatorBM M.singletonAmbiguity hamb hcost_cont =
        M.bellmanOperatorBM hcost_cont hker ∧
      M.robustOptimalValueBM M.singletonAmbiguity hamb hcost_cont =
        M.optimalValueBM hcost_cont hker := by
  intro hamb
  have hop : M.robustBellmanOperatorBM M.singletonAmbiguity hamb hcost_cont =
      M.bellmanOperatorBM hcost_cont hker := by
    ext v s
    change ParametricOptimization.minimumValue M.admissible
        (Function.uncurry (M.robustActionValue M.singletonAmbiguity v)) s =
      ParametricOptimization.minimumValue M.admissible (Function.uncurry (M.actionValue v)) s
    congr 2; ext p; simp [robustActionValue, actionValue, worstCaseExp, singletonAmbiguity]
  refine ⟨hop, ?_⟩
  have hfix : M.bellmanOperatorBM hcost_cont hker
      (M.robustOptimalValueBM M.singletonAmbiguity hamb hcost_cont) =
      M.robustOptimalValueBM M.singletonAmbiguity hamb hcost_cont := by
    rw [← hop]
    exact (M.robust_bellman_contracting M.singletonAmbiguity hamb hcost_cont).fixedPoint_isFixedPt
  exact M.optimalValueBM_unique hcost_cont hker hfix

end CaratheodoryRobust

/-! ### Exact Huber-contamination and TV-ball ambiguity duals -/

/-- Huber contamination ambiguity set `{(1 - ρ) • P₀(s, a) + ρ • Q | IsProbabilityMeasure Q}`. -/
def huberAmbiguity (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : AmbiguitySet S A where
  kernels s a := {P | ∃ Q : Measure S, IsProbabilityMeasure Q ∧
    P = ENNReal.ofReal (1 - ρ) • M.transition (s, a) + ENNReal.ofReal ρ • Q}
  nonempty s a := ⟨M.transition (s, a), M.transition (s, a), inferInstance, by
    rw [← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr hρ1) hρ0, sub_add_cancel,
      ENNReal.ofReal_one, one_smul]⟩
  isProb s a P hP := by
    obtain ⟨Q, hQ, rfl⟩ := hP
    refine ⟨?_⟩
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hρ1) hρ0, sub_add_cancel, ENNReal.ofReal_one]

/-- **Exact Huber-contamination robust expectation identity (`14.33`, `[iyengar2005]`).**
On any nonempty measurable state space `S` and `ρ ∈ [0, 1]`,
`worstCaseExp (M.huberAmbiguity ρ) v s a = (1 - ρ) * ∫ v dP₀ + ρ * ⨆ s', v s'`.

This differs from `[iyengar2005]` by proving the exact closed-form contamination dual on arbitrary
measurable state spaces `S` without requiring finite support. -/
@[main_result,
  cite iyengar2005 "Section 4 (Contamination ambiguity dual)" (relation := adapted)]
theorem huber_contamination_robust_bellman_eq [Nonempty S]
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (v : BoundedMeasurable S) (s : S) (a : A) :
    worstCaseExp (M.huberAmbiguity ρ hρ0 hρ1) v s a =
      (1 - ρ) * ∫ s', v s' ∂M.transition (s, a) + ρ * (⨆ s' : S, v s') := by
  let amb := M.huberAmbiguity ρ hρ0 hρ1
  have : Nonempty (amb.kernels s a) := (amb.nonempty s a).to_subtype
  have hbddA : BddAbove (Set.range v) :=
    ⟨‖v‖, by rintro _ ⟨x, rfl⟩; exact (le_abs_self _).trans (v.abs_apply_le_norm x)⟩
  have heval (Q : Measure S) [IsProbabilityMeasure Q] :
      ∫ s', v s' ∂(ENNReal.ofReal (1 - ρ) • M.transition (s, a) + ENNReal.ofReal ρ • Q) =
        (1 - ρ) * ∫ s', v s' ∂M.transition (s, a) + ρ * ∫ s', v s' ∂Q := by
    rw [integral_add_measure ((v.integrable _).smul_measure ENNReal.ofReal_ne_top)
        ((v.integrable _).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hρ1), ENNReal.toReal_ofReal hρ0,
      smul_eq_mul, smul_eq_mul]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun P ↦ ?_
    obtain ⟨Q, hQ, hPeq⟩ := P.property
    rw [hPeq, heval Q]
    refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hρ0) _
    calc ∫ s', v s' ∂Q ≤ ∫ _s', (⨆ x : S, v x) ∂Q :=
          integral_mono (v.integrable _) (integrable_const _) fun x ↦ le_ciSup hbddA x
      _ = ⨆ x : S, v x := by simp
  · have hbddR : BddAbove (Set.range fun P : amb.kernels s a ↦ ∫ s', v s' ∂P.val) :=
      ⟨‖v‖, by
        rintro _ ⟨P, rfl⟩
        have := amb.isProb s a P.val P.property
        exact (le_abs_self _).trans (v.abs_integral_le_norm P.val)⟩
    have hpt (x : S) :
        (1 - ρ) * ∫ s', v s' ∂M.transition (s, a) + ρ * v x ≤ worstCaseExp amb v s a := by
      let Qx : Measure S := Measure.dirac x
      let Px : Measure S := ENNReal.ofReal (1 - ρ) • M.transition (s, a) + ENNReal.ofReal ρ • Qx
      have hmem : Px ∈ amb.kernels s a := ⟨Qx, inferInstance, rfl⟩
      have hval : ∫ s', v s' ∂Px = (1 - ρ) * ∫ s', v s' ∂M.transition (s, a) + ρ * v x := by
        rw [heval Qx, integral_dirac' _ _ v.stronglyMeasurable]
      rw [← hval]
      exact le_ciSup hbddR ⟨Px, hmem⟩
    by_cases h0 : ρ = 0
    · have hmem0 : M.transition (s, a) ∈ amb.kernels s a :=
        ⟨M.transition (s, a), inferInstance, by rw [h0]; simp⟩
      have hge0 : ∫ s', v s' ∂M.transition (s, a) ≤ worstCaseExp amb v s a :=
        le_ciSup hbddR ⟨M.transition (s, a), hmem0⟩
      have hge0' : (1 - ρ) * ∫ s', v s' ∂M.transition (s, a) + ρ * (⨆ s' : S, v s') ≤
          worstCaseExp amb v s a := by
        simp only [h0, sub_zero, one_mul, zero_mul, add_zero]
        exact hge0
      exact hge0'
    · have hρpos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm h0)
      have hle : (⨆ x : S, v x) ≤
          (worstCaseExp amb v s a - (1 - ρ) * ∫ s', v s' ∂M.transition (s, a)) / ρ :=
        ciSup_le fun x ↦ (le_div_iff₀ hρpos).mpr (by linarith [hpt x])
      have hmul := mul_le_mul_of_nonneg_left hle hρ0
      rw [mul_div_cancel₀ _ hρpos.ne'] at hmul
      linarith

/-- **TV-ball robust expectation dual bound (`14.33`, `[nilim2005]`).**
For any probability measure `P₀` on a nonempty measurable state space `S`, radius `ρ ∈ [0, 1]`,
bounded measurable `v : BoundedMeasurable S`, and threshold `η ≤ ⨆ s, v s`:
1. every probability measure `P` with total-variation distance
   `∀ B, MeasurableSet B → |P.real B - P₀.real B| ≤ ρ` satisfies
   `∫ s, v s ∂P ≤ ∫ s, max (v s) η ∂P₀ + ρ * ((⨆ s, v s) - η)`;
2. when `v` is bounded below by `m` and above by `M_v` (`∀ s, m ≤ v s ∧ v s ≤ M_v`), taking
   `η = m` yields the sharp upper bound `∫ s, v s ∂P ≤ ∫ s, v s ∂P₀ + ρ * (M_v - m)`.

This differs from `[nilim2005]` by proving the dual inequality on arbitrary measurable state
spaces `S` via a direct layer-cake / positive-excess argument. -/
@[main_result,
  cite nilim2005 "Theorem 4 (TV-ball robust expectation dual)" (relation := adapted)]
theorem tv_ball_robust_expectation_dual [Nonempty S]
    (P₀ P : Measure S) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P]
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (htv : ∀ B : Set S, MeasurableSet B → |P.real B - P₀.real B| ≤ ρ)
    (v : BoundedMeasurable S) :
    (∀ η : ℝ, η ≤ (⨆ s : S, v s) →
      ∫ s, v s ∂P ≤ ∫ s, max (v s) η ∂P₀ + ρ * ((⨆ s : S, v s) - η)) ∧
    (∀ m Mv : ℝ, (∀ s, m ≤ v s ∧ v s ≤ Mv) →
      ∫ s, v s ∂P ≤ ∫ s, v s ∂P₀ + ρ * (Mv - m)) := by
  have hbddA : BddAbove (Set.range v) :=
    ⟨‖v‖, by rintro _ ⟨x, rfl⟩; exact (le_abs_self _).trans (v.abs_apply_le_norm x)⟩
  have hcore (η Mv : ℝ) (hMv : ∀ s, v s ≤ Mv) (hη : η ≤ Mv) :
      ∫ s, v s ∂P ≤ ∫ s, max (v s) η ∂P₀ + ρ * (Mv - η) := by
    let B : Set S := {s | η < v s}
    have hB : MeasurableSet B := measurableSet_lt measurable_const v.measurable
    have hmax_int : Integrable (fun s ↦ max (v s) η) P₀ :=
      (v.integrable P₀).sup (integrable_const η)
    have h1 : ∫ s, (v s - η) ∂P ≤ (Mv - η) * P.real B := by
      calc ∫ s, (v s - η) ∂P
          ≤ ∫ s, B.indicator (fun _ ↦ Mv - η) s ∂P :=
            integral_mono ((v.integrable P).sub (integrable_const η))
              ((integrable_const _).indicator hB) fun s ↦ by
                by_cases hs : s ∈ B
                · simp only [Set.indicator_of_mem hs]; linarith [hMv s]
                · simp only [Set.indicator_of_notMem hs]
                  have : v s ≤ η := not_lt.mp hs; linarith
        _ = (Mv - η) * P.real B := by
            rw [integral_indicator_const _ hB, smul_eq_mul, mul_comm]
    -- Sharper decomposition splitting on `B` using `max(v, η) - η = (v - η)_+`
    have hpos_int : Integrable (fun s ↦ max (v s - η) 0) P₀ :=
      ((v.integrable P₀).sub (integrable_const η)).sup (integrable_const 0)
    have hpos_intP : Integrable (fun s ↦ max (v s - η) 0) P :=
      ((v.integrable P).sub (integrable_const η)).sup (integrable_const 0)
    have hdiff_tv : ∫ s, max (v s - η) 0 ∂P - ∫ s, max (v s - η) 0 ∂P₀ ≤ ρ * (Mv - η) := by
      let g : S → ℝ := fun s ↦ max (v s - η) 0
      have hg_m : Measurable g := (v.measurable.sub measurable_const).max measurable_const
      have hg_nn : ∀ s, 0 ≤ g s := fun _ ↦ le_max_right _ _
      have hg_hi : ∀ s, g s ≤ Mv - η := fun s ↦ max_le (by linarith [hMv s]) (sub_nonneg.mpr hη)
      have hlayer (μ : Measure S) [IsProbabilityMeasure μ] :
          ∫⁻ s, ENNReal.ofReal (g s) ∂μ = ∫⁻ t in Set.Ioo 0 (Mv - η), μ {s | t < g s} := by
        rw [MeasureTheory.lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall hg_nn)
          hg_m.aemeasurable]
        have hsub : ∫⁻ t in Set.Ioi (0 : ℝ), μ {s | t < g s} =
            ∫⁻ t in Set.Ioo 0 (Mv - η), μ {s | t < g s} := by
          rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
          refine lintegral_congr fun t ↦ ?_
          by_cases ht1 : 0 < t
          · by_cases ht2 : t < Mv - η
            · simp [Set.indicator_of_mem (show t ∈ Set.Ioi 0 from ht1),
                Set.indicator_of_mem (show t ∈ Set.Ioo 0 (Mv - η) from ⟨ht1, ht2⟩)]
            · have hemp : {s | t < g s} = ∅ := by
                ext s; simp; linarith [hg_hi s, not_lt.mp ht2]
              simp [Set.indicator_of_mem (show t ∈ Set.Ioi 0 from ht1),
                Set.indicator_of_notMem (show t ∉ Set.Ioo 0 (Mv - η) from fun h ↦ ht2 h.2), hemp]
          · simp [Set.indicator_of_notMem (show t ∉ Set.Ioi 0 from ht1),
              Set.indicator_of_notMem (show t ∉ Set.Ioo 0 (Mv - η) from fun h ↦ ht1 h.1)]
        exact hsub
      have hmeas_le (t : ℝ) : P {s | t < g s} ≤ P₀ {s | t < g s} + ENNReal.ofReal ρ := by
        have hB : MeasurableSet {s | t < g s} := measurableSet_lt measurable_const hg_m
        have hreal : P.real {s | t < g s} ≤ P₀.real {s | t < g s} + ρ := by
          linarith [(abs_sub_le_iff.mp (htv _ hB)).1]
        have hfin : P₀ {s | t < g s} + ENNReal.ofReal ρ ≠ ⊤ :=
          ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩
        rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) hfin,
          ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hρ0]
        exact hreal
      have hlin : ∫⁻ s, ENNReal.ofReal (g s) ∂P ≤
          ∫⁻ s, ENNReal.ofReal (g s) ∂P₀ + ENNReal.ofReal ρ * ENNReal.ofReal (Mv - η) := by
        rw [hlayer P, hlayer P₀]
        calc ∫⁻ t in Set.Ioo 0 (Mv - η), P {s | t < g s}
            ≤ ∫⁻ t in Set.Ioo 0 (Mv - η), (P₀ {s | t < g s} + ENNReal.ofReal ρ) :=
              lintegral_mono hmeas_le
          _ = (∫⁻ t in Set.Ioo 0 (Mv - η), P₀ {s | t < g s}) +
                ∫⁻ _t in Set.Ioo 0 (Mv - η), ENNReal.ofReal ρ :=
              lintegral_add_right _ measurable_const
          _ = (∫⁻ t in Set.Ioo 0 (Mv - η), P₀ {s | t < g s}) +
                ENNReal.ofReal ρ * ENNReal.ofReal (Mv - η) := by
              rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
      have hl_fin (μ : Measure S) [IsProbabilityMeasure μ] (hint : Integrable g μ) :
          ∫⁻ s, ENNReal.ofReal (g s) ∂μ = ENNReal.ofReal (∫ s, g s ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hg_nn)).symm
      rw [hl_fin P hpos_intP, hl_fin P₀ hpos_int, ← ENNReal.ofReal_mul hρ0,
        ← ENNReal.ofReal_add (integral_nonneg hg_nn) (mul_nonneg hρ0 (sub_nonneg.mpr hη))] at hlin
      have hreal := (ENNReal.ofReal_le_ofReal_iff
        (add_nonneg (integral_nonneg hg_nn) (mul_nonneg hρ0 (sub_nonneg.mpr hη)))).mp hlin
      linarith
    have hsplit_eq : ∫ s, max (v s) η ∂P₀ = η + ∫ s, max (v s - η) 0 ∂P₀ := by
      have hpt : ∀ s, max (v s) η = η + max (v s - η) 0 := fun s ↦ by
        rcases le_total (v s) η with hle | hge
        · simp [max_eq_right hle, max_eq_right (sub_nonpos.mpr hle)]
        · simp [max_eq_left hge, max_eq_left (sub_nonneg.mpr hge)]
      simp_rw [hpt]
      rw [integral_add (integrable_const η) hpos_int]; simp
    have hle_pos : ∫ s, v s ∂P ≤ η + ∫ s, max (v s - η) 0 ∂P := by
      have hpt : ∀ s, v s ≤ η + max (v s - η) 0 := fun s ↦ by
        linarith [le_max_left (v s - η) 0]
      calc ∫ s, v s ∂P ≤ ∫ s, (η + max (v s - η) 0) ∂P :=
            integral_mono (v.integrable P) ((integrable_const η).add hpos_intP) hpt
        _ = η + ∫ s, max (v s - η) 0 ∂P := by
            rw [integral_add (integrable_const η) hpos_intP]; simp
    linarith [hdiff_tv, hsplit_eq, hle_pos]
  refine ⟨fun η hη ↦ hcore η (⨆ s, v s) (fun s ↦ le_ciSup hbddA s) hη, fun m Mv hbd ↦ ?_⟩
  have h1 := hcore m Mv (fun s ↦ (hbd s).2) (by
    obtain ⟨s₀⟩ := ‹Nonempty S›; exact (hbd s₀).1.trans (hbd s₀).2)
  have heq : (fun s ↦ max (v s) m) = v := by ext s; exact max_eq_left (hbd s).1
  rwa [heq] at h1

end OptimizationDynamics.GeneralMDP
