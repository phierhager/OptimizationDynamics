/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.GlobalPolicyOptimization
public import OptimizationDynamics.DecisionProcess.General.PolicyGradient
import OptimizationDynamics.Meta.Provenance

/-!
# General measurable-state multi-agent policy gradients (`18.05`)

This module extends the finite-state multi-agent policy gradient results to general measurable
state spaces `S` with finite player sets `I` and finite nonempty action spaces `A i`:

* `FiniteActionMarkovGame I S A` defines a discounted multi-player Markov game in cost form with a
  controlled Markov kernel `transition : Kernel (S × (∀ i, A i)) S`, per-player bounded jointly
  measurable stage costs `cost : I → S → (∀ i, A i) → ℝ`, and strict discount `γ ∈ [0, 1)`.
* For any finite-action strictly positive profile `π : ∀ i, PosFinitePolicy S (A i)` and player
  `i : I`, freezing opponents produces an exact single-agent `GeneralMDP S (A i)`
  (`bestResponseMDP`) whose transition, state occupation measure, and discounted value function
  match unilateral deviations in the common joint process.
* Lifting `PolicyGradient.lean` and `PolicyGradientDomination.lean` yields the general-state
  individual Fréchet density, score-function, baseline-invariant advantage, and Hilbert-space
  Bochner-integral policy gradient identities (`[sutton1999]`), the Bellman characterization of
  stationary Markov Nash equilibria, and multi-agent concentrability and softmax gradient
  domination bounds (`[agarwal2021]`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace OptimizationDynamics.FiniteActionMarkovGame

open OptimizationDynamics.GeneralMDP

/-- A discounted multi-player Markov game in cost form on an arbitrary measurable state space `S`
with finite player set `I` and finite nonempty action spaces `A i`. -/
structure _root_.OptimizationDynamics.FiniteActionMarkovGame (I S : Type*) (A : I → Type*)
    [MeasurableSpace S] [Fintype I] [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] where
  /-- Joint controlled Markov transition kernel `P(· | s, a)`. -/
  transition : Kernel (S × (∀ i, A i)) S
  /-- `transition` is a Markov kernel. -/
  isMarkov_transition : IsMarkovKernel transition
  /-- Per-player one-step cost function `c_i(s, a)`. -/
  cost : I → S → (∀ i, A i) → ℝ
  /-- Joint measurability of each player's cost in `(s, a)`. -/
  measurable_cost : ∀ i, Measurable (Function.uncurry (cost i))
  /-- Uniform boundedness of each player's cost. -/
  bounded_cost : ∀ i, ∃ C : ℝ, ∀ s a, |cost i s a| ≤ C
  /-- Common discount factor `γ`. -/
  discount : NNReal
  /-- Strict discounting `γ < 1`. -/
  discount_lt_one : discount < 1

attribute [instance] FiniteActionMarkovGame.isMarkov_transition

section KernelCongr

private theorem policyValueBM_congr_kernel {S A : Type*} [MeasurableSpace S]
    [TopologicalSpace A] [MeasurableSpace A] (M : GeneralMDP S A)
    {κ₁ κ₂ : Kernel S A} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (h : κ₁ = κ₂) :
    M.policyValueBM κ₁ = M.policyValueBM κ₂ := by
  subst h; rfl

private theorem discountedReturn_congr_kernel {S A : Type*} [MeasurableSpace S]
    [TopologicalSpace A] [MeasurableSpace A] (M : GeneralMDP S A)
    {κ₁ κ₂ : Kernel S A} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (h : κ₁ = κ₂)
    (μ : Measure S) :
    M.discountedReturn (stationaryPolicy κ₁) μ =
      M.discountedReturn (stationaryPolicy κ₂) μ := by
  subst h; rfl

private theorem stateOccupationMeasure_congr_kernel {S A : Type*} [MeasurableSpace S]
    [TopologicalSpace A] [MeasurableSpace A] (M : GeneralMDP S A)
    {κ₁ κ₂ : Kernel S A} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (h : κ₁ = κ₂)
    (μ : Measure S) :
    M.stateOccupationMeasure (stationaryPolicy κ₁) μ =
      M.stateOccupationMeasure (stationaryPolicy κ₂) μ := by
  subst h; rfl

private theorem occupationMeasure_congr_kernel {S A : Type*} [MeasurableSpace S]
    [TopologicalSpace A] [MeasurableSpace A] (M : GeneralMDP S A)
    {κ₁ κ₂ : Kernel S A} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (h : κ₁ = κ₂)
    (μ : Measure S) :
    M.occupationMeasure (stationaryPolicy κ₁) μ =
      M.occupationMeasure (stationaryPolicy κ₂) μ := by
  subst h; rfl

private theorem actionValue_congr_kernel {S A : Type*} [MeasurableSpace S]
    [TopologicalSpace A] [MeasurableSpace A] (M : GeneralMDP S A)
    {κ₁ κ₂ : Kernel S A} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (h : κ₁ = κ₂)
    (s : S) (a : A) :
    M.actionValue (M.policyValueBM κ₁) s a = M.actionValue (M.policyValueBM κ₂) s a := by
  subst h; rfl

end KernelCongr

section Weights

variable {I S : Type*} {A : I → Type*}
  [Fintype I] [DecidableEq I] [MeasurableSpace S]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- Product probability weight of opponent actions `a_j` (`j ≠ i`) at state `s`. -/
def oppWeight (π : ∀ j, PosFinitePolicy S (A j)) (i : I) (s : S) (a : ∀ j, A j) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (π j).prob s (a j)

/-- Product probability weight of a full joint action profile `a` at state `s`. -/
def jointWeight (π : ∀ j, PosFinitePolicy S (A j)) (s : S) (a : ∀ j, A j) : ℝ :=
  ∏ j : I, (π j).prob s (a j)

omit [∀ i, DecidableEq (A i)] in
theorem oppWeight_pos (π : ∀ j, PosFinitePolicy S (A j)) (i : I) (s : S) (a : ∀ j, A j) :
    0 < oppWeight π i s a :=
  Finset.prod_pos fun j _ ↦ (π j).prob_pos s (a j)

omit [DecidableEq I] [∀ i, DecidableEq (A i)] in
theorem jointWeight_pos (π : ∀ j, PosFinitePolicy S (A j)) (s : S) (a : ∀ j, A j) :
    0 < jointWeight π s a :=
  Finset.prod_pos fun j _ ↦ (π j).prob_pos s (a j)

omit [∀ i, DecidableEq (A i)] in
theorem jointWeight_eq_mul_oppWeight (π : ∀ j, PosFinitePolicy S (A j)) (i : I)
    (s : S) (a : ∀ j, A j) :
    jointWeight π s a = (π i).prob s (a i) * oppWeight π i s a := by
  dsimp only [jointWeight, oppWeight]
  exact (Finset.mul_prod_erase Finset.univ (fun j ↦ (π j).prob s (a j)) (Finset.mem_univ i)).symm

omit [∀ i, DecidableEq (A i)] in
theorem measurable_oppWeight (π : ∀ j, PosFinitePolicy S (A j)) (i : I) (a : ∀ j, A j) :
    Measurable (fun s : S ↦ oppWeight π i s a) :=
  Finset.measurable_prod _ fun j _ ↦ (π j).measurable_prob (a j)

omit [DecidableEq I] [∀ i, DecidableEq (A i)] in
theorem measurable_jointWeight (π : ∀ j, PosFinitePolicy S (A j)) (a : ∀ j, A j) :
    Measurable (fun s : S ↦ jointWeight π s a) :=
  Finset.measurable_prod _ fun j _ ↦ (π j).measurable_prob (a j)

/-- Opponent-profile equivalence splitting coordinate `i` from all other players `j ≠ i`. -/
def splitActionEquiv (i : I) : (∀ j, A j) ≃ A i × (∀ j : {j : I // j ≠ i}, A j) where
  toFun a := (a i, fun j ↦ a j.1)
  invFun p j := if h : j = i then h ▸ p.1 else p.2 ⟨j, h⟩
  left_inv a := by
    ext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨ai, ao⟩
    ext
    · simp
    · rename_i j; simp [j.2]

omit [∀ i, DecidableEq (A i)] in
theorem oppWeight_update (π : ∀ j, PosFinitePolicy S (A j)) (i : I) (s : S)
    (a : ∀ j, A j) (ai : A i) :
    oppWeight π i s (Function.update a i ai) = oppWeight π i s a := by
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem sum_oppWeight_eq_one (π : ∀ j, PosFinitePolicy S (A j)) (i : I) (s : S)
    (ai₀ : A i) :
    ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = ai₀), oppWeight π i s a = 1 := by
  have heq : ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = ai₀), oppWeight π i s a =
      ∑ ao : (∀ j : {j : I // j ≠ i}, A j), ∏ j : {j : I // j ≠ i}, (π j.1).prob s (ao j) := by
    refine Finset.sum_bij (fun a _ j ↦ a j.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro a₁ ha₁ a₂ ha₂ h
      ext j
      by_cases hj : j = i
      · subst hj
        exact (Finset.mem_filter.mp ha₁).2.trans (Finset.mem_filter.mp ha₂).2.symm
      · exact congrFun h ⟨j, hj⟩
    · intro ao _
      refine ⟨(splitActionEquiv i).symm (ai₀, ao), ?_, ?_⟩
      · simp [splitActionEquiv]
      · ext j; simp [splitActionEquiv, j.2]
    · intro a _
      dsimp only [oppWeight]
      refine Finset.prod_bij (fun j hj ↦ ⟨j, Finset.ne_of_mem_erase hj⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ ↦ rfl)
  rw [heq, ← Fintype.prod_sum]
  exact Finset.prod_eq_one fun j _ ↦ (π j.1).sum_prob s

omit [∀ i, DecidableEq (A i)] in
theorem sum_jointWeight_eq_one (π : ∀ j, PosFinitePolicy S (A j)) (s : S) :
    ∑ a : ∀ j, A j, jointWeight π s a = 1 := by
  dsimp only [jointWeight]
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun j _ ↦ (π j).sum_prob s

/-- Splitting a sum over joint actions into player `i`'s action and opponents' weights. -/
theorem sum_filter_oppWeight_eq_sum (π : ∀ j, PosFinitePolicy S (A j)) (i : I) (s : S)
    (ai₀ ai : A i) (f : (∀ j, A j) → ℝ) :
    ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = ai₀),
        oppWeight π i s a * f (Function.update a i ai) =
      ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = ai),
        oppWeight π i s a * f a := by
  refine Finset.sum_bij (fun a _ ↦ Function.update a i ai) ?_ ?_ ?_ ?_
  · intro a _; simp
  · intro a₁ ha₁ a₂ ha₂ h
    ext j
    by_cases hj : j = i
    · subst hj
      exact (Finset.mem_filter.mp ha₁).2.trans (Finset.mem_filter.mp ha₂).2.symm
    · have := congrFun h j
      simpa only [Function.update_of_ne hj] using this
  · intro a ha
    refine ⟨Function.update a i ai₀, by simp, ?_⟩
    ext j
    by_cases hj : j = i
    · subst hj; simpa using (Finset.mem_filter.mp ha).2.symm
    · simp [hj]
  · intro a _; rw [oppWeight_update]

theorem sum_jointWeight_mul_eq_player_sum (π : ∀ j, PosFinitePolicy S (A j)) (i : I) (s : S)
    (ai₀ : A i) (f : (∀ j, A j) → ℝ) :
    ∑ a : ∀ j, A j, jointWeight π s a * f a =
      ∑ ai : A i, (π i).prob s ai *
        ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = ai₀),
          oppWeight π i s a * f (Function.update a i ai) := by
  have hpart : ∑ a : ∀ j, A j, jointWeight π s a * f a =
      ∑ ai : A i, ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = ai),
        jointWeight π s a * f a := by
    rw [Finset.sum_fiberwise_of_maps_to (g := fun a : ∀ j, A j ↦ a i)
      (fun _ _ ↦ Finset.mem_univ _)]
  rw [hpart]
  refine Finset.sum_congr rfl fun ai _ ↦ ?_
  rw [sum_filter_oppWeight_eq_sum π i s ai₀ ai f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [jointWeight_eq_mul_oppWeight π i s a, (Finset.mem_filter.mp ha).2, mul_assoc]

end Weights

section Kernels

variable {I S : Type*} {A : I → Type*}
  [Fintype I] [DecidableEq I] [MeasurableSpace S]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
  [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

omit [Fintype I] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
  [∀ i, MeasurableSingletonClass (A i)] in
theorem measurable_update_action (i : I) (a : ∀ j, A j) :
    Measurable (fun ai : A i ↦ Function.update a i ai) :=
  Measurable.of_eval fun j ↦ by
    by_cases hj : j = i
    · subst hj
      have : (fun ai : A j ↦ Function.update a j ai j) = id :=
        funext fun ai ↦ Function.update_self j ai a
      rw [this]; exact measurable_id
    · have : (fun ai : A i ↦ Function.update a i ai j) = fun _ ↦ a j :=
        funext fun ai ↦ Function.update_of_ne hj ai a
      rw [this]; exact measurable_const

/-- Joint stationary Markov kernel induced by a profile of strictly positive finite policies. -/
noncomputable def jointProfileKernel (π : ∀ j, PosFinitePolicy S (A j)) :
    Kernel S (∀ j, A j) :=
  finiteActionKernel (jointWeight π)

instance isMarkovKernel_jointProfileKernel (π : ∀ j, PosFinitePolicy S (A j)) :
    IsMarkovKernel (jointProfileKernel π) :=
  isMarkovKernel_finiteActionKernel (jointWeight π) (measurable_jointWeight π)
    (fun s a ↦ (jointWeight_pos π s a).le) (sum_jointWeight_eq_one π)

omit [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)] in
theorem integral_jointProfileKernel (π : ∀ j, PosFinitePolicy S (A j)) (s : S)
    (f : (∀ j, A j) → ℝ) :
    ∫ a, f a ∂jointProfileKernel π s = ∑ a : ∀ j, A j, jointWeight π s a * f a :=
  integral_finiteActionKernel (jointWeight π) (measurable_jointWeight π)
    (fun s a ↦ (jointWeight_pos π s a).le) (sum_jointWeight_eq_one π) s f

/-- Joint stationary Markov kernel after replacing player `i`'s policy by an arbitrary Markov
kernel `σ : Kernel S (A i)`. -/
noncomputable def deviateKernel (π : ∀ j, PosFinitePolicy S (A j)) (i : I)
    (σ : Kernel S (A i)) [IsMarkovKernel σ] : Kernel S (∀ j, A j) :=
  ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = Classical.arbitrary (A i)),
    (σ.map (fun ai ↦ Function.update a i ai)).withDensity
      (fun s _ ↦ ENNReal.ofReal (oppWeight π i s a))

omit [∀ i, MeasurableSingletonClass (A i)] in
theorem deviateKernel_apply (π : ∀ j, PosFinitePolicy S (A j)) (i : I)
    (σ : Kernel S (A i)) [IsMarkovKernel σ] (s : S) :
    deviateKernel π i σ s =
      ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = Classical.arbitrary (A i)),
        ENNReal.ofReal (oppWeight π i s a) • (σ s).map (fun ai ↦ Function.update a i ai) := by
  rw [deviateKernel, _root_.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hm : Measurable (Function.uncurry fun s' (_ : ∀ j, A j) ↦
      ENNReal.ofReal (oppWeight π i s' a)) :=
    ENNReal.measurable_ofReal.comp ((measurable_oppWeight π i a).comp measurable_fst)
  rw [Kernel.withDensity_apply _ hm, Kernel.map_apply _ (measurable_update_action i a)]
  ext B hB
  rw [withDensity_apply _ hB, Measure.smul_apply, smul_eq_mul, setLIntegral_const]

instance isMarkovKernel_deviateKernel (π : ∀ j, PosFinitePolicy S (A j)) (i : I)
    (σ : Kernel S (A i)) [IsMarkovKernel σ] : IsMarkovKernel (deviateKernel π i σ) := by
  refine ⟨fun s ↦ ⟨?_⟩⟩
  rw [deviateKernel_apply π i σ s, Measure.finsetSum_apply]
  have h1 (a : ∀ j, A j) :
      (ENNReal.ofReal (oppWeight π i s a) • (σ s).map (fun ai ↦ Function.update a i ai))
        Set.univ = ENNReal.ofReal (oppWeight π i s a) := by
    rw [Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_update_action i a) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, mul_one]
  simp_rw [h1]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ (oppWeight_pos π i s a).le),
    sum_oppWeight_eq_one π i s (Classical.arbitrary (A i)), ENNReal.ofReal_one]

theorem integral_deviateKernel (π : ∀ j, PosFinitePolicy S (A j)) (i : I)
    (σ : Kernel S (A i)) [IsMarkovKernel σ] (s : S) (f : (∀ j, A j) → ℝ) :
    ∫ a, f a ∂deviateKernel π i σ s =
      ∫ ai, (∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = Classical.arbitrary (A i)),
        oppWeight π i s a * f (Function.update a i ai)) ∂σ s := by
  have hint_upd (a : ∀ j, A j) :
      Integrable f ((σ s).map (fun ai ↦ Function.update a i ai)) :=
    (integrable_map_measure (measurable_of_countable f).aestronglyMeasurable
      (measurable_update_action i a).aemeasurable).mpr Integrable.of_finite
  rw [deviateKernel_apply π i σ s,
    integral_finsetSum_measure (fun a _ ↦ (hint_upd a).smul_measure ENNReal.ofReal_ne_top)]
  have hterm (a : ∀ j, A j) :
      ∫ b, f b ∂(ENNReal.ofReal (oppWeight π i s a) •
          (σ s).map (fun ai ↦ Function.update a i ai)) =
        ∫ ai, oppWeight π i s a * f (Function.update a i ai) ∂σ s := by
    rw [integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (oppWeight_pos π i s a).le,
      integral_map (measurable_update_action i a).aemeasurable
        (measurable_of_countable f).aestronglyMeasurable,
      integral_const_mul]
  simp_rw [hterm]
  rw [← integral_finsetSum _ (fun a _ ↦ Integrable.of_finite)]

theorem deviateKernel_self
    (π : ∀ j, PosFinitePolicy S (A j)) (i : I) :
    deviateKernel π i (π i).toKernel = jointProfileKernel π := by
  ext s B hB
  have h1 : (deviateKernel π i (π i).toKernel s B).toReal =
      (jointProfileKernel π s B).toReal := by
    have hL := integral_deviateKernel π i (π i).toKernel s (B.indicator (1 : (∀ j, A j) → ℝ))
    have hR := integral_jointProfileKernel π s (B.indicator (1 : (∀ j, A j) → ℝ))
    rw [integral_indicator_one hB] at hL hR
    change (deviateKernel π i (π i).toKernel s B).toReal = _ at hL
    change (jointProfileKernel π s B).toReal = _ at hR
    rw [hL, hR, (π i).integral_toKernel s]
    exact (sum_jointWeight_mul_eq_player_sum π i s (Classical.arbitrary (A i)) _).symm
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h1

end Kernels

section BestResponse

variable {I S : Type*} {A : I → Type*}
  [Fintype I] [DecidableEq I] [MeasurableSpace S]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
  [∀ i, TopologicalSpace (A i)]
  [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (G : FiniteActionMarkovGame I S A)

/-- Per-player single-agent `GeneralMDP` on the full joint action space `∀ j, A j`. -/
noncomputable def playerMDP (i : I) : GeneralMDP S (∀ j, A j) where
  transition := G.transition
  isMarkov_transition := G.isMarkov_transition
  admissible _ := Set.univ
  nonempty_admissible _ := Set.univ_nonempty
  isCompact_admissible _ := isCompact_univ
  isEffrosMeasurable_admissible := Correspondence.isEffrosMeasurable_const Set.univ
  cost := G.cost i
  measurable_cost := G.measurable_cost i
  bounded_cost := G.bounded_cost i
  discount := G.discount
  discount_lt_one := G.discount_lt_one

/-- Discounted value function `V_i^π : BoundedMeasurable S` of player `i` under profile `π`. -/
noncomputable def playerValueBM (π : ∀ j, PosFinitePolicy S (A j)) (i : I) :
    BoundedMeasurable S :=
  (G.playerMDP i).policyValueBM (jointProfileKernel π)

/-- Discounted expected return of player `i` under profile `π` from initial law `μ`. -/
noncomputable def playerReturn (π : ∀ j, PosFinitePolicy S (A j)) (i : I)
    (μ : Measure S) : ℝ :=
  (G.playerMDP i).discountedReturn (stationaryPolicy (jointProfileKernel π)) μ

/-- Discounted expected return of player `i` when player `i` plays an arbitrary Markov kernel
`σ` and opponents follow `π_{-i}`. -/
noncomputable def playerDeviateReturn (π : ∀ j, PosFinitePolicy S (A j)) (i : I)
    (σ : Kernel S (A i)) [IsMarkovKernel σ] (μ : Measure S) : ℝ :=
  (G.playerMDP i).discountedReturn (stationaryPolicy (deviateKernel π i σ)) μ

theorem playerDeviateReturn_self (π : ∀ j, PosFinitePolicy S (A j)) (i : I)
    (μ : Measure S) :
    G.playerDeviateReturn π i (π i).toKernel μ = G.playerReturn π i μ :=
  discountedReturn_congr_kernel (G.playerMDP i) (deviateKernel_self π i) μ

/-- Best-response transition kernel for player `i` with opponents frozen at `π_{-i}`. -/
noncomputable def bestResponseTransition (π : ∀ j, PosFinitePolicy S (A j)) (i : I) :
    Kernel (S × A i) S :=
  ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = Classical.arbitrary (A i)),
    (G.transition.comap (fun p : S × A i ↦ (p.1, Function.update a i p.2))
      (measurable_fst.prodMk ((measurable_update_action i a).comp measurable_snd))).withDensity
      (fun p _ ↦ ENNReal.ofReal (oppWeight π i p.1 a))

omit [∀ i, TopologicalSpace (A i)] [∀ i, MeasurableSingletonClass (A i)] in
theorem bestResponseTransition_apply (π : ∀ j, PosFinitePolicy S (A j)) (i : I)
    (s : S) (ai : A i) :
    G.bestResponseTransition π i (s, ai) =
      ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = Classical.arbitrary (A i)),
        ENNReal.ofReal (oppWeight π i s a) • G.transition (s, Function.update a i ai) := by
  rw [bestResponseTransition, _root_.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hm : Measurable (Function.uncurry fun (p : S × A i) (_ : S) ↦
      ENNReal.ofReal (oppWeight π i p.1 a)) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_oppWeight π i a).comp (measurable_fst.comp measurable_fst))
  rw [Kernel.withDensity_apply _ hm, Kernel.comap_apply]
  ext B hB
  rw [withDensity_apply _ hB, Measure.smul_apply, smul_eq_mul, setLIntegral_const]

instance isMarkovKernel_bestResponseTransition (π : ∀ j, PosFinitePolicy S (A j)) (i : I) :
    IsMarkovKernel (G.bestResponseTransition π i) := by
  refine ⟨fun p ↦ ⟨?_⟩⟩
  rw [G.bestResponseTransition_apply π i p.1 p.2, Measure.finsetSum_apply]
  simp_rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ (oppWeight_pos π i p.1 a).le),
    sum_oppWeight_eq_one π i p.1 (Classical.arbitrary (A i)), ENNReal.ofReal_one]

omit [∀ i, TopologicalSpace (A i)] [∀ i, MeasurableSingletonClass (A i)] in
theorem integral_bestResponseTransition (π : ∀ j, PosFinitePolicy S (A j)) (i : I)
    (s : S) (ai : A i) (v : BoundedMeasurable S) :
    ∫ s', v s' ∂G.bestResponseTransition π i (s, ai) =
      ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = Classical.arbitrary (A i)),
        oppWeight π i s a * ∫ s', v s' ∂G.transition (s, Function.update a i ai) := by
  rw [G.bestResponseTransition_apply π i s ai,
    integral_finsetSum_measure (fun a _ ↦ (v.integrable _).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (oppWeight_pos π i s a).le]

/-- Best-response stage cost for player `i` averaged over opponents' profile `π_{-i}`. -/
noncomputable def bestResponseCost (π : ∀ j, PosFinitePolicy S (A j)) (i : I)
    (s : S) (ai : A i) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = Classical.arbitrary (A i)),
    oppWeight π i s a * G.cost i s (Function.update a i ai)

/-- Freezing opponents at `π_{-i}` induces an exact single-agent `GeneralMDP S (A i)`. -/
noncomputable def bestResponseMDP (π : ∀ j, PosFinitePolicy S (A j)) (i : I) :
    GeneralMDP S (A i) where
  transition := G.bestResponseTransition π i
  isMarkov_transition := G.isMarkovKernel_bestResponseTransition π i
  admissible _ := Set.univ
  nonempty_admissible _ := Set.univ_nonempty
  isCompact_admissible _ := isCompact_univ
  isEffrosMeasurable_admissible := Correspondence.isEffrosMeasurable_const Set.univ
  cost := G.bestResponseCost π i
  measurable_cost :=
    Finset.measurable_sum _ fun a _ ↦
      ((measurable_oppWeight π i a).comp measurable_fst).mul
        ((G.measurable_cost i).comp
          (measurable_fst.prodMk ((measurable_update_action i a).comp measurable_snd)))
  bounded_cost := by
    refine ⟨(G.playerMDP i).costBound, fun s ai ↦ ?_⟩
    calc |G.bestResponseCost π i s ai|
        ≤ ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = Classical.arbitrary (A i)),
            |oppWeight π i s a * G.cost i s (Function.update a i ai)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = Classical.arbitrary (A i)),
            oppWeight π i s a * (G.playerMDP i).costBound :=
          Finset.sum_le_sum fun a _ ↦ by
            rw [abs_mul, abs_of_nonneg (oppWeight_pos π i s a).le]
            exact mul_le_mul_of_nonneg_left
              ((G.playerMDP i).abs_cost_le_costBound s _) (oppWeight_pos π i s a).le
      _ = (G.playerMDP i).costBound := by
          rw [← Finset.sum_mul, sum_oppWeight_eq_one π i s (Classical.arbitrary (A i)), one_mul]
  discount := G.discount
  discount_lt_one := G.discount_lt_one

omit [∀ i, MeasurableSingletonClass (A i)] in
/-- Exact equality of action values between `bestResponseMDP` and opponent-averaged joint `Q_i`. -/
theorem actionValue_bestResponseMDP (π : ∀ j, PosFinitePolicy S (A j)) (i : I)
    (v : BoundedMeasurable S) (s : S) (ai : A i) :
    (G.bestResponseMDP π i).actionValue v s ai =
      ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = Classical.arbitrary (A i)),
        oppWeight π i s a * (G.playerMDP i).actionValue v s (Function.update a i ai) := by
  change G.bestResponseCost π i s ai +
      (G.discount : ℝ) * ∫ s', v s' ∂G.bestResponseTransition π i (s, ai) = _
  rw [bestResponseCost, G.integral_bestResponseTransition π i s ai v,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change _ = oppWeight π i s a *
    (G.cost i s (Function.update a i ai) +
      (G.discount : ℝ) * ∫ s', v s' ∂G.transition (s, Function.update a i ai))
  ring

omit [∀ i, MeasurableSingletonClass (A i)] in
/-- Exact equality of policy transitions between `bestResponseMDP` and unilateral deviation. -/
theorem policyTransition_bestResponseMDP (π : ∀ j, PosFinitePolicy S (A j)) (i : I)
    (σ : Kernel S (A i)) [IsMarkovKernel σ] (s : S) :
    (G.bestResponseMDP π i).policyTransition σ s =
      (G.playerMDP i).policyTransition (deviateKernel π i σ) s := by
  ext B hB
  rw [(G.bestResponseMDP π i).policyTransition_apply σ s hB,
    (G.playerMDP i).policyTransition_apply (deviateKernel π i σ) s hB,
    deviateKernel_apply π i σ s, lintegral_finsetSum_measure]
  have hL : ∫⁻ ai, (G.bestResponseMDP π i).transition (s, ai) B ∂σ s =
      ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = Classical.arbitrary (A i)),
        ENNReal.ofReal (oppWeight π i s a) *
          ∫⁻ ai, G.transition (s, Function.update a i ai) B ∂σ s := by
    have hpt (ai : A i) : (G.bestResponseMDP π i).transition (s, ai) B =
        ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = Classical.arbitrary (A i)),
          ENNReal.ofReal (oppWeight π i s a) * G.transition (s, Function.update a i ai) B := by
      change G.bestResponseTransition π i (s, ai) B = _
      rw [G.bestResponseTransition_apply π i s ai, Measure.finsetSum_apply]
      simp_rw [Measure.smul_apply, smul_eq_mul]
    simp_rw [hpt]
    have hmeas_term (a : ∀ j, A j) : Measurable (fun ai : A i ↦
        ENNReal.ofReal (oppWeight π i s a) * G.transition (s, Function.update a i ai) B) :=
      measurable_const.mul ((G.transition.measurable_coe hB).comp
        (measurable_const.prodMk (measurable_update_action i a)))
    rw [lintegral_finsetSum
      (f := fun a ai ↦ ENNReal.ofReal (oppWeight π i s a) *
        G.transition (s, Function.update a i ai) B) _ fun a _ ↦ hmeas_term a]
    exact Finset.sum_congr rfl fun a _ ↦ lintegral_const_mul _
      ((G.transition.measurable_coe hB).comp
        (measurable_const.prodMk (measurable_update_action i a)))
  rw [hL]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [lintegral_smul_measure, smul_eq_mul]
  congr 1
  exact (lintegral_map ((G.transition.measurable_coe hB).comp
    (measurable_const.prodMk measurable_id)) (measurable_update_action i a)).symm

/-- Exact equality of Bellman policy operators between `bestResponseMDP` and unilateral
deviation. -/
theorem policyOperatorBM_bestResponseMDP (π : ∀ j, PosFinitePolicy S (A j)) (i : I)
    (σ : Kernel S (A i)) [IsMarkovKernel σ] (v : BoundedMeasurable S) :
    (G.bestResponseMDP π i).policyOperatorBM σ v =
      (G.playerMDP i).policyOperatorBM (deviateKernel π i σ) v := by
  ext s
  change ∫ ai, (G.bestResponseMDP π i).actionValue v s ai ∂σ s =
    ∫ a, (G.playerMDP i).actionValue v s a ∂deviateKernel π i σ s
  rw [integral_deviateKernel π i σ s]
  refine integral_congr_ae (Eventually.of_forall fun ai ↦ ?_)
  exact G.actionValue_bestResponseMDP π i v s ai

/-- Exact equality of discounted value functions between `bestResponseMDP` and unilateral
deviation. -/
theorem policyValueBM_bestResponseMDP (π : ∀ j, PosFinitePolicy S (A j)) (i : I)
    (σ : Kernel S (A i)) [IsMarkovKernel σ] :
    (G.bestResponseMDP π i).policyValueBM σ =
      (G.playerMDP i).policyValueBM (deviateKernel π i σ) := by
  have hfix : (G.bestResponseMDP π i).policyOperatorBM σ
      ((G.playerMDP i).policyValueBM (deviateKernel π i σ)) =
      (G.playerMDP i).policyValueBM (deviateKernel π i σ) := by
    rw [G.policyOperatorBM_bestResponseMDP π i σ]
    exact (G.playerMDP i).policyValueBM_fixed (deviateKernel π i σ)
  exact ((G.bestResponseMDP π i).policyOperatorBM_contracting σ).fixedPoint_unique hfix |>.symm

/-- Exact equality of discounted expected returns between `bestResponseMDP` and unilateral
deviation. -/
theorem discountedReturn_bestResponseMDP (π : ∀ j, PosFinitePolicy S (A j)) (i : I)
    (σ : Kernel S (A i)) [IsMarkovKernel σ] (μ : Measure S) [IsProbabilityMeasure μ] :
    (G.bestResponseMDP π i).discountedReturn (stationaryPolicy σ) μ =
      G.playerDeviateReturn π i σ μ := by
  dsimp only [playerDeviateReturn]
  rw [(G.bestResponseMDP π i).discountedReturn_stationary_eq_integral_policyValueBM σ μ,
    (G.playerMDP i).discountedReturn_stationary_eq_integral_policyValueBM
      (deviateKernel π i σ) μ,
    G.policyValueBM_bestResponseMDP π i σ]

omit [∀ i, MeasurableSingletonClass (A i)] in
/-- Exact equality of discounted state occupation measures between `bestResponseMDP` and the
deviating joint policy. -/
theorem stateOccupationMeasure_bestResponseMDP (π : ∀ j, PosFinitePolicy S (A j)) (i : I)
    (σ : Kernel S (A i)) [IsMarkovKernel σ] (μ : Measure S) [IsProbabilityMeasure μ] :
    (G.bestResponseMDP π i).stateOccupationMeasure (stationaryPolicy σ) μ =
      (G.playerMDP i).stateOccupationMeasure (stationaryPolicy (deviateKernel π i σ)) μ := by
  have hK : (G.bestResponseMDP π i).policyTransition σ =
      (G.playerMDP i).policyTransition (deviateKernel π i σ) := by
    ext s B hB
    exact congrArg (fun ν : Measure S ↦ ν B) (G.policyTransition_bestResponseMDP π i σ s)
  have hmarg (n : ℕ) :
      (G.bestResponseMDP π i).stateMarginal (stationaryPolicy σ) μ n =
        (G.playerMDP i).stateMarginal (stationaryPolicy (deviateKernel π i σ)) μ n := by
    induction n with
    | zero =>
      rw [(G.bestResponseMDP π i).stateMarginal_zero, (G.playerMDP i).stateMarginal_zero]
    | succ n ih =>
      rw [(G.bestResponseMDP π i).stateMarginal_stationary_succ μ σ n,
        (G.playerMDP i).stateMarginal_stationary_succ μ (deviateKernel π i σ) n, ih, hK]
  ext B hB
  rw [(G.bestResponseMDP π i).stateOccupationMeasure_apply _ μ hB,
    (G.playerMDP i).stateOccupationMeasure_apply _ μ hB]
  congr 1
  exact tsum_congr fun n ↦ by rw [hmarg n]; rfl

private theorem stateOccupationMeasure_bestResponseMDP_self
    (π : ∀ j, PosFinitePolicy S (A j)) (i : I) (μ : Measure S) [IsProbabilityMeasure μ] :
    (G.bestResponseMDP π i).stateOccupationMeasure (stationaryPolicy (π i).toKernel) μ =
      (G.playerMDP i).stateOccupationMeasure (stationaryPolicy (jointProfileKernel π)) μ :=
  (G.stateOccupationMeasure_bestResponseMDP π i (π i).toKernel μ).trans
    (stateOccupationMeasure_congr_kernel (G.playerMDP i) (deviateKernel_self π i) μ)

private theorem policyValueBM_bestResponseMDP_self
    (π : ∀ j, PosFinitePolicy S (A j)) (i : I) :
    (G.bestResponseMDP π i).policyValueBM (π i).toKernel = G.playerValueBM π i :=
  (G.policyValueBM_bestResponseMDP π i (π i).toKernel).trans
    (policyValueBM_congr_kernel (G.playerMDP i) (deviateKernel_self π i))

/-! ### Part 1: General-state multi-agent policy gradient (`18.05`, `[sutton1999]`) -/

/-- **General-state multi-agent Fréchet density policy gradient (`[sutton1999]`).**
On an arbitrary measurable state space `S` with opponents held fixed at `π_{-i}`, player `i`'s
actual discounted expected return under a `DiffPolicyDensity` parameterization `d` is Fréchet
differentiable at `θ₀` with derivative given by the common joint-policy state occupation measure
`ν_S^π` and opponent-averaged action value `Q_i^π`. This differs from [sutton1999] by lifting the
single-agent density gradient to multi-player Markov games on arbitrary measurable state spaces. -/
@[main_result, cite sutton1999 "Theorem 1, multi-agent policy gradient" (relation := adapted)]
theorem general_player_policy_gradient_density
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (π : ∀ j, PosFinitePolicy S (A j)) (i : I)
    {ref : Measure (A i)} [SigmaFinite ref] {θ₀ : Θ}
    (d : DiffPolicyDensity (S := S) ref θ₀)
    (hbase : d.toKernel θ₀ = (π i).toKernel)
    (μ : Measure S) [IsProbabilityMeasure μ] :
    ∃ G' : Θ →L[ℝ] ℝ,
      HasFDerivAt (fun θ ↦ G.playerDeviateReturn π i (d.toKernel θ) μ) G' θ₀ ∧
      ∀ h : Θ, G' h = (1 - (G.discount : ℝ))⁻¹ *
        ∫ s, (∫ a, (G.bestResponseMDP π i).actionValue (G.playerValueBM π i) s a *
            d.Dp s a h ∂ref)
          ∂(G.playerMDP i).stateOccupationMeasure (stationaryPolicy (jointProfileKernel π)) μ := by
  obtain ⟨G', hfd, hG'⟩ := d.policy_gradient_general_density (G.bestResponseMDP π i) μ
  have hret : (fun θ ↦ G.playerDeviateReturn π i (d.toKernel θ) μ) =
      fun θ ↦ (G.bestResponseMDP π i).discountedReturn (stationaryPolicy (d.toKernel θ)) μ :=
    funext fun θ ↦ (G.discountedReturn_bestResponseMDP π i (d.toKernel θ) μ).symm
  have hV : (G.bestResponseMDP π i).policyValueBM (d.toKernel θ₀) = G.playerValueBM π i :=
    (policyValueBM_congr_kernel (G.bestResponseMDP π i) hbase).trans
      (G.policyValueBM_bestResponseMDP_self π i)
  have hO : (G.bestResponseMDP π i).stateOccupationMeasure
      (stationaryPolicy (d.toKernel θ₀)) μ =
      (G.playerMDP i).stateOccupationMeasure (stationaryPolicy (jointProfileKernel π)) μ :=
    (stateOccupationMeasure_congr_kernel (G.bestResponseMDP π i) hbase μ).trans
      (G.stateOccupationMeasure_bestResponseMDP_self π i μ)
  refine ⟨G', hret ▸ hfd, fun h ↦ ?_⟩
  rw [hG' h, hV, hO]
  rfl

/-- **General-state multi-agent score-function policy gradient (`[sutton1999]`).**
When `d.Dp s a h = d.p θ₀ s a * score s a h`, player `i`'s return derivative equals the
discounted-occupation expectation of `Q_i^π(s, a_i) * score(s, a_i)(h)` under the joint state
occupation measure and player `i`'s policy. This differs from [sutton1999] by covering arbitrary
measurable state spaces `S` and Banach parameter spaces `Θ` in multi-player Markov games. -/
@[main_result, cite sutton1999 "Theorem 1, multi-agent score policy gradient"
  (relation := adapted)]
theorem general_player_policy_gradient_score
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (π : ∀ j, PosFinitePolicy S (A j)) (i : I)
    {ref : Measure (A i)} [SigmaFinite ref] {θ₀ : Θ}
    (d : DiffPolicyDensity (S := S) ref θ₀)
    (hbase : d.toKernel θ₀ = (π i).toKernel)
    (μ : Measure S) [IsProbabilityMeasure μ]
    (score : S → A i → (Θ →L[ℝ] ℝ))
    (hscore_m : ∀ h, Measurable (fun q : S × A i ↦ score q.1 q.2 h))
    (hscore_bd : ∀ h, ∃ B : ℝ, ∀ s a, |score s a h| ≤ B)
    (hDp_eq : ∀ s a h, d.Dp s a h = d.p θ₀ s a * score s a h) :
    ∃ G' : Θ →L[ℝ] ℝ,
      HasFDerivAt (fun θ ↦ G.playerDeviateReturn π i (d.toKernel θ) μ) G' θ₀ ∧
      ∀ h : Θ, G' h = (1 - (G.discount : ℝ))⁻¹ *
        ∫ q, (G.bestResponseMDP π i).actionValue (G.playerValueBM π i) q.1 q.2 * score q.1 q.2 h
          ∂(G.bestResponseMDP π i).occupationMeasure (stationaryPolicy (π i).toKernel) μ := by
  obtain ⟨G', hfd, hG'⟩ :=
    d.policy_gradient_general_score (G.bestResponseMDP π i) μ score hscore_m hscore_bd hDp_eq
  have hret : (fun θ ↦ G.playerDeviateReturn π i (d.toKernel θ) μ) =
      fun θ ↦ (G.bestResponseMDP π i).discountedReturn (stationaryPolicy (d.toKernel θ)) μ :=
    funext fun θ ↦ (G.discountedReturn_bestResponseMDP π i (d.toKernel θ) μ).symm
  have hV : (G.bestResponseMDP π i).policyValueBM (d.toKernel θ₀) = G.playerValueBM π i :=
    (policyValueBM_congr_kernel (G.bestResponseMDP π i) hbase).trans
      (G.policyValueBM_bestResponseMDP_self π i)
  have hOM := occupationMeasure_congr_kernel (G.bestResponseMDP π i) hbase μ
  refine ⟨G', hret ▸ hfd, fun h ↦ ?_⟩
  rw [hG' h, hV, hOM]
  rfl

/-- **Multi-agent advantage and baseline invariance (`[sutton1999]`).**
Subtracting any bounded measurable state-dependent baseline `b : BoundedMeasurable S` (in
particular `b = V_i^π`) leaves player `i`'s score-function policy gradient unchanged.
This differs from [sutton1999] by proving invariance on arbitrary measurable state spaces `S` in
multi-player Markov games. -/
@[main_result, cite sutton1999 "Theorem 1, multi-agent baseline invariance" (relation := adapted)]
theorem general_player_policy_gradient_advantage_baseline
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (π : ∀ j, PosFinitePolicy S (A j)) (i : I)
    {ref : Measure (A i)} [SigmaFinite ref] {θ₀ : Θ}
    (d : DiffPolicyDensity (S := S) ref θ₀)
    (hbase : d.toKernel θ₀ = (π i).toKernel)
    (μ : Measure S) [IsProbabilityMeasure μ]
    (score : S → A i → (Θ →L[ℝ] ℝ))
    (hscore_m : ∀ h, Measurable (fun q : S × A i ↦ score q.1 q.2 h))
    (hscore_bd : ∀ h, ∃ B : ℝ, ∀ s a, |score s a h| ≤ B)
    (hDp_eq : ∀ s a h, d.Dp s a h = d.p θ₀ s a * score s a h)
    (b : BoundedMeasurable S) :
    ∃ G' : Θ →L[ℝ] ℝ,
      HasFDerivAt (fun θ ↦ G.playerDeviateReturn π i (d.toKernel θ) μ) G' θ₀ ∧
      ∀ h : Θ, G' h = (1 - (G.discount : ℝ))⁻¹ *
        ∫ q, ((G.bestResponseMDP π i).actionValue (G.playerValueBM π i) q.1 q.2 - b q.1) *
            score q.1 q.2 h
          ∂(G.bestResponseMDP π i).occupationMeasure (stationaryPolicy (π i).toKernel) μ := by
  obtain ⟨G', hfd, hG'⟩ :=
    d.policy_gradient_general_advantage_baseline (G.bestResponseMDP π i) μ score hscore_m
      hscore_bd hDp_eq b
  have hret : (fun θ ↦ G.playerDeviateReturn π i (d.toKernel θ) μ) =
      fun θ ↦ (G.bestResponseMDP π i).discountedReturn (stationaryPolicy (d.toKernel θ)) μ :=
    funext fun θ ↦ (G.discountedReturn_bestResponseMDP π i (d.toKernel θ) μ).symm
  have hV : (G.bestResponseMDP π i).policyValueBM (d.toKernel θ₀) = G.playerValueBM π i :=
    (policyValueBM_congr_kernel (G.bestResponseMDP π i) hbase).trans
      (G.policyValueBM_bestResponseMDP_self π i)
  have hOM := occupationMeasure_congr_kernel (G.bestResponseMDP π i) hbase μ
  refine ⟨G', hret ▸ hfd, fun h ↦ ?_⟩
  rw [hG' h, hV, hOM]
  rfl

/-- **Hilbert-space Bochner-integral multi-agent policy gradient (`[sutton1999]`).**
When player `i`'s parameter space is a real Hilbert space `H` with bounded strongly measurable
score vector `scoreVec : S × A i → H`, player `i`'s discounted return gradient is represented by
the exact Bochner integral under `bestResponseMDP`. This differs from [sutton1999] by operating on
arbitrary real Hilbert parameter spaces and measurable state spaces in multi-player Markov games. -/
@[main_result, cite sutton1999 "Theorem 1, multi-agent Bochner policy gradient"
  (relation := adapted)]
theorem general_player_policy_gradient_bochner
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    (π : ∀ j, PosFinitePolicy S (A j)) (i : I)
    {ref : Measure (A i)} [SigmaFinite ref] {θ₀H : H}
    (d' : DiffPolicyDensity (S := S) (Θ := H) ref θ₀H)
    (hbase : d'.toKernel θ₀H = (π i).toKernel)
    (μ : Measure S) [IsProbabilityMeasure μ]
    (scoreVec : S × A i → H) (hsm : StronglyMeasurable scoreVec)
    {B : ℝ} (hB : ∀ q, ‖scoreVec q‖ ≤ B)
    (hDp_eq : ∀ s a h, d'.Dp s a h = d'.p θ₀H s a * ⟪scoreVec (s, a), h⟫)
    (b : BoundedMeasurable S) :
    let grad : H := (1 - (G.discount : ℝ))⁻¹ •
      ∫ q, ((G.bestResponseMDP π i).actionValue (G.playerValueBM π i) q.1 q.2 - b q.1) •
          scoreVec q
        ∂(G.bestResponseMDP π i).occupationMeasure (stationaryPolicy (π i).toKernel) μ
    HasFDerivAt (fun θ ↦ G.playerDeviateReturn π i (d'.toKernel θ) μ)
      (innerSL ℝ grad) θ₀H := by
  have h := d'.policy_gradient_general_bochner (G.bestResponseMDP π i) μ scoreVec hsm hB hDp_eq b
  have hret : (fun θ ↦ G.playerDeviateReturn π i (d'.toKernel θ) μ) =
      fun θ ↦ (G.bestResponseMDP π i).discountedReturn (stationaryPolicy (d'.toKernel θ)) μ :=
    funext fun θ ↦ (G.discountedReturn_bestResponseMDP π i (d'.toKernel θ) μ).symm
  have hV : (G.bestResponseMDP π i).policyValueBM (d'.toKernel θ₀H) = G.playerValueBM π i :=
    (policyValueBM_congr_kernel (G.bestResponseMDP π i) hbase).trans
      (G.policyValueBM_bestResponseMDP_self π i)
  have hOM := occupationMeasure_congr_kernel (G.bestResponseMDP π i) hbase μ
  dsimp only at h ⊢
  rw [hret]
  rw [hV, hOM] at h
  exact h

/-! ### Part 2: Stationary Markov Nash characterization and gradient domination -/

/-- Stationary Markov Nash equilibrium against all measurable unilateral Markov kernels at initial
law `μ`. -/
def IsMarkovNashAt (π : ∀ j, PosFinitePolicy S (A j)) (μ : Measure S) : Prop :=
  ∀ (i : I) (σ : Kernel S (A i)) [IsMarkovKernel σ],
    G.playerReturn π i μ ≤ G.playerDeviateReturn π i σ μ

/-- **Stationary Markov Nash characterization via per-player Bellman best responses.**
On an arbitrary measurable state space `S`, `π` is a stationary Markov Nash equilibrium at `μ` if
and only if each player's policy `π i` achieves the minimum discounted return in its induced
`bestResponseMDP π i` against every measurable unilateral Markov kernel `σ`. -/
theorem general_is_markov_nash_iff_best_response (π : ∀ j, PosFinitePolicy S (A j))
    (μ : Measure S) [IsProbabilityMeasure μ] :
    G.IsMarkovNashAt π μ ↔
      ∀ (i : I) (σ : Kernel S (A i)) [IsMarkovKernel σ],
        (G.bestResponseMDP π i).discountedReturn (stationaryPolicy (π i).toKernel) μ ≤
          (G.bestResponseMDP π i).discountedReturn (stationaryPolicy σ) μ := by
  constructor
  · intro h i σ _
    rw [G.discountedReturn_bestResponseMDP π i (π i).toKernel μ,
      G.discountedReturn_bestResponseMDP π i σ μ,
      G.playerDeviateReturn_self π i μ]
    exact h i σ
  · intro h i σ _
    have hi := h i σ
    rwa [G.discountedReturn_bestResponseMDP π i (π i).toKernel μ,
      G.discountedReturn_bestResponseMDP π i σ μ,
      G.playerDeviateReturn_self π i μ] at hi

/-- **Multi-agent concentrability / distribution-mismatch Nash-gap bound (`[agarwal2021]`).**
On an arbitrary measurable state space `S`, player `i`'s unilateral deviation gap against any
Markov kernel `σ` is controlled by the concentrability coefficient `C` and the expected positive
negative-advantage under the common joint-policy state occupation measure `ν_S^π`.
This differs from [agarwal2021] by lifting single-agent concentrability domination to multi-player
Markov games on arbitrary measurable state spaces. -/
@[main_result, cite agarwal2021 "Lemma 4.1, multi-agent distribution mismatch"
  (relation := adapted)]
theorem general_player_nash_gap_le_concentrability
    (π : ∀ j, PosFinitePolicy S (A j)) (i : I)
    (σ : Kernel S (A i)) [IsMarkovKernel σ]
    (μ : Measure S) [IsProbabilityMeasure μ] {C : ℝ≥0}
    (hconc : (G.bestResponseMDP π i).stateOccupationMeasure (stationaryPolicy σ) μ ≤
      (C : ℝ≥0∞) • (G.playerMDP i).stateOccupationMeasure
        (stationaryPolicy (jointProfileKernel π)) μ) :
    G.playerReturn π i μ - G.playerDeviateReturn π i σ μ ≤
      ((C : ℝ) / (1 - (G.discount : ℝ))) *
        ∫ s, max 0 (-∫ a, (G.bestResponseMDP π i).policyAdvantageBM (π i).toKernel s a ∂σ s)
          ∂(G.playerMDP i).stateOccupationMeasure (stationaryPolicy (jointProfileKernel π)) μ := by
  have hO := G.stateOccupationMeasure_bestResponseMDP_self π i μ
  have hconc' : (G.bestResponseMDP π i).stateOccupationMeasure (stationaryPolicy σ) μ ≤
      (C : ℝ≥0∞) • (G.bestResponseMDP π i).stateOccupationMeasure
        (stationaryPolicy (π i).toKernel) μ := by
    rwa [hO]
  have h := (G.bestResponseMDP π i).policyValue_sub_le_advantage_concentrability
    (π i).toKernel σ μ hconc'
  rw [G.discountedReturn_bestResponseMDP π i (π i).toKernel μ,
    G.discountedReturn_bestResponseMDP π i σ μ,
    G.playerDeviateReturn_self π i μ, hO] at h
  exact h

/-- Strictly positive softmax policy profile induced by measurable logits `θ`. -/
noncomputable def softmaxProfile
    (θ : ∀ j, S → A j → ℝ) (hθ_m : ∀ j a, Measurable (fun s ↦ θ j s a)) :
    ∀ j, PosFinitePolicy S (A j) := fun j ↦
  { prob := softmaxProb (θ j)
    measurable_prob := fun a ↦
      (Real.measurable_exp.comp (hθ_m j a)).div
        (Finset.measurable_sum Finset.univ fun b _ ↦ Real.measurable_exp.comp (hθ_m j b))
    prob_pos := softmaxProb_pos (θ j)
    sum_prob := sum_softmaxProb_eq_one (θ j) }

/-- **Multi-agent softmax gradient domination (`[agarwal2021]`).**
On an arbitrary measurable state space `S` and finite action spaces `A i`, for any softmax policy
profile `π_θ` with probability floor `c > 0` and concentrability `C`, player `i`'s unilateral
deviation gap is bounded by `(C / ((1 - γ) c))` times the expected `ℓ¹` softmax gradient density
under the common joint-policy state occupation measure `ν_S^{π_θ}`. This differs from
[agarwal2021] by lifting single-agent softmax domination to multi-player Markov games on arbitrary
measurable state spaces. -/
@[main_result, cite agarwal2021 "Theorem 4.1, multi-agent softmax gradient domination"
  (relation := adapted)]
theorem general_softmax_nash_gap_le_grad_norm
    (θ : ∀ j, S → A j → ℝ) (hθ_m : ∀ j a, Measurable (fun s ↦ θ j s a))
    (i : I) (σ : Kernel S (A i)) [IsMarkovKernel σ]
    (μ : Measure S) [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c) {C : ℝ≥0}
    (hfloor : ∀ s a, c ≤ softmaxProb (θ i) s a)
    (hconc :
      (G.bestResponseMDP (softmaxProfile θ hθ_m) i).stateOccupationMeasure
          (stationaryPolicy σ) μ ≤
        (C : ℝ≥0∞) • (G.playerMDP i).stateOccupationMeasure
          (stationaryPolicy (jointProfileKernel (softmaxProfile θ hθ_m))) μ) :
    let πθ := softmaxProfile θ hθ_m
    G.playerReturn πθ i μ - G.playerDeviateReturn πθ i σ μ ≤
      ((C : ℝ) / ((1 - (G.discount : ℝ)) * c)) *
        ∫ s, (∑ a : A i, |softmaxProb (θ i) s a *
            (G.bestResponseMDP πθ i).policyAdvantageBM (πθ i).toKernel s a|)
          ∂(G.playerMDP i).stateOccupationMeasure
            (stationaryPolicy (jointProfileKernel πθ)) μ := by
  intro πθ
  have hO := G.stateOccupationMeasure_bestResponseMDP_self πθ i μ
  have hker : finiteActionKernel (softmaxProb (θ i)) = (πθ i).toKernel := rfl
  have : IsMarkovKernel (finiteActionKernel (softmaxProb (θ i))) := by
    rw [hker]; infer_instance
  have hconc' : (G.bestResponseMDP πθ i).stateOccupationMeasure (stationaryPolicy σ) μ ≤
      (C : ℝ≥0∞) • (G.bestResponseMDP πθ i).stateOccupationMeasure
        (stationaryPolicy (finiteActionKernel (softmaxProb (θ i)))) μ := by
    have hOM := stateOccupationMeasure_congr_kernel (G.bestResponseMDP πθ i) hker μ
    rw [hOM, hO]; exact hconc
  have h := (G.bestResponseMDP πθ i).softmax_gradient_domination_general
    (θ i) (hθ_m i) σ μ hc hfloor hconc'
  dsimp only at h
  have hOM := stateOccupationMeasure_congr_kernel (G.bestResponseMDP πθ i) hker μ
  have hDR := discountedReturn_congr_kernel (G.bestResponseMDP πθ i) hker μ
  rw [hDR, hOM, G.discountedReturn_bestResponseMDP πθ i (πθ i).toKernel μ,
    G.discountedReturn_bestResponseMDP πθ i σ μ,
    G.playerDeviateReturn_self πθ i μ, hO] at h
  exact h

end BestResponse

end OptimizationDynamics.FiniteActionMarkovGame
