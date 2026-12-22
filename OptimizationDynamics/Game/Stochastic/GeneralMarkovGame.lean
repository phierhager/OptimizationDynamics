/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.ZeroSumGeneral
import Mathlib.MeasureTheory.Integral.Prod
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableBerge
import OptimizationDynamics.Game.StaticExistenceInfinite
import OptimizationDynamics.Meta.Provenance

/-!
# General measurable-state multi-player stochastic games (`17.01`–`17.04`)

Extends `OptimizationDynamics.Game.Stochastic.Basic` from finite state/action sets and common
discounts to **arbitrary measurable state spaces `S`** (no topology on `S`), finite player sets `ι`,
**state-dependent compact metric Borel admissible action spaces `A i`**, and **individual player
discounts `discount i < 1`**:

* **`17.01` (`GeneralMarkovGame`, `ofZeroSum`, `of_zero_sum_action_value_eq`):** General measurable
  multi-player stochastic game structure with player-specific `GeneralMDP` projections and exact
  embedding of `GeneralZeroSumGame`.
* **`17.02` (`kernelPi`, `isCompact_joint_admissible`, `joint_mixed_payoff_continuous`,
  `joint_admissible_value_measurable`):** Product Markov kernel `kernelPi` over `Measure.pi`,
  compactness and Effros measurability of product admissible correspondences, weak-topology
  continuity via `Game.continuous_integral_pi_probabilityMeasure`, and Borel measurability via
  `ParametricOptimization.measurable_minimumValue`.
* **`17.03` (`mixedPlayerPayoff`, `mixed_player_payoff_lipschitz_in_value`,
  `mixed_player_payoff_bounded`, `player_value_operator_contracting`, `stationaryValue`):**
  Agent-specific bounded measurable costs, individual-discount action values, uniform Lipschitz and
  boundedness regularity, and strict `(discount i)`-contraction of each player's induced Bellman
  evaluation operator on `BoundedMeasurable S`.
* **`17.04` (`StationaryProfile`, `HistoryProfile`, `jointHistoryPolicy`, `trajectoryMeasure`,
  `playerReturn`, `trajectory_marginal_transition_identity`,
  `stationary_profile_value_eq_bellman_fixed_point`,
  `exists_measurable_best_response_against_stationary`,
  `is_markov_perfect_iff_bellman_best_response_general`):** Actual Ionescu–Tulcea joint trajectory
  measure via `kernelPi`, exact marginal transition law, Bellman fixed-point evaluation for
  stationary Markov profiles, measurable optimal deterministic best-response policies supported on
  `admissible i s` via `GeneralMDP.exists_optimal_stationary_policy_of_caratheodory`, and exact
  full-history Markov perfection equivalence (`[shapley1953]`, `[maitra1996]`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology Preorder
open scoped BoundedContinuousFunction ENNReal NNReal

namespace OptimizationDynamics

section ProductKernel

/-- Independent product of a finite family of Markov kernels as a Markov kernel into the product
space, constructed via π-λ induction on measurable rectangles. -/
noncomputable def kernelPi {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (κ : ∀ i, Kernel Ω (X i)) [∀ i, IsMarkovKernel (κ i)] : Kernel Ω (∀ i, X i) :=
  ⟨fun ω ↦ Measure.pi fun i ↦ κ i ω, by
    refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
    refine MeasurableSpace.induction_on_inter
      (s := {s : Set (∀ i, X i) | ∃ t : ∀ i, Set (X i),
        (∀ i, MeasurableSet (t i)) ∧ s = Set.univ.pi t})
      (by
        change MeasurableSpace.pi = _
        refine le_antisymm ?_ ?_
        · refine iSup_le fun i ↦ ?_
          rintro _ ⟨u, hu, rfl⟩
          classical
          refine MeasurableSpace.measurableSet_generateFrom
            ⟨fun j ↦ if h : j = i then h ▸ u else Set.univ, fun j ↦ ?_, ?_⟩
          · dsimp only
            split_ifs with h
            · subst h; exact hu
            · exact MeasurableSet.univ
          · ext x; simp only [Set.mem_preimage, Set.mem_univ_pi]
            constructor
            · intro hx j; split_ifs with h
              · subst h; exact hx
              · exact Set.mem_univ _
            · intro hx; have := hx i; simpa using this
        · refine MeasurableSpace.generateFrom_le ?_
          rintro _ ⟨t, ht, rfl⟩
          have : Set.univ.pi t = ⋂ i : ι, (fun x : ∀ j, X j ↦ x i) ⁻¹' t i := by
            ext x; simp [Set.mem_pi]
          rw [this]
          exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i (ht i))
      (by
        rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ _
        refine ⟨fun i ↦ t₁ i ∩ t₂ i, fun i ↦ (ht₁ i).inter (ht₂ i), ?_⟩
        ext x; simp [Set.mem_pi, forall_and])
      (by simp only [measure_empty]; exact measurable_const)
      (by
        rintro _ ⟨t, ht, rfl⟩
        have heq : (fun ω ↦ (Measure.pi fun i ↦ κ i ω) (Set.univ.pi t)) =
            fun ω ↦ ∏ i : ι, κ i ω (t i) := funext fun ω ↦ Measure.pi_pi _ _
        rw [heq]
        exact Finset.measurable_prod Finset.univ (fun i _ ↦ (κ i).measurable_coe (ht i)))
      (by
        intro t ht iht
        have heq : (fun ω ↦ (Measure.pi fun i ↦ κ i ω) tᶜ) =
            fun ω ↦ 1 - (Measure.pi fun i ↦ κ i ω) t := funext fun ω ↦ by
          rw [measure_compl ht (measure_ne_top _ _), measure_univ]
        rw [heq]; exact measurable_const.sub iht)
      (by
        intro f hd hf ihf
        have heq : (fun ω ↦ (Measure.pi fun i ↦ κ i ω) (⋃ n, f n)) =
            fun ω ↦ ∑' n, (Measure.pi fun i ↦ κ i ω) (f n) := funext fun ω ↦
          measure_iUnion hd hf
        rw [heq]; exact Measurable.tsum ihf)
      E hE⟩

@[simp] theorem kernelPi_apply {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (κ : ∀ i, Kernel Ω (X i)) [∀ i, IsMarkovKernel (κ i)] (ω : Ω) :
    kernelPi κ ω = Measure.pi fun i ↦ κ i ω := rfl

instance isMarkovKernel_kernelPi {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (κ : ∀ i, Kernel Ω (X i)) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (kernelPi κ) :=
  ⟨fun ω ↦ by rw [kernelPi_apply]; infer_instance⟩

/-- Finite product of Effros-measurable correspondences into second-countable spaces is
Effros-measurable (via countable basis boxes). -/
theorem isEffrosMeasurable_pi {ι Z : Type*} [Finite ι] [MeasurableSpace Z]
    {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, SecondCountableTopology (X i)]
    {M : ∀ i, Z → Set (X i)} (hM : ∀ i, Correspondence.IsEffrosMeasurable (M i)) :
    Correspondence.IsEffrosMeasurable (fun z ↦ Set.univ.pi fun i ↦ M i z) := by
  classical
  have := Fintype.ofFinite ι
  intro U hU
  let B := {b : ∀ i, Set (X i) //
    (∀ i, b i ∈ TopologicalSpace.countableBasis (X i)) ∧ Set.univ.pi b ⊆ U}
  have hcnt : Countable B := by
    have : ∀ i, Countable (TopologicalSpace.countableBasis (X i)) := fun i ↦
      (TopologicalSpace.countable_countableBasis (X i)).to_subtype
    exact Function.Injective.countable
      (f := fun b : B ↦ fun i ↦ (⟨b.1 i, b.2.1 i⟩ : TopologicalSpace.countableBasis (X i)))
      fun b₁ b₂ h ↦ Subtype.ext <| funext fun i ↦ congrArg Subtype.val (congrFun h i)
  have hU_eq : U = ⋃ b : B, Set.univ.pi b.1 := by
    refine le_antisymm ?_ (iUnion_subset fun b ↦ b.2.2)
    intro x hx
    obtain ⟨I, t, ht_open, hsub⟩ := isOpen_pi_iff.mp hU x hx
    have hbox : ∀ i : ι, ∃ s ∈ TopologicalSpace.countableBasis (X i),
        x i ∈ s ∧ s ⊆ (if i ∈ I then t i else Set.univ) := fun i ↦ by
      have ho : IsOpen (if i ∈ I then t i else Set.univ) := by
        split_ifs with hi
        · exact (ht_open i hi).1
        · exact isOpen_univ
      have hxi : x i ∈ (if i ∈ I then t i else Set.univ) := by
        split_ifs with hi
        · exact (ht_open i hi).2
        · exact Set.mem_univ _
      exact (TopologicalSpace.isBasis_countableBasis (X i)).exists_subset_of_mem_open hxi ho
    choose s hs_mem hxs hs_sub using hbox
    refine mem_iUnion.mpr ⟨⟨s, hs_mem, fun y hy ↦ hsub fun i hi ↦ ?_⟩,
      fun i _ ↦ hxs i⟩
    have := hs_sub i (hy i (Set.mem_univ i))
    simpa [hi] using (show i ∈ I → y i ∈ t i from fun h ↦ by simpa [h] using this) hi
  have hset_eq : {z | ((Set.univ.pi fun i ↦ M i z) ∩ U).Nonempty} =
      ⋃ b : B, ⋂ i : ι, {z | (M i z ∩ b.1 i).Nonempty} := by
    ext z
    simp only [mem_ofPred_eq, hU_eq, Set.inter_iUnion, Set.nonempty_iUnion,
      mem_iUnion, mem_iInter]
    refine exists_congr fun b ↦ ?_
    constructor
    · rintro ⟨x, hxM, hxb⟩ i
      exact ⟨x i, hxM i (Set.mem_univ i), hxb i (Set.mem_univ i)⟩
    · intro h
      choose x hxM hxb using h
      exact ⟨x, fun i _ ↦ hxM i, fun i _ ↦ hxb i⟩
  rw [hset_eq]
  refine MeasurableSet.iUnion fun b ↦ MeasurableSet.iInter fun i ↦ ?_
  exact hM i (b.1 i) (TopologicalSpace.isOpen_of_mem_countableBasis (b.2.1 i))

/-- Integral of a measurable function against `Measure.pi` with coordinate `i` replaced by a Dirac
mass equals the integral with coordinate `i` pinned via `Function.update`. -/
private lemma integral_pi_update_dirac {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) (x : X i) (g : (∀ j, X j) → ℝ) (hg_m : Measurable g) :
    ∫ a, g a ∂Measure.pi (Function.update μ i (Measure.dirac x)) =
      ∫ a, g (Function.update a i x) ∂Measure.pi μ := by
  classical
  let ν := Measure.pi (Function.update μ i (Measure.dirac x))
  have hm_upd : Measurable (fun a : ∀ j, X j ↦ Function.update a i x) :=
    measurable_pi_iff.mpr fun j ↦ by
      by_cases h : j = i
      · subst h; simp only [Function.update_self]; exact measurable_const
      · simp only [Function.update_of_ne h]; exact measurable_pi_apply j
  have hmap : (Measure.pi μ).map (fun a : ∀ j, X j ↦ Function.update a i x) = ν := by
    have : ∀ j, IsProbabilityMeasure (Function.update μ i (Measure.dirac x) j) := fun j ↦ by
      by_cases h : j = i
      · subst h; simp [Measure.dirac.isProbabilityMeasure]
      · rw [Function.update_of_ne h]; infer_instance
    dsimp only [ν]
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hm_upd (MeasurableSet.univ_pi hs)]
    have hpre : (fun a : ∀ j, X j ↦ Function.update a i x) ⁻¹' Set.univ.pi s =
        Set.univ.pi (Function.update s i (if x ∈ s i then Set.univ else ∅)) := by
      ext a; simp only [Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro ha j; by_cases h : j = i
        · subst h; simp [show x ∈ s j by simpa using ha j]
        · simpa only [Function.update_of_ne h] using ha j
      · intro ha j; by_cases h : j = i
        · subst h; have hj := ha j; simp only [Function.update_self] at hj ⊢
          by_cases hx : x ∈ s j
          · exact hx
          · simp [hx] at hj
        · simpa only [Function.update_of_ne h] using ha j
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases h : j = i
    · subst h; by_cases hx : x ∈ s j
      · simp [hx, measure_univ, Measure.dirac_apply' x (hs j)]
      · simp [hx, Measure.dirac_apply' x (hs j)]
    · simp [Function.update_of_ne h]
  change ∫ a, g a ∂ν = _
  rw [← hmap, integral_map hm_upd.aemeasurable hg_m.aestronglyMeasurable]

end ProductKernel

/-- A general discounted multi-player stochastic game on an **arbitrary measurable state space
`S`** (no topology assumed), finite player set `ι`, **state-dependent compact metric Borel
admissible action spaces `A i`**, and **individual player discounts `discount i < 1`**. Each player
minimizes their own expected discounted cost. -/
structure GeneralMarkovGame (ι S : Type*) (A : ι → Type*) [Fintype ι] [DecidableEq ι]
    [MeasurableSpace S]
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)] where
  /-- Shared controlled Markov transition kernel. -/
  transition : Kernel (S × (∀ i, A i)) S
  /-- The shared transition kernel is a Markov kernel. -/
  isMarkov_transition : IsMarkovKernel transition := by infer_instance
  /-- State-dependent admissible action set for each player `i`. -/
  admissible : ∀ i, S → Set (A i)
  /-- Every admissible fiber is compact. -/
  isCompact_admissible : ∀ i s, IsCompact (admissible i s)
  /-- Every admissible fiber is nonempty. -/
  nonempty_admissible : ∀ i s, (admissible i s).Nonempty
  /-- Every player's admissible correspondence is Effros-measurable. -/
  isEffrosMeasurable_admissible : ∀ i, Correspondence.IsEffrosMeasurable (admissible i)
  /-- Agent-specific bounded jointly measurable stage cost. -/
  cost : ι → S → (∀ i, A i) → ℝ
  /-- Joint measurability of each player's cost. -/
  measurable_cost : ∀ i, Measurable (Function.uncurry (cost i))
  /-- Uniform bound on each player's cost. -/
  bounded_cost : ∀ i, ∃ C : ℝ, ∀ s a, |cost i s a| ≤ C
  /-- Continuity of each player's cost in the joint action (Carathéodory). -/
  continuous_cost_right : ∀ i s, Continuous (cost i s)
  /-- Setwise continuity of the shared transition kernel in the joint action. -/
  setwiseContinuous_transition : ∀ (v : BoundedMeasurable S) (s : S),
    Continuous (fun a : ∀ i, A i ↦ ∫ s', v s' ∂transition (s, a))
  /-- Player-specific discount factor. -/
  discount : ι → NNReal
  /-- Strict discounting for every player. -/
  discount_lt_one : ∀ i, discount i < 1

attribute [instance] GeneralMarkovGame.isMarkov_transition

namespace GeneralMarkovGame

variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace S]
  [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
  [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]

/-- Two-player action family pairing player `0`'s actions `A₀` and player `1`'s actions `B₀`. -/
def ZeroSumAction.{u} (A₀ B₀ : Type u) : Fin 2 → Type u
  | 0 => A₀
  | 1 => B₀

section ZeroSumActionInstances
universe u
variable {A₀ B₀ : Type u}

instance [MetricSpace A₀] [MetricSpace B₀] (i : Fin 2) :
    MetricSpace (ZeroSumAction A₀ B₀ i) :=
  match i with
  | 0 => inferInstanceAs (MetricSpace A₀)
  | 1 => inferInstanceAs (MetricSpace B₀)

instance [MetricSpace A₀] [MetricSpace B₀] [CompactSpace A₀] [CompactSpace B₀] (i : Fin 2) :
    CompactSpace (ZeroSumAction A₀ B₀ i) :=
  match i with
  | 0 => inferInstanceAs (CompactSpace A₀)
  | 1 => inferInstanceAs (CompactSpace B₀)

instance [MeasurableSpace A₀] [MeasurableSpace B₀] (i : Fin 2) :
    MeasurableSpace (ZeroSumAction A₀ B₀ i) :=
  match i with
  | 0 => inferInstanceAs (MeasurableSpace A₀)
  | 1 => inferInstanceAs (MeasurableSpace B₀)

instance [MetricSpace A₀] [MeasurableSpace A₀] [BorelSpace A₀]
    [MetricSpace B₀] [MeasurableSpace B₀] [BorelSpace B₀] (i : Fin 2) :
    BorelSpace (ZeroSumAction A₀ B₀ i) :=
  match i with
  | 0 => inferInstanceAs (BorelSpace A₀)
  | 1 => inferInstanceAs (BorelSpace B₀)

instance [Nonempty A₀] [Nonempty B₀] (i : Fin 2) :
    Nonempty (ZeroSumAction A₀ B₀ i) :=
  match i with
  | 0 => inferInstanceAs (Nonempty A₀)
  | 1 => inferInstanceAs (Nonempty B₀)

end ZeroSumActionInstances

/-- Embed a two-player `GeneralZeroSumGame` as a `GeneralMarkovGame` on `ι = Fin 2` with
opposite costs `c` and `-c` and common discount `G.jointModel.discount`. -/
noncomputable def ofZeroSum.{u₀, u₁} {S₀ : Type u₀} {A₀ B₀ : Type u₁} [MeasurableSpace S₀]
    [MetricSpace A₀] [CompactSpace A₀] [MeasurableSpace A₀] [BorelSpace A₀] [Nonempty A₀]
    [MetricSpace B₀] [CompactSpace B₀] [MeasurableSpace B₀] [BorelSpace B₀] [Nonempty B₀]
    (G : GeneralZeroSumGame S₀ A₀ B₀) :
    GeneralMarkovGame (Fin 2) S₀ (ZeroSumAction A₀ B₀) where
  transition := G.jointModel.transition.comap
    (fun p : S₀ × (∀ i : Fin 2, ZeroSumAction A₀ B₀ i) ↦ (p.1, (p.2 0, p.2 1)))
    (measurable_fst.prodMk
      ((measurable_pi_apply (0 : Fin 2)).comp measurable_snd
        |>.prodMk ((measurable_pi_apply (1 : Fin 2)).comp measurable_snd)))
  isMarkov_transition := inferInstance
  admissible _ _ := Set.univ
  isCompact_admissible _ _ := isCompact_univ
  nonempty_admissible _ _ := Set.univ_nonempty
  isEffrosMeasurable_admissible _ := Correspondence.isEffrosMeasurable_const Set.univ
  cost i s a := match i with
    | 0 => G.jointModel.cost s (a 0, a 1)
    | 1 => -G.jointModel.cost s (a 0, a 1)
  measurable_cost i := by
    have hp : Measurable (fun p : S₀ × (∀ j : Fin 2, ZeroSumAction A₀ B₀ j) ↦
        (p.1, (p.2 0, p.2 1))) :=
      measurable_fst.prodMk
        ((measurable_pi_apply (0 : Fin 2)).comp measurable_snd
          |>.prodMk ((measurable_pi_apply (1 : Fin 2)).comp measurable_snd))
    fin_cases i
    · exact G.jointModel.measurable_cost.comp hp
    · exact (G.jointModel.measurable_cost.comp hp).neg
  bounded_cost i := by
    obtain ⟨C, hC⟩ := G.jointModel.bounded_cost
    fin_cases i
    · exact ⟨C, fun s a ↦ hC s (a 0, a 1)⟩
    · exact ⟨C, fun s a ↦ by simpa only [abs_neg] using hC s (a 0, a 1)⟩
  continuous_cost_right i s := by
    have hp : Continuous (fun a : ∀ j : Fin 2, ZeroSumAction A₀ B₀ j ↦ (a 0, a 1)) :=
      (continuous_apply (0 : Fin 2)).prodMk (continuous_apply (1 : Fin 2))
    fin_cases i
    · exact (G.continuous_cost_right s).comp hp
    · exact ((G.continuous_cost_right s).comp hp).neg
  setwiseContinuous_transition v s := by
    have hp : Continuous (fun a : ∀ j : Fin 2, ZeroSumAction A₀ B₀ j ↦ (a 0, a 1)) :=
      (continuous_apply (0 : Fin 2)).prodMk (continuous_apply (1 : Fin 2))
    exact (G.setwiseContinuous_transition v s).comp hp
  discount _ := G.jointModel.discount
  discount_lt_one _ := G.jointModel.discount_lt_one

variable (G : GeneralMarkovGame ι S A)

/-- Player `i`'s underlying joint-action `GeneralMDP` with product admissible sets (`17.01`). -/
def playerMDP (i : ι) : GeneralMDP S (∀ j, A j) where
  transition := G.transition
  isMarkov_transition := G.isMarkov_transition
  admissible s := Set.univ.pi fun j ↦ G.admissible j s
  isCompact_admissible s := isCompact_univ_pi fun j ↦ G.isCompact_admissible j s
  nonempty_admissible s :=
    ⟨fun j ↦ (G.nonempty_admissible j s).choose,
      fun j _ ↦ (G.nonempty_admissible j s).choose_spec⟩
  isEffrosMeasurable_admissible := isEffrosMeasurable_pi G.isEffrosMeasurable_admissible
  cost := G.cost i
  measurable_cost := G.measurable_cost i
  bounded_cost := G.bounded_cost i
  discount := G.discount i
  discount_lt_one := G.discount_lt_one i

/-- Action-value embedding compatibility between `ofZeroSum G` and `G` (`17.01`). -/
theorem of_zero_sum_action_value_eq.{u₀, u₁} {S₀ : Type u₀} {A₀ B₀ : Type u₁} [MeasurableSpace S₀]
    [MetricSpace A₀] [CompactSpace A₀] [MeasurableSpace A₀] [BorelSpace A₀] [Nonempty A₀]
    [MetricSpace B₀] [CompactSpace B₀] [MeasurableSpace B₀] [BorelSpace B₀] [Nonempty B₀]
    (G₀ : GeneralZeroSumGame S₀ A₀ B₀) (v : S₀ → ℝ) (s : S₀)
    (a : ∀ j : Fin 2, ZeroSumAction A₀ B₀ j) :
    ((ofZeroSum G₀).playerMDP 0).actionValue v s a =
      G₀.jointModel.actionValue v s (a 0, a 1) ∧
    ((ofZeroSum G₀).playerMDP 1).actionValue (-v) s a =
      -G₀.jointModel.actionValue v s (a 0, a 1) := by
  constructor
  · rfl
  · change -G₀.jointModel.cost s (a 0, a 1) +
        (G₀.jointModel.discount : ℝ) * ∫ s', -v s' ∂G₀.jointModel.transition (s, (a 0, a 1)) =
      -(G₀.jointModel.cost s (a 0, a 1) +
        (G₀.jointModel.discount : ℝ) * ∫ s', v s' ∂G₀.jointModel.transition (s, (a 0, a 1)))
    rw [integral_neg]; ring

/-- Compactness of every state's product admissible joint-action fiber (`17.02`). -/
theorem isCompact_joint_admissible (s : S) :
    IsCompact (Set.univ.pi fun j ↦ G.admissible j s) :=
  isCompact_univ_pi fun j ↦ G.isCompact_admissible j s

/-- Continuous one-stage joint action-value map for player `i` at state `s`. -/
noncomputable def stagePayoffCont (i : ι) (v : BoundedMeasurable S) (s : S) :
    C(∀ j, A j, ℝ) :=
  ⟨fun a ↦ (G.playerMDP i).actionValue v s a,
    (G.playerMDP i).continuous_actionValue_right (G.continuous_cost_right i)
      (G.setwiseContinuous_transition) v s⟩

/-- Expected one-stage payoff for player `i` under independent mixed actions
`μ : ∀ j, ProbabilityMeasure (A j)` at state `s` (`17.03`). -/
noncomputable def mixedPlayerPayoff (i : ι) (v : BoundedMeasurable S) (s : S)
    (μ : ∀ j, ProbabilityMeasure (A j)) : ℝ :=
  ∫ a, (G.playerMDP i).actionValue v s a ∂Measure.pi fun j ↦ (μ j : Measure (A j))

/-- **Joint weak-topology continuity of multi-player mixed payoffs (`17.02`, [maitra1996],
[shapley1953]).** For every player `i`, state `s`, and bounded measurable continuation `v`,
`μ ↦ G.mixedPlayerPayoff i v s μ` is jointly continuous on the compact metrizable product space
`∀ j, ProbabilityMeasure (A j)`. This differs from [shapley1953] by working on arbitrary compact
metric Borel action spaces and arbitrary measurable state spaces via
`Game.continuous_integral_pi_probabilityMeasure`. -/
@[main_result, cite maitra1996 "Chapter 4, weak continuity of multi-player stochastic game payoffs"
  (relation := adapted)]
theorem joint_mixed_payoff_continuous (i : ι) (v : BoundedMeasurable S) (s : S) :
    Continuous (fun μ : ∀ j, ProbabilityMeasure (A j) ↦ G.mixedPlayerPayoff i v s μ) :=
  Game.continuous_integral_pi_probabilityMeasure (G.stagePayoffCont i v s)

/-- **Measurability of the statewise joint-action optimal value (`17.02`, [maitra1996],
[shapley1953]).** For every player `i` and bounded measurable continuation `v`, the statewise
minimum over the Effros-measurable compact product fiber `∏ j, G.admissible j s` is
Borel-measurable on the arbitrary measurable state space `S`. This differs from [shapley1953] by
allowing arbitrary measurable state spaces and state-dependent compact metric action spaces. -/
@[main_result, cite maitra1996 "Chapter 4, measurability of state-dependent joint action values"
  (relation := adapted)]
theorem joint_admissible_value_measurable (i : ι) (v : BoundedMeasurable S) :
    Measurable (fun s ↦
      ParametricOptimization.minimumValue
        (fun s' ↦ Set.univ.pi fun j ↦ G.admissible j s')
        (Function.uncurry fun s' a ↦ (G.playerMDP i).actionValue v s' a) s) := by
  have : ∀ j, PolishSpace (A j) := fun j ↦
    have : CompleteSpace (A j) := complete_of_compact
    have : SecondCountableTopology (A j) := inferInstance
    ⟨⟩
  let := fun j ↦ TopologicalSpace.upgradeIsCompletelyMetrizable (A j)
  exact ParametricOptimization.measurable_minimumValue
    (G.playerMDP i).isCompact_admissible
    (G.playerMDP i).nonempty_admissible
    (G.playerMDP i).isEffrosMeasurable_admissible
    ((G.playerMDP i).actionValue_measurable_left v)
    ((G.playerMDP i).continuous_actionValue_right
      (G.continuous_cost_right i) G.setwiseContinuous_transition v)

/-- **Uniform Lipschitz regularity of agent-specific mixed payoffs (`17.03`, [shapley1953],
[maitra1996]).** For every player `i`, state `s`, and mixed profile `μ`, `mixedPlayerPayoff i` is
`(G.discount i)`-Lipschitz in the supremum norm on `BoundedMeasurable S`. This differs from
[shapley1953] by allowing player-specific discount factors, arbitrary measurable state spaces, and
compact metric Borel action spaces. -/
@[main_result, cite maitra1996 "Chapter 4, Bellman regularity for multi-player stochastic games"
  (relation := adapted)]
theorem mixed_player_payoff_lipschitz_in_value (i : ι) (v w : BoundedMeasurable S) (s : S)
    (μ : ∀ j, ProbabilityMeasure (A j)) :
    |G.mixedPlayerPayoff i v s μ - G.mixedPlayerPayoff i w s μ| ≤
      G.discount i * ‖v - w‖ := by
  let ν : Measure (∀ j, A j) := Measure.pi fun j ↦ (μ j : Measure (A j))
  have hiv : Integrable (fun a ↦ (G.playerMDP i).actionValue v s a) ν :=
    (G.stagePayoffCont i v s).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hiw : Integrable (fun a ↦ (G.playerMDP i).actionValue w s a) ν :=
    (G.stagePayoffCont i w s).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsub : G.mixedPlayerPayoff i v s μ - G.mixedPlayerPayoff i w s μ =
      ∫ a, ((G.playerMDP i).actionValue v s a - (G.playerMDP i).actionValue w s a) ∂ν :=
    (integral_sub hiv hiw).symm
  rw [hsub]
  calc |∫ a, ((G.playerMDP i).actionValue v s a - (G.playerMDP i).actionValue w s a) ∂ν|
      = ‖∫ a, ((G.playerMDP i).actionValue v s a - (G.playerMDP i).actionValue w s a) ∂ν‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ a, ‖(G.playerMDP i).actionValue v s a - (G.playerMDP i).actionValue w s a‖ ∂ν :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _, (G.discount i : ℝ) * ‖v - w‖ ∂ν :=
        integral_mono (hiv.sub hiw).norm (integrable_const _) fun a ↦
          (G.playerMDP i).abs_actionValue_sub_le v w s a
    _ = G.discount i * ‖v - w‖ := by simp [ν]

/-- **Uniform bound on agent-specific mixed payoffs (`17.03`, [shapley1953], [maitra1996]).** For
every player `i`, state `s`, and mixed profile `μ`, `|G.mixedPlayerPayoff i v s μ|` is bounded by
`costBound i + discount i * ‖v‖`. This differs from [shapley1953] by holding for arbitrary
measurable state spaces, player-specific discounts, and compact metric Borel action spaces. -/
@[main_result, cite maitra1996 "Chapter 4, boundedness of player-specific expected stage costs"
  (relation := adapted)]
theorem mixed_player_payoff_bounded (i : ι) (v : BoundedMeasurable S) (s : S)
    (μ : ∀ j, ProbabilityMeasure (A j)) :
    |G.mixedPlayerPayoff i v s μ| ≤ (G.playerMDP i).costBound + G.discount i * ‖v‖ := by
  let ν : Measure (∀ j, A j) := Measure.pi fun j ↦ (μ j : Measure (A j))
  have hiv : Integrable (fun a ↦ (G.playerMDP i).actionValue v s a) ν :=
    (G.stagePayoffCont i v s).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc |G.mixedPlayerPayoff i v s μ|
      = ‖∫ a, (G.playerMDP i).actionValue v s a ∂ν‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ a, ‖(G.playerMDP i).actionValue v s a‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ _, ((G.playerMDP i).costBound + G.discount i * ‖v‖) ∂ν :=
        integral_mono hiv.norm (integrable_const _) fun a ↦
          (G.playerMDP i).abs_actionValue_le v s a
    _ = (G.playerMDP i).costBound + G.discount i * ‖v‖ := by simp [ν]

/-! ### Joint policy profiles and Ionescu–Tulcea trajectory measure (`17.04`) -/

/-- Stationary Markov policy profile across all players `ι` (`17.04`). -/
structure StationaryProfile (ι S : Type*) (A : ι → Type*) [MeasurableSpace S]
    [∀ i, MeasurableSpace (A i)] where
  /-- Player `i`'s stationary Markov action kernel given state `s`. -/
  kernel : ∀ i, Kernel S (A i)
  /-- Each player's kernel is a Markov kernel. -/
  isMarkov : ∀ i, IsMarkovKernel (kernel i) := by infer_instance

attribute [instance] StationaryProfile.isMarkov

/-- Joint Markov kernel induced by an independent stationary profile via `kernelPi`. -/
noncomputable def jointStationaryKernel (κ : StationaryProfile ι S A) :
    Kernel S (∀ i, A i) :=
  kernelPi κ.kernel

instance isMarkovKernel_jointStationaryKernel (κ : StationaryProfile ι S A) :
    IsMarkovKernel (jointStationaryKernel κ) := by
  unfold jointStationaryKernel; infer_instance

/-- Player `i`'s Bellman evaluation operator on `BoundedMeasurable S` induced by a stationary
Markov profile `κ`. -/
noncomputable def playerEvalOperator (κ : StationaryProfile ι S A) (i : ι)
    (v : BoundedMeasurable S) : BoundedMeasurable S where
  toFun s := ∫ a, (G.playerMDP i).actionValue v s a ∂jointStationaryKernel κ s
  measurable_toFun := by
    have hm_int : Measurable (fun p : S × (∀ j, A j) ↦ ∫ s', v s' ∂G.transition p) :=
      ((v.stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × (∀ j, A j)))).integral_kernel_prod_right'
          (κ := G.transition)).measurable
    have hq_meas : Measurable (Function.uncurry fun s a ↦ (G.playerMDP i).actionValue v s a) :=
      (G.measurable_cost i).add (hm_int.const_mul _)
    exact (hq_meas.stronglyMeasurable.integral_kernel_prod_right'
      (κ := jointStationaryKernel κ)).measurable
  exists_bound := by
    refine ⟨(G.playerMDP i).costBound + G.discount i * ‖v‖, fun s ↦ ?_⟩
    have hq_int : Integrable (fun a ↦ (G.playerMDP i).actionValue v s a)
        (jointStationaryKernel κ s) :=
      (G.stagePayoffCont i v s).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc |∫ a, (G.playerMDP i).actionValue v s a ∂jointStationaryKernel κ s|
        = ‖∫ a, (G.playerMDP i).actionValue v s a ∂jointStationaryKernel κ s‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ a, ‖(G.playerMDP i).actionValue v s a‖ ∂jointStationaryKernel κ s :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _, ((G.playerMDP i).costBound + G.discount i * ‖v‖) ∂jointStationaryKernel κ s :=
          integral_mono hq_int.norm (integrable_const _) fun a ↦
            (G.playerMDP i).abs_actionValue_le v s a
      _ = (G.playerMDP i).costBound + G.discount i * ‖v‖ := by simp

/-- Player `i`'s Bellman evaluation operator under any stationary profile is a strict
`(G.discount i)`-contraction on `BoundedMeasurable S` (`17.03`). -/
theorem player_value_operator_contracting (κ : StationaryProfile ι S A) (i : ι) :
    ContractingWith (G.discount i) (G.playerEvalOperator κ i) := by
  refine ⟨G.discount_lt_one i, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [dist_eq_norm (a := v) (b := w),
    BoundedMeasurable.dist_le_iff (mul_nonneg (G.discount i).coe_nonneg (norm_nonneg (v - w)))]
  intro s
  let μ : ∀ j, ProbabilityMeasure (A j) :=
    fun j ↦ ⟨κ.kernel j s, (κ.isMarkov j).isProbabilityMeasure s⟩
  exact G.mixed_player_payoff_lipschitz_in_value i v w s μ

/-- Unique bounded measurable stationary evaluation fixed point for player `i` under `κ`. -/
noncomputable def stationaryValue (κ : StationaryProfile ι S A) (i : ι) : BoundedMeasurable S :=
  (G.player_value_operator_contracting κ i).fixedPoint (G.playerEvalOperator κ i)

theorem stationaryValue_fixed (κ : StationaryProfile ι S A) (i : ι) :
    G.playerEvalOperator κ i (G.stationaryValue κ i) = G.stationaryValue κ i :=
  (G.player_value_operator_contracting κ i).fixedPoint_isFixedPt

theorem stationaryValue_unique (κ : StationaryProfile ι S A) (i : ι) {v : BoundedMeasurable S}
    (hv : G.playerEvalOperator κ i v = v) : v = G.stationaryValue κ i :=
  (G.player_value_operator_contracting κ i).fixedPoint_unique hv

/-- Full-history randomized behavioral policy profile across all players `ι` (`17.04`). -/
structure HistoryProfile (ι S : Type*) (A : ι → Type*) [MeasurableSpace S]
    [∀ i, MeasurableSpace (A i)] where
  /-- Initial randomized action kernel for each player given `s₀`. -/
  initial : ∀ i, Kernel S (A i)
  /-- Continuation randomized action kernel given past joint history and current state. -/
  continuation : ∀ (n : ℕ) (i : ι),
    Kernel (ControlledMarkovProcess.StateActionHistory (S := S) (A := ∀ j, A j) n × S) (A i)
  /-- Initial kernels are Markov. -/
  isMarkov_initial : ∀ i, IsMarkovKernel (initial i) := by infer_instance
  /-- Continuation kernels are Markov. -/
  isMarkov_continuation : ∀ n i, IsMarkovKernel (continuation n i) := by infer_instance

attribute [instance] HistoryProfile.isMarkov_initial
attribute [instance] HistoryProfile.isMarkov_continuation

/-- Embed a stationary Markov profile as a full-history behavioral profile. -/
noncomputable def stationaryHistoryProfile (κ : StationaryProfile ι S A) :
    HistoryProfile ι S A where
  initial := κ.kernel
  continuation _ i := (κ.kernel i).comap Prod.snd measurable_snd

/-- Combine player-indexed full-history behavioral strategies into a joint-action
`StateActionPolicy` using `kernelPi`. -/
noncomputable def jointHistoryPolicy (π : HistoryProfile ι S A) :
    ControlledMarkovProcess.StateActionPolicy (S := S) (A := ∀ j, A j) where
  initial := kernelPi π.initial
  continuation n := kernelPi (π.continuation n)

instance isMarkovKernel_jointHistoryPolicy_initial (π : HistoryProfile ι S A) :
    IsMarkovKernel (jointHistoryPolicy π).initial := by
  unfold jointHistoryPolicy; infer_instance

instance isMarkovKernel_jointHistoryPolicy_continuation (π : HistoryProfile ι S A) (n : ℕ) :
    IsMarkovKernel ((jointHistoryPolicy π).continuation n) := by
  have : ∀ i, IsMarkovKernel (π.continuation n i) := π.isMarkov_continuation n
  exact isMarkovKernel_kernelPi (π.continuation n)

/-- Actual Ionescu–Tulcea joint trajectory probability measure induced by `π` and initial
distribution `μ₀` (`17.04`). -/
noncomputable def trajectoryMeasure (π : HistoryProfile ι S A) (μ₀ : Measure S) :
    Measure (ℕ → S × (∀ j, A j)) :=
  ({ transition := G.transition, isMarkov_transition := G.isMarkov_transition } :
    ControlledMarkovProcess S (∀ j, A j)).stateActionTrajectoryMeasure (jointHistoryPolicy π) μ₀

/-- Player `i`'s actual expected discounted return under full-history profile `π` and initial
distribution `μ₀` (`17.04`). -/
noncomputable def playerReturn (π : HistoryProfile ι S A) (i : ι) (μ₀ : Measure S) : ℝ :=
  (G.playerMDP i).discountedReturn (jointHistoryPolicy π) μ₀

/-- **Exact marginal transition identity for the Ionescu–Tulcea joint trajectory measure (`17.04`,
[maitra1996], [shapley1953]).** Under any player-indexed full-history behavioral profile `π` and
initial probability measure `μ₀`, the next-state marginal law equals the transition kernel applied
to the current joint state-action marginal, and the next joint marginal disintegrates through the
independent product kernel `kernelPi (π.continuation n)`. This differs from [shapley1953] by
constructing the actual Ionescu–Tulcea path measure on arbitrary measurable state spaces and
compact metric Borel action spaces. -/
@[main_result, cite maitra1996 "Chapter 4, trajectory law of multi-player stochastic games"
  (relation := adapted)]
theorem trajectory_marginal_transition_identity [Nonempty ι]
    (π : HistoryProfile ι S A) (μ₀ : Measure S) [IsProbabilityMeasure μ₀] (n : ℕ) :
    let i₀ : ι := Classical.arbitrary ι
    let M := G.playerMDP i₀
    (∀ (E : Set S), MeasurableSet E →
      M.stateMarginal (jointHistoryPolicy π) μ₀ (n + 1) E =
        ∫⁻ p, G.transition p E ∂M.jointMarginal (jointHistoryPolicy π) μ₀ n) ∧
    (M.jointMarginal (jointHistoryPolicy π) μ₀ (n + 1) =
      (((M.stateActionTrajectoryMeasure (jointHistoryPolicy π) μ₀).map (frestrictLe n)) ⊗ₘ
        (G.transition.comap
          (fun h : ControlledMarkovProcess.StateActionHistory (S := S) (A := ∀ j, A j) n ↦
            h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
          (measurable_pi_apply (⟨n, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic n))) ⊗ₘ
        kernelPi (π.continuation n)).map fun x ↦ (x.1.2, x.2)) := by
  intro i₀ M
  constructor
  · intro E hE
    rw [M.stateMarginal_succ, Measure.bind_apply hE (Kernel.aemeasurable _)]
    rfl
  · rw [M.jointMarginal_succ]
    ext E hE
    have hf : Measurable (fun x : (ControlledMarkovProcess.StateActionHistory
        (S := S) (A := ∀ j, A j) n × S) × (∀ j, A j) ↦ (x.1.2, x.2)) := by fun_prop
    rw [Measure.bind_apply hE (Kernel.aemeasurable _), Measure.map_apply hf hE,
      Measure.compProd_apply (hf hE),
      Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left (hf hE))]
    refine lintegral_congr fun h ↦ ?_
    rw [ControlledMarkovProcess.stateActionTransition, Kernel.compProd_apply hE,
      ControlledMarkovProcess.stateActionStateTransition_apply]
    rfl

/-- **Stationary profile evaluation equals the unique Bellman fixed point (`17.04`, [shapley1953],
[maitra1996]).** For every Borel-measurable stationary Markov profile `κ`, player `i`, and initial
probability measure `μ₀`, the actual Ionescu–Tulcea expected discounted return equals
`∫ s, G.stationaryValue κ i s ∂μ₀`. This differs from [shapley1953] by holding on arbitrary
measurable state spaces, compact metric Borel action spaces, and player-specific discounts. -/
@[main_result, cite maitra1996 "Chapter 4, Bellman evaluation of stationary Markov profiles"
  (relation := adapted)]
theorem stationary_profile_value_eq_bellman_fixed_point
    (κ : StationaryProfile ι S A) (i : ι) (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    G.playerReturn (stationaryHistoryProfile κ) i μ₀ =
      ∫ s, G.stationaryValue κ i s ∂μ₀ := by
  let π := jointHistoryPolicy (stationaryHistoryProfile κ)
  let M := G.playerMDP i
  let v := G.stationaryValue κ i
  have hm_int : Measurable (fun p : S × (∀ j, A j) ↦ ∫ s', v s' ∂M.transition p) :=
    ((v.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × (∀ j, A j)))).integral_kernel_prod_right'
        (κ := M.transition)).measurable
  have hq_meas : Measurable (Function.uncurry fun s a ↦ M.actionValue v s a) :=
    M.measurable_cost.add (hm_int.const_mul _)
  have hstep (n : ℕ) :
      M.stageCost π μ₀ n +
          M.discount * ∫ ω, v (ω (n + 1)).1 ∂M.stateActionTrajectoryMeasure π μ₀ =
        ∫ ω, v (ω n).1 ∂M.stateActionTrajectoryMeasure π μ₀ := by
    have hq_int : Integrable (fun ω : ℕ → S × (∀ j, A j) ↦ ∫ s', v s' ∂M.transition (ω n))
        (M.stateActionTrajectoryMeasure π μ₀) :=
      Integrable.of_bound (hm_int.comp (measurable_pi_apply n)).aestronglyMeasurable ‖v‖
        (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs] using v.abs_integral_le_norm (M.transition (ω n)))
    have hsum : M.stageCost π μ₀ n +
        M.discount * ∫ ω, v (ω (n + 1)).1 ∂M.stateActionTrajectoryMeasure π μ₀ =
        ∫ p : S × (∀ j, A j), M.actionValue v p.1 p.2 ∂M.jointMarginal π μ₀ n := by
      rw [M.integral_nextState_trajectoryMeasure π μ₀ v n, ← integral_const_mul]
      dsimp only [GeneralMDP.stageCost]
      rw [← integral_add (M.integrable_stageCost π μ₀ n) (hq_int.const_mul _)]
      unfold GeneralMDP.jointMarginal
      exact (integral_map (φ := fun ω : ℕ → S × (∀ j, A j) ↦ ω n)
        (f := Function.uncurry fun s a ↦ M.actionValue v s a)
        (measurable_pi_apply n).aemeasurable hq_meas.aestronglyMeasurable).symm
    have hmap_v : ∫ ω, v (ω n).1 ∂M.stateActionTrajectoryMeasure π μ₀ =
        ∫ s, v s ∂M.stateMarginal π μ₀ n := by
      unfold GeneralMDP.stateMarginal
      exact (integral_map (φ := fun ω : ℕ → S × (∀ j, A j) ↦ (ω n).1)
        (measurable_fst.comp (measurable_pi_apply n)).aemeasurable
        v.stronglyMeasurable.aestronglyMeasurable).symm
    rw [hsum, hmap_v]
    have hQ_int : Integrable (Function.uncurry fun s a ↦ M.actionValue v s a)
        (M.jointMarginal π μ₀ n) :=
      Integrable.of_bound hq_meas.aestronglyMeasurable (M.costBound + M.discount * ‖v‖)
        (Eventually.of_forall fun p ↦ by
          simpa only [Real.norm_eq_abs, Function.uncurry] using M.abs_actionValue_le v p.1 p.2)
    have hjm : M.jointMarginal π μ₀ n = M.stateMarginal π μ₀ n ⊗ₘ jointStationaryKernel κ := by
      have hst : π = GeneralMDP.stationaryPolicy (jointStationaryKernel κ) := by
        cases hπ : π with | mk init cont =>
          have hi : init = jointStationaryKernel κ := by
            have := congrArg ControlledMarkovProcess.StateActionPolicy.initial hπ
            exact this.symm
          have hc : cont = fun _ ↦ (jointStationaryKernel κ).comap Prod.snd measurable_snd := by
            funext k; apply Kernel.ext; intro p
            have hk := congrArg (fun q ↦ q.continuation k p) hπ
            dsimp only at hk
            rw [← hk]
            simp only [jointStationaryKernel, kernelPi_apply, Kernel.comap_apply]
            rfl
          rw [hi, hc]; rfl
      have hcongr : ∀ (p₁ p₂ : ControlledMarkovProcess.StateActionPolicy)
          [IsMarkovKernel p₁.initial] [∀ k, IsMarkovKernel (p₁.continuation k)]
          [IsMarkovKernel p₂.initial] [∀ k, IsMarkovKernel (p₂.continuation k)],
          p₁ = p₂ →
            M.jointMarginal p₁ μ₀ n = M.jointMarginal p₂ μ₀ n ∧
            M.stateMarginal p₁ μ₀ n = M.stateMarginal p₂ μ₀ n := by
        rintro _ _ _ _ _ _ rfl; exact ⟨rfl, rfl⟩
      obtain ⟨hj, hs⟩ := hcongr π (GeneralMDP.stationaryPolicy (jointStationaryKernel κ)) hst
      rw [hj, hs]
      exact M.jointMarginal_stationary_eq_compProd (μ := μ₀) (jointStationaryKernel κ) n
    rw [hjm]
    have hQ_cp : Integrable (fun p : S × (∀ j, A j) ↦ M.actionValue v p.1 p.2)
        (M.stateMarginal π μ₀ n ⊗ₘ jointStationaryKernel κ) := by rwa [← hjm]
    rw [Measure.integral_compProd hQ_cp]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    exact congrFun (congrArg DFunLike.coe (G.stationaryValue_fixed κ i)) s
  have htele (N : ℕ) :
      ∑ n ∈ Finset.range N, (M.discount : ℝ) ^ n * M.stageCost π μ₀ n =
        ∫ ω, v (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ₀ -
          (M.discount : ℝ) ^ N * ∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ₀ := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hn := congrArg ((M.discount : ℝ) ^ N * ·) (hstep N)
      rw [Finset.sum_range_succ, pow_succ]; linarith
  have h0 : ∫ ω, v (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ₀ = ∫ s, v s ∂μ₀ := by
    conv_rhs => rw [← M.stateMarginal_zero π μ₀]
    unfold GeneralMDP.stateMarginal
    exact (integral_map (φ := fun ω : ℕ → S × (∀ j, A j) ↦ (ω 0).1)
      (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable
      v.stronglyMeasurable.aestronglyMeasurable).symm
  have hrem : Tendsto (fun N : ℕ ↦ (M.discount : ℝ) ^ N *
      ∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ₀) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_)
      (by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one M.discount_nonneg
          M.discount_lt_one_real).mul_const ‖v‖)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg N)]
    have hbd : |∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ₀| ≤ ‖v‖ := by
      calc |∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ₀|
          = |∫ s, v s ∂M.stateMarginal π μ₀ N| := by
            unfold GeneralMDP.stateMarginal
            rw [integral_map (φ := fun ω : ℕ → S × (∀ j, A j) ↦ (ω N).1)
              (measurable_fst.comp (measurable_pi_apply N)).aemeasurable
              v.stronglyMeasurable.aestronglyMeasurable]
        _ ≤ ‖v‖ := v.abs_integral_le_norm _
    exact mul_le_mul_of_nonneg_left hbd (pow_nonneg M.discount_nonneg N)
  have hlim := (M.summable_discounted_stageCost π μ₀).hasSum.tendsto_sum_nat
  have hlim' : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (M.discount : ℝ) ^ n * M.stageCost π μ₀ n)
      atTop (𝓝 (∫ s, v s ∂μ₀)) := by
    have heq : (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (M.discount : ℝ) ^ n * M.stageCost π μ₀ n) =
        fun N ↦ ∫ s, v s ∂μ₀ - (M.discount : ℝ) ^ N *
          ∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ₀ :=
      funext fun N ↦ by rw [← h0]; exact htele N
    rw [heq]
    simpa only [sub_zero] using tendsto_const_nhds.sub hrem
  exact tendsto_nhds_unique hlim hlim'

/-- Replace player `i`'s strategy in a full-history profile `π` with `τ`. -/
noncomputable def deviateHistory (π : HistoryProfile ι S A) (i : ι)
    (τ_init : Kernel S (A i)) [IsMarkovKernel τ_init]
    (τ_cont : ∀ n, Kernel (ControlledMarkovProcess.StateActionHistory
      (S := S) (A := ∀ j, A j) n × S) (A i))
    [∀ n, IsMarkovKernel (τ_cont n)] : HistoryProfile ι S A where
  initial j := if h : j = i then h ▸ τ_init else π.initial j
  continuation n j := if h : j = i then h ▸ τ_cont n else π.continuation n j
  isMarkov_initial j := by
    by_cases h : j = i
    · subst h; rw [dite_eq_left rfl]; infer_instance
    · rw [dite_eq_right h]; exact π.isMarkov_initial j
  isMarkov_continuation n j := by
    by_cases h : j = i
    · subst h; rw [dite_eq_left rfl]; infer_instance
    · rw [dite_eq_right h]; exact π.isMarkov_continuation n j

/-- Joint action kernel on `S × A i` obtained by freezing opponents at `κ` and fixing player `i`'s
action to `a`. -/
noncomputable def deviationJointKernel (κ : StationaryProfile ι S A) (i : ι) :
    Kernel (S × A i) (∀ j, A j) :=
  let ks : ∀ j, Kernel (S × A i) (A j) := fun j ↦
    if h : j = i then h ▸ Kernel.deterministic Prod.snd measurable_snd
    else (κ.kernel j).comap Prod.fst measurable_fst
  have : ∀ j, IsMarkovKernel (ks j) := fun j ↦ by
    dsimp only [ks]; split_ifs with h
    · subst h; infer_instance
    · infer_instance
  kernelPi ks

instance isMarkovKernel_deviationJointKernel (κ : StationaryProfile ι S A) (i : ι) :
    IsMarkovKernel (deviationJointKernel κ i) := by
  unfold deviationJointKernel; infer_instance

/-- Freezing all opponents `j ≠ i` at a measurable stationary Markov profile `κ` induces a genuine
`GeneralMDP S (A i)` for player `i` (`17.04`). -/
noncomputable def bestResponseMDP (κ : StationaryProfile ι S A) (i : ι) :
    GeneralMDP S (A i) where
  transition := G.transition ∘ₖ
    ((Kernel.deterministic Prod.fst measurable_fst).prod (deviationJointKernel κ i))
  isMarkov_transition := inferInstance
  admissible := G.admissible i
  isCompact_admissible := G.isCompact_admissible i
  nonempty_admissible := G.nonempty_admissible i
  isEffrosMeasurable_admissible := G.isEffrosMeasurable_admissible i
  cost s a := ∫ a_all, G.cost i s a_all ∂deviationJointKernel κ i (s, a)
  measurable_cost := by
    have hm : Measurable (fun p : (S × A i) × (∀ j, A j) ↦ G.cost i p.1.1 p.2) :=
      (G.measurable_cost i).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact (hm.stronglyMeasurable.integral_kernel_prod_right'
      (κ := deviationJointKernel κ i)).measurable
  bounded_cost := by
    obtain ⟨C, hC⟩ := G.bounded_cost i
    refine ⟨max C 0, fun s a ↦ ?_⟩
    have hi : Integrable (fun a_all ↦ G.cost i s a_all) (deviationJointKernel κ i (s, a)) :=
      (G.continuous_cost_right i s).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc |∫ a_all, G.cost i s a_all ∂deviationJointKernel κ i (s, a)|
        = ‖∫ a_all, G.cost i s a_all ∂deviationJointKernel κ i (s, a)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ a_all, ‖G.cost i s a_all‖ ∂deviationJointKernel κ i (s, a) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _, max C 0 ∂deviationJointKernel κ i (s, a) :=
          integral_mono hi.norm (integrable_const _) fun a_all ↦
            (Real.norm_eq_abs _ ▸ hC s a_all).trans (le_max_left C 0)
      _ = max C 0 := by simp
  discount := G.discount i
  discount_lt_one := G.discount_lt_one i

omit [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)] [∀ i, BorelSpace (A i)]
  [∀ i, Nonempty (A i)] in
private lemma deviationJointKernel_apply (κ : StationaryProfile ι S A) (i : ι) (s : S) (a : A i) :
    deviationJointKernel κ i (s, a) =
      Measure.pi (Function.update (fun j ↦ κ.kernel j s) i (Measure.dirac a)) := by
  dsimp only [deviationJointKernel]
  rw [kernelPi_apply]
  congr 1; funext j
  by_cases h : j = i
  · subst h; rw [dite_eq_left rfl, Function.update_self, Kernel.deterministic_apply]
  · rw [dite_eq_right h, Function.update_of_ne h, Kernel.comap_apply]

private lemma bestResponseMDP_actionValue_eq (κ : StationaryProfile ι S A) (i : ι)
    (v : BoundedMeasurable S) (s : S) (a : A i) :
    (G.bestResponseMDP κ i).actionValue v s a =
      ∫ b, (G.playerMDP i).actionValue v s (Function.update b i a)
        ∂jointStationaryKernel κ s := by
  have hpi := deviationJointKernel_apply κ i s a
  have hm_cost : Measurable (G.cost i s) := (G.continuous_cost_right i s).measurable
  have hm_int : Measurable (fun b : ∀ j, A j ↦ ∫ s', v s' ∂G.transition (s, b)) :=
    (G.setwiseContinuous_transition v s).measurable
  have hm_q : Measurable (fun b : ∀ j, A j ↦ (G.playerMDP i).actionValue v s b) :=
    hm_cost.add (hm_int.const_mul _)
  have htr : ∫ s', v s' ∂(G.bestResponseMDP κ i).transition (s, a) =
      ∫ b, (∫ s', v s' ∂G.transition (s, b)) ∂deviationJointKernel κ i (s, a) := by
    let η := (Kernel.deterministic (Prod.fst : S × A i → S) measurable_fst).prod
      (deviationJointKernel κ i)
    have hprod : η (s, a) = (Measure.dirac s).prod (deviationJointKernel κ i (s, a)) := by
      dsimp only [η]; rw [Kernel.prod_apply, Kernel.deterministic_apply]
    have hbind : (G.bestResponseMDP κ i).transition (s, a) =
        (η (s, a) ⊗ₘ G.transition).map Prod.snd := by
      ext E hE
      dsimp only [bestResponseMDP]
      rw [Kernel.comp_apply, Measure.bind_apply hE (Kernel.aemeasurable _),
        Measure.map_apply measurable_snd hE, Measure.compProd_apply (measurable_snd hE)]
      rfl
    have hbi : Integrable (fun p : (S × (∀ j, A j)) × S ↦ v p.2) (η (s, a) ⊗ₘ G.transition) :=
      Integrable.of_bound (v.measurable.comp measurable_snd).aestronglyMeasurable ‖v‖
        (Eventually.of_forall fun p ↦ by
          simpa only [Real.norm_eq_abs] using v.abs_apply_le_norm _)
    rw [hbind, integral_map measurable_snd.aemeasurable v.stronglyMeasurable.aestronglyMeasurable,
      Measure.integral_compProd hbi, hprod]
    have hsm_tr : StronglyMeasurable (fun p : S × (∀ j, A j) ↦ ∫ s', v s' ∂G.transition p) :=
      (v.stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × (∀ j, A j)))).integral_kernel_prod_right'
          (κ := G.transition)
    have hbi2 : Integrable (fun p : S × (∀ j, A j) ↦ ∫ s', v s' ∂G.transition p)
        ((Measure.dirac s).prod (deviationJointKernel κ i (s, a))) :=
      Integrable.of_bound hsm_tr.aestronglyMeasurable ‖v‖
        (Eventually.of_forall fun p ↦ by
          simpa only [Real.norm_eq_abs] using v.abs_integral_le_norm (G.transition p))
    rw [integral_prod _ hbi2,
      integral_dirac' _ s (hsm_tr.integral_prod_right' (ν := deviationJointKernel κ i (s, a)))]
  have hi_c : Integrable (G.cost i s) (deviationJointKernel κ i (s, a)) :=
    (G.continuous_cost_right i s).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_t : Integrable (fun b ↦ ∫ s', v s' ∂G.transition (s, b))
      (deviationJointKernel κ i (s, a)) :=
    (G.setwiseContinuous_transition v s).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ b, G.cost i s b ∂deviationJointKernel κ i (s, a)) +
      (G.discount i : ℝ) * ∫ s', v s' ∂(G.bestResponseMDP κ i).transition (s, a) = _
  rw [htr, ← integral_const_mul, ← integral_add hi_c (hi_t.const_mul _), hpi]
  exact integral_pi_update_dirac (fun j ↦ κ.kernel j s) i a
    ((G.playerMDP i).actionValue v s) hm_q

/-- Continuity of `bestResponseMDP`'s stage cost in player `i`'s action `a`. -/
theorem continuous_bestResponseMDP_cost_right (κ : StationaryProfile ι S A) (i : ι) (s : S) :
    Continuous ((G.bestResponseMDP κ i).cost s) := by
  have heq : (G.bestResponseMDP κ i).cost s = fun a ↦
      ∫ b, G.cost i s (Function.update b i a) ∂jointStationaryKernel κ s := funext fun a ↦ by
    change ∫ b, G.cost i s b ∂deviationJointKernel κ i (s, a) = _
    rw [deviationJointKernel_apply]
    exact integral_pi_update_dirac (fun j ↦ κ.kernel j s) i a (G.cost i s)
      (G.continuous_cost_right i s).measurable
  rw [heq]
  obtain ⟨C, hC⟩ := G.bounded_cost i
  refine continuous_of_dominated (bound := fun _ ↦ max C 0) ?_ ?_ (integrable_const _) ?_
  · intro a
    exact ((G.continuous_cost_right i s).comp (continuous_pi fun j ↦ by
      by_cases h : j = i
      · subst h; simpa only [Function.update_self] using continuous_const
      · simpa only [Function.update_of_ne h] using continuous_apply j)).aestronglyMeasurable
  · intro a; exact ae_of_all _ fun b ↦ (Real.norm_eq_abs _ ▸ hC s _).trans (le_max_left C 0)
  · exact ae_of_all _ fun b ↦ (G.continuous_cost_right i s).comp (continuous_pi fun j ↦ by
      by_cases h : j = i
      · subst h; simpa only [Function.update_self] using (continuous_id' : Continuous fun a ↦ a)
      · simpa only [Function.update_of_ne h] using continuous_const)

/-- Setwise continuity of `bestResponseMDP`'s transition kernel in player `i`'s action `a`. -/
theorem setwiseContinuous_bestResponseMDP (κ : StationaryProfile ι S A) (i : ι) :
    (G.bestResponseMDP κ i).SetwiseContinuousInAction := by
  intro v s
  have heq : (fun a : A i ↦ ∫ s', v s' ∂(G.bestResponseMDP κ i).transition (s, a)) = fun a ↦
      ∫ b, (∫ s', v s' ∂G.transition (s, Function.update b i a)) ∂jointStationaryKernel κ s :=
    funext fun a ↦ by
      let η := (Kernel.deterministic (Prod.fst : S × A i → S) measurable_fst).prod
        (deviationJointKernel κ i)
      have hprod : η (s, a) = (Measure.dirac s).prod (deviationJointKernel κ i (s, a)) := by
        dsimp only [η]; rw [Kernel.prod_apply, Kernel.deterministic_apply]
      have hbind : (G.bestResponseMDP κ i).transition (s, a) =
          (η (s, a) ⊗ₘ G.transition).map Prod.snd := by
        ext E hE
        dsimp only [bestResponseMDP]
        rw [Kernel.comp_apply, Measure.bind_apply hE (Kernel.aemeasurable _),
          Measure.map_apply measurable_snd hE, Measure.compProd_apply (measurable_snd hE)]
        rfl
      have hbi : Integrable (fun p : (S × (∀ j, A j)) × S ↦ v p.2) (η (s, a) ⊗ₘ G.transition) :=
        Integrable.of_bound (v.measurable.comp measurable_snd).aestronglyMeasurable ‖v‖
          (Eventually.of_forall fun p ↦ by
            simpa only [Real.norm_eq_abs] using v.abs_apply_le_norm _)
      rw [hbind, integral_map measurable_snd.aemeasurable v.stronglyMeasurable.aestronglyMeasurable,
        Measure.integral_compProd hbi, hprod]
      have hsm_tr : StronglyMeasurable (fun p : S × (∀ j, A j) ↦ ∫ s', v s' ∂G.transition p) :=
        (v.stronglyMeasurable.comp_measurable
          (measurable_snd (α := S × (∀ j, A j)))).integral_kernel_prod_right'
            (κ := G.transition)
      have hbi2 : Integrable (fun p : S × (∀ j, A j) ↦ ∫ s', v s' ∂G.transition p)
          ((Measure.dirac s).prod (deviationJointKernel κ i (s, a))) :=
        Integrable.of_bound hsm_tr.aestronglyMeasurable ‖v‖
          (Eventually.of_forall fun p ↦ by
            simpa only [Real.norm_eq_abs] using v.abs_integral_le_norm (G.transition p))
      rw [integral_prod _ hbi2,
        integral_dirac' _ s (hsm_tr.integral_prod_right' (ν := deviationJointKernel κ i (s, a))),
        deviationJointKernel_apply]
      exact integral_pi_update_dirac (fun j ↦ κ.kernel j s) i a
        (fun b ↦ ∫ s', v s' ∂G.transition (s, b))
        (G.setwiseContinuous_transition v s).measurable
  rw [heq]
  refine continuous_of_dominated (bound := fun _ ↦ ‖v‖) ?_ ?_ (integrable_const _) ?_
  · intro a
    exact ((G.setwiseContinuous_transition v s).comp (continuous_pi fun j ↦ by
      by_cases h : j = i
      · subst h; simpa only [Function.update_self] using continuous_const
      · simpa only [Function.update_of_ne h] using continuous_apply j)).aestronglyMeasurable
  · intro a; exact ae_of_all _ fun b ↦
      Real.norm_eq_abs _ ▸ v.abs_integral_le_norm (G.transition (s, Function.update b i a))
  · exact ae_of_all _ fun b ↦ (G.setwiseContinuous_transition v s).comp (continuous_pi fun j ↦ by
      by_cases h : j = i
      · subst h; simpa only [Function.update_self] using (continuous_id' : Continuous fun a ↦ a)
      · simpa only [Function.update_of_ne h] using continuous_const)

/-- Unilateral stationary deviation matches the induced best-response MDP Bellman operator. -/
theorem integral_player_action_value_deviate (κ : StationaryProfile ι S A) (i : ι)
    (σ : Kernel S (A i)) [IsMarkovKernel σ] (v : BoundedMeasurable S) (s : S) :
    ∫ a, (G.playerMDP i).actionValue v s a
        ∂Measure.pi (Function.update (fun j ↦ κ.kernel j s) i (σ s)) =
      ∫ ai, (G.bestResponseMDP κ i).actionValue v s ai ∂σ s := by
  have hpi : Measure.pi (Function.update (fun j ↦ κ.kernel j s) i (σ s)) =
      ((σ s).prod (jointStationaryKernel κ s)).map (fun p ↦ Function.update p.2 i p.1) := by
    have hm_upd : Measurable (fun p : A i × (∀ j, A j) ↦ Function.update p.2 i p.1) :=
      measurable_pi_iff.mpr fun j ↦ by
        by_cases h : j = i
        · subst h; simp only [Function.update_self]; exact measurable_fst
        · simp only [Function.update_of_ne h]; exact (measurable_pi_apply j).comp measurable_snd
    have : ∀ j, IsProbabilityMeasure (Function.update (fun j ↦ κ.kernel j s) i (σ s) j) :=
      fun j ↦ by
        by_cases h : j = i
        · subst h; simp only [Function.update_self]; infer_instance
        · rw [Function.update_of_ne h]; infer_instance
    refine Measure.pi_eq (μ := Function.update (fun j ↦ κ.kernel j s) i (σ s)) fun t ht ↦ ?_
    rw [Measure.map_apply hm_upd (MeasurableSet.univ_pi ht)]
    have hpre : (fun p : A i × (∀ j, A j) ↦ Function.update p.2 i p.1) ⁻¹' Set.univ.pi t =
        t i ×ˢ Set.univ.pi (Function.update t i Set.univ) := by
      ext ⟨ai, b⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      constructor
      · intro h
        refine ⟨by simpa only [Function.update_self] using h i, fun j ↦ ?_⟩
        by_cases hj : j = i
        · subst hj; simp
        · simpa only [Function.update_of_ne hj] using h j
      · rintro ⟨hi, hb⟩ j
        by_cases hj : j = i
        · subst hj; simpa only [Function.update_self] using hi
        · simpa only [Function.update_of_ne hj] using hb j
    rw [hpre, Measure.prod_prod]
    dsimp only [jointStationaryKernel]
    rw [kernelPi_apply, Measure.pi_pi]
    have hsplit : (∏ j : ι, κ.kernel j s (Function.update t i Set.univ j)) =
        ∏ j ∈ Finset.univ.erase i, κ.kernel j s (t j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Function.update_self, measure_univ, one_mul]
      exact Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hsplit, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hm_upd : Measurable (fun p : A i × (∀ j, A j) ↦ Function.update p.2 i p.1) :=
    measurable_pi_iff.mpr fun j ↦ by
      by_cases h : j = i
      · subst h; simp only [Function.update_self]; exact measurable_fst
      · simp only [Function.update_of_ne h]; exact (measurable_pi_apply j).comp measurable_snd
  rw [hpi, integral_map (f := fun a : ∀ j, A j ↦ (G.playerMDP i).actionValue v s a)
    hm_upd.aemeasurable (G.stagePayoffCont i v s).continuous.measurable.aestronglyMeasurable]
  have hint : Integrable (fun p : A i × (∀ j, A j) ↦
      (G.playerMDP i).actionValue v s (Function.update p.2 i p.1))
      ((σ s).prod (jointStationaryKernel κ s)) :=
    ((G.stagePayoffCont i v s).continuous.comp (continuous_pi fun j ↦ by
      by_cases h : j = i
      · subst h; simpa only [Function.update_self] using continuous_fst
      · simp only [Function.update_of_ne h]
        exact (continuous_apply j).comp continuous_snd)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hint]
  exact integral_congr_ae (ae_of_all _ fun ai ↦
    (G.bestResponseMDP_actionValue_eq κ i v s ai).symm)

/-- Lower bound for any admissible full-history deviation of player `i` against stationary
opponents `κ`, using the optimal Bellman value of `bestResponseMDP κ i`. -/
private lemma optimalValue_bestResponse_le_deviate_return (κ : StationaryProfile ι S A) (i : ι)
    (τ_init : Kernel S (A i)) [IsMarkovKernel τ_init]
    (τ_cont : ∀ n, Kernel (ControlledMarkovProcess.StateActionHistory
      (S := S) (A := ∀ j, A j) n × S) (A i))
    [∀ n, IsMarkovKernel (τ_cont n)]
    (hinit : ∀ s, τ_init s (G.admissible i s) = 1)
    (hcont : ∀ n hs, τ_cont n hs (G.admissible i hs.2) = 1)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    let vstar := (G.bestResponseMDP κ i).optimalValueBM
      (G.continuous_bestResponseMDP_cost_right κ i) (G.setwiseContinuous_bestResponseMDP κ i)
    ∫ s, vstar s ∂μ₀ ≤
      G.playerReturn (deviateHistory (stationaryHistoryProfile κ) i τ_init τ_cont) i μ₀ := by
  intro vstar
  let π := jointHistoryPolicy (deviateHistory (stationaryHistoryProfile κ) i τ_init τ_cont)
  let M := G.playerMDP i
  have hfix : ∀ s, (G.bestResponseMDP κ i).bellmanFun vstar s = vstar s := fun s ↦
    congrArg (fun g : BoundedMeasurable S ↦ g s)
      ((G.bestResponseMDP κ i).optimalValueBM_fixed
        (G.continuous_bestResponseMDP_cost_right κ i) (G.setwiseContinuous_bestResponseMDP κ i))
  have hbell_le : ∀ s ai, ai ∈ G.admissible i s →
      vstar s ≤ (G.bestResponseMDP κ i).actionValue vstar s ai := fun s ai hai ↦ by
    rw [← hfix s]
    exact csInf_le (((G.bestResponseMDP κ i).isCompact_admissible s).image_of_continuousOn
      ((G.bestResponseMDP κ i).continuous_actionValue_right
        (G.continuous_bestResponseMDP_cost_right κ i)
        (G.setwiseContinuous_bestResponseMDP κ i) vstar s).continuousOn).bddBelow
      ⟨ai, hai, rfl⟩
  have hdev_ge : ∀ (s : S) (σ : Kernel S (A i)) [IsMarkovKernel σ],
      σ s (G.admissible i s) = 1 →
      vstar s ≤ ∫ a, M.actionValue vstar s a
        ∂Measure.pi (Function.update (fun j ↦ κ.kernel j s) i (σ s)) := fun s σ _ hσ ↦ by
    rw [G.integral_player_action_value_deviate κ i σ vstar s]
    have hcont_br : Continuous ((G.bestResponseMDP κ i).actionValue vstar s) :=
      (G.bestResponseMDP κ i).continuous_actionValue_right
        (G.continuous_bestResponseMDP_cost_right κ i)
        (G.setwiseContinuous_bestResponseMDP κ i) vstar s
    have hae : ∀ᵐ ai ∂σ s, vstar s ≤ (G.bestResponseMDP κ i).actionValue vstar s ai := by
      have hm_adm : MeasurableSet (G.admissible i s) :=
        (G.isCompact_admissible i s).isClosed.measurableSet
      have hae_mem : ∀ᵐ ai ∂σ s, ai ∈ G.admissible i s :=
        ae_iff.mpr (by
          change σ s (G.admissible i s)ᶜ = 0
          rw [measure_compl hm_adm (measure_ne_top _ _), hσ, measure_univ, tsub_self])
      exact hae_mem.mono fun ai hai ↦ hbell_le s ai hai
    calc vstar s = ∫ _, vstar s ∂σ s := by simp
      _ ≤ ∫ ai, (G.bestResponseMDP κ i).actionValue vstar s ai ∂σ s :=
          integral_mono_ae (integrable_const _)
            (hcont_br.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hae
  have hm_int : Measurable (fun p : S × (∀ j, A j) ↦ ∫ s', vstar s' ∂M.transition p) :=
    ((vstar.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × (∀ j, A j)))).integral_kernel_prod_right'
        (κ := M.transition)).measurable
  have hq_meas : Measurable (Function.uncurry fun s a ↦ M.actionValue vstar s a) :=
    M.measurable_cost.add (hm_int.const_mul _)
  have hstep (n : ℕ) :
      ∫ ω, vstar (ω n).1 ∂M.stateActionTrajectoryMeasure π μ₀ ≤
        M.stageCost π μ₀ n +
          M.discount * ∫ ω, vstar (ω (n + 1)).1 ∂M.stateActionTrajectoryMeasure π μ₀ := by
    have hq_int : Integrable (fun ω : ℕ → S × (∀ j, A j) ↦ ∫ s', vstar s' ∂M.transition (ω n))
        (M.stateActionTrajectoryMeasure π μ₀) :=
      Integrable.of_bound (hm_int.comp (measurable_pi_apply n)).aestronglyMeasurable ‖vstar‖
        (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs] using vstar.abs_integral_le_norm (M.transition (ω n)))
    have hsum : M.stageCost π μ₀ n +
        M.discount * ∫ ω, vstar (ω (n + 1)).1 ∂M.stateActionTrajectoryMeasure π μ₀ =
        ∫ p : S × (∀ j, A j), M.actionValue vstar p.1 p.2 ∂M.jointMarginal π μ₀ n := by
      rw [M.integral_nextState_trajectoryMeasure π μ₀ vstar n, ← integral_const_mul]
      dsimp only [GeneralMDP.stageCost]
      rw [← integral_add (M.integrable_stageCost π μ₀ n) (hq_int.const_mul _)]
      unfold GeneralMDP.jointMarginal
      exact (integral_map (φ := fun ω : ℕ → S × (∀ j, A j) ↦ ω n)
        (f := Function.uncurry fun s a ↦ M.actionValue vstar s a)
        (measurable_pi_apply n).aemeasurable hq_meas.aestronglyMeasurable).symm
    have hmap_v : ∫ ω, vstar (ω n).1 ∂M.stateActionTrajectoryMeasure π μ₀ =
        ∫ s, vstar s ∂M.stateMarginal π μ₀ n := by
      unfold GeneralMDP.stateMarginal
      exact (integral_map (φ := fun ω : ℕ → S × (∀ j, A j) ↦ (ω n).1)
        (measurable_fst.comp (measurable_pi_apply n)).aemeasurable
        vstar.stronglyMeasurable.aestronglyMeasurable).symm
    rw [hsum, hmap_v]
    have hQ_int : Integrable (Function.uncurry fun s a ↦ M.actionValue vstar s a)
        (M.jointMarginal π μ₀ n) :=
      Integrable.of_bound hq_meas.aestronglyMeasurable (M.costBound + M.discount * ‖vstar‖)
        (Eventually.of_forall fun p ↦ by
          simpa only [Real.norm_eq_abs, Function.uncurry] using
            M.abs_actionValue_le vstar p.1 p.2)
    cases n with
    | zero =>
      rw [M.jointMarginal_zero, M.stateMarginal_zero,
        ControlledMarkovProcess.initialStateActionLaw]
      have hQ0 : Integrable (fun p : S × (∀ j, A j) ↦ M.actionValue vstar p.1 p.2)
          (μ₀ ⊗ₘ π.initial) := by
        rwa [M.jointMarginal_zero, ControlledMarkovProcess.initialStateActionLaw] at hQ_int
      rw [Measure.integral_compProd hQ0]
      refine integral_mono (vstar.integrable μ₀) hQ0.integral_compProd fun s ↦ ?_
      have hker : π.initial s =
          Measure.pi (Function.update (fun j ↦ κ.kernel j s) i (τ_init s)) := by
        dsimp only [π, jointHistoryPolicy, deviateHistory, stationaryHistoryProfile]
        rw [kernelPi_apply]; congr 1; funext j
        by_cases h : j = i
        · subst h; rw [dite_eq_left rfl, Function.update_self]
        · rw [dite_eq_right h, Function.update_of_ne h]
      rw [hker]; exact hdev_ge s τ_init (hinit s)
    | succ m =>
      have : Nonempty ι := ⟨i⟩
      have hlaw := G.trajectory_marginal_transition_identity
        (deviateHistory (stationaryHistoryProfile κ) i τ_init τ_cont) μ₀ m
      let ρ := (M.stateActionTrajectoryMeasure π μ₀).map (frestrictLe m)
      let kS := G.transition.comap
        (fun h : ControlledMarkovProcess.StateActionHistory (S := S) (A := ∀ j, A j) m ↦
          h ⟨m, Finset.mem_Iic.mpr le_rfl⟩)
        (measurable_pi_apply (⟨m, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic m))
      let μ_hs := ρ ⊗ₘ kS
      have hs_eq : M.stateMarginal π μ₀ (m + 1) = μ_hs.map Prod.snd := by
        rw [M.stateMarginal_succ]; ext E hE
        have hcomp : M.jointMarginal π μ₀ m = ρ.map (fun h ↦ h ⟨m, Finset.mem_Iic.mpr le_rfl⟩) := by
          unfold GeneralMDP.jointMarginal; dsimp only [ρ]
          exact (Measure.map_map (μ := M.stateActionTrajectoryMeasure π μ₀)
            (g := fun h : Finset.Iic m → S × (∀ j, A j) ↦ h ⟨m, Finset.mem_Iic.mpr le_rfl⟩)
            (f := frestrictLe m)
            (measurable_pi_apply (⟨m, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic m))
            (measurable_frestrictLe m)).symm
        rw [hcomp, Measure.bind_apply hE (Kernel.aemeasurable _),
          Measure.map_apply measurable_snd hE, Measure.compProd_apply (measurable_snd hE)]
        change ∫⁻ a, G.transition a E ∂ρ.map (fun h ↦ h ⟨m, Finset.mem_Iic.mpr le_rfl⟩) = _
        rw [lintegral_map (μ := ρ)
            (f := fun p : S × (∀ j, A j) ↦ G.transition p E)
            (g := fun h : Finset.Iic m → S × (∀ j, A j) ↦ h ⟨m, Finset.mem_Iic.mpr le_rfl⟩)
            (G.transition.measurable_coe hE)
            (measurable_pi_apply (⟨m, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic m))]; rfl
      have hj_eq : M.jointMarginal π μ₀ (m + 1) =
          (μ_hs ⊗ₘ π.continuation m).map (fun x ↦ (x.1.2, x.2)) := hlaw.2
      have hf : Measurable (fun x : (ControlledMarkovProcess.StateActionHistory
          (S := S) (A := ∀ j, A j) m × S) × (∀ j, A j) ↦ (x.1.2, x.2)) := by fun_prop
      have hQ_cp : Integrable (fun x : (ControlledMarkovProcess.StateActionHistory
            (S := S) (A := ∀ j, A j) m × S) × (∀ j, A j) ↦
            M.actionValue vstar x.1.2 x.2) (μ_hs ⊗ₘ π.continuation m) :=
        (integrable_map_measure hq_meas.aestronglyMeasurable hf.aemeasurable).mp (by rwa [← hj_eq])
      have hv_hs : Integrable (fun hs : ControlledMarkovProcess.StateActionHistory
            (S := S) (A := ∀ j, A j) m × S ↦ vstar hs.2) μ_hs :=
        Integrable.of_bound (vstar.measurable.comp measurable_snd).aestronglyMeasurable ‖vstar‖
          (Eventually.of_forall fun hs ↦ by
            simpa only [Real.norm_eq_abs] using vstar.abs_apply_le_norm _)
      rw [hj_eq, hs_eq,
        integral_map (f := fun p : S × (∀ j, A j) ↦ M.actionValue vstar p.1 p.2)
          hf.aemeasurable hq_meas.aestronglyMeasurable,
        integral_map measurable_snd.aemeasurable vstar.stronglyMeasurable.aestronglyMeasurable,
        Measure.integral_compProd hQ_cp]
      refine integral_mono hv_hs hQ_cp.integral_compProd fun ⟨h, s⟩ ↦ ?_
      let σ_hs : Kernel S (A i) := Kernel.const S (τ_cont m (h, s))
      have : IsMarkovKernel σ_hs :=
        ⟨fun _ ↦ (inferInstance : IsProbabilityMeasure (τ_cont m (h, s)))⟩
      have hker : π.continuation m (h, s) =
          Measure.pi (Function.update (fun j ↦ κ.kernel j s) i (σ_hs s)) := by
        dsimp only [π, jointHistoryPolicy, deviateHistory, stationaryHistoryProfile, σ_hs]
        rw [kernelPi_apply]; congr 1; funext j
        by_cases hj : j = i
        · subst hj; rw [dite_eq_left rfl, Function.update_self, Kernel.const_apply]
        · rw [dite_eq_right hj, Function.update_of_ne hj, Kernel.comap_apply]
      rw [hker]; exact hdev_ge s σ_hs (by simpa [σ_hs, Kernel.const_apply] using hcont m (h, s))
  have htele (N : ℕ) :
      ∫ ω, vstar (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ₀ -
          (M.discount : ℝ) ^ N * ∫ ω, vstar (ω N).1 ∂M.stateActionTrajectoryMeasure π μ₀ ≤
        ∑ n ∈ Finset.range N, (M.discount : ℝ) ^ n * M.stageCost π μ₀ n := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hn := mul_le_mul_of_nonneg_left (hstep N) (pow_nonneg M.discount_nonneg N)
      rw [Finset.sum_range_succ, pow_succ]; linarith
  have h0 : ∫ ω, vstar (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ₀ = ∫ s, vstar s ∂μ₀ := by
    conv_rhs => rw [← M.stateMarginal_zero π μ₀]
    unfold GeneralMDP.stateMarginal
    exact (integral_map (φ := fun ω : ℕ → S × (∀ j, A j) ↦ (ω 0).1)
      (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable
      vstar.stronglyMeasurable.aestronglyMeasurable).symm
  have hrem : Tendsto (fun N : ℕ ↦ (M.discount : ℝ) ^ N *
      ∫ ω, vstar (ω N).1 ∂M.stateActionTrajectoryMeasure π μ₀) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_)
      (by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one M.discount_nonneg
          M.discount_lt_one_real).mul_const ‖vstar‖)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg N)]
    have hbd : |∫ ω, vstar (ω N).1 ∂M.stateActionTrajectoryMeasure π μ₀| ≤ ‖vstar‖ := by
      calc |∫ ω, vstar (ω N).1 ∂M.stateActionTrajectoryMeasure π μ₀|
          = |∫ s, vstar s ∂M.stateMarginal π μ₀ N| := by
            unfold GeneralMDP.stateMarginal
            rw [integral_map (φ := fun ω : ℕ → S × (∀ j, A j) ↦ (ω N).1)
              (measurable_fst.comp (measurable_pi_apply N)).aemeasurable
              vstar.stronglyMeasurable.aestronglyMeasurable]
        _ ≤ ‖vstar‖ := vstar.abs_integral_le_norm _
    exact mul_le_mul_of_nonneg_left hbd (pow_nonneg M.discount_nonneg N)
  refine le_of_tendsto_of_tendsto
    (by simpa only [sub_zero] using tendsto_const_nhds.sub hrem)
    (M.summable_discounted_stageCost π μ₀).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun N ↦ by rw [← h0]; exact htele N)

/-- **Measurable optimal stationary best response against any stationary opponent profile (`17.04`,
[maitra1996], [shapley1953]).** Freezing all opponents `j ≠ i` at a Borel-measurable stationary
Markov profile `κ`, there exists a Borel-measurable deterministic policy `f : S → A i` supported on
the state-dependent admissible sets `G.admissible i s` whose induced stationary Markov kernel
attains the optimal Bellman value of `bestResponseMDP κ i` and beats every admissible full-history
randomized behavioral deviation of player `i` for every initial probability measure `μ₀`. This
differs from [shapley1953] by working on arbitrary measurable state spaces, state-dependent compact
metric Borel action spaces, and player-specific discounts via
`GeneralMDP.exists_optimal_stationary_policy_of_caratheodory`. -/
@[main_result, cite maitra1996 "Chapter 4, measurable best responses in stochastic games"
  (relation := adapted)]
theorem exists_measurable_best_response_against_stationary
    (κ : StationaryProfile ι S A) (i : ι) :
    ∃ (f : S → A i) (hf : Measurable f),
      (∀ s, f s ∈ G.admissible i s) ∧
      (let vstar := (G.bestResponseMDP κ i).optimalValueBM
          (G.continuous_bestResponseMDP_cost_right κ i) (G.setwiseContinuous_bestResponseMDP κ i)
        let κ' : StationaryProfile ι S A :=
          ⟨fun j ↦ if h : j = i then h ▸ Kernel.deterministic f hf else κ.kernel j,
            fun j ↦ by split_ifs with h
                       · subst h; infer_instance
                       · exact κ.isMarkov j⟩
        G.stationaryValue κ' i = vstar ∧
        (∀ (μ₀ : Measure S) [IsProbabilityMeasure μ₀],
          G.playerReturn (stationaryHistoryProfile κ') i μ₀ = ∫ s, vstar s ∂μ₀) ∧
        (∀ (τ_init : Kernel S (A i)) [IsMarkovKernel τ_init]
            (τ_cont : ∀ n, Kernel (ControlledMarkovProcess.StateActionHistory
              (S := S) (A := ∀ j, A j) n × S) (A i))
            [∀ n, IsMarkovKernel (τ_cont n)],
            (∀ s, τ_init s (G.admissible i s) = 1) →
            (∀ n hs, τ_cont n hs (G.admissible i hs.2) = 1) →
            ∀ (μ₀ : Measure S) [IsProbabilityMeasure μ₀],
              G.playerReturn (stationaryHistoryProfile κ') i μ₀ ≤
                G.playerReturn
                  (deviateHistory (stationaryHistoryProfile κ) i τ_init τ_cont) i μ₀)) := by
  have : PolishSpace (A i) :=
    have : CompleteSpace (A i) := complete_of_compact
    have : SecondCountableTopology (A i) := inferInstance
    ⟨⟩
  let vstar := (G.bestResponseMDP κ i).optimalValueBM
    (G.continuous_bestResponseMDP_cost_right κ i) (G.setwiseContinuous_bestResponseMDP κ i)
  obtain ⟨f, hf, hmem, hbell, -, -⟩ :=
    (G.bestResponseMDP κ i).exists_optimal_stationary_policy_of_caratheodory
      (G.continuous_bestResponseMDP_cost_right κ i) (G.setwiseContinuous_bestResponseMDP κ i)
  let κ' : StationaryProfile ι S A :=
    ⟨fun j ↦ if h : j = i then h ▸ Kernel.deterministic f hf else κ.kernel j,
      fun j ↦ by by_cases h : j = i
                 · subst h; rw [dite_eq_left rfl]; infer_instance
                 · rw [dite_eq_right h]; exact κ.isMarkov j⟩
  have hval_eq : G.stationaryValue κ' i = vstar := by
    symm
    refine G.stationaryValue_unique κ' i ?_
    ext s
    change ∫ a, (G.playerMDP i).actionValue vstar s a
      ∂Measure.pi (fun j ↦ κ'.kernel j s) = vstar s
    have hupd : (fun j ↦ κ'.kernel j s) =
        Function.update (fun j ↦ κ.kernel j s) i (Kernel.deterministic f hf s) := by
      funext j; dsimp only [κ']
      by_cases h : j = i
      · subst h; rw [dite_eq_left rfl, Function.update_self]
      · rw [dite_eq_right h, Function.update_of_ne h]
    rw [hupd, G.integral_player_action_value_deviate κ i (Kernel.deterministic f hf) vstar s,
      Kernel.deterministic_apply, integral_dirac]
    exact hbell s
  refine ⟨f, hf, hmem, hval_eq, fun μ₀ _ ↦ ?_, fun τ_init _ τ_cont _ hinit hcont μ₀ _ ↦ ?_⟩
  · rw [G.stationary_profile_value_eq_bellman_fixed_point κ' i μ₀, hval_eq]
  · rw [G.stationary_profile_value_eq_bellman_fixed_point κ' i μ₀, hval_eq]
    exact G.optimalValue_bestResponse_le_deviate_return κ i τ_init τ_cont hinit hcont μ₀

/-- **Markov perfection equivalence for general measurable multi-player stochastic games (`17.04`,
[shapley1953], [maitra1996]).** A Borel-measurable admissible stationary Markov profile `κ` admits
no improving admissible full-history behavioral unilateral deviation (for any initial probability
measure `μ₀`) if and only if for every player `i`, `G.stationaryValue κ i` equals the optimal
Bellman value of the induced best-response `GeneralMDP`. This differs from [shapley1953] by holding
on arbitrary measurable state spaces, state-dependent compact metric Borel action spaces,
individual discounts, and full-history behavioral deviations. -/
@[main_result, cite maitra1996 "Chapter 4, coupled Bellman characterization of Markov perfection"
  (relation := adapted)]
theorem is_markov_perfect_iff_bellman_best_response_general
    (κ : StationaryProfile ι S A) (hadm : ∀ i s, κ.kernel i s (G.admissible i s) = 1) :
    (∀ (i : ι) (τ_init : Kernel S (A i)) [IsMarkovKernel τ_init]
        (τ_cont : ∀ n, Kernel (ControlledMarkovProcess.StateActionHistory
          (S := S) (A := ∀ j, A j) n × S) (A i))
        [∀ n, IsMarkovKernel (τ_cont n)],
        (∀ s, τ_init s (G.admissible i s) = 1) →
        (∀ n hs, τ_cont n hs (G.admissible i hs.2) = 1) →
        ∀ (μ₀ : Measure S) [IsProbabilityMeasure μ₀],
          G.playerReturn (stationaryHistoryProfile κ) i μ₀ ≤
            G.playerReturn
              (deviateHistory (stationaryHistoryProfile κ) i τ_init τ_cont) i μ₀) ↔
    (∀ i : ι, G.stationaryValue κ i =
      (G.bestResponseMDP κ i).optimalValueBM
        (G.continuous_bestResponseMDP_cost_right κ i)
        (G.setwiseContinuous_bestResponseMDP κ i)) := by
  constructor
  · intro hmpe i
    obtain ⟨f, hf, hmem, hval_eq, hret_eq, -⟩ :=
      G.exists_measurable_best_response_against_stationary κ i
    let vstar := (G.bestResponseMDP κ i).optimalValueBM
      (G.continuous_bestResponseMDP_cost_right κ i) (G.setwiseContinuous_bestResponseMDP κ i)
    ext s
    refine le_antisymm ?_ ?_
    · have hle := hmpe i (Kernel.deterministic f hf)
        (fun _ ↦ (Kernel.deterministic f hf).comap Prod.snd measurable_snd)
        (fun s' ↦ by rw [Kernel.deterministic_apply, Measure.dirac_apply' _
          (G.isCompact_admissible i s').isClosed.measurableSet]; simp [hmem s'])
        (fun n hs ↦ by rw [Kernel.comap_apply, Kernel.deterministic_apply, Measure.dirac_apply' _
          (G.isCompact_admissible i hs.2).isClosed.measurableSet]; simp [hmem hs.2])
        (Measure.dirac s)
      have hdev_eq : deviateHistory (stationaryHistoryProfile κ) i (Kernel.deterministic f hf)
          (fun _ ↦ (Kernel.deterministic f hf).comap Prod.snd measurable_snd) =
          stationaryHistoryProfile
            ⟨fun j ↦ if h : j = i then h ▸ Kernel.deterministic f hf else κ.kernel j,
              fun j ↦ by split_ifs with h
                         · subst h; infer_instance
                         · exact κ.isMarkov j⟩ := by
        dsimp only [deviateHistory, stationaryHistoryProfile]
        congr 1
        · funext n j; split_ifs with hj
          · subst hj; rfl
          · rfl
      rw [hdev_eq, hret_eq (Measure.dirac s),
        G.stationary_profile_value_eq_bellman_fixed_point κ i (Measure.dirac s),
        integral_dirac' _ s (G.stationaryValue κ i).stronglyMeasurable,
        integral_dirac' _ s vstar.stronglyMeasurable] at hle
      exact hle
    · have hge := G.optimalValue_bestResponse_le_deviate_return κ i (κ.kernel i)
        (fun _ ↦ (κ.kernel i).comap Prod.snd measurable_snd)
        (hadm i) (fun _ hs ↦ by rw [Kernel.comap_apply]; exact hadm i hs.2)
        (Measure.dirac s)
      have hself : deviateHistory (stationaryHistoryProfile κ) i (κ.kernel i)
          (fun _ ↦ (κ.kernel i).comap Prod.snd measurable_snd) =
          stationaryHistoryProfile κ := by
        dsimp only [deviateHistory, stationaryHistoryProfile]
        congr 1
        · funext j; split_ifs with hj
          · subst hj; rfl
          · rfl
        · funext n j; split_ifs with hj
          · subst hj; rfl
          · rfl
      dsimp only at hge
      rw [hself, G.stationary_profile_value_eq_bellman_fixed_point κ i (Measure.dirac s),
        integral_dirac' _ s
          ((G.bestResponseMDP κ i).optimalValueBM
            (G.continuous_bestResponseMDP_cost_right κ i)
            (G.setwiseContinuous_bestResponseMDP κ i)).stronglyMeasurable,
        integral_dirac' _ s (G.stationaryValue κ i).stronglyMeasurable] at hge
      exact hge
  · intro hbell i τ_init _ τ_cont _ hinit hcont μ₀ _
    rw [G.stationary_profile_value_eq_bellman_fixed_point κ i μ₀, hbell i]
    exact G.optimalValue_bestResponse_le_deviate_return κ i τ_init τ_cont hinit hcont μ₀

end GeneralMarkovGame

end OptimizationDynamics
