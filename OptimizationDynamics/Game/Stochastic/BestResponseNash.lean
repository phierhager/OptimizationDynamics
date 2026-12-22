/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.GeneralMarkovGame
public import OptimizationDynamics.Game.StaticExistenceInfinite
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableBerge
import OptimizationDynamics.Meta.Provenance

/-!
# Best-response operators, induced MDPs, and policy-space Nash equilibria (`17.10`–`17.12`)

Extends `OptimizationDynamics.Game.Stochastic.GeneralMarkovGame` (without modifying it) to upgrade
roadmap entries `17.10`, `17.11`, and `17.12` from finite state/action spaces to **arbitrary
measurable state spaces `S`**, finite player sets `ι`, **state-dependent compact metric Borel
admissible action spaces `A i`**, and **individual player discounts `discount i < 1`**:

* **`17.10` (General Markov best-response operators & correspondences):**
  - `admissibleProb`: weak-* compact convex set of Borel probability measures supported on
    `G.admissible i s` (via Prokhorov compactness and the Portmanteau theorem).
  - `brValueOperator`, `markov_best_response_operator_contracting`: strict `(discount i)`-
    contraction of the Bellman best-response operator on `BoundedMeasurable S`.
  - `stageBestResponse`, `stage_best_response_compact_convex_nonempty`,
    `stage_best_response_closed_graph_uhc`: nonempty compact weak-dual-convex best-response
    correspondence with closed graph and Berge upper hemicontinuity.
  - `exists_effros_measurable_best_response_kernels`: Effros-measurable optimal action
    correspondence and Borel-measurable deterministic optimal kernel selection via Measurable Berge.
* **`17.11` (Best response as an induced measurable MDP):**
  - `best_response_mdp_action_value_eq`: exact stagewise action-value and stationary evaluation
    agreement between unilateral deviations in `G` and `G.bestResponseMDP κ i`.
  - `best_response_mdp_value_eq_history_deviation_inf`: for every initial law `μ₀`,
    the optimal value of `G.bestResponseMDP κ i` equals the exact (attained) infimum over all
    admissible full-history behavioral unilateral deviations.
* **`17.12` (General policy-space Nash equilibria):**
  - `IsStationaryPolicySpaceNash`, `IsFullHistoryPolicySpaceNash`.
  - `is_policy_space_nash_iff_induced_mdp_optimal`: equivalence between full-history policy-space
    Nash, stationary policy-space Nash, and `μ₀`-integrated / `μ₀`-a.e. optimal value.
  - `markov_perfect_implies_policy_space_nash`: Markov perfection implies policy-space Nash for
    every initial probability law `μ₀`, and Nash for all Dirac laws implies Markov perfection.
  - `policy_space_nash_not_markov_perfect`: concrete 2-state absorbing counterexample where a
    full-history policy-space Nash equilibrium strictly fails Markov perfection off path.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology Preorder
open scoped BoundedContinuousFunction ENNReal NNReal

namespace OptimizationDynamics.GeneralMarkovGame

section GeneralBestResponse

variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace S]
  [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
  [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
  (G : GeneralMarkovGame ι S A)

/-- Borel probability measures on `A i` placing full mass on `G.admissible i s`. -/
def admissibleProb (i : ι) (s : S) : Set (ProbabilityMeasure (A i)) :=
  {μ | (μ : Measure (A i)) (G.admissible i s) = 1}

lemma mem_admissibleProb_iff_compl_zero {i : ι} {s : S} {μ : ProbabilityMeasure (A i)} :
    μ ∈ G.admissibleProb i s ↔ (μ : Measure (A i)) (G.admissible i s)ᶜ = 0 := by
  have hm : MeasurableSet (G.admissible i s) := (G.isCompact_admissible i s).isClosed.measurableSet
  constructor
  · intro h
    rw [measure_compl hm (measure_ne_top _ _), h, measure_univ, tsub_self]
  · intro h
    have h1 := measure_compl hm (measure_ne_top (μ : Measure (A i)) _)
    rw [h, measure_univ] at h1
    exact le_antisymm
      ((measure_mono (subset_univ _)).trans_eq (measure_univ (μ := (μ : Measure (A i))))) (by
      have hsub : (1 : ℝ≥0∞) - (μ : Measure (A i)) (G.admissible i s) = 0 := h1.symm
      exact tsub_eq_zero_iff_le.mp hsub)

/-- `G.admissibleProb i s` is closed in the weak convergence topology (Portmanteau theorem). -/
theorem isClosed_admissibleProb (i : ι) (s : S) : IsClosed (G.admissibleProb i s) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro μ hμ
  rw [Set.mem_compl_iff, G.mem_admissibleProb_iff_compl_zero] at hμ
  have hpos : (0 : ℝ≥0∞) < (μ : Measure (A i)) (G.admissible i s)ᶜ :=
    pos_iff_ne_zero.mpr hμ
  have hopen : IsOpen (G.admissible i s)ᶜ := (G.isCompact_admissible i s).isClosed.isOpen_compl
  by_contra hnot
  let L : Filter (ProbabilityMeasure (A i)) := 𝓝[G.admissibleProb i s] μ
  have : NeBot L := by
    rw [← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff_nhds]
    intro U hU
    by_contra hemp
    exact hnot (Filter.mem_of_superset hU fun ν hνU hνA ↦ hemp ⟨ν, hνU, hνA⟩)
  have htend : Tendsto (id : ProbabilityMeasure (A i) → ProbabilityMeasure (A i)) L (𝓝 μ) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hliminf :=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto htend hopen
  have hev : ∀ᶠ (ν : ProbabilityMeasure (A i)) in L,
      (ν : Measure (A i)) (G.admissible i s)ᶜ = 0 :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun (ν : ProbabilityMeasure (A i)) hν ↦
      G.mem_admissibleProb_iff_compl_zero.mp hν
  have hzero : Filter.liminf (fun ν : ProbabilityMeasure (A i) ↦
      ((ν : Measure (A i)) (G.admissible i s)ᶜ)) L = 0 := by
    have : Filter.liminf (fun ν : ProbabilityMeasure (A i) ↦
        ((ν : Measure (A i)) (G.admissible i s)ᶜ)) L =
        Filter.liminf (fun _ : ProbabilityMeasure (A i) ↦ (0 : ℝ≥0∞)) L :=
      Filter.liminf_congr hev
    rw [this, Filter.liminf_const]
  exact absurd (hliminf.trans_eq hzero) (not_le_of_gt hpos)

/-- `G.admissibleProb i s` is weak-* compact (Prokhorov compactness of `ProbabilityMeasure`). -/
theorem isCompact_admissibleProb (i : ι) (s : S) : IsCompact (G.admissibleProb i s) := by
  have hK : IsCompact (Set.univ : Set (ProbabilityMeasure (A i))) := by
    have : IsCompact (Set.univ : Set (A i)) := isCompact_univ
    exact isCompact_univ
  exact (G.isClosed_admissibleProb i s).isCompact

/-- `G.admissibleProb i s` is nonempty. -/
theorem nonempty_admissibleProb (i : ι) (s : S) : (G.admissibleProb i s).Nonempty := by
  obtain ⟨a, ha⟩ := G.nonempty_admissible i s
  refine ⟨⟨Measure.dirac a, inferInstance⟩, ?_⟩
  change Measure.dirac a (G.admissible i s) = 1
  rw [Measure.dirac_apply' a (G.isCompact_admissible i s).isClosed.measurableSet]
  simp [ha]

/-- Convex mixture of two Borel probability measures. -/
private noncomputable def mixProb {X : Type*} [MeasurableSpace X]
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (ν₁ ν₂ : ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨ENNReal.ofReal a • (ν₁ : Measure X) + ENNReal.ofReal b • (ν₂ : Measure X), ⟨by
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩⟩

private lemma mixProb_mem_admissibleProb {i : ι} {s : S}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {ν₁ ν₂ : ProbabilityMeasure (A i)}
    (h₁ : ν₁ ∈ G.admissibleProb i s) (h₂ : ν₂ ∈ G.admissibleProb i s) :
    mixProb a b ha hb hab ν₁ ν₂ ∈ G.admissibleProb i s := by
  change (ENNReal.ofReal a • (ν₁ : Measure (A i)) +
    ENNReal.ofReal b • (ν₂ : Measure (A i))) (G.admissible i s) = 1
  have h1 : (ν₁ : Measure (A i)) (G.admissible i s) = 1 := h₁
  have h2 : (ν₂ : Measure (A i)) (G.admissible i s) = 1 := h₂
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, h1, h2, mul_one,
    ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]

private lemma probToWeakDual_mixProb {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (ν₁ ν₂ : ProbabilityMeasure X) :
    Game.probToWeakDual (mixProb a b ha hb hab ν₁ ν₂) =
      a • Game.probToWeakDual ν₁ + b • Game.probToWeakDual ν₂ := by
  refine DFunLike.ext _ _ fun f ↦ ?_
  change ∫ x, f x ∂(ENNReal.ofReal a • (ν₁ : Measure X) +
      ENNReal.ofReal b • (ν₂ : Measure X)) =
    a * ∫ x, f x ∂(ν₁ : Measure X) + b * ∫ x, f x ∂(ν₂ : Measure X)
  have h1 : Integrable f (ENNReal.ofReal a • (ν₁ : Measure X)) :=
    (f.integrable (μ := (ν₁ : Measure X))).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal b • (ν₂ : Measure X)) :=
    (f.integrable (μ := (ν₂ : Measure X))).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  simp only [smul_eq_mul]

/-- Unilateral mixed action-value payoff for player `i` choosing `ν` against `μ`. -/
noncomputable def mixedDeviatePayoff (i : ι) (v : BoundedMeasurable S) (s : S)
    (μ : ∀ j, ProbabilityMeasure (A j)) (ν : ProbabilityMeasure (A i)) : ℝ :=
  G.mixedPlayerPayoff i v s (Function.update μ i ν)

/-- Joint weak-topology continuity of `mixedDeviatePayoff` in `(μ, ν)`. -/
theorem continuous_mixedDeviatePayoff (i : ι) (v : BoundedMeasurable S) (s : S) :
    Continuous (fun p : (∀ j, ProbabilityMeasure (A j)) × ProbabilityMeasure (A i) ↦
      G.mixedDeviatePayoff i v s p.1 p.2) := by
  have hupd : Continuous (fun p : (∀ j, ProbabilityMeasure (A j)) × ProbabilityMeasure (A i) ↦
      Function.update p.1 i p.2) :=
    continuous_pi fun j ↦ by
      by_cases h : j = i
      · subst h; simpa only [Function.update_self] using continuous_snd
      · simp only [Function.update_of_ne h]
        exact (continuous_apply j).comp continuous_fst
  exact (G.joint_mixed_payoff_continuous i v s).comp hupd

/-- For a stationary profile `κ`, `mixedDeviatePayoff` equals the integral of the induced
`bestResponseMDP` action value against `ν`. -/
theorem mixedDeviatePayoff_eq_integral_br (κ : StationaryProfile ι S A) (i : ι)
    (v : BoundedMeasurable S) (s : S) (ν : ProbabilityMeasure (A i)) :
    G.mixedDeviatePayoff i v s (fun j ↦ ⟨κ.kernel j s, inferInstance⟩) ν =
      ∫ ai, (G.bestResponseMDP κ i).actionValue v s ai ∂(ν : Measure (A i)) := by
  let σ : Kernel S (A i) := Kernel.const S (ν : Measure (A i))
  have : IsMarkovKernel σ :=
    ⟨fun _ ↦ (inferInstance : IsProbabilityMeasure (ν : Measure (A i)))⟩
  have h := G.integral_player_action_value_deviate κ i σ v s
  have hfun : (fun j ↦ (Function.update (fun j : ι ↦
        (⟨κ.kernel j s, inferInstance⟩ : ProbabilityMeasure (A j))) i ν j : Measure (A j))) =
      Function.update (fun j ↦ κ.kernel j s) i (σ s) := by
    funext j; dsimp only [Function.update]
    split_ifs with hj
    · subst hj; exact (Kernel.const_apply _ _).symm
    · rfl
  change ∫ a, (G.playerMDP i).actionValue v s a
      ∂Measure.pi (fun j ↦ (Function.update (fun j : ι ↦
        (⟨κ.kernel j s, inferInstance⟩ : ProbabilityMeasure (A j))) i ν j :
        Measure (A j))) = _
  rw [hfun, h]; rfl

/-- Affinity of `mixedDeviatePayoff` under convex mixtures of player `i`'s mixed action. -/
private lemma mixedDeviatePayoff_mixProb (i : ι) (v : BoundedMeasurable S) (s : S)
    (μ : ∀ j, ProbabilityMeasure (A j))
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (ν₁ ν₂ : ProbabilityMeasure (A i)) :
    G.mixedDeviatePayoff i v s μ (mixProb a b ha hb hab ν₁ ν₂) =
      a * G.mixedDeviatePayoff i v s μ ν₁ + b * G.mixedDeviatePayoff i v s μ ν₂ := by
  let κ : StationaryProfile ι S A :=
    ⟨fun j ↦ Kernel.const S (μ j : Measure (A j)), fun j ↦ ⟨fun _ ↦ (μ j).2⟩⟩
  have hμ : (fun j ↦ (⟨κ.kernel j s, inferInstance⟩ : ProbabilityMeasure (A j))) = μ := by
    funext j; apply Subtype.ext
    change Kernel.const S (μ j : Measure (A j)) s = (μ j : Measure (A j))
    exact Kernel.const_apply _ _
  have hrewrite : ∀ ν : ProbabilityMeasure (A i),
      G.mixedDeviatePayoff i v s μ ν =
        ∫ ai, (G.bestResponseMDP κ i).actionValue v s ai ∂(ν : Measure (A i)) := fun ν ↦ by
    rw [← hμ]; exact G.mixedDeviatePayoff_eq_integral_br κ i v s ν
  rw [hrewrite, hrewrite, hrewrite]
  let f : A i → ℝ := (G.bestResponseMDP κ i).actionValue v s
  have hcont : Continuous f := (G.bestResponseMDP κ i).continuous_actionValue_right
    (G.continuous_bestResponseMDP_cost_right κ i) (G.setwiseContinuous_bestResponseMDP κ i) v s
  have h1 : Integrable f (ENNReal.ofReal a • (ν₁ : Measure (A i))) :=
    (hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal b • (ν₂ : Measure (A i))) :=
    (hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).smul_measure ENNReal.ofReal_ne_top
  change ∫ ai, f ai ∂(ENNReal.ofReal a • (ν₁ : Measure (A i)) +
      ENNReal.ofReal b • (ν₂ : Measure (A i))) = _
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  simp only [smul_eq_mul]; rfl

/-- Bellman best-response operator for player `i` against stationary opponents `κ` (`17.10`). -/
noncomputable def brValueOperator (κ : StationaryProfile ι S A) (i : ι) :
    BoundedMeasurable S → BoundedMeasurable S :=
  (G.bestResponseMDP κ i).bellmanOperatorBM
    (G.continuous_bestResponseMDP_cost_right κ i) (G.setwiseContinuous_bestResponseMDP κ i)

/-- **Contraction of the Markov best-response operator (`17.10`, [maitra1996]).**
For any stationary opponent profile `κ` and player `i`, `G.brValueOperator κ i` is a strict
`(G.discount i)`-contraction on `BoundedMeasurable S` whose unique fixed point is the optimal
Bellman value of `G.bestResponseMDP κ i`. This differs from [maitra1996] by proving the
contraction directly on `BoundedMeasurable S` for arbitrary measurable state spaces and
state-dependent compact metric Borel admissible action spaces. -/
@[main_result, cite maitra1996 "Chapter 4, Bellman best-response operator contraction"
  (relation := adapted)]
theorem markov_best_response_operator_contracting (κ : StationaryProfile ι S A) (i : ι) :
    ContractingWith (G.discount i) (G.brValueOperator κ i) ∧
    ∃! v : BoundedMeasurable S, G.brValueOperator κ i v = v := by
  have hc : ContractingWith (G.discount i) (G.brValueOperator κ i) :=
    (G.bestResponseMDP κ i).bellmanOperatorBM_contracting
      (G.continuous_bestResponseMDP_cost_right κ i) (G.setwiseContinuous_bestResponseMDP κ i)
  refine ⟨hc, hc.fixedPoint _, hc.fixedPoint_isFixedPt, fun v hv ↦ hc.fixedPoint_unique hv⟩

/-- Stagewise mixed best-response correspondence for player `i` at state `s` (`17.10`). -/
def stageBestResponse (i : ι) (v : BoundedMeasurable S) (s : S)
    (μ : ∀ j, ProbabilityMeasure (A j)) : Set (ProbabilityMeasure (A i)) :=
  {ν ∈ G.admissibleProb i s |
    ∀ ν' ∈ G.admissibleProb i s,
      G.mixedDeviatePayoff i v s μ ν ≤ G.mixedDeviatePayoff i v s μ ν'}

/-- **Nonemptiness, compactness, and weak-dual convexity of stage best responses (`17.10`,
[berge1963], [maitra1996]).** For every player `i`, bounded measurable continuation `v`, state `s`,
and opponent mixed profile `μ`, `G.stageBestResponse i v s μ` is nonempty and compact in
`ProbabilityMeasure (A i)`, and its weak-dual image under `Game.probToWeakDual` is nonempty,
compact, and convex. This differs from [berge1963] by specializing to Prokhorov-compact Borel
probability measures supported on `G.admissible i s`. -/
@[main_result, cite berge1963 "Chapter VI, Section 3, maximum theorem" (relation := adapted)]
theorem stage_best_response_compact_convex_nonempty (i : ι) (v : BoundedMeasurable S) (s : S)
    (μ : ∀ j, ProbabilityMeasure (A j)) :
    (G.stageBestResponse i v s μ).Nonempty ∧
    IsCompact (G.stageBestResponse i v s μ) ∧
    IsCompact (Game.probToWeakDual '' G.stageBestResponse i v s μ) ∧
    Convex ℝ (Game.probToWeakDual '' G.stageBestResponse i v s μ) := by
  have hcont : Continuous (fun ν : ProbabilityMeasure (A i) ↦
      G.mixedDeviatePayoff i v s μ ν) :=
    (G.continuous_mixedDeviatePayoff i v s).comp (continuous_const.prodMk continuous_id)
  have hcomp_adm := G.isCompact_admissibleProb i s
  have hne_adm := G.nonempty_admissibleProb i s
  obtain ⟨ν₀, hν₀_mem, hν₀_min⟩ := hcomp_adm.exists_isMinOn hne_adm hcont.continuousOn
  have hne : (G.stageBestResponse i v s μ).Nonempty :=
    ⟨ν₀, hν₀_mem, fun ν' hν' ↦ hν₀_min hν'⟩
  have hclosed : IsClosed (G.stageBestResponse i v s μ) := by
    have heq : G.stageBestResponse i v s μ =
        G.admissibleProb i s ∩ ⋂ ν' ∈ G.admissibleProb i s,
          {ν | G.mixedDeviatePayoff i v s μ ν ≤ G.mixedDeviatePayoff i v s μ ν'} := by
      ext ν; simp [stageBestResponse]
    rw [heq]
    exact (G.isClosed_admissibleProb i s).inter
      (isClosed_biInter fun ν' _ ↦ isClosed_le hcont continuous_const)
  have hcomp : IsCompact (G.stageBestResponse i v s μ) :=
    hcomp_adm.of_isClosed_subset hclosed (fun _ h ↦ h.1)
  have hcomp_wd : IsCompact (Game.probToWeakDual '' G.stageBestResponse i v s μ) :=
    hcomp.image Game.continuous_probToWeakDual
  have hconv_wd : Convex ℝ (Game.probToWeakDual '' G.stageBestResponse i v s μ) := by
    rintro _ ⟨ν₁, h₁, rfl⟩ _ ⟨ν₂, h₂, rfl⟩ a b ha hb hab
    refine ⟨mixProb a b ha hb hab ν₁ ν₂,
      ⟨G.mixProb_mem_admissibleProb ha hb hab h₁.1 h₂.1, fun ν' hν' ↦ ?_⟩,
      probToWeakDual_mixProb a b ha hb hab ν₁ ν₂⟩
    rw [G.mixedDeviatePayoff_mixProb i v s μ a b ha hb hab ν₁ ν₂]
    calc a * G.mixedDeviatePayoff i v s μ ν₁ + b * G.mixedDeviatePayoff i v s μ ν₂
        ≤ a * G.mixedDeviatePayoff i v s μ ν' + b * G.mixedDeviatePayoff i v s μ ν' :=
          add_le_add (mul_le_mul_of_nonneg_left (h₁.2 ν' hν') ha)
            (mul_le_mul_of_nonneg_left (h₂.2 ν' hν') hb)
      _ = G.mixedDeviatePayoff i v s μ ν' := by rw [← add_mul, hab, one_mul]
  exact ⟨hne, hcomp, hcomp_wd, hconv_wd⟩

/-- **Closed graph and upper hemicontinuity of stage best responses (`17.10`, [berge1963],
[fink1964]).** For every player `i`, bounded measurable continuation `v`, and state `s`, the
correspondence `μ ↦ G.stageBestResponse i v s μ` has closed graph in
`(∀ j, ProbabilityMeasure (A j)) × ProbabilityMeasure (A i)` and is upper hemicontinuous in the
weak convergence topology. This differs from [berge1963] by proving both properties directly for
compact metric Borel probability measures on `G.admissible i s`. -/
@[main_result, cite berge1963 "Chapter VI, Section 3, upper hemicontinuity of argmin"
  (relation := adapted)]
theorem stage_best_response_closed_graph_uhc (i : ι) (v : BoundedMeasurable S) (s : S) :
    IsClosed {p : (∀ j, ProbabilityMeasure (A j)) × ProbabilityMeasure (A i) |
      p.2 ∈ G.stageBestResponse i v s p.1} ∧
    ∀ (μ : ∀ j, ProbabilityMeasure (A j)) (U : Set (ProbabilityMeasure (A i))),
      IsOpen U → G.stageBestResponse i v s μ ⊆ U →
      ∃ V ∈ 𝓝 μ, ∀ μ' ∈ V, G.stageBestResponse i v s μ' ⊆ U := by
  let Γ : Set ((∀ j, ProbabilityMeasure (A j)) × ProbabilityMeasure (A i)) :=
    {p | p.2 ∈ G.stageBestResponse i v s p.1}
  have hcont := G.continuous_mixedDeviatePayoff i v s
  have hclosed : IsClosed Γ := by
    have heq : Γ =
        (Prod.snd ⁻¹' G.admissibleProb i s) ∩
          ⋂ ν' ∈ G.admissibleProb i s,
            {p | G.mixedDeviatePayoff i v s p.1 p.2 ≤ G.mixedDeviatePayoff i v s p.1 ν'} := by
      ext p; simp [Γ, stageBestResponse]
    rw [heq]
    refine ((G.isClosed_admissibleProb i s).preimage continuous_snd).inter ?_
    refine isClosed_biInter fun ν' _ ↦ isClosed_le hcont ?_
    exact hcont.comp (continuous_fst.prodMk continuous_const)
  refine ⟨hclosed, fun μ U hU hsub ↦ ?_⟩
  let K : Set (ProbabilityMeasure (A i)) := G.admissibleProb i s \ U
  have hK : IsCompact K := (G.isCompact_admissibleProb i s).diff hU
  have hcov : ∀ ν ∈ K, ∃ (V : Set (∀ j, ProbabilityMeasure (A j)))
      (W : Set (ProbabilityMeasure (A i))),
      IsOpen V ∧ μ ∈ V ∧ IsOpen W ∧ ν ∈ W ∧ ∀ p ∈ V ×ˢ W, p ∉ Γ := by
    intro ν hν
    have hnot : (μ, ν) ∈ Γᶜ := fun hmem ↦ hν.2 (hsub hmem)
    obtain ⟨V, W, hVo, hWo, hμV, hνW, hVW⟩ :=
      isOpen_prod_iff.mp hclosed.isOpen_compl μ ν hnot
    exact ⟨V, W, hVo, hμV, hWo, hνW, fun p hp hΓ ↦ hVW hp hΓ⟩
  choose V W hVo hμV hWo hνW hdisj using fun ν : K ↦ hcov ν.1 ν.2
  have hcover : K ⊆ ⋃ ν : K, W ν :=
    fun ν hν ↦ mem_iUnion.mpr ⟨⟨ν, hν⟩, hνW ⟨ν, hν⟩⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover W (fun ν ↦ hWo ν) hcover
  refine ⟨⋂ ν ∈ t, V ν, (isOpen_biInter_finset fun ν _ ↦ hVo ν).mem_nhds
    (mem_iInter₂.mpr fun ν _ ↦ hμV ν), fun μ' hμ' ν' hν' ↦ ?_⟩
  by_contra hnotU
  have hν'K : ν' ∈ K := ⟨hν'.1, hnotU⟩
  obtain ⟨ν, hνt, hν'W⟩ := mem_iUnion₂.mp (ht hν'K)
  have hμ'V : μ' ∈ V ν := mem_iInter₂.mp hμ' ν hνt
  exact hdisj ν (μ', ν') ⟨hμ'V, hν'W⟩ hν'

/-- **Effros-measurable optimal action correspondence and optimal deterministic kernel (`17.10`,
[maitra1996], [berge1963]).** Against any Borel-measurable stationary opponent profile `κ`, the
statewise pure-action minimizer `s ↦ argmin_{a ∈ admissible i s} Q_i(s, a)` for the
optimal continuation `vstar` is nonempty, compact-valued, and Effros-measurable, and admits a
Borel-measurable selector `f : S → A i` yielding an optimal deterministic Markov kernel. This
differs from [maitra1996] by deriving the Effros measurability and Borel selection directly from
`ParametricOptimization.isEffrosMeasurable_minimizers` and `exists_measurable_minimizer`. -/
@[main_result, cite maitra1996 "Chapter 4, measurable optimal best-response correspondence"
  (relation := adapted)]
theorem exists_effros_measurable_best_response_kernels
    (κ : StationaryProfile ι S A) (i : ι) :
    let M := G.bestResponseMDP κ i
    let hcost := G.continuous_bestResponseMDP_cost_right κ i
    let htr := G.setwiseContinuous_bestResponseMDP κ i
    let vstar := M.optimalValueBM hcost htr
    let B : S → Set (A i) :=
      fun s ↦ {a ∈ G.admissible i s |
        ∀ a' ∈ G.admissible i s, M.actionValue vstar s a ≤ M.actionValue vstar s a'}
    (∀ s, (B s).Nonempty) ∧
    (∀ s, IsCompact (B s)) ∧
    Correspondence.IsEffrosMeasurable B ∧
    ∃ (f : S → A i) (_ : Measurable f),
      (∀ s, f s ∈ B s) ∧
      ∀ s, M.actionValue vstar s (f s) = vstar s := by
  have : PolishSpace (A i) :=
    have : CompleteSpace (A i) := complete_of_compact
    have : SecondCountableTopology (A i) := inferInstance
    ⟨⟩
  let := TopologicalSpace.upgradeIsCompletelyMetrizable (A i)
  intro M hcost htr vstar B
  have hQ_meas : ∀ a : A i, Measurable (fun s ↦ M.actionValue vstar s a) :=
    M.actionValue_measurable_left vstar
  have hQ_cont : ∀ s : S, Continuous (fun a ↦ M.actionValue vstar s a) :=
    M.continuous_actionValue_right hcost htr vstar
  have hB_eq : ∀ s, B s = ParametricOptimization.minimizers
      (G.admissible i) (Function.uncurry fun s' a ↦ M.actionValue vstar s' a) s := fun s ↦ by
    ext a
    simp only [B, ParametricOptimization.minimizers, mem_ofPred_eq]
    constructor
    · rintro ⟨ha, hmin⟩
      refine ⟨ha, le_antisymm ?_ (csInf_le ((G.isCompact_admissible i s).image_of_continuousOn
        (hQ_cont s).continuousOn).bddBelow ⟨a, ha, rfl⟩)⟩
      exact le_csInf ((G.nonempty_admissible i s).image _) (by
        rintro _ ⟨a', ha', rfl⟩; exact hmin a' ha')
    · rintro ⟨ha, heq⟩
      refine ⟨ha, fun a' ha' ↦ ?_⟩
      change Function.uncurry (fun s' a ↦ M.actionValue vstar s' a) (s, a) ≤ _
      rw [heq]
      exact csInf_le ((G.isCompact_admissible i s).image_of_continuousOn
        (hQ_cont s).continuousOn).bddBelow ⟨a', ha', rfl⟩
  have hne : ∀ s, (B s).Nonempty := fun s ↦ by
    obtain ⟨a, ha, hmin⟩ := (G.isCompact_admissible i s).exists_isMinOn
      (G.nonempty_admissible i s) (hQ_cont s).continuousOn
    exact ⟨a, ha, fun a' ha' ↦ hmin ha'⟩
  have hcomp : ∀ s, IsCompact (B s) := fun s ↦ by
    have hcl : IsClosed (B s) := by
      have : B s = G.admissible i s ∩ ⋂ a' ∈ G.admissible i s,
          {a | M.actionValue vstar s a ≤ M.actionValue vstar s a'} := by
        ext a; simp [B]
      rw [this]
      exact (G.isCompact_admissible i s).isClosed.inter
        (isClosed_biInter fun a' _ ↦ isClosed_le (hQ_cont s) continuous_const)
    exact (G.isCompact_admissible i s).of_isClosed_subset hcl (fun _ h ↦ h.1)
  have heff : Correspondence.IsEffrosMeasurable B := by
    have hfun : B = ParametricOptimization.minimizers
        (G.admissible i) (Function.uncurry fun s' a ↦ M.actionValue vstar s' a) := funext hB_eq
    rw [hfun]
    exact ParametricOptimization.isEffrosMeasurable_minimizers
      (G.isCompact_admissible i) (G.nonempty_admissible i) (G.isEffrosMeasurable_admissible i)
      hQ_meas hQ_cont
  obtain ⟨f, hf, hmem, hbell, -, -⟩ :=
    M.exists_optimal_stationary_policy_of_caratheodory hcost htr
  refine ⟨hne, hcomp, heff, f, hf, fun s ↦ ⟨hmem s, fun a' ha' ↦ ?_⟩, hbell⟩
  rw [hbell s]
  have hfix : M.bellmanFun vstar s = vstar s :=
    congrArg (fun g : BoundedMeasurable S ↦ g s) (M.optimalValueBM_fixed hcost htr)
  rw [← hfix]
  exact csInf_le ((G.isCompact_admissible i s).image_of_continuousOn
    (hQ_cont s).continuousOn).bddBelow ⟨a', ha', rfl⟩

end GeneralBestResponse

section InducedMDPAndPolicySpaceNash

variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace S]
  [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
  [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
  (G : GeneralMarkovGame ι S A)

/-- Replace player `i`'s stationary kernel in `κ` with `σ`. -/
noncomputable def updateStationary (κ : StationaryProfile ι S A) (i : ι)
    (σ : Kernel S (A i)) [IsMarkovKernel σ] : StationaryProfile ι S A where
  kernel j := if h : j = i then h ▸ σ else κ.kernel j
  isMarkov j := by
    by_cases h : j = i
    · subst h; rw [dite_eq_left rfl]; infer_instance
    · rw [dite_eq_right h]; exact κ.isMarkov j

omit [Fintype ι] [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
  [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)] in
/-- Embedding a stationary unilateral deviation agrees identically with `updateStationary`. -/
private lemma deviateHistory_stationary_eq (κ : StationaryProfile ι S A) (i : ι)
    (σ : Kernel S (A i)) [IsMarkovKernel σ] :
    deviateHistory (stationaryHistoryProfile κ) i σ
        (fun _ ↦ σ.comap Prod.snd measurable_snd) =
      stationaryHistoryProfile (updateStationary κ i σ) := by
  dsimp only [deviateHistory, stationaryHistoryProfile, updateStationary]
  congr 1
  funext n j; by_cases h : j = i
  · subst h; rw [dite_eq_left rfl, dite_eq_left rfl]
  · rw [dite_eq_right h, dite_eq_right h]

/-- Exact Bellman evaluation of a stationary policy `σ` in a `GeneralMDP` equals the integral of
its unique contraction fixed point against `μ₀`. -/
private lemma generalMDP_discountedReturn_stationary_eq {S₀ A₀ : Type*} [MeasurableSpace S₀]
    [MetricSpace A₀] [MeasurableSpace A₀]
    (M : GeneralMDP S₀ A₀) (σ : Kernel S₀ A₀) [IsMarkovKernel σ]
    (v : BoundedMeasurable S₀)
    (hfix : ∀ s, ∫ a, M.actionValue v s a ∂σ s = v s)
    (μ₀ : Measure S₀) [IsProbabilityMeasure μ₀] :
    M.discountedReturn (GeneralMDP.stationaryPolicy σ) μ₀ = ∫ s, v s ∂μ₀ := by
  let π := GeneralMDP.stationaryPolicy σ
  have hm_int : Measurable (fun p : S₀ × A₀ ↦ ∫ s', v s' ∂M.transition p) :=
    ((v.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S₀ × A₀))).integral_kernel_prod_right'
        (κ := M.transition)).measurable
  have hq_meas : Measurable (Function.uncurry fun s a ↦ M.actionValue v s a) :=
    M.measurable_cost.add (hm_int.const_mul _)
  have hstep (n : ℕ) :
      M.stageCost π μ₀ n +
          M.discount * ∫ ω, v (ω (n + 1)).1 ∂M.stateActionTrajectoryMeasure π μ₀ =
        ∫ ω, v (ω n).1 ∂M.stateActionTrajectoryMeasure π μ₀ := by
    have hq_int : Integrable (fun ω : ℕ → S₀ × A₀ ↦ ∫ s', v s' ∂M.transition (ω n))
        (M.stateActionTrajectoryMeasure π μ₀) :=
      Integrable.of_bound (hm_int.comp (measurable_pi_apply n)).aestronglyMeasurable ‖v‖
        (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs] using v.abs_integral_le_norm (M.transition (ω n)))
    have hsum : M.stageCost π μ₀ n +
        M.discount * ∫ ω, v (ω (n + 1)).1 ∂M.stateActionTrajectoryMeasure π μ₀ =
        ∫ p : S₀ × A₀, M.actionValue v p.1 p.2 ∂M.jointMarginal π μ₀ n := by
      rw [M.integral_nextState_trajectoryMeasure π μ₀ v n, ← integral_const_mul]
      dsimp only [GeneralMDP.stageCost]
      rw [← integral_add (M.integrable_stageCost π μ₀ n) (hq_int.const_mul _)]
      unfold GeneralMDP.jointMarginal
      exact (integral_map (φ := fun ω : ℕ → S₀ × A₀ ↦ ω n)
        (f := Function.uncurry fun s a ↦ M.actionValue v s a)
        (measurable_pi_apply n).aemeasurable hq_meas.aestronglyMeasurable).symm
    have hmap_v : ∫ ω, v (ω n).1 ∂M.stateActionTrajectoryMeasure π μ₀ =
        ∫ s, v s ∂M.stateMarginal π μ₀ n := by
      unfold GeneralMDP.stateMarginal
      exact (integral_map (φ := fun ω : ℕ → S₀ × A₀ ↦ (ω n).1)
        (measurable_fst.comp (measurable_pi_apply n)).aemeasurable
        v.stronglyMeasurable.aestronglyMeasurable).symm
    rw [hsum, hmap_v]
    have hjm : M.jointMarginal π μ₀ n = M.stateMarginal π μ₀ n ⊗ₘ σ :=
      M.jointMarginal_stationary_eq_compProd (μ := μ₀) σ n
    have hQ_int : Integrable (Function.uncurry fun s a ↦ M.actionValue v s a)
        (M.jointMarginal π μ₀ n) :=
      Integrable.of_bound hq_meas.aestronglyMeasurable (M.costBound + M.discount * ‖v‖)
        (Eventually.of_forall fun p ↦ by
          simpa only [Real.norm_eq_abs, Function.uncurry] using M.abs_actionValue_le v p.1 p.2)
    rw [hjm]
    have hQ_cp : Integrable (fun p : S₀ × A₀ ↦ M.actionValue v p.1 p.2)
        (M.stateMarginal π μ₀ n ⊗ₘ σ) := by rwa [← hjm]
    rw [Measure.integral_compProd hQ_cp]
    exact integral_congr_ae (ae_of_all _ fun s ↦ hfix s)
  have htele (N : ℕ) :
      ∑ n ∈ Finset.range N, (M.discount : ℝ) ^ n * M.stageCost π μ₀ n =
        ∫ ω, v (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ₀ -
          (M.discount : ℝ) ^ N *
            ∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ₀ := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hn := congrArg ((M.discount : ℝ) ^ N * ·) (hstep N)
      rw [Finset.sum_range_succ, pow_succ]; linarith
  have h0 :
      ∫ ω, v (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ₀ = ∫ s, v s ∂μ₀ := by
    conv_rhs => rw [← M.stateMarginal_zero π μ₀]
    unfold GeneralMDP.stateMarginal
    exact (integral_map (φ := fun ω : ℕ → S₀ × A₀ ↦ (ω 0).1)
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
            rw [integral_map (φ := fun ω : ℕ → S₀ × A₀ ↦ (ω N).1)
              (measurable_fst.comp (measurable_pi_apply N)).aemeasurable
              v.stronglyMeasurable.aestronglyMeasurable]
        _ ≤ ‖v‖ := v.abs_integral_le_norm _
    exact mul_le_mul_of_nonneg_left hbd (pow_nonneg M.discount_nonneg N)
  have hlim := (M.summable_discounted_stageCost π μ₀).hasSum.tendsto_sum_nat
  have hlim' : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (M.discount : ℝ) ^ n * M.stageCost π μ₀ n)
      atTop (𝓝 (∫ s, v s ∂μ₀)) := by
    have heq : (fun N : ℕ ↦
        ∑ n ∈ Finset.range N, (M.discount : ℝ) ^ n * M.stageCost π μ₀ n) =
        fun N ↦ ∫ s, v s ∂μ₀ - (M.discount : ℝ) ^ N *
          ∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ₀ :=
      funext fun N ↦ by rw [← h0]; exact htele N
    rw [heq]
    simpa only [sub_zero] using tendsto_const_nhds.sub hrem
  exact tendsto_nhds_unique hlim hlim'

/-- **Exact evaluation agreement between unilateral deviations and the induced MDP (`17.11`,
[maitra1996], [puterman1994]).** Freezing opponents at a Borel-measurable stationary profile `κ`,
every stationary Markov deviation `σ` of player `i` produces the exact same Bellman evaluation
operator and exact same expected discounted return in `G` as in the induced measurable
`GeneralMDP` `G.bestResponseMDP κ i` for every initial law `μ₀`. This differs from
[puterman1994] by working on arbitrary measurable state spaces and compact metric Borel action
spaces. -/
@[main_result, cite maitra1996 "Chapter 4, induced best-response MDP evaluation"
  (relation := adapted)]
theorem best_response_mdp_action_value_eq (κ : StationaryProfile ι S A) (i : ι)
    (σ : Kernel S (A i)) [IsMarkovKernel σ] :
    let κ' := updateStationary κ i σ
    (∀ v : BoundedMeasurable S, ∀ s : S,
      G.playerEvalOperator κ' i v s =
        ∫ ai, (G.bestResponseMDP κ i).actionValue v s ai ∂σ s) ∧
    (∀ (μ₀ : Measure S) [IsProbabilityMeasure μ₀],
      G.playerReturn (deviateHistory (stationaryHistoryProfile κ) i σ
          (fun _ ↦ σ.comap Prod.snd measurable_snd)) i μ₀ =
        (G.bestResponseMDP κ i).discountedReturn (GeneralMDP.stationaryPolicy σ) μ₀) := by
  intro κ'
  have hop : ∀ (v : BoundedMeasurable S) (s : S),
      G.playerEvalOperator κ' i v s =
        ∫ ai, (G.bestResponseMDP κ i).actionValue v s ai ∂σ s := fun v s ↦ by
    change ∫ a, (G.playerMDP i).actionValue v s a ∂Measure.pi (fun j ↦ κ'.kernel j s) = _
    have hupd : (fun j ↦ κ'.kernel j s) =
        Function.update (fun j ↦ κ.kernel j s) i (σ s) := by
      funext j; dsimp only [κ', updateStationary]
      by_cases h : j = i
      · subst h; rw [dite_eq_left rfl, Function.update_self]
      · rw [dite_eq_right h, Function.update_of_ne h]
    rw [hupd]
    exact G.integral_player_action_value_deviate κ i σ v s
  refine ⟨hop, fun μ₀ _ ↦ ?_⟩
  rw [deviateHistory_stationary_eq, G.stationary_profile_value_eq_bellman_fixed_point κ' i μ₀]
  refine (generalMDP_discountedReturn_stationary_eq (G.bestResponseMDP κ i) σ
    (G.stationaryValue κ' i) (fun s ↦ ?_) μ₀).symm
  rw [← hop (G.stationaryValue κ' i) s]
  exact congrFun (congrArg DFunLike.coe (G.stationaryValue_fixed κ' i)) s

/-- Lower bound for any admissible full-history deviation of player `i` against `κ`,
via the Bellman optimal value of `G.bestResponseMDP κ i`. -/
private lemma optimalValue_br_le_deviate_return (κ : StationaryProfile ι S A) (i : ι)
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
  obtain ⟨f, hf, hmem, -, hret_eq, hopt⟩ :=
    G.exists_measurable_best_response_against_stationary κ i
  rw [← hret_eq μ₀]
  exact hopt τ_init τ_cont hinit hcont μ₀

/-- **Full-history induced MDP optimality equivalence (`17.11`, [maitra1996], [puterman1994]).**
For every player `i`, stationary opponent profile `κ`, and initial probability measure `μ₀`, the
expected optimal Bellman value of `G.bestResponseMDP κ i` equals the exact (attained) infimum of
`G.playerReturn` over all admissible full-history behavioral unilateral deviations, and the exact
same infimum over all admissible stationary Markov deviations. This differs from [puterman1994] by
proving sufficiency of stationary deterministic best responses on arbitrary measurable state spaces
and compact metric Borel action spaces. -/
@[main_result, cite maitra1996 "Chapter 4, sufficiency of stationary best responses"
  (relation := adapted)]
theorem best_response_mdp_value_eq_history_deviation_inf
    (κ : StationaryProfile ι S A) (i : ι) (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    let vstar := (G.bestResponseMDP κ i).optimalValueBM
      (G.continuous_bestResponseMDP_cost_right κ i) (G.setwiseContinuous_bestResponseMDP κ i)
    (∀ (τ_init : Kernel S (A i)) [IsMarkovKernel τ_init]
        (τ_cont : ∀ n, Kernel (ControlledMarkovProcess.StateActionHistory
          (S := S) (A := ∀ j, A j) n × S) (A i))
        [∀ n, IsMarkovKernel (τ_cont n)],
        (∀ s, τ_init s (G.admissible i s) = 1) →
        (∀ n hs, τ_cont n hs (G.admissible i hs.2) = 1) →
        ∫ s, vstar s ∂μ₀ ≤
          G.playerReturn
            (deviateHistory (stationaryHistoryProfile κ) i τ_init τ_cont) i μ₀) ∧
    (∃ (σ : Kernel S (A i)) (_ : IsMarkovKernel σ),
      (∀ s, σ s (G.admissible i s) = 1) ∧
      G.playerReturn (deviateHistory (stationaryHistoryProfile κ) i σ
          (fun _ ↦ σ.comap Prod.snd measurable_snd)) i μ₀ = ∫ s, vstar s ∂μ₀ ∧
      (G.bestResponseMDP κ i).discountedReturn (GeneralMDP.stationaryPolicy σ) μ₀ =
        ∫ s, vstar s ∂μ₀) := by
  intro vstar
  obtain ⟨f, hf, hmem, hval_eq, hret_eq, hopt⟩ :=
    G.exists_measurable_best_response_against_stationary κ i
  refine ⟨fun τ_init _ τ_cont _ hinit hcont ↦ ?_, ?_⟩
  · rw [← hret_eq μ₀]
    exact hopt τ_init τ_cont hinit hcont μ₀
  · let σ : Kernel S (A i) := Kernel.deterministic f hf
    have hadm : ∀ s, σ s (G.admissible i s) = 1 := fun s ↦ by
      rw [Kernel.deterministic_apply,
        Measure.dirac_apply' _ (G.isCompact_admissible i s).isClosed.measurableSet]
      simp [hmem s]
    have hdev : deviateHistory (stationaryHistoryProfile κ) i σ
        (fun _ ↦ σ.comap Prod.snd measurable_snd) =
        stationaryHistoryProfile (updateStationary κ i σ) :=
      deviateHistory_stationary_eq κ i σ
    have hret_σ : G.playerReturn (deviateHistory (stationaryHistoryProfile κ) i σ
        (fun _ ↦ σ.comap Prod.snd measurable_snd)) i μ₀ = ∫ s, vstar s ∂μ₀ := by
      rw [hdev]; exact hret_eq μ₀
    have hmdp_σ := (G.best_response_mdp_action_value_eq κ i σ).2 μ₀
    exact ⟨σ, inferInstance, hadm, hret_σ, hmdp_σ.symm.trans hret_σ⟩

/-- Stationary policy-space Nash equilibrium for initial law `μ₀` (`17.12`). -/
def IsStationaryPolicySpaceNash (μ₀ : Measure S) (κ : StationaryProfile ι S A) : Prop :=
  (∀ i s, κ.kernel i s (G.admissible i s) = 1) ∧
  ∀ (i : ι) (σ : Kernel S (A i)) [IsMarkovKernel σ],
    (∀ s, σ s (G.admissible i s) = 1) →
    G.playerReturn (stationaryHistoryProfile κ) i μ₀ ≤
      G.playerReturn (deviateHistory (stationaryHistoryProfile κ) i σ
        (fun _ ↦ σ.comap Prod.snd measurable_snd)) i μ₀

/-- Full-history behavioral policy-space Nash equilibrium for initial law `μ₀` (`17.12`). -/
def IsFullHistoryPolicySpaceNash (μ₀ : Measure S) (κ : StationaryProfile ι S A) : Prop :=
  (∀ i s, κ.kernel i s (G.admissible i s) = 1) ∧
  ∀ (i : ι) (τ_init : Kernel S (A i)) [IsMarkovKernel τ_init]
    (τ_cont : ∀ n, Kernel (ControlledMarkovProcess.StateActionHistory
      (S := S) (A := ∀ j, A j) n × S) (A i))
    [∀ n, IsMarkovKernel (τ_cont n)],
    (∀ s, τ_init s (G.admissible i s) = 1) →
    (∀ n hs, τ_cont n hs (G.admissible i hs.2) = 1) →
    G.playerReturn (stationaryHistoryProfile κ) i μ₀ ≤
      G.playerReturn (deviateHistory (stationaryHistoryProfile κ) i τ_init τ_cont) i μ₀

/-- **Policy-space Nash equivalence with induced-MDP optimality (`17.12`, [maitra1996],
[shapley1953]).** For every initial law `μ₀` and admissible stationary profile `κ`,
full-history policy-space Nash equilibrium, stationary policy-space Nash equilibrium, equality of
`μ₀`-integrated values with `bestResponseMDP` optimal value, and `μ₀`-almost-everywhere
statewise optimality are all equivalent. This differs from [shapley1953] by holding on arbitrary
measurable state spaces, state-dependent compact metric Borel action spaces, and full-history
behavioral deviations. -/
@[main_result, cite maitra1996 "Chapter 4, policy-space Nash and induced MDP optimality"
  (relation := adapted)]
theorem is_policy_space_nash_iff_induced_mdp_optimal
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    (κ : StationaryProfile ι S A) (hadm : ∀ i s, κ.kernel i s (G.admissible i s) = 1) :
    (G.IsFullHistoryPolicySpaceNash μ₀ κ ↔ G.IsStationaryPolicySpaceNash μ₀ κ) ∧
    (G.IsFullHistoryPolicySpaceNash μ₀ κ ↔
      ∀ i : ι, ∫ s, G.stationaryValue κ i s ∂μ₀ =
        ∫ s, (G.bestResponseMDP κ i).optimalValueBM
          (G.continuous_bestResponseMDP_cost_right κ i)
          (G.setwiseContinuous_bestResponseMDP κ i) s ∂μ₀) ∧
    (G.IsFullHistoryPolicySpaceNash μ₀ κ ↔
      ∀ i : ι, ∀ᵐ s ∂μ₀, G.stationaryValue κ i s =
        (G.bestResponseMDP κ i).optimalValueBM
          (G.continuous_bestResponseMDP_cost_right κ i)
          (G.setwiseContinuous_bestResponseMDP κ i) s) := by
  have hv_ge : ∀ (i : ι) (s : S),
      (G.bestResponseMDP κ i).optimalValueBM
        (G.continuous_bestResponseMDP_cost_right κ i)
        (G.setwiseContinuous_bestResponseMDP κ i) s ≤ G.stationaryValue κ i s := fun i s ↦ by
    have hle := G.optimalValue_br_le_deviate_return κ i (κ.kernel i)
      (fun _ ↦ (κ.kernel i).comap Prod.snd measurable_snd)
      (hadm i) (fun _ hs ↦ by rw [Kernel.comap_apply]; exact hadm i hs.2) (Measure.dirac s)
    have hself : deviateHistory (stationaryHistoryProfile κ) i (κ.kernel i)
        (fun _ ↦ (κ.kernel i).comap Prod.snd measurable_snd) =
        stationaryHistoryProfile κ := by
      rw [deviateHistory_stationary_eq]
      congr 1; cases κ; dsimp only [updateStationary]; congr 1; funext j
      by_cases h : j = i
      · subst h; rw [dite_eq_left rfl]
      · rw [dite_eq_right h]
    dsimp only at hle
    rw [hself, G.stationary_profile_value_eq_bellman_fixed_point κ i (Measure.dirac s),
      integral_dirac' _ s ((G.bestResponseMDP κ i).optimalValueBM _ _).stronglyMeasurable,
      integral_dirac' _ s (G.stationaryValue κ i).stronglyMeasurable] at hle
    exact hle
  have hfull_iff_int : G.IsFullHistoryPolicySpaceNash μ₀ κ ↔
      ∀ i : ι, ∫ s, G.stationaryValue κ i s ∂μ₀ =
        ∫ s, (G.bestResponseMDP κ i).optimalValueBM
          (G.continuous_bestResponseMDP_cost_right κ i)
          (G.setwiseContinuous_bestResponseMDP κ i) s ∂μ₀ := by
    constructor
    · intro hfull i
      have ⟨_, σ, _, hσ_adm, hσ_eq, _⟩ :=
        G.best_response_mdp_value_eq_history_deviation_inf κ i μ₀
      refine le_antisymm ?_ (integral_mono ((G.bestResponseMDP κ i).optimalValueBM _ _
        |>.integrable μ₀) ((G.stationaryValue κ i).integrable μ₀) (hv_ge i))
      have hle := hfull.2 i σ (fun _ ↦ σ.comap Prod.snd measurable_snd) hσ_adm
        (fun _ hs ↦ by rw [Kernel.comap_apply]; exact hσ_adm hs.2)
      rw [G.stationary_profile_value_eq_bellman_fixed_point κ i μ₀, hσ_eq] at hle
      exact hle
    · intro heq
      refine ⟨hadm, fun i τ_init _ τ_cont _ hinit hcont ↦ ?_⟩
      rw [G.stationary_profile_value_eq_bellman_fixed_point κ i μ₀, heq i]
      exact (G.best_response_mdp_value_eq_history_deviation_inf κ i μ₀).1
        τ_init τ_cont hinit hcont
  have hfull_iff_stat : G.IsFullHistoryPolicySpaceNash μ₀ κ ↔
      G.IsStationaryPolicySpaceNash μ₀ κ := by
    constructor
    · intro hfull
      exact ⟨hadm, fun i σ _ hσ ↦
        hfull.2 i σ (fun _ ↦ σ.comap Prod.snd measurable_snd) hσ
        (fun _ hs ↦ by rw [Kernel.comap_apply]; exact hσ hs.2)⟩
    · intro hstat
      refine hfull_iff_int.mpr fun i ↦ ?_
      have ⟨_, σ, _, hσ_adm, hσ_eq, _⟩ :=
        G.best_response_mdp_value_eq_history_deviation_inf κ i μ₀
      refine le_antisymm ?_ (integral_mono ((G.bestResponseMDP κ i).optimalValueBM _ _
        |>.integrable μ₀) ((G.stationaryValue κ i).integrable μ₀) (hv_ge i))
      have hle := hstat.2 i σ hσ_adm
      rw [G.stationary_profile_value_eq_bellman_fixed_point κ i μ₀, hσ_eq] at hle
      exact hle
  have hint_iff_ae : (∀ i : ι, ∫ s, G.stationaryValue κ i s ∂μ₀ =
        ∫ s, (G.bestResponseMDP κ i).optimalValueBM
          (G.continuous_bestResponseMDP_cost_right κ i)
          (G.setwiseContinuous_bestResponseMDP κ i) s ∂μ₀) ↔
      ∀ i : ι, ∀ᵐ s ∂μ₀, G.stationaryValue κ i s =
        (G.bestResponseMDP κ i).optimalValueBM
          (G.continuous_bestResponseMDP_cost_right κ i)
          (G.setwiseContinuous_bestResponseMDP κ i) s := by
    refine forall_congr' fun i ↦ ?_
    let vstar := (G.bestResponseMDP κ i).optimalValueBM
      (G.continuous_bestResponseMDP_cost_right κ i) (G.setwiseContinuous_bestResponseMDP κ i)
    have hdiff_nn : 0 ≤ᵐ[μ₀] fun s ↦ G.stationaryValue κ i s - vstar s :=
      ae_of_all _ fun s ↦ sub_nonneg.mpr (hv_ge i s)
    have hdiff_int : Integrable (fun s ↦ G.stationaryValue κ i s - vstar s) μ₀ :=
      ((G.stationaryValue κ i).integrable μ₀).sub (vstar.integrable μ₀)
    constructor
    · intro heq
      have h0 : ∫ s, (G.stationaryValue κ i s - vstar s) ∂μ₀ = 0 := by
        rw [integral_sub ((G.stationaryValue κ i).integrable μ₀) (vstar.integrable μ₀),
          heq, sub_self]
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp h0
      exact hae0.mono fun s hs ↦ sub_eq_zero.mp hs
    · intro hae
      exact integral_congr_ae hae
  exact ⟨hfull_iff_stat, hfull_iff_int, hfull_iff_int.trans hint_iff_ae⟩

/-- **Markov perfection implies policy-space Nash for every initial law (`17.12`, [maitra1996],
[shapley1953]).** An admissible stationary profile `κ` is Markov perfect (satisfies the coupled
Bellman best-response equations) if and only if it is a full-history policy-space Nash equilibrium
for every initial probability measure `μ₀` (equivalently, for every Dirac law `Measure.dirac s`).
This differs from [shapley1953] by holding on arbitrary measurable state spaces and compact metric
Borel action spaces against all full-history behavioral deviations. -/
@[main_result, cite maitra1996 "Chapter 4, Markov perfection implies Nash for every initial law"
  (relation := adapted)]
theorem markov_perfect_implies_policy_space_nash
    (κ : StationaryProfile ι S A) (hadm : ∀ i s, κ.kernel i s (G.admissible i s) = 1) :
    (∀ i : ι, G.stationaryValue κ i =
      (G.bestResponseMDP κ i).optimalValueBM
        (G.continuous_bestResponseMDP_cost_right κ i)
        (G.setwiseContinuous_bestResponseMDP κ i)) ↔
    (∀ (μ₀ : Measure S) [IsProbabilityMeasure μ₀],
      G.IsFullHistoryPolicySpaceNash μ₀ κ) := by
  constructor
  · intro hbell μ₀ _
    refine (G.is_policy_space_nash_iff_induced_mdp_optimal μ₀ κ hadm).2.1.mpr fun i ↦ ?_
    rw [hbell i]
  · intro hall
    refine (G.is_markov_perfect_iff_bellman_best_response_general κ hadm).mp ?_
    intro i τ_init _ τ_cont _ hinit hcont μ₀ _
    exact (hall μ₀).2 i τ_init τ_cont hinit hcont

end InducedMDPAndPolicySpaceNash

section PolicySpaceNashCounterexample

/-- Concrete 2-state, 2-player absorbing `GeneralMarkovGame` with `S = Bool`,
`A _ = Icc (0 : ℝ) 1`, discount `1/2`: state `false` is absorbing with cost `0` for both players;
state `true` is absorbing with player `0` cost `(a 0 : ℝ)` and player `1` cost `0`. -/
noncomputable def absorbingTwoStateGame :
    GeneralMarkovGame (Fin 2) Bool (fun _ ↦ Icc (0 : ℝ) 1) where
  transition := Kernel.deterministic
    (fun p : Bool × (Fin 2 → Icc (0 : ℝ) 1) ↦ p.1) measurable_fst
  isMarkov_transition := inferInstance
  admissible _ _ := Set.univ
  isCompact_admissible _ _ := isCompact_univ
  nonempty_admissible _ _ := ⟨⟨0, by constructor <;> norm_num⟩, Set.mem_univ _⟩
  isEffrosMeasurable_admissible _ := Correspondence.isEffrosMeasurable_const Set.univ
  cost i s a := match i, s with
    | 0, true => (a 0 : ℝ)
    | _, _ => 0
  measurable_cost i := by
    have h0 : Measurable (fun p : Bool × (Fin 2 → Icc (0 : ℝ) 1) ↦ (p.2 0 : ℝ)) :=
      (continuous_subtype_val.comp
        ((continuous_apply (0 : Fin 2)).comp continuous_snd)).measurable
    have hbool : Measurable (fun p : Bool × (Fin 2 → Icc (0 : ℝ) 1) ↦ p.1) := measurable_fst
    fin_cases i
    · have heq : (Function.uncurry fun s (a : Fin 2 → Icc (0 : ℝ) 1) ↦
          (match (0 : Fin 2), s with | 0, true => (a 0 : ℝ) | _, _ => 0)) =
          fun p : Bool × (Fin 2 → Icc (0 : ℝ) 1) ↦ if p.1 then (p.2 0 : ℝ) else 0 := by
        funext ⟨s, a⟩; cases s <;> rfl
      change Measurable (Function.uncurry fun s (a : Fin 2 → Icc (0 : ℝ) 1) ↦
          (match (0 : Fin 2), s with | 0, true => (a 0 : ℝ) | _, _ => 0))
      rw [heq]
      exact Measurable.ite (hbool (measurableSet_singleton true)) h0 measurable_const
    · exact measurable_const
  bounded_cost i := ⟨1, fun s a ↦ by
    fin_cases i <;> cases s <;> simp only [Fin.isValue]
    · norm_num
    · change |(a 0 : ℝ)| ≤ 1
      have h0 : (0 : ℝ) ≤ (a 0 : ℝ) := (a 0).2.1
      have h1 : (a 0 : ℝ) ≤ 1 := (a 0).2.2
      exact abs_le.mpr ⟨by linarith, h1⟩
    · norm_num
    · norm_num⟩
  continuous_cost_right i s := by
    fin_cases i <;> cases s
    · exact continuous_const
    · exact continuous_subtype_val.comp (continuous_apply (0 : Fin 2))
    · exact continuous_const
    · exact continuous_const
  setwiseContinuous_transition v s := by
    have heq : (fun _ : Fin 2 → Icc (0 : ℝ) 1 ↦ ∫ s', v s' ∂Measure.dirac s) =
        fun _ ↦ v s := funext fun _ ↦ integral_dirac v s
    change Continuous (fun _ : Fin 2 → Icc (0 : ℝ) 1 ↦ ∫ s', v s' ∂Measure.dirac s)
    rw [heq]; exact continuous_const
  discount _ := 1 / 2
  discount_lt_one _ := by norm_num

/-- **Policy-space Nash does not imply Markov perfection (`17.12`, [maitra1996]).**
On `absorbingTwoStateGame` starting at `μ₀ = Measure.dirac false`, the admissible stationary
profile where player `0` plays `0` at `false` and suboptimal `1` at the unreachable state `true`
is a full-history policy-space Nash equilibrium for `μ₀`, yet strictly fails Markov perfection at
state `true`. This differs from [maitra1996] by exhibiting an explicit 2-state absorbing witness on
`GeneralMarkovGame`. -/
@[main_result, cite maitra1996 "Chapter 4, Nash equilibrium failing off-path perfection"
  (relation := adapted)]
theorem policy_space_nash_not_markov_perfect :
    ∃ κ : StationaryProfile (Fin 2) Bool (fun _ ↦ Icc (0 : ℝ) 1),
      absorbingTwoStateGame.IsFullHistoryPolicySpaceNash (Measure.dirac false) κ ∧
      ¬ (∀ i : Fin 2, absorbingTwoStateGame.stationaryValue κ i =
        (absorbingTwoStateGame.bestResponseMDP κ i).optimalValueBM
          (absorbingTwoStateGame.continuous_bestResponseMDP_cost_right κ i)
          (absorbingTwoStateGame.setwiseContinuous_bestResponseMDP κ i)) := by
  let a0 : Icc (0 : ℝ) 1 := ⟨0, by constructor <;> norm_num⟩
  let a1 : Icc (0 : ℝ) 1 := ⟨1, by constructor <;> norm_num⟩
  let f₀ : Bool → Icc (0 : ℝ) 1 := fun s ↦ if s then a1 else a0
  let f₁ : Bool → Icc (0 : ℝ) 1 := fun _ ↦ a0
  let κ : StationaryProfile (Fin 2) Bool (fun _ ↦ Icc (0 : ℝ) 1) :=
    ⟨fun i ↦ match i with
      | 0 => Kernel.deterministic f₀ (measurable_of_countable f₀)
      | 1 => Kernel.deterministic f₁ (measurable_of_countable f₁),
      fun i ↦ by fin_cases i <;> infer_instance⟩
  have hadm : ∀ i s, κ.kernel i s (absorbingTwoStateGame.admissible i s) = 1 :=
    fun i s ↦ by
      have : IsProbabilityMeasure (κ.kernel i s) := (κ.isMarkov i).isProbabilityMeasure s
      exact measure_univ
  let v0 : BoundedMeasurable Bool :=
    ⟨fun s ↦ if s then 2 else 0, measurable_of_countable _,
      ⟨2, fun s ↦ by cases s <;> norm_num⟩⟩
  have hval0 : absorbingTwoStateGame.stationaryValue κ 0 = v0 := by
    symm
    refine absorbingTwoStateGame.stationaryValue_unique κ 0 ?_
    ext s
    change ∫ a, (absorbingTwoStateGame.playerMDP 0).actionValue v0 s a
      ∂Measure.pi (fun j ↦ κ.kernel j s) = if s then 2 else 0
    have hpi : Measure.pi (fun j : Fin 2 ↦ κ.kernel j s) =
        Measure.dirac (fun j : Fin 2 ↦ if j = 0 then f₀ s else f₁ s) := by
      have : ∀ j : Fin 2, IsProbabilityMeasure (κ.kernel j s) :=
        fun j ↦ (κ.isMarkov j).isProbabilityMeasure s
      refine Measure.pi_eq fun t ht ↦ ?_
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi ht)]
      by_cases hmem : ∀ j : Fin 2, (if j = 0 then f₀ s else f₁ s) ∈ t j
      · have h0 := hmem 0; have h1 := hmem 1
        rw [Set.indicator_of_mem (by simpa only [Set.mem_univ_pi] using hmem), Pi.one_apply]
        simp only [↓reduceIte, Fin.isValue] at h0
        simp only [one_ne_zero, ↓reduceIte, Fin.isValue] at h1
        symm; refine Finset.prod_eq_one fun j _ ↦ ?_
        fin_cases j
        · change Kernel.deterministic f₀ (measurable_of_countable f₀) s (t 0) = 1
          rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (ht 0)]; simp [h0]
        · change Kernel.deterministic f₁ (measurable_of_countable f₁) s (t 1) = 1
          rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (ht 1)]; simp [h1]
      · push Not at hmem; obtain ⟨j, hj⟩ := hmem
        have hnot : (fun k : Fin 2 ↦ if k = 0 then f₀ s else f₁ s) ∉ Set.univ.pi t :=
          fun h ↦ hj (h j (Set.mem_univ j))
        rw [Set.indicator_of_notMem hnot]
        symm; refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        fin_cases j
        · have hj0 : f₀ s ∉ t 0 := by simpa using hj
          change Kernel.deterministic f₀ (measurable_of_countable f₀) s (t 0) = 0
          rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (ht 0)]
          exact Set.indicator_of_notMem hj0 _
        · have hj1 : f₁ s ∉ t 1 := by simpa using hj
          change Kernel.deterministic f₁ (measurable_of_countable f₁) s (t 1) = 0
          rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (ht 1)]
          exact Set.indicator_of_notMem hj1 _
    rw [hpi, integral_dirac]
    change absorbingTwoStateGame.cost 0 s (fun j : Fin 2 ↦ if j = 0 then f₀ s else f₁ s) +
      ((1 / 2 : NNReal) : ℝ) *
        ∫ s', v0 s'
          ∂Kernel.deterministic
            (fun p : Bool × (Fin 2 → Icc (0 : ℝ) 1) ↦ p.1) measurable_fst (s, _) =
      if s then 2 else 0
    rw [Kernel.deterministic_apply, integral_dirac]
    cases s <;> norm_num [absorbingTwoStateGame, v0, f₀, a0, a1]
  have hzero_br_false : ∀ i : Fin 2,
      (absorbingTwoStateGame.bestResponseMDP κ i).optimalValueBM
        (absorbingTwoStateGame.continuous_bestResponseMDP_cost_right κ i)
        (absorbingTwoStateGame.setwiseContinuous_bestResponseMDP κ i) false = 0 := by
    intro i
    let M := absorbingTwoStateGame.bestResponseMDP κ i
    let vstar := M.optimalValueBM
      (absorbingTwoStateGame.continuous_bestResponseMDP_cost_right κ i)
      (absorbingTwoStateGame.setwiseContinuous_bestResponseMDP κ i)
    have hfix : M.bellmanFun vstar false = vstar false :=
      congrArg (fun g : BoundedMeasurable Bool ↦ g false)
        (M.optimalValueBM_fixed
          (absorbingTwoStateGame.continuous_bestResponseMDP_cost_right κ i)
          (absorbingTwoStateGame.setwiseContinuous_bestResponseMDP κ i))
    have hact : ∀ a : Icc (0 : ℝ) 1,
        M.actionValue vstar false a = (1 / 2 : ℝ) * vstar false := by
      intro a
      let νa : ProbabilityMeasure (Icc (0 : ℝ) 1) := ⟨Measure.dirac a, inferInstance⟩
      have hbr := absorbingTwoStateGame.mixedDeviatePayoff_eq_integral_br κ i vstar false νa
      change _ = ∫ ai, M.actionValue vstar false ai ∂Measure.dirac a at hbr
      rw [integral_dirac] at hbr
      rw [← hbr]
      have hconst : ∀ b : Fin 2 → Icc (0 : ℝ) 1,
          (absorbingTwoStateGame.playerMDP i).actionValue vstar false b =
            (1 / 2 : ℝ) * vstar false := fun b ↦ by
        change absorbingTwoStateGame.cost i false b +
          ((1 / 2 : NNReal) : ℝ) * ∫ s', vstar s'
            ∂Kernel.deterministic (fun p : Bool × (Fin 2 → Icc (0 : ℝ) 1) ↦ p.1)
              measurable_fst (false, b) = _
        rw [Kernel.deterministic_apply, integral_dirac]
        have hc : absorbingTwoStateGame.cost i false b = 0 := by fin_cases i <;> rfl
        rw [hc]; norm_num
      change ∫ b, (absorbingTwoStateGame.playerMDP i).actionValue vstar false b ∂_ = _
      simp_rw [hconst]; simp
    change sInf (M.actionValue vstar false '' Set.univ) = vstar false at hfix
    simp_rw [hact] at hfix
    have himg : (fun _ : Icc (0 : ℝ) 1 ↦ (1 / 2 : ℝ) * vstar false) '' Set.univ =
        {(1 / 2 : ℝ) * vstar false} := by
      ext x; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨a0, h.symm⟩⟩
    rw [himg, csInf_singleton] at hfix
    linarith
  have hnash : absorbingTwoStateGame.IsFullHistoryPolicySpaceNash (Measure.dirac false) κ := by
    refine (absorbingTwoStateGame.is_policy_space_nash_iff_induced_mdp_optimal
      (Measure.dirac false) κ hadm).2.1.mpr fun i ↦ ?_
    rw [integral_dirac' _ false (absorbingTwoStateGame.stationaryValue κ i).stronglyMeasurable,
      integral_dirac' _ false
        ((absorbingTwoStateGame.bestResponseMDP κ i).optimalValueBM _ _).stronglyMeasurable,
      hzero_br_false i]
    fin_cases i
    · exact (congrArg (fun g : BoundedMeasurable Bool ↦ g false) hval0).trans (by norm_num [v0])
    · have hval1 : absorbingTwoStateGame.stationaryValue κ 1 = 0 := by
        symm
        refine absorbingTwoStateGame.stationaryValue_unique κ 1 ?_
        ext s
        change ∫ a, (absorbingTwoStateGame.playerMDP 1).actionValue
            (0 : BoundedMeasurable Bool) s a ∂jointStationaryKernel κ s = 0
        have : ∀ a : Fin 2 → Icc (0 : ℝ) 1,
            (absorbingTwoStateGame.playerMDP 1).actionValue
              (0 : BoundedMeasurable Bool) s a = 0 := by
          intro a
          change absorbingTwoStateGame.cost 1 s a +
            ((1 / 2 : NNReal) : ℝ) * ∫ _, (0 : ℝ) ∂_ = 0
          have hc : absorbingTwoStateGame.cost 1 s a = 0 := by cases s <;> rfl
          rw [hc]; simp
        simp_rw [this]; simp
      exact congrArg (fun g : BoundedMeasurable Bool ↦ g false) hval1
  have hnot_mpe : ¬ (∀ i : Fin 2, absorbingTwoStateGame.stationaryValue κ i =
      (absorbingTwoStateGame.bestResponseMDP κ i).optimalValueBM
        (absorbingTwoStateGame.continuous_bestResponseMDP_cost_right κ i)
        (absorbingTwoStateGame.setwiseContinuous_bestResponseMDP κ i)) := by
    intro hall
    have h0_eq := congrArg (fun g : BoundedMeasurable Bool ↦ g true) (hall 0)
    have h0_val : absorbingTwoStateGame.stationaryValue κ 0 true = 2 := by
      rw [hval0]; norm_num [v0]
    have hbr_le : (absorbingTwoStateGame.bestResponseMDP κ 0).optimalValueBM
        (absorbingTwoStateGame.continuous_bestResponseMDP_cost_right κ 0)
        (absorbingTwoStateGame.setwiseContinuous_bestResponseMDP κ 0) true ≤ 0 := by
      let M := absorbingTwoStateGame.bestResponseMDP κ 0
      let vstar := M.optimalValueBM
        (absorbingTwoStateGame.continuous_bestResponseMDP_cost_right κ 0)
        (absorbingTwoStateGame.setwiseContinuous_bestResponseMDP κ 0)
      have hfix : M.bellmanFun vstar true = vstar true :=
        congrArg (fun g : BoundedMeasurable Bool ↦ g true)
          (M.optimalValueBM_fixed
            (absorbingTwoStateGame.continuous_bestResponseMDP_cost_right κ 0)
            (absorbingTwoStateGame.setwiseContinuous_bestResponseMDP κ 0))
      have hle_a : vstar true ≤ M.actionValue vstar true a0 := by
        rw [← hfix]
        exact csInf_le ((M.isCompact_admissible true).image_of_continuousOn
          (M.continuous_actionValue_right
            (absorbingTwoStateGame.continuous_bestResponseMDP_cost_right κ 0)
            (absorbingTwoStateGame.setwiseContinuous_bestResponseMDP κ 0)
            vstar true).continuousOn).bddBelow
          ⟨a0, Set.mem_univ _, rfl⟩
      have hq : M.actionValue vstar true a0 = (1 / 2 : ℝ) * vstar true := by
        let νa : ProbabilityMeasure (Icc (0 : ℝ) 1) := ⟨Measure.dirac a0, inferInstance⟩
        have hbr := absorbingTwoStateGame.mixedDeviatePayoff_eq_integral_br κ 0 vstar true νa
        change _ = ∫ ai, M.actionValue vstar true ai ∂Measure.dirac a0 at hbr
        rw [integral_dirac] at hbr
        rw [← hbr]
        have hpi_eq : Measure.pi (Function.update (fun j : Fin 2 ↦ κ.kernel j true) 0
            (Measure.dirac a0)) = Measure.dirac (fun _ : Fin 2 ↦ a0) := by
          have : ∀ j : Fin 2, IsProbabilityMeasure
              (Function.update (fun j : Fin 2 ↦ κ.kernel j true) 0 (Measure.dirac a0) j) :=
            fun j ↦ by
              fin_cases j
              · change IsProbabilityMeasure
                  (Function.update (fun j : Fin 2 ↦ κ.kernel j true) 0 (Measure.dirac a0) 0)
                rw [Function.update_self]; infer_instance
              · change IsProbabilityMeasure
                  (Function.update (fun j : Fin 2 ↦ κ.kernel j true) 0 (Measure.dirac a0) 1)
                rw [Function.update_of_ne (by decide)]
                exact (κ.isMarkov 1).isProbabilityMeasure true
          refine Measure.pi_eq fun t ht ↦ ?_
          rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi ht)]
          by_cases hmem : ∀ j : Fin 2, a0 ∈ t j
          · rw [Set.indicator_of_mem (by simpa only [Set.mem_univ_pi] using hmem), Pi.one_apply]
            symm; refine Finset.prod_eq_one fun j _ ↦ ?_
            fin_cases j
            · change Function.update (fun j : Fin 2 ↦ κ.kernel j true) 0
                (Measure.dirac a0) 0 (t 0) = 1
              rw [Function.update_self, Measure.dirac_apply' _ (ht 0)]; simp [hmem 0]
            · change Function.update (fun j : Fin 2 ↦ κ.kernel j true) 0
                (Measure.dirac a0) 1 (t 1) = 1
              rw [Function.update_of_ne (by decide)]
              change Kernel.deterministic f₁ (measurable_of_countable f₁) true (t 1) = 1
              rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (ht 1)]; simp [f₁, hmem 1]
          · push Not at hmem; obtain ⟨j, hj⟩ := hmem
            have hnot : (fun _ : Fin 2 ↦ a0) ∉ Set.univ.pi t :=
              fun h ↦ hj (h j (Set.mem_univ j))
            rw [Set.indicator_of_notMem hnot]
            symm; refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
            fin_cases j
            · have hj0 : a0 ∉ t 0 := by simpa using hj
              change Function.update (fun j : Fin 2 ↦ κ.kernel j true) 0
                (Measure.dirac a0) 0 (t 0) = 0
              rw [Function.update_self, Measure.dirac_apply' _ (ht 0)]
              exact Set.indicator_of_notMem hj0 _
            · have hj1 : f₁ true ∉ t 1 := by simpa [f₁] using hj
              change Function.update (fun j : Fin 2 ↦ κ.kernel j true) 0
                (Measure.dirac a0) 1 (t 1) = 0
              rw [Function.update_of_ne (by decide)]
              change Kernel.deterministic f₁ (measurable_of_countable f₁) true (t 1) = 0
              rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (ht 1)]
              exact Set.indicator_of_notMem hj1 _
        have : ∀ j : Fin 2, IsProbabilityMeasure (κ.kernel j true) :=
          fun j ↦ (κ.isMarkov j).isProbabilityMeasure true
        change ∫ b, (absorbingTwoStateGame.playerMDP 0).actionValue vstar true b
          ∂Measure.pi (fun j ↦ (Function.update (fun j : Fin 2 ↦
            (⟨κ.kernel j true, inferInstance⟩ : ProbabilityMeasure (Icc (0 : ℝ) 1)))
            0 νa j : Measure (Icc (0 : ℝ) 1))) = _
        have hupd_eq : (fun j : Fin 2 ↦ (Function.update (fun j : Fin 2 ↦
              (⟨κ.kernel j true, inferInstance⟩ : ProbabilityMeasure (Icc (0 : ℝ) 1)))
              0 νa j : Measure (Icc (0 : ℝ) 1))) =
            Function.update (fun j : Fin 2 ↦ κ.kernel j true) 0 (Measure.dirac a0) := by
          funext j; dsimp only [Function.update]
          split_ifs with h
          · subst h; rfl
          · rfl
        rw [hupd_eq, hpi_eq, integral_dirac]
        change (a0 : ℝ) + ((1 / 2 : NNReal) : ℝ) *
          ∫ s', vstar s'
            ∂Kernel.deterministic (fun p : Bool × (Fin 2 → Icc (0 : ℝ) 1) ↦ p.1)
              measurable_fst (true, _) = _
        rw [Kernel.deterministic_apply, integral_dirac]
        norm_num [a0]
      linarith
    linarith
  exact ⟨κ, hnash, hnot_mpe⟩

end PolicySpaceNashCounterexample

end OptimizationDynamics.GeneralMarkovGame
