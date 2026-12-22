/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.FiniteOccupancy
import OptimizationDynamics.Game.MeanField.FiniteExistence
public import OptimizationDynamics.DecisionProcess.Finite.HistoryOptimality
import OptimizationDynamics.DecisionProcess.Finite.OccupancyPolicy
import OptimizationDynamics.DecisionProcess.Finite.Optimality
import OptimizationDynamics.DecisionProcess.Finite.OccupancyGeometry
import OptimizationDynamics.Foundations.Topology.FixedPoint.FiniteDimensional
import OptimizationDynamics.Meta.Provenance

/-!
# Finite mean-field equilibria with population-dependent transitions

The original family of finite representative-agent MDPs has continuous costs and
transition probabilities and a common strict discount. The actual optimal Bellman
value is continuous by its original contraction and finite action minima. Original
flow and optimal-cost equations then give a closed optimal-occupancy graph.

Kakutani on a common occupancy box constructs an actual self-consistent optimum.
Original occupancy reconstruction supplies a stationary randomized policy and its
actual full-history deviation guarantee at the constructed population. Population
means the normalized discounted occupation law, of mass one, for the prescribed
initial law. It is not asserted to equal every one-time state marginal.
-/

@[expose] public section

noncomputable section

open Finset Set Filter Topology
open OptimizationDynamics

namespace OptimizationDynamics.FiniteMeanFieldGame.LawDependent

variable {X S : Type*} [TopologicalSpace X] {A : S → Type*}
  [Fintype S] [∀ s, Fintype (A s)]

variable [∀ s, Nonempty (A s)]

private theorem continuous_optimalValue (M : X → FiniteMDP S A)
    (γ : NNReal) (hγ : ∀ x, (M x).discount = γ)
    (hc : ∀ s a, Continuous (fun x ↦ (M x).cost s a))
    (hK : ∀ s a t, Continuous (fun x ↦ (M x).transition s a t)) :
    Continuous (fun x ↦ (M x).optimalValue) := by
  have hop (v : S → ℝ) : Continuous (fun x ↦ (M x).bellmanOperator v) := by
    apply continuous_pi
    intro s
    apply Continuous.finset_inf'_apply univ_nonempty
    intro a _
    simp only [FiniteMDP.actionValue, FiniteProbability.expectation, hγ]
    exact (hc s a).add (continuous_const.mul
      (continuous_finsetSum _ fun t _ ↦ (hK s a t).mul continuous_const))
  apply continuous_iff_continuousAt.mpr
  intro x₀
  let v₀ := (M x₀).optimalValue
  have hbound (x : X) : dist (M x).optimalValue v₀ ≤
      dist v₀ ((M x).bellmanOperator v₀) / (1 - (γ : ℝ)) := by
    have h := (M x).bellmanOperator_contracting.dist_le_of_fixedPoint v₀ (M x).optimalValue_fixed
    rw [dist_comm, hγ] at h
    exact h
  have hlim : Tendsto (fun x ↦ dist v₀ ((M x).bellmanOperator v₀) / (1 - (γ : ℝ)))
      (𝓝 x₀) (𝓝 0) := by
    have hconst : Continuous (fun _ : X ↦ v₀) := continuous_const
    have h := ((hconst.dist (hop v₀)).div_const (1 - (γ : ℝ))).tendsto x₀
    simpa only [v₀, FiniteMDP.optimalValue_fixed, dist_self, zero_div] using h
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ ↦ dist_nonneg) hbound hlim

private def Opt (M : FiniteMDP S A) (μ : S → ℝ) (x : (s : S) → A s → ℝ) : Prop :=
  M.IsOccupancy μ x ∧ M.occupancyCost x = FiniteProbability.expectation μ M.optimalValue

private theorem Opt.nonempty (M : FiniteMDP S A) {μ : S → ℝ} (hμ : μ ∈ simplex S) :
    ∃ x, Opt M μ x := by
  refine ⟨M.occupancy M.optimalPolicy μ, M.occupancy_feasible _ hμ, ?_⟩
  rw [M.occupancyCost_eq_policyValue _ hμ, M.policyValue_optimalPolicy]

private theorem Opt.isMinOn (M : FiniteMDP S A) {μ : S → ℝ}
    {x : (s : S) → A s → ℝ} (hx : Opt M μ x) :
    IsMinOn M.occupancyCost {y | M.IsOccupancy μ y} x := by
  intro y hy
  change M.occupancyCost x ≤ M.occupancyCost y
  rw [hx.2]
  exact hy.weak_duality M M.optimalValue_isBellmanSubsolution

private theorem Opt.convex (M : FiniteMDP S A) (μ : S → ℝ) :
    Convex ℝ {x | Opt M μ x} := by
  intro x hx y hy a b ha hb hab
  refine ⟨(M.convex_setOf_isOccupancy μ) hx.1 hy.1 ha hb hab, ?_⟩
  have he : M.occupancyCost (a • x + b • y) =
      a * M.occupancyCost x + b * M.occupancyCost y := by
    simp only [FiniteMDP.occupancyCost, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  rw [he, hx.2, hy.2, ← add_mul, hab, one_mul]

private theorem Opt.closedGraph (M : X → FiniteMDP S A)
    (γ : NNReal) (hγ : ∀ x, (M x).discount = γ)
    (hc : ∀ s a, Continuous (fun x ↦ (M x).cost s a))
    (hK : ∀ s a t, Continuous (fun x ↦ (M x).transition s a t)) (μ : S → ℝ) :
    IsClosed {z : X × ((s : S) → A s → ℝ) | Opt (M z.1) μ z.2} := by
  have hV := continuous_optimalValue M γ hγ hc hK
  have hc' (s : S) (a : A s) :
      Continuous (fun z : X × ((s : S) → A s → ℝ) ↦ (M z.1).cost s a) :=
    (hc s a).comp continuous_fst
  have hK' (s : S) (a : A s) (t : S) :
      Continuous (fun z : X × ((s : S) → A s → ℝ) ↦ (M z.1).transition s a t) :=
    (hK s a t).comp continuous_fst
  have hV' (s : S) :
      Continuous (fun z : X × ((s : S) → A s → ℝ) ↦ (M z.1).optimalValue s) :=
    ((continuous_apply s).comp hV).comp continuous_fst
  have hpos : IsClosed {z : X × ((s : S) → A s → ℝ) | ∀ s a, 0 ≤ z.2 s a} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun s ↦ isClosed_iInter fun a ↦
      isClosed_le continuous_const (by fun_prop)
  have hflow : IsClosed {z : X × ((s : S) → A s → ℝ) | ∀ t,
      (∑ a, z.2 t a) = μ t + (γ : ℝ) * ∑ s, ∑ a, z.2 s a * (M z.1).transition s a t} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun t ↦ isClosed_eq (by fun_prop) (by fun_prop)
  have hcost : IsClosed {z : X × ((s : S) → A s → ℝ) |
      (∑ s, ∑ a, z.2 s a * (M z.1).cost s a) = ∑ s, μ s * (M z.1).optimalValue s} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  simpa only [Opt, FiniteMDP.IsOccupancy, hγ, FiniteMDP.occupancyCost,
    FiniteProbability.expectation, Set.ofPred_and] using (hpos.inter hflow).inter hcost

private theorem exists_self_consistent_optimum
    (M : ((s : S) → A s → ℝ) → FiniteMDP S A)
    (γ : NNReal) (hγ : ∀ x, (M x).discount = γ)
    (hc : ∀ s a, Continuous (fun x ↦ (M x).cost s a))
    (hK : ∀ s a t, Continuous (fun x ↦ (M x).transition s a t))
    {μ : S → ℝ} (hμ : μ ∈ simplex S) : ∃ x, Opt (M x) μ x := by
  let E := (s : S) → A s → ℝ
  have hg : γ < 1 := by rw [← hγ 0]; exact (M 0).discount_lt_one
  have hgR : (γ : ℝ) < 1 := hg
  let R : ℝ := 1 / (1 - (γ : ℝ))
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  let D : Set E := Set.Icc 0 (fun _ _ ↦ R)
  have hne : D.Nonempty := ⟨0, le_rfl, fun _ _ ↦ hR⟩
  let F : E → Set E := fun x ↦ {y | Opt (M x) μ y}
  have hgraph : IsClosed {z : D × E | z.2 ∈ F z.1} :=
    (Opt.closedGraph M γ hγ hc hK μ).preimage
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hmaps : ∀ x ∈ D, F x ⊆ D := by
    intro x _ y hy
    refine ⟨hy.1.1, fun s a ↦ ?_⟩
    have hb := hy.1.le_total_mass (M x) s a
    simpa only [hμ.2, hγ, R] using hb
  obtain ⟨x, _, hx⟩ := kakutani_fixedPoint (convex_Icc _ _) isCompact_Icc hne hgraph hmaps
    (fun x _ ↦ Opt.convex (M x) μ) (fun x _ ↦ Opt.nonempty (M x) hμ)
  exact ⟨x, hx⟩

/-- The probability normalization of a discounted state occupation vector. -/
def normalizedPopulation (γ : NNReal) (x : (s : S) → A s → ℝ) : S → ℝ :=
  (1 - (γ : ℝ)) • FiniteMeanFieldGame.population x

omit [Fintype S] [∀ s, Nonempty (A s)] in
/-- Normalized population marginalization is continuous in the actual occupancy. -/
theorem continuous_normalizedPopulation (γ : NNReal) :
    Continuous (normalizedPopulation (S := S) (A := A) γ) := by
  exact (FiniteMeanFieldGame.continuous_population (S := S) (A := A)).const_smul (1 - (γ : ℝ))

omit [∀ s, Nonempty (A s)] in
/-- Original discounted flow and initial probability mass derive the population's mass one. -/
theorem normalizedPopulation_mem (γ : NNReal) (M : FiniteMDP S A) (hγ : M.discount = γ)
    {μ : S → ℝ} (hμ : μ ∈ simplex S) {x : (s : S) → A s → ℝ} (hx : M.IsOccupancy μ x) :
    normalizedPopulation γ x ∈ simplex S := by
  have hg : (γ : ℝ) < 1 := by rw [← hγ]; exact M.discount_lt_one
  refine ⟨fun s ↦ mul_nonneg (by positivity) (sum_nonneg fun a _ ↦ hx.1 s a), ?_⟩
  simp only [normalizedPopulation, Pi.smul_apply, smul_eq_mul, ← mul_sum,
    FiniteMeanFieldGame.population]
  rw [hx.total_mass M, hμ.2, hγ]
  field_simp [(sub_pos.mpr hg).ne']

private theorem exists_law_equilibrium
    (G : (S → ℝ) → FiniteMDP S A) (γ : NNReal) (hγ : ∀ q, (G q).discount = γ)
    (hc : ∀ s a, Continuous (fun q ↦ (G q).cost s a))
    (hK : ∀ s a t, Continuous (fun q ↦ (G q).transition s a t))
    {μ : S → ℝ} (hμ : μ ∈ simplex S) :
    ∃ (q : S → ℝ), q ∈ simplex S ∧ ∃ π : StationaryPolicy S A,
      normalizedPopulation γ ((G q).occupancy π μ) = q ∧
      Opt (G q) μ ((G q).occupancy π μ) := by
  let M := fun x ↦ G (normalizedPopulation (A := A) γ x)
  obtain ⟨x, hx⟩ := exists_self_consistent_optimum M γ (fun x ↦ hγ _)
    (fun s a ↦ (hc s a).comp (continuous_normalizedPopulation γ))
    (fun s a t ↦ (hK s a t).comp (continuous_normalizedPopulation γ)) hμ
  let q := normalizedPopulation γ x
  let π := (G q).policyOfOccupancy hx.1
  have he : (G q).occupancy π μ = x := (G q).occupancy_policyOfOccupancy hμ hx.1
  refine ⟨q, normalizedPopulation_mem γ (G q) (hγ q) hμ hx.1, π, ?_, ?_⟩
  · rw [he]
  · rw [he]
    exact hx

/-- Original continuous population-dependent costs and transitions construct a
consistent normalized population and an actual stationary randomized policy which
beats every randomized full-history deviation at that same frozen population. -/
@[main_result, folklore]
theorem exists_equilibrium_policy
    (G : (S → ℝ) → FiniteMDP S A) (γ : NNReal) (hγ : ∀ q, (G q).discount = γ)
    (hc : ∀ s a, Continuous (fun q ↦ (G q).cost s a))
    (hK : ∀ s a t, Continuous (fun q ↦ (G q).transition s a t))
    {μ : S → ℝ} (hμ : μ ∈ simplex S) :
    ∃ (q : S → ℝ), q ∈ simplex S ∧ ∃ π : StationaryPolicy S A,
      normalizedPopulation γ ((G q).occupancy π μ) = q ∧
      ∀ σ : FullHistoryPolicy A, (G q).historyReturn (fun _ _ ↦ π) μ ≤ (G q).historyReturn σ μ := by
  obtain ⟨q, hq, π, hcons, hopt⟩ := exists_law_equilibrium G γ hγ hc hK hμ
  refine ⟨q, hq, π, hcons, fun σ ↦ ?_⟩
  rw [(G q).historyReturn_stationary π hμ, ← (G q).occupancyCost_eq_policyValue π hμ, hopt.2]
  exact (G q).optimalValue_le_historyReturn σ hμ

/-- Self-consistency and original feasible-occupancy optimality with the transition
law frozen at the normalized population generated by that same occupancy. -/
def IsEquilibrium (G : (S → ℝ) → FiniteMDP S A) (γ : NNReal) (μ : S → ℝ)
    (x : (s : S) → A s → ℝ) : Prop :=
  let M := G (normalizedPopulation γ x)
  M.IsOccupancy μ x ∧ IsMinOn M.occupancyCost {y | M.IsOccupancy μ y} x

/-- Original continuous finite costs, transition rows and common strict discount
construct a self-consistent optimal occupancy. No population fixed point,
response correspondence, value continuity or optimizer certificate is supplied. -/
@[main_result, folklore]
theorem exists_equilibrium
    (G : (S → ℝ) → FiniteMDP S A) (γ : NNReal) (hγ : ∀ q, (G q).discount = γ)
    (hc : ∀ s a, Continuous (fun q ↦ (G q).cost s a))
    (hK : ∀ s a t, Continuous (fun q ↦ (G q).transition s a t))
    {μ : S → ℝ} (hμ : μ ∈ simplex S) : ∃ x, IsEquilibrium G γ μ x := by
  obtain ⟨q, hq, π, hcons, hopt⟩ := exists_law_equilibrium G γ hγ hc hK hμ
  refine ⟨(G q).occupancy π μ, ?_⟩
  dsimp only [IsEquilibrium]
  rw [hcons]
  exact ⟨hopt.1, Opt.isMinOn (G q) hopt⟩

/-- Any stationary policy realizing an actual equilibrium occupancy satisfies the
full-history representative-agent guarantee at its own frozen population. -/
@[main_result, folklore]
theorem IsEquilibrium.historyReturn_le
    (G : (S → ℝ) → FiniteMDP S A) (γ : NNReal)
    {μ : S → ℝ} (hμ : μ ∈ simplex S) {x : (s : S) → A s → ℝ}
    (hx : IsEquilibrium G γ μ x) (π : StationaryPolicy S A)
    (hπ : (G (normalizedPopulation γ x)).occupancy π μ = x) (σ : FullHistoryPolicy A) :
    (G (normalizedPopulation γ x)).historyReturn (fun _ _ ↦ π) μ ≤
      (G (normalizedPopulation γ x)).historyReturn σ μ := by
  let M := G (normalizedPopulation γ x)
  have hmin := hx.2 (M.occupancy_feasible M.optimalPolicy hμ)
  change M.occupancyCost x ≤ M.occupancyCost (M.occupancy M.optimalPolicy μ) at hmin
  rw [M.occupancyCost_eq_policyValue _ hμ, M.policyValue_optimalPolicy] at hmin
  rw [M.historyReturn_stationary π hμ, ← M.occupancyCost_eq_policyValue π hμ, hπ]
  exact hmin.trans (M.optimalValue_le_historyReturn σ hμ)

end OptimizationDynamics.FiniteMeanFieldGame.LawDependent
