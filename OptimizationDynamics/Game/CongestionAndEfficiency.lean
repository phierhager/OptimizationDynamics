/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Potential
public import Mathlib.Analysis.Calculus.Deriv.Basic
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OptimizationDynamics.VI.Existence

/-!
# Congestion games, Wardrop equilibria, and price of anarchy

This module formalizes discrete atomic congestion games, nonatomic Wardrop routing equilibria,
and worst-case and best-case equilibrium efficiency bounds:

1. **Discrete congestion games** (`CongestionGame`, `CongestionGame.rosenthalPotential`): every
   finite congestion game admits Rosenthal's exact potential, hence possesses a pure Nash
   equilibrium and the finite improvement property.
2. **Nonatomic Wardrop routing** (`WardropModel`, `IsWardropEquilibrium`,
   `WardropModel.beckmannPotential`): Wardrop equilibria are characterized as solutions of a
   continuous Stampacchia variational inequality, exist unconditionally under continuous edge
   latencies, and coincide with minimizers of Beckmann's convex potential when latencies are
   nondecreasing.
3. **Price of anarchy and stability** (`IsSmooth`, `poa_bound_of_isSmooth`,
   `exists_pureNash_pos_bound_of_potential_sandwich`): Roughgarden's `(λ, μ)`-smoothness framework
   yields `PoA ≤ λ / (1 - μ)`, while a potential sandwich yields `PoS ≤ b / a`. Applied to
   nonnegative nondecreasing affine latencies, these yield `PoA ≤ 5 / 2` and `PoS ≤ 2` for discrete
   congestion games and `PoA ≤ 4 / 3` for general multi-commodity Wardrop routing models.
-/

@[expose] public section

open Filter Set Topology

namespace OptimizationDynamics.Game

section CongestionGames

/-- A finite atomic congestion game over a ground set of resources `resources`. Each player `i`
chooses a finite subset of `resources` from `strategies i`, and pays the sum of resource costs
evaluated at the total number of users on each chosen resource. -/
structure CongestionGame (ι R : Type*) [DecidableEq ι] [DecidableEq R] where
  /-- Ground set of shared resources. -/
  resources : Finset R
  /-- Finite set of admissible resource subsets for each player. -/
  strategies : ι → Finset (Finset R)
  subset_resources : ∀ i, ∀ s ∈ strategies i, s ⊆ resources
  strategies_nonempty : ∀ i, (strategies i).Nonempty
  /-- Per-resource latency function `cost r k` when `k` players use `r`. -/
  cost : R → ℕ → ℝ

namespace CongestionGame

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq R]

/-- Number of players whose chosen resource set contains `r`. -/
def congestion (_C : CongestionGame ι R) (x : ι → Finset R) (r : R) : ℕ :=
  (Finset.univ.filter fun i ↦ r ∈ x i).card

/-- Player `i`'s total cost in `C` at profile `x`. -/
def loss (C : CongestionGame ι R) (i : ι) (x : ι → Finset R) : ℝ :=
  ∑ r ∈ x i, C.cost r (C.congestion x r)

/-- View a congestion game `C` as a normal-form `Game`. -/
def toGame (C : CongestionGame ι R) : Game ι (fun _ ↦ Finset R) where
  strategies i := ↑(C.strategies i)
  loss := C.loss

lemma congestion_eq_leaveOut_add (C : CongestionGame ι R) (x : ι → Finset R) (i : ι)
    (s : Finset R) (r : R) :
    C.congestion (deviate x i s) r =
      (Finset.univ.filter fun j ↦ j ≠ i ∧ r ∈ x j).card + (if r ∈ s then 1 else 0) := by
  classical
  have hsplit : Finset.univ.filter (fun j ↦ r ∈ deviate x i s j) =
      (Finset.univ.filter (fun j ↦ j ≠ i ∧ r ∈ x j)) ∪
        (if r ∈ s then {i} else ∅) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj : j = i
    · subst hj
      simp only [ne_eq, not_true_eq_false, false_and, false_or, deviate_same]
      split_ifs <;> simp_all
    · simp only [ne_eq, hj, not_false_eq_true, true_and, deviate_of_ne _ hj]
      split_ifs <;> simp [hj]
  have hdisj : Disjoint (Finset.univ.filter (fun j ↦ j ≠ i ∧ r ∈ x j))
      (if r ∈ s then ({i} : Finset ι) else ∅) := by
    rw [Finset.disjoint_left]
    intro j hj hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    split_ifs at hmem with hr
    · simp only [Finset.mem_singleton] at hmem
      exact hj.1 hmem
    · simp at hmem
  rw [congestion, hsplit, Finset.card_union_of_disjoint hdisj]
  split_ifs <;> simp

/-- Rosenthal's exact potential function for a congestion game `C`. -/
def rosenthalPotential (C : CongestionGame ι R) (x : ι → Finset R) : ℝ :=
  ∑ r ∈ C.resources, ∑ k ∈ Finset.range (C.congestion x r), C.cost r (k + 1)

/-- **Rosenthal's potential theorem.** Every finite atomic congestion game admits Rosenthal's
function as an exact potential on its feasible strategy profiles. -/
@[main_result, folklore]
theorem isPotential_rosenthalPotential (C : CongestionGame ι R) :
    C.toGame.IsPotential C.rosenthalPotential := by
  intro x hx i s' hs'
  have hx_sub : x i ⊆ C.resources := C.subset_resources i (x i) ((C.toGame.mem_profiles.mp hx) i)
  have hs'_sub : s' ⊆ C.resources := C.subset_resources i s' hs'
  let c₀ : R → ℕ := fun r ↦ (Finset.univ.filter fun j ↦ j ≠ i ∧ r ∈ x j).card
  have hdev : ∀ (s : Finset R) (r : R),
      ∑ k ∈ Finset.range (C.congestion (deviate x i s) r), C.cost r (k + 1) =
        (∑ k ∈ Finset.range (c₀ r), C.cost r (k + 1)) +
          if r ∈ s then C.cost r (c₀ r + 1) else 0 := by
    intro s r
    rw [C.congestion_eq_leaveOut_add x i s r]
    split_ifs with hr
    · rw [Finset.sum_range_succ]
    · simp [c₀]
  have hxx : deviate x i (x i) = x := by
    funext j
    by_cases hj : j = i
    · rw [hj, deviate_same]
    · rw [deviate_of_ne _ hj]
  have hpot_diff : C.rosenthalPotential (deviate x i s') - C.rosenthalPotential x =
      (∑ r ∈ C.resources, if r ∈ s' then C.cost r (c₀ r + 1) else 0) -
        (∑ r ∈ C.resources, if r ∈ x i then C.cost r (c₀ r + 1) else 0) := by
    have h1 : C.rosenthalPotential (deviate x i s') =
        (∑ r ∈ C.resources, ∑ k ∈ Finset.range (c₀ r), C.cost r (k + 1)) +
          ∑ r ∈ C.resources, if r ∈ s' then C.cost r (c₀ r + 1) else 0 := by
      simp only [rosenthalPotential, hdev s', Finset.sum_add_distrib]
    have h0 : C.rosenthalPotential x =
        (∑ r ∈ C.resources, ∑ k ∈ Finset.range (c₀ r), C.cost r (k + 1)) +
          ∑ r ∈ C.resources, if r ∈ x i then C.cost r (c₀ r + 1) else 0 := by
      conv_lhs => rw [← hxx]
      simp only [rosenthalPotential, hdev (x i), Finset.sum_add_distrib]
    linarith
  have hloss_dev : ∀ s : Finset R, s ⊆ C.resources →
      C.toGame.loss i (deviate x i s) =
        ∑ r ∈ C.resources, if r ∈ s then C.cost r (c₀ r + 1) else 0 := by
    intro s hs_sub
    change (∑ r ∈ deviate x i s i, C.cost r (C.congestion (deviate x i s) r)) = _
    rw [deviate_same, ← Finset.sum_filter]
    have hfilt : C.resources.filter (fun r ↦ r ∈ s) = s := by
      ext r; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hs_sub h, h⟩⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [C.congestion_eq_leaveOut_add x i s r]
    simp [hr, c₀]
  have hloss_s' := hloss_dev s' hs'_sub
  have hloss_x : C.toGame.loss i x =
      ∑ r ∈ C.resources, if r ∈ x i then C.cost r (c₀ r + 1) else 0 := by
    simpa [hxx] using hloss_dev (x i) hx_sub
  rw [hloss_s', hloss_x, hpot_diff]

lemma toGame_profiles_finite (C : CongestionGame ι R) : C.toGame.profiles.Finite :=
  Set.Finite.pi fun i ↦ (C.strategies i).finite_toSet

lemma toGame_profiles_nonempty (C : CongestionGame ι R) : C.toGame.profiles.Nonempty := by
  classical
  refine ⟨fun i ↦ Classical.choose (C.strategies_nonempty i),
    C.toGame.mem_profiles.mpr fun i ↦ ?_⟩
  exact Classical.choose_spec (C.strategies_nonempty i)

/-- **Pure Nash existence in congestion games.** Every finite atomic congestion game has at least
one pure Nash equilibrium. -/
@[main_result, folklore]
theorem exists_pureNashEquilibrium (C : CongestionGame ι R) :
    ∃ x, C.toGame.IsNashEquilibrium x :=
  C.isPotential_rosenthalPotential.isOrdinalPotential.exists_pureNashEquilibrium
    C.toGame_profiles_finite C.toGame_profiles_nonempty

/-- **Finite improvement property in congestion games.** No finite congestion game admits an
infinite sequence of strict unilateral improvement steps starting from a feasible profile. -/
@[main_result, folklore]
theorem finite_improvement_property (C : CongestionGame ι R) :
    ¬ ∃ f : ℕ → (ι → Finset R), f 0 ∈ C.toGame.profiles ∧
      ∀ n, C.toGame.IsImprovementStep (f n) (f (n + 1)) :=
  C.isPotential_rosenthalPotential.isOrdinalPotential.not_exists_forall_isImprovementStep
    C.toGame_profiles_finite

end CongestionGame

end CongestionGames

section WardropEquilibria

/-- A multi-commodity nonatomic routing network (`WardropModel`) with origin-destination pairs `K`,
edges `E`, and routes/paths `P`. Each route `p` serves OD pair `od p` and traverses edge subset
`edges p`. -/
structure WardropModel (K E P : Type*) [Fintype K] [Fintype E] [Fintype P] where
  /-- Origin-destination pair served by each route. -/
  od : P → K
  /-- Nonnegative traffic demand of each origin-destination pair. -/
  demand : K → ℝ
  demand_nonneg : ∀ k, 0 ≤ demand k
  hasPath : ∀ k, ∃ p, od p = k
  /-- Edges traversed by each route. -/
  edges : P → Finset E
  /-- Flow-dependent edge latency function. -/
  latency : E → ℝ → ℝ

namespace WardropModel

variable {K E P : Type*} [Fintype K] [Fintype E] [Fintype P]

/-- Total flow traversing edge `e` under path flow `f`. -/
def edgeLoad [DecidableEq E] (W : WardropModel K E P) (f : P → ℝ) (e : E) : ℝ :=
  ∑ p : P, if e ∈ W.edges p then f p else 0

/-- Continuous linear functional computing the flow traversing edge `e`. -/
noncomputable def edgeLoadCLM [DecidableEq E] (W : WardropModel K E P) (e : E) :
    (P → ℝ) →L[ℝ] ℝ :=
  ∑ p : P, if e ∈ W.edges p then ContinuousLinearMap.proj (R := ℝ) p else 0

@[simp]
lemma edgeLoadCLM_apply [DecidableEq E] (W : WardropModel K E P) (e : E) (f : P → ℝ) :
    W.edgeLoadCLM e f = W.edgeLoad f e := by
  simp only [edgeLoadCLM, edgeLoad, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs <;> simp

lemma continuous_edgeLoad [DecidableEq E] (W : WardropModel K E P) (e : E) :
    Continuous fun f ↦ W.edgeLoad f e := by
  simp only [edgeLoad]
  refine continuous_finsetSum _ fun p _ ↦ ?_
  by_cases h : e ∈ W.edges p
  · simp [h, continuous_apply]
  · simp [h, continuous_const]

/-- Latency experienced on route `p` under flow `f`. -/
def pathLatency [DecidableEq E] (W : WardropModel K E P) (f : P → ℝ) (p : P) : ℝ :=
  ∑ e ∈ W.edges p, W.latency e (W.edgeLoad f e)

/-- The set of feasible nonnegative multi-commodity path flows matching every OD demand. -/
def feasibleFlows [DecidableEq K] (W : WardropModel K E P) : Set (P → ℝ) :=
  {f | (∀ p, 0 ≤ f p) ∧
    ∀ k, (∑ p ∈ Finset.univ.filter (fun p ↦ W.od p = k), f p) = W.demand k}

lemma edgeLoad_nonneg [DecidableEq K] [DecidableEq E] {W : WardropModel K E P} {f : P → ℝ}
    (hf : f ∈ W.feasibleFlows) (e : E) :
    0 ≤ W.edgeLoad f e :=
  Finset.sum_nonneg fun p _ ↦ by split_ifs <;> [exact hf.1 p; exact le_rfl]

lemma feasibleFlows_convex [DecidableEq K] (W : WardropModel K E P) : Convex ℝ W.feasibleFlows := by
  intro f hf g hg a b ha hb hab
  refine ⟨fun p ↦ add_nonneg (mul_nonneg ha (hf.1 p)) (mul_nonneg hb (hg.1 p)), fun k ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hf.2 k, hg.2 k]
  linear_combination W.demand k * hab

lemma feasibleFlows_nonempty [DecidableEq K] (W : WardropModel K E P) :
    W.feasibleFlows.Nonempty := by
  classical
  let rep : K → P := fun k ↦ Classical.choose (W.hasPath k)
  have hrep : ∀ k, W.od (rep k) = k := fun k ↦ Classical.choose_spec (W.hasPath k)
  refine ⟨fun p ↦ if p = rep (W.od p) then W.demand (W.od p) else 0, fun p ↦ ?_, fun k ↦ ?_⟩
  · dsimp only
    split_ifs
    · exact W.demand_nonneg _
    · exact le_rfl
  · rw [Finset.sum_eq_single (rep k)]
    · simp [hrep k]
    · intro p hp hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      split_ifs with heq
      · exact absurd (heq.trans (congrArg rep hp)) hne
      · rfl
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (rep k), hrep k⟩) hnot

lemma feasibleFlows_isCompact [DecidableEq K] (W : WardropModel K E P) :
    IsCompact W.feasibleFlows := by
  let B : Set (P → ℝ) := Set.univ.pi fun p ↦ Set.Icc 0 (W.demand (W.od p))
  have hB : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : W.feasibleFlows ⊆ B := by
    intro f hf p _
    refine ⟨hf.1 p, ?_⟩
    calc
      f p ≤ ∑ q ∈ Finset.univ.filter (fun q ↦ W.od q = W.od p), f q := by
        refine Finset.single_le_sum (fun q _ ↦ hf.1 q) ?_
        simp
      _ = W.demand (W.od p) := hf.2 (W.od p)
  have hclosed : IsClosed W.feasibleFlows := by
    have heq : W.feasibleFlows =
        (⋂ p : P, {f : P → ℝ | 0 ≤ f p}) ∩
          (⋂ k : K, {f : P → ℝ |
            (∑ p ∈ Finset.univ.filter (fun p ↦ W.od p = k), f p) = W.demand k}) := by
      ext f
      simp [feasibleFlows, Set.mem_iInter]
    rw [heq]
    refine IsClosed.inter (isClosed_iInter fun p ↦ ?_) (isClosed_iInter fun k ↦ ?_)
    · exact isClosed_le continuous_const (continuous_apply p)
    · exact isClosed_eq (continuous_finsetSum _ fun p _ ↦ continuous_apply p) continuous_const
  exact hB.of_isClosed_subset hclosed hsub

/-- **Wardrop equilibrium.** A feasible flow `f` satisfies Wardrop's first principle if every route
carrying positive flow has minimum latency among all routes serving the same OD pair. -/
def IsWardropEquilibrium [DecidableEq K] [DecidableEq E] (W : WardropModel K E P)
    (f : P → ℝ) : Prop :=
  f ∈ W.feasibleFlows ∧
    ∀ ⦃k : K⦄ ⦃p q : P⦄, W.od p = k → W.od q = k → 0 < f p → W.pathLatency f p ≤ W.pathLatency f q

/-- Path-latency vector viewed as a continuous linear functional (`StrongDual ℝ (P → ℝ)`). -/
noncomputable def latencyDual [DecidableEq E] (W : WardropModel K E P) (f : P → ℝ) :
    StrongDual ℝ (P → ℝ) :=
  ∑ p : P, W.pathLatency f p • ContinuousLinearMap.proj (R := ℝ) p

@[simp]
lemma latencyDual_apply [DecidableEq E] (W : WardropModel K E P) (f v : P → ℝ) :
    W.latencyDual f v = ∑ p : P, W.pathLatency f p * v p := by
  simp [latencyDual, smul_eq_mul]

/-- **Beckmann–Wardrop variational characterization.** A feasible flow is a Wardrop equilibrium if
and only if it solves the Stampacchia variational inequality of the path-latency operator over the
feasible flow polytope. -/
@[main_result, folklore]
theorem isWardropEquilibrium_iff_isVISolution [DecidableEq K] [DecidableEq E]
    (W : WardropModel K E P) (f : P → ℝ) :
    W.IsWardropEquilibrium f ↔
      OptimizationDynamics.VI.IsVISolution W.latencyDual W.feasibleFlows f := by
  classical
  constructor
  · rintro ⟨hf, hward⟩
    refine ⟨hf, fun g hg ↦ ?_⟩
    rw [latencyDual_apply]
    have hsplit : ∀ h : P → ℝ,
        (∑ p : P, W.pathLatency f p * h p) =
          ∑ k : K, ∑ p ∈ Finset.univ.filter (fun p ↦ W.od p = k), W.pathLatency f p * h p := by
      intro h
      rw [← Finset.sum_fiberwise (s := Finset.univ) (g := W.od)]
    simp only [Pi.sub_apply]
    have hsub : (∑ p : P, W.pathLatency f p * (g p - f p)) =
        (∑ p : P, W.pathLatency f p * g p) - ∑ p : P, W.pathLatency f p * f p := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hsub, sub_nonneg, hsplit f, hsplit g]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hfk := hf.2 k
    have hgk := hg.2 k
    by_cases hpos : ∃ p₀ : P, W.od p₀ = k ∧ 0 < f p₀
    · obtain ⟨p₀, hp₀, hf₀⟩ := hpos
      have hmin_le : ∀ q ∈ Finset.univ.filter (fun p ↦ W.od p = k),
          W.pathLatency f p₀ ≤ W.pathLatency f q := by
        intro q hq
        rw [Finset.mem_filter] at hq
        exact hward hp₀ hq.2 hf₀
      have heq_f : ∑ p ∈ Finset.univ.filter (fun p ↦ W.od p = k), W.pathLatency f p * f p =
          W.pathLatency f p₀ * W.demand k := by
        calc
          ∑ p ∈ Finset.univ.filter (fun p ↦ W.od p = k), W.pathLatency f p * f p
              = ∑ p ∈ Finset.univ.filter (fun p ↦ W.od p = k), W.pathLatency f p₀ * f p := by
                refine Finset.sum_congr rfl fun p hp ↦ ?_
                rw [Finset.mem_filter] at hp
                rcases lt_or_eq_of_le (hf.1 p) with hfp | hfp
                · have h1 := hward hp.2 hp₀ hfp
                  have h2 := hward hp₀ hp.2 hf₀
                  rw [le_antisymm h1 h2]
                · simp [← hfp]
          _ = W.pathLatency f p₀ * ∑ p ∈ Finset.univ.filter (fun p ↦ W.od p = k), f p := by
                rw [← Finset.mul_sum]
          _ = W.pathLatency f p₀ * W.demand k := by rw [hfk]
      have hle_g : W.pathLatency f p₀ * W.demand k ≤
          ∑ q ∈ Finset.univ.filter (fun p ↦ W.od p = k), W.pathLatency f q * g q := by
        calc
          W.pathLatency f p₀ * W.demand k
              = W.pathLatency f p₀ * ∑ q ∈ Finset.univ.filter (fun p ↦ W.od p = k), g q := by
                rw [hgk]
          _ = ∑ q ∈ Finset.univ.filter (fun p ↦ W.od p = k), W.pathLatency f p₀ * g q := by
                rw [Finset.mul_sum]
          _ ≤ ∑ q ∈ Finset.univ.filter (fun p ↦ W.od p = k), W.pathLatency f q * g q := by
                refine Finset.sum_le_sum fun q hq ↦
                  mul_le_mul_of_nonneg_right (hmin_le q hq) (hg.1 q)
      exact heq_f.le.trans hle_g
    · push Not at hpos
      have hf_zero : ∀ p ∈ Finset.univ.filter (fun p ↦ W.od p = k), f p = 0 := by
        intro p hp
        rw [Finset.mem_filter] at hp
        exact le_antisymm (hpos p hp.2) (hf.1 p)
      have hdem0 : W.demand k = 0 := by
        rw [← hfk]
        exact Finset.sum_eq_zero fun p hp ↦ hf_zero p hp
      have hg_zero : ∀ q ∈ Finset.univ.filter (fun p ↦ W.od p = k), g q = 0 := by
        intro q hq
        have hg_sum : ∑ p ∈ Finset.univ.filter (fun p ↦ W.od p = k), g p = 0 :=
          hgk.trans hdem0
        exact (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ hg.1 p).mp hg_sum q hq
      rw [Finset.sum_eq_zero (fun p hp ↦ by simp [hf_zero p hp]),
        Finset.sum_eq_zero (fun q hq ↦ by simp [hg_zero q hq])]
  · rintro ⟨hf, hvi⟩
    refine ⟨hf, fun k p q hp hq hfp ↦ ?_⟩
    by_cases hpq : p = q
    · subst hpq; exact le_rfl
    · let g : P → ℝ := fun r ↦ if r = p then 0 else if r = q then f q + f p else f r
      have hg_mem : g ∈ W.feasibleFlows := by
        refine ⟨fun r ↦ ?_, fun k' ↦ ?_⟩
        · dsimp only [g]
          split_ifs
          · exact le_rfl
          · exact add_nonneg (hf.1 q) (hf.1 p)
          · exact hf.1 r
        · rw [← hf.2 k']
          by_cases hk : k' = k
          · subst hk
            have hp_mem : p ∈ Finset.univ.filter (fun r ↦ W.od r = W.od p) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
            have hq_mem : q ∈ Finset.univ.filter (fun r ↦ W.od r = W.od p) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.trans hp.symm⟩
            have hterm : ∀ r, g r - f r =
                (if r = q then f p else 0) - (if r = p then f p else 0) := by
              intro r
              dsimp only [g]
              by_cases hrp : r = p
              · subst hrp; simp [hpq]
              · by_cases hrq : r = q
                · subst hrq; simp [hrp]
                · simp [hrp, hrq]
            have hdiff : ∑ r ∈ Finset.univ.filter (fun r ↦ W.od r = W.od p), (g r - f r) = 0 := by
              simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq']
              simp [hp_mem, hq_mem]
            have heq_f : ∀ h : P → ℝ,
                (∑ r ∈ Finset.univ.filter (fun r ↦ W.od r = W.od p), h r) =
                  ∑ r ∈ Finset.univ.filter (fun r ↦ W.od r = k'), h r := by
              intro h; congr 2; ext r; simp [hp]
            rw [← heq_f g, ← heq_f f]
            linarith [Finset.sum_sub_distrib
              (s := Finset.univ.filter fun r ↦ W.od r = W.od p) g f]
          · refine Finset.sum_congr rfl fun r hr ↦ ?_
            rw [Finset.mem_filter] at hr
            have hrp : r ≠ p := fun h ↦ hk (by rw [← hr.2, h, hp])
            have hrq : r ≠ q := fun h ↦ hk (by rw [← hr.2, h, hq])
            simp [g, hrp, hrq]
      have h0 := hvi hg_mem
      rw [latencyDual_apply] at h0
      simp only [Pi.sub_apply] at h0
      have hsum : (∑ r : P, W.pathLatency f r * (g r - f r)) =
          (W.pathLatency f q - W.pathLatency f p) * f p := by
        have hterm : ∀ r : P, W.pathLatency f r * (g r - f r) =
            (if r = q then W.pathLatency f q * f p else 0) -
              (if r = p then W.pathLatency f p * f p else 0) := by
          intro r
          dsimp only [g]
          by_cases hrp : r = p
          · subst hrp; simp [hpq]
          · by_cases hrq : r = q
            · subst hrq; simp [hrp]
            · simp [hrp, hrq]
        simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      rw [hsum] at h0
      nlinarith

/-- **Existence of Wardrop equilibria.** Every multi-commodity routing model with edge latencies
continuous on `[0, ∞)` admits at least one Wardrop equilibrium. -/
@[main_result, folklore]
theorem exists_isWardropEquilibrium [DecidableEq K] [DecidableEq E] (W : WardropModel K E P)
    (hcont : ∀ e, ContinuousOn (W.latency e) (Set.Ici 0)) :
    ∃ f, W.IsWardropEquilibrium f := by
  have hF : ContinuousOn W.latencyDual W.feasibleFlows := by
    refine continuousOn_finsetSum _ fun p _ ↦ ?_
    have hlat_cont : ContinuousOn (fun f ↦ W.pathLatency f p) W.feasibleFlows :=
      continuousOn_finsetSum _ fun e _ ↦
        (hcont e).comp (W.continuous_edgeLoad e).continuousOn fun f hf ↦ W.edgeLoad_nonneg hf e
    have hproj : ContinuousOn (fun _ : P → ℝ ↦ (ContinuousLinearMap.proj (R := ℝ) p :
        StrongDual ℝ (P → ℝ))) W.feasibleFlows := continuous_const.continuousOn
    exact hlat_cont.smul hproj
  obtain ⟨f, hf⟩ := OptimizationDynamics.VI.exists_isVISolution_of_continuousOn
    W.feasibleFlows_convex W.feasibleFlows_isCompact W.feasibleFlows_nonempty hF
  exact ⟨f, (W.isWardropEquilibrium_iff_isVISolution f).mpr hf⟩

/-- Beckmann's potential function associated with antiderivatives `F e` of the edge latencies
`W.latency e`. -/
def beckmannPotential [DecidableEq E] (W : WardropModel K E P) (F : E → ℝ → ℝ)
    (f : P → ℝ) : ℝ :=
  ∑ e : E, F e (W.edgeLoad f e)

/-- Fréchet derivative of Beckmann's potential equals the Wardrop path-latency dual functional. -/
theorem beckmannPotential_hasFDerivAt [DecidableEq E] (W : WardropModel K E P) (F : E → ℝ → ℝ)
    (hF : ∀ e t, HasDerivAt (F e) (W.latency e t) t) (f : P → ℝ) :
    HasFDerivAt (W.beckmannPotential F) (W.latencyDual f) f := by
  have hterm : ∀ e : E,
      HasFDerivAt (fun g ↦ F e (W.edgeLoad g e))
        (W.latency e (W.edgeLoad f e) • W.edgeLoadCLM e) f := by
    intro e
    have hfun : (fun g ↦ F e (W.edgeLoad g e)) = fun g ↦ F e (W.edgeLoadCLM e g) := by
      funext g; rw [W.edgeLoadCLM_apply]
    rw [hfun]
    have hder : HasDerivAt (F e) (W.latency e (W.edgeLoad f e)) (W.edgeLoadCLM e f) := by
      rw [W.edgeLoadCLM_apply]
      exact hF e (W.edgeLoad f e)
    exact hder.comp_hasFDerivAt f (W.edgeLoadCLM e).hasFDerivAt
  have hsum := HasFDerivAt.fun_sum fun e (_ : e ∈ Finset.univ) ↦ hterm e
  have hop : (∑ e : E, W.latency e (W.edgeLoad f e) • W.edgeLoadCLM e) = W.latencyDual f := by
    ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      edgeLoadCLM_apply, latencyDual_apply, edgeLoad, pathLatency]
    simp only [Finset.mul_sum]
    calc
      ∑ e : E, ∑ p : P, W.latency e (W.edgeLoad f e) * (if e ∈ W.edges p then v p else 0)
          = ∑ p : P, ∑ e : E, W.latency e (W.edgeLoad f e) *
              (if e ∈ W.edges p then v p else 0) := Finset.sum_comm
      _ = ∑ p : P, (∑ e ∈ W.edges p, W.latency e (W.edgeLoad f e)) * v p := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_mul]
            have hite : ∀ e : E, W.latency e (W.edgeLoad f e) * (if e ∈ W.edges p then v p else 0) =
                if e ∈ W.edges p then W.latency e (W.edgeLoad f e) * v p else 0 := fun e ↦ by
              split_ifs <;> simp
            simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ p : P, (∑ e ∈ W.edges p, W.latency e (∑ q : P, if e ∈ W.edges q then f q else 0)) *
            v p := rfl
  exact hop ▸ hsum

private lemma convexOn_Ici_of_monotoneOn_ordered {F f : ℝ → ℝ}
    (hderiv : ∀ t, 0 ≤ t → HasDerivAt F (f t) t) (hmono : MonotoneOn f (Set.Ici 0))
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    F (a * x + b * y) ≤ a * F x + b * F y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · rw [show a * x + b * x = x by linear_combination x * hab,
      show a * F x + b * F x = F x by linear_combination F x * hab]
  · by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1
      simp
    · by_cases hb0 : b = 0
      · subst hb0
        have ha1 : a = 1 := by linarith
        subst ha1
        simp
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        let c : ℝ := a * x + b * y
        have hc1 : c - x = b * (y - x) := by dsimp [c]; linear_combination x * hab
        have hc2 : y - c = a * (y - x) := by dsimp [c]; linear_combination -(y * hab)
        have hxc : x < c := by
          have : 0 < b * (y - x) := mul_pos hb_pos (sub_pos.mpr hlt)
          linarith
        have hcy : c < y := by
          have : 0 < a * (y - x) := mul_pos ha_pos (sub_pos.mpr hlt)
          linarith
        obtain ⟨ξ₁, hξ₁, hslope1⟩ := exists_hasDerivAt_eq_slope F f hxc
          (fun t ht ↦ (hderiv t (le_trans hx ht.1)).continuousAt.continuousWithinAt)
          (fun t ht ↦ hderiv t (le_trans hx ht.1.le))
        obtain ⟨ξ₂, hξ₂, hslope2⟩ := exists_hasDerivAt_eq_slope F f hcy
          (fun t ht ↦ (hderiv t (le_trans hx (hxc.le.trans ht.1))).continuousAt.continuousWithinAt)
          (fun t ht ↦ hderiv t (le_trans hx (hxc.le.trans ht.1.le)))
        have hle : f ξ₁ ≤ f ξ₂ := hmono
          (le_trans hx hξ₁.1.le) (le_trans hx (hxc.le.trans hξ₂.1.le)) (hξ₁.2.le.trans hξ₂.1.le)
        have hm1 : F c - F x = f ξ₁ * (c - x) := by
          rw [hslope1, div_mul_cancel₀ _ (sub_ne_zero.mpr hxc.ne')]
        have hm2 : F y - F c = f ξ₂ * (y - c) := by
          rw [hslope2, div_mul_cancel₀ _ (sub_ne_zero.mpr hcy.ne')]
        have hineq : f ξ₁ * (a * b * (y - x)) ≤ f ξ₂ * (a * b * (y - x)) :=
          mul_le_mul_of_nonneg_right hle
            (mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hlt.le))
        have hcomb : a * (F c - F x) ≤ b * (F y - F c) := by
          rw [hm1, hm2, hc1, hc2]
          nlinarith
        have hgoal : F c ≤ a * F x + b * F y := by
          have h1 : F c = (a + b) * F c := by linear_combination -(F c * hab)
          linarith [hcomb, h1]
        exact hgoal

private lemma convexOn_Ici_of_monotoneOn {F f : ℝ → ℝ}
    (hderiv : ∀ t, 0 ≤ t → HasDerivAt F (f t) t) (hmono : MonotoneOn f (Set.Ici 0)) :
    ConvexOn ℝ (Set.Ici 0) F := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases le_total x y with hxy | hyx
  · exact convexOn_Ici_of_monotoneOn_ordered hderiv hmono hx hxy ha hb hab
  · rw [add_comm (a * x) (b * y), add_comm (a * F x) (b * F y)]
    exact convexOn_Ici_of_monotoneOn_ordered hderiv hmono hy hyx hb ha (by linarith)

/-- **Beckmann's potential optimization principle.** When each edge latency is nondecreasing on
`[0, ∞)` and `F e` is an antiderivative of `W.latency e`, Wardrop equilibria coincide with
global minimizers of Beckmann's potential over feasible flows. -/
@[main_result, folklore]
theorem isWardropEquilibrium_iff_isMinOn_beckmannPotential [DecidableEq K] [DecidableEq E]
    (W : WardropModel K E P) (F : E → ℝ → ℝ) (hF : ∀ e t, HasDerivAt (F e) (W.latency e t) t)
    (hmono : ∀ e, MonotoneOn (W.latency e) (Set.Ici 0)) (f : P → ℝ) :
    W.IsWardropEquilibrium f ↔
      f ∈ W.feasibleFlows ∧ IsMinOn (W.beckmannPotential F) W.feasibleFlows f := by
  have hconv : ConvexOn ℝ W.feasibleFlows (W.beckmannPotential F) := by
    refine ⟨W.feasibleFlows_convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [beckmannPotential, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hF_conv := convexOn_Ici_of_monotoneOn (fun t _ ↦ hF e t) (hmono e)
    have hlin : W.edgeLoad (a • x + b • y) e = a * W.edgeLoad x e + b * W.edgeLoad y e := by
      rw [← W.edgeLoadCLM_apply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        W.edgeLoadCLM_apply, W.edgeLoadCLM_apply]
    rw [hlin]
    exact hF_conv.2 (W.edgeLoad_nonneg hx e) (W.edgeLoad_nonneg hy e) ha hb hab
  rw [W.isWardropEquilibrium_iff_isVISolution f]
  constructor
  · rintro ⟨hf, hvi⟩
    exact ⟨hf, (hconv.isMinOn_iff_fderiv_apply_sub_nonneg hf
      (W.beckmannPotential_hasFDerivAt F hF f)).mpr hvi⟩
  · rintro ⟨hf, hmin⟩
    exact ⟨hf, (hconv.isMinOn_iff_fderiv_apply_sub_nonneg hf
      (W.beckmannPotential_hasFDerivAt F hF f)).mp hmin⟩

end WardropModel

end WardropEquilibria

section PriceOfAnarchyAndStability

section GeneralEfficiency

variable {ι : Type*} {E : ι → Type*}

/-- Utilitarian social cost of a strategy profile `x` (sum of all players' losses). -/
def socialCost [Fintype ι] (G : Game ι E) (x : ∀ i, E i) : ℝ :=
  ∑ i : ι, G.loss i x

/-- Roughgarden's `(λ, μ)`-smoothness condition for a cost-minimization game `G`. -/
def IsSmooth [Fintype ι] [DecidableEq ι] (G : Game ι E) (lam mu : ℝ) : Prop :=
  ∀ ⦃x xOpt : ∀ i, E i⦄, x ∈ G.profiles → xOpt ∈ G.profiles →
    ∑ i : ι, G.loss i (deviate x i (xOpt i)) ≤ lam * G.socialCost xOpt + mu * G.socialCost x

/-- **Roughgarden's smoothness PoA bound.** If a game `G` is `(λ, μ)`-smooth with `μ < 1`, then
every Nash equilibrium `x` satisfies `(1 - μ) * socialCost x ≤ λ * socialCost xOpt` against every
feasible profile `xOpt`. -/
@[main_result, folklore]
theorem poa_bound_of_isSmooth [Fintype ι] [DecidableEq ι] {G : Game ι E} {lam mu : ℝ}
    (hsmooth : G.IsSmooth lam mu) {x xOpt : ∀ i, E i}
    (hx : G.IsNashEquilibrium x) (hxOpt : xOpt ∈ G.profiles) :
    (1 - mu) * G.socialCost x ≤ lam * G.socialCost xOpt := by
  have h1 : G.socialCost x ≤ ∑ i : ι, G.loss i (deviate x i (xOpt i)) :=
    Finset.sum_le_sum fun i _ ↦ hx.2 i (y := xOpt i) ((G.mem_profiles.mp hxOpt) i)
  have h2 := hsmooth hx.1 hxOpt
  linarith

/-- If `xOpt` has positive social cost and `μ < 1`, the ratio `socialCost x / socialCost xOpt` at
every Nash equilibrium `x` is at most `λ / (1 - μ)`. -/
theorem poa_ratio_le_of_isSmooth [Fintype ι] [DecidableEq ι] {G : Game ι E} {lam mu : ℝ}
    (hsmooth : G.IsSmooth lam mu) (hmu : mu < 1) {x xOpt : ∀ i, E i}
    (hx : G.IsNashEquilibrium x) (hxOpt : xOpt ∈ G.profiles) (hpos : 0 < G.socialCost xOpt) :
    G.socialCost x / G.socialCost xOpt ≤ lam / (1 - mu) := by
  have hbound := poa_bound_of_isSmooth hsmooth hx hxOpt
  rw [div_le_div_iff₀ hpos (sub_pos.mpr hmu)]
  linarith

/-- **Potential-sandwich Price of Stability bound.** If an ordinal potential `Φ` satisfies
`a * socialCost x ≤ Φ x ≤ b * socialCost x` on feasible profiles of a finite game, then there
exists a pure Nash equilibrium `x` whose social cost satisfies `a * socialCost x ≤ b * socialCost
xOpt` for every feasible profile `xOpt`. -/
@[main_result, folklore]
theorem exists_pureNash_pos_bound_of_potential_sandwich [Fintype ι] [DecidableEq ι]
    {G : Game ι E} {Φ : (∀ i, E i) → ℝ} (hΦ : G.IsOrdinalPotential Φ)
    (hfin : G.profiles.Finite) (hne : G.profiles.Nonempty)
    {a b : ℝ}
    (hlow : ∀ x ∈ G.profiles, a * G.socialCost x ≤ Φ x)
    (hhigh : ∀ x ∈ G.profiles, Φ x ≤ b * G.socialCost x)
    {xOpt : ∀ i, E i} (hxOpt : xOpt ∈ G.profiles) :
    ∃ x, G.IsNashEquilibrium x ∧ a * G.socialCost x ≤ b * G.socialCost xOpt := by
  obtain ⟨x, hx_mem, hx_min⟩ := hfin.exists_minimalFor Φ _ hne
  have hle : ∀ y ∈ G.profiles, Φ x ≤ Φ y := fun y hy ↦ by
    by_contra hlt
    exact (not_lt.mpr (hx_min hy (le_of_lt (not_le.mp hlt)))) (not_le.mp hlt)
  refine ⟨x, hΦ.isNashEquilibrium_of_isMinOn hx_mem hle, ?_⟩
  exact (hlow x hx_mem).trans ((hle xOpt hxOpt).trans (hhigh xOpt hxOpt))

end GeneralEfficiency

section ConcreteEfficiency

/-- **Affine congestion game PoA and PoS (`5/2` and `2`).** For any finite congestion game with
nonnegative nondecreasing affine resource latencies `cost r k = a r * k + b r`:
1. The game is `(5 / 3, 1 / 3)`-smooth, so every pure Nash equilibrium has social cost at most
   `(5 / 2)` times the optimal social cost.
2. Rosenthal's potential satisfies `(1 / 2) * socialCost ≤ Φ ≤ socialCost`, so there exists a pure
   Nash equilibrium with social cost at most `2` times the optimal social cost. -/
@[main_result, folklore]
theorem affine_congestion_poa_and_pos {ι R : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq R]
    (C : CongestionGame ι R) (a b : R → ℝ)
    (ha : ∀ r, 0 ≤ a r) (hb : ∀ r, 0 ≤ b r)
    (hcost : ∀ r k, C.cost r k = a r * (k : ℝ) + b r) :
    (∀ ⦃x xOpt : ι → Finset R⦄, C.toGame.IsNashEquilibrium x → xOpt ∈ C.toGame.profiles →
      C.toGame.socialCost x ≤ (5 / 2 : ℝ) * C.toGame.socialCost xOpt) ∧
    (∀ ⦃xOpt : ι → Finset R⦄, xOpt ∈ C.toGame.profiles →
      ∃ x, C.toGame.IsNashEquilibrium x ∧
        C.toGame.socialCost x ≤ 2 * C.toGame.socialCost xOpt) := by
  have hsc_eq : ∀ x ∈ C.toGame.profiles,
      C.toGame.socialCost x =
        ∑ r ∈ C.resources, (C.congestion x r : ℝ) * C.cost r (C.congestion x r) := by
    intro x hx
    change (∑ i : ι, ∑ r ∈ x i, C.cost r (C.congestion x r)) = _
    have hsub : ∀ i : ι, x i ⊆ C.resources :=
      fun i ↦ C.subset_resources i (x i) ((C.toGame.mem_profiles.mp hx) i)
    calc
      ∑ i : ι, ∑ r ∈ x i, C.cost r (C.congestion x r)
          = ∑ i : ι, ∑ r ∈ C.resources,
              if r ∈ x i then C.cost r (C.congestion x r) else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_filter]
            have hfilt : C.resources.filter (fun r ↦ r ∈ x i) = x i := by
              ext r; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub i h, h⟩⟩
            rw [hfilt]
      _ = ∑ r ∈ C.resources, ∑ i : ι,
            if r ∈ x i then C.cost r (C.congestion x r) else 0 := Finset.sum_comm
      _ = ∑ r ∈ C.resources, (C.congestion x r : ℝ) * C.cost r (C.congestion x r) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            rfl
  have hsmooth : C.toGame.IsSmooth (5 / 3) (1 / 3) := by
    intro x xOpt hx hxOpt
    have hsub_opt : ∀ i : ι, xOpt i ⊆ C.resources :=
      fun i ↦ C.subset_resources i (xOpt i) ((C.toGame.mem_profiles.mp hxOpt) i)
    have hdev_le : ∀ i : ι, ∀ r ∈ xOpt i,
        C.cost r (C.congestion (deviate x i (xOpt i)) r) ≤
          C.cost r (C.congestion x r + 1) := by
      intro i r hr
      rw [hcost, hcost]
      have hcard : C.congestion (deviate x i (xOpt i)) r ≤ C.congestion x r + 1 := by
        have hleave := C.congestion_eq_leaveOut_add x i (xOpt i) r
        simp only [hr, ite_true] at hleave
        rw [hleave]
        have hc_le : (Finset.univ.filter fun j ↦ j ≠ i ∧ r ∈ x j).card ≤ C.congestion x r :=
          Finset.card_le_card fun j hj ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            exact hj.2
        omega
      have hc_real : (C.congestion (deviate x i (xOpt i)) r : ℝ) ≤ (C.congestion x r : ℝ) + 1 := by
        exact_mod_cast hcard
      have ha_r := ha r
      push_cast
      nlinarith
    have hsum1 : ∑ i : ι, C.toGame.loss i (deviate x i (xOpt i)) ≤
        ∑ r ∈ C.resources, (C.congestion xOpt r : ℝ) * C.cost r (C.congestion x r + 1) := by
      calc
        ∑ i : ι, C.toGame.loss i (deviate x i (xOpt i))
            = ∑ i : ι, ∑ r ∈ xOpt i, C.cost r (C.congestion (deviate x i (xOpt i)) r) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              change (∑ r ∈ deviate x i (xOpt i) i, C.cost r _) = _
              rw [deviate_same]
        _ ≤ ∑ i : ι, ∑ r ∈ xOpt i, C.cost r (C.congestion x r + 1) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun r hr ↦ hdev_le i r hr
        _ = ∑ i : ι, ∑ r ∈ C.resources,
              if r ∈ xOpt i then C.cost r (C.congestion x r + 1) else 0 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.sum_filter]
              have hfilt : C.resources.filter (fun r ↦ r ∈ xOpt i) = xOpt i := by
                ext r; simp only [Finset.mem_filter]
                exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub_opt i h, h⟩⟩
              rw [hfilt]
        _ = ∑ r ∈ C.resources, ∑ i : ι,
              if r ∈ xOpt i then C.cost r (C.congestion x r + 1) else 0 := Finset.sum_comm
        _ = ∑ r ∈ C.resources, (C.congestion xOpt r : ℝ) * C.cost r (C.congestion x r + 1) := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              rfl
    have hpt : ∀ r : R, (C.congestion xOpt r : ℝ) * C.cost r (C.congestion x r + 1) ≤
        (5 / 3 : ℝ) * ((C.congestion xOpt r : ℝ) * C.cost r (C.congestion xOpt r)) +
          (1 / 3 : ℝ) * ((C.congestion x r : ℝ) * C.cost r (C.congestion x r)) := by
      intro r
      rw [hcost, hcost, hcost]
      push_cast
      let m : ℕ := C.congestion xOpt r
      let k : ℕ := C.congestion x r
      have hnat : 3 * m * (k + 1) ≤ 5 * m ^ 2 + k ^ 2 := by
        rcases m with _ | m'
        · simp
        · rcases m' with _ | m''
          · rcases k with _ | _ | k' <;> nlinarith
          · have h1 : (0 : ℤ) ≤ (2 * (k : ℤ) - 3 * (m'' + 2 : ℤ)) ^ 2 := sq_nonneg _
            have h2 : (0 : ℤ) ≤ (11 * (m'' + 2 : ℤ) - 12) * (m'' + 2 : ℤ) := by nlinarith
            zify
            linarith
      have hreal : (3 : ℝ) * (m : ℝ) * ((k : ℝ) + 1) ≤ 5 * (m : ℝ) ^ 2 + (k : ℝ) ^ 2 := by
        exact_mod_cast hnat
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have ha_r := ha r
      have hb_r := hb r
      nlinarith
    calc
      ∑ i : ι, C.toGame.loss i (deviate x i (xOpt i))
          ≤ ∑ r ∈ C.resources,
              (C.congestion xOpt r : ℝ) * C.cost r (C.congestion x r + 1) := hsum1
      _ ≤ ∑ r ∈ C.resources,
            ((5 / 3 : ℝ) * ((C.congestion xOpt r : ℝ) * C.cost r (C.congestion xOpt r)) +
              (1 / 3 : ℝ) * ((C.congestion x r : ℝ) * C.cost r (C.congestion x r))) :=
            Finset.sum_le_sum fun r _ ↦ hpt r
      _ = (5 / 3 : ℝ) * C.toGame.socialCost xOpt + (1 / 3 : ℝ) * C.toGame.socialCost x := by
            rw [hsc_eq xOpt hxOpt, hsc_eq x hx, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum]
  refine ⟨fun x xOpt hx hxOpt ↦ ?_, fun xOpt hxOpt ↦ ?_⟩
  · have hpoa := poa_bound_of_isSmooth hsmooth hx hxOpt
    linarith
  · have hlow : ∀ x ∈ C.toGame.profiles,
        (1 / 2 : ℝ) * C.toGame.socialCost x ≤ C.rosenthalPotential x := by
      intro x hx
      rw [hsc_eq x hx, CongestionGame.rosenthalPotential, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hind : ∀ n : ℕ, (1 / 2 : ℝ) * ((n : ℝ) * C.cost r n) ≤
          ∑ k ∈ Finset.range n, C.cost r (k + 1) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, hcost r (n + 1)]
          rw [hcost r n] at ih
          push_cast at ih ⊢
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have ha_r := ha r
          have hb_r := hb r
          nlinarith
      exact hind (C.congestion x r)
    have hhigh : ∀ x ∈ C.toGame.profiles,
        C.rosenthalPotential x ≤ 1 * C.toGame.socialCost x := by
      intro x hx
      rw [one_mul, hsc_eq x hx, CongestionGame.rosenthalPotential]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hterm : ∑ k ∈ Finset.range (C.congestion x r), C.cost r (k + 1) ≤
          ∑ _k ∈ Finset.range (C.congestion x r), C.cost r (C.congestion x r) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [hcost, hcost]
        have hk_le : (k : ℝ) + 1 ≤ (C.congestion x r : ℝ) := by exact_mod_cast hk
        push_cast
        linarith [mul_le_mul_of_nonneg_left hk_le (ha r)]
      simpa [Finset.sum_const, nsmul_eq_mul] using hterm
    obtain ⟨x, hx_eq, hx_bound⟩ := exists_pureNash_pos_bound_of_potential_sandwich
      C.isPotential_rosenthalPotential.isOrdinalPotential
      C.toGame_profiles_finite C.toGame_profiles_nonempty hlow hhigh hxOpt
    exact ⟨x, hx_eq, by linarith⟩

/-- Total latency (social cost) of a nonatomic flow `f` in a Wardrop routing model `W`. -/
def WardropModel.socialLatency {K E P : Type*} [Fintype K] [Fintype E] [Fintype P] [DecidableEq E]
    (W : WardropModel K E P) (f : P → ℝ) : ℝ :=
  ∑ p : P, W.pathLatency f p * f p

lemma WardropModel.socialLatency_eq_edgeSum {K E P : Type*} [Fintype K] [Fintype E] [Fintype P]
    [DecidableEq E] (W : WardropModel K E P) (f : P → ℝ) :
    W.socialLatency f = ∑ e : E, W.edgeLoad f e * W.latency e (W.edgeLoad f e) := by
  simp only [WardropModel.socialLatency, WardropModel.pathLatency, Finset.sum_mul]
  calc
    ∑ p : P, ∑ e ∈ W.edges p, W.latency e (W.edgeLoad f e) * f p
        = ∑ p : P, ∑ e : E,
            if e ∈ W.edges p then W.latency e (W.edgeLoad f e) * f p else 0 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← Finset.sum_filter]
          have hfilt : Finset.univ.filter (fun e ↦ e ∈ W.edges p) = W.edges p := by ext e; simp
          rw [hfilt]
    _ = ∑ e : E, ∑ p : P,
          if e ∈ W.edges p then W.latency e (W.edgeLoad f e) * f p else 0 := Finset.sum_comm
    _ = ∑ e : E, W.edgeLoad f e * W.latency e (W.edgeLoad f e) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [WardropModel.edgeLoad, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          split_ifs <;> [exact mul_comm _ _; simp]

/-- **Roughgarden–Tardos `4/3` Price of Anarchy for affine Wardrop routing.** In any multi-commodity
Wardrop routing network with nonnegative nondecreasing affine edge latencies `a e * t + b e`,
every Wardrop equilibrium `f` satisfies `socialLatency f ≤ (4 / 3) * socialLatency g` against every
feasible flow `g`. -/
@[main_result, folklore]
theorem wardrop_affine_poa_4_3 {K E P : Type*} [Fintype K] [Fintype E] [Fintype P]
    [DecidableEq K] [DecidableEq E] (W : WardropModel K E P) (a b : E → ℝ)
    (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e)
    (hlat : ∀ e t, W.latency e t = a e * t + b e)
    {f g : P → ℝ} (hf : W.IsWardropEquilibrium f) (hg : g ∈ W.feasibleFlows) :
    W.socialLatency f ≤ (4 / 3 : ℝ) * W.socialLatency g := by
  have hvi := ((W.isWardropEquilibrium_iff_isVISolution f).mp hf).2 hg
  rw [W.latencyDual_apply] at hvi
  have hvi' : W.socialLatency f ≤ ∑ p : P, W.pathLatency f p * g p := by
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_nonneg] at hvi
    exact hvi
  have hcross : ∑ p : P, W.pathLatency f p * g p =
      ∑ e : E, W.edgeLoad g e * W.latency e (W.edgeLoad f e) := by
    simp only [WardropModel.pathLatency, Finset.sum_mul]
    calc
      ∑ p : P, ∑ e ∈ W.edges p, W.latency e (W.edgeLoad f e) * g p
          = ∑ p : P, ∑ e : E,
              if e ∈ W.edges p then W.latency e (W.edgeLoad f e) * g p else 0 := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [← Finset.sum_filter]
            have hfilt : Finset.univ.filter (fun e ↦ e ∈ W.edges p) = W.edges p := by ext e; simp
            rw [hfilt]
      _ = ∑ e : E, ∑ p : P,
            if e ∈ W.edges p then W.latency e (W.edgeLoad f e) * g p else 0 := Finset.sum_comm
      _ = ∑ e : E, W.edgeLoad g e * W.latency e (W.edgeLoad f e) := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            conv_rhs => rw [WardropModel.edgeLoad, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            split_ifs <;> [exact mul_comm _ _; simp]
  have hpt : ∀ e : E, W.edgeLoad g e * W.latency e (W.edgeLoad f e) ≤
      W.edgeLoad g e * W.latency e (W.edgeLoad g e) +
        (1 / 4 : ℝ) * (W.edgeLoad f e * W.latency e (W.edgeLoad f e)) := by
    intro e
    rw [hlat, hlat]
    have hx : 0 ≤ W.edgeLoad f e := W.edgeLoad_nonneg hf.1 e
    have hy : 0 ≤ W.edgeLoad g e := W.edgeLoad_nonneg hg e
    have hsq : 0 ≤ a e * ((1 / 2 : ℝ) * W.edgeLoad f e - W.edgeLoad g e) ^ 2 :=
      mul_nonneg (ha e) (sq_nonneg _)
    have hb_term : 0 ≤ b e * W.edgeLoad f e := mul_nonneg (hb e) hx
    nlinarith
  have hsum := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) ↦ hpt e
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← W.socialLatency_eq_edgeSum f,
    ← W.socialLatency_eq_edgeSum g] at hsum
  linarith [hvi', hcross]

end ConcreteEfficiency

end PriceOfAnarchyAndStability

end OptimizationDynamics.Game
