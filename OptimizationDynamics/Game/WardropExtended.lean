/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.CongestionAndEfficiency
public import OptimizationDynamics.VI.CoerciveExistence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.VI.Existence
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Extended Wardrop equilibria, Pigouvian tolls, and polynomial PoA (`10.20`, `10.21`)

This module extends `OptimizationDynamics.Game.CongestionAndEfficiency` in four directions:

1. **Elastic-demand Wardrop equilibria (`ElasticWardropModel`, `[beckmann1956]`,
   `[dafermos1980]`):**
   each OD pair `k` carries demand `d_k ∈ [0, maxDemand k]` governed by an inverse demand
   function `invDemand k`. We prove the Stampacchia variational inequality equivalence
   (`elastic_wardrop_iff_vi_solution`), existence under continuity
   (`exists_elastic_wardrop_equilibrium`), and Beckmann's convex potential equivalence
   (`elastic_wardrop_iff_beckmann_min`) when edge latencies are nondecreasing and inverse
   demands are nonincreasing.
2. **Side-constrained and tolled Wardrop equilibria (`WardropModel.tolled`,
   `WardropModel.IsSideConstrainedWardropEquilibrium`, `[beckmann1956]`, `[dafermos1980]`):**
   (including edge capacity bounds), the constant Pigouvian marginal-cost toll theorem
   (`pigouvian_fixed_toll_wardrop_equilibrium`), and the dynamic marginal-cost pricing
   equivalence (`marginal_cost_wardrop_iff_social_latency_min`).
3. **Asymmetric / multi-class Wardrop VI on arbitrary real Hilbert spaces (`[dafermos1980]`):**
   existence (`exists_hilbert_wardrop_equilibrium_monotone`) and uniqueness under strict
   monotonicity (`unique_hilbert_wardrop_of_strict_monotone`) for noncompact closed convex domains
   and pairing-coercive monotone hemicontinuous travel-cost operators.
4. **Higher-degree polynomial Wardrop Price of Anarchy (`10.21`, `[roughgarden2015]`):**
   for every degree `d ≥ 1` and nonnegative polynomial edge latencies of degree at most `d`, every
   Wardrop equilibrium satisfies Roughgarden's tight bound
   `socialLatency f ≤ ((d + 1)^((d + 1)/d) / ((d + 1)^((d + 1)/d) - d)) * socialLatency g`,
   recovering `4 / 3` at `d = 1` and `3 √3 / (3 √3 - 2)` at `d = 2`.
-/

@[expose] public section

open Filter Finset Set Topology

namespace OptimizationDynamics.Game

section ConvexityHelper

private lemma convexOn_Ici_of_monotoneOn_ordered' {F f : ℝ → ℝ}
    (hderiv : ∀ t, 0 ≤ t → HasDerivAt F (f t) t) (hmono : MonotoneOn f (Set.Ici 0))
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    F (a * x + b * y) ≤ a * F x + b * F y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · rw [show a * x + b * x = x by linear_combination x * hab,
      show a * F x + b * F x = F x by linear_combination F x * hab]
  · by_cases ha0 : a = 0
    · subst ha0; have hb1 : b = 1 := by linarith
      subst hb1; simp
    · by_cases hb0 : b = 0
      · subst hb0; have ha1 : a = 1 := by linarith
        subst ha1; simp
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        let c : ℝ := a * x + b * y
        have hc1 : c - x = b * (y - x) := by dsimp [c]; linear_combination x * hab
        have hc2 : y - c = a * (y - x) := by dsimp [c]; linear_combination -(y * hab)
        have hxc : x < c := by linarith [mul_pos hb_pos (sub_pos.mpr hlt)]
        have hcy : c < y := by linarith [mul_pos ha_pos (sub_pos.mpr hlt)]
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
          mul_le_mul_of_nonneg_right hle (mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hlt.le))
        have hcomb : a * (F c - F x) ≤ b * (F y - F c) := by
          rw [hm1, hm2, hc1, hc2]; nlinarith
        have h1 : F c = (a + b) * F c := by linear_combination -(F c * hab)
        linarith

private lemma convexOn_Ici_of_monotoneOn' {F f : ℝ → ℝ}
    (hderiv : ∀ t, 0 ≤ t → HasDerivAt F (f t) t) (hmono : MonotoneOn f (Set.Ici 0)) :
    ConvexOn ℝ (Set.Ici 0) F := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases le_total x y with hxy | hyx
  · exact convexOn_Ici_of_monotoneOn_ordered' hderiv hmono hx hxy ha hb hab
  · rw [add_comm (a * x) (b * y), add_comm (a * F x) (b * F y)]
    exact convexOn_Ici_of_monotoneOn_ordered' hderiv hmono hy hyx hb ha (by linarith)

end ConvexityHelper

section ElasticWardrop

/-- A multi-commodity nonatomic routing network with **elastic demand**: each OD pair `k` carries
flow `d_k ∈ [0, maxDemand k]` with marginal willingness-to-pay `invDemand k d_k`. -/
structure ElasticWardropModel (K E P : Type*) [Fintype K] [Fintype E] [Fintype P] where
  /-- Origin-destination pair served by each route. -/
  od : P → K
  /-- Upper bound on demand for each origin-destination pair. -/
  maxDemand : K → ℝ
  maxDemand_nonneg : ∀ k, 0 ≤ maxDemand k
  hasPath : ∀ k, ∃ p, od p = k
  /-- Edges traversed by each route. -/
  edges : P → Finset E
  /-- Flow-dependent edge latency function. -/
  latency : E → ℝ → ℝ
  /-- Inverse demand (marginal willingness-to-pay) function for each OD pair. -/
  invDemand : K → ℝ → ℝ

namespace ElasticWardropModel

variable {K E P : Type*} [Fintype K] [Fintype E] [Fintype P]

/-- Total flow traversing edge `e` under path flow `f`. -/
def edgeLoad [DecidableEq E] (W : ElasticWardropModel K E P) (f : P → ℝ) (e : E) : ℝ :=
  ∑ p : P, if e ∈ W.edges p then f p else 0

/-- Continuous linear functional computing the flow traversing edge `e`. -/
noncomputable def edgeLoadCLM [DecidableEq E] (W : ElasticWardropModel K E P) (e : E) :
    (P → ℝ) →L[ℝ] ℝ :=
  ∑ p : P, if e ∈ W.edges p then ContinuousLinearMap.proj (R := ℝ) p else 0

@[simp]
lemma edgeLoadCLM_apply [DecidableEq E] (W : ElasticWardropModel K E P) (e : E) (f : P → ℝ) :
    W.edgeLoadCLM e f = W.edgeLoad f e := by
  simp only [edgeLoadCLM, edgeLoad, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs <;> simp

/-- Total realized traffic demand on OD pair `k` under path flow `f`. -/
def odFlow [DecidableEq K] (W : ElasticWardropModel K E P) (f : P → ℝ) (k : K) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p ↦ W.od p = k), f p

/-- Continuous linear functional computing the realized demand on OD pair `k`. -/
noncomputable def odFlowCLM [DecidableEq K] (W : ElasticWardropModel K E P) (k : K) :
    (P → ℝ) →L[ℝ] ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p ↦ W.od p = k), ContinuousLinearMap.proj (R := ℝ) p

@[simp]
lemma odFlowCLM_apply [DecidableEq K] (W : ElasticWardropModel K E P) (k : K) (f : P → ℝ) :
    W.odFlowCLM k f = W.odFlow f k := by
  simp [odFlowCLM, odFlow]

lemma continuous_edgeLoad [DecidableEq E] (W : ElasticWardropModel K E P) (e : E) :
    Continuous fun f ↦ W.edgeLoad f e := by
  have heq : (fun f ↦ W.edgeLoad f e) = W.edgeLoadCLM e :=
    funext fun f ↦ (W.edgeLoadCLM_apply e f).symm
  rw [heq]; exact (W.edgeLoadCLM e).continuous

lemma continuous_odFlow [DecidableEq K] (W : ElasticWardropModel K E P) (k : K) :
    Continuous fun f ↦ W.odFlow f k := by
  have heq : (fun f ↦ W.odFlow f k) = W.odFlowCLM k :=
    funext fun f ↦ (W.odFlowCLM_apply k f).symm
  rw [heq]; exact (W.odFlowCLM k).continuous

/-- Latency experienced on route `p` under flow `f`. -/
def pathLatency [DecidableEq E] (W : ElasticWardropModel K E P) (f : P → ℝ) (p : P) : ℝ :=
  ∑ e ∈ W.edges p, W.latency e (W.edgeLoad f e)

/-- The set of feasible nonnegative path flows with OD demand bounded by `W.maxDemand`. -/
def feasibleFlows [DecidableEq K] (W : ElasticWardropModel K E P) : Set (P → ℝ) :=
  {f | (∀ p, 0 ≤ f p) ∧ ∀ k, W.odFlow f k ≤ W.maxDemand k}

lemma edgeLoad_nonneg [DecidableEq K] [DecidableEq E] {W : ElasticWardropModel K E P} {f : P → ℝ}
    (hf : f ∈ W.feasibleFlows) (e : E) : 0 ≤ W.edgeLoad f e :=
  Finset.sum_nonneg fun p _ ↦ by split_ifs <;> [exact hf.1 p; exact le_rfl]

lemma odFlow_nonneg [DecidableEq K] {W : ElasticWardropModel K E P} {f : P → ℝ}
    (hf : f ∈ W.feasibleFlows) (k : K) : 0 ≤ W.odFlow f k :=
  Finset.sum_nonneg fun p _ ↦ hf.1 p

lemma feasibleFlows_convex [DecidableEq K] (W : ElasticWardropModel K E P) :
    Convex ℝ W.feasibleFlows := by
  intro f hf g hg a b ha hb hab
  refine ⟨fun p ↦ add_nonneg (mul_nonneg ha (hf.1 p)) (mul_nonneg hb (hg.1 p)), fun k ↦ ?_⟩
  simp only [odFlow, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_left (hf.2 k) ha
  have h2 := mul_le_mul_of_nonneg_left (hg.2 k) hb
  have hsum : a * W.maxDemand k + b * W.maxDemand k = W.maxDemand k := by
    rw [← add_mul, hab, one_mul]
  change a * W.odFlow f k + b * W.odFlow g k ≤ W.maxDemand k
  linarith

lemma feasibleFlows_nonempty [DecidableEq K] (W : ElasticWardropModel K E P) :
    W.feasibleFlows.Nonempty :=
  ⟨0, fun _ ↦ le_rfl, fun k ↦ by simpa [odFlow] using W.maxDemand_nonneg k⟩

lemma feasibleFlows_isCompact [DecidableEq K] (W : ElasticWardropModel K E P) :
    IsCompact W.feasibleFlows := by
  let B : Set (P → ℝ) := Set.univ.pi fun p ↦ Set.Icc 0 (W.maxDemand (W.od p))
  have hB : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : W.feasibleFlows ⊆ B := by
    intro f hf p _
    refine ⟨hf.1 p, ?_⟩
    exact (Finset.single_le_sum (fun q _ ↦ hf.1 q) (by simp)).trans (hf.2 (W.od p))
  have hclosed : IsClosed W.feasibleFlows := by
    have heq : W.feasibleFlows =
        (⋂ p : P, {f : P → ℝ | 0 ≤ f p}) ∩
          (⋂ k : K, {f : P → ℝ | W.odFlow f k ≤ W.maxDemand k}) := by
      ext f; simp [feasibleFlows, Set.mem_iInter]
    rw [heq]
    refine IsClosed.inter
      (isClosed_iInter fun p ↦ isClosed_le continuous_const (continuous_apply p))
      (isClosed_iInter fun k ↦ isClosed_le (W.continuous_odFlow k) continuous_const)
  exact hB.of_isClosed_subset hclosed hsub

/-- **Elastic-demand Wardrop equilibrium.** A feasible flow `f` such that, for every OD pair `k`:
1. every used route `p` (`0 < f p`) has minimum latency among routes serving `k`;
2. every used route has latency at most `invDemand k (odFlow f k)`;
3. whenever realized demand is strictly below `maxDemand k`, every route serving `k` has latency
   at least `invDemand k (odFlow f k)`. -/
def IsElasticWardropEquilibrium [DecidableEq K] [DecidableEq E] (W : ElasticWardropModel K E P)
    (f : P → ℝ) : Prop :=
  f ∈ W.feasibleFlows ∧
    ∀ ⦃k : K⦄,
      (∀ ⦃p q : P⦄, W.od p = k → W.od q = k → 0 < f p → W.pathLatency f p ≤ W.pathLatency f q) ∧
      (∀ ⦃p : P⦄, W.od p = k → 0 < f p → W.pathLatency f p ≤ W.invDemand k (W.odFlow f k)) ∧
      (W.odFlow f k < W.maxDemand k →
        ∀ ⦃p : P⦄, W.od p = k → W.invDemand k (W.odFlow f k) ≤ W.pathLatency f p)

/-- The elastic-demand Wardrop VI operator `v ↦ ∑ p, (c_p(f) - D_{od p}⁻¹(d_{od p}(f))) * v_p`. -/
noncomputable def elasticOperatorDual [DecidableEq K] [DecidableEq E]
    (W : ElasticWardropModel K E P) (f : P → ℝ) : StrongDual ℝ (P → ℝ) :=
  ∑ p : P, (W.pathLatency f p - W.invDemand (W.od p) (W.odFlow f (W.od p))) •
    ContinuousLinearMap.proj (R := ℝ) p

@[simp]
lemma elasticOperatorDual_apply [DecidableEq K] [DecidableEq E]
    (W : ElasticWardropModel K E P) (f v : P → ℝ) :
    W.elasticOperatorDual f v =
      ∑ p : P, (W.pathLatency f p - W.invDemand (W.od p) (W.odFlow f (W.od p))) * v p := by
  simp [elasticOperatorDual, smul_eq_mul]

/-- **Elastic-demand Beckmann–Dafermos variational characterization (`10.20`, [beckmann1956],
[dafermos1980]).** A feasible flow is an elastic-demand Wardrop equilibrium if and only if it
solves the Stampacchia variational inequality for `elasticOperatorDual` over `W.feasibleFlows`.
This differs from [beckmann1956] and [dafermos1980] by stating the equivalence over a finite
box-capped demand polytope `0 ≤ d_k ≤ maxDemand k` with arbitrary continuous latencies and
inverse demand curves. -/
@[main_result, cite dafermos1980 "Theorem 2.1, traffic equilibrium variational inequality"
    (relation := adapted)]
theorem elastic_wardrop_iff_vi_solution [DecidableEq K] [DecidableEq E]
    (W : ElasticWardropModel K E P) (f : P → ℝ) :
    W.IsElasticWardropEquilibrium f ↔
      VI.IsVISolution W.elasticOperatorDual W.feasibleFlows f := by
  classical
  constructor
  · rintro ⟨hf, hward⟩
    refine ⟨hf, fun g hg ↦ ?_⟩
    rw [elasticOperatorDual_apply]
    simp only [Pi.sub_apply]
    have hsplit : (∑ p : P, (W.pathLatency f p - W.invDemand (W.od p) (W.odFlow f (W.od p))) *
          (g p - f p)) =
        ∑ k : K, ∑ p ∈ Finset.univ.filter (fun p ↦ W.od p = k),
          (W.pathLatency f p - W.invDemand k (W.odFlow f k)) * (g p - f p) := by
      rw [← Finset.sum_fiberwise (s := Finset.univ) (g := W.od)]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_filter] at hp; rw [hp.2]
    rw [hsplit]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    obtain ⟨hmin, hle_inv, hge_inv⟩ := hward (k := k)
    let S := Finset.univ.filter (fun p : P ↦ W.od p = k)
    by_cases hpos : ∃ p₀ : P, W.od p₀ = k ∧ 0 < f p₀
    · obtain ⟨p₀, hp₀, hf₀⟩ := hpos
      have hc_eq : ∀ p ∈ S,
          W.pathLatency f p * f p = W.pathLatency f p₀ * f p := by
        intro p hp
        rw [Finset.mem_filter] at hp
        rcases lt_or_eq_of_le (hf.1 p) with hfp | hfp
        · rw [le_antisymm (hmin hp.2 hp₀ hfp) (hmin hp₀ hp.2 hf₀)]
        · simp [← hfp]
      have hterm_rew :
          ∑ p ∈ S, (W.pathLatency f p - W.invDemand k (W.odFlow f k)) * (g p - f p) =
          (∑ p ∈ S, (W.pathLatency f p - W.pathLatency f p₀) * g p) +
            (W.pathLatency f p₀ - W.invDemand k (W.odFlow f k)) *
              (W.odFlow g k - W.odFlow f k) := by
        have h1 : ∑ p ∈ S, (W.pathLatency f p - W.invDemand k (W.odFlow f k)) * (g p - f p) =
            (∑ p ∈ S, W.pathLatency f p * g p) - (∑ p ∈ S, W.pathLatency f p * f p) -
              W.invDemand k (W.odFlow f k) * (W.odFlow g k - W.odFlow f k) := by
          have hs : (∑ p ∈ S, (W.pathLatency f p - W.invDemand k (W.odFlow f k)) * (g p - f p)) =
              (∑ p ∈ S, W.pathLatency f p * g p) - (∑ p ∈ S, W.pathLatency f p * f p) -
                ((∑ p ∈ S, W.invDemand k (W.odFlow f k) * g p) -
                 (∑ p ∈ S, W.invDemand k (W.odFlow f k) * f p)) := by
            simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]; ring
          rw [hs, ← Finset.mul_sum, ← Finset.mul_sum]
          change _ = _ - _ - W.invDemand k (W.odFlow f k) * ((∑ p ∈ S, g p) - ∑ p ∈ S, f p)
          ring
        have h2 : ∑ p ∈ S, W.pathLatency f p * f p = W.pathLatency f p₀ * W.odFlow f k := by
          rw [Finset.sum_congr rfl hc_eq, ← Finset.mul_sum]; rfl
        have h3 : ∑ p ∈ S, (W.pathLatency f p - W.pathLatency f p₀) * g p =
            (∑ p ∈ S, W.pathLatency f p * g p) - W.pathLatency f p₀ * W.odFlow g k := by
          simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
        rw [h1, h2, h3]; ring
      rw [hterm_rew]
      have hpart1 : 0 ≤ ∑ p ∈ S, (W.pathLatency f p - W.pathLatency f p₀) * g p :=
        Finset.sum_nonneg fun p hp ↦ by
          rw [Finset.mem_filter] at hp
          exact mul_nonneg (sub_nonneg.mpr (hmin hp₀ hp.2 hf₀)) (hg.1 p)
      have hpart2 : 0 ≤ (W.pathLatency f p₀ - W.invDemand k (W.odFlow f k)) *
          (W.odFlow g k - W.odFlow f k) := by
        rcases lt_or_eq_of_le (hf.2 k) with hlt | heq
        · have heqc : W.pathLatency f p₀ = W.invDemand k (W.odFlow f k) :=
            le_antisymm (hle_inv hp₀ hf₀) (hge_inv hlt hp₀)
          simp [heqc]
        · exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (hle_inv hp₀ hf₀)) (sub_nonpos.mpr (heq ▸ hg.2 k))
      exact add_nonneg hpart1 hpart2
    · push Not at hpos
      have hf_zero : ∀ p ∈ S, f p = 0 := fun p hp ↦
        le_antisymm (hpos p (Finset.mem_filter.mp hp).2) (hf.1 p)
      have hd_zero : W.odFlow f k = 0 := Finset.sum_eq_zero hf_zero
      rcases lt_or_eq_of_le (W.maxDemand_nonneg k) with hdm_pos | hdm_zero
      · have hlt : W.odFlow f k < W.maxDemand k := hd_zero.symm ▸ hdm_pos
        refine Finset.sum_nonneg fun p hp ↦ ?_
        rw [hf_zero p hp, sub_zero]
        exact mul_nonneg (sub_nonneg.mpr (hge_inv hlt (Finset.mem_filter.mp hp).2)) (hg.1 p)
      · have hg_zero : ∀ p ∈ S, g p = 0 := fun p hp ↦ by
          have hs : W.odFlow g k = 0 := le_antisymm (hdm_zero ▸ hg.2 k) (W.odFlow_nonneg hg k)
          exact (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ hg.1 q).mp hs p hp
        exact le_of_eq (Finset.sum_eq_zero fun p hp ↦ by simp [hf_zero p hp, hg_zero p hp]).symm
  · rintro ⟨hf, hvi⟩
    refine ⟨hf, fun k ↦ ⟨?_, ?_, ?_⟩⟩
    · intro p q hp hq hfp
      by_cases hpq : p = q
      · subst hpq; exact le_rfl
      · let g : P → ℝ := fun r ↦ if r = p then 0 else if r = q then f q + f p else f r
        have hdiff_r : ∀ r : P, g r - f r =
            (if r = q then f p else 0) - (if r = p then f p else 0) := fun r ↦ by
          dsimp only [g]
          by_cases hrp : r = p
          · subst hrp; simp [hpq]
          · by_cases hrq : r = q
            · subst hrq; simp [hrp]
            · simp [hrp, hrq]
        have hg_mem : g ∈ W.feasibleFlows := by
          refine ⟨fun r ↦ by dsimp only [g]; split_ifs <;> linarith [hf.1 q, hf.1 p, hf.1 r],
            fun k' ↦ ?_⟩
          have hod_eq : W.odFlow g k' = W.odFlow f k' := by
            have hd : W.odFlow g k' - W.odFlow f k' =
                ∑ r ∈ Finset.univ.filter (fun r ↦ W.od r = k'), (g r - f r) := by
              simp [odFlow, Finset.sum_sub_distrib]
            have hzero : ∑ r ∈ Finset.univ.filter (fun r ↦ W.od r = k'), (g r - f r) = 0 := by
              simp only [hdiff_r, Finset.sum_sub_distrib, Finset.sum_ite_eq']
              by_cases hk : k' = k
              · subst hk; simp [hp, hq]
              · have hp' : p ∉ Finset.univ.filter (fun r ↦ W.od r = k') := by
                  simp [hp, Ne.symm hk]
                have hq' : q ∉ Finset.univ.filter (fun r ↦ W.od r = k') := by
                  simp [hq, Ne.symm hk]
                simp [hp', hq']
            linarith
          exact hod_eq ▸ hf.2 k'
        have h0 := hvi hg_mem
        rw [elasticOperatorDual_apply] at h0
        simp only [Pi.sub_apply, hdiff_r, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, hp, hq] at h0
        nlinarith
    · intro p hp hfp
      let g : P → ℝ := fun r ↦ if r = p then 0 else f r
      have hdiff_r : ∀ r : P, g r - f r = -(if r = p then f p else 0) := fun r ↦ by
        dsimp only [g]; split_ifs with h <;> simp [h]
      have hg_mem : g ∈ W.feasibleFlows := by
        refine ⟨fun r ↦ by dsimp only [g]; split_ifs <;> [exact le_rfl; exact hf.1 r], fun k' ↦ ?_⟩
        refine (Finset.sum_le_sum fun r _ ↦ ?_).trans (hf.2 k')
        dsimp only [g]; split_ifs <;> [exact hf.1 r; exact le_rfl]
      have h0 := hvi hg_mem
      rw [elasticOperatorDual_apply] at h0
      simp only [Pi.sub_apply, hdiff_r, mul_neg, mul_ite, mul_zero, Finset.sum_neg_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, hp] at h0
      nlinarith
    · intro hlt p hp
      let ε : ℝ := W.maxDemand k - W.odFlow f k
      have hε : 0 < ε := sub_pos.mpr hlt
      let g : P → ℝ := fun r ↦ if r = p then f p + ε else f r
      have hdiff_r : ∀ r : P, g r - f r = if r = p then ε else 0 := fun r ↦ by
        dsimp only [g]; split_ifs with h <;> simp [h]
      have hg_mem : g ∈ W.feasibleFlows := by
        refine ⟨fun r ↦ by dsimp only [g]; split_ifs <;> linarith [hf.1 p, hf.1 r], fun k' ↦ ?_⟩
        have hd : W.odFlow g k' - W.odFlow f k' =
            ∑ r ∈ Finset.univ.filter (fun r ↦ W.od r = k'), (g r - f r) := by
          simp [odFlow, Finset.sum_sub_distrib]
        simp only [hdiff_r, Finset.sum_ite_eq'] at hd
        by_cases hk : k' = k
        · subst hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp, ite_true] at hd
          dsimp [ε] at hd; linarith
        · have hp' : p ∉ Finset.univ.filter (fun r ↦ W.od r = k') := by simp [hp, Ne.symm hk]
          simp only [hp', ite_false] at hd; linarith [hf.2 k']
      have h0 := hvi hg_mem
      rw [elasticOperatorDual_apply] at h0
      simp only [Pi.sub_apply, hdiff_r, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, hp] at h0
      nlinarith

/-- **Existence of elastic-demand Wardrop equilibria (`10.20`, [dafermos1980]).** Every
elastic-demand multi-commodity network with continuous edge latencies and inverse demands on
`[0, ∞)` admits at least one elastic-demand Wardrop equilibrium. This differs from [dafermos1980]
by removing strong monotonicity via `VI.exists_isVISolution_of_continuousOn`. -/
@[main_result, cite dafermos1980 "Section 3, existence of traffic equilibrium"
    (relation := adapted)]
theorem exists_elastic_wardrop_equilibrium [DecidableEq K] [DecidableEq E]
    (W : ElasticWardropModel K E P)
    (hlat : ∀ e, ContinuousOn (W.latency e) (Set.Ici 0))
    (hdem : ∀ k, ContinuousOn (W.invDemand k) (Set.Ici 0)) :
    ∃ f, W.IsElasticWardropEquilibrium f := by
  have hF : ContinuousOn W.elasticOperatorDual W.feasibleFlows := by
    refine continuousOn_finsetSum _ fun p _ ↦ ?_
    have hc1 : ContinuousOn (fun f ↦ W.pathLatency f p) W.feasibleFlows :=
      continuousOn_finsetSum _ fun e _ ↦
        (hlat e).comp (W.continuous_edgeLoad e).continuousOn fun f hf ↦ W.edgeLoad_nonneg hf e
    have hc2 :
        ContinuousOn (fun f ↦ W.invDemand (W.od p) (W.odFlow f (W.od p))) W.feasibleFlows :=
      (hdem (W.od p)).comp (W.continuous_odFlow (W.od p)).continuousOn fun f hf ↦
        W.odFlow_nonneg hf (W.od p)
    exact (hc1.sub hc2).smul continuous_const.continuousOn
  obtain ⟨f, hf⟩ := VI.exists_isVISolution_of_continuousOn
    W.feasibleFlows_convex W.feasibleFlows_isCompact W.feasibleFlows_nonempty hF
  exact ⟨f, (W.elastic_wardrop_iff_vi_solution f).mpr hf⟩

/-- **Beckmann's elastic-demand potential**: `∑ e, F e (edgeLoad f e) - ∑ k, G k (odFlow f k)`. -/
def beckmannPotential [DecidableEq K] [DecidableEq E] (W : ElasticWardropModel K E P)
    (F : E → ℝ → ℝ) (G : K → ℝ → ℝ) (f : P → ℝ) : ℝ :=
  (∑ e : E, F e (W.edgeLoad f e)) - ∑ k : K, G k (W.odFlow f k)

theorem beckmannPotential_hasFDerivAt [DecidableEq K] [DecidableEq E]
    (W : ElasticWardropModel K E P) (F : E → ℝ → ℝ) (G : K → ℝ → ℝ)
    (hF : ∀ e t, HasDerivAt (F e) (W.latency e t) t)
    (hG : ∀ k t, HasDerivAt (G k) (W.invDemand k t) t) (f : P → ℝ) :
    HasFDerivAt (W.beckmannPotential F G) (W.elasticOperatorDual f) f := by
  have h1 : HasFDerivAt (fun g ↦ ∑ e : E, F e (W.edgeLoad g e))
      (∑ e : E, W.latency e (W.edgeLoad f e) • W.edgeLoadCLM e) f :=
    HasFDerivAt.fun_sum fun e _ ↦ by
      have heq : (fun g ↦ F e (W.edgeLoad g e)) = F e ∘ ⇑(W.edgeLoadCLM e) :=
        funext fun g ↦ by rw [Function.comp_apply, W.edgeLoadCLM_apply]
      rw [heq]
      have hder : HasDerivAt (F e) (W.latency e (W.edgeLoadCLM e f)) (W.edgeLoadCLM e f) := by
        rw [W.edgeLoadCLM_apply]; exact hF e (W.edgeLoad f e)
      simpa only [W.edgeLoadCLM_apply] using hder.comp_hasFDerivAt f (W.edgeLoadCLM e).hasFDerivAt
  have h2 : HasFDerivAt (fun g ↦ ∑ k : K, G k (W.odFlow g k))
      (∑ k : K, W.invDemand k (W.odFlow f k) • W.odFlowCLM k) f :=
    HasFDerivAt.fun_sum fun k _ ↦ by
      have heq : (fun g ↦ G k (W.odFlow g k)) = G k ∘ ⇑(W.odFlowCLM k) :=
        funext fun g ↦ by rw [Function.comp_apply, W.odFlowCLM_apply]
      rw [heq]
      have hder : HasDerivAt (G k) (W.invDemand k (W.odFlowCLM k f)) (W.odFlowCLM k f) := by
        rw [W.odFlowCLM_apply]; exact hG k (W.odFlow f k)
      simpa only [W.odFlowCLM_apply] using hder.comp_hasFDerivAt f (W.odFlowCLM k).hasFDerivAt
  have hop : (∑ e : E, W.latency e (W.edgeLoad f e) • W.edgeLoadCLM e) -
      (∑ k : K, W.invDemand k (W.odFlow f k) • W.odFlowCLM k) = W.elasticOperatorDual f := by
    ext v
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, edgeLoadCLM_apply, odFlowCLM_apply,
      elasticOperatorDual_apply, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · simp only [edgeLoad, pathLatency, Finset.mul_sum, Finset.sum_mul]
      calc
        ∑ e : E, ∑ p : P, W.latency e (∑ q, if e ∈ W.edges q then f q else 0) *
            (if e ∈ W.edges p then v p else 0)
            = ∑ p : P, ∑ e : E, W.latency e (∑ q, if e ∈ W.edges q then f q else 0) *
                (if e ∈ W.edges p then v p else 0) := Finset.sum_comm
        _ = ∑ p : P, ∑ e ∈ W.edges p,
              W.latency e (∑ q, if e ∈ W.edges q then f q else 0) * v p := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              have hite : ∀ e : E, W.latency e (∑ q, if e ∈ W.edges q then f q else 0) *
                  (if e ∈ W.edges p then v p else 0) =
                  if e ∈ W.edges p then W.latency e (∑ q, if e ∈ W.edges q then f q else 0) * v p
                  else 0 := fun e ↦ by split_ifs <;> simp
              simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
    · simp only [odFlow, Finset.mul_sum]
      calc
        ∑ k : K, ∑ p ∈ Finset.univ.filter (fun p ↦ W.od p = k),
            W.invDemand k (∑ q ∈ Finset.univ.filter (fun q ↦ W.od q = k), f q) * v p
            = ∑ k : K, ∑ p ∈ Finset.univ.filter (fun p ↦ W.od p = k),
                W.invDemand (W.od p) (∑ q ∈ Finset.univ.filter (fun q ↦ W.od q = W.od p), f q) *
                  v p :=
              Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p hp ↦ by
                rw [(Finset.mem_filter.mp hp).2]
        _ = ∑ p : P,
              W.invDemand (W.od p) (∑ q ∈ Finset.univ.filter (fun q ↦ W.od q = W.od p), f q) *
                v p := Finset.sum_fiberwise _ _ _
  have hsub := h1.sub h2
  rw [hop] at hsub
  exact hsub

/-- **Beckmann's elastic-demand optimization principle (`10.20`, [beckmann1956]).**
When every edge latency is nondecreasing on `[0, ∞)` and every inverse demand is nonincreasing on
`[0, ∞)`, elastic-demand Wardrop equilibria coincide with global minimizers of Beckmann's convex
potential over `W.feasibleFlows`. This differs from [beckmann1956] Chapter 3 by using finite OD
demand upper bounds `maxDemand k` and exact Fréchet first-order optimality on `P → ℝ`. -/
@[main_result, cite beckmann1956 "Chapter 3, elastic-demand equilibrium program"
    (relation := adapted)]
theorem elastic_wardrop_iff_beckmann_min [DecidableEq K] [DecidableEq E]
    (W : ElasticWardropModel K E P) (F : E → ℝ → ℝ) (G : K → ℝ → ℝ)
    (hF : ∀ e t, HasDerivAt (F e) (W.latency e t) t)
    (hG : ∀ k t, HasDerivAt (G k) (W.invDemand k t) t)
    (hmono : ∀ e, MonotoneOn (W.latency e) (Set.Ici 0))
    (hanti : ∀ k, AntitoneOn (W.invDemand k) (Set.Ici 0)) (f : P → ℝ) :
    W.IsElasticWardropEquilibrium f ↔
      f ∈ W.feasibleFlows ∧ IsMinOn (W.beckmannPotential F G) W.feasibleFlows f := by
  have hconv : ConvexOn ℝ W.feasibleFlows (W.beckmannPotential F G) := by
    refine ⟨W.feasibleFlows_convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hF_sum : (∑ e : E, F e (W.edgeLoad (a • x + b • y) e)) ≤
        a * (∑ e : E, F e (W.edgeLoad x e)) + b * (∑ e : E, F e (W.edgeLoad y e)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      have hFc := convexOn_Ici_of_monotoneOn' (fun t _ ↦ hF e t) (hmono e)
      have hlin : W.edgeLoad (a • x + b • y) e = a * W.edgeLoad x e + b * W.edgeLoad y e := by
        rw [← W.edgeLoadCLM_apply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          W.edgeLoadCLM_apply, W.edgeLoadCLM_apply]
      rw [hlin]
      exact hFc.2 (W.edgeLoad_nonneg hx e) (W.edgeLoad_nonneg hy e) ha hb hab
    have hG_sum : (∑ k : K, (-G k (W.odFlow (a • x + b • y) k))) ≤
        a * (∑ k : K, (-G k (W.odFlow x k))) + b * (∑ k : K, (-G k (W.odFlow y k))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hGc := convexOn_Ici_of_monotoneOn' (F := fun t ↦ -G k t) (f := fun t ↦ -W.invDemand k t)
        (fun t _ ↦ (hG k t).neg) (fun s hs t ht hst ↦ neg_le_neg (hanti k hs ht hst))
      have hlin : W.odFlow (a • x + b • y) k = a * W.odFlow x k + b * W.odFlow y k := by
        rw [← W.odFlowCLM_apply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          W.odFlowCLM_apply, W.odFlowCLM_apply]
      rw [hlin]
      exact hGc.2 (W.odFlow_nonneg hx k) (W.odFlow_nonneg hy k) ha hb hab
    simp only [beckmannPotential, smul_eq_mul, Finset.sum_neg_distrib] at hG_sum ⊢
    linarith
  rw [W.elastic_wardrop_iff_vi_solution f]
  exact ⟨fun ⟨hf, hvi⟩ ↦ ⟨hf, (hconv.isMinOn_iff_fderiv_apply_sub_nonneg hf
      (W.beckmannPotential_hasFDerivAt F G hF hG f)).mpr hvi⟩,
    fun ⟨hf, hmin⟩ ↦ ⟨hf, (hconv.isMinOn_iff_fderiv_apply_sub_nonneg hf
      (W.beckmannPotential_hasFDerivAt F G hF hG f)).mp hmin⟩⟩

end ElasticWardropModel

end ElasticWardrop

section TolledAndSideConstrained

namespace WardropModel

variable {K E P : Type*} [Fintype K] [Fintype E] [Fintype P]

/-- A Wardrop routing model modified by additive edge tolls `τ : E → ℝ`. -/
def tolled (W : WardropModel K E P) (τ : E → ℝ) : WardropModel K E P where
  od := W.od
  demand := W.demand
  demand_nonneg := W.demand_nonneg
  hasPath := W.hasPath
  edges := W.edges
  latency e t := W.latency e t + τ e

@[simp]
lemma tolled_edgeLoad [DecidableEq E] (W : WardropModel K E P) (τ : E → ℝ) (f : P → ℝ) (e : E) :
    (W.tolled τ).edgeLoad f e = W.edgeLoad f e := rfl

@[simp]
lemma tolled_feasibleFlows [DecidableEq K] (W : WardropModel K E P) (τ : E → ℝ) :
    (W.tolled τ).feasibleFlows = W.feasibleFlows := rfl

/-- A **side-constrained tolled Wardrop equilibrium** over `W.feasibleFlows ∩ C` solves the
Stampacchia VI for the tolled path-latency operator `(W.tolled τ).latencyDual`. -/
def IsSideConstrainedWardropEquilibrium [DecidableEq K] [DecidableEq E]
    (W : WardropModel K E P) (τ : E → ℝ) (C : Set (P → ℝ)) (f : P → ℝ) : Prop :=
  VI.IsVISolution (W.tolled τ).latencyDual (W.feasibleFlows ∩ C) f

/-- **Existence of side-constrained tolled Wardrop equilibria (`10.20`, [dafermos1980]).**
When the side-constrained feasible set `W.feasibleFlows ∩ C` is nonempty and closed convex and edge
latencies are continuous on `[0, ∞)`, a side-constrained tolled Wardrop equilibrium exists. This
differs from [dafermos1980] by covering arbitrary closed convex side constraints `C` (such as edge
capacity limits) without requiring monotonicity. -/
@[main_result, cite dafermos1980 "Section 3, capacitated and side-constrained equilibrium"
    (relation := adapted)]
theorem exists_side_constrained_tolled_wardrop [DecidableEq K] [DecidableEq E]
    (W : WardropModel K E P) (τ : E → ℝ) {C : Set (P → ℝ)}
    (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) (hne : (W.feasibleFlows ∩ C).Nonempty)
    (hcont : ∀ e, ContinuousOn (W.latency e) (Set.Ici 0)) :
    ∃ f, W.IsSideConstrainedWardropEquilibrium τ C f := by
  have hconv : Convex ℝ (W.feasibleFlows ∩ C) := W.feasibleFlows_convex.inter hC_conv
  have hcomp : IsCompact (W.feasibleFlows ∩ C) :=
    W.feasibleFlows_isCompact.of_isClosed_subset
      (W.feasibleFlows_isCompact.isClosed.inter hC_closed) Set.inter_subset_left
  have hF : ContinuousOn (W.tolled τ).latencyDual (W.feasibleFlows ∩ C) := by
    refine continuousOn_finsetSum _ fun p _ ↦ ?_
    have hlat : ContinuousOn (fun f ↦ (W.tolled τ).pathLatency f p) (W.feasibleFlows ∩ C) :=
      continuousOn_finsetSum _ fun e _ ↦
        ((hcont e).add continuousOn_const).comp (W.continuous_edgeLoad e).continuousOn fun f hf ↦
          W.edgeLoad_nonneg hf.1 e
    exact hlat.smul continuous_const.continuousOn
  exact VI.exists_isVISolution_of_continuousOn hconv hcomp hne hF

/-- Fréchet derivative of total social latency equals the marginal-cost Wardrop dual operator. -/
theorem socialLatency_hasFDerivAt [DecidableEq E] (W : WardropModel K E P) (lat' : E → ℝ → ℝ)
    (hderiv : ∀ e t, HasDerivAt (W.latency e) (lat' e t) t) (f : P → ℝ) :
    HasFDerivAt W.socialLatency
      ((W.tolled (fun e ↦ W.edgeLoad f e * lat' e (W.edgeLoad f e))).latencyDual f) f := by
  have hfun : W.socialLatency = fun g ↦ ∑ e : E, W.edgeLoad g e * W.latency e (W.edgeLoad g e) :=
    funext fun g ↦ W.socialLatency_eq_edgeSum g
  rw [hfun]
  have hterm : ∀ e : E,
      HasFDerivAt (fun g ↦ W.edgeLoad g e * W.latency e (W.edgeLoad g e))
        ((W.latency e (W.edgeLoad f e) + W.edgeLoad f e * lat' e (W.edgeLoad f e)) •
          W.edgeLoadCLM e) f := by
    intro e
    have hsd : HasDerivAt (fun t : ℝ ↦ t * W.latency e t)
        (W.latency e (W.edgeLoad f e) + W.edgeLoad f e * lat' e (W.edgeLoad f e))
        (W.edgeLoadCLM e f) := by
      rw [W.edgeLoadCLM_apply]
      have hm := (hasDerivAt_id (W.edgeLoad f e)).mul (hderiv e (W.edgeLoad f e))
      have hval : 1 * W.latency e (W.edgeLoad f e) +
          id (W.edgeLoad f e) * lat' e (W.edgeLoad f e) =
          W.latency e (W.edgeLoad f e) + W.edgeLoad f e * lat' e (W.edgeLoad f e) := by
        simp only [id_eq, one_mul]
      rw [hval] at hm
      exact hm
    have hcomp := hsd.comp_hasFDerivAt f (W.edgeLoadCLM e).hasFDerivAt
    have heq : (fun g ↦ W.edgeLoad g e * W.latency e (W.edgeLoad g e)) =
        (fun t ↦ t * W.latency e t) ∘ ⇑(W.edgeLoadCLM e) :=
      funext fun g ↦ by rw [Function.comp_apply, W.edgeLoadCLM_apply]
    rwa [heq]
  have hsum := HasFDerivAt.fun_sum fun e (_ : e ∈ Finset.univ) ↦ hterm e
  have hop : (∑ e : E, (W.latency e (W.edgeLoad f e) + W.edgeLoad f e * lat' e (W.edgeLoad f e)) •
        W.edgeLoadCLM e) =
      (W.tolled (fun e ↦ W.edgeLoad f e * lat' e (W.edgeLoad f e))).latencyDual f := by
    ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      edgeLoadCLM_apply, latencyDual_apply, edgeLoad, pathLatency, tolled, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hite : ∀ e : E,
        (W.latency e (∑ q, if e ∈ W.edges q then f q else 0) +
          (∑ q, if e ∈ W.edges q then f q else 0) *
            lat' e (∑ q, if e ∈ W.edges q then f q else 0)) *
          (if e ∈ W.edges p then v p else 0) =
        if e ∈ W.edges p then
          (W.latency e (∑ q, if e ∈ W.edges q then f q else 0) +
            (∑ q, if e ∈ W.edges q then f q else 0) *
              lat' e (∑ q, if e ∈ W.edges q then f q else 0)) * v p
        else 0 := fun e ↦ by split_ifs <;> simp
    have hsum_ite : (∑ e : E,
        (W.latency e (∑ q, if e ∈ W.edges q then f q else 0) +
          ∑ q, (if e ∈ W.edges q then f q else 0) *
            lat' e (∑ q', if e ∈ W.edges q' then f q' else 0)) *
          (if e ∈ W.edges p then v p else 0)) =
        ∑ e : E, if e ∈ W.edges p then
          (W.latency e (∑ q, if e ∈ W.edges q then f q else 0) +
            ∑ q, (if e ∈ W.edges q then f q else 0) *
              lat' e (∑ q', if e ∈ W.edges q' then f q' else 0)) * v p
        else 0 := Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
    rw [hsum_ite, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hop] at hsum
  exact hsum

/-- **Pigouvian marginal-cost toll theorem (`10.20`, [beckmann1956]).**
If `fStar` minimizes total social latency over `W.feasibleFlows`, then imposing the constant
Pigouvian edge tolls `τ e = W.edgeLoad fStar e * lat' e (W.edgeLoad fStar e)` makes `fStar` a
Wardrop equilibrium of `W.tolled τ`. No convexity of `socialLatency` is required for this
direction. This differs from [beckmann1956] Chapter 3 by establishing the result for arbitrary
differentiable latencies using exact Fréchet first-order optimality. -/
@[main_result, cite beckmann1956 "Chapter 3, marginal-cost efficiency tolls"
    (relation := adapted)]
theorem pigouvian_fixed_toll_wardrop_equilibrium [DecidableEq K] [DecidableEq E]
    (W : WardropModel K E P) (lat' : E → ℝ → ℝ)
    (hderiv : ∀ e t, HasDerivAt (W.latency e) (lat' e t) t)
    {fStar : P → ℝ} (hf : fStar ∈ W.feasibleFlows)
    (hmin : IsMinOn W.socialLatency W.feasibleFlows fStar) :
    (W.tolled (fun e ↦ W.edgeLoad fStar e * lat' e (W.edgeLoad fStar e))).IsWardropEquilibrium
      fStar := by
  rw [isWardropEquilibrium_iff_isVISolution]
  refine ⟨hf, fun g hg ↦ ?_⟩
  have hfd := W.socialLatency_hasFDerivAt lat' hderiv fStar
  have hline : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → fStar + t • (g - fStar) ∈ W.feasibleFlows := by
    intro t ht0 ht1
    have heq : fStar + t • (g - fStar) = (1 - t) • fStar + t • g := by
      ext p; simp; ring
    rw [heq]
    exact W.feasibleFlows_convex hf hg (by linarith) ht0 (by linarith)
  have hdt : HasDerivAt (fun t : ℝ ↦ W.socialLatency (fStar + t • (g - fStar)))
      ((W.tolled (fun e ↦ W.edgeLoad fStar e * lat' e (W.edgeLoad fStar e))).latencyDual fStar
        (g - fStar)) 0 := by
    have haff : HasDerivAt (fun t : ℝ ↦ fStar + t • (g - fStar)) (g - fStar) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (g - fStar) |>.const_add fStar
    have hfd0 : HasFDerivAt W.socialLatency
        ((W.tolled (fun e ↦ W.edgeLoad fStar e * lat' e (W.edgeLoad fStar e))).latencyDual fStar)
        (fStar + (0 : ℝ) • (g - fStar)) := by simpa using hfd
    have hcomp : HasDerivAt (W.socialLatency ∘ fun t : ℝ ↦ fStar + t • (g - fStar))
        ((W.tolled (fun e ↦ W.edgeLoad fStar e * lat' e (W.edgeLoad fStar e))).latencyDual fStar
          (g - fStar)) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 hfd0 haff
    exact hcomp
  by_contra hneg
  push Not at hneg
  have hslope := hdt.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ * (W.socialLatency (fStar + t • (g - fStar)) - W.socialLatency fStar) < 0 := by
    simpa only [zero_add, zero_smul, add_zero, smul_eq_mul] using
      hslope.eventually (gt_mem_nhds hneg)
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ⟨ht0, ht1⟩, hlt⟩ := (hmem.and hev).exists
  have hge : 0 ≤ W.socialLatency (fStar + t • (g - fStar)) - W.socialLatency fStar :=
    sub_nonneg.mpr (hmin (hline t ht0.le ht1.le))
  have hnonneg : 0 ≤ t⁻¹ * (W.socialLatency (fStar + t • (g - fStar)) - W.socialLatency fStar) :=
    mul_nonneg (inv_nonneg.mpr ht0.le) hge
  linarith

/-- **Dynamic marginal-cost pricing equivalence (`10.20`, [beckmann1956]).**
When the marginal-cost latency `t ↦ W.latency e t + t * lat' e t` is nondecreasing on `[0, ∞)` for
every edge `e`, Wardrop equilibria under the dynamic Pigouvian latency function coincide with
global minimizers of `W.socialLatency` over `W.feasibleFlows`. This differs from [beckmann1956]
by packaging the equivalence directly in terms of `WardropModel.socialLatency`. -/
@[main_result, cite beckmann1956 "Chapter 3, marginal-cost pricing equivalence"
    (relation := adapted)]
theorem marginal_cost_wardrop_iff_social_latency_min [DecidableEq K] [DecidableEq E]
    (W : WardropModel K E P) (lat' : E → ℝ → ℝ)
    (hderiv : ∀ e t, HasDerivAt (W.latency e) (lat' e t) t)
    (hmono : ∀ e, MonotoneOn (fun t ↦ W.latency e t + t * lat' e t) (Set.Ici 0)) (f : P → ℝ) :
    let Wmc : WardropModel K E P :=
      { od := W.od, demand := W.demand, demand_nonneg := W.demand_nonneg,
        hasPath := W.hasPath, edges := W.edges,
        latency := fun e t ↦ W.latency e t + t * lat' e t }
    Wmc.IsWardropEquilibrium f ↔
      f ∈ W.feasibleFlows ∧ IsMinOn W.socialLatency W.feasibleFlows f := by
  intro Wmc
  have hF : ∀ e t, HasDerivAt (fun s ↦ s * W.latency e s) (Wmc.latency e t) t := fun e t ↦ by
    have hm := (hasDerivAt_id t).mul (hderiv e t)
    have hval : 1 * W.latency e t + id t * lat' e t = W.latency e t + t * lat' e t := by
      simp only [id_eq, one_mul]
    rw [hval] at hm
    exact hm
  have hpot : Wmc.beckmannPotential (fun e s ↦ s * W.latency e s) = W.socialLatency :=
    funext fun g ↦ (W.socialLatency_eq_edgeSum g).symm
  simpa only [hpot, Wmc, feasibleFlows] using
    Wmc.isWardropEquilibrium_iff_isMinOn_beckmannPotential (fun e s ↦ s * W.latency e s) hF hmono f

end WardropModel

end TolledAndSideConstrained

section HilbertWardrop

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Hilbert-space asymmetric Wardrop VI existence (`10.20`, [dafermos1980]).**
For an arbitrary (possibly infinite-dimensional) real Hilbert space `H`, a closed convex feasible
flow set `K ⊆ H`, an anchor `a ∈ K`, and a monotone hemicontinuous (possibly asymmetric /
nonseparable) travel-cost operator `F : H → StrongDual ℝ H` that is asymptotically pairing-coercive
on `K`, there exists a Wardrop equilibrium solving `VI.IsVISolution F K f`. This differs from
[dafermos1980] by extending finite-dimensional routing networks to arbitrary real Hilbert spaces
and unbounded feasible sets. -/
@[main_result, cite dafermos1980 "Theorem 3.1, asymmetric traffic equilibrium VI"
    (relation := adapted)]
theorem exists_hilbert_wardrop_equilibrium_monotone {K : Set H}
    (hconv : Convex ℝ K) (hclosed : IsClosed K) {a : H} (ha : a ∈ K)
    {F : H → StrongDual ℝ H} (hmono : IsMonotoneOn F K)
    (hhemi : VI.IsHemicontinuousOn F K) (hco : VI.IsPairingCoerciveOn F K a) :
    ∃ f, VI.IsVISolution F K f :=
  VI.exists_isVISolution_of_pairingCoercive_reflexive hconv hclosed ha hmono hhemi hco

omit [CompleteSpace H] in
/-- **Uniqueness of Hilbert-space Wardrop equilibria under strict monotonicity.** -/
@[main_result, folklore]
theorem unique_hilbert_wardrop_of_strict_monotone {K : Set H}
    {F : H → StrongDual ℝ H}
    (hstrict : ∀ ⦃x y : H⦄, x ∈ K → y ∈ K → x ≠ y → 0 < (F x - F y) (x - y))
    {f g : H} (hf : VI.IsVISolution F K f) (hg : VI.IsVISolution F K g) :
    f = g := by
  by_contra hne
  have h1 := hf.2 hg.1
  have h2 := hg.2 hf.1
  have hpos := hstrict hf.1 hg.1 hne
  simp only [sub_apply, map_sub] at h1 h2 hpos
  linarith

end HilbertWardrop

section PolynomialWardropPoA

/-- Roughgarden's optimal smoothness parameter `μ_d = d / (d + 1)^((d + 1) / d)` for degree-`d`
nonnegative polynomial Wardrop latencies (`μ_0 = 0`, `μ_1 = 1/4`, `μ_2 = 2/(3√3)`). -/
noncomputable def polyPoAMu (d : ℕ) : ℝ :=
  if d = 0 then 0 else (d : ℝ) / ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / (d : ℝ))

lemma polyPoAMu_zero : polyPoAMu 0 = 0 := by simp [polyPoAMu]

lemma polyPoAMu_one : polyPoAMu 1 = 1 / 4 := by
  simp only [polyPoAMu, one_ne_zero, ite_false, Nat.cast_one]
  norm_num

lemma polyPoAMu_nonneg (d : ℕ) : 0 ≤ polyPoAMu d := by
  unfold polyPoAMu
  split_ifs with h
  · exact le_rfl
  · positivity

lemma polyPoAMu_lt_one (d : ℕ) : polyPoAMu d < 1 := by
  unfold polyPoAMu
  split_ifs with h
  · norm_num
  · have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hpow : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / (d : ℝ)) := by
      have hexp : (1 : ℝ) ≤ ((d : ℝ) + 1) / (d : ℝ) := (one_le_div hd).mpr (by linarith)
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (d : ℝ) + 1) hexp
    have hden : 0 < ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / (d : ℝ)) := by positivity
    rw [div_lt_one hden]
    linarith

lemma polyPoAMu_mono {m d : ℕ} (hmd : m ≤ d) : polyPoAMu m ≤ polyPoAMu d := by
  by_cases hm : m = 0
  · subst hm; rw [polyPoAMu_zero]; exact polyPoAMu_nonneg d
  have hd : d ≠ 0 := by omega
  let g : ℝ → ℝ := fun t ↦ Real.log t - ((t + 1) / t) * Real.log (t + 1)
  have hg_deriv : ∀ t : ℝ, 0 < t → HasDerivAt g (Real.log (t + 1) / t ^ 2) t := by
    intro t ht
    have ht1 : 0 < t + 1 := by linarith
    have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.ne'
    have h2 : HasDerivAt (fun s : ℝ ↦ (s + 1) / s) (-1 / t ^ 2) t := by
      have hsub := ((hasDerivAt_id t).add_const 1).div (hasDerivAt_id t) ht.ne'
      have hfun : (fun s : ℝ ↦ (s + 1) / s) = (fun x ↦ id x + 1) / id := rfl
      have hval : (1 * id t - (id t + 1) * 1) / id t ^ 2 = -1 / t ^ 2 := by
        simp only [id_eq]; ring
      rwa [← hfun, hval] at hsub
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.log (s + 1)) (t + 1)⁻¹ t := by
      have hcomp := (Real.hasDerivAt_log ht1.ne').comp t ((hasDerivAt_id t).add_const 1)
      have hval : (t + 1)⁻¹ * 1 = (t + 1)⁻¹ := mul_one _
      have hfun : Real.log ∘ (fun x : ℝ ↦ id x + 1) = fun s : ℝ ↦ Real.log (s + 1) := rfl
      rw [hfun, hval] at hcomp
      exact hcomp
    convert h1.sub (h2.mul h3) using 1
    field_simp [ht.ne', ht1.ne']
    ring
  have hg_mono : MonotoneOn g (Set.Ioi 0) := by
    refine (strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt) ?_).monotoneOn
    intro t ht
    rw [interior_Ioi] at ht
    rw [(hg_deriv t ht).deriv]
    exact div_pos (Real.log_pos (by linarith [Set.mem_Ioi.mp ht])) (sq_pos_of_pos ht)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hlog_le : g m ≤ g d := hg_mono hm_pos hd_pos (Nat.cast_le.mpr hmd)
  have hexp_eq : ∀ k : ℕ, k ≠ 0 → Real.exp (g k) = polyPoAMu k := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    simp only [polyPoAMu, hk, ite_false, g, Real.exp_sub, Real.exp_log hk_pos]
    congr 1
    rw [Real.rpow_def_of_pos hk1_pos, mul_comm]
  rw [← hexp_eq m hm, ← hexp_eq d hd]
  exact Real.exp_le_exp.mpr hlog_le

/-- Weighted Young inequality for monomials: for all `d ≥ 1` and `x, y ≥ 0`,
`y * x ^ d ≤ y ^ (d + 1) + polyPoAMu d * x ^ (d + 1)`. -/
lemma young_monomial_bound {d : ℕ} (hd : 1 ≤ d) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y * x ^ d ≤ y ^ (d + 1) + polyPoAMu d * x ^ (d + 1) := by
  have hd_ne : d ≠ 0 := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  let w₁ : ℝ := 1 / ((d : ℝ) + 1)
  let w₂ : ℝ := (d : ℝ) / ((d : ℝ) + 1)
  have hw₁ : 0 ≤ w₁ := by positivity
  have hw₂ : 0 ≤ w₂ := by positivity
  have hw_sum : w₁ + w₂ = 1 := by
    dsimp [w₁, w₂]; field_simp [hd1_pos.ne']; ring
  let u : ℝ := y ^ (d + 1) * ((d : ℝ) + 1)
  let v : ℝ := x ^ (d + 1) * (((d : ℝ) + 1) / ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / (d : ℝ)))
  have hu : 0 ≤ u := by positivity
  have hv : 0 ≤ v := by positivity
  have ham := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hu hv hw_sum
  have hrhs : w₁ * u + w₂ * v = y ^ (d + 1) + polyPoAMu d * x ^ (d + 1) := by
    simp only [polyPoAMu, hd_ne, ite_false, w₁, w₂, u, v]
    field_simp [hd1_pos.ne']
  have hlhs : u ^ w₁ * v ^ w₂ = y * x ^ d := by
    have hpow_y : (y ^ (d + 1)) ^ w₁ = y := by
      rw [← Real.rpow_natCast y (d + 1), ← Real.rpow_mul hy]
      have : ((d + 1 : ℕ) : ℝ) * w₁ = 1 := by
        push_cast; dsimp [w₁]; field_simp [hd1_pos.ne']
      rw [this, Real.rpow_one]
    have hpow_x : (x ^ (d + 1)) ^ w₂ = x ^ d := by
      rw [← Real.rpow_natCast x (d + 1), ← Real.rpow_mul hx]
      have : ((d + 1 : ℕ) : ℝ) * w₂ = (d : ℝ) := by
        push_cast; dsimp [w₂]; field_simp [hd1_pos.ne']
      rw [this, Real.rpow_natCast]
    have hcoeff : ((d : ℝ) + 1) ^ w₁ *
        (((d : ℝ) + 1) / ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / (d : ℝ))) ^ w₂ = 1 := by
      have hdiv : ((d : ℝ) + 1) / ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / (d : ℝ)) =
          ((d : ℝ) + 1) ^ (1 - ((d : ℝ) + 1) / (d : ℝ)) := by
        rw [Real.rpow_sub hd1_pos, Real.rpow_one]
      rw [hdiv, ← Real.rpow_mul hd1_pos.le, ← Real.rpow_add hd1_pos]
      have hexp : w₁ + (1 - ((d : ℝ) + 1) / (d : ℝ)) * w₂ = 0 := by
        dsimp [w₁, w₂]; field_simp [hd_pos.ne', hd1_pos.ne']; ring
      rw [hexp, Real.rpow_zero]
    rw [Real.mul_rpow (by positivity) hd1_pos.le,
      Real.mul_rpow (by positivity) (by positivity), hpow_y, hpow_x]
    calc
      y * ((d : ℝ) + 1) ^ w₁ *
          (x ^ d * (((d : ℝ) + 1) / ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / (d : ℝ))) ^ w₂)
          = y * x ^ d * (((d : ℝ) + 1) ^ w₁ *
              (((d : ℝ) + 1) / ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / (d : ℝ))) ^ w₂) := by ring
      _ = y * x ^ d := by rw [hcoeff, mul_one]
  rwa [hlhs, hrhs] at ham

/-- **Roughgarden–Tardos polynomial Wardrop Price of Anarchy (`10.21`, [roughgarden2015]).**
For any degree `d ≥ 1` and any multi-commodity Wardrop routing network with nonnegative polynomial
edge latencies `latency e t = ∑ m ∈ range (d + 1), a e m * t ^ m` (`a e m ≥ 0`), every Wardrop
equilibrium `f` satisfies `(1 - polyPoAMu d) * socialLatency f ≤ socialLatency g` and hence
`socialLatency f ≤ ((d + 1)^((d + 1)/d) / ((d + 1)^((d + 1)/d) - d)) * socialLatency g` against
every feasible flow `g`. At `d = 1` this recovers `4 / 3`. This differs from [roughgarden2015]
Section 4 by giving the explicit finite-degree bound directly via weighted Young's inequality. -/
@[main_result, cite roughgarden2015 "Section 4, polynomial congestion games PoA"
    (relation := adapted)]
theorem wardrop_polynomial_poa_bound {K E P : Type*} [Fintype K] [Fintype E] [Fintype P]
    [DecidableEq K] [DecidableEq E] (W : WardropModel K E P) (d : ℕ) (hd : 1 ≤ d)
    (a : E → ℕ → ℝ) (ha : ∀ e m, 0 ≤ a e m)
    (hlat : ∀ e t, W.latency e t = ∑ m ∈ Finset.range (d + 1), a e m * t ^ m)
    {f g : P → ℝ} (hf : W.IsWardropEquilibrium f) (hg : g ∈ W.feasibleFlows) :
    (1 - polyPoAMu d) * W.socialLatency f ≤ W.socialLatency g ∧
      W.socialLatency f ≤
        (((d : ℝ) + 1) ^ (((d : ℝ) + 1) / (d : ℝ)) /
          (((d : ℝ) + 1) ^ (((d : ℝ) + 1) / (d : ℝ)) - (d : ℝ))) * W.socialLatency g := by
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
        polyPoAMu d * (W.edgeLoad f e * W.latency e (W.edgeLoad f e)) := by
    intro e
    have hx : 0 ≤ W.edgeLoad f e := W.edgeLoad_nonneg hf.1 e
    have hy : 0 ≤ W.edgeLoad g e := W.edgeLoad_nonneg hg e
    rw [hlat e (W.edgeLoad f e), hlat e (W.edgeLoad g e)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hcoeff : 0 ≤ a e m := ha e m
    by_cases hm0 : m = 0
    · subst hm0
      simp only [pow_zero, mul_one]
      have hnn : 0 ≤ polyPoAMu d * (W.edgeLoad f e * a e 0) :=
        mul_nonneg (polyPoAMu_nonneg d) (mul_nonneg hx hcoeff)
      linarith
    · have hym := young_monomial_bound (Nat.pos_of_ne_zero hm0) hx hy
      have hμ_le := polyPoAMu_mono hmd
      have hstep : W.edgeLoad g e * W.edgeLoad f e ^ m ≤
          W.edgeLoad g e ^ (m + 1) + polyPoAMu d * W.edgeLoad f e ^ (m + 1) :=
        hym.trans (add_le_add_right (mul_le_mul_of_nonneg_right hμ_le (pow_nonneg hx _)) _)
      have hmul := mul_le_mul_of_nonneg_left hstep hcoeff
      have hl : a e m * (W.edgeLoad g e * W.edgeLoad f e ^ m) =
          W.edgeLoad g e * (a e m * W.edgeLoad f e ^ m) := by ring
      have hr : a e m * (W.edgeLoad g e ^ (m + 1) + polyPoAMu d * W.edgeLoad f e ^ (m + 1)) =
          W.edgeLoad g e * (a e m * W.edgeLoad g e ^ m) +
            polyPoAMu d * (W.edgeLoad f e * (a e m * W.edgeLoad f e ^ m)) := by
        rw [pow_succ, pow_succ]; ring
      rwa [hl, hr] at hmul
  have hsum := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) ↦ hpt e
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← W.socialLatency_eq_edgeSum f,
    ← W.socialLatency_eq_edgeSum g] at hsum
  have hlin : (1 - polyPoAMu d) * W.socialLatency f ≤ W.socialLatency g := by
    linarith [hvi', hcross]
  refine ⟨hlin, ?_⟩
  have hpos : 0 < 1 - polyPoAMu d := sub_pos.mpr (polyPoAMu_lt_one d)
  have hd_ne : d ≠ 0 := by omega
  have hden_pos : 0 < ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / (d : ℝ)) := by positivity
  have hfrac : (1 - polyPoAMu d)⁻¹ =
      ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / (d : ℝ)) /
        (((d : ℝ) + 1) ^ (((d : ℝ) + 1) / (d : ℝ)) - (d : ℝ)) := by
    simp only [polyPoAMu, hd_ne, ite_false]
    have hsub_ne : ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / (d : ℝ)) - (d : ℝ) ≠ 0 := by
      have h1 : 1 - (d : ℝ) / ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / (d : ℝ)) ≠ 0 := by
        have := polyPoAMu_lt_one d
        simp only [polyPoAMu, hd_ne, ite_false] at this
        linarith
      field_simp [hden_pos.ne'] at h1
      exact div_ne_zero_iff.mp h1 |>.1
    field_simp [hden_pos.ne', hsub_ne]
  rw [← hfrac]
  exact (le_inv_mul_iff₀ hpos).mpr hlin

end PolynomialWardropPoA

end OptimizationDynamics.Game
