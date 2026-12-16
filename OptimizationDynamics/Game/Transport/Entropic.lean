/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Game.Transport.Compact
public import OptimizationDynamics.Game.Transport.Finite
public import OptimizationDynamics.Geometry.Simplex.Entropy
import OptimizationDynamics.Meta.Provenance

/-!
# Constructed finite entropic transport minima

The existing negative entropy of the uncurried plan regularizes the existing
finite transport cost. Boundary-continuous strict convexity and the compact
coupling polytope construct a unique optimum for positive regularization,
including arbitrary equal finite masses and zero marginal entries. For probability
mass, Gibbs' variational inequality gives an explicit linear-cost bias bound and
its zero-regularization limit. Additive log potentials give a relative-entropy
gap identity and sufficient optimality. No scaling iteration or convergence
certificate is supplied to the existence theorem.
-/

@[expose] public section

noncomputable section

open Finset Set
open Filter Topology

namespace OptimizationDynamics.Transport

variable {α β : Type*} [Fintype α] [Fintype β]
  {p : α → ℝ} {q : β → ℝ}

/-- Negative entropy of the plan, reusing `negEntropy` on the product index type.
The convention `0 log 0 = 0` includes boundary and zero-mass couplings. -/
def couplingEntropy (π : α → β → ℝ) : ℝ := negEntropy (Function.uncurry π)

/-- Finite plan entropy is continuous even at entries equal to zero. -/
theorem continuous_couplingEntropy : Continuous (couplingEntropy : (α → β → ℝ) → ℝ) := by
  unfold couplingEntropy negEntropy
  fun_prop

/-- Negative entropy is strictly convex on every finite coupling polytope,
including its boundary. Distinct plans differ at a scalar strictly convex coordinate. -/
@[main_result, folklore]
theorem strictConvexOn_couplingEntropy (p : α → ℝ) (q : β → ℝ) :
    StrictConvexOn ℝ {π | IsCoupling p q π} couplingEntropy := by
  classical
  refine ⟨convex_setOf_isCoupling p q, ?_⟩
  intro π hπ ρ hρ hne a b ha hb hab
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
  simp only [couplingEntropy, negEntropy, smul_eq_mul, mul_sum, ← sum_add_distrib]
  apply sum_lt_sum
  · intro k _
    exact Real.convexOn_mul_log.2 (hπ.1 k.1 k.2) (hρ.1 k.1 k.2) ha.le hb.le hab
  · refine ⟨(i, j), mem_univ _, ?_⟩
    exact Real.strictConvexOn_mul_log.2 (hπ.1 i j) (hρ.1 i j) hj ha hb hab

/-- The actual finite primal objective `cost + ε * negative entropy`. -/
def entropicTransportCost (c : α → β → ℝ) (ε : ℝ) (π : α → β → ℝ) : ℝ :=
  transportCost c π + ε * couplingEntropy π

/-- The entropic objective is continuous for every finite real cost and parameter. -/
theorem continuous_entropicTransportCost (c : α → β → ℝ) (ε : ℝ) :
    Continuous (entropicTransportCost c ε) :=
  (continuous_transportCost c).add (continuous_const.mul continuous_couplingEntropy)

/-- Positive entropic regularization makes the actual finite primal objective strictly convex. -/
theorem strictConvexOn_entropicTransportCost (p : α → ℝ) (q : β → ℝ)
    (c : α → β → ℝ) {ε : ℝ} (hε : 0 < ε) :
    StrictConvexOn ℝ {π | IsCoupling p q π} (entropicTransportCost c ε) := by
  refine ⟨convex_setOf_isCoupling p q, ?_⟩
  intro π hπ ρ hρ hne a b ha hb hab
  have hh := (strictConvexOn_couplingEntropy p q).2 hπ hρ hne ha hb hab
  simp only [smul_eq_mul] at hh
  have hh' := mul_lt_mul_of_pos_left hh hε
  simp only [entropicTransportCost, smul_eq_mul, transportCost_smul_add]
  nlinarith only [hh']

/-- Every feasible finite transport problem has a unique entropic minimizer
for `ε > 0`. Compactness constructs a minimum; no optimizer is supplied. -/
@[main_result, folklore]
theorem exists_unique_entropicCoupling_of_feasible (hfeas : ∃ π, IsCoupling p q π)
    (c : α → β → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃! π, IsCoupling p q π ∧ IsMinOn (entropicTransportCost c ε) {ρ | IsCoupling p q ρ} π := by
  obtain ⟨π, hπ, hmin⟩ := (isCompact_setOf_isCoupling p q).exists_isMinOn hfeas
    (continuous_entropicTransportCost c ε).continuousOn
  exact ⟨π, ⟨hπ, hmin⟩, fun ρ hρ ↦
    (strictConvexOn_entropicTransportCost p q c hε).eq_of_isMinOn hρ.2 hmin hρ.1 hπ⟩

/-- Nonnegative finite marginals of equal mass construct a unique entropic
minimizer for `ε > 0`, including zero mass, zero rows/columns and empty index types. -/
@[main_result, folklore]
theorem exists_unique_entropicCoupling (hp : ∀ a, 0 ≤ p a) (hq : ∀ b, 0 ≤ q b)
    (hm : (∑ a, p a) = ∑ b, q b) (c : α → β → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃! π, IsCoupling p q π ∧ IsMinOn (entropicTransportCost c ε) {ρ | IsCoupling p q ρ} π :=
  exists_unique_entropicCoupling_of_feasible (exists_isCoupling_iff.mpr ⟨hp, hq, hm⟩) c hε

/-- The actual entropic optimizer chosen from proved unique existence.
Feasibility and positive regularization are explicit inputs. -/
def entropicCoupling (hfeas : ∃ π, IsCoupling p q π)
    (c : α → β → ℝ) {ε : ℝ} (hε : 0 < ε) : α → β → ℝ :=
  (exists_unique_entropicCoupling_of_feasible hfeas c hε).exists.choose

/-- The constructed optimizer has the prescribed nonnegative marginals. -/
theorem entropicCoupling_isCoupling (hfeas : ∃ π, IsCoupling p q π)
    (c : α → β → ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsCoupling p q (entropicCoupling hfeas c hε) :=
  (exists_unique_entropicCoupling_of_feasible hfeas c hε).exists.choose_spec.1

/-- The constructed optimizer minimizes the actual entropic objective. -/
theorem entropicCoupling_isMinOn (hfeas : ∃ π, IsCoupling p q π)
    (c : α → β → ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsMinOn (entropicTransportCost c ε) {π | IsCoupling p q π} (entropicCoupling hfeas c hε) :=
  (exists_unique_entropicCoupling_of_feasible hfeas c hε).exists.choose_spec.2

/-- A probability-mass coupling belongs to the existing product-index simplex. -/
theorem IsCoupling.uncurry_mem_simplex {π : α → β → ℝ} (hπ : IsCoupling p q π)
    (hp : (∑ a, p a) = 1) : Function.uncurry π ∈ simplex (α × β) := by
  refine ⟨fun i ↦ hπ.1 i.1 i.2, ?_⟩
  simpa only [Fintype.sum_prod_type, Function.uncurry_apply_pair, hπ.2.1] using hp

/-- Probability-mass plan entropy lies between minus log cardinality and zero.
The lower bound reuses the existing Gibbs variational inequality. -/
theorem IsCoupling.couplingEntropy_bounds {π : α → β → ℝ} (hπ : IsCoupling p q π)
    (hp : (∑ a, p a) = 1) :
    -Real.log (Fintype.card (α × β)) ≤ couplingEntropy π ∧ couplingEntropy π ≤ 0 := by
  have hflat := hπ.uncurry_mem_simplex hp
  have := nonempty_of_mem_simplex hflat
  constructor
  · have hh := sum_mul_sub_negEntropy_le_logSumExp hflat (0 : α × β → ℝ)
    simp only [Pi.zero_apply, mul_zero, sum_const_zero, zero_sub, logSumExp,
      Real.exp_zero, sum_const, card_univ, nsmul_eq_mul, mul_one] at hh
    dsimp only [couplingEntropy]
    linarith
  · unfold couplingEntropy negEntropy
    exact sum_nonpos fun i _ ↦
      Real.mul_log_nonpos (hflat.1 i) (le_one_of_mem_simplex hflat i)

/-- The constructed entropic plan has linear-cost excess between zero and
`ε * log(card (α × β))` on probability-mass problems. Both optima are constructed. -/
@[main_result, folklore]
theorem entropicCoupling_cost_gap_le (hfeas : ∃ π, IsCoupling p q π)
    (hp : (∑ a, p a) = 1) (c : α → β → ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ transportCost c (entropicCoupling hfeas c hε) - optimalTransportCost p q c ∧
      transportCost c (entropicCoupling hfeas c hε) - optimalTransportCost p q c ≤
        ε * Real.log (Fintype.card (α × β)) := by
  obtain ⟨ρ, hρ, hcρ⟩ := exists_optimalCoupling_of_feasible hfeas c
  have hπ := entropicCoupling_isCoupling hfeas c hε
  have hmin := entropicCoupling_isMinOn hfeas c hε hρ
  have hlow := mul_le_mul_of_nonneg_left (hπ.couplingEntropy_bounds hp).1 hε.le
  have hupp := mul_nonpos_of_nonneg_of_nonpos hε.le (hρ.couplingEntropy_bounds hp).2
  change transportCost c (entropicCoupling hfeas c hε) +
    ε * couplingEntropy (entropicCoupling hfeas c hε) ≤
    transportCost c ρ + ε * couplingEntropy ρ at hmin
  rw [hcρ] at hmin
  exact ⟨sub_nonneg.mpr (optimalTransportCost_le hπ c), by linarith⟩

/-- For any positive regularization sequence tending to zero, the actual
entropic plans have linear costs tending to the attained unregularized value.
This parameter limit is distinct from convergence of a scaling algorithm. -/
@[main_result, folklore]
theorem entropicCoupling_cost_tendsto (hfeas : ∃ π, IsCoupling p q π)
    (hp : (∑ a, p a) = 1) (c : α → β → ℝ) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ transportCost c (entropicCoupling hfeas c (hε n)))
      atTop (𝓝 (optimalTransportCost p q c)) := by
  have hgap := squeeze_zero
    (fun n ↦ (entropicCoupling_cost_gap_le hfeas hp c (hε n)).1)
    (fun n ↦ (entropicCoupling_cost_gap_le hfeas hp c (hε n)).2)
    (by simpa using hlim.mul_const (Real.log (Fintype.card (α × β))))
  simpa only [sub_add_cancel, zero_add] using hgap.add_const (optimalTransportCost p q c)

/-- Additive log potentials give the exact objective gap as the existing real
relative-entropy expression times `ε`. Its interpretation as KL and use of Gibbs
inequality require a strictly positive reference plan. -/
@[main_result, folklore]
theorem entropicTransportCost_sub_eq_relativeEntropy
    {π ρ : α → β → ℝ} (hπ : IsCoupling p q π) (hρ : IsCoupling p q ρ)
    {c : α → β → ℝ} {ε : ℝ} {u : α → ℝ} {v : β → ℝ}
    (hpot : ∀ a b, c a b + ε * Real.log (π a b) = u a + v b) :
    entropicTransportCost c ε ρ - entropicTransportCost c ε π =
      ε * relativeEntropy (Function.uncurry ρ) (Function.uncurry π) := by
  have hid (σ : α → β → ℝ) :
      entropicTransportCost c ε σ - ε * relativeEntropy (Function.uncurry σ) (Function.uncurry π) =
        transportCost (fun a b ↦ c a b + ε * Real.log (π a b)) σ := by
    simp only [entropicTransportCost, couplingEntropy, negEntropy, relativeEntropy,
      Fintype.sum_prod_type, Function.uncurry_apply_pair, transportCost,
      mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
  have hh := hid ρ
  simp_rw [hpot] at hh
  rw [hρ.transportCost_add_potentials u v, ← hπ.transportCost_add_potentials u v] at hh
  simp_rw [← hpot] at hh
  rw [← hid π, relativeEntropy_self, mul_zero, sub_zero] at hh
  linarith

/-- A strictly positive feasible plan with additive log potentials minimizes
the entropic objective for nonnegative regularization, by the existing Gibbs inequality. -/
@[main_result, folklore]
theorem isMinOn_entropicTransportCost_of_potentials
    {π : α → β → ℝ} (hπ : IsCoupling p q π) (hpos : ∀ a b, 0 < π a b)
    {c : α → β → ℝ} {ε : ℝ} (hε : 0 ≤ ε) {u : α → ℝ} {v : β → ℝ}
    (hpot : ∀ a b, c a b + ε * Real.log (π a b) = u a + v b) :
    IsMinOn (entropicTransportCost c ε) {ρ | IsCoupling p q ρ} π := by
  intro ρ hρ
  change entropicTransportCost c ε π ≤ entropicTransportCost c ε ρ
  apply sub_nonneg.mp
  rw [entropicTransportCost_sub_eq_relativeEntropy hπ hρ hpot]
  apply mul_nonneg hε
  exact relativeEntropy_nonneg (fun i ↦ hρ.1 i.1 i.2) (fun i ↦ hpos i.1 i.2)
    (by simp only [Fintype.sum_prod_type, Function.uncurry_apply_pair, hρ.2.1, hπ.2.1])

/-- Positive log-potential certificates identify the constructed unique entropic optimizer. -/
theorem entropicCoupling_eq_of_potentials (hfeas : ∃ π, IsCoupling p q π)
    {π : α → β → ℝ} (hπ : IsCoupling p q π) (hpos : ∀ a b, 0 < π a b)
    {c : α → β → ℝ} {ε : ℝ} (hε : 0 < ε) {u : α → ℝ} {v : β → ℝ}
    (hpot : ∀ a b, c a b + ε * Real.log (π a b) = u a + v b) :
    entropicCoupling hfeas c hε = π :=
  (strictConvexOn_entropicTransportCost p q c hε).eq_of_isMinOn
    (entropicCoupling_isMinOn hfeas c hε)
    (isMinOn_entropicTransportCost_of_potentials hπ hpos hε.le hpot)
    (entropicCoupling_isCoupling hfeas c hε) hπ

end OptimizationDynamics.Transport
