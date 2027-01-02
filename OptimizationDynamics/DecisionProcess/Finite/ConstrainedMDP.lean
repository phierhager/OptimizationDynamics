/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.DecisionProcess.Finite.Occupancy
import Mathlib.Analysis.LocallyConvex.Separation
import OptimizationDynamics.DecisionProcess.Finite.OccupancyGeometry
import OptimizationDynamics.DecisionProcess.Finite.OccupancyPolicy

/-!
# Altman (1999) Constrained MDPs: Occupation Measures and Strong Lagrangian Duality

Builds directly on `Finite/Occupancy.lean`, `Finite/OccupancyGeometry.lean`, and
`Finite/OccupancyPolicy.lean` to prove the core theorems of **Altman (1999)** for finite
discounted constrained Markov decision processes (CMDPs):

1. **Constrained occupation polytope & policy existence**:
   - `IsConstrainedOccupancy`: `M.IsOccupancy μ x ∧ ∀ k, constraintCost d k x ≤ b k`.
   - `isCompact_constrainedOccupancy`, `convex_constrainedOccupancy`: compactness & convexity.
   - `exists_optimal_constrained_policy`: whenever the constrained polytope is nonempty, there
     exists an **optimal stationary randomized policy `π*`** minimizing discounted cost subject to
     all `m` discounted inequality constraints!
2. **Altman's Strong Lagrangian Duality, Saddle Point & Complementary Slackness**:
   - Under Slater's condition `∃ x, M.IsOccupancy μ x ∧ ∀ k, constraintCost d k x < b k`, proved
     via `geometric_hahn_banach_point_open` on `ℝ × (Fin m → ℝ)`:
     - `altman_strong_duality`: existence of `λ* ≥ 0` and optimal `x*` such that
       1. `x*` solves the constrained problem (`∀ x` feasible, `⟨x*, c⟩ ≤ ⟨x, c⟩`),
       2. `lagrangian x* λ ≤ lagrangian x* λ* ≤ lagrangian x λ*` for all `λ ≥ 0`, `x ∈ 𝒪`
          (**exact saddle point & zero duality gap!**),
       3. `∀ k, λ* k * (constraintCost d k x* - b k) = 0` (**exact complementary slackness!**).
3. **Unconstrained penalized MDP reduction**:
   - `altman_optimal_for_penalized_mdp`: the stationary randomized policy `π*` induced by `x*`
     via `M.policyOfOccupancy` attains the exact optimal value of the unconstrained MDP with
     penalized cost `M.cost s a + ∑_k λ* k * d k s a`!

## References
* Missing keys for integrator: `altman1999`.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.DecisionProcess.Finite.Altman

open OptimizationDynamics

variable {S : Type*} {A : S → Type*} [Fintype S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]

/-- Inner product `⟨x, f⟩ = ∑_s ∑_a x s a * f s a` for a finite occupancy measure `x`. -/
def occPairing (x f : (s : S) → A s → ℝ) : ℝ :=
  ∑ s : S, ∑ a : A s, x s a * f s a

omit [∀ s, Nonempty (A s)] in
theorem occPairing_add_left (x y f : (s : S) → A s → ℝ) :
    occPairing (x + y) f = occPairing x f + occPairing y f := by
  simp only [occPairing, Pi.add_apply, add_mul, sum_add_distrib]

omit [∀ s, Nonempty (A s)] in
theorem occPairing_smul_left (t : ℝ) (x f : (s : S) → A s → ℝ) :
    occPairing (t • x) f = t * occPairing x f := by
  simp only [occPairing, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]

omit [∀ s, Nonempty (A s)] in
theorem continuous_occPairing (f : (s : S) → A s → ℝ) :
    Continuous fun x : (s : S) → A s → ℝ ↦ occPairing x f := by
  refine continuous_finsetSum univ fun s _ ↦ continuous_finsetSum univ fun a _ ↦ ?_
  have hc : Continuous fun x : (s : S) → A s → ℝ ↦ x s a :=
    (continuous_apply a).comp (continuous_apply s)
  exact hc.mul continuous_const

/-- Finite-constraint CMDP feasibility: `x ∈ 𝒪(μ)` and `⟨x, d k⟩ ≤ b k` for all `k : Fin m`. -/
def IsConstrainedOccupancy {m : ℕ} (M : FiniteMDP S A) (μ : S → ℝ)
    (d : Fin m → (s : S) → A s → ℝ) (b : Fin m → ℝ) (x : (s : S) → A s → ℝ) : Prop :=
  M.IsOccupancy μ x ∧ ∀ k : Fin m, occPairing x (d k) ≤ b k

/-- **Lagrangian** `L(x, λ) = ⟨x, c⟩ + ∑_k λ_k * (⟨x, d k⟩ - b k)`. -/
def cmdpLagrangian {m : ℕ} (M : FiniteMDP S A)
    (d : Fin m → (s : S) → A s → ℝ) (b : Fin m → ℝ)
    (x : (s : S) → A s → ℝ) (lam : Fin m → ℝ) : ℝ :=
  M.occupancyCost x + ∑ k : Fin m, lam k * (occPairing x (d k) - b k)

omit [∀ s, Nonempty (A s)] in
/-- **Convexity of the constrained occupation polytope**. -/
theorem convex_constrainedOccupancy {m : ℕ} (M : FiniteMDP S A) (μ : S → ℝ)
    (d : Fin m → (s : S) → A s → ℝ) (b : Fin m → ℝ) :
    Convex ℝ {x | IsConstrainedOccupancy M μ d b x} := fun x hx y hy u v hu hv huv ↦ by
  refine ⟨M.convex_setOf_isOccupancy μ hx.1 hy.1 hu hv huv, fun k ↦ ?_⟩
  rw [occPairing_add_left, occPairing_smul_left, occPairing_smul_left]
  calc u * occPairing x (d k) + v * occPairing y (d k)
      ≤ u * b k + v * b k := add_le_add (mul_le_mul_of_nonneg_left (hx.2 k) hu)
          (mul_le_mul_of_nonneg_left (hy.2 k) hv)
    _ = b k := by rw [← add_mul, huv, one_mul]

omit [∀ s, Nonempty (A s)] in
/-- **Compactness of the constrained occupation polytope**. -/
theorem isCompact_constrainedOccupancy {m : ℕ} (M : FiniteMDP S A) (μ : S → ℝ)
    (d : Fin m → (s : S) → A s → ℝ) (b : Fin m → ℝ) :
    IsCompact {x | IsConstrainedOccupancy M μ d b x} := by
  have hcl : IsClosed {x | ∀ k : Fin m, occPairing x (d k) ≤ b k} := by
    rw [show {x | ∀ k : Fin m, occPairing x (d k) ≤ b k} =
        ⋂ k : Fin m, {x | occPairing x (d k) ≤ b k} by ext x; simp]
    exact isClosed_iInter fun k ↦ isClosed_le (continuous_occPairing (d k)) continuous_const
  exact (M.isCompact_setOf_isOccupancy μ).inter_right hcl

/-- **Existence of an optimal stationary randomized policy** for any feasible finite discounted
CMDP (`Altman 1999`, Theorem 3.1). -/
@[main_result, folklore]
theorem exists_optimal_constrained_policy {m : ℕ} (M : FiniteMDP S A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) (d : Fin m → (s : S) → A s → ℝ) (b : Fin m → ℝ)
    (hne : ∃ x, IsConstrainedOccupancy M μ d b x) :
    ∃ (π : StationaryPolicy S A),
      IsConstrainedOccupancy M μ d b (M.occupancy π μ) ∧
      ∀ x, IsConstrainedOccupancy M μ d b x →
        M.occupancyCost (M.occupancy π μ) ≤ M.occupancyCost x := by
  have hcomp := isCompact_constrainedOccupancy M μ d b
  have hcont : Continuous fun x : (s : S) → A s → ℝ ↦ M.occupancyCost x :=
    continuous_occPairing M.cost
  obtain ⟨xStar, hxStar, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  obtain ⟨π, hπ_eq⟩ := (M.isOccupancy_iff_exists_policy hμ xStar).mp hxStar.1
  refine ⟨π, by rwa [hπ_eq], fun x hx ↦ by rw [hπ_eq]; exact hmin hx⟩

omit [∀ s, Nonempty (A s)] in
/-- **Altman's (1999) Strong Lagrangian Duality, Saddle-Point & Complementary Slackness Theorem**:
under Slater's condition `∃ x_S ∈ 𝒪(μ), ∀ k, ⟨x_S, d k⟩ < b k`, there exist a primal-optimal
stationary occupation measure `x*` and dual multipliers `λ* ≥ 0` such that:
1. `x*` minimizes `M.occupancyCost` over the constrained occupation polytope,
2. `(x*, λ*)` is a **global saddle point** of `cmdpLagrangian`:
   `L(x*, λ) ≤ L(x*, λ*) ≤ L(x, λ*)` for all `λ ≥ 0` and all `x ∈ 𝒪(μ)`,
3. **Exact complementary slackness**: `∀ k, λ* k * (⟨x*, d k⟩ - b k) = 0`,
4. **Zero duality gap**: `L(x*, λ*) = M.occupancyCost x*`. -/
@[main_result, folklore]
theorem altman_strong_duality {m : ℕ} (M : FiniteMDP S A) (μ : S → ℝ)
    (d : Fin m → (s : S) → A s → ℝ) (b : Fin m → ℝ)
    (hslater : ∃ xS, M.IsOccupancy μ xS ∧ ∀ k : Fin m, occPairing xS (d k) < b k) :
    ∃ (xStar : (s : S) → A s → ℝ) (lamStar : Fin m → ℝ),
      IsConstrainedOccupancy M μ d b xStar ∧
      (∀ k, 0 ≤ lamStar k) ∧
      (∀ x, IsConstrainedOccupancy M μ d b x → M.occupancyCost xStar ≤ M.occupancyCost x) ∧
      (∀ k, lamStar k * (occPairing xStar (d k) - b k) = 0) ∧
      (∀ x, M.IsOccupancy μ x →
        cmdpLagrangian M d b xStar lamStar ≤ cmdpLagrangian M d b x lamStar) ∧
      (∀ lam : Fin m → ℝ, (∀ k, 0 ≤ lam k) →
        cmdpLagrangian M d b xStar lam ≤ cmdpLagrangian M d b xStar lamStar) ∧
      cmdpLagrangian M d b xStar lamStar = M.occupancyCost xStar := by
  obtain ⟨xS, hxS_occ, hxS_lt⟩ := hslater
  have hfeas_ne : {x | IsConstrainedOccupancy M μ d b x}.Nonempty :=
    ⟨xS, hxS_occ, fun k ↦ (hxS_lt k).le⟩
  have hcont_c : Continuous fun x : (s : S) → A s → ℝ ↦ M.occupancyCost x :=
    continuous_occPairing M.cost
  obtain ⟨xStar, hxStar, hmin⟩ :=
    (isCompact_constrainedOccupancy M μ d b).exists_isMinOn hfeas_ne hcont_c.continuousOn
  set vStar : ℝ := M.occupancyCost xStar
  let U : Set (ℝ × (Fin m → ℝ)) :=
    {p | ∃ x, M.IsOccupancy μ x ∧ M.occupancyCost x < p.1 ∧
      ∀ k : Fin m, occPairing x (d k) - b k < p.2 k}
  have hU_conv : Convex ℝ U := by
    rintro p ⟨x, hx, hxp, hxd⟩ q ⟨y, hy, hyq, hyd⟩ u v hu hv huv
    refine ⟨u • x + v • y, M.convex_setOf_isOccupancy μ hx hy hu hv huv, ?_, fun k ↦ ?_⟩
    · change occPairing (u • x + v • y) M.cost < u * p.1 + v * q.1
      change occPairing x M.cost < p.1 at hxp
      change occPairing y M.cost < q.1 at hyq
      rw [occPairing_add_left, occPairing_smul_left, occPairing_smul_left]
      by_cases hu0 : u = 0
      · subst hu0; have hv1 : v = 1 := by linarith
        subst hv1; simp [hyq]
      · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
        linarith [mul_lt_mul_of_pos_left hxp hu_pos, mul_le_mul_of_nonneg_left hyq.le hv]
    · rw [occPairing_add_left, occPairing_smul_left, occPairing_smul_left]
      change u * occPairing x (d k) + v * occPairing y (d k) - b k < u * p.2 k + v * q.2 k
      have hbk : b k = u * b k + v * b k := by rw [← add_mul, huv, one_mul]
      by_cases hu0 : u = 0
      · subst hu0; have hv1 : v = 1 := by linarith
        subst hv1; simp only [zero_mul, zero_add, one_mul]; exact hyd k
      · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
        have h1 := mul_lt_mul_of_pos_left (hxd k) hu_pos
        have h2 := mul_le_mul_of_nonneg_left (hyd k).le hv
        linarith
  have hU_open : IsOpen U := by
    rw [show U = ⋃ x ∈ {x | M.IsOccupancy μ x},
        {p : ℝ × (Fin m → ℝ) | M.occupancyCost x < p.1} ∩
          ⋂ k : Fin m, {p : ℝ × (Fin m → ℝ) | occPairing x (d k) - b k < p.2 k} by
      ext p; simp only [U, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
      exact exists_congr fun x ↦ by tauto]
    refine isOpen_biUnion fun x _ ↦ (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_iInter_of_finite fun k ↦
        isOpen_lt continuous_const ((continuous_apply k).comp continuous_snd))
  have hU_ne : U.Nonempty :=
    ⟨(M.occupancyCost xS + 1, fun _ ↦ 1), xS, hxS_occ, by linarith, fun k ↦ by linarith [hxS_lt k]⟩
  have hnot : ((vStar, (0 : Fin m → ℝ)) : ℝ × (Fin m → ℝ)) ∉ U := by
    rintro ⟨x, hx_occ, hx_lt, hx_c⟩
    have hfeas : IsConstrainedOccupancy M μ d b x :=
      ⟨hx_occ, fun k ↦ by have := hx_c k; change _ < 0 at this; linarith⟩
    have := hmin hfeas; change vStar ≤ M.occupancyCost x at this; linarith
  obtain ⟨f, hsep⟩ := geometric_hahn_banach_point_open hU_conv hU_open hnot
  set w₀ : ℝ := f (1, 0)
  let w : Fin m → ℝ := fun k ↦ f (0, Pi.single k 1)
  have hf_apply : ∀ p : ℝ × (Fin m → ℝ), f p = w₀ * p.1 + ∑ k : Fin m, w k * p.2 k := fun p ↦ by
    have hp : p = p.1 • ((1 : ℝ), (0 : Fin m → ℝ)) +
        ∑ k : Fin m, p.2 k • ((0 : ℝ), Pi.single k (1 : ℝ)) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      · funext j; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hp]
    simp only [map_add, map_smul, map_sum, smul_eq_mul, w₀, w]
    congr 1
    · ring
    · exact sum_congr rfl fun k _ ↦ by ring
  have hw₀_nn : 0 ≤ w₀ := by
    by_contra hneg; push Not at hneg
    let rhs : ℝ := f (vStar, 0) - ∑ k : Fin m, w k * 1 - w₀ * (M.occupancyCost xS + 1)
    let t : ℝ := max 1 (rhs / w₀)
    have ht1 : 1 ≤ t := le_max_left 1 (rhs / w₀)
    have ht2 : rhs / w₀ ≤ t := le_max_right 1 (rhs / w₀)
    have hmem : (M.occupancyCost xS + 1 + t, (fun _ ↦ 1 : Fin m → ℝ)) ∈ U :=
      ⟨xS, hxS_occ, by linarith, fun k ↦ by linarith [hxS_lt k]⟩
    have hlt := hsep _ hmem
    rw [hf_apply (M.occupancyCost xS + 1 + t, (fun _ ↦ 1 : Fin m → ℝ))] at hlt
    have hmul : w₀ * t ≤ rhs := by
      have := mul_le_mul_of_nonpos_left ht2 hneg.le
      rwa [mul_div_cancel₀ _ hneg.ne] at this
    linarith
  have hw_nn : ∀ k : Fin m, 0 ≤ w k := fun k ↦ by
    by_contra hneg; push Not at hneg
    let base : ℝ := f (vStar, 0) - w₀ * (M.occupancyCost xS + 1) - ∑ j : Fin m, w j * 1
    let t : ℝ := max 1 (base / w k)
    have hmem : (M.occupancyCost xS + 1, fun j ↦ (1 : ℝ) + if j = k then t else 0) ∈ U :=
      ⟨xS, hxS_occ, by linarith, fun j ↦ by
        have ht0 : 0 ≤ if j = k then t else 0 := by
          split_ifs
          · linarith [le_max_left 1 (base / w k)]
          · exact le_rfl
        linarith [hxS_lt j]⟩
    have hlt := hsep _ hmem
    rw [hf_apply (M.occupancyCost xS + 1, fun j ↦ (1 : ℝ) + if j = k then t else 0)] at hlt
    have hsum : ∑ j : Fin m, w j * (1 + if j = k then t else 0) =
        (∑ j : Fin m, w j * 1) + w k * t := by
      simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
    have hlt' : f (vStar, 0) <
        w₀ * (M.occupancyCost xS + 1) + (∑ j : Fin m, w j * 1) + w k * t := by
      dsimp only at hlt; rw [hsum] at hlt; linarith
    have hmul : w k * t ≤ base := by
      have := mul_le_mul_of_nonpos_left (le_max_right 1 (base / w k)) hneg.le
      rwa [mul_div_cancel₀ _ hneg.ne] at this
    linarith
  have hineq : ∀ x, M.IsOccupancy μ x →
      w₀ * vStar ≤ w₀ * M.occupancyCost x + ∑ k : Fin m, w k * (occPairing x (d k) - b k) :=
    fun x hx ↦ by
      by_contra hbad; push Not at hbad
      set gap : ℝ := w₀ * vStar -
        (w₀ * M.occupancyCost x + ∑ k : Fin m, w k * (occPairing x (d k) - b k))
      have hgap_pos : 0 < gap := by linarith
      set W : ℝ := w₀ + ∑ k : Fin m, w k
      have hW_nn : 0 ≤ W := add_nonneg hw₀_nn (sum_nonneg fun k _ ↦ hw_nn k)
      set ε : ℝ := gap / (W + 1)
      have hε_pos : 0 < ε := div_pos hgap_pos (by linarith)
      have hmem : (M.occupancyCost x + ε, fun k ↦ occPairing x (d k) - b k + ε) ∈ U :=
        ⟨x, hx, by linarith, fun k ↦ by linarith⟩
      have hlt := hsep _ hmem
      rw [hf_apply, hf_apply] at hlt
      dsimp only at hlt
      simp only [Pi.zero_apply, mul_zero, sum_const_zero, add_zero, mul_add, sum_add_distrib,
        ← sum_mul] at hlt
      have hεW : ε * W < gap := by
        dsimp [ε]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < W + 1)]
        linarith
      have hW_exp : w₀ * ε + (∑ k : Fin m, w k) * ε = ε * W := by dsimp [W]; ring
      linarith
  have hw₀_pos : 0 < w₀ := by
    by_contra hle; push Not at hle
    have hw₀_z : w₀ = 0 := le_antisymm hle hw₀_nn
    have hS := hineq xS hxS_occ
    rw [hw₀_z, zero_mul, zero_mul, zero_add] at hS
    have hall_z : ∀ k : Fin m, w k = 0 := fun k ↦ by
      by_contra hne
      have hpos : 0 < w k := lt_of_le_of_ne (hw_nn k) (Ne.symm hne)
      have hsum_neg : ∑ j : Fin m, w j * (occPairing xS (d j) - b j) < 0 :=
        sum_lt_sum (fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hw_nn j) (by linarith [hxS_lt j]))
          ⟨k, mem_univ k, mul_neg_of_pos_of_neg hpos (by linarith [hxS_lt k])⟩ |>.trans_eq
          (by simp)
      linarith
    have hf_z : f = 0 := ContinuousLinearMap.ext fun p ↦ by
      rw [hf_apply, hw₀_z]; simp [hall_z]
    obtain ⟨p₀, hp₀⟩ := hU_ne
    have := hsep p₀ hp₀
    simp [hf_z] at this
  let lamStar : Fin m → ℝ := fun k ↦ w k / w₀
  have hlam_nn : ∀ k : Fin m, 0 ≤ lamStar k := fun k ↦ div_nonneg (hw_nn k) hw₀_pos.le
  have hlag_ge : ∀ x, M.IsOccupancy μ x → vStar ≤ cmdpLagrangian M d b x lamStar := fun x hx ↦ by
    have h := hineq x hx
    dsimp [cmdpLagrangian, lamStar]
    have hdiv := (mul_le_mul_iff_right₀ hw₀_pos).mp
      (show w₀ * vStar ≤ w₀ * (M.occupancyCost x +
          ∑ k : Fin m, w k / w₀ * (occPairing x (d k) - b k)) by
        rw [mul_add, mul_sum]
        convert h using 2
        exact sum_congr rfl fun k _ ↦ by field_simp [hw₀_pos.ne'])
    exact hdiv
  have hcomp_sum_le : ∑ k : Fin m, lamStar k * (occPairing xStar (d k) - b k) ≤ 0 :=
    sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam_nn k) (by linarith [hxStar.2 k])
  have hcomp_sum_ge : 0 ≤ ∑ k : Fin m, lamStar k * (occPairing xStar (d k) - b k) := by
    have := hlag_ge xStar hxStar.1
    dsimp [cmdpLagrangian] at this; linarith
  have hcomp_sum_0 : ∑ k : Fin m, lamStar k * (occPairing xStar (d k) - b k) = 0 :=
    le_antisymm hcomp_sum_le hcomp_sum_ge
  have hcs : ∀ k : Fin m, lamStar k * (occPairing xStar (d k) - b k) = 0 := fun k ↦ by
    have hnonpos : ∀ j : Fin m, lamStar j * (occPairing xStar (d j) - b j) ≤ 0 := fun j ↦
      mul_nonpos_of_nonneg_of_nonpos (hlam_nn j) (by linarith [hxStar.2 j])
    exact (sum_eq_zero_iff_of_nonpos fun j _ ↦ hnonpos j).mp hcomp_sum_0 k (mem_univ k)
  have hval_eq : cmdpLagrangian M d b xStar lamStar = vStar := by
    dsimp [cmdpLagrangian]; rw [hcomp_sum_0, add_zero]
  refine ⟨xStar, lamStar, hxStar, hlam_nn, fun x hx ↦ hmin hx, hcs,
    fun x hx ↦ by rw [hval_eq]; exact hlag_ge x hx,
    fun lam hlam ↦ ?_, hval_eq⟩
  rw [hval_eq]; dsimp [cmdpLagrangian]
  have hsum_np : ∑ k : Fin m, lam k * (occPairing xStar (d k) - b k) ≤ 0 :=
    sum_nonpos fun k _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hlam k) (by linarith [hxStar.2 k])
  linarith

/-- **Unconstrained penalized FiniteMDP reduction**: the optimal occupation measure `x*` and dual
multipliers `λ* ≥ 0` from `altman_strong_duality` yield an exact optimal stationary randomized
policy for the unconstrained FiniteMDP with penalized cost `c(s, a) + ∑_k λ*_k * d_k(s, a)`! -/
@[main_result, folklore]
theorem altman_optimal_for_penalized_mdp {m : ℕ} (M : FiniteMDP S A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) (d : Fin m → (s : S) → A s → ℝ) (b : Fin m → ℝ)
    {xStar : (s : S) → A s → ℝ} {lamStar : Fin m → ℝ}
    (hxStar : M.IsOccupancy μ xStar)
    (hsaddle : ∀ x, M.IsOccupancy μ x →
      cmdpLagrangian M d b xStar lamStar ≤ cmdpLagrangian M d b x lamStar) :
    let Mpen : FiniteMDP S A :=
      { M with cost := fun s a ↦ M.cost s a + ∑ k : Fin m, lamStar k * d k s a }
    ∃ π : StationaryPolicy S A,
      Mpen.occupancy π μ = xStar ∧
      ∀ σ : StationaryPolicy S A,
        Mpen.occupancyCost xStar ≤ Mpen.occupancyCost (Mpen.occupancy σ μ) := by
  intro Mpen
  have hcost_eq : ∀ x : (s : S) → A s → ℝ,
      Mpen.occupancyCost x = cmdpLagrangian M d b x lamStar + ∑ k : Fin m, lamStar k * b k :=
    fun x ↦ by
      simp only [FiniteMDP.occupancyCost, cmdpLagrangian, occPairing, Mpen,
        mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_sum]
      have hsw : ∑ s : S, ∑ a : A s, ∑ k : Fin m, x s a * (lamStar k * d k s a) =
          ∑ k : Fin m, ∑ s : S, ∑ a : A s, lamStar k * (x s a * d k s a) := by
        calc ∑ s : S, ∑ a : A s, ∑ k : Fin m, x s a * (lamStar k * d k s a)
            = ∑ s : S, ∑ k : Fin m, ∑ a : A s, x s a * (lamStar k * d k s a) :=
              sum_congr rfl fun s _ ↦ sum_comm
          _ = ∑ k : Fin m, ∑ s : S, ∑ a : A s, x s a * (lamStar k * d k s a) := sum_comm
          _ = _ := sum_congr rfl fun k _ ↦ sum_congr rfl fun s _ ↦
              sum_congr rfl fun a _ ↦ by ring
      rw [hsw]; ring
  obtain ⟨π, hπ⟩ := (Mpen.isOccupancy_iff_exists_policy hμ xStar).mp hxStar
  refine ⟨π, hπ, fun σ ↦ ?_⟩
  rw [hcost_eq xStar, hcost_eq (Mpen.occupancy σ μ)]
  have hσ_occ : M.IsOccupancy μ (Mpen.occupancy σ μ) := Mpen.occupancy_feasible σ hμ
  linarith [hsaddle (Mpen.occupancy σ μ) hσ_occ]

end OptimizationDynamics.DecisionProcess.Finite.Altman
