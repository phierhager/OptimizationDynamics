/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.MeanField.FiniteMirror
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Original two-state quartic mirror calculations

A controlled initial state can stay or enter an absorbing state. The original
coupling is population congestion at the initial state and cost thirteen at the
absorbing state. The exact first quartic prox, reconstructed action probability,
actual discounted-return improvement, original potential rate and equilibrium
value are independently computed from the original game data.
-/

noncomputable section
open Finset Set Filter Topology

namespace OptimizationDynamicsTest.MeanFieldMirror
open OptimizationDynamics OptimizationDynamics.FiniteMeanFieldGame
open scoped NNReal BigOperators

private def game : FiniteMeanFieldGame Bool (fun _ ↦ Bool) where
  base := {
    transition := fun s a ↦ if s then Pi.single true 1 else Pi.single a 1
    transition_mem := by
      intro s a
      cases s
      · exact single_mem_simplex a
      · exact single_mem_simplex true
    cost _ _ := 0
    discount := 1 / 2
    discount_lt_one := by norm_num }
  coupling m s := if s then 13 else m false

private def initial (s : Bool) : ℝ := if s then 0 else 1

private def profile (t : ℝ) (s a : Bool) : ℝ :=
  if s then t / 2 else if a then t else 2 - 2 * t

private lemma initial_mem : initial ∈ OptimizationDynamics.simplex Bool := by
  norm_num [initial, OptimizationDynamics.simplex, Bool.forall_bool]

private lemma profile_feasible (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    game.base.IsOccupancy initial (profile t) := by
  constructor
  · intro s a
    cases s
    · cases a <;> dsimp [profile] <;> linarith [ht.1, ht.2]
    · exact div_nonneg ht.1 (by norm_num)
  · intro s
    cases s <;> norm_num [game, initial, profile, Pi.single_apply] <;> ring

private lemma constraints {x : Bool → Bool → ℝ}
    (hx : game.base.IsOccupancy initial x) :
    x false false + 2 * x false true = 2 ∧
      x true false + x true true = x false true ∧ x false true ∈ Icc (0 : ℝ) 1 := by
  have hf := hx.2 false
  have ht := hx.2 true
  norm_num [game, initial, Pi.single_apply] at hf ht
  exact ⟨by linarith, by linarith, hx.1 false true, by linarith [hx.1 false false]⟩

private lemma profile_population (t : ℝ) : population (profile t) =
    fun s : Bool ↦ if s then t else 2 - t := by
  funext s
  cases s <;> simp [population, profile] <;> ring

private lemma objective_formula (m : Bool → ℝ) (x : Bool → Bool → ℝ) :
    game.objective m x =
      m false * (x false false + x false true) + 13 * (x true false + x true true) := by
  simp [objective, game, FiniteMDP.occupancyCost, population]
  ring

private def energy (m : Bool → ℝ) : ℝ := (1 / 2) * m false ^ 2 + 13 * m true

private lemma energy_derivative (m : Bool → ℝ) :
    HasFDerivAt energy (game.couplingFunctional m) m := by
  have h := (((hasFDerivAt_apply (𝕜 := ℝ) false m).pow 2).const_mul (1 / 2)).add
    ((hasFDerivAt_apply (𝕜 := ℝ) true m).const_mul 13)
  convert! h using 1
  ext h
  simp [couplingFunctional_apply, game]
  ring

private lemma energy_convex : ConvexOn ℝ univ energy := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  change (1 / 2) * (a * x false + b * y false) ^ 2 + 13 * (a * x true + b * y true) ≤
    a * ((1 / 2) * x false ^ 2 + 13 * x true) + b * ((1 / 2) * y false ^ 2 + 13 * y true)
  have hh := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x false - y false))
  obtain rfl := eq_sub_of_add_eq hab
  nlinarith only [hh]

private def coordinateSum : (Bool → Bool → ℝ) →L[ℝ] ℝ :=
  ∑ a : Bool, (ContinuousLinearMap.proj a : (Bool → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj false : (Bool → Bool → ℝ) →L[ℝ] (Bool → ℝ))

private lemma coordinateSum_apply (x : Bool → Bool → ℝ) :
    coordinateSum x = x false false + x false true := by simp [coordinateSum, add_comm]

private def fieldLinear : (Bool → Bool → ℝ) →L[ℝ]
    StrongDual ℝ (Bool → Bool → ℝ) := coordinateSum.smulRight coordinateSum

private lemma field_affine (x : Bool → Bool → ℝ) :
    game.objectiveFunctional (population x) = fieldLinear x + game.objectiveFunctional 0 := by
  ext h
  simp only [add_apply, objectiveFunctional_apply, fieldLinear,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, coordinateSum_apply,
    objective_formula, population, Pi.zero_apply]
  simp only [Fintype.sum_bool]
  ring

private lemma coordinateSum_bound (x : Bool → Bool → ℝ) : ‖coordinateSum x‖ ≤ 2 * ‖x‖ := by
  have hf := (norm_le_pi_norm (x false) false).trans (norm_le_pi_norm x false)
  have ht := (norm_le_pi_norm (x false) true).trans (norm_le_pi_norm x false)
  rw [coordinateSum_apply]
  exact (norm_add_le _ _).trans (by linarith)

private lemma coordinateSum_norm : ‖coordinateSum‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) coordinateSum_bound

private lemma fieldLinear_bound (x : Bool → Bool → ℝ) : ‖fieldLinear x‖ ≤ 4 * ‖x‖ := by
  rw [fieldLinear, ContinuousLinearMap.smulRight_apply, norm_smul]
  exact (mul_le_mul (coordinateSum_bound x) coordinateSum_norm
    (norm_nonneg _) (by positivity)).trans_eq
    (by ring)

private lemma fieldLinear_norm : ‖fieldLinear‖ ≤ 4 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fieldLinear_bound

private lemma field_lipschitz : LipschitzWith 4
    (fun x : Bool → Bool → ℝ ↦ game.objectiveFunctional (population x)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [field_affine x, field_affine y, dist_eq_norm, add_sub_add_right_eq_sub,
    ← map_sub, dist_eq_norm]
  exact (fieldLinear.le_opNorm (x - y)).trans
    (mul_le_mul_of_nonneg_right fieldLinear_norm (norm_nonneg _))

private lemma objective_convex : ConvexOn ℝ {x | game.base.IsOccupancy initial x}
    (game.potentialObjective energy) :=
  game.convexOn_potentialObjective energy_convex (fun _ _ ↦ mem_univ _)

private def eta : ℝ := 1165 / 6144

private lemma first_step : game.mirrorDescent initial eta (profile 1) 1 = profile (3 / 4) := by
  change (mirrorDescentOracle game initial).prox (profile 1)
    (eta • game.objectiveFunctional (population (profile 1))) = _
  apply mirrorDescentOracle_prox_eq_of_condition game initial (profile_feasible 1 (by norm_num))
    (profile_feasible (3 / 4) (by norm_num))
  intro u hu
  obtain ⟨hf, ht, _⟩ := constraints hu
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, occupancyMirrorGradient_apply,
    objectiveFunctional_apply]
  norm_num [eta, profile_population, objective_formula, profile, Pi.sub_apply]
  linarith

private lemma target_divergence :
    occupancyMirrorRegularizer.divergence (profile 0) (profile 1) = 243 / 32 := by
  norm_num [occupancyMirrorRegularizer, BregmanRegularizer.divergence,
    occupancyMirrorPotential, occupancyMirrorGradient_apply, profile, Pi.sub_apply]

private lemma energy_profile (t : ℝ) : game.potentialObjective energy (profile t) =
    2 + 11 * t + t ^ 2 / 2 := by
  simp [potentialObjective, game, FiniteMDP.occupancyCost, energy, profile_population]
  ring

example : game.potentialObjective energy (game.mirrorDescent initial eta (profile 1) 1) =
    337 / 32 := by
  rw [first_step, energy_profile]
  norm_num

example {n : ℕ} (hn : 0 < n) :
    game.potentialObjective energy (game.mirrorDescent initial eta (profile 1) n) - 2 ≤
      46656 / (1165 * (n : ℝ)) := by
  have h := mirrorDescent_objective_gap_le game initial (η := eta)
    (fun x _ ↦ energy_derivative (population x))
    objective_convex field_lipschitz.lipschitzOnWith (by norm_num [eta]) (by norm_num [eta])
    (profile_feasible 1 (by norm_num)) (profile_feasible 0 (by norm_num)) hn
  rw [target_divergence, energy_profile] at h
  norm_num only [zero_mul, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero] at h
  convert h using 1
  dsimp [eta]
  field_simp
  ring

private lemma coord_bound {x : Bool → Bool → ℝ} (hx : game.base.IsOccupancy initial x)
    (s a : Bool) : x s a ≤ 2 := by
  have h := hx.le_total_mass game.base s a
  norm_num [game, initial] at h
  exact h

private lemma domain_diameter_le : Metric.diam {x | game.base.IsOccupancy initial x} ≤ 2 := by
  apply Metric.diam_le_of_forall_dist_le (by norm_num)
  intro x hx y hy
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun s ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun a ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  change -2 ≤ x s a - y s a ∧ x s a - y s a ≤ 2
  constructor <;> linarith [hx.1 s a, hy.1 s a, coord_bound hx s a, coord_bound hy s a]

private lemma equilibrium_occupancy {x : Bool → Bool → ℝ} (hx : game.IsEquilibrium initial x) :
    x = profile 0 := by
  obtain ⟨hf, ht, hp⟩ := constraints hx.1
  have hraw := hx.2 (profile 0) (profile_feasible 0 (by norm_num))
  have hff : x false false = 2 - 2 * x false true := by linarith
  have h : (x false false + x false true) ^ 2 + 13 * (x true false + x true true) ≤
      2 * (x false false + x false true) := by
    simpa [objective_formula, profile, population, sq, add_comm, mul_comm] using hraw
  rw [hff, ht] at h
  have hz : x false true = 0 := by nlinarith [hp.1]
  have htf : x true false = 0 := by linarith [hx.1.1 true false, hx.1.1 true true]
  have htt : x true true = 0 := by linarith [hx.1.1 true false, hx.1.1 true true]
  funext s a
  cases s <;> cases a <;> simp [profile, hff, hz, htf, htt]

example : Tendsto (fun n ↦
    game.potentialObjective energy (game.mirrorDescent initial eta (profile 1) n))
    atTop (𝓝 2) := by
  obtain ⟨πstar, heq, hlim⟩ :=
    mirrorDescent_exists_equilibrium_objective_limit game initial initial_mem (η := eta)
    (fun x _ ↦ energy_derivative (population x)) objective_convex field_lipschitz.lipschitzOnWith
    (by norm_num [eta]) (by norm_num [eta]) (profile_feasible 1 (by norm_num))
  rw [equilibrium_occupancy heq, energy_profile] at hlim
  norm_num at hlim
  exact hlim

private def stay : StationaryPolicy Bool (fun _ ↦ Bool) :=
  fun _ ↦ ⟨Pi.single false 1, single_mem_simplex false⟩

private lemma stay_occupancy : game.base.occupancy stay initial = profile 0 := by
  apply (profile_feasible 0 (by norm_num)).eq_occupancy game.base initial_mem stay
  intro s a
  cases s <;> cases a <;> norm_num [profile, stay, Pi.single_apply]

private lemma first_history_gap :
    let π := mirrorDescentPolicy game initial eta (profile_feasible 1 (by norm_num)) 1
    let M := game.frozenMDP (population (game.base.occupancy π initial))
    M.historyReturn (fun _ _ ↦ π) initial - M.historyReturn (fun _ _ ↦ stay) initial =
      141 / 16 := by
  dsimp only
  let π := mirrorDescentPolicy game initial eta (profile_feasible 1 (by norm_num)) 1
  let m := population (game.base.occupancy π initial)
  rw [(game.frozenMDP m).historyReturn_stationary π initial_mem,
    (game.frozenMDP m).historyReturn_stationary stay initial_mem,
    ← game.objective_occupancy_eq_policyValue m π initial_mem,
    ← game.objective_occupancy_eq_policyValue m stay initial_mem]
  have hπ : game.base.occupancy π initial = profile (3 / 4) := by
    rw [mirrorDescentPolicy_occupancy game initial eta initial_mem, first_step]
  rw [stay_occupancy, hπ]
  dsimp only [m]
  rw [hπ, objective_formula, objective_formula, profile_population]
  norm_num [profile]

example :
    let π := mirrorDescentPolicy game initial eta (profile_feasible 1 (by norm_num)) 1
    let M := game.frozenMDP (population (game.base.occupancy π initial))
    M.historyReturn (fun _ _ ↦ stay) initial < M.historyReturn (fun _ _ ↦ π) initial := by
  have h := first_history_gap
  dsimp only at h ⊢
  linarith

example (n : ℕ) (hn : 0 < n) (σ : FullHistoryPolicy (fun _ : Bool ↦ Bool)) :
    let π := mirrorDescentPolicy game initial eta (profile_feasible 1 (by norm_num)) n
    let M := game.frozenMDP (population (game.base.occupancy π initial))
    M.historyReturn (fun _ _ ↦ π) initial ≤ M.historyReturn σ initial +
      (55976 / 1165) / Real.sqrt n := by
  dsimp only
  obtain ⟨πstar, heq, hreturn⟩ :=
    mirrorDescent_exists_equilibrium_history_rate game initial initial_mem (η := eta)
    (fun x _ ↦ energy_derivative (population x)) objective_convex field_lipschitz.lipschitzOnWith
    (by norm_num [eta]) (by norm_num [eta]) (profile_feasible 1 (by norm_num))
  have h := hreturn n hn σ
  rw [equilibrium_occupancy heq, target_divergence] at h
  apply h.trans
  apply _root_.add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hd : Metric.diam {x | game.base.IsOccupancy initial x} ^ 2 ≤ 4 := by
    nlinarith [domain_diameter_le, Metric.diam_nonneg (s := {x | game.base.IsOccupancy initial x})]
  norm_num [eta]
  nlinarith

example : (mirrorDescentPolicy game initial eta (profile_feasible 1 (by norm_num)) 1 false).1 true =
    3 / 5 := by
  have h := game.base.policyOfOccupancy_mul_row
    (mirrorDescent_feasible game initial eta (profile_feasible 1 (by norm_num)) 1) false true
  change (∑ a : Bool, game.mirrorDescent initial eta (profile 1) 1 false a) *
    (mirrorDescentPolicy game initial eta (profile_feasible 1 (by norm_num)) 1 false).1 true =
      game.mirrorDescent initial eta (profile 1) 1 false true at h
  rw [first_step] at h
  norm_num [profile] at h
  linarith

-- Positive iteration and step hypotheses cannot be dropped from the error theorem.
example : game.potentialObjective energy (game.mirrorDescent initial eta (profile 1) 0) - 2 =
    23 / 2 := by
  change game.potentialObjective energy (profile 1) - 2 = _
  rw [energy_profile]
  norm_num

private lemma zero_step (n : ℕ) : game.mirrorDescent initial 0 (profile 1) n = profile 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (mirrorDescentOracle game initial).prox
      (game.mirrorDescent initial 0 (profile 1) n) (0 • _) = _
    rw [ih, zero_smul]
    apply mirrorDescentOracle_prox_eq_of_condition game initial
      (profile_feasible 1 (by norm_num)) (profile_feasible 1 (by norm_num))
    intro u _
    simp

example (n : ℕ) : game.potentialObjective energy (game.mirrorDescent initial 0 (profile 1) n) - 2 =
    23 / 2 := by
  rw [zero_step, energy_profile]
  norm_num

end OptimizationDynamicsTest.MeanFieldMirror
