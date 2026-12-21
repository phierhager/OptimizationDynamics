/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Differential.IsaacsAndHJI
import OptimizationDynamics.Game.Differential.VerificationCoupledHJPMP

/-! # Verification tests for differential game values, Isaacs condition, HJI viscosity equations,
verification theorems, coupled HJ systems, and maximum principles (`19.07`–`19.12`) -/

open Set MeasureTheory OptimizationDynamics.OptimalControl OptimizationDynamics.DifferentialGame
open scoped InnerProductSpace

namespace OptimizationDynamicsTest.DiffGameIsaacsHJIPMPChecked

/-- Concrete linear zero-sum differential game on `ℝ` over `[0, 1]` with `f(t, x, (u, w)) = u - w`,
`L = 0`, `Φ(x) = x`, and control constraints `U_set = W_set = [0, 1]`. -/
private noncomputable def linearZeroSumGame : ZeroSumDiffGame ℝ ℝ ℝ where
  data :=
    { T := 1
      hT := zero_le_one
      f := fun _ _ p ↦ p.1 - p.2
      L := fun _ _ _ ↦ 0
      Φ := id
      admissible := fun _ ↦ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
      k := fun _ ↦ 0
      hcar := fun {a b u} _ hab _ hu ↦
        ⟨hab, integrableOn_zero, Filter.Eventually.of_forall fun _ ↦ le_rfl,
          fun _ ↦ (hu.1.fst.sub hu.1.snd).aestronglyMeasurable,
          Integrable.mono' (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ)))
            (hu.1.fst.sub hu.1.snd).aestronglyMeasurable (by
              filter_upwards [hu.2] with t ht
              rw [Real.norm_eq_abs]
              exact abs_le.mpr ⟨by linarith [ht.1.1, ht.2.2], by linarith [ht.1.2, ht.2.1]⟩),
          Filter.Eventually.of_forall fun _ _ _ ↦ by simp⟩
      hL_int := fun _ _ _ _ _ ↦ intervalIntegrable_const }
  uSet := Icc 0 1
  wSet := Icc 0 1
  hadm := fun _ ↦ rfl

/-- Witness (`19.08`): separable linear differential game satisfies exact Isaacs condition
with explicit additive splitting `H⁻ = H⁺ = inf_u (q u) + sup_w (-q w)`. -/
example (t x q : ℝ) :
    SatisfiesIsaacsCondition (fun (_ : ℝ) (_ : ℝ) (p : ℝ × ℝ) ↦ p.1 + (-p.2))
      (fun _ _ _ ↦ 0) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) t x q := by
  have h1 : BddBelow ((fun u : ℝ ↦ ⟪q, u⟫_ℝ + 0) '' Icc (0 : ℝ) 1) :=
    ⟨-|q|, by rintro _ ⟨u, hu, rfl⟩; simp only [RCLike.inner_apply, conj_trivial, add_zero]
              nlinarith [abs_le.mp (le_refl |q|), hu.1, hu.2]⟩
  have h2 : BddAbove ((fun w : ℝ ↦ ⟪q, -w⟫_ℝ + 0) '' Icc (0 : ℝ) 1) :=
    ⟨|q|, by rintro _ ⟨w, hw, rfl⟩; simp only [RCLike.inner_apply, conj_trivial, add_zero]
             nlinarith [abs_le.mp (le_refl |q|), hw.1, hw.2]⟩
  have h := (isaacs_condition_separable_and_affine (H := ℝ) (U := ℝ) (W := ℝ)
    (fun _ _ u ↦ u) (fun _ _ w ↦ -w) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
    (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) t x q ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ h1 h2).1
  simpa only [add_zero] using h

/-- Witness (`19.09`, `19.10`): explicit smooth solution `W(t, x) = x` of `W_t + H_isaacs(W_x) = 0`
on `linearZeroSumGame` (`u* = 0`, `w* = 0`, value `x₀`) verifies the global open-loop saddle point
`(0, 0)`. -/
example (x₀ : ℝ) :
    let u_star : ℝ → ℝ := fun _ ↦ 0
    let w_star : ℝ → ℝ := fun _ ↦ 0
    let hu_star : IsOpenLoopAdmissible (fun _ ↦ linearZeroSumGame.uSet) 0
        linearZeroSumGame.data.T u_star :=
      isOpenLoopAdmissible_const (v := (0 : ℝ)) (C := Icc (0 : ℝ) 1) 0 1 (by norm_num)
    let hw_star : IsOpenLoopAdmissible (fun _ ↦ linearZeroSumGame.wSet) 0
        linearZeroSumGame.data.T w_star :=
      isOpenLoopAdmissible_const (v := (0 : ℝ)) (C := Icc (0 : ℝ) 1) 0 1 (by norm_num)
    linearZeroSumGame.payoff le_rfl linearZeroSumGame.data.hT x₀ hu_star hw_star = x₀ ∧
    linearZeroSumGame.IsOpenLoopSaddle le_rfl linearZeroSumGame.data.hT x₀ hu_star hw_star := by
  intro u_star w_star hu_star hw_star
  let W_fn : ℝ → ℝ → ℝ := fun _ x ↦ x
  have hW_c1 : ContDiff ℝ 1 (Function.uncurry W_fn) := by
    change ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.2)
    fun_prop
  have hW_deriv : ∀ t ∈ Icc 0 (linearZeroSumGame.data.T), ∀ x : ℝ,
      HasJointDeriv W_fn (fun _ _ ↦ 0) (fun _ _ ↦ 1) t x := by
    intro t _ x
    change HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) _ (t, x)
    refine (ContinuousLinearMap.snd ℝ ℝ ℝ |>.hasFDerivAt).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨s, v⟩ ↦ ?_
    simp [innerSL_apply_apply]
  have hW_term : ∀ x : ℝ, W_fn linearZeroSumGame.data.T x = linearZeroSumGame.data.Φ x :=
    fun _ ↦ rfl
  have hup : ∀ (w : ℝ → ℝ) (hw : IsOpenLoopAdmissible (fun _ ↦ linearZeroSumGame.wSet) 0 1 w),
      ∀ᵐ s ∂volume.restrict (Icc 0 (linearZeroSumGame.data.T)),
        (0 : ℝ) + isaacsPreHamiltonian linearZeroSumGame.data.f linearZeroSumGame.data.L s
          (linearZeroSumGame.data.stateFrom le_rfl linearZeroSumGame.data.hT le_rfl x₀
            ⟨hu_star.1.prodMk hw.1, by
              filter_upwards [hu_star.2, hw.2] with r hru hrw
              exact ⟨hru, hrw⟩⟩ s) 1 (u_star s) (w s) ≤ 0 := by
    intro w hw
    filter_upwards [hw.2] with s hs
    simp only [isaacsPreHamiltonian, linearZeroSumGame, u_star, RCLike.inner_apply, conj_trivial]
    linarith [hs.1]
  have hlo : ∀ (u : ℝ → ℝ) (hu : IsOpenLoopAdmissible (fun _ ↦ linearZeroSumGame.uSet) 0 1 u),
      ∀ᵐ s ∂volume.restrict (Icc 0 (linearZeroSumGame.data.T)),
        0 ≤ (0 : ℝ) + isaacsPreHamiltonian linearZeroSumGame.data.f linearZeroSumGame.data.L s
          (linearZeroSumGame.data.stateFrom le_rfl linearZeroSumGame.data.hT le_rfl x₀
            ⟨hu.1.prodMk hw_star.1, by
              filter_upwards [hu.2, hw_star.2] with r hru hrw
              exact ⟨hru, hrw⟩⟩ s) 1 (u s) (w_star s) := by
    intro u hu
    filter_upwards [hu.2] with s hs
    simp only [isaacsPreHamiltonian, linearZeroSumGame, w_star, RCLike.inner_apply, conj_trivial]
    linarith [hs.1]
  have hv := differential_game_hji_verification_saddle linearZeroSumGame
    W_fn (fun _ _ ↦ 0) (fun _ _ ↦ 1) hW_c1 hW_deriv hW_term
    le_rfl linearZeroSumGame.data.hT x₀ hu_star hw_star hup hlo
  exact ⟨hv.2.2.1, hv.2.2.2⟩

/-- Witness (`19.11`): 2-player zero-sum coupled HJ reduction to scalar Isaacs HJI holds on `ℝ`. -/
example (x : ℝ) :
    SatisfiesIsaacsCondition (fun (_ : ℝ) (_ : ℝ) (p : ℝ × ℝ) ↦ p.1 - p.2)
      (fun _ _ _ ↦ 0) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) 1 x 1 := by
  have hbb : ∀ w ∈ Icc (0 : ℝ) 1,
      BddBelow ((fun u : ℝ ↦ isaacsPreHamiltonian
        (fun _ _ p ↦ p.1 - p.2) (fun _ _ _ ↦ 0) 1 x 1 u w) '' Icc 0 1) := by
    intro w _
    refine ⟨-w, by rintro _ ⟨u, hu, rfl⟩; simp [isaacsPreHamiltonian]; linarith [hu.1]⟩
  have hba : ∀ u ∈ Icc (0 : ℝ) 1,
      BddAbove ((fun w : ℝ ↦ isaacsPreHamiltonian
        (fun _ _ p ↦ p.1 - p.2) (fun _ _ _ ↦ 0) 1 x 1 u w) '' Icc 0 1) := by
    intro u _
    refine ⟨u, by rintro _ ⟨w, hw, rfl⟩; simp [isaacsPreHamiltonian]; linarith [hw.1]⟩
  exact ((coupled_hj_two_player_zerosum_reduces_to_hji
    (fun _ _ p ↦ p.1 - p.2) (fun _ _ _ ↦ 0) (fun y ↦ y) (Icc 0 1) (Icc 0 1)
    (fun _ y ↦ y) (fun _ _ ↦ 0) (fun _ _ ↦ 1)
    1 x 0 0 (by norm_num) (by norm_num) hbb hba).mp
    ⟨⟨by simp [isaacsPreHamiltonian],
      fun u hu ↦ by simp [isaacsPreHamiltonian]; linarith [hu.1]⟩,
     ⟨by simp, fun w hw ↦ by simp; linarith [hw.1]⟩,
     ⟨rfl, rfl⟩⟩).1

/-- Concrete 2-player coupled linear differential game on `ℝ` over `[0, 1]` with shared dynamics
`f(t, x, u) = u 0 + u 1` and per-player constraints `uSet i = [0, 1]`. -/
private noncomputable def coupledLinearGame : CoupledDiffGame (Fin 2) ℝ (fun _ ↦ ℝ) where
  f _ _ u := u 0 + u 1
  a := 0
  b := 1
  k := fun _ ↦ 0
  g := fun _ ↦ 2
  uSet _ := Icc 0 1
  hab := zero_le_one
  hkInt := integrableOn_zero
  hkNonneg := Filter.Eventually.of_forall fun _ ↦ le_rfl
  hgInt := integrableOn_const (hs := measure_Icc_lt_top.ne)
  hfMeas _ {_} hu := (((measurable_pi_apply 0).comp hu.1).add
    ((measurable_pi_apply 1).comp hu.1)).aestronglyMeasurable
  hfBound := Filter.Eventually.of_forall fun _ u hu ↦ by
    rw [Real.norm_eq_abs]
    have h0 := hu 0 trivial; have h1 := hu 1 trivial
    exact abs_le.mpr ⟨by linarith [h0.1, h1.1], by linarith [h0.2, h1.2]⟩
  hfLip := Filter.Eventually.of_forall fun _ _ _ _ _ ↦ by simp

/-- Witness (`19.12`): `differential_game_pmp_sufficient_nash` certifies `u* = (0, 0)` as an exact
global open-loop Nash equilibrium of `coupledLinearGame` with costs `L i = 0`, `Φ i x = x`, and
adjoint costates `p i = -1`. -/
example (x₀ : ℝ) :
    let u_star : ℝ → (Fin 2 → ℝ) := fun _ _ ↦ 0
    have hstar : IsOpenLoopAdmissible (fun _ ↦ Set.univ.pi coupledLinearGame.uSet)
        coupledLinearGame.a coupledLinearGame.b u_star :=
      ⟨measurable_const, Filter.Eventually.of_forall fun _ _ _ ↦ by norm_num [coupledLinearGame]⟩
    ∀ i {w : ℝ → ℝ} (hw : IsOpenLoopAdmissible (fun _ ↦ coupledLinearGame.uSet i)
        coupledLinearGame.a coupledLinearGame.b w),
      bolzaCost (fun _ _ _ ↦ 0) id coupledLinearGame.a coupledLinearGame.b
        ((coupledLinearGame.inducedSystem u_star hstar i).state x₀
          (coupledLinearGame.coordAdm hstar i)) u_star ≤
      bolzaCost (fun _ _ _ ↦ 0) id coupledLinearGame.a coupledLinearGame.b
        ((coupledLinearGame.inducedSystem u_star hstar i).state x₀ hw)
        (fun t ↦ Function.update (u_star t) i (w t)) := by
  intro u_star hstar i w hw
  refine differential_game_pmp_sufficient_nash coupledLinearGame x₀
    (fun _ _ _ _ ↦ 0) (fun _ ↦ id) Set.univ (fun _ ↦ convex_Icc 0 1) u_star hstar
    (fun _ _ _ ↦ trivial) (fun _ ↦ 1) (fun _ ↦ convexOn_id convex_univ)
    (fun _ ↦ (hasFDerivAt_id _).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp))
    (fun _ _ ↦ 0) (fun _ ↦ aestronglyMeasurable_const) (fun _ ↦ by simp)
    (fun _ _ ↦ 0) (fun _ ↦ integrableOn_zero) (fun _ _ ↦ -1)
    (fun _ ↦ ⟨continuousOn_const, fun _ _ ↦ by simp⟩) (fun _ ↦ integrableOn_zero) ?_ ?_ ?_
    i hw (fun _ _ ↦ trivial) integrableOn_zero
  · intro j; filter_upwards with t
    refine ⟨convex_univ.prod (convex_Icc 0 1), fun p _ q _ a b _ _ _ ↦ ?_⟩
    fin_cases j <;> simp [coupledLinearGame, u_star]
  · intro j; filter_upwards with t
    refine ⟨-(ContinuousLinearMap.snd ℝ ℝ ℝ), ?_, ContinuousLinearMap.ext fun v ↦ by simp⟩
    have hfun : (fun q : ℝ × ℝ ↦
        ⟪(-1 : ℝ), coupledLinearGame.f t q.1 (Function.update (u_star t) j q.2)⟫_ℝ - 0) =
        fun q ↦ -q.2 := by
      ext q; fin_cases j <;> simp [coupledLinearGame, u_star]
    rw [hfun]
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.neg
  · intro j; filter_upwards with t v hv
    fin_cases j <;> simp [coupledLinearGame, u_star] <;> linarith [hv.1]

end OptimizationDynamicsTest.DiffGameIsaacsHJIPMPChecked

open OptimizationDynamics.DifferentialGame in
#print axioms differential_game_lower_le_upper_value
open OptimizationDynamics.DifferentialGame in
#print axioms differential_game_saddle_point_value_eq
open OptimizationDynamics.DifferentialGame in
#print axioms isaacs_hamiltonian_weak_duality_and_saddle
open OptimizationDynamics.DifferentialGame in
#print axioms isaacs_condition_separable_and_affine
open OptimizationDynamics.DifferentialGame in
#print axioms hji_classical_solution_is_viscosity_solution
open OptimizationDynamics.DifferentialGame in
#print axioms hji_viscosity_dpp_solution
open OptimizationDynamics.DifferentialGame in
#print axioms differential_game_hji_verification_saddle
open OptimizationDynamics.DifferentialGame in
#print axioms differential_game_hji_comparison_uniqueness
open OptimizationDynamics.DifferentialGame in
#print axioms coupled_hj_verification_feedback_nash
open OptimizationDynamics.DifferentialGame in
#print axioms coupled_hj_two_player_zerosum_reduces_to_hji
open OptimizationDynamics.DifferentialGame in
#print axioms differential_game_open_loop_pmp_necessary
open OptimizationDynamics.DifferentialGame in
#print axioms differential_game_pmp_sufficient_nash
