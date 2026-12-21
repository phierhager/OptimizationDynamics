/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.GeneralizedNash

/-!
# Regression tests for generalized Nash and variational equilibria (`10.06`–`10.08`)
-/

open Set OptimizationDynamics OptimizationDynamics.Game

namespace OptimizationDynamicsTest.GeneralizedNash

/-- Symmetric two-player shared-constraint game on `[0, 1]^2` with coupling `x₀ + x₁ ≤ 1`. -/
noncomputable def sharedUnitSimplexGame : SharedConstraintGame Bool (fun _ ↦ ℝ) where
  base := {
    strategies _ := Icc 0 1
    loss i x := (x i - 1) * (x i - 1) }
  coupling := {x | x false + x true ≤ 1}

lemma sharedUnitSimplex_feasible_convex : Convex ℝ sharedUnitSimplexGame.feasibleProfiles := by
  refine Convex.inter (convex_pi fun _ _ ↦ convex_Icc 0 1) ?_
  intro x hx y hy a b _ _ hab
  change (a * x false + b * y false) + (a * x true + b * y true) ≤ 1
  have hx' : x false + x true ≤ 1 := hx
  have hy' : y false + y true ≤ 1 := hy
  nlinarith

lemma sharedUnitSimplex_feasible_isCompact : IsCompact sharedUnitSimplexGame.feasibleProfiles := by
  have hclosed : IsClosed sharedUnitSimplexGame.coupling :=
    isClosed_le ((continuous_apply false).add (continuous_apply true)) continuous_const
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right hclosed

private lemma sharedUnitSimplex_individualGradient (x : Bool → ℝ) (i : Bool) :
    sharedUnitSimplexGame.base.individualGradient i x =
      (2 * (x i - 1)) • ContinuousLinearMap.id ℝ ℝ := by
  dsimp only [Game.individualGradient]
  have hfn : (fun z : ℝ ↦ sharedUnitSimplexGame.base.loss i (Game.deviate x i z)) =
      fun z ↦ (z - 1) * (z - 1) := by
    funext z
    dsimp only [sharedUnitSimplexGame]
    rw [Game.deviate_same]
  rw [hfn]
  have hd : HasDerivAt (fun z : ℝ ↦ z - 1) 1 (x i) := (hasDerivAt_id (x i)).sub_const 1
  have hm := (hd.mul hd).hasFDerivAt
  have heq : ContinuousLinearMap.toSpanSingleton ℝ
      (1 * (x i - 1) + (x i - 1) * 1) =
      (2 * (x i - 1)) • ContinuousLinearMap.id ℝ ℝ := by
    ext; simp; ring
  exact hm.fderiv.trans heq

lemma sharedUnitSimplex_operator_eq (x : Bool → ℝ) :
    sharedUnitSimplexGame.base.operator x =
      ∑ i : Bool, (2 * (x i - 1)) • ContinuousLinearMap.proj (R := ℝ) i := by
  ext v
  rw [Game.operator_apply]
  simp only [sharedUnitSimplex_individualGradient, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply]

example : ∃ x, sharedUnitSimplexGame.IsVariationalEquilibrium x ∧
    sharedUnitSimplexGame.IsGNE x := by
  have hne : sharedUnitSimplexGame.feasibleProfiles.Nonempty := by
    refine ⟨fun _ ↦ 0, ?_, by norm_num [sharedUnitSimplexGame]⟩
    exact sharedUnitSimplexGame.base.mem_profiles.mpr fun _ ↦ by
      dsimp [sharedUnitSimplexGame]; norm_num
  have hop_eq : sharedUnitSimplexGame.base.operator =
      fun x ↦ ∑ i : Bool, (2 * (x i - 1)) • ContinuousLinearMap.proj (R := ℝ) i :=
    funext sharedUnitSimplex_operator_eq
  have hop : ContinuousOn sharedUnitSimplexGame.base.operator
      sharedUnitSimplexGame.feasibleProfiles := by
    rw [hop_eq]
    refine Continuous.continuousOn ?_
    refine continuous_finsetSum _ fun i _ ↦ ?_
    exact (continuous_const.mul ((continuous_apply i).sub continuous_const)).smul continuous_const
  obtain ⟨x, hx⟩ := sharedUnitSimplexGame.exists_isVariationalEquilibrium_of_continuousOn
    sharedUnitSimplex_feasible_convex sharedUnitSimplex_feasible_isCompact hne hop
  have hloss : ∀ i, ConvexOn ℝ (sharedUnitSimplexGame.base.strategies i)
      (fun z ↦ sharedUnitSimplexGame.base.loss i (Game.deviate x i z)) := by
    intro i
    have hfn : (fun z : ℝ ↦ sharedUnitSimplexGame.base.loss i (Game.deviate x i z)) =
        fun z ↦ (z - 1) * (z - 1) := by
      funext z; dsimp [sharedUnitSimplexGame]; rw [Game.deviate_same]
    rw [hfn]
    refine ⟨convex_Icc 0 1, fun a _ b _ c d hc hd hcd ↦ ?_⟩
    simp only [smul_eq_mul]
    have hd' : d = 1 - c := by linarith
    subst hd'
    have hsq : 0 ≤ c * (1 - c) * (a - b) ^ 2 := mul_nonneg (mul_nonneg hc hd) (sq_nonneg _)
    nlinarith
  have hdiff : ∀ i, DifferentiableAt ℝ
      (fun z ↦ sharedUnitSimplexGame.base.loss i (Game.deviate x i z)) (x i) := by
    intro i
    have hfn : (fun z : ℝ ↦ sharedUnitSimplexGame.base.loss i (Game.deviate x i z)) =
        fun z ↦ (z - 1) * (z - 1) := by
      funext z; dsimp [sharedUnitSimplexGame]; rw [Game.deviate_same]
    rw [hfn]
    fun_prop
  exact ⟨x, hx, sharedUnitSimplexGame.isVariationalEquilibrium_isGNE hx hloss hdiff⟩

/-- Slater's condition yields a common Rosen KKT shadow price across players at any VE. -/
example {x : Bool → ℝ} (hve : sharedUnitSimplexGame.IsVariationalEquilibrium x) :
    ∃ μ : Unit → ℝ, (∀ k, 0 ≤ μ k) ∧
      (∀ k, μ k * (x false + x true - 1) = 0) ∧
      ∀ i, ∀ z ∈ sharedUnitSimplexGame.base.strategies i,
        0 ≤ sharedUnitSimplexGame.base.individualGradient i x (z - x i) +
          ∑ k : Unit, μ k *
            fderiv ℝ (fun y : Bool → ℝ ↦ y false + y true - 1) x (Game.deviate x i z - x) := by
  let g : Unit → (Bool → ℝ) → ℝ := fun _ y ↦ y false + y true - 1
  have hconv_base : Convex ℝ sharedUnitSimplexGame.base.profiles :=
    convex_pi fun _ _ ↦ convex_Icc 0 1
  have hg_conv : ∀ k : Unit, ConvexOn ℝ sharedUnitSimplexGame.base.profiles (g k) := by
    intro _
    refine ⟨hconv_base, fun y _ z _ a b _ _ hab ↦ ?_⟩
    change (a • y + b • z) false + (a • y + b • z) true - 1 ≤
      a * (y false + y true - 1) + b * (z false + z true - 1)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hab]
  have hg_diff : ∀ (k : Unit) y, DifferentiableAt ℝ (g k) y := fun _ _ ↦ by dsimp [g]; fun_prop
  have hslater : ∃ z ∈ sharedUnitSimplexGame.base.profiles, ∀ k : Unit, g k z < 0 := by
    refine ⟨fun _ ↦ 0, ?_, fun _ ↦ by dsimp [g]; norm_num⟩
    exact sharedUnitSimplexGame.base.mem_profiles.mpr fun _ ↦ by
      dsimp [sharedUnitSimplexGame]; norm_num
  have hcoupling : sharedUnitSimplexGame.coupling = {y | ∀ k : Unit, g k y ≤ 0} := by
    ext y; simp [sharedUnitSimplexGame, g]
  obtain ⟨μ, hμ0, _, hcomp, hstat⟩ := sharedUnitSimplexGame.rosen_common_kkt_multiplier_of_slater
    g hcoupling hconv_base hg_conv hg_diff hslater hve
  exact ⟨μ, hμ0, hcomp, hstat⟩

/-- Exact separation between GNE and variational equilibria (`10.06`–`10.08`): `(1, 0)` is a
GNE but not a variational equilibrium. -/
example :
    let G : Game Bool (fun _ ↦ ℝ) := {
      strategies _ := Icc 0 1
      loss i x := (x i - 1) * (x i - 1) }
    let S : SharedConstraintGame Bool (fun _ ↦ ℝ) := {
      base := G
      coupling := {x | x false + x true ≤ 1} }
    let xGNE : Bool → ℝ := fun b ↦ if b then 0 else 1
    S.IsGNE xGNE ∧ ¬ S.IsVariationalEquilibrium xGNE ∧
      ¬ S.IsNonsmoothVariationalEquilibrium xGNE :=
  SharedConstraintGame.exists_gne_not_variationalEquilibrium

end OptimizationDynamicsTest.GeneralizedNash
