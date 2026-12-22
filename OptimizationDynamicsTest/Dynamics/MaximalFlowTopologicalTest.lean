/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.TopologicalDynamics
import OptimizationDynamics.Foundations.Analysis.ODE.MaximalLocal

/-!
# Maximal local flows, Carathéodory extensions, and topological recurrence tests (`3.01`–`3.05`)

Exercises:
1. Finite-time blowup ODE `x' = x^2`, `x(0) = 1`: verifies `LocalODEField`, open-domain
   maximal existence, and exact finite escape time `maximalMaxTime univ (fun _ x ↦ x^2) 0 1 = 1`.
2. Open-domain local Carathéodory existence & maximal continuation for a discontinuous-in-time
   equation on `Ioo (-1 : ℝ) 1`.
3. Discrete `ω`-limit invariance, Birkhoff minimal closed invariant recurrence, and Conley chain
   recurrence on finite and compact metric spaces (`Bool` involutions and unit-interval
   reflection `x ↦ 1 - x`).
4. `#print axioms` checks for all `3.01`–`3.05` `@[main_result]` declarations.
-/

noncomputable section

open Filter MeasureTheory Metric Set Topology

namespace OptimizationDynamicsTest.MaximalFlowTopological

/-! ## Finite-time blowup `x' = x^2` with `x(0) = 1` (`3.02`–`3.04`) -/

private lemma localODEField_sq : ODE.LocalODEField (univ : Set (ℝ × ℝ)) (fun _ x ↦ x ^ 2) where
  isOpen := isOpen_univ
  exists_local_lipschitz _ x _ := by
    refine ⟨1, zero_lt_one, 1, zero_lt_one, (2 * (|x| + 1)).toNNReal, fun _ _ ↦ mem_univ _,
      fun _ _ ↦ ?_, fun _ _ ↦ continuousOn_const⟩
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    have hbd₁ : |y₁| ≤ |x| + 1 := by
      have := abs_sub_abs_le_abs_sub y₁ x
      rw [← Real.dist_eq] at this
      linarith [mem_closedBall.mp hy₁]
    have hbd₂ : |y₂| ≤ |x| + 1 := by
      have := abs_sub_abs_le_abs_sub y₂ x
      rw [← Real.dist_eq] at this
      linarith [mem_closedBall.mp hy₂]
    rw [sq_sub_sq, abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le y₁ y₂).trans (by linarith)) (abs_nonneg _)

example : ODE.maximalMinTime (univ : Set (ℝ × ℝ)) (fun _ x ↦ x ^ 2) 0 1 < (0 : EReal) ∧
    (0 : EReal) < ODE.maximalMaxTime (univ : Set (ℝ × ℝ)) (fun _ x ↦ x ^ 2) 0 1 := by
  have hex := ODE.maximal_local_ode_existence localODEField_sq (t₀ := 0) (x₀ := 1) (mem_univ _)
  exact ⟨hex.1, hex.2.1⟩

example : ODE.maximalMaxTime (univ : Set (ℝ × ℝ)) (fun _ x ↦ x ^ 2) 0 1 = (1 : EReal) := by
  let γ : ℝ → ℝ := fun t ↦ (1 - t)⁻¹
  have hex := ODE.maximal_local_ode_existence localODEField_sq (t₀ := 0) (x₀ := 1) (mem_univ _)
  have hsol : ∀ b : ℝ, 0 < b → b < 1 →
      ODE.IsLocalODESol (univ : Set (ℝ × ℝ)) (fun _ x ↦ x ^ 2) 0 1 (-1) b γ := by
    intro b _ hb
    refine ⟨by norm_num, by linarith, by simp [γ], fun t ht ↦ ⟨mem_univ _, ?_⟩⟩
    have hne : 1 - t ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    convert hd1.inv hne using 1
    simp [γ]
  have h_ge_one : (1 : EReal) ≤ ODE.maximalMaxTime (univ : Set (ℝ × ℝ)) (fun _ x ↦ x ^ 2) 0 1 := by
    by_contra hlt
    push Not at hlt
    have hbot : ODE.maximalMaxTime (univ : Set (ℝ × ℝ)) (fun _ x ↦ x ^ 2) 0 1 ≠ ⊥ := by
      intro hbeq
      have h0 := hex.2.1
      rw [hbeq] at h0
      exact not_lt.mpr bot_le h0
    have htop : ODE.maximalMaxTime (univ : Set (ℝ × ℝ)) (fun _ x ↦ x ^ 2) 0 1 ≠ ⊤ := hlt.ne_top
    obtain ⟨r, hr⟩ : ∃ r : ℝ,
        (r : EReal) = ODE.maximalMaxTime (univ : Set (ℝ × ℝ)) (fun _ x ↦ x ^ 2) 0 1 :=
      ⟨(ODE.maximalMaxTime (univ : Set (ℝ × ℝ)) (fun _ x ↦ x ^ 2) 0 1).toReal,
        EReal.coe_toReal htop hbot⟩
    have hr_lt : r < 1 := by
      rw [← hr] at hlt
      exact EReal.coe_lt_coe_iff.mp hlt
    let b : ℝ := (max 0 r + 1) / 2
    have hb0 : 0 < b := by dsimp only [b]; linarith [le_max_left 0 r]
    have hb1 : b < 1 := by dsimp only [b]; linarith [max_lt zero_lt_one hr_lt]
    have hrb : r < b := by dsimp only [b]; linarith [le_max_right 0 r]
    have hle := (hex.2.2.2.2 (-1) b γ (hsol b hb0 hb1)).2.1
    rw [← hr] at hle
    exact not_le.mpr hrb (EReal.coe_le_coe_iff.mp hle)
  have h_le_one : ODE.maximalMaxTime (univ : Set (ℝ × ℝ)) (fun _ x ↦ x ^ 2) 0 1 ≤ (1 : EReal) := by
    by_contra hlt
    push Not at hlt
    have hmin_lt : ODE.maximalMinTime (univ : Set (ℝ × ℝ)) (fun _ x ↦ x ^ 2) 0 1 < (1 : EReal) :=
      hex.1.trans (EReal.coe_lt_coe_iff.mpr zero_lt_one)
    have hder := (hex.2.2.2.1 1 hmin_lt hlt).2
    let m := ODE.maximalODESol (univ : Set (ℝ × ℝ)) (fun _ x ↦ x ^ 2) 0 1
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hder.continuousAt 1 zero_lt_one
    let M := |m 1| + 2
    have hM_pos : 0 < M := by positivity
    let t : ℝ := 1 - min (1 / 2) (min (δ / 2) (1 / M))
    have ht0 : 0 < t := by dsimp only [t]; linarith [min_le_left (1 / 2) (min (δ / 2) (1 / M))]
    have ht1 : t < 1 := by
      dsimp only [t]
      linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2)
        (lt_min (half_pos hδ) (one_div_pos.mpr hM_pos))]
    let b : ℝ := (t + 1) / 2
    have hb0 : 0 < b := by dsimp only [b]; linarith
    have htb : t < b := by dsimp only [b]; linarith
    have hb1 : b < 1 := by dsimp only [b]; linarith
    have h_eq := (hex.2.2.2.2 (-1) b γ (hsol b hb0 hb1)).2.2 ⟨by linarith, htb⟩
    have hdist : dist t 1 < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr ht1)]
      have h1 : 1 - t ≤ δ / 2 := by
        dsimp only [t]
        linarith [(min_le_right (1 / 2) (min (δ / 2) (1 / M))).trans
          (min_le_left (δ / 2) (1 / M))]
      linarith
    have hm_bd := hδ_ball hdist
    rw [Real.dist_eq] at hm_bd
    have hm_le : m t ≤ |m 1| + 1 := by linarith [(abs_lt.mp hm_bd).2, le_abs_self (m 1)]
    have h_mt_big : M ≤ m t := by
      have h1t_le : 1 - t ≤ 1 / M := by
        dsimp only [t]
        linarith [(min_le_right (1 / 2) (min (δ / 2) (1 / M))).trans
          (min_le_right (δ / 2) (1 / M))]
      have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
      have h_inv : M ≤ (1 - t)⁻¹ := (le_inv_comm₀ hM_pos h1t_pos).mpr (by rwa [one_div] at h1t_le)
      have h_eq' : (1 - t)⁻¹ = m t := h_eq
      linarith
    dsimp only [M] at h_mt_big
    linarith
  exact le_antisymm h_le_one h_ge_one

/-! ## Open-domain Carathéodory ODE (`3.05`) -/

private lemma localCara_piecewise :
    ODE.IsLocalCaratheodoryOn (Ioo (-1 : ℝ) 1)
      (fun t x : ℝ ↦ (if t < 1 then (1 : ℝ) else 2) * x) where
  isOpen := isOpen_Ioo
  exists_local_box t₀ x₀ hx₀ := by
    let r : ℝ := min (1 - x₀) (x₀ + 1) / 2
    have hr : 0 < r := by
      dsimp only [r]
      have h1 : 0 < 1 - x₀ := sub_pos.mpr hx₀.2
      have h2 : 0 < x₀ + 1 := by linarith [hx₀.1]
      positivity
    have hsub : closedBall x₀ r ⊆ Ioo (-1 : ℝ) 1 := by
      intro y hy
      rw [mem_closedBall, Real.dist_eq, abs_le] at hy
      dsimp only [r] at hy
      have hle1 : min (1 - x₀) (x₀ + 1) ≤ 1 - x₀ := min_le_left _ _
      have hle2 : min (1 - x₀) (x₀ + 1) ≤ x₀ + 1 := min_le_right _ _
      have h1 : 0 < 1 - x₀ := sub_pos.mpr hx₀.2
      have h2 : 0 < x₀ + 1 := by linarith [hx₀.1]
      exact ⟨by linarith, by linarith⟩
    refine ⟨1 / 2, by norm_num, r, hr, fun _ ↦ 2, fun _ ↦ 2 * (|x₀| + r), hsub,
      continuousOn_const.integrableOn_Icc, Eventually.of_forall fun _ ↦ by norm_num,
      continuousOn_const.integrableOn_Icc, fun y _ ↦ ?_, ?_, ?_⟩
    · refine Measurable.aestronglyMeasurable ?_
      exact (Measurable.ite measurableSet_Iio measurable_const measurable_const).mul
        measurable_const
    · filter_upwards with s y hy
      rw [Real.norm_eq_abs, abs_mul]
      have hc : |if s < 1 then (1 : ℝ) else 2| ≤ 2 := by split_ifs <;> norm_num
      have hy_bd : |y| ≤ |x₀| + r := by
        have := abs_sub_abs_le_abs_sub y x₀
        rw [← Real.dist_eq] at this
        linarith [mem_closedBall.mp hy]
      exact mul_le_mul hc hy_bd (abs_nonneg _) (by norm_num)
    · filter_upwards with s y _ z _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul]
      have hc : |if s < 1 then (1 : ℝ) else 2| ≤ 2 := by split_ifs <;> norm_num
      exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)

example : ∃ δ₁ > 0, ∃ γ : ℝ → ℝ,
    ODE.IsLocalCaratheodorySol (Ioo (-1 : ℝ) 1)
      (fun t x : ℝ ↦ (if t < 1 then (1 : ℝ) else 2) * x) 0 (0 + δ₁) 0 γ :=
  ODE.caratheodory_local_existence_on_open localCara_piecewise 0 (by norm_num)

example : (0 : EReal) <
    ODE.caraMaxTime (Ioo (-1 : ℝ) 1) (fun t x : ℝ ↦ (if t < 1 then (1 : ℝ) else 2) * x) 0 0 :=
  (ODE.caratheodory_maximal_forward_extension localCara_piecewise 0 (by norm_num)).1

/-! ## Discrete topological dynamics (`3.01`) -/

example : OptimizationDynamics.IsMinimalClosedInvariant Bool.not (univ : Set Bool) := by
  refine ⟨⟨true, mem_univ _⟩, isClosed_univ, fun _ _ ↦ mem_univ _,
    fun S hS_ne _ hS_map _ ↦ ?_⟩
  obtain ⟨b, hb⟩ := hS_ne
  apply eq_univ_iff_forall.mpr
  intro c
  cases b <;> cases c <;> first | exact hb | exact hS_map hb

example (b : Bool) : OptimizationDynamics.discreteOmegaLimit Bool.not b = univ ∧
    b ∈ OptimizationDynamics.discreteOmegaLimit Bool.not b := by
  have hmin : OptimizationDynamics.IsMinimalClosedInvariant Bool.not (univ : Set Bool) := by
    refine ⟨⟨true, mem_univ _⟩, isClosed_univ, fun _ _ ↦ mem_univ _,
      fun S hS_ne _ hS_map _ ↦ ?_⟩
    obtain ⟨a, ha⟩ := hS_ne
    apply eq_univ_iff_forall.mpr; intro c
    cases a <;> cases c <;> first | exact ha | exact hS_map ha
  exact (OptimizationDynamics.birkhoff_recurrence continuous_of_discreteTopology).1
    isCompact_univ hmin b (mem_univ b)

private def reflectUnit (x : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨1 - x.1, by linarith [x.2.2], by linarith [x.2.1]⟩

example (x : Icc (0 : ℝ) 1) : x ∈ OptimizationDynamics.chainRecurrentSet reflectUnit := by
  have hcont : Continuous reflectUnit :=
    (continuous_const.sub continuous_subtype_val).subtype_mk _
  have hhier := OptimizationDynamics.chainRecurrentSet_invariance_hierarchy hcont x
  have h_inv : ∀ n : ℕ, reflectUnit^[2 * n] x = x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have : 2 * (n + 1) = (2 * n) + 1 + 1 := by omega
      rw [this, Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      ext; simp [reflectUnit]
  have hω : x ∈ OptimizationDynamics.discreteOmegaLimit reflectUnit x :=
    OptimizationDynamics.mem_discreteOmegaLimit_iff.mpr fun N U hU _ ↦
      ⟨2 * N, by omega, by rwa [h_inv N]⟩
  exact hhier.2.2.2 (hhier.2.2.1 hω)

/-! ## Axiom checks (`3.01`–`3.05`) -/

#print axioms ODE.maximal_local_ode_existence
#print axioms ODE.maximalSol_escapes_compact
#print axioms ODE.maximalSol_norm_tendsto_atTop_of_bdd
#print axioms ODE.localFlow_semigroup_law
#print axioms ODE.caratheodory_local_existence_on_open
#print axioms ODE.caratheodory_maximal_forward_extension
#print axioms OptimizationDynamics.discreteOmegaLimit_invariance
#print axioms OptimizationDynamics.exists_minimalClosedInvariant
#print axioms OptimizationDynamics.birkhoff_recurrence
#print axioms OptimizationDynamics.chainRecurrentSet_invariance_hierarchy

end OptimizationDynamicsTest.MaximalFlowTopological
