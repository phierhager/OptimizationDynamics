/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.VI.Evolutionary
import OptimizationDynamics.Dynamics.VI.Stochastic
import OptimizationDynamics.VI.TimeDependent

/-!
# Concrete witnesses for stochastic, time-dependent, and evolutionary VIs (`7.06`–`7.08`)

Exercises:
1. Stochastic VI SAA bound on `ℝ` over `[0, ∞)` with nonzero boundary field `F x = x + 1` (`7.06`).
2. Moreau catching-up sweeping process on moving interval `C t = [t, t + 1]` in `ℝ` (`7.07`).
3. Strongly monotone evolutionary VI exponential decay on `[0, ∞)` for `F x = x + 1` (`7.08`).
-/

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamicsTest.StochTimeEvolVIChecked

open OptimizationDynamics OptimizationDynamics.VI OptimizationDynamics.SetValuedOperator

section StochasticVIWitness

example : IsVISolution (fun y : ℝ ↦ innerSL ℝ (y + 1)) (Ici (0 : ℝ)) 0 := by
  refine ⟨mem_Ici.mpr le_rfl, fun y hy ↦ ?_⟩
  simpa [innerSL_apply_apply] using mem_Ici.mp hy

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ} (hN : 0 < N)
    {Φ : ℝ → Fin N → Ω → ℝ} {xN : Ω → ℝ}
    (hmono : ∀ ω u, u ∈ Ici (0 : ℝ) →
      (1 : ℝ) * ‖u - 0‖ ^ 2 ≤
        ⟪((N : ℝ)⁻¹ • ∑ k : Fin N, Φ u k ω) - ((N : ℝ)⁻¹ • ∑ k : Fin N, Φ 0 k ω),
          u - 0⟫_ℝ)
    (hsolN : ∀ ω, IsVISolution
      (fun y ↦ innerSL ℝ ((N : ℝ)⁻¹ • ∑ k : Fin N, Φ y k ω)) (Ici (0 : ℝ)) (xN ω))
    (hL2 : ∀ k : Fin N, MemLp (fun ω ↦ Φ 0 k ω - (0 + 1 : ℝ)) 2 μ)
    (hunc : ∀ j k : Fin N, j ≠ k →
      ∫ ω, ⟪Φ 0 j ω - (0 + 1 : ℝ), Φ 0 k ω - (0 + 1 : ℝ)⟫_ℝ ∂μ = 0)
    (hvar : ∀ k : Fin N, ∫ ω, ‖Φ 0 k ω - (0 + 1 : ℝ)‖ ^ 2 ∂μ ≤ 1)
    (hxN_int : Integrable (fun ω ↦ ‖xN ω - 0‖ ^ 2) μ) :
    ∫ ω, ‖xN ω - 0‖ ^ 2 ∂μ ≤ (1 : ℝ) / ((1 : ℝ) ^ 2 * N) :=
  (stochastic_vi_saa_error_bound_and_l2 (F := fun y : ℝ ↦ y + 1) hN one_pos
    ⟨mem_Ici.mpr le_rfl, fun y hy ↦ by
      have hy0 : (0 : ℝ) ≤ y := mem_Ici.mp hy
      change 0 ≤ innerSL ℝ ((0 : ℝ) + 1) (y - 0)
      simp only [innerSL_apply_apply, sub_zero, zero_add]
      rw [show ⟪(1 : ℝ), y⟫_ℝ = y * 1 by rfl, mul_one]; exact hy0⟩
    hmono hsolN hL2 hunc hvar hxN_int).2

end StochasticVIWitness

section MovingSetWitness

private def movingIcc (t : ℝ) : Set ℝ := Icc t (t + 1)

private def movingProj (t x : ℝ) : ℝ := max t (min (t + 1) x)

private lemma isMetricProjection_movingIcc (t : ℝ) :
    IsMetricProjection (movingIcc t) (movingProj t) := by
  intro x
  refine ⟨⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, fun y hy ↦ ?_⟩
  simp only [movingProj]
  have h1 : t ≤ y := hy.1
  have h2 : y ≤ t + 1 := hy.2
  change (y - max t (min (t + 1) x)) * (x - max t (min (t + 1) x)) ≤ 0
  rcases le_total x t with hx | hx
  · rw [min_eq_right (by linarith), max_eq_left hx]
    nlinarith
  · rcases le_total x (t + 1) with hx' | hx'
    · rw [min_eq_right hx', max_eq_right hx]; ring_nf; norm_num
    · rw [min_eq_left hx', max_eq_right (by linarith)]
      nlinarith

example : ∃ u : ℝ → ℝ,
    u 0 = 0 ∧
    (∀ t ∈ Icc (0 : ℝ) 1, u t ∈ movingIcc t) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖u t - u s‖ ≤ 1 * |t - s|) := by
  have hvar : ∀ s t x, x ∈ movingIcc s → ∃ y ∈ movingIcc t, ‖x - y‖ ≤ 1 * |t - s| :=
    fun s t x hx ↦ ⟨x + (t - s), ⟨by linarith [hx.1], by linarith [hx.2]⟩, by
      rw [Real.norm_eq_abs, one_mul]
      have : x - (x + (t - s)) = -(t - s) := by ring
      rw [this, abs_neg]⟩
  obtain ⟨u, _, hu0, hum, hul, _⟩ :=
    moreau_catching_up_uniform_convergence_and_existence
      isMetricProjection_movingIcc hvar one_pos (by norm_num) ⟨le_rfl, by norm_num⟩
  exact ⟨u, hu0, hum, hul⟩

end MovingSetWitness

section EvolutionaryVIWitness

example :
    let C : Set ℝ := Ici 0
    let F : ℝ → ℝ := fun x ↦ x + 1
    let S := (SetValuedOperator.normalCone C).add (ofFunction F)
    ∃ hS : S.IsMaximallyMonotone,
      ∀ p ∈ C, ∀ t : ℝ, 0 ≤ t →
        ‖hS.mildEvolution t p - (0 : ℝ)‖ ≤ Real.exp (-(1 : ℝ) * t) * ‖p - (0 : ℝ)‖ := by
  intro C F S
  have hne : C.Nonempty := ⟨0, mem_Ici.mpr le_rfl⟩
  have hcl : IsClosed C := isClosed_Ici
  have hC : Convex ℝ C := convex_Ici 0
  have hm : (ofFunction F).IsMonotone := fun x y u v hu hv ↦ by
    change u = x + 1 at hu; change v = y + 1 at hv; subst hu; subst hv
    change 0 ≤ (x - y) * ((x + 1) - (y + 1)); nlinarith [sq_nonneg (x - y)]
  have hc : Continuous F := continuous_id.add continuous_const
  obtain ⟨hS, hdom, _, _, _⟩ :=
    evolutionary_vi_continuous_monotone_strong_solution hne hcl hC hm hc
  refine ⟨hS, fun p hp t ht ↦ ?_⟩
  have hstrong : ∀ x y u v, u ∈ S x → v ∈ S y →
      (1 : ℝ) * ‖x - y‖ ^ 2 ≤ ⟪u - v, x - y⟫_ℝ := by
    intro x y u v hu hv
    rcases hu with ⟨nx, hnx, ux, hux, rfl⟩
    rcases hv with ⟨ny, hny, uy, huy, rfl⟩
    change ux = x + 1 at hux; change uy = y + 1 at huy; subst hux; subst huy
    have hnm : 0 ≤ ⟪nx - ny, x - y⟫_ℝ := isMonotone_normalCone C hnx hny
    have hsplit : (nx + (x + 1)) - (ny + (y + 1)) = (nx - ny) + (x - y) := by ring
    rw [hsplit, inner_add_left, real_inner_self_eq_norm_sq]
    linarith
  have hzero : (0 : ℝ) ∈ S.zeros :=
    ⟨-1, ⟨mem_Ici.mpr le_rfl, fun y hy ↦ by
      rw [map_neg, neg_apply, innerSL_apply_apply]
      have hy0 : (0 : ℝ) ≤ y := mem_Ici.mp hy
      change -((y - 0) * 1) ≤ 0
      linarith⟩, 1, by change (1 : ℝ) = 0 + 1; norm_num, by norm_num⟩
  exact (evolutionary_vi_strong_monotone_exponential_decay hS one_pos hstrong).2 p
    (subset_closure (hdom.symm ▸ hp)) 0 hzero t ht

end EvolutionaryVIWitness

end OptimizationDynamicsTest.StochTimeEvolVIChecked
