/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.KushnerDupuis
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-! # Tests for the Kushner–Dupuis Upwind Markov-Chain Approximation

Instantiates:
1. Convection-dominated high-Péclet regime (`b = 10, σ = 1, h = 1/2, Q_max = 6`, `Pe = 5 > 1`):
   central difference gives `p_-^{CD} = -1/3 < 0`, while Kushner–Dupuis stays valid with
   `p_+ = 11/12`, `p_- = 1/12`, `p_0 = 0`.
2. Exact generator consistency on `φ(x) = x²` (`M₃ = 0`): error equals exact artificial
   viscosity `h |b|`.
3. `kdBellmanFin_mono` and `kdBellmanFin_contraction` on a 2-action controlled diffusion.
-/

@[expose] public section

noncomputable section

open Filter Topology
open OptimizationDynamics.OptimalControl.Stochastic.KushnerDupuis

namespace OptimizationDynamicsTest.OptimalControl.KushnerDupuis

/-- High-Péclet regime (`Pe = 5 > 1`): Kushner–Dupuis probabilities are valid while
central difference yields strictly negative weight `-1/3`. -/
theorem high_peclet_upwind_vs_central :
    kdProbPlus (1 / 2) 6 10 1 = 11 / 12 ∧
    kdProbMinus (1 / 2) 6 10 1 = 1 / 12 ∧
    kdProbZero (1 / 2) 6 10 1 = 0 ∧
    cdProbMinus (1 / 2) 6 10 1 < 0 ∧
    0 < kdProbMinus (1 / 2) 6 10 1 := by
  have ⟨hcd, hkd⟩ := central_diff_neg_of_peclet_gt_one (h := 1 / 2) (Qmax := 6) (b := 10) (σ := 1)
    (by norm_num) (by norm_num) one_ne_zero (by norm_num)
  refine ⟨by unfold kdProbPlus; norm_num, by unfold kdProbMinus; norm_num,
    by unfold kdProbZero kdProbPlus kdProbMinus; norm_num, hcd, hkd⟩

/-- Exact generator consistency bound on quadratic `φ(x) = x²` (`M₃ = 0`, `φ'' = 2`). -/
theorem generator_consistency_quadratic (h Qmax b σ x : ℝ) (hh : 0 < h) (hQ : 0 < Qmax) :
    |(kdExpect h Qmax b σ (fun y ↦ y ^ 2) x - x ^ 2) / kdTimeStep h Qmax -
        (b * (2 * x) + σ ^ 2 / 2 * 2)| ≤ h * |b| := by
  have hc := kd_generator_consistency (h := h) (Qmax := Qmax) (b := b) (σ := σ)
    (x := x) (φ' := 2 * x) (φ'' := 2) (M₃ := 0) (φ := fun y ↦ y ^ 2)
    hh hQ (by simp; ring_nf) (by simp; ring_nf)
  linarith [show h * |b| / 2 * |(2 : ℝ)| + h / 6 * (σ ^ 2 + h * |b|) * 0 = h * |b| by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring]

/-- Monotonicity and contraction of a 2-action controlled Kushner–Dupuis Bellman operator. -/
theorem two_action_bellman_mono_contraction {V W : ℝ → ℝ} {B : ℝ}
    (hVW : ∀ x, V x ≤ W x) (hB : ∀ x, |V x - W x| ≤ B) (x : ℝ) :
    let r : ℝ → Fin 2 → ℝ := fun _ u ↦ (u.val : ℝ)
    let b : ℝ → Fin 2 → ℝ := fun _ u ↦ if u = 0 then -1 else 1
    let σ : ℝ → Fin 2 → ℝ := fun _ _ ↦ 1
    (kdBellmanFin (1 / 2) 2 1 r b σ V x ≤ kdBellmanFin (1 / 2) 2 1 r b σ W x) ∧
    (|kdBellmanFin (1 / 2) 2 1 r b σ V x - kdBellmanFin (1 / 2) 2 1 r b σ W x| ≤
      Real.exp (-(1 : ℝ) * kdTimeStep (1 / 2) 2) * B) := by
  have hQ : ∀ (_ : ℝ) (u : Fin 2), (1 : ℝ) ^ 2 + (1 / 2) * |if u = 0 then (-1 : ℝ) else 1| ≤ 2 :=
    fun _ u ↦ by fin_cases u <;> norm_num
  exact ⟨kdBellmanFin_mono (by norm_num) (by norm_num) hQ hVW x,
    kdBellmanFin_contraction (by norm_num) (by norm_num) hQ hB x⟩

end OptimizationDynamicsTest.OptimalControl.KushnerDupuis
