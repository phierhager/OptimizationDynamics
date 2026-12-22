/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.FrankWolfe.Basic
import OptimizationDynamics.Convergence.FrankWolfe.Inexact
import OptimizationDynamics.Convergence.FrankWolfe.LineSearch
import OptimizationDynamics.Convergence.FrankWolfe.ShortStep
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Actual oscillating Frank–Wolfe iterates, rates, and the initial-index guard -/

noncomputable section

open Set OptimizationDynamics
open scoped InnerProductSpace

namespace OptimizationDynamicsTest.FrankWolfe

private def Q (x : ℝ) : ℝ := ‖x‖ ^ 2 / 2
private def D (x : ℝ) : StrongDual ℝ ℝ := innerSL ℝ x
private lemma C_compact : IsCompact (Icc (-1 : ℝ) 1) := isCompact_Icc
private lemma C_nonempty : (Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩

private lemma atom_pos {x : ℝ} (hx : 0 < x) :
    frankWolfeAtom C_compact C_nonempty (D x) = -1 := by
  have hm := frankWolfeAtom_mem C_compact C_nonempty (D x)
  have hl := isMinOn_iff.mp (frankWolfeAtom_isMinOn C_compact C_nonempty (D x))
    (-1) (by norm_num : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1)
  change frankWolfeAtom C_compact C_nonempty (D x) * x ≤ -1 * x at hl
  nlinarith [hm.1]

private lemma atom_neg {x : ℝ} (hx : x < 0) :
    frankWolfeAtom C_compact C_nonempty (D x) = 1 := by
  have hm := frankWolfeAtom_mem C_compact C_nonempty (D x)
  have hl := isMinOn_iff.mp (frankWolfeAtom_isMinOn C_compact C_nonempty (D x))
    1 (by norm_num : (1 : ℝ) ∈ Icc (-1 : ℝ) 1)
  change frankWolfeAtom C_compact C_nonempty (D x) * x ≤ 1 * x at hl
  nlinarith [hm.2]

private def path : ℕ → ℝ := frankWolfe C_compact C_nonempty D 1

private lemma path_one : path 1 = -1 := by
  norm_num [path, frankWolfe, frankWolfeStep, atom_pos (by norm_num : (0 : ℝ) < 1)]

private lemma path_two : path 2 = 1 / 3 := by
  change (1 - frankWolfeStepSize 1) * path 1 +
    frankWolfeStepSize 1 * frankWolfeAtom C_compact C_nonempty (D (path 1)) = _
  rw [path_one, atom_neg (by norm_num : (-1 : ℝ) < 0)]
  norm_num [frankWolfeStepSize]

private lemma path_three : path 3 = -1 / 3 := by
  change (1 - frankWolfeStepSize 2) * path 2 +
    frankWolfeStepSize 2 * frankWolfeAtom C_compact C_nonempty (D (path 2)) = _
  rw [path_two, atom_pos (by norm_num : (0 : ℝ) < 1 / 3)]
  norm_num [frankWolfeStepSize]

-- Exact oscillation checks the actual chosen atoms and recursion, including full first step.
example : [path 0, path 1, path 2, path 3] = [1, -1, 1 / 3, -1 / 3] := by
  rw [path_one, path_two, path_three]
  rfl

example : path 4 = 1 / 5 := by
  change (1 - frankWolfeStepSize 3) * path 3 +
    frankWolfeStepSize 3 * frankWolfeAtom C_compact C_nonempty (D (path 3)) = _
  rw [path_three, atom_neg (by norm_num : (-1 / 3 : ℝ) < 0)]
  norm_num [frankWolfeStepSize]

private lemma Q_derivative (x : ℝ) : HasFDerivAt Q (D x) x := by
  convert! (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ) using 1
  · funext y
    dsimp only [Q]
    ring
  · ext
    simp [D]

private lemma Q_convex : ConvexOn ℝ (Icc (-1 : ℝ) 1) Q := by
  have hh : ConvexOn ℝ (Icc (-1 : ℝ) 1) (fun x : ℝ ↦ ‖x‖ ^ 2) :=
    (convexOn_norm (convex_Icc (-1 : ℝ) 1)).pow (fun x _ ↦ norm_nonneg x) 2
  change ConvexOn ℝ _ (fun x : ℝ ↦ ‖x‖ ^ 2 / 2)
  simpa only [smul_eq_mul, div_eq_mul_inv, one_mul, mul_comm] using!
    ConvexOn.smul (by norm_num : (0 : ℝ) ≤ 1 / 2) hh

private lemma D_lipschitz : LipschitzOnWith 1 D (Icc (-1 : ℝ) 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x _ y _
  change dist (innerSL ℝ x) (innerSL ℝ y) ≤ (1 : ℝ) * dist x y
  rw [dist_eq_norm, ← map_sub, innerSL_apply_norm, ← dist_eq_norm]
  simp

-- These factories are instantiated from derivative and Lipschitz proofs, not a rate or oracle.
example {n : ℕ} (hn : 1 ≤ n) : Q (path n) ≤
    2 * Metric.diam (Icc (-1 : ℝ) 1) ^ 2 / ((n : ℝ) + 2) := by
  have hh := frankWolfe_objective_le C_compact C_nonempty Q_convex
    (fun x _ ↦ Q_derivative x) D_lipschitz
    (by norm_num : (1 : ℝ) ∈ Icc (-1 : ℝ) 1)
    (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1) hn
  simpa [path, Q] using hh

example {K : ℕ} (hK : 1 ≤ K) : ∃ k ∈ Finset.Icc K (2 * K),
    GapLE D (Icc (-1 : ℝ) 1) (path k)
      (9 * Metric.diam (Icc (-1 : ℝ) 1) ^ 2 / (2 * ((K : ℝ) + 1))) := by
  simpa [path] using frankWolfe_exists_gap_le C_compact C_nonempty Q_convex
    (fun x _ ↦ Q_derivative x) D_lipschitz
    (by norm_num : (1 : ℝ) ∈ Icc (-1 : ℝ) 1) hK

example : ∃ z ∈ Icc (-1 : ℝ) 1, IsMinOn Q (Icc (-1 : ℝ) 1) z ∧
    Filter.Tendsto (fun n ↦ Q (path n)) Filter.atTop (nhds (Q z)) := by
  exact frankWolfe_exists_minimum_tendsto C_compact C_nonempty Q_convex
    (fun x _ ↦ Q_derivative x) D_lipschitz (by norm_num)

-- The open-loop canonical method can increase the objective; the proof assumes no descent.
example : Q (1 / 2) < Q (frankWolfe C_compact C_nonempty D (1 / 2) 1) := by
  norm_num [frankWolfe, frankWolfeStep, Q,
    atom_pos (by norm_num : (0 : ℝ) < 1 / 2)]

-- An affine objective has L=0; a positive initial gap rules out extending the rate to n=0.
example {n : ℕ} (hn : 1 ≤ n) : frankWolfe C_compact C_nonempty
    (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) 1 n + 1 ≤ 0 := by
  have hlip : LipschitzOnWith 0 (fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ)
      (Icc (-1 : ℝ) 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x _ y _
    simp
  have hh := frankWolfe_objective_le C_compact C_nonempty
    (convexOn_id (convex_Icc (-1 : ℝ) 1)) (fun x _ ↦ hasFDerivAt_id x) hlip
    (by norm_num : (1 : ℝ) ∈ Icc (-1 : ℝ) 1)
    (by norm_num : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1) hn
  simpa using hh

example : ¬ ((fun x : ℝ ↦ x) (frankWolfe C_compact C_nonempty
    (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) 1 0) - (-1) ≤
      2 * ((0 : ℝ) * Metric.diam (Icc (-1 : ℝ) 1) ^ 2) / (0 + 2)) := by
  norm_num

private def start : Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩

private lemma Q_continuous : ContinuousOn Q (Icc (-1 : ℝ) 1) :=
  fun x _ ↦ (Q_derivative x).continuousAt.continuousWithinAt

private def linePath :=
  frankWolfeLineSearch C_compact C_nonempty Q_convex.1 Q_continuous D start

private def shortPath :=
  frankWolfeShortStepIterate C_compact C_nonempty Q_convex.1 1 D start

private lemma start_atom : frankWolfeAtom C_compact C_nonempty (D start) = -1 :=
  atom_pos (by norm_num [start])

-- Canonical steps oscillate; the two minimizing variants reach zero on the first update.
example : (shortPath 1 : ℝ) = 0 := by
  have hγ : frankWolfeShortStepSize C_compact C_nonempty 1 D start = 1 / 2 := by
    unfold frankWolfeShortStepSize
    rw [start_atom]
    change min (1 : ℝ) (((1 : ℝ) - (-1)) * 1 / (1 * ‖(1 : ℝ) - (-1)‖ ^ 2)) = 1 / 2
    norm_num
  change (1 - frankWolfeShortStepSize C_compact C_nonempty 1 D start) * (start : ℝ) +
    frankWolfeShortStepSize C_compact C_nonempty 1 D start *
      frankWolfeAtom C_compact C_nonempty (D start) = 0
  rw [hγ, start_atom]
  norm_num [start]

example : (linePath 1 : ℝ) = 0 := by
  have hcand : frankWolfeStep C_compact C_nonempty D (1 / 2) (start : ℝ) = 0 := by
    unfold frankWolfeStep
    rw [start_atom]
    norm_num [start]
  have hh := frankWolfeLineSearchStep_objective_le C_compact C_nonempty Q_convex.1
    Q_continuous D start (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)
  rw [hcand] at hh
  change Q (linePath 1) ≤ Q 0 at hh
  have hs : (linePath 1 : ℝ) ^ 2 = 0 := by
    norm_num [Q] at hh
    nlinarith [sq_nonneg (linePath 1 : ℝ)]
  exact sq_eq_zero_iff.mp hs

-- Every horizon is certified from actual derivatives and regularity, without input minima.
example {n : ℕ} (hn : 1 ≤ n) : Q (linePath n) ≤
    2 * Metric.diam (Icc (-1 : ℝ) 1) ^ 2 / ((n : ℝ) + 2) := by
  simpa [linePath, Q] using frankWolfeLineSearch_objective_le C_compact C_nonempty
    Q_convex Q_continuous (fun x _ ↦ Q_derivative x) D_lipschitz start
    (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1) hn

example {n : ℕ} (hn : 1 ≤ n) : Q (shortPath n) ≤
    2 * Metric.diam (Icc (-1 : ℝ) 1) ^ 2 / ((n : ℝ) + 2) := by
  simpa [shortPath, Q] using frankWolfeShortStepIterate_objective_le C_compact C_nonempty
    Q_convex (fun x _ ↦ Q_derivative x) D_lipschitz (by norm_num) start
    (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1) hn

example {K : ℕ} (hK : 1 ≤ K) : ∃ k ∈ Finset.Icc K (2 * K),
    GapLE D (Icc (-1 : ℝ) 1) (linePath k)
      (9 * Metric.diam (Icc (-1 : ℝ) 1) ^ 2 / (2 * ((K : ℝ) + 1))) := by
  simpa [linePath] using frankWolfeLineSearch_exists_gap_le C_compact C_nonempty
    Q_convex Q_continuous (fun x _ ↦ Q_derivative x) D_lipschitz start hK

example {K : ℕ} (hK : 1 ≤ K) : ∃ k ∈ Finset.Icc K (2 * K),
    GapLE D (Icc (-1 : ℝ) 1) (shortPath k)
      (9 * Metric.diam (Icc (-1 : ℝ) 1) ^ 2 / (2 * ((K : ℝ) + 1))) := by
  simpa [shortPath] using frankWolfeShortStepIterate_exists_gap_le C_compact C_nonempty
    Q_convex (fun x _ ↦ Q_derivative x) D_lipschitz (by norm_num) start hK

example : ∃ z ∈ Icc (-1 : ℝ) 1, IsMinOn Q (Icc (-1 : ℝ) 1) z ∧
    Filter.Tendsto (fun n ↦ Q (linePath n)) Filter.atTop (nhds (Q z)) := by
  exact frankWolfeLineSearch_exists_minimum_tendsto C_compact C_nonempty Q_convex
    Q_continuous (fun x _ ↦ Q_derivative x) D_lipschitz start

example : ∃ z ∈ Icc (-1 : ℝ) 1, IsMinOn Q (Icc (-1 : ℝ) 1) z ∧
    Filter.Tendsto (fun n ↦ Q (shortPath n)) Filter.atTop (nhds (Q z)) := by
  exact frankWolfeShortStepIterate_exists_minimum_tendsto C_compact C_nonempty Q_convex
    (fun x _ ↦ Q_derivative x) D_lipschitz (by norm_num) start

example : Antitone (fun n ↦ Q (linePath n)) ∧
    ∃ v : ℝ, Filter.Tendsto (fun n ↦ Q (linePath n)) Filter.atTop (nhds v) :=
  frankWolfeLineSearch_objective_monotone_limit C_compact C_nonempty Q_convex.1
    Q_continuous D start

example : Antitone (fun n ↦ Q (shortPath n)) ∧
    ∃ v : ℝ, Filter.Tendsto (fun n ↦ Q (shortPath n)) Filter.atTop (nhds v) :=
  frankWolfeShortStepIterate_objective_monotone_limit C_compact C_nonempty Q_convex.1
    (fun x _ ↦ Q_derivative x) D_lipschitz start

private def zeroShortPath := frankWolfeShortStepIterate C_compact C_nonempty
  (convex_Icc (-1 : ℝ) 1) 0 (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) start

private lemma zeroShortPath_value (n : ℕ) : (zeroShortPath n : ℝ) = 1 := by
  simpa [zeroShortPath, start] using congrArg Subtype.val
    (frankWolfeShortStepIterate_zero_smoothness C_compact C_nonempty
      (convex_Icc (-1 : ℝ) 1) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) start n)

-- Zero smoothness can leave a nonoptimal affine point fixed at every horizon.
-- Thus the positive-smoothness condition in the short-step rate is necessary.
example (n : ℕ) : ¬ GapLE (fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ)
    (Icc (-1 : ℝ) 1) (zeroShortPath n) 0 := by
  rw [zeroShortPath_value]
  intro hh
  have hz := hh (by norm_num : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1)
  norm_num at hz

-- This feasible oracle is genuinely inexact at time zero, then uses exact minima.
private def inexactOracle (n : ℕ) (x : Icc (-1 : ℝ) 1) : Icc (-1 : ℝ) 1 :=
  if n = 0 then ⟨0, by norm_num⟩ else
    ⟨frankWolfeAtom C_compact C_nonempty (D x), frankWolfeAtom_mem _ _ _⟩

private lemma inexactOracle_quality (n : ℕ) (x : Icc (-1 : ℝ) 1) :
    IsApproxMinOn (frankWolfeInexactTolerance (Icc (-1 : ℝ) 1) 1 1 n)
      (D x) (Icc (-1 : ℝ) 1) (inexactOracle n x : ℝ) := by
  by_cases hn : n = 0
  · subst n
    have hdiam : 2 ≤ Metric.diam (Icc (-1 : ℝ) 1) := by
      have hh := Metric.dist_le_diam_of_mem C_compact.isBounded
        (by norm_num : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1)
        (by norm_num : (1 : ℝ) ∈ Icc (-1 : ℝ) 1)
      norm_num [Real.dist_eq] at hh ⊢
      exact hh
    have hconst : IsMinOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc (-1 : ℝ) 1) 0 := by
      intro y hy
      change (0 : ℝ) ≤ 0
      exact le_rfl
    have hpert : IsApproxMinOn (2 * 1) (D x) (Icc (-1 : ℝ) 1) 0 := by
      apply IsMinOn.isApproxMinOn_of_abs_sub_le hconst (by norm_num)
      intro y hy
      have hxabs : |(x : ℝ)| ≤ 1 := abs_le.mpr x.2
      have hyabs : |y| ≤ 1 := abs_le.mpr hy
      change |0 - y * (x : ℝ)| ≤ 1
      rw [zero_sub, abs_neg, abs_mul]
      nlinarith [abs_nonneg y, abs_nonneg (x : ℝ)]
    change IsApproxMinOn _ (D x) _ 0
    apply hpert.mono_error
    norm_num [frankWolfeInexactTolerance]
    nlinarith
  · simp only [inexactOracle, hn, ↓reduceIte]
    exact IsMinOn.isApproxMinOn (frankWolfeAtom_isMinOn _ _ _)
      (frankWolfeInexactTolerance_nonneg _ _ _ _)

private def inexactPath := frankWolfeInexact Q_convex.1 inexactOracle start

-- The oracle error is positive: the point returned at time zero is not an exact minimum.
example : ¬ IsMinOn (D start) (Icc (-1 : ℝ) 1) (inexactOracle 0 start : ℝ) := by
  intro h
  have hh := isMinOn_iff.mp h (-1) (by norm_num : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1)
  norm_num [inexactOracle, D, start] at hh

example : (inexactPath 1 : ℝ) = 0 := by
  norm_num [inexactPath, frankWolfeInexact, scheduledIteration, frankWolfeInexactStep,
    inexactOracle, start]

example {n : ℕ} (hn : 1 ≤ n) : Q (inexactPath n) ≤
    4 * Metric.diam (Icc (-1 : ℝ) 1) ^ 2 / ((n : ℝ) + 2) := by
  have hh := frankWolfeInexact_objective_le
    C_compact C_nonempty Q_convex (fun x _ ↦ Q_derivative x) D_lipschitz
    1 inexactOracle inexactOracle_quality start (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1) hn
  norm_num [inexactPath, Q] at hh ⊢
  convert hh using 1
  ring

example {K : ℕ} (hK : 1 ≤ K) : ∃ k ∈ Finset.Icc K (2 * K),
    GapLE D (Icc (-1 : ℝ) 1) (inexactPath k)
      (9 * (Metric.diam (Icc (-1 : ℝ) 1) ^ 2 * 2) / (2 * ((K : ℝ) + 1))) := by
  simpa [inexactPath, show (1 : ℝ) + 1 = 2 by norm_num] using
    frankWolfeInexact_exists_gap_le C_compact C_nonempty
    Q_convex (fun x _ ↦ Q_derivative x) D_lipschitz 1 inexactOracle inexactOracle_quality start hK

example : ∃ z ∈ Icc (-1 : ℝ) 1, IsMinOn Q (Icc (-1 : ℝ) 1) z ∧
    Filter.Tendsto (fun n ↦ Q (inexactPath n)) Filter.atTop (nhds (Q z)) :=
  frankWolfeInexact_exists_minimum_tendsto C_compact C_nonempty Q_convex
    (fun x _ ↦ Q_derivative x) D_lipschitz 1 inexactOracle inexactOracle_quality start

-- The constructed factory requires neither an input oracle nor an input trajectory/minimum.
example : ∃ z ∈ Icc (-1 : ℝ) 1, IsMinOn Q (Icc (-1 : ℝ) 1) z ∧
    Filter.Tendsto (fun n ↦ Q (frankWolfeInexact Q_convex.1
      (frankWolfeInexactOracle C_compact C_nonempty D
        (frankWolfeInexactTolerance (Icc (-1 : ℝ) 1) 1 1)
        (frankWolfeInexactTolerance_nonneg _ _ _)) start n)) Filter.atTop (nhds (Q z)) :=
  (frankWolfeInexactOracle_rates C_compact C_nonempty Q_convex
    (fun x _ ↦ Q_derivative x) D_lipschitz 1 start).2.2

-- Unlike the short-step quotient rule, canonical inexact steps also optimize when L=0.
example {n : ℕ} (hn : 1 ≤ n) :
    (frankWolfeInexact (convex_Icc (-1 : ℝ) 1)
      (frankWolfeInexactOracle C_compact C_nonempty
        (fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
        (frankWolfeInexactTolerance (Icc (-1 : ℝ) 1) 0 7)
        (frankWolfeInexactTolerance_nonneg _ _ _)) start n : ℝ) + 1 ≤ 0 := by
  have hlip : LipschitzOnWith 0 (fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ)
      (Icc (-1 : ℝ) 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x _ y _
    simp
  have hh := (frankWolfeInexactOracle_rates C_compact C_nonempty
    (convexOn_id (convex_Icc (-1 : ℝ) 1)) (fun x _ ↦ hasFDerivAt_id x) hlip 7 start).1
      (-1) (by norm_num) n hn
  simpa using hh

end OptimizationDynamicsTest.FrankWolfe
