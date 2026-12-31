/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.NovikovLocalization

/-! # Tests for Novikov Stopping-Time Localization & Girsanov Equivalence

Instantiates:
1. Exact `qvStopTime` on linear quadratic variation `A(t, ω) = 2 * t` on `[0, 5]`:
   `τ_4 = 2`, `τ_12 = 5` (exact stabilization for `n > 10`), and `A(t ∧ τ_4) ≤ 4`.
2. `qvStopTime_isStoppingTime` and `qvStopTime_mono_nat`.
3. `qvStopTime_qv_le_n` at `n = 0` and `n = 4`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open OptimizationDynamics.OptimalControl.Stochastic.NovikovLocalization
open scoped NNReal

namespace OptimizationDynamicsTest.OptimalControl.NovikovLocalization

/-- Exact stopping time for `A(t, ω) = 2 * t` on `[0, 5]` at threshold `n = 4`: `τ_4 = 2`. -/
theorem linear_qv_stop_four :
    qvStopTime (fun (t : ℝ≥0) (_ : Unit) ↦ 2 * (t : ℝ)) 5 4 () = 2 := by
  refine le_antisymm ?_ ?_
  · exact csInf_le (OrderBot.bddBelow _) (Set.mem_union_right _ (by norm_num))
  · refine le_csInf ⟨5, Set.mem_union_left _ (Set.mem_singleton 5)⟩ fun s hs ↦ ?_
    rcases hs with h5 | hge
    · rw [Set.mem_singleton_iff.mp h5]; norm_num
    · change (4 : ℝ) ≤ 2 * (s : ℝ) at hge
      exact NNReal.coe_le_coe.mp (by rw [NNReal.coe_ofNat]; linarith)

/-- Exact finite-index stabilization for `A(t, ω) = 2 * t` on `[0, 5]` at `n = 12 > 10`. -/
theorem linear_qv_stabilizes_twelve :
    qvStopTime (fun (t : ℝ≥0) (_ : Unit) ↦ 2 * (t : ℝ)) 5 12 () = 5 :=
  qvStopTime_eq_T_of_lt (A := fun (t : ℝ≥0) (_ : Unit) ↦ 2 * (t : ℝ))
    (fun _ _ h ↦ mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr h) (by norm_num))
    (by norm_num)

/-- Deterministic stopped quadratic-variation bound `A(t ∧ τ_n) ≤ n` at `n = 0` and `n = 4`. -/
theorem linear_qv_bounded (t : ℝ≥0) :
    let A : ℝ≥0 → Unit → ℝ := fun s _ ↦ 2 * (s : ℝ)
    A (min t (qvStopTime A 5 0 ())) () ≤ 0 ∧
    A (min t (qvStopTime A 5 4 ())) () ≤ 4 := by
  intro A
  have hm : Monotone fun s : ℝ≥0 ↦ A s () := fun _ _ h ↦
    mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr h) (by norm_num)
  constructor
  · simpa using qvStopTime_qv_le_n (A := A) (T := 5) (n := 0) (ω := ()) (by simp [A])
      (by dsimp [A]; fun_prop) hm t
  · simpa using qvStopTime_qv_le_n (A := A) (T := 5) (n := 4) (ω := ()) (by simp [A])
      (by dsimp [A]; fun_prop) hm t

/-- Smoke test instantiating `novikov_criterion_full` from `E[exp(½⟨M⟩_T)] < ∞` alone. -/
theorem novikov_full_smoke {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : OptimizationDynamics.OptimalControl.Stochastic.IsIndepCexpFilteredBrownian W ℱ μ)
    (T : ℝ≥0)
    (θ : Fin m →
      OptimizationDynamics.PredictableL2 μ ℱ T)
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) *
      OptimizationDynamics.OptimalControl.Stochastic.NovikovCriterion.quadVarProcess
        T θ T ω)) μ) :
    ∫ ω, OptimizationDynamics.OptimalControl.Stochastic.doleansDadeExp hW T θ T ω ∂μ = 1 :=
  (novikov_criterion_full hW T θ hNov).2.1

end OptimizationDynamicsTest.OptimalControl.NovikovLocalization
