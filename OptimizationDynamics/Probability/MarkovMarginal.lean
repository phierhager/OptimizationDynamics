/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.StrongMarkov
public import OptimizationDynamics.Foundations.Probability.Kernel.Feller
import OptimizationDynamics.Meta.Provenance

/-! # Coordinate laws of actual constructed Markov trajectories

Native Ionescu–Tulcea finite-prefix consistency identifies every sampled
coordinate law with the corresponding original kernel-law iterate. The result
needs only a measurable state space, without a standard-Borel assumption.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset Preorder

namespace OptimizationDynamics

variable {S : Type*} [MeasurableSpace S] (K : Kernel S S) [IsMarkovKernel K]
  (μ : Measure S) [IsProbabilityMeasure μ]

/-- The actual sampled next-coordinate law is the original kernel applied to
the actual current-coordinate law. -/
theorem markovTrajectoryMeasure_marginal_succ (n : ℕ) :
    (markovTrajectoryMeasure K μ).map (fun ω ↦ ω (n + 1)) =
      K ∘ₘ (markovTrajectoryMeasure K μ).map (fun ω ↦ ω n) := by
  have heval : Measurable (fun h : Finset.Iic n → S ↦ h ⟨n, mem_Iic.mpr le_rfl⟩) :=
    measurable_pi_apply _
  have hprefix := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ : ℕ ↦ S) (κ := markovHistoryKernel K) (μ₀ := μ) (a := n)
  have hsnd := congrArg Measure.snd hprefix
  change Measure.snd ((markovTrajectoryMeasure K μ).map (frestrictLe n) ⊗ₘ
    markovHistoryKernel K n) =
      Measure.snd ((markovTrajectoryMeasure K μ).map
        (fun ω ↦ (frestrictLe n ω, ω (n + 1)))) at hsnd
  rw [Measure.snd_compProd, Measure.snd, Measure.map_map measurable_snd (by fun_prop)] at hsnd
  simp only [Function.comp_def] at hsnd
  rw [← hsnd, markovHistoryKernel,
    ← Kernel.comp_deterministic_eq_comap K heval, ← Measure.comp_assoc,
    Measure.deterministic_comp_eq_map, Measure.map_map heval
      (measurable_frestrictLe n)]
  rfl

variable (μ₀ : ProbabilityMeasure S)

/-- Every coordinate law of the constructed path is the actual original
kernel-law iterate. Native finite-prefix consistency supplies the recurrence. -/
@[folklore]
theorem markovTrajectoryMeasure_marginal_iterate (n : ℕ) :
    (markovTrajectoryMeasure K (μ₀ : Measure S)).map (fun ω ↦ ω n) =
      ((Kernel.probabilityPush K)^[n] μ₀ : Measure S) := by
  induction n with
  | zero => exact markovTrajectoryMeasure_initial K _
  | succ n ih =>
    rw [markovTrajectoryMeasure_marginal_succ, ih, iterate_succ_apply']
    rfl

/-- The native probability law of the actual sampled coordinate. -/
noncomputable def markovMarginal (n : ℕ) : ProbabilityMeasure S :=
  ⟨(markovTrajectoryMeasure K (μ₀ : Measure S)).map (fun ω ↦ ω n),
    inferInstance⟩

/-- The actual sampled marginal and native original kernel-law iteration agree. -/
theorem markovMarginal_eq_iterate (n : ℕ) :
    markovMarginal K μ₀ n = (Kernel.probabilityPush K)^[n] μ₀ :=
  Subtype.ext (markovTrajectoryMeasure_marginal_iterate K μ₀ n)

/-- Every sampled coordinate has the prescribed invariant initial probability. -/
theorem markovMarginal_stationary (hμ : K.Invariant (μ₀ : Measure S)) (n : ℕ) :
    markovMarginal K μ₀ n = μ₀ := by
  rw [markovMarginal_eq_iterate]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    exact Subtype.ext hμ

namespace ControlledMarkovProcess

variable {A : Type*} [MeasurableSpace A] (P : ControlledMarkovProcess S A)

/-- The actual stationary controlled path has exactly the coordinate laws of
the original policy-induced state kernel. -/
@[folklore]
theorem stationary_trajectory_marginal_iterate (π : Kernel S A) [IsMarkovKernel π] (n : ℕ) :
    (P.trajectoryMeasure (stationaryHistoryPolicy π) (μ₀ : Measure S)).map (fun ω ↦ ω n) =
      ((Kernel.probabilityPush (P.policyTransition π))^[n] μ₀ : Measure S) := by
  rw [P.trajectoryMeasure_stationaryHistoryPolicy]
  exact markovTrajectoryMeasure_marginal_iterate _ μ₀ n

end ControlledMarkovProcess

end OptimizationDynamics
