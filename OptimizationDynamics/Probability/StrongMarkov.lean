/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.ControlledProcess
import OptimizationDynamics.Foundations.Probability.Process.StoppingCondexp
import OptimizationDynamics.Foundations.Probability.Process.Filtration
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Foundations.Probability.Kernel.Trajectory

/-! # Strong Markov identities for actual kernel trajectories

The native Ionescu–Tulcea measure constructs the stationary Markov chain from its
original transition kernel. Deterministic conditional identities and the native
stopping-time sigma-algebra supply conditional laws at almost surely finite times.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Finset Preorder Set
open scoped Topology

namespace OptimizationDynamics

variable {S : Type*} [MeasurableSpace S]

/-- The original state kernel applied at the last state of a full history. -/
@[expose, folklore]
noncomputable def markovHistoryKernel (K : Kernel S S) (n : ℕ) : Kernel (Finset.Iic n → S) S :=
  K.comap (fun h ↦ h ⟨n, mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)

instance (K : Kernel S S) [IsMarkovKernel K] (n : ℕ) :
    IsMarkovKernel (markovHistoryKernel K n) := by
  unfold markovHistoryKernel
  infer_instance

/-- The actual chain law, constructed by the native Ionescu–Tulcea theorem. -/
@[expose, folklore]
noncomputable def markovTrajectoryMeasure (K : Kernel S S) [IsMarkovKernel K] (μ : Measure S) :
    Measure (ℕ → S) := Kernel.trajMeasure μ (markovHistoryKernel K)

instance (K : Kernel S S) [IsMarkovKernel K] (μ : Measure S) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (markovTrajectoryMeasure K μ) := by
  unfold markovTrajectoryMeasure
  infer_instance

/-- The actual initial marginal is exactly the prescribed probability law. -/
theorem markovTrajectoryMeasure_initial (K : Kernel S S) [IsMarkovKernel K] (μ : Measure S) :
    (markovTrajectoryMeasure K μ).map (fun ω ↦ ω 0) = μ :=
  Kernel.trajMeasure_map_eval_zero _ _

/-- The ordinary Markov operator on real test functions uses the original kernel. -/
@[expose, folklore]
noncomputable def markovOperator (K : Kernel S S) (g : S → ℝ) : S → ℝ :=
  fun x ↦ ∫ y, g y ∂K x

private lemma markovOperator_bound (K : Kernel S S) [IsMarkovKernel K]
    {g : S → ℝ} {M : ℝ} (hg : ∀ x, ‖g x‖ ≤ M) (x : S) :
    ‖markovOperator K g x‖ ≤ M := by
  simpa only [markovOperator, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := K x) (.of_forall hg))

private lemma measurable_random_eval {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → S} (hX : ∀ n, Measurable (X n)) {τ : Ω → WithTop ℕ}
    (hτ : Measurable τ) (k : ℕ) : Measurable (fun ω ↦ X ((τ ω).untopA + k) ω) := by
  have heval : Measurable (fun q : ℕ × Ω ↦ X (q.1 + k) q.2) :=
    measurable_from_prod_countable_right (fun n ↦ hX (n + k))
  have hindex : Measurable (fun ω ↦ (τ ω).untopA) :=
    (Measurable.of_discrete (f := fun t : WithTop ℕ ↦ t.untopA)).comp hτ
  exact heval.comp (hindex.prodMk measurable_id)

variable (K : Kernel S S) [IsMarkovKernel K] (μ : Measure S) [IsProbabilityMeasure μ]

private lemma bounded_eval_integrable {g : S → ℝ} (hg : StronglyMeasurable g) {M : ℝ}
    (hM : ∀ x, ‖g x‖ ≤ M) (n : ℕ) :
    Integrable (fun ω : ℕ → S ↦ g (ω n)) (markovTrajectoryMeasure K μ) :=
  Integrable.of_bound (hg.comp_measurable (measurable_pi_apply n)).aestronglyMeasurable M
    (.of_forall fun ω ↦ hM (ω n))

/-- Conditioning the actual chain's next state on its whole past gives the original
kernel's expectation at the current state. -/
@[folklore]
theorem markovTrajectoryMeasure_condExp_succ [StandardBorelSpace S] [Nonempty S]
    {g : S → ℝ} (hg : StronglyMeasurable g) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) (n : ℕ) :
    (markovTrajectoryMeasure K μ)[fun ω ↦ g (ω (n + 1)) | Filtration.piLE n]
      =ᵐ[markovTrajectoryMeasure K μ] fun ω ↦ markovOperator K g (ω n) := by
  have hc := Kernel.condDistrib_trajMeasure (X := fun _ : ℕ ↦ S)
    (μ₀ := μ) (κ := markovHistoryKernel K) (a := n)
  have hcomp := ae_of_ae_map (measurable_frestrictLe n).aemeasurable hc
  have hce := condExp_ae_eq_integral_condDistrib (μ := markovTrajectoryMeasure K μ)
    (measurable_frestrictLe n) (measurable_pi_apply (n + 1)).aemeasurable hg
    (bounded_eval_integrable K μ hg hM (n + 1))
  rw [Filtration.piLE_eq_comap_frestrictLe]
  filter_upwards [hce, hcomp] with ω hω hκ
  have hκ' : condDistrib (fun x : ℕ → S ↦ x (n + 1)) (frestrictLe n)
      (markovTrajectoryMeasure K μ) (frestrictLe n ω) =
        markovHistoryKernel K n (frestrictLe n ω) := hκ
  rw [hω, hκ']
  rfl

/-- The original kernel determines every finite future conditional expectation
of the actual chain, given the complete sampled history. -/
@[folklore]
theorem markovTrajectoryMeasure_condExp_add [StandardBorelSpace S] [Nonempty S]
    {g : S → ℝ} (hg : StronglyMeasurable g) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) (n k : ℕ) :
    (markovTrajectoryMeasure K μ)[fun ω ↦ g (ω (n + k)) | Filtration.piLE n]
      =ᵐ[markovTrajectoryMeasure K μ] fun ω ↦ ((markovOperator K)^[k] g) (ω n) := by
  induction k generalizing n g with
  | zero =>
    simpa only [Nat.add_zero, iterate_zero_apply, Function.comp_def] using
      (condExp_of_stronglyMeasurable (Filtration.piLE.le n)
        (hg.comp_measurable (Filtration.measurable_eval_piLE (le_refl n)))
        (bounded_eval_integrable K μ hg hM n)).eventuallyEq
  | succ k ih =>
    have hKg : StronglyMeasurable (markovOperator K g) := hg.integral_kernel
    have hMK : ∀ x, ‖markovOperator K g x‖ ≤ M := markovOperator_bound K hM
    have hnext := markovTrajectoryMeasure_condExp_succ K μ hg hM (n + k)
    have htower := condExp_condExp_of_le (μ := markovTrajectoryMeasure K μ)
      (f := fun ω ↦ g (ω ((n + k) + 1)))
      (Filtration.piLE.mono (Nat.le_add_right n k)) (Filtration.piLE.le (n + k))
    have hchain := htower.symm.trans
      ((condExp_congr_ae (m := Filtration.piLE n) hnext).trans
        (ih (n := n) (g := markovOperator K g) hKg hMK))
    simpa only [Nat.add_assoc, iterate_succ_apply] using hchain

/-- **Strong Markov property of the actual constructed discrete chain.** Original
transition kernel and initial probability law determine every bounded measurable
future test expectation conditional on the native stopping-time sigma-algebra.
The stopping time is almost surely finite and need not be bounded. -/
@[main_result, folklore]
theorem markov_chain_strong_markov [StandardBorelSpace S] [Nonempty S]
    {τ : (ℕ → S) → WithTop ℕ} (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) τ)
    (hfinite : ∀ᵐ ω ∂markovTrajectoryMeasure K μ, τ ω ≠ ⊤)
    {g : S → ℝ} (hg : StronglyMeasurable g) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) (k : ℕ) :
    (markovTrajectoryMeasure K μ)[stoppedValue (fun n ω ↦ g (ω (n + k))) τ |
        hτ.measurableSpace] =ᵐ[markovTrajectoryMeasure K μ]
      fun ω ↦ ((markovOperator K)^[k] g) (ω (τ ω).untopA) := by
  have hτm : Measurable τ := hτ.measurable.mono hτ.measurableSpace_le le_rfl
  have hsm : StronglyMeasurable (stoppedValue (fun n ω ↦ g (ω (n + k))) τ) := by
    change StronglyMeasurable (fun ω : ℕ → S ↦ g (ω ((τ ω).untopA + k)))
    exact hg.comp_measurable (measurable_random_eval
      (X := fun n (ω : ℕ → S) ↦ ω n) (fun n ↦ measurable_pi_apply n) hτm k)
  have hstop : Integrable (stoppedValue (fun n ω ↦ g (ω (n + k))) τ)
      (markovTrajectoryMeasure K μ) :=
    Integrable.of_bound hsm.aestronglyMeasurable M (.of_forall fun ω ↦ hM _)
  exact hτ.condExp_stoppedValue (μ := markovTrajectoryMeasure K μ)
    (Y := fun n ω ↦ g (ω (n + k)))
    (G := fun n ω ↦ ((markovOperator K)^[k] g) (ω n)) hfinite
    (fun n ↦ bounded_eval_integrable K μ hg hM (n + k)) hstop
    (fun n ↦ markovTrajectoryMeasure_condExp_add K μ hg hM n k)

namespace ControlledMarkovProcess

variable {A : Type*} [MeasurableSpace A] (P : ControlledMarkovProcess S A)

/-- A stationary randomized policy, expressed in the existing full-history interface. -/
@[expose, folklore]
noncomputable def stationaryHistoryPolicy (π : Kernel S A) (n : ℕ) :
    Kernel (History (S := S) n) A :=
  π.comap (fun h ↦ h ⟨n, mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)

instance (π : Kernel S A) [IsMarkovKernel π] (n : ℕ) :
    IsMarkovKernel (stationaryHistoryPolicy π n) := by
  unfold stationaryHistoryPolicy
  infer_instance

/-- The full-history transition of a stationary policy is the original induced
state kernel evaluated at the history's last state. -/
theorem historyTransition_stationaryHistoryPolicy (π : Kernel S A) [IsMarkovKernel π] (n : ℕ) :
    P.historyTransition (stationaryHistoryPolicy π) n =
      markovHistoryKernel (P.policyTransition π) n := by
  apply Kernel.ext
  intro h
  apply Measure.ext
  intro B hB
  rw [P.historyTransition_apply _ _ _ hB, markovHistoryKernel, Kernel.comap_apply,
    P.policyTransition_apply _ _ hB, stationaryHistoryPolicy, Kernel.comap_apply]

/-- The already constructed controlled trajectory law under a stationary policy
is the actual Markov-chain law of its induced state kernel. -/
theorem trajectoryMeasure_stationaryHistoryPolicy (π : Kernel S A) [IsMarkovKernel π]
    (ν : Measure S) :
    P.trajectoryMeasure (stationaryHistoryPolicy π) ν =
      markovTrajectoryMeasure (P.policyTransition π) ν := by
  unfold trajectoryMeasure markovTrajectoryMeasure
  congr 1
  funext n
  exact P.historyTransition_stationaryHistoryPolicy π n

/-- **Strong Markov property for actual stationary controlled trajectories.** The
original controlled kernel and stationary randomized policy derive the random-time
conditional expectation through their constructed trajectory probability. -/
@[main_result, folklore]
theorem stationary_policy_strong_markov [StandardBorelSpace S] [Nonempty S]
    (π : Kernel S A) [IsMarkovKernel π] (ν : Measure S) [IsProbabilityMeasure ν]
    {τ : (ℕ → S) → WithTop ℕ} (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) τ)
    (hfinite : ∀ᵐ ω ∂P.trajectoryMeasure (stationaryHistoryPolicy π) ν, τ ω ≠ ⊤)
    {g : S → ℝ} (hg : StronglyMeasurable g) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) (k : ℕ) :
    (P.trajectoryMeasure (stationaryHistoryPolicy π) ν)[
      stoppedValue (fun n ω ↦ g (ω (n + k))) τ | hτ.measurableSpace]
      =ᵐ[P.trajectoryMeasure (stationaryHistoryPolicy π) ν]
        fun ω ↦ ((markovOperator (P.policyTransition π))^[k] g) (ω (τ ω).untopA) := by
  rw [P.trajectoryMeasure_stationaryHistoryPolicy] at hfinite ⊢
  exact markov_chain_strong_markov (P.policyTransition π) ν hτ hfinite hg hM k

end ControlledMarkovProcess

end OptimizationDynamics
