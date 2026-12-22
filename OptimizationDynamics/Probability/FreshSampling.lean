/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import OptimizationDynamics.Foundations.Probability.Kernel.CondexpEval

/-!
# Fresh sampling: i.i.d. streams as Ionescu–Tulcea trajectories

A stochastic algorithm that draws, at every round, a fresh sample from a fixed law `P`,
independently of everything observed so far, is modelled on the path space `ℕ → X` by the
trajectory law `freshPath P x₀` of the constant kernels `Kernel.const _ P`, started from the
initial history `x₀` (coordinate `0`). Round `n` consumes the sample `ω (n + 1)`, and the history
observed before it is `Filtration.piLE n`.

The fresh sample is independent of the past, so conditioning on the history amounts to freezing
the history and integrating the fresh sample against `P`
(`OptimizationDynamics.condExp_freshPath_frestrictLe_eval_succ`). In particular a centered fresh
sample is a martingale difference, whatever the (measurable) way in which the algorithm uses the
history to decide where to sample.

The product measure `Measure.infinitePi` describes the stream with a random initial sample.
`OptimizationDynamics.Probability.FreshSamplingProduct` relates it to `freshPath` by mixing over the
initial sample. The general mathlib construction `Kernel.traj` also permits kernels that depend
on the history.

## Main definitions

* `OptimizationDynamics.freshPath P x₀`: the law of an i.i.d. stream of samples of law `P`.

## Main results

* `OptimizationDynamics.freshPath_map_eval_succ`: every fresh sample has law `P`.
* `OptimizationDynamics.condExp_freshPath_frestrictLe_eval_succ`: the conditional expectation, given
  the history up to `n`, of `Φ (history) (ω (n + 1))` is `∫ Φ (history) z dP(z)`.
* `OptimizationDynamics.condExp_freshPath_comp_eval_succ`: a function of the fresh sample alone has
  constant conditional expectation `∫ ψ dP`.
* `OptimizationDynamics.integrable_freshPath_of_integral_le`,
  `OptimizationDynamics.condExp_freshPath_le_of_integral_le`,
  `OptimizationDynamics.integral_freshPath_le_of_integral_le`: a nonnegative quantity whose integral
  over the fresh sample is at most `c` for every frozen history is integrable, and its conditional
  expectation and expectation are at most `c`.

## References

* [kallenberg2021] for the Ionescu–Tulcea extension theorem. The construction uses mathlib's
  `ProbabilityTheory.Kernel.traj`, formalized by Etienne Marion.
* [cohn2013] for the product-measure case.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal

namespace OptimizationDynamics

variable {X : Type*} [MeasurableSpace X]

/-! ### The fresh-sample path law -/

variable (P : Measure X) [IsProbabilityMeasure P]

/-- The law of an **i.i.d. stream of fresh samples** of law `P` on the path space `ℕ → X`: the
Ionescu–Tulcea trajectory of the constant kernels `Kernel.const _ P`, started from the history
`x₀` at time `0`. Under it, `ω (n + 1)` has law `P` and is independent of `ω 0, …, ω n`. -/
noncomputable def freshPath (x₀ : Π _ : Iic 0, X) : Measure (ℕ → X) :=
  Kernel.traj (X := fun _ : ℕ ↦ X) (fun _ ↦ Kernel.const _ P) 0 x₀

instance (x₀ : Π _ : Iic 0, X) : IsProbabilityMeasure (freshPath P x₀) := by
  unfold freshPath
  infer_instance

variable {P} {x₀ : Π _ : Iic 0, X}

/-- **Every fresh sample has law `P`**: the law of `ω (n + 1)` under `freshPath P x₀` is `P`. -/
theorem freshPath_map_eval_succ (n : ℕ) : (freshPath P x₀).map (fun ω ↦ ω (n + 1)) = P := by
  unfold freshPath
  rw [← Kernel.traj_comp_partialTraj (Nat.zero_le n), Kernel.comp_apply,
    Measure.map_comp _ _ (measurable_pi_apply (n + 1)), Kernel.map_traj_succ_self,
    Measure.const_comp, measure_univ, one_smul]

/-- Integrals of a function of a fresh sample are integrals against `P`. -/
theorem integral_freshPath_comp_eval_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) {ψ : X → E} (hψ : AEStronglyMeasurable ψ P) :
    ∫ ω, ψ (ω (n + 1)) ∂freshPath P x₀ = ∫ z, ψ z ∂P := by
  have hmap := freshPath_map_eval_succ (P := P) (x₀ := x₀) n
  rw [← hmap] at hψ
  conv_rhs => rw [← hmap]
  rw [integral_map (measurable_pi_apply (n + 1)).aemeasurable hψ]

/-- A function of a fresh sample is integrable iff it is integrable against `P`. -/
theorem integrable_freshPath_comp_eval_succ_iff {E : Type*} [NormedAddCommGroup E] (n : ℕ)
    {ψ : X → E} (hψ : AEStronglyMeasurable ψ P) :
    Integrable (fun ω ↦ ψ (ω (n + 1))) (freshPath P x₀) ↔ Integrable ψ P := by
  have hmap := freshPath_map_eval_succ (P := P) (x₀ := x₀) n
  rw [← hmap] at hψ
  conv_rhs => rw [← hmap]
  exact (integrable_map_measure hψ (measurable_pi_apply (n + 1)).aemeasurable).symm

/-- **Freezing the past.** Given the history up to time `n`, the conditional expectation of an
integrable quantity `Φ (frestrictLe n ω) (ω (n + 1))` (with `Φ` jointly strongly measurable) is
obtained by freezing the history and integrating the fresh sample against `P`. -/
theorem condExp_freshPath_frestrictLe_eval_succ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {n : ℕ} {Φ : (Π _ : Iic n, X) → X → E}
    (hΦ : StronglyMeasurable (Function.uncurry Φ))
    (hint : Integrable (fun ω ↦ Φ (frestrictLe n ω) (ω (n + 1))) (freshPath P x₀)) :
    (freshPath P x₀)[fun ω ↦ Φ (frestrictLe n ω) (ω (n + 1)) | Filtration.piLE n]
      =ᵐ[freshPath P x₀] fun ω ↦ ∫ z, Φ (frestrictLe n ω) z ∂P :=
  Kernel.condExp_traj_frestrictLe_eval_succ (X := fun _ : ℕ ↦ X)
    (κ := fun _ ↦ Kernel.const _ P) (Nat.zero_le n) hΦ hint

/-- A function of the fresh sample `ω (n + 1)` alone has constant conditional expectation
`∫ ψ dP` given the history up to time `n`. In particular a centered fresh sample is a martingale
difference. -/
theorem condExp_freshPath_comp_eval_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ} {ψ : X → E} (hψ : StronglyMeasurable ψ) (hint : Integrable ψ P) :
    (freshPath P x₀)[fun ω ↦ ψ (ω (n + 1)) | Filtration.piLE n]
      =ᵐ[freshPath P x₀] fun _ ↦ ∫ z, ψ z ∂P :=
  condExp_freshPath_frestrictLe_eval_succ (Φ := fun _ z ↦ ψ z) (hψ.comp_measurable measurable_snd)
    ((integrable_freshPath_comp_eval_succ_iff n hψ.aestronglyMeasurable).2 hint)

/-! ### Nonnegative quantities with a uniform frozen bound -/

section Bound

variable {n : ℕ} {Φ : (Π _ : Iic n, X) → X → ℝ} {c : ℝ}

/-- A nonnegative quantity `Φ (history) (fresh sample)` whose integral over the fresh sample is at
most `c` for every frozen history has lower integral at most `ofReal c` along the stream. -/
theorem lintegral_freshPath_le_of_integral_le (hΦ : Measurable (Function.uncurry Φ))
    (hnonneg : ∀ u z, 0 ≤ Φ u z) (hint : ∀ u, Integrable (Φ u) P)
    (hbound : ∀ u, ∫ z, Φ u z ∂P ≤ c) :
    ∫⁻ ω, ENNReal.ofReal (Φ (frestrictLe n ω) (ω (n + 1))) ∂freshPath P x₀ ≤
      ENNReal.ofReal c := by
  unfold freshPath
  have hm : Measurable fun ω : ℕ → X ↦ ENNReal.ofReal (Φ (frestrictLe n ω) (ω (n + 1))) :=
    ENNReal.measurable_ofReal.comp
      (hΦ.comp (f := fun ω : ℕ → X ↦ (frestrictLe n ω, ω (n + 1)))
        ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))))
  rw [← Kernel.traj_comp_partialTraj (Nat.zero_le n), Kernel.comp_apply,
    Measure.lintegral_bind (Kernel.aemeasurable _) hm.aemeasurable]
  refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal c) fun u ↦ ?_).trans_eq ?_
  swap
  · rw [lintegral_const, measure_univ, mul_one]
  rw [Kernel.lintegral_traj_frestrictLe_eval_succ (X := fun _ : ℕ ↦ X) u
      (Φ := fun u z ↦ ENNReal.ofReal (Φ u z)) (ENNReal.measurable_ofReal.comp hΦ),
    Kernel.const_apply, ← ofReal_integral_eq_lintegral_ofReal (hint u)
      (ae_of_all _ (hnonneg u))]
  exact ENNReal.ofReal_le_ofReal (hbound u)

/-- A nonnegative quantity `Φ (history) (fresh sample)` whose integral over the fresh sample is
bounded uniformly in the frozen history is integrable along the stream. -/
theorem integrable_freshPath_of_integral_le (hΦ : Measurable (Function.uncurry Φ))
    (hnonneg : ∀ u z, 0 ≤ Φ u z) (hint : ∀ u, Integrable (Φ u) P)
    (hbound : ∀ u, ∫ z, Φ u z ∂P ≤ c) :
    Integrable (fun ω ↦ Φ (frestrictLe n ω) (ω (n + 1))) (freshPath P x₀) := by
  have hm : Measurable fun ω : ℕ → X ↦ Φ (frestrictLe n ω) (ω (n + 1)) :=
    hΦ.comp (f := fun ω : ℕ → X ↦ (frestrictLe n ω, ω (n + 1)))
      ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ hnonneg _ _)]
  exact (lintegral_freshPath_le_of_integral_le hΦ hnonneg hint hbound).trans_lt
    ENNReal.ofReal_lt_top

/-- **Conditional envelope.** A nonnegative quantity `Φ (history) (fresh sample)` whose integral
over the fresh sample is at most `c` for every frozen history has conditional expectation at most
`c` given the history. -/
theorem condExp_freshPath_le_of_integral_le (hΦ : Measurable (Function.uncurry Φ))
    (hnonneg : ∀ u z, 0 ≤ Φ u z) (hint : ∀ u, Integrable (Φ u) P)
    (hbound : ∀ u, ∫ z, Φ u z ∂P ≤ c) :
    (freshPath P x₀)[fun ω ↦ Φ (frestrictLe n ω) (ω (n + 1)) | Filtration.piLE n]
      ≤ᵐ[freshPath P x₀] fun _ ↦ c := by
  filter_upwards [condExp_freshPath_frestrictLe_eval_succ hΦ.stronglyMeasurable
    (integrable_freshPath_of_integral_le hΦ hnonneg hint hbound)] with ω hω
  rw [hω]
  exact hbound _

/-- A nonnegative quantity `Φ (history) (fresh sample)` whose integral over the fresh sample is at
most `c` for every frozen history has expectation at most `c` along the stream. -/
theorem integral_freshPath_le_of_integral_le (hΦ : Measurable (Function.uncurry Φ))
    (hnonneg : ∀ u z, 0 ≤ Φ u z) (hint : ∀ u, Integrable (Φ u) P)
    (hbound : ∀ u, ∫ z, Φ u z ∂P ≤ c) :
    ∫ ω, Φ (frestrictLe n ω) (ω (n + 1)) ∂freshPath P x₀ ≤ c := by
  rw [← integral_condExp (Filtration.piLE.le n)]
  refine (integral_mono_ae integrable_condExp (integrable_const c)
    (condExp_freshPath_le_of_integral_le hΦ hnonneg hint hbound)).trans_eq ?_
  simp

end Bound

end OptimizationDynamics
