/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Process.Filtration

/-!
# Martingale differences from dual pairings

In stochastic first-order methods the error `ξ` of an oracle call is a random dual vector which is
conditionally centered given the information `m` available when the query point was chosen. Its
pairing `ξ (d)` with any `m`-measurable random vector `d` is then conditionally centered as well:
`μ[ξ (d) | m] = (μ[ξ | m]) (d) = 0`. Such pairings are the martingale differences of the
stochastic analysis.

## Main definitions

* `OptimizationDynamics.shiftFiltration ℱ` is the filtration `n ↦ ℱ (n + 1)`. A process whose `n`-th
  term is `ℱ (n + 1)`-measurable and centered given `ℱ n` is adapted to it.

## Main results

* `OptimizationDynamics.aestronglyMeasurable_apply` and
  `OptimizationDynamics.stronglyMeasurable_apply` give measurability of random pairings.
* `OptimizationDynamics.integrable_apply_of_integrable_norm_mul`,
  `OptimizationDynamics.integrable_apply_of_memLp_two`, and
  `OptimizationDynamics.integrable_apply_of_norm_le` give integrability of random pairings
  (Hölder, or a bounded test vector).
* `OptimizationDynamics.condExp_apply_eq_zero` gives conditional centering of the pairing of a
  conditionally centered dual vector with a predictable vector.
  `OptimizationDynamics.integral_apply_eq_zero` shows that the pairing has mean zero.
* `OptimizationDynamics.integral_le_of_condExp_le`: conditional moment bounds integrate.
* `OptimizationDynamics.integrable_apply_and_integrable_norm_sq_of_ae_norm_le` shows that almost
  surely bounded noise in `ι → ℝ` has integrable coordinates and an integrable squared sup norm.
-/

@[expose] public section

open MeasureTheory

namespace OptimizationDynamics

/-- The *shifted filtration* `n ↦ ℱ (n + 1)`. -/
def shiftFiltration {Ω : Type*} {m : MeasurableSpace Ω} (ℱ : Filtration ℕ m) : Filtration ℕ m where
  seq n := ℱ (n + 1)
  mono' _ _ hij := ℱ.mono (Nat.succ_le_succ hij)
  le' n := ℱ.le (n + 1)

@[simp]
theorem shiftFiltration_apply {Ω : Type*} {m : MeasurableSpace Ω} (ℱ : Filtration ℕ m) (n : ℕ) :
    shiftFiltration ℱ n = ℱ (n + 1) := rfl

section BoundedNoise

variable {ι : Type*} [Fintype ι] {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Almost surely bounded, almost everywhere strongly measurable noise has integrable coordinates
and an integrable squared sup norm. -/
theorem integrable_apply_and_integrable_norm_sq_of_ae_norm_le [IsFiniteMeasure μ]
    {Z : Ω → ι → ℝ} (hZ : AEStronglyMeasurable Z μ) {σ : ℝ} (hb : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ σ) :
    (∀ i, Integrable (fun ω ↦ Z ω i) μ) ∧ Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ := by
  refine ⟨fun i ↦ Integrable.of_bound ((continuous_apply i).comp_aestronglyMeasurable hZ) σ ?_,
    Integrable.of_bound (hZ.norm.pow 2) (σ ^ 2) ?_⟩
  · filter_upwards [hb] with ω hω
    exact (norm_le_pi_norm (Z ω) i).trans hω
  · filter_upwards [hb] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) hω 2

end BoundedNoise

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m mΩ : MeasurableSpace Ω}
  {μ : Measure Ω} {ξ : Ω → StrongDual ℝ E} {d : Ω → E}

/-- The evaluation map `(ℓ, v) ↦ ℓ v` as a continuous bilinear map. -/
private noncomputable abbrev evalCLM : StrongDual ℝ E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ : E →L[ℝ] StrongDual ℝ E →L[ℝ] ℝ).flip

/-- A random pairing of measurable random vectors is measurable. -/
theorem stronglyMeasurable_apply (hξ : StronglyMeasurable[m] ξ) (hd : StronglyMeasurable[m] d) :
    StronglyMeasurable[m] fun ω ↦ ξ ω (d ω) :=
  (evalCLM (E := E)).continuous₂.comp_stronglyMeasurable (hξ.prodMk hd)

/-- A random pairing of almost everywhere strongly measurable random vectors is almost everywhere
strongly measurable. -/
theorem aestronglyMeasurable_apply (hξ : AEStronglyMeasurable ξ μ) (hd : AEStronglyMeasurable d μ) :
    AEStronglyMeasurable (fun ω ↦ ξ ω (d ω)) μ :=
  (evalCLM (E := E)).continuous₂.comp_aestronglyMeasurable₂ hξ hd

/-- A random pairing is integrable if it is measurable and `‖ξ‖ ‖d‖` is integrable. -/
theorem integrable_apply_of_integrable_norm_mul
    (hmeas : AEStronglyMeasurable (fun ω ↦ ξ ω (d ω)) μ)
    (h : Integrable (fun ω ↦ ‖ξ ω‖ * ‖d ω‖) μ) : Integrable (fun ω ↦ ξ ω (d ω)) μ :=
  h.mono' hmeas (ae_of_all μ fun ω ↦ (ξ ω).le_opNorm (d ω))

/-- **Hölder for random pairings**: square-integrable dual vectors and vectors have an integrable
pairing. -/
theorem integrable_apply_of_memLp_two (hξ : MemLp ξ 2 μ) (hd : MemLp d 2 μ) :
    Integrable (fun ω ↦ ξ ω (d ω)) μ :=
  integrable_apply_of_integrable_norm_mul
    (aestronglyMeasurable_apply hξ.aestronglyMeasurable hd.aestronglyMeasurable)
    (hξ.norm.integrable_mul hd.norm)

/-- An integrable dual vector has an integrable pairing with a bounded measurable vector. -/
theorem integrable_apply_of_norm_le (hξ : Integrable ξ μ) (hd : AEStronglyMeasurable d μ) {R : ℝ}
    (hR : ∀ᵐ ω ∂μ, ‖d ω‖ ≤ R) : Integrable (fun ω ↦ ξ ω (d ω)) μ := by
  refine integrable_apply_of_integrable_norm_mul
    (aestronglyMeasurable_apply hξ.aestronglyMeasurable hd) ?_
  refine (hξ.norm.mul_const R).mono' (hξ.norm.aestronglyMeasurable.mul hd.norm) ?_
  filter_upwards [hR] with ω hω
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hω (norm_nonneg _)

/-- **Predictable pairings of centered noise are centered.** If `d` is `m`-measurable, `ξ` is
integrable with `μ[ξ | m] = 0` and the pairing `ξ (d)` is integrable, then
`μ[ξ (d) | m] = 0`. -/
theorem condExp_apply_eq_zero (hd : StronglyMeasurable[m] d)
    (hpair : Integrable (fun ω ↦ ξ ω (d ω)) μ) (hξ : Integrable ξ μ)
    (hc : μ[ξ | m] =ᵐ[μ] 0) : μ[fun ω ↦ ξ ω (d ω) | m] =ᵐ[μ] 0 := by
  have hpull := condExp_bilin_of_stronglyMeasurable_right (μ := μ) (m := m) (evalCLM (E := E)) hd
    hpair hξ
  refine hpull.trans ?_
  filter_upwards [hc] with ω hω
  simp [hω]

/-- **Predictable pairings of centered noise have mean zero.** -/
theorem integral_apply_eq_zero [IsFiniteMeasure μ] (hm : m ≤ mΩ) (hd : StronglyMeasurable[m] d)
    (hpair : Integrable (fun ω ↦ ξ ω (d ω)) μ) (hξ : Integrable ξ μ)
    (hc : μ[ξ | m] =ᵐ[μ] 0) : ∫ ω, ξ ω (d ω) ∂μ = 0 := by
  rw [← integral_condExp hm, integral_congr_ae (condExp_apply_eq_zero hd hpair hξ hc)]
  simp

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **Conditional moment bounds integrate.** If `μ[f | m] ≤ c` almost everywhere for a probability
measure `μ` and `m ≤ mΩ`, then `∫ f ≤ c`. -/
theorem integral_le_of_condExp_le [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {f : Ω → ℝ} {c : ℝ}
    (h : μ[f | m] ≤ᵐ[μ] fun _ ↦ c) : ∫ ω, f ω ∂μ ≤ c := by
  rw [← integral_condExp hm]
  simpa using integral_mono_ae integrable_condExp (integrable_const c) h

end OptimizationDynamics
