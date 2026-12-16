/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Dynamics.Ergodic.Conservative -- shake: keep
public import Mathlib.Dynamics.Flow
import OptimizationDynamics.Meta.Provenance

/-! # Poincaré recurrence for standard flows and semiflows

The pinned measurable and topological recurrence theorems are reused directly.
The conservative-system import deliberately reexports the native discrete-time API.
Finite invariant-measure data prove conservativeness. Evaluation at natural multiples
of one positive time step then gives returns at unbounded real or nonnegative times.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

/-- Iteration of one time map is evaluation at the corresponding natural multiple of time. -/
@[folklore]
theorem Flow.iterate_apply_eq_nsmul {τ X : Type*} [TopologicalSpace τ] [TopologicalSpace X]
    [AddMonoid τ] (φ : Flow τ X) (h : τ) (n : ℕ) (x : X) :
    (φ h)^[n] x = φ (n • h) x := by
  induction n generalizing x with
  | zero => simp [Flow.map_zero_apply]
  | succ n ih => rw [Function.iterate_succ_apply, ih, succ_nsmul, φ.map_add]

/-- A finite invariant measure gives infinitely many sampled returns to every null-measurable
set, almost everywhere on that set. This differs from [kudryashov2021] by deriving
conservativeness from the original finite-measure data and using standard flow times. -/
@[cite kudryashov2021 "Conservative.ae_mem_imp_frequently_image_mem" (relation := adapted)]
theorem Flow.poincare_set_sampled {τ X : Type*} [TopologicalSpace τ] [TopologicalSpace X]
    [AddMonoid τ] [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (φ : Flow τ X) (h : τ) (hp : MeasurePreserving (φ h) μ μ)
    {s : Set X} (hs : NullMeasurableSet s μ) :
    ∀ᵐ x ∂μ, x ∈ s → ∃ᶠ n : ℕ in atTop, φ (n • h) x ∈ s := by
  simpa only [φ.iterate_apply_eq_nsmul] using hp.conservative.ae_mem_imp_frequently_image_mem hs

/-- Almost every point returns to all its neighborhoods at infinitely many sampled times.
This differs from [kudryashov2021] by applying its finite-measure criterion to a standard
flow's time map and rewriting iterates as actual sampled times. -/
@[cite kudryashov2021 "Conservative.ae_frequently_mem_of_mem_nhds" (relation := adapted)]
theorem Flow.poincare_neighborhood_sampled {τ X : Type*} [TopologicalSpace τ]
    [TopologicalSpace X] [SecondCountableTopology X] [AddMonoid τ] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (φ : Flow τ X) (h : τ) (hp : MeasurePreserving (φ h) μ μ) :
    ∀ᵐ x ∂μ, ∀ s ∈ 𝓝 x, ∃ᶠ n : ℕ in atTop, φ (n • h) x ∈ s := by
  simpa only [φ.iterate_apply_eq_nsmul] using hp.conservative.ae_frequently_mem_of_mem_nhds

/-- **Poincaré recurrence for real-time flows.** One positive time map preserving a finite
measure gives almost everywhere simultaneous neighborhood returns at unbounded real times.
This differs from [kudryashov2021] by lifting sampled recurrence to the real-time filter;
no recurrence certificate is supplied. -/
@[main_result, cite kudryashov2021 "Topological Poincare recurrence" (relation := adapted)]
theorem Flow.poincare_recurrence {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (φ : Flow ℝ X) {h : ℝ} (hh : 0 < h)
    (hp : MeasurePreserving (φ h) μ μ) :
    ∀ᵐ x ∂μ, ∀ s ∈ 𝓝 x, ∃ᶠ t : ℝ in atTop, φ t x ∈ s := by
  filter_upwards [φ.poincare_neighborhood_sampled h hp] with x hx
  intro s hs
  have hn : ∃ᶠ n : ℕ in atTop, φ ((n : ℝ) * h) x ∈ s := by
    simpa only [nsmul_eq_mul] using hx s hs
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) * h) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hh
  by_contra hnot
  exact hn (ht.eventually (not_frequently.mp hnot))

/-- Finite invariant-measure data give real-time returns to null-measurable sets without
countability assumptions on the state topology. This differs from [kudryashov2021] by
transporting sampled set recurrence to unbounded real times. -/
@[main_result, cite kudryashov2021 "Measurable Poincare recurrence" (relation := adapted)]
theorem Flow.poincare_set_recurrence {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (φ : Flow ℝ X) {h : ℝ} (hh : 0 < h)
    (hp : MeasurePreserving (φ h) μ μ) {s : Set X} (hs : NullMeasurableSet s μ) :
    ∀ᵐ x ∂μ, x ∈ s → ∃ᶠ t : ℝ in atTop, φ t x ∈ s := by
  filter_upwards [φ.poincare_set_sampled h hp hs] with x hx
  intro hxs
  have hn : ∃ᶠ n : ℕ in atTop, φ ((n : ℝ) * h) x ∈ s := by
    simpa only [nsmul_eq_mul] using hx hxs
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) * h) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hh
  by_contra hnot
  exact hn (ht.eventually (not_frequently.mp hnot))

/-- **Poincaré recurrence for nonnegative-time semiflows.** Finite invariant-measure data
at one positive step give simultaneous neighborhood returns at unbounded nonnegative times.
This differs from [kudryashov2021] by expressing its recurrence for the existing standard
semiflow type and transporting the sampled times to the nonnegative-time filter. -/
@[main_result, cite kudryashov2021 "Topological Poincare recurrence" (relation := adapted)]
theorem Flow.poincare_recurrence_nnreal {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (φ : Flow NNReal X) {h : NNReal} (hh : 0 < h)
    (hp : MeasurePreserving (φ h) μ μ) :
    ∀ᵐ x ∂μ, ∀ s ∈ 𝓝 x, ∃ᶠ t : NNReal in atTop, φ t x ∈ s := by
  filter_upwards [φ.poincare_neighborhood_sampled h hp] with x hx
  intro s hs
  have hn : ∃ᶠ n : ℕ in atTop, φ ((n : NNReal) * h) x ∈ s := by
    simpa only [nsmul_eq_mul] using hx s hs
  have ht : Tendsto (fun n : ℕ ↦ (n : NNReal) * h) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hh
  by_contra hnot
  exact hn (ht.eventually (not_frequently.mp hnot))

/-- **Constructed recurrent-point existence.** A nonzero finite invariant measure supplies
a point with returns to every neighborhood at unbounded real times. This differs from
[kudryashov2021] by deriving the actual point from its almost everywhere recurrence theorem
for a standard flow and the original invariant-measure data. -/
@[main_result, cite kudryashov2021 "Topological Poincare recurrence" (relation := adapted)]
theorem Flow.exists_poincare_recurrent_point {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ] (φ : Flow ℝ X) {h : ℝ} (hh : 0 < h)
    (hp : MeasurePreserving (φ h) μ μ) :
    ∃ x, ∀ s ∈ 𝓝 x, ∃ᶠ t : ℝ in atTop, φ t x ∈ s :=
  (φ.poincare_recurrence hh hp).exists

/-- A point selected from proved Poincaré existence. This differs from [kudryashov2021]
by exposing the chosen point and its specification from public proved existence;
a recurrent point is not an input. -/
@[expose, cite kudryashov2021 "Topological Poincare recurrence" (relation := adapted)]
noncomputable def Flow.poincareRecurrentPoint {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ] (φ : Flow ℝ X) {h : ℝ} (hh : 0 < h)
    (hp : MeasurePreserving (φ h) μ μ) : X :=
  (φ.exists_poincare_recurrent_point hh hp).choose

/-- The selected point returns to every neighborhood at unbounded real times. -/
theorem Flow.poincareRecurrentPoint_spec {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ] (φ : Flow ℝ X) {h : ℝ} (hh : 0 < h)
    (hp : MeasurePreserving (φ h) μ μ) :
    ∀ s ∈ 𝓝 (φ.poincareRecurrentPoint hh hp), ∃ᶠ t : ℝ in atTop,
      φ t (φ.poincareRecurrentPoint hh hp) ∈ s :=
  (φ.exists_poincare_recurrent_point hh hp).choose_spec
