/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.ProductMeasure
import OptimizationDynamics.Foundations.Probability.Kernel.Condexp
import Mathlib.Probability.ConditionalExpectation

/-!
# Conditional expectations along Ionescu–Tulcea trajectories: freezing the past

Let `traj κ a x₀` be the law of the trajectory of the kernels `κ n` started from the history `x₀`
up to time `a`. Given the history up to time `n ≥ a`, the coordinate `n + 1` has law
`κ n (history)`. So the conditional expectation, given the history `Filtration.piLE n`, of a
quantity `Φ (history up to n) (coordinate n + 1)` is computed by *freezing* the history and
integrating the fresh coordinate against `κ n (history)`.

## Main results

* `ProbabilityTheory.Kernel.lintegral_traj_comp_eval_succ`,
  `ProbabilityTheory.Kernel.integral_traj_comp_eval_succ`: under `traj κ n u` the coordinate
  `n + 1` has law `κ n u`.
* `ProbabilityTheory.Kernel.lintegral_traj_frestrictLe_eval_succ`,
  `ProbabilityTheory.Kernel.integral_traj_frestrictLe_eval_succ`: the freezing identity
  `∫ Φ (history y) (y (n + 1)) d(traj κ n u) = ∫ Φ u z d(κ n u)`.
* `ProbabilityTheory.Kernel.condExp_traj_frestrictLe_eval_succ`: the conditional expectation
  given `Filtration.piLE n` of `Φ (frestrictLe n y) (y (n + 1))` is
  `∫ Φ (frestrictLe n y) z d(κ n (frestrictLe n y))`.
* `ProbabilityTheory.Kernel.condExp_traj_comp_eval_succ`: in particular a function of the fresh
  coordinate alone has conditional expectation `∫ ψ d(κ n (frestrictLe n y))`.
* `ProbabilityTheory.condExp_infinitePi_comp_eval`: under a product measure `Measure.infinitePi P`,
  a function of a coordinate `j > k` has constant conditional expectation `∫ f d(P j)` given the
  history `Filtration.piLE k`.
-/

@[expose] public section

open MeasureTheory Finset Preorder
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
  {κ : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1))} [∀ n, IsMarkovKernel (κ n)]

omit [∀ n, MeasurableSpace (X n)] in
/-- Updating the history up to time `n` does not change the coordinate `n + 1`. -/
theorem updateFinset_Iic_apply_succ {n : ℕ} (y : Π m, X m) (u : Π i : Iic n, X i) :
    Function.updateFinset y (Iic n) u (n + 1) = y (n + 1) := by
  simp [Function.updateFinset_def]

/-- Under `traj κ n u` the coordinate `n + 1` has law `κ n u`. -/
theorem map_traj_apply_eval_succ {n : ℕ} (u : Π i : Iic n, X i) :
    (traj κ n u).map (fun y ↦ y (n + 1)) = κ n u := by
  rw [← Kernel.map_apply _ (measurable_pi_apply (n + 1)), map_traj_succ_self]

/-- Integrals of a function of the coordinate `n + 1` under `traj κ n u` are integrals against
`κ n u` (lower Lebesgue integral). -/
theorem lintegral_traj_comp_eval_succ {n : ℕ} (u : Π i : Iic n, X i) {ψ : X (n + 1) → ℝ≥0∞}
    (hψ : Measurable ψ) : ∫⁻ y, ψ (y (n + 1)) ∂traj κ n u = ∫⁻ z, ψ z ∂κ n u := by
  rw [← map_traj_apply_eval_succ u, MeasureTheory.lintegral_map hψ (measurable_pi_apply (n + 1))]

/-- Integrals of a function of the coordinate `n + 1` under `traj κ n u` are integrals against
`κ n u` (Bochner integral). -/
theorem integral_traj_comp_eval_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (u : Π i : Iic n, X i) {ψ : X (n + 1) → E} (hψ : AEStronglyMeasurable ψ (κ n u)) :
    ∫ y, ψ (y (n + 1)) ∂traj κ n u = ∫ z, ψ z ∂κ n u := by
  rw [← map_traj_apply_eval_succ (κ := κ) u] at hψ ⊢
  rw [MeasureTheory.integral_map (measurable_pi_apply (n + 1)).aemeasurable hψ]

/-- **The freezing identity** (lower Lebesgue integral): a quantity depending on the history up to
time `n` and on the fresh coordinate `n + 1` has, under `traj κ n u`, the integral obtained by
freezing the history at `u` and integrating the fresh coordinate against `κ n u`. -/
theorem lintegral_traj_frestrictLe_eval_succ {n : ℕ} (u : Π i : Iic n, X i)
    {Φ : (Π i : Iic n, X i) → X (n + 1) → ℝ≥0∞} (hΦ : Measurable (Function.uncurry Φ)) :
    ∫⁻ y, Φ (frestrictLe n y) (y (n + 1)) ∂traj κ n u = ∫⁻ z, Φ u z ∂κ n u := by
  have hm : Measurable fun y : Π m, X m ↦ Φ (frestrictLe n y) (y (n + 1)) :=
    hΦ.comp ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))
  rw [lintegral_traj u hm]
  simp only [frestrictLe_updateFinset, updateFinset_Iic_apply_succ]
  exact lintegral_traj_comp_eval_succ u (hΦ.comp measurable_prodMk_left)

/-- **The freezing identity** (Bochner integral): a quantity depending on the history up to time
`n` and on the fresh coordinate `n + 1` has, under `traj κ n u`, the integral obtained by freezing
the history at `u` and integrating the fresh coordinate against `κ n u`. -/
theorem integral_traj_frestrictLe_eval_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (u : Π i : Iic n, X i) {Φ : (Π i : Iic n, X i) → X (n + 1) → E}
    (hΦ : AEStronglyMeasurable (fun y ↦ Φ (frestrictLe n y) (y (n + 1))) (traj κ n u))
    (hΦu : AEStronglyMeasurable (Φ u) (κ n u)) :
    ∫ y, Φ (frestrictLe n y) (y (n + 1)) ∂traj κ n u = ∫ z, Φ u z ∂κ n u := by
  rw [integral_traj u hΦ]
  simp only [frestrictLe_updateFinset, updateFinset_Iic_apply_succ]
  exact integral_traj_comp_eval_succ u hΦu

/-- **Freezing the past.** For `a ≤ n` and an integrable quantity
`Φ (frestrictLe n y) (y (n + 1))` with `Φ` jointly strongly measurable, the conditional
expectation under `traj κ a x₀` given the history `Filtration.piLE n` is obtained by freezing the
history and integrating the fresh coordinate `n + 1` against its conditional law
`κ n (frestrictLe n y)`. -/
theorem condExp_traj_frestrictLe_eval_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a n : ℕ} (han : a ≤ n) {x₀ : Π i : Iic a, X i}
    {Φ : (Π i : Iic n, X i) → X (n + 1) → E} (hΦ : StronglyMeasurable (Function.uncurry Φ))
    (hint : Integrable (fun y ↦ Φ (frestrictLe n y) (y (n + 1))) (traj κ a x₀)) :
    (traj κ a x₀)[fun y ↦ Φ (frestrictLe n y) (y (n + 1)) | Filtration.piLE n] =ᵐ[traj κ a x₀]
      fun y ↦ ∫ z, Φ (frestrictLe n y) z ∂κ n (frestrictLe n y) := by
  have hm : StronglyMeasurable fun y : Π m, X m ↦ Φ (frestrictLe n y) (y (n + 1)) :=
    hΦ.comp_measurable ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))
  filter_upwards [condExp_traj han hint] with y hy
  rw [hy, integral_traj_frestrictLe_eval_succ _ hm.aestronglyMeasurable
    (hΦ.comp_measurable measurable_prodMk_left).aestronglyMeasurable]

/-- A function of the fresh coordinate `n + 1` alone has conditional expectation, given the
history `Filtration.piLE n` (`a ≤ n`), equal to its integral against the conditional law
`κ n (frestrictLe n y)`. -/
theorem condExp_traj_comp_eval_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a n : ℕ} (han : a ≤ n) {x₀ : Π i : Iic a, X i} {ψ : X (n + 1) → E}
    (hψ : StronglyMeasurable ψ) (hint : Integrable (fun y ↦ ψ (y (n + 1))) (traj κ a x₀)) :
    (traj κ a x₀)[fun y ↦ ψ (y (n + 1)) | Filtration.piLE n] =ᵐ[traj κ a x₀]
      fun y ↦ ∫ z, ψ z ∂κ n (frestrictLe n y) :=
  condExp_traj_frestrictLe_eval_succ (Φ := fun _ z ↦ ψ z) han
    (hψ.comp_measurable measurable_snd) hint

end ProbabilityTheory.Kernel

namespace ProbabilityTheory

section InfinitePi

variable {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)] (P : ∀ n, Measure (Y n))
  [∀ n, IsProbabilityMeasure (P n)]

/-- **Fresh coordinates of a product measure.** Under `Measure.infinitePi P`, a function `f` of a
coordinate `j > k` is independent of the history `Filtration.piLE k`, so its conditional expectation
given that history is the constant `∫ f d(P j)`. -/
theorem condExp_infinitePi_comp_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {k j : ℕ} (hkj : k < j) {f : Y j → E} (hf : StronglyMeasurable f) :
    (Measure.infinitePi P)[fun ω ↦ f (ω j) | Filtration.piLE k]
      =ᵐ[Measure.infinitePi P] fun _ ↦ ∫ y, f y ∂P j := by
  have hle₁ : MeasurableSpace.comap (fun ω : ∀ n, Y n ↦ ω j) inferInstance ≤
      MeasurableSpace.pi := (measurable_pi_apply j).comap_le
  have hind : Indep (MeasurableSpace.comap (fun ω : ∀ n, Y n ↦ ω j) inferInstance)
      (Filtration.piLE k) (Measure.infinitePi P) := by
    rw [Filtration.piLE_eq_comap_frestrictLe]
    exact (indepFun_frestrictLe_eval_infinitePi P hkj).symm
  have h := condExp_indep_eq hle₁ (Filtration.piLE.le k)
    (hf.comp_measurable (comap_measurable _)) hind
  have hint : ∫ ω, (f ∘ fun ω : ∀ n, Y n ↦ ω j) ω ∂Measure.infinitePi P = ∫ y, f y ∂P j := by
    rw [← Measure.infinitePi_map_eval P j, integral_map (measurable_pi_apply j).aemeasurable
      (by rw [Measure.infinitePi_map_eval]; exact hf.aestronglyMeasurable)]
    rfl
  rw [hint] at h
  exact h

end InfinitePi

end ProbabilityTheory
