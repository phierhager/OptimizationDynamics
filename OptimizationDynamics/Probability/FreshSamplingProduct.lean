/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.FreshSampling
public import Mathlib.Probability.ProductMeasure
import OptimizationDynamics.Foundations.Probability.Process.Filtration

/-!
# Fresh samples: martingale differences and the product model

Two consequences of the fresh-sampling model `freshPath P x₀` (an i.i.d. stream of law `P` as an
Ionescu–Tulcea trajectory):

* a bounded centered function of the fresh sample of round `n`, multiplied by a factor that is
  measurable for the history up to `n`, has conditional mean zero
  (`condExp_freshPath_mul_eval_succ_eq_zero`): fresh noise against a predictable test function is
  a martingale difference;
* the product model `Measure.infinitePi (fun _ ↦ P)` is the mixture of the trajectory models over
  the initial sample, `infinitePi P = (pi P).bind (freshPath P)` (`infinitePi_eq_bind_freshPath`),
  so an almost-sure property that holds under `freshPath P x₀` for every `x₀` holds under the
  product law (`ae_infinitePi_of_forall_ae_freshPath`). Statements proved in the trajectory model
  therefore transfer to the product model used elsewhere in the library.

## Main results

* `measurable_eval_piLE_comp`: the sample of round `n` is measurable for the history up to `n + 1`.
* `condExp_freshPath_mul_eval_succ_eq_zero`: fresh centered samples are martingale differences.
* `infinitePi_eq_bind_freshPath`, `ae_infinitePi_of_forall_ae_freshPath`: the bridge to the product
  model.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace OptimizationDynamics

section Fresh

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
  {x₀ : Π _ : Iic 0, X}

/-- The sample `ω (n + 1)` of round `n` is measurable for the history up to time `n + 1`. -/
theorem measurable_eval_piLE_comp {Y : Type*} [MeasurableSpace Y] {s : X → Y}
    (hs : Measurable s) (n : ℕ) :
    Measurable[Filtration.piLE (n + 1)] fun ω : ℕ → X ↦ s (ω (n + 1)) :=
  hs.comp (Filtration.measurable_eval_piLE (X := fun _ : ℕ ↦ X) le_rfl)

/-- **A centered fresh sample times a predictable factor is a martingale difference.** If `s` is a
bounded centered function of the fresh sample and `g` is measurable for the history up to time
`n`, then `E[g · s (ω (n + 1)) | history up to n] = 0`. -/
theorem condExp_freshPath_mul_eval_succ_eq_zero {s : X → ℝ} (hs : Measurable s) {C : ℝ}
    (hsC : ∀ z, |s z| ≤ C) (hs0 : ∫ z, s z ∂P = 0) {n : ℕ} {g : (ℕ → X) → ℝ}
    (hg : StronglyMeasurable[Filtration.piLE n] g)
    (hint : Integrable (fun ω ↦ g ω * s (ω (n + 1))) (freshPath P x₀)) :
    (freshPath P x₀)[fun ω ↦ g ω * s (ω (n + 1)) | Filtration.piLE n]
      =ᵐ[freshPath P x₀] 0 := by
  have hsint : Integrable (fun ω : ℕ → X ↦ s (ω (n + 1))) (freshPath P x₀) :=
    (integrable_const C).mono' (hs.comp (measurable_pi_apply (n + 1))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hsC (ω (n + 1)))
  have hpull := condExp_mul_of_stronglyMeasurable_left hg hint hsint
  have hzero := condExp_freshPath_comp_eval_succ (P := P) (x₀ := x₀) (n := n)
    hs.stronglyMeasurable ((integrable_const (μ := P) C).mono' hs.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hsC z))
  filter_upwards [hpull, hzero] with ω h₁ h₂
  change (freshPath P x₀)[g * fun ω ↦ s (ω (n + 1)) | Filtration.piLE n] ω = 0
  rw [h₁, Pi.mul_apply, h₂, hs0, mul_zero]

end Fresh

variable {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]

/-- **The product model is the mixture of the trajectory models**: the i.i.d. product law on
`ℕ → X` is the `freshPath` law averaged over the initial sample `x₀ ∼ P`. -/
theorem infinitePi_eq_bind_freshPath :
    Measure.infinitePi (fun _ : ℕ ↦ P) =
      (Measure.pi fun _ : Iic 0 ↦ P).bind fun x₀ ↦ freshPath P x₀ := by
  rw [(Measure.isProjectiveLimit_infinitePi _).unique
    (Measure.isProjectiveLimit_infinitePiNat (X := fun _ : ℕ ↦ X) (fun _ ↦ P))]
  rfl

variable {P} in
/-- **Transfer to the product model**: a measurable property that holds almost surely under
`freshPath P x₀` for every initial history `x₀` holds almost surely under the product law
`Measure.infinitePi (fun _ ↦ P)`. -/
theorem ae_infinitePi_of_forall_ae_freshPath {p : (ℕ → X) → Prop} (hp : MeasurableSet {ω | p ω})
    (h : ∀ x₀, ∀ᵐ ω ∂freshPath P x₀, p ω) : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ P), p ω := by
  rw [infinitePi_eq_bind_freshPath]
  have hk : Measurable fun x₀ : (Iic 0 → X) ↦ freshPath P x₀ :=
    (Kernel.traj (X := fun _ : ℕ ↦ X) (fun _ ↦ Kernel.const _ P) 0).measurable
  have hm : MeasurableSet {a | ¬ p a} := hp.compl
  rw [ae_iff, Measure.bind_apply hm hk.aemeasurable]
  have h0 : ∀ x₀, freshPath P x₀ {a | ¬ p a} = 0 := fun x₀ ↦ ae_iff.1 (h x₀)
  simp [h0]

end OptimizationDynamics
