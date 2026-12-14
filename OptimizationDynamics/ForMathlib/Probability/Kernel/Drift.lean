/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Kernel.Defs
import OptimizationDynamics.Meta.Provenance

/-!
# Geometric drift conditions for Markov operators

Let `T` be a Markov operator, `T f x = ∫ f dκ x`. A *geometric drift condition* (Lyapunov
condition) `T V ≤ q V` on a set `S` that the chain cannot leave implies `T^t V ≤ q^t V` on `S`.
We prove this for kernels acting on `ℝ≥0∞`-valued functions (no integrability conditions are
needed) and, abstractly, for every operator on real functions that is monotone and positively
homogeneous on `S` (for instance, finitely supported random updates `x ↦ next a x` with
probabilities `p a`). If every step from `S` leads to a fixed state `c ∈ S`, then
`T^(t + 1) f = f c` on `S`.

## Main results

* `ProbabilityTheory.Kernel.geometricDrift_bound`: geometric drift for kernels.
* `ProbabilityTheory.Kernel.iterate_lintegral_succ_eq`: absorption at a common successor.
* `ProbabilityTheory.iterate_le_pow_mul_of_le_mul`: geometric drift for monotone positively
  homogeneous operators on real functions.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- **Geometric drift for monotone positively homogeneous operators.** Let `T` act on real
functions such that `T f x ≤ T g x` for `x ∈ S` whenever `f ≤ g` on `S`, and
`T (c • f) = c • T f` for `c ≥ 0`. If `T V ≤ q V` on `S` with `q ≥ 0`, then `T^t V ≤ q^t V` on
`S`. -/
theorem iterate_le_pow_mul_of_le_mul {α : Type*} {T : (α → ℝ) → α → ℝ} {S : Set α} {V : α → ℝ}
    {q : ℝ} (hq : 0 ≤ q) (hmono : ∀ f g, (∀ y ∈ S, f y ≤ g y) → ∀ x ∈ S, T f x ≤ T g x)
    (hhom : ∀ (c : ℝ) f, 0 ≤ c → ∀ x ∈ S, T (fun y ↦ c * f y) x = c * T f x)
    (hV : ∀ x ∈ S, T V x ≤ q * V x) (t : ℕ) : ∀ x ∈ S, T^[t] V x ≤ q ^ t * V x := by
  induction t with
  | zero => simp
  | succ t ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    calc T (T^[t] V) x ≤ T (fun y ↦ q ^ t * V y) x := hmono _ _ ih x hx
      _ = q ^ t * T V x := hhom _ _ (pow_nonneg hq t) x hx
      _ ≤ q ^ t * (q * V x) := mul_le_mul_of_nonneg_left (hV x hx) (pow_nonneg hq t)
      _ = q ^ (t + 1) * V x := by ring

namespace Kernel

variable {α : Type*} [MeasurableSpace α] (κ : Kernel α α)

/-- **Geometric drift for Markov kernels.** If the chain cannot leave `S` and
`∫⁻ V dκ x ≤ q V x` on `S` with `q < ∞`, then the `t`-th iterate of the Markov operator satisfies
`T^t V ≤ q^t V` on `S`. -/
@[main_result, folklore]
theorem geometricDrift_bound {S : Set α} {V : α → ℝ≥0∞} {q : ℝ≥0∞} (hq : q ≠ ∞)
    (hS : ∀ x ∈ S, ∀ᵐ y ∂κ x, y ∈ S) (hV : ∀ x ∈ S, ∫⁻ y, V y ∂κ x ≤ q * V x) (t : ℕ) :
    ∀ x ∈ S, (fun f x ↦ ∫⁻ y, f y ∂κ x)^[t] V x ≤ q ^ t * V x := by
  induction t with
  | zero => simp
  | succ t ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    calc ∫⁻ y, (fun f x ↦ ∫⁻ y, f y ∂κ x)^[t] V y ∂κ x ≤ ∫⁻ y, q ^ t * V y ∂κ x :=
          lintegral_mono_ae ((hS x hx).mono fun y hy ↦ ih y hy)
      _ = q ^ t * ∫⁻ y, V y ∂κ x := lintegral_const_mul' _ _ (ENNReal.pow_ne_top hq)
      _ ≤ q ^ t * (q * V x) := by gcongr; exact hV x hx
      _ = q ^ (t + 1) * V x := by rw [pow_succ, mul_assoc]

/-- **Absorption at a common successor.** If every step from `S` leads to the state `c ∈ S`, then
`T^(t + 1) f = f c` on `S` for every function `f`. -/
theorem iterate_lintegral_succ_eq [MeasurableSingletonClass α] {S : Set α} {c : α} (hc : c ∈ S)
    (hκ : ∀ x ∈ S, κ x = Measure.dirac c) (f : α → ℝ≥0∞) (t : ℕ) :
    ∀ x ∈ S, (fun f x ↦ ∫⁻ y, f y ∂κ x)^[t + 1] f x = f c := by
  induction t with
  | zero => intro x hx; simp [hκ x hx]
  | succ t ih =>
    intro x hx
    rw [Function.iterate_succ_apply', hκ x hx, lintegral_dirac]
    exact ih c hc

end Kernel

end ProbabilityTheory

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias _root_.ProbabilityTheory.Kernel.iterate_lintegral_le_pow_mul :=
  ProbabilityTheory.Kernel.geometricDrift_bound

end OptimizationDynamics
