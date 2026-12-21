/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.MeasureTheory.Group.Measure
import OptimizationDynamics.Convergence.Nonconvex.StrictSaddleAndPGD

/-!
# Global Strict-Saddle Avoidance Across All Strict Saddles

This module completes Section 6 item `6.19` (`[lee2016]`) from `Partial` to full global coverage
over the possibly uncountable set of **all** strict saddles of a smooth objective:

* `strictSaddleSet`: the set of all strict saddle points of `(g, B)` (`g xStar = 0`, `B xStar`
  symmetric with a negative eigenvalue).
* `strictSaddle_global_avoidance_ae`: using second-countability (`Lindelöf` open-cover
  reduction via `TopologicalSpace.isOpen_iUnion_countable`), proves that the set of initializations
  converging to *any* strict saddle in a strict-saddle set `S` has Haar measure zero.
* `strictSaddle_c2_global_avoidance_ae`: specializes to `C²` scalar objectives `f` where Hessian
  symmetry follows automatically from `second_derivative_symmetric`.
-/

@[expose] public section

open Filter Set Topology MeasureTheory
open scoped InnerProductSpace

namespace OptimizationDynamics

section GlobalStrictSaddle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The set of all strict saddle points of gradient `g` and Hessian `B`: critical points
`g xStar = 0` where `B xStar` is symmetric and has at least one negative curvature direction. -/
def strictSaddleSet (g : E → E) (B : E → E →L[ℝ] E) : Set E :=
  {xStar : E | g xStar = 0 ∧ (B xStar : E →ₗ[ℝ] E).IsSymmetric ∧
    ∃ v : E, v ≠ 0 ∧ ⟪B xStar v, v⟫_ℝ < 0}

/-- **Global strict-saddle avoidance over arbitrary (possibly uncountable) strict-saddle sets**
`[lee2016]`: if `g : E → E` has strict derivative `B x` with `‖B x‖ ≤ L`, step size `0 < η < 1/L`,
and `S : Set E` is any set of strict-saddle points (`B xStar` symmetric with a negative curvature
direction), then the set of initial points `x` whose gradient-descent trajectory `x - η • g x`
converges to *some* point of `S` has Haar measure zero.

The proof reduces the possibly uncountable union over `S` to a countable cover using the
Lindelöf property (`SecondCountableTopology E`), `strictSaddle_local_stable_measure_zero`, and
preimage nullity under the local diffeomorphism `z ↦ z - η • g z`. -/
@[main_result, cite lee2016 "Theorem 4, global strict-saddle avoidance across all strict saddles",
  convergence (problem := smoothOptimization) (algorithm := gradientDescent)
    (mode := lastIterate) (rate := "Haar-null initializations converging to any strict saddle")]
theorem strictSaddle_global_avoidance_ae
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {g : E → E} {B : E → E →L[ℝ] E} {S : Set E} {L η : ℝ}
    (hη : 0 < η) (hη_lt : η * L < 1)
    (hB_norm : ∀ x, ‖B x‖ ≤ L)
    (hg : ∀ x, HasStrictFDerivAt g (B x) x)
    (hS : ∀ xStar ∈ S, (B xStar : E →ₗ[ℝ] E).IsSymmetric ∧
      ∃ v : E, v ≠ 0 ∧ ⟪B xStar v, v⟫_ℝ < 0) :
    μ {x : E | ∃ xStar ∈ S,
      Tendsto (fun n : ℕ ↦ (fun z ↦ z - η • g z)^[n] x) atTop (𝓝 xStar)} = 0 := by
  let T : E → E := fun z ↦ z - η • g z
  have hloc : ∀ c : S, ∃ r > 0,
      μ {z : E | ∀ n : ℕ, T^[n] z ∈ Metric.ball c.1 r} = 0 := by
    intro c
    obtain ⟨hc_sym, hc_sad⟩ := hS c.1 c.2
    exact strictSaddle_local_stable_measure_zero μ hη hη_lt (hB_norm c.1) hc_sym (hg c.1) hc_sad
  choose r hr_pos hr_null using hloc
  let U : S → Set E := fun c ↦ Metric.ball c.1 (r c)
  obtain ⟨C, hC_count, hC_cov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable U (fun _ ↦ Metric.isOpen_ball)
  have hS_cov : S ⊆ ⋃ c ∈ C, U c := by
    intro xStar hxStar
    have hx_mem : xStar ∈ ⋃ c : S, U c := by
      refine mem_iUnion.mpr ⟨⟨xStar, hxStar⟩, ?_⟩
      exact Metric.mem_ball_self (hr_pos ⟨xStar, hxStar⟩)
    rwa [← hC_cov] at hx_mem
  have hT_loc : ∀ x ∈ (univ : Set E),
      ∃ G : E ≃L[ℝ] E, HasStrictFDerivAt T (G : E →L[ℝ] E) x := by
    intro x _
    obtain ⟨G, _, hG⟩ := gradientMap_local_diffeomorph hη hη_lt (hB_norm x) (hg x)
    exact ⟨G, hG⟩
  let W_loc : S → Set E := fun c ↦ {z : E | ∀ n : ℕ, T^[n] z ∈ U c}
  have hiter_null : ∀ c : S, ∀ N : ℕ, μ (T^[N] ⁻¹' W_loc c) = 0 := by
    intro c N
    induction N with
    | zero => simpa [W_loc, U] using hr_null c
    | succ k ih =>
      have h1 : T^[k + 1] ⁻¹' W_loc c = T ⁻¹' (T^[k] ⁻¹' W_loc c) := by
        ext x
        simp
      rw [h1]
      have hpre := addHaar_preimage_eq_zero_of_local_diffeomorph μ isOpen_univ hT_loc ih
      simpa using hpre
  have hsub :
      {x : E | ∃ xStar ∈ S, Tendsto (fun n : ℕ ↦ T^[n] x) atTop (𝓝 xStar)} ⊆
        ⋃ c ∈ C, ⋃ N : ℕ, T^[N] ⁻¹' W_loc c := by
    rintro x ⟨xStar, hxStar, hlim⟩
    have hx_cov := hS_cov hxStar
    rw [mem_iUnion₂] at hx_cov
    obtain ⟨c, hcC, hxc⟩ := hx_cov
    have hev : ∀ᶠ n in atTop, T^[n] x ∈ U c :=
      hlim (Metric.isOpen_ball.mem_nhds hxc)
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine mem_iUnion₂.mpr ⟨c, hcC, mem_iUnion.mpr ⟨N, fun n ↦ ?_⟩⟩
    rw [← Function.iterate_add_apply]
    exact hN (n + N) (Nat.le_add_left N n)
  refine measure_mono_null hsub ?_
  have : Countable C := hC_count.to_subtype
  rw [biUnion_eq_iUnion]
  exact measure_iUnion_null fun c ↦ measure_iUnion_null (hiter_null c.1)

end GlobalStrictSaddle

section HessianSymmetry

/-- Symmetry of the Hessian `B x` is automatic when `g` is the Fréchet gradient of `f : E → ℝ`
on any real inner product space. -/
private theorem hessian_isSymmetric_of_grad
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E} {B : E → E →L[ℝ] E}
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hg : ∀ x, HasStrictFDerivAt g (B x) x) (x : E) :
    (B x : E →ₗ[ℝ] E).IsSymmetric := by
  intro u v
  have hf' : HasFDerivAt (fun y ↦ innerSL ℝ (g y))
      ((innerSL ℝ (E := E)).comp (B x)) x :=
    (innerSL ℝ (E := E)).hasFDerivAt.comp x (hg x).hasFDerivAt
  have hsym := second_derivative_symmetric hf hf' u v
  change ⟪(B x) u, v⟫_ℝ = ⟪(B x) v, u⟫_ℝ at hsym
  change ⟪(B x) u, v⟫_ℝ = ⟪u, (B x) v⟫_ℝ
  exact hsym.trans (real_inner_comm u ((B x) v))

end HessianSymmetry

section GlobalC2StrictSaddle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Global `C²` strict-saddle avoidance** `[lee2016]`:
for any `C²` smooth objective `f : E → ℝ` (`HasFDerivAt f (innerSL ℝ (g x)) x`,
`HasStrictFDerivAt g (B x) x`, `‖B x‖ ≤ L`) and step size `0 < η < 1 / L`, Hessian symmetry
holds automatically via `second_derivative_symmetric`, and the set of initializations converging
to *any* strict saddle of `f` (`g xStar = 0` and `∃ v ≠ 0, ⟪B xStar v, v⟫ < 0`) has Haar measure
zero. -/
@[main_result, cite lee2016 "Theorem 4, global strict-saddle avoidance for C^2 objectives",
  convergence (problem := smoothOptimization) (algorithm := gradientDescent)
    (mode := lastIterate) (rate := "Haar-null initializations to any C^2 strict saddle")]
theorem strictSaddle_c2_global_avoidance_ae
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} {g : E → E} {B : E → E →L[ℝ] E} {L η : ℝ}
    (hη : 0 < η) (hη_lt : η * L < 1)
    (hB_norm : ∀ x, ‖B x‖ ≤ L)
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hg : ∀ x, HasStrictFDerivAt g (B x) x) :
    μ {x : E | ∃ xStar : E, g xStar = 0 ∧ (∃ v : E, v ≠ 0 ∧ ⟪B xStar v, v⟫_ℝ < 0) ∧
      Tendsto (fun n : ℕ ↦ (fun z ↦ z - η • g z)^[n] x) atTop (𝓝 xStar)} = 0 := by
  let S : Set E := {xStar : E | g xStar = 0 ∧ ∃ v : E, v ≠ 0 ∧ ⟪B xStar v, v⟫_ℝ < 0}
  have hS : ∀ xStar ∈ S, (B xStar : E →ₗ[ℝ] E).IsSymmetric ∧
      ∃ v : E, v ≠ 0 ∧ ⟪B xStar v, v⟫_ℝ < 0 := fun xStar hxStar ↦
    ⟨hessian_isSymmetric_of_grad hf hg xStar, hxStar.2⟩
  simpa only [S, Set.mem_ofPred_eq, and_assoc] using
    strictSaddle_global_avoidance_ae μ hη hη_lt hB_norm hg hS

end GlobalC2StrictSaddle

end OptimizationDynamics
