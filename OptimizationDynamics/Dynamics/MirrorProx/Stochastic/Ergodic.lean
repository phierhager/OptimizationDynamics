/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MirrorProx.Stochastic.Basic
public import OptimizationDynamics.Dynamics.MirrorDescent.On
public import Mathlib.Probability.Process.Adapted
import OptimizationDynamics.Meta.Provenance

/-!
# The auxiliary mirror descent process for stochastic Mirror-Prox

The auxiliary sequence follows mirror descent on the update-call errors. It gives a uniform
comparator bound and leaves a mean-zero pairing when the error is conditionally centered.

## References

* [juditsky2011], Corollary 2, Theorem 2, and equation (64) of arXiv v2.
-/

@[expose] public section

open Finset MeasureTheory

namespace OptimizationDynamics

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : ProxOracleOn E}

/-! ### The ghost iterate -/

/-- The process `y` is a *ghost iterate* for the steps `η` and the errors `ξ`: mirror descent
driven by the errors alone, `y (t + 1) = prox_{y t} (-(η t) • ξ t)`, from an initial point in the
domain. It is an auxiliary sequence of the analysis. -/
structure IsGhostIterateOn (P : ProxOracleOn E) (η : ℕ → ℝ) (ξ : ℕ → Ω → StrongDual ℝ E)
    (y : ℕ → Ω → E) : Prop where
  /-- The initial point is a center of the domain. -/
  mem_zero : ∀ ω, y 0 ω ∈ P.domain
  /-- The mirror-descent step driven by `-ξ`. -/
  succ_eq : ∀ t ω, y (t + 1) ω = P.prox (y t ω) (-(η t) • ξ t ω)

/-- The *ghost iterate* started at `y₀`: `y 0 = y₀` and `y (t + 1) = prox_{y t} (-(η t) • ξ t)`.
This is the auxiliary sequence `y_τ` of [juditsky2011], (64). -/
noncomputable def ghostIterate (P : ProxOracleOn E) (η : ℕ → ℝ) (ξ : ℕ → Ω → StrongDual ℝ E)
    (y₀ : Ω → E) (t : ℕ) (ω : Ω) : E :=
  mirrorDescentOn P (fun k _ ↦ ξ k ω) (fun k ↦ -(η k)) (y₀ ω) t

/-- The ghost iterate from a point of the domain is a ghost iterate. -/
theorem isGhostIterateOn_ghostIterate {η : ℕ → ℝ} {ξ : ℕ → Ω → StrongDual ℝ E} {y₀ : Ω → E}
    (hy₀ : ∀ ω, y₀ ω ∈ P.domain) : IsGhostIterateOn P η ξ (ghostIterate P η ξ y₀) where
  mem_zero := hy₀
  succ_eq _ _ := rfl

/-- `g ∘ f` is strongly measurable if `f` is strongly measurable with values in `s` and `g` is
continuous on `s`. -/
private theorem stronglyMeasurable_comp_of_continuousOn {α β γ : Type*} {m : MeasurableSpace α}
    [PseudoMetricSpace β] [TopologicalSpace γ]
    {g : β → γ} {s : Set β} (hg : ContinuousOn g s) {f : α → β} (hf : StronglyMeasurable[m] f)
    (hfs : ∀ a, f a ∈ s) : StronglyMeasurable[m] fun a ↦ g (f a) := by
  have hf' : StronglyMeasurable[m] fun a ↦ (⟨f a, hfs a⟩ : s) :=
    (Embedding.comp_stronglyMeasurable_iff (f := fun a ↦ (⟨f a, hfs a⟩ : s))
      Topology.IsEmbedding.subtypeVal).1 hf
  exact hg.domRestrict.comp_stronglyMeasurable hf'

namespace IsGhostIterateOn

variable {η : ℕ → ℝ} {ξ : ℕ → Ω → StrongDual ℝ E} {y : ℕ → Ω → E}

/-- The ghost iterates stay in the domain. -/
theorem mem (h : IsGhostIterateOn P η ξ y) (t : ℕ) (ω : Ω) : y t ω ∈ P.domain := by
  induction t with
  | zero => exact h.mem_zero ω
  | succ t ih => rw [h.succ_eq]; exact P.prox_mem ih _

/-- **The ghost-iterate estimate.** If the prox oracle is first-order optimal and its regularizer
is `(c, 2)`-coercive with `c > 0`, then for every feasible `u`,
`∑ t < T, η t ξ t (u - y t) ≤ D(u, y 0) - D(u, y T) + ∑ t < T, η t² ‖ξ t‖² / (4 c)`.

This is [juditsky2011], Corollary 2 (arXiv v2), for set-relative Bregman prox oracles. -/
@[cite juditsky2011 "Corollary 2 (arXiv v2)" (relation := generalizes)]
theorem sum_mul_apply_sub_le (h : IsGhostIterateOn P η ξ y) (hP : P.FirstOrderOptimal) {c : ℝ}
    (hψ : P.regularizer.CoercivePowerOn c 2) (hc : 0 < c) {u : E} (hu : u ∈ P.feasible)
    (ω : Ω) (T : ℕ) :
    ∑ t ∈ range T, η t * ξ t ω (u - y t ω) ≤
      P.regularizer.divergence u (y 0 ω) - P.regularizer.divergence u (y T ω) +
        ∑ t ∈ range T, η t ^ 2 * ‖ξ t ω‖ ^ 2 / (4 * c) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ, sum_range_succ]
    have hprox := P.prox_inequality hP (h.mem T ω) hu (-(η T) • ξ T ω)
    rw [← h.succ_eq] at hprox
    have habs := P.regularizer.mul_apply_le_of_coercivePowerOn_two hψ hc one_pos
      (P.domain_subset (h.mem (T + 1) ω)) (h.mem T ω) (η T) (ξ T ω)
    have e : (-(η T) • ξ T ω) (y (T + 1) ω - u) =
        η T * ξ T ω (u - y T ω) - η T * ξ T ω (y (T + 1) ω - y T ω) := by
      simp only [smul_apply, smul_eq_mul, map_sub]
      ring
    rw [e] at hprox
    have hsq : η T ^ 2 * ‖ξ T ω‖ ^ 2 / (4 * 1 * c) = η T ^ 2 * ‖ξ T ω‖ ^ 2 / (4 * c) := by ring
    rw [hsq, one_mul] at habs
    linarith

end IsGhostIterateOn

/-- **The ghost iterate is adapted.** If the prox map is jointly continuous on
`domain × StrongDual ℝ E`, the start `y₀` is known at time `0` and lies in the domain, and the
error `ξ t` is known at time `t + 1`, then `ghostIterate P η ξ y₀ t` is known at time `t`. -/
theorem stronglyAdapted_ghostIterate {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {η : ℕ → ℝ} {ξ : ℕ → Ω → StrongDual ℝ E} {y₀ : Ω → E}
    (hprox : ContinuousOn (fun p : E × StrongDual ℝ E ↦ P.prox p.1 p.2) (P.domain ×ˢ Set.univ))
    (hy₀ : StronglyMeasurable[ℱ 0] y₀) (hy₀d : ∀ ω, y₀ ω ∈ P.domain)
    (hξ : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ξ t)) :
    StronglyAdapted ℱ (ghostIterate P η ξ y₀) := by
  have hmem := (isGhostIterateOn_ghostIterate (η := η) (ξ := ξ) hy₀d).mem
  intro t
  induction t with
  | zero => exact hy₀
  | succ t ih =>
    have hpair : StronglyMeasurable[ℱ (t + 1)]
        fun ω ↦ (ghostIterate P η ξ y₀ t ω, -(η t) • ξ t ω) :=
      (ih.mono (ℱ.mono t.le_succ)).prodMk ((hξ t).const_smul (-(η t)))
    exact stronglyMeasurable_comp_of_continuousOn hprox hpair fun ω ↦ ⟨hmem t ω, Set.mem_univ _⟩

/-! ### The summed descent and the ergodic gap -/

namespace IsStochasticMirrorProxOn

variable {F : E → StrongDual ℝ E} {η : ℕ → ℝ} {ξ₁ ξ₂ : ℕ → Ω → StrongDual ℝ E}
  {x z : ℕ → Ω → E} {a b θ : ℝ}

/-- **The summed descent at an arbitrary comparator.** Let `F` be relatively Lipschitz with
constants `(a, b)` on the domain, the steps satisfy `0 ≤ η t`, `η t a ≤ 1`, `η t b + θ ≤ 1`, and
let the error difference be absorbed, `η t (ξ₁ - ξ₂) (x⁺ - z) ≤ θ D(x⁺, z) + π t`. Then for every
feasible `u`,
`∑ t < T, η t F (z t) (z t - u) ≤ D(u, x 0) - D(u, x T) + ∑ t < T, η t ξ₂ t (u - z t)
  + ∑ t < T, π t`. -/
theorem sum_mul_apply_sub_le (h : IsStochasticMirrorProxOn P F η ξ₁ ξ₂ x z)
    (hP : P.FirstOrderOptimal) (hF : P.regularizer.IsRelativelyLipschitzOn a b F P.domain)
    (hη : ∀ t, 0 ≤ η t) (ha : ∀ t, η t * a ≤ 1) (hb : ∀ t, η t * b + θ ≤ 1) {π : ℕ → Ω → ℝ}
    (habs : ∀ t ω, η t * (ξ₁ t ω - ξ₂ t ω) (x (t + 1) ω - z t ω) ≤
      θ * P.regularizer.divergence (x (t + 1) ω) (z t ω) + π t ω)
    {u : E} (hu : u ∈ P.feasible) (ω : Ω) (T : ℕ) :
    ∑ t ∈ range T, η t * F (z t ω) (z t ω - u) ≤
      P.regularizer.divergence u (x 0 ω) - P.regularizer.divergence u (x T ω) +
        ∑ t ∈ range T, η t * ξ₂ t ω (u - z t ω) + ∑ t ∈ range T, π t ω := by
  induction T with
  | zero => simp
  | succ T ih =>
    simp only [sum_range_succ]
    have h₁ := h.divergence_succ_le hP hu T ω
    have h₂ := hF.mul_apply_le (hη T) (h.mem T ω) (h.predictor_mem T ω) (h.mem (T + 1) ω)
    have h₃ := habs T ω
    have hzx := P.regularizer.divergence_nonneg (P.domain_subset (h.predictor_mem T ω))
      (h.mem T ω)
    have hyz := P.regularizer.divergence_nonneg (P.domain_subset (h.mem (T + 1) ω))
      (h.predictor_mem T ω)
    have h₄ : 0 ≤ (1 - η T * a) * P.regularizer.divergence (z T ω) (x T ω) :=
      mul_nonneg (by linarith [ha T]) hzx
    have h₅ : 0 ≤ (1 - η T * b - θ) * P.regularizer.divergence (x (T + 1) ω) (z T ω) :=
      mul_nonneg (by linarith [hb T]) hyz
    nlinarith

/-- **The pathwise ergodic gap bound.** Under the assumptions of
`IsStochasticMirrorProxOn.sum_mul_apply_sub_le`, let `F` be monotone on the feasible set, the
regularizer `(c, 2)`-coercive with `c > 0`, and `y` a ghost iterate for the update errors `ξ₂`.
Then for every feasible `u`, with `Λ = ∑ t < T, η t` and the averaged extrapolated point
`z̄ = Λ⁻¹ ∑ t < T, η t z t`,
`Λ F u (z̄ - u) ≤ D(u, x 0) + D(u, y 0) + ∑ t < T, π t + ∑ t < T, η t² ‖ξ₂ t‖² / (4 c)
  + ∑ t < T, η t ξ₂ t (y t - z t)`.
Only the last term is random with mean zero, and it does not depend on `u`.

This is the pathwise estimate of [juditsky2011], Theorem 2 (arXiv v2), for set-relative Bregman
prox oracles; it differs from the source by relative Lipschitzness with an absorbed error
difference instead of the Lipschitz-plus-bounded condition (4), and by its constants. -/
@[cite juditsky2011 "Theorem 2 (arXiv v2)" (relation := adapted)]
theorem sum_mul_apply_sum_smul_sub_le (h : IsStochasticMirrorProxOn P F η ξ₁ ξ₂ x z)
    (hP : P.FirstOrderOptimal) (hF : P.regularizer.IsRelativelyLipschitzOn a b F P.domain)
    (hmono : IsMonotoneOn F P.feasible) (hη : ∀ t, 0 ≤ η t) (ha : ∀ t, η t * a ≤ 1)
    (hb : ∀ t, η t * b + θ ≤ 1) {π : ℕ → Ω → ℝ}
    (habs : ∀ t ω, η t * (ξ₁ t ω - ξ₂ t ω) (x (t + 1) ω - z t ω) ≤
      θ * P.regularizer.divergence (x (t + 1) ω) (z t ω) + π t ω)
    {c : ℝ} (hψ : P.regularizer.CoercivePowerOn c 2) (hc : 0 < c) {y : ℕ → Ω → E}
    (hy : IsGhostIterateOn P η ξ₂ y) {u : E} (hu : u ∈ P.feasible) (ω : Ω) {T : ℕ}
    (hΛ : 0 < ∑ t ∈ range T, η t) :
    (∑ t ∈ range T, η t) *
        F u ((∑ t ∈ range T, η t)⁻¹ • ∑ t ∈ range T, η t • z t ω - u) ≤
      P.regularizer.divergence u (x 0 ω) + P.regularizer.divergence u (y 0 ω) +
        ∑ t ∈ range T, π t ω + ∑ t ∈ range T, η t ^ 2 * ‖ξ₂ t ω‖ ^ 2 / (4 * c) +
        ∑ t ∈ range T, η t * ξ₂ t ω (y t ω - z t ω) := by
  set Λ := ∑ t ∈ range T, η t
  have hdesc := h.sum_mul_apply_sub_le hP hF hη ha hb habs hu ω T
  have hghost := hy.sum_mul_apply_sub_le hP hψ hc hu ω T
  have hxT := P.regularizer.divergence_nonneg hu (h.mem T ω)
  have hyT := P.regularizer.divergence_nonneg hu (hy.mem T ω)
  -- linearity: `Λ F u (z̄ - u) = ∑ η t F u (z t - u)`
  have hlin : Λ * F u (Λ⁻¹ • ∑ t ∈ range T, η t • z t ω - u) =
      ∑ t ∈ range T, η t * F u (z t ω - u) := by
    have e : ∑ t ∈ range T, η t * F u (z t ω - u) =
        F u (∑ t ∈ range T, η t • z t ω) - Λ * F u u := by
      simp only [map_sub, map_smul, map_sum, smul_eq_mul, mul_sub, sum_sub_distrib, Λ, sum_mul]
    rw [e, map_sub, map_smul, smul_eq_mul, mul_sub, ← mul_assoc, mul_inv_cancel₀ hΛ.ne', one_mul]
  -- monotonicity: `F u (z - u) ≤ F z (z - u)`
  have hmon : ∑ t ∈ range T, η t * F u (z t ω - u) ≤
      ∑ t ∈ range T, η t * F (z t ω) (z t ω - u) :=
    sum_le_sum fun t _ ↦ by
      have := hmono (h.predictor_mem_feasible t ω) hu
      rw [sub_apply] at this
      nlinarith [hη t]
  -- split the martingale term with the ghost iterate
  have hsplit : ∑ t ∈ range T, η t * ξ₂ t ω (u - z t ω) =
      ∑ t ∈ range T, η t * ξ₂ t ω (u - y t ω) + ∑ t ∈ range T, η t * ξ₂ t ω (y t ω - z t ω) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun t _ ↦ by rw [← mul_add, ← map_add]; congr 2; abel
  rw [hlin]
  linarith

end IsStochasticMirrorProxOn

end OptimizationDynamics
