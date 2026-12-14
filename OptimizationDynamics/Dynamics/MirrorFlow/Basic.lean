/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MirrorFlow.FenchelCoupling
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The mirror flow

Given an operator `F : E → StrongDual ℝ E` (for instance the game operator of a game with
losses) and a mirror map `M` with choice map `Q`, the *mirror flow* (continuous-time dual
averaging) aggregates scores `y t` in the dual space and plays `x t = Q (y t)`:

`y' t = -F (Q (y t))`.

Its basic Lyapunov function is the Fenchel coupling `t ↦ F(p, y t)` to a comparator `p`, which
satisfies the *exact Lyapunov identity*

`d/dt F(p, y t) = -F (x t) (x t - p)`,

so it is nonincreasing whenever `p` is variationally stable, and its decrease over `[a, b]` is
the integrated *dissipation* `∫_a^b F (x t) (x t - p) dt`.

## Main definitions

* `IsMirrorFlow M F y`: `y` solves `y' t = -F (Q (y t))` for `t ≥ 0`.

## Main results

* `IsMirrorFlow.fenchelCoupling_lyapunovIdentity`: the exact Lyapunov identity.
* `IsMirrorFlow.antitoneOn_fenchelCoupling`: the coupling to a variationally stable state is
  nonincreasing.
* `IsMirrorFlow.integral_dissipation_eq`, `IsMirrorFlow.integral_dissipation_le`: the energy
  budget.
* `IsMirrorFlow.integrableOn_Ioi_dissipation`: at a variationally stable state, the dissipation is
  integrable on every half-line.

## References

* [mertikopoulos2016], [mertikopoulos2018]
* [legacci2024], equation (C.5), for the derivative of the coupling along continuous-time FTRL.
-/

public section

open MeasureTheory Set Filter Topology

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `y` is a (forward) solution of the *mirror flow* of `F` with mirror map `M` on `[0, ∞)`: the
scores evolve by `y' t = -F (Q (y t))` for `t ≥ 0` (one-sided at `t = 0`), where `Q` is the choice
map of `M`. -/
def IsMirrorFlow {K : Set E} (M : MirrorMapOn E K) (F : E → StrongDual ℝ E)
    (y : ℝ → StrongDual ℝ E) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt y (-F (M.choice (y t))) (Ici 0) t

namespace IsMirrorFlow

variable {K : Set E} {M : MirrorMapOn E K} {F : E → StrongDual ℝ E} {y : ℝ → StrongDual ℝ E}

/-- The mirror flow satisfies its score equation within the forward time domain. -/
theorem hasDerivWithinAt (h : IsMirrorFlow M F y) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt y (-F (M.choice (y t))) (Ici 0) t := h t ht

/-- **Exact Lyapunov identity of the mirror flow.** Along the mirror flow, the Fenchel coupling
to any comparator `p` changes at rate `-F (x t) (x t - p)`, where `x t = Q (y t)`
(one-sidedly at `t = 0`). This differs from equation (C.5) of [legacci2024] by using a single
operator and coupling on a real normed space, written in the loss-minimizing convention. -/
@[main_result, cite legacci2024 "Equation (C.5), p. 24 (NeurIPS proceedings)" (relation := adapted)]
theorem fenchelCoupling_lyapunovIdentity (h : IsMirrorFlow M F y) (hM : M.HasConjugateGradient)
    (p : E) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ M.fenchelCoupling p (y s))
      (-F (M.choice (y t)) (M.choice (y t) - p)) (Ici 0) t := by
  simpa using M.hasDerivWithinAt_fenchelCoupling hM p (h t ht)

/-- The exact Lyapunov identity at positive times, as a two-sided derivative. -/
theorem hasDerivAt_fenchelCoupling (h : IsMirrorFlow M F y) (hM : M.HasConjugateGradient)
    (p : E) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ M.fenchelCoupling p (y s))
      (-F (M.choice (y t)) (M.choice (y t) - p)) t :=
  (h.fenchelCoupling_lyapunovIdentity hM p ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem continuousOn_fenchelCoupling (h : IsMirrorFlow M F y) (hM : M.HasConjugateGradient)
    (p : E) : ContinuousOn (fun s ↦ M.fenchelCoupling p (y s)) (Ici 0) := fun _ ht ↦
  (h.fenchelCoupling_lyapunovIdentity hM p ht).continuousWithinAt

/-- **The Fenchel coupling to a variationally stable state is nonincreasing.** If the dissipation
`F (x t) (x t - p)` is nonnegative along the flow (for instance because `p` is a Minty solution
of `F` on a set containing the states), then `t ↦ F(p, y t)` is antitone on `[0, ∞)`. -/
theorem antitoneOn_fenchelCoupling (h : IsMirrorFlow M F y) (hM : M.HasConjugateGradient)
    {p : E} (hdiss : ∀ t, 0 ≤ t → 0 ≤ F (M.choice (y t)) (M.choice (y t) - p)) :
    AntitoneOn (fun t ↦ M.fenchelCoupling p (y t)) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun t ↦ -F (M.choice (y t)) (M.choice (y t) - p)) (convex_Ici 0)
    (h.continuousOn_fenchelCoupling hM p) (fun t ht ↦ ?_) fun t ht ↦ ?_
  · rw [interior_Ici] at ht ⊢
    exact (h.hasDerivAt_fenchelCoupling hM p ht).hasDerivWithinAt
  · rw [interior_Ici] at ht
    exact neg_nonpos.mpr (hdiss t (le_of_lt ht))

/-- **Energy budget.** For `0 ≤ a ≤ b`, if the dissipation is interval integrable on `[a, b]`,
then `∫_a^b F (x t) (x t - p) dt = F(p, y a) - F(p, y b)`. -/
theorem integral_dissipation_eq (h : IsMirrorFlow M F y) (hM : M.HasConjugateGradient) (p : E)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hint : IntervalIntegrable (fun t ↦ F (M.choice (y t)) (M.choice (y t) - p)) volume a b) :
    ∫ t in a..b, F (M.choice (y t)) (M.choice (y t) - p) =
      M.fenchelCoupling p (y a) - M.fenchelCoupling p (y b) := by
  have hfund := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    ((h.continuousOn_fenchelCoupling hM p).mono fun t ht ↦ ha.trans ht.1)
    (fun t ht ↦ (h.hasDerivAt_fenchelCoupling hM p (ha.trans_lt ht.1)).hasDerivWithinAt)
    hint.neg
  rw [intervalIntegral.integral_neg] at hfund
  linarith

/-- **Regret bound of the mirror flow.** For a comparator `p ∈ K` and `0 ≤ a ≤ b`, the integrated
dissipation is at most the initial Fenchel coupling: `∫_a^b F (x t) (x t - p) dt ≤ F(p, y a)`. -/
theorem integral_dissipation_le (h : IsMirrorFlow M F y) (hM : M.HasConjugateGradient) {p : E}
    (hp : p ∈ K) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hint : IntervalIntegrable (fun t ↦ F (M.choice (y t)) (M.choice (y t) - p)) volume a b) :
    ∫ t in a..b, F (M.choice (y t)) (M.choice (y t) - p) ≤ M.fenchelCoupling p (y a) := by
  rw [h.integral_dissipation_eq hM p ha hab hint]
  linarith [M.fenchelCoupling_nonneg hp (y b)]

/-- **Integrable dissipation.** For a comparator `p ∈ K`, if the dissipation
`D t = F (x t) (x t - p)` is nonnegative and continuous on `[0, ∞)`, it is integrable on every
half-line `(a, ∞)`, `a ≥ 0`. -/
theorem integrableOn_Ioi_dissipation (h : IsMirrorFlow M F y) (hM : M.HasConjugateGradient)
    {p : E} (hp : p ∈ K) (hdiss : ∀ t, 0 ≤ t → 0 ≤ F (M.choice (y t)) (M.choice (y t) - p))
    (hcont : ContinuousOn (fun t ↦ F (M.choice (y t)) (M.choice (y t) - p)) (Ici 0)) {a : ℝ}
    (ha : 0 ≤ a) :
    IntegrableOn (fun t ↦ F (M.choice (y t)) (M.choice (y t) - p)) (Ioi a) := by
  have hcont' : ∀ b, ContinuousOn (fun t ↦ F (M.choice (y t)) (M.choice (y t) - p)) (Icc a b) :=
    fun b ↦ hcont.mono fun t ht ↦ ha.trans ht.1
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (M.fenchelCoupling p (y a)) a
    (fun i ↦ ((hcont' i).integrableOn_Icc).mono_set Ioc_subset_Icc_self) tendsto_id
    ((eventually_ge_atTop a).mono fun b hab ↦ ?_)
  have heq : ∫ t in a..b, ‖F (M.choice (y t)) (M.choice (y t) - p)‖ =
      ∫ t in a..b, F (M.choice (y t)) (M.choice (y t) - p) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hab] at ht
      simp only [Real.norm_eq_abs, abs_of_nonneg (hdiss t (ha.trans ht.1))]
  rw [heq]
  exact h.integral_dissipation_le hM hp ha hab
    ((hcont' b).intervalIntegrable_of_Icc hab)

end IsMirrorFlow

@[deprecated (since := "2026-12-13")]
alias IsMirrorFlow.hasDerivWithinAt_fenchelCoupling :=
  OptimizationDynamics.IsMirrorFlow.fenchelCoupling_lyapunovIdentity

end OptimizationDynamics
