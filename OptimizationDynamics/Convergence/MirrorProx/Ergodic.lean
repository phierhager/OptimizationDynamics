/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.VI.Gap
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Descent
public import OptimizationDynamics.Dynamics.MirrorProx.Basic
public import OptimizationDynamics.Geometry.Geodesic.Anchored
import OptimizationDynamics.Dynamics.MirrorProx.Anchored

/-!
# Regret and ergodic convergence of mirror-prox

For a relatively Lipschitz operator and step sizes with `η t a ≤ 1`, `η t b ≤ 1`, mirror-prox has
bounded *regret* against every feasible comparator `u`:
`∑_{t < T} η t F (z t) (z t - u) ≤ D(u, x 0)` ([cohen2021], Proposition 1 in arXiv v2).
For a monotone operator this bounds the Minty gap of the `η`-weighted average of the predictors by
`sup_{u ∈ K} D(u, x 0) / ∑_{t < T} η t`. With a constant step size, this gives the `O(1/T)`
deterministic ergodic bound as in [juditsky2011], Theorem 2 and its proof in arXiv v2.

The same regret argument works in anchored geodesic spaces, where the prox inequalities come from
minimality of the prox steps along generalized geodesics.

## Main results

* `mirrorProxOn_weighted_regret_le`, `mirrorProxOn_ergodic_minty_gap_le`: the regret bound (no
  monotonicity) and the ergodic Minty gap bound for set-relative prox oracles, which include the
  entropic oracle on the simplex (mirror-prox with multiplicative weights).
* `mirrorProx_weighted_regret_le`: the regret bound for global oracles (the case `ProxOracle.toOn`).
* `mirrorProx_ergodic_minty_gap_le` and `mirrorProx_ergodic_minty_gap_le_const_step`: the Minty gap
  bound, and its `O(1/T)` form for a constant step.
* `AnchoredGeodesicSpace.mirrorProx_weighted_regret_le`,
  `AnchoredGeodesicSpace.mirrorProx_average_regret_le`: regret bounds in anchored geodesic
  spaces.

## References

* [nemirovski2004] for deterministic mirror-prox
* [juditsky2011], arXiv 0809.0815v2, Theorem 2 and Appendix 5.1, bounds (66)–(67)
* [cohen2021], arXiv 2011.06572v2, Proposition 1
-/

public section

open Finset

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : ProxOracle E}
  {F : E → StrongDual ℝ E} {η : ℕ → ℝ} {x₀ : E} {a b : ℝ}

section On

variable {Q : ProxOracleOn E}

/-- **Regret bound of set-relative mirror-prox.** For a first-order optimal set-relative prox
oracle, `F` relatively Lipschitz with constants `(a, b)` on the domain, `x 0` in the domain,
`0 ≤ η t`, `η t a ≤ 1` and `η t b ≤ 1`, for every feasible `u`,
`∑_{t < T} η t F (z t) (z t - u) ≤ D(u, x 0)`. This covers mirror-prox with multiplicative weights
on the simplex (`entropicProxOracle`); [cohen2021], Proposition 1, generalized as in
`mirrorProx_weighted_regret_le`. -/
@[cite cohen2021 "Proposition 1 (arXiv v2)" (relation := generalizes),
  convergence (problem := general) (algorithm := mirrorProx) (mode := regret) (rate := "O(1)")]
theorem mirrorProxOn_weighted_regret_le (hP : Q.FirstOrderOptimal) (hx₀ : x₀ ∈ Q.domain)
    (hF : Q.regularizer.IsRelativelyLipschitzOn a b F Q.domain) (hη : ∀ t, 0 ≤ η t)
    (ha : ∀ t, η t * a ≤ 1) (hb : ∀ t, η t * b ≤ 1) {u : E} (hu : u ∈ Q.feasible) (T : ℕ) :
    ∑ t ∈ range T,
        η t * F (mirrorProxPredictorOn Q F η x₀ t) (mirrorProxPredictorOn Q F η x₀ t - u)
      ≤ Q.regularizer.divergence u x₀ := by
  have h := sum_range_add_le_of_add_le_add (p := 0)
    (V := fun t ↦ Q.regularizer.divergence u (mirrorProxOn Q F η x₀ t))
    (a := fun t ↦
      η t * F (mirrorProxPredictorOn Q F η x₀ t) (mirrorProxPredictorOn Q F η x₀ t - u))
    (fun t ↦ by
      have := mul_apply_mirrorProxPredictorOn_le hP hx₀ hF (hη t) (ha t) (hb t) hu
      simp only [Pi.zero_apply, add_zero]
      linarith) T
  simp only [Pi.zero_apply, sum_const_zero, add_zero, mirrorProxOn_zero] at h
  linarith [Q.regularizer.divergence_nonneg hu (mirrorProxOn_mem (F := F) (η := η) hx₀ T)]

/-- **Ergodic convergence of set-relative mirror-prox.** Under the assumptions of
`mirrorProxOn_weighted_regret_le`, if `F` is monotone on the feasible set and `K` is a set of
feasible test points with `D(u, x 0) ≤ Ω` for `u ∈ K`, the `η`-weighted average of the first `T`
extrapolated points has Minty gap over `K` at most `Ω / ∑_{t < T} η t`. For the entropic oracle this
is the `O(1/T)` rate of mirror-prox with multiplicative weights on the simplex ([juditsky2011],
Theorem 2, with the Simplex setup of §3.2, Example 2; it differs from the source as
`mirrorProx_ergodic_minty_gap_le` does). The average is feasible when the feasible set is convex
(`mirrorProxAverageOn_mem`). -/
@[cite juditsky2011 "Theorem 2 (arXiv v2)" (relation := adapted),
  convergence (problem := monotone) (algorithm := mirrorProx) (mode := ergodic)
    (rate := "O(1/∑η_t)")]
theorem mirrorProxOn_ergodic_minty_gap_le (hP : Q.FirstOrderOptimal) (hx₀ : x₀ ∈ Q.domain)
    (hmono : IsMonotoneOn F Q.feasible)
    (hF : Q.regularizer.IsRelativelyLipschitzOn a b F Q.domain) (hη : ∀ t, 0 ≤ η t)
    (ha : ∀ t, η t * a ≤ 1) (hb : ∀ t, η t * b ≤ 1) {K : Set E} (hK : K ⊆ Q.feasible) {Ω : ℝ}
    (hΩ : ∀ u ∈ K, Q.regularizer.divergence u x₀ ≤ Ω) {T : ℕ}
    (hT : 0 < ∑ t ∈ range T, η t) :
    MintyGapLE F K (mirrorProxAverageOn Q F η x₀ T) (Ω / ∑ t ∈ range T, η t) := by
  intro u hu
  rw [mirrorProxAverageOn_sub hT.ne', map_smul, map_sum, smul_eq_mul, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hT.le
  refine le_trans ?_
    ((mirrorProxOn_weighted_regret_le hP hx₀ hF hη ha hb (hK hu) T).trans (hΩ u hu))
  refine sum_le_sum fun t _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hη t)
  have h := hmono (Q.domain_subset (mirrorProxPredictorOn_mem (F := F) (η := η) hx₀ t)) (hK hu)
  rw [sub_apply] at h
  linarith

end On

/-- **Regret bound of mirror-prox.** If `F` is relatively Lipschitz with constants `(a, b)` on the
feasible set and `0 ≤ η t`, `η t a ≤ 1`, `η t b ≤ 1`, then for every feasible `u` and horizon `T`,
`∑_{t < T} η t F (z t) (z t - u) ≤ D(u, x 0)`. This is [cohen2021], Proposition 1 (constant step
`1 / λ` and `a = b = λ`), for variable steps, two relative Lipschitz constants, a Banach space and a
prox oracle on an arbitrary feasible set; no monotonicity is used. -/
@[cite cohen2021 "Proposition 1 (arXiv v2)" (relation := generalizes),
  convergence (problem := general) (algorithm := mirrorProx) (mode := regret) (rate := "O(1)")]
theorem mirrorProx_weighted_regret_le (hP : P.FirstOrderOptimal) (hx₀ : x₀ ∈ P.feasible)
    (hF : IsRelativelyLipschitzOn P.regularizer a b F P.feasible) (hη : ∀ t, 0 ≤ η t)
    (ha : ∀ t, η t * a ≤ 1) (hb : ∀ t, η t * b ≤ 1) {u : E} (hu : u ∈ P.feasible) (T : ℕ) :
    ∑ t ∈ range T, η t * F (mirrorProxPredictor P F η x₀ t) (mirrorProxPredictor P F η x₀ t - u)
      ≤ P.regularizer.divergence u x₀ := by
  have h := mirrorProxOn_weighted_regret_le (Q := P.toOn) hP.toOn hx₀ hF.toOn hη ha hb hu T
  rwa [mirrorProxPredictorOn_toOn] at h

/-- **Ergodic convergence of mirror-prox.** Let `F` be monotone and relatively Lipschitz with
constants `(a, b)` on the feasible set, `0 ≤ η t`, `η t a ≤ 1`, `η t b ≤ 1`, and let `K` be a set of
feasible test points with `D(u, x 0) ≤ Ω` for `u ∈ K`. Then the Minty gap over `K` of the
`η`-weighted average of the extrapolated points after `T` steps is at most
`Ω / ∑_{t < T} η t`.

This is the deterministic ergodic bound of [juditsky2011], Theorem 2 in arXiv v2.
It differs from the source in that it is stated for a Banach space, a
general Bregman regularizer and a feasible set that need be neither compact nor finite-dimensional,
with relative Lipschitzness in place of Lipschitz continuity and strong convexity, a Minty gap over
an arbitrary test set, and the sharper constant `Ω` in place of `2 Θ`; on the other hand only the
exact-oracle, Lipschitz case (`M = 0`, `σ = 0`) of the source is covered. As in the source the
average is a feasible point when the feasible set is convex (`mirrorProxAverage_mem`). -/
@[main_result, cite juditsky2011 "Theorem 2 (arXiv v2)" (relation := adapted),
  convergence (problem := monotone) (algorithm := mirrorProx) (mode := ergodic)
    (rate := "O(1/∑η_t)")]
theorem mirrorProx_ergodic_minty_gap_le (hP : P.FirstOrderOptimal) (hx₀ : x₀ ∈ P.feasible)
    (hmono : IsMonotoneOn F P.feasible)
    (hF : IsRelativelyLipschitzOn P.regularizer a b F P.feasible) (hη : ∀ t, 0 ≤ η t)
    (ha : ∀ t, η t * a ≤ 1) (hb : ∀ t, η t * b ≤ 1) {K : Set E} (hK : K ⊆ P.feasible) {Ω : ℝ}
    (hΩ : ∀ u ∈ K, P.regularizer.divergence u x₀ ≤ Ω) {T : ℕ}
    (hT : 0 < ∑ t ∈ range T, η t) :
    MintyGapLE F K (mirrorProxAverage P F η x₀ T) (Ω / ∑ t ∈ range T, η t) := by
  have h := mirrorProxOn_ergodic_minty_gap_le (Q := P.toOn) hP.toOn hx₀ hmono hF.toOn hη ha hb hK
    hΩ hT
  rwa [mirrorProxAverageOn_toOn] at h

/-- **`O(1/T)` ergodic rate with a constant step.** With a constant step `η > 0` satisfying
`η a ≤ 1` and `η b ≤ 1`, the Minty gap over `K` of the average of the first `T > 0` extrapolated
points is at most `Ω / (η T)` ([juditsky2011], Theorem 2 in arXiv v2). It differs from the source in
the same way as `mirrorProx_ergodic_minty_gap_le`. -/
@[cite juditsky2011 "Theorem 2 (arXiv v2)" (relation := adapted),
  convergence (problem := monotone) (algorithm := mirrorProx) (mode := ergodic) (rate := "O(1/T)")]
theorem mirrorProx_ergodic_minty_gap_le_const_step {η : ℝ} (hP : P.FirstOrderOptimal)
    (hx₀ : x₀ ∈ P.feasible) (hmono : IsMonotoneOn F P.feasible)
    (hF : IsRelativelyLipschitzOn P.regularizer a b F P.feasible) (hη : 0 < η) (ha : η * a ≤ 1)
    (hb : η * b ≤ 1) {K : Set E} (hK : K ⊆ P.feasible) {Ω : ℝ}
    (hΩ : ∀ u ∈ K, P.regularizer.divergence u x₀ ≤ Ω) {T : ℕ} (hT : 0 < T) :
    MintyGapLE F K (mirrorProxAverage P F (fun _ ↦ η) x₀ T) (Ω / (η * T)) := by
  have hsum : ∑ _t ∈ range T, η = η * T := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
  have h := mirrorProx_ergodic_minty_gap_le (η := fun _ ↦ η) hP hx₀ hmono hF (fun _ ↦ hη.le)
    (fun _ ↦ ha) (fun _ ↦ hb) hK hΩ (T := T) (by rw [hsum]; positivity)
  rwa [hsum] at h

namespace AnchoredGeodesicSpace

variable {Z : Type*} {G : AnchoredGeodesicSpace Z} {S : Set Z} {pair : Z → Z → ℝ} {η L : ℝ}
  {z zp : ℕ → Z}

/-- **Regret bound of mirror-prox in an anchored geodesic space.** Let `S` be closed under the
generalized geodesics of `G`, `pair z' ·` geodesically convex on `S` for every `z' ∈ S` and for
the initial anchor `z' = z 0` (which need not lie in `S`), `η ≥ 0`, `η L ≤ 1`. Let the anchors
`z t` and predictions `zp t` be prox steps in `S`: `zp t` minimizes
`η pair (z t) · + dsq(·, z t) / 2` and `z (t + 1)` minimizes `η pair (zp t) · + dsq(·, z t) / 2`
over `S`, and assume the relative Lipschitz bound of each round. Then for every `w ∈ S`,
`η ∑_{t < T} (pair (zp t) (zp t) - pair (zp t) w) ≤ dsq w (z 0) / 2`. This is [cohen2021],
Proposition 1, adapted: it differs from the source by working in an anchored geodesic geometry
(e.g. Wasserstein space with generalized geodesics) with `dsq / 2` in place of a Bregman
divergence; the two prox inequalities come from minimality of the prox steps through
`AnchoredGeodesicSpace.three_point` ([ambrosio2008]). Convexity of `pair z' ·` is needed only
for feasible `z'` and at the initial anchor (the later anchors are feasible); this covers global
convexity, while requiring it for all `z'` would force affine potentials for bilinear game
pairings on a module (see `AnchoredGeodesicSpace.step_regret_le`). -/
@[cite cohen2021 "Proposition 1 (arXiv v2)" (relation := adapted),
  convergence (problem := general) (algorithm := mirrorProx) (mode := regret) (rate := "O(1)")]
theorem mirrorProx_weighted_regret_le (hS : G.InterpClosed S)
    (hpair : ∀ z' ∈ S, G.GeodesicConvexOn S (pair z')) (hpair₀ : G.GeodesicConvexOn S (pair (z 0)))
    (hη : 0 ≤ η) (hηL : η * L ≤ 1)
    (hpred : ∀ t, zp t ∈ S ∧ IsMinOn (fun y ↦ η * pair (z t) y + G.dsq y (z t) / 2) S (zp t))
    (hcorr : ∀ t, z (t + 1) ∈ S ∧
      IsMinOn (fun y ↦ η * pair (zp t) y + G.dsq y (z t) / 2) S (z (t + 1)))
    (hrel : ∀ t, (pair (zp t) (zp t) - pair (zp t) (z (t + 1))) -
        (pair (z t) (zp t) - pair (z t) (z (t + 1))) ≤
      L * (G.dsq (zp t) (z t) / 2 + G.dsq (z (t + 1)) (zp t) / 2))
    {w : Z} (hw : w ∈ S) (T : ℕ) :
    η * ∑ t ∈ range T, (pair (zp t) (zp t) - pair (zp t) w) ≤ G.dsq w (z 0) / 2 := by
  have h := sum_range_add_le_of_add_le_add (p := 0) (V := fun t ↦ G.dsq w (z t) / 2)
    (a := fun t ↦ η * (pair (zp t) (zp t) - pair (zp t) w)) (fun t ↦ by
      have hz : G.GeodesicConvexOn S (pair (z t)) := by
        cases t with
        | zero => exact hpair₀
        | succ t => exact hpair _ (hcorr t).1
      have := step_regret_le hS hpair hz hη hηL (hpred t).1 (hpred t).2 (hcorr t).1 (hcorr t).2
        (hrel t) hw
      simp only [Pi.zero_apply, add_zero]
      linarith) T
  simp only [Pi.zero_apply, sum_const_zero, add_zero] at h
  rw [mul_sum]
  linarith [div_nonneg (G.dsq_nonneg w (z T)) zero_le_two]

/-- **`O(1/T)` average regret in an anchored geodesic space.** Under the assumptions of
`mirrorProx_weighted_regret_le` with `η > 0` and `T > 0`, the average regret against `w ∈ S` is at
most `dsq w (z 0) / (2 η T)` ([cohen2021], Proposition 1, adapted; it differs from the source as
`mirrorProx_weighted_regret_le` does). -/
@[cite cohen2021 "Proposition 1 (arXiv v2)" (relation := adapted),
  convergence (problem := general) (algorithm := mirrorProx) (mode := regret) (rate := "O(1/T)")]
theorem mirrorProx_average_regret_le (hS : G.InterpClosed S)
    (hpair : ∀ z' ∈ S, G.GeodesicConvexOn S (pair z')) (hpair₀ : G.GeodesicConvexOn S (pair (z 0)))
    (hη : 0 < η) (hηL : η * L ≤ 1)
    (hpred : ∀ t, zp t ∈ S ∧ IsMinOn (fun y ↦ η * pair (z t) y + G.dsq y (z t) / 2) S (zp t))
    (hcorr : ∀ t, z (t + 1) ∈ S ∧
      IsMinOn (fun y ↦ η * pair (zp t) y + G.dsq y (z t) / 2) S (z (t + 1)))
    (hrel : ∀ t, (pair (zp t) (zp t) - pair (zp t) (z (t + 1))) -
        (pair (z t) (zp t) - pair (z t) (z (t + 1))) ≤
      L * (G.dsq (zp t) (z t) / 2 + G.dsq (z (t + 1)) (zp t) / 2))
    {w : Z} (hw : w ∈ S) {T : ℕ} (hT : 0 < T) :
    (T : ℝ)⁻¹ * ∑ t ∈ range T, (pair (zp t) (zp t) - pair (zp t) w) ≤
      G.dsq w (z 0) / (2 * η * T) := by
  have h := mirrorProx_weighted_regret_le hS hpair hpair₀ hη.le hηL hpred hcorr hrel hw T
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [inv_mul_eq_div, div_le_div_iff₀ hT' (by positivity)]
  nlinarith

end AnchoredGeodesicSpace

@[deprecated (since := "2026-12-13")]
alias mirrorProxOn_sum_regret_le := OptimizationDynamics.mirrorProxOn_weighted_regret_le

@[deprecated (since := "2026-12-13")]
alias mirrorProx_sum_regret_le := OptimizationDynamics.mirrorProx_weighted_regret_le

@[deprecated (since := "2026-12-13")]
alias AnchoredGeodesicSpace.mirrorProx_sum_regret_le :=
  OptimizationDynamics.AnchoredGeodesicSpace.mirrorProx_weighted_regret_le

@[deprecated (since := "2026-12-13")]
alias mirrorProxOn_mintyGapLE_average := OptimizationDynamics.mirrorProxOn_ergodic_minty_gap_le

@[deprecated (since := "2026-12-13")]
alias mirrorProx_mintyGapLE_average := OptimizationDynamics.mirrorProx_ergodic_minty_gap_le

@[deprecated (since := "2026-12-13")]
alias mirrorProx_mintyGapLE_average_of_const :=
  OptimizationDynamics.mirrorProx_ergodic_minty_gap_le_const_step

@[deprecated (since := "2026-12-13")]
alias AnchoredGeodesicSpace.mirrorProx_weightedRegret_le :=
  OptimizationDynamics.AnchoredGeodesicSpace.mirrorProx_weighted_regret_le

@[deprecated (since := "2026-12-13")]
alias mirrorProxOn_ergodicMintyGap_le := OptimizationDynamics.mirrorProxOn_ergodic_minty_gap_le

@[deprecated (since := "2026-12-13")]
alias mirrorProxOn_weightedRegret_le := OptimizationDynamics.mirrorProxOn_weighted_regret_le

@[deprecated (since := "2026-12-13")]
alias mirrorProx_ergodicMintyGap_le := OptimizationDynamics.mirrorProx_ergodic_minty_gap_le

@[deprecated (since := "2026-12-13")]
alias mirrorProx_ergodicMintyGap_le_constStep :=
  OptimizationDynamics.mirrorProx_ergodic_minty_gap_le_const_step

@[deprecated (since := "2026-12-13")]
alias mirrorProx_weightedRegret_le := OptimizationDynamics.mirrorProx_weighted_regret_le

end OptimizationDynamics
