/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MirrorProx.Stochastic.Ergodic
public import OptimizationDynamics.Probability.OracleNoise
public import OptimizationDynamics.VI.Gap
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Probability.MartingaleDifference

/-!
# Expected ergodic gap of stochastic Mirror-Prox

The weighted average of the predictors has a Minty gap controlled by an integrable majorant.
The noise pairing with the adapted auxiliary iterate has zero mean. For constant steps, bounded
second moments give the usual sum of a deterministic `1 / (T γ)` term and a noise term of order `γ`.

## References

* [juditsky2011], Theorem 1(i) (arXiv v2).
-/

public section

open MeasureTheory Finset

namespace OptimizationDynamics

namespace IsStochasticMirrorProxOn

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {mΩ : MeasurableSpace Ω}
  {μ : Measure Ω} {P : ProxOracleOn E} {F : E → StrongDual ℝ E} {η : ℕ → ℝ}
  {ξ₁ ξ₂ : ℕ → Ω → StrongDual ℝ E} {x z y : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {a b θ c Θ : ℝ}

/-- **The ergodic gap of stochastic mirror-prox in expectation.** Let `F` be monotone on the
feasible set and relatively Lipschitz with constants `(a, b)` on the domain, the regularizer
`(c, 2)`-coercive, the steps `η t ≥ 0` with `η t a ≤ 1`, `η t b + θ ≤ 1`, the error difference
absorbed by a penalty `π t`, and the update errors `ξ₂` centered oracle noise. Let `y` be a ghost
iterate for `ξ₂`, adapted to `ℱ`, and let `Θ` bound `D(u, x 0)` and `D(u, y 0)` for every feasible
`u`. If the penalties, `‖ξ₂ t‖²` and the pairings `ξ₂ t (y t - z t)` are integrable and
`Λ = ∑ t < T, η t > 0`, then there is an integrable random variable `G` such that the averaged
extrapolated point `z̄ = Λ⁻¹ ∑ t < T, η t z t` has Minty gap at most `G` on the feasible set at
every sample, and
`E G = (2 Θ + ∑ t < T, E π t + ∑ t < T, η t² E ‖ξ₂ t‖² / (4 c)) / Λ`.

This differs from [juditsky2011], Theorem 1(i) (arXiv v2), by using relative Lipschitzness,
set-relative Bregman prox oracles, and general step sizes. The update oracle is unbiased given the
query, and the first call enters through the absorbed penalty. The gap has an integrable majorant.
The auxiliary iterate `y` is the sequence of [juditsky2011], equation (64).
When the prox map is jointly
continuous on the domain,
`IsStochasticMirrorProxOn.expected_ergodic_gap_le_of_continuous_prox` constructs it from
`y 0 = x 0` (`ghostIterate`). -/
@[main_result, cite juditsky2011 "Theorem 1(i) (arXiv v2)" (relation := adapted),
  convergence (problem := monotone) (algorithm := mirrorProx) (mode := inExpectation)
    (rate := "ergodic: E Minty gap(z̄_T) ≤ (2Θ + Σ E π + Σ η² E‖ξ₂‖²/(4c)) / Σ η")]
theorem expected_ergodic_gap_le [IsProbabilityMeasure μ]
    (h : IsStochasticMirrorProxOn P F η ξ₁ ξ₂ x z) (hnoise : IsCenteredOracleNoise μ ℱ z ξ₂)
    (hP : P.FirstOrderOptimal) (hF : P.regularizer.IsRelativelyLipschitzOn a b F P.domain)
    (hmono : IsMonotoneOn F P.feasible) (hη : ∀ t, 0 ≤ η t) (ha : ∀ t, η t * a ≤ 1)
    (hb : ∀ t, η t * b + θ ≤ 1) {π : ℕ → Ω → ℝ}
    (habs : ∀ t ω, η t * (ξ₁ t ω - ξ₂ t ω) (x (t + 1) ω - z t ω) ≤
      θ * P.regularizer.divergence (x (t + 1) ω) (z t ω) + π t ω)
    (hψ : P.regularizer.CoercivePowerOn c 2) (hc : 0 < c) (hy : IsGhostIterateOn P η ξ₂ y)
    (hyad : StronglyAdapted ℱ y)
    (hΘx : ∀ u ∈ P.feasible, ∀ ω, P.regularizer.divergence u (x 0 ω) ≤ Θ)
    (hΘy : ∀ u ∈ P.feasible, ∀ ω, P.regularizer.divergence u (y 0 ω) ≤ Θ)
    (hπ : ∀ t, Integrable (π t) μ) (hξ : ∀ t, Integrable (fun ω ↦ ‖ξ₂ t ω‖ ^ 2) μ)
    (hpair : ∀ t, Integrable (fun ω ↦ ξ₂ t ω (y t ω - z t ω)) μ) {T : ℕ}
    (hΛ : 0 < ∑ t ∈ range T, η t) :
    ∃ G : Ω → ℝ, Integrable G μ ∧
      (∀ ω, MintyGapLE F P.feasible
        ((∑ t ∈ range T, η t)⁻¹ • ∑ t ∈ range T, η t • z t ω) (G ω)) ∧
      ∫ ω, G ω ∂μ = (2 * Θ + ∑ t ∈ range T, ∫ ω, π t ω ∂μ +
        ∑ t ∈ range T, η t ^ 2 * (∫ ω, ‖ξ₂ t ω‖ ^ 2 ∂μ) / (4 * c)) / ∑ t ∈ range T, η t := by
  set Λ := ∑ t ∈ range T, η t
  set G : Ω → ℝ := fun ω ↦ (2 * Θ + ∑ t ∈ range T, π t ω +
    ∑ t ∈ range T, η t ^ 2 * ‖ξ₂ t ω‖ ^ 2 / (4 * c) +
    ∑ t ∈ range T, η t * ξ₂ t ω (y t ω - z t ω)) / Λ
  have hI₁ : Integrable (fun ω ↦ ∑ t ∈ range T, π t ω) μ := integrable_finsetSum _ fun t _ ↦ hπ t
  have hI₂ : Integrable (fun ω ↦ ∑ t ∈ range T, η t ^ 2 * ‖ξ₂ t ω‖ ^ 2 / (4 * c)) μ :=
    integrable_finsetSum _ fun t _ ↦ ((hξ t).const_mul _).div_const _
  have hI₃ : Integrable (fun ω ↦ ∑ t ∈ range T, η t * ξ₂ t ω (y t ω - z t ω)) μ :=
    integrable_finsetSum _ fun t _ ↦ (hpair t).const_mul _
  have hI : Integrable G μ :=
    ((((integrable_const (2 * Θ)).add hI₁).add hI₂).add hI₃).div_const Λ
  have hzero : ∀ t, ∫ ω, ξ₂ t ω (y t ω - z t ω) ∂μ = 0 := fun t ↦
    integral_apply_eq_zero (ℱ.le t) ((hyad t).sub (hnoise.query_adapted t)) (hpair t)
      (hnoise.integrable t) (hnoise.condExp_eq_zero t)
  refine ⟨G, hI, fun ω u hu ↦ ?_, ?_⟩
  · have key := h.sum_mul_apply_sum_smul_sub_le hP hF hmono hη ha hb habs hψ hc hy hu ω hΛ
    have hx := hΘx u hu ω
    have hy' := hΘy u hu ω
    rw [le_div_iff₀ hΛ]
    linarith
  · have hA : Integrable (fun ω ↦ 2 * Θ + ∑ t ∈ range T, π t ω) μ :=
      (integrable_const _).add hI₁
    have hB : Integrable (fun ω ↦ 2 * Θ + ∑ t ∈ range T, π t ω +
        ∑ t ∈ range T, η t ^ 2 * ‖ξ₂ t ω‖ ^ 2 / (4 * c)) μ := hA.add hI₂
    have h₃ : ∫ ω, ∑ t ∈ range T, η t * ξ₂ t ω (y t ω - z t ω) ∂μ = 0 := by
      rw [integral_finsetSum _ fun t _ ↦ (hpair t).const_mul _]
      exact sum_eq_zero fun t _ ↦ by rw [integral_const_mul, hzero t, mul_zero]
    have h₂ : ∫ ω, ∑ t ∈ range T, η t ^ 2 * ‖ξ₂ t ω‖ ^ 2 / (4 * c) ∂μ =
        ∑ t ∈ range T, η t ^ 2 * (∫ ω, ‖ξ₂ t ω‖ ^ 2 ∂μ) / (4 * c) := by
      rw [integral_finsetSum _ fun t _ ↦ ((hξ t).const_mul _).div_const _]
      exact sum_congr rfl fun t _ ↦ by rw [integral_div, integral_const_mul]
    have h₁ : ∫ ω, ∑ t ∈ range T, π t ω ∂μ = ∑ t ∈ range T, ∫ ω, π t ω ∂μ :=
      integral_finsetSum _ fun t _ ↦ hπ t
    change ∫ ω, (2 * Θ + ∑ t ∈ range T, π t ω +
      ∑ t ∈ range T, η t ^ 2 * ‖ξ₂ t ω‖ ^ 2 / (4 * c) +
      ∑ t ∈ range T, η t * ξ₂ t ω (y t ω - z t ω)) / Λ ∂μ = _
    rw [integral_div, integral_add hB hI₃, integral_add hA hI₂,
      integral_add (integrable_const _) hI₁,
      h₁, h₂, h₃, integral_const, probReal_univ, one_smul, add_zero]

/-- **The ergodic gap without a user-supplied ghost iterate.** Under the assumptions of
`IsStochasticMirrorProxOn.expected_ergodic_gap_le`, if the prox map is jointly
continuous on `domain × StrongDual ℝ E` and the initial point `x 0` is known at time `0`, the ghost
iterate can be taken to be `ghostIterate P η ξ₂ (x 0)`, started at the initial point of the
algorithm (it is then adapted, `stronglyAdapted_ghostIterate`), and `Θ` need only bound the
divergences from `x 0`:
`E G = (2 Θ + ∑ t < T, E π t + ∑ t < T, η t² E ‖ξ₂ t‖² / (4 c)) / Λ`.
The integrability of the pairings `ξ₂ t (y t - z t)` remains a hypothesis (it holds for instance
on a bounded domain with integrable errors). This is [juditsky2011], Theorem 1(i) (arXiv v2),
adapted; it differs from the source as
`IsStochasticMirrorProxOn.expected_ergodic_gap_le` does. -/
@[cite juditsky2011 "Theorem 1(i) (arXiv v2)" (relation := adapted),
  convergence (problem := monotone) (algorithm := mirrorProx) (mode := inExpectation)
    (rate := "ergodic: E Minty gap(z̄_T) ≤ (2Θ + Σ E π + Σ η² E‖ξ₂‖²/(4c)) / Σ η")]
theorem expected_ergodic_gap_le_of_continuous_prox [IsProbabilityMeasure μ]
    (h : IsStochasticMirrorProxOn P F η ξ₁ ξ₂ x z) (hnoise : IsCenteredOracleNoise μ ℱ z ξ₂)
    (hP : P.FirstOrderOptimal) (hF : P.regularizer.IsRelativelyLipschitzOn a b F P.domain)
    (hmono : IsMonotoneOn F P.feasible) (hη : ∀ t, 0 ≤ η t) (ha : ∀ t, η t * a ≤ 1)
    (hb : ∀ t, η t * b + θ ≤ 1) {π : ℕ → Ω → ℝ}
    (habs : ∀ t ω, η t * (ξ₁ t ω - ξ₂ t ω) (x (t + 1) ω - z t ω) ≤
      θ * P.regularizer.divergence (x (t + 1) ω) (z t ω) + π t ω)
    (hψ : P.regularizer.CoercivePowerOn c 2) (hc : 0 < c)
    (hprox : ContinuousOn (fun p : E × StrongDual ℝ E ↦ P.prox p.1 p.2) (P.domain ×ˢ Set.univ))
    (hx0 : StronglyMeasurable[ℱ 0] (x 0))
    (hΘx : ∀ u ∈ P.feasible, ∀ ω, P.regularizer.divergence u (x 0 ω) ≤ Θ)
    (hπ : ∀ t, Integrable (π t) μ) (hξ : ∀ t, Integrable (fun ω ↦ ‖ξ₂ t ω‖ ^ 2) μ)
    (hpair : ∀ t, Integrable (fun ω ↦ ξ₂ t ω (ghostIterate P η ξ₂ (x 0) t ω - z t ω)) μ) {T : ℕ}
    (hΛ : 0 < ∑ t ∈ range T, η t) :
    ∃ G : Ω → ℝ, Integrable G μ ∧
      (∀ ω, MintyGapLE F P.feasible
        ((∑ t ∈ range T, η t)⁻¹ • ∑ t ∈ range T, η t • z t ω) (G ω)) ∧
      ∫ ω, G ω ∂μ = (2 * Θ + ∑ t ∈ range T, ∫ ω, π t ω ∂μ +
        ∑ t ∈ range T, η t ^ 2 * (∫ ω, ‖ξ₂ t ω‖ ^ 2 ∂μ) / (4 * c)) / ∑ t ∈ range T, η t :=
  h.expected_ergodic_gap_le hnoise hP hF hmono hη ha hb habs hψ hc
    (isGhostIterateOn_ghostIterate h.mem_zero)
    (stronglyAdapted_ghostIterate hprox hx0 h.mem_zero hnoise.stronglyMeasurable) hΘx hΘx hπ hξ
    hpair hΛ

/-- **The ergodic gap with a constant step.** Under the assumptions of
`IsStochasticMirrorProxOn.expected_ergodic_gap_le` with a constant step `γ > 0`
(`γ a ≤ 1`, `γ b + θ ≤ 1`, `θ > 0`), the quadratic absorption of the error difference, and
`E ‖ξ₁ t - ξ₂ t‖² ≤ σ₁₂²`, `E ‖ξ₂ t‖² ≤ σ₂²` with `ξ₁ t - ξ₂ t ∈ L²`, after `T ≥ 1` rounds the
Minty gap of the average is bounded by an integrable `G` with
`E G ≤ 2 Θ / (T γ) + γ (σ₁₂² / (4 θ c) + σ₂² / (4 c))`: the `O(Θ / (T γ) + γ σ²)` bound of
[juditsky2011], Theorem 1(i) (arXiv v2), adapted; it differs from the source as
`IsStochasticMirrorProxOn.expected_ergodic_gap_le` does. -/
@[cite juditsky2011 "Theorem 1(i) (arXiv v2)" (relation := adapted),
  convergence (problem := monotone) (algorithm := mirrorProx) (mode := inExpectation)
    (rate := "Expected ergodic Minty gap bounded by O(Θ/(Tγ) + γσ²)")]
theorem expected_ergodic_gap_le_const_step [IsProbabilityMeasure μ] {γ : ℝ}
    (h : IsStochasticMirrorProxOn P F (fun _ ↦ γ) ξ₁ ξ₂ x z)
    (hnoise : IsCenteredOracleNoise μ ℱ z ξ₂) (hP : P.FirstOrderOptimal)
    (hF : P.regularizer.IsRelativelyLipschitzOn a b F P.domain)
    (hmono : IsMonotoneOn F P.feasible) (hγ : 0 < γ) (ha : γ * a ≤ 1) (hb : γ * b + θ ≤ 1)
    (hθ : 0 < θ) (hψ : P.regularizer.CoercivePowerOn c 2) (hc : 0 < c)
    (hy : IsGhostIterateOn P (fun _ ↦ γ) ξ₂ y) (hyad : StronglyAdapted ℱ y)
    (hΘx : ∀ u ∈ P.feasible, ∀ ω, P.regularizer.divergence u (x 0 ω) ≤ Θ)
    (hΘy : ∀ u ∈ P.feasible, ∀ ω, P.regularizer.divergence u (y 0 ω) ≤ Θ)
    (hξ₁₂ : ∀ t, MemLp (fun ω ↦ ξ₁ t ω - ξ₂ t ω) 2 μ) {σ₁₂ σ₂ : ℝ}
    (hσ₁₂ : ∀ t, ∫ ω, ‖ξ₁ t ω - ξ₂ t ω‖ ^ 2 ∂μ ≤ σ₁₂ ^ 2)
    (hξ : ∀ t, Integrable (fun ω ↦ ‖ξ₂ t ω‖ ^ 2) μ) (hσ₂ : ∀ t, ∫ ω, ‖ξ₂ t ω‖ ^ 2 ∂μ ≤ σ₂ ^ 2)
    (hpair : ∀ t, Integrable (fun ω ↦ ξ₂ t ω (y t ω - z t ω)) μ) {T : ℕ} (hT : 0 < T) :
    ∃ G : Ω → ℝ, Integrable G μ ∧
      (∀ ω, MintyGapLE F P.feasible
        ((∑ _t ∈ range T, γ)⁻¹ • ∑ t ∈ range T, γ • z t ω) (G ω)) ∧
      ∫ ω, G ω ∂μ ≤ 2 * Θ / (T * γ) + γ * (σ₁₂ ^ 2 / (4 * θ * c) + σ₂ ^ 2 / (4 * c)) := by
  have habs : ∀ t ω, γ * (ξ₁ t ω - ξ₂ t ω) (x (t + 1) ω - z t ω) ≤
      θ * P.regularizer.divergence (x (t + 1) ω) (z t ω) +
        γ ^ 2 * ‖ξ₁ t ω - ξ₂ t ω‖ ^ 2 / (4 * θ * c) := fun t ω ↦
    P.regularizer.mul_apply_le_of_coercivePowerOn_two hψ hc hθ
      (P.domain_subset (h.mem (t + 1) ω)) (h.predictor_mem t ω) _ _
  have hπ : ∀ t, Integrable (fun ω ↦ γ ^ 2 * ‖ξ₁ t ω - ξ₂ t ω‖ ^ 2 / (4 * θ * c)) μ := fun t ↦
    (((hξ₁₂ t).integrable_norm_pow two_ne_zero).const_mul _).div_const _
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hΛ : 0 < ∑ _t ∈ range T, γ := by
    simp only [sum_const, card_range, nsmul_eq_mul]
    positivity
  obtain ⟨G, hG, hgap, hint⟩ := h.expected_ergodic_gap_le hnoise hP hF hmono
    (fun _ ↦ hγ.le) (fun _ ↦ ha) (fun _ ↦ hb) habs hψ hc hy hyad hΘx hΘy hπ hξ hpair hΛ
  refine ⟨G, hG, hgap, ?_⟩
  rw [hint]
  have hsum₁ : ∑ t ∈ range T, ∫ ω, γ ^ 2 * ‖ξ₁ t ω - ξ₂ t ω‖ ^ 2 / (4 * θ * c) ∂μ ≤
      T * (γ ^ 2 * σ₁₂ ^ 2 / (4 * θ * c)) := by
    refine (sum_le_sum (g := fun _ ↦ γ ^ 2 * σ₁₂ ^ 2 / (4 * θ * c)) fun t _ ↦ ?_).trans
      (by simp)
    rw [integral_div, integral_const_mul]
    gcongr
    exact hσ₁₂ t
  have hsum₂ : ∑ t ∈ range T, γ ^ 2 * (∫ ω, ‖ξ₂ t ω‖ ^ 2 ∂μ) / (4 * c) ≤
      T * (γ ^ 2 * σ₂ ^ 2 / (4 * c)) := by
    refine (sum_le_sum (g := fun _ ↦ γ ^ 2 * σ₂ ^ 2 / (4 * c)) fun t _ ↦ ?_).trans (by simp)
    gcongr
    exact hσ₂ t
  simp only [sum_const, card_range, nsmul_eq_mul]
  rw [div_le_iff₀ (by positivity)]
  have e : (2 * Θ / (T * γ) + γ * (σ₁₂ ^ 2 / (4 * θ * c) + σ₂ ^ 2 / (4 * c))) * (T * γ) =
      2 * Θ + T * (γ ^ 2 * σ₁₂ ^ 2 / (4 * θ * c)) + T * (γ ^ 2 * σ₂ ^ 2 / (4 * c)) := by
    field_simp
    ring
  rw [e]
  linarith

end IsStochasticMirrorProxOn

@[deprecated (since := "2026-12-13")]
alias IsStochasticMirrorProxOn.exists_integrable_mintyGapLE_average :=
  IsStochasticMirrorProxOn.expected_ergodic_gap_le

@[deprecated (since := "2026-12-13")]
alias IsStochasticMirrorProxOn.exists_integrable_mintyGapLE_average_of_continuousOn :=
  IsStochasticMirrorProxOn.expected_ergodic_gap_le_of_continuous_prox

@[deprecated (since := "2026-12-13")]
alias IsStochasticMirrorProxOn.exists_integrable_mintyGapLE_average_of_const :=
  IsStochasticMirrorProxOn.expected_ergodic_gap_le_const_step

@[deprecated (since := "2026-12-13")]
alias IsStochasticMirrorProxOn.expectedErgodicGap_le_of_continuousOn :=
  OptimizationDynamics.IsStochasticMirrorProxOn.expected_ergodic_gap_le_of_continuous_prox

@[deprecated (since := "2026-12-13")]
alias IsStochasticMirrorProxOn.expectedErgodicGap_le :=
  OptimizationDynamics.IsStochasticMirrorProxOn.expected_ergodic_gap_le

@[deprecated (since := "2026-12-13")]
alias IsStochasticMirrorProxOn.expectedErgodicGap_le_constStep :=
  OptimizationDynamics.IsStochasticMirrorProxOn.expected_ergodic_gap_le_const_step

@[deprecated (since := "2026-12-13")]
alias IsStochasticMirrorProxOn.expectedErgodicGap_le_of_continuousProx :=
  OptimizationDynamics.IsStochasticMirrorProxOn.expected_ergodic_gap_le_of_continuous_prox

end OptimizationDynamics
