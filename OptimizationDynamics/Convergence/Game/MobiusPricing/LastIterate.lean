/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.TransportDamping.PowerDecay
public import OptimizationDynamics.Dynamics.MobiusPricing.MetricFlow
public import OptimizationDynamics.Dynamics.MobiusPricing.Stationary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.ReduceModChar
import OptimizationDynamics.Dynamics.MobiusPricing.Barriers
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Uniform last-iterate convergence of typewise mirror flow in Möbius pricing games

Continuity of the anchor permits cutting off types near the upper boundary.
On the remaining compact type interval positive damping gives an exponential
envelope. A power growth condition yields the quantitative uniform rate.
-/

public section

namespace OptimizationDynamics.Game.MobiusPricing

open Set Filter Topology

open Set Filter Topology PDE.Viscosity TransportDamping

namespace PricingGame

variable {G : PricingGame} {φ : ℝ → ℝ → ℝ} {φmin φmax L : ℝ}

/-- **Theorem 1(ii), uniform convergence in every separable geometry.** The bound applies to
a supplied global metric solution. See [bichler2026]. -/
@[main_result, cite bichler2026 "Theorem 1(ii), global uniform convergence"
       (relation := exact),
      convergence (problem := mobiusPricing) (algorithm := mirrorFlow) (mode := lastIterate)]
theorem IsMetricSolution.last_iterate_convergence (hφ : SeparableMetric G.μ φ φmin φmax L) {b
  : ℝ → ℝ}
    {β : ℝ → ℝ → ℝ} (hβ : G.IsMetricSolution φ b β) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ c ∈ Icc (0 : ℝ) 1, |β t c - G.rest c| ≤ ε := by
  rcases eq_or_lt_of_le G.R_nonneg with hR0 | hR
  · refine ⟨0, le_rfl, fun t ht c hc ↦ ?_⟩
    rw [hβ.eq_rest_of_R_eq_zero hR0.symm t ht c hc, sub_self, abs_zero]
    exact hε.le
  · have hcont : ContinuousWithinAt G.μ (Icc 0 1) 1 := G.hμc 1 ⟨zero_le_one, le_rfl⟩
    rw [Metric.continuousWithinAt_iff] at hcont
    obtain ⟨δ, hδ, hδμ⟩ := hcont (ε / 2) (half_pos hε)
    set d := max 0 (1 - δ / 2) with hddef
    have hd : d ∈ Ico (0 : ℝ) 1 := ⟨le_max_left _ _, max_lt one_pos (by linarith)⟩
    have hwd : G.w d ≤ ε / 2 := by
      have hdist : dist d 1 < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor
        · have : 1 - δ / 2 ≤ d := le_max_right _ _
          linarith
        · linarith [hd.2]
      have h := hδμ (Ico_subset_Icc_self hd) hdist
      rw [Real.dist_eq, abs_lt] at h
      unfold PricingGame.w
      linarith [h.1]
    obtain ⟨c₀, hc₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hd.1)
      (G.hAc.mono (Icc_subset_Icc le_rfl hd.2.le))
    set a := G.A c₀ with hadef
    have ha : 0 < a := G.hApos c₀ ⟨hc₀.1, hc₀.2.trans_lt hd.2⟩
    have haA : ∀ c ∈ Icc (0 : ℝ) d, a ≤ G.A c := fun c hc ↦ hmin hc
    have hcut := hβ.cutoff hφ hd ha haA hR
    have hlam : 0 < φmin * a / G.R := div_pos (mul_pos hφ.min_pos ha) hR
    have htend : Tendsto (fun t : ℝ ↦ G.R * Real.exp (-(φmin * a / G.R) * t)) atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hlam))).const_mul G.R
      simp only [mul_zero] at h
      convert h using 2
      simp [neg_mul, Function.comp]
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 (ε / 2) (half_pos hε))
    refine ⟨max 0 T₀, le_max_left _ _, fun t ht c hc ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
    have h1 := hcut t ht0 c hc
    have h2 := hT₀ t ((le_max_right _ _).trans ht)
    linarith

/-! ### Theorem 1(ii): power rates -/

/-- **Theorem 1(ii), power rates, in every separable geometry.**  If `A ≥ a w^p` with `a > 0` and
real `p ≥ 1`, the error is at most `powerDecay p (φmin a) R t`, that is, `R e^{−φmin a t}` for
`p = 1` and `R (1 + (p − 1) φmin a R^{p−1} t)^{−1/(p−1)}` for `p > 1`.
See [bichler2026]. -/
@[main_result, cite bichler2026 "Theorem 1(ii), power-rate bound"
       (relation := specializes),
      convergence (problem := mobiusPricing) (algorithm := mirrorFlow) (mode := lastIterate)
        (rate := "Exponential for p = 1; O(t^(-1/(p-1))) for p > 1")]
theorem IsMetricSolution.power_rate (hφ : SeparableMetric G.μ φ φmin φmax L) {b : ℝ → ℝ}
    {β : ℝ → ℝ → ℝ} (hβ : G.IsMetricSolution φ b β) {p a : ℝ} (hp : 1 ≤ p) (ha : 0 < a)
    (hgrowth : ∀ c ∈ Ico (0 : ℝ) 1, a * G.w c ^ p ≤ G.A c) :
    ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Icc (0 : ℝ) 1,
      |β t c - G.rest c| ≤ powerDecay p (φmin * a) G.R t := by
  have hR0 := G.R_nonneg
  have hma : 0 ≤ φmin * a := (mul_pos hφ.min_pos ha).le
  rcases eq_or_lt_of_le hR0 with hR | hR
  · intro t ht c hc
    rw [hβ.eq_rest_of_R_eq_zero hR.symm t ht c hc, sub_self, abs_zero]
    exact powerDecay_nonneg hp hma hR0 ht
  · have hgrowth' : ∀ c ∈ Ico (0 : ℝ) 1, φmin * a * G.w c ^ p ≤ φmin * G.A c := by
      intro c hc
      have := mul_le_mul_of_nonneg_left (hgrowth c hc) hφ.min_pos.le
      linarith
    refine hβ.envelope hφ (fun t ht ↦ powerDecay_hasDerivAt hp hma hR0 ht)
      (fun t ht ↦ powerDecay_pos hp hma hR ht) (by simp) ?_
    intro t ht c hc hle
    have h := power_envelope_criterion hp hma hR0 hgrowth' t ht c hc hle
    rw [neg_neg]
    linarith

end PricingGame

end OptimizationDynamics.Game.MobiusPricing
