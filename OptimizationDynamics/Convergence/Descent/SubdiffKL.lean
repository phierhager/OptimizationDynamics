/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.Calculus.SubdiffKL
import OptimizationDynamics.Convergence.Descent.KurdykaLojasiewicz
import OptimizationDynamics.Foundations.Topology.AsymptoticCompactness
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Critical convergence from pointwise subdifferential KL inequalities

Local intrinsic KL inequalities on a compact constant finite level set construct the
uniform inequality needed by the existing finite-length theorem. Actual norm-limiting
subgradients satisfy the relative-error estimate. Energy convergence is retained when
passing their graph to the limit. No ambient completeness or supplied limit is needed.
-/

public section

open Filter Set Topology
open OptimizationDynamics.VariationalAnalysis

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Intrinsic KL finite length.** Pointwise KL inequalities on a nonempty compact finite
level set, attraction to that set, sufficient decrease, and relative error for actual
norm-limiting subgradients yield summable step lengths and a Cauchy sequence.
This differs from [attouch2013], Theorem 2.9, by deriving the uniform inequality from the
local properties on an attracting compact constant level set in an arbitrary real normed
space, with no continuity assumption away from that set. -/
@[main_result, cite attouch2013 "Theorem 2.9, intrinsic finite length" (relation := adapted),
  convergence (problem := kurdykaLojasiewicz) (algorithm := sufficientDecrease)
    (mode := lastIterate) (rate := "Finite length from local subdifferential KL")]
theorem subdiffKL_finite_length_of_local_compact
    {φ : E → EReal} {C : Set E} {c a b : ℝ} {x : ℕ → E} {ξ : ℕ → E →L[ℝ] ℝ}
    (hC : IsCompact C) (hne : C.Nonempty) (hconst : ∀ z ∈ C, φ z = (c : EReal))
    (hlocal : ∀ z ∈ C, HasLocalSubdiffKLAt φ z) (ha : 0 < a) (hb : 0 < b)
    (hmem : ∀ n, ξ n ∈ limitingSubdiff φ (x n))
    (hdec : ∀ n, a * dist (x n) (x (n + 1)) ^ 2 ≤
      (φ (x n)).toReal - (φ (x (n + 1))).toReal)
    (herr : ∀ n, ‖ξ (n + 1)‖ ≤ b * dist (x n) (x (n + 1)))
    (hdist : Tendsto (fun n ↦ Metric.infDist (x n) C) atTop (𝓝 0))
    (henergy : Tendsto (fun n ↦ (φ (x n)).toReal) atTop (𝓝 c)) :
    Summable (fun n ↦ dist (x n) (x (n + 1))) ∧ CauchySeq x := by
  obtain ⟨ε, hε, η, ψ, hkl⟩ := exists_uniform_subdiffKL_of_isCompact hC hne hconst hlocal
  have hanti : Antitone (fun n ↦ (φ (x n)).toReal) := antitone_nat_of_succ_le fun n ↦
    sub_nonneg.mp ((mul_nonneg ha.le (sq_nonneg _)).trans (hdec n))
  have hgap : ∀ n, 0 ≤ (φ (x n)).toReal - c := by
    intro n
    exact sub_nonneg.mpr (le_of_tendsto henergy
      ((eventually_ge_atTop n).mono fun _ hk ↦ hanti hk))
  have htail : ∀ᶠ n in atTop,
      (φ (x (n + 1))).toReal - c < η ∧
      (0 < (φ (x (n + 1))).toReal - c →
        1 ≤ deriv ψ ((φ (x (n + 1))).toReal - c) * ‖ξ (n + 1)‖) := by
    have hnear := (hdist.comp (tendsto_add_atTop_nat 1)).eventually (eventually_lt_nhds hε)
    have hval := (henergy.comp (tendsto_add_atTop_nat 1)).eventually
      (eventually_lt_nhds (lt_add_of_pos_right c hkl.1.eta_pos))
    filter_upwards [hnear, hval] with n hn hv
    change Metric.infDist (x (n + 1)) C < ε at hn
    change (φ (x (n + 1))).toReal < c + η at hv
    refine ⟨by linarith, fun hp ↦ ?_⟩
    exact hkl.2 (x (n + 1)) hn (hmem _).1 (hmem _).2.1
      ⟨by linarith, hv⟩ (ξ (n + 1)) (hmem _)
  refine kurdykaLojasiewicz_finite_length (E := fun n ↦ (φ (x n)).toReal - c)
    (slope := fun n ↦ ‖ξ n‖) ha hb hgap ?_ herr hkl.1.concaveOn
    (fun _ hr ↦ hkl.1.nonneg hr) (fun _ hr ↦ (hkl.1.differentiableAt hr).hasDerivAt)
    (fun _ hr ↦ (hkl.1.deriv_pos hr).le) htail
  intro n
  simpa only [sub_sub_sub_cancel_right] using hdec n

/-- **Intrinsic KL convergence to a critical point.** The whole descent trajectory has
finite length and converges to an actual point of the attracting compact level set, with
zero in its norm-limiting subdifferential. The energy limit matches the finite value at
that point before graph closure is applied.
This differs from [attouch2013], Theorem 2.9, by using local KL on an attracting compact
constant level set and actual norm-limiting subgradients on arbitrary real normed spaces,
without ambient completeness or a supplied convergence or criticality witness. -/
@[main_result, cite attouch2013 "Theorem 2.9, critical convergence" (relation := adapted),
  convergence (problem := kurdykaLojasiewicz) (algorithm := sufficientDecrease)
    (mode := lastIterate) (rate := "Finite length and critical convergence")]
theorem subdiffKL_critical_convergence_of_local_compact
    {φ : E → EReal} {C : Set E} {c a b : ℝ} {x : ℕ → E} {ξ : ℕ → E →L[ℝ] ℝ}
    (hC : IsCompact C) (hne : C.Nonempty) (hconst : ∀ z ∈ C, φ z = (c : EReal))
    (hlocal : ∀ z ∈ C, HasLocalSubdiffKLAt φ z) (ha : 0 < a) (hb : 0 < b)
    (hmem : ∀ n, ξ n ∈ limitingSubdiff φ (x n))
    (hdec : ∀ n, a * dist (x n) (x (n + 1)) ^ 2 ≤
      (φ (x n)).toReal - (φ (x (n + 1))).toReal)
    (herr : ∀ n, ‖ξ (n + 1)‖ ≤ b * dist (x n) (x (n + 1)))
    (hdist : Tendsto (fun n ↦ Metric.infDist (x n) C) atTop (𝓝 0))
    (henergy : Tendsto (fun n ↦ (φ (x n)).toReal) atTop (𝓝 c)) :
    Summable (fun n ↦ dist (x n) (x (n + 1))) ∧
      ∃ z ∈ C, Tendsto x atTop (𝓝 z) ∧ (0 : E →L[ℝ] ℝ) ∈ limitingSubdiff φ z := by
  obtain ⟨hsum, hcauchy⟩ := subdiffKL_finite_length_of_local_compact
    hC hne hconst hlocal ha hb hmem hdec herr hdist henergy
  obtain ⟨z, hz, hlim⟩ :=
    hC.exists_tendsto_of_cauchySeq_of_tendsto_infDist_zero hne hcauchy hdist
  have hξtail : Tendsto (fun n ↦ ξ (n + 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) herr
      (by simpa using hsum.tendsto_atTop_zero.const_mul b)
  have hξ : Tendsto ξ atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).mp hξtail
  refine ⟨hsum, z, hz, hlim, mem_limitingSubdiff_of_tendsto ?_ ?_ hmem hlim ?_ hξ⟩
  · rw [hconst z hz]
    exact EReal.coe_ne_bot c
  · rw [hconst z hz]
    exact EReal.coe_ne_top c
  · simpa only [hconst z hz, EReal.toReal_coe] using henergy

end OptimizationDynamics
