/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.VariationalStability
public import OptimizationDynamics.Geometry.BregmanOn
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Probability.RobbinsSiegmund

/-!
# Almost-sure dissipation bounds for stochastic mirror descent

At a Minty solution a pathwise mirror descent Lyapunov inequality controls the loss of energy.
Summable perturbations and a convergent noise martingale give almost-sure energy convergence and
summable weighted dissipation. When the total weight is infinite, the dissipation is arbitrarily
small infinitely often.

## References

* [zhou2020], Proposition 3.4 and Theorem 4.1 (arXiv v2).
-/

public section

open Filter Finset MeasureTheory Topology

namespace OptimizationDynamics

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]
  {μ : Measure Ω} {F : E → StrongDual ℝ E} {s : Set E} {z : E} {x : ℕ → Ω → E}
  {V w b e M : ℕ → Ω → ℝ}

/-- **Almost-sure energy convergence and summable dissipation.** Let `z` be a Minty solution of
`F` on `s`, and suppose that almost surely the iterates stay in `s`, the energy and the weights are
nonnegative, the stochastic Lyapunov recursion
`V (n + 1) + w n F (x n) (x n - z) ≤ V n + b n + e n + (M (n + 1) - M n)` holds, the bias and error
series converge and the martingale converges. Then almost surely `V n` converges and
`∑ w n F (x n) (x n - z) < ∞`. This differs from the estimate in [zhou2020], Theorem 4.1,
proof steps (4.4)–(4.5) in arXiv v2, by using a pathwise inequality with a convergent martingale,
Minty operators, and summable bias and numerical errors. -/
@[convergence (problem := minty) (algorithm := mirrorDescent) (mode := almostSure),
  cite zhou2020 "Theorem 4.1, proof, (4.4)–(4.5) (arXiv v2)" (relation := adapted)]
theorem stochasticMirrorDescent_almost_sure_energy_convergence_and_summable_dissipation
    (hz : IsMintySolution F s z) (hx : ∀ᵐ ω ∂μ, ∀ n, x n ω ∈ s)
    (hV : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ V n ω)
    (hw : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ w n ω)
    (hstep : ∀ᵐ ω ∂μ, ∀ n, V (n + 1) ω + w n ω * F (x n ω) (x n ω - z) ≤
      V n ω + (b n ω + e n ω) + (M (n + 1) ω - M n ω))
    (hb : ∀ᵐ ω ∂μ, Summable fun n ↦ b n ω) (he : ∀ᵐ ω ∂μ, Summable fun n ↦ e n ω)
    (hM : ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ M n ω) atTop (𝓝 l)) :
    ∀ᵐ ω ∂μ, (∃ l, Tendsto (fun n ↦ V n ω) atTop (𝓝 l)) ∧
      Summable fun n ↦ w n ω * F (x n ω) (x n ω - z) := by
  have hc : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ w n ω * F (x n ω) (x n ω - z) := by
    filter_upwards [hw, hx] with ω hwω hxω n
    exact mul_nonneg (hwω n) (hz.2 (hxω n))
  have hbe : ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun N ↦ ∑ n ∈ range N, (b n ω + e n ω)) atTop (𝓝 l) := by
    filter_upwards [hb, he] with ω hbω heω
    exact ⟨_, (hbω.add heω).hasSum.tendsto_sum_nat⟩
  exact ae_tendsto_and_summable_of_le_add_add_sub hV hc hstep hbe hM

/-- **Recurrence of small dissipation.** Under the hypotheses of
`stochasticMirrorDescent_almost_sure_energy_convergence_and_summable_dissipation`, suppose the
weights are almost surely nonsummable (the regime `∑ γ_n = ∞` of [zhou2020]). Then almost surely
`F (x n) (x n - z)` falls below every `ε > 0` infinitely often. This is the analogue of
[zhou2020], Proposition 3.4 (arXiv v2
numbering), which shows that the iterates enter every neighbourhood of the solution set infinitely
often. This conclusion differs from the source by controlling the Minty dissipation along the
path. -/
@[convergence (problem := minty) (algorithm := mirrorDescent) (mode := almostSure),
  cite zhou2020 "Proposition 3.4 (arXiv v2)" (relation := adapted)]
theorem stochasticMirrorDescent_almost_sure_small_dissipation_recurrence
    (hz : IsMintySolution F s z) (hx : ∀ᵐ ω ∂μ, ∀ n, x n ω ∈ s) (hV : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ V n ω)
    (hw : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ w n ω) (hws : ∀ᵐ ω ∂μ, ¬ Summable fun n ↦ w n ω)
    (hstep : ∀ᵐ ω ∂μ, ∀ n, V (n + 1) ω + w n ω * F (x n ω) (x n ω - z) ≤
      V n ω + (b n ω + e n ω) + (M (n + 1) ω - M n ω))
    (hb : ∀ᵐ ω ∂μ, Summable fun n ↦ b n ω) (he : ∀ᵐ ω ∂μ, Summable fun n ↦ e n ω)
    (hM : ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ M n ω) atTop (𝓝 l)) :
    ∀ᵐ ω ∂μ, ∀ ε, 0 < ε → ∃ᶠ n in atTop, F (x n ω) (x n ω - z) < ε := by
  have henergy := stochasticMirrorDescent_almost_sure_energy_convergence_and_summable_dissipation
    hz hx hV hw hstep hb he hM
  filter_upwards [henergy, hw, hws] with ω hω hwω hwsω ε hε
  by_contra hfreq
  rw [not_frequently] at hfreq
  obtain ⟨N, hN⟩ := eventually_atTop.mp hfreq
  refine hwsω ((summable_nat_add_iff N).mp ?_)
  refine (((summable_nat_add_iff N).mpr hω.2).mul_left ε⁻¹).of_nonneg_of_le
    (fun n ↦ hwω (n + N)) fun n ↦ ?_
  have hge : ε ≤ F (x (n + N) ω) (x (n + N) ω - z) := not_lt.mp (hN (n + N) (Nat.le_add_left N n))
  rw [le_inv_mul_iff₀ hε, mul_comm]
  exact mul_le_mul_of_nonneg_left hge (hwω _)

/-- **Almost-sure convergence at a strict Minty solution on a compact set.** Suppose the
stochastic mirror descent energy inequality holds with a quadratically coercive Bregman
divergence, a convergent noise martingale, summable perturbations and nonsummable weights.
Continuity of the dissipation identifies a subsequence converging to the strict Minty solution,
and Bregman continuity at that solution gives convergence of the whole path. The statement
differs from [zhou2020], Theorem 4.1 (arXiv v2), by using a strict Minty operator and assuming the
energy inequality and convergence of the martingale along almost every path. -/
@[main_result, cite zhou2020 "Theorem 4.1 (arXiv v2)" (relation := adapted),
  convergence (problem := minty) (algorithm := mirrorDescent) (mode := almostSure)]
theorem stochasticMirrorDescent_almost_sure_convergence_of_strict_minty
    {ψ : BregmanRegularizerOn E s s} {c : ℝ} (hz : IsStrictMintySolution F s z) (hs : IsCompact s)
    (hd : ContinuousOn (fun y ↦ F y (y - z)) s) (hψ : ContinuousWithinAt (ψ.divergence z) s z)
    (hc : 0 < c) (hD : ψ.CoercivePowerOn c 2)
    (hx : ∀ᵐ ω ∂μ, ∀ n, x n ω ∈ s) (hw : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ w n ω)
    (hws : ∀ᵐ ω ∂μ, ¬ Summable fun n ↦ w n ω)
    (hstep : ∀ᵐ ω ∂μ, ∀ n, ψ.divergence z (x (n + 1) ω) + w n ω * F (x n ω) (x n ω - z) ≤
      ψ.divergence z (x n ω) + (b n ω + e n ω) + (M (n + 1) ω - M n ω))
    (hb : ∀ᵐ ω ∂μ, Summable fun n ↦ b n ω) (he : ∀ᵐ ω ∂μ, Summable fun n ↦ e n ω)
    (hM : ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ M n ω) atTop (𝓝 l)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ x n ω) atTop (𝓝 z) := by
  have hV : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ ψ.divergence z (x n ω) := by
    filter_upwards [hx] with ω hxω n
    exact ψ.divergence_nonneg hz.mem (hxω n)
  have henergy := stochasticMirrorDescent_almost_sure_energy_convergence_and_summable_dissipation
    hz.isMintySolution hx hV hw hstep hb he hM
  have hsmall := stochasticMirrorDescent_almost_sure_small_dissipation_recurrence
    hz.isMintySolution hx hV hw hws hstep hb he hM
  filter_upwards [hx, henergy, hsmall] with ω hxω hlim hfreq
  obtain ⟨l, hl⟩ := hlim.1
  let d := fun y ↦ F y (y - z)
  have hcl : MapClusterPt 0 atTop (fun n ↦ d (x n ω)) := by
    rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently]
    intro ε hε
    refine (hfreq ε hε).mono fun n hn ↦ ?_
    have hnonneg : 0 ≤ d (x n ω) := hz.isMintySolution.2 (hxω n)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    exact hn
  obtain ⟨φ, hφ, hlim_d⟩ := hcl.tendsto_subseq
  obtain ⟨y, hy, σ, hσ, hlim_y⟩ := hs.isSeqCompact (fun j ↦ hxω (φ j))
  have hwithin : Tendsto (fun n ↦ x (φ (σ n)) ω) atTop (𝓝[s] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim_y, Eventually.of_forall fun n ↦ hxω (φ (σ n))⟩
  have hyz : y = z := hz.eq_of_apply_eq_zero hy
    (tendsto_nhds_unique ((hd y hy).tendsto.comp hwithin) (hlim_d.comp hσ.tendsto_atTop))
  subst y
  have hsub := hψ.tendsto.comp hwithin
  rw [BregmanRegularizerOn.divergence_self] at hsub
  rw [tendsto_nhds_unique (hl.comp ((hφ.comp hσ).tendsto_atTop)) hsub] at hl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n ↦ ‖x n ω - z‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) (by simpa using hl.div_const c)
    rw [norm_sub_rev, le_div_iff₀ hc, mul_comm, ← Real.rpow_two]
    exact hD hz.mem (hxω n)
  simpa using hsq.sqrt

@[deprecated (since := "2026-12-13")]
alias ae_tendsto_and_summable_dissipation :=
  stochasticMirrorDescent_almost_sure_energy_convergence_and_summable_dissipation

@[deprecated (since := "2026-12-13")]
alias ae_frequently_dissipation_lt :=
  OptimizationDynamics.stochasticMirrorDescent_almost_sure_small_dissipation_recurrence

@[deprecated (since := "2026-12-13")]
alias ae_tendsto_of_isStrictMintySolution :=
  OptimizationDynamics.stochasticMirrorDescent_almost_sure_convergence_of_strict_minty

@[deprecated (since := "2026-12-13")]
alias stochasticMirrorDescent_almostSureConvergence_of_strictMinty :=
  OptimizationDynamics.stochasticMirrorDescent_almost_sure_convergence_of_strict_minty

@[deprecated (since := "2026-12-13")]
alias stochasticMirrorDescent_almostSureEnergyConvergence_and_summableDissipation :=
  stochasticMirrorDescent_almost_sure_energy_convergence_and_summable_dissipation

@[deprecated (since := "2026-12-13")]
alias stochasticMirrorDescent_almostSureSmallDissipationRecurrence :=
  OptimizationDynamics.stochasticMirrorDescent_almost_sure_small_dissipation_recurrence

end OptimizationDynamics
