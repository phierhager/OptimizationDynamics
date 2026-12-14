/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.FictitiousPlay.ZeroSum
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# The duality gap along continuous zero-sum fictitious play

The absolutely continuous best-response inclusion permits every mixed best
response at ties. The upper and lower value envelopes are absolutely
continuous, and their active pure actions give a derivative formula almost
everywhere. Bilinearity then gives exact exponential decay of the gap.
-/

@[expose] public section

open Set Finset Filter Topology MeasureTheory Matrix

namespace OptimizationDynamics.Game

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

private theorem sum_weighted_derivative {K : Type*} [Fintype K]
    {v : K → ℝ} (hv : v ∈ simplex K) {d : ℝ} {a : K → ℝ} (ha : ∀ i, 0 < v i → a i = d) :
    ∑ i, v i * a i = d := by
  calc
    _ = ∑ i, v i * d := sum_congr rfl fun i _ ↦ by
      rcases (hv.1 i).eq_or_lt with h | h
      · simp [← h]
      · rw [ha i h]
    _ = d := by rw [← sum_mul, hv.2, one_mul]

/-- The duality-gap envelopes decay exactly by `exp(-t)` along the
continuous-time zero-sum fictitious-play inclusion of [benaim2005].
This differs from [benaim2005] by using the finite matrix loss convention and
recording the value identity for every supplied absolutely continuous solution. -/
@[main_result, cite benaim2005 "Application to fictitious play in two-player zero-sum games"
    (relation := adapted),
  convergence (problem := bilinear) (algorithm := fictitiousPlay) (mode := lastIterate)
    (rate := "Continuous-time duality gap equals exp(-t) times the initial gap")]
theorem IsZeroSumBestResponseSolution.envelope_gap_exponential_decay
    {M : Matrix I J ℝ} {x : ℝ → I → ℝ} {y : ℝ → J → ℝ}
    (h : IsZeroSumBestResponseSolution M x y) {t : ℝ} (ht : 0 ≤ t) :
    matrixGameUpperValue M (x t) - matrixGameLowerValue M (y t) =
      Real.exp (-t) * (matrixGameUpperValue M (x 0) - matrixGameLowerValue M (y 0)) := by
  let U := matrixGameUpperValue M ∘ x
  let V := matrixGameLowerValue M ∘ y
  let g (s : ℝ) := Real.exp s * (U s - V s)
  have hU := (matrixGameUpperValue_lipschitz M).comp_absolutelyContinuousOnInterval
    (h.absolutelyContinuous t ht).1
  have hV := (matrixGameLowerValue_lipschitz M).comp_absolutelyContinuousOnInterval
    (h.absolutelyContinuous t ht).2
  have he : AbsolutelyContinuousOnInterval Real.exp 0 t :=
    ((Real.contDiff_exp (n := 1)).contDiffOn (s := uIcc 0 t)).absolutelyContinuousOnInterval
  have hg : AbsolutelyContinuousOnInterval g 0 t := he.mul (hU.sub hV)
  have hg' : ∀ᵐ s : ℝ, s ∈ uIcc 0 t → HasDerivAt g 0 s := by
    filter_upwards [hU.ae_differentiableAt, hV.ae_differentiableAt, h.velocity]
      with s hUd hVd hvel hs
    have hs0 : 0 ≤ s := (uIcc_of_le ht ▸ hs : s ∈ Icc 0 t).1
    obtain ⟨a, b, ha, hb, hx, hy, har, hbr⟩ := hvel hs0
    have hUd' := (hUd hs).hasDerivAt
    have hVd' := (hVd hs).hasDerivAt
    have hcol (j : J) (hj : 0 < b j) : matrixColumnLosses M (a - x s) j = deriv U s := by
      let F := (ContinuousLinearMap.proj j).comp (matrixColumnLosses M)
      have hd : HasDerivAt (fun r ↦ F (x r)) (F (a - x s)) s :=
        F.hasFDerivAt.comp_hasDerivAt s hx
      have hm : IsMinOn (fun r ↦ U r - F (x r)) univ s := by
        intro r _
        have hh : F (x r) ≤ U r := le_sup' (matrixColumnLosses M (x r)) (mem_univ j)
        have hss : F (x s) = U s := hbr j hj
        change U s - F (x s) ≤ U r - F (x r)
        linarith only [hh, hss]
      have hzero := (hm.isLocalMin univ_mem).hasDerivAt_eq_zero (hUd'.sub hd)
      exact (sub_eq_zero.mp hzero).symm
    have hrow (i : I) (hi : 0 < a i) : matrixRowLosses M (b - y s) i = deriv V s := by
      let F := (ContinuousLinearMap.proj i).comp (matrixRowLosses M)
      have hd : HasDerivAt (fun r ↦ F (y r)) (F (b - y s)) s :=
        F.hasFDerivAt.comp_hasDerivAt s hy
      have hm : IsMinOn (fun r ↦ F (y r) - V r) univ s := by
        intro r _
        have hh : V r ≤ F (y r) :=
          neg_le.mp (le_sup' (fun k ↦ -matrixRowLosses M (y r) k) (mem_univ i))
        have hss : F (y s) = V s := har i hi
        change F (y s) - V s ≤ F (y r) - V r
        linarith only [hh, hss]
      exact sub_eq_zero.mp ((hm.isLocalMin univ_mem).hasDerivAt_eq_zero (hd.sub hVd'))
    have eU := sum_weighted_derivative hb hcol
    have eV := sum_weighted_derivative ha hrow
    have eU' := sum_weighted_derivative hb (show ∀ j, 0 < b j →
      matrixColumnLosses M (x s) j = U s from hbr)
    have eV' := sum_weighted_derivative ha (show ∀ i, 0 < a i →
      matrixRowLosses M (y s) i = V s from har)
    simp only [map_sub, Pi.sub_apply, mul_sub, sum_sub_distrib] at eU eV
    have heq : deriv U s - deriv V s = -(U s - V s) := by
      linarith only [eU, eV, eU', eV', sum_mul_matrixLosses M a b]
    have hd : HasDerivAt g (Real.exp s * (U s - V s) +
        Real.exp s * (deriv U s - deriv V s)) s := (Real.hasDerivAt_exp s).mul (hUd'.sub hVd')
    simpa only [heq, mul_neg, add_neg_cancel] using hd
  obtain ⟨C, hC⟩ := hg.const_of_ae_hasDerivAt_zero hg'
  rw [uIcc_of_le ht] at hC
  have hh := (hC t ⟨ht, le_rfl⟩).trans (hC 0 ⟨le_rfl, ht⟩).symm
  dsimp only [g] at hh
  rw [Real.exp_zero, one_mul] at hh
  change U t - V t = Real.exp (-t) * (U 0 - V 0)
  rw [← hh, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- The mixed-strategy gap decays exponentially along continuous zero-sum
fictitious play, as in the application of [benaim2005]. -/
@[cite benaim2005 "Application to fictitious play in two-player zero-sum games"
    (relation := specializes),
  convergence (problem := bilinear) (algorithm := fictitiousPlay) (mode := lastIterate)
    (rate := "Continuous-time saddle gap equals exp(-t) times the initial gap")]
theorem IsZeroSumBestResponseSolution.duality_gap_exponential_decay
    {M : Matrix I J ℝ} {x : ℝ → I → ℝ} {y : ℝ → J → ℝ}
    (h : IsZeroSumBestResponseSolution M x y) {t : ℝ} (ht : 0 ≤ t) :
    dualityGap (simplex I) (simplex J) (fun u v ↦ u ⬝ᵥ M *ᵥ v) (x t) (y t) =
      Real.exp (-t) * dualityGap (simplex I) (simplex J) (fun u v ↦ u ⬝ᵥ M *ᵥ v) (x 0) (y 0) := by
  rw [dualityGap_matrix_eq, dualityGap_matrix_eq]
  exact h.envelope_gap_exponential_decay ht

end OptimizationDynamics.Game

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias Game.IsZeroSumBestResponseSolution.dualityGap_eq_exp :=
  Game.IsZeroSumBestResponseSolution.duality_gap_exponential_decay

@[deprecated (since := "2026-12-13")]
alias Game.IsZeroSumBestResponseSolution.envelopeGap_eq_exp :=
  OptimizationDynamics.Game.IsZeroSumBestResponseSolution.envelope_gap_exponential_decay

@[deprecated (since := "2026-12-13")]
alias Game.IsZeroSumBestResponseSolution.dualityGap_exponentialDecay :=
  OptimizationDynamics.Game.IsZeroSumBestResponseSolution.duality_gap_exponential_decay

@[deprecated (since := "2026-12-13")]
alias Game.IsZeroSumBestResponseSolution.envelopeGap_exponentialDecay :=
  OptimizationDynamics.Game.IsZeroSumBestResponseSolution.envelope_gap_exponential_decay

end OptimizationDynamics
