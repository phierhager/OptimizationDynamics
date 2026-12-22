/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeCalculus
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Clarke sum direction, active maximum weights, and upper semicontinuity

The sum rule is strict for the norm and its negative. Sum decomposition constructs
attaining gradients on arbitrary real seminormed spaces. A finite maximum has two active
branches and one strictly inactive branch, whose multiplier must vanish. The norm's
joint directional derivative is upper semicontinuous but is not continuous at its cusp.
-/

noncomputable section

open Filter Set Topology
open scoped Pointwise
open OptimizationDynamics.VariationalAnalysis

namespace OptimizationDynamicsTest.ClarkeCalculus

-- Sum equality fails even for globally Lipschitz summands.
example :
    clarkeSubdiff ((fun x : ℝ ↦ ‖x‖) + fun x ↦ -‖x‖) 0 = {0} ∧
    ContinuousLinearMap.id ℝ ℝ ∈ clarkeSubdiff (fun x : ℝ ↦ ‖x‖) 0 +
      clarkeSubdiff (fun x : ℝ ↦ -‖x‖) 0 ∧
    ContinuousLinearMap.id ℝ ℝ ∉ clarkeSubdiff ((fun x : ℝ ↦ ‖x‖) + fun x ↦ -‖x‖) 0 := by
  have hzero : ((fun x : ℝ ↦ ‖x‖) + fun x ↦ -‖x‖) = 0 := by ext x; simp
  have hid : ContinuousLinearMap.id ℝ ℝ ∈ clarkeSubdiff (fun x : ℝ ↦ ‖x‖) 0 := by
    rw [clarkeSubdiff_norm_zero]
    simp
  have hneg : (0 : ℝ →L[ℝ] ℝ) ∈ clarkeSubdiff (fun x : ℝ ↦ -‖x‖) 0 := by
    simp only [Real.norm_eq_abs]
    rw [clarkeSubdiff_neg_abs_zero]
    norm_num
  refine ⟨by rw [hzero, clarkeSubdiff_zero], ⟨_, hid, _, hneg, by simp⟩, ?_⟩
  rw [hzero, clarkeSubdiff_zero, mem_singleton_iff]
  intro h
  have h1 := DFunLike.congr_fun h 1
  norm_num at h1

-- Actual sum witnesses attain their directional bounds, without finite-dimensional assumptions.
example {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    ∃ ξ₁ ∈ clarkeSubdiff (fun x : E ↦ ‖x‖) 0,
      ∃ ξ₂ ∈ clarkeSubdiff (fun x : E ↦ ‖x‖) 0, ξ₁ v = ‖v‖ ∧ ξ₂ v = ‖v‖ := by
  have hnorm := isLocallyLipschitzWithAt_norm (0 : E)
  obtain ⟨ξ, hξ, hξv⟩ := hnorm.exists_mem_clarkeSubdiff_apply_eq v
  rw [clarkeDirDeriv_norm_zero, EReal.coe_eq_coe_iff] at hξv
  have hsum : ξ + ξ ∈ clarkeSubdiff ((fun x : E ↦ ‖x‖) + fun x ↦ ‖x‖) 0 := by
    apply mem_clarkeSubdiff_of_subgradient
    intro y
    have hle := ((Real.le_norm_self _).trans (ξ.le_opNorm y)).trans
      ((mul_le_mul_of_nonneg_right (hnorm.norm_le_of_mem_clarkeSubdiff hξ) (norm_nonneg y)).trans_eq
        (one_mul _))
    change ‖(0 : E)‖ + ‖(0 : E)‖ + ((ξ + ξ) (y - 0)) ≤ ‖y‖ + ‖y‖
    simpa using add_le_add hle hle
  obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, heq⟩ :=
    clarkeSubdiff_add_subset hnorm.isLocallyLipschitzAt hnorm.isLocallyLipschitzAt hsum
  have h₁ := (hξ₁ v).trans_eq (clarkeDirDeriv_norm_zero v)
  have h₂ := (hξ₂ v).trans_eq (clarkeDirDeriv_norm_zero v)
  rw [EReal.coe_le_coe_iff] at h₁ h₂
  have heval := DFunLike.congr_fun heq v
  simp only [add_apply, hξv] at heval
  exact ⟨ξ₁, hξ₁, ξ₂, hξ₂, by linarith, by linarith⟩

private lemma affine_lip (c b x : ℝ) : IsLocallyLipschitzAt (fun y : ℝ ↦ c * y + b) x := by
  refine ⟨|c|, isLocallyLipschitzWithAt_iff.mpr
    ⟨abs_nonneg c, univ, univ_mem, fun y _ z _ ↦ ?_⟩⟩
  change |c * y + b - (c * z + b)| ≤ |c| * ‖y - z‖
  rw [show c * y + b - (c * z + b) = c * (y - z) by ring, abs_mul, Real.norm_eq_abs]

private def branch (i : Fin 3) (x : ℝ) : ℝ :=
  if i = 0 then x else if i = 1 then -2 * x else x - 1

private def maximum (x : ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ branch i x

private lemma maximum_zero : maximum 0 = 0 := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    fin_cases i <;> norm_num [branch]
  · exact Finset.le_sup' (fun i : Fin 3 ↦ branch i 0) (Finset.mem_univ 0)

-- Complementarity forces the strictly inactive third branch to have zero weight.
example : ∃ (w : Fin 3 → ℝ) (z : Fin 3 → StrongDual ℝ ℝ),
    (∀ i, 0 ≤ w i) ∧ w 2 = 0 ∧ w 0 + w 1 = 1 ∧
    (∀ i, z i ∈ clarkeSubdiff (branch i) 0) ∧
    (-(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) = ∑ i, w i • z i := by
  have hbranch : ∀ i ∈ (Finset.univ : Finset (Fin 3)), IsLocallyLipschitzAt (branch i) 0 := by
    intro i _
    fin_cases i
    · simpa [branch] using affine_lip 1 0 0
    · simpa [branch] using affine_lip (-2) 0 0
    · simpa [branch, sub_eq_add_neg] using affine_lip 1 (-1) 0
  have hmem : -(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ ∈ clarkeSubdiff maximum 0 := by
    apply mem_clarkeSubdiff_of_subgradient
    intro y
    rw [maximum_zero]
    have h₀ : y ≤ maximum y := by
      exact Finset.le_sup' (fun i : Fin 3 ↦ branch i y) (Finset.mem_univ 0)
    have h₁ : -2 * y ≤ maximum y := by
      exact Finset.le_sup' (fun i : Fin 3 ↦ branch i y) (Finset.mem_univ 1)
    change 0 + (-(1 / 2 : ℝ)) * (y - 0) ≤ maximum y
    linarith
  obtain ⟨w, z, hw, htotal, hactive, hz, hsum⟩ :=
    clarkeSubdiff_sup'_subset Finset.univ_nonempty hbranch hmem
  have hw₂ : w 2 = 0 := by
    have h := hactive 2 (Finset.mem_univ 2)
    change w 2 * (branch 2 0 - maximum 0) = 0 at h
    norm_num [branch, maximum_zero] at h
    exact h
  refine ⟨w, z, fun i ↦ hw i (Finset.mem_univ i), hw₂, ?_,
    fun i ↦ hz i (Finset.mem_univ i), hsum⟩
  simpa [Fin.sum_univ_succ, hw₂] using htotal

-- Joint upper semicontinuity does not assert continuity at a nonsmooth point.
example :
    UpperSemicontinuousAt
      (fun p : ℝ × ℝ ↦ clarkeDirDeriv (fun y : ℝ ↦ ‖y‖) p.1 p.2) (0, 1) ∧
    ¬ ContinuousAt (fun p : ℝ × ℝ ↦ clarkeDirDeriv (fun y : ℝ ↦ ‖y‖) p.1 p.2) (0, 1) := by
  refine ⟨(isLocallyLipschitzWithAt_norm (0 : ℝ)).isLocallyLipschitzAt
    |>.upperSemicontinuousAt_clarkeDirDeriv, ?_⟩
  intro hcont
  let u : ℕ → ℝ := fun n ↦ -(1 / ((n : ℝ) + 1))
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa [u] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have hn (n : ℕ) : u n < 0 := by
    dsimp [u]
    exact neg_lt_zero.mpr (by positivity)
  have hval (n : ℕ) : clarkeDirDeriv (fun y : ℝ ↦ ‖y‖) (u n) 1 = (-1 : EReal) := by
    simpa [Real.norm_eq_abs] using
      (hasStrictDerivAt_abs_neg (hn n)).hasStrictFDerivAt.clarkeDirDeriv_eq 1
  have hlim := hcont.tendsto.comp (hu.prodMk_nhds (tendsto_const_nhds (x := (1 : ℝ))))
  rw [clarkeDirDeriv_norm_zero] at hlim
  have hlim' : Tendsto (fun _ : ℕ ↦ (-1 : EReal)) atTop (𝓝 (1 : EReal)) := by
    simpa using hlim.congr hval
  have hbad := tendsto_nhds_unique hlim' tendsto_const_nhds
  have hbad' : (1 : ℝ) = -1 := EReal.coe_injective hbad
  norm_num at hbad'

-- Upper hemicontinuity of the weak-star gradient does not imply lower hemicontinuity.
example :
    UpperHemicontinuousAt
      (fun y : ℝ ↦ (WeakDual.toStrongDual ⁻¹' clarkeSubdiff (fun t : ℝ ↦ ‖t‖) y :
        Set (WeakDual ℝ ℝ))) 0 ∧
    ¬ LowerHemicontinuousAt
      (fun y : ℝ ↦ (WeakDual.toStrongDual ⁻¹' clarkeSubdiff (fun t : ℝ ↦ ‖t‖) y :
        Set (WeakDual ℝ ℝ))) 0 := by
  refine ⟨(isLocallyLipschitzWithAt_norm (0 : ℝ)).isLocallyLipschitzAt
    |>.upperHemicontinuousAt_weakDual_clarkeSubdiff, ?_⟩
  intro hlow
  let V : Set (WeakDual ℝ ℝ) := {η | η 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)}
  have hV : IsOpen V := isOpen_Ioo.preimage (WeakDual.eval_continuous 1)
  have hzero : (0 : WeakDual ℝ ℝ) ∈ V ∧ WeakDual.toStrongDual 0 ∈
      clarkeSubdiff (fun t : ℝ ↦ ‖t‖) 0 := by
    constructor
    · change (-1 / 2 : ℝ) < 0 ∧ (0 : ℝ) < 1 / 2
      norm_num
    · change (0 : StrongDual ℝ ℝ) ∈ clarkeSubdiff (fun t : ℝ ↦ ‖t‖) 0
      rw [clarkeSubdiff_norm_zero]
      simp
  have hev := (lowerHemicontinuousAt_iff.mp hlow) V hV ⟨0, hzero.2, hzero.1⟩
  obtain ⟨n, η, hη, hηV⟩ :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually hev).exists
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hsing := (hasStrictDerivAt_abs_pos hn).hasStrictFDerivAt.clarkeSubdiff_eq_singleton
  have hgrad := hη
  change WeakDual.toStrongDual η ∈ clarkeSubdiff (fun t : ℝ ↦ ‖t‖)
    (1 / ((n : ℝ) + 1)) at hgrad
  simp only [Real.norm_eq_abs] at hgrad
  rw [hsing, mem_singleton_iff] at hgrad
  have heval : η 1 = 1 := by simpa using DFunLike.congr_fun hgrad (1 : ℝ)
  have hlt : η 1 < 1 / 2 := hηV.2
  linarith

end OptimizationDynamicsTest.ClarkeCalculus
