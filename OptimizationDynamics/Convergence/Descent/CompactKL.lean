/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Selected and adapted from PaperLib/Optimization/Nonconvex/ProximalAlternating/Basic.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026q]).
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Changes: existing trajectoryLimitSet, compact containment in arbitrary normed spaces,
shared KL convergence and scalar descent lemmas, and explicit finite-energy guards.
-/

module

public import OptimizationDynamics.Dynamics.LimitSet
public import OptimizationDynamics.Foundations.Analysis.Calculus.SubdiffKL
import OptimizationDynamics.Convergence.Descent.SubdiffKL
import OptimizationDynamics.Sequences.Descent
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Constructed compact cluster levels and critical KL convergence

Compact containment, sufficient decrease, and energy continuity along convergent
subsequences construct the common finite cluster level. Actual subgradients with the
standard new-iterate relative-error bound make every cluster point critical. Pointwise KL
at critical points then gives finite length and a constructed limit through the existing
intrinsic theorem. Neither a common cluster level nor energy convergence is supplied.
-/

public section

open Filter Set Topology
open OptimizationDynamics.VariationalAnalysis

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Compact-descent KL convergence with a constructed cluster level.** An eventually
compact trajectory with sufficient decrease, actual norm-limiting subgradients, standard
relative error, and finite matching energies along convergent subsequences constructs its
common cluster energy and criticality. Local KL only at critical points then gives finite
length and convergence to an actual critical point in the trajectory limit set.
This differs from [paperlib2026q] by using the existing `trajectoryLimitSet`, scalar descent
and intrinsic KL theorems on arbitrary real normed spaces, without finite dimension,
ambient completeness, a supplied level, or a supplied limit. -/
@[main_result, cite paperlib2026q (relation := adapted),
  convergence (problem := kurdykaLojasiewicz) (algorithm := sufficientDecrease)
    (mode := lastIterate) (rate := "Constructed cluster level, finite length, and critical limit")]
theorem subdiffKL_critical_convergence_of_compact_descent
    {φ : E → EReal} {K : Set E} {a b : ℝ} {x : ℕ → E} {ξ : ℕ → E →L[ℝ] ℝ}
    (hK : IsCompact K) (hx : ∀ᶠ n in atTop, x n ∈ K) (ha : 0 < a) (hb : 0 < b)
    (hmem : ∀ n, ξ n ∈ limitingSubdiff φ (x n))
    (hdec : ∀ n, a * dist (x n) (x (n + 1)) ^ 2 ≤
      (φ (x n)).toReal - (φ (x (n + 1))).toReal)
    (herr : ∀ n, ‖ξ (n + 1)‖ ≤ b * dist (x n) (x (n + 1)))
    (hseq : ∀ (z : E) (σ : ℕ → ℕ), StrictMono σ → Tendsto (x ∘ σ) atTop (𝓝 z) →
      φ z ≠ ⊥ ∧ φ z ≠ ⊤ ∧
        Tendsto (fun j ↦ (φ (x (σ j))).toReal) atTop (𝓝 (φ z).toReal))
    (hkl : ∀ z, (0 : E →L[ℝ] ℝ) ∈ limitingSubdiff φ z → HasLocalSubdiffKLAt φ z) :
    (∃ c : ℝ, Tendsto (fun n ↦ (φ (x n)).toReal) atTop (𝓝 c) ∧
      ∀ z ∈ trajectoryLimitSet atTop x, φ z = (c : EReal)) ∧
      (∀ z ∈ trajectoryLimitSet atTop x, (0 : E →L[ℝ] ℝ) ∈ limitingSubdiff φ z) ∧
      Summable (fun n ↦ dist (x n) (x (n + 1))) ∧
      ∃ z ∈ trajectoryLimitSet atTop x, Tendsto x atTop (𝓝 z) ∧
        (0 : E →L[ℝ] ℝ) ∈ limitingSubdiff φ z := by
  let e : ℕ → ℝ := fun n ↦ (φ (x n)).toReal
  let C := trajectoryLimitSet atTop x
  have hC : IsCompact C := isCompact_trajectoryLimitSet hK hx
  have hne : C.Nonempty := trajectoryLimitSet_nonempty hK hx
  have hanti : Antitone e := antitone_nat_of_succ_le fun n ↦
    sub_nonneg.mp ((mul_nonneg ha.le (sq_nonneg _)).trans (hdec n))
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨σ₀, hσ₀, hlim₀⟩ := (mem_trajectoryLimitSet.mp hz₀).tendsto_subseq
  obtain ⟨_, _, hval₀⟩ := hseq z₀ σ₀ hσ₀ hlim₀
  let c := (φ z₀).toReal
  have hle : ∀ n, c ≤ e n := fun n ↦ le_of_tendsto hval₀
    ((eventually_ge_atTop n).mono fun j hj ↦ hanti (hj.trans (hσ₀.id_le j)))
  have henergy : Tendsto e atTop (𝓝 c) := by
    have hbb : BddBelow (range e) := ⟨c, by rintro _ ⟨n, rfl⟩; exact hle n⟩
    have hlim := tendsto_atTop_ciInf hanti hbb
    have heq : (⨅ n, e n) = c :=
      tendsto_nhds_unique (hlim.comp hσ₀.tendsto_atTop) hval₀
    rwa [heq] at hlim
  have hconst : ∀ z ∈ C, φ z = (c : EReal) := by
    intro z hz
    obtain ⟨σ, hσ, hlim⟩ := (mem_trajectoryLimitSet.mp hz).tendsto_subseq
    obtain ⟨hbot, htop, hval⟩ := hseq z σ hσ hlim
    have heq : (φ z).toReal = c :=
      tendsto_nhds_unique hval (henergy.comp hσ.tendsto_atTop)
    rw [← heq, EReal.coe_toReal htop hbot]
  have hsq : Tendsto (fun n ↦ dist (x n) (x (n + 1)) ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_le_sub_mul (V := fun n ↦ e n - c) ha
      (fun n ↦ sub_nonneg.mpr (hle n)) (fun _ ↦ sq_nonneg _)
      (fun n ↦ by dsimp only [e]; linarith only [hdec n])
  have hstep : Tendsto (fun n ↦ dist (x n) (x (n + 1))) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun _ ↦ Real.sqrt_sq dist_nonneg
  have hξtail : Tendsto (fun n ↦ ξ (n + 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) herr (by simpa using hstep.const_mul b)
  have hξ : Tendsto ξ atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).mp hξtail
  have hcrit : ∀ z ∈ C, (0 : E →L[ℝ] ℝ) ∈ limitingSubdiff φ z := by
    intro z hz
    obtain ⟨σ, hσ, hlim⟩ := (mem_trajectoryLimitSet.mp hz).tendsto_subseq
    obtain ⟨hbot, htop, hval⟩ := hseq z σ hσ hlim
    exact mem_limitingSubdiff_of_tendsto hbot htop (fun n ↦ hmem (σ n))
      hlim hval (hξ.comp hσ.tendsto_atTop)
  obtain ⟨hsum, z, hz, hlim, hzero⟩ := subdiffKL_critical_convergence_of_local_compact
    hC ⟨z₀, hz₀⟩ hconst (fun z hz ↦ hkl z (hcrit z hz)) ha hb hmem hdec herr
    (trajectoryLimitSet_inf_dist_tendsto hK hx) henergy
  exact ⟨⟨c, henergy, hconst⟩, hcrit, hsum, z, hz, hlim, hzero⟩

end OptimizationDynamics
