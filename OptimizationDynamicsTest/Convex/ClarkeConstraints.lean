/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
The square-constraint sharpness proofs are adapted from
PaperLib/Optimization/VariationalAnalysis/BanachClarke.lean in formal-papers,
commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026i]).
Changes: shared guarded Clarke objects, active/inactive complementary KKT regressions.
-/

import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeConstraints
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Slater qualification and actual complementary multipliers

An active linear constraint forces the constructed multiplier to equal one. A strictly
inactive constant constraint forces zero without a strict descent qualification. The
smooth square constraint proves that the intersection inclusion fails without Slater.
-/

noncomputable section

open Filter Set Topology
open scoped Pointwise
open OptimizationDynamics.VariationalAnalysis

namespace OptimizationDynamicsTest.ClarkeConstraints

private lemma locallyLipschitz_id : IsLocallyLipschitzAt (fun x : ℝ ↦ x) 0 := by
  refine ⟨1, isLocallyLipschitzWithAt_iff.mpr ⟨zero_le_one, univ, univ_mem, ?_⟩⟩
  intro y _ z _
  simp [Real.norm_eq_abs]

-- The active constraint constructs a nonzero multiplier, then stationarity forces its value.
example : ∃ ξ ∈ clarkeSubdiff (fun x : ℝ ↦ -x) 0,
    ∃ ν ∈ dualClarkeNormalCone (univ : Set ℝ) 0,
      ∃ η ∈ clarkeSubdiff (fun x : ℝ ↦ x) 0, ∃ r : ℝ,
        0 ≤ r ∧ r = 1 ∧ ξ + ν + r • η = 0 := by
  have hmin : IsLocalMinOn (fun x : ℝ ↦ -x) (univ ∩ {y : ℝ | y ≤ 0}) 0 := by
    rw [IsLocalMinOn, IsMinFilter]
    filter_upwards [self_mem_nhdsWithin] with y hy
    change -(0 : ℝ) ≤ -y
    have hy0 : y ≤ 0 := hy.2
    linarith
  have hCQ : (0 : ℝ) = 0 → ∃ d ∈ distClarkeTangentCone (univ : Set ℝ) 0,
      clarkeDirDeriv (fun x : ℝ ↦ x) 0 d < 0 := by
    intro _
    refine ⟨-1, ?_, ?_⟩
    · simpa using sub_mem_distClarkeTangentCone_of_convex convex_univ
        (mem_univ (0 : ℝ)) (mem_univ (-1 : ℝ))
    · change clarkeDirDeriv (ContinuousLinearMap.id ℝ ℝ) 0 (-1) < 0
      rw [(ContinuousLinearMap.id ℝ ℝ).hasStrictFDerivAt.clarkeDirDeriv_eq]
      norm_num
  obtain ⟨ξ, hξ, ν, hν, η, hη, r, hr, _, hstat⟩ :=
    exists_clarke_kkt_of_isLocalMinOn (mem_univ (0 : ℝ)) le_rfl locallyLipschitz_id.neg
      locallyLipschitz_id hmin hCQ
  have hξeq : ξ = -ContinuousLinearMap.id ℝ ℝ := by
    let L : ℝ →L[ℝ] ℝ := -ContinuousLinearMap.id ℝ ℝ
    change ξ ∈ clarkeSubdiff (L : ℝ → ℝ) 0 at hξ
    rw [L.hasStrictFDerivAt.clarkeSubdiff_eq_singleton, mem_singleton_iff] at hξ
    exact hξ
  have hηeq : η = ContinuousLinearMap.id ℝ ℝ := by
    change η ∈ clarkeSubdiff (ContinuousLinearMap.id ℝ ℝ : ℝ → ℝ) 0 at hη
    simpa only [(ContinuousLinearMap.id ℝ ℝ).hasStrictFDerivAt.clarkeSubdiff_eq_singleton,
      mem_singleton_iff] using hη
  have hν₁ : ν 1 = 0 := by
    rw [mem_dualClarkeNormalCone_iff_of_convex convex_univ (mem_univ (0 : ℝ))] at hν
    have hp := hν 1 (mem_univ _)
    have hm := hν (-1) (mem_univ _)
    simp only [sub_zero, map_neg] at hp hm
    linarith
  refine ⟨ξ, hξ, ν, hν, η, hη, r, hr, ?_, hstat⟩
  have heval := DFunLike.congr_fun hstat 1
  simp only [add_apply, smul_apply, zero_apply, hξeq, hηeq, neg_apply,
    ContinuousLinearMap.id_apply, hν₁, smul_eq_mul, mul_one] at heval
  linarith

-- A strictly inactive inequality requires no Slater direction, and complementarity forces zero.
example : ∃ ξ ∈ clarkeSubdiff (fun x : ℝ ↦ ‖x‖) 0,
    ∃ ν ∈ dualClarkeNormalCone (univ : Set ℝ) 0,
      ∃ η ∈ clarkeSubdiff (fun _ : ℝ ↦ (-1 : ℝ)) 0, ∃ r : ℝ,
        0 ≤ r ∧ r = 0 ∧ ξ + ν + r • η = 0 := by
  have hconst : IsLocallyLipschitzAt (fun _ : ℝ ↦ (-1 : ℝ)) 0 := by
    refine ⟨0, isLocallyLipschitzWithAt_iff.mpr ⟨le_rfl, univ, univ_mem, ?_⟩⟩
    intro y _ z _
    simp
  have hmin : IsLocalMinOn (fun x : ℝ ↦ ‖x‖) (univ ∩ {y : ℝ | (-1 : ℝ) ≤ 0}) 0 := by
    rw [IsLocalMinOn, IsMinFilter]
    exact Eventually.of_forall fun y ↦ by simp
  obtain ⟨ξ, hξ, ν, hν, η, hη, r, hr, hcomp, hstat⟩ :=
    exists_clarke_kkt_of_isLocalMinOn (mem_univ (0 : ℝ)) (by norm_num)
      (isLocallyLipschitzWithAt_norm (0 : ℝ)).isLocallyLipschitzAt hconst hmin
      (by intro h; norm_num at h)
  exact ⟨ξ, hξ, ν, hν, η, hη, r, hr, by linarith, hstat⟩

private lemma hasStrictFDerivAt_sq_zero :
    HasStrictFDerivAt (fun x : ℝ ↦ x ^ 2) (0 : ℝ →L[ℝ] ℝ) 0 := by
  convert (hasStrictDerivAt_pow 2 (0 : ℝ)).hasStrictFDerivAt using 1
  exact ContinuousLinearMap.ext fun v ↦ by simp

/-- On `Ω = Set.univ` with `G x = x ^ 2` at `0`, Clarke's Slater condition fails. -/
theorem not_exists_slater_sq_zero :
    ¬ ∃ dBar ∈ distClarkeTangentCone (Set.univ : Set ℝ) 0,
      clarkeDirDeriv (fun x : ℝ ↦ x ^ 2) 0 dBar < 0 := by
  rintro ⟨dBar, _, hlt⟩; rw [hasStrictFDerivAt_sq_zero.clarkeDirDeriv_eq dBar] at hlt; simp at hlt

/-- On `Ω = Set.univ` with `G x = x ^ 2` at `0`, `ContinuousLinearMap.id ℝ ℝ` lies in
`dualClarkeNormalCone (Set.univ ∩ {y | y ^ 2 ≤ 0}) 0`. -/
theorem id_mem_dualClarkeNormalCone_univ_inter_sq_le_zero :
    ContinuousLinearMap.id ℝ ℝ ∈
      dualClarkeNormalCone ((Set.univ : Set ℝ) ∩ {y : ℝ | y ^ 2 ≤ 0}) 0 := by
  have heq : (Set.univ : Set ℝ) ∩ {y : ℝ | y ^ 2 ≤ 0} = {0} := by ext y; simp [sq_nonpos_iff]
  rw [heq, mem_dualClarkeNormalCone_iff_of_convex (convex_singleton 0) (mem_singleton 0)]
  intro y hy; simp [mem_singleton_iff.1 hy]

/-- On `Ω = Set.univ` with `G x = x ^ 2` at `0`, `ContinuousLinearMap.id ℝ ℝ` does not lie in
`dualClarkeNormalCone Set.univ 0 + ℝ_+ * clarkeSubdiff (· ^ 2) 0`. -/
theorem id_notMem_dualClarkeNormalCone_univ_add_clarkeSubdiff_sq_zero :
    ContinuousLinearMap.id ℝ ℝ ∉
      dualClarkeNormalCone (Set.univ : Set ℝ) 0 +
        {ζ : StrongDual ℝ ℝ |
          ∃ r : ℝ, 0 ≤ r ∧ ∃ η ∈ clarkeSubdiff (fun x : ℝ ↦ x ^ 2) 0, r • η = ζ} := by
  have hN : dualClarkeNormalCone (Set.univ : Set ℝ) 0 = {0} := by
    ext ξ; rw [mem_dualClarkeNormalCone_iff_of_convex convex_univ (mem_univ 0), mem_singleton_iff]
    refine ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_, fun h y _ ↦ by simp [h]⟩
    have h1 := h 1 (mem_univ 1); have hm1 := h (-1) (mem_univ (-1))
    simp only [sub_zero, ξ.map_neg] at h1 hm1
    rw [show v = v • (1 : ℝ) by simp, ξ.map_smul, smul_eq_mul]
    have hξ1 : ξ 1 = 0 := by linarith
    simp [hξ1]
  rw [hN, hasStrictFDerivAt_sq_zero.clarkeSubdiff_eq_singleton]
  rintro ⟨ν, hν, ζ, ⟨r, _, η, hη, rfl⟩, hsum⟩
  rw [mem_singleton_iff] at hν hη; subst hν; subst hη
  simp only [smul_zero, add_zero] at hsum
  have h1 := DFunLike.congr_fun hsum 1; simp at h1

/-- Sharpness witness: without Clarke's Slater constraint qualification, the Hiriart-Urruty
inclusion `dualClarkeNormalCone_inter_le_zero_subset` fails for `Ω = Set.univ`, `G x = x ^ 2`,
at `0`. -/
theorem not_dualClarkeNormalCone_inter_sq_le_zero_subset :
    ¬ (dualClarkeNormalCone ((Set.univ : Set ℝ) ∩ {y : ℝ | y ^ 2 ≤ 0}) 0 ⊆
        dualClarkeNormalCone (Set.univ : Set ℝ) 0 +
          {ζ : StrongDual ℝ ℝ |
            ∃ r : ℝ, 0 ≤ r ∧ ∃ η ∈ clarkeSubdiff (fun x : ℝ ↦ x ^ 2) 0, r • η = ζ}) :=
  fun hsub ↦ id_notMem_dualClarkeNormalCone_univ_add_clarkeSubdiff_sq_zero
    (hsub id_mem_dualClarkeNormalCone_univ_inter_sq_le_zero)

end OptimizationDynamicsTest.ClarkeConstraints
