/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted witnesses from TangentConeCalculus.lean, InnerTangentCone.lean,
and BanachClarke.lean in Google DeepMind formal-papers, commit
6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026k], [paperlib2026l], [paperlib2026i]).
Changes: canonical existing tangent cone, direct Clarke-versus-contingent separation,
local constrained stationarity, empty-type and feasibility regression cases.
-/

import OptimizationDynamics.Foundations.Analysis.Calculus.TangentCone
import OptimizationDynamics.VI.VariationalNormals

/-!
# Tangent and normal geometry regressions

Finite boxes have the correct active signs, qualified subspace intersection is nontrivial,
and the empty coordinate type is allowed. Distance Clarke tangents can be strictly smaller
than the contingent cone. Closure guards and outward normal signs are tested explicitly,
along with actual constrained nonsmooth Fermat witnesses.
-/

noncomputable section

open Filter Set Topology
open scoped NNReal Pointwise
open OptimizationDynamics.VariationalAnalysis

namespace OptimizationDynamicsTest.TangentGeometry

/-- Positive 1D witness: `1` lies in the positive tangent cone to `[0, 1]` at `0`. -/
theorem one_mem_posTangentConeAt_Icc_zero_one_zero :
    (1 : ℝ) ∈ posTangentConeAt (Set.Icc (0 : ℝ) 1) 0 := by
  rw [posTangentConeAt_Icc_left (show (0 : ℝ) < 1 from zero_lt_one)]
  exact (zero_le_one : (0 : ℝ) ≤ 1)

/-- Negative 1D witness: `-1` does not lie in the positive tangent cone to `[0, 1]` at `0`. -/
theorem neg_one_notMem_posTangentConeAt_Icc_zero_one_zero :
    (-1 : ℝ) ∉ posTangentConeAt (Set.Icc (0 : ℝ) 1) 0 := by
  rw [posTangentConeAt_Icc_left (show (0 : ℝ) < 1 from zero_lt_one)]
  norm_num

/-- Positive 2D box witness: `(1, -1)` lies in the positive tangent cone to `[0, 1]^2` at the
corner `(0, 1)`. -/
theorem mem_posTangentConeAt_unitSquare_corner_witness :
    (![(1 : ℝ), -1] : Fin 2 → ℝ) ∈
      posTangentConeAt (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) ![0, 1] := by
  rw [mem_posTangentConeAt_pi_Icc_iff (fun i _ ↦ by fin_cases i <;> simp)]
  intro i
  fin_cases i <;> norm_num

/-- Negative 2D box witness: `(1, 1)` does not lie in the positive tangent cone to `[0, 1]^2` at
the corner `(0, 1)`. -/
theorem notMem_posTangentConeAt_unitSquare_corner_witness :
    (![(1 : ℝ), 1] : Fin 2 → ℝ) ∉
      posTangentConeAt (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) ![0, 1] := by
  rw [mem_posTangentConeAt_pi_Icc_iff (fun i _ ↦ by fin_cases i <;> simp)]
  intro h
  have h1 := (h 1).2 (by simp)
  norm_num at h1

/-- Positive 2D box-interior witness: `(1, -1)` lies in the interior of the positive tangent cone
to `[0, 1]^2` at `(0, 1)`. -/
theorem mem_interior_posTangentConeAt_unitSquare_corner_witness :
    (![(1 : ℝ), -1] : Fin 2 → ℝ) ∈
      interior (posTangentConeAt (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) ![0, 1]) := by
  rw [mem_interior_posTangentConeAt_pi_Icc_iff (fun i _ ↦ by fin_cases i <;> simp)]
  intro i
  fin_cases i <;> norm_num

/-- Negative 2D box-interior witness: `(0, -1)` lies on the boundary (not the interior) of the
positive tangent cone to `[0, 1]^2` at `(0, 1)`. -/
theorem notMem_interior_posTangentConeAt_unitSquare_corner_witness :
    (![(0 : ℝ), -1] : Fin 2 → ℝ) ∉
      interior (posTangentConeAt (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) ![0, 1]) := by
  rw [mem_interior_posTangentConeAt_pi_Icc_iff (fun i _ ↦ by fin_cases i <;> simp)]
  intro h
  have h0 := (h 0).1 (by simp)
  norm_num at h0

/-- Active convex-submodule intersection witness on `Fin 2 → ℝ`: intersecting `[0, 1]^2` with
the closed diagonal subspace `{x | x 0 = x 1}` at `0` satisfies the interior qualification and
yields `(1, 1)` as a tangent direction while excluding `(1, 0)`. -/
theorem posTangentConeAt_unitSquare_inter_diag_zero_witness :
    let box : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
    let diag : Submodule ℝ (Fin 2 → ℝ) :=
      LinearMap.ker
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
          LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
    (![(1 : ℝ), 1] : Fin 2 → ℝ) ∈
        posTangentConeAt (box ∩ (diag : Set (Fin 2 → ℝ))) 0 ∧
      (![(1 : ℝ), 0] : Fin 2 → ℝ) ∉
        posTangentConeAt (box ∩ (diag : Set (Fin 2 → ℝ))) 0 := by
  intro box diag
  have hbox : Convex ℝ box := convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) 1
  have hdiag_closed : IsClosed (diag : Set (Fin 2 → ℝ)) := by
    have heq : (diag : Set (Fin 2 → ℝ)) = {x : Fin 2 → ℝ | x 0 = x 1} := by
      ext x
      simp [diag, LinearMap.mem_ker, sub_eq_zero]
    rw [heq]
    exact isClosed_eq (continuous_apply 0) (continuous_apply 1)
  have hint : (interior box ∩ (diag : Set (Fin 2 → ℝ))).Nonempty := by
    refine ⟨fun _ ↦ (1 / 2 : ℝ), ?_, ?_⟩
    · rw [mem_interior_pi_Icc_iff]
      intro i
      norm_num
    · simp [diag, LinearMap.mem_ker]
  have hcalc := posTangentConeAt_inter_submodule_of_convex hbox diag hdiag_closed
    diag.zero_mem hint
  rw [hcalc]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [mem_posTangentConeAt_pi_Icc_iff (fun i _ ↦ by simp)]
    intro i
    fin_cases i <;> norm_num
  · simp [diag, LinearMap.mem_ker]
  · intro h
    have hker : (![(1 : ℝ), 0] : Fin 2 → ℝ) 0 - (![(1 : ℝ), 0] : Fin 2 → ℝ) 1 = 0 := h.2
    norm_num at hker

/-- Positive tangent witness on `Set.Ici (0 : ℝ)` at `0`. -/
theorem one_mem_distClarkeTangentCone_Ici_zero :
    (1 : ℝ) ∈ distClarkeTangentCone (Set.Ici (0 : ℝ)) 0 := by
  simpa using sub_mem_distClarkeTangentCone_of_convex (convex_Ici (0 : ℝ))
    (Set.mem_Ici.2 le_rfl : (0 : ℝ) ∈ Set.Ici 0) (by norm_num : (1 : ℝ) ∈ Set.Ici 0)

/-- Negative tangent witness on `Set.Ici (0 : ℝ)` at `0`. -/
theorem neg_one_notMem_distClarkeTangentCone_Ici_zero :
    (-1 : ℝ) ∉ distClarkeTangentCone (Set.Ici (0 : ℝ)) 0 := by
  intro hmem
  rw [distClarkeTangentCone_eq_posTangentConeAt_of_convex (convex_Ici (0 : ℝ))
      (Set.mem_Ici.2 le_rfl),
    posTangentConeAt_eq_closure_cone_of_convex (convex_Ici (0 : ℝ))
      (Set.mem_Ici.2 le_rfl)] at hmem
  have hsub : {v : ℝ | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ Set.Ici (0 : ℝ), v = t • (y - 0)} ⊆
      Set.Ici (0 : ℝ) := by
    rintro _ ⟨t, ht, y, hy, rfl⟩; exact mul_nonneg ht (by simpa using hy)
  have hle := closure_minimal hsub isClosed_Ici hmem; norm_num at hle

/-- Exact distance Clarke tangent cone of `Set.Ici (0 : ℝ)` at `0`. -/
theorem distClarkeTangentCone_Ici_zero :
    distClarkeTangentCone (Set.Ici (0 : ℝ)) 0 = Set.Ici 0 := by
  ext v
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · rw [distClarkeTangentCone_eq_posTangentConeAt_of_convex (convex_Ici (0 : ℝ))
        (Set.mem_Ici.2 le_rfl),
      posTangentConeAt_eq_closure_cone_of_convex (convex_Ici (0 : ℝ))
        (Set.mem_Ici.2 le_rfl)] at hv
    refine closure_minimal ?_ isClosed_Ici hv
    rintro _ ⟨t, ht, y, hy, rfl⟩; exact mul_nonneg ht (by simpa using hy)
  · simpa [sub_zero, smul_eq_mul, mul_one] using
      smul_mem_distClarkeTangentCone hv one_mem_distClarkeTangentCone_Ici_zero

/-- Positive normal witness on `Set.Ici (0 : ℝ)` at `0`: `-id ∈ dualClarkeNormalCone (Set.Ici 0) 0`.
-/
theorem neg_id_mem_dualClarkeNormalCone_Ici_zero :
    (-ContinuousLinearMap.id ℝ ℝ) ∈ dualClarkeNormalCone (Set.Ici (0 : ℝ)) 0 := by
  rw [mem_dualClarkeNormalCone_iff_of_convex (convex_Ici (0 : ℝ)) (Set.mem_Ici.2 le_rfl)]
  intro y hy; simpa using hy

/-- Negative normal witness on `Set.Ici (0 : ℝ)` at `0`: `id ∉ dualClarkeNormalCone (Set.Ici 0) 0`.
-/
theorem id_notMem_dualClarkeNormalCone_Ici_zero :
    ContinuousLinearMap.id ℝ ℝ ∉ dualClarkeNormalCone (Set.Ici (0 : ℝ)) 0 := by
  intro hmem
  rw [mem_dualClarkeNormalCone_iff_of_convex (convex_Ici (0 : ℝ)) (Set.mem_Ici.2 le_rfl)] at hmem
  have h1 := hmem 1 (by norm_num : (1 : ℝ) ∈ Set.Ici 0); norm_num at h1

/-- The dyadic separation set `{0} ∪ {1 / 2 ^ n | n : ℕ}` in `ℝ`. -/
def dyadicZeroSet : Set ℝ :=
  {0} ∪ {x : ℝ | ∃ n : ℕ, x = 1 / (2 : ℝ) ^ n}

lemma dyadicZeroSet_def :
    dyadicZeroSet = {0} ∪ {x : ℝ | ∃ n : ℕ, x = 1 / (2 : ℝ) ^ n} :=
  rfl

@[simp, grind =]
lemma mem_dyadicZeroSet_iff {x : ℝ} :
    x ∈ dyadicZeroSet ↔ x = 0 ∨ ∃ n : ℕ, x = 1 / (2 : ℝ) ^ n :=
  Iff.rfl

/-- `1` lies in the positive Bouligand tangent cone of `dyadicZeroSet` at `0`. -/
theorem one_mem_posTangentConeAt_dyadicZeroSet_zero :
    (1 : ℝ) ∈ posTangentConeAt dyadicZeroSet 0 := by
  rw [mem_posTangentConeAt_iff_exists_seq_pos]
  refine ⟨fun n ↦ 1 / (2 : ℝ) ^ n, fun _ ↦ 1, fun n ↦ by positivity, ?_,
    tendsto_const_nhds, fun n ↦ ?_⟩
  · have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [one_div, inv_pow] using hlim
  · right
    exact ⟨n, by simp⟩

/-- `1` does not lie in the distance Clarke tangent cone of `dyadicZeroSet` at `0`. -/
theorem one_notMem_distClarkeTangentCone_dyadicZeroSet_zero :
    (1 : ℝ) ∉ distClarkeTangentCone dyadicZeroSet 0 := by
  intro hmem
  have hne : dyadicZeroSet.Nonempty := ⟨0, Or.inl rfl⟩
  let tseq : ℕ → ℝ := fun n ↦ (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ n
  have ht_pos : ∀ n, 0 < tseq n := fun n ↦ by positivity
  have ht_tend : Tendsto tseq atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall ht_pos⟩
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [tseq] using hpow.const_mul (3 / 4 : ℝ)
  have hcomp : Tendsto (fun n : ℕ ↦ Metric.infDist (0 + tseq n • (1 : ℝ)) dyadicZeroSet / tseq n)
      atTop (𝓝 0) := (tendsto_infDist_div_of_mem_distClarkeTangentCone hmem).comp ht_tend
  have hge : ∀ n : ℕ, 1 / 3 ≤
      Metric.infDist (0 + tseq n • (1 : ℝ)) dyadicZeroSet / tseq n := fun n ↦ by
    rw [zero_add, smul_eq_mul, mul_one, le_div_iff₀ (ht_pos n)]
    rw [Metric.le_infDist hne]
    intro y hy
    rw [Real.dist_eq]
    rcases mem_dyadicZeroSet_iff.mp hy with rfl | ⟨k, rfl⟩
    · rw [sub_zero, abs_of_pos (ht_pos n)]
      linarith [ht_pos n]
    · have hinv : ∀ m : ℕ, (1 : ℝ) / (2 : ℝ) ^ m = (1 / 2 : ℝ) ^ m := fun m ↦ by
        rw [one_div, ← inv_pow]
        norm_num
      rw [hinv k]
      by_cases hkn : k ≤ n
      · have hpow_ge : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ k :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hkn
        have h1 : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ k - tseq n := by
          dsimp only [tseq]
          linarith
        have h2 : (1 / 3 : ℝ) * tseq n ≤ (1 / 2 : ℝ) ^ k - tseq n := by
          dsimp only [tseq] at h1 ⊢
          linarith
        exact h2.trans (le_trans (le_abs_self _) (abs_sub_comm _ _).le)
      · have hnk : n + 1 ≤ k := Nat.lt_of_not_ge hkn
        have hpow_le : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (n + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hnk
        have hpow_half : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
          rw [pow_succ']
        have h1 : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n ≤ tseq n - (1 / 2 : ℝ) ^ k := by
          dsimp only [tseq]
          linarith
        have h2 : (1 / 3 : ℝ) * tseq n ≤ tseq n - (1 / 2 : ℝ) ^ k := by
          dsimp only [tseq] at h1 ⊢
          linarith
        exact h2.trans (le_abs_self _)
  have hlim_ge : (1 / 3 : ℝ) ≤ 0 :=
    ge_of_tendsto hcomp (Eventually.of_forall hge)
  norm_num at hlim_ge

-- A nonconvex set separates the two actual tangent definitions.
example : distClarkeTangentCone dyadicZeroSet 0 ⊂ tangentConeAt ℝ≥0 dyadicZeroSet 0 :=
  ⟨distClarkeTangentCone_subset_posTangentConeAt _ _, fun h ↦
    one_notMem_distClarkeTangentCone_dyadicZeroSet_zero
      (h one_mem_posTangentConeAt_dyadicZeroSet_zero)⟩

-- Totalized distance to the empty set cannot create tangents or normals.
example : distClarkeTangentCone (∅ : Set ℝ) 0 = ∅ ∧
    dualClarkeNormalCone (∅ : Set ℝ) 0 = ∅ :=
  ⟨distClarkeTangentCone_empty _, dualClarkeNormalCone_empty _⟩

-- The finite-box rule permits an empty coordinate type.
example : tangentConeAt ℝ≥0
    (univ.pi fun _ : Fin 0 ↦ Icc (0 : ℝ) 1) (0 : Fin 0 → ℝ) = univ := by
  have h := posTangentConeAt_pi_Icc (a := fun _ : Fin 0 ↦ (0 : ℝ))
    (b := fun _ : Fin 0 ↦ (1 : ℝ)) (x := 0) (fun i _ ↦ Fin.elim0 i)
  exact h.trans (by ext v; simp)

-- The existing global polar extends outside the feasible closure; the Clarke cone does not.
example : dualClarkeNormalCone (Ici (0 : ℝ)) (-1) = ∅ ∧
    -ContinuousLinearMap.id ℝ ℝ ∈ OptimizationDynamics.normalCone (Ici (0 : ℝ)) (-1) := by
  refine ⟨dualClarkeNormalCone_of_notMem_closure (by simp), ?_⟩
  intro y hy
  change -(y - (-1)) ≤ 0
  have hy0 : 0 ≤ y := hy
  linarith

-- A nonsmooth constrained minimum produces actual nonzero dual and normal witnesses.
example : ∃ ξ ∈ clarkeSubdiff (fun x : ℝ ↦ ‖x‖ + 2 * x) 0,
    ∃ η ∈ dualClarkeNormalCone (Ici (0 : ℝ)) 0,
      ξ + η = 0 ∧ ξ 1 ∈ Icc 1 3 ∧ η 1 ∈ Icc (-3) (-1) := by
  have hnorm := isLocallyLipschitzWithAt_norm (0 : ℝ)
  have hid : IsLocallyLipschitzAt (fun x : ℝ ↦ x) 0 := by
    refine ⟨1, isLocallyLipschitzWithAt_iff.mpr ⟨zero_le_one, univ, univ_mem, ?_⟩⟩
    intro y _ z _
    simp [Real.norm_eq_abs]
  have hlin := isLocallyLipschitzAt_smul hid 2
  have hf := hnorm.isLocallyLipschitzAt.add hlin
  have hmin : IsLocalMinOn (fun x : ℝ ↦ ‖x‖ + 2 * x) (Ici 0) 0 := by
    rw [IsLocalMinOn, IsMinFilter]
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 ≤ y)
    change ‖(0 : ℝ)‖ + 2 * 0 ≤ ‖y‖ + 2 * y
    simp only [norm_zero, mul_zero, add_zero]
    positivity
  obtain ⟨ξ, hξ, η, hη, heq⟩ :=
    zero_mem_clarkeSubdiff_add_dualClarkeNormalCone_of_isLocalMinOn (by norm_num) hf hmin
  obtain ⟨u, hu, ζ, hζ, huζ⟩ :=
    clarkeSubdiff_add_subset hnorm.isLocallyLipschitzAt hlin hξ
  let L : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  change ζ ∈ clarkeSubdiff (L : ℝ → ℝ) 0 at hζ
  rw [L.hasStrictFDerivAt.clarkeSubdiff_eq_singleton, mem_singleton_iff] at hζ
  subst ζ
  rw [clarkeSubdiff_norm_zero] at hu
  have hbound : ‖u‖ ≤ 1 := hu
  have hval : |u 1| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (u.le_opNorm 1).trans
      (mul_le_mul_of_nonneg_right hbound (norm_nonneg (1 : ℝ)))
  rcases abs_le.mp hval with ⟨hu_lower, hu_upper⟩
  have heval := DFunLike.congr_fun huζ 1
  have heval₀ := DFunLike.congr_fun heq 1
  simp only [add_apply, L, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, mul_one] at heval
  simp only [add_apply, zero_apply] at heval₀
  refine ⟨ξ, hξ, η, hη, heq, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

end OptimizationDynamicsTest.TangentGeometry
