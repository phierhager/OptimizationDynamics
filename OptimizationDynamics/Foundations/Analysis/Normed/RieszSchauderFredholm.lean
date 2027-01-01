/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Module.RieszLemma
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# Riesz–Schauder Spectral Theory, Schauder Dual Compactness, and Fredholm Alternative

Formalizes the Banach-space Riesz–Schauder–Fredholm theory (Brezis Ch. 6, Theorems 6.6–6.8;
Evans §D.5, Theorem 5) over arbitrary `[RCLike 𝕜]` (and `[NontriviallyNormedField 𝕜]` where
possible) and arbitrary Banach spaces `E`, reusing Mathlib's
`IsCompactOperator.hasEigenvalue_or_mem_resolventSet` and
`IsCompactOperator.hasEigenvalue_iff_mem_spectrum`:

1. **Riesz–Schauder Core for `1 - T` (`IsCompactOperator T`)**:
   - `finiteDimensional_ker_id_sub`: finite-dimensional kernel (any `[NontriviallyNormedField 𝕜]`).
   - `isClosed_range_id_sub`: closed range via quotient-distance lower bound modulo `ker (1 - T)`.
   - `injective_iff_surjective_id_sub`, `bijective_iff_injective_id_sub`,
     `isUnit_iff_injective_id_sub`: exact Riesz–Schauder dichotomy.
2. **Schauder's Dual Compactness Theorem**:
   - `clmDual T`: Banach-space transpose `φ ↦ φ ∘ T` on `StrongDual 𝕜 E`.
   - `isCompactOperator_dualMap`: `IsCompactOperator T → IsCompactOperator (clmDual T)`.
3. **Full Dual / Banach-Space Fredholm Alternative (index `0`)**:
   - `range_id_sub_eq_annihilator`: `range (1 - T) = ⋂_{φ ∈ ker (1 - T*)} ker φ`.
   - `finrank_ker_eq_finrank_ker_dual`: exact Fredholm index `0`,
     `Module.finrank 𝕜 (ker (1 - T)) = Module.finrank 𝕜 (ker (1 - T*))`.
4. **Riesz–Schauder Spectrum Theorem**:
   - `finite_non_injective_eigenvals`: for any `r > 0`, only finitely many eigenvalues have
     `‖μ‖ ≥ r`.
   - `mem_spectrum_iff_eigenvalue_of_ne_zero`: nonzero spectrum equals nonzero point spectrum.
   - `zero_mem_spectrum_of_not_finiteDimensional`: `0 ∈ spectrum 𝕜 T` in infinite dimensions.
   - `countable_spectrum`: `spectrum 𝕜 T` is countable.

Background references: [brezis2011] and [evans2010].
-/

@[expose] public section

noncomputable section

open Metric Set Filter Topology Module
open scoped BigOperators

namespace OptimizationDynamics.Foundations.Analysis.Normed.RieszSchauderFredholm

section DualMap

/-- Banach-space transpose (dual operator) `T* : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E`,
sending `φ` to `x ↦ φ (T x)`. -/
def clmDual {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (T : E →L[𝕜] E) :
    StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E :=
  (ContinuousLinearMap.compL 𝕜 E E 𝕜).flip T

@[simp]
lemma clmDual_apply {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (T : E →L[𝕜] E) (φ : StrongDual 𝕜 E) (x : E) :
    clmDual T φ x = φ (T x) := rfl

@[simp]
lemma clmDual_one {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    clmDual (1 : E →L[𝕜] E) = 1 := by
  ext φ x; rfl

@[simp]
lemma clmDual_sub {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (S T : E →L[𝕜] E) :
    clmDual (S - T) = clmDual S - clmDual T := by
  ext φ x; simp

/-- **Schauder's Dual Compactness Theorem**: if `T : E →L[𝕜] E` is a compact operator on a normed
space over `𝕜` (`[RCLike 𝕜]`), then its Banach-space transpose `clmDual T` is also compact on
`StrongDual 𝕜 E`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 6.4 (Schauder)" (relation := adapted)]
theorem isCompactOperator_dualMap {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {T : E →L[𝕜] E} (hT : IsCompactOperator T) :
    IsCompactOperator (clmDual T) := by
  have hT_c : IsCompact (closure (T '' closedBall (0 : E) 1)) :=
    hT.isCompact_closure_image_closedBall 1
  change IsCompactOperator (clmDual T).toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall (clmDual T).toLinearMap zero_lt_one]
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_, isClosed_closure.isComplete⟩
  refine TotallyBounded.closure ?_
  rw [Metric.totallyBounded_iff]
  intro ε hε
  -- Cover the compact set `closure (T '' closedBall 0 1)` by finitely many balls of radius `ε / 8`.
  obtain ⟨S, hS_fin, hS_cov⟩ :=
    Metric.totallyBounded_iff.mp hT_c.totallyBounded (ε / 8) (by positivity)
  have : Fintype S := hS_fin.fintype
  -- Evaluation map `Φ : StrongDual 𝕜 E → (S → 𝕜)` sends `φ ↦ fun y ↦ φ y`.
  let Φ : StrongDual 𝕜 E → (S → 𝕜) := fun φ y ↦ φ y.1
  have hΦ_bdd : Bornology.IsBounded (Φ '' closedBall (0 : StrongDual 𝕜 E) 1) := by
    refine isBounded_iff_forall_norm_le.mpr ?_
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hS_fin.isBounded
    refine ⟨max M 0, ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    refine (pi_norm_le_iff_of_nonneg (le_max_right M 0)).mpr fun y ↦ ?_
    have hφ1 : ‖φ‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hφ
    calc ‖φ y.1‖ ≤ ‖φ‖ * ‖y.1‖ := φ.le_opNorm y.1
      _ ≤ 1 * max M 0 := mul_le_mul hφ1 ((hM y.1 y.2).trans (le_max_left M 0))
          (norm_nonneg _) zero_le_one
      _ = max M 0 := one_mul _
  -- Cover `Φ '' closedBall 0 1` in the finite-dimensional space `S → 𝕜` by balls of radius `ε / 8`.
  obtain ⟨C, hC_fin, hC_cov⟩ :=
    Metric.totallyBounded_iff.mp (hΦ_bdd.isCompact_closure.totallyBounded.subset subset_closure)
      (ε / 8) (by positivity)
  -- Keep only centers `c ∈ C` whose `ε / 8`-ball actually meets `Φ '' closedBall 0 1`.
  let C' : Set (S → 𝕜) :=
    {c ∈ C | (ball c (ε / 8) ∩ Φ '' closedBall (0 : StrongDual 𝕜 E) 1).Nonempty}
  have hpick : ∀ c : C', ∃ φ ∈ closedBall (0 : StrongDual 𝕜 E) 1, Φ φ ∈ ball c.1 (ε / 8) :=
    fun c ↦ by
      obtain ⟨_, hw_ball, φ, hφ, rfl⟩ := c.2.2
      exact ⟨φ, hφ, hw_ball⟩
  choose ψ hψ_mem hψ_ball using hpick
  refine ⟨range (fun c : C' ↦ clmDual T (ψ c)), ?_, ?_⟩
  · have : Finite C' := (hC_fin.subset fun _ hc ↦ hc.1).to_subtype
    exact finite_range _
  · rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨c, hcC, hφc⟩ := mem_iUnion₂.mp (hC_cov ⟨φ, hφ, rfl⟩)
    let c' : C' := ⟨c, hcC, ⟨Φ φ, hφc, φ, hφ, rfl⟩⟩
    refine mem_iUnion₂.mpr ⟨clmDual T (ψ c'), ⟨c', rfl⟩, ?_⟩
    rw [mem_ball, dist_eq_norm]
    have hle : ‖clmDual T φ - clmDual T (ψ c')‖ ≤ ε / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      by_cases hx0 : x = 0
      · simp [hx0]
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u : E := (‖x‖ : 𝕜)⁻¹ • x
      have hu_mem : u ∈ closedBall (0 : E) 1 := by
        rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, RCLike.norm_ofReal,
          abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']
      have hTu : T u ∈ closure (T '' closedBall (0 : E) 1) := subset_closure ⟨u, hu_mem, rfl⟩
      obtain ⟨y, hyS, hTy⟩ := mem_iUnion₂.mp (hS_cov hTu)
      rw [mem_ball, dist_eq_norm] at hTy
      have hφ1 : ‖φ‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hφ
      have hψ1 : ‖ψ c'‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hψ_mem c'
      have hmid : ‖φ y - ψ c' y‖ < ε / 4 := by
        have h1 : ‖Φ φ ⟨y, hyS⟩ - c ⟨y, hyS⟩‖ < ε / 8 :=
          (norm_le_pi_norm (Φ φ - c) ⟨y, hyS⟩).trans_lt
            (by simpa [mem_ball, dist_eq_norm] using hφc)
        have h2 : ‖Φ (ψ c') ⟨y, hyS⟩ - c ⟨y, hyS⟩‖ < ε / 8 :=
          (norm_le_pi_norm (Φ (ψ c') - c) ⟨y, hyS⟩).trans_lt
            (by simpa [mem_ball, dist_eq_norm] using hψ_ball c')
        have htri : ‖φ y - ψ c' y‖ ≤ ‖φ y - c ⟨y, hyS⟩‖ + ‖c ⟨y, hyS⟩ - ψ c' y‖ := by
          simpa [sub_eq_add_neg, add_assoc] using
            norm_add_le (φ y - c ⟨y, hyS⟩) (c ⟨y, hyS⟩ - ψ c' y)
        rw [norm_sub_rev (c ⟨y, hyS⟩)] at htri
        linarith
      have hu_bd : ‖(clmDual T φ - clmDual T (ψ c')) u‖ ≤ ε / 2 := by
        have hsplit : (clmDual T φ - clmDual T (ψ c')) u =
            φ (T u - y) + (φ y - ψ c' y) + ψ c' (y - T u) := by
          simp [clmDual_apply, map_sub]
        rw [hsplit]
        have h1 : ‖φ (T u - y)‖ ≤ ε / 8 :=
          (φ.le_opNorm _).trans (by nlinarith [norm_nonneg (T u - y)])
        have h3 : ‖ψ c' (y - T u)‖ ≤ ε / 8 := by
          rw [← norm_sub_rev] at hTy
          exact (ψ c').le_opNorm _ |>.trans (by nlinarith [norm_nonneg (y - T u)])
        have htri := (norm_add_le (φ (T u - y) + (φ y - ψ c' y)) (ψ c' (y - T u))).trans
          (add_le_add (norm_add_le _ _) le_rfl)
        linarith
      have hx_eq : x = (‖x‖ : 𝕜) • u := by
        dsimp [u]; rw [smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hx_pos.ne'),
          one_smul]
      calc ‖((clmDual T) φ - (clmDual T) (ψ c')) x‖
          = ‖((clmDual T) φ - (clmDual T) (ψ c')) ((‖x‖ : 𝕜) • u)‖ := by rw [← hx_eq]
        _ = ‖((clmDual T) φ - (clmDual T) (ψ c')) u‖ * ‖x‖ := by
            rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hx_pos, mul_comm]
        _ ≤ ε / 2 * ‖x‖ := mul_le_mul_of_nonneg_right hu_bd hx_pos.le
    exact hle.trans_lt (by linarith)

end DualMap

section RieszSchauderCore

/-- A finite-rank continuous linear map is compact. -/
lemma isCompactOperator_of_finiteDimensional_range {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {L : E →L[𝕜] F} (hfin : FiniteDimensional 𝕜 (LinearMap.range L.toLinearMap)) :
    IsCompactOperator L := by
  change IsCompactOperator L.toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall L.toLinearMap zero_lt_one]
  have : ProperSpace (LinearMap.range L.toLinearMap) := FiniteDimensional.proper 𝕜 _
  have hsub : L '' closedBall (0 : E) 1 ⊆
      Subtype.val '' (closedBall (0 : LinearMap.range L.toLinearMap) ‖L‖) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨L x, ⟨x, rfl⟩⟩, ?_, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    have hx1 : ‖x‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hx
    exact (L.le_opNorm x).trans (by nlinarith [norm_nonneg L])
  have hcomp : IsCompact (Subtype.val ''
      (closedBall (0 : LinearMap.range L.toLinearMap) ‖L‖)) :=
    (isCompact_closedBall _ _).image continuous_subtype_val
  exact hcomp.of_isClosed_subset isClosed_closure (closure_minimal hsub hcomp.isClosed)

/-- **Finite-Dimensional Kernel** for `1 - T` (`T` compact, arbitrary `[NontriviallyNormedField 𝕜]`
with `[CompleteSpace 𝕜]`, arbitrary normed space `E`).
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 6.6 (Fredholm alternative)" (relation := adapted)]
theorem finiteDimensional_ker_id_sub {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {T : E →L[𝕜] E} (hT : IsCompactOperator T) :
    FiniteDimensional 𝕜 (LinearMap.ker ((1 : E →L[𝕜] E) - T).toLinearMap) := by
  set K : Submodule 𝕜 E := LinearMap.ker ((1 : E →L[𝕜] E) - T).toLinearMap
  have hK_closed : IsClosed (K : Set E) := by
    change IsClosed (((1 : E →L[𝕜] E) - T) ⁻¹' {0})
    exact isClosed_singleton.preimage ((1 : E →L[𝕜] E) - T).continuous
  have hT_c : IsCompact (closure (T '' closedBall (0 : E) 1)) :=
    hT.isCompact_closure_image_closedBall 1
  have hcb_compact : IsCompact (closedBall (0 : K) 1) := by
    have heq : Subtype.val '' closedBall (0 : K) 1 ⊆ closure (T '' closedBall (0 : E) 1) := by
      rintro _ ⟨x, hx, rfl⟩
      have hTx : T x.1 = x.1 := by
        have h0 : ((1 : E →L[𝕜] E) - T) x.1 = 0 := x.2
        exact (sub_eq_zero.mp (by simpa using h0)).symm
      exact subset_closure ⟨x.1, by simpa [mem_closedBall, dist_zero_right] using hx, hTx⟩
    have hclosed : IsClosed (Subtype.val '' closedBall (0 : K) 1) := by
      rw [show Subtype.val '' closedBall (0 : K) 1 = (K : Set E) ∩ closedBall (0 : E) 1 by
        ext y; constructor
        · rintro ⟨⟨x, hxK⟩, hx, rfl⟩
          exact ⟨hxK, by simpa [mem_closedBall, dist_zero_right] using hx⟩
        · rintro ⟨hyK, hy⟩
          exact ⟨⟨y, hyK⟩, by simpa [mem_closedBall, dist_zero_right] using hy, rfl⟩]
      exact hK_closed.inter isClosed_closedBall
    have hcomp_img : IsCompact (Subtype.val '' closedBall (0 : K) 1) :=
      hT_c.of_isClosed_subset hclosed heq
    exact hK_closed.isClosedEmbedding_subtypeVal.isCompact_iff.mpr hcomp_img
  exact FiniteDimensional.of_isCompact_closedBall 𝕜 zero_lt_one hcb_compact

/-- **Closed Range** for `1 - T` (`T` compact on a Banach space `E` over `[RCLike 𝕜]`).
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 6.6 (Fredholm alternative)" (relation := adapted),
  nolint unusedArguments]
theorem isClosed_range_id_sub {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {T : E →L[𝕜] E} (hT : IsCompactOperator T) :
    IsClosed (LinearMap.range ((1 : E →L[𝕜] E) - T).toLinearMap : Set E) := by
  set K : Submodule 𝕜 E := LinearMap.ker ((1 : E →L[𝕜] E) - T).toLinearMap
  have : FiniteDimensional 𝕜 K := finiteDimensional_ker_id_sub hT
  have : ProperSpace K := FiniteDimensional.proper 𝕜 K
  have hK_closed : IsClosed (K : Set E) := by
    change IsClosed (((1 : E →L[𝕜] E) - T) ⁻¹' {0})
    exact isClosed_singleton.preimage ((1 : E →L[𝕜] E) - T).continuous
  refine IsSeqClosed.isClosed ?_
  intro yseq y hy_mem hy_lim
  choose xseq hxseq using hy_mem
  -- For each `n`, pick a closest point `zₙ ∈ K` to `xₙ` using finite-dimensionality of `K`.
  have hbest : ∀ n : ℕ, ∃ z ∈ K, ‖xseq n - z‖ = infDist (xseq n) (K : Set E) := fun n ↦ by
    let B : Set K := closedBall (0 : K) (2 * ‖xseq n‖ + 1)
    have hB_ne : B.Nonempty := ⟨0, mem_closedBall_self (by positivity)⟩
    have hB_c : IsCompact B := isCompact_closedBall _ _
    obtain ⟨z, _, hmin⟩ := hB_c.exists_isMinOn hB_ne
      ((continuous_const.sub continuous_subtype_val).norm.continuousOn)
    refine ⟨z.1, z.2, le_antisymm ?_ (by
      simpa [dist_eq_norm] using infDist_le_dist_of_mem (x := xseq n) z.2)⟩
    refine (Metric.le_infDist ⟨0, K.zero_mem⟩).mpr fun w hwK ↦ ?_
    rw [dist_eq_norm]
    by_cases hw : ‖w‖ ≤ 2 * ‖xseq n‖ + 1
    · exact hmin (show (⟨w, hwK⟩ : K) ∈ B by simpa [B, mem_closedBall, dist_zero_right] using hw)
    · have h0 : ‖xseq n - z.1‖ ≤ ‖xseq n‖ := by
        simpa using hmin (show (0 : K) ∈ B from mem_closedBall_self (by positivity))
      have h1 : ‖w‖ ≤ ‖xseq n - w‖ + ‖xseq n‖ := by
        have ht := norm_add_le (w - xseq n) (xseq n)
        rw [sub_add_cancel, norm_sub_rev] at ht; exact ht
      linarith
  choose zseq hzK hzdist using hbest
  let wseq : ℕ → E := fun n ↦ xseq n - zseq n
  have hw_eq : ∀ n : ℕ, ((1 : E →L[𝕜] E) - T) (wseq n) = yseq n := fun n ↦ by
    have h0 : ((1 : E →L[𝕜] E) - T) (zseq n) = 0 := hzK n
    simp only [wseq, map_sub, h0, sub_zero]
    exact hxseq n
  have hw_dist : ∀ n : ℕ, ‖wseq n‖ = infDist (wseq n) (K : Set E) := fun n ↦ by
    rw [hzdist n]
    refine le_antisymm ?_ ?_
    · refine (Metric.le_infDist ⟨0, K.zero_mem⟩).mpr fun z hzK' ↦ ?_
      rw [dist_eq_norm]
      calc infDist (xseq n) (K : Set E)
          ≤ dist (xseq n) (zseq n + z) := infDist_le_dist_of_mem (K.add_mem (hzK n) hzK')
        _ = ‖wseq n - z‖ := by simp [wseq, dist_eq_norm, sub_sub]
    · refine (Metric.le_infDist ⟨0, K.zero_mem⟩).mpr fun z hzK' ↦ ?_
      rw [dist_eq_norm]
      calc infDist (wseq n) (K : Set E)
          ≤ dist (wseq n) (z - zseq n) := infDist_le_dist_of_mem (K.sub_mem hzK' (hzK n))
        _ = ‖xseq n - z‖ := by
          have : wseq n - (z - zseq n) = xseq n - z := by dsimp [wseq]; abel
          simp [dist_eq_norm, this]
  have hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖wseq n‖ ≤ C := by
    by_contra hunb; push Not at hunb
    have hseq : ∀ k : ℕ, ∃ n : ℕ, (k : ℝ) + 1 < ‖wseq n‖ := fun k ↦ hunb ((k : ℝ) + 1)
    choose idx hidx using hseq
    let v : ℕ → E := fun k ↦ ((‖wseq (idx k)‖ : 𝕜)⁻¹) • wseq (idx k)
    have hv_norm : ∀ k : ℕ, ‖v k‖ = 1 := fun k ↦ by
      have hp : 0 < ‖wseq (idx k)‖ := by linarith [hidx k]
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hp, inv_mul_cancel₀ hp.ne']
    have hv_dist : ∀ k : ℕ, ∀ z ∈ K, 1 ≤ ‖v k - z‖ := fun k z hzK' ↦ by
      have hp : 0 < ‖wseq (idx k)‖ := by linarith [hidx k]
      have hsc : (‖wseq (idx k)‖ : 𝕜) • z ∈ K := K.smul_mem _ hzK'
      have h1 : ‖wseq (idx k)‖ ≤ ‖wseq (idx k) - (‖wseq (idx k)‖ : 𝕜) • z‖ := by
        have hd := infDist_le_dist_of_mem (x := wseq (idx k)) hsc
        rw [dist_eq_norm] at hd
        exact (hw_dist (idx k)).trans_le hd
      have heq : v k - z =
          (‖wseq (idx k)‖ : 𝕜)⁻¹ • (wseq (idx k) - (‖wseq (idx k)‖ : 𝕜) • z) := by
        have hne : (‖wseq (idx k)‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hp.ne'
        have hv_eq : v k = (‖wseq (idx k)‖ : 𝕜)⁻¹ • wseq (idx k) := rfl
        rw [hv_eq]
        symm
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [heq, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hp]
      calc (1 : ℝ) = ‖wseq (idx k)‖⁻¹ * ‖wseq (idx k)‖ := (inv_mul_cancel₀ hp.ne').symm
        _ ≤ ‖wseq (idx k)‖⁻¹ * ‖wseq (idx k) - (‖wseq (idx k)‖ : 𝕜) • z‖ :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    have hTv_sub : ∀ k : ℕ, ((1 : E →L[𝕜] E) - T) (v k) =
        (‖wseq (idx k)‖ : 𝕜)⁻¹ • yseq (idx k) := fun k ↦ by
      simp [v, map_smul, hw_eq (idx k)]
    have hTv0 : Tendsto (fun k ↦ ((1 : E →L[𝕜] E) - T) (v k)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      obtain ⟨My, hMy⟩ := isBounded_iff_forall_norm_le.mp
        (Metric.isBounded_range_of_tendsto yseq hy_lim)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa [Function.comp_def] using
          (tendsto_const_div_atTop_nhds_zero_nat (max My 0)).comp (tendsto_add_atTop_nat 1))
      rw [hTv_sub k, norm_smul, norm_inv, RCLike.norm_ofReal,
        abs_of_pos (by linarith [hidx k] : 0 < ‖wseq (idx k)‖), ← div_eq_inv_mul]
      exact div_le_div₀ (le_max_right My 0) ((hMy _ ⟨idx k, rfl⟩).trans (le_max_left My 0))
        (by positivity) (by exact_mod_cast (hidx k).le)
    have hcomp := hT.isCompact_closure_image_closedBall 1
    obtain ⟨v0, _, φ, hφ_mono, hφ_lim⟩ :=
      hcomp.tendsto_subseq (x := fun k ↦ T (v k)) fun k ↦
        subset_closure ⟨v k, by simp [mem_closedBall, dist_zero_right, hv_norm k], rfl⟩
    have hv_lim : Tendsto (fun k ↦ v (φ k)) atTop (𝓝 v0) := by
      have heq : (fun k ↦ v (φ k)) =
          fun k ↦ T (v (φ k)) + ((1 : E →L[𝕜] E) - T) (v (φ k)) :=
        funext fun k ↦ by simp
      rw [heq]; simpa using hφ_lim.add (hTv0.comp hφ_mono.tendsto_atTop)
    have hv0_K : v0 ∈ K := by
      have h1 : Tendsto (fun k ↦ ((1 : E →L[𝕜] E) - T) (v (φ k))) atTop
          (𝓝 (((1 : E →L[𝕜] E) - T) v0)) :=
        (((1 : E →L[𝕜] E) - T).continuous.tendsto v0).comp hv_lim
      exact tendsto_nhds_unique h1 (hTv0.comp hφ_mono.tendsto_atTop)
    have hge1 : 1 ≤ ‖v0 - v0‖ :=
      ge_of_tendsto ((hv_lim.sub_const v0).norm)
        (Eventually.of_forall fun k ↦ hv_dist (φ k) v0 hv0_K)
    simp at hge1; linarith
  obtain ⟨C, hC⟩ := hbdd
  have hcomp := hT.isCompact_closure_image_closedBall (max C 1)
  obtain ⟨w0, _, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq (x := fun n ↦ T (wseq n)) fun n ↦
      subset_closure ⟨wseq n, by
        rw [mem_closedBall, dist_zero_right]; exact (hC n).trans (le_max_left C 1), rfl⟩
  have hw_lim : Tendsto (fun k ↦ wseq (φ k)) atTop (𝓝 (w0 + y)) := by
    have heq : (fun k ↦ wseq (φ k)) = fun k ↦ T (wseq (φ k)) + yseq (φ k) := funext fun k ↦ by
      have h1 : ((1 : E →L[𝕜] E) - T) (wseq (φ k)) = yseq (φ k) := hw_eq (φ k)
      have h2 : wseq (φ k) - T (wseq (φ k)) = yseq (φ k) := by simpa using h1
      rw [← h2]; abel
    rw [heq]; exact hφ_lim.add (hy_lim.comp hφ_mono.tendsto_atTop)
  have hgoal : ((1 : E →L[𝕜] E) - T) (w0 + y) = y :=
    tendsto_nhds_unique ((((1 : E →L[𝕜] E) - T).continuous.tendsto (w0 + y)).comp hw_lim)
      ((hy_lim.comp hφ_mono.tendsto_atTop).congr fun k ↦ (hw_eq (φ k)).symm)
  exact ⟨w0 + y, hgoal⟩

/-- **Exact Riesz–Schauder Dichotomy** for `1 - T` (`T` compact on a Banach space `E` over
`[RCLike 𝕜]`): `1 - T` is injective iff it is surjective.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 6.6 (Fredholm alternative)" (relation := adapted)]
theorem injective_iff_surjective_id_sub {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {T : E →L[𝕜] E} (hT : IsCompactOperator T) :
    Function.Injective ((1 : E →L[𝕜] E) - T) ↔ Function.Surjective ((1 : E →L[𝕜] E) - T) := by
  constructor
  · intro hinj
    rcases IsCompactOperator.hasEigenvalue_or_mem_resolventSet hT (one_ne_zero (α := 𝕜)) with
      heig | hres
    · exfalso
      obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
      have h0 : ((1 : E →L[𝕜] E) - T) v = 0 := by
        have hTv : T v = v := by simpa [Module.End.mem_eigenspace_iff] using hv.1
        simp [hTv]
      exact hv.2 (hinj (by simpa using h0))
    · have hu : IsUnit ((1 : E →L[𝕜] E) - T) := by
        have h := hres
        rw [resolventSet, mem_ofPred_eq, Algebra.algebraMap_eq_smul_one, one_smul] at h
        exact h
      obtain ⟨u, hu_eq⟩ := hu
      intro y
      refine ⟨u.inv y, ?_⟩
      rw [← hu_eq]
      exact congrFun (congrArg DFunLike.coe u.mul_inv) y
  · intro hsurj
    by_contra hninj
    obtain ⟨e₀, he₀_ne, he₀_ker⟩ : ∃ e : E, e ≠ 0 ∧ ((1 : E →L[𝕜] E) - T) e = 0 := by
      have : ¬ ∀ x : E, ((1 : E →L[𝕜] E) - T) x = 0 → x = 0 := fun h ↦ hninj fun a b hab ↦
        sub_eq_zero.mp (h (a - b) (by rw [map_sub, hab, sub_self]))
      push Not at this; obtain ⟨e, he0, hne⟩ := this; exact ⟨e, hne, he0⟩
    -- Inductively build `eₙ` with `((1 : E →L[𝕜] E) - T) e_{n+1} = eₙ` using surjectivity.
    let lift : E → E := fun y ↦ (hsurj y).choose
    have hlift : ∀ y, ((1 : E →L[𝕜] E) - T) (lift y) = y := fun y ↦ (hsurj y).choose_spec
    let e : ℕ → E := fun n ↦ lift^[n] e₀
    let S : E →L[𝕜] E := (1 : E →L[𝕜] E) - T
    have hpow_zero : ∀ n, (S ^ (n + 1)) (e n) = 0 := fun n ↦ by
      induction n with
      | zero => simpa [S, e, pow_one] using he₀_ker
      | succ k ih =>
        have : (S ^ (k + 2)) (e (k + 1)) = (S ^ (k + 1)) (S (lift (e k))) := by
          rw [show e (k + 1) = lift (e k) from Function.iterate_succ_apply' lift k e₀,
            pow_succ, mul_apply_eq_comp]
        rw [this, hlift, ih]
    have hpow_ne : ∀ n, (S ^ n) (e n) = e₀ := fun n ↦ by
      induction n with
      | zero => simp [e]
      | succ k ih =>
        have : (S ^ (k + 1)) (e (k + 1)) = (S ^ k) (S (lift (e k))) := by
          rw [show e (k + 1) = lift (e k) from Function.iterate_succ_apply' lift k e₀,
            pow_succ, mul_apply_eq_comp]
        rw [this, hlift, ih]
    let K : ℕ → Submodule 𝕜 E := fun n ↦ LinearMap.ker (S ^ n).toLinearMap
    have hK_mono : ∀ {m n : ℕ}, m ≤ n → K m ≤ K n := fun {m n} hmn x hx ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      change (S ^ (m + k)) x = 0
      rw [add_comm, pow_add, mul_apply_eq_comp, show (S ^ m) x = 0 from hx, map_zero]
    have hK_closed : ∀ n, IsClosed (K n : Set E) := fun n ↦ by
      change IsClosed ((S ^ n) ⁻¹' {0})
      exact isClosed_singleton.preimage (S ^ n).continuous
    -- By Riesz's lemma, choose `uₙ ∈ K (n + 1)` with `‖uₙ‖ = 1` and `dist(uₙ, K n) ≥ 1 / 2`.
    have hex_u : ∀ n : ℕ, ∃ u : E, u ∈ K (n + 1) ∧ ‖u‖ = 1 ∧ ∀ z ∈ K n, (1 / 2 : ℝ) ≤ ‖u - z‖ :=
      fun n ↦ by
        have hnot : ∃ x : K (n + 1), x.1 ∉ K n :=
          ⟨⟨e n, hpow_zero n⟩, fun hm ↦ he₀_ne (by rw [← hpow_ne n]; exact hm)⟩
        let Ksub : Submodule 𝕜 (K (n + 1)) := (K n).comap (K (n + 1)).subtype
        have hKsub_c : IsClosed (Ksub : Set (K (n + 1))) :=
          (hK_closed n).preimage continuous_subtype_val
        have hKsub_ne : ∃ x : K (n + 1), x ∉ Ksub := by
          obtain ⟨x, hx⟩ := hnot; exact ⟨x, hx⟩
        obtain ⟨u, _, hu_n, hu_d⟩ :=
          riesz_lemma_of_lt_one (𝕜 := 𝕜) hKsub_c hKsub_ne (by norm_num : (1 / 2 : ℝ) < 1)
        exact ⟨u.1, u.2, hu_n, fun z hz ↦ hu_d ⟨z, hK_mono (Nat.le_succ n) hz⟩ hz⟩
    choose u huK hu_norm hu_dist using hex_u
    have hsep : ∀ {m n : ℕ}, m < n → (1 / 2 : ℝ) ≤ ‖T (u n) - T (u m)‖ := fun {m n} hmn ↦ by
      have hmem : u m + S (u n) - S (u m) ∈ K n := by
        have h1 : u m ∈ K n := hK_mono hmn (huK m)
        have h2 : S (u n) ∈ K n := by
          change (S ^ n) (S (u n)) = 0
          have := huK n; change (S ^ (n + 1)) (u n) = 0 at this
          rwa [pow_succ, mul_apply_eq_comp] at this
        have h3 : S (u m) ∈ K n := by
          have : S (u m) ∈ K m := by
            change (S ^ m) (S (u m)) = 0
            have := huK m; change (S ^ (m + 1)) (u m) = 0 at this
            rwa [pow_succ, mul_apply_eq_comp] at this
          exact hK_mono hmn.le this
        exact (K n).sub_mem ((K n).add_mem h1 h2) h3
      have heq : T (u n) - T (u m) = u n - (u m + S (u n) - S (u m)) := by
        simp [S]; abel
      rw [heq]; exact hu_dist n _ hmem
    have hcomp := hT.isCompact_closure_image_closedBall 1
    obtain ⟨_, _, φ, hφ_mono, hφ_lim⟩ :=
      hcomp.tendsto_subseq (x := fun n ↦ T (u n)) fun n ↦
        subset_closure ⟨u n, by simp [mem_closedBall, dist_zero_right, hu_norm n], rfl⟩
    have hcauchy := hφ_lim.cauchySeq
    rw [Metric.cauchySeq_iff] at hcauchy
    obtain ⟨N, hN⟩ := hcauchy (1 / 2) (by norm_num)
    have hlt := hN (N + 1) (Nat.le_succ N) N le_rfl
    rw [dist_eq_norm] at hlt
    dsimp only [Function.comp_apply] at hlt
    linarith [hsep (hφ_mono (Nat.lt_succ_self N))]

/-- `1 - T` is bijective iff it is injective (`T` compact on a Banach space).
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 6.6 (Fredholm alternative)" (relation := adapted)]
theorem bijective_iff_injective_id_sub {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {T : E →L[𝕜] E} (hT : IsCompactOperator T) :
    Function.Bijective ((1 : E →L[𝕜] E) - T) ↔ Function.Injective ((1 : E →L[𝕜] E) - T) :=
  ⟨fun h ↦ h.1, fun hinj ↦ ⟨hinj, (injective_iff_surjective_id_sub hT).mp hinj⟩⟩

/-- `1 - T` is a unit in `E →L[𝕜] E` iff it is injective (`T` compact on a Banach space).
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 6.6 (Fredholm alternative)" (relation := adapted)]
theorem isUnit_iff_injective_id_sub {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {T : E →L[𝕜] E} (hT : IsCompactOperator T) :
    IsUnit ((1 : E →L[𝕜] E) - T) ↔ Function.Injective ((1 : E →L[𝕜] E) - T) := by
  constructor
  · rintro ⟨u, hu⟩ a b hab
    rw [← hu] at hab
    have h := congrArg u.inv hab
    simpa [← mul_apply_eq_comp] using h
  · intro hinj
    rcases IsCompactOperator.hasEigenvalue_or_mem_resolventSet hT (one_ne_zero (α := 𝕜)) with
      heig | hres
    · exfalso
      obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
      have hTv : T v = v := by simpa [Module.End.mem_eigenspace_iff] using hv.1
      exact hv.2 (hinj (by simp [hTv]))
    · rw [resolventSet, mem_ofPred_eq, Algebra.algebraMap_eq_smul_one, one_smul] at hres
      exact hres

end RieszSchauderCore

section FredholmAlternative

/-- **Annihilator Characterization of `range (1 - T)`**:
`y ∈ range (1 - T) ↔ ∀ φ ∈ ker (1 - T*), φ y = 0`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 6.6 (Fredholm alternative)" (relation := adapted)]
theorem range_id_sub_eq_annihilator {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {T : E →L[𝕜] E} (hT : IsCompactOperator T) :
    (LinearMap.range ((1 : E →L[𝕜] E) - T).toLinearMap : Set E) =
      {y : E | ∀ φ ∈ LinearMap.ker
        ((1 : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) - clmDual T).toLinearMap, φ y = 0} := by
  set R : Submodule 𝕜 E := LinearMap.range ((1 : E →L[𝕜] E) - T).toLinearMap
  have hR_closed : IsClosed (R : Set E) := isClosed_range_id_sub hT
  ext y; constructor
  · rintro ⟨x, rfl⟩ φ hφ
    have h0 : (1 - clmDual T) φ = 0 := hφ
    have h1 := congrFun (congrArg DFunLike.coe h0) x
    simpa [clmDual_apply, map_sub] using h1
  · intro hann
    by_contra hnot
    have : IsClosed (R : Set E) := hR_closed
    have hq_ne : R.mkQ y ≠ 0 := fun h0 ↦ hnot ((Submodule.Quotient.mk_eq_zero R).mp h0)
    have hnorm_ne : ‖R.mkQ y‖ ≠ 0 := norm_ne_zero_iff.mpr hq_ne
    obtain ⟨g, _, hgy⟩ := exists_dual_vector 𝕜 (R.mkQ y) hnorm_ne
    let φ : StrongDual 𝕜 E := g.comp R.mkQL
    have hφ_ker : φ ∈ LinearMap.ker
        ((1 : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) - clmDual T).toLinearMap := by
      change ((1 : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) - clmDual T) φ = 0
      ext x
      have hxR : ((1 : E →L[𝕜] E) - T) x ∈ R := ⟨x, rfl⟩
      change φ x - φ (T x) = 0
      rw [← map_sub]
      change g (Submodule.Quotient.mk (((1 : E →L[𝕜] E) - T) x)) = 0
      rw [(Submodule.Quotient.mk_eq_zero R).mpr hxR, map_zero]
    have hφy : φ y = 0 := hann φ hφ_ker
    simp only [φ, ContinuousLinearMap.comp_apply, Submodule.mkQL_apply] at hφy
    rw [hgy] at hφy
    exact hnorm_ne (by exact_mod_cast hφy)

/-- **Exact Fredholm Index `0` on Arbitrary Banach Spaces**:
`Module.finrank 𝕜 (ker (1 - T)) = Module.finrank 𝕜 (ker (1 - T*))` for every compact operator
`T : E →L[𝕜] E` over `[RCLike 𝕜]`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 6.6 (Fredholm alternative)" (relation := adapted)]
theorem finrank_ker_eq_finrank_ker_dual {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {T : E →L[𝕜] E} (hT : IsCompactOperator T) :
    Module.finrank 𝕜 (LinearMap.ker ((1 : E →L[𝕜] E) - T).toLinearMap) =
      Module.finrank 𝕜 (LinearMap.ker
        ((1 : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) - clmDual T).toLinearMap) := by
  set K : Submodule 𝕜 E := LinearMap.ker ((1 : E →L[𝕜] E) - T).toLinearMap
  set Kd : Submodule 𝕜 (StrongDual 𝕜 E) :=
    LinearMap.ker ((1 : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) - clmDual T).toLinearMap
  set R : Submodule 𝕜 E := LinearMap.range ((1 : E →L[𝕜] E) - T).toLinearMap
  have : FiniteDimensional 𝕜 K := finiteDimensional_ker_id_sub hT
  have : FiniteDimensional 𝕜 Kd := finiteDimensional_ker_id_sub (isCompactOperator_dualMap hT)
  have hann := range_id_sub_eq_annihilator hT
  set n := Module.finrank 𝕜 K
  set m := Module.finrank 𝕜 Kd
  -- Build biorthogonal functionals in `StrongDual 𝕜 E` for any linearly independent tuple.
  have hbiorth_dual : ∀ (k : ℕ) (e : Fin k → E), LinearIndependent 𝕜 e →
      ∃ φ : Fin k → StrongDual 𝕜 E, ∀ i j : Fin k, φ i (e j) = if i = j then 1 else 0 := by
    intro k e he
    have hex : ∀ i : Fin k, ∃ φ : StrongDual 𝕜 E,
        ∀ j : Fin k, φ (e j) = if i = j then 1 else 0 := by
      intro i
      let W : Submodule 𝕜 E := Submodule.span 𝕜 (e '' {j : Fin k | j ≠ i})
      have : FiniteDimensional 𝕜 W :=
        FiniteDimensional.span_of_finite 𝕜 ((Set.toFinite _).image e)
      have hW_c : IsClosed (W : Set E) := Submodule.closed_of_finiteDimensional W
      have hei_not : e i ∉ W := fun hm ↦ by
        have hlin := (Fintype.linearIndependent_iff.mp he)
        obtain ⟨c, hc_supp, hc_sum⟩ := (Finsupp.mem_span_image_iff_linearCombination 𝕜).mp hm
        let d : Fin k → 𝕜 := fun j ↦ (if j = i then (1 : 𝕜) else 0) - c j
        have hd_sum : ∑ j : Fin k, d j • e j = 0 := by
          simp_rw [d, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
            Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
          have hc_eq : ∑ j : Fin k, c j • e j = e i := by
            rw [← hc_sum, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
            exact fun _ ↦ zero_smul _ _
          rw [hc_eq, sub_self]
        have h0 := hlin d hd_sum i
        have hci0 : c i = 0 := by
          by_contra hne
          exact (hc_supp (Finsupp.mem_support_iff.mpr hne)) rfl
        simp [d, hci0] at h0
      have : IsClosed (W : Set E) := hW_c
      have hq_ne : W.mkQ (e i) ≠ 0 := fun h0 ↦ hei_not ((Submodule.Quotient.mk_eq_zero W).mp h0)
      obtain ⟨g, _, hgv⟩ := exists_dual_vector 𝕜 (W.mkQ (e i)) (norm_ne_zero_iff.mpr hq_ne)
      let φ : StrongDual 𝕜 E := ((‖W.mkQ (e i)‖ : 𝕜)⁻¹) • (g.comp W.mkQL)
      refine ⟨φ, fun j ↦ ?_⟩
      by_cases hji : i = j
      · subst hji
        simp only [φ, smul_apply, ContinuousLinearMap.comp_apply,
          Submodule.mkQL_apply, smul_eq_mul, ↓reduceIte]
        rw [hgv, inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hq_ne))]
      · have hjW : e j ∈ W := Submodule.subset_span ⟨j, Ne.symm hji, rfl⟩
        simp [φ, hji, Submodule.mkQL_apply, (Submodule.Quotient.mk_eq_zero W).mpr hjW]
    choose φ hφ using hex
    exact ⟨φ, hφ⟩
  -- Build biorthogonal vectors in `E` for any linearly independent dual tuple.
  have hbiorth_vec : ∀ (k : ℕ) (ψ : Fin k → StrongDual 𝕜 E), LinearIndependent 𝕜 ψ →
      ∃ z : Fin k → E, ∀ i j : Fin k, ψ i (z j) = if i = j then 1 else 0 := by
    intro k ψ hψ
    let ev : E →ₗ[𝕜] (Fin k → 𝕜) :=
      { toFun := fun x i ↦ ψ i x
        map_add' := fun x y ↦ funext fun i ↦ map_add _ _ _
        map_smul' := fun c x ↦ funext fun i ↦ map_smul _ _ _ }
    have hev_surj : Function.Surjective ev := by
      by_contra hnsurj
      have hne_top : LinearMap.range ev ≠ ⊤ := fun htop ↦
        hnsurj (LinearMap.range_eq_top.mp htop)
      obtain ⟨w, _, hw_not⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hne_top)
      obtain ⟨α, hα_ker, hα_ne⟩ : ∃ α : (Fin k → 𝕜) →ₗ[𝕜] 𝕜,
          (∀ y ∈ LinearMap.range ev, α y = 0) ∧ α w ≠ 0 := by
        have hRc : IsClosed (LinearMap.range ev : Set (Fin k → 𝕜)) :=
          Submodule.closed_of_finiteDimensional _
        have : IsClosed (LinearMap.range ev : Set (Fin k → 𝕜)) := hRc
        obtain ⟨L, _, hL_w⟩ := exists_dual_vector 𝕜 ((LinearMap.range ev).mkQ w)
          (norm_ne_zero_iff.mpr fun h0 ↦
            hw_not ((Submodule.Quotient.mk_eq_zero _).mp h0))
        refine ⟨L.toLinearMap.comp (LinearMap.range ev).mkQ, fun y hy ↦ ?_, ?_⟩
        · simp [(Submodule.Quotient.mk_eq_zero _).mpr hy]
        · change L ((LinearMap.range ev).mkQ w) ≠ 0
          rw [hL_w]
          exact RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr fun h0 ↦
            hw_not ((Submodule.Quotient.mk_eq_zero _).mp h0))
      let c : Fin k → 𝕜 := fun i ↦ α (Pi.single i 1)
      have hc_sum : ∑ i : Fin k, c i • ψ i = 0 := by
        ext x
        have hdecomp : ev x = ∑ i : Fin k, (ψ i x) • Pi.single i (1 : 𝕜) := by
          ext j; simp [ev, Finset.sum_apply, Pi.single_apply]
        have h0 : α (ev x) = 0 := hα_ker (ev x) ⟨x, rfl⟩
        rw [hdecomp, map_sum] at h0
        simpa [c, mul_comm] using h0
      have hc0 : ∀ i : Fin k, c i = 0 := Fintype.linearIndependent_iff.mp hψ c hc_sum
      have hw_dec : w = ∑ i : Fin k, w i • Pi.single i (1 : 𝕜) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      apply hα_ne
      rw [hw_dec, map_sum]; simp [c, hc0]
    choose z hz using fun j : Fin k ↦ hev_surj (Pi.single j 1)
    refine ⟨z, fun i j ↦ ?_⟩
    have := congrFun (hz j) i
    simpa [ev, Pi.single_apply, eq_comm] using this
  -- Build bases of `K` and `Kd`.
  let bK : Basis (Fin n) 𝕜 K := Module.finBasis 𝕜 K
  let bKd : Basis (Fin m) 𝕜 Kd := Module.finBasis 𝕜 Kd
  have he_li : LinearIndependent 𝕜 (fun i : Fin n ↦ (bK i).1) :=
    bK.linearIndependent.map' K.subtype K.ker_subtype
  have hψ_li : LinearIndependent 𝕜 (fun j : Fin m ↦ (bKd j).1) :=
    bKd.linearIndependent.map' Kd.subtype Kd.ker_subtype
  obtain ⟨φ, hφ⟩ := hbiorth_dual n (fun i ↦ (bK i).1) he_li
  obtain ⟨z, hz⟩ := hbiorth_vec m (fun j ↦ (bKd j).1) hψ_li
  -- Prove `n ≤ m` (contradicting `m < n` via `clmDual (T + F)`) and `m ≤ n` (via `T + F`).
  apply le_antisymm
  · by_contra hlt; push Not at hlt
    let F : E →L[𝕜] E := ∑ j : Fin m, (φ ⟨j.1, j.2.trans hlt⟩).smulRight (z j)
    have hF_fin : FiniteDimensional 𝕜 (LinearMap.range F.toLinearMap) := by
      have := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range z)
      refine Submodule.finiteDimensional_of_le (S₁ := LinearMap.range F.toLinearMap)
        (S₂ := Submodule.span 𝕜 (range z)) ?_
      rintro _ ⟨x, rfl⟩
      change F x ∈ Submodule.span 𝕜 (range z)
      simp only [F, sum_apply, ContinuousLinearMap.smulRight_apply]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hTF_dual_comp : IsCompactOperator (clmDual (T + F)) :=
      isCompactOperator_dualMap (hT.add (isCompactOperator_of_finiteDimensional_range hF_fin))
    let Idual : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E := 1
    have hinj_d : Function.Injective (Idual - clmDual (T + F)) := fun a b hab ↦ by
      set ψ : StrongDual 𝕜 E := a - b
      have hψ0 : (Idual - clmDual (T + F)) ψ = 0 := by rw [map_sub, hab, sub_self]
      have hψ_z : ∀ j : Fin m, ψ (z j) = 0 := fun j ↦ by
        have hv := congrFun (congrArg DFunLike.coe hψ0) (bK ⟨j.1, j.2.trans hlt⟩).1
        have h1 : ((1 : E →L[𝕜] E) - T) (bK ⟨j.1, j.2.trans hlt⟩).1 = 0 :=
          (bK ⟨j.1, j.2.trans hlt⟩).2
        have h2 : F (bK ⟨j.1, j.2.trans hlt⟩).1 = z j := by
          simp only [F, sum_apply, ContinuousLinearMap.smulRight_apply]
          rw [Finset.sum_eq_single j]
          · simp [hφ]
          · intro k _ hne
            have hne' : (⟨k.1, k.2.trans hlt⟩ : Fin n) ≠ ⟨j.1, j.2.trans hlt⟩ := fun he ↦
              hne (Fin.ext (congrArg (fun x : Fin n ↦ x.1) he))
            rw [hφ ⟨k.1, k.2.trans hlt⟩ ⟨j.1, j.2.trans hlt⟩, ite_eq_right hne', zero_smul]
          · intro hmem; exact absurd (Finset.mem_univ j) hmem
        have hcalc : ((Idual - clmDual (T + F)) ψ) (bK ⟨j.1, j.2.trans hlt⟩).1 =
            ψ (((1 : E →L[𝕜] E) - T) (bK ⟨j.1, j.2.trans hlt⟩).1 -
              F (bK ⟨j.1, j.2.trans hlt⟩).1) := by
          simp [Idual, clmDual_apply, map_sub, map_add]; ring
        rw [hcalc, h1, h2, zero_sub, map_neg] at hv
        exact neg_eq_zero.mp hv
      have hψ_F : clmDual F ψ = 0 := by
        ext x; simp [clmDual_apply, F, map_sum, map_smul, hψ_z]
      have hψ_Kd : ψ ∈ Kd := by
        change (Idual - clmDual T) ψ = 0
        have heq : (Idual - clmDual T) ψ - clmDual F ψ = 0 := by
          ext x
          have hv := congrFun (congrArg DFunLike.coe hψ0) x
          simpa [Idual, clmDual_apply, map_add, sub_sub] using hv
        rwa [hψ_F, sub_zero] at heq
      have hψ_rep : ψ = ∑ j : Fin m, bKd.repr ⟨ψ, hψ_Kd⟩ j • (bKd j).1 := by
        have h := (congrArg Subtype.val (bKd.sum_repr ⟨ψ, hψ_Kd⟩)).symm
        simp only [Submodule.coe_sum, SetLike.val_smul] at h; exact h
      have hc0 : ∀ j : Fin m, bKd.repr ⟨ψ, hψ_Kd⟩ j = 0 := fun j ↦ by
        have h1 := hψ_z j
        rw [hψ_rep, sum_apply] at h1
        simpa [hz, eq_comm] using h1
      exact sub_eq_zero.mp (show ψ = 0 by
        rw [hψ_rep]; exact Finset.sum_eq_zero fun j _ ↦ by simp [hc0 j])
    have hsurj_d := (injective_iff_surjective_id_sub hTF_dual_comp).mp hinj_d
    obtain ⟨χ, hχ⟩ := hsurj_d (φ ⟨m, hlt⟩)
    let em : E := (bK ⟨m, hlt⟩).1
    have h1 : ((1 : E →L[𝕜] E) - T) em = 0 := (bK ⟨m, hlt⟩).2
    have h2 : F em = 0 := by
      simp only [F, sum_apply, ContinuousLinearMap.smulRight_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : (⟨j.1, j.2.trans hlt⟩ : Fin n) ≠ ⟨m, hlt⟩ := fun he ↦
        Nat.ne_of_lt j.2 (congrArg Fin.val he)
      rw [hφ ⟨j.1, j.2.trans hlt⟩ ⟨m, hlt⟩, ite_eq_right hne, zero_smul]
    have hv := congrFun (congrArg DFunLike.coe hχ) em
    have hcalc : ((Idual - clmDual (T + F)) χ) em = χ (((1 : E →L[𝕜] E) - T) em - F em) := by
      simp [Idual, clmDual_apply, map_sub, map_add]; ring
    rw [hcalc, h1, h2, sub_self, map_zero] at hv
    have hm1 : φ ⟨m, hlt⟩ em = 1 := by simp [em, hφ]
    rw [hm1] at hv
    exact one_ne_zero hv.symm
  · by_contra hlt; push Not at hlt
    let F : E →L[𝕜] E := ∑ i : Fin n, (φ i).smulRight (z ⟨i.1, i.2.trans hlt⟩)
    have hF_fin : FiniteDimensional 𝕜 (LinearMap.range F.toLinearMap) := by
      have := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range z)
      refine Submodule.finiteDimensional_of_le (S₁ := LinearMap.range F.toLinearMap)
        (S₂ := Submodule.span 𝕜 (range z)) ?_
      rintro _ ⟨x, rfl⟩
      change F x ∈ Submodule.span 𝕜 (range z)
      simp only [F, sum_apply, ContinuousLinearMap.smulRight_apply]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.1, i.2.trans hlt⟩, rfl⟩)
    have hTF_comp : IsCompactOperator (T + F) :=
      hT.add (isCompactOperator_of_finiteDimensional_range hF_fin)
    have hinj : Function.Injective ((1 : E →L[𝕜] E) - (T + F)) := fun a b hab ↦ by
      have h0 : ((1 : E →L[𝕜] E) - (T + F)) (a - b) = 0 := by rw [map_sub, hab, sub_self]
      set x := a - b
      have hTx : ((1 : E →L[𝕜] E) - T) x = F x := sub_eq_zero.mp (by
        have : ((1 : E →L[𝕜] E) - T) x - F x = 0 := by simpa [sub_sub] using h0
        exact this)
      have hFx_R : F x ∈ R := ⟨x, hTx⟩
      have hφ0 : ∀ i : Fin n, φ i x = 0 := fun i ↦ by
        have hmem : F x ∈ (R : Set E) := hFx_R
        rw [hann] at hmem
        have hval := hmem (bKd ⟨i.1, i.2.trans hlt⟩).1 (bKd ⟨i.1, i.2.trans hlt⟩).2
        simp only [F, sum_apply, ContinuousLinearMap.smulRight_apply,
          map_sum, map_smul, smul_eq_mul, hz, mul_ite, mul_one, mul_zero] at hval
        rw [Finset.sum_eq_single i] at hval
        · simpa using hval
        · intro k _ hne
          have hne' : i.1 ≠ k.1 := fun he ↦ hne (Fin.ext he.symm)
          simp [hne']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hFx0 : F x = 0 := by
        simp [F, hφ0]
      have hxK : x ∈ K := by
        change ((1 : E →L[𝕜] E) - T) x = 0; rw [hTx, hFx0]
      have hx_rep : x = ∑ i : Fin n, bK.repr ⟨x, hxK⟩ i • (bK i).1 := by
        have h := (congrArg Subtype.val (bK.sum_repr ⟨x, hxK⟩)).symm
        simp only [Submodule.coe_sum, SetLike.val_smul] at h; exact h
      have hc0 : ∀ i : Fin n, bK.repr ⟨x, hxK⟩ i = 0 := fun i ↦ by
        have h1 := hφ0 i
        rw [hx_rep, map_sum] at h1
        simpa [hφ] using h1
      exact sub_eq_zero.mp (show x = 0 by
        rw [hx_rep]; exact Finset.sum_eq_zero fun i _ ↦ by simp [hc0 i])
    have hsurj := (injective_iff_surjective_id_sub hTF_comp).mp hinj
    obtain ⟨x, hx⟩ := hsurj (z ⟨n, hlt⟩)
    have hsum : ((1 : E →L[𝕜] E) - T) x = z ⟨n, hlt⟩ + F x := by
      have : ((1 : E →L[𝕜] E) - T) x - F x = z ⟨n, hlt⟩ := by simpa [sub_sub] using hx
      exact eq_add_of_sub_eq this
    have hmem : z ⟨n, hlt⟩ + F x ∈ (R : Set E) := ⟨x, hsum⟩
    rw [hann] at hmem
    have hval := hmem (bKd ⟨n, hlt⟩).1 (bKd ⟨n, hlt⟩).2
    have hF0 : (bKd ⟨n, hlt⟩).1 (F x) = 0 := by
      simp only [F, sum_apply, ContinuousLinearMap.smulRight_apply,
        map_sum, map_smul, smul_eq_mul, hz]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : (⟨n, hlt⟩ : Fin m) ≠ ⟨i.1, i.2.trans hlt⟩ := fun he ↦
        Nat.ne_of_gt i.2 (congrArg Fin.val he)
      simp [hne]
    rw [map_add, hF0, add_zero, hz, ite_eq_left rfl] at hval
    exact one_ne_zero hval

end FredholmAlternative

section Spectrum

/-- **Discrete Nonzero Spectrum**: for any compact operator `T : E →L[𝕜] E` on a Banach space over
`[RCLike 𝕜]` and any `r > 0`, only finitely many `μ : 𝕜` with `r ≤ ‖μ‖` fail to have injective
`μ • (1 : E →L[𝕜] E) - T`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 6.8 (Spectrum of compact operators)" (relation := adapted),
  nolint unusedArguments]
theorem finite_non_injective_eigenvals {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {T : E →L[𝕜] E} (hT : IsCompactOperator T) {r : ℝ} (hr : 0 < r) :
    {μ : 𝕜 | r ≤ ‖μ‖ ∧ ¬ Function.Injective (μ • (1 : E →L[𝕜] E) - T)}.Finite := by
  by_contra hinf
  have hbuild : ∀ s : Finset 𝕜,
      ∃ μ : 𝕜, r ≤ ‖μ‖ ∧ ¬ Function.Injective (μ • (1 : E →L[𝕜] E) - T) ∧ μ ∉ s := fun s ↦ by
    obtain ⟨μ, hμ, hns⟩ := Set.Infinite.exists_notMem_finset hinf s
    exact ⟨μ, hμ.1, hμ.2, hns⟩
  let step : Finset 𝕜 → 𝕜 := fun s ↦ (hbuild s).choose
  have hstep : ∀ s, r ≤ ‖step s‖ ∧ ¬ Function.Injective (step s • (1 : E →L[𝕜] E) - T) ∧
      step s ∉ s := fun s ↦ (hbuild s).choose_spec
  let S : ℕ → Finset 𝕜 := Nat.rec ∅ fun _ s ↦ insert (step s) s
  let μ : ℕ → 𝕜 := fun n ↦ step (S n)
  have hμ_ge : ∀ n, r ≤ ‖μ n‖ := fun n ↦ (hstep (S n)).1
  have hμ_ninj : ∀ n, ¬ Function.Injective (μ n • (1 : E →L[𝕜] E) - T) := fun n ↦ (hstep (S n)).2.1
  have hS_sub : ∀ {m n}, m ≤ n → S m ⊆ S n := fun {m n} hmn ↦ by
    induction hmn with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans (Finset.subset_insert _ _)
  have hμ_mem_S : ∀ {m n}, m < n → μ m ∈ S n := fun {m n} hmn ↦
    hS_sub hmn (Finset.mem_insert_self _ _)
  have hμ_inj : Function.Injective μ := fun m n heq ↦ by
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exfalso; exact (hstep (S n)).2.2 (by
        change μ n ∈ S n; rw [← heq]; exact hμ_mem_S hlt)
    · rfl
    · exfalso; exact (hstep (S m)).2.2 (by
        change μ m ∈ S m; rw [heq]; exact hμ_mem_S hgt)
  have hex_e : ∀ n, ∃ e : E, e ≠ 0 ∧ T e = μ n • e := fun n ↦ by
    have : ¬ ∀ x : E, (μ n • (1 : E →L[𝕜] E) - T) x = 0 → x = 0 := fun h ↦ hμ_ninj n fun a b hab ↦
      sub_eq_zero.mp (h (a - b) (by rw [map_sub, hab, sub_self]))
    push Not at this
    obtain ⟨e, he0, hne⟩ := this
    exact ⟨e, hne, (sub_eq_zero.mp (by simpa using he0)).symm⟩
  choose e he_ne he_eig using hex_e
  have he_li : ∀ n : ℕ, LinearIndependent 𝕜 (fun i : Fin n ↦ e i) := fun n ↦ by
    induction n with
    | zero => exact linearIndependent_empty_type
    | succ k ih =>
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_castSucc] at hc
      have hT_hc : T (∑ i : Fin k, c i.castSucc • e i + c (Fin.last k) • e k) = 0 := by
        simpa [Fin.val_castSucc, Fin.val_last] using congrArg T hc
      simp only [map_add, map_sum, map_smul, he_eig] at hT_hc
      have hdiff : ∑ i : Fin k, (c i.castSucc * (μ i - μ k)) • e i = 0 := by
        have hmul := congrArg (μ k • ·) hc
        simp only [smul_add, Finset.smul_sum, smul_smul, smul_zero,
          Fin.val_castSucc, Fin.val_last] at hmul
        have hsub : (∑ i : Fin k, c i.castSucc • μ i • e i + c (Fin.last k) • μ k • e k) -
            (∑ i : Fin k, (μ k * c i.castSucc) • e i + (μ k * c (Fin.last k)) • e k) = 0 := by
          rw [hT_hc, hmul, sub_self]
        have hsimp : ∑ i : Fin k, (c i.castSucc * (μ i - μ k)) • e i =
            (∑ i : Fin k, c i.castSucc • μ i • e i + c (Fin.last k) • μ k • e k) -
            (∑ i : Fin k, (μ k * c i.castSucc) • e i + (μ k * c (Fin.last k)) • e k) := by
          rw [add_sub_add_comm, show c (Fin.last k) • μ k • e k -
              (μ k * c (Fin.last k)) • e k = 0 by rw [smul_smul, mul_comm, sub_self],
            add_zero, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, ← sub_smul]; congr 1; ring
        rw [hsimp, hsub]
      have hprev := Fintype.linearIndependent_iff.mp ih (fun i ↦ c i.castSucc * (μ i - μ k)) hdiff
      have hci0 : ∀ i : Fin k, c i.castSucc = 0 := fun i ↦
        (mul_eq_zero.mp (hprev i)).resolve_right
          (sub_ne_zero.mpr fun h ↦ Nat.ne_of_lt i.2 (hμ_inj h))
      have hck : c (Fin.last k) = 0 := by
        rw [Finset.sum_eq_zero fun i _ ↦ by simp [hci0 i], zero_add] at hc
        exact (smul_eq_zero.mp hc).resolve_right (he_ne k)
      exact Fin.lastCases hck hci0
  let M : ℕ → Submodule 𝕜 E := fun n ↦ Submodule.span 𝕜 (e '' Iic n)
  have hM_fin : ∀ n, FiniteDimensional 𝕜 (M n) := fun n ↦
    FiniteDimensional.span_of_finite 𝕜 ((finite_Iic n).image e)
  have hM_closed : ∀ n, IsClosed (M n : Set E) := fun n ↦ by
    have := hM_fin n; exact Submodule.closed_of_finiteDimensional (M n)
  have hM_inv : ∀ n, ∀ x ∈ M n, (T - μ n • (1 : E →L[𝕜] E)) x ∈ M (n - 1) := by
    intro n x hx
    cases n with
    | zero =>
      have hM0 : M 0 = Submodule.span 𝕜 {e 0} := by
        simp [M, show Iic (0 : ℕ) = {0} by ext j; simp]
      rw [hM0] at hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      simp [he_eig 0]
    | succ k =>
      have hgen : ∀ y ∈ e '' Iic (k + 1), (T - μ (k + 1) • (1 : E →L[𝕜] E)) y ∈ M k := by
        rintro _ ⟨j, hj, rfl⟩
        have heq : (T - μ (k + 1) • (1 : E →L[𝕜] E)) (e j) = (μ j - μ (k + 1)) • e j := by
          simp [he_eig j, sub_smul]
        rw [heq]
        rcases (mem_Iic.mp hj).eq_or_lt with rfl | hlt
        · simp
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Nat.le_of_lt_succ hlt, rfl⟩)
      exact Submodule.span_induction hgen (by simp)
        (fun a b _ _ ha hb ↦ by rw [map_add]; exact (M k).add_mem ha hb)
        (fun c a _ ha ↦ by rw [map_smul]; exact (M k).smul_mem c ha) hx
  have hex_u : ∀ n : ℕ, ∃ u : E, u ∈ M (n + 1) ∧ ‖u‖ = 1 ∧ ∀ z ∈ M n, (1 / 2 : ℝ) ≤ ‖u - z‖ :=
    fun n ↦ by
      have hnot : e (n + 1) ∉ M n := fun hm ↦ by
        obtain ⟨c, hc_supp, hc_sum⟩ := (Finsupp.mem_span_image_iff_linearCombination 𝕜).mp hm
        have hc_le : ∀ j ∈ c.support, j ≤ n := fun j hj ↦ mem_Iic.mp (hc_supp hj)
        let d : Fin (n + 2) → 𝕜 := fun j ↦ if j.1 ≤ n then c j.1 else -1
        have hd_sum : ∑ j : Fin (n + 2), d j • e j = 0 := by
          rw [Fin.sum_univ_castSucc]
          have h1 : ∑ i : Fin (n + 1), d i.castSucc • e i = e (n + 1) := by
            have hs : ∑ j ∈ c.support, c j • e j = e (n + 1) := by
              rw [← hc_sum, Finsupp.linearCombination_apply]; rfl
            have heq_f : ∑ i : Fin (n + 1), d i.castSucc • e i =
                ∑ j ∈ Finset.range (n + 1), c j • e j :=
              Finset.sum_bij (fun (i : Fin (n + 1)) _ ↦ i.1)
                (fun i _ ↦ Finset.mem_range.mpr i.2)
                (fun _ _ _ _ h ↦ Fin.ext h)
                (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
                (fun i _ ↦ by simp [d, show i.1 ≤ n by omega])
            rw [heq_f, ← hs]
            exact (Finset.sum_subset
              (fun j hj ↦ Finset.mem_range.mpr (by have := hc_le j hj; omega))
              fun j _ hns ↦ by simp [Finsupp.notMem_support_iff.mp hns]).symm
          have hlast : d (Fin.last (n + 1)) • e (n + 1) = -e (n + 1) := by simp [d]
          simp only [Fin.val_castSucc, Fin.val_last, h1, hlast, add_neg_cancel]
        have := Fintype.linearIndependent_iff.mp (he_li (n + 2)) d hd_sum (Fin.last (n + 1))
        simp [d] at this
      let Msub : Submodule 𝕜 (M (n + 1)) := (M n).comap (M (n + 1)).subtype
      have hMsub_c : IsClosed (Msub : Set (M (n + 1))) :=
        (hM_closed n).preimage continuous_subtype_val
      have hne : ∃ x : M (n + 1), x ∉ Msub :=
        ⟨⟨e (n + 1), Submodule.subset_span ⟨n + 1, mem_Iic.mpr le_rfl, rfl⟩⟩, hnot⟩
      obtain ⟨u, _, hu_n, hu_d⟩ :=
        riesz_lemma_of_lt_one (𝕜 := 𝕜) hMsub_c hne (by norm_num : (1 / 2 : ℝ) < 1)
      have hsub_le : M n ≤ M (n + 1) :=
        Submodule.span_mono (image_mono (Iic_subset_Iic.mpr (Nat.le_succ n)))
      exact ⟨u.1, u.2, hu_n, fun z hz ↦ hu_d ⟨z, hsub_le hz⟩ hz⟩
  choose u huM hu_norm hu_dist using hex_u
  have hsep : ∀ {m n : ℕ}, m < n → r / 2 ≤ ‖T (u n) - T (u m)‖ := fun {m n} hmn ↦ by
    have hsub_mem : ∀ {a b : ℕ}, a ≤ b → M a ≤ M b := fun h ↦
      Submodule.span_mono (image_mono (Iic_subset_Iic.mpr h))
    have hmem : (μ (n + 1))⁻¹ • (T (u m) - (T - μ (n + 1) • (1 : E →L[𝕜] E)) (u n)) ∈ M n := by
      refine (M n).smul_mem _ ((M n).sub_mem ?_ (hM_inv (n + 1) (u n) (huM n)))
      have : T (u m) ∈ M (m + 1) := by
        have h1 : (T - μ (m + 1) • (1 : E →L[𝕜] E)) (u m) ∈ M m :=
          hM_inv (m + 1) (u m) (huM m)
        have h2 : μ (m + 1) • u m ∈ M (m + 1) := (M (m + 1)).smul_mem _ (huM m)
        have hsum := (M (m + 1)).add_mem (hsub_mem (Nat.le_succ m) h1) h2
        simpa [sub_add_cancel] using hsum
      exact hsub_mem (by omega) this
    have heq : T (u n) - T (u m) =
        μ (n + 1) • (u n - (μ (n + 1))⁻¹ •
          (T (u m) - (T - μ (n + 1) • (1 : E →L[𝕜] E)) (u n))) := by
      have hμne : μ (n + 1) ≠ 0 := fun h0 ↦ by
        have := hμ_ge (n + 1); simp [h0] at this; linarith
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hμne, one_smul]
      simp [sub_eq_add_neg]; abel
    rw [heq, norm_smul]
    calc r / 2 = r * (1 / 2) := by ring
      _ ≤ ‖μ (n + 1)‖ * ‖u n - (μ (n + 1))⁻¹ •
            (T (u m) - (T - μ (n + 1) • (1 : E →L[𝕜] E)) (u n))‖ :=
          mul_le_mul (hμ_ge (n + 1)) (hu_dist n _ hmem) (by norm_num) (norm_nonneg _)
  have hcomp := hT.isCompact_closure_image_closedBall 1
  obtain ⟨_, _, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq (x := fun n ↦ T (u n)) fun n ↦
      subset_closure ⟨u n, by simp [mem_closedBall, dist_zero_right, hu_norm n], rfl⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hφ_lim.cauchySeq (r / 2) (by positivity)
  have hlt := hN (N + 1) (Nat.le_succ N) N le_rfl
  rw [dist_eq_norm] at hlt
  dsimp only [Function.comp_apply] at hlt
  linarith [hsep (hφ_mono (Nat.lt_succ_self N))]

/-- **Nonzero Spectrum = Nonzero Point Spectrum** (reusing Mathlib's
`IsCompactOperator.hasEigenvalue_iff_mem_spectrum`).
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 6.8 (Spectrum of compact operators)" (relation := adapted)]
theorem mem_spectrum_iff_eigenvalue_of_ne_zero {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {T : E →L[𝕜] E} (hT : IsCompactOperator T) {μ : 𝕜} (hμ : μ ≠ 0) :
    μ ∈ spectrum 𝕜 T ↔ ∃ x : E, x ≠ 0 ∧ T x = μ • x := by
  rw [← IsCompactOperator.hasEigenvalue_iff_mem_spectrum hT hμ]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, by simpa [Module.End.mem_eigenspace_iff] using hv.1⟩
  · rintro ⟨x, hx, hTx⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨by simpa [Module.End.mem_eigenspace_iff] using hTx, hx⟩

/-- **`0 ∈ spectrum 𝕜 T` in Infinite Dimensions** (`T` compact on a Banach space `E`).
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 6.8 (Spectrum of compact operators)" (relation := adapted)]
theorem zero_mem_spectrum_of_not_finiteDimensional {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {T : E →L[𝕜] E} (hT : IsCompactOperator T) (hinf : ¬ FiniteDimensional 𝕜 E) :
    (0 : 𝕜) ∈ spectrum 𝕜 T := by
  by_contra hnot
  have hunit : IsUnit T := by
    rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff] at hnot
    exact not_not.mp hnot
  obtain ⟨u, hu⟩ := hunit
  have hid_comp : IsCompactOperator (1 : E →L[𝕜] E) := by
    have heq : (1 : E →L[𝕜] E) = u.inv.comp T := by
      ext x; rw [← hu]; exact (congrFun (congrArg DFunLike.coe u.inv_mul) x).symm
    rw [heq]; exact hT.clm_comp u.inv
  have hcb : IsCompact (closedBall (0 : E) 1) :=
    (hid_comp.isCompact_closure_image_closedBall 1).of_isClosed_subset isClosed_closedBall (by
      simp)
  exact hinf (FiniteDimensional.of_isCompact_closedBall 𝕜 zero_lt_one hcb)

/-- **Countability of the Spectrum** of any compact operator on a Banach space over `[RCLike 𝕜]`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 6.8 (Spectrum of compact operators)" (relation := adapted)]
theorem countable_spectrum {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {T : E →L[𝕜] E} (hT : IsCompactOperator T) :
    (spectrum 𝕜 T).Countable := by
  have hsub : spectrum 𝕜 T ⊆ {(0 : 𝕜)} ∪ ⋃ k : ℕ,
      {μ : 𝕜 | (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ ‖μ‖ ∧
        ¬ Function.Injective (μ • (1 : E →L[𝕜] E) - T)} := by
    intro μ hμ
    by_cases h0 : μ = 0
    · exact Or.inl h0
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr h0)
      obtain ⟨x, hx, hTx⟩ := (mem_spectrum_iff_eigenvalue_of_ne_zero hT h0).mp hμ
      refine Or.inr (mem_iUnion.mpr ⟨k, by exact_mod_cast hk.le, fun hinj ↦ hx ?_⟩)
      exact hinj (by simp [hTx])
  refine ((countable_singleton (0 : 𝕜)).union (countable_iUnion fun k ↦
    (finite_non_injective_eigenvals hT (by positivity)).countable)).mono hsub

end Spectrum

end OptimizationDynamics.Foundations.Analysis.Normed.RieszSchauderFredholm
