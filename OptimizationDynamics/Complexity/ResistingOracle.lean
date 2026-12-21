/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Oracle.LinearSpan
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import OptimizationDynamics.Meta.Provenance

/-!
# Multi-Query Resisting Oracles and Adaptive Lower Bounds (`9.12`)

Formalizes the Nemirovski–Yudin resisting-oracle framework (`[nemirovski1983]`) for **arbitrary
deterministic adaptive `T`-query first-order algorithms** (with NO linear-span restriction) on real
Hilbert spaces `H`:

* `FirstOrderOracle H`: returns `(f(x), ∇f(x)) : ℝ × H`.
* `DeterministicFirstOrderMethod H T`: adaptive query rules depending on the full transcript of
  all prior queries and oracle responses, plus an unrestricted output rule.
* `runTranscript A O k`: exact recursive execution of the first `k` adaptive queries.
* `resisting_oracle_indistinguishable_lower_bound`: fundamental Nemirovski–Yudin resisting-oracle
  principle.
* `orthogonal_subspace_resisting_oracle`: existence of a unit vector orthogonal to any `m` vectors
  whenever `¬ FiniteDimensional ℝ H` or `m < Module.finrank ℝ H`.
* `smooth_convex_multi_query_lower_bound_resisting`: unrestricted adaptive `T`-query
  `Ω(L R² / (T + 1)²)` lower bound on `L`-smooth convex optimization on any real Hilbert space of
  dimension `≥ 3 T + 2` (or infinite-dimensional) via an adaptive rotated quadratic-chain
  resisting oracle.
* `resisting_oracle_zero_chain_reduction`: compatibility bridge with `IsLinearSpanTrajectory`
  (`OptimizationDynamics/Oracle/LinearSpan.lean`).
-/

@[expose] public section

open Set Finset
open scoped InnerProductSpace

namespace OptimizationDynamics.ResistingOracle

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A first-order oracle on `H` mapping a query point to `(value, gradient)`. -/
abbrev FirstOrderOracle (H : Type*) := H → ℝ × H

/-- An unrestricted deterministic adaptive `T`-query first-order optimization method: query `k`
may be any function of the full transcript of the first `k` query-response pairs, and the output
may be any function of the full `T`-query transcript. -/
structure DeterministicFirstOrderMethod (H : Type*) (T : ℕ) where
  /-- Adaptive query rule at stage `k` given the first `k` query-response pairs. -/
  query : ∀ k : ℕ, (Fin k → H × (ℝ × H)) → H
  /-- Unrestricted output rule given the full `T`-query transcript. -/
  output : (Fin T → H × (ℝ × H)) → H

/-- Execute the first `k` adaptive queries of method `A` against oracle `O`. -/
def runTranscript {T : ℕ} (A : DeterministicFirstOrderMethod H T) (O : FirstOrderOracle H) :
    ∀ k : ℕ, Fin k → H × (ℝ × H)
  | 0 => Fin.elim0
  | k + 1 => fun j ↦
      if h : j.val < k then runTranscript A O k ⟨j.val, h⟩
      else
        let prev := runTranscript A O k
        let x := A.query k prev
        (x, O x)

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- Two oracles agreeing on every queried point produce identical transcripts and outputs. -/
theorem runTranscript_congr {T : ℕ} (A : DeterministicFirstOrderMethod H T)
    (O₁ O₂ : FirstOrderOracle H) :
    ∀ k : ℕ,
      (∀ j : Fin k, O₁ (runTranscript A O₁ k j).1 = O₂ (runTranscript A O₁ k j).1) →
      runTranscript A O₁ k = runTranscript A O₂ k := by
  intro k
  induction k with
  | zero => intro _; funext j; exact j.elim0
  | succ k ih =>
    intro hagree
    have hprev : runTranscript A O₁ k = runTranscript A O₂ k :=
      ih fun j ↦ by
        have h := hagree ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        simpa only [runTranscript, dite_eq_left j.isLt] using h
    funext j
    dsimp only [runTranscript]
    by_cases hj : j.val < k
    · simp only [dite_eq_left hj, hprev]
    · simp only [dite_eq_right hj, hprev]
      have heq := hagree ⟨k, Nat.lt_succ_self k⟩
      simp only [runTranscript, dite_eq_right (lt_irrefl k)] at heq
      rw [hprev] at heq
      exact Prod.ext rfl heq

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- **Fundamental Nemirovski–Yudin resisting-oracle lower-bound principle (`9.12`,
`[nemirovski1983]`).** If for every deterministic adaptive `T`-query method `A` there exist a
resisting oracle `O_res` and an instance `O ∈ C` agreeing with `O_res` on all `T` queries made
against `O_res` and enforcing error `Δ ≤ err O (A.output (runTranscript A O_res T))`, then `O ∈ C`
enforces error `Δ ≤ err O (A.output (runTranscript A O T))` against the true oracle `O`.

This formalization differs from `[nemirovski1983]` by formalizing the full adaptive
query-response transcript induction in Lean without linear-span restrictions. -/
@[main_result, cite nemirovski1983 "Chapter 1, resisting oracle lower-bound principle"
  (relation := adapted)]
theorem resisting_oracle_indistinguishable_lower_bound {T : ℕ}
    (C : Set (FirstOrderOracle H)) (err : FirstOrderOracle H → H → ℝ) (Δ : ℝ)
    (hres : ∀ A : DeterministicFirstOrderMethod H T,
      ∃ (O_res : FirstOrderOracle H) (O : FirstOrderOracle H),
        O ∈ C ∧
        (∀ j : Fin T, O (runTranscript A O_res T j).1 = O_res (runTranscript A O_res T j).1) ∧
        Δ ≤ err O (A.output (runTranscript A O_res T))) :
    ∀ A : DeterministicFirstOrderMethod H T,
      ∃ O ∈ C, Δ ≤ err O (A.output (runTranscript A O T)) := by
  intro A
  obtain ⟨O_res, O, hOC, hagree, herr⟩ := hres A
  have htr : runTranscript A O_res T = runTranscript A O T :=
    runTranscript_congr A O_res O T fun j ↦ (hagree j).symm
  exact ⟨O, hOC, htr ▸ herr⟩

/-- **Orthogonal-subspace resisting vector lemma (`9.12`, `[nemirovski1983]`).** Given any finite
collection of vectors `v : Fin m → H` in a real inner product space `H` that is either
infinite-dimensional or satisfies `m < Module.finrank ℝ H`, there exists a unit vector `u : H`
(`‖u‖ = 1`) orthogonal to every `v j`.

This formalization differs from `[nemirovski1983]` by handling both infinite-dimensional and
finite-dimensional real inner product spaces uniformly via `Submodule.orthogonal`. -/
@[main_result, cite nemirovski1983 "Chapter 2, orthogonal subspace resisting step"
  (relation := adapted)]
theorem orthogonal_subspace_resisting_oracle {m : ℕ} (v : Fin m → H)
    (hdim : ¬ FiniteDimensional ℝ H ∨ m < Module.finrank ℝ H) :
    ∃ u : H, ‖u‖ = 1 ∧ ∀ j : Fin m, ⟪v j, u⟫_ℝ = 0 := by
  classical
  let S : Submodule ℝ H := Submodule.span ℝ (Set.range v)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  have hrank : Module.finrank ℝ S ≤ m := by
    have h1 := finrank_span_le_card (R := ℝ) (Set.range v)
    have h2 : (Set.range v).toFinset.card ≤ m := by
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    exact h1.trans (by simpa only [Set.toFinset_card] using h2)
  have hne_top : S ≠ ⊤ := by
    intro htop
    rcases hdim with hinf | hfin
    · apply hinf
      have heq : S ≃ₗ[ℝ] H := (LinearEquiv.ofEq S ⊤ htop).trans Submodule.topEquiv
      exact Module.Finite.equiv heq
    · have heq : S ≃ₗ[ℝ] H := (LinearEquiv.ofEq S ⊤ htop).trans Submodule.topEquiv
      have := heq.finrank_eq
      omega
  have hne_bot : Sᗮ ≠ ⊥ := by
    intro hbot
    have : CompleteSpace S := FiniteDimensional.complete ℝ S
    have hmem_top : ∀ x : H, x ∈ S := fun x ↦ by
      have hsub : x - S.starProjection x ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal x
      rw [hbot, Submodule.mem_bot, sub_eq_zero] at hsub
      rw [hsub]
      exact Submodule.coe_mem (S.orthogonalProjectionOnto x)
    exact hne_top (Submodule.eq_top_iff'.mpr hmem_top)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  refine ⟨‖w‖⁻¹ • w, ?_, fun j ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne']
  · rw [real_inner_smul_right]
    have hmem : v j ∈ S := Submodule.subset_span ⟨j, rfl⟩
    rw [Submodule.inner_right_of_mem_orthogonal hmem hw, mul_zero]

private theorem sq_sum_le_card_mul_sum_sq_aux (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Finset.mul_sum]
    ring
  linarith

/-- Coordinate along `e j` for `j < d`, and `0` for `j ≥ d`. -/
def chainCoord (e : ℕ → H) (d : ℕ) (x : H) (j : ℕ) : ℝ :=
  if j < d then ⟪x, e j⟫_ℝ else 0

/-- Previous coordinate along `e`, with left boundary `b` at `j = 0`. -/
def chainPrev (e : ℕ → H) (d : ℕ) (b : ℝ) (x : H) (j : ℕ) : ℝ :=
  if j = 0 then b else chainCoord e d x (j - 1)

/-- Orthogonal projection onto `span {e 0, ..., e (d - 1)}`. -/
noncomputable def chainProj (e : ℕ → H) (d : ℕ) (x : H) : H :=
  ∑ j ∈ range d, ⟪x, e j⟫_ℝ • e j

/-- Rotated tridiagonal quadratic chain on the first `d` orthonormal vectors `e 0, ..., e (d - 1)`
with left boundary `b` and orthogonal quadratic regularization `4 ‖P_e^⊥ x‖²`. -/
noncomputable def rotatedChainFun (e : ℕ → H) (d : ℕ) (L b : ℝ) (x : H) : ℝ :=
  (L / 8) * ((∑ j ∈ range (d + 1), (chainCoord e d x j - chainPrev e d b x j) ^ 2) +
    4 * ‖x - chainProj e d x‖ ^ 2)

/-- Exact gradient of `rotatedChainFun`. -/
noncomputable def rotatedChainGrad (e : ℕ → H) (d : ℕ) (L b : ℝ) (x : H) : H :=
  let c : ℕ → ℝ := fun j ↦
    2 * (chainCoord e d x j - chainPrev e d b x j) -
      2 * (chainCoord e d x (j + 1) - chainPrev e d b x (j + 1))
  (L / 8) • ((∑ j ∈ range d, c j • e j) + (8 : ℝ) • (x - chainProj e d x))

private theorem chain_properties (e : ℕ → H) (d : ℕ)
    (he1 : ∀ i < d, ‖e i‖ = 1) (he_orth : ∀ i < d, ∀ j < d, i ≠ j → ⟪e i, e j⟫_ℝ = 0)
    {L b : ℝ} (hL : 0 < L) :
    ConvexOn ℝ univ (rotatedChainFun e d L b) ∧
    (∀ z : H, HasFDerivAt (rotatedChainFun e d L b)
      (innerSL ℝ (rotatedChainGrad e d L b z)) z) ∧
    (∀ p q : H, ‖rotatedChainGrad e d L b p - rotatedChainGrad e d L b q‖ ≤ L * ‖p - q‖) ∧
    (let xstar : H := ∑ j ∈ range d, (b * (1 - (j + 1 : ℝ) / (d + 1 : ℝ))) • e j
     IsMinOn (rotatedChainFun e d L b) univ xstar ∧
     ‖xstar‖ ^ 2 ≤ (d : ℝ) * b ^ 2 ∧
     rotatedChainFun e d L b xstar = (L / 8) * (b ^ 2 / (d + 1 : ℝ))) := by
  have hnorm_span : ∀ (a : ℕ → ℝ),
      ‖∑ j ∈ range d, a j • e j‖ ^ 2 = ∑ j ∈ range d, a j ^ 2 := fun a ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        he1 i (mem_range.mp hi)]; ring
    · intro j hj hji
      rw [real_inner_smul_left, real_inner_smul_right,
        he_orth i (mem_range.mp hi) j (mem_range.mp hj) hji.symm, mul_zero, mul_zero]
    · intro hi'; exact (hi' hi).elim
  have hinner_proj : ∀ u v : H,
      ⟪u, chainProj e d v⟫_ℝ = ∑ j ∈ range d, ⟪u, e j⟫_ℝ * ⟪v, e j⟫_ℝ := fun u v ↦ by
    dsimp only [chainProj]; rw [inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_right]; ring
  have hpyth : ∀ v : H, ‖v‖ ^ 2 = (∑ j ∈ range d, ⟪v, e j⟫_ℝ ^ 2) + ‖v - chainProj e d v‖ ^ 2 :=
    fun v ↦ by
      rw [norm_sub_sq_real, hinner_proj, chainProj, hnorm_span]
      have hsq : ∑ j ∈ range d, ⟪v, e j⟫_ℝ * ⟪v, e j⟫_ℝ = ∑ j ∈ range d, ⟪v, e j⟫_ℝ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
  have hinner_e : ∀ (v : H) (i : ℕ), i < d → ⟪chainProj e d v, e i⟫_ℝ = ⟪v, e i⟫_ℝ :=
    fun v i hi ↦ by
      dsimp only [chainProj]; rw [sum_inner, Finset.sum_eq_single i]
      · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he1 i hi]; ring
      · intro j hj hji
        rw [real_inner_smul_left, he_orth j (mem_range.mp hj) i hi hji, mul_zero]
      · intro hi'; exact (hi' (mem_range.mpr hi)).elim
  have horth_perp : ∀ (v : H) (i : ℕ), i < d → ⟪v - chainProj e d v, e i⟫_ℝ = 0 :=
    fun v i hi ↦ by rw [inner_sub_left, hinner_e v i hi, sub_self]
  have hcoord_add : ∀ (p q : H) (a s : ℝ) (j : ℕ),
      chainCoord e d (a • p + s • q) j = a * chainCoord e d p j + s * chainCoord e d q j := by
    intro p q a s j; dsimp only [chainCoord]
    split_ifs with h
    · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    · ring
  have hproj_add : ∀ (p q : H) (a s : ℝ),
      chainProj e d (a • p + s • q) = a • chainProj e d p + s • chainProj e d q := by
    intro p q a s; dsimp only [chainProj]
    simp_rw [inner_add_left, real_inner_smul_left, add_smul, mul_smul, Finset.sum_add_distrib,
      ← Finset.smul_sum]
  -- Convexity
  have hconv : ConvexOn ℝ univ (rotatedChainFun e d L b) := by
    refine ⟨convex_univ, fun p _ q _ a s ha hs has ↦ ?_⟩
    have hdiff_aff : ∀ j : ℕ,
        chainCoord e d (a • p + s • q) j - chainPrev e d b (a • p + s • q) j =
          a * (chainCoord e d p j - chainPrev e d b p j) +
            s * (chainCoord e d q j - chainPrev e d b q j) := fun j ↦ by
      rw [hcoord_add]
      by_cases h0 : j = 0
      · simp only [chainPrev, h0, ite_true]
        linear_combination b * has
      · simp only [chainPrev, ite_eq_right h0, hcoord_add]; ring
    have hsq_le : ∀ x y : ℝ, (a * x + s * y) ^ 2 ≤ a * x ^ 2 + s * y ^ 2 := fun x y ↦ by
      have heq : a * x ^ 2 + s * y ^ 2 - (a * x + s * y) ^ 2 = a * s * (x - y) ^ 2 := by
        linear_combination -(a * x ^ 2 + s * y ^ 2) * has
      linarith [mul_nonneg (mul_nonneg ha hs) (sq_nonneg (x - y))]
    have hchain_le :
        ∑ j ∈ range (d + 1),
          (chainCoord e d (a • p + s • q) j - chainPrev e d b (a • p + s • q) j) ^ 2 ≤
        a * (∑ j ∈ range (d + 1), (chainCoord e d p j - chainPrev e d b p j) ^ 2) +
          s * (∑ j ∈ range (d + 1), (chainCoord e d q j - chainPrev e d b q j) ^ 2) := by
      simp_rw [hdiff_aff, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ hsq_le _ _
    have hperp_le : ‖(a • p + s • q) - chainProj e d (a • p + s • q)‖ ^ 2 ≤
        a * ‖p - chainProj e d p‖ ^ 2 + s * ‖q - chainProj e d q‖ ^ 2 := by
      rw [hproj_add]
      have hvec : a • p + s • q - (a • chainProj e d p + s • chainProj e d q) =
          a • (p - chainProj e d p) + s • (q - chainProj e d q) := by
        simp only [smul_sub]; abel
      rw [hvec]
      have hnt := norm_add_le (a • (p - chainProj e d p)) (s • (q - chainProj e d q))
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hs] at hnt
      exact (pow_le_pow_left₀ (norm_nonneg _) hnt 2).trans (hsq_le _ _)
    dsimp only [rotatedChainFun, smul_eq_mul]
    nlinarith [hL, hchain_le, hperp_le]
  -- Exact Fréchet derivative
  have hderiv : ∀ z : H,
      HasFDerivAt (rotatedChainFun e d L b) (innerSL ℝ (rotatedChainGrad e d L b z)) z := by
    intro z
    let dC : ℕ → StrongDual ℝ H := fun j ↦ if j < d then innerSL ℝ (e j) else 0
    let dP : ℕ → StrongDual ℝ H := fun j ↦ if j = 0 then 0 else dC (j - 1)
    have hd_coord : ∀ j : ℕ, HasFDerivAt (fun x ↦ chainCoord e d x j) (dC j) z := fun j ↦ by
      dsimp only [chainCoord, dC]
      split_ifs with h
      · have hfun : (fun x : H ↦ ⟪x, e j⟫_ℝ) = fun x : H ↦ ⟪e j, x⟫_ℝ :=
          funext fun x ↦ real_inner_comm _ _
        rw [hfun]; exact (innerSL ℝ (e j)).hasFDerivAt
      · exact hasFDerivAt_const 0 z
    have hd_prev : ∀ j : ℕ, HasFDerivAt (fun x ↦ chainPrev e d b x j) (dP j) z := fun j ↦ by
      dsimp only [chainPrev, dP]
      split_ifs with h0
      · exact hasFDerivAt_const b z
      · exact hd_coord (j - 1)
    have hd_chain : HasFDerivAt
        (fun x ↦ ∑ j ∈ range (d + 1), (chainCoord e d x j - chainPrev e d b x j) ^ 2)
        (∑ j ∈ range (d + 1),
          (2 * (chainCoord e d z j - chainPrev e d b z j)) • (dC j - dP j)) z := by
      have hterm : ∀ j ∈ range (d + 1),
          HasFDerivAt (fun x ↦ (chainCoord e d x j - chainPrev e d b x j) ^ 2)
            ((2 * (chainCoord e d z j - chainPrev e d b z j)) • (dC j - dP j)) z := fun j _ ↦ by
        have h := ((hd_coord j).sub (hd_prev j)).pow 2
        refine h.congr_fderiv ?_
        ext v
        simp only [Nat.reduceSub, pow_one, smul_apply, sub_apply, Pi.sub_apply, smul_eq_mul,
          nsmul_eq_mul, Nat.cast_ofNat]
      exact HasFDerivAt.fun_sum hterm
    have hd_proj : HasFDerivAt (fun x ↦ x - chainProj e d x)
        (ContinuousLinearMap.id ℝ H - ∑ j ∈ range d, (innerSL ℝ (e j)).smulRight (e j)) z := by
      refine (hasFDerivAt_id z).sub ?_
      refine HasFDerivAt.fun_sum fun j _ ↦ ?_
      have hfun : (fun x : H ↦ ⟪x, e j⟫_ℝ • e j) = fun x : H ↦ ⟪e j, x⟫_ℝ • e j :=
        funext fun x ↦ by rw [real_inner_comm]
      rw [hfun]
      exact ((innerSL ℝ (e j)).hasFDerivAt (x := z)).smul_const (e j)
    have hd_norm : HasFDerivAt (fun x ↦ 4 * ‖x - chainProj e d x‖ ^ 2)
        ((8 : ℝ) • innerSL ℝ (z - chainProj e d z)) z := by
      have hsq : HasFDerivAt (fun x : H ↦ ⟪x - chainProj e d x, x - chainProj e d x⟫_ℝ)
          ((2 : ℝ) • (innerSL ℝ (z - chainProj e d z)).comp
            (ContinuousLinearMap.id ℝ H -
              ∑ j ∈ range d, (innerSL ℝ (e j)).smulRight (e j))) z := by
        have h := hd_proj.inner ℝ hd_proj
        refine h.congr_fderiv ?_
        ext v
        simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul]
        rw [real_inner_comm (z - chainProj e d z)]
        ring
      have hfun : (fun x : H ↦ 4 * ‖x - chainProj e d x‖ ^ 2) =
          fun x ↦ 4 * ⟪x - chainProj e d x, x - chainProj e d x⟫_ℝ :=
        funext fun x ↦ by rw [real_inner_self_eq_norm_sq]
      rw [hfun]
      refine (hsq.const_mul 4).congr_fderiv ?_
      ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
        ContinuousLinearMap.id_apply, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, map_sub, map_sum, map_smul, smul_eq_mul]
      have hz0 : ∑ j ∈ range d, ⟪e j, v⟫_ℝ * (⟪z, e j⟫_ℝ - ⟪chainProj e d z, e j⟫_ℝ) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [← inner_sub_left, horth_perp z j (mem_range.mp hj), mul_zero]
      linarith
    have hd_tot := (hd_chain.add hd_norm).const_mul (L / 8)
    refine hd_tot.congr_fderiv ?_
    ext v
    have hsum_swap :
        (∑ j ∈ range (d + 1),
          2 * (chainCoord e d z j - chainPrev e d b z j) * (dC j v - dP j v)) =
        ∑ j ∈ range d,
          (2 * (chainCoord e d z j - chainPrev e d b z j) -
            2 * (chainCoord e d z (j + 1) - chainPrev e d b z (j + 1))) * ⟪e j, v⟫_ℝ := by
      have hsplit : ∑ j ∈ range (d + 1),
            2 * (chainCoord e d z j - chainPrev e d b z j) * (dC j v - dP j v) =
          (∑ j ∈ range (d + 1), 2 * (chainCoord e d z j - chainPrev e d b z j) * dC j v) -
          (∑ j ∈ range (d + 1), 2 * (chainCoord e d z j - chainPrev e d b z j) * dP j v) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsplit]
      have hA : ∑ j ∈ range (d + 1), 2 * (chainCoord e d z j - chainPrev e d b z j) * dC j v =
          ∑ j ∈ range d, 2 * (chainCoord e d z j - chainPrev e d b z j) * ⟪e j, v⟫_ℝ := by
        rw [Finset.sum_range_succ]
        have hd0 : dC d v = 0 := by simp [dC]
        rw [hd0, mul_zero, add_zero]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [dC, mem_range.mp hj]
      have hB : ∑ j ∈ range (d + 1), 2 * (chainCoord e d z j - chainPrev e d b z j) * dP j v =
          ∑ j ∈ range d,
            2 * (chainCoord e d z (j + 1) - chainPrev e d b z (j + 1)) * ⟪e j, v⟫_ℝ := by
        rw [Finset.sum_range_succ']
        have hp0 : dP 0 v = 0 := by simp [dP]
        rw [hp0, mul_zero, add_zero]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [dP, dC, mem_range.mp hj]
      rw [hA, hB, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [rotatedChainGrad, innerSL_apply_apply, real_inner_smul_left, inner_add_left,
      sum_inner, smul_apply, add_apply, _root_.sum_apply, sub_apply, smul_eq_mul]
    rw [hsum_swap]
  -- L-Lipschitz gradient
  have hlip : ∀ p q : H,
      ‖rotatedChainGrad e d L b p - rotatedChainGrad e d L b q‖ ≤ L * ‖p - q‖ := by
    intro p q
    set v := p - q
    let a0 : ℕ → ℝ := fun j ↦ chainCoord e d v j - if j = 0 then 0 else chainCoord e d v (j - 1)
    let c0 : ℕ → ℝ := fun j ↦ 2 * a0 j - 2 * a0 (j + 1)
    have hdiff_c : ∀ j : ℕ,
        (2 * (chainCoord e d p j - chainPrev e d b p j) -
          2 * (chainCoord e d p (j + 1) - chainPrev e d b p (j + 1))) -
        (2 * (chainCoord e d q j - chainPrev e d b q j) -
          2 * (chainCoord e d q (j + 1) - chainPrev e d b q (j + 1))) = c0 j := fun j ↦ by
      have h1 : ∀ m : ℕ, (chainCoord e d p m - chainPrev e d b p m) -
          (chainCoord e d q m - chainPrev e d b q m) = a0 m := fun m ↦ by
        dsimp only [a0]
        by_cases h0 : m = 0
        · simp only [chainPrev, h0, ite_true, sub_zero, chainCoord, v]
          split_ifs <;> simp [inner_sub_left]
        · simp only [chainPrev, ite_eq_right h0, chainCoord, v]
          split_ifs <;> simp [inner_sub_left] <;> ring
      have ha1 := h1 j; have ha2 := h1 (j + 1)
      dsimp only [c0]; linarith
    have hgrad_sub : rotatedChainGrad e d L b p - rotatedChainGrad e d L b q =
        (L / 8) • ((∑ j ∈ range d, c0 j • e j) + (8 : ℝ) • (v - chainProj e d v)) := by
      dsimp only [rotatedChainGrad]
      rw [← smul_sub]
      congr 1
      have hp_eq : (p - chainProj e d p) - (q - chainProj e d q) = v - chainProj e d v := by
        dsimp only [v, chainProj]
        simp_rw [inner_sub_left, sub_smul, Finset.sum_sub_distrib]; abel
      have hsum_eq : (∑ j ∈ range d, (2 * (chainCoord e d p j - chainPrev e d b p j) -
            2 * (chainCoord e d p (j + 1) - chainPrev e d b p (j + 1))) • e j) -
          (∑ j ∈ range d, (2 * (chainCoord e d q j - chainPrev e d b q j) -
            2 * (chainCoord e d q (j + 1) - chainPrev e d b q (j + 1))) • e j) =
          ∑ j ∈ range d, c0 j • e j := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← sub_smul, hdiff_c j]
      rw [← hsum_eq, ← hp_eq, add_sub_add_comm, ← smul_sub]
    have hc0_sq : ∑ j ∈ range d, c0 j ^ 2 ≤ 64 * ∑ j ∈ range d, ⟪v, e j⟫_ℝ ^ 2 := by
      let y : ℕ → ℝ := chainCoord e d v
      have hc0_pt : ∀ j ∈ range d,
          c0 j ^ 2 ≤ 8 * (4 * y j ^ 2 +
            2 * (if j = 0 then 0 else y (j - 1)) ^ 2 + 2 * y (j + 1) ^ 2) := fun j _ ↦ by
        set yp : ℝ := if j = 0 then 0 else y (j - 1)
        have hval : c0 j = 4 * y j - 2 * yp - 2 * y (j + 1) := by
          dsimp only [c0, a0, y, yp]
          simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]; ring
        rw [hval]
        nlinarith [sq_nonneg (y j + yp), sq_nonneg (y j + y (j + 1)), sq_nonneg (yp - y (j + 1))]
      have hsum_le := Finset.sum_le_sum hc0_pt
      have hS1 : ∑ j ∈ range d, y j ^ 2 = ∑ j ∈ range d, ⟪v, e j⟫_ℝ ^ 2 :=
        Finset.sum_congr rfl fun j hj ↦ by simp [y, chainCoord, mem_range.mp hj]
      have hS2 : ∑ j ∈ range d, (if j = 0 then (0 : ℝ) else y (j - 1)) ^ 2 ≤
          ∑ j ∈ range d, ⟪v, e j⟫_ℝ ^ 2 := by
        rw [← hS1]
        cases d with
        | zero => simp
        | succ m =>
          rw [Finset.sum_range_succ', Finset.sum_range_succ]
          simp only [ite_true, zero_pow two_ne_zero, add_zero, Nat.add_one_ne_zero, ite_false,
            Nat.add_sub_cancel]
          linarith [sq_nonneg (y m)]
      have hS3 : ∑ j ∈ range d, y (j + 1) ^ 2 ≤ ∑ j ∈ range d, ⟪v, e j⟫_ℝ ^ 2 := by
        rw [← hS1]
        cases d with
        | zero => simp
        | succ m =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ']
          have hym : y (m + 1) = 0 := by simp [y, chainCoord]
          rw [hym, zero_pow two_ne_zero, add_zero]
          linarith [sq_nonneg (y 0)]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
      linarith
    have horth_sum : ⟪∑ j ∈ range d, c0 j • e j, v - chainProj e d v⟫_ℝ = 0 := by
      rw [sum_inner]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [real_inner_smul_left, real_inner_comm (v - chainProj e d v) (e j),
          horth_perp v j (mem_range.mp hj), mul_zero]
    have hnorm_sq : ‖(∑ j ∈ range d, c0 j • e j) + (8 : ℝ) • (v - chainProj e d v)‖ ^ 2 ≤
        64 * ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, horth_sum, mul_zero, mul_zero, add_zero,
        hnorm_span, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 8), hpyth v]
      linarith [hc0_sq]
    rw [hgrad_sub, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ L / 8)]
    have hle8 : ‖(∑ j ∈ range d, c0 j • e j) + (8 : ℝ) • (v - chainProj e d v)‖ ≤ 8 * ‖v‖ :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by nlinarith [hnorm_sq])
    nlinarith
  -- Global minimizer xstar
  let ystar : ℕ → ℝ := fun j ↦ b * (1 - (j + 1 : ℝ) / (d + 1 : ℝ))
  let xstar : H := ∑ j ∈ range d, ystar j • e j
  have hinner_xs : ∀ j : ℕ, j < d → ⟪xstar, e j⟫_ℝ = ystar j := fun j hj ↦ by
    dsimp only [xstar]; rw [sum_inner, Finset.sum_eq_single j]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he1 j hj]; ring
    · intro i hi hij
      rw [real_inner_smul_left, he_orth i (mem_range.mp hi) j hj hij, mul_zero]
    · intro hj'; exact (hj' (mem_range.mpr hj)).elim
  have hd_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  have hdiff_xs : ∀ j ∈ range (d + 1),
      chainCoord e d xstar j - chainPrev e d b xstar j = -(b / (d + 1 : ℝ)) := by
    intro j hj
    have hjlt : j < d + 1 := mem_range.mp hj
    have hval_c : chainCoord e d xstar j = ystar j := by
      dsimp only [chainCoord]
      by_cases hjd : j < d
      · rw [ite_eq_left hjd, hinner_xs j hjd]
      · have hjeq : j = d := by omega
        subst hjeq
        simp only [lt_irrefl, ite_false, ystar]
        field_simp [hd_pos.ne']; ring
    have hval_p : chainPrev e d b xstar j = if j = 0 then b else ystar (j - 1) := by
      dsimp only [chainPrev]
      split_ifs with h0
      · rfl
      · have hjm : j - 1 < d := by omega
        dsimp only [chainCoord]
        rw [ite_eq_left hjm, hinner_xs (j - 1) hjm]
    rw [hval_c, hval_p]
    split_ifs with h0
    · subst h0; dsimp only [ystar]; field_simp [hd_pos.ne']; ring
    · dsimp only [ystar]
      have hj1 : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
        have hnat : j - 1 + 1 = j := by omega
        exact_mod_cast hnat
      rw [hj1]; field_simp [hd_pos.ne']; ring
  have hproj_xs : chainProj e d xstar = xstar := by
    dsimp only [chainProj, xstar]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hinner_xs j (mem_range.mp hj)]
  have hf_xs : rotatedChainFun e d L b xstar = (L / 8) * (b ^ 2 / (d + 1 : ℝ)) := by
    dsimp only [rotatedChainFun]
    rw [hproj_xs, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    have hsum_xs : ∑ j ∈ range (d + 1), (chainCoord e d xstar j - chainPrev e d b xstar j) ^ 2 =
        b ^ 2 / (d + 1 : ℝ) := by
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hdiff_xs j hj]]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, neg_sq]
      push_cast; field_simp [hd_pos.ne']
    rw [hsum_xs]
  have hmin : IsMinOn (rotatedChainFun e d L b) univ xstar := fun x _ ↦ by
    change rotatedChainFun e d L b xstar ≤ rotatedChainFun e d L b x
    rw [hf_xs]; dsimp only [rotatedChainFun]
    have htele : ∑ j ∈ range (d + 1), (chainCoord e d x j - chainPrev e d b x j) = -b := by
      have : ∀ m : ℕ, ∑ j ∈ range (m + 1), (chainCoord e d x j - chainPrev e d b x j) =
          chainCoord e d x m - b := fun m ↦ by
        induction m with
        | zero => simp [chainPrev]
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          simp only [chainPrev, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]; ring
      rw [this d]; simp [chainCoord]
    have hcs := sq_sum_le_card_mul_sum_sq_aux (range (d + 1))
      (fun j ↦ chainCoord e d x j - chainPrev e d b x j)
    rw [htele, neg_sq, Finset.card_range, Nat.cast_add, Nat.cast_one] at hcs
    have hdiv := (div_le_iff₀' hd_pos).mpr hcs
    nlinarith [hL, sq_nonneg ‖x - chainProj e d x‖]
  have hnorm_xs : ‖xstar‖ ^ 2 ≤ (d : ℝ) * b ^ 2 := by
    rw [show xstar = ∑ j ∈ range d, ystar j • e j from rfl, hnorm_span]
    calc ∑ j ∈ range d, ystar j ^ 2
        ≤ ∑ _j ∈ range d, b ^ 2 := Finset.sum_le_sum fun j hj ↦ by
          dsimp only [ystar]
          have h0 : 0 ≤ 1 - (j + 1 : ℝ) / (d + 1 : ℝ) := by
            rw [sub_nonneg, div_le_one hd_pos]
            have : j + 1 ≤ d + 1 := Nat.succ_le_succ (Nat.le_of_lt (mem_range.mp hj))
            exact_mod_cast this
          have hle1 : 1 - (j + 1 : ℝ) / (d + 1 : ℝ) ≤ 1 := by
            linarith [show (0 : ℝ) ≤ (j + 1 : ℝ) / (d + 1 : ℝ) by positivity]
          have hsq1 : (1 - (j + 1 : ℝ) / (d + 1 : ℝ)) ^ 2 ≤ 1 := by nlinarith
          rw [mul_pow]; nlinarith [sq_nonneg b]
      _ = (d : ℝ) * b ^ 2 := by simp
  exact ⟨hconv, hderiv, hlip, hmin, hnorm_xs, hf_xs⟩

/-- Appending one vector `e k` preserves `(rotatedChainFun, rotatedChainGrad)` whenever
`⟪x, e k⟫ = 0` and `⟪x, e (k - 1)⟫ = 0` (`k ≥ 1`). -/
private theorem rotatedChain_agree_succ (e : ℕ → H) {k : ℕ} (hk : 0 < k) (L b : ℝ) (x : H)
    (hxk : ⟪x, e k⟫_ℝ = 0) (hxprev : ⟪x, e (k - 1)⟫_ℝ = 0) :
    (rotatedChainFun e (k + 1) L b x, rotatedChainGrad e (k + 1) L b x) =
      (rotatedChainFun e k L b x, rotatedChainGrad e k L b x) := by
  have hproj : chainProj e (k + 1) x = chainProj e k x := by
    dsimp only [chainProj]; rw [Finset.sum_range_succ, hxk, zero_smul, add_zero]
  have hcc : ∀ j : ℕ, chainCoord e (k + 1) x j = chainCoord e k x j := fun j ↦ by
    dsimp only [chainCoord]
    by_cases h1 : j < k
    · rw [ite_eq_left (Nat.lt_succ_of_lt h1), ite_eq_left h1]
    · rw [ite_eq_right h1]
      by_cases h2 : j < k + 1
      · have heq : j = k := by omega
        rw [ite_eq_left h2, heq, hxk]
      · rw [ite_eq_right h2]
  have hcp : ∀ j : ℕ, chainPrev e (k + 1) b x j = chainPrev e k b x j := fun j ↦ by
    dsimp only [chainPrev]
    split_ifs with h0
    · rfl
    · exact hcc (j - 1)
  have hz0 : chainCoord e k x k - chainPrev e k b x k = 0 := by
    simp only [chainCoord, lt_irrefl, ite_false, chainPrev, ite_eq_right hk.ne',
      show k - 1 < k by omega, ite_true, hxprev, sub_self]
  have hz1 : chainCoord e k x (k + 1) - chainPrev e k b x (k + 1) = 0 := by
    simp only [chainCoord, Nat.not_lt_of_ge (Nat.le_succ k), ite_false, chainPrev,
      Nat.add_one_ne_zero, Nat.add_sub_cancel, lt_irrefl, sub_self]
  refine Prod.ext ?_ ?_
  · dsimp only [rotatedChainFun]
    rw [hproj, Finset.sum_range_succ]
    simp_rw [hcc, hcp, hz1, zero_pow two_ne_zero, add_zero]
  · dsimp only [rotatedChainGrad]
    rw [hproj, Finset.sum_range_succ]
    simp_rw [hcc, hcp]
    simp only [hz0, hz1, mul_zero, sub_self, zero_smul, add_zero]

/-- **Multi-query adaptive resisting-oracle lower bound for smooth convex optimization (`9.12`,
`[nemirovski1983]`).** On any real Hilbert space `H` that is infinite-dimensional or satisfies
`3 * T + 2 ≤ Module.finrank ℝ H`, for any `L > 0`, `R > 0`, and ANY deterministic adaptive
`T`-query first-order method `A` (with NO linear-span restriction), there exists a globally
defined `L`-smooth convex function `f` with gradient `g`, global minimizer `x*` satisfying
`‖x*‖ ≤ R`, and worst-case optimality gap
`L * R² / (32 * (T + 1)²) ≤ f (A.output (runTranscript A (fun x ↦ (f x, g x)) T)) - f x*`.

This formalization differs from `[nemirovski1983]` by proving the unrestricted adaptive
`Ω(L R² / (T + 1)²)` lower bound directly via the rotated quadratic-chain resisting oracle. -/
@[main_result, cite nemirovski1983 "Chapter 3, optimal smooth convex oracle lower bound"
  (relation := adapted)]
theorem smooth_convex_multi_query_lower_bound_resisting {T : ℕ} {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R)
    (hdim : ¬ FiniteDimensional ℝ H ∨ 3 * T + 2 ≤ Module.finrank ℝ H)
    (A : DeterministicFirstOrderMethod H T) :
    ∃ (f : H → ℝ) (g : H → H) (xstar : H),
      ConvexOn ℝ univ f ∧
      (∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z) ∧
      (∀ p q : H, ‖g p - g q‖ ≤ L * ‖p - q‖) ∧
      IsMinOn f univ xstar ∧
      ‖xstar‖ ≤ R ∧
      L * R ^ 2 / (32 * (T + 1 : ℝ) ^ 2) ≤
        f (A.output (runTranscript A (fun x ↦ (f x, g x)) T)) - f xstar := by
  let d : ℕ := 2 * T + 1
  let b : ℝ := R / Real.sqrt (2 * T + 2 : ℝ)
  have hb_sq : b ^ 2 = R ^ 2 / (2 * T + 2 : ℝ) := by
    dsimp only [b]; rw [div_pow, Real.sq_sqrt (by positivity)]
  -- Helper: finish from orthonormal e : ℕ → H on 0..d-1 with xout orthogonal to e T.
  have hfinish : ∀ (e : ℕ → H),
      (∀ i < d, ‖e i‖ = 1) →
      (∀ i < d, ∀ j < d, i ≠ j → ⟪e i, e j⟫_ℝ = 0) →
      ⟪A.output (runTranscript A
        (fun x ↦ (rotatedChainFun e d L b x, rotatedChainGrad e d L b x)) T), e T⟫_ℝ = 0 →
      ∃ (f : H → ℝ) (g : H → H) (xstar : H),
        ConvexOn ℝ univ f ∧
        (∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z) ∧
        (∀ p q : H, ‖g p - g q‖ ≤ L * ‖p - q‖) ∧
        IsMinOn f univ xstar ∧
        ‖xstar‖ ≤ R ∧
        L * R ^ 2 / (32 * (T + 1 : ℝ) ^ 2) ≤
          f (A.output (runTranscript A (fun x ↦ (f x, g x)) T)) - f xstar := by
    intro e he1 he_orth hxout_T
    obtain ⟨hconv, hderiv, hlip, hmin, hnorm_xs, hf_xs⟩ := chain_properties e d he1 he_orth hL
    set xstar : H := ∑ j ∈ range d, (b * (1 - (j + 1 : ℝ) / (d + 1 : ℝ))) • e j
    set xout : H := A.output (runTranscript A
      (fun x ↦ (rotatedChainFun e d L b x, rotatedChainGrad e d L b x)) T)
    have hxs_norm : ‖xstar‖ ≤ R := by
      apply (sq_le_sq₀ (norm_nonneg _) hR.le).mp
      refine hnorm_xs.trans ?_
      rw [hb_sq]
      have hd_le : (d : ℝ) ≤ (2 * T + 2 : ℝ) := by dsimp only [d]; push_cast; linarith
      calc (d : ℝ) * (R ^ 2 / (2 * T + 2 : ℝ))
          ≤ (2 * T + 2 : ℝ) * (R ^ 2 / (2 * T + 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hd_le (by positivity)
        _ = R ^ 2 := by field_simp [(by positivity : (2 * T + 2 : ℝ) ≠ 0)]
    have hgap : L * R ^ 2 / (32 * (T + 1 : ℝ) ^ 2) ≤
        rotatedChainFun e d L b xout - rotatedChainFun e d L b xstar := by
      rw [hf_xs]; dsimp only [rotatedChainFun]
      have hsub_sum : ∑ j ∈ range (T + 1), (chainCoord e d xout j - chainPrev e d b xout j) ^ 2 ≤
          ∑ j ∈ range (d + 1), (chainCoord e d xout j - chainPrev e d b xout j) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by dsimp only [d]; omega)) (fun _ _ _ ↦ sq_nonneg _)
      have htele : ∑ j ∈ range (T + 1), (chainCoord e d xout j - chainPrev e d b xout j) = -b := by
        have : ∀ m : ℕ, ∑ j ∈ range (m + 1), (chainCoord e d xout j - chainPrev e d b xout j) =
            chainCoord e d xout m - b := fun m ↦ by
          induction m with
          | zero => simp [chainPrev]
          | succ m ih =>
            rw [Finset.sum_range_succ, ih]
            simp only [chainPrev, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]; ring
        rw [this T]
        simp only [chainCoord, show T < d by dsimp only [d]; omega, ite_true, hxout_T, zero_sub]
      have hcs := sq_sum_le_card_mul_sum_sq_aux (range (T + 1))
        (fun j ↦ chainCoord e d xout j - chainPrev e d b xout j)
      rw [htele, neg_sq, Finset.card_range, Nat.cast_add, Nat.cast_one] at hcs
      have hlb := ((div_le_iff₀' (by positivity : (0 : ℝ) < T + 1)).mpr hcs).trans hsub_sum
      have hdiff_b : b ^ 2 / (T + 1 : ℝ) - b ^ 2 / (d + 1 : ℝ) = b ^ 2 / (2 * (T + 1 : ℝ)) := by
        have hd_eq : (d + 1 : ℝ) = 2 * (T + 1 : ℝ) := by dsimp only [d]; push_cast; ring
        rw [hd_eq]; field_simp [(by positivity : (T + 1 : ℝ) ≠ 0)]; ring
      have hval : (L / 8) * (b ^ 2 / (2 * (T + 1 : ℝ))) = L * R ^ 2 / (32 * (T + 1 : ℝ) ^ 2) := by
        rw [hb_sq]; field_simp [(by positivity : (T + 1 : ℝ) ≠ 0)]; ring
      nlinarith [hL, hlb, hdiff_b, hval, sq_nonneg ‖xout - chainProj e d xout‖]
    exact ⟨rotatedChainFun e d L b, rotatedChainGrad e d L b, xstar, hconv, hderiv, hlip, hmin,
      hxs_norm, hgap⟩
  -- Helper: agreement on transcript when extending e by m vectors orthogonal to all queries.
  have hagree_ext : ∀ (k m : ℕ) (hk : 0 < k) (e : ℕ → H),
      (∀ j : Fin k, ∀ s < m,
        ⟪(runTranscript A
          (fun x ↦ (rotatedChainFun e k L b x, rotatedChainGrad e k L b x)) k j).1,
          e (k + s)⟫_ℝ = 0) →
      (∀ j : Fin k,
        ⟪(runTranscript A
          (fun x ↦ (rotatedChainFun e k L b x, rotatedChainGrad e k L b x)) k j).1,
          e (k - 1)⟫_ℝ = 0) →
      runTranscript A
        (fun x ↦ (rotatedChainFun e (k + m) L b x, rotatedChainGrad e (k + m) L b x)) k =
      runTranscript A
        (fun x ↦ (rotatedChainFun e k L b x, rotatedChainGrad e k L b x)) k := by
    intro k m hk e horth hlast
    induction m with
    | zero => rfl
    | succ m ih =>
      have hprev := ih fun j s hs ↦ horth j s (Nat.lt_succ_of_lt hs)
      have hstep : runTranscript A
            (fun x ↦ (rotatedChainFun e (k + (m + 1)) L b x,
              rotatedChainGrad e (k + (m + 1)) L b x)) k =
          runTranscript A
            (fun x ↦ (rotatedChainFun e (k + m) L b x,
              rotatedChainGrad e (k + m) L b x)) k := by
        refine (runTranscript_congr A _ _ k fun j ↦ ?_).symm
        rw [hprev]
        have hjm : ⟪(runTranscript A
            (fun x ↦ (rotatedChainFun e k L b x, rotatedChainGrad e k L b x)) k j).1,
            e (k + m)⟫_ℝ = 0 := horth j m (Nat.lt_succ_self m)
        have hjprev : ⟪(runTranscript A
            (fun x ↦ (rotatedChainFun e k L b x, rotatedChainGrad e k L b x)) k j).1,
            e (k + m - 1)⟫_ℝ = 0 := by
          cases m with
          | zero => simpa using hlast j
          | succ m' =>
            have := horth j m' (by omega)
            have heq : k + (m' + 1) - 1 = k + m' := by omega
            rwa [heq]
        have hsucc := (rotatedChain_agree_succ e (by omega : 0 < k + m) L b _ hjm hjprev).symm
        have hidx : k + m + 1 = k + (m + 1) := by omega
        rwa [hidx] at hsucc
      exact hstep.trans hprev
  -- Build e : ℕ → H inductively for 1 ≤ k ≤ T.
  by_cases hT0 : T = 0
  · subst hT0
    obtain ⟨u, hu1, hu_orth⟩ := orthogonal_subspace_resisting_oracle
      (fun _ : Fin 1 ↦ A.output Fin.elim0) (hdim.imp id fun h ↦ by omega)
    exact hfinish (fun _ ↦ u) (fun _ _ ↦ hu1)
      (fun i hi j hj hij ↦ (hij (by omega)).elim)
      (by simpa [runTranscript] using hu_orth 0)
  · have hTpos : 0 < T := Nat.pos_of_ne_zero hT0
    have hbuild : ∀ k : ℕ, 0 < k → k ≤ T →
        ∃ e : ℕ → H,
          (∀ i < k, ‖e i‖ = 1) ∧
          (∀ i < k, ∀ j < k, i ≠ j → ⟪e i, e j⟫_ℝ = 0) ∧
          (∀ (i : ℕ) (hi : i < k) (j : Fin k), j.val ≤ i →
            ⟪(runTranscript A
              (fun x ↦ (rotatedChainFun e k L b x, rotatedChainGrad e k L b x)) k j).1,
              e i⟫_ℝ = 0) := by
      intro k hk hle
      induction k with
      | zero => exact (Nat.lt_irrefl 0 hk).elim
      | succ k ih =>
        cases k with
        | zero =>
          obtain ⟨u, hu1, hu_orth⟩ := orthogonal_subspace_resisting_oracle
            (fun _ : Fin 1 ↦ A.query 0 Fin.elim0) (hdim.imp id fun h ↦ by omega)
          refine ⟨fun _ ↦ u, fun _ _ ↦ hu1,
            fun i hi j hj hij ↦ (hij (by omega)).elim, ?_⟩
          intro i hi j _
          have hj0 : j = 0 := Fin.ext (by omega)
          subst hj0
          simpa [runTranscript] using hu_orth 0
        | succ m =>
          obtain ⟨e, he1, he_orth, htr_orth⟩ := ih (Nat.succ_pos m) (Nat.le_of_succ_le hle)
          let O := fun x ↦ (rotatedChainFun e (m + 1) L b x, rotatedChainGrad e (m + 1) L b x)
          let tr := runTranscript A O (m + 1)
          let xnext := A.query (m + 1) tr
          let v : Fin (2 * m + 3) → H := fun r ↦
            if h1 : r.val < m + 1 then (tr ⟨r.val, h1⟩).1
            else if r.val = m + 1 then xnext
            else e (r.val - (m + 2))
          have hdim_k : ¬ FiniteDimensional ℝ H ∨ 2 * m + 3 < Module.finrank ℝ H :=
            hdim.imp id fun h ↦ by omega
          obtain ⟨u, hu1, hu_orth⟩ := orthogonal_subspace_resisting_oracle v hdim_k
          let e' : ℕ → H := fun i ↦ if i = m + 1 then u else e i
          have he'_lt : ∀ i < m + 1, e' i = e i := fun i hi ↦ by
            simp [e', show i ≠ m + 1 by omega]
          have hO_eq : ∀ x, (rotatedChainFun e' (m + 1) L b x, rotatedChainGrad e' (m + 1) L b x) =
              O x := fun x ↦ by
            have hcc : ∀ j, chainCoord e' (m + 1) x j = chainCoord e (m + 1) x j := fun j ↦ by
              dsimp only [chainCoord]
              split_ifs with h
              · rw [he'_lt j h]
              · rfl
            have hcp : ∀ j, chainPrev e' (m + 1) b x j = chainPrev e (m + 1) b x j := fun j ↦ by
              dsimp only [chainPrev]
              split_ifs with h0
              · rfl
              · exact hcc (j - 1)
            have hpr : chainProj e' (m + 1) x = chainProj e (m + 1) x :=
              Finset.sum_congr rfl fun j hj ↦ by rw [he'_lt j (mem_range.mp hj)]
            refine Prod.ext ?_ ?_
            · dsimp only [rotatedChainFun, O]; simp_rw [hcc, hcp, hpr]
            · dsimp only [rotatedChainGrad, O]; simp_rw [hcc, hcp, hpr]
              congr 2; exact Finset.sum_congr rfl fun j hj ↦ by rw [he'_lt j (mem_range.mp hj)]
          have htr_eq : runTranscript A
              (fun x ↦ (rotatedChainFun e' (m + 1) L b x, rotatedChainGrad e' (m + 1) L b x))
              (m + 1) = tr := by
            have hfun : (fun x ↦ (rotatedChainFun e' (m + 1) L b x,
                rotatedChainGrad e' (m + 1) L b x)) = O := funext hO_eq
            rw [hfun]
          have hu_tr : ∀ j : Fin (m + 1), ⟪(tr j).1, u⟫_ℝ = 0 := fun j ↦ by
            have := hu_orth ⟨j.val, by omega⟩
            simpa only [v, dite_eq_left j.isLt] using this
          have hu_xn : ⟪xnext, u⟫_ℝ = 0 := by
            have := hu_orth ⟨m + 1, by omega⟩
            simpa only [v, Nat.lt_irrefl, dite_false, ite_true] using this
          have hu_e : ∀ i < m + 1, ⟪e i, u⟫_ℝ = 0 := fun i hi ↦ by
            have := hu_orth ⟨m + 2 + i, by omega⟩
            have h1 : ¬ m + 2 + i < m + 1 := by omega
            have h2 : m + 2 + i ≠ m + 1 := by omega
            simpa only [v, dite_eq_right h1, ite_eq_right h2, Nat.add_sub_cancel_left] using this
          have htr_agree : runTranscript A
              (fun x ↦ (rotatedChainFun e' (m + 2) L b x, rotatedChainGrad e' (m + 2) L b x))
              (m + 1) = tr := by
            have h := hagree_ext (m + 1) 1 (Nat.succ_pos m) e'
              (fun j s hs ↦ by
                have hs0 : s = 0 := by omega
                subst hs0; rw [htr_eq]
                simpa [e'] using hu_tr j)
              (fun j ↦ by
                rw [htr_eq, Nat.add_sub_cancel, he'_lt m (Nat.lt_succ_self m)]
                exact htr_orth m (Nat.lt_succ_self m) j (Nat.le_of_lt_succ j.isLt))
            simpa only [htr_eq] using h
          refine ⟨e', ?_, ?_, ?_⟩
          · intro i hi
            by_cases heq : i = m + 1
            · subst heq; simpa [e'] using hu1
            · rw [he'_lt i (by omega)]; exact he1 i (by omega)
          · intro i hi j hj hij
            by_cases hi1 : i = m + 1 <;> by_cases hj1 : j = m + 1
            · exact (hij (hi1.trans hj1.symm)).elim
            · subst hi1; rw [he'_lt j (by omega), real_inner_comm]
              simpa [e'] using hu_e j (by omega)
            · subst hj1; rw [he'_lt i (by omega)]
              simpa [e'] using hu_e i (by omega)
            · rw [he'_lt i (by omega), he'_lt j (by omega)]
              exact he_orth i (by omega) j (by omega) hij
          · intro i hi j hji
            have hx_val :
                (runTranscript A
                  (fun x ↦ (rotatedChainFun e' (m + 2) L b x, rotatedChainGrad e' (m + 2) L b x))
                  (m + 2) j).1 =
                if h : j.val < m + 1 then (tr ⟨j.val, h⟩).1 else xnext := by
              change (if h : j.val < m + 1 then
                runTranscript A
                  (fun x ↦ (rotatedChainFun e' (m + 2) L b x, rotatedChainGrad e' (m + 2) L b x))
                  (m + 1) ⟨j.val, h⟩
                else
                  let q := A.query (m + 1) (runTranscript A
                    (fun x ↦ (rotatedChainFun e' (m + 2) L b x, rotatedChainGrad e' (m + 2) L b x))
                    (m + 1))
                  (q, _)).1 = _
              rw [htr_agree]
              split_ifs <;> rfl
            rw [hx_val]
            by_cases hi1 : i = m + 1
            · subst hi1; simp only [e', ite_true]
              split_ifs with hjlt
              · exact hu_tr ⟨j.val, hjlt⟩
              · exact hu_xn
            · rw [he'_lt i (by omega)]
              have hjlt : j.val < m + 1 := by omega
              rw [dite_eq_left hjlt]
              exact htr_orth i (by omega) ⟨j.val, hjlt⟩ hji
    obtain ⟨eT, heT1, heT_orth, htrT_orth⟩ := hbuild T hTpos le_rfl
    let trT := runTranscript A
      (fun x ↦ (rotatedChainFun eT T L b x, rotatedChainGrad eT T L b x)) T
    let xout := A.output trT
    -- Extend eT by T + 1 more orthonormal vectors orthogonal to trT, xout, and eT.
    have hext : ∀ s : ℕ, s ≤ T + 1 →
        ∃ e : ℕ → H,
          (∀ i < T + s, ‖e i‖ = 1) ∧
          (∀ i < T + s, ∀ j < T + s, i ≠ j → ⟪e i, e j⟫_ℝ = 0) ∧
          (∀ i < T, e i = eT i) ∧
          (∀ (j : Fin T) (r : ℕ), T ≤ r → r < T + s → ⟪(trT j).1, e r⟫_ℝ = 0) ∧
          (∀ r : ℕ, T ≤ r → r < T + s → ⟪xout, e r⟫_ℝ = 0) := by
      intro s hs
      induction s with
      | zero =>
        exact ⟨eT, heT1, heT_orth, fun _ _ ↦ rfl, fun _ _ _ _ ↦ by omega, fun _ _ _ ↦ by omega⟩
      | succ s ih =>
        obtain ⟨e, he1, he_orth, hagree_T, htr_r, hxo_r⟩ := ih (Nat.le_of_succ_le hs)
        let v : Fin (2 * T + s + 1) → H := fun r ↦
          if h1 : r.val < T then (trT ⟨r.val, h1⟩).1
          else if r.val = T then xout
          else e (r.val - (T + 1))
        have hdim_s : ¬ FiniteDimensional ℝ H ∨ 2 * T + s + 1 < Module.finrank ℝ H :=
          hdim.imp id fun h ↦ by omega
        obtain ⟨u, hu1, hu_orth⟩ := orthogonal_subspace_resisting_oracle v hdim_s
        let e' : ℕ → H := fun i ↦ if i = T + s then u else e i
        have he'_lt : ∀ i < T + s, e' i = e i := fun i hi ↦ by
          simp [e', show i ≠ T + s by omega]
        refine ⟨e', ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi
          by_cases heq : i = T + s
          · subst heq; simpa [e'] using hu1
          · rw [he'_lt i (by omega)]; exact he1 i (by omega)
        · intro i hi j hj hij
          by_cases hi1 : i = T + s <;> by_cases hj1 : j = T + s
          · exact (hij (hi1.trans hj1.symm)).elim
          · subst hi1; rw [he'_lt j (by omega), real_inner_comm]
            have := hu_orth ⟨T + 1 + j, by omega⟩
            have h1 : ¬ T + 1 + j < T := by omega
            have h2 : T + 1 + j ≠ T := by omega
            simpa only [e', ite_true, v, dite_eq_right h1, ite_eq_right h2,
              Nat.add_sub_cancel_left] using this
          · subst hj1; rw [he'_lt i (by omega)]
            have := hu_orth ⟨T + 1 + i, by omega⟩
            have h1 : ¬ T + 1 + i < T := by omega
            have h2 : T + 1 + i ≠ T := by omega
            simpa only [e', ite_true, v, dite_eq_right h1, ite_eq_right h2,
              Nat.add_sub_cancel_left] using this
          · rw [he'_lt i (by omega), he'_lt j (by omega)]
            exact he_orth i (by omega) j (by omega) hij
        · intro i hi; rw [he'_lt i (by omega), hagree_T i hi]
        · intro j r hr1 hr2
          by_cases heq : r = T + s
          · subst heq
            have := hu_orth ⟨j.val, by omega⟩
            simpa only [e', ite_true, v, dite_eq_left j.isLt] using this
          · rw [he'_lt r (by omega)]; exact htr_r j r hr1 (by omega)
        · intro r hr1 hr2
          by_cases heq : r = T + s
          · subst heq
            have := hu_orth ⟨T, by omega⟩
            simpa only [e', ite_true, v, Nat.lt_irrefl, dite_false, ite_true] using this
          · rw [he'_lt r (by omega)]; exact hxo_r r hr1 (by omega)
    obtain ⟨eFull, heF1, heF_orth, hagree_T, htr_r, hxo_r⟩ := hext (T + 1) le_rfl
    have hO_eq_T : ∀ x,
        (rotatedChainFun eFull T L b x, rotatedChainGrad eFull T L b x) =
        (rotatedChainFun eT T L b x, rotatedChainGrad eT T L b x) := fun x ↦ by
      have hcc : ∀ j, chainCoord eFull T x j = chainCoord eT T x j := fun j ↦ by
        dsimp only [chainCoord]
        split_ifs with h
        · rw [hagree_T j h]
        · rfl
      have hcp : ∀ j, chainPrev eFull T b x j = chainPrev eT T b x j := fun j ↦ by
        dsimp only [chainPrev]
        split_ifs with h0
        · rfl
        · exact hcc (j - 1)
      have hpr : chainProj eFull T x = chainProj eT T x :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hagree_T j (mem_range.mp hj)]
      refine Prod.ext ?_ ?_
      · dsimp only [rotatedChainFun]; simp_rw [hcc, hcp, hpr]
      · dsimp only [rotatedChainGrad]; simp_rw [hcc, hcp, hpr]
        congr 2; exact Finset.sum_congr rfl fun j hj ↦ by rw [hagree_T j (mem_range.mp hj)]
    have htr_full : runTranscript A
        (fun x ↦ (rotatedChainFun eFull d L b x, rotatedChainGrad eFull d L b x)) T = trT := by
      have hfun : (fun x ↦ (rotatedChainFun eFull T L b x, rotatedChainGrad eFull T L b x)) =
          (fun x ↦ (rotatedChainFun eT T L b x, rotatedChainGrad eT T L b x)) := funext hO_eq_T
      have h := hagree_ext T (T + 1) hTpos eFull
        (fun j s hs ↦ by rw [hfun]; exact htr_r j (T + s) (by omega) (by omega))
        (fun j ↦ by
          rw [hfun, hagree_T (T - 1) (by omega)]
          exact htrT_orth (T - 1) (by omega) j (by omega))
      have hd_eq : T + (T + 1) = d := by dsimp only [d]; omega
      rw [hd_eq] at h
      rwa [hfun] at h
    have hd_eq : T + (T + 1) = d := by dsimp only [d]; omega
    exact hfinish eFull (by rwa [← hd_eq]) (by rwa [← hd_eq])
      (by rw [htr_full]; exact hxo_r T le_rfl (by omega))

/-- **Compatibility bridge to linear-span trajectories (`9.12`, `[nemirovski1983]`).**
Any origin-started `IsLinearSpanTrajectory` against a gradient field `G` satisfying the nested
subspace chain condition `z ∈ S n → G z ∈ S (n + 1)` obeys `x n ∈ S n` for all `n`, yielding an
immediate lower bound `Δ n ≤ φ (x n)` whenever `φ` is bounded below by `Δ n` on `S n`.

This formalization differs from `[nemirovski1983]` by connecting `IsLinearSpanTrajectory`
(`OptimizationDynamics/Oracle/LinearSpan.lean`) directly to subspace-chain lower-bound
certificates. -/
@[main_result, cite nemirovski1983 "Chapter 3, resisting span-chain reduction"
  (relation := adapted)]
theorem resisting_oracle_zero_chain_reduction {G : H → H} {x : ℕ → H}
    (hx : IsLinearSpanTrajectory G x) {S : ℕ → Submodule ℝ H} (hS : Monotone S)
    (hG : ∀ n ⦃z⦄, z ∈ S n → G z ∈ S (n + 1)) {φ : H → ℝ} {Δ : ℕ → ℝ}
    (hΔ : ∀ n ⦃z⦄, z ∈ S n → Δ n ≤ φ z) :
    ∀ n : ℕ, x n ∈ S n ∧ Δ n ≤ φ (x n) :=
  fun n ↦
    let hmem := hx.mem_submodule hS hG n
    ⟨hmem, hΔ n hmem⟩

end OptimizationDynamics.ResistingOracle
