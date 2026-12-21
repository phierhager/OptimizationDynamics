/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Unrestricted deterministic first-order oracle lower bounds (`9.13`)

Eliminates the linear-span assumption (`IsLinearSpanTrajectory`) from first-order oracle lower
bounds on arbitrary real inner product spaces `H` (both high-dimensional finite-dimensional spaces
and arbitrary infinite-dimensional spaces) using Nemirovski–Yudin / Carmon–Duchi–Hinder–Sidford
orthogonal resisting-basis constructions (`[nesterov2018]`, `[carmon2020]`):

1. `DeterministicFirstOrderAlg H T`: an arbitrary deterministic `T`-query first-order algorithm
   with zero linear-span, continuity, or measurability restrictions.
2. `exists_resisting_orthonormal_transcript`: constructs an orthonormal resisting tuple
   `v : Fin (T + 1) → H` orthogonal to all past queries so any causal oracle hides future
   coordinates identically.
3. `unrestricted_smooth_convex_lower_bound`: exact `L R² / (8 (T + 1)²)` lower bound for convex
   `L`-smooth objectives via the orthogonally extended quadratic chain.
4. `unrestricted_strongly_convex_lower_bound`: exact `(μ R² / 2) (1 - q²) q^(2 T)` lower bound
   (`q = (√(L/μ) - 1) / (√(L/μ) + 1)`) for `μ`-strongly convex `L`-smooth objectives.
5. `unrestricted_nonconvex_lower_bound`: exact `Ω(Δ L ε⁻²)` lower bound for `L`-smooth nonconvex
   objectives via the orthogonally extended Carmon–Duchi–Hinder–Sidford zero-chain.
-/

@[expose] public section

open Finset Set Filter Topology
open scoped InnerProductSpace

namespace OptimizationDynamics

section ResistingBasis

/-- An arbitrary deterministic `T`-query first-order optimization algorithm on `H`, with no
linear-span, continuity, or measurability restrictions. `query T le_rfl hist` is the final output
point after observing `T` oracle responses `(x_i, f(x_i), ∇f(x_i))` (`i < T`). -/
structure DeterministicFirstOrderAlg (H : Type*) (T : ℕ) where
  /-- Rule producing the next query point (or final output at `k = T`) from past observations. -/
  query : ∀ k : ℕ, k ≤ T → (Fin k → H × ℝ × H) → H

/-- In any real inner product space `H` of dimension at least `m` (or infinite-dimensional),
every finite set of cardinality strictly less than `m` admits an orthogonal unit vector. -/
lemma exists_unit_ortho_finset {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} (hdim : m ≤ Module.finrank ℝ H ∨ ¬ FiniteDimensional ℝ H)
    (s : Finset H) (hs : s.card < m) :
    ∃ u : H, ‖u‖ = 1 ∧ ∀ w ∈ s, ⟪u, w⟫_ℝ = 0 := by
  let W : Submodule ℝ H := Submodule.span ℝ (s : Set H)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ s.finite_toSet
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hne_top : W ≠ ⊤ := by
    intro htop
    rcases hdim with hfin | hinf
    · have hle : Module.finrank ℝ W ≤ s.card := by
        simpa [W] using finrank_span_le_card (R := ℝ) (s : Set H)
      have heq : Module.finrank ℝ W = Module.finrank ℝ H := by rw [htop, finrank_top]
      omega
    · have hfd : FiniteDimensional ℝ H := by
        have htop_fg : (⊤ : Submodule ℝ H).FG := ⟨s, by simp [← htop, W]⟩
        have hft : Module.Finite ℝ (⊤ : Submodule ℝ H) := Module.Finite.iff_fg.mpr htop_fg
        exact Module.Finite.equiv (Submodule.topEquiv (R := ℝ) (M := H))
      exact hinf hfd
  have horth_ne : Wᗮ ≠ ⊥ := by
    intro hbot
    apply hne_top
    have hsup : W ⊔ Wᗮ = ⊤ := W.sup_orthogonal_of_hasOrthogonalProjection
    simpa [hbot] using hsup
  obtain ⟨z, hzW, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
  refine ⟨‖z‖⁻¹ • z, ?_, fun w hw ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
      inv_mul_cancel₀ hzn]
  · rw [real_inner_smul_left]
    have hzw : ⟪z, w⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact hzW w (Submodule.subset_span hw)
    rw [hzw, mul_zero]

/-- Coordinates of `z ∈ H` with respect to a family `v : Fin d → H`, scaled by `s⁻¹`. -/
noncomputable def orthoCoords {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℕ} (v : Fin d → H) (z : H) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ ⟪v i, z⟫_ℝ

/-- Linear map version of `orthoCoords`. -/
noncomputable def orthoCoordsCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℕ} (v : Fin d → H) : H →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin d ↦ innerSL ℝ (v i))

lemma orthoCoordsCLM_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℕ} (v : Fin d → H) (z : H) (i : Fin d) :
    orthoCoordsCLM v z i = ⟪v i, z⟫_ℝ := rfl

/-- Orthogonal projection onto `span (range v)`. -/
noncomputable def orthoProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℕ} (v : Fin d → H) (z : H) : H :=
  ∑ i : Fin d, ⟪v i, z⟫_ℝ • v i

/-- Linear map version of `orthoProj`. -/
noncomputable def orthoProjCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℕ} (v : Fin d → H) : H →L[ℝ] H :=
  ∑ i : Fin d, (innerSL ℝ (v i)).smulRight (v i)

lemma orthoProjCLM_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℕ} (v : Fin d → H) (z : H) :
    orthoProjCLM v z = orthoProj v z := by
  simp [orthoProjCLM, orthoProj, _root_.sum_apply]

/-- Orthogonal complement projection `P⊥ z = z - ∑ i, ⟪v i, z⟫ v i`. -/
noncomputable def orthoPerpCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℕ} (v : Fin d → H) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H - orthoProjCLM v

lemma orthoPerpCLM_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℕ} (v : Fin d → H) (z : H) :
    orthoPerpCLM v z = z - orthoProj v z := by
  simp [orthoPerpCLM, orthoProjCLM_apply]

lemma orthoCoords_adjoint_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℕ} (v : Fin d → H) (u : EuclideanSpace ℝ (Fin d)) (z : H) :
    ⟪∑ i : Fin d, u i • v i, z⟫_ℝ = ⟪u, orthoCoordsCLM v z⟫_ℝ := by
  rw [sum_inner, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, orthoCoordsCLM_apply, real_inner_smul_left]
  refine sum_congr rfl fun i _ ↦ mul_comm _ _

lemma norm_sq_orthoCoords_add_perp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℕ} {v : Fin d → H} (hv : Orthonormal ℝ v) (z : H) :
    ‖orthoCoordsCLM v z‖ ^ 2 + ‖orthoPerpCLM v z‖ ^ 2 = ‖z‖ ^ 2 := by
  have hproj_norm : ‖orthoProj v z‖ ^ 2 = ‖orthoCoordsCLM v z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsum : ∑ i : Fin d, ⟪orthoProj v z, v i⟫_ℝ * ⟪v i, z⟫_ℝ =
        ∑ i : Fin d, ⟪v i, z⟫_ℝ ^ 2 := by
      refine sum_congr rfl fun i _ ↦ ?_
      have hinner : ⟪orthoProj v z, v i⟫_ℝ = ⟪v i, z⟫_ℝ := by
        rw [orthoProj, sum_inner]
        have heq : ∑ j : Fin d, ⟪⟪v j, z⟫_ℝ • v j, v i⟫_ℝ =
            ∑ j : Fin d, if j = i then ⟪v i, z⟫_ℝ else 0 := by
          refine sum_congr rfl fun j _ ↦ ?_
          rw [real_inner_smul_left, (orthonormal_iff_ite.mp hv _ _)]
          split_ifs with hji
          · subst hji; ring
          · ring
        rw [heq, Finset.sum_ite_eq' Finset.univ i]
        simp
      rw [hinner, sq]
    have hsq : ‖orthoProj v z‖ ^ 2 = ⟪orthoProj v z, orthoProj v z⟫_ℝ :=
      (real_inner_self_eq_norm_sq _).symm
    rw [hsq, orthoProj, inner_sum]
    have h1 : ∑ i : Fin d, ⟪orthoProj v z, ⟪v i, z⟫_ℝ • v i⟫_ℝ = ∑ i : Fin d, ⟪v i, z⟫_ℝ ^ 2 := by
      rw [← hsum]
      exact sum_congr rfl fun i _ ↦ by rw [real_inner_smul_right, mul_comm]
    rw [show ∑ i : Fin d, ⟪∑ j : Fin d, ⟪v j, z⟫_ℝ • v j, ⟪v i, z⟫_ℝ • v i⟫_ℝ =
      ∑ i : Fin d, ⟪orthoProj v z, ⟪v i, z⟫_ℝ • v i⟫_ℝ from rfl, h1]
    exact sum_congr rfl fun i _ ↦ by rw [orthoCoordsCLM_apply]
  have horth : ⟪orthoProj v z, orthoPerpCLM v z⟫_ℝ = 0 := by
    rw [orthoPerpCLM_apply, inner_sub_right]
    have h1 : ⟪orthoProj v z, orthoProj v z⟫_ℝ = ‖orthoCoordsCLM v z‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq, hproj_norm]
    have h2 : ⟪orthoProj v z, z⟫_ℝ = ‖orthoCoordsCLM v z‖ ^ 2 := by
      rw [orthoProj, sum_inner, EuclideanSpace.real_norm_sq_eq]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, orthoCoordsCLM_apply, sq]
    rw [h1, h2, sub_self]
  have hsplit : z = orthoProj v z + orthoPerpCLM v z := by
    rw [orthoPerpCLM_apply]; abel
  have hpyth : ‖z‖ ^ 2 = ‖orthoProj v z‖ ^ 2 + ‖orthoPerpCLM v z‖ ^ 2 := by
    calc ‖z‖ ^ 2 = ⟪z, z⟫_ℝ := (real_inner_self_eq_norm_sq z).symm
      _ = ⟪orthoProj v z + orthoPerpCLM v z, orthoProj v z + orthoPerpCLM v z⟫_ℝ := by
          conv_lhs => rw [hsplit]
      _ = ‖orthoProj v z‖ ^ 2 + 2 * ⟪orthoProj v z, orthoPerpCLM v z⟫_ℝ +
            ‖orthoPerpCLM v z‖ ^ 2 := by
          rw [inner_add_left, inner_add_right, inner_add_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
            real_inner_comm (orthoPerpCLM v z)]
          ring
      _ = ‖orthoProj v z‖ ^ 2 + ‖orthoPerpCLM v z‖ ^ 2 := by rw [horth]; ring
  rw [← hproj_norm, hpyth]

lemma orthoPerp_ortho_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℕ} {v : Fin d → H} (hv : Orthonormal ℝ v) (u : Fin d → ℝ) (z : H) :
    ⟪∑ i : Fin d, u i • v i, orthoPerpCLM v z⟫_ℝ = 0 := by
  rw [sum_inner]
  refine sum_eq_zero fun i _ ↦ ?_
  rw [real_inner_smul_left, orthoPerpCLM_apply, inner_sub_right]
  have hvi : ⟪v i, orthoProj v z⟫_ℝ = ⟪v i, z⟫_ℝ := by
    rw [orthoProj, inner_sum]
    have heq : ∑ j : Fin d, ⟪v i, ⟪v j, z⟫_ℝ • v j⟫_ℝ =
        ∑ j : Fin d, if i = j then ⟪v i, z⟫_ℝ else 0 := by
      refine sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_right, (orthonormal_iff_ite.mp hv _ _)]
      split_ifs with hij
      · subst hij; ring
      · ring
    rw [heq, Finset.sum_ite_eq Finset.univ i]
    simp
  rw [hvi, sub_self, mul_zero]

/-- **Master unrestricted resisting-basis theorem.** Given any real inner product space `H` of
dimension at least `2 * T + 2` (or infinite-dimensional), any arbitrary deterministic `T`-query
first-order algorithm `alg`, and any prefix-defined oracle `(oval, ograd)`, there exist an
orthonormal basis tuple `v : Fin (T + 1) → H` and a query sequence `x : Fin (T + 1) → H` such that:
1. `⟪v i, x j⟫_ℝ = 0` for all `j ≤ i` (every query misses its current and all future directions),
2. `x k` is the exact query produced by `alg` from the prefix oracle responses `j < k`. -/
lemma exists_resisting_orthonormal_transcript {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℕ}
    (hdim : 2 * T + 2 ≤ Module.finrank ℝ H ∨ ¬ FiniteDimensional ℝ H)
    (alg : DeterministicFirstOrderAlg H T)
    (oval : ∀ k : ℕ, (Fin (k + 1) → H) → H → ℝ)
    (ograd : ∀ k : ℕ, (Fin (k + 1) → H) → H → H) :
    ∃ (v : Fin (T + 1) → H) (x : Fin (T + 1) → H),
      Orthonormal ℝ v ∧
      (∀ i j : Fin (T + 1), j.1 ≤ i.1 → ⟪v i, x j⟫_ℝ = 0) ∧
      (∀ (k : ℕ) (hk : k ≤ T),
        x ⟨k, by omega⟩ = alg.query k hk fun j : Fin k ↦
          let xj := x ⟨j.1, by omega⟩
          let vj : Fin (j.1 + 1) → H := fun r ↦ v ⟨r.1, by omega⟩
          (xj, oval j.1 vj xj, ograd j.1 vj xj)) := by
  classical
  have hbuild : ∀ (m : ℕ) (hm : m ≤ T),
      ∃ (v : Fin (m + 1) → H) (x : Fin (m + 1) → H),
        Orthonormal ℝ v ∧
        (∀ i j : Fin (m + 1), j.1 ≤ i.1 → ⟪v i, x j⟫_ℝ = 0) ∧
        (∀ (k : ℕ) (hk : k ≤ m),
          x ⟨k, by omega⟩ = alg.query k (hk.trans hm) fun j : Fin k ↦
            let xj := x ⟨j.1, by omega⟩
            let vj : Fin (j.1 + 1) → H := fun r ↦ v ⟨r.1, by omega⟩
            (xj, oval j.1 vj xj, ograd j.1 vj xj)) := by
    intro m
    induction m with
    | zero =>
        intro _
        let x0 := alg.query 0 (Nat.zero_le T) Fin.elim0
        obtain ⟨v0, hv0_n, hv0_o⟩ := exists_unit_ortho_finset hdim {x0} (by simp)
        refine ⟨fun _ ↦ v0, fun _ ↦ x0, ?_, ?_, ?_⟩
        · refine orthonormal_iff_ite.mpr fun i j ↦ ?_
          have : i = j := Fin.ext (by omega)
          subst this
          simp only [↓reduceIte, real_inner_self_eq_norm_sq, hv0_n, one_pow]
        · intro i j _
          exact hv0_o x0 (Finset.mem_singleton_self x0)
        · intro k hk
          have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
          subst hk0
          dsimp only [x0]
          congr 1; funext j; exact Fin.elim0 j
    | succ m ih =>
        intro hm1
        obtain ⟨v, x, hv_on, horth, hq⟩ := ih (by omega)
        let hist : Fin (m + 1) → H × ℝ × H := fun j ↦
          let xj := x j
          let vj : Fin (j.1 + 1) → H := fun r ↦ v ⟨r.1, by omega⟩
          (xj, oval j.1 vj xj, ograd j.1 vj xj)
        let xnew := alg.query (m + 1) hm1 hist
        let s : Finset H := (Finset.univ.image v) ∪ (Finset.univ.image x) ∪ {xnew}
        have hscard : s.card < 2 * T + 2 := by
          have h1 : (Finset.univ.image v).card ≤ m + 1 :=
            Finset.card_image_le.trans (by simp)
          have h2 : (Finset.univ.image x).card ≤ m + 1 :=
            Finset.card_image_le.trans (by simp)
          have h3 : ((Finset.univ.image v) ∪ (Finset.univ.image x)).card ≤
              (Finset.univ.image v).card + (Finset.univ.image x).card := Finset.card_union_le _ _
          have h4 : s.card ≤ ((Finset.univ.image v) ∪ (Finset.univ.image x)).card + 1 :=
            (Finset.card_union_le _ _).trans (by simp)
          omega
        obtain ⟨vnew, hvnew_n, hvnew_o⟩ := exists_unit_ortho_finset hdim s hscard
        let v' : Fin (m + 2) → H := Fin.snoc v vnew
        let x' : Fin (m + 2) → H := Fin.snoc x xnew
        have hv'_last : ∀ i : Fin (m + 1), v' ⟨i.1, by omega⟩ = v i := fun i ↦ by
          dsimp only [v']
          rw [show (⟨i.1, by omega⟩ : Fin (m + 2)) = i.castSucc from rfl, Fin.snoc_castSucc]
        have hx'_last : ∀ j : Fin (m + 1), x' ⟨j.1, by omega⟩ = x j := fun j ↦ by
          dsimp only [x']
          rw [show (⟨j.1, by omega⟩ : Fin (m + 2)) = j.castSucc from rfl, Fin.snoc_castSucc]
        refine ⟨v', x', ?_, ?_, ?_⟩
        · refine orthonormal_iff_ite.mpr fun i j ↦ ?_
          by_cases hi : i.1 < m + 1 <;> by_cases hj : j.1 < m + 1
          · rw [show v' i = v ⟨i.1, hi⟩ from hv'_last ⟨i.1, hi⟩,
                show v' j = v ⟨j.1, hj⟩ from hv'_last ⟨j.1, hj⟩,
                (orthonormal_iff_ite.mp hv_on _ _)]
            by_cases hij : i = j
            · subst hij; simp
            · have hne : (⟨i.1, hi⟩ : Fin (m + 1)) ≠ ⟨j.1, hj⟩ := fun h ↦
                hij (Fin.ext (by simpa using congrArg Fin.val h))
              rw [ite_eq_right hne, ite_eq_right hij]
          · have hjl : j = Fin.last (m + 1) := Fin.ext (by change j.1 = m + 1; omega)
            have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
            rw [ite_eq_right hne, show v' i = v ⟨i.1, hi⟩ from hv'_last ⟨i.1, hi⟩,
                hjl, show v' (Fin.last (m + 1)) = vnew from Fin.snoc_last _ _,
                real_inner_comm]
            exact hvnew_o (v ⟨i.1, hi⟩) (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_image_of_mem v (Finset.mem_univ _))))
          · have hil : i = Fin.last (m + 1) := Fin.ext (by change i.1 = m + 1; omega)
            have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
            rw [ite_eq_right hne, show v' j = v ⟨j.1, hj⟩ from hv'_last ⟨j.1, hj⟩,
                hil, show v' (Fin.last (m + 1)) = vnew from Fin.snoc_last _ _]
            exact hvnew_o (v ⟨j.1, hj⟩) (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_image_of_mem v (Finset.mem_univ _))))
          · have hil : i = Fin.last (m + 1) := Fin.ext (by change i.1 = m + 1; omega)
            have hjl : j = Fin.last (m + 1) := Fin.ext (by change j.1 = m + 1; omega)
            rw [hil, hjl, ite_eq_left rfl, show v' (Fin.last (m + 1)) = vnew from Fin.snoc_last _ _,
                real_inner_self_eq_norm_sq, hvnew_n, one_pow]
        · intro i j hji
          by_cases hi : i.1 < m + 1
          · have hj : j.1 < m + 1 := lt_of_le_of_lt hji hi
            rw [show v' i = v ⟨i.1, hi⟩ from hv'_last ⟨i.1, hi⟩,
                show x' j = x ⟨j.1, hj⟩ from hx'_last ⟨j.1, hj⟩]
            exact horth ⟨i.1, hi⟩ ⟨j.1, hj⟩ hji
          · have hil : i = Fin.last (m + 1) := Fin.ext (by change i.1 = m + 1; omega)
            rw [hil, show v' (Fin.last (m + 1)) = vnew from Fin.snoc_last _ _]
            by_cases hj : j.1 < m + 1
            · rw [show x' j = x ⟨j.1, hj⟩ from hx'_last ⟨j.1, hj⟩]
              exact hvnew_o (x ⟨j.1, hj⟩) (Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_image_of_mem x (Finset.mem_univ _))))
            · have hjl : j = Fin.last (m + 1) := Fin.ext (by change j.1 = m + 1; omega)
              rw [hjl, show x' (Fin.last (m + 1)) = xnew from Fin.snoc_last _ _]
              exact hvnew_o xnew (Finset.mem_union_right _ (Finset.mem_singleton_self xnew))
        · intro k hk
          by_cases hkm : k ≤ m
          · rw [show x' ⟨k, by omega⟩ = x ⟨k, by omega⟩ from hx'_last ⟨k, by omega⟩, hq k hkm]
            congr 1; funext j
            have hv_eq : (fun r : Fin (j.1 + 1) ↦ v' ⟨r.1, by omega⟩) =
                (fun r : Fin (j.1 + 1) ↦ v ⟨r.1, by omega⟩) :=
              funext fun r ↦ hv'_last ⟨r.1, by omega⟩
            have hx_eq : x' ⟨j.1, by omega⟩ = x ⟨j.1, by omega⟩ := hx'_last ⟨j.1, by omega⟩
            simp only [hx_eq, hv_eq]
          · have hkeq : k = m + 1 := by omega
            subst hkeq
            rw [show (⟨m + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) from rfl]
            dsimp only [x', xnew, hist]
            rw [Fin.snoc_last]
            congr 1; funext j
            have hv_eq : (fun r : Fin (j.1 + 1) ↦ v' ⟨r.1, by omega⟩) =
                (fun r : Fin (j.1 + 1) ↦ v ⟨r.1, by omega⟩) :=
              funext fun r ↦ hv'_last ⟨r.1, by omega⟩
            have hx_eq : x' ⟨j.1, by omega⟩ = x j := hx'_last j
            change (x j, oval j.1 (fun r : Fin (j.1 + 1) ↦ v ⟨r.1, by omega⟩) (x j),
              ograd j.1 (fun r : Fin (j.1 + 1) ↦ v ⟨r.1, by omega⟩) (x j)) =
              (x' ⟨j.1, by omega⟩, oval j.1 (fun r : Fin (j.1 + 1) ↦ v' ⟨r.1, by omega⟩)
                (x' ⟨j.1, by omega⟩), ograd j.1 (fun r : Fin (j.1 + 1) ↦ v' ⟨r.1, by omega⟩)
                (x' ⟨j.1, by omega⟩))
            simp only [hx_eq, hv_eq]
  exact hbuild T le_rfl

/-- Orthogonal quadratic extension helper: if `f_E : EuclideanSpace ℝ (Fin d) → ℝ` has gradient
`g_E` with Lipschitz constant `L_E`, then `f(z) = f_E (orthoCoordsCLM v z) + (μ / 2) * ‖P⊥ z‖²`
has gradient `∑ i, g_E (orthoCoordsCLM v z) i • v i + μ • P⊥ z` with exact Lipschitz constant
`max L_E μ`. -/
lemma hasFDerivAt_orthoExt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℕ} {v : Fin d → H} (hv : Orthonormal ℝ v)
    {fE : EuclideanSpace ℝ (Fin d) → ℝ}
    {gE : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hderiv : ∀ u, HasFDerivAt fE (innerSL ℝ (gE u)) u) (c : ℝ) (z : H) :
    HasFDerivAt (fun w ↦ fE (orthoCoordsCLM v w) + (c / 2) * ‖orthoPerpCLM v w‖ ^ 2)
      (innerSL ℝ ((∑ i : Fin d, gE (orthoCoordsCLM v z) i • v i) + c • orthoPerpCLM v z)) z := by
  have h1 := (hderiv (orthoCoordsCLM v z)).comp z (orthoCoordsCLM v).hasFDerivAt
  have h2 := ((orthoPerpCLM v).hasFDerivAt (x := z)).norm_sq.const_mul (c / 2)
  refine (h1.add h2).congr_fderiv ?_
  ext w
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, inner_add_left, real_inner_smul_left]
  rw [orthoCoords_adjoint_apply v (gE (orthoCoordsCLM v z)) w]
  have hperp_self : ⟪orthoPerpCLM v z, orthoPerpCLM v w⟫_ℝ = ⟪orthoPerpCLM v z, w⟫_ℝ := by
    conv_rhs => rw [show w = orthoProj v w + orthoPerpCLM v w by rw [orthoPerpCLM_apply]; abel]
    rw [inner_add_right]
    have h0 : ⟪orthoPerpCLM v z, orthoProj v w⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact orthoPerp_ortho_sum hv (fun i ↦ ⟪v i, w⟫_ℝ) z
    rw [h0, zero_add]
  rw [hperp_self]; ring

lemma lipschitzWith_orthoExt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℕ} {v : Fin d → H} (hv : Orthonormal ℝ v)
    {gE : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : NNReal} (hL : LipschitzWith L gE) {c : ℝ} (hc0 : 0 ≤ c) (hcL : c ≤ (L : ℝ)) :
    LipschitzWith L fun z : H ↦
      (∑ i : Fin d, gE (orthoCoordsCLM v z) i • v i) + c • orthoPerpCLM v z := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  set u := gE (orthoCoordsCLM v x) - gE (orthoCoordsCLM v y)
  have hsub : ((∑ i : Fin d, gE (orthoCoordsCLM v x) i • v i) + c • orthoPerpCLM v x) -
      ((∑ i : Fin d, gE (orthoCoordsCLM v y) i • v i) + c • orthoPerpCLM v y) =
      (∑ i : Fin d, u i • v i) + c • orthoPerpCLM v (x - y) := by
    rw [map_sub]
    have hs : (∑ i : Fin d, gE (orthoCoordsCLM v x) i • v i) -
        (∑ i : Fin d, gE (orthoCoordsCLM v y) i • v i) = ∑ i : Fin d, u i • v i := by
      rw [← Finset.sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      change _ - _ = (gE (orthoCoordsCLM v x) i - gE (orthoCoordsCLM v y) i) • v i
      rw [sub_smul]
    rw [← hs, smul_sub]; abel
  rw [hsub]
  have horth : ⟪∑ i : Fin d, u i • v i, c • orthoPerpCLM v (x - y)⟫_ℝ = 0 := by
    rw [real_inner_smul_right, orthoPerp_ortho_sum hv (fun i ↦ u i) (x - y), mul_zero]
  have hnorm_sum : ‖∑ i : Fin d, u i • v i‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner, EuclideanSpace.real_norm_sq_eq]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, inner_sum]
    have heq : ∑ j : Fin d, ⟪v i, u j • v j⟫_ℝ = ∑ j : Fin d, if i = j then u i else 0 := by
      refine sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_right, (orthonormal_iff_ite.mp hv _ _)]
      split_ifs with hij
      · subst hij; ring
      · ring
    rw [heq, Finset.sum_ite_eq Finset.univ i]; simp [sq]
  have hpyth : ‖(∑ i : Fin d, u i • v i) + c • orthoPerpCLM v (x - y)‖ ^ 2 =
      ‖u‖ ^ 2 + c ^ 2 * ‖orthoPerpCLM v (x - y)‖ ^ 2 := by
    have horth' : ⟪c • orthoPerpCLM v (x - y), ∑ i : Fin d, u i • v i⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact horth
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      horth, horth', hnorm_sum, norm_smul, Real.norm_of_nonneg hc0, mul_pow]
    ring
  rw [hpyth]
  have hu_le : ‖u‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖orthoCoordsCLM v (x - y)‖ ^ 2 := by
    have hl : ‖u‖ ≤ (L : ℝ) * ‖orthoCoordsCLM v (x - y)‖ := by
      simpa [u, dist_eq_norm, map_sub] using
        hL.dist_le_mul (orthoCoordsCLM v x) (orthoCoordsCLM v y)
    have hsq := pow_le_pow_left₀ (norm_nonneg u) hl 2
    rwa [mul_pow] at hsq
  have hc_le : c ^ 2 ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ hc0 hcL 2
  calc ‖u‖ ^ 2 + c ^ 2 * ‖orthoPerpCLM v (x - y)‖ ^ 2
      ≤ (L : ℝ) ^ 2 * ‖orthoCoordsCLM v (x - y)‖ ^ 2 +
          (L : ℝ) ^ 2 * ‖orthoPerpCLM v (x - y)‖ ^ 2 :=
        add_le_add hu_le (mul_le_mul_of_nonneg_right hc_le (sq_nonneg _))
    _ = (L : ℝ) ^ 2 * (‖orthoCoordsCLM v (x - y)‖ ^ 2 + ‖orthoPerpCLM v (x - y)‖ ^ 2) := by ring
    _ = (L : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by rw [norm_sq_orthoCoords_add_perp hv]
    _ = ((L : ℝ) * ‖x - y‖) ^ 2 := by ring

end ResistingBasis

section SmoothConvexLowerBound

/-- First-difference operator on `EuclideanSpace ℝ (Fin d)` mapping `x ↦ (x₀, x₁ - x₀, ...)`. -/
noncomputable def uqDiff (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin d ↦
      if h : i.1 = 0 then
        (ContinuousLinearMap.proj (R := ℝ) i).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap
      else
        ((ContinuousLinearMap.proj (R := ℝ) i).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap) -
        ((ContinuousLinearMap.proj (R := ℝ) ⟨i.1 - 1, by omega⟩).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap))

lemma uqDiff_apply_zero {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (hi : i.1 = 0) : uqDiff d u i = u i := by
  simp [uqDiff, hi]

lemma uqDiff_apply_succ {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (hi : i.1 ≠ 0) : uqDiff d u i = u i - u ⟨i.1 - 1, by omega⟩ := by
  simp [uqDiff, hi]

lemma norm_sq_convex_comb {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) (u₁ u₂ : G) :
    ‖α • u₁ + β • u₂‖ ^ 2 ≤ α * ‖u₁‖ ^ 2 + β * ‖u₂‖ ^ 2 := by
  have hdiff : α * ‖u₁‖ ^ 2 + β * ‖u₂‖ ^ 2 - ‖α • u₁ + β • u₂‖ ^ 2 =
      α * β * ‖u₁ - u₂‖ ^ 2 := by
    have hβ' : β = 1 - α := by linarith
    subst hβ'
    rw [← real_inner_self_eq_norm_sq (α • u₁ + (1 - α) • u₂),
      ← real_inner_self_eq_norm_sq (u₁ - u₂),
      inner_add_left, inner_add_right, inner_add_right,
      inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_comm u₂ u₁]
    simp only [real_inner_self_eq_norm_sq]
    ring
  linarith [mul_nonneg (mul_nonneg hα hβ) (sq_nonneg ‖u₁ - u₂‖)]

lemma norm_uqDiff_le (d : ℕ) : ‖uqDiff d‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have h1 : ∑ i : Fin d, (uqDiff d u i) ^ 2 ≤
      ∑ i : Fin d, (2 * (u i) ^ 2 + if h : i.1 = 0 then 0 else 2 * (u ⟨i.1 - 1, by omega⟩) ^ 2) :=
    sum_le_sum fun i _ ↦ by
      by_cases hi : i.1 = 0
      · rw [uqDiff_apply_zero u i hi, dite_eq_left hi, add_zero]; nlinarith [sq_nonneg (u i)]
      · rw [uqDiff_apply_succ u i hi, dite_eq_right hi]
        nlinarith [sq_nonneg (u i + u ⟨i.1 - 1, by omega⟩)]
  have h2 : ∑ i : Fin d, (if h : i.1 = 0 then 0 else (u ⟨i.1 - 1, by omega⟩) ^ 2) ≤
      ∑ i : Fin d, (u i) ^ 2 := by
    let f : Fin d → ℝ := fun i ↦ if h : i.1 = 0 then 0 else (u ⟨i.1 - 1, by omega⟩) ^ 2
    have hsum_eq : ∑ i : Fin d, f i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 ≠ 0), (u ⟨i.1 - 1, by omega⟩) ^ 2 := by
      rw [Finset.sum_filter]
      exact sum_congr rfl fun i _ ↦ by
        dsimp only [f]
        by_cases h : i.1 = 0
        · rw [dite_eq_left h, ite_eq_right (not_not.mpr h)]
        · rw [dite_eq_right h, ite_eq_left h]
    change ∑ i : Fin d, f i ≤ _
    rw [hsum_eq]
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 ≠ 0), (u ⟨i.1 - 1, by omega⟩) ^ 2
        = ∑ j ∈ (Finset.univ.filter (fun i : Fin d ↦ i.1 ≠ 0)).image
            (fun i : Fin d ↦ (⟨i.1 - 1, by omega⟩ : Fin d)), (u j) ^ 2 := by
          rw [Finset.sum_image (by
            intro a ha b hb h
            have ha' : a.1 ≠ 0 := (Finset.mem_filter.mp ha).2
            have hb' : b.1 ≠ 0 := (Finset.mem_filter.mp hb).2
            have hv : a.1 - 1 = b.1 - 1 := congrArg Fin.val h
            exact Fin.ext (by omega))]
      _ ≤ ∑ j : Fin d, (u j) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (u j)
  have h3 : ∑ i : Fin d, (2 * (u i) ^ 2 +
        if h : i.1 = 0 then 0 else 2 * (u ⟨i.1 - 1, by omega⟩) ^ 2) =
      2 * (∑ i : Fin d, (u i) ^ 2) +
        2 * ∑ i : Fin d, (if h : i.1 = 0 then 0 else (u ⟨i.1 - 1, by omega⟩) ^ 2) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  linarith

/-- **Unrestricted deterministic smooth convex first-order lower bound (`[nesterov2018]`).**
On ANY real inner product space `H` of dimension at least `2 * T + 2` (or infinite-dimensional),
for ANY `L > 0`, `R > 0`, and ANY arbitrary deterministic `T`-query algorithm `alg` (with NO
linear-span, continuity, or measurability assumptions), there exist a convex `L`-smooth function
`f : H → ℝ`, its gradient `g : H → H`, a minimizer `p : H` with `‖p‖ = R`, and an execution trace
`x : Fin (T + 1) → H` of `alg` against `(f, g)` such that the final output `x ⟨T, _⟩` satisfies
`L * R ^ 2 / (8 * (T + 1) ^ 2) ≤ f (x ⟨T, _⟩) - f p`.
This differs from `[nesterov2018]` by proving the bound against arbitrary unrestricted
deterministic algorithms via an adaptive orthogonal resisting basis in any Hilbert/inner product
space of dimension `≥ 2 * T + 2` (or infinite-dimensional). -/
@[main_result, cite nesterov2018 "Unrestricted smooth convex first-order lower bound"
  (relation := adapted)]
theorem unrestricted_smooth_convex_lower_bound (T : ℕ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hdim : 2 * T + 2 ≤ Module.finrank ℝ H ∨ ¬ FiniteDimensional ℝ H)
    {L : NNReal} {R : ℝ} (hL : 0 < (L : ℝ)) (hR : 0 < R)
    (alg : DeterministicFirstOrderAlg H T) :
    ∃ (f : H → ℝ) (g : H → H) (p : H) (x : Fin (T + 1) → H),
      ConvexOn ℝ Set.univ f ∧
      (∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) ∧
      LipschitzWith L g ∧
      IsMinOn f Set.univ p ∧
      ‖p‖ = R ∧
      (∀ (k : ℕ) (hk : k ≤ T),
        x ⟨k, by omega⟩ = alg.query k hk fun j : Fin k ↦
          (x ⟨j.1, by omega⟩, f (x ⟨j.1, by omega⟩), g (x ⟨j.1, by omega⟩))) ∧
      (L : ℝ) * R ^ 2 / (8 * ((T : ℝ) + 1) ^ 2) ≤ f (x ⟨T, by omega⟩) - f p := by
  let d := T + 1
  let s := R / √(d : ℝ)
  let c := (L : ℝ) / 4
  have hd : 0 < (d : ℝ) := by dsimp [d]; positivity
  have hs : 0 < s := div_pos hR (Real.sqrt_pos.mpr hd)
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hcL : c ≤ (L : ℝ) := by dsimp [c]; linarith
  have hsq : s ^ 2 = R ^ 2 / (d : ℝ) := by dsimp only [s]; rw [div_pow, Real.sq_sqrt hd.le]
  let w : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i : Fin d ↦ if i.1 = 0 then s else 0
  let D := uqDiff d
  let fE : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ (c / 2) * ‖D u - w‖ ^ 2
  let gE : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun u ↦ c • D.adjoint (D u - w)
  -- Prefix-causal oracle matching `f` and `g` whenever `⟪v i, z⟫ = 0` for `i ≥ k`.
  let oval : ∀ k : ℕ, (Fin (k + 1) → H) → H → ℝ := fun k vp z ↦
    let term : ℕ → ℝ := fun j ↦
      if hj : j ≤ k then
        let u := ⟪vp ⟨j, by omega⟩, z⟫_ℝ
        let up := if h0 : j = 0 then s else ⟪vp ⟨j - 1, by omega⟩, z⟫_ℝ
        (u - up) ^ 2
      else 0
    (c / 2) * ((∑ j ∈ Finset.range (k + 1), term j) +
      ‖z - ∑ j : Fin (k + 1), ⟪vp j, z⟫_ℝ • vp j‖ ^ 2)
  let ograd : ∀ k : ℕ, (Fin (k + 1) → H) → H → H := fun k vp z ↦
    let diff : Fin (k + 1) → ℝ := fun j ↦
      let u := ⟪vp j, z⟫_ℝ
      let up := if h0 : j.1 = 0 then s else ⟪vp ⟨j.1 - 1, by omega⟩, z⟫_ℝ
      u - up
    let gcoef : Fin (k + 1) → ℝ := fun j ↦
      diff j - (if h : j.1 + 1 ≤ k then diff ⟨j.1 + 1, by omega⟩ else 0)
    c • ((∑ j : Fin (k + 1), gcoef j • vp j) + (z - ∑ j : Fin (k + 1), ⟪vp j, z⟫_ℝ • vp j))
  obtain ⟨v, x, hv_on, horth, hq⟩ := exists_resisting_orthonormal_transcript hdim alg oval ograd
  let f : H → ℝ := fun z ↦ fE (orthoCoordsCLM v z) + (c / 2) * ‖orthoPerpCLM v z‖ ^ 2
  let g : H → H := fun z ↦
    (∑ i : Fin d, gE (orthoCoordsCLM v z) i • v i) + c • orthoPerpCLM v z
  let p : H := ∑ i : Fin d, s • v i
  have hfE_deriv : ∀ u, HasFDerivAt fE (innerSL ℝ (gE u)) u := fun u ↦ by
    have hD := ((D.hasFDerivAt (x := u)).sub_const w).norm_sq.const_mul (c / 2)
    refine hD.congr_fderiv ?_
    ext a
    simp only [gE, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, real_inner_smul_left,
      D.adjoint_inner_left]
    ring
  have hgE_lip : LipschitzWith L gE := by
    have hD := norm_uqDiff_le d
    have hDa : ‖D.adjoint‖ = ‖D‖ := ContinuousLinearMap.adjoint.norm_map D
    refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    dsimp only [gE]
    rw [← smul_sub, ← map_sub, norm_smul, Real.norm_of_nonneg hc0]
    calc c * ‖D.adjoint ((D u₁ - w) - (D u₂ - w))‖
        = c * ‖D.adjoint (D (u₁ - u₂))‖ := by rw [sub_sub_sub_cancel_right, ← map_sub]
      _ ≤ c * (‖D.adjoint‖ * ‖D (u₁ - u₂)‖) :=
          mul_le_mul_of_nonneg_left (D.adjoint.le_opNorm _) hc0
      _ ≤ c * (2 * (2 * ‖u₁ - u₂‖)) := by
          rw [hDa]; gcongr
          exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
      _ = (L : ℝ) * ‖u₁ - u₂‖ := by dsimp only [c]; ring
  have hdiff_eq : ∀ (u : EuclideanSpace ℝ (Fin d)) (i : Fin d),
      (D u - w) i = u i - (if h0 : i.1 = 0 then s else u ⟨i.1 - 1, by omega⟩) := fun u i ↦ by
    by_cases hi : i.1 = 0
    · change uqDiff d u i - (if i.1 = 0 then s else 0) = _
      rw [uqDiff_apply_zero u i hi, ite_eq_left hi, dite_eq_left hi]
    · change uqDiff d u i - (if i.1 = 0 then s else 0) = _
      rw [uqDiff_apply_succ u i hi, ite_eq_right hi, dite_eq_right hi, sub_zero]
  have hgE_coord : ∀ (u : EuclideanSpace ℝ (Fin d)) (j : Fin d),
      gE u j = c * ((D u - w) j - if h : j.1 + 1 < d then (D u - w) ⟨j.1 + 1, h⟩ else 0) := by
    intro u j
    have hinner : gE u j = ⟪gE u, EuclideanSpace.single j 1⟫_ℝ := by
      simp [EuclideanSpace.inner_single_right]
    rw [hinner]
    change ⟪c • D.adjoint (D u - w), EuclideanSpace.single j 1⟫_ℝ = _
    rw [real_inner_smul_left, D.adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    congr 1
    have heq : ∀ i : Fin d, D (EuclideanSpace.single j 1) i =
        (if i = j then (1 : ℝ) else 0) -
        (if h : i.1 ≠ 0 then
          (if (⟨i.1 - 1, by omega⟩ : Fin d) = j then (1 : ℝ) else 0) else 0) := by
      intro i
      by_cases hi : i.1 = 0
      · rw [show D (EuclideanSpace.single j 1) i = _ from uqDiff_apply_zero _ i hi,
          dite_eq_right (by omega), sub_zero]
        simp [eq_comm]
      · rw [show D (EuclideanSpace.single j 1) i = _ from uqDiff_apply_succ _ i hi,
          dite_eq_left hi]
        simp [eq_comm]
    have hsum1 : ∑ i : Fin d, (D u - w) i * (if i = j then (1 : ℝ) else 0) = (D u - w) j := by
      simp
    have hsum2 : ∑ i : Fin d, (D u - w) i *
        (if h : i.1 ≠ 0 then
          (if (⟨i.1 - 1, by omega⟩ : Fin d) = j then (1 : ℝ) else 0) else 0) =
        if h : j.1 + 1 < d then (D u - w) ⟨j.1 + 1, h⟩ else 0 := by
      by_cases hlt : j.1 + 1 < d
      · rw [dite_eq_left hlt]
        have hsing : ∀ i : Fin d, (D u - w) i *
            (if h : i.1 ≠ 0 then
              (if (⟨i.1 - 1, by omega⟩ : Fin d) = j then (1 : ℝ) else 0) else 0) =
            if i = ⟨j.1 + 1, hlt⟩ then (D u - w) ⟨j.1 + 1, hlt⟩ else 0 := fun i ↦ by
          by_cases he : i = ⟨j.1 + 1, hlt⟩
          · subst he; simp
          · rw [ite_eq_right he]
            by_cases hi : i.1 = 0
            · simp [hi]
            · have hne : (⟨i.1 - 1, by omega⟩ : Fin d) ≠ j := fun h ↦ by
                have hv : i.1 - 1 = j.1 := congrArg Fin.val h
                exact he (Fin.ext (by change i.1 = j.1 + 1; omega))
              simp [hi, hne]
        simp_rw [hsing]; simp
      · rw [dite_eq_right hlt]
        refine sum_eq_zero fun i _ ↦ ?_
        by_cases hi : i.1 = 0
        · simp [hi]
        · have hne : (⟨i.1 - 1, by omega⟩ : Fin d) ≠ j := fun h ↦ by
            have hv : i.1 - 1 = j.1 := congrArg Fin.val h
            omega
          simp [hi, hne]
    calc ∑ i : Fin d, D (EuclideanSpace.single j 1) i * (D u - w) i
        = ∑ i : Fin d, (D u - w) i * D (EuclideanSpace.single j 1) i :=
          sum_congr rfl fun i _ ↦ mul_comm _ _
      _ = ∑ i : Fin d, ((D u - w) i * (if i = j then 1 else 0) -
            (D u - w) i * (if h : i.1 ≠ 0 then
              if (⟨i.1 - 1, by omega⟩ : Fin d) = j then 1 else 0 else 0)) :=
          sum_congr rfl fun i _ ↦ by rw [heq i, mul_sub]
      _ = (D u - w) j - if h : j.1 + 1 < d then (D u - w) ⟨j.1 + 1, h⟩ else 0 := by
          rw [Finset.sum_sub_distrib, hsum1, hsum2]
  have hf_match : ∀ (j : ℕ) (hj : j ≤ T),
      oval j (fun r ↦ v ⟨r.1, by omega⟩) (x ⟨j, by omega⟩) = f (x ⟨j, by omega⟩) := by
    intro j hj
    set z := x ⟨j, by omega⟩
    have hzero : ∀ i : Fin d, j ≤ i.1 → ⟪v i, z⟫_ℝ = 0 := fun i hi ↦ horth i ⟨j, by omega⟩ hi
    have hproj_eq : orthoProj v z =
        ∑ r : Fin (j + 1), ⟪v ⟨r.1, by omega⟩, z⟫_ℝ • v ⟨r.1, by omega⟩ := by
      rw [orthoProj]
      symm
      calc ∑ r : Fin (j + 1), ⟪v ⟨r.1, by omega⟩, z⟫_ℝ • v ⟨r.1, by omega⟩
          = ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 ≤ j), ⟪v i, z⟫_ℝ • v i := by
            refine Finset.sum_bij (fun r _ ↦ (⟨r.1, by omega⟩ : Fin d)) ?_ ?_ ?_ ?_
            · intro r _; simp; omega
            · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro i hi; exact ⟨⟨i.1, by have := (Finset.mem_filter.mp hi).2; omega⟩,
                Finset.mem_univ _, rfl⟩
            · intro _ _; rfl
        _ = ∑ i : Fin d, ⟪v i, z⟫_ℝ • v i := by
            rw [Finset.sum_filter]
            refine sum_congr rfl fun i _ ↦ ?_
            split_ifs with h
            · rfl
            · rw [hzero i (by omega), zero_smul]
    have hnorm_eq : ∑ r ∈ Finset.range (j + 1),
        (if hr : r ≤ j then (⟪v ⟨r, by omega⟩, z⟫_ℝ -
          if h0 : r = 0 then s else ⟪v ⟨r - 1, by omega⟩, z⟫_ℝ) ^ 2 else 0) =
        ‖D (orthoCoordsCLM v z) - w‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      symm
      calc ∑ i : Fin d, ((D (orthoCoordsCLM v z) - w) i) ^ 2
          = ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 ≤ j),
              ((D (orthoCoordsCLM v z) - w) i) ^ 2 := by
            rw [Finset.sum_filter]
            refine sum_congr rfl fun i _ ↦ ?_
            split_ifs with hi
            · rfl
            · have hi_gt : j < i.1 := by omega
              rw [hdiff_eq, orthoCoordsCLM_apply, hzero i (by omega),
                dite_eq_right (by omega), orthoCoordsCLM_apply,
                hzero ⟨i.1 - 1, by omega⟩ (by dsimp; omega)]
              ring
        _ = ∑ r ∈ Finset.range (j + 1),
              (if hr : r ≤ j then (⟪v ⟨r, by omega⟩, z⟫_ℝ -
                if h0 : r = 0 then s else ⟪v ⟨r - 1, by omega⟩, z⟫_ℝ) ^ 2 else 0) := by
            refine Finset.sum_bij (fun i _ ↦ i.1) ?_ ?_ ?_ ?_
            · intro i hi; simp only [Finset.mem_range]
              have := (Finset.mem_filter.mp hi).2; omega
            · intro a _ b _ h; exact Fin.ext h
            · intro r hr; have hr' : r ≤ j := by simp only [Finset.mem_range] at hr; omega
              exact ⟨⟨r, by omega⟩, by simp [hr'], rfl⟩
            · intro i hi
              have hi' := (Finset.mem_filter.mp hi).2
              rw [dite_eq_left hi', hdiff_eq, orthoCoordsCLM_apply]
              by_cases h0 : i.1 = 0
              · rw [dite_eq_left h0, dite_eq_left h0]
              · rw [dite_eq_right h0, dite_eq_right h0, orthoCoordsCLM_apply]
    dsimp only [oval, f, fE]
    rw [orthoPerpCLM_apply, hproj_eq, hnorm_eq]; ring
  have hg_match : ∀ (j : ℕ) (hj : j ≤ T),
      ograd j (fun r ↦ v ⟨r.1, by omega⟩) (x ⟨j, by omega⟩) = g (x ⟨j, by omega⟩) := by
    intro j hj
    set z := x ⟨j, by omega⟩
    have hzero : ∀ i : Fin d, j ≤ i.1 → ⟪v i, z⟫_ℝ = 0 := fun i hi ↦ horth i ⟨j, by omega⟩ hi
    have hdiff_zero : ∀ i : Fin d, j < i.1 → (D (orthoCoordsCLM v z) - w) i = 0 := fun i hi ↦ by
      rw [hdiff_eq, orthoCoordsCLM_apply, hzero i (by omega),
        dite_eq_right (by omega), orthoCoordsCLM_apply,
        hzero ⟨i.1 - 1, by omega⟩ (by dsimp; omega), sub_self]
    have hproj_eq : orthoProj v z =
        ∑ r : Fin (j + 1), ⟪v ⟨r.1, by omega⟩, z⟫_ℝ • v ⟨r.1, by omega⟩ := by
      rw [orthoProj]
      symm
      calc ∑ r : Fin (j + 1), ⟪v ⟨r.1, by omega⟩, z⟫_ℝ • v ⟨r.1, by omega⟩
          = ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 ≤ j), ⟪v i, z⟫_ℝ • v i := by
            refine Finset.sum_bij (fun r _ ↦ (⟨r.1, by omega⟩ : Fin d)) ?_ ?_ ?_ ?_
            · intro r _; simp; omega
            · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro i hi; exact ⟨⟨i.1, by have := (Finset.mem_filter.mp hi).2; omega⟩,
                Finset.mem_univ _, rfl⟩
            · intro _ _; rfl
        _ = ∑ i : Fin d, ⟪v i, z⟫_ℝ • v i := by
            rw [Finset.sum_filter]
            refine sum_congr rfl fun i _ ↦ ?_
            split_ifs with h
            · rfl
            · rw [hzero i (by omega), zero_smul]
    have hgsum_eq : ∑ i : Fin d, gE (orthoCoordsCLM v z) i • v i =
        c • ∑ r : Fin (j + 1),
          ((D (orthoCoordsCLM v z) - w) ⟨r.1, by omega⟩ -
            if h : r.1 + 1 ≤ j then (D (orthoCoordsCLM v z) - w) ⟨r.1 + 1, by omega⟩ else 0) •
          v ⟨r.1, by omega⟩ := by
      rw [Finset.smul_sum]
      calc ∑ i : Fin d, gE (orthoCoordsCLM v z) i • v i
          = ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 ≤ j),
              gE (orthoCoordsCLM v z) i • v i := by
            symm; rw [Finset.sum_filter]
            refine sum_congr rfl fun i _ ↦ ?_
            split_ifs with hi
            · rfl
            · rw [hgE_coord, hdiff_zero i (by omega)]
              by_cases hlt : i.1 + 1 < d
              · rw [dite_eq_left hlt, hdiff_zero ⟨i.1 + 1, hlt⟩ (by dsimp; omega), sub_self,
                  mul_zero, zero_smul]
              · rw [dite_eq_right hlt, sub_self, mul_zero, zero_smul]
        _ = ∑ r : Fin (j + 1),
              c • (((D (orthoCoordsCLM v z) - w) ⟨r.1, by omega⟩ -
                if h : r.1 + 1 ≤ j then (D (orthoCoordsCLM v z) - w) ⟨r.1 + 1, by omega⟩ else 0) •
                v ⟨r.1, by omega⟩) := by
            symm
            refine Finset.sum_bij (fun r _ ↦ (⟨r.1, by omega⟩ : Fin d)) ?_ ?_ ?_ ?_
            · intro r _; simp; omega
            · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro i hi; exact ⟨⟨i.1, by have := (Finset.mem_filter.mp hi).2; omega⟩,
                Finset.mem_univ _, rfl⟩
            · intro r _
              rw [hgE_coord, smul_smul]
              congr 2
              by_cases h1 : r.1 + 1 ≤ j
              · rw [dite_eq_left h1, dite_eq_left (show r.1 + 1 < d by omega)]
              · rw [dite_eq_right h1]
                by_cases h2 : r.1 + 1 < d
                · rw [dite_eq_left h2, hdiff_zero ⟨r.1 + 1, h2⟩ (by dsimp; omega)]
                · rw [dite_eq_right h2]
    dsimp only [ograd, g]
    rw [orthoPerpCLM_apply, hproj_eq, hgsum_eq, smul_add]
    congr 2; refine sum_congr rfl fun r _ ↦ ?_
    congr 1
    have hd_r : (D (orthoCoordsCLM v z) - w) ⟨r.1, by omega⟩ =
        ⟪v ⟨r.1, by omega⟩, z⟫_ℝ - if r.1 = 0 then s else ⟪v ⟨r.1 - 1, by omega⟩, z⟫_ℝ := by
      rw [hdiff_eq, orthoCoordsCLM_apply]
      by_cases h0 : r.1 = 0 <;> simp [h0, orthoCoordsCLM_apply]
    rw [hd_r]
    by_cases h1 : r.1 + 1 ≤ j
    · rw [dite_eq_left h1, dite_eq_left h1, hdiff_eq, orthoCoordsCLM_apply]
      simp [orthoCoordsCLM_apply]
    · rw [dite_eq_right h1, dite_eq_right h1]
      by_cases h0 : r.1 = 0 <;> simp [h0]
  have hf_convex : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun a _ b _ α β hα hβ hαβ ↦ ?_⟩
    have h1 := norm_sq_convex_comb hα hβ hαβ
      (D (orthoCoordsCLM v a) - w) (D (orthoCoordsCLM v b) - w)
    have h2 := norm_sq_convex_comb hα hβ hαβ (orthoPerpCLM v a) (orthoPerpCLM v b)
    have heq1 : D (orthoCoordsCLM v (α • a + β • b)) - w =
        α • (D (orthoCoordsCLM v a) - w) + β • (D (orthoCoordsCLM v b) - w) := by
      rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_sub, smul_sub]
      have hw : α • w + β • w = w := by rw [← add_smul, hαβ, one_smul]
      calc α • D (orthoCoordsCLM v a) + β • D (orthoCoordsCLM v b) - w
          = α • D (orthoCoordsCLM v a) + β • D (orthoCoordsCLM v b) - (α • w + β • w) := by
              rw [hw]
        _ = _ := by abel
    have heq2 : orthoPerpCLM v (α • a + β • b) =
        α • orthoPerpCLM v a + β • orthoPerpCLM v b := by
      rw [map_add, map_smul, map_smul]
    change (c / 2) * ‖D (orthoCoordsCLM v (α • a + β • b)) - w‖ ^ 2 +
        (c / 2) * ‖orthoPerpCLM v (α • a + β • b)‖ ^ 2 ≤
      α * ((c / 2) * ‖D (orthoCoordsCLM v a) - w‖ ^ 2 + (c / 2) * ‖orthoPerpCLM v a‖ ^ 2) +
      β * ((c / 2) * ‖D (orthoCoordsCLM v b) - w‖ ^ 2 + (c / 2) * ‖orthoPerpCLM v b‖ ^ 2)
    rw [heq1, heq2]
    nlinarith [h1, h2, hc0]
  have hcoord_p : ∀ i : Fin d, orthoCoordsCLM v p i = s := fun i ↦ by
    rw [orthoCoordsCLM_apply]
    dsimp only [p]
    rw [inner_sum]
    have heq : ∑ j : Fin d, ⟪v i, s • v j⟫_ℝ = ∑ j : Fin d, if i = j then s else 0 := by
      refine sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_right, (orthonormal_iff_ite.mp hv_on _ _)]
      split_ifs <;> ring
    rw [heq, Finset.sum_ite_eq Finset.univ i]; simp
  have hperp_p : orthoPerpCLM v p = 0 := by
    rw [orthoPerpCLM_apply, orthoProj]
    have heq : ∑ i : Fin d, ⟪v i, p⟫_ℝ • v i = p := by
      dsimp only [p]; refine sum_congr rfl fun i _ ↦ ?_
      rw [show ⟪v i, ∑ j : Fin d, s • v j⟫_ℝ = s from hcoord_p i]
    rw [heq, sub_self]
  have hfp : f p = 0 := by
    have hD0 : D (orthoCoordsCLM v p) - w = 0 := by
      ext i
      rw [hdiff_eq, hcoord_p i]
      by_cases h0 : i.1 = 0 <;> simp [h0, hcoord_p]
    simp [f, fE, hD0, hperp_p]
  have hpn : ‖p‖ = R := by
    refine (sq_eq_sq₀ (norm_nonneg p) hR.le).mp ?_
    rw [← norm_sq_orthoCoords_add_perp hv_on p, hperp_p, norm_zero, zero_pow two_ne_zero, add_zero,
      EuclideanSpace.real_norm_sq_eq]
    simp_rw [hcoord_p]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsq]
    change (d : ℝ) * (R ^ 2 / (d : ℝ)) = R ^ 2
    field_simp [hd.ne']
  refine ⟨f, g, p, x, hf_convex, fun z ↦ hasFDerivAt_orthoExt hv_on hfE_deriv c z,
    lipschitzWith_orthoExt hv_on hgE_lip hc0 hcL, ?_, hpn, ?_, ?_⟩
  · intro z _; change f p ≤ f z; rw [hfp]; dsimp only [f, fE]; positivity
  · intro k hk
    rw [hq k hk]
    congr 1; funext j
    dsimp only
    rw [hf_match j.1 (by omega), hg_match j.1 (by omega)]
  · rw [hfp, sub_zero]
    set z := x ⟨T, by omega⟩
    have hz_last : ⟪v ⟨T, by omega⟩, z⟫_ℝ = 0 := horth ⟨T, by omega⟩ ⟨T, by omega⟩ le_rfl
    let r : Fin d → ℝ := fun i ↦ (D (orthoCoordsCLM v z) - w) i
    have htel : ∑ i : Fin d, r i = ⟪v ⟨T, by omega⟩, z⟫_ℝ - s := by
      have htel_aux : ∀ (m : ℕ) (hm : m < d),
          ∑ i ∈ Finset.range (m + 1),
            (if hi : i < d then r ⟨i, hi⟩ else 0) = ⟪v ⟨m, hm⟩, z⟫_ℝ - s := fun m hm ↦ by
        induction m with
        | zero =>
            rw [Finset.sum_range_one, dite_eq_left hm]
            simp [r, hdiff_eq, orthoCoordsCLM_apply]
        | succ m ih =>
            rw [Finset.sum_range_succ, ih (by omega), dite_eq_left hm]
            have hrm : r ⟨m + 1, hm⟩ = ⟪v ⟨m + 1, hm⟩, z⟫_ℝ - ⟪v ⟨m, by omega⟩, z⟫_ℝ := by
              dsimp only [r]; rw [hdiff_eq]; simp [orthoCoordsCLM_apply]
            rw [hrm]; ring
      have heq_sum : ∑ i : Fin d, r i =
          ∑ i ∈ Finset.range d, if hi : i < d then r ⟨i, hi⟩ else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact sum_congr rfl fun i _ ↦ by rw [dite_eq_left i.isLt]
      rw [heq_sum]
      exact htel_aux T (by omega)
    rw [hz_last, zero_sub] at htel
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun _ : Fin d ↦ (1 : ℝ)) r
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, htel, neg_sq] at hcs
    have hnorm_ge : s ^ 2 / (d : ℝ) ≤ ‖D (orthoCoordsCLM v z) - w‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine (div_le_iff₀ hd).mpr ?_
      have hcs' : s ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, (r i) ^ 2 := by simpa [mul_comm] using hcs
      simpa only [r, PiLp.sub_apply, mul_comm] using hcs'
    calc (L : ℝ) * R ^ 2 / (8 * ((T : ℝ) + 1) ^ 2)
        = (c / 2) * (s ^ 2 / (d : ℝ)) := by
          rw [hsq]; dsimp only [c, d]; push_cast; field_simp; ring
      _ ≤ (c / 2) * ‖D (orthoCoordsCLM v z) - w‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hnorm_ge (by positivity)
      _ ≤ f z := le_add_of_nonneg_right (by positivity)

end SmoothConvexLowerBound

end OptimizationDynamics
