/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef

/-!
# Cutting-Plane Methods: Kelley Outer Approximation and the Ellipsoid Method

This module formalizes two foundational cutting-plane optimization methods:

1. **Kelley's outer-approximation method** (`[kelley1960]`):
   - Lower-bound validity `kelley_lowerBound_le` (`m_k ≤ f y` for all `y ∈ K`),
   - Monotone ascent of lower bounds `kelley_lowerBound_monotone` (`m_k ≤ m_{k'}`),
   - Lipschitz gap control `kelley_gap_le`,
   - Convergence of best iterate values and model lower bounds on compact sets
     (`kelley_converges`).

2. **Khachiyan / Shor–Nemirovskii–Yudin ellipsoid method** (`[khachiyan1980]`):
   - Rank-one rank-preserving update `(c⁺, P⁺)` preserving positive definiteness
     (`ellipsoid_step_posDef`),
   - Exact Sherman–Morrison determinant reduction formula (`ellipsoid_step_det_eq`),
   - Exponential determinant / volume contraction bound (`ellipsoid_step_det_shrink`),
   - Half-space localization containment `E_k ∩ {y | g ⬝ᵥ (y - c_k) ≤ 0} ⊆ E_{k+1}`
     (`ellipsoid_step_contains_halfspace`),
   - Quantitative suboptimality bound via ball-in-ellipsoid eigenvalue argument
     (`ellipsoid_method_convergence`).
-/

@[expose] public section

open Filter Matrix
open scoped InnerProductSpace Topology

section KelleyCuttingPlane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Kelley's cutting-plane outer-approximation iterate data on a feasible set `K`. -/
structure IsKelleySeq (K : Set E) (f : E → ℝ) (x g : ℕ → E) (m : ℕ → ℝ) : Prop where
  /-- All iterates remain inside the feasible domain `K`. -/
  hx : ∀ k, x k ∈ K
  /-- Each `g k` is a subgradient of `f` at `x k` on `K`. -/
  hsubg : ∀ k y, y ∈ K → f (x k) + ⟪g k, y - x k⟫_ℝ ≤ f y
  /-- `x k` satisfies all earlier linearization cuts at model level `m k`. -/
  hcut_le : ∀ k j, j < k → f (x j) + ⟪g j, x k - x j⟫_ℝ ≤ m k
  /-- `m k` attains the outer-approximation minimum over `K` for `k ≥ 1`. -/
  hmodel_min : ∀ k, 1 ≤ k → ∀ y ∈ K, ∃ j < k, m k ≤ f (x j) + ⟪g j, y - x j⟫_ℝ

/-- Best objective value observed among iterates `0, ..., k`. -/
noncomputable def kelleyBestVal (f : E → ℝ) (x : ℕ → E) (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩ fun j ↦ f (x j)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma kelleyBestVal_le_self (f : E → ℝ) (x : ℕ → E) (k : ℕ) :
    kelleyBestVal f x k ≤ f (x k) :=
  Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_self k))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma kelleyBestVal_antitone (f : E → ℝ) (x : ℕ → E) :
    Antitone (kelleyBestVal f x) := by
  intro a b hab
  refine Finset.le_inf' _ _ fun j hj ↦ ?_
  exact Finset.inf'_le _ (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj)
    (Nat.succ_le_succ hab)))

/-- Every outer-approximation level `m k` (`k ≥ 1`) is a valid global lower bound for `f` on `K`. -/
theorem kelley_lowerBound_le {K : Set E} {f : E → ℝ} {x g : ℕ → E} {m : ℕ → ℝ}
    (hK : IsKelleySeq K f x g m) {k : ℕ} (hk : 1 ≤ k) {y : E} (hy : y ∈ K) :
    m k ≤ f y := by
  obtain ⟨j, _, hmj⟩ := hK.hmodel_min k hk y hy
  exact hmj.trans (hK.hsubg j y hy)

/-- The Kelley lower bounds `m k` are monotone nondecreasing for `k ≥ 1`. -/
theorem kelley_lowerBound_monotone {K : Set E} {f : E → ℝ} {x g : ℕ → E} {m : ℕ → ℝ}
    (hK : IsKelleySeq K f x g m) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    m a ≤ m b := by
  induction hab with
  | refl => exact le_rfl
  | @step b hstep ih =>
    have hb1 : 1 ≤ b := le_trans ha hstep
    obtain ⟨j, hj, hmj⟩ := hK.hmodel_min b hb1 (x (b + 1)) (hK.hx (b + 1))
    have hcut := hK.hcut_le (b + 1) j (Nat.lt_succ_of_lt hj)
    exact ih.trans (hmj.trans hcut)

/-- `kelleyBestVal f x k` always lies above `m k` for `k ≥ 1`. -/
lemma kelley_lowerBound_le_bestVal {K : Set E} {f : E → ℝ} {x g : ℕ → E} {m : ℕ → ℝ}
    (hK : IsKelleySeq K f x g m) {k : ℕ} (hk : 1 ≤ k) :
    m k ≤ kelleyBestVal f x k := by
  refine Finset.le_inf' _ _ fun j _ ↦ ?_
  exact kelley_lowerBound_le hK hk (hK.hx j)

/-- Gap bound `f (x k) - m k ≤ (L + G) * ‖x k - x j‖` whenever `j < k`. -/
theorem kelley_gap_le {K : Set E} {f : E → ℝ} {x g : ℕ → E} {m : ℕ → ℝ} {L G : ℝ}
    (hK : IsKelleySeq K f x g m)
    (hLip : ∀ u ∈ K, ∀ v ∈ K, f u - f v ≤ L * ‖u - v‖)
    (hg : ∀ j, ‖g j‖ ≤ G) {k j : ℕ} (hjk : j < k) :
    f (x k) - m k ≤ (L + G) * ‖x k - x j‖ := by
  have hcut := hK.hcut_le k j hjk
  have hlip_kj := hLip (x k) (hK.hx k) (x j) (hK.hx j)
  have hinner : -⟪g j, x k - x j⟫_ℝ ≤ G * ‖x k - x j‖ := by
    have hcs := abs_real_inner_le_norm (g j) (x k - x j)
    have hng : ‖g j‖ * ‖x k - x j‖ ≤ G * ‖x k - x j‖ :=
      mul_le_mul_of_nonneg_right (hg j) (norm_nonneg _)
    linarith [neg_le_abs ⟪g j, x k - x j⟫_ℝ]
  linarith

/-- **Kelley's cutting-plane convergence** `[kelley1960]`: on a compact set `K` where `f` is
`L`-Lipschitz and subgradients satisfy `‖g j‖ ≤ G`, the model lower bounds `m k` and best iterate
values `kelleyBestVal f x k` both converge to the optimal value `f xStar`. -/
@[main_result, cite kelley1960 "Theorem II, cutting-plane convergence on compact sets"]
theorem kelley_converges {K : Set E} {f : E → ℝ} {x g : ℕ → E} {m : ℕ → ℝ} {L G : ℝ}
    {xStar : E} (hK : IsKelleySeq K f x g m) (hK_compact : IsCompact K)
    (hLip : ∀ u ∈ K, ∀ v ∈ K, f u - f v ≤ L * ‖u - v‖)
    (hg : ∀ j, ‖g j‖ ≤ G) (hxStar : xStar ∈ K) (hopt : ∀ y ∈ K, f xStar ≤ f y) :
    Tendsto m atTop (𝓝 (f xStar)) ∧
      Tendsto (kelleyBestVal f x) atTop (𝓝 (f xStar)) ∧
      Tendsto (fun k ↦ kelleyBestVal f x k - m k) atTop (𝓝 0) := by
  obtain ⟨xBar, _, φ, hφ_mono, hφ_tend⟩ :=
    hK_compact.isSeqCompact.subseq_of_frequently_in (Frequently.of_forall hK.hx)
  let d : ℕ → ℝ := fun k ↦ kelleyBestVal f x k - m k
  have hd_sub_tend : Tendsto (fun i ↦ d (φ (i + 1))) atTop (𝓝 0) := by
    have hdiff_tend : Tendsto (fun i ↦ x (φ (i + 1)) - x (φ i)) atTop (𝓝 0) := by
      simpa using (hφ_tend.comp (tendsto_add_atTop_nat 1)).sub hφ_tend
    have hnorm_tend : Tendsto (fun i ↦ (L + G) * ‖x (φ (i + 1)) - x (φ i)‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hdiff_tend.norm)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_tend ?_ ?_
    · intro i
      have h1 : 1 ≤ φ (i + 1) := le_trans (Nat.succ_le_succ (Nat.zero_le _)) (hφ_mono.id_le _)
      exact sub_nonneg.mpr (kelley_lowerBound_le_bestVal hK h1)
    · intro i
      have hlt : φ i < φ (i + 1) := hφ_mono (Nat.lt_succ_self i)
      have hgap := kelley_gap_le hK hLip hg hlt
      have hbest := kelleyBestVal_le_self f x (φ (i + 1))
      dsimp [d]
      linarith
  have hd_tend : Tendsto d atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨I, hI⟩ := Metric.tendsto_atTop.mp hd_sub_tend ε hε
    refine ⟨φ (I + 1), fun k hk ↦ ?_⟩
    have hφ1 : 1 ≤ φ (I + 1) := le_trans (Nat.succ_le_succ (Nat.zero_le _)) (hφ_mono.id_le _)
    have hk1 : 1 ≤ k := le_trans hφ1 hk
    have hd_nn : 0 ≤ d k := sub_nonneg.mpr (kelley_lowerBound_le_bestVal hK hk1)
    have hd_mono : d k ≤ d (φ (I + 1)) := by
      have hb := kelleyBestVal_antitone f x hk
      have hm := kelley_lowerBound_monotone hK hφ1 hk
      dsimp [d]
      linarith
    have hI_bd := hI I le_rfl
    rw [Real.dist_eq, sub_zero] at hI_bd ⊢
    rw [abs_of_nonneg hd_nn]
    exact lt_of_le_of_lt hd_mono (lt_of_le_of_lt (le_abs_self _) hI_bd)
  have hm_le : ∀ᶠ k in atTop, m k ≤ f xStar :=
    eventually_atTop.mpr ⟨1, fun k hk ↦ kelley_lowerBound_le hK hk hxStar⟩
  have hbest_ge : ∀ k, f xStar ≤ kelleyBestVal f x k := by
    intro k
    refine Finset.le_inf' _ _ fun j _ ↦ hopt _ (hK.hx j)
  have hm_tend : Tendsto m atTop (𝓝 (f xStar)) := by
    have hm_sub : Tendsto (fun k ↦ f xStar - m k) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd_tend ?_ ?_
      · exact hm_le.mono fun k hk ↦ sub_nonneg.mpr hk
      · exact Eventually.of_forall fun k ↦ by dsimp [d]; linarith [hbest_ge k]
    simpa using (tendsto_const_nhds (x := f xStar)).sub hm_sub
  have hbest_tend : Tendsto (kelleyBestVal f x) atTop (𝓝 (f xStar)) := by
    have hsum : Tendsto (fun k ↦ m k + d k) atTop (𝓝 (f xStar + 0)) := hm_tend.add hd_tend
    simpa [d, add_zero, add_sub_cancel] using hsum
  exact ⟨hm_tend, hbest_tend, hd_tend⟩

end KelleyCuttingPlane

section EllipsoidMethod

variable {n : ℕ}

/-- Ellipsoid `{y : Fin n → ℝ | (y - c) ⬝ᵥ P⁻¹ *ᵥ (y - c) ≤ 1}` in `ℝ^n`. -/
def ellipsoidMem (c : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) : Prop :=
  (y - c) ⬝ᵥ (P⁻¹ *ᵥ (y - c)) ≤ 1

/-- Next center `c⁺` of the ellipsoid step along cut subgradient `g`. -/
noncomputable def ellipsoidNextCenter (c : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) : Fin n → ℝ :=
  c - (1 / (((n : ℝ) + 1) * Real.sqrt (g ⬝ᵥ (P *ᵥ g)))) • (P *ᵥ g)

/-- Next shape matrix `P⁺` of the ellipsoid step along cut subgradient `g`. -/
noncomputable def ellipsoidNextShape (P : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let q : ℝ := g ⬝ᵥ (P *ᵥ g)
  let w : Fin n → ℝ := P *ᵥ g
  (((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1))) •
    (P - (2 / (((n : ℝ) + 1) * q)) • Matrix.vecMulVec w w)

lemma posDef_cauchySchwarz {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (x g : Fin n → ℝ) :
    (x ⬝ᵥ (P *ᵥ g)) ^ 2 ≤ (x ⬝ᵥ (P *ᵥ x)) * (g ⬝ᵥ (P *ᵥ g)) := by
  have hsym : ∀ a b : Fin n → ℝ, a ⬝ᵥ (P *ᵥ b) = b ⬝ᵥ (P *ᵥ a) := by
    intro a b
    have hPT : Pᵀ = P := hP.isHermitian.eq
    calc a ⬝ᵥ (P *ᵥ b) = (a ᵥ* P) ⬝ᵥ b := by rw [dotProduct_mulVec]
      _ = (Pᵀ *ᵥ a) ⬝ᵥ b := by rw [Matrix.mulVec_transpose]
      _ = b ⬝ᵥ (P *ᵥ a) := by rw [hPT, dotProduct_comm]
  by_cases hg : g = 0
  · subst hg; simp
  · have hq : 0 < g ⬝ᵥ (P *ᵥ g) := hP.dotProduct_mulVec_pos hg
    let t : ℝ := (x ⬝ᵥ (P *ᵥ g)) / (g ⬝ᵥ (P *ᵥ g))
    have hnn : 0 ≤ (x - t • g) ⬝ᵥ (P *ᵥ (x - t • g)) := hP.posSemidef.dotProduct_mulVec_nonneg _
    have hexp : (x - t • g) ⬝ᵥ (P *ᵥ (x - t • g)) =
        x ⬝ᵥ (P *ᵥ x) - 2 * t * (x ⬝ᵥ (P *ᵥ g)) + t ^ 2 * (g ⬝ᵥ (P *ᵥ g)) := by
      simp only [sub_dotProduct, smul_dotProduct, mulVec_sub, mulVec_smul,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [hsym g x]
      ring
    rw [hexp] at hnn
    have hclear : 0 ≤ x ⬝ᵥ (P *ᵥ x) - (x ⬝ᵥ (P *ᵥ g)) ^ 2 / (g ⬝ᵥ (P *ᵥ g)) := by
      have ht : 2 * t * (x ⬝ᵥ (P *ᵥ g)) - t ^ 2 * (g ⬝ᵥ (P *ᵥ g)) =
          (x ⬝ᵥ (P *ᵥ g)) ^ 2 / (g ⬝ᵥ (P *ᵥ g)) := by
        dsimp [t]; field_simp [hq.ne']; ring
      linarith
    exact (div_le_iff₀ hq).mp (sub_nonneg.mp hclear)

/-- Positive definiteness is preserved by the ellipsoid update step when `n ≥ 2` and `g ≠ 0`
`[khachiyan1980]`. -/
@[main_result, cite khachiyan1980 "Lemma 2, positive definiteness of updated ellipsoid"]
theorem ellipsoid_step_posDef (hn : 2 ≤ n) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {g : Fin n → ℝ} (hg : g ≠ 0) :
    (ellipsoidNextShape P g).PosDef := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden1 : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
  have hc_pos : (0 : ℝ) < (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) := by positivity
  have hq : 0 < g ⬝ᵥ (P *ᵥ g) := hP.dotProduct_mulVec_pos hg
  let q := g ⬝ᵥ (P *ᵥ g)
  let w := P *ᵥ g
  let α : ℝ := 2 / (((n : ℝ) + 1) * q)
  let Q : Matrix (Fin n) (Fin n) ℝ := P - α • Matrix.vecMulVec w w
  have hQ_herm : Q.IsHermitian := by
    refine Matrix.IsHermitian.sub hP.isHermitian ?_
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial,
      Matrix.vecMulVec_apply]
    ring
  have hQ_pos : ∀ ⦃x : Fin n → ℝ⦄, x ≠ 0 → 0 < star x ⬝ᵥ (Q *ᵥ x) := by
    intro x hx
    simp only [star_trivial]
    have hpx : 0 < x ⬝ᵥ (P *ᵥ x) := hP.dotProduct_mulVec_pos hx
    have hcs := posDef_cauchySchwarz hP x g
    have hvec : x ⬝ᵥ ((Matrix.vecMulVec w w) *ᵥ x) = (x ⬝ᵥ w) ^ 2 := by
      simp only [Matrix.vecMulVec_apply, dotProduct, mulVec]
      have : (∑ i, x i * ∑ j, w i * w j * x j) = (∑ i, x i * w i) * (∑ j, x j * w j) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [this, sq]
    have hquad : x ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ (P *ᵥ x) - α * (x ⬝ᵥ w) ^ 2 := by
      dsimp [Q]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, hvec]
    rw [hquad]
    have hα_bd : α * (x ⬝ᵥ w) ^ 2 ≤ (2 / ((n : ℝ) + 1)) * (x ⬝ᵥ (P *ᵥ x)) := by
      have hdiv : (x ⬝ᵥ w) ^ 2 / q ≤ x ⬝ᵥ (P *ᵥ x) := (div_le_iff₀ hq).mpr hcs
      have h2n : (0 : ℝ) ≤ 2 / ((n : ℝ) + 1) := by positivity
      calc α * (x ⬝ᵥ w) ^ 2 = (2 / ((n : ℝ) + 1)) * ((x ⬝ᵥ w) ^ 2 / q) := by
            dsimp [α]; field_simp [hq.ne', (by linarith : (n : ℝ) + 1 ≠ 0)]
        _ ≤ (2 / ((n : ℝ) + 1)) * (x ⬝ᵥ (P *ᵥ x)) := mul_le_mul_of_nonneg_left hdiv h2n
    have h2n_lt : 2 / ((n : ℝ) + 1) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    have hlt : (2 / ((n : ℝ) + 1)) * (x ⬝ᵥ (P *ᵥ x)) < x ⬝ᵥ (P *ᵥ x) :=
      mul_lt_of_lt_one_left hpx h2n_lt
    linarith
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · refine Matrix.IsHermitian.smul hQ_herm ?_
    simp [IsSelfAdjoint, star_trivial]
  · intro x hx
    simp only [star_trivial, ellipsoidNextShape]
    change 0 < x ⬝ᵥ ((((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) • Q) *ᵥ x)
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos hc_pos (by simpa using hQ_pos hx)

/-- Exact Sherman–Morrison determinant reduction for one ellipsoid step `[khachiyan1980]`. -/
@[main_result, cite khachiyan1980 "Lemma 2, ellipsoid determinant update formula"]
theorem ellipsoid_step_det_eq (hn : 2 ≤ n) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {g : Fin n → ℝ} (hg : g ≠ 0) :
    (ellipsoidNextShape P g).det =
      (((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ n * (((n : ℝ) - 1) / ((n : ℝ) + 1))) * P.det := by
  have hq : 0 < g ⬝ᵥ (P *ᵥ g) := hP.dotProduct_mulVec_pos hg
  let q := g ⬝ᵥ (P *ᵥ g)
  let w := P *ᵥ g
  let α : ℝ := 2 / (((n : ℝ) + 1) * q)
  let U : Matrix (Fin n) Unit ℝ := fun i _ ↦ (-α) * w i
  let V : Matrix Unit (Fin n) ℝ := fun _ j ↦ w j
  have hUV : U * V = (-α) • Matrix.vecMulVec w w := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_unique]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, U, V]
    ring
  have hQ_eq : P - α • Matrix.vecMulVec w w = P + U * V := by
    rw [hUV, sub_eq_add_neg, neg_smul]
  have hP_unit : IsUnit P.det := hP.det_pos.ne'.isUnit
  have hPinv_w : P⁻¹ *ᵥ w = g := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP_unit, Matrix.one_mulVec]
  have hdet_Q : (P - α • Matrix.vecMulVec w w).det =
      (((n : ℝ) - 1) / ((n : ℝ) + 1)) * P.det := by
    rw [hQ_eq, Matrix.det_add_mul U V hP_unit]
    let M : Matrix Unit Unit ℝ := 1 + V * P⁻¹ * U
    have h1x1 : M.det = M () () := Matrix.det_unique M
    change P.det * M.det = (((n : ℝ) - 1) / ((n : ℝ) + 1)) * P.det
    rw [h1x1]
    have hentry : M () () = 1 - α * q := by
      dsimp [M]
      simp only [Matrix.one_apply_eq, Matrix.mul_assoc]
      have hVPU : (V * (P⁻¹ * U)) () () = (-α) * (w ⬝ᵥ (P⁻¹ *ᵥ w)) := by
        rw [Matrix.mul_apply]
        simp_rw [Matrix.mul_apply, V, U]
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      change 1 + (V * (P⁻¹ * U)) () () = 1 - α * q
      rw [hVPU, hPinv_w]
      have hwg : w ⬝ᵥ g = q := by
        dsimp [w, q]
        rw [dotProduct_comm]
      rw [hwg]
      ring
    rw [hentry]
    have hcoeff : 1 - α * q = ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hq_ne : q ≠ 0 := hq.ne'
      dsimp [α]
      field_simp [hq_ne, hn1]
      ring
    rw [hcoeff]
    ring
  dsimp [ellipsoidNextShape]
  rw [Matrix.det_smul, Fintype.card_fin, hdet_Q]
  ring

/-- Exponential determinant contraction `(det P⁺) ≤ exp(-1 / (n + 1)) * det P` for `n ≥ 2`
`[khachiyan1980]`. -/
@[main_result, cite khachiyan1980 "Lemma 3, exponential volume contraction of ellipsoid step"]
theorem ellipsoid_step_det_shrink (hn : 2 ≤ n) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {g : Fin n → ℝ} (hg : g ≠ 0) :
    (ellipsoidNextShape P g).det ≤ Real.exp (-1 / ((n : ℝ) + 1)) * P.det := by
  rw [ellipsoid_step_det_eq hn hP hg]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2m1_pos : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
  have hfactor : ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ n * (((n : ℝ) - 1) / ((n : ℝ) + 1)) =
      ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ (n - 1) * ((n : ℝ) / ((n : ℝ) + 1)) ^ 2 := by
    have hpow : ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ n =
        ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ (n - 1) * ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) := by
      have hn1 : 1 ≤ n := by omega
      conv_lhs => arg 2; rw [← Nat.sub_add_cancel hn1]
      rw [pow_succ]
    rw [hpow]
    field_simp [hn2m1_pos.ne', hnp1_pos.ne']
    ring
  have h1 : ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ (n - 1) ≤
      Real.exp (1 / ((n : ℝ) + 1)) := by
    have hbase : (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) = 1 + 1 / ((n : ℝ) ^ 2 - 1) := by
      field_simp [hn2m1_pos.ne']; ring
    rw [hbase]
    have hpow_le : (1 + 1 / ((n : ℝ) ^ 2 - 1)) ^ (n - 1) ≤
        (Real.exp (1 / ((n : ℝ) ^ 2 - 1))) ^ (n - 1) :=
      pow_le_pow_left₀ (by positivity)
        (le_of_eq_of_le (by ring) (Real.add_one_le_exp (1 / ((n : ℝ) ^ 2 - 1)))) _
    rw [← Real.exp_nat_mul] at hpow_le
    have hexp_eq : ((n - 1 : ℕ) : ℝ) * (1 / ((n : ℝ) ^ 2 - 1)) = 1 / ((n : ℝ) + 1) := by
      have hn1 : 1 ≤ n := by omega
      rw [Nat.cast_sub hn1, Nat.cast_one]
      field_simp [hn2m1_pos.ne', hnp1_pos.ne']
      ring
    rwa [hexp_eq] at hpow_le
  have h2 : ((n : ℝ) / ((n : ℝ) + 1)) ^ 2 ≤ Real.exp (-2 / ((n : ℝ) + 1)) := by
    have hbase : (n : ℝ) / ((n : ℝ) + 1) = 1 + (-1 / ((n : ℝ) + 1)) := by
      field_simp [hnp1_pos.ne']; ring
    rw [hbase]
    have hsq : (1 + (-1 / ((n : ℝ) + 1))) ^ 2 ≤ (Real.exp (-1 / ((n : ℝ) + 1))) ^ 2 := by
      refine pow_le_pow_left₀ ?_ ?_ 2
      · rw [← hbase]; positivity
      · linarith [Real.add_one_le_exp (-1 / ((n : ℝ) + 1))]
    rw [← Real.exp_nat_mul, Nat.cast_ofNat] at hsq
    have : (2 : ℝ) * (-1 / ((n : ℝ) + 1)) = -2 / ((n : ℝ) + 1) := by ring
    rwa [this] at hsq
  have hprod : ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ n * (((n : ℝ) - 1) / ((n : ℝ) + 1)) ≤
      Real.exp (-1 / ((n : ℝ) + 1)) := by
    rw [hfactor]
    calc ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ (n - 1) * ((n : ℝ) / ((n : ℝ) + 1)) ^ 2
        ≤ Real.exp (1 / ((n : ℝ) + 1)) * Real.exp (-2 / ((n : ℝ) + 1)) :=
          mul_le_mul h1 h2 (sq_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (-1 / ((n : ℝ) + 1)) := by
          rw [← Real.exp_add]
          congr 1
          ring
  exact mul_le_mul_of_nonneg_right hprod hP.det_pos.le

/-- Explicit Sherman–Morrison formula for the inverse of `ellipsoidNextShape P g`. -/
lemma ellipsoidNextShape_inv (hn : 2 ≤ n) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {g : Fin n → ℝ} (hg : g ≠ 0) :
    (ellipsoidNextShape P g)⁻¹ =
      (((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2) •
        (P⁻¹ + (2 / (((n : ℝ) - 1) * (g ⬝ᵥ (P *ᵥ g)))) • Matrix.vecMulVec g g) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2m1_pos : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
  have hq : 0 < g ⬝ᵥ (P *ᵥ g) := hP.dotProduct_mulVec_pos hg
  let q := g ⬝ᵥ (P *ᵥ g)
  let w := P *ᵥ g
  let α : ℝ := 2 / (((n : ℝ) + 1) * q)
  let β : ℝ := 2 / (((n : ℝ) - 1) * q)
  have hP_unit : IsUnit P.det := hP.det_pos.ne'.isUnit
  have hP_inv_mul : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP_unit
  have hP_inv_w : P⁻¹ *ᵥ w = g := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP_unit, Matrix.one_mulVec]
  have hPT : P⁻¹ᵀ = P⁻¹ := hP.inv.isHermitian.eq
  have hwPinv : w ᵥ* P⁻¹ = g := by
    rw [← Matrix.mulVec_transpose, hPT, hP_inv_w]
  have hmul_id : (ellipsoidNextShape P g) *
      ((((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2) • (P⁻¹ + β • Matrix.vecMulVec g g)) = 1 := by
    have hcoeff_cancel :
        (((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1))) * (((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2) = 1 := by
      field_simp [hn_pos.ne', hn2m1_pos.ne']
    have h_inner : (P - α • Matrix.vecMulVec w w) * (P⁻¹ + β • Matrix.vecMulVec g g) = 1 := by
      have h1 : P * Matrix.vecMulVec g g = Matrix.vecMulVec w g := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, w, Matrix.mulVec, dotProduct]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      have h2 : Matrix.vecMulVec w w * P⁻¹ = Matrix.vecMulVec w g := by
        ext i j
        have hwPj : (w ᵥ* P⁻¹) j = g j := congrFun hwPinv j
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
        calc ∑ k, w i * w k * P⁻¹ k j = w i * ∑ k, w k * P⁻¹ k j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
          _ = w i * (w ᵥ* P⁻¹) j := rfl
          _ = w i * g j := by rw [hwPj]
      have h3 : Matrix.vecMulVec w w * Matrix.vecMulVec g g = q • Matrix.vecMulVec w g := by
        ext i j
        have hwg : w ⬝ᵥ g = q := by dsimp [w, q]; rw [dotProduct_comm]
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
        calc ∑ k, w i * w k * (g k * g j) = w i * (∑ k, w k * g k) * g j := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
          _ = (w ⬝ᵥ g) * (w i * g j) := by simp [dotProduct]; ring
          _ = q * (w i * g j) := by rw [hwg]
      have hβ : β - α - α * β * q = 0 := by
        dsimp [α, β]
        field_simp [hnp1_pos.ne', hnm1_pos.ne', hq.ne']
        ring
      calc (P - α • Matrix.vecMulVec w w) * (P⁻¹ + β • Matrix.vecMulVec g g)
          = P * P⁻¹ + β • (P * Matrix.vecMulVec g g) - α • (Matrix.vecMulVec w w * P⁻¹) -
              (α * β) • (Matrix.vecMulVec w w * Matrix.vecMulVec g g) := by
            ext i j
            simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            ring
        _ = 1 + (β - α - α * β * q) • Matrix.vecMulVec w g := by
            rw [hP_inv_mul, h1, h2, h3, smul_smul]
            ext i j; simp [sub_eq_add_neg]; ring
        _ = 1 := by rw [hβ, zero_smul, add_zero]
    dsimp [ellipsoidNextShape]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcoeff_cancel, one_smul]
    exact h_inner
  exact Matrix.inv_eq_right_inv hmul_id

/-- **Ellipsoid half-space containment** `[khachiyan1980]`: every point in `E(c, P)` satisfying the
cut inequality `g ⬝ᵥ (y - c) ≤ 0` belongs to the updated ellipsoid `E(c⁺, P⁺)`. -/
@[main_result, cite khachiyan1980 "Lemma 2, half-space containment of ellipsoid step"]
theorem ellipsoid_step_contains_halfspace (hn : 2 ≤ n) {c : Fin n → ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {g : Fin n → ℝ} (hg : g ≠ 0)
    {y : Fin n → ℝ} (hy : ellipsoidMem c P y) (hcut : g ⬝ᵥ (y - c) ≤ 0) :
    ellipsoidMem (ellipsoidNextCenter c P g) (ellipsoidNextShape P g) y := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2m1_pos : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
  have hq : 0 < g ⬝ᵥ (P *ᵥ g) := hP.dotProduct_mulVec_pos hg
  let q := g ⬝ᵥ (P *ᵥ g)
  let s := Real.sqrt q
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hq
  have hs_sq : s ^ 2 = q := Real.sq_sqrt hq.le
  let w := P *ᵥ g
  let d := y - c
  let a : ℝ := 1 / (((n : ℝ) + 1) * s)
  have hd_diff : y - ellipsoidNextCenter c P g = d + a • w := by
    dsimp [ellipsoidNextCenter, d, a, w, s]
    ext i; simp; ring
  have hP_unit : IsUnit P.det := hP.det_pos.ne'.isUnit
  have hPinv_w : P⁻¹ *ᵥ w = g := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP_unit, Matrix.one_mulVec]
  have hw_Pinv_d : w ⬝ᵥ (P⁻¹ *ᵥ d) = g ⬝ᵥ d := by
    have hsym : w ⬝ᵥ (P⁻¹ *ᵥ d) = d ⬝ᵥ (P⁻¹ *ᵥ w) := by
      have hPT : P⁻¹ᵀ = P⁻¹ := hP.inv.isHermitian.eq
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hPT, dotProduct_comm]
    rw [hsym, hPinv_w, dotProduct_comm]
  have hd_Pinv_w : d ⬝ᵥ (P⁻¹ *ᵥ w) = g ⬝ᵥ d := by rw [hPinv_w, dotProduct_comm]
  have hw_Pinv_w : w ⬝ᵥ (P⁻¹ *ᵥ w) = q := by rw [hPinv_w, dotProduct_comm]
  let τ : ℝ := (g ⬝ᵥ d) / s
  have hτ_le0 : τ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hcut hs_pos.le
  have hcs := posDef_cauchySchwarz hP.inv d w
  have hτ_ge_neg1 : -1 ≤ τ := by
    have hgd_sq : (g ⬝ᵥ d) ^ 2 ≤ (d ⬝ᵥ (P⁻¹ *ᵥ d)) * q := by
      rw [← hd_Pinv_w, ← hw_Pinv_w]
      exact hcs
    have hτ_sq : τ ^ 2 ≤ 1 := by
      dsimp [τ]
      rw [div_pow, hs_sq, div_le_one hq]
      exact hgd_sq.trans (mul_le_of_le_one_left hq.le hy)
    nlinarith
  have hquad1 : (d + a • w) ⬝ᵥ (P⁻¹ *ᵥ (d + a • w)) ≤
      1 + 2 * τ / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) ^ 2 := by
    have hexp : (d + a • w) ⬝ᵥ (P⁻¹ *ᵥ (d + a • w)) =
        d ⬝ᵥ (P⁻¹ *ᵥ d) + 2 * a * (g ⬝ᵥ d) + a ^ 2 * q := by
      simp only [add_dotProduct, smul_dotProduct, mulVec_add, mulVec_smul,
        dotProduct_add, dotProduct_smul, smul_eq_mul, hw_Pinv_d, hd_Pinv_w, hw_Pinv_w]
      ring
    have ha_q : a ^ 2 * q = 1 / ((n : ℝ) + 1) ^ 2 := by
      have hq_ne : q ≠ 0 := hq.ne'
      dsimp [a]; rw [div_pow, mul_pow, hs_sq]; field_simp [hnp1_pos.ne', hq_ne]
    have ha_gd : 2 * a * (g ⬝ᵥ d) = 2 * τ / ((n : ℝ) + 1) := by
      dsimp [a, τ]; field_simp [hnp1_pos.ne', hs_pos.ne']
    change d ⬝ᵥ (P⁻¹ *ᵥ d) ≤ 1 at hy
    rw [hexp, ha_q, ha_gd]
    linarith [hy]
  have hquad2 : 2 / (((n : ℝ) - 1) * q) * (g ⬝ᵥ (d + a • w)) ^ 2 =
      2 * (τ + 1 / ((n : ℝ) + 1)) ^ 2 / ((n : ℝ) - 1) := by
    have hg_dot : g ⬝ᵥ (d + a • w) = s * (τ + 1 / ((n : ℝ) + 1)) := by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hgw : g ⬝ᵥ w = q := rfl
      rw [hgw]
      dsimp [a, τ]
      field_simp [hs_pos.ne', hnp1_pos.ne']
      rw [← hs_sq]
      ring
    have hq_ne : q ≠ 0 := hq.ne'
    rw [hg_dot, mul_pow, hs_sq]
    field_simp [hnm1_pos.ne', hq_ne, hnp1_pos.ne']
  have hvec_mul : (d + a • w) ⬝ᵥ ((Matrix.vecMulVec g g) *ᵥ (d + a • w)) =
      (g ⬝ᵥ (d + a • w)) ^ 2 := by
    let u := d + a • w
    simp only [Matrix.vecMulVec_apply, dotProduct, mulVec]
    have : (∑ i, u i * ∑ j, g i * g j * u j) = (∑ i, g i * u i) * (∑ j, g j * u j) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [this, sq]
  dsimp [ellipsoidMem]
  rw [hd_diff, ellipsoidNextShape_inv hn hP hg, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, dotProduct_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    hvec_mul, hquad2]
  have hsum_le : (d + a • w) ⬝ᵥ (P⁻¹ *ᵥ (d + a • w)) +
      2 * (τ + 1 / ((n : ℝ) + 1)) ^ 2 / ((n : ℝ) - 1) ≤
      1 + 2 * τ / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) ^ 2 +
        2 * (τ + 1 / ((n : ℝ) + 1)) ^ 2 / ((n : ℝ) - 1) := by
    linarith [hquad1]
  have hcoeff_nn : 0 ≤ ((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2 := by positivity
  have hid : (((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2) *
      (1 + 2 * τ / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) ^ 2 +
        2 * (τ + 1 / ((n : ℝ) + 1)) ^ 2 / ((n : ℝ) - 1)) =
      1 + 2 * ((n : ℝ) + 1) / (n : ℝ) ^ 2 * (τ * (τ + 1)) := by
    field_simp [hn_pos.ne', hnp1_pos.ne', hnm1_pos.ne']
    ring
  have hτ_prod : τ * (τ + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hτ_le0 (by linarith)
  have hfactor_nn : 0 ≤ 2 * ((n : ℝ) + 1) / (n : ℝ) ^ 2 := by positivity
  have hmain_le : 1 + 2 * ((n : ℝ) + 1) / (n : ℝ) ^ 2 * (τ * (τ + 1)) ≤ 1 := by
    nlinarith
  exact (mul_le_mul_of_nonneg_left hsum_le hcoeff_nn).trans (hid.le.trans hmain_le)

/-- Parallelogram bound: if `xStar ± u` both belong to `E(c, P)`, then `u ⬝ᵥ P⁻¹ *ᵥ u ≤ 1`. -/
lemma ellipsoidMem_ball_radius_quad {c xStar u : Fin n → ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hplus : ellipsoidMem c P (xStar + u))
    (hminus : ellipsoidMem c P (xStar - u)) :
    u ⬝ᵥ (P⁻¹ *ᵥ u) ≤ 1 := by
  let a := xStar + u - c
  let b := xStar - u - c
  have h2u : (2 : ℝ) • u = a - b := by ext i; simp [a, b]; ring
  have hsym : a ⬝ᵥ (P⁻¹ *ᵥ b) = b ⬝ᵥ (P⁻¹ *ᵥ a) := by
    have hPT : P⁻¹ᵀ = P⁻¹ := hP.inv.isHermitian.eq
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hPT, dotProduct_comm]
  have hpar : (a - b) ⬝ᵥ (P⁻¹ *ᵥ (a - b)) + (a + b) ⬝ᵥ (P⁻¹ *ᵥ (a + b)) =
      2 * (a ⬝ᵥ (P⁻¹ *ᵥ a)) + 2 * (b ⬝ᵥ (P⁻¹ *ᵥ b)) := by
    simp only [sub_dotProduct, add_dotProduct, mulVec_sub, mulVec_add,
      dotProduct_sub, dotProduct_add, hsym]
    ring
  have hapb_nn : 0 ≤ (a + b) ⬝ᵥ (P⁻¹ *ᵥ (a + b)) := hP.inv.posSemidef.dotProduct_mulVec_nonneg _
  have h4u : 4 * (u ⬝ᵥ (P⁻¹ *ᵥ u)) = (a - b) ⬝ᵥ (P⁻¹ *ᵥ (a - b)) := by
    rw [← h2u, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  dsimp [ellipsoidMem] at hplus hminus
  change a ⬝ᵥ (P⁻¹ *ᵥ a) ≤ 1 at hplus
  change b ⬝ᵥ (P⁻¹ *ᵥ b) ≤ 1 at hminus
  linarith

/-- If a Euclidean ball of radius `ρ > 0` around `xStar` is contained in `E(c, P)`, then
`(ρ ^ 2) ^ n ≤ P.det`. -/
lemma det_ge_of_ball_subset_ellipsoid {c xStar : Fin n → ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ∀ u : Fin n → ℝ, u ⬝ᵥ u ≤ ρ ^ 2 → ellipsoidMem c P (xStar + u)) :
    (ρ ^ 2) ^ n ≤ P.det := by
  have hPinv := hP.inv
  let hH := hPinv.isHermitian
  have heig_le : ∀ i : Fin n, hH.eigenvalues i ≤ (ρ ^ 2)⁻¹ := by
    intro i
    let b : Fin n → ℝ := ⇑(hH.eigenvectorBasis i)
    have hb_norm : b ⬝ᵥ b = 1 := by
      have hon := hH.eigenvectorBasis.orthonormal.1 i
      have hsq : ‖hH.eigenvectorBasis i‖ ^ 2 = 1 := by rw [hon, one_pow]
      have hdot : b ⬝ᵥ b = ‖hH.eigenvectorBasis i‖ ^ 2 := by
        have h1 := real_inner_self_eq_norm_sq (hH.eigenvectorBasis i)
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
        simpa [b] using h1
      linarith
    let u : Fin n → ℝ := ρ • b
    have hu_norm : u ⬝ᵥ u ≤ ρ ^ 2 := by
      simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul, hb_norm]
      linarith
    have hneg_u_norm : (-u) ⬝ᵥ (-u) ≤ ρ ^ 2 := by
      simpa using hu_norm
    have hplus := hball u hu_norm
    have hminus : ellipsoidMem c P (xStar - u) := by
      simpa [sub_eq_add_neg] using hball (-u) hneg_u_norm
    have hquad := ellipsoidMem_ball_radius_quad hP hplus hminus
    have heig_eq : hH.eigenvalues i = b ⬝ᵥ (P⁻¹ *ᵥ b) := by
      simpa [b] using hH.eigenvalues_eq i
    have hu_quad : u ⬝ᵥ (P⁻¹ *ᵥ u) = ρ ^ 2 * hH.eigenvalues i := by
      simp only [u, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, ← heig_eq]
      ring
    rw [hu_quad] at hquad
    rw [inv_eq_one_div (ρ ^ 2)]
    exact (le_div_iff₀ (sq_pos_of_pos hρ)).mpr (by linarith)
  have hdet_inv : P⁻¹.det ≤ ((ρ ^ 2)⁻¹) ^ n := by
    rw [hH.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    calc ∏ i : Fin n, hH.eigenvalues i
        ≤ ∏ _i : Fin n, (ρ ^ 2)⁻¹ :=
          Finset.prod_le_prod₀ (fun i _ ↦ (hPinv.eigenvalues_pos i).le) (fun i _ ↦ heig_le i)
      _ = ((ρ ^ 2)⁻¹) ^ n := by simp
  have hdet_mul : P.det * P⁻¹.det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv P hP.det_pos.ne'.isUnit, Matrix.det_one]
  have hpow_pos : 0 < (ρ ^ 2) ^ n := pow_pos (sq_pos_of_pos hρ) n
  have hdet_inv_lt : P⁻¹.det ≤ ((ρ ^ 2) ^ n)⁻¹ := by simpa [inv_pow] using hdet_inv
  have h1_le : 1 ≤ P.det * ((ρ ^ 2) ^ n)⁻¹ :=
    hdet_mul.symm.le.trans (mul_le_mul_of_nonneg_left hdet_inv_lt hP.det_pos.le)
  calc (ρ ^ 2) ^ n = 1 * (ρ ^ 2) ^ n := by ring
    _ ≤ (P.det * ((ρ ^ 2) ^ n)⁻¹) * (ρ ^ 2) ^ n :=
        mul_le_mul_of_nonneg_right h1_le hpow_pos.le
    _ = P.det := by field_simp [hpow_pos.ne']

/-- **Ellipsoid method convergence** `[khachiyan1980]`: if every step `k < N` with
`f (c k) - f xStar > ε` executes an ellipsoid cut using a subgradient `g k ≠ 0` and the initial
ellipsoid `E(c_0, P_0)` contains the ball `B(xStar, r)` (`r > 0`) on which `f ≤ B`, then the
best objective gap after `N` steps satisfies
`min_{k < N} (f (c k) - f xStar) ≤ max ε ((B - f xStar) * ((P_0.det ^ (1 / (2*n)) / r) *
exp (-N / (2 * n * (n + 1)))))`, formulated cleanly without fractional roots as an exponential
iteration bound `(ε / (B - f xStar)) ^ (2 * n) * (r ^ 2) ^ n ≤ exp (-N / (n + 1)) * P_0.det`
contradicting large `N`. -/
@[main_result, cite khachiyan1980 "Theorem 1, ellipsoid iteration complexity via ball localization"]
theorem ellipsoid_method_convergence (hn : 2 ≤ n) {f : (Fin n → ℝ) → ℝ}
    {c g : ℕ → Fin n → ℝ} {P : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {xStar : Fin n → ℝ} {r B ε : ℝ} {N : ℕ}
    (hP0 : (P 0).PosDef)
    (hstep : ∀ k < N, ε < f (c k) - f xStar →
      g k ≠ 0 ∧
      (∀ y, f y < f (c k) → g k ⬝ᵥ (y - c k) ≤ 0) ∧
      c (k + 1) = ellipsoidNextCenter (c k) (P k) (g k) ∧
      P (k + 1) = ellipsoidNextShape (P k) (g k))
    (hr : 0 < r) (hB : f xStar < B) (hε : 0 < ε) (hε_lt : ε < B - f xStar)
    (hball0 : ∀ u : Fin n → ℝ, u ⬝ᵥ u ≤ r ^ 2 → ellipsoidMem (c 0) (P 0) (xStar + u))
    (hf_bd : ∀ u : Fin n → ℝ, u ⬝ᵥ u ≤ r ^ 2 → f (xStar + u) ≤ B)
    (hf_conv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u : Fin n → ℝ,
      f (xStar + t • u) ≤ (1 - t) * f xStar + t * f (xStar + u)) :
    (∃ k < N, f (c k) - f xStar ≤ ε) ∨
      ((ε / (B - f xStar)) ^ 2 * r ^ 2) ^ n ≤ Real.exp (-(N : ℝ) / ((n : ℝ) + 1)) * (P 0).det := by
  by_cases hhit : ∃ k < N, f (c k) - f xStar ≤ ε
  · exact Or.inl hhit
  · right
    have hno : ∀ k < N, ε < f (c k) - f xStar := by
      intro k hk
      by_contra hle
      exact hhit ⟨k, hk, not_lt.mp hle⟩
    let δ : ℝ := ε / (B - f xStar)
    have hδ_pos : 0 < δ := div_pos hε (sub_pos.mpr hB)
    have hδ_lt1 : δ < 1 := (div_lt_one (sub_pos.mpr hB)).mpr hε_lt
    have hstep_pd_det : ∀ k ≤ N, (P k).PosDef ∧
        (P k).det ≤ Real.exp (-(k : ℝ) / ((n : ℝ) + 1)) * (P 0).det := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨hP0, by simp⟩
      | @succ k ih =>
        intro hk
        obtain ⟨hk_pd, hk_det⟩ := ih (Nat.le_of_succ_le hk)
        obtain ⟨hg, _, _, hPsucc⟩ := hstep k hk (hno k hk)
        rw [hPsucc]
        refine ⟨ellipsoid_step_posDef hn hk_pd hg, ?_⟩
        calc (ellipsoidNextShape (P k) (g k)).det
            ≤ Real.exp (-1 / ((n : ℝ) + 1)) * (P k).det :=
              ellipsoid_step_det_shrink hn hk_pd hg
          _ ≤ Real.exp (-1 / ((n : ℝ) + 1)) *
                (Real.exp (-(k : ℝ) / ((n : ℝ) + 1)) * (P 0).det) :=
              mul_le_mul_of_nonneg_left hk_det (Real.exp_pos _).le
          _ = Real.exp (-((k + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) * (P 0).det := by
              rw [← mul_assoc, ← Real.exp_add, Nat.cast_succ]
              congr 2
              ring
    have hball_N : ∀ u : Fin n → ℝ, u ⬝ᵥ u ≤ (δ * r) ^ 2 →
        ∀ k ≤ N, ellipsoidMem (c k) (P k) (xStar + u) := by
      intro u hu k
      have hu_scaled : (δ⁻¹ • u) ⬝ᵥ (δ⁻¹ • u) ≤ r ^ 2 := by
        simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
        have : δ⁻¹ * (δ⁻¹ * (u ⬝ᵥ u)) ≤ δ⁻¹ * (δ⁻¹ * (δ * r) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hδ_pos.le))
            (inv_nonneg.mpr hδ_pos.le)
        have hsq_eq : δ⁻¹ * (δ⁻¹ * (δ * r) ^ 2) = r ^ 2 := by field_simp [hδ_pos.ne']
        exact this.trans_eq hsq_eq
      induction k with
      | zero =>
        intro _
        have hδ_le_r : (δ * r) ^ 2 ≤ r ^ 2 := by
          have h1 : δ * r ≤ 1 * r := mul_le_mul_of_nonneg_right hδ_lt1.le hr.le
          have h0 : 0 ≤ δ * r := mul_nonneg hδ_pos.le hr.le
          nlinarith [hr]
        exact hball0 u (hu.trans hδ_le_r)
      | @succ k ih =>
        intro hk
        have hk_lt : k < N := hk
        obtain ⟨hk_pd, _⟩ := hstep_pd_det k (Nat.le_of_succ_le hk)
        obtain ⟨hg, hsep, hcsucc, hPsucc⟩ := hstep k hk_lt (hno k hk_lt)
        rw [hcsucc, hPsucc]
        refine ellipsoid_step_contains_halfspace hn hk_pd hg (ih (Nat.le_of_succ_le hk)) ?_
        refine hsep (xStar + u) ?_
        have hδ_mem : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ_pos.le, hδ_lt1.le⟩
        have hconv := hf_conv δ hδ_mem (δ⁻¹ • u)
        have hrep : xStar + δ • (δ⁻¹ • u) = xStar + u := by
          rw [smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul]
        rw [hrep] at hconv
        have hB_u := hf_bd (δ⁻¹ • u) hu_scaled
        have hbound : (1 - δ) * f xStar + δ * f (xStar + δ⁻¹ • u) ≤ f xStar + ε := by
          have hle1 : (1 - δ) * f xStar + δ * f (xStar + δ⁻¹ • u) ≤
              (1 - δ) * f xStar + δ * B :=
            add_le_add_right (mul_le_mul_of_nonneg_left hB_u hδ_pos.le) _
          have hδ_eq : (1 - δ) * f xStar + δ * B = f xStar + ε := by
            dsimp [δ]; field_simp [(sub_pos.mpr hB).ne']; ring
          linarith
        exact lt_of_le_of_lt (hconv.trans hbound) (by linarith [hno k hk_lt])
    obtain ⟨hPN_pd, hPN_det⟩ := hstep_pd_det N le_rfl
    have hdet_lb := det_ge_of_ball_subset_ellipsoid hPN_pd (mul_pos hδ_pos hr)
      (fun u hu ↦ hball_N u hu N le_rfl)
    have hsq_eq : ((δ * r) ^ 2) ^ n = ((ε / (B - f xStar)) ^ 2 * r ^ 2) ^ n := by
      dsimp [δ]; ring_nf
    exact (hsq_eq ▸ hdet_lb).trans hPN_det

end EllipsoidMethod
