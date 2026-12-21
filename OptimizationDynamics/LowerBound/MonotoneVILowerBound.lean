/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Oracle.LinearSpan
public import Mathlib.Analysis.InnerProductSpace.PiL2
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-! # First-order oracle complexity lower bounds for monotone VIs (`7.23`)

Using the skew-symmetric bidiagonal bilinear game of Ouyang–Xu (`[ouyang2021]`) on
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)` (with `d = T + 1`), this module proves an
exact matching **`Ω(L R / T)` operator-norm** and **`Ω(L² R² / T²)` squared-operator-norm**
lower bound for **every** origin-started linear-span first-order algorithm
(`IsLinearSpanTrajectory`):

* `bidiagOp`: `(B x)_i = x_i - x_{i+1}` (with `x_d = 0`), adjoint `(Bᵀ y)_j = y_j - y_{j-1}`
  (with `y_{-1} = 0`).
* `hardBilinearOp d L R`: scaled skew-symmetric monotone operator
  `F(x, y) = (L / 2) • (Bᵀ y - (R / √d) e₀, -B x)` satisfying:
  - exact monotonicity (`⟪F z₁ - F z₂, z₁ - z₂⟫ = 0`);
  - exact `L`-Lipschitz continuity (`‖F z₁ - F z₂‖ ≤ L ‖z₁ - z₂‖`);
  - exact zero `z* = (0, (R / √d) • 1)` with `‖z*‖ = R`.
* `vi_linear_span_operator_norm_lower_bound`: for every horizon `T : ℕ`, every `L > 0`, `R > 0`,
  and every `IsLinearSpanTrajectory (hardBilinearOp (T + 1) L R) z`,
  `L * R / (2 * (T + 1)) ≤ ‖hardBilinearOp (T + 1) L R (z T)‖` (and intermediate bound
  `L * R / (2 * √((T + 1) * (k + 1))) ≤ ‖F (z k)‖` for all `k ≤ T`).
* `vi_linear_span_operator_norm_sq_lower_bound`: exact matching `L² R² / (4 (T + 1)²)` lower bound
  on `‖F(z T)‖²`, matching `eag_c_operator_norm_sq_le` (`7.21`) up to a universal constant!
-/

@[expose] public section

open Finset Real
open scoped InnerProductSpace NNReal

namespace OptimizationDynamics

/-- Primal-dual Euclidean Hilbert space `ℝ^d × ℝ^d` for the hard bilinear saddle-point game. -/
abbrev BilinearSpace (d : ℕ) := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

/-- Forward bidiagonal difference operator `(B x)_i = x_i - x_{i+1}` (with `x_d = 0`). -/
noncomputable def bidiagOp {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ x i - if h : i.val + 1 < d then x ⟨i.val + 1, h⟩ else 0

/-- Transpose bidiagonal operator `(Bᵀ y)_j = y_j - y_{j-1}` (with `y_{-1} = 0`). -/
noncomputable def bidiagAdj {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ y j - if h : 0 < j.val then y ⟨j.val - 1, by omega⟩ else 0

private lemma inner_bidiagOp_eq {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪bidiagOp x, y⟫_ℝ = ⟪x, bidiagAdj y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
    bidiagOp, bidiagAdj]
  have hL : ∑ i : Fin d, y i * (x i - if h : i.val + 1 < d then x ⟨i.val + 1, h⟩ else 0) =
      ∑ i : Fin d, x i * y i -
        ∑ i : Fin d, if h : i.val + 1 < d then x ⟨i.val + 1, h⟩ * y i else 0 := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  have hR : ∑ j : Fin d, (y j - if h : 0 < j.val then y ⟨j.val - 1, by omega⟩ else 0) * x j =
      ∑ j : Fin d, x j * y j -
        ∑ j : Fin d, if h : 0 < j.val then x j * y ⟨j.val - 1, by omega⟩ else 0 := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hL, hR]; congr 1
  have hLf : (∑ i : Fin d, if h : i.val + 1 < d then x ⟨i.val + 1, h⟩ * y i else 0) =
      ∑ i ∈ univ.filter (fun i : Fin d ↦ i.val + 1 < d),
        if h : i.val + 1 < d then x ⟨i.val + 1, h⟩ * y i else 0 := by
    rw [← sum_filter_add_sum_filter_not univ (fun i : Fin d ↦ i.val + 1 < d)]
    have hz : ∑ i ∈ univ.filter (fun i : Fin d ↦ ¬ i.val + 1 < d),
        (if h : i.val + 1 < d then x ⟨i.val + 1, h⟩ * y i else 0) = 0 :=
      sum_eq_zero fun i hi ↦ by simp [(mem_filter.mp hi).2]
    rw [hz, add_zero]
  have hRf : (∑ j : Fin d, if h : 0 < j.val then x j * y ⟨j.val - 1, by omega⟩ else 0) =
      ∑ j ∈ univ.filter (fun j : Fin d ↦ 0 < j.val),
        if h : 0 < j.val then x j * y ⟨j.val - 1, by omega⟩ else 0 := by
    rw [← sum_filter_add_sum_filter_not univ (fun j : Fin d ↦ 0 < j.val)]
    have hz : ∑ j ∈ univ.filter (fun j : Fin d ↦ ¬ 0 < j.val),
        (if h : 0 < j.val then x j * y ⟨j.val - 1, by omega⟩ else 0) = 0 :=
      sum_eq_zero fun j hj ↦ by simp [(mem_filter.mp hj).2]
    rw [hz, add_zero]
  rw [hLf, hRf]
  refine Finset.sum_nbij'
    (fun i : Fin d ↦ if h : i.val + 1 < d then ⟨i.val + 1, h⟩ else i)
    (fun j : Fin d ↦ if h : 0 < j.val then ⟨j.val - 1, by omega⟩ else j)
    (fun i hi ↦ ?_) (fun j hj ↦ ?_) (fun i hi ↦ ?_) (fun j hj ↦ ?_) (fun i hi ↦ ?_)
  · have hi' : i.val + 1 < d := (mem_filter.mp hi).2
    simp [hi']
  · have hj' : 0 < j.val := (mem_filter.mp hj).2
    simp only [hj', ↓reduceDIte, mem_filter, mem_univ, true_and]; omega
  · have hi' : i.val + 1 < d := (mem_filter.mp hi).2
    ext; simp [hi']
  · have hj' : 0 < j.val := (mem_filter.mp hj).2
    have hj_lt : j.val - 1 + 1 < d := by omega
    ext; simp only [hj', hj_lt, ↓reduceDIte]; omega
  · have hi' : i.val + 1 < d := (mem_filter.mp hi).2
    simp [hi']

/-- The Ouyang–Xu scaled skew-symmetric monotone operator
`F(x, y) = (L / 2) • (Bᵀ y - (R / √d) e₀, -B x)` on `ℝ^d × ℝ^d`. -/
noncomputable def hardBilinearOp (d : ℕ) (L R : ℝ) (z : BilinearSpace d) : BilinearSpace d :=
  let e0 : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun j ↦ if j.val = 0 then R / Real.sqrt d else 0
  ((L / 2) • (bidiagAdj z.2 - e0), (L / 2) • (-bidiagOp z.1))

/-- Exact zero (saddle point) of `hardBilinearOp d L R`: `z* = (0, (R / √d) • 1)`. -/
noncomputable def hardBilinearZero (d : ℕ) (R : ℝ) : BilinearSpace d :=
  (0, WithLp.toLp 2 fun _ ↦ R / Real.sqrt d)

theorem hardBilinearOp_zero_eq (d : ℕ) (L R : ℝ) :
    hardBilinearOp d L R (hardBilinearZero d R) = 0 := by
  ext j
  · simp only [hardBilinearOp, hardBilinearZero, bidiagAdj, Prod.fst_zero,
      WithLp.ofLp_toLp, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul]
    by_cases h0 : j.val = 0
    · simp [h0]
    · have hp : 0 < j.val := Nat.pos_of_ne_zero h0
      simp [h0, hp]
  · simp [hardBilinearOp, hardBilinearZero, bidiagOp]

theorem norm_hardBilinearZero {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 ≤ R) :
    ‖hardBilinearZero d R‖ = R := by
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast hd
  have hsq : ‖(hardBilinearZero d R).2‖ ^ 2 = R ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [hardBilinearZero, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, Real.sq_sqrt hd_pos.le]
    field_simp
  have h2 : ‖(hardBilinearZero d R).2‖ = R := by
    nlinarith [norm_nonneg (hardBilinearZero d R).2, hR, hsq]
  rw [Prod.norm_def, show (hardBilinearZero d R).1 = 0 from rfl, norm_zero, h2, max_eq_right hR]

theorem hardBilinearOp_monotone (d : ℕ) (L R : ℝ) (z₁ z₂ : BilinearSpace d) :
    0 ≤ ⟪(hardBilinearOp d L R z₁ - hardBilinearOp d L R z₂).1, z₁.1 - z₂.1⟫_ℝ +
        ⟪(hardBilinearOp d L R z₁ - hardBilinearOp d L R z₂).2, z₁.2 - z₂.2⟫_ℝ := by
  have hlin1 : (hardBilinearOp d L R z₁ - hardBilinearOp d L R z₂).1 =
      (L / 2) • bidiagAdj (z₁.2 - z₂.2) := by
    ext j
    simp only [hardBilinearOp, bidiagAdj, Prod.fst_sub,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    split_ifs <;> ring
  have hlin2 : (hardBilinearOp d L R z₁ - hardBilinearOp d L R z₂).2 =
      -((L / 2) • bidiagOp (z₁.1 - z₂.1)) := by
    ext i
    simp only [hardBilinearOp, bidiagOp, Prod.snd_sub,
      PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hlin1, hlin2, inner_smul_left, inner_neg_left, inner_smul_left]
  simp only [RCLike.conj_to_real]
  rw [real_inner_comm (z₁.1 - z₂.1) (bidiagAdj (z₁.2 - z₂.2)), ← inner_bidiagOp_eq]
  linarith

private lemma norm_bidiagOp_le_two {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖bidiagOp x‖ ≤ 2 * ‖x‖ := by
  let xshift : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i ↦ if h : i.val + 1 < d then x ⟨i.val + 1, h⟩ else 0
  have hsub : bidiagOp x = x - xshift := rfl
  have hxs : ‖xshift‖ ≤ ‖x‖ := by
    have hsq : ‖xshift‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      let f : Fin d → Fin d := fun i ↦ if h : i.val + 1 < d then ⟨i.val + 1, h⟩ else i
      let s := univ.filter (fun i : Fin d ↦ i.val + 1 < d)
      have hinj : Set.InjOn f (s : Set (Fin d)) := fun a ha b hb heq ↦ by
        have ha' : a.val + 1 < d := (mem_filter.mp (mem_coe.mp ha)).2
        have hb' : b.val + 1 < d := (mem_filter.mp (mem_coe.mp hb)).2
        simp only [f, ha', hb', ↓reduceDIte] at heq
        have hv : a.val + 1 = b.val + 1 := congrArg Fin.val heq
        exact Fin.ext (by omega)
      calc ∑ i : Fin d, ‖xshift i‖ ^ 2
          = ∑ i ∈ s, ‖x (f i)‖ ^ 2 := by
            rw [← sum_filter_add_sum_filter_not univ (fun i : Fin d ↦ i.val + 1 < d)]
            have hz : ∑ i ∈ univ.filter (fun i : Fin d ↦ ¬ i.val + 1 < d), ‖xshift i‖ ^ 2 = 0 :=
              sum_eq_zero fun i hi ↦ by simp [xshift, (mem_filter.mp hi).2]
            rw [hz, add_zero]
            refine sum_congr rfl fun i hi ↦ by simp [xshift, f, (mem_filter.mp hi).2]
        _ = ∑ j ∈ s.image f, ‖x j‖ ^ 2 := (sum_image (f := fun j ↦ ‖x j‖ ^ 2) hinj).symm
        _ ≤ ∑ j : Fin d, ‖x j‖ ^ 2 :=
            sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    nlinarith [norm_nonneg xshift, norm_nonneg x, hsq]
  rw [hsub]
  calc ‖x - xshift‖ ≤ ‖x‖ + ‖xshift‖ := norm_sub_le _ _
    _ ≤ 2 * ‖x‖ := by linarith

private lemma norm_bidiagAdj_le_two {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    ‖bidiagAdj y‖ ≤ 2 * ‖y‖ := by
  let yshift : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun j ↦ if h : 0 < j.val then y ⟨j.val - 1, by omega⟩ else 0
  have hsub : bidiagAdj y = y - yshift := rfl
  have hys : ‖yshift‖ ≤ ‖y‖ := by
    have hsq : ‖yshift‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      let f : Fin d → Fin d := fun j ↦ if h : 0 < j.val then ⟨j.val - 1, by omega⟩ else j
      let s := univ.filter (fun j : Fin d ↦ 0 < j.val)
      have hinj : Set.InjOn f (s : Set (Fin d)) := fun a ha b hb heq ↦ by
        have ha' : 0 < a.val := (mem_filter.mp (mem_coe.mp ha)).2
        have hb' : 0 < b.val := (mem_filter.mp (mem_coe.mp hb)).2
        simp only [f, ha', hb', ↓reduceDIte] at heq
        have hv : a.val - 1 = b.val - 1 := congrArg Fin.val heq
        exact Fin.ext (by omega)
      calc ∑ j : Fin d, ‖yshift j‖ ^ 2
          = ∑ j ∈ s, ‖y (f j)‖ ^ 2 := by
            rw [← sum_filter_add_sum_filter_not univ (fun j : Fin d ↦ 0 < j.val)]
            have hz : ∑ j ∈ univ.filter (fun j : Fin d ↦ ¬ 0 < j.val), ‖yshift j‖ ^ 2 = 0 :=
              sum_eq_zero fun j hj ↦ by simp [yshift, (mem_filter.mp hj).2]
            rw [hz, add_zero]
            refine sum_congr rfl fun j hj ↦ by simp [yshift, f, (mem_filter.mp hj).2]
        _ = ∑ i ∈ s.image f, ‖y i‖ ^ 2 := (sum_image (f := fun i ↦ ‖y i‖ ^ 2) hinj).symm
        _ ≤ ∑ i : Fin d, ‖y i‖ ^ 2 :=
            sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    nlinarith [norm_nonneg yshift, norm_nonneg y, hsq]
  rw [hsub]
  calc ‖y - yshift‖ ≤ ‖y‖ + ‖yshift‖ := norm_sub_le _ _
    _ ≤ 2 * ‖y‖ := by linarith

theorem hardBilinearOp_lipschitz {d : ℕ} {L : ℝ} (hL : 0 ≤ L) (R : ℝ) :
    LipschitzWith ⟨L, hL⟩ (hardBilinearOp d L R) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Prod.norm_def, Prod.norm_def]
  have hlin1 : (hardBilinearOp d L R z₁ - hardBilinearOp d L R z₂).1 =
      (L / 2) • bidiagAdj (z₁.2 - z₂.2) := by
    ext j
    simp only [hardBilinearOp, bidiagAdj, Prod.fst_sub,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    split_ifs <;> ring
  have hlin2 : (hardBilinearOp d L R z₁ - hardBilinearOp d L R z₂).2 =
      -((L / 2) • bidiagOp (z₁.1 - z₂.1)) := by
    ext i
    simp only [hardBilinearOp, bidiagOp, Prod.snd_sub,
      PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul]
    split_ifs <;> ring
  have h1 : ‖(hardBilinearOp d L R z₁ - hardBilinearOp d L R z₂).1‖ ≤
      L * max ‖z₁.1 - z₂.1‖ ‖z₁.2 - z₂.2‖ := by
    rw [hlin1, norm_smul, Real.norm_of_nonneg (by linarith)]
    calc (L / 2) * ‖bidiagAdj (z₁.2 - z₂.2)‖
        ≤ (L / 2) * (2 * ‖z₁.2 - z₂.2‖) :=
          mul_le_mul_of_nonneg_left (norm_bidiagAdj_le_two _) (by linarith)
      _ = L * ‖z₁.2 - z₂.2‖ := by ring
      _ ≤ L * max ‖z₁.1 - z₂.1‖ ‖z₁.2 - z₂.2‖ :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hL
  have h2 : ‖(hardBilinearOp d L R z₁ - hardBilinearOp d L R z₂).2‖ ≤
      L * max ‖z₁.1 - z₂.1‖ ‖z₁.2 - z₂.2‖ := by
    rw [hlin2, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith)]
    calc (L / 2) * ‖bidiagOp (z₁.1 - z₂.1)‖
        ≤ (L / 2) * (2 * ‖z₁.1 - z₂.1‖) :=
          mul_le_mul_of_nonneg_left (norm_bidiagOp_le_two _) (by linarith)
      _ = L * ‖z₁.1 - z₂.1‖ := by ring
      _ ≤ L * max ‖z₁.1 - z₂.1‖ ‖z₁.2 - z₂.2‖ :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hL
  exact max_le h1 h2

private def prefixBilinSubmodule (d n : ℕ) : Submodule ℝ (BilinearSpace d) where
  carrier := {z | (∀ j : Fin d, n ≤ j.val → z.1 j = 0) ∧ (∀ i : Fin d, n ≤ i.val → z.2 i = 0)}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  add_mem' ha hb := ⟨fun j hj ↦ by simp [ha.1 j hj, hb.1 j hj],
    fun i hi ↦ by simp [ha.2 i hi, hb.2 i hi]⟩
  smul_mem' c _ ha := ⟨fun j hj ↦ by simp [ha.1 j hj], fun i hi ↦ by simp [ha.2 i hi]⟩

/-- **Ouyang–Xu `Ω(L R / (T + 1))` linear-span oracle lower bound for monotone VIs (`7.23`).**
For every horizon `T : ℕ`, Lipschitz constant `L > 0`, and radius `R > 0`, the skew-symmetric
bilinear operator `hardBilinearOp (T + 1) L R` on `ℝ^{T+1} × ℝ^{T+1}` is monotone, `L`-Lipschitz,
and vanishes at `z*` with `‖z*‖ = R`. Every origin-started linear-span first-order trajectory `z`
satisfies `L * R / (2 * √((T + 1) * (k + 1))) ≤ ‖F (z k)‖` for all `k ≤ T`, and in particular
`L * R / (2 * (T + 1)) ≤ ‖F (z T)‖`. This differs from [ouyang2021], Theorem 1, by proving the
matching lower bound directly on the operator residual norm in `ℝ^{T+1} × ℝ^{T+1}`. -/
@[main_result, cite ouyang2021 "Theorem 1" (relation := adapted),
  convergence (problem := bilinear) (algorithm := linearSpanFirstOrder) (mode := lowerBound)
    (rate := "Ω(L R / T)")]
theorem vi_linear_span_operator_norm_lower_bound (T : ℕ) {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    let d := T + 1
    let F := hardBilinearOp d L R
    let zstar := hardBilinearZero d R
    (∀ z₁ z₂, 0 ≤ ⟪(F z₁ - F z₂).1, z₁.1 - z₂.1⟫_ℝ + ⟪(F z₁ - F z₂).2, z₁.2 - z₂.2⟫_ℝ) ∧
    LipschitzWith ⟨L, hL.le⟩ F ∧
    F zstar = 0 ∧
    ‖zstar‖ = R ∧
    ∀ z : ℕ → BilinearSpace d, IsLinearSpanTrajectory F z →
      (∀ k ≤ T, L * R / (2 * Real.sqrt ((d : ℝ) * ((k : ℝ) + 1))) ≤ ‖F (z k)‖) ∧
      L * R / (2 * (d : ℝ)) ≤ ‖F (z T)‖ := by
  dsimp only
  set d := T + 1
  set F := hardBilinearOp d L R
  refine ⟨hardBilinearOp_monotone d L R, hardBilinearOp_lipschitz hL.le R,
    hardBilinearOp_zero_eq d L R, norm_hardBilinearZero (Nat.succ_pos T) hR.le,
    fun z hz ↦ ?_⟩
  have hmono : Monotone (prefixBilinSubmodule d) := fun n m hnm w hw ↦
    ⟨fun j hj ↦ hw.1 j (hnm.trans hj), fun i hi ↦ hw.2 i (hnm.trans hi)⟩
  have hmaps : ∀ n, ∀ ⦃w⦄, w ∈ prefixBilinSubmodule d n → F w ∈ prefixBilinSubmodule d (n + 1) := by
    intro n w hw
    refine ⟨fun j hj ↦ ?_, fun i hi ↦ ?_⟩
    · simp only [F, hardBilinearOp, bidiagAdj,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      have h1 : w.2 j = 0 := hw.2 j (by omega)
      have h2 : (if h : 0 < j.val then w.2 ⟨j.val - 1, by omega⟩ else 0) = 0 := by
        split_ifs with hp
        · exact hw.2 ⟨j.val - 1, by omega⟩ (by dsimp only; omega)
        · rfl
      have h3 : (if j.val = 0 then R / Real.sqrt d else 0) = 0 := by
        split_ifs with h0
        · exfalso; omega
        · rfl
      rw [h1, h2, h3]; ring
    · simp only [F, hardBilinearOp, bidiagOp,
        PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
      have h1 : w.1 i = 0 := hw.1 i (by omega)
      have h2 : (if h : i.val + 1 < d then w.1 ⟨i.val + 1, h⟩ else 0) = 0 := by
        split_ifs with hp
        · exact hw.1 ⟨i.val + 1, hp⟩ (by dsimp only; omega)
        · rfl
      rw [h1, h2]; ring
  have hbound_k : ∀ k ≤ T, L * R / (2 * Real.sqrt ((d : ℝ) * ((k : ℝ) + 1))) ≤ ‖F (z k)‖ := by
    intro k hk
    have hmem : z k ∈ prefixBilinSubmodule d k := hz.mem_submodule hmono hmaps k
    have hsum_eq : ∑ j ∈ range (k + 1),
        (if h : j < d then (F (z k)).1 ⟨j, h⟩ else 0) = -(L / 2) * (R / Real.sqrt d) := by
      have htel : ∀ m ≤ k, ∑ j ∈ range (m + 1),
          (if h : j < d then (F (z k)).1 ⟨j, h⟩ else 0) =
          (L / 2) * ((if h : m < d then (z k).2 ⟨m, h⟩ else 0) - R / Real.sqrt d) := by
        intro m hm
        induction m with
        | zero =>
          rw [show range (0 + 1) = {0} from rfl, sum_singleton]
          simp only [↓reduceDIte, F, hardBilinearOp, bidiagAdj,
            PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Nat.lt_irrefl, ↓reduceIte]
          split_ifs with h0
          · ring
          · exact absurd (Nat.succ_pos T) h0
        | succ m ih =>
          rw [sum_range_succ, ih (by omega)]
          have hm1 : m + 1 < d := by omega
          have hm0 : m < d := by omega
          simp only [hm1, hm0, ↓reduceDIte, F, hardBilinearOp, bidiagAdj,
            PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          simp only [Nat.succ_pos m, Nat.succ_ne_zero m, Nat.add_sub_cancel,
            ↓reduceDIte, ↓reduceIte]
          ring
      have hk_eq := htel k le_rfl
      have hkd : k < d := by omega
      have hzero_k : (z k).2 ⟨k, hkd⟩ = 0 := hmem.2 ⟨k, hkd⟩ le_rfl
      simp only [hkd, ↓reduceDIte, hzero_k, zero_sub] at hk_eq
      linarith
    have hcs : ((L / 2) * (R / Real.sqrt d)) ^ 2 ≤
        ((k : ℝ) + 1) * ∑ j ∈ range (k + 1),
          (if h : j < d then (F (z k)).1 ⟨j, h⟩ else 0) ^ 2 := by
      let g : ℕ → ℝ := fun j ↦ if h : j < d then (F (z k)).1 ⟨j, h⟩ else 0
      have h : (∑ j ∈ range (k + 1), g j) ^ 2 ≤
          ((range (k + 1)).card : ℝ) * ∑ j ∈ range (k + 1), (g j) ^ 2 := by
        have := Finset.sum_mul_sq_le_sq_mul_sq (range (k + 1)) (fun _ ↦ (1 : ℝ)) g
        simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using this
      rw [hsum_eq, card_range] at h
      simpa only [neg_mul, neg_sq, Nat.cast_add, Nat.cast_one] using h
    have hsum_le : ∑ j ∈ range (k + 1),
        (if h : j < d then (F (z k)).1 ⟨j, h⟩ else 0) ^ 2 ≤ ‖(F (z k)).1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      let f : ℕ → Fin d := fun j ↦ if h : j < d then ⟨j, h⟩ else ⟨0, Nat.succ_pos T⟩
      have hinj : Set.InjOn f ((range (k + 1) : Finset ℕ) : Set ℕ) := fun a ha b hb heq ↦ by
        have ha' : a < d := by have := mem_range.mp (mem_coe.mp ha); omega
        have hb' : b < d := by have := mem_range.mp (mem_coe.mp hb); omega
        simp only [f, ha', hb', ↓reduceDIte] at heq
        exact congrArg Fin.val heq
      calc ∑ j ∈ range (k + 1), (if h : j < d then (F (z k)).1 ⟨j, h⟩ else 0) ^ 2
          = ∑ j ∈ range (k + 1), ‖(F (z k)).1 (f j)‖ ^ 2 := by
            refine sum_congr rfl fun j hj ↦ ?_
            have hjd : j < d := by have := mem_range.mp hj; omega
            simp [f, hjd, Real.norm_eq_abs, sq_abs]
        _ = ∑ i ∈ (range (k + 1)).image f, ‖(F (z k)).1 i‖ ^ 2 :=
            (sum_image (f := fun i ↦ ‖(F (z k)).1 i‖ ^ 2) hinj).symm
        _ ≤ ∑ i : Fin d, ‖(F (z k)).1 i‖ ^ 2 :=
            sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have hnorm_le : ‖(F (z k)).1‖ ^ 2 ≤ ‖F (z k)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
    have hsq : (L * R / (2 * Real.sqrt ((d : ℝ) * ((k : ℝ) + 1)))) ^ 2 ≤ ‖F (z k)‖ ^ 2 := by
      have hd_pos : 0 < (d : ℝ) := by positivity
      have hk_pos : 0 < (k : ℝ) + 1 := by positivity
      rw [div_pow, mul_pow (2 : ℝ), Real.sq_sqrt (by positivity)]
      rw [div_le_iff₀ (by positivity)]
      have h1 : ((L / 2) * (R / Real.sqrt d)) ^ 2 ≤ ((k : ℝ) + 1) * ‖F (z k)‖ ^ 2 :=
        hcs.trans (mul_le_mul_of_nonneg_left (hsum_le.trans hnorm_le) hk_pos.le)
      have h2 : ((L / 2) * (R / Real.sqrt d)) ^ 2 = (L * R) ^ 2 / (4 * (d : ℝ)) := by
        rw [mul_pow, div_pow, div_pow, Real.sq_sqrt hd_pos.le]; ring
      rw [h2, div_le_iff₀ (by positivity)] at h1
      linarith
    have hLhs_nn : 0 ≤ L * R / (2 * Real.sqrt ((d : ℝ) * ((k : ℝ) + 1))) := by positivity
    nlinarith [norm_nonneg (F (z k)), hLhs_nn, hsq]
  refine ⟨hbound_k, ?_⟩
  have hT := hbound_k T le_rfl
  have heq : (d : ℝ) * ((T : ℝ) + 1) = (d : ℝ) ^ 2 := by dsimp only [d]; push_cast; ring
  rw [heq, Real.sqrt_sq (by positivity)] at hT
  exact hT

/-- Squared-residual corollary of the Ouyang–Xu lower bound (`7.23`), matching
`eag_c_operator_norm_sq_le` (`O(L² R² / (T + 1)²)`) up to a universal constant. -/
@[folklore, convergence (problem := bilinear) (algorithm := linearSpanFirstOrder)
  (mode := lowerBound) (rate := "Ω(L^2 R^2 / T^2)")]
theorem vi_linear_span_operator_norm_sq_lower_bound (T : ℕ) {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    let d := T + 1
    let F := hardBilinearOp d L R
    ∀ z : ℕ → BilinearSpace d, IsLinearSpanTrajectory F z →
      L ^ 2 * R ^ 2 / (4 * (d : ℝ) ^ 2) ≤ ‖F (z T)‖ ^ 2 := by
  dsimp only
  intro z hz
  have h := (vi_linear_span_operator_norm_lower_bound T hL hR).2.2.2.2 z hz |>.2
  have hsq := pow_le_pow_left₀ (by positivity) h 2
  simpa only [div_pow, mul_pow] using by
    convert hsq using 1; ring

end OptimizationDynamics
